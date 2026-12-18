/**
 * Multi-kernel verification matrix runner for `@cluesurf/work`, modeled on
 * MIT/Sutherland's independent Lean 4 kernel verification pipeline.
 *
 * Resolves the exact toolchain pinned in `lean-toolchain` (preventing PATH
 * `.olean` mismatches), sets `MIMALLOC_GENERIC_COLLECT=1000000` in every child
 * environment, exports NDJSON via `leanexport`, and runs:
 *   1. `leanchecker --fresh`
 *   2. `leanchecker-paranoid --fresh`
 *   3. `lean4lean --fresh`
 *   4. `nanoda_bin`
 *   5. `con-leche --verified --jobs=<n>`
 *   6. `con-ron --verified --jobs=<n>`
 *   7. Optional `lake comparator` (`--challenge <ChallengeModule>`)
 */

import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import {
  createReadStream,
  createWriteStream,
  existsSync,
  mkdirSync,
  readFileSync,
  writeFileSync,
} from 'node:fs';
import { cpus, homedir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

const SCRIPT_DIRECTORY = dirname(fileURLToPath(import.meta.url));
const REPOSITORY_ROOT = resolve(SCRIPT_DIRECTORY, '..');
const LEAN_SOURCE_ROOT = join(REPOSITORY_ROOT, 'base', 'lean');
const TEMPORARY_DIRECTORY = join(REPOSITORY_ROOT, 'tmp');

const PERMITTED_STANDARD_AXIOMS: readonly string[] = [
  'propext',
  'Quot.sound',
  'Classical.choice',
];

const CORE_KERNEL_NAMES = [
  'leanchecker',
  'leanchecker-paranoid',
  'lean4lean',
  'nanoda',
  'con-leche',
  'con-ron',
] as const;

const ALL_KERNEL_NAMES = [...CORE_KERNEL_NAMES, 'comparator'] as const;

type KernelName = (typeof ALL_KERNEL_NAMES)[number];
type KernelStatus = 'PASS' | 'FAIL' | 'DECLINED' | 'SKIPPED';

interface ParsedOptions {
  readonly targetModule: string;
  readonly declarations: string[];
  readonly selectedKernels: KernelName[];
  readonly jobs: number;
  readonly challengeModule: string | null;
  readonly challengeTheorems: string[];
  readonly existingExportPath: string | null;
  readonly outputPath: string;
  readonly allowMissingKernels: boolean;
  readonly dryRun: boolean;
  readonly outputJson: boolean;
  readonly showHelp: boolean;
}

interface ToolchainResolution {
  readonly specification: string;
  readonly folderName: string;
  readonly elanHome: string;
  readonly toolchainRoot: string;
  readonly toolchainBinaryDirectory: string;
  readonly executables: Record<string, string>;
}

interface ExportArtifactRecord {
  readonly path: string;
  readonly module_name: string;
  readonly declarations: readonly string[];
  readonly bytes: number;
  readonly sha256: string;
  readonly wall_milliseconds: number;
  readonly reused_existing: boolean;
}

interface KernelResultRecord {
  readonly kernel: KernelName;
  readonly status: KernelStatus;
  readonly exit_code: number | null;
  readonly wall_milliseconds: number;
  readonly executable_path: string;
  readonly command_line: readonly string[];
  readonly note: string;
  readonly output_tail?: string;
}

interface MultiKernelMatrixReport {
  readonly schema_version: string;
  readonly dry_run: boolean;
  readonly target_module: string;
  readonly declarations: readonly string[];
  readonly lean_toolchain: string;
  readonly toolchain_binary_directory: string;
  readonly mimalloc_generic_collect: string;
  readonly jobs: number;
  readonly allow_missing_kernels: boolean;
  readonly challenge_module: string | null;
  readonly export_artifact: ExportArtifactRecord | null;
  readonly challenge_export_artifact: ExportArtifactRecord | null;
  readonly passed: boolean;
  readonly passed_count: number;
  readonly failed_count: number;
  readonly declined_count: number;
  readonly skipped_count: number;
  readonly total_wall_milliseconds: number;
  readonly kernel_results: readonly KernelResultRecord[];
}

interface ProcessExecutionOutcome {
  readonly exitCode: number | null;
  readonly signal: NodeJS.Signals | null;
  readonly wallMilliseconds: number;
  readonly combinedTail: string;
}

function printUsage(): void {
  const lines = [
    'Usage: node --experimental-strip-types task/check-multi-kernel.ts [options]',
    '',
    'Options:',
    '  --module <Work.Foo>            Target Lean module (default: Work)',
    '  --declarations <CommaList>     Optional fully-qualified declarations for leanexport -- <decl...>',
    '  --kernels <CommaList>          Subset of kernels: leanchecker,leanchecker-paranoid,lean4lean,nanoda,con-leche,con-ron,comparator',
    '  --jobs <Count>                 Bounded worker count for con-leche and con-ron (default: min(4, cpus))',
    '  --challenge <ChallengeModule>  Enable lake comparator against a challenge module export',
    '  --challenge-theorems <List>    Comma-separated theorem names for lake comparator',
    '  --from-export <FilePath>       Reuse an existing NDJSON export instead of running leanexport',
    '  --output <FilePath>            Write JSON verification matrix report (default: tmp/kernel-verification-matrix.json)',
    '  --allow-missing-kernels        Mark absent kernel binaries as SKIPPED instead of FAIL',
    '  --dry-run                      Resolve pinned toolchain and print planned matrix without running lake or kernels',
    '  --json                         Emit JSON verification matrix to stdout',
    '  --help                         Print this help message',
  ];
  process.stdout.write(`${lines.join('\n')}\n`);
}

function normalizeKernelName(rawName: string): KernelName {
  const normalized = rawName.trim().toLowerCase();
  if (normalized === 'nanoda_bin' || normalized === 'nanoda') {
    return 'nanoda';
  }
  if (normalized === 'leanchecker') {
    return 'leanchecker';
  }
  if (normalized === 'leanchecker-paranoid') {
    return 'leanchecker-paranoid';
  }
  if (normalized === 'lean4lean') {
    return 'lean4lean';
  }
  if (normalized === 'con-leche') {
    return 'con-leche';
  }
  if (normalized === 'con-ron') {
    return 'con-ron';
  }
  if (normalized === 'comparator' || normalized === 'lake-comparator') {
    return 'comparator';
  }
  throw new Error(
    `Unknown kernel name: ${rawName}. Valid kernels: ${ALL_KERNEL_NAMES.join(', ')}`,
  );
}

function parseCommaList(rawValue: string): string[] {
  return rawValue
    .split(',')
    .map((item) => item.trim())
    .filter((item) => item.length > 0);
}

function parseCommandLine(commandArguments: readonly string[]): ParsedOptions {
  let targetModule = 'Work';
  const declarations: string[] = [];
  let explicitKernels: KernelName[] | null = null;
  let jobs = Math.max(1, Math.min(4, cpus().length));
  let challengeModule: string | null = null;
  const challengeTheorems: string[] = [];
  let existingExportPath: string | null = null;
  let outputPath = join(TEMPORARY_DIRECTORY, 'kernel-verification-matrix.json');
  let allowMissingKernels = false;
  let dryRun = false;
  let outputJson = false;
  let showHelp = false;

  for (let index = 0; index < commandArguments.length; index += 1) {
    const token = commandArguments[index];
    if (token === undefined || token === '--') {
      continue;
    }
    if (token === '--help') {
      showHelp = true;
    } else if (token === '--allow-missing-kernels') {
      allowMissingKernels = true;
    } else if (token === '--dry-run') {
      dryRun = true;
    } else if (token === '--json') {
      outputJson = true;
    } else if (token === '--module') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --module');
      }
      targetModule = value.trim();
      index += 1;
    } else if (token.startsWith('--module=')) {
      targetModule = token.slice('--module='.length).trim();
    } else if (token === '--declarations') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --declarations');
      }
      declarations.push(...parseCommaList(value));
      index += 1;
    } else if (token.startsWith('--declarations=')) {
      declarations.push(...parseCommaList(token.slice('--declarations='.length)));
    } else if (token === '--kernels') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --kernels');
      }
      explicitKernels = [...new Set(parseCommaList(value).map(normalizeKernelName))];
      index += 1;
    } else if (token.startsWith('--kernels=')) {
      explicitKernels = [
        ...new Set(parseCommaList(token.slice('--kernels='.length)).map(normalizeKernelName)),
      ];
    } else if (token === '--jobs') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --jobs');
      }
      const parsed = Number.parseInt(value, 10);
      if (!Number.isFinite(parsed) || parsed < 1) {
        throw new Error(`Invalid --jobs value: ${value}`);
      }
      jobs = parsed;
      index += 1;
    } else if (token.startsWith('--jobs=')) {
      const rawValue = token.slice('--jobs='.length);
      const parsed = Number.parseInt(rawValue, 10);
      if (!Number.isFinite(parsed) || parsed < 1) {
        throw new Error(`Invalid --jobs value: ${rawValue}`);
      }
      jobs = parsed;
    } else if (token === '--challenge') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --challenge');
      }
      challengeModule = value.trim();
      index += 1;
    } else if (token.startsWith('--challenge=')) {
      challengeModule = token.slice('--challenge='.length).trim();
    } else if (token === '--challenge-theorems') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --challenge-theorems');
      }
      challengeTheorems.push(...parseCommaList(value));
      index += 1;
    } else if (token.startsWith('--challenge-theorems=')) {
      challengeTheorems.push(...parseCommaList(token.slice('--challenge-theorems='.length)));
    } else if (token === '--from-export') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --from-export');
      }
      existingExportPath = resolve(REPOSITORY_ROOT, value);
      index += 1;
    } else if (token.startsWith('--from-export=')) {
      existingExportPath = resolve(REPOSITORY_ROOT, token.slice('--from-export='.length));
    } else if (token === '--output') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --output');
      }
      outputPath = resolve(REPOSITORY_ROOT, value);
      index += 1;
    } else if (token.startsWith('--output=')) {
      outputPath = resolve(REPOSITORY_ROOT, token.slice('--output='.length));
    } else {
      throw new Error(`Unknown option: ${token}`);
    }
  }

  if (!/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/.test(targetModule)) {
    throw new Error(`Invalid Lean module identifier: ${targetModule}`);
  }
  if (
    challengeModule !== null
    && !/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/.test(challengeModule)
  ) {
    throw new Error(`Invalid challenge Lean module identifier: ${challengeModule}`);
  }

  const selectedKernels: KernelName[] = explicitKernels !== null
    ? [...explicitKernels]
    : [...CORE_KERNEL_NAMES];
  if (challengeModule !== null && !selectedKernels.includes('comparator')) {
    selectedKernels.push('comparator');
  }

  return {
    targetModule,
    declarations,
    selectedKernels,
    jobs,
    challengeModule,
    challengeTheorems,
    existingExportPath,
    outputPath,
    allowMissingKernels,
    dryRun,
    outputJson,
    showHelp,
  };
}

function resolvePinnedToolchain(): ToolchainResolution {
  const toolchainFilePath = join(REPOSITORY_ROOT, 'lean-toolchain');
  const specification = readFileSync(toolchainFilePath, 'utf8').trim();
  if (specification.length === 0) {
    throw new Error(`Empty lean-toolchain file at ${toolchainFilePath}`);
  }
  const folderName = specification.replace(/\//g, '--').replace(/:/g, '---');
  const elanHome = process.env['ELAN_HOME'] ?? join(homedir(), '.elan');
  const toolchainRoot = join(elanHome, 'toolchains', folderName);
  const toolchainBinaryDirectory = join(toolchainRoot, 'bin');

  const binaryNames = [
    'lake',
    'lean',
    'leanexport',
    'leanchecker',
    'leanchecker-paranoid',
    'lean4lean',
    'nanoda_bin',
    'con-leche',
    'con-ron',
  ];
  const executables: Record<string, string> = {};
  for (const binaryName of binaryNames) {
    executables[binaryName] = join(toolchainBinaryDirectory, binaryName);
  }

  return {
    specification,
    folderName,
    elanHome,
    toolchainRoot,
    toolchainBinaryDirectory,
    executables,
  };
}

function buildPinnedEnvironment(toolchain: ToolchainResolution): NodeJS.ProcessEnv {
  const existingPath = process.env['PATH'] ?? '';
  return {
    ...process.env,
    PATH: `${toolchain.toolchainBinaryDirectory}:${existingPath}`,
    LEAN_SYSROOT: toolchain.toolchainRoot,
    ELAN_TOOLCHAIN: toolchain.specification,
    MIMALLOC_GENERIC_COLLECT: '1000000',
  };
}

function slugifyModule(moduleName: string): string {
  return moduleName
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, '-')
    .replace(/^-+|-+$/g, '');
}

function appendTail(current: string, chunk: string, limitBytes = 16_384): string {
  const combined = current + chunk;
  if (combined.length <= limitBytes) {
    return combined;
  }
  return combined.slice(combined.length - limitBytes);
}

function runCommandAsync(
  executable: string,
  commandArguments: readonly string[],
  environment: NodeJS.ProcessEnv,
): Promise<ProcessExecutionOutcome> {
  return new Promise((resolvePromise, rejectPromise) => {
    const startMilliseconds = performance.now();
    const childProcess = spawn(executable, [...commandArguments], {
      cwd: REPOSITORY_ROOT,
      env: environment,
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    let combinedTail = '';
    childProcess.stdout.setEncoding('utf8');
    childProcess.stderr.setEncoding('utf8');
    childProcess.stdout.on('data', (chunk: string) => {
      combinedTail = appendTail(combinedTail, chunk);
    });
    childProcess.stderr.on('data', (chunk: string) => {
      combinedTail = appendTail(combinedTail, chunk);
    });
    childProcess.on('error', (error: Error) => {
      rejectPromise(error);
    });
    childProcess.on('close', (exitCode: number | null, signal: NodeJS.Signals | null) => {
      resolvePromise({
        exitCode,
        signal,
        wallMilliseconds: Math.round(performance.now() - startMilliseconds),
        combinedTail: combinedTail.trim(),
      });
    });
  });
}

function hashFileStream(filePath: string): Promise<{ readonly bytes: number; readonly sha256: string }> {
  return new Promise((resolvePromise, rejectPromise) => {
    const hash = createHash('sha256');
    let totalBytes = 0;
    const stream = createReadStream(filePath);
    stream.on('data', (chunk: string | Buffer) => {
      const buffer = typeof chunk === 'string' ? Buffer.from(chunk) : chunk;
      totalBytes += buffer.byteLength;
      hash.update(buffer);
    });
    stream.on('error', (error: Error) => {
      rejectPromise(error);
    });
    stream.on('end', () => {
      resolvePromise({
        bytes: totalBytes,
        sha256: hash.digest('hex'),
      });
    });
  });
}

function runLeanExportToFile(
  toolchain: ToolchainResolution,
  environment: NodeJS.ProcessEnv,
  moduleName: string,
  declarations: readonly string[],
  exportPath: string,
): Promise<ExportArtifactRecord> {
  const lakeExecutable = toolchain.executables['lake']!;
  const leanexportExecutable = toolchain.executables['leanexport']!;
  if (!existsSync(lakeExecutable)) {
    return Promise.reject(new Error(`Pinned lake executable not found: ${lakeExecutable}`));
  }
  if (!existsSync(leanexportExecutable)) {
    return Promise.reject(
      new Error(`Pinned leanexport executable not found: ${leanexportExecutable}`),
    );
  }

  const exportArguments: string[] = ['env', leanexportExecutable, moduleName];
  if (declarations.length > 0) {
    exportArguments.push('--', ...declarations);
  }

  return new Promise((resolvePromise, rejectPromise) => {
    const startMilliseconds = performance.now();
    const hash = createHash('sha256');
    let totalBytes = 0;
    let stderrTail = '';

    const outputStream = createWriteStream(exportPath);
    const childProcess = spawn(lakeExecutable, exportArguments, {
      cwd: REPOSITORY_ROOT,
      env: environment,
      stdio: ['ignore', 'pipe', 'pipe'],
    });

    childProcess.stdout.on('data', (chunk: Buffer) => {
      totalBytes += chunk.byteLength;
      hash.update(chunk);
      if (!outputStream.write(chunk)) {
        childProcess.stdout.pause();
        outputStream.once('drain', () => {
          childProcess.stdout.resume();
        });
      }
    });

    childProcess.stderr.setEncoding('utf8');
    childProcess.stderr.on('data', (chunk: string) => {
      stderrTail = appendTail(stderrTail, chunk);
    });

    childProcess.on('error', (error: Error) => {
      outputStream.destroy();
      rejectPromise(error);
    });

    outputStream.on('error', (error: Error) => {
      childProcess.kill();
      rejectPromise(error);
    });

    childProcess.on('close', (exitCode: number | null) => {
      outputStream.end(() => {
        const wallMilliseconds = Math.round(performance.now() - startMilliseconds);
        if (exitCode !== 0) {
          rejectPromise(
            new Error(
              `leanexport failed for ${moduleName} (exit ${exitCode ?? -1}): ${stderrTail.trim()}`,
            ),
          );
          return;
        }
        resolvePromise({
          path: exportPath,
          module_name: moduleName,
          declarations: [...declarations],
          bytes: totalBytes,
          sha256: hash.digest('hex'),
          wall_milliseconds: wallMilliseconds,
          reused_existing: false,
        });
      });
    });
  });
}

function detectBubblewrapAvailable(): boolean {
  if (process.platform !== 'linux') {
    return false;
  }
  const configuredPath = process.env['COMPARATOR_BWRAP'] ?? 'bwrap';
  const lookup = spawnSync('which', [configuredPath], { encoding: 'utf8' });
  return lookup.status === 0 && (lookup.stdout ?? '').trim().length > 0;
}

/**
 * Extracts public `thm_*` (or all `theorem`) fully-qualified names from a Lean
 * source file when `--challenge` is supplied without explicit `--challenge-theorems`.
 */
function discoverChallengeTheoremsFromSource(challengeModule: string): string[] {
  const filePath = `${join(LEAN_SOURCE_ROOT, ...challengeModule.split('.'))}.lean`;
  if (!existsSync(filePath)) {
    return [];
  }
  const source = readFileSync(filePath, 'utf8');
  const namespaceStack: string[] = [];
  const headlineTheorems: string[] = [];
  const allTheorems: string[] = [];

  for (const rawLine of source.split('\n')) {
    const trimmed = rawLine.trim();
    const namespaceMatch = /^namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)/.exec(trimmed);
    if (namespaceMatch !== null) {
      namespaceStack.push(namespaceMatch[1]!);
      continue;
    }
    const endMatch = /^end\s+([A-Za-z_][A-Za-z0-9_'.]*)/.exec(trimmed);
    if (endMatch !== null && namespaceStack.length > 0) {
      const closing = endMatch[1]!;
      if (namespaceStack[namespaceStack.length - 1] === closing) {
        namespaceStack.pop();
      }
      continue;
    }
    const theoremMatch = /^(?:(?:public|protected)\s+)*theorem\s+([A-Za-z_][A-Za-z0-9_'.]*)/.exec(trimmed);
    if (theoremMatch !== null) {
      const localName = theoremMatch[1]!;
      const qualifiedName = namespaceStack.length > 0
        ? `${namespaceStack.join('.')}.${localName}`
        : localName;
      allTheorems.push(qualifiedName);
      if (localName.startsWith('thm_')) {
        headlineTheorems.push(qualifiedName);
      }
    }
  }

  return headlineTheorems.length > 0 ? headlineTheorems : allTheorems;
}

function needsNdjsonExport(selectedKernels: readonly KernelName[]): boolean {
  return selectedKernels.some((kernel) => (
    kernel === 'nanoda'
    || kernel === 'con-leche'
    || kernel === 'con-ron'
    || kernel === 'comparator'
  ));
}

function resolveExecutableForKernel(
  kernel: KernelName,
  toolchain: ToolchainResolution,
): { readonly primaryExecutable: string; readonly requiredExecutables: readonly string[] } {
  const lakeExecutable = toolchain.executables['lake']!;
  switch (kernel) {
    case 'leanchecker': {
      const executable = toolchain.executables['leanchecker']!;
      return { primaryExecutable: executable, requiredExecutables: [lakeExecutable, executable] };
    }
    case 'leanchecker-paranoid': {
      const executable = toolchain.executables['leanchecker-paranoid']!;
      return { primaryExecutable: executable, requiredExecutables: [lakeExecutable, executable] };
    }
    case 'lean4lean': {
      const executable = toolchain.executables['lean4lean']!;
      return { primaryExecutable: executable, requiredExecutables: [lakeExecutable, executable] };
    }
    case 'nanoda': {
      const executable = toolchain.executables['nanoda_bin']!;
      return { primaryExecutable: executable, requiredExecutables: [executable] };
    }
    case 'con-leche': {
      const executable = toolchain.executables['con-leche']!;
      return { primaryExecutable: executable, requiredExecutables: [executable] };
    }
    case 'con-ron': {
      const executable = toolchain.executables['con-ron']!;
      return { primaryExecutable: executable, requiredExecutables: [executable] };
    }
    case 'comparator': {
      return { primaryExecutable: lakeExecutable, requiredExecutables: [lakeExecutable] };
    }
  }
}

function renderHumanMatrix(report: MultiKernelMatrixReport): string {
  const lines: string[] = [];
  const headerTag = report.dry_run ? 'DRY-RUN' : (report.passed ? 'PASS' : 'FAIL');
  lines.push(`Multi-Kernel Lean Verification Matrix (${headerTag})`);
  lines.push(`Target module: ${report.target_module}`);
  lines.push(`Pinned toolchain: ${report.lean_toolchain} (${report.toolchain_binary_directory})`);
  lines.push(
    `Runtime: MIMALLOC_GENERIC_COLLECT=${report.mimalloc_generic_collect}, jobs=${report.jobs}`,
  );

  if (report.export_artifact !== null) {
    lines.push(
      `Export NDJSON: ${report.export_artifact.path} (${report.export_artifact.bytes} bytes, `
      + `sha256=${report.export_artifact.sha256}, ${(report.export_artifact.wall_milliseconds / 1000).toFixed(2)}s)`,
    );
  }
  if (report.challenge_export_artifact !== null) {
    lines.push(
      `Challenge NDJSON: ${report.challenge_export_artifact.path} (${report.challenge_export_artifact.bytes} bytes, `
      + `sha256=${report.challenge_export_artifact.sha256}, ${(report.challenge_export_artifact.wall_milliseconds / 1000).toFixed(2)}s)`,
    );
  }

  lines.push('');
  lines.push(
    `${'Kernel'.padEnd(22)} ${'Status'.padEnd(10)} ${'Exit'.padEnd(6)} ${'Time'.padEnd(10)} Note`,
  );
  lines.push('-'.repeat(86));
  for (const result of report.kernel_results) {
    const exitDisplay = result.exit_code === null ? '-' : String(result.exit_code);
    const timeDisplay = `${(result.wall_milliseconds / 1000).toFixed(2)}s`;
    lines.push(
      `${result.kernel.padEnd(22)} ${result.status.padEnd(10)} ${exitDisplay.padEnd(6)} ${timeDisplay.padEnd(10)} ${result.note}`,
    );
  }

  lines.push('');
  lines.push(
    `Summary: ${report.passed_count} PASS, ${report.declined_count} DECLINED, `
    + `${report.failed_count} FAIL, ${report.skipped_count} SKIPPED `
    + `(total ${(report.total_wall_milliseconds / 1000).toFixed(2)}s)`,
  );

  const failedEntries = report.kernel_results.filter(
    (entry) => (entry.status === 'FAIL' || entry.status === 'DECLINED') && entry.output_tail,
  );
  if (failedEntries.length > 0) {
    lines.push('');
    lines.push('Failure / Decline Diagnostics:');
    for (const entry of failedEntries) {
      lines.push(`--- ${entry.kernel} (${entry.status}, exit ${entry.exit_code ?? -1}) ---`);
      lines.push(entry.output_tail ?? '');
    }
  }

  return `${lines.join('\n')}\n`;
}

async function main(): Promise<void> {
  const options = parseCommandLine(process.argv.slice(2));
  if (options.showHelp) {
    printUsage();
    return;
  }

  mkdirSync(TEMPORARY_DIRECTORY, { recursive: true });
  mkdirSync(dirname(options.outputPath), { recursive: true });

  const overallStartMilliseconds = performance.now();
  const toolchain = resolvePinnedToolchain();
  const pinnedEnvironment = buildPinnedEnvironment(toolchain);
  const slug = slugifyModule(options.targetModule);
  const exportPath = options.existingExportPath
    ?? join(TEMPORARY_DIRECTORY, `kernel-export-${slug}.ndjson`);
  const nanodaConfigurationPath = join(
    TEMPORARY_DIRECTORY,
    `nanoda-configuration-${slug}.json`,
  );
  const challengeExportPath = options.challengeModule !== null
    ? join(TEMPORARY_DIRECTORY, `kernel-export-challenge-${slugifyModule(options.challengeModule)}.ndjson`)
    : null;
  const comparatorConfigurationPath = join(
    TEMPORARY_DIRECTORY,
    `comparator-configuration-${slug}.json`,
  );
  const bubblewrapAvailable = detectBubblewrapAvailable();

  const kernelResults: KernelResultRecord[] = [];

  if (options.dryRun) {
    for (const kernel of options.selectedKernels) {
      const { primaryExecutable, requiredExecutables } = resolveExecutableForKernel(kernel, toolchain);
      const missingPaths = requiredExecutables.filter((filePath) => !existsSync(filePath));
      if (kernel === 'comparator' && options.challengeModule === null) {
        kernelResults.push({
          kernel,
          status: 'SKIPPED',
          exit_code: null,
          wall_milliseconds: 0,
          executable_path: primaryExecutable,
          command_line: [],
          note: 'Skipped in dry-run (pass --challenge <ChallengeModule> to enable lake comparator)',
        });
        continue;
      }
      if (missingPaths.length > 0) {
        kernelResults.push({
          kernel,
          status: options.allowMissingKernels ? 'SKIPPED' : 'FAIL',
          exit_code: null,
          wall_milliseconds: 0,
          executable_path: primaryExecutable,
          command_line: [],
          note: `Missing binary: ${missingPaths.join(', ')}`,
        });
        continue;
      }

      let plannedCommand: string[] = [];
      if (kernel === 'leanchecker' || kernel === 'leanchecker-paranoid' || kernel === 'lean4lean') {
        plannedCommand = [
          toolchain.executables['lake']!,
          'env',
          primaryExecutable,
          '--fresh',
          options.targetModule,
        ];
      } else if (kernel === 'nanoda') {
        plannedCommand = [primaryExecutable, nanodaConfigurationPath];
      } else if (kernel === 'con-leche' || kernel === 'con-ron') {
        plannedCommand = [primaryExecutable, '--verified', `--jobs=${options.jobs}`, exportPath];
      } else if (kernel === 'comparator') {
        plannedCommand = [
          toolchain.executables['lake']!,
          'comparator',
          '--config',
          comparatorConfigurationPath,
          '--challenge-from-export',
          challengeExportPath ?? '',
          '--solution-from-export',
          exportPath,
          ...(bubblewrapAvailable ? [] : ['--inadvisably-no-sandbox']),
        ];
      }

      kernelResults.push({
        kernel,
        status: 'PASS',
        exit_code: 0,
        wall_milliseconds: 0,
        executable_path: primaryExecutable,
        command_line: plannedCommand,
        note: `Binary verified (dry-run; sandbox=${kernel === 'comparator' ? (bubblewrapAvailable ? 'bwrap' : 'no-sandbox') : 'direct'})`,
      });
    }

    const report = finalizeReport(
      options,
      toolchain,
      null,
      null,
      kernelResults,
      Math.round(performance.now() - overallStartMilliseconds),
    );
    writeFileSync(options.outputPath, `${JSON.stringify(report, null, 2)}\n`, 'utf8');
    if (options.outputJson) {
      process.stdout.write(`${JSON.stringify(report, null, 2)}\n`);
    } else {
      process.stdout.write(renderHumanMatrix(report));
    }
    if (!report.passed) {
      process.exitCode = 1;
    }
    return;
  }

  // Step 1: Export NDJSON when any export-based kernel is selected
  let exportArtifact: ExportArtifactRecord | null = null;
  if (needsNdjsonExport(options.selectedKernels)) {
    if (options.existingExportPath !== null) {
      if (!existsSync(options.existingExportPath)) {
        throw new Error(`Provided --from-export file does not exist: ${options.existingExportPath}`);
      }
      const startHash = performance.now();
      const { bytes, sha256 } = await hashFileStream(options.existingExportPath);
      exportArtifact = {
        path: options.existingExportPath,
        module_name: options.targetModule,
        declarations: [...options.declarations],
        bytes,
        sha256,
        wall_milliseconds: Math.round(performance.now() - startHash),
        reused_existing: true,
      };
    } else {
      exportArtifact = await runLeanExportToFile(
        toolchain,
        pinnedEnvironment,
        options.targetModule,
        options.declarations,
        exportPath,
      );
    }
  }

  let challengeExportArtifact: ExportArtifactRecord | null = null;
  if (options.selectedKernels.includes('comparator') && options.challengeModule !== null) {
    const challengeTheorems = options.challengeTheorems.length > 0
      ? options.challengeTheorems
      : (options.declarations.length > 0
        ? options.declarations
        : discoverChallengeTheoremsFromSource(options.challengeModule));
    challengeExportArtifact = await runLeanExportToFile(
      toolchain,
      pinnedEnvironment,
      options.challengeModule,
      challengeTheorems,
      challengeExportPath!,
    );
  }

  // Step 2: Execute each selected kernel checker
  for (const kernel of options.selectedKernels) {
    if (kernel === 'comparator' && options.challengeModule === null) {
      kernelResults.push({
        kernel,
        status: 'SKIPPED',
        exit_code: null,
        wall_milliseconds: 0,
        executable_path: toolchain.executables['lake']!,
        command_line: [],
        note: 'No --challenge module specified',
      });
      continue;
    }

    const { primaryExecutable, requiredExecutables } = resolveExecutableForKernel(kernel, toolchain);
    const missingPaths = requiredExecutables.filter((filePath) => !existsSync(filePath));
    if (missingPaths.length > 0) {
      kernelResults.push({
        kernel,
        status: options.allowMissingKernels ? 'SKIPPED' : 'FAIL',
        exit_code: null,
        wall_milliseconds: 0,
        executable_path: primaryExecutable,
        command_line: [],
        note: `Missing binary: ${missingPaths.join(', ')}`,
      });
      continue;
    }

    if (kernel === 'leanchecker' || kernel === 'leanchecker-paranoid' || kernel === 'lean4lean') {
      const lakeExecutable = toolchain.executables['lake']!;
      const commandArguments = ['env', primaryExecutable, '--fresh', options.targetModule];
      const outcome = await runCommandAsync(lakeExecutable, commandArguments, pinnedEnvironment);
      const passed = outcome.exitCode === 0;
      kernelResults.push({
        kernel,
        status: passed ? 'PASS' : 'FAIL',
        exit_code: outcome.exitCode,
        wall_milliseconds: outcome.wallMilliseconds,
        executable_path: primaryExecutable,
        command_line: [lakeExecutable, ...commandArguments],
        note: passed
          ? `Fresh .olean replay accepted ${options.targetModule}`
          : `Replay failed (exit ${outcome.exitCode ?? -1}${outcome.signal ? `, signal ${outcome.signal}` : ''})`,
        ...(outcome.combinedTail.length > 0 ? { output_tail: outcome.combinedTail } : {}),
      });
      continue;
    }

    if (kernel === 'nanoda') {
      const nanodaConfiguration = {
        export_file_path: exportArtifact!.path,
        permitted_axioms: [...PERMITTED_STANDARD_AXIOMS],
        unpermitted_axiom_hard_error: true,
        nat_extension: true,
        string_extension: true,
      };
      writeFileSync(
        nanodaConfigurationPath,
        `${JSON.stringify(nanodaConfiguration, null, 2)}\n`,
        'utf8',
      );
      const outcome = await runCommandAsync(
        primaryExecutable,
        [nanodaConfigurationPath],
        pinnedEnvironment,
      );
      const passed = outcome.exitCode === 0;
      kernelResults.push({
        kernel,
        status: passed ? 'PASS' : 'FAIL',
        exit_code: outcome.exitCode,
        wall_milliseconds: outcome.wallMilliseconds,
        executable_path: primaryExecutable,
        command_line: [primaryExecutable, nanodaConfigurationPath],
        note: passed
          ? 'Rust external kernel accepted NDJSON export'
          : `nanoda_bin failed (exit ${outcome.exitCode ?? -1}${outcome.signal ? `, signal ${outcome.signal}` : ''})`,
        ...(outcome.combinedTail.length > 0 ? { output_tail: outcome.combinedTail } : {}),
      });
      continue;
    }

    if (kernel === 'con-leche' || kernel === 'con-ron') {
      const commandArguments = ['--verified', `--jobs=${options.jobs}`, exportArtifact!.path];
      const outcome = await runCommandAsync(
        primaryExecutable,
        commandArguments,
        pinnedEnvironment,
      );
      let status: KernelStatus = 'FAIL';
      let note = `${kernel} rejected export (exit ${outcome.exitCode ?? -1})`;
      if (outcome.exitCode === 0) {
        status = 'PASS';
        note = `Verified mode accepted NDJSON export (jobs=${options.jobs})`;
      } else if (outcome.exitCode === 2) {
        status = 'DECLINED';
        note = `Declined export (exit 2; inspect reflexive inductive or unpinned axiom)`;
      } else if (outcome.exitCode === 134 || outcome.signal === 'SIGABRT') {
        status = 'FAIL';
        note = `Aborted with SIGABRT / exit 134 (stack or memory exhaustion; try lower --jobs)`;
      }
      kernelResults.push({
        kernel,
        status,
        exit_code: outcome.exitCode,
        wall_milliseconds: outcome.wallMilliseconds,
        executable_path: primaryExecutable,
        command_line: [primaryExecutable, ...commandArguments],
        note,
        ...(outcome.combinedTail.length > 0 ? { output_tail: outcome.combinedTail } : {}),
      });
      continue;
    }

    if (kernel === 'comparator') {
      const lakeExecutable = toolchain.executables['lake']!;
      const theoremNames = options.challengeTheorems.length > 0
        ? options.challengeTheorems
        : (options.declarations.length > 0
          ? options.declarations
          : discoverChallengeTheoremsFromSource(options.challengeModule!));

      if (theoremNames.length === 0) {
        kernelResults.push({
          kernel,
          status: 'FAIL',
          exit_code: 2,
          wall_milliseconds: 0,
          executable_path: lakeExecutable,
          command_line: [],
          note: 'No theorem names found for lake comparator (pass --challenge-theorems <List>)',
        });
        continue;
      }

      const comparatorConfiguration = {
        challenge_module: options.challengeModule!,
        solution_module: options.targetModule,
        theorem_names: theoremNames,
        definition_names: [],
        permitted_axioms: [...PERMITTED_STANDARD_AXIOMS],
      };
      writeFileSync(
        comparatorConfigurationPath,
        `${JSON.stringify(comparatorConfiguration, null, 2)}\n`,
        'utf8',
      );

      const commandArguments = [
        'comparator',
        '--config',
        comparatorConfigurationPath,
        '--challenge-from-export',
        challengeExportArtifact!.path,
        '--solution-from-export',
        exportArtifact!.path,
        ...(bubblewrapAvailable ? [] : ['--inadvisably-no-sandbox']),
      ];
      const outcome = await runCommandAsync(lakeExecutable, commandArguments, pinnedEnvironment);
      const passed = outcome.exitCode === 0;
      kernelResults.push({
        kernel,
        status: passed ? 'PASS' : 'FAIL',
        exit_code: outcome.exitCode,
        wall_milliseconds: outcome.wallMilliseconds,
        executable_path: lakeExecutable,
        command_line: [lakeExecutable, ...commandArguments],
        note: passed
          ? `Challenge/solution match accepted (${theoremNames.length} theorems; ${bubblewrapAvailable ? 'bwrap sandbox' : 'no-sandbox on non-Linux'})`
          : `lake comparator failed (exit ${outcome.exitCode ?? -1})`,
        ...(outcome.combinedTail.length > 0 ? { output_tail: outcome.combinedTail } : {}),
      });
    }
  }

  const report = finalizeReport(
    options,
    toolchain,
    exportArtifact,
    challengeExportArtifact,
    kernelResults,
    Math.round(performance.now() - overallStartMilliseconds),
  );
  writeFileSync(options.outputPath, `${JSON.stringify(report, null, 2)}\n`, 'utf8');

  if (options.outputJson) {
    process.stdout.write(`${JSON.stringify(report, null, 2)}\n`);
  } else {
    process.stdout.write(renderHumanMatrix(report));
  }

  if (!report.passed) {
    process.exitCode = 1;
  }
}

function finalizeReport(
  options: ParsedOptions,
  toolchain: ToolchainResolution,
  exportArtifact: ExportArtifactRecord | null,
  challengeExportArtifact: ExportArtifactRecord | null,
  kernelResults: readonly KernelResultRecord[],
  totalWallMilliseconds: number,
): MultiKernelMatrixReport {
  let passedCount = 0;
  let failedCount = 0;
  let declinedCount = 0;
  let skippedCount = 0;

  for (const entry of kernelResults) {
    if (entry.status === 'PASS') {
      passedCount += 1;
    } else if (entry.status === 'FAIL') {
      failedCount += 1;
    } else if (entry.status === 'DECLINED') {
      declinedCount += 1;
    } else {
      skippedCount += 1;
    }
  }

  return {
    schema_version: '1.0.0',
    dry_run: options.dryRun,
    target_module: options.targetModule,
    declarations: [...options.declarations],
    lean_toolchain: toolchain.specification,
    toolchain_binary_directory: toolchain.toolchainBinaryDirectory,
    mimalloc_generic_collect: '1000000',
    jobs: options.jobs,
    allow_missing_kernels: options.allowMissingKernels,
    challenge_module: options.challengeModule,
    export_artifact: exportArtifact,
    challenge_export_artifact: challengeExportArtifact,
    passed: failedCount === 0 && declinedCount === 0,
    passed_count: passedCount,
    failed_count: failedCount,
    declined_count: declinedCount,
    skipped_count: skippedCount,
    total_wall_milliseconds: totalWallMilliseconds,
    kernel_results: kernelResults,
  };
}

main().catch((error: unknown) => {
  const message = error instanceof Error ? error.message : String(error);
  process.stderr.write(`check-multi-kernel error: ${message}\n`);
  process.exitCode = 1;
});
