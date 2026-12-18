/**
 * Self-contained MIT/Sutherland-style verification dossier generator and
 * fail-closed certificate verifier for `@cluesurf/work`.
 *
 * Computes cryptographic SHA-256 digests of the toolchain pin, manifests, and
 * Lean source tree, generates a Lean 4 `CommandElabM` inspector that emits
 * `pp.all true` + `pp.universes true` fully-elaborated types, `Lean.collectAxioms`
 * dependency sets, and transitive `Work.*` type/value definition cones, and
 * enforces strict standard-axiom closure (`{propext, Quot.sound, Classical.choice}`).
 */

import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import {
  existsSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  statSync,
  writeFileSync,
} from 'node:fs';
import { homedir } from 'node:os';
import { dirname, join, relative, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';

const SCRIPT_DIRECTORY = dirname(fileURLToPath(import.meta.url));
const REPOSITORY_ROOT = resolve(SCRIPT_DIRECTORY, '..');
const LEAN_SOURCE_ROOT = join(REPOSITORY_ROOT, 'base', 'lean');
const TEMPORARY_DIRECTORY = join(REPOSITORY_ROOT, 'tmp');

const PERMITTED_STANDARD_AXIOMS: readonly string[] = [
  'Classical.choice',
  'Quot.sound',
  'propext',
];

const PERMITTED_STANDARD_AXIOM_SET = new Set<string>(PERMITTED_STANDARD_AXIOMS);

interface ParsedOptions {
  readonly targetModule: string;
  readonly outputPath: string;
  readonly checkPath: string | null;
  readonly inspectorScriptPath: string;
  readonly writeOnlyLeanCheck: boolean;
  readonly includeAllTheorems: boolean;
  readonly outputJson: boolean;
  readonly showHelp: boolean;
}

interface ToolchainResolution {
  readonly specification: string;
  readonly folderName: string;
  readonly elanHome: string;
  readonly toolchainRoot: string;
  readonly toolchainBinaryDirectory: string;
  readonly lakeExecutable: string;
  readonly leanExecutable: string;
}

interface FileDigestEntry {
  readonly path: string;
  readonly module_name?: string;
  readonly bytes: number;
  readonly sha256: string;
}

interface RawLeanTheoremInspection {
  readonly name: string;
  readonly module: string;
  readonly level_parameters: readonly string[];
  readonly fully_elaborated_type: string;
  readonly axioms: readonly string[];
  readonly direct_work_type_dependencies: readonly string[];
  readonly direct_work_value_dependencies: readonly string[];
  readonly transitive_work_type_cone: readonly string[];
  readonly transitive_work_value_cone: readonly string[];
}

interface RawLeanConeDefinition {
  readonly name: string;
  readonly module: string;
  readonly kind: string;
  readonly level_parameters: readonly string[];
  readonly fully_elaborated_type: string;
  readonly direct_type_dependencies: readonly string[];
  readonly direct_value_dependencies: readonly string[];
}

interface RawLeanInspectionPayload {
  readonly target_module: string;
  readonly theorem_count: number;
  readonly definition_cone_count: number;
  readonly theorems: readonly RawLeanTheoremInspection[];
  readonly work_definition_cone: readonly RawLeanConeDefinition[];
}

interface CertifiedTheoremRecord {
  readonly name: string;
  readonly module: string;
  readonly level_parameters: readonly string[];
  readonly fully_elaborated_type: string;
  readonly elaborated_type_sha256: string;
  readonly axioms: readonly string[];
  readonly standard_axioms_only: boolean;
  readonly direct_work_type_dependencies: readonly string[];
  readonly direct_work_value_dependencies: readonly string[];
  readonly transitive_work_type_cone: readonly string[];
  readonly transitive_work_value_cone: readonly string[];
  readonly theorem_cone_sha256: string;
}

interface WorkVerificationDossierBody {
  readonly schema_version: string;
  readonly target_module: string;
  readonly theorem_filter: 'headline_thm_prefix' | 'all_public_theorems';
  readonly lean_toolchain: string;
  readonly permitted_axioms: readonly string[];
  readonly manifest_digests: readonly FileDigestEntry[];
  readonly source_digests: readonly FileDigestEntry[];
  readonly source_tree_sha256: string;
  readonly theorem_count: number;
  readonly definition_cone_count: number;
  readonly all_axioms_standard: boolean;
  readonly canonical_cone_sha256: string;
  readonly theorems: readonly CertifiedTheoremRecord[];
  readonly work_definition_cone: readonly RawLeanConeDefinition[];
}

interface WorkVerificationDossier extends WorkVerificationDossierBody {
  readonly dossier_sha256: string;
}

interface WriteOnlyCheckReport {
  readonly schema_version: string;
  readonly mode: 'write_only_lean_check';
  readonly target_module: string;
  readonly lean_toolchain: string;
  readonly toolchain_binary_directory: string;
  readonly lake_executable_exists: boolean;
  readonly lean_executable_exists: boolean;
  readonly inspector_script_path: string;
  readonly inspector_script_sha256: string;
  readonly manifest_digest_count: number;
  readonly source_file_count: number;
  readonly source_tree_sha256: string;
  readonly check_mode_status: 'not_requested' | 'manifest_and_source_matched' | 'mismatch';
  readonly check_mismatches: readonly string[];
}

function compareCodeUnits(left: string, right: string): number {
  if (left < right) {
    return -1;
  }
  if (left > right) {
    return 1;
  }
  return 0;
}

function canonicalJson(value: unknown): string {
  if (value === null) {
    return 'null';
  }
  switch (typeof value) {
    case 'boolean':
      return value ? 'true' : 'false';
    case 'number':
      if (!Number.isFinite(value)) {
        throw new RangeError(`canonicalJson cannot serialize non-finite number: ${value}`);
      }
      return Object.is(value, -0) ? '0' : JSON.stringify(value);
    case 'string':
      return JSON.stringify(value);
    case 'bigint':
      throw new TypeError('canonicalJson cannot serialize bigint directly');
    case 'object': {
      if (Array.isArray(value)) {
        const serializedItems = value.map((item: unknown) => (
          item === undefined ? 'null' : canonicalJson(item)
        ));
        return `[${serializedItems.join(',')}]`;
      }
      const record = value as Record<string, unknown>;
      const sortedKeys = Object.keys(record).sort(compareCodeUnits);
      const serializedFields: string[] = [];
      for (const key of sortedKeys) {
        const fieldValue = record[key];
        if (fieldValue === undefined) {
          continue;
        }
        serializedFields.push(`${JSON.stringify(key)}:${canonicalJson(fieldValue)}`);
      }
      return `{${serializedFields.join(',')}}`;
    }
    default:
      throw new TypeError(`canonicalJson cannot serialize value of type ${typeof value}`);
  }
}

function sha256Hex(content: string | Uint8Array): string {
  return createHash('sha256').update(content).digest('hex');
}

function printUsage(): void {
  const lines = [
    'Usage: node --experimental-strip-types task/verify-work-dossier.ts [options]',
    '',
    'Options:',
    '  --module <Work.Foo>         Target Lean module to inspect (default: Work)',
    '  --output <FilePath>         Output JSON dossier path (default: tmp/work-verification-dossier.json)',
    '  --check <FilePath>          Verify freshly computed certificate against an existing dossier JSON',
    '  --write-only-lean-check     Compute source digests and write tmp/work-dossier-inspect.lean without invoking lake',
    '  --all-theorems              Inspect all public theorems in scope instead of only thm_* headlines',
    '  --inspector-script <Path>   Override generated Lean inspector path (default: tmp/work-dossier-inspect.lean)',
    '  --json                      Print structured JSON summary to stdout',
    '  --help                      Print this help message',
  ];
  process.stdout.write(`${lines.join('\n')}\n`);
}

function parseCommandLine(commandArguments: readonly string[]): ParsedOptions {
  let targetModule = 'Work';
  let outputPath = join(TEMPORARY_DIRECTORY, 'work-verification-dossier.json');
  let checkPath: string | null = null;
  let inspectorScriptPath = join(TEMPORARY_DIRECTORY, 'work-dossier-inspect.lean');
  let writeOnlyLeanCheck = false;
  let includeAllTheorems = false;
  let outputJson = false;
  let showHelp = false;

  for (let index = 0; index < commandArguments.length; index += 1) {
    const token = commandArguments[index];
    if (token === undefined || token === '--') {
      continue;
    }
    if (token === '--help') {
      showHelp = true;
    } else if (token === '--write-only-lean-check') {
      writeOnlyLeanCheck = true;
    } else if (token === '--all-theorems') {
      includeAllTheorems = true;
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
    } else if (token === '--output') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --output');
      }
      outputPath = resolve(REPOSITORY_ROOT, value);
      index += 1;
    } else if (token.startsWith('--output=')) {
      outputPath = resolve(REPOSITORY_ROOT, token.slice('--output='.length));
    } else if (token === '--check') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --check');
      }
      checkPath = resolve(REPOSITORY_ROOT, value);
      index += 1;
    } else if (token.startsWith('--check=')) {
      checkPath = resolve(REPOSITORY_ROOT, token.slice('--check='.length));
    } else if (token === '--inspector-script') {
      const value = commandArguments[index + 1];
      if (value === undefined || value.startsWith('--')) {
        throw new Error('Missing value for --inspector-script');
      }
      inspectorScriptPath = resolve(REPOSITORY_ROOT, value);
      index += 1;
    } else if (token.startsWith('--inspector-script=')) {
      inspectorScriptPath = resolve(REPOSITORY_ROOT, token.slice('--inspector-script='.length));
    } else {
      throw new Error(`Unknown option: ${token}`);
    }
  }

  if (!/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/.test(targetModule)) {
    throw new Error(`Invalid Lean module identifier: ${targetModule}`);
  }

  return {
    targetModule,
    outputPath,
    checkPath,
    inspectorScriptPath,
    writeOnlyLeanCheck,
    includeAllTheorems,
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
  return {
    specification,
    folderName,
    elanHome,
    toolchainRoot,
    toolchainBinaryDirectory,
    lakeExecutable: join(toolchainBinaryDirectory, 'lake'),
    leanExecutable: join(toolchainBinaryDirectory, 'lean'),
  };
}

function collectLeanFiles(directoryPath: string): string[] {
  const entries = readdirSync(directoryPath).sort(compareCodeUnits);
  const results: string[] = [];
  for (const entryName of entries) {
    const fullPath = join(directoryPath, entryName);
    const stats = statSync(fullPath);
    if (stats.isDirectory()) {
      results.push(...collectLeanFiles(fullPath));
    } else if (stats.isFile() && entryName.endsWith('.lean')) {
      results.push(fullPath);
    }
  }
  return results;
}

function deriveModuleName(filePath: string): string {
  const relativePath = relative(LEAN_SOURCE_ROOT, filePath);
  return relativePath.replace(/\.lean$/, '').split(sep).join('.');
}

function digestFile(filePath: string, moduleName?: string): FileDigestEntry {
  const bytes = readFileSync(filePath);
  const entry: FileDigestEntry = {
    path: relative(REPOSITORY_ROOT, filePath),
    bytes: bytes.byteLength,
    sha256: sha256Hex(bytes),
  };
  if (moduleName !== undefined) {
    return {
      ...entry,
      module_name: moduleName,
    };
  }
  return entry;
}

function computeManifestAndSourceDigests(targetModule: string): {
  readonly manifestDigests: FileDigestEntry[];
  readonly sourceDigests: FileDigestEntry[];
  readonly sourceTreeSha256: string;
} {
  const manifestPaths = [
    join(REPOSITORY_ROOT, 'lean-toolchain'),
    join(REPOSITORY_ROOT, 'lakefile.toml'),
    join(REPOSITORY_ROOT, 'lake-manifest.json'),
  ];
  const manifestDigests: FileDigestEntry[] = [];
  for (const filePath of manifestPaths) {
    if (!existsSync(filePath)) {
      throw new Error(`Required Lean manifest file missing: ${filePath}`);
    }
    manifestDigests.push(digestFile(filePath));
  }

  const allLeanFiles = collectLeanFiles(LEAN_SOURCE_ROOT);
  const targetLeanFile = join(LEAN_SOURCE_ROOT, ...targetModule.split('.')) + '.lean';
  if (!existsSync(targetLeanFile)) {
    throw new Error(
      `Target module ${targetModule} does not correspond to a Lean source file at ${targetLeanFile}`,
    );
  }

  const sourceDigests = allLeanFiles
    .map((filePath) => digestFile(filePath, deriveModuleName(filePath)))
    .sort((left, right) => compareCodeUnits(left.path, right.path));

  const sourceTreeSha256 = sha256Hex(
    canonicalJson({
      manifest_digests: manifestDigests,
      source_digests: sourceDigests,
    }),
  );

  return {
    manifestDigests,
    sourceDigests,
    sourceTreeSha256,
  };
}

function buildLeanInspectorSource(
  targetModule: string,
  rawInspectionOutputPath: string,
  includeAllTheorems: boolean,
): string {
  const includeAllLiteral = includeAllTheorems ? 'true' : 'false';
  const outputPathLiteral = JSON.stringify(rawInspectionOutputPath);

  return [
    'import Lean',
    `import ${targetModule}`,
    '',
    'open Lean Elab Command',
    '',
    'namespace WorkDossierInspect',
    '',
    'def isWorkModule (moduleName : Name) : Bool :=',
    '  moduleName == `Work || moduleName.getRoot == `Work',
    '',
    'def isTargetScope (targetModule : Name) (moduleName : Name) : Bool :=',
    '  if targetModule == `Work then',
    '    isWorkModule moduleName',
    '  else',
    '    moduleName == targetModule || targetModule.isPrefixOf moduleName',
    '',
    'def isSelectedTheorem (includeAll : Bool) (constantName : Name) : Bool :=',
    '  if includeAll then',
    '    true',
    '  else',
    '    match constantName with',
    '    | .str _ suffix => suffix.startsWith "thm_"',
    '    | _ => false',
    '',
    'def kindOf (environment : Environment) (constantInfo : ConstantInfo) : String :=',
    '  match constantInfo with',
    '  | .axiomInfo _ => "axiom"',
    '  | .defnInfo _ => "def"',
    '  | .thmInfo _ => "theorem"',
    '  | .opaqueInfo _ => "opaque"',
    '  | .quotInfo _ => "quot"',
    '  | .inductInfo _ =>',
    '    if isClass environment constantInfo.name then "class"',
    '    else if isStructure environment constantInfo.name then "structure"',
    '    else "inductive"',
    '  | .ctorInfo _ => "ctor"',
    '  | .recInfo _ => "recursor"',
    '',
    'def collectTransitiveWorkCone (environment : Environment) (roots : Array Name) : Array Name := Id.run do',
    '  let moduleNames := environment.header.moduleNames',
    '  let mut visited : NameSet := {}',
    '  let mut stack : Array Name := roots',
    '  let mut workConstants : Array Name := #[]',
    '  while !stack.isEmpty do',
    '    let current := stack.back!',
    '    stack := stack.pop',
    '    if visited.contains current then',
    '      continue',
    '    visited := visited.insert current',
    '    let some constantInfo := environment.find? current | continue',
    '    let some moduleIndex := environment.getModuleIdxFor? current | continue',
    '    let moduleName := moduleNames[moduleIndex.toNat]!',
    '    if isWorkModule moduleName then',
    '      workConstants := workConstants.push current',
    '      for dependency in constantInfo.getUsedConstantsAsSet.toArray do',
    '        if !visited.contains dependency then',
    '          stack := stack.push dependency',
    '  return workConstants.qsort Name.lt',
    '',
    'def prettyElaboratedType (expression : Expr) : CommandElabM String := do',
    '  liftTermElabM do',
    '    withOptions (fun options =>',
    '      (options.setBool `pp.all true).setBool `pp.universes true) do',
    '      let formatted ← PrettyPrinter.ppExpr expression',
    '      pure (formatted.pretty 120)',
    '',
    'def inspect (targetModule : Name) (outputPath : String) (includeAll : Bool) : CommandElabM Unit := do',
    '  let environment ← getEnv',
    '  let privateEnvironment := environment.setExporting false',
    '  let moduleNames := environment.header.moduleNames',
    '  let mut theoremEntries : Array (Name × Name × ConstantInfo) := #[]',
    '  for (constantName, constantInfo) in environment.constants.map₁.toList do',
    '    if isPrivateName constantName then',
    '      continue',
    '    if constantName.isInternalDetail then',
    '      continue',
    '    let some moduleIndex := environment.getModuleIdxFor? constantName | continue',
    '    let moduleName := moduleNames[moduleIndex.toNat]!',
    '    unless isTargetScope targetModule moduleName do',
    '      continue',
    '    match constantInfo with',
    '    | .thmInfo _ =>',
    '      if isSelectedTheorem includeAll constantName then',
    '        theoremEntries := theoremEntries.push (constantName, moduleName, constantInfo)',
    '    | _ => pure ()',
    '  theoremEntries := theoremEntries.qsort (fun left right => Name.lt left.1 right.1)',
    '  let mut theoremJsonItems : Array Json := #[]',
    '  let mut coneDefinitionNames : NameSet := {}',
    '  for (constantName, moduleName, constantInfo) in theoremEntries do',
    '    let fullyElaboratedType ← prettyElaboratedType constantInfo.type',
    '    let collectedAxioms ← Lean.collectAxioms constantName',
    '    let sortedAxioms := collectedAxioms.qsort Name.lt |>.map toString',
    '    let typeDependencySet := constantInfo.type.getUsedConstantsAsSet',
    '    let allDependencySet := constantInfo.getUsedConstantsAsSet',
    '    let mut typeWorkDependencies : Array Name := #[]',
    '    let mut valueWorkDependencies : Array Name := #[]',
    '    for dependency in typeDependencySet.toArray do',
    '      if let some dependencyModuleIndex := privateEnvironment.getModuleIdxFor? dependency then',
    '        if isWorkModule moduleNames[dependencyModuleIndex.toNat]! then',
    '          typeWorkDependencies := typeWorkDependencies.push dependency',
    '    for dependency in allDependencySet.toArray do',
    '      unless typeDependencySet.contains dependency do',
    '        if let some dependencyModuleIndex := privateEnvironment.getModuleIdxFor? dependency then',
    '          if isWorkModule moduleNames[dependencyModuleIndex.toNat]! then',
    '            valueWorkDependencies := valueWorkDependencies.push dependency',
    '    typeWorkDependencies := typeWorkDependencies.qsort Name.lt',
    '    valueWorkDependencies := valueWorkDependencies.qsort Name.lt',
    '    let transitiveTypeCone := collectTransitiveWorkCone privateEnvironment typeWorkDependencies',
    '    let transitiveValueCone := collectTransitiveWorkCone privateEnvironment (typeWorkDependencies ++ valueWorkDependencies)',
    '    for workName in transitiveValueCone do',
    '      coneDefinitionNames := coneDefinitionNames.insert workName',
    '    theoremJsonItems := theoremJsonItems.push <| Json.mkObj [',
    '      ("name", toJson (toString constantName)),',
    '      ("module", toJson (toString moduleName)),',
    '      ("level_parameters", toJson (constantInfo.levelParams.map toString)),',
    '      ("fully_elaborated_type", toJson fullyElaboratedType),',
    '      ("axioms", toJson sortedAxioms),',
    '      ("direct_work_type_dependencies", toJson (typeWorkDependencies.map toString)),',
    '      ("direct_work_value_dependencies", toJson (valueWorkDependencies.map toString)),',
    '      ("transitive_work_type_cone", toJson (transitiveTypeCone.map toString)),',
    '      ("transitive_work_value_cone", toJson (transitiveValueCone.map toString))',
    '    ]',
    '  let sortedConeNames := coneDefinitionNames.toArray.qsort Name.lt',
    '  let mut coneJsonItems : Array Json := #[]',
    '  for workName in sortedConeNames do',
    '    let some constantInfo := privateEnvironment.find? workName | continue',
    '    let some moduleIndex := privateEnvironment.getModuleIdxFor? workName | continue',
    '    let moduleName := moduleNames[moduleIndex.toNat]!',
    '    let fullyElaboratedType ← prettyElaboratedType constantInfo.type',
    '    let typeDependencySet := constantInfo.type.getUsedConstantsAsSet',
    '    let allDependencySet := constantInfo.getUsedConstantsAsSet',
    '    let directTypeDependencies := typeDependencySet.toArray.qsort Name.lt |>.map toString',
    '    let mut directValueDependencies : Array Name := #[]',
    '    for dependency in allDependencySet.toArray do',
    '      unless typeDependencySet.contains dependency do',
    '        directValueDependencies := directValueDependencies.push dependency',
    '    coneJsonItems := coneJsonItems.push <| Json.mkObj [',
    '      ("name", toJson (toString workName)),',
    '      ("module", toJson (toString moduleName)),',
    '      ("kind", toJson (kindOf privateEnvironment constantInfo)),',
    '      ("level_parameters", toJson (constantInfo.levelParams.map toString)),',
    '      ("fully_elaborated_type", toJson fullyElaboratedType),',
    '      ("direct_type_dependencies", toJson directTypeDependencies),',
    '      ("direct_value_dependencies", toJson (directValueDependencies.qsort Name.lt |>.map toString))',
    '    ]',
    '  let payload := Json.mkObj [',
    '    ("target_module", toJson (toString targetModule)),',
    '    ("theorem_count", toJson theoremJsonItems.size),',
    '    ("definition_cone_count", toJson coneJsonItems.size),',
    '    ("theorems", Json.arr theoremJsonItems),',
    '    ("work_definition_cone", Json.arr coneJsonItems)',
    '  ]',
    '  IO.FS.writeFile outputPath (payload.compress ++ "\\n")',
    '  IO.println s!"work-dossier-inspect: {theoremJsonItems.size} theorems, {coneJsonItems.size} cone constants"',
    '',
    'end WorkDossierInspect',
    '',
    `#eval WorkDossierInspect.inspect \`${targetModule} ${outputPathLiteral} ${includeAllLiteral}`,
    '',
  ].join('\n');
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

function buildDossierFromRawInspection(
  rawInspection: RawLeanInspectionPayload,
  toolchain: ToolchainResolution,
  includeAllTheorems: boolean,
  manifestDigests: readonly FileDigestEntry[],
  sourceDigests: readonly FileDigestEntry[],
  sourceTreeSha256: string,
): { readonly dossier: WorkVerificationDossier; readonly axiomViolations: string[] } {
  const sortedConeDefinitions = [...rawInspection.work_definition_cone].sort(
    (left, right) => compareCodeUnits(left.name, right.name),
  );
  const coneDefinitionByName = new Map<string, RawLeanConeDefinition>();
  for (const definition of sortedConeDefinitions) {
    coneDefinitionByName.set(definition.name, definition);
  }

  const axiomViolations: string[] = [];
  const certifiedTheorems: CertifiedTheoremRecord[] = [];
  const sortedRawTheorems = [...rawInspection.theorems].sort(
    (left, right) => compareCodeUnits(left.name, right.name),
  );

  for (const theorem of sortedRawTheorems) {
    const sortedAxioms = [...theorem.axioms].sort(compareCodeUnits);
    const forbiddenAxioms = sortedAxioms.filter(
      (axiomName) => !PERMITTED_STANDARD_AXIOM_SET.has(axiomName),
    );
    if (forbiddenAxioms.length > 0) {
      axiomViolations.push(
        `${theorem.name} (${theorem.module}) uses unpermitted axiom(s): ${forbiddenAxioms.join(', ')}`,
      );
    }

    const sortedTypeDependencies = [...theorem.direct_work_type_dependencies].sort(compareCodeUnits);
    const sortedValueDependencies = [...theorem.direct_work_value_dependencies].sort(compareCodeUnits);
    const sortedTypeCone = [...theorem.transitive_work_type_cone].sort(compareCodeUnits);
    const sortedValueCone = [...theorem.transitive_work_value_cone].sort(compareCodeUnits);
    const theoremConeDefinitions = sortedValueCone
      .map((name) => coneDefinitionByName.get(name))
      .filter((entry): entry is RawLeanConeDefinition => entry !== undefined);

    const elaboratedTypeSha256 = sha256Hex(theorem.fully_elaborated_type);
    const theoremConeSha256 = sha256Hex(
      canonicalJson({
        name: theorem.name,
        module: theorem.module,
        level_parameters: theorem.level_parameters,
        fully_elaborated_type: theorem.fully_elaborated_type,
        axioms: sortedAxioms,
        transitive_work_type_cone: sortedTypeCone,
        transitive_work_value_cone: sortedValueCone,
        cone_definitions: theoremConeDefinitions,
      }),
    );

    certifiedTheorems.push({
      name: theorem.name,
      module: theorem.module,
      level_parameters: theorem.level_parameters,
      fully_elaborated_type: theorem.fully_elaborated_type,
      elaborated_type_sha256: elaboratedTypeSha256,
      axioms: sortedAxioms,
      standard_axioms_only: forbiddenAxioms.length === 0,
      direct_work_type_dependencies: sortedTypeDependencies,
      direct_work_value_dependencies: sortedValueDependencies,
      transitive_work_type_cone: sortedTypeCone,
      transitive_work_value_cone: sortedValueCone,
      theorem_cone_sha256: theoremConeSha256,
    });
  }

  const canonicalConeSha256 = sha256Hex(
    canonicalJson({
      theorems: certifiedTheorems.map((theorem) => ({
        name: theorem.name,
        module: theorem.module,
        level_parameters: theorem.level_parameters,
        fully_elaborated_type: theorem.fully_elaborated_type,
        axioms: theorem.axioms,
        theorem_cone_sha256: theorem.theorem_cone_sha256,
      })),
      work_definition_cone: sortedConeDefinitions,
    }),
  );

  const body: WorkVerificationDossierBody = {
    schema_version: '1.0.0',
    target_module: rawInspection.target_module,
    theorem_filter: includeAllTheorems ? 'all_public_theorems' : 'headline_thm_prefix',
    lean_toolchain: toolchain.specification,
    permitted_axioms: PERMITTED_STANDARD_AXIOMS,
    manifest_digests: manifestDigests,
    source_digests: sourceDigests,
    source_tree_sha256: sourceTreeSha256,
    theorem_count: certifiedTheorems.length,
    definition_cone_count: sortedConeDefinitions.length,
    all_axioms_standard: axiomViolations.length === 0,
    canonical_cone_sha256: canonicalConeSha256,
    theorems: certifiedTheorems,
    work_definition_cone: sortedConeDefinitions,
  };

  const dossierSha256 = sha256Hex(canonicalJson(body));
  return {
    dossier: {
      ...body,
      dossier_sha256: dossierSha256,
    },
    axiomViolations,
  };
}

function verifyEmbeddedDossierIntegrity(existing: WorkVerificationDossier): string[] {
  const mismatches: string[] = [];
  const record = existing as unknown as Record<string, unknown>;
  const stripped: Record<string, unknown> = {};
  for (const key of Object.keys(record)) {
    if (key !== 'dossier_sha256') {
      stripped[key] = record[key];
    }
  }
  const recomputed = sha256Hex(canonicalJson(stripped));
  if (existing.dossier_sha256 !== recomputed) {
    mismatches.push(
      `Existing dossier internal digest mismatch: recorded ${existing.dossier_sha256}, computed ${recomputed}`,
    );
  }
  return mismatches;
}

function compareDossiers(
  recorded: WorkVerificationDossier,
  fresh: WorkVerificationDossier,
): string[] {
  const mismatches: string[] = [...verifyEmbeddedDossierIntegrity(recorded)];

  if (recorded.lean_toolchain !== fresh.lean_toolchain) {
    mismatches.push(
      `Toolchain mismatch: recorded ${recorded.lean_toolchain}, current ${fresh.lean_toolchain}`,
    );
  }
  if (recorded.target_module !== fresh.target_module) {
    mismatches.push(
      `Target module mismatch: recorded ${recorded.target_module}, current ${fresh.target_module}`,
    );
  }
  if (recorded.source_tree_sha256 !== fresh.source_tree_sha256) {
    mismatches.push(
      `Source tree digest mismatch: recorded ${recorded.source_tree_sha256}, current ${fresh.source_tree_sha256}`,
    );
  }
  if (recorded.canonical_cone_sha256 !== fresh.canonical_cone_sha256) {
    mismatches.push(
      `Canonical cone digest mismatch: recorded ${recorded.canonical_cone_sha256}, current ${fresh.canonical_cone_sha256}`,
    );
  }

  const freshByName = new Map<string, CertifiedTheoremRecord>();
  for (const theorem of fresh.theorems) {
    freshByName.set(theorem.name, theorem);
  }
  const recordedByName = new Map<string, CertifiedTheoremRecord>();
  for (const theorem of recorded.theorems) {
    recordedByName.set(theorem.name, theorem);
  }

  for (const recordedTheorem of recorded.theorems) {
    const freshTheorem = freshByName.get(recordedTheorem.name);
    if (freshTheorem === undefined) {
      mismatches.push(`Recorded theorem missing in current build: ${recordedTheorem.name}`);
      continue;
    }
    if (recordedTheorem.fully_elaborated_type !== freshTheorem.fully_elaborated_type) {
      mismatches.push(
        `Elaborated pp.all type drifted for ${recordedTheorem.name}`,
      );
    }
    if (recordedTheorem.theorem_cone_sha256 !== freshTheorem.theorem_cone_sha256) {
      mismatches.push(
        `Transitive definition cone digest drifted for ${recordedTheorem.name}`,
      );
    }
    if (canonicalJson(recordedTheorem.axioms) !== canonicalJson(freshTheorem.axioms)) {
      mismatches.push(
        `Axiom set drifted for ${recordedTheorem.name}: recorded [${recordedTheorem.axioms.join(', ')}], current [${freshTheorem.axioms.join(', ')}]`,
      );
    }
  }

  for (const freshTheorem of fresh.theorems) {
    if (!recordedByName.has(freshTheorem.name)) {
      mismatches.push(`New theorem not present in recorded dossier: ${freshTheorem.name}`);
    }
  }

  return mismatches;
}

function main(): void {
  const options = parseCommandLine(process.argv.slice(2));
  if (options.showHelp) {
    printUsage();
    return;
  }

  mkdirSync(TEMPORARY_DIRECTORY, { recursive: true });
  mkdirSync(dirname(options.outputPath), { recursive: true });
  mkdirSync(dirname(options.inspectorScriptPath), { recursive: true });

  const toolchain = resolvePinnedToolchain();
  const { manifestDigests, sourceDigests, sourceTreeSha256 } = computeManifestAndSourceDigests(
    options.targetModule,
  );

  const rawInspectionOutputPath = join(
    TEMPORARY_DIRECTORY,
    `work-dossier-raw-${options.targetModule.replace(/[^A-Za-z0-9_-]/g, '_')}.json`,
  );
  const inspectorSource = buildLeanInspectorSource(
    options.targetModule,
    rawInspectionOutputPath,
    options.includeAllTheorems,
  );
  writeFileSync(options.inspectorScriptPath, inspectorSource, 'utf8');

  if (options.writeOnlyLeanCheck) {
    let checkStatus: WriteOnlyCheckReport['check_mode_status'] = 'not_requested';
    const checkMismatches: string[] = [];
    if (options.checkPath !== null) {
      if (!existsSync(options.checkPath)) {
        checkStatus = 'mismatch';
        checkMismatches.push(`Recorded dossier not found: ${options.checkPath}`);
      } else {
        const recorded = JSON.parse(
          readFileSync(options.checkPath, 'utf8'),
        ) as WorkVerificationDossier;
        checkMismatches.push(...verifyEmbeddedDossierIntegrity(recorded));
        if (recorded.lean_toolchain !== toolchain.specification) {
          checkMismatches.push(
            `Toolchain mismatch: recorded ${recorded.lean_toolchain}, current ${toolchain.specification}`,
          );
        }
        if (recorded.source_tree_sha256 !== sourceTreeSha256) {
          checkMismatches.push(
            `Source tree digest mismatch: recorded ${recorded.source_tree_sha256}, current ${sourceTreeSha256}`,
          );
        }
        checkStatus = checkMismatches.length === 0 ? 'manifest_and_source_matched' : 'mismatch';
      }
    }

    const dryReport: WriteOnlyCheckReport = {
      schema_version: '1.0.0',
      mode: 'write_only_lean_check',
      target_module: options.targetModule,
      lean_toolchain: toolchain.specification,
      toolchain_binary_directory: toolchain.toolchainBinaryDirectory,
      lake_executable_exists: existsSync(toolchain.lakeExecutable),
      lean_executable_exists: existsSync(toolchain.leanExecutable),
      inspector_script_path: options.inspectorScriptPath,
      inspector_script_sha256: sha256Hex(inspectorSource),
      manifest_digest_count: manifestDigests.length,
      source_file_count: sourceDigests.length,
      source_tree_sha256: sourceTreeSha256,
      check_mode_status: checkStatus,
      check_mismatches: checkMismatches,
    };

    if (options.outputJson) {
      process.stdout.write(`${JSON.stringify(dryReport, null, 2)}\n`);
    } else {
      const lines = [
        'Work Verification Dossier Dry-Run (--write-only-lean-check)',
        `Target module: ${dryReport.target_module}`,
        `Pinned toolchain: ${dryReport.lean_toolchain} (${dryReport.toolchain_binary_directory})`,
        `Toolchain binaries: lake=${dryReport.lake_executable_exists ? 'ok' : 'missing'}, lean=${dryReport.lean_executable_exists ? 'ok' : 'missing'}`,
        `Inspector script written: ${dryReport.inspector_script_path} (sha256=${dryReport.inspector_script_sha256.slice(0, 16)}...)`,
        `Hashed files: ${dryReport.manifest_digest_count} manifests, ${dryReport.source_file_count} Lean source files`,
        `Source tree SHA-256: ${dryReport.source_tree_sha256}`,
      ];
      if (checkStatus !== 'not_requested') {
        lines.push(`Check status: ${checkStatus}`);
        for (const mismatch of checkMismatches) {
          lines.push(`  [MISMATCH] ${mismatch}`);
        }
      }
      process.stdout.write(`${lines.join('\n')}\n`);
    }

    if (
      !dryReport.lake_executable_exists
      || !dryReport.lean_executable_exists
      || checkStatus === 'mismatch'
    ) {
      process.exitCode = 1;
    }
    return;
  }

  if (!existsSync(toolchain.lakeExecutable) || !existsSync(toolchain.leanExecutable)) {
    throw new Error(
      `Pinned Lean toolchain binaries not found at ${toolchain.toolchainBinaryDirectory} (expected ${toolchain.specification})`,
    );
  }

  const pinnedEnvironment = buildPinnedEnvironment(toolchain);
  const startMilliseconds = Date.now();
  const childResult = spawnSync(
    toolchain.lakeExecutable,
    ['env', toolchain.leanExecutable, options.inspectorScriptPath],
    {
      cwd: REPOSITORY_ROOT,
      env: pinnedEnvironment,
      encoding: 'utf8',
      maxBuffer: 64 * 1024 * 1024,
    },
  );
  const elapsedMilliseconds = Date.now() - startMilliseconds;

  if (childResult.error !== undefined) {
    throw childResult.error;
  }
  if (childResult.status !== 0) {
    const combinedOutput = `${childResult.stdout ?? ''}\n${childResult.stderr ?? ''}`.trim();
    throw new Error(
      `Pinned Lean inspector exited with status ${childResult.status ?? -1}:\n${combinedOutput}`,
    );
  }
  if (!existsSync(rawInspectionOutputPath)) {
    throw new Error(
      `Lean inspector exited 0 but did not write expected output at ${rawInspectionOutputPath}`,
    );
  }

  const rawInspection = JSON.parse(
    readFileSync(rawInspectionOutputPath, 'utf8'),
  ) as RawLeanInspectionPayload;
  const { dossier, axiomViolations } = buildDossierFromRawInspection(
    rawInspection,
    toolchain,
    options.includeAllTheorems,
    manifestDigests,
    sourceDigests,
    sourceTreeSha256,
  );

  if (options.checkPath !== null) {
    if (!existsSync(options.checkPath)) {
      throw new Error(`Recorded dossier file not found for --check: ${options.checkPath}`);
    }
    const recordedDossier = JSON.parse(
      readFileSync(options.checkPath, 'utf8'),
    ) as WorkVerificationDossier;
    const mismatches = [
      ...axiomViolations,
      ...compareDossiers(recordedDossier, dossier),
    ];
    const passed = mismatches.length === 0;
    if (options.outputJson) {
      process.stdout.write(
        `${JSON.stringify({
          passed,
          target_module: dossier.target_module,
          theorem_count: dossier.theorem_count,
          definition_cone_count: dossier.definition_cone_count,
          canonical_cone_sha256: dossier.canonical_cone_sha256,
          dossier_sha256: dossier.dossier_sha256,
          wall_milliseconds: elapsedMilliseconds,
          mismatches,
        }, null, 2)}\n`,
      );
    } else {
      const lines = [
        `Work Verification Dossier Check (${passed ? 'PASS' : 'FAIL'})`,
        `Target module: ${dossier.target_module}`,
        `Checked against: ${options.checkPath}`,
        `Theorems: ${dossier.theorem_count}, Work cone constants: ${dossier.definition_cone_count}`,
        `Canonical cone SHA-256: ${dossier.canonical_cone_sha256}`,
        `Dossier SHA-256: ${dossier.dossier_sha256}`,
        `Wall time: ${(elapsedMilliseconds / 1000).toFixed(2)}s`,
      ];
      if (mismatches.length > 0) {
        lines.push('');
        lines.push('Mismatches:');
        for (const mismatch of mismatches) {
          lines.push(`  [FAIL] ${mismatch}`);
        }
      }
      process.stdout.write(`${lines.join('\n')}\n`);
    }
    if (!passed) {
      process.exitCode = 1;
    }
    return;
  }

  writeFileSync(options.outputPath, `${JSON.stringify(dossier, null, 2)}\n`, 'utf8');

  const passed = axiomViolations.length === 0;
  if (options.outputJson) {
    process.stdout.write(
      `${JSON.stringify({
        passed,
        output_path: options.outputPath,
        target_module: dossier.target_module,
        lean_toolchain: dossier.lean_toolchain,
        theorem_count: dossier.theorem_count,
        definition_cone_count: dossier.definition_cone_count,
        source_file_count: dossier.source_digests.length,
        source_tree_sha256: dossier.source_tree_sha256,
        canonical_cone_sha256: dossier.canonical_cone_sha256,
        dossier_sha256: dossier.dossier_sha256,
        wall_milliseconds: elapsedMilliseconds,
        axiom_violations: axiomViolations,
      }, null, 2)}\n`,
    );
  } else {
    const lines = [
      `Work Verification Dossier Generated (${passed ? 'PASS' : 'FAIL'})`,
      `Target module: ${dossier.target_module}`,
      `Pinned toolchain: ${dossier.lean_toolchain}`,
      `Output path: ${options.outputPath}`,
      `Theorems: ${dossier.theorem_count}, Work cone constants: ${dossier.definition_cone_count}`,
      `Source tree SHA-256: ${dossier.source_tree_sha256}`,
      `Canonical cone SHA-256: ${dossier.canonical_cone_sha256}`,
      `Dossier SHA-256: ${dossier.dossier_sha256}`,
      `Wall time: ${(elapsedMilliseconds / 1000).toFixed(2)}s`,
    ];
    if (axiomViolations.length > 0) {
      lines.push('');
      lines.push('Axiom Violations:');
      for (const violation of axiomViolations) {
        lines.push(`  [FAIL] ${violation}`);
      }
    }
    process.stdout.write(`${lines.join('\n')}\n`);
  }

  if (!passed) {
    process.exitCode = 1;
  }
}

try {
  main();
} catch (error: unknown) {
  const message = error instanceof Error ? error.message : String(error);
  process.stderr.write(`verify-work-dossier error: ${message}\n`);
  process.exitCode = 1;
}
