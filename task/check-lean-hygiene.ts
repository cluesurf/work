/**
 * Static proof-hygiene and external-kernel portability linter for Lean 4 files
 * under `base/lean/`. Strips nested block comments, line comments, and string
 * or character literals before auditing forbidden proof escapes, required file
 * options, and Sutherland EDITS.md external-kernel portability traps.
 */

import { readdirSync, readFileSync, statSync } from 'node:fs';
import { dirname, join, relative, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';

type Severity = 'error' | 'warning' | 'notice';

interface HygieneFinding {
  readonly file_path: string;
  readonly module_name: string;
  readonly line: number;
  readonly column: number;
  readonly severity: Severity;
  readonly category: 'escape' | 'option' | 'portability';
  readonly rule: string;
  readonly message: string;
  readonly recommendation?: string;
  readonly excerpt: string;
}

interface ParsedOptions {
  readonly moduleFilters: string[];
  readonly strictPortability: boolean;
  readonly outputJson: boolean;
  readonly showHelp: boolean;
}

interface FileAuditSummary {
  readonly file_path: string;
  readonly module_name: string;
  readonly is_barrel_only: boolean;
  readonly has_auto_implicit_false: boolean;
  readonly has_relaxed_auto_implicit_false: boolean;
  readonly error_count: number;
  readonly warning_count: number;
  readonly notice_count: number;
}

interface HygieneReport {
  readonly schema_version: string;
  readonly repository_root: string;
  readonly lakefile_auto_implicit_false: boolean;
  readonly lakefile_relaxed_auto_implicit_false: boolean;
  readonly strict_portability: boolean;
  readonly module_filters: readonly string[];
  readonly scanned_file_count: number;
  readonly barrel_file_count: number;
  readonly files_with_auto_implicit_false: number;
  readonly files_with_relaxed_auto_implicit_false: number;
  readonly error_count: number;
  readonly warning_count: number;
  readonly notice_count: number;
  readonly portability_finding_count: number;
  readonly passed: boolean;
  readonly findings: readonly HygieneFinding[];
  readonly files: readonly FileAuditSummary[];
}

const SCRIPT_DIRECTORY = dirname(fileURLToPath(import.meta.url));
const REPOSITORY_ROOT = resolve(SCRIPT_DIRECTORY, '..');
const LEAN_SOURCE_ROOT = join(REPOSITORY_ROOT, 'base', 'lean');

function printUsage(): void {
  const lines = [
    'Usage: node --experimental-strip-types task/check-lean-hygiene.ts [options]',
    '',
    'Options:',
    '  --module <ModuleName>   Filter to one module or prefix (repeatable or comma-separated)',
    '  --strict-portability    Treat Sutherland EDITS.md portability warnings as errors',
    '  --json                  Emit structured JSON report to stdout',
    '  --help                  Print this help message',
  ];
  process.stdout.write(`${lines.join('\n')}\n`);
}

function parseCommandLine(commandArguments: readonly string[]): ParsedOptions {
  const moduleFilters: string[] = [];
  let strictPortability = false;
  let outputJson = false;
  let showHelp = false;

  for (let index = 0; index < commandArguments.length; index += 1) {
    const token = commandArguments[index];
    if (token === undefined || token === '--') {
      continue;
    }
    if (token === '--help') {
      showHelp = true;
    } else if (token === '--strict-portability') {
      strictPortability = true;
    } else if (token === '--json') {
      outputJson = true;
    } else if (token === '--module') {
      const nextValue = commandArguments[index + 1];
      if (nextValue === undefined || nextValue.startsWith('--')) {
        throw new Error('Missing value for --module');
      }
      index += 1;
      for (const piece of nextValue.split(',')) {
        const trimmed = piece.trim();
        if (trimmed.length > 0) {
          moduleFilters.push(trimmed);
        }
      }
    } else if (token.startsWith('--module=')) {
      const value = token.slice('--module='.length);
      for (const piece of value.split(',')) {
        const trimmed = piece.trim();
        if (trimmed.length > 0) {
          moduleFilters.push(trimmed);
        }
      }
    } else {
      throw new Error(`Unknown option: ${token}`);
    }
  }

  return {
    moduleFilters,
    strictPortability,
    outputJson,
    showHelp,
  };
}

function collectLeanFiles(directoryPath: string): string[] {
  const entries = readdirSync(directoryPath).sort();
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
  const withoutExtension = relativePath.replace(/\.lean$/, '');
  return withoutExtension.split(sep).join('.');
}

function matchesModuleFilters(moduleName: string, filters: readonly string[]): boolean {
  if (filters.length === 0) {
    return true;
  }
  for (const filter of filters) {
    if (
      moduleName === filter
      || moduleName.startsWith(`${filter}.`)
      || moduleName === `Work.${filter}`
      || moduleName.startsWith(`Work.${filter}.`)
    ) {
      return true;
    }
  }
  return false;
}

function isLeanIdentifierCharacter(character: string | undefined): boolean {
  if (character === undefined) {
    return false;
  }
  return /[A-Za-z0-9_'₀-₉ₐ-ₜ]/.test(character);
}

/**
 * Replaces Lean line comments (`-- ...`), arbitrarily nested block comments
 * (`/- ... -/`), double-quoted string literals (`"..."`), and standalone
 * character literals (`'a'`, `'\n'`) with spaces while preserving every
 * newline character so line and column offsets remain exact.
 */
function stripLeanCommentsAndLiterals(source: string): string {
  const output: string[] = [];
  const length = source.length;
  let index = 0;

  while (index < length) {
    const current = source[index]!;
    const next = index + 1 < length ? source[index + 1] : undefined;

    // Nested block comment: /- ... -/ (includes /-- and /-!)
    if (current === '/' && next === '-') {
      let depth = 1;
      output.push(' ', ' ');
      index += 2;
      while (index < length && depth > 0) {
        const innerCurrent = source[index]!;
        const innerNext = index + 1 < length ? source[index + 1] : undefined;
        if (innerCurrent === '/' && innerNext === '-') {
          depth += 1;
          output.push(' ', ' ');
          index += 2;
        } else if (innerCurrent === '-' && innerNext === '/') {
          depth -= 1;
          output.push(' ', ' ');
          index += 2;
        } else if (innerCurrent === '\n') {
          output.push('\n');
          index += 1;
        } else {
          output.push(' ');
          index += 1;
        }
      }
      continue;
    }

    // Line comment: -- ... \n
    if (current === '-' && next === '-') {
      output.push(' ', ' ');
      index += 2;
      while (index < length && source[index] !== '\n') {
        output.push(' ');
        index += 1;
      }
      continue;
    }

    // Escaped identifier «...»: preserve verbatim without interpreting quotes or comments inside
    if (current === '«') {
      output.push(current);
      index += 1;
      while (index < length) {
        const inner = source[index]!;
        output.push(inner);
        index += 1;
        if (inner === '»') {
          break;
        }
      }
      continue;
    }

    // Double-quoted string literal "..."
    if (current === '"') {
      output.push(' ');
      index += 1;
      while (index < length) {
        const inner = source[index]!;
        if (inner === '\\' && index + 1 < length) {
          const escaped = source[index + 1]!;
          output.push(' ', escaped === '\n' ? '\n' : ' ');
          index += 2;
          continue;
        }
        if (inner === '"') {
          output.push(' ');
          index += 1;
          break;
        }
        output.push(inner === '\n' ? '\n' : ' ');
        index += 1;
      }
      continue;
    }

    // Character literal 'x' or '\n' (distinct from prime suffixes like x' or c'')
    if (current === "'" && !isLeanIdentifierCharacter(index > 0 ? source[index - 1] : undefined)) {
      if (next === '\\') {
        let cursor = index + 2;
        while (
          cursor < length
          && cursor <= index + 8
          && source[cursor] !== "'"
          && source[cursor] !== '\n'
        ) {
          cursor += 1;
        }
        if (cursor < length && source[cursor] === "'") {
          for (let position = index; position <= cursor; position += 1) {
            output.push(' ');
          }
          index = cursor + 1;
          continue;
        }
      } else if (
        next !== undefined
        && next !== "'"
        && next !== '\n'
        && index + 2 < length
        && source[index + 2] === "'"
      ) {
        output.push(' ', ' ', ' ');
        index += 3;
        continue;
      }
    }

    output.push(current);
    index += 1;
  }

  return output.join('');
}

function buildLineStartOffsets(text: string): number[] {
  const starts: number[] = [0];
  for (let index = 0; index < text.length; index += 1) {
    if (text[index] === '\n') {
      starts.push(index + 1);
    }
  }
  return starts;
}

function offsetToLineColumn(
  lineStarts: readonly number[],
  offset: number,
): { readonly line: number; readonly column: number } {
  let low = 0;
  let high = lineStarts.length - 1;
  while (low <= high) {
    const middle = (low + high) >> 1;
    const startOffset = lineStarts[middle]!;
    if (startOffset <= offset) {
      low = middle + 1;
    } else {
      high = middle - 1;
    }
  }
  const lineIndex = Math.max(0, high);
  const lineStart = lineStarts[lineIndex]!;
  return {
    line: lineIndex + 1,
    column: offset - lineStart + 1,
  };
}

function extractLineExcerpt(rawLines: readonly string[], lineNumber: number): string {
  const rawLine = rawLines[lineNumber - 1] ?? '';
  const trimmed = rawLine.trim();
  return trimmed.length > 140 ? `${trimmed.slice(0, 137)}...` : trimmed;
}

function isPureImportBarrel(strippedSource: string): boolean {
  const meaningfulLines = strippedSource
    .split('\n')
    .map((line) => line.trim())
    .filter((line) => line.length > 0);
  if (meaningfulLines.length === 0) {
    return true;
  }
  return meaningfulLines.every((line) => (
    line === 'module'
    || line === 'prelude'
    || /^(?:(?:public|private|meta)\s+)*import\s+/.test(line)
  ));
}

function parseLakefileOptions(): {
  readonly autoImplicitFalse: boolean;
  readonly relaxedAutoImplicitFalse: boolean;
} {
  const lakefilePath = join(REPOSITORY_ROOT, 'lakefile.toml');
  try {
    const content = readFileSync(lakefilePath, 'utf8');
    return {
      autoImplicitFalse: /^\s*autoImplicit\s*=\s*false\b/m.test(content),
      relaxedAutoImplicitFalse: /^\s*relaxedAutoImplicit\s*=\s*false\b/m.test(content),
    };
  } catch {
    return {
      autoImplicitFalse: false,
      relaxedAutoImplicitFalse: false,
    };
  }
}

interface ForbiddenEscapeRule {
  readonly rule: string;
  readonly pattern: RegExp;
  readonly message: string;
}

const FORBIDDEN_ESCAPE_RULES: readonly ForbiddenEscapeRule[] = [
  {
    rule: 'forbidden_sorry',
    pattern: /(?<![A-Za-z0-9_'.])sorry(?![A-Za-z0-9_'])/g,
    message: 'Forbidden proof escape `sorry` found in Lean source',
  },
  {
    rule: 'forbidden_admit',
    pattern: /(?<![A-Za-z0-9_'.])admit(?![A-Za-z0-9_'])/g,
    message: 'Forbidden proof escape `admit` found in Lean source',
  },
  {
    rule: 'forbidden_sorry_axiom',
    pattern: /(?<![A-Za-z0-9_'])sorryAx(?![A-Za-z0-9_'])/g,
    message: 'Forbidden axiom `sorryAx` referenced in Lean source',
  },
  {
    rule: 'forbidden_axiom',
    pattern: /(?<![A-Za-z0-9_'.])axiom(?![A-Za-z0-9_'])/g,
    message: 'Forbidden `axiom` declaration found in Lean source',
  },
  {
    rule: 'forbidden_opaque',
    pattern: /(?<![A-Za-z0-9_'.])opaque(?![A-Za-z0-9_'])/g,
    message: 'Forbidden `opaque` declaration found in Lean source',
  },
  {
    rule: 'forbidden_native_decide',
    pattern: /(?<![A-Za-z0-9_'.])native_decide(?![A-Za-z0-9_'])/g,
    message: 'Forbidden `native_decide` proof tactic (introduces Lean.trustCompiler)',
  },
  {
    rule: 'forbidden_unsafe',
    pattern: /(?<![A-Za-z0-9_'.])unsafe(?![A-Za-z0-9_'])/g,
    message: 'Forbidden `unsafe` modifier found in Lean source',
  },
  {
    rule: 'forbidden_implemented_by',
    pattern: /(?<![A-Za-z0-9_'])implemented_by(?![A-Za-z0-9_'])/g,
    message: 'Forbidden `@[implemented_by]` kernel bypass found in Lean source',
  },
  {
    rule: 'forbidden_open_classical',
    pattern: /(?<![A-Za-z0-9_'.])open\s+Classical(?![A-Za-z0-9_.'])/g,
    message: 'Forbidden `open Classical` (globally alters Decidable instance synthesis; use `classical` locally inside proofs)',
  },
  {
    rule: 'forbidden_bare_import_mathlib',
    pattern: /(?:^|\n)[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+Mathlib(?=[ \t]*(?:\n|$))/g,
    message: 'Forbidden bare `import Mathlib` (import specific Mathlib submodules only)',
  },
];

/**
 * Extracts balanced `[...]` argument slices immediately following `simp`,
 * `simp only`, `simpa`, or `dsimp` invocations to detect AC-sorting rules
 * that depend on constant-name ordering (`mul_comm` + `mul_left_comm` or
 * `add_comm` + `add_left_comm`).
 */
function auditSimpAcSorting(
  strippedSource: string,
  lineStarts: readonly number[],
  rawLines: readonly string[],
  relativePath: string,
  moduleName: string,
  portabilitySeverity: Severity,
): HygieneFinding[] {
  const findings: HygieneFinding[] = [];
  const tacticPattern = /(?<![A-Za-z0-9_'])(?:d?simp(?:\s+only)?|simpa(?:\s+only)?)\s*\[/g;
  let match: RegExpExecArray | null = tacticPattern.exec(strippedSource);

  while (match !== null) {
    const bracketStart = match.index + match[0].length - 1;
    let depth = 1;
    let cursor = bracketStart + 1;
    while (cursor < strippedSource.length && depth > 0) {
      const character = strippedSource[cursor];
      if (character === '[') {
        depth += 1;
      } else if (character === ']') {
        depth -= 1;
      }
      cursor += 1;
    }

    const bracketBody = strippedSource.slice(bracketStart + 1, Math.max(bracketStart + 1, cursor - 1));
    const hasMulComm = /(?<![A-Za-z0-9_'])(?:[A-Za-z0-9_']+\.)*mul_comm(?![A-Za-z0-9_'])/.test(bracketBody);
    const hasMulLeftComm = /(?<![A-Za-z0-9_'])(?:[A-Za-z0-9_']+\.)*mul_left_comm(?![A-Za-z0-9_'])/.test(bracketBody);
    const hasAddComm = /(?<![A-Za-z0-9_'])(?:[A-Za-z0-9_']+\.)*add_comm(?![A-Za-z0-9_'])/.test(bracketBody);
    const hasAddLeftComm = /(?<![A-Za-z0-9_'])(?:[A-Za-z0-9_']+\.)*add_left_comm(?![A-Za-z0-9_'])/.test(bracketBody);

    if (hasMulComm && hasMulLeftComm) {
      const location = offsetToLineColumn(lineStarts, match.index);
      findings.push({
        file_path: relativePath,
        module_name: moduleName,
        line: location.line,
        column: location.column,
        severity: portabilitySeverity,
        category: 'portability',
        rule: 'portability_simp_mul_ac_sort',
        message: 'Name-dependent simp AC-sorting combines `mul_comm` and `mul_left_comm` (fragile under renaming and external kernels)',
        recommendation: 'Replace ordered simp rewriting with `ac_rfl` or `ring`',
        excerpt: extractLineExcerpt(rawLines, location.line),
      });
    }

    if (hasAddComm && hasAddLeftComm) {
      const location = offsetToLineColumn(lineStarts, match.index);
      findings.push({
        file_path: relativePath,
        module_name: moduleName,
        line: location.line,
        column: location.column,
        severity: portabilitySeverity,
        category: 'portability',
        rule: 'portability_simp_add_ac_sort',
        message: 'Name-dependent simp AC-sorting combines `add_comm` and `add_left_comm` (fragile under renaming and external kernels)',
        recommendation: 'Replace ordered simp rewriting with `ac_rfl` or `ring`',
        excerpt: extractLineExcerpt(rawLines, location.line),
      });
    }

    tacticPattern.lastIndex = cursor;
    match = tacticPattern.exec(strippedSource);
  }

  return findings;
}

/**
 * Returns the Lean statement text immediately governed by a `decide` tactic:
 * if `decide` is inline (`have h : ... := by decide`), returns the portion of
 * that line before `by decide`; if `decide` is on its own indented line inside
 * a `theorem`/`lemma`/`have`/`example` proof, walks back to the nearest
 * declaration header without crossing an unrelated completed `:= by` block.
 */
function extractStatementForDecide(
  strippedLines: readonly string[],
  lineNumber: number,
): string {
  const lineIndex = lineNumber - 1;
  const currentLine = strippedLines[lineIndex] ?? '';
  const inlineMatch = /^(.*)\bby\s+decide\b/.exec(currentLine);
  if (inlineMatch !== null) {
    const beforeBy = inlineMatch[1]!.trim();
    if (beforeBy.includes(':')) {
      return beforeBy;
    }
    if (beforeBy.length > 0 && !beforeBy.endsWith(':=') && !beforeBy.endsWith('⟨') && !beforeBy.endsWith(',')) {
      return beforeBy;
    }
    // Inline `by decide` inside a tuple/refine (`⟨..., by decide, ...⟩`) without its own type on the line
    if (beforeBy.endsWith(',') || beforeBy.endsWith('⟨')) {
      return '';
    }
  }

  const collected: string[] = [];
  for (let cursor = lineIndex - 1; cursor >= Math.max(0, lineIndex - 10); cursor -= 1) {
    const candidate = strippedLines[cursor] ?? '';
    const trimmed = candidate.trim();
    if (trimmed.length === 0) {
      break;
    }
    if (cursor < lineIndex - 1 && /:=\s*by\b/.test(trimmed)) {
      break;
    }
    collected.unshift(candidate);
    if (/^(?:(?:private|protected|public)\s+)*(?:theorem|lemma|have|example|def|instance)\b/.test(trimmed)) {
      break;
    }
  }
  return collected.join('\n');
}

function findGiantPowerInExpression(expression: string): string | null {
  const nestedPowerPattern = /(?<![A-Za-z0-9_'][ \t]+)(?<![A-Za-z0-9_'])(\d+)\s*\^\s*\(?\s*(\d+)\s*\^\s*(\d+)\s*\)?/g;
  let nestedMatch: RegExpExecArray | null = nestedPowerPattern.exec(expression);
  while (nestedMatch !== null) {
    const baseValue = Number.parseInt(nestedMatch[1] ?? '0', 10);
    const middleValue = Number.parseInt(nestedMatch[2] ?? '0', 10);
    const topValue = Number.parseInt(nestedMatch[3] ?? '0', 10);
    if (baseValue >= 2 && Math.pow(middleValue, topValue) >= 16) {
      return `${baseValue} ^ (${middleValue} ^ ${topValue})`;
    }
    nestedMatch = nestedPowerPattern.exec(expression);
  }

  const singlePowerPattern = /(?<![A-Za-z0-9_'][ \t]+)(?<![A-Za-z0-9_'])(\d+)\s*\^\s*(\d+)/g;
  let singleMatch: RegExpExecArray | null = singlePowerPattern.exec(expression);
  while (singleMatch !== null) {
    const baseValue = Number.parseInt(singleMatch[1] ?? '0', 10);
    const exponentValue = Number.parseInt(singleMatch[2] ?? '0', 10);
    if (baseValue >= 2 && exponentValue >= 20 && Math.pow(baseValue, exponentValue) > 1_000_000) {
      return `${baseValue} ^ ${exponentValue}`;
    }
    singleMatch = singlePowerPattern.exec(expression);
  }

  return null;
}

/**
 * Flags un-abstracted large concrete Fintype sums (`Fin k -> ZMod n` with
 * `n^k > 256` summed over via `∑` / `Finset.univ`) and giant explicit
 * power-tower numerals inside `decide` or definitions, following Sutherland
 * EDITS.md.
 */
function auditLargeConcreteReductions(
  strippedSource: string,
  lineStarts: readonly number[],
  rawLines: readonly string[],
  relativePath: string,
  moduleName: string,
  portabilitySeverity: Severity,
): HygieneFinding[] {
  const findings: HygieneFinding[] = [];
  const strippedLines = strippedSource.split('\n');

  // 1. Concrete sum indexed over `Fin k → ZMod n` with n^k > 256
  const fintypeSumPatterns: readonly RegExp[] = [
    /∑\s+[^,:\n]+:\s*\(?\s*Fin\s+(\d+)\s*(?:→|->)\s*ZMod\s+(\d+)/g,
    /Finset\.univ\s*:\s*Finset\s*\(\s*Fin\s+(\d+)\s*(?:→|->)\s*ZMod\s+(\d+)/g,
    /∑\s+[^,\n]+∈\s*\(?\s*Finset\.univ\s*:\s*Finset\s*\(\s*Fin\s+(\d+)\s*(?:→|->)\s*ZMod\s+(\d+)/g,
  ];
  const reportedFintypeLines = new Set<number>();
  for (const sumPattern of fintypeSumPatterns) {
    let zmodMatch: RegExpExecArray | null = sumPattern.exec(strippedSource);
    while (zmodMatch !== null) {
      const exponentValue = Number.parseInt(zmodMatch[1] ?? '0', 10);
      const modulusValue = Number.parseInt(zmodMatch[2] ?? '0', 10);
      const cardinality = Math.pow(modulusValue, exponentValue);
      if (cardinality > 256) {
        const location = offsetToLineColumn(lineStarts, zmodMatch.index);
        if (!reportedFintypeLines.has(location.line)) {
          reportedFintypeLines.add(location.line);
          findings.push({
            file_path: relativePath,
            module_name: moduleName,
            line: location.line,
            column: location.column,
            severity: portabilitySeverity,
            category: 'portability',
            rule: 'portability_large_concrete_fintype_sum',
            message: `Un-abstracted sum over concrete \`Fin ${exponentValue} → ZMod ${modulusValue}\` (${cardinality} elements > 256) can exhaust con-leche/con-ron step budgets under beta comparison`,
            recommendation: 'Prove the sum identity for an abstract `[Fintype Z]` type parameter and instantiate at `ZMod n` by plain substitution',
            excerpt: extractLineExcerpt(rawLines, location.line),
          });
        }
      }
      zmodMatch = sumPattern.exec(strippedSource);
    }
  }

  // 2. Giant explicit power-tower numerals inside `decide`
  const decidePattern = /(?<![A-Za-z0-9_'])decide(?![A-Za-z0-9_'])/g;
  const reportedTowerLines = new Set<number>();
  let decideMatch: RegExpExecArray | null = decidePattern.exec(strippedSource);
  while (decideMatch !== null) {
    const location = offsetToLineColumn(lineStarts, decideMatch.index);
    const statementSnippet = extractStatementForDecide(strippedLines, location.line);
    const powerDescription = statementSnippet.length > 0
      ? findGiantPowerInExpression(statementSnippet)
      : null;

    if (powerDescription !== null && !reportedTowerLines.has(location.line)) {
      reportedTowerLines.add(location.line);
      findings.push({
        file_path: relativePath,
        module_name: moduleName,
        line: location.line,
        column: location.column,
        severity: portabilitySeverity,
        category: 'portability',
        rule: 'portability_giant_power_tower_decide',
        message: `Large explicit power numeral \`${powerDescription}\` evaluated via \`decide\` can overflow external kernel stacks or fuel`,
        recommendation: 'Replace `decide` on giant power towers with `norm_num`, `omega`, or an abstract inflationary helper parameter',
        excerpt: extractLineExcerpt(rawLines, location.line),
      });
    }

    decideMatch = decidePattern.exec(strippedSource);
  }

  // 3. Explicit multi-level power tower definitions like `2 ^ (10 ^ 5 * ...)`
  const explicitTowerPattern = /(?<![A-Za-z0-9_'][ \t]+)(?<![A-Za-z0-9_'])(\d+)\s*\^\s*\(?\s*(\d+)\s*\^\s*(\d+)/g;
  let towerMatch: RegExpExecArray | null = explicitTowerPattern.exec(strippedSource);
  while (towerMatch !== null) {
    const baseValue = Number.parseInt(towerMatch[1] ?? '0', 10);
    const middleValue = Number.parseInt(towerMatch[2] ?? '0', 10);
    const topValue = Number.parseInt(towerMatch[3] ?? '0', 10);
    if (baseValue >= 2 && Math.pow(middleValue, topValue) >= 1000) {
      const location = offsetToLineColumn(lineStarts, towerMatch.index);
      if (!reportedTowerLines.has(location.line)) {
        reportedTowerLines.add(location.line);
        findings.push({
          file_path: relativePath,
          module_name: moduleName,
          line: location.line,
          column: location.column,
          severity: portabilitySeverity,
          category: 'portability',
          rule: 'portability_explicit_power_tower',
          message: `Explicit power tower \`${baseValue} ^ (${middleValue} ^ ${topValue} ...)\` can trigger deep unfolding in nanoda, lean4lean, or con-leche`,
          recommendation: 'Prove monotonicity/iteration lemmas for an abstract function `f` with `x ≤ f x`, then instantiate cleanly',
          excerpt: extractLineExcerpt(rawLines, location.line),
        });
      }
    }
    towerMatch = explicitTowerPattern.exec(strippedSource);
  }

  return findings;
}

/**
 * Audits `inductive` declarations (both standalone and inside `mutual ... end`
 * blocks) for reflexive constructor arguments (function/pi parameters whose
 * codomain references the inductive type or a mutual sibling), which external
 * kernels like older con-leche/con-ron configurations may decline.
 */
function auditReflexiveInductives(
  strippedSource: string,
  rawLines: readonly string[],
  relativePath: string,
  moduleName: string,
  portabilitySeverity: Severity,
): HygieneFinding[] {
  const findings: HygieneFinding[] = [];
  const lines = strippedSource.split('\n');

  interface InductiveBlock {
    readonly name: string;
    readonly startLine: number;
    readonly mutualGroupId: number | null;
    readonly constructorLines: Array<{ readonly line: number; readonly text: string }>;
  }

  const blocks: InductiveBlock[] = [];
  let mutualDepth = 0;
  let currentMutualGroupId = 0;
  let activeBlock: InductiveBlock | null = null;
  let activeIndent = 0;

  for (let lineIndex = 0; lineIndex < lines.length; lineIndex += 1) {
    const lineText = lines[lineIndex]!;
    const trimmed = lineText.trim();
    const indent = lineText.length - lineText.trimStart().length;

    if (/^mutual\b/.test(trimmed)) {
      if (mutualDepth === 0) {
        currentMutualGroupId += 1;
      }
      mutualDepth += 1;
      activeBlock = null;
      continue;
    }

    if (mutualDepth > 0 && /^end\b/.test(trimmed)) {
      mutualDepth -= 1;
      activeBlock = null;
      continue;
    }

    const inductiveHeader = /^(?:(?:private|protected|public)\s+)*inductive\s+([A-Za-z_][A-Za-z0-9_'.]*)/.exec(trimmed);
    if (inductiveHeader !== null) {
      const inductiveName = inductiveHeader[1]!;
      activeBlock = {
        name: inductiveName,
        startLine: lineIndex + 1,
        mutualGroupId: mutualDepth > 0 ? currentMutualGroupId : null,
        constructorLines: [],
      };
      activeIndent = indent;
      blocks.push(activeBlock);
      continue;
    }

    if (activeBlock !== null) {
      if (trimmed.length === 0) {
        continue;
      }
      const startsNewTopDeclaration = indent <= activeIndent
        && /^(?:def|theorem|lemma|structure|class|instance|abbrev|example|section|namespace|end|attribute|set_option|open|variable|universe|#|@\[|noncomputable|protected|private|public)\b/.test(trimmed);
      if (startsNewTopDeclaration) {
        activeBlock = null;
        continue;
      }
      if (trimmed.startsWith('|')) {
        activeBlock.constructorLines.push({ line: lineIndex + 1, text: trimmed });
      } else if (activeBlock.constructorLines.length > 0 && indent > activeIndent) {
        const previousConstructor = activeBlock.constructorLines[activeBlock.constructorLines.length - 1]!;
        activeBlock.constructorLines[activeBlock.constructorLines.length - 1] = {
          line: previousConstructor.line,
          text: `${previousConstructor.text} ${trimmed}`,
        };
      }
    }
  }

  const mutualGroups = new Map<number, string[]>();
  for (const block of blocks) {
    if (block.mutualGroupId !== null) {
      const list = mutualGroups.get(block.mutualGroupId) ?? [];
      list.push(block.name);
      mutualGroups.set(block.mutualGroupId, list);
    }
  }

  for (const block of blocks) {
    const familyNames = block.mutualGroupId !== null
      ? (mutualGroups.get(block.mutualGroupId) ?? [block.name])
      : [block.name];
    const shortNames = familyNames.map((fullName) => {
      const segments = fullName.split('.');
      return segments[segments.length - 1]!;
    });
    const escapedNames = [...new Set([...familyNames, ...shortNames])]
      .map((name) => name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
    if (escapedNames.length === 0) {
      continue;
    }
    const nameUnion = escapedNames.join('|');
    // Look for a parenthesized or binder-scoped function/universal argument
    // whose codomain mentions any member of this inductive family:
    // e.g. `(f : α → Family ...)` or `(∀ x, Family ...) → ...`
    const reflexiveBinderPattern = new RegExp(
      `\\([^()]*?(?:→|->|∀)[^()]*?(?<![A-Za-z0-9_'])(?:${nameUnion})(?![A-Za-z0-9_'])[^()]*?\\)`,
    );

    let flagged = false;
    for (const constructorEntry of block.constructorLines) {
      if (reflexiveBinderPattern.test(constructorEntry.text)) {
        const kindLabel = block.mutualGroupId !== null && familyNames.length > 1
          ? `Mutually reflexive inductive \`${block.name}\` (mutual family: ${familyNames.join(', ')})`
          : `Reflexive inductive \`${block.name}\``;
        findings.push({
          file_path: relativePath,
          module_name: moduleName,
          line: constructorEntry.line,
          column: 1,
          severity: portabilitySeverity,
          category: 'portability',
          rule: block.mutualGroupId !== null && familyNames.length > 1
            ? 'portability_mutually_reflexive_inductive'
            : 'portability_reflexive_inductive',
          message: `${kindLabel} has a higher-order recursive constructor argument; flag for con-leche/con-ron verification`,
          recommendation: 'Verify with con-leche/con-ron; if declined, replace with an impredicative least-fixed-point predicate encoding (EDITS.md)',
          excerpt: extractLineExcerpt(rawLines, constructorEntry.line),
        });
        flagged = true;
        break;
      }
    }

    if (!flagged && block.mutualGroupId !== null && familyNames.length > 1) {
      // Also surface multi-member mutual inductive blocks as a notice if not reflexive
      // only when a constructor actually references a sibling
      const siblingNames = shortNames.filter((name) => name !== block.name.split('.').pop());
      if (siblingNames.length > 0) {
        const siblingRegex = new RegExp(
          `(?<![A-Za-z0-9_'])(?:${siblingNames.map((n) => n.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('|')})(?![A-Za-z0-9_'])`,
        );
        const referencesSibling = block.constructorLines.some((entry) => siblingRegex.test(entry.text));
        if (referencesSibling) {
          findings.push({
            file_path: relativePath,
            module_name: moduleName,
            line: block.startLine,
            column: 1,
            severity: 'notice',
            category: 'portability',
            rule: 'portability_mutual_inductive_notice',
            message: `Mutual inductive \`${block.name}\` references sibling type(s) (${siblingNames.join(', ')}); confirm uniform block installation in con-leche/con-ron`,
            excerpt: extractLineExcerpt(rawLines, block.startLine),
          });
        }
      }
    }
  }

  return findings;
}

function auditSingleFile(
  filePath: string,
  strictPortability: boolean,
  lakefileOptions: { readonly autoImplicitFalse: boolean; readonly relaxedAutoImplicitFalse: boolean },
): { readonly summary: FileAuditSummary; readonly findings: HygieneFinding[] } {
  const relativePath = relative(REPOSITORY_ROOT, filePath);
  const moduleName = deriveModuleName(filePath);
  const rawSource = readFileSync(filePath, 'utf8');
  const rawLines = rawSource.split('\n');
  const strippedSource = stripLeanCommentsAndLiterals(rawSource);
  const lineStarts = buildLineStartOffsets(strippedSource);
  const findings: HygieneFinding[] = [];
  const barrelOnly = isPureImportBarrel(strippedSource);
  const portabilitySeverity: Severity = strictPortability ? 'error' : 'warning';

  // 1. Forbidden proof escapes (always fail closed)
  for (const escapeRule of FORBIDDEN_ESCAPE_RULES) {
    escapeRule.pattern.lastIndex = 0;
    let match: RegExpExecArray | null = escapeRule.pattern.exec(strippedSource);
    while (match !== null) {
      const matchOffset = match[0].startsWith('\n') ? match.index + 1 : match.index;
      const location = offsetToLineColumn(lineStarts, matchOffset);
      findings.push({
        file_path: relativePath,
        module_name: moduleName,
        line: location.line,
        column: location.column,
        severity: 'error',
        category: 'escape',
        rule: escapeRule.rule,
        message: escapeRule.message,
        excerpt: extractLineExcerpt(rawLines, location.line),
      });
      match = escapeRule.pattern.exec(strippedSource);
    }
  }

  // 2. Option checks (`set_option autoImplicit false` & `set_option relaxedAutoImplicit false`)
  const hasAutoImplicitFalse = /(?<![A-Za-z0-9_'])set_option\s+autoImplicit\s+false\b/.test(strippedSource);
  const hasRelaxedAutoImplicitFalse = /(?<![A-Za-z0-9_'])set_option\s+relaxedAutoImplicit\s+false\b/.test(strippedSource);

  if (!barrelOnly) {
    if (!hasAutoImplicitFalse) {
      findings.push({
        file_path: relativePath,
        module_name: moduleName,
        line: 1,
        column: 1,
        severity: 'error',
        category: 'option',
        rule: 'missing_auto_implicit_false',
        message: 'Missing explicit `set_option autoImplicit false` in Lean module',
        recommendation: 'Add `set_option autoImplicit false` near the top of the module',
        excerpt: extractLineExcerpt(rawLines, 1),
      });
    }
    if (!hasRelaxedAutoImplicitFalse) {
      findings.push({
        file_path: relativePath,
        module_name: moduleName,
        line: 1,
        column: 1,
        severity: lakefileOptions.relaxedAutoImplicitFalse ? 'notice' : 'warning',
        category: 'option',
        rule: 'missing_relaxed_auto_implicit_false',
        message: lakefileOptions.relaxedAutoImplicitFalse
          ? 'File relies on `lakefile.toml` for `relaxedAutoImplicit = false` (no file-local `set_option relaxedAutoImplicit false`)'
          : 'Missing `set_option relaxedAutoImplicit false` in both file and `lakefile.toml`',
        recommendation: 'Add `set_option relaxedAutoImplicit false` for standalone file portability',
        excerpt: extractLineExcerpt(rawLines, 1),
      });
    }
  }

  // 3. Sutherland EDITS.md external-kernel portability checks
  findings.push(
    ...auditSimpAcSorting(
      strippedSource,
      lineStarts,
      rawLines,
      relativePath,
      moduleName,
      portabilitySeverity,
    ),
    ...auditLargeConcreteReductions(
      strippedSource,
      lineStarts,
      rawLines,
      relativePath,
      moduleName,
      portabilitySeverity,
    ),
    ...auditReflexiveInductives(
      strippedSource,
      rawLines,
      relativePath,
      moduleName,
      portabilitySeverity,
    ),
  );

  let errorCount = 0;
  let warningCount = 0;
  let noticeCount = 0;
  for (const finding of findings) {
    if (finding.severity === 'error') {
      errorCount += 1;
    } else if (finding.severity === 'warning') {
      warningCount += 1;
    } else {
      noticeCount += 1;
    }
  }

  return {
    summary: {
      file_path: relativePath,
      module_name: moduleName,
      is_barrel_only: barrelOnly,
      has_auto_implicit_false: hasAutoImplicitFalse,
      has_relaxed_auto_implicit_false: hasRelaxedAutoImplicitFalse,
      error_count: errorCount,
      warning_count: warningCount,
      notice_count: noticeCount,
    },
    findings,
  };
}

function renderHumanReport(report: HygieneReport): string {
  const lines: string[] = [];
  lines.push(`Lean Proof-Hygiene & External-Kernel Portability Audit (${report.passed ? 'PASS' : 'FAIL'})`);
  lines.push(`Repository: ${report.repository_root}`);
  lines.push(
    `Scanned files: ${report.scanned_file_count} (${report.barrel_file_count} barrel-only, `
    + `${report.files_with_auto_implicit_false} with file-local autoImplicit=false, `
    + `${report.files_with_relaxed_auto_implicit_false} with file-local relaxedAutoImplicit=false)`,
  );
  lines.push(
    `Lakefile options: autoImplicit=false (${report.lakefile_auto_implicit_false ? 'yes' : 'no'}), `
    + `relaxedAutoImplicit=false (${report.lakefile_relaxed_auto_implicit_false ? 'yes' : 'no'})`,
  );
  lines.push(
    `Findings: ${report.error_count} errors, ${report.warning_count} warnings, `
    + `${report.notice_count} notices (portability traps: ${report.portability_finding_count}, `
    + `strict portability: ${report.strict_portability ? 'on' : 'off'})`,
  );

  const errorsAndWarnings = report.findings.filter(
    (finding) => finding.severity === 'error' || finding.severity === 'warning',
  );
  if (errorsAndWarnings.length > 0) {
    lines.push('');
    lines.push('Errors and Warnings:');
    for (const finding of errorsAndWarnings) {
      const badge = finding.severity.toUpperCase();
      lines.push(
        `  [${badge}] ${finding.file_path}:${finding.line}:${finding.column} (${finding.rule})`,
      );
      lines.push(`    ${finding.message}`);
      if (finding.recommendation !== undefined) {
        lines.push(`    Recommendation: ${finding.recommendation}`);
      }
      if (finding.excerpt.length > 0) {
        lines.push(`    Line: ${finding.excerpt}`);
      }
    }
  }

  const portabilityNotices = report.findings.filter(
    (finding) => finding.severity === 'notice' && finding.category === 'portability',
  );
  if (portabilityNotices.length > 0) {
    lines.push('');
    lines.push('Portability Notices:');
    for (const finding of portabilityNotices) {
      lines.push(
        `  [NOTICE] ${finding.file_path}:${finding.line}:${finding.column} (${finding.rule}): ${finding.message}`,
      );
    }
  }

  const relaxedNoticesCount = report.findings.filter(
    (finding) => finding.rule === 'missing_relaxed_auto_implicit_false' && finding.severity === 'notice',
  ).length;
  if (relaxedNoticesCount > 0) {
    lines.push('');
    lines.push(
      `Option Note: ${relaxedNoticesCount} module(s) inherit \`relaxedAutoImplicit = false\` from lakefile.toml without repeating \`set_option relaxedAutoImplicit false\` locally.`,
    );
  }

  return `${lines.join('\n')}\n`;
}

function main(): void {
  const options = parseCommandLine(process.argv.slice(2));
  if (options.showHelp) {
    printUsage();
    return;
  }

  const lakefileOptions = parseLakefileOptions();
  const allLeanFiles = collectLeanFiles(LEAN_SOURCE_ROOT);
  const selectedFiles = allLeanFiles.filter((filePath) => (
    matchesModuleFilters(deriveModuleName(filePath), options.moduleFilters)
  ));

  if (selectedFiles.length === 0) {
    throw new Error(
      `No Lean files matched filter(s): ${options.moduleFilters.join(', ') || '(all)'}`,
    );
  }

  const allFindings: HygieneFinding[] = [];
  const fileSummaries: FileAuditSummary[] = [];
  let barrelFileCount = 0;
  let filesWithAutoImplicitFalse = 0;
  let filesWithRelaxedAutoImplicitFalse = 0;

  for (const filePath of selectedFiles) {
    const result = auditSingleFile(filePath, options.strictPortability, lakefileOptions);
    fileSummaries.push(result.summary);
    allFindings.push(...result.findings);
    if (result.summary.is_barrel_only) {
      barrelFileCount += 1;
    }
    if (result.summary.has_auto_implicit_false) {
      filesWithAutoImplicitFalse += 1;
    }
    if (result.summary.has_relaxed_auto_implicit_false) {
      filesWithRelaxedAutoImplicitFalse += 1;
    }
  }

  let errorCount = 0;
  let warningCount = 0;
  let noticeCount = 0;
  let portabilityFindingCount = 0;
  for (const finding of allFindings) {
    if (finding.severity === 'error') {
      errorCount += 1;
    } else if (finding.severity === 'warning') {
      warningCount += 1;
    } else {
      noticeCount += 1;
    }
    if (finding.category === 'portability' && finding.severity !== 'notice') {
      portabilityFindingCount += 1;
    }
  }

  const report: HygieneReport = {
    schema_version: '1.0.0',
    repository_root: REPOSITORY_ROOT,
    lakefile_auto_implicit_false: lakefileOptions.autoImplicitFalse,
    lakefile_relaxed_auto_implicit_false: lakefileOptions.relaxedAutoImplicitFalse,
    strict_portability: options.strictPortability,
    module_filters: options.moduleFilters,
    scanned_file_count: selectedFiles.length,
    barrel_file_count: barrelFileCount,
    files_with_auto_implicit_false: filesWithAutoImplicitFalse,
    files_with_relaxed_auto_implicit_false: filesWithRelaxedAutoImplicitFalse,
    error_count: errorCount,
    warning_count: warningCount,
    notice_count: noticeCount,
    portability_finding_count: portabilityFindingCount,
    passed: errorCount === 0,
    findings: allFindings,
    files: fileSummaries,
  };

  if (options.outputJson) {
    process.stdout.write(`${JSON.stringify(report, null, 2)}\n`);
  } else {
    process.stdout.write(renderHumanReport(report));
  }

  if (!report.passed) {
    process.exitCode = 1;
  }
}

try {
  main();
} catch (error: unknown) {
  const message = error instanceof Error ? error.message : String(error);
  process.stderr.write(`check-lean-hygiene error: ${message}\n`);
  process.exitCode = 1;
}
