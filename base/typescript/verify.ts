/**
 * Deterministic canonical JSON serialization (matching Rust BTreeMap key
 * ordering), SHA-256 payload digest verification, mutant rejection auditing,
 * and deterministic verification gate runner. Zero external dependencies.
 */

import { createHash } from 'node:crypto';

function compareCodeUnits(a: string, b: string): number {
  if (a < b) {
    return -1;
  }
  if (a > b) {
    return 1;
  }
  return 0;
}

/**
 * Recursive sorted-key deterministic JSON serializer matching Rust serde_json
 * with BTreeMap key ordering. Rejects non-finite numbers (NaN, Infinity) and
 * normalizes -0 to 0.
 */
export function canonicalJson(value: unknown): string {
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
    case 'undefined':
    case 'function':
    case 'symbol':
      throw new TypeError(`canonicalJson cannot serialize root value of type ${typeof value}`);
    case 'object': {
      if (Array.isArray(value)) {
        const items: string[] = new Array<string>(value.length);
        for (let i = 0; i < value.length; i += 1) {
          const item: unknown = value[i];
          items[i] = item === undefined ? 'null' : canonicalJson(item);
        }
        return `[${items.join(',')}]`;
      }
      const record = value as Record<string, unknown>;
      const keys = Object.keys(record).sort(compareCodeUnits);
      const parts: string[] = [];
      for (const key of keys) {
        const propValue = record[key];
        if (propValue === undefined) {
          continue;
        }
        parts.push(`${JSON.stringify(key)}:${canonicalJson(propValue)}`);
      }
      return `{${parts.join(',')}}`;
    }
  }
}

/** Computes lowercase hexadecimal SHA-256 digest using node:crypto. */
export function sha256Hex(input: string | Uint8Array): string {
  return createHash('sha256').update(input).digest('hex');
}

/**
 * Verifies an embedded top-level SHA-256 digest field against the canonical
 * JSON representation of the remaining payload fields.
 */
export function verifyPayloadSha256(
  rawJsonText: string,
  digestField = 'payload_sha256',
): { ok: boolean; expected: string; actual: string } {
  let parsed: unknown;
  try {
    parsed = JSON.parse(rawJsonText);
  } catch {
    return { ok: false, expected: '', actual: '' };
  }
  if (parsed === null || typeof parsed !== 'object' || Array.isArray(parsed)) {
    return { ok: false, expected: '', actual: '' };
  }

  const record = parsed as Record<string, unknown>;
  const rawExpected = record[digestField];
  const expected = typeof rawExpected === 'string' ? rawExpected : '';

  const stripped: Record<string, unknown> = {};
  for (const key of Object.keys(record)) {
    if (key !== digestField) {
      stripped[key] = record[key];
    }
  }

  const actual = sha256Hex(canonicalJson(stripped));
  const ok = expected.length === 64 && expected.toLowerCase() === actual;
  return { ok, expected, actual };
}

/**
 * Executes a verification predicate against a mutated candidate. A mutant is
 * considered killed when the predicate returns false or throws an error.
 */
export function assertMutantRejected(
  name: string,
  fn: () => boolean,
): { name: string; killed: boolean } {
  try {
    const survived = fn();
    return { name, killed: !survived };
  } catch {
    return { name, killed: true };
  }
}

export interface VerificationGate {
  readonly id: string;
  readonly label: string;
  readonly run: () => void;
}

export interface GateSuiteReport {
  readonly passed: boolean;
  readonly passedCount: number;
  readonly totalCount: number;
  readonly failures: string[];
}

/** Runs an ordered suite of deterministic verification gates and collects failures. */
export function runGateSuite(
  gates: readonly VerificationGate[],
): GateSuiteReport {
  let passedCount = 0;
  const failures: string[] = [];

  for (const gate of gates) {
    try {
      gate.run();
      passedCount += 1;
    } catch (error: unknown) {
      const detail = error instanceof Error ? error.message : String(error);
      failures.push(`${gate.id} (${gate.label}): ${detail}`);
    }
  }

  return {
    passed: failures.length === 0,
    passedCount,
    totalCount: gates.length,
    failures,
  };
}
