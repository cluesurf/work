/**
 * Exact BigInt arithmetic in the Eisenstein ring Z[omega], the 9th cyclotomic
 * ring Z[zeta_9] = Z[X] / (X^6 + X^3 + 1), and its localization Z[zeta_9][1/6].
 * Zero floating-point drift, zero external dependencies.
 */

import type { Complex } from './matrix.ts';

const SQRT3_OVER_2 = Math.sqrt(3) / 2;

function assertNonNegativeInt(value: number, label: string): void {
  if (!Number.isInteger(value) || value < 0) {
    throw new RangeError(`${label} must be a non-negative integer, received ${value}`);
  }
}

/**
 * Exact Eisenstein integer a + b * omega, where omega = exp(2 pi i / 3)
 * satisfies omega^2 + omega + 1 = 0 and omega^3 = 1.
 */
export class ZOmega {
  static readonly ZERO = new ZOmega(0n, 0n);
  static readonly ONE = new ZOmega(1n, 0n);
  static readonly NEG_ONE = new ZOmega(-1n, 0n);
  static readonly OMEGA = new ZOmega(0n, 1n);
  static readonly OMEGA_SQ = new ZOmega(-1n, -1n);

  readonly a: bigint;
  readonly b: bigint;

  constructor(a: bigint, b: bigint) {
    this.a = a;
    this.b = b;
  }

  static fromInt(value: number | bigint): ZOmega {
    return new ZOmega(BigInt(value), 0n);
  }

  add(rhs: ZOmega): ZOmega {
    return new ZOmega(this.a + rhs.a, this.b + rhs.b);
  }

  sub(rhs: ZOmega): ZOmega {
    return new ZOmega(this.a - rhs.a, this.b - rhs.b);
  }

  neg(): ZOmega {
    return new ZOmega(-this.a, -this.b);
  }

  scale(scalar: bigint): ZOmega {
    return new ZOmega(this.a * scalar, this.b * scalar);
  }

  /** (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w via w^2 = -1 - w. */
  mul(rhs: ZOmega): ZOmega {
    const bd = this.b * rhs.b;
    return new ZOmega(
      this.a * rhs.a - bd,
      this.a * rhs.b + this.b * rhs.a - bd,
    );
  }

  /** Complex conjugation: conj(a + b w) = a + b w^2 = (a - b) - b w. */
  conj(): ZOmega {
    return new ZOmega(this.a - this.b, -this.b);
  }

  /** Exact integer field norm N(a + b w) = |a + b w|^2 = a^2 - ab + b^2. */
  normSq(): bigint {
    return this.a * this.a - this.a * this.b + this.b * this.b;
  }

  eq(rhs: ZOmega): boolean {
    return this.a === rhs.a && this.b === rhs.b;
  }

  isZero(): boolean {
    return this.a === 0n && this.b === 0n;
  }

  pow(exponent: number): ZOmega {
    assertNonNegativeInt(exponent, 'ZOmega.pow exponent');
    let result = ZOmega.ONE;
    let base: ZOmega = this;
    let exp = exponent;
    while (exp > 0) {
      if ((exp & 1) === 1) {
        result = result.mul(base);
      }
      exp >>>= 1;
      if (exp > 0) {
        base = base.mul(base);
      }
    }
    return result;
  }

  toComplex(): Complex {
    const aNum = Number(this.a);
    const bNum = Number(this.b);
    return {
      re: aNum - 0.5 * bNum,
      im: SQRT3_OVER_2 * bNum,
    };
  }
}

export type Cyc9Tuple = readonly [bigint, bigint, bigint, bigint, bigint, bigint];

/**
 * Exact element sum_{k=0}^5 c[k] * zeta_9^k in Z[zeta_9], where
 * zeta_9 = exp(2 pi i / 9) satisfies zeta_9^6 + zeta_9^3 + 1 = 0.
 */
export class ZCyc9 {
  static readonly ZERO = new ZCyc9([0n, 0n, 0n, 0n, 0n, 0n]);
  static readonly ONE = new ZCyc9([1n, 0n, 0n, 0n, 0n, 0n]);
  static readonly NEG_ONE = new ZCyc9([-1n, 0n, 0n, 0n, 0n, 0n]);
  static readonly ZETA = new ZCyc9([0n, 1n, 0n, 0n, 0n, 0n]);
  static readonly OMEGA = new ZCyc9([0n, 0n, 0n, 1n, 0n, 0n]);
  static readonly OMEGA_SQ = new ZCyc9([-1n, 0n, 0n, -1n, 0n, 0n]);

  readonly coeffs: Cyc9Tuple;

  constructor(coeffs: Cyc9Tuple) {
    this.coeffs = [
      coeffs[0],
      coeffs[1],
      coeffs[2],
      coeffs[3],
      coeffs[4],
      coeffs[5],
    ];
  }

  static fromInt(value: number | bigint): ZCyc9 {
    return new ZCyc9([BigInt(value), 0n, 0n, 0n, 0n, 0n]);
  }

  /** Embeds Z[omega] into Z[zeta_9] via omega = zeta_9^3. */
  static fromOmega(value: ZOmega): ZCyc9 {
    return new ZCyc9([value.a, 0n, 0n, value.b, 0n, 0n]);
  }

  /** Exact power zeta_9^k reduced modulo zeta_9^6 + zeta_9^3 + 1 = 0. */
  static powZeta(k: number): ZCyc9 {
    if (!Number.isInteger(k)) {
      throw new RangeError(`ZCyc9.powZeta exponent must be an integer, received ${k}`);
    }
    const r = ((k % 9) + 9) % 9;
    switch (r) {
      case 0:
        return ZCyc9.ONE;
      case 1:
        return ZCyc9.ZETA;
      case 2:
        return new ZCyc9([0n, 0n, 1n, 0n, 0n, 0n]);
      case 3:
        return ZCyc9.OMEGA;
      case 4:
        return new ZCyc9([0n, 0n, 0n, 0n, 1n, 0n]);
      case 5:
        return new ZCyc9([0n, 0n, 0n, 0n, 0n, 1n]);
      case 6:
        return ZCyc9.OMEGA_SQ;
      case 7:
        return new ZCyc9([0n, -1n, 0n, 0n, -1n, 0n]);
      default:
        return new ZCyc9([0n, 0n, -1n, 0n, 0n, -1n]);
    }
  }

  add(rhs: ZCyc9): ZCyc9 {
    const a = this.coeffs;
    const b = rhs.coeffs;
    return new ZCyc9([
      a[0] + b[0],
      a[1] + b[1],
      a[2] + b[2],
      a[3] + b[3],
      a[4] + b[4],
      a[5] + b[5],
    ]);
  }

  sub(rhs: ZCyc9): ZCyc9 {
    const a = this.coeffs;
    const b = rhs.coeffs;
    return new ZCyc9([
      a[0] - b[0],
      a[1] - b[1],
      a[2] - b[2],
      a[3] - b[3],
      a[4] - b[4],
      a[5] - b[5],
    ]);
  }

  neg(): ZCyc9 {
    const a = this.coeffs;
    return new ZCyc9([-a[0], -a[1], -a[2], -a[3], -a[4], -a[5]]);
  }

  scale(scalar: bigint): ZCyc9 {
    const a = this.coeffs;
    return new ZCyc9([
      a[0] * scalar,
      a[1] * scalar,
      a[2] * scalar,
      a[3] * scalar,
      a[4] * scalar,
      a[5] * scalar,
    ]);
  }

  /** Polynomial product reduced modulo X^6 + X^3 + 1. */
  mul(rhs: ZCyc9): ZCyc9 {
    const a = this.coeffs;
    const b = rhs.coeffs;
    const raw: bigint[] = [0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n];
    for (let i = 0; i < 6; i += 1) {
      const ai = a[i]!;
      if (ai === 0n) {
        continue;
      }
      for (let j = 0; j < 6; j += 1) {
        raw[i + j] = raw[i + j]! + ai * b[j]!;
      }
    }
    for (let k = 10; k >= 6; k -= 1) {
      const vk = raw[k]!;
      if (vk !== 0n) {
        raw[k - 3] = raw[k - 3]! - vk;
        raw[k - 6] = raw[k - 6]! - vk;
        raw[k] = 0n;
      }
    }
    return new ZCyc9([raw[0]!, raw[1]!, raw[2]!, raw[3]!, raw[4]!, raw[5]!]);
  }

  /** Exact complex conjugation zeta_9^k -> zeta_9^{-k}. */
  conj(): ZCyc9 {
    const [c0, c1, c2, c3, c4, c5] = this.coeffs;
    return new ZCyc9([
      c0 - c3,
      -c2,
      -c1,
      -c3,
      c5 - c2,
      c4 - c1,
    ]);
  }

  eq(rhs: ZCyc9): boolean {
    const a = this.coeffs;
    const b = rhs.coeffs;
    return (
      a[0] === b[0] &&
      a[1] === b[1] &&
      a[2] === b[2] &&
      a[3] === b[3] &&
      a[4] === b[4] &&
      a[5] === b[5]
    );
  }

  isZero(): boolean {
    const a = this.coeffs;
    return (
      a[0] === 0n &&
      a[1] === 0n &&
      a[2] === 0n &&
      a[3] === 0n &&
      a[4] === 0n &&
      a[5] === 0n
    );
  }

  pow(exponent: number): ZCyc9 {
    assertNonNegativeInt(exponent, 'ZCyc9.pow exponent');
    let result = ZCyc9.ONE;
    let base: ZCyc9 = this;
    let exp = exponent;
    while (exp > 0) {
      if ((exp & 1) === 1) {
        result = result.mul(base);
      }
      exp >>>= 1;
      if (exp > 0) {
        base = base.mul(base);
      }
    }
    return result;
  }

  toComplex(): Complex {
    let re = 0;
    let im = 0;
    for (let k = 0; k < 6; k += 1) {
      const ck = this.coeffs[k]!;
      if (ck !== 0n) {
        const angle = (2 * Math.PI * k) / 9;
        const val = Number(ck);
        re += val * Math.cos(angle);
        im += val * Math.sin(angle);
      }
    }
    return { re, im };
  }
}

/**
 * Exact localized cyclotomic element num / (2^p2 * 3^p3) in Z[zeta_9][1/6],
 * always maintained in canonical reduced form.
 */
export class Z9Dyadic6 {
  static readonly ZERO = new Z9Dyadic6(ZCyc9.ZERO, 0, 0);
  static readonly ONE = new Z9Dyadic6(ZCyc9.ONE, 0, 0);
  static readonly NEG_ONE = new Z9Dyadic6(ZCyc9.NEG_ONE, 0, 0);
  static readonly ZETA = new Z9Dyadic6(ZCyc9.ZETA, 0, 0);
  static readonly OMEGA = new Z9Dyadic6(ZCyc9.OMEGA, 0, 0);
  /** Exact (omega - omega^2) / 3 = i / sqrt(3), whose square is -1/3. */
  static readonly I_OVER_SQRT3 = Z9Dyadic6.create(
    ZCyc9.OMEGA.sub(ZCyc9.OMEGA_SQ),
    0,
    1,
  );

  readonly num: ZCyc9;
  readonly p2: number;
  readonly p3: number;

  private constructor(num: ZCyc9, p2: number, p3: number) {
    this.num = num;
    this.p2 = p2;
    this.p3 = p3;
  }

  /** Constructs a canonically reduced element num / (2^p2 * 3^p3). */
  static create(num: ZCyc9, p2 = 0, p3 = 0): Z9Dyadic6 {
    assertNonNegativeInt(p2, 'Z9Dyadic6 p2');
    assertNonNegativeInt(p3, 'Z9Dyadic6 p3');
    if (num.isZero()) {
      return Z9Dyadic6.ZERO;
    }
    let coeffs: [bigint, bigint, bigint, bigint, bigint, bigint] = [
      num.coeffs[0],
      num.coeffs[1],
      num.coeffs[2],
      num.coeffs[3],
      num.coeffs[4],
      num.coeffs[5],
    ];
    let remP2 = p2;
    let remP3 = p3;

    while (remP2 > 0 && coeffs.every((x) => (x & 1n) === 0n)) {
      coeffs = [
        coeffs[0] >> 1n,
        coeffs[1] >> 1n,
        coeffs[2] >> 1n,
        coeffs[3] >> 1n,
        coeffs[4] >> 1n,
        coeffs[5] >> 1n,
      ];
      remP2 -= 1;
    }
    while (remP3 > 0 && coeffs.every((x) => x % 3n === 0n)) {
      coeffs = [
        coeffs[0] / 3n,
        coeffs[1] / 3n,
        coeffs[2] / 3n,
        coeffs[3] / 3n,
        coeffs[4] / 3n,
        coeffs[5] / 3n,
      ];
      remP3 -= 1;
    }
    return new Z9Dyadic6(new ZCyc9(coeffs), remP2, remP3);
  }

  static fromInt(value: number | bigint): Z9Dyadic6 {
    return Z9Dyadic6.create(ZCyc9.fromInt(value), 0, 0);
  }

  static fromZCyc9(value: ZCyc9): Z9Dyadic6 {
    return Z9Dyadic6.create(value, 0, 0);
  }

  static fromOmega(value: ZOmega): Z9Dyadic6 {
    return Z9Dyadic6.create(ZCyc9.fromOmega(value), 0, 0);
  }

  reduce(): Z9Dyadic6 {
    return Z9Dyadic6.create(this.num, this.p2, this.p3);
  }

  add(rhs: Z9Dyadic6): Z9Dyadic6 {
    if (this.isZero()) {
      return rhs;
    }
    if (rhs.isZero()) {
      return this;
    }
    const maxP2 = Math.max(this.p2, rhs.p2);
    const maxP3 = Math.max(this.p3, rhs.p3);
    const scaleLhs = (1n << BigInt(maxP2 - this.p2)) * 3n ** BigInt(maxP3 - this.p3);
    const scaleRhs = (1n << BigInt(maxP2 - rhs.p2)) * 3n ** BigInt(maxP3 - rhs.p3);
    return Z9Dyadic6.create(
      this.num.scale(scaleLhs).add(rhs.num.scale(scaleRhs)),
      maxP2,
      maxP3,
    );
  }

  sub(rhs: Z9Dyadic6): Z9Dyadic6 {
    return this.add(rhs.neg());
  }

  neg(): Z9Dyadic6 {
    if (this.isZero()) {
      return Z9Dyadic6.ZERO;
    }
    return new Z9Dyadic6(this.num.neg(), this.p2, this.p3);
  }

  scale(scalar: bigint): Z9Dyadic6 {
    return Z9Dyadic6.create(this.num.scale(scalar), this.p2, this.p3);
  }

  divPow2(k: number): Z9Dyadic6 {
    assertNonNegativeInt(k, 'Z9Dyadic6.divPow2 k');
    return Z9Dyadic6.create(this.num, this.p2 + k, this.p3);
  }

  divPow3(k: number): Z9Dyadic6 {
    assertNonNegativeInt(k, 'Z9Dyadic6.divPow3 k');
    return Z9Dyadic6.create(this.num, this.p2, this.p3 + k);
  }

  mul(rhs: Z9Dyadic6): Z9Dyadic6 {
    if (this.isZero() || rhs.isZero()) {
      return Z9Dyadic6.ZERO;
    }
    return Z9Dyadic6.create(
      this.num.mul(rhs.num),
      this.p2 + rhs.p2,
      this.p3 + rhs.p3,
    );
  }

  conj(): Z9Dyadic6 {
    if (this.isZero()) {
      return Z9Dyadic6.ZERO;
    }
    return Z9Dyadic6.create(this.num.conj(), this.p2, this.p3);
  }

  eq(rhs: Z9Dyadic6): boolean {
    return this.p2 === rhs.p2 && this.p3 === rhs.p3 && this.num.eq(rhs.num);
  }

  isZero(): boolean {
    return this.num.isZero();
  }

  pow(exponent: number): Z9Dyadic6 {
    assertNonNegativeInt(exponent, 'Z9Dyadic6.pow exponent');
    let result = Z9Dyadic6.ONE;
    let base: Z9Dyadic6 = this;
    let exp = exponent;
    while (exp > 0) {
      if ((exp & 1) === 1) {
        result = result.mul(base);
      }
      exp >>>= 1;
      if (exp > 0) {
        base = base.mul(base);
      }
    }
    return result;
  }

  toComplex(): Complex {
    const c = this.num.toComplex();
    const denom = 2 ** this.p2 * 3 ** this.p3;
    return {
      re: c.re / denom,
      im: c.im / denom,
    };
  }
}

/** Exact n x n identity matrix over Z[zeta_9][1/6]. */
export function z9MatIdentity(size: number): Z9Dyadic6[][] {
  assertNonNegativeInt(size, 'z9MatIdentity size');
  const out: Z9Dyadic6[][] = [];
  for (let i = 0; i < size; i += 1) {
    const row: Z9Dyadic6[] = new Array<Z9Dyadic6>(size);
    for (let j = 0; j < size; j += 1) {
      row[j] = i === j ? Z9Dyadic6.ONE : Z9Dyadic6.ZERO;
    }
    out.push(row);
  }
  return out;
}

/** Exact matrix multiplication over Z[zeta_9][1/6]. */
export function z9MatMul(
  a: readonly (readonly Z9Dyadic6[])[],
  b: readonly (readonly Z9Dyadic6[])[],
): Z9Dyadic6[][] {
  const rows = a.length;
  const inner = rows > 0 ? a[0]!.length : 0;
  if (b.length !== inner) {
    throw new RangeError(`z9MatMul dimension mismatch: ${rows}x${inner} vs ${b.length}x?`);
  }
  const cols = inner > 0 ? b[0]!.length : 0;
  const out: Z9Dyadic6[][] = [];
  for (let i = 0; i < rows; i += 1) {
    const rowA = a[i]!;
    const outRow: Z9Dyadic6[] = new Array<Z9Dyadic6>(cols);
    for (let j = 0; j < cols; j += 1) {
      let acc = Z9Dyadic6.ZERO;
      for (let k = 0; k < inner; k += 1) {
        const aik = rowA[k]!;
        const bkj = b[k]![j]!;
        if (!aik.isZero() && !bkj.isZero()) {
          acc = acc.add(aik.mul(bkj));
        }
      }
      outRow[j] = acc;
    }
    out.push(outRow);
  }
  return out;
}

/** Exact Hermitian adjoint A^dagger over Z[zeta_9][1/6]. */
export function z9MatDag(a: readonly (readonly Z9Dyadic6[])[]): Z9Dyadic6[][] {
  const rows = a.length;
  const cols = rows > 0 ? a[0]!.length : 0;
  const out: Z9Dyadic6[][] = [];
  for (let j = 0; j < cols; j += 1) {
    const outRow: Z9Dyadic6[] = new Array<Z9Dyadic6>(rows);
    for (let i = 0; i < rows; i += 1) {
      outRow[i] = a[i]![j]!.conj();
    }
    out.push(outRow);
  }
  return out;
}

/** Exact matrix equality over Z[zeta_9][1/6]. */
export function z9MatEq(
  a: readonly (readonly Z9Dyadic6[])[],
  b: readonly (readonly Z9Dyadic6[])[],
): boolean {
  if (a.length !== b.length) {
    return false;
  }
  for (let i = 0; i < a.length; i += 1) {
    const rowA = a[i]!;
    const rowB = b[i]!;
    if (rowA.length !== rowB.length) {
      return false;
    }
    for (let j = 0; j < rowA.length; j += 1) {
      if (!rowA[j]!.eq(rowB[j]!)) {
        return false;
      }
    }
  }
  return true;
}

/** Exact matrix power A^exponent over Z[zeta_9][1/6]. */
export function z9MatPow(
  a: readonly (readonly Z9Dyadic6[])[],
  exponent: number,
): Z9Dyadic6[][] {
  assertNonNegativeInt(exponent, 'z9MatPow exponent');
  const size = a.length;
  let result = z9MatIdentity(size);
  let base: Z9Dyadic6[][] = a.map((row) => [...row]);
  let exp = exponent;
  while (exp > 0) {
    if ((exp & 1) === 1) {
      result = z9MatMul(result, base);
    }
    exp >>>= 1;
    if (exp > 0) {
      base = z9MatMul(base, base);
    }
  }
  return result;
}

/** Exact Kronecker product A (x) B over Z[zeta_9][1/6]. */
export function z9Kronecker(
  a: readonly (readonly Z9Dyadic6[])[],
  b: readonly (readonly Z9Dyadic6[])[],
): Z9Dyadic6[][] {
  const rowsA = a.length;
  const colsA = rowsA > 0 ? a[0]!.length : 0;
  const rowsB = b.length;
  const colsB = rowsB > 0 ? b[0]!.length : 0;
  const out: Z9Dyadic6[][] = [];
  for (let i = 0; i < rowsA; i += 1) {
    const rowA = a[i]!;
    for (let r = 0; r < rowsB; r += 1) {
      const rowB = b[r]!;
      const outRow: Z9Dyadic6[] = new Array<Z9Dyadic6>(colsA * colsB);
      for (let j = 0; j < colsA; j += 1) {
        const aij = rowA[j]!;
        for (let c = 0; c < colsB; c += 1) {
          outRow[j * colsB + c] = aij.mul(rowB[c]!);
        }
      }
      out.push(outRow);
    }
  }
  return out;
}
