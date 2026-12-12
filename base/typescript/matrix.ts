/**
 * Deterministic complex scalar arithmetic, dense complex matrix operations,
 * arbitrary multi-partite partial trace, and real-embedded Hermitian Jacobi
 * eigensolver. Zero external dependencies, zero randomness.
 */

export interface Complex {
  readonly re: number;
  readonly im: number;
}

export const C_ZERO: Complex = { re: 0, im: 0 };
export const C_ONE: Complex = { re: 1, im: 0 };
export const C_I: Complex = { re: 0, im: 1 };

export function complex(re: number, im = 0): Complex {
  return { re, im };
}

export function cAdd(a: Complex, b: Complex): Complex {
  return { re: a.re + b.re, im: a.im + b.im };
}

export function cSub(a: Complex, b: Complex): Complex {
  return { re: a.re - b.re, im: a.im - b.im };
}

export function cMul(a: Complex, b: Complex): Complex {
  return {
    re: a.re * b.re - a.im * b.im,
    im: a.re * b.im + a.im * b.re,
  };
}

export function cConj(a: Complex): Complex {
  return { re: a.re, im: -a.im };
}

export function cAbsSq(a: Complex): number {
  return a.re * a.re + a.im * a.im;
}

export function cPolar(radius: number, theta: number): Complex {
  return {
    re: radius * Math.cos(theta),
    im: radius * Math.sin(theta),
  };
}

export function cScale(a: Complex, scalar: number): Complex {
  return { re: a.re * scalar, im: a.im * scalar };
}

function getRow(matrix: readonly (readonly Complex[])[], rowIndex: number): readonly Complex[] {
  const row = matrix[rowIndex];
  if (row === undefined) {
    throw new RangeError(`Matrix row index ${rowIndex} out of bounds`);
  }
  return row;
}

function getEntry(row: readonly Complex[], colIndex: number): Complex {
  const entry = row[colIndex];
  if (entry === undefined) {
    throw new RangeError(`Matrix column index ${colIndex} out of bounds`);
  }
  return entry;
}

function assertRectangularMatrix(
  matrix: readonly (readonly Complex[])[],
  label: string,
): { rows: number; cols: number } {
  const rows = matrix.length;
  if (rows === 0) {
    return { rows: 0, cols: 0 };
  }
  const cols = getRow(matrix, 0).length;
  for (let r = 1; r < rows; r += 1) {
    if (getRow(matrix, r).length !== cols) {
      throw new RangeError(`${label} row ${r} has inconsistent column count`);
    }
  }
  return { rows, cols };
}

function assertSquareMatrix(
  matrix: readonly (readonly Complex[])[],
  label: string,
): number {
  const { rows, cols } = assertRectangularMatrix(matrix, label);
  if (rows !== cols) {
    throw new RangeError(`${label} must be square, received ${rows}x${cols}`);
  }
  return rows;
}

/** Dense complex matrix multiplication C = A * B. */
export function matMul(
  a: readonly (readonly Complex[])[],
  b: readonly (readonly Complex[])[],
): Complex[][] {
  const dimA = assertRectangularMatrix(a, 'matMul left operand');
  const dimB = assertRectangularMatrix(b, 'matMul right operand');
  if (dimA.cols !== dimB.rows) {
    throw new RangeError(
      `matMul dimension mismatch: ${dimA.rows}x${dimA.cols} vs ${dimB.rows}x${dimB.cols}`,
    );
  }
  const out: Complex[][] = [];
  for (let i = 0; i < dimA.rows; i += 1) {
    const rowA = getRow(a, i);
    const outRow: Complex[] = new Array<Complex>(dimB.cols);
    for (let j = 0; j < dimB.cols; j += 1) {
      let re = 0;
      let im = 0;
      for (let k = 0; k < dimA.cols; k += 1) {
        const aik = getEntry(rowA, k);
        const bkj = getEntry(getRow(b, k), j);
        re += aik.re * bkj.re - aik.im * bkj.im;
        im += aik.re * bkj.im + aik.im * bkj.re;
      }
      outRow[j] = { re, im };
    }
    out.push(outRow);
  }
  return out;
}

/** Conjugate transpose (Hermitian adjoint) A^dagger. */
export function matDag(a: readonly (readonly Complex[])[]): Complex[][] {
  const { rows, cols } = assertRectangularMatrix(a, 'matDag operand');
  const out: Complex[][] = [];
  for (let j = 0; j < cols; j += 1) {
    const outRow: Complex[] = new Array<Complex>(rows);
    for (let i = 0; i < rows; i += 1) {
      const entry = getEntry(getRow(a, i), j);
      outRow[i] = { re: entry.re, im: -entry.im };
    }
    out.push(outRow);
  }
  return out;
}

/** Trace of a square complex matrix. */
export function matTrace(a: readonly (readonly Complex[])[]): Complex {
  const n = assertSquareMatrix(a, 'matTrace operand');
  let re = 0;
  let im = 0;
  for (let i = 0; i < n; i += 1) {
    const entry = getEntry(getRow(a, i), i);
    re += entry.re;
    im += entry.im;
  }
  return { re, im };
}

/** Frobenius unitarity error ||U^dagger U - I||_F for a square matrix U. */
export function matUnitErr(u: readonly (readonly Complex[])[]): number {
  const n = assertSquareMatrix(u, 'matUnitErr operand');
  const prod = matMul(matDag(u), u);
  let sumSq = 0;
  for (let i = 0; i < n; i += 1) {
    const row = getRow(prod, i);
    for (let j = 0; j < n; j += 1) {
      const entry = getEntry(row, j);
      const diffRe = i === j ? entry.re - 1 : entry.re;
      const diffIm = entry.im;
      sumSq += diffRe * diffRe + diffIm * diffIm;
    }
  }
  return Math.sqrt(sumSq);
}

/** Outer product |ket><bra| (defaults to |ket><ket| when bra is omitted). */
export function outerProduct(
  ket: readonly Complex[],
  bra: readonly Complex[] = ket,
): Complex[][] {
  const rows = ket.length;
  const cols = bra.length;
  const out: Complex[][] = [];
  for (let i = 0; i < rows; i += 1) {
    const ki = ket[i];
    if (ki === undefined) {
      throw new RangeError(`outerProduct ket index ${i} out of bounds`);
    }
    const outRow: Complex[] = new Array<Complex>(cols);
    for (let j = 0; j < cols; j += 1) {
      const bj = bra[j];
      if (bj === undefined) {
        throw new RangeError(`outerProduct bra index ${j} out of bounds`);
      }
      outRow[j] = {
        re: ki.re * bj.re + ki.im * bj.im,
        im: ki.im * bj.re - ki.re * bj.im,
      };
    }
    out.push(outRow);
  }
  return out;
}

interface PartitionTables {
  readonly totalDim: number;
  readonly keepDim: number;
  readonly traceDim: number;
  readonly keepOffsets: Int32Array;
  readonly traceOffsets: Int32Array;
}

function buildOffsetTable(
  axes: readonly number[],
  dims: readonly number[],
  strides: readonly number[],
): Int32Array {
  let dimProduct = 1;
  for (const axis of axes) {
    const d = dims[axis];
    if (d === undefined) {
      throw new RangeError(`Axis ${axis} out of range`);
    }
    dimProduct *= d;
  }
  const offsets = new Int32Array(dimProduct);
  for (let flat = 0; flat < dimProduct; flat += 1) {
    let rem = flat;
    let offset = 0;
    for (let k = axes.length - 1; k >= 0; k -= 1) {
      const axis = axes[k];
      if (axis === undefined) {
        continue;
      }
      const d = dims[axis]!;
      const stride = strides[axis]!;
      const coord = rem % d;
      rem = (rem - coord) / d;
      offset += coord * stride;
    }
    offsets[flat] = offset;
  }
  return offsets;
}

function buildPartitionTables(
  dims: readonly number[],
  keepAxes: readonly number[],
): PartitionTables {
  const axisCount = dims.length;
  let totalDim = 1;
  for (let a = 0; a < axisCount; a += 1) {
    const d = dims[a];
    if (d === undefined || !Number.isInteger(d) || d < 1) {
      throw new RangeError(`Invalid subsystem dimension at axis ${a}: ${String(d)}`);
    }
    totalDim *= d;
  }

  const keptFlags = new Uint8Array(axisCount);
  for (const axis of keepAxes) {
    if (!Number.isInteger(axis) || axis < 0 || axis >= axisCount) {
      throw new RangeError(`keepAxes contains out-of-range axis ${axis}`);
    }
    if (keptFlags[axis] === 1) {
      throw new RangeError(`keepAxes contains duplicate axis ${axis}`);
    }
    keptFlags[axis] = 1;
  }

  const traceAxes: number[] = [];
  for (let a = 0; a < axisCount; a += 1) {
    if (keptFlags[a] === 0) {
      traceAxes.push(a);
    }
  }

  const strides = new Array<number>(axisCount);
  let stride = 1;
  for (let a = axisCount - 1; a >= 0; a -= 1) {
    strides[a] = stride;
    stride *= dims[a]!;
  }

  const keepOffsets = buildOffsetTable(keepAxes, dims, strides);
  const traceOffsets = buildOffsetTable(traceAxes, dims, strides);
  return {
    totalDim,
    keepDim: keepOffsets.length,
    traceDim: traceOffsets.length,
    keepOffsets,
    traceOffsets,
  };
}

/**
 * Reduced density matrix rho_A = Tr_{A^c}(|psi><psi|) for a pure state vector psi
 * on a multi-partite Hilbert space with subsystem dimensions `dims`.
 */
export function partialTracePure(
  psi: readonly Complex[],
  dims: readonly number[],
  keepAxes: readonly number[],
): Complex[][] {
  const { totalDim, keepDim, traceDim, keepOffsets, traceOffsets } =
    buildPartitionTables(dims, keepAxes);
  if (psi.length !== totalDim) {
    throw new RangeError(
      `partialTracePure state length ${psi.length} does not match product of dims (${totalDim})`,
    );
  }

  const rho: Complex[][] = Array.from({ length: keepDim }, () =>
    new Array<Complex>(keepDim),
  );
  for (let r = 0; r < keepDim; r += 1) {
    const baseR = keepOffsets[r]!;
    const rowR = rho[r]!;
    for (let c = r; c < keepDim; c += 1) {
      const baseC = keepOffsets[c]!;
      let re = 0;
      let im = 0;
      for (let t = 0; t < traceDim; t += 1) {
        const off = traceOffsets[t]!;
        const a = psi[baseR + off]!;
        const b = psi[baseC + off]!;
        re += a.re * b.re + a.im * b.im;
        im += a.im * b.re - a.re * b.im;
      }
      if (r === c) {
        rowR[c] = { re, im: 0 };
      } else {
        rowR[c] = { re, im };
        rho[c]![r] = { re, im: -im };
      }
    }
  }
  return rho;
}

/**
 * Reduced density matrix rho_A = Tr_{A^c}(rho) for a mixed density matrix rho
 * on a multi-partite Hilbert space with subsystem dimensions `dims`.
 */
export function partialTraceMixed(
  rho: readonly (readonly Complex[])[],
  dims: readonly number[],
  keepAxes: readonly number[],
): Complex[][] {
  const { totalDim, keepDim, traceDim, keepOffsets, traceOffsets } =
    buildPartitionTables(dims, keepAxes);
  const n = assertSquareMatrix(rho, 'partialTraceMixed operand');
  if (n !== totalDim) {
    throw new RangeError(
      `partialTraceMixed matrix dimension ${n} does not match product of dims (${totalDim})`,
    );
  }

  const out: Complex[][] = [];
  for (let r = 0; r < keepDim; r += 1) {
    const baseR = keepOffsets[r]!;
    const outRow: Complex[] = new Array<Complex>(keepDim);
    for (let c = 0; c < keepDim; c += 1) {
      const baseC = keepOffsets[c]!;
      let re = 0;
      let im = 0;
      for (let t = 0; t < traceDim; t += 1) {
        const off = traceOffsets[t]!;
        const entry = getEntry(getRow(rho, baseR + off), baseC + off);
        re += entry.re;
        im += entry.im;
      }
      outRow[c] = { re, im };
    }
    out.push(outRow);
  }
  return out;
}

/**
 * Deterministic cyclic Rutishauser Jacobi eigensolver for a real symmetric
 * m x m matrix stored in row-major Float64Array form. Returns eigenvalues sorted
 * in ascending order.
 */
function realSymmetricJacobiEigenvalues(
  matrix: Float64Array,
  m: number,
): number[] {
  if (m === 0) {
    return [];
  }
  if (m === 1) {
    return [matrix[0]!];
  }

  let scale = 0;
  for (let i = 0; i < m * m; i += 1) {
    const absVal = Math.abs(matrix[i]!);
    if (!Number.isFinite(absVal)) {
      throw new RangeError('Non-finite entry encountered in Hermitian matrix');
    }
    if (absVal > scale) {
      scale = absVal;
    }
  }
  if (scale === 0) {
    return new Array<number>(m).fill(0);
  }

  const a = new Float64Array(m * m);
  const invScale = 1 / scale;
  for (let i = 0; i < m * m; i += 1) {
    a[i] = matrix[i]! * invScale;
  }

  const maxSweeps = 100;
  for (let sweep = 0; sweep < maxSweeps; sweep += 1) {
    let offDiagSum = 0;
    let maxOff = 0;
    for (let p = 0; p < m - 1; p += 1) {
      const rowOffset = p * m;
      for (let q = p + 1; q < m; q += 1) {
        const absVal = Math.abs(a[rowOffset + q]!);
        offDiagSum += absVal;
        if (absVal > maxOff) {
          maxOff = absVal;
        }
      }
    }
    if (maxOff <= 1e-15) {
      break;
    }

    const threshold = sweep < 3 ? (0.2 * offDiagSum) / (m * m) : 0;

    for (let p = 0; p < m - 1; p += 1) {
      const rowP = p * m;
      for (let q = p + 1; q < m; q += 1) {
        const apq = a[rowP + q]!;
        const absApq = Math.abs(apq);
        if (absApq <= 1e-16) {
          continue;
        }
        if (sweep < 3 && absApq <= threshold) {
          continue;
        }

        const rowQ = q * m;
        const app = a[rowP + p]!;
        const aqq = a[rowQ + q]!;
        const diff = aqq - app;

        let t: number;
        if (absApq < 1e-100 * Math.abs(diff)) {
          t = apq / diff;
        } else {
          const tau = diff / (2 * apq);
          t = (tau >= 0 ? 1 : -1) / (Math.abs(tau) + Math.hypot(1, tau));
        }

        const c = 1 / Math.hypot(1, t);
        const s = t * c;
        const rho = s / (1 + c);
        const h = t * apq;

        a[rowP + p] = app - h;
        a[rowQ + q] = aqq + h;
        a[rowP + q] = 0;
        a[rowQ + p] = 0;

        for (let k = 0; k < m; k += 1) {
          if (k === p || k === q) {
            continue;
          }
          const rowK = k * m;
          const akp = a[rowK + p]!;
          const akq = a[rowK + q]!;
          const newAkp = akp - s * (akq + rho * akp);
          const newAkq = akq + s * (akp - rho * akq);
          a[rowK + p] = newAkp;
          a[rowP + k] = newAkp;
          a[rowK + q] = newAkq;
          a[rowQ + k] = newAkq;
        }
      }
    }
  }

  const eigenvalues = new Array<number>(m);
  for (let i = 0; i < m; i += 1) {
    eigenvalues[i] = a[i * m + i]! * scale;
  }
  eigenvalues.sort((x, y) => x - y);
  return eigenvalues;
}

/**
 * Deterministic Hermitian Jacobi eigensolver using the 2n x 2n real-symmetric
 * block embedding [[Re, -Im], [Im, Re]]. Every eigenvalue of the n x n Hermitian
 * input appears with exact multiplicity 2 in the real embedding. Returns the n
 * real eigenvalues sorted in ascending order.
 */
export function hermitianEigenvalues(
  rho: readonly (readonly Complex[])[],
): number[] {
  const n = assertSquareMatrix(rho, 'hermitianEigenvalues operand');
  if (n === 0) {
    return [];
  }
  if (n === 1) {
    const entry = getEntry(getRow(rho, 0), 0);
    if (!Number.isFinite(entry.re)) {
      throw new RangeError('Non-finite diagonal entry in 1x1 Hermitian matrix');
    }
    return [entry.re];
  }

  const m = 2 * n;
  const embedded = new Float64Array(m * m);

  // Symmetrize H_sym = (H + H^dagger) / 2 into A = Re(H_sym), B = Im(H_sym)
  for (let i = 0; i < n; i += 1) {
    const rowI = getRow(rho, i);
    const diag = getEntry(rowI, i);
    embedded[i * m + i] = diag.re;
    embedded[(i + n) * m + (i + n)] = diag.re;
    embedded[i * m + (i + n)] = 0;
    embedded[(i + n) * m + i] = 0;

    for (let j = i + 1; j < n; j += 1) {
      const hij = getEntry(rowI, j);
      const hji = getEntry(getRow(rho, j), i);
      const aij = 0.5 * (hij.re + hji.re);
      const bij = 0.5 * (hij.im - hji.im);

      // Top-left block: A (symmetric)
      embedded[i * m + j] = aij;
      embedded[j * m + i] = aij;
      // Bottom-right block: A (symmetric)
      embedded[(i + n) * m + (j + n)] = aij;
      embedded[(j + n) * m + (i + n)] = aij;
      // Top-right block: -B (with B skew-symmetric, so (-B)_{ij} = -bij, (-B)_{ji} = +bij)
      embedded[i * m + (j + n)] = -bij;
      embedded[j * m + (i + n)] = bij;
      // Bottom-left block: B (transpose of top-right: B_{ij} = bij, B_{ji} = -bij)
      embedded[(i + n) * m + j] = bij;
      embedded[(j + n) * m + i] = -bij;
    }
  }

  const doubled = realSymmetricJacobiEigenvalues(embedded, m);
  const eigenvalues = new Array<number>(n);
  for (let k = 0; k < n; k += 1) {
    eigenvalues[k] = 0.5 * (doubled[2 * k]! + doubled[2 * k + 1]!);
  }
  return eigenvalues;
}
