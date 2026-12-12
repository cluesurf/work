/**
 * Deterministic information-theoretic and entanglement measures in base-2 bits:
 * binary entropy, Shannon entropy, von Neumann entropy, purity, quantum mutual
 * information, and exact bipartition minimum-cut entropy.
 */

import {
  type Complex,
  cAbsSq,
  hermitianEigenvalues,
  partialTracePure,
} from './matrix.ts';

const PROB_TOLERANCE = 1e-12;

/** Binary Shannon entropy h_2(p) = -p log_2(p) - (1 - p) log_2(1 - p) in bits. */
export function binaryEntropyBits(p: number): number {
  if (!Number.isFinite(p) || p < -PROB_TOLERANCE || p > 1 + PROB_TOLERANCE) {
    throw new RangeError(`binaryEntropyBits requires p in [0, 1], received ${p}`);
  }
  const clamped = Math.min(1, Math.max(0, p));
  if (clamped === 0 || clamped === 1) {
    return 0;
  }
  return -(clamped * Math.log2(clamped) + (1 - clamped) * Math.log2(1 - clamped));
}

/** Discrete Shannon entropy H(p) = -sum_i p_i log_2(p_i) in bits. */
export function shannonEntropyBits(probs: readonly number[]): number {
  let entropy = 0;
  for (let i = 0; i < probs.length; i += 1) {
    const p = probs[i]!;
    if (!Number.isFinite(p) || p < -PROB_TOLERANCE) {
      throw new RangeError(
        `shannonEntropyBits encountered invalid probability ${p} at index ${i}`,
      );
    }
    if (p > 0) {
      entropy -= p * Math.log2(p);
    }
  }
  return entropy < 0 && entropy > -PROB_TOLERANCE ? 0 : entropy;
}

/** Von Neumann entropy S(rho) = -Tr(rho log_2 rho) in bits via Hermitian Jacobi. */
export function vonNeumannEntropyBits(
  rho: readonly (readonly Complex[])[],
): number {
  const eigenvalues = hermitianEigenvalues(rho);
  const clipped: number[] = new Array<number>(eigenvalues.length);
  for (let i = 0; i < eigenvalues.length; i += 1) {
    const lam = eigenvalues[i]!;
    if (lam < -1e-9) {
      throw new RangeError(
        `vonNeumannEntropyBits encountered negative eigenvalue ${lam}`,
      );
    }
    clipped[i] = lam > 0 ? lam : 0;
  }
  return shannonEntropyBits(clipped);
}

/** State purity Tr(rho^2) for a square complex density matrix rho. */
export function purity(rho: readonly (readonly Complex[])[]): number {
  const n = rho.length;
  let sum = 0;
  for (let i = 0; i < n; i += 1) {
    const rowI = rho[i]!;
    if (rowI.length !== n) {
      throw new RangeError(`purity requires a square matrix, row ${i} has length ${rowI.length}`);
    }
    for (let j = 0; j < n; j += 1) {
      const a = rowI[j]!;
      const b = rho[j]![i]!;
      sum += a.re * b.re - a.im * b.im;
    }
  }
  return sum;
}

function productOfDims(dims: readonly number[], axes: readonly number[]): number {
  let prod = 1;
  for (const axis of axes) {
    prod *= dims[axis]!;
  }
  return prod;
}

function complementAxes(axisCount: number, axes: readonly number[]): number[] {
  const present = new Uint8Array(axisCount);
  for (const axis of axes) {
    present[axis] = 1;
  }
  const rest: number[] = [];
  for (let a = 0; a < axisCount; a += 1) {
    if (present[a] === 0) {
      rest.push(a);
    }
  }
  return rest;
}

function pureSubsystemEntropyBits(
  psi: readonly Complex[],
  dims: readonly number[],
  axes: readonly number[],
  isNormalized: boolean,
): number {
  const axisCount = dims.length;
  if (axes.length === 0) {
    return 0;
  }
  if (axes.length === axisCount && isNormalized) {
    return 0;
  }
  if (isNormalized) {
    const comp = complementAxes(axisCount, axes);
    const keepDim = productOfDims(dims, axes);
    const compDim = productOfDims(dims, comp);
    const reducedAxes = compDim < keepDim ? comp : axes;
    return vonNeumannEntropyBits(partialTracePure(psi, dims, reducedAxes));
  }
  return vonNeumannEntropyBits(partialTracePure(psi, dims, axes));
}

function stateNormSq(psi: readonly Complex[]): number {
  let acc = 0;
  for (let i = 0; i < psi.length; i += 1) {
    acc += cAbsSq(psi[i]!);
  }
  return acc;
}

/**
 * Quantum mutual information I(A : B) = S(A) + S(B) - S(A union B) in bits
 * for disjoint subsystems A and B of a pure state |psi>.
 */
export function quantumMutualInfoBits(
  psi: readonly Complex[],
  dims: readonly number[],
  subsystemA: readonly number[],
  subsystemB: readonly number[],
): number {
  const axisCount = dims.length;
  const seen = new Uint8Array(axisCount);
  for (const axis of subsystemA) {
    if (!Number.isInteger(axis) || axis < 0 || axis >= axisCount) {
      throw new RangeError(`subsystemA contains out-of-range axis ${axis}`);
    }
    if (seen[axis] === 1) {
      throw new RangeError(`subsystemA contains duplicate axis ${axis}`);
    }
    seen[axis] = 1;
  }
  for (const axis of subsystemB) {
    if (!Number.isInteger(axis) || axis < 0 || axis >= axisCount) {
      throw new RangeError(`subsystemB contains out-of-range axis ${axis}`);
    }
    if (seen[axis] === 1) {
      throw new RangeError(`subsystemA and subsystemB must be disjoint (shared axis ${axis})`);
    }
    seen[axis] = 1;
  }

  const normalized = Math.abs(stateNormSq(psi) - 1) <= 1e-9;
  const entropyA = pureSubsystemEntropyBits(psi, dims, subsystemA, normalized);
  const entropyB = pureSubsystemEntropyBits(psi, dims, subsystemB, normalized);
  const combinedAxes = [...subsystemA, ...subsystemB];
  const entropyAB = pureSubsystemEntropyBits(psi, dims, combinedAxes, normalized);
  const mutualInfo = entropyA + entropyB - entropyAB;
  return mutualInfo < 0 && mutualInfo > -1e-11 ? 0 : mutualInfo;
}

/**
 * Minimum entanglement entropy S(A) over all 2^(n-1) - 1 nontrivial unordered
 * bipartitions {A, A^c} of an n-subsystem pure state |psi>.
 */
export function bipartitionMinCutBits(
  psi: readonly Complex[],
  dims: readonly number[],
): { minCutBits: number; cutCount: number } {
  const axisCount = dims.length;
  if (axisCount <= 1) {
    return { minCutBits: 0, cutCount: 0 };
  }
  if (axisCount > 20) {
    throw new RangeError(
      `bipartitionMinCutBits supports up to 20 subsystems, received ${axisCount}`,
    );
  }

  const normalized = Math.abs(stateNormSq(psi) - 1) <= 1e-9;
  const fullMask = (1 << axisCount) - 1;
  let minCutBits = Number.POSITIVE_INFINITY;
  let cutCount = 0;

  // Fix axis 0 in subsystem A to visit every unordered nontrivial bipartition once.
  for (let mask = 1; mask < fullMask; mask += 2) {
    const axesA: number[] = [];
    for (let bit = 0; bit < axisCount; bit += 1) {
      if ((mask & (1 << bit)) !== 0) {
        axesA.push(bit);
      }
    }
    const cutBits = pureSubsystemEntropyBits(psi, dims, axesA, normalized);
    if (cutBits < minCutBits) {
      minCutBits = cutBits;
    }
    cutCount += 1;
  }

  return {
    minCutBits: minCutBits === Number.POSITIVE_INFINITY ? 0 : minCutBits,
    cutCount,
  };
}
