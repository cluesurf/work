/**
 * Deterministic verification test suite for @cluesurf/work TypeScript modules:
 * exact cyclotomic arithmetic, dense complex matrices, Hermitian Jacobi
 * eigensolver, von Neumann entropy and bipartition cuts, and canonical SHA-256
 * verification harnesses.
 */

import assert from 'node:assert/strict';
import { describe, test } from 'node:test';
import {
  Z9Dyadic6,
  ZCyc9,
  ZOmega,
  z9Kronecker,
  z9MatDag,
  z9MatEq,
  z9MatIdentity,
  z9MatMul,
  z9MatPow,
} from './cyclotomic9.ts';
import {
  binaryEntropyBits,
  bipartitionMinCutBits,
  purity,
  quantumMutualInfoBits,
  shannonEntropyBits,
  vonNeumannEntropyBits,
} from './entropy.ts';
import {
  C_ONE,
  C_ZERO,
  type Complex,
  cAbsSq,
  cAdd,
  cConj,
  cMul,
  cPolar,
  cScale,
  cSub,
  complex,
  hermitianEigenvalues,
  matDag,
  matMul,
  matTrace,
  matUnitErr,
  outerProduct,
  partialTraceMixed,
  partialTracePure,
} from './matrix.ts';
import {
  assertMutantRejected,
  canonicalJson,
  runGateSuite,
  sha256Hex,
  verifyPayloadSha256,
} from './verify.ts';

function assertNear(actual: number, expected: number, tolerance: number, label: string): void {
  const diff = Math.abs(actual - expected);
  assert.ok(
    diff <= tolerance,
    `${label}: expected ${expected} (+/- ${tolerance}), got ${actual} (diff ${diff})`,
  );
}

/** Builds a deterministic complex unitary matrix of size n via chained complex Givens rotations. */
function deterministicUnitary(size: number): Complex[][] {
  const u: Complex[][] = Array.from({ length: size }, (_, i) =>
    Array.from({ length: size }, (_, j) => (i === j ? C_ONE : C_ZERO)),
  );
  // Apply two deterministic sweeps of complex Givens rotations with irrational-ratio angles.
  for (let sweep = 0; sweep < 2; sweep += 1) {
    for (let p = 0; p < size - 1; p += 1) {
      const q = (p + 1 + sweep * 3) % size;
      if (p === q) {
        continue;
      }
      const idx = sweep * size + p + 1;
      const theta = (idx * 0.6180339887498949) * Math.PI;
      const phi = (idx * 0.4142135623730951) * Math.PI;
      const c = Math.cos(theta);
      const s = Math.sin(theta);
      const phase = cPolar(1, phi);
      const phaseConj = cConj(phase);
      // Left-multiply rows p and q by [[c, s e^{i phi}], [-s e^{-i phi}, c]]
      for (let col = 0; col < size; col += 1) {
        const up = u[p]![col]!;
        const uq = u[q]![col]!;
        u[p]![col] = cAdd(cScale(up, c), cMul(cScale(phase, s), uq));
        u[q]![col] = cAdd(cMul(cScale(phaseConj, -s), up), cScale(uq, c));
      }
    }
  }
  return u;
}

/** Builds the exact 12x12 bare mixer M = G_3 (x) D (x) (zeta_9 * D) over Z[zeta_9][1/6]. */
function buildBareMixer12(): Z9Dyadic6[][] {
  const minusOneThird = Z9Dyadic6.create(ZCyc9.fromInt(-1), 0, 1);
  const twoThirds = Z9Dyadic6.create(ZCyc9.fromInt(2), 0, 1);
  const grover3: Z9Dyadic6[][] = [
    [minusOneThird, twoThirds, twoThirds],
    [twoThirds, minusOneThird, twoThirds],
    [twoThirds, twoThirds, minusOneThird],
  ];

  // Half-coin D = (1/2) [[2 + omega, -omega], [-omega, 2 + omega]] with D^6 = I_2
  const halfDiag = Z9Dyadic6.create(ZCyc9.fromInt(2).add(ZCyc9.OMEGA), 1, 0);
  const halfOff = Z9Dyadic6.create(ZCyc9.OMEGA.neg(), 1, 0);
  const halfCoin: Z9Dyadic6[][] = [
    [halfDiag, halfOff],
    [halfOff, halfDiag],
  ];

  // Phased half-coin zeta_9 * D with exact minimal order 18
  const phasedHalfCoin: Z9Dyadic6[][] = halfCoin.map((row) =>
    row.map((entry) => entry.mul(Z9Dyadic6.ZETA)),
  );

  return z9Kronecker(z9Kronecker(grover3, halfCoin), phasedHalfCoin);
}

/** Builds the 2-qubit controlled-phase state |psi(theta)> = (|00> + |01> + |10> + e^{i theta}|11>) / 2. */
function controlledPhasePair(theta: number): Complex[] {
  return [
    complex(0.5, 0),
    complex(0.5, 0),
    complex(0.5, 0),
    cPolar(0.5, theta),
  ];
}

/** Tensor product of two state vectors |a> (x) |b>. */
function kronState(a: readonly Complex[], b: readonly Complex[]): Complex[] {
  const out: Complex[] = new Array<Complex>(a.length * b.length);
  for (let i = 0; i < a.length; i += 1) {
    for (let j = 0; j < b.length; j += 1) {
      out[i * b.length + j] = cMul(a[i]!, b[j]!);
    }
  }
  return out;
}

describe('cyclotomic9 exact ring arithmetic', () => {
  test('1. ZOmega satisfies Eisenstein ring axioms and omega^3 = 1', () => {
    const w = ZOmega.OMEGA;
    const w2 = w.mul(w);
    assert.ok(w2.eq(ZOmega.OMEGA_SQ));
    assert.ok(w2.add(w).add(ZOmega.ONE).eq(ZOmega.ZERO));
    assert.ok(w.pow(3).eq(ZOmega.ONE));
    assert.ok(!w.pow(1).eq(ZOmega.ONE));
    assert.ok(!w.pow(2).eq(ZOmega.ONE));

    const x = new ZOmega(3n, -5n);
    const y = new ZOmega(-7n, 2n);
    const z = new ZOmega(4n, 9n);
    assert.ok(x.add(y).eq(y.add(x)));
    assert.ok(x.mul(y).eq(y.mul(x)));
    assert.ok(x.mul(y).mul(z).eq(x.mul(y.mul(z))));
    assert.ok(x.mul(y.add(z)).eq(x.mul(y).add(x.mul(z))));
    assert.ok(x.sub(y).add(y).eq(x));
    assert.ok(x.conj().conj().eq(x));
  });

  test('2. ZOmega field norm is exact and multiplicative N(xy) = N(x)N(y)', () => {
    const samples = [
      new ZOmega(0n, 0n),
      new ZOmega(1n, 0n),
      new ZOmega(0n, 1n),
      new ZOmega(2n, -3n),
      new ZOmega(-5n, -4n),
      new ZOmega(7n, 11n),
    ];
    for (const x of samples) {
      const prodConj = x.mul(x.conj());
      assert.equal(prodConj.b, 0n);
      assert.equal(prodConj.a, x.normSq());
      assert.ok(x.normSq() >= 0n);
      for (const y of samples) {
        assert.equal(x.mul(y).normSq(), x.normSq() * y.normSq());
      }
    }
  });

  test('3. ZCyc9 satisfies X^6 + X^3 + 1 = 0, zeta_9^9 = 1, and ZOmega homomorphism', () => {
    const zeta = ZCyc9.ZETA;
    assert.ok(zeta.pow(6).add(zeta.pow(3)).add(ZCyc9.ONE).eq(ZCyc9.ZERO));
    assert.ok(zeta.pow(9).eq(ZCyc9.ONE));
    for (let k = 1; k < 9; k += 1) {
      assert.ok(!zeta.pow(k).eq(ZCyc9.ONE), `zeta_9^${k} must not equal 1`);
      assert.ok(zeta.pow(k).eq(ZCyc9.powZeta(k)));
    }
    assert.ok(ZCyc9.OMEGA.pow(3).eq(ZCyc9.ONE));

    const x = new ZOmega(5n, -3n);
    const y = new ZOmega(-2n, 7n);
    const ex = ZCyc9.fromOmega(x);
    const ey = ZCyc9.fromOmega(y);
    assert.ok(ex.add(ey).eq(ZCyc9.fromOmega(x.add(y))));
    assert.ok(ex.mul(ey).eq(ZCyc9.fromOmega(x.mul(y))));
    assert.ok(ex.conj().eq(ZCyc9.fromOmega(x.conj())));
  });

  test('4. ZCyc9 complex embedding preserves multiplication and conjugation', () => {
    const a = new ZCyc9([2n, -1n, 3n, 0n, -2n, 1n]);
    const b = new ZCyc9([-3n, 2n, 0n, 4n, 1n, -2n]);

    const ca = a.toComplex();
    const cb = b.toComplex();
    const prodDirect = a.mul(b).toComplex();
    const prodFloat = cMul(ca, cb);
    assertNear(prodDirect.re, prodFloat.re, 1e-13, 'ZCyc9 mul Re');
    assertNear(prodDirect.im, prodFloat.im, 1e-13, 'ZCyc9 mul Im');

    const conjDirect = a.conj().toComplex();
    const conjFloat = cConj(ca);
    assertNear(conjDirect.re, conjFloat.re, 1e-13, 'ZCyc9 conj Re');
    assertNear(conjDirect.im, conjFloat.im, 1e-13, 'ZCyc9 conj Im');
    assert.ok(a.conj().conj().eq(a));
  });

  test('5. Z9Dyadic6 exact (omega - omega^2)/3 squares to -1/3 and matches i/sqrt(3)', () => {
    const iOverSqrt3 = Z9Dyadic6.I_OVER_SQRT3;
    const sq = iOverSqrt3.mul(iOverSqrt3);
    const minusOneThird = Z9Dyadic6.create(ZCyc9.fromInt(-1), 0, 1);
    assert.ok(sq.eq(minusOneThird), '((omega - omega^2)/3)^2 must equal -1/3 exactly');
    assert.equal(sq.p2, 0);
    assert.equal(sq.p3, 1);

    // Exact canonical reduction: (6 * zeta_9) / (2^1 * 3^1) == zeta_9 with p2 = 0, p3 = 0
    const reducible = Z9Dyadic6.create(ZCyc9.ZETA.scale(6n), 1, 1);
    assert.ok(reducible.eq(Z9Dyadic6.ZETA));
    assert.equal(reducible.p2, 0);
    assert.equal(reducible.p3, 0);

    const c = iOverSqrt3.toComplex();
    assertNear(c.re, 0, 1e-15, 'i/sqrt(3) Re');
    assertNear(c.im, 1 / Math.sqrt(3), 1e-15, 'i/sqrt(3) Im');
  });

  test('6. Exact 2x2 half-coin over Z[zeta_9][1/6] is unitary with minimal order 6', () => {
    const a = Z9Dyadic6.create(ZCyc9.fromInt(2).add(ZCyc9.OMEGA), 1, 0);
    const b = Z9Dyadic6.create(ZCyc9.OMEGA.neg(), 1, 0);
    const d: Z9Dyadic6[][] = [
      [a, b],
      [b, a],
    ];
    const id2 = z9MatIdentity(2);
    assert.ok(z9MatEq(z9MatMul(z9MatDag(d), d), id2), 'D^dagger D must equal I_2');
    assert.ok(z9MatEq(z9MatPow(d, 6), id2), 'D^6 must equal I_2');
    for (let k = 1; k < 6; k += 1) {
      assert.ok(!z9MatEq(z9MatPow(d, k), id2), `D^${k} must not equal I_2`);
    }
  });

  test('7. Exact 12x12 bare mixer satisfies M^dagger M = I and M^18 = I with zero drift', () => {
    const mixer = buildBareMixer12();
    assert.equal(mixer.length, 12);
    for (let i = 0; i < 12; i += 1) {
      assert.equal(mixer[i]!.length, 12);
      for (let j = 0; j < 12; j += 1) {
        assert.ok(!mixer[i]![j]!.isZero(), `Entry (${i},${j}) of 12x12 bare mixer should be nonzero`);
      }
    }

    const id12 = z9MatIdentity(12);
    assert.ok(z9MatEq(z9MatMul(z9MatDag(mixer), mixer), id12), 'M^dagger M must equal I_12 exactly');

    // Compute exact powers M^1 .. M^18 sequentially to verify zero denominator/ring drift
    let power = id12;
    for (let step = 1; step <= 18; step += 1) {
      power = z9MatMul(power, mixer);
      if (step < 18) {
        assert.ok(!z9MatEq(power, id12), `M^${step} must not equal I_12`);
      } else {
        assert.ok(z9MatEq(power, id12), 'M^18 must equal I_12 with exact zero drift');
      }
    }
    assert.ok(z9MatEq(z9MatPow(mixer, 18), id12));
  });

  test('8. Complex embedding of 12x12 bare mixer has unitarity error < 1e-14', () => {
    const mixer = buildBareMixer12();
    const mixerComplex: Complex[][] = mixer.map((row) =>
      row.map((entry) => entry.toComplex()),
    );
    const unitErr = matUnitErr(mixerComplex);
    assert.ok(unitErr < 1e-14, `Expected unitarity error < 1e-14, got ${unitErr}`);

    let powComplex = mixerComplex;
    for (let step = 2; step <= 18; step += 1) {
      powComplex = matMul(powComplex, mixerComplex);
    }
    const tr = matTrace(powComplex);
    assertNear(tr.re, 12, 1e-12, 'Tr(M^18) Re');
    assertNear(tr.im, 0, 1e-12, 'Tr(M^18) Im');
  });
});

describe('matrix operations, partial trace, and Hermitian Jacobi eigensolver', () => {
  test('9. Complex scalar helpers satisfy field rules and Euler identity', () => {
    const a = complex(3, -4);
    const b = complex(-2, 5);
    assert.deepEqual(cAdd(a, b), complex(1, 1));
    assert.deepEqual(cSub(a, b), complex(5, -9));
    assert.deepEqual(cMul(a, b), complex(14, 23));
    assert.deepEqual(cConj(a), complex(3, 4));
    assert.equal(cAbsSq(a), 25);
    assert.deepEqual(cScale(a, 2), complex(6, -8));

    const euler = cAdd(cPolar(1, Math.PI), C_ONE);
    assertNear(euler.re, 0, 1e-15, 'e^{i pi} + 1 Re');
    assertNear(euler.im, 0, 1e-15, 'e^{i pi} + 1 Im');
  });

  test('10. Dense matrix operations satisfy trace, adjoint, unitarity, and projector laws', () => {
    const u = deterministicUnitary(4);
    assert.ok(matUnitErr(u) < 1e-14);
    const trId = matTrace(matMul(matDag(u), u));
    assertNear(trId.re, 4, 1e-14, 'Tr(U^dagger U) Re');
    assertNear(trId.im, 0, 1e-14, 'Tr(U^dagger U) Im');

    const psi: Complex[] = [
      complex(0.5, 0),
      complex(0, 0.5),
      complex(-0.5, 0),
      complex(0, -0.5),
    ];
    const rho = outerProduct(psi);
    const rhoSq = matMul(rho, rho);
    assertNear(matTrace(rho).re, 1, 1e-15, 'Tr(|psi><psi|)');
    for (let i = 0; i < 4; i += 1) {
      for (let j = 0; j < 4; j += 1) {
        assertNear(rhoSq[i]![j]!.re, rho[i]![j]!.re, 1e-15, `rho^2 Re (${i},${j})`);
        assertNear(rhoSq[i]![j]!.im, rho[i]![j]!.im, 1e-15, `rho^2 Im (${i},${j})`);
      }
    }
  });

  test('11. partialTracePure matches partialTraceMixed across non-contiguous keepAxes', () => {
    const raw: Complex[] = Array.from({ length: 16 }, (_, idx) =>
      cPolar(1 + (idx % 5) * 0.25, (idx + 1) * 0.37),
    );
    const norm = Math.sqrt(raw.reduce((acc, z) => acc + cAbsSq(z), 0));
    const psi = raw.map((z) => cScale(z, 1 / norm));
    const fullRho = outerProduct(psi);
    const dims = [2, 2, 2, 2];

    const keepSets: number[][] = [[0], [2], [0, 2], [2, 0], [1, 3], [0, 1, 3]];
    for (const keepAxes of keepSets) {
      const fromPure = partialTracePure(psi, dims, keepAxes);
      const fromMixed = partialTraceMixed(fullRho, dims, keepAxes);
      assert.equal(fromPure.length, fromMixed.length);
      assertNear(matTrace(fromPure).re, 1, 1e-14, `Tr(rho) for [${keepAxes.join(',')}]`);
      for (let r = 0; r < fromPure.length; r += 1) {
        for (let c = 0; c < fromPure.length; c += 1) {
          assertNear(fromPure[r]![c]!.re, fromMixed[r]![c]!.re, 1e-14, `Re (${r},${c})`);
          assertNear(fromPure[r]![c]!.im, fromMixed[r]![c]!.im, 1e-14, `Im (${r},${c})`);
        }
      }
    }
  });

  test('12. Hermitian Jacobi eigensolver matches closed-form spectra on 2x2 and 4x4 matrices', () => {
    // 2x2 complex Hermitian: 2 I + 3 X - 4 Y + 5 Z => eigenvalues 2 +/- sqrt(9 + 16 + 25) = 2 +/- sqrt(50)
    const h2: Complex[][] = [
      [complex(7, 0), complex(3, 4)],
      [complex(3, -4), complex(-3, 0)],
    ];
    const eigs2 = hermitianEigenvalues(h2);
    const expected2 = [2 - Math.sqrt(50), 2 + Math.sqrt(50)];
    assertNear(eigs2[0]!, expected2[0]!, 1e-13, '2x2 eig 0');
    assertNear(eigs2[1]!, expected2[1]!, 1e-13, '2x2 eig 1');

    // 4x4 complex Hermitian with mixed signs and repeated eigenvalue
    const target4 = [-3.25, -0.5, -0.5, 4.75];
    const u4 = deterministicUnitary(4);
    const diag4: Complex[][] = Array.from({ length: 4 }, (_, i) =>
      Array.from({ length: 4 }, (_, j) => (i === j ? complex(target4[i]!, 0) : C_ZERO)),
    );
    const h4 = matMul(matMul(u4, diag4), matDag(u4));
    const eigs4 = hermitianEigenvalues(h4);
    for (let k = 0; k < 4; k += 1) {
      assertNear(eigs4[k]!, target4[k]!, 1e-13, `4x4 eig ${k}`);
    }
  });

  test('13. Hermitian Jacobi eigensolver achieves < 1e-12 accuracy on 16x16 complex Hermitian matrix', () => {
    const n = 16;
    const target = Array.from({ length: n }, (_, k) => -3.5 + 0.45 * k + (k % 3 === 0 ? 0.07 : 0));
    target.sort((a, b) => a - b);

    const u = deterministicUnitary(n);
    assert.ok(matUnitErr(u) < 1e-13, '16x16 unitary construction error');

    const diag: Complex[][] = Array.from({ length: n }, (_, i) =>
      Array.from({ length: n }, (_, j) => (i === j ? complex(target[i]!, 0) : C_ZERO)),
    );
    const h16 = matMul(matMul(u, diag), matDag(u));
    const eigs = hermitianEigenvalues(h16);
    assert.equal(eigs.length, n);
    for (let k = 0; k < n; k += 1) {
      assertNear(eigs[k]!, target[k]!, 1e-12, `16x16 eig ${k}`);
    }
  });

  test('14. Hermitian Jacobi eigensolver handles 0x0, 1x1, zero, identity, and extreme scales', () => {
    assert.deepEqual(hermitianEigenvalues([]), []);
    assert.deepEqual(hermitianEigenvalues([[complex(-2.5, 0)]]), [-2.5]);

    const zero3: Complex[][] = Array.from({ length: 3 }, () => [C_ZERO, C_ZERO, C_ZERO]);
    assert.deepEqual(hermitianEigenvalues(zero3), [0, 0, 0]);

    const tinyScale = 1e-12;
    const tinyH: Complex[][] = [
      [complex(2 * tinyScale, 0), complex(0, tinyScale)],
      [complex(0, -tinyScale), complex(2 * tinyScale, 0)],
    ];
    const tinyEigs = hermitianEigenvalues(tinyH);
    assertNear(tinyEigs[0]!, tinyScale, 1e-25, 'tiny eig 0');
    assertNear(tinyEigs[1]!, 3 * tinyScale, 1e-25, 'tiny eig 1');

    const hugeScale = 1e12;
    const hugeH: Complex[][] = [
      [complex(2 * hugeScale, 0), complex(0, hugeScale)],
      [complex(0, -hugeScale), complex(2 * hugeScale, 0)],
    ];
    const hugeEigs = hermitianEigenvalues(hugeH);
    assertNear(hugeEigs[0]! / hugeScale, 1, 1e-13, 'huge eig 0');
    assertNear(hugeEigs[1]! / hugeScale, 3, 1e-13, 'huge eig 1');
  });
});

describe('entropy, mutual information, and bipartition cuts', () => {
  test('15. binaryEntropyBits and shannonEntropyBits match exact analytic values', () => {
    assert.equal(binaryEntropyBits(0), 0);
    assert.equal(binaryEntropyBits(1), 0);
    assertNear(binaryEntropyBits(0.5), 1, 1e-15, 'h2(1/2)');
    assertNear(binaryEntropyBits(0.25), 2 - 0.75 * Math.log2(3), 1e-15, 'h2(1/4)');

    const uniform8 = new Array<number>(8).fill(1 / 8);
    assertNear(shannonEntropyBits(uniform8), 3, 1e-15, 'H(uniform_8)');
    assert.equal(shannonEntropyBits([1, 0, 0, 0]), 0);
  });

  test('16. Bell state has S(A) = 1.0, purity = 0.5, I(A:B) = 2.0, minCut = 1.0', () => {
    const invSqrt2 = Math.SQRT1_2;
    const bell: Complex[] = [
      complex(invSqrt2, 0),
      C_ZERO,
      C_ZERO,
      complex(invSqrt2, 0),
    ];
    const rhoA = partialTracePure(bell, [2, 2], [0]);
    assertNear(vonNeumannEntropyBits(rhoA), 1, 1e-14, 'Bell S(A)');
    assertNear(purity(rhoA), 0.5, 1e-14, 'Bell purity(rho_A)');
    assertNear(quantumMutualInfoBits(bell, [2, 2], [0], [1]), 2, 1e-14, 'Bell I(A:B)');

    const cut = bipartitionMinCutBits(bell, [2, 2]);
    assert.equal(cut.cutCount, 1);
    assertNear(cut.minCutBits, 1, 1e-14, 'Bell minCutBits');
  });

  test('17. Product state has S(A) = 0.0, purity = 1.0, I(A:B) = 0.0, minCut = 0.0', () => {
    const a: Complex[] = [cPolar(Math.sqrt(0.3), 0.4), cPolar(Math.sqrt(0.7), -1.1)];
    const b: Complex[] = [cPolar(Math.sqrt(0.8), 2.2), cPolar(Math.sqrt(0.2), 0.7)];
    const product = kronState(a, b);
    const rhoA = partialTracePure(product, [2, 2], [0]);
    assertNear(vonNeumannEntropyBits(rhoA), 0, 1e-14, 'Product S(A)');
    assertNear(purity(rhoA), 1, 1e-14, 'Product purity(rho_A)');
    assertNear(quantumMutualInfoBits(product, [2, 2], [0], [1]), 0, 1e-14, 'Product I(A:B)');

    const cut = bipartitionMinCutBits(product, [2, 2]);
    assert.equal(cut.cutCount, 1);
    assertNear(cut.minCutBits, 0, 1e-14, 'Product minCutBits');
  });

  test('18. 4-slot B(R) = 2 h_2((1 + cos(k pi / 18)) / 2) matches analytic values for k in {0,1,3,5,9}', () => {
    const ks = [0, 1, 3, 5, 9];
    const dims = [2, 2, 2, 2];
    for (const k of ks) {
      const theta = (k * Math.PI) / 9;
      const pair = controlledPhasePair(theta);
      const fourSlot = kronState(pair, pair);
      const rhoRegion = partialTracePure(fourSlot, dims, [0, 2]);
      const boundaryEntropy = vonNeumannEntropyBits(rhoRegion);
      const expected = 2 * binaryEntropyBits((1 + Math.cos((k * Math.PI) / 18)) / 2);

      assertNear(boundaryEntropy, expected, 1e-12, `4-slot B(R) at k=${k}`);

      // Single-pair quantum mutual information I(0:1) also equals 2 h_2((1 + cos(k pi / 18)) / 2)
      const pairMutual = quantumMutualInfoBits(fourSlot, dims, [0], [1]);
      assertNear(pairMutual, expected, 1e-12, `4-slot I(0:1) at k=${k}`);
    }
  });

  test('19. 3-qubit W state and 4-qubit GHZ state bipartition min-cuts are exact', () => {
    const invSqrt3 = 1 / Math.sqrt(3);
    const wState: Complex[] = [
      C_ZERO,
      complex(invSqrt3, 0), // |001>
      complex(invSqrt3, 0), // |010>
      C_ZERO,
      complex(invSqrt3, 0), // |100>
      C_ZERO,
      C_ZERO,
      C_ZERO,
    ];
    const wCut = bipartitionMinCutBits(wState, [2, 2, 2]);
    assert.equal(wCut.cutCount, 3);
    assertNear(wCut.minCutBits, binaryEntropyBits(1 / 3), 1e-13, 'W-state minCut');

    const ghz4: Complex[] = new Array<Complex>(16).fill(C_ZERO);
    ghz4[0] = complex(Math.SQRT1_2, 0);
    ghz4[15] = complex(Math.SQRT1_2, 0);
    const ghzCut = bipartitionMinCutBits(ghz4, [2, 2, 2, 2]);
    assert.equal(ghzCut.cutCount, 7);
    assertNear(ghzCut.minCutBits, 1, 1e-13, 'GHZ-4 minCut');
  });

  test('20. Werner mixed state entropy and purity match exact closed-form spectrum', () => {
    const p = 0.6;
    const bell: Complex[] = [
      complex(Math.SQRT1_2, 0),
      C_ZERO,
      C_ZERO,
      complex(Math.SQRT1_2, 0),
    ];
    const proj = outerProduct(bell);
    const werner: Complex[][] = Array.from({ length: 4 }, (_, i) =>
      Array.from({ length: 4 }, (_, j) => {
        const base = cScale(proj[i]![j]!, p);
        return i === j ? cAdd(base, complex((1 - p) / 4, 0)) : base;
      }),
    );
    const lBig = (1 + 3 * p) / 4;
    const lSmall = (1 - p) / 4;
    const expectedEntropy = shannonEntropyBits([lBig, lSmall, lSmall, lSmall]);
    const expectedPurity = lBig * lBig + 3 * lSmall * lSmall;

    assertNear(vonNeumannEntropyBits(werner), expectedEntropy, 1e-13, 'Werner S(rho)');
    assertNear(purity(werner), expectedPurity, 1e-13, 'Werner purity');
  });
});

describe('canonical JSON, SHA-256 verification, and gate harness', () => {
  test('21. canonicalJson recursively sorts object keys, normalizes -0, and rejects non-finite numbers', () => {
    const a = { z: 1, a: { d: -0, b: [3, { y: true, x: null }] }, m: 'ok', skip: undefined };
    const b = { m: 'ok', a: { b: [3, { x: null, y: true }], d: 0 }, z: 1 };
    const canonA = canonicalJson(a);
    const canonB = canonicalJson(b);
    assert.equal(canonA, '{"a":{"b":[3,{"x":null,"y":true}],"d":0},"m":"ok","z":1}');
    assert.equal(canonA, canonB);

    assert.throws(() => canonicalJson({ bad: Number.NaN }), RangeError);
    assert.throws(() => canonicalJson({ bad: Number.POSITIVE_INFINITY }), RangeError);
  });

  test('22. sha256Hex matches standard SHA-256 test vectors for strings and Uint8Array', () => {
    assert.equal(
      sha256Hex(''),
      'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
    );
    assert.equal(
      sha256Hex('abc'),
      'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad',
    );
    const bytes = new TextEncoder().encode('abc');
    assert.equal(sha256Hex(bytes), sha256Hex('abc'));
  });

  test('23. verifyPayloadSha256 validates canonical digest independent of key order and catches tampering', () => {
    const payload = {
      version: 1,
      metrics: { zeta_order: 9, mixer_order: 18 },
      tags: ['exact', 'deterministic'],
    };
    const digest = sha256Hex(canonicalJson(payload));

    // Reorder keys and pretty-print with arbitrary whitespace
    const signedText = JSON.stringify(
      {
        payload_sha256: digest,
        tags: ['exact', 'deterministic'],
        metrics: { mixer_order: 18, zeta_order: 9 },
        version: 1,
      },
      null,
      2,
    );
    const verified = verifyPayloadSha256(signedText);
    assert.equal(verified.ok, true);
    assert.equal(verified.expected, digest);
    assert.equal(verified.actual, digest);

    // Tamper with a nested value
    const tamperedText = signedText.replace('18', '17');
    const tampered = verifyPayloadSha256(tamperedText);
    assert.equal(tampered.ok, false);
    assert.equal(tampered.expected, digest);
    assert.notEqual(tampered.actual, digest);

    // Custom digest field name
    const customText = JSON.stringify({ sha: digest, ...payload });
    assert.equal(verifyPayloadSha256(customText, 'sha').ok, true);
    assert.equal(verifyPayloadSha256('not-json').ok, false);
  });

  test('24. assertMutantRejected kills false/throwing mutants and flags surviving mutants', () => {
    // Live mathematical mutant: perturb (0,0) of 12x12 bare mixer and verify M^18 != I
    const mutatedMixer = buildBareMixer12();
    mutatedMixer[0]![0] = mutatedMixer[0]![0]!.add(Z9Dyadic6.ONE);
    const killedFalse = assertMutantRejected('perturbed_mixer_order_18', () =>
      z9MatEq(z9MatPow(mutatedMixer, 18), z9MatIdentity(12)),
    );
    assert.deepEqual(killedFalse, { name: 'perturbed_mixer_order_18', killed: true });

    const killedThrow = assertMutantRejected('negative_probability_rejected', () => {
      binaryEntropyBits(-0.1);
      return true;
    });
    assert.deepEqual(killedThrow, { name: 'negative_probability_rejected', killed: true });

    const survived = assertMutantRejected('tautology_check', () => true);
    assert.deepEqual(survived, { name: 'tautology_check', killed: false });
  });

  test('25. runGateSuite reports full pass and captures failing gate details deterministically', () => {
    const passing = runGateSuite([
      {
        id: 'G1',
        label: 'omega_cubed_identity',
        run: () => {
          assert.ok(ZOmega.OMEGA.pow(3).eq(ZOmega.ONE));
        },
      },
      {
        id: 'G2',
        label: 'bell_entropy_one_bit',
        run: () => {
          const bell = [complex(Math.SQRT1_2), C_ZERO, C_ZERO, complex(Math.SQRT1_2)];
          assertNear(vonNeumannEntropyBits(partialTracePure(bell, [2, 2], [0])), 1, 1e-14, 'G2');
        },
      },
    ]);
    assert.deepEqual(passing, {
      passed: true,
      passedCount: 2,
      totalCount: 2,
      failures: [],
    });

    const failing = runGateSuite([
      { id: 'G1', label: 'ok_gate', run: () => {} },
      {
        id: 'G2',
        label: 'broken_invariant',
        run: () => {
          throw new Error('drift exceeded bound');
        },
      },
    ]);
    assert.equal(failing.passed, false);
    assert.equal(failing.passedCount, 1);
    assert.equal(failing.totalCount, 2);
    assert.deepEqual(failing.failures, ['G2 (broken_invariant): drift exceeded bound']);
  });
});
