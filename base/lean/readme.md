# Work (Lean 4)

Standalone Lean `4.35.0` formalization library (`module`-system native) covering exact `D₄` root systems, Hurwitz quaternions, binary tetrahedral group `2T = SL(2, 3)`, `Q₈ < SU(2)` gauge invariants, `Spin(10)` anomaly cancellation, real analysis, spectral contraction, Mathlib bridges, chiral `SU(5)` overlap audits, and Hurwitz prime-orbit blocking theorems.

## Base Modules (`Work.Base.*`)

| Module | Summary |
| :--- | :--- |
| `Work.Base.BinaryTetrahedral` | Exact `ℤ[ω]` Eisenstein arithmetic, `2T = SL(2, 3)` character table and faithful `SU(2)` spinor representation, and 24-element doubled Hurwitz quaternion units `Quat2` |
| `Work.Base.D4Roots` | Exact `D₄` and `ℤ⁴` coordinate tables, rank-1 through rank-4 integer tensor moments, and polymorphic `[CommRing R]` `O(4)` isotropic polynomial contractions |
| `Work.Base.Fin24` | Equivariant `Fin 24` Boolean predicates, kernel-friendly `Fin n` sums, `48`-component `GF(3)` symplectic pairing `symp48`, and fast `Bool` list helpers |
| `Work.Base.LinearAlgebra` | Exact `4 × 4` Laplace determinant expansion, involution chiral projectors, `1 / √2` identities, unitary-invariant complex Frobenius norm, and real power bounds |
| `Work.Base.MathlibBridges` | Bridges to Mathlib `RootPairing` for `D₄`, `QuaternionGroup 2` and `SL(2, ZMod 3)` embeddings in `SU(2)`, Sylvester `Matrix.PosDef`, cyclotomic polynomials, and `O⁺(4, 1; ℤ[√2])` / `SO⁺(3, 1)` Lorentz boosts |
| `Work.Base.Q8` | Exact Gaussian-integer `ℤ[i]` arithmetic, `Q₈ < SU(2)` unitary matrix representation, and non-Abelian triangular/square plaquette and matter-link gauge invariance |
| `Work.Base.RealAnalysis` | Mean-value monotonicity, 4th-order cosine Taylor bounds, Jordan coercivity, `sin(π / 18)`, arctan cubic bounds, complex unit-circle phases, and logarithmic-radius bounds |
| `Work.Base.Spectral` | Dobrushin weighted/unweighted block-matrix power contraction, exact `2 × 2` symmetric orthogonal diagonalization, Rayleigh bounds, and finite `ℓ¹`-to-`ℓ²` Cauchy-Schwarz |
| `Work.Base.Spin10` | Exact `16`-Weyl `Spin(10)` generation quantum numbers, local gauge/gravitational anomaly cancellations, Witten `SU(2)_L` doublet count, `ℤ₆` center congruence, and `sin² θ_W = 3 / 8` |

## Theorem Modules (`Work.*`)

| Module | Summary |
| :--- | :--- |
| `Work.D4ChiralSU5PfaffianAndGrassmannBlocking` | Exact `15 × 15` `SU(5)` symmetric unitary color pairing matrix on `10 ⊕ 5bar`, `2 × 2` / `4 × 4` Pfaffian congruence and log-phase frame invariance, UV-limit auxiliary reflection positivity, and 4-generator Grassmann Berezin blocking |
| `Work.ChiralSU5D4AuditAndObstructions` | Coarsened-link admissibility cliff and binomial correlation-length envelope, `stage(P, C)` Neumann invertibility and spectral-flow rank collapse, finite-`u` heat-kernel mirror leakage, and `D₄` vs `ℤ⁴` Wilson-Dirac doubler bands |
| `Work.HurwitzPrimeOrbitDecomposition` | Exact `25`-coloring and norm-5 Hurwitz blocking unification (`ker h = M_{q_5} D₄`), Hurwitz unit difference-norm census and Bezout free action for `gcd(N(q), 6) = 1`, prime-square orbit counts, and irrational `SO(4)` prime blocking hierarchy |

## Build

From the repository root:

```sh
lake build
```
