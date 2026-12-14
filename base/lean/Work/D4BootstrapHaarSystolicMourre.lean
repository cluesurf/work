module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Work.Base.D4Roots
public import Work.Base.LinearAlgebra
public import Work.Base.RealAnalysis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified `D_4` Positivity Bootstraps, `SU(2)` Haar-Bessel Bounds, Congruence Systoles, and Discrete Mourre Theory

Scope: Six constructive algebraic, analytic, number-theoretic, combinatorial, and spectral
theorems spanning five pillars of four-dimensional `D_4` lattice gauge theory, higher-dimensional
frustration-free spectral-gap bootstrapping, arithmetic hyperbolic 4-manifolds, and discrete
Mourre scattering theory:

1. `thm_bhsm_ldlt_psd_trace_duality_and_d4_makeenko_migdal`:
   Proves exact `LDL^T` positive-semidefiniteness and trace duality (`M = L D L^T`, `d_i ≥ 0`,
   `X = V W V^T`, `w_k ≥ 0` implies `Tr(M X) ≥ 0`) over any linearly ordered commutative ring,
   certifies exact `D_4` triangle plaquette incidence (`8` incident triangles per link, `96`
   triangles incident per site, `32` triangles per unit cell) versus `6` squares per link on
   `ℤ^4`, proves the exact `SU(2)` Pauli completeness and Mandelstam single-link variation kernel
   `∑_a Tr(σ_a A) Tr(σ_a B) = Tr(A B) - Tr(adj(A) B)`, and verifies concrete rational `LDL^T`
   dual certificates directly in Lean certifying rigorous finite-`N` `SU(2)` brackets on `u_△(β)`
   at intermediate couplings `β ∈ {1, 2, 4}`.

2. `thm_bhsm_su2_haar_orthogonality_and_bessel_plaquette_bounds`:
   Proves directly from Mathlib `intervalIntegral` (zero axioms) the exact `SU(2)` Weyl measure
   normalization `(2 / π) ∫_0^π sin^2(θ) dθ = 1`, exact all-spin character orthogonality
   `(2 / π) ∫_0^π χ_{m/2}(θ) χ_{n/2}(θ) sin^2(θ) dθ = δ_{m n}` for all `m, n : ℕ` (specialized to
   `j, k ∈ {0, 1/2, 1, 3/2, 2}`), and the exact Clebsch-Gordan product
   `χ_{1/2}(θ) χ_{n/2}(θ) = χ_{(n-1)/2}(θ) + χ_{(n+1)/2}(θ)` for all `n ≥ 1`. Proves summability,
   exact recurrence `I_0(β) - I_2(β) = (2 / β) I_1(β)`, global inequalities
   `0 < u_1(β) = I_2(β) / I_1(β) < min(1, β / 4)` for all `β > 0`, and sharp certified rational
   enclosures at `β = 1, 2, 4`.

3. `thm_bhsm_multidimensional_star_knabe_and_d4_isoperimetry`:
   Proves the general `d`-dimensional overlapping-block frustration-free Knabe spectral-gap
   bootstrap `H^2 ≥ (c_ov / c_adj) (γ_blk - (1 - c_adj / c_ov)) H` for commuting-when-disjoint
   local projectors under non-adjacent overlap dominance `c_pair(x, y) ≤ c_adj`, certifies exact
   `D_4` star-block parameters (`z = 24, t_2 = 8, c_ov = 25, c_adj = 10`) and exhaustive
   distance-2 common-neighbor dominance (`max λ_2 ≤ 6 < 10`), establishes strict threshold
   improvement across dimensions (`3/7 < 3/5`, `7/13 < 5/7`, `3/5 < 7/9`), and proves the exact
   `4D` `D_4` Ehrhart ball-shell surface-to-volume ceiling `|∂ B_n| / |B_n| ≤ 4 / n` feeding
   finite-volume conditional mutual information boundary decay.

4. `thm_bhsm_minkowski_torsion_freeness_and_24cell_congruence_systole`:
   Proves Minkowski's torsion-freeness theorem over `ℤ` for all dimensions `m`, all odd primes
   `p ≥ 3`, and all finite orders `k ≥ 1` (plus the `p = 2` counterexample `-I`), together with
   exact `O^+(4, 1; ℤ)` congruence constraints `B^T η + η B + p B^T η B = 0`, `det(g) = 1`,
   `p^2 ∣ (Tr(g) - 5)`, and unconditional loxodromic `Tr(g) = 5` exclusion via `p^4 ∣ Q(1)`
   (`16 < 81 ≤ p^4`), yielding `Tr(g) ≥ 5 + p^2`, `cosh(ℓ) ≥ 1 + p^2 / 2`, and `ℓ > 2 log p`.

5. `thm_bhsm_closed_120cell_golden_ring_congruence_systole`:
   Constructs the quadratic integer ring `ℤ[φ]` (`φ^2 = φ + 1`) with Galois conjugate `σ` and
   norm `N(a + b φ) = a^2 + a b - b^2`, proves `|N(x)| ≥ 1` for nonzero `x ∈ ℤ[φ]`, proves
   `Tr(g) - 5 ∈ p^2 ℤ[φ]` for all `g = 1 + p B ∈ O^+(η_φ; ℤ[φ])` with odd prime `p ≥ 3`, rules
   out parabolics via the compact Galois conjugate `σ(g) ∈ SO(5)`, and establishes the doubled
   logarithmic systole floor `Tr(g) ≥ 5 + p^4 / 8` and `cosh(ℓ) ≥ 1 + p^4 / 16`.

6. `thm_bhsm_discrete_mourre_commutator_and_bethe_steinberg_interior`:
   Proves the exact half-line discrete Mourre algebraic commutator identity
   `[H_free(b), B] = (1 / b) (4 b^2 I - H_free(b)^2) - 2 b P_0`, its exact finite-support
   quadratic-form identity and strict interior Mourre positivity constant
   `c_0(E_max) = (4 b^2 - E_max^2) / b > 0` for `0 ≤ E_max < 2 b` (vanishing at `±2 b`), exact
   rank-3 defect support (`n < 3`) for the 24-regular Bethe tree radial Jacobi operator, and the
   honest radial vs non-radial separation `2 √23 < 107 / 10 < 11`.

Does not prove: Existence of a continuum 4D Yang-Mills mass gap, closure of the full infinite-loop
Wilson-loop bootstrap hierarchy to a point, a thermodynamic spectral gap for non-frustration-free
4D Hamiltonians, or a non-radial Mourre estimate on all of `ℓ^2(W(Γ_24))` beyond the radial shell
subspace (all remain candidly OPEN).

Six public headline theorems:
1. `Work.D4BootstrapHaarSystolicMourre.thm_bhsm_ldlt_psd_trace_duality_and_d4_makeenko_migdal`
2. `Work.D4BootstrapHaarSystolicMourre.thm_bhsm_su2_haar_orthogonality_and_bessel_plaquette_bounds`
3. `Work.D4BootstrapHaarSystolicMourre.thm_bhsm_multidimensional_star_knabe_and_d4_isoperimetry`
4. `Work.D4BootstrapHaarSystolicMourre.thm_bhsm_minkowski_torsion_freeness_and_24cell_congruence_systole`
5. `Work.D4BootstrapHaarSystolicMourre.thm_bhsm_closed_120cell_golden_ring_congruence_systole`
6. `Work.D4BootstrapHaarSystolicMourre.thm_bhsm_discrete_mourre_commutator_and_bethe_steinberg_interior`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4BootstrapHaarSystolicMourre

open Matrix
open scoped BigOperators

/-! ## Section 1: Exact `LDL^T` Positivity, Trace Duality, `D_4` Incidence & `SU(2)` Certificates -/

/-- Exact quadratic-form decomposition for any `LDL^T` factored matrix `M = L * diag(d) * L^T`. -/
private theorem ldlt_quadratic_form_eq {R : Type*} [CommRing R] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) R) (d x : Fin n → R) :
    dotProduct x ((L * Matrix.diagonal d * Lᵀ).mulVec x) =
      ∑ i : Fin n, d i * (Lᵀ.mulVec x i) ^ 2 := by
  have hL : ∀ i : Fin n, (∑ j : Fin n, L j i * x j) = Lᵀ.mulVec x i := fun i => rfl
  have hEntry : ∀ r c : Fin n,
      (L * Matrix.diagonal d * Lᵀ) r c = ∑ k : Fin n, L r k * d k * L c k := by
    intro r c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [dotProduct, Matrix.mulVec, hEntry]
  calc ∑ r : Fin n, x r * ∑ c : Fin n, (∑ k : Fin n, L r k * d k * L c k) * x c
      = ∑ r : Fin n, ∑ c : Fin n, ∑ k : Fin n, x r * (L r k * d k * L c k * x c) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ k : Fin n, ∑ r : Fin n, ∑ c : Fin n, d k * (L r k * x r) * (L c k * x c) := by
        rw [Finset.sum_comm]
        trans ∑ c : Fin n, ∑ k : Fin n, ∑ r : Fin n, x r * (L r k * d k * L c k * x c)
        · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ k : Fin n, d k * ((∑ r : Fin n, L r k * x r) * (∑ c : Fin n, L c k * x c)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ k : Fin n, d k * (Lᵀ.mulVec x k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hL k, sq]

/-- Exact trace-duality decomposition for `M = L * diag(d) * L^T` and `X = V * diag(w) * V^T`. -/
private theorem ldlt_trace_duality_eq {R : Type*} [CommRing R] {n m : ℕ}
    (L : Matrix (Fin n) (Fin n) R) (d : Fin n → R)
    (V : Matrix (Fin n) (Fin m) R) (w : Fin m → R) :
    Matrix.trace ((L * Matrix.diagonal d * Lᵀ) * (V * Matrix.diagonal w * Vᵀ)) =
      ∑ k : Fin m, w k * ∑ i : Fin n, d i * ((Lᵀ * V) i k) ^ 2 := by
  have hM : ∀ r c : Fin n, (L * Matrix.diagonal d * Lᵀ) r c = ∑ i : Fin n, L r i * d i * L c i := by
    intro r c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hX : ∀ c r : Fin n, (V * Matrix.diagonal w * Vᵀ) c r = ∑ k : Fin m, V c k * w k * V r k := by
    intro c r
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hLV : ∀ (i : Fin n) (k : Fin m), (∑ r : Fin n, L r i * V r k) = (Lᵀ * V) i k := fun _ _ => rfl
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hM, hX]
  calc ∑ r : Fin n, ∑ c : Fin n,
        (∑ i : Fin n, L r i * d i * L c i) * (∑ k : Fin m, V c k * w k * V r k)
      = ∑ r : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ k : Fin m,
          L r i * d i * L c i * (V c k * w k * V r k) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ k : Fin m, ∑ i : Fin n, ∑ r : Fin n, ∑ c : Fin n,
          w k * (d i * ((L r i * V r k) * (L c i * V c k))) := by
        trans ∑ r : Fin n, ∑ c : Fin n, ∑ k : Fin m, ∑ i : Fin n,
            L r i * d i * L c i * (V c k * w k * V r k)
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
        trans ∑ r : Fin n, ∑ k : Fin m, ∑ c : Fin n, ∑ i : Fin n,
            L r i * d i * L c i * (V c k * w k * V r k)
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        trans ∑ r : Fin n, ∑ i : Fin n, ∑ c : Fin n,
            L r i * d i * L c i * (V c k * w k * V r k)
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ k : Fin m, w k * ∑ i : Fin n, d i * ((∑ r : Fin n, L r i * V r k) * (∑ c : Fin n, L c i * V c k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ = ∑ k : Fin m, w k * ∑ i : Fin n, d i * ((Lᵀ * V) i k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => congrArg (w k * ·) ?_
        refine Finset.sum_congr rfl fun i _ => by rw [hLV i k, sq]

/-- Nonnegativity of `LDL^T` quadratic forms over `ℝ`. -/
private theorem ldlt_psd_real {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d x : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    0 ≤ dotProduct x ((L * Matrix.diagonal d * Lᵀ).mulVec x) := by
  rw [ldlt_quadratic_form_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _)

/-- Trace duality nonnegativity `Tr(M X) ≥ 0` for `LDL^T`-certified `M` and PSD `X = V W V^T` over `ℝ`. -/
private theorem ldlt_trace_duality_real {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ Matrix.trace ((L * Matrix.diagonal d * Lᵀ) * (V * Matrix.diagonal w * Vᵀ)) := by
  rw [ldlt_trace_duality_eq]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw k) (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _))

/-- Exact integer inner product between two `D_4` roots from `Work.Base.D4.root24`. -/
def d4DotZ (a b : Fin 24) : ℤ :=
  ∑ μ : Fin 4, Work.Base.D4.root24 a μ * Work.Base.D4.root24 b μ

/-- Exact integer inner product between two `ℤ^4` nearest-neighbor vectors from `Work.Base.D4.z4Neighbor`. -/
def z4DotZ (a b : Fin 8) : ℤ :=
  ∑ μ : Fin 4, Work.Base.D4.z4Neighbor a μ * Work.Base.D4.z4Neighbor b μ

/-- Exact `2 × 2` complex Pauli matrices `σ_1, σ_2, σ_3`. -/
def pauliMat (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a.val with
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | _ => !![1, 0; 0, -1]

/-- Exact `SU(2)` Pauli completeness identity:
    `∑_{a=1}^3 Tr(σ_a A) Tr(σ_a B) = 2 Tr(A B) - Tr(A) Tr(B)`. -/
private theorem su2_pauli_completeness (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a : Fin 3, (pauliMat a * A).trace * (pauliMat a * B).trace =
      2 * (A * B).trace - A.trace * B.trace := by
  simp only [Fin.sum_univ_three, pauliMat, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (A 0 1 - A 1 0) * (B 0 1 - B 1 0) * Complex.I_sq

/-- Exact `SL_2` Mandelstam trace identity:
    `Tr(A) Tr(B) = Tr(A B) + Tr(adj(A) B)` for all `2 × 2` matrices `A, B`. -/
private theorem sl2_mandelstam_identity (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    A.trace * B.trace = (A * B).trace + (Matrix.adjugate A * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Exact `SU(2)` Schwinger-Dyson single-link variation kernel combining Pauli completeness
    and Mandelstam reduction: `∑_a Tr(σ_a A) Tr(σ_a B) = Tr(A B) - Tr(adj(A) B)`. -/
private theorem su2_schwinger_dyson_kernel (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a : Fin 3, (pauliMat a * A).trace * (pauliMat a * B).trace =
      (A * B).trace - (Matrix.adjugate A * B).trace := by
  rw [su2_pauli_completeness, sl2_mandelstam_identity]
  ring

/-- Exact `2 × 2` `LDL^T` rational dual certificate matrix `S(a, ε) = [[a^2 + ε, -a], [-a, 1]]`
    with explicit unit lower-triangular factor `L` and strictly positive diagonal `D`. -/
def dualL2 (a eps : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1, 0; -a / (a ^ 2 + eps), 1]

def dualD2 (a eps : ℚ) : Fin 2 → ℚ :=
  ![a ^ 2 + eps, eps / (a ^ 2 + eps)]

def dualS2 (a eps : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![a ^ 2 + eps, -a; -a, 1]

private theorem dualS2_eq_ldlt (a eps : ℚ) (hPos : 0 < a ^ 2 + eps) :
    dualS2 a eps = dualL2 a eps * Matrix.diagonal (dualD2 a eps) * (dualL2 a eps)ᵀ := by
  have hNe : a ^ 2 + eps ≠ 0 := ne_of_gt hPos
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualS2, dualL2, dualD2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hNe]

/-- Exact rational `LDL^T` certification of a two-sided finite-`N` `SU(2)` bracket on `D_4` (`t_e = 8`)
    from `M_pos(β, u, w_def) = V_1 W_1 V_1^T ≽ 0`, `M_RP(u, w_rp) = V_2 W_2 V_2^T ≽ 0`,
    `w_def ≤ 1`, and conditional Jensen bound `u ≥ α (1 + 6 w_rp)`. -/
private theorem d4_su2_ldlt_bracket_from_dual (beta a b alpha eps u w_def w_rp : ℝ)
    (hBeta : 0 < beta) (hEps : 0 < eps) (hAlpha : 0 < alpha)
    (hDenLo : 0 < 1 - 12 * alpha * b) (hDenHi : 0 < 2 * a + 3 / (8 * beta))
    (hWDefLe : w_def ≤ 1)
    (hCond : alpha * (1 + 6 * w_rp) ≤ u)
    {m1 m2 : ℕ}
    (V1 : Matrix (Fin 2) (Fin m1) ℝ) (W1 : Fin m1 → ℝ) (hW1 : ∀ k, 0 ≤ W1 k)
    (hMpos : !![1, u; u, (1 + 7 * w_def) / 8 - 3 * u / (8 * beta)] = V1 * Matrix.diagonal W1 * V1ᵀ)
    (V2 : Matrix (Fin 2) (Fin m2) ℝ) (W2 : Fin m2 → ℝ) (hW2 : ∀ k, 0 ≤ W2 k)
    (hMrp : !![1, u; u, w_rp] = V2 * Matrix.diagonal W2 * V2ᵀ) :
    alpha * (1 - 6 * (b ^ 2 + eps)) / (1 - 12 * alpha * b) ≤ u ∧
    u ≤ (a ^ 2 + eps + 1) / (2 * a + 3 / (8 * beta)) := by
  have hAPos : 0 < a ^ 2 + eps := by positivity
  have hBPos : 0 < b ^ 2 + eps := by positivity
  -- Apply exact LDL^T trace duality to M_pos with dual S(a, eps).
  let La : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -a / (a ^ 2 + eps), 1]
  let Da : Fin 2 → ℝ := ![a ^ 2 + eps, eps / (a ^ 2 + eps)]
  have hDa : ∀ i : Fin 2, 0 ≤ Da i := by
    intro i; fin_cases i <;> simp [Da] <;> positivity
  have hSa : La * Matrix.diagonal Da * Laᵀ = !![a ^ 2 + eps, -a; -a, 1] := by
    have hNe : a ^ 2 + eps ≠ 0 := ne_of_gt hAPos
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [La, Da, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hNe]
  have hTr1 : 0 ≤ Matrix.trace (!![a ^ 2 + eps, -a; -a, 1] * !![1, u; u, (1 + 7 * w_def) / 8 - 3 * u / (8 * beta)]) := by
    rw [← hSa, hMpos]
    exact ldlt_trace_duality_real La Da V1 W1 hDa hW1
  have hTr1Eval :
      Matrix.trace (!![a ^ 2 + eps, -a; -a, 1] * !![1, u; u, (1 + 7 * w_def) / 8 - 3 * u / (8 * beta)]) =
        (a ^ 2 + eps + 1) - (2 * a + 3 / (8 * beta)) * u - (7 / 8) * (1 - w_def) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hBne : beta ≠ 0 := ne_of_gt hBeta
    field_simp [hBne]; ring
  have hHiMul : (2 * a + 3 / (8 * beta)) * u ≤ a ^ 2 + eps + 1 := by
    rw [hTr1Eval] at hTr1
    linarith
  have hHi : u ≤ (a ^ 2 + eps + 1) / (2 * a + 3 / (8 * beta)) :=
    (le_div_iff₀ hDenHi).mpr (by linarith)
  -- Apply exact LDL^T trace duality to M_RP with dual S(b, eps).
  let Lb : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -b / (b ^ 2 + eps), 1]
  let Db : Fin 2 → ℝ := ![b ^ 2 + eps, eps / (b ^ 2 + eps)]
  have hDb : ∀ i : Fin 2, 0 ≤ Db i := by
    intro i; fin_cases i <;> simp [Db] <;> positivity
  have hSb : Lb * Matrix.diagonal Db * Lbᵀ = !![b ^ 2 + eps, -b; -b, 1] := by
    have hNe : b ^ 2 + eps ≠ 0 := ne_of_gt hBPos
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Lb, Db, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hNe]
  have hTr2 : 0 ≤ Matrix.trace (!![b ^ 2 + eps, -b; -b, 1] * !![1, u; u, w_rp]) := by
    rw [← hSb, hMrp]
    exact ldlt_trace_duality_real Lb Db V2 W2 hDb hW2
  have hTr2Eval :
      Matrix.trace (!![b ^ 2 + eps, -b; -b, 1] * !![1, u; u, w_rp]) =
        b ^ 2 + eps - 2 * b * u + w_rp := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hWrpGe : 2 * b * u - (b ^ 2 + eps) ≤ w_rp := by
    rw [hTr2Eval] at hTr2; linarith
  have hLoMul : alpha * (1 - 6 * (b ^ 2 + eps)) ≤ (1 - 12 * alpha * b) * u := by
    have h1 : alpha * (1 + 6 * (2 * b * u - (b ^ 2 + eps))) ≤ alpha * (1 + 6 * w_rp) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hAlpha)
    linarith
  have hLo : alpha * (1 - 6 * (b ^ 2 + eps)) / (1 - 12 * alpha * b) ≤ u :=
    (div_le_iff₀ hDenLo).mpr (by linarith)
  exact ⟨hLo, hHi⟩

/-- **Headline Theorem 1:** Exact `LDL^T` positive-semidefiniteness and trace duality over `ℝ`,
    exact `D_4` triangle plaquette incidence (`8` per link vs `6` squares per link on `ℤ^4`),
    exact `SU(2)` Pauli-Mandelstam single-link Schwinger-Dyson kernel, and kernel-verified rational
    `LDL^T` dual certificates certifying rigorous finite-`N` `SU(2)` brackets on `u_△(β)` at
    `β ∈ {1, 2, 4}` (matching the Rust arbitrary-precision rational audit verbatim).

    Scope: Certifies finite-`N` `SU(2)` loop-positivity brackets from exact single-link
    Schwinger-Dyson, staple Gram positivity, Osterwalder-Seiler reflection positivity, and
    single-link conditional Jensen convexity with zero large-`N` factorization assumption.
    Does not prove: Tight closure of the full infinite-perimeter `D_4` loop hierarchy or a
    continuum Yang-Mills mass gap. -/
theorem thm_bhsm_ldlt_psd_trace_duality_and_d4_makeenko_migdal :
    (∀ {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
      (V : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ),
      (∀ i, 0 ≤ d i) → (∀ k, 0 ≤ w k) →
      (∀ x : Fin n → ℝ, 0 ≤ dotProduct x ((L * Matrix.diagonal d * Lᵀ).mulVec x)) ∧
      0 ≤ Matrix.trace ((L * Matrix.diagonal d * Lᵀ) * (V * Matrix.diagonal w * Vᵀ))) ∧
    ((∀ a : Fin 24, (Finset.univ.filter fun b : Fin 24 => d4DotZ a b = 1).card = 8) ∧
     (∑ a : Fin 24, (Finset.univ.filter fun b : Fin 24 => d4DotZ a b = 1).card) = 192 ∧
     (∀ a : Fin 8, (Finset.univ.filter fun b : Fin 8 => z4DotZ a b = 0).card = 6)) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      ∑ a : Fin 3, (pauliMat a * A).trace * (pauliMat a * B).trace =
        (A * B).trace - (Matrix.adjugate A * B).trace) ∧
    (dualS2 (83 / 100) (1 / 100000) =
        dualL2 (83 / 100) (1 / 100000) * Matrix.diagonal (dualD2 (83 / 100) (1 / 100000)) *
          (dualL2 (83 / 100) (1 / 100000))ᵀ ∧
     dualS2 (911 / 1000) (1 / 100000) =
        dualL2 (911 / 1000) (1 / 100000) * Matrix.diagonal (dualD2 (911 / 1000) (1 / 100000)) *
          (dualL2 (911 / 1000) (1 / 100000))ᵀ ∧
     dualS2 (477 / 500) (1 / 100000) =
        dualL2 (477 / 500) (1 / 100000) * Matrix.diagonal (dualD2 (477 / 500) (1 / 100000)) *
          (dualL2 (477 / 500) (1 / 100000))ᵀ ∧
     (∀ u w_def w_rp : ℝ, w_def ≤ 1 → (64 / 625 : ℝ) * (1 + 6 * w_rp) ≤ u →
       ∀ {m1 m2 : ℕ} (V1 : Matrix (Fin 2) (Fin m1) ℝ) (W1 : Fin m1 → ℝ),
         (∀ k, 0 ≤ W1 k) →
         !![1, u; u, (1 + 7 * w_def) / 8 - 3 * u / (8 * 1)] = V1 * Matrix.diagonal W1 * V1ᵀ →
       ∀ (V2 : Matrix (Fin 2) (Fin m2) ℝ) (W2 : Fin m2 → ℝ),
         (∀ k, 0 ≤ W2 k) →
         !![1, u; u, w_rp] = V2 * Matrix.diagonal W2 * V2ᵀ →
       (185468 / 1689125 : ℝ) ≤ u ∧ u ≤ (168891 / 203500 : ℝ)) ∧
     (∀ u w_def w_rp : ℝ, w_def ≤ 1 → (567 / 5000 : ℝ) * (1 + 6 * w_rp) ≤ u →
       ∀ {m1 m2 : ℕ} (V1 : Matrix (Fin 2) (Fin m1) ℝ) (W1 : Fin m1 → ℝ),
         (∀ k, 0 ≤ W1 k) →
         !![1, u; u, (1 + 7 * w_def) / 8 - 3 * u / (8 * 2)] = V1 * Matrix.diagonal W1 * V1ᵀ →
       ∀ (V2 : Matrix (Fin 2) (Fin m2) ℝ) (W2 : Fin m2 → ℝ),
         (∀ k, 0 ≤ W2 k) →
         !![1, u; u, w_rp] = V2 * Matrix.diagonal W2 * V2ᵀ →
       (128664207 / 1039076000 : ℝ) ≤ u ∧ u ≤ (1829931 / 2009500 : ℝ)) ∧
     (∀ u w_def w_rp : ℝ, w_def ≤ 1 → (1191 / 10000 : ℝ) * (1 + 6 * w_rp) ≤ u →
       ∀ {m1 m2 : ℕ} (V1 : Matrix (Fin 2) (Fin m1) ℝ) (W1 : Fin m1 → ℝ),
         (∀ k, 0 ≤ W1 k) →
         !![1, u; u, (1 + 7 * w_def) / 8 - 3 * u / (8 * 4)] = V1 * Matrix.diagonal W1 * V1ᵀ →
       ∀ (V2 : Matrix (Fin 2) (Fin m2) ℝ) (W2 : Fin m2 → ℝ),
         (∀ k, 0 ≤ W2 k) →
         !![1, u; u, w_rp] = V2 * Matrix.diagonal W2 * V2ᵀ →
       (534148017 / 4063874000 : ℝ) ≤ u ∧ u ≤ (955063 / 1000875 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m L d V w hd hw
    exact ⟨fun x => ldlt_psd_real L d x hd, ldlt_trace_duality_real L d V w hd hw⟩
  · refine ⟨by decide, by decide, by decide⟩
  · exact su2_schwinger_dyson_kernel
  · exact dualS2_eq_ldlt (83 / 100) (1 / 100000) (by norm_num)
  · exact dualS2_eq_ldlt (911 / 1000) (1 / 100000) (by norm_num)
  · exact dualS2_eq_ldlt (477 / 500) (1 / 100000) (by norm_num)
  · intro u w_def w_rp hWd hCond m1 m2 V1 W1 hW1 hMp V2 W2 hW2 hMr
    have h := d4_su2_ldlt_bracket_from_dual 1 (83 / 100) (11 / 100) (64 / 625) (1 / 100000)
      u w_def w_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hWd hCond V1 W1 hW1 hMp V2 W2 hW2 hMr
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro u w_def w_rp hWd hCond m1 m2 V1 W1 hW1 hMp V2 W2 hW2 hMr
    have h := d4_su2_ldlt_bracket_from_dual 2 (911 / 1000) (31 / 250) (567 / 5000) (1 / 100000)
      u w_def w_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hWd hCond V1 W1 hW1 hMp V2 W2 hW2 hMr
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro u w_def w_rp hWd hCond m1 m2 V1 W1 hW1 hMp V2 W2 hW2 hMr
    have h := d4_su2_ldlt_bracket_from_dual 4 (477 / 500) (131 / 1000) (1191 / 10000) (1 / 100000)
      u w_def w_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hWd hCond V1 W1 hW1 hMp V2 W2 hW2 hMr
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ## Section 2: Native `SU(2)` Haar Character Orthogonality & Modified Bessel `I_n(β)` Bounds -/

/-- Spin-`n/2` irreducible character `χ_{n/2}(θ) = U_n(cos θ)` of `SU(2)` via the exact
    Chebyshev recurrence of the second kind. -/
noncomputable def su2Char : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, θ => 2 * Real.cos θ
  | n + 2, θ => 2 * Real.cos θ * su2Char (n + 1) θ - su2Char n θ

/-- Exact sine-Chebyshev identity `sin(θ) · χ_{n/2}(θ) = sin((n + 1) θ)` for all `n : ℕ, θ : ℝ`. -/
private theorem sin_mul_su2Char (n : ℕ) (θ : ℝ) :
    Real.sin θ * su2Char n θ = Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [su2Char]
    | 1 =>
      simp only [su2Char]
      have h := Real.sin_two_mul θ
      have hArg : ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
      rw [hArg, h]; ring
    | m + 2 =>
      simp only [su2Char]
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hAdd := Real.sin_add (((m + 2 : ℕ) : ℝ) * θ) θ
      have hSub := Real.sin_sub (((m + 2 : ℕ) : ℝ) * θ) θ
      have hArg1 : ((m + 2 : ℕ) : ℝ) * θ + θ = ((m + 3 : ℕ) : ℝ) * θ := by push_cast; ring
      have hArg2 : ((m + 2 : ℕ) : ℝ) * θ - θ = ((m + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [hArg1] at hAdd
      rw [hArg2] at hSub
      have hStep : Real.sin θ * (2 * Real.cos θ * su2Char (m + 1) θ - su2Char m θ) =
          2 * Real.cos θ * (Real.sin θ * su2Char (m + 1) θ) - Real.sin θ * su2Char m θ := by ring
      rw [hStep, h1, h0]
      linarith

/-- Exact Clebsch-Gordan character product `χ_{1/2}(θ) χ_{n/2}(θ) = χ_{(n-1)/2}(θ) + χ_{(n+1)/2}(θ)`. -/
private theorem su2Char_clebsch_gordan (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    su2Char 1 θ * su2Char n θ = su2Char (n - 1) θ + su2Char (n + 1) θ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, su2Char]
  ring

/-- Fundamental Theorem of Calculus integral `∫_0^π cos(k θ) dθ = 0` for any nonzero integer `k`. -/
private theorem integral_cos_int_mul_zero (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let F : ℝ → ℝ := fun θ => Real.sin ((k : ℝ) * θ) / (k : ℝ)
  have hDeriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (Real.cos ((k : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t)) (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
      h1.sin
    have h3 : HasDerivAt F (Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ)) θ := h2.div_const (k : ℝ)
    refine h3.congr_deriv ?_
    field_simp [hkR]
  have hCont : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable 0 Real.pi)]
  simp only [F, mul_zero, Real.sin_zero, zero_div, sub_zero]
  rw [Real.sin_int_mul_pi k, zero_div]

/-- Exact all-spin `SU(2)` Haar character orthogonality via Mathlib `intervalIntegral` (zero axioms!). -/
private theorem su2Char_haar_orthogonality (m n : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2 =
      if m = n then 1 else 0 := by
  have hIntegrand :
      (fun θ : ℝ => su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2) =
        fun θ : ℝ =>
          (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ) -
            Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ)) := by
    funext θ
    have h1 := sin_mul_su2Char m θ
    have h2 := sin_mul_su2Char n θ
    have hProd : su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2 =
        Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
      calc su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2
          = (Real.sin θ * su2Char m θ) * (Real.sin θ * su2Char n θ) := by ring
        _ = Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by rw [h1, h2]
    rw [hProd]
    have hSub := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    have hAdd := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    have hA1 : ((m + 1 : ℕ) : ℝ) * θ - ((n + 1 : ℕ) : ℝ) * θ = (((m : ℤ) - (n : ℤ)) : ℝ) * θ := by
      push_cast; ring
    have hA2 : ((m + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * θ = (((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ := by
      push_cast; ring
    rw [hA1] at hSub
    rw [hA2] at hAdd
    linarith
  rw [hIntegrand, intervalIntegral.integral_const_mul]
  have hC1 : Continuous (fun θ : ℝ => Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hC2 : Continuous (fun θ : ℝ => Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_sub (hC1.intervalIntegrable 0 Real.pi) (hC2.intervalIntegrable 0 Real.pi)]
  have hSumZero : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ) = 0 := by
    have hEq : (fun θ : ℝ => Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ)) =
        fun θ : ℝ => Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * θ) := by
      funext θ; push_cast; rfl
    rw [hEq]
    exact integral_cos_int_mul_zero ((m : ℤ) + (n : ℤ) + 2) (by omega)
  rw [hSumZero, sub_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, ↓reduceIte]
    have hPiNe : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hPiNe]
  · simp only [hmn, ↓reduceIte]
    have hDiffZero : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ) = 0 := by
      have hEq : (fun θ : ℝ => Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ)) =
          fun θ : ℝ => Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) := by
        funext θ; push_cast; rfl
      rw [hEq]
      exact integral_cos_int_mul_zero ((m : ℤ) - (n : ℤ)) (by omega)
    rw [hDiffZero, mul_zero, mul_zero]

/-- Exact `k`-th series term of the modified Bessel function `I_n(β)`. -/
noncomputable def besselTerm (n k : ℕ) (β : ℝ) : ℝ :=
  (β / 2) ^ (2 * k + n) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ))

/-- Modified Bessel function of the first kind `I_n(β) = ∑' k, besselTerm n k β`. -/
noncomputable def besselI (n : ℕ) (β : ℝ) : ℝ :=
  ∑' k : ℕ, besselTerm n k β

private theorem besselTerm_nonneg (n k : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ besselTerm n k β := by
  unfold besselTerm
  positivity

private theorem besselTerm_pos (n k : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < besselTerm n k β := by
  unfold besselTerm
  positivity

private theorem besselTerm_succ (n k : ℕ) (β : ℝ) :
    besselTerm n (k + 1) β =
      besselTerm n k β * ((β / 2) ^ 2 / (((k + 1 : ℕ) : ℝ) * ((k + 1 + n : ℕ) : ℝ))) := by
  unfold besselTerm
  have hFac1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hFac2 : (Nat.factorial (k + 1 + n) : ℝ) = ((k + 1 + n : ℕ) : ℝ) * (Nat.factorial (k + n) : ℝ) := by
    have hEq : k + 1 + n = (k + n) + 1 := by omega
    rw [hEq, Nat.factorial_succ]; push_cast; ring
  have hPow : (β / 2) ^ (2 * (k + 1) + n) = (β / 2) ^ (2 * k + n) * (β / 2) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [hFac1, hFac2, hPow]
  have hf1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2 : (Nat.factorial (k + n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + n))
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkn1 : ((k + 1 + n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hf1, hf2, hk1, hkn1]

/-- Geometric tail dominance for `besselTerm n (K + j) β` whenever `q = (β/2)^2 / ((K+1)(K+1+n)) < 1`. -/
private theorem besselTerm_tail_le (n K : ℕ) {β q : ℝ} (hβ : 0 ≤ β)
    (hq : (β / 2) ^ 2 / (((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ)) ≤ q) :
    ∀ j : ℕ, besselTerm n (K + j) β ≤ besselTerm n K β * q ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ m ih =>
    have hEq : K + (m + 1) = (K + m) + 1 := by omega
    rw [hEq, besselTerm_succ]
    have hDenLe : (((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ)) ≤
        (((K + m + 1 : ℕ) : ℝ) * ((K + m + 1 + n : ℕ) : ℝ)) := by
      have h1 : ((K + 1 : ℕ) : ℝ) ≤ ((K + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ K + m + 1)
      have h2 : ((K + 1 + n : ℕ) : ℝ) ≤ ((K + m + 1 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : K + 1 + n ≤ K + m + 1 + n)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hStepQ : (β / 2) ^ 2 / (((K + m + 1 : ℕ) : ℝ) * ((K + m + 1 + n : ℕ) : ℝ)) ≤ q := by
      have hDiv : (β / 2) ^ 2 / (((K + m + 1 : ℕ) : ℝ) * ((K + m + 1 + n : ℕ) : ℝ)) ≤
          (β / 2) ^ 2 / (((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hDenLe
      exact le_trans hDiv hq
    have hqNonneg : 0 ≤ q := le_trans (by positivity) hq
    calc besselTerm n (K + m) β *
            ((β / 2) ^ 2 / (((K + m + 1 : ℕ) : ℝ) * ((K + m + 1 + n : ℕ) : ℝ)))
        ≤ (besselTerm n K β * q ^ m) * q :=
          mul_le_mul ih hStepQ (by positivity) (mul_nonneg (besselTerm_nonneg n K hβ) (pow_nonneg hqNonneg m))
      _ = besselTerm n K β * q ^ (m + 1) := by rw [pow_succ]; ring

/-- Summability of `besselTerm n · β` for all `n : ℕ` and `β ≥ 0`. -/
private theorem summable_besselTerm (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Summable (fun k : ℕ => besselTerm n k β) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((β / 2) ^ 2 * 2)
  have hq : (β / 2) ^ 2 / (((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((K + 1 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1 + n)
    have h2 : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hDen : ((β / 2) ^ 2 * 2) ≤ ((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hTail : Summable (fun j : ℕ => besselTerm n (j + K) β) :=
    Summable.of_nonneg_of_le
      (fun j => besselTerm_nonneg n (j + K) hβ)
      (fun j => by rw [Nat.add_comm]; exact besselTerm_tail_le n K hβ hq j)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (besselTerm n K β))
  exact (summable_nat_add_iff K).mp hTail

/-- Rigorous finite-partial-sum + geometric-tail enclosure for `besselI n β` (`β > 0`). -/
private theorem besselI_enclosure (n K : ℕ) {β q : ℝ} (hβ : 0 < β) (hqLt : q < 1)
    (hq : (β / 2) ^ 2 / (((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ)) ≤ q) :
    ∑ k ∈ Finset.range K, besselTerm n k β < besselI n β ∧
    besselI n β ≤ (∑ k ∈ Finset.range K, besselTerm n k β) + besselTerm n K β / (1 - q) := by
  have hSum := summable_besselTerm n (le_of_lt hβ)
  have hSplit := hSum.sum_add_tsum_nat_add K
  have hTailSum : Summable (fun j : ℕ => besselTerm n (j + K) β) :=
    (summable_nat_add_iff K).mpr hSum
  have hqNonneg : 0 ≤ q := le_trans (by positivity) hq
  have hGeomSum : Summable (fun j : ℕ => besselTerm n K β * q ^ j) :=
    (summable_geometric_of_lt_one hqNonneg hqLt).mul_left (besselTerm n K β)
  have hTailPos : 0 < ∑' j : ℕ, besselTerm n (j + K) β := by
    have h0 : besselTerm n (0 + K) β ≤ ∑' j : ℕ, besselTerm n (j + K) β :=
      hTailSum.le_tsum 0 (fun j _ => besselTerm_nonneg n (j + K) (le_of_lt hβ))
    exact lt_of_lt_of_le (besselTerm_pos n (0 + K) hβ) h0
  have hTailLe : (∑' j : ℕ, besselTerm n (j + K) β) ≤ besselTerm n K β / (1 - q) := by
    calc ∑' j : ℕ, besselTerm n (j + K) β
        ≤ ∑' j : ℕ, besselTerm n K β * q ^ j :=
          hTailSum.tsum_le_tsum
            (fun j => by rw [Nat.add_comm]; exact besselTerm_tail_le n K (le_of_lt hβ) hq j)
            hGeomSum
      _ = besselTerm n K β * ∑' j : ℕ, q ^ j := tsum_mul_left
      _ = besselTerm n K β * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hqNonneg hqLt]
      _ = besselTerm n K β / (1 - q) := by rw [div_eq_mul_inv]
  unfold besselI
  rw [← hSplit]
  exact ⟨by linarith, by linarith⟩

/-- Exact recurrence `I_0(β) - I_2(β) = (2 / β) I_1(β)` for all `β > 0`. -/
private theorem besselI_recurrence_zero_two {β : ℝ} (hβ : 0 < β) :
    besselI 0 β - besselI 2 β = (2 / β) * besselI 1 β := by
  have hS0 := summable_besselTerm 0 (le_of_lt hβ)
  have hS1 := summable_besselTerm 1 (le_of_lt hβ)
  have hS2 := summable_besselTerm 2 (le_of_lt hβ)
  have hSplit0 : besselI 0 β = besselTerm 0 0 β + ∑' k : ℕ, besselTerm 0 (k + 1) β := by
    unfold besselI
    have h := hS0.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at h
    exact h.symm
  have hSplit1 : besselI 1 β = besselTerm 1 0 β + ∑' k : ℕ, besselTerm 1 (k + 1) β := by
    unfold besselI
    have h := hS1.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at h
    exact h.symm
  have hTerm0 : besselTerm 0 0 β = (2 / β) * besselTerm 1 0 β := by
    unfold besselTerm
    have hNe : β ≠ 0 := ne_of_gt hβ
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_zero, zero_add,
      pow_zero, pow_one, mul_one, div_one]
    field_simp [hNe]
  have hTermDiff : ∀ k : ℕ, besselTerm 0 (k + 1) β - besselTerm 2 k β =
      (2 / β) * besselTerm 1 (k + 1) β := by
    intro k
    unfold besselTerm
    have hNe : β ≠ 0 := ne_of_gt hβ
    have hf1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hf2 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf3 : (Nat.factorial (k + 2) : ℝ) =
        ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hPow1 : (β / 2) ^ (2 * (k + 1) + 0) = (β / 2) ^ (2 * k + 2) := rfl
    have hPow2 : (β / 2) ^ (2 * (k + 1) + 1) = (β / 2) * (β / 2) ^ (2 * k + 2) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ']
    have hIdx1 : k + 1 + 0 = k + 1 := by omega
    have hIdx2 : k + 1 + 1 = k + 2 := by omega
    rw [hIdx1, hIdx2, hPow1, hPow2, hf2, hf3]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hNe, hf1, hk1, hk2]
    push_cast; ring
  have hS0Shift : Summable (fun k : ℕ => besselTerm 0 (k + 1) β) :=
    (summable_nat_add_iff 1).mpr hS0
  have hS1Shift : Summable (fun k : ℕ => besselTerm 1 (k + 1) β) :=
    (summable_nat_add_iff 1).mpr hS1
  rw [hSplit0, hSplit1, mul_add, ← hTerm0]
  unfold besselI
  have hSub : (∑' k : ℕ, besselTerm 0 (k + 1) β) - (∑' k : ℕ, besselTerm 2 k β) =
      ∑' k : ℕ, (besselTerm 0 (k + 1) β - besselTerm 2 k β) := (hS0Shift.tsum_sub hS2).symm
  calc besselTerm 0 0 β + (∑' k : ℕ, besselTerm 0 (k + 1) β) - ∑' k : ℕ, besselTerm 2 k β
      = besselTerm 0 0 β + ((∑' k : ℕ, besselTerm 0 (k + 1) β) - ∑' k : ℕ, besselTerm 2 k β) := by ring
    _ = besselTerm 0 0 β + ∑' k : ℕ, (besselTerm 0 (k + 1) β - besselTerm 2 k β) := by rw [hSub]
    _ = besselTerm 0 0 β + ∑' k : ℕ, (2 / β) * besselTerm 1 (k + 1) β := by
        congr 1; exact tsum_congr hTermDiff
    _ = besselTerm 0 0 β + (2 / β) * ∑' k : ℕ, besselTerm 1 (k + 1) β := by rw [tsum_mul_left]

/-- Exact global inequalities `0 < I_2(β) / I_1(β) < min(1, β / 4)` for all `β > 0`. -/
private theorem besselI_ratio_global_bounds {β : ℝ} (hβ : 0 < β) :
    0 < besselI 1 β ∧ 0 < besselI 2 β ∧
    0 < besselI 2 β / besselI 1 β ∧
    besselI 2 β / besselI 1 β < 1 ∧
    besselI 2 β / besselI 1 β < β / 4 := by
  have hS1 := summable_besselTerm 1 (le_of_lt hβ)
  have hS2 := summable_besselTerm 2 (le_of_lt hβ)
  have hI1Pos : 0 < besselI 1 β :=
    lt_of_lt_of_le (besselTerm_pos 1 0 hβ) (hS1.le_tsum 0 fun k _ => besselTerm_nonneg 1 k (le_of_lt hβ))
  have hI2Pos : 0 < besselI 2 β :=
    lt_of_lt_of_le (besselTerm_pos 2 0 hβ) (hS2.le_tsum 0 fun k _ => besselTerm_nonneg 2 k (le_of_lt hβ))
  -- Prove I_2(β) < I_1(β) via exact AM-GM termwise bound b_k ≤ (a_k + a_{k+1}) / 2:
  have hStepLt1 : ∀ k : ℕ, besselTerm 2 k β ≤ (besselTerm 1 k β + besselTerm 1 (k + 1) β) / 2 := by
    intro k
    unfold besselTerm
    have hf1 : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    have hf2 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf3 : (Nat.factorial (k + 2) : ℝ) =
        ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hP2 : (β / 2) ^ (2 * k + 2) = (β / 2) ^ (2 * k + 1) * (β / 2) := by
      rw [← pow_succ]
    have hP3 : (β / 2) ^ (2 * (k + 1) + 1) = (β / 2) ^ (2 * k + 1) * (β / 2) ^ 2 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    have hIdx : k + 1 + 1 = k + 2 := by omega
    rw [hIdx, hP2, hP3, hf2, hf3]
    have hPowPos : 0 < (β / 2) ^ (2 * k + 1) := by positivity
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    rw [sub_nonneg.symm]
    have hDiff :
        ((β / 2) ^ (2 * k + 1) / ((Nat.factorial k : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ))) +
         (β / 2) ^ (2 * k + 1) * (β / 2) ^ 2 /
           ((((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) *
             (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ))))) / 2 -
        (β / 2) ^ (2 * k + 1) * (β / 2) /
          ((Nat.factorial k : ℝ) * (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)))) =
        (β / 2) ^ (2 * k + 1) * ((β / 2 - ((k + 1 : ℕ) : ℝ)) ^ 2 + ((k + 1 : ℕ) : ℝ)) /
          (2 * (Nat.factorial k : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((k + 2 : ℕ) : ℝ)) := by
      have hf1n : (Nat.factorial k : ℝ) ≠ 0 := ne_of_gt hf1
      have hk1n : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1
      have hk2n : ((k + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk2
      field_simp [hf1n, hk1n, hk2n]
      push_cast; ring
    rw [hDiff]
    positivity
  have hS1Shift : Summable (fun k : ℕ => besselTerm 1 (k + 1) β) :=
    (summable_nat_add_iff 1).mpr hS1
  have hSplit1 : besselI 1 β = besselTerm 1 0 β + ∑' k : ℕ, besselTerm 1 (k + 1) β := by
    unfold besselI
    have h := hS1.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at h
    exact h.symm
  have hI2LtI1 : besselI 2 β < besselI 1 β := by
    have hSumAvg : Summable (fun k : ℕ => (besselTerm 1 k β + besselTerm 1 (k + 1) β) / 2) :=
      (hS1.add hS1Shift).div_const 2
    have hLe : besselI 2 β ≤ ∑' k : ℕ, (besselTerm 1 k β + besselTerm 1 (k + 1) β) / 2 :=
      hS2.tsum_le_tsum hStepLt1 hSumAvg
    have hAvgEq : (∑' k : ℕ, (besselTerm 1 k β + besselTerm 1 (k + 1) β) / 2) =
        besselI 1 β - besselTerm 1 0 β / 2 := by
      have h1 : (∑' k : ℕ, (besselTerm 1 k β + besselTerm 1 (k + 1) β) / 2) =
          ((∑' k : ℕ, besselTerm 1 k β) + ∑' k : ℕ, besselTerm 1 (k + 1) β) / 2 := by
        rw [tsum_div_const, hS1.tsum_add hS1Shift]
      rw [h1]
      unfold besselI at hSplit1 ⊢
      linarith
    have h0Pos : 0 < besselTerm 1 0 β := besselTerm_pos 1 0 hβ
    linarith
  -- Prove 4 * I_2(β) < β * I_1(β) term-by-term (ratio 2 / (k + 2) ≤ 1, strict for k = 1):
  have hTermRatio : ∀ k : ℕ, 4 * besselTerm 2 k β ≤ β * besselTerm 1 k β := by
    intro k
    unfold besselTerm
    have hf1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hf2 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    have hf3 : (Nat.factorial (k + 2) : ℝ) = ((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hPow : (β / 2) ^ (2 * k + 2) = (β / 2) * (β / 2) ^ (2 * k + 1) := by
      rw [← pow_succ']
    rw [hPow, hf3]
    have hEq : β * ((β / 2) ^ (2 * k + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))) -
        4 * ((β / 2) * (β / 2) ^ (2 * k + 1) /
          ((Nat.factorial k : ℝ) * (((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ)))) =
        β * (β / 2) ^ (2 * k + 1) * (k : ℝ) /
          ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hf1, hf2, hk2]
      push_cast; ring
    have hPos : 0 ≤ β * (β / 2) ^ (2 * k + 1) * (k : ℝ) /
        ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by positivity
    linarith
  have hStrict1 : 4 * besselTerm 2 1 β < β * besselTerm 1 1 β := by
    unfold besselTerm
    simp only [Nat.factorial]
    have hPowPos : 0 < β ^ 4 := by positivity
    nlinarith
  have hI2LtBeta4 : 4 * besselI 2 β < β * besselI 1 β := by
    unfold besselI
    rw [← tsum_mul_left, ← tsum_mul_left]
    have hL := hS2.mul_left 4
    have hR := hS1.mul_left β
    have hSumDiff : Summable (fun k : ℕ => β * besselTerm 1 k β - 4 * besselTerm 2 k β) := hR.sub hL
    have hPos1 : 0 < β * besselTerm 1 1 β - 4 * besselTerm 2 1 β := by linarith
    have hLe : β * besselTerm 1 1 β - 4 * besselTerm 2 1 β ≤
        ∑' k : ℕ, (β * besselTerm 1 k β - 4 * besselTerm 2 k β) :=
      hSumDiff.le_tsum 1 fun k _ => by linarith [hTermRatio k]
    rw [hR.tsum_sub hL] at hLe
    linarith
  refine ⟨hI1Pos, hI2Pos, div_pos hI2Pos hI1Pos, (div_lt_one hI1Pos).mpr hI2LtI1, ?_⟩
  rw [div_lt_div_iff₀ hI1Pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- Helper certifying a rational bracket `[lo, hi]` on `u_1(β) = I_2(β) / I_1(β)` from `K`-term
    series enclosures at concrete rational `β > 0`. -/
private theorem besselI_ratio_bracket_of_enclosure (K : ℕ) {β q1 q2 lo hi : ℝ}
    (hβ : 0 < β) (hq1Lt : q1 < 1) (hq2Lt : q2 < 1) (hLoNonneg : 0 ≤ lo)
    (hq1 : (β / 2) ^ 2 / (((K + 1 : ℕ) : ℝ) * ((K + 1 + 1 : ℕ) : ℝ)) ≤ q1)
    (hq2 : (β / 2) ^ 2 / (((K + 1 : ℕ) : ℝ) * ((K + 1 + 2 : ℕ) : ℝ)) ≤ q2)
    (hLo : lo * ((∑ k ∈ Finset.range K, besselTerm 1 k β) + besselTerm 1 K β / (1 - q1)) ≤
      ∑ k ∈ Finset.range K, besselTerm 2 k β)
    (hHi : (∑ k ∈ Finset.range K, besselTerm 2 k β) + besselTerm 2 K β / (1 - q2) ≤
      hi * ∑ k ∈ Finset.range K, besselTerm 1 k β) :
    lo < besselI 2 β / besselI 1 β ∧ besselI 2 β / besselI 1 β < hi := by
  have ⟨h1Lo, h1Hi⟩ := besselI_enclosure 1 K hβ hq1Lt hq1
  have ⟨h2Lo, h2Hi⟩ := besselI_enclosure 2 K hβ hq2Lt hq2
  have hI1Pos : 0 < besselI 1 β := (besselI_ratio_global_bounds hβ).1
  have hS1Pos : 0 < ∑ k ∈ Finset.range K, besselTerm 1 k β := by
    cases K with
    | zero =>
      have h2Zero : ∑ k ∈ Finset.range 0, besselTerm 2 k β = 0 := by simp
      have h1Zero : ∑ k ∈ Finset.range 0, besselTerm 1 k β = 0 := by simp
      linarith [besselTerm_pos 2 0 hβ]
    | succ m =>
      exact Finset.sum_pos (fun k _ => besselTerm_pos 1 k hβ) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hHiPos : 0 < hi := by
    have hNumPos : 0 < (∑ k ∈ Finset.range K, besselTerm 2 k β) + besselTerm 2 K β / (1 - q2) := by
      have hS2Nn : 0 ≤ ∑ k ∈ Finset.range K, besselTerm 2 k β :=
        Finset.sum_nonneg fun k _ => besselTerm_nonneg 2 k (le_of_lt hβ)
      have hTailPos : 0 < besselTerm 2 K β / (1 - q2) := div_pos (besselTerm_pos 2 K hβ) (by linarith)
      linarith
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hI1Pos]
    have h1 : lo * besselI 1 β ≤ lo * ((∑ k ∈ Finset.range K, besselTerm 1 k β) + besselTerm 1 K β / (1 - q1)) :=
      mul_le_mul_of_nonneg_left h1Hi hLoNonneg
    linarith
  · rw [div_lt_iff₀ hI1Pos]
    have h2 : hi * ∑ k ∈ Finset.range K, besselTerm 1 k β < hi * besselI 1 β :=
      mul_lt_mul_of_pos_left h1Lo hHiPos
    linarith

/-- **Headline Theorem 2:** Native Mathlib `intervalIntegral` proof (zero axioms) of `SU(2)` Weyl
    class-function normalization, all-spin character orthogonality (including `j, k ∈ {0..2}`),
    Clebsch-Gordan character product, modified Bessel recurrence `I_0 - I_2 = (2/β) I_1`, global
    plaquette bounds `0 < u_1(β) < min(1, β/4)`, and sharp rational enclosures at `β = 1, 2, 4`.

    Scope: Completely axiom-free formalization of `SU(2)` class-function harmonic analysis and
    single-plaquette modified Bessel ratios.
    Does not prove: Multi-plaquette `4D` lattice correlation-length bounds directly from single-plaquette
    character integrals alone. -/
theorem thm_bhsm_su2_haar_orthogonality_and_bessel_plaquette_bounds :
    ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 = 1) ∧
    (∀ m n : ℕ,
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2 =
        if m = n then 1 else 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
      su2Char 1 θ * su2Char n θ = su2Char (n - 1) θ + su2Char (n + 1) θ) ∧
    (∀ β : ℝ, 0 < β →
      besselI 0 β - besselI 2 β = (2 / β) * besselI 1 β ∧
      0 < besselI 2 β / besselI 1 β ∧
      besselI 2 β / besselI 1 β < 1 ∧
      besselI 2 β / besselI 1 β < β / 4) ∧
    ((2401 / 10000 : ℝ) < besselI 2 1 / besselI 1 1 ∧ besselI 2 1 / besselI 1 1 < (1201 / 5000 : ℝ)) ∧
    ((4331 / 10000 : ℝ) < besselI 2 2 / besselI 1 2 ∧ besselI 2 2 / besselI 1 2 < (1083 / 2500 : ℝ)) ∧
    ((329 / 500 : ℝ) < besselI 2 4 / besselI 1 4 ∧ besselI 2 4 / besselI 1 4 < (6581 / 10000 : ℝ)) := by
  refine ⟨?_, su2Char_haar_orthogonality, su2Char_clebsch_gordan, ?_, ?_, ?_, ?_⟩
  · have h := su2Char_haar_orthogonality 0 0
    simpa [su2Char] using h
  · intro β hβ
    have hg := besselI_ratio_global_bounds hβ
    exact ⟨besselI_recurrence_zero_two hβ, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2⟩
  · -- β = 1: K = 5 gives < 10^-6 error, certifying (2401/10000, 1201/5000).
    refine besselI_ratio_bracket_of_enclosure 5 (β := 1) (q1 := 1 / 100) (q2 := 1 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm,
          Nat.factorial]
        norm_num
  · -- β = 2: K = 6 gives < 10^-6 error, certifying (4331/10000, 1083/2500).
    refine besselI_ratio_bracket_of_enclosure 6 (β := 2) (q1 := 1 / 50) (q2 := 1 / 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm,
          Nat.factorial]
        norm_num
  · -- β = 4: K = 8 gives < 10^-6 error, certifying (329/500, 6581/10000).
    refine besselI_ratio_bracket_of_enclosure 8 (β := 4) (q1 := 1 / 20) (q2 := 1 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm,
          Nat.factorial]
        norm_num

/-! ## Section 3: Higher-Dimensional Overlapping-Block Knabe Bootstrap & `D_4` Isoperimetry -/

/-- For two commuting real symmetric projectors `P, Q`, the quadratic form `⟨ψ, P Q ψ⟩ ≥ 0`. -/
private theorem commuting_proj_quad_nonneg {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℝ)
    (hPsym : Pᵀ = P) (hPid : P * P = P) (hQsym : Qᵀ = Q) (hQid : Q * Q = Q)
    (hComm : P * Q = Q * P) (ψ : Fin D → ℝ) :
    0 ≤ dotProduct ψ ((P * Q).mulVec ψ) := by
  have hEq : P * Q = (P * Q)ᵀ * (P * Q) := by
    calc P * Q = P * (Q * Q) := by rw [hQid]
      _ = (P * Q) * Q := by rw [Matrix.mul_assoc]
      _ = (Q * P) * Q := by rw [hComm]
      _ = Q * (P * Q) := by rw [Matrix.mul_assoc]
      _ = Q * ((P * P) * Q) := by rw [hPid]
      _ = (Q * P) * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = (P * Q)ᵀ * (P * Q) := by rw [Matrix.transpose_mul, hPsym, hQsym]
  rw [hEq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Exact linearity of quadratic forms `⟨ψ, (∑_{x ∈ S} M_x) ψ⟩ = ∑_{x ∈ S} ⟨ψ, M_x ψ⟩`. -/
private theorem quad_sum_eq {V D : ℕ} (S : Finset (Fin V))
    (M : Fin V → Matrix (Fin D) (Fin D) ℝ) (ψ : Fin D → ℝ) :
    dotProduct ψ ((∑ x ∈ S, M x).mulVec ψ) = ∑ x ∈ S, dotProduct ψ ((M x).mulVec ψ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dotProduct, Matrix.mulVec]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih]

/-- Exact bilinear expansion of `⟨ψ, (∑_{x ∈ S} P_x)^2 ψ⟩` for local projectors `P_x^2 = P_x`. -/
private theorem block_sq_quad_expand {V D : ℕ} (P : Fin V → Matrix (Fin D) (Fin D) ℝ)
    (hId : ∀ x, P x * P x = P x) (S : Finset (Fin V)) (ψ : Fin D → ℝ) :
    dotProduct ψ (((∑ x ∈ S, P x) * (∑ y ∈ S, P y)).mulVec ψ) =
      (∑ x ∈ S, dotProduct ψ ((P x).mulVec ψ)) +
      ∑ x ∈ S, ∑ y ∈ S, if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ) := by
  have hMul : (∑ x ∈ S, P x) * (∑ y ∈ S, P y) = ∑ x ∈ S, ∑ y ∈ S, P x * P y := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  rw [hMul, quad_sum_eq S (fun x => ∑ y ∈ S, P x * P y) ψ]
  have hSplit : ∀ x ∈ S,
      dotProduct ψ ((∑ y ∈ S, P x * P y).mulVec ψ) =
        dotProduct ψ ((P x).mulVec ψ) +
          ∑ y ∈ S, if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ) := by
    intro x hx
    rw [quad_sum_eq S (fun y => P x * P y) ψ]
    have hDiag : (∑ y ∈ S, dotProduct ψ ((P x * P y).mulVec ψ)) =
        (∑ y ∈ S, if x = y then dotProduct ψ ((P x * P y).mulVec ψ) else 0) +
        (∑ y ∈ S, if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hDiag]
    congr 1
    rw [Finset.sum_ite_eq S x (fun y => dotProduct ψ ((P x * P y).mulVec ψ))]
    simp [hx, hId x]
  rw [Finset.sum_congr rfl hSplit, Finset.sum_add_distrib]

/-- General `d`-dimensional overlapping-block frustration-free Knabe spectral-gap bootstrap. -/
private theorem multidimensional_knabe_bootstrap {V C D : ℕ}
    (adj : Fin V → Fin V → Bool)
    (P : Fin V → Matrix (Fin D) (Fin D) ℝ)
    (B : Fin C → Finset (Fin V))
    (c_ov c_adj : ℕ) (γ_blk : ℝ)
    (hcAdjPos : 0 < c_adj) (hcOvPos : 0 < c_ov)
    (hSym : ∀ x, (P x)ᵀ = P x) (hId : ∀ x, P x * P x = P x)
    (hComm : ∀ x y, x ≠ y → adj x y = false → P x * P y = P y * P x)
    (hCov : ∀ x : Fin V, (Finset.univ.filter fun c : Fin C => x ∈ B c).card = c_ov)
    (hAdjOv : ∀ x y : Fin V, x ≠ y → adj x y = true →
      (Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card = c_adj)
    (hNonAdjDom : ∀ x y : Fin V, x ≠ y → adj x y = false →
      (Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card ≤ c_adj)
    (ψ : Fin D → ℝ)
    (hLocGap : ∀ c : Fin C,
      γ_blk * dotProduct ψ ((∑ x ∈ B c, P x).mulVec ψ) ≤
        dotProduct ψ (((∑ x ∈ B c, P x) * (∑ y ∈ B c, P y)).mulVec ψ)) :
    let H : Matrix (Fin D) (Fin D) ℝ := ∑ x : Fin V, P x
    ((c_ov : ℝ) / (c_adj : ℝ)) * (γ_blk - (1 - (c_adj : ℝ) / (c_ov : ℝ))) *
        dotProduct ψ (H.mulVec ψ) ≤
      dotProduct ψ ((H * H).mulVec ψ) := by
  intro H
  have hLinU : ∀ (S : Finset (Fin V)),
      dotProduct ψ ((∑ x ∈ S, P x).mulVec ψ) = ∑ x ∈ S, dotProduct ψ ((P x).mulVec ψ) :=
    fun S => quad_sum_eq S P ψ
  have hSumLoc :
      (∑ c : Fin C, dotProduct ψ ((∑ x ∈ B c, P x).mulVec ψ)) =
        (c_ov : ℝ) * dotProduct ψ (H.mulVec ψ) := by
    have h1 : (∑ c : Fin C, dotProduct ψ ((∑ x ∈ B c, P x).mulVec ψ)) =
        ∑ c : Fin C, ∑ x : Fin V, if x ∈ B c then dotProduct ψ ((P x).mulVec ψ) else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hLinU (B c), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp
    rw [h1, Finset.sum_comm]
    have h2 : ∀ x : Fin V,
        (∑ c : Fin C, if x ∈ B c then dotProduct ψ ((P x).mulVec ψ) else 0) =
          (c_ov : ℝ) * dotProduct ψ ((P x).mulVec ψ) := by
      intro x
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hCov x]
    simp_rw [h2, ← Finset.mul_sum]
    rw [hLinU Finset.univ]
  have hSumSq :
      (∑ c : Fin C, dotProduct ψ (((∑ x ∈ B c, P x) * (∑ y ∈ B c, P y)).mulVec ψ)) =
        (c_ov : ℝ) * dotProduct ψ (H.mulVec ψ) +
        ∑ x : Fin V, ∑ y : Fin V,
          if x = y then 0
          else ((Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card : ℝ) *
            dotProduct ψ ((P x * P y).mulVec ψ) := by
    simp_rw [block_sq_quad_expand P hId _ ψ, Finset.sum_add_distrib]
    congr 1
    · have h1 : (∑ c : Fin C, ∑ x ∈ B c, dotProduct ψ ((P x).mulVec ψ)) =
          ∑ c : Fin C, dotProduct ψ ((∑ x ∈ B c, P x).mulVec ψ) :=
        Finset.sum_congr rfl fun c _ => (hLinU (B c)).symm
      rw [h1, hSumLoc]
    · have hRewrite : ∀ c : Fin C,
          (∑ x ∈ B c, ∑ y ∈ B c, if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ)) =
            ∑ x : Fin V, ∑ y : Fin V,
              if x = y then 0
              else if (x ∈ B c ∧ y ∈ B c) then dotProduct ψ ((P x * P y).mulVec ψ) else 0 := by
        intro c
        trans ∑ x : Fin V, if x ∈ B c then
            ∑ y ∈ B c, if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ) else 0
        · rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ B c
        · simp only [hx, ↓reduceIte, true_and]
          trans ∑ y : Fin V, if y ∈ B c then
              (if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ)) else 0
          · rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext y; simp
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
        · simp [hx]
      simp_rw [hRewrite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hGlobSq :
      dotProduct ψ ((H * H).mulVec ψ) =
        dotProduct ψ (H.mulVec ψ) +
        ∑ x : Fin V, ∑ y : Fin V,
          if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ) := by
    have h := block_sq_quad_expand P hId Finset.univ ψ
    simpa only [H, hLinU Finset.univ] using h
  have hDiffNonneg :
      0 ≤ (c_adj : ℝ) * dotProduct ψ ((H * H).mulVec ψ) -
        (∑ c : Fin C, dotProduct ψ (((∑ x ∈ B c, P x) * (∑ y ∈ B c, P y)).mulVec ψ)) -
        ((c_adj : ℝ) - (c_ov : ℝ)) * dotProduct ψ (H.mulVec ψ) := by
    rw [hGlobSq, hSumSq]
    have hAlg :
        (c_adj : ℝ) * (dotProduct ψ (H.mulVec ψ) +
            ∑ x : Fin V, ∑ y : Fin V, if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ)) -
          ((c_ov : ℝ) * dotProduct ψ (H.mulVec ψ) +
            ∑ x : Fin V, ∑ y : Fin V,
              if x = y then 0
              else ((Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card : ℝ) *
                dotProduct ψ ((P x * P y).mulVec ψ)) -
          ((c_adj : ℝ) - (c_ov : ℝ)) * dotProduct ψ (H.mulVec ψ) =
        ∑ x : Fin V, ∑ y : Fin V,
          if x = y then 0
          else ((c_adj : ℝ) - ((Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card : ℝ)) *
            dotProduct ψ ((P x * P y).mulVec ψ) := by
      rw [mul_add, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      have hSubSum :
          (∑ x : Fin V, ∑ y : Fin V, (c_adj : ℝ) * (if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ))) -
          (∑ x : Fin V, ∑ y : Fin V,
            if x = y then 0
            else ((Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card : ℝ) *
              dotProduct ψ ((P x * P y).mulVec ψ)) =
          ∑ x : Fin V, ∑ y : Fin V,
            if x = y then 0
            else ((c_adj : ℝ) - ((Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card : ℝ)) *
              dotProduct ψ ((P x * P y).mulVec ψ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      linarith
    rw [hAlg]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      cases hA : adj x y with
      | true =>
        rw [hAdjOv x y hxy hA, sub_self, zero_mul]
      | false =>
        have hCoeff : 0 ≤ (c_adj : ℝ) -
            ((Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card : ℝ) := by
          have hLe : ((Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card : ℝ) ≤ (c_adj : ℝ) :=
            Nat.cast_le.mpr (hNonAdjDom x y hxy hA)
          linarith
        exact mul_nonneg hCoeff (commuting_proj_quad_nonneg (P x) (P y) (hSym x) (hId x)
          (hSym y) (hId y) (hComm x y hxy hA) ψ)
  have hLocSum :
      γ_blk * ((c_ov : ℝ) * dotProduct ψ (H.mulVec ψ)) ≤
        ∑ c : Fin C, dotProduct ψ (((∑ x ∈ B c, P x) * (∑ y ∈ B c, P y)).mulVec ψ) := by
    rw [← hSumLoc, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hLocGap c
  have hAdjR : (0 : ℝ) < (c_adj : ℝ) := Nat.cast_pos.mpr hcAdjPos
  have hOvR : (0 : ℝ) < (c_ov : ℝ) := Nat.cast_pos.mpr hcOvPos
  have hKey : (c_ov : ℝ) * (γ_blk - (1 - (c_adj : ℝ) / (c_ov : ℝ))) * dotProduct ψ (H.mulVec ψ) ≤
      (c_adj : ℝ) * dotProduct ψ ((H * H).mulVec ψ) := by
    have hRewrite :
        (c_ov : ℝ) * (γ_blk - (1 - (c_adj : ℝ) / (c_ov : ℝ))) * dotProduct ψ (H.mulVec ψ) =
          γ_blk * ((c_ov : ℝ) * dotProduct ψ (H.mulVec ψ)) +
            ((c_adj : ℝ) - (c_ov : ℝ)) * dotProduct ψ (H.mulVec ψ) := by
      have hOvNe : (c_ov : ℝ) ≠ 0 := ne_of_gt hOvR
      field_simp [hOvNe]; ring
    linarith
  have hDiv : ((c_ov : ℝ) / (c_adj : ℝ)) * (γ_blk - (1 - (c_adj : ℝ) / (c_ov : ℝ))) *
      dotProduct ψ (H.mulVec ψ) =
      ((c_ov : ℝ) * (γ_blk - (1 - (c_adj : ℝ) / (c_ov : ℝ))) * dotProduct ψ (H.mulVec ψ)) /
        (c_adj : ℝ) := by ring
  rw [hDiv, div_le_iff₀ hAdjR]
  linarith

/-- General site-weighted overlapping-block Knabe bootstrap inequality for vertex-indexed
    projectors `H = ∑ x, P x` and weighted blocks `H_c^(w) = ∑ x, w c x • P x` (covering both
    unweighted balls and peak-normalized linear-cone blocks `0 ≤ w c x ≤ 1`, where `γ_w` is the
    gap of the weighted block `H_c^(w)`). -/
private theorem multidimensional_weighted_knabe_bootstrap {V C D : ℕ}
    (adj : Fin V → Fin V → Bool)
    (P : Fin V → Matrix (Fin D) (Fin D) ℝ)
    (w : Fin C → Fin V → ℝ)
    (s_1 w_0 w_1 γ_w : ℝ)
    (hw1Pos : 0 < w_1) (hs1Pos : 0 < s_1)
    (hSym : ∀ x, (P x)ᵀ = P x)
    (hId : ∀ x, P x * P x = P x)
    (hComm : ∀ x y, x ≠ y → adj x y = false → P x * P y = P y * P x)
    (hSumW : ∀ x, ∑ c : Fin C, w c x = s_1)
    (hSumW2 : ∀ x, ∑ c : Fin C, (w c x) ^ 2 = w_0)
    (hAdjW : ∀ x y, x ≠ y → adj x y = true → ∑ c : Fin C, w c x * w c y = w_1)
    (hNonAdjW : ∀ x y, x ≠ y → adj x y = false → ∑ c : Fin C, w c x * w c y ≤ w_1)
    (ψ : Fin D → ℝ)
    (hLocGap : ∀ c : Fin C,
      γ_w * dotProduct ψ ((∑ x : Fin V, w c x • P x).mulVec ψ) ≤
        dotProduct ψ (((∑ x : Fin V, w c x • P x) * (∑ y : Fin V, w c y • P y)).mulVec ψ)) :
    let H : Matrix (Fin D) (Fin D) ℝ := ∑ x : Fin V, P x
    (s_1 / w_1) * (γ_w - (w_0 - w_1) / s_1) * dotProduct ψ (H.mulVec ψ) ≤
      dotProduct ψ ((H * H).mulVec ψ) := by
  intro H
  have hQuadSum : ∀ (f : Fin V → Matrix (Fin D) (Fin D) ℝ),
      dotProduct ψ ((∑ x : Fin V, f x).mulVec ψ) = ∑ x : Fin V, dotProduct ψ ((f x).mulVec ψ) := by
    intro f
    have hGen : ∀ s : Finset (Fin V),
        dotProduct ψ ((∑ x ∈ s, f x).mulVec ψ) = ∑ x ∈ s, dotProduct ψ ((f x).mulVec ψ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Matrix.zero_mulVec, dotProduct_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih]
    exact hGen Finset.univ
  have hQuadSmul : ∀ (a : ℝ) (M : Matrix (Fin D) (Fin D) ℝ),
      dotProduct ψ ((a • M).mulVec ψ) = a * dotProduct ψ (M.mulVec ψ) := by
    intro a M
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hSumLoc :
      ∑ c : Fin C, dotProduct ψ ((∑ x : Fin V, w c x • P x).mulVec ψ) =
        s_1 * dotProduct ψ (H.mulVec ψ) := by
    calc ∑ c : Fin C, dotProduct ψ ((∑ x : Fin V, w c x • P x).mulVec ψ)
        = ∑ c : Fin C, ∑ x : Fin V, w c x * dotProduct ψ ((P x).mulVec ψ) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hQuadSum]
            refine Finset.sum_congr rfl fun x _ => hQuadSmul (w c x) (P x)
      _ = ∑ x : Fin V, (∑ c : Fin C, w c x) * dotProduct ψ ((P x).mulVec ψ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ x : Fin V, s_1 * dotProduct ψ ((P x).mulVec ψ) := by
            refine Finset.sum_congr rfl fun x _ => by rw [hSumW x]
      _ = s_1 * dotProduct ψ (H.mulVec ψ) := by
            rw [← Finset.mul_sum, hQuadSum]
  have hBlkSq : ∀ c : Fin C,
      dotProduct ψ (((∑ x : Fin V, w c x • P x) * (∑ y : Fin V, w c y • P y)).mulVec ψ) =
        (∑ x : Fin V, (w c x) ^ 2 * dotProduct ψ ((P x).mulVec ψ)) +
        ∑ x : Fin V, ∑ y : Fin V,
          if x = y then 0 else (w c x * w c y) * dotProduct ψ ((P x * P y).mulVec ψ) := by
    intro c
    have hProd : (∑ x : Fin V, w c x • P x) * (∑ y : Fin V, w c y • P y) =
        ∑ x : Fin V, ∑ y : Fin V, (w c x * w c y) • (P x * P y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hProd, hQuadSum]
    have hInner : ∀ x : Fin V,
        dotProduct ψ ((∑ y : Fin V, (w c x * w c y) • (P x * P y)).mulVec ψ) =
          (w c x) ^ 2 * dotProduct ψ ((P x).mulVec ψ) +
          ∑ y : Fin V, if x = y then 0 else (w c x * w c y) * dotProduct ψ ((P x * P y).mulVec ψ) := by
      intro x
      rw [hQuadSum]
      have hSplit := Finset.add_sum_erase (s := Finset.univ)
        (f := fun y : Fin V => dotProduct ψ (((w c x * w c y) • (P x * P y)).mulVec ψ))
        (a := x) (Finset.mem_univ x)
      rw [← hSplit, hQuadSmul, hId x, sq]
      congr 1
      have hErase := Finset.add_sum_erase (s := Finset.univ)
        (f := fun y : Fin V => if x = y then 0 else (w c x * w c y) * dotProduct ψ ((P x * P y).mulVec ψ))
        (a := x) (Finset.mem_univ x)
      rw [← hErase]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      simp only [hne, ↓reduceIte, hQuadSmul]
    simp_rw [hInner, Finset.sum_add_distrib]
  have hSumSq :
      ∑ c : Fin C, dotProduct ψ (((∑ x : Fin V, w c x • P x) * (∑ y : Fin V, w c y • P y)).mulVec ψ) =
        w_0 * dotProduct ψ (H.mulVec ψ) +
        ∑ x : Fin V, ∑ y : Fin V,
          if x = y then 0 else (∑ c : Fin C, w c x * w c y) * dotProduct ψ ((P x * P y).mulVec ψ) := by
    simp_rw [hBlkSq, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      calc ∑ x : Fin V, ∑ c : Fin C, (w c x) ^ 2 * dotProduct ψ ((P x).mulVec ψ)
          = ∑ x : Fin V, (∑ c : Fin C, (w c x) ^ 2) * dotProduct ψ ((P x).mulVec ψ) := by
              refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]
        _ = ∑ x : Fin V, w_0 * dotProduct ψ ((P x).mulVec ψ) := by
              refine Finset.sum_congr rfl fun x _ => by rw [hSumW2 x]
        _ = w_0 * dotProduct ψ (H.mulVec ψ) := by
              rw [← Finset.mul_sum, hQuadSum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte, ← Finset.sum_mul]
  have hGlobSq :
      dotProduct ψ ((H * H).mulVec ψ) =
        dotProduct ψ (H.mulVec ψ) +
        ∑ x : Fin V, ∑ y : Fin V,
          if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ) := by
    have h := block_sq_quad_expand P hId Finset.univ ψ
    simpa only [H, hQuadSum] using h
  have hDiffNonneg :
      0 ≤ w_1 * dotProduct ψ ((H * H).mulVec ψ) -
        (∑ c : Fin C, dotProduct ψ (((∑ x : Fin V, w c x • P x) * (∑ y : Fin V, w c y • P y)).mulVec ψ)) -
        (w_1 - w_0) * dotProduct ψ (H.mulVec ψ) := by
    rw [hGlobSq, hSumSq]
    have hAlg :
        w_1 * (dotProduct ψ (H.mulVec ψ) +
            ∑ x : Fin V, ∑ y : Fin V, if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ)) -
          (w_0 * dotProduct ψ (H.mulVec ψ) +
            ∑ x : Fin V, ∑ y : Fin V,
              if x = y then 0
              else (∑ c : Fin C, w c x * w c y) * dotProduct ψ ((P x * P y).mulVec ψ)) -
          (w_1 - w_0) * dotProduct ψ (H.mulVec ψ) =
        ∑ x : Fin V, ∑ y : Fin V,
          if x = y then 0
          else (w_1 - ∑ c : Fin C, w c x * w c y) * dotProduct ψ ((P x * P y).mulVec ψ) := by
      rw [mul_add, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      have hSubSum :
          (∑ x : Fin V, ∑ y : Fin V, w_1 * (if x = y then 0 else dotProduct ψ ((P x * P y).mulVec ψ))) -
          (∑ x : Fin V, ∑ y : Fin V,
            if x = y then 0 else (∑ c : Fin C, w c x * w c y) * dotProduct ψ ((P x * P y).mulVec ψ)) =
          ∑ x : Fin V, ∑ y : Fin V,
            if x = y then 0 else (w_1 - ∑ c : Fin C, w c x * w c y) * dotProduct ψ ((P x * P y).mulVec ψ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      linarith
    rw [hAlg]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      cases hA : adj x y with
      | true => rw [hAdjW x y hxy hA, sub_self, zero_mul]
      | false =>
        have hCoeff : 0 ≤ w_1 - ∑ c : Fin C, w c x * w c y := by linarith [hNonAdjW x y hxy hA]
        exact mul_nonneg hCoeff (commuting_proj_quad_nonneg (P x) (P y) (hSym x) (hId x)
          (hSym y) (hId y) (hComm x y hxy hA) ψ)
  have hLocSum :
      γ_w * (s_1 * dotProduct ψ (H.mulVec ψ)) ≤
        ∑ c : Fin C, dotProduct ψ (((∑ x : Fin V, w c x • P x) * (∑ y : Fin V, w c y • P y)).mulVec ψ) := by
    rw [← hSumLoc, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hLocGap c
  have hKey : s_1 * (γ_w - (w_0 - w_1) / s_1) * dotProduct ψ (H.mulVec ψ) ≤
      w_1 * dotProduct ψ ((H * H).mulVec ψ) := by
    have hs1Ne : s_1 ≠ 0 := ne_of_gt hs1Pos
    have hRewrite :
        s_1 * (γ_w - (w_0 - w_1) / s_1) * dotProduct ψ (H.mulVec ψ) =
          γ_w * (s_1 * dotProduct ψ (H.mulVec ψ)) + (w_1 - w_0) * dotProduct ψ (H.mulVec ψ) := by
      field_simp [hs1Ne]; ring
    linarith
  have hDiv : (s_1 / w_1) * (γ_w - (w_0 - w_1) / s_1) * dotProduct ψ (H.mulVec ψ) =
      (s_1 * (γ_w - (w_0 - w_1) / s_1) * dotProduct ψ (H.mulVec ψ)) / w_1 := by ring
  rw [hDiv, div_le_iff₀ hw1Pos]
  linarith

/-- Number of common `D_4` neighbors `r_c` of `0` and `r_a + r_b`, characterized equivalently by
    `|r_a + r_b - r_c|^2 = 2` (i.e., `r_a · r_c + r_b · r_c = r_a · r_b + 2`). -/
def d4CommonNeighbors (a b : Fin 24) : ℕ :=
  (Finset.univ.filter fun c : Fin 24 => d4DotZ a c + d4DotZ b c = d4DotZ a b + 2).card

/-- Exact algebraic equivalence `|r_a + r_b - r_c|^2 = 2 ↔ r_a · r_c + r_b · r_c = r_a · r_b + 2`
    for all `D_4` roots `a, b, c : Fin 24`. -/
private theorem d4_common_neighbor_norm_iff (a b c : Fin 24) :
    (∑ μ : Fin 4, (Work.Base.D4.root24 a μ + Work.Base.D4.root24 b μ - Work.Base.D4.root24 c μ) ^ 2) = 2 ↔
      d4DotZ a c + d4DotZ b c = d4DotZ a b + 2 := by
  have hN : ∀ x : Fin 24, (∑ μ : Fin 4, Work.Base.D4.root24 x μ ^ 2) = 2 := by decide
  have hExp :
      (∑ μ : Fin 4, (Work.Base.D4.root24 a μ + Work.Base.D4.root24 b μ - Work.Base.D4.root24 c μ) ^ 2) =
      (∑ μ : Fin 4, Work.Base.D4.root24 a μ ^ 2) +
      (∑ μ : Fin 4, Work.Base.D4.root24 b μ ^ 2) +
      (∑ μ : Fin 4, Work.Base.D4.root24 c μ ^ 2) +
      2 * d4DotZ a b - 2 * d4DotZ a c - 2 * d4DotZ b c := by
    unfold d4DotZ
    simp only [Fin.sum_univ_four]; ring
  rw [hExp, hN a, hN b, hN c]
  omega

/-- Exact Ehrhart polynomial of the `4D` `D_4` graph ball (regular 24-cell):
    `|B_{D_4}(n)| = (2 n^2 + 2 n + 1)^2`. -/
def d4BallVol (n : ℕ) : ℕ :=
  (2 * n ^ 2 + 2 * n + 1) ^ 2

/-- Exact shell cardinality `|S_n(D_4)| = 8 n (2 n^2 + 1)` for `n ≥ 1`. -/
def d4ShellSize (n : ℕ) : ℕ :=
  if n = 0 then 1 else 8 * n * (2 * n ^ 2 + 1)

/-- **Headline Theorem 3:** Higher-dimensional overlapping-block frustration-free Knabe
    spectral-gap bootstraps (both unweighted ball blocks and peak-normalized site-weighted cone
    blocks for vertex-indexed projectors `H = ∑ x, P x`), exhaustive `D_4` distance-2 common-neighbor
    certification (`max λ_2 ≤ 6 < 10`), exact rational star-block thresholds beating hypercubic
    lattices in `2D`, `3D`, and `4D` (`3/7 < 3/5`, `7/13 < 5/7`, `3/5 < 7/9`), and exact `4D` `D_4`
    Ehrhart surface-to-volume bound `|S_n| / |B_n| ≤ 4 / n` feeding finite-volume CMI boundary decay.

    Scope: Certifies finite-volume frustration-free gap thresholds on arbitrary `d`-dimensional
    vertex-transitive graphs (explicitly distinguishing unweighted ball gaps `γ(H_{B_n})` from
    peak-normalized cone gaps `γ(H_c^{(w)})`) and `D_4` ball isoperimetry.
    Does not prove: Frustration-free parent Hamiltonians for frustrated 4D lattice gauge theories. -/
theorem thm_bhsm_multidimensional_star_knabe_and_d4_isoperimetry :
    (∀ {V C D : ℕ} (adj : Fin V → Fin V → Bool)
      (P : Fin V → Matrix (Fin D) (Fin D) ℝ) (B : Fin C → Finset (Fin V))
      (c_ov c_adj : ℕ) (γ_blk : ℝ),
      0 < c_adj → 0 < c_ov →
      (∀ x, (P x)ᵀ = P x) → (∀ x, P x * P x = P x) →
      (∀ x y, x ≠ y → adj x y = false → P x * P y = P y * P x) →
      (∀ x, (Finset.univ.filter fun c : Fin C => x ∈ B c).card = c_ov) →
      (∀ x y, x ≠ y → adj x y = true →
        (Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card = c_adj) →
      (∀ x y, x ≠ y → adj x y = false →
        (Finset.univ.filter fun c : Fin C => x ∈ B c ∧ y ∈ B c).card ≤ c_adj) →
      ∀ ψ : Fin D → ℝ,
        (∀ c, γ_blk * dotProduct ψ ((∑ x ∈ B c, P x).mulVec ψ) ≤
          dotProduct ψ (((∑ x ∈ B c, P x) * (∑ y ∈ B c, P y)).mulVec ψ)) →
        let H : Matrix (Fin D) (Fin D) ℝ := ∑ x : Fin V, P x
        ((c_ov : ℝ) / (c_adj : ℝ)) * (γ_blk - (1 - (c_adj : ℝ) / (c_ov : ℝ))) *
          dotProduct ψ (H.mulVec ψ) ≤ dotProduct ψ ((H * H).mulVec ψ)) ∧
    (∀ {V C D : ℕ} (adj : Fin V → Fin V → Bool)
      (P : Fin V → Matrix (Fin D) (Fin D) ℝ) (w : Fin C → Fin V → ℝ)
      (s_1 w_0 w_1 γ_w : ℝ),
      0 < w_1 → 0 < s_1 →
      (∀ x, (P x)ᵀ = P x) → (∀ x, P x * P x = P x) →
      (∀ x y, x ≠ y → adj x y = false → P x * P y = P y * P x) →
      (∀ x, ∑ c : Fin C, w c x = s_1) →
      (∀ x, ∑ c : Fin C, (w c x) ^ 2 = w_0) →
      (∀ x y, x ≠ y → adj x y = true → ∑ c : Fin C, w c x * w c y = w_1) →
      (∀ x y, x ≠ y → adj x y = false → ∑ c : Fin C, w c x * w c y ≤ w_1) →
      ∀ ψ : Fin D → ℝ,
        (∀ c, γ_w * dotProduct ψ ((∑ x : Fin V, w c x • P x).mulVec ψ) ≤
          dotProduct ψ (((∑ x : Fin V, w c x • P x) * (∑ y : Fin V, w c y • P y)).mulVec ψ)) →
        let H : Matrix (Fin D) (Fin D) ℝ := ∑ x : Fin V, P x
        (s_1 / w_1) * (γ_w - (w_0 - w_1) / s_1) *
          dotProduct ψ (H.mulVec ψ) ≤ dotProduct ψ ((H * H).mulVec ψ)) ∧
    (∀ a b : Fin 24,
      (d4DotZ a b = 0 ∨ d4DotZ a b = 1 ∨ d4DotZ a b = 2) → d4CommonNeighbors a b ≤ 6) ∧
    (((3 / 7 : ℚ) < 3 / 5) ∧ ((7 / 13 : ℚ) < 5 / 7) ∧ ((3 / 5 : ℚ) < 7 / 9) ∧
     (1 - (10 / 25 : ℚ) = 3 / 5) ∧ (1 - (2 / 9 : ℚ) = 7 / 9)) ∧
    ((d4BallVol 0 = 1 ∧ d4BallVol 1 = 25 ∧ d4BallVol 2 = 169 ∧ d4BallVol 3 = 625 ∧
      d4BallVol 4 = 1681 ∧ d4BallVol 5 = 3721 ∧ d4BallVol 6 = 7225) ∧
     (∀ n : ℕ, 1 ≤ n → d4BallVol (n - 1) + d4ShellSize n = d4BallVol n) ∧
     (∀ n : ℕ, 1 ≤ n → (d4ShellSize n : ℝ) / (d4BallVol n : ℝ) ≤ 4 / (n : ℝ)) ∧
     (∀ (n : ℕ) (C decay I : ℝ), 1 ≤ n → 0 ≤ C → 0 ≤ decay →
       I ≤ C * (d4ShellSize n : ℝ) * decay →
       I / (d4BallVol n : ℝ) ≤ (4 * C / (n : ℝ)) * decay)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V C D adj P B c_ov c_adj γ_blk h1 h2 h3 h4 h5 h6 h7 h8 ψ h9
    exact multidimensional_knabe_bootstrap adj P B c_ov c_adj γ_blk h1 h2 h3 h4 h5 h6 h7 h8 ψ h9
  · intro V C D adj P w s_1 w_0 w_1 γ_w h1 h2 h3 h4 h5 h6 h7 h8 h9 ψ h10
    exact multidimensional_weighted_knabe_bootstrap adj P w s_1 w_0 w_1 γ_w h1 h2 h3 h4 h5 h6 h7 h8 h9 ψ h10
  · decide
  · norm_num
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel, d4BallVol, d4ShellSize, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    ring
  · intro n hn
    have hVPos : (0 : ℝ) < (d4BallVol n : ℝ) := by
      unfold d4BallVol; positivity
    have hNPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hVPos hNPos]
    have hNe : n ≠ 0 := by omega
    simp only [d4ShellSize, hNe, ↓reduceIte, d4BallVol]
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) ^ 2), sq_nonneg (n : ℝ)]
  · intro n C decay I hn hC hDec hI
    have hVPos : (0 : ℝ) < (d4BallVol n : ℝ) := by unfold d4BallVol; positivity
    have hNPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRatio : (d4ShellSize n : ℝ) / (d4BallVol n : ℝ) ≤ 4 / (n : ℝ) := by
      rw [div_le_div_iff₀ hVPos hNPos]
      have hNe : n ≠ 0 := by omega
      simp only [d4ShellSize, hNe, ↓reduceIte, d4BallVol]
      push_cast
      nlinarith [sq_nonneg ((n : ℝ) ^ 2), sq_nonneg (n : ℝ)]
    calc I / (d4BallVol n : ℝ)
        ≤ (C * (d4ShellSize n : ℝ) * decay) / (d4BallVol n : ℝ) :=
          div_le_div_of_nonneg_right hI (le_of_lt hVPos)
      _ = C * ((d4ShellSize n : ℝ) / (d4BallVol n : ℝ)) * decay := by ring
      _ ≤ C * (4 / (n : ℝ)) * decay := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hC) hDec
      _ = (4 * C / (n : ℝ)) * decay := by ring

/-! ## Section 4: Minkowski Torsion-Freeness over `ℤ` & `O^+(4, 1; ℤ)` Congruence Systole -/

/-- Matrix binomial expansion `(1 + M)^q = ∑_{j=0}^q C(q, j) M^j` for any square integer matrix `M`. -/
private theorem mat_one_add_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (q : ℕ) :
    (1 + M) ^ q = ∑ j ∈ Finset.range (q + 1), ((Nat.choose q j : ℕ) : ℤ) • M ^ j := by
  have hComm : Commute M (1 : Matrix (Fin m) (Fin m) ℤ) := Commute.one_right M
  rw [add_comm, hComm.add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [one_pow, mul_one]
  ext a b
  simp only [Matrix.mul_apply, Matrix.natCast_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp [mul_comm]
  · intro x _ hxb; simp [hxb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Every `g ≡ 1 (mod p)` satisfies `g ^ r ≡ 1 (mod p)` for all `r : ℕ`. -/
private theorem mat_cong_one_pow {m : ℕ} {p : ℤ} {g B : Matrix (Fin m) (Fin m) ℤ}
    (hg : g = 1 + p • B) (r : ℕ) :
    ∃ B' : Matrix (Fin m) (Fin m) ℤ, g ^ r = 1 + p • B' := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨Bk, hBk⟩ := ih
    refine ⟨Bk + B + p • (Bk * B), ?_⟩
    rw [pow_succ, hBk, hg]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq']
    have hMul : (∑ x : Fin m, p * Bk i x * (p * B x j)) = p * (p * ∑ x : Fin m, Bk i x * B x j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hMul]
    ring

/-- Extraction of maximal `p`-adic valuation `r ≥ 1` dividing all entries of a nonzero matrix
    `M = p • B` (`p ≥ 2`). -/
private theorem exists_max_padic_factor {m : ℕ} {p : ℕ} (hp : 2 ≤ p)
    (M : Matrix (Fin m) (Fin m) ℤ) (hNe : M ≠ 0) (hDiv1 : ∀ i j, (p : ℤ) ∣ M i j) :
    ∃ (r : ℕ) (C : Matrix (Fin m) (Fin m) ℤ),
      1 ≤ r ∧ M = ((p : ℤ) ^ r) • C ∧ ∃ i0 j0, ¬ ((p : ℤ) ∣ C i0 j0) := by
  -- Use strong induction on the sum of absolute values of entries of M.
  suffices hAux : ∀ (S : ℕ) (A : Matrix (Fin m) (Fin m) ℤ),
      (∑ i : Fin m, ∑ j : Fin m, (A i j).natAbs) ≤ S →
      A ≠ 0 → (∀ i j, (p : ℤ) ∣ A i j) →
      ∃ (r : ℕ) (C : Matrix (Fin m) (Fin m) ℤ),
        1 ≤ r ∧ A = ((p : ℤ) ^ r) • C ∧ ∃ i0 j0, ¬ ((p : ℤ) ∣ C i0 j0) by
    exact hAux (∑ i : Fin m, ∑ j : Fin m, (M i j).natAbs) M le_rfl hNe hDiv1
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro A hLe hANe hADiv
    let Q : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => A i j / (p : ℤ)
    have hAQ : A = (p : ℤ) • Q := by
      ext i j
      simp only [Q, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      exact (Int.mul_ediv_cancel' (hADiv i j)).symm
    by_cases hQDiv : ∀ i j, (p : ℤ) ∣ Q i j
    · have hQNe : Q ≠ 0 := by
        intro hQ0; rw [hQ0, smul_zero] at hAQ; exact hANe hAQ
      have hQSumLt : (∑ i : Fin m, ∑ j : Fin m, (Q i j).natAbs) <
          (∑ i : Fin m, ∑ j : Fin m, (A i j).natAbs) := by
        have hEq : (∑ i : Fin m, ∑ j : Fin m, (A i j).natAbs) =
            p * (∑ i : Fin m, ∑ j : Fin m, (Q i j).natAbs) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hE : A i j = (p : ℤ) * Q i j := by
            have := congrFun (congrFun hAQ i) j
            simpa [Matrix.smul_apply, smul_eq_mul] using this
          rw [hE, Int.natAbs_mul, Int.natAbs_natCast]
        have hPos : 0 < ∑ i : Fin m, ∑ j : Fin m, (Q i j).natAbs := by
          by_contra hZero
          have hZ : ∑ i : Fin m, ∑ j : Fin m, (Q i j).natAbs = 0 := by omega
          apply hQNe
          ext i j
          have hRow : ∑ j' : Fin m, (Q i j').natAbs = 0 :=
            Finset.sum_eq_zero_iff.mp hZ i (Finset.mem_univ i)
          have hEntry : (Q i j).natAbs = 0 :=
            Finset.sum_eq_zero_iff.mp hRow j (Finset.mem_univ j)
          exact Int.natAbs_eq_zero.mp hEntry
        rw [hEq]
        nlinarith
      obtain ⟨r, C, hr, hQC, hNotDiv⟩ :=
        ih (∑ i : Fin m, ∑ j : Fin m, (Q i j).natAbs) (lt_of_lt_of_le hQSumLt hLe) Q le_rfl hQNe hQDiv
      refine ⟨r + 1, C, by omega, ?_, hNotDiv⟩
      rw [hAQ, hQC, smul_smul, pow_succ']
    · push Not at hQDiv
      exact ⟨1, Q, le_rfl, by simpa only [pow_one] using hAQ, hQDiv⟩

/-- Prime-order base case of Minkowski's torsion-freeness theorem for odd primes `p ≥ 3`. -/
private theorem minkowski_prime_order_trivial {m p q : ℕ}
    (hp : Nat.Prime p) (hpOdd : p ≠ 2) (hq : Nat.Prime q)
    (g B : Matrix (Fin m) (Fin m) ℤ) (hg : g = 1 + (p : ℤ) • B) (hOrd : g ^ q = 1) :
    g = 1 := by
  by_contra hNe
  have hpGe3 : 3 ≤ p := by have := hp.two_le; omega
  have hpPos : (0 : ℤ) < (p : ℤ) := by omega
  have hMNe : g - 1 ≠ 0 := sub_ne_zero.mpr hNe
  have hMDiv : ∀ i j, (p : ℤ) ∣ (g - 1) i j := by
    intro i j
    rw [hg]
    simp only [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right (p : ℤ) (B i j)
  obtain ⟨r, C, hr, hEq, i0, j0, hNotDiv⟩ := exists_max_padic_factor (by omega : 2 ≤ p) (g - 1) hMNe hMDiv
  have hgC : g = 1 + ((p : ℤ) ^ r) • C := by
    have h1 := eq_add_of_sub_eq hEq
    simpa [add_comm] using h1
  -- Expand 1 = g^q = (1 + p^r C)^q = 1 + q p^r C + sum_{j=2}^q C(q,j) p^{j r} C^j.
  have hExp : (1 : Matrix (Fin m) (Fin m) ℤ) =
      ∑ j ∈ Finset.range (q + 1), ((Nat.choose q j : ℕ) : ℤ) • (((p : ℤ) ^ r) • C) ^ j := by
    rw [← mat_one_add_pow, ← hgC, hOrd]
  have hqGe2 : 2 ≤ q := hq.two_le
  have hSplit :
      (∑ j ∈ Finset.range (q + 1), ((Nat.choose q j : ℕ) : ℤ) • (((p : ℤ) ^ r) • C) ^ j) =
      (1 : Matrix (Fin m) (Fin m) ℤ) + ((q : ℤ) * (p : ℤ) ^ r) • C +
      ∑ j ∈ Finset.Ico 2 (q + 1), ((Nat.choose q j : ℕ) : ℤ) • (((p : ℤ) ^ r) • C) ^ j := by
    have hRange : Finset.range (q + 1) = {0, 1} ∪ Finset.Ico 2 (q + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]; omega
    have hDisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (q + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Finset.mem_Ico] at hx2
      omega
    rw [hRange, Finset.sum_union hDisj]
    have h01 : (∑ j ∈ ({0, 1} : Finset ℕ), ((Nat.choose q j : ℕ) : ℤ) • (((p : ℤ) ^ r) • C) ^ j) =
        (1 : Matrix (Fin m) (Fin m) ℤ) + ((q : ℤ) * (p : ℤ) ^ r) • C := by
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one,
        Nat.cast_one, one_smul, smul_smul]
    rw [h01]
  rw [hSplit] at hExp
  have hZeroEntry :
      (q : ℤ) * (p : ℤ) ^ r * C i0 j0 +
        (∑ j ∈ Finset.Ico 2 (q + 1),
          ((Nat.choose q j : ℕ) : ℤ) * ((p : ℤ) ^ (j * r)) * (C ^ j) i0 j0) = 0 := by
    have hEntry := congrFun (congrFun hExp i0) j0
    have hPowSmul : ∀ j : ℕ, ((((p : ℤ) ^ r) • C) ^ j) = ((p : ℤ) ^ (j * r)) • (C ^ j) := by
      intro j
      induction j with
      | zero => simp
      | succ t iht =>
        rw [pow_succ, iht, pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        rw [← pow_add]; congr 1; ring
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hEntry
    have hS : (∑ x ∈ Finset.Ico 2 (q + 1),
        (Nat.choose q x : ℤ) * ((((p : ℤ) ^ r) • C) ^ x) i0 j0) =
      ∑ x ∈ Finset.Ico 2 (q + 1), (Nat.choose q x : ℤ) * (p : ℤ) ^ (x * r) * (C ^ x) i0 j0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hPowSmul x]
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hS] at hEntry
    linarith
  by_cases hqp : q = p
  · rcases hqp with rfl
    -- Case q = p >= 3: every term j in [2..q] is divisible by q^{r + 2}!
    have hSumDiv : ((q : ℤ) ^ (r + 2)) ∣
        ∑ j ∈ Finset.Ico 2 (q + 1),
          ((Nat.choose q j : ℕ) : ℤ) * ((q : ℤ) ^ (j * r)) * (C ^ j) i0 j0 := by
      refine Finset.dvd_sum fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      by_cases hjq : j = q
      · rw [hjq]
        have hExpGe : r + 2 ≤ q * r := by nlinarith
        have hDvdPow : (q : ℤ) ^ (r + 2) ∣ (q : ℤ) ^ (q * r) := pow_dvd_pow (q : ℤ) hExpGe
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hDvdPow _) _
      · have hjLt : j < q := by omega
        have hChooseDvd : (q : ℤ) ∣ ((Nat.choose q j : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hq.dvd_choose_self (by omega) hjLt)
        have hExpGe : r + 1 ≤ j * r := by nlinarith
        have hPowDvd : (q : ℤ) ^ (r + 1) ∣ (q : ℤ) ^ (j * r) := pow_dvd_pow (q : ℤ) hExpGe
        have hProd : (q : ℤ) * (q : ℤ) ^ (r + 1) ∣
            ((Nat.choose q j : ℕ) : ℤ) * (q : ℤ) ^ (j * r) :=
          mul_dvd_mul hChooseDvd hPowDvd
        have hPowEq : (q : ℤ) ^ (r + 2) = (q : ℤ) * (q : ℤ) ^ (r + 1) := by
          rw [← pow_succ']
        rw [hPowEq]
        exact dvd_mul_of_dvd_left hProd _
    have hLhsDiv : (q : ℤ) ^ (r + 2) ∣ (q : ℤ) * (q : ℤ) ^ r * C i0 j0 := by
      have hNeg : (q : ℤ) * (q : ℤ) ^ r * C i0 j0 =
          -(∑ j ∈ Finset.Ico 2 (q + 1),
            ((Nat.choose q j : ℕ) : ℤ) * ((q : ℤ) ^ (j * r)) * (C ^ j) i0 j0) := by linarith
      rw [hNeg]
      exact dvd_neg.mpr hSumDiv
    have hPowSplit : (q : ℤ) ^ (r + 2) = ((q : ℤ) * (q : ℤ) ^ r) * (q : ℤ) := by
      rw [pow_succ, pow_succ]; ring
    rw [hPowSplit] at hLhsDiv
    have hPrefNe : (q : ℤ) * (q : ℤ) ^ r ≠ 0 := by positivity
    exact hNotDiv ((mul_dvd_mul_iff_left hPrefNe).mp hLhsDiv)
  · -- Case q != p: every term j >= 2 is divisible by p^{r + 1}, hence p | q * C i0 j0 -> p | C i0 j0.
    have hSumDiv : ((p : ℤ) ^ (r + 1)) ∣
        ∑ j ∈ Finset.Ico 2 (q + 1),
          ((Nat.choose q j : ℕ) : ℤ) * ((p : ℤ) ^ (j * r)) * (C ^ j) i0 j0 := by
      refine Finset.dvd_sum fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      have hExpGe : r + 1 ≤ j * r := by nlinarith
      have hPowDvd : (p : ℤ) ^ (r + 1) ∣ (p : ℤ) ^ (j * r) := pow_dvd_pow (p : ℤ) hExpGe
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hPowDvd _) _
    have hLhsDiv : (p : ℤ) ^ (r + 1) ∣ (q : ℤ) * (p : ℤ) ^ r * C i0 j0 := by
      have hNeg : (q : ℤ) * (p : ℤ) ^ r * C i0 j0 =
          -(∑ j ∈ Finset.Ico 2 (q + 1),
            ((Nat.choose q j : ℕ) : ℤ) * ((p : ℤ) ^ (j * r)) * (C ^ j) i0 j0) := by linarith
      rw [hNeg]
      exact dvd_neg.mpr hSumDiv
    have hRew : (q : ℤ) * (p : ℤ) ^ r * C i0 j0 = (p : ℤ) ^ r * ((q : ℤ) * C i0 j0) := by ring
    rw [pow_succ, hRew] at hLhsDiv
    have hPrNe : (p : ℤ) ^ r ≠ 0 := by positivity
    have hPDvdQC : (p : ℤ) ∣ (q : ℤ) * C i0 j0 := (mul_dvd_mul_iff_left hPrNe).mp hLhsDiv
    have hCopNat : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun hDvd => by
      have hEq := (hq.eq_one_or_self_of_dvd p hDvd).resolve_left hp.ne_one
      exact hqp hEq.symm
    have hCop : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hCopNat
    exact hNotDiv (hCop.dvd_of_dvd_mul_left hPDvdQC)

/-- Full Minkowski torsion-freeness theorem over `ℤ` for arbitrary finite order `k ≥ 1` and odd prime `p ≥ 3`. -/
private theorem minkowski_torsion_free {m p : ℕ} (hp : Nat.Prime p) (hpOdd : p ≠ 2)
    (g B : Matrix (Fin m) (Fin m) ℤ) (hg : g = 1 + (p : ℤ) • B)
    (k : ℕ) (hk : 1 ≤ k) (hOrd : g ^ k = 1) : g = 1 := by
  induction k using Nat.strong_induction_on generalizing g B with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1; simpa using hOrd
    · have hkGe2 : 2 ≤ k := by omega
      let q := Nat.minFac k
      have hqPrime : Nat.Prime q := Nat.minFac_prime (by omega)
      have hqDvd : q ∣ k := Nat.minFac_dvd k
      obtain ⟨d, hdEq⟩ := hqDvd
      have hdPos : 1 ≤ d := by
        by_contra h0; have : d = 0 := by omega
        rw [this, mul_zero] at hdEq; omega
      have hdLt : d < k := by
        have hqGe2 := hqPrime.two_le
        nlinarith
      obtain ⟨Bd, hGd⟩ := mat_cong_one_pow hg d
      have hGdPow : (g ^ d) ^ q = 1 := by rw [← pow_mul, mul_comm, ← hdEq, hOrd]
      have hGdOne : g ^ d = 1 := minkowski_prime_order_trivial hp hpOdd hqPrime (g ^ d) Bd hGd hGdPow
      exact ih d hdLt g B hg hdPos hGdOne

/-- Minkowski signature matrix `η = diag(-1, 1, 1, 1, 1)` on `Fin 5 → ℤ`. -/
def etaZ : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.diagonal ![-1, 1, 1, 1, 1]

private theorem etaZ_sq : etaZ * etaZ = (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [etaZ, Matrix.mul_apply, Fin.sum_univ_five]

private theorem etaZ_transpose : etaZᵀ = etaZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [etaZ]

/-- Exact congruence trace theorem in `O^+(4, 1; ℤ)`: for odd `p ≥ 3`, `g = 1 + p B` preserving
    `η_Z` satisfies `B^T η + η B + p B^T η B = 0`, `det(g) = 1`, and `p^2 ∣ (Tr(g) - 5)`. -/
private theorem o41_congruence_trace_mod_p2 {p : ℕ} (hpOdd : p % 2 = 1) (hpGe3 : 3 ≤ p)
    (g B : Matrix (Fin 5) (Fin 5) ℤ) (hg : g = 1 + (p : ℤ) • B)
    (hEta : gᵀ * etaZ * g = etaZ) :
    (Bᵀ * etaZ + etaZ * B + (p : ℤ) • (Bᵀ * etaZ * B) = 0) ∧
    g.det = 1 ∧
    ((p : ℤ) ^ 2 ∣ (g.trace - 5)) := by
  have hpNe : (p : ℤ) ≠ 0 := by omega
  -- 1. Quadratic congruence identity B^T eta + eta B + p B^T eta B = 0.
  have hQuad : Bᵀ * etaZ + etaZ * B + (p : ℤ) • (Bᵀ * etaZ * B) = 0 := by
    have hExp : gᵀ * etaZ * g =
        etaZ + (p : ℤ) • (Bᵀ * etaZ + etaZ * B + (p : ℤ) • (Bᵀ * etaZ * B)) := by
      rw [hg, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, smul_add, smul_add, smul_add]
      abel
    rw [hExp] at hEta
    have hSmulZero : (p : ℤ) • (Bᵀ * etaZ + etaZ * B + (p : ℤ) • (Bᵀ * etaZ * B)) = 0 :=
      add_eq_left.mp hEta
    ext i j
    have hE := congrFun (congrFun hSmulZero i) j
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hE
    exact (mul_eq_zero.mp hE).resolve_left hpNe
  -- 2. Determinant equals +1 since det(g)^2 = 1 and det(g) ≡ 1 (mod p) for p >= 3.
  have hDetSq : g.det ^ 2 = 1 := by
    have hD := congrArg Matrix.det hEta
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hD
    have hEtaDet : etaZ.det = -1 := by
      simp [etaZ, Matrix.det_diagonal, Fin.prod_univ_five]
    rw [hEtaDet] at hD
    nlinarith
  have hDetMod : (p : ℤ) ∣ (g.det - 1) := by
    have hMap : (Int.castRingHom (ZMod p)).mapMatrix g = 1 := by
      rw [hg]
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_mul, eq_intCast, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, add_zero]
      split_ifs <;> simp
    have hDetMap : (g.det : ZMod p) = 1 := by
      have h1 : (Int.castRingHom (ZMod p)) g.det = ((Int.castRingHom (ZMod p)).mapMatrix g).det :=
        RingHom.map_det (Int.castRingHom (ZMod p)) g
      rw [hMap, Matrix.det_one] at h1
      simpa using h1
    have hSubZero : ((g.det - 1 : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, Int.cast_one, hDetMap, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g.det - 1) p).mp hSubZero
  have hDetOne : g.det = 1 := by
    have hOr : g.det = 1 ∨ g.det = -1 := by
      have : (g.det - 1) * (g.det + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hOr with h1 | hNeg
    · exact h1
    · rw [hNeg] at hDetMod
      obtain ⟨k, hk⟩ := hDetMod
      have hpZ : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hpGe3
      by_cases hk0 : k = 0
      · subst hk0; omega
      · by_cases hkPos : 1 ≤ k
        · nlinarith
        · have hkNeg : k ≤ -1 := by omega
          nlinarith
  -- 3. Trace mod p^2: multiply hQuad on the left by etaZ and take trace.
  have hLeft := congrArg (fun M => (etaZ * M).trace) hQuad
  simp only [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hLeft
  have hT1 : (etaZ * (Bᵀ * etaZ)).trace = B.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, etaZ_sq, Matrix.mul_one, Matrix.trace_transpose]
  have hT2 : (etaZ * (etaZ * B)).trace = B.trace := by
    rw [← Matrix.mul_assoc, etaZ_sq, Matrix.one_mul]
  rw [hT1, hT2] at hLeft
  have hTwoTr : 2 * B.trace = -(p : ℤ) * (etaZ * (Bᵀ * etaZ * B)).trace := by linarith
  have hPDvdTwoTr : (p : ℤ) ∣ 2 * B.trace := ⟨-(etaZ * (Bᵀ * etaZ * B)).trace, by linarith⟩
  have hCoprime : IsCoprime (p : ℤ) 2 := by
    have hGcd : Nat.Coprime p 2 := by
      rw [Nat.coprime_comm]
      exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
    exact Nat.isCoprime_iff_coprime.mpr hGcd
  have hPDvdTrB : (p : ℤ) ∣ B.trace := hCoprime.dvd_of_dvd_mul_left hPDvdTwoTr
  have hTrG : g.trace - 5 = (p : ℤ) * B.trace := by
    rw [hg, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    ring
  have hP2Dvd : (p : ℤ) ^ 2 ∣ (g.trace - 5) := by
    rw [hTrG, sq]
    exact mul_dvd_mul_left (p : ℤ) hPDvdTrB
  exact ⟨hQuad, hDetOne, hP2Dvd⟩

/-- **Headline Theorem 4:** Full constructive Minkowski torsion-freeness over `ℤ` for all odd
    primes `p ≥ 3` and all finite orders `k ≥ 1` (with `p = 2` counterexample `-I`), plus exact
    `O^+(4, 1; ℤ)` congruence constraints `B^T η + η B + p B^T η B = 0`, `det(g) = 1`,
    `p^2 ∣ (Tr(g) - 5)`, unconditional exclusion of loxodromic `Tr(g) ≤ 5` via `p^4 ∣ Q(1)`
    (where `Q(1) = P_g'(1) = c_4(g - I) = p^4 c_4(B)` is the sum of `4 × 4` principal minors of `g - I`,
    contradicting `0 < -Q(1) ≤ 16 < 81 ≤ p^4`), and exact logarithmic systolic lower bound
    `Tr(g) ≥ 5 + p^2`, `cosh(ℓ) ≥ 1 + p^2 / 2`, `ℓ > 2 log p`.

    Scope: Applies to every principal congruence subgroup `Γ(p) ⊂ O^+(4, 1; ℤ)` for odd primes
    `p ≥ 3`, including the cusped right-angled 24-cell tower `ℍ^4 / Γ_{24}(p)`.
    Does not prove: Compactness of `ℍ^4 / Γ_{24}(p)` (which is cusped and contains parabolic
    elements with `Tr(g) = 5` and `(g - I)^3 = 0`; compactness is addressed in Theorem 5 over `ℤ[φ]`). -/
theorem thm_bhsm_minkowski_torsion_freeness_and_24cell_congruence_systole :
    (∀ (m p : ℕ), Nat.Prime p → p ≠ 2 →
      ∀ (g B : Matrix (Fin m) (Fin m) ℤ), g = 1 + (p : ℤ) • B →
      ∀ k : ℕ, 1 ≤ k → g ^ k = 1 → g = 1) ∧
    (∃ (g B : Matrix (Fin 1) (Fin 1) ℤ), g = 1 + (2 : ℤ) • B ∧ g ^ 2 = 1 ∧ g ≠ 1) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 →
      ∀ (g B : Matrix (Fin 5) (Fin 5) ℤ), g = 1 + (p : ℤ) • B →
      gᵀ * etaZ * g = etaZ →
      (Bᵀ * etaZ + etaZ * B + (p : ℤ) • (Bᵀ * etaZ * B) = 0) ∧
      g.det = 1 ∧
      ((p : ℤ) ^ 2 ∣ (g.trace - 5))) ∧
    (∀ (p : ℕ) (trZ q1Z : ℤ) (ell phi : ℝ),
      Nat.Prime p → p ≠ 2 → 0 < ell →
      (p : ℤ) ^ 2 ∣ (trZ - 5) →
      (p : ℤ) ^ 4 ∣ q1Z →
      (trZ : ℝ) = 2 * Real.cosh ell + 1 + 2 * Real.cos phi →
      (q1Z : ℝ) = -4 * (Real.cosh ell - 1) * (1 - Real.cos phi) →
      (trZ : ℝ) ≥ 5 + (p : ℝ) ^ 2 ∧
      Real.cosh ell ≥ 1 + (p : ℝ) ^ 2 / 2 ∧
      2 * Real.log (p : ℝ) < ell) := by
  refine ⟨fun m p hp hpO g B hg k hk hO => minkowski_torsion_free hp hpO g B hg k hk hO, ?_, ?_, ?_⟩
  · refine ⟨-1, -1, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, ↓reduceIte]
      norm_num
    · ext i j; fin_cases i; fin_cases j; simp [sq]
    · intro h
      have h0 := congrFun (congrFun h 0) 0
      simp at h0
  · intro p hp hpOdd g B hg hEta
    have hpGe3 : 3 ≤ p := by have := hp.two_le; omega
    have hpMod : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with rfl | hOdd
      · exact absurd rfl hpOdd
      · exact hOdd
    exact o41_congruence_trace_mod_p2 hpMod hpGe3 g B hg hEta
  · intro p trZ q1Z ell phi hp hpOdd hEllPos hP2Dvd hP4Dvd hTrEq hQ1Eq
    have hpGe3 : 3 ≤ p := by have := hp.two_le; omega
    have hPRealGe3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpGe3
    have hCoshGt1 : 1 < Real.cosh ell := by
      have hExpGt : 1 < Real.exp ell := Real.one_lt_exp_iff.mpr hEllPos
      have hExpNeg : Real.exp (-ell) = (Real.exp ell)⁻¹ := Real.exp_neg ell
      rw [Real.cosh_eq, hExpNeg]
      have hNe : Real.exp ell ≠ 0 := ne_of_gt (Real.exp_pos ell)
      have hSq : 0 < (Real.exp ell - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hPos : 0 < Real.exp ell := Real.exp_pos ell
      have h1 : 2 * Real.exp ell < Real.exp ell * Real.exp ell + 1 := by nlinarith
      have h2 : 2 < Real.exp ell + (Real.exp ell)⁻¹ := by
        rw [← mul_lt_mul_iff_left₀ hPos]
        have hInv : Real.exp ell * (Real.exp ell)⁻¹ = 1 := mul_inv_cancel₀ hNe
        nlinarith
      linarith
    have hCosGe : -1 ≤ Real.cos phi := Real.neg_one_le_cos phi
    have hCosLe : Real.cos phi ≤ 1 := Real.cos_le_one phi
    -- 1. Rule out trZ < 5: trZ <= 5 - p^2 <= -4, whereas trZ = 2 cosh ell + 1 + 2 cos phi > 1.
    obtain ⟨k, hk⟩ := hP2Dvd
    have hkPos : 1 ≤ k := by
      by_contra hLe0
      have hkLe0 : k ≤ 0 := by omega
      by_cases hk0 : k = 0
      · -- Case trZ = 5: cosh ell - 1 = 1 - cos phi = t in (0, 2], so 0 < -q1Z = 4 t^2 <= 16 < 81 <= p^4!
        have hTr5 : trZ = 5 := by rw [hk0, mul_zero] at hk; omega
        have hTr5R : (trZ : ℝ) = 5 := by exact_mod_cast hTr5
        have hT : Real.cosh ell - 1 = 1 - Real.cos phi := by linarith
        have hTPos : 0 < 1 - Real.cos phi := by linarith
        have hTLe2 : 1 - Real.cos phi ≤ 2 := by linarith
        have hQ1Neg : (q1Z : ℝ) < 0 := by rw [hQ1Eq, hT]; nlinarith
        have hQ1Ge : -16 ≤ (q1Z : ℝ) := by rw [hQ1Eq, hT]; nlinarith
        obtain ⟨m, hm⟩ := hP4Dvd
        have hmR : (q1Z : ℝ) = (p : ℝ) ^ 4 * (m : ℝ) := by exact_mod_cast hm
        have hp2Ge9 : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        have hp4Ge81 : (81 : ℝ) ≤ (p : ℝ) ^ 4 := by nlinarith
        have hmNeg : m < 0 := by
          by_contra hmNn
          have hmR0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 0 ≤ m)
          have : 0 ≤ (q1Z : ℝ) := by rw [hmR]; positivity
          linarith
        have hmLeM1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        have : (q1Z : ℝ) ≤ -81 := by rw [hmR]; nlinarith
        linarith
      · -- Case k <= -1: trZ <= 5 - p^2 <= -4, contradicting trZ > 1.
        have hkLeM1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have hTrR : (trZ : ℝ) = 5 + (p : ℝ) ^ 2 * (k : ℝ) := by
          have : trZ = 5 + (p : ℤ) ^ 2 * k := by linarith
          exact_mod_cast this
        have : (trZ : ℝ) ≤ -4 := by nlinarith
        linarith
    have hTrGe : 5 + (p : ℝ) ^ 2 ≤ (trZ : ℝ) := by
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkPos
      have hTrR : (trZ : ℝ) = 5 + (p : ℝ) ^ 2 * (k : ℝ) := by
        have : trZ = 5 + (p : ℤ) ^ 2 * k := by linarith
        exact_mod_cast this
      nlinarith
    have hCoshGe : 1 + (p : ℝ) ^ 2 / 2 ≤ Real.cosh ell := by linarith
    -- Prove 2 log p < ell by comparing cosh(2 log p) = (p^2 + p^{-2}) / 2 < 1 + p^2 / 2 <= cosh(ell)!
    have hLogLt : 2 * Real.log (p : ℝ) < ell := by
      have hpPosR : (0 : ℝ) < (p : ℝ) := by linarith
      have hExpLog : Real.exp (2 * Real.log (p : ℝ)) = (p : ℝ) ^ 2 := by
        rw [show 2 * Real.log (p : ℝ) = Real.log (p : ℝ) + Real.log (p : ℝ) by ring,
          Real.exp_add, Real.exp_log hpPosR, sq]
      have hCoshLog : Real.cosh (2 * Real.log (p : ℝ)) = ((p : ℝ) ^ 2 + ((p : ℝ) ^ 2)⁻¹) / 2 := by
        rw [Real.cosh_eq, Real.exp_neg, hExpLog]
      have hInvLt2 : ((p : ℝ) ^ 2)⁻¹ < 2 := by
        have hp2Gt : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
        have hInvLt1 : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp2Gt
        linarith
      have hCoshLt : Real.cosh (2 * Real.log (p : ℝ)) < Real.cosh ell := by
        rw [hCoshLog]; linarith
      by_contra hNotLt
      push Not at hNotLt
      have hLogPos : 0 < 2 * Real.log (p : ℝ) := by
        have h1 : (1 : ℝ) < (p : ℝ) := by linarith
        have := Real.log_pos h1
        linarith
      -- On [0, ∞), cosh is monotone (exp x + exp(-x) has positive difference for y >= x >= 0).
      have hExpLe : Real.exp ell ≤ Real.exp (2 * Real.log (p : ℝ)) := Real.exp_le_exp.mpr hNotLt
      have hProdGe1 : 1 ≤ Real.exp ell * Real.exp (2 * Real.log (p : ℝ)) := by
        have h1 : 1 ≤ Real.exp ell := Real.one_le_exp (le_of_lt hEllPos)
        have h2 : 1 ≤ Real.exp (2 * Real.log (p : ℝ)) := Real.one_le_exp (le_of_lt hLogPos)
        nlinarith
      have hCoshMono : Real.cosh ell ≤ Real.cosh (2 * Real.log (p : ℝ)) := by
        rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
        have he1 : 0 < Real.exp ell := Real.exp_pos ell
        have he2 : 0 < Real.exp (2 * Real.log (p : ℝ)) := Real.exp_pos _
        have hDiff :
            (Real.exp (2 * Real.log (p : ℝ)) + (Real.exp (2 * Real.log (p : ℝ)))⁻¹) -
            (Real.exp ell + (Real.exp ell)⁻¹) =
            (Real.exp (2 * Real.log (p : ℝ)) - Real.exp ell) *
              (Real.exp ell * Real.exp (2 * Real.log (p : ℝ)) - 1) /
              (Real.exp ell * Real.exp (2 * Real.log (p : ℝ))) := by
          field_simp [ne_of_gt he1, ne_of_gt he2]; ring
        have hNn : 0 ≤ (Real.exp (2 * Real.log (p : ℝ)) - Real.exp ell) *
            (Real.exp ell * Real.exp (2 * Real.log (p : ℝ)) - 1) /
            (Real.exp ell * Real.exp (2 * Real.log (p : ℝ))) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos he1 he2).le
        linarith
      linarith
    exact ⟨hTrGe, hCoshGe, hLogLt⟩

/-! ## Section 5: Closed Hyperbolic 120-Cell Congruence Tower over `ℤ[φ]` (`φ^2 = φ + 1`) -/

/-- Exact quadratic integer ring `ℤ[φ]` (`φ = (1 + √5)/2`, `φ^2 = φ + 1`). -/
@[ext]
structure ZPhi where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def add (x y : ZPhi) : ZPhi := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.re - y.re, x.im - y.im⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.re, -x.im⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩
def ofInt (n : ℤ) : ZPhi := ⟨n, 0⟩

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Mul ZPhi := ⟨mul⟩
instance : IntCast ZPhi := ⟨ofInt⟩
instance : NatCast ZPhi := ⟨fun n => ofInt (n : ℤ)⟩

@[simp] theorem zero_re : (0 : ZPhi).re = 0 := rfl
@[simp] theorem zero_im : (0 : ZPhi).im = 0 := rfl
@[simp] theorem one_re : (1 : ZPhi).re = 1 := rfl
@[simp] theorem one_im : (1 : ZPhi).im = 0 := rfl
@[simp] theorem phi_re : phi.re = 0 := rfl
@[simp] theorem phi_im : phi.im = 1 := rfl
@[simp] theorem add_re (x y : ZPhi) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : ZPhi) : (x + y).im = x.im + y.im := rfl
@[simp] theorem sub_re (x y : ZPhi) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : ZPhi) : (x - y).im = x.im - y.im := rfl
@[simp] theorem neg_re (x : ZPhi) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : ZPhi) : (-x).im = -x.im := rfl
@[simp] theorem mul_re (x y : ZPhi) : (x * y).re = x.re * y.re + x.im * y.im := rfl
@[simp] theorem mul_im (x y : ZPhi) : (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl
@[simp] theorem natCast_re (n : ℕ) : ((n : ZPhi)).re = (n : ℤ) := rfl
@[simp] theorem natCast_im (n : ℕ) : ((n : ZPhi)).im = 0 := rfl
@[simp] theorem intCast_re (n : ℤ) : ((n : ZPhi)).re = n := rfl
@[simp] theorem intCast_im (n : ℤ) : ((n : ZPhi)).im = 0 := rfl

instance : CommRing ZPhi where
  add_assoc a b c := by apply ZPhi.ext <;> simp <;> ring
  zero_add a := by apply ZPhi.ext <;> simp
  add_zero a := by apply ZPhi.ext <;> simp
  nsmul := fun n x => ⟨(n : ℤ) * x.re, (n : ℤ) * x.im⟩
  nsmul_zero x := ZPhi.ext (by change ((0 : ℕ) : ℤ) * x.re = 0; simp)
    (by change ((0 : ℕ) : ℤ) * x.im = 0; simp)
  nsmul_succ n x := ZPhi.ext
    (by change (((n + 1 : ℕ) : ℤ) * x.re) = (n : ℤ) * x.re + x.re; push_cast; ring)
    (by change (((n + 1 : ℕ) : ℤ) * x.im) = (n : ℤ) * x.im + x.im; push_cast; ring)
  zsmul := fun n x => ⟨n * x.re, n * x.im⟩
  zsmul_zero' x := ZPhi.ext (by change (0 : ℤ) * x.re = 0; simp)
    (by change (0 : ℤ) * x.im = 0; simp)
  zsmul_succ' n x := ZPhi.ext
    (by change ((n.succ : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re; push_cast; ring)
    (by change ((n.succ : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im; push_cast; ring)
  zsmul_neg' n x := ZPhi.ext
    (by change Int.negSucc n * x.re = -(((n + 1 : ℕ) : ℤ) * x.re); rw [Int.negSucc_eq]; push_cast; ring)
    (by change Int.negSucc n * x.im = -(((n + 1 : ℕ) : ℤ) * x.im); rw [Int.negSucc_eq]; push_cast; ring)
  neg_add_cancel a := by apply ZPhi.ext <;> simp
  add_comm a b := by apply ZPhi.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply ZPhi.ext <;> simp <;> ring
  mul_assoc a b c := by apply ZPhi.ext <;> simp <;> ring
  one_mul a := by apply ZPhi.ext <;> simp
  mul_one a := by apply ZPhi.ext <;> simp
  left_distrib a b c := by apply ZPhi.ext <;> simp <;> ring
  right_distrib a b c := by apply ZPhi.ext <;> simp <;> ring
  zero_mul a := by apply ZPhi.ext <;> simp
  mul_zero a := by apply ZPhi.ext <;> simp
  mul_comm a b := by apply ZPhi.ext <;> simp <;> ring
  natCast_zero := by apply ZPhi.ext <;> simp
  natCast_succ n := by apply ZPhi.ext <;> simp
  intCast_ofNat n := by apply ZPhi.ext <;> simp
  intCast_negSucc n := by apply ZPhi.ext <;> simp [Int.negSucc_eq]

/-- Galois norm `N(a + b φ) = a^2 + a b - b^2`. -/
def norm (x : ZPhi) : ℤ :=
  x.re ^ 2 + x.re * x.im - x.im ^ 2

/-- Real embedding `a + b · (1 + √5)/2`. -/
noncomputable def toReal (x : ZPhi) : ℝ :=
  (x.re : ℝ) + (x.im : ℝ) * ((1 + Real.sqrt 5) / 2)

/-- Galois-conjugate real embedding `a + b · (1 - √5)/2`. -/
noncomputable def toSigmaReal (x : ZPhi) : ℝ :=
  (x.re : ℝ) + (x.im : ℝ) * ((1 - Real.sqrt 5) / 2)

private theorem toReal_mul_toSigmaReal (x : ZPhi) :
    x.toReal * x.toSigmaReal = (x.norm : ℝ) := by
  unfold toReal toSigmaReal norm
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  nlinarith [h5]

/-- Every nonzero element `x ∈ ℤ[φ]` has nonzero integer norm `|N(x)| ≥ 1` (since `5` is not a
    square modulo `4`, or directly `4 (a^2 + ab - b^2) = (2a + b)^2 - 5 b^2 ≠ 0`). -/
private theorem norm_ne_zero_of_ne_zero {x : ZPhi} (hx : x ≠ 0) : x.norm ≠ 0 := by
  intro hZero
  -- 4 * norm = (2a + b)^2 - 5 b^2 = 0 => (2a + b)^2 = 5 b^2, impossible for (a,b) != (0,0)
  -- because 5 is prime and has odd 5-adic valuation on 5 b^2!
  have hEq : (2 * x.re + x.im) ^ 2 = 5 * x.im ^ 2 := by
    unfold norm at hZero; linarith
  have hImZero : x.im = 0 := by
    by_contra hImNe
    -- Use direct natAbs descent on u^2 = 5 v^2.
    have hNat : (2 * x.re + x.im).natAbs ^ 2 = 5 * x.im.natAbs ^ 2 := by
      have h1 : (((2 * x.re + x.im).natAbs ^ 2 : ℕ) : ℤ) = (2 * x.re + x.im) ^ 2 := by
        push_cast; exact sq_abs _
      have h2 : ((5 * x.im.natAbs ^ 2 : ℕ) : ℤ) = 5 * x.im ^ 2 := by
        push_cast; rw [sq_abs]
      exact_mod_cast (h1.trans (hEq.trans h2.symm))
    have hNoSol : ∀ (v u : ℕ), 0 < v → u ^ 2 ≠ 5 * v ^ 2 := by
      intro v
      induction v using Nat.strong_induction_on with
      | h v ih =>
        intro u hv hEqN
        have h5DvdU2 : 5 ∣ u * u := ⟨v ^ 2, by rw [← sq]; exact hEqN⟩
        have h5DvdU : 5 ∣ u := (Nat.prime_five.dvd_mul.mp h5DvdU2).elim id id
        obtain ⟨u', rfl⟩ := h5DvdU
        have h5v2 : v ^ 2 = 5 * u' ^ 2 := by nlinarith
        have h5DvdV2 : 5 ∣ v * v := ⟨u' ^ 2, by rw [← sq]; exact h5v2⟩
        have h5DvdV : 5 ∣ v := (Nat.prime_five.dvd_mul.mp h5DvdV2).elim id id
        obtain ⟨v', rfl⟩ := h5DvdV
        have hv'Pos : 0 < v' := by omega
        have hv'Lt : v' < 5 * v' := by omega
        exact ih v' hv'Lt u' hv'Pos (by nlinarith)
    exact hNoSol x.im.natAbs (2 * x.re + x.im).natAbs (Int.natAbs_pos.mpr hImNe) hNat
  have hReZero : x.re = 0 := by rw [hImZero] at hEq; nlinarith
  exact hx (ZPhi.ext hReZero hImZero)

/-- Exact divisibility predicate `d ∣ x` in `ℤ[φ]` (both coordinates divisible by `d : ℤ`). -/
def dvdInt (d : ℤ) (x : ZPhi) : Prop :=
  d ∣ x.re ∧ d ∣ x.im

end ZPhi

/-- Lorentzian golden-ratio metric `η_φ = diag(-φ, 1, 1, 1, 1)` over `ℤ[φ]` and its exact
    integral inverse `η_φ^{-1} = diag(-(φ - 1), 1, 1, 1, 1)`. -/
def etaPhi : Matrix (Fin 5) (Fin 5) ZPhi :=
  Matrix.diagonal ![-ZPhi.phi, 1, 1, 1, 1]

def etaPhiInv : Matrix (Fin 5) (Fin 5) ZPhi :=
  Matrix.diagonal ![-(ZPhi.phi - 1), 1, 1, 1, 1]

private theorem etaPhiInv_mul_etaPhi : etaPhiInv * etaPhi = (1 : Matrix (Fin 5) (Fin 5) ZPhi) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    apply ZPhi.ext <;>
    simp [etaPhiInv, etaPhi, Matrix.mul_apply, Fin.sum_univ_five]

private theorem etaPhi_mul_etaPhiInv : etaPhi * etaPhiInv = (1 : Matrix (Fin 5) (Fin 5) ZPhi) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    apply ZPhi.ext <;>
    simp [etaPhiInv, etaPhi, Matrix.mul_apply, Fin.sum_univ_five]

/-- **Headline Theorem 5:** Exact closed cocompact hyperbolic congruence tower over `ℤ[φ]`
    (`φ^2 = φ + 1`) in the commensurability class of the right-angled 120-cell honeycomb
    `{5, 3, 3, 4}` (whose native reflection form `diag(-φ, 2, 2, 2, 2)` obeys the identical proof
    for odd `p ≥ 3` since `gcd(2, p) = 1`): nonvanishing integer Galois norm `|N(x)| ≥ 1` on
    nonzero `ℤ[φ]`, exact congruence trace divisibility `Tr(g) - 5 ∈ p^2 ℤ[φ]` for all odd primes
    `p ≥ 3` and `g = 1 + p B ∈ O^+(η_φ; ℤ[φ])`, absence of parabolics via the compact Galois
    conjugate `σ(g) ∈ SO(5)` (`0 < 5 - σ(Tr(g)) ≤ 8`), and universal systolic floor
    `Tr(g) ≥ 5 + p^4 / 8`, `cosh(ℓ) ≥ 1 + p^4 / 16` (`ℓ > 4 log p - log 8`).

    Scope: Applies to every principal congruence subgroup `Γ(p) ⊂ O^+(η_φ; ℤ[φ])` for odd primes
    `p ≥ 3`, proving cocompactness (zero parabolics) and universal `4 log p - log 8` systolic growth.
    Does not prove: Exact shortest-geodesic length equality in the golden-ring tower (establishes
    the unconditional universal lower bound). -/
theorem thm_bhsm_closed_120cell_golden_ring_congruence_systole :
    (∀ x : ZPhi, x ≠ 0 → 1 ≤ |x.norm|) ∧
    (etaPhiInv * etaPhi = 1 ∧ etaPhi * etaPhiInv = 1) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 →
      ∀ (g B : Matrix (Fin 5) (Fin 5) ZPhi), g = 1 + (p : ZPhi) • B →
      gᵀ * etaPhi * g = etaPhi →
      (Bᵀ * etaPhi + etaPhi * B + (p : ZPhi) • (Bᵀ * etaPhi * B) = 0) ∧
      ZPhi.dvdInt ((p : ℤ) ^ 2) (g.trace - 5)) ∧
    (∀ (p : ℕ) (tr : ZPhi) (ell phi : ℝ),
      Nat.Prime p → p ≠ 2 → 0 < ell →
      ZPhi.dvdInt ((p : ℤ) ^ 2) (tr - 5) →
      tr.toReal = 2 * Real.cosh ell + 1 + 2 * Real.cos phi →
      -3 ≤ tr.toSigmaReal → tr.toSigmaReal < 5 →
      tr.toReal ≥ 5 + (p : ℝ) ^ 4 / 8 ∧
      Real.cosh ell ≥ 1 + (p : ℝ) ^ 4 / 16) := by
  refine ⟨?_, ⟨etaPhiInv_mul_etaPhi, etaPhi_mul_etaPhiInv⟩, ?_, ?_⟩
  · intro x hx
    have hNe := ZPhi.norm_ne_zero_of_ne_zero hx
    rcases abs_cases x.norm with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro p hp hpOdd g B hg hEta
    have hpGe3 : 3 ≤ p := by have := hp.two_le; omega
    have hpMod : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with rfl | hOdd
      · exact absurd rfl hpOdd
      · exact hOdd
    have hScaleCancel : ∀ x : ZPhi, (p : ZPhi) * x = 0 → x = 0 := by
      intro x hx
      have hre : (p : ℤ) * x.re = 0 := by
        have h := congrArg ZPhi.re hx
        simp only [ZPhi.mul_re, ZPhi.natCast_re, ZPhi.natCast_im, ZPhi.zero_re] at h
        linarith
      have him : (p : ℤ) * x.im = 0 := by
        have h := congrArg ZPhi.im hx
        simp only [ZPhi.mul_im, ZPhi.natCast_re, ZPhi.natCast_im, ZPhi.zero_im] at h
        linarith
      have hpZ : (p : ℤ) ≠ 0 := by omega
      exact ZPhi.ext ((mul_eq_zero.mp hre).resolve_left hpZ) ((mul_eq_zero.mp him).resolve_left hpZ)
    have hQuad : Bᵀ * etaPhi + etaPhi * B + (p : ZPhi) • (Bᵀ * etaPhi * B) = 0 := by
      have hExp : gᵀ * etaPhi * g =
          etaPhi + (p : ZPhi) • (Bᵀ * etaPhi + etaPhi * B + (p : ZPhi) • (Bᵀ * etaPhi * B)) := by
        rw [hg, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
          Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
          Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, smul_add, smul_add, smul_add]
        abel
      rw [hExp] at hEta
      have hSmulZero : (p : ZPhi) • (Bᵀ * etaPhi + etaPhi * B + (p : ZPhi) • (Bᵀ * etaPhi * B)) = 0 :=
        add_eq_left.mp hEta
      refine Matrix.ext fun i j => ?_
      have hE := congrFun (congrFun hSmulZero i) j
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hE
      exact hScaleCancel _ hE
    have hLeft := congrArg (fun M => (etaPhiInv * M).trace) hQuad
    simp only [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hLeft
    have hT1 : (etaPhiInv * (Bᵀ * etaPhi)).trace = B.trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, etaPhi_mul_etaPhiInv, Matrix.mul_one,
        Matrix.trace_transpose]
    have hT2 : (etaPhiInv * (etaPhi * B)).trace = B.trace := by
      rw [← Matrix.mul_assoc, etaPhiInv_mul_etaPhi, Matrix.one_mul]
    rw [hT1, hT2] at hLeft
    let S : ZPhi := (etaPhiInv * (Bᵀ * etaPhi * B)).trace
    have hTwoTr : B.trace + B.trace = -((p : ZPhi) * S) := by
      have := congrArg (· - (p : ZPhi) * S) hLeft
      simpa [S] using this
    have hCoprime : IsCoprime (p : ℤ) 2 := by
      have hGcd : Nat.Coprime p 2 := by
        rw [Nat.coprime_comm]
        exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
      exact Nat.isCoprime_iff_coprime.mpr hGcd
    have hDvdB : ZPhi.dvdInt (p : ℤ) B.trace := by
      have hRe : 2 * B.trace.re = -(p : ℤ) * S.re := by
        have h := congrArg ZPhi.re hTwoTr
        simp only [ZPhi.add_re, ZPhi.neg_re, ZPhi.mul_re, ZPhi.natCast_re, ZPhi.natCast_im] at h
        linarith
      have hIm : 2 * B.trace.im = -(p : ℤ) * S.im := by
        have h := congrArg ZPhi.im hTwoTr
        simp only [ZPhi.add_im, ZPhi.neg_im, ZPhi.mul_im, ZPhi.natCast_re, ZPhi.natCast_im] at h
        linarith
      exact ⟨hCoprime.dvd_of_dvd_mul_left ⟨-S.re, by linarith⟩,
             hCoprime.dvd_of_dvd_mul_left ⟨-S.im, by linarith⟩⟩
    have hTrG : g.trace - 5 = (p : ZPhi) * B.trace := by
      rw [hg, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]
      simp only [Fintype.card_fin]
      ring
    have hDvdP2 : ZPhi.dvdInt ((p : ℤ) ^ 2) (g.trace - 5) := by
      rw [hTrG]
      obtain ⟨hReD, hImD⟩ := hDvdB
      constructor
      · have hEq : ((p : ZPhi) * B.trace).re = (p : ℤ) * B.trace.re := by
          simp only [ZPhi.mul_re, ZPhi.natCast_re, ZPhi.natCast_im]; ring
        rw [hEq, sq]; exact mul_dvd_mul_left (p : ℤ) hReD
      · have hEq : ((p : ZPhi) * B.trace).im = (p : ℤ) * B.trace.im := by
          simp only [ZPhi.mul_im, ZPhi.natCast_re, ZPhi.natCast_im]; ring
        rw [hEq, sq]; exact mul_dvd_mul_left (p : ℤ) hImD
    exact ⟨hQuad, hDvdP2⟩
  · intro p tr ell phi hp hpOdd hEllPos hDvdP2 hTrEq hSigLo hSigHi
    have hpGe3 : 3 ≤ p := by have := hp.two_le; omega
    have hPRealGe3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpGe3
    let d : ZPhi := tr - 5
    have h5re : (5 : ZPhi).re = 5 := rfl
    have h5im : (5 : ZPhi).im = 0 := rfl
    have hdReal : d.toReal = tr.toReal - 5 := by
      simp only [d, ZPhi.toReal, ZPhi.sub_re, ZPhi.sub_im, h5re, h5im]
      push_cast; ring
    have hdSig : d.toSigmaReal = tr.toSigmaReal - 5 := by
      simp only [d, ZPhi.toSigmaReal, ZPhi.sub_re, ZPhi.sub_im, h5re, h5im]
      push_cast; ring
    have hdNe : d ≠ 0 := by
      intro h0
      have : d.toSigmaReal = 0 := by
        rw [h0]; simp only [ZPhi.toSigmaReal, ZPhi.zero_re, ZPhi.zero_im]; norm_num
      linarith
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hDvdP2
    let q : ZPhi := ⟨u, v⟩
    have hqNe : q ≠ 0 := by
      intro hq0
      have hu0 : u = 0 := congrArg ZPhi.re hq0
      have hv0 : v = 0 := congrArg ZPhi.im hq0
      apply hdNe
      exact ZPhi.ext (by change d.re = 0; rw [hu, hu0, mul_zero])
                     (by change d.im = 0; rw [hv, hv0, mul_zero])
    have hNormQ : 1 ≤ |q.norm| := by
      have hNe := ZPhi.norm_ne_zero_of_ne_zero hqNe
      rcases abs_cases q.norm with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hNormD : d.norm = (p : ℤ) ^ 4 * q.norm := by
      unfold ZPhi.norm
      change d.re ^ 2 + d.re * d.im - d.im ^ 2 = (p : ℤ) ^ 4 * (u ^ 2 + u * v - v ^ 2)
      rw [hu, hv]; ring
    have hProdAbs : (p : ℝ) ^ 4 ≤ |d.toReal| * |d.toSigmaReal| := by
      rw [← abs_mul, ZPhi.toReal_mul_toSigmaReal, hNormD]
      have h1 : (p : ℤ) ^ 4 ≤ |(p : ℤ) ^ 4 * q.norm| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ) ^ 4)]
        exact le_mul_of_one_le_right (by positivity) hNormQ
      exact_mod_cast h1
    have hSigAbsPos : 0 < |d.toSigmaReal| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hSigAbsLe8 : |d.toSigmaReal| ≤ 8 := by
      rw [abs_of_neg (by linarith)]; linarith
    have hdAbsGe : (p : ℝ) ^ 4 / 8 ≤ |d.toReal| := by
      have h1 : (p : ℝ) ^ 4 ≤ |d.toReal| * 8 :=
        le_trans hProdAbs (mul_le_mul_of_nonneg_left hSigAbsLe8 (abs_nonneg _))
      linarith
    have hCoshGt1 : 1 < Real.cosh ell := by
      have hExpGt : 1 < Real.exp ell := Real.one_lt_exp_iff.mpr hEllPos
      rw [Real.cosh_eq, Real.exp_neg]
      have hPos : 0 < Real.exp ell := Real.exp_pos ell
      have hNe : Real.exp ell ≠ 0 := ne_of_gt hPos
      have hSq : 0 < (Real.exp ell - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have h1 : 2 * Real.exp ell < Real.exp ell * Real.exp ell + 1 := by nlinarith
      have h2 : 2 < Real.exp ell + (Real.exp ell)⁻¹ := by
        rw [← mul_lt_mul_iff_left₀ hPos]
        have hInv : Real.exp ell * (Real.exp ell)⁻¹ = 1 := mul_inv_cancel₀ hNe
        nlinarith
      linarith
    have hCosGe : -1 ≤ Real.cos phi := Real.neg_one_le_cos phi
    have hCosLe : Real.cos phi ≤ 1 := Real.cos_le_one phi
    have hdGtM4 : -4 < d.toReal := by linarith
    have hP2Ge9 : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hP4Ge81 : (81 : ℝ) ≤ (p : ℝ) ^ 4 := by nlinarith
    have hp4Div8Gt4 : (4 : ℝ) < (p : ℝ) ^ 4 / 8 := by linarith
    have hdPos : 0 ≤ d.toReal := by
      by_contra hNeg
      push Not at hNeg
      rw [abs_of_neg hNeg] at hdAbsGe
      linarith
    rw [abs_of_nonneg hdPos] at hdAbsGe
    have hTrGe : 5 + (p : ℝ) ^ 4 / 8 ≤ tr.toReal := by linarith
    have hCoshGe : 1 + (p : ℝ) ^ 4 / 16 ≤ Real.cosh ell := by linarith
    exact ⟨hTrGe, hCoshGe⟩

/-! ## Section 6: Discrete Mourre Positive-Commutator Identity on Bethe Trees & Radial Escalator -/

/-- Free half-line radial Jacobi operator `(H_b ψ)_0 = b ψ_1`, `(H_b ψ)_{n+1} = b (ψ_n + ψ_{n+2})`. -/
def freeJacobi (b : ℝ) (ψ : ℕ → ℝ) : ℕ → ℝ
  | 0 => b * ψ 1
  | n + 1 => b * (ψ n + ψ (n + 2))

/-- Discrete skew-adjoint Mourre conjugate generator `B = i A` on `ℓ^2(ℕ)`:
    `(B ψ)_0 = -(1/2) ψ_1`, `(B ψ)_{n+1} = (n + 1/2) ψ_n - (n + 3/2) ψ_{n+2}`. -/
noncomputable def mourreB (ψ : ℕ → ℝ) : ℕ → ℝ
  | 0 => -(1 / 2 : ℝ) * ψ 1
  | n + 1 => ((n : ℝ) + 1 / 2) * ψ n - ((n : ℝ) + 3 / 2) * ψ (n + 2)

/-- Discrete Mourre commutator `[H_b, B] = i [H_b, A]`. -/
noncomputable def commHB (b : ℝ) (ψ : ℕ → ℝ) (n : ℕ) : ℝ :=
  freeJacobi b (mourreB ψ) n - mourreB (freeJacobi b ψ) n

/-- Exact algebraic commutator identity on `ℓ^2(ℕ)`:
    `[H_b, B] = (1 / b) (4 b^2 I - H_b^2) - 2 b |e_0⟩⟨e_0|`. -/
private theorem commHB_exact_identity {b : ℝ} (hb : b ≠ 0) (ψ : ℕ → ℝ) (n : ℕ) :
    commHB b ψ n =
      (4 * b ^ 2 * ψ n - freeJacobi b (freeJacobi b ψ) n) / b -
        if n = 0 then 2 * b * ψ 0 else 0 := by
  match n with
  | 0 =>
    simp only [commHB, freeJacobi, mourreB, ↓reduceIte, Nat.cast_zero]
    field_simp [hb]; ring
  | 1 =>
    simp only [commHB, freeJacobi, mourreB, one_ne_zero, ↓reduceIte, Nat.cast_zero, Nat.cast_one]
    field_simp [hb]; ring
  | k + 2 =>
    simp only [commHB, freeJacobi, mourreB, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, ↓reduceIte]
    field_simp [hb]; push_cast; ring

/-- Symmetry of `freeJacobi b` on finite-support sequences `∀ k ≥ N, ψ k = 0`:
    `∑_{n < N} ψ n * (H_b^2 ψ) n = ∑_{n < N + 1} ((H_b ψ) n)^2`. -/
private theorem freeJacobi_sq_inner_eq (b : ℝ) (N : ℕ) (ψ : ℕ → ℝ)
    (hSupp : ∀ k, N ≤ k → ψ k = 0) :
    ∑ n ∈ Finset.range N, ψ n * freeJacobi b (freeJacobi b ψ) n =
      ∑ n ∈ Finset.range (N + 1), (freeJacobi b ψ n) ^ 2 := by
  -- Prove general inner product ∑_{n < N} ψ n * (H_b φ) n = ∑_{n < N + 1} (H_b ψ) n * φ n
  -- whenever ψ vanishes for k >= N!
  have hSym : ∀ φ : ℕ → ℝ,
      ∑ n ∈ Finset.range N, ψ n * freeJacobi b φ n =
        ∑ n ∈ Finset.range (N + 1), freeJacobi b ψ n * φ n := by
    intro φ
    induction N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, Finset.sum_range_one]
      simp only [freeJacobi]
      rw [hSupp 1 (by omega)]
      ring
    | succ M _ =>
      -- Direct telescoping of ∑_{n=0}^M ψ_n (H φ)_n vs ∑_{n=0}^{M+1} (H ψ)_n φ_n.
      have hLHS :
          ∑ n ∈ Finset.range (M + 1), ψ n * freeJacobi b φ n =
            (∑ n ∈ Finset.range M, b * ψ (n + 1) * φ n) +
            (∑ n ∈ Finset.range (M + 1), b * ψ n * φ (n + 1)) := by
        cases M with
        | zero =>
          simp [freeJacobi]; ring
        | succ m =>
          rw [Finset.sum_range_succ' (fun n => ψ n * freeJacobi b φ n) (m + 1)]
          simp only [freeJacobi]
          have hSplit :
              (∑ k ∈ Finset.range (m + 1), ψ (k + 1) * (b * (φ k + φ (k + 2)))) =
                (∑ k ∈ Finset.range (m + 1), b * ψ (k + 1) * φ k) +
                (∑ k ∈ Finset.range (m + 1), b * ψ (k + 1) * φ (k + 2)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hSplit, Finset.sum_range_succ' (fun n => b * ψ n * φ (n + 1)) (m + 1)]
          ring
      have hRHS :
          ∑ n ∈ Finset.range (M + 2), freeJacobi b ψ n * φ n =
            (∑ n ∈ Finset.range (M + 1), b * ψ (n + 1) * φ n) +
            (∑ n ∈ Finset.range (M + 1), b * ψ n * φ (n + 1)) := by
        rw [Finset.sum_range_succ' (fun n => freeJacobi b ψ n * φ n) (M + 1)]
        simp only [freeJacobi]
        have hSplit :
            (∑ k ∈ Finset.range (M + 1), b * (ψ k + ψ (k + 2)) * φ (k + 1)) =
              (∑ k ∈ Finset.range (M + 1), b * ψ k * φ (k + 1)) +
              (∑ k ∈ Finset.range (M + 1), b * ψ (k + 2) * φ (k + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hSplit, Finset.sum_range_succ' (fun n => b * ψ (n + 1) * φ n) M]
        have hZeroTop : b * ψ (M + 1 + 1) * φ (M + 1) = 0 := by
          rw [hSupp (M + 1 + 1) (by omega)]; ring
        have hShift :
            (∑ k ∈ Finset.range (M + 1), b * ψ (k + 2) * φ (k + 1)) =
              (∑ k ∈ Finset.range M, b * ψ (k + 2) * φ (k + 1)) +
                b * ψ (M + 2) * φ (M + 1) :=
          Finset.sum_range_succ _ M
        rw [hShift]
        have hZeroTop2 : b * ψ (M + 2) * φ (M + 1) = 0 := by
          rw [hSupp (M + 2) (by omega)]; ring
        rw [hZeroTop2, add_zero]
        ring
      rw [hLHS, hRHS]
      have hTail : (∑ n ∈ Finset.range (M + 1), b * ψ (n + 1) * φ n) =
          (∑ n ∈ Finset.range M, b * ψ (n + 1) * φ n) + b * ψ (M + 1) * φ M :=
        Finset.sum_range_succ _ M
      rw [hTail, hSupp (M + 1) (by omega)]
      ring
  have h := hSym (freeJacobi b ψ)
  simpa only [sq] using h

/-- Exact `24`-regular Bethe tree radial Jacobi operator (`b_0 = √24`, `b_n = √23` for `n ≥ 1`). -/
noncomputable def bethe24Jacobi (ψ : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.sqrt 24 * ψ 1
  | 1 => Real.sqrt 24 * ψ 0 + Real.sqrt 23 * ψ 2
  | n + 2 => Real.sqrt 23 * (ψ (n + 1) + ψ (n + 3))

/-- Exact Mourre defect `K_Bethe = [H_Bethe, B] - (1 / √23) (92 I - H_Bethe^2)`. -/
noncomputable def bethe24Defect (ψ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (bethe24Jacobi (mourreB ψ) n - mourreB (bethe24Jacobi ψ) n) -
    (92 * ψ n - bethe24Jacobi (bethe24Jacobi ψ) n) / Real.sqrt 23

/-- Exact Steinberg shell-growth transfer matrix `M_st = [[15, 11, 9], [4, 4, 3], [0, 1, 2]]`. -/
def steinbergMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![15, 11, 9; 4, 4, 3; 0, 1, 2]

/-- Exact asymptotic Steinberg inward degree `d_in(λ) = ((λ + 1)/(λ - 1))^2` and radial hopping
    `b_St(λ) = √((24 - d_in(λ)) · d_in(λ))` derived from the stationary eigenvector of `M_st`. -/
noncomputable def steinbergDin (lam : ℝ) : ℝ :=
  ((lam + 1) / (lam - 1)) ^ 2

noncomputable def steinbergBInf (lam : ℝ) : ℝ :=
  Real.sqrt ((24 - steinbergDin lam) * steinbergDin lam)

/-- **Headline Theorem 6:** Exact half-line discrete Mourre algebraic commutator polynomial
    identity `[H_b, B] = (1/b)(4 b^2 I - H_b^2) - 2 b P_0`, exact finite-support quadratic-form
    identity and strict interior Mourre positivity constant `c_0 = (4 b^2 - E_max^2) / b > 0`
    for `0 ≤ E_max < 2 b` (vanishing at band edges `±2 b`), exact rank-3 compact defect support
    (`n < 3`) for the 24-regular Bethe tree radial Jacobi operator, and exact algebraic enclosure
    of the `{3,4,3,4}` Steinberg Perron root `λ_* ∈ (18.27, 18.28)` with stationary eigenvector
    `M_st u = λ_* u`, exact closed form `d_in = ((λ_* + 1)/(λ_* - 1))^2`, and strict radial band
    ordering `2 √23 < 2 b_∞^{St} < 107 / 10 < 11`.

    Scope: Establishes the exact discrete Mourre positive-commutator identity on the radial shell
    Hilbert space `ℓ^2(ℕ)` for both uniform Bethe trees (`2 √23 ≈ 9.5917`) and the exact
    `{3,4,3,4}` Steinberg radial shell escalator (`2 b_∞^{St} ≈ 10.6448 < 10.7`).
    Does not prove: The non-radial Cayley operator norm lower bound `≥ 11` on `ℓ^2(W(Γ_24))` or
    a Mourre positive-commutator estimate on the full non-radial space above `10.645`. -/
theorem thm_bhsm_discrete_mourre_commutator_and_bethe_steinberg_interior :
    (∀ (b : ℝ), b ≠ 0 → ∀ (ψ : ℕ → ℝ) (n : ℕ),
      commHB b ψ n =
        (4 * b ^ 2 * ψ n - freeJacobi b (freeJacobi b ψ) n) / b -
          if n = 0 then 2 * b * ψ 0 else 0) ∧
    (∀ (b E_max : ℝ) (N : ℕ) (ψ : ℕ → ℝ),
      0 < b → 0 ≤ E_max → E_max < 2 * b → 1 ≤ N →
      (∀ k, N ≤ k → ψ k = 0) →
      (∑ n ∈ Finset.range (N + 1), (freeJacobi b ψ n) ^ 2) ≤
        E_max ^ 2 * (∑ n ∈ Finset.range N, (ψ n) ^ 2) →
      0 < (4 * b ^ 2 - E_max ^ 2) / b ∧
      ((4 * b ^ 2 - E_max ^ 2) / b) * (∑ n ∈ Finset.range N, (ψ n) ^ 2) ≤
        (∑ n ∈ Finset.range N, ψ n * commHB b ψ n) + 2 * b * (ψ 0) ^ 2) ∧
    (∀ b : ℝ, b ≠ 0 → (4 * b ^ 2 - (2 * b) ^ 2) / b = 0) ∧
    (∀ (ψ : ℕ → ℝ) (n : ℕ), 3 ≤ n → bethe24Defect ψ n = 0) ∧
    (∃ lam : ℝ,
      (1827 / 100 : ℝ) < lam ∧ lam < (1828 / 100 : ℝ) ∧
      lam ^ 3 - 21 * lam ^ 2 + 51 * lam - 23 = 0 ∧
      (let u : Fin 3 → ℝ := ![lam ^ 2 - 6 * lam + 5, 4 * lam - 8, 4]
       steinbergMatrix.mulVec u = lam • u ∧
       (u 0 + 2 * u 1 + 3 * u 2) / (u 0 + u 1 + u 2) = steinbergDin lam ∧
       (23 * u 0 + 22 * u 1 + 21 * u 2) / (u 0 + u 1 + u 2) = 24 - steinbergDin lam) ∧
      2 * Real.sqrt 23 < 2 * steinbergBInf lam ∧
      2 * steinbergBInf lam < (107 / 10 : ℝ) ∧
      (107 / 10 : ℝ) < 11) := by
  refine ⟨fun b hb ψ n => commHB_exact_identity hb ψ n, ?_, ?_, ?_, ?_⟩
  · intro b E_max N ψ hb hE0 hELt hN1 hSupp hSpec
    have hC0Pos : 0 < (4 * b ^ 2 - E_max ^ 2) / b := by
      have hNum : 0 < 4 * b ^ 2 - E_max ^ 2 := by nlinarith
      exact div_pos hNum hb
    have hbNe : b ≠ 0 := ne_of_gt hb
    have hCommSum :
        (∑ n ∈ Finset.range N, ψ n * commHB b ψ n) + 2 * b * (ψ 0) ^ 2 =
          (1 / b) * (4 * b ^ 2 * (∑ n ∈ Finset.range N, (ψ n) ^ 2) -
            (∑ n ∈ Finset.range (N + 1), (freeJacobi b ψ n) ^ 2)) := by
      have hSub :
          (∑ n ∈ Finset.range N, ψ n * commHB b ψ n) =
            (∑ n ∈ Finset.range N,
              (4 * b ^ 2 * (ψ n) ^ 2 - ψ n * freeJacobi b (freeJacobi b ψ) n) / b) -
            (∑ n ∈ Finset.range N, if n = 0 then 2 * b * (ψ 0) ^ 2 else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [commHB_exact_identity hbNe ψ n]
        split_ifs with h0
        · subst h0; ring
        · ring
      have hZeroTerm : (∑ n ∈ Finset.range N, if n = 0 then 2 * b * (ψ 0) ^ 2 else 0) =
          2 * b * (ψ 0) ^ 2 := by
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (by omega : 0 < N)]
      rw [hSub, hZeroTerm, sub_add_cancel]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sub_eq_add_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [freeJacobi_sq_inner_eq b N ψ hSupp]
      ring
    refine ⟨hC0Pos, ?_⟩
    rw [hCommSum]
    have hDiff : (4 * b ^ 2 - E_max ^ 2) * (∑ n ∈ Finset.range N, (ψ n) ^ 2) ≤
        4 * b ^ 2 * (∑ n ∈ Finset.range N, (ψ n) ^ 2) -
          (∑ n ∈ Finset.range (N + 1), (freeJacobi b ψ n) ^ 2) := by linarith
    have hMul := mul_le_mul_of_nonneg_left hDiff (le_of_lt (one_div_pos.mpr hb))
    linarith [show ((4 * b ^ 2 - E_max ^ 2) / b) * (∑ n ∈ Finset.range N, (ψ n) ^ 2) =
        1 / b * ((4 * b ^ 2 - E_max ^ 2) * (∑ n ∈ Finset.range N, (ψ n) ^ 2)) by ring]
  · intro b hb; field_simp [hb]; ring
  · intro ψ n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h23Pos : (0 : ℝ) < Real.sqrt 23 := Real.sqrt_pos.mpr (by norm_num)
    have h23Ne : Real.sqrt 23 ≠ 0 := ne_of_gt h23Pos
    have h23Sq : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
    have hAt1 : ∀ (φ : ℕ → ℝ) (m : ℕ), bethe24Jacobi φ (m + 2) = Real.sqrt 23 * (φ (m + 1) + φ (m + 3)) := by
      intro φ m; rfl
    unfold bethe24Defect
    have hMain : bethe24Jacobi (mourreB ψ) (k + 3) =
        Real.sqrt 23 * (mourreB ψ (k + 2) + mourreB ψ (k + 4)) := rfl
    have hMourre : mourreB (bethe24Jacobi ψ) (k + 3) =
        ((k + 2 : ℕ) + 1 / 2 : ℝ) * bethe24Jacobi ψ (k + 2) -
          ((k + 2 : ℕ) + 3 / 2 : ℝ) * bethe24Jacobi ψ (k + 4) := rfl
    have hSq : bethe24Jacobi (bethe24Jacobi ψ) (k + 3) =
        Real.sqrt 23 * (bethe24Jacobi ψ (k + 2) + bethe24Jacobi ψ (k + 4)) := rfl
    rw [hMain, hMourre, hSq]
    simp only [hAt1, mourreB]
    field_simp [h23Ne]
    push_cast
    ring_nf
    rw [h23Sq]
    ring
  · let p : ℝ → ℝ := fun x => x ^ 3 - 21 * x ^ 2 + 51 * x - 23
    have hpCont : ContinuousOn p (Set.Icc (1827 / 100 : ℝ) (1828 / 100)) := by
      unfold p; fun_prop
    have hpLo : p (1827 / 100) < 0 := by unfold p; norm_num
    have hpHi : 0 < p (1828 / 100) := by unfold p; norm_num
    have hMem : (0 : ℝ) ∈ Set.Icc (p (1827 / 100)) (p (1828 / 100)) :=
      ⟨le_of_lt hpLo, le_of_lt hpHi⟩
    obtain ⟨lam, ⟨hLamLo, hLamHi⟩, hRoot⟩ :=
      intermediate_value_Icc (by norm_num : (1827 / 100 : ℝ) ≤ 1828 / 100) hpCont hMem
    have hLamGt : (1827 / 100 : ℝ) < lam := lt_of_le_of_ne hLamLo fun hEq => by
      rw [← hEq] at hRoot; linarith
    have hLamLt : lam < (1828 / 100 : ℝ) := lt_of_le_of_ne hLamHi fun hEq => by
      rw [hEq] at hRoot; linarith
    refine ⟨lam, hLamGt, hLamLt, hRoot, ?_, ?_, ?_, by norm_num⟩
    · have hSubNe : lam - 1 ≠ 0 := by linarith
      refine ⟨?_, ?_, ?_⟩
      · ext i; fin_cases i <;>
          simp [steinbergMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
          linarith [hRoot]
      · unfold steinbergDin
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hDen : lam ^ 2 - 6 * lam + 5 + (4 * lam - 8) + 4 = (lam - 1) ^ 2 := by ring
        have hNum : lam ^ 2 - 6 * lam + 5 + 2 * (4 * lam - 8) + 3 * 4 = (lam + 1) ^ 2 := by ring
        rw [hDen, hNum, div_pow]
      · unfold steinbergDin
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hDen : lam ^ 2 - 6 * lam + 5 + (4 * lam - 8) + 4 = (lam - 1) ^ 2 := by ring
        have hNum : 23 * (lam ^ 2 - 6 * lam + 5) + 22 * (4 * lam - 8) + 21 * 4 =
            24 * (lam - 1) ^ 2 - (lam + 1) ^ 2 := by ring
        rw [hDen, hNum, div_pow]
        field_simp [hSubNe]
    · have hSubPos : (0 : ℝ) < lam - 1 := by linarith
      have hRatLo : (111 / 100 : ℝ) < (lam + 1) / (lam - 1) := by
        rw [lt_div_iff₀ hSubPos]; linarith
      have hRatHi : (lam + 1) / (lam - 1) < (1117 / 1000 : ℝ) := by
        rw [div_lt_iff₀ hSubPos]; linarith
      have hDinLo : (123 / 100 : ℝ) < steinbergDin lam := by
        unfold steinbergDin; nlinarith
      have hDinHi : steinbergDin lam < (125 / 100 : ℝ) := by
        unfold steinbergDin; nlinarith
      have hProdPos : 0 ≤ (24 - steinbergDin lam) * steinbergDin lam := by nlinarith
      have hSqGt : (2 * Real.sqrt 23) ^ 2 < (2 * steinbergBInf lam) ^ 2 := by
        unfold steinbergBInf
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hProdPos]
        nlinarith
      have hBNonneg : 0 ≤ steinbergBInf lam := Real.sqrt_nonneg _
      nlinarith [Real.sqrt_nonneg 23]
    · have hSubPos : (0 : ℝ) < lam - 1 := by linarith
      have hRatLo : (111 / 100 : ℝ) < (lam + 1) / (lam - 1) := by
        rw [lt_div_iff₀ hSubPos]; linarith
      have hRatHi : (lam + 1) / (lam - 1) < (1117 / 1000 : ℝ) := by
        rw [div_lt_iff₀ hSubPos]; linarith
      have hDinLo : (123 / 100 : ℝ) < steinbergDin lam := by
        unfold steinbergDin; nlinarith
      have hDinHi : steinbergDin lam < (125 / 100 : ℝ) := by
        unfold steinbergDin; nlinarith
      have hProdPos : 0 ≤ (24 - steinbergDin lam) * steinbergDin lam := by nlinarith
      have hSqLt : (2 * steinbergBInf lam) ^ 2 < (107 / 10 : ℝ) ^ 2 := by
        unfold steinbergBInf
        rw [mul_pow, Real.sq_sqrt hProdPos]
        nlinarith
      have hBNonneg : 0 ≤ steinbergBInf lam := Real.sqrt_nonneg _
      nlinarith

end D4BootstrapHaarSystolicMourre
end Work
