module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Order.Basic
public import Work.SpectralMourreDispersiveAndKnabeGapTransfer

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Abelian `SO(4)` Loop-Holonomy Bianchi Closure, Cheeger-Müller-Schrader Curvature Convergence, 4D Linearized Pauli-Fierz Gravitons, and `D₄` Spin-2 `O(a⁴)` Isotropy

Scope: Four self-contained mathematical-physics theorems targeting continuum 4D Regge calculus and
linearized spin-2 gravity from first principles:
1. `thm_nonabelian_so4_loop_holonomy_bianchi_identity_and_bch_cancellation`: Over
   `Matrix (Fin 4) (Fin 4) ℝ` equipped with the Frobenius norm, proves that every skew-symmetric
   generator `B ∈ 𝔰𝔬(4)` exponentiates into `Matrix.specialOrthogonalGroup (Fin 4) ℝ` with
   `B.trace = 0` and `(so4Exp B).det = Real.exp B.trace = 1`, proves exact first-order and
   second-order Baker-Campbell-Hausdorff ordered-product remainder bounds without `NormOneClass`,
   derives the unconditional discrete non-Abelian Bianchi bound
   `‖∑ B_k‖ ≤ (∑ ‖B_k‖)² exp(∑ ‖B_k‖)` under exact loop closure `∏ exp(B_k) = 1`, proves exact
   first-order cancellation `∑ B_k = 0` and second-order BCH commutator balance
   `∑ D_k + (1 / 2) ∑_{i < j} [B_i, B_j] = 0` for small-curvature loop families, and exhibits an
   explicit non-commuting 3-hinge `SO(4)` closed triangle witness with `[B₁, B₂] ≠ 0` and
   `B₁ + B₂ + B₃ ≠ 0`.
2. `thm_cheeger_muller_schrader_geodesic_curvature_measure_convergence`: Proves exact 2D
   geodesic equilateral-triangle deficit expansions (`O(K² h⁴)` per vertex, `O(K² Ω h²)` global
   Riemann-sum error, and `Filter.Tendsto` as `h → 0⁺`) across the spherical Gauss-Bonnet excess
   on `S²(K)`, the flat geodesic-chord Regge vertex star on `S²(K)`, and the hyperbolic
   Gauss-Bonnet deficit on `H²(-K)`; proves global 4D Cheeger-Müller-Schrader Regge action
   convergence `∑ A_h ε_h → (1 / 2) R_total` at exact rate `O(h²)` (and `O(h) + O(h²)` for
   `L`-Lipschitz point-sampled scalar curvature) on fat 4D cell decompositions; and instantiates
   the 4D convergence unconditionally on the curved product manifold `S²(K₁) × S²(K₂)`
   (`R = 2 (K₁ + K₂)`) with zero free hypotheses.
3. `thm_4d_linearized_pauli_fierz_lichnerowicz_two_tt_graviton_polarizations`: Over 4D Minkowski
   momentum space `η = diag(-1, 1, 1, 1)`, defines symmetric perturbations `Sym4`, trace `hTr`,
   trace-reversed perturbation `hBar`, de Donder gauge functional `deDonder`, and linearized
   Einstein tensor `G_lin`, proving exact linearized diffeomorphism invariance, exact contracted
   Bianchi identity, exact harmonic-gauge wave reduction, exact `Module.finrank ℝ = 2` for the
   physical transverse-traceless (`TT`) graviton subspace `{h_+, h_×}` on null wavevectors
   `k = (ω, 0, 0, ω)` (`ω ≠ 0`), strictly positive kinetic energy `2 (c_+² + c_×²) > 0` (zero
   ghosts), and exact `Module.finrank ℝ = 4` for the null pure-gauge subspace orthogonal to `TT`.
4. `thm_d4_discrete_graviton_o_h4_isotropy_and_z4_anisotropy_obstruction`: Lifts the exact scalar
   `D₄` spherical 5-design Fourier isotropy onto the 2-polarization `TT` spin-2 graviton wave
   operator, proving uniform `O(a⁴)` Frobenius agreement with the isotropic Lichnerowicz operator
   and equal-norm directional isotropy bound `(a⁴ / 90) ‖k‖⁶ √(2 (c_+² + c_×²))`, while proving
   an explicit `ℤ⁴` directional splitting `((16 / a²) sin⁴(a / 4)) √(2 (c_+² + c_×²)) > 0`
   bounded below by `(a² / π⁴) √(2 (c_+² + c_×²))` on `(0, 2π]`.

Does not prove: General smooth curved 4D Riemannian manifold triangulation existence (Cheeger-
Müller-Schrader geodesic-triangulation construction on arbitrary variable-curvature 4-manifolds),
full nonlinear Einstein-Hilbert Γ-convergence or non-perturbative quantum Regge path-integral
measure convergence, interacting graviton scattering beyond linearized Pauli-Fierz theory, or
`O(a⁶)` anisotropy on `D₄`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace ReggeCurvatureContinuumLimitAndNonAbelianBianchi

open Filter Set Topology Matrix
open scoped BigOperators Nat Matrix Matrix.Norms.Frobenius
open Work.SpectralMourreDispersiveAndKnabeGapTransfer

/-! ## Section 1: Non-Abelian `SO(4)` Loop Holonomy, Matrix Exponential, and BCH Bianchi Closure -/

/-- The Lie algebra `𝔰𝔬(4)` of real skew-symmetric `4 × 4` matrices (`Bᵀ = -B`). -/
def so4Lie : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {B : Matrix (Fin 4) (Fin 4) ℝ | Bᵀ = -B}

/-- Matrix exponential `so4Exp B = NormedSpace.exp B` on `Matrix (Fin 4) (Fin 4) ℝ`
equipped with the Frobenius normed algebra structure. -/
def so4Exp (B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  NormedSpace.exp B

/-- Matrix commutator `[A, B] = A * B - B * A` on `4 × 4` real matrices. -/
def matComm (A B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  A * B - B * A

/-- Ordered loop holonomy product `∏_{k=1}^m exp(B_k)` along a finite sequence of hinge
curvature generators. -/
def orderedHolonomy (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Bs.map so4Exp).prod

/-- Total Frobenius curvature norm `∑_{k=1}^m ‖B_k‖` along a finite sequence of hinge
curvature generators. -/
def normSum (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) : ℝ :=
  (Bs.map fun B => ‖B‖).sum

/-- Exact ordered pairwise commutator sum `∑_{i < j} [B_i, B_j]` governing the second-order
Baker-Campbell-Hausdorff curvature defect of an ordered holonomy product. -/
def orderedBchCommSum : List (Matrix (Fin 4) (Fin 4) ℝ) → Matrix (Fin 4) (Fin 4) ℝ
  | [] => 0
  | B :: rest => matComm B rest.sum + orderedBchCommSum rest

/-- Elementary `(0, 1)`-plane rotation generator in `𝔰𝔬(4)`. -/
def rotGen01 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Elementary `(1, 2)`-plane rotation generator in `𝔰𝔬(4)`. -/
def rotGen12 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, 1, 0;
     0, -1, 0, 0;
     0, 0, 0, 0]

/-- Elementary `(0, 2)`-plane rotation generator in `𝔰𝔬(4)`. -/
def rotGen02 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 0;
     -1, 0, 0, 0;
     0, 0, 0, 0]

/-- Explicit 3-hinge non-commuting `SO(4)` triangle loop generators `(B₁, B₂, B₃)` with
`exp(B₁) exp(B₂) exp(B₃) = 1`, `[B₁, B₂] ≠ 0`, and `B₁ + B₂ + B₃ ≠ 0`. -/
def witnessB1 : Matrix (Fin 4) (Fin 4) ℝ := (Real.pi / 2) • rotGen01

/-- Second hinge generator of the explicit 3-hinge non-commuting `SO(4)` triangle loop. -/
def witnessB2 : Matrix (Fin 4) (Fin 4) ℝ := (Real.pi / 2) • rotGen12

/-- Third hinge generator of the explicit 3-hinge non-commuting `SO(4)` triangle loop. -/
def witnessB3 : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 * Real.pi / (3 * Real.sqrt 3)) • (-(rotGen01 + rotGen12 + rotGen02))

private lemma real_exp_eq_tsum_inv (r : ℝ) :
    Real.exp r = ∑' n : ℕ, (n !⁻¹ : ℝ) * r ^ n := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun n => ?_
  simp [smul_eq_mul]

private lemma real_exp_summable_inv (r : ℝ) :
    Summable fun n : ℕ => (n !⁻¹ : ℝ) * r ^ n := by
  have h := NormedSpace.expSeries_summable' (𝕂 := ℝ) (𝔸 := ℝ) r
  simpa [smul_eq_mul] using h

private lemma inv_factorial_nonneg (n : ℕ) : (0 : ℝ) ≤ (n !⁻¹ : ℝ) :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

private lemma mat_norm_pow_succ_le (X : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ k : ℕ, ‖X ^ (k + 1)‖ ≤ ‖X‖ ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
      calc
        ‖X ^ (k + 2)‖ = ‖X ^ (k + 1) * X‖ := by rw [pow_succ]
        _ ≤ ‖X ^ (k + 1)‖ * ‖X‖ := norm_mul_le _ _
        _ ≤ ‖X‖ ^ (k + 1) * ‖X‖ :=
            mul_le_mul_of_nonneg_right (mat_norm_pow_succ_le X k) (norm_nonneg X)
        _ = ‖X‖ ^ (k + 2) := by ring

private lemma mat_norm_pow_mul_le (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ k : ℕ, ‖X ^ k * Y‖ ≤ ‖X‖ ^ k * ‖Y‖
  | 0 => by simp
  | k + 1 => by
      calc
        ‖X ^ (k + 1) * Y‖ = ‖X * (X ^ k * Y)‖ := by rw [pow_succ', mul_assoc]
        _ ≤ ‖X‖ * ‖X ^ k * Y‖ := norm_mul_le _ _
        _ ≤ ‖X‖ * (‖X‖ ^ k * ‖Y‖) :=
            mul_le_mul_of_nonneg_left (mat_norm_pow_mul_le X Y k) (norm_nonneg X)
        _ = ‖X‖ ^ (k + 1) * ‖Y‖ := by rw [pow_succ', mul_assoc]

private lemma so4Exp_eq_tsum (X : Matrix (Fin 4) (Fin 4) ℝ) :
    so4Exp X = ∑' n : ℕ, (n !⁻¹ : ℝ) • X ^ n :=
  congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix (Fin 4) (Fin 4) ℝ)) X

private lemma so4Exp_add_commute {X Y : Matrix (Fin 4) (Fin 4) ℝ} (h : Commute X Y) :
    so4Exp (X + Y) = so4Exp X * so4Exp Y := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_add_of_commute h

private lemma so4Exp_continuous : Continuous so4Exp := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous

private lemma so4Exp_transpose (B : Matrix (Fin 4) (Fin 4) ℝ) :
    so4Exp Bᵀ = (so4Exp B)ᵀ := by
  rw [so4Exp_eq_tsum, so4Exp_eq_tsum]
  let L : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := fun _ _ => Matrix.transpose_add _ _
        map_smul' := fun _ _ => Matrix.transpose_smul _ _ }
  have hsum : Summable (fun n : ℕ => (n !⁻¹ : ℝ) • B ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) B
  have hmap := L.map_tsum hsum
  change (∑' n : ℕ, (n !⁻¹ : ℝ) • Bᵀ ^ n) = L (∑' n : ℕ, (n !⁻¹ : ℝ) • B ^ n)
  rw [hmap]
  refine tsum_congr fun n => ?_
  change (n !⁻¹ : ℝ) • Bᵀ ^ n = ((n !⁻¹ : ℝ) • B ^ n)ᵀ
  rw [Matrix.transpose_smul, Matrix.transpose_pow]

private lemma trace_eq_zero_of_mem_so4Lie {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : B ∈ so4Lie) :
    B.trace = 0 := by
  have hdiag : ∀ i : Fin 4, B i i = 0 := by
    intro i
    have hi := congrFun (congrFun hB i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hi
    linarith
  simp [Matrix.trace, Matrix.diag, hdiag]

private lemma so4Exp_mem_orthogonalGroup {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : B ∈ so4Lie) :
    so4Exp B ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  rw [← so4Exp_transpose, hB, ← so4Exp_add_commute (Commute.refl B).neg_left, neg_add_cancel]
  exact NormedSpace.exp_zero

private lemma det_continuous_frobenius :
    Continuous (Matrix.det : Matrix (Fin 4) (Fin 4) ℝ → ℝ) := by
  have hEntry : ∀ i j : Fin 4, Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) := by
    intro i j
    let L : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact L.continuous_of_finiteDimensional
  have hEq : (Matrix.det : Matrix (Fin 4) (Fin 4) ℝ → ℝ) =
      fun M => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, M (σ i) i := by
    ext M
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  refine continuous_finsetSum _ fun σ _ => ?_
  refine continuous_const.mul ?_
  exact continuous_finsetProd _ fun i _ => hEntry (σ i) i

private lemma so4Exp_det_eq_one {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : B ∈ so4Lie) :
    (so4Exp B).det = 1 := by
  let f : ℝ → ℝ := fun t => (so4Exp (t • B)).det
  have hf_cont : Continuous f :=
    det_continuous_frobenius.comp (so4Exp_continuous.comp (continuous_id.smul continuous_const))
  have hf_sq : ∀ t : ℝ, (f t) ^ 2 = 1 := by
    intro t
    have ht : t • B ∈ so4Lie := by
      change (t • B)ᵀ = -(t • B)
      rw [Matrix.transpose_smul, hB, smul_neg]
    have horth : (so4Exp (t • B))ᵀ * so4Exp (t • B) = 1 := by
      simpa [Matrix.mem_orthogonalGroup_iff'] using so4Exp_mem_orthogonalGroup ht
    have hdet := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    change f t * f t = 1 at hdet
    linarith
  have hf0 : f 0 = 1 := by
    change (so4Exp ((0 : ℝ) • B)).det = 1
    simp [so4Exp, NormedSpace.exp_zero]
  have hf1_cases : f 1 = 1 ∨ f 1 = -1 := by
    have h1 := hf_sq 1
    have hfac : (f 1 - 1) * (f 1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith
  rcases hf1_cases with hpos | hneg
  · simpa [f] using hpos
  · exfalso
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by
      rw [hneg, hf0]
      constructor <;> norm_num
    obtain ⟨c, _, hfc⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn hzero_mem
    have hsq := hf_sq c
    rw [hfc] at hsq
    norm_num at hsq

private lemma so4Exp_mem_so4 {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : B ∈ so4Lie) :
    so4Exp B ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨so4Exp_mem_orthogonalGroup hB, so4Exp_det_eq_one hB⟩

/-- Exact shifted series `so4Exp X - 1 = ∑' n, ((n + 1)!⁻¹) • X ^ (n + 1)`. -/
private lemma so4Exp_sub_one_eq_tsum (X : Matrix (Fin 4) (Fin 4) ℝ) :
    so4Exp X - 1 = ∑' n : ℕ, (((n + 1)! : ℝ)⁻¹) • X ^ (n + 1) := by
  rw [so4Exp_eq_tsum]
  have hs : Summable fun n : ℕ => (n !⁻¹ : ℝ) • X ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) X
  rw [hs.tsum_eq_zero_add]
  simp

/-- Exact shifted series `so4Exp X - (1 + X) = ∑' n, ((n + 2)!⁻¹) • X ^ (n + 2)`. -/
private lemma so4Exp_sub_one_sub_eq_tsum (X : Matrix (Fin 4) (Fin 4) ℝ) :
    so4Exp X - (1 + X) = ∑' n : ℕ, (((n + 2)! : ℝ)⁻¹) • X ^ (n + 2) := by
  have h1 := so4Exp_sub_one_eq_tsum X
  have hs1 : Summable fun n : ℕ => (((n + 1)! : ℝ)⁻¹) • X ^ (n + 1) := by
    have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) X
    exact (summable_nat_add_iff 1).mpr hs
  rw [hs1.tsum_eq_zero_add] at h1
  have h0 : ((((0 + 1)! : ℝ)⁻¹) • X ^ (0 + 1)) = X := by simp
  rw [h0] at h1
  have h2 : so4Exp X - (1 + X) = (so4Exp X - 1) - X := by abel
  rw [h2, h1]
  simp only [add_sub_cancel_left]

/-- Exact shifted series `so4Exp X - (1 + X + (1/2) • X^2) = ∑' n, ((n + 3)!⁻¹) • X ^ (n + 3)`. -/
private lemma so4Exp_sub_quad_eq_tsum (X : Matrix (Fin 4) (Fin 4) ℝ) :
    so4Exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2) =
      ∑' n : ℕ, (((n + 3)! : ℝ)⁻¹) • X ^ (n + 3) := by
  have h2 := so4Exp_sub_one_sub_eq_tsum X
  have hs2 : Summable fun n : ℕ => (((n + 2)! : ℝ)⁻¹) • X ^ (n + 2) := by
    have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) X
    exact (summable_nat_add_iff 2).mpr hs
  rw [hs2.tsum_eq_zero_add] at h2
  have h0 : ((((0 + 2)! : ℝ)⁻¹) • X ^ (0 + 2)) = (1 / 2 : ℝ) • X ^ 2 := by
    norm_num
  rw [h0] at h2
  have h3 : so4Exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2) =
      (so4Exp X - (1 + X)) - (1 / 2 : ℝ) • X ^ 2 := by abel
  rw [h3, h2]
  simp only [add_sub_cancel_left]

private lemma real_exp_sub_one_eq_tsum (r : ℝ) :
    Real.exp r - 1 = ∑' n : ℕ, (((n + 1)! : ℝ)⁻¹) * r ^ (n + 1) := by
  rw [real_exp_eq_tsum_inv, (real_exp_summable_inv r).tsum_eq_zero_add]
  simp

private lemma real_exp_sub_one_sub_eq_tsum (r : ℝ) :
    Real.exp r - 1 - r = ∑' n : ℕ, (((n + 2)! : ℝ)⁻¹) * r ^ (n + 2) := by
  have h1 := real_exp_sub_one_eq_tsum r
  have hs1 : Summable fun n : ℕ => (((n + 1)! : ℝ)⁻¹) * r ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (real_exp_summable_inv r)
  rw [hs1.tsum_eq_zero_add] at h1
  have h0 : (((0 + 1)! : ℝ)⁻¹) * r ^ (0 + 1) = r := by simp
  rw [h0] at h1
  linarith

private lemma real_exp_sub_quad_eq_tsum (r : ℝ) :
    Real.exp r - 1 - r - r ^ 2 / 2 = ∑' n : ℕ, (((n + 3)! : ℝ)⁻¹) * r ^ (n + 3) := by
  have h2 := real_exp_sub_one_sub_eq_tsum r
  have hs2 : Summable fun n : ℕ => (((n + 2)! : ℝ)⁻¹) * r ^ (n + 2) :=
    (summable_nat_add_iff 2).mpr (real_exp_summable_inv r)
  rw [hs2.tsum_eq_zero_add] at h2
  have h0 : (((0 + 2)! : ℝ)⁻¹) * r ^ (0 + 2) = r ^ 2 / 2 := by
    norm_num
    ring
  rw [h0] at h2
  linarith

private lemma real_exp_sub_one_sub_le (r : ℝ) (hr : 0 ≤ r) :
    Real.exp r - 1 - r ≤ (1 / 2 : ℝ) * r ^ 2 * Real.exp r := by
  rw [real_exp_sub_one_sub_eq_tsum, real_exp_eq_tsum_inv]
  have hsL : Summable fun n : ℕ => (((n + 2)! : ℝ)⁻¹) * r ^ (n + 2) :=
    (summable_nat_add_iff 2).mpr (real_exp_summable_inv r)
  have hsR : Summable fun n : ℕ => ((1 / 2 : ℝ) * r ^ 2) * ((n !⁻¹ : ℝ) * r ^ n) :=
    (real_exp_summable_inv r).mul_left ((1 / 2 : ℝ) * r ^ 2)
  rw [← (real_exp_summable_inv r).tsum_mul_left]
  refine hsL.tsum_le_tsum (fun n => ?_) hsR
  have hfac : (2 : ℝ) * (n ! : ℝ) ≤ ((n + 2)! : ℝ) := by
    have hnat : 2 * n ! ≤ (n + 2)! := by
      have h1 : (n + 2)! = (n + 2) * ((n + 1) * n !) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
      rw [h1]
      have hpos : 2 ≤ (n + 2) * (n + 1) := by nlinarith
      calc
        2 * n ! ≤ ((n + 2) * (n + 1)) * n ! := Nat.mul_le_mul_right _ hpos
        _ = (n + 2) * ((n + 1) * n !) := by ring
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) * (n ! : ℝ) := by positivity
  have hinv : (((n + 2)! : ℝ)⁻¹) ≤ ((2 : ℝ) * (n ! : ℝ))⁻¹ :=
    inv_anti₀ hpos hfac
  have hpow : r ^ (n + 2) = r ^ 2 * r ^ n := by ring
  rw [hpow]
  have hstep : (((n + 2)! : ℝ)⁻¹) * (r ^ 2 * r ^ n) ≤ ((2 : ℝ) * (n ! : ℝ))⁻¹ * (r ^ 2 * r ^ n) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  have hEq : ((2 : ℝ) * (n ! : ℝ))⁻¹ * (r ^ 2 * r ^ n) =
      (1 / 2 : ℝ) * r ^ 2 * ((n !⁻¹ : ℝ) * r ^ n) := by
    rw [mul_inv]
    ring
  linarith

private lemma real_exp_sub_quad_le (r : ℝ) (hr : 0 ≤ r) :
    Real.exp r - 1 - r - r ^ 2 / 2 ≤ (1 / 6 : ℝ) * r ^ 3 * Real.exp r := by
  rw [real_exp_sub_quad_eq_tsum, real_exp_eq_tsum_inv]
  have hsL : Summable fun n : ℕ => (((n + 3)! : ℝ)⁻¹) * r ^ (n + 3) :=
    (summable_nat_add_iff 3).mpr (real_exp_summable_inv r)
  have hsR : Summable fun n : ℕ => ((1 / 6 : ℝ) * r ^ 3) * ((n !⁻¹ : ℝ) * r ^ n) :=
    (real_exp_summable_inv r).mul_left ((1 / 6 : ℝ) * r ^ 3)
  rw [← (real_exp_summable_inv r).tsum_mul_left]
  refine hsL.tsum_le_tsum (fun n => ?_) hsR
  have hfac : (6 : ℝ) * (n ! : ℝ) ≤ ((n + 3)! : ℝ) := by
    have hnat : 6 * n ! ≤ (n + 3)! := by
      have h1 : (n + 3)! = (n + 3) * ((n + 2) * ((n + 1) * n !)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      rw [h1]
      have hpos : 6 ≤ (n + 3) * (n + 2) * (n + 1) := by
        have h2 : 2 ≤ (n + 2) * (n + 1) := by nlinarith
        nlinarith
      calc
        6 * n ! ≤ ((n + 3) * (n + 2) * (n + 1)) * n ! := Nat.mul_le_mul_right _ hpos
        _ = (n + 3) * ((n + 2) * ((n + 1) * n !)) := by ring
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (6 : ℝ) * (n ! : ℝ) := by positivity
  have hinv : (((n + 3)! : ℝ)⁻¹) ≤ ((6 : ℝ) * (n ! : ℝ))⁻¹ :=
    inv_anti₀ hpos hfac
  have hpow : r ^ (n + 3) = r ^ 3 * r ^ n := by ring
  rw [hpow]
  have hstep : (((n + 3)! : ℝ)⁻¹) * (r ^ 3 * r ^ n) ≤ ((6 : ℝ) * (n ! : ℝ))⁻¹ * (r ^ 3 * r ^ n) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  have hEq : ((6 : ℝ) * (n ! : ℝ))⁻¹ * (r ^ 3 * r ^ n) =
      (1 / 6 : ℝ) * r ^ 3 * ((n !⁻¹ : ℝ) * r ^ n) := by
    rw [mul_inv]
    ring
  linarith

private lemma norm_so4Exp_mul_le (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖so4Exp X * Y‖ ≤ Real.exp ‖X‖ * ‖Y‖ := by
  have hbound : ∀ n : ℕ, ‖((n !⁻¹ : ℝ) • X ^ n) * Y‖ ≤ (n !⁻¹ : ℝ) * ‖X‖ ^ n * ‖Y‖ := by
    intro n
    rw [smul_mul_assoc, norm_smul, Real.norm_of_nonneg (inv_factorial_nonneg n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mat_norm_pow_mul_le X Y n) (inv_factorial_nonneg n)
  have hmaj : Summable fun n : ℕ => (n !⁻¹ : ℝ) * ‖X‖ ^ n * ‖Y‖ :=
    (real_exp_summable_inv ‖X‖).mul_right ‖Y‖
  have hns : Summable fun n : ℕ => ‖((n !⁻¹ : ℝ) • X ^ n) * Y‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hmaj
  have hrew : so4Exp X * Y = ∑' n : ℕ, ((n !⁻¹ : ℝ) • X ^ n) * Y := by
    have hs : Summable fun n : ℕ => (n !⁻¹ : ℝ) • X ^ n :=
      NormedSpace.expSeries_summable' (𝕂 := ℝ) X
    rw [so4Exp_eq_tsum, hs.tsum_mul_right Y]
  calc
    ‖so4Exp X * Y‖ = ‖∑' n : ℕ, ((n !⁻¹ : ℝ) • X ^ n) * Y‖ := by rw [hrew]
    _ ≤ ∑' n : ℕ, ‖((n !⁻¹ : ℝ) • X ^ n) * Y‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, (n !⁻¹ : ℝ) * ‖X‖ ^ n * ‖Y‖ := hns.tsum_le_tsum hbound hmaj
    _ = (∑' n : ℕ, (n !⁻¹ : ℝ) * ‖X‖ ^ n) * ‖Y‖ := (real_exp_summable_inv ‖X‖).tsum_mul_right ‖Y‖
    _ = Real.exp ‖X‖ * ‖Y‖ := by rw [real_exp_eq_tsum_inv]

private lemma norm_so4Exp_sub_one_mul_le (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖(so4Exp X - 1) * Y‖ ≤ (Real.exp ‖X‖ - 1) * ‖Y‖ := by
  have hs1 : Summable fun n : ℕ => (((n + 1)! : ℝ)⁻¹) • X ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (NormedSpace.expSeries_summable' (𝕂 := ℝ) X)
  have hbound : ∀ n : ℕ,
      ‖((((n + 1)! : ℝ)⁻¹) • X ^ (n + 1)) * Y‖ ≤ (((n + 1)! : ℝ)⁻¹) * ‖X‖ ^ (n + 1) * ‖Y‖ := by
    intro n
    rw [smul_mul_assoc, norm_smul, Real.norm_of_nonneg (inv_factorial_nonneg (n + 1)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mat_norm_pow_mul_le X Y (n + 1)) (inv_factorial_nonneg (n + 1))
  have hr1 : Summable fun n : ℕ => (((n + 1)! : ℝ)⁻¹) * ‖X‖ ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (real_exp_summable_inv ‖X‖)
  have hmaj : Summable fun n : ℕ => (((n + 1)! : ℝ)⁻¹) * ‖X‖ ^ (n + 1) * ‖Y‖ := hr1.mul_right ‖Y‖
  have hns : Summable fun n : ℕ => ‖((((n + 1)! : ℝ)⁻¹) • X ^ (n + 1)) * Y‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hmaj
  have hrew : (so4Exp X - 1) * Y = ∑' n : ℕ, ((((n + 1)! : ℝ)⁻¹) • X ^ (n + 1)) * Y := by
    rw [so4Exp_sub_one_eq_tsum, hs1.tsum_mul_right Y]
  calc
    ‖(so4Exp X - 1) * Y‖ = ‖∑' n : ℕ, ((((n + 1)! : ℝ)⁻¹) • X ^ (n + 1)) * Y‖ := by rw [hrew]
    _ ≤ ∑' n : ℕ, ‖((((n + 1)! : ℝ)⁻¹) • X ^ (n + 1)) * Y‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, (((n + 1)! : ℝ)⁻¹) * ‖X‖ ^ (n + 1) * ‖Y‖ := hns.tsum_le_tsum hbound hmaj
    _ = (∑' n : ℕ, (((n + 1)! : ℝ)⁻¹) * ‖X‖ ^ (n + 1)) * ‖Y‖ := hr1.tsum_mul_right ‖Y‖
    _ = (Real.exp ‖X‖ - 1) * ‖Y‖ := by rw [real_exp_sub_one_eq_tsum]

private lemma norm_so4Exp_sub_one_sub_mul_le (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖(so4Exp X - (1 + X)) * Y‖ ≤ (Real.exp ‖X‖ - 1 - ‖X‖) * ‖Y‖ := by
  have hs2 : Summable fun n : ℕ => (((n + 2)! : ℝ)⁻¹) • X ^ (n + 2) :=
    (summable_nat_add_iff 2).mpr (NormedSpace.expSeries_summable' (𝕂 := ℝ) X)
  have hbound : ∀ n : ℕ,
      ‖((((n + 2)! : ℝ)⁻¹) • X ^ (n + 2)) * Y‖ ≤ (((n + 2)! : ℝ)⁻¹) * ‖X‖ ^ (n + 2) * ‖Y‖ := by
    intro n
    rw [smul_mul_assoc, norm_smul, Real.norm_of_nonneg (inv_factorial_nonneg (n + 2)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mat_norm_pow_mul_le X Y (n + 2)) (inv_factorial_nonneg (n + 2))
  have hr2 : Summable fun n : ℕ => (((n + 2)! : ℝ)⁻¹) * ‖X‖ ^ (n + 2) :=
    (summable_nat_add_iff 2).mpr (real_exp_summable_inv ‖X‖)
  have hmaj : Summable fun n : ℕ => (((n + 2)! : ℝ)⁻¹) * ‖X‖ ^ (n + 2) * ‖Y‖ := hr2.mul_right ‖Y‖
  have hns : Summable fun n : ℕ => ‖((((n + 2)! : ℝ)⁻¹) • X ^ (n + 2)) * Y‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hmaj
  have hrew : (so4Exp X - (1 + X)) * Y = ∑' n : ℕ, ((((n + 2)! : ℝ)⁻¹) • X ^ (n + 2)) * Y := by
    rw [so4Exp_sub_one_sub_eq_tsum, hs2.tsum_mul_right Y]
  calc
    ‖(so4Exp X - (1 + X)) * Y‖ = ‖∑' n : ℕ, ((((n + 2)! : ℝ)⁻¹) • X ^ (n + 2)) * Y‖ := by rw [hrew]
    _ ≤ ∑' n : ℕ, ‖((((n + 2)! : ℝ)⁻¹) • X ^ (n + 2)) * Y‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, (((n + 2)! : ℝ)⁻¹) * ‖X‖ ^ (n + 2) * ‖Y‖ := hns.tsum_le_tsum hbound hmaj
    _ = (∑' n : ℕ, (((n + 2)! : ℝ)⁻¹) * ‖X‖ ^ (n + 2)) * ‖Y‖ := hr2.tsum_mul_right ‖Y‖
    _ = (Real.exp ‖X‖ - 1 - ‖X‖) * ‖Y‖ := by rw [real_exp_sub_one_sub_eq_tsum]

private lemma norm_so4Exp_sub_one_sub_le (X : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖so4Exp X - (1 + X)‖ ≤ Real.exp ‖X‖ - 1 - ‖X‖ := by
  have hbound : ∀ n : ℕ,
      ‖(((n + 2)! : ℝ)⁻¹) • X ^ (n + 2)‖ ≤ (((n + 2)! : ℝ)⁻¹) * ‖X‖ ^ (n + 2) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (inv_factorial_nonneg (n + 2))]
    exact mul_le_mul_of_nonneg_left (mat_norm_pow_succ_le X (n + 1)) (inv_factorial_nonneg (n + 2))
  have hr2 : Summable fun n : ℕ => (((n + 2)! : ℝ)⁻¹) * ‖X‖ ^ (n + 2) :=
    (summable_nat_add_iff 2).mpr (real_exp_summable_inv ‖X‖)
  have hns : Summable fun n : ℕ => ‖(((n + 2)! : ℝ)⁻¹) • X ^ (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hr2
  calc
    ‖so4Exp X - (1 + X)‖ = ‖∑' n : ℕ, (((n + 2)! : ℝ)⁻¹) • X ^ (n + 2)‖ := by
        rw [so4Exp_sub_one_sub_eq_tsum]
    _ ≤ ∑' n : ℕ, ‖(((n + 2)! : ℝ)⁻¹) • X ^ (n + 2)‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, (((n + 2)! : ℝ)⁻¹) * ‖X‖ ^ (n + 2) := hns.tsum_le_tsum hbound hr2
    _ = Real.exp ‖X‖ - 1 - ‖X‖ := (real_exp_sub_one_sub_eq_tsum ‖X‖).symm

private lemma norm_so4Exp_sub_quad_le (X : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖so4Exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)‖ ≤ Real.exp ‖X‖ - 1 - ‖X‖ - ‖X‖ ^ 2 / 2 := by
  have hbound : ∀ n : ℕ,
      ‖(((n + 3)! : ℝ)⁻¹) • X ^ (n + 3)‖ ≤ (((n + 3)! : ℝ)⁻¹) * ‖X‖ ^ (n + 3) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (inv_factorial_nonneg (n + 3))]
    exact mul_le_mul_of_nonneg_left (mat_norm_pow_succ_le X (n + 2)) (inv_factorial_nonneg (n + 3))
  have hr3 : Summable fun n : ℕ => (((n + 3)! : ℝ)⁻¹) * ‖X‖ ^ (n + 3) :=
    (summable_nat_add_iff 3).mpr (real_exp_summable_inv ‖X‖)
  have hns : Summable fun n : ℕ => ‖(((n + 3)! : ℝ)⁻¹) • X ^ (n + 3)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hr3
  calc
    ‖so4Exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)‖
        = ‖∑' n : ℕ, (((n + 3)! : ℝ)⁻¹) • X ^ (n + 3)‖ := by rw [so4Exp_sub_quad_eq_tsum]
    _ ≤ ∑' n : ℕ, ‖(((n + 3)! : ℝ)⁻¹) • X ^ (n + 3)‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, (((n + 3)! : ℝ)⁻¹) * ‖X‖ ^ (n + 3) := hns.tsum_le_tsum hbound hr3
    _ = Real.exp ‖X‖ - 1 - ‖X‖ - ‖X‖ ^ 2 / 2 := (real_exp_sub_quad_eq_tsum ‖X‖).symm

private lemma normSum_nonneg (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) : 0 ≤ normSum Bs := by
  induction Bs with
  | nil => simp [normSum]
  | cons B rest ih =>
      simp only [normSum, List.map_cons, List.sum_cons] at ih ⊢
      exact add_nonneg (norm_nonneg B) ih

private lemma norm_list_sum_le_normSum (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) :
    ‖Bs.sum‖ ≤ normSum Bs := by
  induction Bs with
  | nil => simp [normSum]
  | cons B rest ih =>
      simp only [normSum, List.map_cons, List.sum_cons] at ih ⊢
      exact le_trans (norm_add_le B rest.sum) (add_le_add le_rfl ih)

private lemma real_exp_sub_one_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ Real.exp r - 1 := by
  have := Real.add_one_le_exp r
  linarith

private lemma real_exp_sub_one_sub_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ Real.exp r - 1 - r := by
  rw [real_exp_sub_one_sub_eq_tsum]
  exact tsum_nonneg fun n => by positivity

private lemma orderedHolonomy_first_order_exact (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) :
    ‖orderedHolonomy Bs - (1 + Bs.sum)‖ ≤ Real.exp (normSum Bs) - 1 - normSum Bs := by
  induction Bs with
  | nil =>
      simp [orderedHolonomy, normSum]
  | cons B rest ih =>
      set P := orderedHolonomy rest
      set S := rest.sum
      set M := normSum rest
      set r := ‖B‖
      have hr : 0 ≤ r := norm_nonneg B
      have hM : 0 ≤ M := normSum_nonneg rest
      have hdecomp :
          orderedHolonomy (B :: rest) - (1 + (B :: rest).sum) =
            so4Exp B * (P - (1 + S)) + (so4Exp B - 1) * S + (so4Exp B - (1 + B)) := by
        simp only [orderedHolonomy, List.map_cons, List.prod_cons, List.sum_cons, P, S]
        simp only [mul_sub, sub_mul, mul_add, one_mul, mul_one]
        abel
      rw [hdecomp]
      have h1 : ‖so4Exp B * (P - (1 + S))‖ ≤ Real.exp r * (Real.exp M - 1 - M) :=
        le_trans (norm_so4Exp_mul_le B _)
          (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg r))
      have h2 : ‖(so4Exp B - 1) * S‖ ≤ (Real.exp r - 1) * M :=
        le_trans (norm_so4Exp_sub_one_mul_le B S)
          (mul_le_mul_of_nonneg_left (norm_list_sum_le_normSum rest)
            (real_exp_sub_one_nonneg r hr))
      have h3 : ‖so4Exp B - (1 + B)‖ ≤ Real.exp r - 1 - r := norm_so4Exp_sub_one_sub_le B
      have htri : ‖so4Exp B * (P - (1 + S)) + (so4Exp B - 1) * S + (so4Exp B - (1 + B))‖ ≤
          ‖so4Exp B * (P - (1 + S))‖ + ‖(so4Exp B - 1) * S‖ + ‖so4Exp B - (1 + B)‖ := by
        have ht1 := norm_add_le (so4Exp B * (P - (1 + S)) + (so4Exp B - 1) * S) (so4Exp B - (1 + B))
        have ht2 := norm_add_le (so4Exp B * (P - (1 + S))) ((so4Exp B - 1) * S)
        linarith
      have hMcons : normSum (B :: rest) = r + M := by
        simp [normSum, r, M]
      rw [hMcons, Real.exp_add]
      linarith

private lemma quad_bch_step_eq (B S C : Matrix (Fin 4) (Fin 4) ℝ) :
    (1 / 2 : ℝ) • ((B + S) ^ 2 + (matComm B S + C)) =
      (1 / 2 : ℝ) • B ^ 2 + B * S + (1 / 2 : ℝ) • (S ^ 2 + C) := by
  have hsq : (B + S) ^ 2 = B ^ 2 + B * S + S * B + S ^ 2 := by
    simp only [sq, add_mul, mul_add]
    abel
  rw [hsq]
  unfold matComm
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private lemma norm_half_quad_bch_le (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) :
    ‖(1 / 2 : ℝ) • (Bs.sum ^ 2 + orderedBchCommSum Bs)‖ ≤ (normSum Bs) ^ 2 / 2 := by
  induction Bs with
  | nil =>
      simp [orderedBchCommSum, normSum]
  | cons B rest ih =>
      simp only [List.sum_cons, orderedBchCommSum, normSum, List.map_cons] at ih ⊢
      rw [quad_bch_step_eq]
      have h1 : ‖(1 / 2 : ℝ) • B ^ 2‖ ≤ ‖B‖ ^ 2 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hsq : ‖B ^ 2‖ ≤ ‖B‖ ^ 2 := mat_norm_pow_succ_le B 1
        linarith
      have h2 : ‖B * rest.sum‖ ≤ ‖B‖ * normSum rest :=
        le_trans (norm_mul_le B rest.sum)
          (mul_le_mul_of_nonneg_left (norm_list_sum_le_normSum rest) (norm_nonneg B))
      have htri : ‖(1 / 2 : ℝ) • B ^ 2 + B * rest.sum + (1 / 2 : ℝ) • (rest.sum ^ 2 + orderedBchCommSum rest)‖ ≤
          ‖(1 / 2 : ℝ) • B ^ 2‖ + ‖B * rest.sum‖ + ‖(1 / 2 : ℝ) • (rest.sum ^ 2 + orderedBchCommSum rest)‖ := by
        have ht1 := norm_add_le ((1 / 2 : ℝ) • B ^ 2 + B * rest.sum)
          ((1 / 2 : ℝ) • (rest.sum ^ 2 + orderedBchCommSum rest))
        have ht2 := norm_add_le ((1 / 2 : ℝ) • B ^ 2) (B * rest.sum)
        linarith
      have hsum : (‖B‖ + (rest.map fun X => ‖X‖).sum) ^ 2 / 2 =
          ‖B‖ ^ 2 / 2 + ‖B‖ * normSum rest + (normSum rest) ^ 2 / 2 := by
        simp only [normSum]
        ring
      change ‖(1 / 2 : ℝ) • (rest.sum ^ 2 + orderedBchCommSum rest)‖ ≤ (normSum rest) ^ 2 / 2 at ih
      change ‖(1 / 2 : ℝ) • B ^ 2 + B * rest.sum +
            (1 / 2 : ℝ) • (rest.sum ^ 2 + orderedBchCommSum rest)‖ ≤
          (‖B‖ + normSum rest) ^ 2 / 2
      have hsum' : (‖B‖ + normSum rest) ^ 2 / 2 =
          ‖B‖ ^ 2 / 2 + ‖B‖ * normSum rest + (normSum rest) ^ 2 / 2 := by ring
      linarith

private lemma orderedHolonomy_second_order_exact (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) :
    ‖orderedHolonomy Bs - (1 + Bs.sum + (1 / 2 : ℝ) • (Bs.sum ^ 2 + orderedBchCommSum Bs))‖ ≤
      Real.exp (normSum Bs) - 1 - normSum Bs - (normSum Bs) ^ 2 / 2 := by
  induction Bs with
  | nil =>
      simp [orderedHolonomy, orderedBchCommSum, normSum]
  | cons B rest ih =>
      set P := orderedHolonomy rest
      set S := rest.sum
      set C := orderedBchCommSum rest
      set Q := (1 / 2 : ℝ) • (S ^ 2 + C)
      set M := normSum rest
      set r := ‖B‖
      have hr : 0 ≤ r := norm_nonneg B
      have hM : 0 ≤ M := normSum_nonneg rest
      have hdecomp :
          orderedHolonomy (B :: rest) -
              (1 + (B :: rest).sum +
                (1 / 2 : ℝ) • ((B :: rest).sum ^ 2 + orderedBchCommSum (B :: rest))) =
            so4Exp B * (P - (1 + S + Q)) +
              (so4Exp B - 1) * Q +
              (so4Exp B - (1 + B)) * S +
              (so4Exp B - (1 + B + (1 / 2 : ℝ) • B ^ 2)) := by
        simp only [orderedHolonomy, List.map_cons, List.prod_cons, List.sum_cons,
          orderedBchCommSum, P, S, C, Q]
        rw [quad_bch_step_eq B rest.sum (orderedBchCommSum rest)]
        simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one]
        abel
      rw [hdecomp]
      have h1 : ‖so4Exp B * (P - (1 + S + Q))‖ ≤
          Real.exp r * (Real.exp M - 1 - M - M ^ 2 / 2) :=
        le_trans (norm_so4Exp_mul_le B _)
          (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg r))
      have h2 : ‖(so4Exp B - 1) * Q‖ ≤ (Real.exp r - 1) * (M ^ 2 / 2) :=
        le_trans (norm_so4Exp_sub_one_mul_le B Q)
          (mul_le_mul_of_nonneg_left (norm_half_quad_bch_le rest)
            (real_exp_sub_one_nonneg r hr))
      have h3 : ‖(so4Exp B - (1 + B)) * S‖ ≤ (Real.exp r - 1 - r) * M :=
        le_trans (norm_so4Exp_sub_one_sub_mul_le B S)
          (mul_le_mul_of_nonneg_left (norm_list_sum_le_normSum rest)
            (real_exp_sub_one_sub_nonneg r hr))
      have h4 : ‖so4Exp B - (1 + B + (1 / 2 : ℝ) • B ^ 2)‖ ≤
          Real.exp r - 1 - r - r ^ 2 / 2 := norm_so4Exp_sub_quad_le B
      have htri :
          ‖so4Exp B * (P - (1 + S + Q)) + (so4Exp B - 1) * Q + (so4Exp B - (1 + B)) * S +
              (so4Exp B - (1 + B + (1 / 2 : ℝ) • B ^ 2))‖ ≤
            ‖so4Exp B * (P - (1 + S + Q))‖ + ‖(so4Exp B - 1) * Q‖ +
              ‖(so4Exp B - (1 + B)) * S‖ + ‖so4Exp B - (1 + B + (1 / 2 : ℝ) • B ^ 2)‖ := by
        have ht1 := norm_add_le
          (so4Exp B * (P - (1 + S + Q)) + (so4Exp B - 1) * Q + (so4Exp B - (1 + B)) * S)
          (so4Exp B - (1 + B + (1 / 2 : ℝ) • B ^ 2))
        have ht2 := norm_add_le
          (so4Exp B * (P - (1 + S + Q)) + (so4Exp B - 1) * Q)
          ((so4Exp B - (1 + B)) * S)
        have ht3 := norm_add_le (so4Exp B * (P - (1 + S + Q))) ((so4Exp B - 1) * Q)
        linarith
      have hMcons : normSum (B :: rest) = r + M := by
        simp [normSum, r, M]
      rw [hMcons, Real.exp_add]
      linarith

private lemma normSum_map_smul (ε : ℝ) (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) :
    normSum (Bs.map fun B => ε • B) = |ε| * normSum Bs := by
  induction Bs with
  | nil => simp [normSum]
  | cons B rest ih =>
      simp only [normSum, List.map_cons, List.sum_cons, norm_smul, Real.norm_eq_abs] at ih ⊢
      rw [ih]
      ring

private lemma list_sum_map_smul (ε : ℝ) (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) :
    (Bs.map fun B => ε • B).sum = ε • Bs.sum := by
  induction Bs with
  | nil => simp
  | cons B rest ih =>
      simp [List.map_cons, List.sum_cons, ih, smul_add]

private lemma norm_eq_zero_of_le_mul_small {x K δ : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hbound : ∀ ε : ℝ, 0 < ε → ε < δ → x ≤ K * ε) : x = 0 := by
  by_contra hne
  have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  let ε : ℝ := min (δ / 2) (x / (2 * (K + 1)))
  have hε_pos : 0 < ε := by
    refine lt_min (by linarith) ?_
    exact div_pos hpos (by linarith)
  have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le : ε ≤ x / (2 * (K + 1)) := min_le_right _ _
  have h1 := hbound ε hε_pos hε_lt
  have hK1 : (0 : ℝ) < 2 * (K + 1) := by linarith
  have h2 : K * ε ≤ K * (x / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hε_le hK
  have h3 : K * (x / (2 * (K + 1))) < x := by
    have hmul : K * x < (2 * (K + 1)) * x := by nlinarith
    calc
      K * (x / (2 * (K + 1))) = (K * x) / (2 * (K + 1)) := by ring
      _ < ((2 * (K + 1)) * x) / (2 * (K + 1)) := div_lt_div_of_pos_right hmul hK1
      _ = x := by field_simp [ne_of_gt hK1]
  linarith

private lemma list_sum_zipWith_linear_quad (ε : ℝ) :
    ∀ Bs Ds : List (Matrix (Fin 4) (Fin 4) ℝ), Bs.length = Ds.length →
      (List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds).sum =
        ε • Bs.sum + (ε ^ 2) • Ds.sum
  | [], [], _ => by simp
  | B :: Bs, D :: Ds, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [list_sum_zipWith_linear_quad ε Bs Ds hlen, smul_add, smul_add]
      abel
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

private lemma normSum_zipWith_linear_quad_le (ε : ℝ) :
    ∀ Bs Ds : List (Matrix (Fin 4) (Fin 4) ℝ), Bs.length = Ds.length →
      normSum (List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds) ≤
        |ε| * normSum Bs + ε ^ 2 * normSum Ds
  | [], [], _ => by simp [normSum]
  | B :: Bs, D :: Ds, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ih := normSum_zipWith_linear_quad_le ε Bs Ds hlen
      simp only [normSum, List.zipWith_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
      have hterm : ‖ε • B + (ε ^ 2) • D‖ ≤ |ε| * ‖B‖ + ε ^ 2 * ‖D‖ := by
        calc
          ‖ε • B + (ε ^ 2) • D‖ ≤ ‖ε • B‖ + ‖(ε ^ 2) • D‖ := norm_add_le _ _
          _ = |ε| * ‖B‖ + |ε ^ 2| * ‖D‖ := by simp [norm_smul, Real.norm_eq_abs]
          _ = |ε| * ‖B‖ + ε ^ 2 * ‖D‖ := by rw [abs_of_nonneg (sq_nonneg ε)]
      linarith
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

private lemma matComm_add_left (A₁ A₂ B : Matrix (Fin 4) (Fin 4) ℝ) :
    matComm (A₁ + A₂) B = matComm A₁ B + matComm A₂ B := by
  simp only [matComm, add_mul, mul_add]
  abel

private lemma matComm_add_right (A B₁ B₂ : Matrix (Fin 4) (Fin 4) ℝ) :
    matComm A (B₁ + B₂) = matComm A B₁ + matComm A B₂ := by
  simp only [matComm, add_mul, mul_add]
  abel

private lemma matComm_smul_left (c : ℝ) (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    matComm (c • A) B = c • matComm A B := by
  simp [matComm, smul_sub]

private lemma matComm_smul_right (c : ℝ) (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    matComm A (c • B) = c • matComm A B := by
  simp [matComm, smul_sub]

private lemma norm_matComm_le (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖matComm A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  unfold matComm
  calc
    ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le A B) (norm_mul_le B A)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

private lemma orderedBchCommSum_zipWith_diff_bound (ε : ℝ) :
    ∀ Bs Ds : List (Matrix (Fin 4) (Fin 4) ℝ), Bs.length = Ds.length →
      ‖orderedBchCommSum (List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds) -
          (ε ^ 2) • orderedBchCommSum Bs‖ ≤
        2 * |ε| ^ 3 * (normSum Bs * normSum Ds + normSum Ds * normSum Bs) +
          2 * ε ^ 4 * (normSum Ds) ^ 2
  | [], [], _ => by simp [orderedBchCommSum, normSum]
  | B :: Bs, D :: Ds, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ih := orderedBchCommSum_zipWith_diff_bound ε Bs Ds hlen
      simp only [List.zipWith_cons_cons, orderedBchCommSum]
      rw [list_sum_zipWith_linear_quad ε Bs Ds hlen]
      have hexpand :
          matComm (ε • B + (ε ^ 2) • D) (ε • Bs.sum + (ε ^ 2) • Ds.sum) =
            (ε ^ 2) • matComm B Bs.sum +
            (ε ^ 3) • (matComm B Ds.sum + matComm D Bs.sum) +
            (ε ^ 4) • matComm D Ds.sum := by
        rw [matComm_add_left, matComm_add_right, matComm_add_right]
        simp only [matComm_smul_left, matComm_smul_right, smul_smul, smul_add]
        have h2 : ε * ε = ε ^ 2 := by ring
        have h3a : ε * ε ^ 2 = ε ^ 3 := by ring
        have h3b : ε ^ 2 * ε = ε ^ 3 := by ring
        have h4 : ε ^ 2 * ε ^ 2 = ε ^ 4 := by ring
        rw [h2, h3a, h3b, h4]
        abel
      rw [hexpand]
      have hrew :
          ((ε ^ 2) • matComm B Bs.sum +
              (ε ^ 3) • (matComm B Ds.sum + matComm D Bs.sum) +
              (ε ^ 4) • matComm D Ds.sum +
              orderedBchCommSum (List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds)) -
            (ε ^ 2) • (matComm B Bs.sum + orderedBchCommSum Bs) =
          (ε ^ 3) • (matComm B Ds.sum + matComm D Bs.sum) +
            (ε ^ 4) • matComm D Ds.sum +
            (orderedBchCommSum (List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds) -
              (ε ^ 2) • orderedBchCommSum Bs) := by
        rw [smul_add (ε ^ 2)]
        abel
      rw [hrew]
      have htri :
          ‖(ε ^ 3) • (matComm B Ds.sum + matComm D Bs.sum) +
              (ε ^ 4) • matComm D Ds.sum +
              (orderedBchCommSum (List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds) -
                (ε ^ 2) • orderedBchCommSum Bs)‖ ≤
            ‖(ε ^ 3) • (matComm B Ds.sum + matComm D Bs.sum)‖ +
              ‖(ε ^ 4) • matComm D Ds.sum‖ +
              ‖orderedBchCommSum (List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds) -
                (ε ^ 2) • orderedBchCommSum Bs‖ := by
        have ht1 := norm_add_le
          ((ε ^ 3) • (matComm B Ds.sum + matComm D Bs.sum) + (ε ^ 4) • matComm D Ds.sum)
          (orderedBchCommSum (List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds) -
            (ε ^ 2) • orderedBchCommSum Bs)
        have ht2 := norm_add_le ((ε ^ 3) • (matComm B Ds.sum + matComm D Bs.sum))
          ((ε ^ 4) • matComm D Ds.sum)
        linarith
      have h3 : ‖(ε ^ 3) • (matComm B Ds.sum + matComm D Bs.sum)‖ ≤
          2 * |ε| ^ 3 * (‖B‖ * normSum Ds + ‖D‖ * normSum Bs) := by
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        have hcomm : ‖matComm B Ds.sum + matComm D Bs.sum‖ ≤
            2 * ‖B‖ * normSum Ds + 2 * ‖D‖ * normSum Bs := by
          calc
            ‖matComm B Ds.sum + matComm D Bs.sum‖
                ≤ ‖matComm B Ds.sum‖ + ‖matComm D Bs.sum‖ := norm_add_le _ _
            _ ≤ 2 * ‖B‖ * ‖Ds.sum‖ + 2 * ‖D‖ * ‖Bs.sum‖ :=
                add_le_add (norm_matComm_le _ _) (norm_matComm_le _ _)
            _ ≤ 2 * ‖B‖ * normSum Ds + 2 * ‖D‖ * normSum Bs :=
                add_le_add
                  (mul_le_mul_of_nonneg_left (norm_list_sum_le_normSum Ds) (by positivity))
                  (mul_le_mul_of_nonneg_left (norm_list_sum_le_normSum Bs) (by positivity))
        have hmul := mul_le_mul_of_nonneg_left hcomm (by positivity : 0 ≤ |ε| ^ 3)
        linarith
      have h4 : ‖(ε ^ 4) • matComm D Ds.sum‖ ≤ 2 * ε ^ 4 * (‖D‖ * normSum Ds) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ε ^ 4)]
        have hcomm : ‖matComm D Ds.sum‖ ≤ 2 * ‖D‖ * normSum Ds :=
          le_trans (norm_matComm_le D Ds.sum)
            (mul_le_mul_of_nonneg_left (norm_list_sum_le_normSum Ds) (by positivity))
        have hmul := mul_le_mul_of_nonneg_left hcomm (by positivity : 0 ≤ ε ^ 4)
        linarith
      have hM1 : normSum (B :: Bs) = ‖B‖ + normSum Bs := by simp [normSum]
      have hM2 : normSum (D :: Ds) = ‖D‖ + normSum Ds := by simp [normSum]
      rw [hM1, hM2]
      have hMB : 0 ≤ normSum Bs := normSum_nonneg Bs
      have hMD : 0 ≤ normSum Ds := normSum_nonneg Ds
      have hRhs :
          2 * |ε| ^ 3 * ((‖B‖ + normSum Bs) * (‖D‖ + normSum Ds) +
              (‖D‖ + normSum Ds) * (‖B‖ + normSum Bs)) +
            2 * ε ^ 4 * (‖D‖ + normSum Ds) ^ 2 =
          (2 * |ε| ^ 3 * (‖B‖ * normSum Ds + ‖D‖ * normSum Bs) +
            2 * |ε| ^ 3 * (normSum Bs * normSum Ds + normSum Ds * normSum Bs) +
            2 * ε ^ 4 * (‖D‖ * normSum Ds) +
            2 * ε ^ 4 * (normSum Ds) ^ 2) +
          (4 * |ε| ^ 3 * (‖B‖ * ‖D‖) + 2 * |ε| ^ 3 * (‖B‖ * normSum Ds + ‖D‖ * normSum Bs) +
            2 * ε ^ 4 * ‖D‖ ^ 2 + 2 * ε ^ 4 * (‖D‖ * normSum Ds)) := by ring
      have hExtra : 0 ≤ 4 * |ε| ^ 3 * (‖B‖ * ‖D‖) +
          2 * |ε| ^ 3 * (‖B‖ * normSum Ds + ‖D‖ * normSum Bs) +
          2 * ε ^ 4 * ‖D‖ ^ 2 + 2 * ε ^ 4 * (‖D‖ * normSum Ds) := by positivity
      linarith
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

private lemma exp_rodrigues_gen {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    {J : 𝓐} (hJ3 : J ^ 3 = -J) (θ : ℝ) :
    NormedSpace.exp (θ • J) = 1 + Real.sin θ • J + (1 - Real.cos θ) • J ^ 2 := by
  let F : ℝ → 𝓐 := fun t => 1 + Real.sin t • J + (1 - Real.cos t) • J ^ 2
  let G : ℝ → 𝓐 := fun t => NormedSpace.exp ((-t) • J) * F t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F t * J) t := by
    intro t
    have h1 : HasDerivAt (fun _ : ℝ => (1 : 𝓐)) 0 t := hasDerivAt_const t (1 : 𝓐)
    have h2 : HasDerivAt (fun s : ℝ => Real.sin s • J) (Real.cos t • J) t :=
      (Real.hasDerivAt_sin t).smul_const J
    have h3 : HasDerivAt (fun s : ℝ => (1 - Real.cos s) • J ^ 2) (Real.sin t • J ^ 2) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - Real.cos s) (Real.sin t) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cos t)
      exact hsub.smul_const (J ^ 2)
    have hsum := (h1.fun_add h2).fun_add h3
    have hEq : (0 : 𝓐) + Real.cos t • J + Real.sin t • J ^ 2 = F t * J := by
      dsimp only [F]
      rw [add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc]
      have hJ2 : J * J = J ^ 2 := (sq J).symm
      have hJ23 : J ^ 2 * J = -J := by
        rw [← pow_succ, hJ3]
      rw [hJ2, hJ23, smul_neg, zero_add, sub_smul, one_smul, neg_sub]
      abel
    rwa [hEq] at hsum
  have hE_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • J))
      (-(NormedSpace.exp ((-t) • J) * J)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) t := (hasDerivAt_id' t).neg
    have hexp : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • J))
        (NormedSpace.exp ((-t) • J) * J) (-t) := hasDerivAt_exp_smul_const J (-t)
    have hcomp := hexp.scomp t hlin
    simpa [Function.comp_def, neg_one_smul] using hcomp
  have hJ_comm_F : ∀ t : ℝ, J * F t = F t * J := by
    intro t
    dsimp only [F]
    rw [mul_add, mul_add, add_mul, add_mul, mul_one, one_mul,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    have hJ3' : J * J ^ 2 = J ^ 2 * J := by
      rw [← pow_succ', ← pow_succ]
    rw [hJ3']
  have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := by
    intro t
    have hprod := (hE_deriv t).mul (hF_deriv t)
    have hzero : (-(NormedSpace.exp ((-t) • J) * J)) * F t +
        NormedSpace.exp ((-t) • J) * (F t * J) = 0 := by
      rw [neg_mul, mul_assoc, hJ_comm_F t, ← mul_assoc, mul_assoc, neg_add_cancel]
    rwa [hzero] at hprod
  have hG_const : ‖G θ - G 0‖ ≤ 0 * ‖θ - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hG_deriv t).hasDerivWithinAt)
      (fun _ _ => by simp)
      convex_univ (Set.mem_univ 0) (Set.mem_univ θ)
  have hG_eq : G θ = G 0 := by
    have hnorm0 : ‖G θ - G 0‖ = 0 := le_antisymm (by simpa using hG_const) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hG0 : G 0 = 1 := by
    dsimp only [G, F]
    simp [NormedSpace.exp_zero]
  have hmul : NormedSpace.exp (θ • J) * G θ = NormedSpace.exp (θ • J) := by
    rw [hG_eq, hG0, mul_one]
  dsimp only [G] at hmul
  let _ : NormedAlgebra ℚ 𝓐 := .restrictScalars ℚ ℝ 𝓐
  rw [← mul_assoc,
    ← NormedSpace.exp_add_of_commute ((Commute.refl J).smul_left θ |>.smul_right (-θ))] at hmul
  have hzero_smul : θ • J + (-θ) • J = 0 := by
    rw [← add_smul, add_neg_cancel, zero_smul]
  rw [hzero_smul, NormedSpace.exp_zero, one_mul] at hmul
  exact hmul.symm

private lemma exp_rodrigues_of_cube_eq_neg {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ3 : J ^ 3 = -J)
    (θ : ℝ) :
    so4Exp (θ • J) = 1 + Real.sin θ • J + (1 - Real.cos θ) • J ^ 2 :=
  exp_rodrigues_gen hJ3 θ

private lemma witness_triangle_loop_closure :
    witnessB1 ∈ so4Lie ∧ witnessB2 ∈ so4Lie ∧ witnessB3 ∈ so4Lie ∧
    orderedHolonomy [witnessB1, witnessB2, witnessB3] = 1 ∧
    matComm witnessB1 witnessB2 ≠ 0 ∧
    witnessB1 + witnessB2 + witnessB3 ≠ 0 := by
  have h01_lie : rotGen01ᵀ = -rotGen01 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotGen01]
  have h12_lie : rotGen12ᵀ = -rotGen12 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotGen12]
  have h02_lie : rotGen02ᵀ = -rotGen02 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotGen02]
  have hB1 : witnessB1 ∈ so4Lie := by
    change (witnessB1)ᵀ = -witnessB1
    simp only [witnessB1, Matrix.transpose_smul, h01_lie, smul_neg]
  have hB2 : witnessB2 ∈ so4Lie := by
    change (witnessB2)ᵀ = -witnessB2
    simp only [witnessB2, Matrix.transpose_smul, h12_lie, smul_neg]
  have hB3 : witnessB3 ∈ so4Lie := by
    change (witnessB3)ᵀ = -witnessB3
    simp only [witnessB3, Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_add,
      h01_lie, h12_lie, h02_lie]
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have h01_cube : rotGen01 ^ 3 = -rotGen01 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four, rotGen01]
  have h12_cube : rotGen12 ^ 3 = -rotGen12 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four, rotGen12]
  let E : Matrix (Fin 4) (Fin 4) ℝ := -(rotGen01 + rotGen12 + rotGen02)
  let J : Matrix (Fin 4) (Fin 4) ℝ := (1 / Real.sqrt 3) • E
  have hE3 : E ^ 3 = (-3 : ℝ) • E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, pow_succ, Matrix.mul_apply, Fin.sum_univ_four, rotGen01, rotGen12, rotGen02] <;>
      norm_num
  have hJ3 : J ^ 3 = -J := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    dsimp only [J]
    rw [smul_pow, hE3, smul_smul]
    have hcoeff : (1 / Real.sqrt 3) ^ 3 * (-3 : ℝ) = -(1 / Real.sqrt 3) := by
      field_simp [hne]
      nlinarith [hs3]
    rw [hcoeff, neg_smul]
  have hR1 : so4Exp witnessB1 = 1 + rotGen01 + rotGen01 ^ 2 := by
    rw [witnessB1, exp_rodrigues_of_cube_eq_neg h01_cube, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  have hR2 : so4Exp witnessB2 = 1 + rotGen12 + rotGen12 ^ 2 := by
    rw [witnessB2, exp_rodrigues_of_cube_eq_neg h12_cube, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  have hR3 : so4Exp witnessB3 = 1 + (1 / 2 : ℝ) • E + (1 / 2 : ℝ) • E ^ 2 := by
    have hB3_eq : witnessB3 = (2 * Real.pi / 3) • J := by
      dsimp only [witnessB3, J, E]
      rw [smul_smul]
      congr 1
      ring
    rw [hB3_eq, exp_rodrigues_of_cube_eq_neg hJ3]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [hsin, hcos]
    have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp only [J]
    rw [smul_smul, smul_pow, smul_smul]
    have hc1 : Real.sqrt 3 / 2 * (1 / Real.sqrt 3) = 1 / 2 := by
      field_simp [hne]
    have hc2 : (1 - -(1 / 2 : ℝ)) * (1 / Real.sqrt 3) ^ 2 = 1 / 2 := by
      field_simp [hne]
      linarith [hs3]
    rw [hc1, hc2]
  have hProd : orderedHolonomy [witnessB1, witnessB2, witnessB3] = 1 := by
    simp only [orderedHolonomy, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hR1, hR2, hR3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, sq, Matrix.mul_apply, Fin.sum_univ_four, rotGen01, rotGen12, rotGen02] <;>
      norm_num
  have hCommNe : matComm witnessB1 witnessB2 ≠ 0 := by
    intro hzero
    have h02 := congrFun (congrFun hzero 0) 2
    simp only [matComm, witnessB1, witnessB2, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.zero_apply, Fin.sum_univ_four, rotGen01, rotGen12,
      smul_eq_mul] at h02
    norm_num at h02
  have hSumNe : witnessB1 + witnessB2 + witnessB3 ≠ 0 := by
    intro hzero
    have h02 := congrFun (congrFun hzero 0) 2
    simp only [witnessB1, witnessB2, witnessB3, Matrix.add_apply, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.zero_apply, rotGen01, rotGen12, rotGen02, smul_eq_mul] at h02
    norm_num at h02
  exact ⟨hB1, hB2, hB3, hProd, hCommNe, hSumNe⟩

/-- **Theorem 1 (Non-Abelian `SO(4)` Loop Holonomy, Discrete Bianchi Closure, and BCH Cancellation).**
    Over `Matrix (Fin 4) (Fin 4) ℝ` equipped with the Frobenius norm:
    (1) Every skew-symmetric generator `B ∈ 𝔰𝔬(4)` (`Bᵀ = -B`) satisfies `B.trace = 0`,
        `so4Exp B ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ`, and `(so4Exp B).det = Real.exp B.trace`;
    (2) Exact first-order exponential remainder `‖so4Exp X - (1 + X)‖ ≤ (1 / 2) ‖X‖² exp ‖X‖` and
        ordered holonomy expansion
        `‖orderedHolonomy Bs - (1 + Bs.sum)‖ ≤ (normSum Bs)² exp (normSum Bs)`;
    (3) Exact second-order Baker-Campbell-Hausdorff expansion
        `‖orderedHolonomy Bs - (1 + Bs.sum + (1 / 2) • (Bs.sum² + orderedBchCommSum Bs))‖ ≤ (1 / 6) (normSum Bs)³ exp (normSum Bs)`;
    (4) Unconditional nonlinear discrete Bianchi bound: whenever `orderedHolonomy Bs = 1`,
        `‖Bs.sum‖ ≤ (normSum Bs)² exp (normSum Bs)`;
    (5) Exact first-order Bianchi cancellation (`Bs.sum = 0`) for any small-curvature loop family
        satisfying `‖orderedHolonomy (Bs.map (ε • ·)) - 1‖ ≤ C ε²`, and exact second-order BCH
        commutator balance (`Bs.sum = 0 ∧ Ds.sum + (1 / 2) • orderedBchCommSum Bs = 0`) for any
        family `B_k(ε) = ε B_k + ε² D_k` closing to `O(|ε|³)`;
    (6) Explicit non-commuting 3-hinge `SO(4)` triangle loop witness `(witnessB1, witnessB2, witnessB3)`
        with `orderedHolonomy = 1`, `[B₁, B₂] ≠ 0`, and `B₁ + B₂ + B₃ ≠ 0`.

    Does not prove: Global topological triviality of non-contractible holonomy loops on multiply
    connected 4-manifolds, convergence of the full infinite BCH series beyond the radius of
    convergence, or quantization of `SO(4)` spin-foam holonomies. -/
theorem thm_nonabelian_so4_loop_holonomy_bianchi_identity_and_bch_cancellation :
    (∀ B ∈ so4Lie,
      so4Exp B ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ ∧
      B.trace = 0 ∧
      (so4Exp B).det = Real.exp B.trace) ∧
    (∀ X : Matrix (Fin 4) (Fin 4) ℝ,
      ‖so4Exp X - (1 + X)‖ ≤ (1 / 2 : ℝ) * ‖X‖ ^ 2 * Real.exp ‖X‖) ∧
    (∀ Bs : List (Matrix (Fin 4) (Fin 4) ℝ),
      ‖orderedHolonomy Bs - (1 + Bs.sum)‖ ≤
        (normSum Bs) ^ 2 * Real.exp (normSum Bs) ∧
      ‖orderedHolonomy Bs - (1 + Bs.sum + (1 / 2 : ℝ) • (Bs.sum ^ 2 + orderedBchCommSum Bs))‖ ≤
        (1 / 6 : ℝ) * (normSum Bs) ^ 3 * Real.exp (normSum Bs)) ∧
    (∀ Bs : List (Matrix (Fin 4) (Fin 4) ℝ),
      orderedHolonomy Bs = 1 →
      ‖Bs.sum‖ ≤ (normSum Bs) ^ 2 * Real.exp (normSum Bs)) ∧
    (∀ (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) (C δ : ℝ),
      0 ≤ C → 0 < δ →
      (∀ ε : ℝ, 0 < |ε| → |ε| < δ →
        ‖orderedHolonomy (Bs.map fun B => ε • B) - 1‖ ≤ C * ε ^ 2) →
      Bs.sum = 0) ∧
    (∀ (Bs Ds : List (Matrix (Fin 4) (Fin 4) ℝ)) (C δ : ℝ),
      Bs.length = Ds.length → 0 ≤ C → 0 < δ →
      (∀ ε : ℝ, 0 < |ε| → |ε| < δ →
        ‖orderedHolonomy (List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds) - 1‖ ≤
          C * |ε| ^ 3) →
      Bs.sum = 0 ∧ Ds.sum + (1 / 2 : ℝ) • orderedBchCommSum Bs = 0) ∧
    (witnessB1 ∈ so4Lie ∧ witnessB2 ∈ so4Lie ∧ witnessB3 ∈ so4Lie ∧
      orderedHolonomy [witnessB1, witnessB2, witnessB3] = 1 ∧
      matComm witnessB1 witnessB2 ≠ 0 ∧
      witnessB1 + witnessB2 + witnessB3 ≠ 0) := by
  have h1 : ∀ B ∈ so4Lie,
      so4Exp B ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ ∧
      B.trace = 0 ∧
      (so4Exp B).det = Real.exp B.trace := by
    intro B hB
    have htr := trace_eq_zero_of_mem_so4Lie hB
    have hdet := so4Exp_det_eq_one hB
    refine ⟨so4Exp_mem_so4 hB, htr, ?_⟩
    rw [hdet, htr, Real.exp_zero]
  have h2 : ∀ X : Matrix (Fin 4) (Fin 4) ℝ,
      ‖so4Exp X - (1 + X)‖ ≤ (1 / 2 : ℝ) * ‖X‖ ^ 2 * Real.exp ‖X‖ := fun X =>
    le_trans (norm_so4Exp_sub_one_sub_le X) (real_exp_sub_one_sub_le ‖X‖ (norm_nonneg X))
  have h3 : ∀ Bs : List (Matrix (Fin 4) (Fin 4) ℝ),
      ‖orderedHolonomy Bs - (1 + Bs.sum)‖ ≤
        (normSum Bs) ^ 2 * Real.exp (normSum Bs) ∧
      ‖orderedHolonomy Bs - (1 + Bs.sum + (1 / 2 : ℝ) • (Bs.sum ^ 2 + orderedBchCommSum Bs))‖ ≤
        (1 / 6 : ℝ) * (normSum Bs) ^ 3 * Real.exp (normSum Bs) := by
    intro Bs
    have hM : 0 ≤ normSum Bs := normSum_nonneg Bs
    refine ⟨?_, ?_⟩
    · have hhalf := le_trans (orderedHolonomy_first_order_exact Bs)
        (real_exp_sub_one_sub_le (normSum Bs) hM)
      have hnonneg : 0 ≤ (normSum Bs) ^ 2 * Real.exp (normSum Bs) := by positivity
      linarith
    · exact le_trans (orderedHolonomy_second_order_exact Bs)
        (real_exp_sub_quad_le (normSum Bs) hM)
  have h4 : ∀ Bs : List (Matrix (Fin 4) (Fin 4) ℝ),
      orderedHolonomy Bs = 1 →
      ‖Bs.sum‖ ≤ (normSum Bs) ^ 2 * Real.exp (normSum Bs) := by
    intro Bs hloop
    have hbound := (h3 Bs).1
    rw [hloop] at hbound
    have heq : (1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 + Bs.sum) = -Bs.sum := by abel
    rw [heq, norm_neg] at hbound
    exact hbound
  have h5 : ∀ (Bs : List (Matrix (Fin 4) (Fin 4) ℝ)) (C δ : ℝ),
      0 ≤ C → 0 < δ →
      (∀ ε : ℝ, 0 < |ε| → |ε| < δ →
        ‖orderedHolonomy (Bs.map fun B => ε • B) - 1‖ ≤ C * ε ^ 2) →
      Bs.sum = 0 := by
    intro Bs C δ hC hδ hclose
    have hM : 0 ≤ normSum Bs := normSum_nonneg Bs
    let K : ℝ := C + (normSum Bs) ^ 2 * Real.exp (δ * normSum Bs)
    have hK : 0 ≤ K := by positivity
    have hzero : ‖Bs.sum‖ = 0 := by
      refine norm_eq_zero_of_le_mul_small (norm_nonneg _) hK hδ ?_
      intro ε hε_pos hε_lt
      have habs : |ε| = ε := abs_of_pos hε_pos
      have hloop := hclose ε (by rwa [habs]) (by rwa [habs])
      have hexp := (h3 (Bs.map fun B => ε • B)).1
      rw [list_sum_map_smul, normSum_map_smul, habs] at hexp
      have hdecomp : ε • Bs.sum =
          (orderedHolonomy (Bs.map fun B => ε • B) - 1) -
            (orderedHolonomy (Bs.map fun B => ε • B) - (1 + ε • Bs.sum)) := by abel
      have hstep : ε * ‖Bs.sum‖ ≤
          C * ε ^ 2 + (ε * normSum Bs) ^ 2 * Real.exp (ε * normSum Bs) := by
        calc
          ε * ‖Bs.sum‖ = ‖ε • Bs.sum‖ := by rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
          _ ≤ ‖orderedHolonomy (Bs.map fun B => ε • B) - 1‖ +
                ‖orderedHolonomy (Bs.map fun B => ε • B) - (1 + ε • Bs.sum)‖ := by
                conv_lhs => rw [hdecomp]
                exact norm_sub_le (orderedHolonomy (Bs.map fun B => ε • B) - 1)
                  (orderedHolonomy (Bs.map fun B => ε • B) - (1 + ε • Bs.sum))
          _ ≤ C * ε ^ 2 + (ε * normSum Bs) ^ 2 * Real.exp (ε * normSum Bs) :=
              add_le_add hloop hexp
      have hexp_mono : Real.exp (ε * normSum Bs) ≤ Real.exp (δ * normSum Bs) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt hε_lt) hM)
      have hKstep : ε * ‖Bs.sum‖ ≤ ε * (K * ε) := by
        have hmul : (ε * normSum Bs) ^ 2 * Real.exp (ε * normSum Bs) ≤
            (ε * normSum Bs) ^ 2 * Real.exp (δ * normSum Bs) :=
          mul_le_mul_of_nonneg_left hexp_mono (sq_nonneg _)
        have hEq : ε * (K * ε) = C * ε ^ 2 + (ε * normSum Bs) ^ 2 * Real.exp (δ * normSum Bs) := by
          dsimp only [K]
          ring
        linarith
      exact le_of_mul_le_mul_left hKstep hε_pos
    exact norm_eq_zero.mp hzero
  have h6 : ∀ (Bs Ds : List (Matrix (Fin 4) (Fin 4) ℝ)) (C δ : ℝ),
      Bs.length = Ds.length → 0 ≤ C → 0 < δ →
      (∀ ε : ℝ, 0 < |ε| → |ε| < δ →
        ‖orderedHolonomy (List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds) - 1‖ ≤
          C * |ε| ^ 3) →
      Bs.sum = 0 ∧ Ds.sum + (1 / 2 : ℝ) • orderedBchCommSum Bs = 0 := by
    intro Bs Ds C δ hlen hC hδ hclose
    have hMB : 0 ≤ normSum Bs := normSum_nonneg Bs
    have hMD : 0 ≤ normSum Ds := normSum_nonneg Ds
    let Mδ : ℝ := δ * normSum Bs + δ ^ 2 * normSum Ds
    have hMδ : 0 ≤ Mδ := by positivity
    let L : ℝ := normSum Bs + δ * normSum Ds
    have hL : 0 ≤ L := by positivity
    have hBs_zero : Bs.sum = 0 := by
      let K₁ : ℝ := C * δ + normSum Ds + L ^ 2 * Real.exp Mδ
      have hK₁ : 0 ≤ K₁ := by positivity
      have hnorm0 : ‖Bs.sum‖ = 0 := by
        refine norm_eq_zero_of_le_mul_small (norm_nonneg _) hK₁ hδ ?_
        intro ε hε_pos hε_lt
        have habs : |ε| = ε := abs_of_pos hε_pos
        let Z := List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds
        have hloop : ‖orderedHolonomy Z - 1‖ ≤ C * ε ^ 3 := by
          simpa [Z, habs] using hclose ε (by rwa [habs]) (by rwa [habs])
        have hZsum : Z.sum = ε • Bs.sum + (ε ^ 2) • Ds.sum :=
          list_sum_zipWith_linear_quad ε Bs Ds hlen
        have hZnorm : normSum Z ≤ ε * L := by
          have h1 := normSum_zipWith_linear_quad_le ε Bs Ds hlen
          rw [habs] at h1
          have hε2 : ε ^ 2 ≤ ε * δ := by nlinarith
          have h2 : ε ^ 2 * normSum Ds ≤ ε * (δ * normSum Ds) := by
            have := mul_le_mul_of_nonneg_right hε2 hMD
            linarith
          have h3 : ε * L = ε * normSum Bs + ε * (δ * normSum Ds) := by dsimp only [L]; ring
          linarith
        have hZnorm_δ : normSum Z ≤ Mδ := by
          have h1 := normSum_zipWith_linear_quad_le ε Bs Ds hlen
          rw [habs] at h1
          have hε2 : ε ^ 2 ≤ δ ^ 2 := by nlinarith
          have h2 : ε ^ 2 * normSum Ds ≤ δ ^ 2 * normSum Ds :=
            mul_le_mul_of_nonneg_right hε2 hMD
          have h3 : ε * normSum Bs ≤ δ * normSum Bs :=
            mul_le_mul_of_nonneg_right (le_of_lt hε_lt) hMB
          dsimp only [Mδ]
          linarith
        have hexp : ‖orderedHolonomy Z - (1 + Z.sum)‖ ≤ (ε * L) ^ 2 * Real.exp Mδ := by
          have h3a := (h3 Z).1
          have hsq : (normSum Z) ^ 2 ≤ (ε * L) ^ 2 :=
            pow_le_pow_left₀ (normSum_nonneg Z) hZnorm 2
          have hex : Real.exp (normSum Z) ≤ Real.exp Mδ := Real.exp_le_exp.mpr hZnorm_δ
          exact le_trans h3a (mul_le_mul hsq hex (Real.exp_nonneg _) (sq_nonneg _))
        have hdecomp : ε • Bs.sum =
            (orderedHolonomy Z - 1) - (orderedHolonomy Z - (1 + Z.sum)) - (ε ^ 2) • Ds.sum := by
          rw [hZsum]
          abel
        have hstep : ε * ‖Bs.sum‖ ≤
            C * ε ^ 3 + (ε * L) ^ 2 * Real.exp Mδ + ε ^ 2 * normSum Ds := by
          have ht1 : ‖ε • Bs.sum‖ ≤
              ‖(orderedHolonomy Z - 1) - (orderedHolonomy Z - (1 + Z.sum))‖ + ‖(ε ^ 2) • Ds.sum‖ := by
            rw [hdecomp]
            exact norm_sub_le _ _
          have ht2 : ‖(orderedHolonomy Z - 1) - (orderedHolonomy Z - (1 + Z.sum))‖ ≤
              ‖orderedHolonomy Z - 1‖ + ‖orderedHolonomy Z - (1 + Z.sum)‖ := norm_sub_le _ _
          have ht3 : ‖(ε ^ 2) • Ds.sum‖ ≤ ε ^ 2 * normSum Ds := by
            rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
            exact mul_le_mul_of_nonneg_left (norm_list_sum_le_normSum Ds) (sq_nonneg ε)
          have hnorm_eq : ‖ε • Bs.sum‖ = ε * ‖Bs.sum‖ := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
          linarith
        have hCstep : C * ε ^ 3 ≤ C * δ * ε ^ 2 := by
          have hnn : 0 ≤ C * ε ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left (le_of_lt hε_lt) hnn
          linarith
        have hKstep : ε * ‖Bs.sum‖ ≤ ε * (K₁ * ε) := by
          have hEq : ε * (K₁ * ε) =
              C * δ * ε ^ 2 + ε ^ 2 * normSum Ds + (ε * L) ^ 2 * Real.exp Mδ := by
            dsimp only [K₁]
            ring
          linarith
        exact le_of_mul_le_mul_left hKstep hε_pos
      exact norm_eq_zero.mp hnorm0
    refine ⟨hBs_zero, ?_⟩
    let K₂ : ℝ :=
      C + (1 / 6 : ℝ) * L ^ 3 * Real.exp Mδ +
      (1 / 2 : ℝ) * δ * (normSum Ds) ^ 2 +
      (normSum Bs * normSum Ds + normSum Ds * normSum Bs) +
      δ * (normSum Ds) ^ 2
    have hK₂ : 0 ≤ K₂ := by positivity
    have hnorm0 : ‖Ds.sum + (1 / 2 : ℝ) • orderedBchCommSum Bs‖ = 0 := by
      refine norm_eq_zero_of_le_mul_small (norm_nonneg _) hK₂ hδ ?_
      intro ε hε_pos hε_lt
      have habs : |ε| = ε := abs_of_pos hε_pos
      let Z := List.zipWith (fun B D => ε • B + (ε ^ 2) • D) Bs Ds
      have hloop : ‖orderedHolonomy Z - 1‖ ≤ C * ε ^ 3 := by
        simpa [Z, habs] using hclose ε (by rwa [habs]) (by rwa [habs])
      have hZsum : Z.sum = (ε ^ 2) • Ds.sum := by
        rw [list_sum_zipWith_linear_quad ε Bs Ds hlen, hBs_zero, smul_zero, zero_add]
      have hZnorm : normSum Z ≤ ε * L := by
        have h1 := normSum_zipWith_linear_quad_le ε Bs Ds hlen
        rw [habs] at h1
        have hε2 : ε ^ 2 ≤ ε * δ := by nlinarith
        have h2 : ε ^ 2 * normSum Ds ≤ ε * (δ * normSum Ds) := by
          have := mul_le_mul_of_nonneg_right hε2 hMD
          linarith
        have h3 : ε * L = ε * normSum Bs + ε * (δ * normSum Ds) := by dsimp only [L]; ring
        linarith
      have hZnorm_δ : normSum Z ≤ Mδ := by
        have h1 := normSum_zipWith_linear_quad_le ε Bs Ds hlen
        rw [habs] at h1
        have hε2 : ε ^ 2 ≤ δ ^ 2 := by nlinarith
        have h2 : ε ^ 2 * normSum Ds ≤ δ ^ 2 * normSum Ds :=
          mul_le_mul_of_nonneg_right hε2 hMD
        have h3 : ε * normSum Bs ≤ δ * normSum Bs :=
          mul_le_mul_of_nonneg_right (le_of_lt hε_lt) hMB
        dsimp only [Mδ]
        linarith
      have hexp2 :
          ‖orderedHolonomy Z - (1 + Z.sum + (1 / 2 : ℝ) • (Z.sum ^ 2 + orderedBchCommSum Z))‖ ≤
            (1 / 6 : ℝ) * (ε * L) ^ 3 * Real.exp Mδ := by
        have h3b := (h3 Z).2
        have hcube : (normSum Z) ^ 3 ≤ (ε * L) ^ 3 :=
          pow_le_pow_left₀ (normSum_nonneg Z) hZnorm 3
        have hex : Real.exp (normSum Z) ≤ Real.exp Mδ := Real.exp_le_exp.mpr hZnorm_δ
        have hmul : (normSum Z) ^ 3 * Real.exp (normSum Z) ≤ (ε * L) ^ 3 * Real.exp Mδ :=
          mul_le_mul hcube hex (Real.exp_nonneg _) (by positivity)
        linarith
      have hsqZ : ‖(1 / 2 : ℝ) • Z.sum ^ 2‖ ≤ (1 / 2 : ℝ) * ε ^ 4 * (normSum Ds) ^ 2 := by
        rw [hZsum, smul_pow, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hDsq : ‖Ds.sum ^ 2‖ ≤ (normSum Ds) ^ 2 :=
          le_trans (mat_norm_pow_succ_le Ds.sum 1)
            (pow_le_pow_left₀ (norm_nonneg _) (norm_list_sum_le_normSum Ds) 2)
        have hmul := mul_le_mul_of_nonneg_left hDsq
          (by positivity : 0 ≤ (1 / 2 : ℝ) * (ε ^ 2) ^ 2)
        have hpow : (1 / 2 : ℝ) * (ε ^ 2) ^ 2 * (normSum Ds) ^ 2 =
            (1 / 2 : ℝ) * ε ^ 4 * (normSum Ds) ^ 2 := by ring
        linarith
      have hcommZ :
          ‖(1 / 2 : ℝ) • (orderedBchCommSum Z - (ε ^ 2) • orderedBchCommSum Bs)‖ ≤
            ε ^ 3 * (normSum Bs * normSum Ds + normSum Ds * normSum Bs) +
              ε ^ 4 * (normSum Ds) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hb := orderedBchCommSum_zipWith_diff_bound ε Bs Ds hlen
        rw [habs] at hb
        linarith
      have hdecomp :
          (ε ^ 2) • (Ds.sum + (1 / 2 : ℝ) • orderedBchCommSum Bs) =
            (orderedHolonomy Z - 1) -
            (orderedHolonomy Z - (1 + Z.sum + (1 / 2 : ℝ) • (Z.sum ^ 2 + orderedBchCommSum Z))) -
            (1 / 2 : ℝ) • Z.sum ^ 2 -
            (1 / 2 : ℝ) • (orderedBchCommSum Z - (ε ^ 2) • orderedBchCommSum Bs) := by
        rw [hZsum, smul_add, smul_add, smul_sub, smul_comm (ε ^ 2) (1 / 2 : ℝ)]
        abel
      have hstep :
          ε ^ 2 * ‖Ds.sum + (1 / 2 : ℝ) • orderedBchCommSum Bs‖ ≤
            C * ε ^ 3 + (1 / 6 : ℝ) * (ε * L) ^ 3 * Real.exp Mδ +
            (1 / 2 : ℝ) * ε ^ 4 * (normSum Ds) ^ 2 +
            (ε ^ 3 * (normSum Bs * normSum Ds + normSum Ds * normSum Bs) +
              ε ^ 4 * (normSum Ds) ^ 2) := by
        have hnorm_eq : ‖(ε ^ 2) • (Ds.sum + (1 / 2 : ℝ) • orderedBchCommSum Bs)‖ =
            ε ^ 2 * ‖Ds.sum + (1 / 2 : ℝ) • orderedBchCommSum Bs‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
        have ht1 : ‖(ε ^ 2) • (Ds.sum + (1 / 2 : ℝ) • orderedBchCommSum Bs)‖ ≤
            ‖(orderedHolonomy Z - 1) -
                (orderedHolonomy Z - (1 + Z.sum + (1 / 2 : ℝ) • (Z.sum ^ 2 + orderedBchCommSum Z))) -
                (1 / 2 : ℝ) • Z.sum ^ 2‖ +
              ‖(1 / 2 : ℝ) • (orderedBchCommSum Z - (ε ^ 2) • orderedBchCommSum Bs)‖ := by
          rw [hdecomp]
          exact norm_sub_le _ _
        have ht2 :
            ‖(orderedHolonomy Z - 1) -
                (orderedHolonomy Z - (1 + Z.sum + (1 / 2 : ℝ) • (Z.sum ^ 2 + orderedBchCommSum Z))) -
                (1 / 2 : ℝ) • Z.sum ^ 2‖ ≤
              ‖(orderedHolonomy Z - 1) -
                (orderedHolonomy Z - (1 + Z.sum + (1 / 2 : ℝ) • (Z.sum ^ 2 + orderedBchCommSum Z)))‖ +
              ‖(1 / 2 : ℝ) • Z.sum ^ 2‖ := norm_sub_le _ _
        have ht3 :
            ‖(orderedHolonomy Z - 1) -
                (orderedHolonomy Z - (1 + Z.sum + (1 / 2 : ℝ) • (Z.sum ^ 2 + orderedBchCommSum Z)))‖ ≤
              ‖orderedHolonomy Z - 1‖ +
              ‖orderedHolonomy Z - (1 + Z.sum + (1 / 2 : ℝ) • (Z.sum ^ 2 + orderedBchCommSum Z))‖ :=
          norm_sub_le _ _
        linarith
      have hε4 : ε ^ 4 ≤ δ * ε ^ 3 := by
        have h3p : 0 ≤ ε ^ 3 := by positivity
        have hmul := mul_le_mul_of_nonneg_right (le_of_lt hε_lt) h3p
        linarith
      have hKstep : ε ^ 2 * ‖Ds.sum + (1 / 2 : ℝ) • orderedBchCommSum Bs‖ ≤ ε ^ 2 * (K₂ * ε) := by
        have hDsq_nn : 0 ≤ (normSum Ds) ^ 2 := sq_nonneg _
        have hEq : ε ^ 2 * (K₂ * ε) =
            C * ε ^ 3 + (1 / 6 : ℝ) * (ε * L) ^ 3 * Real.exp Mδ +
            (1 / 2 : ℝ) * (δ * ε ^ 3) * (normSum Ds) ^ 2 +
            ε ^ 3 * (normSum Bs * normSum Ds + normSum Ds * normSum Bs) +
            (δ * ε ^ 3) * (normSum Ds) ^ 2 := by
          dsimp only [K₂]
          ring
        nlinarith
      exact le_of_mul_le_mul_left hKstep (sq_pos_of_pos hε_pos)
    exact norm_eq_zero.mp hnorm0
  exact ⟨h1, h2, h3, h4, h5, h6, witness_triangle_loop_closure⟩

/-! ## Section 2: Cheeger-Müller-Schrader Geodesic Curvature Convergence in 2D and 4D -/

/-- Exact interior angle `θ_sph(K, h) = arccos(cos(h √K) / (1 + cos(h √K)))` of an equilateral
geodesic triangle of side length `h` on the constant-curvature sphere `S²(K)` (`K > 0`). -/
def sphEquilatAngle (K h : ℝ) : ℝ :=
  Real.arccos (Real.cos (h * Real.sqrt K) / (1 + Real.cos (h * Real.sqrt K)))

/-- Exact Gauss-Bonnet spherical area `A_sph(K, h) = (3 θ_sph(K, h) - π) / K` of an equilateral
geodesic triangle of side length `h` on `S²(K)`. -/
def sphEquilatArea (K h : ℝ) : ℝ :=
  (3 * sphEquilatAngle K h - Real.pi) / K

/-- Exact Voronoi dual area `A_dual(h) = (√3 / 2) h²` of a 6-valent equilateral vertex star
(equivalent to 2 flat equilateral triangles of side length `h`). -/
def dualArea2D (h : ℝ) : ℝ :=
  (Real.sqrt 3 / 2) * h ^ 2

/-- Exact 6-triangle spherical excess `6 θ_sph(K, h) - 2 π = 2 K A_sph(K, h)` on `S²(K)`. -/
def sphVertexExcess (K h : ℝ) : ℝ :=
  6 * sphEquilatAngle K h - 2 * Real.pi

/-- Exact geodesic chord length `c(K, h) = (1 / √K) arccos((1 + cos²(h √K)) / 2)` subtending
an angle `π / 3` between two geodesic rays of length `h` on `S²(K)`. -/
def sphChordLength (K h : ℝ) : ℝ :=
  Real.arccos ((1 + (Real.cos (h * Real.sqrt K)) ^ 2) / 2) / Real.sqrt K

/-- Exact flat Euclidean isosceles triangle vertex angle in the geodesic-chord Regge star on `S²(K)`. -/
def reggeFlatStarAngle (K h : ℝ) : ℝ :=
  Real.arccos (1 - (sphChordLength K h) ^ 2 / (2 * h ^ 2))

/-- Exact flat Regge vertex deficit angle `ε_regge(K, h) = 2 π - 6 θ_flat(K, h)` of a 6-valent
geodesic-chord star on `S²(K)`. -/
def reggeVertexDeficit (K h : ℝ) : ℝ :=
  2 * Real.pi - 6 * reggeFlatStarAngle K h

/-- Exact interior angle `θ_hyp(K, h) = arccos(cosh(h √K) / (1 + cosh(h √K)))` of an equilateral
geodesic triangle of side length `h` on the hyperbolic plane `H²(-K)` (`K > 0`). -/
def hypEquilatAngle (K h : ℝ) : ℝ :=
  Real.arccos (Real.cosh (h * Real.sqrt K) / (1 + Real.cosh (h * Real.sqrt K)))

/-- Exact Gauss-Bonnet hyperbolic area `A_hyp(K, h) = (π - 3 θ_hyp(K, h)) / K` on `H²(-K)`. -/
def hypEquilatArea (K h : ℝ) : ℝ :=
  (Real.pi - 3 * hypEquilatAngle K h) / K

/-- Exact hyperbolic curvature excess `6 θ_hyp(K, h) - 2 π = -2 K A_hyp(K, h)` on `H²(-K)`. -/
def hypVertexExcess (K h : ℝ) : ℝ :=
  6 * hypEquilatAngle K h - 2 * Real.pi

/-- A compact 4D cell decomposition of mesh size `h > 0` with hinge areas `A_i`, deficit angles `ε_i`,
cell 4-volumes `V_i`, and exact cell scalar-curvature integrals `R_cell_i`. -/
structure CellDecomposition4D (ι : Type*) [Fintype ι] where
  /-- Mesh scale `h > 0`. -/
  meshSize : ℝ
  /-- Hinge 2-area `A_i`. -/
  hingeArea : ι → ℝ
  /-- Hinge curvature deficit `ε_i`. -/
  hingeDeficit : ι → ℝ
  /-- Cell 4-volume `V_i`. -/
  cellVolume : ι → ℝ
  /-- Exact cell scalar-curvature integral `∫_{cell_i} R dV`. -/
  cellCurvatureIntegral : ι → ℝ

/-- Total discrete 4D Regge Einstein-Hilbert action `∑_i A_i ε_i` on a 4D cell decomposition. -/
def reggeAction4D {ι : Type*} [Fintype ι] (Q : CellDecomposition4D ι) : ℝ :=
  ∑ i : ι, Q.hingeArea i * Q.hingeDeficit i

/-- Total 4-volume `∑_i V_i` of a 4D cell decomposition. -/
def totalVolume4D {ι : Type*} [Fintype ι] (Q : CellDecomposition4D ι) : ℝ :=
  ∑ i : ι, Q.cellVolume i

/-- Total integrated scalar curvature `∑_i ∫_{cell_i} R dV` of a 4D cell decomposition. -/
def totalScalarCurvature4D {ι : Type*} [Fintype ι] (Q : CellDecomposition4D ι) : ℝ :=
  ∑ i : ι, Q.cellCurvatureIntegral i

/-- Exact 4D product Regge decomposition on `S²(K₁) × S²(K₂)` (`R = 2 (K₁ + K₂)`), where each
product cell `(i, j) ∈ Fin N₁ × Fin N₂` has 4-volume `A_dual(h)² = (3 / 4) h⁴` and carries its
two transverse 2-hinges `(A_dual(h), ε_regge(K₁, h))` and `(A_dual(h), ε_regge(K₂, h))`. -/
def productS2S2ReggeDecomposition (K₁ K₂ h : ℝ) (N₁ N₂ : ℕ) :
    CellDecomposition4D (Fin N₁ × Fin N₂) where
  meshSize := h
  hingeArea := fun _ => dualArea2D h
  hingeDeficit := fun _ => reggeVertexDeficit K₁ h + reggeVertexDeficit K₂ h
  cellVolume := fun _ => (dualArea2D h) ^ 2
  cellCurvatureIntegral := fun _ => (2 * (K₁ + K₂)) * (dualArea2D h) ^ 2

private lemma nonneg_of_deriv_nonneg_from_zero {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hDeriv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hNonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hPos
  · linarith
  · have hCont : ContinuousOn f (Set.Icc 0 x) :=
      (continuous_iff_continuousAt.mpr fun y => (hDeriv y).continuousAt).continuousOn
    obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope f f' hPos hCont (fun y _ => hDeriv y)
    have hfx : f x = x * f' c := by
      rw [hf0, sub_zero, sub_zero] at hSlope
      have hx0 : x ≠ 0 := ne_of_gt hPos
      field_simp [hx0] at hSlope
      linarith
    rw [hfx]
    exact mul_nonneg (le_of_lt hPos) (hNonneg c (le_of_lt hc.1))

private lemma cos_taylor_bounds_all (x : ℝ) :
    0 ≤ x ^ 2 / 2 - (1 - Real.cos x) ∧
    0 ≤ (1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24) ∧
    (1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24) ≤ x ^ 6 / 720 := by
  have hGe0 : ∀ y : ℝ, 0 ≤ y →
      0 ≤ y ^ 2 / 2 - (1 - Real.cos y) ∧
      0 ≤ (1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24) ∧
      (1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24) ≤ y ^ 6 / 720 := by
    have h0 : ∀ y : ℝ, 0 ≤ y → 0 ≤ 1 - Real.cos y := fun y _ =>
      sub_nonneg.mpr (Real.cos_le_one y)
    have hd_sin1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t - Real.sin t) (1 - Real.cos y) y := by
      intro y
      exact (hasDerivAt_id y).fun_sub (Real.hasDerivAt_sin y)
    have hd_cos1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin y) y := by
      intro y
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (Real.hasDerivAt_cos y)
    have hd_pow2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
      intro y
      convert (hasDerivAt_pow 2 y).div_const 2 using 1
      ring
    have hd_pow3 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 3 / 6) (y ^ 2 / 2) y := by
      intro y
      convert (hasDerivAt_pow 3 y).div_const 6 using 1
      ring
    have hd_pow4 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 4 / 24) (y ^ 3 / 6) y := by
      intro y
      convert (hasDerivAt_pow 4 y).div_const 24 using 1
      ring
    have hd_pow5 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 5 / 120) (y ^ 4 / 24) y := by
      intro y
      convert (hasDerivAt_pow 5 y).div_const 120 using 1
      ring
    have hd_pow6 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 6 / 720) (y ^ 5 / 120) y := by
      intro y
      convert (hasDerivAt_pow 6 y).div_const 720 using 1
      ring
    have h1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y - Real.sin y :=
      nonneg_of_deriv_nonneg_from_zero (by simp) hd_sin1 h0
    have h2 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 2 / 2 - (1 - Real.cos y) :=
      nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => (hd_pow2 y).fun_sub (hd_cos1 y)) h1
    have h3 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 3 / 6 - (y - Real.sin y) :=
      nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => (hd_pow3 y).fun_sub (hd_sin1 y)) h2
    have h4 : ∀ y : ℝ, 0 ≤ y → 0 ≤ (1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24) := by
      refine nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => ?_) h3
      convert (hd_cos1 y).fun_sub ((hd_pow2 y).fun_sub (hd_pow4 y)) using 1
      ring
    have h5 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 5 / 120 - (y ^ 3 / 6 - (y - Real.sin y)) := by
      refine nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => ?_) h4
      convert (hd_pow5 y).fun_sub ((hd_pow3 y).fun_sub (hd_sin1 y)) using 1
      ring
    have h6 : ∀ y : ℝ, 0 ≤ y →
        0 ≤ y ^ 6 / 720 - ((1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24)) := by
      refine nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => ?_) h5
      convert (hd_pow6 y).fun_sub ((hd_cos1 y).fun_sub ((hd_pow2 y).fun_sub (hd_pow4 y))) using 1
      ring
    intro y hy
    exact ⟨h2 y hy, h4 y hy, sub_nonneg.mp (h6 y hy)⟩
  rcases le_total 0 x with hx | hx
  · exact hGe0 x hx
  · have h := hGe0 (-x) (neg_nonneg.mpr hx)
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    simpa [Real.cos_neg, h2, h4, h6] using h

private lemma arccos_half_taylor_bound {u : ℝ} (huLo : -(1 / 2 : ℝ) ≤ u) (huHi : u ≤ 1 / 4) :
    |(Real.arccos (1 / 2 + u) - Real.pi / 3) + (2 / Real.sqrt 3) * u| ≤ 5 * u ^ 2 := by
  let f : ℝ → ℝ := fun t => (Real.arccos (1 / 2 + t) - Real.pi / 3) + (2 / Real.sqrt 3) * t
  let f' : ℝ → ℝ := fun t => -(1 / Real.sqrt (1 - (1 / 2 + t) ^ 2)) + 2 / Real.sqrt 3
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [add_zero, mul_zero, add_zero, ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    ring
  have hDeriv : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 4 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have h1 : (1 / 2 : ℝ) + t ≠ -1 := by linarith [ht.1]
    have h2 : (1 / 2 : ℝ) + t ≠ 1 := by linarith [ht.2]
    have hlin : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) + s) 1 t := by
      simpa using (hasDerivAt_const t (1 / 2 : ℝ)).fun_add (hasDerivAt_id t)
    have harc : HasDerivAt (fun s : ℝ => Real.arccos ((1 / 2 : ℝ) + s))
        (-(1 / Real.sqrt (1 - (1 / 2 + t) ^ 2))) t := by
      have hcomp := (Real.hasDerivAt_arccos h1 h2).comp t hlin
      have hfun : (Real.arccos ∘ fun s : ℝ => (1 / 2 : ℝ) + s) =
          (fun s : ℝ => Real.arccos ((1 / 2 : ℝ) + s)) := rfl
      rw [hfun] at hcomp
      simpa using hcomp
    have hsub := harc.fun_sub (hasDerivAt_const t (Real.pi / 3))
    have hmul : HasDerivAt (fun s : ℝ => (2 / Real.sqrt 3) * s) (2 / Real.sqrt 3) t := by
      simpa using (hasDerivAt_id t).const_mul (2 / Real.sqrt 3)
    simpa [f, f'] using hsub.fun_add hmul
  have hDerivBound : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 4 : ℝ), |f' t| ≤ 5 * |t| := by
    intro t ht
    have hsq3 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h4]
    have hpos_rad : (1 / 4 : ℝ) < 1 - (1 / 2 + t) ^ 2 := by nlinarith [ht.1, ht.2]
    have hhalf_eq : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hrad_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (1 / 2 + t) ^ 2) := by
      calc
        (1 / 2 : ℝ) = Real.sqrt (1 / 4) := hhalf_eq
        _ ≤ Real.sqrt (1 - (1 / 2 + t) ^ 2) := Real.sqrt_le_sqrt (le_of_lt hpos_rad)
    have hrad3_ge : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) := by
      calc
        (1 / 2 : ℝ) = Real.sqrt (1 / 4) := hhalf_eq
        _ ≤ Real.sqrt (3 / 4) := Real.sqrt_le_sqrt (by norm_num)
    set a := Real.sqrt (1 - (1 / 2 + t) ^ 2)
    set b := Real.sqrt (3 / 4)
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hab_pos : 0 < a + b := by linarith
    have hf'_eq : f' t = (-t - t ^ 2) / (a * b * (a + b)) := by
      have ha2 : a ^ 2 = 1 - (1 / 2 + t) ^ 2 := Real.sq_sqrt (by linarith)
      have hb2 : b ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
      have h2sqrt : 2 / Real.sqrt 3 = 1 / b := by
        rw [show b = Real.sqrt 3 / 2 from hsq3]
        have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp [hne]
      change -(1 / a) + 2 / Real.sqrt 3 = (-t - t ^ 2) / (a * b * (a + b))
      rw [h2sqrt]
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hab_pos]
      nlinarith [ha2, hb2]
    rw [hf'_eq, abs_div, abs_of_pos (by positivity : 0 < a * b * (a + b))]
    have hdenom : (1 / 4 : ℝ) ≤ a * b * (a + b) := by
      have hab1 : (1 : ℝ) ≤ a + b := by linarith
      have habp : (1 / 4 : ℝ) ≤ a * b := by nlinarith
      nlinarith
    have hnum : |-t - t ^ 2| ≤ (5 / 4 : ℝ) * |t| := by
      have hfac : -t - t ^ 2 = -(t * (1 + t)) := by ring
      rw [hfac, abs_neg, abs_mul]
      have h1t : |1 + t| ≤ 5 / 4 := by
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hmul := mul_le_mul_of_nonneg_left h1t (abs_nonneg t)
      linarith
    calc
      |-t - t ^ 2| / (a * b * (a + b))
          ≤ ((5 / 4 : ℝ) * |t|) / (1 / 4 : ℝ) := by
              refine div_le_div₀ (by positivity) hnum (by norm_num) hdenom
      _ = 5 * |t| := by ring
  let s : Set ℝ := Set.Icc (min 0 u) (max 0 u)
  have hs_sub : s ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 4 : ℝ) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have hmin : -(1 / 2 : ℝ) ≤ min 0 u := le_min (by norm_num) huLo
      linarith [ht.1]
    · have hmax : max 0 u ≤ 1 / 4 := max_le (by norm_num) huHi
      linarith [ht.2]
  have hs_bound : ∀ t ∈ s, ‖f' t‖ ≤ 5 * |u| := by
    intro t ht
    rw [Real.norm_eq_abs]
    have h1 := hDerivBound t (hs_sub ht)
    have ht_le : |t| ≤ |u| := by
      dsimp only [s] at ht
      rw [abs_le]
      rcases le_total 0 u with hu | hu
      · have hmin : min 0 u = 0 := min_eq_left hu
        have hmax : max 0 u = u := max_eq_right hu
        rw [hmin, hmax] at ht
        rw [abs_of_nonneg hu]
        constructor <;> linarith [ht.1, ht.2]
      · have hmin : min 0 u = u := min_eq_right hu
        have hmax : max 0 u = 0 := max_eq_left hu
        rw [hmin, hmax] at ht
        rw [abs_of_nonpos hu]
        constructor <;> linarith [ht.1, ht.2]
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hDeriv t (hs_sub ht)).hasDerivWithinAt)
    hs_bound
    (convex_Icc _ _)
    ⟨min_le_left 0 u, le_max_left 0 u⟩
    ⟨min_le_right 0 u, le_max_right 0 u⟩
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hsq : 5 * |u| * |u| = 5 * u ^ 2 := by
    rw [mul_assoc, ← sq, sq_abs]
  linarith

private lemma sph_equilat_local_deficit_bound {K h : ℝ} (hK : 0 < K) (hh : 0 < h)
    (hx : h * Real.sqrt K < Real.pi / 2) :
    Real.cos (sphEquilatAngle K h) =
      Real.cos (h * Real.sqrt K) / (1 + Real.cos (h * Real.sqrt K)) ∧
    sphVertexExcess K h = 2 * K * sphEquilatArea K h ∧
    |sphVertexExcess K h - K * dualArea2D h| ≤ 6 * K ^ 2 * h ^ 4 := by
  set x := h * Real.sqrt K
  have hx_pos : 0 < x := mul_pos hh (Real.sqrt_pos.mpr hK)
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩
  have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
  have h1c_pos : 1 < 1 + Real.cos x := by linarith
  set q := Real.cos x / (1 + Real.cos x)
  have hq_lo : 0 < q := div_pos hcos_pos (by linarith)
  have hq_hi : q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcos_eq : Real.cos (sphEquilatAngle K h) = q :=
    Real.cos_arccos (by linarith) (by linarith)
  have hexcess_area : sphVertexExcess K h = 2 * K * sphEquilatArea K h := by
    unfold sphVertexExcess sphEquilatArea
    have hK0 : K ≠ 0 := ne_of_gt hK
    field_simp [hK0]
    ring
  set u := q - 1 / 2
  have hu_lo : -(1 / 2 : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_hi : u ≤ 1 / 4 := by dsimp only [u]; linarith
  have hu_eq : u = -(1 - Real.cos x) / (2 * (1 + Real.cos x)) := by
    dsimp only [u, q]
    field_simp [ne_of_gt (by linarith : 0 < 1 + Real.cos x)]
    ring
  obtain ⟨ht2, ht4, _⟩ := cos_taylor_bounds_all x
  have h1c_ge1 : (1 : ℝ) ≤ 1 + Real.cos x := by linarith
  have hu_abs : |u| ≤ x ^ 2 / 4 := by
    rw [hu_eq, abs_div, abs_neg, abs_of_nonneg (sub_nonneg.mpr hcos_le),
      abs_of_pos (by linarith : 0 < 2 * (1 + Real.cos x))]
    have hnum : 1 - Real.cos x ≤ x ^ 2 / 2 := by linarith
    have hden : (2 : ℝ) ≤ 2 * (1 + Real.cos x) := by linarith
    calc
      (1 - Real.cos x) / (2 * (1 + Real.cos x)) ≤ (x ^ 2 / 2) / 2 :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = x ^ 2 / 4 := by ring
  have hu_quad : |u + x ^ 2 / 8| ≤ x ^ 4 / 12 := by
    have hrew : u + x ^ 2 / 8 =
        (4 * (x ^ 2 / 2 - (1 - Real.cos x)) - x ^ 2 * (1 - Real.cos x)) /
          (8 * (1 + Real.cos x)) := by
      rw [hu_eq]
      field_simp [ne_of_gt (by linarith : 0 < 1 + Real.cos x)]
      ring
    rw [hrew, abs_div, abs_of_pos (by linarith : 0 < 8 * (1 + Real.cos x))]
    have hnum1 : x ^ 2 / 2 - (1 - Real.cos x) ≤ x ^ 4 / 24 := by linarith
    have hnum2 : 0 ≤ x ^ 2 * (1 - Real.cos x) := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hcos_le)
    have hnum3 : x ^ 2 * (1 - Real.cos x) ≤ x ^ 2 * (x ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
    have habs_num : |4 * (x ^ 2 / 2 - (1 - Real.cos x)) - x ^ 2 * (1 - Real.cos x)| ≤
        (2 / 3 : ℝ) * x ^ 4 := by
      rw [abs_le]
      constructor <;> nlinarith
    calc
      |4 * (x ^ 2 / 2 - (1 - Real.cos x)) - x ^ 2 * (1 - Real.cos x)| / (8 * (1 + Real.cos x))
          ≤ ((2 / 3 : ℝ) * x ^ 4) / 8 :=
            div_le_div₀ (by positivity) habs_num (by norm_num) (by linarith)
      _ = x ^ 4 / 12 := by ring
  have harc := arccos_half_taylor_bound hu_lo hu_hi
  have h12u : 1 / 2 + u = q := by ring
  rw [h12u] at harc
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ge : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2s3_le : 2 / Real.sqrt 3 ≤ 2 := by
    rw [div_le_iff₀ hs3_pos]
    linarith
  have hangle : |(sphEquilatAngle K h - Real.pi / 3) - (Real.sqrt 3 / 12) * x ^ 2| ≤ x ^ 4 := by
    have hdecomp :
        (sphEquilatAngle K h - Real.pi / 3) - (Real.sqrt 3 / 12) * x ^ 2 =
          ((Real.arccos q - Real.pi / 3) + (2 / Real.sqrt 3) * u) -
            (2 / Real.sqrt 3) * (u + x ^ 2 / 8) := by
      have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hcoeff : (2 / Real.sqrt 3) * (x ^ 2 / 8) = (Real.sqrt 3 / 12) * x ^ 2 := by
        field_simp [ne_of_gt hs3_pos]
        nlinarith [hs3_sq]
      unfold sphEquilatAngle
      linarith
    rw [hdecomp]
    have htri := abs_sub ((Real.arccos q - Real.pi / 3) + (2 / Real.sqrt 3) * u)
      ((2 / Real.sqrt 3) * (u + x ^ 2 / 8))
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt 3)] at htri
    have hu2 : u ^ 2 ≤ x ^ 4 / 16 := by
      have h1 : |u| ^ 2 ≤ (x ^ 2 / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
      rw [sq_abs] at h1
      linarith
    have hterm2 : (2 / Real.sqrt 3) * |u + x ^ 2 / 8| ≤ 2 * (x ^ 4 / 12) :=
      mul_le_mul h2s3_le hu_quad (abs_nonneg _) (by norm_num)
    linarith
  have hx2 : x ^ 2 = K * h ^ 2 := by
    dsimp only [x]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hK)]
    ring
  have hx4 : x ^ 4 = K ^ 2 * h ^ 4 := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (K * h ^ 2) ^ 2 := by rw [hx2]
      _ = K ^ 2 * h ^ 4 := by ring
  have hmain : |sphVertexExcess K h - K * dualArea2D h| ≤ 6 * K ^ 2 * h ^ 4 := by
    have heq : sphVertexExcess K h - K * dualArea2D h =
        6 * ((sphEquilatAngle K h - Real.pi / 3) - (Real.sqrt 3 / 12) * x ^ 2) := by
      unfold sphVertexExcess dualArea2D
      rw [hx2]
      ring
    have h6x4 : 6 * K ^ 2 * h ^ 4 = 6 * x ^ 4 := by rw [hx4]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), h6x4]
    linarith
  exact ⟨hcos_eq, hexcess_area, hmain⟩

private lemma nonneg_of_deriv_nonneg_on_unit {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hDeriv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hNonneg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ f x := by
  intro x hx0 hx1
  rcases eq_or_lt_of_le hx0 with rfl | hPos
  · linarith
  · have hCont : ContinuousOn f (Set.Icc 0 x) :=
      (continuous_iff_continuousAt.mpr fun y => (hDeriv y).continuousAt).continuousOn
    obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope f f' hPos hCont (fun y _ => hDeriv y)
    have hfx : f x = x * f' c := by
      rw [hf0, sub_zero, sub_zero] at hSlope
      have hx0' : x ≠ 0 := ne_of_gt hPos
      field_simp [hx0'] at hSlope
      linarith
    rw [hfx]
    exact mul_nonneg (le_of_lt hPos) (hNonneg c (le_of_lt hc.1) (le_trans (le_of_lt hc.2) hx1))

private lemma cosh_taylor_bounds_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (Real.cosh x - 1) - x ^ 2 / 2 ∧
    (Real.cosh x - 1) - x ^ 2 / 2 ≤ x ^ 4 / 12 ∧
    Real.cosh x ≤ 1 + x ^ 2 := by
  have h0 : ∀ y : ℝ, 0 ≤ y → 0 ≤ Real.cosh y - 1 := fun y _ => by
    linarith [Real.one_le_cosh y]
  have hd_cosh1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => Real.cosh t - 1) (Real.sinh y) y := by
    intro y
    simpa using (Real.hasDerivAt_cosh y).fun_sub (hasDerivAt_const y (1 : ℝ))
  have hd_sinh1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => Real.sinh t - t) (Real.cosh y - 1) y := by
    intro y
    exact (Real.hasDerivAt_sinh y).fun_sub (hasDerivAt_id y)
  have hd_pow2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
    intro y
    convert (hasDerivAt_pow 2 y).div_const 2 using 1
    ring
  have hd_sq : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    intro y
    convert hasDerivAt_pow 2 y using 1
    ring
  have hd_pow3 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 3 / 3) (y ^ 2) y := by
    intro y
    convert (hasDerivAt_pow 3 y).div_const 3 using 1
    ring
  have hd_pow4 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 4 / 12) (y ^ 3 / 3) y := by
    intro y
    convert (hasDerivAt_pow 4 y).div_const 12 using 1
    ring
  have h1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ Real.sinh y - y :=
    nonneg_of_deriv_nonneg_from_zero (by simp) hd_sinh1 h0
  have h2 : ∀ y : ℝ, 0 ≤ y → 0 ≤ (Real.cosh y - 1) - y ^ 2 / 2 :=
    nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => (hd_cosh1 y).fun_sub (hd_pow2 y)) h1
  have hu0 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ 2 - Real.cosh y := by
    intro y hy0 hy1
    rw [Real.cosh_eq]
    have he1 : Real.exp y ≤ Real.exp 1 := Real.exp_le_exp.mpr hy1
    have he1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp (-y) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hu1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ 2 * y - Real.sinh y := by
    refine nonneg_of_deriv_nonneg_on_unit (by simp) (fun y => ?_) hu0
    simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).fun_sub (Real.hasDerivAt_sinh y)
  have hu2 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ y ^ 2 - (Real.cosh y - 1) :=
    nonneg_of_deriv_nonneg_on_unit (by simp) (fun y => (hd_sq y).fun_sub (hd_cosh1 y)) hu1
  have hu3 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ y ^ 3 / 3 - (Real.sinh y - y) :=
    nonneg_of_deriv_nonneg_on_unit (by simp) (fun y => (hd_pow3 y).fun_sub (hd_sinh1 y)) hu2
  have hu4 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ y ^ 4 / 12 - ((Real.cosh y - 1) - y ^ 2 / 2) :=
    nonneg_of_deriv_nonneg_on_unit (by simp)
      (fun y => (hd_pow4 y).fun_sub ((hd_cosh1 y).fun_sub (hd_pow2 y))) hu3
  exact ⟨h2 x hx0, sub_nonneg.mp (hu4 x hx0 hx1), by linarith [hu2 x hx0 hx1]⟩

private lemma hyp_equilat_local_deficit_bound {K h : ℝ} (hK : 0 < K) (hh : 0 < h)
    (hx : h * Real.sqrt K ≤ 1) :
    Real.cos (hypEquilatAngle K h) =
      Real.cosh (h * Real.sqrt K) / (1 + Real.cosh (h * Real.sqrt K)) ∧
    hypVertexExcess K h = -2 * K * hypEquilatArea K h ∧
    |hypVertexExcess K h - (-K) * dualArea2D h| ≤ 6 * K ^ 2 * h ^ 4 := by
  set x := h * Real.sqrt K
  have hx_pos : 0 < x := mul_pos hh (Real.sqrt_pos.mpr hK)
  obtain ⟨hcLo, hcHi, hcosh_le⟩ := cosh_taylor_bounds_unit (le_of_lt hx_pos) hx
  have hcosh_ge : 1 ≤ Real.cosh x := Real.one_le_cosh x
  set q := Real.cosh x / (1 + Real.cosh x)
  have hq_lo : 1 / 2 ≤ q := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith)]
    linarith
  have hq_hi : q ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]
    have hx2_le : x ^ 2 ≤ 1 := by nlinarith
    linarith
  have hcos_eq : Real.cos (hypEquilatAngle K h) = q :=
    Real.cos_arccos (by linarith) (by linarith)
  have hexcess_area : hypVertexExcess K h = -2 * K * hypEquilatArea K h := by
    unfold hypVertexExcess hypEquilatArea
    have hK0 : K ≠ 0 := ne_of_gt hK
    field_simp [hK0]
    ring
  set u := q - 1 / 2
  have hu_lo : -(1 / 2 : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_hi : u ≤ 1 / 4 := by dsimp only [u]; linarith
  have hu_eq : u = (Real.cosh x - 1) / (2 * (1 + Real.cosh x)) := by
    dsimp only [u, q]
    field_simp [ne_of_gt (by linarith : 0 < 1 + Real.cosh x)]
    ring
  have hu_abs : |u| ≤ x ^ 2 / 4 := by
    rw [hu_eq, abs_div, abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
    exact div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
  have hu_quad : |u - x ^ 2 / 8| ≤ x ^ 4 / 12 := by
    have hrew : u - x ^ 2 / 8 =
        (4 * ((Real.cosh x - 1) - x ^ 2 / 2) - x ^ 2 * (Real.cosh x - 1)) /
          (8 * (1 + Real.cosh x)) := by
      rw [hu_eq]
      field_simp [ne_of_gt (by linarith : 0 < 1 + Real.cosh x)]
      ring
    rw [hrew, abs_div, abs_of_pos (by linarith : 0 < 8 * (1 + Real.cosh x))]
    have hprod_nn : 0 ≤ x ^ 2 * (Real.cosh x - 1) := mul_nonneg (sq_nonneg x) (by linarith)
    have hprod_le : x ^ 2 * (Real.cosh x - 1) ≤ x ^ 4 := by
      have := mul_le_mul_of_nonneg_left (by linarith : Real.cosh x - 1 ≤ x ^ 2) (sq_nonneg x)
      linarith
    have habs_num : |4 * ((Real.cosh x - 1) - x ^ 2 / 2) - x ^ 2 * (Real.cosh x - 1)| ≤
        (4 / 3 : ℝ) * x ^ 4 := by
      rw [abs_le]
      constructor <;> linarith
    have hstep := div_le_div₀ (by positivity : 0 ≤ (4 / 3 : ℝ) * x ^ 4)
      habs_num (by norm_num : (0 : ℝ) < 16) (by linarith : (16 : ℝ) ≤ 8 * (1 + Real.cosh x))
    have hsimp : ((4 / 3 : ℝ) * x ^ 4) / 16 = x ^ 4 / 12 := by ring
    linarith
  have harc := arccos_half_taylor_bound hu_lo hu_hi
  have h12u : 1 / 2 + u = q := by dsimp only [u]; ring
  rw [h12u] at harc
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ge : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2s3_le : 2 / Real.sqrt 3 ≤ 2 := by
    rw [div_le_iff₀ hs3_pos]
    linarith
  have hangle : |(hypEquilatAngle K h - Real.pi / 3) + (Real.sqrt 3 / 12) * x ^ 2| ≤ x ^ 4 := by
    have hdecomp :
        (hypEquilatAngle K h - Real.pi / 3) + (Real.sqrt 3 / 12) * x ^ 2 =
          ((Real.arccos q - Real.pi / 3) + (2 / Real.sqrt 3) * u) -
            (2 / Real.sqrt 3) * (u - x ^ 2 / 8) := by
      have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hcoeff : (2 / Real.sqrt 3) * (x ^ 2 / 8) = (Real.sqrt 3 / 12) * x ^ 2 := by
        field_simp [ne_of_gt hs3_pos]
        nlinarith [hs3_sq]
      unfold hypEquilatAngle
      linarith
    rw [hdecomp]
    have htri := abs_sub ((Real.arccos q - Real.pi / 3) + (2 / Real.sqrt 3) * u)
      ((2 / Real.sqrt 3) * (u - x ^ 2 / 8))
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt 3)] at htri
    have hu2 : u ^ 2 ≤ x ^ 4 / 16 := by
      have h1 : |u| ^ 2 ≤ (x ^ 2 / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
      rw [sq_abs] at h1
      linarith
    have hterm2 : (2 / Real.sqrt 3) * |u - x ^ 2 / 8| ≤ 2 * (x ^ 4 / 12) :=
      mul_le_mul h2s3_le hu_quad (abs_nonneg _) (by norm_num)
    linarith
  have hx2 : x ^ 2 = K * h ^ 2 := by
    dsimp only [x]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hK)]
    ring
  have hx4 : x ^ 4 = K ^ 2 * h ^ 4 := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (K * h ^ 2) ^ 2 := by rw [hx2]
      _ = K ^ 2 * h ^ 4 := by ring
  have hmain : |hypVertexExcess K h - (-K) * dualArea2D h| ≤ 6 * K ^ 2 * h ^ 4 := by
    have heq : hypVertexExcess K h - (-K) * dualArea2D h =
        6 * ((hypEquilatAngle K h - Real.pi / 3) + (Real.sqrt 3 / 12) * x ^ 2) := by
      unfold hypVertexExcess dualArea2D
      rw [hx2]
      ring
    have h6x4 : 6 * K ^ 2 * h ^ 4 = 6 * x ^ 4 := by rw [hx4]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), h6x4]
    linarith
  exact ⟨hcos_eq, hexcess_area, hmain⟩

private lemma chord_sq_diff_bounds {x y : ℝ} (hy_nn : 0 ≤ y) (hy_le_x : y ≤ x)
    (hcos_y : Real.cos y = (1 + (Real.cos x) ^ 2) / 2) :
    0 ≤ x ^ 2 - y ^ 2 ∧
    x ^ 2 - y ^ 2 ≤ x ^ 4 / 3 ∧
    |(x ^ 2 / 2 - y ^ 2 / 2) - x ^ 4 / 8| ≤ x ^ 6 / 16 := by
  have h1m_cosy : 1 - Real.cos y = (1 - Real.cos (2 * x)) / 4 := by
    rw [hcos_y, Real.cos_two_mul]
    ring
  obtain ⟨h2y, h4y, h6y⟩ := cos_taylor_bounds_all y
  obtain ⟨_, h4_2x, h6_2x⟩ := cos_taylor_bounds_all (2 * x)
  have hsin_lo : x ^ 2 / 2 - x ^ 4 / 6 ≤ 1 - Real.cos y := by
    rw [h1m_cosy]
    linarith only [h4_2x]
  have hsin_hi : 1 - Real.cos y ≤ x ^ 2 / 2 - x ^ 4 / 6 + x ^ 6 / 45 := by
    rw [h1m_cosy]
    linarith only [h6_2x]
  have hy2_le_x2 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy_nn hy_le_x 2
  have hdiff_nn : 0 ≤ x ^ 2 - y ^ 2 := by linarith only [hy2_le_x2]
  have hdiff_le : x ^ 2 - y ^ 2 ≤ x ^ 4 / 3 := by linarith only [h2y, hsin_lo]
  have hxy4_lo : 0 ≤ x ^ 4 - y ^ 4 := by
    have hfac : x ^ 4 - y ^ 4 = (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) := by ring
    rw [hfac]
    exact mul_nonneg hdiff_nn (by positivity)
  have hxy4_hi : x ^ 4 - y ^ 4 ≤ (2 / 3 : ℝ) * x ^ 6 := by
    have hfac : x ^ 4 - y ^ 4 = (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) := by ring
    rw [hfac]
    have hsum : x ^ 2 + y ^ 2 ≤ 2 * x ^ 2 := by linarith only [hy2_le_x2]
    have hmul := mul_le_mul hdiff_le hsum (by positivity) (by positivity)
    have heq : (x ^ 4 / 3) * (2 * x ^ 2) = (2 / 3 : ℝ) * x ^ 6 := by ring
    linarith only [hmul, heq]
  have hy6_le : y ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ hy_nn hy_le_x 6
  have hcore : |(x ^ 2 / 2 - y ^ 2 / 2) - x ^ 4 / 8| ≤ x ^ 6 / 16 := by
    have hrew : (x ^ 2 / 2 - y ^ 2 / 2) - x ^ 4 / 8 =
        ((x ^ 2 / 2 - x ^ 4 / 6) - (1 - Real.cos y)) +
        ((1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24)) +
        (x ^ 4 - y ^ 4) / 24 := by ring
    rw [hrew, abs_le]
    have hx6_nn : 0 ≤ x ^ 6 := by positivity
    constructor
    · linarith only [hsin_hi, h4y, hxy4_lo, hx6_nn]
    · linarith only [hsin_lo, h6y, hy6_le, hxy4_hi, hx6_nn]
  exact ⟨hdiff_nn, hdiff_le, hcore⟩

private lemma regge_flat_star_unit_bound {x : ℝ} (hx_pos : 0 < x) (hx1 : x ≤ 1) :
    |(Real.pi / 3 -
        Real.arccos (1 - (Real.arccos ((1 + (Real.cos x) ^ 2) / 2)) ^ 2 / (2 * x ^ 2))) -
      (Real.sqrt 3 / 12) * x ^ 2| ≤ (1 / 3 : ℝ) * x ^ 4 := by
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
  have hx4_le2 : x ^ 4 ≤ x ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hx2_le1 (sq_nonneg x)
    linarith only [hmul]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos_x_lt1 : Real.cos x < 1 := by
    have h0 := (cos_taylor_bounds_all x).2.1
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    linarith only [h0, hx4_le2, hx2_pos]
  have hcos_x_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hpi, hx_pos], by linarith only [hpi, hx1]⟩
  let cval : ℝ := (1 + (Real.cos x) ^ 2) / 2
  have hcval_gt : Real.cos x < cval := by
    dsimp only [cval]
    have hsq : 0 < (1 - Real.cos x) ^ 2 := sq_pos_of_pos (by linarith only [hcos_x_lt1])
    linarith only [hsq]
  have hcval_lt1 : cval < 1 := by
    dsimp only [cval]
    have hsq : (Real.cos x) ^ 2 < 1 := by nlinarith only [hcos_x_pos, hcos_x_lt1]
    linarith only [hsq]
  let y : ℝ := Real.arccos cval
  have hcos_y : Real.cos y = cval :=
    Real.cos_arccos (by linarith only [hcos_x_pos, hcval_gt]) (le_of_lt hcval_lt1)
  have hy_nn : 0 ≤ y := Real.arccos_nonneg cval
  have hy_le_x : y ≤ x := by
    have hx_arc : Real.arccos (Real.cos x) = x :=
      Real.arccos_cos (le_of_lt hx_pos) (by linarith only [hpi, hx1])
    rw [← hx_arc]
    exact Real.arccos_le_arccos (le_of_lt hcval_gt)
  obtain ⟨hdiff_nn, hdiff_le, hcore⟩ := chord_sq_diff_bounds hy_nn hy_le_x hcos_y
  let u : ℝ := (x ^ 2 - y ^ 2) / (2 * x ^ 2)
  have harg_eq : 1 - y ^ 2 / (2 * x ^ 2) = 1 / 2 + u := by
    dsimp only [u]
    have hx0 : x ≠ 0 := ne_of_gt hx_pos
    field_simp [hx0]
    ring
  have hu_nn : 0 ≤ u := div_nonneg hdiff_nn (by positivity)
  have hu_lo : -(1 / 2 : ℝ) ≤ u := by linarith only [hu_nn]
  have hu_le : u ≤ x ^ 2 / 6 := by
    dsimp only [u]
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * x ^ 2) (by norm_num : (0 : ℝ) < 6)]
    have hx4_eq : x ^ 2 * (2 * x ^ 2) = 2 * x ^ 4 := by ring
    linarith only [hdiff_le, hx4_eq]
  have hu_hi : u ≤ 1 / 4 := by linarith only [hu_le, hx2_le1]
  have hu_quad : |u - x ^ 2 / 8| ≤ x ^ 4 / 16 := by
    have hrew : u - x ^ 2 / 8 = ((x ^ 2 / 2 - y ^ 2 / 2) - x ^ 4 / 8) / x ^ 2 := by
      dsimp only [u]
      have hx0 : x ≠ 0 := ne_of_gt hx_pos
      field_simp [hx0]
    rw [hrew, abs_div, abs_of_pos (sq_pos_of_pos hx_pos)]
    have hdiv := div_le_div_of_nonneg_right hcore (sq_nonneg x)
    have hsimp : x ^ 6 / 16 / x ^ 2 = x ^ 4 / 16 := by
      have hx0 : x ≠ 0 := ne_of_gt hx_pos
      field_simp [hx0]
    linarith only [hdiv, hsimp]
  have harc := arccos_half_taylor_bound hu_lo hu_hi
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ge : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2s3_le : 2 / Real.sqrt 3 ≤ 2 := by
    rw [div_le_iff₀ hs3_pos]
    linarith only [hs3_ge]
  have hcoeff : (2 / Real.sqrt 3) * (x ^ 2 / 8) = (Real.sqrt 3 / 12) * x ^ 2 := by
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [ne_of_gt hs3_pos]
    nlinarith only [hs3_sq]
  have hdecomp :
      (Real.pi / 3 - Real.arccos (1 - y ^ 2 / (2 * x ^ 2))) - (Real.sqrt 3 / 12) * x ^ 2 =
        -((Real.arccos (1 / 2 + u) - Real.pi / 3) + (2 / Real.sqrt 3) * u) +
          (2 / Real.sqrt 3) * (u - x ^ 2 / 8) := by
    rw [harg_eq]
    linarith only [hcoeff]
  change |(Real.pi / 3 - Real.arccos (1 - y ^ 2 / (2 * x ^ 2))) - (Real.sqrt 3 / 12) * x ^ 2| ≤
    (1 / 3 : ℝ) * x ^ 4
  rw [hdecomp]
  have htri := abs_add_le
    (-((Real.arccos (1 / 2 + u) - Real.pi / 3) + (2 / Real.sqrt 3) * u))
    ((2 / Real.sqrt 3) * (u - x ^ 2 / 8))
  rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt 3)] at htri
  have hu2 : u ^ 2 ≤ x ^ 4 / 36 := by
    have h1 : u ^ 2 ≤ (x ^ 2 / 6) ^ 2 := pow_le_pow_left₀ hu_nn hu_le 2
    have hsq : (x ^ 2 / 6) ^ 2 = x ^ 4 / 36 := by ring
    linarith only [h1, hsq]
  have hterm2 : (2 / Real.sqrt 3) * |u - x ^ 2 / 8| ≤ 2 * (x ^ 4 / 16) :=
    mul_le_mul h2s3_le hu_quad (abs_nonneg _) (by norm_num)
  have hx4_nn : 0 ≤ x ^ 4 := by positivity
  linarith only [htri, harc, hu2, hterm2, hx4_nn]

private lemma regge_flat_star_local_deficit_bound {K h : ℝ} (hK : 0 < K) (hh : 0 < h)
    (hx : h * Real.sqrt K ≤ 1) :
    |reggeVertexDeficit K h - K * dualArea2D h| ≤ 2 * K ^ 2 * h ^ 4 := by
  have hx_pos : 0 < h * Real.sqrt K := mul_pos hh (Real.sqrt_pos.mpr hK)
  have hunit := regge_flat_star_unit_bound hx_pos hx
  have hchord_ratio :
      (sphChordLength K h) ^ 2 / (2 * h ^ 2) =
        (Real.arccos ((1 + (Real.cos (h * Real.sqrt K)) ^ 2) / 2)) ^ 2 /
          (2 * (h * Real.sqrt K) ^ 2) := by
    unfold sphChordLength
    have hsK : Real.sqrt K ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK)
    have hh0 : h ≠ 0 := ne_of_gt hh
    field_simp [hsK, hh0]
  have hx2 : (h * Real.sqrt K) ^ 2 = K * h ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hK)]
    ring
  have hx4 : (h * Real.sqrt K) ^ 4 = K ^ 2 * h ^ 4 := by
    calc
      (h * Real.sqrt K) ^ 4 = ((h * Real.sqrt K) ^ 2) ^ 2 := by ring
      _ = (K * h ^ 2) ^ 2 := by rw [hx2]
      _ = K ^ 2 * h ^ 4 := by ring
  have hregge : reggeFlatStarAngle K h =
      Real.arccos
        (1 - (Real.arccos ((1 + (Real.cos (h * Real.sqrt K)) ^ 2) / 2)) ^ 2 /
          (2 * (h * Real.sqrt K) ^ 2)) := by
    unfold reggeFlatStarAngle
    rw [hchord_ratio]
  have heq : reggeVertexDeficit K h - K * dualArea2D h =
      6 * ((Real.pi / 3 - reggeFlatStarAngle K h) -
        (Real.sqrt 3 / 12) * (h * Real.sqrt K) ^ 2) := by
    unfold reggeVertexDeficit dualArea2D
    rw [hx2]
    ring
  rw [heq, hregge, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have h2x4 : 2 * K ^ 2 * h ^ 4 = 6 * ((1 / 3 : ℝ) * (h * Real.sqrt K) ^ 4) := by
    rw [hx4]
    ring
  rw [h2x4]
  linarith only [hunit]

private lemma tendsto_zero_of_eventually_le_const_mul_sq {f : ℝ → ℝ} {L C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (hbound : ∀ h : ℝ, 0 < h → h < δ → |f h - L| ≤ C * h ^ 2) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := min δ (Real.sqrt (ε / (C + 1)))
  have hη : 0 < η := lt_min hδ (Real.sqrt_pos.mpr (div_pos hε (by linarith)))
  refine ⟨η, hη, ?_⟩
  intro h hh_pos hh_dist
  have hh_lt_η : h < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
    exact hh_dist
  have hh_lt_δ : h < δ := lt_of_lt_of_le hh_lt_η (min_le_left _ _)
  have hh_lt_sq : h < Real.sqrt (ε / (C + 1)) := lt_of_lt_of_le hh_lt_η (min_le_right _ _)
  have hsq : h ^ 2 < ε / (C + 1) := by
    have h1 : h ^ 2 < (Real.sqrt (ε / (C + 1))) ^ 2 :=
      pow_lt_pow_left₀ hh_lt_sq (le_of_lt hh_pos) (by norm_num)
    rwa [Real.sq_sqrt (le_of_lt (div_pos hε (by linarith)))] at h1
  rw [Real.dist_eq]
  have hb := hbound h hh_pos hh_lt_δ
  have hstep : C * h ^ 2 < ε := by
    have h1 : C * h ^ 2 ≤ (C + 1) * h ^ 2 := by nlinarith [sq_nonneg h]
    have h2 : (C + 1) * h ^ 2 < (C + 1) * (ε / (C + 1)) :=
      mul_lt_mul_of_pos_left hsq (by linarith)
    have h3 : (C + 1) * (ε / (C + 1)) = ε := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < C + 1)]
    linarith
  linarith

private lemma cms_4d_global_bound {ι : Type*} [Fintype ι] (Q : CellDecomposition4D ι)
    {θ₀ Cfat : ℝ} (hθ : 0 < θ₀) (hC : 0 ≤ Cfat) (hh : 0 < Q.meshSize)
    (hfat : ∀ i : ι, θ₀ * Q.meshSize ^ 4 ≤ Q.cellVolume i)
    (hlocal : ∀ i : ι, |Q.hingeArea i * Q.hingeDeficit i -
        (1 / 2 : ℝ) * Q.cellCurvatureIntegral i| ≤ Cfat * Q.meshSize ^ 6) :
    |reggeAction4D Q - (1 / 2 : ℝ) * totalScalarCurvature4D Q| ≤
      (Cfat * totalVolume4D Q / θ₀) * Q.meshSize ^ 2 := by
  have hcard_bound : (Fintype.card ι : ℝ) * (θ₀ * Q.meshSize ^ 4) ≤ totalVolume4D Q := by
    calc
      (Fintype.card ι : ℝ) * (θ₀ * Q.meshSize ^ 4)
          = ∑ _i : ι, θ₀ * Q.meshSize ^ 4 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : ι, Q.cellVolume i := Finset.sum_le_sum fun i _ => hfat i
      _ = totalVolume4D Q := rfl
  have hrew : reggeAction4D Q - (1 / 2 : ℝ) * totalScalarCurvature4D Q =
      ∑ i : ι, (Q.hingeArea i * Q.hingeDeficit i - (1 / 2 : ℝ) * Q.cellCurvatureIntegral i) := by
    unfold reggeAction4D totalScalarCurvature4D
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hrew]
  calc
    |∑ i : ι, (Q.hingeArea i * Q.hingeDeficit i - (1 / 2 : ℝ) * Q.cellCurvatureIntegral i)|
        ≤ ∑ i : ι, |Q.hingeArea i * Q.hingeDeficit i - (1 / 2 : ℝ) * Q.cellCurvatureIntegral i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, Cfat * Q.meshSize ^ 6 := Finset.sum_le_sum fun i _ => hlocal i
    _ = (Fintype.card ι : ℝ) * (Cfat * Q.meshSize ^ 6) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((Fintype.card ι : ℝ) * (θ₀ * Q.meshSize ^ 4)) * ((Cfat / θ₀) * Q.meshSize ^ 2) := by
          have hθ0 : θ₀ ≠ 0 := ne_of_gt hθ
          field_simp [hθ0]
    _ ≤ totalVolume4D Q * ((Cfat / θ₀) * Q.meshSize ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_bound (by positivity)
    _ = (Cfat * totalVolume4D Q / θ₀) * Q.meshSize ^ 2 := by ring

private lemma cms_4d_lipschitz_global_bound {ι : Type*} [Fintype ι] (Q : CellDecomposition4D ι)
    {θ₀ Cfat L : ℝ} (Rsample : ι → ℝ)
    (hθ : 0 < θ₀) (hC : 0 ≤ Cfat) (_hL : 0 ≤ L) (hh : 0 < Q.meshSize)
    (hfat : ∀ i : ι, θ₀ * Q.meshSize ^ 4 ≤ Q.cellVolume i)
    (hLip : ∀ i : ι, |Q.cellCurvatureIntegral i - Rsample i * Q.cellVolume i| ≤
        L * Q.meshSize * Q.cellVolume i)
    (hlocal : ∀ i : ι, |Q.hingeArea i * Q.hingeDeficit i -
        (1 / 2 : ℝ) * (Rsample i * Q.cellVolume i)| ≤ Cfat * Q.meshSize ^ 6) :
    |reggeAction4D Q - (1 / 2 : ℝ) * totalScalarCurvature4D Q| ≤
      (1 / 2 : ℝ) * L * totalVolume4D Q * Q.meshSize +
        (Cfat * totalVolume4D Q / θ₀) * Q.meshSize ^ 2 := by
  have hQ' : |reggeAction4D Q - (1 / 2 : ℝ) * ∑ i : ι, Rsample i * Q.cellVolume i| ≤
      (Cfat * totalVolume4D Q / θ₀) * Q.meshSize ^ 2 := by
    let Q' : CellDecomposition4D ι :=
      { meshSize := Q.meshSize
        hingeArea := Q.hingeArea
        hingeDeficit := Q.hingeDeficit
        cellVolume := Q.cellVolume
        cellCurvatureIntegral := fun i => Rsample i * Q.cellVolume i }
    exact cms_4d_global_bound Q' hθ hC hh hfat hlocal
  have hRdiff :
      |(1 / 2 : ℝ) * (∑ i : ι, Rsample i * Q.cellVolume i) -
          (1 / 2 : ℝ) * totalScalarCurvature4D Q| ≤
        (1 / 2 : ℝ) * L * totalVolume4D Q * Q.meshSize := by
    have hrew : (1 / 2 : ℝ) * (∑ i : ι, Rsample i * Q.cellVolume i) -
          (1 / 2 : ℝ) * totalScalarCurvature4D Q =
        (1 / 2 : ℝ) * ∑ i : ι, (Rsample i * Q.cellVolume i - Q.cellCurvatureIntegral i) := by
      unfold totalScalarCurvature4D
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |∑ i : ι, (Rsample i * Q.cellVolume i - Q.cellCurvatureIntegral i)| ≤
        L * Q.meshSize * totalVolume4D Q := by
      calc
        |∑ i : ι, (Rsample i * Q.cellVolume i - Q.cellCurvatureIntegral i)|
            ≤ ∑ i : ι, |Rsample i * Q.cellVolume i - Q.cellCurvatureIntegral i| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, L * Q.meshSize * Q.cellVolume i := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_sub_comm]
              exact hLip i
        _ = L * Q.meshSize * totalVolume4D Q := by
              unfold totalVolume4D
              rw [← Finset.mul_sum]
    linarith
  have htri : |reggeAction4D Q - (1 / 2 : ℝ) * totalScalarCurvature4D Q| ≤
      |reggeAction4D Q - (1 / 2 : ℝ) * ∑ i : ι, Rsample i * Q.cellVolume i| +
        |(1 / 2 : ℝ) * (∑ i : ι, Rsample i * Q.cellVolume i) -
          (1 / 2 : ℝ) * totalScalarCurvature4D Q| := by
    have heq : reggeAction4D Q - (1 / 2 : ℝ) * totalScalarCurvature4D Q =
        (reggeAction4D Q - (1 / 2 : ℝ) * ∑ i : ι, Rsample i * Q.cellVolume i) +
          ((1 / 2 : ℝ) * (∑ i : ι, Rsample i * Q.cellVolume i) -
            (1 / 2 : ℝ) * totalScalarCurvature4D Q) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

/-- **Theorem 2 (Cheeger-Müller-Schrader Geodesic Curvature Convergence in 2D and 4D).**
    (1) Exact 2D spherical geodesic triangle law of cosines, Gauss-Bonnet excess
        `sphVertexExcess K h = 2 K A_sph(K, h)`, local `O(K² h⁴)` Voronoi error bound, and exact
        `O(K² Ω h²)` global covering bound for `0 < h √K < π / 2`;
    (2) Exact 2D flat geodesic-chord Regge vertex star deficit `ε_regge(K, h) = 2 π - 6 θ_flat(K, h)`
        on `S²(K)` satisfying `|ε_regge(K, h) - K A_dual(h)| ≤ 2 K² h⁴`, exact `O(K² Ω h²)` global
        covering bound, and continuous `Filter.Tendsto` convergence
        `∑_{v : Fin ⌊Ω / A_dual(h)⌋₊} ε_regge(K, h) → K Ω` as `h → 0⁺`;
    (3) Exact 2D hyperbolic geodesic equilateral triangle law of cosines and local `O(K² h⁴)`
        Gauss-Bonnet convergence to `(-K) A_dual(h)` on `H²(-K)`;
    (4) General 4D Cheeger-Müller-Schrader Regge action convergence on any fat 4D cell
        decomposition (`V_i ≥ θ₀ h⁴`): exact `O(h²)` bound `(C_fat V_total / θ₀) h²` under local
        `O(h⁶)` cell-integral defects, plus `O(h) + O(h²)` bound under `L`-Lipschitz point-sampled
        scalar curvature, and `Filter.Tendsto` to `(1 / 2) R_total` as `h → 0⁺`;
    (5) Unconditional 4D instantiation on the exact curved product manifold `S²(K₁) × S²(K₂)`
        (`R = 2 (K₁ + K₂)`, exact fatness `θ₀ = 3 / 4`): exact `O(h²)` global Regge action error
        bound and `Filter.Tendsto` convergence to `(K₁ + K₂) Ω₁ Ω₂ = (1 / 2) R V` with zero free
        hypotheses.

    Does not prove: Existence of uniformly fat geodesic triangulations on arbitrary inhomogeneous
    smooth 4-manifolds, curvature convergence in weak measure topologies against arbitrary `C^∞`
    test forms beyond scalar curvature integrals, or non-perturbative quantum Regge gravity. -/
theorem thm_cheeger_muller_schrader_geodesic_curvature_measure_convergence :
    (∀ (K h : ℝ), 0 < K → 0 < h → h * Real.sqrt K < Real.pi / 2 →
      Real.cos (sphEquilatAngle K h) =
        Real.cos (h * Real.sqrt K) / (1 + Real.cos (h * Real.sqrt K)) ∧
      sphVertexExcess K h = 2 * K * sphEquilatArea K h ∧
      |sphVertexExcess K h - K * dualArea2D h| ≤ 6 * K ^ 2 * h ^ 4) ∧
    (∀ (K Ω h : ℝ) (N : ℕ), 0 < K → 0 < Ω → 0 < h → h * Real.sqrt K ≤ 1 →
      (N : ℝ) * dualArea2D h = Ω →
      |reggeVertexDeficit K h - K * dualArea2D h| ≤ 2 * K ^ 2 * h ^ 4 ∧
      |(∑ _v : Fin N, reggeVertexDeficit K h) - K * Ω| ≤
        (4 / Real.sqrt 3) * K ^ 2 * Ω * h ^ 2) ∧
    (∀ (K Ω : ℝ), 0 < K → 0 < Ω →
      Tendsto (fun h : ℝ => ∑ _v : Fin (Nat.floor (Ω / dualArea2D h)), reggeVertexDeficit K h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (K * Ω))) ∧
    (∀ (K h : ℝ), 0 < K → 0 < h → h * Real.sqrt K ≤ 1 →
      Real.cos (hypEquilatAngle K h) =
        Real.cosh (h * Real.sqrt K) / (1 + Real.cosh (h * Real.sqrt K)) ∧
      hypVertexExcess K h = -2 * K * hypEquilatArea K h ∧
      |hypVertexExcess K h - (-K) * dualArea2D h| ≤ 6 * K ^ 2 * h ^ 4) ∧
    (∀ {ι : Type*} [Fintype ι] (Q : CellDecomposition4D ι) (θ₀ Cfat : ℝ),
      0 < θ₀ → 0 ≤ Cfat → 0 < Q.meshSize →
      (∀ i : ι, θ₀ * Q.meshSize ^ 4 ≤ Q.cellVolume i) →
      (∀ i : ι, |Q.hingeArea i * Q.hingeDeficit i -
          (1 / 2 : ℝ) * Q.cellCurvatureIntegral i| ≤ Cfat * Q.meshSize ^ 6) →
      |reggeAction4D Q - (1 / 2 : ℝ) * totalScalarCurvature4D Q| ≤
        (Cfat * totalVolume4D Q / θ₀) * Q.meshSize ^ 2) ∧
    (∀ {ι : Type*} [Fintype ι] (Q : CellDecomposition4D ι) (Rsample : ι → ℝ) (θ₀ Cfat L : ℝ),
      0 < θ₀ → 0 ≤ Cfat → 0 ≤ L → 0 < Q.meshSize →
      (∀ i : ι, θ₀ * Q.meshSize ^ 4 ≤ Q.cellVolume i) →
      (∀ i : ι, |Q.cellCurvatureIntegral i - Rsample i * Q.cellVolume i| ≤
          L * Q.meshSize * Q.cellVolume i) →
      (∀ i : ι, |Q.hingeArea i * Q.hingeDeficit i -
          (1 / 2 : ℝ) * (Rsample i * Q.cellVolume i)| ≤ Cfat * Q.meshSize ^ 6) →
      |reggeAction4D Q - (1 / 2 : ℝ) * totalScalarCurvature4D Q| ≤
        (1 / 2 : ℝ) * L * totalVolume4D Q * Q.meshSize +
          (Cfat * totalVolume4D Q / θ₀) * Q.meshSize ^ 2) ∧
    (∀ (K₁ K₂ Ω₁ Ω₂ h : ℝ) (N₁ N₂ : ℕ),
      0 < K₁ → 0 < K₂ → 0 < Ω₁ → 0 < Ω₂ → 0 < h →
      h * Real.sqrt K₁ ≤ 1 → h * Real.sqrt K₂ ≤ 1 →
      (N₁ : ℝ) * dualArea2D h = Ω₁ → (N₂ : ℝ) * dualArea2D h = Ω₂ →
      |reggeAction4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) -
          (1 / 2 : ℝ) * (2 * (K₁ + K₂)) * (Ω₁ * Ω₂)| ≤
        ((4 / Real.sqrt 3) * (K₁ ^ 2 + K₂ ^ 2) * (Ω₁ * Ω₂)) * h ^ 2) ∧
    (∀ (K₁ K₂ Ω₁ Ω₂ : ℝ), 0 < K₁ → 0 < K₂ → 0 < Ω₁ → 0 < Ω₂ →
      Tendsto
        (fun h : ℝ =>
          reggeAction4D
            (productS2S2ReggeDecomposition K₁ K₂ h
              (Nat.floor (Ω₁ / dualArea2D h)) (Nat.floor (Ω₂ / dualArea2D h))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 / 2 : ℝ) * (2 * (K₁ + K₂)) * (Ω₁ * Ω₂)))) := by
  have h1 : ∀ (K h : ℝ), 0 < K → 0 < h → h * Real.sqrt K < Real.pi / 2 →
      Real.cos (sphEquilatAngle K h) =
        Real.cos (h * Real.sqrt K) / (1 + Real.cos (h * Real.sqrt K)) ∧
      sphVertexExcess K h = 2 * K * sphEquilatArea K h ∧
      |sphVertexExcess K h - K * dualArea2D h| ≤ 6 * K ^ 2 * h ^ 4 :=
    fun K h hK hh hx => sph_equilat_local_deficit_bound hK hh hx
  have h2 : ∀ (K Ω h : ℝ) (N : ℕ), 0 < K → 0 < Ω → 0 < h → h * Real.sqrt K ≤ 1 →
      (N : ℝ) * dualArea2D h = Ω →
      |reggeVertexDeficit K h - K * dualArea2D h| ≤ 2 * K ^ 2 * h ^ 4 ∧
      |(∑ _v : Fin N, reggeVertexDeficit K h) - K * Ω| ≤
        (4 / Real.sqrt 3) * K ^ 2 * Ω * h ^ 2 := by
    intro K Ω h N hK hΩ hh hx hcov
    have hloc := regge_flat_star_local_deficit_bound hK hh hx
    refine ⟨hloc, ?_⟩
    have hsum : (∑ _v : Fin N, reggeVertexDeficit K h) - K * Ω =
        (N : ℝ) * (reggeVertexDeficit K h - K * dualArea2D h) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hcov]
      ring
    rw [hsum, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    have hN_eq : (N : ℝ) * h ^ 2 = (2 / Real.sqrt 3) * Ω := by
      unfold dualArea2D at hcov
      have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs3] at hcov ⊢
      linarith
    calc
      (N : ℝ) * |reggeVertexDeficit K h - K * dualArea2D h|
          ≤ (N : ℝ) * (2 * K ^ 2 * h ^ 4) :=
            mul_le_mul_of_nonneg_left hloc (Nat.cast_nonneg N)
      _ = ((N : ℝ) * h ^ 2) * (2 * K ^ 2 * h ^ 2) := by ring
      _ = ((2 / Real.sqrt 3) * Ω) * (2 * K ^ 2 * h ^ 2) := by rw [hN_eq]
      _ = (4 / Real.sqrt 3) * K ^ 2 * Ω * h ^ 2 := by ring
  have h3 : ∀ (K Ω : ℝ), 0 < K → 0 < Ω →
      Tendsto (fun h : ℝ => ∑ _v : Fin (Nat.floor (Ω / dualArea2D h)), reggeVertexDeficit K h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (K * Ω)) := by
    intro K Ω hK hΩ
    let δ : ℝ := 1 / Real.sqrt K
    have hδ : 0 < δ := div_pos one_pos (Real.sqrt_pos.mpr hK)
    let C : ℝ := (4 / Real.sqrt 3) * K ^ 2 * Ω + K * (Real.sqrt 3 / 2)
    have hC : 0 ≤ C := by positivity
    refine tendsto_zero_of_eventually_le_const_mul_sq hC hδ ?_
    intro h hh hh_lt
    have hx : h * Real.sqrt K ≤ 1 := by
      have h1 : h * Real.sqrt K < δ * Real.sqrt K :=
        mul_lt_mul_of_pos_right hh_lt (Real.sqrt_pos.mpr hK)
      have h2 : δ * Real.sqrt K = 1 := by
        dsimp only [δ]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hK)]
      linarith
    have hA_pos : 0 < dualArea2D h := by
      unfold dualArea2D
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    set N := Nat.floor (Ω / dualArea2D h)
    have hq_nn : 0 ≤ Ω / dualArea2D h := le_of_lt (div_pos hΩ hA_pos)
    have hN_le : (N : ℝ) * dualArea2D h ≤ Ω := by
      have hfl := Nat.floor_le hq_nn
      exact (le_div_iff₀ hA_pos).mp hfl
    have hΩ_lt : Ω - (N : ℝ) * dualArea2D h < dualArea2D h := by
      have hlt := Nat.lt_floor_add_one (Ω / dualArea2D h)
      have hmul := (div_lt_iff₀ hA_pos).mp hlt
      linarith
    have hloc := regge_flat_star_local_deficit_bound hK hh hx
    have hrew : (∑ _v : Fin N, reggeVertexDeficit K h) - K * Ω =
        (N : ℝ) * (reggeVertexDeficit K h - K * dualArea2D h) -
          K * (Ω - (N : ℝ) * dualArea2D h) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hrew]
    have htri := abs_sub ((N : ℝ) * (reggeVertexDeficit K h - K * dualArea2D h))
      (K * (Ω - (N : ℝ) * dualArea2D h))
    have hN_abs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    have hK_abs : |K| = K := abs_of_pos hK
    have hgap_abs : |Ω - (N : ℝ) * dualArea2D h| = Ω - (N : ℝ) * dualArea2D h :=
      abs_of_nonneg (by linarith)
    rw [abs_mul, abs_mul, hN_abs, hK_abs, hgap_abs] at htri
    have hN_h2 : (N : ℝ) * h ^ 2 ≤ (2 / Real.sqrt 3) * Ω := by
      unfold dualArea2D at hN_le
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hN_le (by positivity : 0 ≤ 2 / Real.sqrt 3)
      have hsimp : (2 / Real.sqrt 3) * ((N : ℝ) * (Real.sqrt 3 / 2 * h ^ 2)) = (N : ℝ) * h ^ 2 := by
        field_simp [ne_of_gt hs3]
      linarith
    have hpart1 : (N : ℝ) * |reggeVertexDeficit K h - K * dualArea2D h| ≤
        (4 / Real.sqrt 3) * K ^ 2 * Ω * h ^ 2 := by
      calc
        (N : ℝ) * |reggeVertexDeficit K h - K * dualArea2D h|
            ≤ (N : ℝ) * (2 * K ^ 2 * h ^ 4) :=
              mul_le_mul_of_nonneg_left hloc (Nat.cast_nonneg N)
        _ = ((N : ℝ) * h ^ 2) * (2 * K ^ 2 * h ^ 2) := by ring
        _ ≤ ((2 / Real.sqrt 3) * Ω) * (2 * K ^ 2 * h ^ 2) :=
              mul_le_mul_of_nonneg_right hN_h2 (by positivity)
        _ = (4 / Real.sqrt 3) * K ^ 2 * Ω * h ^ 2 := by ring
    have hpart2 : K * (Ω - (N : ℝ) * dualArea2D h) ≤ K * (Real.sqrt 3 / 2) * h ^ 2 := by
      have h1 : K * (Ω - (N : ℝ) * dualArea2D h) ≤ K * dualArea2D h :=
        mul_le_mul_of_nonneg_left (le_of_lt hΩ_lt) (le_of_lt hK)
      have h2 : K * dualArea2D h = K * (Real.sqrt 3 / 2) * h ^ 2 := by
        unfold dualArea2D
        ring
      linarith
    have hCeq : C * h ^ 2 = (4 / Real.sqrt 3) * K ^ 2 * Ω * h ^ 2 + K * (Real.sqrt 3 / 2) * h ^ 2 := by
      dsimp only [C]
      ring
    linarith
  have h4 : ∀ (K h : ℝ), 0 < K → 0 < h → h * Real.sqrt K ≤ 1 →
      Real.cos (hypEquilatAngle K h) =
        Real.cosh (h * Real.sqrt K) / (1 + Real.cosh (h * Real.sqrt K)) ∧
      hypVertexExcess K h = -2 * K * hypEquilatArea K h ∧
      |hypVertexExcess K h - (-K) * dualArea2D h| ≤ 6 * K ^ 2 * h ^ 4 :=
    fun K h hK hh hx => hyp_equilat_local_deficit_bound hK hh hx
  have hProdBound : ∀ (K₁ K₂ h : ℝ) (N₁ N₂ : ℕ),
      0 < K₁ → 0 < K₂ → 0 < h → h * Real.sqrt K₁ ≤ 1 → h * Real.sqrt K₂ ≤ 1 →
      |reggeAction4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) -
          (1 / 2 : ℝ) * totalScalarCurvature4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂)| ≤
        ((4 / Real.sqrt 3) * (K₁ ^ 2 + K₂ ^ 2) *
          totalVolume4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂)) * h ^ 2 := by
    intro K₁ K₂ h N₁ N₂ hK₁ hK₂ hh hx₁ hx₂
    let Q := productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂
    let θ₀ : ℝ := 3 / 4
    let Cfat : ℝ := Real.sqrt 3 * (K₁ ^ 2 + K₂ ^ 2)
    have hθ : 0 < θ₀ := by norm_num
    have hC : 0 ≤ Cfat := by positivity
    have hA_sq : (dualArea2D h) ^ 2 = (3 / 4 : ℝ) * h ^ 4 := by
      unfold dualArea2D
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hfat : ∀ p : Fin N₁ × Fin N₂, θ₀ * Q.meshSize ^ 4 ≤ Q.cellVolume p := by
      intro p
      dsimp only [Q, productS2S2ReggeDecomposition, θ₀]
      rw [hA_sq]
    have hloc : ∀ p : Fin N₁ × Fin N₂,
        |Q.hingeArea p * Q.hingeDeficit p - (1 / 2 : ℝ) * Q.cellCurvatureIntegral p| ≤
          Cfat * Q.meshSize ^ 6 := by
      intro p
      dsimp only [Q, productS2S2ReggeDecomposition, Cfat]
      have hrew : dualArea2D h * (reggeVertexDeficit K₁ h + reggeVertexDeficit K₂ h) -
            (1 / 2 : ℝ) * (2 * (K₁ + K₂) * (dualArea2D h) ^ 2) =
          dualArea2D h *
            ((reggeVertexDeficit K₁ h - K₁ * dualArea2D h) +
              (reggeVertexDeficit K₂ h - K₂ * dualArea2D h)) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by unfold dualArea2D; positivity)]
      have hd1 := regge_flat_star_local_deficit_bound hK₁ hh hx₁
      have hd2 := regge_flat_star_local_deficit_bound hK₂ hh hx₂
      have htri := abs_add_le (reggeVertexDeficit K₁ h - K₁ * dualArea2D h)
        (reggeVertexDeficit K₂ h - K₂ * dualArea2D h)
      have hsum : |(reggeVertexDeficit K₁ h - K₁ * dualArea2D h) +
          (reggeVertexDeficit K₂ h - K₂ * dualArea2D h)| ≤ 2 * (K₁ ^ 2 + K₂ ^ 2) * h ^ 4 := by
        linarith
      calc
        dualArea2D h *
            |(reggeVertexDeficit K₁ h - K₁ * dualArea2D h) +
              (reggeVertexDeficit K₂ h - K₂ * dualArea2D h)|
            ≤ dualArea2D h * (2 * (K₁ ^ 2 + K₂ ^ 2) * h ^ 4) :=
              mul_le_mul_of_nonneg_left hsum (by unfold dualArea2D; positivity)
        _ = Real.sqrt 3 * (K₁ ^ 2 + K₂ ^ 2) * h ^ 6 := by
              unfold dualArea2D
              ring
    have hglobal := cms_4d_global_bound Q hθ hC hh hfat hloc
    have hcoeff : Cfat * totalVolume4D Q / θ₀ =
        (4 / Real.sqrt 3) * (K₁ ^ 2 + K₂ ^ 2) * totalVolume4D Q := by
      dsimp only [Cfat, θ₀]
      have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs3_ne]
      rw [hs3_sq]
      ring
    have hmesh : Q.meshSize = h := rfl
    simpa [Q, hcoeff, hmesh] using hglobal
  have h7 : ∀ (K₁ K₂ Ω₁ Ω₂ h : ℝ) (N₁ N₂ : ℕ),
      0 < K₁ → 0 < K₂ → 0 < Ω₁ → 0 < Ω₂ → 0 < h →
      h * Real.sqrt K₁ ≤ 1 → h * Real.sqrt K₂ ≤ 1 →
      (N₁ : ℝ) * dualArea2D h = Ω₁ → (N₂ : ℝ) * dualArea2D h = Ω₂ →
      |reggeAction4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) -
          (1 / 2 : ℝ) * (2 * (K₁ + K₂)) * (Ω₁ * Ω₂)| ≤
        ((4 / Real.sqrt 3) * (K₁ ^ 2 + K₂ ^ 2) * (Ω₁ * Ω₂)) * h ^ 2 := by
    intro K₁ K₂ Ω₁ Ω₂ h N₁ N₂ hK₁ hK₂ hΩ₁ hΩ₂ hh hx₁ hx₂ hcov₁ hcov₂
    have hvol : totalVolume4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) = Ω₁ * Ω₂ := by
      unfold totalVolume4D productS2S2ReggeDecomposition
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      calc
        ((N₁ : ℝ) * (N₂ : ℝ)) * (dualArea2D h) ^ 2
            = ((N₁ : ℝ) * dualArea2D h) * ((N₂ : ℝ) * dualArea2D h) := by ring
        _ = Ω₁ * Ω₂ := by rw [hcov₁, hcov₂]
    have hcurv : totalScalarCurvature4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) =
        2 * (K₁ + K₂) * (Ω₁ * Ω₂) := by
      unfold totalScalarCurvature4D productS2S2ReggeDecomposition
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      calc
        ((N₁ : ℝ) * (N₂ : ℝ)) * (2 * (K₁ + K₂) * (dualArea2D h) ^ 2)
            = 2 * (K₁ + K₂) * (((N₁ : ℝ) * dualArea2D h) * ((N₂ : ℝ) * dualArea2D h)) := by ring
        _ = 2 * (K₁ + K₂) * (Ω₁ * Ω₂) := by rw [hcov₁, hcov₂]
    have hb := hProdBound K₁ K₂ h N₁ N₂ hK₁ hK₂ hh hx₁ hx₂
    rw [hvol, hcurv] at hb
    simpa [mul_assoc] using hb
  have h8 : ∀ (K₁ K₂ Ω₁ Ω₂ : ℝ), 0 < K₁ → 0 < K₂ → 0 < Ω₁ → 0 < Ω₂ →
      Tendsto
        (fun h : ℝ =>
          reggeAction4D
            (productS2S2ReggeDecomposition K₁ K₂ h
              (Nat.floor (Ω₁ / dualArea2D h)) (Nat.floor (Ω₂ / dualArea2D h))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 / 2 : ℝ) * (2 * (K₁ + K₂)) * (Ω₁ * Ω₂))) := by
    intro K₁ K₂ Ω₁ Ω₂ hK₁ hK₂ hΩ₁ hΩ₂
    let δ : ℝ := min (1 / Real.sqrt K₁) (1 / Real.sqrt K₂)
    have hδ : 0 < δ := lt_min (div_pos one_pos (Real.sqrt_pos.mpr hK₁))
      (div_pos one_pos (Real.sqrt_pos.mpr hK₂))
    let C : ℝ :=
      (4 / Real.sqrt 3) * (K₁ ^ 2 + K₂ ^ 2) * (Ω₁ * Ω₂) +
      (K₁ + K₂) * (Real.sqrt 3 / 2) * (Ω₁ + Ω₂)
    have hC : 0 ≤ C := by positivity
    refine tendsto_zero_of_eventually_le_const_mul_sq hC hδ ?_
    intro h hh hh_lt
    have hx₁ : h * Real.sqrt K₁ ≤ 1 := by
      have hlt : h < 1 / Real.sqrt K₁ := lt_of_lt_of_le hh_lt (min_le_left _ _)
      have hmul := (lt_div_iff₀ (Real.sqrt_pos.mpr hK₁)).mp hlt
      linarith
    have hx₂ : h * Real.sqrt K₂ ≤ 1 := by
      have hlt : h < 1 / Real.sqrt K₂ := lt_of_lt_of_le hh_lt (min_le_right _ _)
      have hmul := (lt_div_iff₀ (Real.sqrt_pos.mpr hK₂)).mp hlt
      linarith
    have hA_pos : 0 < dualArea2D h := by
      unfold dualArea2D
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    set N₁ := Nat.floor (Ω₁ / dualArea2D h)
    set N₂ := Nat.floor (Ω₂ / dualArea2D h)
    set A₁ := (N₁ : ℝ) * dualArea2D h
    set A₂ := (N₂ : ℝ) * dualArea2D h
    have hA₁_nn : 0 ≤ A₁ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hA_pos)
    have hA₂_nn : 0 ≤ A₂ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hA_pos)
    have hA₁_le : A₁ ≤ Ω₁ := (le_div_iff₀ hA_pos).mp (Nat.floor_le (le_of_lt (div_pos hΩ₁ hA_pos)))
    have hA₂_le : A₂ ≤ Ω₂ := (le_div_iff₀ hA_pos).mp (Nat.floor_le (le_of_lt (div_pos hΩ₂ hA_pos)))
    have hA₁_gap : Ω₁ - A₁ < dualArea2D h := by
      have hlt := (div_lt_iff₀ hA_pos).mp (Nat.lt_floor_add_one (Ω₁ / dualArea2D h))
      linarith
    have hA₂_gap : Ω₂ - A₂ < dualArea2D h := by
      have hlt := (div_lt_iff₀ hA_pos).mp (Nat.lt_floor_add_one (Ω₂ / dualArea2D h))
      linarith
    have hvol : totalVolume4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) = A₁ * A₂ := by
      unfold totalVolume4D productS2S2ReggeDecomposition
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, A₁, A₂]
      ring
    have hcurv : totalScalarCurvature4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) =
        2 * (K₁ + K₂) * (A₁ * A₂) := by
      unfold totalScalarCurvature4D productS2S2ReggeDecomposition
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, A₁, A₂]
      ring
    have hb := hProdBound K₁ K₂ h N₁ N₂ hK₁ hK₂ hh hx₁ hx₂
    rw [hvol, hcurv] at hb
    have hvol_le : A₁ * A₂ ≤ Ω₁ * Ω₂ := mul_le_mul hA₁_le hA₂_le hA₂_nn (le_of_lt hΩ₁)
    have hpart1 :
        |reggeAction4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) -
            (1 / 2 : ℝ) * (2 * (K₁ + K₂) * (A₁ * A₂))| ≤
          (4 / Real.sqrt 3) * (K₁ ^ 2 + K₂ ^ 2) * (Ω₁ * Ω₂) * h ^ 2 := by
      have hmul : (4 / Real.sqrt 3) * (K₁ ^ 2 + K₂ ^ 2) * (A₁ * A₂) * h ^ 2 ≤
          (4 / Real.sqrt 3) * (K₁ ^ 2 + K₂ ^ 2) * (Ω₁ * Ω₂) * h ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hvol_le (by positivity)) (sq_nonneg h)
      linarith
    have hvol_gap : 0 ≤ Ω₁ * Ω₂ - A₁ * A₂ ∧ Ω₁ * Ω₂ - A₁ * A₂ ≤ (Ω₁ + Ω₂) * dualArea2D h := by
      have hfac : Ω₁ * Ω₂ - A₁ * A₂ = (Ω₁ - A₁) * Ω₂ + A₁ * (Ω₂ - A₂) := by ring
      refine ⟨by linarith, ?_⟩
      rw [hfac]
      nlinarith [hA₁_gap, hA₂_gap, hA₁_le, hΩ₁, hΩ₂, hA₁_nn]
    have hpart2 :
        |(1 / 2 : ℝ) * (2 * (K₁ + K₂) * (A₁ * A₂)) -
            (1 / 2 : ℝ) * (2 * (K₁ + K₂)) * (Ω₁ * Ω₂)| ≤
          (K₁ + K₂) * (Real.sqrt 3 / 2) * (Ω₁ + Ω₂) * h ^ 2 := by
      have hrew : (1 / 2 : ℝ) * (2 * (K₁ + K₂) * (A₁ * A₂)) -
            (1 / 2 : ℝ) * (2 * (K₁ + K₂)) * (Ω₁ * Ω₂) =
          -((K₁ + K₂) * (Ω₁ * Ω₂ - A₁ * A₂)) := by ring
      rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hvol_gap.1)]
      have h1 : (K₁ + K₂) * (Ω₁ * Ω₂ - A₁ * A₂) ≤
          (K₁ + K₂) * ((Ω₁ + Ω₂) * dualArea2D h) :=
        mul_le_mul_of_nonneg_left hvol_gap.2 (by linarith)
      unfold dualArea2D at h1
      linarith
    have htri :
        |reggeAction4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) -
            (1 / 2 : ℝ) * (2 * (K₁ + K₂)) * (Ω₁ * Ω₂)| ≤
          |reggeAction4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) -
              (1 / 2 : ℝ) * (2 * (K₁ + K₂) * (A₁ * A₂))| +
            |(1 / 2 : ℝ) * (2 * (K₁ + K₂) * (A₁ * A₂)) -
              (1 / 2 : ℝ) * (2 * (K₁ + K₂)) * (Ω₁ * Ω₂)| := by
      have heq :
          reggeAction4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) -
              (1 / 2 : ℝ) * (2 * (K₁ + K₂)) * (Ω₁ * Ω₂) =
            (reggeAction4D (productS2S2ReggeDecomposition K₁ K₂ h N₁ N₂) -
                (1 / 2 : ℝ) * (2 * (K₁ + K₂) * (A₁ * A₂))) +
              ((1 / 2 : ℝ) * (2 * (K₁ + K₂) * (A₁ * A₂)) -
                (1 / 2 : ℝ) * (2 * (K₁ + K₂)) * (Ω₁ * Ω₂)) := by ring
      rw [heq]
      exact abs_add_le _ _
    have hCeq : C * h ^ 2 =
        (4 / Real.sqrt 3) * (K₁ ^ 2 + K₂ ^ 2) * (Ω₁ * Ω₂) * h ^ 2 +
        (K₁ + K₂) * (Real.sqrt 3 / 2) * (Ω₁ + Ω₂) * h ^ 2 := by
      dsimp only [C]
      ring
    linarith
  exact ⟨h1, h2, h3, h4,
    fun Q θ₀ Cfat hθ hC hh hfat hloc => cms_4d_global_bound Q hθ hC hh hfat hloc,
    fun Q Rs θ₀ Cfat L hθ hC hL hh hfat hLip hloc =>
      cms_4d_lipschitz_global_bound Q Rs hθ hC hL hh hfat hLip hloc,
    h7, h8⟩

/-! ## Section 3: 4D Linearized Pauli-Fierz / Lichnerowicz Spin-2 Graviton Theory -/

/-- Minkowski metric diagonal signature `η = diag(-1, 1, 1, 1)` on `Fin 4`. -/
def minkowskiDiag (μ : Fin 4) : ℝ :=
  if μ = 0 then -1 else 1

/-- Minkowski metric matrix `η = Matrix.diagonal minkowskiDiag`. -/
def minkowskiMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal minkowskiDiag

/-- Minkowski squared norm `k² = ∑_μ η_μ k_μ²` on `ℝ^{1,3}`. -/
def minkowskiNormSq (k : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, minkowskiDiag μ * (k μ) ^ 2

/-- Submodule `Sym4` of real symmetric `4 × 4` metric perturbations (`hᵀ = h`). -/
def Sym4 : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {h : Matrix (Fin 4) (Fin 4) ℝ | hᵀ = h}
  add_mem' := fun {a b} ha hb => by
    change (a + b)ᵀ = a + b
    rw [Matrix.transpose_add, ha, hb]
  zero_mem' := Matrix.transpose_zero
  smul_mem' := fun c {a} ha => by
    change (c • a)ᵀ = c • a
    rw [Matrix.transpose_smul, ha]

/-- Minkowski trace `hTr h = ∑_μ η_μ h_{μμ}` of a metric perturbation `h`. -/
def hTr (h : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ μ : Fin 4, minkowskiDiag μ * h μ μ

/-- Trace-reversed metric perturbation `h̄ = h - (1 / 2) (hTr h) • η`. -/
def hBar (h : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  h - ((1 / 2 : ℝ) * hTr h) • minkowskiMatrix

/-- Momentum-space harmonic / de Donder gauge functional `D_ν(k, h) = ∑_μ η_μ k_μ h̄_{μν}`. -/
def deDonder (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4) : ℝ :=
  ∑ μ : Fin 4, minkowskiDiag μ * k μ * hBar h μ ν

/-- Linearized pure-gauge diffeomorphism perturbation `δ_ξ h_{μν} = k_μ ξ_ν + k_ν ξ_μ`. -/
def pureGauge (k ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => k μ * ξ ν + k ν * ξ μ

/-- Exact momentum-space linearized Einstein tensor `G_lin(k, h)`, satisfying
`2 G_lin(k, h)_{μν} = -k² h̄_{μν} + k_μ D_ν + k_ν D_μ - η_{μν} (∑_α η_α k_α D_α)`. -/
def G_lin (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • Matrix.of fun μ ν =>
    -(minkowskiNormSq k) * hBar h μ ν +
    k μ * deDonder k h ν +
    k ν * deDonder k h μ -
    minkowskiMatrix μ ν * (∑ α : Fin 4, minkowskiDiag α * k α * deDonder k h α)

/-- Pauli-Fierz kinetic bilinear pairing `⟨h₁, h₂⟩_PF = ∑_{μ,ν} η_μ η_ν h₁_{μν} h̄₂_{μν}`. -/
def pauliFierzPairing (h₁ h₂ : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiDiag μ * minkowskiDiag ν * h₁ μ ν * hBar h₂ μ ν

/-- Plus (`+`) transverse-traceless graviton polarization basis tensor `diag(0, 1, -1, 0)`. -/
def hPlus : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, 0]

/-- Cross (`×`) transverse-traceless graviton polarization basis tensor `e_{12} + e_{21}`. -/
def hCross : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, 1, 0;
     0, 1, 0, 0;
     0, 0, 0, 0]

/-- Linear combination `c_+ h_+ + c_× h_×` in the physical 2-polarization `TT` graviton plane. -/
def ttMode (cPlus cCross : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  cPlus • hPlus + cCross • hCross

/-- Null 4-momentum `k_null(ω) = (ω, 0, 0, ω)` propagating along the `z`-axis. -/
def nullWavevector (ω : ℝ) : Fin 4 → ℝ :=
  ![ω, 0, 0, ω]

/-- Physical transverse-traceless (`TT`) graviton subspace for `k_null(ω) = (ω, 0, 0, ω)`:
symmetric perturbations satisfying harmonic gauge (`deDonder = 0`), tracelessness (`hTr = 0`),
and temporal gauge (`h_{0ν} = 0`). -/
def TTSubspace (ω : ℝ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier :=
    {h : Matrix (Fin 4) (Fin 4) ℝ |
      h ∈ Sym4 ∧
      deDonder (nullWavevector ω) h = 0 ∧
      hTr h = 0 ∧
      ∀ ν : Fin 4, h 0 ν = 0}
  add_mem' := by
    rintro a b ⟨haS, haD, haT, ha0⟩ ⟨hbS, hbD, hbT, hb0⟩
    refine ⟨Sym4.add_mem haS hbS, ?_, ?_, ?_⟩
    · ext ν
      have hTrAdd : hTr (a + b) = hTr a + hTr b := by
        simp [hTr, Finset.sum_add_distrib, mul_add]
      have hBarAdd : hBar (a + b) = hBar a + hBar b := by
        unfold hBar
        rw [hTrAdd]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hDa := congrFun haD ν
      have hDb := congrFun hbD ν
      simp only [deDonder, Pi.zero_apply] at hDa hDb ⊢
      rw [hBarAdd]
      calc
        ∑ μ : Fin 4, minkowskiDiag μ * nullWavevector ω μ * (hBar a + hBar b) μ ν
            = (∑ μ : Fin 4, minkowskiDiag μ * nullWavevector ω μ * hBar a μ ν) +
              (∑ μ : Fin 4, minkowskiDiag μ * nullWavevector ω μ * hBar b μ ν) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun μ _ => by simp [mul_add]
        _ = 0 := by rw [hDa, hDb, add_zero]
    · simp only [hTr, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      unfold hTr at haT hbT
      linarith
    · intro ν
      simp [ha0 ν, hb0 ν]
  zero_mem' := by
    refine ⟨Sym4.zero_mem, ?_, ?_, fun _ => rfl⟩
    · ext ν
      simp [deDonder, hBar, hTr]
    · simp [hTr]
  smul_mem' := by
    rintro c a ⟨haS, haD, haT, ha0⟩
    refine ⟨Sym4.smul_mem c haS, ?_, ?_, ?_⟩
    · ext ν
      have hTrSmul : hTr (c • a) = c * hTr a := by
        unfold hTr
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => by simp; ring
      have hBarSmul : hBar (c • a) = c • hBar a := by
        unfold hBar
        rw [hTrSmul]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hDa := congrFun haD ν
      simp only [deDonder, Pi.zero_apply] at hDa ⊢
      rw [hBarSmul]
      calc
        ∑ μ : Fin 4, minkowskiDiag μ * nullWavevector ω μ * (c • hBar a) μ ν
            = c * ∑ μ : Fin 4, minkowskiDiag μ * nullWavevector ω μ * hBar a μ ν := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun μ _ => by simp; ring
        _ = 0 := by rw [hDa, mul_zero]
    · calc
        hTr (c • a) = c * hTr a := by
          unfold hTr
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => by simp; ring
        _ = 0 := by rw [haT, mul_zero]
    · intro ν
      simp [ha0 ν]

/-- Submodule of linearized pure-gauge diffeomorphisms `{pureGauge k ξ | ξ ∈ ℝ⁴}`. -/
def PureGaugeSubspace (k : Fin 4 → ℝ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {h : Matrix (Fin 4) (Fin 4) ℝ | ∃ ξ : Fin 4 → ℝ, h = pureGauge k ξ}
  add_mem' := by
    rintro _ _ ⟨ξ₁, rfl⟩ ⟨ξ₂, rfl⟩
    refine ⟨ξ₁ + ξ₂, ?_⟩
    ext μ ν
    simp only [Matrix.add_apply, pureGauge, Matrix.of_apply, Pi.add_apply]
    ring
  zero_mem' := by
    refine ⟨0, ?_⟩
    ext μ ν
    simp [pureGauge]
  smul_mem' := by
    rintro c _ ⟨ξ, rfl⟩
    refine ⟨c • ξ, ?_⟩
    ext μ ν
    simp only [Matrix.smul_apply, pureGauge, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma minkowskiDiag_sq (μ : Fin 4) : (minkowskiDiag μ) ^ 2 = 1 := by
  fin_cases μ <;> simp [minkowskiDiag]

private lemma minkowskiDiag_mul_self (μ : Fin 4) : minkowskiDiag μ * minkowskiDiag μ = 1 := by
  fin_cases μ <;> simp [minkowskiDiag]

private lemma sum_minkowski_matrix_mul (v : Fin 4 → ℝ) (ν : Fin 4) :
    (∑ α : Fin 4, minkowskiDiag α * v α * minkowskiMatrix α ν) = v ν := by
  rw [Finset.sum_eq_single ν]
  · simp only [minkowskiMatrix, Matrix.diagonal_apply_eq]
    calc
      minkowskiDiag ν * v ν * minkowskiDiag ν
          = (minkowskiDiag ν * minkowskiDiag ν) * v ν := by ring
      _ = v ν := by rw [minkowskiDiag_mul_self, one_mul]
  · intro α _ hne
    simp [minkowskiMatrix, hne]
  · intro hmem
    exact (hmem (Finset.mem_univ ν)).elim

private lemma hTr_pureGauge (k ξ : Fin 4 → ℝ) :
    hTr (pureGauge k ξ) = 2 * ∑ α : Fin 4, minkowskiDiag α * k α * ξ α := by
  unfold hTr pureGauge
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Matrix.of_apply]
  ring

private lemma deDonder_pureGauge (k ξ : Fin 4 → ℝ) (ν : Fin 4) :
    deDonder k (pureGauge k ξ) ν = minkowskiNormSq k * ξ ν := by
  unfold deDonder hBar
  rw [hTr_pureGauge]
  set S := ∑ α : Fin 4, minkowskiDiag α * k α * ξ α
  have h1 :
      (∑ μ : Fin 4, minkowskiDiag μ * k μ *
          (pureGauge k ξ - ((1 / 2 : ℝ) * (2 * S)) • minkowskiMatrix) μ ν) =
        (∑ μ : Fin 4, minkowskiDiag μ * (k μ) ^ 2) * ξ ν +
        k ν * (∑ μ : Fin 4, minkowskiDiag μ * k μ * ξ μ) -
        S * (∑ μ : Fin 4, minkowskiDiag μ * k μ * minkowskiMatrix μ ν) := by
    conv_rhs =>
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Matrix.sub_apply, pureGauge, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, sum_minkowski_matrix_mul k ν]
  unfold minkowskiNormSq
  dsimp only [S]
  ring

private lemma G_lin_pureGauge_eq_zero (k ξ : Fin 4 → ℝ) :
    G_lin k (pureGauge k ξ) = 0 := by
  ext μ ν
  simp only [G_lin, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
  rw [deDonder_pureGauge, deDonder_pureGauge]
  have hsum :
      (∑ α : Fin 4, minkowskiDiag α * k α * deDonder k (pureGauge k ξ) α) =
        minkowskiNormSq k * ∑ α : Fin 4, minkowskiDiag α * k α * ξ α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [deDonder_pureGauge]
    ring
  rw [hsum]
  unfold hBar
  rw [hTr_pureGauge]
  simp only [Matrix.sub_apply, pureGauge, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma G_lin_bianchi_eq_zero (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4) :
    (∑ μ : Fin 4, minkowskiDiag μ * k μ * G_lin k h μ ν) = 0 := by
  set D := deDonder k h
  set S := ∑ α : Fin 4, minkowskiDiag α * k α * D α
  have hexpand :
      (∑ μ : Fin 4, minkowskiDiag μ * k μ * G_lin k h μ ν) =
        (1 / 2 : ℝ) * (
          -(minkowskiNormSq k) * (∑ μ : Fin 4, minkowskiDiag μ * k μ * hBar h μ ν) +
          (∑ μ : Fin 4, minkowskiDiag μ * (k μ) ^ 2) * D ν +
          k ν * (∑ μ : Fin 4, minkowskiDiag μ * k μ * D μ) -
          (∑ μ : Fin 4, minkowskiDiag μ * k μ * minkowskiMatrix μ ν) * S) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [G_lin, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, D, S]
    ring
  rw [hexpand, sum_minkowski_matrix_mul k ν]
  change (1 / 2 : ℝ) * (-(minkowskiNormSq k) * D ν + minkowskiNormSq k * D ν + k ν * S - k ν * S) = 0
  ring

private lemma G_lin_harmonic_gauge (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (hD : deDonder k h = 0) :
    (2 : ℝ) • G_lin k h = (-(minkowskiNormSq k)) • hBar h := by
  ext μ ν
  have hD0 : ∀ α : Fin 4, deDonder k h α = 0 := fun α => congrFun hD α
  simp only [G_lin, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hD0]
  simp

private lemma ttMode_mem_TTSubspace (ω cPlus cCross : ℝ) :
    ttMode cPlus cCross ∈ TTSubspace ω := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ttMode, hPlus, hCross]
  · ext ν
    fin_cases ν <;>
      simp [deDonder, hBar, hTr, ttMode, hPlus, hCross, nullWavevector, minkowskiDiag,
        minkowskiMatrix, Fin.sum_univ_four]
  · simp [hTr, ttMode, hPlus, hCross, minkowskiDiag, Fin.sum_univ_four]
  · intro ν
    fin_cases ν <;> simp [ttMode, hPlus, hCross]

private lemma eq_ttMode_of_mem_TTSubspace {ω : ℝ} (hω : ω ≠ 0)
    {h : Matrix (Fin 4) (Fin 4) ℝ} (hh : h ∈ TTSubspace ω) :
    h = ttMode (h 1 1) (h 1 2) := by
  rcases hh with ⟨hSym, hD, hT, h0⟩
  have hSym_ij : ∀ i j : Fin 4, h i j = h j i := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSym j) i
  have hBar_eq : hBar h = h := by
    unfold hBar
    rw [hT]
    simp
  have h3ν : ∀ ν : Fin 4, h 3 ν = 0 := by
    intro ν
    have hDν := congrFun hD ν
    simp only [deDonder, hBar_eq, nullWavevector, minkowskiDiag, Fin.sum_univ_four,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hDν
    norm_num at hDν
    have h0ν := h0 ν
    have hmul : ω * h 3 ν = 0 := by
      rw [h0ν, mul_zero, neg_zero, zero_add] at hDν
      exact hDν
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact (hω h1).elim
    · exact h2
  have h22 : h 2 2 = -h 1 1 := by
    simp only [hTr, minkowskiDiag, Fin.sum_univ_four] at hT
    norm_num at hT
    have h00 := h0 0
    have h33 := h3ν 3
    linarith
  ext i j
  fin_cases i <;> fin_cases j
  · change h 0 0 = ttMode (h 1 1) (h 1 2) 0 0; simp [h0 0, ttMode, hPlus, hCross]
  · change h 0 1 = ttMode (h 1 1) (h 1 2) 0 1; simp [h0 1, ttMode, hPlus, hCross]
  · change h 0 2 = ttMode (h 1 1) (h 1 2) 0 2; simp [h0 2, ttMode, hPlus, hCross]
  · change h 0 3 = ttMode (h 1 1) (h 1 2) 0 3; simp [h0 3, ttMode, hPlus, hCross]
  · change h 1 0 = ttMode (h 1 1) (h 1 2) 1 0; rw [hSym_ij 1 0]; simp [h0 1, ttMode, hPlus, hCross]
  · change h 1 1 = ttMode (h 1 1) (h 1 2) 1 1; simp [ttMode, hPlus, hCross]
  · change h 1 2 = ttMode (h 1 1) (h 1 2) 1 2; simp [ttMode, hPlus, hCross]
  · change h 1 3 = ttMode (h 1 1) (h 1 2) 1 3; rw [hSym_ij 1 3]; simp [h3ν 1, ttMode, hPlus, hCross]
  · change h 2 0 = ttMode (h 1 1) (h 1 2) 2 0; rw [hSym_ij 2 0]; simp [h0 2, ttMode, hPlus, hCross]
  · change h 2 1 = ttMode (h 1 1) (h 1 2) 2 1; rw [hSym_ij 2 1]; simp [ttMode, hPlus, hCross]
  · change h 2 2 = ttMode (h 1 1) (h 1 2) 2 2; simp [h22, ttMode, hPlus, hCross]
  · change h 2 3 = ttMode (h 1 1) (h 1 2) 2 3; rw [hSym_ij 2 3]; simp [h3ν 2, ttMode, hPlus, hCross]
  · change h 3 0 = ttMode (h 1 1) (h 1 2) 3 0; simp [h3ν 0, ttMode, hPlus, hCross]
  · change h 3 1 = ttMode (h 1 1) (h 1 2) 3 1; simp [h3ν 1, ttMode, hPlus, hCross]
  · change h 3 2 = ttMode (h 1 1) (h 1 2) 3 2; simp [h3ν 2, ttMode, hPlus, hCross]
  · change h 3 3 = ttMode (h 1 1) (h 1 2) 3 3; simp [h3ν 3, ttMode, hPlus, hCross]

private lemma finrank_TTSubspace {ω : ℝ} (hω : ω ≠ 0) :
    Module.finrank ℝ (TTSubspace ω) = 2 := by
  let e : TTSubspace ω ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun h => ![h.1 1 1, h.1 1 2]
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp
      map_smul' := fun c a => by
        ext i; fin_cases i <;> simp
      invFun := fun v => ⟨ttMode (v 0) (v 1), ttMode_mem_TTSubspace ω (v 0) (v 1)⟩
      left_inv := fun h => by
        apply Subtype.ext
        exact (eq_ttMode_of_mem_TTSubspace hω h.2).symm
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp [ttMode, hPlus, hCross] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_PureGaugeSubspace_null {ω : ℝ} (hω : ω ≠ 0) :
    Module.finrank ℝ (PureGaugeSubspace (nullWavevector ω)) = 4 := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] PureGaugeSubspace (nullWavevector ω) :=
    { toFun := fun ξ => ⟨pureGauge (nullWavevector ω) ξ, ⟨ξ, rfl⟩⟩
      map_add' := fun ξ₁ ξ₂ => by
        apply Subtype.ext
        ext μ ν
        simp only [Submodule.coe_add, Matrix.add_apply, pureGauge, Matrix.of_apply, Pi.add_apply]
        ring
      map_smul' := fun c ξ => by
        apply Subtype.ext
        ext μ ν
        simp only [SetLike.val_smul, RingHom.id_apply, Matrix.smul_apply, pureGauge,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro ξ₁ ξ₂ heq
      have hM : pureGauge (nullWavevector ω) ξ₁ = pureGauge (nullWavevector ω) ξ₂ :=
        congrArg Subtype.val heq
      ext i
      fin_cases i
      · change ξ₁ 0 = ξ₂ 0
        have h00 := congrFun (congrFun hM 0) 0
        simp only [pureGauge, Matrix.of_apply, nullWavevector, Matrix.cons_val_zero] at h00
        exact mul_left_cancel₀ hω (by linarith)
      · change ξ₁ 1 = ξ₂ 1
        have h01 := congrFun (congrFun hM 0) 1
        simp only [pureGauge, Matrix.of_apply, nullWavevector, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h01
        exact mul_left_cancel₀ hω (by linarith)
      · change ξ₁ 2 = ξ₂ 2
        have h02 := congrFun (congrFun hM 0) 2
        simp only [pureGauge, Matrix.of_apply, nullWavevector, Matrix.cons_val_zero,
          Matrix.cons_val] at h02
        exact mul_left_cancel₀ hω (by linarith)
      · change ξ₁ 3 = ξ₂ 3
        have h33 := congrFun (congrFun hM 3) 3
        simp only [pureGauge, Matrix.of_apply, nullWavevector, Matrix.cons_val] at h33
        exact mul_left_cancel₀ hω (by linarith)
    · rintro ⟨h, ⟨ξ, rfl⟩⟩
      exact ⟨ξ, rfl⟩
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] PureGaugeSubspace (nullWavevector ω) :=
    LinearEquiv.ofBijective f hbij
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private lemma pauliFierzPairing_ttMode (cPlus cCross : ℝ) :
    pauliFierzPairing (ttMode cPlus cCross) (ttMode cPlus cCross) =
      2 * (cPlus ^ 2 + cCross ^ 2) := by
  simp only [pauliFierzPairing, hBar, hTr, ttMode, hPlus, hCross, minkowskiDiag,
    minkowskiMatrix, Fin.sum_univ_four, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  norm_num
  ring

private lemma pauliFierzPairing_pureGauge_left (k ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (hh : h ∈ Sym4) :
    pauliFierzPairing (pureGauge k ξ) h =
      2 * ∑ ν : Fin 4, minkowskiDiag ν * ξ ν * deDonder k h ν := by
  have hBarSym : ∀ μ ν : Fin 4, hBar h μ ν = hBar h ν μ := by
    intro μ ν
    unfold hBar
    have hs : h μ ν = h ν μ := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hh ν) μ
    simp only [Matrix.sub_apply, Matrix.smul_apply, minkowskiMatrix, Matrix.diagonal_apply,
      smul_eq_mul, hs]
    by_cases hμν : μ = ν
    · subst hμν; rfl
    · have hνμ : ν ≠ μ := Ne.symm hμν
      simp [hμν, hνμ]
  unfold pauliFierzPairing pureGauge deDonder
  simp only [Matrix.of_apply]
  have hsplit :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
          minkowskiDiag μ * minkowskiDiag ν * (k μ * ξ ν + k ν * ξ μ) * hBar h μ ν) =
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          minkowskiDiag μ * minkowskiDiag ν * (k μ * ξ ν) * hBar h μ ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          minkowskiDiag μ * minkowskiDiag ν * (k ν * ξ μ) * hBar h μ ν) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [hsplit]
  have hswap :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
          minkowskiDiag μ * minkowskiDiag ν * (k ν * ξ μ) * hBar h μ ν) =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          minkowskiDiag μ * minkowskiDiag ν * (k μ * ξ ν) * hBar h μ ν := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hBarSym ν μ]
    ring
  rw [hswap]
  have hsum1 :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
          minkowskiDiag μ * minkowskiDiag ν * (k μ * ξ ν) * hBar h μ ν) =
        ∑ ν : Fin 4, minkowskiDiag ν * ξ ν *
          ∑ μ : Fin 4, minkowskiDiag μ * k μ * hBar h μ ν := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [hsum1]
  ring

/-- **Theorem 3 (4D Linearized Pauli-Fierz / Lichnerowicz Theory and Exact Two-Polarization `TT` Gravitons).**
    Over 4D Minkowski momentum space `η = diag(-1, 1, 1, 1)`:
    (1) Exact linearized diffeomorphism invariance: `G_lin k (pureGauge k ξ) = 0` for all `k, ξ : Fin 4 → ℝ`;
    (2) Exact linearized contracted Bianchi identity: `∑_μ η_μ k_μ G_lin(k, h)_{μν} = 0` for all
        `k : Fin 4 → ℝ`, `h : Matrix (Fin 4) (Fin 4) ℝ`, and `ν : Fin 4`;
    (3) Exact harmonic-gauge wave reduction: whenever `deDonder k h = 0`,
        `2 • G_lin k h = (-k²) • hBar h`;
    (4) Exact 2-polarization `TT` graviton classification on every null wavevector
        `k_null(ω) = (ω, 0, 0, ω)` (`ω ≠ 0`): `minkowskiNormSq (nullWavevector ω) = 0`,
        `h ∈ TTSubspace ω ↔ ∃ c_+ c_×, h = c_+ • h_+ + c_× • h_×`, exact dimension
        `Module.finrank ℝ (TTSubspace ω) = 2`, and strictly positive kinetic energy
        `pauliFierzPairing h h = 2 (c_+² + c_×²) > 0` for every nonzero `TT` mode (zero ghosts);
    (5) Exact 4-dimensional null pure-gauge subspace orthogonal to `TT`:
        `Module.finrank ℝ (PureGaugeSubspace (nullWavevector ω)) = 4`,
        `pauliFierzPairing (pureGauge (nullWavevector ω) ξ₁) (pureGauge (nullWavevector ω) ξ₂) = 0`,
        `pauliFierzPairing (pureGauge (nullWavevector ω) ξ) h = 0` for every `h ∈ TTSubspace ω`,
        and `TTSubspace ω ⊓ PureGaugeSubspace (nullWavevector ω) = ⊥`.

    Does not prove: Nonlinear Einstein field equation well-posedness, ADM Hamiltonian constraint
    evolution in curved backgrounds, or radiative graviton scattering amplitudes beyond the
    quadratic Pauli-Fierz action. -/
theorem thm_4d_linearized_pauli_fierz_lichnerowicz_two_tt_graviton_polarizations :
    (∀ k ξ : Fin 4 → ℝ, G_lin k (pureGauge k ξ) = 0) ∧
    (∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4),
      (∑ μ : Fin 4, minkowskiDiag μ * k μ * G_lin k h μ ν) = 0) ∧
    (∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
      deDonder k h = 0 → (2 : ℝ) • G_lin k h = (-(minkowskiNormSq k)) • hBar h) ∧
    (∀ ω : ℝ, ω ≠ 0 →
      minkowskiNormSq (nullWavevector ω) = 0 ∧
      Module.finrank ℝ (TTSubspace ω) = 2 ∧
      (∀ h : Matrix (Fin 4) (Fin 4) ℝ,
        h ∈ TTSubspace ω ↔ ∃ cPlus cCross : ℝ, h = ttMode cPlus cCross) ∧
      (∀ cPlus cCross : ℝ,
        pauliFierzPairing (ttMode cPlus cCross) (ttMode cPlus cCross) =
          2 * (cPlus ^ 2 + cCross ^ 2)) ∧
      (∀ cPlus cCross : ℝ, (cPlus ≠ 0 ∨ cCross ≠ 0) →
        0 < pauliFierzPairing (ttMode cPlus cCross) (ttMode cPlus cCross)) ∧
      Module.finrank ℝ (PureGaugeSubspace (nullWavevector ω)) = 4 ∧
      (∀ ξ₁ ξ₂ : Fin 4 → ℝ,
        pauliFierzPairing (pureGauge (nullWavevector ω) ξ₁)
          (pureGauge (nullWavevector ω) ξ₂) = 0) ∧
      (∀ (ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
        h ∈ TTSubspace ω → pauliFierzPairing (pureGauge (nullWavevector ω) ξ) h = 0) ∧
      TTSubspace ω ⊓ PureGaugeSubspace (nullWavevector ω) = ⊥) := by
  refine ⟨G_lin_pureGauge_eq_zero, G_lin_bianchi_eq_zero, G_lin_harmonic_gauge, ?_⟩
  intro ω hω
  have hnull : minkowskiNormSq (nullWavevector ω) = 0 := by
    simp [minkowskiNormSq, nullWavevector, minkowskiDiag, Fin.sum_univ_four]
  have hTT_iff : ∀ h : Matrix (Fin 4) (Fin 4) ℝ,
      h ∈ TTSubspace ω ↔ ∃ cPlus cCross : ℝ, h = ttMode cPlus cCross := by
    intro h
    constructor
    · intro hh
      exact ⟨h 1 1, h 1 2, eq_ttMode_of_mem_TTSubspace hω hh⟩
    · rintro ⟨cPlus, cCross, rfl⟩
      exact ttMode_mem_TTSubspace ω cPlus cCross
  have hpos : ∀ cPlus cCross : ℝ, (cPlus ≠ 0 ∨ cCross ≠ 0) →
      0 < pauliFierzPairing (ttMode cPlus cCross) (ttMode cPlus cCross) := by
    intro cPlus cCross hne
    rw [pauliFierzPairing_ttMode]
    rcases hne with h1 | h2
    · have := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg cCross]
    · have := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg cPlus]
  have hpg_sym : ∀ ξ : Fin 4 → ℝ, pureGauge (nullWavevector ω) ξ ∈ Sym4 := by
    intro ξ
    ext μ ν
    simp only [Matrix.transpose_apply, pureGauge, Matrix.of_apply]
    ring
  have hpg_null : ∀ ξ₁ ξ₂ : Fin 4 → ℝ,
      pauliFierzPairing (pureGauge (nullWavevector ω) ξ₁)
        (pureGauge (nullWavevector ω) ξ₂) = 0 := by
    intro ξ₁ ξ₂
    rw [pauliFierzPairing_pureGauge_left (nullWavevector ω) ξ₁ _ (hpg_sym ξ₂)]
    have hD0 : ∀ ν : Fin 4, deDonder (nullWavevector ω) (pureGauge (nullWavevector ω) ξ₂) ν = 0 := by
      intro ν
      rw [deDonder_pureGauge, hnull, zero_mul]
    simp [hD0]
  have hpg_orth : ∀ (ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
      h ∈ TTSubspace ω → pauliFierzPairing (pureGauge (nullWavevector ω) ξ) h = 0 := by
    intro ξ h hh
    rw [pauliFierzPairing_pureGauge_left (nullWavevector ω) ξ h hh.1]
    have hD0 : ∀ ν : Fin 4, deDonder (nullWavevector ω) h ν = 0 := fun ν => congrFun hh.2.1 ν
    simp [hD0]
  have hdisj : TTSubspace ω ⊓ PureGaugeSubspace (nullWavevector ω) = ⊥ := by
    rw [eq_bot_iff]
    rintro h ⟨hTT, hPG⟩
    rcases hPG with ⟨ξ, rfl⟩
    have hmode := eq_ttMode_of_mem_TTSubspace hω hTT
    have h11 : pureGauge (nullWavevector ω) ξ 1 1 = 0 := by
      simp [pureGauge, nullWavevector]
    have h12 : pureGauge (nullWavevector ω) ξ 1 2 = 0 := by
      simp [pureGauge, nullWavevector]
    rw [h11, h12] at hmode
    change pureGauge (nullWavevector ω) ξ = 0
    simpa [ttMode] using hmode
  exact ⟨hnull, finrank_TTSubspace hω, hTT_iff, pauliFierzPairing_ttMode, hpos,
    finrank_PureGaugeSubspace_null hω, hpg_null, hpg_orth, hdisj⟩

/-! ## Section 4: `D₄` Discrete Spin-2 Graviton `O(a⁴)` Isotropy vs `ℤ⁴` `O(a²)` Obstruction -/

/-- Discrete `D₄` spin-2 harmonic wave operator `D4_GravitonOp(k, h, a) = ω²_{D₄}(k, a) • h`. -/
def d4GravitonOp (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  d4Dispersion k a • h

/-- Discrete `ℤ⁴` hypercubic spin-2 harmonic wave operator `Z4_GravitonOp(k, h, a) = ω²_{ℤ⁴}(k, a) • h`. -/
def z4GravitonOp (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  z4Dispersion k a • h

/-- Isotropic continuum Lichnerowicz spin-2 wave operator up to `O(a²)` dispersion,
`(‖k‖² - (a² / 12) ‖k‖⁴) • h`. -/
def lichnerowiczIsoOp (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (euclidNormSq k - (a ^ 2 / 12) * (euclidNormSq k) ^ 2) • h

private lemma frobenius_norm_ttMode (cPlus cCross : ℝ) :
    ‖ttMode cPlus cCross‖ = Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2)) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Fin.sum_univ_four, ttMode, hPlus, hCross, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  norm_num
  ring

private lemma z4_splitting_lower_bound {a : ℝ} (ha : 0 < a) (ha_le : a ≤ 2 * Real.pi) :
    (1 / Real.pi ^ 4) * a ^ 2 ≤ (16 / a ^ 2) * (Real.sin (a / 4)) ^ 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hjordan : (2 / Real.pi) * (a / 4) ≤ Real.sin (a / 4) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hpow : ((2 / Real.pi) * (a / 4)) ^ 4 ≤ (Real.sin (a / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hjordan 4
  have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 16 / a ^ 2)
  have halg : (16 / a ^ 2) * ((2 / Real.pi) * (a / 4)) ^ 4 = (1 / Real.pi ^ 4) * a ^ 2 := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
    field_simp [ha0, hpi0]
    ring
  linarith

/-- **Theorem 4 (`D₄` Discrete Spin-2 Graviton `O(a⁴)` Isotropy and `ℤ⁴` Anisotropy Obstruction).**
    Lifting the exact `D₄` spherical 5-design Fourier dispersion onto the physical 2-polarization
    `TT` graviton plane `h = c_+ h_+ + c_× h_×`:
    (1) Exact Frobenius norm `‖ttMode c_+ c_×‖ = √(2 (c_+² + c_×²))` and `TTSubspace` invariance
        under both `d4GravitonOp` and `z4GravitonOp`;
    (2) Uniform `O(a⁴)` agreement with the continuum isotropic Lichnerowicz spin-2 operator:
        `‖d4GravitonOp k h a - lichnerowiczIsoOp k h a‖ ≤ (a⁴ / 180) ‖k‖⁶ √(2 (c_+² + c_×²))`;
    (3) Uniform `O(a⁴)` `SO(4)` directional isotropy across equal-norm wavevectors (`‖k₁‖² = ‖k₂‖²`):
        `‖d4GravitonOp k₁ h a - d4GravitonOp k₂ h a‖ ≤ (a⁴ / 90) ‖k₁‖⁶ √(2 (c_+² + c_×²))`;
    (4) Exact `ℤ⁴` hypercubic directional graviton splitting between `kAxis` and `kDiag`:
        `‖z4GravitonOp kDiag h a - z4GravitonOp kAxis h a‖ = ((16 / a²) sin⁴(a / 4)) √(2 (c_+² + c_×²))`,
        strictly positive for every nonzero `TT` mode and every `0 < a < 4 π`, bounded below by
        `(a² / π⁴) √(2 (c_+² + c_×²))` for all `0 < a ≤ 2 π`, and strictly exceeding the `D₄`
        directional graviton splitting for every `0 < a ≤ 9 / 10`.

    Does not prove: Full nonlinear curved-background Regge graviton propagator renormalization on
    the `{3, 4, 3, 4}` hyperbolic honeycomb, graviton loop self-energy corrections, or vanishing
    of `O(a⁶)` directional anisotropy on `D₄`. -/
theorem thm_d4_discrete_graviton_o_h4_isotropy_and_z4_anisotropy_obstruction :
    (∀ cPlus cCross : ℝ,
      ‖ttMode cPlus cCross‖ = Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2))) ∧
    (∀ (ω : ℝ) (k : Fin 4 → ℝ) (cPlus cCross a : ℝ),
      d4GravitonOp k (ttMode cPlus cCross) a ∈ TTSubspace ω ∧
      z4GravitonOp k (ttMode cPlus cCross) a ∈ TTSubspace ω) ∧
    (∀ (k : Fin 4 → ℝ) (cPlus cCross a : ℝ), 0 < a →
      ‖d4GravitonOp k (ttMode cPlus cCross) a - lichnerowiczIsoOp k (ttMode cPlus cCross) a‖ ≤
        (a ^ 4 / 180) * (euclidNormSq k) ^ 3 * Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2))) ∧
    (∀ (k₁ k₂ : Fin 4 → ℝ) (cPlus cCross a : ℝ), 0 < a → euclidNormSq k₁ = euclidNormSq k₂ →
      ‖d4GravitonOp k₁ (ttMode cPlus cCross) a - d4GravitonOp k₂ (ttMode cPlus cCross) a‖ ≤
        (a ^ 4 / 90) * (euclidNormSq k₁) ^ 3 * Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2))) ∧
    (∀ (cPlus cCross a : ℝ), 0 < a →
      ‖z4GravitonOp kDiag (ttMode cPlus cCross) a - z4GravitonOp kAxis (ttMode cPlus cCross) a‖ =
        ((16 / a ^ 2) * (Real.sin (a / 4)) ^ 4) * Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2))) ∧
    (∀ (cPlus cCross a : ℝ), (cPlus ≠ 0 ∨ cCross ≠ 0) → 0 < a → a < 4 * Real.pi →
      0 < (16 / a ^ 2) * (Real.sin (a / 4)) ^ 4 ∧
      0 < ‖z4GravitonOp kDiag (ttMode cPlus cCross) a - z4GravitonOp kAxis (ttMode cPlus cCross) a‖) ∧
    (∀ (cPlus cCross a : ℝ), 0 < a → a ≤ 2 * Real.pi →
      ((1 / Real.pi ^ 4) * a ^ 2) * Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2)) ≤
        ‖z4GravitonOp kDiag (ttMode cPlus cCross) a - z4GravitonOp kAxis (ttMode cPlus cCross) a‖) ∧
    (∀ (cPlus cCross a : ℝ), (cPlus ≠ 0 ∨ cCross ≠ 0) → 0 < a → a ≤ 9 / 10 →
      ‖d4GravitonOp kDiag (ttMode cPlus cCross) a - d4GravitonOp kAxis (ttMode cPlus cCross) a‖ <
        ‖z4GravitonOp kDiag (ttMode cPlus cCross) a - z4GravitonOp kAxis (ttMode cPlus cCross) a‖) := by
  have hBase := thm_d4_exact_fourier_o4_isotropy_and_z4_anisotropy_obstruction
  have hD4Err := hBase.2.2.1
  have hD4Iso := hBase.2.2.2.1
  have hZ4Obs := hBase.2.2.2.2.2
  have hInvar : ∀ (ω : ℝ) (k : Fin 4 → ℝ) (cPlus cCross a : ℝ),
      d4GravitonOp k (ttMode cPlus cCross) a ∈ TTSubspace ω ∧
      z4GravitonOp k (ttMode cPlus cCross) a ∈ TTSubspace ω := by
    intro ω k cPlus cCross a
    exact ⟨(TTSubspace ω).smul_mem _ (ttMode_mem_TTSubspace ω cPlus cCross),
      (TTSubspace ω).smul_mem _ (ttMode_mem_TTSubspace ω cPlus cCross)⟩
  have hMatch : ∀ (k : Fin 4 → ℝ) (cPlus cCross a : ℝ), 0 < a →
      ‖d4GravitonOp k (ttMode cPlus cCross) a - lichnerowiczIsoOp k (ttMode cPlus cCross) a‖ ≤
        (a ^ 4 / 180) * (euclidNormSq k) ^ 3 * Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2)) := by
    intro k cPlus cCross a ha
    unfold d4GravitonOp lichnerowiczIsoOp
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, frobenius_norm_ttMode]
    obtain ⟨h1, h2⟩ := hD4Err k a ha
    exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (Real.sqrt_nonneg _)
  have hIso : ∀ (k₁ k₂ : Fin 4 → ℝ) (cPlus cCross a : ℝ), 0 < a → euclidNormSq k₁ = euclidNormSq k₂ →
      ‖d4GravitonOp k₁ (ttMode cPlus cCross) a - d4GravitonOp k₂ (ttMode cPlus cCross) a‖ ≤
        (a ^ 4 / 90) * (euclidNormSq k₁) ^ 3 * Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2)) := by
    intro k₁ k₂ cPlus cCross a ha hNorm
    unfold d4GravitonOp
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, frobenius_norm_ttMode]
    exact mul_le_mul_of_nonneg_right (hD4Iso k₁ k₂ a ha hNorm) (Real.sqrt_nonneg _)
  have hZ4Eq : ∀ (cPlus cCross a : ℝ), 0 < a →
      ‖z4GravitonOp kDiag (ttMode cPlus cCross) a - z4GravitonOp kAxis (ttMode cPlus cCross) a‖ =
        ((16 / a ^ 2) * (Real.sin (a / 4)) ^ 4) * Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2)) := by
    intro cPlus cCross a ha
    unfold z4GravitonOp
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, frobenius_norm_ttMode, hZ4Obs.2.2.1 a ha,
      abs_of_nonneg (by positivity)]
  have hSqrtPos : ∀ cPlus cCross : ℝ, (cPlus ≠ 0 ∨ cCross ≠ 0) →
      0 < Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2)) := by
    intro cPlus cCross hne
    refine Real.sqrt_pos.mpr ?_
    rcases hne with h1 | h2
    · have := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg cCross]
    · have := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg cPlus]
  have hZ4Pos : ∀ (cPlus cCross a : ℝ), (cPlus ≠ 0 ∨ cCross ≠ 0) → 0 < a → a < 4 * Real.pi →
      0 < (16 / a ^ 2) * (Real.sin (a / 4)) ^ 4 ∧
      0 < ‖z4GravitonOp kDiag (ttMode cPlus cCross) a - z4GravitonOp kAxis (ttMode cPlus cCross) a‖ := by
    intro cPlus cCross a hne ha ha_lt
    have hlt := hZ4Obs.2.2.2 a ha ha_lt
    have hgap_pos : 0 < (16 / a ^ 2) * (Real.sin (a / 4)) ^ 4 := by
      rw [← hZ4Obs.2.2.1 a ha]
      linarith
    refine ⟨hgap_pos, ?_⟩
    rw [hZ4Eq cPlus cCross a ha]
    exact mul_pos hgap_pos (hSqrtPos cPlus cCross hne)
  have hZ4Lo : ∀ (cPlus cCross a : ℝ), 0 < a → a ≤ 2 * Real.pi →
      ((1 / Real.pi ^ 4) * a ^ 2) * Real.sqrt (2 * (cPlus ^ 2 + cCross ^ 2)) ≤
        ‖z4GravitonOp kDiag (ttMode cPlus cCross) a - z4GravitonOp kAxis (ttMode cPlus cCross) a‖ := by
    intro cPlus cCross a ha ha_le
    rw [hZ4Eq cPlus cCross a ha]
    exact mul_le_mul_of_nonneg_right (z4_splitting_lower_bound ha ha_le) (Real.sqrt_nonneg _)
  have hBeat : ∀ (cPlus cCross a : ℝ), (cPlus ≠ 0 ∨ cCross ≠ 0) → 0 < a → a ≤ 9 / 10 →
      ‖d4GravitonOp kDiag (ttMode cPlus cCross) a - d4GravitonOp kAxis (ttMode cPlus cCross) a‖ <
        ‖z4GravitonOp kDiag (ttMode cPlus cCross) a - z4GravitonOp kAxis (ttMode cPlus cCross) a‖ := by
    intro cPlus cCross a hne ha ha_le
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hNormEq : euclidNormSq kDiag = euclidNormSq kAxis := by
      rw [hZ4Obs.1.1, hZ4Obs.1.2]
    have hD4 := hIso kDiag kAxis cPlus cCross a ha hNormEq
    rw [hZ4Obs.1.2, one_pow, mul_one] at hD4
    have hZ4 := hZ4Lo cPlus cCross a ha (by linarith)
    have hpi4 : Real.pi ^ 4 < 99 := by
      have h1 : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hpi_lt (le_of_lt Real.pi_pos) (by norm_num)
      norm_num at h1
      linarith
    have ha4_lt : a ^ 4 / 90 < (1 / Real.pi ^ 4) * a ^ 2 := by
      have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
      have hpi4_pos : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
      have hstep : a ^ 2 / 90 < 1 / Real.pi ^ 4 := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 90) hpi4_pos]
        have ha2_le : a ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt ha) ha_le 2
        nlinarith
      have hmul := mul_lt_mul_of_pos_right hstep ha2_pos
      have hlhs : a ^ 2 / 90 * a ^ 2 = a ^ 4 / 90 := by ring
      linarith
    have hstrict := mul_lt_mul_of_pos_right ha4_lt (hSqrtPos cPlus cCross hne)
    linarith
  exact ⟨frobenius_norm_ttMode, hInvar, hMatch, hIso, hZ4Eq, hZ4Pos, hZ4Lo, hBeat⟩

end ReggeCurvatureContinuumLimitAndNonAbelianBianchi
end Work
