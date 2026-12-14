module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.BinaryTetrahedral
public import Work.Base.D4Roots
public import Work.Base.RealAnalysis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Orientation-Register Clocks, Multi-Species Light-Cone RG Running, and Gauge-Coupled `D_4` Curvature Bounds

Scope: Six constructive algebraic, representation-theoretic, analytic, and perturbation-theoretic
theorems governing counter-free unitary orientation clocks, inhomogeneous clock-domain leakage,
multi-species light-cone ratio renormalization-group flow, and gauge-coupled `D_4` dispersive
curvature:
1. `thm_uclr_unitary_cesaro_spectral_gap_and_trichotomy`:
   Proves exact unitary iterate isometry, coboundary telescoping
   `∑_{t < T} U^t (U - I) w = (U^T - I) w`, and the `O(1/T)` spectral-gap Cesàro decay bound
   `‖A_T(U) v‖_2^2 ≤ 4 ‖v‖_2^2 / (δ^2 T^2)` for any unitary `U` on `ℂ^d` without classical
   counters or dissipation, contrasted sharply against (a) invariant `1`-eigenvectors (`O(1)`
   permanent floor), (b) pairwise uncorrelated centered stochastic clocks (`E[(T^{-1} ∑ X_t)^2] =
   σ^2 / T`, `O(T^{-1/2})` RMS), and (c) an exact Pythagorean static-bias floor instantiated on an
   explicit rational unitary perturbation family `U_ε` with `‖v_∥(ε)‖_2 = 2 |ε| / (1 + ε^2) ≥ |ε|`
   and resulting astrophysical tolerance ceiling `|ε| ≤ B / (c_1 α_rad)`.
2. `thm_uclr_a4_and_2t_unitary_clock_register_anisotropy_cancellation`:
   Constructs concrete counter-free unitary clocks on the 12-state alternating register `A_4` and
   24-state binary tetrahedral register `2T = SL(2, 3)` (both cyclic shift unitaries and exact
   group-equivariant Cayley-Laplacian unitaries `U_Cay(A_4)` and `U_Cay(2T)`), verifies exact
   unitarity and spectral gaps (`√2` on `A_4` and all bosonic `2T` observables, `2 / √5` on all
   of `1^⊥ ⊂ ℂ^24`), proves exact trivial-irrep annihilation (`P_1 v = 0`) for all traceless
   degree-2 stress tensors on `A_4` and all degree-2 plus degree-4 hypercubic anisotropies on `2T`
   yielding `O(1/T)` counter-free cancellation, and establishes the degree-4 negative control
   showing that `A_4 ⊂ SO(3)` preserves the 3D cubic harmonic with residual `2/5` at `(1, 0, 0)`.
3. `thm_uclr_inhomogeneous_clock_domain_gradient_leakage`:
   Proves exact two-sided `O(1 / L_dom^2)` gradient-energy bounds for smooth periodic clock-phase
   modulations of domain size `L_dom`, exact vanishing of the odd `O(1 / L_dom)` shift for any
   reflection-symmetric 1-loop self-energy symbol, and sharp separation against the `O(1 / L_dom)`
   wall-bond fraction of piecewise-constant sharp domain walls.
4. `thm_uclr_rg_exact_solution_and_logarithmic_slow_running_wall`:
   Proves exact closed-form 1-loop RG ODE solutions via `HasDerivAt` for both IR-free (`U(1)` QED)
   and asymptotically free (`SU(N_c)`) multi-species light-cone differences `δ = (c_i - c_ref)/c_ref`,
   verifies strict IR attraction for `γ_0 > 0` alongside exact 1-loop anomalous dimensions
   (`γ_0^{QED} = 8(2 + N_f)/3`, `γ_0^{SU(N_c)} = 8(N_c^2 - 1)/(3 N_c) + 4 N_f / 3`, `γ_0^{Yuk} = 14/3`),
   and proves quantitative Logarithmic Slow-Running Wall lower bounds (`> 7/10` in pure QED,
   `> 1/4` in matter-enhanced QED, `> 1/900` in `SU(3)` QCD across `M_Pl` to `1 GeV`), establishing
   that perturbative RG attraction alone cannot bridge an `O(1)` UV speed splitting to `10^{-15}`.
5. `thm_uclr_d4_transverse_hessian_ball_and_z4_pinch`:
   Computes the exact Hessian `H_{D_4}(x)` of `ω_{D_4}^2(x) = (1/6) ∑_{r ∈ Φ^+(D_4)} (1 - cos(r · x))`
   via `HasDerivAt`, proves the exact quartic cross-moment identity
   `∑ (r · v)^2 (r · x)^2 = 2 (|v|^2 |x|^2 + 2 (v · x)^2)`, establishes the global analytic
   transverse curvature lower bound `v^T H_{D_4}(x) v ≥ (1 - |x|^2 / 6) |v|^2 > 0` on the open ball
   `|x| < √6`, proves `π / √2 < √6`, and exhibits the explicit transverse pinch at
   `x_* = (π/2, π/2, 0, 0)` where `v_*^T H_{Z^4}(x_*) v_* = 0` while `v_*^T H_{D_4}(x_*) v_* = 1/3 > 0`.
6. `thm_uclr_gauge_curvature_stability_and_strong_flux_breakdown`:
   Proves the conditional gauge-curvature perturbation stability bound
   `Re ⟨ψ, (C_0 + C_F) ψ⟩ ≥ (c_0(x) - κ_F ε_F) ‖ψ‖_2^2 > 0` for all weak magnetic/non-Abelian field
   strengths `ε_F < (1 - |x|^2 / 6) / κ_F` on the transverse `D_4` ball once a uniform-in-`a`
   commutator bound `|Re ⟨ψ, C_F ψ⟩| ≤ κ_F ε_F ‖ψ‖_2^2` is supplied, contrasted sharply against
   the exact non-perturbative `π`-flux Aharonov-Bohm diamond flat-band collapse
   `H_π(k)^3 = 4 H_π(k)` (`E(k) ∈ {-2, 0, +2}` for all `k ∈ ℝ`) versus the dispersive `Φ = 0` band.

Does not prove: Non-perturbative strong-coupling IR restoration of Lorentz invariance beyond
perturbative RG (e.g., strongly coupled holographic/large-`N` fixed points), dynamical emergence of
a boost-covariant clock from an arbitrary fixed-foliation lattice without symmetry protection, or
full interacting 4D dispersive Strichartz estimates in arbitrary non-Abelian Yang-Mills backgrounds.

Six public headline theorems:
1. `Work.D4UnitaryClocksAndLorentzRG.thm_uclr_unitary_cesaro_spectral_gap_and_trichotomy`
2. `Work.D4UnitaryClocksAndLorentzRG.thm_uclr_a4_and_2t_unitary_clock_register_anisotropy_cancellation`
3. `Work.D4UnitaryClocksAndLorentzRG.thm_uclr_inhomogeneous_clock_domain_gradient_leakage`
4. `Work.D4UnitaryClocksAndLorentzRG.thm_uclr_rg_exact_solution_and_logarithmic_slow_running_wall`
5. `Work.D4UnitaryClocksAndLorentzRG.thm_uclr_d4_transverse_hessian_ball_and_z4_pinch`
6. `Work.D4UnitaryClocksAndLorentzRG.thm_uclr_gauge_curvature_stability_and_strong_flux_breakdown`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4UnitaryClocksAndLorentzRG

open scoped Matrix
open Work.Base.BinaryTetrahedral
open Work.Base.D4
open Work.Base.RealAnalysis

/-! ## Section 1: Unitary Cesàro Spectral-Gap Decay, Stochastic Clocks, and Static-Bias Floor -/

/-- Squared Euclidean `ℓ^2` norm `‖x‖_2^2 = ∑_i |x_i|^2` of a complex vector `x : Fin d → ℂ`. -/
noncomputable def normSqC {d : ℕ} (x : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, Complex.normSq (x i)

/-- Standard Hermitian inner product `⟨x, y⟩ = ∑_i conj(x_i) y_i` on `ℂ^d`. -/
noncomputable def innerC {d : ℕ} (x y : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, star (x i) * y i

/-- `T`-step Cesàro average `(1 / T) ∑_{t < T} U^t v` for a matrix `U : M_d(ℂ)` and vector `v`. -/
noncomputable def cesaroAvgC {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (T : ℕ) (v : Fin d → ℂ) :
    Fin d → ℂ :=
  fun i => (1 / (T : ℂ)) * ∑ t : Fin T, (U ^ t.val *ᵥ v) i

/-- `T`-step unnormalized Cesàro sum `∑_{t < T} U^t v`. -/
noncomputable def cesaroSumC {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (T : ℕ) (v : Fin d → ℂ) :
    Fin d → ℂ :=
  fun i => ∑ t : Fin T, (U ^ t.val *ᵥ v) i

private theorem normSqC_nonneg {d : ℕ} (x : Fin d → ℂ) : 0 ≤ normSqC x :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

private theorem innerC_self_eq_normSqC {d : ℕ} (x : Fin d → ℂ) :
    innerC x x = (normSqC x : ℂ) := by
  unfold innerC normSqC
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

private theorem normSqC_add_sub_parallelogram {d : ℕ} (x y : Fin d → ℂ) :
    normSqC (fun i => x i + y i) + normSqC (fun i => x i - y i) =
      2 * normSqC x + 2 * normSqC y := by
  unfold normSqC
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem normSqC_sub_le {d : ℕ} (x y : Fin d → ℂ) :
    normSqC (fun i => x i - y i) ≤ 2 * normSqC x + 2 * normSqC y := by
  have hPar := normSqC_add_sub_parallelogram x y
  have hNN := normSqC_nonneg (fun i => x i + y i)
  linarith

private theorem normSqC_add_orth {d : ℕ} (x y : Fin d → ℂ) (hOrth : innerC x y = 0) :
    normSqC (fun i => x i + y i) = normSqC x + normSqC y := by
  have hInner : innerC (fun i => x i + y i) (fun i => x i + y i) =
      innerC x x + innerC x y + star (innerC x y) + innerC y y := by
    unfold innerC
    have hStar : star (∑ i : Fin d, star (x i) * y i) = ∑ i : Fin d, star (y i) * x i := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul, star_star, mul_comm]
    rw [hStar, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_add]
    ring
  rw [hOrth, star_zero, add_zero, add_zero, innerC_self_eq_normSqC, innerC_self_eq_normSqC,
    innerC_self_eq_normSqC, ← Complex.ofReal_add] at hInner
  exact Complex.ofReal_injective hInner

private theorem normSqC_smul {d : ℕ} (c : ℂ) (x : Fin d → ℂ) :
    normSqC (fun i => c * x i) = Complex.normSq c * normSqC x := by
  unfold normSqC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]

private theorem innerC_mulVec_left_unitary {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (x y : Fin d → ℂ) :
    innerC (U *ᵥ x) (U *ᵥ y) = innerC x y := by
  unfold innerC
  calc ∑ i : Fin d, star ((U *ᵥ x) i) * (U *ᵥ y) i
      = ∑ i : Fin d, (∑ j : Fin d, star (U i j) * star (x j)) * (∑ k : Fin d, U i k * y k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, star (x j) * (Uᴴ j i * U i k) * y k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply]
          ring
    _ = ∑ j : Fin d, ∑ k : Fin d, star (x j) * ((Uᴴ * U) j k) * y k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ j : Fin d, star (x j) * y j := by
          rw [hU]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hPt : ∀ k : Fin d, star (x j) * ((1 : Matrix (Fin d) (Fin d) ℂ) j k) * y k =
              if k = j then star (x j) * y j else 0 := by
            intro k
            by_cases hkj : k = j
            · subst hkj; simp
            · have hne : j ≠ k := fun h => hkj h.symm
              simp [hkj, hne]
          simp only [hPt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem normSqC_mulVec_unitary {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (x : Fin d → ℂ) :
    normSqC (U *ᵥ x) = normSqC x := by
  have hC : (normSqC (U *ᵥ x) : ℂ) = (normSqC x : ℂ) := by
    rw [← innerC_self_eq_normSqC, ← innerC_self_eq_normSqC]
    exact innerC_mulVec_left_unitary U hU x x
  exact Complex.ofReal_injective hC

private theorem unitary_pow {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) :
    ∀ t : ℕ, (U ^ t)ᴴ * (U ^ t) = 1 := by
  intro t
  induction t with
  | zero =>
    simp [pow_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.conjTranspose_mul]
    calc Uᴴ * (U ^ k)ᴴ * (U ^ k * U)
        = Uᴴ * (((U ^ k)ᴴ * U ^ k) * U) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (1 * U) := by rw [ih]
      _ = Uᴴ * U := by rw [Matrix.one_mul]
      _ = 1 := hU

private theorem normSqC_pow_unitary {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1)
    (t : ℕ) (x : Fin d → ℂ) :
    normSqC (U ^ t *ᵥ x) = normSqC x :=
  normSqC_mulVec_unitary (U ^ t) (unitary_pow U hU t) x

private theorem cesaroSumC_coboundary {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (w : Fin d → ℂ) (T : ℕ) :
    cesaroSumC U T ((U - 1) *ᵥ w) = (U ^ T - 1) *ᵥ w := by
  induction T with
  | zero =>
    ext i
    simp [cesaroSumC]
  | succ n ih =>
    ext i
    unfold cesaroSumC
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hPrev : (∑ x : Fin n, (U ^ x.val *ᵥ ((U - 1) *ᵥ w)) i) = ((U ^ n - 1) *ᵥ w) i := by
      have hEq := congrFun ih i
      simpa only [cesaroSumC] using hEq
    rw [hPrev]
    have hLast : (U ^ n *ᵥ ((U - 1) *ᵥ w)) i = ((U ^ (n + 1) - U ^ n) *ᵥ w) i := by
      rw [Matrix.mulVec_mulVec, mul_sub, Matrix.mul_one, ← pow_succ]
    rw [hLast]
    simp only [Matrix.sub_mulVec, Pi.sub_apply]
    ring

private theorem cesaroAvgC_coboundary_bound {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (w : Fin d → ℂ) (T : ℕ) (hT : 0 < T) :
    normSqC (cesaroAvgC U T ((U - 1) *ᵥ w)) ≤ 4 * normSqC w / (T : ℝ) ^ 2 := by
  have hAvg : cesaroAvgC U T ((U - 1) *ᵥ w) =
      fun i => (1 / (T : ℂ)) * ((U ^ T *ᵥ w) i - w i) := by
    ext i
    have hSum := congrFun (cesaroSumC_coboundary U w T) i
    simp only [cesaroAvgC, cesaroSumC] at hSum ⊢
    rw [hSum, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  rw [hAvg, normSqC_smul]
  have hDiff : normSqC (fun i => (U ^ T *ᵥ w) i - w i) ≤ 4 * normSqC w := by
    have hSub := normSqC_sub_le (U ^ T *ᵥ w) w
    rw [normSqC_pow_unitary U hU T w] at hSub
    linarith
  have hScalar : Complex.normSq (1 / (T : ℂ)) = 1 / (T : ℝ) ^ 2 := by
    rw [map_div₀, Complex.normSq_one, Complex.normSq_natCast]
    ring
  rw [hScalar]
  have hTpos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  calc (1 / (T : ℝ) ^ 2) * normSqC (fun i => (U ^ T *ᵥ w) i - w i)
      ≤ (1 / (T : ℝ) ^ 2) * (4 * normSqC w) :=
        mul_le_mul_of_nonneg_left hDiff (by positivity)
    _ = 4 * normSqC w / (T : ℝ) ^ 2 := by ring

private theorem cesaroAvgC_fixed_point {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) (hFix : U *ᵥ v = v) (T : ℕ) (hT : 0 < T) :
    cesaroAvgC U T v = v ∧ normSqC (cesaroAvgC U T v) = normSqC v := by
  have hPow : ∀ t : ℕ, U ^ t *ᵥ v = v := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hFix]
  have hAvg : cesaroAvgC U T v = v := by
    ext i
    unfold cesaroAvgC
    have hTerm : ∀ t : Fin T, (U ^ t.val *ᵥ v) i = v i := fun t => congrFun (hPow t.val) i
    simp only [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hTne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
    field_simp [hTne]
  exact ⟨hAvg, by rw [hAvg]⟩

private theorem innerC_fixed_coboundary_zero {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (vPar w : Fin d → ℂ) (hFix : U *ᵥ vPar = vPar) (T : ℕ) :
    innerC vPar ((U ^ T - 1) *ᵥ w) = 0 := by
  have hPow : U ^ T *ᵥ vPar = vPar := by
    induction T with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hFix]
  have hEq : innerC vPar (U ^ T *ᵥ w) = innerC vPar w := by
    calc innerC vPar (U ^ T *ᵥ w)
        = innerC (U ^ T *ᵥ vPar) (U ^ T *ᵥ w) := by rw [hPow]
      _ = innerC vPar w := innerC_mulVec_left_unitary (U ^ T) (unitary_pow U hU T) vPar w
  have hSub : innerC vPar ((U ^ T - 1) *ᵥ w) = innerC vPar (U ^ T *ᵥ w) - innerC vPar w := by
    unfold innerC
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    ring
  rw [hSub, hEq, sub_self]

/-- Uncorrelated zero-mean stochastic clock variance: holds algebraically for any real weight
    function `p : Ω → ℝ` (in particular any finite probability distribution) and pairwise
    uncorrelated centered variables `X_0, ..., X_{T-1}` of equal second moment `σ^2`, yielding
    exact Cesàro second moment `σ^2 / T` (`O(T^{-1/2})` RMS). -/
theorem stochastic_clock_cesaro_variance {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (T : ℕ) (hT : 0 < T) (X : Fin T → Ω → ℝ) (σSq : ℝ)
    (hVar : ∀ t : Fin T, (∑ ω : Ω, p ω * (X t ω) ^ 2) = σSq)
    (hUncorr : ∀ t s : Fin T, t ≠ s → (∑ ω : Ω, p ω * X t ω * X s ω) = 0) :
    (∑ ω : Ω, p ω * ((1 / (T : ℝ)) * ∑ t : Fin T, X t ω) ^ 2) = σSq / (T : ℝ) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have hExpand :
      (∑ ω : Ω, p ω * ((1 / (T : ℝ)) * ∑ t : Fin T, X t ω) ^ 2) =
      (1 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T, ∑ ω : Ω, p ω * X t ω * X s ω := by
    calc (∑ ω : Ω, p ω * ((1 / (T : ℝ)) * ∑ t : Fin T, X t ω) ^ 2)
        = (1 / (T : ℝ) ^ 2) * ∑ ω : Ω, p ω * (∑ t : Fin T, X t ω) * (∑ s : Fin T, X s ω) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => by ring
      _ = (1 / (T : ℝ) ^ 2) * ∑ ω : Ω, ∑ t : Fin T, ∑ s : Fin T, p ω * X t ω * X s ω := by
            congr 1
            refine Finset.sum_congr rfl fun ω _ => ?_
            calc p ω * (∑ t : Fin T, X t ω) * (∑ s : Fin T, X s ω)
                = (∑ t : Fin T, p ω * X t ω) * (∑ s : Fin T, X s ω) := by
                    have h1 : p ω * (∑ t : Fin T, X t ω) = ∑ t : Fin T, p ω * X t ω :=
                      Finset.mul_sum ..
                    rw [h1]
              _ = ∑ t : Fin T, (p ω * X t ω) * (∑ s : Fin T, X s ω) := Finset.sum_mul ..
              _ = ∑ t : Fin T, ∑ s : Fin T, p ω * X t ω * X s ω :=
                    Finset.sum_congr rfl fun t _ => Finset.mul_sum ..
      _ = (1 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T, ∑ ω : Ω, p ω * X t ω * X s ω := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
  rw [hExpand]
  have hDiag : (∑ t : Fin T, ∑ s : Fin T, ∑ ω : Ω, p ω * X t ω * X s ω) = (T : ℝ) * σSq := by
    calc (∑ t : Fin T, ∑ s : Fin T, ∑ ω : Ω, p ω * X t ω * X s ω)
        = ∑ t : Fin T, σSq := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single t]
            · calc (∑ ω : Ω, p ω * X t ω * X t ω)
                  = ∑ ω : Ω, p ω * (X t ω) ^ 2 :=
                    Finset.sum_congr rfl fun ω _ => by ring
                _ = σSq := hVar t
            · intro s _ hst
              exact hUncorr t s (Ne.symm hst)
            · intro hAbs; exact absurd (Finset.mem_univ t) hAbs
      _ = (T : ℝ) * σSq := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hDiag]
  field_simp [hTne]

/-- Real-valued rational entry `c(ε) = ((1 - ε^2)^2 - 4 ε^2) / (1 + ε^2)^2`. -/
noncomputable def biasedClock2C (ε : ℝ) : ℝ :=
  ((1 - ε ^ 2) ^ 2 - 4 * ε ^ 2) / (1 + ε ^ 2) ^ 2

/-- Real-valued rational entry `s(ε) = 4 ε (1 - ε^2) / (1 + ε^2)^2`. -/
noncomputable def biasedClock2S (ε : ℝ) : ℝ :=
  (4 * ε * (1 - ε ^ 2)) / (1 + ε ^ 2) ^ 2

/-- Explicit rational unitary static-bias perturbation family `U_ε = R(ε) diag(1, -1) R(ε)^T` on
    `ℂ^2` (`R(ε)` is the Cayley rotation by `ε : ℝ`), mixing weight `2 ε / (1 + ε^2)` into
    `ker(U_ε - I)` while remaining exact unitary (`U_ε^† U_ε = I`) at every `ε ∈ ℝ`. -/
noncomputable def biasedClock2 (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => (biasedClock2C ε : ℂ)
    | 0, 1 => (biasedClock2S ε : ℂ)
    | 1, 0 => (biasedClock2S ε : ℂ)
    | _, _ => ((-(biasedClock2C ε) : ℝ) : ℂ)

/-- Normalized `1`-eigenvector `u_+(ε)` of `biasedClock2 ε`. -/
noncomputable def biasedClock2EigPlus (ε : ℝ) : Fin 2 → ℂ :=
  fun i => if i.val = 0 then (((1 - ε ^ 2) / (1 + ε ^ 2) : ℝ) : ℂ)
           else ((2 * ε / (1 + ε ^ 2) : ℝ) : ℂ)

/-- Normalized `(-1)`-eigenvector `u_-(ε)` of `biasedClock2 ε`. -/
noncomputable def biasedClock2EigMinus (ε : ℝ) : Fin 2 → ℂ :=
  fun i => if i.val = 0 then (((-2 * ε) / (1 + ε ^ 2) : ℝ) : ℂ)
           else (((1 - ε ^ 2) / (1 + ε ^ 2) : ℝ) : ℂ)

/-- Canonical anisotropic observable `v_aniso = (0, 1)^T` (pure `(-1)`-eigenvector at `ε = 0`). -/
def anisoObs2 : Fin 2 → ℂ := fun i => if i.val = 0 then 0 else 1

private theorem biasedClock2_cs_sq (ε : ℝ) :
    biasedClock2C ε ^ 2 + biasedClock2S ε ^ 2 = 1 := by
  have hd : (1 + ε ^ 2 : ℝ) ≠ 0 := by positivity
  unfold biasedClock2C biasedClock2S
  field_simp [hd]
  ring

private theorem biasedClock2_unitary (ε : ℝ) :
    (biasedClock2 ε)ᴴ * biasedClock2 ε = 1 := by
  have hCS := biasedClock2_cs_sq ε
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, biasedClock2,
      Matrix.of_apply, Matrix.one_apply, Fin.val_zero, Fin.val_one, Fin.isValue,
      ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have h1 : biasedClock2C ε * biasedClock2C ε + biasedClock2S ε * biasedClock2S ε = 1 := by
      linarith [pow_two (biasedClock2C ε), pow_two (biasedClock2S ε)]
    rw [h1, Complex.ofReal_one]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have h0 : biasedClock2C ε * biasedClock2S ε + biasedClock2S ε * (-biasedClock2C ε) = 0 := by ring
    rw [h0, Complex.ofReal_zero]
    simp
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have h0 : biasedClock2S ε * biasedClock2C ε + (-biasedClock2C ε) * biasedClock2S ε = 0 := by ring
    rw [h0, Complex.ofReal_zero]
    simp
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have h1 : biasedClock2S ε * biasedClock2S ε + (-biasedClock2C ε) * (-biasedClock2C ε) = 1 := by
      linarith [pow_two (biasedClock2C ε), pow_two (biasedClock2S ε)]
    rw [h1, Complex.ofReal_one]

private theorem biasedClock2_eigs (ε : ℝ) :
    biasedClock2 ε *ᵥ biasedClock2EigPlus ε = biasedClock2EigPlus ε ∧
    biasedClock2 ε *ᵥ biasedClock2EigMinus ε = fun i => -(biasedClock2EigMinus ε i) := by
  have hd : (1 + ε ^ 2 : ℝ) ≠ 0 := by positivity
  constructor
  · ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, biasedClock2, biasedClock2EigPlus,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.isValue, ↓reduceIte, one_ne_zero]
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1; unfold biasedClock2C biasedClock2S; field_simp [hd]; ring
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1; unfold biasedClock2C biasedClock2S; field_simp [hd]; ring
  · ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, biasedClock2, biasedClock2EigMinus,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.isValue, ↓reduceIte, one_ne_zero]
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg]
      congr 1; unfold biasedClock2C biasedClock2S; field_simp [hd]; ring
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg]
      congr 1; unfold biasedClock2C biasedClock2S; field_simp [hd]; ring

private theorem biasedClock2_aniso_floor (ε : ℝ) (T : ℕ) (hT : 0 < T) :
    normSqC (cesaroAvgC (biasedClock2 ε) T anisoObs2) ≥
      (2 * ε / (1 + ε ^ 2)) ^ 2 := by
  have hdR : (1 + ε ^ 2 : ℝ) ≠ 0 := by positivity
  let a : ℂ := ((2 * ε / (1 + ε ^ 2) : ℝ) : ℂ)
  let b : ℂ := (((1 - ε ^ 2) / (1 + ε ^ 2) : ℝ) : ℂ)
  let vPar : Fin 2 → ℂ := fun i => a * biasedClock2EigPlus ε i
  let w : Fin 2 → ℂ := fun i => (-(1 / 2 : ℂ)) * (b * biasedClock2EigMinus ε i)
  have hDecomp : anisoObs2 = fun i => vPar i + ((biasedClock2 ε - 1) *ᵥ w) i := by
    have hE := biasedClock2_eigs ε
    ext i
    have hUw : ((biasedClock2 ε - 1) *ᵥ w) i = b * biasedClock2EigMinus ε i := by
      have hMul : (biasedClock2 ε *ᵥ w) i = -w i := by
        have hLin : (biasedClock2 ε *ᵥ (fun j => (-(1 / 2 : ℂ) * b) * biasedClock2EigMinus ε j)) i =
            (-(1 / 2 : ℂ) * b) * (biasedClock2 ε *ᵥ biasedClock2EigMinus ε) i := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have hW : w = fun j => (-(1 / 2 : ℂ) * b) * biasedClock2EigMinus ε j := by
          ext j; simp only [w]; ring
        rw [hW, hLin, hE.2]
        ring
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hMul, w]
      ring
    rw [hUw]
    fin_cases i
    · simp only [anisoObs2, vPar, a, b, biasedClock2EigPlus, biasedClock2EigMinus, ↓reduceIte]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      have h0 : 2 * ε / (1 + ε ^ 2) * ((1 - ε ^ 2) / (1 + ε ^ 2)) +
          (1 - ε ^ 2) / (1 + ε ^ 2) * (-2 * ε / (1 + ε ^ 2)) = 0 := by field_simp [hdR]; ring
      rw [h0, Complex.ofReal_zero]
    · simp only [anisoObs2, vPar, a, b, biasedClock2EigPlus, biasedClock2EigMinus,
        ↓reduceIte, one_ne_zero]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      have h1 : 2 * ε / (1 + ε ^ 2) * (2 * ε / (1 + ε ^ 2)) +
          (1 - ε ^ 2) / (1 + ε ^ 2) * ((1 - ε ^ 2) / (1 + ε ^ 2)) = 1 := by field_simp [hdR]; ring
      rw [h1, Complex.ofReal_one]
  have hFixPar : biasedClock2 ε *ᵥ vPar = vPar := by
    have hE := (biasedClock2_eigs ε).1
    ext i
    have hLin : (biasedClock2 ε *ᵥ vPar) i = a * (biasedClock2 ε *ᵥ biasedClock2EigPlus ε) i := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vPar]; ring
    rw [hLin, hE]
  have hAvgSplit : cesaroAvgC (biasedClock2 ε) T anisoObs2 =
      fun i => vPar i + cesaroAvgC (biasedClock2 ε) T ((biasedClock2 ε - 1) *ᵥ w) i := by
    rw [hDecomp]
    ext i
    have hLin : cesaroAvgC (biasedClock2 ε) T (fun j => vPar j + ((biasedClock2 ε - 1) *ᵥ w) j) i =
        cesaroAvgC (biasedClock2 ε) T vPar i +
          cesaroAvgC (biasedClock2 ε) T ((biasedClock2 ε - 1) *ᵥ w) i := by
      unfold cesaroAvgC
      have hPt : ∀ t : Fin T,
          ((biasedClock2 ε) ^ t.val *ᵥ (fun j => vPar j + ((biasedClock2 ε - 1) *ᵥ w) j)) i =
          ((biasedClock2 ε) ^ t.val *ᵥ vPar) i +
            ((biasedClock2 ε) ^ t.val *ᵥ ((biasedClock2 ε - 1) *ᵥ w)) i := by
        intro t
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      simp_rw [hPt]
      rw [Finset.sum_add_distrib, mul_add]
    rw [hLin, (cesaroAvgC_fixed_point (biasedClock2 ε) vPar hFixPar T hT).1]
  have hOrth : innerC vPar (cesaroAvgC (biasedClock2 ε) T ((biasedClock2 ε - 1) *ᵥ w)) = 0 := by
    have hCob := cesaroSumC_coboundary (biasedClock2 ε) w T
    have hAvgEq : cesaroAvgC (biasedClock2 ε) T ((biasedClock2 ε - 1) *ᵥ w) =
        fun i => (1 / (T : ℂ)) * (((biasedClock2 ε) ^ T - 1) *ᵥ w) i := by
      ext i
      have hS := congrFun hCob i
      simp only [cesaroAvgC, cesaroSumC] at hS ⊢
      rw [hS]
    rw [hAvgEq]
    have hScale : innerC vPar (fun i => (1 / (T : ℂ)) * (((biasedClock2 ε) ^ T - 1) *ᵥ w) i) =
        (1 / (T : ℂ)) * innerC vPar (((biasedClock2 ε) ^ T - 1) *ᵥ w) := by
      unfold innerC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hScale, innerC_fixed_coboundary_zero (biasedClock2 ε) (biasedClock2_unitary ε)
      vPar w hFixPar T, mul_zero]
  have hPyth : normSqC (cesaroAvgC (biasedClock2 ε) T anisoObs2) =
      normSqC vPar + normSqC (cesaroAvgC (biasedClock2 ε) T ((biasedClock2 ε - 1) *ᵥ w)) := by
    rw [hAvgSplit]
    exact normSqC_add_orth _ _ hOrth
  have hParNorm : normSqC vPar = (2 * ε / (1 + ε ^ 2)) ^ 2 := by
    have hUnit : normSqC (biasedClock2EigPlus ε) = 1 := by
      unfold normSqC biasedClock2EigPlus
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, Complex.normSq_ofReal]
      field_simp [hdR]
      ring
    rw [show vPar = fun i => a * biasedClock2EigPlus ε i from rfl, normSqC_smul, hUnit, mul_one]
    simp only [a, Complex.normSq_ofReal]
    ring
  have hRemNN := normSqC_nonneg (cesaroAvgC (biasedClock2 ε) T ((biasedClock2 ε - 1) *ᵥ w))
  linarith

/-- **Headline Theorem 1 (`UCLR` Unitary Spectral-Gap Cesàro Decay & Clock-Regime Trichotomy).**

Scope: Proves exact unitary `O(1/T)` Cesàro collapse without classical counters or dissipation for
every finite-dimensional unitary operator `U` (`U^† U = I`) on coboundaries `v = (U - I) w` and on
orthogonal eigenbasis decompositions with spectral gap `|λ_k - 1| ≥ δ > 0`, contrasted directly
against (a) invariant `1`-eigenvectors (`O(1)` permanent floor), (b) pairwise uncorrelated zero-mean
stochastic clocks (`σ^2 / T` variance, `O(T^{-1/2})` RMS), and (c) exact Pythagorean static-bias
floors instantiated on the rational unitary perturbation family `biasedClock2 ε` (`≥ (2ε/(1+ε^2))^2
≥ ε^2` for `|ε| ≤ 1`) with the resulting astrophysical Crab-Nebula bias ceiling
`|ε| ≤ B / (c_1 α_rad)`.

Does not prove: Dynamical suppression of an uncompensated static `1`-eigenvector bias without
symmetry protection of the clock generator. -/
theorem thm_uclr_unitary_cesaro_spectral_gap_and_trichotomy :
    -- (1) Exact unitary coboundary telescoping and `O(1/T)` Cesàro bound
    (∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ), Uᴴ * U = 1 →
      ∀ (w : Fin d → ℂ) (T : ℕ), 0 < T →
        cesaroSumC U T ((U - 1) *ᵥ w) = (U ^ T - 1) *ᵥ w ∧
        normSqC (cesaroAvgC U T ((U - 1) *ᵥ w)) ≤ 4 * normSqC w / (T : ℝ) ^ 2) ∧
    -- (2) Spectral-gap eigenbasis bound `‖A_T(U) v‖_2^2 ≤ 4 ‖v‖_2^2 / (δ^2 T^2)`
    (∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ), Uᴴ * U = 1 →
      ∀ (e : Fin d → Fin d → ℂ) (lam c : Fin d → ℂ) (δ : ℝ),
        0 < δ →
        (∀ k : Fin d, U *ᵥ e k = fun i => lam k * e k i) →
        (∀ j k : Fin d, innerC (e j) (e k) = if j = k then 1 else 0) →
        (∀ k : Fin d, c k ≠ 0 → δ ^ 2 ≤ Complex.normSq (lam k - 1)) →
        ∀ (T : ℕ), 0 < T →
          let v : Fin d → ℂ := fun i => ∑ k : Fin d, c k * e k i
          normSqC (cesaroAvgC U T v) ≤ 4 * normSqC v / (δ ^ 2 * (T : ℝ) ^ 2)) ∧
    -- (3) Exact `O(1)` invariant floor vs `O(T^{-1/2})` uncorrelated stochastic clock vs `O(1/T)`
    (∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) (v0 : Fin d → ℂ) (T : ℕ),
      U *ᵥ v0 = v0 → 0 < T → normSqC (cesaroAvgC U T v0) = normSqC v0) ∧
    (∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (T : ℕ), 0 < T → ∀ (X : Fin T → Ω → ℝ) (σSq : ℝ),
      (∀ t, (∑ ω : Ω, p ω * (X t ω) ^ 2) = σSq) →
      (∀ t s, t ≠ s → (∑ ω : Ω, p ω * X t ω * X s ω) = 0) →
      (∑ ω : Ω, p ω * ((1 / (T : ℝ)) * ∑ t : Fin T, X t ω) ^ 2) = σSq / (T : ℝ)) ∧
    -- (4) Exact Pythagorean static-bias floor and explicit unitary bias witness + Crab ceiling
    (∀ (ε : ℝ) (T : ℕ), 0 < T →
      (biasedClock2 ε)ᴴ * biasedClock2 ε = 1 ∧
      normSqC (cesaroAvgC (biasedClock2 ε) T anisoObs2) ≥ (2 * ε / (1 + ε ^ 2)) ^ 2 ∧
      (|ε| ≤ 1 → normSqC (cesaroAvgC (biasedClock2 ε) T anisoObs2) ≥ ε ^ 2)) ∧
    (∀ (αRad c1 B ε : ℝ), 0 < αRad → 0 < c1 → 0 ≤ B →
      αRad * (c1 * |ε|) ≤ B → |ε| ≤ B / (c1 * αRad)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d U hU w T hT
    exact ⟨cesaroSumC_coboundary U w T, cesaroAvgC_coboundary_bound U hU w T hT⟩
  · intro d U hU e lam c δ hδ hEig hOrtho hGap T hT
    dsimp only
    let v : Fin d → ℂ := fun i => ∑ k : Fin d, c k * e k i
    let coeffW : Fin d → ℂ := fun k => if c k = 0 then 0 else c k / (lam k - 1)
    let w : Fin d → ℂ := fun i => ∑ k : Fin d, coeffW k * e k i
    have hCob : (U - 1) *ᵥ w = v := by
      ext i
      have hMul : (U *ᵥ w) i = ∑ k : Fin d, coeffW k * (U *ᵥ e k) i := by
        simp only [Matrix.mulVec, dotProduct, w]
        calc ∑ j : Fin d, U i j * ∑ k : Fin d, coeffW k * e k j
            = ∑ j : Fin d, ∑ k : Fin d, coeffW k * (U i j * e k j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k : Fin d, ∑ j : Fin d, coeffW k * (U i j * e k j) := Finset.sum_comm
          _ = ∑ k : Fin d, coeffW k * ∑ j : Fin d, U i j * e k j :=
                Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hMul, w, v]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hEig k]
      by_cases hck : c k = 0
      · simp [coeffW, hck]
      · have hNe : lam k - 1 ≠ 0 := by
          intro h0
          have hSq := hGap k hck
          rw [h0, Complex.normSq_zero] at hSq
          nlinarith
        simp only [coeffW, hck, ↓reduceIte]
        field_simp [hNe]
    have hParseval : ∀ (a : Fin d → ℂ),
        normSqC (fun i => ∑ k : Fin d, a k * e k i) = ∑ k : Fin d, Complex.normSq (a k) := by
      intro a
      have hC : (normSqC (fun i => ∑ k : Fin d, a k * e k i) : ℂ) =
          ((∑ k : Fin d, Complex.normSq (a k) : ℝ) : ℂ) := by
        rw [← innerC_self_eq_normSqC, Complex.ofReal_sum]
        unfold innerC
        calc ∑ i : Fin d, star (∑ j : Fin d, a j * e j i) * ∑ k : Fin d, a k * e k i
            = ∑ j : Fin d, ∑ k : Fin d, star (a j) * a k * innerC (e j) (e k) := by
                have h1 : ∀ i : Fin d,
                    star (∑ j : Fin d, a j * e j i) * ∑ k : Fin d, a k * e k i =
                    ∑ j : Fin d, ∑ k : Fin d, star (a j) * a k * (star (e j i) * e k i) := by
                  intro i
                  rw [star_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [star_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by ring
                simp_rw [h1]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                unfold innerC
                rw [Finset.mul_sum]
          _ = ∑ j : Fin d, (Complex.normSq (a j) : ℂ) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_eq_single j]
                · rw [hOrtho j j]
                  simp only [↓reduceIte, mul_one, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
                · intro k _ hkj
                  have hne : j ≠ k := Ne.symm hkj
                  rw [hOrtho j k]
                  simp only [hne, ↓reduceIte, mul_zero]
                · intro hAbs; exact absurd (Finset.mem_univ j) hAbs
      exact Complex.ofReal_injective hC
    have hWLe : normSqC w ≤ normSqC v / δ ^ 2 := by
      rw [hParseval coeffW, hParseval c, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← div_eq_mul_inv]
      by_cases hck : c k = 0
      · simp only [coeffW, hck, ↓reduceIte, Complex.normSq_zero, zero_div, le_refl]
      · simp only [coeffW, hck, ↓reduceIte, map_div₀]
        have hDen : δ ^ 2 ≤ Complex.normSq (lam k - 1) := hGap k hck
        have hδ2 : 0 < δ ^ 2 := by positivity
        exact div_le_div_of_nonneg_left (Complex.normSq_nonneg (c k)) hδ2 hDen
    have hBound := cesaroAvgC_coboundary_bound U hU w T hT
    rw [hCob] at hBound
    have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
    calc normSqC (cesaroAvgC U T v)
        ≤ 4 * normSqC w / (T : ℝ) ^ 2 := hBound
      _ ≤ 4 * (normSqC v / δ ^ 2) / (T : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWLe (by norm_num)) (le_of_lt hT2)
      _ = 4 * normSqC v / (δ ^ 2 * (T : ℝ) ^ 2) := by ring
  · intro d U v0 T hFix hT
    exact (cesaroAvgC_fixed_point U v0 hFix T hT).2
  · intro Ω _ p T _hT X σSq hVar hUncorr
    exact stochastic_clock_cesaro_variance p T _hT X σSq hVar hUncorr
  · intro ε T hT
    refine ⟨biasedClock2_unitary ε, biasedClock2_aniso_floor ε T hT, ?_⟩
    intro hAbs
    have hFloor := biasedClock2_aniso_floor ε T hT
    have hEps2 : ε ^ 2 ≤ 1 := by
      have h1 : |ε| * |ε| ≤ 1 * 1 := mul_le_mul hAbs hAbs (abs_nonneg ε) (by norm_num)
      rw [mul_one, ← pow_two, sq_abs] at h1
      exact h1
    have hRatio : ε ^ 2 ≤ (2 * ε / (1 + ε ^ 2)) ^ 2 := by
      have hd : 0 < (1 + ε ^ 2) ^ 2 := by positivity
      rw [div_pow, le_div_iff₀ hd]
      have hFac : (2 * ε) ^ 2 - ε ^ 2 * (1 + ε ^ 2) ^ 2 =
          ε ^ 2 * (1 - ε ^ 2) * (3 + ε ^ 2) := by ring
      have hNN : 0 ≤ ε ^ 2 * (1 - ε ^ 2) * (3 + ε ^ 2) := by
        have h1 : 0 ≤ 1 - ε ^ 2 := by linarith
        positivity
      linarith
    linarith
  · intro αRad c1 B ε hα hc1 _ hBound
    have hDen : 0 < c1 * αRad := mul_pos hc1 hα
    rw [le_div_iff₀ hDen]
    linarith

/-! ## Section 2: Concrete `A_4` (`d = 12`) and `2T` (`d = 24`) Unitary Orientation-Register Clocks -/

/-- Exact cyclic permutation shift unitary `S_d` on `ℂ^d`: `(S_d x)_j = x_{(j + 1) mod d}`. -/
def cyclicShiftC (d : ℕ) (_hd : 0 < d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if j.val = (i.val + 1) % d then 1 else 0

/-- Exact coboundary witness `w_j = ∑_{r < j} v_r` for any mean-zero vector `v ∈ ℂ^d`. -/
def cyclicCoboundary {d : ℕ} (v : Fin d → ℂ) : Fin d → ℂ :=
  fun j => ∑ r : Fin d, if r.val < j.val then v r else 0

private theorem cyclicShiftC_unitary (d : ℕ) (hd : 0 < d) :
    (cyclicShiftC d hd)ᴴ * cyclicShiftC d hd = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicShiftC, Matrix.of_apply,
    Matrix.one_apply]
  let k0 : Fin d := ⟨(i.val + d - 1) % d, Nat.mod_lt _ hd⟩
  have hMod : ∀ k : Fin d, (k.val + 1) % d = i.val ↔ k = k0 := by
    intro k
    constructor
    · intro h
      apply Fin.ext
      simp only [k0]
      have hk := k.isLt
      have hi := i.isLt
      by_cases hk1 : k.val + 1 < d
      · rw [Nat.mod_eq_of_lt hk1] at h
        have hEq : i.val + d - 1 = k.val + d := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hkEq : k.val + 1 = d := by omega
        rw [hkEq, Nat.mod_self] at h
        have hi0 : i.val = 0 := h.symm
        rw [hi0]
        have hEq : 0 + d - 1 = k.val := by omega
        rw [hEq, Nat.mod_eq_of_lt hk]
    · intro h
      subst h
      simp only [k0]
      have hi := i.isLt
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.zero_add]
        have h1 : (d - 1) % d = d - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, show d - 1 + 1 = d by omega, Nat.mod_self]
      · have h1 : (i.val + d - 1) % d = i.val - 1 := by
          have hEq : i.val + d - 1 = (i.val - 1) + d := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  rw [Finset.sum_eq_single k0]
  · have hEq0 : i.val = (k0.val + 1) % d := ((hMod k0).mpr rfl).symm
    simp only [hEq0, ↓reduceIte, star_one, one_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hEq0]
    · have hne : j.val ≠ (k0.val + 1) % d := by
        intro heq
        apply hij
        apply Fin.ext
        omega
      simp [hij, hne]
  · intro k _ hk
    have hne : i.val ≠ (k.val + 1) % d := fun heq => hk ((hMod k).mp heq.symm)
    simp [hne]
  · intro hAbs; exact absurd (Finset.mem_univ k0) hAbs

private theorem cyclicShiftC_coboundary_eq {d : ℕ} (hd : 0 < d) (v : Fin d → ℂ)
    (hZero : ∑ r : Fin d, v r = 0) :
    (cyclicShiftC d hd - 1) *ᵥ cyclicCoboundary v = v := by
  ext i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, cyclicShiftC, Matrix.of_apply]
  let jNext : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩
  have hShift : (∑ j : Fin d, (if j.val = (i.val + 1) % d then (1 : ℂ) else 0) *
      cyclicCoboundary v j) = cyclicCoboundary v jNext := by
    rw [Finset.sum_eq_single jNext]
    · simp [jNext]
    · intro j _ hj
      have hne : j.val ≠ (i.val + 1) % d := fun h => hj (Fin.ext h)
      simp [hne]
    · intro hAbs; exact absurd (Finset.mem_univ jNext) hAbs
  rw [hShift]
  unfold cyclicCoboundary
  by_cases hi : i.val + 1 < d
  · have hjv : jNext.val = i.val + 1 := Nat.mod_eq_of_lt hi
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [hjv]
    · intro r _ hri
      have hrNe : r.val ≠ i.val := fun h => hri (Fin.ext h)
      by_cases hlt : r.val < i.val
      · have hlt2 : r.val < jNext.val := by omega
        simp [hlt, hlt2]
      · have hge2 : ¬ r.val < jNext.val := by omega
        simp [hlt, hge2]
    · intro hAbs; exact absurd (Finset.mem_univ i) hAbs
  · have hiLast : i.val + 1 = d := by have := i.isLt; omega
    have hjv : jNext.val = 0 := by simp [jNext, hiLast]
    have hZero0 : (∑ r : Fin d, if r.val < jNext.val then v r else 0) = 0 := by
      simp [hjv]
    rw [hZero0, zero_sub]
    have hSplit : (∑ r : Fin d, if r.val < i.val then v r else 0) + v i = ∑ r : Fin d, v r := by
      have hAll : ∀ r : Fin d, (if r.val < i.val then v r else 0) +
          (if r = i then v r else 0) = v r := by
        intro r
        by_cases hri : r = i
        · subst hri; simp
        · have hlt : r.val < i.val := by
            have := r.isLt
            have hne : r.val ≠ i.val := fun h => hri (Fin.ext h)
            omega
          simp [hri, hlt]
      have hSingle : (∑ r : Fin d, if r = i then v r else 0) = v i := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hSingle, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => hAll r
    linear_combination -hSplit - hZero

/-- Exact `A_4` Cayley adjacency indicator for the 8 order-3 generators (complete tripartite
    graph `K_{4,4,4}` across the 3 Klein-4 cosets `g.val / 4` of `a4Rot3`). -/
def a4AdjInt (g h : Fin 12) : ℤ := if g.val / 4 ≠ h.val / 4 then 1 else 0

/-- Normalized `A_4` Cayley-graph Laplacian `H_{A_4} = I - (1/8) A_{A_4}` on `ℂ^{12}`. -/
noncomputable def a4Laplacian : Matrix (Fin 12) (Fin 12) ℂ :=
  (1 : Matrix (Fin 12) (Fin 12) ℂ) - (1 / 8 : ℂ) • Matrix.of fun g h => (a4AdjInt g h : ℂ)

/-- Exact `A_4` Cayley-graph projector onto the trivial irrep `1` (`(P_1)_{gh} = 1 / 12`). -/
noncomputable def a4ProjTriv : Matrix (Fin 12) (Fin 12) ℂ :=
  Matrix.of fun _ _ => (1 / 12 : ℂ)

/-- Exact `A_4` Cayley-graph projector onto `1' ⊕ 1''` via the tripartite Klein-4 coset partition
    `g.val / 4` (`P_{1'⊕1''} = 2 (P_1 - A_{A_4} / 8)`). -/
noncomputable def a4ProjAbelian : Matrix (Fin 12) (Fin 12) ℂ :=
  Matrix.of fun g h => if g.val / 4 = h.val / 4 then (1 / 6 : ℂ) else (-1 / 12 : ℂ)

/-- Exact `A_4` Cayley-graph projector onto the 9D irrep-3 stress sector `3 ⊗ 3`. -/
noncomputable def a4ProjStress : Matrix (Fin 12) (Fin 12) ℂ :=
  (1 : Matrix (Fin 12) (Fin 12) ℂ) - a4ProjTriv - a4ProjAbelian

/-- Group-equivariant Cayley-Laplacian unitary clock `U_Cay(A_4) = (I - i H_{A_4})(I + i H_{A_4})^{-1}`
    on `ℂ^{12}`, with exact spectrum `{1^{(1)}, (-i)^{(9)}, ((-5 - 12i)/13)^{(2)}}` and gap `√2`. -/
noncomputable def a4CayleyUnitary : Matrix (Fin 12) (Fin 12) ℂ :=
  a4ProjTriv + (-Complex.I) • a4ProjStress +
    (((-5 : ℂ) - 12 * Complex.I) / 13) • a4ProjAbelian

private theorem a4Laplacian_spectral :
    a4Laplacian = a4ProjStress + (3 / 2 : ℂ) • a4ProjAbelian := by
  ext g h
  simp only [a4Laplacian, a4AdjInt, a4ProjStress, a4ProjTriv, a4ProjAbelian,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul]
  by_cases hCos : g.val / 4 = h.val / 4
  · by_cases hEq : g = h
    · simp [hEq]; ring
    · simp [hCos, hEq]; ring
  · have hEq : g ≠ h := fun he => hCos (by rw [he])
    simp [hCos, hEq]; ring

private theorem a4Proj_traces :
    Matrix.trace a4ProjTriv = 1 ∧
    Matrix.trace a4ProjStress = 9 ∧
    Matrix.trace a4ProjAbelian = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag, a4ProjTriv]
  · simp [Matrix.trace, Matrix.diag, a4ProjStress, a4ProjTriv, a4ProjAbelian]; norm_num
  · simp [Matrix.trace, Matrix.diag, a4ProjAbelian]; norm_num

/-- Exact integer-scaled `A_4` spectral projector entries (`12 P_a`). -/
private def a4P1Int (_ _ : Fin 12) : ℤ := 1
private def a4PAInt (g h : Fin 12) : ℤ := if g.val / 4 = h.val / 4 then 2 else -1
private def a4PSInt (g h : Fin 12) : ℤ :=
  (if g = h then 12 else 0) - a4P1Int g h - a4PAInt g h

private theorem a4ProjInt_identities :
    (∀ g h : Fin 12, (∑ k : Fin 12, a4P1Int g k * a4P1Int k h) = 12 * a4P1Int g h) ∧
    (∀ g h : Fin 12, (∑ k : Fin 12, a4PAInt g k * a4PAInt k h) = 12 * a4PAInt g h) ∧
    (∀ g h : Fin 12, (∑ k : Fin 12, a4PSInt g k * a4PSInt k h) = 12 * a4PSInt g h) ∧
    (∀ g h : Fin 12, (∑ k : Fin 12, a4P1Int g k * a4PAInt k h) = 0) ∧
    (∀ g h : Fin 12, (∑ k : Fin 12, a4P1Int g k * a4PSInt k h) = 0) ∧
    (∀ g h : Fin 12, (∑ k : Fin 12, a4PAInt g k * a4PSInt k h) = 0) := by
  decide

private theorem a4Proj_scaled (g h : Fin 12) :
    a4ProjTriv g h = (1 / 12 : ℂ) * (a4P1Int g h : ℂ) ∧
    a4ProjAbelian g h = (1 / 12 : ℂ) * (a4PAInt g h : ℂ) ∧
    a4ProjStress g h = (1 / 12 : ℂ) * (a4PSInt g h : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [a4ProjTriv, a4P1Int]
  · simp only [a4ProjAbelian, a4PAInt, Matrix.of_apply]
    split_ifs <;> norm_num
  · simp only [a4ProjStress, a4ProjTriv, a4ProjAbelian, a4PSInt, a4P1Int, a4PAInt,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    split_ifs <;> push_cast <;> ring

private theorem a4Proj_herm_and_orth :
    a4ProjTrivᴴ = a4ProjTriv ∧ a4ProjAbelianᴴ = a4ProjAbelian ∧ a4ProjStressᴴ = a4ProjStress ∧
    a4ProjTriv * a4ProjTriv = a4ProjTriv ∧
    a4ProjAbelian * a4ProjAbelian = a4ProjAbelian ∧
    a4ProjStress * a4ProjStress = a4ProjStress ∧
    a4ProjTriv * a4ProjAbelian = 0 ∧
    a4ProjTriv * a4ProjStress = 0 ∧
    a4ProjAbelian * a4ProjStress = 0 ∧
    a4ProjAbelian * a4ProjTriv = 0 ∧
    a4ProjStress * a4ProjTriv = 0 ∧
    a4ProjStress * a4ProjAbelian = 0 := by
  obtain ⟨h11, hAA, hSS, h1A, h1S, hAS⟩ := a4ProjInt_identities
  have hSym1 : a4ProjTrivᴴ = a4ProjTriv := by
    ext g h
    simp only [Matrix.conjTranspose_apply, a4ProjTriv, Matrix.of_apply, star_div₀, star_one,
      star_ofNat]
  have hSymA : a4ProjAbelianᴴ = a4ProjAbelian := by
    ext g h
    simp only [Matrix.conjTranspose_apply, a4ProjAbelian, Matrix.of_apply]
    by_cases heq : g.val / 4 = h.val / 4
    · have h2 : h.val / 4 = g.val / 4 := heq.symm
      rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
          ite_eq_left_iff.mpr (fun hn => absurd heq hn)]
      simp only [star_div₀, star_one, star_ofNat]
    · have h2 : h.val / 4 ≠ g.val / 4 := fun h' => heq h'.symm
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2),
          ite_eq_right_iff.mpr (fun hp => absurd hp heq)]
      simp only [star_div₀, star_neg, star_one, star_ofNat]
  have hSymS : a4ProjStressᴴ = a4ProjStress := by
    simp only [a4ProjStress, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSym1, hSymA]
  have hMul : ∀ (P Q : Matrix (Fin 12) (Fin 12) ℂ) (p q : Fin 12 → Fin 12 → ℤ),
      (∀ g h, P g h = (1 / 12 : ℂ) * (p g h : ℂ)) →
      (∀ g h, Q g h = (1 / 12 : ℂ) * (q g h : ℂ)) →
      ∀ g h, (P * Q) g h = (1 / 144 : ℂ) * ((∑ k : Fin 12, p g k * q k h : ℤ) : ℂ) := by
    intro P Q p q hP hQ g h
    simp only [Matrix.mul_apply, hP, hQ, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hP11 : a4ProjTriv * a4ProjTriv = a4ProjTriv := by
    ext g h
    rw [hMul _ _ _ _ (fun a b => (a4Proj_scaled a b).1) (fun a b => (a4Proj_scaled a b).1) g h,
      h11 g h, (a4Proj_scaled g h).1]
    push_cast; ring
  have hPAA : a4ProjAbelian * a4ProjAbelian = a4ProjAbelian := by
    ext g h
    rw [hMul _ _ _ _ (fun a b => (a4Proj_scaled a b).2.1) (fun a b => (a4Proj_scaled a b).2.1) g h,
      hAA g h, (a4Proj_scaled g h).2.1]
    push_cast; ring
  have hPSS : a4ProjStress * a4ProjStress = a4ProjStress := by
    ext g h
    rw [hMul _ _ _ _ (fun a b => (a4Proj_scaled a b).2.2) (fun a b => (a4Proj_scaled a b).2.2) g h,
      hSS g h, (a4Proj_scaled g h).2.2]
    push_cast; ring
  have hP1A : a4ProjTriv * a4ProjAbelian = 0 := by
    ext g h
    rw [hMul _ _ _ _ (fun a b => (a4Proj_scaled a b).1) (fun a b => (a4Proj_scaled a b).2.1) g h,
      h1A g h]
    simp
  have hP1S : a4ProjTriv * a4ProjStress = 0 := by
    ext g h
    rw [hMul _ _ _ _ (fun a b => (a4Proj_scaled a b).1) (fun a b => (a4Proj_scaled a b).2.2) g h,
      h1S g h]
    simp
  have hPAS : a4ProjAbelian * a4ProjStress = 0 := by
    ext g h
    rw [hMul _ _ _ _ (fun a b => (a4Proj_scaled a b).2.1) (fun a b => (a4Proj_scaled a b).2.2) g h,
      hAS g h]
    simp
  have hPA1 : a4ProjAbelian * a4ProjTriv = 0 := by
    have h := congrArg Matrix.conjTranspose hP1A
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hSym1, hSymA] using h
  have hPS1 : a4ProjStress * a4ProjTriv = 0 := by
    have h := congrArg Matrix.conjTranspose hP1S
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hSym1, hSymS] using h
  have hPSA : a4ProjStress * a4ProjAbelian = 0 := by
    have h := congrArg Matrix.conjTranspose hPAS
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hSymA, hSymS] using h
  exact ⟨hSym1, hSymA, hSymS, hP11, hPAA, hPSS, hP1A, hP1S, hPAS, hPA1, hPS1, hPSA⟩

private theorem a4CayleyUnitary_eq_cayley :
    ((1 : Matrix (Fin 12) (Fin 12) ℂ) + Complex.I • a4Laplacian) * a4CayleyUnitary =
    (1 : Matrix (Fin 12) (Fin 12) ℂ) - Complex.I • a4Laplacian := by
  obtain ⟨_, _, _, h11, hAA, hSS2, h1A, h1S, hAS, hA1, hS1m, hSA2⟩ := a4Proj_herm_and_orth
  have h1Decomp : (1 : Matrix (Fin 12) (Fin 12) ℂ) = a4ProjTriv + a4ProjStress + a4ProjAbelian := by
    simp only [a4ProjStress]; abel
  have hL : (1 : Matrix (Fin 12) (Fin 12) ℂ) + Complex.I • a4Laplacian =
      a4ProjTriv + (1 + Complex.I) • a4ProjStress + (1 + (3 / 2 : ℂ) * Complex.I) • a4ProjAbelian := by
    rw [a4Laplacian_spectral, h1Decomp]
    ext g h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hR : (1 : Matrix (Fin 12) (Fin 12) ℂ) - Complex.I • a4Laplacian =
      a4ProjTriv + (1 - Complex.I) • a4ProjStress + (1 - (3 / 2 : ℂ) * Complex.I) • a4ProjAbelian := by
    rw [a4Laplacian_spectral, h1Decomp]
    ext g h
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hS : (-Complex.I) * (1 + Complex.I) = 1 - Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  have hA : (((-5 : ℂ) - 12 * Complex.I) / 13) * (1 + (3 / 2 : ℂ) * Complex.I) =
      1 - (3 / 2 : ℂ) * Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hL, hR, a4CayleyUnitary]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    h11, hAA, hSS2, h1A, h1S, hAS, hA1, hS1m, hSA2, smul_zero, add_zero, zero_add, hS, hA]

private theorem a4CayleyUnitary_unitary :
    a4CayleyUnitaryᴴ * a4CayleyUnitary = 1 := by
  obtain ⟨hS1, hSA, hSS, h11, hAA, hSS2, h1A, h1S, hAS, hA1, hS1m, hSA2⟩ := a4Proj_herm_and_orth
  let μS : ℂ := -Complex.I
  let μA : ℂ := ((-5 : ℂ) - 12 * Complex.I) / 13
  have hU : a4CayleyUnitary = a4ProjTriv + μS • a4ProjStress + μA • a4ProjAbelian := rfl
  have hUH : a4CayleyUnitaryᴴ =
      a4ProjTriv + star μS • a4ProjStress + star μA • a4ProjAbelian := by
    rw [hU, Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hS1, hSS, hSA]
  have hμS : μS * star μS = 1 := by
    simp [μS, Complex.I_mul_I]
  have hμA : μA * star μA = 1 := by
    simp only [μA, star_div₀, star_sub, star_neg, star_mul, star_ofNat, Complex.star_def,
      Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  rw [hUH, hU]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    h11, hAA, hSS2, h1A, h1S, hAS, hA1, hS1m, hSA2, smul_zero, add_zero, zero_add,
    hμS, hμA, one_smul]
  simp only [a4ProjStress]
  abel

private theorem a4CayleyUnitary_cesaro_bound (v : Fin 12 → ℂ)
    (hZero : ∑ g : Fin 12, v g = 0) (T : ℕ) (hT : 0 < T) :
    normSqC (cesaroAvgC a4CayleyUnitary T v) ≤ 2 * normSqC v / (T : ℝ) ^ 2 := by
  obtain ⟨hS1, hSA, hSS, h11, hAA, hSS2, h1A, h1S, hAS, hA1, hS1m, hSA2⟩ := a4Proj_herm_and_orth
  have hP1v : a4ProjTriv *ᵥ v = 0 := by
    ext g
    simp only [Matrix.mulVec, dotProduct, a4ProjTriv, Matrix.of_apply, Pi.zero_apply]
    rw [← Finset.mul_sum, hZero, mul_zero]
  let cS : ℂ := (-1 + Complex.I) / 2
  let cA : ℂ := (-3 + 2 * Complex.I) / 6
  let vS : Fin 12 → ℂ := a4ProjStress *ᵥ v
  let vA : Fin 12 → ℂ := a4ProjAbelian *ᵥ v
  let w : Fin 12 → ℂ := fun i => cS * vS i + cA * vA i
  have hDecomp : v = fun i => vS i + vA i := by
    have hSum : a4ProjTriv + a4ProjStress + a4ProjAbelian = 1 := by
      simp only [a4ProjStress]; abel
    ext i
    have h1 := congrFun (congrArg (fun M => M *ᵥ v) hSum) i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, hP1v, zero_add] at h1
    exact h1.symm
  have hCob : (a4CayleyUnitary - 1) *ᵥ w = v := by
    have hDiff : a4CayleyUnitary - 1 =
        (-Complex.I - 1) • a4ProjStress + (((-18 : ℂ) - 12 * Complex.I) / 13) • a4ProjAbelian := by
      have h1 : (1 : Matrix (Fin 12) (Fin 12) ℂ) = a4ProjTriv + a4ProjStress + a4ProjAbelian := by
        simp only [a4ProjStress]; abel
      calc a4CayleyUnitary - 1
          = (a4ProjTriv + (-Complex.I) • a4ProjStress +
              (((-5 : ℂ) - 12 * Complex.I) / 13) • a4ProjAbelian) -
              (a4ProjTriv + a4ProjStress + a4ProjAbelian) := by rw [a4CayleyUnitary, ← h1]
        _ = (-Complex.I - 1) • a4ProjStress +
              (((-18 : ℂ) - 12 * Complex.I) / 13) • a4ProjAbelian := by
            ext g h
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
    have hWMat : w = (cS • a4ProjStress + cA • a4ProjAbelian) *ᵥ v := by
      ext i
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      rfl
    rw [hDiff, hWMat, Matrix.mulVec_mulVec]
    have hProd :
        ((-Complex.I - 1) • a4ProjStress +
          (((-18 : ℂ) - 12 * Complex.I) / 13) • a4ProjAbelian) *
        (cS • a4ProjStress + cA • a4ProjAbelian) = a4ProjStress + a4ProjAbelian := by
      have hC1 : cS * (-Complex.I - 1) = 1 := by
        simp only [cS]; ring_nf; rw [Complex.I_sq]; norm_num
      have hC2 : cA * (((-18 : ℂ) - 12 * Complex.I) / 13) = 1 := by
        simp only [cA]; ring_nf; rw [Complex.I_sq]; norm_num
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hSS2, hAA, hSA2, hAS, smul_zero, add_zero, zero_add, hC1, hC2, one_smul]
    rw [hProd, Matrix.add_mulVec]
    exact hDecomp.symm
  have hOrthSA : innerC vS vA = 0 := by
    have hZeroMat : a4ProjStressᴴ * a4ProjAbelian = 0 := by rw [hSS]; exact hSA2
    unfold innerC vS vA
    calc ∑ i : Fin 12, star ((a4ProjStress *ᵥ v) i) * (a4ProjAbelian *ᵥ v) i
        = ∑ j : Fin 12, ∑ k : Fin 12,
            star (v j) * ((a4ProjStressᴴ * a4ProjAbelian) j k) * v k := by
            calc ∑ i : Fin 12, star ((a4ProjStress *ᵥ v) i) * (a4ProjAbelian *ᵥ v) i
                = ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
                    star (v j) * (a4ProjStressᴴ j i * a4ProjAbelian i k) * v k := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul,
                      Matrix.conjTranspose_apply]
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by ring
              _ = ∑ j : Fin 12, ∑ k : Fin 12,
                    star (v j) * ((a4ProjStressᴴ * a4ProjAbelian) j k) * v k := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      _ = 0 := by simp [hZeroMat]
  have hOrthW : innerC (fun i => cS * vS i) (fun i => cA * vA i) = 0 := by
    unfold innerC
    calc ∑ i : Fin 12, star (cS * vS i) * (cA * vA i)
        = star cS * cA * innerC vS vA := by
            unfold innerC
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [star_mul]; ring
      _ = 0 := by rw [hOrthSA, mul_zero]
  have hVNorm : normSqC v = normSqC vS + normSqC vA := by
    rw [hDecomp]
    exact normSqC_add_orth vS vA hOrthSA
  have hWNorm : normSqC w = (1 / 2 : ℝ) * normSqC vS + (13 / 36 : ℝ) * normSqC vA := by
    rw [show w = fun i => cS * vS i + cA * vA i from rfl, normSqC_add_orth _ _ hOrthW,
      normSqC_smul, normSqC_smul]
    have hCS : Complex.normSq cS = 1 / 2 := by
      simp only [cS, map_div₀, Complex.normSq_apply]
      norm_num
    have hCA : Complex.normSq cA = 13 / 36 := by
      simp only [cA, map_div₀, Complex.normSq_apply]
      norm_num
    rw [hCS, hCA]
  have hWLe : normSqC w ≤ (1 / 2 : ℝ) * normSqC v := by
    have hNN := normSqC_nonneg vA
    linarith
  have hBound := cesaroAvgC_coboundary_bound a4CayleyUnitary a4CayleyUnitary_unitary w T hT
  rw [hCob] at hBound
  have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  calc normSqC (cesaroAvgC a4CayleyUnitary T v)
      ≤ 4 * normSqC w / (T : ℝ) ^ 2 := hBound
    _ ≤ 4 * ((1 / 2 : ℝ) * normSqC v) / (T : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWLe (by norm_num)) (le_of_lt hT2)
    _ = 2 * normSqC v / (T : ℝ) ^ 2 := by ring

/-- Exact `2T` Hurwitz-unit Cayley adjacency predicate for the 8 order-6 generators
    `S = {q ∈ 2T : Re(q) = +1/2}` directly in the `hurwitz2T` indexing: `Re(g⁻¹ h) = +1/2`
    iff `quat2Dot (hurwitz2T g) (hurwitz2T h) = 2`. -/
def is2TGenStep (g h : Fin 24) : Bool :=
  decide (quat2Dot (hurwitz2T g) (hurwitz2T h) = 2)

/-- Exact central involution `q ↦ -q` directly on the `hurwitz2T` indexing (`Fin 24`). -/
def t2NegIdx (g : Fin 24) : Fin 24 :=
  if h : g.val < 8 then
    if hEven : g.val % 2 = 0 then ⟨g.val + 1, by omega⟩ else ⟨g.val - 1, by omega⟩
  else
    ⟨31 - g.val, by omega⟩

/-- Integer-scaled `2T` Cayley adjacency and exact spectral projector tables (`24 P_m`). -/
def t2AInt (g h : Fin 24) : ℤ := if is2TGenStep g h then 1 else 0

/-- Normalized `2T` Cayley-graph Laplacian `H_{2T} = I - (1/8) A_{2T}` directly on `hurwitz2T`. -/
noncomputable def t2Laplacian : Matrix (Fin 24) (Fin 24) ℂ :=
  (1 : Matrix (Fin 24) (Fin 24) ℂ) - (1 / 8 : ℂ) • Matrix.of fun g h => (t2AInt g h : ℂ)
def t2JInt (g h : Fin 24) : ℤ := if h = t2NegIdx g then 1 else 0
def t2P1Int (_ _ : Fin 24) : ℤ := 1
def t2PPlusInt (g h : Fin 24) : ℤ := (if g = h then 12 else 0) + 12 * t2JInt g h
def t2PMinusInt (g h : Fin 24) : ℤ := (if g = h then 12 else 0) - 12 * t2JInt g h
def t2APPlusInt (g h : Fin 24) : ℤ := t2AInt g h + t2AInt g (t2NegIdx h)
def t2APMinusInt (g h : Fin 24) : ℤ := t2AInt g h - t2AInt g (t2NegIdx h)
def t2PAbInt (g h : Fin 24) : ℤ := 2 - 3 * t2APPlusInt g h
def t2P3Int (g h : Fin 24) : ℤ := t2PPlusInt g h - t2P1Int g h - t2PAbInt g h
def t2PSpin2Int (g h : Fin 24) : ℤ :=
  2 * t2APMinusInt g h + 4 * ((if g = h then 1 else 0) - t2JInt g h)
def t2PSpin2pInt (g h : Fin 24) : ℤ := t2PMinusInt g h - t2PSpin2Int g h

private theorem t2ProjInt_sym :
    (∀ g h : Fin 24, t2P1Int g h = t2P1Int h g) ∧
    (∀ g h : Fin 24, t2PAbInt g h = t2PAbInt h g) ∧
    (∀ g h : Fin 24, t2P3Int g h = t2P3Int h g) ∧
    (∀ g h : Fin 24, t2PSpin2Int g h = t2PSpin2Int h g) ∧
    (∀ g h : Fin 24, t2PSpin2pInt g h = t2PSpin2pInt h g) := by
  decide

private theorem t2ProjInt_idemp :
    (∀ g h : Fin 24, (∑ k : Fin 24, t2P1Int g k * t2P1Int k h) = 24 * t2P1Int g h) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2PAbInt g k * t2PAbInt k h) = 24 * t2PAbInt g h) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2P3Int g k * t2P3Int k h) = 24 * t2P3Int g h) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2PSpin2Int g k * t2PSpin2Int k h) = 24 * t2PSpin2Int g h) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2PSpin2pInt g k * t2PSpin2pInt k h) = 24 * t2PSpin2pInt g h) := by
  refine ⟨by decide, by intro g; fin_cases g <;> decide,
    by intro g; fin_cases g <;> decide, by intro g; fin_cases g <;> decide,
    by intro g; fin_cases g <;> decide⟩

private theorem t2ProjInt_orth_1A : ∀ g h : Fin 24, (∑ k : Fin 24, t2P1Int g k * t2PAbInt k h) = 0 := by intro g; fin_cases g <;> decide
private theorem t2ProjInt_orth_13 : ∀ g h : Fin 24, (∑ k : Fin 24, t2P1Int g k * t2P3Int k h) = 0 := by intro g; fin_cases g <;> decide
private theorem t2ProjInt_orth_12 : ∀ g h : Fin 24, (∑ k : Fin 24, t2P1Int g k * t2PSpin2Int k h) = 0 := by intro g; fin_cases g <;> decide
private theorem t2ProjInt_orth_12p : ∀ g h : Fin 24, (∑ k : Fin 24, t2P1Int g k * t2PSpin2pInt k h) = 0 := by intro g; fin_cases g <;> decide
private theorem t2ProjInt_orth_A3 : ∀ g h : Fin 24, (∑ k : Fin 24, t2PAbInt g k * t2P3Int k h) = 0 := by intro g; fin_cases g <;> decide
private theorem t2ProjInt_orth_A2 : ∀ g h : Fin 24, (∑ k : Fin 24, t2PAbInt g k * t2PSpin2Int k h) = 0 := by intro g; fin_cases g <;> decide
private theorem t2ProjInt_orth_A2p : ∀ g h : Fin 24, (∑ k : Fin 24, t2PAbInt g k * t2PSpin2pInt k h) = 0 := by intro g; fin_cases g <;> decide
private theorem t2ProjInt_orth_32 : ∀ g h : Fin 24, (∑ k : Fin 24, t2P3Int g k * t2PSpin2Int k h) = 0 := by intro g; fin_cases g <;> decide
private theorem t2ProjInt_orth_32p : ∀ g h : Fin 24, (∑ k : Fin 24, t2P3Int g k * t2PSpin2pInt k h) = 0 := by intro g; fin_cases g <;> decide
private theorem t2ProjInt_orth_22p : ∀ g h : Fin 24, (∑ k : Fin 24, t2PSpin2Int g k * t2PSpin2pInt k h) = 0 := by intro g; fin_cases g <;> decide

private theorem t2ProjInt_orth :
    (∀ g h : Fin 24, (∑ k : Fin 24, t2P1Int g k * t2PAbInt k h) = 0) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2P1Int g k * t2P3Int k h) = 0) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2P1Int g k * t2PSpin2Int k h) = 0) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2P1Int g k * t2PSpin2pInt k h) = 0) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2PAbInt g k * t2P3Int k h) = 0) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2PAbInt g k * t2PSpin2Int k h) = 0) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2PAbInt g k * t2PSpin2pInt k h) = 0) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2P3Int g k * t2PSpin2Int k h) = 0) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2P3Int g k * t2PSpin2pInt k h) = 0) ∧
    (∀ g h : Fin 24, (∑ k : Fin 24, t2PSpin2Int g k * t2PSpin2pInt k h) = 0) :=
  ⟨t2ProjInt_orth_1A, t2ProjInt_orth_13, t2ProjInt_orth_12, t2ProjInt_orth_12p,
   t2ProjInt_orth_A3, t2ProjInt_orth_A2, t2ProjInt_orth_A2p, t2ProjInt_orth_32,
   t2ProjInt_orth_32p, t2ProjInt_orth_22p⟩

private theorem t2ProjInt_complete :
    ∀ g h : Fin 24,
      t2P1Int g h + t2PAbInt g h + t2P3Int g h + t2PSpin2Int g h + t2PSpin2pInt g h =
      if g = h then 24 else 0 := by
  decide

private theorem t2ProjInt_bosonic_kill_spin :
    (∀ g h : Fin 24, t2PSpin2Int g (t2NegIdx h) = -t2PSpin2Int g h) ∧
    (∀ g h : Fin 24, t2PSpin2pInt g (t2NegIdx h) = -t2PSpin2pInt g h) := by
  decide

/-- Complex spectral projectors of the `2T` Cayley-Laplacian unitary on `ℂ^{24}`. -/
noncomputable def t2ProjOf (p : Fin 24 → Fin 24 → ℤ) : Matrix (Fin 24) (Fin 24) ℂ :=
  Matrix.of fun g h => (1 / 24 : ℂ) * (p g h : ℂ)

/-- Group-equivariant Cayley-Laplacian unitary clock `U_Cay(2T) = (I - i H_{2T})(I + i H_{2T})^{-1}`
    on `ℂ^{24}`, with exact eigenvalues `1` (on `1`), `-i` (on `3`), `(-5 - 12i)/13` (on `1'⊕1''`),
    `(3 - 4i)/5` (on `2`), and `(-9 - 40i)/41` (on `2'⊕2''`). -/
noncomputable def t2CayleyUnitary : Matrix (Fin 24) (Fin 24) ℂ :=
  t2ProjOf t2P1Int +
  (-Complex.I) • t2ProjOf t2P3Int +
  (((-5 : ℂ) - 12 * Complex.I) / 13) • t2ProjOf t2PAbInt +
  (((3 : ℂ) - 4 * Complex.I) / 5) • t2ProjOf t2PSpin2Int +
  (((-9 : ℂ) - 40 * Complex.I) / 41) • t2ProjOf t2PSpin2pInt

private theorem t2ProjOf_herm (p : Fin 24 → Fin 24 → ℤ)
    (hSym : ∀ g h, p g h = p h g) : (t2ProjOf p)ᴴ = t2ProjOf p := by
  ext g h
  simp only [Matrix.conjTranspose_apply, t2ProjOf, Matrix.of_apply, star_mul, star_div₀,
    star_one, star_ofNat, Complex.star_def, map_intCast, hSym h g]
  ring

private theorem t2ProjOf_mul_idemp (p : Fin 24 → Fin 24 → ℤ)
    (hId : ∀ g h, (∑ k : Fin 24, p g k * p k h) = 24 * p g h) :
    t2ProjOf p * t2ProjOf p = t2ProjOf p := by
  ext g h
  simp only [Matrix.mul_apply, t2ProjOf, Matrix.of_apply]
  have h1 : (∑ k : Fin 24, (1 / 24 : ℂ) * (p g k : ℂ) * ((1 / 24 : ℂ) * (p k h : ℂ))) =
      (1 / 576 : ℂ) * ((∑ k : Fin 24, p g k * p k h : ℤ) : ℂ) := by
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, hId g h]
  push_cast
  ring

private theorem t2ProjOf_mul_zero (p q : Fin 24 → Fin 24 → ℤ)
    (hZ : ∀ g h, (∑ k : Fin 24, p g k * q k h) = 0) :
    t2ProjOf p * t2ProjOf q = 0 := by
  ext g h
  simp only [Matrix.mul_apply, t2ProjOf, Matrix.of_apply, Matrix.zero_apply]
  have h1 : (∑ k : Fin 24, (1 / 24 : ℂ) * (p g k : ℂ) * ((1 / 24 : ℂ) * (q k h : ℂ))) =
      (1 / 576 : ℂ) * ((∑ k : Fin 24, p g k * q k h : ℤ) : ℂ) := by
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, hZ g h]
  simp

private theorem t2ProjOf_complete :
    t2ProjOf t2P1Int + t2ProjOf t2PAbInt + t2ProjOf t2P3Int +
      t2ProjOf t2PSpin2Int + t2ProjOf t2PSpin2pInt = 1 := by
  ext g h
  simp only [Matrix.add_apply, t2ProjOf, Matrix.of_apply, Matrix.one_apply]
  have hS := t2ProjInt_complete g h
  have hC : ((t2P1Int g h + t2PAbInt g h + t2P3Int g h + t2PSpin2Int g h +
      t2PSpin2pInt g h : ℤ) : ℂ) = if g = h then 24 else 0 := by
    rw [hS]; split_ifs <;> norm_num
  have hFactor :
      (1 / 24 : ℂ) * (t2P1Int g h : ℂ) + (1 / 24 : ℂ) * (t2PAbInt g h : ℂ) +
      (1 / 24 : ℂ) * (t2P3Int g h : ℂ) + (1 / 24 : ℂ) * (t2PSpin2Int g h : ℂ) +
      (1 / 24 : ℂ) * (t2PSpin2pInt g h : ℂ) =
      (1 / 24 : ℂ) * ((t2P1Int g h + t2PAbInt g h + t2P3Int g h + t2PSpin2Int g h +
        t2PSpin2pInt g h : ℤ) : ℂ) := by
    push_cast; ring
  rw [hFactor, hC]
  split_ifs <;> norm_num

private theorem t2ProjInt_laplacian_exact :
    ∀ g h : Fin 24,
      2 * t2PSpin2Int g h + 4 * t2P3Int g h + 5 * t2PSpin2pInt g h + 6 * t2PAbInt g h =
      (if g = h then 96 else 0) - 12 * t2AInt g h := by
  decide

private theorem t2ProjInt_traces :
    (∑ g : Fin 24, t2P1Int g g) = 24 ∧
    (∑ g : Fin 24, t2PSpin2Int g g) = 96 ∧
    (∑ g : Fin 24, t2P3Int g g) = 216 ∧
    (∑ g : Fin 24, t2PSpin2pInt g g) = 192 ∧
    (∑ g : Fin 24, t2PAbInt g g) = 48 := by
  decide

private theorem t2Laplacian_spectral :
    t2Laplacian =
      (1 / 2 : ℂ) • t2ProjOf t2PSpin2Int +
      t2ProjOf t2P3Int +
      (5 / 4 : ℂ) • t2ProjOf t2PSpin2pInt +
      (3 / 2 : ℂ) • t2ProjOf t2PAbInt := by
  ext g h
  simp only [t2Laplacian, t2ProjOf, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  have hInt := congrArg (Int.cast : ℤ → ℂ) (t2ProjInt_laplacian_exact g h)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hInt
  by_cases hEq : g = h
  · simp only [hEq, ↓reduceIte] at hInt ⊢
    linear_combination -(1 / 96 : ℂ) * hInt
  · simp only [hEq, ↓reduceIte, Int.cast_zero] at hInt ⊢
    linear_combination -(1 / 96 : ℂ) * hInt

private theorem t2Proj_traces :
    Matrix.trace (t2ProjOf t2P1Int) = 1 ∧
    Matrix.trace (t2ProjOf t2PSpin2Int) = 4 ∧
    Matrix.trace (t2ProjOf t2P3Int) = 9 ∧
    Matrix.trace (t2ProjOf t2PSpin2pInt) = 8 ∧
    Matrix.trace (t2ProjOf t2PAbInt) = 2 := by
  obtain ⟨h1, h2, h3, h2p, hA⟩ := t2ProjInt_traces
  have trOf : ∀ (p : Fin 24 → Fin 24 → ℤ) (m : ℤ),
      (∑ g : Fin 24, p g g) = 24 * m → Matrix.trace (t2ProjOf p) = (m : ℂ) := by
    intro p m hSum
    simp only [Matrix.trace, Matrix.diag, t2ProjOf, Matrix.of_apply, ← Finset.mul_sum]
    have hC := congrArg (Int.cast : ℤ → ℂ) hSum
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hC
    rw [hC]
    ring
  refine ⟨by simpa using trOf _ 1 (by simpa using h1),
    by simpa using trOf _ 4 (by simpa using h2),
    by simpa using trOf _ 9 (by simpa using h3),
    by simpa using trOf _ 8 (by simpa using h2p),
    by simpa using trOf _ 2 (by simpa using hA)⟩

private theorem t2CayleyUnitary_eq_cayley :
    ((1 : Matrix (Fin 24) (Fin 24) ℂ) + Complex.I • t2Laplacian) * t2CayleyUnitary =
    (1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • t2Laplacian := by
  obtain ⟨hS1, hSA, hS3, hS2, hS2p⟩ := t2ProjInt_sym
  obtain ⟨hI1, hIA, hI3, hI2, hI2p⟩ := t2ProjInt_idemp
  obtain ⟨h1A, h13, h12, h12p, hA3, hA2, hA2p, h32, h32p, h22p⟩ := t2ProjInt_orth
  let P1 := t2ProjOf t2P1Int
  let PA := t2ProjOf t2PAbInt
  let P3 := t2ProjOf t2P3Int
  let P2 := t2ProjOf t2PSpin2Int
  let P2p := t2ProjOf t2PSpin2pInt
  have hH1 : P1ᴴ = P1 := t2ProjOf_herm _ hS1
  have hHA : PAᴴ = PA := t2ProjOf_herm _ hSA
  have hH3 : P3ᴴ = P3 := t2ProjOf_herm _ hS3
  have hH2 : P2ᴴ = P2 := t2ProjOf_herm _ hS2
  have hH2p : P2pᴴ = P2p := t2ProjOf_herm _ hS2p
  have hM11 : P1 * P1 = P1 := t2ProjOf_mul_idemp _ hI1
  have hMAA : PA * PA = PA := t2ProjOf_mul_idemp _ hIA
  have hM33 : P3 * P3 = P3 := t2ProjOf_mul_idemp _ hI3
  have hM22 : P2 * P2 = P2 := t2ProjOf_mul_idemp _ hI2
  have hM2p2p : P2p * P2p = P2p := t2ProjOf_mul_idemp _ hI2p
  have hZ1A : P1 * PA = 0 := t2ProjOf_mul_zero _ _ h1A
  have hZ13 : P1 * P3 = 0 := t2ProjOf_mul_zero _ _ h13
  have hZ12 : P1 * P2 = 0 := t2ProjOf_mul_zero _ _ h12
  have hZ12p : P1 * P2p = 0 := t2ProjOf_mul_zero _ _ h12p
  have hZA3 : PA * P3 = 0 := t2ProjOf_mul_zero _ _ hA3
  have hZA2 : PA * P2 = 0 := t2ProjOf_mul_zero _ _ hA2
  have hZA2p : PA * P2p = 0 := t2ProjOf_mul_zero _ _ hA2p
  have hZ32 : P3 * P2 = 0 := t2ProjOf_mul_zero _ _ h32
  have hZ32p : P3 * P2p = 0 := t2ProjOf_mul_zero _ _ h32p
  have hZ22p : P2 * P2p = 0 := t2ProjOf_mul_zero _ _ h22p
  have rev : ∀ (A B : Matrix (Fin 24) (Fin 24) ℂ), Aᴴ = A → Bᴴ = B → A * B = 0 → B * A = 0 := by
    intro A B hA hB hAB
    have h := congrArg Matrix.conjTranspose hAB
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hA, hB] using h
  have hZA1 := rev _ _ hH1 hHA hZ1A
  have hZ31 := rev _ _ hH1 hH3 hZ13
  have hZ21 := rev _ _ hH1 hH2 hZ12
  have hZ2p1 := rev _ _ hH1 hH2p hZ12p
  have hZ3A := rev _ _ hHA hH3 hZA3
  have hZ2A := rev _ _ hHA hH2 hZA2
  have hZ2pA := rev _ _ hHA hH2p hZA2p
  have hZ23 := rev _ _ hH3 hH2 hZ32
  have hZ2p3 := rev _ _ hH3 hH2p hZ32p
  have hZ2p2 := rev _ _ hH2 hH2p hZ22p
  have h1Decomp : (1 : Matrix (Fin 24) (Fin 24) ℂ) = P1 + P3 + PA + P2 + P2p := by
    calc (1 : Matrix (Fin 24) (Fin 24) ℂ) = P1 + PA + P3 + P2 + P2p := t2ProjOf_complete.symm
      _ = P1 + P3 + PA + P2 + P2p := by abel
  have hL : (1 : Matrix (Fin 24) (Fin 24) ℂ) + Complex.I • t2Laplacian =
      P1 + (1 + Complex.I) • P3 + (1 + (3 / 2 : ℂ) * Complex.I) • PA +
      (1 + (1 / 2 : ℂ) * Complex.I) • P2 + (1 + (5 / 4 : ℂ) * Complex.I) • P2p := by
    rw [t2Laplacian_spectral, h1Decomp]
    ext g h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, P1, P3, PA, P2, P2p]
    ring
  have hR : (1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • t2Laplacian =
      P1 + (1 - Complex.I) • P3 + (1 - (3 / 2 : ℂ) * Complex.I) • PA +
      (1 - (1 / 2 : ℂ) * Complex.I) • P2 + (1 - (5 / 4 : ℂ) * Complex.I) • P2p := by
    rw [t2Laplacian_spectral, h1Decomp]
    ext g h
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, P1, P3, PA, P2, P2p]
    ring
  have hC3 : (-Complex.I) * (1 + Complex.I) = 1 - Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  have hCA : (((-5 : ℂ) - 12 * Complex.I) / 13) * (1 + (3 / 2 : ℂ) * Complex.I) =
      1 - (3 / 2 : ℂ) * Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  have hC2 : (((3 : ℂ) - 4 * Complex.I) / 5) * (1 + (1 / 2 : ℂ) * Complex.I) =
      1 - (1 / 2 : ℂ) * Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  have hC2p : (((-9 : ℂ) - 40 * Complex.I) / 41) * (1 + (5 / 4 : ℂ) * Complex.I) =
      1 - (5 / 4 : ℂ) * Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  have hU : t2CayleyUnitary =
      P1 + (-Complex.I) • P3 + (((-5 : ℂ) - 12 * Complex.I) / 13) • PA +
      (((3 : ℂ) - 4 * Complex.I) / 5) • P2 + (((-9 : ℂ) - 40 * Complex.I) / 41) • P2p := rfl
  rw [hL, hR, hU]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hM11, hMAA, hM33, hM22, hM2p2p,
    hZ1A, hZ13, hZ12, hZ12p, hZA3, hZA2, hZA2p, hZ32, hZ32p, hZ22p,
    hZA1, hZ31, hZ21, hZ2p1, hZ3A, hZ2A, hZ2pA, hZ23, hZ2p3, hZ2p2,
    smul_zero, add_zero, zero_add, hC3, hCA, hC2, hC2p]

private theorem t2CayleyUnitary_unitary :
    t2CayleyUnitaryᴴ * t2CayleyUnitary = 1 := by
  obtain ⟨hS1, hSA, hS3, hS2, hS2p⟩ := t2ProjInt_sym
  obtain ⟨hI1, hIA, hI3, hI2, hI2p⟩ := t2ProjInt_idemp
  obtain ⟨h1A, h13, h12, h12p, hA3, hA2, hA2p, h32, h32p, h22p⟩ := t2ProjInt_orth
  let P1 := t2ProjOf t2P1Int
  let PA := t2ProjOf t2PAbInt
  let P3 := t2ProjOf t2P3Int
  let P2 := t2ProjOf t2PSpin2Int
  let P2p := t2ProjOf t2PSpin2pInt
  have hH1 : P1ᴴ = P1 := t2ProjOf_herm _ hS1
  have hHA : PAᴴ = PA := t2ProjOf_herm _ hSA
  have hH3 : P3ᴴ = P3 := t2ProjOf_herm _ hS3
  have hH2 : P2ᴴ = P2 := t2ProjOf_herm _ hS2
  have hH2p : P2pᴴ = P2p := t2ProjOf_herm _ hS2p
  have hM11 : P1 * P1 = P1 := t2ProjOf_mul_idemp _ hI1
  have hMAA : PA * PA = PA := t2ProjOf_mul_idemp _ hIA
  have hM33 : P3 * P3 = P3 := t2ProjOf_mul_idemp _ hI3
  have hM22 : P2 * P2 = P2 := t2ProjOf_mul_idemp _ hI2
  have hM2p2p : P2p * P2p = P2p := t2ProjOf_mul_idemp _ hI2p
  have hZ1A : P1 * PA = 0 := t2ProjOf_mul_zero _ _ h1A
  have hZ13 : P1 * P3 = 0 := t2ProjOf_mul_zero _ _ h13
  have hZ12 : P1 * P2 = 0 := t2ProjOf_mul_zero _ _ h12
  have hZ12p : P1 * P2p = 0 := t2ProjOf_mul_zero _ _ h12p
  have hZA3 : PA * P3 = 0 := t2ProjOf_mul_zero _ _ hA3
  have hZA2 : PA * P2 = 0 := t2ProjOf_mul_zero _ _ hA2
  have hZA2p : PA * P2p = 0 := t2ProjOf_mul_zero _ _ hA2p
  have hZ32 : P3 * P2 = 0 := t2ProjOf_mul_zero _ _ h32
  have hZ32p : P3 * P2p = 0 := t2ProjOf_mul_zero _ _ h32p
  have hZ22p : P2 * P2p = 0 := t2ProjOf_mul_zero _ _ h22p
  have rev : ∀ (A B : Matrix (Fin 24) (Fin 24) ℂ), Aᴴ = A → Bᴴ = B → A * B = 0 → B * A = 0 := by
    intro A B hA hB hAB
    have h := congrArg Matrix.conjTranspose hAB
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hA, hB] using h
  have hZA1 := rev _ _ hH1 hHA hZ1A
  have hZ31 := rev _ _ hH1 hH3 hZ13
  have hZ21 := rev _ _ hH1 hH2 hZ12
  have hZ2p1 := rev _ _ hH1 hH2p hZ12p
  have hZ3A := rev _ _ hHA hH3 hZA3
  have hZ2A := rev _ _ hHA hH2 hZA2
  have hZ2pA := rev _ _ hHA hH2p hZA2p
  have hZ23 := rev _ _ hH3 hH2 hZ32
  have hZ2p3 := rev _ _ hH3 hH2p hZ32p
  have hZ2p2 := rev _ _ hH2 hH2p hZ22p
  let μ3 : ℂ := -Complex.I
  let μA : ℂ := ((-5 : ℂ) - 12 * Complex.I) / 13
  let μ2 : ℂ := ((3 : ℂ) - 4 * Complex.I) / 5
  let μ2p : ℂ := ((-9 : ℂ) - 40 * Complex.I) / 41
  have hU : t2CayleyUnitary = P1 + μ3 • P3 + μA • PA + μ2 • P2 + μ2p • P2p := rfl
  have hUH : t2CayleyUnitaryᴴ =
      P1 + star μ3 • P3 + star μA • PA + star μ2 • P2 + star μ2p • P2p := by
    rw [hU]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH1, hH3, hHA, hH2, hH2p]
  have hN3 : μ3 * star μ3 = 1 := by simp [μ3, Complex.I_mul_I]
  have hNA : μA * star μA = 1 := by
    simp only [μA, star_div₀, star_sub, star_neg, star_mul, star_ofNat, Complex.star_def,
      Complex.conj_I]; ring_nf; rw [Complex.I_sq]; norm_num
  have hN2 : μ2 * star μ2 = 1 := by
    simp only [μ2, star_div₀, star_sub, star_mul, star_ofNat, Complex.star_def,
      Complex.conj_I]; ring_nf; rw [Complex.I_sq]; norm_num
  have hN2p : μ2p * star μ2p = 1 := by
    simp only [μ2p, star_div₀, star_sub, star_neg, star_mul, star_ofNat, Complex.star_def,
      Complex.conj_I]; ring_nf; rw [Complex.I_sq]; norm_num
  rw [hUH, hU]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hM11, hMAA, hM33, hM22, hM2p2p,
    hZ1A, hZ13, hZ12, hZ12p, hZA3, hZA2, hZA2p, hZ32, hZ32p, hZ22p,
    hZA1, hZ31, hZ21, hZ2p1, hZ3A, hZ2A, hZ2pA, hZ23, hZ2p3, hZ2p2,
    smul_zero, add_zero, zero_add, hN3, hNA, hN2, hN2p, one_smul]
  have hC := t2ProjOf_complete
  calc P1 + P3 + PA + P2 + P2p = P1 + PA + P3 + P2 + P2p := by abel
    _ = 1 := hC

private theorem t2CayleyUnitary_cesaro_bound (v : Fin 24 → ℂ)
    (hZero : ∑ g : Fin 24, v g = 0) (T : ℕ) (hT : 0 < T) :
    normSqC (cesaroAvgC t2CayleyUnitary T v) ≤ 5 * normSqC v / (T : ℝ) ^ 2 ∧
    ((∀ g : Fin 24, v (t2NegIdx g) = v g) →
      normSqC (cesaroAvgC t2CayleyUnitary T v) ≤ 2 * normSqC v / (T : ℝ) ^ 2) := by
  obtain ⟨hS1, hSA, hS3, hS2, hS2p⟩ := t2ProjInt_sym
  obtain ⟨hI1, hIA, hI3, hI2, hI2p⟩ := t2ProjInt_idemp
  obtain ⟨h1A, h13, h12, h12p, hA3, hA2, hA2p, h32, h32p, h22p⟩ := t2ProjInt_orth
  let P1 := t2ProjOf t2P1Int
  let PA := t2ProjOf t2PAbInt
  let P3 := t2ProjOf t2P3Int
  let P2 := t2ProjOf t2PSpin2Int
  let P2p := t2ProjOf t2PSpin2pInt
  have hH1 : P1ᴴ = P1 := t2ProjOf_herm _ hS1
  have hHA : PAᴴ = PA := t2ProjOf_herm _ hSA
  have hH3 : P3ᴴ = P3 := t2ProjOf_herm _ hS3
  have hH2 : P2ᴴ = P2 := t2ProjOf_herm _ hS2
  have hH2p : P2pᴴ = P2p := t2ProjOf_herm _ hS2p
  have hM33 : P3 * P3 = P3 := t2ProjOf_mul_idemp _ hI3
  have hMAA : PA * PA = PA := t2ProjOf_mul_idemp _ hIA
  have hM22 : P2 * P2 = P2 := t2ProjOf_mul_idemp _ hI2
  have hM2p2p : P2p * P2p = P2p := t2ProjOf_mul_idemp _ hI2p
  have hZA3 : PA * P3 = 0 := t2ProjOf_mul_zero _ _ hA3
  have hZA2 : PA * P2 = 0 := t2ProjOf_mul_zero _ _ hA2
  have hZA2p : PA * P2p = 0 := t2ProjOf_mul_zero _ _ hA2p
  have hZ32 : P3 * P2 = 0 := t2ProjOf_mul_zero _ _ h32
  have hZ32p : P3 * P2p = 0 := t2ProjOf_mul_zero _ _ h32p
  have hZ22p : P2 * P2p = 0 := t2ProjOf_mul_zero _ _ h22p
  have rev : ∀ (A B : Matrix (Fin 24) (Fin 24) ℂ), Aᴴ = A → Bᴴ = B → A * B = 0 → B * A = 0 := by
    intro A B hA hB hAB
    have h := congrArg Matrix.conjTranspose hAB
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hA, hB] using h
  have hZ3A := rev _ _ hHA hH3 hZA3
  have hZ2A := rev _ _ hHA hH2 hZA2
  have hZ2pA := rev _ _ hHA hH2p hZA2p
  have hZ23 := rev _ _ hH3 hH2 hZ32
  have hZ2p3 := rev _ _ hH3 hH2p hZ32p
  have hZ2p2 := rev _ _ hH2 hH2p hZ22p
  have hP1v : P1 *ᵥ v = 0 := by
    ext g
    simp only [P1, Matrix.mulVec, dotProduct, t2ProjOf, t2P1Int, Matrix.of_apply, Int.cast_one,
      mul_one, Pi.zero_apply]
    rw [← Finset.mul_sum, hZero, mul_zero]
  let c3 : ℂ := (-1 + Complex.I) / 2
  let cA : ℂ := (-3 + 2 * Complex.I) / 6
  let c2 : ℂ := (-1 + 2 * Complex.I) / 2
  let c2p : ℂ := (-5 + 4 * Complex.I) / 10
  let v3 : Fin 24 → ℂ := P3 *ᵥ v
  let vA : Fin 24 → ℂ := PA *ᵥ v
  let v2 : Fin 24 → ℂ := P2 *ᵥ v
  let v2p : Fin 24 → ℂ := P2p *ᵥ v
  let w : Fin 24 → ℂ := fun i => c3 * v3 i + cA * vA i + c2 * v2 i + c2p * v2p i
  have hDecomp : v = fun i => v3 i + vA i + v2 i + v2p i := by
    have hSum : P1 + P3 + PA + P2 + P2p = 1 := by
      calc P1 + P3 + PA + P2 + P2p = P1 + PA + P3 + P2 + P2p := by abel
        _ = 1 := t2ProjOf_complete
    ext i
    have h1 := congrFun (congrArg (fun M => M *ᵥ v) hSum) i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, hP1v, zero_add] at h1
    exact h1.symm
  have hCob : (t2CayleyUnitary - 1) *ᵥ w = v := by
    have hDiff : t2CayleyUnitary - 1 =
        (-Complex.I - 1) • P3 + (((-18 : ℂ) - 12 * Complex.I) / 13) • PA +
        (((-2 : ℂ) - 4 * Complex.I) / 5) • P2 + (((-50 : ℂ) - 40 * Complex.I) / 41) • P2p := by
      have h1 : (1 : Matrix (Fin 24) (Fin 24) ℂ) = P1 + P3 + PA + P2 + P2p := by
        calc (1 : Matrix (Fin 24) (Fin 24) ℂ) = P1 + PA + P3 + P2 + P2p := t2ProjOf_complete.symm
          _ = P1 + P3 + PA + P2 + P2p := by abel
      rw [t2CayleyUnitary, h1]
      ext g h
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        P1, PA, P3, P2, P2p]
      ring
    have hWMat : w = (c3 • P3 + cA • PA + c2 • P2 + c2p • P2p) *ᵥ v := by
      ext i
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      rfl
    rw [hDiff, hWMat, Matrix.mulVec_mulVec]
    have hC3 : c3 * (-Complex.I - 1) = 1 := by simp only [c3]; ring_nf; rw [Complex.I_sq]; norm_num
    have hCA : cA * (((-18 : ℂ) - 12 * Complex.I) / 13) = 1 := by
      simp only [cA]; ring_nf; rw [Complex.I_sq]; norm_num
    have hC2 : c2 * (((-2 : ℂ) - 4 * Complex.I) / 5) = 1 := by
      simp only [c2]; ring_nf; rw [Complex.I_sq]; norm_num
    have hC2p : c2p * (((-50 : ℂ) - 40 * Complex.I) / 41) = 1 := by
      simp only [c2p]; ring_nf; rw [Complex.I_sq]; norm_num
    have hProd :
        ((-Complex.I - 1) • P3 + (((-18 : ℂ) - 12 * Complex.I) / 13) • PA +
          (((-2 : ℂ) - 4 * Complex.I) / 5) • P2 + (((-50 : ℂ) - 40 * Complex.I) / 41) • P2p) *
        (c3 • P3 + cA • PA + c2 • P2 + c2p • P2p) = P3 + PA + P2 + P2p := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hM33, hMAA, hM22, hM2p2p,
        hZA3, hZA2, hZA2p, hZ32, hZ32p, hZ22p,
        hZ3A, hZ2A, hZ2pA, hZ23, hZ2p3, hZ2p2,
        smul_zero, add_zero, zero_add, hC3, hCA, hC2, hC2p, one_smul]
    rw [hProd, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec]
    exact hDecomp.symm
  have hOrthMul : ∀ (A B : Matrix (Fin 24) (Fin 24) ℂ), Aᴴ * B = 0 → innerC (A *ᵥ v) (B *ᵥ v) = 0 := by
    intro A B hAB
    unfold innerC
    calc ∑ i : Fin 24, star ((A *ᵥ v) i) * (B *ᵥ v) i
        = ∑ j : Fin 24, ∑ k : Fin 24, star (v j) * ((Aᴴ * B) j k) * v k := by
            calc ∑ i : Fin 24, star ((A *ᵥ v) i) * (B *ᵥ v) i
                = ∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24,
                    star (v j) * (Aᴴ j i * B i k) * v k := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul,
                      Matrix.conjTranspose_apply]
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by ring
              _ = ∑ j : Fin 24, ∑ k : Fin 24, star (v j) * ((Aᴴ * B) j k) * v k := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      _ = 0 := by simp [hAB]
  have hO3A : innerC v3 vA = 0 := hOrthMul P3 PA (by rw [hH3]; exact hZ3A)
  have hO32 : innerC v3 v2 = 0 := hOrthMul P3 P2 (by rw [hH3]; exact hZ32)
  have hO32p : innerC v3 v2p = 0 := hOrthMul P3 P2p (by rw [hH3]; exact hZ32p)
  have hOA2 : innerC vA v2 = 0 := hOrthMul PA P2 (by rw [hHA]; exact hZA2)
  have hOA2p : innerC vA v2p = 0 := hOrthMul PA P2p (by rw [hHA]; exact hZA2p)
  have hO22p : innerC v2 v2p = 0 := hOrthMul P2 P2p (by rw [hH2]; exact hZ22p)
  have hSumOrth : ∀ (a b c d : ℂ),
      normSqC (fun i => a * v3 i + b * vA i + c * v2 i + d * v2p i) =
      Complex.normSq a * normSqC v3 + Complex.normSq b * normSqC vA +
      Complex.normSq c * normSqC v2 + Complex.normSq d * normSqC v2p := by
    intro a b c d
    have hL1 : innerC (fun i => a * v3 i) (fun i => b * vA i) = 0 := by
      unfold innerC
      calc ∑ i : Fin 24, star (a * v3 i) * (b * vA i) = star a * b * innerC v3 vA := by
            unfold innerC; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [star_mul]; ring
        _ = 0 := by rw [hO3A, mul_zero]
    have hL2 : innerC (fun i => a * v3 i + b * vA i) (fun i => c * v2 i) = 0 := by
      unfold innerC
      calc ∑ i : Fin 24, star (a * v3 i + b * vA i) * (c * v2 i)
          = star a * c * innerC v3 v2 + star b * c * innerC vA v2 := by
              unfold innerC; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by rw [star_add, star_mul, star_mul]; ring
        _ = 0 := by rw [hO32, hOA2, mul_zero, mul_zero, add_zero]
    have hL3 : innerC (fun i => a * v3 i + b * vA i + c * v2 i) (fun i => d * v2p i) = 0 := by
      unfold innerC
      calc ∑ i : Fin 24, star (a * v3 i + b * vA i + c * v2 i) * (d * v2p i)
          = star a * d * innerC v3 v2p + star b * d * innerC vA v2p + star c * d * innerC v2 v2p := by
              unfold innerC
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by
                rw [star_add, star_add, star_mul, star_mul, star_mul]; ring
        _ = 0 := by rw [hO32p, hOA2p, hO22p, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    rw [normSqC_add_orth _ _ hL3, normSqC_add_orth _ _ hL2, normSqC_add_orth _ _ hL1,
      normSqC_smul, normSqC_smul, normSqC_smul, normSqC_smul]
  have hVNorm : normSqC v = normSqC v3 + normSqC vA + normSqC v2 + normSqC v2p := by
    have h1 := hSumOrth 1 1 1 1
    simp only [one_mul, Complex.normSq_one] at h1
    rw [hDecomp, h1]
  have hWNorm : normSqC w =
      (1 / 2 : ℝ) * normSqC v3 + (13 / 36 : ℝ) * normSqC vA +
      (5 / 4 : ℝ) * normSqC v2 + (41 / 100 : ℝ) * normSqC v2p := by
    rw [show w = fun i => c3 * v3 i + cA * vA i + c2 * v2 i + c2p * v2p i from rfl, hSumOrth]
    have hN3 : Complex.normSq c3 = 1 / 2 := by simp only [c3, map_div₀, Complex.normSq_apply]; norm_num
    have hNA : Complex.normSq cA = 13 / 36 := by simp only [cA, map_div₀, Complex.normSq_apply]; norm_num
    have hN2 : Complex.normSq c2 = 5 / 4 := by simp only [c2, map_div₀, Complex.normSq_apply]; norm_num
    have hN2p : Complex.normSq c2p = 41 / 100 := by simp only [c2p, map_div₀, Complex.normSq_apply]; norm_num
    rw [hN3, hNA, hN2, hN2p]
  have hBound := cesaroAvgC_coboundary_bound t2CayleyUnitary t2CayleyUnitary_unitary w T hT
  rw [hCob] at hBound
  have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  constructor
  · have hWLe : normSqC w ≤ (5 / 4 : ℝ) * normSqC v := by
      have h1 := normSqC_nonneg v3; have h2 := normSqC_nonneg vA
      have h3 := normSqC_nonneg v2; have h4 := normSqC_nonneg v2p
      linarith
    calc normSqC (cesaroAvgC t2CayleyUnitary T v)
        ≤ 4 * normSqC w / (T : ℝ) ^ 2 := hBound
      _ ≤ 4 * ((5 / 4 : ℝ) * normSqC v) / (T : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWLe (by norm_num)) (le_of_lt hT2)
      _ = 5 * normSqC v / (T : ℝ) ^ 2 := by ring
  · intro hEven
    have hBij : Function.Bijective t2NegIdx := by
      have hInv : ∀ g : Fin 24, t2NegIdx (t2NegIdx g) = g := by decide
      exact ⟨fun a b h => by have := congrArg t2NegIdx h; rwa [hInv, hInv] at this,
        fun b => ⟨t2NegIdx b, hInv b⟩⟩
    have hKill : ∀ (p : Fin 24 → Fin 24 → ℤ),
        (∀ g h, p g (t2NegIdx h) = -p g h) → t2ProjOf p *ᵥ v = 0 := by
      intro p hAnti
      ext g
      have hSumEq : (t2ProjOf p *ᵥ v) g = -(t2ProjOf p *ᵥ v) g := by
        simp only [Matrix.mulVec, dotProduct, t2ProjOf, Matrix.of_apply]
        calc ∑ h : Fin 24, (1 / 24 : ℂ) * (p g h : ℂ) * v h
            = ∑ h : Fin 24, (1 / 24 : ℂ) * (p g (t2NegIdx h) : ℂ) * v (t2NegIdx h) :=
                (Fintype.sum_bijective t2NegIdx hBij _ _ fun _ => rfl).symm
          _ = -(∑ h : Fin 24, (1 / 24 : ℂ) * (p g h : ℂ) * v h) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun h _ => ?_
                rw [hAnti g h, hEven h, Int.cast_neg]
                ring
      have hTwo : (2 : ℂ) * (t2ProjOf p *ᵥ v) g = 0 := by linear_combination hSumEq
      exact (mul_eq_zero.mp hTwo).resolve_left (by norm_num)
    have hv2Zero : v2 = 0 := hKill t2PSpin2Int t2ProjInt_bosonic_kill_spin.1
    have hv2pZero : v2p = 0 := hKill t2PSpin2pInt t2ProjInt_bosonic_kill_spin.2
    have hN20 : normSqC v2 = 0 := by simp [hv2Zero, normSqC]
    have hN2p0 : normSqC v2p = 0 := by simp [hv2pZero, normSqC]
    have hWLe : normSqC w ≤ (1 / 2 : ℝ) * normSqC v := by
      have h1 := normSqC_nonneg v3; have h2 := normSqC_nonneg vA
      linarith
    calc normSqC (cesaroAvgC t2CayleyUnitary T v)
        ≤ 4 * normSqC w / (T : ℝ) ^ 2 := hBound
      _ ≤ 4 * ((1 / 2 : ℝ) * normSqC v) / (T : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWLe (by norm_num)) (le_of_lt hT2)
      _ = 2 * normSqC v / (T : ℝ) ^ 2 := by ring

/-- Exact 12-state `A_4 ⊂ SO(3, ℤ)` representative matrix obtained from the 12 even indices of
    `Work.Base.BinaryTetrahedral.rep3Int`. -/
def a4Rot3 (g : Fin 12) : Matrix (Fin 3) (Fin 3) ℤ :=
  rep3Int ⟨2 * g.val, by omega⟩

/-- Degree-2 anisotropic stress observable `O_M(g; k) = (R_g k)^T M (R_g k)` evaluated on `A_4`. -/
noncomputable def a4StressObs (M : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) (g : Fin 12) : ℂ :=
  let rk : Fin 3 → ℝ := fun a => ∑ b : Fin 3, (a4Rot3 g a b : ℝ) * k b
  ((∑ a : Fin 3, ∑ b : Fin 3, rk a * M a b * rk b : ℝ) : ℂ)

/-- Left quaternion multiplication matrix `2 L_q` on `ℤ^4` for a doubled Hurwitz unit `q = 2 u`. -/
def quat2LeftMat (q : Quat2) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![q.a, -q.b, -q.c, -q.d;
     q.b,  q.a, -q.d,  q.c;
     q.c,  q.d,  q.a, -q.b;
     q.d, -q.c,  q.b,  q.a]

/-- Degree-2 anisotropic stress observable `O_M(q; k) = (L_q k)^T M (L_q k)` on `2T`. -/
noncomputable def t2StressObs (M : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ) (i : Fin 24) : ℂ :=
  let lk : Fin 4 → ℝ := fun a => (1 / 2 : ℝ) * ∑ b : Fin 4, (quat2LeftMat (hurwitz2T i) a b : ℝ) * k b
  ((∑ a : Fin 4, ∑ b : Fin 4, lk a * M a b * lk b : ℝ) : ℂ)

/-- Degree-4 hypercubic anisotropy observable `O_4(q; k) = ∑_μ (L_q k)_μ^4 - (1/2) |k|^4` on `2T`. -/
noncomputable def t2QuarticAnisoObs (k : Fin 4 → ℝ) (i : Fin 24) : ℂ :=
  let lk : Fin 4 → ℝ := fun a => (1 / 2 : ℝ) * ∑ b : Fin 4, (quat2LeftMat (hurwitz2T i) a b : ℝ) * k b
  let k2 : ℝ := ∑ μ : Fin 4, k μ ^ 2
  (((∑ μ : Fin 4, lk μ ^ 4) - (1 / 2 : ℝ) * k2 ^ 2 : ℝ) : ℂ)

private theorem a4Rot3_moment2_int :
    ∀ a b c d : Fin 3,
      (∑ g : Fin 12, a4Rot3 g a c * a4Rot3 g b d) =
      if a = b ∧ c = d then 4 else 0 := by
  decide

private theorem a4StressObs_sum_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hTr : M 0 0 + M 1 1 + M 2 2 = 0) (k : Fin 3 → ℝ) :
    (∑ g : Fin 12, a4StressObs M k g) = 0 := by
  have hReal : (∑ g : Fin 12,
      ∑ a : Fin 3, ∑ b : Fin 3,
        (∑ c : Fin 3, (a4Rot3 g a c : ℝ) * k c) * M a b *
        (∑ d : Fin 3, (a4Rot3 g b d : ℝ) * k d)) = 0 := by
    calc (∑ g : Fin 12, ∑ a : Fin 3, ∑ b : Fin 3,
            (∑ c : Fin 3, (a4Rot3 g a c : ℝ) * k c) * M a b *
            (∑ d : Fin 3, (a4Rot3 g b d : ℝ) * k d))
        = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            M a b * k c * k d *
              ((∑ g : Fin 12, a4Rot3 g a c * a4Rot3 g b d : ℤ) : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hExp : ∀ g : Fin 12,
                (∑ c : Fin 3, (a4Rot3 g a c : ℝ) * k c) * M a b *
                (∑ d : Fin 3, (a4Rot3 g b d : ℝ) * k d) =
                ∑ c : Fin 3, ∑ d : Fin 3,
                  M a b * k c * k d * ((a4Rot3 g a c * a4Rot3 g b d : ℤ) : ℝ) := by
              intro g
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => by push_cast; ring
            simp_rw [hExp]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Int.cast_sum, Finset.mul_sum]
      _ = 4 * (M 0 0 + M 1 1 + M 2 2) * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by
            simp_rw [a4Rot3_moment2_int]
            simp only [Fin.sum_univ_three]
            norm_num
            ring
      _ = 0 := by rw [hTr]; ring
  unfold a4StressObs
  rw [← Complex.ofReal_sum, hReal, Complex.ofReal_zero]

private theorem t2LeftMat_moment2_sym_int :
    ∀ a b c d : Fin 4,
      (∑ i : Fin 24,
        (quat2LeftMat (hurwitz2T i) a c * quat2LeftMat (hurwitz2T i) b d +
         quat2LeftMat (hurwitz2T i) a d * quat2LeftMat (hurwitz2T i) b c)) =
      if a = b ∧ c = d then 48 else 0 := by
  intro a
  fin_cases a <;> decide

private theorem t2LeftMat_moment4_diag_int :
    ∀ μ c1 c2 c3 c4 : Fin 4,
      (∑ i : Fin 24,
        quat2LeftMat (hurwitz2T i) μ c1 * quat2LeftMat (hurwitz2T i) μ c2 *
        quat2LeftMat (hurwitz2T i) μ c3 * quat2LeftMat (hurwitz2T i) μ c4) =
      16 * (deltaZ c1 c2 * deltaZ c3 c4 +
            deltaZ c1 c3 * deltaZ c2 c4 +
            deltaZ c1 c4 * deltaZ c2 c3) := by
  intro μ c1
  fin_cases μ <;> fin_cases c1 <;> decide

private theorem t2StressObs_sum_zero (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hTr : M 0 0 + M 1 1 + M 2 2 + M 3 3 = 0) (k : Fin 4 → ℝ) :
    (∑ i : Fin 24, t2StressObs M k i) = 0 := by
  have hReal : (∑ i : Fin 24,
      ∑ a : Fin 4, ∑ b : Fin 4,
        ((1 / 2 : ℝ) * ∑ c : Fin 4, (quat2LeftMat (hurwitz2T i) a c : ℝ) * k c) * M a b *
        ((1 / 2 : ℝ) * ∑ d : Fin 4, (quat2LeftMat (hurwitz2T i) b d : ℝ) * k d)) = 0 := by
    have hSym : ∀ a b : Fin 4,
        (∑ i : Fin 24,
          ((1 / 2 : ℝ) * ∑ c : Fin 4, (quat2LeftMat (hurwitz2T i) a c : ℝ) * k c) *
          ((1 / 2 : ℝ) * ∑ d : Fin 4, (quat2LeftMat (hurwitz2T i) b d : ℝ) * k d)) =
        (if a = b then 6 else 0) * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
      intro a b
      have hExp : ∀ i : Fin 24,
          ((1 / 2 : ℝ) * ∑ c : Fin 4, (quat2LeftMat (hurwitz2T i) a c : ℝ) * k c) *
          ((1 / 2 : ℝ) * ∑ d : Fin 4, (quat2LeftMat (hurwitz2T i) b d : ℝ) * k d) =
          (1 / 8 : ℝ) * ∑ c : Fin 4, ∑ d : Fin 4,
            k c * k d *
              ((quat2LeftMat (hurwitz2T i) a c * quat2LeftMat (hurwitz2T i) b d +
                quat2LeftMat (hurwitz2T i) a d * quat2LeftMat (hurwitz2T i) b c : ℤ) : ℝ) := by
        intro i
        simp only [Fin.sum_univ_four]
        push_cast
        ring
      simp_rw [hExp]
      rw [← Finset.mul_sum]
      have hSwap :
          (∑ i : Fin 24, ∑ c : Fin 4, ∑ d : Fin 4,
            k c * k d *
              ((quat2LeftMat (hurwitz2T i) a c * quat2LeftMat (hurwitz2T i) b d +
                quat2LeftMat (hurwitz2T i) a d * quat2LeftMat (hurwitz2T i) b c : ℤ) : ℝ)) =
          ∑ c : Fin 4, ∑ d : Fin 4,
            k c * k d *
              ((∑ i : Fin 24,
                (quat2LeftMat (hurwitz2T i) a c * quat2LeftMat (hurwitz2T i) b d +
                 quat2LeftMat (hurwitz2T i) a d * quat2LeftMat (hurwitz2T i) b c) : ℤ) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Int.cast_sum, Finset.mul_sum]
      rw [hSwap]
      simp_rw [t2LeftMat_moment2_sym_int]
      by_cases hab : a = b
      · subst hab
        simp only [Fin.sum_univ_four, ↓reduceIte, true_and]
        norm_num
        ring
      · simp only [Fin.sum_univ_four, hab, false_and, ↓reduceIte]
        norm_num
    calc (∑ i : Fin 24, ∑ a : Fin 4, ∑ b : Fin 4,
            ((1 / 2 : ℝ) * ∑ c : Fin 4, (quat2LeftMat (hurwitz2T i) a c : ℝ) * k c) * M a b *
            ((1 / 2 : ℝ) * ∑ d : Fin 4, (quat2LeftMat (hurwitz2T i) b d : ℝ) * k d))
        = ∑ a : Fin 4, ∑ b : Fin 4, M a b *
            (∑ i : Fin 24,
              ((1 / 2 : ℝ) * ∑ c : Fin 4, (quat2LeftMat (hurwitz2T i) a c : ℝ) * k c) *
              ((1 / 2 : ℝ) * ∑ d : Fin 4, (quat2LeftMat (hurwitz2T i) b d : ℝ) * k d)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = 6 * (M 0 0 + M 1 1 + M 2 2 + M 3 3) * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
            simp_rw [hSym]
            simp only [Fin.sum_univ_four]
            norm_num
            ring
      _ = 0 := by rw [hTr]; ring
  unfold t2StressObs
  rw [← Complex.ofReal_sum, hReal, Complex.ofReal_zero]

private theorem t2QuarticAnisoObs_sum_zero (k : Fin 4 → ℝ) :
    (∑ i : Fin 24, t2QuarticAnisoObs k i) = 0 := by
  have hOneCoord : ∀ μ : Fin 4,
      (∑ i : Fin 24,
        ((1 / 2 : ℝ) * ∑ c : Fin 4, (quat2LeftMat (hurwitz2T i) μ c : ℝ) * k c) ^ 4) =
      3 * (∑ c : Fin 4, k c ^ 2) ^ 2 := by
    intro μ
    have hExp : ∀ i : Fin 24,
        ((1 / 2 : ℝ) * ∑ c : Fin 4, (quat2LeftMat (hurwitz2T i) μ c : ℝ) * k c) ^ 4 =
        (1 / 16 : ℝ) * ∑ c1 : Fin 4, ∑ c2 : Fin 4, ∑ c3 : Fin 4, ∑ c4 : Fin 4,
          k c1 * k c2 * k c3 * k c4 *
            ((quat2LeftMat (hurwitz2T i) μ c1 * quat2LeftMat (hurwitz2T i) μ c2 *
              quat2LeftMat (hurwitz2T i) μ c3 * quat2LeftMat (hurwitz2T i) μ c4 : ℤ) : ℝ) := by
      intro i
      simp only [Fin.sum_univ_four]
      push_cast
      ring
    simp_rw [hExp]
    rw [← Finset.mul_sum]
    have hSwap :
        (∑ i : Fin 24, ∑ c1 : Fin 4, ∑ c2 : Fin 4, ∑ c3 : Fin 4, ∑ c4 : Fin 4,
          k c1 * k c2 * k c3 * k c4 *
            ((quat2LeftMat (hurwitz2T i) μ c1 * quat2LeftMat (hurwitz2T i) μ c2 *
              quat2LeftMat (hurwitz2T i) μ c3 * quat2LeftMat (hurwitz2T i) μ c4 : ℤ) : ℝ)) =
        ∑ c1 : Fin 4, ∑ c2 : Fin 4, ∑ c3 : Fin 4, ∑ c4 : Fin 4,
          k c1 * k c2 * k c3 * k c4 *
            ((∑ i : Fin 24, quat2LeftMat (hurwitz2T i) μ c1 * quat2LeftMat (hurwitz2T i) μ c2 *
              quat2LeftMat (hurwitz2T i) μ c3 * quat2LeftMat (hurwitz2T i) μ c4 : ℤ) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c3 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c4 _ => ?_
      rw [Int.cast_sum, Finset.mul_sum]
    rw [hSwap]
    simp_rw [t2LeftMat_moment4_diag_int]
    simp only [Fin.sum_univ_four, deltaZ]
    norm_num
    ring
  have hReal : (∑ i : Fin 24,
      ((∑ μ : Fin 4, ((1 / 2 : ℝ) * ∑ c : Fin 4, (quat2LeftMat (hurwitz2T i) μ c : ℝ) * k c) ^ 4) -
        (1 / 2 : ℝ) * (∑ c : Fin 4, k c ^ 2) ^ 2)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [hOneCoord]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold t2QuarticAnisoObs
  rw [← Complex.ofReal_sum, hReal, Complex.ofReal_zero]

private theorem hurwitz2T_neg_leftMat :
    ∀ (g : Fin 24) (a b : Fin 4),
      quat2LeftMat (hurwitz2T (t2NegIdx g)) a b = -quat2LeftMat (hurwitz2T g) a b := by
  intro g a b
  fin_cases g <;> fin_cases a <;> fin_cases b <;> decide

private theorem t2StressObs_even (M : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ) :
    ∀ g : Fin 24, t2StressObs M k (t2NegIdx g) = t2StressObs M k g := by
  intro g
  unfold t2StressObs
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hLk : ∀ c : Fin 4,
      (1 / 2 : ℝ) * ∑ d : Fin 4, (quat2LeftMat (hurwitz2T (t2NegIdx g)) c d : ℝ) * k d =
      -((1 / 2 : ℝ) * ∑ d : Fin 4, (quat2LeftMat (hurwitz2T g) c d : ℝ) * k d) := by
    intro c
    simp_rw [hurwitz2T_neg_leftMat, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [hLk a, hLk b]
  ring

private theorem t2QuarticAnisoObs_even (k : Fin 4 → ℝ) :
    ∀ g : Fin 24, t2QuarticAnisoObs k (t2NegIdx g) = t2QuarticAnisoObs k g := by
  intro g
  unfold t2QuarticAnisoObs
  dsimp only
  congr 1
  have hSum :
      (∑ μ : Fin 4, ((1 / 2 : ℝ) * ∑ b : Fin 4,
          (quat2LeftMat (hurwitz2T (t2NegIdx g)) μ b : ℝ) * k b) ^ 4) =
      (∑ μ : Fin 4, ((1 / 2 : ℝ) * ∑ b : Fin 4,
          (quat2LeftMat (hurwitz2T g) μ b : ℝ) * k b) ^ 4) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hLk :
        (1 / 2 : ℝ) * ∑ b : Fin 4, (quat2LeftMat (hurwitz2T (t2NegIdx g)) μ b : ℝ) * k b =
        -((1 / 2 : ℝ) * ∑ b : Fin 4, (quat2LeftMat (hurwitz2T g) μ b : ℝ) * k b) := by
      simp_rw [hurwitz2T_neg_leftMat, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
    rw [hLk]
    ring
  rw [hSum]

/-- **Headline Theorem 2 (`A_4` and `2T` Counter-Free Unitary Orientation-Register Clocks).**

Scope: Constructs concrete counter-free unitary orientation-register clocks on `A_4` (`d = 12`) and
`2T` (`d = 24`, directly on the `hurwitz2T` indexing) via both cyclic permutation shifts
`cyclicShiftC` and group-equivariant Cayley-Laplacian unitaries `a4CayleyUnitary`, `t2CayleyUnitary`;
explicitly defines `a4Laplacian = I - (1/8) A_{A_4}` and `t2Laplacian = I - (1/8) A_{2T}` and proves
their exact spectral decompositions, projector traces (`1, 9, 2` on `A_4` and `1, 4, 9, 8, 2` on `2T`),
and Cayley identities `(1 + i H_G) U_Cay(G) = 1 - i H_G`; verifies exact unitarity, exact bosonic
evenness `v(t2NegIdx g) = v g`, and exact trivial-irrep annihilation (`P_1 v = 0`) for every degree-2
traceless stress observable on `A_4` and every degree-2 traceless stress observable plus degree-4
hypercubic anisotropy on `2T`, exporting the sharpened bosonic `O(1/T)` bound `≤ 2 ‖v‖_2^2 / T^2`
(alongside the generic `≤ 5 ‖v‖_2^2 / T^2` bound on all of `1^⊥ ⊂ ℂ^{24}`); and proves the candid 3D
degree-4 negative control showing that `A_4 ⊂ SO(3)` leaves the cubic harmonic
`k_0^4 + k_1^4 + k_2^4 - (3/5) |k|^4` invariant with exact residual `2/5` at `(1, 0, 0)`.

Does not prove: Cancellation of degree-6 `W(F_4)`-invariant harmonics on `S^3` (which requires
non-Abelian Hurwitz Hecke walks beyond finite `2T`). -/
theorem thm_uclr_a4_and_2t_unitary_clock_register_anisotropy_cancellation :
    -- (1) Exact unitarity, Laplacian spectral decompositions, projector traces, and Cayley identities
    ((cyclicShiftC 12 (by decide))ᴴ * cyclicShiftC 12 (by decide) = 1 ∧
     (cyclicShiftC 24 (by decide))ᴴ * cyclicShiftC 24 (by decide) = 1 ∧
     a4CayleyUnitaryᴴ * a4CayleyUnitary = 1 ∧
     t2CayleyUnitaryᴴ * t2CayleyUnitary = 1 ∧
     a4Laplacian = a4ProjStress + (3 / 2 : ℂ) • a4ProjAbelian ∧
     ((1 : Matrix (Fin 12) (Fin 12) ℂ) + Complex.I • a4Laplacian) * a4CayleyUnitary =
       (1 : Matrix (Fin 12) (Fin 12) ℂ) - Complex.I • a4Laplacian ∧
     Matrix.trace a4ProjTriv = 1 ∧ Matrix.trace a4ProjStress = 9 ∧ Matrix.trace a4ProjAbelian = 2 ∧
     t2Laplacian = (1 / 2 : ℂ) • t2ProjOf t2PSpin2Int + t2ProjOf t2P3Int +
       (5 / 4 : ℂ) • t2ProjOf t2PSpin2pInt + (3 / 2 : ℂ) • t2ProjOf t2PAbInt ∧
     ((1 : Matrix (Fin 24) (Fin 24) ℂ) + Complex.I • t2Laplacian) * t2CayleyUnitary =
       (1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • t2Laplacian ∧
     Matrix.trace (t2ProjOf t2P1Int) = 1 ∧ Matrix.trace (t2ProjOf t2PSpin2Int) = 4 ∧
     Matrix.trace (t2ProjOf t2P3Int) = 9 ∧ Matrix.trace (t2ProjOf t2PSpin2pInt) = 8 ∧
     Matrix.trace (t2ProjOf t2PAbInt) = 2) ∧
    -- (2) `A_4` degree-2 traceless stress observables: `P_1 v = 0` and exact `O(1/T)` decay
    (∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M 0 0 + M 1 1 + M 2 2 = 0 →
      ∀ (k : Fin 3 → ℝ) (T : ℕ), 0 < T →
        (∑ g : Fin 12, a4StressObs M k g) = 0 ∧
        normSqC (cesaroAvgC a4CayleyUnitary T (a4StressObs M k)) ≤
          2 * normSqC (a4StressObs M k) / (T : ℝ) ^ 2 ∧
        normSqC (cesaroAvgC (cyclicShiftC 12 (by decide)) T (a4StressObs M k)) ≤
          4 * normSqC (cyclicCoboundary (a4StressObs M k)) / (T : ℝ) ^ 2) ∧
    -- (3) `2T` degree-2 traceless stress & degree-4 hypercubic anisotropy: bosonic evenness,
    -- `P_1 v = 0`, and sharpened bosonic `≤ 2 ‖v‖_2^2 / T^2` bound (plus generic `≤ 5/T^2` on `1^⊥`)
    (∀ (M : Matrix (Fin 4) (Fin 4) ℝ), M 0 0 + M 1 1 + M 2 2 + M 3 3 = 0 →
      ∀ (k : Fin 4 → ℝ) (T : ℕ), 0 < T →
        (∀ g : Fin 24, t2StressObs M k (t2NegIdx g) = t2StressObs M k g) ∧
        (∀ g : Fin 24, t2QuarticAnisoObs k (t2NegIdx g) = t2QuarticAnisoObs k g) ∧
        (∑ i : Fin 24, t2StressObs M k i) = 0 ∧
        (∑ i : Fin 24, t2QuarticAnisoObs k i) = 0 ∧
        normSqC (cesaroAvgC t2CayleyUnitary T (t2StressObs M k)) ≤
          2 * normSqC (t2StressObs M k) / (T : ℝ) ^ 2 ∧
        normSqC (cesaroAvgC t2CayleyUnitary T (t2QuarticAnisoObs k)) ≤
          2 * normSqC (t2QuarticAnisoObs k) / (T : ℝ) ^ 2 ∧
        normSqC (cesaroAvgC (cyclicShiftC 24 (by decide)) T (t2QuarticAnisoObs k)) ≤
          4 * normSqC (cyclicCoboundary (t2QuarticAnisoObs k)) / (T : ℝ) ^ 2) ∧
    (∀ (v : Fin 24 → ℂ) (T : ℕ), (∑ g : Fin 24, v g) = 0 → 0 < T →
      normSqC (cesaroAvgC t2CayleyUnitary T v) ≤ 5 * normSqC v / (T : ℝ) ^ 2) ∧
    -- (4) Candid negative control: 3D `A_4` does NOT annihilate the degree-4 cubic harmonic
    ((1 / 12 : ℝ) * ∑ g : Fin 12,
      (((a4Rot3 g 0 0 : ℝ) ^ 4 + (a4Rot3 g 1 0 : ℝ) ^ 4 + (a4Rot3 g 2 0 : ℝ) ^ 4) -
        (3 / 5 : ℝ)) = 2 / 5) := by
  obtain ⟨hTrA1, hTrAS, hTrAA⟩ := a4Proj_traces
  obtain ⟨hTrT1, hTrT2, hTrT3, hTrT2p, hTrTA⟩ := t2Proj_traces
  refine ⟨⟨cyclicShiftC_unitary 12 (by decide), cyclicShiftC_unitary 24 (by decide),
      a4CayleyUnitary_unitary, t2CayleyUnitary_unitary,
      a4Laplacian_spectral, a4CayleyUnitary_eq_cayley, hTrA1, hTrAS, hTrAA,
      t2Laplacian_spectral, t2CayleyUnitary_eq_cayley, hTrT1, hTrT2, hTrT3, hTrT2p, hTrTA⟩,
      ?_, ?_, ?_, ?_⟩
  · intro M hTr k T hT
    have hZ := a4StressObs_sum_zero M hTr k
    refine ⟨hZ, a4CayleyUnitary_cesaro_bound _ hZ T hT, ?_⟩
    have hB := cesaroAvgC_coboundary_bound (cyclicShiftC 12 (by decide))
      (cyclicShiftC_unitary 12 (by decide)) (cyclicCoboundary (a4StressObs M k)) T hT
    rwa [cyclicShiftC_coboundary_eq (by decide) _ hZ] at hB
  · intro M hTr k T hT
    have hZ2 := t2StressObs_sum_zero M hTr k
    have hZ4 := t2QuarticAnisoObs_sum_zero k
    have hE2 := t2StressObs_even M k
    have hE4 := t2QuarticAnisoObs_even k
    refine ⟨hE2, hE4, hZ2, hZ4, (t2CayleyUnitary_cesaro_bound _ hZ2 T hT).2 hE2,
      (t2CayleyUnitary_cesaro_bound _ hZ4 T hT).2 hE4, ?_⟩
    have hB := cesaroAvgC_coboundary_bound (cyclicShiftC 24 (by decide))
      (cyclicShiftC_unitary 24 (by decide)) (cyclicCoboundary (t2QuarticAnisoObs k)) T hT
    rwa [cyclicShiftC_coboundary_eq (by decide) _ hZ4] at hB
  · intro v T hZ hT
    exact (t2CayleyUnitary_cesaro_bound v hZ T hT).1
  · have hSum : (∑ g : Fin 12,
        ((a4Rot3 g 0 0 : ℤ) ^ 4 + (a4Rot3 g 1 0 : ℤ) ^ 4 + (a4Rot3 g 2 0 : ℤ) ^ 4)) = 12 := by
      decide
    have hR : (∑ g : Fin 12,
        ((a4Rot3 g 0 0 : ℝ) ^ 4 + (a4Rot3 g 1 0 : ℝ) ^ 4 + (a4Rot3 g 2 0 : ℝ) ^ 4)) = 12 := by
      have hC := congrArg (Int.cast : ℤ → ℝ) hSum
      simpa only [Int.cast_sum, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using hC
    rw [Finset.sum_sub_distrib, hR]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-! ## Section 3: Inhomogeneous Clock-Domain Gradient Leakage (`O(1 / L_dom^2)` vs `O(1 / L_dom)`) -/

private theorem cos_ge_one_sub_half_sq (θ : ℝ) : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
  have hCosLe1 : ∀ t : ℝ, Real.cos t ≤ 1 := fun t => by
    have h := Real.sin_sq_add_cos_sq t; nlinarith [sq_nonneg (Real.sin t)]
  have hg1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg_global
      (fun t => t - Real.sin t) (fun t => 1 - Real.cos t) (by simp)
      (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun t _ => by linarith [hCosLe1 t])
  have hg2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 2 / 2 - (1 - Real.cos t) :=
    nonneg_of_hasDerivAt_nonneg_global
      (fun t => t ^ 2 / 2 - (1 - Real.cos t)) (fun t => t - Real.sin t) (by simp)
      (fun t => by
        have h := ((hasDerivAt_pow 2 t).div_const 2).sub
          ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t))
        refine h.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      hg1
  by_cases hθ : 0 ≤ θ
  · linarith [hg2 θ hθ]
  · have hNeg : 0 ≤ -θ := by linarith
    have h2 := hg2 (-θ) hNeg
    rw [Real.cos_neg, neg_sq] at h2
    linarith

/-- **Headline Theorem 3 (Inhomogeneous Clock-Domain Gradient vs Sharp-Wall Leakage Scaling).**

Scope: Proves exact two-sided `O(1 / L_dom^2)` gradient-energy bounds for smooth periodic spatial
clock-phase modulations of wavelength `L_dom ≥ 4`, proves exact cancellation of linear `O(1 / L_dom)`
shifts in any reflection-symmetric 1-loop self-energy symbol (`S(-Δ) = S(Δ)`), and establishes strict
asymptotic separation against the `O(1 / L_dom)` wall-bond fraction `2 / L_dom` of discontinuous
piecewise-constant domains for all `L_dom ≥ 20`.

Does not prove: Non-perturbative topological defect formation (domain-wall networks or vortices) in
interacting 4D clock-matter dynamics. -/
theorem thm_uclr_inhomogeneous_clock_domain_gradient_leakage :
    -- (1) Exact two-sided `O(1 / L_dom^2)` discrete gradient energy for smooth domain modulation
    (∀ L : ℝ, 0 < L →
      let q : ℝ := 2 * Real.pi / L
      4 * Real.pi ^ 2 / L ^ 2 - 4 * Real.pi ^ 4 / (3 * L ^ 4) ≤ 2 * (1 - Real.cos q) ∧
      2 * (1 - Real.cos q) ≤ 4 * Real.pi ^ 2 / L ^ 2) ∧
    -- (2) Reflection-symmetric 1-loop self-energy: exact vanishing of linear `O(q)` leakage
    (∀ (S : ℝ → ℝ) (S' : ℝ), (∀ Δ : ℝ, S (-Δ) = S Δ) → HasDerivAt S S' 0 → S' = 0) ∧
    -- (3) Strict separation: smooth `O(1 / L_dom^2)` leakage beats sharp-wall `2 / L_dom` for `L ≥ 20`
    (∀ L : ℝ, 20 ≤ L →
      2 * (1 - Real.cos (2 * Real.pi / L)) < 2 / L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    dsimp only
    let q : ℝ := 2 * Real.pi / L
    obtain ⟨hLo, _⟩ := one_sub_cos_taylor4_bounds q
    have hCosUp : 1 - Real.cos q ≤ q ^ 2 / 2 := by linarith [cos_ge_one_sub_half_sq q]
    have hLne : L ≠ 0 := ne_of_gt hL
    have hq2 : q ^ 2 = 4 * Real.pi ^ 2 / L ^ 2 := by simp only [q]; field_simp [hLne]; ring
    have hq4 : q ^ 4 = 16 * Real.pi ^ 4 / L ^ 4 := by simp only [q]; field_simp [hLne]; ring
    constructor
    · have h1 : 2 * (q ^ 2 / 2 - q ^ 4 / 24) =
          4 * Real.pi ^ 2 / L ^ 2 - 4 * Real.pi ^ 4 / (3 * L ^ 4) := by
        rw [hq2, hq4]; field_simp [hLne]; ring
      linarith
    · linarith
  · intro S S' hEven hD
    have hD0 : HasDerivAt S S' (-(0 : ℝ)) := by simpa only [neg_zero] using hD
    have h1 : HasDerivAt (fun Δ : ℝ => -Δ) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hComp : HasDerivAt (S ∘ fun Δ : ℝ => -Δ) (S' * (-1)) 0 := hD0.comp (0 : ℝ) h1
    have hEqFun : (S ∘ fun Δ : ℝ => -Δ) = S := funext hEven
    rw [hEqFun] at hComp
    have hUniq : S' = S' * (-1) := hD.unique hComp
    linarith
  · intro L hL
    have hLpos : 0 < L := by linarith
    have hPiLt : Real.pi < 3.15 := Real.pi_lt_d2
    have hPiPos : 0 < Real.pi := Real.pi_pos
    have hPiSq : Real.pi ^ 2 < 10 := by nlinarith
    have hCosUp : 2 * (1 - Real.cos (2 * Real.pi / L)) ≤ 4 * Real.pi ^ 2 / L ^ 2 := by
      have h2 := cos_ge_one_sub_half_sq (2 * Real.pi / L)
      have hLne : L ≠ 0 := ne_of_gt hLpos
      have hEq : 2 * ((2 * Real.pi / L) ^ 2 / 2) = 4 * Real.pi ^ 2 / L ^ 2 := by
        field_simp [hLne]; ring
      linarith
    have hStrict : 4 * Real.pi ^ 2 / L ^ 2 < 2 / L := by
      have hL2 : 0 < L ^ 2 := by positivity
      rw [div_lt_div_iff₀ hL2 hLpos]
      nlinarith
    linarith

/-! ## Section 4: Multi-Species Light-Cone Ratio 1-Loop RG & Logarithmic Slow-Running Wall -/

/-- Exact 1-loop QED speed-splitting anomalous dimension `γ_0^{QED}(N_f) = 8 (2 + N_f) / 3`. -/
noncomputable def gamma0QED (Nf : ℝ) : ℝ := 8 * (2 + Nf) / 3

/-- Exact 1-loop `SU(N_c)` speed-splitting anomalous dimension
    `γ_0^{SU(N_c)}(N_f) = 8 (N_c^2 - 1) / (3 N_c) + 4 N_f / 3`. -/
noncomputable def gamma0SUN (Nc Nf : ℝ) : ℝ := 8 * (Nc ^ 2 - 1) / (3 * Nc) + 4 * Nf / 3

/-- Exact 1-loop Yukawa speed-splitting anomalous dimension `γ_0^{Yuk} = 14 / 3`. -/
noncomputable def gamma0Yukawa : ℝ := 14 / 3

/-- Exact 1-loop IR-free running squared coupling `g_IR^2(t)` at log-scale `t = ln(μ / Λ) ≤ 0`. -/
noncomputable def gSqIRFree (gSqUV b0 t : ℝ) : ℝ :=
  gSqUV / (1 - (b0 * gSqUV / (8 * Real.pi ^ 2)) * t)

/-- Exact 1-loop IR-free running speed mismatch `δ_IR(t) = δ_UV (g_IR^2(t) / g_UV^2)^{γ_0 / (2 b_0)}`. -/
noncomputable def deltaIRFree (δUV gSqUV b0 γ0 t : ℝ) : ℝ :=
  δUV * (1 - (b0 * gSqUV / (8 * Real.pi ^ 2)) * t) ^ (-(γ0 / (2 * b0)))

/-- Exact 1-loop asymptotically free running squared coupling `g_AF^2(t)` at `t = ln(μ / Λ)`. -/
noncomputable def gSqAsympFree (gSqUV b0 t : ℝ) : ℝ :=
  gSqUV / (1 + (b0 * gSqUV / (8 * Real.pi ^ 2)) * t)

/-- Exact 1-loop asymptotically free speed mismatch
    `δ_AF(t) = δ_UV (g_UV^2 / g_AF^2(t))^{γ_0 / (2 b_0)}`. -/
noncomputable def deltaAsympFree (δUV gSqUV b0 γ0 t : ℝ) : ℝ :=
  δUV * (1 + (b0 * gSqUV / (8 * Real.pi ^ 2)) * t) ^ (γ0 / (2 * b0))

private theorem hasDerivAt_gSqIRFree (gSqUV b0 t : ℝ)
    (hDen : 0 < 1 - (b0 * gSqUV / (8 * Real.pi ^ 2)) * t) :
    HasDerivAt (gSqIRFree gSqUV b0) (2 * b0 * (gSqIRFree gSqUV b0 t) ^ 2 / (16 * Real.pi ^ 2)) t := by
  let c : ℝ := b0 * gSqUV / (8 * Real.pi ^ 2)
  have hLin : HasDerivAt (fun s => 1 - c * s) (-c) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul c)
    refine h1.congr_deriv ?_; ring
  have hDiv : HasDerivAt (gSqIRFree gSqUV b0)
      ((0 * (1 - c * t) - gSqUV * (-c)) / (1 - c * t) ^ 2) t :=
    (hasDerivAt_const t gSqUV).div hLin (ne_of_gt hDen)
  refine hDiv.congr_deriv ?_
  have hDne : 1 - c * t ≠ 0 := ne_of_gt hDen
  have hPiNe : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  simp only [gSqIRFree, c]
  field_simp [hDne, hPiNe]
  ring

private theorem hasDerivAt_deltaIRFree (δUV gSqUV b0 γ0 t : ℝ)
    (hb0 : b0 ≠ 0) (hDen : 0 < 1 - (b0 * gSqUV / (8 * Real.pi ^ 2)) * t) :
    HasDerivAt (deltaIRFree δUV gSqUV b0 γ0)
      (γ0 * (gSqIRFree gSqUV b0 t / (16 * Real.pi ^ 2)) * deltaIRFree δUV gSqUV b0 γ0 t) t := by
  let c : ℝ := b0 * gSqUV / (8 * Real.pi ^ 2)
  let p : ℝ := -(γ0 / (2 * b0))
  have hLin : HasDerivAt (fun s => 1 - c * s) (-c) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul c)
    refine h1.congr_deriv ?_; ring
  have hPow := HasDerivAt.rpow_const (p := p) hLin (Or.inl (ne_of_gt hDen))
  have hMul := hPow.const_mul δUV
  have hFun : (fun s => δUV * (1 - c * s) ^ p) = deltaIRFree δUV gSqUV b0 γ0 := rfl
  rw [hFun] at hMul
  refine hMul.congr_deriv ?_
  have hDne : 1 - c * t ≠ 0 := ne_of_gt hDen
  have hPiNe : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hRpowSub : (1 - c * t) ^ (p - 1) = (1 - c * t) ^ p / (1 - c * t) := by
    rw [Real.rpow_sub hDen, Real.rpow_one]
  rw [hRpowSub]
  simp only [deltaIRFree, gSqIRFree, c, p]
  field_simp [hDne, hPiNe, hb0]
  ring

private theorem hasDerivAt_gSqAsympFree (gSqUV b0 t : ℝ)
    (hDen : 0 < 1 + (b0 * gSqUV / (8 * Real.pi ^ 2)) * t) :
    HasDerivAt (gSqAsympFree gSqUV b0)
      (-(2 * b0 * (gSqAsympFree gSqUV b0 t) ^ 2 / (16 * Real.pi ^ 2))) t := by
  let c : ℝ := b0 * gSqUV / (8 * Real.pi ^ 2)
  have hLin : HasDerivAt (fun s => 1 + c * s) c t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul c)
    refine h1.congr_deriv ?_; ring
  have hDiv : HasDerivAt (gSqAsympFree gSqUV b0)
      ((0 * (1 + c * t) - gSqUV * c) / (1 + c * t) ^ 2) t :=
    (hasDerivAt_const t gSqUV).div hLin (ne_of_gt hDen)
  refine hDiv.congr_deriv ?_
  have hDne : 1 + c * t ≠ 0 := ne_of_gt hDen
  have hPiNe : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  simp only [gSqAsympFree, c]
  field_simp [hDne, hPiNe]
  ring

private theorem hasDerivAt_deltaAsympFree (δUV gSqUV b0 γ0 t : ℝ)
    (hb0 : b0 ≠ 0) (hDen : 0 < 1 + (b0 * gSqUV / (8 * Real.pi ^ 2)) * t) :
    HasDerivAt (deltaAsympFree δUV gSqUV b0 γ0)
      (γ0 * (gSqAsympFree gSqUV b0 t / (16 * Real.pi ^ 2)) * deltaAsympFree δUV gSqUV b0 γ0 t) t := by
  let c : ℝ := b0 * gSqUV / (8 * Real.pi ^ 2)
  let p : ℝ := γ0 / (2 * b0)
  have hLin : HasDerivAt (fun s => 1 + c * s) c t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul c)
    refine h1.congr_deriv ?_; ring
  have hPow := HasDerivAt.rpow_const (p := p) hLin (Or.inl (ne_of_gt hDen))
  have hMul := hPow.const_mul δUV
  have hFun : (fun s => δUV * (1 + c * s) ^ p) = deltaAsympFree δUV gSqUV b0 γ0 := rfl
  rw [hFun] at hMul
  refine hMul.congr_deriv ?_
  have hDne : 1 + c * t ≠ 0 := ne_of_gt hDen
  have hPiNe : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hRpowSub : (1 + c * t) ^ (p - 1) = (1 + c * t) ^ p / (1 + c * t) := by
    rw [Real.rpow_sub hDen, Real.rpow_one]
  rw [hRpowSub]
  simp only [deltaAsympFree, gSqAsympFree, c, p]
  field_simp [hDne, hPiNe, hb0]
  ring

/-- **Headline Theorem 4 (Multi-Species Light-Cone Ratio 1-Loop RG & Logarithmic Slow-Running Wall).**

Scope: Proves exact closed-form 1-loop RG ODE solutions (`HasDerivAt`) and strict IR attractivity
(`0 < δ(t) < δ_UV` for `t < 0`, `γ_0 > 0`) for both IR-free (`U(1)` QED) and asymptotically free
(`SU(N_c)`) gauge-fermion theories; certifies exact 1-loop exponents `ν_{QED}(1) = 3` and
`ν_{QCD}(3, 6) = 68 / 63`; and proves sharp quantitative Logarithmic Slow-Running Wall lower bounds
showing that running across `M_Pl → 1 GeV` suppresses an initial UV speed mismatch by less than
`10 / 7` in pure QED (`δ_IR / δ_UV > 7 / 10`), less than `4` in matter-enhanced QED (`> 1 / 4`),
and less than `900` in perturbative `SU(3)` QCD (`> 1 / 900`), proving that perturbative RG
attraction alone cannot rescue an `O(1)` UV speed splitting to the `10^{-15}` astrophysical bound.

Does not prove: Non-perturbative strongly coupled IR restoration (e.g., holographic or large-`N`
conformal fixed points with `O(1)` anomalous dimensions over many decades). -/
theorem thm_uclr_rg_exact_solution_and_logarithmic_slow_running_wall :
    -- (1) Exact IR-free 1-loop RG ODE solution and strict IR attraction (`t < 0`)
    (∀ (δUV gSqUV b0 γ0 t : ℝ), 0 < δUV → 0 < gSqUV → 0 < b0 → 0 < γ0 → t < 0 →
      HasDerivAt (gSqIRFree gSqUV b0)
        (2 * b0 * (gSqIRFree gSqUV b0 t) ^ 2 / (16 * Real.pi ^ 2)) t ∧
      HasDerivAt (deltaIRFree δUV gSqUV b0 γ0)
        (γ0 * (gSqIRFree gSqUV b0 t / (16 * Real.pi ^ 2)) * deltaIRFree δUV gSqUV b0 γ0 t) t ∧
      0 < deltaIRFree δUV gSqUV b0 γ0 t ∧
      deltaIRFree δUV gSqUV b0 γ0 t < δUV) ∧
    -- (2) Exact asymptotically free 1-loop RG ODE solution and strict IR attraction
    (∀ (δUV gSqUV b0 γ0 t : ℝ), 0 < δUV → 0 < gSqUV → 0 < b0 → 0 < γ0 → t < 0 →
      0 < 1 + (b0 * gSqUV / (8 * Real.pi ^ 2)) * t →
      HasDerivAt (gSqAsympFree gSqUV b0)
        (-(2 * b0 * (gSqAsympFree gSqUV b0 t) ^ 2 / (16 * Real.pi ^ 2))) t ∧
      HasDerivAt (deltaAsympFree δUV gSqUV b0 γ0)
        (γ0 * (gSqAsympFree gSqUV b0 t / (16 * Real.pi ^ 2)) * deltaAsympFree δUV gSqUV b0 γ0 t) t ∧
      0 < deltaAsympFree δUV gSqUV b0 γ0 t ∧
      deltaAsympFree δUV gSqUV b0 γ0 t < δUV) ∧
    -- (3) Exact 1-loop exponents: pure QED (`ν = 3`) and `SU(3)` `N_f = 6` QCD (`ν = 68 / 63`)
    (gamma0QED 1 / (2 * (4 / 3 : ℝ)) = 3 ∧
     gamma0SUN 3 6 / (2 * (7 : ℝ)) = 68 / 63 ∧
     gamma0Yukawa = 14 / 3) ∧
    -- (4) Logarithmic Slow-Running Wall: pure QED (`M_Pl → 1 GeV`, `ln(Λ/μ) ≤ 45`) keeps `> 7/10`
    (∀ (Llog : ℝ), 0 ≤ Llog → Llog ≤ 45 →
      let αIR : ℝ := 1 / 137
      let αUVInv : ℝ := 137 - (2 / (3 * Real.pi)) * Llog
      0 < αUVInv ∧
      (αIR * αUVInv) ^ (3 : ℕ) > (7 / 10 : ℝ)) ∧
    -- (5) Logarithmic Slow-Running Wall: SM-enhanced QED (`α_UV / α_IR ≤ 3`, `ν = 5/4`) keeps `> 1/4`
    (∀ (r : ℝ), (1 / 3 : ℝ) ≤ r → r ≤ 1 → (1 / 4 : ℝ) < r ^ (5 / 4 : ℝ)) ∧
    -- (6) Logarithmic Slow-Running Wall: `SU(3)` QCD (`α_s(Λ) / α_s(μ) ≥ 1/30`, `ν = 68/63`) keeps `> 1/900`
    (∀ (r : ℝ), (1 / 30 : ℝ) ≤ r → r < 1 → (1 / 900 : ℝ) < r ^ (68 / 63 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δUV gSqUV b0 γ0 t hδ hg hb hγ ht
    have hPi2 : 0 < Real.pi ^ 2 := by positivity
    have hGt1 : 1 < 1 - (b0 * gSqUV / (8 * Real.pi ^ 2)) * t := by
      have hPos : 0 < b0 * gSqUV / (8 * Real.pi ^ 2) := by positivity
      nlinarith
    have hDen : 0 < 1 - (b0 * gSqUV / (8 * Real.pi ^ 2)) * t := by linarith
    refine ⟨hasDerivAt_gSqIRFree gSqUV b0 t hDen,
      hasDerivAt_deltaIRFree δUV gSqUV b0 γ0 t (ne_of_gt hb) hDen, ?_, ?_⟩
    · unfold deltaIRFree
      exact mul_pos hδ (Real.rpow_pos_of_pos hDen _)
    · unfold deltaIRFree
      have hExpNeg : -(γ0 / (2 * b0)) < 0 := by
        have : 0 < γ0 / (2 * b0) := by positivity
        linarith
      have hLt1 : (1 - (b0 * gSqUV / (8 * Real.pi ^ 2)) * t) ^ (-(γ0 / (2 * b0))) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hGt1 hExpNeg
      nlinarith
  · intro δUV gSqUV b0 γ0 t hδ hg hb hγ ht hDen
    have hPi2 : 0 < Real.pi ^ 2 := by positivity
    have hLt1Base : 1 + (b0 * gSqUV / (8 * Real.pi ^ 2)) * t < 1 := by
      have hPos : 0 < b0 * gSqUV / (8 * Real.pi ^ 2) := by positivity
      nlinarith
    refine ⟨hasDerivAt_gSqAsympFree gSqUV b0 t hDen,
      hasDerivAt_deltaAsympFree δUV gSqUV b0 γ0 t (ne_of_gt hb) hDen, ?_, ?_⟩
    · unfold deltaAsympFree
      exact mul_pos hδ (Real.rpow_pos_of_pos hDen _)
    · unfold deltaAsympFree
      have hExpPos : 0 < γ0 / (2 * b0) := by positivity
      have hLt1 : (1 + (b0 * gSqUV / (8 * Real.pi ^ 2)) * t) ^ (γ0 / (2 * b0)) < 1 :=
        Real.rpow_lt_one (le_of_lt hDen) hLt1Base hExpPos
      nlinarith
  · refine ⟨?_, ?_, rfl⟩
    · unfold gamma0QED; norm_num
    · unfold gamma0SUN; norm_num
  · intro Llog hL0 hL45
    dsimp only
    have hPiGt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hTerm : (2 / (3 * Real.pi)) * Llog ≤ 10 := by
      have hDiv : 2 / (3 * Real.pi) < 2 / (3 * (3.14 : ℝ)) := by
        exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      have hMul : (2 / (3 * Real.pi)) * Llog ≤ (2 / (3 * (3.14 : ℝ))) * 45 := by
        calc (2 / (3 * Real.pi)) * Llog
            ≤ (2 / (3 * (3.14 : ℝ))) * Llog :=
              mul_le_mul_of_nonneg_right (le_of_lt hDiv) hL0
          _ ≤ (2 / (3 * (3.14 : ℝ))) * 45 :=
              mul_le_mul_of_nonneg_left hL45 (by norm_num)
      linarith
    have hInvGt : (127 : ℝ) ≤ 137 - (2 / (3 * Real.pi)) * Llog := by linarith
    refine ⟨by linarith, ?_⟩
    have hRatio : (127 / 137 : ℝ) ≤ (1 / 137 : ℝ) * (137 - (2 / (3 * Real.pi)) * Llog) := by
      linarith
    have hCube : (127 / 137 : ℝ) ^ (3 : ℕ) ≤
        ((1 / 137 : ℝ) * (137 - (2 / (3 * Real.pi)) * Llog)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hRatio 3
    have hNum : (7 / 10 : ℝ) < (127 / 137 : ℝ) ^ (3 : ℕ) := by norm_num
    linarith
  · intro r hrLo _
    have hStep1 : (1 / 3 : ℝ) ^ (5 / 4 : ℝ) ≤ r ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hrLo (by norm_num)
    have hPow4 : ((1 / 4 : ℝ)) ^ (4 : ℕ) < ((1 / 3 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((1 / 3 : ℝ) ^ (5 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      have hExp : (5 / 4 : ℝ) * (4 : ℕ) = (5 : ℕ) := by norm_num
      rw [hExp, Real.rpow_natCast]
      norm_num
    have hLt : (1 / 4 : ℝ) < (1 / 3 : ℝ) ^ (5 / 4 : ℝ) := by
      by_contra hGe
      have hLe : (1 / 3 : ℝ) ^ (5 / 4 : ℝ) ≤ 1 / 4 := le_of_not_gt hGe
      have hP := pow_le_pow_left₀ (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hLe 4
      linarith
    linarith
  · intro r hrLo hrHi
    have hrPos : 0 < r := by linarith
    have hStep1 : r ^ (2 : ℝ) < r ^ (68 / 63 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt hrPos hrHi (by norm_num)
    have hSq : (1 / 900 : ℝ) ≤ r ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    linarith

/-! ## Section 5: `D_4` Dispersion Transverse Hessian Ball (`|x| < √6`) vs `ℤ^4` Pinch -/

/-- Normalized `D_4` nearest-neighbor dispersion `ω_{D_4}^2(x) = (1 / 6) ∑_{r ∈ Φ^+(D_4)} (1 - cos(r · x))`
    with continuum limit `|x|^2 / 2 + O(|x|^4)`. -/
noncomputable def omegaSqD4 (x : Fin 4 → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ k : Fin 12, (1 - Real.cos (∑ μ : Fin 4, (posRoot k μ : ℝ) * x μ))

/-- Exact gradient `(∇ ω_{D_4}^2(x))_μ = (1 / 6) ∑_{r ∈ Φ^+(D_4)} r_μ sin(r · x)`. -/
noncomputable def gradOmegaSqD4 (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  (1 / 6 : ℝ) * ∑ k : Fin 12, (posRoot k μ : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * x ν)

/-- Exact Hessian `H_{D_4}(x)_{μν} = (1 / 6) ∑_{r ∈ Φ^+(D_4)} r_μ r_ν cos(r · x)`. -/
noncomputable def hessOmegaSqD4 (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / 6 : ℝ) * ∑ k : Fin 12,
    (posRoot k μ : ℝ) * (posRoot k ν : ℝ) * Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ)

/-- Hessian quadratic form `v^T H_{D_4}(x) v`. -/
noncomputable def hessFormD4 (x v : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, v μ * hessOmegaSqD4 x μ ν * v ν

/-- Matched-normalization hypercubic `ℤ^4` dispersion `ω_{ℤ^4}^2(x) = ∑_μ (1 - cos(x_μ))`
    and its diagonal Hessian quadratic form `v^T H_{ℤ^4}(x) v = ∑_μ v_μ^2 cos(x_μ)`. -/
noncomputable def hessFormZ4 (x v : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, v μ ^ 2 * Real.cos (x μ)

private theorem hasDerivAt_omegaSqD4_dir (x v : Fin 4 → ℝ) :
    HasDerivAt (fun s => omegaSqD4 (fun μ => x μ + s * v μ))
      (∑ μ : Fin 4, gradOmegaSqD4 x μ * v μ) 0 ∧
    HasDerivAt (fun s => ∑ μ : Fin 4, gradOmegaSqD4 (fun ν => x ν + s * v ν) μ * v μ)
      (hessFormD4 x v) 0 := by
  have hDot : ∀ k : Fin 12,
      HasDerivAt (fun s => ∑ μ : Fin 4, (posRoot k μ : ℝ) * (x μ + s * v μ))
        (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) 0 := by
    intro k
    have hTerm : ∀ μ : Fin 4,
        HasDerivAt (fun s : ℝ => (posRoot k μ : ℝ) * (x μ + s * v μ))
          ((posRoot k μ : ℝ) * v μ) 0 := by
      intro μ
      have h1 := ((hasDerivAt_const (0 : ℝ) (x μ)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v μ))).const_mul (posRoot k μ : ℝ)
      refine h1.congr_deriv ?_; ring
    simpa only [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) (fun μ _ => hTerm μ)
  constructor
  · have hTerm : ∀ k : Fin 12,
        HasDerivAt (fun s => 1 - Real.cos (∑ μ : Fin 4, (posRoot k μ : ℝ) * (x μ + s * v μ)))
          (Real.sin (∑ μ : Fin 4, (posRoot k μ : ℝ) * x μ) *
            (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ)) 0 := by
      intro k
      have hCos := (Real.hasDerivAt_cos _).comp (0 : ℝ) (hDot k)
      have hSub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hCos
      refine hSub.congr_deriv ?_
      simp only [zero_mul, add_zero]
      ring
    have hSum := (HasDerivAt.sum (u := Finset.univ) (fun k _ => hTerm k)).const_mul (1 / 6 : ℝ)
    refine hSum.congr_deriv ?_
    unfold gradOmegaSqD4
    rw [Finset.mul_sum]
    calc ∑ k : Fin 12, (1 / 6 : ℝ) * (Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * x ν) *
            ∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ)
        = ∑ k : Fin 12, ∑ μ : Fin 4,
            (1 / 6 : ℝ) * ((posRoot k μ : ℝ) *
              Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * x ν)) * v μ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => by ring
      _ = ∑ μ : Fin 4, ∑ k : Fin 12,
            (1 / 6 : ℝ) * ((posRoot k μ : ℝ) *
              Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * x ν)) * v μ := Finset.sum_comm
      _ = ∑ μ : Fin 4, ((1 / 6 : ℝ) * ∑ k : Fin 12,
            (posRoot k μ : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * x ν)) * v μ := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  · have hMu : ∀ μ : Fin 4,
        HasDerivAt (fun s => gradOmegaSqD4 (fun ν => x ν + s * v ν) μ * v μ)
          (∑ ν : Fin 4, v μ * hessOmegaSqD4 x μ ν * v ν) 0 := by
      intro μ
      have hTerm : ∀ k : Fin 12,
          HasDerivAt (fun s => (posRoot k μ : ℝ) *
              Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * (x ν + s * v ν)))
            ((posRoot k μ : ℝ) * Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) *
              (∑ ν : Fin 4, (posRoot k ν : ℝ) * v ν)) 0 := by
        intro k
        have hSin := ((Real.hasDerivAt_sin _).comp (0 : ℝ) (hDot k)).const_mul (posRoot k μ : ℝ)
        refine hSin.congr_deriv ?_
        simp only [zero_mul, add_zero]
        ring
      have hS := ((HasDerivAt.sum (u := Finset.univ) (fun k _ => hTerm k)).const_mul (1 / 6 : ℝ)).mul_const (v μ)
      refine hS.congr_deriv ?_
      unfold hessOmegaSqD4
      rw [Finset.mul_sum, Finset.sum_mul]
      calc ∑ k : Fin 12, (1 / 6 : ℝ) * ((posRoot k μ : ℝ) *
              Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) *
              ∑ ν : Fin 4, (posRoot k ν : ℝ) * v ν) * v μ
          = ∑ k : Fin 12, ∑ ν : Fin 4,
              v μ * ((1 / 6 : ℝ) * ((posRoot k μ : ℝ) * (posRoot k ν : ℝ) *
                Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ))) * v ν := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => by ring
        _ = ∑ ν : Fin 4, ∑ k : Fin 12,
              v μ * ((1 / 6 : ℝ) * ((posRoot k μ : ℝ) * (posRoot k ν : ℝ) *
                Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ))) * v ν := Finset.sum_comm
        _ = ∑ ν : Fin 4, v μ * ((1 / 6 : ℝ) * ∑ k : Fin 12,
              (posRoot k μ : ℝ) * (posRoot k ν : ℝ) *
                Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ)) * v ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact HasDerivAt.sum (u := Finset.univ) (fun μ _ => hMu μ)

private theorem posRoot_cross_moment4 (x v : Fin 4 → ℝ) :
    (∑ k : Fin 12,
      (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
      (∑ ν : Fin 4, (posRoot k ν : ℝ) * x ν) ^ 2) =
    2 * ((∑ μ : Fin 4, v μ ^ 2) * (∑ ν : Fin 4, x ν ^ 2) +
         2 * (∑ μ : Fin 4, v μ * x μ) ^ 2) := by
  have hM4 : ∀ μ ν ρ σ : Fin 4,
      (∑ k : Fin 12, (posRoot k μ : ℝ) * (posRoot k ν : ℝ) *
        (posRoot k ρ : ℝ) * (posRoot k σ : ℝ)) =
      2 * ((deltaZ μ ν : ℝ) * (deltaZ ρ σ : ℝ) +
           (deltaZ μ ρ : ℝ) * (deltaZ ν σ : ℝ) +
           (deltaZ μ σ : ℝ) * (deltaZ ν ρ : ℝ)) := by
    intro μ ν ρ σ
    have hZ := congrArg (Int.cast : ℤ → ℝ) (posRoot_moment4 μ ν ρ σ)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_ofNat] using hZ
  have hExp : ∀ k : Fin 12,
      (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
      (∑ ν : Fin 4, (posRoot k ν : ℝ) * x ν) ^ 2 =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        v μ * v ν * x ρ * x σ *
          ((posRoot k μ : ℝ) * (posRoot k ν : ℝ) * (posRoot k ρ : ℝ) * (posRoot k σ : ℝ)) := by
    intro k
    simp only [Fin.sum_univ_four]; ring
  simp_rw [hExp]
  have hSwap :
      (∑ k : Fin 12, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        v μ * v ν * x ρ * x σ *
          ((posRoot k μ : ℝ) * (posRoot k ν : ℝ) * (posRoot k ρ : ℝ) * (posRoot k σ : ℝ))) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        v μ * v ν * x ρ * x σ *
          (∑ k : Fin 12, (posRoot k μ : ℝ) * (posRoot k ν : ℝ) *
            (posRoot k ρ : ℝ) * (posRoot k σ : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => (Finset.mul_sum ..).symm
  rw [hSwap]
  simp_rw [hM4]
  simp only [Fin.sum_univ_four, deltaZ]
  norm_num
  ring

private theorem posRoot_quad_moment2 (v : Fin 4 → ℝ) :
    (∑ k : Fin 12, (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2) =
      6 * (∑ μ : Fin 4, v μ ^ 2) := by
  have hM2 : ∀ μ ν : Fin 4,
      (∑ k : Fin 12, (posRoot k μ : ℝ) * (posRoot k ν : ℝ)) = 6 * (deltaZ μ ν : ℝ) := by
    intro μ ν
    have hZ := congrArg (Int.cast : ℤ → ℝ) (posRoot_moment2 μ ν)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] using hZ
  have hExp : ∀ k : Fin 12,
      (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 =
      ∑ μ : Fin 4, ∑ ν : Fin 4, v μ * v ν * ((posRoot k μ : ℝ) * (posRoot k ν : ℝ)) := by
    intro k; simp only [Fin.sum_univ_four]; ring
  simp_rw [hExp]
  rw [Finset.sum_comm]
  have hSwap :
      (∑ μ : Fin 4, ∑ k : Fin 12, ∑ ν : Fin 4,
        v μ * v ν * ((posRoot k μ : ℝ) * (posRoot k ν : ℝ))) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, v μ * v ν *
        (∑ k : Fin 12, (posRoot k μ : ℝ) * (posRoot k ν : ℝ)) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => (Finset.mul_sum ..).symm
  rw [hSwap]
  simp_rw [hM2]
  simp only [Fin.sum_univ_four, deltaZ]
  norm_num
  ring

private theorem hessFormD4_eq_root_sum (x v : Fin 4 → ℝ) :
    hessFormD4 x v =
      (1 / 6 : ℝ) * ∑ k : Fin 12,
        (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
        Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) := by
  unfold hessFormD4 hessOmegaSqD4
  calc ∑ μ : Fin 4, ∑ ν : Fin 4, v μ * ((1 / 6 : ℝ) * ∑ k : Fin 12,
          (posRoot k μ : ℝ) * (posRoot k ν : ℝ) *
            Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ)) * v ν
      = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Fin 12,
          (1 / 6 : ℝ) * (v μ * (posRoot k μ : ℝ)) * (v ν * (posRoot k ν : ℝ)) *
            Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ μ : Fin 4, ∑ k : Fin 12, ∑ ν : Fin 4,
          (1 / 6 : ℝ) * (v μ * (posRoot k μ : ℝ)) * (v ν * (posRoot k ν : ℝ)) *
            Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin 12, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (1 / 6 : ℝ) * (v μ * (posRoot k μ : ℝ)) * (v ν * (posRoot k ν : ℝ)) *
            Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) := Finset.sum_comm
    _ = (1 / 6 : ℝ) * ∑ k : Fin 12,
          (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
          Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Fin.sum_univ_four]
          ring

private theorem hessFormD4_lower_bound (x v : Fin 4 → ℝ) :
    (1 - (∑ μ : Fin 4, x μ ^ 2) / 6) * (∑ μ : Fin 4, v μ ^ 2) -
      (∑ μ : Fin 4, v μ * x μ) ^ 2 / 3 ≤ hessFormD4 x v := by
  rw [hessFormD4_eq_root_sum]
  have hTermLe : ∀ k : Fin 12,
      (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
        (1 - (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) ^ 2 / 2) ≤
      (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
        Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) := by
    intro k
    exact mul_le_mul_of_nonneg_left (cos_ge_one_sub_half_sq _) (sq_nonneg _)
  have hSumLe :
      (1 / 6 : ℝ) * ∑ k : Fin 12,
        (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
          (1 - (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) ^ 2 / 2) ≤
      (1 / 6 : ℝ) * ∑ k : Fin 12,
        (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
          Real.cos (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hTermLe k) (by norm_num)
  have hLHS :
      (1 / 6 : ℝ) * ∑ k : Fin 12,
        (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
          (1 - (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) ^ 2 / 2) =
      (1 - (∑ μ : Fin 4, x μ ^ 2) / 6) * (∑ μ : Fin 4, v μ ^ 2) -
        (∑ μ : Fin 4, v μ * x μ) ^ 2 / 3 := by
    have hSplit :
        (∑ k : Fin 12, (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
          (1 - (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) ^ 2 / 2)) =
        (∑ k : Fin 12, (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2) -
        (1 / 2 : ℝ) * ∑ k : Fin 12,
          (∑ μ : Fin 4, (posRoot k μ : ℝ) * v μ) ^ 2 *
          (∑ ρ : Fin 4, (posRoot k ρ : ℝ) * x ρ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hSplit, posRoot_quad_moment2 v, posRoot_cross_moment4 x v]
    ring
  linarith

/-- Pinch witness wavevector `x_* = (π/2, π/2, 0, 0)` (`|x_*| = π / √2 < √6`). -/
noncomputable def pinchWavevector : Fin 4 → ℝ := fun μ =>
  match μ.val with
  | 0 => Real.pi / 2
  | 1 => Real.pi / 2
  | _ => 0

/-- Transverse unit witness vector `v_* = (1/√2, -1/√2, 0, 0)` (`v_* · x_* = 0`, `|v_*|^2 = 1`). -/
noncomputable def pinchTransverseVec : Fin 4 → ℝ := fun μ =>
  match μ.val with
  | 0 => 1 / Real.sqrt 2
  | 1 => -(1 / Real.sqrt 2)
  | _ => 0

private theorem sum_fin12_eq (f : Fin 12 → ℝ) :
    (∑ k : Fin 12, f k) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
    (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ +
    (f ⟨8, by decide⟩ + (f ⟨9, by decide⟩ + (f ⟨10, by decide⟩ + f ⟨11, by decide⟩)))))))))) = _
  ring

/-- **Headline Theorem 5 (`D_4` Transverse Dispersion Curvature Ball `|x| < √6` vs `ℤ^4` Pinch).**

Scope: Computes the exact first and second directional derivatives of
`ω_{D_4}^2(x) = (1/6) ∑_{r ∈ Φ^+(D_4)} (1 - cos(r · x))` via `HasDerivAt`, proves the exact quartic
cross-moment identity `∑ (r · v)^2 (r · x)^2 = 2 (|v|^2 |x|^2 + 2 (v · x)^2)`, establishes the
global analytic transverse curvature lower bound `v^T H_{D_4}(x) v ≥ (1 - |x|^2 / 6) |v|^2 > 0`
across the entire open ball `|x| < √6`, proves strict enclosure `π / √2 < √6`, and exhibits the
explicit transverse witness `x_* = (π/2, π/2, 0, 0)`, `v_* = (1/√2, -1/√2, 0, 0)` where `ℤ^4`
transverse curvature pinches identically to `0` while `D_4` maintains exact transverse curvature
`1 / 3 > 1 - π^2 / 12 > 17 / 100 > 0`.

Does not prove: Global dispersive decay past the Brillouin-zone boundary van Hove saddles (`|x| ≥ √6`). -/
theorem thm_uclr_d4_transverse_hessian_ball_and_z4_pinch :
    -- (1) Exact first and second directional derivatives of `ω_{D_4}^2`
    (∀ x v : Fin 4 → ℝ,
      HasDerivAt (fun s => omegaSqD4 (fun μ => x μ + s * v μ))
        (∑ μ : Fin 4, gradOmegaSqD4 x μ * v μ) 0 ∧
      HasDerivAt (fun s => ∑ μ : Fin 4, gradOmegaSqD4 (fun ν => x ν + s * v ν) μ * v μ)
        (hessFormD4 x v) 0) ∧
    -- (2) Exact global Hessian lower bound and strict transverse positivity on `|x| < √6`
    (∀ x v : Fin 4 → ℝ,
      (1 - (∑ μ : Fin 4, x μ ^ 2) / 6) * (∑ μ : Fin 4, v μ ^ 2) -
        (∑ μ : Fin 4, v μ * x μ) ^ 2 / 3 ≤ hessFormD4 x v) ∧
    (∀ x v : Fin 4 → ℝ,
      (∑ μ : Fin 4, v μ * x μ) = 0 →
      (∑ μ : Fin 4, x μ ^ 2) < 6 →
      0 < (∑ μ : Fin 4, v μ ^ 2) →
      (1 - (∑ μ : Fin 4, x μ ^ 2) / 6) * (∑ μ : Fin 4, v μ ^ 2) ≤ hessFormD4 x v ∧
      0 < hessFormD4 x v) ∧
    -- (3) Strict ball enclosure `π / √2 < √6` and `ℤ^4` transverse pinch vs `D_4` positivity
    (Real.pi / Real.sqrt 2 < Real.sqrt 6 ∧
     (∑ μ : Fin 4, pinchTransverseVec μ * pinchWavevector μ) = 0 ∧
     (∑ μ : Fin 4, pinchTransverseVec μ ^ 2) = 1 ∧
     (∑ μ : Fin 4, pinchWavevector μ ^ 2) = Real.pi ^ 2 / 2 ∧
     hessFormZ4 pinchWavevector pinchTransverseVec = 0 ∧
     hessFormD4 pinchWavevector pinchTransverseVec = 1 / 3 ∧
     (17 / 100 : ℝ) < 1 - Real.pi ^ 2 / 12) := by
  refine ⟨hasDerivAt_omegaSqD4_dir, hessFormD4_lower_bound, ?_, ?_⟩
  · intro x v hPerp hx hv
    have hB := hessFormD4_lower_bound x v
    rw [hPerp] at hB
    have hSimp : (1 - (∑ μ : Fin 4, x μ ^ 2) / 6) * (∑ μ : Fin 4, v μ ^ 2) ≤ hessFormD4 x v := by
      linarith
    have hPos : 0 < (1 - (∑ μ : Fin 4, x μ ^ 2) / 6) * (∑ μ : Fin 4, v μ ^ 2) :=
      mul_pos (by linarith) hv
    exact ⟨hSimp, lt_of_lt_of_le hPos hSimp⟩
  · have hSqrt2Sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hSqrt2Pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hPiLt : Real.pi < 3.15 := Real.pi_lt_d2
    have hPiSqLt : Real.pi ^ 2 < 9.93 := by nlinarith [Real.pi_pos]
    have hEncl : Real.pi / Real.sqrt 2 < Real.sqrt 6 := by
      have hSq : (Real.pi / Real.sqrt 2) ^ 2 < 6 := by
        rw [div_pow, hSqrt2Sq]; linarith
      have hLt := Real.sqrt_lt_sqrt (sq_nonneg _) hSq
      rwa [Real.sqrt_sq (by positivity)] at hLt
    have hPerp : (∑ μ : Fin 4, pinchTransverseVec μ * pinchWavevector μ) = 0 := by
      simp only [Fin.sum_univ_four, pinchTransverseVec, pinchWavevector,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    have hVNorm : (∑ μ : Fin 4, pinchTransverseVec μ ^ 2) = 1 := by
      simp only [Fin.sum_univ_four, pinchTransverseVec, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [neg_sq, div_pow, one_pow, hSqrt2Sq]
      norm_num
    have hXNorm : (∑ μ : Fin 4, pinchWavevector μ ^ 2) = Real.pi ^ 2 / 2 := by
      simp only [Fin.sum_univ_four, pinchWavevector, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    have hZ4Zero : hessFormZ4 pinchWavevector pinchTransverseVec = 0 := by
      unfold hessFormZ4
      simp only [Fin.sum_univ_four, pinchWavevector, pinchTransverseVec,
        Fin.val_zero, Fin.val_one, Fin.val_two, Real.cos_pi_div_two]
      ring
    have hD4Third : hessFormD4 pinchWavevector pinchTransverseVec = 1 / 3 := by
      rw [hessFormD4_eq_root_sum, sum_fin12_eq]
      simp only [Fin.sum_univ_four, posRoot, pinchWavevector, pinchTransverseVec,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      have hInvSq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, hSqrt2Sq]; norm_num
      ring_nf
      rw [hInvSq]
      norm_num
    exact ⟨hEncl, hPerp, hVNorm, hXNorm, hZ4Zero, hD4Third, by linarith⟩

/-! ## Section 6: Gauge-Curvature Perturbation Stability & Strong `π`-Flux Flat-Band Breakdown -/

/-- Exact 3-band Peierls-substituted rhombic diamond Bloch Hamiltonian `H_Φ(k)` embedded inside
    `D_4` (`Φ = π` gives exact Aharonov-Bohm flat bands `E(k) ∈ {-2, 0, +2}`; `Φ = 0` is dispersive). -/
noncomputable def diamondPeierlsHam (k : ℝ) (piFlux : Bool) : Matrix (Fin 3) (Fin 3) ℂ :=
  let ePos : ℂ := Complex.exp (Complex.I * (k : ℂ))
  let eNeg : ℂ := Complex.exp (-(Complex.I * (k : ℂ)))
  let sgn : ℂ := if piFlux then -1 else 1
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 1 + eNeg
    | 0, 2 => 1 + sgn * eNeg
    | 1, 0 => 1 + ePos
    | 2, 0 => 1 + sgn * ePos
    | _, _ => 0

private theorem exp_mul_exp_neg_one (z : ℂ) : Complex.exp z * Complex.exp (-z) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem diamondPeierls_piFlux_flat (k : ℝ) :
    (diamondPeierlsHam k true)ᴴ = diamondPeierlsHam k true ∧
    (diamondPeierlsHam k true) ^ 3 = (4 : ℂ) • diamondPeierlsHam k true := by
  have hConjPos : star (Complex.exp (Complex.I * (k : ℂ))) = Complex.exp (-(Complex.I * (k : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  have hConjNeg : star (Complex.exp (-(Complex.I * (k : ℂ)))) = Complex.exp (Complex.I * (k : ℂ)) := by
    rw [← hConjPos, star_star]
  have hProd : Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ))) = 1 :=
    exp_mul_exp_neg_one _
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diamondPeierlsHam, Matrix.conjTranspose_apply, hConjPos, hConjNeg]
  · rw [pow_succ, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        diamondPeierlsHam, ↓reduceIte, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      ring_nf
    · linear_combination 2 * (1 + Complex.exp (-(Complex.I * ↑k))) * hProd
    · linear_combination 2 * (1 - Complex.exp (-(Complex.I * ↑k))) * hProd
    · linear_combination 2 * (1 + Complex.exp (Complex.I * ↑k)) * hProd
    · linear_combination 2 * (1 - Complex.exp (Complex.I * ↑k)) * hProd

private theorem diamondPeierls_zeroFlux_dispersive (k : ℝ) :
    ((diamondPeierlsHam k false) * (diamondPeierlsHam k false)) 0 0 =
      ((4 + 4 * Real.cos k : ℝ) : ℂ) := by
  have hProd : Complex.exp (-(Complex.I * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ)) = 1 := by
    rw [mul_comm]; exact exp_mul_exp_neg_one _
  have hCos : Complex.exp (Complex.I * (k : ℂ)) + Complex.exp (-(Complex.I * (k : ℂ))) =
      2 * Complex.cos (k : ℂ) := by
    rw [Complex.cos]
    have hMul : (k : ℂ) * Complex.I = Complex.I * (k : ℂ) := mul_comm _ _
    have hNeg : -(k : ℂ) * Complex.I = -(Complex.I * (k : ℂ)) := by ring
    rw [hMul, hNeg]
    ring
  simp only [Matrix.mul_apply, Fin.sum_univ_three, diamondPeierlsHam, Bool.false_eq_true,
    ↓reduceIte, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  linear_combination 2 * hProd + 2 * hCos

/-- **Headline Theorem 6 (Conditional Gauge-Curvature Coercivity Stability & Strong `π`-Flux Breakdown).**

Scope: Parts (1)--(2) prove a conditional coercivity-stability lemma: given ANY Hermitian discrete
commutator form `C_0` obeying `Re ⟨ψ, C_0 ψ⟩ ≥ c_0 ‖ψ‖_2^2` (`c_0 > 0`, instantiated on the transverse
`D_4` ball `|x| < √6` with `c_0(x) = 1 - |x|^2 / 6 > 0`) and an external uniform-in-`a` magnetic
commutator perturbation bound `|Re ⟨ψ, C_F ψ⟩| ≤ κ_F ε_F ‖ψ‖_2^2`, strict positivity
`Re ⟨ψ, (C_0 + C_F) ψ⟩ ≥ (c_0 - κ_F ε_F) ‖ψ‖_2^2 > 0` survives for all curvatures `ε_F < c_0 / κ_F`.
Part (3) unconditionally contrasts this against strong `π`-flux (`ε_F = O(1)`) on the `D_4` rhombic
diamond where `H_π(k)^3 = 4 H_π(k)` collapses all bands to exact `k`-independent flat levels
`{-2, 0, +2}` (zero dispersion) whereas `Φ = 0` exhibits dispersive squared energy `4 + 4 cos k`
(`8` at `k = 0` vs `0` at `k = π`).

Does not prove: Construction of a uniform-in-`a` magnetic commutator operator bound
`‖i [H_A - H_0, A]‖ ≤ κ_F ‖F‖` on the full 4D lattice, or global dispersive estimates at strong
non-Abelian flux `ε_F ≥ c_0 / κ_F` where Landau-level flattening and Aharonov-Bohm caging genuinely
obstruct uniform free local smoothing. -/
theorem thm_uclr_gauge_curvature_stability_and_strong_flux_breakdown :
    -- (1) General Hermitian commutator stability under bounded gauge-curvature perturbation
    (∀ (d : ℕ) (C0 CF : Matrix (Fin d) (Fin d) ℂ) (c0 κF εF : ℝ),
      0 ≤ κF → 0 ≤ εF → κF * εF < c0 →
      (∀ ψ : Fin d → ℂ, c0 * normSqC ψ ≤ (innerC ψ (C0 *ᵥ ψ)).re) →
      (∀ ψ : Fin d → ℂ, |(innerC ψ (CF *ᵥ ψ)).re| ≤ κF * εF * normSqC ψ) →
      ∀ ψ : Fin d → ℂ, 0 < normSqC ψ →
        (c0 - κF * εF) * normSqC ψ ≤ (innerC ψ ((C0 + CF) *ᵥ ψ)).re ∧
        0 < (innerC ψ ((C0 + CF) *ᵥ ψ)).re) ∧
    -- (2) Instantiation on the transverse `D_4` ball `|x| < √6`
    (∀ (x v : Fin 4 → ℝ) (κF εF : ℝ),
      (∑ μ : Fin 4, v μ * x μ) = 0 →
      (∑ μ : Fin 4, x μ ^ 2) < 6 →
      (∑ μ : Fin 4, v μ ^ 2) = 1 →
      0 < κF → 0 ≤ εF → εF < (1 - (∑ μ : Fin 4, x μ ^ 2) / 6) / κF →
      ∀ δF : ℝ, |δF| ≤ κF * εF →
        0 < (1 - (∑ μ : Fin 4, x μ ^ 2) / 6) - κF * εF ∧
        (1 - (∑ μ : Fin 4, x μ ^ 2) / 6) - κF * εF ≤ hessFormD4 x v + δF) ∧
    -- (3) Strong `π`-flux non-perturbative flat-band breakdown vs `Φ = 0` dispersion
    (∀ k : ℝ,
      (diamondPeierlsHam k true)ᴴ = diamondPeierlsHam k true ∧
      (diamondPeierlsHam k true) ^ 3 = (4 : ℂ) • diamondPeierlsHam k true ∧
      ((diamondPeierlsHam k false) * (diamondPeierlsHam k false)) 0 0 =
        ((4 + 4 * Real.cos k : ℝ) : ℂ)) ∧
    (((diamondPeierlsHam 0 false) * (diamondPeierlsHam 0 false)) 0 0 = (8 : ℂ) ∧
     ((diamondPeierlsHam Real.pi false) * (diamondPeierlsHam Real.pi false)) 0 0 = (0 : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d C0 CF c0 κF εF _ _ hGap hC0 hCF ψ hψ
    have hAdd : innerC ψ ((C0 + CF) *ᵥ ψ) = innerC ψ (C0 *ᵥ ψ) + innerC ψ (CF *ᵥ ψ) := by
      unfold innerC
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.add_mulVec, Pi.add_apply]; ring
    have hRe : (innerC ψ ((C0 + CF) *ᵥ ψ)).re =
        (innerC ψ (C0 *ᵥ ψ)).re + (innerC ψ (CF *ᵥ ψ)).re := by
      rw [hAdd, Complex.add_re]
    have hLo : -(κF * εF * normSqC ψ) ≤ (innerC ψ (CF *ᵥ ψ)).re :=
      (abs_le.mp (hCF ψ)).1
    have h0 := hC0 ψ
    have hBound : (c0 - κF * εF) * normSqC ψ ≤ (innerC ψ ((C0 + CF) *ᵥ ψ)).re := by
      linarith
    have hPos : 0 < (c0 - κF * εF) * normSqC ψ := mul_pos (by linarith) hψ
    exact ⟨hBound, lt_of_lt_of_le hPos hBound⟩
  · intro x v κF εF hPerp hx hv hκ _ hε δF hδF
    have hProd : κF * εF < 1 - (∑ μ : Fin 4, x μ ^ 2) / 6 := by
      have h1 := (lt_div_iff₀ hκ).mp hε
      linarith
    have hD4 := hessFormD4_lower_bound x v
    rw [hPerp, hv] at hD4
    have hδLo : -(κF * εF) ≤ δF := (abs_le.mp hδF).1
    exact ⟨by linarith, by linarith⟩
  · intro k
    have ⟨hH, hCube⟩ := diamondPeierls_piFlux_flat k
    exact ⟨hH, hCube, diamondPeierls_zeroFlux_dispersive k⟩
  · constructor
    · rw [diamondPeierls_zeroFlux_dispersive 0, Real.cos_zero]; norm_num
    · rw [diamondPeierls_zeroFlux_dispersive Real.pi, Real.cos_pi]; norm_num

end D4UnitaryClocksAndLorentzRG
end Work
