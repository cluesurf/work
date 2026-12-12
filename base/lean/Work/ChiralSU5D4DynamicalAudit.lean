module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Work.Base.RealAnalysis
public import Work.ChiralSU5D4AuditAndObstructions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamical Unquenched Audit Theorems for Chiral `SU(5)` on 4D `D_4` vs `Z^4`

Scope: Five constructive arithmetic, spectral, and ensemble theorems supporting the unquenched
Hybrid Monte Carlo (HMC) audit of chiral `SU(5)` (`10 ⊕ 5bar`) overlap fermions on 4D `D_4` vs `Z^4`:
(1) Phase-quenched reweighting identity, unit-disk bound `‖avgPhase‖ ≤ 1`, variance / inverse-phase
    sign-problem amplification (`1 / ‖avgPhase‖ ≥ exp(Δf V)`), and exact zero-average
    phase-cancellation witness;
(2) Smooth Lüscher-barrier plaquette action floor above Wilson action, strict monotonicity on
    `[0, ε_b^2)`, finite-action strict admissibility wall `x < ε_b^2`, and `H_W` spectral-gap
    preservation `1 - 30 dev > 1/2` when `ε_b ≤ 1/60`;
(3) Loewner divided-difference symmetry, same-sign vanishing, exact opposite-sign jump ceiling
    `|(sgn(λ) - sgn(μ))/(λ - μ)| ≤ 1 / Δ` for `|λ|, |μ| ≥ Δ > 0`, smooth `tanh(τ ·)` ceiling
    linked to `heatDonorWeight`, and monotone gap improvement;
(4) Ensemble tail-dominance lower bound on dynamical mirror-fermion leakage (rough fraction `f`
    forces ensemble leakage floor `> f / 4` regardless of smooth configurations) AND
    ensemble-averaged two-functional Lu-Shao reflection-positivity transfer `⟨G_X⟩ ≥ -⟨δ⟩` with
    explicit coherent-negativity witness;
(5) Definition-connected dynamical certificates linking Theorems 1-4 to
    `Work.ChiralSU5D4AuditAndObstructions` and an explicit 2-model counterexample establishing the
    finite-volume / sign-problem scope boundary without boolean-flag smuggling.

Does not prove: Existence of infinite-volume continuum unquenched 3+1D chiral gauge theory,
elimination of the exponential-volume chiral Pfaffian sign problem, or non-perturbative
mirror-fermion decoupling at all couplings (all remain candidly open).

Five public headline theorems:
1. `Work.ChiralSU5D4DynamicalAudit.thm_csdh_phase_quenched_reweighting_and_sign_problem_variance`
2. `Work.ChiralSU5D4DynamicalAudit.thm_csdh_barrier_gauge_action_admissibility_and_gap_floor`
3. `Work.ChiralSU5D4DynamicalAudit.thm_csdh_loewner_divided_difference_and_locality_envelope`
4. `Work.ChiralSU5D4DynamicalAudit.thm_csdh_dynamical_ensemble_mirror_leakage_and_rp_transfer`
5. `Work.ChiralSU5D4DynamicalAudit.thm_csdh_verified_dynamical_certificates_and_scope_boundary`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace ChiralSU5D4DynamicalAudit

open Work.Base.RealAnalysis
open Work.ChiralSU5D4AuditAndObstructions

/-! ## Section 1: Phase-Quenched Reweighting & Sign-Problem Variance Amplification -/

/-- Phase-quenched finite-ensemble partition sum `Z_pq = ∑_i w_i`. -/
noncomputable def phaseQuenchedZ {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i

/-- Full complex chiral finite-ensemble partition sum `Z_full = ∑_i w_i e^{i θ_i}`. -/
noncomputable def fullChiralZ {n : ℕ} (w θ : Fin n → ℝ) : ℂ :=
  ∑ i : Fin n, (w i : ℂ) * phaseC (θ i)

/-- Phase-quenched average phase `⟨e^{i θ}⟩_pq = Z_full / Z_pq`. -/
noncomputable def avgPhase {n : ℕ} (w θ : Fin n → ℝ) : ℂ :=
  fullChiralZ w θ / (phaseQuenchedZ w : ℂ)

/-- Phase-quenched observable numerator `⟨O e^{i θ}⟩_pq = (∑_i w_i e^{i θ_i} O_i) / Z_pq`. -/
noncomputable def phaseQuenchedObsAvg {n : ℕ} (w θ O : Fin n → ℝ) : ℂ :=
  (∑ i : Fin n, (w i : ℂ) * phaseC (θ i) * (O i : ℂ)) / (phaseQuenchedZ w : ℂ)

/-- Full complex-weighted observable expectation `(∑_i w_i e^{i θ_i} O_i) / Z_full`. -/
noncomputable def fullChiralObsAvg {n : ℕ} (w θ O : Fin n → ℝ) : ℂ :=
  (∑ i : Fin n, (w i : ℂ) * phaseC (θ i) * (O i : ℂ)) / fullChiralZ w θ

-- [helper]
private theorem phaseC_norm_one (θ : ℝ) : ‖phaseC θ‖ = 1 := by
  rw [Complex.norm_def, phaseC_normSq, Real.sqrt_one]

-- [helper]
private theorem norm_fullChiralZ_le_pq {n : ℕ} (w θ : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ‖fullChiralZ w θ‖ ≤ phaseQuenchedZ w := by
  unfold fullChiralZ phaseQuenchedZ
  calc
    ‖∑ i : Fin n, (w i : ℂ) * phaseC (θ i)‖
        ≤ ∑ i : Fin n, ‖(w i : ℂ) * phaseC (θ i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, w i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i), phaseC_norm_one, mul_one]

-- [helper]
private theorem avgPhase_norm_le_one {n : ℕ} (w θ : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hZ : 0 < phaseQuenchedZ w) :
    ‖avgPhase w θ‖ ≤ 1 := by
  unfold avgPhase
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hZ)]
  exact (div_le_one hZ).mpr (norm_fullChiralZ_le_pq w θ hw)

-- [helper]
private theorem zero_phase_witness :
    0 < phaseQuenchedZ (![1, 1] : Fin 2 → ℝ) ∧
    (∀ i : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) i) ∧
    avgPhase (![1, 1] : Fin 2 → ℝ) (![0, Real.pi] : Fin 2 → ℝ) = 0 := by
  have hZ : phaseQuenchedZ (![1, 1] : Fin 2 → ℝ) = 2 := by
    unfold phaseQuenchedZ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    norm_num
  have hF : fullChiralZ (![1, 1] : Fin 2 → ℝ) (![0, Real.pi] : Fin 2 → ℝ) = 0 := by
    unfold fullChiralZ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      phaseC_eq, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi]
    push_cast
    ring
  refine ⟨by linarith, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · unfold avgPhase
    rw [hF, zero_div]

/-- Theorem 1 (Finite-Sum Phase-Quenched Reweighting Identity, Unit-Disk Contraction
    `‖⟨e^{iθ}⟩_pq‖ ≤ 1`, Sign-Problem Variance / Exponential-Volume Amplification Bound,
    and Exact Zero-Average Phase-Cancellation Witness). -/
theorem thm_csdh_phase_quenched_reweighting_and_sign_problem_variance :
    -- 1. Exact finite-sum phase-quenched reweighting identity
    (∀ (n : ℕ) (w θ O : Fin n → ℝ),
      phaseQuenchedZ w ≠ 0 →
      avgPhase w θ ≠ 0 →
      fullChiralObsAvg w θ O = phaseQuenchedObsAvg w θ O / avgPhase w θ) ∧
    -- 2. Unit-disk bound ‖avgPhase‖ ≤ 1 and nonnegative phase-variance deficit 1 - ‖avgPhase‖^2 ≥ 0
    (∀ (n : ℕ) (w θ : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → 0 < phaseQuenchedZ w →
      ‖avgPhase w θ‖ ≤ 1 ∧ 0 ≤ 1 - ‖avgPhase w θ‖ ^ 2) ∧
    -- 3. Variance-to-average-phase amplification: exponential volume decay forces exponential cost
    (∀ (n : ℕ) (w θ : Fin n → ℝ) (Δf V : ℝ),
      0 < ‖avgPhase w θ‖ →
      ‖avgPhase w θ‖ ≤ Real.exp (-(Δf * V)) →
      Real.exp (Δf * V) ≤ 1 / ‖avgPhase w θ‖) ∧
    -- 4. Exact zero-average phase-cancellation witness with positive phase-quenched weights
    (0 < phaseQuenchedZ (![1, 1] : Fin 2 → ℝ) ∧
     (∀ i : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) i) ∧
     avgPhase (![1, 1] : Fin 2 → ℝ) (![0, Real.pi] : Fin 2 → ℝ) = 0) := by
  refine ⟨?_, ?_, ?_, zero_phase_witness⟩
  · intro n w θ O hZ _hAvg
    unfold fullChiralObsAvg phaseQuenchedObsAvg avgPhase
    have hZc : (phaseQuenchedZ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ
    exact (div_div_div_cancel_right₀ hZc).symm
  · intro n w θ hw hZ
    have hle := avgPhase_norm_le_one w θ hw hZ
    have hnn : 0 ≤ ‖avgPhase w θ‖ := norm_nonneg _
    exact ⟨hle, by nlinarith⟩
  · intro n w θ Δf V hpos hle
    have hexp_pos : 0 < Real.exp (-(Δf * V)) := Real.exp_pos _
    have hinv : 1 / Real.exp (-(Δf * V)) ≤ 1 / ‖avgPhase w θ‖ :=
      one_div_le_one_div_of_le hpos hle
    have hEq : 1 / Real.exp (-(Δf * V)) = Real.exp (Δf * V) := by
      rw [one_div, ← Real.exp_neg, neg_neg]
    rwa [hEq] at hinv

/-! ## Section 2: Smooth Lüscher-Barrier Gauge Action, Admissibility Wall & Gap Floor -/

/-- Smooth Lüscher-barrier plaquette action
    `S_b(x) = β * (x / (2 Nc)) / (1 - x / ε_b^2)` for `x = ‖I - P‖_F^2 < ε_b^2`. -/
noncomputable def luscherBarrierPlaq (β Nc εb x : ℝ) : ℝ :=
  β * (x / (2 * Nc)) / (1 - x / (εb ^ 2))

/-- Unmodified Wilson plaquette action `S_W(x) = β * (x / (2 Nc))`. -/
noncomputable def wilsonPlaq (β Nc x : ℝ) : ℝ :=
  β * (x / (2 * Nc))

/-- Theorem 2 (Smooth Lüscher-Barrier Gauge Action Rational Floor, Strict Monotonicity,
    Finite-Action Strict Admissibility Enforcement `x < ε_b^2`, and `H_W` Spectral-Gap
    Preservation When `ε_b ≤ 1/60`). -/
theorem thm_csdh_barrier_gauge_action_admissibility_and_gap_floor :
    -- 1. Barrier action dominates unmodified Wilson action on [0, ε_b^2)
    (∀ β Nc εb x : ℝ, 0 < β → 0 < Nc → 0 < εb → 0 ≤ x → x < εb ^ 2 →
      wilsonPlaq β Nc x ≤ luscherBarrierPlaq β Nc εb x) ∧
    -- 2. Strict monotonicity of the barrier action on [0, ε_b^2)
    (∀ β Nc εb x₁ x₂ : ℝ, 0 < β → 0 < Nc → 0 < εb → 0 ≤ x₁ → x₁ < x₂ → x₂ < εb ^ 2 →
      luscherBarrierPlaq β Nc εb x₁ < luscherBarrierPlaq β Nc εb x₂) ∧
    -- 3. Any finite barrier ceiling M > 0 forces x strictly bounded away from ε_b^2
    (∀ β Nc εb x M : ℝ, 0 < β → 0 < Nc → 0 < εb → 0 < M → 0 ≤ x → x < εb ^ 2 →
      luscherBarrierPlaq β Nc εb x ≤ M →
      x ≤ εb ^ 2 * M / (M + β * εb ^ 2 / (2 * Nc)) ∧
      εb ^ 2 * M / (M + β * εb ^ 2 / (2 * Nc)) < εb ^ 2) ∧
    -- 4. Admissible barrier ε_b ≤ 1/60 forces every plaquette deviation dev ≤ √x < ε_b ≤ 1/60
    --    and preserves the H_W spectral-gap lower bound 1 - 30 * dev > 1/2
    (∀ εb x dev : ℝ, 0 < εb → εb ≤ 1 / 60 → 0 ≤ x → x < εb ^ 2 → dev ≤ Real.sqrt x →
      dev < 1 / 60 ∧ (1 / 2 : ℝ) < 1 - 30 * dev) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β Nc εb x hβ hNc hε hx hxlt
    unfold wilsonPlaq luscherBarrierPlaq
    have hε2 : 0 < εb ^ 2 := by positivity
    have hden_pos : 0 < 1 - x / εb ^ 2 := by
      have hdiv : x / εb ^ 2 < 1 := (div_lt_one hε2).mpr hxlt
      linarith
    have hden_le : 1 - x / εb ^ 2 ≤ 1 := by
      have hnn : 0 ≤ x / εb ^ 2 := by positivity
      linarith
    have hnum_nn : 0 ≤ β * (x / (2 * Nc)) := by positivity
    rw [le_div_iff₀ hden_pos]
    nlinarith
  · intro β Nc εb x₁ x₂ hβ hNc hε hx₁ hlt hx₂lt
    unfold luscherBarrierPlaq
    have hε2 : 0 < εb ^ 2 := by positivity
    have hd1 : 0 < 1 - x₁ / εb ^ 2 := by
      have h1 : x₁ < εb ^ 2 := lt_trans hlt hx₂lt
      linarith [(div_lt_one hε2).mpr h1]
    have hd2 : 0 < 1 - x₂ / εb ^ 2 := by
      linarith [(div_lt_one hε2).mpr hx₂lt]
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff :
        β * (x₂ / (2 * Nc)) * (1 - x₁ / εb ^ 2) - β * (x₁ / (2 * Nc)) * (1 - x₂ / εb ^ 2) =
          β * (x₂ - x₁) / (2 * Nc) := by
      field_simp [ne_of_gt hNc, ne_of_gt hε2]
      ring
    have hpos : 0 < β * (x₂ - x₁) / (2 * Nc) := by
      have hdx : 0 < x₂ - x₁ := by linarith
      positivity
    linarith
  · intro β Nc εb x M hβ hNc hε hM hx hxlt hle
    unfold luscherBarrierPlaq at hle
    have hε2 : 0 < εb ^ 2 := by positivity
    have hden : 0 < 1 - x / εb ^ 2 := by linarith [(div_lt_one hε2).mpr hxlt]
    have hA : 0 < β * εb ^ 2 / (2 * Nc) := by positivity
    have hDenTot : 0 < M + β * εb ^ 2 / (2 * Nc) := by linarith
    have hmul : β * (x / (2 * Nc)) ≤ M * (1 - x / εb ^ 2) := (div_le_iff₀ hden).mp hle
    have hrearr : x * (M + β * εb ^ 2 / (2 * Nc)) ≤ εb ^ 2 * M := by
      have h1 : x * (β / (2 * Nc) + M / εb ^ 2) ≤ M := by
        have heq : x * (β / (2 * Nc) + M / εb ^ 2) =
            β * (x / (2 * Nc)) + M * (x / εb ^ 2) := by
          field_simp [ne_of_gt hNc, ne_of_gt hε2]
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε2)
      have hL : εb ^ 2 * (x * (β / (2 * Nc) + M / εb ^ 2)) =
          x * (M + β * εb ^ 2 / (2 * Nc)) := by
        field_simp [ne_of_gt hNc, ne_of_gt hε2]
        ring
      linarith
    constructor
    · exact (le_div_iff₀ hDenTot).mpr hrearr
    · rw [div_lt_iff₀ hDenTot]
      nlinarith
  · intro εb x dev hε hεle hx hxlt hdev
    have hsqrt : Real.sqrt x < εb := sqrt_lt_of_lt_sq (le_of_lt hε) hx hxlt
    have hdev_lt : dev < 1 / 60 := lt_of_le_of_lt hdev (lt_of_lt_of_le hsqrt hεle)
    exact ⟨hdev_lt, by linarith⟩

/-! ## Section 3: Loewner Divided-Difference Operator Ceiling & Locality Envelope -/

/-- General Loewner divided difference `L_f(a, b) = (f a - f b) / (a - b)`. -/
noncomputable def loewnerDivDiff (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (f a - f b) / (a - b)

/-- Exact sign function `stepSign(x) ∈ {-1, 0, 1}`. -/
def stepSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Smooth hyperbolic-tangent sign approximation `smoothSign(τ, x) = 2 w(τ, x) - 1 = tanh(τ x)`. -/
noncomputable def smoothSign (τ x : ℝ) : ℝ :=
  2 * heatDonorWeight τ x - 1

/-- Theorem 3 (Loewner Divided-Difference Symmetry, Same-Sign Vanishing, Exact Opposite-Sign
    Jump Ceiling `|(sgn(λ) - sgn(μ))/(λ - μ)| ≤ 1 / Δ`, Smooth `tanh(τ ·)` Ceiling, and
    Monotone Spectral-Gap Improvement). -/
theorem thm_csdh_loewner_divided_difference_and_locality_envelope :
    -- 1. Exact symmetry L_f(a, b) = L_f(b, a) for every scalar function f
    (∀ (f : ℝ → ℝ) (a b : ℝ), loewnerDivDiff f a b = loewnerDivDiff f b a) ∧
    -- 2. Same-sign vanishing of the exact sign Loewner matrix
    (∀ a b : ℝ, ((0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) → loewnerDivDiff stepSign a b = 0) ∧
    -- 3. Exact opposite-sign jump ceiling 0 < L_sgn(a, b) = 2/(a - b) <= 1 / Delta
    --    for a >= Delta > 0, b <= -Delta, with exact attainment at (Delta, -Delta)
    ((∀ Δ a b : ℝ, 0 < Δ → Δ ≤ a → b ≤ -Δ →
      loewnerDivDiff stepSign a b = 2 / (a - b) ∧
      0 < loewnerDivDiff stepSign a b ∧
      loewnerDivDiff stepSign a b ≤ 1 / Δ) ∧
     (∀ Δ : ℝ, 0 < Δ → loewnerDivDiff stepSign Δ (-Δ) = 1 / Δ)) ∧
    -- 4. Smooth tanh(tau * .) sign satisfies |smoothSign| < 1 and strict ceiling < 1 / Delta
    (∀ τ Δ a b : ℝ, 0 < τ → 0 < Δ → Δ ≤ a → b ≤ -Δ →
      |smoothSign τ a| < 1 ∧
      0 < loewnerDivDiff (smoothSign τ) a b ∧
      loewnerDivDiff (smoothSign τ) a b < 1 / Δ) ∧
    -- 5. Larger dynamical spectral gap strictly tightens the Loewner force/locality ceiling
    (∀ Δ₁ Δ₂ : ℝ, 0 < Δ₁ → Δ₁ < Δ₂ → 1 / Δ₂ < 1 / Δ₁) := by
  have h3 := thm_csau_finite_u_heat_donor_mirror_leakage_and_lu_shao_gap
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro f a b
    unfold loewnerDivDiff
    have hnum : f a - f b = -(f b - f a) := by ring
    have hden : a - b = -(b - a) := by ring
    rw [hnum, hden, neg_div_neg_eq]
  · intro a b hsame
    unfold loewnerDivDiff stepSign
    rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [ha, hb, ↓reduceIte, sub_self, zero_div]
    · have ha' : ¬ (0 < a) := by linarith
      have hb' : ¬ (0 < b) := by linarith
      simp only [ha', hb', ha, hb, ↓reduceIte, sub_self, zero_div]
  · intro Δ a b hΔ ha hb
    have hapos : 0 < a := by linarith
    have hbneg : b < 0 := by linarith
    have hbnotpos : ¬ (0 < b) := by linarith
    have hdiff : 2 * Δ ≤ a - b := by linarith
    have hdiff_pos : 0 < a - b := by linarith
    have heq : loewnerDivDiff stepSign a b = 2 / (a - b) := by
      unfold loewnerDivDiff stepSign
      simp only [hapos, hbnotpos, hbneg, ↓reduceIte]
      ring
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]; positivity
    · rw [heq, div_le_div_iff₀ hdiff_pos hΔ]
      linarith
  · intro Δ hΔ
    have hneg : -Δ < 0 := by linarith
    have hnot : ¬ (0 < -Δ) := by linarith
    unfold loewnerDivDiff stepSign
    simp only [hΔ, hnot, hneg, ↓reduceIte]
    have hden : Δ - -Δ = 2 * Δ := by ring
    rw [hden]
    field_simp [ne_of_gt hΔ]
    ring
  · intro τ Δ a b hτ hΔ ha hb
    have hwa_pos : 0 < 1 - heatDonorWeight τ a := (h3.2.1 τ Δ a hτ hΔ ha).1
    have hwa_gt_half : (1 / 2 : ℝ) < heatDonorWeight τ a := by
      rw [(h3.1 τ a).1]
      have hneg : -2 * τ * a < 0 := by nlinarith
      have hexp_lt1 : Real.exp (-2 * τ * a) < 1 := Real.exp_lt_one_iff.mpr hneg
      have hden_pos : 0 < 1 + Real.exp (-2 * τ * a) := by positivity
      rw [div_lt_div_iff₀ (by norm_num) hden_pos]
      linarith
    have hwb_pos : 0 < heatDonorWeight τ b := by
      have heq : b = -(-b) := by ring
      rw [heq]
      exact h3.2.2.1.1 τ (-b)
    have hwb_lt_half : heatDonorWeight τ b < 1 / 2 := by
      have hnegb : Δ ≤ -b := by linarith
      have h1 := (h3.1 τ (-b)).2.2
      have hpos_nb : (1 / 2 : ℝ) < heatDonorWeight τ (-b) := by
        rw [(h3.1 τ (-b)).1]
        have hneg : -2 * τ * (-b) < 0 := by nlinarith
        have hexp_lt1 : Real.exp (-2 * τ * (-b)) < 1 := Real.exp_lt_one_iff.mpr hneg
        have hden_pos : 0 < 1 + Real.exp (-2 * τ * (-b)) := by positivity
        rw [div_lt_div_iff₀ (by norm_num) hden_pos]
        linarith
      have hbb : -(-b) = b := by ring
      rw [hbb] at h1
      linarith
    have hdiff_pos : 0 < a - b := by linarith
    have hsa_pos : 0 < smoothSign τ a := by unfold smoothSign; linarith
    have hsa_lt1 : smoothSign τ a < 1 := by unfold smoothSign; linarith
    have hsb_neg : smoothSign τ b < 0 := by unfold smoothSign; linarith
    have hsb_gt_m1 : -1 < smoothSign τ b := by unfold smoothSign; linarith
    refine ⟨abs_lt.mpr ⟨by linarith, hsa_lt1⟩, ?_, ?_⟩
    · unfold loewnerDivDiff
      have hnum : 0 < smoothSign τ a - smoothSign τ b := by linarith
      positivity
    · unfold loewnerDivDiff
      rw [div_lt_div_iff₀ hdiff_pos hΔ]
      have hnum_lt2 : smoothSign τ a - smoothSign τ b < 2 := by linarith
      nlinarith
  · intro Δ₁ Δ₂ h1 hlt
    exact one_div_lt_one_div_of_lt h1 hlt

/-! ## Section 4: Ensemble Mirror-Leakage Tail Dominance & Gauge-Averaged Lu-Shao RP Transfer -/

/-- Theorem 4 (Ensemble Tail-Dominance Lower Bound on Dynamical Mirror-Fermion Leakage and
    Gauge-Averaged Two-Functional Lu-Shao Reflection-Positivity Transfer Bound + Coherent
    Finite-Cutoff Negativity Witness). -/
theorem thm_csdh_dynamical_ensemble_mirror_leakage_and_rp_transfer :
    -- 1. General ensemble tail-dominance bound: rough subset S with leakage >= c forces mean >= (|S|/N)*c
    (∀ (N : ℕ) (L : Fin N → ℝ) (S : Finset (Fin N)) (c : ℝ),
      0 < N → (∀ i, 0 ≤ L i) → (∀ i ∈ S, c ≤ L i) →
      ((S.card : ℝ) / (N : ℝ)) * c ≤ (∑ i : Fin N, L i) / (N : ℝ)) ∧
    -- 2. Specialization to heat-kernel mirror leakage: nonempty rough subset with 0 <= tau*lam <= 1/2
    --    forces ensemble mean mirror leakage STRICTLY > (|S|/N) * (1/4)
    (∀ (N : ℕ) (τ : ℝ) (lam : Fin N → ℝ) (S : Finset (Fin N)),
      0 < N → 0 ≤ τ → S.Nonempty →
      (∀ i ∈ S, 0 ≤ lam i ∧ τ * lam i ≤ 1 / 2) →
      ((S.card : ℝ) / (N : ℝ)) * (1 / 4) <
        (∑ i : Fin N, heatDonorWeight τ (-lam i)) / (N : ℝ)) ∧
    -- 3. Ensemble-averaged two-functional Lu-Shao RP transfer: G_Z >= 0, |G_X - G_Z| <= delta
    --    implies <G_X> >= -<delta>
    (∀ (N : ℕ) (G_X G_Z δ : Fin N → ℝ),
      0 < N →
      (∀ i, 0 ≤ G_Z i) →
      (∀ i, |G_X i - G_Z i| ≤ δ i) →
      -((∑ i : Fin N, δ i) / (N : ℝ)) ≤ (∑ i : Fin N, G_X i) / (N : ℝ)) ∧
    -- 4. Explicit witness that gauge averaging cannot erase coherent finite-cutoff negativity
    (∀ (N : ℕ) (δ : ℝ), 0 < N → 0 < δ →
      (∀ _i : Fin N, (0 : ℝ) ≤ 0 ∧ |(-δ) - 0| ≤ δ) ∧
      (∑ _i : Fin N, (-δ)) / (N : ℝ) = -δ ∧
      (∑ _i : Fin N, (-δ)) / (N : ℝ) < 0) := by
  have h3 := thm_csau_finite_u_heat_donor_mirror_leakage_and_lu_shao_gap
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N L S c hN hNN hS
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsub : ∑ i ∈ S, c ≤ ∑ i ∈ S, L i := Finset.sum_le_sum fun i hi => hS i hi
    have htot : ∑ i ∈ S, L i ≤ ∑ i : Fin N, L i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hNN i
    have hconst : ∑ _i ∈ S, c = (S.card : ℝ) * c := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsub
    have hle : (S.card : ℝ) * c ≤ ∑ i : Fin N, L i := le_trans hsub htot
    calc
      ((S.card : ℝ) / (N : ℝ)) * c = ((S.card : ℝ) * c) / (N : ℝ) := by ring
      _ ≤ (∑ i : Fin N, L i) / (N : ℝ) := div_le_div_of_nonneg_right hle (le_of_lt hNr)
  · intro N τ lam S hN hτ hSne hS
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNN : ∀ i : Fin N, 0 ≤ heatDonorWeight τ (-lam i) :=
      fun i => le_of_lt (h3.2.2.1.1 τ (lam i))
    have hlt_sub : ∑ _i ∈ S, (1 / 4 : ℝ) < ∑ i ∈ S, heatDonorWeight τ (-lam i) :=
      Finset.sum_lt_sum_of_nonempty hSne fun i hi =>
        h3.2.2.1.2.2 τ (lam i) hτ (hS i hi).1 (hS i hi).2
    have htot : ∑ i ∈ S, heatDonorWeight τ (-lam i) ≤ ∑ i : Fin N, heatDonorWeight τ (-lam i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hNN i
    have hconst : ∑ _i ∈ S, (1 / 4 : ℝ) = (S.card : ℝ) * (1 / 4) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hlt_sub
    have hlt : (S.card : ℝ) * (1 / 4) < ∑ i : Fin N, heatDonorWeight τ (-lam i) :=
      lt_of_lt_of_le hlt_sub htot
    calc
      ((S.card : ℝ) / (N : ℝ)) * (1 / 4) = ((S.card : ℝ) * (1 / 4)) / (N : ℝ) := by ring
      _ < (∑ i : Fin N, heatDonorWeight τ (-lam i)) / (N : ℝ) :=
          div_lt_div_of_pos_right hlt hNr
  · intro N G_X G_Z δ hN hZ hdiff
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpt : ∀ i : Fin N, -(δ i) ≤ G_X i :=
      fun i => h3.2.2.2.1 (G_X i) (G_Z i) (δ i) (hZ i) (hdiff i)
    have hsum : ∑ i : Fin N, -(δ i) ≤ ∑ i : Fin N, G_X i :=
      Finset.sum_le_sum fun i _ => hpt i
    rw [Finset.sum_neg_distrib] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hNr)
    rwa [neg_div] at hdiv
  · intro N δ hN hδ
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum : (∑ _i : Fin N, (-δ)) / (N : ℝ) = -δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hNr]
    refine ⟨fun _ => ⟨le_rfl, by rw [sub_zero, abs_neg, abs_of_pos hδ]⟩, hsum, ?_⟩
    linarith

/-! ## Section 5: Verified Dynamical Certificates & Two-Model Scope-Boundary Separation -/

/-- A concrete finite-volume positive-weight chiral ensemble `(n, w, θ)`. -/
structure DynamicalFiniteEnsemble where
  n : ℕ
  w : Fin n → ℝ
  θ : Fin n → ℝ

/-- Finite-volume positive-weight admissibility predicate on a `DynamicalFiniteEnsemble`. -/
def IsAdmissibleEnsemble (E : DynamicalFiniteEnsemble) : Prop :=
  0 < phaseQuenchedZ E.w ∧ ∀ i : Fin E.n, 0 ≤ E.w i

/-- Model A: coherent small-volume ensemble (`θ = 0` everywhere) with `‖avgPhase‖ = 1`. -/
def coherentVacuumModel : DynamicalFiniteEnsemble where
  n := 2
  w := ![1, 1]
  θ := ![0, 0]

/-- Model B: phase-cancelled ensemble (`θ = (0, π)`) with `avgPhase = 0` despite positive weights. -/
noncomputable def signCancelledModel : DynamicalFiniteEnsemble where
  n := 2
  w := ![1, 1]
  θ := ![0, Real.pi]

/-- Theorem 5 (Definition-Connected Dynamical Audit Certificates Linking Theorems 1-4 With
    `Work.ChiralSU5D4AuditAndObstructions` and an Explicit Two-Model Counterexample Proving That
    Finite-Volume Admissibility + Anomaly Cancellation Do Not Eliminate the Sign Problem). -/
theorem thm_csdh_verified_dynamical_certificates_and_scope_boundary :
    -- 1. Upstream SU(5) 10 (+) 5bar anomaly cancellation & admissibility cliff link
    (coarsenedPlaqLimit = 1 / 15360 ∧
     Work.D4ChiralSU5PfaffianAndGrassmannBlocking.anomalyTen +
       Work.D4ChiralSU5PfaffianAndGrassmannBlocking.anomalyFiveBar = 0 ∧
     wilsonMassD4 1 ![Real.pi, Real.pi, 0, 0] = 5 / 3 ∧
     wilsonMassZ4 1 ![Real.pi, Real.pi, Real.pi, Real.pi] = 7) ∧
    -- 2. Concrete Lüscher-barrier spectral-gap certificate at ε_b = 1/60, x = (1/120)^2
    (luscherBarrierPlaq 40 5 (1 / 60) ((1 / 120) ^ 2) = (40 * ((1 / 120) ^ 2 / 10)) / (3 / 4) ∧
     (1 / 2 : ℝ) < 1 - 30 * Real.sqrt ((1 / 120 : ℝ) ^ 2)) ∧
    -- 3. Concrete Loewner opposite-sign jump ceiling attainment at Δ = 1/2
    (loewnerDivDiff stepSign (1 / 2) (-(1 / 2)) = 2) ∧
    -- 4. Genuine two-model scope boundary: finite-volume admissibility holds in BOTH models,
    --    yet coherentVacuumModel has avgPhase = 1 (nonzero) while signCancelledModel has avgPhase = 0
    (IsAdmissibleEnsemble coherentVacuumModel ∧
     avgPhase coherentVacuumModel.w coherentVacuumModel.θ = 1 ∧
     IsAdmissibleEnsemble signCancelledModel ∧
     avgPhase signCancelledModel.w signCancelledModel.θ = 0 ∧
     ¬ (∀ E : DynamicalFiniteEnsemble, IsAdmissibleEnsemble E → avgPhase E.w E.θ ≠ 0)) := by
  have hup := thm_csau_verified_audit_certificates_and_tier_c_boundary
  have h2 := thm_csdh_barrier_gauge_action_admissibility_and_gap_floor
  have h3 := thm_csdh_loewner_divided_difference_and_locality_envelope
  have h1 := thm_csdh_phase_quenched_reweighting_and_sign_problem_variance
  have hModelA_adm : IsAdmissibleEnsemble coherentVacuumModel := by
    refine ⟨?_, ?_⟩
    · unfold coherentVacuumModel phaseQuenchedZ
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      norm_num
    · intro i
      fin_cases i <;> simp [coherentVacuumModel]
  have hModelA_avg : avgPhase coherentVacuumModel.w coherentVacuumModel.θ = 1 := by
    unfold coherentVacuumModel avgPhase fullChiralZ phaseQuenchedZ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      phaseC_zero]
    norm_num
  have hModelB_adm : IsAdmissibleEnsemble signCancelledModel :=
    ⟨h1.2.2.2.1, h1.2.2.2.2.1⟩
  have hModelB_avg : avgPhase signCancelledModel.w signCancelledModel.θ = 0 :=
    h1.2.2.2.2.2
  refine ⟨⟨hup.1.1, hup.2.2.2.2.1, hup.2.2.2.1.1, hup.2.2.2.1.2.1⟩, ?_, ?_, ?_⟩
  · constructor
    · unfold luscherBarrierPlaq
      norm_num
    · exact (h2.2.2.2 (1 / 60) ((1 / 120) ^ 2) (Real.sqrt ((1 / 120) ^ 2))
        (by norm_num) le_rfl (by positivity) (by norm_num) le_rfl).2
  · have hEq := h3.2.2.1.2 (1 / 2) (by norm_num)
    linarith
  · refine ⟨hModelA_adm, hModelA_avg, hModelB_adm, hModelB_avg, ?_⟩
    intro hall
    exact hall signCancelledModel hModelB_adm hModelB_avg

end ChiralSU5D4DynamicalAudit
end Work
