module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Work.Base.D4Roots
public import Work.Base.RealAnalysis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Warped Horosphere Power-Law Restoration, All-Loop `W(F_4)` Vanishing, and Osterwalder-Schrader Lorentz Reconstruction

Scope: Six constructive theorems analyzing mechanisms for all-loop Lorentz invariance restoration
on discrete four-dimensional `D_4` and warped `{3,4,3,4}` / `AdS_5` horosphere backgrounds:
1. `thm_whlr_warped_power_law_rg_and_flat_logarithmic_wall_separation`: Exact power-law RG ODE,
   sharp 17-decade threshold `γ_LV ≥ 15/17` clearing `|δc| ≤ 10^{-15}`, and strict separation
   from flat 4D logarithmic walls `(1/3)^{5/4} > 1/4` and `(1/30)^{68/63} > 1/40`.
2. `thm_whlr_warped_horosphere_bulk_overlap_dichotomy`: Exact `{3,4,3,4}` warp eigenvalue
   `λ = 3 + 2√2` and continuum/discrete bulk zero-mode UV-brane defect overlap dichotomy
   (exponential warp suppression for `c < 1/2` vs `O(1)` floor `> 2c - 1` for `c > 1/2`).
3. `thm_whlr_wf4_all_loop_sym2_and_sym4_vanishing`: Exact `W(F_4)` generator invariants forcing
   `Sym^2_0(ℝ^4)^{W(F_4)} = {0}` and `Sym^4_0(ℝ^4)^{W(F_4)} = {0}` (all-loop dim-4 and dim-6
   counterterms vanish identically), contrasted with the explicit dim-8 `W(F_4)` invariant.
4. `thm_whlr_os_reflection_positivity_vs_oh_foliation_breaking`: All 12 `D_4` root reflections
   generate `W(D_4)` and enforce `c^2 = 1` under Osterwalder-Schrader continuation, whereas
   `O_h × ℤ_t` unlocks the unique 1D invariant `diag(-3/4, 1/4, 1/4, 1/4)` with `O(α)` shift.
5. `thm_whlr_floquet_folding_vs_aperiodic_and_sprinkled_averaging`: Exact Floquet Bragg gap
   `2|V_1|` vs Hurwitz-irrational `atan(2)` `O(1/T)` Cesàro decay `≤ 4/T^2` vs `σ^2/N` variance.
6. `thm_whlr_strong_coupling_cft_anomalous_dimension_phase_boundary`: Critical coupling thresholds
   for `γ_LV ≥ 15/17`, Veneziano large-`N` boundary, `SU(3)` Banks-Zaks window (`N_f ≤ 13`),
   AdS_5 bulk spin-2 mass threshold `m_2^2 L^2 ≥ 1245/289`, and singlet `O(1)` large-`N_f` scaling.

Does not prove: Non-perturbative 4D CFT bootstrap existence of `γ_LV ≥ 1` in a specific UV-complete
discrete gauge-matter theory, full non-perturbative Lorentzian OS continuation of an interacting
4D gauge-matter QCA, or experimental detection of dim-8 `(E / M_Pl)^4` dispersion.
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace WarpedHorosphereAndOSLorentzRestoration

open Work.Base.D4
open Work.Base.RealAnalysis

/-! ## Section 1: Warped Power-Law RG Flow & Separation from the Flat Logarithmic Wall -/

/-- Exact strong-coupling / warped-CFT power-law RG trajectory `δc(t) = δc_UV exp(γ_LV t)`
    in logarithmic RG time `t = ln(μ / M_Pl) ≤ 0`. -/
noncomputable def warpedPowerLawRG (δUV γLV t : ℝ) : ℝ :=
  δUV * Real.exp (γLV * t)

/-- Scale-ratio form of the power-law RG trajectory `δc(r) = δc_UV r^{γ_LV}` for `r = μ / M_Pl > 0`. -/
noncomputable def powerLawScaleRG (δUV γLV ratio : ℝ) : ℝ :=
  δUV * ratio ^ γLV

private theorem hasDerivAt_warpedPowerLawRG (δUV γLV t : ℝ) :
    HasDerivAt (warpedPowerLawRG δUV γLV) (γLV * warpedPowerLawRG δUV γLV t) t := by
  have hLin : HasDerivAt (fun s : ℝ => γLV * s) γLV t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul γLV
  have hExp : HasDerivAt (fun s : ℝ => Real.exp (γLV * s)) (Real.exp (γLV * t) * γLV) t :=
    hLin.exp
  have hMul := hExp.const_mul δUV
  refine hMul.congr_deriv ?_
  unfold warpedPowerLawRG
  ring

private theorem warpedPowerLawRG_eq_scale (δUV γLV ratio : ℝ) (hr : 0 < ratio) :
    warpedPowerLawRG δUV γLV (Real.log ratio) = powerLawScaleRG δUV γLV ratio := by
  unfold warpedPowerLawRG powerLawScaleRG
  rw [Real.rpow_def_of_pos hr]
  congr 2
  ring

private theorem ten_pow_neg17_rpow (γ : ℝ) :
    ((10 : ℝ) ^ (-17 : ℝ)) ^ γ = (10 : ℝ) ^ (-17 * γ) := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]

private theorem flat_qed_log_wall_gt_quarter :
    (1 / 4 : ℝ) < (1 / 3 : ℝ) ^ (5 / 4 : ℝ) := by
  have hPos : (0 : ℝ) < 1 / 3 := by norm_num
  have hPow : ((1 / 4 : ℝ) ^ (4 : ℕ)) < ((1 / 3 : ℝ) ^ (5 : ℕ)) := by norm_num
  have hEq : (((1 / 3 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℕ)) = (1 / 3 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hPos)]
    norm_num
  by_contra hNot
  have hLe : (1 / 3 : ℝ) ^ (5 / 4 : ℝ) ≤ 1 / 4 := not_lt.mp hNot
  have hNN : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hPos) _
  have hLe4 : ((1 / 3 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℕ) ≤ (1 / 4 : ℝ) ^ (4 : ℕ) :=
    pow_le_pow_left₀ hNN hLe 4
  rw [hEq] at hLe4
  linarith

private theorem flat_qcd_log_wall_gt_one_fortieth :
    (1 / 40 : ℝ) < (1 / 30 : ℝ) ^ (68 / 63 : ℝ) := by
  have hPos : (0 : ℝ) < 1 / 30 := by norm_num
  have hInt : (30 : ℝ) ^ (68 : ℕ) < (40 : ℝ) ^ (63 : ℕ) := by norm_num
  have hPow : ((1 / 40 : ℝ) ^ (63 : ℕ)) < ((1 / 30 : ℝ) ^ (68 : ℕ)) := by
    rw [one_div_pow, one_div_pow]
    exact one_div_lt_one_div_of_lt (by positivity) hInt
  have hEq : (((1 / 30 : ℝ) ^ (68 / 63 : ℝ)) ^ (63 : ℕ)) = (1 / 30 : ℝ) ^ (68 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hPos)]
    norm_num
  by_contra hNot
  have hLe : (1 / 30 : ℝ) ^ (68 / 63 : ℝ) ≤ 1 / 40 := not_lt.mp hNot
  have hNN : (0 : ℝ) ≤ (1 / 30 : ℝ) ^ (68 / 63 : ℝ) := Real.rpow_nonneg (le_of_lt hPos) _
  have hLe63 : ((1 / 30 : ℝ) ^ (68 / 63 : ℝ)) ^ (63 : ℕ) ≤ (1 / 40 : ℝ) ^ (63 : ℕ) :=
    pow_le_pow_left₀ hNN hLe 63
  rw [hEq] at hLe63
  linarith

/-- Headline Theorem 1: Warped Power-Law RG Flow, Sharp 17-Decade Clearing Threshold,
    and Quantitative Separation from the Flat 4D Logarithmic Wall. -/
theorem thm_whlr_warped_power_law_rg_and_flat_logarithmic_wall_separation :
    (∀ (δUV γLV t : ℝ),
      HasDerivAt (warpedPowerLawRG δUV γLV) (γLV * warpedPowerLawRG δUV γLV t) t ∧
      warpedPowerLawRG δUV γLV 0 = δUV) ∧
    (∀ (δUV γLV ratio : ℝ), 0 < ratio →
      warpedPowerLawRG δUV γLV (Real.log ratio) = powerLawScaleRG δUV γLV ratio) ∧
    (∀ (γLV : ℝ),
      powerLawScaleRG 1 γLV ((10 : ℝ) ^ (-17 : ℝ)) ≤ (10 : ℝ) ^ (-15 : ℝ) ↔
        (15 / 17 : ℝ) ≤ γLV) ∧
    (powerLawScaleRG 1 1 ((10 : ℝ) ^ (-17 : ℝ)) = (10 : ℝ) ^ (-17 : ℝ) ∧
     powerLawScaleRG 1 (6 / 5 : ℝ) ((10 : ℝ) ^ (-17 : ℝ)) < (10 : ℝ) ^ (-20 : ℝ)) ∧
    ((1 / 4 : ℝ) < (1 / 3 : ℝ) ^ (5 / 4 : ℝ) ∧
     (1 / 40 : ℝ) < (1 / 30 : ℝ) ^ (68 / 63 : ℝ) ∧
     (10 : ℝ) ^ (-15 : ℝ) < (1 / 40 : ℝ)) := by
  refine ⟨?_, warpedPowerLawRG_eq_scale, ?_, ?_, ?_⟩
  · intro δUV γLV t
    refine ⟨hasDerivAt_warpedPowerLawRG δUV γLV t, ?_⟩
    unfold warpedPowerLawRG
    simp
  · intro γLV
    unfold powerLawScaleRG
    rw [one_mul, ten_pow_neg17_rpow]
    have h10 : (1 : ℝ) < 10 := by norm_num
    rw [Real.rpow_le_rpow_left_iff h10]
    constructor <;> intro h <;> linarith
  · unfold powerLawScaleRG
    rw [one_mul, one_mul, ten_pow_neg17_rpow, ten_pow_neg17_rpow]
    refine ⟨by norm_num, ?_⟩
    have h10 : (1 : ℝ) < 10 := by norm_num
    exact (Real.rpow_lt_rpow_left_iff h10).mpr (by norm_num)
  · refine ⟨flat_qed_log_wall_gt_quarter, flat_qcd_log_wall_gt_one_fortieth, ?_⟩
    have h15 : (10 : ℝ) ^ (-15 : ℝ) = 1 / (10 : ℝ) ^ (15 : ℕ) := by
      rw [show (-15 : ℝ) = -((15 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10),
        Real.rpow_natCast, one_div]
    rw [h15]
    norm_num

/-! ## Section 2: Discrete `{3,4,3,4}` / `AdS_5` Horosphere Warp Factor & UV/IR Bulk-Profile Dichotomy -/

/-- Exact discrete `{3,4,3,4}` horosphere radial step factor `λ = 3 + 2 √2`. -/
noncomputable def horosphereLambda : ℝ :=
  3 + 2 * Real.sqrt 2

/-- Continuum AdS_5 normalized zero-mode UV-brane defect overlap
    `f(c; z_IR) = (1 - 2c) / (z_IR^{1 - 2c} - 1)` for bulk mass parameter `c ≠ 1/2`. -/
noncomputable def bulkUVOverlap (c zIR : ℝ) : ℝ :=
  (1 - 2 * c) / (zIR ^ (1 - 2 * c) - 1)

/-- Discrete horosphere layer-normalized UV-brane defect weight
    `w_UV(r, D) = 1 / ∑_{n=0}^{D-1} r^n` for `D` discrete layers and per-layer ratio `r = λ^{1-2c}`. -/
noncomputable def discreteUVWeight (r : ℝ) (D : ℕ) : ℝ :=
  1 / geomPartialSumReal r D

private theorem horosphereLambda_props :
    horosphereLambda ^ 2 - 6 * horosphereLambda + 1 = 0 ∧
    horosphereLambda * (3 - 2 * Real.sqrt 2) = 1 ∧
    5 < horosphereLambda ∧ horosphereLambda < 6 := by
  have hSq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hLo : (1 : ℝ) < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hHi : Real.sqrt 2 < 3 / 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  unfold horosphereLambda
  refine ⟨by nlinarith [hSq2], by nlinarith [hSq2], by linarith, by linarith⟩

private theorem hasDerivAt_bulkProfilePrim (c z : ℝ) (hc : 1 - 2 * c ≠ 0) (hz : 0 < z) :
    HasDerivAt (fun x : ℝ => x ^ (1 - 2 * c) / (1 - 2 * c)) (z ^ (-2 * c)) z := by
  have hPow := (hasDerivAt_id' z).rpow_const (p := 1 - 2 * c) (Or.inl (ne_of_gt hz))
  have hDiv := hPow.div_const (1 - 2 * c)
  refine hDiv.congr_deriv ?_
  have hExp : (1 - 2 * c) - 1 = -2 * c := by ring
  rw [hExp]
  field_simp [hc]

private theorem bulkUVOverlap_ir_localized (c zIR : ℝ) (hc : c < 1 / 2) (hz : 1 < zIR) :
    0 < bulkUVOverlap c zIR ∧
    (2 ≤ zIR ^ (1 - 2 * c) →
      bulkUVOverlap c zIR ≤ 2 * (1 - 2 * c) * zIR ^ (-(1 - 2 * c))) := by
  have hPosC : 0 < 1 - 2 * c := by linarith
  have hzPos : 0 < zIR := by linarith
  have hPowGt1 : 1 < zIR ^ (1 - 2 * c) := Real.one_lt_rpow hz hPosC
  have hDenPos : 0 < zIR ^ (1 - 2 * c) - 1 := by linarith
  refine ⟨div_pos hPosC hDenPos, ?_⟩
  intro hGe2
  unfold bulkUVOverlap
  have hHalf : zIR ^ (1 - 2 * c) / 2 ≤ zIR ^ (1 - 2 * c) - 1 := by linarith
  have hHalfPos : 0 < zIR ^ (1 - 2 * c) / 2 := by positivity
  have hStep : (1 - 2 * c) / (zIR ^ (1 - 2 * c) - 1) ≤ (1 - 2 * c) / (zIR ^ (1 - 2 * c) / 2) :=
    div_le_div_of_nonneg_left (le_of_lt hPosC) hHalfPos hHalf
  have hRewrite : (1 - 2 * c) / (zIR ^ (1 - 2 * c) / 2) =
      2 * (1 - 2 * c) * zIR ^ (-(1 - 2 * c)) := by
    rw [Real.rpow_neg (le_of_lt hzPos)]
    have hNe : zIR ^ (1 - 2 * c) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hzPos _)
    field_simp [hNe]
  linarith

private theorem bulkUVOverlap_uv_localized (c zIR : ℝ) (hc : 1 / 2 < c) (hz : 1 < zIR) :
    2 * c - 1 < bulkUVOverlap c zIR := by
  have hPosA : 0 < 2 * c - 1 := by linarith
  have hzPos : 0 < zIR := by linarith
  have hPowGt1 : 1 < zIR ^ (2 * c - 1) := Real.one_lt_rpow hz hPosA
  have hInvLt1 : zIR ^ (1 - 2 * c) < 1 := by
    rw [show 1 - 2 * c = -(2 * c - 1) by ring, Real.rpow_neg (le_of_lt hzPos)]
    exact inv_lt_one_of_one_lt₀ hPowGt1
  have hInvPos : 0 < zIR ^ (1 - 2 * c) := Real.rpow_pos_of_pos hzPos _
  have hDenPos : 0 < 1 - zIR ^ (1 - 2 * c) := by linarith
  have hEq : bulkUVOverlap c zIR = (2 * c - 1) / (1 - zIR ^ (1 - 2 * c)) := by
    unfold bulkUVOverlap
    have h2 : zIR ^ (1 - 2 * c) - 1 = -(1 - zIR ^ (1 - 2 * c)) := by ring
    have h1 : 1 - 2 * c = -(2 * c - 1) := by ring
    rw [h2, h1, neg_div_neg_eq]
  rw [hEq, lt_div_iff₀ hDenPos]
  nlinarith

private theorem discreteUVWeight_dichotomy (D : ℕ) (hD : 0 < D) :
    (∀ r : ℝ, 1 < r →
      discreteUVWeight r D = (r - 1) / (r ^ D - 1) ∧
      0 < discreteUVWeight r D ∧
      discreteUVWeight r D ≤ 1 / r ^ (D - 1)) ∧
    discreteUVWeight 1 D = 1 / (D : ℝ) ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      discreteUVWeight r D = (1 - r) / (1 - r ^ D) ∧
      1 - r < discreteUVWeight r D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hrPos : 0 < r := by linarith
    have hRm1 : 0 < r - 1 := by linarith
    have hTel := geomPartialSum_mul r D
    have hPowGt1 : 1 < r ^ D := one_lt_pow₀ hr (Nat.ne_of_gt hD)
    have hPowSubPos : 0 < r ^ D - 1 := by linarith
    have hSumEq : geomPartialSumReal r D = (r ^ D - 1) / (r - 1) := by
      have h1 : geomPartialSumReal r D * (r - 1) = r ^ D - 1 := by linarith
      exact eq_div_of_mul_eq (ne_of_gt hRm1) h1
    have hW : discreteUVWeight r D = (r - 1) / (r ^ D - 1) := by
      unfold discreteUVWeight
      rw [hSumEq, one_div_div]
    refine ⟨hW, by rw [hW]; exact div_pos hRm1 hPowSubPos, ?_⟩
    rw [hW]
    have hPowPredPos : 0 < r ^ (D - 1) := pow_pos hrPos (D - 1)
    have hPowSplit : r ^ D = r ^ (D - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel hD]
    have hGe1 : (1 : ℝ) ≤ r ^ (D - 1) := one_le_pow₀ (le_of_lt hr)
    have hDenGe : (r - 1) * r ^ (D - 1) ≤ r ^ D - 1 := by
      rw [hPowSplit]
      nlinarith
    rw [div_le_div_iff₀ hPowSubPos hPowPredPos]
    linarith
  · have hSum1 : ∀ n : ℕ, geomPartialSumReal 1 n = (n : ℝ) := by
      intro n
      induction n with
      | zero => simp [geomPartialSumReal]
      | succ k ih => simp [geomPartialSumReal, ih]
    unfold discreteUVWeight
    rw [hSum1 D]
  · intro r hr0 hr1
    have h1mr : 0 < 1 - r := by linarith
    have hTel := geomPartialSum_mul r D
    have hPowLt1 : r ^ D < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (Nat.ne_of_gt hD)
    have hPowPos : 0 < r ^ D := pow_pos hr0 D
    have h1mPow : 0 < 1 - r ^ D := by linarith
    have hSumEq : geomPartialSumReal r D = (1 - r ^ D) / (1 - r) :=
      eq_div_of_mul_eq (ne_of_gt h1mr) hTel
    have hW : discreteUVWeight r D = (1 - r) / (1 - r ^ D) := by
      unfold discreteUVWeight
      rw [hSumEq, one_div_div]
    refine ⟨hW, ?_⟩
    rw [hW, lt_div_iff₀ h1mPow]
    nlinarith

/-- Headline Theorem 2: Exact `{3,4,3,4}` Horosphere Warp Eigenvalue and Continuum/Discrete
    UV-vs-IR Bulk Zero-Mode Overlap Dichotomy. -/
theorem thm_whlr_warped_horosphere_bulk_overlap_dichotomy :
    (horosphereLambda ^ 2 - 6 * horosphereLambda + 1 = 0 ∧
     horosphereLambda * (3 - 2 * Real.sqrt 2) = 1 ∧
     5 < horosphereLambda ∧ horosphereLambda < 6) ∧
    ((∀ (c z : ℝ), 1 - 2 * c ≠ 0 → 0 < z →
        HasDerivAt (fun x : ℝ => x ^ (1 - 2 * c) / (1 - 2 * c)) (z ^ (-2 * c)) z) ∧
     (∀ z : ℝ, 0 < z → HasDerivAt Real.log (1 / z) z) ∧
     Real.log 1 = 0) ∧
    (∀ (c zIR : ℝ), c < 1 / 2 → 1 < zIR →
      0 < bulkUVOverlap c zIR ∧
      (2 ≤ zIR ^ (1 - 2 * c) →
        bulkUVOverlap c zIR ≤ 2 * (1 - 2 * c) * zIR ^ (-(1 - 2 * c)))) ∧
    (∀ (c zIR : ℝ), 1 / 2 < c → 1 < zIR →
      2 * c - 1 < bulkUVOverlap c zIR) ∧
    (∀ D : ℕ, 0 < D →
      (∀ r : ℝ, 1 < r →
        discreteUVWeight r D = (r - 1) / (r ^ D - 1) ∧
        0 < discreteUVWeight r D ∧
        discreteUVWeight r D ≤ 1 / r ^ (D - 1)) ∧
      discreteUVWeight 1 D = 1 / (D : ℝ) ∧
      (∀ r : ℝ, 0 < r → r < 1 →
        discreteUVWeight r D = (1 - r) / (1 - r ^ D) ∧
        1 - r < discreteUVWeight r D)) := by
  refine ⟨horosphereLambda_props, ⟨hasDerivAt_bulkProfilePrim, ?_, Real.log_one⟩,
    bulkUVOverlap_ir_localized, bulkUVOverlap_uv_localized, discreteUVWeight_dichotomy⟩
  intro z hz
  simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hz)

/-! ## Section 3: All-Loop `W(F_4)` Euclidean Schur & 5-Design Vanishing (`Sym^2_0 = 0`, `Sym^4_0 = 0`) -/

/-- Coordinate sign-flip generator `F_α ∈ W(F_4)` negating index `α`. -/
def wf4Flip (α : Fin 4) (v : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  if μ = α then -v μ else v μ

/-- Coordinate transposition generator `σ_{αβ} ∈ W(F_4)` swapping indices `α ↔ β`. -/
def wf4SwapIdx (α β μ : Fin 4) : Fin 4 :=
  if μ = α then β else if μ = β then α else μ

/-- Coordinate swap action on `ℝ^4`. -/
def wf4Swap (α β : Fin 4) (v : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  v (wf4SwapIdx α β μ)

/-- Exact 24-cell Weyl reflection `R_half = I - (1/2) J ∈ W(F_4)` across `(1, 1, 1, 1) / 2`. -/
noncomputable def wf4HalfRefl (v : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  v μ - (1 / 2 : ℝ) * ∑ α : Fin 4, v α

/-- Exact integer action of `R_half` on `D_4` parity vectors. -/
def wf4HalfReflInt (x : Fin 4 → ℤ) (μ : Fin 4) : ℤ :=
  x μ - (∑ α : Fin 4, x α) / 2

/-- Quartic homogeneous polynomial associated with a rank-4 tensor `S`. -/
def tensor4Form (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    S μ ν ρ σ * v μ * v ν * v ρ * v σ

/-- Explicit `W(F_4)`-invariant degree-6 anisotropy polynomial (dimension-8 operator `O(p^6 a^4)`). -/
def wf4Degree6Aniso (k : Fin 4 → ℝ) : ℝ :=
  (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * k μ) ^ 6) -
    15 * (∑ μ : Fin 4, k μ ^ 2) ^ 3

private theorem wf4_generators_orthogonal_and_root_closed :
    (∀ α : Fin 4, ∀ v : Fin 4 → ℝ, (∑ μ : Fin 4, wf4Flip α v μ ^ 2) = ∑ μ : Fin 4, v μ ^ 2) ∧
    (∀ α β : Fin 4, ∀ v : Fin 4 → ℝ, (∑ μ : Fin 4, wf4Swap α β v μ ^ 2) = ∑ μ : Fin 4, v μ ^ 2) ∧
    (∀ v : Fin 4 → ℝ,
      (∀ μ : Fin 4, wf4HalfRefl (wf4HalfRefl v) μ = v μ) ∧
      (∑ μ : Fin 4, wf4HalfRefl v μ ^ 2) = ∑ μ : Fin 4, v μ ^ 2) ∧
    (∀ α : Fin 4, ∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
      root24 r' μ = if μ = α then -root24 r μ else root24 r μ) ∧
    (∀ α β : Fin 4, ∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
      root24 r' μ = root24 r (wf4SwapIdx α β μ)) ∧
    (∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
      root24 r' μ = wf4HalfReflInt (root24 r) μ) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro α v
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold wf4Flip
    split_ifs <;> ring
  · intro α β v
    fin_cases α <;> fin_cases β <;>
      (simp only [Fin.sum_univ_four, wf4Swap, wf4SwapIdx]; norm_num; try ring)
  · intro v
    constructor
    · intro μ
      unfold wf4HalfRefl
      simp only [Fin.sum_univ_four]
      fin_cases μ <;> ring
    · unfold wf4HalfRefl
      simp only [Fin.sum_univ_four]
      ring

private theorem wf4_sym2_schur (T : Fin 4 → Fin 4 → ℝ)
    (hFlip : ∀ α μ ν : Fin 4,
      T μ ν * (if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) = T μ ν)
    (hSwap : ∀ α β μ ν : Fin 4, T (wf4SwapIdx α β μ) (wf4SwapIdx α β ν) = T μ ν) :
    (∀ μ ν : Fin 4, T μ ν = T 0 0 * deltaR μ ν) ∧
    ((∑ μ : Fin 4, T μ μ) = 0 → ∀ μ ν : Fin 4, T μ ν = 0) := by
  have hMain : ∀ μ ν : Fin 4, T μ ν = T 0 0 * deltaR μ ν := by
    intro μ ν
    by_cases hμν : μ = ν
    · subst hμν
      have hDiag : T μ μ = T 0 0 := by
        have h := hSwap 0 μ 0 0
        simpa [wf4SwapIdx] using h
      simp [deltaR, hDiag]
    · have hNeg := hFlip μ μ ν
      simp only [↓reduceIte, Ne.symm hμν] at hNeg
      have hZero : T μ ν = 0 := by linarith
      simp [deltaR, hμν, hZero]
  refine ⟨hMain, ?_⟩
  intro hTr μ ν
  have hSum : (∑ α : Fin 4, T α α) = 4 * T 0 0 := by
    simp only [Fin.sum_univ_four]
    rw [hMain 0 0, hMain 1 1, hMain 2 2, hMain 3 3]
    simp only [deltaR, ↓reduceIte]
    ring
  have h00 : T 0 0 = 0 := by linarith
  rw [hMain μ ν, h00, zero_mul]

private theorem hypercubic_tensor4Form_eval (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B : ℝ)
    (hEq : ∀ μ ν ρ σ : Fin 4,
      S μ ν ρ σ =
        if μ = ν ∧ ν = ρ ∧ ρ = σ then A
        else if (μ = ν ∧ ρ = σ) ∨ (μ = ρ ∧ ν = σ) ∨ (μ = σ ∧ ν = ρ) then B
        else 0)
    (v : Fin 4 → ℝ) :
    tensor4Form S v =
      A * (∑ μ : Fin 4, v μ ^ 4) +
      3 * B * ((∑ μ : Fin 4, v μ ^ 2) ^ 2 - ∑ μ : Fin 4, v μ ^ 4) := by
  -- Express every entry cleanly as a sum of Kronecker delta products:
  have hDelta : ∀ μ ν ρ σ : Fin 4,
      S μ ν ρ σ =
        (A - 3 * B) * (deltaR μ ν * deltaR ν ρ * deltaR ρ σ) +
        B * (deltaR μ ν * deltaR ρ σ + deltaR μ ρ * deltaR ν σ + deltaR μ σ * deltaR ν ρ) := by
    intro μ ν ρ σ
    rw [hEq μ ν ρ σ]
    by_cases h1 : μ = ν <;> by_cases h2 : ν = ρ <;> by_cases h3 : ρ = σ
    · subst h1; subst h2; subst h3; simp [deltaR]; ring
    · subst h1; subst h2; simp [deltaR, h3]
    · subst h1; subst h3; simp [deltaR, h2]
    · subst h1
      by_cases hμσ : μ = σ
      · subst hμσ; simp [deltaR, h2, h3]
      · simp [deltaR, h2, h3, hμσ]
    · subst h2; subst h3; simp [deltaR, h1]
    · subst h2
      by_cases hμσ : μ = σ
      · subst hμσ; simp [deltaR, h1, h3]
      · simp [deltaR, h1, h3, hμσ]
    · subst h3
      by_cases hμρ : μ = ρ
      · subst hμρ; simp [deltaR, h1, h2]
      · simp [deltaR, h1, h2, hμρ]
    · by_cases hμρ : μ = ρ <;> by_cases hνσ : ν = σ <;> by_cases hμσ : μ = σ <;>
        by_cases hνρ : ν = ρ
      all_goals try exact absurd (hμσ.trans hνσ.symm) h1
      all_goals try exact absurd (hμρ.trans hνρ.symm) h1
      all_goals simp [deltaR, h1, h2, h3, hμρ, hνσ, hμσ, hνρ]
  unfold tensor4Form
  simp_rw [hDelta]
  have hSingle : ∀ (f : Fin 4 → ℝ) (i : Fin 4), (∑ j : Fin 4, deltaR i j * f j) = f i := by
    intro f i
    rw [Finset.sum_eq_single i]
    · simp [deltaR]
    · intro j _ hji; simp [deltaR, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hPairSum : (∑ μ : Fin 4, ∑ ν : Fin 4, deltaR μ ν * (v μ * v ν)) = ∑ μ : Fin 4, v μ ^ 2 := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    have h1 : (∑ ν : Fin 4, deltaR μ ν * (v μ * v ν)) = v μ * ∑ ν : Fin 4, deltaR μ ν * v ν := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
    rw [h1, hSingle, sq]
  have hDiag4 :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (deltaR μ ν * deltaR ν ρ * deltaR ρ σ) * (v μ * v ν * v ρ * v σ)) =
      ∑ μ : Fin 4, v μ ^ 4 := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single μ]
    · rw [Finset.sum_eq_single μ]
      · rw [Finset.sum_eq_single μ]
        · simp [deltaR]; ring
        · intro σ _ hσ; simp [deltaR, Ne.symm hσ]
        · intro h; exact absurd (Finset.mem_univ μ) h
      · intro ρ _ hρ
        refine Finset.sum_eq_zero fun σ _ => ?_
        simp [deltaR, Ne.symm hρ]
      · intro h; exact absurd (Finset.mem_univ μ) h
    · intro ν _ hν
      refine Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => ?_
      simp [deltaR, Ne.symm hν]
    · intro h; exact absurd (Finset.mem_univ μ) h
  have hP1 :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (deltaR μ ν * deltaR ρ σ) * (v μ * v ν * v ρ * v σ)) =
      (∑ μ : Fin 4, v μ ^ 2) ^ 2 := by
    have hSep :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (deltaR μ ν * deltaR ρ σ) * (v μ * v ν * v ρ * v σ)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, deltaR μ ν * (v μ * v ν)) *
        (∑ ρ : Fin 4, ∑ σ : Fin 4, deltaR ρ σ * (v ρ * v σ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hSep, hPairSum, sq]
  have hP2 :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (deltaR μ ρ * deltaR ν σ) * (v μ * v ν * v ρ * v σ)) =
      (∑ μ : Fin 4, v μ ^ 2) ^ 2 := by
    calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (deltaR μ ρ * deltaR ν σ) * (v μ * v ν * v ρ * v σ))
        = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (deltaR μ ρ * deltaR ν σ) * (v μ * v ρ * v ν * v σ) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ =>
              Finset.sum_congr rfl fun σ _ => by ring
      _ = (∑ μ : Fin 4, v μ ^ 2) ^ 2 := hP1
  have hP3 :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (deltaR μ σ * deltaR ν ρ) * (v μ * v ν * v ρ * v σ)) =
      (∑ μ : Fin 4, v μ ^ 2) ^ 2 := by
    calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (deltaR μ σ * deltaR ν ρ) * (v μ * v ν * v ρ * v σ))
        = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
            (deltaR μ σ * deltaR ν ρ) * (v μ * v ν * v ρ * v σ) := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      _ = ∑ μ : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            (deltaR μ σ * deltaR ν ρ) * (v μ * v σ * v ν * v ρ) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ =>
              Finset.sum_congr rfl fun ρ _ => by ring
      _ = (∑ μ : Fin 4, v μ ^ 2) ^ 2 := hP1
  have hSplit :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        ((A - 3 * B) * (deltaR μ ν * deltaR ν ρ * deltaR ρ σ) +
          B * (deltaR μ ν * deltaR ρ σ + deltaR μ ρ * deltaR ν σ + deltaR μ σ * deltaR ν ρ)) *
          v μ * v ν * v ρ * v σ) =
      (A - 3 * B) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (deltaR μ ν * deltaR ν ρ * deltaR ρ σ) * (v μ * v ν * v ρ * v σ)) +
      B *
        ((∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (deltaR μ ν * deltaR ρ σ) * (v μ * v ν * v ρ * v σ)) +
         (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (deltaR μ ρ * deltaR ν σ) * (v μ * v ν * v ρ * v σ)) +
         (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (deltaR μ σ * deltaR ν ρ) * (v μ * v ν * v ρ * v σ))) := by
    have hTerm : ∀ μ ν ρ σ : Fin 4,
        ((A - 3 * B) * (deltaR μ ν * deltaR ν ρ * deltaR ρ σ) +
          B * (deltaR μ ν * deltaR ρ σ + deltaR μ ρ * deltaR ν σ + deltaR μ σ * deltaR ν ρ)) *
          v μ * v ν * v ρ * v σ =
        (A - 3 * B) * ((deltaR μ ν * deltaR ν ρ * deltaR ρ σ) * (v μ * v ν * v ρ * v σ)) +
        B * ((deltaR μ ν * deltaR ρ σ) * (v μ * v ν * v ρ * v σ) +
             (deltaR μ ρ * deltaR ν σ) * (v μ * v ν * v ρ * v σ) +
             (deltaR μ σ * deltaR ν ρ) * (v μ * v ν * v ρ * v σ)) := by
      intro μ ν ρ σ; ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hSplit, hDiag4, hP1, hP2, hP3]
  ring

private theorem wf4_sym4_isotropy (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hSym23 : ∀ a b c d : Fin 4, S a b c d = S a c b d)
    (hSym34 : ∀ a b c d : Fin 4, S a b c d = S a b d c)
    (hFlip : ∀ α a b c d : Fin 4,
      S a b c d * (if a = α then (-1 : ℝ) else 1) * (if b = α then (-1 : ℝ) else 1) *
        (if c = α then (-1 : ℝ) else 1) * (if d = α then (-1 : ℝ) else 1) = S a b c d)
    (hSwap : ∀ α β a b c d : Fin 4,
      S (wf4SwapIdx α β a) (wf4SwapIdx α β b) (wf4SwapIdx α β c) (wf4SwapIdx α β d) = S a b c d)
    (hHalf : ∀ v : Fin 4 → ℝ, tensor4Form S (wf4HalfRefl v) = tensor4Form S v) :
    S 0 0 0 0 = 3 * S 0 0 1 1 ∧
    (∀ μ ν ρ σ : Fin 4,
      S μ ν ρ σ = S 0 0 1 1 *
        (deltaR μ ν * deltaR ρ σ + deltaR μ ρ * deltaR ν σ + deltaR μ σ * deltaR ν ρ)) ∧
    ((∑ μ : Fin 4, S μ μ 0 0) = 0 → ∀ μ ν ρ σ : Fin 4, S μ ν ρ σ = 0) := by
  have hAllEq : ∀ μ : Fin 4, S μ μ μ μ = S 0 0 0 0 := by
    intro μ
    have h := hSwap 0 μ 0 0 0 0
    simpa [wf4SwapIdx] using h
  have hPair : ∀ μ ν : Fin 4, μ ≠ ν → S μ μ ν ν = S 0 0 1 1 := by
    have h02 : S 0 0 2 2 = S 0 0 1 1 := by simpa [wf4SwapIdx] using hSwap 1 2 0 0 1 1
    have h03 : S 0 0 3 3 = S 0 0 1 1 := by simpa [wf4SwapIdx] using hSwap 1 3 0 0 1 1
    have h10 : S 1 1 0 0 = S 0 0 1 1 := by simpa [wf4SwapIdx] using hSwap 0 1 0 0 1 1
    have h20 : S 2 2 0 0 = S 0 0 1 1 := by
      have h := hSwap 0 2 0 0 2 2; simp only [wf4SwapIdx] at h; norm_num at h; linarith
    have h30 : S 3 3 0 0 = S 0 0 1 1 := by
      have h := hSwap 0 3 0 0 3 3; simp only [wf4SwapIdx] at h; norm_num at h; linarith
    have h12 : S 1 1 2 2 = S 0 0 1 1 := by
      have h := hSwap 0 1 0 0 2 2; simp only [wf4SwapIdx] at h; norm_num at h; linarith
    have h13 : S 1 1 3 3 = S 0 0 1 1 := by
      have h := hSwap 0 1 0 0 3 3; simp only [wf4SwapIdx] at h; norm_num at h; linarith
    have h21 : S 2 2 1 1 = S 0 0 1 1 := by
      have h := hSwap 0 2 0 0 1 1; simp only [wf4SwapIdx] at h; norm_num at h; linarith
    have h31 : S 3 3 1 1 = S 0 0 1 1 := by
      have h := hSwap 0 3 0 0 1 1; simp only [wf4SwapIdx] at h; norm_num at h; linarith
    have h23 : S 2 2 3 3 = S 0 0 1 1 := by
      have h := hSwap 0 2 0 0 3 3; simp only [wf4SwapIdx] at h; norm_num at h; linarith
    have h32 : S 3 3 2 2 = S 0 0 1 1 := by
      have h := hSwap 0 3 0 0 2 2; simp only [wf4SwapIdx] at h; norm_num at h; linarith
    intro μ ν hne
    fin_cases μ <;> fin_cases ν
    all_goals first
      | exact absurd rfl hne | rfl | exact h02 | exact h03 | exact h10
      | exact h12 | exact h13 | exact h20 | exact h21 | exact h23
      | exact h30 | exact h31 | exact h32
  have hHypercubic : ∀ μ ν ρ σ : Fin 4,
      S μ ν ρ σ =
        if μ = ν ∧ ν = ρ ∧ ρ = σ then S 0 0 0 0
        else if (μ = ν ∧ ρ = σ) ∨ (μ = ρ ∧ ν = σ) ∨ (μ = σ ∧ ν = ρ) then S 0 0 1 1
        else 0 := by
    intro μ ν ρ σ
    have hOdd : ∀ α : Fin 4,
        (if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) *
          (if ρ = α then (-1 : ℝ) else 1) * (if σ = α then (-1 : ℝ) else 1) = -1 →
        S μ ν ρ σ = 0 := by
      intro α hSign
      have hF := hFlip α μ ν ρ σ
      have hMul : S μ ν ρ σ * (-1) = S μ ν ρ σ := by
        calc S μ ν ρ σ * (-1)
            = S μ ν ρ σ * ((if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) *
                (if ρ = α then (-1 : ℝ) else 1) * (if σ = α then (-1 : ℝ) else 1)) := by
                rw [hSign]
          _ = S μ ν ρ σ * (if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) *
                (if ρ = α then (-1 : ℝ) else 1) * (if σ = α then (-1 : ℝ) else 1) := by ring
          _ = S μ ν ρ σ := hF
      linarith
    by_cases hAll : μ = ν ∧ ν = ρ ∧ ρ = σ
    · obtain ⟨rfl, rfl, rfl⟩ := hAll
      simp only [and_self, ↓reduceIte, hAllEq]
    · simp only [hAll, ↓reduceIte]
      by_cases h1 : μ = ν ∧ ρ = σ
      · obtain ⟨rfl, rfl⟩ := h1
        have hne : μ ≠ ρ := fun h => hAll ⟨rfl, h, rfl⟩
        simp only [true_and, true_or, ↓reduceIte, hPair μ ρ hne]
      · by_cases h2 : μ = ρ ∧ ν = σ
        · obtain ⟨rfl, rfl⟩ := h2
          have hne : μ ≠ ν := fun h => hAll ⟨h, h.symm, h⟩
          simp only [h1, true_and, true_or, or_true, ↓reduceIte]
          rw [hSym23, hPair μ ν hne]
        · by_cases h3 : μ = σ ∧ ν = ρ
          · obtain ⟨rfl, rfl⟩ := h3
            have hne : μ ≠ ν := fun h => hAll ⟨h, rfl, h.symm⟩
            simp only [h1, true_and, or_true, ↓reduceIte]
            rw [hSym34, hSym23, hPair μ ν hne]
          · simp only [h1, h2, h3, or_self, ↓reduceIte]
            -- Pure 6-way equality check: at least one of μ, ν, ρ appears an odd number of times!
            by_cases hμν : μ = ν
            · have hρσ : ρ ≠ σ := fun h => h1 ⟨hμν, h⟩
              by_cases hμρ : μ = ρ
              · exact hOdd σ (by
                  have h1' : μ ≠ σ := fun h => hρσ (hμρ.symm.trans h)
                  have h2' : ν ≠ σ := fun h => h1' (hμν.trans h)
                  simp [h1', h2', hρσ])
              · exact hOdd ρ (by
                  have hνρ : ν ≠ ρ := fun h => hμρ (hμν.trans h)
                  simp [hμρ, hνρ, Ne.symm hρσ])
            · by_cases hμρ : μ = ρ
              · have hνσ : ν ≠ σ := fun h => h2 ⟨hμρ, h⟩
                by_cases hμσ : μ = σ
                · exact hOdd ν (by
                    have hρν : ρ ≠ ν := fun h => hμν (hμρ.trans h)
                    simp [hμν, hρν, Ne.symm hνσ])
                · exact hOdd σ (by
                    have hρσ : ρ ≠ σ := fun h => hμσ (hμρ.trans h)
                    simp [hμσ, hνσ, hρσ])
              · by_cases hμσ : μ = σ
                · have hνρ : ν ≠ ρ := fun h => h3 ⟨hμσ, h⟩
                  exact hOdd ν (by
                    have hσν : σ ≠ ν := fun h => hμν (hμσ.trans h)
                    simp [hμν, Ne.symm hνρ, hσν])
                · exact hOdd μ (by simp [Ne.symm hμν, Ne.symm hμρ, Ne.symm hμσ])
  let e0 : Fin 4 → ℝ := fun μ => if μ = 0 then 1 else 0
  have hFormE0 : tensor4Form S e0 = S 0 0 0 0 := by
    rw [hypercubic_tensor4Form_eval S (S 0 0 0 0) (S 0 0 1 1) hHypercubic e0]
    simp only [Fin.sum_univ_four, e0]
    norm_num
  have hFormHalf : tensor4Form S (wf4HalfRefl e0) = (S 0 0 0 0 + 9 * S 0 0 1 1) / 4 := by
    rw [hypercubic_tensor4Form_eval S (S 0 0 0 0) (S 0 0 1 1) hHypercubic (wf4HalfRefl e0)]
    simp only [Fin.sum_univ_four, wf4HalfRefl, e0]
    norm_num
    ring
  have hHalfE0 := hHalf e0
  rw [hFormE0, hFormHalf] at hHalfE0
  have hA3B : S 0 0 0 0 = 3 * S 0 0 1 1 := by linarith
  have hIso : ∀ μ ν ρ σ : Fin 4,
      S μ ν ρ σ = S 0 0 1 1 *
        (deltaR μ ν * deltaR ρ σ + deltaR μ ρ * deltaR ν σ + deltaR μ σ * deltaR ν ρ) := by
    intro μ ν ρ σ
    rw [hHypercubic μ ν ρ σ, hA3B]
    by_cases h1 : μ = ν <;> by_cases h2 : ν = ρ <;> by_cases h3 : ρ = σ
    · subst h1; subst h2; subst h3; simp [deltaR]; ring
    · subst h1; subst h2; simp [deltaR, h3]
    · subst h1; subst h3; simp [deltaR, h2]
    · subst h1
      by_cases hμσ : μ = σ
      · subst hμσ; simp [deltaR, h2, h3]
      · simp [deltaR, h2, h3, hμσ]
    · subst h2; subst h3; simp [deltaR, h1]
    · subst h2
      by_cases hμσ : μ = σ
      · subst hμσ; simp [deltaR, h1, h3]
      · simp [deltaR, h1, h3, hμσ]
    · subst h3
      by_cases hμρ : μ = ρ
      · subst hμρ; simp [deltaR, h1, h2]
      · simp [deltaR, h1, h2, hμρ]
    · by_cases hμρ : μ = ρ <;> by_cases hνσ : ν = σ <;> by_cases hμσ : μ = σ <;>
        by_cases hνρ : ν = ρ
      all_goals try exact absurd (hμσ.trans hνσ.symm) h1
      all_goals try exact absurd (hμρ.trans hνρ.symm) h1
      all_goals simp [deltaR, h1, h2, h3, hμρ, hνσ, hμσ, hνρ]
  refine ⟨hA3B, hIso, ?_⟩
  intro hTr μ ν ρ σ
  have hTrEq : (∑ α : Fin 4, S α α 0 0) = 6 * S 0 0 1 1 := by
    simp only [Fin.sum_univ_four]
    rw [hIso 0 0 0 0, hIso 1 1 0 0, hIso 2 2 0 0, hIso 3 3 0 0]
    simp only [deltaR]
    norm_num
    ring
  have hB0 : S 0 0 1 1 = 0 := by linarith
  rw [hIso μ ν ρ σ, hB0, zero_mul]

/-- Explicit involutive bijection on `Fin 24` induced by `R_half = I - (1/2) J` on `root24`. -/
def wf4HalfPerm (r : Fin 24) : Fin 24 :=
  match r.val with
  | 0 => 23 | 1 => 1  | 2 => 2  | 3 => 20
  | 4 => 19 | 5 => 5  | 6 => 6  | 7 => 16
  | 8 => 15 | 9 => 9  | 10 => 10 | 11 => 12
  | 12 => 11 | 13 => 13 | 14 => 14 | 15 => 8
  | 16 => 7 | 17 => 17 | 18 => 18 | 19 => 4
  | 20 => 3 | 21 => 21 | 22 => 22 | _ => 0

private theorem wf4HalfPerm_props :
    (∀ r : Fin 24, wf4HalfPerm (wf4HalfPerm r) = r) ∧
    (∀ r : Fin 24, ∀ μ : Fin 4,
      (root24 (wf4HalfPerm r) μ : ℤ) = wf4HalfReflInt (root24 r) μ) ∧
    (∀ r : Fin 24, (2 : ℤ) ∣ (∑ μ : Fin 4, root24 r μ)) := by
  decide

/-- Computable lookup of a `D_4` root index matching integer vector `v`. -/
def findRoot24 (v : Fin 4 → ℤ) : Fin 24 :=
  ((List.finRange 24).find? (fun r => decide (∀ μ : Fin 4, root24 r μ = v μ))).getD 0

/-- Involutive bijection on `Fin 24` induced by coordinate sign flip `F_α`. -/
def wf4FlipPerm (α : Fin 4) (r : Fin 24) : Fin 24 :=
  findRoot24 (fun μ => if μ = α then -root24 r μ else root24 r μ)

/-- Involutive bijection on `Fin 24` induced by coordinate swap `σ_{αβ}`. -/
def wf4SwapPerm (α β : Fin 4) (r : Fin 24) : Fin 24 :=
  findRoot24 (fun μ => root24 r (wf4SwapIdx α β μ))

private theorem wf4FlipSwapPerm_props :
    (∀ α : Fin 4, ∀ r : Fin 24, wf4FlipPerm α (wf4FlipPerm α r) = r) ∧
    (∀ α : Fin 4, ∀ r : Fin 24, ∀ μ : Fin 4,
      root24 (wf4FlipPerm α r) μ = if μ = α then -root24 r μ else root24 r μ) ∧
    (∀ α β : Fin 4, ∀ r : Fin 24, wf4SwapPerm α β (wf4SwapPerm α β r) = r) ∧
    (∀ α β : Fin 4, ∀ r : Fin 24, ∀ μ : Fin 4,
      root24 (wf4SwapPerm α β r) μ = root24 r (wf4SwapIdx α β μ)) := by
  decide

private theorem wf4Degree6Aniso_eval_and_invariance :
    (∀ α : Fin 4, ∀ k : Fin 4 → ℝ, wf4Degree6Aniso (wf4Flip α k) = wf4Degree6Aniso k) ∧
    (∀ α β : Fin 4, ∀ k : Fin 4 → ℝ, wf4Degree6Aniso (wf4Swap α β k) = wf4Degree6Aniso k) ∧
    (∀ k : Fin 4 → ℝ, wf4Degree6Aniso (wf4HalfRefl k) = wf4Degree6Aniso k) ∧
    wf4Degree6Aniso (fun μ => if μ = 0 then 1 else 0) = -3 ∧
    wf4Degree6Aniso (fun μ => if μ = 0 ∨ μ = 1 then 1 else 0) = 24 := by
  obtain ⟨hInv, hMap, hEven⟩ := wf4HalfPerm_props
  obtain ⟨hFlipInv, hFlipMap, hSwapInv, hSwapMap⟩ := wf4FlipSwapPerm_props
  obtain ⟨hOrthFlip, hOrthSwap, hOrthHalf, _, _, _⟩ := wf4_generators_orthogonal_and_root_closed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α k
    unfold wf4Degree6Aniso
    rw [hOrthFlip α k]
    congr 1
    have hDot : ∀ r : Fin 24,
        (∑ μ : Fin 4, (root24 r μ : ℝ) * wf4Flip α k μ) =
          ∑ μ : Fin 4, (root24 (wf4FlipPerm α r) μ : ℝ) * k μ := by
      intro r
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hFlipMap α r μ]
      unfold wf4Flip
      by_cases hμα : μ = α
      · simp [hμα]
      · simp [hμα]
    simp_rw [hDot]
    exact Fintype.sum_equiv ⟨wf4FlipPerm α, wf4FlipPerm α, hFlipInv α, hFlipInv α⟩ _ _ fun _ => rfl
  · intro α β k
    unfold wf4Degree6Aniso
    rw [hOrthSwap α β k]
    congr 1
    have hDot : ∀ r : Fin 24,
        (∑ μ : Fin 4, (root24 r μ : ℝ) * wf4Swap α β k μ) =
          ∑ μ : Fin 4, (root24 (wf4SwapPerm α β r) μ : ℝ) * k μ := by
      intro r
      have hSwapInvIdx : ∀ μ : Fin 4, wf4SwapIdx α β (wf4SwapIdx α β μ) = μ := by
        intro μ; fin_cases α <;> fin_cases β <;> fin_cases μ <;> decide
      have hTerm : ∀ μ : Fin 4,
          (root24 r μ : ℝ) * wf4Swap α β k μ =
            (root24 (wf4SwapPerm α β r) (wf4SwapIdx α β μ) : ℝ) * k (wf4SwapIdx α β μ) := by
        intro μ
        rw [hSwapMap α β r (wf4SwapIdx α β μ), hSwapInvIdx μ]
        rfl
      simp_rw [hTerm]
      exact Fintype.sum_equiv ⟨wf4SwapIdx α β, wf4SwapIdx α β, hSwapInvIdx, hSwapInvIdx⟩ _ _ fun _ => rfl
    simp_rw [hDot]
    exact Fintype.sum_equiv ⟨wf4SwapPerm α β, wf4SwapPerm α β, hSwapInv α β, hSwapInv α β⟩ _ _ fun _ => rfl
  · intro k
    unfold wf4Degree6Aniso
    rw [(hOrthHalf k).2]
    congr 1
    have hDot : ∀ r : Fin 24,
        (∑ μ : Fin 4, (root24 r μ : ℝ) * wf4HalfRefl k μ) =
          ∑ μ : Fin 4, (root24 (wf4HalfPerm r) μ : ℝ) * k μ := by
      intro r
      have hHalfReal : ∀ μ : Fin 4,
          (root24 (wf4HalfPerm r) μ : ℝ) =
            (root24 r μ : ℝ) - (1 / 2 : ℝ) * ∑ α : Fin 4, (root24 r α : ℝ) := by
        intro μ
        obtain ⟨m, hm⟩ := hEven r
        have hZ : root24 (wf4HalfPerm r) μ = root24 r μ - m := by
          have h1 := hMap r μ
          unfold wf4HalfReflInt at h1
          rw [hm, Int.mul_ediv_cancel_left m (by decide : (2 : ℤ) ≠ 0)] at h1
          exact h1
        have hCastZ := congrArg (Int.cast : ℤ → ℝ) hZ
        have hCastSum := congrArg (Int.cast : ℤ → ℝ) hm
        simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hCastZ hCastSum
        linarith
      simp_rw [hHalfReal]
      unfold wf4HalfRefl
      simp only [Fin.sum_univ_four]
      ring
    simp_rw [hDot]
    exact Fintype.sum_equiv ⟨wf4HalfPerm, wf4HalfPerm, hInv, hInv⟩ _ _ fun _ => rfl
  · have hInt : (∑ r : Fin 24, (root24 r 0) ^ 6) = 12 := by decide
    unfold wf4Degree6Aniso
    have hR : (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * (if μ = 0 then (1 : ℝ) else 0)) ^ 6) =
        ((∑ r : Fin 24, (root24 r 0) ^ 6 : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.sum_univ_four]
      simp only [Int.cast_pow]
      norm_num
    rw [hR, hInt, Fin.sum_univ_four]
    norm_num
  · have hInt : (∑ r : Fin 24, (root24 r 0 + root24 r 1) ^ 6) = 144 := by decide
    unfold wf4Degree6Aniso
    have hR : (∑ r : Fin 24,
          (∑ μ : Fin 4, (root24 r μ : ℝ) * (if μ = 0 ∨ μ = 1 then (1 : ℝ) else 0)) ^ 6) =
        ((∑ r : Fin 24, (root24 r 0 + root24 r 1) ^ 6 : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.sum_univ_four]
      simp only [Int.cast_pow, Int.cast_add]
      norm_num
    rw [hR, hInt, Fin.sum_univ_four]
    norm_num

/-- Headline Theorem 3: All-Loop `W(F_4)` Euclidean Schur and 5-Design Vanishing
    (`Sym^2_0 = 0`, `Sym^4_0 = 0`), Explicit Leading Dim-8 Anisotropy, and `(E / M_Pl)^4` Suppression. -/
theorem thm_whlr_wf4_all_loop_sym2_and_sym4_vanishing :
    ((∀ α : Fin 4, ∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
        root24 r' μ = if μ = α then -root24 r μ else root24 r μ) ∧
     (∀ α β : Fin 4, ∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
        root24 r' μ = root24 r (wf4SwapIdx α β μ)) ∧
     (∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
        root24 r' μ = wf4HalfReflInt (root24 r) μ)) ∧
    (∀ T : Fin 4 → Fin 4 → ℝ,
      (∀ α μ ν : Fin 4,
        T μ ν * (if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) = T μ ν) →
      (∀ α β μ ν : Fin 4, T (wf4SwapIdx α β μ) (wf4SwapIdx α β ν) = T μ ν) →
      (∀ μ ν : Fin 4, T μ ν = T 0 0 * deltaR μ ν) ∧
      ((∑ μ : Fin 4, T μ μ) = 0 → ∀ μ ν : Fin 4, T μ ν = 0)) ∧
    (∀ S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ a b c d : Fin 4, S a b c d = S a c b d) →
      (∀ a b c d : Fin 4, S a b c d = S a b d c) →
      (∀ α a b c d : Fin 4,
        S a b c d * (if a = α then (-1 : ℝ) else 1) * (if b = α then (-1 : ℝ) else 1) *
          (if c = α then (-1 : ℝ) else 1) * (if d = α then (-1 : ℝ) else 1) = S a b c d) →
      (∀ α β a b c d : Fin 4,
        S (wf4SwapIdx α β a) (wf4SwapIdx α β b) (wf4SwapIdx α β c) (wf4SwapIdx α β d) = S a b c d) →
      (∀ v : Fin 4 → ℝ, tensor4Form S (wf4HalfRefl v) = tensor4Form S v) →
      S 0 0 0 0 = 3 * S 0 0 1 1 ∧
      (∀ μ ν ρ σ : Fin 4,
        S μ ν ρ σ = S 0 0 1 1 *
          (deltaR μ ν * deltaR ρ σ + deltaR μ ρ * deltaR ν σ + deltaR μ σ * deltaR ν ρ)) ∧
      ((∑ μ : Fin 4, S μ μ 0 0) = 0 → ∀ μ ν ρ σ : Fin 4, S μ ν ρ σ = 0)) ∧
    (((∀ α : Fin 4, ∀ k : Fin 4 → ℝ, wf4Degree6Aniso (wf4Flip α k) = wf4Degree6Aniso k) ∧
      (∀ α β : Fin 4, ∀ k : Fin 4 → ℝ, wf4Degree6Aniso (wf4Swap α β k) = wf4Degree6Aniso k) ∧
      (∀ k : Fin 4 → ℝ, wf4Degree6Aniso (wf4HalfRefl k) = wf4Degree6Aniso k)) ∧
     wf4Degree6Aniso (fun μ => if μ = 0 then 1 else 0) = -3 ∧
     wf4Degree6Aniso (fun μ => if μ = 0 ∨ μ = 1 then 1 else 0) = 24 ∧
     (∀ eRatio : ℝ, 0 ≤ eRatio → eRatio ≤ (10 : ℝ) ^ (-14 : ℝ) →
       eRatio ^ 4 ≤ (10 : ℝ) ^ (-56 : ℝ) ∧ (10 : ℝ) ^ (-56 : ℝ) < (10 : ℝ) ^ (-15 : ℝ))) := by
  obtain ⟨_, _, _, hF, hS, hH⟩ := wf4_generators_orthogonal_and_root_closed
  obtain ⟨hD6F, hD6S, hD6H, hD6e0, hD6e01⟩ := wf4Degree6Aniso_eval_and_invariance
  refine ⟨⟨hF, hS, hH⟩, wf4_sym2_schur, wf4_sym4_isotropy, ⟨⟨hD6F, hD6S, hD6H⟩, hD6e0, hD6e01, ?_⟩⟩
  intro eRatio h0 hLe
  have hPow4 : eRatio ^ (4 : ℕ) ≤ ((10 : ℝ) ^ (-14 : ℝ)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ h0 hLe 4
  have hEq56 : ((10 : ℝ) ^ (-14 : ℝ)) ^ (4 : ℕ) = (10 : ℝ) ^ (-56 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  rw [hEq56] at hPow4
  refine ⟨hPow4, ?_⟩
  exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 10)).mpr (by norm_num)

/-! ## Section 4: Osterwalder-Schrader 12-Hyperplane Reflection Closure vs Fixed-Slice `O_h × ℤ_t` Breaking -/

/-- Exact integer reflection `s_a(x) = x - (r_a · x) r_a` across positive `D_4` root hyperplane `a`. -/
def d4RootReflectZ (a : Fin 12) (x : Fin 4 → ℤ) (μ : Fin 4) : ℤ :=
  x μ - (∑ ν : Fin 4, posRoot a ν * x ν) * posRoot a μ

/-- Real reflection `s_a(p) = p - (r_a · p) r_a` across positive `D_4` root hyperplane `a`. -/
def d4RootReflectR (a : Fin 12) (p : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  p μ - (∑ ν : Fin 4, (posRoot a ν : ℝ) * p ν) * (posRoot a μ : ℝ)

/-- Quadratic form `p^T Z p` of a rank-2 Euclidean kinetic tensor `Z`. -/
def quadForm2 (Z : Fin 4 → Fin 4 → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, Z μ ν * p μ * p ν

/-- Canonical `O_h`-invariant traceless fixed-foliation tensor `E_fol = diag(-3/4, 1/4, 1/4, 1/4)`. -/
noncomputable def foliationTensor (μ ν : Fin 4) : ℝ :=
  if μ = ν then (if μ = 0 then -(3 / 4 : ℝ) else 1 / 4) else 0

private theorem d4_twelve_reflections_closed :
    (∀ a : Fin 12, ∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
      root24 r' μ = d4RootReflectZ a (root24 r) μ) ∧
    (∀ a : Fin 12, ∀ x : Fin 4 → ℤ,
      (∀ μ : Fin 4, d4RootReflectZ a (d4RootReflectZ a x) μ = x μ) ∧
      ((2 : ℤ) ∣ (∑ μ : Fin 4, x μ) → (2 : ℤ) ∣ (∑ μ : Fin 4, d4RootReflectZ a x μ))) := by
  refine ⟨by decide, ?_⟩
  intro a x
  constructor
  · intro μ
    have hNorm : (∑ ν : Fin 4, posRoot a ν * posRoot a ν) = 2 := by
      have h := posRoot_normSq a
      simpa only [sq] using h
    have hDot : (∑ ν : Fin 4, posRoot a ν * d4RootReflectZ a x ν) =
        -(∑ ν : Fin 4, posRoot a ν * x ν) := by
      unfold d4RootReflectZ
      have hSplit :
          (∑ ν : Fin 4, posRoot a ν * (x ν - (∑ ρ : Fin 4, posRoot a ρ * x ρ) * posRoot a ν)) =
          (∑ ν : Fin 4, posRoot a ν * x ν) -
            (∑ ρ : Fin 4, posRoot a ρ * x ρ) * (∑ ν : Fin 4, posRoot a ν * posRoot a ν) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hSplit, hNorm]
      ring
    change d4RootReflectZ a x μ - (∑ ν : Fin 4, posRoot a ν * d4RootReflectZ a x ν) * posRoot a μ = x μ
    rw [hDot]
    unfold d4RootReflectZ
    ring
  · intro ⟨k, hk⟩
    have hEvenSum : (2 : ℤ) ∣ (∑ μ : Fin 4, posRoot a μ) := by
      fin_cases a <;> decide
    obtain ⟨m, hm⟩ := hEvenSum
    refine ⟨k - (∑ ν : Fin 4, posRoot a ν * x ν) * m, ?_⟩
    have hExpand :
        (∑ μ : Fin 4, d4RootReflectZ a x μ) =
          (∑ μ : Fin 4, x μ) - (∑ ν : Fin 4, posRoot a ν * x ν) * (∑ μ : Fin 4, posRoot a μ) := by
      unfold d4RootReflectZ
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hExpand, hk, hm]
    ring

private theorem wd4_reflection_invariance_forces_isotropic (Z : Fin 4 → Fin 4 → ℝ)
    (hSym : ∀ μ ν : Fin 4, Z μ ν = Z ν μ)
    (hRefl : ∀ a : Fin 12, ∀ p : Fin 4 → ℝ, quadForm2 Z (d4RootReflectR a p) = quadForm2 Z p) :
    ∀ μ ν : Fin 4, Z μ ν = Z 0 0 * deltaR μ ν := by
  let e : Fin 4 → Fin 4 → ℝ := fun α μ => if μ = α then 1 else 0
  have hQBasis : ∀ α : Fin 4, quadForm2 Z (e α) = Z α α := by
    intro α
    unfold quadForm2
    rw [Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single α]
      · simp [e]
      · intro ν _ hν; simp [e, hν]
      · intro h; exact absurd (Finset.mem_univ α) h
    · intro μ _ hμ
      refine Finset.sum_eq_zero fun ν _ => ?_; simp [e, hμ]
    · intro h; exact absurd (Finset.mem_univ α) h
  have hQComb : ∀ (α β : Fin 4) (s : ℝ),
      quadForm2 Z (fun μ => e α μ + s * e β μ) =
        Z α α + s ^ 2 * Z β β + 2 * s * Z α β := by
    intro α β s
    have hTerm : ∀ μ ν : Fin 4,
        Z μ ν * (e α μ + s * e β μ) * (e α ν + s * e β ν) =
        (Z μ ν * e α μ * e α ν) + s ^ 2 * (Z μ ν * e β μ * e β ν) +
          s * (Z μ ν * e α μ * e β ν) + s * (Z μ ν * e β μ * e α ν) := by
      intro μ ν; ring
    have hCross : ∀ u v : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, Z μ ν * e u μ * e v ν) = Z u v := by
      intro u v
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp [e]
        · intro ν _ hν; simp only [e, ↓reduceIte, hν, mul_zero]
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro μ _ hμ
        refine Finset.sum_eq_zero fun ν _ => ?_
        dsimp only [e]; rw [ite_eq_right (by exact fun h => False.elim (hμ h))]; ring
      · intro h; exact absurd (Finset.mem_univ u) h
    unfold quadForm2
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hCross α α, hCross β β, hCross α β, hCross β α, hSym β α]
    ring
  have hCastRefl : ∀ (a : Fin 12) (x y : Fin 4 → ℤ),
      (∀ μ : Fin 4, d4RootReflectZ a x μ = y μ) →
      d4RootReflectR a (fun i => (x i : ℝ)) = fun i => (y i : ℝ) := by
    intro a x y hZ
    ext μ
    have hC := congrArg (Int.cast : ℤ → ℝ) (hZ μ)
    simpa only [d4RootReflectZ, d4RootReflectR, Int.cast_sub, Int.cast_mul, Int.cast_sum] using hC
  let eZ : Fin 4 → Fin 4 → ℤ := fun α μ => if μ = α then 1 else 0
  have heCast : ∀ α : Fin 4, (fun i => (eZ α i : ℝ)) = e α := by
    intro α; ext μ; simp [eZ, e]
  have hCombCast : ∀ (α β : Fin 4) (s : ℤ),
      (fun i => ((eZ α i + s * eZ β i : ℤ) : ℝ)) = fun i => e α i + (s : ℝ) * e β i := by
    intro α β s; ext μ; simp [eZ, e]
  have hD1 : Z 1 1 = Z 0 0 := by
    have h := hRefl 1 (e 0)
    have hMap : d4RootReflectR 1 (e 0) = e 1 := by
      rw [← heCast 0, ← heCast 1]; exact hCastRefl 1 (eZ 0) (eZ 1) (by decide)
    rw [hMap, hQBasis 1, hQBasis 0] at h; exact h
  have hD2 : Z 2 2 = Z 0 0 := by
    have h := hRefl 3 (e 0)
    have hMap : d4RootReflectR 3 (e 0) = e 2 := by
      rw [← heCast 0, ← heCast 2]; exact hCastRefl 3 (eZ 0) (eZ 2) (by decide)
    rw [hMap, hQBasis 2, hQBasis 0] at h; exact h
  have hD3 : Z 3 3 = Z 0 0 := by
    have h := hRefl 5 (e 0)
    have hMap : d4RootReflectR 5 (e 0) = e 3 := by
      rw [← heCast 0, ← heCast 3]; exact hCastRefl 5 (eZ 0) (eZ 3) (by decide)
    rw [hMap, hQBasis 3, hQBasis 0] at h; exact h
  have hAux : ∀ (aP aM : Fin 12) (w u v : Fin 4),
      (∀ μ : Fin 4, d4RootReflectZ aP (fun i => eZ w i + 1 * eZ v i) μ = eZ v μ + (-1) * eZ u μ) →
      (∀ μ : Fin 4, d4RootReflectZ aM (fun i => eZ w i + 1 * eZ v i) μ = eZ v μ + 1 * eZ u μ) →
      Z v u = 0 := by
    intro aP aM w u v hPZ hMZ
    have hP : d4RootReflectR aP (fun i => e w i + (1 : ℝ) * e v i) = fun i => e v i + (-1 : ℝ) * e u i := by
      have h1 := hCastRefl aP (fun i => eZ w i + 1 * eZ v i) (fun i => eZ v i + (-1) * eZ u i) hPZ
      simpa only [hCombCast, Int.cast_one, Int.cast_neg] using h1
    have hM : d4RootReflectR aM (fun i => e w i + (1 : ℝ) * e v i) = fun i => e v i + (1 : ℝ) * e u i := by
      have h1 := hCastRefl aM (fun i => eZ w i + 1 * eZ v i) (fun i => eZ v i + 1 * eZ u i) hMZ
      simpa only [hCombCast, Int.cast_one] using h1
    have h1 := hRefl aP (fun i => e w i + (1 : ℝ) * e v i)
    have h2 := hRefl aM (fun i => e w i + (1 : ℝ) * e v i)
    rw [hP, hQComb v u (-1)] at h1
    rw [hM, hQComb v u 1] at h2
    linarith
  have h01 : Z 0 1 = 0 := hAux 6 7 2 1 0 (by decide) (by decide)
  have h02 : Z 0 2 = 0 := hAux 6 7 1 2 0 (by decide) (by decide)
  have h03 : Z 0 3 = 0 := hAux 8 9 1 3 0 (by decide) (by decide)
  have h12 : Z 1 2 = 0 := hAux 2 3 0 2 1 (by decide) (by decide)
  have h13 : Z 1 3 = 0 := hAux 4 5 0 3 1 (by decide) (by decide)
  have h23 : Z 2 3 = 0 := hAux 4 5 0 3 2 (by decide) (by decide)
  intro μ ν
  fin_cases μ <;> fin_cases ν <;> (simp only [deltaR]; norm_num)
  all_goals first
    | exact hD1 | exact hD2 | exact hD3
    | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
    | exact (hSym 1 0).trans h01 | exact (hSym 2 0).trans h02 | exact (hSym 3 0).trans h03
    | exact (hSym 2 1).trans h12 | exact (hSym 3 1).trans h13 | exact (hSym 3 2).trans h23

private theorem oh_sym2_traceless_1d_classification :
    (∀ μ ν : Fin 4, foliationTensor μ ν = foliationTensor ν μ) ∧
    (∑ μ : Fin 4, foliationTensor μ μ) = 0 ∧
    (∀ α : Fin 4, α ≠ 0 → ∀ μ ν : Fin 4,
      foliationTensor μ ν * (if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) =
        foliationTensor μ ν) ∧
    (∀ α β : Fin 4, α ≠ 0 → β ≠ 0 → ∀ μ ν : Fin 4,
      foliationTensor (wf4SwapIdx α β μ) (wf4SwapIdx α β ν) = foliationTensor μ ν) ∧
    foliationTensor 1 1 ≠ foliationTensor 0 0 ∧
    (∀ T : Fin 4 → Fin 4 → ℝ,
      (∑ μ : Fin 4, T μ μ) = 0 →
      (∀ α : Fin 4, α ≠ 0 → ∀ μ ν : Fin 4,
        T μ ν * (if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) = T μ ν) →
      (∀ α β : Fin 4, α ≠ 0 → β ≠ 0 → ∀ μ ν : Fin 4,
        T (wf4SwapIdx α β μ) (wf4SwapIdx α β ν) = T μ ν) →
      ∀ μ ν : Fin 4, T μ ν = (-(4 / 3 : ℝ) * T 0 0) * foliationTensor μ ν) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν; fin_cases μ <;> fin_cases ν <;> simp [foliationTensor]
  · simp [Fin.sum_univ_four, foliationTensor]; norm_num
  · intro α hα μ ν
    fin_cases α <;> try exact absurd rfl hα
    all_goals (fin_cases μ <;> fin_cases ν <;> simp [foliationTensor])
  · intro α β hα hβ μ ν
    fin_cases α <;> try exact absurd rfl hα
    all_goals (fin_cases β <;> try exact absurd rfl hβ)
    all_goals (fin_cases μ <;> fin_cases ν <;> simp [foliationTensor, wf4SwapIdx])
  · simp [foliationTensor]; norm_num
  · intro T hTr hFlip hSwap
    have hT22 : T 2 2 = T 1 1 := by
      have h := hSwap 1 2 (by decide) (by decide) 1 1
      simpa [wf4SwapIdx] using h
    have hT33 : T 3 3 = T 1 1 := by
      have h := hSwap 1 3 (by decide) (by decide) 1 1
      simpa [wf4SwapIdx] using h
    have hT11 : T 1 1 = -(1 / 3 : ℝ) * T 0 0 := by
      simp only [Fin.sum_univ_four] at hTr
      linarith
    have hOff : ∀ μ ν : Fin 4, μ ≠ ν → T μ ν = 0 := by
      intro μ ν hne
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hν0 : ν ≠ 0 := Ne.symm hne
        have hF := hFlip ν hν0 0 ν
        simp only [Ne.symm hν0, ↓reduceIte] at hF
        linarith
      · have hF := hFlip μ hμ0 μ ν
        simp only [↓reduceIte, Ne.symm hne] at hF
        linarith
    intro μ ν
    by_cases hμν : μ = ν
    · subst hμν
      fin_cases μ <;> (simp only [foliationTensor]; norm_num; linarith)
    · simp only [foliationTensor, hμν, ↓reduceIte, mul_zero]
      exact hOff μ ν hμν

/-- Headline Theorem 4: Osterwalder-Schrader 12-Hyperplane `D_4` Reflection Reconstruction
    (`δc = 0` to all loops) vs Fixed-Slice `O_h × ℤ_t` Breaking (`O(α)` Collins-Perez Splitting). -/
theorem thm_whlr_os_reflection_positivity_vs_oh_foliation_breaking :
    ((∀ a : Fin 12, ∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
        root24 r' μ = d4RootReflectZ a (root24 r) μ) ∧
     (∀ a : Fin 12, ∀ x : Fin 4 → ℤ,
        (∀ μ : Fin 4, d4RootReflectZ a (d4RootReflectZ a x) μ = x μ) ∧
        ((2 : ℤ) ∣ (∑ μ : Fin 4, x μ) → (2 : ℤ) ∣ (∑ μ : Fin 4, d4RootReflectZ a x μ)))) ∧
    (∀ Z : Fin 4 → Fin 4 → ℝ,
      (∀ μ ν : Fin 4, Z μ ν = Z ν μ) →
      (∀ a : Fin 12, ∀ p : Fin 4 → ℝ, quadForm2 Z (d4RootReflectR a p) = quadForm2 Z p) →
      0 < Z 0 0 →
      (∀ μ ν : Fin 4, Z μ ν = Z 0 0 * deltaR μ ν) ∧
      Z 1 1 / Z 0 0 = 1) ∧
    ((∀ μ ν : Fin 4, foliationTensor μ ν = foliationTensor ν μ) ∧
     (∑ μ : Fin 4, foliationTensor μ μ) = 0 ∧
     foliationTensor 1 1 ≠ foliationTensor 0 0 ∧
     (∀ T : Fin 4 → Fin 4 → ℝ,
       (∑ μ : Fin 4, T μ μ) = 0 →
       (∀ α : Fin 4, α ≠ 0 → ∀ μ ν : Fin 4,
         T μ ν * (if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) = T μ ν) →
       (∀ α β : Fin 4, α ≠ 0 → β ≠ 0 → ∀ μ ν : Fin 4,
         T (wf4SwapIdx α β μ) (wf4SwapIdx α β ν) = T μ ν) →
       ∀ μ ν : Fin 4, T μ ν = (-(4 / 3 : ℝ) * T 0 0) * foliationTensor μ ν)) ∧
    (∀ α κ : ℝ, 0 < 1 - (3 / 4 : ℝ) * α * κ →
      let Z : Fin 4 → Fin 4 → ℝ := fun μ ν => deltaR μ ν + α * κ * foliationTensor μ ν
      Z 1 1 / Z 0 0 - 1 = (α * κ) / (1 - (3 / 4 : ℝ) * α * κ) ∧
      (α * κ ≠ 0 → Z 1 1 / Z 0 0 ≠ 1)) := by
  obtain ⟨hSymF, hTrF, _, _, hBrkF, hClassF⟩ := oh_sym2_traceless_1d_classification
  refine ⟨d4_twelve_reflections_closed, ?_, ⟨hSymF, hTrF, hBrkF, hClassF⟩, ?_⟩
  · intro Z hSym hRefl hPos
    have hIso := wd4_reflection_invariance_forces_isotropic Z hSym hRefl
    refine ⟨hIso, ?_⟩
    rw [hIso 1 1]
    simp only [deltaR, ↓reduceIte, mul_one]
    exact div_self (ne_of_gt hPos)
  · intro α κ hDen
    dsimp only
    have hZ0 : deltaR 0 0 + α * κ * foliationTensor 0 0 = 1 - (3 / 4 : ℝ) * α * κ := by
      simp [deltaR, foliationTensor]; ring
    have hZ1 : deltaR 1 1 + α * κ * foliationTensor 1 1 = 1 + (1 / 4 : ℝ) * α * κ := by
      simp [deltaR, foliationTensor]; ring
    rw [hZ0, hZ1]
    have hDenNe : 1 - (3 / 4 : ℝ) * α * κ ≠ 0 := ne_of_gt hDen
    have hEq : (1 + (1 / 4 : ℝ) * α * κ) / (1 - (3 / 4 : ℝ) * α * κ) - 1 =
        (α * κ) / (1 - (3 / 4 : ℝ) * α * κ) := by
      rw [div_sub_one hDenNe]
      congr 1
      ring
    refine ⟨hEq, ?_⟩
    intro hAK hOne
    have hZero : (α * κ) / (1 - (3 / 4 : ℝ) * α * κ) = 0 := by linarith
    exact hAK ((div_eq_zero_iff.mp hZero).resolve_right hDenNe)

/-! ## Section 5: Floquet Zone-Folding vs Hurwitz-Irrational Aperiodic vs Poisson-Sprinkled Averaging -/

/-- Exact 2-band Bragg / Floquet zone-folding gap `2 √(δk^2 + V_1^2)` at `k = π / (P a) + δk`. -/
noncomputable def floquetBraggGap (δk V1 : ℝ) : ℝ :=
  2 * Real.sqrt (δk ^ 2 + V1 ^ 2)

/-- Cesàro phase sum `C_T(θ) = (1 / T) ∑_{t < T} e^{i t θ}` for step angle `θ`. -/
noncomputable def phaseCesaroAvg (θ : ℝ) (T : ℕ) : ℂ :=
  (1 / (T : ℂ)) * ∑ t : Fin T, phaseC ((t.val : ℝ) * θ)

private theorem phaseC_geom_sum (θ : ℝ) (T : ℕ) :
    (phaseC θ - 1) * (∑ t : Fin T, phaseC ((t.val : ℝ) * θ)) =
      phaseC ((T : ℝ) * θ) - 1 := by
  induction T with
  | zero =>
    simp [phaseC_zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]
    have hStep : phaseC θ * phaseC ((n : ℝ) * θ) = phaseC (((n : ℝ) + 1) * θ) := by
      rw [phaseC_mul]
      congr 1
      ring
    calc (phaseC ((n : ℝ) * θ) - 1) + (phaseC θ - 1) * phaseC ((n : ℝ) * θ)
        = phaseC θ * phaseC ((n : ℝ) * θ) - 1 := by ring
      _ = phaseC (((n : ℝ) + 1) * θ) - 1 := by rw [hStep]

private theorem phaseC_sub_one_normSq (θ : ℝ) :
    Complex.normSq (phaseC θ - 1) = 2 * (1 - Real.cos θ) := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, phaseC_re, phaseC_im]
  have hCS := Real.cos_sq_add_sin_sq θ
  nlinarith

private theorem phaseCesaroAvg_bound (θ : ℝ) (T : ℕ) (hT : 0 < T) (hCos : 0 < 1 - Real.cos θ) :
    Complex.normSq (phaseCesaroAvg θ T) ≤ 2 / ((T : ℝ) ^ 2 * (1 - Real.cos θ)) := by
  have hDenNorm : Complex.normSq (phaseC θ - 1) = 2 * (1 - Real.cos θ) :=
    phaseC_sub_one_normSq θ
  have hDenPos : 0 < Complex.normSq (phaseC θ - 1) := by linarith
  have hDenNe : phaseC θ - 1 ≠ 0 := by
    intro h0
    rw [h0, Complex.normSq_zero] at hDenPos
    linarith
  have hGeom := phaseC_geom_sum θ T
  have hSum : (∑ t : Fin T, phaseC ((t.val : ℝ) * θ)) =
      (phaseC ((T : ℝ) * θ) - 1) / (phaseC θ - 1) :=
    eq_div_of_mul_eq hDenNe (by rw [mul_comm]; exact hGeom)
  unfold phaseCesaroAvg
  rw [hSum, map_mul, map_div₀, map_div₀, Complex.normSq_one, Complex.normSq_natCast,
    ← sq, phaseC_sub_one_normSq ((T : ℝ) * θ), hDenNorm]
  have hCosGe : -1 ≤ Real.cos ((T : ℝ) * θ) := Real.neg_one_le_cos _
  have hNumLe : 2 * (1 - Real.cos ((T : ℝ) * θ)) ≤ 4 := by linarith
  have hT2Pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have h2CosPos : 0 < 2 * (1 - Real.cos θ) := by linarith
  calc 1 / (T : ℝ) ^ 2 * (2 * (1 - Real.cos ((T : ℝ) * θ)) / (2 * (1 - Real.cos θ)))
      ≤ 1 / (T : ℝ) ^ 2 * (4 / (2 * (1 - Real.cos θ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNumLe (le_of_lt h2CosPos))
          (by positivity)
    _ = 2 / ((T : ℝ) ^ 2 * (1 - Real.cos θ)) := by
        field_simp [ne_of_gt hT2Pos, ne_of_gt hCos]
        ring

/-- Real and imaginary parts `(a_T, b_T)` of the Gaussian integer power `(1 + 2i)^T`. -/
def gaussPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
      let p := gaussPow n
      (p.1 - 2 * p.2, 2 * p.1 + p.2)

private theorem gaussPow_mod5_cycle (n : ℕ) :
    ((gaussPow (n + 1)).1 % 5 = 1 ∧ (gaussPow (n + 1)).2 % 5 = 2) ∨
    ((gaussPow (n + 1)).1 % 5 = 2 ∧ (gaussPow (n + 1)).2 % 5 = 4) ∨
    ((gaussPow (n + 1)).1 % 5 = 4 ∧ (gaussPow (n + 1)).2 % 5 = 3) ∨
    ((gaussPow (n + 1)).1 % 5 = 3 ∧ (gaussPow (n + 1)).2 % 5 = 1) := by
  induction n with
  | zero =>
    left; decide
  | succ k ih =>
    have hRe : (gaussPow (k + 1 + 1)).1 = (gaussPow (k + 1)).1 - 2 * (gaussPow (k + 1)).2 := rfl
    have hIm : (gaussPow (k + 1 + 1)).2 = 2 * (gaussPow (k + 1)).1 + (gaussPow (k + 1)).2 := rfl
    rw [hRe, hIm]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega
    · left; omega

private theorem gaussPow_im_ne_zero (T : ℕ) (hT : 0 < T) : (gaussPow T).2 ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  intro h0
  rcases gaussPow_mod5_cycle n with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    (rw [h0] at h2; norm_num at h2)

private theorem hurwitz_arctan2_cos_sin_gauss (T : ℕ) :
    Real.cos ((T : ℝ) * Real.arctan 2) = ((gaussPow T).1 : ℝ) / (Real.sqrt 5) ^ T ∧
    Real.sin ((T : ℝ) * Real.arctan 2) = ((gaussPow T).2 : ℝ) / (Real.sqrt 5) ^ T := by
  have hCos1 : Real.cos (Real.arctan 2) = 1 / Real.sqrt 5 := by
    rw [Real.cos_arctan]; norm_num
  have hSin1 : Real.sin (Real.arctan 2) = 2 / Real.sqrt 5 := by
    rw [Real.sin_arctan]; norm_num
  induction T with
  | zero =>
    simp [gaussPow]
  | succ n ih =>
    rcases ih with ⟨hC, hS⟩
    have hAngle : ((n + 1 : ℕ) : ℝ) * Real.arctan 2 =
        (n : ℝ) * Real.arctan 2 + Real.arctan 2 := by
      push_cast; ring
    have hSqrtNe : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hPowNe : (Real.sqrt 5) ^ n ≠ 0 := pow_ne_zero n hSqrtNe
    have hReStep : (gaussPow (n + 1)).1 = (gaussPow n).1 - 2 * (gaussPow n).2 := rfl
    have hImStep : (gaussPow (n + 1)).2 = 2 * (gaussPow n).1 + (gaussPow n).2 := rfl
    constructor
    · rw [hAngle, Real.cos_add, hC, hS, hCos1, hSin1, hReStep]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, pow_succ]
      field_simp [hSqrtNe, hPowNe]
    · rw [hAngle, Real.sin_add, hC, hS, hCos1, hSin1, hImStep]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
      field_simp [hSqrtNe, hPowNe]
      ring

private theorem hurwitz_arctan2_aperiodic (T : ℕ) (hT : 0 < T) :
    phaseC ((T : ℝ) * Real.arctan 2) ≠ 1 := by
  intro hEq
  have hImEq : (phaseC ((T : ℝ) * Real.arctan 2)).im = (1 : ℂ).im :=
    congrArg Complex.im hEq
  rw [phaseC_im, Complex.one_im, (hurwitz_arctan2_cos_sin_gauss T).2] at hImEq
  have hDenNe : (Real.sqrt 5) ^ T ≠ 0 :=
    pow_ne_zero T (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hNumZero : ((gaussPow T).2 : ℝ) = 0 := (div_eq_zero_iff.mp hImEq).resolve_right hDenNe
  have hIntZero : (gaussPow T).2 = 0 := Int.cast_eq_zero.mp hNumZero
  exact gaussPow_im_ne_zero T hT hIntZero

private theorem hurwitz_arctan2_cos_bound :
    Real.cos (Real.arctan 2) = 1 / Real.sqrt 5 ∧
    (1 / 2 : ℝ) < 1 - Real.cos (Real.arctan 2) := by
  have hCos : Real.cos (Real.arctan 2) = 1 / Real.sqrt 5 := by
    rw [Real.cos_arctan]
    norm_num
  have hSqrt5 : (2 : ℝ) < Real.sqrt 5 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hInv : 1 / Real.sqrt 5 < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) hSqrt5
  exact ⟨hCos, by linarith⟩

private theorem uncorrelated_sample_variance {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (N : ℕ) (hN : 0 < N) (X : Fin N → Ω → ℝ) (σSq : ℝ)
    (hVar : ∀ t : Fin N, (∑ ω : Ω, p ω * (X t ω) ^ 2) = σSq)
    (hUncorr : ∀ t s : Fin N, t ≠ s → (∑ ω : Ω, p ω * X t ω * X s ω) = 0) :
    (∑ ω : Ω, p ω * ((1 / (N : ℝ)) * ∑ t : Fin N, X t ω) ^ 2) = σSq / (N : ℝ) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hExpand :
      (∑ ω : Ω, p ω * ((1 / (N : ℝ)) * ∑ t : Fin N, X t ω) ^ 2) =
      (1 / (N : ℝ) ^ 2) * ∑ t : Fin N, ∑ s : Fin N, ∑ ω : Ω, p ω * X t ω * X s ω := by
    calc (∑ ω : Ω, p ω * ((1 / (N : ℝ)) * ∑ t : Fin N, X t ω) ^ 2)
        = (1 / (N : ℝ) ^ 2) * ∑ ω : Ω, p ω * (∑ t : Fin N, X t ω) * (∑ s : Fin N, X s ω) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => by ring
      _ = (1 / (N : ℝ) ^ 2) * ∑ ω : Ω, ∑ t : Fin N, ∑ s : Fin N, p ω * X t ω * X s ω := by
            congr 1
            refine Finset.sum_congr rfl fun ω _ => ?_
            calc p ω * (∑ t : Fin N, X t ω) * (∑ s : Fin N, X s ω)
                = (∑ t : Fin N, p ω * X t ω) * (∑ s : Fin N, X s ω) := by
                    have h1 : p ω * (∑ t : Fin N, X t ω) = ∑ t : Fin N, p ω * X t ω :=
                      Finset.mul_sum ..
                    rw [h1]
              _ = ∑ t : Fin N, (p ω * X t ω) * (∑ s : Fin N, X s ω) := Finset.sum_mul ..
              _ = ∑ t : Fin N, ∑ s : Fin N, p ω * X t ω * X s ω :=
                    Finset.sum_congr rfl fun t _ => Finset.mul_sum ..
      _ = (1 / (N : ℝ) ^ 2) * ∑ t : Fin N, ∑ s : Fin N, ∑ ω : Ω, p ω * X t ω * X s ω := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
  rw [hExpand]
  have hDiag : (∑ t : Fin N, ∑ s : Fin N, ∑ ω : Ω, p ω * X t ω * X s ω) = (N : ℝ) * σSq := by
    calc (∑ t : Fin N, ∑ s : Fin N, ∑ ω : Ω, p ω * X t ω * X s ω)
        = ∑ t : Fin N, σSq := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single t]
            · calc (∑ ω : Ω, p ω * X t ω * X t ω)
                  = ∑ ω : Ω, p ω * (X t ω) ^ 2 := Finset.sum_congr rfl fun ω _ => by ring
                _ = σSq := hVar t
            · intro s _ hst
              exact hUncorr t s (Ne.symm hst)
            · intro hAbs; exact absurd (Finset.mem_univ t) hAbs
      _ = (N : ℝ) * σSq := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hDiag]
  field_simp [hNne]

/-- Headline Theorem 5: Periodic Floquet Zone-Folding Gap vs Hurwitz-Irrational `atan(2)`
    `O(1/T)` Aperiodic Averaging vs Uncorrelated Poisson-Sprinkled `O(1/√N)` Variance. -/
theorem thm_whlr_floquet_folding_vs_aperiodic_and_sprinkled_averaging :
    (∀ V1 : ℝ, floquetBraggGap 0 V1 = 2 * |V1| ∧
      (∀ δk : ℝ, 2 * |V1| ≤ floquetBraggGap δk V1)) ∧
    (∀ (θ : ℝ) (T : ℕ), 0 < T → 0 < 1 - Real.cos θ →
      Complex.normSq (phaseCesaroAvg θ T) ≤ 2 / ((T : ℝ) ^ 2 * (1 - Real.cos θ))) ∧
    (Real.cos (Real.arctan 2) = 1 / Real.sqrt 5 ∧
     (∀ T : ℕ, 0 < T → phaseC ((T : ℝ) * Real.arctan 2) ≠ 1) ∧
     ∀ T : ℕ, 0 < T →
      Complex.normSq (phaseCesaroAvg (Real.arctan 2) T) ≤ 4 / (T : ℝ) ^ 2) ∧
    ((∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (N : ℕ), 0 < N → ∀ (X : Fin N → Ω → ℝ) (σSq : ℝ),
        (∀ t, (∑ ω : Ω, p ω * (X t ω) ^ 2) = σSq) →
        (∀ t s, t ≠ s → (∑ ω : Ω, p ω * X t ω * X s ω) = 0) →
        (∑ ω : Ω, p ω * ((1 / (N : ℝ)) * ∑ t : Fin N, X t ω) ^ 2) = σSq / (N : ℝ)) ∧
     (∀ (σSq : ℝ) (N : ℕ), 0 < σSq → 4 < σSq * (N : ℝ) →
        4 / (N : ℝ) ^ 2 < σSq / (N : ℝ))) := by
  obtain ⟨hCos2, hGap2⟩ := hurwitz_arctan2_cos_bound
  refine ⟨?_, phaseCesaroAvg_bound, ⟨hCos2, hurwitz_arctan2_aperiodic, ?_⟩, ⟨?_, ?_⟩⟩
  · intro V1
    constructor
    · unfold floquetBraggGap
      simp [Real.sqrt_sq_eq_abs]
    · intro δk
      unfold floquetBraggGap
      have hLe : V1 ^ 2 ≤ δk ^ 2 + V1 ^ 2 := by linarith [sq_nonneg δk]
      have hSqrt := Real.sqrt_le_sqrt hLe
      rw [Real.sqrt_sq_eq_abs] at hSqrt
      linarith
  · intro T hT
    have hPos : 0 < 1 - Real.cos (Real.arctan 2) := by linarith
    have hB := phaseCesaroAvg_bound (Real.arctan 2) T hT hPos
    have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
    have hDenLe : (T : ℝ) ^ 2 * (1 / 2 : ℝ) ≤ (T : ℝ) ^ 2 * (1 - Real.cos (Real.arctan 2)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hGap2) (le_of_lt hT2)
    have hDivLe : 2 / ((T : ℝ) ^ 2 * (1 - Real.cos (Real.arctan 2))) ≤
        2 / ((T : ℝ) ^ 2 * (1 / 2 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hDenLe
    have hEq : 2 / ((T : ℝ) ^ 2 * (1 / 2 : ℝ)) = 4 / (T : ℝ) ^ 2 := by
      field_simp [ne_of_gt hT2]; ring
    linarith
  · intro Ω _ p N hN X σSq hVar hUncorr
    exact uncorrelated_sample_variance p N hN X σSq hVar hUncorr
  · intro σSq N hσ hNBig
    have hNPos : (0 : ℝ) < (N : ℝ) := by nlinarith
    have hN2Pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hN2Pos hNPos]
    nlinarith

/-! ## Section 6: Strong-Coupling CFT / Large-`N` Spin-2 Anomalous Dimension Phase Boundary -/

/-- One-loop `SU(N_c)` gauge-matter spin-2 speed-splitting anomalous dimension
    `γ_LV^{(1)}(a_*, N_c, N_f) = a_* (8 (N_c^2 - 1) / (3 N_c) + 4 N_f / 3)` where `a_* = g_*^2 / (16 π^2)`. -/
noncomputable def gammaLVOneLoop (aStar Nc Nf : ℝ) : ℝ :=
  aStar * (8 * (Nc ^ 2 - 1) / (3 * Nc) + 4 * Nf / 3)

/-- Veneziano large-`N` singlet spin-2 anomalous dimension `γ_LV^{Ven}(λ̃_*, x_f) = (4/3) λ̃_* (2 + x_f)`
    with 't Hooft coupling `λ̃_* = a_* N_c` and flavor ratio `x_f = N_f / N_c`. -/
noncomputable def gammaLVVeneziano (lamTilde xf : ℝ) : ℝ :=
  (4 / 3 : ℝ) * lamTilde * (2 + xf)

/-- One-loop `SU(N_c)` beta coefficient `b_0 = (11 N_c - 2 N_f) / 3`. -/
noncomputable def beta0SUN (Nc Nf : ℝ) : ℝ :=
  (11 * Nc - 2 * Nf) / 3

/-- Two-loop `SU(N_c)` beta coefficient `b_1 = (34/3) N_c^2 - ((10/3) N_c + (N_c^2 - 1) / N_c) N_f`. -/
noncomputable def beta1SUN (Nc Nf : ℝ) : ℝ :=
  (34 / 3 : ℝ) * Nc ^ 2 - ((10 / 3 : ℝ) * Nc + (Nc ^ 2 - 1) / Nc) * Nf

/-- Two-loop Banks-Zaks IR fixed-point coupling `a_BZ = -b_0 / b_1`. -/
noncomputable def banksZaksAStar (Nc Nf : ℝ) : ℝ :=
  -(beta0SUN Nc Nf) / beta1SUN Nc Nf

/-- Holographic AdS_5 bulk massive spin-2 mass-squared `m_2^2 L^2 = Δ_2 (Δ_2 - 4) = γ_LV (4 + γ_LV)`
    for a non-conserved spin-2 operator of dimension `Δ_2 = 4 + γ_LV`. -/
def ads5Spin2MassSq (γLV : ℝ) : ℝ :=
  γLV * (4 + γLV)

/-- Headline Theorem 6: Strong-Coupling CFT / Large-`N` Spin-2 Anomalous Dimension Phase Boundary,
    `SU(3)` Banks-Zaks Conformal Window, and AdS_5 Bulk Spin-2 Mass Threshold. -/
theorem thm_whlr_strong_coupling_cft_anomalous_dimension_phase_boundary :
    (∀ (aStar Nc Nf : ℝ), 2 ≤ Nc → 0 ≤ Nf →
      ((15 / 17 : ℝ) ≤ gammaLVOneLoop aStar Nc Nf ↔
        (45 * Nc) / (68 * (2 * (Nc ^ 2 - 1) + Nc * Nf)) ≤ aStar)) ∧
    (∀ (lamTilde xf : ℝ), 0 ≤ xf →
      ((15 / 17 : ℝ) ≤ gammaLVVeneziano lamTilde xf ↔
        45 / (68 * (2 + xf)) ≤ lamTilde)) ∧
    (banksZaksAStar 3 16 = 1 / 302 ∧
     gammaLVOneLoop (banksZaksAStar 3 16) 3 16 = 128 / 1359 ∧
     gammaLVOneLoop (banksZaksAStar 3 16) 3 16 < 15 / 17 ∧
     banksZaksAStar 3 14 = 5 / 226 ∧
     gammaLVOneLoop (banksZaksAStar 3 14) 3 14 = 580 / 1017 ∧
     gammaLVOneLoop (banksZaksAStar 3 14) 3 14 < 15 / 17 ∧
     banksZaksAStar 3 13 = 7 / 188 ∧
     gammaLVOneLoop (banksZaksAStar 3 13) 3 13 = 385 / 423 ∧
     (15 / 17 : ℝ) < gammaLVOneLoop (banksZaksAStar 3 13) 3 13 ∧
     banksZaksAStar 3 12 = 3 / 50 ∧
     gammaLVOneLoop (banksZaksAStar 3 12) 3 12 = 104 / 75 ∧
     (1 : ℝ) < gammaLVOneLoop (banksZaksAStar 3 12) 3 12) ∧
    (∀ γLV : ℝ, 0 ≤ γLV →
      ((15 / 17 : ℝ) ≤ γLV ↔ (1245 / 289 : ℝ) ≤ ads5Spin2MassSq γLV) ∧
      ((1 : ℝ) ≤ γLV ↔ (5 : ℝ) ≤ ads5Spin2MassSq γLV)) ∧
    (∀ (aStar Nc Nf : ℝ), 0 < aStar → 2 ≤ Nc → 0 < Nf →
      (4 / 3 : ℝ) * (aStar * Nf) < gammaLVOneLoop aStar Nc Nf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro aStar Nc Nf hNc hNf
    have hNcPos : 0 < Nc := by linarith
    have hDenPos : 0 < 2 * (Nc ^ 2 - 1) + Nc * Nf := by nlinarith
    have hEqSlope : 8 * (Nc ^ 2 - 1) / (3 * Nc) + 4 * Nf / 3 =
        (4 * (2 * (Nc ^ 2 - 1) + Nc * Nf)) / (3 * Nc) := by
      field_simp [ne_of_gt hNcPos]; ring
    unfold gammaLVOneLoop
    rw [hEqSlope]
    have h68Pos : 0 < 68 * (2 * (Nc ^ 2 - 1) + Nc * Nf) := by linarith
    constructor
    · intro h
      rw [div_le_iff₀ h68Pos]
      have h1 : (15 / 17 : ℝ) * (3 * Nc) ≤ aStar * (4 * (2 * (Nc ^ 2 - 1) + Nc * Nf)) := by
        have hMul := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 3 * Nc)
        have hCancel : aStar * (4 * (2 * (Nc ^ 2 - 1) + Nc * Nf) / (3 * Nc)) * (3 * Nc) =
            aStar * (4 * (2 * (Nc ^ 2 - 1) + Nc * Nf)) := by
          field_simp [ne_of_gt hNcPos]
        linarith
      linarith
    · intro h
      rw [div_le_iff₀ h68Pos] at h
      have hCancel : aStar * (4 * (2 * (Nc ^ 2 - 1) + Nc * Nf) / (3 * Nc)) =
          (aStar * (4 * (2 * (Nc ^ 2 - 1) + Nc * Nf))) / (3 * Nc) := by ring
      rw [hCancel, le_div_iff₀ (by positivity : 0 < 3 * Nc)]
      linarith
  · intro lamTilde xf hxf
    have h2xf : 0 < 2 + xf := by linarith
    have h68 : 0 < 68 * (2 + xf) := by linarith
    unfold gammaLVVeneziano
    rw [div_le_iff₀ h68]
    constructor <;> intro h <;> linarith
  · unfold gammaLVOneLoop banksZaksAStar beta0SUN beta1SUN
    norm_num
  · intro γLV hγ
    unfold ads5Spin2MassSq
    constructor
    · constructor
      · intro h; nlinarith
      · intro h
        have hFac : (γLV - 15 / 17) * (γLV + 83 / 17) ≥ 0 := by nlinarith
        have hPos : 0 < γLV + 83 / 17 := by linarith
        nlinarith
    · constructor
      · intro h; nlinarith
      · intro h
        have hFac : (γLV - 1) * (γLV + 5) ≥ 0 := by nlinarith
        have hPos : 0 < γLV + 5 := by linarith
        nlinarith
  · intro aStar Nc Nf ha hNc hNf
    unfold gammaLVOneLoop
    have hNcPos : 0 < Nc := by linarith
    have hTermPos : 0 < aStar * (8 * (Nc ^ 2 - 1) / (3 * Nc)) := by
      have hSq : 0 < Nc ^ 2 - 1 := by nlinarith
      positivity
    linarith

end WarpedHorosphereAndOSLorentzRestoration
end Work
