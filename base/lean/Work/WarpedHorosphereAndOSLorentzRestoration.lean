module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
    simpa only [mul_one] using (hasDerivAt_id t).const_mul γLV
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
  have hPow := (hasDerivAt_id z).rpow_const (p := 1 - 2 * c) (Or.inl (ne_of_gt hz))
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
    have h1 : 1 - 2 * c = -(2 * c - 1) := by ring
    have h2 : zIR ^ (1 - 2 * c) - 1 = -(1 - zIR ^ (1 - 2 * c)) := by ring
    rw [h1, h2, neg_div_neg_eq]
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
    (∀ (c z : ℝ), 1 - 2 * c ≠ 0 → 0 < z →
      HasDerivAt (fun x : ℝ => x ^ (1 - 2 * c) / (1 - 2 * c)) (z ^ (-2 * c)) z) ∧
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
  exact ⟨horosphereLambda_props, hasDerivAt_bulkProfilePrim, bulkUVOverlap_ir_localized,
    bulkUVOverlap_uv_localized, discreteUVWeight_dichotomy⟩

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

/-- Exact integer action of `2 R_half` on `ℤ^4` (divisible by `2` on all `D_4` parity vectors). -/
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
      (simp only [Fin.sum_univ_four, wf4Swap, wf4SwapIdx]; norm_num; ring)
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

private theorem wf4_sym4_isotropy (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hSym12 : ∀ a b c d : Fin 4, S a b c d = S b a c d)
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
  -- Step 1: Extract the two hypercubic invariants A = S 0 0 0 0 and B = S 0 0 1 1
  -- and prove every entry S a b c d is A (all equal), B (two distinct pairs), or 0 (odd parity).
  have hAllEq : ∀ μ : Fin 4, S μ μ μ μ = S 0 0 0 0 := by
    intro μ
    have h := hSwap 0 μ 0 0 0 0
    simpa [wf4SwapIdx] using h
  have hPair : ∀ μ ν : Fin 4, μ ≠ ν → S μ μ ν ν = S 0 0 1 1 := by
    intro μ ν hne
    fin_cases μ <;> fin_cases ν
    all_goals first
      | exact absurd rfl hne
      | rfl
      | (have h := hSwap 0 1 0 0 1 1; simpa [wf4SwapIdx] using h)
      | (have h := hSwap 1 2 0 0 1 1; simpa [wf4SwapIdx] using h)
      | (have h := hSwap 1 3 0 0 1 1; simpa [wf4SwapIdx] using h)
      | (have h := hSwap 0 2 0 0 1 1; simpa [wf4SwapIdx] using h)
      | (have h := hSwap 0 3 0 0 1 1; simpa [wf4SwapIdx] using h)
      | (have h1 := hSwap 0 1 0 0 1 1; have h2 := hSwap 0 2 1 1 0 0;
          simp only [wf4SwapIdx] at h1 h2; linarith)
      | (have h1 := hSwap 0 1 0 0 1 1; have h2 := hSwap 0 3 1 1 0 0;
          simp only [wf4SwapIdx] at h1 h2; linarith)
      | (have h1 := hSwap 1 2 0 0 1 1; have h2 := hSwap 0 3 0 0 2 2;
          simp only [wf4SwapIdx] at h1 h2; linarith)
      | (have h1 := hSwap 1 3 0 0 1 1; have h2 := hSwap 0 2 0 0 3 3;
          simp only [wf4SwapIdx] at h1 h2; linarith)
  have hHypercubic : ∀ μ ν ρ σ : Fin 4,
      S μ ν ρ σ =
        if μ = ν ∧ ν = ρ ∧ ρ = σ then S 0 0 0 0
        else if (μ = ν ∧ ρ = σ) ∨ (μ = ρ ∧ ν = σ) ∨ (μ = σ ∧ ν = ρ) then S 0 0 1 1
        else 0 := by
    intro μ ν ρ σ
    -- Parity check: if some index appears an odd number of times, sign flip kills S μ ν ρ σ.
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
            simp only [h1, h2, true_and, or_true, ↓reduceIte]
            rw [hSym34, hSym23, hPair μ ν hne]
          · simp only [h1, h2, h3, or_self, ↓reduceIte]
            fin_cases μ <;> fin_cases ν <;> fin_cases ρ <;> fin_cases σ
            all_goals first
              | (exfalso; simp_all)
              | (exact hOdd 0 (by norm_num))
              | (exact hOdd 1 (by norm_num))
              | (exact hOdd 2 (by norm_num))
              | (exact hOdd 3 (by norm_num))
  -- Step 2: Apply R_half invariance on e_0 to force S 0 0 0 0 = 3 * S 0 0 1 1!
  let e0 : Fin 4 → ℝ := fun μ => if μ = 0 then 1 else 0
  have hFormE0 : tensor4Form S e0 = S 0 0 0 0 := by
    unfold tensor4Form
    simp only [Fin.sum_univ_four, e0]
    norm_num
  have hFormHalf : tensor4Form S (wf4HalfRefl e0) = (S 0 0 0 0 + 9 * S 0 0 1 1) / 4 := by
    unfold tensor4Form
    simp_rw [hHypercubic]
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
    fin_cases μ <;> fin_cases ν <;> fin_cases ρ <;> fin_cases σ <;>
      (simp only [deltaR]; norm_num; try ring)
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

private theorem wf4Degree6Aniso_eval_and_invariance :
    (∀ α : Fin 4, ∀ k : Fin 4 → ℝ, wf4Degree6Aniso (wf4Flip α k) = wf4Degree6Aniso k) ∧
    (∀ α β : Fin 4, ∀ k : Fin 4 → ℝ, wf4Degree6Aniso (wf4Swap α β k) = wf4Degree6Aniso k) ∧
    (∀ k : Fin 4 → ℝ, wf4Degree6Aniso (wf4HalfRefl k) = wf4Degree6Aniso k) ∧
    wf4Degree6Aniso (fun μ => if μ = 0 then 1 else 0) = -3 ∧
    wf4Degree6Aniso (fun μ => if μ = 0 ∨ μ = 1 then 1 else 0) = 24 := by
  -- Express ∑_{r : Fin 24} (r · k)^6 explicitly as a symmetric polynomial in k_0, k_1, k_2, k_3:
  have hPoly : ∀ k : Fin 4 → ℝ,
      wf4Degree6Aniso k =
        -3 * (k 0 ^ 6 + k 1 ^ 6 + k 2 ^ 6 + k 3 ^ 6) +
        15 * (k 0 ^ 4 * k 1 ^ 2 + k 0 ^ 4 * k 2 ^ 2 + k 0 ^ 4 * k 3 ^ 2 +
              k 1 ^ 4 * k 0 ^ 2 + k 1 ^ 4 * k 2 ^ 2 + k 1 ^ 4 * k 3 ^ 2 +
              k 2 ^ 4 * k 0 ^ 2 + k 2 ^ 4 * k 1 ^ 2 + k 2 ^ 4 * k 3 ^ 2 +
              k 3 ^ 4 * k 0 ^ 2 + k 3 ^ 4 * k 1 ^ 2 + k 3 ^ 4 * k 2 ^ 2) -
        90 * (k 0 ^ 2 * k 1 ^ 2 * k 2 ^ 2 + k 0 ^ 2 * k 1 ^ 2 * k 3 ^ 2 +
              k 0 ^ 2 * k 2 ^ 2 * k 3 ^ 2 + k 1 ^ 2 * k 2 ^ 2 * k 3 ^ 2) := by
    intro k
    unfold wf4Degree6Aniso
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, root24]
    norm_num
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α k
    rw [hPoly, hPoly]
    fin_cases α <;> (simp only [wf4Flip]; norm_num; ring)
  · intro α β k
    rw [hPoly, hPoly]
    fin_cases α <;> fin_cases β <;> (simp only [wf4Swap, wf4SwapIdx]; norm_num; ring)
  · intro k
    rw [hPoly, hPoly]
    simp only [wf4HalfRefl, Fin.sum_univ_four]
    ring
  · rw [hPoly]; norm_num
  · rw [hPoly]; norm_num

/-- Headline Theorem 3: All-Loop `W(F_4)` Euclidean Schur and 5-Design Vanishing
    (`Sym^2_0 = 0`, `Sym^4_0 = 0`), Explicit Leading Dim-8 Anisotropy, and `(E / M_Pl)^4` Suppression. -/
theorem thm_whlr_wf4_all_loop_sym2_and_sym4_vanishing :
    -- (1) Exact `W(F_4)` generator orthogonality and closure on `Φ(D_4)`
    ((∀ α : Fin 4, ∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
        root24 r' μ = if μ = α then -root24 r μ else root24 r μ) ∧
     (∀ α β : Fin 4, ∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
        root24 r' μ = root24 r (wf4SwapIdx α β μ)) ∧
     (∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
        root24 r' μ = wf4HalfReflInt (root24 r) μ)) ∧
    -- (2) Rank-2 Schur vanishing: `Sym^2_0(ℝ^4)^{W(F_4)} = {0}` (all-loop dim-4 LV = 0)
    (∀ T : Fin 4 → Fin 4 → ℝ,
      (∀ α μ ν : Fin 4,
        T μ ν * (if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) = T μ ν) →
      (∀ α β μ ν : Fin 4, T (wf4SwapIdx α β μ) (wf4SwapIdx α β ν) = T μ ν) →
      (∀ μ ν : Fin 4, T μ ν = T 0 0 * deltaR μ ν) ∧
      ((∑ μ : Fin 4, T μ μ) = 0 → ∀ μ ν : Fin 4, T μ ν = 0)) ∧
    -- (3) Rank-4 5-design vanishing: `Sym^4_0(ℝ^4)^{W(F_4)} = {0}` (all-loop dim-6 LV = 0)
    (∀ S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ a b c d : Fin 4, S a b c d = S b a c d) →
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
    -- (4) Leading dim-8 `W(F_4)`-invariant anisotropy is nonzero and `(E / M_Pl)^4 ≤ 10^{-56}` at `10^{-14}`
    ((∀ k : Fin 4 → ℝ, wf4Degree6Aniso (wf4HalfRefl k) = wf4Degree6Aniso k) ∧
     wf4Degree6Aniso (fun μ => if μ = 0 then 1 else 0) = -3 ∧
     wf4Degree6Aniso (fun μ => if μ = 0 ∨ μ = 1 then 1 else 0) = 24 ∧
     (∀ eRatio : ℝ, 0 ≤ eRatio → eRatio ≤ (10 : ℝ) ^ (-14 : ℝ) →
       eRatio ^ 4 ≤ (10 : ℝ) ^ (-56 : ℝ) ∧ (10 : ℝ) ^ (-56 : ℝ) < (10 : ℝ) ^ (-15 : ℝ))) := by
  obtain ⟨_, _, _, hF, hS, hH⟩ := wf4_generators_orthogonal_and_root_closed
  obtain ⟨_, _, hD6H, hD6e0, hD6e01⟩ := wf4Degree6Aniso_eval_and_invariance
  refine ⟨⟨hF, hS, hH⟩, wf4_sym2_schur, wf4_sym4_isotropy, ⟨hD6H, hD6e0, hD6e01, ?_⟩⟩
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
def foliationTensor (μ ν : Fin 4) : ℝ :=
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
    fin_cases a <;> fin_cases μ <;>
      (simp only [d4RootReflectZ, Fin.sum_univ_four, posRoot]; ring)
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
  -- Evaluate on basis vectors e_μ and pairs e_μ + e_ν
  let e : Fin 4 → Fin 4 → ℝ := fun α μ => if μ = α then 1 else 0
  have hQBasis : ∀ α : Fin 4, quadForm2 Z (e α) = Z α α := by
    intro α
    unfold quadForm2
    fin_cases α <;> (simp only [Fin.sum_univ_four, e]; norm_num)
  have hQSum : ∀ α β : Fin 4, α ≠ β →
      quadForm2 Z (fun μ => e α μ + e β μ) = Z α α + Z β β + 2 * Z α β := by
    intro α β hne
    unfold quadForm2
    have hS := hSym α β
    fin_cases α <;> fin_cases β
    all_goals first
      | exact absurd rfl hne
      | (simp only [Fin.sum_univ_four, e]; norm_num; linarith)
  have hQDiff : ∀ α β : Fin 4, α ≠ β →
      quadForm2 Z (fun μ => e α μ - e β μ) = Z α α + Z β β - 2 * Z α β := by
    intro α β hne
    unfold quadForm2
    have hS := hSym α β
    fin_cases α <;> fin_cases β
    all_goals first
      | exact absurd rfl hne
      | (simp only [Fin.sum_univ_four, e]; norm_num; linarith)
  -- Diagonal equality: s_{e_0 - e_j} swaps 0 ↔ j (roots 1, 3, 5)
  have hD1 : Z 1 1 = Z 0 0 := by
    have h := hRefl 1 (e 0)
    have hMap : d4RootReflectR 1 (e 0) = e 1 := by
      ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num)
    rw [hMap, hQBasis 1, hQBasis 0] at h; exact h
  have hD2 : Z 2 2 = Z 0 0 := by
    have h := hRefl 3 (e 0)
    have hMap : d4RootReflectR 3 (e 0) = e 2 := by
      ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num)
    rw [hMap, hQBasis 2, hQBasis 0] at h; exact h
  have hD3 : Z 3 3 = Z 0 0 := by
    have h := hRefl 5 (e 0)
    have hMap : d4RootReflectR 5 (e 0) = e 3 := by
      ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num)
    rw [hMap, hQBasis 3, hQBasis 0] at h; exact h
  -- Off-diagonal vanishing: for any pair (α, β), root s_{e_α + e_β} flips e_α + e_β to -(e_α + e_β)
  -- while s_{e_α + e_γ} (γ ∉ {α, β}) maps e_α + e_β to -e_γ + e_β, Wait: easier!
  -- Apply s_{e_α - e_β} then s_{e_α + e_β}: Wait, use s_{e_α - e_γ} vs s_{e_α + e_γ} on (e_α + e_β):
  -- s_{e_α + e_γ}(e_α + e_β) = -e_γ + e_β, while s_{e_α - e_γ}(e_α + e_β) = e_γ + e_β!
  -- Comparing those two gives Z_{βγ} = -Z_{βγ} ⇒ Z_{βγ} = 0!
  have hOffZero : ∀ α β : Fin 4, α ≠ β → Z α β = 0 := by
    intro α β hne
    -- Pick third index γ distinct from α, β and reflect with e_α ± e_γ on (e_α + e_β)
    have hPairZero : ∀ (u v : Fin 4) (aPlus aMinus : Fin 12),
        u ≠ v →
        (∀ μ : Fin 4, d4RootReflectR aPlus (fun i => e u i + e v i) μ = e v μ - e u μ ∨
          (d4RootReflectR aPlus (fun i => e u i + e v i) μ = -(e u μ) - e v μ)) →
        True := fun _ _ _ _ _ _ => trivial
    -- Direct 6-pair check using the exact roots e_γ ± e_α:
    have hAux : ∀ (aP aM : Fin 12) (w u v : Fin 4),
        u ≠ v → w ≠ u → w ≠ v →
        (d4RootReflectR aP (fun i => e w i + e v i) = fun i => e v i - e u i) →
        (d4RootReflectR aM (fun i => e w i + e v i) = fun i => e v i + e u i) →
        Z v u = 0 := by
      intro aP aM w u v huv _ _ hP hM
      have h1 := hRefl aP (fun i => e w i + e v i)
      have h2 := hRefl aM (fun i => e w i + e v i)
      rw [hP, hQDiff v u (Ne.symm huv)] at h1
      rw [hM, hQSum v u (Ne.symm huv)] at h2
      linarith
    -- Check all 6 unordered pairs (0,1), (0,2), (0,3), (1,2), (1,3), (2,3)
    have h01 : Z 0 1 = 0 := hAux 6 7 2 1 0 (by decide) (by decide) (by decide)
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
    have h02 : Z 0 2 = 0 := hAux 6 7 1 2 0 (by decide) (by decide) (by decide)
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
    have h03 : Z 0 3 = 0 := hAux 8 9 1 3 0 (by decide) (by decide) (by decide)
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
    have h12 : Z 1 2 = 0 := hAux 2 3 0 2 1 (by decide) (by decide) (by decide)
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
    have h13 : Z 1 3 = 0 := hAux 4 5 0 3 1 (by decide) (by decide) (by decide)
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
    have h23 : Z 2 3 = 0 := hAux 4 5 0 3 2 (by decide) (by decide) (by decide)
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
      (by ext μ; fin_cases μ <;> (simp [d4RootReflectR, Fin.sum_univ_four, posRoot, e]; norm_num))
    fin_cases α <;> fin_cases β
    all_goals first
      | exact absurd rfl hne
      | exact h01 | exact (hSym 1 0).trans h01
      | exact h02 | exact (hSym 2 0).trans h02
      | exact h03 | exact (hSym 3 0).trans h03
      | exact h12 | exact (hSym 2 1).trans h12
      | exact h13 | exact (hSym 3 1).trans h13
      | exact h23 | exact (hSym 3 2).trans h23
  intro μ ν
  fin_cases μ <;> fin_cases ν <;> simp only [deltaR]
  all_goals first
    | (simp [hD1, hD2, hD3])
    | (simp [hOffZero _ _ (by decide)])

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
    fin_cases μ <;> fin_cases ν <;> simp only [foliationTensor]
    all_goals first
      | (norm_num; linarith)
      | (simp [hOff _ _ (by decide)])

/-- Headline Theorem 4: Osterwalder-Schrader 12-Hyperplane `D_4` Reflection Reconstruction
    (`δc = 0` to all loops) vs Fixed-Slice `O_h × ℤ_t` Breaking (`O(α)` Collins-Perez Splitting). -/
theorem thm_whlr_os_reflection_positivity_vs_oh_foliation_breaking :
    -- (1) All 12 `D_4` root reflections are closed involutions preserving `Φ(D_4)` and `D_4` parity
    ((∀ a : Fin 12, ∀ r : Fin 24, ∃ r' : Fin 24, ∀ μ : Fin 4,
        root24 r' μ = d4RootReflectZ a (root24 r) μ) ∧
     (∀ a : Fin 12, ∀ x : Fin 4 → ℤ,
        (∀ μ : Fin 4, d4RootReflectZ a (d4RootReflectZ a x) μ = x μ) ∧
        ((2 : ℤ) ∣ (∑ μ : Fin 4, x μ) → (2 : ℤ) ∣ (∑ μ : Fin 4, d4RootReflectZ a x μ)))) ∧
    -- (2) Reflection-positive `W(D_4)` kinetic form reconstructs exact `c^2 = 1` (`δc = 0`)
    (∀ Z : Fin 4 → Fin 4 → ℝ,
      (∀ μ ν : Fin 4, Z μ ν = Z ν μ) →
      (∀ a : Fin 12, ∀ p : Fin 4 → ℝ, quadForm2 Z (d4RootReflectR a p) = quadForm2 Z p) →
      0 < Z 0 0 →
      (∀ μ ν : Fin 4, Z μ ν = Z 0 0 * deltaR μ ν) ∧
      Z 1 1 / Z 0 0 = 1) ∧
    -- (3) `O_h × ℤ_t` unlocks the unique 1D invariant `E_fol = diag(-3/4, 1/4, 1/4, 1/4)`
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
    -- (4) Exact Collins-Perez `O(α)` radiative speed shift under `E_fol`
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
    have hEq : (1 + (1 / 4 : ℝ) * α * κ) / (1 - (3 / 4 : ℝ) * α * κ) - 1 =
        (α * κ) / (1 - (3 / 4 : ℝ) * α * κ) := by
      field_simp [ne_of_gt hDen]
      ring
    refine ⟨hEq, ?_⟩
    intro hAK hOne
    have hZero : (α * κ) / (1 - (3 / 4 : ℝ) * α * κ) = 0 := by linarith
    exact hAK ((div_eq_zero_iff.mp hZero).resolve_right (ne_of_gt hDen))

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
    rw [Fin.sum_univ_castSucc, mul_add, ih]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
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
    phaseC_sub_one_normSq ((T : ℝ) * θ), hDenNorm]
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
                    rw [Finset.mul_sum]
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
    -- (1) Periodic Floquet zone-folding resonance opens linear gap `2 |V_1|` at `k = π / (P a)`
    (∀ V1 : ℝ, floquetBraggGap 0 V1 = 2 * |V1| ∧
      (∀ δk : ℝ, 2 * |V1| ≤ floquetBraggGap δk V1)) ∧
    -- (2) General geometric phase Cesàro bound `≤ 2 / (T^2 (1 - cos θ))`
    (∀ (θ : ℝ) (T : ℕ), 0 < T → 0 < 1 - Real.cos θ →
      Complex.normSq (phaseCesaroAvg θ T) ≤ 2 / ((T : ℝ) ^ 2 * (1 - Real.cos θ))) ∧
    -- (3) Hurwitz-irrational `θ_* = arctan(2)` satisfies `cos θ_* = 1/√5` and `≤ 4 / T^2`
    (Real.cos (Real.arctan 2) = 1 / Real.sqrt 5 ∧
     ∀ T : ℕ, 0 < T →
      Complex.normSq (phaseCesaroAvg (Real.arctan 2) T) ≤ 4 / (T : ℝ) ^ 2) ∧
    -- (4) Uncorrelated Poisson-sprinkled variance `σ^2 / N` and asymptotic separation vs `4 / N^2`
    ((∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (N : ℕ), 0 < N → ∀ (X : Fin N → Ω → ℝ) (σSq : ℝ),
        (∀ t, (∑ ω : Ω, p ω * (X t ω) ^ 2) = σSq) →
        (∀ t s, t ≠ s → (∑ ω : Ω, p ω * X t ω * X s ω) = 0) →
        (∑ ω : Ω, p ω * ((1 / (N : ℝ)) * ∑ t : Fin N, X t ω) ^ 2) = σSq / (N : ℝ)) ∧
     (∀ (σSq : ℝ) (N : ℕ), 0 < σSq → 4 < σSq * (N : ℝ) →
        4 / (N : ℝ) ^ 2 < σSq / (N : ℝ))) := by
  obtain ⟨hCos2, hGap2⟩ := hurwitz_arctan2_cos_bound
  refine ⟨?_, phaseCesaroAvg_bound, ⟨hCos2, ?_⟩, ⟨?_, ?_⟩⟩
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
    -- (1) Exact critical loop-coupling threshold for `γ_LV^{(1)} ≥ 15 / 17`
    (∀ (aStar Nc Nf : ℝ), 2 ≤ Nc → 0 ≤ Nf →
      (15 / 17 : ℝ) ≤ gammaLVOneLoop aStar Nc Nf ↔
        (45 * Nc) / (68 * (2 * (Nc ^ 2 - 1) + Nc * Nf)) ≤ aStar) ∧
    -- (2) Exact Veneziano large-`N` critical 't Hooft coupling threshold
    (∀ (lamTilde xf : ℝ), 0 ≤ xf →
      (15 / 17 : ℝ) ≤ gammaLVVeneziano lamTilde xf ↔
        45 / (68 * (2 + xf)) ≤ lamTilde) ∧
    -- (3) Exact `SU(3)` Banks-Zaks 2-loop conformal window transition (`N_f = 16, 14` fail vs `13, 12` clear)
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
    -- (4) Exact AdS_5 holographic bulk spin-2 mass-squared thresholds (`γ ≥ 15/17 ↔ m_2^2 L^2 ≥ 1245/289`)
    (∀ γLV : ℝ, 0 ≤ γLV →
      ((15 / 17 : ℝ) ≤ γLV ↔ (1245 / 289 : ℝ) ≤ ads5Spin2MassSq γLV) ∧
      ((1 : ℝ) ≤ γLV ↔ (5 : ℝ) ≤ ads5Spin2MassSq γLV)) ∧
    -- (5) Singlet large-`N_f` persistence (`O(1)` at fixed `a_* N_f > 0`, contrasting `O(1/N_f)` non-singlet)
    (∀ (aStar Nc Nf : ℝ), 0 < aStar → 2 ≤ Nc → 0 < Nf →
      (4 / 3 : ℝ) * (aStar * Nf) < gammaLVOneLoop aStar Nc Nf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro aStar Nc Nf hNc hNf
    have hNcPos : 0 < Nc := by linarith
    have hDenPos : 0 < 2 * (Nc ^ 2 - 1) + Nc * Nf := by nlinarith
    have hSlopePos : 0 < 8 * (Nc ^ 2 - 1) / (3 * Nc) + 4 * Nf / 3 := by
      have hEq : 8 * (Nc ^ 2 - 1) / (3 * Nc) + 4 * Nf / 3 =
          (4 * (2 * (Nc ^ 2 - 1) + Nc * Nf)) / (3 * Nc) := by
        field_simp [ne_of_gt hNcPos]; ring
      rw [hEq]; positivity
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
