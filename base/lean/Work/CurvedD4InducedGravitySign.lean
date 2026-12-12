module

public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curved-Space `D_4` Induced-Gravity Sign, Sakharov-Kabat Spin Sums, Unified Phase Boundary, and Modular-Weight Separation

Scope: Five constructive rational and algebraic theorems auditing induced-gravity signs on curved
4D `D_4` complexes and modular-Hamiltonian locality boundaries:
(1) Exact Sakharov scalar Seeley-DeWitt `a_1` coefficient `sakharovScalarCoeff(xi) = 1/6 - xi`,
    proving strict positivity (attractive induced gravity) iff `xi < 1/6`, exact vanishing at the
    conformal coupling `xi = 1/6`, and strict negativity (repulsive sign) iff `xi > 1/6`;
(2) Exact rational Sakharov-Kabat spin-sum identities `W_spin(N_s, N_f, N_v, xi) = N_s (1 - 6 xi)
    + 2 N_f - 4 N_v` vs bulk-only sums omitting the Kabat contact term `-6 N_v`: for Standard Model
    field content (`N_s = 4`, `N_v = 12`, `N_f = 45/2` without `3 nu_R` or `N_f = 24` with `3 nu_R`),
    conformal coupling `xi = 1/6` gives `W_spin = -3 < 0` or `W_spin = 0 <= 0`, while minimal
    coupling `xi = 0` gives `W_spin = +1 > 0` or `W_spin = +4 > 0`, and the Chamseddine-Connes
    fermionic spectral trace `2 N_D` is strictly positive for all `N_D >= 1`;
(3) Exact overlap-kernel sign-cancellation threshold: combining a repulsive bare overlap kernel
    (`N_bare < 0`) with `N_s` scalars of coupling `xi` gives strictly attractive `N_eff > 0` iff
    `N_s > -N_bare / (1 - 6 xi)` (for `xi < 1/6`), simplifying to `N_s > -N_bare` at `xi = 0`,
    while conformal scalars (`xi = 1/6`) leave `N_bare` unchanged;
(4) Exact five-weight orthogonal modular-Hamiltonian Frobenius partition
    `w_0 + w_1 + w_2 + w_3 + w_4 = fullModularWeight`, proving `0 <= (w_3 + w_4) / w_traceless <= 1`,
    vanishing iff `w_3 = 0 ∧ w_4 = 0` (2-local `K`), and a genuine two-model separation exhibiting
    two concrete normalized models (`localGibbsModel` with `w_3 = w_4 = 0` vs `dynamicQuenchModel`
    with `w_3 > 0`, `w_4 > 0`, both satisfying `w_0 + w_1 + w_2 + w_3 + w_4 = 1`);
(5) Exact unified curved-overlap phase-boundary theorem characterizing
    `N_eff^{total}(N_f, N_g, N_s, xi_H, n_ov; includeKabat) > 0 ↔ xi_H < xi_H^{crit}`, exact zero
    crossing, exact `-N_g / N_s` Kabat contact shift, continuum recovery at `n_ov = 2`, and exact
    rational continuum thresholds for minimal SM, SM + `3 nu_R`, minimal `SU(5)`, minimal `SO(10)`,
    and scalar-augmented SM.

Does not prove: Nonlinear 4D Einstein field equations from a discrete lattice, discrete
diffeomorphism invariance `Diff(M)`, continuum unquenched convergence of lattice induced gravity,
or locality of modular Hamiltonians in interacting many-body dynamics (all remain candidly OPEN).

Five public headline theorems:
1. `Work.CurvedD4InducedGravitySign.thm_cdig_sakharov_scalar_conformal_sign_flip`
2. `Work.CurvedD4InducedGravitySign.thm_cdig_sm_spin_sum_minimal_vs_conformal_and_kabat`
3. `Work.CurvedD4InducedGravitySign.thm_cdig_overlap_effective_neff_sign_cancellation_threshold`
4. `Work.CurvedD4InducedGravitySign.thm_cdig_modular_weight_partition_and_two_model_separation`
5. `Work.CurvedD4InducedGravitySign.thm_cdig_unified_overlap_phase_boundary`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace CurvedD4InducedGravitySign

/-! ## Section 1: Exact Sakharov Scalar Conformal Sign Flip (`a_1 ~ (1/6 - xi) R`) -/

/-- Exact 4D Seeley-DeWitt `a_1 / R` coefficient for a real scalar `Delta_0 + xi R`. -/
def sakharovScalarCoeff (xi : ℚ) : ℚ :=
  (1 : ℚ) / 6 - xi

/-- Theorem 1: The 4D scalar induced-gravity coefficient `1/6 - xi` is strictly attractive
for `xi < 1/6`, vanishes identically iff `xi = 1/6`, and is strictly repulsive for `xi > 1/6`. -/
theorem thm_cdig_sakharov_scalar_conformal_sign_flip :
    (∀ xi : ℚ, 0 < sakharovScalarCoeff xi ↔ xi < 1 / 6) ∧
    (∀ xi : ℚ, sakharovScalarCoeff xi = 0 ↔ xi = 1 / 6) ∧
    (∀ xi : ℚ, sakharovScalarCoeff xi < 0 ↔ 1 / 6 < xi) ∧
    sakharovScalarCoeff 0 = 1 / 6 ∧
    sakharovScalarCoeff (1 / 6) = 0 ∧
    sakharovScalarCoeff (1 / 2) = -(1 / 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro xi
    unfold sakharovScalarCoeff
    constructor <;> intro h <;> linarith
  · intro xi
    unfold sakharovScalarCoeff
    constructor <;> intro h <;> linarith
  · intro xi
    unfold sakharovScalarCoeff
    constructor <;> intro h <;> linarith
  · unfold sakharovScalarCoeff
    norm_num
  · unfold sakharovScalarCoeff
    norm_num
  · unfold sakharovScalarCoeff
    norm_num

/-! ## Section 2: Exact Sakharov-Kabat Standard Model Spin-Sum Audit -/

/-- Full heat-kernel / Sakharov-Kabat induced-gravity spin sum `W_spin` (normalized so one
minimal real scalar contributes `+1`, one Dirac fermion `+2`, and one gauge vector `-4`). -/
def sakharovKabatSpinSum (nS nF nV xi : ℚ) : ℚ :=
  nS * (1 - 6 * xi) + 2 * nF - 4 * nV

/-- Bulk-only spin sum omitting the Kabat gauge contact term (`+2 N_v` instead of `-4 N_v`). -/
def bulkOnlySpinSum (nS nF nV xi : ℚ) : ℚ :=
  nS * (1 - 6 * xi) + 2 * nF + 2 * nV

/-- Kabat gauge contact/edge-mode contribution `-6 N_v`. -/
def kabatContactTerm (nV : ℚ) : ℚ :=
  -(6 * nV)

/-- Chamseddine-Connes fermionic spectral-action `a_1` weight `2 N_D`. -/
def chamseddineConnesFermionicTrace (nD : ℚ) : ℚ :=
  2 * nD

/-- Theorem 2: Exact rational Sakharov-Kabat identities for the Standard Model (`N_s = 4`,
`N_v = 12`, `N_f = 45/2` without `3 nu_R` or `N_f = 24` with `3 nu_R`), showing that conformal
coupling `xi = 1/6` yields `W_spin <= 0` (`-3` or `0`), minimal coupling `xi = 0` yields
strictly attractive `W_spin > 0` (`+1` or `+4`), omitting the Kabat contact term hides the
sign flip (`+69` / `+72`), and the Chamseddine-Connes fermionic trace `2 N_D` is strictly
positive for all `N_D >= 1`. -/
theorem thm_cdig_sm_spin_sum_minimal_vs_conformal_and_kabat :
    (∀ nS nF nV xi : ℚ,
      sakharovKabatSpinSum nS nF nV xi =
        bulkOnlySpinSum nS nF nV xi + kabatContactTerm nV) ∧
    sakharovKabatSpinSum 4 (45 / 2) 12 (1 / 6) = -3 ∧
    sakharovKabatSpinSum 4 (45 / 2) 12 (1 / 6) < 0 ∧
    sakharovKabatSpinSum 4 (45 / 2) 12 0 = 1 ∧
    0 < sakharovKabatSpinSum 4 (45 / 2) 12 0 ∧
    (∀ xi : ℚ, 0 < sakharovKabatSpinSum 4 (45 / 2) 12 xi ↔ xi < 1 / 24) ∧
    sakharovKabatSpinSum 4 24 12 (1 / 6) = 0 ∧
    sakharovKabatSpinSum 4 24 12 (1 / 6) ≤ 0 ∧
    sakharovKabatSpinSum 4 24 12 0 = 4 ∧
    0 < sakharovKabatSpinSum 4 24 12 0 ∧
    (∀ xi : ℚ, 0 < sakharovKabatSpinSum 4 24 12 xi ↔ xi < 1 / 6) ∧
    bulkOnlySpinSum 4 (45 / 2) 12 (1 / 6) = 69 ∧
    bulkOnlySpinSum 4 24 12 (1 / 6) = 72 ∧
    (∀ nD : ℚ, 1 ≤ nD → 0 < chamseddineConnesFermionicTrace nD) ∧
    chamseddineConnesFermionicTrace (45 / 2) = 45 ∧
    chamseddineConnesFermionicTrace 24 = 48 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nS nF nV xi
    unfold sakharovKabatSpinSum bulkOnlySpinSum kabatContactTerm
    ring
  · unfold sakharovKabatSpinSum
    norm_num
  · unfold sakharovKabatSpinSum
    norm_num
  · unfold sakharovKabatSpinSum
    norm_num
  · unfold sakharovKabatSpinSum
    norm_num
  · intro xi
    unfold sakharovKabatSpinSum
    constructor <;> intro h <;> linarith
  · unfold sakharovKabatSpinSum
    norm_num
  · unfold sakharovKabatSpinSum
    norm_num
  · unfold sakharovKabatSpinSum
    norm_num
  · unfold sakharovKabatSpinSum
    norm_num
  · intro xi
    unfold sakharovKabatSpinSum
    constructor <;> intro h <;> linarith
  · unfold bulkOnlySpinSum
    norm_num
  · unfold bulkOnlySpinSum
    norm_num
  · intro nD hD
    unfold chamseddineConnesFermionicTrace
    linarith
  · unfold chamseddineConnesFermionicTrace
    norm_num
  · unfold chamseddineConnesFermionicTrace
    norm_num

/-! ## Section 3: Overlap-Kernel Repulsive-Sign Cancellation Threshold -/

/-- Total effective induced-gravity scalar-equivalent count combining a bare discrete overlap
kernel `nBare` with `nS` real scalars of nonminimal curvature coupling `xi`. -/
def totalEffectiveNeff (nBare nS xi : ℚ) : ℚ :=
  nBare + nS * (1 - 6 * xi)

/-- Combined effective count with `nS` minimally coupled (`xi = 0`) real scalars. -/
def minimalScalarCombinedNeff (nBare nS : ℚ) : ℚ :=
  nBare + nS

/-- Theorem 3: Combining a repulsive bare overlap kernel (`nBare < 0`) with `nS` minimal
scalars (`xi = 0`) flips total `N_eff = nBare + nS` to strictly attractive (`> 0`) iff
`nS > -nBare`. For general sub-conformal coupling `xi < 1/6`, the sharp threshold is
`nS > -nBare / (1 - 6 xi)`, whereas conformal scalars (`xi = 1/6`) cannot cancel `nBare < 0`. -/
theorem thm_cdig_overlap_effective_neff_sign_cancellation_threshold :
    (∀ nBare nS : ℚ, totalEffectiveNeff nBare nS 0 = minimalScalarCombinedNeff nBare nS) ∧
    (∀ nBare nS : ℚ, 0 < minimalScalarCombinedNeff nBare nS ↔ -nBare < nS) ∧
    (∀ nBare nS : ℚ, nBare < 0 → nS ≤ -nBare → minimalScalarCombinedNeff nBare nS ≤ 0) ∧
    (∀ nBare nS : ℚ, totalEffectiveNeff nBare nS (1 / 6) = nBare) ∧
    (∀ nBare nS xi : ℚ, xi < 1 / 6 →
      (0 < totalEffectiveNeff nBare nS xi ↔ -nBare / (1 - 6 * xi) < nS)) ∧
    (∀ (nBare : ℚ) (k : ℕ), -nBare < (k : ℚ) → 0 < minimalScalarCombinedNeff nBare (k : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nBare nS
    unfold totalEffectiveNeff minimalScalarCombinedNeff
    ring
  · intro nBare nS
    unfold minimalScalarCombinedNeff
    constructor <;> intro h <;> linarith
  · intro nBare nS _ hle
    unfold minimalScalarCombinedNeff
    linarith
  · intro nBare nS
    unfold totalEffectiveNeff
    ring
  · intro nBare nS xi hxi
    unfold totalEffectiveNeff
    have hpos : 0 < 1 - 6 * xi := by linarith
    have hne : (1 - 6 * xi) ≠ 0 := ne_of_gt hpos
    have hinv : 0 < (1 - 6 * xi)⁻¹ := by positivity
    have hcancel : (1 - 6 * xi) * (1 - 6 * xi)⁻¹ = 1 :=
      mul_inv_cancel₀ hne
    have hmul : (-nBare / (1 - 6 * xi)) * (1 - 6 * xi) = -nBare :=
      div_mul_cancel₀ (-nBare) hne
    have hdiv : -nBare / (1 - 6 * xi) = -nBare * (1 - 6 * xi)⁻¹ := div_eq_mul_inv _ _
    constructor
    · intro h
      nlinarith [h, hinv, hcancel, hdiv]
    · intro h
      nlinarith [h, hpos, hmul]
  · intro nBare k hk
    unfold minimalScalarCombinedNeff
    linarith

/-! ## Section 4: Five-Weight Orthogonal Modular Partition & Genuine Two-Model Separation -/

/-- Exact orthogonal Pauli-string Frobenius weight profile `(w_0, w_1, w_2, w_3, w_4)`
of a modular Hamiltonian `K = -log rho_A` separating identity (`w_0`), 1-body (`w_1`),
2-body (`w_2`), 3-body (`w_3`), and `>= 4`-body (`w_4`) contributions. -/
structure ModularWeightProfile where
  w0 : ℚ
  w1 : ℚ
  w2 : ℚ
  w3 : ℚ
  w4 : ℚ

/-- Full Parseval Frobenius weight `w_0 + w_1 + w_2 + w_3 + w_4`. -/
def fullModularWeight (p : ModularWeightProfile) : ℚ :=
  p.w0 + p.w1 + p.w2 + p.w3 + p.w4

/-- Exact traceless Frobenius weight `w_1 + w_2 + w_3 + w_4`. -/
def tracelessModularWeight (p : ModularWeightProfile) : ℚ :=
  p.w1 + p.w2 + p.w3 + p.w4

/-- Nonlocal (`>= 3`-body) Frobenius weight `w_3 + w_4`. -/
def nonlocalBodyWeight (p : ModularWeightProfile) : ℚ :=
  p.w3 + p.w4

/-- Nonlocal fraction `(w_3 + w_4) / (w_1 + w_2 + w_3 + w_4)` of the traceless modular weight. -/
def profileNonlocalFraction (p : ModularWeightProfile) : ℚ :=
  nonlocalBodyWeight p / tracelessModularWeight p

/-- Normalization predicate: all five weights are nonnegative and sum to `1`. -/
def isNormalizedProfile (p : ModularWeightProfile) : Prop :=
  0 ≤ p.w0 ∧ 0 ≤ p.w1 ∧ 0 ≤ p.w2 ∧ 0 ≤ p.w3 ∧ 0 ≤ p.w4 ∧ fullModularWeight p = 1

/-- Strictly 2-local modular Hamiltonian predicate (`w_3 = 0` and `w_4 = 0`). -/
def isTwoLocalProfile (p : ModularWeightProfile) : Prop :=
  p.w3 = 0 ∧ p.w4 = 0

/-- Concrete normalized local 2-body Gibbs model (`w_0 + w_1 + w_2 = 1`, `w_3 = w_4 = 0`). -/
def localGibbsModel : ModularWeightProfile :=
  { w0 := 3 / 5, w1 := 1 / 10, w2 := 3 / 10, w3 := 0, w4 := 0 }

/-- Concrete normalized dynamical quench model (`w_0 + w_1 + w_2 + w_3 + w_4 = 1`,
`w_3 > 0`, `w_4 > 0`). -/
def dynamicQuenchModel : ModularWeightProfile :=
  { w0 := 1 / 2, w1 := 1 / 10, w2 := 1 / 5, w3 := 3 / 20, w4 := 1 / 20 }

/-- Theorem 4: Exact five-weight orthogonal modular-Hamiltonian partition
`w_0 + w_1 + w_2 + w_3 + w_4 = fullModularWeight`, proving `0 <= (w_3 + w_4) / w_traceless <= 1`,
vanishing iff `w_3 = 0 ∧ w_4 = 0`, strict positivity whenever `w_3 > 0`, and a genuine two-model
separation exhibiting two explicit normalized models (`localGibbsModel` with `w_3 = w_4 = 0` vs
`dynamicQuenchModel` with `w_3 > 0` and `w_4 > 0`) proving that Parseval normalization alone does
not force 2-locality of `K`. -/
theorem thm_cdig_modular_weight_partition_and_two_model_separation :
    (∀ p : ModularWeightProfile,
      p.w0 + p.w1 + p.w2 + p.w3 + p.w4 = fullModularWeight p) ∧
    (∀ p : ModularWeightProfile,
      0 ≤ p.w1 → 0 ≤ p.w2 → 0 ≤ p.w3 → 0 ≤ p.w4 → 0 < tracelessModularWeight p →
      0 ≤ profileNonlocalFraction p ∧
      profileNonlocalFraction p ≤ 1 ∧
      (profileNonlocalFraction p = 0 ↔ isTwoLocalProfile p)) ∧
    (∀ p : ModularWeightProfile,
      0 ≤ p.w1 → 0 ≤ p.w2 → 0 ≤ p.w4 → 0 < p.w3 →
      0 < profileNonlocalFraction p) ∧
    (isNormalizedProfile localGibbsModel ∧
      isTwoLocalProfile localGibbsModel ∧
      localGibbsModel.w3 = 0 ∧
      profileNonlocalFraction localGibbsModel = 0) ∧
    (isNormalizedProfile dynamicQuenchModel ∧
      ¬ isTwoLocalProfile dynamicQuenchModel ∧
      0 < dynamicQuenchModel.w3 ∧
      0 < dynamicQuenchModel.w4 ∧
      profileNonlocalFraction dynamicQuenchModel = 2 / 5 ∧
      0 < profileNonlocalFraction dynamicQuenchModel) ∧
    (∃ pLocal pQuench : ModularWeightProfile,
      isNormalizedProfile pLocal ∧
      isNormalizedProfile pQuench ∧
      isTwoLocalProfile pLocal ∧
      ¬ isTwoLocalProfile pQuench ∧
      pLocal.w3 = 0 ∧
      0 < pQuench.w3) := by
  have hLocalNorm : isNormalizedProfile localGibbsModel := by
    unfold isNormalizedProfile fullModularWeight localGibbsModel
    dsimp only
    norm_num
  have hLocalTwo : isTwoLocalProfile localGibbsModel := by
    unfold isTwoLocalProfile localGibbsModel
    dsimp only
    exact ⟨rfl, rfl⟩
  have hQuenchNorm : isNormalizedProfile dynamicQuenchModel := by
    unfold isNormalizedProfile fullModularWeight dynamicQuenchModel
    dsimp only
    norm_num
  have hQuenchNotTwo : ¬ isTwoLocalProfile dynamicQuenchModel := by
    intro h
    have h3 : dynamicQuenchModel.w3 = 0 := h.1
    unfold dynamicQuenchModel at h3
    dsimp only at h3
    norm_num at h3
  have hQuenchW3Pos : 0 < dynamicQuenchModel.w3 := by
    unfold dynamicQuenchModel
    dsimp only
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rfl
  · intro p hw1 hw2 hw3 hw4 htot
    unfold profileNonlocalFraction
    have hnl_nonneg : 0 ≤ nonlocalBodyWeight p := by
      unfold nonlocalBodyWeight
      linarith
    have hne : tracelessModularWeight p ≠ 0 := ne_of_gt htot
    have hinv : 0 < (tracelessModularWeight p)⁻¹ := by positivity
    have hcancel :
        tracelessModularWeight p * (tracelessModularWeight p)⁻¹ = 1 :=
      mul_inv_cancel₀ hne
    have hdiv :
        nonlocalBodyWeight p / tracelessModularWeight p =
          nonlocalBodyWeight p * (tracelessModularWeight p)⁻¹ := div_eq_mul_inv _ _
    have hle : nonlocalBodyWeight p ≤ tracelessModularWeight p := by
      unfold nonlocalBodyWeight tracelessModularWeight
      linarith
    refine ⟨by positivity, ?_, ?_⟩
    · nlinarith [hle, hinv, hcancel, hdiv]
    · constructor
      · intro hzero
        have hmul :
            (nonlocalBodyWeight p / tracelessModularWeight p) *
              tracelessModularWeight p = nonlocalBodyWeight p :=
          div_mul_cancel₀ (nonlocalBodyWeight p) hne
        rw [hzero, zero_mul] at hmul
        have hsum : p.w3 + p.w4 = 0 := by
          unfold nonlocalBodyWeight at hmul
          linarith
        unfold isTwoLocalProfile
        exact ⟨by linarith, by linarith⟩
      · intro htwo
        unfold isTwoLocalProfile at htwo
        unfold nonlocalBodyWeight
        rw [htwo.1, htwo.2]
        norm_num
  · intro p hw1 hw2 hw4 hw3
    unfold profileNonlocalFraction nonlocalBodyWeight tracelessModularWeight
    have hnl : 0 < p.w3 + p.w4 := by linarith
    have htot : 0 < p.w1 + p.w2 + p.w3 + p.w4 := by linarith
    positivity
  · refine ⟨hLocalNorm, hLocalTwo, rfl, ?_⟩
    unfold profileNonlocalFraction nonlocalBodyWeight tracelessModularWeight localGibbsModel
    dsimp only
    norm_num
  · refine ⟨hQuenchNorm, hQuenchNotTwo, hQuenchW3Pos, ?_, ?_, ?_⟩
    · unfold dynamicQuenchModel
      dsimp only
      norm_num
    · unfold profileNonlocalFraction nonlocalBodyWeight tracelessModularWeight dynamicQuenchModel
      dsimp only
      norm_num
    · unfold profileNonlocalFraction nonlocalBodyWeight tracelessModularWeight dynamicQuenchModel
      dsimp only
      norm_num
  · exact ⟨localGibbsModel, dynamicQuenchModel,
      hLocalNorm, hQuenchNorm, hLocalTwo, hQuenchNotTwo, rfl, hQuenchW3Pos⟩

/-! ## Section 5: Unified Curved-Overlap Phase Boundary & Kabat Contact Shift -/

/-- Gauge vector coefficient in the induced-gravity spin sum:
`-4` with the Kabat contact term (`-6 N_g`) vs `+2` in the bulk-only convention. -/
def gaugeVectorCoeff (includeKabat : Bool) : ℚ :=
  if includeKabat then -(4 : ℚ) else 2

/-- Unified curved-overlap effective induced-gravity coefficient `N_eff^{total}` combining
`nS` real scalars of nonminimal coupling `xiH`, `nF` Dirac-equivalent fermions each carrying
discrete curved-overlap coefficient `nOv`, and `nG` gauge vectors with Kabat contact switch. -/
def unifiedCurvedOverlapNeff
    (nF nG nS xiH nOv : ℚ) (includeKabat : Bool) : ℚ :=
  nS * (1 - 6 * xiH) + nF * nOv + gaugeVectorCoeff includeKabat * nG

/-- Exact critical Higgs nonminimal coupling `xi_H^{crit}` where `N_eff^{total} = 0`
for `nS > 0`. -/
def unifiedCriticalXiH
    (nF nG nS nOv : ℚ) (includeKabat : Bool) : ℚ :=
  (1 : ℚ) / 6 + (nF * nOv + gaugeVectorCoeff includeKabat * nG) / (6 * nS)

/-- Theorem 5: Exact unified curved-overlap attractive/repulsive phase boundary:
for all `nS > 0` and both Kabat contact switches (`true` / `false`),
`N_eff^{total}(nF, nG, nS, xiH, nOv) > 0 ↔ xiH < xi_H^{crit}`, exact vanishing occurs at
`xiH = xi_H^{crit}`, including the Kabat contact term shifts `N_eff^{total}` by `-6 nG` and
shifts `xi_H^{crit}` downward by `nG / nS`, setting `nOv = 2` recovers the continuum
Sakharov-Kabat and bulk-only spin sums, and the five benchmark continuum thresholds
(minimal SM, SM + `3 nu_R`, minimal `SU(5)`, minimal `SO(10)`, and scalar-augmented SM)
evaluate to exact rationals `1/24`, `1/6`, `-1/12`, `-5/58`, and `13/96`. -/
theorem thm_cdig_unified_overlap_phase_boundary :
    (∀ (nF nG nS xiH nOv : ℚ) (includeKabat : Bool), 0 < nS →
      (0 < unifiedCurvedOverlapNeff nF nG nS xiH nOv includeKabat ↔
        xiH < unifiedCriticalXiH nF nG nS nOv includeKabat)) ∧
    (∀ (nF nG nS nOv : ℚ) (includeKabat : Bool), nS ≠ 0 →
      unifiedCurvedOverlapNeff nF nG nS
        (unifiedCriticalXiH nF nG nS nOv includeKabat) nOv includeKabat = 0) ∧
    (∀ (nF nG nS xiH nOv : ℚ),
      unifiedCurvedOverlapNeff nF nG nS xiH nOv true =
        unifiedCurvedOverlapNeff nF nG nS xiH nOv false - 6 * nG) ∧
    (∀ (nF nG nS nOv : ℚ), nS ≠ 0 →
      unifiedCriticalXiH nF nG nS nOv true =
        unifiedCriticalXiH nF nG nS nOv false - nG / nS) ∧
    (∀ (nF nG nS xiH : ℚ),
      unifiedCurvedOverlapNeff nF nG nS xiH 2 true =
        sakharovKabatSpinSum nS nF nG xiH ∧
      unifiedCurvedOverlapNeff nF nG nS xiH 2 false =
        bulkOnlySpinSum nS nF nG xiH) ∧
    unifiedCriticalXiH (45 / 2) 12 4 2 true = 1 / 24 ∧
    unifiedCriticalXiH 24 12 4 2 true = 1 / 6 ∧
    unifiedCriticalXiH (45 / 2) 24 34 2 true = -(1 / 12) ∧
    unifiedCriticalXiH 24 45 87 2 true = -(5 / 58) ∧
    unifiedCriticalXiH (45 / 2) 12 16 2 true = 13 / 96 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nF nG nS xiH nOv includeKabat hnS
    have h6nS : 0 < 6 * nS := by linarith
    have hne : 6 * nS ≠ 0 := ne_of_gt h6nS
    have hmul :
        ((nF * nOv + gaugeVectorCoeff includeKabat * nG) / (6 * nS)) * (6 * nS) =
          nF * nOv + gaugeVectorCoeff includeKabat * nG :=
      div_mul_cancel₀ (nF * nOv + gaugeVectorCoeff includeKabat * nG) hne
    have hcrit :
        unifiedCriticalXiH nF nG nS nOv includeKabat * (6 * nS) =
          nS + (nF * nOv + gaugeVectorCoeff includeKabat * nG) := by
      unfold unifiedCriticalXiH
      have h1 :
          ((1 : ℚ) / 6 + (nF * nOv + gaugeVectorCoeff includeKabat * nG) / (6 * nS)) *
              (6 * nS) =
            nS + ((nF * nOv + gaugeVectorCoeff includeKabat * nG) / (6 * nS)) * (6 * nS) := by
        ring
      linarith [h1, hmul]
    have hfactor :
        unifiedCurvedOverlapNeff nF nG nS xiH nOv includeKabat =
          (unifiedCriticalXiH nF nG nS nOv includeKabat - xiH) * (6 * nS) := by
      have hexp :
          (unifiedCriticalXiH nF nG nS nOv includeKabat - xiH) * (6 * nS) =
            unifiedCriticalXiH nF nG nS nOv includeKabat * (6 * nS) - 6 * nS * xiH := by
        ring
      have hneff :
          unifiedCurvedOverlapNeff nF nG nS xiH nOv includeKabat =
            nS + (nF * nOv + gaugeVectorCoeff includeKabat * nG) - 6 * nS * xiH := by
        unfold unifiedCurvedOverlapNeff
        ring
      linarith [hexp, hneff, hcrit]
    constructor
    · intro h
      rw [hfactor] at h
      nlinarith [h, h6nS]
    · intro h
      rw [hfactor]
      nlinarith [h, h6nS]
  · intro nF nG nS nOv includeKabat hnS
    have hne : 6 * nS ≠ 0 := by
      intro h
      apply hnS
      linarith
    have hmul :
        ((nF * nOv + gaugeVectorCoeff includeKabat * nG) / (6 * nS)) * (6 * nS) =
          nF * nOv + gaugeVectorCoeff includeKabat * nG :=
      div_mul_cancel₀ (nF * nOv + gaugeVectorCoeff includeKabat * nG) hne
    unfold unifiedCurvedOverlapNeff unifiedCriticalXiH
    have hexp :
        nS * (1 - 6 * ((1 : ℚ) / 6 +
            (nF * nOv + gaugeVectorCoeff includeKabat * nG) / (6 * nS))) +
            nF * nOv + gaugeVectorCoeff includeKabat * nG =
          (nF * nOv + gaugeVectorCoeff includeKabat * nG) -
            ((nF * nOv + gaugeVectorCoeff includeKabat * nG) / (6 * nS)) * (6 * nS) := by
      ring
    linarith [hexp, hmul]
  · intro nF nG nS xiH nOv
    unfold unifiedCurvedOverlapNeff gaugeVectorCoeff
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  · intro nF nG nS nOv hnS
    have hne6 : 6 * nS ≠ 0 := by
      intro h
      apply hnS
      linarith
    have hinv6 : (6 * nS) * (6 * nS)⁻¹ = 1 := mul_inv_cancel₀ hne6
    have hL :
        ((nF * nOv + gaugeVectorCoeff true * nG) / (6 * nS)) * (6 * nS) =
          nF * nOv - 4 * nG := by
      rw [div_mul_cancel₀ _ hne6]
      unfold gaugeVectorCoeff
      simp only [↓reduceIte]
      ring
    have hR :
        ((nF * nOv + gaugeVectorCoeff false * nG) / (6 * nS)) * (6 * nS) =
          nF * nOv + 2 * nG := by
      rw [div_mul_cancel₀ _ hne6]
      unfold gaugeVectorCoeff
      simp only [Bool.false_eq_true, ↓reduceIte]
    have hG : (nG / nS) * (6 * nS) = 6 * nG := by
      have h1 : (nG / nS) * (6 * nS) = 6 * ((nG / nS) * nS) := by ring
      rw [h1, div_mul_cancel₀ nG hnS]
    have hmulEq :
        unifiedCriticalXiH nF nG nS nOv true * (6 * nS) =
          (unifiedCriticalXiH nF nG nS nOv false - nG / nS) * (6 * nS) := by
      unfold unifiedCriticalXiH
      have h1 :
          ((1 : ℚ) / 6 + (nF * nOv + gaugeVectorCoeff true * nG) / (6 * nS)) * (6 * nS) =
            nS + ((nF * nOv + gaugeVectorCoeff true * nG) / (6 * nS)) * (6 * nS) := by
        ring
      have h2 :
          (((1 : ℚ) / 6 + (nF * nOv + gaugeVectorCoeff false * nG) / (6 * nS)) - nG / nS) *
              (6 * nS) =
            nS + ((nF * nOv + gaugeVectorCoeff false * nG) / (6 * nS)) * (6 * nS) -
              (nG / nS) * (6 * nS) := by
        ring
      linarith [h1, h2, hL, hR, hG]
    calc
      unifiedCriticalXiH nF nG nS nOv true
          = unifiedCriticalXiH nF nG nS nOv true * ((6 * nS) * (6 * nS)⁻¹) := by
              rw [hinv6, mul_one]
      _ = (unifiedCriticalXiH nF nG nS nOv true * (6 * nS)) * (6 * nS)⁻¹ := by
              ring
      _ = ((unifiedCriticalXiH nF nG nS nOv false - nG / nS) * (6 * nS)) * (6 * nS)⁻¹ := by
              rw [hmulEq]
      _ = (unifiedCriticalXiH nF nG nS nOv false - nG / nS) * ((6 * nS) * (6 * nS)⁻¹) := by
              ring
      _ = unifiedCriticalXiH nF nG nS nOv false - nG / nS := by
              rw [hinv6, mul_one]
  · intro nF nG nS xiH
    constructor
    · unfold unifiedCurvedOverlapNeff gaugeVectorCoeff sakharovKabatSpinSum
      simp only [↓reduceIte]
      ring
    · unfold unifiedCurvedOverlapNeff gaugeVectorCoeff bulkOnlySpinSum
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
  · unfold unifiedCriticalXiH gaugeVectorCoeff
    simp only [↓reduceIte]
    norm_num
  · unfold unifiedCriticalXiH gaugeVectorCoeff
    simp only [↓reduceIte]
    norm_num
  · unfold unifiedCriticalXiH gaugeVectorCoeff
    simp only [↓reduceIte]
    norm_num
  · unfold unifiedCriticalXiH gaugeVectorCoeff
    simp only [↓reduceIte]
    norm_num
  · unfold unifiedCriticalXiH gaugeVectorCoeff
    simp only [↓reduceIte]
    norm_num

end CurvedD4InducedGravitySign
end Work
