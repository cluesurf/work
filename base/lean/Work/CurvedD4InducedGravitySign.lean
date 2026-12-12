module

public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curved-Space `D_4` Induced-Gravity Sign, Sakharov-Kabat Spin Sums, and Modular-Weight Partition

Scope: Four constructive rational and algebraic theorems auditing induced-gravity signs on curved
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
(4) Exact orthogonal modular-Hamiltonian Frobenius-weight partition `w_1 + w_2 + w_nonlocal = w_total`,
    proving `0 <= w_nonlocal / w_total <= 1` and vanishing iff `w_nonlocal = 0` (2-local `K`),
    together with an explicit scope boundary separating positive `a_1` induced-gravity sign from
    nonlinear 4D Einstein dynamics and discrete diffeomorphism invariance.

Does not prove: Nonlinear 4D Einstein field equations from a discrete lattice, discrete
diffeomorphism invariance `Diff(M)`, continuum unquenched convergence of lattice induced gravity,
or locality of modular Hamiltonians in interacting many-body dynamics (all remain candidly OPEN).

Four public headline theorems:
1. `Work.CurvedD4InducedGravitySign.thm_cdig_sakharov_scalar_conformal_sign_flip`
2. `Work.CurvedD4InducedGravitySign.thm_cdig_sm_spin_sum_minimal_vs_conformal_and_kabat`
3. `Work.CurvedD4InducedGravitySign.thm_cdig_overlap_effective_neff_sign_cancellation_threshold`
4. `Work.CurvedD4InducedGravitySign.thm_cdig_modular_weight_partition_and_scope_boundary`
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
    have hcancel : (1 - 6 * xi) * (1 - 6 * xi)⁻¹ = 1 := by
      field_simp [hne]
    have hmul : (-nBare / (1 - 6 * xi)) * (1 - 6 * xi) = -nBare := by
      field_simp [hne]
    have hdiv : -nBare / (1 - 6 * xi) = -nBare * (1 - 6 * xi)⁻¹ := div_eq_mul_inv _ _
    constructor
    · intro h
      nlinarith [h, hinv, hcancel, hdiv]
    · intro h
      nlinarith [h, hpos, hmul]
  · intro nBare k hk
    unfold minimalScalarCombinedNeff
    linarith

/-! ## Section 4: Orthogonal Modular-Weight Partition & Scope Boundary -/

/-- Exact total traceless Frobenius weight `w_total = w_1 + w_2 + w_nonlocal` for the
orthogonal 1-body, 2-body, and `>= 3`-body decomposition of a modular Hamiltonian `K`. -/
def modularWeightTotal (w1 w2 wNonlocal : ℚ) : ℚ :=
  w1 + w2 + wNonlocal

/-- Nonlocal (`>= 3`-body) fraction `w_nonlocal / w_total` of the traceless modular weight. -/
def nonlocalModularFraction (w1 w2 wNonlocal : ℚ) : ℚ :=
  wNonlocal / modularWeightTotal w1 w2 wNonlocal

/-- Candid epistemic scope record separating a positive `a_1` induced-gravity sign from
unproved nonlinear 4D Einstein dynamics and discrete diffeomorphism invariance. -/
structure InducedGravityScopeBoundary where
  positiveA1SignEstablished : Bool
  nonlinear4DEinsteinDynamicsProved : Bool
  discreteDiffeomorphismInvarianceProved : Bool
  localModularInInteractingDynamicsProved : Bool
deriving DecidableEq, Repr

/-- Verified scope record for the curved-space `D_4` induced-gravity audit. -/
def canonicalScopeBoundary : InducedGravityScopeBoundary :=
  { positiveA1SignEstablished := true
    nonlinear4DEinsteinDynamicsProved := false
    discreteDiffeomorphismInvarianceProved := false
    localModularInInteractingDynamicsProved := false }

/-- Theorem 4: Exact orthogonal modular-weight partition `w_1 + w_2 + w_nonlocal = w_total`,
proving `0 <= w_nonlocal / w_total <= 1`, vanishing iff `w_nonlocal = 0` (2-local `K`),
strict positivity whenever `w_nonlocal > 0`, and explicit separation between positive `a_1`
sign and unproved nonlinear 4D Einstein / `Diff(M)` dynamics. -/
theorem thm_cdig_modular_weight_partition_and_scope_boundary :
    (∀ w1 w2 wNonlocal : ℚ,
      w1 + w2 + wNonlocal = modularWeightTotal w1 w2 wNonlocal) ∧
    (∀ w1 w2 wNonlocal : ℚ,
      0 ≤ w1 → 0 ≤ w2 → 0 ≤ wNonlocal → 0 < modularWeightTotal w1 w2 wNonlocal →
      0 ≤ nonlocalModularFraction w1 w2 wNonlocal ∧
      nonlocalModularFraction w1 w2 wNonlocal ≤ 1 ∧
      (nonlocalModularFraction w1 w2 wNonlocal = 0 ↔ wNonlocal = 0)) ∧
    (∀ w1 w2 wNonlocal : ℚ,
      0 ≤ w1 → 0 ≤ w2 → 0 < wNonlocal →
      0 < nonlocalModularFraction w1 w2 wNonlocal) ∧
    (∀ w1 w2 : ℚ, modularWeightTotal w1 w2 0 = w1 + w2) ∧
    canonicalScopeBoundary.positiveA1SignEstablished = true ∧
    canonicalScopeBoundary.nonlinear4DEinsteinDynamicsProved = false ∧
    canonicalScopeBoundary.discreteDiffeomorphismInvarianceProved = false ∧
    canonicalScopeBoundary.localModularInInteractingDynamicsProved = false := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro w1 w2 wNonlocal
    rfl
  · intro w1 w2 wNonlocal hw1 hw2 hwnl htot
    unfold nonlocalModularFraction
    have hne : modularWeightTotal w1 w2 wNonlocal ≠ 0 := ne_of_gt htot
    have hinv : 0 < (modularWeightTotal w1 w2 wNonlocal)⁻¹ := by positivity
    have hcancel :
        modularWeightTotal w1 w2 wNonlocal * (modularWeightTotal w1 w2 wNonlocal)⁻¹ = 1 := by
      field_simp [hne]
    have hdiv :
        wNonlocal / modularWeightTotal w1 w2 wNonlocal =
          wNonlocal * (modularWeightTotal w1 w2 wNonlocal)⁻¹ := div_eq_mul_inv _ _
    have hle : wNonlocal ≤ modularWeightTotal w1 w2 wNonlocal := by
      unfold modularWeightTotal
      linarith
    refine ⟨by positivity, ?_, ?_⟩
    · nlinarith [hle, hinv, hcancel, hdiv]
    · constructor
      · intro hzero
        have hmul :
            (wNonlocal / modularWeightTotal w1 w2 wNonlocal) *
              modularWeightTotal w1 w2 wNonlocal = wNonlocal := by
          field_simp [hne]
        rw [hzero, zero_mul] at hmul
        exact hmul.symm
      · intro hzero
        rw [hzero, zero_div]
  · intro w1 w2 wNonlocal hw1 hw2 hwnl
    unfold nonlocalModularFraction modularWeightTotal
    have htot : 0 < w1 + w2 + wNonlocal := by linarith
    positivity
  · intro w1 w2
    unfold modularWeightTotal
    ring

end CurvedD4InducedGravitySign
end Work
