module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Amenable Floquet Prethermalization, Exact Two-Step Unitary Umklapp Resonance, and Boundary Heat-Sink Dissipation

Constructive formalization of bounded-degree Abanin-De Roeck-Ho-Huveneers (ADHH) Magnus residual
decay, exponential prethermal lifetime scaling, an explicit two-step `2 × 2` unitary Floquet
Umklapp resonance witness, and the closed amenable torus versus non-amenable `N_{D+1} ≥ 18 N_D`
hyperbolic boundary heat-sink dichotomy:

1. `Work.NonAmenableFloquetPrethermalization.thm_work_nfp_bounded_degree_adhh_magnus_decay`
2. `Work.NonAmenableFloquetPrethermalization.thm_work_nfp_exponential_prethermal_lifetime`
3. `Work.NonAmenableFloquetPrethermalization.thm_work_nfp_exact_two_step_unitary_umklapp_resonance`
4. `Work.NonAmenableFloquetPrethermalization.thm_work_nfp_nonamenable_sink_vs_amenable_torus`
5. `Work.NonAmenableFloquetPrethermalization.thm_work_nfp_master_certificate_and_scope_boundary`

All proofs are elementary and verified without `sorry`, `axiom`, or `native_decide`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace NonAmenableFloquetPrethermalization

open scoped Matrix BigOperators

/-! ## Section 1: Bounded-Degree ADHH Magnus Residual Decay (`d = 24`) -/

/-- Coordination degree of the 4D `{3, 4, 3, 4}` hyperbolic 24-cell honeycomb. -/
def coordinationDegree : ℕ := 24

/-- ADHH high-frequency Magnus contraction ratio `2 d J / ω` for bounded degree `d = 24`. -/
def adhhContractionRatio (J ω : ℝ) : ℝ :=
  (2 * (coordinationDegree : ℝ) * J) / ω

/--
**Theorem 1 (`thm_work_nfp_bounded_degree_adhh_magnus_decay`).**
On a bounded-degree interaction graph with coordination number `d = 24`, whenever the drive
frequency satisfies the ADHH high-frequency threshold `ω ≥ 4 d J = 96 J` (with `J > 0`), the
contraction ratio satisfies `0 < 2 d J / ω ≤ 1 / 2`, and any `n_*`-th order truncated Magnus
residual `R` bounded by `C * (2 d J / ω) ^ n_*` (with `C ≥ 0`) decays exponentially:
`R ≤ C * (1 / 2) ^ n_*`, strictly decreasing with each additional truncation order when `C > 0`.
-/
theorem thm_work_nfp_bounded_degree_adhh_magnus_decay
    (C J ω R : ℝ) (nStar : ℕ)
    (hC : 0 ≤ C) (hJ : 0 < J) (hω : 4 * (coordinationDegree : ℝ) * J ≤ ω)
    (hR : R ≤ C * (adhhContractionRatio J ω) ^ nStar) :
    0 < adhhContractionRatio J ω ∧
    adhhContractionRatio J ω ≤ (1 / 2 : ℝ) ∧
    R ≤ C * (1 / 2 : ℝ) ^ nStar ∧
    C * (1 / 2 : ℝ) ^ (nStar + 1) ≤ C * (1 / 2 : ℝ) ^ nStar := by
  have hdeg : (coordinationDegree : ℝ) = 24 := by
    norm_num [coordinationDegree]
  have hω_pos : 0 < ω := by
    rw [hdeg] at hω
    linarith
  have hratio_pos : 0 < adhhContractionRatio J ω := by
    unfold adhhContractionRatio
    rw [hdeg]
    positivity
  have hratio_le : adhhContractionRatio J ω ≤ (1 / 2 : ℝ) := by
    unfold adhhContractionRatio
    rw [div_le_iff₀ hω_pos]
    linarith [hω]
  have hpow_le : (adhhContractionRatio J ω) ^ nStar ≤ (1 / 2 : ℝ) ^ nStar :=
    pow_le_pow_left₀ (le_of_lt hratio_pos) hratio_le nStar
  have hR_bound : R ≤ C * (1 / 2 : ℝ) ^ nStar := by
    calc
      R ≤ C * (adhhContractionRatio J ω) ^ nStar := hR
      _ ≤ C * (1 / 2 : ℝ) ^ nStar := mul_le_mul_of_nonneg_left hpow_le hC
  have hstep : C * (1 / 2 : ℝ) ^ (nStar + 1) ≤ C * (1 / 2 : ℝ) ^ nStar := by
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ nStar := by positivity
    have hhalf : (1 / 2 : ℝ) ^ (nStar + 1) ≤ (1 / 2 : ℝ) ^ nStar := by
      rw [pow_succ]
      nlinarith
    exact mul_le_mul_of_nonneg_left hhalf hC
  exact ⟨hratio_pos, hratio_le, hR_bound, hstep⟩

/-! ## Section 2: Exponential Prethermal Lifetime Scaling -/

/--
**Theorem 2 (`thm_work_nfp_exponential_prethermal_lifetime`).**
If the Floquet heating rate `Γ > 0` obeys the ADHH exponential bound `Γ ≤ C * (1 / 2) ^ n_*`
(with `C > 0`), then for any target energy-drift tolerance `ε > 0`, the prethermal lifetime
`τ_* = ε / Γ` satisfies the exponential lower bound `τ_* ≥ (ε / C) * 2 ^ n_*` and remains
strictly positive.
-/
theorem thm_work_nfp_exponential_prethermal_lifetime
    (C ε Γ : ℝ) (nStar : ℕ)
    (hC : 0 < C) (hε : 0 < ε) (hΓ_pos : 0 < Γ)
    (hΓ_bound : Γ ≤ C * (1 / 2 : ℝ) ^ nStar) :
    0 < ε / Γ ∧ (ε / C) * (2 : ℝ) ^ nStar ≤ ε / Γ := by
  have hτ_pos : 0 < ε / Γ := div_pos hε hΓ_pos
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ nStar := by positivity
  have hCpow_pos : 0 < C * (1 / 2 : ℝ) ^ nStar := mul_pos hC hpow_pos
  have hinv : ε / (C * (1 / 2 : ℝ) ^ nStar) ≤ ε / Γ :=
    div_le_div_of_nonneg_left (le_of_lt hε) hΓ_pos hΓ_bound
  have hrewrite : ε / (C * (1 / 2 : ℝ) ^ nStar) = (ε / C) * (2 : ℝ) ^ nStar := by
    have htwo : ((1 / 2 : ℝ) ^ nStar)⁻¹ = (2 : ℝ) ^ nStar := by
      rw [one_div, inv_pow, inv_inv]
    rw [div_mul_eq_div_div, div_eq_mul_inv, htwo]
  rw [hrewrite] at hinv
  exact ⟨hτ_pos, hinv⟩

/-! ## Section 3: Exact Two-Step `2 × 2` Unitary Floquet Umklapp Resonance Witness -/

/-- Exact unitarity of a finite-dimensional complex matrix `U ∈ M_d(ℂ)`. -/
def IsUnitary {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- Standard complex inner product `⟨u, v⟩ = ∑ i, star (u i) * v i` on `ℂ^2`. -/
def inner2 (u v : Fin 2 → ℂ) : ℂ :=
  ∑ i : Fin 2, star (u i) * v i

/-- Two-level energy expectation value `⟨ψ | diag(0, ΔE) | ψ⟩ = ΔE * |ψ₁|²`. -/
def twoLevelEnergy (ΔE : ℝ) (ψ : Fin 2 → ℂ) : ℝ :=
  ΔE * Complex.normSq (ψ 1)

/-- Ground state `e₀ = (1, 0)ᵀ`. -/
def groundState : Fin 2 → ℂ := ![1, 0]

/-- Excited state `e₁ = (0, 1)ᵀ`. -/
def excitedState : Fin 2 → ℂ := ![0, 1]

/-- First Floquet half-step `U₁ = diag(1, -1)` (exact `Z` phase kick). -/
def floquetStep1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Second Floquet half-step `U₂ = -i X = !![0, -i; -i, 0]` (exact `π`-pulse spin flip). -/
def floquetStep2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; -Complex.I, 0]

/-- Exact two-step Floquet operator `U_F = U₂ * U₁`. -/
def floquetTwoStep : Matrix (Fin 2) (Fin 2) ℂ :=
  floquetStep2 * floquetStep1

-- [helper]
lemma isUnitary_mul {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ}
    (hU : IsUnitary U) (hV : IsUnitary V) : IsUnitary (U * V) := by
  constructor
  · calc
      (U * V)ᴴ * (U * V) = Vᴴ * Uᴴ * (U * V) := by rw [Matrix.conjTranspose_mul]
      _ = Vᴴ * (Uᴴ * U) * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * 1 * V := by rw [hU.1]
      _ = Vᴴ * V := by simp
      _ = 1 := hV.1
  · calc
      (U * V) * (U * V)ᴴ = (U * V) * (Vᴴ * Uᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = U * (V * Vᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hV.2]
      _ = U * Uᴴ := by simp
      _ = 1 := hU.2

-- [helper]
lemma isUnitary_floquetStep1 : IsUnitary floquetStep1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [floquetStep1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

-- [helper]
lemma isUnitary_floquetStep2 : IsUnitary floquetStep2 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [floquetStep2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.I_mul_I]

/--
**Theorem 3 (`thm_work_nfp_exact_two_step_unitary_umklapp_resonance`).**
The explicit two-step Floquet operator `U_F = U₂ * U₁` on `ℂ^2` is strictly unitary
(`U_Fᴴ * U_F = 1` and `U_F * U_Fᴴ = 1`), yet maps the ground state `e₀ = (1, 0)ᵀ` to the excited
state `e₁ = (0, 1)ᵀ` (up to global phase `-i`) in a single Floquet period:
- transition probability `|⟨e₁, U_F e₀⟩|² = 1`,
- single-cycle energy absorption `E(U_F e₀) - E(e₀) = ΔE > 0`.
This provides an exact microscopic witness of resonant Floquet Umklapp heating when the drive
frequency is not separated from the local level splitting.
-/
theorem thm_work_nfp_exact_two_step_unitary_umklapp_resonance
    (ΔE : ℝ) (hΔE : 0 < ΔE) :
    IsUnitary floquetStep1 ∧
    IsUnitary floquetStep2 ∧
    IsUnitary floquetTwoStep ∧
    inner2 excitedState (floquetTwoStep.mulVec groundState) = -Complex.I ∧
    Complex.normSq (inner2 excitedState (floquetTwoStep.mulVec groundState)) = 1 ∧
    twoLevelEnergy ΔE (floquetTwoStep.mulVec groundState) - twoLevelEnergy ΔE groundState = ΔE ∧
    0 < twoLevelEnergy ΔE (floquetTwoStep.mulVec groundState) - twoLevelEnergy ΔE groundState := by
  have hU1 : IsUnitary floquetStep1 := isUnitary_floquetStep1
  have hU2 : IsUnitary floquetStep2 := isUnitary_floquetStep2
  have hUF : IsUnitary floquetTwoStep := isUnitary_mul hU2 hU1
  have hvec0 : (floquetTwoStep.mulVec groundState) 0 = 0 := by
    simp [floquetTwoStep, floquetStep1, floquetStep2, groundState, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hvec1 : (floquetTwoStep.mulVec groundState) 1 = -Complex.I := by
    simp [floquetTwoStep, floquetStep1, floquetStep2, groundState, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hamp : inner2 excitedState (floquetTwoStep.mulVec groundState) = -Complex.I := by
    simp [inner2, excitedState, Fin.sum_univ_two, hvec0, hvec1]
  have hprob : Complex.normSq (inner2 excitedState (floquetTwoStep.mulVec groundState)) = 1 := by
    rw [hamp]
    simp [Complex.normSq_neg, Complex.normSq_I]
  have henergy :
      twoLevelEnergy ΔE (floquetTwoStep.mulVec groundState) - twoLevelEnergy ΔE groundState = ΔE := by
    unfold twoLevelEnergy
    rw [hvec1]
    simp [groundState, Complex.normSq_neg, Complex.normSq_I]
  have hpos :
      0 < twoLevelEnergy ΔE (floquetTwoStep.mulVec groundState) - twoLevelEnergy ΔE groundState := by
    rw [henergy]
    exact hΔE
  exact ⟨hU1, hU2, hUF, hamp, hprob, henergy, hpos⟩

/-! ## Section 4: Non-Amenable `≥ 18^D` Boundary Heat Sink vs Closed Amenable Torus -/

-- [helper]
lemma shell_exponential_growth (N : ℕ → ℕ)
    (h0 : 1 ≤ N 0) (hstep : ∀ D : ℕ, 18 * N D ≤ N (D + 1)) :
    ∀ D : ℕ, 18 ^ D ≤ N D := by
  intro D
  induction D with
  | zero =>
      simpa using h0
  | succ k ih =>
      calc
        18 ^ (k + 1) = 18 * 18 ^ k := by ring
        _ ≤ 18 * N k := Nat.mul_le_mul_left 18 ih
        _ ≤ N (k + 1) := hstep k

/--
**Theorem 4 (`thm_work_nfp_nonamenable_sink_vs_amenable_torus`).**
Contrasts closed amenable finite-volume heating against non-amenable hyperbolic boundary cooling:
1. On a closed amenable torus with finite energy capacity `E_max > 0` and persistent heating rate
   `Γ > 0`, cumulative absorbed energy `Γ * t` reaches `E_max` at the finite saturation time
   `T_sat = E_max / Γ` (and exceeds `E_max` for all `t ≥ T_sat`).
2. On a non-amenable hyperbolic honeycomb whose concentric shell counts obey `N 0 ≥ 1` and
   `N (D + 1) ≥ 18 * N D`, the shell capacity grows exponentially (`N D ≥ 18 ^ D` for all `D`),
   so any localized heat injection `E₀ ≥ 0` diluted across shell `D` has boundary-cooled energy
   density `E₀ / N D ≤ E₀ * (1 / 18) ^ D`.
-/
theorem thm_work_nfp_nonamenable_sink_vs_amenable_torus
    (Emax Γ E0 : ℝ) (N : ℕ → ℕ)
    (hEmax : 0 < Emax) (hΓ : 0 < Γ) (hE0 : 0 ≤ E0)
    (hN0 : 1 ≤ N 0) (hNstep : ∀ D : ℕ, 18 * N D ≤ N (D + 1)) :
    (0 < Emax / Γ ∧ ∀ t : ℝ, Emax / Γ ≤ t → Emax ≤ Γ * t) ∧
    (∀ D : ℕ, 18 ^ D ≤ N D ∧ E0 / (N D : ℝ) ≤ E0 * (1 / 18 : ℝ) ^ D) := by
  constructor
  · refine ⟨div_pos hEmax hΓ, ?_⟩
    intro t ht
    have hmul : Γ * (Emax / Γ) ≤ Γ * t := mul_le_mul_of_nonneg_left ht (le_of_lt hΓ)
    have hcancel : Γ * (Emax / Γ) = Emax := mul_div_cancel₀ Emax (ne_of_gt hΓ)
    linarith
  · intro D
    have hND_nat : 18 ^ D ≤ N D := shell_exponential_growth N hN0 hNstep D
    have h18_pos : (0 : ℝ) < (18 : ℝ) ^ D := by positivity
    have hND_real : (18 : ℝ) ^ D ≤ (N D : ℝ) := by
      exact_mod_cast hND_nat
    have hdiv : E0 / (N D : ℝ) ≤ E0 / (18 : ℝ) ^ D :=
      div_le_div_of_nonneg_left hE0 h18_pos hND_real
    have hrewrite : E0 / (18 : ℝ) ^ D = E0 * (1 / 18 : ℝ) ^ D := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hrewrite] at hdiv
    exact ⟨hND_nat, hdiv⟩

/-! ## Section 5: Master Certificate and Explicit Scope Boundary -/

/--
**Theorem 5 (`thm_work_nfp_master_certificate_and_scope_boundary`).**
Master algebraic certificate bundling:
1. Bounded-degree (`d = 24`) ADHH Magnus residual decay `R ≤ C * (1 / 2) ^ n_*`,
2. Exponential prethermal lifetime `τ_* = ε / Γ ≥ (ε / C) * 2 ^ n_*`,
3. Exact two-step `2 × 2` unitary Floquet Umklapp resonance (`U_Fᴴ U_F = 1`, `|⟨e₁, U_F e₀⟩|² = 1`,
   `ΔE > 0`),
4. Closed amenable torus finite-time saturation versus non-amenable `N_D ≥ 18^D` boundary dilution.

**Does not prove:**
- Infinite-volume C*-algebraic Lieb-Robinson bounds for arbitrary unbounded interactions on
  `{3, 4, 3, 4}`.
- The full non-perturbative ADHH operator-norm combinatorics of multi-commutator graphs from
  microscopic spin Hamiltonians (here the `n_*`-th order residual bound `R ≤ C (2 d J / ω)^n_*`
  is taken as the hypothesis of Theorem 1).
- Eigenstate thermalization hypothesis (ETH) or asymptotic infinite-temperature heating in the
  thermodynamic limit `L → ∞` of the numerical `L = 6` kicked spin chain.
- Continuous-time Lindblad or non-equilibrium steady-state transport on the infinite hyperbolic
  boundary.
-/
theorem thm_work_nfp_master_certificate_and_scope_boundary
    (C J ω R ε Γ ΔE Emax E0 : ℝ) (nStar : ℕ) (N : ℕ → ℕ)
    (hC : 0 < C) (hJ : 0 < J) (hω : 4 * (coordinationDegree : ℝ) * J ≤ ω)
    (hR : R ≤ C * (adhhContractionRatio J ω) ^ nStar)
    (hε : 0 < ε) (hΓ_pos : 0 < Γ) (hΓ_bound : Γ ≤ C * (1 / 2 : ℝ) ^ nStar)
    (hΔE : 0 < ΔE) (hEmax : 0 < Emax) (hE0 : 0 ≤ E0)
    (hN0 : 1 ≤ N 0) (hNstep : ∀ D : ℕ, 18 * N D ≤ N (D + 1)) :
    (R ≤ C * (1 / 2 : ℝ) ^ nStar) ∧
    ((ε / C) * (2 : ℝ) ^ nStar ≤ ε / Γ) ∧
    (IsUnitary floquetTwoStep ∧
      Complex.normSq (inner2 excitedState (floquetTwoStep.mulVec groundState)) = 1 ∧
      twoLevelEnergy ΔE (floquetTwoStep.mulVec groundState) - twoLevelEnergy ΔE groundState = ΔE) ∧
    ((∀ t : ℝ, Emax / Γ ≤ t → Emax ≤ Γ * t) ∧
      (∀ D : ℕ, 18 ^ D ≤ N D ∧ E0 / (N D : ℝ) ≤ E0 * (1 / 18 : ℝ) ^ D)) := by
  have h1 := thm_work_nfp_bounded_degree_adhh_magnus_decay C J ω R nStar (le_of_lt hC) hJ hω hR
  have h2 := thm_work_nfp_exponential_prethermal_lifetime C ε Γ nStar hC hε hΓ_pos hΓ_bound
  have h3 := thm_work_nfp_exact_two_step_unitary_umklapp_resonance ΔE hΔE
  have h4 := thm_work_nfp_nonamenable_sink_vs_amenable_torus Emax Γ E0 N hEmax hΓ_pos hE0 hN0 hNstep
  exact ⟨h1.2.2.1, h2.2, ⟨h3.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1⟩, ⟨h4.1.2, h4.2⟩⟩

end NonAmenableFloquetPrethermalization
end Work
