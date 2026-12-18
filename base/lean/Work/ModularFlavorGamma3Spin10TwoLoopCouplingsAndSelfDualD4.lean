module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.ConnesOrderOneUnrestrictedAndLorentzBoostGroup
public import Work.NonEuclideanSchlafliDataProcessingAndTwoLoopRGE

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Self-Dual `D₄` Coupling Obstruction, Tight `Spin(10) → G_PS → G_SM` RGE Window, `Γ₃ ≅ A₄` Modular Flavor Fixed Points, Cyclotomic `ℤ[ζ₇₂][1/6]` Plaquette Rigidity, and Commutative Anagram / Reversible Valence Decoupling

Scope: Four constructive pure-mathematics theorems proved without extra axioms or floating point:
1. `thm_d4_self_dual_villain_coupling_and_spin10_pati_salam_rge_window`:
   - Exact 4D Abelian Villain / Kramers-Wannier duality `β ↦ 1 / (4 π² β)` (electric-magnetic
     duality `α ↦ 1 / (4 α)`), its unique positive fixed point `β_sd = 1 / (2 π)` (`α_sd⁻¹ = 2`),
     exact involution for any rescaled coupling `c² / (4 π² β)`, and strict separation of both
     `α_sd⁻¹ = 2` and the `24`-coordination rescaled value `4 π (12 β_sd) = 24` from the physical
     GUT coupling band `(35, 45)` and `(40, 46)`;
   - Tight two-scale `Spin(10) → G_PS → G_SM` unification bounds over the full PDG electroweak box
     (`α_em⁻¹(M_Z) ∈ [127.9, 128.0]`, `sin²θ_W(M_Z) ∈ [0.2310, 0.2315]`, `α_s(M_Z) ∈ [0.117, 0.119]`):
     strict hierarchy `0 < t_PS < t_GUT`, Super-K proton-decay survival `t_GUT > 32`
     (`e^{t_GUT} > 7 × 10^{13}`), sub-Planckian cap `t_GUT < 38`, unified band `40 < α_GUT⁻¹ < 46`,
     quantitative 2-loop Machacek-Vaughn beta-rate bound `|δ_2loop| < 1 / 20`, and exact 1-loop QED
     running negative control separating `α_em⁻¹(0) ≈ 137.036` from `α_em⁻¹(M_Z) ≈ 127.95` by `> 9`
     units and from `α_GUT⁻¹` by `> 90` units.
2. `thm_gamma3_a4_modular_flavor_fixed_points_and_hierarchy_scaling`:
   - Explicit `3 × 3` unitary triplet representation `ρ_3(S), ρ_3(T)` of `Γ₃ ≅ A₄` over `ℂ` with
     `ρ_3(S)² = 1`, `ρ_3(T)³ = 1`, `(ρ_3(S) ρ_3(T))³ = 1`, and non-commutation `S T ≠ T S`;
   - Exact residual symmetries at the two elliptic fixed points `τ = i` and `τ = ω` (both lying
     inside `ℤ[ζ₇₂][1/6]`): full eigen-decomposition of `ρ_3(ST)` (`Y_ω = (1, -2ω, -2ω²)` with
     eigenvalue `1`, `(-2ω², 1, -2ω)` with eigenvalue `ω`, and Feruglio's weight-2 triplet
     `(1, ω, -(1/2) ω²)` with eigenvalue `ω²`) and of `ρ_3(S)` (`+1` eigenvector `(1, 1, 1)` and
     `-1` eigenspace `{v | v₀ + v₁ + v₂ = 0}` containing Feruglio's `(1, 1 - √3, -2 + √3)`);
   - Exact `A₄`-covariant symmetric Yukawa contraction `M_Yuk(Y)` and singlet-triplet combination
     `M_comb(c, Y)` satisfying `ρ_3(g)ᵀ M(ρ_3(g) Y) ρ_3(g) = M(Y)` for `g ∈ {S, T}`, exact cubic
     determinant identity `det(M_Yuk(Y)) = -2(y₀³ + y₁³ + y₂³ - 3 y₀ y₁ y₂)` vanishing at `τ = i`,
     and rigorous two-sided `1 : ε : ε²` eigenvalue hierarchy plus nonzero `O(ε)` `(1, 3)` mixing
     for `M_comb(1, (1, ε, ε²))` across all `ε ∈ (0, 1/10]`.
3. `thm_cyclotomic_z72_discrete_plaquette_coupling_rigidity_and_horizon_scaling`:
   - Countability, conjugation stability, and trace closure of `ℤ[ζ₇₂][1/6]` together with its
     `sde_6 ≤ k` denominator filtration;
   - Exact discrete Wilson plaquette action spectrum `1 - cos(2 π m / 72)` on `72`-th roots of
     unity: zero iff `m = 0`, exact minimum nonzero excitation gap `1 - cos(π / 36)` bracketed
     strictly by `1 / 300 < 1 - cos(π / 36) < 1 / 250`, proving bare `ℤ[ζ₇₂]` phases cannot vary
     continuously to zero coupling without increasing `sde_6`;
   - Exact integer exponential bounds `10^121 < 18^97 < 10^122` and `10^122 < 18^98 < 10^124`,
     plus uniqueness of `D ∈ {97, 98}` inside `(10^121, 10^124)` for holographic `{3,4,3,4}`
     `18^{-D}` dark-energy depth scaling.
4. `thm_commutative_monoid_anagram_invariance_and_reversible_valence_decoupling`:
   - Universal anagram-vs-hash biconditional: two lists `u, v : List Σ` have identical additive
     image under every commutative-monoid weight `w : Σ → M` iff `u.Perm v`, and whenever
     `¬ u.Perm v` an explicit `{0, 1}`-valued `ℕ` weight separates them;
   - Reversible finite-state `Contact → Feeling → Craving` decoupling theorem: two explicit
     bijective `C`-equivariant local controllers `U_reactive` and `U_equanimous` preserve identical
     contact states and identical `C`-odd feeling tone `vedana ∈ {-1, 0, +1}`, yet strictly diverge
     on future policy transitions for every nonzero feeling tone.

Does not prove:
- Dynamical derivation of `α_GUT⁻¹`, PDG electroweak inputs, fermion masses, mixing angles, or the
  bulk depth `D_* ∈ {97, 98}` from a non-Abelian lattice action or cosmological dynamics;
- Numerical integration of the coupled nonlinear 2-loop RGE ODEs, non-perturbative hadronic vacuum
  polarization, or analytic Dedekind eta / Eisenstein modular form constructions on the upper
  half-plane;
- Cryptographic collision resistance of non-commutative hashes, Solovay-Kitaev approximation rates
  in `ℤ[ζ₇₂][1/6]`, or biological/neuroscientific models of affective steering.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace ModularFlavorGamma3Spin10TwoLoopCouplingsAndSelfDualD4

open scoped Matrix BigOperators
open Work.ConnesOrderOneUnrestrictedAndLorentzBoostGroup (zeta72 ringZ72Inv6)
open Work.NonEuclideanSchlafliDataProcessingAndTwoLoopRGE
  (smBeta1 smBeta2 emInvCoupling sinSqWeinberg psScaleLog psUpperLog psUnifiedInvCoupling
    SatisfiesPatiSalamUnification thm_two_loop_sm_pati_salam_rge_unification_and_spectral_action_a4)

/-! ## Section 1: 4D Abelian Villain Self-Duality and Tight `Spin(10) → G_PS → G_SM` RGE Window -/

/-- Exact 4D Abelian Villain / Kramers-Wannier Fourier duality map `β ↦ 1 / (4 π² β)`. -/
def villainDual (β : ℝ) : ℝ :=
  1 / (4 * Real.pi ^ 2 * β)

/-- Rescaled 4D Villain duality map `β ↦ c² / (4 π² β)` for scale factor `c > 0`. -/
def villainDualRescaled (c β : ℝ) : ℝ :=
  c ^ 2 / (4 * Real.pi ^ 2 * β)

/-- Exact 4D electric-magnetic duality on `α = g² / (4 π)`: `α ↦ 1 / (4 α)`. -/
def emCouplingDual (α : ℝ) : ℝ :=
  1 / (4 * α)

/-- Exact 4D Abelian Villain self-dual coupling `β_sd = 1 / (2 π)`. -/
def betaSelfDual : ℝ :=
  1 / (2 * Real.pi)

/-- Inverse fine-structure coupling `α⁻¹ = 4 π β` associated with Villain coupling `β`. -/
def invCouplingOfBeta (β : ℝ) : ℝ :=
  4 * Real.pi * β

/-- GUT-normalized hypercharge inverse coupling `α₁⁻¹(M_Z) = (3/5)(1 - sin²θ_W) α_em⁻¹(M_Z)`. -/
def smAlpha1Inv (aEmInv sinSqW : ℝ) : ℝ :=
  (3 / 5 : ℝ) * (1 - sinSqW) * aEmInv

/-- Weak `SU(2)_L` inverse coupling `α₂⁻¹(M_Z) = sin²θ_W α_em⁻¹(M_Z)`. -/
def smAlpha2Inv (aEmInv sinSqW : ℝ) : ℝ :=
  sinSqW * aEmInv

/-- Strong `SU(3)_C` inverse coupling `α₃⁻¹(M_Z) = α_s(M_Z)⁻¹`. -/
def smAlpha3Inv (alphaS : ℝ) : ℝ :=
  alphaS⁻¹

/-- Total logarithmic hierarchy `t_GUT = ln(M_GUT / M_Z) = t_PS + ln(M_GUT / M_PS)`. -/
def psTotalGutLog (α₁ α₂ α₃ : ℝ) : ℝ :=
  psScaleLog α₁ α₂ α₃ + psUpperLog α₁ α₂ α₃

/-- Two-loop Machacek-Vaughn gauge running rate `∑_j B_{ij} α_j / (8 π²)` for gauge factor `i`. -/
def smTwoLoopRate (i : Fin 3) (a1 a2 a3 : ℝ) : ℝ :=
  ((smBeta2 i 0 : ℝ) * a1 + (smBeta2 i 1 : ℝ) * a2 + (smBeta2 i 2 : ℝ) * a3) /
    (8 * Real.pi ^ 2)

/-- Exact 1-loop QED charge-squared sum `∑ N_c Q_f²` over 3 charged leptons and 5 light quarks
    `(u, c, d, s, b)`. -/
def qedFiveFlavorChargeSqSum : ℚ :=
  3 * (1 : ℚ) ^ 2 + 3 * (2 * (2 / 3 : ℚ) ^ 2 + 3 * (-(1 / 3 : ℚ)) ^ 2)

/-- Leading-log 1-loop QED inverse coupling shift `(2 / (3 π)) * L` from a charge-weighted
    threshold logarithm sum `L`. -/
def qedOneLoopShift (logSum : ℝ) : ℝ :=
  (2 / (3 * Real.pi)) * logSum

private lemma villain_duality_properties :
    (∀ β : ℝ, β ≠ 0 → villainDual (villainDual β) = β) ∧
    (∀ c β : ℝ, c ≠ 0 → β ≠ 0 → villainDualRescaled c (villainDualRescaled c β) = β) ∧
    (∀ β : ℝ, 0 < β → (villainDual β = β ↔ β = betaSelfDual)) ∧
    (∀ c β : ℝ, 0 < c → 0 < β → (villainDualRescaled c β = β ↔ β = c * betaSelfDual)) ∧
    (∀ α : ℝ, α ≠ 0 → emCouplingDual (emCouplingDual α) = α) ∧
    (∀ α : ℝ, 0 < α → (emCouplingDual α = α ↔ α = 1 / 2)) ∧
    (∀ β : ℝ, β ≠ 0 →
      invCouplingOfBeta (villainDual β) = 4 / invCouplingOfBeta β) ∧
    invCouplingOfBeta betaSelfDual = 2 ∧
    invCouplingOfBeta ((24 / 2 : ℝ) * betaSelfDual) = 24 ∧
    invCouplingOfBeta betaSelfDual < 35 ∧
    invCouplingOfBeta ((24 / 2 : ℝ) * betaSelfDual) < 35 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h4pi2 : 4 * Real.pi ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    unfold villainDual
    field_simp [h4pi2, hβ]
  · intro c β hc hβ
    unfold villainDualRescaled
    field_simp [h4pi2, hc, hβ]
  · intro β hβ
    unfold villainDual betaSelfDual
    constructor
    · intro h
      have hsq : (2 * Real.pi * β) ^ 2 = 1 ^ 2 := by
        have h1 : 1 = 4 * Real.pi ^ 2 * β * β := by
          have := (div_eq_iff (by positivity : 4 * Real.pi ^ 2 * β ≠ 0)).mp h
          linarith
        linarith
      have hpos : 0 ≤ 2 * Real.pi * β := by positivity
      have hlin : 2 * Real.pi * β = 1 := by nlinarith
      field_simp [hpi]
      linarith
    · intro h
      rw [h]
      field_simp [hpi]
      ring
  · intro c β hc hβ
    unfold villainDualRescaled betaSelfDual
    constructor
    · intro h
      have hsq : (2 * Real.pi * β) ^ 2 = c ^ 2 := by
        have h1 : c ^ 2 = 4 * Real.pi ^ 2 * β * β := by
          have := (div_eq_iff (by positivity : 4 * Real.pi ^ 2 * β ≠ 0)).mp h
          linarith
        linarith
      have hpos : 0 ≤ 2 * Real.pi * β := by positivity
      have hlin : 2 * Real.pi * β = c := by nlinarith
      field_simp [hpi]
      linarith
    · intro h
      rw [h]
      field_simp [hpi, hc.ne']
      ring
  · intro α hα
    unfold emCouplingDual
    field_simp [hα]
  · intro α hα
    unfold emCouplingDual
    constructor
    · intro h
      have h1 : 1 = α * (4 * α) := (div_eq_iff (by positivity : 4 * α ≠ 0)).mp h
      nlinarith
    · intro h
      rw [h]
      norm_num
  · intro β hβ
    unfold invCouplingOfBeta villainDual
    field_simp [hpi, hβ]
  · unfold invCouplingOfBeta betaSelfDual
    field_simp [hpi]
    ring
  · unfold invCouplingOfBeta betaSelfDual
    field_simp [hpi]
    ring
  · unfold invCouplingOfBeta betaSelfDual
    have h2 : 4 * Real.pi * (1 / (2 * Real.pi)) = 2 := by field_simp [hpi]; ring
    linarith
  · unfold invCouplingOfBeta betaSelfDual
    have h24 : 4 * Real.pi * ((24 / 2 : ℝ) * (1 / (2 * Real.pi))) = 24 := by
      field_simp [hpi]; ring
    linarith

private lemma exp_32_gt_7e13 : (7 : ℝ) * 10 ^ 13 < Real.exp 32 := by
  have he : (2718281828 : ℝ) / 1000000000 < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hpow : ((2718281828 : ℝ) / 1000000000) ^ 32 < (Real.exp 1) ^ 32 :=
    pow_lt_pow_left₀ he (by positivity) (by norm_num)
  have hexp32 : (Real.exp 1) ^ 32 = Real.exp 32 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp32] at hpow
  have hnum : (7 : ℝ) * 10 ^ 13 < ((2718281828 : ℝ) / 1000000000) ^ 32 := by
    have h2 : (7389056 : ℝ) / 1000000 < ((2718281828 : ℝ) / 1000000000) ^ 2 := by norm_num
    have h4 : (5459814 : ℝ) / 100000 < ((7389056 : ℝ) / 1000000) ^ 2 := by norm_num
    have h8 : (298095 : ℝ) / 100 < ((5459814 : ℝ) / 100000) ^ 2 := by norm_num
    have h16 : (8886000 : ℝ) < ((298095 : ℝ) / 100) ^ 2 := by norm_num
    have h32 : (7 : ℝ) * 10 ^ 13 < (8886000 : ℝ) ^ 2 := by norm_num
    have s4 : (5459814 : ℝ) / 100000 < ((2718281828 : ℝ) / 1000000000) ^ 4 := by
      calc (5459814 : ℝ) / 100000 < ((7389056 : ℝ) / 1000000) ^ 2 := h4
        _ < (((2718281828 : ℝ) / 1000000000) ^ 2) ^ 2 :=
            pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
        _ = ((2718281828 : ℝ) / 1000000000) ^ 4 := by ring
    have s8 : (298095 : ℝ) / 100 < ((2718281828 : ℝ) / 1000000000) ^ 8 := by
      calc (298095 : ℝ) / 100 < ((5459814 : ℝ) / 100000) ^ 2 := h8
        _ < (((2718281828 : ℝ) / 1000000000) ^ 4) ^ 2 :=
            pow_lt_pow_left₀ s4 (by positivity) (by norm_num)
        _ = ((2718281828 : ℝ) / 1000000000) ^ 8 := by ring
    have s16 : (8886000 : ℝ) < ((2718281828 : ℝ) / 1000000000) ^ 16 := by
      calc (8886000 : ℝ) < ((298095 : ℝ) / 100) ^ 2 := h16
        _ < (((2718281828 : ℝ) / 1000000000) ^ 8) ^ 2 :=
            pow_lt_pow_left₀ s8 (by positivity) (by norm_num)
        _ = ((2718281828 : ℝ) / 1000000000) ^ 16 := by ring
    calc (7 : ℝ) * 10 ^ 13 < (8886000 : ℝ) ^ 2 := h32
      _ < (((2718281828 : ℝ) / 1000000000) ^ 16) ^ 2 :=
          pow_lt_pow_left₀ s16 (by positivity) (by norm_num)
      _ = ((2718281828 : ℝ) / 1000000000) ^ 32 := by ring
  exact lt_trans hnum hpow

private lemma pdg_box_pati_salam_window
    (aEmInv sinSqW alphaS : ℝ)
    (hEmLo : (1279 : ℝ) / 10 ≤ aEmInv) (hEmHi : aEmInv ≤ 128)
    (hSwLo : (2310 : ℝ) / 10000 ≤ sinSqW) (hSwHi : sinSqW ≤ (2315 : ℝ) / 10000)
    (hAsLo : (117 : ℝ) / 1000 ≤ alphaS) (hAsHi : alphaS ≤ (119 : ℝ) / 1000) :
    let α₁ := smAlpha1Inv aEmInv sinSqW
    let α₂ := smAlpha2Inv aEmInv sinSqW
    let α₃ := smAlpha3Inv alphaS
    emInvCoupling α₁ α₂ = aEmInv ∧
    sinSqWeinberg α₁ α₂ = sinSqW ∧
    SatisfiesPatiSalamUnification α₁ α₂ α₃
      (psScaleLog α₁ α₂ α₃) (psUpperLog α₁ α₂ α₃) (psUnifiedInvCoupling α₁ α₂ α₃) ∧
    0 < psScaleLog α₁ α₂ α₃ ∧
    psScaleLog α₁ α₂ α₃ < psTotalGutLog α₁ α₂ α₃ ∧
    32 < psTotalGutLog α₁ α₂ α₃ ∧
    psTotalGutLog α₁ α₂ α₃ < 38 ∧
    (7 : ℝ) * 10 ^ 13 < Real.exp (psTotalGutLog α₁ α₂ α₃) ∧
    40 < psUnifiedInvCoupling α₁ α₂ α₃ ∧
    psUnifiedInvCoupling α₁ α₂ α₃ < 46 := by
  intro α₁ α₂ α₃
  have hpiLo : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpiHi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hAsPos : 0 < alphaS := by linarith
  have hA3Lo : (1000 : ℝ) / 119 ≤ α₃ := by
    change (1000 : ℝ) / 119 ≤ alphaS⁻¹
    rw [le_inv_comm₀ (by positivity) hAsPos]
    linarith
  have hA3Hi : α₃ ≤ (1000 : ℝ) / 117 := by
    change alphaS⁻¹ ≤ (1000 : ℝ) / 117
    rw [inv_le_comm₀ hAsPos (by positivity)]
    linarith
  have hEmEq : emInvCoupling α₁ α₂ = aEmInv := by
    change (5 / 3 : ℝ) * ((3 / 5 : ℝ) * (1 - sinSqW) * aEmInv) + sinSqW * aEmInv = aEmInv
    ring
  have hSwEq : sinSqWeinberg α₁ α₂ = sinSqW := by
    unfold sinSqWeinberg
    rw [hEmEq]
    change sinSqW * aEmInv / aEmInv = sinSqW
    have hEmNe : aEmInv ≠ 0 := by linarith
    field_simp [hEmNe]
  have hSat : SatisfiesPatiSalamUnification α₁ α₂ α₃
      (psScaleLog α₁ α₂ α₃) (psUpperLog α₁ α₂ α₃) (psUnifiedInvCoupling α₁ α₂ α₃) :=
    (thm_two_loop_sm_pati_salam_rge_unification_and_spectral_action_a4.2.2.2.1 α₁ α₂ α₃).1
  have hNumPS : 35 * (α₁ - α₂) - 16 * (α₂ - α₃) = (21 - 72 * sinSqW) * aEmInv + 16 * α₃ := by
    dsimp only [α₁, α₂, smAlpha1Inv, smAlpha2Inv]
    ring
  have hNumPS_pos : 0 < 35 * (α₁ - α₂) - 16 * (α₂ - α₃) := by
    rw [hNumPS]
    have hcoeff : (4332 : ℝ) / 1000 ≤ 21 - 72 * sinSqW := by linarith
    nlinarith
  have hTPS_pos : 0 < psScaleLog α₁ α₂ α₃ := by
    unfold psScaleLog
    have hpiPos : 0 < Real.pi := Real.pi_pos
    positivity
  have hNumUp : 218 * (α₂ - α₃) - 115 * (α₁ - α₂) =
      (-69 + 402 * sinSqW) * aEmInv - 218 * α₃ := by
    dsimp only [α₁, α₂, smAlpha1Inv, smAlpha2Inv]
    ring
  have hNumUp_pos : 0 < 218 * (α₂ - α₃) - 115 * (α₁ - α₂) := by
    rw [hNumUp]
    have hcoeff : (23862 : ℝ) / 1000 ≤ -69 + 402 * sinSqW := by linarith
    have hprod : (23862 : ℝ) / 1000 * (1279 / 10) ≤ (-69 + 402 * sinSqW) * aEmInv := by
      nlinarith
    linarith
  have hUp_pos : 0 < psUpperLog α₁ α₂ α₃ := by
    unfold psUpperLog
    have hpiPos : 0 < Real.pi := Real.pi_pos
    positivity
  have hHier : psScaleLog α₁ α₂ α₃ < psTotalGutLog α₁ α₂ α₃ := by
    unfold psTotalGutLog
    linarith
  have hTotFormula : psTotalGutLog α₁ α₂ α₃ =
      2 * Real.pi * ((15 + 114 * sinSqW) * aEmInv - 154 * α₃) / 772 := by
    unfold psTotalGutLog psScaleLog psUpperLog
    dsimp only [α₁, α₂, smAlpha1Inv, smAlpha2Inv]
    ring
  have hTotNumLo : (3970 : ℝ) < (15 + 114 * sinSqW) * aEmInv - 154 * α₃ := by
    have hcoeff : (41334 : ℝ) / 1000 ≤ 15 + 114 * sinSqW := by linarith
    have hprod : (41334 : ℝ) / 1000 * (1279 / 10) ≤ (15 + 114 * sinSqW) * aEmInv := by
      nlinarith
    linarith
  have hTotNumHi : (15 + 114 * sinSqW) * aEmInv - 154 * α₃ < 4005 := by
    have hcoeff : 15 + 114 * sinSqW ≤ (41391 : ℝ) / 1000 := by linarith
    have hprod : (15 + 114 * sinSqW) * aEmInv ≤ (41391 : ℝ) / 1000 * 128 := by
      nlinarith
    linarith
  have hTotLo : 32 < psTotalGutLog α₁ α₂ α₃ := by
    rw [hTotFormula]
    nlinarith
  have hTotHi : psTotalGutLog α₁ α₂ α₃ < 38 := by
    rw [hTotFormula]
    nlinarith
  have hExpGut : (7 : ℝ) * 10 ^ 13 < Real.exp (psTotalGutLog α₁ α₂ α₃) :=
    lt_trans exp_32_gt_7e13 (Real.exp_lt_exp.mpr hTotLo)
  have hGutFormula : psUnifiedInvCoupling α₁ α₂ α₃ =
      ((177 + 3198 * sinSqW) * aEmInv - 1354 * α₃) / 2316 := by
    unfold psUnifiedInvCoupling
    dsimp only [α₁, α₂, smAlpha1Inv, smAlpha2Inv]
    ring
  have hGutLo : 40 < psUnifiedInvCoupling α₁ α₂ α₃ := by
    rw [hGutFormula]
    have hcoeff : (915738 : ℝ) / 1000 ≤ 177 + 3198 * sinSqW := by linarith
    have hprod : (915738 : ℝ) / 1000 * (1279 / 10) ≤ (177 + 3198 * sinSqW) * aEmInv := by
      nlinarith
    linarith
  have hGutHi : psUnifiedInvCoupling α₁ α₂ α₃ < 46 := by
    rw [hGutFormula]
    have hcoeff : 177 + 3198 * sinSqW ≤ (917337 : ℝ) / 1000 := by linarith
    have hprod : (177 + 3198 * sinSqW) * aEmInv ≤ (917337 : ℝ) / 1000 * 128 := by
      nlinarith
    linarith
  exact ⟨hEmEq, hSwEq, hSat, hTPS_pos, hHier, hTotLo, hTotHi, hExpGut, hGutLo, hGutHi⟩

private lemma sm_two_loop_rate_bound
    (a1 a2 a3 : ℝ)
    (h1Lo : 0 ≤ a1) (h1Hi : a1 ≤ 1 / 40)
    (h2Lo : 0 ≤ a2) (h2Hi : a2 ≤ 1 / 25)
    (h3Lo : 0 ≤ a3) (h3Hi : a3 ≤ 1 / 8) :
    ∀ i : Fin 3, |smTwoLoopRate i a1 a2 a3| < 1 / 20 := by
  have hpiLo : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have h8pi2Lo : (78 : ℝ) < 8 * Real.pi ^ 2 := by nlinarith
  have h8pi2Pos : 0 < 8 * Real.pi ^ 2 := by positivity
  intro i
  unfold smTwoLoopRate
  rw [abs_div, abs_of_pos h8pi2Pos, div_lt_iff₀ h8pi2Pos]
  fin_cases i
  · change |(smBeta2 0 0 : ℝ) * a1 + (smBeta2 0 1 : ℝ) * a2 + (smBeta2 0 2 : ℝ) * a3| <
      1 / 20 * (8 * Real.pi ^ 2)
    have hB00 : (smBeta2 0 0 : ℝ) = 199 / 50 := by norm_num [smBeta2]
    have hB01 : (smBeta2 0 1 : ℝ) = 27 / 10 := by norm_num [smBeta2]
    have hB02 : (smBeta2 0 2 : ℝ) = 44 / 5 := by norm_num [smBeta2]
    rw [hB00, hB01, hB02, abs_lt]
    constructor <;> linarith
  · change |(smBeta2 1 0 : ℝ) * a1 + (smBeta2 1 1 : ℝ) * a2 + (smBeta2 1 2 : ℝ) * a3| <
      1 / 20 * (8 * Real.pi ^ 2)
    have hB10 : (smBeta2 1 0 : ℝ) = 9 / 10 := by norm_num [smBeta2]
    have hB11 : (smBeta2 1 1 : ℝ) = 35 / 6 := by norm_num [smBeta2]
    have hB12 : (smBeta2 1 2 : ℝ) = 12 := by norm_num [smBeta2]
    rw [hB10, hB11, hB12, abs_lt]
    constructor <;> linarith
  · change |(smBeta2 2 0 : ℝ) * a1 + (smBeta2 2 1 : ℝ) * a2 + (smBeta2 2 2 : ℝ) * a3| <
      1 / 20 * (8 * Real.pi ^ 2)
    have hB20 : (smBeta2 2 0 : ℝ) = 11 / 10 := by norm_num [smBeta2]
    have hB21 : (smBeta2 2 1 : ℝ) = 9 / 2 := by norm_num [smBeta2]
    have hB22 : (smBeta2 2 2 : ℝ) = -26 := by norm_num [smBeta2]
    rw [hB20, hB21, hB22, abs_lt]
    constructor <;> linarith

private lemma qed_running_negative_control :
    qedFiveFlavorChargeSqSum = 20 / 3 ∧
    (∀ rE rMu rTau : ℝ,
      Real.exp 12 ≤ rE → Real.exp (67 / 10) ≤ rMu → Real.exp (39 / 10) ≤ rTau →
      (42 : ℝ) / 10 <
        qedOneLoopShift (Real.log rE + Real.log rMu + Real.log rTau - 5 / 2)) ∧
    (∀ logSum : ℝ, (43 : ℝ) ≤ logSum → 9 < qedOneLoopShift logSum) ∧
    (∀ aEmMZ aEm0 : ℝ,
      (1279 : ℝ) / 10 ≤ aEmMZ → aEmMZ ≤ 128 →
      (13703 : ℝ) / 100 ≤ aEm0 → aEm0 ≤ (13704 : ℝ) / 100 →
      9 < aEm0 - aEmMZ ∧ (3 : ℝ) / 100 ≤ aEm0 - 137) := by
  have hpiHi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hpiPos : 0 < Real.pi := Real.pi_pos
  refine ⟨by norm_num [qedFiveFlavorChargeSqSum], ?_, ?_, ?_⟩
  · intro rE rMu rTau hE hMu hTau
    have hlE : (12 : ℝ) ≤ Real.log rE := by
      rw [← Real.log_exp 12]
      exact Real.log_le_log (Real.exp_pos 12) hE
    have hlMu : (67 / 10 : ℝ) ≤ Real.log rMu := by
      rw [← Real.log_exp (67 / 10)]
      exact Real.log_le_log (Real.exp_pos (67 / 10)) hMu
    have hlTau : (39 / 10 : ℝ) ≤ Real.log rTau := by
      rw [← Real.log_exp (39 / 10)]
      exact Real.log_le_log (Real.exp_pos (39 / 10)) hTau
    unfold qedOneLoopShift
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 3 * Real.pi)]
    nlinarith
  · intro logSum hL
    unfold qedOneLoopShift
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 3 * Real.pi)]
    nlinarith
  · intro aEmMZ aEm0 _ hMZHi h0Lo _
    constructor <;> linarith

/-- **Headline Theorem 1 (4D Abelian Villain Self-Duality Obstruction and Tight Two-Scale
`Spin(10) → G_PS → G_SM` RGE Unification Window).**
1. Exact 4D Abelian Villain / Kramers-Wannier duality `β ↦ 1 / (4 π² β)` (and electric-magnetic
   duality `α ↦ 1 / (4 α)`) is an exact involution with unique positive fixed point
   `β_sd = 1 / (2 π)` giving `α_sd⁻¹ = 2`; even with `D₄` `24`-coordination rescaling
   `β_eff = (24 / 2) β_sd`, `4 π β_eff = 24 < 35`, strictly separated from the physical GUT band;
2. Across the entire PDG electroweak input box (`α_em⁻¹(M_Z) ∈ [127.9, 128.0]`,
   `sin²θ_W(M_Z) ∈ [0.2310, 0.2315]`, `α_s(M_Z) ∈ [0.117, 0.119]`), the unique two-scale
   `Spin(10) → G_PS → G_SM` solution satisfies `0 < t_PS < t_GUT`, Super-K proton-decay survival
   `32 < t_GUT < 38` (`e^{t_GUT} > 7 × 10^{13}`), and unified coupling band `40 < α_GUT⁻¹ < 46`;
3. Over the perturbative SM coupling box `0 ≤ α₁ ≤ 1/40, 0 ≤ α₂ ≤ 1/25, 0 ≤ α₃ ≤ 1/8`, the exact
   2-loop Machacek-Vaughn beta-rate satisfies `|δ_2loop(i)| < 1 / 20` for all three gauge factors;
4. Exact 1-loop QED running negative control (`∑_{3ℓ+5q} N_c Q_f² = 20 / 3`, pure-lepton shift
   `> 4.2`, total shift `> 9` for `L ≥ 43`, and `α_em⁻¹(0) - α_em⁻¹(M_Z) > 9` with
   `α_em⁻¹(0) - 137 ≥ 0.03`).

Does not prove:
- Dynamical derivation of `α_GUT⁻¹` or the PDG electroweak inputs from a non-Abelian lattice action;
- Numerical integration of the coupled nonlinear 2-loop RGE ODEs or non-perturbative hadronic
  vacuum polarization `Δα_had^{(5)}`;
- Proton lifetime bounds beyond the 1-loop scale hierarchy `M_GUT / M_Z > e^{32} > 7 × 10^{13}`. -/
theorem thm_d4_self_dual_villain_coupling_and_spin10_pati_salam_rge_window :
    ((∀ β : ℝ, β ≠ 0 → villainDual (villainDual β) = β) ∧
      (∀ c β : ℝ, c ≠ 0 → β ≠ 0 → villainDualRescaled c (villainDualRescaled c β) = β) ∧
      (∀ β : ℝ, 0 < β → (villainDual β = β ↔ β = betaSelfDual)) ∧
      (∀ c β : ℝ, 0 < c → 0 < β → (villainDualRescaled c β = β ↔ β = c * betaSelfDual)) ∧
      (∀ α : ℝ, α ≠ 0 → emCouplingDual (emCouplingDual α) = α) ∧
      (∀ α : ℝ, 0 < α → (emCouplingDual α = α ↔ α = 1 / 2)) ∧
      (∀ β : ℝ, β ≠ 0 → invCouplingOfBeta (villainDual β) = 4 / invCouplingOfBeta β) ∧
      invCouplingOfBeta betaSelfDual = 2 ∧
      invCouplingOfBeta ((24 / 2 : ℝ) * betaSelfDual) = 24 ∧
      invCouplingOfBeta betaSelfDual < 35 ∧
      invCouplingOfBeta ((24 / 2 : ℝ) * betaSelfDual) < 35) ∧
    (∀ aEmInv sinSqW alphaS : ℝ,
      (1279 : ℝ) / 10 ≤ aEmInv → aEmInv ≤ 128 →
      (2310 : ℝ) / 10000 ≤ sinSqW → sinSqW ≤ (2315 : ℝ) / 10000 →
      (117 : ℝ) / 1000 ≤ alphaS → alphaS ≤ (119 : ℝ) / 1000 →
      let α₁ := smAlpha1Inv aEmInv sinSqW
      let α₂ := smAlpha2Inv aEmInv sinSqW
      let α₃ := smAlpha3Inv alphaS
      emInvCoupling α₁ α₂ = aEmInv ∧
      sinSqWeinberg α₁ α₂ = sinSqW ∧
      SatisfiesPatiSalamUnification α₁ α₂ α₃
        (psScaleLog α₁ α₂ α₃) (psUpperLog α₁ α₂ α₃) (psUnifiedInvCoupling α₁ α₂ α₃) ∧
      0 < psScaleLog α₁ α₂ α₃ ∧
      psScaleLog α₁ α₂ α₃ < psTotalGutLog α₁ α₂ α₃ ∧
      32 < psTotalGutLog α₁ α₂ α₃ ∧
      psTotalGutLog α₁ α₂ α₃ < 38 ∧
      (7 : ℝ) * 10 ^ 13 < Real.exp (psTotalGutLog α₁ α₂ α₃) ∧
      40 < psUnifiedInvCoupling α₁ α₂ α₃ ∧
      psUnifiedInvCoupling α₁ α₂ α₃ < 46) ∧
    (∀ a1 a2 a3 : ℝ,
      0 ≤ a1 → a1 ≤ 1 / 40 →
      0 ≤ a2 → a2 ≤ 1 / 25 →
      0 ≤ a3 → a3 ≤ 1 / 8 →
      ∀ i : Fin 3, |smTwoLoopRate i a1 a2 a3| < 1 / 20) ∧
    (qedFiveFlavorChargeSqSum = 20 / 3 ∧
      (∀ rE rMu rTau : ℝ,
        Real.exp 12 ≤ rE → Real.exp (67 / 10) ≤ rMu → Real.exp (39 / 10) ≤ rTau →
        (42 : ℝ) / 10 <
          qedOneLoopShift (Real.log rE + Real.log rMu + Real.log rTau - 5 / 2)) ∧
      (∀ logSum : ℝ, (43 : ℝ) ≤ logSum → 9 < qedOneLoopShift logSum) ∧
      (∀ aEmMZ aEm0 : ℝ,
        (1279 : ℝ) / 10 ≤ aEmMZ → aEmMZ ≤ 128 →
        (13703 : ℝ) / 100 ≤ aEm0 → aEm0 ≤ (13704 : ℝ) / 100 →
        9 < aEm0 - aEmMZ ∧ (3 : ℝ) / 100 ≤ aEm0 - 137)) :=
  ⟨villain_duality_properties, pdg_box_pati_salam_window, sm_two_loop_rate_bound,
    qed_running_negative_control⟩

/-! ## Section 2: `Γ₃ ≅ A₄` Modular Flavor Fixed Points and `1 : ε : ε²` Hierarchy Scaling -/

/-- Primitive cube root of unity `ω = e^{2πi/3} ∈ ℂ`. -/
def omega3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Unitary triplet generator `ρ_3(T) = diag(1, ω, ω²)` of `Γ₃ ≅ A₄`. -/
def rho3T : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, omega3, omega3 ^ 2]

/-- Symmetric orthogonal unitary generator `ρ_3(S) = (1/3) [[-1, 2, 2], [2, -1, 2], [2, 2, -1]]`
    of `Γ₃ ≅ A₄`. -/
def rho3S : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 3 : ℂ) • !![(-1 : ℂ), 2, 2; 2, -1, 2; 2, 2, -1]

/-- Exact `ST`-fixed (`λ = 1`) triplet eigenvector `v_ω = (1, -2ω, -2ω²)`. -/
def fixedVecOmegaOne : Fin 3 → ℂ :=
  ![1, -2 * omega3, -2 * omega3 ^ 2]

/-- Exact `ST` eigenvector `(-2ω², 1, -2ω)` with eigenvalue `ω`. -/
def fixedVecOmegaTwo : Fin 3 → ℂ :=
  ![-2 * omega3 ^ 2, 1, -2 * omega3]

/-- Feruglio weight-2 modular triplet `Y(ω) ∝ (1, ω, -(1/2) ω²)` with `ρ_3(ST) Y(ω) = ω² Y(ω)`. -/
def feruglioTripletOmega : Fin 3 → ℂ :=
  ![1, omega3, -((1 : ℂ) / 2) * omega3 ^ 2]

/-- Exact `S`-fixed (`+1`) eigenvector `(1, 1, 1)`. -/
def fixedVecSPlus : Fin 3 → ℂ :=
  ![1, 1, 1]

/-- Feruglio weight-2 modular triplet `Y(i) ∝ (1, 1 - √3, -2 + √3)` with `ρ_3(S) Y(i) = -Y(i)`. -/
def feruglioTripletI : Fin 3 → ℂ :=
  ![1, 1 - (Real.sqrt 3 : ℂ), -2 + (Real.sqrt 3 : ℂ)]

/-- Canonical `A₄`-invariant symmetric `3 ⊗ 3 → 1` contraction matrix `[[1,0,0],[0,0,1],[0,1,0]]`. -/
def a4SingletMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- Canonical `A₄`-covariant symmetric `3 ⊗ 3 → 3_S` Yukawa contraction matrix `M_Yuk(Y)`. -/
def a4YukawaMat (Y : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2 * Y 0, -Y 2, -Y 1;
     -Y 2, 2 * Y 1, -Y 0;
     -Y 1, -Y 0, 2 * Y 2]

/-- Combined `A₄`-covariant symmetric Yukawa matrix `c • M_1 + M_Yuk(Y)`. -/
def a4CombinedYukawaMat (c : ℂ) (Y : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  c • a4SingletMat + a4YukawaMat Y

/-- Real specialization of `a4CombinedYukawaMat 1 ![1, ε, ε²]` for real perturbation `ε`. -/
def a4HierRealMat (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, -ε ^ 2, -ε;
     -ε ^ 2, 2 * ε, 0;
     -ε, 0, 2 * ε ^ 2]

private lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  unfold omega3
  rw [← Complex.exp_nat_mul]
  have harg : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma omega3_ne_one : omega3 ≠ 1 := by
  have hprim : IsPrimitiveRoot omega3 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  exact hprim.ne_one (by norm_num)

private lemma omega3_cyc : 1 + omega3 + omega3 ^ 2 = 0 := by
  have hfac : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = omega3 ^ 3 - 1 := by ring
  rw [omega3_pow_three, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega3_ne_one)

private lemma omega3_sq : omega3 ^ 2 = -1 - omega3 := by
  linear_combination omega3_cyc

private lemma omega3_pow_four : omega3 ^ 4 = omega3 := by
  linear_combination omega3 * omega3_pow_three

private lemma omega3_pow_six : omega3 ^ 6 = 1 := by
  linear_combination (omega3 ^ 3 + 1) * omega3_pow_three

private lemma star_omega3 : star omega3 = omega3 ^ 2 := by
  unfold omega3
  rw [Complex.star_def, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / 3) =
      -(2 * (Real.pi : ℂ) * Complex.I / 3) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, Complex.exp_neg]
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    Complex.exp (2 * Real.pi * Complex.I / 3) *
        Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2
        = omega3 ^ 3 := by unfold omega3; ring
    _ = 1 := omega3_pow_three

private lemma zeta72_pow_24_eq_omega3 : zeta72 ^ 24 = omega3 := by
  rw [Work.ConnesOrderOneUnrestrictedAndLorentzBoostGroup.zeta72, omega3, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma elliptic_fixed_points_in_ringZ72Inv6 :
    Complex.I ∈ ringZ72Inv6 ∧ omega3 ∈ ringZ72Inv6 := by
  have hz72 : zeta72 ∈ ringZ72Inv6 := Subring.subset_closure (by simp)
  have hI : Complex.I ∈ ringZ72Inv6 :=
    Work.ConnesOrderOneUnrestrictedAndLorentzBoostGroup.thm_cyclotomic_m72_exact_unification_and_m360_necessity.2.2.2.2.2.2.2.2.1.2.1
  have hω : omega3 ∈ ringZ72Inv6 := by
    rw [← zeta72_pow_24_eq_omega3]
    exact Subring.pow_mem _ hz72 24
  exact ⟨hI, hω⟩

private lemma rho3T_unitary : rho3Tᴴ * rho3T = 1 := by
  have h3 := omega3_pow_three
  have hst := star_omega3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho3T, Matrix.mul_apply, Fin.sum_univ_three, hst]
  · linear_combination h3
  · linear_combination (omega3 ^ 3 + 1) * h3

private lemma rho3S_unitary : rho3Sᴴ * rho3S = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho3S, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;> norm_num

private lemma rho3S_sq : rho3S ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho3S, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma rho3T_cube : rho3T ^ 3 = 1 := by
  have h3 := omega3_pow_three
  rw [pow_succ, pow_succ, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho3T, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination h3
  · linear_combination (omega3 ^ 3 + 1) * h3

private lemma rho3ST_sq_eq : (rho3S * rho3T) ^ 2 = rho3T ^ 2 * rho3S := by
  rw [sq, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [rho3S, rho3T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three];
     ring_nf;
     try rw [omega3_pow_four];
     try rw [omega3_pow_three];
     try rw [omega3_sq];
     ring)

private lemma rho3ST_cube : (rho3S * rho3T) ^ 3 = 1 := by
  calc
    (rho3S * rho3T) ^ 3 = (rho3S * rho3T) ^ 2 * (rho3S * rho3T) := by rw [pow_succ]
    _ = (rho3T ^ 2 * rho3S) * (rho3S * rho3T) := by rw [rho3ST_sq_eq]
    _ = rho3T ^ 2 * (rho3S * rho3S) * rho3T := by simp only [Matrix.mul_assoc]
    _ = rho3T ^ 2 * rho3S ^ 2 * rho3T := by rw [← sq rho3S]
    _ = rho3T ^ 2 * rho3T := by rw [rho3S_sq, Matrix.mul_one]
    _ = rho3T ^ 3 := by rw [← pow_succ]
    _ = 1 := rho3T_cube

private lemma rho3S_T_noncomm : rho3S * rho3T ≠ rho3T * rho3S := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) h
  simp [rho3S, rho3T, Matrix.mul_apply, Fin.sum_univ_three] at h01
  exact omega3_ne_one h01

private lemma rho3_fixed_point_eigenvectors :
    (rho3S * rho3T) *ᵥ fixedVecOmegaOne = fixedVecOmegaOne ∧
    (rho3S * rho3T) *ᵥ fixedVecOmegaTwo = omega3 • fixedVecOmegaTwo ∧
    (rho3S * rho3T) *ᵥ feruglioTripletOmega = (omega3 ^ 2) • feruglioTripletOmega ∧
    rho3S *ᵥ fixedVecSPlus = fixedVecSPlus ∧
    (∀ v : Fin 3 → ℂ, rho3S *ᵥ v = -v ↔ v 0 + v 1 + v 2 = 0) ∧
    (feruglioTripletI 0 + feruglioTripletI 1 + feruglioTripletI 2 = 0 ∧
      rho3S *ᵥ feruglioTripletI = -feruglioTripletI) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      (simp [rho3S, rho3T, fixedVecOmegaOne, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_three];
       ring_nf;
       try rw [omega3_pow_four];
       try rw [omega3_sq];
       ring)
  · ext i
    fin_cases i <;>
      (simp [rho3S, rho3T, fixedVecOmegaTwo, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_three];
       ring_nf;
       try rw [omega3_pow_three];
       try rw [omega3_sq];
       ring)
  · ext i
    fin_cases i <;>
      (simp [rho3S, rho3T, feruglioTripletOmega, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_three];
       ring_nf;
       try rw [omega3_pow_four];
       try rw [omega3_pow_three];
       try rw [omega3_sq];
       ring)
  · ext i
    fin_cases i <;>
      simp [rho3S, fixedVecSPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro v
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 3 → ℂ => f 0) h
      simp [rho3S, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
      linear_combination (3 / 2 : ℂ) * h0
    · intro hsum
      ext i
      fin_cases i <;>
        simp [rho3S, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        linear_combination (2 / 3 : ℂ) * hsum
  · have hsum : feruglioTripletI 0 + feruglioTripletI 1 + feruglioTripletI 2 = 0 := by
      simp [feruglioTripletI]; ring
    refine ⟨hsum, ?_⟩
    ext i
    fin_cases i <;>
      simp [rho3S, feruglioTripletI, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma a4_yukawa_covariance_and_det :
    (∀ Y : Fin 3 → ℂ, (a4YukawaMat Y)ᵀ = a4YukawaMat Y) ∧
    (∀ Y : Fin 3 → ℂ, rho3Sᵀ * a4YukawaMat (rho3S *ᵥ Y) * rho3S = a4YukawaMat Y) ∧
    (∀ Y : Fin 3 → ℂ, rho3Tᵀ * a4YukawaMat (rho3T *ᵥ Y) * rho3T = a4YukawaMat Y) ∧
    (∀ c : ℂ, ∀ Y : Fin 3 → ℂ,
      rho3Sᵀ * a4CombinedYukawaMat c (rho3S *ᵥ Y) * rho3S = a4CombinedYukawaMat c Y ∧
      rho3Tᵀ * a4CombinedYukawaMat c (rho3T *ᵥ Y) * rho3T = a4CombinedYukawaMat c Y) ∧
    (∀ Y : Fin 3 → ℂ,
      (a4YukawaMat Y).det = -2 * (Y 0 ^ 3 + Y 1 ^ 3 + Y 2 ^ 3 - 3 * Y 0 * Y 1 * Y 2)) ∧
    (∀ Y : Fin 3 → ℂ,
      a4YukawaMat Y *ᵥ ![Y 1 - Y 2, Y 2 - Y 0, Y 0 - Y 1] =
        (Y 0 + Y 1 + Y 2) • ![Y 1 - Y 2, Y 2 - Y 0, Y 0 - Y 1]) ∧
    (a4YukawaMat feruglioTripletI).det = 0 ∧
    (a4YukawaMat ![(1 : ℂ), 0, 0] *ᵥ ![1, 0, 0] = (2 : ℂ) • ![1, 0, 0] ∧
      a4YukawaMat ![(1 : ℂ), 0, 0] *ᵥ ![0, 1, 1] = (-1 : ℂ) • ![0, 1, 1] ∧
      a4YukawaMat ![(1 : ℂ), 0, 0] *ᵥ ![0, 1, -1] = (1 : ℂ) • ![0, 1, -1]) := by
  have hYukS : ∀ Y : Fin 3 → ℂ, rho3Sᵀ * a4YukawaMat (rho3S *ᵥ Y) * rho3S = a4YukawaMat Y := by
    intro Y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rho3S, a4YukawaMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring
  have hYukT : ∀ Y : Fin 3 → ℂ, rho3Tᵀ * a4YukawaMat (rho3T *ᵥ Y) * rho3T = a4YukawaMat Y := by
    intro Y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rho3T, a4YukawaMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      (ring_nf;
       try rw [omega3_pow_six];
       try rw [omega3_pow_three];
       ring)
  have hSingS : rho3Sᵀ * a4SingletMat * rho3S = a4SingletMat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rho3S, a4SingletMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hSingT : rho3Tᵀ * a4SingletMat * rho3T = a4SingletMat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rho3T, a4SingletMat, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination omega3_pow_three
    · linear_combination omega3_pow_three
  have hDet : ∀ Y : Fin 3 → ℂ,
      (a4YukawaMat Y).det = -2 * (Y 0 ^ 3 + Y 1 ^ 3 + Y 2 ^ 3 - 3 * Y 0 * Y 1 * Y 2) := by
    intro Y
    rw [Matrix.det_fin_three]
    simp [a4YukawaMat]
    ring
  refine ⟨?_, hYukS, hYukT, ?_, hDet, ?_, ?_, ?_⟩
  · intro Y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a4YukawaMat]
  · intro c Y
    unfold a4CombinedYukawaMat
    constructor
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hSingS, hYukS]
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hSingT, hYukT]
  · intro Y
    ext i
    fin_cases i <;>
      simp [a4YukawaMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · rw [hDet]
    have hsum : feruglioTripletI 0 + feruglioTripletI 1 + feruglioTripletI 2 = 0 := by
      simp [feruglioTripletI]; ring
    have hfac : feruglioTripletI 0 ^ 3 + feruglioTripletI 1 ^ 3 + feruglioTripletI 2 ^ 3 -
        3 * feruglioTripletI 0 * feruglioTripletI 1 * feruglioTripletI 2 =
        (feruglioTripletI 0 + feruglioTripletI 1 + feruglioTripletI 2) *
        (feruglioTripletI 0 ^ 2 + feruglioTripletI 1 ^ 2 + feruglioTripletI 2 ^ 2 -
          feruglioTripletI 0 * feruglioTripletI 1 - feruglioTripletI 1 * feruglioTripletI 2 -
          feruglioTripletI 2 * feruglioTripletI 0) := by ring
    rw [hfac, hsum, zero_mul, mul_zero]
  · refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [a4YukawaMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext i; fin_cases i <;> simp [a4YukawaMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext i; fin_cases i <;> simp [a4YukawaMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma a4_hier_charpoly_eq (ε x : ℝ) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - a4HierRealMat ε).det =
      x ^ 3 - (3 + 2 * ε + 2 * ε ^ 2) * x ^ 2 +
        (6 * ε + 5 * ε ^ 2 + 4 * ε ^ 3 - ε ^ 4) * x -
        (10 * ε ^ 3 - 2 * ε ^ 6) := by
  rw [Matrix.det_fin_three]
  simp [a4HierRealMat]
  ring

private lemma a4_hier_eigenvalue_scaling (ε : ℝ) (hεPos : 0 < ε) (hεHi : ε ≤ 1 / 10) :
    (a4HierRealMat ε)ᵀ = a4HierRealMat ε ∧
    (a4HierRealMat ε).det = 2 * ε ^ 3 * (5 - ε ^ 3) ∧
    a4HierRealMat ε 0 2 = -ε ∧
    a4HierRealMat ε 0 2 ≠ 0 ∧
    ∃ μ₁ μ₂ μ₃ : ℝ,
      (μ₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - a4HierRealMat ε).det = 0 ∧
      (μ₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - a4HierRealMat ε).det = 0 ∧
      (μ₃ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - a4HierRealMat ε).det = 0 ∧
      ε ^ 2 < μ₁ ∧ μ₁ < 2 * ε ^ 2 ∧
      ε < μ₂ ∧ μ₂ < 3 * ε ∧
      3 < μ₃ ∧ μ₃ < 4 ∧
      μ₁ < μ₂ ∧ μ₂ < μ₃ ∧
      ε / 4 < μ₂ / μ₃ ∧ μ₂ / μ₃ < ε ∧
      ε ^ 2 / 4 < μ₁ / μ₃ ∧ μ₁ / μ₃ < 2 / 3 * ε ^ 2 ∧
      ε / 3 < μ₁ / μ₂ ∧ μ₁ / μ₂ < 2 * ε := by
  let f : ℝ → ℝ := fun x => (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - a4HierRealMat ε).det
  have hf_eq : ∀ x : ℝ, f x =
      x ^ 3 - (3 + 2 * ε + 2 * ε ^ 2) * x ^ 2 +
        (6 * ε + 5 * ε ^ 2 + 4 * ε ^ 3 - ε ^ 4) * x -
        (10 * ε ^ 3 - 2 * ε ^ 6) := fun x => a4_hier_charpoly_eq ε x
  have hf_cont : Continuous f := by
    have hfun : f = fun x : ℝ =>
        x ^ 3 - (3 + 2 * ε + 2 * ε ^ 2) * x ^ 2 +
          (6 * ε + 5 * ε ^ 2 + 4 * ε ^ 3 - ε ^ 4) * x -
          (10 * ε ^ 3 - 2 * ε ^ 6) := funext hf_eq
    rw [hfun]
    fun_prop
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε3 : 0 < ε ^ 3 := by positivity
  have hε4 : 0 < ε ^ 4 := by positivity
  have hf_e2 : f (ε ^ 2) < 0 := by
    rw [hf_eq]
    have h1 : (ε ^ 2) ^ 3 - (3 + 2 * ε + 2 * ε ^ 2) * (ε ^ 2) ^ 2 +
        (6 * ε + 5 * ε ^ 2 + 4 * ε ^ 3 - ε ^ 4) * (ε ^ 2) - (10 * ε ^ 3 - 2 * ε ^ 6) =
        -(ε ^ 3 * (4 - 2 * ε - 2 * ε ^ 2)) := by ring
    rw [h1]
    have hpos : 0 < 4 - 2 * ε - 2 * ε ^ 2 := by nlinarith
    nlinarith
  have hf_2e2 : 0 < f (2 * ε ^ 2) := by
    rw [hf_eq]
    have h1 : (2 * ε ^ 2) ^ 3 - (3 + 2 * ε + 2 * ε ^ 2) * (2 * ε ^ 2) ^ 2 +
        (6 * ε + 5 * ε ^ 2 + 4 * ε ^ 3 - ε ^ 4) * (2 * ε ^ 2) - (10 * ε ^ 3 - 2 * ε ^ 6) =
        2 * ε ^ 3 * (1 - ε) := by ring
    rw [h1]
    nlinarith
  have hf_e : 0 < f ε := by
    rw [hf_eq]
    have h1 : ε ^ 3 - (3 + 2 * ε + 2 * ε ^ 2) * ε ^ 2 +
        (6 * ε + 5 * ε ^ 2 + 4 * ε ^ 3 - ε ^ 4) * ε - (10 * ε ^ 3 - 2 * ε ^ 6) =
        3 * ε ^ 2 * (1 - 2 * ε) + ε ^ 4 * (2 - ε) + 2 * ε ^ 6 := by ring
    rw [h1]
    have h1a : 0 < 3 * ε ^ 2 * (1 - 2 * ε) := by nlinarith
    have h1b : 0 < ε ^ 4 * (2 - ε) := by nlinarith
    have h1c : 0 < 2 * ε ^ 6 := by positivity
    linarith
  have hf_3e : f (3 * ε) < 0 := by
    rw [hf_eq]
    have h1 : (3 * ε) ^ 3 - (3 + 2 * ε + 2 * ε ^ 2) * (3 * ε) ^ 2 +
        (6 * ε + 5 * ε ^ 2 + 4 * ε ^ 3 - ε ^ 4) * (3 * ε) - (10 * ε ^ 3 - 2 * ε ^ 6) =
        -(ε ^ 2 * (9 - 14 * ε + 6 * ε ^ 2 + 3 * ε ^ 3 - 2 * ε ^ 4)) := by ring
    rw [h1]
    have h4le : 2 * ε ^ 4 ≤ 1 := by nlinarith
    have hpos : 0 < 9 - 14 * ε + 6 * ε ^ 2 + 3 * ε ^ 3 - 2 * ε ^ 4 := by nlinarith
    nlinarith
  have hf_3 : f 3 < 0 := by
    rw [hf_eq]
    have h1 : (3 : ℝ) ^ 3 - (3 + 2 * ε + 2 * ε ^ 2) * 3 ^ 2 +
        (6 * ε + 5 * ε ^ 2 + 4 * ε ^ 3 - ε ^ 4) * 3 - (10 * ε ^ 3 - 2 * ε ^ 6) =
        -(ε ^ 2 * (3 - 2 * ε) + ε ^ 4 * (3 - 2 * ε ^ 2)) := by ring
    rw [h1]
    have h1a : 0 < ε ^ 2 * (3 - 2 * ε) := by nlinarith
    have h1b : 0 < ε ^ 4 * (3 - 2 * ε ^ 2) := by nlinarith
    linarith
  have hf_4 : 0 < f 4 := by
    rw [hf_eq]
    have h1 : (4 : ℝ) ^ 3 - (3 + 2 * ε + 2 * ε ^ 2) * 4 ^ 2 +
        (6 * ε + 5 * ε ^ 2 + 4 * ε ^ 3 - ε ^ 4) * 4 - (10 * ε ^ 3 - 2 * ε ^ 6) =
        16 - 8 * ε - 12 * ε ^ 2 + 6 * ε ^ 3 - 4 * ε ^ 4 + 2 * ε ^ 6 := by ring
    rw [h1]
    have h4le : 4 * ε ^ 4 ≤ 1 := by nlinarith
    have h6pos : 0 < 2 * ε ^ 6 := by positivity
    nlinarith
  have hmem1 : (0 : ℝ) ∈ Set.Ioo (f (ε ^ 2)) (f (2 * ε ^ 2)) := ⟨hf_e2, hf_2e2⟩
  obtain ⟨μ₁, hμ₁_mem, hμ₁_zero⟩ :=
    intermediate_value_Ioo (show ε ^ 2 ≤ 2 * ε ^ 2 by nlinarith) hf_cont.continuousOn hmem1
  have hmem2 : (0 : ℝ) ∈ Set.Ioo (f (3 * ε)) (f ε) := ⟨hf_3e, hf_e⟩
  obtain ⟨μ₂, hμ₂_mem, hμ₂_zero⟩ :=
    intermediate_value_Ioo' (show ε ≤ 3 * ε by linarith) hf_cont.continuousOn hmem2
  have hmem3 : (0 : ℝ) ∈ Set.Ioo (f 3) (f 4) := ⟨hf_3, hf_4⟩
  obtain ⟨μ₃, hμ₃_mem, hμ₃_zero⟩ :=
    intermediate_value_Ioo (show (3 : ℝ) ≤ 4 by norm_num) hf_cont.continuousOn hmem3
  have hsymm : (a4HierRealMat ε)ᵀ = a4HierRealMat ε := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a4HierRealMat]
  have hdet : (a4HierRealMat ε).det = 2 * ε ^ 3 * (5 - ε ^ 3) := by
    rw [Matrix.det_fin_three]; simp [a4HierRealMat]; ring
  have h02 : a4HierRealMat ε 0 2 = -ε := by simp [a4HierRealMat]
  have h02ne : a4HierRealMat ε 0 2 ≠ 0 := by rw [h02]; linarith
  refine ⟨hsymm, hdet, h02, h02ne, μ₁, μ₂, μ₃, hμ₁_zero, hμ₂_zero, hμ₃_zero,
    hμ₁_mem.1, hμ₁_mem.2, hμ₂_mem.1, hμ₂_mem.2, hμ₃_mem.1, hμ₃_mem.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [hμ₁_mem.2, hμ₂_mem.1]
  · linarith [hμ₂_mem.2, hμ₃_mem.1]
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by linarith [hμ₃_mem.1])]
    nlinarith [hμ₂_mem.1, hμ₃_mem.2]
  · rw [div_lt_iff₀ (by linarith [hμ₃_mem.1])]
    nlinarith [hμ₂_mem.2, hμ₃_mem.1]
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by linarith [hμ₃_mem.1])]
    nlinarith [hμ₁_mem.1, hμ₃_mem.2]
  · rw [div_lt_iff₀ (by linarith [hμ₃_mem.1])]
    nlinarith [hμ₁_mem.2, hμ₃_mem.1]
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by linarith [hμ₂_mem.1])]
    nlinarith [hμ₁_mem.1, hμ₂_mem.2]
  · rw [div_lt_iff₀ (by linarith [hμ₂_mem.1])]
    nlinarith [hμ₁_mem.2, hμ₂_mem.1]

/-- **Headline Theorem 2 (`Γ₃ ≅ A₄` Modular Flavor Triplet Representation, Elliptic Fixed Points
in `ℤ[ζ₇₂][1/6]`, `A₄`-Covariant Yukawa Contraction, and `1 : ε : ε²` Mass Hierarchy Scaling).**
1. The explicit `3 × 3` matrices `rho3S, rho3T` are unitary (`Sᴴ S = Tᴴ T = 1`), satisfy the
   exact `Γ₃ ≅ A₄` presentation `S² = T³ = (S T)³ = 1`, and do not commute (`S T ≠ T S`);
2. Both elliptic fixed points `τ = i` and `τ = ω` lie in `ringZ72Inv6 = ℤ[ζ₇₂][1/6]`
   (`ζ₇₂^18 = i`, `ζ₇₂^24 = ω`), with exact `ρ_3(ST)` eigen-decomposition `(1, ω, ω²)` on
   `(fixedVecOmegaOne, fixedVecOmegaTwo, feruglioTripletOmega)` and exact `ρ_3(S)` eigenspaces
   `+1` (`(1, 1, 1)`) and `-1` (`{v | v₀ + v₁ + v₂ = 0}`, containing Feruglio's `Y(i)`);
3. Both `a4YukawaMat Y` and `a4CombinedYukawaMat c Y` are symmetric and `A₄`-covariant
   (`ρ_3(g)ᵀ M(ρ_3(g) Y) ρ_3(g) = M(Y)` for `g ∈ {S, T}`), with exact determinant
   `det(M_Yuk(Y)) = -2(y₀³ + y₁³ + y₂³ - 3 y₀ y₁ y₂)` vanishing identically at `Y(i)` and exact
   `(2, -1, 1)` eigen-splitting at the `T`-symmetric cusp `Y₀ = (1, 0, 0)`;
4. For every small modulus perturbation `ε ∈ (0, 1/10]`, the real symmetric `A₄`-covariant
   matrix `a4HierRealMat ε` has nonzero `O(ε)` `(1, 3)` mixing (`-ε ≠ 0`), exact determinant
   `2 ε³ (5 - ε³)`, and three strictly ordered real eigenvalues `μ₁ ∈ (ε², 2ε²)`, `μ₂ ∈ (ε, 3ε)`,
   `μ₃ ∈ (3, 4)` realizing exact two-sided `1 : ε : ε²` mass-ratio scaling.

Does not prove:
- Analytic construction of Dedekind eta / Eisenstein weight-2 modular forms `Y(τ)` on the upper
  half-plane `ℍ` or dynamical stabilization of the modulus `τ`;
- Numerical fits of the six quark masses, three lepton masses, neutrino splittings, or exact
  CKM/PMNS mixing angles to PDG measurements. -/
theorem thm_gamma3_a4_modular_flavor_fixed_points_and_hierarchy_scaling :
    (rho3Sᴴ * rho3S = 1 ∧ rho3Tᴴ * rho3T = 1 ∧
      rho3S ^ 2 = 1 ∧ rho3T ^ 3 = 1 ∧ (rho3S * rho3T) ^ 3 = 1 ∧
      rho3S * rho3T ≠ rho3T * rho3S) ∧
    (Complex.I ∈ ringZ72Inv6 ∧ omega3 ∈ ringZ72Inv6 ∧ zeta72 ^ 24 = omega3) ∧
    ((rho3S * rho3T) *ᵥ fixedVecOmegaOne = fixedVecOmegaOne ∧
      (rho3S * rho3T) *ᵥ fixedVecOmegaTwo = omega3 • fixedVecOmegaTwo ∧
      (rho3S * rho3T) *ᵥ feruglioTripletOmega = (omega3 ^ 2) • feruglioTripletOmega ∧
      rho3S *ᵥ fixedVecSPlus = fixedVecSPlus ∧
      (∀ v : Fin 3 → ℂ, rho3S *ᵥ v = -v ↔ v 0 + v 1 + v 2 = 0) ∧
      (feruglioTripletI 0 + feruglioTripletI 1 + feruglioTripletI 2 = 0 ∧
        rho3S *ᵥ feruglioTripletI = -feruglioTripletI)) ∧
    ((∀ Y : Fin 3 → ℂ, (a4YukawaMat Y)ᵀ = a4YukawaMat Y) ∧
      (∀ Y : Fin 3 → ℂ, rho3Sᵀ * a4YukawaMat (rho3S *ᵥ Y) * rho3S = a4YukawaMat Y) ∧
      (∀ Y : Fin 3 → ℂ, rho3Tᵀ * a4YukawaMat (rho3T *ᵥ Y) * rho3T = a4YukawaMat Y) ∧
      (∀ c : ℂ, ∀ Y : Fin 3 → ℂ,
        rho3Sᵀ * a4CombinedYukawaMat c (rho3S *ᵥ Y) * rho3S = a4CombinedYukawaMat c Y ∧
        rho3Tᵀ * a4CombinedYukawaMat c (rho3T *ᵥ Y) * rho3T = a4CombinedYukawaMat c Y) ∧
      (∀ Y : Fin 3 → ℂ,
        (a4YukawaMat Y).det = -2 * (Y 0 ^ 3 + Y 1 ^ 3 + Y 2 ^ 3 - 3 * Y 0 * Y 1 * Y 2)) ∧
      (∀ Y : Fin 3 → ℂ,
        a4YukawaMat Y *ᵥ ![Y 1 - Y 2, Y 2 - Y 0, Y 0 - Y 1] =
          (Y 0 + Y 1 + Y 2) • ![Y 1 - Y 2, Y 2 - Y 0, Y 0 - Y 1]) ∧
      (a4YukawaMat feruglioTripletI).det = 0 ∧
      (a4YukawaMat ![(1 : ℂ), 0, 0] *ᵥ ![1, 0, 0] = (2 : ℂ) • ![1, 0, 0] ∧
        a4YukawaMat ![(1 : ℂ), 0, 0] *ᵥ ![0, 1, 1] = (-1 : ℂ) • ![0, 1, 1] ∧
        a4YukawaMat ![(1 : ℂ), 0, 0] *ᵥ ![0, 1, -1] = (1 : ℂ) • ![0, 1, -1])) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 →
      (a4HierRealMat ε)ᵀ = a4HierRealMat ε ∧
      (a4HierRealMat ε).det = 2 * ε ^ 3 * (5 - ε ^ 3) ∧
      a4HierRealMat ε 0 2 = -ε ∧
      a4HierRealMat ε 0 2 ≠ 0 ∧
      ∃ μ₁ μ₂ μ₃ : ℝ,
        (μ₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - a4HierRealMat ε).det = 0 ∧
        (μ₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - a4HierRealMat ε).det = 0 ∧
        (μ₃ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - a4HierRealMat ε).det = 0 ∧
        ε ^ 2 < μ₁ ∧ μ₁ < 2 * ε ^ 2 ∧
        ε < μ₂ ∧ μ₂ < 3 * ε ∧
        3 < μ₃ ∧ μ₃ < 4 ∧
        μ₁ < μ₂ ∧ μ₂ < μ₃ ∧
        ε / 4 < μ₂ / μ₃ ∧ μ₂ / μ₃ < ε ∧
        ε ^ 2 / 4 < μ₁ / μ₃ ∧ μ₁ / μ₃ < 2 / 3 * ε ^ 2 ∧
        ε / 3 < μ₁ / μ₂ ∧ μ₁ / μ₂ < 2 * ε) :=
  ⟨⟨rho3S_unitary, rho3T_unitary, rho3S_sq, rho3T_cube, rho3ST_cube, rho3S_T_noncomm⟩,
    ⟨elliptic_fixed_points_in_ringZ72Inv6.1, elliptic_fixed_points_in_ringZ72Inv6.2,
      zeta72_pow_24_eq_omega3⟩,
    rho3_fixed_point_eigenvectors,
    a4_yukawa_covariance_and_det,
    a4_hier_eigenvalue_scaling⟩

/-! ## Section 3: Cyclotomic `ℤ[ζ₇₂][1/6]` Plaquette Rigidity and `{3,4,3,4}` `18^{-D}` Depth Lock -/

/-- Exact `sde_6 ≤ k` denominator-bounded subset of `ℤ[ζ₇₂][1/6]`. -/
def ringZ72BoundedSde (k : ℕ) : Set ℂ :=
  {z | ∃ ts : List (ℤ × ℕ),
    z = (ts.map (fun p => (p.1 : ℂ) * zeta72 ^ p.2)).sum / (6 : ℂ) ^ k}

/-- Discrete Wilson plaquette action `1 - cos(2 π m / 72)` on `72`-th roots of unity. -/
def wilsonAction72 (m : Fin 72) : ℝ :=
  1 - Real.cos (2 * Real.pi * (m.val : ℝ) / 72)

private lemma eval_term_list_append (ts₁ ts₂ : List (ℤ × ℕ)) :
    ((ts₁ ++ ts₂).map (fun p => (p.1 : ℂ) * zeta72 ^ p.2)).sum =
      (ts₁.map (fun p => (p.1 : ℂ) * zeta72 ^ p.2)).sum +
      (ts₂.map (fun p => (p.1 : ℂ) * zeta72 ^ p.2)).sum := by
  rw [List.map_append, List.sum_append]

private lemma eval_term_list_scale (c : ℤ) (ts : List (ℤ × ℕ)) :
    ((ts.map (fun p => (c * p.1, p.2))).map (fun p => (p.1 : ℂ) * zeta72 ^ p.2)).sum =
      (c : ℂ) * (ts.map (fun p => (p.1 : ℂ) * zeta72 ^ p.2)).sum := by
  induction ts with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_mul, ih]
    ring

private lemma eval_term_list_shift_mul (p : ℤ × ℕ) (ts : List (ℤ × ℕ)) :
    ((ts.map (fun q => (p.1 * q.1, p.2 + q.2))).map (fun r => (r.1 : ℂ) * zeta72 ^ r.2)).sum =
      ((p.1 : ℂ) * zeta72 ^ p.2) * (ts.map (fun q => (q.1 : ℂ) * zeta72 ^ q.2)).sum := by
  induction ts with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_mul, pow_add, ih]
    ring

private lemma eval_term_list_flatMap (ts₁ ts₂ : List (ℤ × ℕ)) :
    ((ts₁.flatMap (fun p => ts₂.map (fun q => (p.1 * q.1, p.2 + q.2)))).map
        (fun r => (r.1 : ℂ) * zeta72 ^ r.2)).sum =
      (ts₁.map (fun p => (p.1 : ℂ) * zeta72 ^ p.2)).sum *
      (ts₂.map (fun q => (q.1 : ℂ) * zeta72 ^ q.2)).sum := by
  induction ts₁ with
  | nil => simp
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, eval_term_list_append,
      eval_term_list_shift_mul, ih]
    ring

private lemma ringZ72Inv6_eq_iUnion_sde :
    (ringZ72Inv6 : Set ℂ) = ⋃ k : ℕ, ringZ72BoundedSde k := by
  ext z
  simp only [SetLike.mem_coe, Set.mem_iUnion, ringZ72BoundedSde, Set.mem_ofPred_eq]
  constructor
  · intro hz
    refine Subring.closure_induction
      (p := fun w _ => ∃ k : ℕ, ∃ ts : List (ℤ × ℕ),
        w = (ts.map (fun p => (p.1 : ℂ) * zeta72 ^ p.2)).sum / (6 : ℂ) ^ k)
      ?_ ?_ ?_ ?_ ?_ ?_ hz
    · intro x hx
      rcases hx with rfl | rfl
      · exact ⟨0, [(1, 1)], by simp⟩
      · exact ⟨1, [(1, 0)], by simp⟩
    · exact ⟨0, [], by simp⟩
    · exact ⟨0, [(1, 0)], by simp⟩
    · rintro x y _ _ ⟨k₁, ts₁, rfl⟩ ⟨k₂, ts₂, rfl⟩
      refine ⟨k₁ + k₂,
        ts₁.map (fun p => ((6 : ℤ) ^ k₂ * p.1, p.2)) ++
        ts₂.map (fun p => ((6 : ℤ) ^ k₁ * p.1, p.2)), ?_⟩
      rw [eval_term_list_append, eval_term_list_scale, eval_term_list_scale]
      have h61 : (6 : ℂ) ^ k₁ ≠ 0 := pow_ne_zero k₁ (by norm_num)
      have h62 : (6 : ℂ) ^ k₂ ≠ 0 := pow_ne_zero k₂ (by norm_num)
      push_cast
      rw [pow_add]
      field_simp [h61, h62]
    · rintro x _ ⟨k, ts, rfl⟩
      refine ⟨k, ts.map (fun p => ((-1 : ℤ) * p.1, p.2)), ?_⟩
      rw [eval_term_list_scale]
      push_cast
      ring
    · rintro x y _ _ ⟨k₁, ts₁, rfl⟩ ⟨k₂, ts₂, rfl⟩
      refine ⟨k₁ + k₂, ts₁.flatMap (fun p => ts₂.map (fun q => (p.1 * q.1, p.2 + q.2))), ?_⟩
      rw [eval_term_list_flatMap, pow_add]
      ring
  · rintro ⟨k, ts, rfl⟩
    have hz72 : zeta72 ∈ ringZ72Inv6 := Subring.subset_closure (by simp)
    have h6inv : (6 : ℂ)⁻¹ ∈ ringZ72Inv6 := Subring.subset_closure (by simp)
    have hsum : (ts.map (fun p => (p.1 : ℂ) * zeta72 ^ p.2)).sum ∈ ringZ72Inv6 := by
      induction ts with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Subring.add_mem _
          (Subring.mul_mem _ (intCast_mem ringZ72Inv6 p.1)
            (Subring.pow_mem _ hz72 p.2)) ih
    rw [div_eq_mul_inv, ← inv_pow]
    exact Subring.mul_mem _ hsum (Subring.pow_mem _ h6inv k)

private lemma ringZ72Inv6_countable : Set.Countable (ringZ72Inv6 : Set ℂ) := by
  rw [ringZ72Inv6_eq_iUnion_sde]
  refine Set.countable_iUnion (fun k => ?_)
  let g : List (ℤ × ℕ) → ℂ :=
    fun ts => (ts.map (fun p => (p.1 : ℂ) * zeta72 ^ p.2)).sum / (6 : ℂ) ^ k
  have hsub : ringZ72BoundedSde k ⊆ Set.range g := by
    rintro z ⟨ts, rfl⟩
    exact ⟨ts, rfl⟩
  exact (Set.countable_range g).mono hsub

private lemma star_zeta72 : star zeta72 = zeta72 ^ 71 := by
  have hprim : IsPrimitiveRoot zeta72 72 := Complex.isPrimitiveRoot_exp 72 (by norm_num)
  have h72 : zeta72 ^ 72 = 1 := hprim.pow_eq_one
  rw [Work.ConnesOrderOneUnrestrictedAndLorentzBoostGroup.zeta72, Complex.star_def,
    ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / 72) =
      -(2 * (Real.pi : ℂ) * Complex.I / 72) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, Complex.exp_neg]
  change zeta72⁻¹ = zeta72 ^ 71
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    zeta72 * zeta72 ^ 71 = zeta72 ^ 72 := by ring
    _ = 1 := h72

private lemma ringZ72Inv6_star_and_re_closed :
    (∀ z ∈ ringZ72Inv6, star z ∈ ringZ72Inv6) ∧
    (∀ z ∈ ringZ72Inv6, ((z.re : ℝ) : ℂ) ∈ ringZ72Inv6) ∧
    (∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ),
      (∀ i j : Fin d, U i j ∈ ringZ72Inv6) →
      Matrix.trace U ∈ ringZ72Inv6 ∧ (((Matrix.trace U).re : ℝ) : ℂ) ∈ ringZ72Inv6) := by
  have hz72 : zeta72 ∈ ringZ72Inv6 := Subring.subset_closure (by simp)
  have h6inv : (6 : ℂ)⁻¹ ∈ ringZ72Inv6 := Subring.subset_closure (by simp)
  have hstar : ∀ z ∈ ringZ72Inv6, star z ∈ ringZ72Inv6 := by
    intro z hz
    refine Subring.closure_induction (p := fun w _ => star w ∈ ringZ72Inv6)
      ?_ ?_ ?_ ?_ ?_ ?_ hz
    · intro x hx
      rcases hx with rfl | rfl
      · rw [star_zeta72]
        exact Subring.pow_mem _ hz72 71
      · have hs6 : star ((6 : ℂ)⁻¹) = (6 : ℂ)⁻¹ := by
          rw [Complex.star_def, map_inv₀, map_ofNat]
        rw [hs6]
        exact h6inv
    · simp
    · simp
    · intro x y _ _ hx hy
      rw [star_add]
      exact Subring.add_mem _ hx hy
    · intro x _ hx
      rw [star_neg]
      exact Subring.neg_mem _ hx
    · intro x y _ _ hx hy
      rw [star_mul, mul_comm]
      exact Subring.mul_mem _ hx hy
  have hre : ∀ z ∈ ringZ72Inv6, ((z.re : ℝ) : ℂ) ∈ ringZ72Inv6 := by
    intro z hz
    have h2inv : (2 : ℂ)⁻¹ ∈ ringZ72Inv6 := by
      have h3 : (3 : ℂ) ∈ ringZ72Inv6 := natCast_mem ringZ72Inv6 3
      have heq : (3 : ℂ) * (6 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
      rw [← heq]
      exact Subring.mul_mem _ h3 h6inv
    have hform : ((z.re : ℝ) : ℂ) = (z + star z) * (2 : ℂ)⁻¹ := by
      rw [Complex.star_def, Complex.add_conj]
      push_cast
      ring
    rw [hform]
    exact Subring.mul_mem _ (Subring.add_mem _ hz (hstar z hz)) h2inv
  refine ⟨hstar, hre, fun d U hU => ?_⟩
  have htr : Matrix.trace U ∈ ringZ72Inv6 := by
    unfold Matrix.trace Matrix.diag
    exact Subring.sum_mem ringZ72Inv6 (fun i _ => hU i i)
  exact ⟨htr, hre _ htr⟩

private lemma zeta72_pow_re_eq_cos (m : ℕ) :
    (zeta72 ^ m).re = Real.cos (2 * Real.pi * (m : ℝ) / 72) := by
  rw [Work.ConnesOrderOneUnrestrictedAndLorentzBoostGroup.zeta72, ← Complex.exp_nat_mul]
  have harg : ((m : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 72) =
      ((2 * Real.pi * (m : ℝ) / 72 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma wilsonAction72_gap_bounds :
    (∀ m : Fin 72,
      wilsonAction72 m = 1 - (zeta72 ^ m.val).re ∧
      0 ≤ wilsonAction72 m ∧ wilsonAction72 m ≤ 2) ∧
    (∀ m : Fin 72, wilsonAction72 m = 0 ↔ m = 0) ∧
    (∀ m : Fin 72, m ≠ 0 → 1 - Real.cos (Real.pi / 36) ≤ wilsonAction72 m) ∧
    wilsonAction72 ⟨1, by decide⟩ = 1 - Real.cos (Real.pi / 36) ∧
    (1 : ℝ) / 300 < 1 - Real.cos (Real.pi / 36) ∧
    1 - Real.cos (Real.pi / 36) < 1 / 250 ∧
    (∀ m : Fin 72, wilsonAction72 m ∉ Set.Ioc (0 : ℝ) (1 / 300)) := by
  have hpiLo : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpiHi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have hhalf : 1 - Real.cos (Real.pi / 36) = 2 * (Real.sin (Real.pi / 72)) ^ 2 := by
    have hcos2 := Real.cos_two_mul' (Real.pi / 72)
    have h2 : 2 * (Real.pi / 72) = Real.pi / 36 := by ring
    rw [h2] at hcos2
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi / 72)
    linarith
  have hxPos : 0 < Real.pi / 72 := by positivity
  have hgapLo : (1 : ℝ) / 300 < 1 - Real.cos (Real.pi / 36) := by
    rw [hhalf]
    have hsinGt := Real.sin_gt_sub_cube hxPos
    have hlb : (43 / 1000 : ℝ) < Real.pi / 72 - (Real.pi / 72) ^ 3 / 6 := by
      have hxLo : (4363 / 100000 : ℝ) < Real.pi / 72 := by linarith
      have hxHi : Real.pi / 72 < (4364 / 100000 : ℝ) := by linarith
      have hcube : (Real.pi / 72) ^ 3 < (4364 / 100000 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hxHi (by positivity) (by norm_num)
      linarith
    have hsin : (43 / 1000 : ℝ) < Real.sin (Real.pi / 72) := lt_trans hlb hsinGt
    have hsq : ((43 / 1000 : ℝ) ^ 2) < (Real.sin (Real.pi / 72)) ^ 2 :=
      pow_lt_pow_left₀ hsin (by positivity) (by norm_num)
    linarith
  have hgapHi : 1 - Real.cos (Real.pi / 36) < 1 / 250 := by
    rw [hhalf]
    have hsinLt : Real.sin (Real.pi / 72) < Real.pi / 72 := Real.sin_lt hxPos
    have hsinNonneg : 0 ≤ Real.sin (Real.pi / 72) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have hsq : (Real.sin (Real.pi / 72)) ^ 2 < (Real.pi / 72) ^ 2 :=
      pow_lt_pow_left₀ hsinLt hsinNonneg (by norm_num)
    have hpiSq : (Real.pi / 72) ^ 2 < ((31416 : ℝ) / 10000 / 72) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    linarith
  have hgapMin : ∀ m : Fin 72, m ≠ 0 → 1 - Real.cos (Real.pi / 36) ≤ wilsonAction72 m := by
    intro m hm
    unfold wilsonAction72
    have hmPos : 1 ≤ m.val := by
      by_contra h
      apply hm
      exact Fin.ext (by omega)
    have hmLt : m.val < 72 := m.isLt
    by_cases hle : m.val ≤ 36
    · have h1 : Real.pi / 36 ≤ 2 * Real.pi * (m.val : ℝ) / 72 := by
        have hmR : (1 : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast hmPos
        nlinarith
      have h2 : 2 * Real.pi * (m.val : ℝ) / 72 ≤ Real.pi := by
        have hmR : (m.val : ℝ) ≤ 36 := by exact_mod_cast hle
        nlinarith
      have hcos : Real.cos (2 * Real.pi * (m.val : ℝ) / 72) ≤ Real.cos (Real.pi / 36) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by linarith⟩
          ⟨by positivity, h2⟩
          h1
      linarith
    · have hkPos : 1 ≤ 72 - m.val := by omega
      have hkLe : 72 - m.val ≤ 36 := by omega
      have hsymm : Real.cos (2 * Real.pi * (m.val : ℝ) / 72) =
          Real.cos (2 * Real.pi * ((72 - m.val : ℕ) : ℝ) / 72) := by
        have hcast : ((72 - m.val : ℕ) : ℝ) = 72 - (m.val : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          norm_num
        rw [hcast]
        have harg : 2 * Real.pi * (72 - (m.val : ℝ)) / 72 =
            2 * Real.pi - 2 * Real.pi * (m.val : ℝ) / 72 := by ring
        rw [harg, Real.cos_two_pi_sub]
      rw [hsymm]
      have h1 : Real.pi / 36 ≤ 2 * Real.pi * ((72 - m.val : ℕ) : ℝ) / 72 := by
        have hkR : (1 : ℝ) ≤ ((72 - m.val : ℕ) : ℝ) := by exact_mod_cast hkPos
        nlinarith
      have h2 : 2 * Real.pi * ((72 - m.val : ℕ) : ℝ) / 72 ≤ Real.pi := by
        have hkR : ((72 - m.val : ℕ) : ℝ) ≤ 36 := by exact_mod_cast hkLe
        nlinarith
      have hcos : Real.cos (2 * Real.pi * ((72 - m.val : ℕ) : ℝ) / 72) ≤
          Real.cos (Real.pi / 36) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by linarith⟩
          ⟨by positivity, h2⟩
          h1
      linarith
  have hval1 : wilsonAction72 ⟨1, by decide⟩ = 1 - Real.cos (Real.pi / 36) := by
    unfold wilsonAction72
    congr 2
    push_cast
    ring
  refine ⟨?_, ?_, hgapMin, hval1, hgapLo, hgapHi, ?_⟩
  · intro m
    refine ⟨?_, ?_, ?_⟩
    · unfold wilsonAction72
      rw [zeta72_pow_re_eq_cos]
    · unfold wilsonAction72
      linarith [Real.cos_le_one (2 * Real.pi * (m.val : ℝ) / 72)]
    · unfold wilsonAction72
      linarith [Real.neg_one_le_cos (2 * Real.pi * (m.val : ℝ) / 72)]
  · intro m
    constructor
    · intro hz
      by_contra hne
      have hge := hgapMin m hne
      linarith
    · intro hm0
      rw [hm0]
      unfold wilsonAction72
      simp
  · intro m ⟨hpos, hle⟩
    have hne : m ≠ 0 := by
      intro h0
      rw [h0] at hpos
      unfold wilsonAction72 at hpos
      simp at hpos
    have hge := hgapMin m hne
    linarith

private lemma horizon_base18_depth_lock :
    10 ^ 121 < 18 ^ 97 ∧
    18 ^ 97 < 10 ^ 122 ∧
    10 ^ 122 < 18 ^ 98 ∧
    18 ^ 98 < 10 ^ 124 ∧
    (∀ D : ℕ, 10 ^ 121 < 18 ^ D ∧ 18 ^ D < 10 ^ 124 ↔ D = 97 ∨ D = 98) ∧
    ((10 : ℝ) ^ (-122 : ℤ) < ((18 : ℝ)⁻¹) ^ 97 ∧ ((18 : ℝ)⁻¹) ^ 97 < (10 : ℝ) ^ (-121 : ℤ)) ∧
    ((10 : ℝ) ^ (-124 : ℤ) < ((18 : ℝ)⁻¹) ^ 98 ∧ ((18 : ℝ)⁻¹) ^ 98 < (10 : ℝ) ^ (-122 : ℤ)) := by
  have h18_8_lo : 11 * 10 ^ 9 < 18 ^ 8 := by norm_num
  have h11_12_lo : 3 * 10 ^ 12 < 11 ^ 12 := by norm_num
  have h54_lo : 54 * 10 ^ 120 < 18 ^ 97 := by
    calc
      54 * 10 ^ 120 = 18 * (3 * 10 ^ 12) * 10 ^ 108 := by ring
      _ < 18 * 11 ^ 12 * 10 ^ 108 := by
          have h1 : 18 * (3 * 10 ^ 12) < 18 * 11 ^ 12 := Nat.mul_lt_mul_of_pos_left h11_12_lo (by norm_num)
          exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 18 * (11 * 10 ^ 9) ^ 12 := by ring
      _ < 18 * (18 ^ 8) ^ 12 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h18_8_lo (by norm_num)) (by norm_num)
      _ = 18 ^ 97 := by ring
  have h97_lo : 10 ^ 121 < 18 ^ 97 := by
    calc
      10 ^ 121 = 10 * 10 ^ 120 := by ring
      _ < 54 * 10 ^ 120 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ < 18 ^ 97 := h54_lo
  have h18_8_hi : 18 ^ 8 < 111 * 10 ^ 8 := by norm_num
  have h111_3_hi : 111 ^ 3 < 14 * 10 ^ 5 := by norm_num
  have h14_4_hi : 14 ^ 4 < 4 * 10 ^ 4 := by norm_num
  have h72_hi : 18 ^ 97 < 72 * 10 ^ 120 := by
    have hpow12 : (111 : ℕ) ^ 12 < 4 * 10 ^ 24 := by
      calc
        (111 : ℕ) ^ 12 = (111 ^ 3) ^ 4 := by ring
        _ < (14 * 10 ^ 5) ^ 4 := Nat.pow_lt_pow_left h111_3_hi (by norm_num)
        _ = 14 ^ 4 * 10 ^ 20 := by ring
        _ < (4 * 10 ^ 4) * 10 ^ 20 := Nat.mul_lt_mul_of_pos_right h14_4_hi (by positivity)
        _ = 4 * 10 ^ 24 := by ring
    calc
      18 ^ 97 = 18 * (18 ^ 8) ^ 12 := by ring
      _ < 18 * (111 * 10 ^ 8) ^ 12 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h18_8_hi (by norm_num)) (by norm_num)
      _ = 18 * 111 ^ 12 * 10 ^ 96 := by ring
      _ < 18 * (4 * 10 ^ 24) * 10 ^ 96 := by
          have h1 := Nat.mul_lt_mul_of_pos_left hpow12 (by norm_num : 0 < 18)
          exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 72 * 10 ^ 120 := by ring
  have h97_hi : 18 ^ 97 < 10 ^ 122 := by
    calc
      18 ^ 97 < 72 * 10 ^ 120 := h72_hi
      _ < 100 * 10 ^ 120 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 10 ^ 122 := by ring
  have h98_lo : 10 ^ 122 < 18 ^ 98 := by
    calc
      10 ^ 122 = 10 * 10 ^ 121 := by ring
      _ < 18 * 10 ^ 121 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ < 18 * 18 ^ 97 := Nat.mul_lt_mul_of_pos_left h97_lo (by norm_num)
      _ = 18 ^ 98 := by ring
  have h98_hi : 18 ^ 98 < 10 ^ 124 := by
    calc
      18 ^ 98 = 18 * 18 ^ 97 := by ring
      _ < 18 * 10 ^ 122 := Nat.mul_lt_mul_of_pos_left h97_hi (by norm_num)
      _ < 100 * 10 ^ 122 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 10 ^ 124 := by ring
  have h96_hi : 18 ^ 96 < 10 ^ 121 := by
    have hmul : 18 * 18 ^ 96 < 18 * 10 ^ 121 := by
      calc
        18 * 18 ^ 96 = 18 ^ 97 := by ring
        _ < 72 * 10 ^ 120 := h72_hi
        _ < 180 * 10 ^ 120 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        _ = 18 * 10 ^ 121 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h99_lo : 10 ^ 124 < 18 ^ 99 := by
    calc
      10 ^ 124 = 10000 * 10 ^ 120 := by ring
      _ < 17496 * 10 ^ 120 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 324 * (54 * 10 ^ 120) := by ring
      _ < 324 * 18 ^ 97 := Nat.mul_lt_mul_of_pos_left h54_lo (by norm_num)
      _ = 18 ^ 99 := by ring
  have huniq : ∀ D : ℕ, 10 ^ 121 < 18 ^ D ∧ 18 ^ D < 10 ^ 124 ↔ D = 97 ∨ D = 98 := by
    intro D
    constructor
    · rintro ⟨hlo, hhi⟩
      by_cases h1 : D ≤ 96
      · have hle : 18 ^ D ≤ 18 ^ 96 := Nat.pow_le_pow_right (by norm_num) h1
        omega
      · by_cases h2 : 99 ≤ D
        · have hge : 18 ^ 99 ≤ 18 ^ D := Nat.pow_le_pow_right (by norm_num) h2
          omega
        · omega
    · rintro (rfl | rfl)
      · exact ⟨h97_lo, lt_trans h97_hi (Nat.pow_lt_pow_right (by norm_num) (by norm_num))⟩
      · exact ⟨lt_trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) h98_lo, h98_hi⟩
  have h97_lo_R : (10 : ℝ) ^ 121 < (18 : ℝ) ^ 97 := by exact_mod_cast h97_lo
  have h97_hi_R : (18 : ℝ) ^ 97 < (10 : ℝ) ^ 122 := by exact_mod_cast h97_hi
  have h98_lo_R : (10 : ℝ) ^ 122 < (18 : ℝ) ^ 98 := by exact_mod_cast h98_lo
  have h98_hi_R : (18 : ℝ) ^ 98 < (10 : ℝ) ^ 124 := by exact_mod_cast h98_hi
  have hinv97 : (10 : ℝ) ^ (-122 : ℤ) < ((18 : ℝ)⁻¹) ^ 97 ∧
      ((18 : ℝ)⁻¹) ^ 97 < (10 : ℝ) ^ (-121 : ℤ) := by
    rw [inv_pow, show (-122 : ℤ) = -(122 : ℕ) by rfl, show (-121 : ℤ) = -(121 : ℕ) by rfl,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact ⟨(inv_lt_inv₀ (by positivity) (by positivity)).mpr h97_hi_R,
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr h97_lo_R⟩
  have hinv98 : (10 : ℝ) ^ (-124 : ℤ) < ((18 : ℝ)⁻¹) ^ 98 ∧
      ((18 : ℝ)⁻¹) ^ 98 < (10 : ℝ) ^ (-122 : ℤ) := by
    rw [inv_pow, show (-124 : ℤ) = -(124 : ℕ) by rfl, show (-122 : ℤ) = -(122 : ℕ) by rfl,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact ⟨(inv_lt_inv₀ (by positivity) (by positivity)).mpr h98_hi_R,
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr h98_lo_R⟩
  exact ⟨h97_lo, h97_hi, h98_lo, h98_hi, huniq, hinv97, hinv98⟩

/-- **Headline Theorem 3 (Cyclotomic `ℤ[ζ₇₂][1/6]` Discrete Plaquette Phase Rigidity and
Hyperbolic `{3,4,3,4}` `18^{-D}` Dark-Energy Horizon Depth Lock).**
1. The cyclotomic gate ring `ringZ72Inv6 = ℤ[ζ₇₂][1/6]` equals the countable union
   `⋃ k, ringZ72BoundedSde k` of `sde_6 ≤ k` subsets, is countable, is closed under complex
   conjugation and real parts, and maps every matrix `U` with entries in `ringZ72Inv6` to
   `Re Tr(U) ∈ ringZ72Inv6`;
2. For every `72`-th root-of-unity phase `ζ₇₂^m` (`m : Fin 72`), the Wilson plaquette action
   `wilsonAction72 m = 1 - Re(ζ₇₂^m) = 1 - cos(2 π m / 72)` vanishes iff `m = 0`, attains its
   exact nonzero minimum `1 - cos(π / 36)` at `m = 1`, and satisfies
   `1 / 300 < 1 - cos(π / 36) < 1 / 250`, leaving `(0, 1 / 300]` completely empty (proving bare
   `ℤ[ζ₇₂]` phases cannot approach zero coupling continuously without raising `sde_6`);
3. Exact integer exponential lock `10^121 < 18^97 < 10^122 < 18^98 < 10^124`, with `D = 97` and
   `D = 98` the unique discrete depths inside `(10^121, 10^124)` for holographic `18^{-D}` scaling.

Does not prove:
- A dynamical cosmological mechanism selecting bulk depth `D_* ∈ {97, 98}` or resolving the
  cosmological constant problem;
- Quantitative Solovay-Kitaev / `sde_6` approximation rates for continuous `SU(N)` plaquette
  holonomies in `ℤ[ζ₇₂][1/6]`, nor a derivation of bare gauge couplings from phase gaps. -/
theorem thm_cyclotomic_z72_discrete_plaquette_coupling_rigidity_and_horizon_scaling :
    ((ringZ72Inv6 : Set ℂ) = ⋃ k : ℕ, ringZ72BoundedSde k ∧
      Set.Countable (ringZ72Inv6 : Set ℂ) ∧
      (∀ z ∈ ringZ72Inv6, star z ∈ ringZ72Inv6) ∧
      (∀ z ∈ ringZ72Inv6, ((z.re : ℝ) : ℂ) ∈ ringZ72Inv6) ∧
      (∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ),
        (∀ i j : Fin d, U i j ∈ ringZ72Inv6) →
        Matrix.trace U ∈ ringZ72Inv6 ∧ (((Matrix.trace U).re : ℝ) : ℂ) ∈ ringZ72Inv6)) ∧
    ((∀ m : Fin 72,
        wilsonAction72 m = 1 - (zeta72 ^ m.val).re ∧
        0 ≤ wilsonAction72 m ∧ wilsonAction72 m ≤ 2) ∧
      (∀ m : Fin 72, wilsonAction72 m = 0 ↔ m = 0) ∧
      (∀ m : Fin 72, m ≠ 0 → 1 - Real.cos (Real.pi / 36) ≤ wilsonAction72 m) ∧
      wilsonAction72 ⟨1, by decide⟩ = 1 - Real.cos (Real.pi / 36) ∧
      (1 : ℝ) / 300 < 1 - Real.cos (Real.pi / 36) ∧
      1 - Real.cos (Real.pi / 36) < 1 / 250 ∧
      (∀ m : Fin 72, wilsonAction72 m ∉ Set.Ioc (0 : ℝ) (1 / 300))) ∧
    (10 ^ 121 < 18 ^ 97 ∧
      18 ^ 97 < 10 ^ 122 ∧
      10 ^ 122 < 18 ^ 98 ∧
      18 ^ 98 < 10 ^ 124 ∧
      (∀ D : ℕ, 10 ^ 121 < 18 ^ D ∧ 18 ^ D < 10 ^ 124 ↔ D = 97 ∨ D = 98) ∧
      ((10 : ℝ) ^ (-122 : ℤ) < ((18 : ℝ)⁻¹) ^ 97 ∧ ((18 : ℝ)⁻¹) ^ 97 < (10 : ℝ) ^ (-121 : ℤ)) ∧
      ((10 : ℝ) ^ (-124 : ℤ) < ((18 : ℝ)⁻¹) ^ 98 ∧ ((18 : ℝ)⁻¹) ^ 98 < (10 : ℝ) ^ (-122 : ℤ))) :=
  ⟨⟨ringZ72Inv6_eq_iUnion_sde, ringZ72Inv6_countable, ringZ72Inv6_star_and_re_closed.1,
      ringZ72Inv6_star_and_re_closed.2.1, ringZ72Inv6_star_and_re_closed.2.2⟩,
    wilsonAction72_gap_bounds,
    horizon_base18_depth_lock⟩

/-! ## Section 4: Universal Commutative-Monoid Anagram Invariance and Reversible Valence Decoupling -/

/-- Charge-conjugation involution on the 3-valued contact space `{0 (unpleasant), 1 (neutral),
    2 (pleasant)}`, swapping `0 ↔ 2` and fixing `1`. -/
def contactConj (c : Fin 3) : Fin 3 :=
  ⟨2 - c.val, by omega⟩

/-- Exact `C`-odd feeling tone readout `vedana : Fin 3 → ℤ` taking values in `{-1, 0, +1}`. -/
def vedana (c : Fin 3) : ℤ :=
  (c.val : ℤ) - 1

/-- Charge-conjugation involution on `Contact × PolicyState = Fin 3 × ZMod n`. -/
def stateConj (n : ℕ) (s : Fin 3 × ZMod n) : Fin 3 × ZMod n :=
  (contactConj s.1, -s.2)

/-- Reversible reactive controller: steers `PolicyState` by `+vedana(c)` while preserving `Contact`. -/
def reactiveController (n : ℕ) (s : Fin 3 × ZMod n) : Fin 3 × ZMod n :=
  (s.1, s.2 + (vedana s.1 : ZMod n))

/-- Reversible equanimous controller: preserves both `Contact` and `PolicyState` identically across
    all feeling tones `vedana ∈ {-1, 0, +1}`. -/
def equanimousController (n : ℕ) (s : Fin 3 × ZMod n) : Fin 3 × ZMod n :=
  (s.1, s.2)

private lemma list_map_singleton_multiset_sum {α : Type} (u : List α) :
    (u.map (fun a => ({a} : Multiset α))).sum = (u : Multiset α) := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Multiset.singleton_add]
    rfl

private lemma list_map_indicator_sum {α : Type} [DecidableEq α] (a₀ : α) (u : List α) :
    (u.map (fun a => if a = a₀ then (1 : ℕ) else 0)).sum = u.count a₀ := by
  induction u with
  | nil => simp
  | cons a t ih =>
    by_cases h : a = a₀
    · subst h
      simp [List.count_cons_self, ih, Nat.add_comm]
    · simp [h, ih]

private lemma anagram_vs_comm_monoid_hash {α : Type} [DecidableEq α] (u v : List α) :
    ((∀ (M : Type) [AddCommMonoid M] (w : α → M), (u.map w).sum = (v.map w).sum) ↔ u.Perm v) ∧
    ((∀ (w : α → ℕ), (u.map w).sum = (v.map w).sum) ↔ u.Perm v) ∧
    (¬ u.Perm v → ∃ w : α → ℕ, (u.map w).sum ≠ (v.map w).sum) := by
  have h1 : (∀ (M : Type) [AddCommMonoid M] (w : α → M), (u.map w).sum = (v.map w).sum) ↔
      u.Perm v := by
    constructor
    · intro hall
      have hms := hall (Multiset α) (fun a => ({a} : Multiset α))
      rw [list_map_singleton_multiset_sum, list_map_singleton_multiset_sum] at hms
      exact Multiset.coe_eq_coe.mp hms
    · intro hperm M _ w
      exact (hperm.map w).sum_eq
  have hsep : ¬ u.Perm v → ∃ w : α → ℕ, (u.map w).sum ≠ (v.map w).sum := by
    intro hnp
    have hex : ∃ a₀ ∈ u ++ v, u.count a₀ ≠ v.count a₀ := by
      by_contra hall
      push Not at hall
      apply hnp
      rw [List.perm_iff_count]
      intro a
      by_cases hmem : a ∈ u ++ v
      · exact hall a hmem
      · have hu : a ∉ u := fun h => hmem (List.mem_append_left v h)
        have hv : a ∉ v := fun h => hmem (List.mem_append_right u h)
        rw [List.count_eq_zero.mpr hu, List.count_eq_zero.mpr hv]
    obtain ⟨a₀, _, hne⟩ := hex
    refine ⟨fun a => if a = a₀ then 1 else 0, ?_⟩
    rw [list_map_indicator_sum, list_map_indicator_sum]
    exact hne
  have h2 : (∀ (w : α → ℕ), (u.map w).sum = (v.map w).sum) ↔ u.Perm v := by
    constructor
    · intro hall
      by_contra hnp
      obtain ⟨w, hne⟩ := hsep hnp
      exact hne (hall w)
    · intro hperm w
      exact (hperm.map w).sum_eq
  exact ⟨h1, h2, hsep⟩

private lemma reversible_valence_decoupling_props (n : ℕ) (hn : 2 ≤ n) :
    (∀ c : Fin 3, contactConj (contactConj c) = c) ∧
    (∀ c : Fin 3, vedana c = -1 ∨ vedana c = 0 ∨ vedana c = 1) ∧
    (∀ c : Fin 3, vedana (contactConj c) = -vedana c) ∧
    Function.Bijective (reactiveController n) ∧
    Function.Bijective (equanimousController n) ∧
    (∀ s : Fin 3 × ZMod n,
      (reactiveController n s).1 = s.1 ∧
      (equanimousController n s).1 = s.1 ∧
      vedana (reactiveController n s).1 = vedana s.1 ∧
      vedana (equanimousController n s).1 = vedana s.1 ∧
      reactiveController n (stateConj n s) = stateConj n (reactiveController n s) ∧
      equanimousController n (stateConj n s) = stateConj n (equanimousController n s) ∧
      (equanimousController n s).2 = s.2 ∧
      (vedana s.1 ≠ 0 →
        (reactiveController n s).2 ≠ s.2 ∧
        (reactiveController n s).2 ≠ (equanimousController n s).2) ∧
      (vedana s.1 = 0 →
        (reactiveController n s).2 = s.2 ∧
        (reactiveController n s).2 = (equanimousController n s).2)) := by
  have : NeZero n := ⟨by omega⟩
  have hconj_inv : ∀ c : Fin 3, contactConj (contactConj c) = c := by
    intro c
    fin_cases c <;> decide
  have hved_vals : ∀ c : Fin 3, vedana c = -1 ∨ vedana c = 0 ∨ vedana c = 1 := by
    intro c
    fin_cases c <;> simp [vedana]
  have hved_odd : ∀ c : Fin 3, vedana (contactConj c) = -vedana c := by
    intro c
    fin_cases c <;> decide
  have hbij_react : Function.Bijective (reactiveController n) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun s => (s.1, s.2 - (vedana s.1 : ZMod n)), ?_, ?_⟩
    · intro ⟨c, p⟩
      simp [reactiveController]
    · intro ⟨c, p⟩
      simp [reactiveController]
  have hbij_eq : Function.Bijective (equanimousController n) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨equanimousController n, ?_, ?_⟩
    · intro ⟨c, p⟩; rfl
    · intro ⟨c, p⟩; rfl
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod] at hv
    have hmod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  refine ⟨hconj_inv, hved_vals, hved_odd, hbij_react, hbij_eq, ?_⟩
  intro ⟨c, p⟩
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · unfold reactiveController stateConj
    simp only [Prod.mk.injEq, true_and]
    rw [hved_odd c, Int.cast_neg]
    ring
  · intro hne
    have hvne : (vedana c : ZMod n) ≠ 0 := by
      fin_cases c
      · simp only [vedana, CharP.cast_eq_zero, zero_sub, Int.cast_neg, Int.cast_one]
        exact neg_ne_zero.mpr h1ne0
      · exfalso
        exact hne (by simp [vedana])
      · simp only [vedana]
        norm_num
        exact h1ne0
    have hdiff : p + (vedana c : ZMod n) ≠ p := by
      intro heq
      have : (vedana c : ZMod n) = 0 := by
        have hsub := congrArg (fun x => x - p) heq
        simpa using hsub
      exact hvne this
    exact ⟨hdiff, hdiff⟩
  · intro hz
    change p + (vedana c : ZMod n) = p ∧ p + (vedana c : ZMod n) = p
    rw [hz]
    simp

/-- **Headline Theorem 4 (Universal Commutative-Monoid Anagram Invariance and Reversible
Dependent-Origination `Contact → Feeling → Craving` Decoupling).**
1. For any alphabet `α` with decidable equality and any two lists `u, v : List α`, `u` and `v`
   have the same additive image `(u.map w).sum = (v.map w).sum` under EVERY commutative-monoid
   weight `w : α → M` iff `u.Perm v` (exact anagram equivalence), and equivalently under every
   `ℕ`-valued weight `w : α → ℕ`; whenever `¬ u.Perm v`, an explicit `{0, 1}`-valued weight
   `w : α → ℕ` separates them;
2. On `Fin 3 × ZMod n` (`n ≥ 2`) with `C`-odd feeling readout `vedana : Fin 3 → {-1, 0, +1}`,
   both `reactiveController n` and `equanimousController n` are exact bijections (`Function.Bijective`),
   both commute with charge conjugation `stateConj n`, and both preserve identical `Contact` and
   identical `vedana` readouts; yet for every nonzero feeling tone `vedana c ≠ 0`, `reactiveController`
   strictly steers the policy register while `equanimousController` leaves it invariant, proving
   feeling tone does not force reactive steering in a reversible system.

Does not prove:
- Collision resistance of non-commutative, order-sensitive, or cryptographic hash functions beyond
  commutative-monoid additive hashes;
- Biological neuroscience, phenomenological psychology, or thermodynamic learning dynamics of
  craving or equanimity beyond exact finite-state reversible kinematics. -/
theorem thm_commutative_monoid_anagram_invariance_and_reversible_valence_decoupling :
    (∀ {α : Type} [DecidableEq α] (u v : List α),
      ((∀ (M : Type) [AddCommMonoid M] (w : α → M), (u.map w).sum = (v.map w).sum) ↔ u.Perm v) ∧
      ((∀ (w : α → ℕ), (u.map w).sum = (v.map w).sum) ↔ u.Perm v) ∧
      (¬ u.Perm v → ∃ w : α → ℕ, (u.map w).sum ≠ (v.map w).sum)) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ c : Fin 3, contactConj (contactConj c) = c) ∧
      (∀ c : Fin 3, vedana c = -1 ∨ vedana c = 0 ∨ vedana c = 1) ∧
      (∀ c : Fin 3, vedana (contactConj c) = -vedana c) ∧
      Function.Bijective (reactiveController n) ∧
      Function.Bijective (equanimousController n) ∧
      (∀ s : Fin 3 × ZMod n,
        (reactiveController n s).1 = s.1 ∧
        (equanimousController n s).1 = s.1 ∧
        vedana (reactiveController n s).1 = vedana s.1 ∧
        vedana (equanimousController n s).1 = vedana s.1 ∧
        reactiveController n (stateConj n s) = stateConj n (reactiveController n s) ∧
        equanimousController n (stateConj n s) = stateConj n (equanimousController n s) ∧
        (equanimousController n s).2 = s.2 ∧
        (vedana s.1 ≠ 0 →
          (reactiveController n s).2 ≠ s.2 ∧
          (reactiveController n s).2 ≠ (equanimousController n s).2) ∧
        (vedana s.1 = 0 →
          (reactiveController n s).2 = s.2 ∧
          (reactiveController n s).2 = (equanimousController n s).2))) :=
  ⟨fun u v => anagram_vs_comm_monoid_hash u v, reversible_valence_decoupling_props⟩

end ModularFlavorGamma3Spin10TwoLoopCouplingsAndSelfDualD4
end Work
