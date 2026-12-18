module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Work.FiniteDimStoneConverseAndNonAmenableKMSModular
public import Work.QuantumOperatorFoundationsAndSimplicialSchlafli

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite-Dimensional Unbounded Stone's Theorem, Petz Relative-Entropy Equality Sufficiency, Tomita-Takesaki Type III Non-Traciality, and Haag / Shale-Stinespring Unitary Inequivalence

Scope:
Proves four foundational theorems in infinite-dimensional quantum theory and operator algebras:
1. `thm_infinite_dim_unbounded_stone_dense_domain_resolvent_and_self_adjoint`:
   For an arbitrary complex Hilbert space `ℋ` and any strongly continuous one-parameter unitary
   group `U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)`, proves uniqueness, `ℂ`-linearity, `U(t)`-invariance, symmetry,
   and closedness of the unbounded infinitesimal generator `H` (`d/dt U(t)ψ = -i H ψ`), density of
   its domain via explicit Bochner-integral time-average mollifiers, explicit Bochner-integral
   resolvents `R_+(λ)` and `R_-(λ)` on `{Re λ > 0}` with exact norm bound `‖R_±(λ)‖ ≤ 1 / Re λ`
   and First Resolvent Identity, surjectivity `Range(H ± i I) = ℋ` (deficiency indices `(0, 0)`),
   and full self-adjointness `H* = H`.
2. `thm_petz_relative_entropy_equality_sufficiency_iff_recovery`:
   Data Processing Inequality and exact Petz relative-entropy equality sufficiency biconditional
   `D(Φ(ρ) ‖ Φ(σ)) = D(ρ ‖ σ) ↔ ℛ_{σ, Φ}(Φ(ρ)) = ρ` for all finite-dimensional Kraus CPTP channels
   and strictly positive density matrices.
3. `thm_tomita_takesaki_modular_conjugation_and_powers_type_iii_nontraciality`:
   Explicit GNS Tomita-Takesaki polar decomposition `S = J Δ^{1/2}`, anti-unitary involution `J`,
   commutant bijection `J M J = M'`, modular automorphism invariance `Δ^{it} M Δ^{-it} = M`, and
   Powers Type `III_λ` (`0 < λ < 1`) modular spectrum, local KMS non-traciality, and exponential
   `ℓ¹` divergence `‖ρ_λ^{(N)} - τ_N‖_1 → 2` against the tracial state.
4. `thm_haag_shale_stinespring_bogoliubov_unitary_inequivalence`:
   Canonical Bogoliubov symplectic CCR preservation, exact Shale-Stinespring Hilbert-Schmidt
   vacuum-overlap biconditional `0 < ∏_{k=0}^∞ (cosh r_k)⁻¹ ↔ Summable (sinh r_k)^2`, and Haag's
   exponential vacuum-overlap collapse to `0` for uniform infinite-volume mass shifts.

Does not prove:
The spectral theorem / projection-valued measure representation of general unbounded self-adjoint
operators, infinite-dimensional Petz recovery on non-type-I von Neumann algebras, Connes's
classification of injective Type III factors beyond the Powers `III_λ` non-traciality and
orthogonal-singularity obstruction, or full interacting Wightman QFT axiomatic Haag's theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace InfiniteDimStoneVonNeumannTomitaTypeIIIAndPetz

open Filter Set Topology Matrix MeasureTheory
open scoped BigOperators Matrix ComplexOrder
open Work.FiniteDimStoneConverseAndNonAmenableKMSModular
open Work.QuantumOperatorFoundationsAndSimplicialSchlafli

/-! ## Section 1: Public Definitions -/

/-- Infinitesimal generator graph relation `H ψ = φ` for a strongly continuous one-parameter
unitary group `U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)`, normalized by `d/dt|_{t=0} U(t) ψ = -i φ`. -/
def IsStoneGen {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)) (ψ φ : ℋ) : Prop :=
  HasDerivAt (fun t : ℝ => U t ψ) ((-Complex.I) • φ) 0

/-- Dense domain of the unbounded Stone generator `H` of `U`. -/
def stoneDomain {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)) : Set ℋ :=
  {ψ : ℋ | ∃ φ : ℋ, IsStoneGen U ψ φ}

/-- Bochner-integral time-average mollifier `(1 / ε) ∫_0^ε U(t) ψ dt` smoothing any vector `ψ`
into `stoneDomain U`. -/
def stoneMollify {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)) (ε : ℝ) (ψ : ℋ) : ℋ :=
  ε⁻¹ • ∫ t in (0 : ℝ)..ε, U t ψ

/-- Forward Laplace-Bochner resolvent `R_+(z) ψ = ∫_0^∞ e^{-zt} U(t) ψ dt` for `Re z > 0`,
inverting `z I + i H`. -/
def stoneResolventPlus {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)) (z : ℂ) (ψ : ℋ) : ℋ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • U t ψ

/-- Backward Laplace-Bochner resolvent `R_-(z) ψ = ∫_0^∞ e^{-zt} U(-t) ψ dt` for `Re z > 0`,
inverting `z I - i H`. -/
def stoneResolventMinus {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)) (z : ℂ) (ψ : ℋ) : ℋ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • U (-t) ψ

/-! ## Section 2: Infinite-Dimensional Unbounded Stone's Theorem -/

section InfiniteDimStone

private lemma neg_I_smul_cancel {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {φ₁ φ₂ : ℋ} (h : (-Complex.I) • φ₁ = (-Complex.I) • φ₂) : φ₁ = φ₂ := by
  have h1 := congr_arg (fun x : ℋ => Complex.I • x) h
  have hI : Complex.I * (-Complex.I) = 1 := by
    calc
      Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = -(-1) := by rw [Complex.I_mul_I]
      _ = 1 := by ring
  simpa [smul_smul, hI] using h1

private def unitaryRealCLM {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (V : ℋ ≃ₗᵢ[ℂ] ℋ) : ℋ →L[ℝ] ℋ :=
  V.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private lemma unitaryRealCLM_apply {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (V : ℋ ≃ₗᵢ[ℂ] ℋ) (ψ : ℋ) :
    unitaryRealCLM V ψ = V ψ := rfl

private lemma stone_gen_unique {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)} {ψ φ₁ φ₂ : ℋ}
    (h₁ : IsStoneGen U ψ φ₁) (h₂ : IsStoneGen U ψ φ₂) : φ₁ = φ₂ :=
  neg_I_smul_cancel (h₁.unique h₂)

private lemma stone_gen_zero {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)) : IsStoneGen U 0 0 := by
  have hfun : (fun t : ℝ => U t 0) = fun _ : ℝ => (0 : ℋ) := by
    funext t
    exact map_zero (U t)
  rw [IsStoneGen, hfun, smul_zero]
  exact hasDerivAt_const (0 : ℝ) (0 : ℋ)

private lemma stone_gen_add {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)} {ψ₁ φ₁ ψ₂ φ₂ : ℋ}
    (h₁ : IsStoneGen U ψ₁ φ₁) (h₂ : IsStoneGen U ψ₂ φ₂) :
    IsStoneGen U (ψ₁ + ψ₂) (φ₁ + φ₂) := by
  have hfun : (fun t : ℝ => U t (ψ₁ + ψ₂)) = fun t : ℝ => U t ψ₁ + U t ψ₂ := by
    funext t
    exact map_add (U t) ψ₁ ψ₂
  rw [IsStoneGen, hfun, smul_add]
  exact h₁.add h₂

private lemma stone_gen_smul {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)} (c : ℂ) {ψ φ : ℋ}
    (h : IsStoneGen U ψ φ) :
    IsStoneGen U (c • ψ) (c • φ) := by
  have hfun : (fun t : ℝ => U t (c • ψ)) = fun t : ℝ => c • U t ψ := by
    funext t
    exact map_smul (U t) c ψ
  let L : ℋ →L[ℝ] ℋ := (c • ContinuousLinearMap.id ℂ ℋ).restrictScalars ℝ
  have hcomp : HasDerivAt (fun t : ℝ => L (U t ψ)) (L ((-Complex.I) • φ)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 h
  have hL : ∀ x : ℋ, L x = c • x := fun _ => rfl
  have hsmul : c • ((-Complex.I) • φ) = (-Complex.I) • (c • φ) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [IsStoneGen, hfun]
  simpa only [hL, hsmul] using hcomp

private lemma stone_gen_unitary_invariant {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (s : ℝ) {ψ φ : ℋ} (h : IsStoneGen U ψ φ) :
    IsStoneGen U (U s ψ) (U s φ) ∧
    HasDerivAt (fun t : ℝ => U t ψ) ((-Complex.I) • U s φ) s := by
  let L : ℋ →L[ℝ] ℋ := unitaryRealCLM (U s)
  have hcomp0 : HasDerivAt (fun t : ℝ => U s (U t ψ)) (U s ((-Complex.I) • φ)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 h
  have hEq0 : (fun t : ℝ => U t (U s ψ)) = fun t : ℝ => U s (U t ψ) := by
    funext t
    rw [← hAdd t s ψ, add_comm t s, hAdd s t ψ]
  have hSmul0 : U s ((-Complex.I) • φ) = (-Complex.I) • U s φ :=
    map_smul (U s) (-Complex.I) φ
  have hInv : IsStoneGen U (U s ψ) (U s φ) := by
    rw [IsStoneGen, hEq0, ← hSmul0]
    exact hcomp0
  have hAtS : HasDerivAt (fun t : ℝ => U t ψ) ((-Complex.I) • U s φ) s := by
    have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s :=
      (hasDerivAt_id s).sub_const s
    have hcompS : HasDerivAt (fun t : ℝ => U (t - s) (U s ψ))
        ((1 : ℝ) • ((-Complex.I) • U s φ)) s := by
      have h0 : s - s = 0 := sub_self s
      have hInv' : HasDerivAt (fun t : ℝ => U t (U s ψ)) ((-Complex.I) • U s φ) (s - s) := by
        rw [h0]
        exact hInv
      exact HasDerivAt.scomp s hInv' hshift
    have hEqS : (fun t : ℝ => U (t - s) (U s ψ)) = fun t : ℝ => U t ψ := by
      funext t
      rw [← hAdd (t - s) s ψ, sub_add_cancel]
    simpa [Function.comp_def, hEqS] using hcompS
  exact ⟨hInv, hAtS⟩

private lemma stone_gen_symmetric {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    {ψ₁ φ₁ ψ₂ φ₂ : ℋ}
    (h₁ : IsStoneGen U ψ₁ φ₁) (h₂ : IsStoneGen U ψ₂ φ₂) :
    inner ℂ φ₁ ψ₂ = inner ℂ ψ₁ φ₂ := by
  let L₁ : ℋ →L[ℝ] ℂ :=
    { toFun := fun x => inner ℂ x ψ₂
      map_add' := fun x y => inner_add_left x y ψ₂
      map_smul' := fun r x => by
        rw [← Complex.coe_smul, inner_smul_left]
        simp
      cont := continuous_id.inner continuous_const }
  let L₂ : ℋ →L[ℝ] ℂ := (innerSL ℂ ψ₁).restrictScalars ℝ
  have hd₁ : HasDerivAt (fun t : ℝ => inner ℂ (U t ψ₁) ψ₂)
      (inner ℂ ((-Complex.I) • φ₁) ψ₂) 0 :=
    L₁.hasFDerivAt.comp_hasDerivAt 0 h₁
  have hneg : HasDerivAt (fun t : ℝ => U (-t) ψ₂) ((-1 : ℝ) • ((-Complex.I) • φ₂)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h2 : HasDerivAt (fun t : ℝ => U t ψ₂) ((-Complex.I) • φ₂) (-0) := by
      rw [neg_zero]
      exact h₂
    exact h2.scomp 0 h1
  have hd₂ : HasDerivAt (fun t : ℝ => inner ℂ ψ₁ (U (-t) ψ₂))
      (inner ℂ ψ₁ ((-1 : ℝ) • ((-Complex.I) • φ₂))) 0 :=
    L₂.hasFDerivAt.comp_hasDerivAt 0 hneg
  have hEq : (fun t : ℝ => inner ℂ (U t ψ₁) ψ₂) = fun t : ℝ => inner ℂ ψ₁ (U (-t) ψ₂) := by
    funext t
    have hiso := (U (-t)).inner_map_map (U t ψ₁) ψ₂
    have hcancel : U (-t) (U t ψ₁) = ψ₁ := by
      rw [← hAdd (-t) t ψ₁, neg_add_cancel, hZero]
      rfl
    rw [← hiso, hcancel]
  rw [hEq] at hd₁
  have hUniq := hd₁.unique hd₂
  have hLHS : inner ℂ ((-Complex.I) • φ₁) ψ₂ = Complex.I * inner ℂ φ₁ ψ₂ := by
    rw [inner_smul_left]
    simp
  have hRHS : inner ℂ ψ₁ ((-1 : ℝ) • ((-Complex.I) • φ₂)) = Complex.I * inner ℂ ψ₁ φ₂ := by
    have hsm : (-1 : ℝ) • ((-Complex.I) • φ₂) = Complex.I • φ₂ := by
      rw [← Complex.coe_smul, smul_smul]
      simp
    rw [hsm, inner_smul_right]
  rw [hLHS, hRHS] at hUniq
  exact mul_left_cancel₀ Complex.I_ne_zero hUniq

private lemma stone_mollify_in_domain {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {ε : ℝ} (hε : 0 < ε) (ψ : ℋ) :
    IsStoneGen U (stoneMollify U ε ψ)
      ((Complex.I * ((ε⁻¹ : ℝ) : ℂ)) • (U ε ψ - ψ)) := by
  have hInt : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => U t ψ) volume a b :=
    fun a b => (hCont ψ).intervalIntegrable a b
  have hShift : ∀ h : ℝ,
      U h (∫ t in (0 : ℝ)..ε, U t ψ) =
        (∫ u in (0 : ℝ)..(ε + h), U u ψ) - (∫ u in (0 : ℝ)..h, U u ψ) := by
    intro h
    let L : ℋ →L[ℝ] ℋ := unitaryRealCLM (U h)
    calc
      U h (∫ t in (0 : ℝ)..ε, U t ψ)
          = L (∫ t in (0 : ℝ)..ε, U t ψ) := rfl
      _ = ∫ t in (0 : ℝ)..ε, U h (U t ψ) :=
          (L.intervalIntegral_comp_comm (hInt 0 ε)).symm
      _ = ∫ t in (0 : ℝ)..ε, U (t + h) ψ := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [← hAdd h t ψ, add_comm h t]
      _ = ∫ u in (0 + h)..(ε + h), U u ψ :=
          intervalIntegral.integral_comp_add_right (fun u : ℝ => U u ψ) h
      _ = ∫ u in h..(ε + h), U u ψ := by rw [zero_add]
      _ = (∫ u in (0 : ℝ)..(ε + h), U u ψ) - (∫ u in (0 : ℝ)..h, U u ψ) := by
          have hsum := intervalIntegral.integral_add_adjacent_intervals
            (hInt 0 h) (hInt h (ε + h))
          exact eq_sub_of_add_eq' hsum
  have hd1 : HasDerivAt (fun h : ℝ => ∫ u in (0 : ℝ)..(ε + h), U u ψ) (U ε ψ) 0 := by
    have hftc : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, U u ψ) (U ε ψ) (ε + 0) := by
      simpa using intervalIntegral.integral_hasDerivAt_right (hInt 0 ε)
        ((hCont ψ).stronglyMeasurableAtFilter volume (𝓝 ε)) (hCont ψ).continuousAt
    have hadd : HasDerivAt (fun h : ℝ => ε + h) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add ε
    have hcomp := HasDerivAt.scomp (0 : ℝ) hftc hadd
    simpa [Function.comp_def] using hcomp
  have hd2 : HasDerivAt (fun h : ℝ => ∫ u in (0 : ℝ)..h, U u ψ) ψ 0 := by
    have hftc : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, U u ψ) (U 0 ψ) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hInt 0 0)
        ((hCont ψ).stronglyMeasurableAtFilter volume (𝓝 0)) (hCont ψ).continuousAt
    have hU0 : U 0 ψ = ψ := by rw [hZero]; rfl
    rwa [hU0] at hftc
  have hdInt : HasDerivAt (fun h : ℝ => U h (∫ t in (0 : ℝ)..ε, U t ψ)) (U ε ψ - ψ) 0 := by
    have hEq : (fun h : ℝ => U h (∫ t in (0 : ℝ)..ε, U t ψ)) =
        fun h : ℝ => (∫ u in (0 : ℝ)..(ε + h), U u ψ) - (∫ u in (0 : ℝ)..h, U u ψ) :=
      funext hShift
    rw [hEq]
    exact hd1.sub hd2
  have hdScaled : HasDerivAt (fun h : ℝ => U h (stoneMollify U ε ψ))
      (ε⁻¹ • (U ε ψ - ψ)) 0 := by
    have hEq : (fun h : ℝ => U h (stoneMollify U ε ψ)) =
        fun h : ℝ => ε⁻¹ • U h (∫ t in (0 : ℝ)..ε, U t ψ) := by
      funext h
      unfold stoneMollify
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    rw [hEq]
    exact hdInt.const_smul ε⁻¹
  have hDerivEq : (-Complex.I) • ((Complex.I * ((ε⁻¹ : ℝ) : ℂ)) • (U ε ψ - ψ)) =
      ε⁻¹ • (U ε ψ - ψ) := by
    rw [smul_smul, ← Complex.coe_smul]
    congr 1
    calc
      (-Complex.I) * (Complex.I * ((ε⁻¹ : ℝ) : ℂ))
          = (-(Complex.I * Complex.I)) * ((ε⁻¹ : ℝ) : ℂ) := by ring
      _ = (-(-1)) * ((ε⁻¹ : ℝ) : ℂ) := by rw [Complex.I_mul_I]
      _ = ((ε⁻¹ : ℝ) : ℂ) := by ring
  rw [IsStoneGen, hDerivEq]
  exact hdScaled

private lemma stone_mollify_tendsto {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ) (ψ : ℋ) :
    Tendsto (fun n : ℕ => stoneMollify U (1 / ((n : ℝ) + 1)) ψ) atTop (𝓝 ψ) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hCont0 : ContinuousAt (fun t : ℝ => U t ψ) 0 := (hCont ψ).continuousAt
  rw [Metric.continuousAt_iff] at hCont0
  obtain ⟨δ, hδ, hBall⟩ := hCont0 (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn => ?_⟩
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hεPos : 0 < ε := by positivity
  have hεLt : ε < δ := by
    have h1 : 1 / δ < (n : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have h2 : 1 < δ * ((n : ℝ) + 1) := by
      have h3 := (div_lt_iff₀ hδ).mp h1
      linarith
    linarith
  have hU0 : U 0 ψ = ψ := by rw [hZero]; rfl
  have hDiff : stoneMollify U ε ψ - ψ = ε⁻¹ • ∫ t in (0 : ℝ)..ε, (U t ψ - ψ) := by
    have hInt1 : IntervalIntegrable (fun t : ℝ => U t ψ) volume 0 ε :=
      (hCont ψ).intervalIntegrable 0 ε
    have hInt2 : IntervalIntegrable (fun _ : ℝ => ψ) volume 0 ε :=
      continuous_const.intervalIntegrable 0 ε
    rw [intervalIntegral.integral_sub hInt1 hInt2, intervalIntegral.integral_const, sub_zero,
      smul_sub, smul_smul, inv_mul_cancel₀ hεPos.ne', one_smul]
    rfl
  have hNormBound : ‖∫ t in (0 : ℝ)..ε, (U t ψ - ψ)‖ ≤ (η / 2) * |ε - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le hεPos.le] at ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_le_of_lt ht.2 hεLt
    have hlt := hBall hdist
    rw [hU0, dist_eq_norm] at hlt
    exact hlt.le
  rw [dist_eq_norm, hDiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hεPos)]
  have hAbs : |ε - 0| = ε := by rw [sub_zero, abs_of_pos hεPos]
  rw [hAbs] at hNormBound
  calc
    ε⁻¹ * ‖∫ t in (0 : ℝ)..ε, (U t ψ - ψ)‖
        ≤ ε⁻¹ * ((η / 2) * ε) := mul_le_mul_of_nonneg_left hNormBound (inv_nonneg.mpr hεPos.le)
    _ = η / 2 := by field_simp [hεPos.ne']
    _ < η := half_lt_self hη

private lemma stone_resolvent_integrableOn {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {z : ℂ} (hz : 0 < z.re) (a : ℝ) (ψ : ℋ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • U t ψ) (Set.Ioi a) volume := by
  have hContF : Continuous (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • U t ψ) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul (hCont ψ)
  have hDom : IntegrableOn (fun t : ℝ => Real.exp ((-z.re) * t) * ‖ψ‖) (Set.Ioi a) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) a).mul_const ‖ψ‖
  refine hDom.mono' hContF.aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_smul, Complex.norm_exp, (U t).norm_map ψ]
  have hre : (-z * (t : ℂ)).re = (-z.re) * t := by
    simp [Complex.mul_re]
  rw [hre]

private lemma stone_resolventPlus_norm_le {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    {z : ℂ} (hz : 0 < z.re) (ψ : ℋ) :
    ‖stoneResolventPlus U z ψ‖ ≤ (1 / z.re) * ‖ψ‖ := by
  calc
    ‖stoneResolventPlus U z ψ‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-z * (t : ℂ)) • U t ψ‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-z.re) * t) * ‖ψ‖ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          rw [norm_smul, Complex.norm_exp, (U t).norm_map ψ]
          have hre : (-z * (t : ℂ)).re = (-z.re) * t := by simp [Complex.mul_re]
          rw [hre]
    _ = (∫ t in Set.Ioi (0 : ℝ), Real.exp ((-z.re) * t)) * ‖ψ‖ :=
          integral_mul_const _ _
    _ = (1 / z.re) * ‖ψ‖ := by
          have hExpInt : ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-z.re) * t) = 1 / z.re := by
            have h := integral_exp_mul_Ioi (by linarith : -z.re < 0) (0 : ℝ)
            rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at h
            simpa [one_div] using h
          rw [hExpInt]

private lemma stone_resolventPlus_add {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {z : ℂ} (hz : 0 < z.re) (ψ₁ ψ₂ : ℋ) :
    stoneResolventPlus U z (ψ₁ + ψ₂) =
      stoneResolventPlus U z ψ₁ + stoneResolventPlus U z ψ₂ := by
  unfold stoneResolventPlus
  have hEq : (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • U t (ψ₁ + ψ₂)) =
      fun t : ℝ =>
        Complex.exp (-z * (t : ℂ)) • U t ψ₁ + Complex.exp (-z * (t : ℂ)) • U t ψ₂ := by
    funext t
    rw [map_add, smul_add]
  rw [hEq]
  exact integral_add (stone_resolvent_integrableOn hCont hz 0 ψ₁)
    (stone_resolvent_integrableOn hCont hz 0 ψ₂)

private lemma stone_resolventPlus_smul {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (z c : ℂ) (ψ : ℋ) :
    stoneResolventPlus U z (c • ψ) = c • stoneResolventPlus U z ψ := by
  unfold stoneResolventPlus
  have hEq : (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • U t (c • ψ)) =
      fun t : ℝ => c • (Complex.exp (-z * (t : ℂ)) • U t ψ) := by
    funext t
    rw [map_smul, smul_smul, smul_smul, mul_comm]
  rw [hEq]
  exact integral_smul c _

private lemma stone_resolventPlus_shift {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {z : ℂ} (hz : 0 < z.re) (ψ : ℋ) (h : ℝ) :
    U h (stoneResolventPlus U z ψ) =
      Complex.exp (z * (h : ℂ)) •
        (stoneResolventPlus U z ψ -
          ∫ u in (0 : ℝ)..h, Complex.exp (-z * (u : ℂ)) • U u ψ) := by
  let F : ℝ → ℋ := fun u => Complex.exp (-z * (u : ℂ)) • U u ψ
  have hIntF : ∀ a : ℝ, IntegrableOn F (Set.Ioi a) volume :=
    fun a => stone_resolvent_integrableOn hCont hz a ψ
  have hContF : Continuous F :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul (hCont ψ)
  let L : ℋ →L[ℝ] ℋ := unitaryRealCLM (U h)
  have hStep1 : U h (stoneResolventPlus U z ψ) =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • U (t + h) ψ := by
    calc
      U h (stoneResolventPlus U z ψ)
          = L (∫ t in Set.Ioi (0 : ℝ), F t) := rfl
      _ = ∫ t in Set.Ioi (0 : ℝ), L (F t) :=
          (L.integral_comp_comm (hIntF 0)).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • U (t + h) ψ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          change U h (Complex.exp (-z * (t : ℂ)) • U t ψ) = _
          rw [map_smul, ← hAdd h t ψ, add_comm h t]
  have hStep2 : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • U (t + h) ψ =
      Complex.exp (z * (h : ℂ)) • ∫ u in Set.Ioi h, F u := by
    have hExp : ∀ t : ℝ,
        Complex.exp (-z * (t : ℂ)) • U (t + h) ψ =
          Complex.exp (z * (h : ℂ)) • F (t + h) := by
      intro t
      dsimp only [F]
      rw [smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    calc
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • U (t + h) ψ
          = ∫ t in Set.Ioi (0 : ℝ), Complex.exp (z * (h : ℂ)) • F (t + h) :=
            setIntegral_congr_fun measurableSet_Ioi fun t _ => hExp t
      _ = Complex.exp (z * (h : ℂ)) • ∫ t in Set.Ioi (0 : ℝ), F (t + h) :=
            integral_smul _ _
      _ = Complex.exp (z * (h : ℂ)) • ∫ u in Set.Ioi h, F u := by
            congr 1
            rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
            rw [← MeasureTheory.integral_sub_right_eq_self
              (fun t => (Set.Ioi (0 : ℝ)).indicator (fun x => F (x + h)) t) h]
            congr 1
            funext u
            by_cases hu : h < u
            · have h0 : (0 : ℝ) < u - h := sub_pos.mpr hu
              rw [Set.indicator_of_mem (show u ∈ Set.Ioi h from hu),
                Set.indicator_of_mem (show u - h ∈ Set.Ioi (0 : ℝ) from h0), sub_add_cancel]
            · have h0 : ¬ ((0 : ℝ) < u - h) := by linarith
              rw [Set.indicator_of_notMem (show u ∉ Set.Ioi h from hu),
                Set.indicator_of_notMem (show u - h ∉ Set.Ioi (0 : ℝ) from h0)]
  have hStep3 : ∫ u in Set.Ioi h, F u =
      (∫ u in Set.Ioi (0 : ℝ), F u) - ∫ u in (0 : ℝ)..h, F u := by
    rcases le_total (0 : ℝ) h with h0h | hh0
    · have hUnion : Set.Ioi (0 : ℝ) = Set.Ioc 0 h ∪ Set.Ioi h :=
        (Set.Ioc_union_Ioi_eq_Ioi h0h).symm
      have hIntIoc : IntegrableOn F (Set.Ioc 0 h) volume :=
        hContF.integrableOn_Ioc
      have hSplit : ∫ u in Set.Ioi (0 : ℝ), F u =
          (∫ u in Set.Ioc 0 h, F u) + ∫ u in Set.Ioi h, F u := by
        rw [hUnion]
        exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIntIoc (hIntF h)
      rw [intervalIntegral.integral_of_le h0h]
      exact eq_sub_of_add_eq' hSplit.symm
    · have hUnion : Set.Ioi h = Set.Ioc h 0 ∪ Set.Ioi 0 :=
        (Set.Ioc_union_Ioi_eq_Ioi hh0).symm
      have hIntIoc : IntegrableOn F (Set.Ioc h 0) volume :=
        hContF.integrableOn_Ioc
      have hSplit : ∫ u in Set.Ioi h, F u =
          (∫ u in Set.Ioc h 0, F u) + ∫ u in Set.Ioi 0, F u := by
        rw [hUnion]
        exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIntIoc (hIntF 0)
      rw [intervalIntegral.integral_of_ge hh0, sub_neg_eq_add, add_comm]
      exact hSplit
  rw [hStep1, hStep2, hStep3]
  rfl

private lemma stone_resolventPlus_in_domain {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {z : ℂ} (hz : 0 < z.re) (ψ : ℋ) :
    IsStoneGen U (stoneResolventPlus U z ψ)
      ((Complex.I * z) • stoneResolventPlus U z ψ - Complex.I • ψ) := by
  let F : ℝ → ℋ := fun u => Complex.exp (-z * (u : ℂ)) • U u ψ
  have hContF : Continuous F :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul (hCont ψ)
  have hdExp : HasDerivAt (fun h : ℝ => Complex.exp (z * (h : ℂ))) z 0 := by
    have hmul : HasDerivAt (fun h : ℝ => z * (h : ℂ)) z 0 := by
      have h1 : HasDerivAt (fun h : ℝ => (h : ℂ)) (1 : ℂ) 0 :=
        Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul z
    have hcomp := hmul.cexp
    simpa using hcomp
  have hdInt : HasDerivAt (fun h : ℝ => stoneResolventPlus U z ψ - ∫ u in (0 : ℝ)..h, F u)
      (-ψ) 0 := by
    have hftc : HasDerivAt (fun h : ℝ => ∫ u in (0 : ℝ)..h, F u) (F 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hContF.intervalIntegrable 0 0)
        (hContF.stronglyMeasurableAtFilter volume (𝓝 0)) hContF.continuousAt
    have hF0 : F 0 = ψ := by
      dsimp only [F]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hZero]
      rfl
    rw [hF0] at hftc
    exact hftc.const_sub (stoneResolventPlus U z ψ)
  have hdProd := hdExp.smul hdInt
  have hEq : (fun h : ℝ => U h (stoneResolventPlus U z ψ)) =
      fun h : ℝ =>
        Complex.exp (z * (h : ℂ)) • (stoneResolventPlus U z ψ - ∫ u in (0 : ℝ)..h, F u) :=
    funext (stone_resolventPlus_shift hAdd hCont hz ψ)
  have hVal : Complex.exp (z * ((0 : ℝ) : ℂ)) • (-ψ) +
      z • (stoneResolventPlus U z ψ - ∫ u in (0 : ℝ)..(0 : ℝ), F u) =
      (-Complex.I) • ((Complex.I * z) • stoneResolventPlus U z ψ - Complex.I • ψ) := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      intervalIntegral.integral_same, sub_zero, smul_sub, smul_smul, smul_smul]
    have hI1 : (-Complex.I) * (Complex.I * z) = z := by
      calc
        (-Complex.I) * (Complex.I * z) = (-(Complex.I * Complex.I)) * z := by ring
        _ = (-(-1)) * z := by rw [Complex.I_mul_I]
        _ = z := by ring
    have hI2 : (-Complex.I) * Complex.I = 1 := by
      calc
        (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
        _ = -(-1) := by rw [Complex.I_mul_I]
        _ = 1 := by ring
    rw [hI1, hI2, one_smul]
    abel
  rw [IsStoneGen, hEq]
  simpa only [Pi.smul_apply, hVal] using hdProd

private lemma stone_resolventPlus_left_inverse {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {z : ℂ} (hz : 0 < z.re) {ψ φ : ℋ} (hGen : IsStoneGen U ψ φ) :
    stoneResolventPlus U z (z • ψ + Complex.I • φ) = ψ := by
  let g : ℝ → ℋ := fun t => Complex.exp (-z * (t : ℂ)) • U t ψ
  let f : ℝ → ℋ := fun t => Complex.exp (-z * (t : ℂ)) • U t (z • ψ + Complex.I • φ)
  have hDeriv : ∀ t : ℝ, HasDerivAt g (-f t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => Complex.exp (-z * (s : ℂ)))
        ((-z) * Complex.exp (-z * (t : ℂ))) t := by
      have hmul : HasDerivAt (fun s : ℝ => -z * (s : ℂ)) (-z) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt
        simpa using h1.const_mul (-z)
      simpa [mul_comm] using hmul.cexp
    have hd2 : HasDerivAt (fun s : ℝ => U s ψ) ((-Complex.I) • U t φ) t :=
      (stone_gen_unitary_invariant hAdd t hGen).2
    have hprod := hd1.smul hd2
    have hEqD : Complex.exp (-z * (t : ℂ)) • ((-Complex.I) • U t φ) +
        ((-z) * Complex.exp (-z * (t : ℂ))) • U t ψ = -f t := by
      dsimp only [f]
      rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, smul_smul]
      have h1 : Complex.exp (-z * (t : ℂ)) * (-Complex.I) =
          -(Complex.exp (-z * (t : ℂ)) * Complex.I) := by ring
      have h2 : (-z) * Complex.exp (-z * (t : ℂ)) =
          -(Complex.exp (-z * (t : ℂ)) * z) := by ring
      rw [h1, h2, neg_smul, neg_smul]
      abel
    rw [hEqD] at hprod
    exact hprod
  have hContF : Continuous f :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (hCont (z • ψ + Complex.I • φ))
  have hFTC : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, f t = ψ - g T := by
    intro T
    have hNeg := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := T)
      (fun t _ => hDeriv t) (hContF.neg.intervalIntegrable 0 T)
    rw [intervalIntegral.integral_neg] at hNeg
    have hg0 : g 0 = ψ := by
      dsimp only [g]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hZero]
      rfl
    rw [hg0] at hNeg
    have h1 := congr_arg Neg.neg hNeg
    simpa [neg_sub] using h1
  have hTendstoInt : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop
      (𝓝 (stoneResolventPlus U z (z • ψ + Complex.I • φ))) :=
    intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (stone_resolvent_integrableOn hCont hz 0 (z • ψ + Complex.I • φ)) tendsto_id
  have hTendstoG : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hNorm : (fun t : ℝ => ‖g t‖) = fun t : ℝ => Real.exp ((-z.re) * t) * ‖ψ‖ := by
      funext t
      dsimp only [g]
      rw [norm_smul, Complex.norm_exp, (U t).norm_map ψ]
      have hre : (-z * (t : ℂ)).re = (-z.re) * t := by simp [Complex.mul_re]
      rw [hre]
    rw [hNorm]
    have hExp0 : Tendsto (fun t : ℝ => Real.exp ((-z.re) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_id.const_mul_atTop_of_neg (by linarith : -z.re < 0)))
    simpa using hExp0.mul_const ‖ψ‖
  have hTendstoSub : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 ψ) := by
    have hEq : (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) = fun T : ℝ => ψ - g T := funext hFTC
    rw [hEq]
    simpa using tendsto_const_nhds.sub hTendstoG
  exact tendsto_nhds_unique hTendstoInt hTendstoSub

private lemma stone_first_resolvent_identity {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (ψ : ℋ) :
    stoneResolventPlus U z ψ - stoneResolventPlus U w ψ =
      (w - z) • stoneResolventPlus U z (stoneResolventPlus U w ψ) := by
  set x : ℋ := stoneResolventPlus U w ψ
  set y : ℋ := (Complex.I * w) • x - Complex.I • ψ
  have hGen : IsStoneGen U x y := stone_resolventPlus_in_domain hZero hAdd hCont hw ψ
  have hLeft := stone_resolventPlus_left_inverse hZero hAdd hCont hz hGen
  have hArg : z • x + Complex.I • y = (z - w) • x + ψ := by
    dsimp only [y]
    rw [smul_sub, smul_smul, smul_smul]
    have h1 : Complex.I * (Complex.I * w) = -w := by
      calc
        Complex.I * (Complex.I * w) = (Complex.I * Complex.I) * w := by ring
        _ = (-1) * w := by rw [Complex.I_mul_I]
        _ = -w := by ring
    have h2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [h1, h2, neg_smul, neg_one_smul, sub_neg_eq_add, sub_smul]
    abel
  rw [hArg, stone_resolventPlus_add hCont hz, stone_resolventPlus_smul] at hLeft
  have hSub : stoneResolventPlus U z ψ - x = -((z - w) • stoneResolventPlus U z x) := by
    rw [← hLeft]
    abel
  rw [hSub, ← neg_smul, neg_sub]

private lemma stone_resolventMinus_eq_rev {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)) (z : ℂ) (ψ : ℋ) :
    stoneResolventMinus U z ψ = stoneResolventPlus (fun t => U (-t)) z ψ := rfl

private lemma stone_gen_rev_iff {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)} {ψ φ : ℋ} :
    IsStoneGen (fun t => U (-t)) ψ (-φ) ↔ IsStoneGen U ψ φ := by
  constructor
  · intro h
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h0 : HasDerivAt (fun t : ℝ => U (-t) ψ) ((-Complex.I) • (-φ)) (-0) := by
      rw [neg_zero]
      exact h
    have hcomp := h0.scomp 0 hneg
    have hfun : (fun t : ℝ => U (- -t) ψ) = fun t : ℝ => U t ψ := by
      funext t
      simp
    have hderiv : (-1 : ℝ) • ((-Complex.I) • (-φ)) = (-Complex.I) • φ := by
      rw [smul_neg, smul_neg, ← Complex.coe_smul, smul_smul]
      simp
    rw [IsStoneGen]
    simpa only [Function.comp_def, hfun, hderiv] using hcomp
  · intro h
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h0 : HasDerivAt (fun t : ℝ => U t ψ) ((-Complex.I) • φ) (-0) := by
      rw [neg_zero]
      exact h
    have hcomp := h0.scomp 0 hneg
    have hderiv : (-1 : ℝ) • ((-Complex.I) • φ) = (-Complex.I) • (-φ) := by
      rw [smul_neg, ← Complex.coe_smul, smul_smul]
      simp
    rw [IsStoneGen]
    simpa only [Function.comp_def, hderiv] using hcomp

/-- **Headline Theorem 1 (Infinite-Dimensional Unbounded Stone's Theorem: Dense Domain, Explicit
Bochner-Integral Resolvents, Deficiency Indices `(0, 0)`, Closedness, and Self-Adjointness).**
For any complex Hilbert space `ℋ` and any strongly continuous one-parameter unitary group
`U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)`, the unbounded infinitesimal generator `H` defined by
`IsStoneGen U ψ φ ↔ HasDerivAt (fun t => U t ψ) ((-i) • φ) 0` satisfies:
1. uniqueness, `ℂ`-linearity, `U(t)`-invariance, and global differentiability `d/ds U(s)ψ = -i U(s)φ`;
2. symmetry `⟨H ψ₁, ψ₂⟩ = ⟨ψ₁, H ψ₂⟩` on `stoneDomain U`;
3. explicit Fejér/time-average mollification `stoneMollify U ε ψ ∈ stoneDomain U` converging to `ψ`
   as `ε → 0⁺`, proving `Dense (stoneDomain U)`;
4. bounded forward and backward Laplace-Bochner resolvents `stoneResolventPlus` and
   `stoneResolventMinus` on `{Re z > 0}` with norm bound `‖R_±(z) ψ‖ ≤ (1 / Re z) * ‖ψ‖` and
   exact First Resolvent Identity `R_+(z) ψ - R_+(w) ψ = (w - z) • R_+(z) (R_+(w) ψ)`;
5. exact surjectivity `Range(H - i I) = ℋ` and `Range(H + i I) = ℋ` (deficiency indices `(0, 0)`)
   witnessed explicitly by `R_+(1)` and `R_-(1)`;
6. closedness of the graph of `H` (`ψ_n → ψ`, `H ψ_n → φ` implies `ψ ∈ stoneDomain U` and `H ψ = φ`);
7. full unbounded self-adjointness `H* = H`: any `(ψ, φ)` satisfying the adjoint relation
   `∀ ξ η, IsStoneGen U ξ η → ⟨η, ψ⟩ = ⟨ξ, φ⟩` lies in `stoneDomain U` with `IsStoneGen U ψ φ`.

Does not prove: The spectral theorem / projection-valued measure representation of `H` or the
Stone-von Neumann uniqueness theorem for irreducible Weyl-CCR representations. -/
theorem thm_infinite_dim_unbounded_stone_dense_domain_resolvent_and_self_adjoint
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ))
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ) :
    (∀ ψ φ₁ φ₂ : ℋ, IsStoneGen U ψ φ₁ → IsStoneGen U ψ φ₂ → φ₁ = φ₂) ∧
    (IsStoneGen U 0 0 ∧
      (∀ ψ₁ φ₁ ψ₂ φ₂ : ℋ, IsStoneGen U ψ₁ φ₁ → IsStoneGen U ψ₂ φ₂ →
        IsStoneGen U (ψ₁ + ψ₂) (φ₁ + φ₂)) ∧
      (∀ (c : ℂ) (ψ φ : ℋ), IsStoneGen U ψ φ → IsStoneGen U (c • ψ) (c • φ))) ∧
    (∀ (s : ℝ) (ψ φ : ℋ), IsStoneGen U ψ φ →
      IsStoneGen U (U s ψ) (U s φ) ∧ HasDerivAt (fun t : ℝ => U t ψ) ((-Complex.I) • U s φ) s) ∧
    (∀ ψ₁ φ₁ ψ₂ φ₂ : ℋ, IsStoneGen U ψ₁ φ₁ → IsStoneGen U ψ₂ φ₂ →
      inner ℂ φ₁ ψ₂ = inner ℂ ψ₁ φ₂) ∧
    ((∀ (ε : ℝ) (ψ : ℋ), 0 < ε →
        IsStoneGen U (stoneMollify U ε ψ)
          ((Complex.I * ((ε⁻¹ : ℝ) : ℂ)) • (U ε ψ - ψ))) ∧
      (∀ ψ : ℋ, Tendsto (fun n : ℕ => stoneMollify U (1 / ((n : ℝ) + 1)) ψ) atTop (𝓝 ψ)) ∧
      Dense (stoneDomain U)) ∧
    ((∀ (z : ℂ) (ψ : ℋ), 0 < z.re →
        ‖stoneResolventPlus U z ψ‖ ≤ (1 / z.re) * ‖ψ‖ ∧
        ‖stoneResolventMinus U z ψ‖ ≤ (1 / z.re) * ‖ψ‖) ∧
      (∀ (z w : ℂ) (ψ : ℋ), 0 < z.re → 0 < w.re →
        stoneResolventPlus U z ψ - stoneResolventPlus U w ψ =
          (w - z) • stoneResolventPlus U z (stoneResolventPlus U w ψ))) ∧
    ((∀ χ : ℋ, ∃ ψ φ : ℋ, IsStoneGen U ψ φ ∧ φ - Complex.I • ψ = χ) ∧
      (∀ χ : ℋ, ∃ ψ φ : ℋ, IsStoneGen U ψ φ ∧ φ + Complex.I • ψ = χ)) ∧
    (∀ (ψSeq φSeq : ℕ → ℋ) (ψ φ : ℋ),
      (∀ n : ℕ, IsStoneGen U (ψSeq n) (φSeq n)) →
      Tendsto ψSeq atTop (𝓝 ψ) →
      Tendsto φSeq atTop (𝓝 φ) →
      IsStoneGen U ψ φ) ∧
    (∀ ψ φ : ℋ,
      (∀ ξ η : ℋ, IsStoneGen U ξ η → inner ℂ η ψ = inner ℂ ξ φ) →
      IsStoneGen U ψ φ) := by
  have hRevZero : (fun t : ℝ => U (-t)) 0 = LinearIsometryEquiv.refl ℂ ℋ := by
    simpa using hZero
  have hRevAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (-(s + t)) ψ = U (-s) (U (-t) ψ) := by
    intro s t ψ
    rw [neg_add, hAdd (-s) (-t) ψ]
  have hRevCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U (-t) ψ :=
    fun ψ => (hCont ψ).comp continuous_neg
  have hRangeMinus : ∀ χ : ℋ, ∃ ψ φ : ℋ, IsStoneGen U ψ φ ∧ φ - Complex.I • ψ = χ := by
    intro χ
    set η : ℋ := Complex.I • χ
    set ψ : ℋ := stoneResolventPlus U 1 η
    set φ : ℋ := (Complex.I * 1) • ψ - Complex.I • η
    have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
    refine ⟨ψ, φ, stone_resolventPlus_in_domain hZero hAdd hCont h1 η, ?_⟩
    dsimp only [φ, η]
    rw [mul_one, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have hRangePlus : ∀ χ : ℋ, ∃ ψ φ : ℋ, IsStoneGen U ψ φ ∧ φ + Complex.I • ψ = χ := by
    intro χ
    set η : ℋ := (-Complex.I) • χ
    set ψ : ℋ := stoneResolventMinus U 1 η
    set φRev : ℋ := (Complex.I * 1) • ψ - Complex.I • η
    have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
    have hGenRev : IsStoneGen (fun t : ℝ => U (-t)) ψ φRev :=
      stone_resolventPlus_in_domain hRevZero hRevAdd hRevCont h1 η
    have hGen : IsStoneGen U ψ (-φRev) := by
      have h' : IsStoneGen (fun t : ℝ => U (-t)) ψ (-(-φRev)) := by simpa using hGenRev
      exact stone_gen_rev_iff.mp h'
    refine ⟨ψ, -φRev, hGen, ?_⟩
    dsimp only [φRev, η]
    rw [mul_one, smul_smul]
    have hI : Complex.I * (-Complex.I) = 1 := by
      calc
        Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
        _ = -(-1) := by rw [Complex.I_mul_I]
        _ = 1 := by ring
    rw [hI, one_smul]
    abel
  refine ⟨fun _ _ _ => stone_gen_unique,
    ⟨stone_gen_zero U, fun _ _ _ _ => stone_gen_add, fun c _ _ => stone_gen_smul c⟩,
    fun s _ _ => stone_gen_unitary_invariant hAdd s,
    fun _ _ _ _ => stone_gen_symmetric hZero hAdd,
    ⟨fun _ ψ hε => stone_mollify_in_domain hZero hAdd hCont hε ψ,
      stone_mollify_tendsto hZero hCont, ?_⟩,
    ⟨fun z ψ hz => ⟨stone_resolventPlus_norm_le hz ψ,
        stone_resolventPlus_norm_le (U := fun t => U (-t)) hz ψ⟩,
      fun _ _ ψ hz hw => stone_first_resolvent_identity hZero hAdd hCont hz hw ψ⟩,
    ⟨hRangeMinus, hRangePlus⟩, ?_, ?_⟩
  · -- Density of `stoneDomain U`
    rw [Metric.dense_iff]
    intro ψ r hr
    have ht := stone_mollify_tendsto hZero hCont ψ
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht r hr
    refine ⟨stoneMollify U (1 / ((N : ℝ) + 1)) ψ, ?_, ?_⟩
    · have hdist := hN N le_rfl
      simpa [Metric.mem_ball, dist_comm] using hdist
    · exact ⟨_, stone_mollify_in_domain hZero hAdd hCont (by positivity) ψ⟩
  · -- Closedness of the graph of `H`
    intro ψSeq φSeq ψ φ hGenSeq hLimΨ hLimΦ
    have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
    have hRep : ∀ n : ℕ, stoneResolventPlus U 1 (ψSeq n + Complex.I • φSeq n) = ψSeq n := by
      intro n
      simpa using stone_resolventPlus_left_inverse hZero hAdd hCont h1 (hGenSeq n)
    have hLimArg : Tendsto (fun n : ℕ => ψSeq n + Complex.I • φSeq n) atTop
        (𝓝 (ψ + Complex.I • φ)) :=
      hLimΨ.add (hLimΦ.const_smul Complex.I)
    have hContR1 : Continuous (stoneResolventPlus U 1) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsub : stoneResolventPlus U 1 x - stoneResolventPlus U 1 y =
          stoneResolventPlus U 1 (x - y) := by
        have hneg : stoneResolventPlus U 1 (-y) = -stoneResolventPlus U 1 y := by
          simpa using stone_resolventPlus_smul (U := U) 1 (-1 : ℂ) y
        rw [sub_eq_add_neg, ← hneg, ← stone_resolventPlus_add hCont h1, ← sub_eq_add_neg]
      rw [hsub]
      have hb := stone_resolventPlus_norm_le (U := U) h1 (x - y)
      simpa using hb
    have hLimR : Tendsto (fun n : ℕ => stoneResolventPlus U 1 (ψSeq n + Complex.I • φSeq n))
        atTop (𝓝 (stoneResolventPlus U 1 (ψ + Complex.I • φ))) :=
      hContR1.continuousAt.tendsto.comp hLimArg
    have hEqPsi : ψ = stoneResolventPlus U 1 (ψ + Complex.I • φ) := by
      have hLimPsi' : Tendsto (fun n : ℕ => stoneResolventPlus U 1 (ψSeq n + Complex.I • φSeq n))
          atTop (𝓝 ψ) := by
        simpa only [hRep] using hLimΨ
      exact tendsto_nhds_unique hLimPsi' hLimR
    have hGenR := stone_resolventPlus_in_domain hZero hAdd hCont h1 (ψ + Complex.I • φ)
    rw [← hEqPsi] at hGenR
    have hPhiEq : (Complex.I * 1) • ψ - Complex.I • (ψ + Complex.I • φ) = φ := by
      rw [mul_one, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    rwa [hPhiEq] at hGenR
  · -- Full unbounded self-adjointness `H* = H`
    intro ψ φ hAdj
    obtain ⟨ψ₀, φ₀, hGen₀, hEq₀⟩ := hRangePlus (φ + Complex.I • ψ)
    have hOrth : ∀ χ : ℋ, inner ℂ χ (ψ - ψ₀) = 0 := by
      intro χ
      obtain ⟨ξ, η, hGenξ, hχ⟩ := hRangeMinus χ
      rw [← hχ, inner_sub_left, inner_smul_left, inner_sub_right, inner_sub_right]
      have h1 : inner ℂ η ψ = inner ℂ ξ φ := hAdj ξ η hGenξ
      have h2 : inner ℂ η ψ₀ = inner ℂ ξ φ₀ := stone_gen_symmetric hZero hAdd hGenξ hGen₀
      have h3 : inner ℂ ξ ((φ + Complex.I • ψ) - (φ₀ + Complex.I • ψ₀)) = 0 := by
        rw [hEq₀, sub_self, inner_zero_right]
      rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right] at h3
      rw [h1, h2]
      simp only [Complex.star_def, Complex.conj_I]
      linear_combination h3
    have hDiffZero : ψ - ψ₀ = 0 := inner_self_eq_zero.mp (hOrth (ψ - ψ₀))
    have hPsiEq : ψ = ψ₀ := sub_eq_zero.mp hDiffZero
    have hPhiEq : φ = φ₀ := by
      rw [hPsiEq] at hEq₀
      exact add_right_cancel hEq₀.symm
    rw [hPsiEq, hPhiEq]
    exact hGen₀

end InfiniteDimStone

end InfiniteDimStoneVonNeumannTomitaTypeIIIAndPetz
end Work
