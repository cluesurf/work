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
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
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

/-- Umegaki quantum relative entropy `D(ρ ‖ σ) = Re Tr(ρ (log ρ - log σ))` for finite-dimensional
positive definite density matrices. -/
def relEnt {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  (ρ * (matLog ρ - matLog σ)).trace.re

/-- Faithful GNS inner product `⟨A, B⟩_ρ = Tr(ρ Aᴴ B)` on `Matrix n n ℂ`. -/
def gnsInner {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) (A B : Matrix n n ℂ) : ℂ :=
  (ρ * Aᴴ * B).trace

/-- Antilinear Tomita involution `S(A) = Aᴴ` on the GNS representation of `Matrix n n ℂ`. -/
def tomitaS {n : Type*} (A : Matrix n n ℂ) : Matrix n n ℂ :=
  Aᴴ

/-- Complex powers of the Tomita modular operator `Δ^z(A) = ρ^z A ρ^{-z}` for `ρ.PosDef`. -/
def tomitaDelta {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (z : ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  matPow ρ hρ z * A * matPow ρ hρ (-z)

/-- Antilinear Tomita-Takesaki modular conjugation `J(A) = ρ^{1/2} Aᴴ ρ^{-1/2}` on the GNS space. -/
def tomitaJ {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  matPow ρ hρ (1 / 2) * Aᴴ * matPow ρ hρ (-1 / 2)

/-- Left multiplication operator `L_A(X) = A X` in the GNS representation. -/
def leftMul {n : Type*} [Fintype n] (A X : Matrix n n ℂ) : Matrix n n ℂ :=
  A * X

/-- Right multiplication operator `R_A(X) = X A` spanning the commutant `M'`. -/
def rightMul {n : Type*} [Fintype n] (A X : Matrix n n ℂ) : Matrix n n ℂ :=
  X * A

/-- Eigenvalue weight `λ^{wt(x)} / (1 + λ)^N` of the `N`-qubit Powers product state `ρ_λ^{(N)}`. -/
def powersWeight (lam : ℝ) {N : ℕ} (x : Fin N → Bool) : ℝ :=
  lam ^ (Finset.univ.filter fun i : Fin N => x i = true).card / (1 + lam) ^ N

/-- Diagonal `N`-qubit Powers Type `III_λ` product state `ρ_λ^{(N)}` on `Fin N → Bool`. -/
def powersState (lam : ℝ) (N : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun x => (powersWeight lam x : ℂ)

/-- Single-mode bosonic Bogoliubov squeezing matrix `[[cosh r, sinh r], [sinh r, cosh r]]`. -/
def bogoMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh r, Real.sinh r; Real.sinh r, Real.cosh r]

/-- Canonical `2 × 2` symplectic form `J = [[0, 1], [-1, 0]]` encoding bosonic CCR. -/
def symplecticJ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- `N`-mode bosonic Bogoliubov vacuum overlap `∏_{k < N} (cosh r_k)⁻¹`. -/
def bogoOverlap (r : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, (Real.cosh (r k))⁻¹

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
      exact HasDerivAt.scomp (h := fun t : ℝ => t - s) s hInv' hshift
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
    (ε : ℝ) (ψ : ℋ) :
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
  rw [hVal] at hdProd
  exact hdProd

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
    calc
      stoneResolventPlus U z ψ - x
          = stoneResolventPlus U z ψ -
              ((z - w) • stoneResolventPlus U z x + stoneResolventPlus U z ψ) := by
            conv_lhs => rw [← hLeft]
      _ = -((z - w) • stoneResolventPlus U z x) := by abel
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
    ⟨fun ε ψ _ => stone_mollify_in_domain hZero hAdd hCont ε ψ,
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
    · exact ⟨_, stone_mollify_in_domain hZero hAdd hCont (1 / ((N : ℝ) + 1)) ψ⟩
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
      simp only [Complex.conj_I]
      linear_combination h3
    have hDiffZero : ψ - ψ₀ = 0 := inner_self_eq_zero.mp (hOrth (ψ - ψ₀))
    have hPsiEq : ψ = ψ₀ := sub_eq_zero.mp hDiffZero
    have hPhiEq : φ = φ₀ := by
      rw [hPsiEq] at hEq₀
      exact add_right_cancel hEq₀.symm
    rw [hPsiEq, hPhiEq]
    exact hGen₀

end InfiniteDimStone

/-! ## Section 3: Data Processing Inequality and Petz Relative-Entropy Equality Sufficiency -/

section PetzRelativeEntropy

private lemma unitary_mul_conjTranspose_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U

private lemma conjTranspose_mul_unitary_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private lemma hermitian_spectral_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Function.comp_def, star_eq_conjTranspose] using h

private lemma matPow_add_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (z w : ℂ) :
    matPow ρ hρ (z + w) = matPow ρ hρ z * matPow ρ hρ w := by
  unfold matPow
  set U := hρ.isHermitian.eigenvectorUnitary
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := conjTranspose_mul_unitary_eq_one U
  calc
    (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => Complex.exp ((z + w) * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
        (U : Matrix n n ℂ)ᴴ
        = (U : Matrix n n ℂ) *
            (Matrix.diagonal (fun i => Complex.exp (z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
              Matrix.diagonal (fun i => Complex.exp (w * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ)))) *
            (U : Matrix n n ℂ)ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          apply congr_arg Matrix.diagonal
          funext i
          rw [add_mul, Complex.exp_add]
    _ = (U : Matrix n n ℂ) *
          Matrix.diagonal (fun i => Complex.exp (z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => Complex.exp (w * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
          (U : Matrix n n ℂ)ᴴ := by
          rw [hU]
          simp only [Matrix.mul_assoc, mul_one]
    _ = ((U : Matrix n n ℂ) *
          Matrix.diagonal (fun i => Complex.exp (z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
          (U : Matrix n n ℂ)ᴴ) *
        ((U : Matrix n n ℂ) *
          Matrix.diagonal (fun i => Complex.exp (w * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
          (U : Matrix n n ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]

private lemma matPow_zero_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ 0 = 1 := by
  unfold matPow
  simp only [zero_mul, Complex.exp_zero, Matrix.diagonal_one, mul_one]
  exact unitary_mul_conjTranspose_eq_one hρ.isHermitian.eigenvectorUnitary

private lemma matPow_one_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ 1 = ρ := by
  unfold matPow
  have hdiag :
      Matrix.diagonal (fun i => Complex.exp (1 * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) =
        Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) := by
    congr 1
    ext i
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (hρ.eigenvalues_pos i)]
  rw [hdiag]
  exact (hermitian_spectral_eq hρ.isHermitian).symm

private lemma matPow_real_conjTranspose_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (r : ℝ) :
    (matPow ρ hρ (r : ℂ))ᴴ = matPow ρ hρ (r : ℂ) := by
  unfold matPow
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc]
  congr 2
  apply congr_arg Matrix.diagonal
  funext i
  rw [Pi.star_apply, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.star_def,
    Complex.conj_ofReal]

private lemma matPow_half_conjTranspose_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    (matPow ρ hρ (1 / 2))ᴴ = matPow ρ hρ (1 / 2) := by
  have h : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [← h]
  exact matPow_real_conjTranspose_local ρ hρ (1 / 2)

private lemma matPow_neg_half_conjTranspose_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    (matPow ρ hρ (-1 / 2))ᴴ = matPow ρ hρ (-1 / 2) := by
  have h : ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by norm_num
  rw [← h]
  exact matPow_real_conjTranspose_local ρ hρ (-1 / 2)

private lemma matPow_neg_one_conjTranspose_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    (matPow ρ hρ (-1))ᴴ = matPow ρ hρ (-1) := by
  have h : ((-1 : ℝ) : ℂ) = (-1 : ℂ) := by norm_num
  rw [← h]
  exact matPow_real_conjTranspose_local ρ hρ (-1)

private lemma matPow_half_mul_half_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ (1 / 2) * matPow ρ hρ (1 / 2) = ρ := by
  rw [← matPow_add_local]
  have h : (1 / 2 : ℂ) + 1 / 2 = 1 := by ring
  rw [h, matPow_one_local]

private lemma matPow_half_mul_neg_half_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ (1 / 2) * matPow ρ hρ (-1 / 2) = 1 := by
  rw [← matPow_add_local]
  have h : (1 / 2 : ℂ) + -1 / 2 = 0 := by ring
  rw [h, matPow_zero_local]

private lemma matPow_neg_half_mul_half_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ (-1 / 2) * matPow ρ hρ (1 / 2) = 1 := by
  rw [← matPow_add_local]
  have h : (-1 / 2 : ℂ) + 1 / 2 = 0 := by ring
  rw [h, matPow_zero_local]

private lemma matPow_neg_one_mul_self_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ (-1) * ρ = 1 := by
  calc
    matPow ρ hρ (-1) * ρ = matPow ρ hρ (-1) * matPow ρ hρ 1 := by rw [matPow_one_local]
    _ = matPow ρ hρ ((-1 : ℂ) + 1) := (matPow_add_local ρ hρ (-1) 1).symm
    _ = matPow ρ hρ 0 := by congr 1; ring
    _ = 1 := matPow_zero_local ρ hρ

private lemma matPow_self_mul_neg_one_local {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    ρ * matPow ρ hρ (-1) = 1 := by
  calc
    ρ * matPow ρ hρ (-1) = matPow ρ hρ 1 * matPow ρ hρ (-1) := by rw [matPow_one_local]
    _ = matPow ρ hρ ((1 : ℂ) + (-1 : ℂ)) := (matPow_add_local ρ hρ 1 (-1)).symm
    _ = matPow ρ hρ 0 := by congr 1; ring
    _ = 1 := matPow_zero_local ρ hρ

private lemma matPow_neg_one_eq_diag_inv {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ (-1) =
      (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hρ.isHermitian.eigenvalues i)⁻¹ : ℂ)) *
        (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  unfold matPow
  congr 2
  apply congr_arg Matrix.diagonal
  funext i
  rw [neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (hρ.eigenvalues_pos i)]

private lemma matPow_half_eq_diag_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ (1 / 2) =
      (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (Real.sqrt (hρ.isHermitian.eigenvalues i) : ℂ)) *
        (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  unfold matPow
  congr 2
  apply congr_arg Matrix.diagonal
  funext i
  have hpos := hρ.eigenvalues_pos i
  have hcast : (1 / 2 : ℂ) * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ) =
      (((1 / 2 : ℝ) * Real.log (hρ.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]

private def hsInner {n : Type*} [Fintype n] (A B : Matrix n n ℂ) : ℂ :=
  (Aᴴ * B).trace

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

private lemma mul_star_self_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

private lemma hsInner_conj_symm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    hsInner B A = star (hsInner A B) := by
  unfold hsInner
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma hsInner_self_re_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    (Aᴴ * A).trace.re = ∑ j : n, ∑ i : m, Complex.normSq (A i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private lemma hsInner_self_re_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ (Aᴴ * A).trace.re := by
  rw [hsInner_self_re_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma hsInner_self_re_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    (Aᴴ * A).trace.re = 0 ↔ A = 0 := by
  rw [hsInner_self_re_eq_sum]
  constructor
  · intro h
    have h1 : ∀ j ∈ (Finset.univ : Finset n), ∑ i : m, Complex.normSq (A i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).mp h
    ext i j
    have h2 : ∀ i ∈ (Finset.univ : Finset m), Complex.normSq (A i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp
        (h1 j (Finset.mem_univ j))
    exact Complex.normSq_eq_zero.mp (h2 i (Finset.mem_univ i))
  · intro h
    subst h
    simp

private lemma trace_posDef_mul_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {τ : Matrix n n ℂ} (hτ : τ.PosDef) (A : Matrix m n ℂ) :
    0 ≤ (τ * (Aᴴ * A)).trace.re ∧ ((τ * (Aᴴ * A)).trace.re = 0 ↔ A = 0) := by
  set S := matPow τ hτ (1 / 2)
  have hS : S * S = τ := matPow_half_mul_half_local τ hτ
  have hSH : Sᴴ = S := matPow_half_conjTranspose_local τ hτ
  have hEq : (τ * (Aᴴ * A)).trace = ((A * S)ᴴ * (A * S)).trace := by
    calc
      (τ * (Aᴴ * A)).trace = ((S * S) * (Aᴴ * A)).trace := by rw [hS]
      _ = (S * (Aᴴ * A * S)).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = ((A * S)ᴴ * (A * S)).trace := by
          rw [Matrix.conjTranspose_mul, hSH]
          simp only [Matrix.mul_assoc]
  rw [hEq]
  refine ⟨hsInner_self_re_nonneg (A * S), ?_⟩
  rw [hsInner_self_re_eq_zero_iff]
  constructor
  · intro hAS
    calc
      A = A * (S * matPow τ hτ (-1 / 2)) := by
            rw [matPow_half_mul_neg_half_local, Matrix.mul_one]
      _ = (A * S) * matPow τ hτ (-1 / 2) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hAS, Matrix.zero_mul]
  · intro hA
    rw [hA, Matrix.zero_mul]

private lemma krausAdjoint_conjTranspose {m n : Type*} [Fintype m] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (Z : Matrix m m ℂ) :
    (krausAdjoint K Z)ᴴ = krausAdjoint K Zᴴ := by
  simp only [krausAdjoint, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma krausChannel_trace_adjoint {m n : Type*} [Fintype m] [Fintype n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    (krausChannel K X * Y).trace = (X * krausAdjoint K Y).trace := by
  simp only [krausChannel, krausAdjoint, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    (K a * X * (K a)ᴴ * Y).trace = (K a * (X * (K a)ᴴ * Y)).trace := by simp only [Matrix.mul_assoc]
    _ = ((X * (K a)ᴴ * Y) * K a).trace := Matrix.trace_mul_comm _ _
    _ = (X * ((K a)ᴴ * Y * K a)).trace := by simp only [Matrix.mul_assoc]

private lemma krausChannel_trace_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1) (X : Matrix n n ℂ) :
    (krausChannel K X).trace = X.trace := by
  have h := krausChannel_trace_adjoint K X (1 : Matrix m m ℂ)
  have h1 : krausAdjoint K (1 : Matrix m m ℂ) = 1 := by
    simpa [krausAdjoint] using hTP
  simpa [h1] using h

private lemma krausAdjoint_kadison_schwarz_identity {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {k : ℕ} (K : Fin k → Matrix m n ℂ)
    (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1) (Z : Matrix m m ℂ) :
    krausAdjoint K (Zᴴ * Z) - (krausAdjoint K Z)ᴴ * krausAdjoint K Z =
      ∑ a : Fin k, (Z * K a - K a * krausAdjoint K Z)ᴴ * (Z * K a - K a * krausAdjoint K Z) := by
  set W := krausAdjoint K Z
  have hSum :
      ∑ a : Fin k, (Z * K a - K a * W)ᴴ * (Z * K a - K a * W) =
        ∑ a : Fin k, ((K a)ᴴ * Zᴴ * Z * K a - (K a)ᴴ * Zᴴ * K a * W -
          Wᴴ * (K a)ᴴ * Z * K a + Wᴴ * (K a)ᴴ * K a * W) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  rw [hSum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ a : Fin k, (K a)ᴴ * Zᴴ * Z * K a = krausAdjoint K (Zᴴ * Z) := by
    simp only [krausAdjoint, Matrix.mul_assoc]
  have h2 : ∑ a : Fin k, (K a)ᴴ * Zᴴ * K a * W = Wᴴ * W := by
    have hAdj : ∑ a : Fin k, (K a)ᴴ * Zᴴ * K a = Wᴴ := by
      rw [krausAdjoint_conjTranspose]
      rfl
    rw [← Finset.sum_mul, hAdj]
  have h3 : ∑ a : Fin k, Wᴴ * (K a)ᴴ * Z * K a = Wᴴ * W := by
    calc
      ∑ a : Fin k, Wᴴ * (K a)ᴴ * Z * K a
          = Wᴴ * ∑ a : Fin k, (K a)ᴴ * Z * K a := by
            simp only [Finset.mul_sum, Matrix.mul_assoc]
      _ = Wᴴ * W := rfl
  have h4 : ∑ a : Fin k, Wᴴ * (K a)ᴴ * K a * W = Wᴴ * W := by
    calc
      ∑ a : Fin k, Wᴴ * (K a)ᴴ * K a * W
          = Wᴴ * (∑ a : Fin k, (K a)ᴴ * K a) * W := by
            simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
      _ = Wᴴ * W := by rw [hTP, mul_one]
  rw [h1, h2, h3, h4]
  abel

private lemma krausAdjoint_kadison_schwarz_trace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {k : ℕ} (K : Fin k → Matrix m n ℂ)
    (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1) {τ : Matrix n n ℂ} (hτ : τ.PosDef)
    (Z : Matrix m m ℂ) :
    (τ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace.re ≤
      (krausChannel K τ * Zᴴ * Z).trace.re ∧
    ((τ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace.re =
        (krausChannel K τ * Zᴴ * Z).trace.re ↔
      ∀ a : Fin k, Z * K a = K a * krausAdjoint K Z) := by
  have hDiff :
      (krausChannel K τ * Zᴴ * Z).trace.re - (τ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace.re =
        ∑ a : Fin k,
          (τ * ((Z * K a - K a * krausAdjoint K Z)ᴴ *
            (Z * K a - K a * krausAdjoint K Z))).trace.re := by
    have h1 : (krausChannel K τ * Zᴴ * Z).trace = (τ * krausAdjoint K (Zᴴ * Z)).trace := by
      rw [Matrix.mul_assoc, krausChannel_trace_adjoint]
    have h2 :
        (τ * krausAdjoint K (Zᴴ * Z)).trace - (τ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace =
          (τ * (krausAdjoint K (Zᴴ * Z) - (krausAdjoint K Z)ᴴ * krausAdjoint K Z)).trace := by
      rw [mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    calc
      (krausChannel K τ * Zᴴ * Z).trace.re - (τ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace.re
          = ((τ * krausAdjoint K (Zᴴ * Z)).trace -
              (τ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace).re := by
            rw [h1, Complex.sub_re]
      _ = (τ * (krausAdjoint K (Zᴴ * Z) - (krausAdjoint K Z)ᴴ * krausAdjoint K Z)).trace.re := by
            rw [h2]
      _ = (τ * ∑ a : Fin k, (Z * K a - K a * krausAdjoint K Z)ᴴ *
              (Z * K a - K a * krausAdjoint K Z)).trace.re := by
            rw [krausAdjoint_kadison_schwarz_identity K hTP Z]
      _ = ∑ a : Fin k,
            (τ * ((Z * K a - K a * krausAdjoint K Z)ᴴ *
              (Z * K a - K a * krausAdjoint K Z))).trace.re := by
            rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hTermNN : ∀ a : Fin k,
      0 ≤ (τ * ((Z * K a - K a * krausAdjoint K Z)ᴴ *
        (Z * K a - K a * krausAdjoint K Z))).trace.re :=
    fun a => (trace_posDef_mul_conjTranspose_mul hτ _).1
  have hDiffNN : 0 ≤ (krausChannel K τ * Zᴴ * Z).trace.re -
      (τ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace.re := by
    rw [hDiff]
    exact Finset.sum_nonneg fun a _ => hTermNN a
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hEq a
    have hZero : ∑ b : Fin k,
        (τ * ((Z * K b - K b * krausAdjoint K Z)ᴴ *
          (Z * K b - K b * krausAdjoint K Z))).trace.re = 0 := by
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hTermNN b).mp hZero
    have ha := hall a (Finset.mem_univ a)
    exact sub_eq_zero.mp ((trace_posDef_mul_conjTranspose_mul hτ _).2.mp ha)
  · intro hAll
    have hZero : ∑ a : Fin k,
        (τ * ((Z * K a - K a * krausAdjoint K Z)ᴴ *
          (Z * K a - K a * krausAdjoint K Z))).trace.re = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hAll a, sub_self, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.trace_zero, Complex.zero_re]
    linarith

private def relDelta {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hσ : σ.PosDef) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ρ * X * matPow σ hσ (-1)

private def relDeltaInv {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) (s : ℝ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let Q : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  U * Matrix.of (fun i j =>
    (((hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j + s : ℝ) : ℂ)⁻¹) *
      (Uᴴ * X * Q) i j) * Qᴴ

private lemma relDelta_coords {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) (X : Matrix n n ℂ) :
    let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
    let Q : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
    Uᴴ * relDelta ρ σ hσ X * Q =
      Matrix.of fun i j =>
        ((hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j : ℝ) : ℂ) *
          (Uᴴ * X * Q) i j := by
  intro U Q
  have hUHU : Uᴴ * U = 1 := conjTranspose_mul_unitary_eq_one hρ.isHermitian.eigenvectorUnitary
  have hQHQ : Qᴴ * Q = 1 := conjTranspose_mul_unitary_eq_one hσ.isHermitian.eigenvectorUnitary
  have hρEq := hermitian_spectral_eq hρ.isHermitian
  have hσInv := matPow_neg_one_eq_diag_inv σ hσ
  have hProd :
      Uᴴ * relDelta ρ σ hσ X * Q =
        Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) *
          (Uᴴ * X * Q) *
          Matrix.diagonal (fun j => ((hσ.isHermitian.eigenvalues j)⁻¹ : ℂ)) := by
    unfold relDelta
    calc
      Uᴴ * (ρ * X * matPow σ hσ (-1)) * Q
          = Uᴴ *
              ((U * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) * Uᴴ) * X *
                (Q * Matrix.diagonal (fun j => ((hσ.isHermitian.eigenvalues j)⁻¹ : ℂ)) * Qᴴ)) *
              Q := by
            rw [← hρEq, ← hσInv]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) *
            (Uᴴ * X * Q) *
            Matrix.diagonal (fun j => ((hσ.isHermitian.eigenvalues j)⁻¹ : ℂ)) * (Qᴴ * Q) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) *
            (Uᴴ * X * Q) *
            Matrix.diagonal (fun j => ((hσ.isHermitian.eigenvalues j)⁻¹ : ℂ)) := by
            rw [hUHU, hQHQ, one_mul, mul_one]
  rw [hProd]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Complex.ofReal_div]
  ring

private lemma relDeltaInv_coords {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) (s : ℝ) (X : Matrix n n ℂ) :
    let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
    let Q : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
    Uᴴ * relDeltaInv ρ σ hρ hσ s X * Q =
      Matrix.of fun i j =>
        (((hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j + s : ℝ) : ℂ)⁻¹) *
          (Uᴴ * X * Q) i j := by
  intro U Q
  have hUHU : Uᴴ * U = 1 := conjTranspose_mul_unitary_eq_one hρ.isHermitian.eigenvectorUnitary
  have hQHQ : Qᴴ * Q = 1 := conjTranspose_mul_unitary_eq_one hσ.isHermitian.eigenvectorUnitary
  unfold relDeltaInv
  calc
    Uᴴ * (U * Matrix.of (fun i j =>
        (((hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j + s : ℝ) : ℂ)⁻¹) *
          (Uᴴ * X * Q) i j) * Qᴴ) * Q
        = (Uᴴ * U) * Matrix.of (fun i j =>
            (((hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j + s : ℝ) : ℂ)⁻¹) *
              (Uᴴ * X * Q) i j) * (Qᴴ * Q) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.of fun i j =>
          (((hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j + s : ℝ) : ℂ)⁻¹) *
            (Uᴴ * X * Q) i j := by
          rw [hUHU, hQHQ, one_mul, mul_one]

private lemma relDelta_add_smul_inv {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) {s : ℝ} (hs : 0 < s)
    (X : Matrix n n ℂ) :
    relDelta ρ σ hσ (relDeltaInv ρ σ hρ hσ s X) + (s : ℂ) • relDeltaInv ρ σ hρ hσ s X = X := by
  set U : Matrix n n ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set Q : Matrix n n ℂ := ↑hσ.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose_eq_one hρ.isHermitian.eigenvectorUnitary
  have hQQ : Q * Qᴴ = 1 := unitary_mul_conjTranspose_eq_one hσ.isHermitian.eigenvectorUnitary
  have hMid :
      Uᴴ * (relDelta ρ σ hσ (relDeltaInv ρ σ hρ hσ s X) +
        (s : ℂ) • relDeltaInv ρ σ hρ hσ s X) * Q = Uᴴ * X * Q := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [relDelta_coords ρ σ hρ hσ, relDeltaInv_coords ρ σ hρ hσ s]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    set r : ℝ := hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j
    have hrPos : 0 < r := div_pos (hρ.eigenvalues_pos i) (hσ.eigenvalues_pos j)
    have hNe : ((r + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    calc
      (r : ℂ) * (((r + s : ℝ) : ℂ)⁻¹ * (Uᴴ * X * Q) i j) +
          (s : ℂ) * (((r + s : ℝ) : ℂ)⁻¹ * (Uᴴ * X * Q) i j)
          = (((r + s : ℝ) : ℂ) * ((r + s : ℝ) : ℂ)⁻¹) * (Uᴴ * X * Q) i j := by
            push_cast
            ring
      _ = (Uᴴ * X * Q) i j := by rw [mul_inv_cancel₀ hNe, one_mul]
  calc
    relDelta ρ σ hσ (relDeltaInv ρ σ hρ hσ s X) + (s : ℂ) • relDeltaInv ρ σ hρ hσ s X
        = U * (Uᴴ * (relDelta ρ σ hσ (relDeltaInv ρ σ hρ hσ s X) +
            (s : ℂ) • relDeltaInv ρ σ hρ hσ s X) * Q) * Qᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U, hUU, one_mul, hQQ, Matrix.mul_one]
    _ = U * (Uᴴ * X * Q) * Qᴴ := by rw [hMid]
    _ = X := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U, hUU, one_mul, hQQ, Matrix.mul_one]

private lemma hsInner_unitary_coords {n : Type*} [Fintype n] [DecidableEq n]
    (U Q : Matrix.unitaryGroup n ℂ) (X Y : Matrix n n ℂ) :
    hsInner X Y =
      ∑ i : n, ∑ j : n, star (((U : Matrix n n ℂ)ᴴ * X * (Q : Matrix n n ℂ)) i j) *
        ((U : Matrix n n ℂ)ᴴ * Y * (Q : Matrix n n ℂ)) i j := by
  have hUU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := unitary_mul_conjTranspose_eq_one U
  have hQQ : (Q : Matrix n n ℂ) * (Q : Matrix n n ℂ)ᴴ = 1 := unitary_mul_conjTranspose_eq_one Q
  have hTr :
      hsInner X Y =
        (((U : Matrix n n ℂ)ᴴ * X * (Q : Matrix n n ℂ))ᴴ *
          ((U : Matrix n n ℂ)ᴴ * Y * (Q : Matrix n n ℂ))).trace := by
    unfold hsInner
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      (Xᴴ * Y).trace = (Xᴴ * ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * Y *
          ((Q : Matrix n n ℂ) * (Q : Matrix n n ℂ)ᴴ)).trace := by
            rw [hUU, hQQ, Matrix.mul_one, Matrix.mul_one]
      _ = ((Xᴴ * (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ * Y * (Q : Matrix n n ℂ)) *
            (Q : Matrix n n ℂ)ᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Q : Matrix n n ℂ)ᴴ * (Xᴴ * (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ * Y *
            (Q : Matrix n n ℂ))).trace := Matrix.trace_mul_comm _ _
      _ = ((Q : Matrix n n ℂ)ᴴ * (Xᴴ * (U : Matrix n n ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * Y * (Q : Matrix n n ℂ))).trace := by
            simp only [Matrix.mul_assoc]
  rw [hTr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private lemma hsInner_relDelta_add_smul_coords {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) (s : ℝ) (X Y : Matrix n n ℂ) :
    let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
    let Q : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
    hsInner X (relDelta ρ σ hσ Y + (s : ℂ) • Y) =
      ∑ i : n, ∑ j : n,
        ((hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j + s : ℝ) : ℂ) *
          (star ((Uᴴ * X * Q) i j) * (Uᴴ * Y * Q) i j) := by
  intro U Q
  rw [hsInner_unitary_coords hρ.isHermitian.eigenvectorUnitary hσ.isHermitian.eigenvectorUnitary]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hY : Uᴴ * (relDelta ρ σ hσ Y + (s : ℂ) • Y) * Q =
      Uᴴ * relDelta ρ σ hσ Y * Q + (s : ℂ) • (Uᴴ * Y * Q) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hY, relDelta_coords ρ σ hρ hσ Y]
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma hsInner_relDelta_add_smul_symm {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) (s : ℝ) (X Y : Matrix n n ℂ) :
    hsInner (relDelta ρ σ hσ X + (s : ℂ) • X) Y =
      hsInner X (relDelta ρ σ hσ Y + (s : ℂ) • Y) := by
  rw [hsInner_conj_symm,
    hsInner_relDelta_add_smul_coords ρ σ hρ hσ s Y X,
    hsInner_relDelta_add_smul_coords ρ σ hρ hσ s X Y]
  simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma hsInner_relDelta_add_smul_pos {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) {s : ℝ} (hs : 0 < s)
    (X : Matrix n n ℂ) :
    0 ≤ (hsInner X (relDelta ρ σ hσ X + (s : ℂ) • X)).re ∧
    ((hsInner X (relDelta ρ σ hσ X + (s : ℂ) • X)).re = 0 ↔ X = 0) := by
  set U : Matrix n n ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set Q : Matrix n n ℂ := ↑hσ.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose_eq_one hρ.isHermitian.eigenvectorUnitary
  have hQQ : Q * Qᴴ = 1 := unitary_mul_conjTranspose_eq_one hσ.isHermitian.eigenvectorUnitary
  have hRe :
      (hsInner X (relDelta ρ σ hσ X + (s : ℂ) • X)).re =
        ∑ i : n, ∑ j : n,
          (hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j + s) *
            Complex.normSq ((Uᴴ * X * Q) i j) := by
    rw [hsInner_relDelta_add_smul_coords ρ σ hρ hσ s X X]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (((hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j + s : ℝ) : ℂ) *
        (star ((Uᴴ * X * Q) i j) * (Uᴴ * X * Q) i j)).re = _
    rw [star_mul_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hCoefPos : ∀ i j : n,
      0 < hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j + s := fun i j =>
    add_pos (div_pos (hρ.eigenvalues_pos i) (hσ.eigenvalues_pos j)) hs
  rw [hRe]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hCoefPos i j).le (Complex.normSq_nonneg _), ?_⟩
  constructor
  · intro hZero
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (hCoefPos i j).le (Complex.normSq_nonneg _)).mp hZero
    have hEntryZero : Uᴴ * X * Q = 0 := by
      ext i j
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hCoefPos i j).le (Complex.normSq_nonneg _)).mp (h1 i (Finset.mem_univ i))
      have h3 := h2 j (Finset.mem_univ j)
      have hns := (mul_eq_zero.mp h3).resolve_left (hCoefPos i j).ne'
      exact Complex.normSq_eq_zero.mp hns
    calc
      X = U * (Uᴴ * X * Q) * Qᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U, hUU, one_mul, hQQ, Matrix.mul_one]
      _ = 0 := by rw [hEntryZero, Matrix.mul_zero, Matrix.zero_mul]
  · intro hX
    subst hX
    simp

private def petzV {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (Y : Matrix m m ℂ) : Matrix n n ℂ :=
  krausAdjoint K (Y * matPow (krausChannel K σ) hΦσ (-1 / 2)) * matPow σ hσ (1 / 2)

private lemma petzV_ref {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {k : ℕ} (K : Fin k → Matrix m n ℂ) (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1)
    (σ : Matrix n n ℂ) (hσ : σ.PosDef) (hΦσ : (krausChannel K σ).PosDef) :
    petzV K σ hσ hΦσ (matPow (krausChannel K σ) hΦσ (1 / 2)) = matPow σ hσ (1 / 2) := by
  unfold petzV
  rw [matPow_half_mul_neg_half_local]
  have h1 : krausAdjoint K (1 : Matrix m m ℂ) = 1 := by simpa [krausAdjoint] using hTP
  rw [h1, one_mul]

private lemma hsInner_petzV_ref {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {k : ℕ} (K : Fin k → Matrix m n ℂ) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (Y : Matrix m m ℂ) :
    hsInner (matPow σ hσ (1 / 2)) (petzV K σ hσ hΦσ Y) =
      hsInner (matPow (krausChannel K σ) hΦσ (1 / 2)) Y := by
  unfold hsInner petzV
  rw [matPow_half_conjTranspose_local, matPow_half_conjTranspose_local]
  calc
    (matPow σ hσ (1 / 2) *
        (krausAdjoint K (Y * matPow (krausChannel K σ) hΦσ (-1 / 2)) * matPow σ hσ (1 / 2))).trace
        = ((matPow σ hσ (1 / 2) * krausAdjoint K (Y * matPow (krausChannel K σ) hΦσ (-1 / 2))) *
            matPow σ hσ (1 / 2)).trace := by simp only [Matrix.mul_assoc]
    _ = (matPow σ hσ (1 / 2) *
          (matPow σ hσ (1 / 2) * krausAdjoint K (Y * matPow (krausChannel K σ) hΦσ (-1 / 2)))).trace :=
          Matrix.trace_mul_comm _ _
    _ = (σ * krausAdjoint K (Y * matPow (krausChannel K σ) hΦσ (-1 / 2))).trace := by
          rw [← Matrix.mul_assoc, matPow_half_mul_half_local]
    _ = (krausChannel K σ * (Y * matPow (krausChannel K σ) hΦσ (-1 / 2))).trace :=
          (krausChannel_trace_adjoint K σ _).symm
    _ = ((krausChannel K σ * Y) * matPow (krausChannel K σ) hΦσ (-1 / 2)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (matPow (krausChannel K σ) hΦσ (-1 / 2) * (krausChannel K σ * Y)).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((matPow (krausChannel K σ) hΦσ (-1 / 2) *
            (matPow (krausChannel K σ) hΦσ (1 / 2) * matPow (krausChannel K σ) hΦσ (1 / 2))) * Y).trace := by
          rw [matPow_half_mul_half_local, Matrix.mul_assoc]
    _ = (matPow (krausChannel K σ) hΦσ (1 / 2) * Y).trace := by
          rw [← Matrix.mul_assoc (matPow (krausChannel K σ) hΦσ (-1 / 2)),
            matPow_neg_half_mul_half_local, one_mul]

private lemma hsInner_petzV_contraction {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {k : ℕ} (K : Fin k → Matrix m n ℂ)
    (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (Y : Matrix m m ℂ) :
    (hsInner (petzV K σ hσ hΦσ Y) (petzV K σ hσ hΦσ Y)).re ≤ (hsInner Y Y).re := by
  set Z : Matrix m m ℂ := Y * matPow (krausChannel K σ) hΦσ (-1 / 2)
  have hLHS : hsInner (petzV K σ hσ hΦσ Y) (petzV K σ hσ hΦσ Y) =
      (σ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace := by
    unfold hsInner petzV
    rw [Matrix.conjTranspose_mul, matPow_half_conjTranspose_local]
    calc
      (matPow σ hσ (1 / 2) * (krausAdjoint K Z)ᴴ * (krausAdjoint K Z * matPow σ hσ (1 / 2))).trace
          = ((matPow σ hσ (1 / 2) * (krausAdjoint K Z)ᴴ * krausAdjoint K Z) *
              matPow σ hσ (1 / 2)).trace := by simp only [Matrix.mul_assoc]
      _ = (matPow σ hσ (1 / 2) *
            (matPow σ hσ (1 / 2) * (krausAdjoint K Z)ᴴ * krausAdjoint K Z)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (σ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace := by
            simp only [← Matrix.mul_assoc, matPow_half_mul_half_local]
  have hRHS : (krausChannel K σ * Zᴴ * Z).trace = hsInner Y Y := by
    unfold hsInner
    dsimp only [Z]
    rw [Matrix.conjTranspose_mul, matPow_neg_half_conjTranspose_local]
    calc
      (krausChannel K σ * (matPow (krausChannel K σ) hΦσ (-1 / 2) * Yᴴ) *
          (Y * matPow (krausChannel K σ) hΦσ (-1 / 2))).trace
          = ((krausChannel K σ * matPow (krausChannel K σ) hΦσ (-1 / 2) * Yᴴ * Y) *
              matPow (krausChannel K σ) hΦσ (-1 / 2)).trace := by simp only [Matrix.mul_assoc]
      _ = (matPow (krausChannel K σ) hΦσ (-1 / 2) *
            (krausChannel K σ * matPow (krausChannel K σ) hΦσ (-1 / 2) * Yᴴ * Y)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((matPow (krausChannel K σ) hΦσ (-1 / 2) *
              (matPow (krausChannel K σ) hΦσ (1 / 2) * matPow (krausChannel K σ) hΦσ (1 / 2)) *
              matPow (krausChannel K σ) hΦσ (-1 / 2)) * (Yᴴ * Y)).trace := by
            rw [matPow_half_mul_half_local]
            simp only [Matrix.mul_assoc]
      _ = (Yᴴ * Y).trace := by
            rw [← Matrix.mul_assoc (matPow (krausChannel K σ) hΦσ (-1 / 2)),
              matPow_neg_half_mul_half_local, one_mul, matPow_half_mul_neg_half_local, one_mul]
  rw [hLHS, ← hRHS]
  exact (krausAdjoint_kadison_schwarz_trace K hTP hσ Z).1

private lemma hsInner_petzV_relDelta_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {k : ℕ} (K : Fin k → Matrix m n ℂ)
    (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1) (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (Y : Matrix m m ℂ) :
    (hsInner (petzV K σ hσ hΦσ Y) (relDelta ρ σ hσ (petzV K σ hσ hΦσ Y))).re ≤
      (hsInner Y (relDelta (krausChannel K ρ) (krausChannel K σ) hΦσ Y)).re := by
  set Z : Matrix m m ℂ := (Y * matPow (krausChannel K σ) hΦσ (-1 / 2))ᴴ
  have hZH : Zᴴ = Y * matPow (krausChannel K σ) hΦσ (-1 / 2) :=
    Matrix.conjTranspose_conjTranspose _
  set A : Matrix n n ℂ := krausAdjoint K Z
  have hAH : Aᴴ = krausAdjoint K Zᴴ := krausAdjoint_conjTranspose K Z
  have hLHS : hsInner (petzV K σ hσ hΦσ Y) (relDelta ρ σ hσ (petzV K σ hσ hΦσ Y)) =
      (ρ * Aᴴ * A).trace := by
    have hV : petzV K σ hσ hΦσ Y = Aᴴ * matPow σ hσ (1 / 2) := by
      unfold petzV
      rw [← hZH, hAH]
    rw [hV]
    unfold hsInner relDelta
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      matPow_half_conjTranspose_local]
    set S : Matrix n n ℂ := matPow σ hσ (1 / 2)
    set Sinv : Matrix n n ℂ := matPow σ hσ (-1)
    have hSmid : S * Sinv * S = 1 := by
      dsimp only [S, Sinv]
      rw [← matPow_add_local, ← matPow_add_local]
      have h0 : (1 / 2 : ℂ) + (-1 : ℂ) + (1 / 2 : ℂ) = 0 := by ring
      rw [h0, matPow_zero_local]
    calc
      (S * A * (ρ * (Aᴴ * S) * Sinv)).trace
          = ((S * A * ρ * Aᴴ) * (S * Sinv)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * Sinv) * (S * A * ρ * Aᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = ((S * Sinv * S) * (A * ρ * Aᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * (ρ * Aᴴ)).trace := by rw [hSmid, one_mul, Matrix.mul_assoc]
      _ = ((ρ * Aᴴ) * A).trace := Matrix.trace_mul_comm _ _
      _ = (ρ * Aᴴ * A).trace := rfl
  have hRHS : (krausChannel K ρ * Zᴴ * Z).trace =
      hsInner Y (relDelta (krausChannel K ρ) (krausChannel K σ) hΦσ Y) := by
    unfold hsInner relDelta
    rw [hZH]
    dsimp only [Z]
    rw [Matrix.conjTranspose_mul, matPow_neg_half_conjTranspose_local]
    calc
      (krausChannel K ρ * (Y * matPow (krausChannel K σ) hΦσ (-1 / 2)) *
          (matPow (krausChannel K σ) hΦσ (-1 / 2) * Yᴴ)).trace
          = ((krausChannel K ρ * Y *
              (matPow (krausChannel K σ) hΦσ (-1 / 2) * matPow (krausChannel K σ) hΦσ (-1 / 2))) *
              Yᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Yᴴ * (krausChannel K ρ * Y * matPow (krausChannel K σ) hΦσ (-1))).trace := by
            rw [← matPow_add_local]
            have hm1 : (-1 / 2 : ℂ) + (-1 / 2 : ℂ) = (-1 : ℂ) := by ring
            rw [hm1]
            exact Matrix.trace_mul_comm _ _
  rw [hLHS, ← hRHS]
  exact (krausAdjoint_kadison_schwarz_trace K hTP hρ Z).1

private lemma petz_resolvent_gap {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {k : ℕ} (K : Fin k → Matrix m n ℂ)
    (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1) (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΦρ : (krausChannel K ρ).PosDef) (hΦσ : (krausChannel K σ).PosDef) {s : ℝ} (hs : 0 < s) :
    let X₀ := matPow σ hσ (1 / 2)
    let Y₀ := matPow (krausChannel K σ) hΦσ (1 / 2)
    let W := relDeltaInv ρ σ hρ hσ s X₀
    let Z := relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀
    0 ≤ (hsInner X₀ W).re - (hsInner Y₀ Z).re ∧
    ((hsInner X₀ W).re = (hsInner Y₀ Z).re → W = petzV K σ hσ hΦσ Z) := by
  intro X₀ Y₀ W Z
  let A : Matrix n n ℂ → Matrix n n ℂ := fun X => relDelta ρ σ hσ X + (s : ℂ) • X
  let B : Matrix m m ℂ → Matrix m m ℂ :=
    fun Y => relDelta (krausChannel K ρ) (krausChannel K σ) hΦσ Y + (s : ℂ) • Y
  set VZ := petzV K σ hσ hΦσ Z
  have hAW : A W = X₀ := relDelta_add_smul_inv ρ σ hρ hσ hs X₀
  have hBZ : B Z = Y₀ := relDelta_add_smul_inv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ hs Y₀
  have hExpand :
      (hsInner (W - VZ) (A (W - VZ))).re =
        (hsInner X₀ W).re - 2 * (hsInner Y₀ Z).re + (hsInner VZ (A VZ)).re := by
    have hAsub : A (W - VZ) = A W - A VZ := by
      dsimp only [A, relDelta]
      rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
      abel
    have hLin :
        hsInner (W - VZ) (A (W - VZ)) =
          hsInner W (A W) - hsInner W (A VZ) - hsInner VZ (A W) + hsInner VZ (A VZ) := by
      rw [hAsub]
      unfold hsInner
      rw [Matrix.conjTranspose_sub, sub_mul, mul_sub, mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      ring
    have h1 : (hsInner W (A W)).re = (hsInner X₀ W).re := by
      rw [hAW, hsInner_conj_symm]
      simp only [Complex.star_def, Complex.conj_re]
    have h2 : hsInner W (A VZ) = hsInner Y₀ Z := by
      rw [← hsInner_relDelta_add_smul_symm ρ σ hρ hσ s W VZ]
      change hsInner (A W) VZ = hsInner Y₀ Z
      rw [hAW]
      exact hsInner_petzV_ref K σ hσ hΦσ Z
    have h3 : (hsInner VZ (A W)).re = (hsInner Y₀ Z).re := by
      rw [hAW, hsInner_conj_symm, hsInner_petzV_ref K σ hσ hΦσ Z]
      simp only [Complex.star_def, Complex.conj_re]
      rfl
    rw [hLin, Complex.add_re, Complex.sub_re, Complex.sub_re, h1, h2, h3]
    ring
  have hBound : (hsInner VZ (A VZ)).re ≤ (hsInner Y₀ Z).re := by
    have hA_re : (hsInner VZ (A VZ)).re =
        (hsInner VZ (relDelta ρ σ hσ VZ)).re + s * (hsInner VZ VZ).re := by
      unfold hsInner A
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, smul_eq_mul, Complex.mul_re]
      simp
    have hB_re : (hsInner Z (B Z)).re =
        (hsInner Z (relDelta (krausChannel K ρ) (krausChannel K σ) hΦσ Z)).re +
          s * (hsInner Z Z).re := by
      unfold hsInner B
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, smul_eq_mul, Complex.mul_re]
      simp
    have hZB : (hsInner Z (B Z)).re = (hsInner Y₀ Z).re := by
      rw [hBZ, hsInner_conj_symm]
      simp
    rw [hA_re, ← hZB, hB_re]
    have hD := hsInner_petzV_relDelta_le K hTP ρ σ hρ hσ hΦσ Z
    have hC := hsInner_petzV_contraction K hTP σ hσ hΦσ Z
    nlinarith
  have hPos := hsInner_relDelta_add_smul_pos ρ σ hρ hσ hs (W - VZ)
  refine ⟨by linarith [hPos.1, hExpand, hBound], ?_⟩
  intro hEq
  have hZero : (hsInner (W - VZ) (A (W - VZ))).re = 0 := by
    linarith [hPos.1, hExpand, hBound, hEq]
  exact sub_eq_zero.mp (hPos.2.mp hZero)

private lemma integral_Ioi_xlogx {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => x / (1 + s) - 1 + s / (x + s)) (Set.Ioi 0) volume ∧
    ∫ s in Set.Ioi (0 : ℝ), (x / (1 + s) - 1 + s / (x + s)) = x * Real.log x := by
  let G : ℝ → ℝ := fun s => x * Real.log ((1 + s) / (x + s))
  have hAlg : ∀ s : ℝ, 0 < s →
      x / (1 + s) - 1 + s / (x + s) = x * (x - 1) / ((1 + s) * (x + s)) := by
    intro s hs
    have h1 : (1 + s) ≠ 0 := by linarith
    have h2 : (x + s) ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  have hDeriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt G (x / (1 + s) - 1 + s / (x + s)) s := by
    intro s hs
    have hs' : 0 < s := hs
    have h1 : 0 < 1 + s := by linarith
    have h2 : 0 < x + s := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t) 1 s := (hasDerivAt_id s).const_add 1
    have hd2 : HasDerivAt (fun t : ℝ => x + t) 1 s := (hasDerivAt_id s).const_add x
    have hq : HasDerivAt (fun t : ℝ => (1 + t) / (x + t))
        ((1 * (x + s) - (1 + s) * 1) / (x + s) ^ 2) s :=
      hd1.div hd2 h2.ne'
    have hlog := hq.log (div_pos h1 h2).ne'
    have hmul := hlog.const_mul x
    have hEqVal :
        x * (((1 * (x + s) - (1 + s) * 1) / (x + s) ^ 2) / ((1 + s) / (x + s))) =
          x / (1 + s) - 1 + s / (x + s) := by
      field_simp [h1.ne', h2.ne']
      ring
    rwa [hEqVal] at hmul
  have hLim0 : Tendsto G (𝓝[>] 0) (𝓝 (-(x * Real.log x))) := by
    have hCont0 : ContinuousAt G 0 := by
      refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
      · exact (continuousAt_const.add continuousAt_id).div
          (continuousAt_const.add continuousAt_id) (by linarith)
      · rw [add_zero, add_zero]
        exact (div_pos one_pos hx).ne'
    have hG0 : G 0 = -(x * Real.log x) := by
      dsimp only [G]
      rw [add_zero, add_zero, one_div, Real.log_inv]
      ring
    rw [← hG0]
    exact hCont0.tendsto.mono_left nhdsWithin_le_nhds
  have hLimInf : Tendsto G atTop (𝓝 0) := by
    have hRatio : Tendsto (fun s : ℝ => (1 + s) / (x + s)) atTop (𝓝 1) := by
      have hEv : (fun s : ℝ => (1 + s) / (x + s)) =ᶠ[atTop]
          fun s : ℝ => (s⁻¹ + 1) / (x * s⁻¹ + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        have hs0 : s ≠ 0 := hs.ne'
        have hx0 : x + s ≠ 0 := by linarith
        field_simp [hs0, hx0]
      refine Tendsto.congr' hEv.symm ?_
      have hInv : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hNum : Tendsto (fun s : ℝ => s⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
        hInv.add tendsto_const_nhds
      have hDen : Tendsto (fun s : ℝ => x * s⁻¹ + 1) atTop (𝓝 (x * 0 + 1)) :=
        (tendsto_const_nhds.mul hInv).add tendsto_const_nhds
      have hDiv : Tendsto (fun s : ℝ => (s⁻¹ + 1) / (x * s⁻¹ + 1)) atTop
          (𝓝 ((0 + 1) / (x * 0 + 1))) :=
        hNum.div hDen (by norm_num)
      rwa [zero_add, mul_zero, zero_add, div_one] at hDiv
    have hLog0 : Tendsto (fun s : ℝ => Real.log ((1 + s) / (x + s))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hRatio
    simpa [G] using hLog0.const_mul x
  have hContG : ContinuousOn G (Set.Ici 0) := by
    intro s hs
    have hs0 : 0 ≤ s := hs
    refine (continuousAt_const.mul (ContinuousAt.log ?_ ?_)).continuousWithinAt
    · exact (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by linarith)
    · exact (div_pos (by linarith) (by linarith)).ne'
  have hContG0 : ContinuousWithinAt G (Set.Ici 0) 0 := hContG 0 (Set.mem_Ici.mpr le_rfl)
  have hG0 : G 0 = -(x * Real.log x) := by
    dsimp only [G]
    rw [add_zero, add_zero, one_div, Real.log_inv]
    ring
  rcases le_total (1 : ℝ) x with hx1 | hx1
  · have hNN : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ x / (1 + s) - 1 + s / (x + s) := by
      intro s hs
      rw [hAlg s hs]
      have h1 : 0 < (1 + s) * (x + s) := mul_pos (by linarith [Set.mem_Ioi.mp hs])
        (by linarith [Set.mem_Ioi.mp hs])
      exact div_nonneg (mul_nonneg hx.le (by linarith)) h1.le
    have hIntOn : IntegrableOn (fun s : ℝ => x / (1 + s) - 1 + s / (x + s)) (Set.Ioi 0) volume :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hContG0 hDeriv hNN hLimInf
    have hVal : ∫ s in Set.Ioi (0 : ℝ), (x / (1 + s) - 1 + s / (x + s)) = 0 - G 0 :=
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hContG0 hDeriv hNN hLimInf
    rw [hG0] at hVal
    exact ⟨hIntOn, by linarith⟩
  · have hDerivNeg : ∀ s ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t => -G t) (-(x / (1 + s) - 1 + s / (x + s))) s :=
      fun s hs => (hDeriv s hs).neg
    have hNN : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ -(x / (1 + s) - 1 + s / (x + s)) := by
      intro s hs
      rw [hAlg s hs, ← neg_div]
      have h1 : 0 < (1 + s) * (x + s) := mul_pos (by linarith [Set.mem_Ioi.mp hs])
        (by linarith [Set.mem_Ioi.mp hs])
      have hnum : 0 ≤ -(x * (x - 1)) := by nlinarith
      exact div_nonneg hnum h1.le
    have hLimInfNeg : Tendsto (fun t => -G t) atTop (𝓝 0) := by
      simpa using hLimInf.neg
    have hContNeg0 : ContinuousWithinAt (fun t => -G t) (Set.Ici 0) 0 := hContG0.neg
    have hIntNeg : IntegrableOn (fun s : ℝ => -(x / (1 + s) - 1 + s / (x + s)))
        (Set.Ioi 0) volume :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hContNeg0 hDerivNeg hNN hLimInfNeg
    have hIntOn : IntegrableOn (fun s : ℝ => x / (1 + s) - 1 + s / (x + s)) (Set.Ioi 0) volume := by
      have hEq : (fun s : ℝ => x / (1 + s) - 1 + s / (x + s)) =
          fun s => -(-(x / (1 + s) - 1 + s / (x + s))) := by
        funext s
        ring
      rw [hEq]
      exact hIntNeg.neg
    have hValNeg : ∫ s in Set.Ioi (0 : ℝ), (-(x / (1 + s) - 1 + s / (x + s))) = 0 - (-G 0) :=
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hContNeg0 hDerivNeg hNN hLimInfNeg
    rw [integral_neg, hG0] at hValNeg
    exact ⟨hIntOn, by linarith⟩

private lemma integral_Ioi_sqrt {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹ * (x / (x + s))) (Set.Ioi 0) volume ∧
    ∫ s in Set.Ioi (0 : ℝ), (Real.sqrt s)⁻¹ * (x / (x + s)) = Real.pi * Real.sqrt x := by
  let F : ℝ → ℝ := fun s => 2 * Real.sqrt x * Real.arctan (Real.sqrt (s / x))
  have hDeriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F ((Real.sqrt s)⁻¹ * (x / (x + s))) s := by
    intro s hs
    have hs' : 0 < s := hs
    have hdiv : HasDerivAt (fun t : ℝ => t / x) (1 / x) s := by
      simpa using (hasDerivAt_id s).div_const x
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t / x))
        ((1 / x) / (2 * Real.sqrt (s / x))) s :=
      hdiv.sqrt (div_pos hs' hx).ne'
    have harctan : HasDerivAt (fun t : ℝ => Real.arctan (Real.sqrt (t / x)))
        (1 / (1 + (Real.sqrt (s / x)) ^ 2) * ((1 / x) / (2 * Real.sqrt (s / x)))) s := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_arctan (Real.sqrt (s / x))).comp s hsqrt
    have hmul := harctan.const_mul (2 * Real.sqrt x)
    have hEqVal :
        2 * Real.sqrt x *
            (1 / (1 + (Real.sqrt (s / x)) ^ 2) * ((1 / x) / (2 * Real.sqrt (s / x)))) =
          (Real.sqrt s)⁻¹ * (x / (x + s)) := by
      rw [Real.sq_sqrt (div_nonneg hs'.le hx.le), Real.sqrt_div hs'.le x]
      have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hsqs : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs').ne'
      have hxs : x + s ≠ 0 := by linarith
      have h1s : 1 + s / x ≠ 0 := by positivity
      field_simp [hx.ne', hsqx, hsqs, hxs, h1s]
      rw [Real.sq_sqrt hx.le]
    rwa [hEqVal] at hmul
  have hNN : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ (Real.sqrt s)⁻¹ * (x / (x + s)) := by
    intro s hs
    have hs' : 0 < s := hs
    positivity
  have hContF0 : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (continuous_const.mul (Real.continuous_arctan.comp
      (Real.continuous_sqrt.comp (continuous_id.div_const x)))).continuousWithinAt
  have hF0 : F 0 = 0 := by simp [F]
  have hLimInf : Tendsto F atTop (𝓝 (Real.pi * Real.sqrt x)) := by
    have hDivInf : Tendsto (fun s : ℝ => s / x) atTop atTop :=
      Filter.tendsto_id.atTop_div_const hx
    have hSqrtInf : Tendsto (fun s : ℝ => Real.sqrt (s / x)) atTop atTop :=
      (Real.tendsto_sqrt_atTop).comp hDivInf
    have hArc : Tendsto (fun s : ℝ => Real.arctan (Real.sqrt (s / x))) atTop
        (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hSqrtInf
    have hMul := hArc.const_mul (2 * Real.sqrt x)
    have hEqLim : 2 * Real.sqrt x * (Real.pi / 2) = Real.pi * Real.sqrt x := by ring
    rwa [hEqLim] at hMul
  have hIntOn : IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹ * (x / (x + s))) (Set.Ioi 0) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hContF0 hDeriv hNN hLimInf
  have hVal : ∫ s in Set.Ioi (0 : ℝ), (Real.sqrt s)⁻¹ * (x / (x + s)) =
      Real.pi * Real.sqrt x - F 0 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hContF0 hDeriv hNN hLimInf
  rw [hF0, sub_zero] at hVal
  exact ⟨hIntOn, hVal⟩

private lemma continuousOn_Ioi_eq_zero_of_integral_eq_zero {g : ℝ → ℝ}
    (hCont : ContinuousOn g (Set.Ioi 0))
    (hNN : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g s)
    (hInt : IntegrableOn g (Set.Ioi 0) volume)
    (hZero : ∫ s in Set.Ioi (0 : ℝ), g s = 0) :
    ∀ s : ℝ, 0 < s → g s = 0 := by
  have hAE : g =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
    have hNN_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hNN)
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hNN_ae hInt).mp hZero
  intro s hs
  by_contra hne
  have hpos : 0 < g s := lt_of_le_of_ne (hNN s hs) (Ne.symm hne)
  have hContAt : ContinuousAt g s :=
    hCont.continuousAt (isOpen_Ioi.mem_nhds hs)
  rw [Metric.continuousAt_iff] at hContAt
  obtain ⟨δ, hδ, hBall⟩ := hContAt (g s / 2) (half_pos hpos)
  set r : ℝ := min (δ / 2) (s / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hs)
  have hSub : Set.Ioo (s - r) (s + r) ⊆ Set.Ioi 0 := by
    intro t ht
    have hrle : r ≤ s / 2 := min_le_right _ _
    show 0 < t
    linarith [ht.1, hrle, hs]
  have hPosOn : ∀ t ∈ Set.Ioo (s - r) (s + r), g t ≠ 0 := by
    intro t ht
    have hdist : dist t s < δ := by
      rw [Real.dist_eq, abs_lt]
      have hrle : r ≤ δ / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    have hgt := hBall hdist
    rw [Real.dist_eq, abs_lt] at hgt
    linarith [hgt.1]
  have hZeroMeas : volume.restrict (Set.Ioi 0) (Set.Ioo (s - r) (s + r)) = 0 := by
    refine measure_mono_null (fun t ht => ?_) hAE
    exact hPosOn t ht
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hSub, Real.volume_Ioo] at hZeroMeas
  have hPosVol : (0 : ENNReal) < ENNReal.ofReal (s + r - (s - r)) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  exact hPosVol.ne' hZeroMeas

private lemma relEnt_integral_rep {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    let X₀ := matPow σ hσ (1 / 2)
    IntegrableOn
      (fun s : ℝ =>
        (ρ.trace.re / (1 + s) - σ.trace.re) + s * (hsInner X₀ (relDeltaInv ρ σ hρ hσ s X₀)).re)
      (Set.Ioi 0) volume ∧
    relEnt ρ σ =
      ∫ s in Set.Ioi (0 : ℝ),
        ((ρ.trace.re / (1 + s) - σ.trace.re) +
          s * (hsInner X₀ (relDeltaInv ρ σ hρ hσ s X₀)).re) := by
  intro X₀
  set U : Matrix n n ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set Q : Matrix n n ℂ := ↑hσ.isHermitian.eigenvectorUnitary
  set lam : n → ℝ := hρ.isHermitian.eigenvalues
  set mu : n → ℝ := hσ.isHermitian.eigenvalues
  set W : Matrix n n ℂ := Uᴴ * Q
  have hUHU : Uᴴ * U = 1 := conjTranspose_mul_unitary_eq_one hρ.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose_eq_one hρ.isHermitian.eigenvectorUnitary
  have hQHQ : Qᴴ * Q = 1 := conjTranspose_mul_unitary_eq_one hσ.isHermitian.eigenvectorUnitary
  have hQQ : Q * Qᴴ = 1 := unitary_mul_conjTranspose_eq_one hσ.isHermitian.eigenvectorUnitary
  have hWWH : W * Wᴴ = 1 := by
    calc
      W * Wᴴ = Uᴴ * (Q * Qᴴ) * U := by
        simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hQQ, mul_one, hUHU]
  have hWHW : Wᴴ * W = 1 := by
    calc
      Wᴴ * W = Qᴴ * (U * Uᴴ) * Q := by
        simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUU, mul_one, hQHQ]
  have hRowSum : ∀ i : n, ∑ j : n, Complex.normSq (W i j) = 1 := by
    intro i
    have hE : (W * Wᴴ) i i = 1 := by rw [hWWH]; simp
    have hRe := congr_arg Complex.re hE
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hRe
    convert hRe using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_star_self_eq_normSq, Complex.ofReal_re]
  have hColSum : ∀ j : n, ∑ i : n, Complex.normSq (W i j) = 1 := by
    intro j
    have hE : (Wᴴ * W) j j = 1 := by rw [hWHW]; simp
    have hRe := congr_arg Complex.re hE
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hRe
    convert hRe using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul_self_eq_normSq, Complex.ofReal_re]
  have hX₀Coords : ∀ i j : n, (Uᴴ * X₀ * Q) i j = W i j * (Real.sqrt (mu j) : ℂ) := by
    intro i j
    have hEq : Uᴴ * X₀ * Q = W * Matrix.diagonal (fun k => (Real.sqrt (mu k) : ℂ)) := by
      dsimp only [X₀, W]
      rw [matPow_half_eq_diag_sqrt σ hσ]
      calc
        Uᴴ * (Q * Matrix.diagonal (fun k => (Real.sqrt (mu k) : ℂ)) * Qᴴ) * Q
            = (Uᴴ * Q) * Matrix.diagonal (fun k => (Real.sqrt (mu k) : ℂ)) * (Qᴴ * Q) := by
              simp only [Matrix.mul_assoc]
        _ = (Uᴴ * Q) * Matrix.diagonal (fun k => (Real.sqrt (mu k) : ℂ)) := by
              rw [hQHQ, mul_one]
    rw [hEq]
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hTrρ : ρ.trace.re = ∑ i : n, lam i := by
    conv_lhs => rw [hermitian_spectral_eq hρ.isHermitian]
    rw [Matrix.trace_mul_cycle, hUHU, one_mul, Matrix.trace_diagonal]
    simp [lam]
  have hTrσ : σ.trace.re = ∑ j : n, mu j := by
    conv_lhs => rw [hermitian_spectral_eq hσ.isHermitian]
    rw [Matrix.trace_mul_cycle, hQHQ, one_mul, Matrix.trace_diagonal]
    simp [mu]
  have hInnerVal : ∀ s : ℝ,
      (hsInner X₀ (relDeltaInv ρ σ hρ hσ s X₀)).re =
        ∑ i : n, ∑ j : n,
          Complex.normSq (W i j) * mu j * (lam i / mu j + s)⁻¹ := by
    intro s
    rw [hsInner_unitary_coords hρ.isHermitian.eigenvectorUnitary hσ.isHermitian.eigenvectorUnitary,
      relDeltaInv_coords ρ σ hρ hσ s X₀, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply]
    change (star ((Uᴴ * X₀ * Q) i j) *
      (((lam i / mu j + s : ℝ) : ℂ)⁻¹ * (Uᴴ * X₀ * Q) i j)).re = _
    rw [hX₀Coords i j]
    have hmul :
        star (W i j * (Real.sqrt (mu j) : ℂ)) *
            (((lam i / mu j + s : ℝ) : ℂ)⁻¹ * (W i j * (Real.sqrt (mu j) : ℂ))) =
          ((Complex.normSq (W i j) * mu j * (lam i / mu j + s)⁻¹ : ℝ) : ℂ) := by
      have hsq : (Real.sqrt (mu j) : ℂ) * (Real.sqrt (mu j) : ℂ) = (mu j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.eigenvalues_pos j).le]
      have hns : star (W i j) * W i j = (Complex.normSq (W i j) : ℂ) :=
        star_mul_self_eq_normSq (W i j)
      have hstar : star (W i j * (Real.sqrt (mu j) : ℂ)) =
          (Real.sqrt (mu j) : ℂ) * star (W i j) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      rw [hstar]
      push_cast
      calc
        (Real.sqrt (mu j) : ℂ) * star (W i j) *
            (((lam i : ℂ) / (mu j : ℂ) + (s : ℂ))⁻¹ * (W i j * (Real.sqrt (mu j) : ℂ)))
            = (star (W i j) * W i j) *
                ((Real.sqrt (mu j) : ℂ) * (Real.sqrt (mu j) : ℂ)) *
                ((lam i : ℂ) / (mu j : ℂ) + (s : ℂ))⁻¹ := by ring
        _ = (Complex.normSq (W i j) : ℂ) * (mu j : ℂ) *
              ((lam i : ℂ) / (mu j : ℂ) + (s : ℂ))⁻¹ := by
            rw [hns, hsq]
    rw [hmul, Complex.ofReal_re]
  have hIntegrandEq : ∀ s : ℝ,
      (ρ.trace.re / (1 + s) - σ.trace.re) + s * (hsInner X₀ (relDeltaInv ρ σ hρ hσ s X₀)).re =
        ∑ i : n, ∑ j : n,
          (Complex.normSq (W i j) * mu j) *
            ((lam i / mu j) / (1 + s) - 1 + s / (lam i / mu j + s)) := by
    intro s
    rw [hTrρ, hTrσ, hInnerVal s]
    have hExpρ : (∑ i : n, lam i) / (1 + s) =
        ∑ i : n, ∑ j : n, Complex.normSq (W i j) * mu j * ((lam i / mu j) / (1 + s)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : lam i / (1 + s) = (∑ j : n, Complex.normSq (W i j)) * (lam i / (1 + s)) := by
        rw [hRowSum i, one_mul]
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmu : mu j ≠ 0 := (hσ.eigenvalues_pos j).ne'
      field_simp [hmu]
    have hExpσ : (∑ j : n, mu j) =
        ∑ i : n, ∑ j : n, Complex.normSq (W i j) * mu j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hColSum j, one_mul]
    rw [hExpρ, hExpσ, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hRelEntFormula :
      relEnt ρ σ = ∑ i : n, ∑ j : n,
        (Complex.normSq (W i j) * mu j) * ((lam i / mu j) * Real.log (lam i / mu j)) := by
    have hρEq := hermitian_spectral_eq hρ.isHermitian
    have hLogρ : matLog ρ = U * Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * Uᴴ := by
      unfold matLog
      exact dite_eq_left hρ.isHermitian
    have hLogσ : matLog σ = Q * Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Qᴴ := by
      unfold matLog
      exact dite_eq_left hσ.isHermitian
    have hTr1 : (ρ * matLog ρ).trace.re = ∑ i : n, lam i * Real.log (lam i) := by
      have hP : ρ * matLog ρ =
          U * Matrix.diagonal (fun i => ((lam i * Real.log (lam i) : ℝ) : ℂ)) * Uᴴ := by
        rw [hLogρ, hρEq]
        calc
          U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * Uᴴ)
              = U * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * Uᴴ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => (lam i : ℂ)) *
                Matrix.diagonal (fun i => (Real.log (lam i) : ℂ))) * Uᴴ := by
                rw [hUHU, mul_one]
                simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => ((lam i * Real.log (lam i) : ℝ) : ℂ)) * Uᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2
                apply congr_arg Matrix.diagonal
                funext i
                simp
      rw [hP, Matrix.trace_mul_cycle, hUHU, one_mul, Matrix.trace_diagonal]
      simp
    have hTr2 : (ρ * matLog σ).trace.re =
        ∑ i : n, ∑ j : n, Complex.normSq (W i j) * (lam i * Real.log (mu j)) := by
      have hCyc : (ρ * matLog σ).trace =
          (Matrix.diagonal (fun i => (lam i : ℂ)) * W *
            Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Wᴴ).trace := by
        rw [hLogσ, hρEq]
        calc
          (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ *
              (Q * Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Qᴴ)).trace
              = (U * (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * Q) *
                  Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Qᴴ)).trace := by
                  simp only [Matrix.mul_assoc]
          _ = ((Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * Q) *
                Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Qᴴ) * U).trace :=
                  Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal (fun i => (lam i : ℂ)) * W *
                Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Wᴴ).trace := by
                  simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                    Matrix.mul_assoc]
      rw [hCyc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 : (lam i : ℂ) * W i j * (Real.log (mu j) : ℂ) * star (W i j) =
          (W i j * star (W i j)) * ((lam i * Real.log (mu j) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h1, mul_star_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    unfold relEnt
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re, hTr1, hTr2]
    have hExp1 : ∑ i : n, lam i * Real.log (lam i) =
        ∑ i : n, ∑ j : n, Complex.normSq (W i j) * (lam i * Real.log (lam i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hRowSum i, one_mul]
    rw [hExp1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmu : mu j ≠ 0 := (hσ.eigenvalues_pos j).ne'
    have hlam : lam i ≠ 0 := (hρ.eigenvalues_pos i).ne'
    rw [Real.log_div hlam hmu]
    field_simp [hmu]
  have hTermInt : ∀ i j : n,
      IntegrableOn
        (fun s : ℝ =>
          (Complex.normSq (W i j) * mu j) *
            ((lam i / mu j) / (1 + s) - 1 + s / (lam i / mu j + s)))
        (Set.Ioi 0) volume := fun i j =>
    (integral_Ioi_xlogx (div_pos (hρ.eigenvalues_pos i) (hσ.eigenvalues_pos j))).1.const_mul _
  have hFunEq :
      (fun s : ℝ =>
        (ρ.trace.re / (1 + s) - σ.trace.re) + s * (hsInner X₀ (relDeltaInv ρ σ hρ hσ s X₀)).re) =
      fun s : ℝ =>
        ∑ i : n, ∑ j : n,
          (Complex.normSq (W i j) * mu j) *
            ((lam i / mu j) / (1 + s) - 1 + s / (lam i / mu j + s)) :=
    funext hIntegrandEq
  rw [hFunEq]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hTermInt i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hTermInt i j]
  rw [hRelEntFormula]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hTermInt i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,
    (integral_Ioi_xlogx (div_pos (hρ.eigenvalues_pos i) (hσ.eigenvalues_pos j))).2]

private lemma data_processing_inequality {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {k : ℕ} (K : Fin k → Matrix m n ℂ)
    (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1) (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΦρ : (krausChannel K ρ).PosDef) (hΦσ : (krausChannel K σ).PosDef) :
    relEnt (krausChannel K ρ) (krausChannel K σ) ≤ relEnt ρ σ := by
  have h1 := relEnt_integral_rep ρ σ hρ hσ
  have h2 := relEnt_integral_rep (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ
  have hTrρ : (krausChannel K ρ).trace.re = ρ.trace.re := by
    rw [krausChannel_trace_eq K hTP ρ]
  have hTrσ : (krausChannel K σ).trace.re = σ.trace.re := by
    rw [krausChannel_trace_eq K hTP σ]
  have hSub :
      relEnt ρ σ - relEnt (krausChannel K ρ) (krausChannel K σ) =
        ∫ s in Set.Ioi (0 : ℝ),
          s * ((hsInner (matPow σ hσ (1 / 2))
                (relDeltaInv ρ σ hρ hσ s (matPow σ hσ (1 / 2)))).re -
              (hsInner (matPow (krausChannel K σ) hΦσ (1 / 2))
                (relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s
                  (matPow (krausChannel K σ) hΦσ (1 / 2)))).re) := by
    rw [h1.2, h2.2, ← integral_sub h1.1 h2.1]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [hTrρ, hTrσ]
    ring
  have hNN : 0 ≤ ∫ s in Set.Ioi (0 : ℝ),
      s * ((hsInner (matPow σ hσ (1 / 2))
            (relDeltaInv ρ σ hρ hσ s (matPow σ hσ (1 / 2)))).re -
          (hsInner (matPow (krausChannel K σ) hΦσ (1 / 2))
            (relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s
              (matPow (krausChannel K σ) hΦσ (1 / 2)))).re) := by
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    exact mul_nonneg (le_of_lt hs) (petz_resolvent_gap K hTP ρ σ hρ hσ hΦρ hΦσ hs).1
  linarith

private lemma sqrt_resolvent_entry_integral {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) (i j : n) :
    let X₀ := matPow σ hσ (1 / 2)
    IntegrableOn
      (fun s : ℝ =>
        ((Real.sqrt s)⁻¹ : ℂ) * (X₀ - (s : ℂ) • relDeltaInv ρ σ hρ hσ s X₀) i j)
      (Set.Ioi 0) volume ∧
    ∫ s in Set.Ioi (0 : ℝ),
      ((Real.sqrt s)⁻¹ : ℂ) * (X₀ - (s : ℂ) • relDeltaInv ρ σ hρ hσ s X₀) i j =
      (Real.pi : ℂ) * matPow ρ hρ (1 / 2) i j := by
  intro X₀
  set U : Matrix n n ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set Q : Matrix n n ℂ := ↑hσ.isHermitian.eigenvectorUnitary
  set lam : n → ℝ := hρ.isHermitian.eigenvalues
  set mu : n → ℝ := hσ.isHermitian.eigenvalues
  set W : Matrix n n ℂ := Uᴴ * Q
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose_eq_one hρ.isHermitian.eigenvectorUnitary
  have hQQ : Q * Qᴴ = 1 := unitary_mul_conjTranspose_eq_one hσ.isHermitian.eigenvectorUnitary
  have hQHQ : Qᴴ * Q = 1 := conjTranspose_mul_unitary_eq_one hσ.isHermitian.eigenvectorUnitary
  have hX₀Coords : ∀ a b : n, (Uᴴ * X₀ * Q) a b = W a b * (Real.sqrt (mu b) : ℂ) := by
    intro a b
    have hEq : Uᴴ * X₀ * Q = W * Matrix.diagonal (fun k => (Real.sqrt (mu k) : ℂ)) := by
      dsimp only [X₀, W]
      rw [matPow_half_eq_diag_sqrt σ hσ]
      calc
        Uᴴ * (Q * Matrix.diagonal (fun k => (Real.sqrt (mu k) : ℂ)) * Qᴴ) * Q
            = (Uᴴ * Q) * Matrix.diagonal (fun k => (Real.sqrt (mu k) : ℂ)) * (Qᴴ * Q) := by
              simp only [Matrix.mul_assoc]
        _ = (Uᴴ * Q) * Matrix.diagonal (fun k => (Real.sqrt (mu k) : ℂ)) := by
              rw [hQHQ, mul_one]
    rw [hEq]
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hEntryExpand : ∀ s : ℝ, 0 < s →
      ((Real.sqrt s)⁻¹ : ℂ) * (X₀ - (s : ℂ) • relDeltaInv ρ σ hρ hσ s X₀) i j =
        ∑ a : n, ∑ b : n,
          (U i a * W a b * (Real.sqrt (mu b) : ℂ) * Qᴴ b j) *
            (((Real.sqrt s)⁻¹ * ((lam a / mu b) / (lam a / mu b + s)) : ℝ) : ℂ) := by
    intro s hs
    have hRecon : X₀ - (s : ℂ) • relDeltaInv ρ σ hρ hσ s X₀ =
        U * (Uᴴ * (X₀ - (s : ℂ) • relDeltaInv ρ σ hρ hσ s X₀) * Q) * Qᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hUU, one_mul, hQQ, Matrix.mul_one]
    have hMid : ∀ a b : n,
        (Uᴴ * (X₀ - (s : ℂ) • relDeltaInv ρ σ hρ hσ s X₀) * Q) a b =
          W a b * (Real.sqrt (mu b) : ℂ) *
            (((lam a / mu b) / (lam a / mu b + s) : ℝ) : ℂ) := by
      intro a b
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        relDeltaInv_coords ρ σ hρ hσ s X₀]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      change (Uᴴ * X₀ * Q) a b -
        (s : ℂ) * (((lam a / mu b + s : ℝ) : ℂ)⁻¹ * (Uᴴ * X₀ * Q) a b) = _
      rw [hX₀Coords a b]
      set r : ℝ := lam a / mu b
      have hr : 0 < r := div_pos (hρ.eigenvalues_pos a) (hσ.eigenvalues_pos b)
      have hne : ((r + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [Complex.ofReal_div]
      have hfrac : (1 : ℂ) - (s : ℂ) * ((r + s : ℝ) : ℂ)⁻¹ =
          (r : ℂ) / ((r + s : ℝ) : ℂ) := by
        field_simp [hne]
        push_cast
        ring
      calc
        W a b * (Real.sqrt (mu b) : ℂ) -
            (s : ℂ) * (((r + s : ℝ) : ℂ)⁻¹ * (W a b * (Real.sqrt (mu b) : ℂ)))
            = W a b * (Real.sqrt (mu b) : ℂ) * (1 - (s : ℂ) * ((r + s : ℝ) : ℂ)⁻¹) := by ring
        _ = W a b * (Real.sqrt (mu b) : ℂ) * ((r : ℂ) / ((r + s : ℝ) : ℂ)) := by rw [hfrac]
    rw [hRecon]
    simp only [Matrix.mul_apply, hMid, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast
    ring
  have hTermInt : ∀ a b : n,
      IntegrableOn
        (fun s : ℝ =>
          (U i a * W a b * (Real.sqrt (mu b) : ℂ) * Qᴴ b j) *
            (((Real.sqrt s)⁻¹ * ((lam a / mu b) / (lam a / mu b + s)) : ℝ) : ℂ))
        (Set.Ioi 0) volume := by
    intro a b
    have hReal := (integral_Ioi_sqrt (div_pos (hρ.eigenvalues_pos a) (hσ.eigenvalues_pos b))).1
    exact (Complex.ofRealCLM.integrable_comp hReal).const_mul _
  have hSumInt :
      IntegrableOn
        (fun s : ℝ =>
          ∑ a : n, ∑ b : n,
            (U i a * W a b * (Real.sqrt (mu b) : ℂ) * Qᴴ b j) *
              (((Real.sqrt s)⁻¹ * ((lam a / mu b) / (lam a / mu b + s)) : ℝ) : ℂ))
        (Set.Ioi 0) volume :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hTermInt a b
  have hEqAE :
      (fun s : ℝ => ((Real.sqrt s)⁻¹ : ℂ) * (X₀ - (s : ℂ) • relDeltaInv ρ σ hρ hσ s X₀) i j) =ᵐ[
        volume.restrict (Set.Ioi 0)]
      fun s : ℝ =>
        ∑ a : n, ∑ b : n,
          (U i a * W a b * (Real.sqrt (mu b) : ℂ) * Qᴴ b j) *
            (((Real.sqrt s)⁻¹ * ((lam a / mu b) / (lam a / mu b + s)) : ℝ) : ℂ) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hEntryExpand)
  refine ⟨hSumInt.congr hEqAE.symm, ?_⟩
  rw [integral_congr_ae hEqAE,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hTermInt a b]
  have hRHS :
      (Real.pi : ℂ) * matPow ρ hρ (1 / 2) i j =
        ∑ a : n, ∑ b : n,
          (U i a * W a b * (Real.sqrt (mu b) : ℂ) * Qᴴ b j) *
            ((Real.pi * Real.sqrt (lam a / mu b) : ℝ) : ℂ) := by
    have hMid : ∑ a : n, ∑ b : n,
        (U i a * W a b * (Real.sqrt (mu b) : ℂ) * Qᴴ b j) *
          ((Real.pi * Real.sqrt (lam a / mu b) : ℝ) : ℂ) =
        (Real.pi : ℂ) * (U * Matrix.diagonal (fun a => (Real.sqrt (lam a) : ℂ)) * (W * Qᴴ)) i j := by
      have hSimpTerm : ∀ a b : n,
          (U i a * W a b * (Real.sqrt (mu b) : ℂ) * Qᴴ b j) *
            ((Real.pi * Real.sqrt (lam a / mu b) : ℝ) : ℂ) =
          (Real.pi : ℂ) * ((U i a * (Real.sqrt (lam a) : ℂ)) * (W a b * Qᴴ b j)) := by
        intro a b
        rw [Real.sqrt_div (hρ.eigenvalues_pos a).le (mu b)]
        have hsq : Real.sqrt (mu b) ≠ 0 := (Real.sqrt_pos.mpr (hσ.eigenvalues_pos b)).ne'
        push_cast
        have hsqC : (Real.sqrt (mu b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
        field_simp [hsqC]
        ring
      simp_rw [hSimpTerm, ← Finset.mul_sum]
      congr 1
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    have hWQ : W * Qᴴ = Uᴴ := by
      dsimp only [W]
      rw [Matrix.mul_assoc, hQQ, mul_one]
    rw [hMid, hWQ, matPow_half_eq_diag_sqrt ρ hρ]
  rw [hRHS]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hTermInt a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  congr 1
  have hReal := (integral_Ioi_sqrt (div_pos (hρ.eigenvalues_pos a) (hσ.eigenvalues_pos b))).2
  rw [← hReal]
  exact Complex.ofRealCLM.integral_comp_comm
    (integral_Ioi_sqrt (div_pos (hρ.eigenvalues_pos a) (hσ.eigenvalues_pos b))).1

private lemma petzV_entry_integral_comm {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {k : ℕ} (K : Fin k → Matrix m n ℂ) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (F : ℝ → Matrix m m ℂ)
    (hInt : ∀ p q : m, IntegrableOn (fun s : ℝ => F s p q) (Set.Ioi 0) volume)
    (i j : n) :
    ∫ s in Set.Ioi (0 : ℝ), petzV K σ hσ hΦσ (F s) i j =
      petzV K σ hσ hΦσ (Matrix.of fun p q => ∫ s in Set.Ioi (0 : ℝ), F s p q) i j := by
  set Qinv : Matrix m m ℂ := matPow (krausChannel K σ) hΦσ (-1 / 2)
  set Shalf : Matrix n n ℂ := matPow σ hσ (1 / 2)
  have hExpand : ∀ (M : Matrix m m ℂ),
      petzV K σ hσ hΦσ M i j =
        ∑ a : Fin k, ∑ p : m, ∑ q : m,
          ((K a)ᴴ i p * ((Qinv * K a * Shalf) q j)) * M p q := by
    intro M
    have hSum : petzV K σ hσ hΦσ M =
        ∑ a : Fin k, (K a)ᴴ * M * (Qinv * K a * Shalf) := by
      unfold petzV krausAdjoint
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Qinv, Shalf, Matrix.mul_assoc]
    rw [hSum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    set R : Matrix m n ℂ := Qinv * K a * Shalf
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hExpand]
  have hIntTerm : ∀ (a : Fin k) (p q : m),
      IntegrableOn
        (fun s : ℝ => ((K a)ᴴ i p * (Qinv * K a * Shalf) q j) * F s p q)
        (Set.Ioi 0) volume := fun a p q => (hInt p q).const_mul _
  rw [integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hIntTerm a p q]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hIntTerm a p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hIntTerm a p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]
  rfl

private lemma relDeltaInv_inner_continuousOn {p : Type*} [Fintype p] [DecidableEq p]
    (A B : Matrix p p ℂ) (hA : A.PosDef) (hB : B.PosDef) :
    ContinuousOn
      (fun s : ℝ =>
        (hsInner (matPow B hB (1 / 2))
          (relDeltaInv A B hA hB s (matPow B hB (1 / 2)))).re)
      (Set.Ioi 0) := by
  set Ua : Matrix p p ℂ := ↑hA.isHermitian.eigenvectorUnitary
  set Qb : Matrix p p ℂ := ↑hB.isHermitian.eigenvectorUnitary
  have hEqSum : (fun s : ℝ =>
      (hsInner (matPow B hB (1 / 2))
        (relDeltaInv A B hA hB s (matPow B hB (1 / 2)))).re) =
      fun s : ℝ => ∑ i : p, ∑ j : p,
        (star ((Uaᴴ * matPow B hB (1 / 2) * Qb) i j) *
          (((hA.isHermitian.eigenvalues i / hB.isHermitian.eigenvalues j + s : ℝ) : ℂ)⁻¹ *
            (Uaᴴ * matPow B hB (1 / 2) * Qb) i j)).re := by
    funext s
    rw [hsInner_unitary_coords hA.isHermitian.eigenvectorUnitary
      hB.isHermitian.eigenvectorUnitary, relDeltaInv_coords A B hA hB s, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => rfl
  rw [hEqSum]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  refine Complex.continuous_re.comp_continuousOn ?_
  refine continuousOn_const.mul (ContinuousOn.mul ?_ continuousOn_const)
  refine ContinuousOn.inv₀ ?_ ?_
  · exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.add continuousOn_id)
  · intro s hs
    have hpos : 0 < hA.isHermitian.eigenvalues i / hB.isHermitian.eigenvalues j + s :=
      add_pos (div_pos (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)) hs
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- **Headline Theorem 2 (Data Processing Inequality and Exact Petz Relative-Entropy Equality
Sufficiency `↔`).**
For any finite-dimensional Kraus CPTP channel `Φ = krausChannel K` (`∑ K_aᴴ K_a = 1`) and strictly
positive definite matrices `ρ, σ : Matrix n n ℂ` with `(Φ ρ).PosDef` and `(Φ σ).PosDef`:
1. **Data Processing Inequality (DPI):** `relEnt (Φ ρ) (Φ σ) ≤ relEnt ρ σ`;
2. **Exact Petz Equality Sufficiency (`↔`):**
   `relEnt (Φ ρ) (Φ σ) = relEnt ρ σ ↔ petzChannel K σ hσ hΦσ (krausChannel K ρ) = ρ`.

Does not prove: Infinite-dimensional von Neumann algebra Petz recovery, approximate rotated-Petz
recovery bounds (Junge-Renner-Sutter-Wilde-Winter), or rank-deficient boundary states where `σ` or
`Φ(σ)` is singular. -/
theorem thm_petz_relative_entropy_equality_sufficiency_iff_recovery
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ)
    (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1)
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΦρ : (krausChannel K ρ).PosDef) (hΦσ : (krausChannel K σ).PosDef) :
    relEnt (krausChannel K ρ) (krausChannel K σ) ≤ relEnt ρ σ ∧
    (relEnt (krausChannel K ρ) (krausChannel K σ) = relEnt ρ σ ↔
      petzChannel K σ hσ hΦσ (krausChannel K ρ) = ρ) := by
  have hDPI := data_processing_inequality K hTP ρ σ hρ hσ hΦρ hΦσ
  refine ⟨hDPI, ?_⟩
  constructor
  · -- Direction `→`: `D(Φ(ρ) ‖ Φ(σ)) = D(ρ ‖ σ) → ℛ_{σ, Φ}(Φ(ρ)) = ρ`
    intro hEqEnt
    set X₀ := matPow σ hσ (1 / 2)
    set Y₀ := matPow (krausChannel K σ) hΦσ (1 / 2)
    let g : ℝ → ℝ := fun s =>
      s * ((hsInner X₀ (relDeltaInv ρ σ hρ hσ s X₀)).re -
        (hsInner Y₀ (relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀)).re)
    have h1 := relEnt_integral_rep ρ σ hρ hσ
    have h2 := relEnt_integral_rep (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ
    have hTrρ : (krausChannel K ρ).trace.re = ρ.trace.re := by
      rw [krausChannel_trace_eq K hTP ρ]
    have hTrσ : (krausChannel K σ).trace.re = σ.trace.re := by
      rw [krausChannel_trace_eq K hTP σ]
    have hGeq : ∀ s : ℝ,
        g s = ((ρ.trace.re / (1 + s) - σ.trace.re) + s * (hsInner X₀ (relDeltaInv ρ σ hρ hσ s X₀)).re) -
          (((krausChannel K ρ).trace.re / (1 + s) - (krausChannel K σ).trace.re) +
            s * (hsInner Y₀ (relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀)).re) := by
      intro s
      dsimp only [g]
      rw [hTrρ, hTrσ]
      ring
    have hGInt : IntegrableOn g (Set.Ioi 0) volume := by
      have hsub := h1.1.sub h2.1
      have hfun : g = fun s : ℝ =>
          ((ρ.trace.re / (1 + s) - σ.trace.re) + s * (hsInner X₀ (relDeltaInv ρ σ hρ hσ s X₀)).re) -
            (((krausChannel K ρ).trace.re / (1 + s) - (krausChannel K σ).trace.re) +
              s * (hsInner Y₀ (relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀)).re) :=
        funext hGeq
      rw [hfun]
      exact hsub
    have hGIntZero : ∫ s in Set.Ioi (0 : ℝ), g s = 0 := by
      have hfun : g = fun s : ℝ =>
          ((ρ.trace.re / (1 + s) - σ.trace.re) + s * (hsInner X₀ (relDeltaInv ρ σ hρ hσ s X₀)).re) -
            (((krausChannel K ρ).trace.re / (1 + s) - (krausChannel K σ).trace.re) +
              s * (hsInner Y₀ (relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀)).re) :=
        funext hGeq
      rw [hfun, integral_sub h1.1 h2.1, ← h1.2, ← h2.2, hEqEnt, sub_self]
    have hGNN : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g s := fun s hs =>
      mul_nonneg (le_of_lt hs) (petz_resolvent_gap K hTP ρ σ hρ hσ hΦρ hΦσ hs).1
    have hGCont : ContinuousOn g (Set.Ioi 0) := by
      have h1Cont := relDeltaInv_inner_continuousOn ρ σ hρ hσ
      have h2Cont := relDeltaInv_inner_continuousOn (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ
      have hMul : ContinuousOn
          (fun s : ℝ => s *
            ((hsInner (matPow σ hσ (1 / 2))
                (relDeltaInv ρ σ hρ hσ s (matPow σ hσ (1 / 2)))).re -
              (hsInner (matPow (krausChannel K σ) hΦσ (1 / 2))
                (relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s
                  (matPow (krausChannel K σ) hΦσ (1 / 2)))).re))
          (Set.Ioi 0) :=
        continuousOn_id.mul (h1Cont.sub h2Cont)
      exact hMul
    have hPointZero := continuousOn_Ioi_eq_zero_of_integral_eq_zero hGCont hGNN hGInt hGIntZero
    have hResolventEq : ∀ s : ℝ, 0 < s →
        relDeltaInv ρ σ hρ hσ s X₀ =
          petzV K σ hσ hΦσ (relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀) := by
      intro s hs
      have hgs := hPointZero s hs
      have hInnerEq : (hsInner X₀ (relDeltaInv ρ σ hρ hσ s X₀)).re =
          (hsInner Y₀ (relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀)).re :=
        sub_eq_zero.mp ((mul_eq_zero.mp hgs).resolve_left hs.ne')
      exact (petz_resolvent_gap K hTP ρ σ hρ hσ hΦρ hΦσ hs).2 hInnerEq
    have hSqrtEq : matPow ρ hρ (1 / 2) = petzV K σ hσ hΦσ (matPow (krausChannel K ρ) hΦρ (1 / 2)) := by
      have hPiEq : (Real.pi : ℂ) • matPow ρ hρ (1 / 2) =
          (Real.pi : ℂ) • petzV K σ hσ hΦσ (matPow (krausChannel K ρ) hΦρ (1 / 2)) := by
        ext i j
        have hLHS := (sqrt_resolvent_entry_integral ρ σ hρ hσ i j).2
        have hRHSInt : ∀ p q : m,
            IntegrableOn
              (fun s : ℝ =>
                ((Real.sqrt s)⁻¹ : ℂ) *
                  (Y₀ - (s : ℂ) • relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀) p q)
              (Set.Ioi 0) volume := fun p q =>
          (sqrt_resolvent_entry_integral (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ p q).1
        have hPointMat : ∀ s : ℝ, 0 < s →
            ((Real.sqrt s)⁻¹ : ℂ) • (X₀ - (s : ℂ) • relDeltaInv ρ σ hρ hσ s X₀) =
              petzV K σ hσ hΦσ
                (((Real.sqrt s)⁻¹ : ℂ) •
                  (Y₀ - (s : ℂ) • relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀)) := by
          intro s hs
          have hVlin : ∀ (c : ℂ) (A B : Matrix m m ℂ),
              petzV K σ hσ hΦσ (c • (A - (s : ℂ) • B)) =
                c • (petzV K σ hσ hΦσ A - (s : ℂ) • petzV K σ hσ hΦσ B) := by
            intro c A B
            unfold petzV krausAdjoint
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
              Finset.sum_sub_distrib, ← Finset.smul_sum]
          rw [hVlin, petzV_ref K hTP σ hσ hΦσ, ← hResolventEq s hs]
        have hIntEq :
            ∫ s in Set.Ioi (0 : ℝ),
              ((Real.sqrt s)⁻¹ : ℂ) * (X₀ - (s : ℂ) • relDeltaInv ρ σ hρ hσ s X₀) i j =
            ∫ s in Set.Ioi (0 : ℝ),
              petzV K σ hσ hΦσ
                (((Real.sqrt s)⁻¹ : ℂ) •
                  (Y₀ - (s : ℂ) • relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀)) i j := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          have h := congr_fun (congr_fun (hPointMat s hs) i) j
          simpa [Matrix.smul_apply] using h
        have hComm := petzV_entry_integral_comm K σ hσ hΦσ
          (fun s => ((Real.sqrt s)⁻¹ : ℂ) •
            (Y₀ - (s : ℂ) • relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀))
          (fun p q => by simpa [Matrix.smul_apply] using hRHSInt p q) i j
        have hMatVal :
            Matrix.of (fun p q =>
              ∫ s in Set.Ioi (0 : ℝ),
                (((Real.sqrt s)⁻¹ : ℂ) •
                  (Y₀ - (s : ℂ) • relDeltaInv (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ s Y₀)) p q) =
              (Real.pi : ℂ) • matPow (krausChannel K ρ) hΦρ (1 / 2) := by
          ext p q
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          exact (sqrt_resolvent_entry_integral (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ p q).2
        have hVsmul :
            petzV K σ hσ hΦσ ((Real.pi : ℂ) • matPow (krausChannel K ρ) hΦρ (1 / 2)) =
              (Real.pi : ℂ) • petzV K σ hσ hΦσ (matPow (krausChannel K ρ) hΦρ (1 / 2)) := by
          unfold petzV krausAdjoint
          simp only [Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum]
        rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← hLHS, hIntEq,
          hComm, hMatVal, hVsmul, Matrix.smul_apply, smul_eq_mul]
      have hPiNe : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact smul_right_injective (Matrix n n ℂ) hPiNe hPiEq
    set Z : Matrix m m ℂ :=
      matPow (krausChannel K ρ) hΦρ (1 / 2) * matPow (krausChannel K σ) hΦσ (-1 / 2)
    have hAdjZ : krausAdjoint K Z = matPow ρ hρ (1 / 2) * matPow σ hσ (-1 / 2) := by
      have h := congr_arg (fun M => M * matPow σ hσ (-1 / 2)) hSqrtEq
      dsimp only [petzV] at h
      rw [Matrix.mul_assoc, matPow_half_mul_neg_half_local, mul_one] at h
      exact h.symm
    have hTraceEq :
        (σ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace.re =
          (krausChannel K σ * Zᴴ * Z).trace.re := by
      have hLHS : (σ * (krausAdjoint K Z)ᴴ * krausAdjoint K Z).trace = ρ.trace := by
        rw [hAdjZ, Matrix.conjTranspose_mul, matPow_half_conjTranspose_local,
          matPow_neg_half_conjTranspose_local]
        calc
          (σ * (matPow σ hσ (-1 / 2) * matPow ρ hρ (1 / 2)) *
              (matPow ρ hρ (1 / 2) * matPow σ hσ (-1 / 2))).trace
              = ((σ * matPow σ hσ (-1 / 2) * (matPow ρ hρ (1 / 2) * matPow ρ hρ (1 / 2))) *
                  matPow σ hσ (-1 / 2)).trace := by simp only [Matrix.mul_assoc]
          _ = (matPow σ hσ (-1 / 2) * (σ * matPow σ hσ (-1 / 2) * ρ)).trace := by
                rw [matPow_half_mul_half_local]
                exact Matrix.trace_mul_comm _ _
          _ = ((matPow σ hσ (-1 / 2) * (matPow σ hσ (1 / 2) * matPow σ hσ (1 / 2)) *
                matPow σ hσ (-1 / 2)) * ρ).trace := by
                rw [matPow_half_mul_half_local]
                simp only [Matrix.mul_assoc]
          _ = ρ.trace := by
                rw [← Matrix.mul_assoc (matPow σ hσ (-1 / 2)),
                  matPow_neg_half_mul_half_local, one_mul, matPow_half_mul_neg_half_local, one_mul]
      have hRHS : (krausChannel K σ * Zᴴ * Z).trace = (krausChannel K ρ).trace := by
        dsimp only [Z]
        rw [Matrix.conjTranspose_mul, matPow_half_conjTranspose_local,
          matPow_neg_half_conjTranspose_local]
        calc
          (krausChannel K σ *
              (matPow (krausChannel K σ) hΦσ (-1 / 2) * matPow (krausChannel K ρ) hΦρ (1 / 2)) *
              (matPow (krausChannel K ρ) hΦρ (1 / 2) * matPow (krausChannel K σ) hΦσ (-1 / 2))).trace
              = ((krausChannel K σ * matPow (krausChannel K σ) hΦσ (-1 / 2) *
                  (matPow (krausChannel K ρ) hΦρ (1 / 2) * matPow (krausChannel K ρ) hΦρ (1 / 2))) *
                  matPow (krausChannel K σ) hΦσ (-1 / 2)).trace := by simp only [Matrix.mul_assoc]
          _ = (matPow (krausChannel K σ) hΦσ (-1 / 2) *
                (krausChannel K σ * matPow (krausChannel K σ) hΦσ (-1 / 2) *
                  krausChannel K ρ)).trace := by
                rw [matPow_half_mul_half_local]
                exact Matrix.trace_mul_comm _ _
          _ = ((matPow (krausChannel K σ) hΦσ (-1 / 2) *
                (matPow (krausChannel K σ) hΦσ (1 / 2) * matPow (krausChannel K σ) hΦσ (1 / 2)) *
                matPow (krausChannel K σ) hΦσ (-1 / 2)) * krausChannel K ρ).trace := by
                rw [matPow_half_mul_half_local]
                simp only [Matrix.mul_assoc]
          _ = (krausChannel K ρ).trace := by
                rw [← Matrix.mul_assoc (matPow (krausChannel K σ) hΦσ (-1 / 2)),
                  matPow_neg_half_mul_half_local, one_mul, matPow_half_mul_neg_half_local, one_mul]
      rw [hLHS, hRHS, hTrρ]
    have hIntertwine : ∀ a : Fin k, Z * K a = K a * krausAdjoint K Z :=
      (krausAdjoint_kadison_schwarz_trace K hTP hσ Z).2.mp hTraceEq
    have hCong :
        krausAdjoint K
          (matPow (krausChannel K σ) hΦσ (-1 / 2) * krausChannel K ρ *
            matPow (krausChannel K σ) hΦσ (-1 / 2)) =
        matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2) := by
      have hZZ : Zᴴ * Z =
          matPow (krausChannel K σ) hΦσ (-1 / 2) * krausChannel K ρ *
            matPow (krausChannel K σ) hΦσ (-1 / 2) := by
        dsimp only [Z]
        rw [Matrix.conjTranspose_mul, matPow_half_conjTranspose_local,
          matPow_neg_half_conjTranspose_local]
        calc
          matPow (krausChannel K σ) hΦσ (-1 / 2) * matPow (krausChannel K ρ) hΦρ (1 / 2) *
              (matPow (krausChannel K ρ) hΦρ (1 / 2) * matPow (krausChannel K σ) hΦσ (-1 / 2))
              = matPow (krausChannel K σ) hΦσ (-1 / 2) *
                  (matPow (krausChannel K ρ) hΦρ (1 / 2) * matPow (krausChannel K ρ) hΦρ (1 / 2)) *
                  matPow (krausChannel K σ) hΦσ (-1 / 2) := by simp only [Matrix.mul_assoc]
          _ = matPow (krausChannel K σ) hΦσ (-1 / 2) * krausChannel K ρ *
                matPow (krausChannel K σ) hΦσ (-1 / 2) := by rw [matPow_half_mul_half_local]
      rw [← hZZ]
      calc
        krausAdjoint K (Zᴴ * Z)
            = ∑ a : Fin k, (K a)ᴴ * Zᴴ * (Z * K a) := by
              simp only [krausAdjoint, Matrix.mul_assoc]
        _ = ∑ a : Fin k, (K a)ᴴ * Zᴴ * (K a * krausAdjoint K Z) := by
              refine Finset.sum_congr rfl fun a _ => by rw [hIntertwine a]
        _ = (∑ a : Fin k, (K a)ᴴ * Zᴴ * K a) * krausAdjoint K Z := by
              simp only [Finset.sum_mul, Matrix.mul_assoc]
        _ = (krausAdjoint K Z)ᴴ * krausAdjoint K Z := by
              rw [krausAdjoint_conjTranspose]
              rfl
        _ = matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2) := by
              rw [hAdjZ, Matrix.conjTranspose_mul, matPow_half_conjTranspose_local,
                matPow_neg_half_conjTranspose_local]
              calc
                matPow σ hσ (-1 / 2) * matPow ρ hρ (1 / 2) *
                    (matPow ρ hρ (1 / 2) * matPow σ hσ (-1 / 2))
                    = matPow σ hσ (-1 / 2) * (matPow ρ hρ (1 / 2) * matPow ρ hρ (1 / 2)) *
                        matPow σ hσ (-1 / 2) := by simp only [Matrix.mul_assoc]
                _ = matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2) := by
                      rw [matPow_half_mul_half_local]
    have hPetz := thm_kraus_cptp_petz_recovery_channel_and_sufficiency K hTP σ hσ hΦσ
    exact (hPetz.2.2.2.2.2.2.1 ρ).mpr hCong
  · -- Direction `←`: `ℛ_{σ, Φ}(Φ(ρ)) = ρ → D(Φ(ρ) ‖ Φ(σ)) = D(ρ ‖ σ)` (1-line DPI on `ℛ`)
    intro hRec
    have hPetz := thm_kraus_cptp_petz_recovery_channel_and_sufficiency K hTP σ hσ hΦσ
    have hPetzTP : ∑ a : Fin k, (petzKraus K σ hσ hΦσ a)ᴴ * petzKraus K σ hσ hΦσ a = 1 := hPetz.1
    have hPetzRef : krausChannel (petzKraus K σ hσ hΦσ) (krausChannel K σ) = σ := hPetz.2.2.2.1
    have hPetzRho : krausChannel (petzKraus K σ hσ hΦσ) (krausChannel K ρ) = ρ := hRec
    have hRevDPI := data_processing_inequality (petzKraus K σ hσ hΦσ) hPetzTP
      (krausChannel K ρ) (krausChannel K σ) hΦρ hΦσ
      (by rwa [hPetzRho]) (by rwa [hPetzRef])
    rw [hPetzRho, hPetzRef] at hRevDPI
    exact le_antisymm hDPI hRevDPI

end PetzRelativeEntropy

/-! ## Section 4: Tomita-Takesaki Modular Conjugation and Powers Type `III_λ` Non-Traciality -/

section TomitaPowersTypeIII

private lemma gns_prod_bool_sum (f : Bool → ℝ) (N : ℕ) :
    ∑ x : Fin N → Bool, ∏ i : Fin N, f (x i) = (f false + f true) ^ N := by
  have hProd : (∏ _i : Fin N, ∑ b : Bool, f b) = ∑ x : Fin N → Bool, ∏ i : Fin N, f (x i) :=
    Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => f b)
  rw [← hProd]
  simp only [Fintype.sum_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring_nf

private lemma prod_bool_pow_eq (c : ℝ) {N : ℕ} (x : Fin N → Bool) :
    (∏ i : Fin N, if x i = true then c else 1) =
      c ^ (Finset.univ.filter fun i : Fin N => x i = true).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma powersWeight_pos {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (x : Fin N → Bool) :
    0 < powersWeight lam x := by
  unfold powersWeight
  have h1 : 0 < 1 + lam := by linarith
  positivity

private lemma powersWeight_sum_eq_one {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∑ x : Fin N → Bool, powersWeight lam x = 1 := by
  unfold powersWeight
  rw [← Finset.sum_div]
  have hNum :
      ∑ x : Fin N → Bool, lam ^ (Finset.univ.filter fun i : Fin N => x i = true).card =
        (1 + lam) ^ N := by
    have hEq := gns_prod_bool_sum (fun b : Bool => if b = true then lam else 1) N
    simp only [Bool.false_eq_true, ↓reduceIte] at hEq
    rw [← hEq]
    refine Finset.sum_congr rfl fun x _ => (prod_bool_pow_eq lam x).symm
  rw [hNum]
  have hDen : (1 + lam) ^ N ≠ 0 := pow_ne_zero N (by linarith)
  exact div_self hDen

private lemma real_sqrt_pow {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    Real.sqrt (a ^ m) = (Real.sqrt a) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha k), ih]

private lemma powersWeight_bhattacharyya {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∑ x : Fin N → Bool, Real.sqrt (powersWeight lam x * (2 : ℝ)⁻¹ ^ N) =
      ((1 + Real.sqrt lam) / Real.sqrt (2 * (1 + lam))) ^ N := by
  have h1lam : 0 < 1 + lam := by linarith
  have h2lam : 0 < 2 * (1 + lam) := by linarith
  have hTerm : ∀ x : Fin N → Bool,
      Real.sqrt (powersWeight lam x * (2 : ℝ)⁻¹ ^ N) =
        (Real.sqrt (2 * (1 + lam)) ^ N)⁻¹ *
          (Real.sqrt lam) ^ (Finset.univ.filter fun i : Fin N => x i = true).card := by
    intro x
    set w := (Finset.univ.filter fun i : Fin N => x i = true).card
    unfold powersWeight
    have hPow : lam ^ w / (1 + lam) ^ N * (2 : ℝ)⁻¹ ^ N =
        lam ^ w / (2 * (1 + lam)) ^ N := by
      have h2ne : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      have h1ne : (1 + lam) ^ N ≠ 0 := pow_ne_zero N h1lam.ne'
      rw [mul_pow, inv_pow, div_mul_eq_mul_div]
      field_simp [h1ne, h2ne]
    rw [hPow, Real.sqrt_div (pow_nonneg hlam.le w), real_sqrt_pow hlam.le w,
      real_sqrt_pow h2lam.le N, div_eq_inv_mul]
  simp_rw [hTerm]
  rw [← Finset.mul_sum]
  have hSum :
      ∑ x : Fin N → Bool,
          (Real.sqrt lam) ^ (Finset.univ.filter fun i : Fin N => x i = true).card =
        (1 + Real.sqrt lam) ^ N := by
    have hEq := gns_prod_bool_sum (fun b : Bool => if b = true then Real.sqrt lam else 1) N
    simp only [Bool.false_eq_true, ↓reduceIte] at hEq
    rw [← hEq]
    refine Finset.sum_congr rfl fun x _ => (prod_bool_pow_eq (Real.sqrt lam) x).symm
  rw [hSum, div_pow, div_eq_inv_mul]

private lemma hellinger_le_l1_pointwise {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b - 2 * Real.sqrt (a * b) ≤ |a - b| := by
  have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
  have hsqb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
  have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  have hLHS : a + b - 2 * Real.sqrt (a * b) = (Real.sqrt a - Real.sqrt b) ^ 2 := by
    rw [hmul]
    nlinarith [hsqa, hsqb]
  have hRHS : |a - b| = |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
    have hdiff : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
      nlinarith [hsqa, hsqb]
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  have hLe : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  rw [hLHS, hRHS, ← sq_abs]
  rw [sq]
  exact mul_le_mul_of_nonneg_left hLe (abs_nonneg _)

private lemma powers_bhattacharyya_base_lt_one {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) :
    0 ≤ (1 + Real.sqrt lam) / Real.sqrt (2 * (1 + lam)) ∧
    (1 + Real.sqrt lam) / Real.sqrt (2 * (1 + lam)) < 1 := by
  have h2lam : 0 < 2 * (1 + lam) := by linarith
  have hDenPos : 0 < Real.sqrt (2 * (1 + lam)) := Real.sqrt_pos.mpr h2lam
  have hNumNN : 0 ≤ 1 + Real.sqrt lam := by positivity
  refine ⟨div_nonneg hNumNN hDenPos.le, ?_⟩
  rw [div_lt_one hDenPos]
  have hSqrtLt : Real.sqrt lam < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hlam.le hlam1
  have hSqLt : (1 + Real.sqrt lam) ^ 2 < 2 * (1 + lam) := by
    have hsq : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam.le
    nlinarith [sq_pos_of_pos (sub_pos.mpr hSqrtLt)]
  calc
    1 + Real.sqrt lam = Real.sqrt ((1 + Real.sqrt lam) ^ 2) := (Real.sqrt_sq hNumNN).symm
    _ < Real.sqrt (2 * (1 + lam)) := Real.sqrt_lt_sqrt (sq_nonneg _) hSqLt

private lemma powers_weight_ratio_zpow {lam : ℝ} (hlam : 0 < lam) {N : ℕ}
    (x y : Fin N → Bool) :
    powersWeight lam x / powersWeight lam y =
      lam ^ (((Finset.univ.filter fun i : Fin N => x i = true).card : ℤ) -
        ((Finset.univ.filter fun i : Fin N => y i = true).card : ℤ)) := by
  unfold powersWeight
  have hDen : (1 + lam) ^ N ≠ 0 := pow_ne_zero N (by linarith)
  rw [div_div_div_cancel_right₀ hDen, zpow_sub₀ hlam.ne', zpow_natCast, zpow_natCast]

private lemma powers_card_lt_fin (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter fun i : Fin N => decide (i.1 < m) = true).card = m := by
  have hEquiv :
      (Finset.univ.filter fun i : Fin N => decide (i.1 < m) = true) =
        Finset.univ.image (fun j : Fin m => (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin N)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, hj⟩
      rw [← hj]
      exact j.2
  rw [hEquiv, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (congr_arg (fun z : Fin N => z.val) hab)

/-- **Headline Theorem 3 (Tomita-Takesaki Polar Decomposition `S = J Δ^{1/2}`, Commutant
Bijection `J M J = M'`, Modular Stability, and Powers Type `III_λ` Non-Traciality).**
1. **Tomita-Takesaki Modular Theory:** For any finite-dimensional faithful state `ρ.PosDef` on
   `Matrix n n ℂ`, with GNS inner product `gnsInner ρ A B = Tr(ρ Aᴴ B)`, Tomita operator
   `tomitaS A = Aᴴ`, modular powers `tomitaDelta ρ hρ z A = ρ^z A ρ^{-z}`, and modular conjugation
   `tomitaJ ρ hρ A = ρ^{1/2} Aᴴ ρ^{-1/2}`:
   - `gnsInner ρ` is strictly positive definite (`A ≠ 0 → 0 < (gnsInner ρ A A).re`);
   - exact polar decomposition `J ∘ Δ^{1/2} = S`;
   - `J` is an anti-unitary involution (`J² = id`, `J(c•A + B) = c̄•J(A) + J(B)`,
     `⟨J A, J B⟩_ρ = star ⟨A, B⟩_ρ`);
   - modular conjugation inversion `J ∘ Δ^{1/2} ∘ J = Δ^{-1/2}`;
   - exact Tomita-Takesaki commutant theorem `J ∘ L_A ∘ J = R_{J A}` (commuting with all `L_B` and
     mapping `M` bijectively onto `M'`), plus the Hilbert-Schmidt form `(A * Yᴴ)ᴴ = Y * Aᴴ`;
   - exact modular automorphism invariance `Δ^{it} ∘ L_A ∘ Δ^{-it} = L_{σ_t^ρ(A)}`.
2. **Powers Type `III_λ` Non-Traciality and Orthogonal Singularity (`0 < λ < 1`):**
   - For every `N : ℕ`, `powersState lam N` is a strictly positive definite trace-1 state whose
     modular eigenvalue ratios span `{λ^k | -N ≤ k ≤ N}` exactly;
   - For every `N ≥ 1`, `powersState lam N` satisfies the `λ`-KMS single-site flip ratio, and NO
     state `ω` obeying that `λ`-KMS ratio with nonzero expectation can be tracial;
   - The `ℓ¹` total-variation distance between `ρ_λ^{(N)}` and the unique normalized trace
     `τ_N = 2^{-N} I` satisfies the explicit exponential Bhattacharyya bound
     `2 - 2 ((1 + √λ) / √(2(1 + λ)))^N ≤ ‖ρ_λ^{(N)} - τ_N‖_1 ≤ 2` and converges to `2` as
     `N → ∞`, witnessing orthogonal singularity of Powers Type `III_λ` vs Type `II₁`.

Does not prove: Connes's full classification of injective Type III factors, the infinite-dimensional
unbounded Tomita-Takesaki theorem on non-type-I von Neumann algebras, or Araki-Woods ITPFI factor
isomorphism invariants beyond Powers `III_λ` non-traciality and `ℓ¹` singularity. -/
theorem thm_tomita_takesaki_modular_conjugation_and_powers_type_iii_nontraciality
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) :
    ((∀ A : Matrix n n ℂ, A ≠ 0 → 0 < (gnsInner ρ A A).re) ∧
      (∀ A : Matrix n n ℂ, tomitaJ ρ hρ (tomitaDelta ρ hρ (1 / 2) A) = tomitaS A) ∧
      (∀ A : Matrix n n ℂ, tomitaJ ρ hρ (tomitaJ ρ hρ A) = A) ∧
      (∀ (c : ℂ) (A B : Matrix n n ℂ),
        tomitaJ ρ hρ (c • A + B) = star c • tomitaJ ρ hρ A + tomitaJ ρ hρ B) ∧
      (∀ A B : Matrix n n ℂ,
        gnsInner ρ (tomitaJ ρ hρ A) (tomitaJ ρ hρ B) = star (gnsInner ρ A B)) ∧
      (∀ A : Matrix n n ℂ,
        tomitaJ ρ hρ (tomitaDelta ρ hρ (1 / 2) (tomitaJ ρ hρ A)) =
          tomitaDelta ρ hρ (-1 / 2) A) ∧
      (∀ A X : Matrix n n ℂ,
        tomitaJ ρ hρ (leftMul A (tomitaJ ρ hρ X)) = rightMul (tomitaJ ρ hρ A) X) ∧
      (∀ A B X : Matrix n n ℂ,
        leftMul B (tomitaJ ρ hρ (leftMul A (tomitaJ ρ hρ X))) =
          tomitaJ ρ hρ (leftMul A (tomitaJ ρ hρ (leftMul B X)))) ∧
      (∀ A : Matrix n n ℂ, ∃ B : Matrix n n ℂ, ∀ X : Matrix n n ℂ,
        tomitaJ ρ hρ (leftMul B (tomitaJ ρ hρ X)) = rightMul A X) ∧
      (∀ A Y : Matrix n n ℂ, tomitaS (leftMul A (tomitaS Y)) = rightMul Aᴴ Y) ∧
      (∀ (t : ℝ) (A X : Matrix n n ℂ),
        tomitaDelta ρ hρ (Complex.I * (t : ℂ))
          (leftMul A (tomitaDelta ρ hρ (-(Complex.I * (t : ℂ))) X)) =
            leftMul (modularFlow ρ hρ (t : ℂ) A) X)) ∧
    ((∀ N : ℕ, (powersState lam N).PosDef ∧ (powersState lam N).trace = 1) ∧
      (∀ (N : ℕ) (x y : Fin N → Bool),
        powersWeight lam x / powersWeight lam y =
          lam ^ (((Finset.univ.filter fun i : Fin N => x i = true).card : ℤ) -
            ((Finset.univ.filter fun i : Fin N => y i = true).card : ℤ))) ∧
      (∀ (N : ℕ) (k : ℤ), -(N : ℤ) ≤ k → k ≤ (N : ℤ) →
        ∃ x y : Fin N → Bool, powersWeight lam x / powersWeight lam y = lam ^ k) ∧
      (∀ N : ℕ, 1 ≤ N →
        let x₀ : Fin N → Bool := fun _ => false
        let x₁ : Fin N → Bool := fun i => decide (i.1 = 0)
        let E₀₁ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.single x₀ x₁ 1
        let E₁₀ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.single x₁ x₀ 1
        (powersState lam N * E₁₀ * E₀₁).trace = (lam : ℂ) * (powersState lam N * E₀₁ * E₁₀).trace ∧
        ∀ ω : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
          (ω * E₁₀ * E₀₁).trace = (lam : ℂ) * (ω * E₀₁ * E₁₀).trace →
          (ω * E₀₁ * E₁₀).trace ≠ 0 →
          ¬ (∀ A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
            (ω * A * B).trace = (ω * B * A).trace)) ∧
      (∀ N : ℕ,
        2 - 2 * ((1 + Real.sqrt lam) / Real.sqrt (2 * (1 + lam))) ^ N ≤
          ∑ x : Fin N → Bool, |powersWeight lam x - (2 : ℝ)⁻¹ ^ N| ∧
        ∑ x : Fin N → Bool, |powersWeight lam x - (2 : ℝ)⁻¹ ^ N| ≤ 2) ∧
      Tendsto (fun N : ℕ => ∑ x : Fin N → Bool, |powersWeight lam x - (2 : ℝ)⁻¹ ^ N|)
        atTop (𝓝 2)) := by
  set P : Matrix n n ℂ := matPow ρ hρ (1 / 2)
  set Q : Matrix n n ℂ := matPow ρ hρ (-1 / 2)
  have hP1 : P * Q = 1 := matPow_half_mul_neg_half_local ρ hρ
  have hP2 : Q * P = 1 := matPow_neg_half_mul_half_local ρ hρ
  have hPP : P * P = ρ := matPow_half_mul_half_local ρ hρ
  have hPH1 : Pᴴ = P := matPow_half_conjTranspose_local ρ hρ
  have hPH2 : Qᴴ = Q := matPow_neg_half_conjTranspose_local ρ hρ
  have hJdef : ∀ A : Matrix n n ℂ, tomitaJ ρ hρ A = P * Aᴴ * Q := fun _ => rfl
  have hJinv : ∀ A : Matrix n n ℂ, tomitaJ ρ hρ (tomitaJ ρ hρ A) = A := by
    intro A
    rw [hJdef, hJdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hPH1, hPH2]
    calc
      P * (Q * (A * P)) * Q = (P * Q) * A * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hP1, one_mul, mul_one]
  have hJMJ : ∀ A X : Matrix n n ℂ,
      tomitaJ ρ hρ (leftMul A (tomitaJ ρ hρ X)) = rightMul (tomitaJ ρ hρ A) X := by
    intro A X
    unfold leftMul rightMul
    rw [hJdef, hJdef, hJdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPH1, hPH2]
    calc
      P * (Q * (X * P) * Aᴴ) * Q = (P * Q) * X * (P * Aᴴ * Q) := by simp only [Matrix.mul_assoc]
      _ = X * (P * Aᴴ * Q) := by rw [hP1, one_mul]
  have hL1Bounds : ∀ N : ℕ,
      2 - 2 * ((1 + Real.sqrt lam) / Real.sqrt (2 * (1 + lam))) ^ N ≤
        ∑ x : Fin N → Bool, |powersWeight lam x - (2 : ℝ)⁻¹ ^ N| ∧
      ∑ x : Fin N → Bool, |powersWeight lam x - (2 : ℝ)⁻¹ ^ N| ≤ 2 := by
    intro N
    have hSumP : ∑ x : Fin N → Bool, powersWeight lam x = 1 := powersWeight_sum_eq_one hlam N
    have hSumQ : ∑ _x : Fin N → Bool, (2 : ℝ)⁻¹ ^ N = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, mul_inv_cancel₀ (pow_ne_zero N two_ne_zero)]
    constructor
    · have hLower :
          ∑ x : Fin N → Bool,
              (powersWeight lam x + (2 : ℝ)⁻¹ ^ N -
                2 * Real.sqrt (powersWeight lam x * (2 : ℝ)⁻¹ ^ N)) ≤
            ∑ x : Fin N → Bool, |powersWeight lam x - (2 : ℝ)⁻¹ ^ N| :=
        Finset.sum_le_sum fun x _ =>
          hellinger_le_l1_pointwise (powersWeight_pos hlam x).le (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ N)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hSumP, hSumQ, powersWeight_bhattacharyya hlam N] at hLower
      linarith
    · calc
        ∑ x : Fin N → Bool, |powersWeight lam x - (2 : ℝ)⁻¹ ^ N|
            ≤ ∑ x : Fin N → Bool, (powersWeight lam x + (2 : ℝ)⁻¹ ^ N) := by
              refine Finset.sum_le_sum fun x _ => ?_
              calc
                |powersWeight lam x - (2 : ℝ)⁻¹ ^ N|
                    ≤ |powersWeight lam x| + |(2 : ℝ)⁻¹ ^ N| := abs_sub _ _
                _ = powersWeight lam x + (2 : ℝ)⁻¹ ^ N := by
                    rw [abs_of_nonneg (powersWeight_pos hlam x).le,
                      abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ N)]
        _ = (∑ x : Fin N → Bool, powersWeight lam x) + ∑ _x : Fin N → Bool, (2 : ℝ)⁻¹ ^ N :=
              Finset.sum_add_distrib
        _ = 2 := by rw [hSumP, hSumQ]; norm_num
  refine ⟨⟨?_, ?_, hJinv, ?_, ?_, ?_, hJMJ, ?_, ?_, ?_, ?_⟩,
    ⟨?_, fun _ x y => powers_weight_ratio_zpow hlam x y, ?_, ?_, hL1Bounds, ?_⟩⟩
  · -- Strict positivity of GNS inner product
    intro A hA
    have hPos := trace_posDef_mul_conjTranspose_mul hρ A
    unfold gnsInner
    rw [Matrix.mul_assoc]
    exact lt_of_le_of_ne hPos.1 (fun h0 => hA (hPos.2.mp h0.symm))
  · -- Exact polar decomposition `J ∘ Δ^{1/2} = S`
    intro A
    have hD : tomitaDelta ρ hρ (1 / 2) A = P * A * Q := by
      unfold tomitaDelta
      have hNeg : -(1 / 2 : ℂ) = -1 / 2 := by ring
      rw [hNeg]
    rw [hJdef, hD]
    unfold tomitaS
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH1, hPH2]
    calc
      P * (Q * (Aᴴ * P)) * Q = (P * Q) * Aᴴ * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = Aᴴ := by rw [hP1, one_mul, mul_one]
  · -- Antilinearity of `J`
    intro c A B
    rw [hJdef, hJdef, hJdef, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · -- Anti-unitarity of `J`
    intro A B
    unfold gnsInner
    rw [hJdef, hJdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hPH1, hPH2]
    have hMid : Q * ρ * Q = 1 := by
      calc
        Q * ρ * Q = Q * (P * P) * Q := by rw [hPP]
        _ = (Q * P) * (P * Q) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hP2, hP1, one_mul]
    have hLHS :
        (ρ * (Q * (A * P)) * (P * Bᴴ * Q)).trace = (Bᴴ * A * ρ).trace := by
      calc
        (ρ * (Q * (A * P)) * (P * Bᴴ * Q)).trace
            = ((ρ * Q * A * (P * P) * Bᴴ) * Q).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * (ρ * Q * A * ρ * Bᴴ)).trace := by
              rw [hPP]
              exact Matrix.trace_mul_comm _ _
        _ = ((Q * ρ * Q) * (A * ρ * Bᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((A * ρ) * Bᴴ).trace := by rw [hMid, one_mul]
        _ = (Bᴴ * (A * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = (Bᴴ * A * ρ).trace := by simp only [Matrix.mul_assoc]
    have hRHS : star (ρ * Aᴴ * B).trace = (Bᴴ * A * ρ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hρ.isHermitian.eq, Matrix.mul_assoc]
    rw [hLHS, hRHS]
  · -- Modular conjugation inversion `J ∘ Δ^{1/2} ∘ J = Δ^{-1/2}`
    intro A
    have hD1 : tomitaDelta ρ hρ (1 / 2) (tomitaJ ρ hρ A) = P * (P * Aᴴ * Q) * Q := by
      unfold tomitaDelta
      have hNeg : -(1 / 2 : ℂ) = -1 / 2 := by ring
      rw [hNeg, hJdef]
    have hD2 : tomitaDelta ρ hρ (-1 / 2) A = Q * A * P := by
      unfold tomitaDelta
      have hNeg : -(-1 / 2 : ℂ) = 1 / 2 := by ring
      rw [hNeg]
    rw [hJdef, hD1, hD2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hPH1, hPH2]
    have hNegHalf : P * (Q * Q) = Q := by rw [← Matrix.mul_assoc, hP1, one_mul]
    have hPosHalf : (P * P) * Q = P := by rw [Matrix.mul_assoc, hP1, mul_one]
    calc
      P * (Q * (Q * (A * P) * P)) * Q
          = (P * (Q * Q)) * A * ((P * P) * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * A * P := by rw [hNegHalf, hPosHalf]
  · -- Commutant relation `L_B (J L_A J X) = J L_A J (L_B X)`
    intro A B X
    rw [hJMJ A X, hJMJ A (leftMul B X)]
    simp only [leftMul, rightMul, Matrix.mul_assoc]
  · -- Bijectivity onto `M'`
    intro A
    refine ⟨tomitaJ ρ hρ A, fun X => ?_⟩
    rw [hJMJ (tomitaJ ρ hρ A) X, hJinv A]
  · -- Hilbert-Schmidt form `(A * Yᴴ)ᴴ = Y * Aᴴ`
    intro A Y
    unfold tomitaS leftMul rightMul
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · -- Modular automorphism invariance `Δ^{it} L_A Δ^{-it} = L_{σ_t^ρ(A)}`
    intro t A X
    unfold tomitaDelta leftMul modularFlow
    have hInv : matPow ρ hρ (-(Complex.I * (t : ℂ))) * matPow ρ hρ (Complex.I * (t : ℂ)) = 1 := by
      rw [← matPow_add_local]
      have h0 : -(Complex.I * (t : ℂ)) + Complex.I * (t : ℂ) = 0 := by ring
      rw [h0, matPow_zero_local]
    have hNegNeg : -(-(Complex.I * (t : ℂ))) = Complex.I * (t : ℂ) := neg_neg _
    rw [hNegNeg]
    calc
      matPow ρ hρ (Complex.I * (t : ℂ)) *
          (A * (matPow ρ hρ (-(Complex.I * (t : ℂ))) * X * matPow ρ hρ (Complex.I * (t : ℂ)))) *
          matPow ρ hρ (-(Complex.I * (t : ℂ)))
          = (matPow ρ hρ (Complex.I * (t : ℂ)) * A * matPow ρ hρ (-(Complex.I * (t : ℂ)))) *
              X * (matPow ρ hρ (Complex.I * (t : ℂ)) * matPow ρ hρ (-(Complex.I * (t : ℂ)))) := by
            simp only [Matrix.mul_assoc]
      _ = (matPow ρ hρ (Complex.I * (t : ℂ)) * A * matPow ρ hρ (-(Complex.I * (t : ℂ)))) * X := by
            have hInv2 :
                matPow ρ hρ (Complex.I * (t : ℂ)) * matPow ρ hρ (-(Complex.I * (t : ℂ))) = 1 := by
              rw [← matPow_add_local]
              have h0 : Complex.I * (t : ℂ) + -(Complex.I * (t : ℂ)) = 0 := by ring
              rw [h0, matPow_zero_local]
            rw [hInv2, mul_one]
  · -- Powers state `PosDef` and `trace = 1`
    intro N
    constructor
    · unfold powersState
      rw [Matrix.posDef_diagonal_iff]
      intro x
      exact Complex.pos_iff.mpr ⟨powersWeight_pos hlam x, rfl⟩
    · unfold powersState
      rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, powersWeight_sum_eq_one hlam N,
        Complex.ofReal_one]
  · -- Full modular spectrum `{λ^k | -N ≤ k ≤ N}` achieved
    intro N k hkLow hkHigh
    rcases le_or_gt (0 : ℤ) k with hk0 | hkNeg
    · set m : ℕ := k.toNat
      have hmEq : (m : ℤ) = k := Int.toNat_of_nonneg hk0
      have hmLe : m ≤ N := by omega
      let x : Fin N → Bool := fun i => decide (i.1 < m)
      let y : Fin N → Bool := fun _ => false
      refine ⟨x, y, ?_⟩
      rw [powers_weight_ratio_zpow hlam x y, powers_card_lt_fin N m hmLe]
      have hy0 : (Finset.univ.filter fun i : Fin N => y i = true).card = 0 := by
        simp [y]
      rw [hy0, Nat.cast_zero, sub_zero, hmEq]
    · set m : ℕ := (-k).toNat
      have hmEq : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have hmLe : m ≤ N := by omega
      let x : Fin N → Bool := fun _ => false
      let y : Fin N → Bool := fun i => decide (i.1 < m)
      refine ⟨x, y, ?_⟩
      rw [powers_weight_ratio_zpow hlam x y, powers_card_lt_fin N m hmLe]
      have hx0 : (Finset.univ.filter fun i : Fin N => x i = true).card = 0 := by
        simp [x]
      rw [hx0, Nat.cast_zero, zero_sub, hmEq, neg_neg]
  · -- Local `λ`-KMS ratio and non-traciality obstruction on `M_{2^N}(ℂ)`
    intro N hN x₀ x₁ E₀₁ E₁₀
    have hE1001 : E₁₀ * E₀₁ = Matrix.single x₁ x₁ (1 : ℂ) := by
      dsimp only [E₁₀, E₀₁]
      rw [Matrix.single_mul_single_same, one_mul]
    have hE0110 : E₀₁ * E₁₀ = Matrix.single x₀ x₀ (1 : ℂ) := by
      dsimp only [E₀₁, E₁₀]
      rw [Matrix.single_mul_single_same, one_mul]
    have hTrSingle : ∀ (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (x : Fin N → Bool),
        (M * Matrix.single x x (1 : ℂ)).trace = M x x := by
      intro M x
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hmem; exact absurd (Finset.mem_univ x) hmem
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Ne.symm ha]
      · intro hmem; exact absurd (Finset.mem_univ x) hmem
    have hCard0 : (Finset.univ.filter fun i : Fin N => x₀ i = true).card = 0 := by
      simp [x₀]
    have hCard1 : (Finset.univ.filter fun i : Fin N => x₁ i = true).card = 1 := by
      have h1 : (Finset.univ.filter fun i : Fin N => x₁ i = true) =
          {⟨0, hN⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x₁,
          decide_eq_true_eq, Fin.ext_iff]
      rw [h1, Finset.card_singleton]
    constructor
    · rw [Matrix.mul_assoc, hE1001, Matrix.mul_assoc, hE0110, hTrSingle, hTrSingle]
      simp only [powersState, Matrix.diagonal_apply_eq, powersWeight, hCard0, hCard1,
        pow_zero, pow_one]
      push_cast
      ring
    · intro ω hKMS hNe0 hTracial
      have hEq := hTracial E₁₀ E₀₁
      rw [hKMS] at hEq
      have hLamEq1 : (lam : ℂ) = 1 := by
        have h1 : ((lam : ℂ) - 1) * (ω * E₀₁ * E₁₀).trace = 0 := by
          linear_combination hEq
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hNe0)
      have hLamReal : lam = 1 := Complex.ofReal_injective hLamEq1
      linarith
  · -- Exponential `ℓ¹` total-variation convergence `‖ρ_λ^{(N)} - τ_N‖_1 → 2`
    set c : ℝ := (1 + Real.sqrt lam) / Real.sqrt (2 * (1 + lam))
    have hc := powers_bhattacharyya_base_lt_one hlam hlam1
    have hPow0 : Tendsto (fun N : ℕ => c ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hc.1 hc.2
    have hLowLim : Tendsto (fun N : ℕ => 2 - 2 * c ^ N) atTop (𝓝 2) := by
      have h : Tendsto (fun N : ℕ => (2 : ℝ) - 2 * c ^ N) atTop (𝓝 ((2 : ℝ) - 2 * 0)) :=
        tendsto_const_nhds.sub (hPow0.const_mul (2 : ℝ))
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLowLim tendsto_const_nhds
      (fun N => (hL1Bounds N).1) (fun N => (hL1Bounds N).2)

end TomitaPowersTypeIII

/-! ## Section 5: Haag / Shale-Stinespring Bogoliubov Unitary Inequivalence -/

section HaagShaleStinespring

private lemma bogo_one_add_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hjNN : 0 ≤ a j := ha j (Finset.mem_insert_self j t)
    have htNN : ∀ i ∈ t, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hSumNN : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg htNN
    have hIH := ih htNN
    nlinarith

private lemma bogo_cosh_sq_eq (x : ℝ) : (Real.cosh x) ^ 2 = 1 + (Real.sinh x) ^ 2 := by
  have h := Real.cosh_sq' x
  linarith

private lemma bogo_inv_cosh_bounds (x : ℝ) :
    Real.exp (-(1 / 2) * (Real.sinh x) ^ 2) ≤ (Real.cosh x)⁻¹ ∧
    (Real.cosh x)⁻¹ = (Real.sqrt (1 + (Real.sinh x) ^ 2))⁻¹ := by
  have hCoshPos : 0 < Real.cosh x := Real.cosh_pos x
  have hSq : (Real.cosh x) ^ 2 = 1 + (Real.sinh x) ^ 2 := bogo_cosh_sq_eq x
  have hSqrt : Real.cosh x = Real.sqrt (1 + (Real.sinh x) ^ 2) := by
    rw [← hSq, Real.sqrt_sq hCoshPos.le]
  refine ⟨?_, by rw [hSqrt]⟩
  have hExpLe : 1 + (Real.sinh x) ^ 2 ≤ Real.exp ((Real.sinh x) ^ 2) := by
    linarith [Real.add_one_le_exp ((Real.sinh x) ^ 2)]
  have hCoshLe : Real.cosh x ≤ Real.exp ((1 / 2) * (Real.sinh x) ^ 2) := by
    rw [hSqrt]
    calc
      Real.sqrt (1 + (Real.sinh x) ^ 2)
          ≤ Real.sqrt (Real.exp ((Real.sinh x) ^ 2)) := Real.sqrt_le_sqrt hExpLe
      _ = Real.sqrt ((Real.exp ((1 / 2) * (Real.sinh x) ^ 2)) ^ 2) := by
            rw [← Real.exp_nat_mul]
            congr 2
            ring
      _ = Real.exp ((1 / 2) * (Real.sinh x) ^ 2) :=
            Real.sqrt_sq (Real.exp_pos _).le
  have hInv := inv_anti₀ hCoshPos hCoshLe
  rw [← Real.exp_neg] at hInv
  have hNeg : -((1 / 2) * (Real.sinh x) ^ 2) = -(1 / 2) * (Real.sinh x) ^ 2 := by ring
  rwa [hNeg] at hInv

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a t))
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hIH := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t)) hIH hft hga

private lemma bogo_overlap_sandwich (r : ℕ → ℝ) (N : ℕ) :
    Real.exp (-(1 / 2) * ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2) ≤ bogoOverlap r N ∧
    bogoOverlap r N ≤ (Real.sqrt (1 + ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2))⁻¹ := by
  constructor
  · have hExpProd :
        Real.exp (-(1 / 2) * ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2) =
          ∏ k ∈ Finset.range N, Real.exp (-(1 / 2) * (Real.sinh (r k)) ^ 2) := by
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hExpProd]
    unfold bogoOverlap
    exact prod_le_prod_nonneg (Finset.range N) (fun k _ => (Real.exp_pos _).le)
      (fun k _ => (bogo_inv_cosh_bounds (r k)).1)
  · have hProdLe :
        1 + ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2 ≤
          ∏ k ∈ Finset.range N, (1 + (Real.sinh (r k)) ^ 2) :=
      bogo_one_add_sum_le_prod (Finset.range N) (fun k => (Real.sinh (r k)) ^ 2)
        (fun k _ => sq_nonneg _)
    have hProdCosh :
        (∏ k ∈ Finset.range N, Real.cosh (r k)) ^ 2 =
          ∏ k ∈ Finset.range N, (1 + (Real.sinh (r k)) ^ 2) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => bogo_cosh_sq_eq (r k)
    have hCoshProdPos : 0 < ∏ k ∈ Finset.range N, Real.cosh (r k) :=
      Finset.prod_pos fun k _ => Real.cosh_pos (r k)
    have hSqrtLe :
        Real.sqrt (1 + ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2) ≤
          ∏ k ∈ Finset.range N, Real.cosh (r k) := by
      rw [← Real.sqrt_sq hCoshProdPos.le, hProdCosh]
      exact Real.sqrt_le_sqrt hProdLe
    have hSumNN : 0 ≤ ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    have hSqrtPos : 0 < Real.sqrt (1 + ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2) :=
      Real.sqrt_pos.mpr (by linarith)
    unfold bogoOverlap
    rw [Finset.prod_inv_distrib]
    exact inv_anti₀ hSqrtPos hSqrtLe

private lemma bogo_overlap_pos (r : ℕ → ℝ) (N : ℕ) : 0 < bogoOverlap r N :=
  Finset.prod_pos fun k _ => inv_pos.mpr (Real.cosh_pos (r k))

private lemma bogo_overlap_antitone (r : ℕ → ℝ) : Antitone (bogoOverlap r) := by
  refine antitone_nat_of_succ_le fun N => ?_
  unfold bogoOverlap
  rw [Finset.prod_range_succ]
  have hLe1 : (Real.cosh (r N))⁻¹ ≤ 1 := by
    have hGe1 : 1 ≤ Real.cosh (r N) := by
      nlinarith [bogo_cosh_sq_eq (r N), sq_nonneg (Real.sinh (r N)), Real.cosh_pos (r N)]
    exact inv_le_one_of_one_le₀ hGe1
  calc
    (∏ k ∈ Finset.range N, (Real.cosh (r k))⁻¹) * (Real.cosh (r N))⁻¹
        ≤ (∏ k ∈ Finset.range N, (Real.cosh (r k))⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left hLe1 (bogo_overlap_pos r N).le
    _ = ∏ k ∈ Finset.range N, (Real.cosh (r k))⁻¹ := mul_one _

private lemma real_one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  rw [Real.cosh_eq]
  have hExpGt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hExpPos : 0 < Real.exp x := Real.exp_pos x
  have hNeg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [hNeg]
  have hSq : 0 < (Real.exp x - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hExpGt)
  have hSum : 2 < Real.exp x + (Real.exp x)⁻¹ := by
    have hMul : 2 * Real.exp x < (Real.exp x + (Real.exp x)⁻¹) * Real.exp x := by
      rw [add_mul, inv_mul_cancel₀ hExpPos.ne']
      nlinarith
    exact lt_of_mul_lt_mul_right hMul hExpPos.le
  linarith

private lemma real_cosh_mono_abs {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ |b|) :
    Real.cosh a ≤ Real.cosh b := by
  have hEven : Real.cosh |b| = Real.cosh b := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_nonpos hb, Real.cosh_neg]
  rw [← hEven, Real.cosh_eq, Real.cosh_eq]
  set y := |b|
  have hy : 0 ≤ y := abs_nonneg b
  have h1 : Real.exp a ≤ Real.exp y := Real.exp_le_exp.mpr hab
  have h2 : 1 ≤ Real.exp (a + y) := Real.one_le_exp (by linarith)
  have hProd : Real.exp (-a) * Real.exp (-y) = (Real.exp (a + y))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  have hInvLe : (Real.exp (a + y))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
  have hDiff :
      (Real.exp y + Real.exp (-y)) - (Real.exp a + Real.exp (-a)) =
        (Real.exp y - Real.exp a) * (1 - Real.exp (-a) * Real.exp (-y)) := by
    have hEa : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hEy : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination Real.exp (-a) * hEy - Real.exp (-y) * hEa
  have hDiffNN : 0 ≤ (Real.exp y + Real.exp (-y)) - (Real.exp a + Real.exp (-a)) := by
    rw [hDiff, hProd]
    exact mul_nonneg (by linarith) (by linarith)
  linarith

private lemma real_sinh_sq_mono_abs {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ |b|) :
    (Real.sinh a) ^ 2 ≤ (Real.sinh b) ^ 2 := by
  have hC := real_cosh_mono_abs ha hab
  have h1 := bogo_cosh_sq_eq a
  have h2 := bogo_cosh_sq_eq b
  nlinarith [Real.cosh_pos a, Real.cosh_pos b]

private lemma tendsto_sum_range_atTop_of_not_summable {a : ℕ → ℝ}
    (ha : ∀ k : ℕ, 0 ≤ a k) (hNot : ¬ Summable a) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_contra hNotEv
  push Not at hNotEv
  have hBdd : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k ≤ M := by
    intro N
    obtain ⟨K, hKN, hKM⟩ := hNotEv N
    have hMono : ∑ k ∈ Finset.range N, a k ≤ ∑ k ∈ Finset.range K, a k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKN) fun _ _ _ => ha _
    linarith
  exact hNot (summable_of_sum_range_le ha hBdd)

/-- **Headline Theorem 4 (Haag / Shale-Stinespring Bogoliubov Unitary Inequivalence).**
1. **Canonical Bogoliubov Symplectic / CCR Preservation:** For every `r, r₁, r₂ : ℝ`, the
   single-mode Bogoliubov squeezing matrix `bogoMatrix r` satisfies `det(bogoMatrix r) = 1`,
   symplectic invariance `(bogoMatrix r)ᵀ * symplecticJ * bogoMatrix r = symplecticJ`, and the
   one-parameter hyperbolic group law `bogoMatrix r₁ * bogoMatrix r₂ = bogoMatrix (r₁ + r₂)`.
2. **Exact Two-Sided Vacuum-Overlap Sandwich:** For every mode squeezing sequence `r : ℕ → ℝ` and
   every mode cutoff `N : ℕ`,
   `exp(-(1/2) ∑_{k<N} sinh²(r_k)) ≤ ∏_{k<N} (cosh r_k)⁻¹ ≤ (1 + ∑_{k<N} sinh²(r_k))^{-1/2}`.
3. **Exact Shale-Stinespring Hilbert-Schmidt Equivalence Criterion:**
   - The vacuum overlap converges to a strictly positive limit `L > 0` if and only if
     `Summable (fun k => (Real.sinh (r k)) ^ 2)`, with explicit uniform positive lower bound
     `exp(-(1/2) ∑'_k sinh²(r_k)) ≤ bogoOverlap r N` for all `N`;
   - Equivalently, `bogoOverlap r N → 0` as `N → ∞` if and only if
     `¬ Summable (fun k => (Real.sinh (r k)) ^ 2)`.
4. **Haag's Theorem (Infinite-Volume Uniform Mass Shift):** Whenever `∃ r₀ > 0, ∀ k, r₀ ≤ |r k|`,
   the Hilbert-Schmidt norm diverges (`¬ Summable (sinh r_k)²`) and the vacuum overlap collapses
   exponentially fast to `0`: `bogoOverlap r N ≤ ((cosh r₀)⁻¹)^N → 0` as `N → ∞`.

Does not prove: Full interacting Wightman QFT axiomatic Haag's theorem (Poincaré covariance and
vacuum uniqueness on smeared field algebras) or the full infinite-dimensional Fock-space
construction of the Shale-Stinespring unitary intertwiner in the Hilbert-Schmidt case. -/
theorem thm_haag_shale_stinespring_bogoliubov_unitary_inequivalence :
    ((∀ r : ℝ, (bogoMatrix r).det = 1) ∧
      (∀ r : ℝ, (bogoMatrix r)ᵀ * symplecticJ * bogoMatrix r = symplecticJ) ∧
      (∀ r₁ r₂ : ℝ, bogoMatrix r₁ * bogoMatrix r₂ = bogoMatrix (r₁ + r₂))) ∧
    (∀ (r : ℕ → ℝ) (N : ℕ),
      Real.exp (-(1 / 2) * ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2) ≤ bogoOverlap r N ∧
      bogoOverlap r N ≤ (Real.sqrt (1 + ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2))⁻¹) ∧
    (∀ r : ℕ → ℝ,
      ((∃ L : ℝ, 0 < L ∧ Tendsto (bogoOverlap r) atTop (𝓝 L)) ↔
        Summable (fun k : ℕ => (Real.sinh (r k)) ^ 2)) ∧
      (Tendsto (bogoOverlap r) atTop (𝓝 0) ↔
        ¬ Summable (fun k : ℕ => (Real.sinh (r k)) ^ 2)) ∧
      (Summable (fun k : ℕ => (Real.sinh (r k)) ^ 2) →
        0 < Real.exp (-(1 / 2) * ∑' k : ℕ, (Real.sinh (r k)) ^ 2) ∧
        ∀ N : ℕ, Real.exp (-(1 / 2) * ∑' k : ℕ, (Real.sinh (r k)) ^ 2) ≤ bogoOverlap r N)) ∧
    (∀ (r : ℕ → ℝ) (r₀ : ℝ), 0 < r₀ → (∀ k : ℕ, r₀ ≤ |r k|) →
      ¬ Summable (fun k : ℕ => (Real.sinh (r k)) ^ 2) ∧
      (0 < (Real.cosh r₀)⁻¹ ∧ (Real.cosh r₀)⁻¹ < 1) ∧
      (∀ N : ℕ, bogoOverlap r N ≤ ((Real.cosh r₀)⁻¹) ^ N) ∧
      Tendsto (bogoOverlap r) atTop (𝓝 0)) := by
  have hNotSummTendsto0 : ∀ r : ℕ → ℝ,
      ¬ Summable (fun k : ℕ => (Real.sinh (r k)) ^ 2) →
      Tendsto (bogoOverlap r) atTop (𝓝 0) := by
    intro r hNot
    have hSumInf := tendsto_sum_range_atTop_of_not_summable (fun k => sq_nonneg (Real.sinh (r k))) hNot
    have hOneAddInf : Tendsto (fun N : ℕ => 1 + ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2)
        atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop 1 hSumInf
    have hSqrtInf : Tendsto
        (fun N : ℕ => Real.sqrt (1 + ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2))
        atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hOneAddInf
    have hUpper0 : Tendsto
        (fun N : ℕ => (Real.sqrt (1 + ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2))⁻¹)
        atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hSqrtInf
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper0
      (fun N => (bogo_overlap_pos r N).le)
      (fun N => (bogo_overlap_sandwich r N).2)
  have hSummBound : ∀ r : ℕ → ℝ, Summable (fun k : ℕ => (Real.sinh (r k)) ^ 2) →
      ∀ N : ℕ, Real.exp (-(1 / 2) * ∑' k : ℕ, (Real.sinh (r k)) ^ 2) ≤ bogoOverlap r N := by
    intro r hSumm N
    have hSumLe : ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2 ≤
        ∑' k : ℕ, (Real.sinh (r k)) ^ 2 :=
      hSumm.sum_le_tsum (Finset.range N) (fun k _ => sq_nonneg _)
    have hExpLe :
        Real.exp (-(1 / 2) * ∑' k : ℕ, (Real.sinh (r k)) ^ 2) ≤
          Real.exp (-(1 / 2) * ∑ k ∈ Finset.range N, (Real.sinh (r k)) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact hExpLe.trans (bogo_overlap_sandwich r N).1
  refine ⟨⟨?_, ?_, ?_⟩, bogo_overlap_sandwich, ?_, ?_⟩
  · -- `det (bogoMatrix r) = 1`
    intro r
    unfold bogoMatrix
    rw [Matrix.det_fin_two]
    have h := Real.cosh_sq' r
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith
  · -- Symplectic / CCR preservation `B(r)ᵀ J B(r) = J`
    intro r
    unfold bogoMatrix symplecticJ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.cosh_sq' r]
  · -- Hyperbolic group law `B(r₁) B(r₂) = B(r₁ + r₂)`
    intro r₁ r₂
    unfold bogoMatrix
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;>
      ring
  · -- Exact Shale-Stinespring biconditional
    intro r
    refine ⟨?_, ?_, fun hSumm => ⟨Real.exp_pos _, hSummBound r hSumm⟩⟩
    · constructor
      · rintro ⟨L, hLpos, hLim⟩
        by_contra hNot
        have hLim0 := hNotSummTendsto0 r hNot
        have hEq := tendsto_nhds_unique hLim hLim0
        linarith
      · intro hSumm
        set c : ℝ := Real.exp (-(1 / 2) * ∑' k : ℕ, (Real.sinh (r k)) ^ 2)
        have hcPos : 0 < c := Real.exp_pos _
        have hBdd : BddBelow (Set.range (bogoOverlap r)) := by
          refine ⟨c, ?_⟩
          rintro _ ⟨N, rfl⟩
          exact hSummBound r hSumm N
        have hLim : Tendsto (bogoOverlap r) atTop (𝓝 (⨅ N : ℕ, bogoOverlap r N)) :=
          tendsto_atTop_ciInf (bogo_overlap_antitone r) hBdd
        have hInfGe : c ≤ ⨅ N : ℕ, bogoOverlap r N :=
          le_ciInf fun N => hSummBound r hSumm N
        exact ⟨⨅ N : ℕ, bogoOverlap r N, lt_of_lt_of_le hcPos hInfGe, hLim⟩
    · constructor
      · intro hLim0 hSumm
        have hBound := hSummBound r hSumm
        have hcPos : 0 < Real.exp (-(1 / 2) * ∑' k : ℕ, (Real.sinh (r k)) ^ 2) := Real.exp_pos _
        have hLe0 : Real.exp (-(1 / 2) * ∑' k : ℕ, (Real.sinh (r k)) ^ 2) ≤ 0 :=
          ge_of_tendsto hLim0 (Eventually.of_forall hBound)
        linarith
      · exact hNotSummTendsto0 r
  · -- Haag's theorem: uniform mass shift `r₀ ≤ |r k|` implies exponential overlap collapse
    intro r r₀ hr₀ hUnif
    have hCoshGt1 : 1 < Real.cosh r₀ := real_one_lt_cosh_of_pos hr₀
    have hCoshPos : 0 < Real.cosh r₀ := Real.cosh_pos r₀
    have hInvPos : 0 < (Real.cosh r₀)⁻¹ := inv_pos.mpr hCoshPos
    have hInvLt1 : (Real.cosh r₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hCoshGt1
    have hExpBound : ∀ N : ℕ, bogoOverlap r N ≤ ((Real.cosh r₀)⁻¹) ^ N := by
      intro N
      unfold bogoOverlap
      calc
        ∏ k ∈ Finset.range N, (Real.cosh (r k))⁻¹
            ≤ ∏ _k ∈ Finset.range N, (Real.cosh r₀)⁻¹ := by
              refine prod_le_prod_nonneg (Finset.range N)
                (fun k _ => inv_nonneg.mpr (Real.cosh_pos (r k)).le)
                fun k _ => inv_anti₀ hCoshPos (real_cosh_mono_abs hr₀.le (hUnif k))
        _ = ((Real.cosh r₀)⁻¹) ^ N := by simp
    have hLim0 : Tendsto (bogoOverlap r) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one hInvPos.le hInvLt1)
        (fun N => (bogo_overlap_pos r N).le) hExpBound
    have hNotSumm : ¬ Summable (fun k : ℕ => (Real.sinh (r k)) ^ 2) := by
      intro hSumm
      have hSinhPos : 0 < (Real.sinh r₀) ^ 2 := by
        have hS := bogo_cosh_sq_eq r₀
        nlinarith [hCoshGt1]
      have hTerm0 : Tendsto (fun k : ℕ => (Real.sinh (r k)) ^ 2) atTop (𝓝 0) :=
        hSumm.tendsto_atTop_zero
      have hLe0 : (Real.sinh r₀) ^ 2 ≤ 0 :=
        ge_of_tendsto hTerm0 (Eventually.of_forall fun k => real_sinh_sq_mono_abs hr₀.le (hUnif k))
      linarith
    exact ⟨hNotSumm, ⟨hInvPos, hInvLt1⟩, hExpBound, hLim0⟩

end HaagShaleStinespring

end InfiniteDimStoneVonNeumannTomitaTypeIIIAndPetz
end Work
