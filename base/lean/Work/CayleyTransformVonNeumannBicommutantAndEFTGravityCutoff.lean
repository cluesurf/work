module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Work.InfiniteDimStoneVonNeumannTomitaTypeIIIAndPetz
public import Work.ReggeCurvatureContinuumLimitAndNonAbelianBianchi

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Unbounded Stone Cayley Transform, von Neumann Bicommutant Theorem, Rindler Wedge Complexified-Boost Geometry, and 4D Power-Counting Gravity EFT Cutoff

Scope:
Proves four foundational theorems in unbounded operator theory, von Neumann algebras, classical
Lorentzian and complexified-boost Rindler wedge geometry, and 4D power-counting gravity effective
field theory:
1. `thm_unbounded_stone_cayley_transform_unitary_equivalence`:
   For an arbitrary complex Hilbert space `ℋ` and any strongly continuous one-parameter unitary
   group `U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)`, proves the exact Pythagorean norm identity
   `‖(H ± i I) ψ‖² = ‖H ψ‖² + ‖ψ‖²` on `stoneDomain U`, constructs the explicit Cayley transform
   `V = (H - i I)(H + i I)⁻¹ = I - 2 R_-(1)` and its inverse `V⁻¹ = I - 2 R_+(1)` as a surjective
   unitary linear isometric equivalence `V : ℋ ≃ₗᵢ[ℂ] ℋ` commuting with `U(t)`, proves that `1` is
   not an eigenvalue of `V` (`V η = η → η = 0`), characterizes `stoneDomain U = Range (I - V)` as
   a dense range, and proves the exact inverse reconstruction formula `H ψ = i (I + V)(I - V)⁻¹ ψ`
   for every `ψ ∈ stoneDomain U`.
2. `thm_von_neumann_double_commutant_and_amplification_density`:
   On an arbitrary complex Hilbert space `ℋ` and any unital `*-subalgebra` `M ⊆ ℋ →L[ℂ] ℋ`, proves
   `M ⊆ M''` and `M''' = M'`, proves the invariant closed-subspace orthogonal-projection lemma
   `P_K ∈ M'` (and its cyclic-subspace specialization `K = closure (M x)`), proves the full
   finite-tuple strong-operator-topology von Neumann Bicommutant Density Theorem via diagonal
   amplification on `ℋ^n = PiLp 2 (fun _ : Fin n => ℋ)`, and deduces the exact biconditional
   `M'' = M ↔ IsSOTClosed M`.
3. `thm_bisognano_wichmann_rindler_wedge_boost_modular_flow`:
   Formalizes the classical Lorentzian and complexified-boost geometric backbone of
   Bisognano-Wichmann and Unruh periodicity: the 4D Rindler right wedge
   `W_R = {x : Fin 4 → ℝ | |x 0| < x 1}` and opposite wedge `W_L = -W_R`, real hyperbolic boost
   flow `Λ(s)` preserving `W_R` and Minkowski signature `η = diag(-1, 1, 1, 1)`, complex analytic
   continuation `Λ(z)` with exact Wick rotation `Λ(-i π) = j` (`CPT` wedge reflection
   `j(x₀, x₁, x₂, x₃) = (-x₀, -x₁, x₂, x₃)`), exact `2π`-periodicity `Λ(z - 2π i) = Λ(z)`,
   backward-tube membership `Im (Λ(s - i θ) x) ∈ -V_+` for `x ∈ W_R` and `0 < θ < π`, and the
   exact geometric imaginary-proper-time boost period `β_Unruh = 2π / a` (with reciprocal scale
   `T_Unruh = a / (2π)`) along uniformly accelerated worldlines
   `x(τ) = (a⁻¹ sinh(a τ), a⁻¹ cosh(a τ), x₂, x₃)`.
4. `thm_4d_perturbative_gravity_nonrenormalizability_and_d4_planck_eft_cutoff`:
   Proves (a) exact 4D Einstein-Hilbert power-counting non-renormalizability (`[G_N] = M⁻²` implies
   superficial degree of divergence `D(L) = 2 + 2 L`, strictly increasing geometric curvature
   counterterm dimension `2 + 2 L` including Goroff-Sagnotti `L = 2`, `dim(R³) = 6`, strictly
   increasing canonical 2-point graviton operator dimension `4 + 2 L`, and that no finite set
   `S : Finset ℕ` of operator dimensions covers all `L ≥ 1` power-counting counterterm dimensions,
   so closure fails at the level of naive power counting absent on-shell cancellations), and
   (b) exact fixed-Planck-cutoff (`a = 1 / M_Pl`, zero `a → 0` continuum limit required)
   effective-field-theory suppression on the fixed `D₄` lattice: `O((E / M_Pl)⁴)` directional
   isotropy and isotropic-Lichnerowicz agreement for linearized free `TT` graviton modes under the
   diagonal `D₄` discrete wave operator (strictly beating `ℤ⁴`'s `O((E / M_Pl)²)` splitting for
   `0 < E ≤ (9 / 10) M_Pl`), together with conditional absolute convergence and `O((E / M_Pl)⁴)`
   geometric-series tail suppression of all `L ≥ 2` higher-curvature counterterms assuming
   uniformly bounded Wilson coefficients `|c_L| ≤ C`.

Does not prove:
The spectral theorem / projection-valued measure decomposition of `H` from the Cayley transform
`V`; Kaplansky density or WOT-vs-SOT coincidence beyond the bicommutant theorem; any (free or
interacting) QFT operator-algebraic derivation of `Δ^{it} = U(Λ(-2π t))`, `J = Θ R_1(π)`, or the
quantum Unruh KMS condition on a vacuum state from Reeh-Schlieder and Lorentz covariance; exclusion
of on-shell cancellations (such as 1-loop pure-gravity finiteness) or non-vanishing of `L ≥ 2`
on-shell counterterm coefficients (including the explicit 2-loop Goroff-Sagnotti coefficient
`209 / 2880`); derivation of uniform Wilson-coefficient boundedness `|c_L| ≤ C` (or absence of
factorial `L!` asymptotic growth in perturbative loop coefficients); or non-perturbative UV
completion of 4D quantum gravity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace CayleyTransformVonNeumannBicommutantAndEFTGravityCutoff

open Filter Set Topology Matrix MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Work.InfiniteDimStoneVonNeumannTomitaTypeIIIAndPetz
open Work.ReggeCurvatureContinuumLimitAndNonAbelianBianchi
open Work.SpectralMourreDispersiveAndKnabeGapTransfer

/-! ## Section 1: Cayley Transform of Unbounded Stone Generators -/

/-- Explicit Cayley transform map `V(χ) = χ - 2 R_-(1) χ = (H - i I)(H + i I)⁻¹ χ` constructed
directly from the backward Laplace-Bochner resolvent `stoneResolventMinus U 1`. -/
def stoneCayleyFun {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)) (χ : ℋ) : ℋ :=
  χ - (2 : ℂ) • stoneResolventMinus U 1 χ

/-- Explicit inverse Cayley transform map `V⁻¹(χ) = χ - 2 R_+(1) χ = (H + i I)(H - i I)⁻¹ χ`
constructed directly from the forward Laplace-Bochner resolvent `stoneResolventPlus U 1`. -/
def stoneCayleyInvFun {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)) (χ : ℋ) : ℋ :=
  χ - (2 : ℂ) • stoneResolventPlus U 1 χ

private lemma stone_resolventPlus_integrableOn {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {z : ℂ} (hz : 0 < z.re) (ψ : ℋ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • U t ψ) (Set.Ioi (0 : ℝ)) volume := by
  have hContF : Continuous (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • U t ψ) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul (hCont ψ)
  have hDom : IntegrableOn (fun t : ℝ => Real.exp ((-z.re) * t) * ‖ψ‖) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) (0 : ℝ)).mul_const ‖ψ‖
  refine hDom.mono' hContF.aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_smul, Complex.norm_exp, (U t).norm_map ψ]
  have hre : (-z * (t : ℂ)).re = (-z.re) * t := by
    simp [Complex.mul_re]
  rw [hre]

private lemma stone_resolventPlus_one_left_inv {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {ψ φ : ℋ} (hGen : IsStoneGen U ψ φ) :
    stoneResolventPlus U 1 (ψ + Complex.I • φ) = ψ := by
  have hStone := thm_infinite_dim_unbounded_stone_dense_domain_resolvent_and_self_adjoint
    U hZero hAdd hCont
  have hInv := hStone.2.2.1
  have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
  let g : ℝ → ℋ := fun t => Complex.exp (-(1 : ℂ) * (t : ℂ)) • U t ψ
  let f : ℝ → ℋ := fun t => Complex.exp (-(1 : ℂ) * (t : ℂ)) • U t (ψ + Complex.I • φ)
  have hDeriv : ∀ t : ℝ, HasDerivAt g (-f t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => Complex.exp (-(1 : ℂ) * (s : ℂ)))
        ((-(1 : ℂ)) * Complex.exp (-(1 : ℂ) * (t : ℂ))) t := by
      have hmul : HasDerivAt (fun s : ℝ => -(1 : ℂ) * (s : ℂ)) (-(1 : ℂ)) t := by
        have h1d : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt
        simpa using h1d.const_mul (-(1 : ℂ))
      simpa [mul_comm] using hmul.cexp
    have hd2 : HasDerivAt (fun s : ℝ => U s ψ) ((-Complex.I) • U t φ) t :=
      (hInv t ψ φ hGen).2
    have hprod := hd1.smul hd2
    have hEqD : Complex.exp (-(1 : ℂ) * (t : ℂ)) • ((-Complex.I) • U t φ) +
        ((-(1 : ℂ)) * Complex.exp (-(1 : ℂ) * (t : ℂ))) • U t ψ = -f t := by
      dsimp only [f]
      rw [map_add, map_smul, smul_add, smul_smul, smul_smul]
      have hA : Complex.exp (-(1 : ℂ) * (t : ℂ)) * (-Complex.I) =
          -(Complex.exp (-(1 : ℂ) * (t : ℂ)) * Complex.I) := by ring
      have hB : -(1 : ℂ) * Complex.exp (-(1 : ℂ) * (t : ℂ)) =
          -Complex.exp (-(1 : ℂ) * (t : ℂ)) := by ring
      rw [hA, hB, neg_smul, neg_smul]
      abel
    rw [hEqD] at hprod
    exact hprod
  have hContF : Continuous f :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (hCont (ψ + Complex.I • φ))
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
    have hEq := congr_arg Neg.neg hNeg
    simpa [neg_sub] using hEq
  have hTendstoInt : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop
      (𝓝 (stoneResolventPlus U 1 (ψ + Complex.I • φ))) :=
    intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (stone_resolventPlus_integrableOn hCont h1 (ψ + Complex.I • φ)) tendsto_id
  have hTendstoG : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hNorm : (fun t : ℝ => ‖g t‖) = fun t : ℝ => Real.exp ((-1 : ℝ) * t) * ‖ψ‖ := by
      funext t
      dsimp only [g]
      rw [norm_smul, Complex.norm_exp, (U t).norm_map ψ]
      have hre : (-(1 : ℂ) * (t : ℂ)).re = (-1 : ℝ) * t := by simp
      rw [hre]
    rw [hNorm]
    have hExp0 : Tendsto (fun t : ℝ => Real.exp ((-1 : ℝ) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)))
    simpa using hExp0.mul_const ‖ψ‖
  have hTendstoSub : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 ψ) := by
    have hEq : (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) = fun T : ℝ => ψ - g T := funext hFTC
    rw [hEq]
    simpa using tendsto_const_nhds.sub hTendstoG
  exact tendsto_nhds_unique hTendstoInt hTendstoSub

private lemma stone_resolventPlus_smul_local {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ))
    (z c : ℂ) (ψ : ℋ) :
    stoneResolventPlus U z (c • ψ) = c • stoneResolventPlus U z ψ := by
  unfold stoneResolventPlus
  have hEq : (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • U t (c • ψ)) =
      fun t : ℝ => c • (Complex.exp (-z * (t : ℂ)) • U t ψ) := by
    funext t
    rw [map_smul, smul_smul, smul_smul, mul_comm]
  rw [hEq]
  exact integral_smul c _

private lemma stone_gen_rev_local {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)} {ψ φ : ℋ} (h : IsStoneGen U ψ φ) :
    IsStoneGen (fun t => U (-t)) ψ (-φ) := by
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

private lemma stone_cayley_action {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {ψ φ : ℋ} (hGen : IsStoneGen U ψ φ) :
    stoneCayleyFun U (φ + Complex.I • ψ) = φ - Complex.I • ψ ∧
    stoneCayleyInvFun U (φ - Complex.I • ψ) = φ + Complex.I • ψ := by
  have hRevZero : (fun t : ℝ => U (-t)) 0 = LinearIsometryEquiv.refl ℂ ℋ := by
    simpa using hZero
  have hRevAdd : ∀ s t : ℝ, ∀ x : ℋ, U (-(s + t)) x = U (-s) (U (-t) x) := by
    intro s t x
    rw [neg_add, hAdd (-s) (-t) x]
  have hRevCont : ∀ x : ℋ, Continuous fun t : ℝ => U (-t) x :=
    fun x => (hCont x).comp continuous_neg
  have hFwd : stoneCayleyFun U (φ + Complex.I • ψ) = φ - Complex.I • ψ := by
    have hLeftRev := stone_resolventPlus_one_left_inv hRevZero hRevAdd hRevCont
      (stone_gen_rev_local hGen)
    have hArg : φ + Complex.I • ψ = Complex.I • (ψ + Complex.I • (-φ)) := by
      rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, add_comm]
    unfold stoneCayleyFun
    change (φ + Complex.I • ψ) - (2 : ℂ) • stoneResolventPlus (fun t => U (-t)) 1 (φ + Complex.I • ψ)
      = φ - Complex.I • ψ
    rw [hArg, stone_resolventPlus_smul_local, hLeftRev, ← hArg]
    rw [smul_smul]
    have hTwo : ((2 : ℂ) * Complex.I) • ψ = Complex.I • ψ + Complex.I • ψ := by
      rw [← add_smul]
      congr 1
      ring
    rw [hTwo]
    abel
  have hInv : stoneCayleyInvFun U (φ - Complex.I • ψ) = φ + Complex.I • ψ := by
    have hLeft := stone_resolventPlus_one_left_inv hZero hAdd hCont hGen
    have hArg : φ - Complex.I • ψ = (-Complex.I) • (ψ + Complex.I • φ) := by
      rw [smul_add, smul_smul]
      have hI : (-Complex.I) * Complex.I = 1 := by
        calc
          (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
          _ = -(-1) := by rw [Complex.I_mul_I]
          _ = 1 := by ring
      rw [hI, one_smul, neg_smul]
      abel
    unfold stoneCayleyInvFun
    rw [hArg, stone_resolventPlus_smul_local, hLeft, ← hArg]
    rw [smul_smul]
    have hTwo : ((2 : ℂ) * (-Complex.I)) • ψ = -(Complex.I • ψ + Complex.I • ψ) := by
      rw [← add_smul, ← neg_smul]
      congr 1
      ring
    rw [hTwo, sub_neg_eq_add]
    abel
  exact ⟨hFwd, hInv⟩

private lemma stone_pythagorean_norm {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ)
    {ψ φ : ℋ} (hGen : IsStoneGen U ψ φ) :
    ‖φ - Complex.I • ψ‖ ^ 2 = ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 ∧
    ‖φ + Complex.I • ψ‖ ^ 2 = ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 ∧
    ‖φ - Complex.I • ψ‖ = ‖φ + Complex.I • ψ‖ := by
  have hStone := thm_infinite_dim_unbounded_stone_dense_domain_resolvent_and_self_adjoint
    U hZero hAdd hCont
  have hSymm : inner ℂ φ ψ = inner ℂ ψ φ := hStone.2.2.2.1 ψ φ ψ φ hGen hGen
  have hImZero : (inner ℂ φ ψ).im = 0 := by
    have hConj : starRingEnd ℂ (inner ℂ φ ψ) = inner ℂ φ ψ := by
      rw [inner_conj_symm, hSymm]
    have hIm := congr_arg Complex.im hConj
    simp only [Complex.conj_im] at hIm
    linarith
  have hReCross : RCLike.re (inner ℂ φ (Complex.I • ψ)) = 0 := by
    rw [inner_smul_right]
    change (Complex.I * inner ℂ φ ψ).re = 0
    simp [Complex.mul_re, hImZero]
  have hNormI : ‖Complex.I • ψ‖ = ‖ψ‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have hSub : ‖φ - Complex.I • ψ‖ ^ 2 = ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hReCross, hNormI]
    ring
  have hAddSq : ‖φ + Complex.I • ψ‖ ^ 2 = ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), hReCross, hNormI]
    ring
  have hEq : ‖φ - Complex.I • ψ‖ = ‖φ + Complex.I • ψ‖ := by
    have hSqEq : ‖φ - Complex.I • ψ‖ ^ 2 = ‖φ + Complex.I • ψ‖ ^ 2 := by rw [hSub, hAddSq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSqEq
  exact ⟨hSub, hAddSq, hEq⟩

/-- **Headline Theorem 1 (Cayley Transform Unitary Equivalence for Unbounded Stone Generators).**
Scope: For any complex Hilbert space `ℋ` and any strongly continuous one-parameter unitary group
`U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)`:
1. Exact Pythagorean norm identities hold on the generator graph:
   `‖(H - i I) ψ‖² = ‖H ψ‖² + ‖ψ‖² = ‖(H + i I) ψ‖²` and `‖(H - i I) ψ‖ = ‖(H + i I) ψ‖`;
2. The explicit Bochner-integral Cayley transform `V = I - 2 R_-(1) = (H - i I)(H + i I)⁻¹`
   defines a surjective unitary linear isometric equivalence `V : ℋ ≃ₗᵢ[ℂ] ℋ` with explicit
   inverse `V.symm = I - 2 R_+(1) = (H + i I)(H - i I)⁻¹`, commuting with `U(t)`;
3. `1` is not an eigenvalue of `V` (`V η = η → η = 0`), so `I - V` is injective on `ℋ`;
4. `stoneDomain U = Range (I - V)` is dense in `ℋ`, and `H` is reconstructed uniquely on
   `stoneDomain U` by the inverse Cayley formula `H ψ = i (I + V)(I - V)⁻¹ ψ`, expressed as the
   graph equivalence `IsStoneGen U ψ φ ↔ ∃ η, η - V η = ψ ∧ φ = i (η + V η)` with unique `η`.

Does not prove: The spectral-measure representation of `V` on `S¹` or the Borel functional
calculus of `H` derived from the spectral theorem for unitary operators. -/
theorem thm_unbounded_stone_cayley_transform_unitary_equivalence
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (U : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ))
    (hZero : U 0 = LinearIsometryEquiv.refl ℂ ℋ)
    (hAdd : ∀ s t : ℝ, ∀ ψ : ℋ, U (s + t) ψ = U s (U t ψ))
    (hCont : ∀ ψ : ℋ, Continuous fun t : ℝ => U t ψ) :
    (∀ ψ φ : ℋ, IsStoneGen U ψ φ →
      ‖φ - Complex.I • ψ‖ ^ 2 = ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 ∧
      ‖φ + Complex.I • ψ‖ ^ 2 = ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 ∧
      ‖φ - Complex.I • ψ‖ = ‖φ + Complex.I • ψ‖) ∧
    (∃ V : ℋ ≃ₗᵢ[ℂ] ℋ,
      (∀ χ : ℋ, V χ = stoneCayleyFun U χ) ∧
      (∀ χ : ℋ, V.symm χ = stoneCayleyInvFun U χ) ∧
      (∀ ψ φ : ℋ, IsStoneGen U ψ φ →
        V (φ + Complex.I • ψ) = φ - Complex.I • ψ ∧
        V.symm (φ - Complex.I • ψ) = φ + Complex.I • ψ) ∧
      (∀ (t : ℝ) (χ : ℋ), V (U t χ) = U t (V χ)) ∧
      (∀ η : ℋ, V η = η → η = 0) ∧
      (∀ η : ℋ, IsStoneGen U (η - V η) (Complex.I • (η + V η))) ∧
      (stoneDomain U = Set.range (fun η : ℋ => η - V η) ∧
        Dense (Set.range (fun η : ℋ => η - V η))) ∧
      (∀ ψ φ : ℋ,
        IsStoneGen U ψ φ ↔ ∃ η : ℋ, η - V η = ψ ∧ φ = Complex.I • (η + V η)) ∧
      (∀ ψ φ : ℋ, IsStoneGen U ψ φ →
        ∃! η : ℋ, η - V η = ψ ∧ φ = Complex.I • (η + V η))) := by
  have hStone := thm_infinite_dim_unbounded_stone_dense_domain_resolvent_and_self_adjoint
    U hZero hAdd hCont
  have hUniq := hStone.1
  have hGenZero := hStone.2.1.1
  have hGenAdd := hStone.2.1.2.1
  have hGenSmul := hStone.2.1.2.2
  have hGenInv := hStone.2.2.1
  have hDense := hStone.2.2.2.2.1.2.2
  have hRangeMinus := hStone.2.2.2.2.2.2.1.1
  have hRangePlus := hStone.2.2.2.2.2.2.1.2
  have hLeftInv : ∀ χ : ℋ, stoneCayleyInvFun U (stoneCayleyFun U χ) = χ := by
    intro χ
    obtain ⟨ψ, φ, hGen, rfl⟩ := hRangePlus χ
    obtain ⟨h1, h2⟩ := stone_cayley_action hZero hAdd hCont hGen
    rw [h1, h2]
  have hRightInv : ∀ χ : ℋ, stoneCayleyFun U (stoneCayleyInvFun U χ) = χ := by
    intro χ
    obtain ⟨ψ, φ, hGen, rfl⟩ := hRangeMinus χ
    obtain ⟨h1, h2⟩ := stone_cayley_action hZero hAdd hCont hGen
    rw [h2, h1]
  have hMapAdd : ∀ χ₁ χ₂ : ℋ,
      stoneCayleyFun U (χ₁ + χ₂) = stoneCayleyFun U χ₁ + stoneCayleyFun U χ₂ := by
    intro χ₁ χ₂
    obtain ⟨ψ₁, φ₁, hGen₁, rfl⟩ := hRangePlus χ₁
    obtain ⟨ψ₂, φ₂, hGen₂, rfl⟩ := hRangePlus χ₂
    have hSumGen := hGenAdd ψ₁ φ₁ ψ₂ φ₂ hGen₁ hGen₂
    have hEqSum : (φ₁ + Complex.I • ψ₁) + (φ₂ + Complex.I • ψ₂) =
        (φ₁ + φ₂) + Complex.I • (ψ₁ + ψ₂) := by
      rw [smul_add]
      abel
    rw [hEqSum, (stone_cayley_action hZero hAdd hCont hSumGen).1,
      (stone_cayley_action hZero hAdd hCont hGen₁).1,
      (stone_cayley_action hZero hAdd hCont hGen₂).1, smul_add]
    abel
  have hMapSmul : ∀ (c : ℂ) (χ : ℋ),
      stoneCayleyFun U (c • χ) = c • stoneCayleyFun U χ := by
    intro c χ
    obtain ⟨ψ, φ, hGen, rfl⟩ := hRangePlus χ
    have hSmulGen := hGenSmul c ψ φ hGen
    have hEqSmul : c • (φ + Complex.I • ψ) = (c • φ) + Complex.I • (c • ψ) := by
      rw [smul_add, smul_smul, smul_smul, mul_comm]
    rw [hEqSmul, (stone_cayley_action hZero hAdd hCont hSmulGen).1,
      (stone_cayley_action hZero hAdd hCont hGen).1, smul_sub, smul_smul, smul_smul, mul_comm]
  have hNormMap : ∀ χ : ℋ, ‖stoneCayleyFun U χ‖ = ‖χ‖ := by
    intro χ
    obtain ⟨ψ, φ, hGen, rfl⟩ := hRangePlus χ
    rw [(stone_cayley_action hZero hAdd hCont hGen).1]
    exact (stone_pythagorean_norm hZero hAdd hCont hGen).2.2
  let V : ℋ ≃ₗᵢ[ℂ] ℋ :=
    { toFun := stoneCayleyFun U
      invFun := stoneCayleyInvFun U
      map_add' := hMapAdd
      map_smul' := hMapSmul
      left_inv := hLeftInv
      right_inv := hRightInv
      norm_map' := hNormMap }
  have hVApply : ∀ χ : ℋ, V χ = stoneCayleyFun U χ := fun _ => rfl
  have hVSymm : ∀ χ : ℋ, V.symm χ = stoneCayleyInvFun U χ := fun _ => rfl
  have hVAction : ∀ ψ φ : ℋ, IsStoneGen U ψ φ →
      V (φ + Complex.I • ψ) = φ - Complex.I • ψ ∧
      V.symm (φ - Complex.I • ψ) = φ + Complex.I • ψ :=
    fun _ _ hGen => stone_cayley_action hZero hAdd hCont hGen
  have hCommU : ∀ (t : ℝ) (χ : ℋ), V (U t χ) = U t (V χ) := by
    intro t χ
    obtain ⟨ψ, φ, hGen, rfl⟩ := hRangePlus χ
    have hUGen := (hGenInv t ψ φ hGen).1
    have hL : U t (φ + Complex.I • ψ) = U t φ + Complex.I • U t ψ := by
      rw [map_add, map_smul]
    have hR : U t (φ - Complex.I • ψ) = U t φ - Complex.I • U t ψ := by
      rw [map_sub, map_smul]
    rw [hL, (hVAction _ _ hUGen).1, (hVAction _ _ hGen).1, hR]
  have hNoEig1 : ∀ η : ℋ, V η = η → η = 0 := by
    intro η hFix
    obtain ⟨ψ, φ, hGen, rfl⟩ := hRangePlus η
    rw [(hVAction ψ φ hGen).1] at hFix
    have hTwoI : ((2 : ℂ) * Complex.I) • ψ = 0 := by
      have hSub : (φ + Complex.I • ψ) - (φ - Complex.I • ψ) = 0 := by
        rw [hFix, sub_self]
      have hAlg : (φ + Complex.I • ψ) - (φ - Complex.I • ψ) = ((2 : ℂ) * Complex.I) • ψ := by
        have h2 : ((2 : ℂ) * Complex.I) • ψ = Complex.I • ψ + Complex.I • ψ := by
          rw [← add_smul]
          congr 1
          ring
        rw [h2]
        abel
      rw [← hAlg]
      exact hSub
    have hCoeffNe : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hPsiZero : ψ = 0 := (smul_eq_zero.mp hTwoI).resolve_left hCoeffNe
    rw [hPsiZero] at hGen
    have hPhiZero : φ = 0 := hUniq 0 φ 0 hGen hGenZero
    simp [hPsiZero, hPhiZero]
  have hSubInj : ∀ η₁ η₂ : ℋ, η₁ - V η₁ = η₂ - V η₂ → η₁ = η₂ := by
    intro η₁ η₂ hEq
    have hFix : V (η₁ - η₂) = η₁ - η₂ := by
      rw [map_sub]
      have hSub : (η₁ - V η₁) - (η₂ - V η₂) = 0 := sub_eq_zero.mpr hEq
      have hAlg : (η₁ - η₂) - (V η₁ - V η₂) = (η₁ - V η₁) - (η₂ - V η₂) := by abel
      exact (sub_eq_zero.mp (hAlg.trans hSub)).symm
    exact sub_eq_zero.mp (hNoEig1 (η₁ - η₂) hFix)
  have hFwdGen : ∀ η : ℋ, IsStoneGen U (η - V η) (Complex.I • (η + V η)) := by
    intro η
    obtain ⟨ψ, φ, hGen, rfl⟩ := hRangePlus η
    rw [(hVAction ψ φ hGen).1]
    have hL : (φ + Complex.I • ψ) - (φ - Complex.I • ψ) = ((2 : ℂ) * Complex.I) • ψ := by
      have h2 : ((2 : ℂ) * Complex.I) • ψ = Complex.I • ψ + Complex.I • ψ := by
        rw [← add_smul]
        congr 1
        ring
      rw [h2]
      abel
    have hR : Complex.I • ((φ + Complex.I • ψ) + (φ - Complex.I • ψ)) =
        ((2 : ℂ) * Complex.I) • φ := by
      have hSum : (φ + Complex.I • ψ) + (φ - Complex.I • ψ) = (2 : ℂ) • φ := by
        rw [two_smul]
        abel
      rw [hSum, smul_smul, mul_comm]
    rw [hL, hR]
    exact hGenSmul ((2 : ℂ) * Complex.I) ψ φ hGen
  have hGraphIff : ∀ ψ φ : ℋ,
      IsStoneGen U ψ φ ↔ ∃ η : ℋ, η - V η = ψ ∧ φ = Complex.I • (η + V η) := by
    intro ψ φ
    constructor
    · intro hGen
      let η : ℋ := ((-Complex.I) / (2 : ℂ)) • (φ + Complex.I • ψ)
      refine ⟨η, ?_, ?_⟩
      · have hVη : V η = ((-Complex.I) / (2 : ℂ)) • (φ - Complex.I • ψ) := by
          dsimp only [η]
          rw [map_smul, (hVAction ψ φ hGen).1]
        rw [hVη]
        dsimp only [η]
        rw [← smul_sub]
        have hSub : (φ + Complex.I • ψ) - (φ - Complex.I • ψ) = ((2 : ℂ) * Complex.I) • ψ := by
          have h2 : ((2 : ℂ) * Complex.I) • ψ = Complex.I • ψ + Complex.I • ψ := by
            rw [← add_smul]
            congr 1
            ring
          rw [h2]
          abel
        rw [hSub, smul_smul]
        have hCoeff : ((-Complex.I) / (2 : ℂ)) * ((2 : ℂ) * Complex.I) = 1 := by
          have hI : (-Complex.I) * Complex.I = 1 := by
            calc
              (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
              _ = -(-1) := by rw [Complex.I_mul_I]
              _ = 1 := by ring
          calc
            ((-Complex.I) / (2 : ℂ)) * ((2 : ℂ) * Complex.I)
                = ((-Complex.I) * Complex.I) * ((2 : ℂ) / (2 : ℂ)) := by ring
            _ = 1 * 1 := by rw [hI, div_self two_ne_zero]
            _ = 1 := one_mul 1
        rw [hCoeff, one_smul]
      · have hVη : V η = ((-Complex.I) / (2 : ℂ)) • (φ - Complex.I • ψ) := by
          dsimp only [η]
          rw [map_smul, (hVAction ψ φ hGen).1]
        rw [hVη]
        dsimp only [η]
        rw [← smul_add]
        have hSum : (φ + Complex.I • ψ) + (φ - Complex.I • ψ) = (2 : ℂ) • φ := by
          rw [two_smul]
          abel
        rw [hSum, smul_smul, smul_smul, mul_assoc]
        have hCoeff : Complex.I * (((-Complex.I) / (2 : ℂ)) * (2 : ℂ)) = 1 := by
          have hDiv : ((-Complex.I) / (2 : ℂ)) * (2 : ℂ) = -Complex.I :=
            div_mul_cancel₀ (-Complex.I) two_ne_zero
          rw [hDiv]
          calc
            Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
            _ = -(-1) := by rw [Complex.I_mul_I]
            _ = 1 := by ring
        rw [hCoeff, one_smul]
    · rintro ⟨η, rfl, rfl⟩
      exact hFwdGen η
  have hDomEq : stoneDomain U = Set.range (fun η : ℋ => η - V η) := by
    ext ψ
    constructor
    · rintro ⟨φ, hGen⟩
      obtain ⟨η, hη, _⟩ := (hGraphIff ψ φ).mp hGen
      exact ⟨η, hη⟩
    · rintro ⟨η, rfl⟩
      exact ⟨Complex.I • (η + V η), hFwdGen η⟩
  have hUniqueRec : ∀ ψ φ : ℋ, IsStoneGen U ψ φ →
      ∃! η : ℋ, η - V η = ψ ∧ φ = Complex.I • (η + V η) := by
    intro ψ φ hGen
    obtain ⟨η, hη1, hη2⟩ := (hGraphIff ψ φ).mp hGen
    refine ⟨η, ⟨hη1, hη2⟩, ?_⟩
    rintro η' ⟨hη'1, _⟩
    exact hSubInj η' η (hη'1.trans hη1.symm)
  refine ⟨fun _ _ hGen => stone_pythagorean_norm hZero hAdd hCont hGen, ?_⟩
  refine ⟨V, hVApply, hVSymm, hVAction, hCommU, hNoEig1, hFwdGen,
    ⟨hDomEq, by rwa [← hDomEq]⟩, hGraphIff, hUniqueRec⟩

/-! ## Section 2: von Neumann Double Commutant Theorem via Diagonal Amplification -/

/-- Commutant `S' = {B ∈ B(ℋ) | ∀ A ∈ S, B A = A B}` of a set of bounded linear operators. -/
def opCommutant {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (S : Set (ℋ →L[ℂ] ℋ)) : Set (ℋ →L[ℂ] ℋ) :=
  {B : ℋ →L[ℂ] ℋ | ∀ A ∈ S, B ∘L A = A ∘L B}

/-- Bicommutant `S'' = (S')'` of a set of bounded linear operators. -/
def opBicommutant {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (S : Set (ℋ →L[ℂ] ℋ)) : Set (ℋ →L[ℂ] ℋ) :=
  opCommutant (opCommutant S)

/-- Strong-operator-topology (SOT) closedness: an operator `T` belongs to `S` whenever every basic
finite-tuple SOT neighborhood `{A | ∀ i, ‖T (x i) - A (x i)‖ < ε}` intersects `S`. -/
def IsSOTClosed {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (S : Set (ℋ →L[ℂ] ℋ)) : Prop :=
  ∀ T : ℋ →L[ℂ] ℋ,
    (∀ (n : ℕ) (x : Fin n → ℋ) (ε : ℝ), 0 < ε →
      ∃ A ∈ S, ∀ i : Fin n, ‖T (x i) - A (x i)‖ < ε) →
    T ∈ S

/-- Algebraic cyclic orbit submodule `M x = {A x | A ∈ M}` generated by a unital `*-subalgebra`
`M ⊆ B(ℋ)` acting on `x : ℋ`. -/
def cyclicOrbitSubmodule {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (M : StarSubalgebra ℂ (ℋ →L[ℂ] ℋ)) (x : ℋ) : Submodule ℂ ℋ where
  carrier := {v : ℋ | ∃ A ∈ M, A x = v}
  add_mem' := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A + B, add_mem hA hB, rfl⟩
  zero_mem' := ⟨0, zero_mem M, rfl⟩
  smul_mem' := by
    rintro c _ ⟨A, hA, rfl⟩
    exact ⟨c • A, M.smul_mem hA c, rfl⟩

/-- Closed cyclic subspace `K_x = closure (M x)` associated to `x : ℋ`. -/
def cyclicClosedSubspace {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (M : StarSubalgebra ℂ (ℋ →L[ℂ] ℋ)) (x : ℋ) : Submodule ℂ ℋ :=
  (cyclicOrbitSubmodule M x).topologicalClosure

/-- Diagonal `n`-fold amplification `π_n(A) (v_0, ..., v_{n-1}) = (A v_0, ..., A v_{n-1})` on the
Hilbert direct sum `ℋ^n = PiLp 2 (fun _ : Fin n => ℋ)`. -/
def diagAmplify {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (n : ℕ) (A : ℋ →L[ℂ] ℋ) :
    PiLp 2 (fun _ : Fin n => ℋ) →L[ℂ] PiLp 2 (fun _ : Fin n => ℋ) :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin n => A (v i))
      map_add' := fun v w => by
        ext i
        exact map_add A (v i) (w i)
      map_smul' := fun c v => by
        ext i
        exact map_smul A c (v i) }
    ‖A‖
    (fun v => by
      have hSq : ‖WithLp.toLp 2 (fun i : Fin n => A (v i))‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖A (v i)‖ ≤ ‖A‖ * ‖v i‖ := A.le_opNorm (v i)
        have h2 : ‖A (v i)‖ ^ 2 ≤ (‖A‖ * ‖v i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        simpa [PiLp.toLp_apply, mul_pow] using h2
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mp hSq)

private lemma diagAmplify_apply {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (n : ℕ) (A : ℋ →L[ℂ] ℋ) (v : PiLp 2 (fun _ : Fin n => ℋ)) (i : Fin n) :
    diagAmplify n A v i = A (v i) := rfl

private lemma diagAmplify_comp {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (n : ℕ) (A B : ℋ →L[ℂ] ℋ) :
    diagAmplify n (A ∘L B) = diagAmplify n A ∘L diagAmplify n B := by
  ext v i
  rfl

private lemma diagAmplify_one {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (n : ℕ) :
    diagAmplify n (1 : ℋ →L[ℂ] ℋ) = 1 := by
  ext v i
  rfl

private lemma diagAmplify_adjoint {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (n : ℕ) (A : ℋ →L[ℂ] ℋ) :
    ContinuousLinearMap.adjoint (diagAmplify n A) =
      diagAmplify n (ContinuousLinearMap.adjoint A) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  simp only [PiLp.inner_apply, diagAmplify_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ContinuousLinearMap.adjoint_inner_left A (w i) (v i)

private def piLpCoordProj {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (n : ℕ) (i : Fin n) : PiLp 2 (fun _ : Fin n => ℋ) →L[ℂ] ℋ :=
  LinearMap.mkContinuous
    { toFun := fun v => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun v => by
      rw [one_mul]
      exact PiLp.norm_apply_le v i)

private def piLpCoordSingle {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (n : ℕ) (j : Fin n) : ℋ →L[ℂ] PiLp 2 (fun _ : Fin n => ℋ) :=
  LinearMap.mkContinuous
    { toFun := fun x => PiLp.single (β := fun _ : Fin n => ℋ) 2 j x
      map_add' := fun x y => by
        ext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      map_smul' := fun c x => by
        ext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi] }
    1
    (fun x => by
      rw [one_mul]
      have hSq : ‖PiLp.single (β := fun _ : Fin n => ℋ) 2 j x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij]
        · intro hmem
          exact (hmem (Finset.mem_univ j)).elim
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq |>.le)

private lemma piLp_eq_sum_single {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (n : ℕ) (v : PiLp 2 (fun _ : Fin n => ℋ)) :
    v = ∑ j : Fin n, piLpCoordSingle n j (v j) := by
  ext i
  have hSum : (∑ j : Fin n, piLpCoordSingle n j (v j)) i =
      ∑ j : Fin n, (piLpCoordSingle n j (v j)) i := by
    have hMap := map_sum (piLpCoordProj n i) (fun j : Fin n => piLpCoordSingle n j (v j))
      Finset.univ
    exact hMap
  rw [hSum, Finset.sum_eq_single i]
  · simp [piLpCoordSingle]
  · intro j _ hji
    simp [piLpCoordSingle, hji.symm]
  · intro hmem
    exact (hmem (Finset.mem_univ i)).elim

private lemma invariant_subspace_starProjection_commutes {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    {A : E →L[ℂ] E}
    (hInvA : ∀ v ∈ K, A v ∈ K)
    (hInvAdj : ∀ v ∈ K, ContinuousLinearMap.adjoint A v ∈ K) :
    K.starProjection ∘L A = A ∘L K.starProjection := by
  have hPAP : ∀ B : E →L[ℂ] E, (∀ v ∈ K, B v ∈ K) →
      K.starProjection ∘L B ∘L K.starProjection = B ∘L K.starProjection := by
    intro B hInvB
    ext v
    change K.starProjection (B (K.starProjection v)) = B (K.starProjection v)
    exact Submodule.starProjection_eq_self_iff.mpr (hInvB _ (Submodule.starProjection_apply_mem K v))
  have h1 : K.starProjection ∘L A ∘L K.starProjection = A ∘L K.starProjection := hPAP A hInvA
  have h2 : K.starProjection ∘L ContinuousLinearMap.adjoint A ∘L K.starProjection =
      ContinuousLinearMap.adjoint A ∘L K.starProjection :=
    hPAP (ContinuousLinearMap.adjoint A) hInvAdj
  have hPAdj : ContinuousLinearMap.adjoint K.starProjection = K.starProjection :=
    (isSelfAdjoint_starProjection K).adjoint_eq
  have h3 := congr_arg ContinuousLinearMap.adjoint h2
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hPAdj] at h3
  rw [ContinuousLinearMap.comp_assoc] at h3
  rw [← h3, h1]

private lemma subset_opBicommutant {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (S : Set (ℋ →L[ℂ] ℋ)) : S ⊆ opBicommutant S := by
  intro A hA B hB
  exact (hB A hA).symm

private lemma opCommutant_antitone {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {S₁ S₂ : Set (ℋ →L[ℂ] ℋ)} (h : S₁ ⊆ S₂) : opCommutant S₂ ⊆ opCommutant S₁ := by
  intro B hB A hA
  exact hB A (h hA)

private lemma opCommutant_bicommutant_eq {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] (S : Set (ℋ →L[ℂ] ℋ)) :
    opCommutant (opBicommutant S) = opCommutant S :=
  Set.Subset.antisymm (opCommutant_antitone (subset_opBicommutant S))
    (subset_opBicommutant (opCommutant S))

private lemma isSOTClosed_opCommutant {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (S : Set (ℋ →L[ℂ] ℋ)) : IsSOTClosed (opCommutant S) := by
  intro T hApprox A hA
  ext x
  have hNormZero : ‖T (A x) - A (T x)‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let M : ℝ := ‖A‖ + 1
    have hMpos : 0 < M := by positivity
    let δ : ℝ := ε / (2 * M)
    have hδpos : 0 < δ := div_pos hε (by positivity)
    let tup : Fin 2 → ℋ := ![x, A x]
    obtain ⟨B, hB, hNear⟩ := hApprox 2 tup δ hδpos
    have hNear0 : ‖T x - B x‖ < δ := by simpa [tup] using hNear 0
    have hNear1 : ‖T (A x) - B (A x)‖ < δ := by simpa [tup] using hNear 1
    have hCommBA : B (A x) = A (B x) := by
      have hEq := congr_arg (fun L : ℋ →L[ℂ] ℋ => L x) (hB A hA)
      simpa using hEq
    have hSplit : T (A x) - A (T x) = (T (A x) - B (A x)) + A (B x - T x) := by
      rw [map_sub, hCommBA]
      abel
    have hBoundA : ‖A (B x - T x)‖ ≤ ‖A‖ * ‖T x - B x‖ := by
      calc
        ‖A (B x - T x)‖ ≤ ‖A‖ * ‖B x - T x‖ := A.le_opNorm _
        _ = ‖A‖ * ‖T x - B x‖ := by rw [norm_sub_rev]
    have hLeM : ‖A‖ * ‖T x - B x‖ ≤ M * δ := by
      have h1 : ‖A‖ * ‖T x - B x‖ ≤ ‖A‖ * δ :=
        mul_le_mul_of_nonneg_left hNear0.le (norm_nonneg A)
      have h2 : ‖A‖ * δ ≤ M * δ :=
        mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hδpos.le
      exact le_trans h1 h2
    have hDeltaLe : δ ≤ M * δ := by
      have h1M : (1 : ℝ) ≤ M := by dsimp only [M]; linarith [norm_nonneg A]
      nlinarith
    have hTwoM : 2 * (M * δ) = ε := by
      dsimp only [δ]
      field_simp [hMpos.ne']
    calc
      ‖T (A x) - A (T x)‖ = ‖(T (A x) - B (A x)) + A (B x - T x)‖ := by rw [hSplit]
      _ ≤ ‖T (A x) - B (A x)‖ + ‖A (B x - T x)‖ := norm_add_le _ _
      _ ≤ δ + M * δ := add_le_add hNear1.le (le_trans hBoundA hLeM)
      _ ≤ M * δ + M * δ := add_le_add hDeltaLe le_rfl
      _ = ε := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hNormZero)

/-- **Headline Theorem 2 (von Neumann Double Commutant Theorem via Diagonal Amplification).**
Scope: On any complex Hilbert space `ℋ` and any unital `*-subalgebra` `M : StarSubalgebra ℂ (ℋ →L[ℂ] ℋ)`:
1. `M ⊆ M''` and `M''' = M'`;
2. Every `M`-invariant closed subspace `K : Submodule ℂ ℋ` (with `[CompleteSpace K]`) has
   orthogonal projection `K.starProjection ∈ M'`;
3. For every `x : ℋ`, the closed cyclic subspace `K_x = cyclicClosedSubspace M x = closure (M x)`
   is closed, `M`-invariant, contains `x`, has `K_x.starProjection ∈ M'`, and satisfies `T x ∈ K_x`
   for every `T ∈ M''`;
4. **Finite-tuple SOT Density Theorem**: via diagonal amplification `ℋ^n = PiLp 2 (fun _ : Fin n => ℋ)`,
   for every `T ∈ M''`, every `n : ℕ`, every finite tuple `x : Fin n → ℋ`, and every `ε > 0`,
   there exists `A ∈ M` such that `∀ i : Fin n, ‖T (x i) - A (x i)‖ < ε`;
5. **von Neumann Bicommutant Equality**: `M'' = M ↔ IsSOTClosed M` (in particular, `M'' = M`
   whenever `M` is SOT-closed, and `M''` is always SOT-closed).

Does not prove: The Kaplansky density theorem (unit-ball SOT density) or WOT-closure equivalence
beyond the strong operator topology bicommutant theorem. -/
theorem thm_von_neumann_double_commutant_and_amplification_density
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (M : StarSubalgebra ℂ (ℋ →L[ℂ] ℋ)) :
    ((M : Set (ℋ →L[ℂ] ℋ)) ⊆ opBicommutant (M : Set (ℋ →L[ℂ] ℋ)) ∧
      opCommutant (opBicommutant (M : Set (ℋ →L[ℂ] ℋ))) =
        opCommutant (M : Set (ℋ →L[ℂ] ℋ))) ∧
    (∀ (K : Submodule ℂ ℋ) [CompleteSpace K],
      (∀ A ∈ M, ∀ v ∈ K, A v ∈ K) →
      K.starProjection ∈ opCommutant (M : Set (ℋ →L[ℂ] ℋ))) ∧
    (∀ x : ℋ,
      IsClosed (cyclicClosedSubspace M x : Set ℋ) ∧
      x ∈ cyclicClosedSubspace M x ∧
      (∀ A ∈ M, ∀ v ∈ cyclicClosedSubspace M x, A v ∈ cyclicClosedSubspace M x) ∧
      (∀ hComp : CompleteSpace (cyclicClosedSubspace M x),
        @Submodule.starProjection ℂ ℋ _ _ _ (cyclicClosedSubspace M x)
          (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ ℋ _ _ _
            (cyclicClosedSubspace M x) hComp) ∈
          opCommutant (M : Set (ℋ →L[ℂ] ℋ))) ∧
      (∀ T ∈ opBicommutant (M : Set (ℋ →L[ℂ] ℋ)), T x ∈ cyclicClosedSubspace M x)) ∧
    (∀ T ∈ opBicommutant (M : Set (ℋ →L[ℂ] ℋ)),
      ∀ (n : ℕ) (x : Fin n → ℋ) (ε : ℝ), 0 < ε →
        ∃ A ∈ M, ∀ i : Fin n, ‖T (x i) - A (x i)‖ < ε) ∧
    (IsSOTClosed (opBicommutant (M : Set (ℋ →L[ℂ] ℋ))) ∧
      (opBicommutant (M : Set (ℋ →L[ℂ] ℋ)) = (M : Set (ℋ →L[ℂ] ℋ)) ↔
        IsSOTClosed (M : Set (ℋ →L[ℂ] ℋ)))) := by
  have hInvProj : ∀ (K : Submodule ℂ ℋ) [CompleteSpace K],
      (∀ A ∈ M, ∀ v ∈ K, A v ∈ K) →
      K.starProjection ∈ opCommutant (M : Set (ℋ →L[ℂ] ℋ)) := by
    intro K _ hInv A hA
    have hStarA : ContinuousLinearMap.adjoint A ∈ M := star_mem hA
    exact invariant_subspace_starProjection_commutes K (hInv A hA) (hInv _ hStarA)
  have hCyclic : ∀ x : ℋ,
      IsClosed (cyclicClosedSubspace M x : Set ℋ) ∧
      x ∈ cyclicClosedSubspace M x ∧
      (∀ A ∈ M, ∀ v ∈ cyclicClosedSubspace M x, A v ∈ cyclicClosedSubspace M x) ∧
      (∀ hComp : CompleteSpace (cyclicClosedSubspace M x),
        @Submodule.starProjection ℂ ℋ _ _ _ (cyclicClosedSubspace M x)
          (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ ℋ _ _ _
            (cyclicClosedSubspace M x) hComp) ∈
          opCommutant (M : Set (ℋ →L[ℂ] ℋ))) ∧
      (∀ T ∈ opBicommutant (M : Set (ℋ →L[ℂ] ℋ)), T x ∈ cyclicClosedSubspace M x) := by
    intro x
    have hClosed : IsClosed (cyclicClosedSubspace M x : Set ℋ) :=
      (cyclicOrbitSubmodule M x).isClosed_topologicalClosure
    have hxOrb : x ∈ cyclicOrbitSubmodule M x := ⟨1, one_mem M, rfl⟩
    have hxMem : x ∈ cyclicClosedSubspace M x :=
      Submodule.le_topologicalClosure (cyclicOrbitSubmodule M x) hxOrb
    have hInvCyc : ∀ A ∈ M, ∀ v ∈ cyclicClosedSubspace M x, A v ∈ cyclicClosedSubspace M x := by
      intro A hA v hv
      have hSubImg : (A : ℋ → ℋ) '' (cyclicOrbitSubmodule M x : Set ℋ) ⊆
          (cyclicOrbitSubmodule M x : Set ℋ) := by
        rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
        exact ⟨A * B, mul_mem hA hB, rfl⟩
      have hSubCl := Set.Subset.trans (image_closure_subset_closure_image A.continuous)
        (closure_mono hSubImg)
      exact hSubCl ⟨v, hv, rfl⟩
    have hProjMem : ∀ hComp : CompleteSpace (cyclicClosedSubspace M x),
        @Submodule.starProjection ℂ ℋ _ _ _ (cyclicClosedSubspace M x)
          (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ ℋ _ _ _
            (cyclicClosedSubspace M x) hComp) ∈
          opCommutant (M : Set (ℋ →L[ℂ] ℋ)) := by
      intro hComp
      exact @hInvProj (cyclicClosedSubspace M x) hComp hInvCyc
    have hTIn : ∀ T ∈ opBicommutant (M : Set (ℋ →L[ℂ] ℋ)), T x ∈ cyclicClosedSubspace M x := by
      intro T hT
      have : CompleteSpace (cyclicClosedSubspace M x) := hClosed.completeSpace_coe
      have hPMem : (cyclicClosedSubspace M x).starProjection ∈
          opCommutant (M : Set (ℋ →L[ℂ] ℋ)) := hInvProj (cyclicClosedSubspace M x) hInvCyc
      have hComm := hT _ hPMem
      have hPx : (cyclicClosedSubspace M x).starProjection x = x :=
        Submodule.starProjection_eq_self_iff.mpr hxMem
      have hEq : T x = (cyclicClosedSubspace M x).starProjection (T x) := by
        calc
          T x = T ((cyclicClosedSubspace M x).starProjection x) := by rw [hPx]
          _ = (T ∘L (cyclicClosedSubspace M x).starProjection) x := rfl
          _ = ((cyclicClosedSubspace M x).starProjection ∘L T) x := by rw [hComm]
          _ = (cyclicClosedSubspace M x).starProjection (T x) := rfl
      rw [hEq]
      exact Submodule.starProjection_apply_mem _ _
    exact ⟨hClosed, hxMem, hInvCyc, hProjMem, hTIn⟩
  have hDensity : ∀ T ∈ opBicommutant (M : Set (ℋ →L[ℂ] ℋ)),
      ∀ (n : ℕ) (x : Fin n → ℋ) (ε : ℝ), 0 < ε →
        ∃ A ∈ M, ∀ i : Fin n, ‖T (x i) - A (x i)‖ < ε := by
    intro T hT n x ε hε
    let ℋn := PiLp 2 (fun _ : Fin n => ℋ)
    let v₀ : ℋn := WithLp.toLp 2 x
    let U : Submodule ℂ ℋn :=
      { carrier := {w : ℋn | ∃ A ∈ M, diagAmplify n A v₀ = w}
        add_mem' := by
          rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
          refine ⟨A + B, add_mem hA hB, ?_⟩
          ext i
          rfl
        zero_mem' := ⟨0, zero_mem M, by ext i; rfl⟩
        smul_mem' := by
          rintro c _ ⟨A, hA, rfl⟩
          refine ⟨c • A, M.smul_mem hA c, ?_⟩
          ext i
          rfl }
    let K : Submodule ℂ ℋn := U.topologicalClosure
    have hKClosed : IsClosed (K : Set ℋn) := U.isClosed_topologicalClosure
    have : CompleteSpace K := hKClosed.completeSpace_coe
    let P : ℋn →L[ℂ] ℋn := K.starProjection
    have hKInv : ∀ A ∈ M, ∀ w ∈ K, diagAmplify n A w ∈ K := by
      intro A hA w hw
      have hSubImg : (diagAmplify n A : ℋn → ℋn) '' (U : Set ℋn) ⊆ (U : Set ℋn) := by
        rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
        refine ⟨A * B, mul_mem hA hB, ?_⟩
        ext i
        rfl
      have hSubCl := Set.Subset.trans
        (image_closure_subset_closure_image (diagAmplify n A).continuous)
        (closure_mono hSubImg)
      exact hSubCl ⟨w, hw, rfl⟩
    have hPCommM : ∀ A ∈ M, P ∘L diagAmplify n A = diagAmplify n A ∘L P := by
      intro A hA
      have hStarA : ContinuousLinearMap.adjoint A ∈ M := star_mem hA
      have hInvAdj : ∀ w ∈ K, ContinuousLinearMap.adjoint (diagAmplify n A) w ∈ K := by
        rw [diagAmplify_adjoint]
        exact hKInv _ hStarA
      exact invariant_subspace_starProjection_commutes K (hKInv A hA) hInvAdj
    have hEntryComm : ∀ (i j : Fin n),
        piLpCoordProj n i ∘L P ∘L piLpCoordSingle n j ∈ opCommutant (M : Set (ℋ →L[ℂ] ℋ)) := by
      intro i j A hA
      ext u
      have hLeft : diagAmplify n A (piLpCoordSingle n j u) = piLpCoordSingle n j (A u) := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [diagAmplify_apply, piLpCoordSingle]
        · simp [diagAmplify_apply, piLpCoordSingle, hk]
      have hCommP := congr_arg (fun L : ℋn →L[ℂ] ℋn => L (piLpCoordSingle n j u)) (hPCommM A hA)
      change P (diagAmplify n A (piLpCoordSingle n j u)) =
        diagAmplify n A (P (piLpCoordSingle n j u)) at hCommP
      rw [hLeft] at hCommP
      have hCoord := congr_arg (fun w : ℋn => w i) hCommP
      exact hCoord
    have hTCommP : diagAmplify n T ∘L P = P ∘L diagAmplify n T := by
      ext v i
      change T ((P v) i) = (P (diagAmplify n T v)) i
      have hDecompV : v = ∑ j : Fin n, piLpCoordSingle n j (v j) := piLp_eq_sum_single n v
      have hDecompTV : diagAmplify n T v = ∑ j : Fin n, piLpCoordSingle n j (T (v j)) :=
        piLp_eq_sum_single n (diagAmplify n T v)
      have hLHS : T ((P v) i) =
          ∑ j : Fin n, T ((piLpCoordProj n i ∘L P ∘L piLpCoordSingle n j) (v j)) := by
        conv_lhs => rw [hDecompV]
        change (T ∘L piLpCoordProj n i ∘L P) (∑ j : Fin n, piLpCoordSingle n j (v j)) = _
        rw [map_sum]
        rfl
      have hRHS : (P (diagAmplify n T v)) i =
          ∑ j : Fin n, (piLpCoordProj n i ∘L P ∘L piLpCoordSingle n j) (T (v j)) := by
        conv_lhs => rw [hDecompTV]
        change (piLpCoordProj n i ∘L P) (∑ j : Fin n, piLpCoordSingle n j (T (v j))) = _
        rw [map_sum]
        rfl
      rw [hLHS, hRHS]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hTE := hT _ (hEntryComm i j)
      exact congr_arg (fun L : ℋ →L[ℂ] ℋ => L (v j)) hTE
    have hv0U : v₀ ∈ U := ⟨1, one_mem M, by rw [diagAmplify_one]; rfl⟩
    have hv0K : v₀ ∈ K := Submodule.le_topologicalClosure U hv0U
    have hPv0 : P v₀ = v₀ := Submodule.starProjection_eq_self_iff.mpr hv0K
    have hTv0K : diagAmplify n T v₀ ∈ K := by
      have hEq : diagAmplify n T v₀ = P (diagAmplify n T v₀) := by
        calc
          diagAmplify n T v₀ = diagAmplify n T (P v₀) := by rw [hPv0]
          _ = (diagAmplify n T ∘L P) v₀ := rfl
          _ = (P ∘L diagAmplify n T) v₀ := by rw [hTCommP]
          _ = P (diagAmplify n T v₀) := rfl
      rw [hEq]
      exact Submodule.starProjection_apply_mem K _
    have hCl : diagAmplify n T v₀ ∈ closure (U : Set ℋn) := hTv0K
    obtain ⟨w, hwU, hwDist⟩ := Metric.mem_closure_iff.mp hCl ε hε
    rcases hwU with ⟨A, hA, rfl⟩
    refine ⟨A, hA, fun i => ?_⟩
    rw [dist_eq_norm] at hwDist
    have hCoordLe : ‖(diagAmplify n T v₀ - diagAmplify n A v₀) i‖ ≤
        ‖diagAmplify n T v₀ - diagAmplify n A v₀‖ := PiLp.norm_apply_le _ i
    have hEqCoord : (diagAmplify n T v₀ - diagAmplify n A v₀) i = T (x i) - A (x i) := rfl
    rw [hEqCoord] at hCoordLe
    exact lt_of_le_of_lt hCoordLe hwDist
  have hBicClosed : IsSOTClosed (opBicommutant (M : Set (ℋ →L[ℂ] ℋ))) :=
    isSOTClosed_opCommutant (opCommutant (M : Set (ℋ →L[ℂ] ℋ)))
  have hBicIff : opBicommutant (M : Set (ℋ →L[ℂ] ℋ)) = (M : Set (ℋ →L[ℂ] ℋ)) ↔
      IsSOTClosed (M : Set (ℋ →L[ℂ] ℋ)) := by
    constructor
    · intro hEq
      rw [← hEq]
      exact hBicClosed
    · intro hClosed
      refine Set.Subset.antisymm ?_ (subset_opBicommutant (M : Set (ℋ →L[ℂ] ℋ)))
      intro T hT
      exact hClosed T (hDensity T hT)
  exact ⟨⟨subset_opBicommutant (M : Set (ℋ →L[ℂ] ℋ)),
      opCommutant_bicommutant_eq (M : Set (ℋ →L[ℂ] ℋ))⟩,
    hInvProj, hCyclic, hDensity, ⟨hBicClosed, hBicIff⟩⟩

/-! ## Section 3: Classical Lorentzian and Complexified-Boost Rindler Wedge Geometry -/

/-- Open 4D Lorentzian Rindler right wedge `W_R = {x : Fin 4 → ℝ | |x 0| < x 1}`. -/
def rindlerRightWedge : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | |x 0| < x 1}

/-- Opposite 4D Lorentzian Rindler left wedge `W_L = {x : Fin 4 → ℝ | x 1 < -|x 0|} = -W_R`. -/
def rindlerLeftWedge : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | x 1 < -|x 0|}

/-- Open backward lightcone `-V_+ = {η ∈ ℝ^{1,3} | η₀ < 0 ∧ η² < 0}` characterizing the
Bisognano-Wichmann backward analyticity tube `ℝ⁴ - i V_+`. -/
def backwardOpenLightcone : Set (Fin 4 → ℝ) :=
  {η : Fin 4 → ℝ | η 0 < 0 ∧ minkowskiNormSq η < 0}

/-- `CPT` wedge reflection `j(x₀, x₁, x₂, x₃) = (-x₀, -x₁, x₂, x₃)` mapping `W_R` to `W_L`. -/
def cptWedgeReflection (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-x 0, -x 1, x 2, x 3]

/-- Complex matrix representation `diag(-1, -1, 1, 1)` of the `CPT` wedge reflection `j`. -/
def cptWedgeReflectionMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(-1 : ℂ), 0, 0, 0;
     0, -1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Real `(x₀, x₁)` hyperbolic Lorentz boost matrix `Λ(s)` with rapidity `s : ℝ`. -/
def rindlerBoost (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh s, Real.sinh s, 0, 0;
     Real.sinh s, Real.cosh s, 0, 0;
     0,           0,           1, 0;
     0,           0,           0, 1]

/-- Complex analytic continuation `Λ(z)` of the Rindler boost flow to `z ∈ ℂ`. -/
def rindlerBoostComplex (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![Complex.cosh z, Complex.sinh z, 0, 0;
     Complex.sinh z, Complex.cosh z, 0, 0;
     0,              0,              1, 0;
     0,              0,              0, 1]

/-- Uniformly accelerated Rindler worldline `x(τ) = (a⁻¹ sinh(a τ), a⁻¹ cosh(a τ), x₂, x₃)`
parameterized by proper time `τ : ℝ` at constant proper acceleration `a > 0`. -/
def rindlerWorldline (a x₂ x₃ τ : ℝ) : Fin 4 → ℝ :=
  ![a⁻¹ * Real.sinh (a * τ), a⁻¹ * Real.cosh (a * τ), x₂, x₃]

/-- Proper-time 4-velocity `u(τ) = dx/dτ = (cosh(a τ), sinh(a τ), 0, 0)` of a Rindler observer. -/
def rindlerVelocity (a τ : ℝ) : Fin 4 → ℝ :=
  ![Real.cosh (a * τ), Real.sinh (a * τ), 0, 0]

/-- Proper-time 4-acceleration `α(τ) = du/dτ = (a sinh(a τ), a cosh(a τ), 0, 0)`. -/
def rindlerAcceleration (a τ : ℝ) : Fin 4 → ℝ :=
  ![a * Real.sinh (a * τ), a * Real.cosh (a * τ), 0, 0]

/-- Geometric imaginary-proper-time boost period `β_Unruh = 2 π / a` along a worldline of constant
proper acceleration `a`. -/
def unruhBeta (a : ℝ) : ℝ :=
  2 * Real.pi / a

/-- Reciprocal geometric boost-period scale `T_Unruh = a / (2 π)` for proper acceleration `a`. -/
def unruhTemperature (a : ℝ) : ℝ :=
  a / (2 * Real.pi)

private lemma rindlerBoost_zero : rindlerBoost 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rindlerBoost]

private lemma rindlerBoost_add (s t : ℝ) :
    rindlerBoost (s + t) = rindlerBoost s * rindlerBoost t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rindlerBoost, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_add, Real.sinh_add] <;>
    ring

private lemma rindlerBoost_lorentz (s : ℝ) :
    (rindlerBoost s)ᵀ * minkowskiMatrix * rindlerBoost s = minkowskiMatrix := by
  have hHyp := Real.cosh_sq_sub_sinh_sq s
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rindlerBoost, minkowskiMatrix, minkowskiDiag, Matrix.mul_apply, Fin.sum_univ_four] <;>
    nlinarith [hHyp]

private lemma rindlerBoost_det (s : ℝ) : (rindlerBoost s).det = 1 := by
  have hHyp := Real.cosh_sq_sub_sinh_sq s
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, rindlerBoost, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, Fin.succ_zero_eq_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  linarith

private lemma rindlerBoost_mulVec_apply (s : ℝ) (x : Fin 4 → ℝ) :
    (rindlerBoost s *ᵥ x) 0 = Real.cosh s * x 0 + Real.sinh s * x 1 ∧
    (rindlerBoost s *ᵥ x) 1 = Real.sinh s * x 0 + Real.cosh s * x 1 ∧
    (rindlerBoost s *ᵥ x) 2 = x 2 ∧
    (rindlerBoost s *ᵥ x) 3 = x 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [rindlerBoost, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma rindlerBoost_preserves_minkowskiNormSq (s : ℝ) (x : Fin 4 → ℝ) :
    minkowskiNormSq (rindlerBoost s *ᵥ x) = minkowskiNormSq x := by
  obtain ⟨h0, h1, h2, h3⟩ := rindlerBoost_mulVec_apply s x
  have hHyp := Real.cosh_sq_sub_sinh_sq s
  simp only [minkowskiNormSq, minkowskiDiag, Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num
  nlinarith [hHyp, sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma mem_rindlerRightWedge_iff (x : Fin 4 → ℝ) :
    x ∈ rindlerRightWedge ↔ 0 < x 1 + x 0 ∧ 0 < x 1 - x 0 := by
  unfold rindlerRightWedge
  simp only [Set.mem_ofPred_eq, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

private lemma rindlerBoost_preserves_rightWedge (s : ℝ) (x : Fin 4 → ℝ) :
    rindlerBoost s *ᵥ x ∈ rindlerRightWedge ↔ x ∈ rindlerRightWedge := by
  obtain ⟨h0, h1, _, _⟩ := rindlerBoost_mulVec_apply s x
  rw [mem_rindlerRightWedge_iff, mem_rindlerRightWedge_iff, h0, h1]
  have hPlus : (Real.sinh s * x 0 + Real.cosh s * x 1) +
      (Real.cosh s * x 0 + Real.sinh s * x 1) = Real.exp s * (x 1 + x 0) := by
    rw [← Real.cosh_add_sinh s]
    ring
  have hMinus : (Real.sinh s * x 0 + Real.cosh s * x 1) -
      (Real.cosh s * x 0 + Real.sinh s * x 1) = Real.exp (-s) * (x 1 - x 0) := by
    rw [← Real.cosh_sub_sinh s]
    ring
  rw [hPlus, hMinus, mul_pos_iff_of_pos_left (Real.exp_pos s),
    mul_pos_iff_of_pos_left (Real.exp_pos (-s))]

private lemma rindlerBoostComplex_ofReal (s : ℝ) :
    rindlerBoostComplex (s : ℂ) = (rindlerBoost s).map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rindlerBoostComplex, rindlerBoost, Complex.ofReal_cosh, Complex.ofReal_sinh]

private lemma rindlerBoostComplex_zero : rindlerBoostComplex 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rindlerBoostComplex]

private lemma rindlerBoostComplex_add (z w : ℂ) :
    rindlerBoostComplex (z + w) = rindlerBoostComplex z * rindlerBoostComplex w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rindlerBoostComplex, Matrix.mul_apply, Fin.sum_univ_four, Complex.cosh_add,
      Complex.sinh_add] <;>
    ring

private lemma complex_cosh_I_mul_pi : Complex.cosh (Complex.I * Real.pi) = -1 := by
  rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi]
  simp

private lemma complex_sinh_I_mul_pi : Complex.sinh (Complex.I * Real.pi) = 0 := by
  rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi]
  simp

private lemma rindlerBoostComplex_wick_pi :
    rindlerBoostComplex (-Complex.I * Real.pi) = cptWedgeReflectionMatrix := by
  have hNeg : -Complex.I * (Real.pi : ℂ) = -(Complex.I * (Real.pi : ℂ)) := by ring
  rw [hNeg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rindlerBoostComplex, cptWedgeReflectionMatrix, complex_cosh_I_mul_pi,
      complex_sinh_I_mul_pi]

private lemma rindlerBoostComplex_periodic (z : ℂ) :
    rindlerBoostComplex (z - (2 * Real.pi : ℂ) * Complex.I) = rindlerBoostComplex z := by
  have hSplit : z - (2 * Real.pi : ℂ) * Complex.I =
      z + (-Complex.I * Real.pi + -Complex.I * Real.pi) := by ring
  rw [hSplit, rindlerBoostComplex_add, rindlerBoostComplex_add, rindlerBoostComplex_wick_pi]
  have hSq : cptWedgeReflectionMatrix * cptWedgeReflectionMatrix = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cptWedgeReflectionMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  rw [hSq, mul_one]

private lemma rindlerBoostComplex_backward_tube
    {x : Fin 4 → ℝ} (hx : x ∈ rindlerRightWedge) (s θ : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    (fun μ : Fin 4 =>
      (rindlerBoostComplex ((s : ℂ) - Complex.I * (θ : ℂ)) *ᵥ (fun ν => (x ν : ℂ))) μ |>.im) ∈
      backwardOpenLightcone := by
  set y : Fin 4 → ℝ := rindlerBoost s *ᵥ x
  have hy : y ∈ rindlerRightWedge := (rindlerBoost_preserves_rightWedge s x).mpr hx
  have hSplit : (s : ℂ) - Complex.I * (θ : ℂ) = -(Complex.I * (θ : ℂ)) + (s : ℂ) := by ring
  have hVecReal : rindlerBoostComplex (s : ℂ) *ᵥ (fun ν => (x ν : ℂ)) =
      fun ν => (y ν : ℂ) := by
    ext μ
    rw [rindlerBoostComplex_ofReal]
    simp only [y, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_four]
    push_cast
    rfl
  have hVec : rindlerBoostComplex ((s : ℂ) - Complex.I * (θ : ℂ)) *ᵥ (fun ν => (x ν : ℂ)) =
      rindlerBoostComplex (-(Complex.I * (θ : ℂ))) *ᵥ (fun ν => (y ν : ℂ)) := by
    rw [hSplit, rindlerBoostComplex_add, ← Matrix.mulVec_mulVec, hVecReal]
  have hCosh : Complex.cosh (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) := by
    rw [Complex.cosh_neg, mul_comm Complex.I (θ : ℂ), Complex.cosh_mul_I, Complex.ofReal_cos]
  have hSinh : Complex.sinh (-(Complex.I * (θ : ℂ))) = -(Complex.I * (Real.sin θ : ℂ)) := by
    rw [Complex.sinh_neg, mul_comm Complex.I (θ : ℂ), Complex.sinh_mul_I, Complex.ofReal_sin,
      mul_comm]
  have hIm0 : ((rindlerBoostComplex ((s : ℂ) - Complex.I * (θ : ℂ)) *ᵥ
      (fun ν => (x ν : ℂ))) 0).im = -(Real.sin θ * y 1) := by
    rw [hVec]
    simp only [rindlerBoostComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hCosh, hSinh]
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im, zero_mul, mul_zero, one_mul]
    ring
  have hIm1 : ((rindlerBoostComplex ((s : ℂ) - Complex.I * (θ : ℂ)) *ᵥ
      (fun ν => (x ν : ℂ))) 1).im = -(Real.sin θ * y 0) := by
    rw [hVec]
    simp only [rindlerBoostComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hCosh, hSinh]
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im, zero_mul, mul_zero, one_mul]
    ring
  have hIm2 : ((rindlerBoostComplex ((s : ℂ) - Complex.I * (θ : ℂ)) *ᵥ
      (fun ν => (x ν : ℂ))) 2).im = 0 := by
    rw [hVec]
    simp only [rindlerBoostComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp
  have hIm3 : ((rindlerBoostComplex ((s : ℂ) - Complex.I * (θ : ℂ)) *ᵥ
      (fun ν => (x ν : ℂ))) 3).im = 0 := by
    rw [hVec]
    simp only [rindlerBoostComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp
  have hSinPos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hy1Pos : 0 < y 1 := lt_of_le_of_lt (abs_nonneg (y 0)) hy
  have hySqDiff : 0 < y 1 ^ 2 - y 0 ^ 2 := by
    have hAbsLt : |y 0| < y 1 := hy
    have hSqLt : (y 0) ^ 2 < (y 1) ^ 2 := by
      rw [← sq_abs (y 0)]
      exact sq_lt_sq' (by linarith [abs_nonneg (y 0)]) hAbsLt
    linarith
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [hIm0]
    nlinarith
  · simp only [minkowskiNormSq, minkowskiDiag, Fin.sum_univ_four, hIm0, hIm1, hIm2, hIm3]
    norm_num
    have hSinSqPos : 0 < (Real.sin θ) ^ 2 := sq_pos_of_pos hSinPos
    nlinarith

/-- **Headline Theorem 3 (Classical Lorentzian and Complexified-Boost Geometric Backbone of Bisognano-Wichmann and Unruh Periodicity).**
Scope: Formalizes the classical Lorentzian and complexified-boost geometric backbone underlying
Bisognano-Wichmann and Unruh periodicity in 4D Minkowski space `ℝ^{1,3}` with signature
`η = diag(-1, 1, 1, 1)`:
1. The Rindler right wedge `W_R = {x | |x₀| < x₁}` and left wedge `W_L = {x | x₁ < -|x₀|}` are
   disjoint opposite wedges (`W_L = -W_R`) exchanged by the involutive `CPT` wedge reflection
   `j(x₀, x₁, x₂, x₃) = (-x₀, -x₁, x₂, x₃)`, which preserves the Minkowski quadratic form;
2. The real hyperbolic Lorentz boost flow `Λ(s)` is a one-parameter proper Lorentz group preserving
   `η`, `det Λ(s) = 1`, `minkowskiNormSq`, and `W_R`;
3. Its complex analytic continuation `Λ(z)` satisfies the exact group law `Λ(z + w) = Λ(z) Λ(w)`,
   exact Wick rotation `Λ(-i π) = j` mapping `W_R` onto `W_L`, exact `2π`-periodicity
   `Λ(z - 2π i) = Λ(z)`, and strict backward-tube membership
   `Im(Λ(s - i θ) x) ∈ -V_+` for every `x ∈ W_R`, `s ∈ ℝ`, and `0 < θ < π`;
4. Every uniformly accelerated worldline `x(τ) = (a⁻¹ sinh(a τ), a⁻¹ cosh(a τ), x₂, x₃)` (`a > 0`)
   lies in `W_R`, is generated by `Λ(a Δτ) x(τ) = x(τ + Δτ)`, has unit timelike 4-velocity
   `u² = -1` and orthogonal proper acceleration `α² = a²`, `η(u, α) = 0`, and exhibits the exact
   geometric imaginary-proper-time boost period `β_Unruh = 2π / a` (with reciprocal scale
   `T_Unruh = a / (2π)`), obeying `Λ(a (τ - i β_Unruh)) = Λ(a τ)` and half-period `CPT`
   reflection `Λ(a (τ - i β_Unruh / 2)) = Λ(a τ) j`.

Does not prove: Any (free or interacting) QFT operator-algebraic derivation of
`Δ^{it} = U(Λ(-2π t))`, `J = Θ R_1(π)`, or the quantum Unruh KMS state condition on a vacuum state
from the Reeh-Schlieder theorem, Lorentz covariance, and edge-of-the-wedge continuation. -/
theorem thm_bisognano_wichmann_rindler_wedge_boost_modular_flow :
    (rindlerLeftWedge = {x : Fin 4 → ℝ | -x ∈ rindlerRightWedge} ∧
      Disjoint rindlerRightWedge rindlerLeftWedge ∧
      (∀ x : Fin 4 → ℝ, cptWedgeReflection (cptWedgeReflection x) = x) ∧
      (∀ x : Fin 4 → ℝ, cptWedgeReflection x ∈ rindlerLeftWedge ↔ x ∈ rindlerRightWedge) ∧
      (∀ x : Fin 4 → ℝ, minkowskiNormSq (cptWedgeReflection x) = minkowskiNormSq x)) ∧
    (rindlerBoost 0 = 1 ∧
      (∀ s t : ℝ, rindlerBoost (s + t) = rindlerBoost s * rindlerBoost t) ∧
      (∀ s : ℝ, (rindlerBoost s)ᵀ * minkowskiMatrix * rindlerBoost s = minkowskiMatrix ∧
        (rindlerBoost s).det = 1) ∧
      (∀ (s : ℝ) (x : Fin 4 → ℝ), minkowskiNormSq (rindlerBoost s *ᵥ x) = minkowskiNormSq x) ∧
      (∀ (s : ℝ) (x : Fin 4 → ℝ),
        rindlerBoost s *ᵥ x ∈ rindlerRightWedge ↔ x ∈ rindlerRightWedge)) ∧
    ((∀ s : ℝ, rindlerBoostComplex (s : ℂ) = (rindlerBoost s).map Complex.ofReal) ∧
      rindlerBoostComplex 0 = 1 ∧
      (∀ z w : ℂ, rindlerBoostComplex (z + w) = rindlerBoostComplex z * rindlerBoostComplex w) ∧
      rindlerBoostComplex (-Complex.I * Real.pi) = cptWedgeReflectionMatrix ∧
      (∀ x : Fin 4 → ℝ,
        rindlerBoostComplex (-Complex.I * Real.pi) *ᵥ (fun μ => (x μ : ℂ)) =
          fun μ => (cptWedgeReflection x μ : ℂ)) ∧
      (∀ z : ℂ, rindlerBoostComplex (z - (2 * Real.pi : ℂ) * Complex.I) = rindlerBoostComplex z) ∧
      (∀ (x : Fin 4 → ℝ) (s θ : ℝ), x ∈ rindlerRightWedge → 0 < θ → θ < Real.pi →
        (fun μ : Fin 4 =>
          (rindlerBoostComplex ((s : ℂ) - Complex.I * (θ : ℂ)) *ᵥ (fun ν => (x ν : ℂ))) μ |>.im) ∈
          backwardOpenLightcone)) ∧
    (∀ (a x₂ x₃ : ℝ), 0 < a →
      unruhBeta a * unruhTemperature a = 1 ∧
      (∀ τ : ℝ, rindlerWorldline a x₂ x₃ τ ∈ rindlerRightWedge) ∧
      (∀ τ Δτ : ℝ,
        rindlerBoost (a * Δτ) *ᵥ rindlerWorldline a x₂ x₃ τ =
          rindlerWorldline a x₂ x₃ (τ + Δτ)) ∧
      (∀ (τ : ℝ) (μ : Fin 4),
        HasDerivAt (fun t : ℝ => rindlerWorldline a x₂ x₃ t μ) (rindlerVelocity a τ μ) τ) ∧
      (∀ (τ : ℝ) (μ : Fin 4),
        HasDerivAt (fun t : ℝ => rindlerVelocity a t μ) (rindlerAcceleration a τ μ) τ) ∧
      (∀ τ : ℝ,
        minkowskiNormSq (rindlerVelocity a τ) = -1 ∧
        minkowskiNormSq (rindlerAcceleration a τ) = a ^ 2 ∧
        (∑ μ : Fin 4, minkowskiDiag μ * rindlerVelocity a τ μ * rindlerAcceleration a τ μ) = 0) ∧
      (∀ τ : ℝ,
        rindlerBoostComplex ((a : ℂ) * ((τ : ℂ) - Complex.I * (unruhBeta a : ℂ))) =
          rindlerBoostComplex ((a : ℂ) * (τ : ℂ))) ∧
      (∀ τ : ℝ,
        rindlerBoostComplex ((a : ℂ) * ((τ : ℂ) - Complex.I * ((unruhBeta a / 2 : ℝ) : ℂ))) =
          rindlerBoostComplex ((a : ℂ) * (τ : ℂ)) * cptWedgeReflectionMatrix)) := by
  have hWedgeNeg : rindlerLeftWedge = {x : Fin 4 → ℝ | -x ∈ rindlerRightWedge} := by
    ext x
    simp only [rindlerLeftWedge, rindlerRightWedge, Set.mem_ofPred_eq, Pi.neg_apply, abs_neg]
    constructor <;> intro h <;> linarith
  have hWedgeDisj : Disjoint rindlerRightWedge rindlerLeftWedge := by
    rw [Set.disjoint_left]
    intro x hR hL
    have h1 : |x 0| < x 1 := hR
    have h2 : x 1 < -|x 0| := hL
    linarith [abs_nonneg (x 0)]
  have hCPTInv : ∀ x : Fin 4 → ℝ, cptWedgeReflection (cptWedgeReflection x) = x := by
    intro x
    ext μ
    fin_cases μ <;> simp [cptWedgeReflection]
  have hCPTMap : ∀ x : Fin 4 → ℝ,
      cptWedgeReflection x ∈ rindlerLeftWedge ↔ x ∈ rindlerRightWedge := by
    intro x
    simp only [rindlerLeftWedge, rindlerRightWedge, cptWedgeReflection, Set.mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
    constructor <;> intro h <;> linarith
  have hCPTNorm : ∀ x : Fin 4 → ℝ,
      minkowskiNormSq (cptWedgeReflection x) = minkowskiNormSq x := by
    intro x
    simp only [minkowskiNormSq, cptWedgeReflection, minkowskiDiag, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hWickApply : ∀ x : Fin 4 → ℝ,
      rindlerBoostComplex (-Complex.I * Real.pi) *ᵥ (fun μ => (x μ : ℂ)) =
        fun μ => (cptWedgeReflection x μ : ℂ) := by
    intro x
    rw [rindlerBoostComplex_wick_pi]
    ext μ
    fin_cases μ <;>
      simp [cptWedgeReflectionMatrix, cptWedgeReflection, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
  refine ⟨⟨hWedgeNeg, hWedgeDisj, hCPTInv, hCPTMap, hCPTNorm⟩,
    ⟨rindlerBoost_zero, rindlerBoost_add,
      fun s => ⟨rindlerBoost_lorentz s, rindlerBoost_det s⟩,
      rindlerBoost_preserves_minkowskiNormSq, rindlerBoost_preserves_rightWedge⟩,
    ⟨rindlerBoostComplex_ofReal, rindlerBoostComplex_zero, rindlerBoostComplex_add,
      rindlerBoostComplex_wick_pi, hWickApply, rindlerBoostComplex_periodic,
      fun _ s θ hx hθ0 hθpi => rindlerBoostComplex_backward_tube hx s θ hθ0 hθpi⟩, ?_⟩
  intro a x₂ x₃ ha
  have haNe : a ≠ 0 := ne_of_gt ha
  have hPiNe : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hBetaT : unruhBeta a * unruhTemperature a = 1 := by
    unfold unruhBeta unruhTemperature
    field_simp [haNe, hPiNe]
  have hInWedge : ∀ τ : ℝ, rindlerWorldline a x₂ x₃ τ ∈ rindlerRightWedge := by
    intro τ
    rw [mem_rindlerRightWedge_iff]
    simp only [rindlerWorldline, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hPlus : a⁻¹ * Real.cosh (a * τ) + a⁻¹ * Real.sinh (a * τ) = a⁻¹ * Real.exp (a * τ) := by
      rw [← mul_add, Real.cosh_add_sinh]
    have hMinus : a⁻¹ * Real.cosh (a * τ) - a⁻¹ * Real.sinh (a * τ) =
        a⁻¹ * Real.exp (-(a * τ)) := by
      rw [← mul_sub, Real.cosh_sub_sinh]
    rw [hPlus, hMinus]
    exact ⟨mul_pos (inv_pos.mpr ha) (Real.exp_pos _),
      mul_pos (inv_pos.mpr ha) (Real.exp_pos _)⟩
  have hOrbit : ∀ τ Δτ : ℝ,
      rindlerBoost (a * Δτ) *ᵥ rindlerWorldline a x₂ x₃ τ =
        rindlerWorldline a x₂ x₃ (τ + Δτ) := by
    intro τ Δτ
    obtain ⟨h0, h1, h2, h3⟩ := rindlerBoost_mulVec_apply (a * Δτ) (rindlerWorldline a x₂ x₃ τ)
    ext μ
    fin_cases μ
    · change (rindlerBoost (a * Δτ) *ᵥ rindlerWorldline a x₂ x₃ τ) 0 =
        a⁻¹ * Real.sinh (a * (τ + Δτ))
      rw [h0]
      simp only [rindlerWorldline, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hArg : a * (τ + Δτ) = a * τ + a * Δτ := by ring
      rw [hArg, Real.sinh_add]
      ring
    · change (rindlerBoost (a * Δτ) *ᵥ rindlerWorldline a x₂ x₃ τ) 1 =
        a⁻¹ * Real.cosh (a * (τ + Δτ))
      rw [h1]
      simp only [rindlerWorldline, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hArg : a * (τ + Δτ) = a * τ + a * Δτ := by ring
      rw [hArg, Real.cosh_add]
      ring
    · change (rindlerBoost (a * Δτ) *ᵥ rindlerWorldline a x₂ x₃ τ) 2 = x₂
      rw [h2]
      rfl
    · change (rindlerBoost (a * Δτ) *ᵥ rindlerWorldline a x₂ x₃ τ) 3 = x₃
      rw [h3]
      rfl
  have hVelDeriv : ∀ (τ : ℝ) (μ : Fin 4),
      HasDerivAt (fun t : ℝ => rindlerWorldline a x₂ x₃ t μ) (rindlerVelocity a τ μ) τ := by
    intro τ μ
    have hLin : HasDerivAt (fun t : ℝ => a * t) a τ := by
      simpa using (hasDerivAt_id τ).const_mul a
    fin_cases μ
    · change HasDerivAt (fun t : ℝ => a⁻¹ * Real.sinh (a * t)) (Real.cosh (a * τ)) τ
      have hS := (Real.hasDerivAt_sinh (a * τ)).comp τ hLin
      have hM := hS.const_mul a⁻¹
      have hEq : a⁻¹ * (Real.cosh (a * τ) * a) = Real.cosh (a * τ) := by
        field_simp [haNe]
      simpa only [Function.comp_def, hEq] using hM
    · change HasDerivAt (fun t : ℝ => a⁻¹ * Real.cosh (a * t)) (Real.sinh (a * τ)) τ
      have hC := (Real.hasDerivAt_cosh (a * τ)).comp τ hLin
      have hM := hC.const_mul a⁻¹
      have hEq : a⁻¹ * (Real.sinh (a * τ) * a) = Real.sinh (a * τ) := by
        field_simp [haNe]
      simpa only [Function.comp_def, hEq] using hM
    · change HasDerivAt (fun _ : ℝ => x₂) 0 τ
      exact hasDerivAt_const τ x₂
    · change HasDerivAt (fun _ : ℝ => x₃) 0 τ
      exact hasDerivAt_const τ x₃
  have hAccDeriv : ∀ (τ : ℝ) (μ : Fin 4),
      HasDerivAt (fun t : ℝ => rindlerVelocity a t μ) (rindlerAcceleration a τ μ) τ := by
    intro τ μ
    have hLin : HasDerivAt (fun t : ℝ => a * t) a τ := by
      simpa using (hasDerivAt_id τ).const_mul a
    fin_cases μ
    · change HasDerivAt (fun t : ℝ => Real.cosh (a * t)) (a * Real.sinh (a * τ)) τ
      have hC := (Real.hasDerivAt_cosh (a * τ)).comp τ hLin
      simpa only [Function.comp_def, mul_comm] using hC
    · change HasDerivAt (fun t : ℝ => Real.sinh (a * t)) (a * Real.cosh (a * τ)) τ
      have hS := (Real.hasDerivAt_sinh (a * τ)).comp τ hLin
      simpa only [Function.comp_def, mul_comm] using hS
    · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 τ
      exact hasDerivAt_const τ 0
    · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 τ
      exact hasDerivAt_const τ 0
  have hKinematics : ∀ τ : ℝ,
      minkowskiNormSq (rindlerVelocity a τ) = -1 ∧
      minkowskiNormSq (rindlerAcceleration a τ) = a ^ 2 ∧
      (∑ μ : Fin 4, minkowskiDiag μ * rindlerVelocity a τ μ * rindlerAcceleration a τ μ) = 0 := by
    intro τ
    have hHyp := Real.cosh_sq_sub_sinh_sq (a * τ)
    refine ⟨?_, ?_, ?_⟩
    · simp only [minkowskiNormSq, rindlerVelocity, minkowskiDiag, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      linarith
    · simp only [minkowskiNormSq, rindlerAcceleration, minkowskiDiag, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      nlinarith
    · simp only [rindlerVelocity, rindlerAcceleration, minkowskiDiag, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      ring
  have hKMSPeriod : ∀ τ : ℝ,
      rindlerBoostComplex ((a : ℂ) * ((τ : ℂ) - Complex.I * (unruhBeta a : ℂ))) =
        rindlerBoostComplex ((a : ℂ) * (τ : ℂ)) := by
    intro τ
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr haNe
    have hArg : (a : ℂ) * ((τ : ℂ) - Complex.I * (unruhBeta a : ℂ)) =
        (a : ℂ) * (τ : ℂ) - (2 * Real.pi : ℂ) * Complex.I := by
      unfold unruhBeta
      push_cast
      field_simp [haC]
    rw [hArg]
    exact rindlerBoostComplex_periodic ((a : ℂ) * (τ : ℂ))
  have hKMSHalf : ∀ τ : ℝ,
      rindlerBoostComplex ((a : ℂ) * ((τ : ℂ) - Complex.I * ((unruhBeta a / 2 : ℝ) : ℂ))) =
        rindlerBoostComplex ((a : ℂ) * (τ : ℂ)) * cptWedgeReflectionMatrix := by
    intro τ
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr haNe
    have hArg : (a : ℂ) * ((τ : ℂ) - Complex.I * ((unruhBeta a / 2 : ℝ) : ℂ)) =
        (a : ℂ) * (τ : ℂ) + (-Complex.I * (Real.pi : ℂ)) := by
      unfold unruhBeta
      push_cast
      field_simp [haC]
      ring
    rw [hArg, rindlerBoostComplex_add, rindlerBoostComplex_wick_pi]
  exact ⟨hBetaT, hInWedge, hOrbit, hVelDeriv, hAccDeriv, hKinematics, hKMSPeriod, hKMSHalf⟩

/-! ## Section 4: 4D Einstein-Hilbert Power-Counting Non-Renormalizability & `D₄` Planck EFT Cutoff -/

/-- Superficial degree of divergence `D(d, L, I, V) = d L - 2 I + 2 V` of a connected 2-derivative
graviton Feynman diagram with `L` loops, `I` internal propagators, and `V` vertices in `d`
spacetime dimensions. -/
def ehSuperficialDiv (d L I V : ℕ) : ℤ :=
  (d : ℤ) * (L : ℤ) - 2 * (I : ℤ) + 2 * (V : ℤ)

/-- Mass dimension `2 + 2 L` of the `L`-loop diffeomorphism-invariant geometric curvature
counterterm `R^{L+1}` (dimensionless metric `g_{μν}`, `[R] = 2`): `L = 1` gives `dim(R²) = 4`,
`L = 2` gives Goroff-Sagnotti `dim(R³) = 6`. -/
def ehCurvatureCountertermDim (L : ℕ) : ℕ :=
  2 + 2 * L

/-- Mass dimension `E + 2 + 2 L` of the canonical `E`-graviton `L`-loop local counterterm
`∂^{2 + 2 L} h^E` (`[h] = 1` in `d = 4`); for `E = 2` (2-point graviton self-energy), `4 + 2 L`. -/
def ehCanonicalOpDim (L E : ℕ) : ℕ :=
  E + 2 + 2 * L

/-- Mass dimension `-2 (L - 1)` of the gravitational coupling prefactor `G_N^{L - 1}` (`[G_N] = -2`)
multiplying the `L`-loop geometric curvature counterterm `R^{L+1}`. -/
def ehCouplingMassDim (L : ℕ) : ℤ :=
  -2 * ((L : ℤ) - 1)

/-- Mass dimension `-(2 L + E - 2)` of the canonical gravitational coupling prefactor
`κ^{2 L + E - 2}` (`[κ] = -1`) multiplying `∂^{2 + 2 L} h^E`. -/
def ehCanonicalCouplingDim (L E : ℕ) : ℤ :=
  -(2 * (L : ℤ) + (E : ℤ) - 2)

/-- Bare continuum smooth Lichnerowicz spin-2 wave operator `‖k‖² • h`. -/
def continuumGravitonOp (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  euclidNormSq k • h

/-- Geometric-series tail `∑_{L ≥ 2} c_L (E / M_Pl)^{2 L}` of higher-curvature EFT terms (starting
at `L = 2`, `R³` dimension) at fixed Planck cutoff `M_Pl = a⁻¹`. -/
def eftHigherCurvatureTail (c : ℕ → ℝ) (E MPl : ℝ) : ℝ :=
  ∑' m : ℕ, c (m + 2) * (E / MPl) ^ (2 * (m + 2))

private lemma list_sum_sub_two {vs : List ℕ} (hVal : ∀ v ∈ vs, 2 ≤ v) :
    (vs.map fun v => v - 2).sum + 2 * vs.length = vs.sum := by
  induction vs with
  | nil => simp
  | cons v rest ih =>
      have hv : 2 ≤ v := hVal v (List.mem_cons_self ..)
      have hRest : ∀ u ∈ rest, 2 ≤ u := fun u hu => hVal u (List.mem_cons_of_mem v hu)
      have ihRest := ih hRest
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

private lemma euclidNormSq_smul (E : ℝ) (k : Fin 4 → ℝ) :
    euclidNormSq (E • k) = E ^ 2 * euclidNormSq k := by
  unfold euclidNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma d4Dot_smul (E : ℝ) (k : Fin 4 → ℝ) (r : Fin 24) :
    d4Dot (E • k) r = E * d4Dot k r := by
  unfold d4Dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma z4Dot_smul (E : ℝ) (k : Fin 4 → ℝ) (i : Fin 8) :
    z4Dot (E • k) i = E * z4Dot k i := by
  unfold z4Dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma d4Dispersion_scale {E MPl : ℝ} (hE : 0 < E) (hM : 0 < MPl) (k : Fin 4 → ℝ) :
    d4Dispersion (E • k) (1 / MPl) = E ^ 2 * d4Dispersion k (E / MPl) := by
  unfold d4Dispersion
  have hSum : (∑ r : Fin 24, (1 - Real.cos ((1 / MPl) * d4Dot (E • k) r))) =
      ∑ r : Fin 24, (1 - Real.cos ((E / MPl) * d4Dot k r)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [d4Dot_smul]
    congr 2
    ring
  rw [hSum, ← mul_assoc]
  congr 1
  have hENe : E ≠ 0 := ne_of_gt hE
  have hMNe : MPl ≠ 0 := ne_of_gt hM
  field_simp [hENe, hMNe]

private lemma z4Dispersion_scale {E MPl : ℝ} (hE : 0 < E) (hM : 0 < MPl) (k : Fin 4 → ℝ) :
    z4Dispersion (E • k) (1 / MPl) = E ^ 2 * z4Dispersion k (E / MPl) := by
  unfold z4Dispersion
  have hSum : (∑ i : Fin 8, (1 - Real.cos ((1 / MPl) * z4Dot (E • k) i))) =
      ∑ i : Fin 8, (1 - Real.cos ((E / MPl) * z4Dot k i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [z4Dot_smul]
    congr 2
    ring
  rw [hSum, ← mul_assoc]
  congr 1
  have hENe : E ≠ 0 := ne_of_gt hE
  have hMNe : MPl ≠ 0 := ne_of_gt hM
  field_simp [hENe, hMNe]

private lemma d4GravitonOp_scale {E MPl : ℝ} (hE : 0 < E) (hM : 0 < MPl)
    (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) :
    d4GravitonOp (E • k) h (1 / MPl) = E ^ 2 • d4GravitonOp k h (E / MPl) := by
  unfold d4GravitonOp
  rw [d4Dispersion_scale hE hM k, smul_smul]

private lemma z4GravitonOp_scale {E MPl : ℝ} (hE : 0 < E) (hM : 0 < MPl)
    (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) :
    z4GravitonOp (E • k) h (1 / MPl) = E ^ 2 • z4GravitonOp k h (E / MPl) := by
  unfold z4GravitonOp
  rw [z4Dispersion_scale hE hM k, smul_smul]

private lemma eft_tail_summable_and_bound {C E MPl : ℝ} (hM : 0 < MPl)
    (hE0 : 0 ≤ E) (hELt : E < MPl) {c : ℕ → ℝ} (hc : ∀ L : ℕ, |c L| ≤ C) :
    Summable (fun m : ℕ => c (m + 2) * (E / MPl) ^ (2 * (m + 2))) ∧
    |eftHigherCurvatureTail c E MPl| ≤ C * (E / MPl) ^ 4 / (1 - (E / MPl) ^ 2) := by
  set r : ℝ := (E / MPl) ^ 2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hRatioLt : E / MPl < 1 := (div_lt_one hM).mpr hELt
  have hRatio0 : 0 ≤ E / MPl := div_nonneg hE0 (le_of_lt hM)
  have hrLt : r < 1 := by
    have h1 : (E / MPl) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hRatioLt hRatio0 (by norm_num)
    simpa [r] using h1
  have hGeom : Summable (fun m : ℕ => r ^ m) := summable_geometric_of_lt_one hr0 hrLt
  have hMaj : Summable (fun m : ℕ => (C * (E / MPl) ^ 4) * r ^ m) :=
    hGeom.mul_left (C * (E / MPl) ^ 4)
  have hTermBound : ∀ m : ℕ,
      ‖c (m + 2) * (E / MPl) ^ (2 * (m + 2))‖ ≤ (C * (E / MPl) ^ 4) * r ^ m := by
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hRatio0 _)]
    have hPow : (E / MPl) ^ (2 * (m + 2)) = (E / MPl) ^ 4 * r ^ m := by
      dsimp only [r]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hPow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc (m + 2)) (by positivity)
  have hAbsSum : Summable (fun m : ℕ => ‖c (m + 2) * (E / MPl) ^ (2 * (m + 2))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTermBound hMaj
  have hSum : Summable (fun m : ℕ => c (m + 2) * (E / MPl) ^ (2 * (m + 2))) :=
    hAbsSum.of_norm
  have hBound : |eftHigherCurvatureTail c E MPl| ≤ C * (E / MPl) ^ 4 / (1 - r) := by
    calc
      |eftHigherCurvatureTail c E MPl|
          = ‖∑' m : ℕ, c (m + 2) * (E / MPl) ^ (2 * (m + 2))‖ := by
              rw [eftHigherCurvatureTail, Real.norm_eq_abs]
      _ ≤ ∑' m : ℕ, ‖c (m + 2) * (E / MPl) ^ (2 * (m + 2))‖ := norm_tsum_le_tsum_norm hAbsSum
      _ ≤ ∑' m : ℕ, (C * (E / MPl) ^ 4) * r ^ m := hAbsSum.tsum_le_tsum hTermBound hMaj
      _ = (C * (E / MPl) ^ 4) * ∑' m : ℕ, r ^ m := hGeom.tsum_mul_left (C * (E / MPl) ^ 4)
      _ = (C * (E / MPl) ^ 4) * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hrLt]
      _ = C * (E / MPl) ^ 4 / (1 - r) := by ring
  exact ⟨hSum, hBound⟩

/-- **Headline Theorem 4 (4D Einstein-Hilbert Power-Counting Non-Renormalizability and `D₄` Planck-Cutoff EFT Suppression).**
Scope: Establishes the contrast between 4D Einstein-Hilbert power-counting non-renormalizability
and fixed-Planck-cutoff `D₄` effective field theory:
1. **4D Einstein-Hilbert Power-Counting Non-Renormalizability**:
   For any connected 4D graviton Feynman graph (`I + 1 = L + V`, `∑_{v ∈ vs} v = 2 I + E`, vertex
   valences `v ≥ 3`):
   - the superficial degree of divergence is `D(4, L, I, V) = 2 + 2 L`, independent of `I, V, E`;
   - total gravitational coupling order is `∑ (v - 2) = 2 L + E - 2`;
   - exact Lagrangian dimension balance `[-2(L - 1)] + (2 + 2 L) = 4` (geometric curvature
     `G_N^{L - 1} R^{L + 1}`) and `[-(2 L + E - 2)] + (E + 2 + 2 L) = 4` (canonical `∂^{2+2L} h^E`);
   - both `L ↦ 2 + 2 L` (with `L = 1` → `4` (`R²`) and Goroff-Sagnotti `L = 2` → `6` (`R³`)) and
     the canonical 2-point graviton dimension `L ↦ 4 + 2 L` are strictly increasing and unbounded,
     so no finite set `S : Finset ℕ` of operator dimensions covers all `L ≥ 1` power-counting
     counterterm dimensions (so closure fails at the level of naive power counting, absent
     on-shell cancellations);
2. **Fixed-Planck-Cutoff `D₄` EFT Suppression (`a = 1 / M_Pl`, zero `a → 0` continuum limit)**:
   Importing `Work.ReggeCurvatureContinuumLimitAndNonAbelianBianchi`:
   - every linearized free `TT` graviton mode under the diagonal `D₄` discrete wave operator at
     Euclidean momentum norm `E = ‖k‖` on a fixed `D₄` lattice (`a = 1 / M_Pl`) agrees with the
     isotropic EFT-improved Lichnerowicz operator up to `(1 / 180) (E / M_Pl)⁴ E² ‖h‖` and
     satisfies equal-energy `SO(4)` directional isotropy up to `(1 / 90) (E / M_Pl)⁴ E² ‖h‖`
     (while differing from bare continuum `‖k‖² h` by at most the isotropic `O((E / M_Pl)²)` term
     plus `(1 / 180) (E / M_Pl)⁴`);
   - at the same fixed Planck spacing `a = 1 / M_Pl`, a `ℤ⁴` hypercubic lattice incurs an
     `O((E / M_Pl)²)` directional splitting bounded below by `(1 / π⁴) (E / M_Pl)² E² ‖h‖` for
     `0 < E ≤ 2 π M_Pl`, which strictly exceeds the `D₄` directional splitting for every nonzero
     `TT` graviton mode and every `0 < E ≤ (9 / 10) M_Pl`;
   - conditional on uniformly bounded Wilson coefficients `|c_L| ≤ C`, the geometric-series tail
     of `L ≥ 2` higher-curvature counterterms (starting with Goroff-Sagnotti `R³`) converges
     absolutely for all `0 ≤ E < M_Pl` at fixed `a = 1 / M_Pl`, bounded by
     `C (E / M_Pl)⁴ / (1 - (E / M_Pl)²)` (and by `(4 / 3) C (E / M_Pl)⁴` for `0 ≤ E ≤ M_Pl / 2`),
     requiring zero `a → 0` continuum limit.

Does not prove: That power counting alone excludes on-shell cancellations (such as 1-loop
pure-gravity finiteness) or proves non-vanishing of `L ≥ 2` on-shell counterterm coefficients
(including the explicit 2-loop Goroff-Sagnotti numerical coefficient `209 / 2880` from tensorial
Feynman integrals); derivation of uniform Wilson-coefficient boundedness `|c_L| ≤ C` (or absence
of factorial `L!` asymptotic growth in perturbative loop coefficients); existence of a
non-perturbative asymptotic-safety UV fixed point; or nonlinear interacting graviton scattering
amplitudes on curved `D₄` slices. -/
theorem thm_4d_perturbative_gravity_nonrenormalizability_and_d4_planck_eft_cutoff :
    ((∀ (L I V E : ℕ) (vs : List ℕ),
        I + 1 = L + V →
        vs.length = V →
        vs.sum = 2 * I + E →
        (∀ v ∈ vs, 3 ≤ v) →
        ehSuperficialDiv 4 L I V = (2 + 2 * L : ℤ) ∧
        (vs.map fun v => v - 2).sum + 2 = 2 * L + E) ∧
      (∀ L E : ℕ,
        ehCouplingMassDim L + (ehCurvatureCountertermDim L : ℤ) = 4 ∧
        ehCanonicalCouplingDim L E + (ehCanonicalOpDim L E : ℤ) = 4) ∧
      StrictMono ehCurvatureCountertermDim ∧
      StrictMono (fun L : ℕ => ehCanonicalOpDim L 2) ∧
      (ehCurvatureCountertermDim 1 = 4 ∧ ehCurvatureCountertermDim 2 = 6 ∧
        ehCanonicalOpDim 1 2 = 6 ∧ ehCanonicalOpDim 2 2 = 8 ∧ ehCouplingMassDim 2 = -2) ∧
      (∀ S : Finset ℕ, ∃ L : ℕ, 1 ≤ L ∧
        ehCurvatureCountertermDim L ∉ S ∧ ehCanonicalOpDim L 2 ∉ S)) ∧
    ((∀ (MPl E cPlus cCross : ℝ) (k : Fin 4 → ℝ),
        0 < MPl → 0 < E → euclidNormSq k = E ^ 2 →
        ‖d4GravitonOp k (ttMode cPlus cCross) (1 / MPl) -
            lichnerowiczIsoOp k (ttMode cPlus cCross) (1 / MPl)‖ ≤
          (1 / 180) * (E / MPl) ^ 4 * (E ^ 2 * ‖ttMode cPlus cCross‖) ∧
        ‖d4GravitonOp k (ttMode cPlus cCross) (1 / MPl) -
            continuumGravitonOp k (ttMode cPlus cCross)‖ ≤
          ((1 / 12) * (E / MPl) ^ 2 + (1 / 180) * (E / MPl) ^ 4) *
            (E ^ 2 * ‖ttMode cPlus cCross‖)) ∧
      (∀ (MPl E cPlus cCross : ℝ) (k₁ k₂ : Fin 4 → ℝ),
        0 < MPl → 0 < E → euclidNormSq k₁ = E ^ 2 → euclidNormSq k₂ = E ^ 2 →
        ‖d4GravitonOp k₁ (ttMode cPlus cCross) (1 / MPl) -
            d4GravitonOp k₂ (ttMode cPlus cCross) (1 / MPl)‖ ≤
          (1 / 90) * (E / MPl) ^ 4 * (E ^ 2 * ‖ttMode cPlus cCross‖)) ∧
      (∀ (MPl E cPlus cCross : ℝ),
        0 < MPl → 0 < E → E ≤ 2 * Real.pi * MPl →
        ((1 / Real.pi ^ 4) * (E / MPl) ^ 2) * (E ^ 2 * ‖ttMode cPlus cCross‖) ≤
          ‖z4GravitonOp (E • kDiag) (ttMode cPlus cCross) (1 / MPl) -
            z4GravitonOp (E • kAxis) (ttMode cPlus cCross) (1 / MPl)‖) ∧
      (∀ (MPl E cPlus cCross : ℝ),
        (cPlus ≠ 0 ∨ cCross ≠ 0) → 0 < MPl → 0 < E → E ≤ (9 / 10) * MPl →
        ‖d4GravitonOp (E • kDiag) (ttMode cPlus cCross) (1 / MPl) -
            d4GravitonOp (E • kAxis) (ttMode cPlus cCross) (1 / MPl)‖ <
          ‖z4GravitonOp (E • kDiag) (ttMode cPlus cCross) (1 / MPl) -
            z4GravitonOp (E • kAxis) (ttMode cPlus cCross) (1 / MPl)‖) ∧
      (∀ (MPl E C : ℝ) (c : ℕ → ℝ),
        0 < MPl → 0 ≤ C → 0 ≤ E → E < MPl → (∀ L : ℕ, |c L| ≤ C) →
        Summable (fun m : ℕ => c (m + 2) * (E / MPl) ^ (2 * (m + 2))) ∧
        |eftHigherCurvatureTail c E MPl| ≤ C * (E / MPl) ^ 4 / (1 - (E / MPl) ^ 2) ∧
        (E ≤ MPl / 2 → |eftHigherCurvatureTail c E MPl| ≤ (4 / 3) * C * (E / MPl) ^ 4))) := by
  have hGrav := thm_d4_discrete_graviton_o_h4_isotropy_and_z4_anisotropy_obstruction
  have hFrob := hGrav.1
  have hD4Match := hGrav.2.2.1
  have hD4Iso := hGrav.2.2.2.1
  have hZ4Lo := hGrav.2.2.2.2.2.2.1
  have hD4Beat := hGrav.2.2.2.2.2.2.2
  have hPartA :
      (∀ (L I V E : ℕ) (vs : List ℕ),
        I + 1 = L + V →
        vs.length = V →
        vs.sum = 2 * I + E →
        (∀ v ∈ vs, 3 ≤ v) →
        ehSuperficialDiv 4 L I V = (2 + 2 * L : ℤ) ∧
        (vs.map fun v => v - 2).sum + 2 = 2 * L + E) ∧
      (∀ L E : ℕ,
        ehCouplingMassDim L + (ehCurvatureCountertermDim L : ℤ) = 4 ∧
        ehCanonicalCouplingDim L E + (ehCanonicalOpDim L E : ℤ) = 4) ∧
      StrictMono ehCurvatureCountertermDim ∧
      StrictMono (fun L : ℕ => ehCanonicalOpDim L 2) ∧
      (ehCurvatureCountertermDim 1 = 4 ∧ ehCurvatureCountertermDim 2 = 6 ∧
        ehCanonicalOpDim 1 2 = 6 ∧ ehCanonicalOpDim 2 2 = 8 ∧ ehCouplingMassDim 2 = -2) ∧
      (∀ S : Finset ℕ, ∃ L : ℕ, 1 ≤ L ∧
        ehCurvatureCountertermDim L ∉ S ∧ ehCanonicalOpDim L 2 ∉ S) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro L I V E vs hEuler hLen hInc hVal
      have hVal2 : ∀ v ∈ vs, 2 ≤ v := fun v hv => le_trans (by decide : 2 ≤ 3) (hVal v hv)
      have hSub := list_sum_sub_two hVal2
      rw [hLen, hInc] at hSub
      constructor
      · unfold ehSuperficialDiv
        omega
      · omega
    · intro L E
      unfold ehCouplingMassDim ehCurvatureCountertermDim ehCanonicalCouplingDim ehCanonicalOpDim
      constructor <;> push_cast <;> ring
    · intro L₁ L₂ hLt
      unfold ehCurvatureCountertermDim
      omega
    · intro L₁ L₂ hLt
      dsimp only
      unfold ehCanonicalOpDim
      omega
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      unfold ehCouplingMassDim
      norm_num
    · intro S
      let M : ℕ := S.sup id
      refine ⟨M + 1, by omega, ?_, ?_⟩
      · intro hMem
        have hLe : ehCurvatureCountertermDim (M + 1) ≤ M :=
          Finset.le_sup (f := id) hMem
        unfold ehCurvatureCountertermDim at hLe
        omega
      · intro hMem
        have hLe : ehCanonicalOpDim (M + 1) 2 ≤ M :=
          Finset.le_sup (f := id) hMem
        unfold ehCanonicalOpDim at hLe
        omega
  have hPartB1 : ∀ (MPl E cPlus cCross : ℝ) (k : Fin 4 → ℝ),
      0 < MPl → 0 < E → euclidNormSq k = E ^ 2 →
      ‖d4GravitonOp k (ttMode cPlus cCross) (1 / MPl) -
          lichnerowiczIsoOp k (ttMode cPlus cCross) (1 / MPl)‖ ≤
        (1 / 180) * (E / MPl) ^ 4 * (E ^ 2 * ‖ttMode cPlus cCross‖) ∧
      ‖d4GravitonOp k (ttMode cPlus cCross) (1 / MPl) -
          continuumGravitonOp k (ttMode cPlus cCross)‖ ≤
        ((1 / 12) * (E / MPl) ^ 2 + (1 / 180) * (E / MPl) ^ 4) *
          (E ^ 2 * ‖ttMode cPlus cCross‖) := by
    intro MPl E cPlus cCross k hM hE hNormK
    have haPos : 0 < 1 / MPl := div_pos one_pos hM
    have hM1 := hD4Match k cPlus cCross (1 / MPl) haPos
    rw [← hFrob cPlus cCross, hNormK] at hM1
    have hAlg1 : ((1 / MPl) ^ 4 / 180) * (E ^ 2) ^ 3 * ‖ttMode cPlus cCross‖ =
        (1 / 180) * (E / MPl) ^ 4 * (E ^ 2 * ‖ttMode cPlus cCross‖) := by
      have hMNe : MPl ≠ 0 := ne_of_gt hM
      field_simp [hMNe]
    rw [hAlg1] at hM1
    have hIsoDiff : lichnerowiczIsoOp k (ttMode cPlus cCross) (1 / MPl) -
        continuumGravitonOp k (ttMode cPlus cCross) =
        (-(((1 / MPl) ^ 2 / 12) * (euclidNormSq k) ^ 2)) • ttMode cPlus cCross := by
      unfold lichnerowiczIsoOp continuumGravitonOp
      rw [← sub_smul]
      congr 1
      ring
    have hIsoNorm : ‖lichnerowiczIsoOp k (ttMode cPlus cCross) (1 / MPl) -
        continuumGravitonOp k (ttMode cPlus cCross)‖ =
        (1 / 12) * (E / MPl) ^ 2 * (E ^ 2 * ‖ttMode cPlus cCross‖) := by
      rw [hIsoDiff, norm_smul, Real.norm_eq_abs, abs_neg, hNormK,
        abs_of_nonneg (by positivity)]
      have hMNe : MPl ≠ 0 := ne_of_gt hM
      field_simp [hMNe]
    have hSplit : d4GravitonOp k (ttMode cPlus cCross) (1 / MPl) -
        continuumGravitonOp k (ttMode cPlus cCross) =
        (d4GravitonOp k (ttMode cPlus cCross) (1 / MPl) -
          lichnerowiczIsoOp k (ttMode cPlus cCross) (1 / MPl)) +
        (lichnerowiczIsoOp k (ttMode cPlus cCross) (1 / MPl) -
          continuumGravitonOp k (ttMode cPlus cCross)) := by abel
    have hTri : ‖d4GravitonOp k (ttMode cPlus cCross) (1 / MPl) -
        continuumGravitonOp k (ttMode cPlus cCross)‖ ≤
        ((1 / 12) * (E / MPl) ^ 2 + (1 / 180) * (E / MPl) ^ 4) *
          (E ^ 2 * ‖ttMode cPlus cCross‖) := by
      calc
        ‖d4GravitonOp k (ttMode cPlus cCross) (1 / MPl) -
            continuumGravitonOp k (ttMode cPlus cCross)‖
            ≤ ‖d4GravitonOp k (ttMode cPlus cCross) (1 / MPl) -
                lichnerowiczIsoOp k (ttMode cPlus cCross) (1 / MPl)‖ +
              ‖lichnerowiczIsoOp k (ttMode cPlus cCross) (1 / MPl) -
                continuumGravitonOp k (ttMode cPlus cCross)‖ := by
                rw [hSplit]; exact norm_add_le _ _
        _ ≤ (1 / 180) * (E / MPl) ^ 4 * (E ^ 2 * ‖ttMode cPlus cCross‖) +
            (1 / 12) * (E / MPl) ^ 2 * (E ^ 2 * ‖ttMode cPlus cCross‖) := by
              rw [hIsoNorm]
              linarith
        _ = ((1 / 12) * (E / MPl) ^ 2 + (1 / 180) * (E / MPl) ^ 4) *
              (E ^ 2 * ‖ttMode cPlus cCross‖) := by ring
    exact ⟨hM1, hTri⟩
  have hPartB2 : ∀ (MPl E cPlus cCross : ℝ) (k₁ k₂ : Fin 4 → ℝ),
      0 < MPl → 0 < E → euclidNormSq k₁ = E ^ 2 → euclidNormSq k₂ = E ^ 2 →
      ‖d4GravitonOp k₁ (ttMode cPlus cCross) (1 / MPl) -
          d4GravitonOp k₂ (ttMode cPlus cCross) (1 / MPl)‖ ≤
        (1 / 90) * (E / MPl) ^ 4 * (E ^ 2 * ‖ttMode cPlus cCross‖) := by
    intro MPl E cPlus cCross k₁ k₂ hM hE hN1 hN2
    have haPos : 0 < 1 / MPl := div_pos one_pos hM
    have hIso := hD4Iso k₁ k₂ cPlus cCross (1 / MPl) haPos (hN1.trans hN2.symm)
    rw [← hFrob cPlus cCross, hN1] at hIso
    have hAlg : ((1 / MPl) ^ 4 / 90) * (E ^ 2) ^ 3 * ‖ttMode cPlus cCross‖ =
        (1 / 90) * (E / MPl) ^ 4 * (E ^ 2 * ‖ttMode cPlus cCross‖) := by
      have hMNe : MPl ≠ 0 := ne_of_gt hM
      field_simp [hMNe]
    rwa [hAlg] at hIso
  have hPartB3 : ∀ (MPl E cPlus cCross : ℝ),
      0 < MPl → 0 < E → E ≤ 2 * Real.pi * MPl →
      ((1 / Real.pi ^ 4) * (E / MPl) ^ 2) * (E ^ 2 * ‖ttMode cPlus cCross‖) ≤
        ‖z4GravitonOp (E • kDiag) (ttMode cPlus cCross) (1 / MPl) -
          z4GravitonOp (E • kAxis) (ttMode cPlus cCross) (1 / MPl)‖ := by
    intro MPl E cPlus cCross hM hE hELe
    have haPos : 0 < E / MPl := div_pos hE hM
    have haLe : E / MPl ≤ 2 * Real.pi := (div_le_iff₀ hM).mpr hELe
    have hLo := hZ4Lo cPlus cCross (E / MPl) haPos haLe
    rw [← hFrob cPlus cCross] at hLo
    rw [z4GravitonOp_scale hE hM kDiag, z4GravitonOp_scale hE hM kAxis, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (sq_nonneg E)]
    have hMul := mul_le_mul_of_nonneg_left hLo (sq_nonneg E)
    calc
      ((1 / Real.pi ^ 4) * (E / MPl) ^ 2) * (E ^ 2 * ‖ttMode cPlus cCross‖)
          = E ^ 2 * (((1 / Real.pi ^ 4) * (E / MPl) ^ 2) * ‖ttMode cPlus cCross‖) := by ring
      _ ≤ E ^ 2 * ‖z4GravitonOp kDiag (ttMode cPlus cCross) (E / MPl) -
            z4GravitonOp kAxis (ttMode cPlus cCross) (E / MPl)‖ := hMul
  have hPartB4 : ∀ (MPl E cPlus cCross : ℝ),
      (cPlus ≠ 0 ∨ cCross ≠ 0) → 0 < MPl → 0 < E → E ≤ (9 / 10) * MPl →
      ‖d4GravitonOp (E • kDiag) (ttMode cPlus cCross) (1 / MPl) -
          d4GravitonOp (E • kAxis) (ttMode cPlus cCross) (1 / MPl)‖ <
        ‖z4GravitonOp (E • kDiag) (ttMode cPlus cCross) (1 / MPl) -
          z4GravitonOp (E • kAxis) (ttMode cPlus cCross) (1 / MPl)‖ := by
    intro MPl E cPlus cCross hNe hM hE hELe
    have haPos : 0 < E / MPl := div_pos hE hM
    have haLe : E / MPl ≤ 9 / 10 := (div_le_iff₀ hM).mpr hELe
    have hLt := hD4Beat cPlus cCross (E / MPl) hNe haPos haLe
    rw [d4GravitonOp_scale hE hM kDiag, d4GravitonOp_scale hE hM kAxis,
      z4GravitonOp_scale hE hM kDiag, z4GravitonOp_scale hE hM kAxis,
      ← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg E)]
    exact mul_lt_mul_of_pos_left hLt (sq_pos_of_pos hE)
  have hPartB5 : ∀ (MPl E C : ℝ) (c : ℕ → ℝ),
      0 < MPl → 0 ≤ C → 0 ≤ E → E < MPl → (∀ L : ℕ, |c L| ≤ C) →
      Summable (fun m : ℕ => c (m + 2) * (E / MPl) ^ (2 * (m + 2))) ∧
      |eftHigherCurvatureTail c E MPl| ≤ C * (E / MPl) ^ 4 / (1 - (E / MPl) ^ 2) ∧
      (E ≤ MPl / 2 → |eftHigherCurvatureTail c E MPl| ≤ (4 / 3) * C * (E / MPl) ^ 4) := by
    intro MPl E C c hM hC hE0 hELt hc
    obtain ⟨hSum, hBound⟩ := eft_tail_summable_and_bound hM hE0 hELt hc
    refine ⟨hSum, hBound, ?_⟩
    intro hHalf
    have hRatioLe : E / MPl ≤ 1 / 2 := by
      rw [div_le_iff₀ hM]
      linarith
    have hRatio0 : 0 ≤ E / MPl := div_nonneg hE0 (le_of_lt hM)
    have hSqLe : (E / MPl) ^ 2 ≤ 1 / 4 := by
      have h1 : (E / MPl) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hRatio0 hRatioLe 2
      norm_num at h1
      exact h1
    have hDenGe : (3 / 4 : ℝ) ≤ 1 - (E / MPl) ^ 2 := by linarith
    have hInvLe : (1 - (E / MPl) ^ 2)⁻¹ ≤ 4 / 3 := by
      have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hDenGe
      norm_num at h1
      exact h1
    have hStep : C * (E / MPl) ^ 4 / (1 - (E / MPl) ^ 2) ≤ (4 / 3) * C * (E / MPl) ^ 4 := by
      rw [div_eq_mul_inv]
      have hMul := mul_le_mul_of_nonneg_left hInvLe (by positivity : 0 ≤ C * (E / MPl) ^ 4)
      linarith
    exact le_trans hBound hStep
  exact ⟨hPartA, ⟨hPartB1, hPartB2, hPartB3, hPartB4, hPartB5⟩⟩

end CayleyTransformVonNeumannBicommutantAndEFTGravityCutoff
end Work
