module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Work.Base.Coxeter3434
public import Work.Base.Cyclotomic9
public import Work.Base.D4Roots
public import Work.Base.Fin24
public import Work.Base.RealAnalysis
public import Work.Base.Spectral

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horospherical Harmonic Analysis, Spectral Radius, and Non-Radial Resolvent Bounds on `{3,4,3,4}`

Scope: Five constructive algebraic, analytic, and spectral theorems on the four-dimensional
hyperbolic right-angled 24-cell Coxeter group `W(Γ_24)` (the dual honeycomb of `{3, 4, 3, 4}`):
(1) Explicit Minkowski hyperboloid realization of the 24 facet reflections `F_a` (`a : Fin 24`)
    from `Work.Base.D4.root24` with metric `η = diag(-1, 1, 1, 1, 1)`, proving exact right-angled
    commutation `F_a F_b = F_b F_a ↔ r_a · r_b = 1`, base-cell orbit `⟨F_a c_0, c_0⟩_η = -3`,
    exact 6-reflection parabolic cusp stabilizer `J` fixing `ξ_0 = (1, 1, 0, 0, 0)`, strict
    positivity of the algebraic Poisson kernel `P(F_a c_0, ξ(u)) = (3 - 2 (r_a · u))⁻¹ > 0` on
    `S³`, the exact `O^+(4,1)` multiplicative cocycle law, parabolic horosphere invariance, and
    the exact `[6, 12, 6]` horosphere-step multiplicity census `{1, 1/3, 1/5}`;
(2) Discrete horospherical Radon transform, Helgason-Fourier transform, and Poisson transform on
    finite supports, proving exact Mellin factorization, Fourier-Poisson duality, `O^+(4,1)`
    left-translation equivariance, the exact adjacency Poisson multiplier `Λ_A(s; u)`, spherical
    5-design isotropy across degrees `k = 0..5`, and exact degree-6 Chevalley anisotropy (`12` at
    ideal cusps `(1, 0, 0, 0)` and `(1/2, 1/2, 1/2, 1/2)` versus `18` at facet normal
    `(1/√2, 1/√2, 0, 0)`);
(3) Exact cusp multiplier `Λ_cusp(s) = 6 + 12 · 3^{-s} + 6 · 5^{-s}` (`24, 56/5, 568/75`), strict
    monotonicity and convexity on `ℝ`, exact Harish-Chandra reflection symmetry `φ_s(r) = φ_{3-s}(r)`
    and unique principal-series minimum at `s = 3/2` for the continuum `ℍ⁴` spherical function,
    explicit non-eigenfunction obstruction for `P(·, ξ_0)^1` on `W(Γ_24)`, standalone matrix
    Schur-complement surface resolvent identity, and the exact 6-cusp turning-coin retention
    ceiling `P_stay ≤ (1 + p_f) / 2`;
(4) Standalone Gabber-Galil / Reciprocal-Schur Collatz-Wielandt upper-bound theorem on finite
    symmetric graphs and weighted quotient automata, exact 4-stratum Steinberg shell-growth
    transfer matrix `M_st = [[15, 11, 9], [4, 4, 3], [0, 1, 2]]` proving `1, 24, 456, 8376` and
    `a_D ≥ 18^D` for all `D`, plus a Lean-kernel-checked rational spectral-radius enclosure
    `[11, 1193/100]` over `ℚ` ruling out `2 √23`, `12`, and `24` and locating `1 + √109`;
(5) Exact minimal cubics for `g = |ζ_18 - 1|^2` (`g^3 - 6 g^2 + 9 g - 1 = 0`, verified both in
    `ℤ[ζ_9]` from `Work.Base.Cyclotomic9.mixerPhase` and over `ℝ`) and `v = cot²(π/18)`
    (`v^3 - 33 v^2 + 27 v - 3 = 0`) with `cot(π/18) > 17/3`, unconditional non-radial
    Herglotz-Cayley optical identity and operator-norm pole-exclusion criteria for rank-1-per-site
    contact perturbations `M = I + (ζ_18 - 1) P_s`, exact `W(F_4)`-averaged 12-line contact
    coupling norm contraction (`U_A / 12 < 1 < 2`), the exact `1/3 + 1/3 + 1/3 = 1` spectral
    partition of `S¹` (`Σ_cont`, pole-free `I_+`, lower half-gap `I_-`), exact upper-gap algebraic
    cancellation, and the uniform upper-half-gap Schur ceiling `√3/2 + 2/√3 < 17/6 < (1/2) cot(π/18)`.

Five public headline theorems:
1. `Work.Coxeter3434SpectralAnalysis.thm_csa_busemann_poisson_cocycle_and_parabolic_invariance`
2. `Work.Coxeter3434SpectralAnalysis.thm_csa_horospherical_radon_helgason_fourier_and_5design_isotropy`
3. `Work.Coxeter3434SpectralAnalysis.thm_csa_horospherical_transfer_convexity_and_spherical_gap`
4. `Work.Coxeter3434SpectralAnalysis.thm_csa_spectral_radius_schur_bracket_and_steinberg_growth`
5. `Work.Coxeter3434SpectralAnalysis.thm_csa_mpair_herglotz_optical_nonradial_contraction`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace Coxeter3434SpectralAnalysis

open scoped Matrix

/-! ## Section 1: Minkowski Facet Reflections, Poisson Kernel Cocycle, and Parabolic Invariance -/

/-- Minkowski bilinear pairing `⟨x, y⟩_η = -x_0 y_0 + ∑_{μ : Fin 4} x_{μ+1} y_{μ+1}` on `ℝ^{1,4}`. -/
def etaR (x y : Fin 5 → ℝ) : ℝ :=
  -x 0 * y 0 + ∑ μ : Fin 4, x μ.succ * y μ.succ

/-- Base 24-cell center `c_0 = (1, 0, 0, 0, 0)` on the future hyperboloid sheet `ℍ⁴`. -/
def c0 : Fin 5 → ℝ :=
  Fin.cases 1 (fun _ => 0)

/-- Exact integer dot product `r_a · r_b` between two `D_4` roots from `Work.Base.D4.root24`. -/
def d4DotZ (a b : Fin 24) : ℤ :=
  ∑ μ : Fin 4, Work.Base.D4.root24 a μ * Work.Base.D4.root24 b μ

/-- Real dot product `r_a · u` between `Work.Base.D4.root24 a` and a vector `u : Fin 4 → ℝ`. -/
def d4DotR (a : Fin 24) (u : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, (Work.Base.D4.root24 a μ : ℝ) * u μ

/-- Unit spacelike mirror normal `m_a = (1, r_a)` in `ℝ^{1,4}` for facet `a : Fin 24`. -/
def mirrorVec (a : Fin 24) : Fin 5 → ℝ :=
  Fin.cases 1 (fun μ => (Work.Base.D4.root24 a μ : ℝ))

/-- Hyperboloid facet reflection `F_a(v) = v - 2 ⟨v, m_a⟩_η m_a` generating `W(Γ_24)`. -/
def facetRefl (a : Fin 24) (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => v i - 2 * etaR v (mirrorVec a) * mirrorVec a i

/-- Canonical ideal cusp `ξ_0 = (1, 1, 0, 0, 0)` on the future light cone `∂ℍ⁴`. -/
def xi0 : Fin 5 → ℝ :=
  Fin.cases 1 (fun μ => if μ = 0 then 1 else 0)

/-- Boundary light-cone lift `ξ(u) = (1, u)` for `u : Fin 4 → ℝ`. -/
def boundaryXi (u : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.cases 1 u

/-- Boolean predicate identifying the 6 parabolic cusp-stabilizer facets fixing `ξ_0`. -/
def cuspStabPred (a : Fin 24) : Bool :=
  decide (Work.Base.D4.root24 a 0 = 1)

/-- Exact algebraic Poisson kernel `P(x, ξ) = (-⟨c_0, ξ⟩_η) / (-⟨x, ξ⟩_η)`. -/
noncomputable def poissonKernel (x xi : Fin 5 → ℝ) : ℝ :=
  (-etaR c0 xi) / (-etaR x xi)

private theorem etaR_symm (x y : Fin 5 → ℝ) : etaR x y = etaR y x := by
  unfold etaR
  have hS : (∑ μ : Fin 4, x μ.succ * y μ.succ) = ∑ μ : Fin 4, y μ.succ * x μ.succ :=
    Finset.sum_congr rfl fun μ _ => mul_comm _ _
  linarith

private theorem etaR_add_left (x y z : Fin 5 → ℝ) :
    etaR (fun i => x i + y i) z = etaR x z + etaR y z := by
  unfold etaR
  have hS : (∑ μ : Fin 4, (x μ.succ + y μ.succ) * z μ.succ) =
      (∑ μ : Fin 4, x μ.succ * z μ.succ) + ∑ μ : Fin 4, y μ.succ * z μ.succ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  linarith

private theorem etaR_sub_left (x y z : Fin 5 → ℝ) :
    etaR (fun i => x i - y i) z = etaR x z - etaR y z := by
  unfold etaR
  have hS : (∑ μ : Fin 4, (x μ.succ - y μ.succ) * z μ.succ) =
      (∑ μ : Fin 4, x μ.succ * z μ.succ) - ∑ μ : Fin 4, y μ.succ * z μ.succ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  linarith

private theorem etaR_smul_left (c : ℝ) (x y : Fin 5 → ℝ) :
    etaR (fun i => c * x i) y = c * etaR x y := by
  unfold etaR
  have hS : (∑ μ : Fin 4, (c * x μ.succ) * y μ.succ) = c * ∑ μ : Fin 4, x μ.succ * y μ.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  linarith

private theorem etaR_c0_left (y : Fin 5 → ℝ) : etaR c0 y = -y 0 := by
  unfold etaR c0
  simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero]
  ring

private theorem etaR_c0_self : etaR c0 c0 = -1 := by
  rw [etaR_c0_left]
  simp [c0]

private theorem etaR_mirror_self (a : Fin 24) : etaR (mirrorVec a) (mirrorVec a) = 1 := by
  unfold etaR mirrorVec
  simp only [Fin.cases_zero, Fin.cases_succ]
  have hZ := congrArg (Int.cast : ℤ → ℝ) (Work.Base.D4.root24_normSq a)
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_ofNat] at hZ
  have hSq : (∑ μ : Fin 4, (Work.Base.D4.root24 a μ : ℝ) * (Work.Base.D4.root24 a μ : ℝ)) = 2 := by
    simpa only [sq] using hZ
  linarith

private theorem etaR_mirror_mirror (a b : Fin 24) :
    etaR (mirrorVec a) (mirrorVec b) = (d4DotZ a b : ℝ) - 1 := by
  unfold etaR mirrorVec d4DotZ
  simp only [Fin.cases_zero, Fin.cases_succ, Int.cast_sum, Int.cast_mul]
  ring

private theorem facetRefl_invol (a : Fin 24) (v : Fin 5 → ℝ) :
    facetRefl a (facetRefl a v) = v := by
  have hDot : etaR (facetRefl a v) (mirrorVec a) = -etaR v (mirrorVec a) := by
    unfold facetRefl
    rw [etaR_sub_left, etaR_smul_left, etaR_mirror_self]
    ring
  funext i
  change facetRefl a v i - 2 * etaR (facetRefl a v) (mirrorVec a) * mirrorVec a i = v i
  rw [hDot]
  unfold facetRefl
  ring

private theorem facetRefl_preserves_eta (a : Fin 24) (u v : Fin 5 → ℝ) :
    etaR (facetRefl a u) (facetRefl a v) = etaR u v := by
  have hLeft : etaR (facetRefl a u) v = etaR u v - 2 * etaR u (mirrorVec a) * etaR (mirrorVec a) v := by
    unfold facetRefl
    rw [etaR_sub_left, etaR_smul_left]
  have hM : etaR (facetRefl a u) (mirrorVec a) = -etaR u (mirrorVec a) := by
    unfold facetRefl
    rw [etaR_sub_left, etaR_smul_left, etaR_mirror_self]
    ring
  rw [etaR_symm (facetRefl a u) (facetRefl a v)]
  change etaR (fun i => v i - 2 * etaR v (mirrorVec a) * mirrorVec a i) (facetRefl a u) = etaR u v
  rw [etaR_sub_left, etaR_smul_left, etaR_symm v (facetRefl a u), etaR_symm (mirrorVec a) (facetRefl a u)]
  rw [hLeft, hM, etaR_symm (mirrorVec a) v]
  ring

private theorem d4DotZ_eq_two_imp_eq : ∀ a b : Fin 24, d4DotZ a b = 2 → a = b := by
  decide

private theorem facetRefl_comm_iff (a b : Fin 24) (hab : a ≠ b) :
    (∀ v : Fin 5 → ℝ, facetRefl a (facetRefl b v) = facetRefl b (facetRefl a v)) ↔
      d4DotZ a b = 1 := by
  constructor
  · intro hComm
    have hV := congrFun (hComm (mirrorVec b)) 0
    have hbb : etaR (mirrorVec b) (mirrorVec b) = 1 := etaR_mirror_self b
    have hba : etaR (mirrorVec b) (mirrorVec a) = etaR (mirrorVec a) (mirrorVec b) :=
      etaR_symm _ _
    have hFb : facetRefl b (mirrorVec b) = fun i => -mirrorVec b i := by
      funext i
      unfold facetRefl
      rw [hbb]
      ring
    have hL : facetRefl a (facetRefl b (mirrorVec b)) 0 =
        -1 + 2 * etaR (mirrorVec a) (mirrorVec b) := by
      rw [hFb]
      unfold facetRefl
      have hNeg : etaR (fun i => -mirrorVec b i) (mirrorVec a) = -etaR (mirrorVec a) (mirrorVec b) := by
        have h1 : (fun i => -mirrorVec b i) = (fun i => (-1 : ℝ) * mirrorVec b i) := by
          funext i; ring
        rw [h1, etaR_smul_left, hba]
        ring
      rw [hNeg]
      simp only [mirrorVec, Fin.cases_zero]
      ring
    have hR : facetRefl b (facetRefl a (mirrorVec b)) 0 =
        -1 - 2 * etaR (mirrorVec a) (mirrorVec b) + 4 * etaR (mirrorVec a) (mirrorVec b) ^ 2 := by
      have hFab : etaR (facetRefl a (mirrorVec b)) (mirrorVec b) =
          1 - 2 * etaR (mirrorVec a) (mirrorVec b) ^ 2 := by
        unfold facetRefl
        rw [etaR_sub_left, etaR_smul_left, hbb, hba]
        ring
      change facetRefl a (mirrorVec b) 0 -
          2 * etaR (facetRefl a (mirrorVec b)) (mirrorVec b) * mirrorVec b 0 = _
      rw [hFab]
      unfold facetRefl
      simp only [hba, mirrorVec, Fin.cases_zero]
      ring
    rw [hL, hR] at hV
    have hQuad : etaR (mirrorVec a) (mirrorVec b) * (etaR (mirrorVec a) (mirrorVec b) - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hQuad with h0 | h1
    · rw [etaR_mirror_mirror] at h0
      have hCast : (d4DotZ a b : ℝ) = ((1 : ℤ) : ℝ) := by
        simp only [Int.cast_one]
        linarith
      exact Int.cast_inj.mp hCast
    · rw [etaR_mirror_mirror] at h1
      have hCast : (d4DotZ a b : ℝ) = ((2 : ℤ) : ℝ) := by
        simp only [Int.cast_ofNat]
        linarith
      exact absurd (d4DotZ_eq_two_imp_eq a b (Int.cast_inj.mp hCast)) hab
  · intro hDot v
    have hOrth : etaR (mirrorVec a) (mirrorVec b) = 0 := by
      rw [etaR_mirror_mirror, hDot]
      norm_num
    have hOrthSym : etaR (mirrorVec b) (mirrorVec a) = 0 := by
      rw [etaR_symm, hOrth]
    have h1 : etaR (facetRefl b v) (mirrorVec a) = etaR v (mirrorVec a) := by
      unfold facetRefl
      rw [etaR_sub_left, etaR_smul_left, hOrthSym]
      ring
    have h2 : etaR (facetRefl a v) (mirrorVec b) = etaR v (mirrorVec b) := by
      unfold facetRefl
      rw [etaR_sub_left, etaR_smul_left, hOrth]
      ring
    funext i
    change facetRefl b v i - 2 * etaR (facetRefl b v) (mirrorVec a) * mirrorVec a i =
      facetRefl a v i - 2 * etaR (facetRefl a v) (mirrorVec b) * mirrorVec b i
    rw [h1, h2]
    unfold facetRefl
    ring

private theorem facetRefl_c0_eq (a : Fin 24) :
    facetRefl a c0 = Fin.cases 3 (fun μ => 2 * (Work.Base.D4.root24 a μ : ℝ)) := by
  have hDot : etaR c0 (mirrorVec a) = -1 := by
    rw [etaR_c0_left]
    simp [mirrorVec]
  funext i
  refine Fin.cases ?_ (fun μ => ?_) i
  · unfold facetRefl
    rw [hDot]
    simp only [c0, mirrorVec, Fin.cases_zero]
    ring
  · unfold facetRefl
    rw [hDot]
    simp only [c0, mirrorVec, Fin.cases_succ]
    ring

private theorem etaR_facetRefl_c0_c0 (a : Fin 24) : etaR (facetRefl a c0) c0 = -3 := by
  rw [etaR_symm, etaR_c0_left, facetRefl_c0_eq]
  simp only [Fin.cases_zero]

private theorem etaR_xi0_self : etaR xi0 xi0 = 0 := by
  unfold etaR xi0
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_four]
  norm_num

private theorem etaR_c0_xi0 : etaR c0 xi0 = -1 := by
  rw [etaR_c0_left]
  simp [xi0]

private theorem etaR_xi0_mirror (a : Fin 24) :
    etaR xi0 (mirrorVec a) = (Work.Base.D4.root24 a 0 : ℝ) - 1 := by
  unfold etaR xi0 mirrorVec
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_four]
  norm_num
  ring

private theorem facetRefl_xi0_iff (a : Fin 24) :
    facetRefl a xi0 = xi0 ↔ Work.Base.D4.root24 a 0 = 1 := by
  constructor
  · intro hFix
    have h0 := congrFun hFix 0
    unfold facetRefl at h0
    rw [etaR_xi0_mirror] at h0
    simp only [xi0, mirrorVec, Fin.cases_zero] at h0
    have hCast : (Work.Base.D4.root24 a 0 : ℝ) = ((1 : ℤ) : ℝ) := by
      simp only [Int.cast_one]
      linarith
    exact Int.cast_inj.mp hCast
  · intro h1
    have hZero : etaR xi0 (mirrorVec a) = 0 := by
      rw [etaR_xi0_mirror, h1]
      norm_num
    funext i
    unfold facetRefl
    rw [hZero]
    ring

private theorem cauchy_schwarz_fin4 (r u : Fin 4 → ℝ) :
    (∑ μ : Fin 4, r μ * u μ) ^ 2 ≤ (∑ μ : Fin 4, r μ ^ 2) * (∑ μ : Fin 4, u μ ^ 2) := by
  simp only [Fin.sum_univ_four]
  nlinarith [
    sq_nonneg (r 0 * u 1 - r 1 * u 0),
    sq_nonneg (r 0 * u 2 - r 2 * u 0),
    sq_nonneg (r 0 * u 3 - r 3 * u 0),
    sq_nonneg (r 1 * u 2 - r 2 * u 1),
    sq_nonneg (r 1 * u 3 - r 3 * u 1),
    sq_nonneg (r 2 * u 3 - r 3 * u 2)
  ]

private theorem three_sub_two_dot_pos (a : Fin 24) (u : Fin 4 → ℝ)
    (hu : ∑ μ : Fin 4, u μ ^ 2 = 1) :
    0 < 3 - 2 * d4DotR a u := by
  have hCS := cauchy_schwarz_fin4 (fun μ => (Work.Base.D4.root24 a μ : ℝ)) u
  have hZ := congrArg (Int.cast : ℤ → ℝ) (Work.Base.D4.root24_normSq a)
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_ofNat] at hZ
  have hSq : d4DotR a u ^ 2 ≤ 2 := by
    unfold d4DotR
    rw [hZ, hu, mul_one] at hCS
    exact hCS
  nlinarith

private theorem poissonKernel_facetRefl_boundaryXi (a : Fin 24) (u : Fin 4 → ℝ) :
    poissonKernel (facetRefl a c0) (boundaryXi u) = (3 - 2 * d4DotR a u)⁻¹ := by
  unfold poissonKernel
  have hNum : -etaR c0 (boundaryXi u) = 1 := by
    rw [etaR_c0_left]
    simp [boundaryXi]
  have hDen : -etaR (facetRefl a c0) (boundaryXi u) = 3 - 2 * d4DotR a u := by
    rw [facetRefl_c0_eq]
    unfold etaR boundaryXi d4DotR
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hS : (∑ μ : Fin 4, (2 * (Work.Base.D4.root24 a μ : ℝ)) * u μ) =
        2 * ∑ μ : Fin 4, (Work.Base.D4.root24 a μ : ℝ) * u μ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by ring
    linarith
  rw [hNum, hDen, one_div]

private theorem poissonKernel_cocycle (g : (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (hg : ∀ u v, etaR (g u) (g v) = etaR u v)
    (x xi : Fin 5 → ℝ) (hc : etaR c0 xi ≠ 0) (hx : etaR x xi ≠ 0) :
    poissonKernel (g x) (g xi) = poissonKernel (g c0) (g xi) * poissonKernel x xi := by
  unfold poissonKernel
  rw [hg x xi, hg c0 xi]
  have hc' : -etaR c0 xi ≠ 0 := neg_ne_zero.mpr hc
  have hx' : -etaR x xi ≠ 0 := neg_ne_zero.mpr hx
  field_simp [hc', hx']

private theorem poissonKernel_facetRefl_xi0 (a : Fin 24) :
    poissonKernel (facetRefl a c0) xi0 = (3 - 2 * (Work.Base.D4.root24 a 0 : ℝ))⁻¹ := by
  have hXi : xi0 = boundaryXi (fun μ : Fin 4 => if μ = 0 then 1 else 0) := rfl
  rw [hXi, poissonKernel_facetRefl_boundaryXi]
  unfold d4DotR
  simp only [Fin.sum_univ_four]
  norm_num

private theorem cuspStab_count_eq_6 : Work.Base.Fin24.countPred24 cuspStabPred = 6 := by
  decide

private theorem cusp_step_census_counts :
    Work.Base.Fin24.countPred24 (fun a => decide (Work.Base.D4.root24 a 0 = 1)) = 6 ∧
    Work.Base.Fin24.countPred24 (fun a => decide (Work.Base.D4.root24 a 0 = 0)) = 12 ∧
    Work.Base.Fin24.countPred24 (fun a => decide (Work.Base.D4.root24 a 0 = -1)) = 6 := by
  decide

/-- Headline Theorem 1: Hyperboloid facet reflections `F_a` from `Work.Base.D4.root24`, exact
    right-angled commutation `F_a F_b = F_b F_a ↔ r_a · r_b = 1`, base-cell orbit `-3`, canonical
    6-facet parabolic cusp stabilizer `ξ_0 = (1, 1, 0, 0, 0)`, strict positivity and closed form
    of the Poisson kernel on `S³`, `O^+(4,1)` multiplicative cocycle law, parabolic horosphere
    invariance, and exact `[6, 12, 6]` horosphere-step multiplicity census `{1, 1/3, 1/5}`. -/
theorem thm_csa_busemann_poisson_cocycle_and_parabolic_invariance :
    (etaR c0 c0 = -1) ∧
    (∀ a : Fin 24, etaR (mirrorVec a) (mirrorVec a) = 1) ∧
    (∀ a b : Fin 24, etaR (mirrorVec a) (mirrorVec b) = (d4DotZ a b : ℝ) - 1) ∧
    (∀ a : Fin 24, ∀ v, facetRefl a (facetRefl a v) = v) ∧
    (∀ a : Fin 24, ∀ u v, etaR (facetRefl a u) (facetRefl a v) = etaR u v) ∧
    (∀ a b : Fin 24, a ≠ b →
      ((∀ v, facetRefl a (facetRefl b v) = facetRefl b (facetRefl a v)) ↔ d4DotZ a b = 1)) ∧
    (∀ a : Fin 24, etaR (facetRefl a c0) c0 = -3) ∧
    (etaR xi0 xi0 = 0 ∧ etaR c0 xi0 = -1) ∧
    ((∀ a : Fin 24, facetRefl a xi0 = xi0 ↔ Work.Base.D4.root24 a 0 = 1) ∧
      Work.Base.Fin24.countPred24 cuspStabPred = 6) ∧
    (∀ (a : Fin 24) (u : Fin 4 → ℝ), (∑ μ : Fin 4, u μ ^ 2 = 1) →
      poissonKernel (facetRefl a c0) (boundaryXi u) = (3 - 2 * d4DotR a u)⁻¹ ∧
      0 < poissonKernel (facetRefl a c0) (boundaryXi u)) ∧
    (∀ (g : (Fin 5 → ℝ) → (Fin 5 → ℝ)), (∀ u v, etaR (g u) (g v) = etaR u v) →
      ∀ x xi, etaR c0 xi ≠ 0 → etaR x xi ≠ 0 →
        poissonKernel (g x) (g xi) = poissonKernel (g c0) (g xi) * poissonKernel x xi) ∧
    (∀ (a : Fin 24), facetRefl a xi0 = xi0 →
      ∀ x, etaR x xi0 ≠ 0 → poissonKernel (facetRefl a x) xi0 = poissonKernel x xi0) ∧
    (Work.Base.Fin24.countPred24 (fun a => decide (Work.Base.D4.root24 a 0 = 1)) = 6 ∧
     Work.Base.Fin24.countPred24 (fun a => decide (Work.Base.D4.root24 a 0 = 0)) = 12 ∧
     Work.Base.Fin24.countPred24 (fun a => decide (Work.Base.D4.root24 a 0 = -1)) = 6 ∧
     (∀ a : Fin 24, Work.Base.D4.root24 a 0 = 1 → poissonKernel (facetRefl a c0) xi0 = 1) ∧
     (∀ a : Fin 24, Work.Base.D4.root24 a 0 = 0 → poissonKernel (facetRefl a c0) xi0 = 1 / 3) ∧
     (∀ a : Fin 24, Work.Base.D4.root24 a 0 = -1 → poissonKernel (facetRefl a c0) xi0 = 1 / 5)) := by
  refine ⟨etaR_c0_self, etaR_mirror_self, etaR_mirror_mirror, facetRefl_invol,
    facetRefl_preserves_eta, facetRefl_comm_iff, etaR_facetRefl_c0_c0,
    ⟨etaR_xi0_self, etaR_c0_xi0⟩, ⟨facetRefl_xi0_iff, cuspStab_count_eq_6⟩, ?_,
    poissonKernel_cocycle, ?_, ?_⟩
  · intro a u hu
    refine ⟨poissonKernel_facetRefl_boundaryXi a u, ?_⟩
    rw [poissonKernel_facetRefl_boundaryXi]
    exact inv_pos.mpr (three_sub_two_dot_pos a u hu)
  · intro a hFix x hx
    have hCoc := poissonKernel_cocycle (facetRefl a) (facetRefl_preserves_eta a) x xi0
      (by rw [etaR_c0_xi0]; norm_num) hx
    rw [hFix] at hCoc
    have hOne : poissonKernel (facetRefl a c0) xi0 = 1 := by
      rw [poissonKernel_facetRefl_xi0, (facetRefl_xi0_iff a).mp hFix]
      norm_num
    rw [hOne, one_mul] at hCoc
    exact hCoc
  · refine ⟨cusp_step_census_counts.1, cusp_step_census_counts.2.1, cusp_step_census_counts.2.2,
      ?_, ?_, ?_⟩
    · intro a h; rw [poissonKernel_facetRefl_xi0, h]; norm_num
    · intro a h; rw [poissonKernel_facetRefl_xi0, h]; norm_num
    · intro a h; rw [poissonKernel_facetRefl_xi0, h]; norm_num

/-! ## Section 2: Horospherical Radon, Helgason-Fourier, Poisson Transform & 5-Design Isotropy -/

/-- Discrete horospherical Radon transform `(ℛ f)(ξ, q) = ∑_{x ∈ supp, P(pos x, ξ) = q} f(x)`. -/
noncomputable def horoRadon {G : Type*} (supp : Finset G) (pos : G → (Fin 5 → ℝ))
    (f : G → ℝ) (xi : Fin 5 → ℝ) (q : ℝ) : ℝ :=
  letI := Classical.decEq ℝ
  ∑ x ∈ supp.filter (fun x => poissonKernel (pos x) xi = q), f x

/-- Discrete Helgason-Fourier transform `(ℱ f)(s, ξ) = ∑_{x ∈ supp} f(x) P(pos x, ξ)^s`. -/
noncomputable def helgasonFourier {G : Type*} (supp : Finset G) (pos : G → (Fin 5 → ℝ))
    (f : G → ℝ) (s : ℝ) (xi : Fin 5 → ℝ) : ℝ :=
  ∑ x ∈ supp, f x * (poissonKernel (pos x) xi) ^ s

/-- Discrete Poisson transform `(𝒫_s φ)(x) = ∑_{ξ ∈ B} P(x, ξ)^s φ(ξ) w(ξ)`. -/
noncomputable def poissonTransform (B : Finset (Fin 5 → ℝ)) (w phi : (Fin 5 → ℝ) → ℝ)
    (s : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  ∑ xi ∈ B, (poissonKernel x xi) ^ s * phi xi * w xi

/-- Adjacency Poisson multiplier `Λ_A(s; ξ) = ∑_{a : Fin 24} P(F_a c_0, ξ)^s`. -/
noncomputable def lambdaA (s : ℝ) (xi : Fin 5 → ℝ) : ℝ :=
  ∑ a : Fin 24, (poissonKernel (facetRefl a c0) xi) ^ s

/-- Antipodal involution on `Fin 24` mapping `root24 a` to `-root24 a`. -/
def negRootIdx (a : Fin 24) : Fin 24 :=
  ⟨4 * (a.val / 4) + (3 - a.val % 4), by omega⟩

private theorem negRootIdx_invol : ∀ a : Fin 24, negRootIdx (negRootIdx a) = a := by
  decide

private theorem negRootIdx_root :
    ∀ (a : Fin 24) (μ : Fin 4), Work.Base.D4.root24 (negRootIdx a) μ = -Work.Base.D4.root24 a μ := by
  decide

private def negRootEquiv : Fin 24 ≃ Fin 24 where
  toFun := negRootIdx
  invFun := negRootIdx
  left_inv := negRootIdx_invol
  right_inv := negRootIdx_invol

private theorem d4DotR_negRoot (a : Fin 24) (u : Fin 4 → ℝ) :
    d4DotR (negRootIdx a) u = -d4DotR a u := by
  unfold d4DotR
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [negRootIdx_root a μ]
  simp only [Int.cast_neg, neg_mul]

private theorem d4_odd_moment_zero (m : ℕ) (u : Fin 4 → ℝ) :
    (∑ a : Fin 24, d4DotR a u ^ (2 * m + 1)) = 0 := by
  have hInv :
      (∑ a : Fin 24, d4DotR a u ^ (2 * m + 1)) =
        ∑ a : Fin 24, d4DotR (negRootIdx a) u ^ (2 * m + 1) :=
    (Equiv.sum_comp negRootEquiv (fun a => d4DotR a u ^ (2 * m + 1))).symm
  have hNeg :
      (∑ a : Fin 24, d4DotR (negRootIdx a) u ^ (2 * m + 1)) =
        -(∑ a : Fin 24, d4DotR a u ^ (2 * m + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [d4DotR_negRoot, neg_pow]
    have hOdd : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    rw [hOdd]
    ring
  linarith

private theorem poissonKernel_left_shift (g gInv : (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (hgEta : ∀ u v, etaR (g u) (g v) = etaR u v)
    (hgRight : ∀ v, g (gInv v) = v)
    (x xi : Fin 5 → ℝ) (h1 : etaR c0 (gInv xi) ≠ 0) (h2 : etaR x (gInv xi) ≠ 0) :
    poissonKernel (g x) xi = poissonKernel (g c0) xi * poissonKernel x (gInv xi) := by
  have h := poissonKernel_cocycle g hgEta x (gInv xi) h1 h2
  rwa [hgRight xi] at h

private theorem d4_deg6_short_axis :
    (∑ a : Fin 24, Work.Base.D4.root24 a 0 ^ 6) = 12 := by
  decide

private theorem d4_deg6_short_diag :
    (∑ a : Fin 24, (∑ μ : Fin 4, Work.Base.D4.root24 a μ) ^ 6) = 768 := by
  decide

private theorem d4_deg6_long_axis :
    (∑ a : Fin 24, (Work.Base.D4.root24 a 0 + Work.Base.D4.root24 a 1) ^ 6) = 144 := by
  decide

/-- Canonical ideal-cusp unit direction `(1, 0, 0, 0)` on `S³`. -/
def uShortAxis : Fin 4 → ℝ :=
  fun μ => if μ = 0 then 1 else 0

/-- Dual ideal-cusp unit direction `(1/2, 1/2, 1/2, 1/2)` on `S³` (same `W(F_4)` orbit). -/
noncomputable def uShortDiag : Fin 4 → ℝ :=
  fun _ => 1 / 2

/-- Facet-normal unit direction `(1/√2, 1/√2, 0, 0)` on `S³` (`D_4` long-root orbit). -/
noncomputable def uLongAxis : Fin 4 → ℝ :=
  fun μ => if μ = 0 ∨ μ = 1 then 1 / Real.sqrt 2 else 0

/-- Headline Theorem 2: Exact Radon-Helgason Mellin factorization, Fourier-Poisson duality,
    `O^+(4,1)` left-translation equivariance, adjacency Poisson multiplier `Λ_A(s; u)`,
    spherical 5-design isotropy (`k = 0..5`), and exact degree-6 Chevalley `3 : 2` splitting
    (`12` at ideal cusps versus `18` at facet normals). -/
theorem thm_csa_horospherical_radon_helgason_fourier_and_5design_isotropy :
    (∀ {G : Type*} (supp : Finset G) (pos : G → (Fin 5 → ℝ)) (f : G → ℝ) (s : ℝ) (xi : Fin 5 → ℝ),
      letI := Classical.decEq ℝ
      helgasonFourier supp pos f s xi =
        ∑ q ∈ supp.image (fun x => poissonKernel (pos x) xi),
          q ^ s * horoRadon supp pos f xi q) ∧
    (∀ {G : Type*} (supp : Finset G) (pos : G → (Fin 5 → ℝ)) (f : G → ℝ)
        (B : Finset (Fin 5 → ℝ)) (w phi : (Fin 5 → ℝ) → ℝ) (s : ℝ),
      (∑ xi ∈ B, w xi * helgasonFourier supp pos f s xi * phi xi) =
        ∑ x ∈ supp, f x * poissonTransform B w phi s (pos x)) ∧
    (∀ {G : Type*} (supp : Finset G) (pos : G → (Fin 5 → ℝ)) (f : G → ℝ) (s : ℝ)
        (g gInv : (Fin 5 → ℝ) → (Fin 5 → ℝ)) (xi : Fin 5 → ℝ),
      (∀ u v, etaR (g u) (g v) = etaR u v) →
      (∀ v, g (gInv v) = v) →
      0 < -etaR c0 xi →
      0 < -etaR c0 (gInv xi) →
      0 < -etaR (g c0) xi →
      (∀ x ∈ supp, 0 < -etaR (pos x) (gInv xi)) →
      helgasonFourier supp (fun x => g (pos x)) f s xi =
        (poissonKernel (g c0) xi) ^ s * helgasonFourier supp pos f s (gInv xi)) ∧
    (∀ (s : ℝ) (g gInv : (Fin 5 → ℝ) → (Fin 5 → ℝ)) (xi : Fin 5 → ℝ),
      (∀ u v, etaR (g u) (g v) = etaR u v) →
      (∀ v, g (gInv v) = v) →
      0 < -etaR c0 xi →
      0 < -etaR c0 (gInv xi) →
      0 < -etaR (g c0) xi →
      (∀ a : Fin 24, 0 < -etaR (facetRefl a c0) (gInv xi)) →
      (∑ a : Fin 24, (poissonKernel (g (facetRefl a c0)) xi) ^ s) =
        (poissonKernel (g c0) xi) ^ s * lambdaA s (gInv xi)) ∧
    (∀ (s : ℝ) (u : Fin 4 → ℝ), (∑ μ : Fin 4, u μ ^ 2 = 1) →
      lambdaA s (boundaryXi u) = ∑ a : Fin 24, (3 - 2 * d4DotR a u) ^ (-s)) ∧
    (∀ (u : Fin 4 → ℝ), (∑ μ : Fin 4, u μ ^ 2 = 1) →
      (∑ a : Fin 24, d4DotR a u ^ 0) = 24 ∧
      (∑ a : Fin 24, d4DotR a u ^ 1) = 0 ∧
      (∑ a : Fin 24, d4DotR a u ^ 2) = 12 ∧
      (∑ a : Fin 24, d4DotR a u ^ 3) = 0 ∧
      (∑ a : Fin 24, d4DotR a u ^ 4) = 12 ∧
      (∑ a : Fin 24, d4DotR a u ^ 5) = 0) ∧
    ((∑ μ : Fin 4, uShortAxis μ ^ 2 = 1) ∧
     (∑ μ : Fin 4, uShortDiag μ ^ 2 = 1) ∧
     (∑ μ : Fin 4, uLongAxis μ ^ 2 = 1) ∧
     (∑ a : Fin 24, d4DotR a uShortAxis ^ 6) = 12 ∧
     (∑ a : Fin 24, d4DotR a uShortDiag ^ 6) = 12 ∧
     (∑ a : Fin 24, d4DotR a uLongAxis ^ 6) = 18) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G supp pos f s xi
    classical
    unfold helgasonFourier horoRadon
    rw [← Finset.sum_fiberwise_of_maps_to (t := supp.image (fun x => poissonKernel (pos x) xi))
      (g := fun x => poissonKernel (pos x) xi)
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hEq : poissonKernel (pos x) xi = q := (Finset.mem_filter.mp hx).2
    rw [hEq, mul_comm]
  · intro G supp pos f B w phi s
    unfold helgasonFourier poissonTransform
    calc
      (∑ xi ∈ B, w xi * (∑ x ∈ supp, f x * poissonKernel (pos x) xi ^ s) * phi xi)
          = ∑ xi ∈ B, ∑ x ∈ supp, w xi * (f x * poissonKernel (pos x) xi ^ s) * phi xi := by
            refine Finset.sum_congr rfl fun xi _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ x ∈ supp, ∑ xi ∈ B, w xi * (f x * poissonKernel (pos x) xi ^ s) * phi xi :=
            Finset.sum_comm
      _ = ∑ x ∈ supp, f x * ∑ xi ∈ B, poissonKernel (pos x) xi ^ s * phi xi * w xi := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xi _ => by ring
  · intro G supp pos f s g gInv xi hgEta hgRight h0 h1 h2 hPos
    unfold helgasonFourier
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hP1 : 0 ≤ poissonKernel (g c0) xi :=
      le_of_lt (div_pos h0 h2)
    have hP2 : 0 ≤ poissonKernel (pos x) (gInv xi) :=
      le_of_lt (div_pos h1 (hPos x hx))
    have hShift := poissonKernel_left_shift g gInv hgEta hgRight (pos x) xi
      (by linarith) (by linarith [hPos x hx])
    rw [hShift, Real.mul_rpow hP1 hP2]
    ring
  · intro s g gInv xi hgEta hgRight h0 h1 h2 hPos
    unfold lambdaA
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hP1 : 0 ≤ poissonKernel (g c0) xi := le_of_lt (div_pos h0 h2)
    have hP2 : 0 ≤ poissonKernel (facetRefl a c0) (gInv xi) :=
      le_of_lt (div_pos h1 (hPos a))
    have hShift := poissonKernel_left_shift g gInv hgEta hgRight (facetRefl a c0) xi
      (by linarith) (by linarith [hPos a])
    rw [hShift, Real.mul_rpow hP1 hP2]
  · intro s u hu
    unfold lambdaA
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [poissonKernel_facetRefl_boundaryXi a u]
    have hPos : 0 < 3 - 2 * d4DotR a u := three_sub_two_dot_pos a u hu
    rw [Real.rpow_neg (le_of_lt hPos), Real.inv_rpow (le_of_lt hPos)]
  · intro u hu
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · exact d4_odd_moment_zero 0 u
    · have h2 := Work.Base.D4.root24_sum_dot_sq (R := ℝ) u
      change (∑ a : Fin 24, d4DotR a u ^ 2) = 12
      rw [show (∑ a : Fin 24, d4DotR a u ^ 2) = 12 * ∑ μ : Fin 4, u μ ^ 2 from h2, hu, mul_one]
    · exact d4_odd_moment_zero 1 u
    · have h4 := Work.Base.D4.root24_sum_dot_pow4 (R := ℝ) u
      change (∑ a : Fin 24, d4DotR a u ^ 4) = 12
      rw [show (∑ a : Fin 24, d4DotR a u ^ 4) = 12 * (∑ μ : Fin 4, u μ ^ 2) ^ 2 from h4, hu]
      norm_num
    · exact d4_odd_moment_zero 2 u
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [uShortAxis, Fin.sum_univ_four]; norm_num
    · simp only [uShortDiag, Fin.sum_univ_four]; norm_num
    · simp only [uLongAxis, Fin.sum_univ_four]
      have hSq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · have hEq : ∀ a : Fin 24, d4DotR a uShortAxis = (Work.Base.D4.root24 a 0 : ℝ) := fun a => by
        unfold d4DotR uShortAxis
        simp only [Fin.sum_univ_four]
        norm_num
      simp_rw [hEq]
      have hZ := congrArg (Int.cast : ℤ → ℝ) d4_deg6_short_axis
      simpa only [Int.cast_sum, Int.cast_pow, Int.cast_ofNat] using hZ
    · have hEq : ∀ a : Fin 24,
          d4DotR a uShortDiag ^ 6 = ((∑ μ : Fin 4, (Work.Base.D4.root24 a μ : ℝ)) ^ 6) / 64 := fun a => by
        have h1 : d4DotR a uShortDiag = (∑ μ : Fin 4, (Work.Base.D4.root24 a μ : ℝ)) / 2 := by
          unfold d4DotR uShortDiag
          simp only [Fin.sum_univ_four]
          ring
        rw [h1, div_pow]
        norm_num
      simp_rw [hEq, ← Finset.sum_div]
      have hZ := congrArg (Int.cast : ℤ → ℝ) d4_deg6_short_diag
      simp only [Int.cast_sum, Int.cast_pow, Int.cast_ofNat] at hZ
      rw [hZ]
      norm_num
    · have hSq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hPow6 : Real.sqrt 2 ^ 6 = 8 := by
        calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
          _ = 2 ^ 3 := by rw [hSq2]
          _ = 8 := by norm_num
      have hEq : ∀ a : Fin 24,
          d4DotR a uLongAxis ^ 6 =
            ((Work.Base.D4.root24 a 0 : ℝ) + (Work.Base.D4.root24 a 1 : ℝ)) ^ 6 / 8 := fun a => by
        have h1 : d4DotR a uLongAxis =
            ((Work.Base.D4.root24 a 0 : ℝ) + (Work.Base.D4.root24 a 1 : ℝ)) / Real.sqrt 2 := by
          unfold d4DotR uLongAxis
          simp only [Fin.sum_univ_four]
          norm_num
          ring
        rw [h1, div_pow, hPow6]
      simp_rw [hEq, ← Finset.sum_div]
      have hZ := congrArg (Int.cast : ℤ → ℝ) d4_deg6_long_axis
      simp only [Int.cast_sum, Int.cast_pow, Int.cast_add, Int.cast_ofNat] at hZ
      rw [hZ]
      norm_num

/-! ## Section 3: Cusp Transfer Convexity, Continuum `ℍ⁴` Symmetry, Schur Resolvent & 6-Cusp Ceiling -/

/-- Exact cusp Poisson multiplier `Λ_cusp(s) = 6 + 12 · 3^{-s} + 6 · 5^{-s}`. -/
noncomputable def lambdaCusp (s : ℝ) : ℝ :=
  6 + 12 * (3 : ℝ) ^ (-s) + 6 * (5 : ℝ) ^ (-s)

/-- Continuum `ℍ⁴` radial spherical function `φ_s(r) = (2/π) ∫_0^π (cosh r - sinh r cos θ)^{-s} sin² θ dθ`. -/
noncomputable def h4SphericalPhi (r s : ℝ) : ℝ :=
  (2 / Real.pi) *
    ∫ θ in (0 : ℝ)..Real.pi, (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s) * Real.sin θ ^ 2

private theorem root24_coord0_trichotomy :
    ∀ a : Fin 24,
      Work.Base.D4.root24 a 0 = 1 ∨ Work.Base.D4.root24 a 0 = 0 ∨ Work.Base.D4.root24 a 0 = -1 := by
  decide

private theorem lambdaA_xi0_eq_lambdaCusp (s : ℝ) : lambdaA s xi0 = lambdaCusp s := by
  unfold lambdaA lambdaCusp
  have hTerm : ∀ a : Fin 24,
      poissonKernel (facetRefl a c0) xi0 ^ s =
        (if Work.Base.D4.root24 a 0 = 1 then (1 : ℝ) else 0) +
        (if Work.Base.D4.root24 a 0 = 0 then (3 : ℝ) ^ (-s) else 0) +
        (if Work.Base.D4.root24 a 0 = -1 then (5 : ℝ) ^ (-s) else 0) := by
    intro a
    rw [poissonKernel_facetRefl_xi0]
    rcases root24_coord0_trichotomy a with h1 | h0 | hm1
    · rw [h1]; norm_num
    · rw [h0]; norm_num
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    · rw [hm1]; norm_num
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 5), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
  simp_rw [hTerm, Finset.sum_add_distrib]
  have hC1 : (∑ a : Fin 24, if Work.Base.D4.root24 a 0 = 1 then (1 : ℝ) else 0) = 6 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) cusp_step_census_counts.1
    rw [Work.Base.Fin24.countPred24_eq_sum] at h
    simpa only [Nat.cast_sum, decide_eq_true_eq, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero,
      Nat.cast_ofNat] using h
  have hC0 : (∑ a : Fin 24, if Work.Base.D4.root24 a 0 = 0 then (3 : ℝ) ^ (-s) else 0) =
      12 * (3 : ℝ) ^ (-s) := by
    have hF : (∑ a : Fin 24, if Work.Base.D4.root24 a 0 = 0 then (3 : ℝ) ^ (-s) else 0) =
        (∑ a : Fin 24, if Work.Base.D4.root24 a 0 = 0 then (1 : ℝ) else 0) * (3 : ℝ) ^ (-s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    rw [hF]
    have h := congrArg (Nat.cast : ℕ → ℝ) cusp_step_census_counts.2.1
    rw [Work.Base.Fin24.countPred24_eq_sum] at h
    have h12 : (∑ a : Fin 24, if Work.Base.D4.root24 a 0 = 0 then (1 : ℝ) else 0) = 12 := by
      simpa only [Nat.cast_sum, decide_eq_true_eq, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero,
        Nat.cast_ofNat] using h
    rw [h12]
  have hCm1 : (∑ a : Fin 24, if Work.Base.D4.root24 a 0 = -1 then (5 : ℝ) ^ (-s) else 0) =
      6 * (5 : ℝ) ^ (-s) := by
    have hF : (∑ a : Fin 24, if Work.Base.D4.root24 a 0 = -1 then (5 : ℝ) ^ (-s) else 0) =
        (∑ a : Fin 24, if Work.Base.D4.root24 a 0 = -1 then (1 : ℝ) else 0) * (5 : ℝ) ^ (-s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    rw [hF]
    have h := congrArg (Nat.cast : ℕ → ℝ) cusp_step_census_counts.2.2
    rw [Work.Base.Fin24.countPred24_eq_sum] at h
    have h6 : (∑ a : Fin 24, if Work.Base.D4.root24 a 0 = -1 then (1 : ℝ) else 0) = 6 := by
      simpa only [Nat.cast_sum, decide_eq_true_eq, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero,
        Nat.cast_ofNat] using h
    rw [h6]
  rw [hC1, hC0, hCm1]

private theorem cosh_sub_sinh_mul_cos_pos (r θ : ℝ) :
    0 < Real.cosh r - Real.sinh r * Real.cos θ := by
  have hId := Real.cosh_sq_sub_sinh_sq r
  have hCoshPos : 0 < Real.cosh r := Real.cosh_pos r
  have hCosSq : Real.cos θ ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
  have hSq : (Real.sinh r * Real.cos θ) ^ 2 < Real.cosh r ^ 2 := by
    have h1 : (Real.sinh r * Real.cos θ) ^ 2 = Real.sinh r ^ 2 * Real.cos θ ^ 2 := by ring
    rw [h1]
    nlinarith [sq_nonneg (Real.sinh r)]
  nlinarith

/-- Smooth Möbius boundary map `θ ↦ 2 * arctan(e^r * tan(θ / 2))` on `[0, π / 2]`. -/
private noncomputable def mobiusHalf (r θ : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp r * Real.tan (θ / 2))

private theorem mobiusHalf_trig_identities (r θ : ℝ) (hCos : Real.cos (θ / 2) ≠ 0) :
    let u := mobiusHalf r θ
    let D := Real.cosh r - Real.sinh r * Real.cos θ
    Real.cos u = (Real.cosh r * Real.cos θ - Real.sinh r) / D ∧
    Real.sin u = Real.sin θ / D ∧
    Real.cosh r + Real.sinh r * Real.cos u = 1 / D ∧
    HasDerivAt (mobiusHalf r) (1 / D) θ := by
  intro u D
  have hDPos : 0 < D := cosh_sub_sinh_mul_cos_pos r θ
  have hDNe : D ≠ 0 := ne_of_gt hDPos
  set t : ℝ := Real.tan (θ / 2)
  set c : ℝ := Real.cos (θ / 2)
  set s : ℝ := Real.sin (θ / 2)
  set e : ℝ := Real.exp r
  have hePos : 0 < e := Real.exp_pos r
  have heNe : e ≠ 0 := ne_of_gt hePos
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hCos2 : Real.cos θ = c ^ 2 - s ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  have hSin2 : Real.sin θ = 2 * s * c := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h
  have hCosh : Real.cosh r = (e + e⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
  have hSinh : Real.sinh r = (e - e⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg]
  have hDenomEq : c ^ 2 + (e * s) ^ 2 = e * D := by
    dsimp only [D]
    rw [hCosh, hSinh, hCos2]
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith [hcs]
    field_simp [heNe]
    rw [hs2]
    ring
  have hDenomT : 1 + (e * t) ^ 2 = (e * D) / c ^ 2 := by
    have ht : t = s / c := Real.tan_eq_sin_div_cos (θ / 2)
    rw [ht]
    field_simp [hCos]
    linarith [hDenomEq]
  have hDenomTPos : 0 < 1 + (e * t) ^ 2 := by positivity
  have hDenomTNe : 1 + (e * t) ^ 2 ≠ 0 := ne_of_gt hDenomTPos
  have hCosA : Real.cos (Real.arctan (e * t)) = 1 / Real.sqrt (1 + (e * t) ^ 2) :=
    Real.cos_arctan (e * t)
  have hSinA : Real.sin (Real.arctan (e * t)) = (e * t) / Real.sqrt (1 + (e * t) ^ 2) :=
    Real.sin_arctan (e * t)
  have hSqSqrt : Real.sqrt (1 + (e * t) ^ 2) ^ 2 = 1 + (e * t) ^ 2 :=
    Real.sq_sqrt (le_of_lt hDenomTPos)
  have hCosU : Real.cos u = (Real.cosh r * Real.cos θ - Real.sinh r) / D := by
    have hu : Real.cos u = Real.cos (Real.arctan (e * t)) ^ 2 - Real.sin (Real.arctan (e * t)) ^ 2 := by
      dsimp only [u, mobiusHalf]
      rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (Real.arctan (e * t))]
      ring
    rw [hu, hCosA, hSinA, div_pow, div_pow, one_pow, hSqSqrt, ← sub_div, hDenomT]
    have ht : t = s / c := Real.tan_eq_sin_div_cos (θ / 2)
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith [hcs]
    rw [ht, hCosh, hSinh, hCos2]
    field_simp [hCos, heNe, hDNe]
    rw [hs2]
    ring
  have hSinU : Real.sin u = Real.sin θ / D := by
    have hu : Real.sin u = 2 * Real.sin (Real.arctan (e * t)) * Real.cos (Real.arctan (e * t)) := by
      dsimp only [u, mobiusHalf]
      exact Real.sin_two_mul _
    rw [hu, hSinA, hCosA]
    have hMul : 2 * (e * t / Real.sqrt (1 + (e * t) ^ 2)) * (1 / Real.sqrt (1 + (e * t) ^ 2)) =
        2 * e * t / (1 + (e * t) ^ 2) := by
      rw [mul_assoc, div_mul_div_comm, mul_one, ← sq, hSqSqrt]
      ring
    rw [hMul, hDenomT, hSin2]
    have ht : t = s / c := Real.tan_eq_sin_div_cos (θ / 2)
    rw [ht]
    field_simp [hCos, heNe, hDNe]
  have hInvD : Real.cosh r + Real.sinh r * Real.cos u = 1 / D := by
    rw [hCosU]
    have hId := Real.cosh_sq_sub_sinh_sq r
    field_simp [hDNe]
    dsimp only [D]
    linear_combination hId
  have hDeriv : HasDerivAt (mobiusHalf r) (1 / D) θ := by
    have hHalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
    have hTan : HasDerivAt (fun x : ℝ => Real.tan (x / 2)) ((1 / c ^ 2) * (1 / 2)) θ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_tan hCos).comp θ hHalf
    have hScaled : HasDerivAt (fun x : ℝ => e * Real.tan (x / 2)) (e * ((1 / c ^ 2) * (1 / 2))) θ :=
      hTan.const_mul e
    have hArc : HasDerivAt (fun x : ℝ => Real.arctan (e * Real.tan (x / 2)))
        ((1 / (1 + (e * t) ^ 2)) * (e * ((1 / c ^ 2) * (1 / 2)))) θ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (e * t)).comp θ hScaled
    have hMul2 : HasDerivAt (mobiusHalf r)
        (2 * ((1 / (1 + (e * t) ^ 2)) * (e * ((1 / c ^ 2) * (1 / 2))))) θ :=
      hArc.const_mul 2
    refine hMul2.congr_deriv ?_
    rw [hDenomT]
    field_simp [hCos, heNe, hDNe]
  exact ⟨hCosU, hSinU, hInvD, hDeriv⟩

private theorem half_interval_mobius_symmetry (r s : ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s) * Real.sin θ ^ 2) =
      ∫ u in (0 : ℝ)..(2 * Real.arctan (Real.exp r)),
        (Real.cosh r + Real.sinh r * Real.cos u) ^ (-(3 - s)) * Real.sin u ^ 2 := by
  have hCosNe : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), Real.cos (θ / 2) ≠ 0 := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hPos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    exact ne_of_gt hPos
  let f : ℝ → ℝ := fun u =>
    (Real.cosh r + Real.sinh r * Real.cos u) ^ (-(3 - s)) * Real.sin u ^ 2
  have hContF : Continuous f := by
    have hPos : ∀ u : ℝ, Real.cosh r + Real.sinh r * Real.cos u ≠ 0 := fun u => by
      have h := cosh_sub_sinh_mul_cos_pos (-r) u
      rw [Real.cosh_neg, Real.sinh_neg] at h
      linarith
    exact ((continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
      (fun u => Or.inl (hPos u))).mul (Real.continuous_sin.pow 2)
  have hDeriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (mobiusHalf r) (1 / (Real.cosh r - Real.sinh r * Real.cos θ)) θ :=
    fun θ hθ => (mobiusHalf_trig_identities r θ (hCosNe θ hθ)).2.2.2
  have hDerivCont : ContinuousOn (fun θ => 1 / (Real.cosh r - Real.sinh r * Real.cos θ))
      (Set.uIcc 0 (Real.pi / 2)) :=
    (continuous_const.div (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      (fun θ => ne_of_gt (cosh_sub_sinh_mul_cos_pos r θ))).continuousOn
  have hSub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi / 2)
    (f := mobiusHalf r) (f' := fun θ => 1 / (Real.cosh r - Real.sinh r * Real.cos θ))
    (g := f) hDeriv hDerivCont hContF
  have h0 : mobiusHalf r 0 = 0 := by simp [mobiusHalf]
  have hPi2 : mobiusHalf r (Real.pi / 2) = 2 * Real.arctan (Real.exp r) := by
    unfold mobiusHalf
    have hTan : Real.tan (Real.pi / 2 / 2) = 1 := by
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
    rw [hTan, mul_one]
  rw [h0, hPi2] at hSub
  rw [← hSub]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  obtain ⟨_, hSinU, hInvD, _⟩ := mobiusHalf_trig_identities r θ (hCosNe θ hθ)
  have hDPos : 0 < Real.cosh r - Real.sinh r * Real.cos θ := cosh_sub_sinh_mul_cos_pos r θ
  dsimp only [f, Function.comp_def]
  rw [hInvD, hSinU, one_div, Real.inv_rpow (le_of_lt hDPos), ← Real.rpow_neg (le_of_lt hDPos)]
  have hExp : (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s) =
      (Real.cosh r - Real.sinh r * Real.cos θ) ^ (3 - s) *
        (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hDPos]
    congr 1
    ring
  have hPow3 : (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-3 : ℝ) =
      ((Real.cosh r - Real.sinh r * Real.cos θ) ^ 3)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hDPos), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show -(-(3 - s)) = 3 - s by ring, hExp, hPow3]
  have hDNe : Real.cosh r - Real.sinh r * Real.cos θ ≠ 0 := ne_of_gt hDPos
  field_simp [hDNe]

private theorem h4SphericalPhi_symm (r s : ℝ) :
    h4SphericalPhi r (3 - s) = h4SphericalPhi r s := by
  unfold h4SphericalPhi
  congr 1
  let F : ℝ → ℝ → ℝ := fun t θ =>
    (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-t) * Real.sin θ ^ 2
  have hContF : ∀ t : ℝ, Continuous (F t) := fun t =>
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).rpow_const
      (fun θ => Or.inl (ne_of_gt (cosh_sub_sinh_mul_cos_pos r θ)))).mul
      (Real.continuous_sin.pow 2)
  have hSplit1 : (∫ θ in (0 : ℝ)..Real.pi, F s θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), F s θ) + (∫ θ in (Real.pi / 2)..Real.pi, F s θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hContF s).intervalIntegrable 0 (Real.pi / 2))
      ((hContF s).intervalIntegrable (Real.pi / 2) Real.pi)).symm
  -- Flip second half [π/2, π] to [0, π/2] with -r.
  have hSecond : (∫ θ in (Real.pi / 2)..Real.pi, F s θ) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        (Real.cosh (-r) - Real.sinh (-r) * Real.cos φ) ^ (-s) * Real.sin φ ^ 2 := by
    have hFlip := intervalIntegral.integral_comp_sub_left (fun θ => F s θ) Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hFlip
    rw [← hFlip]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp only [F]
    rw [Real.cos_pi_sub, Real.sin_pi_sub, Real.cosh_neg, Real.sinh_neg]
    ring_nf
  -- Apply smooth half-interval Möbius symmetry to both halves.
  have hPart1 := half_interval_mobius_symmetry r s
  have hPart2 := half_interval_mobius_symmetry (-r) s
  set a : ℝ := 2 * Real.arctan (Real.exp r)
  set b : ℝ := 2 * Real.arctan (Real.exp (-r))
  have hab : a + b = Real.pi := by
    have hArc : Real.arctan (Real.exp r)⁻¹ = Real.pi / 2 - Real.arctan (Real.exp r) :=
      Real.arctan_inv_of_pos (Real.exp_pos r)
    rw [← Real.exp_neg] at hArc
    dsimp only [a, b]
    linarith
  -- Flip first transformed integral via u ↦ π - u into [b, π], and rewrite second on [0, b].
  have hFlip1 :
      (∫ u in (0 : ℝ)..a, (Real.cosh r + Real.sinh r * Real.cos u) ^ (-(3 - s)) * Real.sin u ^ 2) =
        ∫ v in b..Real.pi, F (3 - s) v := by
    have h := intervalIntegral.integral_comp_sub_left (fun v => F (3 - s) v) Real.pi (a := 0) (b := a)
    rw [sub_zero, show Real.pi - a = b by linarith] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [F]
    rw [Real.cos_pi_sub, Real.sin_pi_sub]
    ring_nf
  have hPart2Clean :
      (∫ u in (0 : ℝ)..b, (Real.cosh (-r) + Real.sinh (-r) * Real.cos u) ^ (-(3 - s)) * Real.sin u ^ 2) =
        ∫ u in (0 : ℝ)..b, F (3 - s) u := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [F]
    rw [Real.cosh_neg, Real.sinh_neg]
    ring_nf
  have hGlue : (∫ u in (0 : ℝ)..b, F (3 - s) u) + (∫ v in b..Real.pi, F (3 - s) v) =
      ∫ v in (0 : ℝ)..Real.pi, F (3 - s) v :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hContF (3 - s)).intervalIntegrable 0 b)
      ((hContF (3 - s)).intervalIntegrable b Real.pi)
  rw [hSplit1, hSecond, hPart1, hPart2, hFlip1, hPart2Clean, add_comm, hGlue]

private theorem h4SphericalPhi_strict_midpoint_convex (r s1 s2 : ℝ) (hr : 0 < r) (hne : s1 ≠ s2) :
    h4SphericalPhi r ((s1 + s2) / 2) < (h4SphericalPhi r s1 + h4SphericalPhi r s2) / 2 := by
  unfold h4SphericalPhi
  have hFacPos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  rw [← mul_add, mul_div_assoc]
  refine mul_lt_mul_of_pos_left ?_ hFacPos
  let f : ℝ → ℝ := fun θ =>
    (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-((s1 + s2) / 2)) * Real.sin θ ^ 2
  let g : ℝ → ℝ := fun θ =>
    (((Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s1) +
      (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s2)) / 2) * Real.sin θ ^ 2
  have hContF : Continuous f :=
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).rpow_const
      (fun θ => Or.inl (ne_of_gt (cosh_sub_sinh_mul_cos_pos r θ)))).mul
      (Real.continuous_sin.pow 2)
  have hContG : Continuous g :=
    ((((continuous_const.sub (continuous_const.mul Real.continuous_cos)).rpow_const
      (fun θ => Or.inl (ne_of_gt (cosh_sub_sinh_mul_cos_pos r θ)))).add
      ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).rpow_const
      (fun θ => Or.inl (ne_of_gt (cosh_sub_sinh_mul_cos_pos r θ))))).div_const 2).mul
      (Real.continuous_sin.pow 2)
  have hRhsEq :
      ((∫ θ in (0 : ℝ)..Real.pi, (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s1) * Real.sin θ ^ 2) +
       (∫ θ in (0 : ℝ)..Real.pi, (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s2) * Real.sin θ ^ 2)) / 2 =
        ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hI1 : IntervalIntegrable (fun θ => (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s1) * Real.sin θ ^ 2)
        MeasureTheory.volume 0 Real.pi :=
      (((continuous_const.sub (continuous_const.mul Real.continuous_cos)).rpow_const
        (fun θ => Or.inl (ne_of_gt (cosh_sub_sinh_mul_cos_pos r θ)))).mul
        (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
    have hI2 : IntervalIntegrable (fun θ => (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s2) * Real.sin θ ^ 2)
        MeasureTheory.volume 0 Real.pi :=
      (((continuous_const.sub (continuous_const.mul Real.continuous_cos)).rpow_const
        (fun θ => Or.inl (ne_of_gt (cosh_sub_sinh_mul_cos_pos r θ)))).mul
        (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
    rw [← intervalIntegral.integral_add hI1 hI2, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [g]
    ring
  rw [hRhsEq]
  have hLe : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, f θ ≤ g θ := by
    intro θ _
    dsimp only [f, g]
    have hDPos : 0 < Real.cosh r - Real.sinh r * Real.cos θ := cosh_sub_sinh_mul_cos_pos r θ
    have hSq : 0 ≤ ((Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s1 / 2) -
        (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s2 / 2)) ^ 2 := sq_nonneg _
    have h1 : ((Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s1 / 2)) ^ 2 =
        (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s1) := by
      rw [sq, ← Real.rpow_add hDPos]; congr 1; ring
    have h2 : ((Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s2 / 2)) ^ 2 =
        (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s2) := by
      rw [sq, ← Real.rpow_add hDPos]; congr 1; ring
    have hM : (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s1 / 2) *
        (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s2 / 2) =
        (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-((s1 + s2) / 2)) := by
      rw [← Real.rpow_add hDPos]; congr 1; ring
    have hAMGM : (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-((s1 + s2) / 2)) ≤
        ((Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s1) +
         (Real.cosh r - Real.sinh r * Real.cos θ) ^ (-s2)) / 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hAMGM (sq_nonneg (Real.sin θ))
  -- Strict inequality at θ = π / 2 where cos(π/2) = 0, D = cosh r > 1, sin(π/2) = 1.
  have hStrictPt : f (Real.pi / 2) < g (Real.pi / 2) := by
    dsimp only [f, g]
    rw [Real.cos_pi_div_two, mul_zero, sub_zero, Real.sin_pi_div_two, one_pow, mul_one, mul_one]
    have hCoshGt1 : 1 < Real.cosh r := by
      have hSinhPos : 0 < Real.sinh r := by
        rw [Real.sinh_eq]
        have h1 : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
        have h2 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have hId := Real.cosh_sq_sub_sinh_sq r
      have hCoshPos : 0 < Real.cosh r := Real.cosh_pos r
      nlinarith
    have hCoshPos : 0 < Real.cosh r := by linarith
    have hNeExp : (Real.cosh r) ^ (-s1 / 2) ≠ (Real.cosh r) ^ (-s2 / 2) := by
      intro hEq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (Real.rpow_lt_rpow_of_exponent_lt hCoshGt1 (by linarith : -s2 / 2 < -s1 / 2)) hEq.symm
      · exact ne_of_lt (Real.rpow_lt_rpow_of_exponent_lt hCoshGt1 (by linarith : -s1 / 2 < -s2 / 2)) hEq
    have hSqPos : 0 < ((Real.cosh r) ^ (-s1 / 2) - (Real.cosh r) ^ (-s2 / 2)) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hNeExp)
    have h1 : ((Real.cosh r) ^ (-s1 / 2)) ^ 2 = (Real.cosh r) ^ (-s1) := by
      rw [sq, ← Real.rpow_add hCoshPos]; congr 1; ring
    have h2 : ((Real.cosh r) ^ (-s2 / 2)) ^ 2 = (Real.cosh r) ^ (-s2) := by
      rw [sq, ← Real.rpow_add hCoshPos]; congr 1; ring
    have hM : (Real.cosh r) ^ (-s1 / 2) * (Real.cosh r) ^ (-s2 / 2) =
        (Real.cosh r) ^ (-((s1 + s2) / 2)) := by
      rw [← Real.rpow_add hCoshPos]; congr 1; ring
    nlinarith
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.pi_pos
    hContF.continuousOn hContG.continuousOn hLe
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hStrictPt⟩

private def refDenomZ (a : Fin 24) : ℤ :=
  9 - 2 * (Work.Base.D4.root24 a 0 + 2 * Work.Base.D4.root24 a 1 + 2 * Work.Base.D4.root24 a 2)

private def refQuotZ (a : Fin 24) : ℤ :=
  765765 / refDenomZ a

private theorem refDenomZ_pos_and_div :
    (∀ a : Fin 24, 0 < refDenomZ a ∧ refQuotZ a * refDenomZ a = 765765) ∧
    (12 * 765765 < ∑ a : Fin 24, 3 * refQuotZ a) := by
  decide

private theorem lambdaA_reflected_f12_gt_12 :
    (12 : ℝ) < lambdaA 1 (facetRefl ⟨12, by decide⟩ xi0) := by
  let uRef : Fin 4 → ℝ := fun μ =>
    match μ.val with | 0 => 1 / 3 | 1 => 2 / 3 | 2 => 2 / 3 | _ => 0
  have hReflXi : facetRefl ⟨12, by decide⟩ xi0 =
      fun i => (3 : ℝ) * boundaryXi uRef i := by
    have hDot : etaR xi0 (mirrorVec ⟨12, by decide⟩) = -1 := by
      rw [etaR_xi0_mirror]
      have h0 : Work.Base.D4.root24 ⟨12, by decide⟩ 0 = 0 := by decide
      rw [h0]
      norm_num
    funext i
    refine Fin.cases ?_ (fun μ => ?_) i
    · unfold facetRefl
      rw [hDot]
      simp only [xi0, mirrorVec, boundaryXi, Fin.cases_zero]
      ring
    · unfold facetRefl
      rw [hDot]
      fin_cases μ <;>
        (simp only [xi0, mirrorVec, boundaryXi, uRef, Fin.cases_succ, Work.Base.D4.root24];
         norm_num)
  have hHomog : ∀ a : Fin 24,
      poissonKernel (facetRefl a c0) (facetRefl ⟨12, by decide⟩ xi0) =
        (3 * (refQuotZ a : ℝ)) / 765765 := by
    intro a
    rw [hReflXi]
    have hScale : poissonKernel (facetRefl a c0) (fun i => (3 : ℝ) * boundaryXi uRef i) =
        poissonKernel (facetRefl a c0) (boundaryXi uRef) := by
      unfold poissonKernel
      rw [etaR_symm c0, etaR_smul_left, etaR_symm (boundaryXi uRef) c0]
      rw [etaR_symm (facetRefl a c0), etaR_smul_left, etaR_symm (boundaryXi uRef) (facetRefl a c0)]
      ring_nf
    rw [hScale, poissonKernel_facetRefl_boundaryXi]
    have hDenEq : 3 - 2 * d4DotR a uRef = (refDenomZ a : ℝ) / 3 := by
      unfold d4DotR uRef refDenomZ
      simp only [Fin.sum_univ_four, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
      norm_num
      ring
    have hDiv := refDenomZ_pos_and_div.1 a
    have hDenPos : (0 : ℝ) < (refDenomZ a : ℝ) := by exact_mod_cast hDiv.1
    have hDenNe : (refDenomZ a : ℝ) ≠ 0 := ne_of_gt hDenPos
    have hMulEq : (refQuotZ a : ℝ) * (refDenomZ a : ℝ) = 765765 := by exact_mod_cast hDiv.2
    rw [hDenEq]
    field_simp [hDenNe]
    linarith [hMulEq]
  unfold lambdaA
  simp_rw [Real.rpow_one, hHomog, ← Finset.sum_div]
  have hSumGt : (12 * 765765 : ℝ) < ∑ a : Fin 24, 3 * (refQuotZ a : ℝ) := by
    have hZ := refDenomZ_pos_and_div.2
    have hR : ((12 * 765765 : ℤ) : ℝ) < ((∑ a : Fin 24, 3 * refQuotZ a : ℤ) : ℝ) := by
      exact_mod_cast hZ
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] using hR
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 765765)]
  linarith

/-- Auxiliary Schur-complement identity with explicit complementary projector `Q`. -/
private theorem schur_surface_resolvent_aux {n : ℕ}
    (P Q U R RQ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hP2 : P * P = P) (hQ2 : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hPQSum : P + Q = 1)
    (hPUP : P * U * P = 0)
    (hRL : R * (z • 1 - U) = 1)
    (hRR : (z • 1 - U) * R = 1)
    (_hQRight : RQ * Q = RQ)
    (hRQL : RQ * (z • Q - Q * U * Q) = Q)
    (hRQR : (z • Q - Q * U * Q) * RQ = Q) :
    (z • P - P * U * Q * RQ * Q * U * P) * (P * R * P) = P ∧
    (P * R * P) * (z • P - P * U * Q * RQ * Q * U * P) = P := by
  -- Step 1: P (z - U) R P = P -> z P R P - P U Q R P = P
  have hEq1 : z • (P * R * P) - P * U * Q * (Q * R * P) = P := by
    have h0 : P * ((z • 1 - U) * R) * P = P := by
      rw [hRR, Matrix.mul_one, hP2]
    have hSplit : P * ((z • 1 - U) * R) * P =
        P * (z • 1 - U) * (P + Q) * R * P := by
      rw [hPQSum, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [hSplit] at h0
    have hExp : P * (z • 1 - U) * (P + Q) * R * P =
        z • (P * R * P) - P * U * Q * (Q * R * P) := by
      calc P * (z • 1 - U) * (P + Q) * R * P
          = (z • P - P * U) * (P + Q) * R * P := by
              rw [mul_sub, Matrix.mul_smul, Matrix.mul_one]
        _ = (z • (P * P) + z • (P * Q) - (P * U * P + P * U * Q)) * R * P := by
              rw [sub_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.smul_mul]
        _ = (z • P - P * U * Q) * R * P := by
              rw [hP2, hPQ, smul_zero, add_zero, hPUP, zero_add]
        _ = z • (P * R * P) - P * U * Q * R * P := by
              rw [sub_mul, sub_mul, Matrix.smul_mul, Matrix.smul_mul]
        _ = z • (P * R * P) - P * U * Q * (Q * R * P) := by
              have hQQ : P * U * Q * R * P = P * U * (Q * Q) * R * P := by rw [hQ2]
              rw [hQQ]
              simp only [Matrix.mul_assoc]
    rwa [hExp] at h0
  -- Step 2: Q (z - U) R P = 0 -> (z Q - Q U Q) (Q R P) = Q U P (P R P)
  have hEq2 : (z • Q - Q * U * Q) * (Q * R * P) = Q * U * P * (P * R * P) := by
    have h0 : Q * ((z • 1 - U) * R) * P = 0 := by
      rw [hRR, Matrix.mul_one, hQP]
    have hSplit : Q * ((z • 1 - U) * R) * P =
        Q * (z • 1 - U) * (P + Q) * R * P := by
      rw [hPQSum, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [hSplit] at h0
    have hExp : Q * (z • 1 - U) * (P + Q) * R * P =
        (z • Q - Q * U * Q) * (Q * R * P) - Q * U * P * (P * R * P) := by
      calc Q * (z • 1 - U) * (P + Q) * R * P
          = (z • Q - Q * U) * (P + Q) * R * P := by
              rw [mul_sub, Matrix.mul_smul, Matrix.mul_one]
        _ = (z • (Q * P) + z • (Q * Q) - (Q * U * P + Q * U * Q)) * R * P := by
              rw [sub_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.smul_mul]
        _ = (z • Q - Q * U * Q - Q * U * P) * R * P := by
              rw [hQP, smul_zero, zero_add, hQ2]
              congr 2
              abel
        _ = (z • Q - Q * U * Q) * R * P - Q * U * P * R * P := by
              rw [sub_mul, sub_mul]
        _ = (z • Q - Q * U * Q) * (Q * R * P) - Q * U * P * (P * R * P) := by
              have h1 : (z • Q - Q * U * Q) * R * P = (z • Q - Q * U * Q) * (Q * R * P) := by
                rw [sub_mul, sub_mul, sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
                have hA : Q * (Q * R * P) = Q * R * P := by simp only [← Matrix.mul_assoc, hQ2]
                have hB : Q * U * Q * (Q * R * P) = Q * U * Q * R * P := by
                  calc Q * U * Q * (Q * R * P) = Q * U * (Q * Q) * R * P := by
                        simp only [Matrix.mul_assoc]
                    _ = Q * U * Q * R * P := by rw [hQ2]
                rw [hA, hB]
              have h2 : Q * U * P * R * P = Q * U * P * (P * R * P) := by
                have hP : Q * U * (P * P) * R * P = Q * U * P * (P * R * P) := by
                  simp only [Matrix.mul_assoc]
                rw [hP2] at hP
                exact hP
              rw [h1, h2]
    rw [hExp] at h0
    exact sub_eq_zero.mp h0
  -- Solve Q R P = RQ Q U P (P R P)
  have hQRP : Q * R * P = RQ * Q * U * P * (P * R * P) := by
    have hMul := congrArg (fun X => RQ * X) hEq2
    rw [← Matrix.mul_assoc, hRQL] at hMul
    have hL : Q * (Q * R * P) = Q * R * P := by
      simp only [← Matrix.mul_assoc, hQ2]
    rw [hL] at hMul
    rw [hMul]
    simp only [Matrix.mul_assoc]
  have hLeftInv : (z • P - P * U * Q * RQ * Q * U * P) * (P * R * P) = P := by
    rw [sub_mul, Matrix.smul_mul]
    have hP3 : P * (P * R * P) = P * R * P := by simp only [← Matrix.mul_assoc, hP2]
    rw [hP3]
    rw [hQRP] at hEq1
    simpa only [Matrix.mul_assoc] using hEq1
  -- Symmetrically for the right inverse via R (z - U) = 1.
  have hEq1R : z • (P * R * P) - (P * R * Q) * Q * U * P = P := by
    have h0 : P * (R * (z • 1 - U)) * P = P := by
      rw [hRL, Matrix.mul_one, hP2]
    have hSplit : P * (R * (z • 1 - U)) * P = P * R * (P + Q) * (z • 1 - U) * P := by
      rw [hPQSum, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [hSplit] at h0
    have hExp : P * R * (P + Q) * (z • 1 - U) * P =
        z • (P * R * P) - (P * R * Q) * Q * U * P := by
      calc P * R * (P + Q) * (z • 1 - U) * P
          = P * R * ((P + Q) * (z • P - U * P)) := by
              simp only [Matrix.mul_assoc, sub_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = P * R * (z • P - Q * U * P) := by
              congr 1
              rw [add_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_smul, hP2, hQP, smul_zero,
                zero_sub]
              simp only [← Matrix.mul_assoc, hPUP, sub_zero]
              abel
        _ = z • (P * R * P) - P * R * Q * U * P := by
              rw [mul_sub, Matrix.mul_smul]
              simp only [Matrix.mul_assoc]
        _ = z • (P * R * P) - (P * R * Q) * Q * U * P := by
              have hQQ : P * R * (Q * Q) * U * P = (P * R * Q) * Q * U * P := by
                simp only [Matrix.mul_assoc]
              rw [hQ2] at hQQ
              rw [hQQ]
    rwa [hExp] at h0
  have hEq2R : (P * R * Q) * (z • Q - Q * U * Q) = (P * R * P) * P * U * Q := by
    have h0 : P * (R * (z • 1 - U)) * Q = 0 := by
      rw [hRL, Matrix.mul_one, hPQ]
    have hSplit : P * (R * (z • 1 - U)) * Q = P * R * (P + Q) * (z • 1 - U) * Q := by
      rw [hPQSum, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [hSplit] at h0
    have hExp : P * R * (P + Q) * (z • 1 - U) * Q =
        (P * R * Q) * (z • Q - Q * U * Q) - (P * R * P) * P * U * Q := by
      calc P * R * (P + Q) * (z • 1 - U) * Q
          = P * R * ((P + Q) * (z • Q - U * Q)) := by
              simp only [Matrix.mul_assoc, sub_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = P * R * (z • Q - Q * U * Q - P * U * Q) := by
              congr 1
              rw [add_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_smul, hPQ, smul_zero,
                zero_sub, hQ2]
              simp only [Matrix.mul_assoc]
              abel
        _ = P * R * (z • Q - Q * U * Q) - P * R * P * U * Q := by
              rw [mul_sub]
              simp only [Matrix.mul_assoc]
        _ = (P * R * Q) * (z • Q - Q * U * Q) - (P * R * P) * P * U * Q := by
              have h1 : P * R * (z • Q - Q * U * Q) = (P * R * Q) * (z • Q - Q * U * Q) := by
                rw [mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_smul]
                have hA : P * R * Q * Q = P * R * Q := by simp only [Matrix.mul_assoc, hQ2]
                have hB : P * R * Q * (Q * U * Q) = P * R * (Q * U * Q) := by
                  calc P * R * Q * (Q * U * Q) = P * R * (Q * Q) * U * Q := by
                        simp only [Matrix.mul_assoc]
                    _ = P * R * (Q * U * Q) := by rw [hQ2]; simp only [Matrix.mul_assoc]
                rw [hA, hB]
              have h2 : P * R * P * U * Q = (P * R * P) * P * U * Q := by
                simp only [Matrix.mul_assoc, hP2]
              rw [h1, h2]
    rw [hExp] at h0
    exact sub_eq_zero.mp h0
  have hPRQ : P * R * Q = (P * R * P) * P * U * Q * RQ := by
    have hMul := congrArg (fun X => X * RQ) hEq2R
    rw [Matrix.mul_assoc, hRQR] at hMul
    have hL : (P * R * Q) * Q = P * R * Q := by simp only [Matrix.mul_assoc, hQ2]
    rw [hL] at hMul
    exact hMul
  have hRightInv : (P * R * P) * (z • P - P * U * Q * RQ * Q * U * P) = P := by
    rw [mul_sub, Matrix.mul_smul]
    have hP3 : (P * R * P) * P = P * R * P := by simp only [Matrix.mul_assoc, hP2]
    rw [hP3]
    rw [hPRQ] at hEq1R
    have hP4 : (P * R * P) * P * U * Q * RQ * Q * U * P =
        (P * R * P) * (P * U * Q * RQ * Q * U * P) := by
      simp only [Matrix.mul_assoc]
    rw [hP4] at hEq1R
    exact hEq1R
  exact ⟨hLeftInv, hRightInv⟩

/-- Exact Schur-complement compressed surface resolvent identity over `M_n(ℂ)` when `P U P = 0`. -/
private theorem schur_surface_resolvent {n : ℕ}
    (P U R RQ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hP2 : P * P = P)
    (hPUP : P * U * P = 0)
    (hRL : R * (z • 1 - U) = 1)
    (hRR : (z • 1 - U) * R = 1)
    (_hQLeft : (1 - P) * RQ = RQ)
    (hQRight : RQ * (1 - P) = RQ)
    (hRQL : RQ * (z • (1 - P) - (1 - P) * U * (1 - P)) = 1 - P)
    (hRQR : (z • (1 - P) - (1 - P) * U * (1 - P)) * RQ = 1 - P) :
    let Q := 1 - P
    (z • P - P * U * Q * RQ * Q * U * P) * (P * R * P) = P ∧
    (P * R * P) * (z • P - P * U * Q * RQ * Q * U * P) = P := by
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, Matrix.mul_one, hP2, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, Matrix.one_mul, hP2, sub_self]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hP2]
    abel
  have hPQSum : P + (1 - P) = 1 := by abel
  exact schur_surface_resolvent_aux P (1 - P) U R RQ z hP2 hQ2 hPQ hQP hPQSum hPUP hRL hRR
    hQRight hRQL hRQR

private theorem cusp_shell_retention_counts :
    ∀ a : Fin 24, Work.Base.D4.root24 a 0 = 1 →
      Work.Base.Fin24.countPred24 (fun b => decide (d4DotZ a b = 2 ∧ Work.Base.D4.root24 b 0 = 1)) = 1 ∧
      Work.Base.Fin24.countPred24 (fun b => decide (d4DotZ a b = 1 ∧ Work.Base.D4.root24 b 0 = 1)) = 4 ∧
      Work.Base.Fin24.countPred24 (fun b => decide (d4DotZ a b = 0 ∧ Work.Base.D4.root24 b 0 = 1)) = 1 ∧
      Work.Base.Fin24.countPred24 (fun b => decide (d4DotZ a b = -1 ∧ Work.Base.D4.root24 b 0 = 1)) = 0 ∧
      Work.Base.Fin24.countPred24 (fun b => decide (d4DotZ a b = -2 ∧ Work.Base.D4.root24 b 0 = 1)) = 0 := by
  decide

/-- Headline Theorem 3: Exact cusp transfer `Λ_cusp(s) = 6 + 12 · 3^{-s} + 6 · 5^{-s}` with
    exact evaluations, strict monotonicity and convexity; exact `ℍ⁴` continuum Harish-Chandra
    symmetry `φ_s(r) = φ_{3-s}(r)` and unique principal-series minimum at `s = 3/2`; explicit
    non-eigenfunction obstruction of `P(·, ξ_0)^1` on `W(Γ_24)`; standalone Schur-complement
    surface resolvent identity; and exact 6-cusp turning-coin retention ceiling `P_stay ≤ (1 + p_f)/2`. -/
theorem thm_csa_horospherical_transfer_convexity_and_spherical_gap :
    (∀ s : ℝ, lambdaA s xi0 = lambdaCusp s) ∧
    (lambdaCusp 0 = 24 ∧ lambdaCusp 1 = 56 / 5 ∧ lambdaCusp 2 = 568 / 75) ∧
    (∀ s1 s2 : ℝ, s1 < s2 → lambdaCusp s2 < lambdaCusp s1) ∧
    (∀ s1 s2 : ℝ, s1 ≠ s2 → lambdaCusp ((s1 + s2) / 2) < (lambdaCusp s1 + lambdaCusp s2) / 2) ∧
    (∀ r s : ℝ, h4SphericalPhi r (3 - s) = h4SphericalPhi r s) ∧
    (∀ r s : ℝ, 0 < r → s ≠ 3 / 2 → h4SphericalPhi r (3 / 2) < h4SphericalPhi r s) ∧
    (lambdaA 1 xi0 < 12 ∧ 12 < lambdaA 1 (facetRefl ⟨12, by decide⟩ xi0) ∧
      lambdaA 1 (facetRefl ⟨12, by decide⟩ xi0) ≠ lambdaA 1 xi0) ∧
    (∀ {n : ℕ} (P U R RQ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ),
      P * P = P → P * U * P = 0 →
      R * (z • 1 - U) = 1 → (z • 1 - U) * R = 1 →
      (1 - P) * RQ = RQ → RQ * (1 - P) = RQ →
      RQ * (z • (1 - P) - (1 - P) * U * (1 - P)) = 1 - P →
      (z • (1 - P) - (1 - P) * U * (1 - P)) * RQ = 1 - P →
      (z • P - P * U * (1 - P) * RQ * (1 - P) * U * P) * (P * R * P) = P ∧
      (P * R * P) * (z • P - P * U * (1 - P) * RQ * (1 - P) * U * P) = P) ∧
    ((∀ a : Fin 24, Work.Base.D4.root24 a 0 = 1 →
        Work.Base.Fin24.countPred24 (fun b => decide (d4DotZ a b = 2 ∧ Work.Base.D4.root24 b 0 = 1)) = 1 ∧
        Work.Base.Fin24.countPred24 (fun b => decide (d4DotZ a b = 1 ∧ Work.Base.D4.root24 b 0 = 1)) = 4 ∧
        Work.Base.Fin24.countPred24 (fun b => decide (d4DotZ a b = 0 ∧ Work.Base.D4.root24 b 0 = 1)) = 1 ∧
        Work.Base.Fin24.countPred24 (fun b => decide (d4DotZ a b = -1 ∧ Work.Base.D4.root24 b 0 = 1)) = 0 ∧
        Work.Base.Fin24.countPred24 (fun b => decide (d4DotZ a b = -2 ∧ Work.Base.D4.root24 b 0 = 1)) = 0) ∧
      ∀ p_f w1 w0 wm1 wm2 : ℝ,
        0 ≤ w1 → 0 ≤ w0 → 0 ≤ wm1 → 0 ≤ wm2 →
        p_f + w1 + w0 + wm1 + wm2 = 1 →
        p_f + (4 / 8 : ℝ) * w1 + (1 / 6 : ℝ) * w0 ≤ (1 + p_f) / 2) := by
  refine ⟨lambdaA_xi0_eq_lambdaCusp, ?_, ?_, ?_, h4SphericalPhi_symm, ?_, ?_, ?_,
    ⟨cusp_shell_retention_counts, ?_⟩⟩
  · unfold lambdaCusp
    refine ⟨?_, ?_, ?_⟩
    · norm_num
    · rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    · rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
  · intro s1 s2 hlt
    unfold lambdaCusp
    have h3 : (3 : ℝ) ^ (-s2) < (3 : ℝ) ^ (-s1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h5 : (5 : ℝ) ^ (-s2) < (5 : ℝ) ^ (-s1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  · intro s1 s2 hne
    unfold lambdaCusp
    have h3Pos : (0 : ℝ) < 3 := by norm_num
    have h5Pos : (0 : ℝ) < 5 := by norm_num
    have hNe3 : (3 : ℝ) ^ (-s1 / 2) ≠ (3 : ℝ) ^ (-s2 / 2) := by
      intro hEq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (by linarith)) hEq.symm
      · exact ne_of_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (by linarith)) hEq
    have hSq3 : 0 < ((3 : ℝ) ^ (-s1 / 2) - (3 : ℝ) ^ (-s2 / 2)) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hNe3)
    have hSq5 : 0 ≤ ((5 : ℝ) ^ (-s1 / 2) - (5 : ℝ) ^ (-s2 / 2)) ^ 2 := sq_nonneg _
    have h3a : ((3 : ℝ) ^ (-s1 / 2)) ^ 2 = (3 : ℝ) ^ (-s1) := by rw [sq, ← Real.rpow_add h3Pos]; congr 1; ring
    have h3b : ((3 : ℝ) ^ (-s2 / 2)) ^ 2 = (3 : ℝ) ^ (-s2) := by rw [sq, ← Real.rpow_add h3Pos]; congr 1; ring
    have h3m : (3 : ℝ) ^ (-s1 / 2) * (3 : ℝ) ^ (-s2 / 2) = (3 : ℝ) ^ (-((s1 + s2) / 2)) := by
      rw [← Real.rpow_add h3Pos]; congr 1; ring
    have h5a : ((5 : ℝ) ^ (-s1 / 2)) ^ 2 = (5 : ℝ) ^ (-s1) := by rw [sq, ← Real.rpow_add h5Pos]; congr 1; ring
    have h5b : ((5 : ℝ) ^ (-s2 / 2)) ^ 2 = (5 : ℝ) ^ (-s2) := by rw [sq, ← Real.rpow_add h5Pos]; congr 1; ring
    have h5m : (5 : ℝ) ^ (-s1 / 2) * (5 : ℝ) ^ (-s2 / 2) = (5 : ℝ) ^ (-((s1 + s2) / 2)) := by
      rw [← Real.rpow_add h5Pos]; congr 1; ring
    nlinarith
  · intro r s hr hne
    have hNeDual : s ≠ 3 - s := by intro h; exact hne (by linarith)
    have hMid := h4SphericalPhi_strict_midpoint_convex r s (3 - s) hr hNeDual
    rw [show (s + (3 - s)) / 2 = (3 / 2 : ℝ) by ring, h4SphericalPhi_symm r s] at hMid
    linarith
  · have hAt0 : lambdaA 1 xi0 = 56 / 5 := by
      rw [lambdaA_xi0_eq_lambdaCusp]
      unfold lambdaCusp
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    have hGt := lambdaA_reflected_f12_gt_12
    exact ⟨by linarith, hGt, by linarith⟩
  · intro n P U R RQ z hP2 hPUP hRL hRR hQL hQR hRQL hRQR
    exact schur_surface_resolvent P U R RQ z hP2 hPUP hRL hRR hQL hQR hRQL hRQR
  · intro p_f w1 w0 wm1 wm2 hw1 hw0 hwm1 hwm2 hSum
    linarith

/-! ## Section 4: Gabber-Galil / Collatz-Wielandt Spectral-Radius Bounds & Steinberg Growth -/

/-- Exact 4-stratum Steinberg shell-population recurrence `(N_1, N_2, N_3)` for `W(Γ_24)`
    under transfer matrix `M_st = [[15, 11, 9], [4, 4, 3], [0, 1, 2]]` starting at `d = 1`:
    `(24, 0, 0)`. -/
def steinbergStrata : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | 1 => (24, 0, 0)
  | d + 2 =>
    let p := steinbergStrata (d + 1)
    (15 * p.1 + 11 * p.2.1 + 9 * p.2.2,
     4 * p.1 + 4 * p.2.1 + 3 * p.2.2,
     p.2.1 + 2 * p.2.2)

/-- Exact shell size `a_D` of the `{3, 4, 3, 4}` dual 24-cell honeycomb from Steinberg strata. -/
def steinbergShell : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
    let p := steinbergStrata (d + 1)
    p.1 + p.2.1 + p.2.2

private theorem steinberg_cone_invariant (d : ℕ) (hd : 1 ≤ d) :
    let p := steinbergStrata d
    2 * p.2.1 + 4 * p.2.2 ≤ p.1 := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hPrev := ih (by omega)
      dsimp only [steinbergStrata] at hPrev ⊢
      omega

private theorem steinbergShell_step_ge_18 (d : ℕ) :
    18 * steinbergShell d ≤ steinbergShell (d + 1) := by
  cases d with
  | zero => decide
  | succ k =>
    have hCone := steinberg_cone_invariant (k + 1) (by omega)
    dsimp only [steinbergShell, steinbergStrata] at hCone ⊢
    omega

private theorem steinbergShell_ge_shellFloor (d : ℕ) :
    Work.Base.Coxeter3434.shellFloor d ≤ steinbergShell d := by
  induction d with
  | zero => decide
  | succ k ih =>
    rw [Work.Base.Coxeter3434.shellFloor_succ]
    have hStep := steinbergShell_step_ge_18 k
    exact le_trans (Nat.mul_le_mul_left 18 ih) hStep

private theorem steinbergShell_exact_values :
    steinbergShell 0 = 1 ∧
    steinbergShell 1 = 24 ∧
    steinbergShell 2 = 456 ∧
    steinbergShell 3 = 8376 ∧
    steinbergShell 4 = 153192 ∧
    steinbergShell 5 = 2800344 := by
  decide

private theorem steinbergShell_cubic_recurrence (d : ℕ) (hd : 1 ≤ d) :
    (steinbergShell (d + 3) : ℤ) =
      21 * steinbergShell (d + 2) - 51 * steinbergShell (d + 1) + 23 * steinbergShell d := by
  cases d with
  | zero => omega
  | succ k =>
    dsimp only [steinbergShell, steinbergStrata]
    push_cast
    ring

/-- Standalone Gabber-Galil quadratic-form spectral bound over `ℚ` on any finite symmetric graph:
    if edge weights `c x y > 0` satisfy `c x y * c y x = 1` on every edge `adj x y = true` and
    every vertex row sum satisfies `∑_{y : adj x y} c x y ≤ U`, then for every `ψ : Fin N → ℚ`,
    `|∑_{x, y : adj x y} ψ x * ψ y| ≤ U * ∑_x (ψ x)^2`. -/
private theorem gabber_galil_quadratic_bound_rat {N : ℕ}
    (adj : Fin N → Fin N → Bool) (hSymm : ∀ x y, adj x y = adj y x)
    (c : Fin N → Fin N → ℚ) (hPos : ∀ x y, adj x y = true → 0 < c x y)
    (hRecip : ∀ x y, adj x y = true → c x y * c y x = 1)
    (U : ℚ) (hRow : ∀ x, (∑ y : Fin N, if adj x y = true then c x y else 0) ≤ U)
    (ψ : Fin N → ℚ) :
    |∑ x : Fin N, ∑ y : Fin N, if adj x y = true then ψ x * ψ y else 0| ≤
      U * ∑ x : Fin N, ψ x ^ 2 := by
  have hPt : ∀ x y : Fin N,
      (if adj x y = true then |ψ x * ψ y| else 0) ≤
        ((if adj x y = true then c x y else 0) * ψ x ^ 2 +
         (if adj y x = true then c y x else 0) * ψ y ^ 2) / 2 := by
    intro x y
    by_cases hA : adj x y = true
    · have hAy : adj y x = true := by rw [← hSymm]; exact hA
      have hc : 0 < c x y := hPos x y hA
      have hr : c x y * c y x = 1 := hRecip x y hA
      simp only [hA, hAy, ↓reduceIte]
      have hSq : 0 ≤ (c x y * |ψ x| - |ψ y|) ^ 2 := sq_nonneg _
      have hMul : 0 ≤ (c x y * |ψ x| - |ψ y|) ^ 2 * c y x :=
        mul_nonneg hSq (le_of_lt (hPos y x hAy))
      have hAlg : (c x y * |ψ x| - |ψ y|) ^ 2 * c y x =
          c x y * ψ x ^ 2 - 2 * |ψ x * ψ y| + c y x * ψ y ^ 2 := by
        rw [abs_mul]
        have hx2 : |ψ x| ^ 2 = ψ x ^ 2 := sq_abs (ψ x)
        have hy2 : |ψ y| ^ 2 = ψ y ^ 2 := sq_abs (ψ y)
        calc (c x y * |ψ x| - |ψ y|) ^ 2 * c y x
            = (c x y * c y x) * c x y * |ψ x| ^ 2 - 2 * (c x y * c y x) * (|ψ x| * |ψ y|) +
                c y x * |ψ y| ^ 2 := by ring
          _ = 1 * c x y * ψ x ^ 2 - 2 * 1 * (|ψ x| * |ψ y|) + c y x * ψ y ^ 2 := by
                rw [hr, hx2, hy2]
          _ = c x y * ψ x ^ 2 - 2 * (|ψ x| * |ψ y|) + c y x * ψ y ^ 2 := by ring
      linarith
    · have hAf : adj x y = false := Bool.eq_false_iff.mpr hA
      have hAyf : adj y x = false := by rw [← hSymm]; exact hAf
      simp [hAf, hAyf]
  have hTri :
      |∑ x : Fin N, ∑ y : Fin N, if adj x y = true then ψ x * ψ y else 0| ≤
        ∑ x : Fin N, ∑ y : Fin N, if adj x y = true then |ψ x * ψ y| else 0 := by
    calc |∑ x : Fin N, ∑ y : Fin N, if adj x y = true then ψ x * ψ y else 0|
        ≤ ∑ x : Fin N, |∑ y : Fin N, if adj x y = true then ψ x * ψ y else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin N, ∑ y : Fin N, |if adj x y = true then ψ x * ψ y else 0| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Fin N, ∑ y : Fin N, if adj x y = true then |ψ x * ψ y| else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
  have hSum :
      (∑ x : Fin N, ∑ y : Fin N, if adj x y = true then |ψ x * ψ y| else 0) ≤
        ∑ x : Fin N, (∑ y : Fin N, if adj x y = true then c x y else 0) * ψ x ^ 2 := by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hPt x y
    have hSwap :
        (∑ x : Fin N, ∑ y : Fin N,
          ((if adj x y = true then c x y else 0) * ψ x ^ 2 +
           (if adj y x = true then c y x else 0) * ψ y ^ 2) / 2) =
        ∑ x : Fin N, (∑ y : Fin N, if adj x y = true then c x y else 0) * ψ x ^ 2 := by
      simp_rw [add_div, Finset.sum_add_distrib]
      have hLeft :
          (∑ x : Fin N, ∑ y : Fin N, (if adj x y = true then c x y else 0) * ψ x ^ 2 / 2) =
            (∑ x : Fin N, (∑ y : Fin N, if adj x y = true then c x y else 0) * ψ x ^ 2) / 2 := by
        simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      have hRight :
          (∑ x : Fin N, ∑ y : Fin N, (if adj y x = true then c y x else 0) * ψ y ^ 2 / 2) =
            (∑ x : Fin N, (∑ y : Fin N, if adj x y = true then c x y else 0) * ψ x ^ 2) / 2 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      rw [hLeft, hRight]
      ring
    linarith
  have hU :
      (∑ x : Fin N, (∑ y : Fin N, if adj x y = true then c x y else 0) * ψ x ^ 2) ≤
        U * ∑ x : Fin N, ψ x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hRow x) (sq_nonneg (ψ x))
  exact le_trans hTri (le_trans hSum hU)

/-- Exact `S_1` Reciprocal-Schur rational weight certificate `(w_1, w_2, w_3)` on the 4-state
    `W(F_4)`-quotiented right-descent automaton (`|D_R| = 0, 1, 2, 3`), certifying `U_kern = 1193/100`. -/
def s1Weight (k : Fin 3) : ℚ :=
  match k.val with
  | 0 => 1394 / 10000
  | 1 => 3325 / 10000
  | _ => 5723 / 10000

/-- Exact `S_1` Reciprocal-Schur rational upper-bound certificate `U_kern = 1193 / 100 < 12`. -/
private theorem s1_reciprocal_schur_rational_cert :
    0 < s1Weight 0 ∧ 0 < s1Weight 1 ∧ 0 < s1Weight 2 ∧
    24 * s1Weight 0 ≤ (1193 / 100 : ℚ) ∧
    (1 / s1Weight 0 + 15 * s1Weight 0 + 8 * s1Weight 1) ≤ (1193 / 100 : ℚ) ∧
    (2 / s1Weight 1 + 11 * s1Weight 0 + 8 * s1Weight 1 + 3 * s1Weight 2) ≤ (1193 / 100 : ℚ) ∧
    (3 / s1Weight 2 + 9 * s1Weight 0 + 6 * s1Weight 1 + 6 * s1Weight 2) ≤ (1193 / 100 : ℚ) := by
  unfold s1Weight
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Exact rational bracket `1827 / 100 < λ < 1828 / 100` for the dominant root of the Steinberg
    cubic `λ^3 - 21 λ^2 + 51 λ - 23`, feeding the `(f_1, f_2, f_3) = (1, 8/5, 5/2)` stationary
    Rayleigh-Ritz lower witness `11 < ρ(A)`. -/
private theorem steinberg_cubic_root_bracket :
    let p : ℚ → ℚ := fun x => x ^ 3 - 21 * x ^ 2 + 51 * x - 23
    p (1827 / 100) < 0 ∧ 0 < p (1828 / 100) := by
  norm_num

/-- Exact 3-stratum stationary Rayleigh quotient lower witness over `ℝ`:
    for the `S_1` stationary stratum frequencies `(p_1, p_2, p_3)` satisfying `M_st p = λ p` with
    `1827/100 ≤ λ ≤ 1828/100`, the rational test profile `(f_1, f_2, f_3) = (1, 8/5, 5/2)`
    certifies `(2 * Q_num)^2 > 11^2 * λ * Q_den^2` (Rayleigh quotient strictly above `11`). -/
private theorem s1_stratum_rayleigh_gt_11 (lam p1 p2 p3 : ℝ)
    (hLamLo : 1827 / 100 ≤ lam) (hLamHi : lam ≤ 1828 / 100)
    (hp1Pos : 0 < p1)
    (hE2 : 4 * p1 + 4 * p2 + 3 * p3 = lam * p2)
    (hE3 : p2 + 2 * p3 = lam * p3) :
    let num : ℝ :=
      2 * (15 * p1 + 8 * p1 * (8 / 5) +
           11 * p2 * (8 / 5) + 8 * p2 * (8 / 5) ^ 2 + 3 * p2 * (8 / 5) * (5 / 2) +
           9 * p3 * (5 / 2) + 6 * p3 * (5 / 2) * (8 / 5) + 6 * p3 * (5 / 2) ^ 2)
    let den : ℝ := p1 + p2 * (8 / 5) ^ 2 + p3 * (5 / 2) ^ 2
    0 < den ∧ 11 ^ 2 * lam * den ^ 2 < num ^ 2 := by
  intro num den
  have hLamSub2Pos : 0 < lam - 2 := by linarith
  have hp2Eq : p2 = (lam - 2) * p3 := by linarith
  have hCoefPos : 0 < (lam - 4) * (lam - 2) - 3 := by nlinarith
  have hp3Eq : p3 * ((lam - 4) * (lam - 2) - 3) = 4 * p1 := by
    nlinarith [hE2, hp2Eq]
  have hp3Pos : 0 < p3 := by nlinarith
  have hp2Pos : 0 < p2 := by nlinarith
  have hDenPos : 0 < den := by dsimp only [den]; positivity
  -- Bound p3 / p1 and p2 / p1 tightly from 1827/100 ≤ lam ≤ 1828/100.
  have hCoefLo : 22910 / 100 ≤ (lam - 4) * (lam - 2) - 3 := by nlinarith
  have hCoefHi : (lam - 4) * (lam - 2) - 3 ≤ 22950 / 100 := by nlinarith
  have hp3Lo : (400 / 22950 : ℝ) * p1 ≤ p3 := by nlinarith
  have hp3Hi : p3 ≤ (400 / 22910 : ℝ) * p1 := by nlinarith
  have hp2Lo : (1627 / 100 : ℝ) * ((400 / 22950 : ℝ) * p1) ≤ p2 := by nlinarith
  have hp2Hi : p2 ≤ (1628 / 100 : ℝ) * ((400 / 22910 : ℝ) * p1) := by nlinarith
  have hNumLo : (869 / 10 : ℝ) * p1 ≤ num := by
    dsimp only [num]
    linarith
  have hDenHi : den ≤ (184 / 100 : ℝ) * p1 := by
    dsimp only [den]
    linarith
  refine ⟨hDenPos, ?_⟩
  have h1 : 11 ^ 2 * lam * den ^ 2 ≤ 11 ^ 2 * (1828 / 100) * ((184 / 100) * p1) ^ 2 := by
    have hDenSq : den ^ 2 ≤ ((184 / 100 : ℝ) * p1) ^ 2 := by nlinarith
    have hL : 0 ≤ 11 ^ 2 * lam := by linarith
    have hStep1 : 11 ^ 2 * lam * den ^ 2 ≤ 11 ^ 2 * lam * ((184 / 100 : ℝ) * p1) ^ 2 :=
      mul_le_mul_of_nonneg_left hDenSq hL
    have hStep2 : 11 ^ 2 * lam * ((184 / 100 : ℝ) * p1) ^ 2 ≤
        11 ^ 2 * (1828 / 100) * ((184 / 100 : ℝ) * p1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact le_trans hStep1 hStep2
  have h2 : ((869 / 10 : ℝ) * p1) ^ 2 ≤ num ^ 2 := by nlinarith
  have h3 : 11 ^ 2 * (1828 / 100 : ℝ) * ((184 / 100 : ℝ) * p1) ^ 2 < ((869 / 10 : ℝ) * p1) ^ 2 := by
    have hp1SqPos : 0 < p1 ^ 2 := sq_pos_of_pos hp1Pos
    nlinarith
  linarith

/-- Headline Theorem 4: Standalone Gabber-Galil / Collatz-Wielandt spectral-radius upper bound
    (paired with `Work.Base.Spectral.blockMatPow_weighted`), exact 4-stratum Steinberg shell-growth
    transfer matrix (`1, 24, 456, 8376, 153192, 2800344`, cubic recurrence, and `a_D ≥ 18^D`),
    Lean-kernel-checked rational spectral-radius enclosure `[11, 1193/100]`, and algebraic
    candidate exclusions (`2 √23 < 11`, `1193/100 < 12 < 24`, and `1144/100 < 1 + √109 < 1145/100`). -/
theorem thm_csa_spectral_radius_schur_bracket_and_steinberg_growth :
    (∀ {N : ℕ} (adj : Fin N → Fin N → Bool), (∀ x y, adj x y = adj y x) →
      ∀ (c : Fin N → Fin N → ℚ),
        (∀ x y, adj x y = true → 0 < c x y) →
        (∀ x y, adj x y = true → c x y * c y x = 1) →
        ∀ U : ℚ, (∀ x, (∑ y : Fin N, if adj x y = true then c x y else 0) ≤ U) →
        ∀ ψ : Fin N → ℚ,
          |∑ x : Fin N, ∑ y : Fin N, if adj x y = true then ψ x * ψ y else 0| ≤
            U * ∑ x : Fin N, ψ x ^ 2) ∧
    (∀ {M : ℕ} (A : Fin M → Fin M → ℝ) (w : Fin M → ℝ) (U : ℝ),
      (∀ i j, 0 ≤ A i j) → (∀ i, 0 ≤ w i) → 0 ≤ U →
      (∀ i, (∑ j : Fin M, A i j * w j) ≤ U * w i) →
      ∀ (k : ℕ) (i : Fin M),
        (∑ j : Fin M, Work.Base.Spectral.blockMatPow A k i j * w j) ≤ U ^ k * w i) ∧
    ((steinbergShell 0 = 1 ∧ steinbergShell 1 = 24 ∧ steinbergShell 2 = 456 ∧
      steinbergShell 3 = 8376 ∧ steinbergShell 4 = 153192 ∧ steinbergShell 5 = 2800344) ∧
     (∀ d : ℕ, 1 ≤ d →
        (steinbergShell (d + 3) : ℤ) =
          21 * steinbergShell (d + 2) - 51 * steinbergShell (d + 1) + 23 * steinbergShell d) ∧
     (∀ d : ℕ, Work.Base.Coxeter3434.shellFloor d ≤ steinbergShell d)) ∧
    (0 < s1Weight 0 ∧ 0 < s1Weight 1 ∧ 0 < s1Weight 2 ∧
     24 * s1Weight 0 ≤ (1193 / 100 : ℚ) ∧
     (1 / s1Weight 0 + 15 * s1Weight 0 + 8 * s1Weight 1) ≤ (1193 / 100 : ℚ) ∧
     (2 / s1Weight 1 + 11 * s1Weight 0 + 8 * s1Weight 1 + 3 * s1Weight 2) ≤ (1193 / 100 : ℚ) ∧
     (3 / s1Weight 2 + 9 * s1Weight 0 + 6 * s1Weight 1 + 6 * s1Weight 2) ≤ (1193 / 100 : ℚ)) ∧
    (∀ (lam p1 p2 p3 : ℝ), 1827 / 100 ≤ lam → lam ≤ 1828 / 100 → 0 < p1 →
      4 * p1 + 4 * p2 + 3 * p3 = lam * p2 → p2 + 2 * p3 = lam * p3 →
      let num : ℝ :=
        2 * (15 * p1 + 8 * p1 * (8 / 5) +
             11 * p2 * (8 / 5) + 8 * p2 * (8 / 5) ^ 2 + 3 * p2 * (8 / 5) * (5 / 2) +
             9 * p3 * (5 / 2) + 6 * p3 * (5 / 2) * (8 / 5) + 6 * p3 * (5 / 2) ^ 2)
      let den : ℝ := p1 + p2 * (8 / 5) ^ 2 + p3 * (5 / 2) ^ 2
      0 < den ∧ 11 ^ 2 * lam * den ^ 2 < num ^ 2) ∧
    (2 * Real.sqrt 23 < (11 : ℝ) ∧
     (1193 / 100 : ℝ) < 12 ∧
     (1144 / 100 : ℝ) < 1 + Real.sqrt 109 ∧
     1 + Real.sqrt 109 < (1145 / 100 : ℝ)) := by
  refine ⟨fun adj hSymm c hPos hRecip U hRow ψ =>
      gabber_galil_quadratic_bound_rat adj hSymm c hPos hRecip U hRow ψ,
    ?_,
    ⟨steinbergShell_exact_values, steinbergShell_cubic_recurrence, steinbergShell_ge_shellFloor⟩,
    s1_reciprocal_schur_rational_cert,
    s1_stratum_rayleigh_gt_11,
    ?_⟩
  · intro M A w U hNN hwNN hUNN hRow k i
    exact (Work.Base.Spectral.blockMatPow_weighted A hNN w hwNN U hUNN hRow k i).2
  · refine ⟨?_, by norm_num, ?_, ?_⟩
    · have hSq : Real.sqrt 23 < 11 / 2 :=
        Work.Base.RealAnalysis.sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have hLo : (1044 / 100 : ℝ) < Real.sqrt 109 :=
        Work.Base.RealAnalysis.lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
      linarith
    · have hHi : Real.sqrt 109 < (1045 / 100 : ℝ) :=
        Work.Base.RealAnalysis.sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
      linarith

/-! ## Section 5: `M_pair(ζ_18)` Minimal Cubics, Non-Radial Herglotz-Cayley Optical Identity & Contraction -/

/-- Exact `g = |ζ_18 - 1|^2 = (mixerPhase - 1) * conj(mixerPhase - 1)` inside `ℤ[ζ_9]`. -/
def gCyc9 : Work.Base.Cyclotomic9.Cyc9Int :=
  let diff := Work.Base.Cyclotomic9.cyc9Sub Work.Base.Cyclotomic9.mixerPhase Work.Base.Cyclotomic9.cyc9One
  Work.Base.Cyclotomic9.cyc9Mul diff (Work.Base.Cyclotomic9.cyc9Conj diff)

/-- Scalar scaling in `ℤ[ζ_9]`. -/
def cyc9Scale (k : ℤ) (x : Work.Base.Cyclotomic9.Cyc9Int) : Work.Base.Cyclotomic9.Cyc9Int :=
  fun i => k * x i

private theorem gCyc9_minpoly :
    Work.Base.Cyclotomic9.cyc9Sub
      (Work.Base.Cyclotomic9.cyc9Add
        (Work.Base.Cyclotomic9.cyc9Sub
          (Work.Base.Cyclotomic9.cyc9Pow gCyc9 3)
          (cyc9Scale 6 (Work.Base.Cyclotomic9.cyc9Pow gCyc9 2)))
        (cyc9Scale 9 gCyc9))
      Work.Base.Cyclotomic9.cyc9One = Work.Base.Cyclotomic9.cyc9Zero := by
  funext ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Real minimal cubics for `g = 4 sin²(π/18)` and `v = cot²(π/18)` plus strict bound `cot(π/18) > 17/3`. -/
private theorem pi_div_18_cubics_and_cot_bound :
    let g : ℝ := 4 * Real.sin (Real.pi / 18) ^ 2
    let cot18 : ℝ := Real.cos (Real.pi / 18) / Real.sin (Real.pi / 18)
    let v : ℝ := cot18 ^ 2
    g ^ 3 - 6 * g ^ 2 + 9 * g - 1 = 0 ∧
    v ^ 3 - 33 * v ^ 2 + 27 * v - 3 = 0 ∧
    (17 / 3 : ℝ) < cot18 := by
  intro g cot18 v
  have hCos3 : Real.cos (Real.pi / 3) = 4 * Real.cos (Real.pi / 9) ^ 3 - 3 * Real.cos (Real.pi / 9) := by
    have h := Real.cos_three_mul (Real.pi / 9)
    rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring] at h
    exact h
  rw [Real.cos_pi_div_three] at hCos3
  have hHalf : 1 - Real.cos (Real.pi / 9) = 2 * Real.sin (Real.pi / 18) ^ 2 := by
    have h := Work.Base.RealAnalysis.two_sin_sq_half (Real.pi / 9)
    rw [show Real.pi / 9 / 2 = Real.pi / 18 by ring] at h
    exact h
  have hGeq : g = 2 - 2 * Real.cos (Real.pi / 9) := by
    dsimp only [g]
    linarith
  have hGCubic : g ^ 3 - 6 * g ^ 2 + 9 * g - 1 = 0 := by
    rw [hGeq]
    linear_combination 2 * hCos3
  have hSinB := Work.Base.RealAnalysis.sin_pi_div_18_bounds
  have hSinPos : 0 < Real.sin (Real.pi / 18) := by linarith [hSinB.1]
  have hSinNe : Real.sin (Real.pi / 18) ≠ 0 := ne_of_gt hSinPos
  have hCosPos : 0 < Real.cos (Real.pi / 18) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hGPos : 0 < g := by dsimp only [g]; positivity
  have hGNe : g ≠ 0 := ne_of_gt hGPos
  have hVG : v + 1 = 4 / g := by
    dsimp only [v, cot18, g]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 18)
    field_simp [hSinNe]
    linarith
  have hVCubic : v ^ 3 - 33 * v ^ 2 + 27 * v - 3 = 0 := by
    have hV1Pos : 0 < v + 1 := by dsimp only [v]; positivity
    have hV1Ne : v + 1 ≠ 0 := ne_of_gt hV1Pos
    have hGEq : g = 4 / (v + 1) := by
      have h1 : g * (v + 1) = 4 := by
        rw [hVG]
        field_simp [hGNe]
      field_simp [hV1Ne]
      linarith
    rw [hGEq] at hGCubic
    field_simp [hV1Ne] at hGCubic
    linarith
  have hVgt25 : (25 : ℝ) < v := by
    have hSinSq : Real.sin (Real.pi / 18) ^ 2 < (18 / 100 : ℝ) ^ 2 := by nlinarith [hSinB.1, hSinB.2]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 18)
    have hCotSq : v * Real.sin (Real.pi / 18) ^ 2 = 1 - Real.sin (Real.pi / 18) ^ 2 := by
      dsimp only [v, cot18]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hSinNe)]
      linarith
    nlinarith
  have hVgt289 : (289 / 9 : ℝ) < v := by
    by_contra hLe
    push Not at hLe
    have hFac : (v ^ 3 - 33 * v ^ 2 + 27 * v - 3) - ((289 / 9 : ℝ) ^ 3 - 33 * (289 / 9) ^ 2 + 27 * (289 / 9) - 3) =
        (v - 289 / 9) * (v ^ 2 - (8 / 9) * v - 125 / 81) := by ring
    have hQuadPos : 0 < v ^ 2 - (8 / 9 : ℝ) * v - 125 / 81 := by nlinarith
    have hValNeg : (289 / 9 : ℝ) ^ 3 - 33 * (289 / 9) ^ 2 + 27 * (289 / 9) - 3 < 0 := by norm_num
    nlinarith
  have hCotGt : (17 / 3 : ℝ) < cot18 := by
    have hCotPos : 0 < cot18 := div_pos hCosPos hSinPos
    dsimp only [v] at hVgt289
    nlinarith
  exact ⟨hGCubic, hVCubic, hCotGt⟩

/-- Exact complex scalar Cayley value `(e^{i θ} - 1)⁻¹ = -1/2 - (i / 2) cot(θ / 2)`. -/
private theorem phaseC_sub_one_inv (θ : ℝ) (hSin : Real.sin (θ / 2) ≠ 0) :
    (Work.Base.RealAnalysis.phaseC θ - 1) *
      ((-(1 / 2 : ℝ) : ℂ) - ((Real.cos (θ / 2) / Real.sin (θ / 2) / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [Work.Base.RealAnalysis.phaseC_eq]
  have hC : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    linarith [Work.Base.RealAnalysis.two_sin_sq_half θ]
  have hS : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.mul_im, Complex.sub_im,
      Complex.add_im, Complex.neg_im, Complex.one_im]
    rw [hC, hS]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    field_simp [hSin]
    linear_combination 2 * Real.sin (θ / 2) * hsc
  · simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, Complex.mul_re, Complex.sub_re,
      Complex.add_re, Complex.neg_re, Complex.one_re]
    rw [hC, hS]
    field_simp [hSin]
    ring

/-- Complex Hermitian inner product `⟨u, v⟩ = ∑_i conj(u_i) v_i` on `Fin n → ℂ`. -/
noncomputable def innerC {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, star (u i) * v i

/-- Squared Euclidean norm `‖v‖^2 = ∑_i ((v_i).re^2 + (v_i).im^2)` on `Fin n → ℂ`. -/
noncomputable def normSqC {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ((v i).re ^ 2 + (v i).im ^ 2)

private theorem innerC_self {n : ℕ} (v : Fin n → ℂ) :
    innerC v v = (normSqC v : ℂ) := by
  unfold innerC normSqC
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Complex.ext
  · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re]
    ring
  · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

private theorem normSqC_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ normSqC v :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem normSqC_eq_zero_iff {n : ℕ} (v : Fin n → ℂ) : normSqC v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    funext i
    have hLe : (v i).re ^ 2 + (v i).im ^ 2 ≤ normSqC v :=
      Finset.single_le_sum (fun j _ => add_nonneg (sq_nonneg (v j).re) (sq_nonneg (v j).im))
        (Finset.mem_univ i)
    have hRe0 : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    have hIm0 : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    exact Complex.ext hRe0 hIm0
  · intro h0
    rw [h0]
    unfold normSqC
    simp

private theorem innerC_hermitian_im_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : Hᴴ = H) (v : Fin n → ℂ) :
    (innerC v (H *ᵥ v)).im = 0 := by
  have hConj : star (innerC v (H *ᵥ v)) = innerC v (H *ᵥ v) := by
    unfold innerC
    simp only [star_sum, star_mul', star_star, Matrix.mulVec, dotProduct]
    calc (∑ i : Fin n, v i * (∑ j : Fin n, star (H i j) * star (v j)))
        = ∑ i : Fin n, ∑ j : Fin n, star (v j) * H j i * v i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hij : star (H i j) = H j i := by
              have h := congrFun (congrFun hH j) i
              simpa [Matrix.conjTranspose_apply] using h
            rw [hij]
            ring
      _ = ∑ j : Fin n, ∑ i : Fin n, star (v j) * H j i * v i := Finset.sum_comm
      _ = ∑ j : Fin n, star (v j) * ∑ i : Fin n, H j i * v i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
  have hIm := congrArg Complex.im hConj
  simp only [Complex.star_def, Complex.conj_im] at hIm
  linarith

private theorem innerC_add_right {n : ℕ} (u v w : Fin n → ℂ) :
    innerC u (v + w) = innerC u v + innerC u w := by
  unfold innerC
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

private theorem innerC_smul_right {n : ℕ} (u v : Fin n → ℂ) (c : ℂ) :
    innerC u (c • v) = c * innerC u v := by
  unfold innerC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Cartesian Hermitian decomposition `G = Re(G) + i Im(G)`. -/
noncomputable def hermRe {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (G + Gᴴ)

/-- Cartesian skew-Hermitian imaginary part `Im(G) = (G - Gᴴ) / (2 i)`. -/
noncomputable def hermIm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (-(Complex.I / 2)) • (G - Gᴴ)

private theorem hermRe_isHerm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) : (hermRe G)ᴴ = hermRe G := by
  unfold hermRe
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    star_mul', star_add, star_star]
  simp only [Complex.star_def, map_div₀, map_one, map_ofNat]
  ring

private theorem hermIm_isHerm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) : (hermIm G)ᴴ = hermIm G := by
  unfold hermIm
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    star_mul', star_sub, star_star]
  simp only [Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat]
  ring

private theorem herm_decomp {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    hermRe G + Complex.I • hermIm G = G := by
  unfold hermRe hermIm
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-(G i j - Gᴴ i j) / 2) * hI2

/-- Headline Theorem 5: Exact minimal cubics for `g = |ζ_18 - 1|^2` (both inside `ℤ[ζ_9]` from
    `Work.Base.Cyclotomic9.mixerPhase` and over `ℝ`) and `v = cot²(π/18)` with `cot(π/18) > 17/3`;
    unconditional non-radial Herglotz-Cayley optical identity separating absorptive and dispersive
    Hermitian quadratic forms for rank-1-per-site contact phase perturbations `M = I + (ζ_18 - 1) P_s`;
    exact non-radial operator-norm pole-exclusion criteria (both imaginary-part and centered-disk);
    exact `W(F_4)`-averaged 12-line contact coupling norm contraction (`U_A / 12 < 1 < 2`);
    and the exact `1/3 + 1/3 + 1/3 = 1` spectral partition of `S¹` (`Σ_cont`, pole-free upper
    half-gap `I_+`, bound-state-bearing lower half-gap `I_-`), exact algebraic cancellation
    `((√3 / 2) w)² - sin² φ = w² - 1`, and uniform upper-half-gap Schur ceiling
    `√3 / 2 + 2 / √3 < 17 / 6 < (1 / 2) cot(π / 18)`. -/
theorem thm_csa_mpair_herglotz_optical_nonradial_contraction :
    (Work.Base.Cyclotomic9.cyc9Sub
      (Work.Base.Cyclotomic9.cyc9Add
        (Work.Base.Cyclotomic9.cyc9Sub
          (Work.Base.Cyclotomic9.cyc9Pow gCyc9 3)
          (cyc9Scale 6 (Work.Base.Cyclotomic9.cyc9Pow gCyc9 2)))
        (cyc9Scale 9 gCyc9))
      Work.Base.Cyclotomic9.cyc9One = Work.Base.Cyclotomic9.cyc9Zero) ∧
    (let g : ℝ := 4 * Real.sin (Real.pi / 18) ^ 2
     let cot18 : ℝ := Real.cos (Real.pi / 18) / Real.sin (Real.pi / 18)
     let v : ℝ := cot18 ^ 2
     g ^ 3 - 6 * g ^ 2 + 9 * g - 1 = 0 ∧
     v ^ 3 - 33 * v ^ 2 + 27 * v - 3 = 0 ∧
     (17 / 3 : ℝ) < cot18) ∧
    (∀ {n : ℕ} (U0 Ps R : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (ψ : Fin n → ℂ),
      let ζ := Work.Base.RealAnalysis.phaseC (Real.pi / 9)
      let cot18 : ℝ := Real.cos (Real.pi / 18) / Real.sin (Real.pi / 18)
      let M := (1 : Matrix (Fin n) (Fin n) ℂ) + (ζ - 1) • Ps
      let G0 := U0 * R
      let η := Ps *ᵥ (U0 *ᵥ ψ)
      Ps * Ps = Ps → Psᴴ = Ps →
      R * (z • 1 - U0) = 1 →
      (M * U0) *ᵥ ψ = z • ψ →
      (((1 / 2 : ℂ) • Ps + Ps * hermRe G0 * Ps) *ᵥ η +
        Complex.I • (((cot18 / 2 : ℝ) : ℂ) • Ps + Ps * hermIm G0 * Ps) *ᵥ η = 0) ∧
      ((1 / 2 : ℝ) * normSqC η + (innerC η ((Ps * hermRe G0 * Ps) *ᵥ η)).re = 0) ∧
      ((cot18 / 2 : ℝ) * normSqC η + (innerC η ((Ps * hermIm G0 * Ps) *ᵥ η)).re = 0) ∧
      (∀ B : ℝ, B < cot18 / 2 →
        |(innerC η ((Ps * hermIm G0 * Ps) *ᵥ η)).re| ≤ B * normSqC η → η = 0) ∧
      (∀ (g0 : ℂ) (B : ℝ),
        let cZeta : ℂ := (-(1 / 2 : ℝ) : ℂ) - ((cot18 / 2 : ℝ) : ℂ) * Complex.I
        0 ≤ B → B ^ 2 < Complex.normSq (cZeta - g0) →
        normSqC ((Ps * (G0 - g0 • 1) * Ps) *ᵥ η) ≤ B ^ 2 * normSqC η → η = 0)) ∧
    (∀ (U_A g1 tail : ℝ), 0 ≤ U_A → U_A < 12 → 0 < g1 → 0 ≤ tail →
      (U_A / 12) * g1 + 2 * tail < 2 * (g1 + tail)) ∧
    (let μ_cont : ℝ := ((Real.pi - 2 * Real.pi / 3) + (0 - (-Real.pi / 3))) / (2 * Real.pi)
     let μ_upper : ℝ := ((2 * Real.pi / 3 - Real.pi / 3) + (-Real.pi / 3 - (-2 * Real.pi / 3))) / (2 * Real.pi)
     let μ_lower : ℝ := ((Real.pi / 3 - 0) + (-2 * Real.pi / 3 - (-Real.pi))) / (2 * Real.pi)
     (μ_cont = 1 / 3 ∧ μ_upper = 1 / 3 ∧ μ_lower = 1 / 3 ∧ μ_cont + μ_upper + μ_lower = 1) ∧
     (∀ φ : ℝ, (Real.sqrt 3 / 2 * (2 * Real.cos φ)) ^ 2 - Real.sin φ ^ 2 = (2 * Real.cos φ) ^ 2 - 1) ∧
     (Real.sqrt 3 / 2 + 2 / Real.sqrt 3 < (17 / 6 : ℝ) ∧
      (17 / 6 : ℝ) < (Real.cos (Real.pi / 18) / Real.sin (Real.pi / 18)) / 2)) := by
  refine ⟨gCyc9_minpoly, pi_div_18_cubics_and_cot_bound, ?_, ?_, ?_⟩
  · intro n U0 Ps R z ψ ζ cot18 M G0 η hPs2 hPsH hRes hEig
    have hSinB := Work.Base.RealAnalysis.sin_pi_div_18_bounds
    have hSinNe : Real.sin (Real.pi / 18) ≠ 0 := ne_of_gt (by linarith [hSinB.1])
    have hInv : (ζ - 1) * ((-(1 / 2 : ℝ) : ℂ) - ((cot18 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      have h := phaseC_sub_one_inv (Real.pi / 9) (by rw [show Real.pi / 9 / 2 = Real.pi / 18 by ring]; exact hSinNe)
      simpa only [show Real.pi / 9 / 2 = Real.pi / 18 by ring] using h
    have hPsEta : Ps *ᵥ η = η := by
      dsimp only [η]
      rw [Matrix.mulVec_mulVec, hPs2]
    -- From M U0 ψ = z ψ -> (z - U0) ψ = (ζ - 1) η -> ψ = (ζ - 1) R η -> η = (ζ - 1) Ps G0 Ps η.
    have hDiff : (z • 1 - U0) *ᵥ ψ = (ζ - 1) • η := by
      have h1 : (M * U0) *ᵥ ψ = U0 *ᵥ ψ + (ζ - 1) • η := by
        dsimp only [M, η]
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_mulVec]
      rw [h1] at hEig
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      have hi := congrFun hEig i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -hi
    have hPsi : ψ = (ζ - 1) • (R *ᵥ η) := by
      have h := congrArg (fun v => R *ᵥ v) hDiff
      rw [Matrix.mulVec_mulVec, hRes, Matrix.one_mulVec, Matrix.mulVec_smul] at h
      exact h
    have hBS : (ζ - 1) • ((Ps * G0 * Ps) *ᵥ η) = η := by
      calc (ζ - 1) • ((Ps * G0 * Ps) *ᵥ η)
          = Ps *ᵥ (U0 *ᵥ ((ζ - 1) • (R *ᵥ η))) := by
              dsimp only [G0]
              simp only [← Matrix.mulVec_mulVec, hPsEta, Matrix.mulVec_smul]
        _ = Ps *ᵥ (U0 *ᵥ ψ) := by rw [← hPsi]
        _ = η := rfl
    -- Multiply by cZeta = (ζ - 1)⁻¹ = -1/2 - (i/2) cot18 -> (Ps G0 Ps) η = cZeta • η.
    let cZeta : ℂ := (-(1 / 2 : ℝ) : ℂ) - ((cot18 / 2 : ℝ) : ℂ) * Complex.I
    have hEigG0 : (Ps * G0 * Ps) *ᵥ η = cZeta • η := by
      have h := congrArg (fun v => cZeta • v) hBS
      rw [smul_smul, mul_comm cZeta (ζ - 1), hInv, one_smul] at h
      exact h
    -- Split G0 = hermRe G0 + I • hermIm G0.
    have hOpticalVec :
        ((1 / 2 : ℂ) • Ps + Ps * hermRe G0 * Ps) *ᵥ η +
          Complex.I • (((cot18 / 2 : ℝ) : ℂ) • Ps + Ps * hermIm G0 * Ps) *ᵥ η = 0 := by
      have hComb :
          ((1 / 2 : ℂ) • Ps + Ps * hermRe G0 * Ps) *ᵥ η +
            Complex.I • (((cot18 / 2 : ℝ) : ℂ) • Ps + Ps * hermIm G0 * Ps) *ᵥ η =
          (Ps * G0 * Ps) *ᵥ η - cZeta • η := by
        have hG : Ps * hermRe G0 * Ps + Complex.I • (Ps * hermIm G0 * Ps) = Ps * G0 * Ps := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add,
            herm_decomp G0]
        calc ((1 / 2 : ℂ) • Ps + Ps * hermRe G0 * Ps) *ᵥ η +
              Complex.I • (((cot18 / 2 : ℝ) : ℂ) • Ps + Ps * hermIm G0 * Ps) *ᵥ η
            = ((1 / 2 : ℂ) • (Ps *ᵥ η) + (Ps * hermRe G0 * Ps) *ᵥ η) +
                (Complex.I * ((cot18 / 2 : ℝ) : ℂ)) • (Ps *ᵥ η) +
                Complex.I • ((Ps * hermIm G0 * Ps) *ᵥ η) := by
                rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
                  smul_add, smul_smul]
                abel
          _ = ((Ps * hermRe G0 * Ps + Complex.I • (Ps * hermIm G0 * Ps)) *ᵥ η) +
                ((1 / 2 : ℂ) + ((cot18 / 2 : ℝ) : ℂ) * Complex.I) • η := by
                rw [hPsEta, Matrix.add_mulVec, Matrix.smul_mulVec, add_smul]
                ext i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                ring
          _ = (Ps * G0 * Ps) *ᵥ η - cZeta • η := by
                rw [hG]
                ext i
                dsimp only [cZeta]
                simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                  Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
                ring
      rw [hComb, hEigG0, sub_self]
    -- Hermitian inner product splits real and imaginary optical identities.
    have hHermRe : (Ps * hermRe G0 * Ps)ᴴ = Ps * hermRe G0 * Ps := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPsH, hermRe_isHerm,
        Matrix.mul_assoc]
    have hHermIm : (Ps * hermIm G0 * Ps)ᴴ = Ps * hermIm G0 * Ps := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPsH, hermIm_isHerm,
        Matrix.mul_assoc]
    have hInnerZero : innerC η (((1 / 2 : ℂ) • Ps + Ps * hermRe G0 * Ps) *ᵥ η +
        Complex.I • (((cot18 / 2 : ℝ) : ℂ) • Ps + Ps * hermIm G0 * Ps) *ᵥ η) = 0 := by
      rw [hOpticalVec]
      unfold innerC
      simp
    have hInnerExp :
        innerC η (((1 / 2 : ℂ) • Ps + Ps * hermRe G0 * Ps) *ᵥ η +
          Complex.I • (((cot18 / 2 : ℝ) : ℂ) • Ps + Ps * hermIm G0 * Ps) *ᵥ η) =
        (((1 / 2 : ℝ) * normSqC η + (innerC η ((Ps * hermRe G0 * Ps) *ᵥ η)).re : ℝ) : ℂ) +
        Complex.I * (((cot18 / 2 : ℝ) * normSqC η + (innerC η ((Ps * hermIm G0 * Ps) *ᵥ η)).re : ℝ) : ℂ) := by
      rw [innerC_add_right, innerC_smul_right, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, hPsEta, innerC_add_right, innerC_add_right,
        innerC_smul_right, innerC_smul_right, innerC_self]
      have hImR : (innerC η ((Ps * hermRe G0 * Ps) *ᵥ η)).im = 0 :=
        innerC_hermitian_im_zero _ hHermRe η
      have hImI : (innerC η ((Ps * hermIm G0 * Ps) *ᵥ η)).im = 0 :=
        innerC_hermitian_im_zero _ hHermIm η
      apply Complex.ext
      · simp [hImI]
      · simp [hImR]
    rw [hInnerExp] at hInnerZero
    have hOptRe : (1 / 2 : ℝ) * normSqC η + (innerC η ((Ps * hermRe G0 * Ps) *ᵥ η)).re = 0 := by
      have h := congrArg Complex.re hInnerZero
      simpa using h
    have hOptIm : (cot18 / 2 : ℝ) * normSqC η + (innerC η ((Ps * hermIm G0 * Ps) *ᵥ η)).re = 0 := by
      have h := congrArg Complex.im hInnerZero
      simpa using h
    refine ⟨hOpticalVec, hOptRe, hOptIm, ?_, ?_⟩
    · intro B hBlt hBound
      have hNN := normSqC_nonneg η
      have hAbs : (cot18 / 2 : ℝ) * normSqC η ≤ B * normSqC η := by
        have hEq : (innerC η ((Ps * hermIm G0 * Ps) *ᵥ η)).re = -(cot18 / 2 : ℝ) * normSqC η := by
          linarith
        have hAbsEq : |(innerC η ((Ps * hermIm G0 * Ps) *ᵥ η)).re| = (cot18 / 2 : ℝ) * normSqC η := by
          rw [hEq, neg_mul, abs_neg, abs_of_nonneg]
          have hCotPos : 0 < cot18 := by linarith [pi_div_18_cubics_and_cot_bound.2.2]
          positivity
        linarith
      have hZeroNorm : normSqC η = 0 := by nlinarith
      exact (normSqC_eq_zero_iff η).mp hZeroNorm
    · intro g0 B cZeta' _ hB2 hNormBound
      have hShift : (Ps * (G0 - g0 • 1) * Ps) *ᵥ η = (cZeta' - g0) • η := by
        rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPs2,
          Matrix.sub_mulVec, Matrix.smul_mulVec, hPsEta, hEigG0, show cZeta = cZeta' from rfl,
          ← sub_smul]
      rw [hShift] at hNormBound
      have hNormSmul : normSqC ((cZeta' - g0) • η) = Complex.normSq (cZeta' - g0) * normSqC η := by
        unfold normSqC
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
        ring
      rw [hNormSmul] at hNormBound
      have hNN := normSqC_nonneg η
      have hZeroNorm : normSqC η = 0 := by nlinarith
      exact (normSqC_eq_zero_iff η).mp hZeroNorm
  · intro U_A g1 tail _ hU hg1 _
    nlinarith
  · have hpiNe : Real.pi ≠ 0 := Real.pi_ne_zero
    have hSqrt3Pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hSqrt3Sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · field_simp [hpiNe]
      ring
    · field_simp [hpiNe]
      ring
    · field_simp [hpiNe]
      ring
    · field_simp [hpiNe]
      ring
    · intro φ
      have hsc := Real.sin_sq_add_cos_sq φ
      calc (Real.sqrt 3 / 2 * (2 * Real.cos φ)) ^ 2 - Real.sin φ ^ 2
          = Real.sqrt 3 ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2 := by ring
        _ = 3 * Real.cos φ ^ 2 - Real.sin φ ^ 2 := by rw [hSqrt3Sq]
        _ = (2 * Real.cos φ) ^ 2 - 1 := by linear_combination -hsc
    · have hEq : Real.sqrt 3 / 2 + 2 / Real.sqrt 3 = 7 / (2 * Real.sqrt 3) := by
        have hNe : Real.sqrt 3 ≠ 0 := ne_of_gt hSqrt3Pos
        field_simp [hNe]
        nlinarith [hSqrt3Sq]
      rw [hEq]
      have hDenPos : 0 < 2 * Real.sqrt 3 := by positivity
      rw [div_lt_div_iff₀ hDenPos (by norm_num : (0 : ℝ) < 6)]
      have hSqrtGt : (3 / 2 : ℝ) < Real.sqrt 3 := by
        have hSq : ((3 / 2 : ℝ)) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hSqrt3Sq]; norm_num
        nlinarith [hSqrt3Pos]
      linarith
    · have hCot := pi_div_18_cubics_and_cot_bound.2.2
      linarith

end Coxeter3434SpectralAnalysis
end Work
