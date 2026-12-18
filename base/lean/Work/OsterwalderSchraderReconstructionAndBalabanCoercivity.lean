module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Work.HaarGaugeReflectionPositivityAndClusterConvergence
public import Work.InfiniteVolumeWilsonOSAndUrsellClusterAnalyticity
public import Work.UnitaryMatrixWilsonHaarDobrushinAndPeterWeyl

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Osterwalder-Schrader Hilbert Quotient, Non-Abelian Balaban Coercivity, and Continuum Mass-Gap Reduction

Scope: Four theorems pushing formalization of 4D lattice gauge theory to the exact mathematical
boundary of the continuum Yang-Mills crossover problem:
1. `thm_osterwalder_schrader_hilbert_quotient_transfer_semigroup_and_spectral_gap`: Full algebraic
   Osterwalder-Schrader reconstruction on any complex vector space `V` with a reflection-positive
   Hermitian sesquilinear form `B` and symmetric linear transfer semigroup `T`: OS Cauchy-Schwarz,
   radical characterization and `T`-invariance of the OS null space `𝒩 = {f | B f f = 0}`, the
   strictly positive-definite OS quotient pre-Hilbert space `ℋ_OS = V ⧸ 𝒩`, well-defined linear
   transfer operators `T_OS n : ℋ_OS →ₗ[ℂ] ℋ_OS` with even-step positivity, the symmetric
   contraction bound under `‖⟨x, T_OS n x⟩_OS‖ ≤ C * M^n` (`M ≤ 1`), the `C`-independent spectral
   gap and Hamiltonian gap inequality `(1 - exp(-m)) ⟨x, x⟩_OS.re ≤ (⟨x, x⟩ - ⟨x, T_OS 1 x⟩).re`
   from exponential clustering, and Euclidean-to-Lorentzian Laplace-resolvent analyticity on the
   right half-plane `{z : ℂ | -m < z.re}`.
2. `thm_su_n_small_field_wilson_quadratic_coercivity_and_axial_gauge_tree`: Constructive rooted
   spanning-tree maximal axial gauge fixing on any graph and any group `G` (unique when normalized
   at the root, setting all tree links to `1` and preserving closed-loop holonomy up to
   conjugation), paired with exact arbitrary-`N` non-Abelian `U(N)` small-field Wilson plaquette
   quadratic Hessian coercivity `(11/24) ‖X‖_F² ≤ Re Tr(I - e^{i X}) ≤ (1/2) ‖X‖_F²` for every
   Hermitian `X : Matrix (Fin N) (Fin N) ℂ` with spectral radius `≤ 1` (and hence every `X` in the
   unit Frobenius ball `‖X‖_F ≤ 1`).
3. `thm_asymptotic_freedom_running_trajectory_and_multiscale_peierls_suppression`: Exact universal
   `SU(N)` (`N ≥ 2`) 1-loop and 2-loop beta coefficients `b0 N > 0`, `b1 N > 0`, monotonic UV
   asymptotic freedom `g_1loop²(a) → 0` as `a → 0+`, exact `b = 2` blocking RG scale invariance of
   `Λ_1loop(a, g)`, explicit finite blocking step count `k_* = ⌈(g_0⁻² - g_crit⁻²) / (2 b0 log 2)⌉`
   to reach any unit-scale confinement threshold `g_crit²`, and uniform Balaban large-field Peierls
   suppression `exp(-(c_p² / g^(2 δ)))` beating every polynomial prefactor `(1 / g)^M` as `g → 0+`.
4. `thm_conditional_continuum_mass_gap_crossover_reduction`: Unified conditional reduction linking
   Theorems 1–3 with `Work.UnitaryMatrixWilsonHaarDobrushinAndPeterWeyl`: instantiation of the OS
   quotient pre-Hilbert space directly on the concrete `U(N)` Haar Wilson form, simultaneous
   small-field coercivity and axial-tree fixing, uniform physical spectral gap and uniform
   `{Re(z) > -m_*}` Laplace-resolvent analyticity along any continuum-scaling family (`a_n → 0+`,
   `β_n → ∞`) admitting effective clustering `m_eff n / (2^{k n} a n) ≥ m_* > 0`, and asymptotic
   blocking-step divergence with super-polynomial Peierls suppression along `β_n → ∞`.

Does not prove: Non-perturbative existence of a 4D continuum `SU(N)` Yang-Mills quantum field
theory, absence of a bulk phase transition across the unit-scale crossover `g ~ O(1)`, uniform
small/large-field Balaban renormalization-group stability through strong coupling, Hilbert-space
norm completion of `ℋ_OS` or Stone's self-adjoint generator construction, or verification of the
conditional clustering hypothesis `m_eff n / (2^{k n} a n) ≥ m_* > 0` for 4D Wilson lattice gauge
theory (which remains the open Clay Millennium problem).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace OsterwalderSchraderReconstructionAndBalabanCoercivity

open MeasureTheory MeasureTheory.Measure Filter
open Work.HaarGaugeReflectionPositivityAndClusterConvergence
open Work.InfiniteVolumeWilsonOSAndUrsellClusterAnalyticity
open Work.UnitaryMatrixWilsonHaarDobrushinAndPeterWeyl
open scoped ComplexConjugate Matrix Topology NNReal ENNReal

/-! ## Section 1: Osterwalder-Schrader Hilbert Quotient, Transfer Semigroup, and Spectral Gap -/

/-- A reflection-positive Hermitian sesquilinear form `B : V → V → ℂ` on a complex vector space `V`
    (conjugate-linear in the first argument, linear in the second argument). -/
structure OSHermitianForm (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Sesquilinear pairing `B f g`. -/
  form : V → V → ℂ
  /-- Reflection positivity: `0 ≤ (B f f).re`. -/
  self_re_nonneg : ∀ f : V, 0 ≤ (form f f).re
  /-- Reality on the diagonal: `(B f f).im = 0`. -/
  self_im_zero : ∀ f : V, (form f f).im = 0
  /-- Hermitian symmetry: `B f g = star (B g f)`. -/
  conj_symm : ∀ f g : V, form f g = starRingEnd ℂ (form g f)
  /-- Additivity in the first argument. -/
  add_left : ∀ f₁ f₂ g : V, form (f₁ + f₂) g = form f₁ g + form f₂ g
  /-- Conjugate homogeneity in the first argument. -/
  smul_left : ∀ (c : ℂ) (f g : V), form (c • f) g = starRingEnd ℂ c * form f g
  /-- Additivity in the second argument. -/
  add_right : ∀ f g₁ g₂ : V, form f (g₁ + g₂) = form f g₁ + form f g₂
  /-- Complex homogeneity in the second argument. -/
  smul_right : ∀ (c : ℂ) (f g : V), form f (c • g) = c * form f g

/-- A discrete linear Euclidean time-translation semigroup `T : ℕ → (V →ₗ[ℂ] V)` symmetric with
    respect to an OS reflection-positive Hermitian form `B`. -/
structure OSLinearSemigroup {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) where
  /-- Linear time-translation operator `T n : V →ₗ[ℂ] V`. -/
  step : ℕ → (V →ₗ[ℂ] V)
  /-- Identity at `n = 0`. -/
  step_zero : step 0 = LinearMap.id
  /-- Semigroup composition law `T (m + n) = T m ∘ T n`. -/
  step_add : ∀ m n : ℕ, step (m + n) = (step m).comp (step n)
  /-- OS symmetry `B (T n f) g = B f (T n g)`. -/
  step_symm : ∀ (n : ℕ) (f g : V), B.form (step n f) g = B.form f (step n g)

private lemma os_form_zero_left {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (g : V) : B.form 0 g = 0 := by
  have h := B.smul_left 0 0 g
  simpa using h

private lemma os_form_zero_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (f : V) : B.form f 0 = 0 := by
  have h := B.smul_right 0 f 0
  simpa using h

private lemma os_form_sub_left {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (f₁ f₂ g : V) :
    B.form (f₁ - f₂) g = B.form f₁ g - B.form f₂ g := by
  have hEq : f₁ - f₂ = f₁ + (-1 : ℂ) • f₂ := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [hEq, B.add_left, B.smul_left]
  simp [sub_eq_add_neg]

private lemma os_form_sub_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (f g₁ g₂ : V) :
    B.form f (g₁ - g₂) = B.form f g₁ - B.form f g₂ := by
  have hEq : g₁ - g₂ = g₁ + (-1 : ℂ) • g₂ := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [hEq, B.add_right, B.smul_right]
  simp [sub_eq_add_neg]

private lemma os_form_cauchy_schwarz {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (f g : V) :
    ‖B.form f g‖ ^ 2 ≤ (B.form f f).re * (B.form g g).re := by
  set z : ℂ := B.form f g
  set d : ℝ := (B.form f f).re
  set a : ℝ := (B.form g g).re
  set b : ℝ := ‖z‖ ^ 2
  have ha0 : 0 ≤ a := B.self_re_nonneg g
  have hb0 : 0 ≤ b := sq_nonneg _
  have hQuad : ∀ t : ℝ, 0 ≤ d + 2 * t * b + t ^ 2 * b * a := by
    intro t
    set s : ℂ := (t : ℂ) * starRingEnd ℂ z
    have hPos : 0 ≤ (B.form (f + s • g) (f + s • g)).re := B.self_re_nonneg (f + s • g)
    have hExp :
        B.form (f + s • g) (f + s • g) =
          B.form f f + s * z + starRingEnd ℂ s * starRingEnd ℂ z +
            (starRingEnd ℂ s * s) * B.form g g := by
      rw [B.add_left, B.add_right, B.add_right,
        B.smul_right, B.smul_left, B.smul_left, B.smul_right,
        B.conj_symm g f]
      ring
    have hsz : s * z = ((t * b : ℝ) : ℂ) := by
      have hNorm : starRingEnd ℂ z * z = (b : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      calc
        s * z = (t : ℂ) * (starRingEnd ℂ z * z) := by simp [s, mul_assoc]
        _ = (t : ℂ) * (b : ℂ) := by rw [hNorm]
        _ = ((t * b : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
    have hss : starRingEnd ℂ s * s = ((t ^ 2 * b : ℝ) : ℂ) := by
      have hNorm : z * starRingEnd ℂ z = (b : ℂ) := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow]
      calc
        starRingEnd ℂ s * s = ((t : ℂ) * (t : ℂ)) * (z * starRingEnd ℂ z) := by
          simp only [s, map_mul, Complex.conj_ofReal, Complex.conj_conj]
          ring
        _ = ((t ^ 2 : ℝ) : ℂ) * (b : ℂ) := by rw [hNorm, ← Complex.ofReal_mul, ← sq]
        _ = ((t ^ 2 * b : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
    have hImG : (B.form g g).im = 0 := B.self_im_zero g
    have hRe : (B.form (f + s • g) (f + s • g)).re = d + 2 * t * b + t ^ 2 * b * a := by
      rw [hExp, hsz, hss]
      have hConj : (starRingEnd ℂ s * starRingEnd ℂ z).re = t * b := by
        rw [← map_mul, hsz, Complex.conj_ofReal, Complex.ofReal_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        hConj, hImG, d, a]
      ring
    linarith
  rcases eq_or_lt_of_le ha0 with haEq | haPos
  · have hbEq : b = 0 := by
      by_contra hbNe
      have hbPos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbNe)
      have hEval := hQuad (-(d + 1) / (2 * b))
      rw [← haEq] at hEval
      have hSimp :
          d + 2 * (-(d + 1) / (2 * b)) * b + (-(d + 1) / (2 * b)) ^ 2 * b * 0 = -1 := by
        field_simp [hbPos.ne']
        ring
      linarith
    rw [hbEq, ← haEq]
    norm_num
  · have hEval := hQuad (-1 / a)
    have hSimp : d + 2 * (-1 / a) * b + (-1 / a) ^ 2 * b * a = d - b / a := by
      field_simp [haPos.ne']
      ring
    have hDiv : b / a ≤ d := by linarith
    exact (div_le_iff₀ haPos).mp hDiv

private lemma os_form_self_eq_zero_iff_radical {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (f : V) :
    B.form f f = 0 ↔ ∀ g : V, B.form f g = 0 := by
  constructor
  · intro hf g
    have hCS := os_form_cauchy_schwarz B f g
    rw [hf, Complex.zero_re, zero_mul] at hCS
    have hNorm0 : ‖B.form f g‖ = 0 := by
      have hsq : ‖B.form f g‖ ^ 2 = 0 := le_antisymm hCS (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    exact norm_eq_zero.mp hNorm0
  · intro hAll
    exact hAll f

/-- The Osterwalder-Schrader null space `𝒩 = {f : V | B.form f f = 0}` as a `ℂ`-submodule of `V`,
    equal by OS Cauchy-Schwarz to the left/right radical `{f | ∀ g, B.form f g = 0}`. -/
def osNullSpace {V : Type*} [AddCommGroup V] [Module ℂ V] (B : OSHermitianForm V) :
    Submodule ℂ V where
  carrier := {f : V | B.form f f = 0}
  zero_mem' := by exact os_form_zero_left B 0
  add_mem' := by
    intro f₁ f₂ hf₁ hf₂
    rw [Set.mem_ofPred_eq, os_form_self_eq_zero_iff_radical] at hf₁ hf₂ ⊢
    intro g
    rw [B.add_left, hf₁ g, hf₂ g, add_zero]
  smul_mem' := by
    intro c f hf
    rw [Set.mem_ofPred_eq, os_form_self_eq_zero_iff_radical] at hf ⊢
    intro g
    rw [B.smul_left, hf g, mul_zero]

/-- The physical Osterwalder-Schrader quotient pre-Hilbert space `ℋ_OS = V ⧸ osNullSpace B`. -/
abbrev OSQuotient {V : Type*} [AddCommGroup V] [Module ℂ V] (B : OSHermitianForm V) : Type _ :=
  V ⧸ osNullSpace B

private lemma osNullSpace_invariant {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : OSHermitianForm V} (T : OSLinearSemigroup B) (n : ℕ) :
    osNullSpace B ≤ (osNullSpace B).comap (T.step n) := by
  intro f hf
  change B.form (T.step n f) (T.step n f) = 0
  rw [T.step_symm]
  exact (os_form_self_eq_zero_iff_radical B f).mp hf (T.step n (T.step n f))

private lemma osQuotientInner_wellDef {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (f₁ g₁ f₂ g₂ : V)
    (hf : (osNullSpace B).quotientRel f₁ f₂) (hg : (osNullSpace B).quotientRel g₁ g₂) :
    B.form f₁ g₁ = B.form f₂ g₂ := by
  have hfSub : f₁ - f₂ ∈ osNullSpace B := (Submodule.quotientRel_def (osNullSpace B)).mp hf
  have hgSub : g₁ - g₂ ∈ osNullSpace B := (Submodule.quotientRel_def (osNullSpace B)).mp hg
  have hLeft : B.form (f₁ - f₂) g₁ = 0 := (os_form_self_eq_zero_iff_radical B (f₁ - f₂)).mp hfSub g₁
  have hRight : B.form f₂ (g₁ - g₂) = 0 := by
    rw [B.conj_symm, (os_form_self_eq_zero_iff_radical B (g₁ - g₂)).mp hgSub f₂, map_zero]
  have hDiff : B.form f₁ g₁ - B.form f₂ g₂ = B.form (f₁ - f₂) g₁ + B.form f₂ (g₁ - g₂) := by
    rw [os_form_sub_left, os_form_sub_right]
    ring
  rw [hLeft, hRight, add_zero] at hDiff
  exact sub_eq_zero.mp hDiff

/-- Strictly positive-definite Hermitian inner product induced on the OS quotient `ℋ_OS = V ⧸ 𝒩`. -/
def osQuotientInner {V : Type*} [AddCommGroup V] [Module ℂ V] (B : OSHermitianForm V) :
    OSQuotient B → OSQuotient B → ℂ :=
  Quotient.lift₂ (s₁ := (osNullSpace B).quotientRel) (s₂ := (osNullSpace B).quotientRel)
    B.form (by exact osQuotientInner_wellDef B)

/-- Well-defined linear transfer-semigroup operator `T_OS n : ℋ_OS →ₗ[ℂ] ℋ_OS` on the OS quotient
    space induced by `T.step n` via `Submodule.mapQ`. -/
def osQuotientTransfer {V : Type*} [AddCommGroup V] [Module ℂ V] {B : OSHermitianForm V}
    (T : OSLinearSemigroup B) (n : ℕ) : OSQuotient B →ₗ[ℂ] OSQuotient B :=
  Submodule.mapQ (osNullSpace B) (osNullSpace B) (T.step n) (by exact osNullSpace_invariant T n)

private lemma osQuotientInner_mk {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (f g : V) :
    osQuotientInner B (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) = B.form f g :=
  rfl

private lemma osQuotientInner_self_nonneg {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (x : OSQuotient B) :
    0 ≤ (osQuotientInner B x x).re ∧ (osQuotientInner B x x).im = 0 := by
  refine Submodule.Quotient.induction_on (osNullSpace B) x fun f => ?_
  exact ⟨B.self_re_nonneg f, B.self_im_zero f⟩

private lemma osQuotientInner_self_eq_zero_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (x : OSQuotient B) :
    osQuotientInner B x x = 0 ↔ x = 0 := by
  refine Submodule.Quotient.induction_on (osNullSpace B) x fun f => ?_
  rw [osQuotientInner_mk, Submodule.Quotient.mk_eq_zero]
  rfl

private lemma osQuotientInner_conj_symm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (x y : OSQuotient B) :
    osQuotientInner B x y = starRingEnd ℂ (osQuotientInner B y x) := by
  refine Submodule.Quotient.induction_on (osNullSpace B) x fun f => ?_
  refine Submodule.Quotient.induction_on (osNullSpace B) y fun g => ?_
  exact B.conj_symm f g

private lemma osQuotientInner_add_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (x y₁ y₂ : OSQuotient B) :
    osQuotientInner B x (y₁ + y₂) = osQuotientInner B x y₁ + osQuotientInner B x y₂ := by
  refine Submodule.Quotient.induction_on (osNullSpace B) x fun f => ?_
  refine Submodule.Quotient.induction_on (osNullSpace B) y₁ fun g₁ => ?_
  refine Submodule.Quotient.induction_on (osNullSpace B) y₂ fun g₂ => ?_
  exact B.add_right f g₁ g₂

private lemma osQuotientInner_sub_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (x y₁ y₂ : OSQuotient B) :
    osQuotientInner B x (y₁ - y₂) = osQuotientInner B x y₁ - osQuotientInner B x y₂ := by
  refine Submodule.Quotient.induction_on (osNullSpace B) x fun f => ?_
  refine Submodule.Quotient.induction_on (osNullSpace B) y₁ fun g₁ => ?_
  refine Submodule.Quotient.induction_on (osNullSpace B) y₂ fun g₂ => ?_
  exact os_form_sub_right B f g₁ g₂

private lemma osQuotientInner_smul_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (c : ℂ) (x y : OSQuotient B) :
    osQuotientInner B x (c • y) = c * osQuotientInner B x y := by
  refine Submodule.Quotient.induction_on (osNullSpace B) x fun f => ?_
  refine Submodule.Quotient.induction_on (osNullSpace B) y fun g => ?_
  exact B.smul_right c f g

private lemma osQuotientInner_cauchy_schwarz {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (x y : OSQuotient B) :
    ‖osQuotientInner B x y‖ ^ 2 ≤ (osQuotientInner B x x).re * (osQuotientInner B y y).re := by
  refine Submodule.Quotient.induction_on (osNullSpace B) x fun f => ?_
  refine Submodule.Quotient.induction_on (osNullSpace B) y fun g => ?_
  exact os_form_cauchy_schwarz B f g

private lemma osQuotientTransfer_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : OSHermitianForm V} (T : OSLinearSemigroup B) :
    osQuotientTransfer T 0 = LinearMap.id := by
  ext f
  change Submodule.Quotient.mk (T.step 0 f) = Submodule.Quotient.mk f
  rw [T.step_zero]
  rfl

private lemma osQuotientTransfer_add {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : OSHermitianForm V} (T : OSLinearSemigroup B) (m n : ℕ) :
    osQuotientTransfer T (m + n) = (osQuotientTransfer T m).comp (osQuotientTransfer T n) := by
  ext f
  change Submodule.Quotient.mk (T.step (m + n) f) = Submodule.Quotient.mk (T.step m (T.step n f))
  rw [T.step_add]
  rfl

private lemma osQuotientTransfer_symm {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : OSHermitianForm V} (T : OSLinearSemigroup B) (n : ℕ) (x y : OSQuotient B) :
    osQuotientInner B (osQuotientTransfer T n x) y =
      osQuotientInner B x (osQuotientTransfer T n y) := by
  refine Submodule.Quotient.induction_on (osNullSpace B) x fun f => ?_
  refine Submodule.Quotient.induction_on (osNullSpace B) y fun g => ?_
  exact T.step_symm n f g

private def osQuotientPreHilbertForm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) : OSPreHilbertForm (OSQuotient B) where
  inner := osQuotientInner B
  self_re_nonneg x := (osQuotientInner_self_nonneg B x).1
  self_im_zero x := (osQuotientInner_self_nonneg B x).2
  conj_symm x y := osQuotientInner_conj_symm B y x
  cauchy_schwarz := osQuotientInner_cauchy_schwarz B

private def osQuotientTransferSemigroup {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : OSHermitianForm V} (T : OSLinearSemigroup B) :
    OSTransferSemigroup (osQuotientPreHilbertForm B) where
  step n x := osQuotientTransfer T n x
  step_zero x := by rw [osQuotientTransfer_zero]; rfl
  step_add s t x := by rw [osQuotientTransfer_add]; rfl
  step_symm := osQuotientTransfer_symm T

private lemma osQuotientTransfer_even_pos {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : OSHermitianForm V} (T : OSLinearSemigroup B) (n : ℕ) (x : OSQuotient B) :
    0 ≤ (osQuotientInner B x (osQuotientTransfer T (2 * n) x)).re ∧
      (osQuotientInner B x (osQuotientTransfer T (2 * n) x)).im = 0 := by
  exact (thm_os_transfer_operator_spectral_gap_from_correlation_decay
    (osQuotientPreHilbertForm B) (osQuotientTransferSemigroup T) x).1 n

private lemma laplace_series_analytic_halfPlane
    (a : ℕ → ℂ) (R m : ℝ)
    (hBound : ∀ n : ℕ, ‖a n‖ ≤ R * Real.exp (-m * (n : ℝ))) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' n : ℕ, a n * Complex.exp (-z * (n : ℂ)))
      {z : ℂ | -m < z.re} := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  let rNN : ℝ≥0 := ⟨Real.exp m, (Real.exp_pos m).le⟩
  have hRad : (rNN : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound R fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hExpPow : (rNN : ℝ) ^ n = Real.exp (m * (n : ℝ)) := by
      change (Real.exp m) ^ n = Real.exp (m * (n : ℝ))
      rw [← Real.exp_nat_mul, mul_comm]
    rw [hExpPow]
    calc
      ‖a n‖ * Real.exp (m * (n : ℝ))
        ≤ (R * Real.exp (-m * (n : ℝ))) * Real.exp (m * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hBound n) (Real.exp_pos _).le
      _ = R * (Real.exp (-m * (n : ℝ)) * Real.exp (m * (n : ℝ))) := by ring
      _ = R * Real.exp (-m * (n : ℝ) + m * (n : ℝ)) := by rw [Real.exp_add]
      _ = R := by
          have hZ : -m * (n : ℝ) + m * (n : ℝ) = 0 := by ring
          rw [hZ, Real.exp_zero, mul_one]
  have hEqFun :
      (fun z : ℂ => ∑' n : ℕ, a n * Complex.exp (-z * (n : ℂ))) =
        fun z : ℂ => p.sum (Complex.exp (-z)) := by
    ext z
    change (∑' n : ℕ, a n * Complex.exp (-z * (n : ℂ))) =
      ∑' n : ℕ, p n (fun _ => Complex.exp (-z))
    refine tsum_congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    congr 1
    rw [mul_comm (-z) (n : ℂ), Complex.exp_nat_mul]
  rw [hEqFun]
  intro z hz
  have hMemBall : Complex.exp (-z) ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    have hNormLt : ‖Complex.exp (-z)‖ < (rNN : ℝ) := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_lt_exp.mpr (by linarith [Set.mem_ofPred_eq.mp hz])
    have hNNLt : ‖Complex.exp (-z)‖₊ < rNN := NNReal.coe_lt_coe.mp hNormLt
    have hEnormLt : ‖Complex.exp (-z)‖ₑ < (rNN : ℝ≥0∞) := by
      rw [enorm_eq_nnnorm]
      exact ENNReal.coe_lt_coe.mpr hNNLt
    exact lt_of_lt_of_le hEnormLt hRad
  have hAnalP : AnalyticAt ℂ p.sum (Complex.exp (-z)) := p.analyticOnNhd _ hMemBall
  have hAnalExp : AnalyticAt ℂ (fun w : ℂ => Complex.exp (-w)) z :=
    analyticAt_cexp.comp (analyticAt_id.neg)
  exact AnalyticAt.comp (g := p.sum) (f := fun w : ℂ => Complex.exp (-w)) hAnalP hAnalExp

/-- **Theorem 1 (Osterwalder-Schrader Hilbert Quotient, Transfer Semigroup, and Spectral Gap).**
    For any complex vector space `V`, any OS reflection-positive Hermitian sesquilinear form
    `B : OSHermitianForm V`, and any symmetric linear time-translation semigroup
    `T : OSLinearSemigroup B`:
    1. OS Cauchy-Schwarz, radical characterization `f ∈ osNullSpace B ↔ ∀ g, B.form f g = 0`, and
       `T`-invariance of the OS null space `osNullSpace B`.
    2. Strictly positive-definite Hermitian inner product `osQuotientInner B` on the physical OS
       quotient space `ℋ_OS = V ⧸ osNullSpace B` (`⟨x, x⟩_OS = 0 ↔ x = 0`, conjugate symmetry,
       linearity in the second slot, and Cauchy-Schwarz).
    3. Well-defined linear transfer-semigroup operators `T_OS n = osQuotientTransfer T n`
       satisfying `T_OS 0 = id`, `T_OS (m + n) = T_OS m ∘ T_OS n`, OS symmetry, and even-step
       positivity `0 ≤ ⟨x, T_OS (2 n) x⟩_OS.re`.
    4. OS Contraction Bound: whenever `∃ C M, M ≤ 1 ∧ ∀ n, ‖⟨x, T_OS n x⟩_OS‖ ≤ C * M^n`,
       iterated Cauchy-Schwarz forces `‖⟨x, T_OS t x⟩_OS‖ ≤ ⟨x, x⟩_OS.re` and
       `0 ≤ ⟨x, (1 - T_OS (2 * t)) x⟩_OS.re` for all `t : ℕ`.
    5. Spectral Gap and Euclidean-to-Lorentzian Laplace Resolvent Analyticity: whenever
       `m > 0` and `∃ C, ∀ n ≥ 1, ‖⟨x, T_OS n x⟩_OS‖ ≤ C * exp(-m n)`, then `C`-independently
       `‖⟨x, T_OS t x⟩_OS‖ ≤ exp(-m t) ⟨x, x⟩_OS.re` for all `t : ℕ`, the Hamiltonian gap
       inequality `(1 - exp(-m)) ⟨x, x⟩_OS.re ≤ (⟨x, x⟩_OS - ⟨x, T_OS 1 x⟩_OS).re` holds with
       `0 < 1 - exp(-m)`, and the Euclidean Laplace resolvent
       `z ↦ ∑' n, ⟨x, T_OS n x⟩_OS * exp(-z n)` is holomorphic (`AnalyticOnNhd ℂ`) on the right
       half-plane `{z : ℂ | -m < z.re}`.

    Does not prove: Cauchy completion of the pre-Hilbert quotient `ℋ_OS = V ⧸ 𝒩` into a complete
    Hilbert space, Stone's theorem or spectral-measure representation of a continuous-time
    self-adjoint Hamiltonian `H ≥ 0`, or that any particular 4D lattice gauge model satisfies the
    exponential clustering hypothesis uniformly in the continuum limit. -/
theorem thm_osterwalder_schrader_hilbert_quotient_transfer_semigroup_and_spectral_gap
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (T : OSLinearSemigroup B) :
    ((∀ f g : V, ‖B.form f g‖ ^ 2 ≤ (B.form f f).re * (B.form g g).re) ∧
      (∀ f : V, f ∈ osNullSpace B ↔ ∀ g : V, B.form f g = 0) ∧
      (∀ (n : ℕ) (f : V), f ∈ osNullSpace B → T.step n f ∈ osNullSpace B)) ∧
    ((∀ f g : V,
        osQuotientInner B (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) = B.form f g) ∧
      (∀ x : OSQuotient B,
        0 ≤ (osQuotientInner B x x).re ∧
        (osQuotientInner B x x).im = 0 ∧
        (osQuotientInner B x x = 0 ↔ x = 0)) ∧
      (∀ x y : OSQuotient B,
        osQuotientInner B x y = starRingEnd ℂ (osQuotientInner B y x)) ∧
      (∀ x y₁ y₂ : OSQuotient B,
        osQuotientInner B x (y₁ + y₂) = osQuotientInner B x y₁ + osQuotientInner B x y₂) ∧
      (∀ (c : ℂ) (x y : OSQuotient B),
        osQuotientInner B x (c • y) = c * osQuotientInner B x y) ∧
      (∀ x y : OSQuotient B,
        ‖osQuotientInner B x y‖ ^ 2 ≤
          (osQuotientInner B x x).re * (osQuotientInner B y y).re)) ∧
    (osQuotientTransfer T 0 = LinearMap.id ∧
      (∀ m n : ℕ,
        osQuotientTransfer T (m + n) = (osQuotientTransfer T m).comp (osQuotientTransfer T n)) ∧
      (∀ (n : ℕ) (x y : OSQuotient B),
        osQuotientInner B (osQuotientTransfer T n x) y =
          osQuotientInner B x (osQuotientTransfer T n y)) ∧
      (∀ (n : ℕ) (x : OSQuotient B),
        0 ≤ (osQuotientInner B x (osQuotientTransfer T (2 * n) x)).re ∧
        (osQuotientInner B x (osQuotientTransfer T (2 * n) x)).im = 0)) ∧
    (∀ x : OSQuotient B,
      (∃ C M : ℝ, M ≤ 1 ∧
        ∀ n : ℕ, ‖osQuotientInner B x (osQuotientTransfer T n x)‖ ≤ C * M ^ n) →
      ∀ t : ℕ,
        ‖osQuotientInner B x (osQuotientTransfer T t x)‖ ≤ (osQuotientInner B x x).re ∧
        0 ≤ (osQuotientInner B x (x - osQuotientTransfer T (2 * t) x)).re) ∧
    (∀ (x : OSQuotient B) (m : ℝ), 0 < m →
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        ‖osQuotientInner B x (osQuotientTransfer T n x)‖ ≤ C * Real.exp (-m * (n : ℝ))) →
      (∀ t : ℕ,
        ‖osQuotientInner B x (osQuotientTransfer T t x)‖ ≤
          Real.exp (-m * (t : ℝ)) * (osQuotientInner B x x).re) ∧
      0 < 1 - Real.exp (-m) ∧
      (1 - Real.exp (-m)) * (osQuotientInner B x x).re ≤
        (osQuotientInner B x x - osQuotientInner B x (osQuotientTransfer T 1 x)).re ∧
      AnalyticOnNhd ℂ
        (fun z : ℂ =>
          ∑' n : ℕ, osQuotientInner B x (osQuotientTransfer T n x) * Complex.exp (-z * (n : ℂ)))
        {z : ℂ | -m < z.re}) := by
  refine ⟨⟨os_form_cauchy_schwarz B, os_form_self_eq_zero_iff_radical B,
      fun n f hf => osNullSpace_invariant T n hf⟩,
    ⟨osQuotientInner_mk B,
      fun x => ⟨(osQuotientInner_self_nonneg B x).1, (osQuotientInner_self_nonneg B x).2,
        osQuotientInner_self_eq_zero_iff B x⟩,
      osQuotientInner_conj_symm B, osQuotientInner_add_right B, osQuotientInner_smul_right B,
      osQuotientInner_cauchy_schwarz B⟩,
    ⟨osQuotientTransfer_zero T, osQuotientTransfer_add T, osQuotientTransfer_symm T,
      fun n x => osQuotientTransfer_even_pos T n x⟩,
    ?_, ?_⟩
  · intro x ⟨C, M, hMle, hBound⟩
    have hCnonneg : 0 ≤ C := by
      have h0 := hBound 0
      simpa only [pow_zero, mul_one] using (norm_nonneg _).trans h0
    have hContr : ∀ t : ℕ,
        ‖osQuotientInner B x (osQuotientTransfer T t x)‖ ≤ (osQuotientInner B x x).re := by
      rcases lt_or_ge M 0 with hMneg | hMnonneg
      · have h1 := hBound 1
        simp only [pow_one] at h1
        have hCMle : C * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hCnonneg hMneg.le
        have hCM0 : C * M = 0 := le_antisymm hCMle ((norm_nonneg _).trans h1)
        have hC0 : C = 0 := (mul_eq_zero.mp hCM0).resolve_right hMneg.ne
        intro t
        have ht := hBound t
        rw [hC0, zero_mul] at ht
        exact ht.trans (osQuotientInner_self_nonneg B x).1
      · have hDecay0 : ∀ n : ℕ, 1 ≤ n →
            ‖osQuotientInner B x (osQuotientTransfer T n x)‖ ≤ C * Real.exp (-0 * (n : ℝ)) := by
          intro n _
          have hMpow : M ^ n ≤ 1 := pow_le_one₀ hMnonneg hMle
          simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using
            (hBound n).trans (mul_le_mul_of_nonneg_left hMpow hCnonneg)
        have hGap0 := (thm_os_transfer_operator_spectral_gap_from_correlation_decay
          (osQuotientPreHilbertForm B) (osQuotientTransferSemigroup T) x).2.2.2.2 0 C hDecay0
        intro t
        have hStep := hGap0.2.2.1 t
        simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul,
          osQuotientPreHilbertForm, osQuotientTransferSemigroup] using hStep
    intro t
    refine ⟨hContr t, ?_⟩
    rw [osQuotientInner_sub_right, Complex.sub_re]
    have h2t : (osQuotientInner B x (osQuotientTransfer T (2 * t) x)).re ≤
        (osQuotientInner B x x).re :=
      (Complex.re_le_norm _).trans (hContr (2 * t))
    linarith
  · intro x m hm ⟨C, hDecay⟩
    have hGap := (thm_os_transfer_operator_spectral_gap_from_correlation_decay
      (osQuotientPreHilbertForm B) (osQuotientTransferSemigroup T) x).2.2.2.2 m C hDecay
    have hAll : ∀ t : ℕ,
        ‖osQuotientInner B x (osQuotientTransfer T t x)‖ ≤
          Real.exp (-m * (t : ℝ)) * (osQuotientInner B x x).re := hGap.2.2.1
    have hOneSubPos : 0 < 1 - Real.exp (-m) := by
      have hExpLt : Real.exp (-m) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hHamGap :
        (1 - Real.exp (-m)) * (osQuotientInner B x x).re ≤
          (osQuotientInner B x x - osQuotientInner B x (osQuotientTransfer T 1 x)).re := by
      rw [Complex.sub_re]
      have hRe1 : (osQuotientInner B x (osQuotientTransfer T 1 x)).re ≤
          Real.exp (-m) * (osQuotientInner B x x).re := hGap.2.1
      linarith
    have hAnal :
        AnalyticOnNhd ℂ
          (fun z : ℂ =>
            ∑' n : ℕ, osQuotientInner B x (osQuotientTransfer T n x) * Complex.exp (-z * (n : ℂ)))
          {z : ℂ | -m < z.re} := by
      refine laplace_series_analytic_halfPlane
        (fun n => osQuotientInner B x (osQuotientTransfer T n x))
        (osQuotientInner B x x).re m fun n => ?_
      rw [mul_comm]
      exact hAll n
    exact ⟨hAll, hOneSubPos, hHamGap, hAnal⟩

/-! ## Section 2: Rooted Spanning-Tree Axial Gauge Fixing & Non-Abelian `U(N)` Wilson Coercivity -/

/-- A rooted spanning tree structure on a vertex set `V`, encoded by a parent pointer `parent`
    and a strictly decreasing `ℕ`-valued depth function to the unique root `root`. -/
structure RootedSpanningTree (V : Type*) where
  /-- Distinguished root vertex of the spanning tree. -/
  root : V
  /-- Parent pointer (`none` strictly at `root`, `some p` otherwise). -/
  parent : V → Option V
  /-- Tree depth strictly decreasing along every parent edge. -/
  depth : V → ℕ
  /-- The root has no parent. -/
  parent_root : parent root = none
  /-- Only the root has no parent. -/
  parent_none_iff : ∀ v : V, parent v = none ↔ v = root
  /-- Every parent edge strictly decreases tree depth. -/
  depth_parent_lt : ∀ v p : V, parent v = some p → depth p < depth v

/-- Primitive fuel-bounded recursion computing the axial gauge-fixing group element along the
    unique rooted tree path from `root` to `v`. -/
def axialGaugeAt {V G : Type*} [Group G] (parent : V → Option V) (U : V → V → G) :
    ℕ → V → G
  | 0, _ => 1
  | n + 1, v =>
    match parent v with
    | none => 1
    | some p => axialGaugeAt parent U n p * (U v p)⁻¹

/-- Canonical maximal axial gauge transformation `g : V → G` on a rooted spanning tree `tree`,
    setting `g tree.root = 1` and gauging every tree link `(v, parent v)` to `1`. -/
def axialGaugeTransform {V G : Type*} [Group G] (tree : RootedSpanningTree V)
    (U : V → V → G) (v : V) : G :=
  axialGaugeAt tree.parent U (tree.depth v) v

/-- Gauge-transformed link variable `U^g(u, v) = g u * U u v * (g v)⁻¹`. -/
def gaugeTransformLink {V G : Type*} [Group G] (g : V → G) (U : V → V → G) (u v : V) : G :=
  g u * U u v * (g v)⁻¹

private lemma axialGaugeAt_strong {V G : Type*} [Group G] (tree : RootedSpanningTree V)
    (U : V → V → G) :
    ∀ n : ℕ, ∀ m : ℕ, m ≤ n → ∀ v : V, tree.depth v ≤ m →
      axialGaugeAt tree.parent U m v = axialGaugeTransform tree U v := by
  intro n
  induction n with
  | zero =>
    intro m hm v hv
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    unfold axialGaugeTransform
    rw [Nat.eq_zero_of_le_zero hv]
  | succ k ih =>
    intro m hm v hv
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rcases hp : tree.parent v with _ | p
      · unfold axialGaugeTransform
        cases tree.depth v with
        | zero => simp [axialGaugeAt, hp]
        | succ _ => simp [axialGaugeAt, hp]
      · have hltp : tree.depth p < tree.depth v := tree.depth_parent_lt v p hp
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : tree.depth v ≠ 0)
        have hLeft : axialGaugeAt tree.parent U (k + 1) v =
            axialGaugeAt tree.parent U k p * (U v p)⁻¹ := by
          simp [axialGaugeAt, hp]
        have hRight : axialGaugeTransform tree U v =
            axialGaugeAt tree.parent U d p * (U v p)⁻¹ := by
          unfold axialGaugeTransform
          rw [hd]
          simp [axialGaugeAt, hp]
        rw [hLeft, hRight, ih k le_rfl p (by omega), ih d (by omega) p (by omega)]
    · exact ih m (Nat.lt_succ_iff.mp hlt) v hv

private lemma axialGaugeTransform_root {V G : Type*} [Group G]
    (tree : RootedSpanningTree V) (U : V → V → G) :
    axialGaugeTransform tree U tree.root = 1 := by
  unfold axialGaugeTransform
  cases tree.depth tree.root with
  | zero => rfl
  | succ _ => simp [axialGaugeAt, tree.parent_root]

private lemma axialGaugeTransform_parent {V G : Type*} [Group G]
    (tree : RootedSpanningTree V) (U : V → V → G) (v p : V) (hp : tree.parent v = some p) :
    axialGaugeTransform tree U v = axialGaugeTransform tree U p * (U v p)⁻¹ := by
  have hlt := tree.depth_parent_lt v p hp
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : tree.depth v ≠ 0)
  have hStep : axialGaugeTransform tree U v = axialGaugeAt tree.parent U d p * (U v p)⁻¹ := by
    unfold axialGaugeTransform
    rw [hd]
    simp [axialGaugeAt, hp]
  rw [hStep, axialGaugeAt_strong tree U d d le_rfl p (by omega)]

private lemma axialGaugeTransform_unique {V G : Type*} [Group G]
    (tree : RootedSpanningTree V) (U : V → V → G) (g : V → G)
    (hRoot : g tree.root = 1)
    (hTree : ∀ v p : V, tree.parent v = some p → gaugeTransformLink g U v p = 1) :
    g = axialGaugeTransform tree U := by
  have hByDepth : ∀ n : ℕ, ∀ v : V, tree.depth v ≤ n → g v = axialGaugeTransform tree U v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rcases hp : tree.parent v with _ | p
      · have hvR : v = tree.root := (tree.parent_none_iff v).mp hp
        rw [hvR, hRoot, axialGaugeTransform_root]
      · exfalso
        have := tree.depth_parent_lt v p hp
        omega
    | succ k ih =>
      intro v hv
      rcases hp : tree.parent v with _ | p
      · have hvR : v = tree.root := (tree.parent_none_iff v).mp hp
        rw [hvR, hRoot, axialGaugeTransform_root]
      · have hlt := tree.depth_parent_lt v p hp
        have hgp := ih p (by omega)
        have hLink := hTree v p hp
        unfold gaugeTransformLink at hLink
        have hgv : g v = g p * (U v p)⁻¹ := by
          have h1 : g v * U v p = g p := by
            calc
              g v * U v p = (g v * U v p * (g p)⁻¹) * g p := by group
              _ = 1 * g p := by rw [hLink]
              _ = g p := one_mul _
          calc
            g v = (g v * U v p) * (U v p)⁻¹ := by group
            _ = g p * (U v p)⁻¹ := by rw [h1]
        rw [hgv, hgp, axialGaugeTransform_parent tree U v p hp]
  ext v
  exact hByDepth (tree.depth v) v le_rfl

private lemma real_cos_le_quartic (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hNonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ f y := by
    intro y hy
    have hDeriv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) ((2 * t ^ (2 - 1)) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) ((4 * t ^ (4 - 1)) / 24) t :=
        (hasDerivAt_pow 4 t).div_const 24
      have hC : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
      have hComb := ((h1.sub h2).add h4).sub hC
      convert hComb using 1
      ring
    have hCont : ContinuousOn f (Set.Ici 0) :=
      (continuous_iff_continuousAt.mpr fun t => (hDeriv t).continuousAt).continuousOn
    have hDiff : DifferentiableOn ℝ f (interior (Set.Ici 0)) := fun t _ =>
      (hDeriv t).differentiableAt.differentiableWithinAt
    have hDerivNonneg : ∀ t ∈ interior (Set.Ici 0), 0 ≤ deriv f t := by
      intro t ht
      rw [interior_Ici] at ht
      rw [(hDeriv t).deriv]
      linarith [Real.sin_ge_sub_cube ht.le]
    have hMono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hCont hDiff hDerivNonneg
    have h0 : f 0 ≤ f y := hMono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy hy
    have hf0 : f 0 = 0 := by simp [f]
    linarith
  rcases le_or_gt 0 x with hx | hx
  · have h := hNonneg x hx
    dsimp only [f] at h
    linarith
  · have h := hNonneg (-x) (by linarith)
    dsimp only [f] at h
    rw [Real.cos_neg] at h
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [h2, h4] at h
    linarith

private lemma one_sub_cos_coercivity_lower {x : ℝ} (hx : |x| ≤ 1) :
    (11 / 24 : ℝ) * x ^ 2 ≤ 1 - Real.cos x := by
  have hQ := real_cos_le_quartic x
  have hxSqLe : x ^ 2 ≤ 1 := by
    have h1 : |x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa [sq_abs] using h1
  have hx4Le : x ^ 4 ≤ x ^ 2 := by
    calc
      x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hxSqLe (sq_nonneg x)
      _ = x ^ 2 := mul_one _
  linarith

private lemma one_sub_cos_coercivity_upper (x : ℝ) :
    1 - Real.cos x ≤ (1 / 2 : ℝ) * x ^ 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma matrix_exp_I_smul_mem_unitary {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X.IsHermitian) :
    NormedSpace.exp (Complex.I • X) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hStar : star (NormedSpace.exp (Complex.I • X)) = NormedSpace.exp (-(Complex.I • X)) := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      hX.eq, Complex.star_def, Complex.conj_I, neg_smul]
  rw [hStar, ← Matrix.exp_add_of_commute (Complex.I • X) (-(Complex.I • X))
    (Commute.neg_right (Commute.refl _)), add_neg_cancel, NormedSpace.exp_zero]

private lemma pi_exp_complex_apply {N : ℕ} (v : Fin N → ℂ) (j : Fin N) :
    NormedSpace.exp v j = Complex.exp (v j) := by
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

private lemma matrix_exp_I_smul_trace_re {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X.IsHermitian) :
    ((NormedSpace.exp (Complex.I • X)).trace).re = ∑ j : Fin N, Real.cos (hX.eigenvalues j) := by
  let U := hX.eigenvectorUnitary
  let u : (Matrix (Fin N) (Fin N) ℂ)ˣ := Unitary.toUnits U
  let uVal : Matrix (Fin N) (Fin N) ℂ := u
  let uInv : Matrix (Fin N) (Fin N) ℂ := (u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j : Fin N => (hX.eigenvalues j : ℂ))
  have hSpec : X = uVal * D * uInv := by
    have hS := hX.spectral_theorem
    simpa [uVal, uInv, u, U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hS
  have hIX :
      Complex.I • X =
        uVal * Matrix.diagonal (fun j : Fin N => Complex.I * (hX.eigenvalues j : ℂ)) * uInv := by
    conv_lhs => rw [hSpec]
    have hDiag : Complex.I • D =
        Matrix.diagonal (fun j : Fin N => Complex.I * (hX.eigenvalues j : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    rw [← hDiag, Matrix.mul_smul, Matrix.smul_mul]
  have hExp :
      NormedSpace.exp (Complex.I • X) =
        uVal *
          Matrix.diagonal (NormedSpace.exp (fun j : Fin N => Complex.I * (hX.eigenvalues j : ℂ))) *
          uInv := by
    rw [hIX, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hTr :
      (NormedSpace.exp (Complex.I • X)).trace =
        ∑ j : Fin N, Complex.exp (Complex.I * (hX.eigenvalues j : ℂ)) := by
    rw [hExp, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hInv : uInv * uVal = 1 := Units.inv_mul u
    rw [hInv, Matrix.one_mul, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact pi_exp_complex_apply (fun k => Complex.I * (hX.eigenvalues k : ℂ)) j
  rw [hTr, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm Complex.I (hX.eigenvalues j : ℂ), Complex.exp_ofReal_mul_I_re]

private lemma hermitian_sq_trace_eq_sum_eig_sq_and_frobenius {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X.IsHermitian) :
    (∑ j : Fin N, (hX.eigenvalues j) ^ 2) = (X * X).trace.re ∧
      (X * X).trace.re = ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 := by
  let U := hX.eigenvectorUnitary
  let u : (Matrix (Fin N) (Fin N) ℂ)ˣ := Unitary.toUnits U
  let uVal : Matrix (Fin N) (Fin N) ℂ := u
  let uInv : Matrix (Fin N) (Fin N) ℂ := (u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j : Fin N => (hX.eigenvalues j : ℂ))
  have hSpec : X = uVal * D * uInv := by
    have hS := hX.spectral_theorem
    simpa [uVal, uInv, u, U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hS
  have hInv : uInv * uVal = 1 := Units.inv_mul u
  have hEigTr : (X * X).trace = ∑ j : Fin N, ((hX.eigenvalues j : ℂ) ^ 2) := by
    have hXX : X * X = uVal * (D * D) * uInv := by
      conv_lhs => rw [hSpec]
      calc
        (uVal * D * uInv) * (uVal * D * uInv)
          = uVal * D * ((uInv * uVal) * D) * uInv := by simp [Matrix.mul_assoc]
        _ = uVal * (D * D) * uInv := by
            rw [hInv, Matrix.one_mul]
            simp [Matrix.mul_assoc]
    rw [hXX, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hPart1 : (∑ j : Fin N, (hX.eigenvalues j) ^ 2) = (X * X).trace.re := by
    rw [hEigTr, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hPart2 : (X * X).trace.re = ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 := by
    have hXXeq : X * X = Xᴴ * X := by rw [hX.eq]
    have hFrob : (X * X).trace = ∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (X i j) * X i j := by
      rw [hXXeq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        ← starRingEnd_apply]
      rw [Finset.sum_comm]
    rw [hFrob, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact ⟨hPart1, hPart2⟩

/-- **Theorem 2 (Maximal Spanning-Tree Axial Gauge Fixing & Non-Abelian `U(N)` Wilson Coercivity).**
    1. **Maximal Axial Gauge Fixing**: On any rooted spanning tree `tree : RootedSpanningTree V`,
       any group `G`, and any link field `U : V → V → G`, the explicit fuel-recursive gauge
       transformation `g = axialGaugeTransform tree U` satisfies `g tree.root = 1`, gauges every
       tree edge `(v, parent v)` (and every reverse tree edge when `U` is anti-symmetric) to `1`,
       is the unique root-normalized gauge fixing with this property, and conjugates every closed
       4-plaquette holonomy by `g a`.
    2. **Exact Non-Abelian `U(N)` Small-Field Wilson Plaquette Quadratic Coercivity**: For every
       dimension `N : ℕ` and every Hermitian Lie-algebra element `X : Matrix (Fin N) (Fin N) ℂ`
       (`hX : X.IsHermitian`):
       - `NormedSpace.exp (Complex.I • X) ∈ Matrix.unitaryGroup (Fin N) ℂ`,
       - `∑ j, (hX.eigenvalues j)^2 = (X * X).trace.re = ∑ i j, ‖X i j‖^2`,
       - `(N : ℝ) - (NormedSpace.exp (Complex.I • X)).trace.re = ∑ j, (1 - Real.cos (hX.eigenvalues j))`,
       - Unconditional quadratic upper bound `(N : ℝ) - Re Tr(e^{i X}) ≤ (1 / 2) ‖X‖_F²`,
       - Exact small-field quadratic Hessian coercivity whenever `∀ j, |hX.eigenvalues j| ≤ 1`:
         `(11 / 24) ‖X‖_F² ≤ (N : ℝ) - Re Tr(e^{i X}) ≤ (1 / 2) ‖X‖_F²`,
       - In particular, `‖X‖_F² ≤ 1` automatically forces `∀ j, |hX.eigenvalues j| ≤ 1` and hence
         the two-sided Frobenius coercivity inequality `(11 / 24) ‖X‖_F² ≤ Re Tr(I - e^{i X}) ≤ (1 / 2) ‖X‖_F²`.

    Does not prove: Lattice Faddeev-Popov Jacobian bounds for non-Abelian axial or Landau gauge
    fixing, the global Gribov-copy obstruction in covariant gauges, non-Abelian Baker-Campbell-Hausdorff
    small-field plaquette linearization across multi-link loops, or large-field Peierls contour
    integration in 4D `SU(N)` lattice gauge theory. -/
theorem thm_su_n_small_field_wilson_quadratic_coercivity_and_axial_gauge_tree
    {V G : Type*} [Group G] (tree : RootedSpanningTree V) (U : V → V → G)
    (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) (hX : X.IsHermitian) :
    (axialGaugeTransform tree U tree.root = 1 ∧
      (∀ v p : V, tree.parent v = some p →
        gaugeTransformLink (axialGaugeTransform tree U) U v p = 1) ∧
      ((∀ u v : V, U v u = (U u v)⁻¹) →
        ∀ v p : V, tree.parent v = some p →
          gaugeTransformLink (axialGaugeTransform tree U) U p v = 1) ∧
      (∀ g : V → G, g tree.root = 1 →
        (∀ v p : V, tree.parent v = some p → gaugeTransformLink g U v p = 1) →
        g = axialGaugeTransform tree U) ∧
      (∀ (g : V → G) (a b c d : V),
        gaugeTransformLink g U a b * gaugeTransformLink g U b c *
          gaugeTransformLink g U c d * gaugeTransformLink g U d a =
        g a * (U a b * U b c * U c d * U d a) * (g a)⁻¹)) ∧
    (NormedSpace.exp (Complex.I • X) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      (∑ j : Fin N, (hX.eigenvalues j) ^ 2) = (X * X).trace.re ∧
      (X * X).trace.re = ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 ∧
      (N : ℝ) - ((NormedSpace.exp (Complex.I • X)).trace).re =
        ∑ j : Fin N, (1 - Real.cos (hX.eigenvalues j)) ∧
      (N : ℝ) - ((NormedSpace.exp (Complex.I • X)).trace).re ≤
        (1 / 2 : ℝ) * ∑ j : Fin N, (hX.eigenvalues j) ^ 2 ∧
      ((∀ j : Fin N, |hX.eigenvalues j| ≤ 1) →
        (11 / 24 : ℝ) * ∑ j : Fin N, (hX.eigenvalues j) ^ 2 ≤
          (N : ℝ) - ((NormedSpace.exp (Complex.I • X)).trace).re) ∧
      ((∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 ≤ 1) →
        (∀ j : Fin N, |hX.eigenvalues j| ≤ 1) ∧
        (11 / 24 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2) ≤
          (N : ℝ) - ((NormedSpace.exp (Complex.I • X)).trace).re ∧
        (N : ℝ) - ((NormedSpace.exp (Complex.I • X)).trace).re ≤
          (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2))) := by
  have hFrob := hermitian_sq_trace_eq_sum_eig_sq_and_frobenius X hX
  have hCosTr : (N : ℝ) - ((NormedSpace.exp (Complex.I • X)).trace).re =
      ∑ j : Fin N, (1 - Real.cos (hX.eigenvalues j)) := by
    rw [matrix_exp_I_smul_trace_re X hX, Finset.sum_sub_distrib]
    simp
  have hUpper : (N : ℝ) - ((NormedSpace.exp (Complex.I • X)).trace).re ≤
      (1 / 2 : ℝ) * ∑ j : Fin N, (hX.eigenvalues j) ^ 2 := by
    rw [hCosTr, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => one_sub_cos_coercivity_upper (hX.eigenvalues j)
  have hLower : (∀ j : Fin N, |hX.eigenvalues j| ≤ 1) →
      (11 / 24 : ℝ) * ∑ j : Fin N, (hX.eigenvalues j) ^ 2 ≤
        (N : ℝ) - ((NormedSpace.exp (Complex.I • X)).trace).re := by
    intro hSpec
    rw [hCosTr, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => one_sub_cos_coercivity_lower (hSpec j)
  refine ⟨⟨axialGaugeTransform_root tree U, ?_, ?_, axialGaugeTransform_unique tree U, ?_⟩,
    ⟨matrix_exp_I_smul_mem_unitary X hX, hFrob.1, hFrob.2, hCosTr, hUpper, hLower, ?_⟩⟩
  · intro v p hp
    unfold gaugeTransformLink
    rw [axialGaugeTransform_parent tree U v p hp]
    group
  · intro hAnti v p hp
    unfold gaugeTransformLink
    rw [hAnti v p, axialGaugeTransform_parent tree U v p hp]
    group
  · intro g a b c d
    unfold gaugeTransformLink
    group
  · intro hFrobLe
    have hEigSqSum : ∑ j : Fin N, (hX.eigenvalues j) ^ 2 ≤ 1 := by
      rw [hFrob.1, hFrob.2]
      exact hFrobLe
    have hSpec : ∀ j : Fin N, |hX.eigenvalues j| ≤ 1 := by
      intro j
      have hjLe : (hX.eigenvalues j) ^ 2 ≤ ∑ k : Fin N, (hX.eigenvalues k) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin N => (hX.eigenvalues k) ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      have hSqLe1 : (hX.eigenvalues j) ^ 2 ≤ 1 := hjLe.trans hEigSqSum
      have hAbsSq : |hX.eigenvalues j| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hSqLe1
      nlinarith [abs_nonneg (hX.eigenvalues j)]
    refine ⟨hSpec, ?_, ?_⟩
    · rw [← hFrob.2, ← hFrob.1]
      exact hLower hSpec
    · rw [← hFrob.2, ← hFrob.1]
      exact hUpper

/-! ## Section 3: Asymptotic Freedom Running Trajectory & Multi-Scale Balaban Peierls Bound -/

/-- Universal 1-loop pure `SU(N)` Yang-Mills beta-function coefficient
    `b₀(N) = 11 N / (48 π²)`. -/
def ymBeta0 (N : ℕ) : ℝ :=
  (11 * (N : ℝ)) / (48 * Real.pi ^ 2)

/-- Universal 2-loop pure `SU(N)` Yang-Mills beta-function coefficient
    `b₁(N) = 34 N² / (3 (16 π²)²)`. -/
def ymBeta1 (N : ℕ) : ℝ :=
  (34 * (N : ℝ) ^ 2) / (3 * (16 * Real.pi ^ 2) ^ 2)

/-- 1-loop running squared gauge coupling `g²_{1-loop}(a) = (2 b₀(N) log(1 / (a Λ)))⁻¹`
    at lattice spacing `a ∈ (0, Λ⁻¹)`. -/
def ymRunningCouplingSq (N : ℕ) (Λ a : ℝ) : ℝ :=
  1 / (2 * ymBeta0 N * Real.log (1 / (a * Λ)))

/-- 1-loop renormalization-group invariant scale
    `Λ_{1-loop}(a, g) = a⁻¹ exp(-1 / (2 b₀(N) g²))`. -/
def ymLambdaOneLoop (N : ℕ) (a g : ℝ) : ℝ :=
  a⁻¹ * Real.exp (-1 / (2 * ymBeta0 N * g ^ 2))

/-- 1-loop inverse squared coupling after `k` successive `b = 2` RG blocking steps:
    `g_k⁻² = g₀⁻² - 2 k b₀(N) log 2`. -/
def ymBlockInvCouplingSq (N : ℕ) (invG0Sq : ℝ) (k : ℕ) : ℝ :=
  invG0Sq - 2 * (k : ℝ) * ymBeta0 N * Real.log 2

/-- Explicit finite number of `b = 2` blocking steps required to cross from UV coupling `g₀²` to
    unit-scale threshold `g_crit²`: `k_* = ⌈(g₀⁻² - g_crit⁻²) / (2 b₀(N) log 2)⌉`. -/
def ymConfinementStepCount (N : ℕ) (g0Sq gCritSq : ℝ) : ℕ :=
  Nat.ceil ((g0Sq⁻¹ - gCritSq⁻¹) / (2 * ymBeta0 N * Real.log 2))

/-- Balaban multi-scale small-field cutoff `p(g) = c_p g^(1 - δ)` (`0 < δ < 1/2`). -/
def balabanSmallFieldThreshold (c_p δ g : ℝ) : ℝ :=
  c_p * g ^ (1 - δ)

private lemma ymBeta0_pos {N : ℕ} (hN : 2 ≤ N) : 0 < ymBeta0 N := by
  unfold ymBeta0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  positivity

private lemma ymBeta1_pos {N : ℕ} (hN : 2 ≤ N) : 0 < ymBeta1 N := by
  unfold ymBeta1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  positivity

private lemma tendsto_balaban_peierls_poly_zero
    {c_p δ : ℝ} (hcp : 0 < c_p) (hδ0 : 0 < δ) (M : ℝ) :
    Tendsto (fun g : ℝ => (1 / g) ^ M * Real.exp (-(c_p ^ 2 / g ^ (2 * δ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hExpPos : 0 < 2 * δ := by linarith
  have hBPos : 0 < c_p ^ 2 := sq_pos_of_pos hcp
  have hU : Tendsto (fun g : ℝ => g ^ (-(2 * δ))) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have hBase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (M / (2 * δ)) (c_p ^ 2) hBPos).comp hU
  refine hBase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hgPos : 0 < g := hg
  simp only [Function.comp_apply]
  have hPow1 : (g ^ (-(2 * δ))) ^ (M / (2 * δ)) = (1 / g) ^ M := by
    rw [← Real.rpow_mul hgPos.le]
    have hExpEq : -(2 * δ) * (M / (2 * δ)) = -M := by
      field_simp [hExpPos.ne']
    rw [hExpEq, Real.rpow_neg hgPos.le, one_div, Real.inv_rpow hgPos.le]
  have hPow2 : -(c_p ^ 2) * g ^ (-(2 * δ)) = -(c_p ^ 2 / g ^ (2 * δ)) := by
    rw [Real.rpow_neg hgPos.le, div_eq_mul_inv]
    ring
  rw [hPow1, hPow2]

/-- **Theorem 3 (Asymptotic Freedom Running Trajectory and Multi-Scale Balaban Peierls Bound).**
    For any pure `SU(N)` gauge group (`2 ≤ N`):
    1. Exact positivity of the universal 1-loop and 2-loop beta coefficients `0 < ymBeta0 N` and
       `0 < ymBeta1 N`.
    2. Monotonic UV asymptotic freedom: for any `Λ > 0`, `ymRunningCouplingSq N Λ a` is strictly
       positive and strictly increasing in `a ∈ (0, Λ⁻¹)` and tends to `0` as `a → 0+`.
    3. Exact RG scale invariance of `ymLambdaOneLoop`: for every `a > 0`, `g > 0`, `k : ℕ`, and
       blocked coupling `g_k > 0` satisfying `(g_k²)⁻¹ = g⁻² - 2 k b₀(N) log 2`,
       `ymLambdaOneLoop N (2^k * a) g_k = ymLambdaOneLoop N a g`.
    4. Explicit finite RG steps to unit-scale confinement: for any `0 < g₀² < g_crit²`,
       `k_* = ymConfinementStepCount N g₀² g_crit² ≥ 1` is the exact first `b = 2` step at which
       `ymBlockInvCouplingSq N g₀⁻² k` crosses `≤ g_crit⁻²`, and whenever
       `2 b₀(N) log 2 < g_crit⁻²` the blocked coupling stays strictly positive with
       `g_crit² ≤ g_{k_*}²`.
    5. Uniform multi-scale Balaban large-field Peierls bound: for every `c_p > 0` and
       `0 < δ < 1/2`, `(1 / g²) * (c_p g^(1 - δ))² = c_p² / g^(2 δ) → +∞` as `g → 0+`, and the
       Peierls factor `exp(-(c_p² / g^(2 δ)))` defeats every polynomial prefactor `A * (1 / g)^M`
       as `g → 0+`.

    Does not prove: Higher-loop or non-perturbative running of the 4D `SU(N)` effective coupling
    beyond 1-loop scaling, equivalence of lattice bare `β` with continuum MS-bar coupling at finite
    `g`, absence of a bulk phase transition when `g_k ~ O(1)`, or convergent multi-scale Balaban
    cluster expansion across the unit-scale confinement threshold. -/
theorem thm_asymptotic_freedom_running_trajectory_and_multiscale_peierls_suppression
    (N : ℕ) (hN : 2 ≤ N) :
    (0 < ymBeta0 N ∧ 0 < ymBeta1 N) ∧
    (∀ Λ : ℝ, 0 < Λ →
      (∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ < a₂ → a₂ < Λ⁻¹ →
        0 < ymRunningCouplingSq N Λ a₁ ∧
        ymRunningCouplingSq N Λ a₁ < ymRunningCouplingSq N Λ a₂) ∧
      Tendsto (fun a : ℝ => ymRunningCouplingSq N Λ a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ (a g : ℝ) (k : ℕ) (g_k : ℝ), 0 < a → 0 < g → 0 < g_k →
      (g_k ^ 2)⁻¹ = ymBlockInvCouplingSq N (g ^ 2)⁻¹ k →
      ymLambdaOneLoop N ((2 : ℝ) ^ k * a) g_k = ymLambdaOneLoop N a g) ∧
    (∀ g0Sq gCritSq : ℝ, 0 < g0Sq → g0Sq < gCritSq →
      1 ≤ ymConfinementStepCount N g0Sq gCritSq ∧
      (∀ k : ℕ, k < ymConfinementStepCount N g0Sq gCritSq →
        gCritSq⁻¹ < ymBlockInvCouplingSq N g0Sq⁻¹ k) ∧
      ymBlockInvCouplingSq N g0Sq⁻¹ (ymConfinementStepCount N g0Sq gCritSq) ≤ gCritSq⁻¹ ∧
      (2 * ymBeta0 N * Real.log 2 < gCritSq⁻¹ →
        0 < ymBlockInvCouplingSq N g0Sq⁻¹ (ymConfinementStepCount N g0Sq gCritSq) ∧
        gCritSq ≤ (ymBlockInvCouplingSq N g0Sq⁻¹ (ymConfinementStepCount N g0Sq gCritSq))⁻¹)) ∧
    (∀ c_p δ : ℝ, 0 < c_p → 0 < δ → δ < 1 / 2 →
      (∀ g : ℝ, 0 < g →
        (1 / g ^ 2) * (balabanSmallFieldThreshold c_p δ g) ^ 2 = c_p ^ 2 / g ^ (2 * δ)) ∧
      Tendsto (fun g : ℝ => (1 / g ^ 2) * (balabanSmallFieldThreshold c_p δ g) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      (∀ M : ℝ,
        Tendsto (fun g : ℝ => (1 / g) ^ M * Real.exp (-(c_p ^ 2 / g ^ (2 * δ))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (∀ (M A ε : ℝ), 0 < ε →
        ∃ g_max : ℝ, 0 < g_max ∧ ∀ g : ℝ, 0 < g → g < g_max →
          A * (1 / g) ^ M * Real.exp (-(c_p ^ 2 / g ^ (2 * δ))) < ε)) := by
  have hb0 : 0 < ymBeta0 N := ymBeta0_pos hN
  have hb1 : 0 < ymBeta1 N := ymBeta1_pos hN
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hStepPos : 0 < 2 * ymBeta0 N * Real.log 2 := by positivity
  refine ⟨⟨hb0, hb1⟩, ?_, ?_, ?_, ?_⟩
  · intro Λ hΛ
    constructor
    · intro a₁ a₂ ha₁ hlt ha₂
      have ha₂Pos : 0 < a₂ := lt_trans ha₁ hlt
      have hProd1Pos : 0 < a₁ * Λ := mul_pos ha₁ hΛ
      have hProd2Pos : 0 < a₂ * Λ := mul_pos ha₂Pos hΛ
      have hProd2Lt1 : a₂ * Λ < 1 := by
        calc
          a₂ * Λ < Λ⁻¹ * Λ := mul_lt_mul_of_pos_right ha₂ hΛ
          _ = 1 := inv_mul_cancel₀ hΛ.ne'
      have hProd1Lt2 : a₁ * Λ < a₂ * Λ := mul_lt_mul_of_pos_right hlt hΛ
      have hInv2Gt1 : 1 < 1 / (a₂ * Λ) := (one_lt_div hProd2Pos).mpr hProd2Lt1
      have hInv2Lt1 : 1 / (a₂ * Λ) < 1 / (a₁ * Λ) :=
        one_div_lt_one_div_of_lt hProd1Pos hProd1Lt2
      have hLog2Pos : 0 < Real.log (1 / (a₂ * Λ)) := Real.log_pos hInv2Gt1
      have hLogLt : Real.log (1 / (a₂ * Λ)) < Real.log (1 / (a₁ * Λ)) :=
        Real.log_lt_log (by positivity) hInv2Lt1
      have hDen2Pos : 0 < 2 * ymBeta0 N * Real.log (1 / (a₂ * Λ)) := by positivity
      have hDen1Pos : 0 < 2 * ymBeta0 N * Real.log (1 / (a₁ * Λ)) := by
        have := lt_trans hLog2Pos hLogLt
        positivity
      have hDenLt :
          2 * ymBeta0 N * Real.log (1 / (a₂ * Λ)) <
            2 * ymBeta0 N * Real.log (1 / (a₁ * Λ)) :=
        mul_lt_mul_of_pos_left hLogLt (by positivity)
      unfold ymRunningCouplingSq
      exact ⟨one_div_pos.mpr hDen1Pos, one_div_lt_one_div_of_lt hDen2Pos hDenLt⟩
    · have hMul : Tendsto (fun a : ℝ => a * Λ) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun a : ℝ => a * Λ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * Λ)) :=
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds
          simpa using h0
        · filter_upwards [self_mem_nhdsWithin] with a ha using mul_pos ha hΛ
      have hInv : Tendsto (fun a : ℝ => 1 / (a * Λ)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        (tendsto_inv_nhdsGT_zero.comp hMul).congr fun a => by simp [one_div]
      have hLog : Tendsto (fun a : ℝ => Real.log (1 / (a * Λ)))
          (nhdsWithin 0 (Set.Ioi 0)) atTop := Real.tendsto_log_atTop.comp hInv
      have hDen : Tendsto (fun a : ℝ => 2 * ymBeta0 N * Real.log (1 / (a * Λ)))
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) hLog
      exact hDen.inv_tendsto_atTop.congr fun a => by simp [ymRunningCouplingSq, one_div]
  · intro a g k g_k ha hg hgk hBlock
    unfold ymLambdaOneLoop
    have hExpArg :
        -1 / (2 * ymBeta0 N * g_k ^ 2) =
          -1 / (2 * ymBeta0 N * g ^ 2) + (k : ℝ) * Real.log 2 := by
      have h1 : -1 / (2 * ymBeta0 N * g_k ^ 2) = -((g_k ^ 2)⁻¹ / (2 * ymBeta0 N)) := by
        field_simp [hb0.ne', (sq_pos_of_pos hgk).ne']
      have h2 : -1 / (2 * ymBeta0 N * g ^ 2) = -((g ^ 2)⁻¹ / (2 * ymBeta0 N)) := by
        field_simp [hb0.ne', (sq_pos_of_pos hg).ne']
      rw [h1, h2, hBlock]
      unfold ymBlockInvCouplingSq
      field_simp [hb0.ne']
      ring
    rw [hExpArg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [mul_inv]
    have h2kNe : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    calc
      ((2 : ℝ) ^ k)⁻¹ * a⁻¹ * (Real.exp (-1 / (2 * ymBeta0 N * g ^ 2)) * 2 ^ k)
        = (((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k) * (a⁻¹ * Real.exp (-1 / (2 * ymBeta0 N * g ^ 2))) := by
          ring
      _ = a⁻¹ * Real.exp (-1 / (2 * ymBeta0 N * g ^ 2)) := by
          rw [inv_mul_cancel₀ h2kNe, one_mul]
  · intro g0Sq gCritSq hg0 hlt
    set kStar : ℕ := ymConfinementStepCount N g0Sq gCritSq
    have hInvLt : gCritSq⁻¹ < g0Sq⁻¹ := inv_strictAnti₀ hg0 hlt
    have hRatioPos : 0 < (g0Sq⁻¹ - gCritSq⁻¹) / (2 * ymBeta0 N * Real.log 2) :=
      div_pos (sub_pos.mpr hInvLt) hStepPos
    have hkStarPos : 1 ≤ kStar := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hRatioPos)
    have hBelow : ∀ k : ℕ, k < kStar → gCritSq⁻¹ < ymBlockInvCouplingSq N g0Sq⁻¹ k := by
      intro k hk
      have hkLt : (k : ℝ) < (g0Sq⁻¹ - gCritSq⁻¹) / (2 * ymBeta0 N * Real.log 2) :=
        Nat.lt_ceil.mp hk
      have hMul : (k : ℝ) * (2 * ymBeta0 N * Real.log 2) < g0Sq⁻¹ - gCritSq⁻¹ :=
        (lt_div_iff₀ hStepPos).mp hkLt
      unfold ymBlockInvCouplingSq
      linarith
    have hAt : ymBlockInvCouplingSq N g0Sq⁻¹ kStar ≤ gCritSq⁻¹ := by
      have hLe : (g0Sq⁻¹ - gCritSq⁻¹) / (2 * ymBeta0 N * Real.log 2) ≤ (kStar : ℝ) :=
        Nat.le_ceil _
      have hMul : g0Sq⁻¹ - gCritSq⁻¹ ≤ (kStar : ℝ) * (2 * ymBeta0 N * Real.log 2) :=
        (div_le_iff₀ hStepPos).mp hLe
      unfold ymBlockInvCouplingSq
      linarith
    refine ⟨hkStarPos, hBelow, hAt, ?_⟩
    intro hMargin
    have hPrev := hBelow (kStar - 1) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hkStarPos) Nat.zero_lt_one)
    have hCastSub : ((kStar - 1 : ℕ) : ℝ) = (kStar : ℝ) - 1 := by
      rw [Nat.cast_sub hkStarPos, Nat.cast_one]
    have hPosAt : 0 < ymBlockInvCouplingSq N g0Sq⁻¹ kStar := by
      unfold ymBlockInvCouplingSq at hPrev ⊢
      rw [hCastSub] at hPrev
      linarith
    have hInvLe : gCritSq ≤ (ymBlockInvCouplingSq N g0Sq⁻¹ kStar)⁻¹ := by
      have h := inv_anti₀ hPosAt hAt
      rwa [inv_inv] at h
    exact ⟨hPosAt, hInvLe⟩
  · intro c_p δ hcp hδ0 hδHalf
    have hId : ∀ g : ℝ, 0 < g →
        (1 / g ^ 2) * (balabanSmallFieldThreshold c_p δ g) ^ 2 = c_p ^ 2 / g ^ (2 * δ) := by
      intro g hg
      unfold balabanSmallFieldThreshold
      rw [mul_pow, ← Real.rpow_natCast (g ^ (1 - δ)) 2, ← Real.rpow_mul hg.le]
      have hCast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      have hPow2 : g ^ (2 : ℕ) = g ^ (2 : ℝ) := (Real.rpow_natCast g 2).symm
      rw [hCast2, hPow2, one_div, div_eq_mul_inv, ← Real.rpow_neg hg.le, ← Real.rpow_neg hg.le]
      have hComb : g ^ (-(2 : ℝ)) * (c_p ^ 2 * g ^ ((1 - δ) * (2 : ℝ))) =
          c_p ^ 2 * (g ^ (-(2 : ℝ)) * g ^ ((1 - δ) * (2 : ℝ))) := by ring
      rw [hComb, ← Real.rpow_add hg]
      congr 2
      ring
    have hTendInf :
        Tendsto (fun g : ℝ => (1 / g ^ 2) * (balabanSmallFieldThreshold c_p δ g) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have hNeg : Tendsto (fun g : ℝ => c_p ^ 2 * g ^ (-(2 * δ)))
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hcp)
          (tendsto_rpow_neg_nhdsGT_zero (by linarith))
      refine hNeg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with g hg
      rw [hId g hg, div_eq_mul_inv, Real.rpow_neg hg.le]
    have hTendZero : ∀ M : ℝ,
        Tendsto (fun g : ℝ => (1 / g) ^ M * Real.exp (-(c_p ^ 2 / g ^ (2 * δ))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      fun M => tendsto_balaban_peierls_poly_zero hcp hδ0 M
    refine ⟨hId, hTendInf, hTendZero, ?_⟩
    intro M A ε hε
    have hScaled :
        Tendsto (fun g : ℝ => A * (1 / g) ^ M * Real.exp (-(c_p ^ 2 / g ^ (2 * δ))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (hTendZero M).const_mul A
      rw [mul_zero] at h
      exact h.congr fun g => by ring
    have hEv := hScaled.eventually (gt_mem_nhds hε)
    rw [nhdsWithin, (Metric.nhds_basis_ball.inf_principal (Set.Ioi 0)).eventually_iff] at hEv
    rcases hEv with ⟨g_max, hg_max, hBound⟩
    refine ⟨g_max, hg_max, fun g hg0 hgLt => ?_⟩
    have hMem : g ∈ Metric.ball (0 : ℝ) g_max ∩ Set.Ioi 0 := by
      refine ⟨?_, hg0⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hg0]
      exact hgLt
    exact hBound hMem

/-! ## Section 4: Conditional Continuum Mass-Gap Crossover Reduction -/

/-- The complex vector space of bounded measurable `ℂ`-valued functions on a measurable space `X`,
    packaged as a `ℂ`-submodule of `X → ℂ`. -/
def boundedMeasurableSubmodule (X : Type*) [MeasurableSpace X] : Submodule ℂ (X → ℂ) where
  carrier := {F : X → ℂ | BoundedMeasurable F}
  zero_mem' := ⟨measurable_const, 0, fun _ => by simp⟩
  add_mem' := by
    intro f g ⟨hmf, Cf, hCf⟩ ⟨hmg, Cg, hCg⟩
    exact ⟨hmf.add hmg, Cf + Cg, fun x => (norm_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩
  smul_mem' := by
    intro c f ⟨hmf, Cf, hCf⟩
    refine ⟨measurable_const.mul hmf, ‖c‖ * max Cf 0, fun x => ?_⟩
    change ‖c * f x‖ ≤ ‖c‖ * max Cf 0
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hCf x).trans (le_max_left _ _)) (norm_nonneg c)

private lemma wilsonMatrixOsForm_integrable
    {E Epos Eneg E₀ : Type*} [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀]
    {N m : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin N) ℂ))
    [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → Matrix.unitaryGroup (Fin N) ℂ) → ℂ}
    (hW : BoundedMeasurable Wpos) (hF : BoundedMeasurable F) (hG : BoundedMeasurable G_obs)
    (β : ℝ) (hβ : 0 ≤ β)
    (V : Fin m → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ)
    (hV : ∀ p, Measurable (Function.uncurry (V p))) :
    Integrable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
      starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
      G_obs (P.projPos U) *
      starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
      Wpos (P.projPos U) *
      (Real.exp (β * wilsonMatrixAction P V U) : ℂ))
      (Measure.pi fun _ : E => μ) := by
  have hmPos : Measurable (P.projPos (G := Matrix.unitaryGroup (Fin N) ℂ)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmCross : Measurable (P.projCross (G := Matrix.unitaryGroup (Fin N) ℂ)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmRef : Measurable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
      P.reflectNeg (P.projNeg U)) := by
    refine Measurable.of_eval fun e => ?_
    unfold HalfSpacePartition.reflectNeg HalfSpacePartition.projNeg linkReflectMap
    cases P.flip e with
    | true => exact measurable_inv.comp (measurable_pi_apply _)
    | false => exact measurable_pi_apply _
  have hCoord : ∀ a b : Fin N, Measurable (fun A : Matrix.unitaryGroup (Fin N) ℂ => A.1 a b) :=
    fun a b => (Matrix.measurable_apply (i := a) (j := b)).comp measurable_subtype_coe
  have hMeasAct : Measurable (wilsonMatrixAction P V) := by
    have hTraceEq := (thm_unitary_matrix_wilson_plaquette_haar_os_positivity N m μ P Wpos hW β hβ V hV).2.1
    unfold wilsonMatrixAction wilsonCrossPlaquette
    refine Finset.measurable_sum Finset.univ fun p _ => ?_
    have hVpNeg : Measurable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
        V p (P.reflectNeg (P.projNeg U)) (P.projCross U)) :=
      (hV p).comp (hmRef.prodMk hmCross)
    have hVpPos : Measurable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
        V p (P.projPos U) (P.projCross U)) :=
      (hV p).comp (hmPos.prodMk hmCross)
    have hEq : (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
        (((V p (P.reflectNeg (P.projNeg U)) (P.projCross U))⁻¹ *
          V p (P.projPos U) (P.projCross U)).1.trace).re) =
        fun U => (∑ a : Fin N, ∑ b : Fin N,
          starRingEnd ℂ ((V p (P.reflectNeg (P.projNeg U)) (P.projCross U)).1 a b) *
          (V p (P.projPos U) (P.projCross U)).1 a b).re := by
      ext U
      exact (hTraceEq _ _).1
    rw [hEq]
    refine Complex.continuous_re.measurable.comp ?_
    refine Finset.measurable_sum Finset.univ fun a _ =>
      Finset.measurable_sum Finset.univ fun b _ => ?_
    exact (Complex.continuous_conj.measurable.comp ((hCoord a b).comp hVpNeg)).mul
      ((hCoord a b).comp hVpPos)
  rcases hW with ⟨hmW, CW, hCW⟩
  rcases hF with ⟨hmF, CF, hCF⟩
  rcases hG with ⟨hmG, CG, hCG⟩
  have hMeas : Measurable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
      starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
      G_obs (P.projPos U) *
      starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
      Wpos (P.projPos U) *
      (Real.exp (β * wilsonMatrixAction P V U) : ℂ)) :=
    ((((Complex.continuous_conj.measurable.comp (hmF.comp hmRef)).mul (hmG.comp hmPos)).mul
      (Complex.continuous_conj.measurable.comp (hmW.comp hmRef))).mul (hmW.comp hmPos)).mul
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul hMeasAct)))
  have hActLe : ∀ U : E → Matrix.unitaryGroup (Fin N) ℂ,
      wilsonMatrixAction P V U ≤ (m : ℝ) * (N : ℝ) := by
    intro U
    unfold wilsonMatrixAction
    calc
      ∑ p : Fin m, ((wilsonCrossPlaquette P V p U).1.trace).re
        ≤ ∑ _p : Fin m, (N : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [Matrix.trace, Complex.re_sum]
          calc
            ∑ a : Fin N, ((wilsonCrossPlaquette P V p U).1 a a).re
              ≤ ∑ a : Fin N, ‖(wilsonCrossPlaquette P V p U).1 a a‖ :=
                Finset.sum_le_sum fun a _ => Complex.re_le_norm _
            _ ≤ ∑ _a : Fin N, (1 : ℝ) := by
                refine Finset.sum_le_sum fun a _ => ?_
                have hCol : ∑ i : Fin N, ‖(wilsonCrossPlaquette P V p U).1 i a‖ ^ 2 = 1 := by
                  have hU := Matrix.mem_unitaryGroup_iff'.mp (wilsonCrossPlaquette P V p U).2
                  have hDiag := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M a a).re) hU
                  have hLHS :
                      (((wilsonCrossPlaquette P V p U).1ᴴ * (wilsonCrossPlaquette P V p U).1) a a).re =
                        ∑ i : Fin N, ‖(wilsonCrossPlaquette P V p U).1 i a‖ ^ 2 := by
                    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
                      Complex.re_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
                  simpa [Matrix.star_eq_conjTranspose, hLHS] using hDiag
                have hSq : ‖(wilsonCrossPlaquette P V p U).1 a a‖ ^ 2 ≤ 1 := by
                  rw [← hCol]
                  exact Finset.single_le_sum
                    (f := fun i : Fin N => ‖(wilsonCrossPlaquette P V p U).1 i a‖ ^ 2)
                    (fun i _ => sq_nonneg _) (Finset.mem_univ a)
                nlinarith [norm_nonneg ((wilsonCrossPlaquette P V p U).1 a a)]
            _ = (N : ℝ) := by simp
      _ = (m : ℝ) * (N : ℝ) := by simp
  let Ctot : ℝ :=
    max CF 0 * max CG 0 * max CW 0 * max CW 0 * Real.exp (β * ((m : ℝ) * (N : ℝ)))
  refine Integrable.of_bound hMeas.aestronglyMeasurable Ctot (Eventually.of_forall fun U => ?_)
  have hExpLe : Real.exp (β * wilsonMatrixAction P V U) ≤ Real.exp (β * ((m : ℝ) * (N : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hActLe U) hβ)
  have h1 : ‖starRingEnd ℂ (F (P.reflectNeg (P.projNeg U)))‖ ≤ max CF 0 := by
    rw [RCLike.norm_conj]
    exact (hCF _).trans (le_max_left _ _)
  have h2 : ‖G_obs (P.projPos U)‖ ≤ max CG 0 := (hCG _).trans (le_max_left _ _)
  have h3 : ‖starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U)))‖ ≤ max CW 0 := by
    rw [RCLike.norm_conj]
    exact (hCW _).trans (le_max_left _ _)
  have h4 : ‖Wpos (P.projPos U)‖ ≤ max CW 0 := (hCW _).trans (le_max_left _ _)
  have h5 : ‖(Real.exp (β * wilsonMatrixAction P V U) : ℂ)‖ ≤ Real.exp (β * ((m : ℝ) * (N : ℝ))) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hExpLe
  simp only [norm_mul, Ctot]
  gcongr

/-- Instantiation of `OSHermitianForm` directly on the concrete non-Abelian `U(N)` Wilson Haar
    OS form `wilsonMatrixOsForm` from `Work.UnitaryMatrixWilsonHaarDobrushinAndPeterWeyl`. -/
def wilsonMatrixOSHermitianForm
    {E Epos Eneg E₀ : Type*} [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀]
    {N m : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin N) ℂ))
    [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos : (Epos → Matrix.unitaryGroup (Fin N) ℂ) → ℂ)
    (hW : BoundedMeasurable Wpos)
    (β : ℝ) (hβ : 0 ≤ β)
    (V : Fin m → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ)
    (hV : ∀ p, Measurable (Function.uncurry (V p))) :
    OSHermitianForm ↥(boundedMeasurableSubmodule (Epos → Matrix.unitaryGroup (Fin N) ℂ)) where
  form F G_obs := wilsonMatrixOsForm μ P Wpos β V F.1 G_obs.1
  self_re_nonneg F :=
    ((thm_unitary_matrix_wilson_plaquette_haar_os_positivity N m μ P Wpos hW β hβ V hV).2.2.2.1
      F.1 F.2).1
  self_im_zero F :=
    ((thm_unitary_matrix_wilson_plaquette_haar_os_positivity N m μ P Wpos hW β hβ V hV).2.2.2.1
      F.1 F.2).2
  conj_symm F G_obs := by
    have hSym := ((thm_unitary_matrix_wilson_plaquette_haar_os_positivity N m μ P Wpos hW β hβ V hV).2.2.2.2.1
      G_obs.1 F.1 G_obs.2 F.2).1
    exact hSym
  add_left F₁ F₂ G_obs := by
    unfold wilsonMatrixOsForm
    have h1 := wilsonMatrixOsForm_integrable μ P hW F₁.2 G_obs.2 β hβ V hV
    have h2 := wilsonMatrixOsForm_integrable μ P hW F₂.2 G_obs.2 β hβ V hV
    rw [← integral_add h1 h2]
    congr 1
    ext U
    change starRingEnd ℂ (F₁.1 (P.reflectNeg (P.projNeg U)) + F₂.1 (P.reflectNeg (P.projNeg U))) *
        G_obs.1 (P.projPos U) *
        starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
        Wpos (P.projPos U) *
        (Real.exp (β * wilsonMatrixAction P V U) : ℂ) = _
    rw [map_add]
    ring
  smul_left c F G_obs := by
    unfold wilsonMatrixOsForm
    rw [← integral_const_mul]
    congr 1
    ext U
    change starRingEnd ℂ (c * F.1 (P.reflectNeg (P.projNeg U))) *
        G_obs.1 (P.projPos U) *
        starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
        Wpos (P.projPos U) *
        (Real.exp (β * wilsonMatrixAction P V U) : ℂ) = _
    rw [map_mul]
    ring
  add_right F G₁ G₂ := by
    unfold wilsonMatrixOsForm
    have h1 := wilsonMatrixOsForm_integrable μ P hW F.2 G₁.2 β hβ V hV
    have h2 := wilsonMatrixOsForm_integrable μ P hW F.2 G₂.2 β hβ V hV
    rw [← integral_add h1 h2]
    congr 1
    ext U
    change starRingEnd ℂ (F.1 (P.reflectNeg (P.projNeg U))) *
        (G₁.1 (P.projPos U) + G₂.1 (P.projPos U)) *
        starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
        Wpos (P.projPos U) *
        (Real.exp (β * wilsonMatrixAction P V U) : ℂ) = _
    ring
  smul_right c F G_obs := by
    unfold wilsonMatrixOsForm
    rw [← integral_const_mul]
    congr 1
    ext U
    change starRingEnd ℂ (F.1 (P.reflectNeg (P.projNeg U))) *
        (c * G_obs.1 (P.projPos U)) *
        starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
        Wpos (P.projPos U) *
        (Real.exp (β * wilsonMatrixAction P V U) : ℂ) = _
    ring

/-- Physical-units Euclidean Laplace resolvent at physical blocked time-step `τ > 0`:
    `R_τ(z) = ∑' t, ⟨x, T_OS t x⟩_OS * exp(-z * (t * τ))`. -/
def physicalLaplaceResolvent {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : OSHermitianForm V} (T : OSLinearSemigroup B) (τ : ℝ)
    (x : OSQuotient B) (z : ℂ) : ℂ :=
  ∑' t : ℕ, osQuotientInner B x (osQuotientTransfer T t x) *
    Complex.exp (-z * ((t : ℂ) * (τ : ℂ)))

/-- **Theorem 4 (Conditional Continuum Mass-Gap Crossover Reduction).**
    Unifies Theorems 1–3 with `Work.UnitaryMatrixWilsonHaarDobrushinAndPeterWeyl` into an exact
    conditional reduction for the 4D Yang-Mills continuum mass-gap problem:
    1. **Concrete `U(N)` Lattice Foundation**: On any finite half-space Wilson `U(N)` gauge theory
       (`N ≥ 2`, `β ≥ 0`), `wilsonMatrixOSHermitianForm` yields a strictly positive-definite OS
       quotient pre-Hilbert space `ℋ_OS`; every rooted spanning tree admits unique root-normalized
       maximal axial gauge fixing; and every small-field Hermitian plaquette generator `X`
       (`‖X‖_F² ≤ 1`) satisfies `(11/24) ‖X‖_F² ≤ Re Tr(I - e^{i X}) ≤ (1/2) ‖X‖_F²`.
    2. **Conditional Uniform Continuum Spectral Gap & Analytic Resolvent**: Given any continuum-scaling
       sequence (`a n → 0+`, `β n → +∞`) with effective blocking scales `k n : ℕ`, OS reflection-positive
       observable spaces `(V n, B n, T n)`, and effective lattice mass gaps `m_eff n` satisfying a
       uniform physical lower bound `0 < m_* ≤ m_eff n / (2^{k n} * a n)`, then at every `n : ℕ`
       with physical time-step `τ n = 2^{k n} * a n > 0` and every clustered state `x : OSQuotient (B n)`
       (`∃ C, ∀ t ≥ 1, ‖⟨x, T_OS n t x⟩‖ ≤ C exp(-m_eff n * t)`):
       - strict positive-definiteness of `osQuotientInner (B n)`,
       - uniform physical exponential contraction `‖⟨x, T_OS n t x⟩‖ ≤ exp(-m_* * t * τ n) ⟨x, x⟩.re`,
       - uniform physical Hamiltonian gap `(1 - exp(-m_* * τ n)) ⟨x, x⟩.re ≤ (⟨x, x⟩ - ⟨x, T_OS n 1 x⟩).re`
         with `0 < 1 - exp(-m_* * τ n)`,
       - uniform right-half-plane Euclidean Laplace resolvent analyticity
         `AnalyticOnNhd ℂ (physicalLaplaceResolvent (T n) (τ n) x) {z : ℂ | -m_* < z.re}` on a
         spectral strip `{Re(z) > -m_*}` completely independent of `n`.
    3. **Asymptotic-Freedom UV Blocking Divergence & Super-Polynomial Peierls Suppression**: Along
       any UV scaling trajectory `β n → +∞` (`g₀²(n) = (β n)⁻¹ → 0+`) for `SU(N)` (`N ≥ 2`), the
       1-loop blocking step count `ymConfinementStepCount N (β n)⁻¹ gCritSq` diverges to `+∞` while
       the Balaban large-field Peierls weight beats every polynomial prefactor `(√(β n))^M` as
       `n → ∞`.

    Does not prove: Uniform small/large-field Balaban renormalization-group stability across the
    unit-scale crossover `g ~ O(1)` without a bulk phase transition, existence of a non-trivial
    continuum limit for 4D `SU(N)` Yang-Mills satisfying the Osterwalder-Schrader axioms, or
    verification of the conditional uniform physical clustering bound
    `m_eff n / (2^{k n} * a n) ≥ m_* > 0` for the 4D Wilson action (which remains the open Clay
    Millennium problem). -/
theorem thm_conditional_continuum_mass_gap_crossover_reduction
    {E Epos Eneg E₀ Vert G : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Group G]
    (N m_plaq : ℕ) (hN : 2 ≤ N)
    (μ : Measure (Matrix.unitaryGroup (Fin N) ℂ))
    [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos : (Epos → Matrix.unitaryGroup (Fin N) ℂ) → ℂ) (hW : BoundedMeasurable Wpos)
    (β₀ : ℝ) (hβ₀ : 0 ≤ β₀)
    (V_st : Fin m_plaq → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ)
    (hV_st : ∀ p, Measurable (Function.uncurry (V_st p)))
    (tree : RootedSpanningTree Vert) (U_link : Vert → Vert → G)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X.IsHermitian)
    (a β : ℕ → ℝ) (k : ℕ → ℕ)
    (haPos : ∀ n : ℕ, 0 < a n) (haZero : Tendsto a atTop (nhds 0)) (hβAtTop : Tendsto β atTop atTop)
    (V_seq : ℕ → Type*) [∀ n, AddCommGroup (V_seq n)] [∀ n, Module ℂ (V_seq n)]
    (B_seq : ∀ n : ℕ, OSHermitianForm (V_seq n))
    (T_seq : ∀ n : ℕ, OSLinearSemigroup (B_seq n))
    (m_eff : ℕ → ℝ) (m_star : ℝ) (hm_star : 0 < m_star)
    (hPhysGap : ∀ n : ℕ, m_star ≤ m_eff n / ((2 : ℝ) ^ (k n) * a n)) :
    ((∀ x : OSQuotient (wilsonMatrixOSHermitianForm μ P Wpos hW β₀ hβ₀ V_st hV_st),
        0 ≤ (osQuotientInner (wilsonMatrixOSHermitianForm μ P Wpos hW β₀ hβ₀ V_st hV_st) x x).re ∧
        (osQuotientInner (wilsonMatrixOSHermitianForm μ P Wpos hW β₀ hβ₀ V_st hV_st) x x = 0 ↔
          x = 0)) ∧
      (∀ v p : Vert, tree.parent v = some p →
        gaugeTransformLink (axialGaugeTransform tree U_link) U_link v p = 1) ∧
      ((∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 ≤ 1) →
        (11 / 24 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2) ≤
          (N : ℝ) - ((NormedSpace.exp (Complex.I • X)).trace).re ∧
        (N : ℝ) - ((NormedSpace.exp (Complex.I • X)).trace).re ≤
          (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2))) ∧
    (∀ (n : ℕ) (x : OSQuotient (B_seq n)),
      (∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
        ‖osQuotientInner (B_seq n) x (osQuotientTransfer (T_seq n) t x)‖ ≤
          C * Real.exp (-m_eff n * (t : ℝ))) →
      let τ : ℝ := (2 : ℝ) ^ (k n) * a n
      0 < τ ∧
      (osQuotientInner (B_seq n) x x = 0 ↔ x = 0) ∧
      (∀ t : ℕ,
        ‖osQuotientInner (B_seq n) x (osQuotientTransfer (T_seq n) t x)‖ ≤
          Real.exp (-m_star * (t : ℝ) * τ) * (osQuotientInner (B_seq n) x x).re) ∧
      0 < 1 - Real.exp (-m_star * τ) ∧
      (1 - Real.exp (-m_star * τ)) * (osQuotientInner (B_seq n) x x).re ≤
        (osQuotientInner (B_seq n) x x -
          osQuotientInner (B_seq n) x (osQuotientTransfer (T_seq n) 1 x)).re ∧
      AnalyticOnNhd ℂ (physicalLaplaceResolvent (T_seq n) τ x) {z : ℂ | -m_star < z.re}) ∧
    (∀ Λ gCritSq c_p δ M : ℝ, 0 < Λ → 0 < gCritSq → 0 < c_p → 0 < δ → δ < 1 / 2 →
      Tendsto (fun n : ℕ => ymRunningCouplingSq N Λ (a n)) atTop (nhds 0) ∧
      (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < (β n)⁻¹ ∧ (β n)⁻¹ < gCritSq) ∧
      Tendsto (fun n : ℕ => ymConfinementStepCount N (β n)⁻¹ gCritSq) atTop atTop ∧
      Tendsto (fun n : ℕ => (Real.sqrt (β n)) ^ M * Real.exp (-(c_p ^ 2 * (β n) ^ δ)))
        atTop (nhds 0)) := by
  have hT2 := thm_su_n_small_field_wilson_quadratic_coercivity_and_axial_gauge_tree
    tree U_link N X hX
  have hT3 := thm_asymptotic_freedom_running_trajectory_and_multiscale_peierls_suppression N hN
  refine ⟨⟨?_, hT2.1.2.1, fun hF => ⟨(hT2.2.2.2.2.2.2.2 hF).2.1, (hT2.2.2.2.2.2.2.2 hF).2.2⟩⟩,
    ?_, ?_⟩
  · intro x
    have hNonneg := osQuotientInner_self_nonneg
      (wilsonMatrixOSHermitianForm μ P Wpos hW β₀ hβ₀ V_st hV_st) x
    exact ⟨hNonneg.1, osQuotientInner_self_eq_zero_iff _ x⟩
  · intro n x hClust
    dsimp only
    set τ : ℝ := (2 : ℝ) ^ (k n) * a n
    have hτPos : 0 < τ := mul_pos (pow_pos (by norm_num) _) (haPos n)
    have hmEffGe : m_star * τ ≤ m_eff n := (le_div_iff₀ hτPos).mp (hPhysGap n)
    have hmEffPos : 0 < m_eff n := lt_of_lt_of_le (mul_pos hm_star hτPos) hmEffGe
    have hT1 := (thm_osterwalder_schrader_hilbert_quotient_transfer_semigroup_and_spectral_gap
      (B_seq n) (T_seq n))
    have hSpec := hT1.2.2.2.2 x (m_eff n) hmEffPos hClust
    have hPhysDecay : ∀ t : ℕ,
        ‖osQuotientInner (B_seq n) x (osQuotientTransfer (T_seq n) t x)‖ ≤
          Real.exp (-m_star * (t : ℝ) * τ) * (osQuotientInner (B_seq n) x x).re := by
      intro t
      have ht := hSpec.1 t
      have hExpMono : Real.exp (-m_eff n * (t : ℝ)) ≤ Real.exp (-m_star * (t : ℝ) * τ) := by
        apply Real.exp_le_exp.mpr
        have ht0 : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
        nlinarith
      exact ht.trans (mul_le_mul_of_nonneg_right hExpMono (hT1.2.1.2.1 x).1)
    have hOneSubPhys : 0 < 1 - Real.exp (-m_star * τ) := by
      have hExpLt : Real.exp (-m_star * τ) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      linarith
    have hHamPhys :
        (1 - Real.exp (-m_star * τ)) * (osQuotientInner (B_seq n) x x).re ≤
          (osQuotientInner (B_seq n) x x -
            osQuotientInner (B_seq n) x (osQuotientTransfer (T_seq n) 1 x)).re := by
      have hExpLe : Real.exp (-m_eff n) ≤ Real.exp (-m_star * τ) :=
        Real.exp_le_exp.mpr (by linarith)
      have hBase := hSpec.2.2.1
      have hR0 : 0 ≤ (osQuotientInner (B_seq n) x x).re := (hT1.2.1.2.1 x).1
      nlinarith
    have hAnalPhys :
        AnalyticOnNhd ℂ (physicalLaplaceResolvent (T_seq n) τ x) {z : ℂ | -m_star < z.re} := by
      let F : ℂ → ℂ := fun w =>
        ∑' t : ℕ, osQuotientInner (B_seq n) x (osQuotientTransfer (T_seq n) t x) *
          Complex.exp (-w * (t : ℂ))
      have hAnalF : AnalyticOnNhd ℂ F {w : ℂ | -m_eff n < w.re} := hSpec.2.2.2
      have hEq : physicalLaplaceResolvent (T_seq n) τ x = fun z : ℂ => F (z * (τ : ℂ)) := by
        ext z
        unfold physicalLaplaceResolvent
        refine tsum_congr fun t => ?_
        congr 2
        ring
      rw [hEq]
      intro z hz
      have hScaledMem : z * (τ : ℂ) ∈ {w : ℂ | -m_eff n < w.re} := by
        change -m_eff n < (z * (τ : ℂ)).re
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have hzGt : -m_star < z.re := hz
        have h1 : -m_star * τ < z.re * τ := mul_lt_mul_of_pos_right hzGt hτPos
        linarith
      have hAtF : AnalyticAt ℂ F (z * (τ : ℂ)) := hAnalF _ hScaledMem
      have hAtLin : AnalyticAt ℂ (fun w : ℂ => w * (τ : ℂ)) z :=
        analyticAt_id.mul analyticAt_const
      exact AnalyticAt.comp (g := F) (f := fun w : ℂ => w * (τ : ℂ)) hAtF hAtLin
    exact ⟨hτPos, (hT1.2.1.2.1 x).2.2, hPhysDecay, hOneSubPhys, hHamPhys, hAnalPhys⟩
  · intro Λ gCritSq c_p δ M hΛ hgCrit hcp hδ0 hδHalf
    have hb0 : 0 < ymBeta0 N := hT3.1.1
    have hStepPos : 0 < 2 * ymBeta0 N * Real.log 2 := by
      have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · have haNhds : Tendsto a atTop (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_iff.mpr ⟨haZero, Eventually.of_forall haPos⟩
      exact (hT3.2.1 Λ hΛ).2.comp haNhds
    · have hEv := hβAtTop.eventually (Filter.eventually_gt_atTop gCritSq⁻¹)
      rcases Filter.eventually_atTop.mp hEv with ⟨n₀, hn₀⟩
      refine ⟨n₀, fun n hn => ?_⟩
      have hβGt : gCritSq⁻¹ < β n := hn₀ n hn
      have hβPos : 0 < β n := lt_trans (inv_pos.mpr hgCrit) hβGt
      have hInvLt : (β n)⁻¹ < gCritSq := by
        have h := inv_strictAnti₀ (inv_pos.mpr hgCrit) hβGt
        rwa [inv_inv] at h
      exact ⟨inv_pos.mpr hβPos, hInvLt⟩
    · rw [Filter.tendsto_atTop_atTop]
      intro K
      have hEv := hβAtTop.eventually
        (Filter.eventually_ge_atTop ((K : ℝ) * (2 * ymBeta0 N * Real.log 2) + gCritSq⁻¹ + 1))
      rcases Filter.eventually_atTop.mp hEv with ⟨n₀, hn₀⟩
      refine ⟨n₀, fun n hn => ?_⟩
      have hβn := hn₀ n hn
      unfold ymConfinementStepCount
      rw [inv_inv]
      have hRatioGe : (K : ℝ) ≤ (β n - gCritSq⁻¹) / (2 * ymBeta0 N * Real.log 2) := by
        rw [le_div_iff₀ hStepPos]
        linarith
      have hCeil : (K : ℝ) ≤ ((Nat.ceil ((β n - gCritSq⁻¹) / (2 * ymBeta0 N * Real.log 2)) : ℕ) : ℝ) :=
        hRatioGe.trans (Nat.le_ceil _)
      exact_mod_cast hCeil
    · have hInvSqrt :
          Tendsto (fun n : ℕ => (Real.sqrt (β n))⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hSqrtAtTop : Tendsto (fun n : ℕ => Real.sqrt (β n)) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp hβAtTop
          exact hSqrtAtTop.inv_tendsto_atTop
        · filter_upwards [hβAtTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with n hn
          exact inv_pos.mpr (Real.sqrt_pos.mpr hn)
      have hPeierls := (hT3.2.2.2.2 c_p δ hcp hδ0 hδHalf).2.2.1 M
      have hComp := hPeierls.comp hInvSqrt
      refine hComp.congr' ?_
      filter_upwards [hβAtTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with n hn
      simp only [Function.comp_apply]
      have hSqrtPos : 0 < Real.sqrt (β n) := Real.sqrt_pos.mpr hn
      have h1 : 1 / (Real.sqrt (β n))⁻¹ = Real.sqrt (β n) := by
        rw [one_div, inv_inv]
      have h2 : c_p ^ 2 / ((Real.sqrt (β n))⁻¹) ^ (2 * δ) = c_p ^ 2 * (β n) ^ δ := by
        rw [Real.inv_rpow hSqrtPos.le, div_inv_eq_mul, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hn.le]
        have hExp : (1 / 2 : ℝ) * (2 * δ) = δ := by ring
        rw [hExp]
      rw [h1, h2]

end OsterwalderSchraderReconstructionAndBalabanCoercivity
end Work
