module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Work.DiscreteEntanglementEinstein24Cell

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity-Free Busch-Gleason, Operator Klein Inequality, Jacobi Formula, and First-Principles Simplicial Schläfli & Regge Bianchi Calculus

Scope: Four foundational operator-algebraic and differential-geometric theorems proved from first
principles: (1) `thm_finite_busch_gleason_born_uniqueness`, the continuity-free Busch-Gleason Born
rule representation over `Matrix n n ℂ` for every finite dimension; (2)
`thm_operator_klein_relative_entropy_positivity`, the non-commuting operator Klein inequality
`Tr(ρ(log ρ - log σ) - (ρ - σ)) ≥ 0` with equality iff `ρ = σ` for all positive definite matrices;
(3) `thm_jacobi_determinant_derivative_and_simplex_schlafli`, Jacobi's determinant derivative
formula and the first-principles Euclidean `n`-simplex Schläfli identity (`∀ n ≥ 2`, including
`n = 2, 3, 4`) derived by differentiating smooth vertex embeddings; (4)
`thm_regge_action_first_and_second_variation_bianchi`, exact first-variation cancellation of
dihedral derivatives directly from Theorem 3 (instantiating the 24-cell 96-simplex dimension tuple
`(V = 25, H = 312, S = 96)`), exact `C^2` Hessian and curvature-area symmetry, and the linearized
discrete Bianchi identity vanishing identically on flat gauge-diffeomorphism vertex shifts.

Does not prove: Infinite-dimensional von Neumann algebra Busch-Gleason extensions, non-Euclidean
(spherical or hyperbolic) Schläfli volume-variation formulas, or continuum convergence of discrete
4D Regge calculus to smooth Einstein-Hilbert gravity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace Work
namespace QuantumOperatorFoundationsAndSimplicialSchlafli

open scoped ComplexOrder Topology Matrix
open Matrix Filter

/-! ## Section 1: Continuity-Free Busch-Gleason Theorem (Born Rule Uniqueness) -/

/-- A quantum effect on `ℂ^n`: a positive semidefinite operator `E` satisfying `0 ≤ E ≤ 1`. -/
abbrev Effect (n : Type*) [Fintype n] [DecidableEq n] :=
  {E : Matrix n n ℂ // E.PosSemidef ∧ (1 - E).PosSemidef}

private lemma hermitian_eq_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
          (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Function.comp_def, star_eq_conjTranspose] using h

private lemma unitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U

private lemma conjTranspose_mul_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private lemma real_smul_eq_complex_smul {n : Type*} (r : ℝ) (A : Matrix n n ℂ) :
    (r : ℝ) • A = (r : ℂ) • A := by
  ext i j
  simp [Complex.real_smul]

private lemma isHermitian_real_smul {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℝ) • A).IsHermitian := by
  rw [real_smul_eq_complex_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
  simp

private lemma complex_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

private lemma posSemidef_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℝ) • A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_real_smul hA.isHermitian r) ?_
  intro x
  have hx := hA.dotProduct_mulVec_nonneg x
  rw [real_smul_eq_complex_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Complex.nonneg_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hr hx.1
  · simp [← hx.2]

private lemma trace_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.trace = ∑ i : n, (hA.eigenvalues i : ℂ) := by
  conv_lhs => rw [hermitian_eq_unitary_diag hA]
  rw [Matrix.trace_mul_cycle, conjTranspose_mul_unitary, Matrix.one_mul, Matrix.trace_diagonal]

private lemma trace_re_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i : n, hA.eigenvalues i := by
  rw [trace_eq_sum_eigenvalues hA]
  simp

private lemma hermitian_add_const_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {c : ℝ}
    (hc : ∀ i : n, 0 ≤ hH.eigenvalues i + c) :
    (H + (c : ℝ) • (1 : Matrix n n ℂ)).PosSemidef := by
  set U := hH.eigenvectorUnitary
  have hEq :
      H + (c : ℝ) • (1 : Matrix n n ℂ) =
      (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hH.eigenvalues i + c : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
    have h1 : (c : ℝ) • (1 : Matrix n n ℂ) =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (c : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        unitary_mul_conjTranspose, real_smul_eq_complex_smul]
    have hD :
        Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) +
          Matrix.diagonal (fun _ : n => (c : ℂ)) =
        Matrix.diagonal (fun i => ((hH.eigenvalues i + c : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    calc
      H + (c : ℝ) • (1 : Matrix n n ℂ)
        = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)ᴴ +
          (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (c : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
            rw [h1]
            congr 1
            exact hermitian_eq_unitary_diag hH
      _ = (U : Matrix n n ℂ) *
          (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) +
            Matrix.diagonal (fun _ : n => (c : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = (U : Matrix n n ℂ) *
          Matrix.diagonal (fun i => ((hH.eigenvalues i + c : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
            rw [hD]
  rw [hEq]
  have hDiag : (Matrix.diagonal (fun i => ((hH.eigenvalues i + c : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact complex_ofReal_nonneg (hc i)
  exact hDiag.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

private lemma posSemidef_le_trace_add_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (((A.trace.re + 1 : ℝ) • (1 : Matrix n n ℂ)) - A).PosSemidef := by
  set U := hA.isHermitian.eigenvectorUnitary
  have hEq :
      ((A.trace.re + 1 : ℝ) • (1 : Matrix n n ℂ)) - A =
      (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (((A.trace.re + 1) - hA.isHermitian.eigenvalues i : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
    have h1 : (A.trace.re + 1 : ℝ) • (1 : Matrix n n ℂ) =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => ((A.trace.re + 1 : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        unitary_mul_conjTranspose, real_smul_eq_complex_smul]
    have hD :
        Matrix.diagonal (fun _ : n => ((A.trace.re + 1 : ℝ) : ℂ)) -
          Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i => (((A.trace.re + 1) - hA.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    calc
      ((A.trace.re + 1 : ℝ) • (1 : Matrix n n ℂ)) - A
        = (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => ((A.trace.re + 1 : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ -
          (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ := by
            rw [h1]
            congr 1
            exact hermitian_eq_unitary_diag hA.isHermitian
      _ = (U : Matrix n n ℂ) *
          (Matrix.diagonal (fun _ : n => ((A.trace.re + 1 : ℝ) : ℂ)) -
            Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = (U : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (((A.trace.re + 1) - hA.isHermitian.eigenvalues i : ℝ) : ℂ)) *
          (U : Matrix n n ℂ)ᴴ := by
            rw [hD]
  rw [hEq]
  have hDiag :
      (Matrix.diagonal
        (fun i => (((A.trace.re + 1) - hA.isHermitian.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    apply complex_ofReal_nonneg
    have hLe : hA.isHermitian.eigenvalues i ≤ ∑ j : n, hA.isHermitian.eigenvalues j :=
      Finset.single_le_sum (f := hA.isHermitian.eigenvalues)
        (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
    rw [← trace_re_eq_sum_eigenvalues hA.isHermitian] at hLe
    linarith
  exact hDiag.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

private lemma posSemidef_trace_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  rw [trace_re_eq_sum_eigenvalues hA.isHermitian]
  exact Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i

private lemma effect_smul_sub_one_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (_hA : A.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hBound : ((c : ℝ) • (1 : Matrix n n ℂ) - A).PosSemidef) :
    (1 - c⁻¹ • A).PosSemidef := by
  have hEq : (1 : Matrix n n ℂ) - c⁻¹ • A = c⁻¹ • ((c : ℝ) • (1 : Matrix n n ℂ) - A) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
  rw [hEq]
  exact posSemidef_real_smul hBound (inv_nonneg.mpr (le_of_lt hc))

private lemma effect_scale_mem {n : Type*} [Fintype n] [DecidableEq n]
    (E : Effect n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t • E.1).PosSemidef ∧ (1 - t • E.1).PosSemidef := by
  refine ⟨posSemidef_real_smul E.2.1 ht0, ?_⟩
  have hEq : (1 : Matrix n n ℂ) - t • E.1 = (1 - E.1) + (1 - t) • E.1 := by
    rw [sub_smul, one_smul]
    abel
  rw [hEq]
  exact E.2.2.add (posSemidef_real_smul E.2.1 (by linarith))

private lemma effect_zero_apply {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F) :
    μ ⟨0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩ = 0 := by
  let Z : Effect n := ⟨0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩
  have hZ : (1 - (Z.1 + Z.1)).PosSemidef := by simpa [Z] using Matrix.PosSemidef.one
  have h := hAdd Z Z hZ
  have hEq : (⟨Z.1 + Z.1, Z.2.1.add Z.2.1, hZ⟩ : Effect n) = Z := by
    apply Subtype.ext
    simp [Z]
  rw [hEq] at h
  linarith

private lemma effect_mono {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    {E F : Effect n} (hLE : (F.1 - E.1).PosSemidef) :
    μ E ≤ μ F := by
  have h1D : (1 - (F.1 - E.1)).PosSemidef := by
    have hEq : (1 : Matrix n n ℂ) - (F.1 - E.1) = (1 - F.1) + E.1 := by abel
    rw [hEq]
    exact F.2.2.add E.2.1
  let D : Effect n := ⟨F.1 - E.1, hLE, h1D⟩
  have hSum : (1 - (E.1 + D.1)).PosSemidef := by
    have hEq : E.1 + D.1 = F.1 := by simp [D]
    rw [hEq]
    exact F.2.2
  have h := hAdd E D hSum
  have hEq : (⟨E.1 + D.1, E.2.1.add D.2.1, hSum⟩ : Effect n) = F := by
    apply Subtype.ext
    simp [D]
  rw [hEq] at h
  linarith [hNonneg D]

private lemma effect_nat_smul {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    (E : Effect n) :
    ∀ (k : ℕ) (hk : (1 - (k : ℝ) • E.1).PosSemidef),
      μ ⟨(k : ℝ) • E.1, posSemidef_real_smul E.2.1 (Nat.cast_nonneg k), hk⟩ = (k : ℝ) * μ E
  | 0, hk => by
    have hEq :
        (⟨((0 : ℕ) : ℝ) • E.1, posSemidef_real_smul E.2.1 (Nat.cast_nonneg 0), hk⟩ : Effect n) =
        ⟨0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩ := by
      apply Subtype.ext
      simp
    rw [hEq, effect_zero_apply μ hAdd]
    simp
  | k + 1, hk => by
    have hkPrev : (1 - (k : ℝ) • E.1).PosSemidef := by
      have hEq : (1 : Matrix n n ℂ) - (k : ℝ) • E.1 =
          (1 - ((k + 1 : ℕ) : ℝ) • E.1) + E.1 := by
        push_cast
        rw [add_smul, one_smul]
        abel
      rw [hEq]
      exact hk.add E.2.1
    let Ek : Effect n := ⟨(k : ℝ) • E.1, posSemidef_real_smul E.2.1 (Nat.cast_nonneg k), hkPrev⟩
    have hSum : (1 - (Ek.1 + E.1)).PosSemidef := by
      have hEq : Ek.1 + E.1 = ((k + 1 : ℕ) : ℝ) • E.1 := by
        simp only [Ek]
        push_cast
        rw [add_smul, one_smul]
      rw [hEq]
      exact hk
    have h := hAdd Ek E hSum
    have hEq :
        (⟨Ek.1 + E.1, Ek.2.1.add E.2.1, hSum⟩ : Effect n) =
        ⟨((k + 1 : ℕ) : ℝ) • E.1, posSemidef_real_smul E.2.1 (Nat.cast_nonneg (k + 1)), hk⟩ := by
      apply Subtype.ext
      simp only [Ek]
      push_cast
      rw [add_smul, one_smul]
    rw [hEq] at h
    rw [h, effect_nat_smul μ hAdd E k hkPrev]
    push_cast
    ring

private lemma effect_rat_smul {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    (E : Effect n) {p q : ℕ} (hq : 0 < q) (hpq : p ≤ q) :
    let t : ℝ := (p : ℝ) / (q : ℝ)
    μ ⟨t • E.1, (effect_scale_mem E (by positivity) (by
      exact (div_le_one (by exact_mod_cast hq)).mpr (by exact_mod_cast hpq))).1,
      (effect_scale_mem E (by positivity) (by
      exact (div_le_one (by exact_mod_cast hq)).mpr (by exact_mod_cast hpq))).2⟩ =
    t * μ E := by
  intro t
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hInvLe : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq)
  let EqInv : Effect n :=
    ⟨(q : ℝ)⁻¹ • E.1, (effect_scale_mem E (inv_nonneg.mpr (le_of_lt hqPos)) hInvLe).1,
      (effect_scale_mem E (inv_nonneg.mpr (le_of_lt hqPos)) hInvLe).2⟩
  have hqBound : (1 - (q : ℝ) • EqInv.1).PosSemidef := by
    have hEq : (q : ℝ) • EqInv.1 = E.1 := by
      simp only [EqInv, smul_smul, mul_inv_cancel₀ (ne_of_gt hqPos), one_smul]
    rw [hEq]
    exact E.2.2
  have hqMul := effect_nat_smul μ hAdd EqInv q hqBound
  have hqEq :
      (⟨(q : ℝ) • EqInv.1, posSemidef_real_smul EqInv.2.1 (Nat.cast_nonneg q), hqBound⟩ : Effect n) =
      E := by
    apply Subtype.ext
    simp only [EqInv, smul_smul, mul_inv_cancel₀ (ne_of_gt hqPos), one_smul]
  rw [hqEq] at hqMul
  have hpBound : (1 - (p : ℝ) • EqInv.1).PosSemidef := by
    have hEq : (p : ℝ) • EqInv.1 = t • E.1 := by
      simp only [EqInv, t, smul_smul, div_eq_mul_inv]
    rw [hEq]
    exact (effect_scale_mem E (by positivity)
      ((div_le_one hqPos).mpr (by exact_mod_cast hpq))).2
  have hpMul := effect_nat_smul μ hAdd EqInv p hpBound
  have hpEq :
      (⟨(p : ℝ) • EqInv.1, posSemidef_real_smul EqInv.2.1 (Nat.cast_nonneg p), hpBound⟩ : Effect n) =
      ⟨t • E.1, (effect_scale_mem E (by positivity)
        ((div_le_one hqPos).mpr (by exact_mod_cast hpq))).1,
        (effect_scale_mem E (by positivity)
        ((div_le_one hqPos).mpr (by exact_mod_cast hpq))).2⟩ := by
    apply Subtype.ext
    simp only [EqInv, t, smul_smul, div_eq_mul_inv]
  rw [hpEq] at hpMul
  rw [hpMul, show μ EqInv = (q : ℝ)⁻¹ * μ E by
    have hqNe : (q : ℝ) ≠ 0 := ne_of_gt hqPos
    field_simp [hqNe] at hqMul ⊢
    linarith]
  simp only [t, div_eq_mul_inv]
  ring

private lemma effect_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    (E : Effect n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hM1 : (t • E.1).PosSemidef) (hM2 : (1 - t • E.1).PosSemidef) :
    μ ⟨t • E.1, hM1, hM2⟩ = t * μ E := by
  let Et : Effect n := ⟨t • E.1, hM1, hM2⟩
  have hE0 : 0 ≤ μ E := hNonneg E
  have hEt0 : 0 ≤ μ Et := hNonneg Et
  have hEtLe : μ Et ≤ μ E := by
    apply effect_mono μ hNonneg hAdd
    have hEq : E.1 - Et.1 = (1 - t) • E.1 := by
      simp only [Et, sub_smul, one_smul]
    rw [hEq]
    exact posSemidef_real_smul E.2.1 (by linarith)
  rcases hE0.eq_or_lt with hZero | hEPos
  · have : μ Et = 0 := le_antisymm (by linarith) hEt0
    rw [this, ← hZero, mul_zero]
  · apply le_antisymm
    · by_contra hLt
      push Not at hLt
      have hDiv : t < μ Et / μ E := (lt_div_iff₀ hEPos).mpr hLt
      obtain ⟨r, htr, hrDiv⟩ := exists_rat_btwn hDiv
      have hrPos : (0 : ℚ) < r := by
        have : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt ht0 htr
        exact_mod_cast this
      have hrLe1 : (r : ℝ) ≤ 1 := by
        have hDivLe : μ Et / μ E ≤ 1 := (div_le_one hEPos).mpr hEtLe
        linarith
      have hrLe1Q : r ≤ 1 := by exact_mod_cast hrLe1
      have hNumNonneg : 0 ≤ r.num := Rat.num_nonneg.mpr (le_of_lt hrPos)
      set p : ℕ := r.num.toNat
      set q : ℕ := r.den
      have hqPos : 0 < q := r.pos
      have hrEq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
        rw [Rat.cast_def]
        have hpEq : (p : ℤ) = r.num := Int.toNat_of_nonneg hNumNonneg
        have hpR : (p : ℝ) = (r.num : ℝ) := by exact_mod_cast hpEq
        rw [hpR]
      have hpq : p ≤ q := by
        have : (p : ℝ) / (q : ℝ) ≤ 1 := by rwa [← hrEq]
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
        have : (p : ℝ) ≤ (q : ℝ) := (div_le_one hqR).mp this
        exact_mod_cast this
      have hRat := effect_rat_smul μ hAdd E hqPos hpq
      have hMono : μ Et ≤ μ ⟨((p : ℝ) / (q : ℝ)) • E.1,
          (effect_scale_mem E (by positivity)
            ((div_le_one (by exact_mod_cast hqPos)).mpr (by exact_mod_cast hpq))).1,
          (effect_scale_mem E (by positivity)
            ((div_le_one (by exact_mod_cast hqPos)).mpr (by exact_mod_cast hpq))).2⟩ := by
        apply effect_mono μ hNonneg hAdd
        have hEq : ((p : ℝ) / (q : ℝ)) • E.1 - Et.1 = ((r : ℝ) - t) • E.1 := by
          simp only [Et, hrEq, sub_smul]
        rw [hEq]
        exact posSemidef_real_smul E.2.1 (by linarith)
      rw [hRat, ← hrEq] at hMono
      have : (r : ℝ) * μ E < μ Et := (lt_div_iff₀ hEPos).mp hrDiv
      linarith
    · by_contra hLt
      push Not at hLt
      have hDiv : μ Et / μ E < t := (div_lt_iff₀ hEPos).mpr hLt
      obtain ⟨r, hDivr, hrt⟩ := exists_rat_btwn hDiv
      have hrPos : (0 : ℚ) < r := by
        have h0 : 0 ≤ μ Et / μ E := div_nonneg hEt0 (le_of_lt hEPos)
        have : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt h0 hDivr
        exact_mod_cast this
      have hrLe1 : (r : ℝ) ≤ 1 := by linarith
      have hNumNonneg : 0 ≤ r.num := Rat.num_nonneg.mpr (le_of_lt hrPos)
      set p : ℕ := r.num.toNat
      set q : ℕ := r.den
      have hqPos : 0 < q := r.pos
      have hrEq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
        rw [Rat.cast_def]
        have hpEq : (p : ℤ) = r.num := Int.toNat_of_nonneg hNumNonneg
        have hpR : (p : ℝ) = (r.num : ℝ) := by exact_mod_cast hpEq
        rw [hpR]
      have hpq : p ≤ q := by
        have : (p : ℝ) / (q : ℝ) ≤ 1 := by rwa [← hrEq]
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
        have : (p : ℝ) ≤ (q : ℝ) := (div_le_one hqR).mp this
        exact_mod_cast this
      have hRat := effect_rat_smul μ hAdd E hqPos hpq
      have hMono : μ ⟨((p : ℝ) / (q : ℝ)) • E.1,
          (effect_scale_mem E (by positivity)
            ((div_le_one (by exact_mod_cast hqPos)).mpr (by exact_mod_cast hpq))).1,
          (effect_scale_mem E (by positivity)
            ((div_le_one (by exact_mod_cast hqPos)).mpr (by exact_mod_cast hpq))).2⟩ ≤ μ Et := by
        apply effect_mono μ hNonneg hAdd
        have hEq : Et.1 - ((p : ℝ) / (q : ℝ)) • E.1 = (t - (r : ℝ)) • E.1 := by
          simp only [Et, hrEq, sub_smul]
        rw [hEq]
        exact posSemidef_real_smul E.2.1 (by linarith)
      rw [hRat, ← hrEq] at hMono
      have : μ Et < (r : ℝ) * μ E := (div_lt_iff₀ hEPos).mp hDivr
      linarith

private noncomputable def muPos {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ) (A : Matrix n n ℂ) (hA : A.PosSemidef) : ℝ :=
  let c : ℝ := A.trace.re + 1
  have hc : 0 < c := by linarith [posSemidef_trace_re_nonneg hA]
  c * μ ⟨c⁻¹ • A, posSemidef_real_smul hA (inv_nonneg.mpr (le_of_lt hc)),
    effect_smul_sub_one_posSemidef hA hc (posSemidef_le_trace_add_one hA)⟩

private lemma muPos_eq_of_bound {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hBound : ((c : ℝ) • (1 : Matrix n n ℂ) - A).PosSemidef) :
    muPos μ A hA =
      c * μ ⟨c⁻¹ • A, posSemidef_real_smul hA (inv_nonneg.mpr (le_of_lt hc)),
        effect_smul_sub_one_posSemidef hA hc hBound⟩ := by
  unfold muPos
  dsimp only
  set c0 : ℝ := A.trace.re + 1
  have hc0 : 0 < c0 := by linarith [posSemidef_trace_re_nonneg hA]
  set M : ℝ := max c0 c
  have hM : 0 < M := lt_of_lt_of_le hc0 (le_max_left c0 c)
  have ht0_0 : 0 ≤ c0 / M := div_nonneg (le_of_lt hc0) (le_of_lt hM)
  have ht0_1 : c0 / M ≤ 1 := (div_le_one hM).mpr (le_max_left c0 c)
  have ht1_0 : 0 ≤ c / M := div_nonneg (le_of_lt hc) (le_of_lt hM)
  have ht1_1 : c / M ≤ 1 := (div_le_one hM).mpr (le_max_right c0 c)
  let E0 : Effect n := ⟨c0⁻¹ • A, posSemidef_real_smul hA (inv_nonneg.mpr (le_of_lt hc0)),
    effect_smul_sub_one_posSemidef hA hc0 (posSemidef_le_trace_add_one hA)⟩
  let E1 : Effect n := ⟨c⁻¹ • A, posSemidef_real_smul hA (inv_nonneg.mpr (le_of_lt hc)),
    effect_smul_sub_one_posSemidef hA hc hBound⟩
  have hEq0 : (c0 / M) • E0.1 = M⁻¹ • A := by
    simp only [E0, smul_smul]
    congr 1
    have hc0Ne : c0 ≠ 0 := ne_of_gt hc0
    field_simp [hc0Ne]
  have hEq1 : (c / M) • E1.1 = M⁻¹ • A := by
    simp only [E1, smul_smul]
    congr 1
    have hcNe : c ≠ 0 := ne_of_gt hc
    field_simp [hcNe]
  have hS0 := effect_real_smul μ hNonneg hAdd E0 ht0_0 ht0_1
    (effect_scale_mem E0 ht0_0 ht0_1).1 (effect_scale_mem E0 ht0_0 ht0_1).2
  have hS1 := effect_real_smul μ hNonneg hAdd E1 ht1_0 ht1_1
    (effect_scale_mem E1 ht1_0 ht1_1).1 (effect_scale_mem E1 ht1_0 ht1_1).2
  have hSame :
      (⟨(c0 / M) • E0.1, (effect_scale_mem E0 ht0_0 ht0_1).1,
        (effect_scale_mem E0 ht0_0 ht0_1).2⟩ : Effect n) =
      ⟨(c / M) • E1.1, (effect_scale_mem E1 ht1_0 ht1_1).1,
        (effect_scale_mem E1 ht1_0 ht1_1).2⟩ := by
    apply Subtype.ext
    change (c0 / M) • E0.1 = (c / M) • E1.1
    rw [hEq0, hEq1]
  rw [hSame] at hS0
  have hEqual : (c0 / M) * μ E0 = (c / M) * μ E1 := by linarith
  have hMNe : M ≠ 0 := ne_of_gt hM
  have : M * ((c0 / M) * μ E0) = M * ((c / M) * μ E1) := congrArg (M * ·) hEqual
  field_simp [hMNe] at this
  exact this

private lemma muPos_effect {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    (E : Effect n) :
    muPos μ E.1 E.2.1 = μ E := by
  have hBound : ((1 : ℝ) • (1 : Matrix n n ℂ) - E.1).PosSemidef := by
    simpa using E.2.2
  rw [muPos_eq_of_bound μ hNonneg hAdd E.2.1 zero_lt_one hBound]
  have hEq :
      (⟨(1 : ℝ)⁻¹ • E.1, posSemidef_real_smul E.2.1 (by norm_num),
        effect_smul_sub_one_posSemidef E.2.1 zero_lt_one hBound⟩ : Effect n) = E := by
    apply Subtype.ext
    simp
  rw [hEq, one_mul]

private lemma muPos_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    0 ≤ muPos μ A hA := by
  unfold muPos
  dsimp only
  have hc : 0 ≤ A.trace.re + 1 := by linarith [posSemidef_trace_re_nonneg hA]
  exact mul_nonneg hc (hNonneg _)

private lemma muPos_add {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    muPos μ (A + B) (hA.add hB) = muPos μ A hA + muPos μ B hB := by
  set cA : ℝ := A.trace.re + 1
  set cB : ℝ := B.trace.re + 1
  have hcA : 0 < cA := by linarith [posSemidef_trace_re_nonneg hA]
  have hcB : 0 < cB := by linarith [posSemidef_trace_re_nonneg hB]
  set c : ℝ := cA + cB
  have hc : 0 < c := by linarith
  have hBA : ((c : ℝ) • (1 : Matrix n n ℂ) - A).PosSemidef := by
    have hEq : (c : ℝ) • (1 : Matrix n n ℂ) - A = (cA • 1 - A) + cB • (1 : Matrix n n ℂ) := by
      simp only [c, add_smul]
      abel
    rw [hEq]
    exact (posSemidef_le_trace_add_one hA).add (posSemidef_real_smul Matrix.PosSemidef.one (le_of_lt hcB))
  have hBB : ((c : ℝ) • (1 : Matrix n n ℂ) - B).PosSemidef := by
    have hEq : (c : ℝ) • (1 : Matrix n n ℂ) - B = (cB • 1 - B) + cA • (1 : Matrix n n ℂ) := by
      simp only [c, add_smul]
      abel
    rw [hEq]
    exact (posSemidef_le_trace_add_one hB).add (posSemidef_real_smul Matrix.PosSemidef.one (le_of_lt hcA))
  have hBAB : ((c : ℝ) • (1 : Matrix n n ℂ) - (A + B)).PosSemidef := by
    have hEq : (c : ℝ) • (1 : Matrix n n ℂ) - (A + B) = (cA • 1 - A) + (cB • 1 - B) := by
      simp only [c, add_smul]
      abel
    rw [hEq]
    exact (posSemidef_le_trace_add_one hA).add (posSemidef_le_trace_add_one hB)
  rw [muPos_eq_of_bound μ hNonneg hAdd (hA.add hB) hc hBAB,
      muPos_eq_of_bound μ hNonneg hAdd hA hc hBA,
      muPos_eq_of_bound μ hNonneg hAdd hB hc hBB]
  let EA : Effect n := ⟨c⁻¹ • A, posSemidef_real_smul hA (inv_nonneg.mpr (le_of_lt hc)),
    effect_smul_sub_one_posSemidef hA hc hBA⟩
  let EB : Effect n := ⟨c⁻¹ • B, posSemidef_real_smul hB (inv_nonneg.mpr (le_of_lt hc)),
    effect_smul_sub_one_posSemidef hB hc hBB⟩
  have hSum : (1 - (EA.1 + EB.1)).PosSemidef := by
    have hEq : EA.1 + EB.1 = c⁻¹ • (A + B) := by simp [EA, EB, smul_add]
    rw [hEq]
    exact effect_smul_sub_one_posSemidef (hA.add hB) hc hBAB
  have hEq :
      (⟨c⁻¹ • (A + B), posSemidef_real_smul (hA.add hB) (inv_nonneg.mpr (le_of_lt hc)),
        effect_smul_sub_one_posSemidef (hA.add hB) hc hBAB⟩ : Effect n) =
      ⟨EA.1 + EB.1, EA.2.1.add EB.2.1, hSum⟩ := by
    apply Subtype.ext
    simp [EA, EB, smul_add]
  rw [hEq, hAdd EA EB hSum]
  ring

private lemma muPos_smul {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    muPos μ (r • A) (posSemidef_real_smul hA hr) = r * muPos μ A hA := by
  rcases hr.eq_or_lt with rfl | hrPos
  · have hEq : muPos μ ((0 : ℝ) • A) (posSemidef_real_smul hA le_rfl) =
        muPos μ 0 Matrix.PosSemidef.zero := by
      congr 1
      simp
    rw [hEq, zero_mul]
    have hZ := muPos_effect μ hNonneg hAdd
      ⟨0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩
    rw [hZ, effect_zero_apply μ hAdd]
  · set c : ℝ := A.trace.re + 1
    have hc : 0 < c := by linarith [posSemidef_trace_re_nonneg hA]
    have hBoundA : ((c : ℝ) • (1 : Matrix n n ℂ) - A).PosSemidef := posSemidef_le_trace_add_one hA
    have hBoundRA : (((r * c) : ℝ) • (1 : Matrix n n ℂ) - r • A).PosSemidef := by
      have hEq : ((r * c) : ℝ) • (1 : Matrix n n ℂ) - r • A = r • (c • 1 - A) := by
        rw [smul_sub, smul_smul]
      rw [hEq]
      exact posSemidef_real_smul hBoundA (le_of_lt hrPos)
    rw [muPos_eq_of_bound μ hNonneg hAdd (posSemidef_real_smul hA (le_of_lt hrPos))
          (mul_pos hrPos hc) hBoundRA,
        muPos_eq_of_bound μ hNonneg hAdd hA hc hBoundA]
    have hSame :
        (⟨(r * c)⁻¹ • (r • A),
          posSemidef_real_smul (posSemidef_real_smul hA (le_of_lt hrPos))
            (inv_nonneg.mpr (le_of_lt (mul_pos hrPos hc))),
          effect_smul_sub_one_posSemidef (posSemidef_real_smul hA (le_of_lt hrPos))
            (mul_pos hrPos hc) hBoundRA⟩ : Effect n) =
        ⟨c⁻¹ • A, posSemidef_real_smul hA (inv_nonneg.mpr (le_of_lt hc)),
          effect_smul_sub_one_posSemidef hA hc hBoundA⟩ := by
      apply Subtype.ext
      simp only [smul_smul]
      congr 1
      have hrNe : r ≠ 0 := ne_of_gt hrPos
      have hcNe : c ≠ 0 := ne_of_gt hc
      field_simp [hrNe, hcNe]
    rw [hSame]
    ring

private lemma hermitian_shift_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    let c : ℝ := (∑ i : n, |hH.eigenvalues i|) + 1
    (H + c • (1 : Matrix n n ℂ)).PosSemidef ∧ (c • (1 : Matrix n n ℂ)).PosSemidef := by
  intro c
  have hcNonneg : 0 ≤ c := by
    have : 0 ≤ ∑ i : n, |hH.eigenvalues i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  refine ⟨hermitian_add_const_posSemidef hH ?_, posSemidef_real_smul Matrix.PosSemidef.one hcNonneg⟩
  intro i
  have hAbs : |hH.eigenvalues i| ≤ ∑ j : n, |hH.eigenvalues j| :=
    Finset.single_le_sum (f := fun j => |hH.eigenvalues j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hNeg : -|hH.eigenvalues i| ≤ hH.eigenvalues i := neg_abs_le _
  linarith

private noncomputable def muHerm {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ) (H : Matrix n n ℂ) (hH : H.IsHermitian) : ℝ :=
  let c : ℝ := (∑ i : n, |hH.eigenvalues i|) + 1
  muPos μ (H + c • (1 : Matrix n n ℂ)) (hermitian_shift_posSemidef hH).1 -
  muPos μ (c • (1 : Matrix n n ℂ)) (hermitian_shift_posSemidef hH).2

private lemma muHerm_eq_sub {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    {H A B : Matrix n n ℂ} (hH : H.IsHermitian) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hEq : H = A - B) :
    muHerm μ H hH = muPos μ A hA - muPos μ B hB := by
  unfold muHerm
  dsimp only
  set c : ℝ := (∑ i : n, |hH.eigenvalues i|) + 1
  have h1 := (hermitian_shift_posSemidef hH).1
  have h2 := (hermitian_shift_posSemidef hH).2
  have hSumEq : A + c • (1 : Matrix n n ℂ) = (H + c • (1 : Matrix n n ℂ)) + B := by
    rw [hEq]
    abel
  have hL := muPos_add μ hNonneg hAdd hA h2
  have hR := muPos_add μ hNonneg hAdd h1 hB
  have hEqMu : muPos μ (A + c • (1 : Matrix n n ℂ)) (hA.add h2) =
      muPos μ ((H + c • (1 : Matrix n n ℂ)) + B) (h1.add hB) := by
    congr 1
  linarith

private lemma muHerm_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    muHerm μ A hA.isHermitian = muPos μ A hA := by
  rw [muHerm_eq_sub μ hNonneg hAdd hA.isHermitian hA Matrix.PosSemidef.zero (sub_zero A).symm]
  have hZ := muPos_effect μ hNonneg hAdd
    ⟨0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩
  rw [hZ, effect_zero_apply μ hAdd, sub_zero]

private lemma muHerm_add {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    {H1 H2 : Matrix n n ℂ} (h1 : H1.IsHermitian) (h2 : H2.IsHermitian) :
    muHerm μ (H1 + H2) (h1.add h2) = muHerm μ H1 h1 + muHerm μ H2 h2 := by
  set c1 : ℝ := (∑ i : n, |h1.eigenvalues i|) + 1
  set c2 : ℝ := (∑ i : n, |h2.eigenvalues i|) + 1
  have hA1 := (hermitian_shift_posSemidef h1).1
  have hB1 := (hermitian_shift_posSemidef h1).2
  have hA2 := (hermitian_shift_posSemidef h2).1
  have hB2 := (hermitian_shift_posSemidef h2).2
  have hDecomp :
      H1 + H2 = ((H1 + c1 • 1) + (H2 + c2 • 1)) - (c1 • 1 + c2 • 1) := by abel
  rw [muHerm_eq_sub μ hNonneg hAdd (h1.add h2) (hA1.add hA2) (hB1.add hB2) hDecomp,
      muPos_add μ hNonneg hAdd hA1 hA2, muPos_add μ hNonneg hAdd hB1 hB2]
  unfold muHerm
  dsimp only
  ring

private lemma muHerm_smul {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (r : ℝ) :
    muHerm μ (r • H) (isHermitian_real_smul hH r) = r * muHerm μ H hH := by
  set c : ℝ := (∑ i : n, |hH.eigenvalues i|) + 1
  have hA := (hermitian_shift_posSemidef hH).1
  have hB := (hermitian_shift_posSemidef hH).2
  rcases le_total 0 r with hr | hr
  · have hEq : r • H = r • (H + c • 1) - r • (c • 1) := by rw [smul_add]; abel
    rw [muHerm_eq_sub μ hNonneg hAdd (isHermitian_real_smul hH r)
          (posSemidef_real_smul hA hr) (posSemidef_real_smul hB hr) hEq,
        muPos_smul μ hNonneg hAdd hA hr, muPos_smul μ hNonneg hAdd hB hr]
    unfold muHerm
    dsimp only
    ring
  · have hrNeg : 0 ≤ -r := by linarith
    have hEq : r • H = (-r) • (c • 1) - (-r) • (H + c • 1) := by
      rw [smul_add, neg_smul, neg_smul]
      abel
    rw [muHerm_eq_sub μ hNonneg hAdd (isHermitian_real_smul hH r)
          (posSemidef_real_smul hB hrNeg) (posSemidef_real_smul hA hrNeg) hEq,
        muPos_smul μ hNonneg hAdd hB hrNeg, muPos_smul μ hNonneg hAdd hA hrNeg]
    unfold muHerm
    dsimp only
    ring

private lemma muHerm_congr {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ) {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A = B) : muHerm μ A hA = muHerm μ B hB := by
  subst hAB
  rfl

private noncomputable def rePart {n : Type*} (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ((2 : ℝ)⁻¹ : ℂ) • (X + Xᴴ)

private noncomputable def imPart {n : Type*} (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (-(Complex.I / 2)) • (X - Xᴴ)

private lemma isHermitian_rePart {n : Type*} (X : Matrix n n ℂ) : (rePart X).IsHermitian := by
  unfold rePart
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose]
  simp [add_comm]

private lemma isHermitian_imPart {n : Type*} (X : Matrix n n ℂ) : (imPart X).IsHermitian := by
  unfold imPart
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, star_div₀,
    Complex.star_def, Complex.conj_I, map_ofNat]
  ring

private lemma rePart_add {n : Type*} (X Y : Matrix n n ℂ) :
    rePart (X + Y) = rePart X + rePart Y := by
  unfold rePart
  rw [Matrix.conjTranspose_add, ← smul_add]
  congr 1
  abel

private lemma imPart_add {n : Type*} (X Y : Matrix n n ℂ) :
    imPart (X + Y) = imPart X + imPart Y := by
  unfold imPart
  rw [Matrix.conjTranspose_add, ← smul_add]
  congr 1
  abel

private lemma rePart_real_smul {n : Type*} (r : ℝ) (X : Matrix n n ℂ) :
    rePart ((r : ℝ) • X) = (r : ℝ) • rePart X := by
  unfold rePart
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    Complex.real_smul, smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]
  ring

private lemma imPart_real_smul {n : Type*} (r : ℝ) (X : Matrix n n ℂ) :
    imPart ((r : ℝ) • X) = (r : ℝ) • imPart X := by
  unfold imPart
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Complex.real_smul, smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]
  ring

private lemma rePart_I_smul {n : Type*} (X : Matrix n n ℂ) :
    rePart (Complex.I • X) = (-1 : ℝ) • imPart X := by
  unfold rePart imPart
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Complex.real_smul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I]
  push_cast
  ring

private lemma imPart_I_smul {n : Type*} (X : Matrix n n ℂ) :
    imPart (Complex.I • X) = rePart X := by
  unfold rePart imPart
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -(Complex.I / 2) * (Complex.I * X i j - -Complex.I * star (X j i))
      = -(Complex.I * Complex.I) / 2 * (X i j + star (X j i)) := by ring
    _ = ((2 : ℝ)⁻¹ : ℂ) * (X i j + star (X j i)) := by rw [hI2]; norm_num

private lemma rePart_of_hermitian {n : Type*} {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    rePart H = H := by
  unfold rePart
  rw [hH.eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  ring

private lemma imPart_of_hermitian {n : Type*} {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    imPart H = 0 := by
  unfold imPart
  rw [hH.eq, sub_self, smul_zero]

private lemma rePart_conjTranspose {n : Type*} (X : Matrix n n ℂ) :
    rePart Xᴴ = rePart X := by
  unfold rePart
  rw [Matrix.conjTranspose_conjTranspose, add_comm]

private lemma imPart_conjTranspose {n : Type*} (X : Matrix n n ℂ) :
    imPart Xᴴ = (-1 : ℝ) • imPart X := by
  unfold imPart
  rw [Matrix.conjTranspose_conjTranspose]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

private noncomputable def muComplex {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ) (X : Matrix n n ℂ) : ℂ :=
  (muHerm μ (rePart X) (isHermitian_rePart X) : ℂ) +
  Complex.I * (muHerm μ (imPart X) (isHermitian_imPart X) : ℂ)

private lemma muComplex_add {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    (X Y : Matrix n n ℂ) :
    muComplex μ (X + Y) = muComplex μ X + muComplex μ Y := by
  unfold muComplex
  have hR : muHerm μ (rePart (X + Y)) (isHermitian_rePart (X + Y)) =
      muHerm μ (rePart X) (isHermitian_rePart X) + muHerm μ (rePart Y) (isHermitian_rePart Y) := by
    rw [muHerm_congr μ (isHermitian_rePart (X + Y))
      ((isHermitian_rePart X).add (isHermitian_rePart Y)) (rePart_add X Y)]
    exact muHerm_add μ hNonneg hAdd (isHermitian_rePart X) (isHermitian_rePart Y)
  have hI : muHerm μ (imPart (X + Y)) (isHermitian_imPart (X + Y)) =
      muHerm μ (imPart X) (isHermitian_imPart X) + muHerm μ (imPart Y) (isHermitian_imPart Y) := by
    rw [muHerm_congr μ (isHermitian_imPart (X + Y))
      ((isHermitian_imPart X).add (isHermitian_imPart Y)) (imPart_add X Y)]
    exact muHerm_add μ hNonneg hAdd (isHermitian_imPart X) (isHermitian_imPart Y)
  rw [hR, hI]
  push_cast
  ring

private lemma muComplex_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    (r : ℝ) (X : Matrix n n ℂ) :
    muComplex μ ((r : ℝ) • X) = (r : ℂ) * muComplex μ X := by
  unfold muComplex
  have hR : muHerm μ (rePart ((r : ℝ) • X)) (isHermitian_rePart _) =
      r * muHerm μ (rePart X) (isHermitian_rePart X) := by
    rw [muHerm_congr μ (isHermitian_rePart _)
      (isHermitian_real_smul (isHermitian_rePart X) r) (rePart_real_smul r X)]
    exact muHerm_smul μ hNonneg hAdd (isHermitian_rePart X) r
  have hI : muHerm μ (imPart ((r : ℝ) • X)) (isHermitian_imPart _) =
      r * muHerm μ (imPart X) (isHermitian_imPart X) := by
    rw [muHerm_congr μ (isHermitian_imPart _)
      (isHermitian_real_smul (isHermitian_imPart X) r) (imPart_real_smul r X)]
    exact muHerm_smul μ hNonneg hAdd (isHermitian_imPart X) r
  rw [hR, hI]
  push_cast
  ring

private lemma muComplex_I_smul {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    (X : Matrix n n ℂ) :
    muComplex μ (Complex.I • X) = Complex.I * muComplex μ X := by
  unfold muComplex
  have hR : muHerm μ (rePart (Complex.I • X)) (isHermitian_rePart _) =
      -muHerm μ (imPart X) (isHermitian_imPart X) := by
    have hEq := muHerm_smul μ hNonneg hAdd (isHermitian_imPart X) (-1)
    have h1 : muHerm μ (rePart (Complex.I • X)) (isHermitian_rePart _) =
        muHerm μ ((-1 : ℝ) • imPart X) (isHermitian_real_smul (isHermitian_imPart X) (-1)) := by
      congr 1
      exact rePart_I_smul X
    rw [h1, hEq]
    ring
  have hI : muHerm μ (imPart (Complex.I • X)) (isHermitian_imPart _) =
      muHerm μ (rePart X) (isHermitian_rePart X) := by
    congr 1
    exact imPart_I_smul X
  rw [hR, hI]
  push_cast
  calc
    -(muHerm μ (imPart X) (isHermitian_imPart X) : ℂ) +
      Complex.I * (muHerm μ (rePart X) (isHermitian_rePart X) : ℂ)
      = Complex.I * (muHerm μ (rePart X) (isHermitian_rePart X) : ℂ) +
        (Complex.I * Complex.I) * (muHerm μ (imPart X) (isHermitian_imPart X) : ℂ) := by
          rw [Complex.I_mul_I]; ring
    _ = Complex.I * ((muHerm μ (rePart X) (isHermitian_rePart X) : ℂ) +
        Complex.I * (muHerm μ (imPart X) (isHermitian_imPart X) : ℂ)) := by ring

private lemma muComplex_smul {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    (z : ℂ) (X : Matrix n n ℂ) :
    muComplex μ (z • X) = z * muComplex μ X := by
  have hz : z • X = (z.re : ℝ) • X + (z.im : ℝ) • (Complex.I • X) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
    have hre : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hre]
    ring
  rw [hz, muComplex_add μ hNonneg hAdd, muComplex_real_smul μ hNonneg hAdd,
      muComplex_real_smul μ hNonneg hAdd, muComplex_I_smul μ hNonneg hAdd]
  have hre : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  calc
    (z.re : ℂ) * muComplex μ X + (z.im : ℂ) * (Complex.I * muComplex μ X)
      = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * muComplex μ X := by ring
    _ = z * muComplex μ X := by rw [hre]

private lemma muComplex_sum {n ι : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    (s : Finset ι) (f : ι → Matrix n n ℂ) :
    muComplex μ (∑ i ∈ s, f i) = ∑ i ∈ s, muComplex μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := muComplex_smul μ hNonneg hAdd 0 (0 : Matrix n n ℂ)
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, muComplex_add μ hNonneg hAdd, ih]

private lemma muComplex_of_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    muComplex μ H = (muHerm μ H hH : ℂ) := by
  unfold muComplex
  have hR : muHerm μ (rePart H) (isHermitian_rePart H) = muHerm μ H hH := by
    congr 1
    exact rePart_of_hermitian hH
  have hI : muHerm μ (imPart H) (isHermitian_imPart H) = 0 := by
    have h1 : muHerm μ (imPart H) (isHermitian_imPart H) =
        muHerm μ 0 Matrix.isHermitian_zero := by
      congr 1
      exact imPart_of_hermitian hH
    rw [h1, muHerm_posSemidef μ hNonneg hAdd Matrix.PosSemidef.zero]
    rw [muPos_effect μ hNonneg hAdd
      ⟨0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩]
    exact effect_zero_apply μ hAdd
  rw [hR, hI]
  simp

private lemma muComplex_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F)
    (X : Matrix n n ℂ) :
    muComplex μ Xᴴ = star (muComplex μ X) := by
  unfold muComplex
  have hR : muHerm μ (rePart Xᴴ) (isHermitian_rePart Xᴴ) =
      muHerm μ (rePart X) (isHermitian_rePart X) := by
    congr 1
    exact rePart_conjTranspose X
  have hI : muHerm μ (imPart Xᴴ) (isHermitian_imPart Xᴴ) =
      -muHerm μ (imPart X) (isHermitian_imPart X) := by
    have hEq := muHerm_smul μ hNonneg hAdd (isHermitian_imPart X) (-1)
    have h1 : muHerm μ (imPart Xᴴ) (isHermitian_imPart Xᴴ) =
        muHerm μ ((-1 : ℝ) • imPart X) (isHermitian_real_smul (isHermitian_imPart X) (-1)) := by
      congr 1
      exact imPart_conjTranspose X
    rw [h1, hEq]
    ring
  rw [hR, hI]
  simp only [Complex.ofReal_neg, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  ring

private lemma matrix_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) :
    X = ∑ j : n, ∑ i : n, X j i • Matrix.single j i (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hib
      simp [hib]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · intro j _ hja
    apply Finset.sum_eq_zero
    intro i _
    simp [hja]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma trace_mul_vecMulVec_self_star {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (x : n → ℂ) :
    (M * Matrix.vecMulVec x (star x)).trace = star x ⬝ᵥ (M *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Theorem 1 (Continuity-Free Busch-Gleason Born Rule Uniqueness):
For every finite dimension (`[Fintype n] [DecidableEq n]`), any nonnegative, normalized, finitely
additive probability assignment `μ : Effect n → ℝ` on quantum effects `0 ≤ E ≤ 1` (with NO
continuity assumption) is represented by a UNIQUE positive-semidefinite density matrix
`ρ : Matrix n n ℂ` with `ρ.trace = 1`, satisfying `(ρ * E.val).trace = (μ E : ℂ)` and
`(ρ * E.val).trace.re = μ E` for every effect `E`. -/
theorem thm_finite_busch_gleason_born_uniqueness
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Effect n → ℝ)
    (hNonneg : ∀ E : Effect n, 0 ≤ μ E)
    (hOne : μ ⟨1, Matrix.PosSemidef.one, by simpa using Matrix.PosSemidef.zero⟩ = 1)
    (hAdd : ∀ (E F : Effect n) (hEF : (1 - (E.1 + F.1)).PosSemidef),
      μ ⟨E.1 + F.1, E.2.1.add F.2.1, hEF⟩ = μ E + μ F) :
    ∃! ρ : Matrix n n ℂ,
      ρ.PosSemidef ∧
      ρ.trace = 1 ∧
      (∀ E : Effect n, (ρ * E.1).trace = (μ E : ℂ)) ∧
      (∀ E : Effect n, (ρ * E.1).trace.re = μ E) := by
  let ρ : Matrix n n ℂ := Matrix.of fun i j => muComplex μ (Matrix.single j i (1 : ℂ))
  have hTraceEq : ∀ X : Matrix n n ℂ, (ρ * X).trace = muComplex μ X := by
    intro X
    conv_rhs => rw [matrix_eq_sum_single X]
    rw [muComplex_sum μ hNonneg hAdd]
    have hR :
        ∑ j : n, muComplex μ (∑ i : n, X j i • Matrix.single j i (1 : ℂ)) =
        ∑ j : n, ∑ i : n, X j i * ρ i j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [muComplex_sum μ hNonneg hAdd]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [muComplex_smul μ hNonneg hAdd]
      rfl
    rw [hR, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hHerm : ρ.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, ρ, Matrix.of_apply]
    rw [← muComplex_conjTranspose μ hNonneg hAdd]
    congr 1
    ext a b
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  have hPSD : ρ.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
    rw [← trace_mul_vecMulVec_self_star ρ x, hTraceEq]
    have hPx : (Matrix.vecMulVec x (star x)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
    rw [muComplex_of_hermitian μ hNonneg hAdd hPx.isHermitian,
        muHerm_posSemidef μ hNonneg hAdd hPx]
    exact complex_ofReal_nonneg (muPos_nonneg μ hNonneg hPx)
  have hEffectTrace : ∀ E : Effect n, (ρ * E.1).trace = (μ E : ℂ) := by
    intro E
    rw [hTraceEq, muComplex_of_hermitian μ hNonneg hAdd E.2.1.isHermitian,
        muHerm_posSemidef μ hNonneg hAdd E.2.1, muPos_effect μ hNonneg hAdd E]
  have hEffectRe : ∀ E : Effect n, (ρ * E.1).trace.re = μ E := by
    intro E
    rw [hEffectTrace E]
    simp
  have hTraceOne : ρ.trace = 1 := by
    have h := hEffectTrace ⟨1, Matrix.PosSemidef.one, by simpa using Matrix.PosSemidef.zero⟩
    simpa [hOne] using h
  refine ⟨ρ, ⟨hPSD, hTraceOne, hEffectTrace, hEffectRe⟩, ?_⟩
  intro σ ⟨hσPSD, _, _, hσRe⟩
  let Δ : Matrix n n ℂ := σ - ρ
  have hΔHerm : Δ.IsHermitian := hσPSD.isHermitian.sub hPSD.isHermitian
  have hQuadZero : ∀ x : n → ℂ, (star x ⬝ᵥ (Δ *ᵥ x)).re = 0 := by
    intro x
    let Px : Matrix n n ℂ := Matrix.vecMulVec x (star x)
    have hPx : Px.PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
    set c : ℝ := Px.trace.re + 1
    have hc : 0 < c := by linarith [posSemidef_trace_re_nonneg hPx]
    let Ex : Effect n := ⟨c⁻¹ • Px, posSemidef_real_smul hPx (inv_nonneg.mpr (le_of_lt hc)),
      effect_smul_sub_one_posSemidef hPx hc (posSemidef_le_trace_add_one hPx)⟩
    have hDiff : (Δ * Ex.1).trace.re = 0 := by
      have hMul : Δ * Ex.1 = σ * Ex.1 - ρ * Ex.1 := sub_mul σ ρ Ex.1
      rw [hMul, Matrix.trace_sub, Complex.sub_re, hσRe Ex, hEffectRe Ex, sub_self]
    have hScale : (Δ * Ex.1).trace = ((c⁻¹ : ℝ) : ℂ) * (Δ * Px).trace := by
      change (Δ * (c⁻¹ • Px)).trace = ((c⁻¹ : ℝ) : ℂ) * (Δ * Px).trace
      rw [real_smul_eq_complex_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hScale] at hDiff
    have hDiffRe : c⁻¹ * (Δ * Px).trace.re = 0 := by
      simpa [Complex.mul_re] using hDiff
    have hInvNe : c⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hc)
    have hTr0 : (Δ * Px).trace.re = 0 := (mul_eq_zero.mp hDiffRe).resolve_left hInvNe
    rwa [trace_mul_vecMulVec_self_star Δ x] at hTr0
  have hEigZero : ∀ i : n, hΔHerm.eigenvalues i = 0 := by
    intro i
    rw [hΔHerm.eigenvalues_eq i]
    exact hQuadZero ⇑(hΔHerm.eigenvectorBasis i)
  have hΔZero : Δ = 0 := by
    rw [hermitian_eq_unitary_diag hΔHerm]
    have hD0 : Matrix.diagonal (fun i => (hΔHerm.eigenvalues i : ℂ)) = 0 := by
      ext i j
      simp [Matrix.diagonal_apply, hEigZero]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp hΔZero

/-! ## Section 2: Operator-Level Klein Inequality (Quantum Relative Entropy Non-Negativity) -/

/-- Spectral matrix logarithm `U * diag(log λ_i) * Uᴴ` defined on Hermitian complex matrices via
    Mathlib's spectral theorem `Matrix.IsHermitian.eigenvectorUnitary`. -/
noncomputable def matLog {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  if hA : A.IsHermitian then
    (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (Real.log (hA.eigenvalues i) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ
  else 0

private lemma matLog_eq_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    matLog A =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (Real.log (hA.eigenvalues i) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
  dite_eq_left hA

private lemma complex_mul_star_re (z : ℂ) : (z * star z).re = Complex.normSq z := by
  simp [Complex.normSq_apply, Complex.mul_re]

private lemma complex_star_mul_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [Complex.normSq_apply, Complex.mul_re]

private lemma scalar_klein_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - (a - b) ∧
    (a * Real.log (a / b) - (a - b) = 0 ↔ a = b) := by
  have hbaPos : 0 < b / a := div_pos hb ha
  have hLogLe : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos hbaPos
  have hId : a * Real.log (a / b) - (a - b) = a * (b / a - 1 - Real.log (b / a)) := by
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
    have haNe : a ≠ 0 := ne_of_gt ha
    field_simp [haNe]
    ring
  refine ⟨by rw [hId]; exact mul_nonneg (le_of_lt ha) (by linarith), ?_⟩
  constructor
  · intro hZero
    rw [hId] at hZero
    have hFac : b / a - 1 - Real.log (b / a) = 0 :=
      (mul_eq_zero.mp hZero).resolve_left (ne_of_gt ha)
    have hEq1 : b / a = 1 := by
      by_contra hNe
      have hStrict := Real.log_lt_sub_one_of_pos hbaPos hNe
      linarith
    have haNe : a ≠ 0 := ne_of_gt ha
    have : b = a := (div_eq_one_iff_eq haNe).mp hEq1
    exact this.symm
  · intro hEq
    subst hEq
    simp [div_self (ne_of_gt ha)]

private lemma trace_diag_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    (d1 d2 : n → ℝ) (W : Matrix n n ℂ) :
    (Matrix.diagonal (fun i => (d1 i : ℂ)) * W *
      Matrix.diagonal (fun j => (d2 j : ℂ)) * Wᴴ).trace.re =
    ∑ i : n, ∑ j : n, Complex.normSq (W i j) * (d1 i * d2 j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hNorm : W i j * star (W i j) = (Complex.normSq (W i j) : ℂ) := Complex.mul_conj (W i j)
  have hReorder :
      (d1 i : ℂ) * W i j * (d2 j : ℂ) * star (W i j) =
      (W i j * star (W i j)) * ((d1 i * d2 j : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hReorder, hNorm]
  simp [Complex.mul_re]

/-- Theorem 2 (Operator-Level Klein Inequality and Quantum Relative Entropy Non-Negativity):
For all strictly positive definite complex matrices `ρ, σ : Matrix n n ℂ`,
`0 ≤ (ρ * (matLog ρ - matLog σ) - (ρ - σ)).trace.re`, with equality if and only if `ρ = σ`.
In particular, for normalized density operators (`ρ.trace = 1`, `σ.trace = 1`), the quantum
relative entropy `S(ρ ‖ σ) = (ρ * (matLog ρ - matLog σ)).trace.re` is nonnegative and vanishes
if and only if `ρ = σ`. -/
theorem thm_operator_klein_relative_entropy_positivity
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    0 ≤ (ρ * (matLog ρ - matLog σ) - (ρ - σ)).trace.re ∧
    ((ρ * (matLog ρ - matLog σ) - (ρ - σ)).trace.re = 0 ↔ ρ = σ) ∧
    (ρ.trace = 1 → σ.trace = 1 →
      0 ≤ (ρ * (matLog ρ - matLog σ)).trace.re ∧
      ((ρ * (matLog ρ - matLog σ)).trace.re = 0 ↔ ρ = σ)) := by
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let lam : n → ℝ := hρ.isHermitian.eigenvalues
  let mu : n → ℝ := hσ.isHermitian.eigenvalues
  have hLamPos : ∀ i : n, 0 < lam i := fun i => hρ.eigenvalues_pos i
  have hMuPos : ∀ j : n, 0 < mu j := fun j => hσ.eigenvalues_pos j
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hρ.isHermitian.eigenvectorUnitary
  have hUHU : Uᴴ * U = 1 := conjTranspose_mul_unitary hρ.isHermitian.eigenvectorUnitary
  have hVV : V * Vᴴ = 1 := unitary_mul_conjTranspose hσ.isHermitian.eigenvectorUnitary
  have hVHV : Vᴴ * V = 1 := conjTranspose_mul_unitary hσ.isHermitian.eigenvectorUnitary
  let W : Matrix n n ℂ := Uᴴ * V
  have hWH : Wᴴ = Vᴴ * U := by
    simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hWWH : W * Wᴴ = 1 := by
    calc
      W * Wᴴ = Uᴴ * (V * Vᴴ) * U := by simp only [W, hWH, Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hVV, Matrix.mul_one]
      _ = 1 := hUHU
  have hWHW : Wᴴ * W = 1 := by
    calc
      Wᴴ * W = Vᴴ * (U * Uᴴ) * V := by simp only [W, hWH, Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [hUU, Matrix.mul_one]
      _ = 1 := hVHV
  have hRowSum : ∀ i : n, ∑ j : n, Complex.normSq (W i j) = 1 := by
    intro i
    have hEntry : (W * Wᴴ) i i = 1 := by rw [hWWH]; simp
    have hRe := congrArg Complex.re hEntry
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hRe
    convert hRe using 1
    refine Finset.sum_congr rfl fun j _ => (complex_mul_star_re (W i j)).symm
  have hColSum : ∀ j : n, ∑ i : n, Complex.normSq (W i j) = 1 := by
    intro j
    have hEntry : (Wᴴ * W) j j = 1 := by rw [hWHW]; simp
    have hRe := congrArg Complex.re hEntry
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hRe
    convert hRe using 1
    refine Finset.sum_congr rfl fun i _ => (complex_star_mul_re (W i j)).symm
  have hρEq : ρ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ :=
    hermitian_eq_unitary_diag hρ.isHermitian
  have hσEq : σ = V * Matrix.diagonal (fun j => (mu j : ℂ)) * Vᴴ :=
    hermitian_eq_unitary_diag hσ.isHermitian
  have hLogρ : matLog ρ = U * Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * Uᴴ :=
    matLog_eq_of_isHermitian hρ.isHermitian
  have hLogσ : matLog σ = V * Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Vᴴ :=
    matLog_eq_of_isHermitian hσ.isHermitian
  have hTr1 : (ρ * matLog ρ).trace.re = ∑ i : n, lam i * Real.log (lam i) := by
    have hProd :
        ρ * matLog ρ =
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
              rw [hUHU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((lam i * Real.log (lam i) : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2
              ext i
              simp
    rw [hProd, Matrix.trace_mul_cycle, hUHU, Matrix.one_mul, Matrix.trace_diagonal]
    simp
  have hTr2 : (ρ * matLog σ).trace.re =
      ∑ i : n, ∑ j : n, Complex.normSq (W i j) * (lam i * Real.log (mu j)) := by
    have hCyc :
        (ρ * matLog σ).trace =
        (Matrix.diagonal (fun i => (lam i : ℂ)) * W *
          Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Wᴴ).trace := by
      rw [hρEq, hLogσ]
      calc
        (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ *
            (V * Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Vᴴ)).trace
          = (U * (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * V) *
              Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Vᴴ)).trace := by
                simp only [Matrix.mul_assoc]
        _ = ((Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * V) *
              Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Vᴴ) * U).trace := by
                rw [Matrix.trace_mul_comm]
        _ = (Matrix.diagonal (fun i => (lam i : ℂ)) * W *
              Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Wᴴ).trace := by
                simp only [W, hWH, Matrix.mul_assoc]
    rw [hCyc]
    exact trace_diag_unitary_diag lam (fun j => Real.log (mu j)) W
  have hTrρ : ρ.trace.re = ∑ i : n, lam i := trace_re_eq_sum_eigenvalues hρ.isHermitian
  have hTrσ : σ.trace.re = ∑ j : n, mu j := trace_re_eq_sum_eigenvalues hσ.isHermitian
  have hMaster :
      (ρ * (matLog ρ - matLog σ) - (ρ - σ)).trace.re =
      ∑ i : n, ∑ j : n,
        Complex.normSq (W i j) * (lam i * Real.log (lam i / mu j) - (lam i - mu j)) := by
    have hLin :
        (ρ * (matLog ρ - matLog σ) - (ρ - σ)).trace.re =
        (ρ * matLog ρ).trace.re - (ρ * matLog σ).trace.re - (ρ.trace.re - σ.trace.re) := by
      rw [mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      simp
    rw [hLin, hTr1, hTr2, hTrρ, hTrσ]
    have hExp1 : (∑ i : n, lam i * Real.log (lam i)) =
        ∑ i : n, ∑ j : n, Complex.normSq (W i j) * (lam i * Real.log (lam i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hRowSum i, one_mul]
    have hExp2 : (∑ i : n, lam i) = ∑ i : n, ∑ j : n, Complex.normSq (W i j) * lam i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hRowSum i, one_mul]
    have hExp3 : (∑ j : n, mu j) = ∑ i : n, ∑ j : n, Complex.normSq (W i j) * mu j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hColSum j, one_mul]
    rw [hExp1, hExp2, hExp3]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_div (ne_of_gt (hLamPos i)) (ne_of_gt (hMuPos j))]
    ring
  have hTermNonneg : ∀ i j : n,
      0 ≤ Complex.normSq (W i j) * (lam i * Real.log (lam i / mu j) - (lam i - mu j)) := by
    intro i j
    exact mul_nonneg (Complex.normSq_nonneg _) (scalar_klein_pair (hLamPos i) (hMuPos j)).1
  have hMainNonneg : 0 ≤ (ρ * (matLog ρ - matLog σ) - (ρ - σ)).trace.re := by
    rw [hMaster]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hTermNonneg i j
  have hMainEq : ((ρ * (matLog ρ - matLog σ) - (ρ - σ)).trace.re = 0 ↔ ρ = σ) := by
    constructor
    · intro hZero
      rw [hMaster] at hZero
      have hOuter := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => hTermNonneg i j)).mp hZero
      have hIntertwine :
          Matrix.diagonal (fun i => (lam i : ℂ)) * W =
          W * Matrix.diagonal (fun j => (mu j : ℂ)) := by
        ext i j
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
        have hInner := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hTermNonneg i k)).mp
          (hOuter i (Finset.mem_univ i)) j (Finset.mem_univ j)
        rcases mul_eq_zero.mp hInner with hW0 | hK0
        · have hWij : W i j = 0 := Complex.normSq_eq_zero.mp hW0
          simp [hWij]
        · have hEq : lam i = mu j := (scalar_klein_pair (hLamPos i) (hMuPos j)).2.mp hK0
          rw [hEq]
          ring
      have hUW : U * W = V := by
        calc
          U * W = (U * Uᴴ) * V := by simp only [W, Matrix.mul_assoc]
          _ = V := by rw [hUU, Matrix.one_mul]
      have hWVH : W * Vᴴ = Uᴴ := by
        calc
          W * Vᴴ = Uᴴ * (V * Vᴴ) := by simp only [W, Matrix.mul_assoc]
          _ = Uᴴ := by rw [hVV, Matrix.mul_one]
      calc
        ρ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := hρEq
        _ = U * (Matrix.diagonal (fun i => (lam i : ℂ)) * W) * Vᴴ := by
              rw [← hWVH]; simp only [Matrix.mul_assoc]
        _ = U * (W * Matrix.diagonal (fun j => (mu j : ℂ))) * Vᴴ := by rw [hIntertwine]
        _ = (U * W) * Matrix.diagonal (fun j => (mu j : ℂ)) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun j => (mu j : ℂ)) * Vᴴ := by rw [hUW]
        _ = σ := hσEq.symm
    · intro hEq
      subst hEq
      simp
  refine ⟨hMainNonneg, hMainEq, ?_⟩
  intro hTrρ1 hTrσ1
  have hDiffEq : (ρ * (matLog ρ - matLog σ) - (ρ - σ)).trace.re =
      (ρ * (matLog ρ - matLog σ)).trace.re := by
    rw [Matrix.trace_sub, Matrix.trace_sub, hTrρ1, hTrσ1, sub_self, sub_zero]
  rw [← hDiffEq]
  exact ⟨hMainNonneg, hMainEq⟩

/-! ## Section 3: Jacobi's Determinant Derivative Formula and First-Principles Euclidean `n`-Simplex Schläfli Identity -/

/-- Edge matrix of an `n`-simplex with vertices `p : Fin (n + 1) → Fin n → ℝ`: row `k` is
    `p (k.succ) - p 0`. -/
def simplexEdgeMatrix {n : ℕ} (p : Fin (n + 1) → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k μ => p k.succ μ - p 0 μ

/-- Barycentric coordinate gradient vectors `w_0, …, w_n ∈ ℝ^n` of an `n`-simplex:
    `w (k.succ)` is column `k` of `(simplexEdgeMatrix p)⁻¹`, and `w 0 = -∑ k, w (k.succ)`. -/
noncomputable def simplexBaryGrad {n : ℕ} (p : Fin (n + 1) → Fin n → ℝ) :
    Fin (n + 1) → Fin n → ℝ :=
  Fin.cases
    (fun μ => -∑ k : Fin n, (simplexEdgeMatrix p)⁻¹ μ k)
    (fun k μ => (simplexEdgeMatrix p)⁻¹ μ k)

/-- Squared Euclidean norm `∑ μ, (v μ)^2` on `Fin n → ℝ`. -/
def simplexNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, v μ * v μ

/-- Euclidean norm `√(∑ μ, (v μ)^2)` on `Fin n → ℝ`. -/
noncomputable def simplexNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (simplexNormSq v)

/-- Euclidean `n`-volume `|det E| / n!` of an `n`-simplex. -/
noncomputable def simplexVolume {n : ℕ} (p : Fin (n + 1) → Fin n → ℝ) : ℝ :=
  |(simplexEdgeMatrix p).det| / (Nat.factorial n : ℝ)

/-- Euclidean `(n - 1)`-volume `A_i = n V ‖w_i‖` of the facet opposite vertex `p_i`. -/
noncomputable def simplexFacetArea {n : ℕ} (p : Fin (n + 1) → Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  (n : ℝ) * simplexVolume p * simplexNorm (simplexBaryGrad p i)

/-- Unit outward normal `u_i = -‖w_i‖⁻¹ • w_i` to the facet opposite vertex `p_i`. -/
noncomputable def simplexOutwardNormal {n : ℕ} (p : Fin (n + 1) → Fin n → ℝ)
    (i : Fin (n + 1)) : Fin n → ℝ :=
  (-(simplexNorm (simplexBaryGrad p i))⁻¹) • simplexBaryGrad p i

/-- Interior dihedral angle `θ_{ij} = arccos(-⟨u_i, u_j⟩)` between facets `F_i` and `F_j`. -/
noncomputable def simplexDihedral {n : ℕ} (p : Fin (n + 1) → Fin n → ℝ)
    (i j : Fin (n + 1)) : ℝ :=
  Real.arccos (-(dotProduct (simplexOutwardNormal p i) (simplexOutwardNormal p j)))

/-- Euclidean `(n - 2)`-volume `V_{ij} = n (n - 1) V ‖w_i‖ ‖w_j‖ sin θ_{ij}` of the ridge
    `F_i ∩ F_j` opposite edge `(p_i, p_j)`. -/
noncomputable def simplexRidgeVolume {n : ℕ} (p : Fin (n + 1) → Fin n → ℝ)
    (i j : Fin (n + 1)) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * simplexVolume p *
    simplexNorm (simplexBaryGrad p i) * simplexNorm (simplexBaryGrad p j) *
    Real.sin (simplexDihedral p i j)

/-- Unordered pairs `{i, j}` (`i < j`) indexing the `C(n + 1, 2)` codimension-2 ridges of an
    `n`-simplex. -/
abbrev SimplexRidge (n : ℕ) :=
  {e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2}

private lemma jacobi_det_hasDerivAt {m : Type*} [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix m m ℝ) (A' : Matrix m m ℝ) (t₀ : ℝ)
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t₀) :
    HasDerivAt (fun t => (A t).det) (Matrix.trace ((A t₀).adjugate * A')) t₀ := by
  have hDet : (fun t => (A t).det) =
      fun t => ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : m, A t (σ i) i := by
    funext t
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hDet]
  have hTerm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm m)),
      HasDerivAt (fun t => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : m, A t (σ i) i)
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ k : m, (∏ i ∈ Finset.univ.erase k, A t₀ (σ i) i) * A' (σ k) k) t₀ := by
    intro σ _
    have hProd : HasDerivAt (fun t => ∏ i : m, A t (σ i) i)
        (∑ k : m, (∏ i ∈ Finset.univ.erase k, A t₀ (σ i) i) * A' (σ k) k) t₀ := by
      simpa [smul_eq_mul] using
        HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset m))
          (f := fun i t => A t (σ i) i) (f' := fun i => A' (σ i) i)
          (fun i _ => hA (σ i) i)
    exact hProd.const_mul _
  have hSum := HasDerivAt.fun_sum hTerm
  convert hSum using 1
  have hExpand :
      (∑ σ : Equiv.Perm m,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ k : m, (∏ i ∈ Finset.univ.erase k, A t₀ (σ i) i) * A' (σ k) k) =
      ∑ k : m, ∑ σ : Equiv.Perm m,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (A' (σ k) k * ∏ i ∈ Finset.univ.erase k, A t₀ (σ i) i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [hExpand]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hCramer :
      (∑ σ : Equiv.Perm m,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (A' (σ k) k * ∏ i ∈ Finset.univ.erase k, A t₀ (σ i) i)) =
      Matrix.cramer (A t₀) (fun r => A' r k) k := by
    rw [Matrix.cramer_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp [Matrix.updateCol_self]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
  rw [hCramer, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma adjugate_entry_hasDerivAt {m : Type*} [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix m m ℝ) (A' : Matrix m m ℝ) (t₀ : ℝ)
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t₀) (μ k : m) :
    ∃ d : ℝ, HasDerivAt (fun t => (A t).adjugate μ k) d t₀ := by
  let B : ℝ → Matrix m m ℝ := fun t => (A t).updateRow k (Pi.single μ 1)
  let B' : Matrix m m ℝ := A'.updateRow k 0
  have hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) t₀ := by
    intro i j
    by_cases hik : i = k
    · subst hik
      simp only [B, B', Matrix.updateRow_self, Pi.zero_apply]
      exact hasDerivAt_const t₀ _
    · simp only [B, B', Matrix.updateRow_ne hik]
      exact hA i j
  refine ⟨Matrix.trace ((B t₀).adjugate * B'), ?_⟩
  have hEq : (fun t => (A t).adjugate μ k) = fun t => (B t).det := by
    funext t
    rw [Matrix.adjugate_apply]
  rw [hEq]
  exact jacobi_det_hasDerivAt B B' t₀ hB

private lemma matrix_inv_entry_hasDerivAt {m : Type*} [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix m m ℝ) (A' : Matrix m m ℝ) (t₀ : ℝ)
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t₀)
    (hDet : (A t₀).det ≠ 0) (μ k : m) :
    ∃ d : ℝ, HasDerivAt (fun t => (A t)⁻¹ μ k) d t₀ := by
  have hDetDeriv := jacobi_det_hasDerivAt A A' t₀ hA
  have hInvDet := hDetDeriv.fun_inv hDet
  obtain ⟨dAdj, hAdjDeriv⟩ := adjugate_entry_hasDerivAt A A' t₀ hA μ k
  have hEq : (fun t => (A t)⁻¹ μ k) = fun t => ((A t).det)⁻¹ * (A t).adjugate μ k := by
    funext t
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  have hProd := hInvDet.fun_mul hAdjDeriv
  exact ⟨_, by rwa [← hEq] at hProd⟩

private lemma simplexBaryGrad_sum_zero {n : ℕ} (p : Fin (n + 1) → Fin n → ℝ) :
    ∑ i : Fin (n + 1), simplexBaryGrad p i = 0 := by
  ext μ
  simp only [Finset.sum_apply, Fin.sum_univ_succ, simplexBaryGrad, Fin.cases_zero, Fin.cases_succ,
    Pi.zero_apply]
  ring

private lemma simplexBaryGrad_dot_edge {n : ℕ} {p : Fin (n + 1) → Fin n → ℝ}
    (hDet : (simplexEdgeMatrix p).det ≠ 0) (i j : Fin (n + 1)) :
    dotProduct (simplexBaryGrad p i) (p j - p 0) =
      (if i = j then (1 : ℝ) else 0) - (if i = 0 then (1 : ℝ) else 0) := by
  have hInv : simplexEdgeMatrix p * (simplexEdgeMatrix p)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (simplexEdgeMatrix p) (isUnit_iff_ne_zero.mpr hDet)
  have hSucc : ∀ (k l : Fin n),
      dotProduct (simplexBaryGrad p k.succ) (p l.succ - p 0) = if k = l then 1 else 0 := by
    intro k l
    have hEntry := congrFun (congrFun hInv l) k
    simp only [Matrix.mul_apply, Matrix.one_apply] at hEntry
    have hEntry' : (∑ μ : Fin n, (p l.succ μ - p 0 μ) * (simplexEdgeMatrix p)⁻¹ μ k) =
        if l = k then 1 else 0 := by
      simpa [simplexEdgeMatrix] using hEntry
    simp only [dotProduct, simplexBaryGrad, Fin.cases_succ, Pi.sub_apply]
    have hComm : (∑ μ : Fin n, (simplexEdgeMatrix p)⁻¹ μ k * (p l.succ μ - p 0 μ)) =
        ∑ μ : Fin n, (p l.succ μ - p 0 μ) * (simplexEdgeMatrix p)⁻¹ μ k := by
      refine Finset.sum_congr rfl fun μ _ => mul_comm _ _
    rw [hComm, hEntry']
    by_cases hkl : k = l <;> simp [hkl, eq_comm]
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp [dotProduct]
    · simp only [Fin.succ_ne_zero, ↓reduceIte, zero_sub, eq_comm]
      simp only [dotProduct, simplexBaryGrad, Fin.cases_zero, Pi.sub_apply, neg_mul,
        Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hSum : (∑ k : Fin n, ∑ μ : Fin n, (simplexEdgeMatrix p)⁻¹ μ k * (p l.succ μ - p 0 μ)) =
          ∑ k : Fin n, (if k = l then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simpa [dotProduct, simplexBaryGrad, Fin.cases_succ, Pi.sub_apply] using hSucc k l
      rw [hSum]
      simp
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp [dotProduct]
    · simpa [Fin.succ_inj, Fin.succ_ne_zero] using hSucc k l

private lemma simplexBaryGrad_dot_diff {n : ℕ} {p : Fin (n + 1) → Fin n → ℝ}
    (hDet : (simplexEdgeMatrix p).det ≠ 0) (i j m : Fin (n + 1)) :
    dotProduct (simplexBaryGrad p i) (p j - p m) =
      (if i = j then (1 : ℝ) else 0) - (if i = m then (1 : ℝ) else 0) := by
  have hDiff : p j - p m = (p j - p 0) - (p m - p 0) := by ext μ; simp
  rw [hDiff, dotProduct_sub, simplexBaryGrad_dot_edge hDet i j, simplexBaryGrad_dot_edge hDet i m]
  ring

private lemma simplexNormSq_baryGrad_pos {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → Fin n → ℝ}
    (hDet : (simplexEdgeMatrix p).det ≠ 0) (i : Fin (n + 1)) :
    0 < simplexNormSq (simplexBaryGrad p i) := by
  have hNonneg : 0 ≤ simplexNormSq (simplexBaryGrad p i) :=
    Finset.sum_nonneg fun μ _ => mul_self_nonneg _
  refine lt_of_le_of_ne hNonneg (Ne.symm ?_)
  intro hZero
  have hAll := (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ => mul_self_nonneg _)).mp hZero
  have hW0 : simplexBaryGrad p i = 0 := by
    ext μ
    have := hAll μ (Finset.mem_univ μ)
    exact mul_self_eq_zero.mp this
  have hCard : 2 ≤ n + 1 := by omega
  have hNontriv : Nontrivial (Fin (n + 1)) := by
    refine ⟨⟨0, ⟨1, by omega⟩, ?_⟩⟩
    simp [Fin.ext_iff]
  obtain ⟨j, hij⟩ := exists_ne i
  have hDot := simplexBaryGrad_dot_diff hDet i i j
  rw [hW0, zero_dotProduct] at hDot
  simp [Ne.symm hij] at hDot

private lemma simplexNorm_baryGrad_pos {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → Fin n → ℝ}
    (hDet : (simplexEdgeMatrix p).det ≠ 0) (i : Fin (n + 1)) :
    0 < simplexNorm (simplexBaryGrad p i) :=
  Real.sqrt_pos.mpr (simplexNormSq_baryGrad_pos hn hDet i)

private lemma simplexOutwardNormal_dot_self {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → Fin n → ℝ}
    (hDet : (simplexEdgeMatrix p).det ≠ 0) (i : Fin (n + 1)) :
    dotProduct (simplexOutwardNormal p i) (simplexOutwardNormal p i) = 1 := by
  have hSqPos : 0 < simplexNormSq (simplexBaryGrad p i) := simplexNormSq_baryGrad_pos hn hDet i
  have hNormPos : 0 < simplexNorm (simplexBaryGrad p i) := Real.sqrt_pos.mpr hSqPos
  simp only [simplexOutwardNormal, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hDotEq : dotProduct (simplexBaryGrad p i) (simplexBaryGrad p i) =
      simplexNormSq (simplexBaryGrad p i) := rfl
  rw [hDotEq, ← Real.sq_sqrt (le_of_lt hSqPos)]
  change (-(simplexNorm (simplexBaryGrad p i))⁻¹) *
      ((-(simplexNorm (simplexBaryGrad p i))⁻¹) * (simplexNorm (simplexBaryGrad p i)) ^ 2) = 1
  have hNe : simplexNorm (simplexBaryGrad p i) ≠ 0 := ne_of_gt hNormPos
  field_simp [hNe]

private lemma simplexMinkowski_closure {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → Fin n → ℝ}
    (hDet : (simplexEdgeMatrix p).det ≠ 0) :
    ∑ i : Fin (n + 1), simplexFacetArea p i • simplexOutwardNormal p i = 0 := by
  have hTerm : ∀ i : Fin (n + 1),
      simplexFacetArea p i • simplexOutwardNormal p i =
      (-((n : ℝ) * simplexVolume p)) • simplexBaryGrad p i := by
    intro i
    have hNe : simplexNorm (simplexBaryGrad p i) ≠ 0 := ne_of_gt (simplexNorm_baryGrad_pos hn hDet i)
    simp only [simplexFacetArea, simplexOutwardNormal, smul_smul]
    congr 1
    field_simp [hNe]
  simp_rw [hTerm, ← Finset.smul_sum, simplexBaryGrad_sum_zero, smul_zero]

private lemma simplexOutwardNormal_dot_lt_one {n : ℕ} (hn : 2 ≤ n)
    {p : Fin (n + 1) → Fin n → ℝ} (hDet : (simplexEdgeMatrix p).det ≠ 0)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    |dotProduct (simplexOutwardNormal p i) (simplexOutwardNormal p j)| < 1 := by
  set ui := simplexOutwardNormal p i
  set uj := simplexOutwardNormal p j
  set c : ℝ := dotProduct ui uj
  have hui : dotProduct ui ui = 1 := simplexOutwardNormal_dot_self (by omega) hDet i
  have huj : dotProduct uj uj = 1 := simplexOutwardNormal_dot_self (by omega) hDet j
  have hSqNonneg : 0 ≤ dotProduct (ui - c • uj) (ui - c • uj) :=
    Finset.sum_nonneg fun μ _ => mul_self_nonneg _
  have hExpand : dotProduct (ui - c • uj) (ui - c • uj) = 1 - c ^ 2 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, dotProduct_comm uj ui, hui, huj]
    simp only [smul_eq_mul, c]
    ring
  have hNotZero : ui - c • uj ≠ 0 := by
    intro hZero
    have hEq : ui = c • uj := sub_eq_zero.mp hZero
    have hExistsThird : ∃ m : Fin (n + 1), m ≠ i ∧ m ≠ j := by
      have hCard : (Finset.univ.erase i |>.erase j).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hEmpty
        have hCardEq : (Finset.univ.erase i |>.erase j).card = 0 := by simp [hEmpty]
        have hCardGt : 0 < (Finset.univ.erase i |>.erase j).card := by
          have h1 : ((Finset.univ : Finset (Fin (n + 1))).erase i).card = n := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          have hjMem : j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [Finset.card_erase_of_mem hjMem, h1]
          omega
        omega
      obtain ⟨m, hm⟩ := hCard
      have hm1 := Finset.mem_erase.mp hm
      have hm2 := Finset.mem_erase.mp hm1.2
      exact ⟨m, hm2.1, hm1.1⟩
    obtain ⟨m, hmi, hmj⟩ := hExistsThird
    have hNormi : 0 < simplexNorm (simplexBaryGrad p i) :=
      simplexNorm_baryGrad_pos (by omega) hDet i
    have hDotL : dotProduct ui (p i - p m) = -(simplexNorm (simplexBaryGrad p i))⁻¹ := by
      simp only [ui, simplexOutwardNormal, smul_dotProduct, smul_eq_mul,
        simplexBaryGrad_dot_diff hDet i i m, ↓reduceIte, Ne.symm hmi, sub_zero, mul_one]
    have hDotR : dotProduct (c • uj) (p i - p m) = 0 := by
      simp only [uj, simplexOutwardNormal, smul_dotProduct, smul_eq_mul,
        simplexBaryGrad_dot_diff hDet j i m, hij.symm, Ne.symm hmj, ↓reduceIte, sub_self, mul_zero]
    rw [hEq] at hDotL
    have : -(simplexNorm (simplexBaryGrad p i))⁻¹ = 0 := hDotL.symm.trans hDotR
    have hNe : (simplexNorm (simplexBaryGrad p i))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hNormi)
    exact hNe (neg_eq_zero.mp this)
  have hStrictPos : 0 < dotProduct (ui - c • uj) (ui - c • uj) := by
    refine lt_of_le_of_ne hSqNonneg (Ne.symm ?_)
    intro h0
    have hAll := (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ => mul_self_nonneg _)).mp h0
    apply hNotZero
    ext μ
    exact mul_self_eq_zero.mp (hAll μ (Finset.mem_univ μ))
  rw [hExpand] at hStrictPos
  have hcSq : c ^ 2 < 1 := by linarith
  have : |c| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  exact this

private lemma simplexOutwardNormal_hasDerivAt {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → ℝ → (Fin n → ℝ)) (p' : Fin (n + 1) → Fin n → ℝ) (t₀ : ℝ)
    (hp : ∀ i μ, HasDerivAt (fun t => p i t μ) (p' i μ) t₀)
    (hDet : (simplexEdgeMatrix (fun a => p a t₀)).det ≠ 0) :
    ∃ u' : Fin (n + 1) → Fin n → ℝ,
      (∀ i μ, HasDerivAt (fun t => simplexOutwardNormal (fun a => p a t) i μ) (u' i μ) t₀) ∧
      (∀ i, dotProduct (u' i) (simplexOutwardNormal (fun a => p a t₀) i) = 0) := by
  have hE : ∀ k μ, HasDerivAt (fun t => simplexEdgeMatrix (fun a => p a t) k μ)
      (p' k.succ μ - p' 0 μ) t₀ := by
    intro k μ
    exact (hp k.succ μ).sub (hp 0 μ)
  have hInv : ∀ μ k, ∃ d : ℝ,
      HasDerivAt (fun t => (simplexEdgeMatrix (fun a => p a t))⁻¹ μ k) d t₀ :=
    fun μ k => matrix_inv_entry_hasDerivAt (fun t => simplexEdgeMatrix (fun a => p a t))
      (Matrix.of fun k μ => p' k.succ μ - p' 0 μ) t₀ hE hDet μ k
  choose dInv hdInv using hInv
  have hW : ∀ i μ, ∃ dw : ℝ,
      HasDerivAt (fun t => simplexBaryGrad (fun a => p a t) i μ) dw t₀ := by
    intro i μ
    refine Fin.cases ?_ (fun k => ?_) i
    · refine ⟨-∑ k : Fin n, dInv μ k, ?_⟩
      have hSum : HasDerivAt (fun t => ∑ k : Fin n, (simplexEdgeMatrix (fun a => p a t))⁻¹ μ k)
          (∑ k : Fin n, dInv μ k) t₀ := by
        simpa using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
          (fun k _ => hdInv μ k)
      exact hSum.fun_neg
    · exact ⟨dInv μ k, hdInv μ k⟩
  choose w' hw' using hW
  have hNorm : ∀ i, ∃ dn : ℝ,
      HasDerivAt (fun t => simplexNorm (simplexBaryGrad (fun a => p a t) i)) dn t₀ := by
    intro i
    have hSq : HasDerivAt (fun t => simplexNormSq (simplexBaryGrad (fun a => p a t) i))
        (∑ μ : Fin n, (w' i μ * simplexBaryGrad (fun a => p a t₀) i μ +
          simplexBaryGrad (fun a => p a t₀) i μ * w' i μ)) t₀ := by
      simpa [simplexNormSq] using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
        (fun μ _ => (hw' i μ).mul (hw' i μ))
    have hSqNe : simplexNormSq (simplexBaryGrad (fun a => p a t₀) i) ≠ 0 :=
      ne_of_gt (simplexNormSq_baryGrad_pos hn hDet i)
    exact ⟨_, hSq.sqrt hSqNe⟩
  choose n' hn' using hNorm
  have hU : ∀ i μ, ∃ du : ℝ,
      HasDerivAt (fun t => simplexOutwardNormal (fun a => p a t) i μ) du t₀ := by
    intro i μ
    have hNormNe : simplexNorm (simplexBaryGrad (fun a => p a t₀) i) ≠ 0 :=
      ne_of_gt (simplexNorm_baryGrad_pos hn hDet i)
    have hInvN := (hn' i).inv hNormNe
    have hNegInv := hInvN.neg
    exact ⟨_, hNegInv.mul (hw' i μ)⟩
  choose u' hu' using hU
  refine ⟨u', hu', ?_⟩
  intro i
  have hDotDeriv :
      HasDerivAt (fun t => dotProduct (simplexOutwardNormal (fun a => p a t) i)
        (simplexOutwardNormal (fun a => p a t) i))
        (∑ μ : Fin n, (u' i μ * simplexOutwardNormal (fun a => p a t₀) i μ +
          simplexOutwardNormal (fun a => p a t₀) i μ * u' i μ)) t₀ := by
    simpa [dotProduct] using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
      (fun μ _ => (hu' i μ).mul (hu' i μ))
  have hContDet : ContinuousAt (fun t => (simplexEdgeMatrix (fun a => p a t)).det) t₀ :=
    (jacobi_det_hasDerivAt (fun t => simplexEdgeMatrix (fun a => p a t))
      (Matrix.of fun k μ => p' k.succ μ - p' 0 μ) t₀ hE).continuousAt
  have hEvDet : ∀ᶠ t in 𝓝 t₀, (simplexEdgeMatrix (fun a => p a t)).det ≠ 0 :=
    hContDet.eventually_ne hDet
  have hEvConst :
      (fun t => dotProduct (simplexOutwardNormal (fun a => p a t) i)
        (simplexOutwardNormal (fun a => p a t) i)) =ᶠ[𝓝 t₀] (fun _ => (1 : ℝ)) := by
    filter_upwards [hEvDet] with t ht
    exact simplexOutwardNormal_dot_self hn ht i
  have hZeroDeriv : HasDerivAt (fun t => dotProduct (simplexOutwardNormal (fun a => p a t) i)
      (simplexOutwardNormal (fun a => p a t) i)) 0 t₀ :=
    (hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq hEvConst
  have hEq0 := hDotDeriv.unique hZeroDeriv
  have hTwo : (∑ μ : Fin n, (u' i μ * simplexOutwardNormal (fun a => p a t₀) i μ +
      simplexOutwardNormal (fun a => p a t₀) i μ * u' i μ)) =
      2 * dotProduct (u' i) (simplexOutwardNormal (fun a => p a t₀) i) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  linarith

private lemma simplex_schlafli_hasDerivAt {n : ℕ} (hn : 2 ≤ n)
    (p : Fin (n + 1) → ℝ → (Fin n → ℝ)) (p' : Fin (n + 1) → Fin n → ℝ) (t₀ : ℝ)
    (hp : ∀ i μ, HasDerivAt (fun t => p i t μ) (p' i μ) t₀)
    (hDet : (simplexEdgeMatrix (fun a => p a t₀)).det ≠ 0) :
    ∃ θ' : Fin (n + 1) → Fin (n + 1) → ℝ,
      (∀ i j : Fin (n + 1), i ≠ j →
        HasDerivAt (fun t => simplexDihedral (fun a => p a t) i j) (θ' i j) t₀) ∧
      (∑ e : SimplexRidge n,
        simplexRidgeVolume (fun a => p a t₀) e.1.1 e.1.2 * θ' e.1.1 e.1.2 = 0) := by
  obtain ⟨u', hu', huOrth⟩ := simplexOutwardNormal_hasDerivAt (by omega) p p' t₀ hp hDet
  let p0 : Fin (n + 1) → Fin n → ℝ := fun a => p a t₀
  let u0 : Fin (n + 1) → Fin n → ℝ := fun i => simplexOutwardNormal p0 i
  let c : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => -(dotProduct (u0 i) (u0 j))
  let c' : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
    -(dotProduct (u' i) (u0 j) + dotProduct (u0 i) (u' j))
  have hcDeriv : ∀ i j : Fin (n + 1),
      HasDerivAt (fun t => -(dotProduct (simplexOutwardNormal (fun a => p a t) i)
        (simplexOutwardNormal (fun a => p a t) j))) (c' i j) t₀ := by
    intro i j
    have hDot : HasDerivAt (fun t => dotProduct (simplexOutwardNormal (fun a => p a t) i)
        (simplexOutwardNormal (fun a => p a t) j))
        (dotProduct (u' i) (u0 j) + dotProduct (u0 i) (u' j)) t₀ := by
      have hS := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
        (fun μ _ => (hu' i μ).fun_mul (hu' j μ))
      have hEqDer :
          (∑ μ : Fin n, (u' i μ * simplexOutwardNormal (fun a => p a t₀) j μ +
            simplexOutwardNormal (fun a => p a t₀) i μ * u' j μ)) =
          dotProduct (u' i) (u0 j) + dotProduct (u0 i) (u' j) := by
        rw [Finset.sum_add_distrib]
        rfl
      rw [hEqDer] at hS
      exact hS
    exact hDot.fun_neg
  let θ' : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
    (-(1 / Real.sqrt (1 - (c i j) ^ 2))) * c' i j
  have hθDeriv : ∀ i j : Fin (n + 1), i ≠ j →
      HasDerivAt (fun t => simplexDihedral (fun a => p a t) i j) (θ' i j) t₀ := by
    intro i j hij
    have hAbsLt : |dotProduct (u0 i) (u0 j)| < 1 := simplexOutwardNormal_dot_lt_one hn hDet hij
    have hcNeNeg : c i j ≠ -1 := by
      have := (abs_lt.mp hAbsLt).2
      simp only [c]; linarith
    have hcNePos : c i j ≠ 1 := by
      have := (abs_lt.mp hAbsLt).1
      simp only [c]; linarith
    exact (Real.hasDerivAt_arccos hcNeNeg hcNePos).comp t₀ (hcDeriv i j)
  have hSinMul : ∀ i j : Fin (n + 1), i ≠ j →
      Real.sin (simplexDihedral p0 i j) * θ' i j =
      dotProduct (u' i) (u0 j) + dotProduct (u0 i) (u' j) := by
    intro i j hij
    have hAbsLt : |dotProduct (u0 i) (u0 j)| < 1 := simplexOutwardNormal_dot_lt_one hn hDet hij
    have hSqPos : 0 < 1 - (c i j) ^ 2 := by
      have h1 := (abs_lt.mp hAbsLt).1
      have h2 := (abs_lt.mp hAbsLt).2
      simp only [c]
      nlinarith
    have hSqrtNe : Real.sqrt (1 - (c i j) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hSqPos)
    have hSinEq : Real.sin (simplexDihedral p0 i j) = Real.sqrt (1 - (c i j) ^ 2) :=
      Real.sin_arccos (c i j)
    rw [hSinEq]
    simp only [θ', c']
    field_simp [hSqrtNe]
  have hFullSum :
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (if i ≠ j then simplexRidgeVolume p0 i j * θ' i j else 0) = 0 := by
    have hTermEq : ∀ i j : Fin (n + 1),
        (if i ≠ j then simplexRidgeVolume p0 i j * θ' i j else 0) =
        ((n : ℝ) * ((n : ℝ) - 1) * simplexVolume p0) *
          (simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
            (dotProduct (u' i) (u0 j) + dotProduct (u0 i) (u' j))) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        have hOrth := huOrth i
        have hOrth2 : dotProduct (u0 i) (u' i) = 0 := by rw [dotProduct_comm, hOrth]
        rw [hOrth, hOrth2]
        ring
      · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
        unfold simplexRidgeVolume
        have hSM := hSinMul i j hij
        calc
          (n : ℝ) * ((n : ℝ) - 1) * simplexVolume p0 *
              simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
              Real.sin (simplexDihedral p0 i j) * θ' i j
            = ((n : ℝ) * ((n : ℝ) - 1) * simplexVolume p0) *
              (simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
                (Real.sin (simplexDihedral p0 i j) * θ' i j)) := by ring
          _ = ((n : ℝ) * ((n : ℝ) - 1) * simplexVolume p0) *
              (simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
                (dotProduct (u' i) (u0 j) + dotProduct (u0 i) (u' j))) := by rw [hSM]
    simp_rw [hTermEq, ← Finset.mul_sum]
    have hSumU0 : ∑ j : Fin (n + 1), simplexNorm (simplexBaryGrad p0 j) • u0 j = 0 := by
      have hEach : ∀ j : Fin (n + 1),
          simplexNorm (simplexBaryGrad p0 j) • u0 j = -(simplexBaryGrad p0 j) := by
        intro j
        have hNe : simplexNorm (simplexBaryGrad p0 j) ≠ 0 :=
          ne_of_gt (simplexNorm_baryGrad_pos (by omega) hDet j)
        simp only [u0, simplexOutwardNormal, smul_smul]
        have hM : simplexNorm (simplexBaryGrad p0 j) * -(simplexNorm (simplexBaryGrad p0 j))⁻¹ = -1 := by
          field_simp [hNe]
        rw [hM, neg_one_smul]
      simp_rw [hEach, Finset.sum_neg_distrib, simplexBaryGrad_sum_zero, neg_zero]
    have hPart1 :
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
            dotProduct (u' i) (u0 j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hInner :
          ∑ j : Fin (n + 1),
            simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
              dotProduct (u' i) (u0 j) =
          simplexNorm (simplexBaryGrad p0 i) *
            dotProduct (u' i) (∑ j : Fin (n + 1), simplexNorm (simplexBaryGrad p0 j) • u0 j) := by
        rw [dotProduct_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        ring
      rw [hInner, hSumU0, dotProduct_zero, mul_zero]
    have hPart2 :
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
            dotProduct (u0 i) (u' j) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      have hInner :
          ∑ i : Fin (n + 1),
            simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
              dotProduct (u0 i) (u' j) =
          simplexNorm (simplexBaryGrad p0 j) *
            dotProduct (∑ i : Fin (n + 1), simplexNorm (simplexBaryGrad p0 i) • u0 i) (u' j) := by
        rw [sum_dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_dotProduct, smul_eq_mul]
        ring
      rw [hInner, hSumU0, zero_dotProduct, mul_zero]
    have hSplit :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
            (dotProduct (u' i) (u0 j) + dotProduct (u0 i) (u' j))) =
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
            dotProduct (u' i) (u0 j)) +
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          simplexNorm (simplexBaryGrad p0 i) * simplexNorm (simplexBaryGrad p0 j) *
            dotProduct (u0 i) (u' j)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hSplit, hPart1, hPart2, add_zero, mul_zero]
  have hSymm : ∀ i j : Fin (n + 1),
      simplexRidgeVolume p0 j i * θ' j i = simplexRidgeVolume p0 i j * θ' i j := by
    intro i j
    have hcSym : c j i = c i j := by simp only [c, dotProduct_comm]
    have hc'Sym : c' j i = c' i j := by simp only [c', dotProduct_comm]; ring
    have hθSym : θ' j i = θ' i j := by simp only [θ', hcSym, hc'Sym]
    have hDihSym : simplexDihedral p0 j i = simplexDihedral p0 i j := by
      simp only [simplexDihedral, dotProduct_comm]
    have hVSym : simplexRidgeVolume p0 j i = simplexRidgeVolume p0 i j := by
      simp only [simplexRidgeVolume, hDihSym]
      ring
    rw [hVSym, hθSym]
  have hHalf :
      2 * (∑ e : SimplexRidge n, simplexRidgeVolume p0 e.1.1 e.1.2 * θ' e.1.1 e.1.2) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (if i ≠ j then simplexRidgeVolume p0 i j * θ' i j else 0) := by
    have hSumSub :
        (∑ e : SimplexRidge n, simplexRidgeVolume p0 e.1.1 e.1.2 * θ' e.1.1 e.1.2) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (if i < j then simplexRidgeVolume p0 i j * θ' i j else 0) := by
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2)
        (fun _ => by simp) (fun p => simplexRidgeVolume p0 p.1 p.2 * θ' p.1 p.2)).symm
    have hSumGt :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (if j < i then simplexRidgeVolume p0 i j * θ' i j else 0)) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (if i < j then simplexRidgeVolume p0 i j * θ' i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · simp [h, hSymm]
      · simp [h]
    rw [hSumSub, two_mul]
    conv_rhs =>
      arg 2; ext i; arg 2; ext j
      rw [show (if i ≠ j then simplexRidgeVolume p0 i j * θ' i j else 0) =
          (if i < j then simplexRidgeVolume p0 i j * θ' i j else 0) +
          (if j < i then simplexRidgeVolume p0 i j * θ' i j else 0) by
        rcases lt_trichotomy i j with hlt | heq | hgt
        · simp [ne_of_lt hlt, hlt, not_lt_of_gt hlt]
        · subst heq; simp
        · simp [ne_of_gt hgt, not_lt_of_gt hgt, hgt]]
    simp_rw [Finset.sum_add_distrib]
    rw [hSumGt]
  refine ⟨θ', hθDeriv, ?_⟩
  linarith

/-- Theorem 3 (Jacobi Determinant Derivative Formula and First-Principles Euclidean `n`-Simplex
Schläfli Differential Identity):
1. For any finite index type `m` and entrywise differentiable matrix curve `A : ℝ → Matrix m m ℝ`,
   `d/dt det(A(t)) = Tr(adj(A(t₀)) * A')`.
2. For every dimension `n ≥ 2` (including `n = 2, 3, 4`) and every smooth family of non-degenerate
   Euclidean `n`-simplices `p : Fin (n + 1) → ℝ → (Fin n → ℝ)`, the outward facet normals satisfy
   unit-norm (`⟨u_i, u_i⟩ = 1`) and Minkowski closure (`∑_i A_i u_i = 0`), every interior dihedral
   angle `θ_{ij}(t) = arccos(-⟨u_i(t), u_j(t)⟩)` is differentiable at `t₀`, and the Euclidean
   `n`-simplex Schläfli differential identity `∑_{i < j} V_{ij}(t₀) θ'_{ij} = 0` holds
   unconditionally from differential calculus. -/
theorem thm_jacobi_determinant_derivative_and_simplex_schlafli :
    (∀ {m : Type} [Fintype m] [DecidableEq m]
      (A : ℝ → Matrix m m ℝ) (A' : Matrix m m ℝ) (t₀ : ℝ),
      (∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t₀) →
      HasDerivAt (fun t => (A t).det) (Matrix.trace ((A t₀).adjugate * A')) t₀) ∧
    (∀ {n : ℕ} (_hn : 2 ≤ n)
      (p : Fin (n + 1) → ℝ → (Fin n → ℝ)) (p' : Fin (n + 1) → Fin n → ℝ) (t₀ : ℝ),
      (∀ i μ, HasDerivAt (fun t => p i t μ) (p' i μ) t₀) →
      (simplexEdgeMatrix (fun i => p i t₀)).det ≠ 0 →
      (∑ i : Fin (n + 1),
        simplexFacetArea (fun a => p a t₀) i • simplexOutwardNormal (fun a => p a t₀) i = 0) ∧
      (∀ i : Fin (n + 1),
        dotProduct (simplexOutwardNormal (fun a => p a t₀) i)
          (simplexOutwardNormal (fun a => p a t₀) i) = 1) ∧
      (∃ θ' : Fin (n + 1) → Fin (n + 1) → ℝ,
        (∀ i j : Fin (n + 1), i ≠ j →
          HasDerivAt (fun t => simplexDihedral (fun a => p a t) i j) (θ' i j) t₀) ∧
        (∑ e : SimplexRidge n,
          simplexRidgeVolume (fun a => p a t₀) e.1.1 e.1.2 * θ' e.1.1 e.1.2 = 0))) := by
  refine ⟨?_, ?_⟩
  · intro m _ _ A A' t₀ hA
    exact jacobi_det_hasDerivAt A A' t₀ hA
  · intro n hn p p' t₀ hp hDet
    exact ⟨simplexMinkowski_closure (by omega) hDet,
      fun i => simplexOutwardNormal_dot_self (by omega) hDet i,
      simplex_schlafli_hasDerivAt hn p p' t₀ hp hDet⟩

/-! ## Section 4: 4D Simplicial Regge First Variation, `C^2` Hessian Symmetry, and Linearized Discrete Bianchi Identity -/

/-- A finite 4D simplicial complex with `V` vertices, `H` triangular 2-hinges, and `S` 4-simplices. -/
structure SimplicialComplex4D (V H S : ℕ) where
  /-- The 5 vertices of each 4-simplex `σ`. -/
  verts : Fin S → Fin 5 → Fin V
  /-- Target total angle `α_h` at each hinge (`2π` interior, `π` Hartle-Sorkin boundary). -/
  targetAngle : Fin H → ℝ
  /-- Incidence map sending each local triangular ridge `(σ, e)` to its global hinge `h`. -/
  ridgeHinge : Fin S → SimplexRidge 4 → Fin H

/-- Vertex coordinates of 4-simplex `σ` extracted from global vertex positions `x : Fin V → Fin 4 → ℝ`. -/
def complexSimplexVerts {V H S : ℕ} (K : SimplicialComplex4D V H S)
    (x : Fin V → Fin 4 → ℝ) (σ : Fin S) : Fin 5 → Fin 4 → ℝ :=
  fun a => x (K.verts σ a)

/-- Deficit (or Hartle-Sorkin extrinsic) angle at hinge `h` for vertex embedding `x`. -/
noncomputable def complexDeficit {V H S : ℕ} (K : SimplicialComplex4D V H S)
    (x : Fin V → Fin 4 → ℝ) (h : Fin H) : ℝ :=
  K.targetAngle h -
    ∑ σ : Fin S, ∑ e : SimplexRidge 4,
      if K.ridgeHinge σ e = h then
        simplexDihedral (complexSimplexVerts K x σ) e.1.1 e.1.2
      else 0

/-- Regge action `S_R = ∑_h A_h ε_h` on a 4D simplicial complex `K`. -/
noncomputable def complexReggeAction {V H S : ℕ} (K : SimplicialComplex4D V H S)
    (A : Fin H → ℝ) (x : Fin V → Fin 4 → ℝ) : ℝ :=
  ∑ h : Fin H, A h * complexDeficit K x h

/-- General Regge action `S_R(q) = ∑_h A_h(q) ε_h(q)` over any real normed configuration space `E`
    (vertex positions `Fin V → Fin 4 → ℝ` or edge lengths `Fin E_edges → ℝ`). -/
def reggeAction {H : ℕ} {E : Type*} (A ε : Fin H → E → ℝ) (q : E) : ℝ :=
  ∑ h : Fin H, A h q * ε h q

private lemma complex_first_variation {V H S : ℕ} (K : SimplicialComplex4D V H S)
    (x : Fin V → ℝ → (Fin 4 → ℝ)) (x' : Fin V → Fin 4 → ℝ)
    (A : Fin H → ℝ → ℝ) (A' : Fin H → ℝ) (t₀ : ℝ)
    (hx : ∀ v μ, HasDerivAt (fun t => x v t μ) (x' v μ) t₀)
    (hA : ∀ h, HasDerivAt (A h) (A' h) t₀)
    (hNondeg : ∀ σ : Fin S,
      (simplexEdgeMatrix (complexSimplexVerts K (fun v => x v t₀) σ)).det ≠ 0)
    (hAreaMatch : ∀ (σ : Fin S) (e : SimplexRidge 4),
      A (K.ridgeHinge σ e) t₀ =
        simplexRidgeVolume (complexSimplexVerts K (fun v => x v t₀) σ) e.1.1 e.1.2) :
    ∃ ε' : Fin H → ℝ,
      (∀ h : Fin H, HasDerivAt (fun t => complexDeficit K (fun v => x v t) h) (ε' h) t₀) ∧
      (∑ h : Fin H, A h t₀ * ε' h = 0) ∧
      HasDerivAt (fun t => complexReggeAction K (fun h => A h t) (fun v => x v t))
        (∑ h : Fin H, A' h * complexDeficit K (fun v => x v t₀) h) t₀ := by
  have hSchlafli : ∀ σ : Fin S, ∃ θ' : Fin 5 → Fin 5 → ℝ,
      (∀ i j : Fin 5, i ≠ j →
        HasDerivAt (fun t => simplexDihedral (fun a => x (K.verts σ a) t) i j) (θ' i j) t₀) ∧
      (∑ e : SimplexRidge 4,
        simplexRidgeVolume (complexSimplexVerts K (fun v => x v t₀) σ) e.1.1 e.1.2 *
          θ' e.1.1 e.1.2 = 0) := by
    intro σ
    exact simplex_schlafli_hasDerivAt (n := 4) (by omega)
      (fun a t => x (K.verts σ a) t) (fun a => x' (K.verts σ a)) t₀
      (fun a μ => hx (K.verts σ a) μ) (hNondeg σ)
  choose θ' hθDeriv hθZero using hSchlafli
  let ε' : Fin H → ℝ := fun h =>
    -(∑ σ : Fin S, ∑ e : SimplexRidge 4,
      if K.ridgeHinge σ e = h then θ' σ e.1.1 e.1.2 else 0)
  have hεDeriv : ∀ h : Fin H,
      HasDerivAt (fun t => complexDeficit K (fun v => x v t) h) (ε' h) t₀ := by
    intro h
    have hInner : ∀ σ ∈ (Finset.univ : Finset (Fin S)),
        HasDerivAt
          (fun t => ∑ e : SimplexRidge 4,
            if K.ridgeHinge σ e = h then
              simplexDihedral (complexSimplexVerts K (fun v => x v t) σ) e.1.1 e.1.2
            else 0)
          (∑ e : SimplexRidge 4, if K.ridgeHinge σ e = h then θ' σ e.1.1 e.1.2 else 0) t₀ := by
      intro σ _
      refine HasDerivAt.fun_sum fun e _ => ?_
      by_cases hEq : K.ridgeHinge σ e = h
      · simp only [hEq, ↓reduceIte]
        exact hθDeriv σ e.1.1 e.1.2 (ne_of_lt e.2)
      · simp only [hEq, ↓reduceIte]
        exact hasDerivAt_const t₀ 0
    have hSum := HasDerivAt.fun_sum hInner
    simpa [complexDeficit, ε'] using hSum.const_sub (K.targetAngle h)
  have hCancel : ∑ h : Fin H, A h t₀ * ε' h = 0 := by
    have h1 :
        (∑ h : Fin H, A h t₀ * ε' h) =
        -(∑ h : Fin H, ∑ σ : Fin S, ∑ e : SimplexRidge 4,
          if K.ridgeHinge σ e = h then A h t₀ * θ' σ e.1.1 e.1.2 else 0) := by
      simp only [ε', mul_neg, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hEq : K.ridgeHinge σ e = h <;> simp [hEq]
    rw [h1, Finset.sum_comm]
    have h2 :
        (∑ σ : Fin S, ∑ h : Fin H, ∑ e : SimplexRidge 4,
          if K.ridgeHinge σ e = h then A h t₀ * θ' σ e.1.1 e.1.2 else 0) =
        ∑ σ : Fin S, ∑ e : SimplexRidge 4,
          A (K.ridgeHinge σ e) t₀ * θ' σ e.1.1 e.1.2 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp
    rw [h2]
    have h3 :
        (∑ σ : Fin S, ∑ e : SimplexRidge 4, A (K.ridgeHinge σ e) t₀ * θ' σ e.1.1 e.1.2) = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      simp_rw [hAreaMatch σ]
      exact hθZero σ
    rw [h3, neg_zero]
  have hActionDeriv :
      HasDerivAt (fun t => complexReggeAction K (fun h => A h t) (fun v => x v t))
        (∑ h : Fin H, A' h * complexDeficit K (fun v => x v t₀) h) t₀ := by
    have hSum :
        HasDerivAt (fun t => complexReggeAction K (fun h => A h t) (fun v => x v t))
          (∑ h : Fin H, (A' h * complexDeficit K (fun v => x v t₀) h + A h t₀ * ε' h)) t₀ := by
      simpa [complexReggeAction] using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin H)))
        (fun h _ => (hA h).mul (hεDeriv h))
    have hEq :
        (∑ h : Fin H, (A' h * complexDeficit K (fun v => x v t₀) h + A h t₀ * ε' h)) =
        ∑ h : Fin H, A' h * complexDeficit K (fun v => x v t₀) h := by
      rw [Finset.sum_add_distrib, hCancel, add_zero]
    rwa [hEq] at hSum
  exact ⟨ε', hεDeriv, hCancel, hActionDeriv⟩

private lemma contDiffAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    ContDiffAt ℝ 2 (fun p => ∏ i ∈ s, f i p) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : E => (1 : ℝ)) x)
  | insert a s ha ih =>
    have hEq : (fun p => ∏ i ∈ insert a s, f i p) = fun p => f a p * ∏ i ∈ s, f i p := by
      funext p
      exact Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_simplex_det {n : ℕ} (x₀ : Fin (n + 1) → Fin n → ℝ) :
    ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => (simplexEdgeMatrix p).det) x₀ := by
  have hEntry : ∀ (k μ : Fin n),
      ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => simplexEdgeMatrix p k μ) x₀ := by
    intro k μ
    change ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => p k.succ μ - p 0 μ) x₀
    have h1 : ContDiff ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => p k.succ μ) :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) μ).comp
        (contDiff_apply ℝ (fun _ : Fin (n + 1) => Fin n → ℝ) k.succ)
    have h2 : ContDiff ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => p 0 μ) :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) μ).comp
        (contDiff_apply ℝ (fun _ : Fin (n + 1) => Fin n → ℝ) 0)
    exact (h1.sub h2).contDiffAt
  have hEq : (fun p : Fin (n + 1) → Fin n → ℝ => (simplexEdgeMatrix p).det) =
      fun p => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, simplexEdgeMatrix p (σ i) i := by
    funext p
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact contDiffAt_finset_prod Finset.univ (fun i p => simplexEdgeMatrix p (σ i) i) x₀
    (fun i _ => hEntry (σ i) i)

private lemma contDiffAt_simplex_dihedral {n : ℕ} (hn : 2 ≤ n)
    (x₀ : Fin (n + 1) → Fin n → ℝ)
    (hDet : (simplexEdgeMatrix x₀).det ≠ 0) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => simplexDihedral p i j) x₀ := by
  have hEntry : ∀ (k μ : Fin n),
      ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => simplexEdgeMatrix p k μ) x₀ := by
    intro k μ
    change ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => p k.succ μ - p 0 μ) x₀
    have h1 : ContDiff ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => p k.succ μ) :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) μ).comp
        (contDiff_apply ℝ (fun _ : Fin (n + 1) => Fin n → ℝ) k.succ)
    have h2 : ContDiff ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => p 0 μ) :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) μ).comp
        (contDiff_apply ℝ (fun _ : Fin (n + 1) => Fin n → ℝ) 0)
    exact (h1.sub h2).contDiffAt
  have hAdj : ∀ (μ k : Fin n),
      ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => (simplexEdgeMatrix p).adjugate μ k) x₀ := by
    intro μ k
    have hEq : (fun p : Fin (n + 1) → Fin n → ℝ => (simplexEdgeMatrix p).adjugate μ k) =
        fun p => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ r : Fin n, ((simplexEdgeMatrix p).updateRow k (Pi.single μ 1)) (σ r) r := by
      funext p
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    refine contDiffAt_finset_prod Finset.univ
      (fun r p => ((simplexEdgeMatrix p).updateRow k (Pi.single μ 1)) (σ r) r) x₀ fun r _ => ?_
    by_cases hσ : σ r = k
    · simp only [hσ, Matrix.updateRow_self]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hσ]
      exact hEntry (σ r) r
  have hInv : ∀ (μ k : Fin n),
      ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => (simplexEdgeMatrix p)⁻¹ μ k) x₀ := by
    intro μ k
    have hEq : (fun p : Fin (n + 1) → Fin n → ℝ => (simplexEdgeMatrix p)⁻¹ μ k) =
        fun p => ((simplexEdgeMatrix p).det)⁻¹ * (simplexEdgeMatrix p).adjugate μ k := by
      funext p
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hEq]
    exact ((contDiffAt_simplex_det x₀).inv hDet).mul (hAdj μ k)
  have hW : ∀ (a : Fin (n + 1)) (μ : Fin n),
      ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => simplexBaryGrad p a μ) x₀ := by
    intro a μ
    refine Fin.cases ?_ (fun k => ?_) a
    · exact (ContDiffAt.sum fun k _ => hInv μ k).neg
    · exact hInv μ k
  have hNorm : ∀ a : Fin (n + 1),
      ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => simplexNorm (simplexBaryGrad p a)) x₀ := by
    intro a
    have hSq : ContDiffAt ℝ 2
        (fun p : Fin (n + 1) → Fin n → ℝ => simplexNormSq (simplexBaryGrad p a)) x₀ :=
      ContDiffAt.sum fun μ _ => (hW a μ).mul (hW a μ)
    exact hSq.sqrt (ne_of_gt (simplexNormSq_baryGrad_pos (by omega) hDet a))
  have hU : ∀ (a : Fin (n + 1)) (μ : Fin n),
      ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ => simplexOutwardNormal p a μ) x₀ := by
    intro a μ
    have hInvN := (hNorm a).inv (ne_of_gt (simplexNorm_baryGrad_pos (by omega) hDet a))
    exact hInvN.neg.mul (hW a μ)
  have hCos : ContDiffAt ℝ 2 (fun p : Fin (n + 1) → Fin n → ℝ =>
      -(dotProduct (simplexOutwardNormal p i) (simplexOutwardNormal p j))) x₀ :=
    (ContDiffAt.sum fun μ _ => (hU i μ).mul (hU j μ)).neg
  have hAbsLt := simplexOutwardNormal_dot_lt_one hn hDet hij
  have hcNeNeg : -(dotProduct (simplexOutwardNormal x₀ i) (simplexOutwardNormal x₀ j)) ≠ -1 := by
    have := (abs_lt.mp hAbsLt).2; linarith
  have hcNePos : -(dotProduct (simplexOutwardNormal x₀ i) (simplexOutwardNormal x₀ j)) ≠ 1 := by
    have := (abs_lt.mp hAbsLt).1; linarith
  exact (Real.contDiffAt_arccos hcNeNeg hcNePos).comp x₀ hCos

private lemma contDiffAt_complexDeficit {V H S : ℕ} (K : SimplicialComplex4D V H S)
    (x₀ : Fin V → Fin 4 → ℝ)
    (hNondeg : ∀ σ : Fin S, (simplexEdgeMatrix (complexSimplexVerts K x₀ σ)).det ≠ 0)
    (h : Fin H) :
    ContDiffAt ℝ 2 (fun x : Fin V → Fin 4 → ℝ => complexDeficit K x h) x₀ := by
  have hExtract : ∀ σ : Fin S,
      ContDiff ℝ 2 (fun x : Fin V → Fin 4 → ℝ => complexSimplexVerts K x σ) := by
    intro σ
    exact contDiff_pi.mpr fun a =>
      contDiff_apply ℝ (fun _ : Fin V => Fin 4 → ℝ) (K.verts σ a)
  unfold complexDeficit
  refine contDiffAt_const.sub (ContDiffAt.sum fun σ _ => ContDiffAt.sum fun e _ => ?_)
  by_cases hEq : K.ridgeHinge σ e = h
  · simp only [hEq, ↓reduceIte]
    have hDih : ContDiffAt ℝ 2
        (fun p : Fin 5 → Fin 4 → ℝ => simplexDihedral p e.1.1 e.1.2)
        (complexSimplexVerts K x₀ σ) :=
      contDiffAt_simplex_dihedral (n := 4) (by omega) (complexSimplexVerts K x₀ σ)
        (hNondeg σ) (ne_of_lt e.2)
    have hExt : ContDiffAt ℝ 2 (fun x : Fin V → Fin 4 → ℝ => complexSimplexVerts K x σ) x₀ :=
      (hExtract σ).contDiffAt
    exact ContDiffAt.comp (g := fun p : Fin 5 → Fin 4 → ℝ => simplexDihedral p e.1.1 e.1.2)
      (f := fun x : Fin V → Fin 4 → ℝ => complexSimplexVerts K x σ) x₀ hDih hExt
  · simp only [hEq, ↓reduceIte]
    exact contDiffAt_const

private lemma regge_c2_hessian_and_bianchi
    {H : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A ε : Fin H → E → ℝ) (q₀ : E)
    (hA : ∀ h : Fin H, ContDiffAt ℝ 2 (A h) q₀)
    (hε : ∀ h : Fin H, ContDiffAt ℝ 2 (ε h) q₀)
    (hSchlafli : ∀ᶠ q in 𝓝 q₀, ∀ v : E, ∑ h : Fin H, A h q * fderiv ℝ (ε h) q v = 0) :
    (∀ v : E, fderiv ℝ (reggeAction A ε) q₀ v = ∑ h : Fin H, fderiv ℝ (A h) q₀ v * ε h q₀) ∧
    (∀ w v : E,
      fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ w v =
      ∑ h : Fin H,
        (fderiv ℝ (ε h) q₀ w * fderiv ℝ (A h) q₀ v +
          ε h q₀ * fderiv ℝ (fderiv ℝ (A h)) q₀ w v)) ∧
    (∀ w v : E,
      fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ w v =
      fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ v w) ∧
    (∀ w v : E,
      ∑ h : Fin H, fderiv ℝ (A h) q₀ v * fderiv ℝ (ε h) q₀ w =
      ∑ h : Fin H, fderiv ℝ (A h) q₀ w * fderiv ℝ (ε h) q₀ v) ∧
    ((∀ h : Fin H, ε h q₀ = 0) →
      ∀ ξ : E, (∀ᶠ s in 𝓝 (0 : ℝ), ∀ h : Fin H, ε h (q₀ + s • ξ) = 0) →
      ∀ η : E,
        fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ ξ η = 0 ∧
        fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ η ξ = 0 ∧
        ∑ h : Fin H, fderiv ℝ (A h) q₀ ξ * fderiv ℝ (ε h) q₀ η = 0) := by
  have hActionC2 : ContDiffAt ℝ 2 (reggeAction A ε) q₀ :=
    ContDiffAt.sum fun h _ => (hA h).mul (hε h)
  have hEvDiffA : ∀ h : Fin H, ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ (A h) q := fun h => by
    filter_upwards [(hA h).eventually (by simp)] with q hq
    exact hq.differentiableAt (by simp)
  have hEvDiffε : ∀ h : Fin H, ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ (ε h) q := fun h => by
    filter_upwards [(hε h).eventually (by simp)] with q hq
    exact hq.differentiableAt (by simp)
  have hEvAllA : ∀ᶠ q in 𝓝 q₀, ∀ h : Fin H, DifferentiableAt ℝ (A h) q :=
    Filter.eventually_all.mpr hEvDiffA
  have hEvAllε : ∀ᶠ q in 𝓝 q₀, ∀ h : Fin H, DifferentiableAt ℝ (ε h) q :=
    Filter.eventually_all.mpr hEvDiffε
  let G : E → (E →L[ℝ] ℝ) := fun q => ∑ h : Fin H, ε h q • fderiv ℝ (A h) q
  have hFDerivEq : fderiv ℝ (reggeAction A ε) =ᶠ[𝓝 q₀] G := by
    filter_upwards [hEvAllA, hEvAllε, hSchlafli] with q hAq hεq hSq
    have hHas : HasFDerivAt (reggeAction A ε)
        (∑ h : Fin H, (A h q • fderiv ℝ (ε h) q + ε h q • fderiv ℝ (A h) q)) q := by
      exact HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin H)))
        (fun h _ => (hAq h).hasFDerivAt.fun_mul (hεq h).hasFDerivAt)
    rw [hHas.fderiv]
    ext v
    simp only [G, FunLike.coe_sum, _root_.add_apply, _root_.smul_apply, Finset.sum_apply,
      smul_eq_mul, Finset.sum_add_distrib]
    rw [hSq v, zero_add]
  have hFirstAt : ∀ v : E,
      fderiv ℝ (reggeAction A ε) q₀ v = ∑ h : Fin H, fderiv ℝ (A h) q₀ v * ε h q₀ := by
    intro v
    have h0 : fderiv ℝ (reggeAction A ε) q₀ = G q₀ := hFDerivEq.self_of_nhds
    rw [h0]
    simp only [G, FunLike.coe_sum, _root_.smul_apply, Finset.sum_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun h _ => mul_comm _ _
  have hGDeriv :
      HasFDerivAt G
        (∑ h : Fin H,
          (ε h q₀ • fderiv ℝ (fderiv ℝ (A h)) q₀ +
            (fderiv ℝ (ε h) q₀).smulRight (fderiv ℝ (A h) q₀))) q₀ := by
    have hTerm : ∀ h ∈ (Finset.univ : Finset (Fin H)),
        HasFDerivAt (fun q => ε h q • fderiv ℝ (A h) q)
          (ε h q₀ • fderiv ℝ (fderiv ℝ (A h)) q₀ +
            (fderiv ℝ (ε h) q₀).smulRight (fderiv ℝ (A h) q₀)) q₀ := by
      intro h _
      have hε1 : HasFDerivAt (ε h) (fderiv ℝ (ε h) q₀) q₀ :=
        ((hε h).differentiableAt (by simp)).hasFDerivAt
      have hA2 : HasFDerivAt (fderiv ℝ (A h)) (fderiv ℝ (fderiv ℝ (A h)) q₀) q₀ :=
        (((hA h).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      exact hε1.smul hA2
    simpa [G] using HasFDerivAt.fun_sum hTerm
  have hSecond : ∀ w v : E,
      fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ w v =
      ∑ h : Fin H,
        (fderiv ℝ (ε h) q₀ w * fderiv ℝ (A h) q₀ v +
          ε h q₀ * fderiv ℝ (fderiv ℝ (A h)) q₀ w v) := by
    intro w v
    rw [hFDerivEq.fderiv_eq, hGDeriv.fderiv]
    simp only [FunLike.coe_sum, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, Finset.sum_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun h _ => by ring
  have hSymmAction : ∀ w v : E,
      fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ w v =
      fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ v w :=
    hActionC2.isSymmSndFDerivAt (by simp)
  have hSymmA : ∀ (h : Fin H) (w v : E),
      fderiv ℝ (fderiv ℝ (A h)) q₀ w v = fderiv ℝ (fderiv ℝ (A h)) q₀ v w :=
    fun h => (hA h).isSymmSndFDerivAt (by simp)
  have hCurvAreaSymm : ∀ w v : E,
      ∑ h : Fin H, fderiv ℝ (A h) q₀ v * fderiv ℝ (ε h) q₀ w =
      ∑ h : Fin H, fderiv ℝ (A h) q₀ w * fderiv ℝ (ε h) q₀ v := by
    intro w v
    have hEq := hSymmAction w v
    rw [hSecond w v, hSecond v w] at hEq
    simp_rw [Finset.sum_add_distrib] at hEq
    have hSameSecond :
        (∑ h : Fin H, ε h q₀ * fderiv ℝ (fderiv ℝ (A h)) q₀ w v) =
        ∑ h : Fin H, ε h q₀ * fderiv ℝ (fderiv ℝ (A h)) q₀ v w := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hSymmA h w v]
    have hFirstEq :
        (∑ h : Fin H, fderiv ℝ (ε h) q₀ w * fderiv ℝ (A h) q₀ v) =
        ∑ h : Fin H, fderiv ℝ (ε h) q₀ v * fderiv ℝ (A h) q₀ w := by linarith
    calc
      ∑ h : Fin H, fderiv ℝ (A h) q₀ v * fderiv ℝ (ε h) q₀ w
        = ∑ h : Fin H, fderiv ℝ (ε h) q₀ w * fderiv ℝ (A h) q₀ v :=
          Finset.sum_congr rfl fun h _ => mul_comm _ _
      _ = ∑ h : Fin H, fderiv ℝ (ε h) q₀ v * fderiv ℝ (A h) q₀ w := hFirstEq
      _ = ∑ h : Fin H, fderiv ℝ (A h) q₀ w * fderiv ℝ (ε h) q₀ v :=
          Finset.sum_congr rfl fun h _ => mul_comm _ _
  refine ⟨hFirstAt, hSecond, hSymmAction, hCurvAreaSymm, ?_⟩
  intro hFlat ξ hGauge η
  have hDεZero : ∀ h : Fin H, fderiv ℝ (ε h) q₀ ξ = 0 := by
    intro h
    have hLine : HasDerivAt (fun s : ℝ => q₀ + s • ξ) ξ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ |>.const_add q₀
    have hComp : HasDerivAt (fun s : ℝ => ε h (q₀ + s • ξ)) (fderiv ℝ (ε h) q₀ ξ) 0 := by
      have hεDiff : HasFDerivAt (ε h) (fderiv ℝ (ε h) q₀) (q₀ + (0 : ℝ) • ξ) := by
        simpa using ((hε h).differentiableAt (by simp)).hasFDerivAt
      exact hεDiff.comp_hasDerivAt 0 hLine
    have hEvZero : (fun s : ℝ => ε h (q₀ + s • ξ)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hGauge] with s hs
      exact hs h
    have hConst := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hEvZero
    exact hComp.unique hConst
  have hRight : fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ ξ η = 0 := by
    rw [hSecond ξ η]
    apply Finset.sum_eq_zero
    intro h _
    rw [hDεZero h, hFlat h]
    ring
  have hLeft : fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ η ξ = 0 := by
    rw [hSymmAction η ξ, hRight]
  have hBianchi : ∑ h : Fin H, fderiv ℝ (A h) q₀ ξ * fderiv ℝ (ε h) q₀ η = 0 := by
    rw [hCurvAreaSymm η ξ]
    apply Finset.sum_eq_zero
    intro h _
    rw [hDεZero h, mul_zero]
  exact ⟨hRight, hLeft, hBianchi⟩

/-- Theorem 4 (Simplicial 4D Regge First Variation, `C^2` Second-Variation Hessian Symmetry, and
Linearized Discrete Bianchi Identity):
1. On any finite 4D simplicial complex `K : SimplicialComplex4D V H S` (and instantiated explicitly
   at the 24-cell 96-simplex combinatorial dimension tuple `V = 25, H = 312, S = 96`), Theorem 3 directly
   eliminates all dihedral-angle derivatives `∑_h A_h ε'_h = 0`, yielding
   `d/dt S_R(t₀) = ∑_h A'_h ε_h(t₀)` with zero assumed Schläfli hypothesis.
2. On any real normed configuration space `E` (including vertex space `Fin V → Fin 4 → ℝ` and
   edge-length space `Fin E_edges → ℝ`), any `C^2` Regge functional satisfying the local Schläfli
   identity has exact symmetric Hessian `D² S_R(q₀)(w, v) = D² S_R(q₀)(v, w)` and symmetric
   curvature-area bilinear form `∑_h (δ_v A_h)(δ_w ε_h) = ∑_h (δ_w A_h)(δ_v ε_h)`.
3. At any flat background (`ε_h(q₀) = 0`), every flat gauge-diffeomorphism shift `ξ` preserving
   flatness along `q₀ + s • ξ` lies in both the right and left kernels of `D² S_R(q₀)` for every
   arbitrary curved perturbation `η`, proving the Linearized Discrete Bianchi Identity
   `D² S_R(q₀)(ξ, η) = D² S_R(q₀)(η, ξ) = ∑_h (δ_ξ A_h)(δ_η ε_h) = 0`.
4. On any non-degenerate 4D Euclidean vertex embedding `x₀ : Fin V → Fin 4 → ℝ`, `complexDeficit`
   is unconditionally `ContDiffAt ℝ 2` and satisfies the neighborhood Schläfli cancellation
   required by clauses (2) and (3) directly from Theorem 3. -/
theorem thm_regge_action_first_and_second_variation_bianchi :
    -- (1) General 4D simplicial complex first variation directly from Theorem 3
    (∀ {V H S : ℕ} (K : SimplicialComplex4D V H S)
      (x : Fin V → ℝ → (Fin 4 → ℝ)) (x' : Fin V → Fin 4 → ℝ)
      (A : Fin H → ℝ → ℝ) (A' : Fin H → ℝ) (t₀ : ℝ),
      (∀ v μ, HasDerivAt (fun t => x v t μ) (x' v μ) t₀) →
      (∀ h, HasDerivAt (A h) (A' h) t₀) →
      (∀ σ : Fin S, (simplexEdgeMatrix (complexSimplexVerts K (fun v => x v t₀) σ)).det ≠ 0) →
      (∀ (σ : Fin S) (e : SimplexRidge 4),
        A (K.ridgeHinge σ e) t₀ =
          simplexRidgeVolume (complexSimplexVerts K (fun v => x v t₀) σ) e.1.1 e.1.2) →
      ∃ ε' : Fin H → ℝ,
        (∀ h : Fin H, HasDerivAt (fun t => complexDeficit K (fun v => x v t) h) (ε' h) t₀) ∧
        (∑ h : Fin H, A h t₀ * ε' h = 0) ∧
        HasDerivAt (fun t => complexReggeAction K (fun h => A h t) (fun v => x v t))
          (∑ h : Fin H, A' h * complexDeficit K (fun v => x v t₀) h) t₀) ∧
    -- (2) Explicit 24-cell 96-simplex 4-ball specialization
    (Work.DiscreteEntanglementEinstein24Cell.ball24V = 25 ∧
      Work.DiscreteEntanglementEinstein24Cell.ball24F = 312 ∧
      Work.DiscreteEntanglementEinstein24Cell.ball24S4 = 96 ∧
      Work.DiscreteEntanglementEinstein24Cell.ball24Euler = 1 ∧
      ∀ (K : SimplicialComplex4D 25 312 96)
        (x : Fin 25 → ℝ → (Fin 4 → ℝ)) (x' : Fin 25 → Fin 4 → ℝ)
        (A : Fin 312 → ℝ → ℝ) (A' : Fin 312 → ℝ) (t₀ : ℝ),
        (∀ v μ, HasDerivAt (fun t => x v t μ) (x' v μ) t₀) →
        (∀ h, HasDerivAt (A h) (A' h) t₀) →
        (∀ σ : Fin 96, (simplexEdgeMatrix (complexSimplexVerts K (fun v => x v t₀) σ)).det ≠ 0) →
        (∀ (σ : Fin 96) (e : SimplexRidge 4),
          A (K.ridgeHinge σ e) t₀ =
            simplexRidgeVolume (complexSimplexVerts K (fun v => x v t₀) σ) e.1.1 e.1.2) →
        HasDerivAt (fun t => complexReggeAction K (fun h => A h t) (fun v => x v t))
          (∑ h : Fin 312, A' h * complexDeficit K (fun v => x v t₀) h) t₀) ∧
    -- (3) Exact C² Hessian symmetry and Linearized Discrete Bianchi Identity
    (∀ {H : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A ε : Fin H → E → ℝ) (q₀ : E),
      (∀ h : Fin H, ContDiffAt ℝ 2 (A h) q₀) →
      (∀ h : Fin H, ContDiffAt ℝ 2 (ε h) q₀) →
      (∀ᶠ q in 𝓝 q₀, ∀ v : E, ∑ h : Fin H, A h q * fderiv ℝ (ε h) q v = 0) →
      (∀ v : E, fderiv ℝ (reggeAction A ε) q₀ v = ∑ h : Fin H, fderiv ℝ (A h) q₀ v * ε h q₀) ∧
      (∀ w v : E,
        fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ w v =
        ∑ h : Fin H,
          (fderiv ℝ (ε h) q₀ w * fderiv ℝ (A h) q₀ v +
            ε h q₀ * fderiv ℝ (fderiv ℝ (A h)) q₀ w v)) ∧
      (∀ w v : E,
        fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ w v =
        fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ v w) ∧
      (∀ w v : E,
        ∑ h : Fin H, fderiv ℝ (A h) q₀ v * fderiv ℝ (ε h) q₀ w =
        ∑ h : Fin H, fderiv ℝ (A h) q₀ w * fderiv ℝ (ε h) q₀ v) ∧
      ((∀ h : Fin H, ε h q₀ = 0) →
        ∀ ξ : E, (∀ᶠ s in 𝓝 (0 : ℝ), ∀ h : Fin H, ε h (q₀ + s • ξ) = 0) →
        ∀ η : E,
          fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ ξ η = 0 ∧
          fderiv ℝ (fderiv ℝ (reggeAction A ε)) q₀ η ξ = 0 ∧
          ∑ h : Fin H, fderiv ℝ (A h) q₀ ξ * fderiv ℝ (ε h) q₀ η = 0)) ∧
    -- (4) Unconditional C² smoothness & neighborhood Schläfli closure on 4D vertex space
    (∀ {V H S : ℕ} (K : SimplicialComplex4D V H S)
      (A : Fin H → (Fin V → Fin 4 → ℝ) → ℝ) (x₀ : Fin V → Fin 4 → ℝ),
      (∀ σ : Fin S, (simplexEdgeMatrix (complexSimplexVerts K x₀ σ)).det ≠ 0) →
      (∀ᶠ x in 𝓝 x₀, ∀ (σ : Fin S) (e : SimplexRidge 4),
        A (K.ridgeHinge σ e) x =
          simplexRidgeVolume (complexSimplexVerts K x σ) e.1.1 e.1.2) →
      (∀ h : Fin H, ContDiffAt ℝ 2 (fun x => complexDeficit K x h) x₀) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ v : Fin V → Fin 4 → ℝ,
        ∑ h : Fin H, A h x * fderiv ℝ (fun y => complexDeficit K y h) x v = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V H S K x x' A A' t₀ hx hA hNondeg hAreaMatch
    exact complex_first_variation K x x' A A' t₀ hx hA hNondeg hAreaMatch
  · refine ⟨rfl, rfl, rfl, by decide, ?_⟩
    intro K x x' A A' t₀ hx hA hNondeg hAreaMatch
    exact (complex_first_variation K x x' A A' t₀ hx hA hNondeg hAreaMatch).choose_spec.2.2
  · intro H E _ _ A ε q₀ hA hε hSchlafli
    exact regge_c2_hessian_and_bianchi A ε q₀ hA hε hSchlafli
  · intro V H S K A x₀ hNondeg hAreaEv
    refine ⟨fun h => contDiffAt_complexDeficit K x₀ hNondeg h, ?_⟩
    have hDetEv : ∀ σ : Fin S,
        ∀ᶠ x in 𝓝 x₀, (simplexEdgeMatrix (complexSimplexVerts K x σ)).det ≠ 0 := by
      intro σ
      have hCont : ContinuousAt (fun x : Fin V → Fin 4 → ℝ =>
          (simplexEdgeMatrix (complexSimplexVerts K x σ)).det) x₀ := by
        have hExtract : ContDiff ℝ 2 (fun x : Fin V → Fin 4 → ℝ => complexSimplexVerts K x σ) :=
          contDiff_pi.mpr fun a =>
            contDiff_apply ℝ (fun _ : Fin V => Fin 4 → ℝ) (K.verts σ a)
        exact ((contDiffAt_simplex_det (complexSimplexVerts K x₀ σ)).comp x₀
          hExtract.contDiffAt).continuousAt
      exact hCont.eventually_ne (hNondeg σ)
    have hAllDetEv : ∀ᶠ x in 𝓝 x₀,
        ∀ σ : Fin S, (simplexEdgeMatrix (complexSimplexVerts K x σ)).det ≠ 0 :=
      Filter.eventually_all.mpr hDetEv
    filter_upwards [hAllDetEv, hAreaEv] with x hxNondeg hxArea v
    have hDefC2 : ∀ h : Fin H, ContDiffAt ℝ 2 (fun y => complexDeficit K y h) x :=
      fun h => contDiffAt_complexDeficit K x hxNondeg h
    obtain ⟨ε', hε', hCancel, _⟩ := complex_first_variation K
      (fun u t μ => x u μ + t * v u μ) (fun u μ => v u μ)
      (fun h _ => A h x) (fun _ => 0) 0
      (fun u μ => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v u μ)).const_add (x u μ))
      (fun h => hasDerivAt_const (0 : ℝ) (A h x))
      (by simpa using hxNondeg)
      (by simpa using hxArea)
    have hEqDeriv : ∀ h : Fin H,
        fderiv ℝ (fun y => complexDeficit K y h) x v = ε' h := by
      intro h
      have hLine : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hComp : HasDerivAt (fun t : ℝ => complexDeficit K (x + t • v) h)
          (fderiv ℝ (fun y => complexDeficit K y h) x v) 0 := by
        have hDiff : HasFDerivAt (fun y => complexDeficit K y h)
            (fderiv ℝ (fun y => complexDeficit K y h) x) (x + (0 : ℝ) • v) := by
          simpa using ((hDefC2 h).differentiableAt (by simp)).hasFDerivAt
        exact hDiff.comp_hasDerivAt 0 hLine
      have hFunEq : (fun t : ℝ => complexDeficit K (x + t • v) h) =
          fun t : ℝ => complexDeficit K (fun u μ => x u μ + t * v u μ) h := by
        funext t
        congr 1
      rw [hFunEq] at hComp
      exact hComp.unique (hε' h)
    simp_rw [hEqDeriv]
    exact hCancel

end QuantumOperatorFoundationsAndSimplicialSchlafli
end Work
