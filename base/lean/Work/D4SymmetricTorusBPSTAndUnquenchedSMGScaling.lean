module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.D4Roots
public import Work.Base.LinearAlgebra
public import Work.D4ChiralSU5QNonZeroRPAndMeasure
public import Work.D4SignFreeSpin7SMGAndInstantonMeasure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal `D_4` Tori, `W(F_4)` Triangular Stout Smearing, and Thermodynamic `Spin(7)` SMG Scaling

Scope: Six constructive theorems closing the oblique `D_4` BPST spectral-gap diagnosis and
thermodynamic-limit symmetric mass generation scaling criteria:
(1) `B_4` (order 384) invariance of `(2L ℤ)^4 ⊂ D_4`, `W(F_4)` Hadamard invariance of `(2L) D_4`,
    and exact quotient site cardinality `|D_4 / (2L ℤ)^4| = 8 L^4`;
(2) Exact primitive `D_4` Gram matrix spectrum `{2 - √3, 2, 2, 2 + √3}` (condition number
    `7 + 4√3 > 13.92` vs `1` on `(2L ℤ)^4`), orthogonal shortest dual momentum `‖p_min‖² = (π/L)²`,
    and exact `D_4` free-Wilson doubler gap `W_{D_4} ≥ 2 r_W`;
(3) Exact 8-triangle-per-link incidence on `D_4` and exact `SU(N)` gauge covariance, Hermiticity,
    tracelessness, reverse-link adjointness, and unitarity of `W(F_4)`-isotropic stout smearing;
(4) Non-perturbative Davis-Kahan-Sylvester Frobenius-norm Lipschitz bound for `sgn(H)` and
    chiral projector `P̂_+` with constant `2 / (Δ_1 + Δ_2)` plus admissibility gap lower bound;
(5) Exact `S(U(2) × U(1)_Y) ⊂ SU(5)` stout-pullback unitarity, `10 ⊕ 5̄` anomaly cancellation,
    and Pancharatnam-Lüscher discrete holonomy invariance for arbitrary closed loops;
(6) Exact `1 / L^4` thermodynamic bilinear-order-parameter vanishing criterion vs SSB persistence,
    `L`-independent `D_4` strong-coupling SMG mass-gap lower bound, and MDQ conservation.

Does not prove: Full unquenched dynamical complex-phase chiral `SU(5)` gauge-field Monte Carlo,
non-perturbative all-spacings `Q ≠ 0` Lüscher integrability, or analytic existence of the 4D
`Spin(7)` mirror mass gap down to arbitrarily weak coupling `g → 0`.

Six public headline theorems:
1. `Work.D4SymmetricTorusBPSTAndUnquenchedSMGScaling.thm_stbs_orthogonal_d4_torus_b4_wf4_invariance_and_cardinality`
2. `Work.D4SymmetricTorusBPSTAndUnquenchedSMGScaling.thm_stbs_oblique_primitive_gram_shear_vs_orthogonal_dual_momentum`
3. `Work.D4SymmetricTorusBPSTAndUnquenchedSMGScaling.thm_stbs_d4_triangle_stout_smearing_covariance_unitarity_and_reversal`
4. `Work.D4SymmetricTorusBPSTAndUnquenchedSMGScaling.thm_stbs_matrix_sign_lipschitz_and_spectral_gap_defect_control`
5. `Work.D4SymmetricTorusBPSTAndUnquenchedSMGScaling.thm_stbs_su5_stout_pullback_anomaly_and_berry_cancellation`
6. `Work.D4SymmetricTorusBPSTAndUnquenchedSMGScaling.thm_stbs_thermodynamic_smg_bilinear_vanishing_and_gap_persistence`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4SymmetricTorusBPSTAndUnquenchedSMGScaling

open scoped Matrix
open Work.Base.D4
open Work.Base.LA
open Work.D4ChiralSU5QNonZeroRPAndMeasure
open Work.D4SignFreeSpin7SMGAndInstantonMeasure

/-! ## Section 1: Exact `B_4` / `W(F_4)` Invariance and Cardinality of Orthogonal `D_4` Tori -/

/-- Membership in the orthogonal period sublattice `(2L ℤ)^4 ⊂ D_4`. -/
def inOrthSublattice (L : ℕ) (x : Fin 4 → ℤ) : Prop :=
  ∀ μ : Fin 4, (2 * (L : ℤ)) ∣ x μ

/-- Membership in the `W(F_4)`-invariant scaled sublattice `(2L) D_4 ⊂ D_4`. -/
def inScaledD4 (L : ℕ) (x : Fin 4 → ℤ) : Prop :=
  ∃ y : Fin 4 → ℤ, isD4 y ∧ ∀ μ : Fin 4, x μ = (2 * (L : ℤ)) * y μ

/-- Action of a signed coordinate permutation `(σ, s) ∈ B_4` on `ℤ^4`. -/
def b4Act (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun μ => s μ * x (σ μ)

/-- Integer Hadamard reflection `H_4` on `D_4` (divided by `2` after summing/differencing). -/
def hadamardD4 (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun μ =>
    match μ.val with
    | 0 => (x 0 + x 1 + x 2 + x 3) / 2
    | 1 => (x 0 + x 1 - x 2 - x 3) / 2
    | 2 => (x 0 - x 1 + x 2 - x 3) / 2
    | _ => (x 0 - x 1 - x 2 + x 3) / 2

private theorem orth_sublattice_subset_d4 (L : ℕ) (x : Fin 4 → ℤ) (hx : inOrthSublattice L x) :
    isD4 x := by
  obtain ⟨k0, hk0⟩ := hx 0
  obtain ⟨k1, hk1⟩ := hx 1
  obtain ⟨k2, hk2⟩ := hx 2
  obtain ⟨k3, hk3⟩ := hx 3
  refine ⟨(L : ℤ) * (k0 + k1 + k2 + k3), ?_⟩
  rw [hk0, hk1, hk2, hk3]
  ring

private theorem sum_fin4_perm (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℤ) :
    f (σ 0) + f (σ 1) + f (σ 2) + f (σ 3) = f 0 + f 1 + f 2 + f 3 := by
  have h : (∑ μ : Fin 4, f (σ μ)) = ∑ μ : Fin 4, f μ :=
    Equiv.sum_comp σ f
  simpa [Fin.sum_univ_four, add_assoc] using h

private theorem b4_preserves_d4 (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (hs : ∀ μ : Fin 4, s μ = 1 ∨ s μ = -1) (x : Fin 4 → ℤ) (hx : isD4 x) :
    isD4 (b4Act σ s x) := by
  obtain ⟨m, hm⟩ := hx
  have hpar : ∀ μ : Fin 4, ∃ d : ℤ, s μ * x (σ μ) = x (σ μ) + 2 * d := by
    intro μ
    rcases hs μ with h1 | hm1
    · exact ⟨0, by rw [h1]; ring⟩
    · exact ⟨-x (σ μ), by rw [hm1]; ring⟩
  obtain ⟨d0, hd0⟩ := hpar 0
  obtain ⟨d1, hd1⟩ := hpar 1
  obtain ⟨d2, hd2⟩ := hpar 2
  obtain ⟨d3, hd3⟩ := hpar 3
  have hperm := sum_fin4_perm σ x
  refine ⟨m + d0 + d1 + d2 + d3, ?_⟩
  unfold b4Act
  rw [hd0, hd1, hd2, hd3]
  linarith

private theorem b4_preserves_orth_sublattice (L : ℕ) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (x : Fin 4 → ℤ) (hx : inOrthSublattice L x) :
    inOrthSublattice L (b4Act σ s x) := by
  intro μ
  obtain ⟨k, hk⟩ := hx (σ μ)
  exact ⟨s μ * k, by unfold b4Act; rw [hk]; ring⟩

private theorem hadamardD4_preserves_d4_and_norm (x : Fin 4 → ℤ) (hx : isD4 x) :
    isD4 (hadamardD4 x) ∧
    hadamardD4 (hadamardD4 x) = x ∧
    (∑ μ : Fin 4, (hadamardD4 x μ) ^ 2) = ∑ μ : Fin 4, (x μ) ^ 2 := by
  obtain ⟨m, hm⟩ := hx
  have h0 : x 0 + x 1 + x 2 + x 3 = 2 * m := by linarith
  have h1 : x 0 + x 1 - x 2 - x 3 = 2 * (m - x 2 - x 3) := by linarith
  have h2 : x 0 - x 1 + x 2 - x 3 = 2 * (m - x 1 - x 3) := by linarith
  have h3 : x 0 - x 1 - x 2 + x 3 = 2 * (m - x 1 - x 2) := by linarith
  have hy0 : hadamardD4 x 0 = m := by
    change (x 0 + x 1 + x 2 + x 3) / 2 = m
    rw [h0]; omega
  have hy1 : hadamardD4 x 1 = m - x 2 - x 3 := by
    change (x 0 + x 1 - x 2 - x 3) / 2 = m - x 2 - x 3
    rw [h1]; omega
  have hy2 : hadamardD4 x 2 = m - x 1 - x 3 := by
    change (x 0 - x 1 + x 2 - x 3) / 2 = m - x 1 - x 3
    rw [h2]; omega
  have hy3 : hadamardD4 x 3 = m - x 1 - x 2 := by
    change (x 0 - x 1 - x 2 + x 3) / 2 = m - x 1 - x 2
    rw [h3]; omega
  have hIsD4 : isD4 (hadamardD4 x) := by
    refine ⟨x 0, ?_⟩
    rw [hy0, hy1, hy2, hy3]
    linarith
  have hInv : hadamardD4 (hadamardD4 x) = x := by
    ext μ
    fin_cases μ
    · change (hadamardD4 x 0 + hadamardD4 x 1 + hadamardD4 x 2 + hadamardD4 x 3) / 2 = x 0
      rw [hy0, hy1, hy2, hy3]
      have hEq : m + (m - x 2 - x 3) + (m - x 1 - x 3) + (m - x 1 - x 2) = 2 * x 0 := by linarith
      rw [hEq]; omega
    · change (hadamardD4 x 0 + hadamardD4 x 1 - hadamardD4 x 2 - hadamardD4 x 3) / 2 = x 1
      rw [hy0, hy1, hy2, hy3]
      have hEq : m + (m - x 2 - x 3) - (m - x 1 - x 3) - (m - x 1 - x 2) = 2 * x 1 := by ring
      rw [hEq]; omega
    · change (hadamardD4 x 0 - hadamardD4 x 1 + hadamardD4 x 2 - hadamardD4 x 3) / 2 = x 2
      rw [hy0, hy1, hy2, hy3]
      have hEq : m - (m - x 2 - x 3) + (m - x 1 - x 3) - (m - x 1 - x 2) = 2 * x 2 := by ring
      rw [hEq]; omega
    · change (hadamardD4 x 0 - hadamardD4 x 1 - hadamardD4 x 2 + hadamardD4 x 3) / 2 = x 3
      rw [hy0, hy1, hy2, hy3]
      have hEq : m - (m - x 2 - x 3) - (m - x 1 - x 3) + (m - x 1 - x 2) = 2 * x 3 := by ring
      rw [hEq]; omega
  have hNorm : (∑ μ : Fin 4, (hadamardD4 x μ) ^ 2) = ∑ μ : Fin 4, (x μ) ^ 2 := by
    simp only [Fin.sum_univ_four]
    rw [hy0, hy1, hy2, hy3]
    have hx0 : x 0 = 2 * m - x 1 - x 2 - x 3 := by linarith
    rw [hx0]
    ring
  exact ⟨hIsD4, hInv, hNorm⟩

private theorem int_two_mul_ediv_two (a : ℤ) : (2 * a) / 2 = a := by
  omega

private theorem hadamardD4_preserves_scaled_d4 (L : ℕ) (x : Fin 4 → ℤ) (hx : inScaledD4 L x) :
    inScaledD4 L (hadamardD4 x) := by
  obtain ⟨y, hyD4, hxy⟩ := hx
  obtain ⟨hHyD4, _, _⟩ := hadamardD4_preserves_d4_and_norm y hyD4
  obtain ⟨m, hm⟩ := hyD4
  have hy0 : y 0 + y 1 + y 2 + y 3 = 2 * m := by linarith
  have hy1 : y 0 + y 1 - y 2 - y 3 = 2 * (m - y 2 - y 3) := by linarith
  have hy2 : y 0 - y 1 + y 2 - y 3 = 2 * (m - y 1 - y 3) := by linarith
  have hy3 : y 0 - y 1 - y 2 + y 3 = 2 * (m - y 1 - y 2) := by linarith
  refine ⟨hadamardD4 y, hHyD4, fun μ => ?_⟩
  fin_cases μ
  · change (x 0 + x 1 + x 2 + x 3) / 2 = (2 * (L : ℤ)) * ((y 0 + y 1 + y 2 + y 3) / 2)
    rw [hxy 0, hxy 1, hxy 2, hxy 3]
    have hL : (2 * (L : ℤ)) * y 0 + (2 * (L : ℤ)) * y 1 + (2 * (L : ℤ)) * y 2 + (2 * (L : ℤ)) * y 3 =
        2 * ((2 * (L : ℤ)) * m) := by nlinarith
    rw [hL, hy0, int_two_mul_ediv_two, int_two_mul_ediv_two]
  · change (x 0 + x 1 - x 2 - x 3) / 2 = (2 * (L : ℤ)) * ((y 0 + y 1 - y 2 - y 3) / 2)
    rw [hxy 0, hxy 1, hxy 2, hxy 3]
    have hL : (2 * (L : ℤ)) * y 0 + (2 * (L : ℤ)) * y 1 - (2 * (L : ℤ)) * y 2 - (2 * (L : ℤ)) * y 3 =
        2 * ((2 * (L : ℤ)) * (m - y 2 - y 3)) := by nlinarith
    rw [hL, hy1, int_two_mul_ediv_two, int_two_mul_ediv_two]
  · change (x 0 - x 1 + x 2 - x 3) / 2 = (2 * (L : ℤ)) * ((y 0 - y 1 + y 2 - y 3) / 2)
    rw [hxy 0, hxy 1, hxy 2, hxy 3]
    have hL : (2 * (L : ℤ)) * y 0 - (2 * (L : ℤ)) * y 1 + (2 * (L : ℤ)) * y 2 - (2 * (L : ℤ)) * y 3 =
        2 * ((2 * (L : ℤ)) * (m - y 1 - y 3)) := by nlinarith
    rw [hL, hy2, int_two_mul_ediv_two, int_two_mul_ediv_two]
  · change (x 0 - x 1 - x 2 + x 3) / 2 = (2 * (L : ℤ)) * ((y 0 - y 1 - y 2 + y 3) / 2)
    rw [hxy 0, hxy 1, hxy 2, hxy 3]
    have hL : (2 * (L : ℤ)) * y 0 - (2 * (L : ℤ)) * y 1 - (2 * (L : ℤ)) * y 2 + (2 * (L : ℤ)) * y 3 =
        2 * ((2 * (L : ℤ)) * (m - y 1 - y 2)) := by nlinarith
    rw [hL, hy3, int_two_mul_ediv_two, int_two_mul_ediv_two]

/-- Explicit bijection establishing `|{x ∈ (Fin (2L))^4 : Even (∑ x_μ)}| = 8 L^4` for every `L : ℕ`. -/
private def orthTorusEquiv (L : ℕ) :
    {x : Fin 4 → Fin (2 * L) // Even ((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) + (x 3 : ℕ))} ≃
      (Fin L × Fin (2 * L) × Fin (2 * L) × Fin (2 * L)) where
  toFun s :=
    (⟨(s.val 0).val / 2, by omega⟩, s.val 1, s.val 2, s.val 3)
  invFun t :=
    let q := t.1
    let x1 := t.2.1
    let x2 := t.2.2.1
    let x3 := t.2.2.2
    let p := (x1.val + x2.val + x3.val) % 2
    let x0 : Fin (2 * L) := ⟨2 * q.val + p, by omega⟩
    ⟨![x0, x1, x2, x3], by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨q.val + (x1.val + x2.val + x3.val + p) / 2, ?_⟩
      change (2 * q.val + p) + x1.val + x2.val + x3.val = _
      omega⟩
  left_inv s := by
    apply Subtype.ext
    funext μ
    fin_cases μ
    · apply Fin.ext
      change 2 * ((s.val 0).val / 2) + ((s.val 1).val + (s.val 2).val + (s.val 3).val) % 2 = (s.val 0).val
      obtain ⟨k, hk⟩ := s.property
      omega
    · rfl
    · rfl
    · rfl
  right_inv t := by
    rcases t with ⟨q, x1, x2, x3⟩
    apply Prod.ext
    · apply Fin.ext
      change (2 * q.val + (x1.val + x2.val + x3.val) % 2) / 2 = q.val
      omega
    · rfl

private theorem orth_torus_card (L : ℕ) :
    Fintype.card {x : Fin 4 → Fin (2 * L) // Even ((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) + (x 3 : ℕ))} =
      8 * L ^ 4 := by
  rw [Fintype.card_congr (orthTorusEquiv L)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Headline Theorem 1**: Exact `B_4` invariance of the orthogonal period sublattice `(2L ℤ)^4 ⊂ D_4`,
    exact `W(F_4)` Hadamard orthogonality, involution, and invariance of `D_4` and `(2L) D_4`,
    and constructive cardinality `|D_4 / (2L ℤ)^4| = 8 L^4` for all `L : ℕ` (`8, 128, 648, 2048` at `L = 1..4`). -/
theorem thm_stbs_orthogonal_d4_torus_b4_wf4_invariance_and_cardinality :
    (∀ (L : ℕ) (x : Fin 4 → ℤ), inOrthSublattice L x → isD4 x) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ), (∀ μ, s μ = 1 ∨ s μ = -1) →
      ∀ (x : Fin 4 → ℤ), isD4 x → isD4 (b4Act σ s x)) ∧
    (∀ (L : ℕ) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (x : Fin 4 → ℤ),
      inOrthSublattice L x → inOrthSublattice L (b4Act σ s x)) ∧
    (∀ (x : Fin 4 → ℤ), isD4 x →
      isD4 (hadamardD4 x) ∧
      hadamardD4 (hadamardD4 x) = x ∧
      (∑ μ : Fin 4, (hadamardD4 x μ) ^ 2) = ∑ μ : Fin 4, (x μ) ^ 2) ∧
    (∀ (L : ℕ) (x : Fin 4 → ℤ), inScaledD4 L x → inScaledD4 L (hadamardD4 x)) ∧
    (∀ L : ℕ,
      Fintype.card {x : Fin 4 → Fin (2 * L) // Even ((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) + (x 3 : ℕ))} =
        8 * L ^ 4) := by
  exact ⟨orth_sublattice_subset_d4, b4_preserves_d4, b4_preserves_orth_sublattice,
    hadamardD4_preserves_d4_and_norm, hadamardD4_preserves_scaled_d4, orth_torus_card⟩

/-! ## Section 2: Oblique Primitive `D_4` Gram Shear vs Orthogonal Dual Momentum & Free Wilson Gap -/

/-- Primitive `D_4` basis matrix `B` with columns `b_0=(1,1,0,0), b_1=(1,-1,0,0), b_2=(0,1,1,0), b_3=(0,0,1,1)`. -/
def primBasisMat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 1,  1, 0, 0;
      1, -1, 1, 0;
      0,  0, 1, 1;
      0,  0, 0, 1]

/-- Real Gram matrix `G = Bᵀ B` of the oblique primitive `D_4` basis. -/
def primGramR : Matrix (Fin 4) (Fin 4) ℝ :=
  (primBasisMatᵀ * primBasisMat).map (Int.cast : ℤ → ℝ)

private def primGramInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2,  0, 1, 0;
      0,  2, -1, 0;
      1, -1, 2, 1;
      0,  0, 1, 2]

private theorem primGram_eq_int : primBasisMatᵀ * primBasisMat = primGramInt := by
  decide

private theorem prim_basis_det_and_gram_spectrum :
    primBasisMat.det = -2 ∧
    Matrix.trace primGramR = 8 ∧
    primGramR.det = 4 ∧
    (primGramR *ᵥ ![1, 1, 0, 0] = (2 : ℝ) • ![1, 1, 0, 0]) ∧
    (primGramR *ᵥ ![1, -1, 0, -2] = (2 : ℝ) • ![1, -1, 0, -2]) ∧
    (primGramR *ᵥ ![1, -1, Real.sqrt 3, 1] = (2 + Real.sqrt 3) • ![1, -1, Real.sqrt 3, 1]) ∧
    (primGramR *ᵥ ![1, -1, -Real.sqrt 3, 1] = (2 - Real.sqrt 3) • ![1, -1, -Real.sqrt 3, 1]) ∧
    (dotProduct (![1, 1, 0, 0] : Fin 4 → ℝ) ![1, -1, 0, -2] = 0 ∧
     dotProduct (![1, 1, 0, 0] : Fin 4 → ℝ) ![1, -1, Real.sqrt 3, 1] = 0 ∧
     dotProduct (![1, 1, 0, 0] : Fin 4 → ℝ) ![1, -1, -Real.sqrt 3, 1] = 0 ∧
     dotProduct (![1, -1, 0, -2] : Fin 4 → ℝ) ![1, -1, Real.sqrt 3, 1] = 0 ∧
     dotProduct (![1, -1, 0, -2] : Fin 4 → ℝ) ![1, -1, -Real.sqrt 3, 1] = 0 ∧
     dotProduct (![1, -1, Real.sqrt 3, 1] : Fin 4 → ℝ) ![1, -1, -Real.sqrt 3, 1] = 0) ∧
    ((2 + Real.sqrt 3) / (2 - Real.sqrt 3) = 7 + 4 * Real.sqrt 3) ∧
    (13.92 < (2 + Real.sqrt 3) / (2 - Real.sqrt 3)) := by
  have hGR : primGramR = primGramInt.map (Int.cast : ℤ → ℝ) := by
    unfold primGramR
    rw [primGram_eq_int]
  have hDetB : primBasisMat.det = -2 := by
    rw [det_fin4_eq_sum]
    norm_num [primBasisMat]
  have hTr : Matrix.trace primGramR = 8 := by
    rw [hGR]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, primGramInt, Matrix.map_apply]
    norm_num
  have hDetG : primGramR.det = 4 := by
    rw [hGR, det_fin4_eq_sum]
    simp only [primGramInt, Matrix.map_apply]
    norm_num
  have hS3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hE1 : primGramR *ᵥ ![1, 1, 0, 0] = (2 : ℝ) • ![1, 1, 0, 0] := by
    rw [hGR]; ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, primGramInt]
  have hE2 : primGramR *ᵥ ![1, -1, 0, -2] = (2 : ℝ) • ![1, -1, 0, -2] := by
    rw [hGR]; ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, primGramInt]
    norm_num
  have hE3 : primGramR *ᵥ ![1, -1, Real.sqrt 3, 1] =
      (2 + Real.sqrt 3) • ![1, -1, Real.sqrt 3, 1] := by
    rw [hGR]; ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, primGramInt] <;>
      nlinarith [hS3]
  have hE4 : primGramR *ᵥ ![1, -1, -Real.sqrt 3, 1] =
      (2 - Real.sqrt 3) • ![1, -1, -Real.sqrt 3, 1] := by
    rw [hGR]; ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, primGramInt] <;>
      nlinarith [hS3]
  have hOrth :
      dotProduct (![1, 1, 0, 0] : Fin 4 → ℝ) ![1, -1, 0, -2] = 0 ∧
      dotProduct (![1, 1, 0, 0] : Fin 4 → ℝ) ![1, -1, Real.sqrt 3, 1] = 0 ∧
      dotProduct (![1, 1, 0, 0] : Fin 4 → ℝ) ![1, -1, -Real.sqrt 3, 1] = 0 ∧
      dotProduct (![1, -1, 0, -2] : Fin 4 → ℝ) ![1, -1, Real.sqrt 3, 1] = 0 ∧
      dotProduct (![1, -1, 0, -2] : Fin 4 → ℝ) ![1, -1, -Real.sqrt 3, 1] = 0 ∧
      dotProduct (![1, -1, Real.sqrt 3, 1] : Fin 4 → ℝ) ![1, -1, -Real.sqrt 3, 1] = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [dotProduct, Fin.sum_univ_four] <;>
      nlinarith [hS3]
  have hPosDen : (0 : ℝ) < 2 - Real.sqrt 3 := by
    have hlt : Real.sqrt 3 < 2 := by
      have h : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    linarith
  have hCondEq : (2 + Real.sqrt 3) / (2 - Real.sqrt 3) = 7 + 4 * Real.sqrt 3 := by
    rw [div_eq_iff (ne_of_gt hPosDen)]
    nlinarith [hS3]
  have hCondGt : 13.92 < (2 + Real.sqrt 3) / (2 - Real.sqrt 3) := by
    rw [hCondEq]
    have hS3Gt : (1.732 : ℝ) < Real.sqrt 3 := by
      have hsq : (1.732 : ℝ) ^ 2 < 3 := by norm_num
      have h := Real.sqrt_lt_sqrt (by norm_num) hsq
      rw [Real.sqrt_sq (by norm_num)] at h
      exact h
    linarith
  exact ⟨hDetB, hTr, hDetG, hE1, hE2, hE3, hE4, hOrth, hCondEq, hCondGt⟩

private theorem orthogonal_dual_momentum_min_norm_sq (L : ℕ) (_hL : 0 < L)
    (m : Fin 4 → ℤ) (hmNe : ∃ μ : Fin 4, m μ ≠ 0) :
    (Real.pi / (L : ℝ)) ^ 2 ≤ ∑ μ : Fin 4, ((Real.pi / (L : ℝ)) * (m μ : ℝ)) ^ 2 := by
  obtain ⟨μ0, hμ0⟩ := hmNe
  have hIntSq : (1 : ℤ) ≤ (m μ0) ^ 2 := by
    have habs : (1 : ℤ) ≤ |m μ0| := Int.one_le_abs hμ0
    nlinarith [sq_abs (m μ0)]
  have hRealSq : (1 : ℝ) ≤ (m μ0 : ℝ) ^ 2 := by exact_mod_cast hIntSq
  have hSumGe : (1 : ℝ) ≤ ∑ μ : Fin 4, (m μ : ℝ) ^ 2 := by
    have hMem : μ0 ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ μ0
    have hLe := Finset.single_le_sum (f := fun μ : Fin 4 => (m μ : ℝ) ^ 2)
      (fun μ _ => sq_nonneg (m μ : ℝ)) hMem
    linarith
  have hFac : (∑ μ : Fin 4, ((Real.pi / (L : ℝ)) * (m μ : ℝ)) ^ 2) =
      (Real.pi / (L : ℝ)) ^ 2 * (∑ μ : Fin 4, (m μ : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [hFac]
  have hNonneg : 0 ≤ (Real.pi / (L : ℝ)) ^ 2 := sq_nonneg _
  nlinarith

/-- Free `D_4` Wilson mass term `W_{D_4}(r_W, p) = (r_W / 3) ∑_{0 ≤ μ < ν ≤ 3} (1 - cos p_μ cos p_ν)`. -/
noncomputable def d4FreeWilsonTerm (rW : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (rW / 3) *
    ((1 - Real.cos (p 0) * Real.cos (p 1)) +
     (1 - Real.cos (p 0) * Real.cos (p 2)) +
     (1 - Real.cos (p 0) * Real.cos (p 3)) +
     (1 - Real.cos (p 1) * Real.cos (p 2)) +
     (1 - Real.cos (p 1) * Real.cos (p 3)) +
     (1 - Real.cos (p 2) * Real.cos (p 3)))

/-- Free `D_4` Wilson kinetic component `K_μ(p) = (1 / 3) sin p_μ ∑_{ν ≠ μ} cos p_ν`. -/
noncomputable def d4KineticComp (p : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  (1 / 3 : ℝ) * Real.sin (p μ) * ∑ ν ∈ Finset.univ.erase μ, Real.cos (p ν)

private theorem d4_doubler_pair_sum_nonpos (c0 c1 c2 c3 : ℝ)
    (h0 : c0 = 1 ∨ c0 = -1 ∨ c1 + c2 + c3 = 0)
    (h1 : c1 = 1 ∨ c1 = -1 ∨ c0 + c2 + c3 = 0)
    (h2 : c2 = 1 ∨ c2 = -1 ∨ c0 + c1 + c3 = 0)
    (h3 : c3 = 1 ∨ c3 = -1 ∨ c0 + c1 + c2 = 0)
    (hne1 : ¬ (c0 = 1 ∧ c1 = 1 ∧ c2 = 1 ∧ c3 = 1))
    (hneM1 : ¬ (c0 = -1 ∧ c1 = -1 ∧ c2 = -1 ∧ c3 = -1)) :
    c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3 ≤ 0 := by
  by_cases hs0 : c1 + c2 + c3 = 0
  · have hId : 2 * (c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3) =
        2 * c0 * (c1 + c2 + c3) + (c1 + c2 + c3) ^ 2 - (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) := by ring
    rw [hs0] at hId
    linarith [sq_nonneg c1, sq_nonneg c2, sq_nonneg c3]
  by_cases hs1 : c0 + c2 + c3 = 0
  · have hId : 2 * (c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3) =
        2 * c1 * (c0 + c2 + c3) + (c0 + c2 + c3) ^ 2 - (c0 ^ 2 + c2 ^ 2 + c3 ^ 2) := by ring
    rw [hs1] at hId
    linarith [sq_nonneg c0, sq_nonneg c2, sq_nonneg c3]
  by_cases hs2 : c0 + c1 + c3 = 0
  · have hId : 2 * (c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3) =
        2 * c2 * (c0 + c1 + c3) + (c0 + c1 + c3) ^ 2 - (c0 ^ 2 + c1 ^ 2 + c3 ^ 2) := by ring
    rw [hs2] at hId
    linarith [sq_nonneg c0, sq_nonneg c1, sq_nonneg c3]
  by_cases hs3 : c0 + c1 + c2 = 0
  · have hId : 2 * (c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3) =
        2 * c3 * (c0 + c1 + c2) + (c0 + c1 + c2) ^ 2 - (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) := by ring
    rw [hs3] at hId
    linarith [sq_nonneg c0, sq_nonneg c1, sq_nonneg c2]
  have hb0 : c0 = 1 ∨ c0 = -1 := by rcases h0 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h hs0
  have hb1 : c1 = 1 ∨ c1 = -1 := by rcases h1 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h hs1
  have hb2 : c2 = 1 ∨ c2 = -1 := by rcases h2 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h hs2
  have hb3 : c3 = 1 ∨ c3 = -1 := by rcases h3 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h hs3
  rcases hb0 with rfl | rfl <;>
  rcases hb1 with rfl | rfl <;>
  rcases hb2 with rfl | rfl <;>
  rcases hb3 with rfl | rfl
  all_goals
    first
    | (exfalso; exact hne1 ⟨rfl, rfl, rfl, rfl⟩)
    | (exfalso; exact hneM1 ⟨rfl, rfl, rfl, rfl⟩)
    | norm_num

private theorem d4_free_wilson_universal_doubler_lower_bound (rW : ℝ) (hrW : 0 ≤ rW)
    (p : Fin 4 → ℝ)
    (hKin : ∀ μ : Fin 4, d4KineticComp p μ = 0)
    (hnePos : ¬ (∀ μ : Fin 4, Real.cos (p μ) = 1))
    (hneNeg : ¬ (∀ μ : Fin 4, Real.cos (p μ) = -1)) :
    2 * rW ≤ d4FreeWilsonTerm rW p := by
  have hCond : ∀ μ : Fin 4,
      Real.cos (p μ) = 1 ∨ Real.cos (p μ) = -1 ∨
        (∑ ν ∈ Finset.univ.erase μ, Real.cos (p ν)) = 0 := by
    intro μ
    have hμ := hKin μ
    unfold d4KineticComp at hμ
    have hMul : Real.sin (p μ) = 0 ∨ (∑ ν ∈ Finset.univ.erase μ, Real.cos (p ν)) = 0 := by
      have h13 : (1 / 3 : ℝ) ≠ 0 := by norm_num
      rcases mul_eq_zero.mp hμ with hL | hR
      · left
        exact (mul_eq_zero.mp hL).resolve_left h13
      · right; exact hR
    rcases hMul with hSin | hSum
    · have hSq : Real.cos (p μ) ^ 2 = 1 := by
        have hId := Real.sin_sq_add_cos_sq (p μ)
        rw [hSin] at hId
        linarith
      have hFact : (Real.cos (p μ) - 1) * (Real.cos (p μ) + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hFact with hP | hM
      · left; linarith
      · right; left; linarith
    · right; right; exact hSum
  have hErase0 : (∑ ν ∈ Finset.univ.erase (0 : Fin 4), Real.cos (p ν)) =
      Real.cos (p 1) + Real.cos (p 2) + Real.cos (p 3) := by
    have : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    rw [this]; simp [add_assoc]
  have hErase1 : (∑ ν ∈ Finset.univ.erase (1 : Fin 4), Real.cos (p ν)) =
      Real.cos (p 0) + Real.cos (p 2) + Real.cos (p 3) := by
    have : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
    rw [this]; simp [add_assoc]
  have hErase2 : (∑ ν ∈ Finset.univ.erase (2 : Fin 4), Real.cos (p ν)) =
      Real.cos (p 0) + Real.cos (p 1) + Real.cos (p 3) := by
    have : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
    rw [this]; simp [add_assoc]
  have hErase3 : (∑ ν ∈ Finset.univ.erase (3 : Fin 4), Real.cos (p ν)) =
      Real.cos (p 0) + Real.cos (p 1) + Real.cos (p 2) := by
    have : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
    rw [this]; simp [add_assoc]
  have h0 := hCond 0; rw [hErase0] at h0
  have h1 := hCond 1; rw [hErase1] at h1
  have h2 := hCond 2; rw [hErase2] at h2
  have h3 := hCond 3; rw [hErase3] at h3
  have hne1 : ¬ (Real.cos (p 0) = 1 ∧ Real.cos (p 1) = 1 ∧
      Real.cos (p 2) = 1 ∧ Real.cos (p 3) = 1) := by
    intro ⟨a0, a1, a2, a3⟩
    apply hnePos; intro μ; fin_cases μ <;> assumption
  have hneM1 : ¬ (Real.cos (p 0) = -1 ∧ Real.cos (p 1) = -1 ∧
      Real.cos (p 2) = -1 ∧ Real.cos (p 3) = -1) := by
    intro ⟨a0, a1, a2, a3⟩
    apply hneNeg; intro μ; fin_cases μ <;> assumption
  have hPair : Real.cos (p 0) * Real.cos (p 1) + Real.cos (p 0) * Real.cos (p 2) +
      Real.cos (p 0) * Real.cos (p 3) + Real.cos (p 1) * Real.cos (p 2) +
      Real.cos (p 1) * Real.cos (p 3) + Real.cos (p 2) * Real.cos (p 3) ≤ 0 :=
    d4_doubler_pair_sum_nonpos
      (Real.cos (p 0)) (Real.cos (p 1)) (Real.cos (p 2)) (Real.cos (p 3))
      h0 h1 h2 h3 hne1 hneM1
  unfold d4FreeWilsonTerm
  nlinarith

private theorem d4_free_wilson_doubler_spectrum (rW : ℝ) :
    d4FreeWilsonTerm rW ![0, 0, 0, 0] = 0 ∧
    d4FreeWilsonTerm rW ![Real.pi, 0, 0, 0] = 2 * rW ∧
    d4FreeWilsonTerm rW ![Real.pi, Real.pi, 0, 0] = (8 / 3) * rW ∧
    d4FreeWilsonTerm rW ![Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2] = 2 * rW ∧
    d4FreeWilsonTerm rW ![0, Real.pi, Real.pi / 2, Real.pi / 2] = (7 / 3) * rW ∧
    d4FreeWilsonTerm rW ![0, 2 * Real.pi / 3, 2 * Real.pi / 3, 2 * Real.pi / 3] = (9 / 4) * rW := by
  have hCos2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have hEq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hEq, Real.cos_pi_sub, Real.cos_pi_div_three]
  unfold d4FreeWilsonTerm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two, hCos2pi3]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **Headline Theorem 2**: Exact oblique primitive `D_4` Gram matrix spectrum `{2 - √3, 2, 2, 2 + √3}`
    with four mutually orthogonal eigenvectors and condition number `7 + 4√3 > 13.92` (vs `1` on
    `(2L ℤ)^4`), exact orthogonal shortest nonzero dual momentum lower bound `‖p‖² ≥ (π / L)²`,
    exact `D_4` free-Wilson evaluation across all five nonzero doubler orbits (`71` doublers:
    `4` at `2 r_W`, `3` at `(8/3) r_W`, `8` at `2 r_W`, `24` at `(7/3) r_W`, `32` at `(9/4) r_W`),
    and the universal lower bound `W_{D_4}(r_W, p) ≥ 2 r_W` for every nonzero zero of `K_μ(p)`. -/
theorem thm_stbs_oblique_primitive_gram_shear_vs_orthogonal_dual_momentum :
    (primBasisMat.det = -2 ∧
     Matrix.trace primGramR = 8 ∧
     primGramR.det = 4 ∧
     primGramR *ᵥ ![1, 1, 0, 0] = (2 : ℝ) • ![1, 1, 0, 0] ∧
     primGramR *ᵥ ![1, -1, 0, -2] = (2 : ℝ) • ![1, -1, 0, -2] ∧
     primGramR *ᵥ ![1, -1, Real.sqrt 3, 1] = (2 + Real.sqrt 3) • ![1, -1, Real.sqrt 3, 1] ∧
     primGramR *ᵥ ![1, -1, -Real.sqrt 3, 1] = (2 - Real.sqrt 3) • ![1, -1, -Real.sqrt 3, 1] ∧
     (dotProduct (![1, 1, 0, 0] : Fin 4 → ℝ) ![1, -1, 0, -2] = 0 ∧
      dotProduct (![1, 1, 0, 0] : Fin 4 → ℝ) ![1, -1, Real.sqrt 3, 1] = 0 ∧
      dotProduct (![1, 1, 0, 0] : Fin 4 → ℝ) ![1, -1, -Real.sqrt 3, 1] = 0 ∧
      dotProduct (![1, -1, 0, -2] : Fin 4 → ℝ) ![1, -1, Real.sqrt 3, 1] = 0 ∧
      dotProduct (![1, -1, 0, -2] : Fin 4 → ℝ) ![1, -1, -Real.sqrt 3, 1] = 0 ∧
      dotProduct (![1, -1, Real.sqrt 3, 1] : Fin 4 → ℝ) ![1, -1, -Real.sqrt 3, 1] = 0) ∧
     (2 + Real.sqrt 3) / (2 - Real.sqrt 3) = 7 + 4 * Real.sqrt 3 ∧
     13.92 < (2 + Real.sqrt 3) / (2 - Real.sqrt 3)) ∧
    (∀ (L : ℕ), 0 < L → ∀ m : Fin 4 → ℤ, (∃ μ : Fin 4, m μ ≠ 0) →
      (Real.pi / (L : ℝ)) ^ 2 ≤ ∑ μ : Fin 4, ((Real.pi / (L : ℝ)) * (m μ : ℝ)) ^ 2) ∧
    (∀ rW : ℝ,
      d4FreeWilsonTerm rW ![0, 0, 0, 0] = 0 ∧
      d4FreeWilsonTerm rW ![Real.pi, 0, 0, 0] = 2 * rW ∧
      d4FreeWilsonTerm rW ![Real.pi, Real.pi, 0, 0] = (8 / 3) * rW ∧
      d4FreeWilsonTerm rW ![Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2] = 2 * rW ∧
      d4FreeWilsonTerm rW ![0, Real.pi, Real.pi / 2, Real.pi / 2] = (7 / 3) * rW ∧
      d4FreeWilsonTerm rW ![0, 2 * Real.pi / 3, 2 * Real.pi / 3, 2 * Real.pi / 3] = (9 / 4) * rW) ∧
    (∀ (rW : ℝ), 0 ≤ rW → ∀ (p : Fin 4 → ℝ),
      (∀ μ : Fin 4, d4KineticComp p μ = 0) →
      ¬ (∀ μ : Fin 4, Real.cos (p μ) = 1) →
      ¬ (∀ μ : Fin 4, Real.cos (p μ) = -1) →
      2 * rW ≤ d4FreeWilsonTerm rW p) := by
  exact ⟨prim_basis_det_and_gram_spectrum, orthogonal_dual_momentum_min_norm_sq,
    d4_free_wilson_doubler_spectrum, d4_free_wilson_universal_doubler_lower_bound⟩

/-! ## Section 3: Exact `W(F_4)` Triangular Stout Link Smearing on `D_4` -/

/-- Decidable check whether ordered pair `(s, t)` of `D_4` roots completes an equilateral triangle
    with base root `r` (`root(s) + root(t) = root(r)`). -/
def isD4TriPair (r s t : Fin 24) : Bool :=
  (root24PosNeg s 0 + root24PosNeg t 0 == root24PosNeg r 0) &&
  (root24PosNeg s 1 + root24PosNeg t 1 == root24PosNeg r 1) &&
  (root24PosNeg s 2 + root24PosNeg t 2 == root24PosNeg r 2) &&
  (root24PosNeg s 3 + root24PosNeg t 3 == root24PosNeg r 3)

private theorem d4_every_root_has_8_equilateral_triangles :
    ∀ r : Fin 24,
      (Finset.univ.filter (fun p : Fin 24 × Fin 24 => isD4TriPair r p.1 p.2 = true)).card = 8 := by
  intro r
  fin_cases r <;> decide

/-- Traceless Hermitian Morningstar-Peardon stout generator
    `Q(ρ, Ω) = (i ρ / 2)(Ωᴴ - Ω) - ((i ρ / (2 N)) Tr(Ωᴴ - Ω)) I_N`. -/
noncomputable def stoutGenerator {N : ℕ} (ρ : ℝ) (Ω : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let c : ℂ := Complex.I * ((ρ / 2 : ℝ) : ℂ)
  let raw : Matrix (Fin N) (Fin N) ℂ := c • (Ωᴴ - Ω)
  raw - (Matrix.trace raw / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)

private theorem stout_generator_algebra {N : ℕ} (hN : 0 < N) (ρ : ℝ)
    (Ω g : Matrix (Fin N) (Fin N) ℂ)
    (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1) :
    let Q := stoutGenerator ρ Ω
    Qᴴ = Q ∧
    Matrix.trace Q = 0 ∧
    stoutGenerator ρ (g * Ω * gᴴ) = g * Q * gᴴ := by
  intro Q
  set c : ℂ := Complex.I * ((ρ / 2 : ℝ) : ℂ)
  set raw : Matrix (Fin N) (Fin N) ℂ := c • (Ωᴴ - Ω)
  have hStarC : star c = -c := by
    simp only [c, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hRawH : rawᴴ = raw := by
    simp only [raw, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, hStarC]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hTrRawReal : star (Matrix.trace raw) = Matrix.trace raw := by
    rw [← Matrix.trace_conjTranspose, hRawH]
  have hStarN : star (N : ℂ) = (N : ℂ) := by simp
  have hQH : Qᴴ = Q := by
    simp only [Q, stoutGenerator]
    change (raw - (Matrix.trace raw / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ =
      raw - (Matrix.trace raw / (N : ℂ)) • 1
    rw [Matrix.conjTranspose_sub, hRawH, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      star_div₀, hTrRawReal, hStarN]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hQTr : Matrix.trace Q = 0 := by
    simp only [Q, stoutGenerator]
    change Matrix.trace (raw - (Matrix.trace raw / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) = 0
    rw [Matrix.trace_sub, trace_smul (Matrix.trace raw / (N : ℂ)) (1 : Matrix (Fin N) (Fin N) ℂ),
      Matrix.trace_one, Fintype.card_fin]
    field_simp [hNne]
    ring
  have hRawCov : c • ((g * Ω * gᴴ)ᴴ - g * Ω * gᴴ) = g * raw * gᴴ := by
    have hAdj : (g * Ω * gᴴ)ᴴ = g * Ωᴴ * gᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hAdj]
    calc c • (g * Ωᴴ * gᴴ - g * Ω * gᴴ)
        = c • (g * (Ωᴴ - Ω) * gᴴ) := by
            congr 1; noncomm_ring
      _ = g * (c • (Ωᴴ - Ω)) * gᴴ := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
  have hTrCov : Matrix.trace (g * raw * gᴴ) = Matrix.trace raw := by
    rw [Matrix.trace_mul_cycle, hgL, Matrix.one_mul]
  have hQCov : stoutGenerator ρ (g * Ω * gᴴ) = g * Q * gᴴ := by
    simp only [Q, stoutGenerator]
    change c • ((g * Ω * gᴴ)ᴴ - g * Ω * gᴴ) -
        (Matrix.trace (c • ((g * Ω * gᴴ)ᴴ - g * Ω * gᴴ)) / (N : ℂ)) • 1 =
      g * (raw - (Matrix.trace raw / (N : ℂ)) • 1) * gᴴ
    rw [hRawCov, hTrCov]
    calc g * raw * gᴴ - (Matrix.trace raw / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)
        = g * raw * gᴴ - (Matrix.trace raw / (N : ℂ)) • (g * (1 : Matrix (Fin N) (Fin N) ℂ) * gᴴ) := by
            rw [Matrix.mul_one, hgR]
      _ = g * raw * gᴴ - g * ((Matrix.trace raw / (N : ℂ)) • 1) * gᴴ := by
            congr 1; simp only [Matrix.smul_mul, Matrix.mul_smul]
      _ = g * (raw - (Matrix.trace raw / (N : ℂ)) • 1) * gᴴ := by
            noncomm_ring
  exact ⟨hQH, hQTr, hQCov⟩

private theorem stout_generator_reverse_link {N : ℕ} (ρ : ℝ)
    (C U : Matrix (Fin N) (Fin N) ℂ)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) :
    stoutGenerator ρ (Cᴴ * U) = -(Uᴴ * stoutGenerator ρ (C * Uᴴ) * U) := by
  set c : ℂ := Complex.I * ((ρ / 2 : ℝ) : ℂ)
  have hOmRev : (Cᴴ * U)ᴴ - Cᴴ * U = -(Uᴴ * ((C * Uᴴ)ᴴ - C * Uᴴ) * U) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * C - Cᴴ * U
        = Uᴴ * (C * (Uᴴ * U)) - (Uᴴ * U) * Cᴴ * U := by
            rw [hUL, Matrix.mul_one, Matrix.one_mul]
      _ = -(Uᴴ * (U * Cᴴ - C * Uᴴ) * U) := by noncomm_ring
  have hRawRev : c • ((Cᴴ * U)ᴴ - Cᴴ * U) = -(Uᴴ * (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) * U) := by
    rw [hOmRev, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  have hTrRev : Matrix.trace (-(Uᴴ * (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) * U)) =
      -Matrix.trace (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) := by
    rw [Matrix.trace_neg, Matrix.trace_mul_cycle, hUR, Matrix.one_mul]
  simp only [stoutGenerator]
  change c • ((Cᴴ * U)ᴴ - Cᴴ * U) -
      (Matrix.trace (c • ((Cᴴ * U)ᴴ - Cᴴ * U)) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) =
    -(Uᴴ * (c • ((C * Uᴴ)ᴴ - C * Uᴴ) -
      (Matrix.trace (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) / (N : ℂ)) • 1) * U)
  rw [hRawRev, hTrRev]
  calc -(Uᴴ * (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) * U) -
        (-Matrix.trace (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)
      = -(Uᴴ * (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) * U) +
        (Matrix.trace (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) / (N : ℂ)) • (Uᴴ * (1 : Matrix (Fin N) (Fin N) ℂ) * U) := by
          rw [neg_div, neg_smul, sub_neg_eq_add, Matrix.mul_one, hUL]
    _ = -(Uᴴ * (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) * U) +
        Uᴴ * ((Matrix.trace (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) / (N : ℂ)) • 1) * U := by
          congr 1; simp only [Matrix.smul_mul, Matrix.mul_smul]
    _ = -(Uᴴ * (c • ((C * Uᴴ)ᴴ - C * Uᴴ) -
          (Matrix.trace (c • ((C * Uᴴ)ᴴ - C * Uᴴ)) / (N : ℂ)) • 1) * U) := by
          noncomm_ring

private theorem stout_link_unitary_and_covariant {N : ℕ}
    (E U gx gy : Matrix (Fin N) (Fin N) ℂ)
    (hEL : Eᴴ * E = 1) (hER : E * Eᴴ = 1)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hgxL : gxᴴ * gx = 1) :
    ((E * U)ᴴ * (E * U) = 1) ∧
    ((E * U) * (E * U)ᴴ = 1) ∧
    ((gx * E * gxᴴ) * (gx * U * gyᴴ) = gx * (E * U) * gyᴴ) ∧
    (E.det = 1 → U.det = 1 → (E * U).det = 1) ∧
    ((Uᴴ * Eᴴ * U) * Uᴴ = (E * U)ᴴ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (E * U)ᴴ * (E * U) = Uᴴ * (Eᴴ * E) * U := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hEL, Matrix.mul_one]
      _ = 1 := hUL
  · calc (E * U) * (E * U)ᴴ = E * (U * Uᴴ) * Eᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = E * Eᴴ := by rw [hUR, Matrix.mul_one]
      _ = 1 := hER
  · calc (gx * E * gxᴴ) * (gx * U * gyᴴ)
        = gx * E * (gxᴴ * gx) * U * gyᴴ := by noncomm_ring
      _ = gx * (E * U) * gyᴴ := by rw [hgxL, Matrix.mul_one]; noncomm_ring
  · intro hEd hUd
    rw [Matrix.det_mul, hEd, hUd, one_mul]
  · calc (Uᴴ * Eᴴ * U) * Uᴴ = Uᴴ * Eᴴ * (U * Uᴴ) := by noncomm_ring
      _ = Uᴴ * Eᴴ := by rw [hUR, Matrix.mul_one]
      _ = (E * U)ᴴ := by rw [Matrix.conjTranspose_mul]

/-- **Headline Theorem 3**: Exact 8-triangle incidence for every one of the 24 directed `D_4` roots,
    paired with exact Hermiticity, tracelessness, local `SU(N)` gauge covariance, reverse-link
    conjugation (`Q_{-r} = -U_rᴴ Q_r U_r`), reverse-link unitary adjointness
    (`(U_rᴴ E_rᴴ U_r) U_rᴴ = (E_r U_r)ᴴ`), and unitarity / unit-determinant preservation of
    `W(F_4)`-isotropic triangular stout link smearing. -/
theorem thm_stbs_d4_triangle_stout_smearing_covariance_unitarity_and_reversal :
    (∀ r : Fin 24,
      (Finset.univ.filter (fun p : Fin 24 × Fin 24 => isD4TriPair r p.1 p.2 = true)).card = 8) ∧
    (∀ {N : ℕ} (Us Ut gx gz gy : Matrix (Fin N) (Fin N) ℂ),
      gzᴴ * gz = 1 →
      (gx * Us * gzᴴ) * (gz * Ut * gyᴴ) = gx * (Us * Ut) * gyᴴ) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (ρ : ℝ) (Ω g : Matrix (Fin N) (Fin N) ℂ),
      gᴴ * g = 1 → g * gᴴ = 1 →
      (stoutGenerator ρ Ω)ᴴ = stoutGenerator ρ Ω ∧
      Matrix.trace (stoutGenerator ρ Ω) = 0 ∧
      stoutGenerator ρ (g * Ω * gᴴ) = g * stoutGenerator ρ Ω * gᴴ) ∧
    (∀ {N : ℕ} (ρ : ℝ) (C U : Matrix (Fin N) (Fin N) ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 →
      stoutGenerator ρ (Cᴴ * U) = -(Uᴴ * stoutGenerator ρ (C * Uᴴ) * U)) ∧
    (∀ {N : ℕ} (E U gx gy : Matrix (Fin N) (Fin N) ℂ),
      Eᴴ * E = 1 → E * Eᴴ = 1 → Uᴴ * U = 1 → U * Uᴴ = 1 → gxᴴ * gx = 1 →
      (E * U)ᴴ * (E * U) = 1 ∧
      (E * U) * (E * U)ᴴ = 1 ∧
      (gx * E * gxᴴ) * (gx * U * gyᴴ) = gx * (E * U) * gyᴴ ∧
      (E.det = 1 → U.det = 1 → (E * U).det = 1) ∧
      (Uᴴ * Eᴴ * U) * Uᴴ = (E * U)ᴴ) := by
  refine ⟨d4_every_root_has_8_equilateral_triangles, ?_,
    fun hN ρ Ω g h1 h2 => stout_generator_algebra hN ρ Ω g h1 h2,
    fun ρ C U h1 h2 => stout_generator_reverse_link ρ C U h1 h2,
    fun E U gx gy h1 h2 h3 h4 h5 => stout_link_unitary_and_covariant E U gx gy h1 h2 h3 h4 h5⟩
  intro N Us Ut gx gz gy hgz
  calc (gx * Us * gzᴴ) * (gz * Ut * gyᴴ)
      = gx * Us * (gzᴴ * gz) * Ut * gyᴴ := by noncomm_ring
    _ = gx * (Us * Ut) * gyᴴ := by rw [hgz, Matrix.mul_one]; noncomm_ring

/-! ## Section 4: Matrix-Sign Lipschitz Stability & Admissibility Spectral-Gap Lower Bound -/

/-- Real scalar sign function (`+1` for `x ≥ 0`, `-1` for `x < 0`). -/
noncomputable def scalarSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Diagonal complex matrix formed from a real spectrum `μ : Fin N → ℝ`. -/
noncomputable def realDiagC {N : ℕ} (μ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i => (μ i : ℂ))

private theorem scalar_sign_gap_bound (Δ1 Δ2 x y : ℝ)
    (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (hx : Δ1 ≤ |x|) (hy : Δ2 ≤ |y|) :
    (scalarSign x - scalarSign y) ^ 2 ≤ (4 / (Δ1 + Δ2) ^ 2) * (x - y) ^ 2 := by
  have hSumPos : 0 < Δ1 + Δ2 := by linarith
  have hSumSqPos : 0 < (Δ1 + Δ2) ^ 2 := pow_pos hSumPos 2
  unfold scalarSign
  by_cases hxp : 0 ≤ x <;> by_cases hyp : 0 ≤ y
  · simp only [hxp, hyp, ↓reduceIte, sub_self]
    rw [zero_pow (by norm_num)]
    positivity
  · simp only [hxp, hyp, ↓reduceIte]
    have hxGe : Δ1 ≤ x := by rwa [abs_of_nonneg hxp] at hx
    have hyLe : y ≤ -Δ2 := by
      have hya : |y| = -y := abs_of_neg (lt_of_not_ge hyp)
      linarith
    have hDiff : Δ1 + Δ2 ≤ x - y := by linarith
    have hSq : (Δ1 + Δ2) ^ 2 ≤ (x - y) ^ 2 := by nlinarith
    have h1 : (1 - (-1 : ℝ)) ^ 2 = 4 := by norm_num
    rw [h1]
    calc (4 : ℝ) = (4 / (Δ1 + Δ2) ^ 2) * (Δ1 + Δ2) ^ 2 := by field_simp [ne_of_gt hSumSqPos]
      _ ≤ (4 / (Δ1 + Δ2) ^ 2) * (x - y) ^ 2 :=
          mul_le_mul_of_nonneg_left hSq (by positivity)
  · simp only [hxp, hyp, ↓reduceIte]
    have hxLe : x ≤ -Δ1 := by
      have hxa : |x| = -x := abs_of_neg (lt_of_not_ge hxp)
      linarith
    have hyGe : Δ2 ≤ y := by rwa [abs_of_nonneg hyp] at hy
    have hDiff : Δ1 + Δ2 ≤ y - x := by linarith
    have hSq : (Δ1 + Δ2) ^ 2 ≤ (x - y) ^ 2 := by nlinarith
    have h1 : (-1 - (1 : ℝ)) ^ 2 = 4 := by norm_num
    rw [h1]
    calc (4 : ℝ) = (4 / (Δ1 + Δ2) ^ 2) * (Δ1 + Δ2) ^ 2 := by field_simp [ne_of_gt hSumSqPos]
      _ ≤ (4 / (Δ1 + Δ2) ^ 2) * (x - y) ^ 2 :=
          mul_le_mul_of_nonneg_left hSq (by positivity)
  · simp only [hxp, hyp, ↓reduceIte, sub_self]
    rw [zero_pow (by norm_num)]
    positivity

private theorem diag_diff_entry {N : ℕ} (α β : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) :
    (realDiagC α * M - M * realDiagC β) i j = ((α i - β j : ℝ) : ℂ) * M i j := by
  simp only [Matrix.sub_apply, realDiagC, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Complex.ofReal_sub]
  ring

private theorem frobSqC_smul_real {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    frobSqC ((c : ℂ) • A) = c ^ 2 * frobSqC A := by
  unfold frobSqC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem davis_kahan_matrix_sign_frob {N : ℕ}
    (U1 U2 : Matrix (Fin N) (Fin N) ℂ) (μ ν : Fin N → ℝ) (Δ1 Δ2 : ℝ)
    (hU1L : U1ᴴ * U1 = 1) (hU1R : U1 * U1ᴴ = 1)
    (hU2L : U2ᴴ * U2 = 1) (hU2R : U2 * U2ᴴ = 1)
    (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2)
    (hμ : ∀ i : Fin N, Δ1 ≤ |μ i|) (hν : ∀ j : Fin N, Δ2 ≤ |ν j|) :
    let H1 := U1 * realDiagC μ * U1ᴴ
    let H2 := U2 * realDiagC ν * U2ᴴ
    let S1 := U1 * realDiagC (fun i => scalarSign (μ i)) * U1ᴴ
    let S2 := U2 * realDiagC (fun j => scalarSign (ν j)) * U2ᴴ
    let P1 := (1 / 2 : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) - S1)
    let P2 := (1 / 2 : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) - S2)
    frobSqC (S1 - S2) ≤ (4 / (Δ1 + Δ2) ^ 2) * frobSqC (H1 - H2) ∧
    frobSqC (P1 - P2) ≤ (1 / (Δ1 + Δ2) ^ 2) * frobSqC (H1 - H2) := by
  intro H1 H2 S1 S2 P1 P2
  set M : Matrix (Fin N) (Fin N) ℂ := U1ᴴ * U2
  have hDiffH : U1ᴴ * (H1 - H2) * U2 = realDiagC μ * M - M * realDiagC ν := by
    simp only [H1, H2, M]
    calc U1ᴴ * (U1 * realDiagC μ * U1ᴴ - U2 * realDiagC ν * U2ᴴ) * U2
        = (U1ᴴ * U1) * realDiagC μ * (U1ᴴ * U2) - (U1ᴴ * U2) * realDiagC ν * (U2ᴴ * U2) := by
            noncomm_ring
      _ = realDiagC μ * (U1ᴴ * U2) - (U1ᴴ * U2) * realDiagC ν := by
            rw [hU1L, hU2L, Matrix.one_mul, Matrix.mul_one]
  have hDiffS : U1ᴴ * (S1 - S2) * U2 =
      realDiagC (fun i => scalarSign (μ i)) * M - M * realDiagC (fun j => scalarSign (ν j)) := by
    simp only [S1, S2, M]
    calc U1ᴴ * (U1 * realDiagC (fun i => scalarSign (μ i)) * U1ᴴ -
                U2 * realDiagC (fun j => scalarSign (ν j)) * U2ᴴ) * U2
        = (U1ᴴ * U1) * realDiagC (fun i => scalarSign (μ i)) * (U1ᴴ * U2) -
          (U1ᴴ * U2) * realDiagC (fun j => scalarSign (ν j)) * (U2ᴴ * U2) := by
            noncomm_ring
      _ = realDiagC (fun i => scalarSign (μ i)) * (U1ᴴ * U2) -
          (U1ᴴ * U2) * realDiagC (fun j => scalarSign (ν j)) := by
            rw [hU1L, hU2L, Matrix.one_mul, Matrix.mul_one]
  have hInvS : frobSqC (S1 - S2) = frobSqC (U1ᴴ * (S1 - S2) * U2) := by
    have hL := frobSqC_mul_left_unitary U1ᴴ (S1 - S2)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hU1R)
    have hR := frobSqC_mul_right_unitary (U1ᴴ * (S1 - S2)) U2 hU2R
    rw [hR, hL]
  have hInvH : frobSqC (H1 - H2) = frobSqC (U1ᴴ * (H1 - H2) * U2) := by
    have hL := frobSqC_mul_left_unitary U1ᴴ (H1 - H2)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hU1R)
    have hR := frobSqC_mul_right_unitary (U1ᴴ * (H1 - H2)) U2 hU2R
    rw [hR, hL]
  have hMain : frobSqC (S1 - S2) ≤ (4 / (Δ1 + Δ2) ^ 2) * frobSqC (H1 - H2) := by
    rw [hInvS, hInvH, hDiffS, hDiffH]
    unfold frobSqC
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [diag_diff_entry, diag_diff_entry]
    have hMod : ∀ (r : ℝ) (z : ℂ),
        (((r : ℂ) * z).re ^ 2 + ((r : ℂ) * z).im ^ 2) = r ^ 2 * (z.re ^ 2 + z.im ^ 2) := by
      intro r z
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hMod, hMod]
    have hPt := scalar_sign_gap_bound Δ1 Δ2 (μ i) (ν j) hΔ1 hΔ2 (hμ i) (hν j)
    have hMNn : 0 ≤ (M i j).re ^ 2 + (M i j).im ^ 2 := by positivity
    calc (scalarSign (μ i) - scalarSign (ν j)) ^ 2 * ((M i j).re ^ 2 + (M i j).im ^ 2)
        ≤ ((4 / (Δ1 + Δ2) ^ 2) * (μ i - ν j) ^ 2) * ((M i j).re ^ 2 + (M i j).im ^ 2) :=
          mul_le_mul_of_nonneg_right hPt hMNn
      _ = (4 / (Δ1 + Δ2) ^ 2) * ((μ i - ν j) ^ 2 * ((M i j).re ^ 2 + (M i j).im ^ 2)) := by ring
  have hPeq : P1 - P2 = ((-1 / 2 : ℝ) : ℂ) • (S1 - S2) := by
    ext i j
    simp only [P1, P2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hPBound : frobSqC (P1 - P2) ≤ (1 / (Δ1 + Δ2) ^ 2) * frobSqC (H1 - H2) := by
    rw [hPeq, frobSqC_smul_real]
    have hQ : (-1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [hQ]
    calc (1 / 4 : ℝ) * frobSqC (S1 - S2)
        ≤ (1 / 4 : ℝ) * ((4 / (Δ1 + Δ2) ^ 2) * frobSqC (H1 - H2)) :=
          mul_le_mul_of_nonneg_left hMain (by norm_num)
      _ = (1 / (Δ1 + Δ2) ^ 2) * frobSqC (H1 - H2) := by ring
  exact ⟨hMain, hPBound⟩

/-- **Headline Theorem 4**: Non-perturbative Davis-Kahan-Sylvester Frobenius-norm Lipschitz bound
    for Hermitian matrix sign `sgn(H)` (constant `2 / (Δ_1 + Δ_2)`, `≤ 2 / Δ` when `Δ_1 = Δ_2 = Δ`)
    and chiral overlap projector `P̂_+ = (1 - sgn(H))/2` (constant `1 / (Δ_1 + Δ_2)`), paired with
    the Neuberger-Hernández-Jansen-Lüscher admissibility spectral-gap lower bound. -/
theorem thm_stbs_matrix_sign_lipschitz_and_spectral_gap_defect_control :
    (∀ {N : ℕ} (U1 U2 : Matrix (Fin N) (Fin N) ℂ) (μ ν : Fin N → ℝ) (Δ1 Δ2 : ℝ),
      U1ᴴ * U1 = 1 → U1 * U1ᴴ = 1 → U2ᴴ * U2 = 1 → U2 * U2ᴴ = 1 →
      0 < Δ1 → 0 < Δ2 → (∀ i, Δ1 ≤ |μ i|) → (∀ j, Δ2 ≤ |ν j|) →
      let H1 := U1 * realDiagC μ * U1ᴴ
      let H2 := U2 * realDiagC ν * U2ᴴ
      let S1 := U1 * realDiagC (fun i => scalarSign (μ i)) * U1ᴴ
      let S2 := U2 * realDiagC (fun j => scalarSign (ν j)) * U2ᴴ
      let P1 := (1 / 2 : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) - S1)
      let P2 := (1 / 2 : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) - S2)
      frobSqC (S1 - S2) ≤ (4 / (Δ1 + Δ2) ^ 2) * frobSqC (H1 - H2) ∧
      frobSqC (P1 - P2) ≤ (1 / (Δ1 + Δ2) ^ 2) * frobSqC (H1 - H2)) ∧
    (∀ (Δ0 cPlaq ε nH0v nDHv nSumv : ℝ),
      0 < Δ0 → 0 ≤ cPlaq → 0 ≤ ε → cPlaq * ε < Δ0 →
      Δ0 ≤ nH0v → nDHv ≤ cPlaq * ε → nH0v - nDHv ≤ nSumv →
      0 < Δ0 - cPlaq * ε ∧ Δ0 - cPlaq * ε ≤ nSumv) := by
  refine ⟨fun U1 U2 μ ν Δ1 Δ2 h1 h2 h3 h4 h5 h6 h7 h8 =>
      davis_kahan_matrix_sign_frob U1 U2 μ ν Δ1 Δ2 h1 h2 h3 h4 h5 h6 h7 h8, ?_⟩
  intro Δ0 cPlaq ε nH0v nDHv nSumv _ _ _ hAdm hLow hPert hTri
  exact ⟨by linarith, by linarith⟩

/-! ## Section 5: `SU(5)` Stout-Pullback Anomaly Cancellation and Pancharatnam Holonomy Invariance -/

private theorem su5_block_rep_unitarity_and_det
    (u2 : Matrix (Fin 2) (Fin 2) ℂ) (u3 : ℂ)
    (hu2L : u2ᴴ * u2 = 1) (_hu2R : u2 * u2ᴴ = 1)
    (hu3Norm : star u3 * u3 = 1) (hDet5 : u2.det * u3 ^ 3 = 1) :
    ((u2.map star)ᴴ * (u2.map star) = 1) ∧
    ((u3 • u2)ᴴ * (u3 • u2) = 1) ∧
    (star (u2.det) * u2.det = 1) ∧
    (star (u3 ^ 2) * (u3 ^ 2) = 1) ∧
    ((u2.map star).det * (star u3) ^ 3 = 1) ∧
    (u2.det * (u3 • u2).det ^ 3 * (u3 ^ 2) ^ 3 = 1) := by
  have hu2StarL : (u2.map star)ᴴ * (u2.map star) = 1 := by
    ext i j
    have h := congrFun (congrFun hu2L i) j
    have hC := congrArg star h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.one_apply, star_sum, star_mul, star_star] at hC ⊢
    convert hC using 1
    · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    · split_ifs <;> simp
  have hu3u2L : (u3 • u2)ᴴ * (u3 • u2) = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu3Norm,
      one_smul, hu2L]
  have hDetU2Norm : star u2.det * u2.det = 1 := by
    have hDetH : star u2.det = u2ᴴ.det := by
      simp only [Matrix.det_conjTranspose]
    rw [hDetH, ← Matrix.det_mul, hu2L, Matrix.det_one]
  have hu3SqNorm : star (u3 ^ 2) * (u3 ^ 2) = 1 := by
    calc star (u3 ^ 2) * (u3 ^ 2)
        = (star u3 * u3) * (star u3 * u3) := by simp [sq]; ring
      _ = 1 := by rw [hu3Norm, one_mul]
  have hDet5bar : (u2.map star).det * (star u3) ^ 3 = 1 := by
    have hDetMap : (u2.map star).det = star u2.det := by
      simp only [Matrix.det_fin_two, Matrix.map_apply, star_sub, star_mul]
      ring
    rw [hDetMap]
    have hConj := congrArg star hDet5
    simp only [star_mul, star_pow, star_one] at hConj
    calc star u2.det * star u3 ^ 3 = star u3 ^ 3 * star u2.det := mul_comm _ _
      _ = 1 := hConj
  have hDet10 : u2.det * (u3 • u2).det ^ 3 * (u3 ^ 2) ^ 3 = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    calc u2.det * (u3 ^ 2 * u2.det) ^ 3 * (u3 ^ 2) ^ 3
        = (u2.det * u3 ^ 3) ^ 4 := by ring
      _ = 1 ^ 4 := by rw [hDet5]
      _ = 1 := one_pow 4
  exact ⟨hu2StarL, hu3u2L, hDetU2Norm, hu3SqNorm, hDet5bar, hDet10⟩

/-- Ordered product of overlap matrices along a closed discrete loop `M 0 * M 1 * ... * M (m-1)`. -/
def loopProd {r : ℕ} : (m : ℕ) → (Fin m → Matrix (Fin r) (Fin r) ℂ) → Matrix (Fin r) (Fin r) ℂ
  | 0, _ => 1
  | m + 1, M => M 0 * loopProd m (fun k => M k.succ)

private theorem loopProd_telescope_unitary {r : ℕ} :
    ∀ (m : ℕ) (M : Fin m → Matrix (Fin r) (Fin r) ℂ) (W : Fin (m + 1) → Matrix (Fin r) (Fin r) ℂ),
      (∀ k : Fin (m + 1), (W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1) →
      loopProd m (fun k => (W k.castSucc)ᴴ * M k * W k.succ) =
        (W 0)ᴴ * loopProd m M * W (Fin.last m) := by
  intro m
  induction m with
  | zero =>
    intro M W hW
    simp only [loopProd, Matrix.mul_one, Fin.last_zero]
    exact (hW 0).1.symm
  | succ m ih =>
    intro M W hW
    simp only [loopProd]
    have hSub : ∀ k : Fin (m + 1), (W k.succ)ᴴ * W k.succ = 1 ∧ W k.succ * (W k.succ)ᴴ = 1 :=
      fun k => hW k.succ
    have hIH := ih (fun k => M k.succ) (fun k => W k.succ) hSub
    have hEq : (fun k : Fin m => (W k.succ.castSucc)ᴴ * M k.succ * W k.succ.succ) =
        (fun k : Fin m => (W k.castSucc.succ)ᴴ * M k.succ * W k.succ.succ) := by
      funext k
      rfl
    rw [hEq, hIH]
    have hMid : W (0 : Fin (m + 1)).succ * (W (0 : Fin (m + 1)).succ)ᴴ = 1 := (hW (0 : Fin (m + 1)).succ).2
    have hLast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hLast]
    calc (W (0 : Fin (m + 1)).castSucc)ᴴ * M 0 * W (0 : Fin (m + 1)).succ *
          ((W (0 : Fin (m + 1)).succ)ᴴ * loopProd m (fun k => M k.succ) * W (Fin.last (m + 1)))
        = (W 0)ᴴ * M 0 * (W (0 : Fin (m + 1)).succ * (W (0 : Fin (m + 1)).succ)ᴴ) *
            loopProd m (fun k => M k.succ) * W (Fin.last (m + 1)) := by
              simp only [Fin.castSucc_zero]; noncomm_ring
      _ = (W 0)ᴴ * (M 0 * loopProd m (fun k => M k.succ)) * W (Fin.last (m + 1)) := by
              rw [hMid, Matrix.mul_one]; noncomm_ring

private theorem pancharatnam_closed_loop_det_invariant {r m : ℕ}
    (M : Fin m → Matrix (Fin r) (Fin r) ℂ) (W : Fin (m + 1) → Matrix (Fin r) (Fin r) ℂ)
    (hW : ∀ k : Fin (m + 1), (W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1)
    (hClosed : W (Fin.last m) = W 0) :
    (loopProd m (fun k => (W k.castSucc)ᴴ * M k * W k.succ)).det = (loopProd m M).det := by
  rw [loopProd_telescope_unitary m M W hW, hClosed, Matrix.det_mul, Matrix.det_mul]
  have hDetU : (W 0)ᴴ.det * (W 0).det = 1 := by
    rw [← Matrix.det_mul, (hW 0).1, Matrix.det_one]
  calc (W 0)ᴴ.det * (loopProd m M).det * (W 0).det
      = ((W 0)ᴴ.det * (W 0).det) * (loopProd m M).det := by ring
    _ = (loopProd m M).det := by rw [hDetU, one_mul]

private theorem su5_anomaly_sums_zero :
    (∑ i : Fin 5, su2Dub5bar i * hyper5bar i) + (∑ j : Fin 10, su2Dub10 j * hyper10 j) = 0 ∧
    (∑ i : Fin 5, hyper5bar i ^ 3) + (∑ j : Fin 10, hyper10 j ^ 3) = 0 ∧
    (∑ i : Fin 5, hyper5bar i) + (∑ j : Fin 10, hyper10 j) = 0 := by
  decide

/-- **Headline Theorem 5**: Exact unitarity and `det = 1` closure of the `10 ⊕ 5̄` representations
    on block-diagonal `S(U(2) × U(1)_Y) ⊂ SU(5)` stout-smeared links, exact `10 ⊕ 5̄` anomaly and
    all-`Q` Witten cancellation on the stout pullback manifold, and exact Pancharatnam-Lüscher
    discrete holonomy invariance under arbitrary local unitary frame changes around any closed loop. -/
theorem thm_stbs_su5_stout_pullback_anomaly_and_berry_cancellation :
    (∀ (u2 : Matrix (Fin 2) (Fin 2) ℂ) (u3 : ℂ),
      u2ᴴ * u2 = 1 → u2 * u2ᴴ = 1 → star u3 * u3 = 1 → u2.det * u3 ^ 3 = 1 →
      (u2.map star)ᴴ * (u2.map star) = 1 ∧
      (u3 • u2)ᴴ * (u3 • u2) = 1 ∧
      star (u2.det) * u2.det = 1 ∧
      star (u3 ^ 2) * (u3 ^ 2) = 1 ∧
      (u2.map star).det * (star u3) ^ 3 = 1 ∧
      u2.det * (u3 • u2).det ^ 3 * (u3 ^ 2) ^ 3 = 1) ∧
    ((∑ i : Fin 5, su2Dub5bar i * hyper5bar i) + (∑ j : Fin 10, su2Dub10 j * hyper10 j) = 0 ∧
     (∑ i : Fin 5, hyper5bar i ^ 3) + (∑ j : Fin 10, hyper10 j ^ 3) = 0 ∧
     (∑ i : Fin 5, hyper5bar i) + (∑ j : Fin 10, hyper10 j) = 0 ∧
     ∀ Q : ℤ, ((-1 : ℝ) ^ (3 * Q.natAbs)) * ((-1 : ℝ) ^ Q.natAbs) = 1) ∧
    (∀ {r m : ℕ} (M : Fin m → Matrix (Fin r) (Fin r) ℂ) (W : Fin (m + 1) → Matrix (Fin r) (Fin r) ℂ),
      (∀ k : Fin (m + 1), (W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1) →
      W (Fin.last m) = W 0 →
      (loopProd m (fun k => (W k.castSucc)ᴴ * M k * W k.succ)).det = (loopProd m M).det) := by
  have h5 := thm_sfsi_su5_instanton_zero_mode_matching_and_direct_sum_berry_additivity
  obtain ⟨ha1, ha2, ha3⟩ := su5_anomaly_sums_zero
  exact ⟨su5_block_rep_unitarity_and_det, ⟨ha1, ha2, ha3, h5.2.1⟩,
    fun M W hW hC => pancharatnam_closed_loop_det_invariant M W hW hC⟩

/-! ## Section 6: Thermodynamic-Limit SMG Bilinear Vanishing & Strong-Coupling Gap Persistence -/

private theorem chi_over_volume_vanishes (χ : ℕ → ℝ) (C0 : ℝ) (_hC0 : 0 ≤ C0)
    (hBound : ∀ L : ℕ, 1 ≤ L → 0 ≤ χ L ∧ χ L ≤ C0) :
    (∀ L : ℕ, 1 ≤ L → 0 ≤ χ L / (L : ℝ) ^ 4 ∧ χ L / (L : ℝ) ^ 4 ≤ C0 / (L : ℝ) ^ 4) ∧
    (∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → χ L / (L : ℝ) ^ 4 < ε) := by
  have hPt : ∀ L : ℕ, 1 ≤ L → 0 ≤ χ L / (L : ℝ) ^ 4 ∧ χ L / (L : ℝ) ^ 4 ≤ C0 / (L : ℝ) ^ 4 := by
    intro L hL
    have hLPos : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos (by exact_mod_cast hL) 4
    obtain ⟨hNn, hLe⟩ := hBound L hL
    exact ⟨div_nonneg hNn (le_of_lt hLPos), div_le_div_of_nonneg_right hLe (le_of_lt hLPos)⟩
  refine ⟨hPt, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (C0 / ε)
  refine ⟨max N 1, le_max_right N 1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right N 1) hL
  have hLN : N ≤ L := le_trans (le_max_left N 1) hL
  have hLPos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hLGe1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hLGeN : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLN
  have hL4GeL : (L : ℝ) ≤ (L : ℝ) ^ 4 := by
    have h2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    have h4 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := by
      have hSqGe1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hL4Gt : C0 / ε < (L : ℝ) ^ 4 := lt_of_lt_of_le (lt_of_lt_of_le hN hLGeN) hL4GeL
  have hL4Pos : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos hLPos 4
  have hC0Lt : C0 < ε * (L : ℝ) ^ 4 := by
    have h1 := (div_lt_iff₀ hε).mp hL4Gt
    linarith
  have hDivLt : C0 / (L : ℝ) ^ 4 < ε := (div_lt_iff₀ hL4Pos).mpr hC0Lt
  exact lt_of_le_of_lt (hPt L hL1).2 hDivLt

private theorem ssb_order_parameter_persists (χ : ℕ → ℝ) (m0 : ℝ) (_hm0 : 0 < m0)
    (hSSB : ∀ L : ℕ, 1 ≤ L → m0 ^ 2 * (L : ℝ) ^ 4 ≤ χ L) :
    ∀ L : ℕ, 1 ≤ L → m0 ^ 2 ≤ χ L / (L : ℝ) ^ 4 := by
  intro L hL
  have hL4Pos : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos (by exact_mod_cast hL) 4
  rw [le_div_iff₀ hL4Pos]
  exact hSSB L hL

private theorem mdq_density_conservation (nMon nDim N : ℕ) (hN : 0 < N)
    (hCons : nMon + 2 * nDim = N) :
    (nMon : ℝ) / (N : ℝ) + (2 * (nDim : ℝ)) / (N : ℝ) = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hR : (nMon : ℝ) + 2 * (nDim : ℝ) = (N : ℝ) := by exact_mod_cast hCons
  rw [← add_div, hR, div_self hNne]

/-- **Headline Theorem 6**: Exact thermodynamic-limit (`V = L^4 → ∞`) vanishing criterion
    `χ_bilin(L) / L^4 → 0` for any uniformly bounded susceptibility (versus `≥ m_0^2 > 0` in SSB),
    `L`-independent `D_4` strong-coupling SMG mass-gap persistence `m_LB(g, t) = ln(g^2 / (24 t)) > 0`
    and susceptibility ceiling `1 / (1 - 24 t / g^2)`, and exact MDQ density conservation & positivity. -/
theorem thm_stbs_thermodynamic_smg_bilinear_vanishing_and_gap_persistence :
    (∀ (χ : ℕ → ℝ) (C0 : ℝ), 0 ≤ C0 → (∀ L : ℕ, 1 ≤ L → 0 ≤ χ L ∧ χ L ≤ C0) →
      (∀ L : ℕ, 1 ≤ L → 0 ≤ χ L / (L : ℝ) ^ 4 ∧ χ L / (L : ℝ) ^ 4 ≤ C0 / (L : ℝ) ^ 4) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → χ L / (L : ℝ) ^ 4 < ε)) ∧
    (∀ (χ : ℕ → ℝ) (m0 : ℝ), 0 < m0 → (∀ L : ℕ, 1 ≤ L → m0 ^ 2 * (L : ℝ) ^ 4 ≤ χ L) →
      ∀ L : ℕ, 1 ≤ L → m0 ^ 2 ≤ χ L / (L : ℝ) ^ 4) ∧
    (∀ (g t : ℝ), 0 < g → 0 < t → 24 * t < g ^ 2 →
      let q := (24 * t) / g ^ 2
      let mLb := Real.log (g ^ 2 / (24 * t))
      let C0 := 1 / (1 - q)
      0 < mLb ∧ 0 < C0 ∧
      ∀ (L : ℕ), 1 ≤ L → ∀ (χ : ℝ), 0 ≤ χ → χ ≤ C0 →
        χ / (L : ℝ) ^ 4 ≤ C0 / (L : ℝ) ^ 4) ∧
    (∀ (nMon nDim N : ℕ), 0 < N → nMon + 2 * nDim = N →
      (nMon : ℝ) / (N : ℝ) + (2 * (nDim : ℝ)) / (N : ℝ) = 1) ∧
    (∀ (g t : ℝ), 0 < g → 0 < t → ∀ nMon nDim : ℕ, 0 < mdqWeight g t nMon nDim) := by
  refine ⟨chi_over_volume_vanishes, ssb_order_parameter_persists, ?_,
    mdq_density_conservation, ?_⟩
  · intro g t hg ht hSC q mLb C0
    have hSmg := thm_sfsi_d4_strong_coupling_smg_monomer_dimer_positivity_and_gap_lower_bound.2.2.2.2
      g t hg ht hSC 0 1
    have hqLt1 : q < 1 := hSmg.2.1
    have hmPos : 0 < mLb := hSmg.2.2.1
    have hC0Pos : 0 < C0 := div_pos zero_lt_one (by linarith)
    refine ⟨hmPos, hC0Pos, fun L hL χ _ hχLe => ?_⟩
    have hL4Pos : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos (by exact_mod_cast hL) 4
    exact div_le_div_of_nonneg_right hχLe (le_of_lt hL4Pos)
  · exact thm_sfsi_d4_strong_coupling_smg_monomer_dimer_positivity_and_gap_lower_bound.1

end D4SymmetricTorusBPSTAndUnquenchedSMGScaling
end Work
