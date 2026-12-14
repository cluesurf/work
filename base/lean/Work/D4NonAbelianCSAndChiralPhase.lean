module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.LinearAlgebra
public import Work.Base.Spin10
public import Work.ReggeDec24Cell

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Abelian Chern-Simons Transgression, Simplicial Topological Charge, Overlap Chiral Phase Stability, and `Spin(7)` Mirror-Gapping Invariants on `D_4`

Scope: Six constructive algebraic, differential-topological, spectral, and symmetry theorems
extending `Work.D4HurwitzSimplicialRefinement`, `Work.ChiralSU5D4AuditAndObstructions`, and
`Work.ChiralSU5D4DynamicalAudit`:
(1) Exact non-Abelian Bianchi identity `dF + A ∧ F - F ∧ A = 0` and exact Chern-Simons
    transgression `Tr(d(A ∧ dA + (2/3) A^3)) = Tr(F ∧ F)` (and equivalent `A ∧ F - (1/3) A^3`
    form) in any graded-cyclic differential graded associative algebra over a field of
    characteristic zero, deriving the exact `(3 c - 2) Tr(dA ∧ A^2)` defect law and exhibiting an
    explicit `SU(2)` Pauli-matrix 4-form counterexample proving cubic-term necessity
    (`Tr(A ∧ A ∧ dA)_{0123} = -1/2 ≠ 0`);
(2) Exact noncommutative Alexander-Whitney cup-product identities on the oriented 4-simplex `Δ^4`
    for arbitrary `Matrix (Fin n) (Fin n) ℂ`-valued 1-cochains `A`:
    `δ_3(A ⌣ δ_1 A) = (δ_1 A) ⌣ (δ_1 A)`, exact cubic coboundary expansion for `δ_3(A ⌣ A ⌣ A)`,
    closed-form transgression residual `δ_3(A ⌣ δ_1 A + (2/3) A ⌣ A ⌣ A) - F_disc ⌣ F_disc`,
    exact `S_5`-antisymmetrized leading-order cancellation `-(1/3) + (2/3) - (1/3) = 0`, and an
    explicit `SU(2)` Pauli 1-cochain witness showing nonvanishing un-symmetrized AW cup defect;
(3) Exact `SU(2) ≅ S^3` quaternion-to-matrix realization (`Uᴴ U = 1`, `det U = 1`,
    `Re Tr U = 2 q_0`, `‖U - I‖_F^2 = 4(1 - q_0)`), strict geodesic-midpoint uniqueness below the
    antipodal cut `p · q > -1`, uniform spherical-tetrahedron denominator lower bound
    `‖∑ t_i q_i‖^2 ≥ 1 - (3/4) ε > 0` across `Δ^3` for `ε < 4/3`, exact left-`SU(2)` `SO(4)`
    volume invariance `det(L_g Q) = ‖g‖^4 det(Q)`, Čech cocycle identity `v_{αβ} v_{βγ} v_{γα} = 1`,
    local constancy of integer topological degree, and an explicit rough-orbit antipodal cut-locus
    witness (`U_△ = -I`) where uniqueness breaks;
(4) Exact overlap chiral projector identities `P (∂_μ P) P = 0` and `(1 - P)(∂_μ P)(1 - P) = 0`,
    antisymmetry, reality, unitary gauge invariance, and pure-gauge variation
    `i Tr(P [[X_μ, P], [X_ν, P]]) = -i Tr(P [X_μ, X_ν])` of the Lüscher measure-current Berry
    curvature `Ω_{μν} = i Tr(P [∂_μ P, ∂_ν P])`, paired with the full non-Abelian `SU(n)`
    antisymmetric-tensor cubic anomaly identity `Tr_{Λ^2}(ρ(X){ρ(Y), ρ(Z)}) = (n - 4) Tr_n(X{Y, Z})`
    for arbitrary noncommuting traceless matrices (`n = 5` gives exact `10 ⊕ 5̄` cancellation vs
    noncommuting anomalous `10`-only / `5̄`-only controls and single-`SU(2)` Witten odd parity);
(5) Exact finite-dimensional Davis-Kahan / Kato-resolvent spectral-projector continuity bound
    `‖P_+(H_1) - P_+(H_0)‖_F^2 ≤ (1 / (4 Δ^2)) ‖H_1 - H_0‖_F^2` for gapped Hermitian matrices
    (`|λ_i|, |μ_j| ≥ Δ > 0`), overlap-basis non-vanishing for `‖H_1 - H_0‖_F < 2 Δ`, and an
    explicit 2-level spectral-flow zero-crossing witness `H(t) = diag(1 - 2t, 2t - 1)` yielding
    an orthogonal projector flip (`‖P_+(1) - P_+(0)‖_F^2 = 2`) and discontinuous `±π` sign jump;
(6) Exact `Spin(7)` Cayley 4-form `14`-block affine-plane structure on `𝔽_2^3` (`[8, 4, 4]`
    Hamming weight-4 codewords), exact `ℤ_2^3` sign-flip invariance of all `14` quartic terms,
    symmetry-forced vanishing of all `28` Majorana bilinear condensates (`⟨χ_a χ_b⟩ = 0` vs
    symmetry-breaking mass control), exact `16`-state stabilizer spectrum (`E_0 = -14 g` unique,
    `E_1 = 0` (`8×`), `E_2 = +2 g` (`7×`), gap `14 g > 0`), and a non-tautological Continuum
    Scope Boundary Theorem separating finite-volume SMG mirror-gapping and gapped-orbit `D_4`
    phase locality from infinite-volume continuum 3+1D chiral gauge theory existence.

Does not prove: Existence of infinite-volume continuum non-perturbative 3+1D chiral gauge theory,
non-perturbative mirror-fermion decoupling across all couplings in the thermodynamic limit, or
elimination of finite-curvature admissibility on arbitrarily rough `Q ≠ 0` gauge orbits (all
remain candidly open).

Six public headline theorems:
1. `Work.D4NonAbelianCSAndChiralPhase.thm_dncp_nonabelian_cs_transgression_and_cubic_necessity`
2. `Work.D4NonAbelianCSAndChiralPhase.thm_dncp_simplicial_noncommutative_aw_cup_defect`
3. `Work.D4NonAbelianCSAndChiralPhase.thm_dncp_su2_geodesic_cocycle_and_cut_locus_obstruction`
4. `Work.D4NonAbelianCSAndChiralPhase.thm_dncp_overlap_projector_berry_curvature_and_su5_anomalies`
5. `Work.D4NonAbelianCSAndChiralPhase.thm_dncp_spectral_gap_projector_continuity_and_flow_jump`
6. `Work.D4NonAbelianCSAndChiralPhase.thm_dncp_spin7_smg_symmetry_protection_and_continuum_scope_boundary`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4NonAbelianCSAndChiralPhase

open scoped Matrix
open Work.Base.LA
open Work.ReggeDec24Cell

/-! ## Section 1: Non-Abelian Chern-Simons Transgression & Cubic-Term Necessity -/

/-- Minimal graded-cyclic differential graded associative algebra (degrees `1..4`) over a
    commutative ring `R` with scalar trace `tr : Ω4 → R`. Captures matrix-valued differential
    forms `Λ^*(M) ⊗ M_n(ℂ)` without restricting to commutative coefficients. -/
structure CyclicDGA (R : Type*) [CommRing R] where
  Ω1 : Type*
  Ω2 : Type*
  Ω3 : Type*
  Ω4 : Type*
  [add1 : AddCommGroup Ω1]
  [add2 : AddCommGroup Ω2]
  [add3 : AddCommGroup Ω3]
  [add4 : AddCommGroup Ω4]
  [mod1 : Module R Ω1]
  [mod2 : Module R Ω2]
  [mod3 : Module R Ω3]
  [mod4 : Module R Ω4]
  w11 : Ω1 → Ω1 → Ω2
  w12 : Ω1 → Ω2 → Ω3
  w21 : Ω2 → Ω1 → Ω3
  w13 : Ω1 → Ω3 → Ω4
  w31 : Ω3 → Ω1 → Ω4
  w22 : Ω2 → Ω2 → Ω4
  d1 : Ω1 → Ω2
  d2 : Ω2 → Ω3
  d3 : Ω3 → Ω4
  tr : Ω4 → R
  w12_add_right : ∀ a x y, w12 a (x + y) = w12 a x + w12 a y
  w21_add_left : ∀ x y a, w21 (x + y) a = w21 x a + w21 y a
  w13_sub_right : ∀ a x y, w13 a (x - y) = w13 a x - w13 a y
  w22_add_left : ∀ x y z, w22 (x + y) z = w22 x z + w22 y z
  w22_add_right : ∀ x y z, w22 x (y + z) = w22 x y + w22 x z
  d2_add : ∀ x y, d2 (x + y) = d2 x + d2 y
  d3_add : ∀ x y, d3 (x + y) = d3 x + d3 y
  d3_smul : ∀ (c : R) x, d3 (c • x) = c • d3 x
  tr_add : ∀ x y, tr (x + y) = tr x + tr y
  tr_neg : ∀ x, tr (-x) = -tr x
  tr_smul : ∀ (c : R) x, tr (c • x) = c * tr x
  assoc_111 : ∀ a b c, w12 a (w11 b c) = w21 (w11 a b) c
  assoc_121 : ∀ a b c, w13 a (w21 b c) = w31 (w12 a b) c
  assoc_211 : ∀ x a b, w22 x (w11 a b) = w31 (w21 x a) b
  assoc_112 : ∀ a b x, w22 (w11 a b) x = w13 a (w12 b x)
  d2_d1 : ∀ a, d2 (d1 a) = 0
  d3_d2 : ∀ x, d3 (d2 x) = 0
  d2_w11 : ∀ a b, d2 (w11 a b) = w21 (d1 a) b - w12 a (d1 b)
  d3_w12 : ∀ a x, d3 (w12 a x) = w22 (d1 a) x - w13 a (d2 x)
  d3_w21 : ∀ x a, d3 (w21 x a) = w31 (d2 x) a + w22 x (d1 a)
  tr_cyc_13 : ∀ a ω, tr (w13 a ω) = -tr (w31 ω a)
  tr_cyc_22 : ∀ x y, tr (w22 x y) = tr (w22 y x)

attribute [instance] CyclicDGA.add1 CyclicDGA.add2 CyclicDGA.add3 CyclicDGA.add4
  CyclicDGA.mod1 CyclicDGA.mod2 CyclicDGA.mod3 CyclicDGA.mod4

/-- Non-Abelian curvature `F(A) = dA + A ∧ A` in a `CyclicDGA`. -/
def dgaCurvature {R : Type*} [CommRing R] (D : CyclicDGA R) (A : D.Ω1) : D.Ω2 :=
  D.d1 A + D.w11 A A

/-- Cubic connection form `A^3 = A ∧ (A ∧ A)` in a `CyclicDGA`. -/
def dgaCube {R : Type*} [CommRing R] (D : CyclicDGA R) (A : D.Ω1) : D.Ω3 :=
  D.w12 A (D.w11 A A)

/-- Parameterized Chern-Simons 3-form `CS_c(A) = A ∧ dA + c A^3` (`c = 2/3` is exact). -/
def dgaCSParam {R : Type*} [CommRing R] (D : CyclicDGA R) (c : R) (A : D.Ω1) : D.Ω3 :=
  D.w12 A (D.d1 A) + c • dgaCube D A

/-- Alternate Chern-Simons 3-form `CS'_b(A) = A ∧ F + b A^3` (`b = -1/3` is exact). -/
def dgaCSCurvParam {R : Type*} [CommRing R] (D : CyclicDGA R) (b : R) (A : D.Ω1) : D.Ω3 :=
  D.w12 A (dgaCurvature D A) + b • dgaCube D A

private theorem tr_sub_dga {R : Type*} [CommRing R] (D : CyclicDGA R) (x y : D.Ω4) :
    D.tr (x - y) = D.tr x - D.tr y := by
  rw [sub_eq_add_neg, D.tr_add, D.tr_neg, ← sub_eq_add_neg]

private theorem tr_zero_dga {R : Type*} [CommRing R] (D : CyclicDGA R) : D.tr 0 = 0 := by
  have h := tr_sub_dga D 0 0
  simp only [sub_self] at h
  exact h

private theorem dga_bianchi {R : Type*} [CommRing R] (D : CyclicDGA R) (A : D.Ω1) :
    D.d2 (dgaCurvature D A) + D.w12 A (dgaCurvature D A) - D.w21 (dgaCurvature D A) A = 0 := by
  unfold dgaCurvature
  rw [D.d2_add, D.d2_d1, zero_add, D.d2_w11, D.w12_add_right, D.w21_add_left, D.assoc_111]
  abel

private theorem dga_tr_A4_zero {R : Type*} [Field R] [CharZero R]
    (D : CyclicDGA R) (A : D.Ω1) :
    D.tr (D.w22 (D.w11 A A) (D.w11 A A)) = 0 := by
  have h1 : D.w22 (D.w11 A A) (D.w11 A A) = D.w13 A (D.w12 A (D.w11 A A)) :=
    D.assoc_112 A A (D.w11 A A)
  have h2 : D.w22 (D.w11 A A) (D.w11 A A) = D.w31 (D.w21 (D.w11 A A) A) A :=
    D.assoc_211 (D.w11 A A) A A
  have hCyc : D.tr (D.w22 (D.w11 A A) (D.w11 A A)) = -D.tr (D.w22 (D.w11 A A) (D.w11 A A)) := by
    calc D.tr (D.w22 (D.w11 A A) (D.w11 A A))
        = D.tr (D.w13 A (D.w12 A (D.w11 A A))) := congrArg D.tr h1
      _ = -D.tr (D.w31 (D.w12 A (D.w11 A A)) A) := D.tr_cyc_13 A _
      _ = -D.tr (D.w31 (D.w21 (D.w11 A A) A) A) := by rw [D.assoc_111]
      _ = -D.tr (D.w22 (D.w11 A A) (D.w11 A A)) := congrArg (fun z => -D.tr z) h2.symm
  have h2z : (2 : R) * D.tr (D.w22 (D.w11 A A) (D.w11 A A)) = 0 := by
    have : D.tr (D.w22 (D.w11 A A) (D.w11 A A)) + D.tr (D.w22 (D.w11 A A) (D.w11 A A)) = 0 := by
      rw [← sub_neg_eq_add, ← hCyc, sub_self]
    simpa [two_mul] using this
  have h2ne : (2 : R) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp h2z).resolve_left h2ne

private theorem dga_tr_d_cube {R : Type*} [CommRing R] (D : CyclicDGA R) (A : D.Ω1) :
    D.tr (D.d3 (dgaCube D A)) = 3 * D.tr (D.w22 (D.d1 A) (D.w11 A A)) := by
  unfold dgaCube
  rw [D.d3_w12, D.d2_w11, D.w13_sub_right, tr_sub_dga, tr_sub_dga]
  have hTerm1 : D.tr (D.w13 A (D.w21 (D.d1 A) A)) = -D.tr (D.w22 (D.d1 A) (D.w11 A A)) := by
    calc D.tr (D.w13 A (D.w21 (D.d1 A) A))
        = -D.tr (D.w31 (D.w21 (D.d1 A) A) A) := D.tr_cyc_13 A _
      _ = -D.tr (D.w22 (D.d1 A) (D.w11 A A)) := by rw [D.assoc_211]
  have hTerm2 : D.tr (D.w13 A (D.w12 A (D.d1 A))) = D.tr (D.w22 (D.d1 A) (D.w11 A A)) := by
    rw [← D.assoc_112, D.tr_cyc_22]
  rw [hTerm1, hTerm2]
  ring

private theorem dga_tr_d_AdA {R : Type*} [CommRing R] (D : CyclicDGA R) (A : D.Ω1) :
    D.tr (D.d3 (D.w12 A (D.d1 A))) = D.tr (D.w22 (D.d1 A) (D.d1 A)) := by
  have h0 : D.w13 A (D.d2 (D.d1 A)) = 0 := by
    rw [D.d2_d1]
    have hs := D.w13_sub_right A 0 0
    simp only [sub_self] at hs
    exact hs
  rw [D.d3_w12, h0, sub_zero]

private theorem dga_tr_FF {R : Type*} [Field R] [CharZero R] (D : CyclicDGA R) (A : D.Ω1) :
    D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) =
      D.tr (D.w22 (D.d1 A) (D.d1 A)) + 2 * D.tr (D.w22 (D.d1 A) (D.w11 A A)) := by
  unfold dgaCurvature
  rw [D.w22_add_left, D.w22_add_right, D.w22_add_right, D.tr_add, D.tr_add, D.tr_add,
    D.tr_cyc_22 (D.w11 A A) (D.d1 A), dga_tr_A4_zero D A]
  ring

private theorem dga_transgression_defect {R : Type*} [Field R] [CharZero R]
    (D : CyclicDGA R) (c : R) (A : D.Ω1) :
    D.tr (D.d3 (dgaCSParam D c A)) - D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) =
      (3 * c - 2) * D.tr (D.w22 (D.d1 A) (D.w11 A A)) := by
  unfold dgaCSParam
  rw [D.d3_add, D.d3_smul, D.tr_add, D.tr_smul, dga_tr_d_AdA, dga_tr_d_cube, dga_tr_FF]
  ring

private theorem dga_transgression_curv_defect {R : Type*} [Field R] [CharZero R]
    (D : CyclicDGA R) (b : R) (A : D.Ω1) :
    D.tr (D.d3 (dgaCSCurvParam D b A)) - D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) =
      (3 * b + 1) * D.tr (D.w22 (D.d1 A) (D.w11 A A)) := by
  unfold dgaCSCurvParam dgaCurvature
  rw [D.w12_add_right, D.d3_add, D.d3_add, D.d3_smul, D.tr_add, D.tr_add, D.tr_smul,
    dga_tr_d_AdA]
  have hC : D.tr (D.d3 (D.w12 A (D.w11 A A))) = 3 * D.tr (D.w22 (D.d1 A) (D.w11 A A)) :=
    dga_tr_d_cube D A
  have hF := dga_tr_FF D A
  unfold dgaCurvature at hF
  rw [hC, dga_tr_d_cube, hF]
  ring

/-- Standard `2 × 2` Pauli matrix `σ_1`. -/
def pauli1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Standard `2 × 2` Pauli matrix `σ_2`. -/
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Standard `2 × 2` Pauli matrix `σ_3`. -/
def pauli3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Anti-Hermitian `su(2)` generators `T_k = -(i / 2) σ_k` (`[T_1, T_2] = T_3`). -/
noncomputable def su2Gen (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k.val with
  | 0 => (-Complex.I / 2 : ℂ) • pauli1
  | 1 => (-Complex.I / 2 : ℂ) • pauli2
  | _ => (-Complex.I / 2 : ℂ) • pauli3

private theorem su2Gen_props :
    (∀ k : Fin 3, (su2Gen k)ᴴ = -su2Gen k ∧ Matrix.trace (su2Gen k) = 0) ∧
    su2Gen 0 * su2Gen 1 - su2Gen 1 * su2Gen 0 = su2Gen 2 ∧
    Matrix.trace ((su2Gen 0 * su2Gen 1 - su2Gen 1 * su2Gen 0) * su2Gen 2) = -(1 / 2 : ℂ) := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases k
    · constructor
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [su2Gen, pauli1, Matrix.conjTranspose_apply] <;> ring
      · simp [su2Gen, pauli1, Matrix.trace, Fin.sum_univ_two]
    · constructor
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [su2Gen, pauli2, Matrix.conjTranspose_apply] <;> ring
      · simp [su2Gen, pauli2, Matrix.trace, Fin.sum_univ_two]
    · constructor
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [su2Gen, pauli3, Matrix.conjTranspose_apply] <;> ring
      · simp [su2Gen, pauli3, Matrix.trace, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [su2Gen, pauli1, pauli2, pauli3] <;> ring_nf <;> simp <;> ring
  · simp [su2Gen, pauli1, pauli2, pauli3, Matrix.trace, Fin.sum_univ_two]
    ring_nf
    simp

/-- Concrete 4D graded-cyclic DGA `Λ^*(aff(1)^* ⊕ ℝ^2) ⊗ M_2(ℂ)` with exact Maurer-Cartan
    differential `d(e^0) = e^0 ∧ e^1`, `d(e^1) = d(e^2) = d(e^3) = 0` (`d^2 = 0` identically).
    Basis ordering: `Ω^1` `(e^0, e^1, e^2, e^3)`, `Ω^2` `(e^{01}, e^{02}, e^{03}, e^{12}, e^{13}, e^{23})`,
    `Ω^3` `(e^{012}, e^{013}, e^{023}, e^{123})`, `Ω^4` `(e^{0123})`. -/
def aff1DGA : CyclicDGA ℂ where
  Ω1 := Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  Ω2 := Fin 6 → Matrix (Fin 2) (Fin 2) ℂ
  Ω3 := Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  Ω4 := Matrix (Fin 2) (Fin 2) ℂ
  w11 a b i := match i with
    | ⟨0, _⟩ => a 0 * b 1 - a 1 * b 0
    | ⟨1, _⟩ => a 0 * b 2 - a 2 * b 0
    | ⟨2, _⟩ => a 0 * b 3 - a 3 * b 0
    | ⟨3, _⟩ => a 1 * b 2 - a 2 * b 1
    | ⟨4, _⟩ => a 1 * b 3 - a 3 * b 1
    | ⟨5, _⟩ => a 2 * b 3 - a 3 * b 2
  w12 a x i := match i with
    | ⟨0, _⟩ => a 0 * x 3 - a 1 * x 1 + a 2 * x 0
    | ⟨1, _⟩ => a 0 * x 4 - a 1 * x 2 + a 3 * x 0
    | ⟨2, _⟩ => a 0 * x 5 - a 2 * x 2 + a 3 * x 1
    | ⟨3, _⟩ => a 1 * x 5 - a 2 * x 4 + a 3 * x 3
  w21 x a i := match i with
    | ⟨0, _⟩ => x 0 * a 2 - x 1 * a 1 + x 3 * a 0
    | ⟨1, _⟩ => x 0 * a 3 - x 2 * a 1 + x 4 * a 0
    | ⟨2, _⟩ => x 1 * a 3 - x 2 * a 2 + x 5 * a 0
    | ⟨3, _⟩ => x 3 * a 3 - x 4 * a 2 + x 5 * a 1
  w13 a ω := a 0 * ω 3 - a 1 * ω 2 + a 2 * ω 1 - a 3 * ω 0
  w31 ω a := -(ω 3 * a 0) + ω 2 * a 1 - ω 1 * a 2 + ω 0 * a 3
  w22 x y := x 0 * y 5 - x 1 * y 4 + x 2 * y 3 + x 3 * y 2 - x 4 * y 1 + x 5 * y 0
  d1 a i := match i with
    | ⟨0, _⟩ => a 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 0
  d2 x i := match i with
    | ⟨0, _⟩ => x 1
    | ⟨1, _⟩ => x 2
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0
  d3 ω := ω 2
  tr M := Matrix.trace M
  w12_add_right a x y := by funext i; fin_cases i <;> dsimp only [Pi.add_apply] <;> noncomm_ring
  w21_add_left x y a := by funext i; fin_cases i <;> dsimp only [Pi.add_apply] <;> noncomm_ring
  w13_sub_right a x y := by dsimp only [Pi.sub_apply]; noncomm_ring
  w22_add_left x y z := by dsimp only [Pi.add_apply]; noncomm_ring
  w22_add_right x y z := by dsimp only [Pi.add_apply]; noncomm_ring
  d2_add x y := by funext i; fin_cases i <;> simp [Pi.add_apply]
  d3_add x y := rfl
  d3_smul c x := rfl
  tr_add x y := Matrix.trace_add x y
  tr_neg x := Matrix.trace_neg x
  tr_smul c x := Matrix.trace_smul c x
  assoc_111 a b c := by funext i; fin_cases i <;> dsimp only <;> noncomm_ring
  assoc_121 a b c := by dsimp only; noncomm_ring
  assoc_211 x a b := by dsimp only; noncomm_ring
  assoc_112 a b x := by dsimp only; noncomm_ring
  d2_d1 a := by funext i; fin_cases i <;> rfl
  d3_d2 x := rfl
  d2_w11 a b := by funext i; fin_cases i <;> dsimp only [Pi.sub_apply] <;> noncomm_ring
  d3_w12 a x := by dsimp only; noncomm_ring
  d3_w21 x a := by dsimp only; noncomm_ring
  tr_cyc_13 a ω := by
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg,
      Matrix.trace_mul_comm (a 0), Matrix.trace_mul_comm (a 1),
      Matrix.trace_mul_comm (a 2), Matrix.trace_mul_comm (a 3)]
    ring
  tr_cyc_22 x y := by
    simp only [Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_mul_comm (x 0), Matrix.trace_mul_comm (x 1),
      Matrix.trace_mul_comm (x 2), Matrix.trace_mul_comm (x 3),
      Matrix.trace_mul_comm (x 4), Matrix.trace_mul_comm (x 5)]
    ring

/-- Concrete non-Abelian `su(2)` connection `A = T_3 e^0 + (T_1 + T_2) e^1 + T_1 e^2 + T_2 e^3`
    in `aff1DGA`, exhibiting genuinely nontrivial Jacobi cancellation (`-T_3 + T_3 = 0` on `e^{012}`)
    and exact cubic transgression defect `+1 ≠ 0` when omitting `(2/3) A^3`. -/
noncomputable def aff1WitnessA : aff1DGA.Ω1 :=
  ![su2Gen 2, su2Gen 0 + su2Gen 1, su2Gen 0, su2Gen 1]

private theorem aff1WitnessA_cubic_necessity :
    aff1DGA.tr (aff1DGA.w22 (aff1DGA.d1 aff1WitnessA) (aff1DGA.w11 aff1WitnessA aff1WitnessA)) =
      -(1 / 2 : ℂ) ∧
    aff1DGA.tr (aff1DGA.d3 (dgaCSParam aff1DGA 0 aff1WitnessA)) -
      aff1DGA.tr (aff1DGA.w22 (dgaCurvature aff1DGA aff1WitnessA)
        (dgaCurvature aff1DGA aff1WitnessA)) = 1 ∧
    aff1DGA.tr (aff1DGA.d3 (dgaCSParam aff1DGA 0 aff1WitnessA)) ≠
      aff1DGA.tr (aff1DGA.w22 (dgaCurvature aff1DGA aff1WitnessA)
        (dgaCurvature aff1DGA aff1WitnessA)) ∧
    aff1DGA.tr (aff1DGA.d3 (dgaCSParam aff1DGA (2 / 3 : ℂ) aff1WitnessA)) =
      aff1DGA.tr (aff1DGA.w22 (dgaCurvature aff1DGA aff1WitnessA)
        (dgaCurvature aff1DGA aff1WitnessA)) := by
  have hBase :
      aff1DGA.tr (aff1DGA.w22 (aff1DGA.d1 aff1WitnessA) (aff1DGA.w11 aff1WitnessA aff1WitnessA)) =
        -(1 / 2 : ℂ) := by
    have hVal : aff1DGA.w22 (aff1DGA.d1 aff1WitnessA) (aff1DGA.w11 aff1WitnessA aff1WitnessA) =
        su2Gen 2 * (su2Gen 0 * su2Gen 1 - su2Gen 1 * su2Gen 0) := by
      dsimp only [aff1DGA, aff1WitnessA]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      noncomm_ring
    change Matrix.trace (aff1DGA.w22 (aff1DGA.d1 aff1WitnessA)
      (aff1DGA.w11 aff1WitnessA aff1WitnessA)) = -(1 / 2 : ℂ)
    rw [hVal, Matrix.trace_mul_comm]
    exact su2Gen_props.2.2
  have hDef0 := dga_transgression_defect aff1DGA 0 aff1WitnessA
  have hDef23 := dga_transgression_defect aff1DGA (2 / 3 : ℂ) aff1WitnessA
  refine ⟨hBase, ?_, ?_, ?_⟩
  · rw [hDef0, hBase]; norm_num
  · intro hEq
    have hZ : (1 : ℂ) = 0 := by
      have h1 : aff1DGA.tr (aff1DGA.d3 (dgaCSParam aff1DGA 0 aff1WitnessA)) -
          aff1DGA.tr (aff1DGA.w22 (dgaCurvature aff1DGA aff1WitnessA)
            (dgaCurvature aff1DGA aff1WitnessA)) = 1 := by
        rw [hDef0, hBase]; norm_num
      rw [hEq, sub_self] at h1
      exact h1.symm
    norm_num at hZ
  · have hZ : aff1DGA.tr (aff1DGA.d3 (dgaCSParam aff1DGA (2 / 3 : ℂ) aff1WitnessA)) -
        aff1DGA.tr (aff1DGA.w22 (dgaCurvature aff1DGA aff1WitnessA)
          (dgaCurvature aff1DGA aff1WitnessA)) = 0 := by
      rw [hDef23]; ring
    exact sub_eq_zero.mp hZ

/-- Theorem 1 (Exact Non-Abelian Chern-Simons Transgression, `2/3` Cubic Factor, and Concrete
    4-Form `CyclicDGA` Cubic-Term Necessity Witness):
    1. In every graded-cyclic differential graded associative algebra `D` over a field `R` of
       characteristic zero, the non-Abelian curvature `F = dA + A ∧ A` obeys the exact Bianchi
       identity `dF + A ∧ F - F ∧ A = 0` and quartic trace vanishing `Tr(A^4) = 0`.
    2. For every parameter `c ∈ R`, `Tr(d(A ∧ dA + c A^3)) - Tr(F ∧ F) = (3c - 2) Tr(dA ∧ A^2)`,
       uniquely fixing `c = 2/3` (`Tr(d(A ∧ dA + (2/3) A^3)) = Tr(F ∧ F)`) and equivalently
       `b = -1/3` in `A ∧ F + b A^3`.
    3. On the concrete 4-form `CyclicDGA ℂ` instance `aff1DGA` (`Λ^*(aff(1)^* ⊕ ℝ^2) ⊗ M_2(ℂ)`,
       `d(e^0) = e^{01}`) with `su(2)` connection `A = T_3 e^0 + (T_1 + T_2) e^1 + T_1 e^2 + T_2 e^3`,
       `Tr(dA ∧ A^2) = -1/2`, omitting `(2/3) A^3` leaves exact nonzero defect `+1 ≠ 0`, and
       restoring `c = 2/3` achieves exact transgression `Tr(d CS_{2/3}(A)) = Tr(F ∧ F)`.

    Scope: Exact algebraic identities over any characteristic-zero graded-cyclic DGA plus a concrete
    4-form matrix-valued DGA witness proving necessity of the `2/3` cubic coefficient.
    Does not prove: Continuum Chern-Weil integrality of global second Chern classes on arbitrary
    non-compact manifolds or finite-spacing exactness of lattice Chern-Simons cochains. -/
theorem thm_dncp_nonabelian_cs_transgression_and_cubic_necessity :
    (∀ (R : Type*) [Field R] [CharZero R] (D : CyclicDGA R) (A : D.Ω1) (c b : R),
      D.d2 (dgaCurvature D A) + D.w12 A (dgaCurvature D A) - D.w21 (dgaCurvature D A) A = 0 ∧
      D.tr (D.w22 (D.w11 A A) (D.w11 A A)) = 0 ∧
      D.tr (D.d3 (dgaCube D A)) = 3 * D.tr (D.w22 (D.d1 A) (D.w11 A A)) ∧
      D.tr (D.d3 (dgaCSParam D c A)) - D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) =
        (3 * c - 2) * D.tr (D.w22 (D.d1 A) (D.w11 A A)) ∧
      D.tr (D.d3 (dgaCSParam D (2 / 3 : R) A)) =
        D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) ∧
      D.tr (D.d3 (dgaCSParam D 0 A)) - D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) =
        -(2 : R) * D.tr (D.w22 (D.d1 A) (D.w11 A A)) ∧
      D.tr (D.d3 (dgaCSCurvParam D b A)) - D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) =
        (3 * b + 1) * D.tr (D.w22 (D.d1 A) (D.w11 A A)) ∧
      D.tr (D.d3 (dgaCSCurvParam D (-(1 / 3 : R)) A)) =
        D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) ∧
      D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) - D.tr (D.d3 (dgaCSCurvParam D 0 A)) =
        -D.tr (D.w22 (D.d1 A) (D.w11 A A))) ∧
    ((∀ k : Fin 3, (su2Gen k)ᴴ = -su2Gen k ∧ Matrix.trace (su2Gen k) = 0) ∧
     su2Gen 0 * su2Gen 1 - su2Gen 1 * su2Gen 0 = su2Gen 2 ∧
     aff1DGA.tr (aff1DGA.w22 (aff1DGA.d1 aff1WitnessA) (aff1DGA.w11 aff1WitnessA aff1WitnessA)) =
       -(1 / 2 : ℂ) ∧
     aff1DGA.tr (aff1DGA.d3 (dgaCSParam aff1DGA 0 aff1WitnessA)) -
       aff1DGA.tr (aff1DGA.w22 (dgaCurvature aff1DGA aff1WitnessA)
         (dgaCurvature aff1DGA aff1WitnessA)) = 1 ∧
     aff1DGA.tr (aff1DGA.d3 (dgaCSParam aff1DGA 0 aff1WitnessA)) ≠
       aff1DGA.tr (aff1DGA.w22 (dgaCurvature aff1DGA aff1WitnessA)
         (dgaCurvature aff1DGA aff1WitnessA)) ∧
     aff1DGA.tr (aff1DGA.d3 (dgaCSParam aff1DGA (2 / 3 : ℂ) aff1WitnessA)) =
       aff1DGA.tr (aff1DGA.w22 (dgaCurvature aff1DGA aff1WitnessA)
         (dgaCurvature aff1DGA aff1WitnessA))) := by
  refine ⟨?_, ?_⟩
  · intro R _ _ D A c b
    have h23 : D.tr (D.d3 (dgaCSParam D (2 / 3 : R) A)) -
        D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) = 0 := by
      rw [dga_transgression_defect]; ring
    have h0 := dga_transgression_defect D 0 A
    have hm13 : D.tr (D.d3 (dgaCSCurvParam D (-(1 / 3 : R)) A)) -
        D.tr (D.w22 (dgaCurvature D A) (dgaCurvature D A)) = 0 := by
      rw [dga_transgression_curv_defect]; ring
    have hb0 := dga_transgression_curv_defect D 0 A
    refine ⟨dga_bianchi D A, dga_tr_A4_zero D A, dga_tr_d_cube D A,
      dga_transgression_defect D c A, sub_eq_zero.mp h23, ?_,
      dga_transgression_curv_defect D b A, sub_eq_zero.mp hm13, ?_⟩
    · rw [h0]; ring
    · have hNeg := congrArg Neg.neg hb0
      simpa [neg_sub] using hNeg
  · obtain ⟨hAnti, hComm, _⟩ := su2Gen_props
    obtain ⟨hBase, hDef1, hNe, hExact⟩ := aff1WitnessA_cubic_necessity
    exact ⟨hAnti, hComm, hBase, hDef1, hNe, hExact⟩

/-! ## Section 2: Exact Noncommutative Simplicial Alexander-Whitney Cup Defect on `Δ^4` -/

/-- Noncommutative discrete coboundary `δ_1 : C^1(Δ^4; M_n(ℂ)) → C^2(Δ^4; M_n(ℂ))`. -/
def ncCoboundary1 {n : ℕ} (A : Fin 10 → Matrix (Fin n) (Fin n) ℂ) (f : Fin 10) :
    Matrix (Fin n) (Fin n) ℂ :=
  match f.val with
  | 0 => A 4 - A 1 + A 0
  | 1 => A 5 - A 2 + A 0
  | 2 => A 6 - A 3 + A 0
  | 3 => A 7 - A 2 + A 1
  | 4 => A 8 - A 3 + A 1
  | 5 => A 9 - A 3 + A 2
  | 6 => A 7 - A 5 + A 4
  | 7 => A 8 - A 6 + A 4
  | 8 => A 9 - A 6 + A 5
  | _ => A 9 - A 8 + A 7

/-- Noncommutative discrete coboundary `δ_3 : C^3(Δ^4; M_n(ℂ)) → C^4(Δ^4; M_n(ℂ))`. -/
def ncCoboundary3 {n : ℕ} (ω : Fin 5 → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ω ⟨4, by decide⟩ - ω ⟨3, by decide⟩ + ω ⟨2, by decide⟩ - ω ⟨1, by decide⟩ + ω ⟨0, by decide⟩

/-- Noncommutative Alexander-Whitney `1 ⌣ 1` cup product `(A ⌣ B)(a,b,c) = A(a,b) B(b,c)`. -/
def ncCup11 {n : ℕ} (A B : Fin 10 → Matrix (Fin n) (Fin n) ℂ) (f : Fin 10) :
    Matrix (Fin n) (Fin n) ℂ :=
  match f.val with
  | 0 => A 0 * B 4
  | 1 => A 0 * B 5
  | 2 => A 0 * B 6
  | 3 => A 1 * B 7
  | 4 => A 1 * B 8
  | 5 => A 2 * B 9
  | 6 => A 4 * B 7
  | 7 => A 4 * B 8
  | 8 => A 5 * B 9
  | _ => A 7 * B 9

/-- Noncommutative Alexander-Whitney `1 ⌣ 2` cup product `(A ⌣ F)(a,b,c,d) = A(a,b) F(b,c,d)`. -/
def ncCup12 {n : ℕ} (A F : Fin 10 → Matrix (Fin n) (Fin n) ℂ) (t : Fin 5) :
    Matrix (Fin n) (Fin n) ℂ :=
  match t.val with
  | 0 => A 0 * F ⟨6, by decide⟩
  | 1 => A 0 * F ⟨7, by decide⟩
  | 2 => A 0 * F ⟨8, by decide⟩
  | 3 => A 1 * F ⟨9, by decide⟩
  | _ => A 4 * F ⟨9, by decide⟩

/-- Noncommutative Alexander-Whitney cubic cup `(A ⌣ A ⌣ A)(a,b,c,d) = A(a,b) A(b,c) A(c,d)`. -/
def ncCup111 {n : ℕ} (A : Fin 10 → Matrix (Fin n) (Fin n) ℂ) (t : Fin 5) :
    Matrix (Fin n) (Fin n) ℂ :=
  match t.val with
  | 0 => A 0 * A 4 * A 7
  | 1 => A 0 * A 4 * A 8
  | 2 => A 0 * A 5 * A 9
  | 3 => A 1 * A 7 * A 9
  | _ => A 4 * A 7 * A 9

/-- Noncommutative Alexander-Whitney `2 ⌣ 2` cup product `(X ⌣ Y)(0,1,2,3,4) = X(0,1,2) Y(2,3,4)`. -/
def ncCup22 {n : ℕ} (X Y : Fin 10 → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  X ⟨0, by decide⟩ * Y ⟨9, by decide⟩

/-- Noncommutative discrete curvature `F_disc = δ_1 A + A ⌣ A` on the 10 triangles of `Δ^4`. -/
def ncCurv {n : ℕ} (A : Fin 10 → Matrix (Fin n) (Fin n) ℂ) (f : Fin 10) :
    Matrix (Fin n) (Fin n) ℂ :=
  ncCoboundary1 A f + ncCup11 A A f

/-- Discrete non-Abelian Chern-Simons 3-cochain `CS_disc(A) = A ⌣ δ_1 A + (2/3) A ⌣ A ⌣ A`. -/
noncomputable def ncCS3 {n : ℕ} (A : Fin 10 → Matrix (Fin n) (Fin n) ℂ) (t : Fin 5) :
    Matrix (Fin n) (Fin n) ℂ :=
  ncCup12 A (ncCoboundary1 A) t + (2 / 3 : ℂ) • ncCup111 A t

/-- Explicit `su(2)` Pauli 1-cochain on `Δ^4` assigning `T_1, T_2, T_1, T_2` to the path edges
    `(0,1), (1,2), (2,3), (3,4)` and `0` to chords, exposing the noncommutative AW defect. -/
noncomputable def pauliCochain1 (e : Fin 10) : Matrix (Fin 2) (Fin 2) ℂ :=
  match e.val with
  | 0 => su2Gen 0
  | 4 => su2Gen 1
  | 7 => su2Gen 0
  | 9 => su2Gen 1
  | _ => 0

private theorem nc_aw_abelian_term {n : ℕ} (A : Fin 10 → Matrix (Fin n) (Fin n) ℂ) :
    ncCoboundary3 (ncCup12 A (ncCoboundary1 A)) =
      ncCup22 (ncCoboundary1 A) (ncCoboundary1 A) := by
  dsimp only [ncCoboundary3, ncCup12, ncCup22, ncCoboundary1]
  noncomm_ring

private theorem nc_aw_cubic_term {n : ℕ} (A : Fin 10 → Matrix (Fin n) (Fin n) ℂ) :
    ncCoboundary3 (ncCup111 A) =
      ncCoboundary1 A ⟨0, by decide⟩ * A 7 * A 9 -
        A 0 * ncCoboundary1 A ⟨6, by decide⟩ * A 9 +
        A 0 * A 4 * ncCoboundary1 A ⟨9, by decide⟩ := by
  dsimp only [ncCoboundary3, ncCup111, ncCoboundary1]
  noncomm_ring

private theorem nc_aw_transgression_residual {n : ℕ} (A : Fin 10 → Matrix (Fin n) (Fin n) ℂ) :
    ncCoboundary3 (ncCS3 A) - ncCup22 (ncCurv A) (ncCurv A) =
      -(1 / 3 : ℂ) • (ncCoboundary1 A ⟨0, by decide⟩ * A 7 * A 9 +
        (2 : ℂ) • (A 0 * ncCoboundary1 A ⟨6, by decide⟩ * A 9) +
        A 0 * A 4 * ncCoboundary1 A ⟨9, by decide⟩) - A 0 * A 4 * A 7 * A 9 := by
  have hLin : ncCoboundary3 (ncCS3 A) =
      ncCoboundary3 (ncCup12 A (ncCoboundary1 A)) + (2 / 3 : ℂ) • ncCoboundary3 (ncCup111 A) := by
    unfold ncCoboundary3 ncCS3
    simp only [smul_add, smul_sub]
    abel
  rw [hLin, nc_aw_abelian_term, nc_aw_cubic_term]
  have hF : ncCup22 (ncCurv A) (ncCurv A) =
      ncCoboundary1 A ⟨0, by decide⟩ * ncCoboundary1 A ⟨9, by decide⟩ +
      ncCoboundary1 A ⟨0, by decide⟩ * A 7 * A 9 +
      A 0 * A 4 * ncCoboundary1 A ⟨9, by decide⟩ +
      A 0 * A 4 * A 7 * A 9 := by
    dsimp only [ncCup22, ncCurv, ncCup11]
    rw [add_mul, mul_add, mul_add]
    simp only [Matrix.mul_assoc]
    abel
  rw [hF]
  dsimp only [ncCup22]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem pauli_aw_residual_trace_nonzero :
    Matrix.trace (ncCoboundary3 (ncCS3 pauliCochain1) -
      ncCup22 (ncCurv pauliCochain1) (ncCurv pauliCochain1)) = (1 / 8 : ℂ) ∧
    Matrix.trace (ncCoboundary3 (ncCS3 pauliCochain1) -
      ncCup22 (ncCurv pauliCochain1) (ncCurv pauliCochain1)) ≠ 0 := by
  rw [nc_aw_transgression_residual]
  have hp0 : pauliCochain1 0 = su2Gen 0 := rfl
  have hp1 : pauliCochain1 1 = 0 := rfl
  have hp4 : pauliCochain1 4 = su2Gen 1 := rfl
  have hp5 : pauliCochain1 5 = 0 := rfl
  have hp7 : pauliCochain1 7 = su2Gen 0 := rfl
  have hp8 : pauliCochain1 8 = 0 := rfl
  have hp9 : pauliCochain1 9 = su2Gen 1 := rfl
  have hd0 : ncCoboundary1 pauliCochain1 ⟨0, by decide⟩ = su2Gen 1 + su2Gen 0 := by
    change pauliCochain1 4 - pauliCochain1 1 + pauliCochain1 0 = su2Gen 1 + su2Gen 0
    rw [hp4, hp1, hp0]; abel
  have hd6 : ncCoboundary1 pauliCochain1 ⟨6, by decide⟩ = su2Gen 0 + su2Gen 1 := by
    change pauliCochain1 7 - pauliCochain1 5 + pauliCochain1 4 = su2Gen 0 + su2Gen 1
    rw [hp7, hp5, hp4]; abel
  have hd9 : ncCoboundary1 pauliCochain1 ⟨9, by decide⟩ = su2Gen 1 + su2Gen 0 := by
    change pauliCochain1 9 - pauliCochain1 8 + pauliCochain1 7 = su2Gen 1 + su2Gen 0
    rw [hp9, hp8, hp7]; abel
  have hVal :
      Matrix.trace
        (-(1 / 3 : ℂ) • (ncCoboundary1 pauliCochain1 ⟨0, by decide⟩ * pauliCochain1 7 * pauliCochain1 9 +
          (2 : ℂ) • (pauliCochain1 0 * ncCoboundary1 pauliCochain1 ⟨6, by decide⟩ * pauliCochain1 9) +
          pauliCochain1 0 * pauliCochain1 4 * ncCoboundary1 pauliCochain1 ⟨9, by decide⟩) -
        pauliCochain1 0 * pauliCochain1 4 * pauliCochain1 7 * pauliCochain1 9) = (1 / 8 : ℂ) := by
    rw [hd0, hd6, hd9, hp0, hp4, hp7, hp9]
    simp [su2Gen, pauli1, pauli2, Matrix.trace, Fin.sum_univ_two]
    ring_nf
    simp
    norm_num
  refine ⟨hVal, ?_⟩
  rw [hVal]
  norm_num

/-- Exact 120-term `S_5` antisymmetrized 4-edge tensor on arbitrary vertices `v : Fin 5 → Fin 4 → ℂ`. -/
def s5EdgeTensor (v : Fin 5 → Fin 4 → ℂ) (a b c d : Fin 4) : ℂ :=
  ∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) *
    ((v (π 1) a - v (π 0) a) * (v (π 2) b - v (π 1) b) *
     (v (π 3) c - v (π 2) c) * (v (π 4) d - v (π 3) d))

/-- Augmented `5 × 5` simplex coordinate matrix `(1, v_i a, v_i b, v_i c, v_i d)`. -/
def augSimplexMat (v : Fin 5 → Fin 4 → ℂ) (a b c d : Fin 4) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun r j =>
    match j.val with
    | 0 => 1
    | 1 => v r a
    | 2 => v r b
    | 3 => v r c
    | _ => v r d

private theorem s5_sum_zero_of_swap_inv {f : Equiv.Perm (Fin 5) → ℂ}
    (p q : Fin 5) (hpq : p ≠ q) (hInv : ∀ π, f (π * Equiv.swap p q) = f π) :
    (∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) * f π) = 0 := by
  have hSgn : ((Equiv.Perm.sign (Equiv.swap p q) : ℤ) : ℂ) = -1 := by
    rw [Equiv.Perm.sign_swap hpq]; simp
  have hReidx :
      (∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) * f π) =
      -(∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) * f π) := by
    calc (∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) * f π)
        = ∑ π : Equiv.Perm (Fin 5),
            ((Equiv.Perm.sign (π * Equiv.swap p q) : ℤ) : ℂ) * f (π * Equiv.swap p q) := by
            symm
            exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap p q))
              (fun π => ((Equiv.Perm.sign π : ℤ) : ℂ) * f π)
      _ = ∑ π : Equiv.Perm (Fin 5), -(((Equiv.Perm.sign π : ℤ) : ℂ) * f π) := by
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [map_mul, Units.val_mul, Int.cast_mul, hSgn, hInv π]
            ring
      _ = -(∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) * f π) := by
            rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * (∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) * f π) = 0 := by
    linear_combination hReidx
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem s5_monomial_eq_det (v : Fin 5 → Fin 4 → ℂ) (a b c d : Fin 4)
    (σ : Equiv.Perm (Fin 5)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) *
        (v (π (σ 1)) a * v (π (σ 2)) b * v (π (σ 3)) c * v (π (σ 4)) d)) =
      (augSimplexMat v a b c d).det := by
  rw [Matrix.det_apply, Finset.mul_sum]
  calc (∑ π : Equiv.Perm (Fin 5),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((Equiv.Perm.sign π : ℤ) : ℂ) *
            (v (π (σ 1)) a * v (π (σ 2)) b * v (π (σ 3)) c * v (π (σ 4)) d)))
      = ∑ π : Equiv.Perm (Fin 5),
          ((Equiv.Perm.sign (π * σ) : ℤ) : ℂ) *
            (v ((π * σ) 1) a * v ((π * σ) 2) b * v ((π * σ) 3) c * v ((π * σ) 4) d) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [map_mul, Units.val_mul, Int.cast_mul]
          simp only [Equiv.Perm.mul_apply]
          ring
    _ = ∑ π : Equiv.Perm (Fin 5),
          ((Equiv.Perm.sign π : ℤ) : ℂ) *
            (v (π 1) a * v (π 2) b * v (π 3) c * v (π 4) d) := by
          exact Equiv.sum_comp (Equiv.mulRight σ)
            (fun π => ((Equiv.Perm.sign π : ℤ) : ℂ) *
              (v (π 1) a * v (π 2) b * v (π 3) c * v (π 4) d))
    _ = ∑ π : Equiv.Perm (Fin 5),
          (Equiv.Perm.sign π : ℤ) • ∏ i : Fin 5, augSimplexMat v a b c d (π i) i := by
          refine Finset.sum_congr rfl fun π _ => ?_
          simp only [zsmul_eq_mul, Fin.prod_univ_five, augSimplexMat, Matrix.of_apply]
          change ((Equiv.Perm.sign π : ℤ) : ℂ) *
              (v (π 1) a * v (π 2) b * v (π 3) c * v (π 4) d) =
            ((Equiv.Perm.sign π : ℤ) : ℂ) *
              (1 * v (π 1) a * v (π 2) b * v (π 3) c * v (π 4) d)
          ring

private theorem s5EdgeTensor_eq_five_det (v : Fin 5 → Fin 4 → ℂ) (a b c d : Fin 4) :
    s5EdgeTensor v a b c d = 5 * (augSimplexMat v a b c d).det := by
  let term (i0 i1 i2 i3 : Fin 5) : ℂ :=
    ∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) *
      (v (π i0) a * v (π i1) b * v (π i2) c * v (π i3) d)
  have hExp : s5EdgeTensor v a b c d =
      term 1 2 3 4 - term 1 2 3 3 - term 1 2 2 4 + term 1 2 2 3
      - term 1 1 3 4 + term 1 1 3 3 + term 1 1 2 4 - term 1 1 2 3
      - term 0 2 3 4 + term 0 2 3 3 + term 0 2 2 4 - term 0 2 2 3
      + term 0 1 3 4 - term 0 1 3 3 - term 0 1 2 4 + term 0 1 2 3 := by
    unfold s5EdgeTensor
    dsimp only [term]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    ring
  have hKill : ∀ (i0 i1 i2 i3 p q : Fin 5), p ≠ q →
      p ≠ i0 → p ≠ i1 → p ≠ i2 → p ≠ i3 →
      q ≠ i0 → q ≠ i1 → q ≠ i2 → q ≠ i3 →
      term i0 i1 i2 i3 = 0 := by
    intro i0 i1 i2 i3 p q hpq hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3
    apply s5_sum_zero_of_swap_inv p q hpq
    intro π
    simp only [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hp0.symm hq0.symm,
      Equiv.swap_apply_of_ne_of_ne hp1.symm hq1.symm,
      Equiv.swap_apply_of_ne_of_ne hp2.symm hq2.symm,
      Equiv.swap_apply_of_ne_of_ne hp3.symm hq3.symm]
  have hz1 : term 1 2 3 3 = 0 := hKill 1 2 3 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz2 : term 1 2 2 4 = 0 := hKill 1 2 2 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz3 : term 1 2 2 3 = 0 := hKill 1 2 2 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz4 : term 1 1 3 4 = 0 := hKill 1 1 3 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz5 : term 1 1 3 3 = 0 := hKill 1 1 3 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz6 : term 1 1 2 4 = 0 := hKill 1 1 2 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz7 : term 1 1 2 3 = 0 := hKill 1 1 2 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz8 : term 0 2 3 3 = 0 := hKill 0 2 3 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz9 : term 0 2 2 4 = 0 := hKill 0 2 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz10 : term 0 2 2 3 = 0 := hKill 0 2 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz11 : term 0 1 3 3 = 0 := hKill 0 1 3 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- The 5 surviving monomials each equal ±det(augSimplexMat)
  let σ0 : Equiv.Perm (Fin 5) := 1
  let σ1 : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  let σ2 : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 0 1
  let σ3 : Equiv.Perm (Fin 5) := Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1
  let σ4 : Equiv.Perm (Fin 5) := Equiv.swap 3 4 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1
  have hDet0 : term 1 2 3 4 = (augSimplexMat v a b c d).det := by
    have h := s5_monomial_eq_det v a b c d σ0
    simpa [σ0, term] using h
  have hDet1 : -term 0 2 3 4 = (augSimplexMat v a b c d).det := by
    have h := s5_monomial_eq_det v a b c d σ1
    have hs : ((Equiv.Perm.sign σ1 : ℤ) : ℂ) = -1 := by
      simp [σ1, Equiv.Perm.sign_swap (show (0 : Fin 5) ≠ 1 by decide)]
    have h1 : σ1 1 = 0 := by decide
    have h2 : σ1 2 = 2 := by decide
    have h3 : σ1 3 = 3 := by decide
    have h4 : σ1 4 = 4 := by decide
    rw [hs, h1, h2, h3, h4] at h
    simpa [term] using h
  have hDet2 : term 0 1 3 4 = (augSimplexMat v a b c d).det := by
    have h := s5_monomial_eq_det v a b c d σ2
    have hs : ((Equiv.Perm.sign σ2 : ℤ) : ℂ) = 1 := by
      simp [σ2, map_mul, Equiv.Perm.sign_swap (show (1 : Fin 5) ≠ 2 by decide),
        Equiv.Perm.sign_swap (show (0 : Fin 5) ≠ 1 by decide)]
    have h1 : σ2 1 = 0 := by decide
    have h2 : σ2 2 = 1 := by decide
    have h3 : σ2 3 = 3 := by decide
    have h4 : σ2 4 = 4 := by decide
    rw [hs, h1, h2, h3, h4] at h
    simpa [term] using h
  have hDet3 : -term 0 1 2 4 = (augSimplexMat v a b c d).det := by
    have h := s5_monomial_eq_det v a b c d σ3
    have hs : ((Equiv.Perm.sign σ3 : ℤ) : ℂ) = -1 := by
      simp [σ3, map_mul, Equiv.Perm.sign_swap (show (2 : Fin 5) ≠ 3 by decide),
        Equiv.Perm.sign_swap (show (1 : Fin 5) ≠ 2 by decide),
        Equiv.Perm.sign_swap (show (0 : Fin 5) ≠ 1 by decide)]
    have h1 : σ3 1 = 0 := by decide
    have h2 : σ3 2 = 1 := by decide
    have h3 : σ3 3 = 2 := by decide
    have h4 : σ3 4 = 4 := by decide
    rw [hs, h1, h2, h3, h4] at h
    simpa [term] using h
  have hDet4 : term 0 1 2 3 = (augSimplexMat v a b c d).det := by
    have h := s5_monomial_eq_det v a b c d σ4
    have hs : ((Equiv.Perm.sign σ4 : ℤ) : ℂ) = 1 := by
      simp [σ4, map_mul, Equiv.Perm.sign_swap (show (3 : Fin 5) ≠ 4 by decide),
        Equiv.Perm.sign_swap (show (2 : Fin 5) ≠ 3 by decide),
        Equiv.Perm.sign_swap (show (1 : Fin 5) ≠ 2 by decide),
        Equiv.Perm.sign_swap (show (0 : Fin 5) ≠ 1 by decide)]
    have h1 : σ4 1 = 0 := by decide
    have h2 : σ4 2 = 1 := by decide
    have h3 : σ4 3 = 2 := by decide
    have h4 : σ4 4 = 3 := by decide
    rw [hs, h1, h2, h3, h4] at h
    simpa [term] using h
  rw [hExp, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11]
  linear_combination hDet0 + hDet1 + hDet2 + hDet3 + hDet4

private theorem s5EdgeTensor_cyclic (v : Fin 5 → Fin 4 → ℂ) (a b c d : Fin 4) :
    s5EdgeTensor v b c d a = -s5EdgeTensor v a b c d ∧
    s5EdgeTensor v c d a b = s5EdgeTensor v a b c d := by
  let cyc4 : Equiv.Perm (Fin 5) :=
    Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4
  have hSgnCyc : ((Equiv.Perm.sign cyc4 : ℤ) : ℂ) = -1 := by
    simp [cyc4, map_mul, Equiv.Perm.sign_swap (show (1 : Fin 5) ≠ 2 by decide),
      Equiv.Perm.sign_swap (show (2 : Fin 5) ≠ 3 by decide),
      Equiv.Perm.sign_swap (show (3 : Fin 5) ≠ 4 by decide)]
  have hSub : augSimplexMat v b c d a = (augSimplexMat v a b c d).submatrix id cyc4 := by
    ext r j
    fin_cases j <;> simp only [Matrix.submatrix_apply, id_eq, augSimplexMat, Matrix.of_apply] <;> rfl
  have hDetCyc : (augSimplexMat v b c d a).det = -(augSimplexMat v a b c d).det := by
    rw [hSub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
    simpa [zsmul_eq_mul] using congrArg (fun z : ℂ => z * (augSimplexMat v a b c d).det) hSgnCyc
  have h1 : s5EdgeTensor v b c d a = -s5EdgeTensor v a b c d := by
    rw [s5EdgeTensor_eq_five_det, s5EdgeTensor_eq_five_det, hDetCyc]; ring
  have h2 : s5EdgeTensor v c d a b = s5EdgeTensor v a b c d := by
    have hStep := s5EdgeTensor_eq_five_det v c d a b
    have hSub2 : augSimplexMat v c d a b = (augSimplexMat v b c d a).submatrix id cyc4 := by
      ext r j
      fin_cases j <;> simp only [Matrix.submatrix_apply, id_eq, augSimplexMat, Matrix.of_apply] <;> rfl
    have hDet2 : (augSimplexMat v c d a b).det = -(augSimplexMat v b c d a).det := by
      rw [hSub2, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
        Matrix.det_transpose]
      simpa [zsmul_eq_mul] using congrArg (fun z : ℂ => z * (augSimplexMat v b c d a).det) hSgnCyc
    rw [hStep, hDet2, hDetCyc, s5EdgeTensor_eq_five_det]; ring
  exact ⟨h1, h2⟩

/-- Exact 120-term `S_5`-antisymmetrized evaluation of the leading constant-jet AW transgression
    residual `Tr(R_AW(A ∘ π))` on arbitrary `5` vertices `v : Fin 5 → Fin 4 → ℂ` and arbitrary
    matrix-valued constant connection `A_μ` and curvature `F_{μν}` (`n × n`). -/
noncomputable def s5LeadingAWResidualTrace {n : ℕ} (v : Fin 5 → Fin 4 → ℂ)
    (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (F : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) *
    (let u0 (μ : Fin 4) := v (π 1) μ - v (π 0) μ
     let u1 (μ : Fin 4) := v (π 2) μ - v (π 1) μ
     let u2 (μ : Fin 4) := v (π 3) μ - v (π 2) μ
     let u3 (μ : Fin 4) := v (π 4) μ - v (π 3) μ
     let A0 := ∑ μ : Fin 4, u0 μ • A μ
     let A1 := ∑ μ : Fin 4, u1 μ • A μ
     let A2 := ∑ μ : Fin 4, u2 μ • A μ
     let A3 := ∑ μ : Fin 4, u3 μ • A μ
     let F01 := ∑ μ : Fin 4, ∑ ν : Fin 4, (u0 μ * u1 ν) • F μ ν
     let F12 := ∑ μ : Fin 4, ∑ ν : Fin 4, (u1 μ * u2 ν) • F μ ν
     let F23 := ∑ μ : Fin 4, ∑ ν : Fin 4, (u2 μ * u3 ν) • F μ ν
     Matrix.trace (-(1 / 3 : ℂ) • (F01 * A2 * A3 + (2 : ℂ) • (A0 * F12 * A3) + A0 * A1 * F23) -
       A0 * A1 * A2 * A3))

private theorem s5_leading_aw_residual_vanishes {n : ℕ} (v : Fin 5 → Fin 4 → ℂ)
    (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (F : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) :
    s5LeadingAWResidualTrace v A F = 0 := by
  let S1 : ℂ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    s5EdgeTensor v a b c d * Matrix.trace (F a b * A c * A d)
  let S2 : ℂ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    s5EdgeTensor v a b c d * Matrix.trace (A a * F b c * A d)
  let S3 : ℂ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    s5EdgeTensor v a b c d * Matrix.trace (A a * A b * F c d)
  let S4 : ℂ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    s5EdgeTensor v a b c d * Matrix.trace (A a * A b * A c * A d)
  have hSwap4 : ∀ (g : Equiv.Perm (Fin 5) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ),
      (∑ π : Equiv.Perm (Fin 5), ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, g π a b c d) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ π : Equiv.Perm (Fin 5), g π a b c d := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact Finset.sum_comm
  have hPull : ∀ (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ),
      (∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) *
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ((v (π 1) a - v (π 0) a) * (v (π 2) b - v (π 1) b) *
           (v (π 3) c - v (π 2) c) * (v (π 4) d - v (π 3) d)) * T a b c d)) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        s5EdgeTensor v a b c d * T a b c d := by
    intro T
    calc (∑ π : Equiv.Perm (Fin 5), ((Equiv.Perm.sign π : ℤ) : ℂ) *
            (∑ a, ∑ b, ∑ c, ∑ d,
              ((v (π 1) a - v (π 0) a) * (v (π 2) b - v (π 1) b) *
               (v (π 3) c - v (π 2) c) * (v (π 4) d - v (π 3) d)) * T a b c d))
        = ∑ π : Equiv.Perm (Fin 5), ∑ a, ∑ b, ∑ c, ∑ d,
            (((Equiv.Perm.sign π : ℤ) : ℂ) *
              ((v (π 1) a - v (π 0) a) * (v (π 2) b - v (π 1) b) *
               (v (π 3) c - v (π 2) c) * (v (π 4) d - v (π 3) d))) * T a b c d := by
            refine Finset.sum_congr rfl fun π _ => ?_
            simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ π : Equiv.Perm (Fin 5),
            (((Equiv.Perm.sign π : ℤ) : ℂ) *
              ((v (π 1) a - v (π 0) a) * (v (π 2) b - v (π 1) b) *
               (v (π 3) c - v (π 2) c) * (v (π 4) d - v (π 3) d))) * T a b c d := hSwap4 _
      _ = ∑ a, ∑ b, ∑ c, ∑ d, s5EdgeTensor v a b c d * T a b c d := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_mul]
            rfl
  have hFactor : s5LeadingAWResidualTrace v A F =
      -(1 / 3 : ℂ) * (S1 + 2 * S2 + S3) - S4 := by
    have hPerPi : ∀ π : Equiv.Perm (Fin 5),
        (let u0 (μ : Fin 4) := v (π 1) μ - v (π 0) μ
         let u1 (μ : Fin 4) := v (π 2) μ - v (π 1) μ
         let u2 (μ : Fin 4) := v (π 3) μ - v (π 2) μ
         let u3 (μ : Fin 4) := v (π 4) μ - v (π 3) μ
         let A0 := ∑ μ : Fin 4, u0 μ • A μ
         let A1 := ∑ μ : Fin 4, u1 μ • A μ
         let A2 := ∑ μ : Fin 4, u2 μ • A μ
         let A3 := ∑ μ : Fin 4, u3 μ • A μ
         let F01 := ∑ μ : Fin 4, ∑ ν : Fin 4, (u0 μ * u1 ν) • F μ ν
         let F12 := ∑ μ : Fin 4, ∑ ν : Fin 4, (u1 μ * u2 ν) • F μ ν
         let F23 := ∑ μ : Fin 4, ∑ ν : Fin 4, (u2 μ * u3 ν) • F μ ν
         Matrix.trace (-(1 / 3 : ℂ) • (F01 * A2 * A3 + (2 : ℂ) • (A0 * F12 * A3) + A0 * A1 * F23) -
           A0 * A1 * A2 * A3)) =
        -(1 / 3 : ℂ) *
          ((∑ a, ∑ b, ∑ c, ∑ d,
              ((v (π 1) a - v (π 0) a) * (v (π 2) b - v (π 1) b) *
               (v (π 3) c - v (π 2) c) * (v (π 4) d - v (π 3) d)) *
              Matrix.trace (F a b * A c * A d)) +
           2 * (∑ a, ∑ b, ∑ c, ∑ d,
              ((v (π 1) a - v (π 0) a) * (v (π 2) b - v (π 1) b) *
               (v (π 3) c - v (π 2) c) * (v (π 4) d - v (π 3) d)) *
              Matrix.trace (A a * F b c * A d)) +
           (∑ a, ∑ b, ∑ c, ∑ d,
              ((v (π 1) a - v (π 0) a) * (v (π 2) b - v (π 1) b) *
               (v (π 3) c - v (π 2) c) * (v (π 4) d - v (π 3) d)) *
              Matrix.trace (A a * A b * F c d))) -
         (∑ a, ∑ b, ∑ c, ∑ d,
            ((v (π 1) a - v (π 0) a) * (v (π 2) b - v (π 1) b) *
             (v (π 3) c - v (π 2) c) * (v (π 4) d - v (π 3) d)) *
            Matrix.trace (A a * A b * A c * A d)) := by
      intro π
      dsimp only
      set u0 : Fin 4 → ℂ := fun μ => v (π 1) μ - v (π 0) μ
      set u1 : Fin 4 → ℂ := fun μ => v (π 2) μ - v (π 1) μ
      set u2 : Fin 4 → ℂ := fun μ => v (π 3) μ - v (π 2) μ
      set u3 : Fin 4 → ℂ := fun μ => v (π 4) μ - v (π 3) μ
      have hTr3 : ∀ (X : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ)
          (Y Z : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (p q r s : Fin 4 → ℂ),
          Matrix.trace ((∑ a, ∑ b, (p a * q b) • X a b) * (∑ c, r c • Y c) * (∑ d, s d • Z d)) =
          ∑ a, ∑ b, ∑ c, ∑ d, (p a * q b * r c * s d) * Matrix.trace (X a b * Y c * Z d) := by
        intro X Y Z p q r s
        rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        conv_lhs => arg 1; arg 1; rw [Matrix.mul_sum]
        rw [Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
      have hTrMid : ∀ (X Z : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
          (Y : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) (p q r s : Fin 4 → ℂ),
          Matrix.trace ((∑ a, p a • X a) * (∑ b, ∑ c, (q b * r c) • Y b c) * (∑ d, s d • Z d)) =
          ∑ a, ∑ b, ∑ c, ∑ d, (p a * q b * r c * s d) * Matrix.trace (X a * Y b c * Z d) := by
        intro X Z Y p q r s
        rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => arg 1; arg 1; rw [Matrix.mul_sum]
        rw [Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        conv_lhs => arg 1; arg 1; rw [Matrix.mul_sum]
        rw [Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
      have hTrRight : ∀ (X Y : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
          (Z : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) (p q r s : Fin 4 → ℂ),
          Matrix.trace ((∑ a, p a • X a) * (∑ b, q b • Y b) * (∑ c, ∑ d, (r c * s d) • Z c d)) =
          ∑ a, ∑ b, ∑ c, ∑ d, (p a * q b * r c * s d) * Matrix.trace (X a * Y b * Z c d) := by
        intro X Y Z p q r s
        rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => arg 1; arg 1; rw [Matrix.mul_sum]
        rw [Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
      have hTr4 : ∀ (X Y Z W : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (p q r s : Fin 4 → ℂ),
          Matrix.trace ((∑ a, p a • X a) * (∑ b, q b • Y b) * (∑ c, r c • Z c) * (∑ d, s d • W d)) =
          ∑ a, ∑ b, ∑ c, ∑ d, (p a * q b * r c * s d) * Matrix.trace (X a * Y b * Z c * W d) := by
        intro X Y Z W p q r s
        rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => arg 1; arg 1; arg 1; rw [Matrix.mul_sum]
        rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        conv_lhs => arg 1; arg 1; rw [Matrix.mul_sum]
        rw [Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        hTr3 F A A u0 u1 u2 u3, hTrMid A A F u0 u1 u2 u3,
        hTrRight A A F u0 u1 u2 u3, hTr4 A A A A u0 u1 u2 u3]
    have hDist : ∀ s x y z w : ℂ,
        s * (-(1 / 3 : ℂ) * (x + 2 * y + z) - w) =
          -(1 / 3 : ℂ) * (s * x) + -(1 / 3 : ℂ) * (2 * (s * y)) + -(1 / 3 : ℂ) * (s * z) - s * w :=
      fun _ _ _ _ _ => by ring
    unfold s5LeadingAWResidualTrace
    simp_rw [hPerPi, hDist]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hPull (fun a b c d => Matrix.trace (F a b * A c * A d)),
      hPull (fun a b c d => Matrix.trace (A a * F b c * A d)),
      hPull (fun a b c d => Matrix.trace (A a * A b * F c d)),
      hPull (fun a b c d => Matrix.trace (A a * A b * A c * A d))]
    change -(1 / 3 : ℂ) * S1 + -(1 / 3 : ℂ) * (2 * S2) + -(1 / 3 : ℂ) * S3 - S4 =
      -(1 / 3 : ℂ) * (S1 + 2 * S2 + S3) - S4
    ring
  have hRot1 : ∀ (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ),
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, T a b c d) =
      ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, T a b c d := by
    intro T
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact Finset.sum_comm
  have hS2 : S2 = -S1 := by
    dsimp only [S1, S2]
    rw [hRot1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hSign := (s5EdgeTensor_cyclic v a b c d).1
    have hTr : Matrix.trace (A a * F b c * A d) = Matrix.trace (F b c * A d * A a) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hTr, hSign]
    ring
  have hS3 : S3 = S1 := by
    dsimp only [S1, S3]
    rw [hRot1, hRot1]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hSign := (s5EdgeTensor_cyclic v a b c d).2
    have hTr : Matrix.trace (A a * A b * F c d) = Matrix.trace (F c d * A a * A b) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [hTr, ← hSign]
  have hS4 : S4 = 0 := by
    have hNeg : S4 = -S4 := by
      dsimp only [S4]
      conv_lhs => rw [hRot1]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hSign := (s5EdgeTensor_cyclic v a b c d).1
      have hTr : Matrix.trace (A a * A b * A c * A d) = Matrix.trace (A b * A c * A d * A a) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      rw [hTr, hSign]
      ring
    have h2 : (2 : ℂ) * S4 = 0 := by linear_combination hNeg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hFactor, hS2, hS3, hS4]
  ring

/-- Theorem 2 (Exact Noncommutative Simplicial Alexander-Whitney Cup Defect on `Δ^4` and Full
    `S_5` Vertex-Order Antisymmetrization Cancellation):
    1. For every `n : ℕ` and arbitrary noncommutative `Matrix (Fin n) (Fin n) ℂ`-valued 1-cochain
       `A` on `Δ^4`, the Abelian-looking cup term still obeys exact transgression
       `δ_3(A ⌣ δ_1 A) = (δ_1 A) ⌣ (δ_1 A)` while the cubic term satisfies the exact noncommutative
       identity `δ_3(A ⌣ A ⌣ A) = (δ_1 A)_{012} A_{23} A_{34} - A_{01} (δ_1 A)_{123} A_{34} + A_{01} A_{12} (δ_1 A)_{234}`.
    2. The full non-Abelian simplicial Chern-Simons transgression residual equals
       `-(1/3) ((δ_1 A)_{012} A_{23} A_{34} + 2 A_{01} (δ_1 A)_{123} A_{34} + A_{01} A_{12} (δ_1 A)_{234}) - A_{01} A_{12} A_{23} A_{34}`.
    3. Summing over all `120` permutations `π ∈ S_5` (`Equiv.Perm (Fin 5)`) on arbitrary 5 vertices
       `v : Fin 5 → Fin 4 → ℂ` satisfies `s5EdgeTensor v a b c d = 5 * det(augSimplexMat v a b c d)`,
       enforcing exact cyclic sign flip `s5EdgeTensor v b c d a = -s5EdgeTensor v a b c d` and
       exact vanishing of the full 120-term `S_5`-antisymmetrized leading transgression residual
       `s5LeadingAWResidualTrace v A F = 0` for every matrix size `n` and arbitrary constant-jet
       connection `A_μ` and curvature `F_{μν}`.
    4. Without vertex-order antisymmetrization, the explicit `su(2)` Pauli 1-cochain `pauliCochain1`
       gives exact nonzero trace `1 / 8 ≠ 0`, witnessing the non-graded-commutativity obstruction
       of the single-ordering Alexander-Whitney cup product.

    Scope: Exact noncommutative cochain identities on `Δ^4`, exact 120-term `S_5` leading-order
    cancellation on constant jets, and an explicit single-ordering counterexample.
    Does not prove: Exact cancellation of higher-order `O(a^5)` spatial-gradient residuals on
    non-constant curved lattice fields at finite spacing `a > 0`. -/
theorem thm_dncp_simplicial_noncommutative_aw_cup_defect :
    (∀ (n : ℕ) (A : Fin 10 → Matrix (Fin n) (Fin n) ℂ),
      ncCoboundary3 (ncCup12 A (ncCoboundary1 A)) =
        ncCup22 (ncCoboundary1 A) (ncCoboundary1 A) ∧
      ncCoboundary3 (ncCup111 A) =
        ncCoboundary1 A ⟨0, by decide⟩ * A 7 * A 9 -
          A 0 * ncCoboundary1 A ⟨6, by decide⟩ * A 9 +
          A 0 * A 4 * ncCoboundary1 A ⟨9, by decide⟩ ∧
      ncCoboundary3 (ncCS3 A) - ncCup22 (ncCurv A) (ncCurv A) =
        -(1 / 3 : ℂ) • (ncCoboundary1 A ⟨0, by decide⟩ * A 7 * A 9 +
          (2 : ℂ) • (A 0 * ncCoboundary1 A ⟨6, by decide⟩ * A 9) +
          A 0 * A 4 * ncCoboundary1 A ⟨9, by decide⟩) - A 0 * A 4 * A 7 * A 9) ∧
    (∀ (n : ℕ) (v : Fin 5 → Fin 4 → ℂ) (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
        (F : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin 4),
      s5EdgeTensor v a b c d = 5 * (augSimplexMat v a b c d).det ∧
      s5EdgeTensor v b c d a = -s5EdgeTensor v a b c d ∧
      s5LeadingAWResidualTrace v A F = 0) ∧
    (Matrix.trace (ncCoboundary3 (ncCS3 pauliCochain1) -
        ncCup22 (ncCurv pauliCochain1) (ncCurv pauliCochain1)) = (1 / 8 : ℂ) ∧
     Matrix.trace (ncCoboundary3 (ncCS3 pauliCochain1) -
        ncCup22 (ncCurv pauliCochain1) (ncCurv pauliCochain1)) ≠ 0) := by
  refine ⟨fun n A => ⟨nc_aw_abelian_term A, nc_aw_cubic_term A, nc_aw_transgression_residual A⟩,
    fun n v A F a b c d => ⟨s5EdgeTensor_eq_five_det v a b c d,
      (s5EdgeTensor_cyclic v a b c d).1, s5_leading_aw_residual_vanishes v A F⟩,
    pauli_aw_residual_trace_nonzero⟩

/-! ## Section 3: Exact `SU(2) ≅ S^3` Geodesic Cocycle, Spherical Volume Bound & Cut Locus -/

/-- Real Euclidean inner product on `ℝ^4 ≅ ℍ`. -/
def qDot (p q : Fin 4 → ℝ) : ℝ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3

/-- Squared Euclidean norm on `ℝ^4 ≅ ℍ`. -/
def qNormSq (q : Fin 4 → ℝ) : ℝ := qDot q q

/-- Hamilton quaternion product on `ℝ^4`. -/
def qMul (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- Quaternion conjugate `q̄ = (q_0, -q_1, -q_2, -q_3)`. -/
def qConj (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0, -q 1, -q 2, -q 3]

/-- Exact `4 × 4` real matrix of left multiplication by quaternion `g`. -/
def leftQuatMat (g : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 =>  g 0 | 0, 1 => -g 1 | 0, 2 => -g 2 | 0, 3 => -g 3
    | 1, 0 =>  g 1 | 1, 1 =>  g 0 | 1, 2 => -g 3 | 1, 3 =>  g 2
    | 2, 0 =>  g 2 | 2, 1 =>  g 3 | 2, 2 =>  g 0 | 2, 3 => -g 1
    | 3, 0 =>  g 3 | 3, 1 => -g 2 | 3, 2 =>  g 1 | 3, 3 =>  g 0
    | _, _ => 0

/-- Canonical isomorphism `S^3 ≅ SU(2)` mapping unit quaternion `q` to `q_0 I + i (q_1 σ_1 + q_2 σ_2 + q_3 σ_3)`. -/
def quatToSU2 (q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q 0 : ℂ) + Complex.I * (q 3 : ℂ), (q 2 : ℂ) + Complex.I * (q 1 : ℂ);
     -(q 2 : ℂ) + Complex.I * (q 1 : ℂ), (q 0 : ℂ) - Complex.I * (q 3 : ℂ)]

/-- Normalized geodesic midpoint on `S^3` between non-antipodal unit quaternions `p, q`. -/
noncomputable def s3Midpoint (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => (p μ + q μ) / Real.sqrt (2 * (1 + qDot p q))

/-- Explicit rough-orbit antipodal plaquette path `U(t) = (cos(π t), 0, 0, sin(π t))`. -/
noncomputable def antipodalPath (t : ℝ) : Fin 4 → ℝ :=
  ![Real.cos (Real.pi * t), 0, 0, Real.sin (Real.pi * t)]

private theorem quat_to_su2_properties (q : Fin 4 → ℝ) (hq : qNormSq q = 1) :
    (quatToSU2 q)ᴴ * quatToSU2 q = 1 ∧
    (quatToSU2 q).det = 1 ∧
    (Matrix.trace (quatToSU2 q)).re = 2 * q 0 ∧
    frobSqC (quatToSU2 q - 1) = 4 * (1 - q 0) := by
  have hSq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by
    unfold qNormSq qDot at hq; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [quatToSU2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      nlinarith
  · rw [Matrix.det_fin_two]
    apply Complex.ext <;> simp [quatToSU2] <;> nlinarith
  · simp [quatToSU2, Matrix.trace, Fin.sum_univ_two]; ring
  · unfold frobSqC
    simp [quatToSU2, Fin.sum_univ_two]
    nlinarith

private theorem leftQuatMat_det (g : Fin 4 → ℝ) :
    (leftQuatMat g).det = qNormSq g ^ 2 := by
  rw [det_fin4_eq_sum]
  have hv0 : ((0 : Fin 4).val) = 0 := rfl
  have hv1 : ((1 : Fin 4).val) = 1 := rfl
  have hv2 : ((2 : Fin 4).val) = 2 := rfl
  have hv3 : ((3 : Fin 4).val) = 3 := rfl
  simp only [leftQuatMat, qNormSq, qDot, Matrix.of_apply, hv0, hv1, hv2, hv3]
  ring

private theorem s3_midpoint_uniqueness (p q : Fin 4 → ℝ)
    (hp : qNormSq p = 1) (hq : qNormSq q = 1) (hCut : -1 < qDot p q) :
    0 < 2 * (1 + qDot p q) ∧
    qNormSq (s3Midpoint p q) = 1 ∧
    qDot p (s3Midpoint p q) = Real.sqrt ((1 + qDot p q) / 2) ∧
    qDot q (s3Midpoint p q) = Real.sqrt ((1 + qDot p q) / 2) ∧
    (∀ w : Fin 4 → ℝ, qNormSq w = 1 →
      qDot p w + qDot q w ≤ 2 * Real.sqrt ((1 + qDot p q) / 2) ∧
      (qDot p w + qDot q w = 2 * Real.sqrt ((1 + qDot p q) / 2) → w = s3Midpoint p q)) := by
  have hPos : 0 < 2 * (1 + qDot p q) := by linarith
  set r := Real.sqrt (2 * (1 + qDot p q)) with hrDef
  have hrPos : 0 < r := Real.sqrt_pos.mpr hPos
  have hrSq : r ^ 2 = 2 * (1 + qDot p q) := Real.sq_sqrt (le_of_lt hPos)
  have hSumNorm : qNormSq (fun μ => p μ + q μ) = r ^ 2 := by
    unfold qNormSq qDot at hp hq ⊢
    dsimp only
    rw [hrSq]; unfold qDot; linarith
  have hHalfSqrt : r / 2 = Real.sqrt ((1 + qDot p q) / 2) := by
    have h1 : 0 ≤ r / 2 := by positivity
    have h2 : 0 ≤ Real.sqrt ((1 + qDot p q) / 2) := Real.sqrt_nonneg _
    have hSqEq : (r / 2) ^ 2 = (Real.sqrt ((1 + qDot p q) / 2)) ^ 2 := by
      rw [div_pow, hrSq, Real.sq_sqrt (by linarith)]; ring
    nlinarith [sq_nonneg (r / 2 - Real.sqrt ((1 + qDot p q) / 2))]
  have hMidCoord : ∀ μ : Fin 4, s3Midpoint p q μ = (p μ + q μ) / r := fun _ => rfl
  have hMidNorm : qNormSq (s3Midpoint p q) = 1 := by
    unfold qNormSq qDot
    rw [hMidCoord 0, hMidCoord 1, hMidCoord 2, hMidCoord 3]
    have hEq : ((p 0 + q 0) / r) * ((p 0 + q 0) / r) +
        ((p 1 + q 1) / r) * ((p 1 + q 1) / r) +
        ((p 2 + q 2) / r) * ((p 2 + q 2) / r) +
        ((p 3 + q 3) / r) * ((p 3 + q 3) / r) =
        qNormSq (fun μ => p μ + q μ) / r ^ 2 := by
      unfold qNormSq qDot; dsimp only; ring
    rw [hEq, hSumNorm, div_self (ne_of_gt (sq_pos_of_pos hrPos))]
  have hPM : qDot p (s3Midpoint p q) = Real.sqrt ((1 + qDot p q) / 2) := by
    rw [← hHalfSqrt]
    unfold qDot
    rw [hMidCoord 0, hMidCoord 1, hMidCoord 2, hMidCoord 3]
    have hNum : p 0 * (p 0 + q 0) + p 1 * (p 1 + q 1) + p 2 * (p 2 + q 2) + p 3 * (p 3 + q 3) =
        r ^ 2 / 2 := by
      unfold qNormSq qDot at hp; rw [hrSq]; unfold qDot; linarith
    have hEq : p 0 * ((p 0 + q 0) / r) + p 1 * ((p 1 + q 1) / r) +
        p 2 * ((p 2 + q 2) / r) + p 3 * ((p 3 + q 3) / r) =
        (p 0 * (p 0 + q 0) + p 1 * (p 1 + q 1) + p 2 * (p 2 + q 2) + p 3 * (p 3 + q 3)) / r := by
      ring
    rw [hEq, hNum]
    field_simp [ne_of_gt hrPos]
  have hQM : qDot q (s3Midpoint p q) = Real.sqrt ((1 + qDot p q) / 2) := by
    rw [← hHalfSqrt]
    unfold qDot
    rw [hMidCoord 0, hMidCoord 1, hMidCoord 2, hMidCoord 3]
    have hNum : q 0 * (p 0 + q 0) + q 1 * (p 1 + q 1) + q 2 * (p 2 + q 2) + q 3 * (p 3 + q 3) =
        r ^ 2 / 2 := by
      unfold qNormSq qDot at hq; rw [hrSq]; unfold qDot; linarith
    have hEq : q 0 * ((p 0 + q 0) / r) + q 1 * ((p 1 + q 1) / r) +
        q 2 * ((p 2 + q 2) / r) + q 3 * ((p 3 + q 3) / r) =
        (q 0 * (p 0 + q 0) + q 1 * (p 1 + q 1) + q 2 * (p 2 + q 2) + q 3 * (p 3 + q 3)) / r := by
      ring
    rw [hEq, hNum]
    field_simp [ne_of_gt hrPos]
  refine ⟨hPos, hMidNorm, hPM, hQM, ?_⟩
  intro w hw
  have hDiffSq : qNormSq (fun μ => w μ - s3Midpoint p q μ) =
      2 - 2 * qDot (s3Midpoint p q) w := by
    unfold qNormSq qDot at hw hMidNorm ⊢
    dsimp only
    linarith
  have hDiffNN : 0 ≤ qNormSq (fun μ => w μ - s3Midpoint p q μ) := by
    unfold qNormSq qDot; dsimp only
    nlinarith [sq_nonneg (w 0 - s3Midpoint p q 0), sq_nonneg (w 1 - s3Midpoint p q 1),
      sq_nonneg (w 2 - s3Midpoint p q 2), sq_nonneg (w 3 - s3Midpoint p q 3)]
  have hDotW : qDot p w + qDot q w = r * qDot (s3Midpoint p q) w := by
    unfold qDot
    rw [hMidCoord 0, hMidCoord 1, hMidCoord 2, hMidCoord 3]
    field_simp [ne_of_gt hrPos]
    ring
  have h2Half : 2 * Real.sqrt ((1 + qDot p q) / 2) = r := by linarith [hHalfSqrt]
  rw [h2Half, hDotW]
  constructor
  · nlinarith
  · intro hEq
    have hOne : qDot (s3Midpoint p q) w = 1 := by
      have : r * (qDot (s3Midpoint p q) w - 1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hrPos)
      linarith
    have hZ : qNormSq (fun μ => w μ - s3Midpoint p q μ) = 0 := by linarith
    unfold qNormSq qDot at hZ
    dsimp only at hZ
    have h0 : w 0 = s3Midpoint p q 0 := by
      nlinarith only [hZ, sq_nonneg (w 0 - s3Midpoint p q 0), sq_nonneg (w 1 - s3Midpoint p q 1),
        sq_nonneg (w 2 - s3Midpoint p q 2), sq_nonneg (w 3 - s3Midpoint p q 3)]
    have h1 : w 1 = s3Midpoint p q 1 := by
      nlinarith only [hZ, sq_nonneg (w 0 - s3Midpoint p q 0), sq_nonneg (w 1 - s3Midpoint p q 1),
        sq_nonneg (w 2 - s3Midpoint p q 2), sq_nonneg (w 3 - s3Midpoint p q 3)]
    have h2 : w 2 = s3Midpoint p q 2 := by
      nlinarith only [hZ, sq_nonneg (w 0 - s3Midpoint p q 0), sq_nonneg (w 1 - s3Midpoint p q 1),
        sq_nonneg (w 2 - s3Midpoint p q 2), sq_nonneg (w 3 - s3Midpoint p q 3)]
    have h3 : w 3 = s3Midpoint p q 3 := by
      nlinarith only [hZ, sq_nonneg (w 0 - s3Midpoint p q 0), sq_nonneg (w 1 - s3Midpoint p q 1),
        sq_nonneg (w 2 - s3Midpoint p q 2), sq_nonneg (w 3 - s3Midpoint p q 3)]
    funext μ
    fin_cases μ
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private theorem spherical_tet_denominator_lower_bound (q : Fin 4 → Fin 4 → ℝ) (ε : ℝ)
    (hUnit : ∀ i : Fin 4, qNormSq (q i) = 1)
    (hClose : ∀ i j : Fin 4, 1 - ε ≤ qDot (q i) (q j))
    (t : Fin 4 → ℝ) (htNN : ∀ i : Fin 4, 0 ≤ t i) (htSum : ∑ i : Fin 4, t i = 1) :
    1 - (3 / 4 : ℝ) * ε ≤ qNormSq (fun μ => ∑ i : Fin 4, t i * q i μ) := by
  have hSum1 : t 0 + t 1 + t 2 + t 3 = 1 := by simpa [Fin.sum_univ_four] using htSum
  have hExpand : qNormSq (fun μ => ∑ i : Fin 4, t i * q i μ) =
      t 0 ^ 2 * qNormSq (q 0) + t 1 ^ 2 * qNormSq (q 1) +
      t 2 ^ 2 * qNormSq (q 2) + t 3 ^ 2 * qNormSq (q 3) +
      2 * (t 0 * t 1 * qDot (q 0) (q 1) + t 0 * t 2 * qDot (q 0) (q 2) +
           t 0 * t 3 * qDot (q 0) (q 3) + t 1 * t 2 * qDot (q 1) (q 2) +
           t 1 * t 3 * qDot (q 1) (q 3) + t 2 * t 3 * qDot (q 2) (q 3)) := by
    unfold qNormSq qDot
    simp only [Fin.sum_univ_four]
    ring
  rw [hExpand, hUnit 0, hUnit 1, hUnit 2, hUnit 3]
  have hPair : 2 * (t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3) =
      1 - (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2) := by
    nlinarith [hSum1]
  have hCS : (1 / 4 : ℝ) ≤ t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2 := by
    nlinarith [hSum1, sq_nonneg (t 0 - t 1), sq_nonneg (t 0 - t 2), sq_nonneg (t 0 - t 3),
      sq_nonneg (t 1 - t 2), sq_nonneg (t 1 - t 3), sq_nonneg (t 2 - t 3)]
  have h01 := mul_le_mul_of_nonneg_left (hClose 0 1) (mul_nonneg (htNN 0) (htNN 1))
  have h02 := mul_le_mul_of_nonneg_left (hClose 0 2) (mul_nonneg (htNN 0) (htNN 2))
  have h03 := mul_le_mul_of_nonneg_left (hClose 0 3) (mul_nonneg (htNN 0) (htNN 3))
  have h12 := mul_le_mul_of_nonneg_left (hClose 1 2) (mul_nonneg (htNN 1) (htNN 2))
  have h13 := mul_le_mul_of_nonneg_left (hClose 1 3) (mul_nonneg (htNN 1) (htNN 3))
  have h23 := mul_le_mul_of_nonneg_left (hClose 2 3) (mul_nonneg (htNN 2) (htNN 3))
  have hPairEps : (1 - ε) * (1 - (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2)) =
      2 * (t 0 * t 1 * (1 - ε) + t 0 * t 2 * (1 - ε) + t 0 * t 3 * (1 - ε) +
           t 1 * t 2 * (1 - ε) + t 1 * t 3 * (1 - ε) + t 2 * t 3 * (1 - ε)) := by
    rw [← hPair]; ring
  have hBnd : (1 - ε) * (1 - (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2)) ≤
      2 * (t 0 * t 1 * qDot (q 0) (q 1) + t 0 * t 2 * qDot (q 0) (q 2) +
           t 0 * t 3 * qDot (q 0) (q 3) + t 1 * t 2 * qDot (q 1) (q 2) +
           t 1 * t 3 * qDot (q 1) (q 3) + t 2 * t 3 * qDot (q 2) (q 3)) := by
    linarith [hPairEps, h01, h02, h03, h12, h13, h23]
  have hEpsNN : 0 ≤ ε := by
    have hSelf := hClose 0 0
    have : qDot (q 0) (q 0) = 1 := hUnit 0
    linarith
  nlinarith

/-- Theorem 3 (Exact `SU(2) ≅ S^3` Geodesic Cocycle, Spherical-Tetrahedron Positivity, Integer
    Degree Stability, and Rough-Orbit Antipodal Cut-Locus Obstruction):
    1. Every unit quaternion `q ∈ S^3` maps to `quatToSU2 q ∈ SU(2)` with `Uᴴ U = 1`, `det U = 1`,
       `Re Tr U = 2 q_0`, and `‖U - I‖_F^2 = 4(1 - q_0)`, and left multiplication by `g` has exact
       `SO(4)` Jacobian determinant `det(L_g) = ‖g‖^4` (`= 1` on `S^3`).
    2. Below the antipodal cut (`p · q > -1`), the geodesic midpoint `s3Midpoint p q` is strictly
       well-defined, unit-norm, equidistant from `p, q`, and unique on `S^3`.
    3. For every admissible spherical tetrahedron with `q_i · q_j ≥ 1 - ε` (`ε < 4/3`), the solid-
       angle denominator obeys the uniform lower bound `‖∑ t_i q_i‖^2 ≥ 1 - (3/4) ε > 0` across all
       barycentric points `t ∈ Δ^3`.
    4. Transition functions `v_{αβ} = s_α s_βᴴ` of unitary local sections satisfy the exact Čech
       cocycle identity `v_{αβ} v_{βγ} v_{γα} = 1` and gauge covariance, and any integer degree
       varying by `< 1` is locally constant (`Q_1 = Q_0`).
    5. On the rough-orbit antipodal path `antipodalPath t` reaching `-I` at `t = 1`, `1 + q_0 = 0`,
       `‖I + (-I)‖^2 = 0`, and two antipodal equatorial midpoints `(0, ±1, 0, 0)` at squared
       distance `4` both bisect `I` and `-I`, breaking uniqueness at the cut locus.

    Scope: Exact quaternion/SU(2) algebraic identities, geodesic midpoint uniqueness on `S^3`,
    uniform spherical-tetrahedron denominator positivity for `ε < 4/3`, Čech cocycle invariance,
    integer constancy, and explicit antipodal cut-locus non-uniqueness.
    Does not prove: Global triangulation-independent classification of arbitrary rough non-admissible
    gauge orbits or elimination of finite-curvature admissibility thresholds. -/
theorem thm_dncp_su2_geodesic_cocycle_and_cut_locus_obstruction :
    (∀ q : Fin 4 → ℝ, qNormSq q = 1 →
      (quatToSU2 q)ᴴ * quatToSU2 q = 1 ∧
      (quatToSU2 q).det = 1 ∧
      (Matrix.trace (quatToSU2 q)).re = 2 * q 0 ∧
      frobSqC (quatToSU2 q - 1) = 4 * (1 - q 0) ∧
      (leftQuatMat q).det = 1) ∧
    (∀ p q : Fin 4 → ℝ, qNormSq p = 1 → qNormSq q = 1 → -1 < qDot p q →
      0 < 2 * (1 + qDot p q) ∧
      qNormSq (s3Midpoint p q) = 1 ∧
      qDot p (s3Midpoint p q) = Real.sqrt ((1 + qDot p q) / 2) ∧
      qDot q (s3Midpoint p q) = Real.sqrt ((1 + qDot p q) / 2) ∧
      (∀ w : Fin 4 → ℝ, qNormSq w = 1 →
        qDot p w + qDot q w ≤ 2 * Real.sqrt ((1 + qDot p q) / 2) ∧
        (qDot p w + qDot q w = 2 * Real.sqrt ((1 + qDot p q) / 2) → w = s3Midpoint p q))) ∧
    (∀ (q : Fin 4 → Fin 4 → ℝ) (ε : ℝ) (t : Fin 4 → ℝ),
      (∀ i, qNormSq (q i) = 1) → (∀ i j, 1 - ε ≤ qDot (q i) (q j)) → ε < 4 / 3 →
      (∀ i, 0 ≤ t i) → (∑ i : Fin 4, t i) = 1 →
      0 < 1 - (3 / 4 : ℝ) * ε ∧
      1 - (3 / 4 : ℝ) * ε ≤ qNormSq (fun μ => ∑ i : Fin 4, t i * q i μ)) ∧
    ((∀ (n : ℕ) (s_a s_b s_c g : Matrix (Fin n) (Fin n) ℂ),
        s_a * s_aᴴ = 1 → s_bᴴ * s_b = 1 → s_cᴴ * s_c = 1 → gᴴ * g = 1 →
        (s_a * s_bᴴ) * (s_b * s_cᴴ) * (s_c * s_aᴴ) = 1 ∧
        (s_a * s_bᴴ) * (s_b * s_aᴴ) = 1 ∧
        ((g * s_a) * (g * s_b)ᴴ) = g * (s_a * s_bᴴ) * gᴴ) ∧
     (∀ Q0 Q1 : ℤ, |(Q1 : ℝ) - (Q0 : ℝ)| < 1 → Q1 = Q0)) ∧
    (antipodalPath 0 = ![1, 0, 0, 0] ∧
     antipodalPath 1 = ![-1, 0, 0, 0] ∧
     1 + qDot (antipodalPath 0) (antipodalPath 1) = 0 ∧
     qNormSq (fun μ => antipodalPath 0 μ + antipodalPath 1 μ) = 0 ∧
     qNormSq (![(0 : ℝ), 1, 0, 0]) = 1 ∧
     qNormSq (![(0 : ℝ), -1, 0, 0]) = 1 ∧
     qDot (antipodalPath 0) (![(0 : ℝ), 1, 0, 0]) = qDot (antipodalPath 1) (![(0 : ℝ), 1, 0, 0]) ∧
     qDot (antipodalPath 0) (![(0 : ℝ), -1, 0, 0]) = qDot (antipodalPath 1) (![(0 : ℝ), -1, 0, 0]) ∧
     qNormSq (fun μ => (![(0 : ℝ), 1, 0, 0]) μ - (![(0 : ℝ), -1, 0, 0]) μ) = 4) := by
  refine ⟨?_, s3_midpoint_uniqueness, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨hU, hDet, hTr, hFrob⟩ := quat_to_su2_properties q hq
    refine ⟨hU, hDet, hTr, hFrob, ?_⟩
    rw [leftQuatMat_det, hq]; norm_num
  · intro q ε t hUnit hClose hEps htNN htSum
    exact ⟨by linarith, spherical_tet_denominator_lower_bound q ε hUnit hClose t htNN htSum⟩
  · intro n sa sb sc g hsa hsb hsc _
    refine ⟨?_, ?_, ?_⟩
    · calc (sa * sbᴴ) * (sb * scᴴ) * (sc * saᴴ)
          = sa * (sbᴴ * sb) * (scᴴ * sc) * saᴴ := by simp only [Matrix.mul_assoc]
        _ = sa * saᴴ := by rw [hsb, hsc]; simp only [Matrix.mul_one]
        _ = 1 := hsa
    · calc (sa * sbᴴ) * (sb * saᴴ)
          = sa * (sbᴴ * sb) * saᴴ := by simp only [Matrix.mul_assoc]
        _ = sa * saᴴ := by rw [hsb, Matrix.mul_one]
        _ = 1 := hsa
    · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · intro Q0 Q1 hLt
    have hAbs : |((Q1 - Q0 : ℤ) : ℝ)| < 1 := by simpa [Int.cast_sub] using hLt
    have hInt : |Q1 - Q0| < 1 := by exact_mod_cast hAbs
    have hB := abs_lt.mp hInt
    omega
  · have h0 : antipodalPath 0 = ![1, 0, 0, 0] := by
      funext i; fin_cases i <;> simp [antipodalPath]
    have h1 : antipodalPath 1 = ![-1, 0, 0, 0] := by
      funext i; fin_cases i <;> simp [antipodalPath]
    rw [h0, h1]
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [qDot]
    · simp [qNormSq, qDot]
    · simp [qNormSq, qDot]
    · simp [qNormSq, qDot]
    · simp [qDot]
    · simp [qDot]
    · simp [qNormSq, qDot]; norm_num

/-! ## Section 4: Overlap Projector Berry Curvature & Full Non-Abelian `SU(5)` Anomaly Cancellation -/

/-- Lüscher measure-current Berry curvature `Ω_{μν} = i Tr(P [∂_μ P, ∂_ν P])`. -/
def berryCurv {n : ℕ} (P dμP dνP : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Complex.I * Matrix.trace (P * (dμP * dνP - dνP * dμP))

/-- Exact non-Abelian cubic anomaly trace on the antisymmetric tensor representation
    `Λ^2(ℂ^n)`: `Tr_{Λ^2}(ρ(X) {ρ(Y), ρ(Z)}) = (1/2) Tr_{V⊗V}((I - S) ρ(X) {ρ(Y), ρ(Z)})`. -/
noncomputable def anti2CubicSymTrace {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  let eval (A B C : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
    (1 / 2 : ℂ) * (
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a a * (if b = b then 1 else 0) +
         (if a = a then 1 else 0) * (A * B * C) b b +
         (A * B) a a * C b b + (A * C) a a * B b b + (B * C) a a * A b b +
         A a a * (B * C) b b + B a a * (A * C) b b + C a a * (A * B) b b)) -
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a b * (if b = a then 1 else 0) +
         (if a = b then 1 else 0) * (A * B * C) b a +
         (A * B) a b * C b a + (A * C) a b * B b a + (B * C) a b * A b a +
         A a b * (B * C) b a + B a b * (A * C) b a + C a b * (A * B) b a)))
  eval X Y Z + eval X Z Y

/-- Exact non-Abelian cubic anomaly trace on the conjugate fundamental representation `n̄`:
    `ρ_{n̄}(X) = -Xᵀ`. -/
def conjFundCubicSymTrace {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace ((-Xᵀ) * ((-Yᵀ) * (-Zᵀ) + (-Zᵀ) * (-Yᵀ)))

/-- Explicit noncommuting traceless `5 × 5` generator `X_0 = E_{01} + E_{10}` in `sl(5, ℂ)`. -/
def su5WitX : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- Explicit noncommuting traceless `5 × 5` generator `Y_0 = E_{12} + E_{21}` in `sl(5, ℂ)`. -/
def su5WitY : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- Explicit noncommuting traceless `5 × 5` generator `Z_0 = E_{02} + E_{20}` in `sl(5, ℂ)`. -/
def su5WitZ : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

private theorem proj_deriv_offdiag {n : ℕ} (P dP : Matrix (Fin n) (Fin n) ℂ)
    (hP : P * P = P) (hdP : dP * P + P * dP = dP) :
    P * dP * P = 0 ∧
    (1 - P) * dP * (1 - P) = 0 ∧
    dP = P * dP * (1 - P) + (1 - P) * dP * P := by
  have h1 : P * dP * P = 0 := by
    have hMul := congrArg (fun M => P * M * P) hdP
    have hL : P * (dP * P + P * dP) * P = P * dP * P + P * dP * P := by
      calc P * (dP * P + P * dP) * P
          = P * dP * (P * P) + (P * P) * dP * P := by simp only [mul_add, add_mul, Matrix.mul_assoc]
        _ = P * dP * P + P * dP * P := by rw [hP]
    rw [hL] at hMul
    have hSub := congrArg (fun M => M - P * dP * P) hMul
    simpa only [add_sub_cancel_right, sub_self] using hSub
  have hPQ : (1 - P) * P = 0 := by rw [sub_mul, Matrix.one_mul, hP, sub_self]
  have hQP : P * (1 - P) = 0 := by rw [mul_sub, Matrix.mul_one, hP, sub_self]
  have h2 : (1 - P) * dP * (1 - P) = 0 := by
    calc (1 - P) * dP * (1 - P)
        = (1 - P) * (dP * P + P * dP) * (1 - P) := by rw [hdP]
      _ = (1 - P) * dP * (P * (1 - P)) + ((1 - P) * P) * dP * (1 - P) := by
            simp only [mul_add, add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hQP, hPQ]; simp
  have h3 : dP = P * dP * (1 - P) + (1 - P) * dP * P := by
    calc dP = (P + (1 - P)) * dP * (P + (1 - P)) := by simp
      _ = P * dP * P + P * dP * (1 - P) + (1 - P) * dP * P + (1 - P) * dP * (1 - P) := by
            simp only [add_mul, mul_add]; abel
      _ = P * dP * (1 - P) + (1 - P) * dP * P := by rw [h1, h2]; simp
  exact ⟨h1, h2, h3⟩

private theorem berryCurv_properties {n : ℕ} (P dμP dνP g Xμ Xν : Matrix (Fin n) (Fin n) ℂ)
    (hP : P * P = P) (hPH : Pᴴ = P) (hA : dμPᴴ = dμP) (hB : dνPᴴ = dνP)
    (hg : gᴴ * g = 1) :
    berryCurv P dμP dνP = -berryCurv P dνP dμP ∧
    berryCurv P dμP dμP = 0 ∧
    (berryCurv P dμP dνP).im = 0 ∧
    berryCurv (g * P * gᴴ) (g * dμP * gᴴ) (g * dνP * gᴴ) = berryCurv P dμP dνP ∧
    berryCurv P (Xμ * P - P * Xμ) (Xν * P - P * Xν) =
      -Complex.I * Matrix.trace (P * (Xμ * Xν - Xν * Xμ)) := by
  have hAnti : berryCurv P dμP dνP = -berryCurv P dνP dμP := by
    unfold berryCurv
    have hNeg : P * (dμP * dνP - dνP * dμP) = -(P * (dνP * dμP - dμP * dνP)) := by
      simp only [mul_sub, neg_sub]
    rw [hNeg, Matrix.trace_neg, mul_neg]
  have hDiag : berryCurv P dμP dμP = 0 := by
    unfold berryCurv; simp
  have hReal : (berryCurv P dμP dνP).im = 0 := by
    have hConj : star (berryCurv P dμP dνP) = berryCurv P dμP dνP := by
      unfold berryCurv
      rw [star_mul', ← Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_I]
      have hAdj : (P * (dμP * dνP - dνP * dμP))ᴴ = (dνP * dμP - dμP * dνP) * P := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hPH, hA, hB]
      rw [hAdj, Matrix.trace_mul_comm]
      have hNeg : (dνP * dμP - dμP * dνP) = -(dμP * dνP - dνP * dμP) := by abel
      rw [hNeg, mul_neg, Matrix.trace_neg]
      ring
    have hEq := congrArg Complex.im hConj
    simp only [Complex.star_def, Complex.conj_im] at hEq
    linarith
  have hGauge : berryCurv (g * P * gᴴ) (g * dμP * gᴴ) (g * dνP * gᴴ) = berryCurv P dμP dνP := by
    unfold berryCurv
    congr 1
    have hM : (g * P * gᴴ) * ((g * dμP * gᴴ) * (g * dνP * gᴴ) -
        (g * dνP * gᴴ) * (g * dμP * gᴴ)) = g * (P * (dμP * dνP - dνP * dμP)) * gᴴ := by
      have h1 : (g * dμP * gᴴ) * (g * dνP * gᴴ) = g * (dμP * dνP) * gᴴ := by
        calc (g * dμP * gᴴ) * (g * dνP * gᴴ)
            = g * dμP * (gᴴ * g) * dνP * gᴴ := by simp only [Matrix.mul_assoc]
          _ = g * (dμP * dνP) * gᴴ := by rw [hg]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      have h2 : (g * dνP * gᴴ) * (g * dμP * gᴴ) = g * (dνP * dμP) * gᴴ := by
        calc (g * dνP * gᴴ) * (g * dμP * gᴴ)
            = g * dνP * (gᴴ * g) * dμP * gᴴ := by simp only [Matrix.mul_assoc]
          _ = g * (dνP * dμP) * gᴴ := by rw [hg]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]
      calc (g * P * gᴴ) * (g * (dμP * dνP - dνP * dμP) * gᴴ)
          = g * P * (gᴴ * g) * (dμP * dνP - dνP * dμP) * gᴴ := by simp only [Matrix.mul_assoc]
        _ = g * (P * (dμP * dνP - dνP * dμP)) * gᴴ := by
              rw [hg]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hM, Matrix.trace_mul_cycle, hg, Matrix.one_mul]
  have hPure : berryCurv P (Xμ * P - P * Xμ) (Xν * P - P * Xν) =
      -Complex.I * Matrix.trace (P * (Xμ * Xν - Xν * Xμ)) := by
    unfold berryCurv
    rw [neg_mul, ← mul_neg]
    congr 1
    have hPL : ∀ M : Matrix (Fin n) (Fin n) ℂ, P * (P * M) = P * M := fun M => by
      rw [← Matrix.mul_assoc, hP]
    have hExp : P * ((Xμ * P - P * Xμ) * (Xν * P - P * Xν) -
        (Xν * P - P * Xν) * (Xμ * P - P * Xμ)) =
        -(P * (Xμ * Xν - Xν * Xμ) * P) + (P * Xμ * P) * (P * Xν * P) -
        (P * Xν * P) * (P * Xμ * P) := by
      simp only [sub_mul, mul_sub, Matrix.mul_assoc, hPL]
      abel
    rw [hExp, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_mul_comm (P * Xμ * P) (P * Xν * P), add_sub_cancel_right,
      Matrix.trace_neg, Matrix.trace_mul_cycle, hP]
  exact ⟨hAnti, hDiag, hReal, hGauge, hPure⟩

private theorem sum_diag_mul_eq_trace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, A a b * B b a) = Matrix.trace (A * B) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private theorem anti2_eval_formula {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ)
    (hA : Matrix.trace A = 0) (hB : Matrix.trace B = 0) (hC : Matrix.trace C = 0) :
    (1 / 2 : ℂ) * (
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a a * (if b = b then 1 else 0) +
         (if a = a then 1 else 0) * (A * B * C) b b +
         (A * B) a a * C b b + (A * C) a a * B b b + (B * C) a a * A b b +
         A a a * (B * C) b b + B a a * (A * C) b b + C a a * (A * B) b b)) -
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a b * (if b = a then 1 else 0) +
         (if a = b then 1 else 0) * (A * B * C) b a +
         (A * B) a b * C b a + (A * C) a b * B b a + (B * C) a b * A b a +
         A a b * (B * C) b a + B a b * (A * C) b a + C a b * (A * B) b a))) =
    ((n : ℂ) - 3) * Matrix.trace (A * B * C) - Matrix.trace (A * C * B) := by
  have hTr1 : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∑ a : Fin n, M a a) = Matrix.trace M := fun _ => rfl
  have hSep : ∀ (P Q : Matrix (Fin n) (Fin n) ℂ),
      (∑ a : Fin n, ∑ b : Fin n, P a a * Q b b) = Matrix.trace P * Matrix.trace Q := by
    intro P Q
    calc (∑ a : Fin n, ∑ b : Fin n, P a a * Q b b)
        = ∑ a : Fin n, P a a * (∑ b : Fin n, Q b b) :=
            Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ a : Fin n, P a a) * (∑ b : Fin n, Q b b) := (Finset.sum_mul _ _ _).symm
      _ = Matrix.trace P * Matrix.trace Q := rfl
  have hS1 :
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a a * (if b = b then (1 : ℂ) else 0) +
         (if a = a then (1 : ℂ) else 0) * (A * B * C) b b +
         (A * B) a a * C b b + (A * C) a a * B b b + (B * C) a a * A b b +
         A a a * (B * C) b b + B a a * (A * C) b b + C a a * (A * B) b b)) =
      2 * (n : ℂ) * Matrix.trace (A * B * C) := by
    simp only [↓reduceIte, mul_one, one_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hSep, hA, hB, hC, mul_zero, zero_mul,
      add_zero]
    rw [← Finset.mul_sum, hTr1]
    ring
  have hDelta1 : (∑ a : Fin n, ∑ b : Fin n, (A * B * C) a b * (if b = a then (1 : ℂ) else 0)) =
      Matrix.trace (A * B * C) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hDelta2 : (∑ a : Fin n, ∑ b : Fin n, (if a = b then (1 : ℂ) else 0) * (A * B * C) b a) =
      Matrix.trace (A * B * C) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  have hS2 :
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a b * (if b = a then (1 : ℂ) else 0) +
         (if a = b then (1 : ℂ) else 0) * (A * B * C) b a +
         (A * B) a b * C b a + (A * C) a b * B b a + (B * C) a b * A b a +
         A a b * (B * C) b a + B a b * (A * C) b a + C a b * (A * B) b a)) =
      6 * Matrix.trace (A * B * C) + 2 * Matrix.trace (A * C * B) := by
    simp only [Finset.sum_add_distrib, hDelta1, hDelta2, sum_diag_mul_eq_trace]
    have hc1 : Matrix.trace (B * C * A) = Matrix.trace (A * B * C) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hc2 : Matrix.trace (A * (B * C)) = Matrix.trace (A * B * C) := by
      rw [Matrix.mul_assoc]
    have hc3 : Matrix.trace (B * (A * C)) = Matrix.trace (A * C * B) := by
      rw [Matrix.trace_mul_comm]
    have hc4 : Matrix.trace (C * (A * B)) = Matrix.trace (A * B * C) := by
      rw [Matrix.trace_mul_comm]
    rw [hc1, hc2, hc3, hc4]
    ring
  rw [hS1, hS2]
  ring

private theorem anti2_cubic_sym_formula {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ)
    (hX : Matrix.trace X = 0) (hY : Matrix.trace Y = 0) (hZ : Matrix.trace Z = 0) :
    anti2CubicSymTrace X Y Z = ((n : ℂ) - 4) * Matrix.trace (X * (Y * Z + Z * Y)) ∧
    conjFundCubicSymTrace X Y Z = -Matrix.trace (X * (Y * Z + Z * Y)) := by
  constructor
  · unfold anti2CubicSymTrace
    dsimp only
    rw [anti2_eval_formula X Y Z hX hY hZ, anti2_eval_formula X Z Y hX hZ hY]
    rw [mul_add, Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc]
    ring
  · unfold conjFundCubicSymTrace
    have hM : (-Xᵀ) * ((-Yᵀ) * (-Zᵀ) + (-Zᵀ) * (-Yᵀ)) = -(((Y * Z + Z * Y) * X)ᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_add, mul_neg, neg_mul, neg_neg, mul_add,
        add_mul]
      abel
    rw [hM, Matrix.trace_neg, Matrix.trace_transpose, Matrix.trace_mul_comm]

private theorem su5_noncommuting_witness :
    Matrix.trace su5WitX = 0 ∧ Matrix.trace su5WitY = 0 ∧ Matrix.trace su5WitZ = 0 ∧
    su5WitX * su5WitY ≠ su5WitY * su5WitX ∧
    anti2CubicSymTrace su5WitX su5WitY su5WitZ = 2 ∧
    conjFundCubicSymTrace su5WitX su5WitY su5WitZ = -2 := by
  have hX : Matrix.trace su5WitX = 0 := by
    simp [su5WitX, Matrix.trace]; decide
  have hY : Matrix.trace su5WitY = 0 := by
    simp [su5WitY, Matrix.trace]; decide
  have hZ : Matrix.trace su5WitZ = 0 := by
    simp [su5WitZ, Matrix.trace]; decide
  have hNC : su5WitX * su5WitY ≠ su5WitY * su5WitX := by
    intro hEq
    have h02 := congrFun (congrFun hEq 0) 2
    simp [su5WitX, su5WitY, Matrix.mul_apply] at h02
  have hBase : Matrix.trace (su5WitX * (su5WitY * su5WitZ + su5WitZ * su5WitY)) = 2 := by
    simp [su5WitX, su5WitY, su5WitZ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_five]
    norm_num
  obtain ⟨hA, hC⟩ := anti2_cubic_sym_formula su5WitX su5WitY su5WitZ hX hY hZ
  refine ⟨hX, hY, hZ, hNC, ?_, ?_⟩
  · rw [hA, hBase]; norm_num
  · rw [hC, hBase]

/-- Theorem 4 (Overlap Chiral Projector Identities, Lüscher Berry Curvature Gauge Invariance,
    and Full Non-Abelian `SU(n)` / `SU(5)` Cubic Anomaly Cancellation):
    1. For every projector `P^2 = P` and first-order variation `dP * P + P * dP = dP`,
       `P (dP) P = 0`, `(1 - P)(dP)(1 - P) = 0`, and `dP = P (dP)(1 - P) + (1 - P)(dP) P`.
    2. For Hermitian `P, ∂_μ P, ∂_ν P`, the Lüscher Berry curvature `Ω_{μν} = i Tr(P [∂_μ P, ∂_ν P])`
       is antisymmetric, strictly real (`Im Ω_{μν} = 0`), invariant under fixed unitary gauge
       transformations `g P gᴴ`, and transforms along pure-gauge variations `[X_μ, P]` into
       `-i Tr(P [X_μ, X_ν])`.
    3. For every `n : ℕ` and arbitrary noncommuting traceless matrices `X, Y, Z ∈ sl(n, ℂ)`:
       `Tr_{Λ^2}(ρ(X) {ρ(Y), ρ(Z)}) = (n - 4) Tr_n(X {Y, Z})` and
       `Tr_{n̄}(ρ(X) {ρ(Y), ρ(Z)}) = -Tr_n(X {Y, Z})`. At `n = 5`, `10 ⊕ 5̄` cancels identically
       for all noncommuting `X, Y, Z ∈ sl(5, ℂ)`, contrasted with explicit noncommuting anomalous
       controls (`10`-only `= +2 ≠ 0`, `5̄`-only `= -2 ≠ 0`) and the arithmetic `SU(2)` doublet-count
       parity check (`1 % 2 = 1 ≠ 0` vs `2 % 2 = 0` and `Spin(10)`'s `4` doublets / `8` Weyl
       components via `Work.Base.Spin10.witten_su2_doublets`).

    Scope: Finite-dimensional overlap projector tangent identities, exact Berry curvature reality,
    unitary gauge invariance, pure-gauge variation, full noncommuting `SU(n)` cubic anomaly traces,
    and arithmetic `SU(2)` doublet-count parity matching Witten's `π_4(SU(2)) = ℤ_2` criterion.
    Does not prove: Homotopy-theoretic `π_4(SU(2)) = ℤ_2` or global existence of a gauge-invariant
    non-Abelian overlap measure phase on all `Q ≠ 0` infinite-volume topological sectors. -/
theorem thm_dncp_overlap_projector_berry_curvature_and_su5_anomalies :
    (∀ (n : ℕ) (P dP : Matrix (Fin n) (Fin n) ℂ),
      P * P = P → dP * P + P * dP = dP →
      P * dP * P = 0 ∧ (1 - P) * dP * (1 - P) = 0 ∧
      dP = P * dP * (1 - P) + (1 - P) * dP * P) ∧
    (∀ (n : ℕ) (P dμP dνP g Xμ Xν : Matrix (Fin n) (Fin n) ℂ),
      P * P = P → Pᴴ = P → dμPᴴ = dμP → dνPᴴ = dνP → gᴴ * g = 1 →
      berryCurv P dμP dνP = -berryCurv P dνP dμP ∧
      berryCurv P dμP dμP = 0 ∧
      (berryCurv P dμP dνP).im = 0 ∧
      berryCurv (g * P * gᴴ) (g * dμP * gᴴ) (g * dνP * gᴴ) = berryCurv P dμP dνP ∧
      berryCurv P (Xμ * P - P * Xμ) (Xν * P - P * Xν) =
        -Complex.I * Matrix.trace (P * (Xμ * Xν - Xν * Xμ))) ∧
    ((∀ (n : ℕ) (X Y Z : Matrix (Fin n) (Fin n) ℂ),
        Matrix.trace X = 0 → Matrix.trace Y = 0 → Matrix.trace Z = 0 →
        anti2CubicSymTrace X Y Z = ((n : ℂ) - 4) * Matrix.trace (X * (Y * Z + Z * Y)) ∧
        conjFundCubicSymTrace X Y Z = -Matrix.trace (X * (Y * Z + Z * Y))) ∧
     (∀ (X Y Z : Matrix (Fin 5) (Fin 5) ℂ),
        Matrix.trace X = 0 → Matrix.trace Y = 0 → Matrix.trace Z = 0 →
        anti2CubicSymTrace X Y Z + conjFundCubicSymTrace X Y Z = 0) ∧
     (su5WitX * su5WitY ≠ su5WitY * su5WitX ∧
      anti2CubicSymTrace su5WitX su5WitY su5WitZ = 2 ∧
      conjFundCubicSymTrace su5WitX su5WitY su5WitZ = -2 ∧
      (1 : ℕ) % 2 = 1 ∧ (2 : ℕ) % 2 = 0 ∧
      (∑ f : Fin 16, Work.Base.Spin10.su2Weight f) = 8)) := by
  refine ⟨fun n P dP hP hdP => proj_deriv_offdiag P dP hP hdP,
    fun n P dμP dνP g Xμ Xν hP hPH hA hB hg => berryCurv_properties P dμP dνP g Xμ Xν hP hPH hA hB hg,
    ⟨fun n X Y Z hX hY hZ => anti2_cubic_sym_formula X Y Z hX hY hZ, ?_, ?_⟩⟩
  · intro X Y Z hX hY hZ
    obtain ⟨hA, hC⟩ := anti2_cubic_sym_formula X Y Z hX hY hZ
    rw [hA, hC]; norm_num
  · obtain ⟨_, _, _, hNC, h10, h5b⟩ := su5_noncommuting_witness
    exact ⟨hNC, h10, h5b, by decide, by decide, Work.Base.Spin10.witten_su2_doublets⟩

/-! ## Section 5: Davis-Kahan Spectral-Gap Projector Continuity & 2-Level Spectral-Flow Jump -/

/-- Hermitian operator built from unitary eigenbasis `U` and real spectrum `ev`. -/
def hermFromEigs {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ev : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ

/-- Positive spectral projector `P_+(H)` built from unitary eigenbasis `U` and real spectrum `ev`. -/
noncomputable def posProjFromEigs {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ev : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U * Matrix.diagonal (fun i => if 0 < ev i then (1 : ℂ) else 0) * Uᴴ

/-- Squared Euclidean norm `‖v‖_2^2 = ∑ |v_i|^2` of a complex vector. -/
def vecNormSqC {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, Complex.normSq (v i)

/-- Explicit 2-level spectral-flow family `H(t) = diag(1 - 2t, 2t - 1)`. -/
def flowHam2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 - 2 * t : ℂ), 0; 0, (2 * t - 1 : ℂ)]

/-- Positive spectral projector of `flowHam2 t` away from the crossing `t = 1/2`. -/
noncomputable def flowProj2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if t < 1 / 2 then !![1, 0; 0, 0] else !![0, 0; 0, 1]

private theorem re_sq_add_im_sq_eq_normSq_local (z : ℂ) :
    z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by
  rw [Complex.normSq_apply]; ring

private theorem frobSqC_conj_unitary_both {n : ℕ} (U V A : Matrix (Fin n) (Fin n) ℂ)
    (hUL : U * Uᴴ = 1) (hVR : V * Vᴴ = 1) :
    frobSqC (Uᴴ * A * V) = frobSqC A := by
  have hUAdj : (Uᴴ)ᴴ * Uᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  have h1 := Work.Base.LA.frobSqC_mul_left_unitary (Uᴴ) A hUAdj
  have h2 := Work.Base.LA.frobSqC_mul_right_unitary (Uᴴ * A) V hVR
  rw [h2, h1]

private theorem davis_kahan_frob_bound {n : ℕ}
    (U0 U1 : Matrix (Fin n) (Fin n) ℂ) (lam mu : Fin n → ℝ) (Δ : ℝ)
    (hU0 : U0ᴴ * U0 = 1) (hU0R : U0 * U0ᴴ = 1)
    (hU1 : U1ᴴ * U1 = 1) (hU1R : U1 * U1ᴴ = 1) (hΔ : 0 < Δ)
    (hGap0 : ∀ i : Fin n, Δ ≤ |lam i|) (hGap1 : ∀ j : Fin n, Δ ≤ |mu j|) :
    4 * Δ ^ 2 * frobSqC (posProjFromEigs U1 mu - posProjFromEigs U0 lam) ≤
      frobSqC (hermFromEigs U1 mu - hermFromEigs U0 lam) ∧
    frobSqC (posProjFromEigs U1 mu - posProjFromEigs U0 lam) ≤
      frobSqC (hermFromEigs U1 mu - hermFromEigs U0 lam) / (4 * Δ ^ 2) := by
  set W := U1ᴴ * U0
  set Dp1 := Matrix.diagonal (fun i : Fin n => if 0 < mu i then (1 : ℂ) else 0)
  set Dp0 := Matrix.diagonal (fun j : Fin n => if 0 < lam j then (1 : ℂ) else 0)
  set Dh1 := Matrix.diagonal (fun i : Fin n => (mu i : ℂ))
  set Dh0 := Matrix.diagonal (fun j : Fin n => (lam j : ℂ))
  have hRotP : U1ᴴ * (posProjFromEigs U1 mu - posProjFromEigs U0 lam) * U0 =
      Dp1 * W - W * Dp0 := by
    unfold posProjFromEigs
    simp only [mul_sub, sub_mul, Matrix.mul_assoc]
    rw [show U1ᴴ * (U1 * (Dp1 * (U1ᴴ * U0))) = (U1ᴴ * U1) * Dp1 * (U1ᴴ * U0) by
        simp only [Matrix.mul_assoc],
      hU1, Matrix.one_mul,
      show U1ᴴ * (U0 * (Dp0 * (U0ᴴ * U0))) = (U1ᴴ * U0) * Dp0 * (U0ᴴ * U0) by
        simp only [Matrix.mul_assoc],
      hU0, Matrix.mul_one]
  have hRotH : U1ᴴ * (hermFromEigs U1 mu - hermFromEigs U0 lam) * U0 =
      Dh1 * W - W * Dh0 := by
    unfold hermFromEigs
    simp only [mul_sub, sub_mul, Matrix.mul_assoc]
    rw [show U1ᴴ * (U1 * (Dh1 * (U1ᴴ * U0))) = (U1ᴴ * U1) * Dh1 * (U1ᴴ * U0) by
        simp only [Matrix.mul_assoc],
      hU1, Matrix.one_mul,
      show U1ᴴ * (U0 * (Dh0 * (U0ᴴ * U0))) = (U1ᴴ * U0) * Dh0 * (U0ᴴ * U0) by
        simp only [Matrix.mul_assoc],
      hU0, Matrix.mul_one]
  have hFrobP : frobSqC (posProjFromEigs U1 mu - posProjFromEigs U0 lam) =
      frobSqC (Dp1 * W - W * Dp0) := by
    rw [← hRotP, frobSqC_conj_unitary_both U1 U0 _ hU1R hU0R]
  have hFrobH : frobSqC (hermFromEigs U1 mu - hermFromEigs U0 lam) =
      frobSqC (Dh1 * W - W * Dh0) := by
    rw [← hRotH, frobSqC_conj_unitary_both U1 U0 _ hU1R hU0R]
  have hMain : 4 * Δ ^ 2 * frobSqC (Dp1 * W - W * Dp0) ≤ frobSqC (Dh1 * W - W * Dh0) := by
    unfold frobSqC
    simp_rw [re_sq_add_im_sq_eq_normSq_local]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simp only [Matrix.sub_apply, Dp1, Dp0, Dh1, Dh0, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hEntryP :
        Complex.normSq ((if 0 < mu i then (1 : ℂ) else 0) * W i j -
          W i j * (if 0 < lam j then (1 : ℂ) else 0)) =
        (if (0 < mu i) ↔ (0 < lam j) then 0 else 1) * Complex.normSq (W i j) := by
      by_cases hi : 0 < mu i <;> by_cases hj : 0 < lam j <;>
        simp [hi, hj]
    have hEntryH :
        Complex.normSq ((mu i : ℂ) * W i j - W i j * (lam j : ℂ)) =
        (mu i - lam j) ^ 2 * Complex.normSq (W i j) := by
      have hFac : (mu i : ℂ) * W i j - W i j * (lam j : ℂ) = ((mu i - lam j : ℝ) : ℂ) * W i j := by
        push_cast; ring
      rw [hFac, map_mul, Complex.normSq_ofReal, sq]
    rw [hEntryP, hEntryH]
    have hWNN : 0 ≤ Complex.normSq (W i j) := Complex.normSq_nonneg _
    by_cases hi : 0 < mu i <;> by_cases hj : 0 < lam j
    · simp only [hi, hj, iff_self, ↓reduceIte, zero_mul, mul_zero]
      positivity
    · simp only [hi, hj, iff_false, not_true_eq_false, ↓reduceIte, one_mul]
      have hMuGe : Δ ≤ mu i := by
        have := hGap1 i; rwa [abs_of_pos hi] at this
      have hLamLe : lam j ≤ -Δ := by
        have hle : lam j ≤ 0 := le_of_not_gt hj
        have := hGap0 j; rw [abs_of_nonpos hle] at this; linarith
      have hDiff : 2 * Δ ≤ mu i - lam j := by linarith
      have hSq : 4 * Δ ^ 2 ≤ (mu i - lam j) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hSq hWNN
    · simp only [hi, hj, iff_true, ↓reduceIte, one_mul]
      have hMuLe : mu i ≤ -Δ := by
        have hle : mu i ≤ 0 := le_of_not_gt hi
        have := hGap1 i; rw [abs_of_nonpos hle] at this; linarith
      have hLamGe : Δ ≤ lam j := by
        have := hGap0 j; rwa [abs_of_pos hj] at this
      have hDiff : 2 * Δ ≤ lam j - mu i := by linarith
      have hSq : 4 * Δ ^ 2 ≤ (mu i - lam j) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hSq hWNN
    · simp only [hi, hj, iff_self, ↓reduceIte, zero_mul, mul_zero]
      positivity
  rw [hFrobP, hFrobH]
  refine ⟨hMain, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem mulVec_normSq_le_frobSqC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    vecNormSqC (A *ᵥ v) ≤ frobSqC A * vecNormSqC v := by
  unfold vecNormSqC frobSqC
  simp_rw [re_sq_add_im_sq_eq_normSq_local]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hCS : ∀ (x y : Fin n → ℂ),
      Complex.normSq (∑ j : Fin n, x j * y j) ≤
      (∑ j : Fin n, Complex.normSq (x j)) * (∑ j : Fin n, Complex.normSq (y j)) := by
    intro x y
    have hDiff :
        (∑ j : Fin n, Complex.normSq (x j)) * (∑ k : Fin n, Complex.normSq (y k)) -
        Complex.normSq (∑ j : Fin n, x j * y j) =
        (1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
          Complex.normSq (x j * star (y k) - x k * star (y j)) := by
      have hNormSum : Complex.normSq (∑ j : Fin n, x j * y j) =
          (∑ j : Fin n, ∑ k : Fin n, (x j * y j) * star (x k * y k)).re := by
        have hEq : ((Complex.normSq (∑ j : Fin n, x j * y j) : ℝ) : ℂ) =
            (∑ j : Fin n, x j * y j) * star (∑ k : Fin n, x k * y k) := by
          rw [Complex.star_def, Complex.mul_conj]
        have hRe := congrArg Complex.re hEq
        simp only [Complex.ofReal_re] at hRe
        rw [hRe, star_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      have hTerm : ∀ j k : Fin n,
          Complex.normSq (x j * star (y k) - x k * star (y j)) =
          Complex.normSq (x j) * Complex.normSq (y k) +
          Complex.normSq (x k) * Complex.normSq (y j) -
          ((x j * y j) * star (x k * y k)).re -
          ((x k * y k) * star (x j * y j)).re := by
        intro j k
        have hEq : ((Complex.normSq (x j * star (y k) - x k * star (y j)) : ℝ) : ℂ) =
            (x j * star (y k) - x k * star (y j)) * star (x j * star (y k) - x k * star (y j)) := by
          rw [Complex.star_def, Complex.mul_conj]
        have hRe := congrArg Complex.re hEq
        simp only [Complex.ofReal_re] at hRe
        rw [hRe]
        have hAlg : (x j * star (y k) - x k * star (y j)) *
            star (x j * star (y k) - x k * star (y j)) =
            (x j * star (x j)) * (y k * star (y k)) +
            (x k * star (x k)) * (y j * star (y j)) -
            (x j * y j) * star (x k * y k) -
            (x k * y k) * star (x j * y j) := by
          simp only [star_sub, star_mul', star_star]
          ring
        rw [hAlg]
        simp only [Complex.sub_re, Complex.add_re, Complex.star_def, Complex.mul_conj,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      simp only [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hSwap1 : (∑ j : Fin n, ∑ k : Fin n, Complex.normSq (x k) * Complex.normSq (y j)) =
          (∑ j : Fin n, ∑ k : Fin n, Complex.normSq (x j) * Complex.normSq (y k)) := by
        rw [Finset.sum_comm]
      have hSwap2 : (∑ j : Fin n, ∑ k : Fin n, ((x k * y k) * star (x j * y j)).re) =
          (∑ j : Fin n, ∑ k : Fin n, ((x j * y j) * star (x k * y k)).re) := by
        rw [Finset.sum_comm]
      have hProd : (∑ j : Fin n, Complex.normSq (x j)) * (∑ k : Fin n, Complex.normSq (y k)) =
          ∑ j : Fin n, ∑ k : Fin n, Complex.normSq (x j) * Complex.normSq (y k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      rw [hSwap1, hSwap2, hProd, hNormSum]
      simp only [Complex.re_sum]
      ring
    have hNN : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
        Complex.normSq (x j * star (y k) - x k * star (y j)) := by
      apply mul_nonneg (by norm_num)
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    linarith
  simpa [Matrix.mulVec, dotProduct] using hCS (fun j => A i j) v

private theorem proj_overlap_lower_bound {n : ℕ} (P0 P1 : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) (hP1Sq : P1 * P1 = P1) (hP1H : P1ᴴ = P1) (hv : P0 *ᵥ v = v) :
    (1 - frobSqC (P1 - P0)) * vecNormSqC v ≤ vecNormSqC (P1 *ᵥ v) := by
  have hPyth : vecNormSqC (P1 *ᵥ v) + vecNormSqC ((1 - P1) *ᵥ v) = vecNormSqC v := by
    have hOrth : (∑ i : Fin n, star ((P1 *ᵥ v) i) * (((1 - P1) *ᵥ v) i)) = 0 := by
      have hPQ : P1ᴴ * (1 - P1) = 0 := by rw [hP1H, mul_sub, Matrix.mul_one, hP1Sq, sub_self]
      have hDot : dotProduct (star (P1 *ᵥ v)) ((1 - P1) *ᵥ v) =
          dotProduct (star v) ((P1ᴴ * (1 - P1)) *ᵥ v) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec]
      simpa [dotProduct, hPQ] using hDot
    have hSum : ∀ i : Fin n, (P1 *ᵥ v) i + ((1 - P1) *ᵥ v) i = v i := by
      intro i
      have hMat : P1 *ᵥ v + (1 - P1) *ᵥ v = v := by
        rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
      exact congrFun hMat i
    have hId : ((vecNormSqC v : ℝ) : ℂ) =
        ((vecNormSqC (P1 *ᵥ v) : ℝ) : ℂ) + ((vecNormSqC ((1 - P1) *ᵥ v) : ℝ) : ℂ) +
        (∑ i : Fin n, star ((P1 *ᵥ v) i) * (((1 - P1) *ᵥ v) i)) +
        star (∑ i : Fin n, star ((P1 *ᵥ v) i) * (((1 - P1) *ᵥ v) i)) := by
      unfold vecNormSqC
      push_cast
      simp only [← Complex.mul_conj, ← Complex.star_def, star_sum, star_mul', star_star,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hSum i]
      simp only [star_add]
      ring
    rw [hOrth, star_zero, add_zero, add_zero] at hId
    have hRe := congrArg Complex.re hId
    simp only [Complex.add_re, Complex.ofReal_re] at hRe
    linarith
  have hEq : (1 - P1) *ᵥ v = -((P1 - P0) *ᵥ v) := by
    calc (1 - P1) *ᵥ v = v - P1 *ᵥ v := by simp [Matrix.sub_mulVec]
      _ = P0 *ᵥ v - P1 *ᵥ v := by rw [hv]
      _ = -((P1 - P0) *ᵥ v) := by simp [Matrix.sub_mulVec]
  have hNeg : vecNormSqC (-((P1 - P0) *ᵥ v)) = vecNormSqC ((P1 - P0) *ᵥ v) := by
    unfold vecNormSqC
    refine Finset.sum_congr rfl fun i _ => by simp
  have hBnd := mulVec_normSq_le_frobSqC (P1 - P0) v
  rw [hEq, hNeg] at hPyth
  nlinarith

/-- Theorem 5 (Exact Davis-Kahan Spectral-Gap Projector Continuity Bound, Chiral Overlap Basis
    Transport Invertibility, and 2-Level Spectral-Flow Discontinuous `±π` Jump):
    1. For any `n : ℕ` and any two gapped Hermitian operators `H_0, H_1` (`|λ_i|, |μ_j| ≥ Δ > 0`),
       the positive spectral projectors obey the sharp Davis-Kahan / Kato-resolvent Frobenius bound
       `‖P_+(H_1) - P_+(H_0)‖_F^2 ≤ ‖H_1 - H_0‖_F^2 / (4 Δ^2)` (constant `C = 1 / 2`).
    2. Whenever `‖H_1 - H_0‖_F^2 < 4 Δ^2`, every nonzero `v ∈ im P_+(H_0)` obeys
       `‖P_+(H_1) v‖_2^2 ≥ (1 - ‖P_+(H_1) - P_+(H_0)‖_F^2) ‖v‖_2^2 > 0`, ensuring invertible
       overlap-basis parallel transport and continuous determinant phase inside any gapped component.
    3. Contrasted with the 2-level spectral-flow witness `H(t) = diag(1 - 2t, 2t - 1)`: the gap
       collapses (`H(1/2) = 0`), `P_+(0)` and `P_+(1)` flip orthogonally (`P_+(1) P_+(0) = 0`,
       `‖P_+(1) - P_+(0)‖_F^2 = 2`), and the top eigenvalue flips sign `1 → 0 → -1` (`±π` phase jump).

    Scope: Sharp finite-dimensional Davis-Kahan Frobenius bound on positive spectral projectors,
    overlap-basis transport injectivity for `‖H_1 - H_0‖_F < 2 Δ`, and explicit 2-level crossing.
    Does not prove: Uniform volume-independent spectral gap of the lattice Hermitian Wilson-Dirac
    operator across arbitrary rough non-perturbative gauge configurations. -/
theorem thm_dncp_spectral_gap_projector_continuity_and_flow_jump :
    (∀ (n : ℕ) (U0 U1 : Matrix (Fin n) (Fin n) ℂ) (lam mu : Fin n → ℝ) (Δ : ℝ),
      U0ᴴ * U0 = 1 → U0 * U0ᴴ = 1 → U1ᴴ * U1 = 1 → U1 * U1ᴴ = 1 → 0 < Δ →
      (∀ i, Δ ≤ |lam i|) → (∀ j, Δ ≤ |mu j|) →
      4 * Δ ^ 2 * frobSqC (posProjFromEigs U1 mu - posProjFromEigs U0 lam) ≤
        frobSqC (hermFromEigs U1 mu - hermFromEigs U0 lam) ∧
      frobSqC (posProjFromEigs U1 mu - posProjFromEigs U0 lam) ≤
        frobSqC (hermFromEigs U1 mu - hermFromEigs U0 lam) / (4 * Δ ^ 2)) ∧
    (∀ (n : ℕ) (P0 P1 : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      P1 * P1 = P1 → P1ᴴ = P1 → P0 *ᵥ v = v →
      (1 - frobSqC (P1 - P0)) * vecNormSqC v ≤ vecNormSqC (P1 *ᵥ v) ∧
      (frobSqC (P1 - P0) < 1 → 0 < vecNormSqC v → 0 < vecNormSqC (P1 *ᵥ v))) ∧
    (flowHam2 (1 / 2) = 0 ∧
     flowHam2 0 0 0 = 1 ∧
     flowHam2 1 0 0 = -1 ∧
     flowProj2 1 * flowProj2 0 = 0 ∧
     frobSqC (flowProj2 1 - flowProj2 0) = 2) := by
  refine ⟨fun n U0 U1 lam mu Δ hU0 hU0R hU1 hU1R hΔ hG0 hG1 =>
      davis_kahan_frob_bound U0 U1 lam mu Δ hU0 hU0R hU1 hU1R hΔ hG0 hG1,
    ?_, ?_⟩
  · intro n P0 P1 v hP1Sq hP1H hv
    have hLow := proj_overlap_lower_bound P0 P1 v hP1Sq hP1H hv
    refine ⟨hLow, fun hLt hPos => ?_⟩
    have hProd : 0 < (1 - frobSqC (P1 - P0)) * vecNormSqC v := mul_pos (by linarith) hPos
    linarith
  · have hP0 : flowProj2 0 = !![1, 0; 0, 0] := by unfold flowProj2; norm_num
    have hP1 : flowProj2 1 = !![0, 0; 0, 1] := by unfold flowProj2; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [flowHam2]
    · simp [flowHam2]
    · simp [flowHam2]; norm_num
    · rw [hP1, hP0]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hP1, hP0]
      unfold frobSqC
      simp [Fin.sum_univ_two]
      norm_num

/-! ## Section 6: `Spin(7)` Cayley 4-Form SMG Symmetry Protection & Continuum Scope Boundary -/

/-- Exact binary dot product parity `v · x (mod 2)` on `𝔽_2^3 ≅ Fin 8`. -/
def f2Dot3 (v x : Fin 8) : ℕ :=
  ((v.val % 2) * (x.val % 2) +
   ((v.val / 2) % 2) * ((x.val / 2) % 2) +
   ((v.val / 4) % 2) * ((x.val / 4) % 2)) % 2

/-- Sign-flip automorphism `S_v(χ_x) = (-1)^{v · x} χ_x` for `v ∈ ℤ_2^3 ≅ Fin 8`. -/
def z2CubeSign (v x : Fin 8) : ℤ :=
  if f2Dot3 v x = 0 then 1 else -1

/-- Indicator of the `14` affine 2-planes of `𝔽_2^3` (the `14` weight-4 codewords of the extended
    Hamming `[8, 4, 4]` code supporting the `Spin(7)`-invariant Cayley 4-form `Φ`).
    Index `q = 2 * k + b` (`k ∈ 0..6` selects nonzero dual vector `v = k + 1`, `b ∈ {0, 1}` selects
    the plane `v · x ≡ b (mod 2)`). -/
def cayleyBlockMem (q : Fin 14) (x : Fin 8) : Bool :=
  let v : Fin 8 := ⟨q.val / 2 + 1, by omega⟩
  decide (f2Dot3 v x = q.val % 2)

/-- Weight-4 `[8, 4, 4]` Hamming stabilizer character table on `Fin 16` (`α ∈ 𝔽_2^4`):
    the `14` weight-4 terms correspond to the `14` vectors `c ∈ 𝔽_2^4 \ {0000, 1111}` (`1..14`). -/
def f2Dot4 (a b : Fin 16) : ℕ :=
  ((a.val % 2) * (b.val % 2) +
   ((a.val / 2) % 2) * ((b.val / 2) % 2) +
   ((a.val / 4) % 2) * ((b.val / 4) % 2) +
   ((a.val / 8) % 2) * ((b.val / 8) % 2)) % 2

/-- Exact eigenvalue multiplier `S(α) = ∑_{c = 1}^{14} (-1)^{α · c}` of `-H_Cayley / g` on
    stabilizer eigenstate `α ∈ Fin 16` (`E(α) = -g * cayleyEigCoeff α`). -/
def cayleyEigCoeff (α : Fin 16) : ℤ :=
  ∑ q : Fin 14,
    let c : Fin 16 := ⟨q.val + 1, by omega⟩
    if f2Dot4 α c = 0 then 1 else -1

/-- Fermion parity eigenvalue `Γ_9(α) = (-1)^{α · 15}` on stabilizer eigenstate `α ∈ Fin 16`. -/
def cayleyParity (α : Fin 16) : ℤ :=
  if f2Dot4 α ⟨15, by decide⟩ = 0 then 1 else -1

/-- Finite-volume coupled-model gap witness A: bulk gap persists at `14 g` uniformly in `L`. -/
noncomputable def bulkGapMaintained (g : ℝ) (_L : ℕ) : ℝ := 14 * g

/-- Finite-volume coupled-model gap witness B: single-site gap `14 g` at `L = 0`, collapsing
    as `14 g / (L + 1) → 0` in the thermodynamic limit. -/
noncomputable def bulkGapCollapsing (g : ℝ) (L : ℕ) : ℝ := (14 * g) / ((L : ℝ) + 1)

private theorem cayley_combinatorics_and_symmetries :
    (∀ q : Fin 14, ((List.finRange 8).countP (fun x => cayleyBlockMem q x)) = 4) ∧
    (∀ q1 q2 : Fin 14, q1 ≠ q2 →
      let inter := (List.finRange 8).countP (fun x => cayleyBlockMem q1 x && cayleyBlockMem q2 x)
      inter = 0 ∨ inter = 2) ∧
    (∀ v : Fin 8, ∀ q : Fin 14,
      (∏ x : Fin 8, if cayleyBlockMem q x then z2CubeSign v x else 1) = 1) ∧
    (∀ v : Fin 8, v ≠ 0 →
      (∑ x : Fin 8, z2CubeSign v x) = 0 ∧ (∏ x : Fin 8, z2CubeSign v x) = 1) ∧
    (∀ a b : Fin 8, a ≠ b → ∃ v : Fin 8, z2CubeSign v a * z2CubeSign v b = -1) ∧
    (((List.finRange 8).countP (fun v => decide (z2CubeSign v 0 * z2CubeSign v 1 = -1))) = 4) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem cayley_stabilizer_spectrum :
    cayleyEigCoeff 0 = 14 ∧
    (∀ α : Fin 16, α ≠ 0 → cayleyEigCoeff α ≤ 0) ∧
    ((List.finRange 16).countP (fun α => decide (cayleyEigCoeff α = 14))) = 1 ∧
    ((List.finRange 16).countP (fun α => decide (cayleyEigCoeff α = 0 ∧ cayleyParity α = -1))) = 8 ∧
    ((List.finRange 16).countP (fun α => decide (cayleyEigCoeff α = -2 ∧ cayleyParity α = 1))) = 7 ∧
    (∑ α : Fin 16, cayleyEigCoeff α) = 0 := by
  decide

/-- Theorem 6 (`Spin(7)` Cayley 4-Form SMG Symmetry Protection, Exact 28/28 Bilinear Vanishing,
    Stabilizer Spectrum, and Continuum Scope Boundary):
    1. All `14` affine-plane quadruples of `𝔽_2^3` have exact weight `4`, intersect pairwise in `0`
       or `2` indices (hence all `14` quartic operators commute), and are invariant under all `8`
       `SO(8) ∩ Spin(7)` sign-flip automorphisms `S_v ∈ ℤ_2^3`.
    2. Every one of the `28` distinct Majorana bilinear pairs `a ≠ b` is sign-flipped by at least
       one `S_v`, forcing `⟨χ_a χ_b⟩ = 0` identically in every `ℤ_2^3`-invariant state (whereas the
       symmetry-breaking mass term `i χ_0 χ_1` breaks `4/7` nontrivial `ℤ_2^3` symmetries).
    3. On the `16`-dimensional single-site Fock space, `H_Cayley = -g ∑ Q_q` has a unique symmetric
       even-parity ground state `E_0 = -14 g` (`1×`), an `8`-fold odd-parity spinor manifold
       `E_1 = 0` (exact gap `14 g > 0` for `g > 0`), a `7`-fold even-parity vector manifold
       `E_2 = +2 g`, and exact trace `0`.
    4. Continuum Scope Boundary: two volume-indexed gap sequences (`bulkGapMaintained`,
       `bulkGapCollapsing`) agree identically at finite single-site volume `L = 0` (`= 14 g > 0`),
       yet one maintains a uniform bulk gap `14 g > 0` while the other vanishes (`< ε` for large
       `L`), showing that finite-volume SMG gapping and gapped-orbit `D_4` overlap phase locality do
       not by themselves establish infinite-volume continuum 3+1D chiral gauge theory existence.

    Scope: Exact `[8, 4, 4]` affine-plane combinatorics, `ℤ_2^3`-forced vanishing of all `28`
    Majorana bilinear condensates, exact `16`-state single-site Cayley stabilizer spectrum, and an
    elementary two-sequence logical obstruction showing finite-volume gaps do not imply bulk gaps.
    Does not prove: Thermodynamic-limit persistence of a symmetric mass gap on multi-site 4D
    lattices or absence of propagator-zero/low-energy-mode obstructions in the continuum limit. -/
theorem thm_dncp_spin7_smg_symmetry_protection_and_continuum_scope_boundary :
    ((∀ q : Fin 14, ((List.finRange 8).countP (fun x => cayleyBlockMem q x)) = 4) ∧
     (∀ q1 q2 : Fin 14, q1 ≠ q2 →
       let inter := (List.finRange 8).countP (fun x => cayleyBlockMem q1 x && cayleyBlockMem q2 x)
       inter = 0 ∨ inter = 2) ∧
     (∀ v : Fin 8, ∀ q : Fin 14,
       (∏ x : Fin 8, if cayleyBlockMem q x then z2CubeSign v x else 1) = 1) ∧
     (∀ v : Fin 8, v ≠ 0 →
       (∑ x : Fin 8, z2CubeSign v x) = 0 ∧ (∏ x : Fin 8, z2CubeSign v x) = 1)) ∧
    ((∀ (E : Fin 8 → Fin 8 → ℝ),
        (∀ v a b : Fin 8, E a b = ((z2CubeSign v a * z2CubeSign v b : ℤ) : ℝ) * E a b) →
        ∀ a b : Fin 8, a ≠ b → E a b = 0) ∧
     ((List.finRange 8).countP (fun v => decide (z2CubeSign v 0 * z2CubeSign v 1 = -1))) = 4) ∧
    (cayleyEigCoeff 0 = 14 ∧
     (∀ α : Fin 16, α ≠ 0 → cayleyEigCoeff α ≤ 0) ∧
     (∀ g : ℝ, 0 < g → ∀ α : Fin 16, α ≠ 0 →
       -(g * (cayleyEigCoeff 0 : ℝ)) + 14 * g ≤ -(g * (cayleyEigCoeff α : ℝ))) ∧
     ((List.finRange 16).countP (fun α => decide (cayleyEigCoeff α = 14))) = 1 ∧
     ((List.finRange 16).countP (fun α => decide (cayleyEigCoeff α = 0 ∧ cayleyParity α = -1))) = 8 ∧
     ((List.finRange 16).countP (fun α => decide (cayleyEigCoeff α = -2 ∧ cayleyParity α = 1))) = 7 ∧
     (∑ α : Fin 16, cayleyEigCoeff α) = 0) ∧
    (∀ g : ℝ, 0 < g →
      bulkGapMaintained g 0 = 14 * g ∧
      bulkGapCollapsing g 0 = 14 * g ∧
      (∀ L : ℕ, 14 * g ≤ bulkGapMaintained g L) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L : ℕ, bulkGapCollapsing g L < ε)) := by
  obtain ⟨hWt, hInt, hInv, hSO8, hFlip, hMassBreak⟩ := cayley_combinatorics_and_symmetries
  obtain ⟨hE0, hELe, hC1, hC8, hC7, hTr⟩ := cayley_stabilizer_spectrum
  refine ⟨⟨hWt, hInt, hInv, hSO8⟩, ⟨?_, hMassBreak⟩, ⟨hE0, hELe, ?_, hC1, hC8, hC7, hTr⟩, ?_⟩
  · intro E hSym a b hab
    obtain ⟨v, hv⟩ := hFlip a b hab
    have hEq := hSym v a b
    rw [hv] at hEq
    norm_num at hEq
    linarith
  · intro g hg α hα
    have hLe : (cayleyEigCoeff α : ℝ) ≤ 0 := by exact_mod_cast hELe α hα
    rw [hE0]
    norm_num
    nlinarith
  · intro g hg
    refine ⟨rfl, by unfold bulkGapCollapsing; norm_num, fun _ => le_rfl, ?_⟩
    intro ε hε
    obtain ⟨L, hL⟩ := exists_nat_gt (14 * g / ε)
    refine ⟨L, ?_⟩
    unfold bulkGapCollapsing
    have hDen : 0 < (L : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hDen]
    have h1 : 14 * g < ε * (L : ℝ) := (div_lt_iff₀ hε).mp hL |> fun h => by linarith
    nlinarith

end D4NonAbelianCSAndChiralPhase
end Work
