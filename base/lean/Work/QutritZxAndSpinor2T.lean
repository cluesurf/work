module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Work.Base.BinaryTetrahedral

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Tetrahedral `2T ⊂ SU(2)` Spinor Algebra & Qutrit Weyl-Heisenberg / ZX Calculus

Scope: Two constructive exact algebraic theorems over `ℚ⁴`, `ℚ(ω)`, and `Matrix (Fin 3) (Fin 3) ℂ`:
(1) Exact unit Hurwitz quaternion algebra over `ℚ⁴` for the order-6 spinor generator
    `g = (1/2, 1/2, 1/2, 1/2) ∈ 2T`: unit norm `N(g) = 1`, exact square `g² = (-1/2, 1/2, 1/2, 1/2)`,
    exact `360°` spinor sign flip `g³ = (-1, 0, 0, 0)`, exact `720°` return `g⁶ = (1, 0, 0, 0)`,
    associativity and norm multiplicativity, exact `2:1` double-cover invariance
    `(-q) v (-q)⁻¹ = q v q⁻¹` (`2T → A₄ ⊂ SO(3)`), and order-3 cyclic rotation of pure imaginary
    3-vectors under `g v g⁻¹`;
(2) Exact qutrit Weyl-Heisenberg, Clifford, and ZX-calculus algebra over `ℤ[ω] ⊂ ℚ(ω)`
    (`ω² + ω + 1 = 0`) and its canonical complex `3 × 3` matrix embedding `Matrix (Fin 3) (Fin 3) ℂ`:
    explicit matrices `X` (cyclic shift `|k⟩ ↦ |k + 1 mod 3⟩`), `Z = diag(1, ω, ω²)`, unnormalized
    Fourier gate `H₃[j, k] = ω^{j k}`, and Clifford phase gate `S₃ = diag(1, 1, ω)`, proving
    `X³ = I`, `Z³ = I`, `S₃³ = I`, Weyl commutation `Z X = ω X Z`, ZX color-change
    `H₃ X H₃† = 3 Z`, Fourier orthogonality `H₃ H₃† = 3 I`, Fourier involution `H₃⁴ = 9 I`,
    and Clifford phase conjugation `S₃ X S₃† = X Z`.

Two public headline theorems:
1. `Work.QutritZxAndSpinor2T.thm_spinor2t_hurwitz_720_and_double_cover`
2. `Work.QutritZxAndSpinor2T.thm_qutrit_weyl_fourier_and_zx_color_change`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace QutritZxAndSpinor2T

open scoped Matrix

/-! ## Section 1: Exact Rational Hurwitz Quaternion Algebra over `ℚ⁴` (`2T → A₄ ⊂ SO(3)`) -/

/-- Exact rational quaternion `a + b i + c j + d k ∈ ℚ⁴`. -/
structure QuatQ where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq, Repr

/-- Multiplicative identity `1 = (1, 0, 0, 0) ∈ ℚ⁴`. -/
def qOne : QuatQ :=
  ⟨1, 0, 0, 0⟩

/-- Central spinor sign flip `-1 = (-1, 0, 0, 0) ∈ ℚ⁴`. -/
def qNegOne : QuatQ :=
  ⟨-1, 0, 0, 0⟩

/-- Order-6 Hurwitz spinor generator `g = (1/2, 1/2, 1/2, 1/2) ∈ 2T`. -/
def gSpinor : QuatQ :=
  ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

/-- Negation `-q` in `ℚ⁴`. -/
def qNeg (q : QuatQ) : QuatQ :=
  ⟨-q.a, -q.b, -q.c, -q.d⟩

/-- Quaternion conjugation `conj(a + bi + cj + dk) = a - bi - cj - dk`. -/
def qConj (q : QuatQ) : QuatQ :=
  ⟨q.a, -q.b, -q.c, -q.d⟩

/-- Rational scalar multiplication `s · q` on `ℚ⁴`. -/
def qScale (s : ℚ) (q : QuatQ) : QuatQ :=
  ⟨s * q.a, s * q.b, s * q.c, s * q.d⟩

/-- Squared Euclidean norm `N(q) = a² + b² + c² + d²`. -/
def qNormSq (q : QuatQ) : ℚ :=
  q.a * q.a + q.b * q.b + q.c * q.c + q.d * q.d

/-- Exact Hamilton product on `ℚ⁴`. -/
def qMul (p q : QuatQ) : QuatQ :=
  ⟨p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d,
   p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c,
   p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b,
   p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a⟩

/-- Exact quaternion inverse `q⁻¹ = conj(q) / N(q)` (equals `conj(q)` when `N(q) = 1`). -/
def qInv (q : QuatQ) : QuatQ :=
  qScale (qNormSq q)⁻¹ (qConj q)

/-- Exact non-negative integer power `q^n` in `ℚ⁴`. -/
def qPow (q : QuatQ) : ℕ → QuatQ
  | 0 => qOne
  | n + 1 => qMul (qPow q n) q

/-- Conjugation action `q v q⁻¹` on `ℚ⁴` realizing the double cover `SU(2) → SO(3)`. -/
def qActInv (q v : QuatQ) : QuatQ :=
  qMul (qMul q v) (qInv q)

/-- Unit conjugation action `q v conj(q)` on `ℚ⁴`. -/
def qActConj (q v : QuatQ) : QuatQ :=
  qMul (qMul q v) (qConj q)

/-- Exact associativity of Hamilton multiplication on `ℚ⁴`. -/
-- [helper]
theorem qMul_assoc (p q r : QuatQ) : qMul (qMul p q) r = qMul p (qMul q r) := by
  cases p
  cases q
  cases r
  simp only [qMul, QuatQ.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Exact Euler four-square norm multiplicativity `N(p q) = N(p) N(q)`. -/
-- [helper]
theorem qNormSq_mul (p q : QuatQ) : qNormSq (qMul p q) = qNormSq p * qNormSq q := by
  cases p
  cases q
  simp only [qNormSq, qMul]
  ring

/-- Negation preserves squared norm `N(-q) = N(q)`. -/
-- [helper]
theorem qNormSq_neg (q : QuatQ) : qNormSq (qNeg q) = qNormSq q := by
  cases q
  simp only [qNormSq, qNeg]
  ring

/-- Exact double-cover invariance `(-q) v (-q)⁻¹ = q v q⁻¹` for all `q, v ∈ ℚ⁴`. -/
-- [helper]
theorem qActInv_neg (q v : QuatQ) : qActInv (qNeg q) v = qActInv q v := by
  have hN : qNormSq (qNeg q) = qNormSq q := qNormSq_neg q
  cases q
  cases v
  simp only [qActInv, qInv, qScale, qConj, qNeg, qMul, QuatQ.mk.injEq] at hN ⊢
  rw [hN]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Exact unit double-cover invariance `(-q) v conj(-q) = q v conj(q)` for all `q, v ∈ ℚ⁴`. -/
-- [helper]
theorem qActConj_neg (q v : QuatQ) : qActConj (qNeg q) v = qActConj q v := by
  cases q
  cases v
  simp only [qActConj, qConj, qNeg, qMul, QuatQ.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem qPow_three (q : QuatQ) :
    qPow q 3 = qMul (qMul (qMul qOne q) q) q := rfl

private theorem qPow_six (q : QuatQ) :
    qPow q 6 = qMul (qMul (qMul (qPow q 3) q) q) q := rfl

/-- Theorem 1: The Hurwitz unit `g = (1/2, 1/2, 1/2, 1/2) ∈ 2T` has unit norm `N(g) = 1`,
square `g² = (-1/2, 1/2, 1/2, 1/2)`, `360°` spinor sign flip `g³ = (-1, 0, 0, 0)`, `720°` return
`g⁶ = (1, 0, 0, 0)`, exact double-cover invariance `(-q) v (-q)⁻¹ = q v q⁻¹`, and acts on pure
imaginary 3-vectors `(0, x, y, z)` as the order-3 cyclic rotation `(0, z, x, y) ∈ A₄ ⊂ SO(3)`. -/
theorem thm_spinor2t_hurwitz_720_and_double_cover :
    qNormSq gSpinor = 1 ∧
    qMul gSpinor gSpinor = ⟨-(1 / 2), 1 / 2, 1 / 2, 1 / 2⟩ ∧
    qPow gSpinor 3 = qNegOne ∧
    qPow gSpinor 6 = qOne ∧
    qPow gSpinor 3 ≠ qOne ∧
    (∀ q v : QuatQ, qActInv (qNeg q) v = qActInv q v) ∧
    (∀ q v : QuatQ, qActConj (qNeg q) v = qActConj q v) ∧
    (∀ x y z : ℚ, qActConj gSpinor ⟨0, x, y, z⟩ = ⟨0, z, x, y⟩) ∧
    (∀ x y z : ℚ, qActConj (qPow gSpinor 3) ⟨0, x, y, z⟩ = ⟨0, x, y, z⟩) := by
  have hg3 : qPow gSpinor 3 = qNegOne := by
    rw [qPow_three]
    simp only [qOne, qNegOne, qMul, gSpinor, QuatQ.mk.injEq]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨?_, ?_, hg3, ?_, ?_, qActInv_neg, qActConj_neg, ?_, ?_⟩
  · unfold qNormSq gSpinor
    norm_num
  · simp only [qMul, gSpinor, QuatQ.mk.injEq]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [qPow_six, hg3]
    simp only [qNegOne, qOne, qMul, gSpinor, QuatQ.mk.injEq]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro hEq
    rw [hg3] at hEq
    have hA := congrArg QuatQ.a hEq
    simp only [qNegOne, qOne] at hA
    norm_num at hA
  · intro x y z
    simp only [qActConj, qConj, qMul, gSpinor, QuatQ.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro x y z
    rw [hg3]
    simp only [qActConj, qConj, qNegOne, qMul, QuatQ.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

/-! ## Section 2: Exact Qutrit Weyl-Heisenberg / Clifford / ZX Algebra over `ℚ(ω)` & `ℂ` -/

/-- Exact cyclotomic field element `a + b ω ∈ ℚ(ω)` where `ω² + ω + 1 = 0`. -/
abbrev QOmega : Type := ℚ × ℚ

/-- Zero element `0 ∈ ℚ(ω)`. -/
def qoZero : QOmega := (0, 0)

/-- Multiplicative identity `1 ∈ ℚ(ω)`. -/
def qoOne : QOmega := (1, 0)

/-- Primitive cube root of unity `ω = (0, 1) ∈ ℚ(ω)`. -/
def qoOmega : QOmega := (0, 1)

/-- Conjugate cube root of unity `ω² = -1 - ω = (-1, -1) ∈ ℚ(ω)`. -/
def qoOmega2 : QOmega := (-1, -1)

/-- Exact addition in `ℚ(ω)`. -/
def qoAdd (x y : QOmega) : QOmega :=
  (x.1 + y.1, x.2 + y.2)

/-- Exact multiplication `(a + b ω)(c + d ω)` in `ℚ(ω)` using `ω² = -1 - ω`. -/
def qoMul (x y : QOmega) : QOmega :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Exact conjugation `conj(a + b ω) = (a - b) - b ω` in `ℚ(ω)`. -/
def qoConj (x : QOmega) : QOmega :=
  (x.1 - x.2, -x.2)

/-- Canonical ring inclusion `ℤ[ω] ↪ ℚ(ω)`. -/
def eisToQO (z : ℤ × ℤ) : QOmega :=
  ((z.1 : ℚ), (z.2 : ℚ))

private theorem eisToQO_add (x y : ℤ × ℤ) :
    eisToQO (Work.Base.BinaryTetrahedral.eisAdd x y) = qoAdd (eisToQO x) (eisToQO y) := by
  simp only [eisToQO, Work.Base.BinaryTetrahedral.eisAdd, qoAdd, Int.cast_add]

private theorem eisToQO_mul (x y : ℤ × ℤ) :
    eisToQO (Work.Base.BinaryTetrahedral.eisMul x y) = qoMul (eisToQO x) (eisToQO y) := by
  simp only [eisToQO, Work.Base.BinaryTetrahedral.eisMul, qoMul,
    Int.cast_sub, Int.cast_add, Int.cast_mul]

private theorem eisToQO_conj (z : ℤ × ℤ) :
    eisToQO (Work.Base.BinaryTetrahedral.eisConj z) = qoConj (eisToQO z) := by
  simp only [eisToQO, Work.Base.BinaryTetrahedral.eisConj, qoConj,
    Int.cast_sub, Int.cast_neg]

/-- Exact `3 × 3` matrix over `ℤ[ω]`. -/
abbrev EMat3 : Type := Fin 3 → Fin 3 → ℤ × ℤ

/-- `3 × 3` identity matrix over `ℤ[ω]`. -/
def eMat3Id : EMat3 := fun i j => if i = j then (1, 0) else (0, 0)

/-- `3 × 3` matrix multiplication over `ℤ[ω]`. -/
def eMat3Mul (A B : EMat3) : EMat3 := fun i j =>
  Work.Base.BinaryTetrahedral.eisAdd
    (Work.Base.BinaryTetrahedral.eisAdd
      (Work.Base.BinaryTetrahedral.eisMul (A i 0) (B 0 j))
      (Work.Base.BinaryTetrahedral.eisMul (A i 1) (B 1 j)))
    (Work.Base.BinaryTetrahedral.eisMul (A i 2) (B 2 j))

/-- `3 × 3` conjugate transpose over `ℤ[ω]`. -/
def eMat3Dag (A : EMat3) : EMat3 := fun i j =>
  Work.Base.BinaryTetrahedral.eisConj (A j i)

/-- `3 × 3` scalar multiplication by `c ∈ ℤ[ω]`. -/
def eMat3Scale (c : ℤ × ℤ) (A : EMat3) : EMat3 := fun i j =>
  Work.Base.BinaryTetrahedral.eisMul c (A i j)

/-- Exact qutrit cyclic shift `X` (`|k⟩ ↦ |k + 1 mod 3⟩`) over `ℤ[ω]`. -/
def eMat3X : EMat3 :=
  ![![(0, 0), (0, 0), (1, 0)],
    ![(1, 0), (0, 0), (0, 0)],
    ![(0, 0), (1, 0), (0, 0)]]

/-- Exact qutrit clock gate `Z = diag(1, ω, ω²)` over `ℤ[ω]`. -/
def eMat3Z : EMat3 :=
  ![![(1, 0), (0, 0), (0, 0)],
    ![(0, 0), (0, 1), (0, 0)],
    ![(0, 0), (0, 0), (-1, -1)]]

/-- Exact unnormalized qutrit Fourier matrix `H₃[j, k] = ω^{j k}` over `ℤ[ω]`. -/
def eMat3H3 : EMat3 :=
  ![![(1, 0), (1, 0),   (1, 0)],
    ![(1, 0), (0, 1),   (-1, -1)],
    ![(1, 0), (-1, -1), (0, 1)]]

/-- Exact qutrit Clifford phase gate `S₃ = diag(1, 1, ω)` over `ℤ[ω]`. -/
def eMat3S3 : EMat3 :=
  ![![(1, 0), (0, 0), (0, 0)],
    ![(0, 0), (1, 0), (0, 0)],
    ![(0, 0), (0, 0), (0, 1)]]

/-- Exact `3 × 3` matrix over `ℚ(ω)`. -/
abbrev QMat3 : Type := Fin 3 → Fin 3 → QOmega

/-- `3 × 3` identity matrix over `ℚ(ω)`. -/
def qMat3Id : QMat3 := fun i j => if i = j then qoOne else qoZero

/-- `3 × 3` matrix multiplication over `ℚ(ω)`. -/
def qMat3Mul (A B : QMat3) : QMat3 := fun i j =>
  qoAdd (qoAdd (qoMul (A i 0) (B 0 j)) (qoMul (A i 1) (B 1 j))) (qoMul (A i 2) (B 2 j))

/-- `3 × 3` conjugate transpose over `ℚ(ω)`. -/
def qMat3Dag (A : QMat3) : QMat3 := fun i j => qoConj (A j i)

/-- `3 × 3` scalar multiplication by `c ∈ ℚ(ω)`. -/
def qMat3Scale (c : QOmega) (A : QMat3) : QMat3 := fun i j => qoMul c (A i j)

/-- Lifts a `3 × 3` matrix from `ℤ[ω]` into `ℚ(ω)`. -/
def eMat3ToQ (A : EMat3) : QMat3 := fun i j => eisToQO (A i j)

/-- Exact qutrit shift `X` over `ℚ(ω)`. -/
def qMat3X : QMat3 := eMat3ToQ eMat3X

/-- Exact qutrit clock `Z = diag(1, ω, ω²)` over `ℚ(ω)`. -/
def qMat3Z : QMat3 := eMat3ToQ eMat3Z

/-- Exact unnormalized qutrit Fourier matrix `H₃` over `ℚ(ω)`. -/
def qMat3H3 : QMat3 := eMat3ToQ eMat3H3

/-- Exact qutrit Clifford phase gate `S₃ = diag(1, 1, ω)` over `ℚ(ω)`. -/
def qMat3S3 : QMat3 := eMat3ToQ eMat3S3

/-- Embeds a `3 × 3` matrix over `ℤ[ω]` into `Matrix (Fin 3) (Fin 3) ℂ`. -/
noncomputable def eMat3ToC (A : EMat3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => Work.Base.BinaryTetrahedral.eisToC (A i j)

/-- Complex `3 × 3` qutrit shift matrix `X`. -/
noncomputable def qutritX : Matrix (Fin 3) (Fin 3) ℂ := eMat3ToC eMat3X

/-- Complex `3 × 3` qutrit clock matrix `Z = diag(1, ω, ω²)`. -/
noncomputable def qutritZ : Matrix (Fin 3) (Fin 3) ℂ := eMat3ToC eMat3Z

/-- Complex `3 × 3` unnormalized qutrit Fourier matrix `H₃[j, k] = ω^{j k}`. -/
noncomputable def qutritH3 : Matrix (Fin 3) (Fin 3) ℂ := eMat3ToC eMat3H3

/-- Complex `3 × 3` qutrit Clifford phase matrix `S₃ = diag(1, 1, ω)`. -/
noncomputable def qutritS3 : Matrix (Fin 3) (Fin 3) ℂ := eMat3ToC eMat3S3

private theorem eMat3ToQ_id : eMat3ToQ eMat3Id = qMat3Id := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [eMat3ToQ, eMat3Id, qMat3Id, eisToQO, qoOne, qoZero]

private theorem eMat3ToQ_mul (A B : EMat3) :
    eMat3ToQ (eMat3Mul A B) = qMat3Mul (eMat3ToQ A) (eMat3ToQ B) := by
  funext i j
  simp only [eMat3ToQ, eMat3Mul, qMat3Mul, eisToQO_add, eisToQO_mul]

private theorem eMat3ToQ_dag (A : EMat3) :
    eMat3ToQ (eMat3Dag A) = qMat3Dag (eMat3ToQ A) := by
  funext i j
  simp only [eMat3ToQ, eMat3Dag, qMat3Dag, eisToQO_conj]

private theorem eMat3ToQ_scale (c : ℤ × ℤ) (A : EMat3) :
    eMat3ToQ (eMat3Scale c A) = qMat3Scale (eisToQO c) (eMat3ToQ A) := by
  funext i j
  simp only [eMat3ToQ, eMat3Scale, qMat3Scale, eisToQO_mul]

private theorem eMat3ToC_id : eMat3ToC eMat3Id = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eMat3ToC, eMat3Id, Work.Base.BinaryTetrahedral.eisToC]

private theorem eMat3ToC_mul (A B : EMat3) :
    eMat3ToC (eMat3Mul A B) = eMat3ToC A * eMat3ToC B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [eMat3ToC, Matrix.of_apply, eMat3Mul,
    Work.Base.BinaryTetrahedral.eisToC_add, Work.Base.BinaryTetrahedral.eisToC_mul]

private theorem eMat3ToC_dag (A : EMat3) :
    eMat3ToC (eMat3Dag A) = (eMat3ToC A)ᴴ := by
  ext i j
  simp only [eMat3ToC, eMat3Dag, Matrix.conjTranspose_apply, Matrix.of_apply,
    Work.Base.BinaryTetrahedral.eisToC_conj]

private theorem eMat3ToC_scale (c : ℤ × ℤ) (A : EMat3) :
    eMat3ToC (eMat3Scale c A) = Work.Base.BinaryTetrahedral.eisToC c • eMat3ToC A := by
  ext i j
  simp only [eMat3ToC, eMat3Scale, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Work.Base.BinaryTetrahedral.eisToC_mul]

private theorem eMat3X_cube : ∀ i j : Fin 3,
    eMat3Mul (eMat3Mul eMat3X eMat3X) eMat3X i j = eMat3Id i j := by
  decide

private theorem eMat3Z_cube : ∀ i j : Fin 3,
    eMat3Mul (eMat3Mul eMat3Z eMat3Z) eMat3Z i j = eMat3Id i j := by
  decide

private theorem eMat3S3_cube : ∀ i j : Fin 3,
    eMat3Mul (eMat3Mul eMat3S3 eMat3S3) eMat3S3 i j = eMat3Id i j := by
  decide

private theorem eMat3_weyl_comm : ∀ i j : Fin 3,
    eMat3Mul eMat3Z eMat3X i j = eMat3Scale (0, 1) (eMat3Mul eMat3X eMat3Z) i j := by
  decide

private theorem eMat3_zx_color_change : ∀ i j : Fin 3,
    eMat3Mul (eMat3Mul eMat3H3 eMat3X) (eMat3Dag eMat3H3) i j =
      eMat3Scale (3, 0) eMat3Z i j := by
  decide

private theorem eMat3_h3_unitary3 : ∀ i j : Fin 3,
    eMat3Mul eMat3H3 (eMat3Dag eMat3H3) i j = eMat3Scale (3, 0) eMat3Id i j := by
  decide

private theorem eMat3_h3_pow4 : ∀ i j : Fin 3,
    eMat3Mul (eMat3Mul (eMat3Mul eMat3H3 eMat3H3) eMat3H3) eMat3H3 i j =
      eMat3Scale (9, 0) eMat3Id i j := by
  decide

private theorem eMat3_s3_clifford : ∀ i j : Fin 3,
    eMat3Mul (eMat3Mul eMat3S3 eMat3X) (eMat3Dag eMat3S3) i j =
      eMat3Mul eMat3X eMat3Z i j := by
  decide

private theorem eMat3_eq_of_entry {A B : EMat3} (h : ∀ i j : Fin 3, A i j = B i j) : A = B := by
  funext i j
  exact h i j

/-- Theorem 2: Exact qutrit Weyl-Heisenberg, Clifford, and ZX-calculus identities over both
`ℚ(ω)` (`ω² + ω + 1 = 0`) and `Matrix (Fin 3) (Fin 3) ℂ`: `X³ = I`, `Z³ = I`, `S₃³ = I`, Weyl
commutation `Z X = ω X Z`, ZX color-change `H₃ X H₃† = 3 Z`, Fourier orthogonality `H₃ H₃† = 3 I`,
Fourier involution `H₃⁴ = 9 I`, and Clifford phase conjugation `S₃ X S₃† = X Z`. -/
theorem thm_qutrit_weyl_fourier_and_zx_color_change :
    qoAdd (qoAdd (qoMul qoOmega qoOmega) qoOmega) qoOne = qoZero ∧
    qoMul (qoMul qoOmega qoOmega) qoOmega = qoOne ∧
    qMat3Mul (qMat3Mul qMat3X qMat3X) qMat3X = qMat3Id ∧
    qMat3Mul (qMat3Mul qMat3Z qMat3Z) qMat3Z = qMat3Id ∧
    qMat3Mul qMat3Z qMat3X = qMat3Scale qoOmega (qMat3Mul qMat3X qMat3Z) ∧
    qMat3Mul (qMat3Mul qMat3H3 qMat3X) (qMat3Dag qMat3H3) = qMat3Scale (3, 0) qMat3Z ∧
    qMat3Mul (qMat3Mul (qMat3Mul qMat3H3 qMat3H3) qMat3H3) qMat3H3 = qMat3Scale (9, 0) qMat3Id ∧
    qutritX ^ 3 = 1 ∧
    qutritZ ^ 3 = 1 ∧
    qutritS3 ^ 3 = 1 ∧
    qutritZ * qutritX = Work.Base.BinaryTetrahedral.omegaC • (qutritX * qutritZ) ∧
    qutritH3 * qutritX * qutritH3ᴴ = (3 : ℂ) • qutritZ ∧
    qutritH3 * qutritH3ᴴ = (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    qutritH3 ^ 4 = (9 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    qutritS3 * qutritX * qutritS3ᴴ = qutritX * qutritZ := by
  have hX3 : eMat3Mul (eMat3Mul eMat3X eMat3X) eMat3X = eMat3Id := eMat3_eq_of_entry eMat3X_cube
  have hZ3 : eMat3Mul (eMat3Mul eMat3Z eMat3Z) eMat3Z = eMat3Id := eMat3_eq_of_entry eMat3Z_cube
  have hS3 : eMat3Mul (eMat3Mul eMat3S3 eMat3S3) eMat3S3 = eMat3Id := eMat3_eq_of_entry eMat3S3_cube
  have hWeyl : eMat3Mul eMat3Z eMat3X = eMat3Scale (0, 1) (eMat3Mul eMat3X eMat3Z) :=
    eMat3_eq_of_entry eMat3_weyl_comm
  have hColor : eMat3Mul (eMat3Mul eMat3H3 eMat3X) (eMat3Dag eMat3H3) =
      eMat3Scale (3, 0) eMat3Z :=
    eMat3_eq_of_entry eMat3_zx_color_change
  have hH3Unit : eMat3Mul eMat3H3 (eMat3Dag eMat3H3) = eMat3Scale (3, 0) eMat3Id :=
    eMat3_eq_of_entry eMat3_h3_unitary3
  have hH3Pow4 : eMat3Mul (eMat3Mul (eMat3Mul eMat3H3 eMat3H3) eMat3H3) eMat3H3 =
      eMat3Scale (9, 0) eMat3Id :=
    eMat3_eq_of_entry eMat3_h3_pow4
  have hS3Conj : eMat3Mul (eMat3Mul eMat3S3 eMat3X) (eMat3Dag eMat3S3) =
      eMat3Mul eMat3X eMat3Z :=
    eMat3_eq_of_entry eMat3_s3_clifford
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [qoAdd, qoMul, qoOmega, qoOne, qoZero, Prod.mk.injEq]
    exact ⟨by norm_num, by norm_num⟩
  · simp only [qoMul, qoOmega, qoOne, Prod.mk.injEq]
    exact ⟨by norm_num, by norm_num⟩
  · have h := congrArg eMat3ToQ hX3
    rw [eMat3ToQ_mul, eMat3ToQ_mul, eMat3ToQ_id] at h
    exact h
  · have h := congrArg eMat3ToQ hZ3
    rw [eMat3ToQ_mul, eMat3ToQ_mul, eMat3ToQ_id] at h
    exact h
  · have h := congrArg eMat3ToQ hWeyl
    rw [eMat3ToQ_mul, eMat3ToQ_scale, eMat3ToQ_mul] at h
    have hQO : eisToQO (0, 1) = qoOmega := by simp [eisToQO, qoOmega]
    rw [hQO] at h
    exact h
  · have h := congrArg eMat3ToQ hColor
    rw [eMat3ToQ_mul, eMat3ToQ_mul, eMat3ToQ_dag, eMat3ToQ_scale] at h
    have hQ3 : eisToQO (3, 0) = ((3 : ℚ), (0 : ℚ)) := by simp [eisToQO]
    rw [hQ3] at h
    exact h
  · have h := congrArg eMat3ToQ hH3Pow4
    rw [eMat3ToQ_mul, eMat3ToQ_mul, eMat3ToQ_mul, eMat3ToQ_scale, eMat3ToQ_id] at h
    have hQ9 : eisToQO (9, 0) = ((9 : ℚ), (0 : ℚ)) := by simp [eisToQO]
    rw [hQ9] at h
    exact h
  · have h := congrArg eMat3ToC hX3
    rw [eMat3ToC_mul, eMat3ToC_mul, eMat3ToC_id] at h
    rw [pow_succ, pow_succ, pow_one]
    exact h
  · have h := congrArg eMat3ToC hZ3
    rw [eMat3ToC_mul, eMat3ToC_mul, eMat3ToC_id] at h
    rw [pow_succ, pow_succ, pow_one]
    exact h
  · have h := congrArg eMat3ToC hS3
    rw [eMat3ToC_mul, eMat3ToC_mul, eMat3ToC_id] at h
    rw [pow_succ, pow_succ, pow_one]
    exact h
  · have h := congrArg eMat3ToC hWeyl
    rw [eMat3ToC_mul, eMat3ToC_scale, eMat3ToC_mul] at h
    have hOmega : Work.Base.BinaryTetrahedral.eisToC (0, 1) =
        Work.Base.BinaryTetrahedral.omegaC := by
      simp [Work.Base.BinaryTetrahedral.eisToC]
    rw [hOmega] at h
    exact h
  · have h := congrArg eMat3ToC hColor
    rw [eMat3ToC_mul, eMat3ToC_mul, eMat3ToC_dag, eMat3ToC_scale] at h
    have h3 : Work.Base.BinaryTetrahedral.eisToC (3, 0) = (3 : ℂ) := by
      simp [Work.Base.BinaryTetrahedral.eisToC]
    rw [h3] at h
    exact h
  · have h := congrArg eMat3ToC hH3Unit
    rw [eMat3ToC_mul, eMat3ToC_dag, eMat3ToC_scale, eMat3ToC_id] at h
    have h3 : Work.Base.BinaryTetrahedral.eisToC (3, 0) = (3 : ℂ) := by
      simp [Work.Base.BinaryTetrahedral.eisToC]
    rw [h3] at h
    exact h
  · have h := congrArg eMat3ToC hH3Pow4
    rw [eMat3ToC_mul, eMat3ToC_mul, eMat3ToC_mul, eMat3ToC_scale, eMat3ToC_id] at h
    have h9 : Work.Base.BinaryTetrahedral.eisToC (9, 0) = (9 : ℂ) := by
      simp [Work.Base.BinaryTetrahedral.eisToC]
    rw [h9] at h
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    exact h
  · have h := congrArg eMat3ToC hS3Conj
    rw [eMat3ToC_mul, eMat3ToC_mul, eMat3ToC_dag, eMat3ToC_mul] at h
    exact h

end QutritZxAndSpinor2T
end Work
