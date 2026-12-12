module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Exact Cyclotomic Arithmetic (`ℤ[ω]`, `ℚ(ω)`, and `ℤ[ζ₉]`) Base Module

Canonical exact arithmetic for the Eisenstein rings `ℤ[ω]` and `ℚ(ω)` (`ω² + ω + 1 = 0`) and
the 9th cyclotomic integer ring `ℤ[ζ₉] ≅ ℤ[X] / (X⁶ + X³ + 1)`:
- Exact Eisenstein integer and rational addition, subtraction, multiplication, conjugation, and
  algebraic norm `N(a + b ω) = a² - a b + b²` with multiplicativity `N(x y) = N(x) N(y)`,
- Exact algebraic radicals `i / √3 = (ω - ω²) / 3` (`x² = -1/3`) and `i / √12 = (ω - ω²) / 6`
  (`x² = -1/12`) inside `ℚ(ω)`,
- Exact bare direction coin `a = (1 + ω) / 2`, `b = (1 - ω) / 2` with `|a|² = 1/4`, `|b|² = 3/4`,
  and exact orthogonality `a b* + b a* = 0`,
- Exact `ℤ[ζ₉]` multiplication and conjugation (`ζ₉ ↦ ζ₉⁸ = -ζ₉⁵ - ζ₉²`) proving `ζ₉³ = ω`,
  `Φ₉(ζ₉) = ζ₉⁶ + ζ₉³ + 1 = 0`, `ζ₉⁹ = 1`, and exact order `18` for the phase `-ζ₉⁵`.
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace Base
namespace Cyclotomic9

/-! ## Section 1: Exact Eisenstein Integers `ℤ[ω]` (`ℤ × ℤ`) -/

/-- Exact Eisenstein integer `a + b ω ∈ ℤ[ω]` with `ω² + ω + 1 = 0`. -/
abbrev EisInt : Type := ℤ × ℤ

/-- Additive identity `0 ∈ ℤ[ω]`. -/
def eisIntZero : EisInt := (0, 0)

/-- Multiplicative identity `1 ∈ ℤ[ω]`. -/
def eisIntOne : EisInt := (1, 0)

/-- Primitive cube root of unity `ω ∈ ℤ[ω]`. -/
def eisIntOmega : EisInt := (0, 1)

/-- Conjugate cube root of unity `ω² = -1 - ω ∈ ℤ[ω]`. -/
def eisIntOmegaSq : EisInt := (-1, -1)

/-- Exact addition in `ℤ[ω]`. -/
def eisIntAdd (x y : EisInt) : EisInt :=
  (x.1 + y.1, x.2 + y.2)

/-- Exact subtraction in `ℤ[ω]`. -/
def eisIntSub (x y : EisInt) : EisInt :=
  (x.1 - y.1, x.2 - y.2)

/-- Exact negation in `ℤ[ω]`. -/
def eisIntNeg (x : EisInt) : EisInt :=
  (-x.1, -x.2)

/-- Exact integer scaling in `ℤ[ω]`. -/
def eisIntScale (k : ℤ) (x : EisInt) : EisInt :=
  (k * x.1, k * x.2)

/-- Exact multiplication `(a + b ω)(c + d ω)` modulo `ω² + ω + 1 = 0`. -/
def eisIntMul (x y : EisInt) : EisInt :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Exact complex conjugation `conj(a + b ω) = (a - b) - b ω`. -/
def eisIntConj (x : EisInt) : EisInt :=
  (x.1 - x.2, -x.2)

/-- Exact Eisenstein algebraic norm `N(a + b ω) = a² - a b + b²`. -/
def eisIntNorm (x : EisInt) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Squaring relation `ω² = -1 - ω` in `ℤ[ω]`. -/
-- [helper]
theorem eisIntOmega_sq : eisIntMul eisIntOmega eisIntOmega = eisIntOmegaSq := by
  decide

/-- Minimal cyclotomic relation `ω² + ω + 1 = 0` in `ℤ[ω]`. -/
-- [helper]
theorem eisIntOmega_minpoly :
    eisIntAdd (eisIntAdd eisIntOmegaSq eisIntOmega) eisIntOne = eisIntZero := by
  decide

/-- Order-3 relation `ω³ = 1` in `ℤ[ω]`. -/
-- [helper]
theorem eisIntOmega_cube : eisIntMul eisIntOmegaSq eisIntOmega = eisIntOne := by
  decide

/-- Complex conjugation on `ℤ[ω]` is an involution. -/
-- [helper]
theorem eisIntConj_invol (x : EisInt) : eisIntConj (eisIntConj x) = x := by
  apply Prod.ext <;> dsimp only [eisIntConj] <;> ring

/-- Exact factorization `x * conj(x) = N(x)` in `ℤ[ω]`. -/
-- [helper]
theorem eisIntMul_conj (x : EisInt) : eisIntMul x (eisIntConj x) = (eisIntNorm x, 0) := by
  apply Prod.ext <;> dsimp only [eisIntMul, eisIntConj, eisIntNorm] <;> ring

/-- Exact multiplicativity of the Eisenstein integer norm `N(x * y) = N(x) * N(y)`. -/
-- [helper]
theorem eisIntNorm_mul (x y : EisInt) :
    eisIntNorm (eisIntMul x y) = eisIntNorm x * eisIntNorm y := by
  dsimp only [eisIntNorm, eisIntMul]
  ring

/-- Nonnegativity `0 ≤ N(x)` of the Eisenstein integer norm. -/
-- [helper]
theorem eisIntNorm_nonneg (x : EisInt) : 0 ≤ eisIntNorm x := by
  have h : 4 * eisIntNorm x = (2 * x.1 - x.2) * (2 * x.1 - x.2) + 3 * (x.2 * x.2) := by
    dsimp only [eisIntNorm]
    ring
  by_cases h1 : 0 ≤ 2 * x.1 - x.2 <;> by_cases h2 : 0 ≤ x.2 <;> nlinarith

/-! ## Section 2: Exact Eisenstein Rationals `ℚ(ω)` (`ℚ × ℚ`) -/

/-- Exact Eisenstein rational `a + b ω ∈ ℚ(ω)` with `ω² + ω + 1 = 0`. -/
abbrev EisRat : Type := ℚ × ℚ

/-- Additive identity `0 ∈ ℚ(ω)`. -/
def eisRatZero : EisRat := (0, 0)

/-- Multiplicative identity `1 ∈ ℚ(ω)`. -/
def eisRatOne : EisRat := (1, 0)

/-- Primitive cube root of unity `ω ∈ ℚ(ω)`. -/
def eisRatOmega : EisRat := (0, 1)

/-- Conjugate cube root of unity `ω² = -1 - ω ∈ ℚ(ω)`. -/
def eisRatOmegaSq : EisRat := (-1, -1)

/-- Exact addition in `ℚ(ω)`. -/
def eisRatAdd (x y : EisRat) : EisRat :=
  (x.1 + y.1, x.2 + y.2)

/-- Exact subtraction in `ℚ(ω)`. -/
def eisRatSub (x y : EisRat) : EisRat :=
  (x.1 - y.1, x.2 - y.2)

/-- Exact negation in `ℚ(ω)`. -/
def eisRatNeg (x : EisRat) : EisRat :=
  (-x.1, -x.2)

/-- Exact rational scaling in `ℚ(ω)`. -/
def eisRatScale (q : ℚ) (x : EisRat) : EisRat :=
  (q * x.1, q * x.2)

/-- Exact multiplication `(a + b ω)(c + d ω)` modulo `ω² + ω + 1 = 0` in `ℚ(ω)`. -/
def eisRatMul (x y : EisRat) : EisRat :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Exact complex conjugation `conj(a + b ω) = (a - b) - b ω` in `ℚ(ω)`. -/
def eisRatConj (x : EisRat) : EisRat :=
  (x.1 - x.2, -x.2)

/-- Exact algebraic norm `N(a + b ω) = a² - a b + b²` on `ℚ(ω)`. -/
def eisRatNorm (x : EisRat) : ℚ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Commutativity of multiplication in `ℚ(ω)`. -/
-- [helper]
theorem eisRatMul_comm (x y : EisRat) : eisRatMul x y = eisRatMul y x := by
  apply Prod.ext <;> dsimp only [eisRatMul] <;> ring

/-- Associativity of multiplication in `ℚ(ω)`. -/
-- [helper]
theorem eisRatMul_assoc (x y z : EisRat) :
    eisRatMul (eisRatMul x y) z = eisRatMul x (eisRatMul y z) := by
  apply Prod.ext <;> dsimp only [eisRatMul] <;> ring

/-- Complex conjugation on `ℚ(ω)` is an involution. -/
-- [helper]
theorem eisRatConj_invol (x : EisRat) : eisRatConj (eisRatConj x) = x := by
  apply Prod.ext <;> dsimp only [eisRatConj] <;> ring

/-- Complex conjugation on `ℚ(ω)` is multiplicative. -/
-- [helper]
theorem eisRatConj_mul (x y : EisRat) :
    eisRatConj (eisRatMul x y) = eisRatMul (eisRatConj x) (eisRatConj y) := by
  apply Prod.ext <;> dsimp only [eisRatConj, eisRatMul] <;> ring

/-- Exact norm factorization `x * conj(x) = (N(x), 0)` in `ℚ(ω)`. -/
-- [helper]
theorem eisRatMul_conj (x : EisRat) : eisRatMul x (eisRatConj x) = (eisRatNorm x, 0) := by
  apply Prod.ext <;> dsimp only [eisRatMul, eisRatConj, eisRatNorm] <;> ring

/-- Exact multiplicativity of the rational Eisenstein norm `N(x * y) = N(x) * N(y)`. -/
theorem eisRatNorm_mul (x y : EisRat) :
    eisRatNorm (eisRatMul x y) = eisRatNorm x * eisRatNorm y := by
  dsimp only [eisRatNorm, eisRatMul]
  ring

/-- Nonnegativity `0 ≤ N(x)` of the rational Eisenstein norm. -/
-- [helper]
theorem eisRatNorm_nonneg (x : EisRat) : 0 ≤ eisRatNorm x := by
  have h : 4 * eisRatNorm x = (2 * x.1 - x.2) * (2 * x.1 - x.2) + 3 * (x.2 * x.2) := by
    dsimp only [eisRatNorm]
    ring
  by_cases h1 : 0 ≤ 2 * x.1 - x.2 <;> by_cases h2 : 0 ≤ x.2 <;> nlinarith

/-! ## Section 3: Exact Radicals `i / √3`, `i / √12` & Bare Direction Coin in `ℚ(ω)` -/

/-- Exact algebraic element `(ω - ω²) / 3 = i / √3` in `ℚ(ω)`. -/
def eisRatIOverSqrt3 : EisRat :=
  eisRatScale (1 / 3) (eisRatSub eisRatOmega eisRatOmegaSq)

/-- Exact algebraic element `(ω - ω²) / 6 = i / √12` in `ℚ(ω)`. -/
def eisRatIOverSqrt12 : EisRat :=
  eisRatScale (1 / 6) (eisRatSub eisRatOmega eisRatOmegaSq)

/-- Exact squaring identity `((ω - ω²) / 3)² = (-1/3, 0)` in `ℚ(ω)`. -/
theorem eisRatIOverSqrt3_sq :
    eisRatMul eisRatIOverSqrt3 eisRatIOverSqrt3 = (-(1 / 3 : ℚ), 0) := by
  apply Prod.ext <;>
    dsimp only [eisRatMul, eisRatIOverSqrt3, eisRatScale, eisRatSub, eisRatOmega, eisRatOmegaSq] <;>
    norm_num

/-- Exact squaring identity `((ω - ω²) / 6)² = (-1/12, 0)` in `ℚ(ω)`. -/
theorem eisRatIOverSqrt12_sq :
    eisRatMul eisRatIOverSqrt12 eisRatIOverSqrt12 = (-(1 / 12 : ℚ), 0) := by
  apply Prod.ext <;>
    dsimp only [eisRatMul, eisRatIOverSqrt12, eisRatScale, eisRatSub, eisRatOmega, eisRatOmegaSq] <;>
    norm_num

/-- Pure-imaginary conjugation identity `conj(i / √3) = -(i / √3)` in `ℚ(ω)`. -/
-- [helper]
theorem eisRatIOverSqrt3_conj :
    eisRatConj eisRatIOverSqrt3 = eisRatNeg eisRatIOverSqrt3 := by
  dsimp only [eisRatConj, eisRatNeg, eisRatIOverSqrt3, eisRatScale, eisRatSub,
    eisRatOmega, eisRatOmegaSq]
  exact Prod.ext (by norm_num) (by norm_num)

/-- Exact bare direction coin amplitude `a = (1 + ω) / 2 ∈ ℚ(ω)`. -/
def coinA : EisRat :=
  eisRatScale (1 / 2) (eisRatAdd eisRatOne eisRatOmega)

/-- Exact bare direction coin amplitude `b = (1 - ω) / 2 ∈ ℚ(ω)`. -/
def coinB : EisRat :=
  eisRatScale (1 / 2) (eisRatSub eisRatOne eisRatOmega)

/-- Exact squared modulus `|a|² = 1 / 4`. -/
theorem coinA_norm : eisRatNorm coinA = 1 / 4 := by
  dsimp only [eisRatNorm, coinA, eisRatScale, eisRatAdd, eisRatOne, eisRatOmega]
  norm_num

/-- Exact squared modulus `|b|² = 3 / 4`. -/
theorem coinB_norm : eisRatNorm coinB = 3 / 4 := by
  dsimp only [eisRatNorm, coinB, eisRatScale, eisRatSub, eisRatOne, eisRatOmega]
  norm_num

/-- Exact unitarity normalization `|a|² + |b|² = 1`. -/
theorem coin_norm_sum : eisRatNorm coinA + eisRatNorm coinB = 1 := by
  rw [coinA_norm, coinB_norm]
  norm_num

/-- Exact column orthogonality `a b* + b a* = 0` in `ℚ(ω)`. -/
theorem coin_orthogonal :
    eisRatAdd (eisRatMul coinA (eisRatConj coinB))
              (eisRatMul coinB (eisRatConj coinA)) = eisRatZero := by
  apply Prod.ext <;>
    dsimp only [eisRatAdd, eisRatMul, eisRatConj, eisRatZero, coinA, coinB,
      eisRatScale, eisRatSub, eisRatOne, eisRatOmega] <;>
    norm_num

/-- Combined unitarity summary for the bare direction coin `(a, b)` in `ℚ(ω)`. -/
theorem bare_direction_coin_unitary :
    eisRatNorm coinA = 1 / 4 ∧
    eisRatNorm coinB = 3 / 4 ∧
    eisRatNorm coinA + eisRatNorm coinB = 1 ∧
    eisRatAdd (eisRatMul coinA (eisRatConj coinB))
              (eisRatMul coinB (eisRatConj coinA)) = eisRatZero :=
  ⟨coinA_norm, coinB_norm, coin_norm_sum, coin_orthogonal⟩

/-! ## Section 4: Exact 9th Cyclotomic Ring `ℤ[ζ₉]` (`Fin 6 → ℤ` mod `Φ₉(X) = X⁶ + X³ + 1`) -/

/-- Exact element `∑_{k=0}^5 c_k ζ₉^k ∈ ℤ[ζ₉]` modulo `Φ₉(X) = X⁶ + X³ + 1`. -/
abbrev Cyc9Int : Type := Fin 6 → ℤ

/-- Additive identity `0 ∈ ℤ[ζ₉]`. -/
def cyc9Zero : Cyc9Int := fun _ => 0

/-- Multiplicative identity `1 ∈ ℤ[ζ₉]`. -/
def cyc9One : Cyc9Int :=
  fun i => match i.val with | 0 => 1 | _ => 0

/-- Negated identity `-1 ∈ ℤ[ζ₉]`. -/
def cyc9NegOne : Cyc9Int :=
  fun i => match i.val with | 0 => -1 | _ => 0

/-- Primitive 9th root of unity generator `ζ₉ ∈ ℤ[ζ₉]`. -/
def zeta9 : Cyc9Int :=
  fun i => match i.val with | 1 => 1 | _ => 0

/-- Embedded primitive cube root of unity `ω = ζ₉³ ∈ ℤ[ζ₉]`. -/
def cyc9Omega : Cyc9Int :=
  fun i => match i.val with | 3 => 1 | _ => 0

/-- Canonical ring embedding `ℤ[ω] ↪ ℤ[ζ₉]` via `ω ↦ ζ₉³`. -/
def cyc9FromEis (z : EisInt) : Cyc9Int :=
  fun i =>
    match i.val with
    | 0 => z.1
    | 3 => z.2
    | _ => 0

/-- Exact addition in `ℤ[ζ₉]`. -/
def cyc9Add (x y : Cyc9Int) : Cyc9Int :=
  fun i => x i + y i

/-- Exact subtraction in `ℤ[ζ₉]`. -/
def cyc9Sub (x y : Cyc9Int) : Cyc9Int :=
  fun i => x i - y i

/-- Exact negation in `ℤ[ζ₉]`. -/
def cyc9Neg (x : Cyc9Int) : Cyc9Int :=
  fun i => -x i

/-- Exact multiplication in `ℤ[ζ₉]` reduced modulo `Φ₉(X) = X⁶ + X³ + 1`
    (`X⁶ = -1 - X³`, `X⁷ = -X - X⁴`, `X⁸ = -X² - X⁵`, `X⁹ = 1`, `X¹⁰ = X`). -/
def cyc9Mul (x y : Cyc9Int) : Cyc9Int :=
  let p0 := x 0 * y 0
  let p1 := x 0 * y 1 + x 1 * y 0
  let p2 := x 0 * y 2 + x 1 * y 1 + x 2 * y 0
  let p3 := x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0
  let p4 := x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0
  let p5 := x 0 * y 5 + x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1 + x 5 * y 0
  let p6 := x 1 * y 5 + x 2 * y 4 + x 3 * y 3 + x 4 * y 2 + x 5 * y 1
  let p7 := x 2 * y 5 + x 3 * y 4 + x 4 * y 3 + x 5 * y 2
  let p8 := x 3 * y 5 + x 4 * y 4 + x 5 * y 3
  let p9 := x 4 * y 5 + x 5 * y 4
  let p10 := x 5 * y 5
  fun i =>
    match i.val with
    | 0 => p0 - p6 + p9
    | 1 => p1 - p7 + p10
    | 2 => p2 - p8
    | 3 => p3 - p6
    | 4 => p4 - p7
    | _ => p5 - p8

/-- Exact complex conjugation `ζ₉ ↦ ζ₉⁸ = -ζ₉⁵ - ζ₉²` on `ℤ[ζ₉]`. -/
def cyc9Conj (x : Cyc9Int) : Cyc9Int :=
  fun i =>
    match i.val with
    | 0 => x 0 - x 3
    | 1 => -x 2
    | 2 => -x 1
    | 3 => -x 3
    | 4 => x 5 - x 2
    | _ => x 4 - x 1

/-- Exact non-negative power in `ℤ[ζ₉]`. -/
def cyc9Pow (x : Cyc9Int) : ℕ → Cyc9Int
  | 0 => cyc9One
  | n + 1 => cyc9Mul (cyc9Pow x n) x

private theorem cyc9_ext {f g : Cyc9Int}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) : f = g := by
  funext ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private theorem f6_0 : (0 : Fin 6).val = 0 := rfl
private theorem f6_1 : (1 : Fin 6).val = 1 := rfl
private theorem f6_2 : (2 : Fin 6).val = 2 := rfl
private theorem f6_3 : (3 : Fin 6).val = 3 := rfl
private theorem f6_4 : (4 : Fin 6).val = 4 := rfl
private theorem f6_5 : (5 : Fin 6).val = 5 := rfl

/-- Left identity law `1 * x = x` in `ℤ[ζ₉]`. -/
-- [helper]
theorem cyc9Mul_one_left (x : Cyc9Int) : cyc9Mul cyc9One x = x := by
  apply cyc9_ext <;> (simp only [cyc9Mul, cyc9One, f6_0, f6_1, f6_2, f6_3, f6_4, f6_5]; ring)

/-- Commutativity of multiplication in `ℤ[ζ₉]`. -/
-- [helper]
theorem cyc9Mul_comm (x y : Cyc9Int) : cyc9Mul x y = cyc9Mul y x := by
  apply cyc9_ext <;> (simp only [cyc9Mul, f6_0, f6_1, f6_2, f6_3, f6_4, f6_5]; ring)

/-- Associativity of multiplication in `ℤ[ζ₉]`. -/
-- [helper]
theorem cyc9Mul_assoc (x y z : Cyc9Int) :
    cyc9Mul (cyc9Mul x y) z = cyc9Mul x (cyc9Mul y z) := by
  apply cyc9_ext <;> (simp only [cyc9Mul, f6_0, f6_1, f6_2, f6_3, f6_4, f6_5]; ring)

/-- Complex conjugation on `ℤ[ζ₉]` is an involution. -/
-- [helper]
theorem cyc9Conj_invol (x : Cyc9Int) : cyc9Conj (cyc9Conj x) = x := by
  apply cyc9_ext <;> (simp only [cyc9Conj, f6_0, f6_1, f6_2, f6_3, f6_4, f6_5]; ring)

/-- Complex conjugation on `ℤ[ζ₉]` is a multiplicative homomorphism. -/
-- [helper]
theorem cyc9Conj_mul (x y : Cyc9Int) :
    cyc9Conj (cyc9Mul x y) = cyc9Mul (cyc9Conj x) (cyc9Conj y) := by
  apply cyc9_ext <;> (simp only [cyc9Conj, cyc9Mul, f6_0, f6_1, f6_2, f6_3, f6_4, f6_5]; ring)

/-- The embedding `ℤ[ω] ↪ ℤ[ζ₉]` (`ω ↦ ζ₉³`) preserves multiplication. -/
-- [helper]
theorem cyc9FromEis_mul (x y : EisInt) :
    cyc9FromEis (eisIntMul x y) = cyc9Mul (cyc9FromEis x) (cyc9FromEis y) := by
  apply cyc9_ext <;> (simp only [cyc9FromEis, eisIntMul, cyc9Mul, f6_0, f6_1, f6_2, f6_3, f6_4, f6_5]; ring)

/-- Additive law for powers `x^(m + n) = x^m * x^n` in `ℤ[ζ₉]`. -/
-- [helper]
theorem cyc9Pow_add (x : Cyc9Int) (m n : ℕ) :
    cyc9Pow x (m + n) = cyc9Mul (cyc9Pow x m) (cyc9Pow x n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    change cyc9Pow x m = cyc9Mul (cyc9Pow x m) cyc9One
    rw [cyc9Mul_comm, cyc9Mul_one_left]
  | succ k ih =>
    rw [Nat.add_succ]
    change cyc9Mul (cyc9Pow x (m + k)) x = cyc9Mul (cyc9Pow x m) (cyc9Mul (cyc9Pow x k) x)
    rw [ih, cyc9Mul_assoc]

private def zeta9Basis2 : Cyc9Int := fun i => match i.val with | 2 => 1 | _ => 0
private def zeta9Basis4 : Cyc9Int := fun i => match i.val with | 4 => 1 | _ => 0
private def zeta9Basis5 : Cyc9Int := fun i => match i.val with | 5 => 1 | _ => 0
private def zeta9Basis6 : Cyc9Int := fun i => match i.val with | 0 => -1 | 3 => -1 | _ => 0
private def zeta9Basis7 : Cyc9Int := fun i => match i.val with | 1 => -1 | 4 => -1 | _ => 0
private def zeta9Basis8 : Cyc9Int := fun i => match i.val with | 2 => -1 | 5 => -1 | _ => 0

private theorem zeta9_pow1 : cyc9Pow zeta9 1 = zeta9 := by
  apply cyc9_ext <;> rfl

private theorem zeta9_pow2 : cyc9Pow zeta9 2 = zeta9Basis2 := by
  change cyc9Mul (cyc9Pow zeta9 1) zeta9 = zeta9Basis2
  rw [zeta9_pow1]
  apply cyc9_ext <;> rfl

/-- Exact cube identity `ζ₉³ = ω` in `ℤ[ζ₉]`. -/
theorem zeta9_cube_eq_omega : cyc9Pow zeta9 3 = cyc9Omega := by
  change cyc9Mul (cyc9Pow zeta9 2) zeta9 = cyc9Omega
  rw [zeta9_pow2]
  apply cyc9_ext <;> rfl

private theorem zeta9_pow4 : cyc9Pow zeta9 4 = zeta9Basis4 := by
  change cyc9Mul (cyc9Pow zeta9 3) zeta9 = zeta9Basis4
  rw [zeta9_cube_eq_omega]
  apply cyc9_ext <;> rfl

private theorem zeta9_pow5 : cyc9Pow zeta9 5 = zeta9Basis5 := by
  change cyc9Mul (cyc9Pow zeta9 4) zeta9 = zeta9Basis5
  rw [zeta9_pow4]
  apply cyc9_ext <;> rfl

private theorem zeta9_pow6 : cyc9Pow zeta9 6 = zeta9Basis6 := by
  change cyc9Mul (cyc9Pow zeta9 5) zeta9 = zeta9Basis6
  rw [zeta9_pow5]
  apply cyc9_ext <;> rfl

private theorem zeta9_pow7 : cyc9Pow zeta9 7 = zeta9Basis7 := by
  change cyc9Mul (cyc9Pow zeta9 6) zeta9 = zeta9Basis7
  rw [zeta9_pow6]
  apply cyc9_ext <;> rfl

private theorem zeta9_pow8 : cyc9Pow zeta9 8 = zeta9Basis8 := by
  change cyc9Mul (cyc9Pow zeta9 7) zeta9 = zeta9Basis8
  rw [zeta9_pow7]
  apply cyc9_ext <;> rfl

/-- Exact minimal cyclotomic polynomial identity `Φ₉(ζ₉) = ζ₉⁶ + ζ₉³ + 1 = 0`. -/
theorem zeta9_minpoly :
    cyc9Add (cyc9Add (cyc9Pow zeta9 6) (cyc9Pow zeta9 3)) cyc9One = cyc9Zero := by
  rw [zeta9_pow6, zeta9_cube_eq_omega]
  apply cyc9_ext <;> rfl

/-- Exact order-9 identity `ζ₉⁹ = 1` in `ℤ[ζ₉]`. -/
theorem zeta9_pow_nine : cyc9Pow zeta9 9 = cyc9One := by
  change cyc9Mul (cyc9Pow zeta9 8) zeta9 = cyc9One
  rw [zeta9_pow8]
  apply cyc9_ext <;> rfl

/-- Exact conjugation identity `conj(ζ₉) = ζ₉⁸ = -ζ₉⁵ - ζ₉²`. -/
theorem cyc9Conj_zeta9 : cyc9Conj zeta9 = cyc9Pow zeta9 8 := by
  rw [zeta9_pow8]
  apply cyc9_ext <;> rfl

/-- Exact 18th root of unity `z = -ζ₉⁵ = exp(iπ/9)` in `ℤ[ζ₉]`. -/
def mixerPhase : Cyc9Int :=
  fun i => match i.val with | 5 => -1 | _ => 0

private theorem mixerPhase_pow1 : cyc9Pow mixerPhase 1 = mixerPhase := by
  apply cyc9_ext <;> rfl

private theorem mixerPhase_sq : cyc9Pow mixerPhase 2 = zeta9 := by
  change cyc9Mul (cyc9Pow mixerPhase 1) mixerPhase = zeta9
  rw [mixerPhase_pow1]
  apply cyc9_ext <;> rfl

/-- Exact half-period identity `(-ζ₉⁵)⁹ = -1` in `ℤ[ζ₉]`. -/
theorem mixerPhase_pow_nine : cyc9Pow mixerPhase 9 = cyc9NegOne := by
  have h4 : cyc9Pow mixerPhase 4 = cyc9Pow zeta9 2 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, cyc9Pow_add, mixerPhase_sq, zeta9_pow2]
    apply cyc9_ext <;> rfl
  have h8 : cyc9Pow mixerPhase 8 = cyc9Pow zeta9 4 := by
    rw [show (8 : ℕ) = 4 + 4 by decide, cyc9Pow_add, h4, zeta9_pow2, zeta9_pow4]
    apply cyc9_ext <;> rfl
  rw [show (9 : ℕ) = 8 + 1 by decide, cyc9Pow_add, h8, zeta9_pow4, mixerPhase_pow1]
  apply cyc9_ext <;> rfl

/-- Exact order-18 identity `(-ζ₉⁵)¹⁸ = 1` in `ℤ[ζ₉]`. -/
theorem mixerPhase_pow_eighteen : cyc9Pow mixerPhase 18 = cyc9One := by
  rw [show (18 : ℕ) = 9 + 9 by decide, cyc9Pow_add, mixerPhase_pow_nine]
  apply cyc9_ext <;> rfl

end Cyclotomic9
end Base
end Work
