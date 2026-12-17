module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Cyclotomic Qutrit Synthesis over `ℤ[ζ₉][1/6]` and Ternary Golay Magic-State Distillation

Constructive formalization of exact qutrit unitary synthesis over the localized cyclotomic ring
`ℤ[ζ₉][1/6]`, denominator-exponent (`sde₆`) lower bounds on `T₃`-count, modular norm-equation
solvability obstructions, exact probability-1 qutrit amplitude amplification, and the exact
`[[11, 1, 5]]₃` ternary Golay magic-state distillation threshold:

1. `Work.CyclotomicQutritExactSynthesis.thm_work_cqe_sde_valuation_and_t3_count_lower_bound`
2. `Work.CyclotomicQutritExactSynthesis.thm_work_cqe_norm_equation_solvability_obstruction`
3. `Work.CyclotomicQutritExactSynthesis.thm_work_cqe_exact_probability_one_qutrit_amplification`
4. `Work.CyclotomicQutritExactSynthesis.thm_work_cqe_golay_11_1_5_magic_distillation_threshold`
5. `Work.CyclotomicQutritExactSynthesis.thm_work_cqe_master_certificate_and_scope_boundary`

All proofs are elementary and verified without `sorry`, `axiom`, or `native_decide`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace CyclotomicQutritExactSynthesis

open scoped Matrix

/-! ## Section 1: Exact Cyclotomic Ring `ℤ[ζ₉]` and `sde₆` Valuation Subadditivity -/

/-- Exact element of `ℤ[ζ₉] ≅ ℤ[x] / (x⁶ + x³ + 1)`, represented in the integral basis
`{1, ζ₉, ζ₉², ζ₉³, ζ₉⁴, ζ₉⁵}`. -/
@[ext]
structure Zeta9Int where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
deriving DecidableEq

/-- Zero in `ℤ[ζ₉]`. -/
def Zeta9Int.zero : Zeta9Int := ⟨0, 0, 0, 0, 0, 0⟩

/-- One in `ℤ[ζ₉]`. -/
def Zeta9Int.one : Zeta9Int := ⟨1, 0, 0, 0, 0, 0⟩

/-- Primitive 9th root of unity `ζ₉`. -/
def Zeta9Int.zeta : Zeta9Int := ⟨0, 1, 0, 0, 0, 0⟩

/-- Primitive 3rd root of unity `ω = ζ₉³`. -/
def Zeta9Int.omega : Zeta9Int := ⟨0, 0, 0, 1, 0, 0⟩

/-- Exact addition in `ℤ[ζ₉]`. -/
def Zeta9Int.add (a b : Zeta9Int) : Zeta9Int :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

/-- Exact subtraction in `ℤ[ζ₉]`. -/
def Zeta9Int.sub (a b : Zeta9Int) : Zeta9Int :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5⟩

/-- Exact multiplication in `ℤ[ζ₉]` modulo `Φ₉(x) = x⁶ + x³ + 1`. -/
def Zeta9Int.mul (a b : Zeta9Int) : Zeta9Int :=
  let r0 := a.c0 * b.c0
  let r1 := a.c0 * b.c1 + a.c1 * b.c0
  let r2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let r3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let r4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let r5 := a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0
  let r6 := a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1
  let r7 := a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2
  let r8 := a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3
  let r9 := a.c4 * b.c5 + a.c5 * b.c4
  let r10 := a.c5 * b.c5
  ⟨r0 - r6 + r9, r1 - r7 + r10, r2 - r8, r3 - r6, r4 - r7, r5 - r8⟩

/-- Exact complex conjugation `ζ₉ ↦ ζ₉⁸ = -ζ₉⁵ - ζ₉²` in `ℤ[ζ₉]`. -/
def Zeta9Int.conj (a : Zeta9Int) : Zeta9Int :=
  ⟨a.c0 - a.c3, -a.c2, -a.c1, -a.c3, a.c5 - a.c2, a.c4 - a.c1⟩

/-- Integer scalar multiplication on `ℤ[ζ₉]`. -/
def Zeta9Int.smul (s : ℤ) (a : Zeta9Int) : Zeta9Int :=
  ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3, s * a.c4, s * a.c5⟩

/-- Exact power in `ℤ[ζ₉]`. -/
def Zeta9Int.pow : Zeta9Int → ℕ → Zeta9Int
  | _, 0 => Zeta9Int.one
  | a, n + 1 => Zeta9Int.mul (Zeta9Int.pow a n) a

/-- Embedding of `ℤ[ζ₉]` into `ℂ` at any root `z : ℂ` of `Φ₉(z) = z⁶ + z³ + 1 = 0`. -/
def Zeta9Int.eval (z : ℂ) (a : Zeta9Int) : ℂ :=
  (a.c0 : ℂ) + (a.c1 : ℂ) * z + (a.c2 : ℂ) * z ^ 2 + (a.c3 : ℂ) * z ^ 3
    + (a.c4 : ℂ) * z ^ 4 + (a.c5 : ℂ) * z ^ 5

-- [helper]
lemma zeta9Int_zeta_pow_nine : Zeta9Int.pow Zeta9Int.zeta 9 = Zeta9Int.one := by
  decide

-- [helper]
lemma zeta9Int_cyclotomic_phi9 :
    Zeta9Int.add (Zeta9Int.add (Zeta9Int.pow Zeta9Int.zeta 6) (Zeta9Int.pow Zeta9Int.zeta 3))
      Zeta9Int.one = Zeta9Int.zero := by
  decide

-- [helper]
lemma zeta9Int_zeta_unit_modulus :
    Zeta9Int.mul Zeta9Int.zeta (Zeta9Int.conj Zeta9Int.zeta) = Zeta9Int.one := by
  decide

-- [helper]
lemma zeta9Int_omega_diff_sq :
    let d := Zeta9Int.sub Zeta9Int.omega (Zeta9Int.pow Zeta9Int.zeta 6)
    Zeta9Int.mul d d = Zeta9Int.smul (-3) Zeta9Int.one := by
  decide

-- [helper]
lemma zeta9Int_eval_add (z : ℂ) (a b : Zeta9Int) :
    Zeta9Int.eval z (Zeta9Int.add a b) = Zeta9Int.eval z a + Zeta9Int.eval z b := by
  simp only [Zeta9Int.eval, Zeta9Int.add, Int.cast_add]
  ring

-- [helper]
lemma zeta9Int_eval_mul (z : ℂ) (hz : z ^ 6 + z ^ 3 + 1 = 0) (a b : Zeta9Int) :
    Zeta9Int.eval z (Zeta9Int.mul a b) = Zeta9Int.eval z a * Zeta9Int.eval z b := by
  have hz6 : z ^ 6 = -z ^ 3 - 1 := by linear_combination hz
  have hz7 : z ^ 7 = -z ^ 4 - z := by linear_combination z * hz
  have hz8 : z ^ 8 = -z ^ 5 - z ^ 2 := by linear_combination z ^ 2 * hz
  have hz9 : z ^ 9 = 1 := by linear_combination (z ^ 3 - 1) * hz
  have hz10 : z ^ 10 = z := by linear_combination (z ^ 4 - z) * hz
  simp only [Zeta9Int.eval, Zeta9Int.mul, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination
    -(a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1 : ℂ) * hz
    -(a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2 : ℂ) * z * hz
    -(a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3 : ℂ) * z ^ 2 * hz
    -(a.c4 * b.c5 + a.c5 * b.c4 : ℂ) * (z ^ 3 - 1) * hz
    -(a.c5 * b.c5 : ℂ) * (z ^ 4 - z) * hz

/-- Predicate asserting that a `3 × 3` complex matrix `U` lies in `(1 / 6^k) M₃(ℤ[ζ₉])`,
i.e., `sde₆(U) ≤ k`. -/
def HasSdeBound (z : ℂ) (k : ℕ) (U : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ M : Matrix (Fin 3) (Fin 3) Zeta9Int,
    ∀ i j : Fin 3, (6 : ℂ) ^ k * U i j = Zeta9Int.eval z (M i j)

-- [helper]
lemma hasSdeBound_one (z : ℂ) : HasSdeBound z 0 (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  refine ⟨fun i j => if i = j then Zeta9Int.one else Zeta9Int.zero, ?_⟩
  intro i j
  by_cases h : i = j
  · subst h
    simp [Zeta9Int.eval, Zeta9Int.one]
  · simp [Matrix.one_apply_ne h, h, Zeta9Int.eval, Zeta9Int.zero]

-- [helper]
lemma hasSdeBound_mul (z : ℂ) (hz : z ^ 6 + z ^ 3 + 1 = 0)
    {k₁ k₂ : ℕ} {U V : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : HasSdeBound z k₁ U) (hV : HasSdeBound z k₂ V) :
    HasSdeBound z (k₁ + k₂) (U * V) := by
  rcases hU with ⟨MU, hMU⟩
  rcases hV with ⟨MV, hMV⟩
  refine ⟨fun i j =>
      Zeta9Int.add
        (Zeta9Int.add (Zeta9Int.mul (MU i 0) (MV 0 j)) (Zeta9Int.mul (MU i 1) (MV 1 j)))
        (Zeta9Int.mul (MU i 2) (MV 2 j)), ?_⟩
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  rw [zeta9Int_eval_add, zeta9Int_eval_add,
      zeta9Int_eval_mul z hz, zeta9Int_eval_mul z hz, zeta9Int_eval_mul z hz]
  rw [← hMU i 0, ← hMU i 1, ← hMU i 2, ← hMV 0 j, ← hMV 1 j, ← hMV 2 j]
  rw [pow_add]
  ring

-- [helper]
lemma hasSdeBound_listProd (z : ℂ) (hz : z ^ 6 + z ^ 3 + 1 = 0) :
    ∀ (L : List (Matrix (Fin 3) (Fin 3) ℂ)),
      (∀ B ∈ L, HasSdeBound z 1 B) → HasSdeBound z L.length L.prod
  | [], _ => hasSdeBound_one z
  | B :: rest, h => by
    simp only [List.length_cons, List.prod_cons]
    have hB : HasSdeBound z 1 B := h B List.mem_cons_self
    have hRest : HasSdeBound z rest.length rest.prod :=
      hasSdeBound_listProd z hz rest (fun C hC => h C (List.mem_cons_of_mem B hC))
    have hProd := hasSdeBound_mul z hz hB hRest
    simpa [Nat.add_comm] using hProd

/-- **Theorem 1 (`sde₆` valuation subadditivity and tight `T₃`-count lower bound).**
In the exact cyclotomic ring `ℤ[ζ₉][1/6]`:
1. `ζ₉⁹ = 1`, `ζ₉⁶ + ζ₉³ + 1 = 0`, `ζ₉ · ζ₉* = 1`, and `(ω - ω²)² = -3`.
2. `sde₆` is subadditive under matrix multiplication: `HasSdeBound z k₁ U → HasSdeBound z k₂ V → HasSdeBound z (k₁ + k₂) (U * V)`.
3. For any `t`-block Clifford+`T₃` word `U = C₀ · B₁ · ... · Bₜ` where `C₀` and each `T₃`-block
   `Bᵢ` satisfy `HasSdeBound z 1`, the product satisfies `HasSdeBound z (t + 1) U`.
4. Consequently, if `sdeMin` is the minimal denominator exponent of `U` (so `¬ HasSdeBound z k U`
   for all `k < sdeMin`), then any such synthesis requires `t ≥ sdeMin - 1` (`sdeMin ≤ t + 1`). -/
theorem thm_work_cqe_sde_valuation_and_t3_count_lower_bound (z : ℂ)
    (hz : z ^ 6 + z ^ 3 + 1 = 0) :
    (Zeta9Int.pow Zeta9Int.zeta 9 = Zeta9Int.one ∧
      Zeta9Int.add (Zeta9Int.add (Zeta9Int.pow Zeta9Int.zeta 6) (Zeta9Int.pow Zeta9Int.zeta 3))
        Zeta9Int.one = Zeta9Int.zero ∧
      Zeta9Int.mul Zeta9Int.zeta (Zeta9Int.conj Zeta9Int.zeta) = Zeta9Int.one) ∧
    (∀ k₁ k₂ U V, HasSdeBound z k₁ U → HasSdeBound z k₂ V →
      HasSdeBound z (k₁ + k₂) (U * V)) ∧
    (∀ (C0 : Matrix (Fin 3) (Fin 3) ℂ) (blocks : List (Matrix (Fin 3) (Fin 3) ℂ)) (sdeMin : ℕ),
      HasSdeBound z 1 C0 →
      (∀ B ∈ blocks, HasSdeBound z 1 B) →
      (∀ k < sdeMin, ¬ HasSdeBound z k (C0 * blocks.prod)) →
      sdeMin ≤ blocks.length + 1) := by
  refine ⟨⟨zeta9Int_zeta_pow_nine, zeta9Int_cyclotomic_phi9, zeta9Int_zeta_unit_modulus⟩,
    fun k₁ k₂ U V hU hV => hasSdeBound_mul z hz hU hV, ?_⟩
  intro C0 blocks sdeMin hC0 hBlocks hMin
  have hProd : HasSdeBound z (1 + blocks.length) (C0 * blocks.prod) :=
    hasSdeBound_mul z hz hC0 (hasSdeBound_listProd z hz blocks hBlocks)
  have hProd' : HasSdeBound z (blocks.length + 1) (C0 * blocks.prod) := by
    simpa [Nat.add_comm] using hProd
  by_contra hlt
  push Not at hlt
  exact hMin (blocks.length + 1) hlt hProd'

/-! ## Section 2: Norm-Equation Solvability Obstruction `N(u) + N(v) + N(w) = 6^k` -/

/-- Exact Eisenstein norm `N(a + b ω) = a² - a b + b²` on `ℤ[ω] ⊂ ℤ[ζ₉]`. -/
def eisensteinNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

-- [helper]
lemma eisensteinNorm_nonneg (a b : ℤ) : 0 ≤ eisensteinNorm a b := by
  unfold eisensteinNorm
  have h : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

-- [helper]
lemma eisensteinNorm_mod_three_ne_two (a b : ℤ) : eisensteinNorm a b % 3 ≠ 2 := by
  unfold eisensteinNorm
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hmod : (a ^ 2 - a * b + b ^ 2) % 3 = ((a % 3) ^ 2 - (a % 3) * (b % 3) + (b % 3) ^ 2) % 3 := by
    have h1 : a = 3 * (a / 3) + a % 3 := by omega
    have h2 : b = 3 * (b / 3) + b % 3 := by omega
    set qa := a / 3
    set ra := a % 3
    set qb := b / 3
    set rb := b % 3
    have hEq : a ^ 2 - a * b + b ^ 2 =
        (ra ^ 2 - ra * rb + rb ^ 2) +
          3 * (3 * qa ^ 2 + 2 * qa * ra - 3 * qa * qb - qa * rb - ra * qb + 3 * qb ^ 2 + 2 * qb * rb) := by
      rw [h1, h2]
      ring
    rw [hEq, Int.add_mul_emod_self_left]
  rw [hmod]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [ha, hb]

-- [helper]
lemma eisensteinNorm_mod_four_ne_two (a b : ℤ) : eisensteinNorm a b % 4 ≠ 2 := by
  unfold eisensteinNorm
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have h1 : a = 2 * (a / 2) + a % 2 := by omega
  have h2 : b = 2 * (b / 2) + b % 2 := by omega
  set qa := a / 2
  set ra := a % 2
  set qb := b / 2
  set rb := b % 2
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hEq : a ^ 2 - a * b + b ^ 2 = 4 * (qa ^ 2 - qa * qb + qb ^ 2) := by
      rw [h1, h2, ha, hb]
      ring
    rw [hEq]
    omega
  · have hEq : a ^ 2 - a * b + b ^ 2 =
        1 + 4 * (qa ^ 2 - qa * qb + qb ^ 2 + qb) - 2 * qa := by
      rw [h1, h2, ha, hb]
      ring
    omega
  · have hEq : a ^ 2 - a * b + b ^ 2 =
        1 + 4 * (qa ^ 2 + qa - qa * qb + qb ^ 2) - 2 * qb := by
      rw [h1, h2, ha, hb]
      ring
    omega
  · have hEq : a ^ 2 - a * b + b ^ 2 =
        1 + 2 * (2 * qa ^ 2 + qa - 2 * qa * qb + qb + 2 * qb ^ 2) := by
      rw [h1, h2, ha, hb]
      ring
    omega

/-- **Theorem 2 (Exact `N(u) + N(v) + N(w) = 6^k` modular solvability obstruction).**
For every Eisenstein integer norm `N(a + b ω) = a² - a b + b²`:
1. `N(a, b) ≥ 0`, `N(a, b) % 3 ≠ 2`, and `N(a, b) % 4 ≠ 2`.
2. Consequently, at any fixed exponent `k`, if two fixed column entries `(u, v)` satisfy either
   `((6 : ℤ)^k - N(u) - N(v)) % 3 = 2`, or `((6 : ℤ)^k - N(u) - N(v)) % 4 = 2`, or
   `N(u) + N(v) > 6^k`, then **no** completion `w = (w₁, w₂) ∈ ℤ[ω]` satisfies the unit-column
   norm equation `N(u) + N(v) + N(w) = 6^k`. -/
theorem thm_work_cqe_norm_equation_solvability_obstruction :
    (∀ a b : ℤ, 0 ≤ eisensteinNorm a b ∧ eisensteinNorm a b % 3 ≠ 2 ∧ eisensteinNorm a b % 4 ≠ 2) ∧
    (∀ (k : ℕ) (u1 u2 v1 v2 : ℤ),
      (((6 : ℤ) ^ k - eisensteinNorm u1 u2 - eisensteinNorm v1 v2) % 3 = 2 ∨
       ((6 : ℤ) ^ k - eisensteinNorm u1 u2 - eisensteinNorm v1 v2) % 4 = 2 ∨
       (6 : ℤ) ^ k < eisensteinNorm u1 u2 + eisensteinNorm v1 v2) →
      ¬ ∃ w1 w2 : ℤ,
        eisensteinNorm u1 u2 + eisensteinNorm v1 v2 + eisensteinNorm w1 w2 = (6 : ℤ) ^ k) := by
  refine ⟨fun a b => ⟨eisensteinNorm_nonneg a b, eisensteinNorm_mod_three_ne_two a b,
    eisensteinNorm_mod_four_ne_two a b⟩, ?_⟩
  intro k u1 u2 v1 v2 hObs ⟨w1, w2, hEq⟩
  have hW : eisensteinNorm w1 w2 = (6 : ℤ) ^ k - eisensteinNorm u1 u2 - eisensteinNorm v1 v2 := by
    linarith
  rcases hObs with h3 | h4 | hgt
  · exact eisensteinNorm_mod_three_ne_two w1 w2 (by rw [hW]; exact h3)
  · exact eisensteinNorm_mod_four_ne_two w1 w2 (by rw [hW]; exact h4)
  · linarith [eisensteinNorm_nonneg w1 w2]

/-! ## Section 3: Exact Probability-1 Qutrit Amplification vs Approximate Leakage -/

/-- 1-step exact `ω`-phase-matched qutrit amplitude amplification operator
`D₃^(ω) O_t^(ω)` applied to the uniform qutrit state `|s⟩ = (1/√3)(1, 1, 1)ᵀ`,
expressed algebraically for any cube root `ω ∈ ℂ` satisfying `1 + ω + ω² = 0`. -/
def qutritPhaseMatchedAmp (ω : ℂ) (t j : Fin 3) : ℂ :=
  let s : ℂ := (Real.sqrt 3 : ℂ)⁻¹
  let ov : Fin 3 → ℂ := fun i => if i = t then ω * s else s
  let inner : ℂ := s * (ov 0 + ov 1 + ov 2)
  ov j + (ω - 1) * inner * s

/-- 1-step exact 4-state (`N = 4`) Grover reflection `G = (2|s⟩⟨s| - I)(I - 2|t⟩⟨t|)`
applied to `|s⟩ = (1/2)(1, 1, 1, 1)ᵀ`. -/
def grover4StepAmp (t j : Fin 4) : ℝ :=
  let s : ℝ := 1 / 2
  let ov : Fin 4 → ℝ := fun i => if i = t then -s else s
  let inner : ℝ := s * (ov 0 + ov 1 + ov 2 + ov 3)
  2 * inner * s - ov j

-- [helper]
lemma sqrt3_sq_complex : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
  have h : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

-- [helper]
lemma qutritPhaseMatchedAmp_eval (ω : ℂ) (hω : 1 + ω + ω ^ 2 = 0) (t j : Fin 3) :
    qutritPhaseMatchedAmp ω t j =
      if j = t then (ω - 1) * (Real.sqrt 3 : ℂ)⁻¹ else 0 := by
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt3_sq_complex
  unfold qutritPhaseMatchedAmp
  fin_cases t <;> fin_cases j <;> simp <;>
    (field_simp [hne]; first | linear_combination hω | (rw [hsq]; linear_combination hω))

-- [helper]
lemma grover4StepAmp_eval (t j : Fin 4) :
    grover4StepAmp t j = if j = t then 1 else 0 := by
  unfold grover4StepAmp
  fin_cases t <;> fin_cases j <;> norm_num

/-- **Theorem 3 (Exact probability-1 qutrit and 4-state amplification vs approximate leakage).**
1. For any primitive cube root `ω ∈ ℂ` (`1 + ω + ω² = 0`, `conj ω = ω²`), 1-step `ω`-phase-matched
   qutrit amplification on `N = 3` items yields exact probability `1` on the marked target `t`
   and exact amplitude `0` on both unmarked items.
2. For `N = 4` states, 1-step Grover reflection `G = (2|s⟩⟨s| - I)(I - 2|t⟩⟨t|)` yields exact
   amplitude `1` (probability `1`) on `t` and `0` on all unmarked items.
3. By contrast, any nonzero phase approximation error `0 < |ε| < π / 2` incurs strictly positive
   leakage `1 - cos²(ε) > 0`. -/
theorem thm_work_cqe_exact_probability_one_qutrit_amplification :
    (∀ (ω : ℂ), 1 + ω + ω ^ 2 = 0 → starRingEnd ℂ ω = ω ^ 2 →
      ∀ (t : Fin 3),
        (qutritPhaseMatchedAmp ω t t * starRingEnd ℂ (qutritPhaseMatchedAmp ω t t) = 1) ∧
        (∀ j : Fin 3, j ≠ t → qutritPhaseMatchedAmp ω t j = 0)) ∧
    (∀ t : Fin 4,
      (grover4StepAmp t t) ^ 2 = 1 ∧ (∀ j : Fin 4, j ≠ t → grover4StepAmp t j = 0)) ∧
    (∀ ε : ℝ, 0 < |ε| → |ε| < Real.pi / 2 → 0 < 1 - Real.cos ε ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ω hω hconj t
    constructor
    · rw [qutritPhaseMatchedAmp_eval ω hω t t]
      simp only [↓reduceIte]
      have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
        have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        exact Complex.ofReal_ne_zero.mpr hpos.ne'
      have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt3_sq_complex
      have hsr : starRingEnd ℂ (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) := Complex.conj_ofReal _
      rw [map_mul, map_sub, map_one, hconj, map_inv₀, hsr]
      field_simp [hne]
      rw [hsq]
      linear_combination (ω - 2) * hω
    · intro j hjt
      rw [qutritPhaseMatchedAmp_eval ω hω t j]
      simp [hjt]
  · intro t
    constructor
    · rw [grover4StepAmp_eval t t]
      norm_num
    · intro j hjt
      rw [grover4StepAmp_eval t j]
      simp [hjt]
  · intro ε hpos hlt
    have hsin_sq : 1 - Real.cos ε ^ 2 = Real.sin ε ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ε]
    rw [hsin_sq]
    have hsin_ne : Real.sin ε ≠ 0 := by
      by_cases hε : 0 < ε
      · have hlt' : ε < Real.pi := by
          have h1 : ε < Real.pi / 2 := by simpa [abs_of_pos hε] using hlt
          linarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hε hlt').ne'
      · have hneg : ε < 0 := by
          rcases lt_or_eq_of_le (not_lt.mp hε) with h | h
          · exact h
          · simp [h] at hpos
        have hpos' : 0 < -ε := neg_pos.mpr hneg
        have hlt' : -ε < Real.pi := by
          have h1 : -ε < Real.pi / 2 := by simpa [abs_of_neg hneg] using hlt
          linarith [Real.pi_pos]
        have hs : 0 < Real.sin (-ε) := Real.sin_pos_of_pos_of_lt_pi hpos' hlt'
        rw [Real.sin_neg] at hs
        linarith
    exact sq_pos_of_ne_zero hsin_ne

/-! ## Section 4: Exact `[[11, 1, 5]]₃` Ternary Golay Magic-State Distillation Threshold -/

/-- Exact logical error polynomial `p_out(p)` of the active 2-error-correcting `[[11, 1, 5]]₃`
ternary Golay CSS code, derived from the exact dual weight distribution `{0: 1, 6: 132, 9: 110}`
of `𝒢₁₁^⊥` (`[11, 5, 6]₃`). Every term carries a factor of `p³` with strictly positive
Bernstein coefficient. -/
def golay1115ActivePoly (p : ℝ) : ℝ :=
  165 * p ^ 3 * (1 - p) ^ 8
    + (825 / 4 : ℝ) * p ^ 4 * (1 - p) ^ 7
    + (627 / 2 : ℝ) * p ^ 5 * (1 - p) ^ 6
    + (2343 / 8 : ℝ) * p ^ 6 * (1 - p) ^ 5
    + (1815 / 8 : ℝ) * p ^ 7 * (1 - p) ^ 4
    + (14025 / 128 : ℝ) * p ^ 8 * (1 - p) ^ 3
    + (4785 / 128 : ℝ) * p ^ 9 * (1 - p) ^ 2
    + (429 / 64 : ℝ) * p ^ 10 * (1 - p)
    + (201 / 256 : ℝ) * p ^ 11

/-- Quotient `Q(p) = p_out(p) / p` for `p ≠ 0`, so `p_out(p) = p * Q(p)`. -/
def golay1115RatioQ (p : ℝ) : ℝ :=
  165 * p ^ 2 * (1 - p) ^ 8
    + (825 / 4 : ℝ) * p ^ 3 * (1 - p) ^ 7
    + (627 / 2 : ℝ) * p ^ 4 * (1 - p) ^ 6
    + (2343 / 8 : ℝ) * p ^ 5 * (1 - p) ^ 5
    + (1815 / 8 : ℝ) * p ^ 6 * (1 - p) ^ 4
    + (14025 / 128 : ℝ) * p ^ 7 * (1 - p) ^ 3
    + (4785 / 128 : ℝ) * p ^ 8 * (1 - p) ^ 2
    + (429 / 64 : ℝ) * p ^ 9 * (1 - p)
    + (201 / 256 : ℝ) * p ^ 10

-- [helper]
lemma golay1115ActivePoly_eq_mul_Q (p : ℝ) :
    golay1115ActivePoly p = p * golay1115RatioQ p := by
  unfold golay1115ActivePoly golay1115RatioQ
  ring

-- [helper]
lemma golay1115ActivePoly_zero : golay1115ActivePoly 0 = 0 := by
  unfold golay1115ActivePoly
  norm_num

-- [helper]
lemma pow_mul_one_sub_le_cube {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k m : ℕ) :
    p ^ (3 + k) * (1 - p) ^ m ≤ p ^ 3 := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hk : p ^ k ≤ 1 := pow_le_one₀ hp0 hp1
  have hm : (1 - p) ^ m ≤ 1 := pow_le_one₀ hq0 hq1
  have hmul : p ^ k * (1 - p) ^ m ≤ 1 := by
    calc p ^ k * (1 - p) ^ m ≤ 1 * 1 :=
        mul_le_mul hk hm (pow_nonneg hq0 m) (by norm_num)
      _ = 1 := by norm_num
  rw [pow_add, mul_assoc]
  exact mul_le_of_le_one_right (pow_nonneg hp0 3) hmul

-- [helper]
lemma golay1115ActivePoly_cubic_upper (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    golay1115ActivePoly p ≤ 1360 * p ^ 3 := by
  unfold golay1115ActivePoly
  have h0 : p ^ 3 * (1 - p) ^ 8 ≤ p ^ 3 := pow_mul_one_sub_le_cube hp0 hp1 0 8
  have h1 : p ^ 4 * (1 - p) ^ 7 ≤ p ^ 3 := pow_mul_one_sub_le_cube hp0 hp1 1 7
  have h2 : p ^ 5 * (1 - p) ^ 6 ≤ p ^ 3 := pow_mul_one_sub_le_cube hp0 hp1 2 6
  have h3 : p ^ 6 * (1 - p) ^ 5 ≤ p ^ 3 := pow_mul_one_sub_le_cube hp0 hp1 3 5
  have h4 : p ^ 7 * (1 - p) ^ 4 ≤ p ^ 3 := pow_mul_one_sub_le_cube hp0 hp1 4 4
  have h5 : p ^ 8 * (1 - p) ^ 3 ≤ p ^ 3 := pow_mul_one_sub_le_cube hp0 hp1 5 3
  have h6 : p ^ 9 * (1 - p) ^ 2 ≤ p ^ 3 := pow_mul_one_sub_le_cube hp0 hp1 6 2
  have h7 : p ^ 10 * (1 - p) ≤ p ^ 3 := by
    simpa [pow_one] using pow_mul_one_sub_le_cube hp0 hp1 7 1
  have h8 : p ^ 11 ≤ p ^ 3 := by
    simpa [pow_zero] using pow_mul_one_sub_le_cube hp0 hp1 8 0
  have hp3 : 0 ≤ p ^ 3 := pow_nonneg hp0 3
  linarith

/-- Monotone interval upper bound for `golay1115RatioQ` on `[a, b] ⊆ [0, 1]`. -/
def golayRatioUpper (a b : ℝ) : ℝ :=
  165 * b ^ 2 * (1 - a) ^ 8
    + (825 / 4 : ℝ) * b ^ 3 * (1 - a) ^ 7
    + (627 / 2 : ℝ) * b ^ 4 * (1 - a) ^ 6
    + (2343 / 8 : ℝ) * b ^ 5 * (1 - a) ^ 5
    + (1815 / 8 : ℝ) * b ^ 6 * (1 - a) ^ 4
    + (14025 / 128 : ℝ) * b ^ 7 * (1 - a) ^ 3
    + (4785 / 128 : ℝ) * b ^ 8 * (1 - a) ^ 2
    + (429 / 64 : ℝ) * b ^ 9 * (1 - a)
    + (201 / 256 : ℝ) * b ^ 10

/-- Monotone interval lower bound for `golay1115RatioQ` on `[a, b] ⊆ [0, 1]`. -/
def golayRatioLower (a b : ℝ) : ℝ :=
  165 * a ^ 2 * (1 - b) ^ 8
    + (825 / 4 : ℝ) * a ^ 3 * (1 - b) ^ 7
    + (627 / 2 : ℝ) * a ^ 4 * (1 - b) ^ 6
    + (2343 / 8 : ℝ) * a ^ 5 * (1 - b) ^ 5
    + (1815 / 8 : ℝ) * a ^ 6 * (1 - b) ^ 4
    + (14025 / 128 : ℝ) * a ^ 7 * (1 - b) ^ 3
    + (4785 / 128 : ℝ) * a ^ 8 * (1 - b) ^ 2
    + (429 / 64 : ℝ) * a ^ 9 * (1 - b)
    + (201 / 256 : ℝ) * a ^ 10

-- [helper]
lemma term_le_interval_upper {a b p : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hap : a ≤ p) (hpb : p ≤ b) (k m : ℕ) :
    p ^ k * (1 - p) ^ m ≤ b ^ k * (1 - a) ^ m := by
  have hp0 : 0 ≤ p := le_trans ha0 hap
  have hqp0 : 0 ≤ 1 - p := by linarith
  have hqa : 1 - p ≤ 1 - a := by linarith
  exact mul_le_mul (pow_le_pow_left₀ hp0 hpb k) (pow_le_pow_left₀ hqp0 hqa m)
    (pow_nonneg hqp0 m) (pow_nonneg (le_trans hp0 hpb) k)

-- [helper]
lemma term_ge_interval_lower {a b p : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hap : a ≤ p) (hpb : p ≤ b) (k m : ℕ) :
    a ^ k * (1 - b) ^ m ≤ p ^ k * (1 - p) ^ m := by
  have hp0 : 0 ≤ p := le_trans ha0 hap
  have hqb0 : 0 ≤ 1 - b := by linarith
  have hqb : 1 - b ≤ 1 - p := by linarith
  exact mul_le_mul (pow_le_pow_left₀ ha0 hap k) (pow_le_pow_left₀ hqb0 hqb m)
    (pow_nonneg hqb0 m) (pow_nonneg hp0 k)

-- [helper]
lemma golay1115RatioQ_le_upper {a b p : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hap : a ≤ p) (hpb : p ≤ b) :
    golay1115RatioQ p ≤ golayRatioUpper a b := by
  unfold golay1115RatioQ golayRatioUpper
  have h2 := term_le_interval_upper ha0 hb1 hap hpb 2 8
  have h3 := term_le_interval_upper ha0 hb1 hap hpb 3 7
  have h4 := term_le_interval_upper ha0 hb1 hap hpb 4 6
  have h5 := term_le_interval_upper ha0 hb1 hap hpb 5 5
  have h6 := term_le_interval_upper ha0 hb1 hap hpb 6 4
  have h7 := term_le_interval_upper ha0 hb1 hap hpb 7 3
  have h8 := term_le_interval_upper ha0 hb1 hap hpb 8 2
  have h9 := term_le_interval_upper ha0 hb1 hap hpb 9 1
  have h10 : p ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ (le_trans ha0 hap) hpb 10
  simp only [pow_one] at h9
  linarith

-- [helper]
lemma golay1115RatioQ_ge_lower {a b p : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hap : a ≤ p) (hpb : p ≤ b) :
    golayRatioLower a b ≤ golay1115RatioQ p := by
  unfold golay1115RatioQ golayRatioLower
  have h2 := term_ge_interval_lower ha0 hb1 hap hpb 2 8
  have h3 := term_ge_interval_lower ha0 hb1 hap hpb 3 7
  have h4 := term_ge_interval_lower ha0 hb1 hap hpb 4 6
  have h5 := term_ge_interval_lower ha0 hb1 hap hpb 5 5
  have h6 := term_ge_interval_lower ha0 hb1 hap hpb 6 4
  have h7 := term_ge_interval_lower ha0 hb1 hap hpb 7 3
  have h8 := term_ge_interval_lower ha0 hb1 hap hpb 8 2
  have h9 := term_ge_interval_lower ha0 hb1 hap hpb 9 1
  have h10 : a ^ 10 ≤ p ^ 10 := pow_le_pow_left₀ ha0 hap 10
  simp only [pow_one] at h9
  linarith

-- [helper]
lemma golay1115ActivePoly_strict_contraction (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 10) :
    golay1115ActivePoly p < p := by
  rw [golay1115ActivePoly_eq_mul_Q]
  suffices hQ : golay1115RatioQ p < 1 by nlinarith
  by_cases h1 : p ≤ 7 / 100
  · calc golay1115RatioQ p ≤ golayRatioUpper 0 (7 / 100) :=
        golay1115RatioQ_le_upper (by norm_num) (by norm_num) (le_of_lt hp0) h1
      _ < 1 := by unfold golayRatioUpper; norm_num
  · by_cases h2 : p ≤ 9 / 100
    · calc golay1115RatioQ p ≤ golayRatioUpper (7 / 100) (9 / 100) :=
          golay1115RatioQ_le_upper (by norm_num) (by norm_num) (by linarith) h2
        _ < 1 := by unfold golayRatioUpper; norm_num
    · calc golay1115RatioQ p ≤ golayRatioUpper (9 / 100) (1 / 10) :=
          golay1115RatioQ_le_upper (by norm_num) (by norm_num) (by linarith) hp1
        _ < 1 := by unfold golayRatioUpper; norm_num

-- [helper]
lemma golay1115ActivePoly_runaway_failure (p : ℝ) (hp0 : 15 / 100 ≤ p) (hp1 : p ≤ 1 / 2) :
    p < golay1115ActivePoly p := by
  rw [golay1115ActivePoly_eq_mul_Q]
  suffices hQ : 1 < golay1115RatioQ p by nlinarith
  by_cases h1 : p ≤ 17 / 100
  · calc (1 : ℝ) < golayRatioLower (15 / 100) (17 / 100) := by unfold golayRatioLower; norm_num
      _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) hp0 h1
  · by_cases h2 : p ≤ 20 / 100
    · calc (1 : ℝ) < golayRatioLower (17 / 100) (20 / 100) := by unfold golayRatioLower; norm_num
        _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) (by linarith) h2
    · by_cases h3 : p ≤ 24 / 100
      · calc (1 : ℝ) < golayRatioLower (20 / 100) (24 / 100) := by unfold golayRatioLower; norm_num
          _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) (by linarith) h3
      · by_cases h4 : p ≤ 28 / 100
        · calc (1 : ℝ) < golayRatioLower (24 / 100) (28 / 100) := by unfold golayRatioLower; norm_num
            _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) (by linarith) h4
        · by_cases h5 : p ≤ 33 / 100
          · calc (1 : ℝ) < golayRatioLower (28 / 100) (33 / 100) := by unfold golayRatioLower; norm_num
              _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) (by linarith) h5
          · by_cases h6 : p ≤ 38 / 100
            · calc (1 : ℝ) < golayRatioLower (33 / 100) (38 / 100) := by unfold golayRatioLower; norm_num
                _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) (by linarith) h6
            · by_cases h7 : p ≤ 42 / 100
              · calc (1 : ℝ) < golayRatioLower (38 / 100) (42 / 100) := by unfold golayRatioLower; norm_num
                  _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) (by linarith) h7
              · by_cases h8 : p ≤ 44 / 100
                · calc (1 : ℝ) < golayRatioLower (42 / 100) (44 / 100) := by unfold golayRatioLower; norm_num
                    _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) (by linarith) h8
                · by_cases h9 : p ≤ 46 / 100
                  · calc (1 : ℝ) < golayRatioLower (44 / 100) (46 / 100) := by unfold golayRatioLower; norm_num
                      _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) (by linarith) h9
                  · by_cases h10 : p ≤ 48 / 100
                    · calc (1 : ℝ) < golayRatioLower (46 / 100) (48 / 100) := by unfold golayRatioLower; norm_num
                        _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) (by linarith) h10
                    · calc (1 : ℝ) < golayRatioLower (48 / 100) (1 / 2) := by unfold golayRatioLower; norm_num
                        _ ≤ golay1115RatioQ p := golay1115RatioQ_ge_lower (by norm_num) (by norm_num) (by linarith) hp1

-- [helper]
lemma golay1115ActivePoly_continuous : Continuous golay1115ActivePoly := by
  unfold golay1115ActivePoly
  fun_prop

/-- **Theorem 4 (Exact `[[11, 1, 5]]₃` ternary Golay magic-state distillation threshold).**
For the exact active-decoded `[[11, 1, 5]]₃` ternary Golay polynomial `golay1115ActivePoly`:
1. `p_out(0) = 0`.
2. Exact cubic noise suppression: `∀ p ∈ [0, 1], p_out(p) ≤ 1360 * p³`.
3. Strict contraction below threshold: `∀ p ∈ (0, 1/10], p_out(p) < p`.
4. Runaway failure above threshold: `∀ p ∈ [15/100, 1/2], p < p_out(p)`.
5. Existence of an exact fixed-point threshold `p_th ∈ (1/10, 15/100)` with `p_out(p_th) = p_th`. -/
theorem thm_work_cqe_golay_11_1_5_magic_distillation_threshold :
    golay1115ActivePoly 0 = 0 ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → golay1115ActivePoly p ≤ 1360 * p ^ 3) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 / 10 → golay1115ActivePoly p < p) ∧
    (∀ p : ℝ, 15 / 100 ≤ p → p ≤ 1 / 2 → p < golay1115ActivePoly p) ∧
    (∃ p_th : ℝ, 1 / 10 < p_th ∧ p_th < 15 / 100 ∧ golay1115ActivePoly p_th = p_th) := by
  refine ⟨golay1115ActivePoly_zero, golay1115ActivePoly_cubic_upper,
    golay1115ActivePoly_strict_contraction, golay1115ActivePoly_runaway_failure, ?_⟩
  let g : ℝ → ℝ := fun p => golay1115ActivePoly p - p
  have hCont : ContinuousOn g (Set.Icc (1 / 10 : ℝ) (15 / 100)) :=
    (golay1115ActivePoly_continuous.sub continuous_id).continuousOn
  have hgLo : g (1 / 10) < 0 := by
    have := golay1115ActivePoly_strict_contraction (1 / 10) (by norm_num) (by norm_num)
    show golay1115ActivePoly (1 / 10) - 1 / 10 < 0
    linarith
  have hgHi : 0 < g (15 / 100) := by
    have := golay1115ActivePoly_runaway_failure (15 / 100) (by norm_num) (by norm_num)
    show 0 < golay1115ActivePoly (15 / 100) - 15 / 100
    linarith
  have hZeroMem : (0 : ℝ) ∈ Set.Icc (g (1 / 10)) (g (15 / 100)) := ⟨le_of_lt hgLo, le_of_lt hgHi⟩
  have hIVT := intermediate_value_Icc (by norm_num : (1 / 10 : ℝ) ≤ 15 / 100) hCont hZeroMem
  rcases hIVT with ⟨p_th, ⟨hlo, hhi⟩, hp0⟩
  have hlo' : 1 / 10 < p_th := by
    rcases lt_or_eq_of_le hlo with h | h
    · exact h
    · rw [← h] at hp0; linarith
  have hhi' : p_th < 15 / 100 := by
    rcases lt_or_eq_of_le hhi with h | h
    · exact h
    · rw [h] at hp0; linarith
  exact ⟨p_th, hlo', hhi', by show golay1115ActivePoly p_th = p_th; linarith [hp0]⟩

/-! ## Section 5: Master Certificate and Explicit Scope Boundary -/

/-- **Theorem 5 (Master certificate and explicit scope boundary).**
Packages the exact `ℤ[ζ₉][1/6]` `sde₆` valuation subadditivity and `T₃`-count lower bound,
the `N(u) + N(v) + N(w) = 6^k` modular norm-equation obstruction, exact probability-1 qutrit
and 4-state amplitude amplification vs approximate leakage, and the exact `[[11, 1, 5]]₃`
ternary Golay cubic-suppression distillation threshold.

Does not prove:
- Completeness or optimality of a general multi-qutrit (`n ≥ 2`) exact synthesis algorithm over
  `U(3^n; ℤ[ζ₉][1/6])` or normal-form enumeration of arbitrary-depth qutrit Clifford+`T₃` circuits.
- Circuit-level fault-tolerant magic-state distillation thresholds under correlated gate noise
  beyond the exact single-qutrit phenomenological `[[11, 1, 5]]₃` code-capacity polynomial. -/
theorem thm_work_cqe_master_certificate_and_scope_boundary (z : ℂ)
    (hz : z ^ 6 + z ^ 3 + 1 = 0) :
    (∀ (C0 : Matrix (Fin 3) (Fin 3) ℂ) (blocks : List (Matrix (Fin 3) (Fin 3) ℂ)) (sdeMin : ℕ),
      HasSdeBound z 1 C0 →
      (∀ B ∈ blocks, HasSdeBound z 1 B) →
      (∀ k < sdeMin, ¬ HasSdeBound z k (C0 * blocks.prod)) →
      sdeMin ≤ blocks.length + 1) ∧
    (∀ (k : ℕ) (u1 u2 v1 v2 : ℤ),
      (((6 : ℤ) ^ k - eisensteinNorm u1 u2 - eisensteinNorm v1 v2) % 3 = 2 ∨
       ((6 : ℤ) ^ k - eisensteinNorm u1 u2 - eisensteinNorm v1 v2) % 4 = 2 ∨
       (6 : ℤ) ^ k < eisensteinNorm u1 u2 + eisensteinNorm v1 v2) →
      ¬ ∃ w1 w2 : ℤ,
        eisensteinNorm u1 u2 + eisensteinNorm v1 v2 + eisensteinNorm w1 w2 = (6 : ℤ) ^ k) ∧
    (∀ (ω : ℂ), 1 + ω + ω ^ 2 = 0 → starRingEnd ℂ ω = ω ^ 2 →
      ∀ (t : Fin 3),
        (qutritPhaseMatchedAmp ω t t * starRingEnd ℂ (qutritPhaseMatchedAmp ω t t) = 1) ∧
        (∀ j : Fin 3, j ≠ t → qutritPhaseMatchedAmp ω t j = 0)) ∧
    (∃ p_th : ℝ, 1 / 10 < p_th ∧ p_th < 15 / 100 ∧ golay1115ActivePoly p_th = p_th) :=
  ⟨(thm_work_cqe_sde_valuation_and_t3_count_lower_bound z hz).2.2,
   thm_work_cqe_norm_equation_solvability_obstruction.2,
   thm_work_cqe_exact_probability_one_qutrit_amplification.1,
   thm_work_cqe_golay_11_1_5_magic_distillation_threshold.2.2.2.2⟩

end CyclotomicQutritExactSynthesis
end Work
