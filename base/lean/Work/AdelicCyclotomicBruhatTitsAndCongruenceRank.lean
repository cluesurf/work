module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adelic Cyclotomic Splitting, Hurwitz Bruhat-Tits Blocking, `{3,4,3,4}` `ℚ_p`-Rank Dichotomy, and Modular Shadow Periodicity

Constructive pure-mathematics formalization connecting four arithmetic-geometry structures:
1. `thm_cyclotomic_72_360_finite_etale_splitting_and_mod_p_embeddings`: Exact Euler totients
   `φ(9) = 6`, `φ(72) = 24`, `φ(360) = 96`, explicit primitive root witnesses in `ZMod 19`,
   `ZMod 73`, and `ZMod 1801`, complete linear-factor splitting of `Φ_9`, `Φ_72`, and `Φ_360`,
   explicit unit inversions and quadratic-radical images (`ζ_9, i, √2, √3, √5`), exact ramification
   prime support (`{3}`, `{2, 3}`, `{2, 3, 5}`), and universal separability of `X^n - 1` and `Φ_n`
   modulo every prime `p ∤ n`.
2. `thm_hurwitz_2t_prime_blocking_classes_and_lps_ramanujan_gap`: Scaled-by-2 Hurwitz integer
   lattice `Hurwitz2`, norm multiplicativity, closed 24-element binary tetrahedral unit group `2T`
   acting freely on nonzero elements, exact Jacobi norm-`p` cardinalities `24(p + 1)` partitioned
   into `p + 1` disjoint right-coset classes for `p ∈ {3, 5, 7}`, universal odd-prime matrix
   splitting `ℍ[ZMod p] ≃ₐ[ZMod p] M_2(ZMod p)` with explicit witnesses for `p ∈ {3, 5, 7, 19, 73}`,
   and exact Kesten-McKay / Lubotzky-Phillips-Sarnak Ramanujan spectral bounds.
3. `thm_coxeter3434_hasse_witt_qp_rank_dichotomy_and_mod_p_orthogonal_action`: The `{3, 4, 3, 4}`
   Lorentzian quadratic form `Q'(y) = -2 y_0^2 + y_1^2 + y_2^2 + y_3^2 + y_4^2`, its exact
   orthogonal Witt splitting `H ⊥ ⟨2, 1, 1⟩`, `p = 2` mod-8 obstruction and unconditional
   `ℚ_[2]`-anisotropy of `⟨2, 1, 1⟩` forcing `ℚ_[2]`-Witt index `1` (no totally isotropic 2-plane
   over `ℚ_[2]`), universal odd-prime pigeonhole and Hensel-lifted `ℚ_[p]`-Witt index `2` (explicit
   totally isotropic 2-plane over both `ZMod p` and `ℚ_[p]` for every odd prime `p`), and exact
   mod-`p` orthogonal action and full `{3, 4, 3, 4}` Coxeter presentation of all five generators.
4. `thm_cyclotomic_mod_p_shadow_homomorphism_and_matrix_recurrence_periodicity`: Explicit cyclotomic
   reduction homomorphism `evalZ72Mod73 : ℤ[X] →+* ZMod 73` annihilating `Φ_72`, inverting `6`
   (`6 * 61 = 1`), preserving cyclotomic conjugation (`5 * 44 = 1`) and matrix powers/unitarity,
   universal finite-ring eventual and strict invertible matrix periodicity, and exact zero-loss
   modular shadow rejection embedding the `ℤ[ζ_72][1/6]` transition-amplitude zero set inside an
   exact periodic union of arithmetic progressions modulo `T`.

Does not prove: Global Langlands functoriality, Scholze diamond or condensed-mathematics
foundations, analytic Sato-Tate equidistribution, or full Strong Approximation surjectivity onto
all congruence subgroups.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace AdelicCyclotomicBruhatTitsAndCongruenceRank

open scoped Matrix Polynomial

/-! ## Section 1: Cyclotomic Conductors `9`, `72`, `360`, Complete Splitting, and Unramified Separability -/

/-- Complex primitive 72nd root of unity `ζ_{72} = e^{2πi / 72} ∈ ℂ`. -/
def zeta72 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 72)

/-- Explicit cyclotomic reduction homomorphism `ℤ[X] →+* ZMod 19` sending `X ↦ 4`. -/
def evalZ9Mod19 : Polynomial ℤ →+* ZMod 19 :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod 19)) (4 : ZMod 19)

/-- Explicit cyclotomic reduction homomorphism `ℤ[X] →+* ZMod 73` sending `X ↦ 5`. -/
def evalZ72Mod73 : Polynomial ℤ →+* ZMod 73 :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod 73)) (5 : ZMod 73)

/-- Conjugate cyclotomic reduction homomorphism `ℤ[X] →+* ZMod 73` sending `X ↦ 44 = 5⁻¹`. -/
def evalZ72ConjMod73 : Polynomial ℤ →+* ZMod 73 :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod 73)) (44 : ZMod 73)

/-- Explicit cyclotomic reduction homomorphism `ℤ[X] →+* ZMod 1801` sending `X ↦ 762`. -/
def evalZ360Mod1801 : Polynomial ℤ →+* ZMod 1801 :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod 1801)) (762 : ZMod 1801)

private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_37 : Nat.Prime 37 := by norm_num
private lemma prime_73 : Nat.Prime 73 := by norm_num
private lemma prime_1801 : Nat.Prime 1801 := by norm_num

private lemma prime_divisors_9 {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 9) : p = 3 := by
  have hfac : (9 : ℕ) = 3 ^ 2 := by decide
  rw [hfac] at hdvd
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hdvd)

private lemma prime_divisors_72 {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 72) : p = 2 ∨ p = 3 := by
  have hfac : (72 : ℕ) = 2 ^ 3 * 3 ^ 2 := by decide
  rw [hfac] at hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))

private lemma prime_divisors_360 {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 360) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  have hfac : (360 : ℕ) = 2 ^ 3 * (3 ^ 2 * 5) := by decide
  rw [hfac] at hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h35
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  · rcases hp.dvd_mul.mp h35 with h3 | h5
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5))

private lemma cyclotomic_9_int :
    Polynomial.cyclotomic 9 ℤ = Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1 := by
  have h3 : Polynomial.cyclotomic 3 ℤ = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [Polynomial.cyclotomic_prime ℤ 3]
    simp [Finset.sum_range_succ]
    ring
  have h9 : Polynomial.cyclotomic 9 ℤ = Polynomial.expand ℤ 3 (Polynomial.cyclotomic 3 ℤ) := by
    rw [show (9 : ℕ) = 3 * 3 by rfl]
    exact (Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_three (dvd_refl 3) ℤ).symm
  rw [h9, h3]
  simp only [map_add, map_pow, map_one, Polynomial.expand_X]
  ring

private lemma cyclotomic_72_int :
    Polynomial.cyclotomic 72 ℤ = Polynomial.X ^ 24 - Polynomial.X ^ 12 + 1 := by
  have h6 : Polynomial.cyclotomic 6 ℤ = Polynomial.X ^ 2 - Polynomial.X + 1 :=
    Polynomial.cyclotomic_six ℤ
  have h12 : Polynomial.cyclotomic 12 ℤ = Polynomial.expand ℤ 2 (Polynomial.cyclotomic 6 ℤ) := by
    rw [show (12 : ℕ) = 6 * 2 by rfl]
    exact (Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide) ℤ).symm
  have h24 : Polynomial.cyclotomic 24 ℤ = Polynomial.expand ℤ 2 (Polynomial.cyclotomic 12 ℤ) := by
    rw [show (24 : ℕ) = 12 * 2 by rfl]
    exact (Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide) ℤ).symm
  have h72 : Polynomial.cyclotomic 72 ℤ = Polynomial.expand ℤ 3 (Polynomial.cyclotomic 24 ℤ) := by
    rw [show (72 : ℕ) = 24 * 3 by rfl]
    exact (Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_three (by decide) ℤ).symm
  rw [h72, h24, h12, h6]
  simp only [map_add, map_sub, map_pow, map_one, Polynomial.expand_X]
  ring

private lemma isPrimitiveRoot_of_orderOf {M : Type*} [CommMonoid M] {g : M} {n : ℕ}
    (hord : orderOf g = n) : IsPrimitiveRoot g n := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, ?_⟩
  · rw [← hord]
    exact pow_orderOf_eq_one g
  · intro l hl
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hl

private lemma isPrimitiveRoot_four_zmod19 : IsPrimitiveRoot (4 : ZMod 19) 9 := by
  apply isPrimitiveRoot_of_orderOf
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide) ?_
  intro p hp hdvd
  have hp3 : p = 3 := prime_divisors_9 hp hdvd
  subst hp3
  decide

private lemma isPrimitiveRoot_five_zmod73 : IsPrimitiveRoot (5 : ZMod 73) 72 := by
  apply isPrimitiveRoot_of_orderOf
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide) ?_
  intro p hp hdvd
  rcases prime_divisors_72 hp hdvd with rfl | rfl
  · decide
  · decide

private lemma isPrimitiveRoot_762_zmod1801 : IsPrimitiveRoot (762 : ZMod 1801) 360 := by
  apply isPrimitiveRoot_of_orderOf
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide) ?_
  intro p hp hdvd
  rcases prime_divisors_360 hp hdvd with rfl | rfl | rfl
  · decide
  · decide
  · decide

private lemma cyclotomic_9_zmod19 :
    Polynomial.cyclotomic 9 (ZMod 19) = Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1 := by
  have hmap := Polynomial.map_cyclotomic_int 9 (ZMod 19)
  rw [cyclotomic_9_int] at hmap
  simpa using hmap.symm

private lemma cyclotomic_72_zmod73 :
    Polynomial.cyclotomic 72 (ZMod 73) = Polynomial.X ^ 24 - Polynomial.X ^ 12 + 1 := by
  have hmap := Polynomial.map_cyclotomic_int 72 (ZMod 73)
  rw [cyclotomic_72_int] at hmap
  simpa using hmap.symm

private lemma roots_filter_phi9_zmod19 [Fact (Nat.Prime 19)] :
    Finset.univ.filter (fun x : ZMod 19 => x ^ 6 + x ^ 3 + 1 = 0) =
      primitiveRoots 9 (ZMod 19) := by
  have hne9 : ((9 : ℕ) : ZMod 19) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 9 19).mp h
    omega
  have : NeZero ((9 : ℕ) : ZMod 19) := ⟨hne9⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_primitiveRoots (by decide : 0 < 9),
    ← Polynomial.isRoot_cyclotomic_iff (n := 9) (R := ZMod 19), cyclotomic_9_zmod19]
  simp [Polynomial.IsRoot]

private lemma roots_filter_phi72_zmod73 [Fact (Nat.Prime 73)] :
    Finset.univ.filter (fun x : ZMod 73 => x ^ 24 - x ^ 12 + 1 = 0) =
      primitiveRoots 72 (ZMod 73) := by
  have hne72 : ((72 : ℕ) : ZMod 73) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 72 73).mp h
    omega
  have : NeZero ((72 : ℕ) : ZMod 73) := ⟨hne72⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_primitiveRoots (by decide : 0 < 72),
    ← Polynomial.isRoot_cyclotomic_iff (n := 72) (R := ZMod 73), cyclotomic_72_zmod73]
  simp [Polynomial.IsRoot]

private lemma roots_filter_prim360_zmod1801 [Fact (Nat.Prime 1801)] :
    Finset.univ.filter
        (fun x : ZMod 1801 => x ^ 360 = 1 ∧ x ^ 180 ≠ 1 ∧ x ^ 120 ≠ 1 ∧ x ^ 72 ≠ 1) =
      primitiveRoots 360 (ZMod 1801) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_primitiveRoots (by decide : 0 < 360)]
  constructor
  · rintro ⟨h360, h180, h120, h72⟩
    apply isPrimitiveRoot_of_orderOf
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) h360 ?_
    intro q hq hdvd
    rcases prime_divisors_360 hq hdvd with rfl | rfl | rfl
    · exact h180
    · exact h120
    · exact h72
  · intro hprim
    refine ⟨hprim.pow_eq_one, ?_, ?_, ?_⟩
    · intro h
      have hd : 360 ∣ 180 := hprim.dvd_of_pow_eq_one 180 h
      omega
    · intro h
      have hd : 360 ∣ 120 := hprim.dvd_of_pow_eq_one 120 h
      omega
    · intro h
      have hd : 360 ∣ 72 := hprim.dvd_of_pow_eq_one 72 h
      omega

private lemma isUnit_6_zmod73 : IsUnit (6 : ZMod 73) :=
  ⟨⟨(6 : ZMod 73), 61, by decide, by decide⟩, rfl⟩

private lemma isUnit_30_zmod1801 : IsUnit (30 : ZMod 1801) :=
  ⟨⟨(30 : ZMod 1801), 1741, by decide, by decide⟩, rfl⟩

private lemma evalZ72Mod73_cyclotomic_72 :
    evalZ72Mod73 (Polynomial.cyclotomic 72 ℤ) = 0 := by
  rw [cyclotomic_72_int]
  simp only [evalZ72Mod73, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
  decide

private lemma evalZ360Mod1801_cyclotomic_360 :
    evalZ360Mod1801 (Polynomial.cyclotomic 360 ℤ) = 0 := by
  have : Fact (Nat.Prime 1801) := ⟨prime_1801⟩
  have hroot : (Polynomial.cyclotomic 360 (ZMod 1801)).IsRoot (762 : ZMod 1801) :=
    isPrimitiveRoot_762_zmod1801.isRoot_cyclotomic (by decide)
  have hmap := Polynomial.map_cyclotomic_int 360 (ZMod 1801)
  rw [Polynomial.IsRoot.def, ← hmap, Polynomial.eval_map] at hroot
  exact hroot

private lemma separable_X_pow_sub_one_and_cyclotomic_zmod {p n : ℕ} [Fact p.Prime]
    (hndvd : ¬ p ∣ n) :
    Polynomial.Separable (Polynomial.X ^ n - 1 : Polynomial (ZMod p)) ∧
    Polynomial.Separable (Polynomial.cyclotomic n (ZMod p)) := by
  have hne : (n : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff n p).mp h0)
  have hsepX : Polynomial.Separable (Polynomial.X ^ n - 1 : Polynomial (ZMod p)) := by
    have hpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd (dvd_zero p) hndvd
      · exact h
    rw [Polynomial.separable_def']
    refine ⟨-1, Polynomial.C (n : ZMod p)⁻¹ * Polynomial.X, ?_⟩
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero]
    have hpow : Polynomial.X * Polynomial.X ^ (n - 1) = (Polynomial.X : Polynomial (ZMod p)) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    calc
      (-1 : Polynomial (ZMod p)) * (Polynomial.X ^ n - 1) +
          Polynomial.C (n : ZMod p)⁻¹ * Polynomial.X * (Polynomial.C (n : ZMod p) * Polynomial.X ^ (n - 1))
          = -(Polynomial.X ^ n - 1) +
              Polynomial.C ((n : ZMod p)⁻¹ * (n : ZMod p)) * (Polynomial.X * Polynomial.X ^ (n - 1)) := by
                rw [map_mul]; ring
      _ = -(Polynomial.X ^ n - 1) + Polynomial.C 1 * Polynomial.X ^ n := by
            rw [inv_mul_cancel₀ hne, hpow]
      _ = 1 := by simp
  exact ⟨hsepX, hsepX.of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one n (ZMod p))⟩

/--
**Headline Theorem 1 (Finite-Étale Cyclotomic Splitting at Conductors `9`, `72`, `360` and Unramified Separability):**

Scope: Proves five exact finite-field and cyclotomic arithmetic theorems:
1. Exact Euler totient degrees `φ(9) = 6`, `φ(72) = 24`, `φ(360) = 96`, primality of
   `19, 37, 73, 1801`, and splitting congruences `19 ≡ 1 (mod 9)`, `37 ≡ 1 (mod 36)`,
   `73 ≡ 1 (mod 72)`, `1801 ≡ 1 (mod 360)`.
2. Complete splitting of `Φ_9(X) = X^6 + X^3 + 1` over `ZMod 19` witnessed by the explicit
   primitive 9th root `4 : ZMod 19` (`4^9 = 1`, `4^3 ≠ 1`), with all `6` distinct roots and
   complete linear factorization `∏ r, (X - C r)`.
3. Complete splitting of `Φ_72(X) = X^24 - X^12 + 1` over `ZMod 73` witnessed by the explicit
   primitive 72nd root `5 : ZMod 73` (`5^72 = 1`, `5^36 = -1`, `5^24 ≠ 1`), with all `24` distinct
   roots, complete linear factorization, `evalZ72Mod73 (Φ_72) = 0`, `IsUnit (6 : ZMod 73)`
   (`6 * 61 = 1`), and explicit `ZMod 73` images of `ζ_9 = 5^8`, `i = 5^18` (`i^2 = -1`), and
   `√2 = 5^9 + 5^63` (`(√2)^2 = 2`).
4. Complete splitting of `Φ_360` over `ZMod 1801` witnessed by the explicit primitive 360th root
   `762 : ZMod 1801` (`762^360 = 1`, `762^180 = -1`, `762^120 ≠ 1`, `762^72 ≠ 1`), with all `96`
   distinct roots, `evalZ360Mod1801 (Φ_360) = 0`, `IsUnit (30 : ZMod 1801)` (`30 * 1741 = 1`),
   and explicit square-root images of `i`, `√2`, `√3`, and `√5` in `ZMod 1801`.
5. Exact ramification prime support (`p ∣ 72 → p = 2 ∨ p = 3`; `p ∣ 360 → p = 2 ∨ p = 3 ∨ p = 5`)
   and universal separability of `X^n - 1` and `Φ_n` over `ZMod p` for every prime `p ∤ n`
   (specifically every prime `p ∉ {2, 3}` for `n ∈ {9, 72}` and every `p ∉ {2, 3, 5}` for `n = 360`).

Does not prove: Chebotarev density of totally split primes, global class-field reciprocity, or
cyclotomic class-number bounds for `ℚ(ζ_72)` or `ℚ(ζ_360)`.
-/
theorem thm_cyclotomic_72_360_finite_etale_splitting_and_mod_p_embeddings :
    (Nat.totient 9 = 6 ∧ Nat.totient 72 = 24 ∧ Nat.totient 360 = 96 ∧
      Nat.Prime 19 ∧ Nat.Prime 37 ∧ Nat.Prime 73 ∧ Nat.Prime 1801 ∧
      19 % 9 = 1 ∧ 37 % 36 = 1 ∧ 73 % 72 = 1 ∧ 1801 % 360 = 1) ∧
    (IsPrimitiveRoot (4 : ZMod 19) 9 ∧
      (4 : ZMod 19) ^ 9 = 1 ∧ (4 : ZMod 19) ^ 3 ≠ 1 ∧
      (Finset.univ.filter (fun x : ZMod 19 => x ^ 6 + x ^ 3 + 1 = 0)).card = 6 ∧
      (Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1 : Polynomial (ZMod 19)) =
        ∏ r ∈ Finset.univ.filter (fun x : ZMod 19 => x ^ 6 + x ^ 3 + 1 = 0),
          (Polynomial.X - Polynomial.C r)) ∧
    (IsPrimitiveRoot (5 : ZMod 73) 72 ∧
      (5 : ZMod 73) ^ 72 = 1 ∧ (5 : ZMod 73) ^ 36 = -1 ∧ (5 : ZMod 73) ^ 24 ≠ 1 ∧
      (Finset.univ.filter (fun x : ZMod 73 => x ^ 24 - x ^ 12 + 1 = 0)).card = 24 ∧
      (Polynomial.X ^ 24 - Polynomial.X ^ 12 + 1 : Polynomial (ZMod 73)) =
        ∏ r ∈ Finset.univ.filter (fun x : ZMod 73 => x ^ 24 - x ^ 12 + 1 = 0),
          (Polynomial.X - Polynomial.C r) ∧
      evalZ72Mod73 (Polynomial.cyclotomic 72 ℤ) = 0 ∧
      (IsUnit (6 : ZMod 73) ∧ (6 : ZMod 73) * 61 = 1) ∧
      (IsPrimitiveRoot ((5 : ZMod 73) ^ 8) 9 ∧
        ((5 : ZMod 73) ^ 18) ^ 2 = -1 ∧
        (5 : ZMod 73) ^ 9 * (5 : ZMod 73) ^ 63 = 1 ∧
        ((5 : ZMod 73) ^ 9 + (5 : ZMod 73) ^ 63) ^ 2 = 2)) ∧
    (IsPrimitiveRoot (762 : ZMod 1801) 360 ∧
      (762 : ZMod 1801) ^ 360 = 1 ∧ (762 : ZMod 1801) ^ 180 = -1 ∧
      (762 : ZMod 1801) ^ 120 ≠ 1 ∧ (762 : ZMod 1801) ^ 72 ≠ 1 ∧
      (Finset.univ.filter
        (fun x : ZMod 1801 => x ^ 360 = 1 ∧ x ^ 180 ≠ 1 ∧ x ^ 120 ≠ 1 ∧ x ^ 72 ≠ 1)).card = 96 ∧
      Polynomial.cyclotomic 360 (ZMod 1801) =
        ∏ r ∈ Finset.univ.filter
            (fun x : ZMod 1801 => x ^ 360 = 1 ∧ x ^ 180 ≠ 1 ∧ x ^ 120 ≠ 1 ∧ x ^ 72 ≠ 1),
          (Polynomial.X - Polynomial.C r) ∧
      evalZ360Mod1801 (Polynomial.cyclotomic 360 ℤ) = 0 ∧
      (IsUnit (30 : ZMod 1801) ∧ (30 : ZMod 1801) * 1741 = 1) ∧
      (((762 : ZMod 1801) ^ 90) ^ 2 = -1 ∧
        ((762 : ZMod 1801) ^ 45 + (762 : ZMod 1801) ^ 315) ^ 2 = 2 ∧
        ((762 : ZMod 1801) ^ 30 + (762 : ZMod 1801) ^ 330) ^ 2 = 3 ∧
        (1 + 2 * ((762 : ZMod 1801) ^ 72 + (762 : ZMod 1801) ^ 288)) ^ 2 = 5)) ∧
    ((∀ p : ℕ, p.Prime → p ∣ 72 → p = 2 ∨ p = 3) ∧
      (∀ p : ℕ, p.Prime → p ∣ 360 → p = 2 ∨ p = 3 ∨ p = 5) ∧
      (∀ (p n : ℕ) [Fact p.Prime], ¬ p ∣ n →
        Polynomial.Separable (Polynomial.X ^ n - 1 : Polynomial (ZMod p)) ∧
        Polynomial.Separable (Polynomial.cyclotomic n (ZMod p))) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 3 →
        Polynomial.Separable (Polynomial.X ^ 72 - 1 : Polynomial (ZMod p)) ∧
        Polynomial.Separable (Polynomial.cyclotomic 72 (ZMod p))) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 3 → p ≠ 5 →
        Polynomial.Separable (Polynomial.X ^ 360 - 1 : Polynomial (ZMod p)) ∧
        Polynomial.Separable (Polynomial.cyclotomic 360 (ZMod p)))) := by
  have : Fact (Nat.Prime 19) := ⟨prime_19⟩
  have : Fact (Nat.Prime 73) := ⟨prime_73⟩
  have : Fact (Nat.Prime 1801) := ⟨prime_1801⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, prime_19, prime_37, prime_73, prime_1801,
      by decide, by decide, by decide, by decide⟩
  · refine ⟨isPrimitiveRoot_four_zmod19, by decide, by decide, ?_, ?_⟩
    · rw [roots_filter_phi9_zmod19, isPrimitiveRoot_four_zmod19.card_primitiveRoots]
      decide
    · rw [roots_filter_phi9_zmod19, ← cyclotomic_9_zmod19]
      exact Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots isPrimitiveRoot_four_zmod19
  · refine ⟨isPrimitiveRoot_five_zmod73, by decide, by decide, by decide, ?_, ?_,
      evalZ72Mod73_cyclotomic_72, ?_, ?_⟩
    · rw [roots_filter_phi72_zmod73, isPrimitiveRoot_five_zmod73.card_primitiveRoots]
      decide
    · rw [roots_filter_phi72_zmod73, ← cyclotomic_72_zmod73]
      exact Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots isPrimitiveRoot_five_zmod73
    · exact ⟨isUnit_6_zmod73, by decide⟩
    · have hprim9_73 : IsPrimitiveRoot ((5 : ZMod 73) ^ 8) 9 := by
        have h := isPrimitiveRoot_five_zmod73.pow_of_dvd (by decide : (8 : ℕ) ≠ 0) (by decide : 8 ∣ 72)
        simpa using h
      exact ⟨hprim9_73, by decide, by decide, by decide⟩
  · refine ⟨isPrimitiveRoot_762_zmod1801, by decide, by decide, by decide, by decide, ?_, ?_,
      evalZ360Mod1801_cyclotomic_360, ?_, ⟨by decide, by decide, by decide, by decide⟩⟩
    · rw [roots_filter_prim360_zmod1801, isPrimitiveRoot_762_zmod1801.card_primitiveRoots]
      decide
    · rw [roots_filter_prim360_zmod1801]
      exact Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots isPrimitiveRoot_762_zmod1801
    · exact ⟨isUnit_30_zmod1801, by decide⟩
  · refine ⟨fun _ hp hd => prime_divisors_72 hp hd, fun _ hp hd => prime_divisors_360 hp hd,
      fun _ _ _ hndvd => separable_X_pow_sub_one_and_cyclotomic_zmod hndvd, ?_, ?_⟩
    · intro p _ hp2 hp3
      refine separable_X_pow_sub_one_and_cyclotomic_zmod (p := p) (n := 72) ?_
      intro hdvd
      rcases prime_divisors_72 (Fact.out : p.Prime) hdvd with rfl | rfl
      · exact hp2 rfl
      · exact hp3 rfl
    · intro p _ hp2 hp3 hp5
      refine separable_X_pow_sub_one_and_cyclotomic_zmod (p := p) (n := 360) ?_
      intro hdvd
      rcases prime_divisors_360 (Fact.out : p.Prime) hdvd with rfl | rfl | rfl
      · exact hp2 rfl
      · exact hp3 rfl
      · exact hp5 rfl

/-! ## Section 2: Hurwitz Order `ℋ`, `2T` Prime Blocking Classes, Odd-Prime Matrix Splitting, and LPS Ramanujan Bound -/

/-- Integer Lipschitz quaternion norm `a^2 + b^2 + c^2 + d^2`. -/
def lipNorm (q : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2

/-- Scaled-by-2 Hurwitz integer lattice `2ℋ ⊂ ℤ^4`: integer 4-tuples `(a, b, c, d)` whose entries
    all share the same parity, representing the Hurwitz quaternion `(a/2, b/2, c/2, d/2)`. -/
@[ext]
structure Hurwitz2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  parity_ab : a % 2 = b % 2
  parity_bc : b % 2 = c % 2
  parity_cd : c % 2 = d % 2
deriving DecidableEq

/-- Zero Hurwitz integer `0`. -/
def hZero : Hurwitz2 := ⟨0, 0, 0, 0, rfl, rfl, rfl⟩

/-- Unit Hurwitz integer `1` (represented as `(2, 0, 0, 0)`). -/
def hOne : Hurwitz2 := ⟨2, 0, 0, 0, rfl, rfl, rfl⟩

/-- Integer scalar multiplication on `Hurwitz2`. -/
def hScale (k : ℤ) (x : Hurwitz2) : Hurwitz2 :=
  ⟨k * x.a, k * x.b, k * x.c, k * x.d,
    by rw [Int.mul_emod, x.parity_ab, ← Int.mul_emod],
    by rw [Int.mul_emod, x.parity_bc, ← Int.mul_emod],
    by rw [Int.mul_emod, x.parity_cd, ← Int.mul_emod]⟩

/-- Quaternion conjugation on `Hurwitz2`. -/
def hConj (x : Hurwitz2) : Hurwitz2 :=
  ⟨x.a, -x.b, -x.c, -x.d,
    by have h := x.parity_ab; omega,
    by have h := x.parity_bc; omega,
    by have h := x.parity_cd; omega⟩

/-- Reduced Hurwitz quaternion norm `(a^2 + b^2 + c^2 + d^2) / 4`. -/
def hNorm (x : Hurwitz2) : ℤ :=
  (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) / 4

private lemma four_mul_hNorm (x : Hurwitz2) :
    4 * hNorm x = x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 := by
  unfold hNorm
  have hab := x.parity_ab
  have hbc := x.parity_bc
  have hcd := x.parity_cd
  set r := x.a % 2
  set qa := x.a / 2
  set qb := x.b / 2
  set qc := x.c / 2
  set qd := x.d / 2
  have ha : x.a = 2 * qa + r := by omega
  have hb : x.b = 2 * qb + r := by omega
  have hc : x.c = 2 * qc + r := by omega
  have hd : x.d = 2 * qd + r := by omega
  have hsum : x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 =
      4 * (qa ^ 2 + qb ^ 2 + qc ^ 2 + qd ^ 2 + r * (qa + qb + qc + qd) + r ^ 2) := by
    rw [ha, hb, hc, hd]; ring
  omega

lemma hMul_raw_mod (x y : Hurwitz2) :
    let ra := x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d
    let rb := x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c
    let rc := x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b
    let rd := x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a
    (2 * (ra / 2) = ra ∧ 2 * (rb / 2) = rb ∧ 2 * (rc / 2) = rc ∧ 2 * (rd / 2) = rd) ∧
    ((ra / 2) % 2 = (rb / 2) % 2 ∧ (rb / 2) % 2 = (rc / 2) % 2 ∧ (rc / 2) % 2 = (rd / 2) % 2) := by
  have hxab := x.parity_ab; have hxbc := x.parity_bc; have hxcd := x.parity_cd
  have hyab := y.parity_ab; have hybc := y.parity_bc; have hycd := y.parity_cd
  set rx := x.a % 2
  set ry := y.a % 2
  set xa := x.a / 2; set xb := x.b / 2; set xc := x.c / 2; set xd := x.d / 2
  set ya := y.a / 2; set yb := y.b / 2; set yc := y.c / 2; set yd := y.d / 2
  have hxa : x.a = 2 * xa + rx := by omega
  have hxb : x.b = 2 * xb + rx := by omega
  have hxc : x.c = 2 * xc + rx := by omega
  have hxd : x.d = 2 * xd + rx := by omega
  have hya : y.a = 2 * ya + ry := by omega
  have hyb : y.b = 2 * yb + ry := by omega
  have hyc : y.c = 2 * yc + ry := by omega
  have hyd : y.d = 2 * yd + ry := by omega
  set qa := 2 * (xa * ya - xb * yb - xc * yc - xd * yd) +
      rx * (ya - yb - yc - yd) + ry * (xa - xb - xc - xd) - rx * ry
  set qb := 2 * (xa * yb + xb * ya + xc * yd - xd * yc) +
      rx * (yb + ya + yd - yc) + ry * (xa + xb + xc - xd) + rx * ry
  set qc := 2 * (xa * yc - xb * yd + xc * ya + xd * yb) +
      rx * (yc - yd + ya + yb) + ry * (xa - xb + xc + xd) + rx * ry
  set qd := 2 * (xa * yd + xb * yc - xc * yb + xd * ya) +
      rx * (yd + yc - yb + ya) + ry * (xa + xb - xc + xd) + rx * ry
  have hra : x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d = 2 * qa := by
    rw [hxa, hxb, hxc, hxd, hya, hyb, hyc, hyd]; dsimp only [qa]; ring
  have hrb : x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c = 2 * qb := by
    rw [hxa, hxb, hxc, hxd, hya, hyb, hyc, hyd]; dsimp only [qb]; ring
  have hrc : x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b = 2 * qc := by
    rw [hxa, hxb, hxc, hxd, hya, hyb, hyc, hyd]; dsimp only [qc]; ring
  have hrd : x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a = 2 * qd := by
    rw [hxa, hxb, hxc, hxd, hya, hyb, hyc, hyd]; dsimp only [qd]; ring
  have hab_diff : qb - qa = 2 * ((xa * yb + xb * ya + xc * yd - xd * yc) -
      (xa * ya - xb * yb - xc * yc - xd * yd) + rx * (yb + yd) + ry * (xb + xc) + rx * ry) := by
    dsimp only [qa, qb]; ring
  have hbc_diff : qc - qb = 2 * ((xa * yc - xb * yd + xc * ya + xd * yb) -
      (xa * yb + xb * ya + xc * yd - xd * yc) + rx * (yc - yd) + ry * (-xb + xd)) := by
    dsimp only [qb, qc]; ring
  have hcd_diff : qd - qc = 2 * ((xa * yd + xb * yc - xc * yb + xd * ya) -
      (xa * yc - xb * yd + xc * ya + xd * yb) + rx * (yd - yb) + ry * (xb - xc)) := by
    dsimp only [qc, qd]; ring
  dsimp only
  rw [hra, hrb, hrc, hrd]
  omega

/-- Exact Hurwitz quaternion multiplication on `Hurwitz2`. -/
def hMul (x y : Hurwitz2) : Hurwitz2 :=
  ⟨(x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d) / 2,
   (x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c) / 2,
   (x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b) / 2,
   (x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a) / 2,
   (hMul_raw_mod x y).2.1,
   (hMul_raw_mod x y).2.2.1,
   (hMul_raw_mod x y).2.2.2⟩

private lemma two_mul_hMul_a (x y : Hurwitz2) :
    2 * (hMul x y).a = x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d :=
  (hMul_raw_mod x y).1.1

private lemma two_mul_hMul_b (x y : Hurwitz2) :
    2 * (hMul x y).b = x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c :=
  (hMul_raw_mod x y).1.2.1

private lemma two_mul_hMul_c (x y : Hurwitz2) :
    2 * (hMul x y).c = x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b :=
  (hMul_raw_mod x y).1.2.2.1

private lemma two_mul_hMul_d (x y : Hurwitz2) :
    2 * (hMul x y).d = x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a :=
  (hMul_raw_mod x y).1.2.2.2

private lemma hNorm_hMul (x y : Hurwitz2) : hNorm (hMul x y) = hNorm x * hNorm y := by
  have hxy := four_mul_hNorm (hMul x y)
  have hx := four_mul_hNorm x
  have hy := four_mul_hNorm y
  have ha := two_mul_hMul_a x y
  have hb := two_mul_hMul_b x y
  have hc := two_mul_hMul_c x y
  have hd := two_mul_hMul_d x y
  have h16 : 16 * hNorm (hMul x y) = 16 * (hNorm x * hNorm y) := by
    calc
      16 * hNorm (hMul x y)
          = (2 * (hMul x y).a) ^ 2 + (2 * (hMul x y).b) ^ 2 +
              (2 * (hMul x y).c) ^ 2 + (2 * (hMul x y).d) ^ 2 := by linarith
      _ = (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) *
              (y.a ^ 2 + y.b ^ 2 + y.c ^ 2 + y.d ^ 2) := by rw [ha, hb, hc, hd]; ring
      _ = (4 * hNorm x) * (4 * hNorm y) := by rw [hx, hy]
      _ = 16 * (hNorm x * hNorm y) := by ring
  omega

private lemma hNorm_hConj (x : Hurwitz2) : hNorm (hConj x) = hNorm x := by
  have h1 := four_mul_hNorm (hConj x)
  have h2 := four_mul_hNorm x
  have ha : (hConj x).a = x.a := rfl
  have hb : (hConj x).b = -x.b := rfl
  have hc : (hConj x).c = -x.c := rfl
  have hd : (hConj x).d = -x.d := rfl
  rw [ha, hb, hc, hd] at h1
  have hsq : x.a ^ 2 + (-x.b) ^ 2 + (-x.c) ^ 2 + (-x.d) ^ 2 =
      x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 := by ring
  omega

private lemma hMul_assoc (x y z : Hurwitz2) : hMul (hMul x y) z = hMul x (hMul y z) := by
  have hxy_a := two_mul_hMul_a x y; have hxy_b := two_mul_hMul_b x y
  have hxy_c := two_mul_hMul_c x y; have hxy_d := two_mul_hMul_d x y
  have hyz_a := two_mul_hMul_a y z; have hyz_b := two_mul_hMul_b y z
  have hyz_c := two_mul_hMul_c y z; have hyz_d := two_mul_hMul_d y z
  have hl_a := two_mul_hMul_a (hMul x y) z; have hl_b := two_mul_hMul_b (hMul x y) z
  have hl_c := two_mul_hMul_c (hMul x y) z; have hl_d := two_mul_hMul_d (hMul x y) z
  have hr_a := two_mul_hMul_a x (hMul y z); have hr_b := two_mul_hMul_b x (hMul y z)
  have hr_c := two_mul_hMul_c x (hMul y z); have hr_d := two_mul_hMul_d x (hMul y z)
  ext
  · have h4 : 4 * (hMul (hMul x y) z).a = 4 * (hMul x (hMul y z)).a := by
      calc 4 * (hMul (hMul x y) z).a = 2 * (2 * (hMul (hMul x y) z).a) := by ring
        _ = (2 * (hMul x y).a) * z.a - (2 * (hMul x y).b) * z.b -
            (2 * (hMul x y).c) * z.c - (2 * (hMul x y).d) * z.d := by rw [hl_a]; ring
        _ = x.a * (2 * (hMul y z).a) - x.b * (2 * (hMul y z).b) -
            x.c * (2 * (hMul y z).c) - x.d * (2 * (hMul y z).d) := by
              rw [hxy_a, hxy_b, hxy_c, hxy_d, hyz_a, hyz_b, hyz_c, hyz_d]; ring
        _ = 4 * (hMul x (hMul y z)).a := by linarith [hr_a]
    omega
  · have h4 : 4 * (hMul (hMul x y) z).b = 4 * (hMul x (hMul y z)).b := by
      calc 4 * (hMul (hMul x y) z).b = 2 * (2 * (hMul (hMul x y) z).b) := by ring
        _ = (2 * (hMul x y).a) * z.b + (2 * (hMul x y).b) * z.a +
            (2 * (hMul x y).c) * z.d - (2 * (hMul x y).d) * z.c := by rw [hl_b]; ring
        _ = x.a * (2 * (hMul y z).b) + x.b * (2 * (hMul y z).a) +
            x.c * (2 * (hMul y z).d) - x.d * (2 * (hMul y z).c) := by
              rw [hxy_a, hxy_b, hxy_c, hxy_d, hyz_a, hyz_b, hyz_c, hyz_d]; ring
        _ = 4 * (hMul x (hMul y z)).b := by linarith [hr_b]
    omega
  · have h4 : 4 * (hMul (hMul x y) z).c = 4 * (hMul x (hMul y z)).c := by
      calc 4 * (hMul (hMul x y) z).c = 2 * (2 * (hMul (hMul x y) z).c) := by ring
        _ = (2 * (hMul x y).a) * z.c - (2 * (hMul x y).b) * z.d +
            (2 * (hMul x y).c) * z.a + (2 * (hMul x y).d) * z.b := by rw [hl_c]; ring
        _ = x.a * (2 * (hMul y z).c) - x.b * (2 * (hMul y z).d) +
            x.c * (2 * (hMul y z).a) + x.d * (2 * (hMul y z).b) := by
              rw [hxy_a, hxy_b, hxy_c, hxy_d, hyz_a, hyz_b, hyz_c, hyz_d]; ring
        _ = 4 * (hMul x (hMul y z)).c := by linarith [hr_c]
    omega
  · have h4 : 4 * (hMul (hMul x y) z).d = 4 * (hMul x (hMul y z)).d := by
      calc 4 * (hMul (hMul x y) z).d = 2 * (2 * (hMul (hMul x y) z).d) := by ring
        _ = (2 * (hMul x y).a) * z.d + (2 * (hMul x y).b) * z.c -
            (2 * (hMul x y).c) * z.b + (2 * (hMul x y).d) * z.a := by rw [hl_d]; ring
        _ = x.a * (2 * (hMul y z).d) + x.b * (2 * (hMul y z).c) -
            x.c * (2 * (hMul y z).b) + x.d * (2 * (hMul y z).a) := by
              rw [hxy_a, hxy_b, hxy_c, hxy_d, hyz_a, hyz_b, hyz_c, hyz_d]; ring
        _ = 4 * (hMul x (hMul y z)).d := by linarith [hr_d]
    omega

private lemma hMul_hOne (x : Hurwitz2) : hMul x hOne = x := by
  have ha := two_mul_hMul_a x hOne; have hb := two_mul_hMul_b x hOne
  have hc := two_mul_hMul_c x hOne; have hd := two_mul_hMul_d x hOne
  rw [show hOne.a = 2 from rfl, show hOne.b = 0 from rfl,
    show hOne.c = 0 from rfl, show hOne.d = 0 from rfl] at ha hb hc hd
  ext <;> omega

private lemma hOne_hMul (x : Hurwitz2) : hMul hOne x = x := by
  have ha := two_mul_hMul_a hOne x; have hb := two_mul_hMul_b hOne x
  have hc := two_mul_hMul_c hOne x; have hd := two_mul_hMul_d hOne x
  rw [show hOne.a = 2 from rfl, show hOne.b = 0 from rfl,
    show hOne.c = 0 from rfl, show hOne.d = 0 from rfl] at ha hb hc hd
  ext <;> omega

private lemma hMul_hScale_right (x y : Hurwitz2) (k : ℤ) :
    hMul x (hScale k y) = hScale k (hMul x y) := by
  have ha := two_mul_hMul_a x (hScale k y); have hb := two_mul_hMul_b x (hScale k y)
  have hc := two_mul_hMul_c x (hScale k y); have hd := two_mul_hMul_d x (hScale k y)
  have ha' := two_mul_hMul_a x y; have hb' := two_mul_hMul_b x y
  have hc' := two_mul_hMul_c x y; have hd' := two_mul_hMul_d x y
  rw [show (hScale k y).a = k * y.a from rfl, show (hScale k y).b = k * y.b from rfl,
    show (hScale k y).c = k * y.c from rfl, show (hScale k y).d = k * y.d from rfl] at ha hb hc hd
  ext
  · change (hMul x (hScale k y)).a = k * (hMul x y).a
    have h2 : 2 * (hMul x (hScale k y)).a = 2 * (k * (hMul x y).a) := by linear_combination ha - k * ha'
    omega
  · change (hMul x (hScale k y)).b = k * (hMul x y).b
    have h2 : 2 * (hMul x (hScale k y)).b = 2 * (k * (hMul x y).b) := by linear_combination hb - k * hb'
    omega
  · change (hMul x (hScale k y)).c = k * (hMul x y).c
    have h2 : 2 * (hMul x (hScale k y)).c = 2 * (k * (hMul x y).c) := by linear_combination hc - k * hc'
    omega
  · change (hMul x (hScale k y)).d = k * (hMul x y).d
    have h2 : 2 * (hMul x (hScale k y)).d = 2 * (k * (hMul x y).d) := by linear_combination hd - k * hd'
    omega

private lemma hMul_hScale_left (k : ℤ) (x y : Hurwitz2) :
    hMul (hScale k x) y = hScale k (hMul x y) := by
  have ha := two_mul_hMul_a (hScale k x) y; have hb := two_mul_hMul_b (hScale k x) y
  have hc := two_mul_hMul_c (hScale k x) y; have hd := two_mul_hMul_d (hScale k x) y
  have ha' := two_mul_hMul_a x y; have hb' := two_mul_hMul_b x y
  have hc' := two_mul_hMul_c x y; have hd' := two_mul_hMul_d x y
  rw [show (hScale k x).a = k * x.a from rfl, show (hScale k x).b = k * x.b from rfl,
    show (hScale k x).c = k * x.c from rfl, show (hScale k x).d = k * x.d from rfl] at ha hb hc hd
  ext
  · change (hMul (hScale k x) y).a = k * (hMul x y).a
    have h2 : 2 * (hMul (hScale k x) y).a = 2 * (k * (hMul x y).a) := by linear_combination ha - k * ha'
    omega
  · change (hMul (hScale k x) y).b = k * (hMul x y).b
    have h2 : 2 * (hMul (hScale k x) y).b = 2 * (k * (hMul x y).b) := by linear_combination hb - k * hb'
    omega
  · change (hMul (hScale k x) y).c = k * (hMul x y).c
    have h2 : 2 * (hMul (hScale k x) y).c = 2 * (k * (hMul x y).c) := by linear_combination hc - k * hc'
    omega
  · change (hMul (hScale k x) y).d = k * (hMul x y).d
    have h2 : 2 * (hMul (hScale k x) y).d = 2 * (k * (hMul x y).d) := by linear_combination hd - k * hd'
    omega

private lemma hMul_hConj (x : Hurwitz2) : hMul x (hConj x) = hScale (hNorm x) hOne := by
  have ha := two_mul_hMul_a x (hConj x); have hb := two_mul_hMul_b x (hConj x)
  have hc := two_mul_hMul_c x (hConj x); have hd := two_mul_hMul_d x (hConj x)
  have hn := four_mul_hNorm x
  rw [show (hConj x).a = x.a from rfl, show (hConj x).b = -x.b from rfl,
    show (hConj x).c = -x.c from rfl, show (hConj x).d = -x.d from rfl] at ha hb hc hd
  ext
  · change (hMul x (hConj x)).a = hNorm x * 2; linarith
  · change (hMul x (hConj x)).b = hNorm x * 0; linarith
  · change (hMul x (hConj x)).c = hNorm x * 0; linarith
  · change (hMul x (hConj x)).d = hNorm x * 0; linarith

private lemma hConj_hMul (x : Hurwitz2) : hMul (hConj x) x = hScale (hNorm x) hOne := by
  have ha := two_mul_hMul_a (hConj x) x; have hb := two_mul_hMul_b (hConj x) x
  have hc := two_mul_hMul_c (hConj x) x; have hd := two_mul_hMul_d (hConj x) x
  have hn := four_mul_hNorm x
  rw [show (hConj x).a = x.a from rfl, show (hConj x).b = -x.b from rfl,
    show (hConj x).c = -x.c from rfl, show (hConj x).d = -x.d from rfl] at ha hb hc hd
  ext
  · change (hMul (hConj x) x).a = hNorm x * 2; linarith
  · change (hMul (hConj x) x).b = hNorm x * 0; linarith
  · change (hMul (hConj x) x).c = hNorm x * 0; linarith
  · change (hMul (hConj x) x).d = hNorm x * 0; linarith

private lemma hNorm_pos_of_ne_zero {x : Hurwitz2} (hx : x ≠ hZero) : 0 < hNorm x := by
  have hn := four_mul_hNorm x
  have hge : 0 ≤ hNorm x := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
  rcases hge.eq_or_lt with h0 | hpos
  · exfalso
    rw [← h0, mul_zero] at hn
    have ha : x.a = 0 := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
    have hb : x.b = 0 := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
    have hc : x.c = 0 := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
    have hd : x.d = 0 := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
    exact hx (by ext <;> simp [hZero, ha, hb, hc, hd])
  · exact hpos

private lemma hScale_eq_hScale_cancel {k : ℤ} (hk : k ≠ 0) {x y : Hurwitz2}
    (h : hScale k x = hScale k y) : x = y := by
  ext
  · exact mul_left_cancel₀ hk (congrArg Hurwitz2.a h)
  · exact mul_left_cancel₀ hk (congrArg Hurwitz2.b h)
  · exact mul_left_cancel₀ hk (congrArg Hurwitz2.c h)
  · exact mul_left_cancel₀ hk (congrArg Hurwitz2.d h)

private lemma hMul_right_cancel {x y z : Hurwitz2} (hz : z ≠ hZero)
    (h : hMul x z = hMul y z) : x = y := by
  have h1 := congrArg (fun w => hMul w (hConj z)) h
  rw [hMul_assoc, hMul_assoc, hMul_hConj, hMul_hScale_right, hMul_hScale_right,
    hMul_hOne, hMul_hOne] at h1
  exact hScale_eq_hScale_cancel (hNorm_pos_of_ne_zero hz).ne' h1

/-- Helper constructor for even-coordinate (Lipschitz) Hurwitz integers `2 * (a, b, c, d)`. -/
def mkEven (a b c d : ℤ) : Hurwitz2 :=
  ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩

/-- Helper constructor for odd-coordinate half-integer units `(sa, sb, sc, sd)` with `±1` entries. -/
def mkHalfUnit (sa sb sc sd : ℤ) (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1)
    (hc : sc = 1 ∨ sc = -1) (hd : sd = 1 ∨ sd = -1) : Hurwitz2 :=
  ⟨sa, sb, sc, sd, by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide,
    by rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide,
    by rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide⟩

/-- The exact 24-element binary tetrahedral unit group `2T = ℋ×` inside `Hurwitz2`. -/
def units2T : Finset Hurwitz2 :=
  { mkEven 1 0 0 0, mkEven (-1) 0 0 0,
    mkEven 0 1 0 0, mkEven 0 (-1) 0 0,
    mkEven 0 0 1 0, mkEven 0 0 (-1) 0,
    mkEven 0 0 0 1, mkEven 0 0 0 (-1),
    mkHalfUnit 1 1 1 1 (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl),
    mkHalfUnit 1 1 1 (-1) (.inl rfl) (.inl rfl) (.inl rfl) (.inr rfl),
    mkHalfUnit 1 1 (-1) 1 (.inl rfl) (.inl rfl) (.inr rfl) (.inl rfl),
    mkHalfUnit 1 1 (-1) (-1) (.inl rfl) (.inl rfl) (.inr rfl) (.inr rfl),
    mkHalfUnit 1 (-1) 1 1 (.inl rfl) (.inr rfl) (.inl rfl) (.inl rfl),
    mkHalfUnit 1 (-1) 1 (-1) (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl),
    mkHalfUnit 1 (-1) (-1) 1 (.inl rfl) (.inr rfl) (.inr rfl) (.inl rfl),
    mkHalfUnit 1 (-1) (-1) (-1) (.inl rfl) (.inr rfl) (.inr rfl) (.inr rfl),
    mkHalfUnit (-1) 1 1 1 (.inr rfl) (.inl rfl) (.inl rfl) (.inl rfl),
    mkHalfUnit (-1) 1 1 (-1) (.inr rfl) (.inl rfl) (.inl rfl) (.inr rfl),
    mkHalfUnit (-1) 1 (-1) 1 (.inr rfl) (.inl rfl) (.inr rfl) (.inl rfl),
    mkHalfUnit (-1) 1 (-1) (-1) (.inr rfl) (.inl rfl) (.inr rfl) (.inr rfl),
    mkHalfUnit (-1) (-1) 1 1 (.inr rfl) (.inr rfl) (.inl rfl) (.inl rfl),
    mkHalfUnit (-1) (-1) 1 (-1) (.inr rfl) (.inr rfl) (.inl rfl) (.inr rfl),
    mkHalfUnit (-1) (-1) (-1) 1 (.inr rfl) (.inr rfl) (.inr rfl) (.inl rfl),
    mkHalfUnit (-1) (-1) (-1) (-1) (.inr rfl) (.inr rfl) (.inr rfl) (.inr rfl) }

private lemma units2T_card : units2T.card = 24 := by decide

private lemma int_sq_eq_one_iff (z : ℤ) : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have hfac : (z - 1) * (z + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

private lemma int_sq_eq_four_iff (z : ℤ) : z ^ 2 = 4 ↔ z = 2 ∨ z = -2 := by
  constructor
  · intro h
    have hfac : (z - 2) * (z + 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

private lemma int_one_le_sq {z : ℤ} (hz : z ≠ 0) : 1 ≤ z ^ 2 := by
  rcases lt_or_gt_of_ne hz with h | h <;> nlinarith

private lemma int_sq_le_three_cases {z : ℤ} (hz : z ^ 2 ≤ 3) :
    z = -1 ∨ z = 0 ∨ z = 1 := by
  have h1 : -2 < z := by nlinarith
  have h2 : z < 2 := by nlinarith
  omega

private lemma int_sq_le_eight_cases {z : ℤ} (hz : z ^ 2 ≤ 8) :
    z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
  have h1 : -3 < z := by nlinarith
  have h2 : z < 3 := by nlinarith
  omega

private lemma mem_units2T_iff (u : Hurwitz2) : u ∈ units2T ↔ hNorm u = 1 := by
  constructor
  · intro hu
    fin_cases hu <;> decide
  · intro hn
    have h4 := four_mul_hNorm u
    rw [hn] at h4
    have hab := u.parity_ab; have hbc := u.parity_bc; have hcd := u.parity_cd
    rcases Int.emod_two_eq_zero_or_one u.a with hpar | hpar
    · set qa := u.a / 2; set qb := u.b / 2; set qc := u.c / 2; set qd := u.d / 2
      have ha : u.a = 2 * qa := by omega
      have hb : u.b = 2 * qb := by omega
      have hc : u.c = 2 * qc := by omega
      have hd : u.d = 2 * qd := by omega
      have hq : qa ^ 2 + qb ^ 2 + qc ^ 2 + qd ^ 2 = 1 := by rw [ha, hb, hc, hd] at h4; linarith
      have hqa : qa = -1 ∨ qa = 0 ∨ qa = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg qb, sq_nonneg qc, sq_nonneg qd])
      have hqb : qb = -1 ∨ qb = 0 ∨ qb = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg qa, sq_nonneg qc, sq_nonneg qd])
      have hqc : qc = -1 ∨ qc = 0 ∨ qc = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg qa, sq_nonneg qb, sq_nonneg qd])
      have hqd : qd = -1 ∨ qd = 0 ∨ qd = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg qa, sq_nonneg qb, sq_nonneg qc])
      have heven_in : ∀ a b c d : ℤ,
          (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) →
          (c = -1 ∨ c = 0 ∨ c = 1) → (d = -1 ∨ d = 0 ∨ d = 1) →
          a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 → mkEven a b c d ∈ units2T := by
        rintro a b c d (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) h <;>
          first | (exfalso; norm_num at h) | decide
      have hu_eq : u = mkEven qa qb qc qd := by ext <;> simp [mkEven, ha, hb, hc, hd]
      rw [hu_eq]
      exact heven_in qa qb qc qd hqa hqb hqc hqd hq
    · have ha_ne : u.a ≠ 0 := by omega
      have hb_ne : u.b ≠ 0 := by omega
      have hc_ne : u.c ≠ 0 := by omega
      have hd_ne : u.d ≠ 0 := by omega
      have ha_ge : 1 ≤ u.a ^ 2 := int_one_le_sq ha_ne
      have hb_ge : 1 ≤ u.b ^ 2 := int_one_le_sq hb_ne
      have hc_ge : 1 ≤ u.c ^ 2 := int_one_le_sq hc_ne
      have hd_ge : 1 ≤ u.d ^ 2 := int_one_le_sq hd_ne
      have ha1 : u.a = 1 ∨ u.a = -1 := (int_sq_eq_one_iff u.a).mp (by linarith)
      have hb1 : u.b = 1 ∨ u.b = -1 := (int_sq_eq_one_iff u.b).mp (by linarith)
      have hc1 : u.c = 1 ∨ u.c = -1 := (int_sq_eq_one_iff u.c).mp (by linarith)
      have hd1 : u.d = 1 ∨ u.d = -1 := (int_sq_eq_one_iff u.d).mp (by linarith)
      have hodd_in : ∀ s1 s2 s3 s4 : ℤ,
          (hs1 : s1 = 1 ∨ s1 = -1) → (hs2 : s2 = 1 ∨ s2 = -1) →
          (hs3 : s3 = 1 ∨ s3 = -1) → (hs4 : s4 = 1 ∨ s4 = -1) →
          mkHalfUnit s1 s2 s3 s4 hs1 hs2 hs3 hs4 ∈ units2T := by
        rintro s1 s2 s3 s4 (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> decide
      have hu_eq : u = mkHalfUnit u.a u.b u.c u.d ha1 hb1 hc1 hd1 := by ext <;> rfl
      rw [hu_eq]
      exact hodd_in u.a u.b u.c u.d ha1 hb1 hc1 hd1

private lemma units2T_mul_mem {u v : Hurwitz2} (hu : u ∈ units2T) (hv : v ∈ units2T) :
    hMul u v ∈ units2T := by
  rw [mem_units2T_iff, hNorm_hMul, (mem_units2T_iff u).mp hu, (mem_units2T_iff v).mp hv, mul_one]

private lemma units2T_conj_mem {u : Hurwitz2} (hu : u ∈ units2T) : hConj u ∈ units2T := by
  rw [mem_units2T_iff, hNorm_hConj, (mem_units2T_iff u).mp hu]

/-- Canonical `p + 1 = 4` right-coset representatives of norm `3` (`i ± j ± k`). -/
def reps3 : Finset Hurwitz2 :=
  { mkEven 0 1 1 1, mkEven 0 1 1 (-1), mkEven 0 1 (-1) 1, mkEven 0 1 (-1) (-1) }

/-- Canonical `p + 1 = 6` right-coset representatives of norm `5` (`2 ± i, 2 ± j, 2 ± k`). -/
def reps5 : Finset Hurwitz2 :=
  { mkEven 2 1 0 0, mkEven 2 (-1) 0 0,
    mkEven 2 0 1 0, mkEven 2 0 (-1) 0,
    mkEven 2 0 0 1, mkEven 2 0 0 (-1) }

/-- Canonical `p + 1 = 8` right-coset representatives of norm `7` (`2 ± i ± j ± k`). -/
def reps7 : Finset Hurwitz2 :=
  { mkEven 2 1 1 1, mkEven 2 1 1 (-1), mkEven 2 1 (-1) 1, mkEven 2 1 (-1) (-1),
    mkEven 2 (-1) 1 1, mkEven 2 (-1) 1 (-1), mkEven 2 (-1) (-1) 1, mkEven 2 (-1) (-1) (-1) }

/-- Union of left `2T`-orbits over a finite set of right-coset representatives. -/
def hurwitzOrbits (reps : Finset Hurwitz2) : Finset Hurwitz2 :=
  reps.biUnion (fun r => units2T.image (fun u => hMul u r))

private lemma hurwitzOrbits_card_and_disjoint {p : ℕ} (hp : 0 < p) (reps : Finset Hurwitz2)
    (hnorm : ∀ r ∈ reps, hNorm r = (p : ℤ))
    (hsep : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → ¬ ((p : ℤ) ∣ (hMul r₁ (hConj r₂)).a)) :
    (reps : Set Hurwitz2).PairwiseDisjoint (fun r => units2T.image (fun u => hMul u r)) ∧
    (∀ r ∈ reps, (units2T.image (fun u => hMul u r)).card = 24) ∧
    (hurwitzOrbits reps).card = 24 * reps.card := by
  have hr_ne : ∀ r ∈ reps, r ≠ hZero := by
    intro r hr h0
    have hn := hnorm r hr
    rw [h0] at hn
    have h0n : hNorm hZero = 0 := by decide
    omega
  have hdisj : (reps : Set Hurwitz2).PairwiseDisjoint (fun r => units2T.image (fun u => hMul u r)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨u₂, hu₂, hEq⟩
    have hmul := congrArg (fun w => hMul (hConj u₁) (hMul w (hConj r₂))) hEq.symm
    dsimp only at hmul
    rw [← hMul_assoc, ← hMul_assoc, hConj_hMul, (mem_units2T_iff u₁).mp hu₁] at hmul
    have hscale1 : hScale 1 hOne = hOne := by ext <;> simp [hScale, hOne]
    rw [hscale1, hOne_hMul] at hmul
    rw [hMul_assoc u₂ r₂ (hConj r₂), hMul_hConj, hnorm r₂ hr₂,
      hMul_hScale_right, hMul_hOne, hMul_hScale_right] at hmul
    have ha := congrArg Hurwitz2.a hmul
    simp only [hScale] at ha
    exact hsep r₁ hr₁ r₂ hr₂ hne ⟨(hMul (hConj u₁) u₂).a, ha⟩
  have hcard_each : ∀ r ∈ reps, (units2T.image (fun u => hMul u r)).card = 24 := by
    intro r hr
    rw [Finset.card_image_of_injOn]
    · exact units2T_card
    · intro u₁ _ u₂ _ hEq
      exact hMul_right_cancel (hr_ne r hr) hEq
  have hcard_tot : (hurwitzOrbits reps).card = 24 * reps.card := by
    unfold hurwitzOrbits
    rw [Finset.card_biUnion hdisj]
    calc
      ∑ r ∈ reps, (units2T.image (fun u => hMul u r)).card = ∑ _r ∈ reps, 24 :=
        Finset.sum_congr rfl hcard_each
      _ = reps.card * 24 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 24 * reps.card := Nat.mul_comm _ _
  exact ⟨hdisj, hcard_each, hcard_tot⟩

private lemma exists_unit_mul_even (x : Hurwitz2) :
    ∃ u ∈ units2T, (hMul u x).a % 2 = 0 := by
  rcases Int.emod_two_eq_zero_or_one x.a with hev | hodd
  · refine ⟨hOne, by decide, ?_⟩
    rw [hOne_hMul]
    exact hev
  · have hab := x.parity_ab; have hbc := x.parity_bc; have hcd := x.parity_cd
    let sa : ℤ := if x.a % 4 = 1 then 1 else -1
    let sb : ℤ := if x.b % 4 = 1 then -1 else 1
    let sc : ℤ := if x.c % 4 = 1 then -1 else 1
    let sd : ℤ := if x.d % 4 = 1 then -1 else 1
    have hsa : sa = 1 ∨ sa = -1 := by dsimp only [sa]; split_ifs <;> simp
    have hsb : sb = 1 ∨ sb = -1 := by dsimp only [sb]; split_ifs <;> simp
    have hsc : sc = 1 ∨ sc = -1 := by dsimp only [sc]; split_ifs <;> simp
    have hsd : sd = 1 ∨ sd = -1 := by dsimp only [sd]; split_ifs <;> simp
    let u : Hurwitz2 := mkHalfUnit sa sb sc sd hsa hsb hsc hsd
    have hu_mem : u ∈ units2T := by
      rw [mem_units2T_iff]
      have h4 := four_mul_hNorm u
      have hsqa : sa ^ 2 = 1 := (int_sq_eq_one_iff sa).mpr hsa
      have hsqb : sb ^ 2 = 1 := (int_sq_eq_one_iff sb).mpr hsb
      have hsqc : sc ^ 2 = 1 := (int_sq_eq_one_iff sc).mpr hsc
      have hsqd : sd ^ 2 = 1 := (int_sq_eq_one_iff sd).mpr hsd
      rw [show u.a = sa from rfl, show u.b = sb from rfl,
        show u.c = sc from rfl, show u.d = sd from rfl] at h4
      omega
    refine ⟨u, hu_mem, ?_⟩
    have ha2 := two_mul_hMul_a u x
    rw [show u.a = sa from rfl, show u.b = sb from rfl,
      show u.c = sc from rfl, show u.d = sd from rfl] at ha2
    have hta : (sa * x.a) % 4 = 1 := by dsimp only [sa]; split_ifs <;> omega
    have htb : (-sb * x.b) % 4 = 1 := by dsimp only [sb]; split_ifs <;> omega
    have htc : (-sc * x.c) % 4 = 1 := by dsimp only [sc]; split_ifs <;> omega
    have htd : (-sd * x.d) % 4 = 1 := by dsimp only [sd]; split_ifs <;> omega
    have hsum : (sa * x.a - sb * x.b - sc * x.c - sd * x.d) % 4 = 0 := by
      have hrew : sa * x.a - sb * x.b - sc * x.c - sd * x.d =
          sa * x.a + (-sb * x.b) + (-sc * x.c) + (-sd * x.d) := by ring
      rw [hrew]
      omega
    omega

private lemma mem_hurwitzOrbits_of_unit_mul {reps : Finset Hurwitz2} {x u r : Hurwitz2}
    (hu : u ∈ units2T) (hr : r ∈ reps) (hEq : hMul u x = r) :
    x ∈ hurwitzOrbits reps := by
  unfold hurwitzOrbits
  rw [Finset.mem_biUnion]
  refine ⟨r, hr, Finset.mem_image.mpr ⟨hConj u, units2T_conj_mem hu, ?_⟩⟩
  rw [← hEq, ← hMul_assoc, hConj_hMul, (mem_units2T_iff u).mp hu]
  have hscale1 : hScale 1 hOne = hOne := by ext <;> simp [hScale, hOne]
  rw [hscale1, hOne_hMul]

private lemma hMul_mkEven (a b c d p q r s : ℤ) :
    hMul (mkEven a b c d) (mkEven p q r s) =
      mkEven (a * p - b * q - c * r - d * s)
             (a * q + b * p + c * s - d * r)
             (a * r - b * s + c * p + d * q)
             (a * s + b * r - c * q + d * p) := by
  have ha := two_mul_hMul_a (mkEven a b c d) (mkEven p q r s)
  have hb := two_mul_hMul_b (mkEven a b c d) (mkEven p q r s)
  have hc := two_mul_hMul_c (mkEven a b c d) (mkEven p q r s)
  have hd := two_mul_hMul_d (mkEven a b c d) (mkEven p q r s)
  simp only [mkEven] at ha hb hc hd ⊢
  ext <;> linarith

private lemma exists_q8_unit_bringing_two_to_front {v0 v1 v2 v3 : ℤ}
    (h2 : v0 = 2 ∨ v0 = -2 ∨ v1 = 2 ∨ v1 = -2 ∨ v2 = 2 ∨ v2 = -2 ∨ v3 = 2 ∨ v3 = -2) :
    ∃ q ∈ units2T, ∃ w1 w2 w3 : ℤ,
      hMul q (mkEven v0 v1 v2 v3) = mkEven 2 w1 w2 w3 := by
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨mkEven 1 0 0 0, by decide, v1, v2, v3, by rw [hMul_mkEven]; ext <;> simp [mkEven]⟩
  · exact ⟨mkEven (-1) 0 0 0, by decide, -v1, -v2, -v3, by rw [hMul_mkEven]; ext <;> simp [mkEven]⟩
  · exact ⟨mkEven 0 (-1) 0 0, by decide, -v0, v3, -v2, by rw [hMul_mkEven]; ext <;> simp [mkEven]⟩
  · exact ⟨mkEven 0 1 0 0, by decide, v0, -v3, v2, by rw [hMul_mkEven]; ext <;> simp [mkEven]⟩
  · exact ⟨mkEven 0 0 (-1) 0, by decide, -v3, -v0, v1, by rw [hMul_mkEven]; ext <;> simp [mkEven]⟩
  · exact ⟨mkEven 0 0 1 0, by decide, v3, v0, -v1, by rw [hMul_mkEven]; ext <;> simp [mkEven]⟩
  · exact ⟨mkEven 0 0 0 (-1), by decide, v2, -v1, -v0, by rw [hMul_mkEven]; ext <;> simp [mkEven]⟩
  · exact ⟨mkEven 0 0 0 1, by decide, -v2, v1, v0, by rw [hMul_mkEven]; ext <;> simp [mkEven]⟩

private lemma mem_hurwitzOrbits_reps3_iff (x : Hurwitz2) :
    x ∈ hurwitzOrbits reps3 ↔ hNorm x = 3 := by
  constructor
  · intro hx
    unfold hurwitzOrbits at hx
    rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hru⟩
    rcases Finset.mem_image.mp hru with ⟨u, hu, rfl⟩
    rw [hNorm_hMul, (mem_units2T_iff u).mp hu, one_mul]
    fin_cases hr <;> decide
  · intro hx
    obtain ⟨u0, hu0, hev⟩ := exists_unit_mul_even x
    set y := hMul u0 x
    have hy_norm : hNorm y = 3 := by rw [hNorm_hMul, (mem_units2T_iff u0).mp hu0, one_mul, hx]
    have hab := y.parity_ab; have hbc := y.parity_bc; have hcd := y.parity_cd
    set v0 := y.a / 2; set v1 := y.b / 2; set v2 := y.c / 2; set v3 := y.d / 2
    have hy_eq : y = mkEven v0 v1 v2 v3 := by ext <;> simp [mkEven] <;> omega
    have hsum : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 3 := by
      have h4 := four_mul_hNorm y
      rw [hy_norm, hy_eq] at h4
      simp only [mkEven] at h4
      linarith
    have hzero : v0 = 0 ∨ v1 = 0 ∨ v2 = 0 ∨ v3 = 0 := by
      by_contra hne
      push Not at hne
      rcases hne with ⟨h0, h1, h2, h3⟩
      have s0 : 1 ≤ v0 ^ 2 := int_one_le_sq h0
      have s1 : 1 ≤ v1 ^ 2 := int_one_le_sq h1
      have s2 : 1 ≤ v2 ^ 2 := int_one_le_sq h2
      have s3 : 1 ≤ v3 ^ 2 := int_one_le_sq h3
      linarith
    have hstep1 : ∃ q1 ∈ units2T, ∃ w1 w2 w3 : ℤ, hMul q1 y = mkEven 0 w1 w2 w3 := by
      rw [hy_eq]
      rcases hzero with h0 | h1 | h2 | h3
      · exact ⟨mkEven 1 0 0 0, by decide, v1, v2, v3, by rw [h0, hMul_mkEven]; ext <;> simp [mkEven]⟩
      · exact ⟨mkEven 0 1 0 0, by decide, v0, -v3, v2, by rw [h1, hMul_mkEven]; ext <;> simp [mkEven]⟩
      · exact ⟨mkEven 0 0 1 0, by decide, v3, v0, -v1, by rw [h2, hMul_mkEven]; ext <;> simp [mkEven]⟩
      · exact ⟨mkEven 0 0 0 1, by decide, -v2, v1, v0, by rw [h3, hMul_mkEven]; ext <;> simp [mkEven]⟩
    obtain ⟨q1, hq1, w1, w2, w3, hq1y⟩ := hstep1
    have hw_norm : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 3 := by
      have hn : hNorm (mkEven 0 w1 w2 w3) = 3 := by
        rw [← hq1y, hNorm_hMul, (mem_units2T_iff q1).mp hq1, one_mul, hy_norm]
      have h4 := four_mul_hNorm (mkEven 0 w1 w2 w3)
      rw [hn] at h4
      simp only [mkEven] at h4
      linarith
    have hw1 : w1 = -1 ∨ w1 = 0 ∨ w1 = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg w2, sq_nonneg w3])
    have hw2 : w2 = -1 ∨ w2 = 0 ∨ w2 = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg w1, sq_nonneg w3])
    have hw3 : w3 = -1 ∨ w3 = 0 ∨ w3 = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg w1, sq_nonneg w2])
    rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with rfl | rfl | rfl <;>
      rcases hw3 with rfl | rfl | rfl <;> (try (exfalso; norm_num at hw_norm))
    · refine mem_hurwitzOrbits_of_unit_mul (units2T_mul_mem (by decide : mkEven (-1) 0 0 0 ∈ units2T)
        (units2T_mul_mem hq1 hu0)) (by decide : mkEven 0 1 1 1 ∈ reps3) ?_
      rw [hMul_assoc, hMul_assoc, hq1y, hMul_mkEven]; ext <;> simp [mkEven]
    · refine mem_hurwitzOrbits_of_unit_mul (units2T_mul_mem (by decide : mkEven (-1) 0 0 0 ∈ units2T)
        (units2T_mul_mem hq1 hu0)) (by decide : mkEven 0 1 1 (-1) ∈ reps3) ?_
      rw [hMul_assoc, hMul_assoc, hq1y, hMul_mkEven]; ext <;> simp [mkEven]
    · refine mem_hurwitzOrbits_of_unit_mul (units2T_mul_mem (by decide : mkEven (-1) 0 0 0 ∈ units2T)
        (units2T_mul_mem hq1 hu0)) (by decide : mkEven 0 1 (-1) 1 ∈ reps3) ?_
      rw [hMul_assoc, hMul_assoc, hq1y, hMul_mkEven]; ext <;> simp [mkEven]
    · refine mem_hurwitzOrbits_of_unit_mul (units2T_mul_mem (by decide : mkEven (-1) 0 0 0 ∈ units2T)
        (units2T_mul_mem hq1 hu0)) (by decide : mkEven 0 1 (-1) (-1) ∈ reps3) ?_
      rw [hMul_assoc, hMul_assoc, hq1y, hMul_mkEven]; ext <;> simp [mkEven]
    · refine mem_hurwitzOrbits_of_unit_mul (units2T_mul_mem hq1 hu0)
        (by decide : mkEven 0 1 (-1) (-1) ∈ reps3) (by rw [hMul_assoc]; exact hq1y)
    · refine mem_hurwitzOrbits_of_unit_mul (units2T_mul_mem hq1 hu0)
        (by decide : mkEven 0 1 (-1) 1 ∈ reps3) (by rw [hMul_assoc]; exact hq1y)
    · refine mem_hurwitzOrbits_of_unit_mul (units2T_mul_mem hq1 hu0)
        (by decide : mkEven 0 1 1 (-1) ∈ reps3) (by rw [hMul_assoc]; exact hq1y)
    · refine mem_hurwitzOrbits_of_unit_mul (units2T_mul_mem hq1 hu0)
        (by decide : mkEven 0 1 1 1 ∈ reps3) (by rw [hMul_assoc]; exact hq1y)

private lemma mem_hurwitzOrbits_reps5_iff (x : Hurwitz2) :
    x ∈ hurwitzOrbits reps5 ↔ hNorm x = 5 := by
  constructor
  · intro hx
    unfold hurwitzOrbits at hx
    rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hru⟩
    rcases Finset.mem_image.mp hru with ⟨u, hu, rfl⟩
    rw [hNorm_hMul, (mem_units2T_iff u).mp hu, one_mul]
    fin_cases hr <;> decide
  · intro hx
    obtain ⟨u0, hu0, hev⟩ := exists_unit_mul_even x
    set y := hMul u0 x
    have hy_norm : hNorm y = 5 := by rw [hNorm_hMul, (mem_units2T_iff u0).mp hu0, one_mul, hx]
    have hab := y.parity_ab; have hbc := y.parity_bc; have hcd := y.parity_cd
    set v0 := y.a / 2; set v1 := y.b / 2; set v2 := y.c / 2; set v3 := y.d / 2
    have hy_eq : y = mkEven v0 v1 v2 v3 := by ext <;> simp [mkEven] <;> omega
    have hsum : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 5 := by
      have h4 := four_mul_hNorm y
      rw [hy_norm, hy_eq] at h4
      simp only [mkEven] at h4
      linarith
    have htwo : v0 = 2 ∨ v0 = -2 ∨ v1 = 2 ∨ v1 = -2 ∨ v2 = 2 ∨ v2 = -2 ∨ v3 = 2 ∨ v3 = -2 := by
      have hb0 : v0 ^ 2 ≤ 8 := by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
      have hb1 : v1 ^ 2 ≤ 8 := by nlinarith [sq_nonneg v0, sq_nonneg v2, sq_nonneg v3]
      have hb2 : v2 ^ 2 ≤ 8 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v3]
      have hb3 : v3 ^ 2 ≤ 8 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v2]
      by_contra hno
      push Not at hno
      have s0 : v0 ^ 2 ≤ 1 := by
        rcases int_sq_le_eight_cases hb0 with h | h | h | h | h <;> simp_all
      have s1 : v1 ^ 2 ≤ 1 := by
        rcases int_sq_le_eight_cases hb1 with h | h | h | h | h <;> simp_all
      have s2 : v2 ^ 2 ≤ 1 := by
        rcases int_sq_le_eight_cases hb2 with h | h | h | h | h <;> simp_all
      have s3 : v3 ^ 2 ≤ 1 := by
        rcases int_sq_le_eight_cases hb3 with h | h | h | h | h <;> simp_all
      linarith
    obtain ⟨q1, hq1, w1, w2, w3, hq1y⟩ := exists_q8_unit_bringing_two_to_front htwo
    rw [← hy_eq] at hq1y
    have hw_norm : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 1 := by
      have hn : hNorm (mkEven 2 w1 w2 w3) = 5 := by
        rw [← hq1y, hNorm_hMul, (mem_units2T_iff q1).mp hq1, one_mul, hy_norm]
      have h4 := four_mul_hNorm (mkEven 2 w1 w2 w3)
      rw [hn] at h4
      simp only [mkEven] at h4
      linarith
    have hw1 : w1 = -1 ∨ w1 = 0 ∨ w1 = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg w2, sq_nonneg w3])
    have hw2 : w2 = -1 ∨ w2 = 0 ∨ w2 = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg w1, sq_nonneg w3])
    have hw3 : w3 = -1 ∨ w3 = 0 ∨ w3 = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg w1, sq_nonneg w2])
    have hrep5 : ∀ a b c : ℤ,
        (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) → (c = -1 ∨ c = 0 ∨ c = 1) →
        a ^ 2 + b ^ 2 + c ^ 2 = 1 → mkEven 2 a b c ∈ reps5 := by
      rintro a b c (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) h <;>
        first | (exfalso; norm_num at h) | decide
    exact mem_hurwitzOrbits_of_unit_mul (units2T_mul_mem hq1 hu0)
      (hrep5 w1 w2 w3 hw1 hw2 hw3 hw_norm) (by rw [hMul_assoc]; exact hq1y)

private lemma mem_hurwitzOrbits_reps7_iff (x : Hurwitz2) :
    x ∈ hurwitzOrbits reps7 ↔ hNorm x = 7 := by
  constructor
  · intro hx
    unfold hurwitzOrbits at hx
    rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hru⟩
    rcases Finset.mem_image.mp hru with ⟨u, hu, rfl⟩
    rw [hNorm_hMul, (mem_units2T_iff u).mp hu, one_mul]
    fin_cases hr <;> decide
  · intro hx
    obtain ⟨u0, hu0, hev⟩ := exists_unit_mul_even x
    set y := hMul u0 x
    have hy_norm : hNorm y = 7 := by rw [hNorm_hMul, (mem_units2T_iff u0).mp hu0, one_mul, hx]
    have hab := y.parity_ab; have hbc := y.parity_bc; have hcd := y.parity_cd
    set v0 := y.a / 2; set v1 := y.b / 2; set v2 := y.c / 2; set v3 := y.d / 2
    have hy_eq : y = mkEven v0 v1 v2 v3 := by ext <;> simp [mkEven] <;> omega
    have hsum : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 7 := by
      have h4 := four_mul_hNorm y
      rw [hy_norm, hy_eq] at h4
      simp only [mkEven] at h4
      linarith
    have htwo : v0 = 2 ∨ v0 = -2 ∨ v1 = 2 ∨ v1 = -2 ∨ v2 = 2 ∨ v2 = -2 ∨ v3 = 2 ∨ v3 = -2 := by
      have hb0 : v0 ^ 2 ≤ 8 := by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
      have hb1 : v1 ^ 2 ≤ 8 := by nlinarith [sq_nonneg v0, sq_nonneg v2, sq_nonneg v3]
      have hb2 : v2 ^ 2 ≤ 8 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v3]
      have hb3 : v3 ^ 2 ≤ 8 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v2]
      by_contra hno
      push Not at hno
      have s0 : v0 ^ 2 ≤ 1 := by
        rcases int_sq_le_eight_cases hb0 with h | h | h | h | h <;> simp_all
      have s1 : v1 ^ 2 ≤ 1 := by
        rcases int_sq_le_eight_cases hb1 with h | h | h | h | h <;> simp_all
      have s2 : v2 ^ 2 ≤ 1 := by
        rcases int_sq_le_eight_cases hb2 with h | h | h | h | h <;> simp_all
      have s3 : v3 ^ 2 ≤ 1 := by
        rcases int_sq_le_eight_cases hb3 with h | h | h | h | h <;> simp_all
      linarith
    obtain ⟨q1, hq1, w1, w2, w3, hq1y⟩ := exists_q8_unit_bringing_two_to_front htwo
    rw [← hy_eq] at hq1y
    have hw_norm : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 3 := by
      have hn : hNorm (mkEven 2 w1 w2 w3) = 7 := by
        rw [← hq1y, hNorm_hMul, (mem_units2T_iff q1).mp hq1, one_mul, hy_norm]
      have h4 := four_mul_hNorm (mkEven 2 w1 w2 w3)
      rw [hn] at h4
      simp only [mkEven] at h4
      linarith
    have hw1 : w1 = -1 ∨ w1 = 0 ∨ w1 = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg w2, sq_nonneg w3])
    have hw2 : w2 = -1 ∨ w2 = 0 ∨ w2 = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg w1, sq_nonneg w3])
    have hw3 : w3 = -1 ∨ w3 = 0 ∨ w3 = 1 := int_sq_le_three_cases (by nlinarith [sq_nonneg w1, sq_nonneg w2])
    have hrep7 : ∀ a b c : ℤ,
        (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) → (c = -1 ∨ c = 0 ∨ c = 1) →
        a ^ 2 + b ^ 2 + c ^ 2 = 3 → mkEven 2 a b c ∈ reps7 := by
      rintro a b c (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) h <;>
        first | (exfalso; norm_num at h) | decide
    exact mem_hurwitzOrbits_of_unit_mul (units2T_mul_mem hq1 hu0)
      (hrep7 w1 w2 w3 hw1 hw2 hw3 hw_norm) (by rw [hMul_assoc]; exact hq1y)

/-- Universal pigeonhole lemma in `ZMod p` for any odd prime `p`: for every `c : ZMod p`,
    there exist `x, y : ZMod p` with `x ^ 2 + y ^ 2 = c`. -/
private lemma exists_sq_add_sq_eq_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    ∃ x y : ZMod p, x ^ 2 + y ^ 2 = c := by
  let S1 : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let S2 : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => c - y ^ 2)
  have hcard1 : p + 1 ≤ 2 * S1.card := by
    have hcard_univ : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
    have hfib : ∀ z ∈ S1, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)).card ≤
        if z = 0 then 1 else 2 := by
      intro z hz
      split_ifs with hz0
      · subst hz0
        have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0) ⊆ ({0} : Finset (ZMod p)) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
          exact sq_eq_zero_iff.mp hx
        exact (Finset.card_le_card hsub).trans (by simp)
      · rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
        have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = a ^ 2) ⊆
            ({a, -a} : Finset (ZMod p)) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢
          have hfac : (x - a) * (x + a) = 0 := by linear_combination hx
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hsum : (Finset.univ : Finset (ZMod p)).card =
        ∑ z ∈ S1, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨x ^ 2, Finset.mem_image_of_mem _ (Finset.mem_univ x), rfl⟩
      · intro z1 _ z2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact hne (hx1.symm.trans hx2)
    have h0mem : (0 : ZMod p) ∈ S1 :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by ring⟩
    have hle : p ≤ ∑ z ∈ S1, (if z = 0 then (1 : ℕ) else 2) := by
      calc
        p = (Finset.univ : Finset (ZMod p)).card := hcard_univ.symm
        _ = ∑ z ∈ S1, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)).card := hsum
        _ ≤ ∑ z ∈ S1, (if z = 0 then (1 : ℕ) else 2) := Finset.sum_le_sum hfib
    have hsum_eval : (∑ z ∈ S1, if z = 0 then (1 : ℕ) else 2) + 1 = 2 * S1.card := by
      rw [← Finset.add_sum_erase S1 _ h0mem]
      simp only [↓reduceIte]
      have hrest : ∑ z ∈ S1.erase 0, (if z = 0 then (1 : ℕ) else 2) =
          ∑ _z ∈ S1.erase 0, (2 : ℕ) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hne : z ≠ 0 := (Finset.mem_erase.mp hz).1
        simp [hne]
      rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0mem]
      have hpos : 1 ≤ S1.card := Finset.one_le_card.mpr ⟨0, h0mem⟩
      omega
    omega
  have hcard2 : S2.card = S1.card := by
    have heq : S2 = S1.image (fun z : ZMod p => c - z) := by
      ext w
      simp [S1, S2]
    rw [heq, Finset.card_image_of_injective]
    intro a b hab
    exact sub_right_injective hab
  have hnotdisj : ¬ Disjoint S1 S2 := by
    intro hdisj
    have hunion : (S1 ∪ S2).card ≤ (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hcard2, Finset.card_univ, ZMod.card p] at hunion
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  rcases hnotdisj with ⟨z, hz1, hz2⟩
  rcases Finset.mem_image.mp hz1 with ⟨x, _, hxz⟩
  rcases Finset.mem_image.mp hz2 with ⟨y, _, hyz⟩
  refine ⟨x, y, ?_⟩
  have hEq : x ^ 2 = c - y ^ 2 := hxz.trans hyz.symm
  linear_combination hEq

/-- Explicit `ZMod p`-algebra isomorphism `ℍ[ZMod p] ≃ₐ[ZMod p] M_2(ZMod p)` for every odd prime `p`
    given any witness `a, b : ZMod p` with `a^2 + b^2 + 1 = 0`. -/
def quatToMat2Equiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p)
    (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    Quaternion (ZMod p) ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p) :=
  let h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hprime : p.Prime := Fact.out
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdvd)
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  { toFun := fun q =>
      !![q.re + a * q.imI + b * q.imK, b * q.imI - q.imJ - a * q.imK;
         b * q.imI + q.imJ - a * q.imK, q.re - a * q.imI - b * q.imK]
    invFun := fun M =>
      let u := inv2 * (M 0 0 - M 1 1)
      let v := inv2 * (M 0 1 + M 1 0)
      ⟨inv2 * (M 0 0 + M 1 1), -(a * u + b * v), inv2 * (M 1 0 - M 0 1), -(b * u - a * v)⟩
    left_inv := fun q => by
      ext
      · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination q.re * h2inv
      · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination (-2 * inv2 * q.imI) * hab + q.imI * h2inv
      · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination q.imJ * h2inv
      · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination (-2 * inv2 * q.imK) * hab + q.imK * h2inv
    right_inv := fun M => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      · linear_combination M 0 0 * h2inv - inv2 * (M 0 0 - M 1 1) * hab
      · linear_combination M 0 1 * h2inv - inv2 * (M 0 1 + M 1 0) * hab
      · linear_combination M 1 0 * h2inv - inv2 * (M 0 1 + M 1 0) * hab
      · linear_combination M 1 1 * h2inv + inv2 * (M 0 0 - M 1 1) * hab
    map_mul' := fun x y => by
      have hsq : a ^ 2 + b ^ 2 = -1 := by linear_combination hab
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Quaternion.mul_re, Quaternion.mul_imI,
          Quaternion.mul_imJ, Quaternion.mul_imK]
      · linear_combination -(x.imI * y.imI + x.imK * y.imK) * hsq
      · linear_combination (x.imI * y.imK - x.imK * y.imI) * hsq
      · linear_combination (x.imK * y.imI - x.imI * y.imK) * hsq
      · linear_combination -(x.imI * y.imI + x.imK * y.imK) * hsq
    map_add' := fun x y => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Quaternion.add_re, Quaternion.add_imI, Quaternion.add_imJ,
          Quaternion.add_imK] <;> ring
    commutes' := fun r => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply] }

/-- Universal odd-prime splitting of Hamilton quaternions `ℍ[ZMod p] ≃ₐ[ZMod p] M_2(ZMod p)`. -/
private lemma hamilton_splits_all_odd_primes {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ a b : ZMod p, a ^ 2 + b ^ 2 + 1 = 0) ∧
    Nonempty (Quaternion (ZMod p) ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_eq_zmod (p := p) hp2 (-1)
  have hab0 : a ^ 2 + b ^ 2 + 1 = 0 := by linear_combination hab
  exact ⟨⟨a, b, hab0⟩, ⟨quatToMat2Equiv hp2 a b hab0⟩⟩

/--
**Headline Theorem 2 (Hurwitz `2T` Prime Blocking Classes, Odd-Prime Quaternion Splitting, and LPS Ramanujan Spectral Gap):**

Scope: Proves four exact arithmetic and spectral theorems for the Hurwitz maximal order `ℋ`:
1. Exact quaternion norm multiplicativity `hNorm (hMul x y) = hNorm x * hNorm y`, exact 24-element
   binary tetrahedral unit group `units2T` (`|2T| = 24`, closed under `hMul` and `hConj`, exact
   norm-`1` characterization `u ∈ units2T ↔ hNorm u = 1`), and free left action on every nonzero
   `x : Hurwitz2`.
2. Exact Jacobi prime-norm Hurwitz counts and `(p + 1)`-valent Bruhat-Tits right-coset partitions
   for `p ∈ {3, 5, 7}`:
   - `p = 3`: `96 = 24 × 4` elements partitioned into `4` disjoint left-`2T`-orbits,
   - `p = 5`: `144 = 24 × 6` elements partitioned into `6` disjoint left-`2T`-orbits,
   - `p = 7`: `192 = 24 × 8` elements partitioned into `8` disjoint left-`2T`-orbits,
   each matching the `p + 1` vertices at distance `1` in the Bruhat-Tits tree `𝒯_p`.
3. Universal odd-prime splitting `ℍ[ZMod p] ≃ₐ[ZMod p] M_2(ZMod p)` for every odd prime `p`,
   with explicit quadratic witnesses `a^2 + b^2 + 1 = 0` and algebra isomorphisms instantiated at
   `p ∈ {3, 5, 7, 19, 73}`.
4. Exact Lubotzky-Phillips-Sarnak / Kesten-McKay Ramanujan spectral bound: for every real `p > 0`,
   `1 - (2√p / (p + 1))^2 = ((p - 1) / (p + 1))^2`, forcing `2√p / (p + 1) < 1` whenever `p ≠ 1`,
   and at `p = 5`: `(2√5 / 6)^2 = 5/9`, `2√5 / 6 < 3/4`, and spectral gap `1 - 2√5 / 6 > 1/4`.

Does not prove: The Deligne / Eichler-Shimura Ramanujan-Petersson conjecture for general
Hecke eigenvalues on finite LPS Cayley quotients, or Strong Approximation onto `PGL_2(ℤ/qℤ)`.
-/
theorem thm_hurwitz_2t_prime_blocking_classes_and_lps_ramanujan_gap :
    ((∀ x y : Hurwitz2, hNorm (hMul x y) = hNorm x * hNorm y) ∧
      units2T.card = 24 ∧
      (∀ u : Hurwitz2, u ∈ units2T ↔ hNorm u = 1) ∧
      (∀ u ∈ units2T, ∀ v ∈ units2T, hMul u v ∈ units2T) ∧
      (∀ u ∈ units2T, hConj u ∈ units2T) ∧
      (∀ u₁ ∈ units2T, ∀ u₂ ∈ units2T, ∀ x : Hurwitz2, x ≠ hZero →
        hMul u₁ x = hMul u₂ x → u₁ = u₂)) ∧
    (((∀ x : Hurwitz2, x ∈ hurwitzOrbits reps3 ↔ hNorm x = 3) ∧
        (hurwitzOrbits reps3).card = 96 ∧ reps3.card = 4 ∧
        (reps3 : Set Hurwitz2).PairwiseDisjoint (fun r => units2T.image (fun u => hMul u r))) ∧
      ((∀ x : Hurwitz2, x ∈ hurwitzOrbits reps5 ↔ hNorm x = 5) ∧
        (hurwitzOrbits reps5).card = 144 ∧ reps5.card = 6 ∧
        (reps5 : Set Hurwitz2).PairwiseDisjoint (fun r => units2T.image (fun u => hMul u r))) ∧
      ((∀ x : Hurwitz2, x ∈ hurwitzOrbits reps7 ↔ hNorm x = 7) ∧
        (hurwitzOrbits reps7).card = 192 ∧ reps7.card = 8 ∧
        (reps7 : Set Hurwitz2).PairwiseDisjoint (fun r => units2T.image (fun u => hMul u r)))) ∧
    ((∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        (∃ a b : ZMod p, a ^ 2 + b ^ 2 + 1 = 0) ∧
        Nonempty (Quaternion (ZMod p) ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p))) ∧
      ((1 : ZMod 3) ^ 2 + 1 ^ 2 + 1 = 0 ∧
        (2 : ZMod 5) ^ 2 + 0 ^ 2 + 1 = 0 ∧
        (2 : ZMod 7) ^ 2 + 3 ^ 2 + 1 = 0 ∧
        (3 : ZMod 19) ^ 2 + 3 ^ 2 + 1 = 0 ∧
        (27 : ZMod 73) ^ 2 + 0 ^ 2 + 1 = 0)) ∧
    ((∀ p : ℝ, 0 < p →
        1 - (2 * Real.sqrt p / (p + 1)) ^ 2 = ((p - 1) / (p + 1)) ^ 2 ∧
        (p ≠ 1 → 2 * Real.sqrt p / (p + 1) < 1)) ∧
      ((2 * Real.sqrt 5 / (5 + 1)) ^ 2 = 5 / 9 ∧
        2 * Real.sqrt 5 / (5 + 1) < 3 / 4 ∧
        (1 : ℝ) / 4 < 1 - 2 * Real.sqrt 5 / (5 + 1))) := by
  have h3 := hurwitzOrbits_card_and_disjoint (p := 3) (by decide) reps3 (by decide) (by decide)
  have h5 := hurwitzOrbits_card_and_disjoint (p := 5) (by decide) reps5 (by decide) (by decide)
  have h7 := hurwitzOrbits_card_and_disjoint (p := 7) (by decide) reps7 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hNorm_hMul, units2T_card, mem_units2T_iff,
      fun _ hu _ hv => units2T_mul_mem hu hv,
      fun _ hu => units2T_conj_mem hu,
      fun _ _ _ _ _ hx hEq => hMul_right_cancel hx hEq⟩
  · refine ⟨⟨mem_hurwitzOrbits_reps3_iff, ?_, by decide, h3.1⟩,
      ⟨mem_hurwitzOrbits_reps5_iff, ?_, by decide, h5.1⟩,
      ⟨mem_hurwitzOrbits_reps7_iff, ?_, by decide, h7.1⟩⟩
    · rw [h3.2.2]; decide
    · rw [h5.2.2]; decide
    · rw [h7.2.2]; decide
  · exact ⟨fun _ _ hp2 => hamilton_splits_all_odd_primes hp2,
      ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      have hp1 : p + 1 ≠ 0 := by linarith
      have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
      have hid : 1 - (2 * Real.sqrt p / (p + 1)) ^ 2 = ((p - 1) / (p + 1)) ^ 2 := by
        field_simp [hp1]
        nlinarith [hsq]
      refine ⟨hid, ?_⟩
      intro hne
      have hpos : 0 < ((p - 1) / (p + 1)) ^ 2 :=
        sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hne) hp1)
      have hlt1 : (2 * Real.sqrt p / (p + 1)) ^ 2 < 1 ^ 2 := by linarith
      have hnn : 0 ≤ 2 * Real.sqrt p / (p + 1) := by positivity
      nlinarith
    · have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hden : ((5 : ℝ) + 1) ^ 2 = 36 := by norm_num
      rw [div_pow, mul_pow, h5sq, hden]
      norm_num
    · have h5sq : (2 * Real.sqrt 5 / (5 + 1)) ^ 2 = 5 / 9 := by
        have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        rw [div_pow, mul_pow, hs]; norm_num
      have hnn : 0 ≤ 2 * Real.sqrt 5 / (5 + 1) := by positivity
      nlinarith
    · have h5sq : (2 * Real.sqrt 5 / (5 + 1)) ^ 2 = 5 / 9 := by
        have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        rw [div_pow, mul_pow, hs]; norm_num
      have hnn : 0 ≤ 2 * Real.sqrt 5 / (5 + 1) := by positivity
      nlinarith

/-! ## Section 3: `{3, 4, 3, 4}` Hasse-Witt `ℚ_p`-Rank Dichotomy (`p = 2` vs Odd `p`) and Mod-`p` Coxeter Action -/

/-- Integral `{3, 4, 3, 4}` Lorentzian quadratic form `Q'(y) = -2 y₀² + y₁² + y₂² + y₃² + y₄²`
    over any commutative ring `R`. -/
def Q3434 {R : Type*} [CommRing R] (y : Fin 5 → R) : R :=
  -2 * y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2

/-- Associated symmetric bilinear form `B'(x, y) = -2 x₀ y₀ + x₁ y₁ + x₂ y₂ + x₃ y₃ + x₄ y₄`. -/
def B3434 {R : Type*} [CommRing R] (x y : Fin 5 → R) : R :=
  -2 * x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4

/-- Diagonal Gram matrix `diag(-2, 1, 1, 1, 1)` of `Q3434`. -/
def gramQ3434 (R : Type*) [CommRing R] : Matrix (Fin 5) (Fin 5) R :=
  Matrix.diagonal ![(-2 : R), 1, 1, 1, 1]

/-- First isotropic hyperbolic-plane basis vector `e_+ = (1, 1, 1, 0, 0)`. -/
def ePlus {R : Type*} [CommRing R] : Fin 5 → R := ![1, 1, 1, 0, 0]

/-- Second isotropic hyperbolic-plane basis vector `e_- = (1, -1, -1, 0, 0)`. -/
def eMinus {R : Type*} [CommRing R] : Fin 5 → R := ![1, -1, -1, 0, 0]

/-- Orthogonal complement embedding `(c, d, e) ↦ (0, c, -c, d, e)` realizing `⟨2, 1, 1⟩ = H^⊥`. -/
def perpEmbed {R : Type*} [CommRing R] (c d e : R) : Fin 5 → R := ![0, c, -c, d, e]

/-- Predicate certifying that `(u, v)` spans a 2-dimensional totally isotropic subspace for `Q3434`
    over a field `K`. -/
def IsTotallyIsotropic2Plane {K : Type*} [Field K] (u v : Fin 5 → K) : Prop :=
  (∀ α β : K, α • u + β • v = 0 → α = 0 ∧ β = 0) ∧
  Q3434 u = 0 ∧ Q3434 v = 0 ∧ B3434 u v = 0

private lemma Q3434_smul_add {R : Type*} [CommRing R] (a b : R) (u v : Fin 5 → R) :
    Q3434 (a • u + b • v) = a ^ 2 * Q3434 u + 2 * a * b * B3434 u v + b ^ 2 * Q3434 v := by
  simp only [Q3434, B3434, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma B3434_smul_add_left {R : Type*} [CommRing R] (a b : R) (u v w : Fin 5 → R) :
    B3434 (a • u + b • v) w = a * B3434 u w + b * B3434 v w := by
  simp only [B3434, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma B3434_smul_add_right {R : Type*} [CommRing R] (a b : R) (w u v : Fin 5 → R) :
    B3434 w (a • u + b • v) = a * B3434 w u + b * B3434 w v := by
  simp only [B3434, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma B3434_self {R : Type*} [CommRing R] (u : Fin 5 → R) :
    B3434 u u = Q3434 u := by
  simp only [B3434, Q3434]
  ring

private lemma B3434_comm {R : Type*} [CommRing R] (u v : Fin 5 → R) :
    B3434 u v = B3434 v u := by
  simp only [B3434]
  ring

private lemma witt_splitting_Q3434 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (y : Fin 5 → K) :
    let α : K := (2 * y 0 + y 1 + y 2) / 4
    let β : K := (2 * y 0 - y 1 - y 2) / 4
    let c : K := (y 1 - y 2) / 2
    y = α • ePlus + β • eMinus + perpEmbed c (y 3) (y 4) ∧
    B3434 ePlus y = -4 * β ∧
    Q3434 y = -8 * α * β + (2 * c ^ 2 + y 3 ^ 2 + y 4 ^ 2) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ePlus, eMinus, perpEmbed,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      field_simp [h2, h4] <;> ring
  · simp only [B3434, ePlus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [h4]
    ring
  · simp only [Q3434]
    field_simp [h2, h4]
    ring

private lemma ternary_mod8_primitive_obstruction_zmod8 :
    ∀ u x y : ZMod 8, 2 * u ^ 2 + x ^ 2 + y ^ 2 = 0 →
      u ≠ 1 ∧ x ≠ 1 ∧ y ≠ 1 := by
  decide

private lemma ternary_mod8_all_even (c d e : ℤ)
    (hmod : (2 * c ^ 2 + d ^ 2 + e ^ 2) % 8 = 0) :
    2 ∣ c ∧ 2 ∣ d ∧ 2 ∣ e := by
  have hsq : ∀ z : ℤ, (z ^ 2) % 8 = 0 ∨ (z ^ 2) % 8 = 1 ∨ (z ^ 2) % 8 = 4 := by
    intro z
    have h8 : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨
        z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7 := by omega
    have hsqmod : (z ^ 2) % 8 = ((z % 8) ^ 2) % 8 := by
      rw [sq, sq, Int.mul_emod]
    rw [hsqmod]
    rcases h8 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hodd_sq : ∀ z : ℤ, z % 2 = 1 → (z ^ 2) % 8 = 1 := by
    intro z hz
    have h8 : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by omega
    have hsqmod : (z ^ 2) % 8 = ((z % 8) ^ 2) % 8 := by rw [sq, sq, Int.mul_emod]
    rw [hsqmod]
    rcases h8 with h | h | h | h <;> rw [h] <;> decide
  have hc_sq := hsq c; have hd_sq := hsq d; have he_sq := hsq e
  have hsum_mod : (2 * (c ^ 2 % 8) + d ^ 2 % 8 + e ^ 2 % 8) % 8 = 0 := by omega
  have hce : c % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one c with h0 | h1
    · exact h0
    · exfalso
      have hc1 : c ^ 2 % 8 = 1 := hodd_sq c h1
      rcases hd_sq with hd | hd | hd <;> rcases he_sq with he | he | he <;> omega
  have hde : d % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one d with h0 | h1
    · exact h0
    · exfalso
      have hd1 : d ^ 2 % 8 = 1 := hodd_sq d h1
      rcases hc_sq with hc | hc | hc <;> rcases he_sq with he | he | he <;> omega
  have hee : e % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one e with h0 | h1
    · exact h0
    · exfalso
      have he1 : e ^ 2 % 8 = 1 := hodd_sq e h1
      rcases hc_sq with hc | hc | hc <;> rcases hd_sq with hd | hd | hd <;> omega
  exact ⟨Int.dvd_of_emod_eq_zero hce, Int.dvd_of_emod_eq_zero hde, Int.dvd_of_emod_eq_zero hee⟩

private lemma ternary_padic2_anisotropic (c d e : ℚ_[2])
    (h0 : 2 * c ^ 2 + d ^ 2 + e ^ 2 = 0) :
    c = 0 ∧ d = 0 ∧ e = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hne
  have hM_pos : 0 < max ‖c‖ (max ‖d‖ ‖e‖) := by
    by_contra hle
    push Not at hle
    have hc0 : ‖c‖ ≤ 0 := le_trans (le_max_left _ _) hle
    have hd0 : ‖d‖ ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
    have he0 : ‖e‖ ≤ 0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
    exact hne ⟨norm_le_zero_iff.mp hc0, norm_le_zero_iff.mp hd0, norm_le_zero_iff.mp he0⟩
  have hscale_contra : ∀ (w : ℚ_[2]), w ≠ 0 →
      ‖c‖ ≤ ‖w‖ → ‖d‖ ≤ ‖w‖ → ‖e‖ ≤ ‖w‖ →
      (c = w ∨ d = w ∨ e = w) → False := by
    intro w hw hcw hdw hew hEq
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hc1 : ‖c / w‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hwpos).mpr hcw
    have hd1 : ‖d / w‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hwpos).mpr hdw
    have he1 : ‖e / w‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hwpos).mpr hew
    let c' : ℤ_[2] := ⟨c / w, hc1⟩
    let d' : ℤ_[2] := ⟨d / w, hd1⟩
    let e' : ℤ_[2] := ⟨e / w, he1⟩
    have hdiv0 : 2 * c' ^ 2 + d' ^ 2 + e' ^ 2 = 0 := by
      apply Subtype.ext
      change (2 : ℚ_[2]) * (c / w) ^ 2 + (d / w) ^ 2 + (e / w) ^ 2 = 0
      field_simp [hw]
      exact h0
    let φ : ℤ_[2] →+* ZMod (2 ^ 3) := PadicInt.toZModPow 3
    have hmod := congrArg φ hdiv0
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at hmod
    have h1 : φ c' = 1 ∨ φ d' = 1 ∨ φ e' = 1 := by
      rcases hEq with rfl | rfl | rfl
      · left
        have hc'1 : c' = 1 := Subtype.ext (div_self hw)
        rw [hc'1, map_one]
      · right; left
        have hd'1 : d' = 1 := Subtype.ext (div_self hw)
        rw [hd'1, map_one]
      · right; right
        have he'1 : e' = 1 := Subtype.ext (div_self hw)
        rw [he'1, map_one]
    have hno := ternary_mod8_primitive_obstruction_zmod8 (φ c') (φ d') (φ e') hmod
    rcases h1 with h | h | h
    · exact hno.1 h
    · exact hno.2.1 h
    · exact hno.2.2 h
  rcases le_total ‖d‖ ‖e‖ with hde | hed
  · rcases le_total ‖c‖ ‖e‖ with hce | hec
    · have he_ne : e ≠ 0 := by
        intro h0e
        rw [h0e, norm_zero] at hce hde
        have : max ‖c‖ (max ‖d‖ ‖e‖) ≤ 0 := by
          rw [h0e, norm_zero]
          exact max_le hce (max_le hde le_rfl)
        linarith
      exact hscale_contra e he_ne hce hde le_rfl (Or.inr (Or.inr rfl))
    · have hc_ne : c ≠ 0 := by
        intro h0c
        rw [h0c, norm_zero] at hec
        have : max ‖c‖ (max ‖d‖ ‖e‖) ≤ 0 := by
          rw [h0c, norm_zero]
          exact max_le le_rfl (max_le (le_trans hde hec) hec)
        linarith
      exact hscale_contra c hc_ne le_rfl (le_trans hde hec) hec (Or.inl rfl)
  · rcases le_total ‖c‖ ‖d‖ with hcd | hdc
    · have hd_ne : d ≠ 0 := by
        intro h0d
        rw [h0d, norm_zero] at hcd hed
        have : max ‖c‖ (max ‖d‖ ‖e‖) ≤ 0 := by
          rw [h0d, norm_zero]
          exact max_le hcd (max_le le_rfl hed)
        linarith
      exact hscale_contra d hd_ne hcd le_rfl hed (Or.inr (Or.inl rfl))
    · have hc_ne : c ≠ 0 := by
        intro h0c
        rw [h0c, norm_zero] at hdc
        have : max ‖c‖ (max ‖d‖ ‖e‖) ≤ 0 := by
          rw [h0c, norm_zero]
          exact max_le le_rfl (max_le hdc (le_trans hed hdc))
        linarith
      exact hscale_contra c hc_ne le_rfl hdc (le_trans hed hdc) (Or.inl rfl)

private lemma isotropic_ortho_ePlus_padic2 {w : Fin 5 → ℚ_[2]}
    (hQ : Q3434 w = 0) (hB : B3434 ePlus w = 0) :
    ∃ α : ℚ_[2], w = α • ePlus := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have hsplit := witt_splitting_Q3434 h2 w
  dsimp only at hsplit
  rcases hsplit with ⟨hw_eq, hBw, hQw⟩
  set α : ℚ_[2] := (2 * w 0 + w 1 + w 2) / 4
  set β : ℚ_[2] := (2 * w 0 - w 1 - w 2) / 4
  set c : ℚ_[2] := (w 1 - w 2) / 2
  have hβ0 : β = 0 := by
    have h4ne : (-4 : ℚ_[2]) ≠ 0 := by norm_num
    rw [hB] at hBw
    exact (mul_eq_zero.mp hBw.symm).resolve_left h4ne
  rw [hQ, hβ0] at hQw
  have htern : 2 * c ^ 2 + w 3 ^ 2 + w 4 ^ 2 = 0 := by linear_combination -hQw
  obtain ⟨hc0, hw30, hw40⟩ := ternary_padic2_anisotropic c (w 3) (w 4) htern
  refine ⟨α, ?_⟩
  rw [hw_eq, hβ0, hc0, hw30, hw40]
  ext i
  fin_cases i <;> simp [perpEmbed]

private lemma no_totally_isotropic_2plane_padic2 :
    ¬ ∃ u v : Fin 5 → ℚ_[2], IsTotallyIsotropic2Plane u v := by
  rintro ⟨u, v, hlin, hQu, hQv, hBuv⟩
  set bu : ℚ_[2] := B3434 ePlus u
  set bv : ℚ_[2] := B3434 ePlus v
  by_cases hboth : bu = 0 ∧ bv = 0
  · obtain ⟨αu, hu⟩ := isotropic_ortho_ePlus_padic2 hQu hboth.1
    obtain ⟨αv, hv⟩ := isotropic_ortho_ePlus_padic2 hQv hboth.2
    have hdep : αv • u + (-αu) • v = 0 := by
      rw [hu, hv]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
    have hzero := hlin αv (-αu) hdep
    have hαv0 : αv = 0 := hzero.1
    have hαu0 : αu = 0 := neg_eq_zero.mp hzero.2
    have hu0 : u = 0 := by rw [hu, hαu0, zero_smul]
    have hcontra := hlin 1 0 (by simp [hu0])
    exact one_ne_zero hcontra.1
  · set w : Fin 5 → ℚ_[2] := bv • u + (-bu) • v
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0 := hlin bv (-bu) hw0
      exact hboth ⟨neg_eq_zero.mp h0.2, h0.1⟩
    have hQw : Q3434 w = 0 := by
      rw [Q3434_smul_add, hQu, hQv, hBuv]
      ring
    have hBw : B3434 ePlus w = 0 := by
      rw [B3434_smul_add_right]
      change bv * bu + -bu * bv = 0
      ring
    obtain ⟨α, hα⟩ := isotropic_ortho_ePlus_padic2 hQw hBw
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hα
      exact hw_ne hα
    have hePlus : ePlus = α⁻¹ • w := by
      rw [hα, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
    have hbu0 : bu = 0 := by
      change B3434 ePlus u = 0
      rw [hePlus]
      have h1 : B3434 (α⁻¹ • w + (0 : ℚ_[2]) • w) u = α⁻¹ * B3434 w u + 0 * B3434 w u :=
        B3434_smul_add_left _ _ _ _ _
      simp only [zero_smul, add_zero, zero_mul] at h1
      rw [h1]
      have hwu : B3434 w u = 0 := by
        rw [B3434_smul_add_left, B3434_self, B3434_comm v u, hQu, hBuv]
        ring
      rw [hwu, mul_zero]
    have hbv0 : bv = 0 := by
      change B3434 ePlus v = 0
      rw [hePlus]
      have h1 : B3434 (α⁻¹ • w + (0 : ℚ_[2]) • w) v = α⁻¹ * B3434 w v + 0 * B3434 w v :=
        B3434_smul_add_left _ _ _ _ _
      simp only [zero_smul, add_zero, zero_mul] at h1
      rw [h1]
      have hwv : B3434 w v = 0 := by
        rw [B3434_smul_add_left, B3434_self, hQv, hBuv]
        ring
      rw [hwv, mul_zero]
    exact hboth ⟨hbu0, hbv0⟩

private lemma exists_totally_isotropic_2plane_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ d e : ZMod p,
      2 + d ^ 2 + e ^ 2 = 0 ∧
      (4 : ZMod p) ≠ 0 ∧
      IsTotallyIsotropic2Plane (ePlus : Fin 5 → ZMod p) (perpEmbed 1 d e) := by
  obtain ⟨d, e, hde⟩ := exists_sq_add_sq_eq_zmod (p := p) hp2 (-2)
  have hsum : 2 + d ^ 2 + e ^ 2 = 0 := by linear_combination hde
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2ne h2ne
  refine ⟨d, e, hsum, h4ne, ?_, ?_, ?_, ?_⟩
  · intro α β hcomb
    have h0 := congrFun hcomb 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ePlus, perpEmbed,
      Matrix.cons_val_zero] at h0
    have hα0 : α = 0 := by linear_combination h0
    have h1 := congrFun hcomb 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ePlus, perpEmbed,
      Matrix.cons_val_one, Matrix.cons_val_zero, hα0, zero_mul, zero_add, mul_one] at h1
    exact ⟨hα0, h1⟩
  · simp [Q3434, ePlus]; ring
  · simp [Q3434, perpEmbed]; linear_combination hsum
  · simp [B3434, ePlus, perpEmbed]; ring

private lemma exists_totally_isotropic_2plane_padic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ u v : Fin 5 → ℚ_[p], IsTotallyIsotropic2Plane u v := by
  obtain ⟨d0, e0, hsum0, _, _⟩ := exists_totally_isotropic_2plane_zmod (p := p) hp2
  let dZ : ℤ_[p] := (d0.val : ℤ_[p])
  let eZ : ℤ_[p] := (e0.val : ℤ_[p])
  let F : Polynomial ℤ_[p] :=
    Polynomial.C (2 : ℤ_[p]) * Polynomial.X ^ 2 + Polynomial.C (dZ ^ 2 + eZ ^ 2)
  have hFa : F.aeval (1 : ℤ_[p]) = 2 + dZ ^ 2 + eZ ^ 2 := by
    simp [F]; ring
  have hFder : F.derivative = Polynomial.C (4 : ℤ_[p]) * Polynomial.X := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero]
    have h4 : (4 : ℤ_[p]) = 2 * 2 := by norm_num
    rw [h4, map_mul]
    ring
  have hFder1 : F.derivative.aeval (1 : ℤ_[p]) = (4 : ℤ_[p]) := by
    rw [hFder]
    simp
  have htoZMod : PadicInt.toZMod (F.aeval (1 : ℤ_[p])) = 0 := by
    rw [hFa]
    simp only [dZ, eZ, map_add, map_pow, map_natCast, map_ofNat, ZMod.natCast_val, ZMod.cast_id]
    exact hsum0
  have hnorm_Fa : ‖F.aeval (1 : ℤ_[p])‖ < 1 := by
    have hker : F.aeval (1 : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := htoZMod
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hker
    have hle : ‖F.aeval (1 : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      exact hker (PadicInt.isUnit_iff.mpr heq)
  have hnorm_der : ‖F.derivative.aeval (1 : ℤ_[p])‖ = 1 := by
    rw [hFder1]
    have h4_toZMod : PadicInt.toZMod (4 : ℤ_[p]) ≠ 0 := by
      simp only [map_ofNat]
      intro h0
      have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h0
      have hdvd2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow (by simpa [show (4 : ℕ) = 2 ^ 2 by decide] using hdvd)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd2)
    have hunit : IsUnit (4 : ℤ_[p]) := by
      by_contra hnu
      have hmem : (4 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
        IsLocalRing.mem_maximalIdeal.mpr (mem_nonunits_iff.mpr hnu)
      rw [← PadicInt.ker_toZMod] at hmem
      exact h4_toZMod hmem
    exact PadicInt.isUnit_iff.mp hunit
  have hhensel_hyp : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hnorm_der, one_pow]
    exact hnorm_Fa
  obtain ⟨cZ, hcZ_root, hcZ_close, _, _⟩ := hensels_lemma hhensel_hyp
  have hcZ_ne : cZ ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one, hnorm_der] at hcZ_close
    exact lt_irrefl (1 : ℝ) hcZ_close
  have hcZ_eq : (2 : ℤ_[p]) * cZ ^ 2 + dZ ^ 2 + eZ ^ 2 = 0 := by
    simp only [F, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.id.map_eq_id, RingHom.id_apply] at hcZ_root
    linear_combination hcZ_root
  let cQ : ℚ_[p] := (cZ : ℚ_[p])
  let dQ : ℚ_[p] := (dZ : ℚ_[p])
  let eQ : ℚ_[p] := (eZ : ℚ_[p])
  have hcQ_ne : cQ ≠ 0 := by
    intro h0
    exact hcZ_ne (Subtype.ext h0)
  have hQ_sum : 2 * cQ ^ 2 + dQ ^ 2 + eQ ^ 2 = 0 := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hcZ_eq
    simpa [cQ, dQ, eQ] using this
  refine ⟨ePlus, perpEmbed cQ dQ eQ, ?_, ?_, ?_, ?_⟩
  · intro α β hcomb
    have h0 := congrFun hcomb 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ePlus, perpEmbed,
      Matrix.cons_val_zero] at h0
    have hα0 : α = 0 := by linear_combination h0
    have h1 := congrFun hcomb 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ePlus, perpEmbed,
      Matrix.cons_val_one, Matrix.cons_val_zero, hα0, zero_mul, zero_add] at h1
    exact ⟨hα0, (mul_eq_zero.mp h1).resolve_right hcQ_ne⟩
  · simp [Q3434, ePlus]; ring
  · simp [Q3434, perpEmbed]; linear_combination hQ_sum
  · simp [B3434, ePlus, perpEmbed]; ring

/-- `{3, 4, 3, 4}` Coxeter generator `r_0` on `Q3434`: swaps coordinates `1 ↔ 2`. -/
def coxGen0 (R : Type*) [CommRing R] : Matrix (Fin 5) (Fin 5) R :=
  !![1, 0, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

/-- `{3, 4, 3, 4}` Coxeter generator `r_1` on `Q3434`: swaps coordinates `2 ↔ 3`. -/
def coxGen1 (R : Type*) [CommRing R] : Matrix (Fin 5) (Fin 5) R :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 0, 1]

/-- `{3, 4, 3, 4}` Coxeter generator `r_2` on `Q3434`: negates coordinate `3`. -/
def coxGen2 (R : Type*) [CommRing R] : Matrix (Fin 5) (Fin 5) R :=
  !![1, 0, 0,  0, 0;
     0, 1, 0,  0, 0;
     0, 0, 1,  0, 0;
     0, 0, 0, -1, 0;
     0, 0, 0,  0, 1]

/-- `{3, 4, 3, 4}` Coxeter generator `r_3` on `Q3434`: Householder reflection across
    `α_3 = (0, -1, -1, -1, 1)` (`Q'(α_3) = 4`), parameterized by `half = 2⁻¹`. -/
def coxGen3 {R : Type*} [CommRing R] (half : R) : Matrix (Fin 5) (Fin 5) R :=
  !![1, 0,        0,        0,        0;
     0, 1 - half, -half,    -half,    half;
     0, -half,    1 - half, -half,    half;
     0, -half,    -half,    1 - half, half;
     0, half,     half,     half,     1 - half]

/-- `{3, 4, 3, 4}` hyperbolic facet Coxeter generator `r_4` on `Q3434`: Householder reflection
    across `α_4 = (1, 0, 0, 0, -2)` (`Q'(α_4) = 2`), strictly integral over `ℤ`. -/
def coxGen4 (R : Type*) [CommRing R] : Matrix (Fin 5) (Fin 5) R :=
  !![ 3, 0, 0, 0,  2;
      0, 1, 0, 0,  0;
      0, 0, 1, 0,  0;
      0, 0, 0, 1,  0;
     -4, 0, 0, 0, -3]

/-- Helper verifying that a `5 × 5` matrix preserves `gramQ3434 R`. -/
def PreservesQ3434 {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) : Prop :=
  Mᵀ * gramQ3434 R * M = gramQ3434 R

private lemma preservesQ3434_mulVec {R : Type*} [CommRing R] {M : Matrix (Fin 5) (Fin 5) R}
    (hM : PreservesQ3434 M) (y : Fin 5 → R) :
    Q3434 (M.mulVec y) = Q3434 y := by
  have hquad : ∀ v : Fin 5 → R, Q3434 v = dotProduct v ((gramQ3434 R).mulVec v) := by
    intro v
    simp [Q3434, gramQ3434, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_five]
    ring
  rw [hquad (M.mulVec y), hquad y, Matrix.mulVec_mulVec]
  calc
    dotProduct (M.mulVec y) ((gramQ3434 R * M).mulVec y)
        = dotProduct y (Mᵀ.mulVec ((gramQ3434 R * M).mulVec y)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_eq_vecMul_transpose,
              Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
    _ = dotProduct y ((Mᵀ * (gramQ3434 R * M)).mulVec y) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct y ((gramQ3434 R).mulVec y) := by rw [← Matrix.mul_assoc, hM]

private lemma cox3434_action_over_ring_with_half {R : Type*} [CommRing R] (half : R)
    (h2 : 2 * half = 1) :
    let g0 := coxGen0 R
    let g1 := coxGen1 R
    let g2 := coxGen2 R
    let g3 := coxGen3 half
    let g4 := coxGen4 R
    (PreservesQ3434 g0 ∧ PreservesQ3434 g1 ∧ PreservesQ3434 g2 ∧
      PreservesQ3434 g3 ∧ PreservesQ3434 g4) ∧
    (g0 * g0 = 1 ∧ g1 * g1 = 1 ∧ g2 * g2 = 1 ∧ g3 * g3 = 1 ∧ g4 * g4 = 1) ∧
    ((g0 * g1) ^ 3 = 1 ∧ (g1 * g2) ^ 4 = 1 ∧ (g2 * g3) ^ 3 = 1 ∧ (g3 * g4) ^ 4 = 1 ∧
      (g0 * g2) ^ 2 = 1 ∧ (g0 * g3) ^ 2 = 1 ∧ (g0 * g4) ^ 2 = 1 ∧
      (g1 * g3) ^ 2 = 1 ∧ (g1 * g4) ^ 2 = 1 ∧ (g2 * g4) ^ 2 = 1) := by
  have h2sq : 4 * half ^ 2 = 1 := by linear_combination (2 * half + 1) * h2
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [PreservesQ3434, coxGen0, gramQ3434, Matrix.mul_apply, Fin.sum_univ_five]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [PreservesQ3434, coxGen1, gramQ3434, Matrix.mul_apply, Fin.sum_univ_five]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [PreservesQ3434, coxGen2, gramQ3434, Matrix.mul_apply, Fin.sum_univ_five]
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [PreservesQ3434, coxGen3, gramQ3434, Matrix.mul_apply, Fin.sum_univ_five];
       try linear_combination -h2 + h2sq; try linear_combination h2 - h2sq; try ring)
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [PreservesQ3434, coxGen4, gramQ3434, Matrix.mul_apply, Fin.sum_univ_five]; try ring)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [coxGen0, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [coxGen1, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [coxGen2, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [coxGen3, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply];
       try linear_combination -h2 + h2sq; try linear_combination h2 - h2sq; try ring)
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [coxGen4, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]; try ring)
  -- (g0 * g1)^3 = 1
  · rw [pow_succ, pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coxGen0, coxGen1, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]
  -- (g1 * g2)^4 = 1
  · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_two, pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coxGen1, coxGen2, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]
  -- (g2 * g3)^3 = 1
  · have h23_sq : (coxGen2 R * coxGen3 half) ^ 2 =
        !![1, 0, 0, 0, 0;
           0, 1 - half, -half, half, half;
           0, -half, 1 - half, half, half;
           0, -half, -half, half - 1, half;
           0, half, half, -half, 1 - half] := by
      rw [pow_two]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [coxGen2, coxGen3, Matrix.mul_apply, Fin.sum_univ_five];
         try linear_combination -h2 + h2sq; try linear_combination h2 - h2sq;
         try linear_combination -h2; try linear_combination h2; try ring)
    rw [pow_succ, h23_sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [coxGen2, coxGen3, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply];
       try linear_combination -h2 + h2sq; try linear_combination h2 - h2sq;
       try linear_combination -h2; try linear_combination h2; try ring)
  -- (g3 * g4)^4 = 1
  · have h34_sq : (coxGen3 half * coxGen4 R) ^ 2 =
        !![ 5, -2, -2, -2,  2;
           -2,  1,  0,  0, -2;
           -2,  0,  1,  0, -2;
           -2,  0,  0,  1, -2;
           -6,  2,  2,  2, -3] := by
      rw [pow_two]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [coxGen3, coxGen4, Matrix.mul_apply, Fin.sum_univ_five];
         try linear_combination (4 * half - 4) * h2;
         try linear_combination (4 - 4 * half) * h2;
         try linear_combination (2 * half - 2) * h2;
         try linear_combination (2 - 2 * half) * h2;
         try linear_combination (6 * half - 6) * h2;
         try linear_combination (6 - 6 * half) * h2;
         try linear_combination (8 * half - 8) * h2;
         try linear_combination (8 - 8 * half) * h2;
         try linear_combination (-3 * half + 3) * h2;
         try linear_combination (3 * half - 3) * h2;
         try ring)
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h34_sq, pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]; try ring)
  -- Non-adjacent commuting pairs
  · rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [coxGen0, coxGen2, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]
  · rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [coxGen0, coxGen3, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply];
       try linear_combination -h2 + h2sq; try linear_combination h2 - h2sq; try ring)
  · rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [coxGen0, coxGen4, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]; try ring)
  · rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [coxGen1, coxGen3, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply];
       try linear_combination -h2 + h2sq; try linear_combination h2 - h2sq; try ring)
  · rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [coxGen1, coxGen4, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]; try ring)
  · rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [coxGen2, coxGen4, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]; try ring)

private lemma cox3434_mod_p_noncomm_and_orders {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    let half : ZMod p := (2 : ZMod p)⁻¹
    let g0 := coxGen0 (ZMod p)
    let g1 := coxGen1 (ZMod p)
    let g2 := coxGen2 (ZMod p)
    let g3 := coxGen3 half
    let g4 := coxGen4 (ZMod p)
    g0 * g1 ≠ g1 * g0 ∧
    g1 * g2 ≠ g2 * g1 ∧
    g2 * g3 ≠ g3 * g2 ∧
    g3 * g4 ≠ g4 * g3 ∧
    orderOf (g0 * g1) = 3 ∧
    orderOf (g1 * g2) = 4 ∧
    orderOf (g2 * g3) = 3 ∧
    orderOf (g3 * g4) = 4 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd)
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have hhalf_ne : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero h2ne
  have hrel := cox3434_action_over_ring_with_half (2 : ZMod p)⁻¹ h2inv
  dsimp only at hrel ⊢
  set half : ZMod p := (2 : ZMod p)⁻¹
  set g0 := coxGen0 (ZMod p)
  set g1 := coxGen1 (ZMod p)
  set g2 := coxGen2 (ZMod p)
  set g3 := coxGen3 half
  set g4 := coxGen4 (ZMod p)
  have h01_ne1 : g0 * g1 ≠ 1 := by
    intro h
    have h12 := congrFun (congrFun h 1) 3
    simp [g0, g1, coxGen0, coxGen1, Matrix.mul_apply, Fin.sum_univ_five] at h12
  have h12_sq_ne1 : (g1 * g2) ^ 2 ≠ 1 := by
    intro h
    have h22 := congrFun (congrFun h 2) 2
    rw [pow_two] at h22
    simp [g1, g2, coxGen1, coxGen2, Matrix.mul_apply, Fin.sum_univ_five] at h22
    have : (2 : ZMod p) = 0 := by linear_combination -h22
    exact h2ne this
  have h23_ne1 : g2 * g3 ≠ 1 := by
    intro h
    have h12 := congrFun (congrFun h 1) 2
    simp [g2, g3, coxGen2, coxGen3, Matrix.mul_apply, Fin.sum_univ_five] at h12
    exact hhalf_ne h12
  have h34_sq_ne1 : (g3 * g4) ^ 2 ≠ 1 := by
    intro h
    have h10 := congrFun (congrFun h 1) 0
    rw [pow_two] at h10
    simp [g3, g4, coxGen3, coxGen4, Matrix.mul_apply, Fin.sum_univ_five] at h10
    have hsimp : (-2 : ZMod p) = 0 := by linear_combination h10 + 2 * (half - 1) * h2inv
    exact h2ne (by linear_combination -hsimp)
  have hord01 : orderOf (g0 * g1) = 3 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) hrel.2.2.1 ?_
    intro q hq hd
    have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd
    subst hq3
    simpa using h01_ne1
  have hord12 : orderOf (g1 * g2) = 4 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) hrel.2.2.2.1 ?_
    intro q hq hd
    have hq2 : q = 2 := by
      have := hq.dvd_of_dvd_pow (by simpa [show (4 : ℕ) = 2 ^ 2 by decide] using hd)
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
    subst hq2
    simpa using h12_sq_ne1
  have hord23 : orderOf (g2 * g3) = 3 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) hrel.2.2.2.2.1 ?_
    intro q hq hd
    have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd
    subst hq3
    simpa using h23_ne1
  have hord34 : orderOf (g3 * g4) = 4 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) hrel.2.2.2.2.2.1 ?_
    intro q hq hd
    have hq2 : q = 2 := by
      have := hq.dvd_of_dvd_pow (by simpa [show (4 : ℕ) = 2 ^ 2 by decide] using hd)
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
    subst hq2
    simpa using h34_sq_ne1
  have hnc_of_ord : ∀ {a b : Matrix (Fin 5) (Fin 5) (ZMod p)},
      a * a = 1 → b * b = 1 → (a * b) ^ 2 ≠ 1 → a * b ≠ b * a := by
    intro a b ha hb hsq hcomm
    apply hsq
    calc (a * b) ^ 2 = (a * b) * (a * b) := pow_two _
      _ = (a * b) * (b * a) := by rw [hcomm]
      _ = a * ((b * b) * a) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hb, Matrix.one_mul, ha]
  have h01_sq_ne1 : (g0 * g1) ^ 2 ≠ 1 := by
    intro h
    have hd : orderOf (g0 * g1) ∣ 2 := orderOf_dvd_of_pow_eq_one h
    rw [hord01] at hd
    exact absurd hd (by decide)
  have h23_sq_ne1 : (g2 * g3) ^ 2 ≠ 1 := by
    intro h
    have hd : orderOf (g2 * g3) ∣ 2 := orderOf_dvd_of_pow_eq_one h
    rw [hord23] at hd
    exact absurd hd (by decide)
  exact ⟨hnc_of_ord hrel.2.1.1 hrel.2.1.2.1 h01_sq_ne1,
    hnc_of_ord hrel.2.1.2.1 hrel.2.1.2.2.1 h12_sq_ne1,
    hnc_of_ord hrel.2.1.2.2.1 hrel.2.1.2.2.2.1 h23_sq_ne1,
    hnc_of_ord hrel.2.1.2.2.2.1 hrel.2.1.2.2.2.2 h34_sq_ne1,
    hord01, hord12, hord23, hord34⟩

/--
**Headline Theorem 3 (`{3, 4, 3, 4}` Hasse-Witt `ℚ_p`-Rank Dichotomy and Mod-`p` Orthogonal Coxeter Action):**

Scope: Proves four exact local quadratic-form and arithmetic-group theorems for the `{3, 4, 3, 4}`
Lorentzian form `Q3434(y) = -2 y₀² + y₁² + y₂² + y₃² + y₄²`:
1. Exact orthogonal Witt splitting `Q3434 ≅ H ⊥ ⟨2, 1, 1⟩` over every field `K` of characteristic
   `≠ 2`, with `Q3434 e_+ = Q3434 e_- = 0`, `B3434 e_+ e_- = -4`, and
   `Q3434 (perpEmbed c d e) = 2 c² + d² + e²`.
2. Exact `p = 2` rank-1 obstruction:
   - over `ℤ`: `2 c² + d² + e² ≡ 0 (mod 8) → 2 ∣ c ∧ 2 ∣ d ∧ 2 ∣ e` (and only `(0, 0, 0)` solves
     `2 c² + d² + e² = 0`);
   - over `ℚ_[2]`: `⟨2, 1, 1⟩` is unconditionally anisotropic (`2 c² + d² + e² = 0 → c = d = e = 0`),
     so `Q3434` has isotropic vector `e_+ ≠ 0` yet admits **no** 2-dimensional totally isotropic
     subspace over `ℚ_[2]` (exact `ℚ_[2]`-Witt index `= 1`).
3. Exact odd-prime rank-2 splitting: for every odd prime `p`, pigeonhole gives a smooth solution
   `2 + d² + e² = 0` (`4 ≠ 0`) and an explicit totally isotropic 2-plane over `ZMod p`, and
   Hensel's lemma lifts it to an explicit 2-dimensional totally isotropic subspace over `ℚ_[p]`
   (exact `ℚ_[p]`-Witt index `= 2`).
4. Exact mod-`p` orthogonal action of all five `{3, 4, 3, 4}` Coxeter generators `r_0, ..., r_4`
   on `Q3434` over `ZMod p` for every odd prime `p` (all 5 preserve `Q3434`, all 15 `{3, 4, 3, 4}`
   Coxeter relations hold, all adjacent pairs fail to commute, and `orderOf` of the four braid
   products equals `(3, 4, 3, 4)`), instantiated explicitly at `p ∈ {3, 5, 7}`.

Does not prove: Global Bruhat-Tits apartment structure, surjectivity of `W({3, 4, 3, 4}) → O(Q3434, 𝔽_p)`
onto the full spinor-norm subgroup, or global Hasse-Minkowski classification of all ternary forms.
-/
theorem thm_coxeter3434_hasse_witt_qp_rank_dichotomy_and_mod_p_orthogonal_action :
    (∀ (K : Type*) [Field K], (2 : K) ≠ 0 → ∀ y : Fin 5 → K,
      Q3434 (ePlus : Fin 5 → K) = 0 ∧
      Q3434 (eMinus : Fin 5 → K) = 0 ∧
      B3434 (ePlus : Fin 5 → K) eMinus = -4 ∧
      (∀ c d e : K, Q3434 (perpEmbed c d e) = 2 * c ^ 2 + d ^ 2 + e ^ 2) ∧
      Q3434 y = -8 * ((2 * y 0 + y 1 + y 2) / 4) * ((2 * y 0 - y 1 - y 2) / 4) +
        (2 * ((y 1 - y 2) / 2) ^ 2 + y 3 ^ 2 + y 4 ^ 2)) ∧
    ((∀ c d e : ℤ, (2 * c ^ 2 + d ^ 2 + e ^ 2) % 8 = 0 → 2 ∣ c ∧ 2 ∣ d ∧ 2 ∣ e) ∧
      (∀ c d e : ℤ, 2 * c ^ 2 + d ^ 2 + e ^ 2 = 0 → c = 0 ∧ d = 0 ∧ e = 0) ∧
      (∀ c d e : ℚ_[2], 2 * c ^ 2 + d ^ 2 + e ^ 2 = 0 → c = 0 ∧ d = 0 ∧ e = 0) ∧
      (Q3434 (ePlus : Fin 5 → ℚ_[2]) = 0 ∧ (ePlus : Fin 5 → ℚ_[2]) ≠ 0) ∧
      ¬ ∃ u v : Fin 5 → ℚ_[2], IsTotallyIsotropic2Plane u v) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (∃ d e : ZMod p, 2 + d ^ 2 + e ^ 2 = 0 ∧ (4 : ZMod p) ≠ 0 ∧
        IsTotallyIsotropic2Plane (ePlus : Fin 5 → ZMod p) (perpEmbed 1 d e)) ∧
      (∃ u v : Fin 5 → ℚ_[p], IsTotallyIsotropic2Plane u v)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      let half : ZMod p := (2 : ZMod p)⁻¹
      let g0 := coxGen0 (ZMod p)
      let g1 := coxGen1 (ZMod p)
      let g2 := coxGen2 (ZMod p)
      let g3 := coxGen3 half
      let g4 := coxGen4 (ZMod p)
      (PreservesQ3434 g0 ∧ PreservesQ3434 g1 ∧ PreservesQ3434 g2 ∧
        PreservesQ3434 g3 ∧ PreservesQ3434 g4) ∧
      (∀ y : Fin 5 → ZMod p,
        Q3434 (g0.mulVec y) = Q3434 y ∧ Q3434 (g1.mulVec y) = Q3434 y ∧
        Q3434 (g2.mulVec y) = Q3434 y ∧ Q3434 (g3.mulVec y) = Q3434 y ∧
        Q3434 (g4.mulVec y) = Q3434 y) ∧
      (g0 * g0 = 1 ∧ g1 * g1 = 1 ∧ g2 * g2 = 1 ∧ g3 * g3 = 1 ∧ g4 * g4 = 1) ∧
      ((g0 * g1) ^ 3 = 1 ∧ (g1 * g2) ^ 4 = 1 ∧ (g2 * g3) ^ 3 = 1 ∧ (g3 * g4) ^ 4 = 1 ∧
        (g0 * g2) ^ 2 = 1 ∧ (g0 * g3) ^ 2 = 1 ∧ (g0 * g4) ^ 2 = 1 ∧
        (g1 * g3) ^ 2 = 1 ∧ (g1 * g4) ^ 2 = 1 ∧ (g2 * g4) ^ 2 = 1) ∧
      (g0 * g1 ≠ g1 * g0 ∧ g1 * g2 ≠ g2 * g1 ∧ g2 * g3 ≠ g3 * g2 ∧ g3 * g4 ≠ g4 * g3 ∧
        orderOf (g0 * g1) = 3 ∧ orderOf (g1 * g2) = 4 ∧
        orderOf (g2 * g3) = 3 ∧ orderOf (g3 * g4) = 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h2 y
    refine ⟨by simp [Q3434, ePlus]; ring, by simp [Q3434, eMinus]; ring,
      by simp [B3434, ePlus, eMinus]; ring,
      fun c d e => by simp [Q3434, perpEmbed]; ring,
      (witt_splitting_Q3434 h2 y).2.2⟩
  · refine ⟨ternary_mod8_all_even, ?_, ternary_padic2_anisotropic,
      ⟨by simp [Q3434, ePlus]; ring, ?_⟩, no_totally_isotropic_2plane_padic2⟩
    · intro c d e h0
      exact ⟨by nlinarith [sq_nonneg c, sq_nonneg d, sq_nonneg e],
        by nlinarith [sq_nonneg c, sq_nonneg d, sq_nonneg e],
        by nlinarith [sq_nonneg c, sq_nonneg d, sq_nonneg e]⟩
    · intro h0
      have h00 := congrFun h0 0
      simp [ePlus] at h00
  · intro p _ hp2
    exact ⟨exists_totally_isotropic_2plane_zmod hp2, exists_totally_isotropic_2plane_padic hp2⟩
  · intro p _ hp2
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd)
    have hrel := cox3434_action_over_ring_with_half (2 : ZMod p)⁻¹ (mul_inv_cancel₀ h2ne)
    have hord := cox3434_mod_p_noncomm_and_orders (p := p) hp2
    refine ⟨hrel.1, fun y => ⟨preservesQ3434_mulVec hrel.1.1 y,
      preservesQ3434_mulVec hrel.1.2.1 y,
      preservesQ3434_mulVec hrel.1.2.2.1 y,
      preservesQ3434_mulVec hrel.1.2.2.2.1 y,
      preservesQ3434_mulVec hrel.1.2.2.2.2 y⟩,
      hrel.2.1, hrel.2.2, hord⟩

/-! ## Section 4: Cyclotomic Mod-73 Shadow Homomorphism, Unitarity Preservation, and Recurrence Periodicity -/

/-- Formal cyclotomic conjugation endomorphism `X ↦ X^71` on `ℤ[X]` (matching `ζ_72⁻¹ = ζ_72^71`). -/
def conjPoly72 : Polynomial ℤ →+* Polynomial ℤ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 71)

/-- Entrywise reduction ring homomorphism `M_N(ℤ[X]) →+* M_N(ZMod 73)` induced by `evalZ72Mod73`. -/
def mapMatrixZ72Mod73 {N : ℕ} :
    Matrix (Fin N) (Fin N) (Polynomial ℤ) →+* Matrix (Fin N) (Fin N) (ZMod 73) :=
  RingHom.mapMatrix evalZ72Mod73

/-- Entrywise conjugate-eval reduction `M_N(ℤ[X]) →+* M_N(ZMod 73)` sending `X ↦ 44 = 5⁻¹`. -/
def mapMatrixZ72ConjMod73 {N : ℕ} :
    Matrix (Fin N) (Fin N) (Polynomial ℤ) →+* Matrix (Fin N) (Fin N) (ZMod 73) :=
  RingHom.mapMatrix evalZ72ConjMod73

/-- Formal cyclotomic conjugate-transpose `Uᴴ = (U.map conjPoly72)ᵀ` on `M_N(ℤ[X])`. -/
def conjTranspose72 {N : ℕ} (U : Matrix (Fin N) (Fin N) (Polynomial ℤ)) :
    Matrix (Fin N) (Fin N) (Polynomial ℤ) :=
  (U.map conjPoly72)ᵀ

/-- Scaled `ℤ[ζ_72][1/6] → ZMod 73` shadow matrix `61^k • mapMatrixZ72Mod73 M` representing `6^{-k} M`. -/
def shadowMat73 {N : ℕ} (M : Matrix (Fin N) (Fin N) (Polynomial ℤ)) (k : ℕ) :
    Matrix (Fin N) (Fin N) (ZMod 73) :=
  ((61 : ZMod 73) ^ k) • mapMatrixZ72Mod73 M

/-- Transition amplitude `⟨ψ_f, U^t ψ_i⟩` at discrete step `t` over any commutative ring `R`. -/
def transitionAmp {N : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin N) (Fin N) R) (ψf ψi : Fin N → R) (t : ℕ) : R :=
  dotProduct ψf ((U ^ t).mulVec ψi)

private lemma evalZ72Mod73_comp_conjPoly72 (P : Polynomial ℤ) :
    evalZ72Mod73 (conjPoly72 P) = evalZ72ConjMod73 P := by
  have hcomp : evalZ72Mod73.comp conjPoly72 = evalZ72ConjMod73 := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [evalZ72Mod73, conjPoly72, evalZ72ConjMod73]
    · simp only [RingHom.comp_apply, conjPoly72, evalZ72Mod73, evalZ72ConjMod73,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_pow]
      decide
  exact RingHom.congr_fun hcomp P

private lemma mapMatrixZ72Mod73_conjTranspose72 {N : ℕ}
    (U : Matrix (Fin N) (Fin N) (Polynomial ℤ)) :
    mapMatrixZ72Mod73 (conjTranspose72 U) = (mapMatrixZ72ConjMod73 U)ᵀ := by
  ext i j
  simp only [mapMatrixZ72Mod73, mapMatrixZ72ConjMod73, conjTranspose72, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.transpose_apply]
  exact evalZ72Mod73_comp_conjPoly72 (U j i)

private lemma isUnit_shadowMat73_of_formal_unitary {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (Polynomial ℤ)) (k : ℕ)
    (hunit : ∀ i j : Fin N, Polynomial.cyclotomic 72 ℤ ∣
      (conjTranspose72 M * M - Polynomial.C ((6 : ℤ) ^ (2 * k)) • (1 : Matrix (Fin N) (Fin N) (Polynomial ℤ))) i j) :
    IsUnit (shadowMat73 M k) := by
  let A : Matrix (Fin N) (Fin N) (ZMod 73) := shadowMat73 M k
  let B : Matrix (Fin N) (Fin N) (ZMod 73) :=
    ((61 : ZMod 73) ^ k) • (mapMatrixZ72ConjMod73 M)ᵀ
  have hBA : B * A = 1 := by
    have hprod_eq : mapMatrixZ72Mod73 (conjTranspose72 M * M) =
        ((6 : ZMod 73) ^ (2 * k)) • (1 : Matrix (Fin N) (Fin N) (ZMod 73)) := by
      ext i j
      obtain ⟨Q, hQ⟩ := hunit i j
      have hev := congrArg evalZ72Mod73 hQ
      rw [map_mul, evalZ72Mod73_cyclotomic_72, zero_mul] at hev
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul] at hev
      have hC : evalZ72Mod73 (Polynomial.C ((6 : ℤ) ^ (2 * k))) = (6 : ZMod 73) ^ (2 * k) := by
        simp [evalZ72Mod73]
      rw [hC] at hev
      have h1 : evalZ72Mod73 ((1 : Matrix (Fin N) (Fin N) (Polynomial ℤ)) i j) =
          (1 : Matrix (Fin N) (Fin N) (ZMod 73)) i j := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      rw [h1] at hev
      change evalZ72Mod73 ((conjTranspose72 M * M) i j) =
          (6 : ZMod 73) ^ (2 * k) * (1 : Matrix (Fin N) (Fin N) (ZMod 73)) i j
      exact sub_eq_zero.mp hev
    have h61 : (61 : ZMod 73) * 6 = 1 := by decide
    calc
      B * A = (((61 : ZMod 73) ^ k) * ((61 : ZMod 73) ^ k)) •
          ((mapMatrixZ72ConjMod73 M)ᵀ * mapMatrixZ72Mod73 M) := by
            simp [A, B, shadowMat73, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((61 : ZMod 73) ^ (2 * k)) •
          mapMatrixZ72Mod73 (conjTranspose72 M * M) := by
            rw [← mapMatrixZ72Mod73_conjTranspose72, ← map_mul, ← pow_add,
              show k + k = 2 * k by omega]
      _ = ((61 : ZMod 73) ^ (2 * k) * (6 : ZMod 73) ^ (2 * k)) • 1 := by
            rw [hprod_eq, smul_smul]
      _ = 1 := by
            rw [← mul_pow, h61, one_pow, one_smul]
  have hdet : IsUnit A.det := by
    have hmul := congrArg Matrix.det hBA
    rw [Matrix.det_mul, Matrix.det_one] at hmul
    exact isUnit_of_mul_eq_one_right B.det A.det hmul
  exact (Matrix.isUnit_iff_isUnit_det A).mpr hdet

private lemma finite_matrix_eventually_periodic {N : ℕ} {R : Type*} [CommRing R] [Fintype R]
    (U : Matrix (Fin N) (Fin N) R) :
    ∃ t₀ T : ℕ, 0 < T ∧ ∀ t : ℕ, t₀ ≤ t → U ^ (t + T) = U ^ t := by
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => U ^ t)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hEq.symm (by omega)
  refine ⟨i, j - i, by omega, ?_⟩
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hbase : U ^ (i + (j - i)) = U ^ i := by
    rw [Nat.add_sub_cancel' hlt.le]
    exact hEq.symm
  calc
    U ^ (i + d + (j - i)) = U ^ (i + (j - i) + d) := by congr 1; omega
    _ = U ^ (i + (j - i)) * U ^ d := pow_add U _ _
    _ = U ^ i * U ^ d := by rw [hbase]
    _ = U ^ (i + d) := (pow_add U _ _).symm

private lemma finite_unit_matrix_strictly_periodic {N : ℕ} {R : Type*} [CommRing R] [Fintype R]
    (U : Matrix (Fin N) (Fin N) R) (hU : IsUnit U) :
    ∃ T : ℕ, 0 < T ∧ U ^ T = 1 ∧ ∀ t : ℕ, U ^ (t + T) = U ^ t := by
  obtain ⟨t₀, T, hT, hev⟩ := finite_matrix_eventually_periodic U
  have hbase : U ^ t₀ * U ^ T = U ^ t₀ * 1 := by
    rw [← pow_add, mul_one]
    exact hev t₀ le_rfl
  have hUT : U ^ T = 1 := (hU.pow t₀).mul_left_cancel hbase
  refine ⟨T, hT, hUT, fun t => ?_⟩
  rw [pow_add, hUT, mul_one]

private lemma transitionAmp_mod_period {N : ℕ} {R : Type*} [CommRing R]
    {U : Matrix (Fin N) (Fin N) R} {T : ℕ} (hUT : U ^ T = 1)
    (ψf ψi : Fin N → R) (t : ℕ) :
    transitionAmp U ψf ψi t = transitionAmp U ψf ψi (t % T) := by
  unfold transitionAmp
  have hpow : U ^ t = U ^ (t % T) := by
    conv_lhs => rw [← Nat.div_add_mod t T]
    rw [pow_add, pow_mul, hUT, one_pow, one_mul]
  rw [hpow]

private lemma transitionAmp_map {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix (Fin N) (Fin N) R) (ψf ψi : Fin N → R) (t : ℕ) :
    f (transitionAmp M ψf ψi t) =
      transitionAmp (RingHom.mapMatrix f M) (fun i => f (ψf i)) (fun j => f (ψi j)) t := by
  unfold transitionAmp
  rw [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Matrix.mulVec, dotProduct, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  congr 1
  have hpow : RingHom.mapMatrix f (M ^ t) = (RingHom.mapMatrix f M) ^ t := map_pow _ M t
  exact congrFun (congrFun hpow i) j

private lemma zero_loss_shadow_rejection {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (Polynomial ℤ)) (k : ℕ)
    (ψf ψi : Fin N → Polynomial ℤ) (t : ℕ)
    (hexact0 : transitionAmp (RingHom.mapMatrix (Polynomial.aeval zeta72).toRingHom M)
      (fun i => Polynomial.aeval zeta72 (ψf i))
      (fun j => Polynomial.aeval zeta72 (ψi j)) t = 0) :
    transitionAmp (shadowMat73 M k)
      (fun i => evalZ72Mod73 (ψf i))
      (fun j => evalZ72Mod73 (ψi j)) t = 0 := by
  let P : Polynomial ℤ := transitionAmp M ψf ψi t
  have haeval0 : Polynomial.aeval zeta72 P = 0 := by
    have hmap := transitionAmp_map (Polynomial.aeval zeta72).toRingHom M ψf ψi t
    exact hmap.trans hexact0
  have hprim72 : IsPrimitiveRoot zeta72 72 := Complex.isPrimitiveRoot_exp 72 (by norm_num)
  have hmin : minpoly ℤ zeta72 = Polynomial.cyclotomic 72 ℤ :=
    (Polynomial.cyclotomic_eq_minpoly hprim72 (by norm_num)).symm
  have hdvd : Polynomial.cyclotomic 72 ℤ ∣ P := by
    rw [← hmin]
    exact minpoly.isIntegrallyClosed_dvd (hprim72.isIntegral (by norm_num)) haeval0
  obtain ⟨Q, hQ⟩ := hdvd
  have hev0 : evalZ72Mod73 P = 0 := by
    rw [hQ, map_mul, evalZ72Mod73_cyclotomic_72, zero_mul]
  have hshadow_unscaled :
      transitionAmp (mapMatrixZ72Mod73 M)
        (fun i => evalZ72Mod73 (ψf i))
        (fun j => evalZ72Mod73 (ψi j)) t = 0 := by
    rw [← transitionAmp_map evalZ72Mod73 M ψf ψi t]
    exact hev0
  unfold transitionAmp shadowMat73
  rw [smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hEq : dotProduct (fun i => evalZ72Mod73 (ψf i))
      (((mapMatrixZ72Mod73 M) ^ t).mulVec (fun j => evalZ72Mod73 (ψi j))) = 0 := hshadow_unscaled
  rw [hEq, mul_zero]

/--
**Headline Theorem 4 (Cyclotomic Mod-73 Shadow Homomorphism, Unitarity Preservation, and Exact Matrix Recurrence Periodicity):**

Scope: Proves four exact algebraic and dynamical-recurrence theorems for modular shadow verification:
1. Exact cyclotomic reduction homomorphism `evalZ72Mod73 : ℤ[X] →+* ZMod 73` (`X ↦ 5`) annihilating
   `Φ_72`, inverting `6` (`6 * 61 = 1`), and intertwining formal cyclotomic conjugation `X ↦ X^71`
   with `evalZ72ConjMod73` (`X ↦ 44 = 5⁻¹`, `5 * 44 = 1`).
2. Matrix homomorphism preservation for every dimension `N`: `mapMatrixZ72Mod73` preserves matrix
   multiplication and powers `(map U)^t = map (U^t)`, transforms `conjTranspose72` to
   `(mapMatrixZ72ConjMod73 U)ᵀ`, and sends every formally `ℤ[ζ_72][1/6]`-unitary matrix (`Φ_72 ∣ Uᴴ U - 6^{2k} I`)
   to an invertible unit `IsUnit (shadowMat73 M k)` in `M_N(ZMod 73)`.
3. Universal finite-ring matrix recurrence periodicity: for every `N : ℕ` and every finite
   commutative ring `R`, any `U : M_N(R)` is eventually periodic (`∃ t₀, T > 0, ∀ t ≥ t₀, U^{t+T} = U^t`),
   and every unit `IsUnit U` is strictly periodic from `t = 0` (`∃ T > 0, U^T = 1 ∧ ∀ t, U^{t+T} = U^t`),
   so every transition amplitude `t ↦ ⟨ψ_f, U^t ψ_i⟩` depends only on `t % T` and its zero set is an
   exact union of arithmetic progressions modulo `T`.
4. Exact zero-loss modular shadow filter: whenever a `ℤ[ζ_72][1/6]` transition amplitude vanishes at
   step `t`, its mod-73 shadow amplitude vanishes at step `t` (so nonzero mod-73 shadow certifies
   exact non-vanishing with zero false negatives), and for formally unitary evolutions the entire
   exact zero set lies inside the periodic mod-`T` shadow zero set.

Does not prove: Lower bounds on the multiplicative period `T` of specific quantum cellular automata,
non-emptiness of exact zeros from modular zeros (modular vanishing is necessary, not sufficient), or
computational complexity bounds for computing `T`.
-/
theorem thm_cyclotomic_mod_p_shadow_homomorphism_and_matrix_recurrence_periodicity :
    (evalZ72Mod73 (Polynomial.cyclotomic 72 ℤ) = 0 ∧
      evalZ72Mod73 (Polynomial.C 6) = (6 : ZMod 73) ∧
      IsUnit (6 : ZMod 73) ∧ (6 : ZMod 73) * 61 = 1 ∧
      (5 : ZMod 73) * 44 = 1 ∧
      (∀ P : Polynomial ℤ, evalZ72Mod73 (conjPoly72 P) = evalZ72ConjMod73 P)) ∧
    (∀ (N : ℕ) (U V : Matrix (Fin N) (Fin N) (Polynomial ℤ)) (t : ℕ),
      mapMatrixZ72Mod73 (U * V) = mapMatrixZ72Mod73 U * mapMatrixZ72Mod73 V ∧
      mapMatrixZ72Mod73 (U ^ t) = (mapMatrixZ72Mod73 U) ^ t ∧
      mapMatrixZ72Mod73 (conjTranspose72 U) = (mapMatrixZ72ConjMod73 U)ᵀ) ∧
    (∀ (N : ℕ) (M : Matrix (Fin N) (Fin N) (Polynomial ℤ)) (k : ℕ),
      (∀ i j : Fin N, Polynomial.cyclotomic 72 ℤ ∣
        (conjTranspose72 M * M -
          Polynomial.C ((6 : ℤ) ^ (2 * k)) • (1 : Matrix (Fin N) (Fin N) (Polynomial ℤ))) i j) →
      IsUnit (shadowMat73 M k)) ∧
    (∀ (N : ℕ) (R : Type*) [CommRing R] [Fintype R] (U : Matrix (Fin N) (Fin N) R),
      (∃ t₀ T : ℕ, 0 < T ∧ ∀ t : ℕ, t₀ ≤ t → U ^ (t + T) = U ^ t) ∧
      (IsUnit U → ∃ T : ℕ, 0 < T ∧ U ^ T = 1 ∧
        (∀ t : ℕ, U ^ (t + T) = U ^ t) ∧
        (∀ (ψf ψi : Fin N → R) (t : ℕ),
          transitionAmp U ψf ψi (t + T) = transitionAmp U ψf ψi t ∧
          (transitionAmp U ψf ψi t = 0 ↔ transitionAmp U ψf ψi (t % T) = 0)))) ∧
    (∀ (N : ℕ) (M : Matrix (Fin N) (Fin N) (Polynomial ℤ)) (k : ℕ)
        (ψf ψi : Fin N → Polynomial ℤ),
      (∀ t : ℕ,
        transitionAmp (RingHom.mapMatrix (Polynomial.aeval zeta72).toRingHom M)
          (fun i => Polynomial.aeval zeta72 (ψf i))
          (fun j => Polynomial.aeval zeta72 (ψi j)) t = 0 →
        transitionAmp (shadowMat73 M k)
          (fun i => evalZ72Mod73 (ψf i))
          (fun j => evalZ72Mod73 (ψi j)) t = 0) ∧
      (IsUnit (shadowMat73 M k) →
        ∃ T : ℕ, 0 < T ∧
          ∀ t : ℕ,
            transitionAmp (RingHom.mapMatrix (Polynomial.aeval zeta72).toRingHom M)
              (fun i => Polynomial.aeval zeta72 (ψf i))
              (fun j => Polynomial.aeval zeta72 (ψi j)) t = 0 →
            transitionAmp (shadowMat73 M k)
              (fun i => evalZ72Mod73 (ψf i))
              (fun j => evalZ72Mod73 (ψi j)) (t % T) = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨evalZ72Mod73_cyclotomic_72, by simp [evalZ72Mod73],
      ⟨⟨(6 : ZMod 73), 61, by decide, by decide⟩, rfl⟩, by decide, by decide,
      evalZ72Mod73_comp_conjPoly72⟩
  · intro N U V t
    exact ⟨map_mul mapMatrixZ72Mod73 U V, map_pow mapMatrixZ72Mod73 U t,
      mapMatrixZ72Mod73_conjTranspose72 U⟩
  · intro N M k hunit
    exact isUnit_shadowMat73_of_formal_unitary M k hunit
  · intro N R _ _ U
    refine ⟨finite_matrix_eventually_periodic U, ?_⟩
    intro hU
    obtain ⟨T, hT, hUT, hper⟩ := finite_unit_matrix_strictly_periodic U hU
    refine ⟨T, hT, hUT, hper, fun ψf ψi t => ?_⟩
    have hstep : transitionAmp U ψf ψi (t + T) = transitionAmp U ψf ψi t := by
      unfold transitionAmp
      rw [hper t]
    have hmod : transitionAmp U ψf ψi t = transitionAmp U ψf ψi (t % T) :=
      transitionAmp_mod_period hUT ψf ψi t
    exact ⟨hstep, by rw [hmod]⟩
  · intro N M k ψf ψi
    refine ⟨fun t h0 => zero_loss_shadow_rejection M k ψf ψi t h0, ?_⟩
    intro hUnit
    obtain ⟨T, hT, hUT, _⟩ := finite_unit_matrix_strictly_periodic (shadowMat73 M k) hUnit
    refine ⟨T, hT, fun t h0 => ?_⟩
    rw [← transitionAmp_mod_period hUT]
    exact zero_loss_shadow_rejection M k ψf ψi t h0

end AdelicCyclotomicBruhatTitsAndCongruenceRank
end Work
