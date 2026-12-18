module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intrinsic `Cl(2m)`, `Spin(10)` Cubic Anomaly Cancellation, `ZMod 3` Homological qLDPC Bounds, and `D_4` Triality

Scope: Four constructive pure-mathematics theorems over Mathlib's `CliffordAlgebra`,
`skewAdjointMatricesLieSubalgebra`, `ChainComplex`/`HomologicalComplex`, and `Module.Dual`:
1. `thm_clifford_even_chirality_and_spin10_lie_embedding`: chirality `ω = i^m e_0⋯e_{2m-1}` in `Cl(2m, ℂ)`
   (`ω^2 = 1`, odd anticommutation, even/`spinGroup` commutation) and `𝔰𝔬(2m)` Lie embedding (`Spin(10)`, `Spin(8)`).
2. `thm_spin10_intrinsic_cubic_anomaly_cancellation`: `2^m × 2^m` Brauer-Weyl `spinRep m`, charge conjugation
   intertwiner `C_m ρ(x) = ρ(reverse x)ᵀ C_m`, `16_+` complexity (`reverse ω = -ω`), and `Tr_{S_+}(ρ(X)^3) = 0` for all `m ≥ 4`, `X ∈ 𝔰𝔬(2m)`.
3. `thm_zmod3_chain_complex_homology_and_coboundary_distance_bound`: Euler-Poincaré identity, dual cochain
   transposition `dim H^k(C*) = dim H_k(C)`, and qLDPC distance lower bounds over `ZMod 3`.
4. `thm_d4_triality_outer_automorphism_order3_on_so8`: order-3 outer automorphism `d4Triality` of `𝔰𝔬(8, ℂ)`
   via octonions, quartic Casimir outerness, and cyclic `8_v → 8_c → 8_s → 8_v` permutation.

Does not prove: Dynamical symmetry breaking, Yang-Mills mass gap, explicit asymptotically good
`ZMod 3` quantum Tanner complex families, or global topological `Spin(8)` covering maps.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace CliffordSpin10TrialityAndModularHomology

open scoped Matrix ComplexConjugate

/-! ## Section 1: `Cl(2m, ℂ)`, Chirality Element `ω`, and the `𝔰𝔬(2m)` Bivector Lie Embedding -/

/-- Standard non-degenerate symmetric bilinear form `B(x, y) = ∑ i, x i * y i` on `Fin n → ℂ`. -/
def stdBilin (n : ℕ) : LinearMap.BilinForm ℂ (Fin n → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => ∑ i : Fin n, x i * y i)
    (fun x₁ x₂ y => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [mul_left_comm, Finset.mul_sum])

/-- Standard non-degenerate complex quadratic form `Q(x) = ∑ i, x i ^ 2` on `Fin n → ℂ`. -/
def stdQuadForm (n : ℕ) : QuadraticForm ℂ (Fin n → ℂ) :=
  (stdBilin n).toQuadraticMap

/-- Standard basis vector `e_a ∈ (Fin n → ℂ)`. -/
def stdBasis (n : ℕ) (a : Fin n) : Fin n → ℂ :=
  Pi.single a (1 : ℂ)

/-- Clifford generator `γ_a = ι Q (e_a) ∈ CliffordAlgebra (stdQuadForm n)`. -/
def cliffGen {n : ℕ} (a : Fin n) : CliffordAlgebra (stdQuadForm n) :=
  CliffordAlgebra.ι (stdQuadForm n) (stdBasis n a)

/-- Unnormalized volume product `e_0 * e_1 * ⋯ * e_{2m-1} ∈ Cl(2m, ℂ)`. -/
def volProd (m : ℕ) : CliffordAlgebra (stdQuadForm (2 * m)) :=
  ((List.finRange (2 * m)).map cliffGen).prod

/-- Chirality element `ω = i^m · e_0 · e_1 · ⋯ · e_{2m-1} ∈ Cl(2m, ℂ)`. -/
def chirality (m : ℕ) : CliffordAlgebra (stdQuadForm (2 * m)) :=
  (Complex.I ^ m) • volProd m

/-- Positive chirality projector `P_+ = (1 + ω) / 2 ∈ Cl(2m, ℂ)`. -/
def chiralityProjPlus (m : ℕ) : CliffordAlgebra (stdQuadForm (2 * m)) :=
  ((1 : ℂ) / 2) • (1 + chirality m)

/-- Negative chirality projector `P_- = (1 - ω) / 2 ∈ Cl(2m, ℂ)`. -/
def chiralityProjMinus (m : ℕ) : CliffordAlgebra (stdQuadForm (2 * m)) :=
  ((1 : ℂ) / 2) • (1 - chirality m)

/-- Clifford bivector `B_{ab} = (1/4) [e_a, e_b] ∈ Cl(n, ℂ)`. -/
def bivector {n : ℕ} (a b : Fin n) : CliffordAlgebra (stdQuadForm n) :=
  ((1 : ℂ) / 4) • (cliffGen a * cliffGen b - cliffGen b * cliffGen a)

/-- The complex special orthogonal Lie algebra `𝔰𝔬(n, ℂ)` as skew-adjoint matrices for `I_n`. -/
abbrev soLie (n : ℕ) : Type :=
  skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Associative-commutator Lie ring structure on `CliffordAlgebra (stdQuadForm n)`. -/
scoped instance instLieRingCliffordStd (n : ℕ) : LieRing (CliffordAlgebra (stdQuadForm n)) :=
  LieRing.ofAssociativeRing

/-- Associative-commutator `ℂ`-Lie algebra structure on `CliffordAlgebra (stdQuadForm n)`. -/
scoped instance instLieAlgebraCliffordStd (n : ℕ) : LieAlgebra ℂ (CliffordAlgebra (stdQuadForm n)) :=
  LieAlgebra.ofAssociativeAlgebra

private lemma stdQuadForm_apply {n : ℕ} (x : Fin n → ℂ) :
    stdQuadForm n x = ∑ i : Fin n, x i * x i := rfl

private lemma stdQuadForm_stdBasis {n : ℕ} (a : Fin n) :
    stdQuadForm n (stdBasis n a) = 1 := by
  simp [stdQuadForm_apply, stdBasis, Pi.single_apply]

private lemma stdQuadForm_polar_stdBasis {n : ℕ} (a b : Fin n) :
    QuadraticMap.polar (stdQuadForm n) (stdBasis n a) (stdBasis n b) =
      if a = b then (2 : ℂ) else 0 := by
  simp only [QuadraticMap.polar, stdQuadForm_apply, Pi.add_apply, stdBasis, Pi.single_apply]
  by_cases hab : a = b
  · subst hab
    have hterm :
        ∀ x : Fin n,
          ((if x = a then (1 : ℂ) else 0) + (if x = a then 1 else 0)) *
            ((if x = a then 1 else 0) + (if x = a then 1 else 0)) =
            if x = a then (4 : ℂ) else 0 := by
      intro x; by_cases hxa : x = a <;> simp [hxa]; norm_num
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  · have hterm :
        ∀ x : Fin n,
          ((if x = a then (1 : ℂ) else 0) + (if x = b then 1 else 0)) *
            ((if x = a then 1 else 0) + (if x = b then 1 else 0)) =
            (if x = a then (1 : ℂ) else 0) + (if x = b then 1 else 0) := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [hab]
      · by_cases hxb : x = b
        · subst hxb; simp [Ne.symm hab]
        · simp [hxa, hxb]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hab, ite_false]
    norm_num

private lemma cliffGen_sq {n : ℕ} (a : Fin n) :
    cliffGen a * cliffGen a = (1 : CliffordAlgebra (stdQuadForm n)) := by
  rw [cliffGen, CliffordAlgebra.ι_sq_scalar, stdQuadForm_stdBasis, map_one]

private lemma cliffGen_mul_add_swap {n : ℕ} (a b : Fin n) :
    cliffGen a * cliffGen b + cliffGen b * cliffGen a =
      algebraMap ℂ (CliffordAlgebra (stdQuadForm n)) (if a = b then 2 else 0) := by
  rw [cliffGen, cliffGen, CliffordAlgebra.ι_mul_ι_add_swap, stdQuadForm_polar_stdBasis]

private lemma cliffGen_anticomm {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    cliffGen a * cliffGen b = -(cliffGen b * cliffGen a) := by
  have h := cliffGen_mul_add_swap a b
  simp only [hab, ite_false, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma nat_tri_succ (k : ℕ) :
    k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
  cases k with
  | zero => rfl
  | succ j =>
    have h2 : 2 ∣ (j + 1) * j := (Nat.even_mul_pred_self (j + 1)).two_dvd
    obtain ⟨t, ht⟩ := h2
    have h1 : (j + 1 + 1) * (j + 1) = 2 * (j + 1 + t) := by
      have : (j + 1 + 1) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by ring
      omega
    rw [Nat.add_sub_cancel, ht, h1, Nat.mul_div_right _ (by decide),
      Nat.mul_div_right _ (by decide)]

private lemma cliffGen_mul_listProd_of_notMem {n : ℕ} (a : Fin n) :
    ∀ L : List (Fin n), a ∉ L →
      cliffGen a * (L.map cliffGen).prod =
        ((-1 : ℂ) ^ L.length) • ((L.map cliffGen).prod * cliffGen a)
  | [], _ => by simp
  | b :: rest, h => by
    have hab : a ≠ b := fun hEq => h (hEq ▸ List.mem_cons_self)
    have hrest : a ∉ rest := fun hMem => h (List.mem_cons_of_mem b hMem)
    have ih := cliffGen_mul_listProd_of_notMem a rest hrest
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc
      cliffGen a * (cliffGen b * (rest.map cliffGen).prod)
          = (cliffGen a * cliffGen b) * (rest.map cliffGen).prod := by rw [mul_assoc]
      _ = (-(cliffGen b * cliffGen a)) * (rest.map cliffGen).prod := by rw [cliffGen_anticomm hab]
      _ = -(cliffGen b * (cliffGen a * (rest.map cliffGen).prod)) := by rw [neg_mul, mul_assoc]
      _ = -(cliffGen b * (((-1 : ℂ) ^ rest.length) • ((rest.map cliffGen).prod * cliffGen a))) := by
        rw [ih]
      _ = ((-1 : ℂ) ^ rest.length * (-1 : ℂ)) •
            (cliffGen b * (rest.map cliffGen).prod * cliffGen a) := by
        rw [mul_smul_comm, ← neg_smul, neg_eq_neg_one_mul, mul_comm (-1 : ℂ), mul_assoc]

private lemma listProd_mul_self_of_nodup {n : ℕ} :
    ∀ L : List (Fin n), L.Nodup →
      (L.map cliffGen).prod * (L.map cliffGen).prod =
        ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • (1 : CliffordAlgebra (stdQuadForm n))
  | [], _ => by simp
  | a :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    have hcomm := cliffGen_mul_listProd_of_notMem a rest hnd.1
    have ih := listProd_mul_self_of_nodup rest hnd.2
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    calc
      (cliffGen a * (rest.map cliffGen).prod) * (cliffGen a * (rest.map cliffGen).prod)
          = cliffGen a * ((rest.map cliffGen).prod * cliffGen a) * (rest.map cliffGen).prod := by
            simp only [mul_assoc]
      _ = cliffGen a * (((-1 : ℂ) ^ rest.length) • (cliffGen a * (rest.map cliffGen).prod)) *
            (rest.map cliffGen).prod := by
            have hinv :
                (rest.map cliffGen).prod * cliffGen a =
                  ((-1 : ℂ) ^ rest.length) • (cliffGen a * (rest.map cliffGen).prod) := by
              rw [hcomm, smul_smul, ← pow_add, ← two_mul, pow_mul]
              norm_num
            rw [hinv]
      _ = ((-1 : ℂ) ^ rest.length) •
            ((cliffGen a * cliffGen a) * ((rest.map cliffGen).prod * (rest.map cliffGen).prod)) := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = ((-1 : ℂ) ^ rest.length) •
            (((-1 : ℂ) ^ (rest.length * (rest.length - 1) / 2)) • (1 : CliffordAlgebra (stdQuadForm n))) := by
            rw [cliffGen_sq, one_mul, ih]
      _ = ((-1 : ℂ) ^ ((rest.length + 1) * rest.length / 2)) • 1 := by
            rw [smul_smul, ← pow_add, nat_tri_succ]

private lemma listProd_reverse_of_nodup {n : ℕ} :
    ∀ L : List (Fin n), L.Nodup →
      (L.reverse.map cliffGen).prod =
        ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • (L.map cliffGen).prod
  | [], _ => by simp
  | a :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    have hnotMemRev : a ∉ rest.reverse := by simpa using hnd.1
    have hcomm := cliffGen_mul_listProd_of_notMem a rest.reverse hnotMemRev
    have ih := listProd_reverse_of_nodup rest hnd.2
    have hinv :
        (rest.reverse.map cliffGen).prod * cliffGen a =
          ((-1 : ℂ) ^ rest.length) • (cliffGen a * (rest.reverse.map cliffGen).prod) := by
      rw [hcomm, List.length_reverse, smul_smul, ← pow_add, ← two_mul, pow_mul]
      norm_num
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.length_cons, Nat.add_sub_cancel]
    rw [hinv, ih, mul_smul_comm, smul_smul, ← pow_add, nat_tri_succ]

private lemma neg_one_pow_two_mul_tri (m : ℕ) :
    ((-1 : ℂ) ^ ((2 * m) * (2 * m - 1) / 2)) = (-1 : ℂ) ^ m := by
  have hdiv : (2 * m) * (2 * m - 1) / 2 = m * (2 * m - 1) := by
    rw [mul_assoc, Nat.mul_div_right _ (by decide)]
  rw [hdiv]
  cases m with
  | zero => simp
  | succ k =>
    have hodd : (k + 1) * (2 * (k + 1) - 1) = (k + 1) + 2 * (k * (k + 1)) := by
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]; ring
    rw [hodd, pow_add, pow_mul]
    norm_num

private lemma volProd_sq (m : ℕ) :
    volProd m * volProd m = ((-1 : ℂ) ^ m) • (1 : CliffordAlgebra (stdQuadForm (2 * m))) := by
  rw [volProd, listProd_mul_self_of_nodup (List.finRange (2 * m)) (List.nodup_finRange _)]
  rw [List.length_finRange, neg_one_pow_two_mul_tri]

private lemma chirality_sq (m : ℕ) :
    chirality m * chirality m = (1 : CliffordAlgebra (stdQuadForm (2 * m))) := by
  rw [chirality, smul_mul_smul_comm, volProd_sq, smul_smul]
  have hI : (Complex.I ^ m * Complex.I ^ m) * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, ← mul_pow, Complex.I_mul_I]
    norm_num
  rw [hI, one_smul]

private lemma reverse_volProd (m : ℕ) :
    CliffordAlgebra.reverse (volProd m) = ((-1 : ℂ) ^ m) • volProd m := by
  have hmap :
      volProd m = (((List.finRange (2 * m)).map (stdBasis (2 * m))).map
        (CliffordAlgebra.ι (stdQuadForm (2 * m)))).prod := by
    rw [volProd, List.map_map]; rfl
  rw [hmap, CliffordAlgebra.reverse_prod_map_ι, ← List.map_reverse, ← List.map_reverse,
    List.map_map]
  have hrev :
      (((List.finRange (2 * m)).reverse.map
        (CliffordAlgebra.ι (stdQuadForm (2 * m)) ∘ stdBasis (2 * m)))).prod =
      ((List.finRange (2 * m)).reverse.map cliffGen).prod := rfl
  rw [hrev, listProd_reverse_of_nodup _ (List.nodup_finRange _), List.length_finRange,
    neg_one_pow_two_mul_tri, ← hmap]
  rfl

private lemma reverse_chirality (m : ℕ) :
    CliffordAlgebra.reverse (chirality m) = ((-1 : ℂ) ^ m) • chirality m := by
  rw [chirality, map_smul, reverse_volProd, smul_comm]

private lemma cliffGen_anticomm_volProd (m : ℕ) (a : Fin (2 * m)) :
    cliffGen a * volProd m = -(volProd m * cliffGen a) := by
  have hmem : a ∈ List.finRange (2 * m) := List.mem_finRange a
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hmem
  have hnd : (L₁ ++ a :: L₂).Nodup := hsplit ▸ List.nodup_finRange (2 * m)
  have hnot₁ : a ∉ L₁ := by
    rw [List.nodup_append] at hnd
    intro ha
    exact hnd.2.2 a ha a List.mem_cons_self rfl
  have hnot₂ : a ∉ L₂ := by
    rw [List.nodup_append, List.nodup_cons] at hnd
    exact hnd.2.1.1
  have hlen : L₁.length + L₂.length + 1 = 2 * m := by
    have := congr_arg List.length hsplit
    simp only [List.length_finRange, List.length_append, List.length_cons] at this
    omega
  have hc₁ := cliffGen_mul_listProd_of_notMem a L₁ hnot₁
  have hc₂ := cliffGen_mul_listProd_of_notMem a L₂ hnot₂
  have hsign : (-1 : ℂ) ^ L₁.length = -((-1 : ℂ) ^ L₂.length) := by
    have hmul : (-1 : ℂ) ^ L₁.length * (-1 : ℂ) ^ L₂.length = -1 := by
      rw [← pow_add]
      have hodd : L₁.length + L₂.length = 2 * (m - 1) + 1 := by omega
      rw [hodd, pow_add, pow_mul]
      norm_num
    have hsq : (-1 : ℂ) ^ L₂.length * (-1 : ℂ) ^ L₂.length = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (-1 : ℂ) ^ L₁.length = (-1 : ℂ) ^ L₁.length * ((-1 : ℂ) ^ L₂.length * (-1 : ℂ) ^ L₂.length) := by
        rw [hsq, mul_one]
      _ = ((-1 : ℂ) ^ L₁.length * (-1 : ℂ) ^ L₂.length) * (-1 : ℂ) ^ L₂.length := by ring
      _ = -((-1 : ℂ) ^ L₂.length) := by rw [hmul]; ring
  rw [volProd, hsplit]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  have hL :
      cliffGen a * ((L₁.map cliffGen).prod * (cliffGen a * (L₂.map cliffGen).prod)) =
        ((-1 : ℂ) ^ L₁.length) • ((L₁.map cliffGen).prod * (L₂.map cliffGen).prod) := by
    calc
      cliffGen a * ((L₁.map cliffGen).prod * (cliffGen a * (L₂.map cliffGen).prod))
          = (cliffGen a * (L₁.map cliffGen).prod) * (cliffGen a * (L₂.map cliffGen).prod) := by
            simp only [mul_assoc]
      _ = (((-1 : ℂ) ^ L₁.length) • ((L₁.map cliffGen).prod * cliffGen a)) *
            (cliffGen a * (L₂.map cliffGen).prod) := by rw [hc₁]
      _ = ((-1 : ℂ) ^ L₁.length) •
            ((L₁.map cliffGen).prod * ((cliffGen a * cliffGen a) * (L₂.map cliffGen).prod)) := by
            simp only [smul_mul_assoc, mul_assoc]
      _ = ((-1 : ℂ) ^ L₁.length) • ((L₁.map cliffGen).prod * (L₂.map cliffGen).prod) := by
            rw [cliffGen_sq, one_mul]
  have hR :
      (L₁.map cliffGen).prod * (cliffGen a * (L₂.map cliffGen).prod) * cliffGen a =
        ((-1 : ℂ) ^ L₂.length) • ((L₁.map cliffGen).prod * (L₂.map cliffGen).prod) := by
    have hinv₂ :
        (L₂.map cliffGen).prod * cliffGen a =
          ((-1 : ℂ) ^ L₂.length) • (cliffGen a * (L₂.map cliffGen).prod) := by
      rw [hc₂, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (L₁.map cliffGen).prod * (cliffGen a * (L₂.map cliffGen).prod) * cliffGen a
          = (L₁.map cliffGen).prod * (cliffGen a * ((L₂.map cliffGen).prod * cliffGen a)) := by
            simp only [mul_assoc]
      _ = (L₁.map cliffGen).prod *
            (cliffGen a * (((-1 : ℂ) ^ L₂.length) • (cliffGen a * (L₂.map cliffGen).prod))) := by
            rw [hinv₂]
      _ = ((-1 : ℂ) ^ L₂.length) •
            ((L₁.map cliffGen).prod * ((cliffGen a * cliffGen a) * (L₂.map cliffGen).prod)) := by
            simp only [mul_smul_comm, mul_assoc]
      _ = ((-1 : ℂ) ^ L₂.length) • ((L₁.map cliffGen).prod * (L₂.map cliffGen).prod) := by
            rw [cliffGen_sq, one_mul]
  rw [hL, hR, hsign, neg_smul]

private lemma cliffGen_anticomm_chirality (m : ℕ) (a : Fin (2 * m)) :
    cliffGen a * chirality m = -(chirality m * cliffGen a) := by
  rw [chirality, mul_smul_comm, smul_mul_assoc, cliffGen_anticomm_volProd, smul_neg]

private lemma vec_eq_sum_stdBasis {n : ℕ} (v : Fin n → ℂ) :
    v = ∑ a : Fin n, v a • stdBasis n a := by
  ext i
  simp [stdBasis, Pi.single_apply]

private lemma iota_anticomm_chirality (m : ℕ) (v : Fin (2 * m) → ℂ) :
    CliffordAlgebra.ι (stdQuadForm (2 * m)) v * chirality m =
      -(chirality m * CliffordAlgebra.ι (stdQuadForm (2 * m)) v) := by
  conv_lhs => rw [vec_eq_sum_stdBasis v]
  conv_rhs => rw [vec_eq_sum_stdBasis v]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  change v a • (cliffGen a * chirality m) = -(v a • (chirality m * cliffGen a))
  rw [cliffGen_anticomm_chirality, smul_neg]

private lemma even_comm_chirality (m : ℕ) (x : CliffordAlgebra (stdQuadForm (2 * m)))
    (hx : x ∈ CliffordAlgebra.even (stdQuadForm (2 * m))) :
    x * chirality m = chirality m * x := by
  change x ∈ CliffordAlgebra.evenOdd (stdQuadForm (2 * m)) 0 at hx
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [Algebra.commutes]
  | add x y _ _ ihx ihy =>
    rw [add_mul, mul_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    calc
      (CliffordAlgebra.ι (stdQuadForm (2 * m)) m₁ * CliffordAlgebra.ι (stdQuadForm (2 * m)) m₂ * x) *
          chirality m
          = CliffordAlgebra.ι (stdQuadForm (2 * m)) m₁ *
              (CliffordAlgebra.ι (stdQuadForm (2 * m)) m₂ * (x * chirality m)) := by
            simp only [mul_assoc]
      _ = CliffordAlgebra.ι (stdQuadForm (2 * m)) m₁ *
            ((CliffordAlgebra.ι (stdQuadForm (2 * m)) m₂ * chirality m) * x) := by
            rw [ih]; simp only [mul_assoc]
      _ = CliffordAlgebra.ι (stdQuadForm (2 * m)) m₁ *
            (-(chirality m * CliffordAlgebra.ι (stdQuadForm (2 * m)) m₂) * x) := by
            rw [iota_anticomm_chirality]
      _ = -((CliffordAlgebra.ι (stdQuadForm (2 * m)) m₁ * chirality m) *
            (CliffordAlgebra.ι (stdQuadForm (2 * m)) m₂ * x)) := by
            simp only [neg_mul, mul_neg, mul_assoc]
      _ = -((-(chirality m * CliffordAlgebra.ι (stdQuadForm (2 * m)) m₁)) *
            (CliffordAlgebra.ι (stdQuadForm (2 * m)) m₂ * x)) := by
            rw [iota_anticomm_chirality]
      _ = chirality m *
            (CliffordAlgebra.ι (stdQuadForm (2 * m)) m₁ *
              CliffordAlgebra.ι (stdQuadForm (2 * m)) m₂ * x) := by
            simp only [neg_mul, neg_neg, mul_assoc]

private lemma listProd_mem_even_of_even_length {n : ℕ} :
    ∀ (k : ℕ) (L : List (Fin n)), L.length = 2 * k →
      (L.map cliffGen).prod ∈ CliffordAlgebra.evenOdd (stdQuadForm n) 0
  | 0, [], _ => by
      simp only [List.map_nil, List.prod_nil]
      exact SetLike.one_mem_graded _
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, [_], h => by simp at h; omega
  | k + 1, a :: b :: rest, h => by
      have hlen : rest.length = 2 * k := by simp at h; omega
      simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      exact zero_add (0 : ZMod 2) ▸
        SetLike.mul_mem_graded
          (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (stdQuadForm n) (stdBasis n a) (stdBasis n b))
          (listProd_mem_even_of_even_length k rest hlen)

private lemma volProd_mem_even (m : ℕ) :
    volProd m ∈ CliffordAlgebra.even (stdQuadForm (2 * m)) :=
  listProd_mem_even_of_even_length m (List.finRange (2 * m)) (List.length_finRange)

private lemma chirality_mem_even (m : ℕ) :
    chirality m ∈ CliffordAlgebra.even (stdQuadForm (2 * m)) :=
  Subalgebra.smul_mem _ (volProd_mem_even m) _

private lemma bivector_self {n : ℕ} (a : Fin n) :
    bivector a a = 0 := by
  simp [bivector]

private lemma bivector_swap {n : ℕ} (a b : Fin n) :
    bivector b a = -bivector a b := by
  rw [bivector, bivector, ← smul_neg, neg_sub]

private lemma bivector_of_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    bivector a b = ((1 : ℂ) / 2) • (cliffGen a * cliffGen b) := by
  rw [bivector, cliffGen_anticomm (Ne.symm hab), sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

private lemma bivector_mem_even {n : ℕ} (a b : Fin n) :
    bivector a b ∈ CliffordAlgebra.even (stdQuadForm n) := by
  refine Subalgebra.smul_mem _ ?_ _
  exact Subalgebra.sub_mem _
    (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _)
    (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _)

private lemma reverse_bivector {n : ℕ} (a b : Fin n) :
    CliffordAlgebra.reverse (bivector a b) = -bivector a b := by
  rw [bivector, map_smul, map_sub, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul,
    cliffGen, cliffGen, CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι, ← smul_neg, neg_sub]

private lemma bivector_comm_cliffGen {n : ℕ} (a b c : Fin n) :
    bivector a b * cliffGen c - cliffGen c * bivector a b =
      (if b = c then cliffGen a else 0) - (if a = c then cliffGen b else 0) := by
  by_cases hab : a = b
  · subst hab
    simp [bivector_self]
  · rw [bivector_of_ne hab]
    by_cases hbc : b = c
    · subst hbc
      have hca : b ≠ a := Ne.symm hab
      simp only [ite_true, hab, ite_false, sub_zero, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      calc
        ((1 : ℂ) / 2) • (cliffGen a * cliffGen b * cliffGen b - cliffGen b * (cliffGen a * cliffGen b))
            = ((1 : ℂ) / 2) • (cliffGen a * (cliffGen b * cliffGen b) -
                (cliffGen b * cliffGen a) * cliffGen b) := by simp only [mul_assoc]
        _ = ((1 : ℂ) / 2) • (cliffGen a * 1 - (-(cliffGen a * cliffGen b)) * cliffGen b) := by
            rw [cliffGen_sq, cliffGen_anticomm hca]
        _ = ((1 : ℂ) / 2) • (cliffGen a + cliffGen a * (cliffGen b * cliffGen b)) := by
            rw [mul_one, neg_mul, sub_neg_eq_add, mul_assoc]
        _ = ((1 : ℂ) / 2) • (cliffGen a + cliffGen a) := by rw [cliffGen_sq, mul_one]
        _ = cliffGen a := by rw [← two_smul ℂ, smul_smul]; norm_num
    · by_cases hac : a = c
      · subst hac
        simp only [hbc, ite_false, ite_true, zero_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub]
        calc
          ((1 : ℂ) / 2) • (cliffGen a * cliffGen b * cliffGen a - cliffGen a * (cliffGen a * cliffGen b))
              = ((1 : ℂ) / 2) • (cliffGen a * (cliffGen b * cliffGen a) -
                  (cliffGen a * cliffGen a) * cliffGen b) := by simp only [mul_assoc]
          _ = ((1 : ℂ) / 2) • (cliffGen a * (-(cliffGen a * cliffGen b)) - 1 * cliffGen b) := by
              rw [cliffGen_anticomm (Ne.symm hab), cliffGen_sq]
          _ = ((1 : ℂ) / 2) • (-((cliffGen a * cliffGen a) * cliffGen b) - cliffGen b) := by
              rw [mul_neg, one_mul, mul_assoc]
          _ = ((1 : ℂ) / 2) • (-(cliffGen b + cliffGen b)) := by
              rw [cliffGen_sq, one_mul]; abel_nf
          _ = -cliffGen b := by rw [smul_neg, ← two_smul ℂ, smul_smul]; norm_num
      · simp only [hbc, hac, ite_false, sub_zero, smul_mul_assoc, mul_smul_comm, ← smul_sub]
        have hcomm : cliffGen a * cliffGen b * cliffGen c = cliffGen c * (cliffGen a * cliffGen b) := by
          calc
            cliffGen a * cliffGen b * cliffGen c
                = cliffGen a * (cliffGen b * cliffGen c) := by rw [mul_assoc]
            _ = cliffGen a * (-(cliffGen c * cliffGen b)) := by rw [cliffGen_anticomm hbc]
            _ = -(cliffGen a * cliffGen c) * cliffGen b := by rw [mul_neg, ← mul_assoc, neg_mul]
            _ = -(-(cliffGen c * cliffGen a)) * cliffGen b := by rw [cliffGen_anticomm hac]
            _ = cliffGen c * (cliffGen a * cliffGen b) := by rw [neg_neg, mul_assoc]
        rw [hcomm, sub_self, smul_zero]

private lemma bivector_bracket {n : ℕ} (a b c d : Fin n) :
    bivector a b * bivector c d - bivector c d * bivector a b =
      (if b = c then bivector a d else 0) -
      (if a = c then bivector b d else 0) -
      (if b = d then bivector a c else 0) +
      (if a = d then bivector b c else 0) := by
  have hderiv : ∀ x y z : CliffordAlgebra (stdQuadForm n),
      x * (y * z) - (y * z) * x = (x * y - y * x) * z + y * (x * z - z * x) := by
    intro x y z; noncomm_ring
  by_cases hcd : c = d
  · subst hcd
    simp only [bivector_self, mul_zero, zero_mul, sub_self]
    by_cases hbc : b = c <;> by_cases hac : a = c <;> simp [hbc, hac, bivector_self]
  · rw [bivector_of_ne hcd, mul_smul_comm, smul_mul_assoc, ← smul_sub, hderiv,
      bivector_comm_cliffGen a b c, bivector_comm_cliffGen a b d]
    have hsplit :
        ((if b = c then cliffGen a else 0) - (if a = c then cliffGen b else 0)) * cliffGen d +
          cliffGen c * ((if b = d then cliffGen a else 0) - (if a = d then cliffGen b else 0)) =
        (if b = c then cliffGen a * cliffGen d else 0) -
        (if a = c then cliffGen b * cliffGen d else 0) +
        (if b = d then cliffGen c * cliffGen a else 0) -
        (if a = d then cliffGen c * cliffGen b else 0) := by
      rw [sub_mul, mul_sub]
      by_cases h1 : b = c <;> by_cases h2 : a = c <;>
        by_cases h3 : b = d <;> by_cases h4 : a = d <;> simp [h1, h2, h3, h4] <;> abel
    rw [hsplit]
    have hstep : ∀ p q : Fin n,
        ((1 : ℂ) / 2) • (cliffGen p * cliffGen q) =
          bivector p q + (if p = q then ((1 : ℂ) / 2) • (1 : CliffordAlgebra (stdQuadForm n)) else 0) := by
      intro p q
      by_cases hpq : p = q
      · subst hpq
        simp [bivector_self, cliffGen_sq]
      · simp only [hpq, ite_false, add_zero, bivector_of_ne hpq]
    rw [smul_sub, smul_add, smul_sub]
    have hite : ∀ (P : Prop) [Decidable P] (u : CliffordAlgebra (stdQuadForm n)),
        ((1 : ℂ) / 2) • (if P then u else 0) = if P then ((1 : ℂ) / 2) • u else 0 := by
      intro P _ u; split_ifs <;> simp
    simp only [hite, hstep]
    by_cases h1 : b = c <;> by_cases h2 : a = c <;>
      by_cases h3 : b = d <;> by_cases h4 : a = d
    all_goals
      try subst h1
      try subst h2
      try subst h3
      try subst h4
    all_goals
      first
      | exact (hcd rfl).elim
      | (try simp only [*, bivector_self, ite_true, ite_false, Ne.symm hcd,
          add_zero, zero_add, sub_zero, zero_sub, sub_self]
         try (split_ifs <;> simp_all)
         try rw [bivector_swap c a]
         try rw [bivector_swap c b]
         try abel_nf)

/-- Matrix-level bivector embedding `M ↦ (1/2) ∑_{a,b} M_{ab} B_{ab}`. -/
def matToBivector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : CliffordAlgebra (stdQuadForm n) :=
  ((1 : ℂ) / 2) • ∑ a : Fin n, ∑ b : Fin n, M a b • bivector a b

private lemma sum2_mul_sum2 {n : ℕ} (f g : Fin n → Fin n → CliffordAlgebra (stdQuadForm n)) :
    (∑ a : Fin n, ∑ b : Fin n, f a b) * (∑ c : Fin n, ∑ d : Fin n, g c d) =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f a b * g c d := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]

private lemma matToBivector_bracket {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ)
    (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    matToBivector (M * N - N * M) =
      matToBivector M * matToBivector N - matToBivector N * matToBivector M := by
  have hM_skew : ∀ i j : Fin n, M j i = -M i j := fun i j => by
    have := congr_fun (congr_fun hM i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have hN_skew : ∀ i j : Fin n, N j i = -N i j := fun i j => by
    have := congr_fun (congr_fun hN i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have h1 :
      (∑ a : Fin n, ∑ b : Fin n, M a b • bivector a b) *
        (∑ c : Fin n, ∑ d : Fin n, N c d • bivector c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (bivector a b * bivector c d) := by
    rw [sum2_mul_sum2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
        smul_mul_smul_comm _ _ _ _
  have h2 :
      (∑ c : Fin n, ∑ d : Fin n, N c d • bivector c d) *
        (∑ a : Fin n, ∑ b : Fin n, M a b • bivector a b) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (bivector c d * bivector a b) := by
    rw [sum2_mul_sum2]
    have h2' :
        (∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (N c d • bivector c d) * (M a b • bivector a b)) =
        ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (M a b * N c d) • (bivector c d * bivector a b) := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [smul_mul_smul_comm, mul_comm]
    rw [h2']
    calc
      ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (M a b * N c d) • (bivector c d * bivector a b)
          = ∑ c : Fin n, ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n,
              (M a b * N c d) • (bivector c d * bivector a b) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ b : Fin n,
            (M a b * N c d) • (bivector c d * bivector a b) := Finset.sum_comm
      _ = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
            (M a b * N c d) • (bivector c d * bivector a b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            (M a b * N c d) • (bivector c d * bivector a b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hRHS :
      matToBivector M * matToBivector N - matToBivector N * matToBivector M =
      ((1 : ℂ) / 4) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (bivector a b * bivector c d - bivector c d * bivector a b) := by
    unfold matToBivector
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
    have hq : (1 : ℂ) / 2 * ((1 : ℂ) / 2) = 1 / 4 := by norm_num
    rw [hq, h1, h2]
    congr 1
    simp only [← Finset.sum_sub_distrib, ← smul_sub]
  rw [hRHS]
  have hMN_sum :
      (∑ a : Fin n, ∑ b : Fin n, (M * N) a b • bivector a b) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, (M a k * N k b) • bivector a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
  have hexpand :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (bivector a b * bivector c d - bivector c d * bivector a b)) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (if b = c then bivector a d else 0)) -
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (if a = c then bivector b d else 0)) -
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (if b = d then bivector a c else 0)) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (if a = d then bivector b c else 0)) := by
    have hinner : ∀ a b c d : Fin n,
        (M a b * N c d) • (bivector a b * bivector c d - bivector c d * bivector a b) =
        (M a b * N c d) • (if b = c then bivector a d else 0) -
        (M a b * N c d) • (if a = c then bivector b d else 0) -
        (M a b * N c d) • (if b = d then bivector a c else 0) +
        (M a b * N c d) • (if a = d then bivector b c else 0) := by
      intro a b c d
      rw [bivector_bracket, smul_add, smul_sub, smul_sub]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexpand]
  have ht1 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (if b = c then bivector a d else 0)) =
      ∑ a : Fin n, ∑ d : Fin n, (M * N) a d • bivector a d := by
    have hinner : ∀ a b : Fin n,
        (∑ c : Fin n, ∑ d : Fin n, (M a b * N c d) • (if b = c then bivector a d else 0)) =
        ∑ d : Fin n, (M a b * N b d) • bivector a d := by
      intro a b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [smul_ite]
    simp_rw [hinner]
    rw [hMN_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have ht2 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (if a = c then bivector b d else 0)) =
      -(∑ b : Fin n, ∑ d : Fin n, (M * N) b d • bivector b d) := by
    have hinner : ∀ a b : Fin n,
        (∑ c : Fin n, ∑ d : Fin n, (M a b * N c d) • (if a = c then bivector b d else 0)) =
        ∑ d : Fin n, (M a b * N a d) • bivector b d := by
      intro a b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [smul_ite]
    simp_rw [hinner]
    rw [hMN_sum, ← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hM_skew b a, neg_mul, neg_smul]
  have ht3 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (if b = d then bivector a c else 0)) =
      -(∑ a : Fin n, ∑ c : Fin n, (M * N) a c • bivector a c) := by
    have hinner : ∀ a b c : Fin n,
        (∑ d : Fin n, (M a b * N c d) • (if b = d then bivector a c else 0)) =
        (M a b * N c b) • bivector a c := by
      intro a b c; simp [smul_ite]
    simp_rw [hinner]
    rw [hMN_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hN_skew b c, mul_neg, neg_smul]
  have ht4 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (M a b * N c d) • (if a = d then bivector b c else 0)) =
      ∑ b : Fin n, ∑ c : Fin n, (M * N) b c • bivector b c := by
    have hinner : ∀ a b c : Fin n,
        (∑ d : Fin n, (M a b * N c d) • (if a = d then bivector b c else 0)) =
        (M a b * N c a) • bivector b c := by
      intro a b c; simp [smul_ite]
    simp_rw [hinner]
    rw [hMN_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hM_skew b a, hN_skew a c, neg_mul_neg]
  rw [ht1, ht2, ht3, ht4]
  have hNM :
      (∑ a : Fin n, ∑ b : Fin n, (N * M) a b • bivector a b) =
      -(∑ a : Fin n, ∑ b : Fin n, (M * N) a b • bivector a b) := by
    have hNM_entry : ∀ a b : Fin n, (N * M) a b = (M * N) b a := by
      intro a b
      have htr : (M * N)ᵀ = N * M := by
        rw [Matrix.transpose_mul, hM, hN, neg_mul_neg]
      simpa [Matrix.transpose_apply] using (congr_fun (congr_fun htr a) b).symm
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hNM_entry a b, bivector_swap a b, smul_neg, neg_neg]
  have hLHS :
      matToBivector (M * N - N * M) =
      ∑ a : Fin n, ∑ b : Fin n, (M * N) a b • bivector a b := by
    unfold matToBivector
    have hsub :
        (∑ a : Fin n, ∑ b : Fin n, (M * N - N * M) a b • bivector a b) =
        (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n, (M * N) a b • bivector a b := by
      simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, hNM, sub_neg_eq_add, two_smul]
    rw [hsub, smul_smul]
    norm_num
  rw [hLHS]
  set S := ∑ a : Fin n, ∑ b : Fin n, (M * N) a b • bivector a b
  have h4 : S - -S - -S + S = (4 : ℂ) • S := by
    rw [sub_neg_eq_add, sub_neg_eq_add]
    have : (4 : ℂ) = 1 + 1 + 1 + 1 := by norm_num
    rw [this, add_smul, add_smul, add_smul, one_smul]
  rw [h4, smul_smul]
  norm_num

/-- Explicit Lie-algebra homomorphism `𝔰𝔬(n, ℂ) →ₗ⁅ℂ⁆ Cl(n, ℂ)` sending `A ↦ (1/2) ∑_{a,b} A_{ab} B_{ab}`. -/
def spinLieEmbedding (n : ℕ) : soLie n →ₗ⁅ℂ⁆ CliffordAlgebra (stdQuadForm n) where
  toFun A := matToBivector A.val
  map_add' A B := by
    change matToBivector (A.val + B.val) = matToBivector A.val + matToBivector B.val
    unfold matToBivector
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c A := by
    change matToBivector (c • A.val) = c • matToBivector A.val
    unfold matToBivector
    rw [smul_comm]
    congr 1
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  map_lie' {A B} := by
    change matToBivector (A.val * B.val - B.val * A.val) =
      matToBivector A.val * matToBivector B.val - matToBivector B.val * matToBivector A.val
    have hA : A.valᵀ = -A.val := by
      have h := A.property
      simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
        Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] at h
      exact h
    have hB : B.valᵀ = -B.val := by
      have h := B.property
      simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
        Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] at h
      exact h
    exact matToBivector_bracket A.val B.val hA hB

private lemma spinLieEmbedding_mem_even {n : ℕ} (A : soLie n) :
    spinLieEmbedding n A ∈ CliffordAlgebra.even (stdQuadForm n) := by
  change matToBivector A.val ∈ CliffordAlgebra.even (stdQuadForm n)
  refine Subalgebra.smul_mem _ ?_ _
  refine Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ => ?_
  exact Subalgebra.smul_mem _ (bivector_mem_even a b) _

private lemma reverse_spinLieEmbedding {n : ℕ} (A : soLie n) :
    CliffordAlgebra.reverse (spinLieEmbedding n A) = -spinLieEmbedding n A := by
  change CliffordAlgebra.reverse (matToBivector A.val) = -matToBivector A.val
  unfold matToBivector
  simp only [map_smul, map_sum, reverse_bivector, smul_neg, Finset.sum_neg_distrib]

private lemma matToBivector_comm_cliffGen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : Mᵀ = -M)
    (c : Fin n) :
    matToBivector M * cliffGen c - cliffGen c * matToBivector M =
      CliffordAlgebra.ι (stdQuadForm n) (M.mulVec (stdBasis n c)) := by
  have hM_skew : ∀ i j : Fin n, M j i = -M i j := fun i j => by
    have := congr_fun (congr_fun hM i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have hL :
      matToBivector M * cliffGen c - cliffGen c * matToBivector M =
        ((1 : ℂ) / 2) • ∑ a : Fin n, ∑ b : Fin n,
          M a b • (bivector a b * cliffGen c - cliffGen c * bivector a b) := by
    unfold matToBivector
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, ← smul_sub]
  rw [hL]
  simp_rw [bivector_comm_cliffGen, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
  have h1 : (∑ a : Fin n, ∑ b : Fin n, if b = c then M a b • cliffGen a else 0) =
      ∑ a : Fin n, M a c • cliffGen a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have h2 : (∑ a : Fin n, ∑ b : Fin n, if a = c then M a b • cliffGen b else 0) =
      -(∑ b : Fin n, M b c • cliffGen b) := by
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin n, (∑ a : Fin n, if a = c then M a b • cliffGen b else 0) =
        M c b • cliffGen b := fun b => by simp
    simp_rw [hinner]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hM_skew b c, neg_smul]
  rw [h1, h2, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  have hhalf : ((1 : ℂ) / 2) * 2 = 1 := by norm_num
  rw [hhalf, one_smul]
  rw [vec_eq_sum_stdBasis (M.mulVec (stdBasis n c)), map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  have hmv : M.mulVec (stdBasis n c) a = M a c := by
    simp [Matrix.mulVec, dotProduct, stdBasis, Pi.single_apply]
  rw [hmv]; rfl

private lemma spinLieEmbedding_comm_cliffGen {n : ℕ} (A : soLie n) (c : Fin n) :
    spinLieEmbedding n A * cliffGen c - cliffGen c * spinLieEmbedding n A =
      CliffordAlgebra.ι (stdQuadForm n) (A.val.mulVec (stdBasis n c)) := by
  have hA : A.valᵀ = -A.val := by
    have h := A.property
    simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] at h
    exact h
  exact matToBivector_comm_cliffGen A.val hA c

private lemma spinLieEmbedding_comm_iota {n : ℕ} (A : soLie n) (v : Fin n → ℂ) :
    spinLieEmbedding n A * CliffordAlgebra.ι (stdQuadForm n) v -
      CliffordAlgebra.ι (stdQuadForm n) v * spinLieEmbedding n A =
      CliffordAlgebra.ι (stdQuadForm n) (A.val.mulVec v) := by
  conv_lhs => rw [vec_eq_sum_stdBasis v]
  conv_rhs => rw [vec_eq_sum_stdBasis v]
  simp only [map_sum, map_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  exact spinLieEmbedding_comm_cliffGen A c

/-- **Theorem 1 (`Cl(2m, ℂ)` Chirality Element and Intrinsic `Spin(2m)` Lie Embedding)**:
    For every even dimension `2 * m` (specializing cleanly to `Spin(10)` at `m = 5` and
    `Spin(8)` at `m = 4`), the chirality element `ω = i^m e_0 ⋯ e_{2m-1}` in Mathlib's
    `CliffordAlgebra (stdQuadForm (2 * m))` satisfies `ω^2 = 1`, anticommutes with every odd
    generator `e_a` and every vector `ι Q v`, commutes with the entire even subalgebra
    `CliffordAlgebra.even` (hence with every bivector and every element of `spinGroup`),
    and the bivectors `B_{ab} = (1/4)[e_a, e_b]` satisfy the exact `𝔰𝔬(2m)` Lie bracket and
    induce the Lie-algebra embedding `spinLieEmbedding : 𝔰𝔬(2m, ℂ) →ₗ⁅ℂ⁆ Cl(2m, ℂ)`
    acting as the infinitesimal vector representation `[φ(A), ι Q v] = ι Q (A.mulVec v)`. -/
theorem thm_clifford_even_chirality_and_spin10_lie_embedding :
    (∀ m : ℕ,
      chirality m * chirality m = 1 ∧
      chirality m ∈ CliffordAlgebra.even (stdQuadForm (2 * m)) ∧
      (∀ a : Fin (2 * m), cliffGen a * chirality m = -(chirality m * cliffGen a)) ∧
      (∀ v : Fin (2 * m) → ℂ,
        CliffordAlgebra.ι (stdQuadForm (2 * m)) v * chirality m =
          -(chirality m * CliffordAlgebra.ι (stdQuadForm (2 * m)) v)) ∧
      (∀ x ∈ CliffordAlgebra.even (stdQuadForm (2 * m)),
        x * chirality m = chirality m * x) ∧
      (∀ g ∈ spinGroup (stdQuadForm (2 * m)),
        g * chirality m = chirality m * g) ∧
      (∀ a b c d : Fin (2 * m),
        bivector a b * bivector c d - bivector c d * bivector a b =
          (if b = c then bivector a d else 0) -
          (if a = c then bivector b d else 0) -
          (if b = d then bivector a c else 0) +
          (if a = d then bivector b c else 0)) ∧
      (∀ A : soLie (2 * m),
        spinLieEmbedding (2 * m) A ∈ CliffordAlgebra.even (stdQuadForm (2 * m)) ∧
        spinLieEmbedding (2 * m) A * chirality m = chirality m * spinLieEmbedding (2 * m) A ∧
        (∀ v : Fin (2 * m) → ℂ,
          spinLieEmbedding (2 * m) A * CliffordAlgebra.ι (stdQuadForm (2 * m)) v -
            CliffordAlgebra.ι (stdQuadForm (2 * m)) v * spinLieEmbedding (2 * m) A =
            CliffordAlgebra.ι (stdQuadForm (2 * m)) (A.1.mulVec v)))) ∧
    (chirality 5 * chirality 5 = 1 ∧
      (∀ A : soLie 10,
        spinLieEmbedding 10 A * chirality 5 = chirality 5 * spinLieEmbedding 10 A) ∧
      chirality 4 * chirality 4 = 1 ∧
      (∀ A : soLie 8,
        spinLieEmbedding 8 A * chirality 4 = chirality 4 * spinLieEmbedding 8 A)) := by
  have hall : ∀ m : ℕ,
      chirality m * chirality m = 1 ∧
      chirality m ∈ CliffordAlgebra.even (stdQuadForm (2 * m)) ∧
      (∀ a : Fin (2 * m), cliffGen a * chirality m = -(chirality m * cliffGen a)) ∧
      (∀ v : Fin (2 * m) → ℂ,
        CliffordAlgebra.ι (stdQuadForm (2 * m)) v * chirality m =
          -(chirality m * CliffordAlgebra.ι (stdQuadForm (2 * m)) v)) ∧
      (∀ x ∈ CliffordAlgebra.even (stdQuadForm (2 * m)),
        x * chirality m = chirality m * x) ∧
      (∀ g ∈ spinGroup (stdQuadForm (2 * m)),
        g * chirality m = chirality m * g) ∧
      (∀ a b c d : Fin (2 * m),
        bivector a b * bivector c d - bivector c d * bivector a b =
          (if b = c then bivector a d else 0) -
          (if a = c then bivector b d else 0) -
          (if b = d then bivector a c else 0) +
          (if a = d then bivector b c else 0)) ∧
      (∀ A : soLie (2 * m),
        spinLieEmbedding (2 * m) A ∈ CliffordAlgebra.even (stdQuadForm (2 * m)) ∧
        spinLieEmbedding (2 * m) A * chirality m = chirality m * spinLieEmbedding (2 * m) A ∧
        (∀ v : Fin (2 * m) → ℂ,
          spinLieEmbedding (2 * m) A * CliffordAlgebra.ι (stdQuadForm (2 * m)) v -
            CliffordAlgebra.ι (stdQuadForm (2 * m)) v * spinLieEmbedding (2 * m) A =
            CliffordAlgebra.ι (stdQuadForm (2 * m)) (A.1.mulVec v))) := by
    intro m
    refine ⟨chirality_sq m, chirality_mem_even m, cliffGen_anticomm_chirality m,
      iota_anticomm_chirality m, even_comm_chirality m,
      fun g hg => even_comm_chirality m g (spinGroup.mem_even hg),
      bivector_bracket, fun A => ⟨spinLieEmbedding_mem_even A,
        even_comm_chirality m _ (spinLieEmbedding_mem_even A),
        spinLieEmbedding_comm_iota A⟩⟩
  refine ⟨hall, ?_⟩
  refine ⟨chirality_sq 5, fun A => (hall 5).2.2.2.2.2.2.2 A |>.2.1,
    chirality_sq 4, fun A => (hall 4).2.2.2.2.2.2.2 A |>.2.1⟩

/-! ## Section 2: Brauer-Weyl Spinor Representation, Charge Conjugation, and `Spin(10)` Cubic Anomaly Cancellation -/

/-- Spinor basis index space `Fin m → Bool` of cardinality `2^m` (`32 = 16_+ ⊕ 16_-` for `m = 5`). -/
abbrev SpinorIdx (m : ℕ) : Type := Fin m → Bool

/-- Jordan-Wigner sign prefix `∏_{j < k} (-1)^{σ_j}`. -/
def signPrefix {m : ℕ} (k : Fin m) (σ : SpinorIdx m) : ℂ :=
  ∏ j : Fin m, if j < k ∧ σ j = true then (-1 : ℂ) else 1

/-- Single-bit flip involution on `SpinorIdx m`. -/
def flipBit {m : ℕ} (k : Fin m) (σ : SpinorIdx m) : SpinorIdx m :=
  Function.update σ k (!(σ k))

/-- Odd-generator local phase `(-i)` if `σ_k = true`, `(+i)` if `σ_k = false`. -/
def oddPhase {m : ℕ} (k : Fin m) (σ : SpinorIdx m) : ℂ :=
  if σ k then -Complex.I else Complex.I

/-- Generalized permutation (monomial) matrix sending `|σ⟩ ↦ c σ • |flipBit k σ⟩`. -/
def monomialMat {m : ℕ} (k : Fin m) (c : SpinorIdx m → ℂ) :
    Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  Matrix.of fun τ σ => if τ = flipBit k σ then c σ else 0

/-- Even-indexed Brauer-Weyl gamma matrix `γ_{2k}` on `SpinorIdx m`. -/
def gammaPairEven {m : ℕ} (k : Fin m) : Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  monomialMat k (signPrefix k)

/-- Odd-indexed Brauer-Weyl gamma matrix `γ_{2k+1}` on `SpinorIdx m`. -/
def gammaPairOdd {m : ℕ} (k : Fin m) : Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  monomialMat k (fun σ => signPrefix k σ * oddPhase k σ)

/-- The `2 * m` Brauer-Weyl gamma matrices `γ_a` (`a : Fin (2 * m)`) generating `Cl(2m, ℂ)`. -/
def gammaMat {m : ℕ} (a : Fin (2 * m)) : Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  if a.val % 2 = 0 then
    gammaPairEven ⟨a.val / 2, by omega⟩
  else
    gammaPairOdd ⟨a.val / 2, by omega⟩

/-- Diagonal chirality eigenvalue `∏_k (-1)^{¬σ_k} ∈ {+1, -1}` of `spinRep m (chirality m)`. -/
def chiralitySign {m : ℕ} (σ : SpinorIdx m) : ℂ :=
  ∏ k : Fin m, if σ k then (1 : ℂ) else -1

private lemma flipBit_flipBit {m : ℕ} (k : Fin m) (σ : SpinorIdx m) :
    flipBit k (flipBit k σ) = σ := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp [flipBit]
  · simp [flipBit, hjk]

private lemma flipBit_eq_iff {m : ℕ} (k : Fin m) (τ σ : SpinorIdx m) :
    τ = flipBit k σ ↔ σ = flipBit k τ := by
  constructor <;> intro h <;> rw [h, flipBit_flipBit]

private lemma flipBit_comm {m : ℕ} {k₁ k₂ : Fin m} (h : k₁ ≠ k₂) (σ : SpinorIdx m) :
    flipBit k₁ (flipBit k₂ σ) = flipBit k₂ (flipBit k₁ σ) := by
  ext j
  by_cases h1 : j = k₁
  · subst h1; simp [flipBit, h]
  · by_cases h2 : j = k₂
    · subst h2; simp [flipBit, Ne.symm h]
    · simp [flipBit, h1, h2]

private lemma signPrefix_sq {m : ℕ} (k : Fin m) (σ : SpinorIdx m) :
    signPrefix k σ * signPrefix k σ = 1 := by
  rw [signPrefix, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> norm_num

private lemma signPrefix_flipBit_of_le {m : ℕ} {k₁ k₂ : Fin m} (h : k₁ ≤ k₂) (σ : SpinorIdx m) :
    signPrefix k₁ (flipBit k₂ σ) = signPrefix k₁ σ := by
  unfold signPrefix
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjk : j < k₁
  · have hne : j ≠ k₂ := ne_of_lt (lt_of_lt_of_le hjk h)
    simp [flipBit, hne]
  · simp [hjk]

private lemma signPrefix_flipBit_of_lt {m : ℕ} {k₁ k₂ : Fin m} (h : k₁ < k₂) (σ : SpinorIdx m) :
    signPrefix k₂ (flipBit k₁ σ) = -signPrefix k₂ σ := by
  unfold signPrefix
  have hmem : k₁ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ k₁
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hrest :
      (∏ j ∈ Finset.univ.erase k₁, if j < k₂ ∧ flipBit k₁ σ j = true then (-1 : ℂ) else 1) =
      ∏ j ∈ Finset.univ.erase k₁, if j < k₂ ∧ σ j = true then (-1 : ℂ) else 1 := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ k₁ := Finset.ne_of_mem_erase hj
    simp [flipBit, hne]
  rw [hrest, ← neg_mul]
  congr 1
  cases hσ : σ k₁ <;> simp [flipBit, h, hσ]

private lemma oddPhase_flipBit_self {m : ℕ} (k : Fin m) (σ : SpinorIdx m) :
    oddPhase k (flipBit k σ) = -oddPhase k σ := by
  cases hσ : σ k <;> simp [oddPhase, flipBit, hσ]

private lemma oddPhase_flipBit_ne {m : ℕ} {k₁ k₂ : Fin m} (h : k₁ ≠ k₂) (σ : SpinorIdx m) :
    oddPhase k₁ (flipBit k₂ σ) = oddPhase k₁ σ := by
  simp [oddPhase, flipBit, h]

private lemma oddPhase_mul_neg_self {m : ℕ} (k : Fin m) (σ : SpinorIdx m) :
    oddPhase k σ * (-oddPhase k σ) = 1 := by
  cases hσ : σ k <;> simp [oddPhase, hσ]

private lemma monomial_mul_monomial {m : ℕ} (k₁ k₂ : Fin m) (c₁ c₂ : SpinorIdx m → ℂ) :
    monomialMat k₁ c₁ * monomialMat k₂ c₂ =
    Matrix.of fun τ σ => if τ = flipBit k₁ (flipBit k₂ σ) then c₁ (flipBit k₂ σ) * c₂ σ else 0 := by
  ext τ σ
  rw [Matrix.mul_apply]
  simp only [monomialMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipBit k₂ σ)]
  · simp only [ite_true]; split_ifs <;> simp
  · intro μ _ hμ
    simp [hμ]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma gammaPairEven_sq {m : ℕ} (k : Fin m) :
    gammaPairEven k * gammaPairEven k = 1 := by
  unfold gammaPairEven
  rw [monomial_mul_monomial]
  ext τ σ
  simp only [Matrix.of_apply, flipBit_flipBit, signPrefix_flipBit_of_le (le_refl k),
    signPrefix_sq, Matrix.one_apply]

private lemma gammaPairOdd_sq {m : ℕ} (k : Fin m) :
    gammaPairOdd k * gammaPairOdd k = 1 := by
  unfold gammaPairOdd
  rw [monomial_mul_monomial]
  ext τ σ
  simp only [Matrix.of_apply, flipBit_flipBit, signPrefix_flipBit_of_le (le_refl k),
    oddPhase_flipBit_self, Matrix.one_apply]
  split_ifs with h
  · calc
      signPrefix k σ * -oddPhase k σ * (signPrefix k σ * oddPhase k σ)
          = (signPrefix k σ * signPrefix k σ) * (oddPhase k σ * (-oddPhase k σ)) := by ring
      _ = 1 := by rw [signPrefix_sq, oddPhase_mul_neg_self, mul_one]
  · rfl

private lemma gammaPairEven_mul_gammaPairOdd {m : ℕ} (k : Fin m) :
    gammaPairEven k * gammaPairOdd k = Matrix.diagonal (oddPhase k) := by
  unfold gammaPairEven gammaPairOdd
  rw [monomial_mul_monomial]
  ext τ σ
  simp only [Matrix.of_apply, flipBit_flipBit, signPrefix_flipBit_of_le (le_refl k),
    Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    calc
      signPrefix k τ * (signPrefix k τ * oddPhase k τ)
          = (signPrefix k τ * signPrefix k τ) * oddPhase k τ := by ring
      _ = oddPhase k τ := by rw [signPrefix_sq, one_mul]
  · rfl

private lemma gammaPairOdd_mul_gammaPairEven {m : ℕ} (k : Fin m) :
    gammaPairOdd k * gammaPairEven k = -Matrix.diagonal (oddPhase k) := by
  unfold gammaPairEven gammaPairOdd
  rw [monomial_mul_monomial]
  ext τ σ
  simp only [Matrix.of_apply, flipBit_flipBit, signPrefix_flipBit_of_le (le_refl k),
    oddPhase_flipBit_self, Matrix.neg_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    calc
      signPrefix k τ * -oddPhase k τ * signPrefix k τ
          = -((signPrefix k τ * signPrefix k τ) * oddPhase k τ) := by ring
      _ = -oddPhase k τ := by rw [signPrefix_sq, one_mul]
  · simp

private lemma gammaPair_anticomm_lt {m : ℕ} {k₁ k₂ : Fin m} (hlt : k₁ < k₂)
    (b₁ b₂ : Bool) :
    (if b₁ then gammaPairEven k₁ else gammaPairOdd k₁) *
      (if b₂ then gammaPairEven k₂ else gammaPairOdd k₂) =
    -((if b₂ then gammaPairEven k₂ else gammaPairOdd k₂) *
      (if b₁ then gammaPairEven k₁ else gammaPairOdd k₁)) := by
  have hne : k₁ ≠ k₂ := ne_of_lt hlt
  have hle : k₁ ≤ k₂ := le_of_lt hlt
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · unfold gammaPairOdd
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.of_apply, Matrix.neg_apply, flipBit_comm hne, signPrefix_flipBit_of_le hle,
      signPrefix_flipBit_of_lt hlt, oddPhase_flipBit_ne hne, oddPhase_flipBit_ne (Ne.symm hne)]
    split_ifs <;> ring
  · unfold gammaPairOdd gammaPairEven
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.of_apply, Matrix.neg_apply, flipBit_comm hne, signPrefix_flipBit_of_le hle,
      signPrefix_flipBit_of_lt hlt, oddPhase_flipBit_ne hne]
    split_ifs <;> ring
  · unfold gammaPairOdd gammaPairEven
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.of_apply, Matrix.neg_apply, flipBit_comm hne, signPrefix_flipBit_of_le hle,
      signPrefix_flipBit_of_lt hlt, oddPhase_flipBit_ne (Ne.symm hne)]
    split_ifs <;> ring
  · unfold gammaPairEven
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.of_apply, Matrix.neg_apply, flipBit_comm hne, signPrefix_flipBit_of_le hle,
      signPrefix_flipBit_of_lt hlt]
    split_ifs <;> ring

private lemma gammaMat_sq {m : ℕ} (a : Fin (2 * m)) :
    gammaMat a * gammaMat a = 1 := by
  unfold gammaMat
  split_ifs
  · exact gammaPairEven_sq _
  · exact gammaPairOdd_sq _

private lemma gammaMat_anticomm {m : ℕ} {a b : Fin (2 * m)} (hab : a ≠ b) :
    gammaMat a * gammaMat b = -(gammaMat b * gammaMat a) := by
  let ka : Fin m := ⟨a.val / 2, by omega⟩
  let kb : Fin m := ⟨b.val / 2, by omega⟩
  have ha_eq : gammaMat a = if decide (a.val % 2 = 0) then gammaPairEven ka else gammaPairOdd ka := by
    unfold gammaMat; simp [ka]
  have hb_eq : gammaMat b = if decide (b.val % 2 = 0) then gammaPairEven kb else gammaPairOdd kb := by
    unfold gammaMat; simp [kb]
  rw [ha_eq, hb_eq]
  rcases lt_trichotomy ka kb with hlt | heq | hgt
  · exact gammaPair_anticomm_lt hlt _ _
  · have hmod : a.val % 2 ≠ b.val % 2 := by
      intro hmod
      apply hab
      apply Fin.ext
      have hdiv : a.val / 2 = b.val / 2 := congr_arg Fin.val heq
      omega
    rw [heq]
    by_cases hma : a.val % 2 = 0
    · have hmb : b.val % 2 ≠ 0 := by omega
      simp [hma, hmb, gammaPairEven_mul_gammaPairOdd, gammaPairOdd_mul_gammaPairEven]
    · have hmb : b.val % 2 = 0 := by omega
      simp [hma, hmb, gammaPairEven_mul_gammaPairOdd, gammaPairOdd_mul_gammaPairEven]
  · have h := gammaPair_anticomm_lt hgt (decide (b.val % 2 = 0)) (decide (a.val % 2 = 0))
    have h' := congr_arg Neg.neg h
    simpa using h'.symm

private lemma gammaMat_transpose {m : ℕ} (a : Fin (2 * m)) :
    (gammaMat a)ᵀ = if a.val % 2 = 0 then gammaMat a else -gammaMat a := by
  unfold gammaMat
  split_ifs with h
  · ext τ σ
    simp only [Matrix.transpose_apply, gammaPairEven, monomialMat, Matrix.of_apply, flipBit_eq_iff]
    split_ifs with hEq
    · rw [hEq, signPrefix_flipBit_of_le (le_refl _)]
    · rfl
  · ext τ σ
    simp only [Matrix.transpose_apply, Matrix.neg_apply, gammaPairOdd, monomialMat, Matrix.of_apply,
      flipBit_eq_iff]
    split_ifs with hEq
    · rw [hEq, signPrefix_flipBit_of_le (le_refl _), oddPhase_flipBit_self]; ring
    · simp

/-- Linear generator map `v ↦ ∑_a v_a γ_a` for the Brauer-Weyl spinor representation. -/
def gammaLin (m : ℕ) : (Fin (2 * m) → ℂ) →ₗ[ℂ] Matrix (SpinorIdx m) (SpinorIdx m) ℂ where
  toFun v := ∑ a : Fin (2 * m), v a • gammaMat a
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

/-- Exact `2^m × 2^m` Brauer-Weyl Dirac spinor representation `Cl(2m, ℂ) →ₐ[ℂ] M_{2^m}(ℂ)`. -/
def spinRep (m : ℕ) :
    CliffordAlgebra (stdQuadForm (2 * m)) →ₐ[ℂ] Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  CliffordAlgebra.lift (stdQuadForm (2 * m)) ⟨gammaLin m, fun v => by
    have h2 :
        (2 : ℂ) • (gammaLin m v * gammaLin m v) =
        (2 : ℂ) • algebraMap ℂ (Matrix (SpinorIdx m) (SpinorIdx m) ℂ) (stdQuadForm (2 * m) v) := by
      have hexp :
          gammaLin m v * gammaLin m v =
          ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (v a * v b) • (gammaMat a * gammaMat b) := by
        unfold gammaLin
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => smul_mul_smul_comm _ _ _ _
      have hswap :
          gammaLin m v * gammaLin m v =
          ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (v a * v b) • (gammaMat b * gammaMat a) := by
        rw [hexp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
      calc
        (2 : ℂ) • (gammaLin m v * gammaLin m v)
            = gammaLin m v * gammaLin m v + gammaLin m v * gammaLin m v := two_smul _ _
        _ = (∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (v a * v b) • (gammaMat a * gammaMat b)) +
            (∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (v a * v b) • (gammaMat b * gammaMat a)) := by
              rw [← hexp, ← hswap]
        _ = ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
              (v a * v b) • (gammaMat a * gammaMat b + gammaMat b * gammaMat a) := by
              simp only [← Finset.sum_add_distrib, ← smul_add]
        _ = ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
              (v a * v b) • (if a = b then (2 : ℂ) • (1 : Matrix (SpinorIdx m) (SpinorIdx m) ℂ) else 0) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              by_cases hab : a = b
              · subst hab; simp [gammaMat_sq, two_smul]
              · simp [hab, gammaMat_anticomm hab]
        _ = ∑ a : Fin (2 * m), (v a * v a) • ((2 : ℂ) • (1 : Matrix (SpinorIdx m) (SpinorIdx m) ℂ)) := by
              refine Finset.sum_congr rfl fun a _ => by simp [smul_ite]
        _ = (2 : ℂ) • algebraMap ℂ (Matrix (SpinorIdx m) (SpinorIdx m) ℂ) (stdQuadForm (2 * m) v) := by
              rw [Algebra.algebraMap_eq_smul_one, stdQuadForm_apply, Finset.sum_smul, Finset.smul_sum]
              refine Finset.sum_congr rfl fun a _ => by rw [smul_comm]
    have hinv := congr_arg (((1 : ℂ) / 2) • ·) h2
    simpa [smul_smul] using hinv⟩

private lemma spinRep_cliffGen {m : ℕ} (a : Fin (2 * m)) :
    spinRep m (cliffGen a) = gammaMat a := by
  rw [spinRep, cliffGen, CliffordAlgebra.lift_ι_apply]
  change ∑ b : Fin (2 * m), stdBasis (2 * m) a b • gammaMat b = gammaMat a
  simp [stdBasis, Pi.single_apply]

private lemma finRange_two_mul_eq_flatMap (m : ℕ) :
    List.finRange (2 * m) =
      (List.finRange m).flatMap (fun k : Fin m =>
        [⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩]) := by
  apply List.ext_getElem
  · simp [List.length_flatMap, mul_comm]
  · intro i h1 h2
    have hi : i < 2 * m := by simpa using h1
    have hget :
        ((List.finRange m).flatMap (fun k : Fin m =>
          ([⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩] : List (Fin (2 * m)))))[i]'h2 =
        ⟨i, hi⟩ := by
      have hsub : ∀ (L : List (Fin m)) (j : ℕ) (hj : j < (L.flatMap (fun k : Fin m =>
            ([⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩] : List (Fin (2 * m))))).length),
          (L.flatMap (fun k : Fin m =>
            ([⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩] : List (Fin (2 * m)))))[j]'hj =
          if j % 2 = 0 then
            ⟨2 * (L[j / 2]'(by simp [List.length_flatMap] at hj; omega)).val, by omega⟩
          else
            ⟨2 * (L[j / 2]'(by simp [List.length_flatMap] at hj; omega)).val + 1, by omega⟩ := by
        intro L
        induction L with
        | nil => intro j hj; simp at hj
        | cons x rest ih =>
          intro j hj
          cases j with
          | zero => simp
          | succ j' =>
            cases j' with
            | zero => simp
            | succ j'' =>
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
              have hj'' : j'' < (rest.flatMap (fun k : Fin m =>
                  ([⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩] : List (Fin (2 * m))))).length := by
                simp only [List.flatMap_cons, List.length_append, List.length_cons,
                  List.length_nil] at hj
                omega
              rw [ih j'' hj'']
              have hdiv : (j'' + 2) / 2 = j'' / 2 + 1 := by omega
              have hmod : (j'' + 2) % 2 = j'' % 2 := by omega
              simp only [hdiv, hmod, List.getElem_cons_succ]
      rw [hsub (List.finRange m) i h2]
      simp only [List.getElem_finRange]
      split_ifs with hm
      · apply Fin.ext; dsimp; omega
      · apply Fin.ext; dsimp; omega
    apply Fin.ext
    simp only [List.getElem_finRange, hget, Fin.val_cast]

private lemma smul_pow_prod_map {α R : Type*} {M : Type*} [CommRing R] [Ring M] [Algebra R M]
    (r : R) (f : α → M) :
    ∀ L : List α, (r ^ L.length) • (L.map f).prod = (L.map (fun a => r • f a)).prod
  | [] => by simp
  | a :: rest => by
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    rw [mul_comm (r ^ rest.length) r, mul_smul, smul_mul_assoc, ← mul_smul_comm,
      smul_pow_prod_map r f rest]

private lemma spinRep_chirality (m : ℕ) :
    spinRep m (chirality m) = Matrix.diagonal chiralitySign := by
  rw [chirality, map_smul, volProd, map_list_prod, List.map_map]
  have hcomp : ((spinRep m ∘ cliffGen) : Fin (2 * m) → _) = gammaMat :=
    funext fun a => spinRep_cliffGen a
  rw [hcomp, finRange_two_mul_eq_flatMap]
  have hflat :
      ∀ L : List (Fin m),
        ((L.flatMap (fun k : Fin m =>
          ([⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩] : List (Fin (2 * m))))).map
          gammaMat).prod =
        (L.map (fun k : Fin m => gammaPairEven k * gammaPairOdd k)).prod := by
    intro L
    induction L with
    | nil => simp
    | cons k rest ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.prod_cons, ih, mul_assoc]
      have h0 : gammaMat (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = gammaPairEven k := by
        unfold gammaMat; simp
      have h1 : gammaMat (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = gammaPairOdd k := by
        unfold gammaMat
        have hd : (2 * k.val + 1) / 2 = k.val := by omega
        simp [hd]
      rw [h0, h1]
  rw [hflat]
  have hsmul :
      Complex.I ^ m • ((List.finRange m).map (fun k : Fin m => gammaPairEven k * gammaPairOdd k)).prod =
      ((List.finRange m).map (fun k : Fin m => Complex.I • (gammaPairEven k * gammaPairOdd k))).prod := by
    simpa [List.length_finRange] using
      smul_pow_prod_map Complex.I (fun k : Fin m => gammaPairEven k * gammaPairOdd k) (List.finRange m)
  rw [hsmul]
  have hdiag_step : ∀ k : Fin m,
      Complex.I • (gammaPairEven k * gammaPairOdd k) =
        Matrix.diagonal (fun σ : SpinorIdx m => if σ k then (1 : ℂ) else -1) := by
    intro k
    rw [gammaPairEven_mul_gammaPairOdd]
    ext τ σ
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases h : τ = σ
    · subst h; cases hτ : τ k <;> simp [oddPhase, hτ]
    · simp [h]
  simp_rw [hdiag_step]
  have hdiag_prod :
      ∀ L : List (Fin m),
        (L.map (fun k : Fin m => Matrix.diagonal (fun σ : SpinorIdx m => if σ k then (1 : ℂ) else -1))).prod =
        Matrix.diagonal (fun σ : SpinorIdx m => (L.map (fun k : Fin m => if σ k then (1 : ℂ) else -1)).prod) := by
    intro L
    induction L with
    | nil =>
      ext τ σ; simp [Matrix.diagonal_apply, Matrix.one_apply]
    | cons k rest ih =>
      simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
  rw [hdiag_prod]
  ext τ σ
  simp only [Matrix.diagonal_apply, chiralitySign]
  split_ifs with h
  · rw [← Fin.prod_univ_def]
  · rfl

/-- Single-bit flip permutation matrix `X_j` on `SpinorIdx m`. -/
def bitFlipMat {m : ℕ} (j : Fin m) : Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  monomialMat j (fun _ => 1)

private lemma bitFlipMat_sq {m : ℕ} (j : Fin m) :
    bitFlipMat j * bitFlipMat j = 1 := by
  unfold bitFlipMat
  rw [monomial_mul_monomial]
  ext τ σ
  simp [Matrix.of_apply, flipBit_flipBit, Matrix.one_apply]

private lemma chiralitySign_flipBit {m : ℕ} (j : Fin m) (σ : SpinorIdx m) :
    chiralitySign (flipBit j σ) = -chiralitySign σ := by
  unfold chiralitySign
  have hmem : j ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ j
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hrest :
      (∏ k ∈ Finset.univ.erase j, if flipBit j σ k then (1 : ℂ) else -1) =
      ∏ k ∈ Finset.univ.erase j, if σ k then (1 : ℂ) else -1 := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [flipBit, Finset.ne_of_mem_erase hk]
  rw [hrest, ← neg_mul]
  congr 1
  cases hσ : σ j <;> simp [flipBit, hσ]

private lemma bitFlipMat_anticomm_chirality {m : ℕ} (j : Fin m) :
    bitFlipMat j * Matrix.diagonal chiralitySign =
      -(Matrix.diagonal chiralitySign * bitFlipMat j) := by
  ext τ σ
  simp only [Matrix.mul_apply, Matrix.neg_apply, bitFlipMat, monomialMat, Matrix.of_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single σ, Finset.sum_eq_single τ]
  · simp only [ite_true]
    by_cases h : τ = flipBit j σ
    · subst h; simp [chiralitySign_flipBit]
    · simp [h]
  · intro μ _ hμ; simp [Ne.symm hμ]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro μ _ hμ; simp [hμ]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma bitFlipMat_comm_gammaMat {m : ℕ} (j : Fin m) (a : Fin (2 * m))
    (hne : a.val / 2 ≠ j.val) :
    bitFlipMat j * gammaMat a =
      (if j.val < a.val / 2 then (-1 : ℂ) else 1) • (gammaMat a * bitFlipMat j) := by
  let k : Fin m := ⟨a.val / 2, by omega⟩
  have hkj : k ≠ j := fun h => hne (congr_arg Fin.val h)
  have hjk : j ≠ k := Ne.symm hkj
  have ha_eq : gammaMat a = if a.val % 2 = 0 then gammaPairEven k else gammaPairOdd k := rfl
  rw [ha_eq]
  unfold bitFlipMat
  by_cases hmod : a.val % 2 = 0 <;> by_cases hlt : j.val < a.val / 2
  · simp only [hmod, hlt, ite_true]
    unfold gammaPairEven
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, flipBit_comm hjk, one_mul, mul_one,
      signPrefix_flipBit_of_lt (show j < k from hlt)]
    split_ifs <;> ring
  · simp only [hmod, hlt, ite_true, ite_false]
    have hle : k ≤ j := Fin.le_def.mpr (by dsimp [k]; omega)
    unfold gammaPairEven
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, flipBit_comm hjk, one_mul, mul_one,
      signPrefix_flipBit_of_le hle]
  · simp only [hmod, hlt, ite_true, ite_false]
    unfold gammaPairOdd
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, flipBit_comm hjk, one_mul, mul_one,
      signPrefix_flipBit_of_lt (show j < k from hlt), oddPhase_flipBit_ne hkj]
    split_ifs <;> ring
  · simp only [hmod, hlt, ite_false]
    have hle : k ≤ j := Fin.le_def.mpr (by dsimp [k]; omega)
    unfold gammaPairOdd
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, flipBit_comm hjk, one_mul, mul_one,
      signPrefix_flipBit_of_le hle, oddPhase_flipBit_ne hkj]

private lemma sum_chiralitySign_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∑ σ : SpinorIdx m, chiralitySign σ = 0 := by
  let j0 : Fin m := ⟨0, by omega⟩
  let e : SpinorIdx m ≃ SpinorIdx m :=
    { toFun := flipBit j0
      invFun := flipBit j0
      left_inv := flipBit_flipBit j0
      right_inv := flipBit_flipBit j0 }
  have hsum :
      ∑ σ : SpinorIdx m, chiralitySign σ = ∑ σ : SpinorIdx m, chiralitySign (flipBit j0 σ) :=
    (Fintype.sum_equiv e (fun σ => chiralitySign (flipBit j0 σ)) chiralitySign
      (fun σ => by simp [e])).symm
  have hneg : ∑ σ : SpinorIdx m, chiralitySign σ = -(∑ σ : SpinorIdx m, chiralitySign σ) := by
    conv_lhs => rw [hsum]
    simp only [chiralitySign_flipBit, Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * ∑ σ : SpinorIdx m, chiralitySign σ = 0 := by
    calc
      (2 : ℂ) * ∑ σ : SpinorIdx m, chiralitySign σ
          = (∑ σ : SpinorIdx m, chiralitySign σ) + (∑ σ : SpinorIdx m, chiralitySign σ) := by ring
      _ = 0 := by conv_rhs => rw [← add_neg_cancel (∑ σ : SpinorIdx m, chiralitySign σ)]; rw [← hneg]
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma trace_spinRep_chiralityProjPlus {m : ℕ} (hm : 1 ≤ m) :
    Matrix.trace (spinRep m (chiralityProjPlus m)) = (2 : ℂ) ^ (m - 1) := by
  rw [chiralityProjPlus, map_smul, map_add, map_one, spinRep_chirality,
    Matrix.trace_smul, Matrix.trace_add]
  have htr1 : Matrix.trace (1 : Matrix (SpinorIdx m) (SpinorIdx m) ℂ) = (2 : ℂ) ^ m := by
    simp [Matrix.trace, Matrix.diag]
  have htrw : Matrix.trace (Matrix.diagonal (chiralitySign (m := m))) = 0 := by
    simpa [Matrix.trace, Matrix.diag] using sum_chiralitySign_eq_zero hm
  rw [htr1, htrw, add_zero, smul_eq_mul]
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Charge conjugation matrix `C_m = ∏_k γ_{2k}` (for odd `m`) or `∏_k γ_{2k+1}` (for even `m`). -/
def chargeConjMat (m : ℕ) : Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  if m % 2 = 1 then
    ((List.finRange m).map gammaPairEven).prod
  else
    ((List.finRange m).map gammaPairOdd).prod

private lemma gammaList_sq_scalar {m : ℕ} :
    ∀ L : List (Fin (2 * m)), L.Nodup →
      (L.map gammaMat).prod * (L.map gammaMat).prod =
        ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • (1 : Matrix (SpinorIdx m) (SpinorIdx m) ℂ) := by
  intro L hnd
  have h := congr_arg (spinRep m) (listProd_mul_self_of_nodup L hnd)
  simp only [map_mul, map_list_prod, map_smul, map_one, List.map_map] at h
  have hcomp : ((spinRep m ∘ cliffGen) : Fin (2 * m) → _) = gammaMat :=
    funext fun a => spinRep_cliffGen a
  simpa [hcomp] using h

private lemma chargeConjMat_eq_gammaList (m : ℕ) :
    ∃ L : List (Fin (2 * m)), L.Nodup ∧ L.length = m ∧
      (∀ a : Fin (2 * m), a ∈ L ↔ (if m % 2 = 1 then a.val % 2 = 0 else a.val % 2 = 1)) ∧
      chargeConjMat m = (L.map gammaMat).prod := by
  by_cases hm : m % 2 = 1
  · refine ⟨(List.finRange m).map (fun k : Fin m => ⟨2 * k.val, by omega⟩), ?_, ?_, ?_, ?_⟩
    · refine List.Nodup.map ?_ (List.nodup_finRange m)
      intro j k h
      apply Fin.ext
      have := congr_arg Fin.val h
      dsimp at this; omega
    · simp
    · intro a
      simp only [hm, ite_true, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨k, hk⟩
        have := congr_arg Fin.val hk
        dsimp at this; omega
      · intro ha
        refine ⟨⟨a.val / 2, by omega⟩, ?_⟩
        apply Fin.ext; dsimp; omega
    · unfold chargeConjMat
      simp only [hm, ite_true, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      change gammaPairEven k = gammaMat ⟨2 * k.val, by omega⟩
      unfold gammaMat; simp
  · refine ⟨(List.finRange m).map (fun k : Fin m => ⟨2 * k.val + 1, by omega⟩), ?_, ?_, ?_, ?_⟩
    · refine List.Nodup.map ?_ (List.nodup_finRange m)
      intro j k h
      apply Fin.ext
      have := congr_arg Fin.val h
      dsimp at this; omega
    · simp
    · intro a
      simp only [hm, ite_false, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨k, hk⟩
        have := congr_arg Fin.val hk
        dsimp at this; omega
      · intro ha
        refine ⟨⟨a.val / 2, by omega⟩, ?_⟩
        apply Fin.ext; dsimp; omega
    · unfold chargeConjMat
      simp only [hm, ite_false, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      change gammaPairOdd k = gammaMat ⟨2 * k.val + 1, by omega⟩
      unfold gammaMat
      have h2 : (2 * k.val + 1) / 2 = k.val := by omega
      simp [h2]

private lemma chargeConjMat_sq (m : ℕ) :
    chargeConjMat m * chargeConjMat m =
      ((-1 : ℂ) ^ (m * (m - 1) / 2)) • (1 : Matrix (SpinorIdx m) (SpinorIdx m) ℂ) := by
  obtain ⟨L, hnd, hlen, _, hEq⟩ := chargeConjMat_eq_gammaList m
  rw [hEq, gammaList_sq_scalar L hnd, hlen]

private lemma chargeConjMat_mul_gammaMat (m : ℕ) (a : Fin (2 * m)) :
    chargeConjMat m * gammaMat a = (gammaMat a)ᵀ * chargeConjMat m := by
  obtain ⟨L, hnd, hlen, hmem, hEq⟩ := chargeConjMat_eq_gammaList m
  rw [hEq, gammaMat_transpose a]
  have hlist_comm :
      ∀ (a : Fin (2 * m)) (L : List (Fin (2 * m))), L.Nodup →
        (L.map gammaMat).prod * gammaMat a =
          (if a ∈ L then (-1 : ℂ) ^ (L.length - 1) else (-1 : ℂ) ^ L.length) •
            (gammaMat a * (L.map gammaMat).prod) := by
    intro a L hnd
    by_cases ha : a ∈ L
    · simp only [ha, ite_true]
      obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem ha
      have hnd' : (L₁ ++ a :: L₂).Nodup := hsplit ▸ hnd
      have hnot₁ : a ∉ L₁ := by
        rw [List.nodup_append] at hnd'
        intro h; exact hnd'.2.2 a h a List.mem_cons_self rfl
      have hnot₂ : a ∉ L₂ := by
        rw [List.nodup_append, List.nodup_cons] at hnd'
        exact hnd'.2.1.1
      have hc₁ := congr_arg (spinRep m) (cliffGen_mul_listProd_of_notMem a L₁ hnot₁)
      have hc₂ := congr_arg (spinRep m) (cliffGen_mul_listProd_of_notMem a L₂ hnot₂)
      have hcomp : ((spinRep m ∘ cliffGen) : Fin (2 * m) → _) = gammaMat :=
        funext fun x => spinRep_cliffGen x
      simp only [map_mul, map_list_prod, map_smul, List.map_map, hcomp, spinRep_cliffGen] at hc₁ hc₂
      have hinv₂ : (L₂.map gammaMat).prod * gammaMat a =
          ((-1 : ℂ) ^ L₂.length) • (gammaMat a * (L₂.map gammaMat).prod) := by
        rw [hc₂, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
      have hlen_split : (L₁ ++ a :: L₂).length - 1 = L₁.length + L₂.length := by
        simp only [List.length_append, List.length_cons]
        omega
      rw [hsplit, hlen_split]
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      have hL :
          (L₁.map gammaMat).prod * (gammaMat a * (L₂.map gammaMat).prod) * gammaMat a =
            ((-1 : ℂ) ^ L₂.length) • ((L₁.map gammaMat).prod * (L₂.map gammaMat).prod) := by
        calc
          (L₁.map gammaMat).prod * (gammaMat a * (L₂.map gammaMat).prod) * gammaMat a
              = (L₁.map gammaMat).prod * (gammaMat a * ((L₂.map gammaMat).prod * gammaMat a)) := by
                simp only [mul_assoc]
          _ = ((-1 : ℂ) ^ L₂.length) •
                ((L₁.map gammaMat).prod * ((gammaMat a * gammaMat a) * (L₂.map gammaMat).prod)) := by
                rw [hinv₂]; simp only [mul_smul_comm, mul_assoc]
          _ = ((-1 : ℂ) ^ L₂.length) • ((L₁.map gammaMat).prod * (L₂.map gammaMat).prod) := by
                rw [gammaMat_sq, one_mul]
      have hR :
          gammaMat a * ((L₁.map gammaMat).prod * (gammaMat a * (L₂.map gammaMat).prod)) =
            ((-1 : ℂ) ^ L₁.length) • ((L₁.map gammaMat).prod * (L₂.map gammaMat).prod) := by
        calc
          gammaMat a * ((L₁.map gammaMat).prod * (gammaMat a * (L₂.map gammaMat).prod))
              = (gammaMat a * (L₁.map gammaMat).prod) * (gammaMat a * (L₂.map gammaMat).prod) := by
                simp only [mul_assoc]
          _ = ((-1 : ℂ) ^ L₁.length) •
                ((L₁.map gammaMat).prod * ((gammaMat a * gammaMat a) * (L₂.map gammaMat).prod)) := by
                rw [hc₁]; simp only [smul_mul_assoc, mul_assoc]
          _ = ((-1 : ℂ) ^ L₁.length) • ((L₁.map gammaMat).prod * (L₂.map gammaMat).prod) := by
                rw [gammaMat_sq, one_mul]
      rw [hL, hR, smul_smul, pow_add]
      have hsq : (-1 : ℂ) ^ L₁.length * (-1 : ℂ) ^ L₁.length = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hcalc : (-1 : ℂ) ^ L₁.length * (-1 : ℂ) ^ L₂.length * (-1 : ℂ) ^ L₁.length =
          (-1 : ℂ) ^ L₂.length := by
        calc
          (-1 : ℂ) ^ L₁.length * (-1 : ℂ) ^ L₂.length * (-1 : ℂ) ^ L₁.length
              = ((-1 : ℂ) ^ L₁.length * (-1 : ℂ) ^ L₁.length) * (-1 : ℂ) ^ L₂.length := by ring
          _ = (-1 : ℂ) ^ L₂.length := by rw [hsq, one_mul]
      rw [hcalc]
    · simp only [ha, ite_false]
      have hc := congr_arg (spinRep m) (cliffGen_mul_listProd_of_notMem a L ha)
      have hcomp : ((spinRep m ∘ cliffGen) : Fin (2 * m) → _) = gammaMat :=
        funext fun x => spinRep_cliffGen x
      simp only [map_mul, map_list_prod, map_smul, List.map_map, hcomp, spinRep_cliffGen] at hc
      rw [hc, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hlist_comm a L hnd, hlen]
  by_cases hm : m % 2 = 1
  · have hm_odd : ∃ k : ℕ, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    obtain ⟨k, rfl⟩ := hm_odd
    by_cases ha : a.val % 2 = 0
    · have hain : a ∈ L := (hmem a).mpr (by simp [ha])
      simp only [hain, ha, ite_true, Nat.add_sub_cancel, pow_mul]
      norm_num
    · have hanot : a ∉ L := fun h => ha (by simpa using (hmem a).mp h)
      simp only [hanot, ha, ite_false, pow_succ, pow_mul, neg_mul]
      norm_num
  · have hm_even : ∃ k : ℕ, m = 2 * k := ⟨m / 2, by omega⟩
    obtain ⟨k, rfl⟩ := hm_even
    by_cases ha : a.val % 2 = 0
    · have hanot : a ∉ L := fun h => by
        have := (hmem a).mp h
        simp at this
        omega
      simp only [hanot, ha, ite_false, ite_true, pow_mul]
      norm_num
    · have ha1 : a.val % 2 = 1 := by omega
      have hain : a ∈ L := (hmem a).mpr (by simp [ha1])
      cases k with
      | zero => exact (Fin.elim0 (a.cast (by omega)))
      | succ k' =>
        have hodd : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
        simp only [hain, ha, ite_true, ite_false, hodd, pow_succ, pow_mul, neg_mul]
        norm_num

private lemma chargeConjMat_intertwines (m : ℕ) (x : CliffordAlgebra (stdQuadForm (2 * m))) :
    chargeConjMat m * spinRep m x =
      (spinRep m (CliffordAlgebra.reverse x))ᵀ * chargeConjMat m := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Matrix.transpose_smul, Matrix.transpose_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  | ι v =>
    rw [CliffordAlgebra.reverse_ι, vec_eq_sum_stdBasis v]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_sum,
      Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    change chargeConjMat m * spinRep m (cliffGen a) =
      (spinRep m (cliffGen a))ᵀ * chargeConjMat m
    rw [spinRep_cliffGen]
    exact chargeConjMat_mul_gammaMat m a
  | mul a b ha hb =>
    rw [map_mul, CliffordAlgebra.reverse.map_mul, map_mul, Matrix.transpose_mul]
    calc
      chargeConjMat m * (spinRep m a * spinRep m b)
          = (chargeConjMat m * spinRep m a) * spinRep m b := by rw [Matrix.mul_assoc]
      _ = ((spinRep m (CliffordAlgebra.reverse a))ᵀ * chargeConjMat m) * spinRep m b := by rw [ha]
      _ = (spinRep m (CliffordAlgebra.reverse a))ᵀ * (chargeConjMat m * spinRep m b) := by
          rw [Matrix.mul_assoc]
      _ = (spinRep m (CliffordAlgebra.reverse a))ᵀ *
            ((spinRep m (CliffordAlgebra.reverse b))ᵀ * chargeConjMat m) := by rw [hb]
      _ = ((spinRep m (CliffordAlgebra.reverse a))ᵀ * (spinRep m (CliffordAlgebra.reverse b))ᵀ) *
            chargeConjMat m := by rw [Matrix.mul_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, Matrix.transpose_add, mul_add, add_mul, ha, hb]

private lemma trace_spinRep_reverse (m : ℕ) (x : CliffordAlgebra (stdQuadForm (2 * m))) :
    Matrix.trace (spinRep m (CliffordAlgebra.reverse x)) = Matrix.trace (spinRep m x) := by
  let s : ℂ := (-1 : ℂ) ^ (m * (m - 1) / 2)
  have hs : s * s = 1 := by
    simp only [s, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hC : chargeConjMat m * chargeConjMat m = s • (1 : Matrix (SpinorIdx m) (SpinorIdx m) ℂ) :=
    chargeConjMat_sq m
  have hmul :
      spinRep m x =
        s • (chargeConjMat m * (spinRep m (CliffordAlgebra.reverse x))ᵀ * chargeConjMat m) := by
    calc
      spinRep m x = (s * s) • spinRep m x := by rw [hs, one_smul]
      _ = s • ((s • (1 : Matrix (SpinorIdx m) (SpinorIdx m) ℂ)) * spinRep m x) := by
          rw [smul_mul_assoc, one_mul, smul_smul]
      _ = s • ((chargeConjMat m * chargeConjMat m) * spinRep m x) := by rw [← hC]
      _ = s • (chargeConjMat m * (chargeConjMat m * spinRep m x)) := by rw [Matrix.mul_assoc]
      _ = s • (chargeConjMat m * ((spinRep m (CliffordAlgebra.reverse x))ᵀ * chargeConjMat m)) := by
          rw [chargeConjMat_intertwines]
      _ = s • (chargeConjMat m * (spinRep m (CliffordAlgebra.reverse x))ᵀ * chargeConjMat m) := by
          rw [Matrix.mul_assoc]
  symm
  calc
    Matrix.trace (spinRep m x)
        = Matrix.trace (s • (chargeConjMat m * (spinRep m (CliffordAlgebra.reverse x))ᵀ *
            chargeConjMat m)) := congr_arg Matrix.trace hmul
    _ = s * Matrix.trace ((chargeConjMat m * chargeConjMat m) *
          (spinRep m (CliffordAlgebra.reverse x))ᵀ) := by
          rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle]
    _ = (s * s) * Matrix.trace ((spinRep m (CliffordAlgebra.reverse x))ᵀ) := by
          rw [hC, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
    _ = Matrix.trace (spinRep m (CliffordAlgebra.reverse x)) := by
          rw [hs, one_mul, Matrix.trace_transpose]

private lemma trace_spinRep_spinLie_cube (m : ℕ) (X : soLie (2 * m)) :
    Matrix.trace (spinRep m ((spinLieEmbedding (2 * m) X) ^ 3)) = 0 := by
  have hrev :
      CliffordAlgebra.reverse ((spinLieEmbedding (2 * m) X) ^ 3) =
        -((spinLieEmbedding (2 * m) X) ^ 3) := by
    rw [pow_succ, pow_succ, pow_one, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse.map_mul, reverse_spinLieEmbedding]
    simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
  have htr := trace_spinRep_reverse m ((spinLieEmbedding (2 * m) X) ^ 3)
  rw [hrev, map_neg, Matrix.trace_neg] at htr
  have h2 : (2 : ℂ) * Matrix.trace (spinRep m ((spinLieEmbedding (2 * m) X) ^ 3)) = 0 := by
    calc
      (2 : ℂ) * Matrix.trace (spinRep m ((spinLieEmbedding (2 * m) X) ^ 3))
          = Matrix.trace (spinRep m ((spinLieEmbedding (2 * m) X) ^ 3)) +
              Matrix.trace (spinRep m ((spinLieEmbedding (2 * m) X) ^ 3)) := by ring
      _ = 0 := by
          conv_lhs => rhs; rw [← htr]
          ring
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma gammaProd_bit_parity {m : ℕ} (k : Fin m) :
    ∀ (L : List (Fin (2 * m))) (τ σ : SpinorIdx m),
      (L.map gammaMat).prod τ σ ≠ 0 →
      τ k = xor (σ k) (decide (Odd (L.countP (fun a => a.val / 2 == k.val))))
  | [], τ, σ, hne => by
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply] at hne
    have hEq : τ = σ := by by_contra h; exact hne (by simp [h])
    subst hEq
    simp
  | a :: rest, τ, σ, hne => by
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply] at hne
    obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : gammaMat a τ μ ≠ 0 := left_ne_zero_of_mul hμ
    have h2 : (rest.map gammaMat).prod μ σ ≠ 0 := right_ne_zero_of_mul hμ
    have ih := gammaProd_bit_parity k rest μ σ h2
    have hstep :
        τ k = xor (μ k) (decide (a.val / 2 == k.val)) := by
      unfold gammaMat at h1
      split_ifs at h1 with hm
      · unfold gammaPairEven monomialMat at h1
        simp only [Matrix.of_apply] at h1
        have hEq : τ = flipBit ⟨a.val / 2, by omega⟩ μ := by
          by_contra h; exact h1 (by simp [h])
        rw [hEq]
        by_cases hak : a.val / 2 = k.val
        · have hkf : (⟨a.val / 2, by omega⟩ : Fin m) = k := Fin.ext hak
          rw [hkf]; simp [flipBit, hak]
        · have hkf : k ≠ (⟨a.val / 2, by omega⟩ : Fin m) := fun h => hak (congr_arg Fin.val h).symm
          simp [flipBit, hkf, hak]
      · unfold gammaPairOdd monomialMat at h1
        simp only [Matrix.of_apply] at h1
        have hEq : τ = flipBit ⟨a.val / 2, by omega⟩ μ := by
          by_contra h; exact h1 (by simp [h])
        rw [hEq]
        by_cases hak : a.val / 2 = k.val
        · have hkf : (⟨a.val / 2, by omega⟩ : Fin m) = k := Fin.ext hak
          rw [hkf]; simp [flipBit, hak]
        · have hkf : k ≠ (⟨a.val / 2, by omega⟩ : Fin m) := fun h => hak (congr_arg Fin.val h).symm
          simp [flipBit, hkf, hak]
    rw [hstep, ih, List.countP_cons]
    by_cases hak : (a.val / 2 == k.val) = true
    · simp only [hak, decide_true, Bool.xor_true]
      cases hodd : decide (Odd (rest.countP (fun a => a.val / 2 == k.val)))
      · have hnot : ¬ Odd (rest.countP (fun a => a.val / 2 == k.val)) := by simpa using hodd
        have hsucc : Odd (rest.countP (fun a => a.val / 2 == k.val) + 1) :=
          (Nat.not_odd_iff_even.mp hnot).add_one
        simp [hsucc]
      · have hys : Odd (rest.countP (fun a => a.val / 2 == k.val)) := by simpa using hodd
        have hsucc : ¬ Odd (rest.countP (fun a => a.val / 2 == k.val) + 1) :=
          Nat.not_odd_iff_even.mpr (hys.add_odd odd_one)
        simp [hsucc]
    · have hfalse : (a.val / 2 == k.val) = false := Bool.eq_false_iff.mpr hak
      simp [hfalse]

private lemma bitFlipMat_comm_gammaProd {m : ℕ} (j : Fin m) :
    ∀ L : List (Fin (2 * m)),
      (∀ a ∈ L, a.val / 2 ≠ j.val) →
      bitFlipMat j * (L.map gammaMat).prod =
        ((-1 : ℂ) ^ (L.countP (fun a => decide (j.val < a.val / 2)))) •
          ((L.map gammaMat).prod * bitFlipMat j)
  | [], _ => by simp
  | a :: rest, hall => by
    have ha : a.val / 2 ≠ j.val := hall a List.mem_cons_self
    have hrest : ∀ b ∈ rest, b.val / 2 ≠ j.val := fun b hb => hall b (List.mem_cons_of_mem a hb)
    have ih := bitFlipMat_comm_gammaProd j rest hrest
    simp only [List.map_cons, List.prod_cons, List.countP_cons]
    calc
      bitFlipMat j * (gammaMat a * (rest.map gammaMat).prod)
          = (bitFlipMat j * gammaMat a) * (rest.map gammaMat).prod := by rw [Matrix.mul_assoc]
      _ = ((if j.val < a.val / 2 then (-1 : ℂ) else 1) • (gammaMat a * bitFlipMat j)) *
            (rest.map gammaMat).prod := by rw [bitFlipMat_comm_gammaMat j a ha]
      _ = (if j.val < a.val / 2 then (-1 : ℂ) else 1) •
            (gammaMat a * (bitFlipMat j * (rest.map gammaMat).prod)) := by
            rw [smul_mul_assoc, Matrix.mul_assoc]
      _ = (if j.val < a.val / 2 then (-1 : ℂ) else 1) •
            (gammaMat a * (((-1 : ℂ) ^ rest.countP (fun a => decide (j.val < a.val / 2))) •
              ((rest.map gammaMat).prod * bitFlipMat j))) := by rw [ih]
      _ = ((-1 : ℂ) ^ (rest.countP (fun a => decide (j.val < a.val / 2)) +
            if decide (j.val < a.val / 2) = true then 1 else 0)) •
            (gammaMat a * (rest.map gammaMat).prod * bitFlipMat j) := by
            rw [mul_smul_comm, smul_smul, Matrix.mul_assoc]
            by_cases hlt : j.val < a.val / 2
            · simp [hlt, pow_succ, mul_comm]
            · simp [hlt]

private lemma sum_countP_div_two {m : ℕ} :
    ∀ L : List (Fin (2 * m)),
      ∑ k : Fin m, L.countP (fun a => a.val / 2 == k.val) = L.length
  | [] => by simp
  | a :: rest => by
    simp only [List.countP_cons, List.length_cons, Finset.sum_add_distrib, sum_countP_div_two rest]
    congr 1
    have h1 :
        (∑ k : Fin m, if (a.val / 2 == k.val) = true then 1 else 0) =
        ∑ k : Fin m, if k = (⟨a.val / 2, by omega⟩ : Fin m) then 1 else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : k = (⟨a.val / 2, by omega⟩ : Fin m)
      · subst h; simp
      · have hne : a.val / 2 ≠ k.val := fun heq => h (Fin.ext heq.symm)
        simp [h, hne]
    rw [h1]
    simp

private lemma trace_spinRep_chirality_mul_short_prod {m : ℕ}
    (L : List (Fin (2 * m))) (hL : L.length < 2 * m) :
    Matrix.trace (spinRep m (chirality m * (L.map cliffGen).prod)) = 0 := by
  have hcomp : ((spinRep m ∘ cliffGen) : Fin (2 * m) → _) = gammaMat :=
    funext fun a => spinRep_cliffGen a
  rw [map_mul, spinRep_chirality, map_list_prod, List.map_map, hcomp]
  by_cases hodd : ∃ k : Fin m, Odd (L.countP (fun a => a.val / 2 == k.val))
  · obtain ⟨k, hk⟩ := hodd
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single σ]
    · simp only [ite_true]
      have hzero : (L.map gammaMat).prod σ σ = 0 := by
        by_contra hne
        have hpar := gammaProd_bit_parity k L σ σ hne
        simp [hk] at hpar
      rw [hzero, mul_zero]
    · intro μ _ hμ; simp [Ne.symm hμ]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · push Not at hodd
    have heven : ∀ k : Fin m, Even (L.countP (fun a => a.val / 2 == k.val)) :=
      fun k => Nat.not_odd_iff_even.mp (hodd k)
    have hex_zero : ∃ j₀ : Fin m, L.countP (fun a => a.val / 2 == j₀.val) = 0 := by
      by_contra hall
      push Not at hall
      have hge2 : ∀ k : Fin m, 2 ≤ L.countP (fun a => a.val / 2 == k.val) := by
        intro k
        obtain ⟨t, ht⟩ := heven k
        have hne := hall k
        omega
      have hsum_ge : 2 * m ≤ ∑ k : Fin m, L.countP (fun a => a.val / 2 == k.val) := by
        calc
          2 * m = ∑ _k : Fin m, 2 := by simp [mul_comm]
          _ ≤ ∑ k : Fin m, L.countP (fun a => a.val / 2 == k.val) :=
            Finset.sum_le_sum fun k _ => hge2 k
      rw [sum_countP_div_two] at hsum_ge
      omega
    obtain ⟨j₀, hj₀⟩ := hex_zero
    have hnotj : ∀ a ∈ L, a.val / 2 ≠ j₀.val := by
      intro a ha hEq
      have hpos : 0 < L.countP (fun a => a.val / 2 == j₀.val) :=
        List.countP_pos_iff.mpr ⟨a, ha, by simp [hEq]⟩
      omega
    have hgt_even : Even (L.countP (fun a => decide (j₀.val < a.val / 2))) := by
      have hsum_gt :
          L.countP (fun a => decide (j₀.val < a.val / 2)) =
          ∑ k : Fin m, if j₀.val < k.val then L.countP (fun a => a.val / 2 == k.val) else 0 := by
        clear hL hodd heven hj₀ hnotj
        induction L with
        | nil => simp
        | cons a rest ih =>
          simp only [List.countP_cons, ih]
          have hsplit :
              (∑ k : Fin m, if j₀.val < k.val then
                rest.countP (fun x => x.val / 2 == k.val) + (if (a.val / 2 == k.val) = true then 1 else 0)
              else 0) =
              (∑ k : Fin m, if j₀.val < k.val then rest.countP (fun x => x.val / 2 == k.val) else 0) +
              (∑ k : Fin m, if j₀.val < k.val then (if (a.val / 2 == k.val) = true then 1 else 0) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
          rw [hsplit]
          congr 1
          have hka :
              (∑ k : Fin m, if j₀.val < k.val then (if (a.val / 2 == k.val) = true then 1 else 0) else 0) =
              ∑ k : Fin m, if k = (⟨a.val / 2, by omega⟩ : Fin m) then
                (if j₀.val < a.val / 2 then 1 else 0) else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k = (⟨a.val / 2, by omega⟩ : Fin m)
            · subst hk; simp
            · have hne : a.val / 2 ≠ k.val := fun h => hk (Fin.ext h.symm)
              simp [hk, hne]
          rw [hka]
          simp
      rw [hsum_gt]
      refine Finset.even_sum _ fun k _ => ?_
      split_ifs
      · exact heven k
      · exact Even.zero
    have hcommP :
        bitFlipMat j₀ * (L.map gammaMat).prod = (L.map gammaMat).prod * bitFlipMat j₀ := by
      rw [bitFlipMat_comm_gammaProd j₀ L hnotj]
      obtain ⟨t, ht⟩ := hgt_even
      rw [ht, ← two_mul, pow_mul]
      norm_num
    set M := Matrix.diagonal (chiralitySign (m := m)) * (L.map gammaMat).prod
    have hanti : bitFlipMat j₀ * M = -(M * bitFlipMat j₀) := by
      calc
        bitFlipMat j₀ * (Matrix.diagonal chiralitySign * (L.map gammaMat).prod)
            = (bitFlipMat j₀ * Matrix.diagonal chiralitySign) * (L.map gammaMat).prod := by
              rw [Matrix.mul_assoc]
        _ = (-(Matrix.diagonal chiralitySign * bitFlipMat j₀)) * (L.map gammaMat).prod := by
              rw [bitFlipMat_anticomm_chirality]
        _ = -(Matrix.diagonal chiralitySign * (bitFlipMat j₀ * (L.map gammaMat).prod)) := by
              rw [neg_mul, Matrix.mul_assoc]
        _ = -(Matrix.diagonal chiralitySign * ((L.map gammaMat).prod * bitFlipMat j₀)) := by
              rw [hcommP]
        _ = -(M * bitFlipMat j₀) := by rw [Matrix.mul_assoc]
    have htr_neg : Matrix.trace M = -Matrix.trace M := by
      calc
        Matrix.trace M = Matrix.trace (M * (bitFlipMat j₀ * bitFlipMat j₀)) := by
            rw [bitFlipMat_sq, Matrix.mul_one]
        _ = Matrix.trace (bitFlipMat j₀ * M * bitFlipMat j₀) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
        _ = Matrix.trace (-(M * bitFlipMat j₀) * bitFlipMat j₀) := by rw [hanti]
        _ = -Matrix.trace (M * (bitFlipMat j₀ * bitFlipMat j₀)) := by
            rw [neg_mul, Matrix.mul_assoc, Matrix.trace_neg]
        _ = -Matrix.trace M := by rw [bitFlipMat_sq, Matrix.mul_one]
    have h2 : (2 : ℂ) * Matrix.trace M = 0 := by
      calc
        (2 : ℂ) * Matrix.trace M = Matrix.trace M + Matrix.trace M := by ring
        _ = Matrix.trace M + -Matrix.trace M := by conv_lhs => rhs; rw [htr_neg]
        _ = 0 := add_neg_cancel (Matrix.trace M)
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma trace_spinRep_chirality_mul_spinLie_cube {m : ℕ} (hm : 4 ≤ m) (X : soLie (2 * m)) :
    Matrix.trace (spinRep m (chirality m * (spinLieEmbedding (2 * m) X) ^ 3)) = 0 := by
  have hX :
      spinLieEmbedding (2 * m) X =
        ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
          (((1 : ℂ) / 8) * (X.val a b - X.val b a)) • (cliffGen a * cliffGen b) := by
    change matToBivector X.val = _
    unfold matToBivector
    have hsum_biv :
        ((1 : ℂ) / 2) • ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), X.val a b • bivector a b =
        ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
          (((1 : ℂ) / 8) * X.val a b) • (cliffGen a * cliffGen b - cliffGen b * cliffGen a) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [bivector, smul_smul, smul_smul]
      congr 1; ring
    rw [hsum_biv]
    simp only [smul_sub, Finset.sum_sub_distrib]
    have hswap :
        (∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (((1 : ℂ) / 8) * X.val a b) • (cliffGen b * cliffGen a)) =
        ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (((1 : ℂ) / 8) * X.val b a) • (cliffGen a * cliffGen b) :=
      Finset.sum_comm
    rw [hswap]
    simp only [← Finset.sum_sub_distrib, ← sub_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1; ring
  let c : Fin (2 * m) → Fin (2 * m) → ℂ := fun a b => ((1 : ℂ) / 8) * (X.val a b - X.val b a)
  have hX' : spinLieEmbedding (2 * m) X =
      ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), c a b • (cliffGen a * cliffGen b) := hX
  have hcube :
      chirality m * (spinLieEmbedding (2 * m) X) ^ 3 =
      ∑ a₁ : Fin (2 * m), ∑ b₁ : Fin (2 * m),
      ∑ a₂ : Fin (2 * m), ∑ b₂ : Fin (2 * m),
      ∑ a₃ : Fin (2 * m), ∑ b₃ : Fin (2 * m),
        (c a₁ b₁ * c a₂ b₂ * c a₃ b₃) •
          (chirality m * ([a₁, b₁, a₂, b₂, a₃, b₃].map cliffGen).prod) := by
    rw [pow_succ, pow_succ, pow_one, hX']
    rw [sum2_mul_sum2]
    have hmul3 :
        (∑ a₁ : Fin (2 * m), ∑ b₁ : Fin (2 * m), ∑ a₂ : Fin (2 * m), ∑ b₂ : Fin (2 * m),
          c a₁ b₁ • (cliffGen a₁ * cliffGen b₁) * (c a₂ b₂ • (cliffGen a₂ * cliffGen b₂))) *
        (∑ a₃ : Fin (2 * m), ∑ b₃ : Fin (2 * m), c a₃ b₃ • (cliffGen a₃ * cliffGen b₃)) =
        ∑ a₁ : Fin (2 * m), ∑ b₁ : Fin (2 * m),
        ∑ a₂ : Fin (2 * m), ∑ b₂ : Fin (2 * m),
        ∑ a₃ : Fin (2 * m), ∑ b₃ : Fin (2 * m),
          (c a₁ b₁ * c a₂ b₂ * c a₃ b₃) • ([a₁, b₁, a₂, b₂, a₃, b₃].map cliffGen).prod := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₃ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₃ _ => ?_
      simp only [smul_mul_smul_comm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, mul_assoc]
    rw [hmul3]
    simp only [Finset.mul_sum, mul_smul_comm]
  rw [hcube]
  simp only [map_sum, map_smul, Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₁ _ =>
    Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₂ _ =>
    Finset.sum_eq_zero fun a₃ _ => Finset.sum_eq_zero fun b₃ _ => ?_
  have hlen : ([a₁, b₁, a₂, b₂, a₃, b₃] : List (Fin (2 * m))).length < 2 * m := by
    simp; omega
  rw [trace_spinRep_chirality_mul_short_prod _ hlen, smul_zero]

private lemma trace_spinRep_chiral_cube {m : ℕ} (hm : 4 ≤ m) (X : soLie (2 * m)) :
    Matrix.trace (spinRep m (chiralityProjPlus m * (spinLieEmbedding (2 * m) X) ^ 3)) = 0 := by
  rw [chiralityProjPlus, smul_mul_assoc, add_mul, one_mul, map_smul, map_add,
    Matrix.trace_smul, Matrix.trace_add, trace_spinRep_spinLie_cube,
    trace_spinRep_chirality_mul_spinLie_cube hm, add_zero, smul_zero]

/-- **Theorem 2 (Intrinsic `Spin(10)` Complex Weyl Chirality and Universal Cubic Anomaly Cancellation)**:
    1. In every dimension `2m = 4k + 2` (`m = 2k + 1`, specializing to `Spin(10)` at `k = 2`),
       Mathlib's grade reversion `CliffordAlgebra.reverse` flips `ω ↦ -ω`, mapping the positive
       chirality projector `P_+ = (1 + ω) / 2` onto `P_- = (1 - ω) / 2 ≠ P_+` (`P_+ * P_- = 0`,
       `Tr(P_+) = 2^{2k}`, equal to `16` for `Spin(10)`), and the charge-conjugation matrix `C_m`
       intertwines `C_m ρ(x) = ρ(reverse x)ᵀ C_m` for every `x ∈ Cl(2m, ℂ)`, proving intrinsically
       that `16_+` is a complex representation dual to `16_-`.
    2. For EVERY `m ≥ 4` (including `Spin(10)` at `m = 5` and `Spin(8)` at `m = 4`) and EVERY
       skew-symmetric generator `X ∈ 𝔰𝔬(2m, ℂ)`, both the Dirac trace `Tr_S(ρ(X)^3) = 0` (by
       `reverse` anti-automorphism) and the chiral supertrace `Tr_S(ω ρ(X)^3) = 0` (by degree
       filtration `6 < 2m` and bit-flip involution) vanish identically, yielding exact universal
       Weyl cubic anomaly cancellation `Tr_{S_+}(ρ(X)^3) = 0` across all of `𝔰𝔬(10, ℂ)`. -/
theorem thm_spin10_intrinsic_cubic_anomaly_cancellation :
    (∀ k : ℕ,
      CliffordAlgebra.reverse (chirality (2 * k + 1)) = -chirality (2 * k + 1) ∧
      CliffordAlgebra.reverse (chiralityProjPlus (2 * k + 1)) = chiralityProjMinus (2 * k + 1) ∧
      chiralityProjPlus (2 * k + 1) ≠ chiralityProjMinus (2 * k + 1) ∧
      chiralityProjPlus (2 * k + 1) * chiralityProjMinus (2 * k + 1) = 0 ∧
      Matrix.trace (spinRep (2 * k + 1) (chiralityProjPlus (2 * k + 1))) = (2 : ℂ) ^ (2 * k) ∧
      (∀ x : CliffordAlgebra (stdQuadForm (2 * (2 * k + 1))),
        chargeConjMat (2 * k + 1) * spinRep (2 * k + 1) x =
          (spinRep (2 * k + 1) (CliffordAlgebra.reverse x))ᵀ * chargeConjMat (2 * k + 1))) ∧
    (∀ m : ℕ, 4 ≤ m → ∀ X : soLie (2 * m),
      Matrix.trace (spinRep m ((spinLieEmbedding (2 * m) X) ^ 3)) = 0 ∧
      Matrix.trace (spinRep m (chirality m * (spinLieEmbedding (2 * m) X) ^ 3)) = 0 ∧
      Matrix.trace (spinRep m (chiralityProjPlus m * (spinLieEmbedding (2 * m) X) ^ 3)) = 0) ∧
    (Matrix.trace (spinRep 5 (chiralityProjPlus 5)) = 16 ∧
      CliffordAlgebra.reverse (chiralityProjPlus 5) = chiralityProjMinus 5 ∧
      chiralityProjPlus 5 ≠ chiralityProjMinus 5 ∧
      (∀ X : soLie 10,
        Matrix.trace (spinRep 5 (chiralityProjPlus 5 * (spinLieEmbedding 10 X) ^ 3)) = 0)) := by
  have hodd : ∀ k : ℕ,
      CliffordAlgebra.reverse (chirality (2 * k + 1)) = -chirality (2 * k + 1) ∧
      CliffordAlgebra.reverse (chiralityProjPlus (2 * k + 1)) = chiralityProjMinus (2 * k + 1) ∧
      chiralityProjPlus (2 * k + 1) ≠ chiralityProjMinus (2 * k + 1) ∧
      chiralityProjPlus (2 * k + 1) * chiralityProjMinus (2 * k + 1) = 0 ∧
      Matrix.trace (spinRep (2 * k + 1) (chiralityProjPlus (2 * k + 1))) = (2 : ℂ) ^ (2 * k) ∧
      (∀ x : CliffordAlgebra (stdQuadForm (2 * (2 * k + 1))),
        chargeConjMat (2 * k + 1) * spinRep (2 * k + 1) x =
          (spinRep (2 * k + 1) (CliffordAlgebra.reverse x))ᵀ * chargeConjMat (2 * k + 1)) := by
    intro k
    have hrev_w : CliffordAlgebra.reverse (chirality (2 * k + 1)) = -chirality (2 * k + 1) := by
      rw [reverse_chirality, pow_succ, pow_mul]
      norm_num
    have hrev_p :
        CliffordAlgebra.reverse (chiralityProjPlus (2 * k + 1)) = chiralityProjMinus (2 * k + 1) := by
      rw [chiralityProjPlus, chiralityProjMinus, map_smul, map_add, CliffordAlgebra.reverse.map_one,
        hrev_w, ← sub_eq_add_neg]
    have hprod : chiralityProjPlus (2 * k + 1) * chiralityProjMinus (2 * k + 1) = 0 := by
      rw [chiralityProjPlus, chiralityProjMinus, smul_mul_smul_comm]
      have hdiff : (1 + chirality (2 * k + 1)) * (1 - chirality (2 * k + 1)) = 0 := by
        calc
          (1 + chirality (2 * k + 1)) * (1 - chirality (2 * k + 1))
              = 1 - chirality (2 * k + 1) * chirality (2 * k + 1) := by noncomm_ring
          _ = 0 := by rw [chirality_sq, sub_self]
      rw [hdiff, smul_zero]
    have htr : Matrix.trace (spinRep (2 * k + 1) (chiralityProjPlus (2 * k + 1))) = (2 : ℂ) ^ (2 * k) := by
      simpa using trace_spinRep_chiralityProjPlus (m := 2 * k + 1) (by omega)
    have hne : chiralityProjPlus (2 * k + 1) ≠ chiralityProjMinus (2 * k + 1) := by
      intro hEq
      have hsq : chiralityProjPlus (2 * k + 1) * chiralityProjPlus (2 * k + 1) =
          chiralityProjPlus (2 * k + 1) := by
        rw [chiralityProjPlus, smul_mul_smul_comm]
        have h1 : (1 + chirality (2 * k + 1)) * (1 + chirality (2 * k + 1)) =
            (2 : ℂ) • (1 + chirality (2 * k + 1)) := by
          have hw := chirality_sq (2 * k + 1)
          calc
            (1 + chirality (2 * k + 1)) * (1 + chirality (2 * k + 1))
                = 1 + chirality (2 * k + 1) + chirality (2 * k + 1) +
                    chirality (2 * k + 1) * chirality (2 * k + 1) := by noncomm_ring
            _ = (1 + chirality (2 * k + 1)) + (1 + chirality (2 * k + 1)) := by rw [hw]; abel
            _ = (2 : ℂ) • (1 + chirality (2 * k + 1)) := (two_smul ℂ _).symm
        rw [h1, smul_smul]; norm_num
      have hzero : chiralityProjPlus (2 * k + 1) = 0 := by
        rw [← hsq]; conv_lhs => rhs; rw [hEq]
        exact hprod
      rw [hzero, map_zero, Matrix.trace_zero] at htr
      exact pow_ne_zero (2 * k) (by norm_num : (2 : ℂ) ≠ 0) htr.symm
    exact ⟨hrev_w, hrev_p, hne, hprod, htr, chargeConjMat_intertwines (2 * k + 1)⟩
  have hvan : ∀ m : ℕ, 4 ≤ m → ∀ X : soLie (2 * m),
      Matrix.trace (spinRep m ((spinLieEmbedding (2 * m) X) ^ 3)) = 0 ∧
      Matrix.trace (spinRep m (chirality m * (spinLieEmbedding (2 * m) X) ^ 3)) = 0 ∧
      Matrix.trace (spinRep m (chiralityProjPlus m * (spinLieEmbedding (2 * m) X) ^ 3)) = 0 := by
    intro m hm X
    exact ⟨trace_spinRep_spinLie_cube m X,
      trace_spinRep_chirality_mul_spinLie_cube hm X,
      trace_spinRep_chiral_cube hm X⟩
  refine ⟨hodd, hvan, ?_⟩
  have h5 := hodd 2
  have h16 : (2 : ℂ) ^ (2 * 2) = 16 := by norm_num
  exact ⟨by simpa [h16] using h5.2.2.2.2.1, h5.2.1, h5.2.2.1,
    fun X => (hvan 5 (by decide) X).2.2⟩

/-! ## Section 3: `ZMod 3` Homological Complexes, Euler-Poincaré, Dual Cochain Duality, and qLDPC Distance Bounds -/

/-- Primality of `3`, equipping `ZMod 3` with its Mathlib `Field` instance. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

open CategoryTheory

private lemma moduleCatIso_finrank_eq {M N : ModuleCat.{0} (ZMod 3)} (e : M ≅ N) :
    Module.finrank (ZMod 3) M = Module.finrank (ZMod 3) N := by
  let f : M ≃ₗ[ZMod 3] N :=
    { toFun := e.hom.hom
      map_add' := map_add e.hom.hom
      map_smul' := map_smul e.hom.hom
      invFun := e.inv.hom
      left_inv := fun x => by
        have h := congr_arg (fun m : M ⟶ M => m.hom x) e.hom_inv_id
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] using h
      right_inv := fun y => by
        have h := congr_arg (fun m : N ⟶ N => m.hom y) e.inv_hom_id
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] using h }
  exact f.finrank_eq

private lemma shortComplex_finrank_homology (S : ShortComplex (ModuleCat.{0} (ZMod 3)))
    (hfin : FiniteDimensional (ZMod 3) S.X₂) :
    Module.finrank (ZMod 3) S.homology +
      Module.finrank (ZMod 3) (LinearMap.range S.f.hom) +
      Module.finrank (ZMod 3) (LinearMap.range S.g.hom) =
    Module.finrank (ZMod 3) S.X₂ := by
  have hH :
      Module.finrank (ZMod 3) S.homology =
      Module.finrank (ZMod 3) (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    moduleCatIso_finrank_eq S.moduleCatHomologyIso
  have hquot :
      Module.finrank (ZMod 3) (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) +
        Module.finrank (ZMod 3) (LinearMap.range S.moduleCatToCycles) =
      Module.finrank (ZMod 3) (LinearMap.ker S.g.hom) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have hrange :
      Module.finrank (ZMod 3) (LinearMap.range S.moduleCatToCycles) =
      Module.finrank (ZMod 3) (LinearMap.range S.f.hom) := by
    have hcomp :
        (LinearMap.ker S.g.hom).subtype.comp S.moduleCatToCycles = S.f.hom := by
      ext x; rfl
    have hmap :
        (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype =
        LinearMap.range S.f.hom := by
      rw [← LinearMap.range_comp, hcomp]
    rw [← hmap]
    exact (Submodule.equivMapOfInjective (LinearMap.ker S.g.hom).subtype
      (LinearMap.ker S.g.hom).injective_subtype _).finrank_eq
  have hrn :
      Module.finrank (ZMod 3) (LinearMap.range S.g.hom) +
        Module.finrank (ZMod 3) (LinearMap.ker S.g.hom) =
      Module.finrank (ZMod 3) S.X₂ := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker S.g.hom)
    rw [S.g.hom.quotKerEquivRange.finrank_eq] at hq
    exact hq
  omega

private lemma finrank_range_d_congr {c : ComplexShape ℕ}
    (C : HomologicalComplex (ModuleCat.{0} (ZMod 3)) c) {i₁ i₂ j₁ j₂ : ℕ}
    (hi : i₁ = i₂) (hj : j₁ = j₂) :
    Module.finrank (ZMod 3) (LinearMap.range (C.d i₁ j₁).hom) =
      Module.finrank (ZMod 3) (LinearMap.range (C.d i₂ j₂).hom) := by
  subst hi; subst hj; rfl

private lemma chainComplex_finrank_homology_step
    (C : ChainComplex (ModuleCat.{0} (ZMod 3)) ℕ)
    (hfin : ∀ k, FiniteDimensional (ZMod 3) (C.X k)) (k : ℕ) :
    (Module.finrank (ZMod 3) (C.homology k) : ℤ) +
      (Module.finrank (ZMod 3) (LinearMap.range (C.d (k + 1) k).hom) : ℤ) +
      (if k = 0 then (0 : ℤ) else (Module.finrank (ZMod 3) (LinearMap.range (C.d k (k - 1)).hom) : ℤ)) =
    (Module.finrank (ZMod 3) (C.X k) : ℤ) := by
  have hsc := shortComplex_finrank_homology (C.sc k) (hfin k)
  have hf :
      Module.finrank (ZMod 3) (LinearMap.range (C.sc k).f.hom) =
      Module.finrank (ZMod 3) (LinearMap.range (C.d (k + 1) k).hom) :=
    finrank_range_d_congr C (ChainComplex.prev ℕ k) rfl
  have hg :
      (Module.finrank (ZMod 3) (LinearMap.range (C.sc k).g.hom) : ℤ) =
      if k = 0 then 0 else (Module.finrank (ZMod 3) (LinearMap.range (C.d k (k - 1)).hom) : ℤ) := by
    cases k with
    | zero =>
      simp only [ite_true, Nat.cast_eq_zero]
      change Module.finrank (ZMod 3) (LinearMap.range (C.d 0 ((ComplexShape.down ℕ).next 0)).hom) = 0
      have h0 : C.d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
        C.shape 0 _ (by rw [ChainComplex.next_nat_zero]; simp [ComplexShape.down_Rel])
      have hhom : (C.d 0 ((ComplexShape.down ℕ).next 0)).hom = 0 := congr_arg ModuleCat.Hom.hom h0
      rw [hhom]
      simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false]
      exact congr_arg Nat.cast (finrank_range_d_congr C rfl (ChainComplex.next_nat_succ n))
  have hscZ :
      (Module.finrank (ZMod 3) (C.homology k) : ℤ) +
        (Module.finrank (ZMod 3) (LinearMap.range (C.sc k).f.hom) : ℤ) +
        (Module.finrank (ZMod 3) (LinearMap.range (C.sc k).g.hom) : ℤ) =
      (Module.finrank (ZMod 3) (C.X k) : ℤ) := by
    exact_mod_cast hsc
  rw [hf, hg] at hscZ
  exact hscZ

private lemma chainComplex_euler_poincare_partial
    (C : ChainComplex (ModuleCat.{0} (ZMod 3)) ℕ)
    (hfin : ∀ k, FiniteDimensional (ZMod 3) (C.X k)) :
    ∀ M : ℕ,
      (∑ k ∈ Finset.range (M + 1), (-1 : ℤ) ^ k * (Module.finrank (ZMod 3) (C.homology k) : ℤ)) +
        (-1 : ℤ) ^ M * (Module.finrank (ZMod 3) (LinearMap.range (C.d (M + 1) M).hom) : ℤ) =
      ∑ k ∈ Finset.range (M + 1), (-1 : ℤ) ^ k * (Module.finrank (ZMod 3) (C.X k) : ℤ)
  | 0 => by
    have h0 := chainComplex_finrank_homology_step C hfin 0
    simp only [ite_true, add_zero] at h0
    simpa [Finset.sum_range_one] using h0
  | M + 1 => by
    have ih := chainComplex_euler_poincare_partial C hfin M
    have hstep := chainComplex_finrank_homology_step C hfin (M + 1)
    simp only [Nat.succ_ne_zero, ite_false] at hstep
    have hsub : M + 1 - 1 = M := Nat.add_sub_cancel M 1
    rw [hsub] at hstep
    rw [Finset.sum_range_succ (n := M + 1), Finset.sum_range_succ (n := M + 1)]
    have hsign : (-1 : ℤ) ^ (M + 1) = -((-1 : ℤ) ^ M) := by rw [pow_succ]; ring
    have hstep' :
        (-1 : ℤ) ^ (M + 1) * (Module.finrank (ZMod 3) (C.homology (M + 1)) : ℤ) +
          (-1 : ℤ) ^ (M + 1) * (Module.finrank (ZMod 3) (LinearMap.range (C.d (M + 1 + 1) (M + 1)).hom) : ℤ) +
          (-1 : ℤ) ^ (M + 1) * (Module.finrank (ZMod 3) (LinearMap.range (C.d (M + 1) M).hom) : ℤ) =
        (-1 : ℤ) ^ (M + 1) * (Module.finrank (ZMod 3) (C.X (M + 1)) : ℤ) := by
      have := congr_arg (((-1 : ℤ) ^ (M + 1)) * ·) hstep
      linarith
    have hcancel :
        (-1 : ℤ) ^ (M + 1) * (Module.finrank (ZMod 3) (LinearMap.range (C.d (M + 1) M).hom) : ℤ) =
        -((-1 : ℤ) ^ M * (Module.finrank (ZMod 3) (LinearMap.range (C.d (M + 1) M).hom) : ℤ)) := by
      rw [hsign]; ring
    linarith

private lemma finrank_range_le_domain {V W : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] (hfin : FiniteDimensional (ZMod 3) V)
    (f : V →ₗ[ZMod 3] W) :
    Module.finrank (ZMod 3) (LinearMap.range f) ≤ Module.finrank (ZMod 3) V := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  rw [f.quotKerEquivRange.finrank_eq] at hq
  omega

private lemma chainComplex_euler_poincare
    (C : ChainComplex (ModuleCat.{0} (ZMod 3)) ℕ) (N : ℕ)
    (hfin : ∀ k, FiniteDimensional (ZMod 3) (C.X k))
    (hbdd : ∀ k, N < k → Module.finrank (ZMod 3) (C.X k) = 0) :
    (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank (ZMod 3) (C.homology k) : ℤ) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank (ZMod 3) (C.X k) : ℤ)) ∧
    C.homologyEulerChar = C.eulerChar := by
  have htop : Module.finrank (ZMod 3) (LinearMap.range (C.d (N + 1) N).hom) = 0 := by
    have hle := finrank_range_le_domain (hfin (N + 1)) (C.d (N + 1) N).hom
    have h0 := hbdd (N + 1) (Nat.lt_succ_self N)
    omega
  have hpart := chainComplex_euler_poincare_partial C hfin N
  rw [htop, Nat.cast_zero, mul_zero, add_zero] at hpart
  refine ⟨hpart, ?_⟩
  have hsuppX : GradedObject.finrankSupport C.X ⊆ (Finset.range (N + 1) : Set ℕ) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hk
    exact hbdd k (by omega)
  have hsuppH :
      GradedObject.finrankSupport (fun k => C.homology k) ⊆ (Finset.range (N + 1) : Set ℕ) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hk
    have hsc := shortComplex_finrank_homology (C.sc k) (hfin k)
    have h0 := hbdd k (by omega)
    change Module.finrank (ZMod 3) (C.sc k).homology = 0
    have hX2 : Module.finrank (ZMod 3) (C.sc k).X₂ = Module.finrank (ZMod 3) (C.X k) := rfl
    omega
  rw [HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset C
      (Finset.range (N + 1)) hsuppH,
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset C
      (Finset.range (N + 1)) hsuppX]
  simpa using hpart

/-- The dual cochain complex `C*` of a `ZMod 3` chain complex `C`, with `(C*)^k = Dual (C_k)` and
    coboundary `d^i = (∂_{i+1})*`. -/
def dualCochainComplex (C : ChainComplex (ModuleCat.{0} (ZMod 3)) ℕ) :
    CochainComplex (ModuleCat.{0} (ZMod 3)) ℕ where
  X k := ModuleCat.of (ZMod 3) (Module.Dual (ZMod 3) (C.X k))
  d i j := ModuleCat.ofHom (C.d j i).hom.dualMap
  shape i j hij := by
    have hji : ¬ (ComplexShape.down ℕ).Rel j i := by
      simpa [ComplexShape.up_Rel, ComplexShape.down_Rel] using hij
    have h0 : C.d j i = 0 := C.shape j i hji
    have hhom : (C.d j i).hom = 0 := congr_arg ModuleCat.Hom.hom h0
    apply ModuleCat.hom_ext
    ext φ x
    simp [LinearMap.dualMap_apply, hhom]
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    ext φ x
    have h0 : C.d k j ≫ C.d j i = 0 := C.d_comp_d k j i
    have hx : (C.d j i).hom ((C.d k j).hom x) = 0 := by
      have h := congr_arg (fun m : C.X k ⟶ C.X i => m.hom x) h0
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] using h
    change φ ((C.d j i).hom ((C.d k j).hom x)) = 0
    rw [hx, map_zero]

private lemma dualCochainComplex_finrank_homology
    (C : ChainComplex (ModuleCat.{0} (ZMod 3)) ℕ)
    (hfin : ∀ k, FiniteDimensional (ZMod 3) (C.X k)) (k : ℕ) :
    Module.finrank (ZMod 3) ((dualCochainComplex C).homology k) =
      Module.finrank (ZMod 3) (C.homology k) := by
  have hfinD : FiniteDimensional (ZMod 3) ((dualCochainComplex C).X k) := by
    have := hfin k
    exact inferInstanceAs (FiniteDimensional (ZMod 3) (Module.Dual (ZMod 3) (C.X k)))
  have hC := shortComplex_finrank_homology (C.sc k) (hfin k)
  have hD := shortComplex_finrank_homology ((dualCochainComplex C).sc k) hfinD
  have hX : Module.finrank (ZMod 3) ((dualCochainComplex C).sc k).X₂ =
      Module.finrank (ZMod 3) (C.sc k).X₂ := by
    change Module.finrank (ZMod 3) (Module.Dual (ZMod 3) (C.X k)) =
      Module.finrank (ZMod 3) (C.X k)
    exact Subspace.dual_finrank_eq
  have hDf :
      Module.finrank (ZMod 3) (LinearMap.range ((dualCochainComplex C).sc k).f.hom) =
      Module.finrank (ZMod 3) (LinearMap.range (C.sc k).g.hom) := by
    cases k with
    | zero =>
      have h1 : (dualCochainComplex C).d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
        (dualCochainComplex C).shape _ 0 (by rw [CochainComplex.prev_nat_zero]; simp [ComplexShape.up_Rel])
      have h2 : C.d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
        C.shape 0 _ (by rw [ChainComplex.next_nat_zero]; simp [ComplexShape.down_Rel])
      have hh1 : ((dualCochainComplex C).d ((ComplexShape.up ℕ).prev 0) 0).hom = 0 :=
        congr_arg ModuleCat.Hom.hom h1
      have hh2 : (C.d 0 ((ComplexShape.down ℕ).next 0)).hom = 0 :=
        congr_arg ModuleCat.Hom.hom h2
      change Module.finrank (ZMod 3) (LinearMap.range ((dualCochainComplex C).d ((ComplexShape.up ℕ).prev 0) 0).hom) =
        Module.finrank (ZMod 3) (LinearMap.range (C.d 0 ((ComplexShape.down ℕ).next 0)).hom)
      rw [hh1, hh2, LinearMap.range_zero, LinearMap.range_zero, finrank_bot, finrank_bot]
    | succ n =>
      calc
        Module.finrank (ZMod 3) (LinearMap.range ((dualCochainComplex C).sc (n + 1)).f.hom)
            = Module.finrank (ZMod 3) (LinearMap.range ((dualCochainComplex C).d n (n + 1)).hom) :=
              finrank_range_d_congr (dualCochainComplex C) (CochainComplex.prev_nat_succ n) rfl
        _ = Module.finrank (ZMod 3) (LinearMap.range (C.d (n + 1) n).hom) :=
              LinearMap.finrank_range_dualMap_eq_finrank_range (C.d (n + 1) n).hom
        _ = Module.finrank (ZMod 3) (LinearMap.range (C.sc (n + 1)).g.hom) :=
              (finrank_range_d_congr C rfl (ChainComplex.next_nat_succ n)).symm
  have hDg :
      Module.finrank (ZMod 3) (LinearMap.range ((dualCochainComplex C).sc k).g.hom) =
      Module.finrank (ZMod 3) (LinearMap.range (C.sc k).f.hom) := by
    calc
      Module.finrank (ZMod 3) (LinearMap.range ((dualCochainComplex C).sc k).g.hom)
          = Module.finrank (ZMod 3) (LinearMap.range ((dualCochainComplex C).d k (k + 1)).hom) :=
            finrank_range_d_congr (dualCochainComplex C) rfl (CochainComplex.next ℕ k)
      _ = Module.finrank (ZMod 3) (LinearMap.range (C.d (k + 1) k).hom) :=
            LinearMap.finrank_range_dualMap_eq_finrank_range (C.d (k + 1) k).hom
      _ = Module.finrank (ZMod 3) (LinearMap.range (C.sc k).f.hom) :=
            (finrank_range_d_congr C (ChainComplex.prev ℕ k) rfl).symm
  change Module.finrank (ZMod 3) ((dualCochainComplex C).sc k).homology =
    Module.finrank (ZMod 3) (C.sc k).homology
  omega

/-- Coordinate support `{i | v i ≠ 0}` of a `ZMod 3` chain vector. -/
def vecSupport {n : ℕ} (v : Fin n → ZMod 3) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Hamming weight `|supp(v)|` of a `ZMod 3` chain vector. -/
def hammingWeight {n : ℕ} (v : Fin n → ZMod 3) : ℕ :=
  (vecSupport v).card

/-- Standard bilinear pairing `⟨u, v⟩ = ∑ i, u i * v i` on `Fin n → ZMod 3`. -/
def zmod3Dot {n : ℕ} (u v : Fin n → ZMod 3) : ZMod 3 :=
  ∑ i : Fin n, u i * v i

/-- Check neighborhood `N(S) = {j | ∃ e ∈ S, (∂₂ e_e)_j ≠ 0}` of a qutrit subset `S ⊆ Fin n₂`. -/
def checkNeighborhood {n₂ n₁ : ℕ}
    (d2 : (Fin n₂ → ZMod 3) →ₗ[ZMod 3] (Fin n₁ → ZMod 3)) (S : Finset (Fin n₂)) : Finset (Fin n₁) :=
  Finset.univ.filter (fun j => ∃ e ∈ S, d2 (Pi.single e (1 : ZMod 3)) j ≠ 0)

/-- Column weight (number of incident checks) of coordinate `e : Fin n₂` under `∂₂`. -/
def colWeight {n₂ n₁ : ℕ}
    (d2 : (Fin n₂ → ZMod 3) →ₗ[ZMod 3] (Fin n₁ → ZMod 3)) (e : Fin n₂) : ℕ :=
  hammingWeight (d2 (Pi.single e (1 : ZMod 3)))

/-- Package any 3-term `ZMod 3` CSS complex `C_3 --∂₃--> C_2 --∂₂--> C_1` (`∂₂ ∘ₗ ∂₃ = 0`) as a
    genuine Mathlib `ChainComplex (ModuleCat.{0} (ZMod 3)) ℕ`. -/
def cssChainComplex {n₃ n₂ n₁ : ℕ}
    (d3 : (Fin n₃ → ZMod 3) →ₗ[ZMod 3] (Fin n₂ → ZMod 3))
    (d2 : (Fin n₂ → ZMod 3) →ₗ[ZMod 3] (Fin n₁ → ZMod 3))
    (hcomp : d2.comp d3 = 0) :
    ChainComplex (ModuleCat.{0} (ZMod 3)) ℕ where
  X
    | 3 => ModuleCat.of (ZMod 3) (Fin n₃ → ZMod 3)
    | 2 => ModuleCat.of (ZMod 3) (Fin n₂ → ZMod 3)
    | 1 => ModuleCat.of (ZMod 3) (Fin n₁ → ZMod 3)
    | _ => ModuleCat.of (ZMod 3) PUnit
  d
    | 3, 2 => ModuleCat.ofHom d3
    | 2, 1 => ModuleCat.ofHom d2
    | _, _ => 0
  shape i j hij := by
    match i, j with
    | 3, 2 => exact (hij rfl).elim
    | 2, 1 => exact (hij rfl).elim
    | 3, 0 | 3, 1 | 3, 3 | 3, _ + 4
    | 2, 0 | 2, 2 | 2, _ + 3
    | 0, _ | 1, _ | _ + 4, _ => rfl
  d_comp_d' i j k _ _ := by
    match i, j, k with
    | 3, 2, 1 => exact ModuleCat.hom_ext hcomp
    | 3, 2, 0 | 3, 2, _ + 2
    | 3, 0, _ | 3, 1, _ | 3, 3, _ | 3, _ + 4, _
    | 2, 1, _ | 2, 0, _ | 2, 2, _ | 2, _ + 3, _
    | 0, _, _ | 1, _, _ | _ + 4, _, _ => simp

private lemma zmod3_vec_eq_sum_single {n : ℕ} (v : Fin n → ZMod 3) :
    v = ∑ e : Fin n, v e • Pi.single e (1 : ZMod 3) := by
  ext i
  simp [Pi.single_apply]

private lemma unique_neighbor_expansion_zmod3 {n₂ n₁ : ℕ}
    (d2 : (Fin n₂ → ZMod 3) →ₗ[ZMod 3] (Fin n₁ → ZMod 3)) (dmax : ℕ)
    (hdeg : ∀ e : Fin n₂, colWeight d2 e ≤ dmax) (x : Fin n₂ → ZMod 3) :
    2 * (checkNeighborhood d2 (vecSupport x)).card ≤
      hammingWeight (d2 x) + dmax * hammingWeight x := by
  let S := vecSupport x
  let N := checkNeighborhood d2 S
  let inc : Fin n₂ → Fin n₁ → Prop := fun e j => d2 (Pi.single e (1 : ZMod 3)) j ≠ 0
  let E : Finset (Fin n₂ × Fin n₁) := (S ×ˢ N).filter (fun p => inc p.1 p.2)
  have hE_upper : E.card ≤ dmax * S.card := by
    have hcard :
        E.card = ∑ e ∈ S, (N.filter (fun j => inc e j)).card := by
      have hE' : E.card = ∑ p ∈ S ×ˢ N, (if inc p.1 p.2 then 1 else 0) := by
        rw [Finset.card_filter]
      rw [hE', Finset.sum_product]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.card_filter]
    rw [hcard]
    calc
      ∑ e ∈ S, (N.filter (fun j => inc e j)).card
          ≤ ∑ e ∈ S, colWeight d2 e := by
            refine Finset.sum_le_sum fun e _ => ?_
            unfold colWeight hammingWeight
            refine Finset.card_le_card fun j hj => ?_
            simp only [Finset.mem_filter] at hj
            simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hj.2
      _ ≤ ∑ _e ∈ S, dmax := Finset.sum_le_sum fun e _ => hdeg e
      _ = dmax * S.card := by simp [mul_comm]
  let U : Finset (Fin n₁) := N.filter (fun j => (S.filter (fun e => inc e j)).card = 1)
  have hE_lower : 2 * N.card ≤ E.card + U.card := by
    have hcard :
        E.card = ∑ j ∈ N, (S.filter (fun e => inc e j)).card := by
      have hE' : E.card = ∑ p ∈ S ×ˢ N, (if inc p.1 p.2 then 1 else 0) := by
        rw [Finset.card_filter]
      rw [hE', Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_filter]
    have hU : U.card = ∑ j ∈ N, if (S.filter (fun e => inc e j)).card = 1 then 1 else 0 := by
      rw [Finset.card_filter]
    have h2N : 2 * N.card = ∑ _j ∈ N, 2 := by simp [mul_comm]
    rw [h2N, hcard, hU, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_pos : 1 ≤ (S.filter (fun e => inc e j)).card := by
      simp only [N, checkNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨e, heS, heinc⟩ := hj
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, heinc⟩⟩
    split_ifs with h1 <;> omega
  have hU_sub : U ⊆ vecSupport (d2 x) := by
    intro j hj
    simp only [U, Finset.mem_filter] at hj
    obtain ⟨_, hcard1⟩ := hj
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard1
    have he₀_mem : e₀ ∈ S.filter (fun e => inc e j) := by rw [he₀]; simp
    simp only [Finset.mem_filter] at he₀_mem
    have hxe₀ : x e₀ ≠ 0 := by
      simpa [S, vecSupport] using he₀_mem.1
    have hval : d2 x j = x e₀ * d2 (Pi.single e₀ (1 : ZMod 3)) j := by
      conv_lhs => rw [zmod3_vec_eq_sum_single x]
      rw [map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e _ hne
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hxe : x e = 0
        · simp [hxe]
        · have heS : e ∈ S := by simp [S, vecSupport, hxe]
          by_contra hmul_ne
          have hinc : inc e j := right_ne_zero_of_mul hmul_ne
          have hmem : e ∈ S.filter (fun e' => inc e' j) := Finset.mem_filter.mpr ⟨heS, hinc⟩
          rw [he₀, Finset.mem_singleton] at hmem
          exact hne hmem
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, hval]
    exact mul_ne_zero hxe₀ he₀_mem.2
  have hU_le : U.card ≤ hammingWeight (d2 x) := Finset.card_le_card hU_sub
  change 2 * N.card ≤ hammingWeight (d2 x) + dmax * S.card
  omega

private lemma exists_dual_cocycle_pairing {n₃ n₂ : ℕ}
    (d3 : (Fin n₃ → ZMod 3) →ₗ[ZMod 3] (Fin n₂ → ZMod 3))
    {z : Fin n₂ → ZMod 3} (hz : z ∉ LinearMap.range d3) :
    ∃ c : Fin n₂ → ZMod 3,
      (∀ x : Fin n₃ → ZMod 3, zmod3Dot c (d3 x) = 0) ∧
      zmod3Dot c z ≠ 0 ∧
      (∀ b ∈ LinearMap.range d3,
        zmod3Dot c (z + b) = zmod3Dot c z ∧
        (vecSupport c ∩ vecSupport (z + b)).Nonempty) := by
  have hex :
      ∃ φ : Module.Dual (ZMod 3) (Fin n₂ → ZMod 3),
        φ ∈ (LinearMap.range d3).dualAnnihilator ∧ φ z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmem : z ∈ LinearMap.range d3 :=
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range d3) z).mp hall
    exact hz hmem
  obtain ⟨φ, hφ_ann, hφz⟩ := hex
  let c : Fin n₂ → ZMod 3 := fun i => φ (Pi.single i (1 : ZMod 3))
  have hφ_eq : ∀ v : Fin n₂ → ZMod 3, φ v = zmod3Dot c v := by
    intro v
    conv_lhs => rw [zmod3_vec_eq_sum_single v]
    simp only [map_sum, map_smul, smul_eq_mul, zmod3Dot, c, mul_comm]
  have hcz : zmod3Dot c z ≠ 0 := by rwa [← hφ_eq]
  have hcd3 : ∀ x : Fin n₃ → ZMod 3, zmod3Dot c (d3 x) = 0 := by
    intro x
    rw [← hφ_eq]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ_ann (d3 x) ⟨x, rfl⟩
  refine ⟨c, hcd3, hcz, ?_⟩
  intro b hb
  obtain ⟨x, rfl⟩ := hb
  have hadd : zmod3Dot c (z + d3 x) = zmod3Dot c z := by
    unfold zmod3Dot
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    change zmod3Dot c z + zmod3Dot c (d3 x) = zmod3Dot c z
    rw [hcd3 x, add_zero]
  refine ⟨hadd, ?_⟩
  have hne : zmod3Dot c (z + d3 x) ≠ 0 := hadd ▸ hcz
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨i, Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hi⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hi⟩⟩⟩

private lemma zmod3_minimal_rep_packing {n₃ n₂ : ℕ}
    (d3 : (Fin n₃ → ZMod 3) →ₗ[ZMod 3] (Fin n₂ → ZMod 3))
    (z : Fin n₂ → ZMod 3) :
    ∃ z₀ : Fin n₂ → ZMod 3,
      (z₀ - z ∈ LinearMap.range d3) ∧
      (∀ b ∈ LinearMap.range d3, hammingWeight z₀ ≤ hammingWeight (z + b)) ∧
      (∀ b ∈ LinearMap.range d3, 3 * (vecSupport z₀ ∩ vecSupport b).card ≤ 2 * hammingWeight b) := by
  classical
  let S : Set ℕ := {w | ∃ b ∈ LinearMap.range d3, hammingWeight (z + b) = w}
  have hSne : S.Nonempty := ⟨hammingWeight (z + 0), 0, Submodule.zero_mem _, rfl⟩
  let w₀ := Nat.find hSne
  obtain ⟨b₀, hb₀_mem, hb₀_wt⟩ := Nat.find_spec hSne
  let z₀ := z + b₀
  have hmin : ∀ b ∈ LinearMap.range d3, hammingWeight z₀ ≤ hammingWeight (z + b) := by
    intro b hb
    change hammingWeight (z + b₀) ≤ hammingWeight (z + b)
    rw [hb₀_wt]
    exact Nat.find_min' hSne ⟨b, hb, rfl⟩
  have hmin₀ : ∀ b ∈ LinearMap.range d3, hammingWeight z₀ ≤ hammingWeight (z₀ + b) := by
    intro b hb
    have hmem : b₀ + b ∈ LinearMap.range d3 := Submodule.add_mem _ hb₀_mem hb
    simpa [z₀, add_assoc] using hmin (b₀ + b) hmem
  refine ⟨z₀, by simpa [z₀] using hb₀_mem, hmin, ?_⟩
  intro b hb
  let B := vecSupport b
  let S₀ := B.filter (fun i => z₀ i = 0)
  let S₁ := B.filter (fun i => z₀ i = b i)
  let S₂ := B.filter (fun i => z₀ i = -b i)
  have hzmod3_dich : ∀ a c : ZMod 3, a ≠ 0 → c ≠ 0 → c = a ∨ c = -a := by
    decide
  have hpart_inter : vecSupport z₀ ∩ B = S₁ ∪ S₂ := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_union, S₁, S₂, Finset.mem_filter, B, vecSupport,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz₀, hbi⟩
      rcases hzmod3_dich (b i) (z₀ i) hbi hz₀ with h | h
      · exact Or.inl ⟨hbi, h⟩
      · exact Or.inr ⟨hbi, h⟩
    · rintro (⟨hbi, h⟩ | ⟨hbi, h⟩)
      · exact ⟨h ▸ hbi, hbi⟩
      · exact ⟨h ▸ neg_ne_zero.mpr hbi, hbi⟩
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_filter, B, vecSupport, Finset.mem_univ, true_and] at hi1 hi2
    have heq : b i = -b i := hi1.2.symm.trans hi2.2
    have hcontra : ∀ x : ZMod 3, x ≠ 0 → x ≠ -x := by decide
    exact hcontra (b i) hi1.1 heq
  have hpartB : B = S₀ ∪ (S₁ ∪ S₂) := by
    ext i
    simp only [Finset.mem_union, S₀, S₁, S₂, Finset.mem_filter, B, vecSupport, Finset.mem_univ,
      true_and]
    constructor
    · intro hbi
      by_cases hz₀ : z₀ i = 0
      · exact Or.inl ⟨hbi, hz₀⟩
      · rcases hzmod3_dich (b i) (z₀ i) hbi hz₀ with h | h
        · exact Or.inr (Or.inl ⟨hbi, h⟩)
        · exact Or.inr (Or.inr ⟨hbi, h⟩)
    · rintro (⟨hbi, _⟩ | ⟨hbi, _⟩ | ⟨hbi, _⟩) <;> exact hbi
  have hdisj0 : Disjoint S₀ (S₁ ∪ S₂) := by
    rw [Finset.disjoint_left]
    intro i hi0 hi12
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, B, vecSupport, Finset.mem_univ,
      true_and] at hi0 hi12
    rcases hi12 with ⟨hbi, h⟩ | ⟨hbi, h⟩
    · exact hbi (h.symm.trans hi0.2)
    · exact hbi (neg_eq_zero.mp (h.symm.trans hi0.2))
  have hBcard : B.card = S₀.card + S₁.card + S₂.card := by
    conv_lhs => rw [hpartB]
    rw [Finset.card_union_of_disjoint hdisj0, Finset.card_union_of_disjoint hdisj12, add_assoc]
  have hinterCard : (vecSupport z₀ ∩ B).card = S₁.card + S₂.card := by
    rw [hpart_inter, Finset.card_union_of_disjoint hdisj12]
  have hwt_sub : hammingWeight (z₀ - b) + S₁.card = hammingWeight z₀ + S₀.card := by
    have hL :
        (Finset.univ.filter (fun i => (z₀ - b) i ≠ 0)).card + S₁.card =
        ∑ i : Fin n₂, ((if (z₀ - b) i ≠ 0 then 1 else 0) + (if i ∈ S₁ then 1 else 0)) := by
      rw [Finset.sum_add_distrib, Finset.card_filter, Finset.sum_boole]
      simp
    have hR :
        (Finset.univ.filter (fun i => z₀ i ≠ 0)).card + S₀.card =
        ∑ i : Fin n₂, ((if z₀ i ≠ 0 then 1 else 0) + (if i ∈ S₀ then 1 else 0)) := by
      rw [Finset.sum_add_distrib, Finset.card_filter, Finset.sum_boole]
      simp
    change (Finset.univ.filter (fun i => (z₀ - b) i ≠ 0)).card + S₁.card =
      (Finset.univ.filter (fun i => z₀ i ≠ 0)).card + S₀.card
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [S₁, S₀, B, vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply]
    have hpt : ∀ x y : ZMod 3,
        (if x - y ≠ 0 then (1 : ℕ) else 0) + (if y ≠ 0 ∧ x = y then 1 else 0) =
        (if x ≠ 0 then 1 else 0) + (if y ≠ 0 ∧ x = 0 then 1 else 0) := by
      decide
    exact hpt (z₀ i) (b i)
  have hwt_add : hammingWeight (z₀ + b) + S₂.card = hammingWeight z₀ + S₀.card := by
    have hL :
        (Finset.univ.filter (fun i => (z₀ + b) i ≠ 0)).card + S₂.card =
        ∑ i : Fin n₂, ((if (z₀ + b) i ≠ 0 then 1 else 0) + (if i ∈ S₂ then 1 else 0)) := by
      rw [Finset.sum_add_distrib, Finset.card_filter, Finset.sum_boole]
      simp
    have hR :
        (Finset.univ.filter (fun i => z₀ i ≠ 0)).card + S₀.card =
        ∑ i : Fin n₂, ((if z₀ i ≠ 0 then 1 else 0) + (if i ∈ S₀ then 1 else 0)) := by
      rw [Finset.sum_add_distrib, Finset.card_filter, Finset.sum_boole]
      simp
    change (Finset.univ.filter (fun i => (z₀ + b) i ≠ 0)).card + S₂.card =
      (Finset.univ.filter (fun i => z₀ i ≠ 0)).card + S₀.card
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [S₂, S₀, B, vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
    have hpt : ∀ x y : ZMod 3,
        (if x + y ≠ 0 then (1 : ℕ) else 0) + (if y ≠ 0 ∧ x = -y then 1 else 0) =
        (if x ≠ 0 then 1 else 0) + (if y ≠ 0 ∧ x = 0 then 1 else 0) := by
      decide
    exact hpt (z₀ i) (b i)
  have hle1 : hammingWeight z₀ ≤ hammingWeight (z₀ - b) := by
    simpa [sub_eq_add_neg] using hmin₀ (-b) (Submodule.neg_mem _ hb)
  have hle2 : hammingWeight z₀ ≤ hammingWeight (z₀ + b) := hmin₀ b hb
  change 3 * (vecSupport z₀ ∩ B).card ≤ 2 * B.card
  omega

/-- **Theorem 3 (`ZMod 3` Chain Complex Homology, Euler-Poincaré, Dual Cochain Duality, and Unconditional qLDPC Distance Lower Bounds)**:
    1. **Exact Euler-Poincaré Identity**: For every bounded finite-dimensional chain complex
       `C : ChainComplex (ModuleCat.{0} (ZMod 3)) ℕ` (`dim C_k = 0` for `k > N`),
       `∑_{k=0}^N (-1)^k dim H_k(C) = ∑_{k=0}^N (-1)^k dim C_k` and `C.homologyEulerChar = C.eulerChar`.
    2. **Exact Dual Cochain Transposition**: For every finite-dimensional `ZMod 3` chain complex `C`
       and every degree `k : ℕ`, `dim H^k(C*) = dim H_k(C)` for the Mathlib `Module.Dual` cochain
       complex `dualCochainComplex C`.
    3. **Exact `ZMod 3` Unique-Neighbor Expansion**: For every linear map
       `∂₂ : (Fin n₂ → ZMod 3) →ₗ[ZMod 3] (Fin n₁ → ZMod 3)` of column weight `≤ dmax`,
       `2 * |N(supp x)| ≤ |∂₂ x| + dmax * |x|` for all `x`.
    4. **Unconditional Homological qLDPC Code Distance Lower Bounds**: For every 3-term `ZMod 3`
       complex `C_3 --∂₃--> C_2 --∂₂--> C_1` (`∂₂ ∘ₗ ∂₃ = 0`, whose chain complex is packaged in
       `cssChainComplex`) and every nontrivial 2-cycle `z ∈ ker ∂₂ \ range ∂₃`:
       - Exact dual logical cocycle pairing (`∃ c ∈ ker ∂₃ᵀ, ∀ b ∈ range ∂₃, ⟨c, z + b⟩ = ⟨c, z⟩ ≠ 0`),
       - Exact `ZMod 3` `2/3` local-minimality packing (`∃ z₀ ∈ z + range ∂₃` minimal with
         `3 * |supp(z₀) ∩ supp(b)| ≤ 2 * |b|` for all `b ∈ range ∂₃`),
       - Unconditional distance lower bound `α ≤ hammingWeight (z + b)` for every `b ∈ range ∂₃`
         under `(α, ε)`-reduced coboundary expansion (`ε > 0`) OR `dmax`-sparse unique-neighbor
         expansion (`2 * |N(supp x)| > dmax * |x|` on reduced nonzero chains of weight `< α`), and
       - Unconditional overlap lower bound `M ≤ Δ * hammingWeight (z + b)` from any `Δ`-overlap
         family of `M` dual logical 2-cocycles pairing nontrivially with `[z]`. -/
theorem thm_zmod3_chain_complex_homology_and_coboundary_distance_bound :
    (∀ (C : ChainComplex (ModuleCat.{0} (ZMod 3)) ℕ) (N : ℕ),
      (∀ k, FiniteDimensional (ZMod 3) (C.X k)) →
      (∀ k, N < k → Module.finrank (ZMod 3) (C.X k) = 0) →
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank (ZMod 3) (C.homology k) : ℤ) =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank (ZMod 3) (C.X k) : ℤ)) ∧
      C.homologyEulerChar = C.eulerChar) ∧
    (∀ (C : ChainComplex (ModuleCat.{0} (ZMod 3)) ℕ),
      (∀ k, FiniteDimensional (ZMod 3) (C.X k)) →
      ∀ k : ℕ,
        Module.finrank (ZMod 3) ((dualCochainComplex C).homology k) =
          Module.finrank (ZMod 3) (C.homology k)) ∧
    (∀ {n₂ n₁ : ℕ} (d2 : (Fin n₂ → ZMod 3) →ₗ[ZMod 3] (Fin n₁ → ZMod 3)) (dmax : ℕ),
      (∀ e : Fin n₂, colWeight d2 e ≤ dmax) →
      ∀ x : Fin n₂ → ZMod 3,
        2 * (checkNeighborhood d2 (vecSupport x)).card ≤
          hammingWeight (d2 x) + dmax * hammingWeight x) ∧
    (∀ {n₃ n₂ n₁ : ℕ}
      (d3 : (Fin n₃ → ZMod 3) →ₗ[ZMod 3] (Fin n₂ → ZMod 3))
      (d2 : (Fin n₂ → ZMod 3) →ₗ[ZMod 3] (Fin n₁ → ZMod 3))
      (_hcomp : d2.comp d3 = 0)
      (z : Fin n₂ → ZMod 3),
      z ∈ LinearMap.ker d2 → z ∉ LinearMap.range d3 →
      (∃ c : Fin n₂ → ZMod 3,
        (∀ x : Fin n₃ → ZMod 3, zmod3Dot c (d3 x) = 0) ∧
        zmod3Dot c z ≠ 0 ∧
        (∀ b ∈ LinearMap.range d3,
          zmod3Dot c (z + b) = zmod3Dot c z ∧
          (vecSupport c ∩ vecSupport (z + b)).Nonempty)) ∧
      (∃ z₀ : Fin n₂ → ZMod 3,
        z₀ - z ∈ LinearMap.range d3 ∧
        (∀ b ∈ LinearMap.range d3, hammingWeight z₀ ≤ hammingWeight (z + b)) ∧
        (∀ b ∈ LinearMap.range d3, 3 * (vecSupport z₀ ∩ vecSupport b).card ≤ 2 * hammingWeight b)) ∧
      (∀ (α : ℕ) (ε : ℝ), 0 < ε →
        (∀ x : Fin n₂ → ZMod 3,
          0 < hammingWeight x → hammingWeight x < α →
          (∀ b ∈ LinearMap.range d3, hammingWeight x ≤ hammingWeight (x + b)) →
          ε * (hammingWeight x : ℝ) ≤ (hammingWeight (d2 x) : ℝ)) →
        ∀ b ∈ LinearMap.range d3, α ≤ hammingWeight (z + b)) ∧
      (∀ (α dmax : ℕ),
        (∀ e : Fin n₂, colWeight d2 e ≤ dmax) →
        (∀ x : Fin n₂ → ZMod 3,
          0 < hammingWeight x → hammingWeight x < α →
          (∀ b ∈ LinearMap.range d3, hammingWeight x ≤ hammingWeight (x + b)) →
          dmax * hammingWeight x < 2 * (checkNeighborhood d2 (vecSupport x)).card) →
        ∀ b ∈ LinearMap.range d3, α ≤ hammingWeight (z + b)) ∧
      (∀ {M : ℕ} (Δ : ℕ) (c : Fin M → (Fin n₂ → ZMod 3)),
        (∀ j : Fin M, ∀ x : Fin n₃ → ZMod 3, zmod3Dot (c j) (d3 x) = 0) →
        (∀ j : Fin M, zmod3Dot (c j) z ≠ 0) →
        (∀ e : Fin n₂, (Finset.univ.filter (fun j : Fin M => c j e ≠ 0)).card ≤ Δ) →
        ∀ b ∈ LinearMap.range d3, M ≤ Δ * hammingWeight (z + b))) := by
  refine ⟨fun C N hfin hbdd => chainComplex_euler_poincare C N hfin hbdd,
    fun C hfin k => dualCochainComplex_finrank_homology C hfin k,
    fun d2 dmax hdeg x => unique_neighbor_expansion_zmod3 d2 dmax hdeg x, ?_⟩
  intro n₃ n₂ n₁ d3 d2 hcomp z hz_ker hz_nmem
  obtain ⟨z₀, hz₀_diff, hz₀_min, hz₀_pack⟩ := zmod3_minimal_rep_packing d3 z
  have hz₀_ker : d2 z₀ = 0 := by
    obtain ⟨x, hx⟩ := hz₀_diff
    have hz₀_eq : z₀ = z + d3 x := eq_add_of_sub_eq' hx.symm
    have hcomp_x : d2 (d3 x) = 0 := by
      have := congr_arg (fun f : (Fin n₃ → ZMod 3) →ₗ[ZMod 3] (Fin n₁ → ZMod 3) => f x) hcomp
      simpa using this
    have hz_eq : d2 z = 0 := hz_ker
    rw [hz₀_eq, map_add, hz_eq, hcomp_x, add_zero]
  have hz₀_pos : 0 < hammingWeight z₀ := by
    by_contra h0
    have hwt0 : hammingWeight z₀ = 0 := by omega
    have hz₀_zero : z₀ = 0 := by
      ext i
      by_contra hi
      have hmem : i ∈ vecSupport z₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hpos : 0 < hammingWeight z₀ := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    rw [hz₀_zero, zero_sub] at hz₀_diff
    exact hz_nmem (by simpa using Submodule.neg_mem _ hz₀_diff)
  have hz₀_loc : ∀ b ∈ LinearMap.range d3, hammingWeight z₀ ≤ hammingWeight (z₀ + b) := by
    intro b hb
    obtain ⟨x, hx⟩ := hz₀_diff
    have hz₀_eq : z₀ = z + d3 x := eq_add_of_sub_eq' hx.symm
    have hmem : d3 x + b ∈ LinearMap.range d3 := Submodule.add_mem _ ⟨x, rfl⟩ hb
    simpa [hz₀_eq, add_assoc] using hz₀_min (d3 x + b) hmem
  refine ⟨exists_dual_cocycle_pairing d3 hz_nmem, ⟨z₀, hz₀_diff, hz₀_min, hz₀_pack⟩, ?_, ?_, ?_⟩
  · intro α ε hε hexp b hb
    have hge : α ≤ hammingWeight z₀ := by
      by_contra hlt
      push Not at hlt
      have hbound := hexp z₀ hz₀_pos hlt hz₀_loc
      have hwt_d2 : hammingWeight (d2 z₀) = 0 := by
        rw [hz₀_ker]
        simp [hammingWeight, vecSupport]
      rw [hwt_d2, Nat.cast_zero] at hbound
      have hz₀_r : (0 : ℝ) < (hammingWeight z₀ : ℝ) := Nat.cast_pos.mpr hz₀_pos
      linarith [mul_pos hε hz₀_r]
    exact le_trans hge (hz₀_min b hb)
  · intro α dmax hdeg hexp b hb
    have hge : α ≤ hammingWeight z₀ := by
      by_contra hlt
      push Not at hlt
      have hstrict := hexp z₀ hz₀_pos hlt hz₀_loc
      have hun := unique_neighbor_expansion_zmod3 d2 dmax hdeg z₀
      have hwt_d2 : hammingWeight (d2 z₀) = 0 := by
        rw [hz₀_ker]
        simp [hammingWeight, vecSupport]
      rw [hwt_d2, zero_add] at hun
      omega
    exact le_trans hge (hz₀_min b hb)
  · intro M Δ c hcd3 hcz hcov b hb
    obtain ⟨x, rfl⟩ := hb
    let S := vecSupport (z + d3 x)
    have hhit : ∀ j : Fin M, ∃ e ∈ S, c j e ≠ 0 := by
      intro j
      have hadd : zmod3Dot (c j) (z + d3 x) = zmod3Dot (c j) z := by
        unfold zmod3Dot
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        change zmod3Dot (c j) z + zmod3Dot (c j) (d3 x) = zmod3Dot (c j) z
        rw [hcd3 j x, add_zero]
      have hne : zmod3Dot (c j) (z + d3 x) ≠ 0 := hadd ▸ hcz j
      obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul he⟩,
        left_ne_zero_of_mul he⟩
    let E : Finset (Fin M × Fin n₂) := (Finset.univ ×ˢ S).filter (fun p => c p.1 p.2 ≠ 0)
    have hE_ge : M ≤ E.card := by
      have hcard :
          E.card = ∑ j : Fin M, (S.filter (fun e => c j e ≠ 0)).card := by
        have hE' : E.card = ∑ p ∈ Finset.univ ×ˢ S, (if c p.1 p.2 ≠ 0 then 1 else 0) := by
          rw [Finset.card_filter]
        rw [hE', Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_filter]
      rw [hcard]
      calc
        M = ∑ _j : Fin M, 1 := by simp
        _ ≤ ∑ j : Fin M, (S.filter (fun e => c j e ≠ 0)).card := by
            refine Finset.sum_le_sum fun j _ => ?_
            obtain ⟨e, heS, hce⟩ := hhit j
            exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hce⟩⟩
    have hE_le : E.card ≤ Δ * S.card := by
      have hcard :
          E.card = ∑ e ∈ S, (Finset.univ.filter (fun j : Fin M => c j e ≠ 0)).card := by
        have hE' : E.card = ∑ p ∈ Finset.univ ×ˢ S, (if c p.1 p.2 ≠ 0 then 1 else 0) := by
          rw [Finset.card_filter]
        rw [hE', Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.card_filter]
      rw [hcard]
      calc
        ∑ e ∈ S, (Finset.univ.filter (fun j : Fin M => c j e ≠ 0)).card
            ≤ ∑ _e ∈ S, Δ := Finset.sum_le_sum fun e _ => hcov e
        _ = Δ * S.card := by simp [mul_comm]
    change M ≤ Δ * S.card
    omega

/-! ## Section 4: `D_4` Order-3 Outer Triality Automorphism on `𝔰𝔬(8)` and Cyclic Weight-Lattice Permutation -/

/-- Exact Cayley-Dickson octonion multiplication `(p, q) * (r, s) = (p r - s̄ q, s p + q r̄)` on `Fin 8 → ℂ`. -/
def octMul (x y : Fin 8 → ℂ) : Fin 8 → ℂ
  | 0 => x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 - x 4 * y 4 - x 5 * y 5 - x 6 * y 6 - x 7 * y 7
  | 1 => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 + x 4 * y 5 - x 5 * y 4 - x 6 * y 7 + x 7 * y 6
  | 2 => x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1 + x 4 * y 6 + x 5 * y 7 - x 6 * y 4 - x 7 * y 5
  | 3 => x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 + x 4 * y 7 - x 5 * y 6 + x 6 * y 5 - x 7 * y 4
  | 4 => x 0 * y 4 - x 1 * y 5 - x 2 * y 6 - x 3 * y 7 + x 4 * y 0 + x 5 * y 1 + x 6 * y 2 + x 7 * y 3
  | 5 => x 0 * y 5 + x 1 * y 4 - x 2 * y 7 + x 3 * y 6 - x 4 * y 1 + x 5 * y 0 - x 6 * y 3 + x 7 * y 2
  | 6 => x 0 * y 6 + x 1 * y 7 + x 2 * y 4 - x 3 * y 5 - x 4 * y 2 + x 5 * y 3 + x 6 * y 0 - x 7 * y 1
  | 7 => x 0 * y 7 - x 1 * y 6 + x 2 * y 5 + x 3 * y 4 - x 4 * y 3 - x 5 * y 2 + x 6 * y 1 + x 7 * y 0

/-- Left octonion multiplication matrix `L_{e_a}` (`y ↦ e_a * y`). -/
def octLeft (a : Fin 8) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => octMul (stdBasis 8 a) (stdBasis 8 j) i

/-- Right octonion multiplication matrix `R_{e_a}` (`y ↦ y * e_a`). -/
def octRight (a : Fin 8) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => octMul (stdBasis 8 j) (stdBasis 8 a) i

private lemma octMul_bilinear_identity (x y u v : Fin 8 → ℂ) :
    ∑ i : Fin 8, (octMul x u i * octMul y v i + octMul y u i * octMul x v i) =
      2 * (∑ a : Fin 8, x a * y a) * (∑ b : Fin 8, u b * v b) := by
  simp only [Fin.sum_univ_eight, octMul]
  ring

private lemma octLeft_cliff_upper (a b : Fin 8) :
    (octLeft a)ᵀ * octLeft b + (octLeft b)ᵀ * octLeft a =
      (if a = b then (2 : ℂ) else 0) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, octLeft, Matrix.of_apply, ← Finset.sum_add_distrib]
  have h := octMul_bilinear_identity (stdBasis 8 a) (stdBasis 8 b) (stdBasis 8 i) (stdBasis 8 j)
  have hL :
      (∑ k : Fin 8,
        (octMul (stdBasis 8 a) (stdBasis 8 i) k * octMul (stdBasis 8 b) (stdBasis 8 j) k +
         octMul (stdBasis 8 b) (stdBasis 8 i) k * octMul (stdBasis 8 a) (stdBasis 8 j) k)) =
      2 * (∑ c : Fin 8, stdBasis 8 a c * stdBasis 8 b c) *
          (∑ d : Fin 8, stdBasis 8 i d * stdBasis 8 j d) := h
  rw [hL]
  have hdot : ∀ p q : Fin 8,
      (∑ c : Fin 8, stdBasis 8 p c * stdBasis 8 q c) = if p = q then (1 : ℂ) else 0 := by
    intro p q
    simp [stdBasis, Pi.single_apply]
    split_ifs <;> simp_all
  rw [hdot a b, hdot i j]
  split_ifs <;> norm_num

private lemma octLeft_orth (a : Fin 8) :
    (octLeft a)ᵀ * octLeft a = 1 ∧ octLeft a * (octLeft a)ᵀ = 1 := by
  have h1 : (2 : ℂ) • ((octLeft a)ᵀ * octLeft a) = (2 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
    have hu := octLeft_cliff_upper a a
    simpa [two_smul] using hu
  have hL : (octLeft a)ᵀ * octLeft a = 1 := by
    have := congr_arg (((1 : ℂ) / 2) • ·) h1
    simpa [smul_smul] using this
  have hdet : IsUnit (octLeft a).det := Matrix.isUnit_det_of_left_inverse hL
  have htr_eq : (octLeft a)ᵀ = (octLeft a)⁻¹ := by
    calc
      (octLeft a)ᵀ = (octLeft a)ᵀ * 1 := (Matrix.mul_one _).symm
      _ = (octLeft a)ᵀ * (octLeft a * (octLeft a)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet]
      _ = ((octLeft a)ᵀ * octLeft a) * (octLeft a)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (octLeft a)⁻¹ := by rw [hL, Matrix.one_mul]
  exact ⟨hL, by rw [htr_eq, Matrix.mul_nonsing_inv _ hdet]⟩

private lemma octLeft_cliff_lower (a b : Fin 8) :
    octLeft a * (octLeft b)ᵀ + octLeft b * (octLeft a)ᵀ =
      (if a = b then (2 : ℂ) else 0) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, (octLeft_orth a).2, two_smul]
  · simp only [hab, ite_false, zero_smul]
    have hu := octLeft_cliff_upper a b
    simp only [hab, ite_false, zero_smul] at hu
    have hmul := congr_arg (fun M => octLeft a * M * (octLeft b)ᵀ) hu
    simp only [mul_add, add_mul, mul_zero, zero_mul] at hmul
    have h1 : octLeft a * ((octLeft a)ᵀ * octLeft b) * (octLeft b)ᵀ =
        octLeft b * (octLeft b)ᵀ := by
      rw [← Matrix.mul_assoc, (octLeft_orth a).2, Matrix.one_mul]
    have h2 : octLeft a * ((octLeft b)ᵀ * octLeft a) * (octLeft b)ᵀ =
        octLeft a * (octLeft b)ᵀ * (octLeft a * (octLeft b)ᵀ) := by
      simp only [Matrix.mul_assoc]
    -- Simpler: conjugate by `octLeft a` on left and `(octLeft a)ᵀ`? Use `octLeft_cliff_upper` directly:
    have hu' : (octLeft a)ᵀ * octLeft b = -((octLeft b)ᵀ * octLeft a) := eq_neg_of_add_eq_zero_left hu
    have hstep := congr_arg (fun M => octLeft a * M * (octLeft a)ᵀ) hu'
    have hL : octLeft a * ((octLeft a)ᵀ * octLeft b) * (octLeft a)ᵀ = octLeft b * (octLeft a)ᵀ := by
      rw [← Matrix.mul_assoc, (octLeft_orth a).2, Matrix.one_mul]
    have hR : octLeft a * (-((octLeft b)ᵀ * octLeft a)) * (octLeft a)ᵀ = -(octLeft a * (octLeft b)ᵀ) := by
      rw [mul_neg, neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, (octLeft_orth a).2, Matrix.mul_one]
    rw [hL, hR] at hstep
    rw [add_comm, hstep, neg_add_cancel]

/-- `16 × 16` real-octonionic block-off-diagonal Clifford generators `Γ_a` for `Cl(8, ℂ)`. -/
def octGamma (a : Fin 8) : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ :=
  Matrix.fromBlocks 0 (octLeft a)ᵀ (octLeft a) 0

/-- Linear generator map `v ↦ ∑_a v_a Γ_a` lifting to the octonionic `Cl(8, ℂ)` representation. -/
def octGammaLin : (Fin 8 → ℂ) →ₗ[ℂ] Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ where
  toFun v := ∑ a : Fin 8, v a • octGamma a
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

/-- Exact octonionic Clifford representation `Cl(8, ℂ) →ₐ[ℂ] M_{16}(ℂ)` splitting on `8_s ⊕ 8_c`. -/
def octCliffRep :
    CliffordAlgebra (stdQuadForm 8) →ₐ[ℂ] Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ :=
  CliffordAlgebra.lift (stdQuadForm 8) ⟨octGammaLin, fun v => by
    have hanticomm : ∀ a b : Fin 8,
        octGamma a * octGamma b + octGamma b * octGamma a =
          (if a = b then (2 : ℂ) else 0) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ) := by
      intro a b
      unfold octGamma
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, octLeft_cliff_upper,
        octLeft_cliff_lower]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    have h2 :
        (2 : ℂ) • (octGammaLin v * octGammaLin v) =
        (2 : ℂ) • algebraMap ℂ (Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ) (stdQuadForm 8 v) := by
      have hexp :
          octGammaLin v * octGammaLin v =
          ∑ a : Fin 8, ∑ b : Fin 8, (v a * v b) • (octGamma a * octGamma b) := by
        unfold octGammaLin
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => smul_mul_smul_comm _ _ _ _
      have hswap :
          octGammaLin v * octGammaLin v =
          ∑ a : Fin 8, ∑ b : Fin 8, (v a * v b) • (octGamma b * octGamma a) := by
        rw [hexp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
      calc
        (2 : ℂ) • (octGammaLin v * octGammaLin v)
            = octGammaLin v * octGammaLin v + octGammaLin v * octGammaLin v := two_smul _ _
        _ = (∑ a : Fin 8, ∑ b : Fin 8, (v a * v b) • (octGamma a * octGamma b)) +
            (∑ a : Fin 8, ∑ b : Fin 8, (v a * v b) • (octGamma b * octGamma a)) := by
              rw [← hexp, ← hswap]
        _ = ∑ a : Fin 8, ∑ b : Fin 8,
              (v a * v b) • (octGamma a * octGamma b + octGamma b * octGamma a) := by
              simp only [← Finset.sum_add_distrib, ← smul_add]
        _ = ∑ a : Fin 8, ∑ b : Fin 8,
              (v a * v b) • ((if a = b then (2 : ℂ) else 0) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                rw [hanticomm]
        _ = ∑ a : Fin 8, (v a * v a) • ((2 : ℂ) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ)) := by
              refine Finset.sum_congr rfl fun a _ => by
                simp only [ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq,
                  Finset.mem_univ, ite_true]
        _ = (2 : ℂ) • algebraMap ℂ (Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ) (stdQuadForm 8 v) := by
              rw [Algebra.algebraMap_eq_smul_one, stdQuadForm_apply, Finset.sum_smul, Finset.smul_sum]
              refine Finset.sum_congr rfl fun a _ => by rw [smul_comm]
    have hinv := congr_arg (((1 : ℂ) / 2) • ·) h2
    simpa [smul_smul] using hinv⟩

/-- The `D_4` triality matrix map `τ(M) = (1/4) ∑_{a,b} M_{ab} L_{e_a}ᵀ L_{e_b}` on `M_8(ℂ)`. -/
def d4TrialityMat (M : Matrix (Fin 8) (Fin 8) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  ((1 : ℂ) / 4) • ∑ a : Fin 8, ∑ b : Fin 8, M a b • ((octLeft a)ᵀ * octLeft b)

/-- Lower chiral block `(1/4) ∑_{a,b} M_{ab} L_{e_a} L_{e_b}ᵀ` of `octCliffRep ∘ spinLieEmbedding 8`. -/
def d4TrialityLowerMat (M : Matrix (Fin 8) (Fin 8) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  ((1 : ℂ) / 4) • ∑ a : Fin 8, ∑ b : Fin 8, M a b • (octLeft a * (octLeft b)ᵀ)

private lemma octCliffRep_cliffGen (a : Fin 8) :
    octCliffRep (cliffGen a) = octGamma a := by
  rw [octCliffRep, cliffGen, CliffordAlgebra.lift_ι_apply]
  change ∑ b : Fin 8, stdBasis 8 a b • octGamma b = octGamma a
  simp [stdBasis, Pi.single_apply]

private lemma octCliffRep_spinLieEmbedding (A : soLie 8) :
    octCliffRep (spinLieEmbedding 8 A) =
      Matrix.fromBlocks (d4TrialityMat A.val) 0 0 (d4TrialityLowerMat A.val) := by
  have hA : A.valᵀ = -A.val := by
    have h := A.property
    simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] at h
    exact h
  have hA_skew : ∀ i j : Fin 8, A.val j i = -A.val i j := fun i j => by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have htop :
      ((1 : ℂ) / 8) • ∑ a : Fin 8, ∑ b : Fin 8,
        A.val a b • ((octLeft a)ᵀ * octLeft b - (octLeft b)ᵀ * octLeft a) =
      d4TrialityMat A.val := by
    unfold d4TrialityMat
    have hsub :
        (∑ a : Fin 8, ∑ b : Fin 8,
          A.val a b • ((octLeft a)ᵀ * octLeft b - (octLeft b)ᵀ * octLeft a)) =
        (∑ a : Fin 8, ∑ b : Fin 8, A.val a b • ((octLeft a)ᵀ * octLeft b)) -
        (∑ a : Fin 8, ∑ b : Fin 8, A.val a b • ((octLeft b)ᵀ * octLeft a)) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
    have hswap :
        (∑ a : Fin 8, ∑ b : Fin 8, A.val a b • ((octLeft b)ᵀ * octLeft a)) =
        -(∑ a : Fin 8, ∑ b : Fin 8, A.val a b • ((octLeft a)ᵀ * octLeft b)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hA_skew b a, neg_smul]
    rw [hsub, hswap, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  have hbot :
      ((1 : ℂ) / 8) • ∑ a : Fin 8, ∑ b : Fin 8,
        A.val a b • (octLeft a * (octLeft b)ᵀ - octLeft b * (octLeft a)ᵀ) =
      d4TrialityLowerMat A.val := by
    unfold d4TrialityLowerMat
    have hsub :
        (∑ a : Fin 8, ∑ b : Fin 8,
          A.val a b • (octLeft a * (octLeft b)ᵀ - octLeft b * (octLeft a)ᵀ)) =
        (∑ a : Fin 8, ∑ b : Fin 8, A.val a b • (octLeft a * (octLeft b)ᵀ)) -
        (∑ a : Fin 8, ∑ b : Fin 8, A.val a b • (octLeft b * (octLeft a)ᵀ)) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
    have hswap :
        (∑ a : Fin 8, ∑ b : Fin 8, A.val a b • (octLeft b * (octLeft a)ᵀ)) =
        -(∑ a : Fin 8, ∑ b : Fin 8, A.val a b • (octLeft a * (octLeft b)ᵀ)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hA_skew b a, neg_smul]
    rw [hsub, hswap, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  change octCliffRep (matToBivector A.val) = _
  unfold matToBivector
  rw [map_smul, map_sum]
  have hbiv : ∀ a b : Fin 8,
      octCliffRep (bivector a b) =
        ((1 : ℂ) / 4) • Matrix.fromBlocks
          ((octLeft a)ᵀ * octLeft b - (octLeft b)ᵀ * octLeft a) 0 0
          (octLeft a * (octLeft b)ᵀ - octLeft b * (octLeft a)ᵀ) := by
    intro a b
    rw [bivector, map_smul, map_sub, map_mul, map_mul, octCliffRep_cliffGen, octCliffRep_cliffGen]
    congr 1
    unfold octGamma
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp [sub_eq_add_neg]
  have hsum :
      (∑ a : Fin 8, octCliffRep (∑ b : Fin 8, A.val a b • bivector a b)) =
      ((1 : ℂ) / 4) • Matrix.fromBlocks
        (∑ a : Fin 8, ∑ b : Fin 8, A.val a b • ((octLeft a)ᵀ * octLeft b - (octLeft b)ᵀ * octLeft a))
        0 0
        (∑ a : Fin 8, ∑ b : Fin 8, A.val a b • (octLeft a * (octLeft b)ᵀ - octLeft b * (octLeft a)ᵀ)) := by
    have hstep : ∀ a : Fin 8,
        octCliffRep (∑ b : Fin 8, A.val a b • bivector a b) =
        ((1 : ℂ) / 4) • Matrix.fromBlocks
          (∑ b : Fin 8, A.val a b • ((octLeft a)ᵀ * octLeft b - (octLeft b)ᵀ * octLeft a))
          0 0
          (∑ b : Fin 8, A.val a b • (octLeft a * (octLeft b)ᵀ - octLeft b * (octLeft a)ᵀ)) := by
      intro a
      rw [map_sum]
      have hterm : ∀ b : Fin 8,
          octCliffRep (A.val a b • bivector a b) =
          ((1 : ℂ) / 4) • Matrix.fromBlocks
            (A.val a b • ((octLeft a)ᵀ * octLeft b - (octLeft b)ᵀ * octLeft a))
            0 0
            (A.val a b • (octLeft a * (octLeft b)ᵀ - octLeft b * (octLeft a)ᵀ)) := by
        intro b
        rw [map_smul, hbiv, smul_comm, Matrix.fromBlocks_smul, smul_zero]
      simp_rw [hterm, ← Finset.smul_sum]
      congr 1
      ext i j; cases i <;> cases j <;> simp [Matrix.sum_apply]
    simp_rw [hstep, ← Finset.smul_sum]
    congr 1
    ext i j; cases i <;> cases j <;> simp [Matrix.sum_apply]
  rw [hsum, smul_smul, Matrix.fromBlocks_smul, smul_zero]
  have h8 : (1 : ℂ) / 2 * ((1 : ℂ) / 4) = (1 : ℂ) / 8 := by norm_num
  rw [h8, htop, hbot]

private lemma d4TrialityMat_skew (A : soLie 8) :
    d4TrialityMat A.val ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  have hA : A.valᵀ = -A.val := by
    have h := A.property
    simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] at h
    exact h
  have hA_skew : ∀ i j : Fin 8, A.val j i = -A.val i j := fun i j => by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul]
  unfold d4TrialityMat
  rw [Matrix.transpose_smul, Matrix.transpose_sum, ← smul_neg]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hA_skew b a,
    neg_smul, neg_neg]

/-- The `D_4` triality Lie-algebra endomorphism `τ : 𝔰𝔬(8, ℂ) →ₗ⁅ℂ⁆ 𝔰𝔬(8, ℂ)`. -/
def d4TrialityHom : soLie 8 →ₗ⁅ℂ⁆ soLie 8 where
  toFun A := ⟨d4TrialityMat A.val, by exact d4TrialityMat_skew A⟩
  map_add' A B := by
    apply Subtype.ext
    change d4TrialityMat (A.val + B.val) = d4TrialityMat A.val + d4TrialityMat B.val
    unfold d4TrialityMat
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c A := by
    apply Subtype.ext
    change d4TrialityMat (c • A.val) = c • d4TrialityMat A.val
    unfold d4TrialityMat
    rw [smul_comm]
    congr 1
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  map_lie' {A B} := by
    apply Subtype.ext
    change d4TrialityMat (A.val * B.val - B.val * A.val) =
      d4TrialityMat A.val * d4TrialityMat B.val - d4TrialityMat B.val * d4TrialityMat A.val
    have hlie := congr_arg octCliffRep ((spinLieEmbedding 8).map_lie (x := A) (y := B))
    change octCliffRep (spinLieEmbedding 8 ⁅A, B⁆) =
      octCliffRep (spinLieEmbedding 8 A * spinLieEmbedding 8 B -
        spinLieEmbedding 8 B * spinLieEmbedding 8 A) at hlie
    rw [map_sub, map_mul, map_mul, octCliffRep_spinLieEmbedding, octCliffRep_spinLieEmbedding,
      octCliffRep_spinLieEmbedding, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add] at hlie
    ext i j
    have hij := congr_fun (congr_fun hlie (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.fromBlocks, Ring.lie_def, sub_eq_add_neg] using hij

/-- Standard skew-symmetric generator `J_{ab} = E_{ab} - E_{ba} ∈ 𝔰𝔬(8, ℂ)`. -/
def soGen (a b : Fin 8) : soLie 8 :=
  ⟨Matrix.of fun i j => (if i = a ∧ j = b then (1 : ℂ) else 0) -
      (if i = b ∧ j = a then (1 : ℂ) else 0), by
    simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, neg_sub]
    congr 1 <;> simp [and_comm]⟩

private lemma soLie_eq_sum_soGen (A : soLie 8) :
    A = ((1 : ℂ) / 2) • ∑ a : Fin 8, ∑ b : Fin 8, A.val a b • soGen a b := by
  have hA : A.valᵀ = -A.val := by
    have h := A.property
    simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] at h
    exact h
  have hA_skew : ∀ i j : Fin 8, A.val j i = -A.val i j := fun i j => by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  apply Subtype.ext
  ext i j
  simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, soGen, Matrix.of_apply]
  have h1 :
      (∑ a : Fin 8, ∑ b : Fin 8,
        A.val a b * ((if i = a ∧ j = b then (1 : ℂ) else 0) -
          (if i = b ∧ j = a then (1 : ℂ) else 0))) =
      A.val i j - A.val j i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Ne.symm hbj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ hai
        refine Finset.sum_eq_zero fun b _ => ?_; simp [Ne.symm hai]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ haj
        refine Finset.sum_eq_zero fun b _ => ?_; simp [Ne.symm haj]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, hA_skew i j]
  ring

private lemma soGen_eq_neg_bracket {a b : Fin 8} (ha : a ≠ 0) (hb : b ≠ 0) :
    soGen a b = -⁅soGen 0 a, soGen 0 b⁆ := by
  apply Subtype.ext
  ext i j
  change (soGen a b).val i j =
    -(((soGen 0 a).val * (soGen 0 b).val - (soGen 0 b).val * (soGen 0 a).val) i j)
  simp only [Matrix.sub_apply, Matrix.mul_apply, soGen, Matrix.of_apply]
  have hmul : ∀ p q : Fin 8, p ≠ 0 → q ≠ 0 →
      (∑ k : Fin 8,
        ((if i = 0 ∧ k = p then (1 : ℂ) else 0) - (if i = p ∧ k = 0 then 1 else 0)) *
        ((if k = 0 ∧ j = q then (1 : ℂ) else 0) - (if k = q ∧ j = 0 then 1 else 0))) =
      (if i = p ∧ j = q then -(1 : ℂ) else 0) - (if i = 0 ∧ j = 0 ∧ p = q then 1 else 0) := by
    intro p q hp hq
    have hsplit : ∀ k : Fin 8,
        ((if i = 0 ∧ k = p then (1 : ℂ) else 0) - (if i = p ∧ k = 0 then 1 else 0)) *
        ((if k = 0 ∧ j = q then (1 : ℂ) else 0) - (if k = q ∧ j = 0 then 1 else 0)) =
        (if k = 0 then (if i = p ∧ j = q then -(1 : ℂ) else 0) else 0) +
        (if k = p then (if i = 0 ∧ j = 0 ∧ p = q then -(1 : ℂ) else 0) else 0) := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        simp only [hp.symm, hq.symm, and_false, false_and, ite_false, true_and, and_true,
          zero_sub, sub_zero, ite_true, add_zero]
        by_cases hi : i = p <;> by_cases hj : j = q <;> simp [hi, hj]
      · by_cases hkp : k = p
        · subst hkp
          simp only [hp, and_false, false_and, ite_false, and_true, sub_zero,
            zero_sub, zero_add, ite_true]
          by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hkq : k = q <;>
            simp [hi, hj, hkq]
        · simp [hk0, hkp]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sub_eq_add_neg]
    congr 1
    split_ifs <;> ring
  rw [hmul a b ha hb, hmul b a hb ha]
  have hba : (i = 0 ∧ j = 0 ∧ b = a) ↔ (i = 0 ∧ j = 0 ∧ a = b) := by
    simp only [eq_comm (a := b) (b := a)]
  have hneg_ite : ∀ (P : Prop) [Decidable P],
      (if P then -(1 : ℂ) else 0) = -(if P then (1 : ℂ) else 0) := by
    intro P _; split_ifs <;> ring
  simp only [hba]
  rw [hneg_ite, hneg_ite]
  ring

private lemma octLeft_zero : octLeft 0 = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [octLeft, octMul, stdBasis]

private lemma matrix_eq_of_bilin_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ u v : Fin n → ℂ,
      (∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j) =
      (∑ i : Fin n, ∑ j : Fin n, u i * B i j * v j)) : A = B := by
  have heval : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      (∑ p : Fin n, ∑ q : Fin n, stdBasis n i p * M p q * stdBasis n j q) = M i j := by
    intro M i j
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [stdBasis]
      · intro q _ hqj; simp [stdBasis, hqj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro p _ hpi
      refine Finset.sum_eq_zero fun q _ => by simp [stdBasis, Pi.single_apply, hpi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  ext i j
  rw [← heval A i j, ← heval B i j]
  exact h (stdBasis n i) (stdBasis n j)

private lemma octMul_linear_left (w v : Fin 8 → ℂ) (k : Fin 8) :
    ∑ a : Fin 8, w a * octMul (stdBasis 8 a) v k = octMul w v k := by
  fin_cases k <;> simp [octMul, stdBasis, Fin.sum_univ_eight, Pi.single_apply] <;> ring

private lemma octMul_linear_right (x v : Fin 8 → ℂ) (k : Fin 8) :
    ∑ b : Fin 8, octMul x (stdBasis 8 b) k * v b = octMul x v k := by
  fin_cases k <;> simp [octMul, stdBasis, Fin.sum_univ_eight, Pi.single_apply] <;> ring

private lemma octLeft_transpose_mul_octLeft_bilin (a b : Fin 8) (u v : Fin 8 → ℂ) :
    (∑ i : Fin 8, ∑ j : Fin 8, u i * ((octLeft a)ᵀ * octLeft b) i j * v j) =
      ∑ k : Fin 8, octMul (stdBasis 8 a) u k * octMul (stdBasis 8 b) v k := by
  have h1 :
      (∑ i : Fin 8, ∑ j : Fin 8, u i * ((octLeft a)ᵀ * octLeft b) i j * v j) =
      ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
        (octMul (stdBasis 8 a) (stdBasis 8 i) k * u i) *
        (octMul (stdBasis 8 b) (stdBasis 8 j) k * v j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, octLeft, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  have h2 :
      (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
        (octMul (stdBasis 8 a) (stdBasis 8 i) k * u i) *
        (octMul (stdBasis 8 b) (stdBasis 8 j) k * v j)) =
      ∑ k : Fin 8,
        (∑ i : Fin 8, octMul (stdBasis 8 a) (stdBasis 8 i) k * u i) *
        (∑ j : Fin 8, octMul (stdBasis 8 b) (stdBasis 8 j) k * v j) := by
    trans ∑ i : Fin 8, ∑ k : Fin 8, ∑ j : Fin 8,
        (octMul (stdBasis 8 a) (stdBasis 8 i) k * u i) *
        (octMul (stdBasis 8 b) (stdBasis 8 j) k * v j)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [octMul_linear_right, octMul_linear_right]

private lemma d4TrialityMat_bilin (M : Matrix (Fin 8) (Fin 8) ℂ) (u v : Fin 8 → ℂ) :
    (∑ p : Fin 8, ∑ q : Fin 8, u p * d4TrialityMat M p q * v q) =
      ((1 : ℂ) / 4) * ∑ a : Fin 8, ∑ b : Fin 8,
        M a b * (∑ k : Fin 8, octMul (stdBasis 8 a) u k * octMul (stdBasis 8 b) v k) := by
  have h1 : ∀ a b : Fin 8,
      (∑ p : Fin 8, ∑ q : Fin 8, u p * (M a b • ((octLeft a)ᵀ * octLeft b)) p q * v q) =
      M a b * (∑ k : Fin 8, octMul (stdBasis 8 a) u k * octMul (stdBasis 8 b) v k) := by
    intro a b
    rw [← octLeft_transpose_mul_octLeft_bilin a b u v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [← h1]
  unfold d4TrialityMat
  have hswap : ∀ f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℂ,
      (∑ p : Fin 8, ∑ q : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, f p q a b) =
      ∑ a : Fin 8, ∑ b : Fin 8, ∑ p : Fin 8, ∑ q : Fin 8, f p q a b := by
    intro f
    calc
      (∑ p, ∑ q, ∑ a, ∑ b, f p q a b)
          = ∑ p, ∑ a, ∑ q, ∑ b, f p q a b := Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ a, ∑ p, ∑ q, ∑ b, f p q a b := Finset.sum_comm
      _ = ∑ a, ∑ p, ∑ b, ∑ q, f p q a b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ p, ∑ q, f p q a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private lemma d4TrialityMat_soGen (a b : Fin 8) :
    d4TrialityMat (soGen a b).val =
      ((1 : ℂ) / 4) • ((octLeft a)ᵀ * octLeft b - (octLeft b)ᵀ * octLeft a) := by
  unfold d4TrialityMat
  congr 1
  have hsum :
      (∑ p : Fin 8, ∑ q : Fin 8, (soGen a b).val p q • ((octLeft p)ᵀ * octLeft q)) =
      (∑ p : Fin 8, ∑ q : Fin 8, (if p = a ∧ q = b then (1 : ℂ) else 0) • ((octLeft p)ᵀ * octLeft q)) -
      (∑ p : Fin 8, ∑ q : Fin 8, (if p = b ∧ q = a then (1 : ℂ) else 0) • ((octLeft p)ᵀ * octLeft q)) := by
    simp only [← Finset.sum_sub_distrib, ← sub_smul]
    rfl
  rw [hsum]
  have hpick : ∀ u v : Fin 8,
      (∑ p : Fin 8, ∑ q : Fin 8, (if p = u ∧ q = v then (1 : ℂ) else 0) • ((octLeft p)ᵀ * octLeft q)) =
      (octLeft u)ᵀ * octLeft v := by
    intro u v
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro q _ hqv; simp [hqv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro p _ hpu
      refine Finset.sum_eq_zero fun q _ => by simp [hpu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hpick a b, hpick b a]

private lemma d4TrialityMat_soGen_zero (i : Fin 8) (hi : i ≠ 0) :
    d4TrialityMat (soGen 0 i).val = ((1 : ℂ) / 2) • octLeft i := by
  rw [d4TrialityMat_soGen]
  have hu := octLeft_cliff_upper 0 i
  simp only [hi.symm, ite_false, zero_smul, octLeft_zero, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one] at hu
  have htr : (octLeft i)ᵀ = -octLeft i := eq_neg_of_add_eq_zero_right hu
  rw [octLeft_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, htr, sub_neg_eq_add,
    ← two_smul ℂ, smul_smul]
  norm_num

private lemma d4TrialityMat_octLeft (i : Fin 8) (hi : i ≠ 0) :
    d4TrialityMat (octLeft i) = octRight i := by
  apply matrix_eq_of_bilin_eq
  intro u v
  rw [d4TrialityMat_bilin (octLeft i) u v]
  have hL :
      (∑ a : Fin 8, ∑ b : Fin 8,
        octLeft i a b * (∑ k : Fin 8, octMul (stdBasis 8 a) u k * octMul (stdBasis 8 b) v k)) =
      ∑ b : Fin 8, ∑ k : Fin 8,
        octMul (octMul (stdBasis 8 i) (stdBasis 8 b)) u k * octMul (stdBasis 8 b) v k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hstep :
        (∑ a : Fin 8,
          octLeft i a b * (∑ k : Fin 8, octMul (stdBasis 8 a) u k * octMul (stdBasis 8 b) v k)) =
        ∑ k : Fin 8,
          (∑ a : Fin 8, octMul (stdBasis 8 i) (stdBasis 8 b) a * octMul (stdBasis 8 a) u k) *
          octMul (stdBasis 8 b) v k := by
      trans ∑ a : Fin 8, ∑ k : Fin 8,
          (octMul (stdBasis 8 i) (stdBasis 8 b) a * octMul (stdBasis 8 a) u k) *
          octMul (stdBasis 8 b) v k
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp only [octLeft, Matrix.of_apply, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    rw [hstep]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [octMul_linear_left]
  have hR :
      (∑ p : Fin 8, ∑ q : Fin 8, u p * octRight i p q * v q) =
      ∑ p : Fin 8, u p * octMul v (stdBasis 8 i) p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← octMul_linear_left v (stdBasis 8 i) p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by
      simp only [octRight, Matrix.of_apply]; ring
  rw [hL, hR]
  fin_cases i
  · exact (hi rfl).elim
  all_goals
    simp [octMul, stdBasis, Fin.sum_univ_eight, Pi.single_apply]
    ring

private lemma octMul_add_swap (x y : Fin 8 → ℂ) (p : Fin 8) :
    octMul x y p + octMul y x p =
      if p = 0 then
        2 * (2 * x 0 * y 0 - ∑ k : Fin 8, x k * y k)
      else
        2 * (x 0 * y p + x p * y 0) := by
  fin_cases p <;> simp [octMul, Fin.sum_univ_eight] <;> ring

private lemma octLeft_add_octRight_eq (i : Fin 8) (hi : i ≠ 0) :
    octLeft i + octRight i = (-2 : ℂ) • (soGen 0 i).val := by
  ext p q
  simp only [Matrix.add_apply, octLeft, octRight, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, soGen]
  rw [octMul_add_swap]
  have hx0 : stdBasis 8 i 0 = 0 := by simp [stdBasis, hi.symm]
  have hdot : (∑ k : Fin 8, stdBasis 8 i k * stdBasis 8 q k) = if q = i then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hqi : q = i <;> simp [stdBasis, hqi]
    · intro k _ hki; simp [stdBasis, Pi.single_apply, hki]
    · intro h; exact (h (Finset.mem_univ _)).elim
  by_cases hp0 : p = 0
  · subst hp0
    simp only [ite_true, hx0, zero_mul, mul_zero, zero_sub, hdot, true_and, hi.symm, false_and,
      ite_false, sub_zero]
    by_cases hqi : q = i <;> simp [hqi]
  · simp only [hp0, ite_false, hx0, zero_mul, zero_add, false_and, zero_sub, mul_neg]
    by_cases hpi : p = i <;> by_cases hq0 : q = 0 <;>
      simp [stdBasis, hpi, hq0]

private lemma d4TrialityMat_octRight (i : Fin 8) (hi : i ≠ 0) :
    d4TrialityMat (octRight i) = (2 : ℂ) • (soGen 0 i).val := by
  have hlin : ∀ M N : Matrix (Fin 8) (Fin 8) ℂ,
      d4TrialityMat (M + N) = d4TrialityMat M + d4TrialityMat N := by
    intro M N; unfold d4TrialityMat
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  have hsmul : ∀ (c : ℂ) (M : Matrix (Fin 8) (Fin 8) ℂ),
      d4TrialityMat (c • M) = c • d4TrialityMat M := by
    intro c M; unfold d4TrialityMat
    rw [smul_comm]; congr 1
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  have hsum := congr_arg d4TrialityMat (octLeft_add_octRight_eq i hi)
  rw [hlin, hsmul, d4TrialityMat_octLeft i hi, d4TrialityMat_soGen_zero i hi, smul_smul] at hsum
  have hneg : (-2 : ℂ) * ((1 : ℂ) / 2) = -1 := by norm_num
  rw [hneg, neg_one_smul] at hsum
  have h1 : d4TrialityMat (octRight i) = -(octLeft i + octRight i) := by
    have := eq_sub_of_add_eq' hsum
    rw [this]; abel
  rw [h1, octLeft_add_octRight_eq i hi, ← neg_smul]
  norm_num

private lemma d4TrialityHom_cube_soGen_zero (i : Fin 8) :
    d4TrialityHom (d4TrialityHom (d4TrialityHom (soGen 0 i))) = soGen 0 i := by
  by_cases hi : i = 0
  · subst hi
    have h0 : soGen 0 0 = 0 := by
      apply Subtype.ext; ext p q; simp [soGen]
    rw [h0, map_zero, map_zero, map_zero]
  · apply Subtype.ext
    change d4TrialityMat (d4TrialityMat (d4TrialityMat (soGen 0 i).val)) = (soGen 0 i).val
    have hsmul : ∀ (c : ℂ) (M : Matrix (Fin 8) (Fin 8) ℂ),
        d4TrialityMat (c • M) = c • d4TrialityMat M := by
      intro c M; unfold d4TrialityMat
      rw [smul_comm]; congr 1
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    rw [d4TrialityMat_soGen_zero i hi, hsmul, d4TrialityMat_octLeft i hi, hsmul,
      d4TrialityMat_octRight i hi, smul_smul]
    norm_num

private lemma d4TrialityHom_cube_soGen (a b : Fin 8) :
    d4TrialityHom (d4TrialityHom (d4TrialityHom (soGen a b))) = soGen a b := by
  by_cases ha : a = 0
  · subst ha; exact d4TrialityHom_cube_soGen_zero b
  · by_cases hb : b = 0
    · subst hb
      have hswap : soGen a 0 = -soGen 0 a := by
        apply Subtype.ext; ext p q; simp [soGen]
      rw [hswap, map_neg, map_neg, map_neg, d4TrialityHom_cube_soGen_zero a]
    · rw [soGen_eq_neg_bracket ha hb, map_neg, map_neg, map_neg,
        d4TrialityHom.map_lie, d4TrialityHom.map_lie, d4TrialityHom.map_lie,
        d4TrialityHom_cube_soGen_zero a, d4TrialityHom_cube_soGen_zero b]

private lemma d4TrialityHom_cube (A : soLie 8) :
    d4TrialityHom (d4TrialityHom (d4TrialityHom A)) = A := by
  conv_lhs => rw [soLie_eq_sum_soGen A]
  simp only [map_smul, map_sum, d4TrialityHom_cube_soGen]
  exact (soLie_eq_sum_soGen A).symm

/-- The genuine order-3 outer `D_4` triality Lie-algebra automorphism `τ : 𝔰𝔬(8, ℂ) ≃ₗ⁅ℂ⁆ 𝔰𝔬(8, ℂ)`. -/
def d4Triality : soLie 8 ≃ₗ⁅ℂ⁆ soLie 8 :=
  { d4TrialityHom with
    invFun := fun A => d4TrialityHom (d4TrialityHom A)
    left_inv := by intro A; exact d4TrialityHom_cube A
    right_inv := by intro A; exact d4TrialityHom_cube A }

/-- Standard 4D Cartan subalgebra basis `H_r = J_{2r, 2r+1} ∈ 𝔰𝔬(8, ℂ)` (`r : Fin 4`). -/
def cartanH (r : Fin 4) : soLie 8 :=
  soGen ⟨2 * r.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩

/-- Exact `4 × 4` orthogonal order-3 Cartan triality matrix `M_τ`. -/
def cartanTrialityMat : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 : ℂ) / 2) • Matrix.of ![![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, -1, 1, 1], ![1, 1, 1, 1]]

/-- Vector weight lattice `8_v = {±e_0, ±e_1, ±e_2, ±e_3}` in `𝔥* ≅ ℂ^4`. -/
def isWeight8v (w : Fin 4 → ℂ) : Prop :=
  ∃ (k : Fin 4) (s : Bool), w = (if s then (1 : ℂ) else -1) • stdBasis 4 k

/-- Positive half-spinor weight lattice `8_s = {(±1/2)^4 : even minus count}` in `𝔥* ≅ ℂ^4`. -/
def isWeight8s (w : Fin 4 → ℂ) : Prop :=
  (∀ k : Fin 4, w k = (1 : ℂ) / 2 ∨ w k = -((1 : ℂ) / 2)) ∧
    (∏ k : Fin 4, (2 : ℂ) * w k) = 1

/-- Negative half-spinor weight lattice `8_c = {(±1/2)^4 : odd minus count}` in `𝔥* ≅ ℂ^4`. -/
def isWeight8c (w : Fin 4 → ℂ) : Prop :=
  (∀ k : Fin 4, w k = (1 : ℂ) / 2 ∨ w k = -((1 : ℂ) / 2)) ∧
    (∏ k : Fin 4, (2 : ℂ) * w k) = -1

private lemma soGen_bilin (a b : Fin 8) (u v : Fin 8 → ℂ) :
    (∑ i : Fin 8, ∑ j : Fin 8, u i * (soGen a b).val i j * v j) =
      u a * v b - u b * v a := by
  simp only [soGen, Matrix.of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hpick : ∀ p q : Fin 8,
      (∑ i : Fin 8, ∑ j : Fin 8,
        u i * (if i = p ∧ j = q then (1 : ℂ) else 0) * v j) = u p * v q := by
    intro p q
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hjq; simp [hjq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hip
      refine Finset.sum_eq_zero fun j _ => by simp [hip]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hpick a b, hpick b a]

private lemma d4Triality_cartanH (r : Fin 4) :
    d4Triality (cartanH r) = ∑ s : Fin 4, cartanTrialityMat s r • cartanH s := by
  apply Subtype.ext
  apply matrix_eq_of_bilin_eq
  intro u v
  change (∑ i : Fin 8, ∑ j : Fin 8, u i * d4TrialityMat (cartanH r).val i j * v j) =
    ∑ i : Fin 8, ∑ j : Fin 8,
      u i * (∑ s : Fin 4, cartanTrialityMat s r • cartanH s).val i j * v j
  have hL : ∀ a b : Fin 8, a ≠ b →
      (∑ i : Fin 8, ∑ j : Fin 8, u i * d4TrialityMat (soGen a b).val i j * v j) =
      ((1 : ℂ) / 2) * ∑ k : Fin 8, octMul (stdBasis 8 a) u k * octMul (stdBasis 8 b) v k := by
    intro a b hab
    have hanti := octLeft_cliff_upper a b
    simp only [hab, ite_false, zero_smul] at hanti
    have hneg : (octLeft b)ᵀ * octLeft a = -((octLeft a)ᵀ * octLeft b) :=
      eq_neg_of_add_eq_zero_right hanti
    have hmat : d4TrialityMat (soGen a b).val = ((1 : ℂ) / 2) • ((octLeft a)ᵀ * octLeft b) := by
      rw [d4TrialityMat_soGen, hneg, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      norm_num
    rw [hmat, ← octLeft_transpose_mul_octLeft_bilin a b u v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hR :
      (∑ i : Fin 8, ∑ j : Fin 8,
        u i * (∑ s : Fin 4, cartanTrialityMat s r • cartanH s).val i j * v j) =
      ∑ s : Fin 4, cartanTrialityMat s r *
        (u ⟨2 * s.val, by omega⟩ * v ⟨2 * s.val + 1, by omega⟩ -
         u ⟨2 * s.val + 1, by omega⟩ * v ⟨2 * s.val, by omega⟩) := by
    have hsum :
        (∑ i : Fin 8, ∑ j : Fin 8,
          u i * (∑ s : Fin 4, cartanTrialityMat s r • cartanH s).val i j * v j) =
        ∑ s : Fin 4, cartanTrialityMat s r *
          (∑ i : Fin 8, ∑ j : Fin 8, u i * (cartanH s).val i j * v j) := by
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      trans ∑ i : Fin 8, ∑ s : Fin 4, ∑ j : Fin 8,
          u i * (cartanTrialityMat s r * (cartanH s).val i j) * v j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    refine Finset.sum_congr rfl fun s _ => by rw [cartanH, soGen_bilin]
  rw [hR]
  have hne : (⟨2 * r.val, by omega⟩ : Fin 8) ≠ ⟨2 * r.val + 1, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  rw [cartanH, hL _ _ hne]
  fin_cases r <;>
    (simp [cartanTrialityMat, octMul, stdBasis, Fin.sum_univ_four, Fin.sum_univ_eight]; ring)

private lemma cartanTrialityMat_props :
    cartanTrialityMat ^ 3 = 1 ∧
    cartanTrialityMat ≠ 1 ∧
    cartanTrialityMatᵀ * cartanTrialityMat = 1 := by
  have hsq : cartanTrialityMat * cartanTrialityMat = cartanTrialityMatᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanTrialityMat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have horth : cartanTrialityMatᵀ * cartanTrialityMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanTrialityMat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hcube : cartanTrialityMat ^ 3 = 1 := by
    rw [pow_succ, pow_two, hsq, horth]
  have hne : cartanTrialityMat ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [cartanTrialityMat] at h00
    norm_num at h00
  exact ⟨hcube, hne, horth⟩

private lemma cartanTrialityMat_maps_8v_to_8c (w : Fin 4 → ℂ) (hw : isWeight8v w) :
    isWeight8c (cartanTrialityMat.mulVec w) := by
  obtain ⟨k, s, rfl⟩ := hw
  fin_cases k <;> cases s <;>
    (refine ⟨fun j => ?_, ?_⟩
     · fin_cases j <;>
         simp [cartanTrialityMat, Matrix.mulVec, dotProduct, stdBasis, Fin.sum_univ_four]
     · simp [cartanTrialityMat, Matrix.mulVec, dotProduct, stdBasis, Fin.prod_univ_four,
         Fin.sum_univ_four])

private lemma cartanTrialityMat_maps_8c_to_8s (w : Fin 4 → ℂ) (hw : isWeight8c w) :
    isWeight8s (cartanTrialityMat.mulVec w) := by
  rcases hw with ⟨hcoord, hprod⟩
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
  rw [Fin.prod_univ_four] at hprod
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  all_goals
    rw [h0, h1, h2, h3] at hprod
    solve
    | (exfalso; norm_num at hprod)
    | (refine ⟨fun j => ?_, ?_⟩
       · fin_cases j <;>
           simp [cartanTrialityMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h1, h2, h3] <;>
           norm_num
       · simp [cartanTrialityMat, Matrix.mulVec, dotProduct, Fin.prod_univ_four,
           Fin.sum_univ_four, h0, h1, h2, h3]
         norm_num)

private lemma cartanTrialityMat_maps_8s_to_8v (w : Fin 4 → ℂ) (hw : isWeight8s w) :
    isWeight8v (cartanTrialityMat.mulVec w) := by
  rcases hw with ⟨hcoord, hprod⟩
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
  rw [Fin.prod_univ_four] at hprod
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  all_goals
    rw [h0, h1, h2, h3] at hprod
    solve
    | (exfalso; norm_num at hprod)
    | (refine ⟨0, true, ?_⟩; ext j; fin_cases j <;>
        simp [cartanTrialityMat, Matrix.mulVec, dotProduct, stdBasis, Fin.sum_univ_four,
          h0, h1, h2, h3] <;> norm_num)
    | (refine ⟨0, false, ?_⟩; ext j; fin_cases j <;>
        simp [cartanTrialityMat, Matrix.mulVec, dotProduct, stdBasis, Fin.sum_univ_four,
          h0, h1, h2, h3] <;> norm_num)
    | (refine ⟨1, true, ?_⟩; ext j; fin_cases j <;>
        simp [cartanTrialityMat, Matrix.mulVec, dotProduct, stdBasis, Fin.sum_univ_four,
          h0, h1, h2, h3] <;> norm_num)
    | (refine ⟨1, false, ?_⟩; ext j; fin_cases j <;>
        simp [cartanTrialityMat, Matrix.mulVec, dotProduct, stdBasis, Fin.sum_univ_four,
          h0, h1, h2, h3] <;> norm_num)
    | (refine ⟨2, true, ?_⟩; ext j; fin_cases j <;>
        simp [cartanTrialityMat, Matrix.mulVec, dotProduct, stdBasis, Fin.sum_univ_four,
          h0, h1, h2, h3] <;> norm_num)
    | (refine ⟨2, false, ?_⟩; ext j; fin_cases j <;>
        simp [cartanTrialityMat, Matrix.mulVec, dotProduct, stdBasis, Fin.sum_univ_four,
          h0, h1, h2, h3] <;> norm_num)
    | (refine ⟨3, true, ?_⟩; ext j; (fin_cases j <;>
        simp [cartanTrialityMat, Matrix.mulVec, dotProduct, stdBasis, Fin.sum_univ_four,
          h0, h1, h2, h3]); norm_num)
    | (refine ⟨3, false, ?_⟩; ext j; (fin_cases j <;>
        simp [cartanTrialityMat, Matrix.mulVec, dotProduct, stdBasis, Fin.sum_univ_four,
          h0, h1, h2, h3]); norm_num)

private lemma d4Triality_is_outer :
    d4Triality ≠ LieEquiv.refl ∧
    ∀ P : Matrix (Fin 8) (Fin 8) ℂ, IsUnit P →
      ∃ A : soLie 8, (d4Triality A).val ≠ P * A.val * P⁻¹ := by
  have htr_lhs : Matrix.trace (((soGen 0 1).val) ^ 4) = 2 := by
    have hsq : ((soGen 0 1).val) * ((soGen 0 1).val) =
        Matrix.diagonal (fun i : Fin 8 => if i = 0 ∨ i = 1 then (-1 : ℂ) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [soGen, Matrix.mul_apply]
    have h4 : ((soGen 0 1).val) ^ 4 =
        Matrix.diagonal (fun i : Fin 8 => if i = 0 ∨ i = 1 then (1 : ℂ) else 0) := by
      have hp : ((soGen 0 1).val) ^ 4 =
          (((soGen 0 1).val) * ((soGen 0 1).val)) * (((soGen 0 1).val) * ((soGen 0 1).val)) := by
        rw [pow_succ, pow_succ, pow_succ, pow_one]; simp only [Matrix.mul_assoc]
      rw [hp, hsq, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> norm_num
    rw [h4, Matrix.trace, Fin.sum_univ_eight]
    simp [Matrix.diag]
    norm_num
  have htr_rhs : Matrix.trace (((d4Triality (soGen 0 1)).val) ^ 4) = (1 : ℂ) / 2 := by
    have hval : (d4Triality (soGen 0 1)).val = ((1 : ℂ) / 2) • octLeft 1 :=
      d4TrialityMat_soGen_zero 1 (by decide)
    have hL1_sq : octLeft 1 * octLeft 1 = -(1 : Matrix (Fin 8) (Fin 8) ℂ) := by
      have hu := octLeft_cliff_upper 0 1
      simp only [show (0 : Fin 8) ≠ 1 by decide, ite_false, zero_smul, octLeft_zero,
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hu
      have htr : (octLeft 1)ᵀ = -octLeft 1 := eq_neg_of_add_eq_zero_right hu
      have horth := (octLeft_orth 1).1
      rw [htr, neg_mul] at horth
      exact neg_eq_iff_eq_neg.mp horth
    have h4 : ((d4Triality (soGen 0 1)).val) ^ 4 =
        ((1 : ℂ) / 16) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
      rw [hval]
      have hp : (((1 : ℂ) / 2) • octLeft 1) ^ 4 =
          ((((1 : ℂ) / 2) • octLeft 1) * (((1 : ℂ) / 2) • octLeft 1)) *
          ((((1 : ℂ) / 2) • octLeft 1) * (((1 : ℂ) / 2) • octLeft 1)) := by
        rw [pow_succ, pow_succ, pow_succ, pow_one]; simp only [Matrix.mul_assoc]
      rw [hp, smul_mul_smul_comm, hL1_sq, smul_mul_smul_comm, neg_mul_neg, Matrix.mul_one]
      congr 1; norm_num
    rw [h4, Matrix.trace_smul]
    simp [Matrix.trace, Matrix.diag]
    norm_num
  have houter : ∀ P : Matrix (Fin 8) (Fin 8) ℂ, IsUnit P →
      ∃ A : soLie 8, (d4Triality A).val ≠ P * A.val * P⁻¹ := by
    intro P hP
    refine ⟨soGen 0 1, ?_⟩
    intro hEq
    have hinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
    have hpow : (P * (soGen 0 1).val * P⁻¹) ^ 4 = P * ((soGen 0 1).val ^ 4) * P⁻¹ := by
      have hp : ∀ M : Matrix (Fin 8) (Fin 8) ℂ, M ^ 4 = M * M * M * M := fun M => by
        rw [pow_succ, pow_succ, pow_succ, pow_one]
      rw [hp, hp]
      calc
        P * (soGen 0 1).val * P⁻¹ * (P * (soGen 0 1).val * P⁻¹) *
          (P * (soGen 0 1).val * P⁻¹) * (P * (soGen 0 1).val * P⁻¹)
            = P * (soGen 0 1).val * (P⁻¹ * P) * (soGen 0 1).val * (P⁻¹ * P) *
              (soGen 0 1).val * (P⁻¹ * P) * (soGen 0 1).val * P⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = P * ((soGen 0 1).val * (soGen 0 1).val * (soGen 0 1).val * (soGen 0 1).val) * P⁻¹ := by
              rw [hinv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have htr_eq : Matrix.trace (((d4Triality (soGen 0 1)).val) ^ 4) =
        Matrix.trace (((soGen 0 1).val) ^ 4) := by
      rw [hEq, hpow, Matrix.trace_mul_cycle, hinv, Matrix.one_mul]
    rw [htr_rhs, htr_lhs] at htr_eq
    norm_num at htr_eq
  have hne : d4Triality ≠ LieEquiv.refl := by
    intro h
    obtain ⟨A, hA⟩ := houter 1 isUnit_one
    apply hA
    have hA' := congr_arg (fun f : soLie 8 ≃ₗ⁅ℂ⁆ soLie 8 => (f A).val) h
    simpa using hA'
  exact ⟨hne, houter⟩

/-- **Theorem 4 (`D_4` Order-3 Outer Triality Automorphism on `𝔰𝔬(8)` and Cyclic Weight-Lattice Permutation)**:
    On the genuine Mathlib Lie algebra `𝔰𝔬(8, ℂ) = skewAdjointMatricesLieSubalgebra 1`:
    1. `d4Triality : soLie 8 ≃ₗ⁅ℂ⁆ soLie 8` is a Lie-algebra automorphism of exact order `3`
       (`∀ A, τ (τ (τ A)) = A`, `τ ≠ id`) induced by restricting the octonionic Clifford
       representation `Cl(8, ℂ) →ₐ M_{16}(ℂ)` composed with `spinLieEmbedding 8`.
    2. `d4Triality` is strictly an **outer** automorphism: no invertible matrix `P ∈ GL(8, ℂ)`
       conjugates `A ↦ P A P⁻¹` into `d4Triality A` (witnessed unconditionally by the quartic
       Casimir discrepancy `Tr((τ J_{01})^4) = 1/2 ≠ 2 = Tr(J_{01}^4)`).
    3. `d4Triality` preserves the 4D Cartan subalgebra `𝔥 = span {H_0, H_1, H_2, H_3}`, acting
       by the exact orthogonal order-3 matrix `cartanTrialityMat` (`M_τ^3 = I_4`, `M_τ ≠ I_4`,
       `M_τᵀ M_τ = I_4`), and cyclically permutes the three disjoint 8-element `D_4` weight
       lattices `8_v → 8_c → 8_s → 8_v` bijectively. -/
theorem thm_d4_triality_outer_automorphism_order3_on_so8 :
    (∀ A : soLie 8, d4Triality (d4Triality (d4Triality A)) = A) ∧
    (d4Triality ≠ LieEquiv.refl) ∧
    (∀ P : Matrix (Fin 8) (Fin 8) ℂ, IsUnit P →
      ∃ A : soLie 8, (d4Triality A).val ≠ P * A.val * P⁻¹) ∧
    (∀ r : Fin 4, d4Triality (cartanH r) = ∑ s : Fin 4, cartanTrialityMat s r • cartanH s) ∧
    (cartanTrialityMat ^ 3 = 1 ∧ cartanTrialityMat ≠ 1 ∧
      cartanTrialityMatᵀ * cartanTrialityMat = 1) ∧
    (∀ w : Fin 4 → ℂ,
      (isWeight8v w ↔ isWeight8c (cartanTrialityMat.mulVec w)) ∧
      (isWeight8c w ↔ isWeight8s (cartanTrialityMat.mulVec w)) ∧
      (isWeight8s w ↔ isWeight8v (cartanTrialityMat.mulVec w))) := by
  have hM := cartanTrialityMat_props
  have hmul3 : ∀ w : Fin 4 → ℂ,
      cartanTrialityMat.mulVec (cartanTrialityMat.mulVec (cartanTrialityMat.mulVec w)) = w := by
    intro w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hp : cartanTrialityMat * cartanTrialityMat * cartanTrialityMat = cartanTrialityMat ^ 3 := by
      rw [pow_succ, pow_two]
    rw [hp, hM.1, Matrix.one_mulVec]
  refine ⟨d4TrialityHom_cube, d4Triality_is_outer.1, d4Triality_is_outer.2, d4Triality_cartanH,
    hM, ?_⟩
  intro w
  refine ⟨⟨cartanTrialityMat_maps_8v_to_8c w, fun hc => ?_⟩,
    ⟨cartanTrialityMat_maps_8c_to_8s w, fun hs => ?_⟩,
    ⟨cartanTrialityMat_maps_8s_to_8v w, fun hv => ?_⟩⟩
  · have := cartanTrialityMat_maps_8s_to_8v _ (cartanTrialityMat_maps_8c_to_8s _ hc)
    rwa [hmul3 w] at this
  · have := cartanTrialityMat_maps_8v_to_8c _ (cartanTrialityMat_maps_8s_to_8v _ hs)
    rwa [hmul3 w] at this
  · have := cartanTrialityMat_maps_8c_to_8s _ (cartanTrialityMat_maps_8v_to_8c _ hv)
    rwa [hmul3 w] at this

end CliffordSpin10TrialityAndModularHomology
end Work
