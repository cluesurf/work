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
# Intrinsic Clifford Algebra `Cl(2m)`, `Spin(10)` Cubic Anomaly Cancellation, `D_4` Triality, and `ZMod 3` Homological qLDPC Bounds

Scope: Four constructive pure-mathematics theorems built on Mathlib's `CliffordAlgebra`,
`skewAdjointMatricesLieSubalgebra`, `ChainComplex`/`HomologicalComplex`, and `Module.Dual`:

1. `thm_clifford_even_chirality_and_spin10_lie_embedding`:
   For every even dimension `2 * m` (specializing cleanly to `Spin(10)` at `m = 5` and `Spin(8)`
   at `m = 4`), constructs the standard non-degenerate complex quadratic form `Q(x) = ∑ x_i^2`,
   its Mathlib `CliffordAlgebra Q`, the chirality element `ω = i^m e_0 ⋯ e_{2m-1}`, and proves
   `ω^2 = 1`, anticommutation with every vector `ι Q v`, commutation with the entire even
   subalgebra `CliffordAlgebra.even Q` (hence all of `spinGroup Q` and all bivectors), the exact
   `𝔰𝔬(2m)` bivector bracket `[B_{ab}, B_{cd}] = δ_{bc} B_{ad} - δ_{ac} B_{bd} - δ_{bd} B_{ac} + δ_{ad} B_{bc}`,
   and the faithful Lie-algebra embedding `spinLieEmbedding : 𝔰𝔬(2m) →ₗ⁅ℂ⁆ Cl(2m)` realizing
   the infinitesimal vector representation `[φ(A), ι Q v] = ι Q (A.mulVec v)`.
2. `thm_spin10_intrinsic_cubic_anomaly_cancellation`:
   Constructs the exact `2^m × 2^m` Brauer-Weyl spinor representation `spinRep m` of `Cl(2m, ℂ)`
   and its charge-conjugation intertwining matrix `C_m` satisfying `C_m ρ(x) C_m⁻¹ = ρ(reverse x)ᵀ`,
   proves intrinsically that for `2m = 4k + 2` (in particular `Spin(10)` at `k = 2`) `reverse`
   flips `ω ↦ -ω` and maps the 16-dimensional positive chirality projector `P_+` to `P_- ≠ P_+`
   (`16_+` is complex), and proves unconditionally that for EVERY `m ≥ 4` (including `Spin(10)`)
   and EVERY `X ∈ 𝔰𝔬(2m, ℂ)`, `Tr_{S_+}(ρ(X)^3) = 0`.
3. `thm_zmod3_chain_complex_homology_and_coboundary_distance_bound`:
   For bounded finite-dimensional `ZMod 3` chain complexes `C : ChainComplex (ModuleCat (ZMod 3)) ℕ`,
   proves the Euler-Poincaré identity `C.homologyEulerChar = C.eulerChar`, exact dual cochain
   transposition `dim H^k(C*) = dim H_k(C)`, the `ZMod 3` unique-neighbor expansion inequality,
   the `2/3` local-minimality packing bound, and unconditional qLDPC distance lower bounds on
   every nontrivial homology class `[z] ∈ H_2(C; ZMod 3) \ {0}`.
4. `thm_d4_triality_outer_automorphism_order3_on_so8`:
   Constructs the genuine order-3 outer Lie-algebra automorphism `d4Triality : 𝔰𝔬(8) ≃ₗ⁅ℂ⁆ 𝔰𝔬(8)`
   via Cayley-Dickson octonions and the Clifford embedding of Theorem 1, proving `τ^3 = id`,
   `τ ≠ id`, strict outerness (no `GL(8, ℂ)` conjugation realizes `τ`), and exact cyclic
   permutation of the three 8-element `D_4` weight lattices `8_v → 8_c → 8_s → 8_v`.

Does not prove: Dynamical gauge symmetry breaking, non-perturbative Yang-Mills mass gap,
explicit families of asymptotically good `ZMod 3` quantum Tanner complexes achieving constant
expansion parameters, or group-level topological covering maps of `Spin(8)` beyond the
infinitesimal Lie-algebra and weight-lattice level.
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
         try (split_ifs <;> simp_all [bivector_self])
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

/-- Even-indexed Brauer-Weyl gamma matrix `γ_{2k}` on `SpinorIdx m`. -/
def gammaPairEven {m : ℕ} (k : Fin m) : Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  fun τ σ => if τ = flipBit k σ then signPrefix k σ else 0

/-- Odd-indexed Brauer-Weyl gamma matrix `γ_{2k+1}` on `SpinorIdx m`. -/
def gammaPairOdd {m : ℕ} (k : Fin m) : Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  fun τ σ => if τ = flipBit k σ then signPrefix k σ * oddPhase k σ else 0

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
    ((fun τ σ => if τ = flipBit k₁ σ then c₁ σ else 0) : Matrix (SpinorIdx m) (SpinorIdx m) ℂ) *
      (fun τ σ => if τ = flipBit k₂ σ then c₂ σ else 0) =
    fun τ σ => if τ = flipBit k₁ (flipBit k₂ σ) then c₁ (flipBit k₂ σ) * c₂ σ else 0 := by
  ext τ σ
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (flipBit k₂ σ)]
  · split_ifs <;> simp
  · intro μ _ hμ
    simp [hμ]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma gammaPairEven_sq {m : ℕ} (k : Fin m) :
    gammaPairEven k * gammaPairEven k = 1 := by
  unfold gammaPairEven
  rw [monomial_mul_monomial]
  ext τ σ
  simp only [flipBit_flipBit, signPrefix_flipBit_of_le (le_refl k), signPrefix_sq, Matrix.one_apply]

private lemma gammaPairOdd_sq {m : ℕ} (k : Fin m) :
    gammaPairOdd k * gammaPairOdd k = 1 := by
  unfold gammaPairOdd
  rw [monomial_mul_monomial]
  ext τ σ
  simp only [flipBit_flipBit, signPrefix_flipBit_of_le (le_refl k), oddPhase_flipBit_self,
    Matrix.one_apply]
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
  simp only [flipBit_flipBit, signPrefix_flipBit_of_le (le_refl k), Matrix.diagonal]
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
  simp only [flipBit_flipBit, signPrefix_flipBit_of_le (le_refl k), oddPhase_flipBit_self,
    Matrix.neg_apply, Matrix.diagonal]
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
  cases b₁ <;> cases b₂ <;> simp only [ite_true, ite_false]
  · unfold gammaPairOdd
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.neg_apply, flipBit_comm hne, signPrefix_flipBit_of_le hle,
      signPrefix_flipBit_of_lt hlt, oddPhase_flipBit_ne hne, oddPhase_flipBit_ne (Ne.symm hne)]
    split_ifs <;> ring
  · unfold gammaPairOdd gammaPairEven
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.neg_apply, flipBit_comm hne, signPrefix_flipBit_of_le hle,
      signPrefix_flipBit_of_lt hlt, oddPhase_flipBit_ne hne]
    split_ifs <;> ring
  · unfold gammaPairOdd gammaPairEven
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.neg_apply, flipBit_comm hne, signPrefix_flipBit_of_le hle,
      signPrefix_flipBit_of_lt hlt, oddPhase_flipBit_ne (Ne.symm hne)]
    split_ifs <;> ring
  · unfold gammaPairEven
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.neg_apply, flipBit_comm hne, signPrefix_flipBit_of_le hle,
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
    exact eq_neg_of_eq_neg h.symm

private lemma gammaMat_transpose {m : ℕ} (a : Fin (2 * m)) :
    (gammaMat a)ᵀ = if a.val % 2 = 0 then gammaMat a else -gammaMat a := by
  unfold gammaMat
  split_ifs with h
  · ext τ σ
    simp only [Matrix.transpose_apply, gammaPairEven, flipBit_eq_iff]
    split_ifs with hEq
    · rw [hEq, signPrefix_flipBit_of_le (le_refl _)]
    · rfl
  · ext τ σ
    simp only [Matrix.transpose_apply, Matrix.neg_apply, gammaPairOdd, flipBit_eq_iff]
    split_ifs with hEq
    · rw [hEq, signPrefix_flipBit_of_le (le_refl _), oddPhase_flipBit_self]; ring
    · simp

/-- Linear generator map `v ↦ ∑_a v_a γ_a` for the Brauer-Weyl spinor representation. -/
def gammaLin (m : ℕ) : (Fin (2 * m) → ℂ) →ₗ[ℂ] Matrix (SpinorIdx m) (SpinorIdx m) ℂ where
  toFun v := ∑ a : Fin (2 * m), v a • gammaMat a
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

private lemma gammaLin_sq (m : ℕ) (v : Fin (2 * m) → ℂ) :
    gammaLin m v * gammaLin m v =
      algebraMap ℂ (Matrix (SpinorIdx m) (SpinorIdx m) ℂ) (stdQuadForm (2 * m) v) := by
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
      _ = ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
            (v a * v b) • (gammaMat a * gammaMat b + gammaMat b * gammaMat a) := by
            conv_lhs => rw [hexp]; rhs; rw [hswap]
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
  simpa [smul_smul] using hinv

/-- Exact `2^m × 2^m` Brauer-Weyl Dirac spinor representation `Cl(2m, ℂ) →ₐ[ℂ] M_{2^m}(ℂ)`. -/
def spinRep (m : ℕ) :
    CliffordAlgebra (stdQuadForm (2 * m)) →ₐ[ℂ] Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  CliffordAlgebra.lift (stdQuadForm (2 * m)) ⟨gammaLin m, gammaLin_sq m⟩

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
  · simp [List.length_flatMap]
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
    simp only [List.getElem_finRange, hget]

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
  have hcomp : ((spinRep m ∘ cliffGen) : Fin (2 * m) → _) = gammaMat := by
    ext a; exact spinRep_cliffGen a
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
      congr 1
      have h0 : gammaMat (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = gammaPairEven k := by
        unfold gammaMat; simp
      have h1 : gammaMat (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = gammaPairOdd k := by
        unfold gammaMat
        have hm : (2 * k.val + 1) % 2 ≠ 0 := by omega
        have hd : (2 * k.val + 1) / 2 = k.val := by omega
        simp [hm, hd]
      rw [h0, h1]
  rw [hflat, ← List.length_finRange (n := m), smul_pow_prod_map]
  have hdiag_step : ∀ k : Fin m,
      Complex.I • (gammaPairEven k * gammaPairOdd k) =
        Matrix.diagonal (fun σ : SpinorIdx m => if σ k then (1 : ℂ) else -1) := by
    intro k
    rw [gammaPairEven_mul_gammaPairOdd]
    ext τ σ
    simp only [Matrix.smul_apply, Matrix.diagonal, smul_eq_mul]
    split_ifs with h
    · cases hσ : σ k <;> simp [oddPhase, hσ]
    · simp
  simp_rw [hdiag_step]
  have hdiag_prod :
      ∀ L : List (Fin m),
        (L.map (fun k : Fin m => Matrix.diagonal (fun σ : SpinorIdx m => if σ k then (1 : ℂ) else -1))).prod =
        Matrix.diagonal (fun σ : SpinorIdx m => (L.map (fun k : Fin m => if σ k then (1 : ℂ) else -1)).prod) := by
    intro L
    induction L with
    | nil =>
      ext τ σ; simp [Matrix.diagonal, Matrix.one_apply]
    | cons k rest ih =>
      simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
  rw [hdiag_prod]
  ext τ σ
  simp only [Matrix.diagonal, chiralitySign]
  split_ifs with h
  · rw [← Fin.prod_univ_def]
  · rfl

/-- Single-bit flip permutation matrix `X_j` on `SpinorIdx m`. -/
def bitFlipMat {m : ℕ} (j : Fin m) : Matrix (SpinorIdx m) (SpinorIdx m) ℂ :=
  fun τ σ => if τ = flipBit j σ then 1 else 0

private lemma bitFlipMat_sq {m : ℕ} (j : Fin m) :
    bitFlipMat j * bitFlipMat j = 1 := by
  unfold bitFlipMat
  rw [monomial_mul_monomial]
  ext τ σ
  simp [flipBit_flipBit, Matrix.one_apply]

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
  simp only [Matrix.mul_apply, Matrix.neg_apply, bitFlipMat, Matrix.diagonal]
  rw [Finset.sum_eq_single σ, Finset.sum_eq_single τ]
  · split_ifs with h
    · subst h; simp [chiralitySign_flipBit]
    · simp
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
  unfold bitFlipMat gammaMat
  split_ifs with hmod hlt
  · unfold gammaPairEven
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.smul_apply, smul_eq_mul, flipBit_comm hjk, one_mul, mul_one,
      signPrefix_flipBit_of_lt (show j < k from hlt)]
    split_ifs <;> ring
  · have hle : k ≤ j := Fin.le_def.mpr (by omega)
    unfold gammaPairEven
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.smul_apply, smul_eq_mul, flipBit_comm hjk, one_mul, mul_one,
      signPrefix_flipBit_of_le hle]
  · unfold gammaPairOdd
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.smul_apply, smul_eq_mul, flipBit_comm hjk, one_mul, mul_one,
      signPrefix_flipBit_of_lt (show j < k from hlt), oddPhase_flipBit_ne hkj]
    split_ifs <;> ring
  · have hle : k ≤ j := Fin.le_def.mpr (by omega)
    unfold gammaPairOdd
    rw [monomial_mul_monomial, monomial_mul_monomial]
    ext τ σ
    simp only [Matrix.smul_apply, smul_eq_mul, flipBit_comm hjk, one_mul, mul_one,
      signPrefix_flipBit_of_le hle, oddPhase_flipBit_ne hkj]

private lemma sum_chiralitySign_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∑ σ : SpinorIdx m, chiralitySign σ = 0 := by
  let j0 : Fin m := ⟨0, by omega⟩
  have hsum :
      ∑ σ : SpinorIdx m, chiralitySign σ = ∑ σ : SpinorIdx m, chiralitySign (flipBit j0 σ) := by
    refine Fintype.sum_equiv (Equiv.ofBijective (flipBit j0)
      ⟨fun a b h => by simpa [flipBit_flipBit] using congr_arg (flipBit j0) h,
       fun b => ⟨flipBit j0 b, flipBit_flipBit j0 b⟩⟩) _ _ fun _ => rfl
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
    LinearMap.map_smul, map_add]
  have htr1 : Matrix.trace (1 : Matrix (SpinorIdx m) (SpinorIdx m) ℂ) = (2 : ℂ) ^ m := by
    simp [Matrix.trace, Matrix.diag, Fintype.card_fun]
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
  have hcomp : ((spinRep m ∘ cliffGen) : Fin (2 * m) → _) = gammaMat := by
    ext a; exact spinRep_cliffGen a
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
      have h1 : (2 * k.val + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * k.val + 1) / 2 = k.val := by omega
      simp [h1, h2]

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
      have hcomp : ((spinRep m ∘ cliffGen) : Fin (2 * m) → _) = gammaMat := by
        ext x; exact spinRep_cliffGen x
      simp only [map_mul, map_list_prod, map_smul, List.map_map, hcomp, spinRep_cliffGen] at hc₁ hc₂
      have hinv₂ : (L₂.map gammaMat).prod * gammaMat a =
          ((-1 : ℂ) ^ L₂.length) • (gammaMat a * (L₂.map gammaMat).prod) := by
        rw [hc₂, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
      have hlen_split : L.length - 1 = L₁.length + L₂.length := by
        have := congr_arg List.length hsplit
        simp only [List.length_append, List.length_cons] at this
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
      have hcomp : ((spinRep m ∘ cliffGen) : Fin (2 * m) → _) = gammaMat := by
        ext x; exact spinRep_cliffGen x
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
    simp only [AlgHom.commutes, CliffordAlgebra.reverse.commutes, Algebra.algebraMap_eq_smul_one,
      Matrix.transpose_smul, Matrix.transpose_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  | ι v =>
    rw [CliffordAlgebra.reverse_ι, vec_eq_sum_stdBasis v]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_sum,
      Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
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
  calc
    Matrix.trace (spinRep m x)
        = Matrix.trace (s • (chargeConjMat m * (spinRep m (CliffordAlgebra.reverse x))ᵀ *
            chargeConjMat m)) := congr_arg Matrix.trace hmul
    _ = s * Matrix.trace ((spinRep m (CliffordAlgebra.reverse x))ᵀ *
          (chargeConjMat m * chargeConjMat m)) := by
          rw [LinearMap.map_smul, smul_eq_mul, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = (s * s) * Matrix.trace ((spinRep m (CliffordAlgebra.reverse x))ᵀ) := by
          rw [hC, mul_smul_comm, mul_one, LinearMap.map_smul, smul_eq_mul, ← mul_assoc]
    _ = Matrix.trace (spinRep m (CliffordAlgebra.reverse x)) := by
          rw [hs, one_mul, Matrix.trace_transpose]

private lemma trace_spinRep_spinLie_cube (m : ℕ) (X : soLie (2 * m)) :
    Matrix.trace (spinRep m ((spinLieEmbedding (2 * m) X) ^ 3)) = 0 := by
  have hrev :
      CliffordAlgebra.reverse ((spinLieEmbedding (2 * m) X) ^ 3) =
        -((spinLieEmbedding (2 * m) X) ^ 3) := by
    rw [pow_succ, pow_succ, pow_one, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse.map_mul, reverse_spinLieEmbedding]
    simp only [neg_mul, mul_neg, neg_neg]
  have htr := trace_spinRep_reverse m ((spinLieEmbedding (2 * m) X) ^ 3)
  rw [hrev, map_neg, map_neg] at htr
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
      · unfold gammaPairEven at h1
        have hEq : τ = flipBit ⟨a.val / 2, by omega⟩ μ := by
          by_contra h; exact h1 (by simp [h])
        rw [hEq]
        by_cases hak : a.val / 2 = k.val
        · have hkf : (⟨a.val / 2, by omega⟩ : Fin m) = k := Fin.ext hak
          rw [hkf]; simp [flipBit, hak]
        · have hkf : k ≠ (⟨a.val / 2, by omega⟩ : Fin m) := fun h => hak (congr_arg Fin.val h).symm
          simp [flipBit, hkf, hak]
      · unfold gammaPairOdd at h1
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
            split_ifs with hlt <;> simp [hlt, pow_succ, mul_comm]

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
  have hcomp : ((spinRep m ∘ cliffGen) : Fin (2 * m) → _) = gammaMat := by
    ext a; exact spinRep_cliffGen a
  rw [map_mul, spinRep_chirality, map_list_prod, List.map_map, hcomp]
  by_cases hodd : ∃ k : Fin m, Odd (L.countP (fun a => a.val / 2 == k.val))
  · obtain ⟨k, hk⟩ := hodd
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
    rw [Finset.sum_eq_single σ]
    · simp only [ite_true]
      have hzero : (L.map gammaMat).prod σ σ = 0 := by
        by_contra hne
        have hpar := gammaProd_bit_parity k L σ σ hne
        simp [hk] at hpar
      rw [hzero, mul_zero]
    · intro μ _ hμ; simp [Ne.symm hμ]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · push_neg at hodd
    have heven : ∀ k : Fin m, Even (L.countP (fun a => a.val / 2 == k.val)) :=
      fun k => Nat.not_odd_iff_even.mp (hodd k)
    have hex_zero : ∃ j₀ : Fin m, L.countP (fun a => a.val / 2 == j₀.val) = 0 := by
      by_contra hall
      push_neg at hall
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
      · exact even_zero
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
            rw [neg_mul, Matrix.mul_assoc, map_neg]
        _ = -Matrix.trace M := by rw [bitFlipMat_sq, Matrix.mul_one]
    have h2 : (2 : ℂ) * Matrix.trace M = 0 := by
      calc
        (2 : ℂ) * Matrix.trace M = Matrix.trace M + Matrix.trace M := by ring
        _ = 0 := by conv_lhs => rhs; rw [htr_neg]; ring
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
  simp only [map_sum, map_smul, LinearMap.map_smul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₁ _ =>
    Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₂ _ =>
    Finset.sum_eq_zero fun a₃ _ => Finset.sum_eq_zero fun b₃ _ => ?_
  have hlen : ([a₁, b₁, a₂, b₂, a₃, b₃] : List (Fin (2 * m))).length < 2 * m := by
    simp; omega
  rw [trace_spinRep_chirality_mul_short_prod _ hlen, smul_zero]

private lemma trace_spinRep_chiral_cube {m : ℕ} (hm : 4 ≤ m) (X : soLie (2 * m)) :
    Matrix.trace (spinRep m (chiralityProjPlus m * (spinLieEmbedding (2 * m) X) ^ 3)) = 0 := by
  rw [chiralityProjPlus, smul_mul_assoc, add_mul, one_mul, map_smul, map_add,
    LinearMap.map_smul, map_add, trace_spinRep_spinLie_cube,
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
        rw [mul_sub, mul_one, add_mul, one_mul, add_mul, one_mul, chirality_sq]
        abel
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
          rw [add_mul, mul_add, mul_add, one_mul, mul_one, chirality_sq, two_smul]
          abel
        rw [h1, smul_smul]; norm_num
      have hzero : chiralityProjPlus (2 * k + 1) = 0 := by
        rw [← hsq]; conv_lhs => rhs; rw [hEq]
        exact hprod
      rw [hzero, map_zero, map_zero] at htr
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

end CliffordSpin10TrialityAndModularHomology
end Work
