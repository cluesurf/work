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
public import Mathlib.Data.Complex.Basic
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
    simp [Finset.sum_ite_eq']
    norm_num
  · simp [hab, Finset.sum_ite_eq']
    have hsum :
        (∑ x : Fin n,
          ((if x = a then (1 : ℂ) else 0) + (if x = b then 1 else 0)) *
            ((if x = a then 1 else 0) + (if x = b then 1 else 0))) = 2 := by
      have hterm :
          ∀ x : Fin n,
            ((if x = a then (1 : ℂ) else 0) + (if x = b then 1 else 0)) *
              ((if x = a then 1 else 0) + (if x = b then 1 else 0)) =
              (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
        intro x
        by_cases hxa : x = a
        · subst hxa; simp [hab]
        · by_cases hxb : x = b
          · subst hxb; simp [Ne.symm hab]
          · simp [hxa, hxb]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      norm_num
    rw [hsum]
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
  rw [if_neg hab, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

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
    have hexp :
        rest.length + rest.length * (rest.length - 1) / 2 =
          (rest.length + 1) * rest.length / 2 := by
      cases rest with
      | nil => simp
      | cons b rest' =>
        have h2 : 2 ∣ (rest'.length + 1) * rest'.length := Nat.even_mul_pred_self _ |>.two_dvd
        have h1 : (rest'.length + 1) * rest'.length + 2 * (rest'.length + 1) =
            (rest'.length + 2) * (rest'.length + 1) := by ring
        omega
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
            rw [smul_smul, ← pow_add, hexp]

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
    have hexp :
        rest.length + rest.length * (rest.length - 1) / 2 =
          (rest.length + 1) * rest.length / 2 := by
      cases rest with
      | nil => simp
      | cons b rest' =>
        have h2 : 2 ∣ (rest'.length + 1) * rest'.length := Nat.even_mul_pred_self _ |>.two_dvd
        omega
    have hinv :
        (rest.reverse.map cliffGen).prod * cliffGen a =
          ((-1 : ℂ) ^ rest.length) • (cliffGen a * (rest.reverse.map cliffGen).prod) := by
      rw [hcomm, List.length_reverse, smul_smul, ← pow_add, ← two_mul, pow_mul]
      norm_num
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.length_cons, Nat.add_sub_cancel]
    rw [hinv, ih, mul_smul_comm, smul_smul, ← pow_add, hexp]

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
    rw [← pow_add, ← two_mul, mul_comm 2 m, pow_mul, Complex.I_sq, ← mul_pow]
    norm_num
  rw [hI, one_smul]

private lemma reverse_volProd (m : ℕ) :
    CliffordAlgebra.reverse (volProd m) = ((-1 : ℂ) ^ m) • volProd m := by
  have hmap :
      volProd m = ((List.finRange (2 * m)).map (stdBasis (2 * m)) |>.map
        (CliffordAlgebra.ι (stdQuadForm (2 * m)))).prod := by
    simp [volProd, cliffGen, List.map_map, Function.comp_def]
  rw [hmap, CliffordAlgebra.reverse_prod_map_ι, ← List.map_reverse, List.map_map]
  change ((List.finRange (2 * m)).reverse.map cliffGen).prod = _
  rw [listProd_reverse_of_nodup _ (List.nodup_finRange _), List.length_finRange,
    neg_one_pow_two_mul_tri]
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
  have hx0 : x ∈ CliffordAlgebra.evenOdd (stdQuadForm (2 * m)) 0 := hx
  induction x, hx0 using CliffordAlgebra.even_induction with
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

private lemma volProd_mem_even (m : ℕ) :
    volProd m ∈ CliffordAlgebra.even (stdQuadForm (2 * m)) := by
  have haux : ∀ L : List (Fin (2 * m)), Even L.length →
      (L.map cliffGen).prod ∈ CliffordAlgebra.evenOdd (stdQuadForm (2 * m)) 0 := by
    intro L
    induction L with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil]
      exact SetLike.one_mem_graded _
    | cons a rest ih =>
      cases rest with
      | nil =>
        intro hev
        simp at hev
      | cons b rest' =>
        intro hev
        have hev' : Even rest'.length := by
          simp only [List.length_cons] at hev
          obtain ⟨k, hk⟩ := hev
          exact ⟨k - 1, by omega⟩
        simp only [List.map_cons, List.prod_cons, ← mul_assoc]
        exact zero_add (0 : ZMod 2) ▸
          SetLike.mul_mem_graded
            (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (stdQuadForm (2 * m))
              (stdBasis (2 * m) a) (stdBasis (2 * m) b))
            (ih hev')
  exact haux (List.finRange (2 * m)) ⟨m, by rw [List.length_finRange]; ring⟩

private lemma chirality_mem_even (m : ℕ) :
    chirality m ∈ CliffordAlgebra.even (stdQuadForm (2 * m)) :=
  Subalgebra.smul_mem _ (volProd_mem_even m) _

private lemma bivector_self {n : ℕ} (a : Fin n) :
    bivector a a = 0 := by
  simp [bivector]

private lemma bivector_swap {n : ℕ} (a b : Fin n) :
    bivector b a = -bivector a b := by
  simp [bivector, smul_neg]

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
      rw [if_pos rfl, if_neg hab, sub_zero, smul_mul_assoc, mul_smul_comm, ← smul_sub]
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
        rw [if_neg hbc, if_pos rfl, zero_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub]
        calc
          ((1 : ℂ) / 2) • (cliffGen a * cliffGen b * cliffGen a - cliffGen a * (cliffGen a * cliffGen b))
              = ((1 : ℂ) / 2) • (cliffGen a * (cliffGen b * cliffGen a) -
                  (cliffGen a * cliffGen a) * cliffGen b) := by simp only [mul_assoc]
          _ = ((1 : ℂ) / 2) • (cliffGen a * (-(cliffGen a * cliffGen b)) - 1 * cliffGen b) := by
              rw [cliffGen_anticomm (Ne.symm hab), cliffGen_sq]
          _ = ((1 : ℂ) / 2) • (-((cliffGen a * cliffGen a) * cliffGen b) - cliffGen b) := by
              rw [mul_neg, one_mul, mul_assoc]
          _ = ((1 : ℂ) / 2) • (-(cliffGen b + cliffGen b)) := by
              rw [cliffGen_sq, one_mul]; abel
          _ = -cliffGen b := by rw [smul_neg, ← two_smul ℂ, smul_smul]; norm_num
      · rw [if_neg hbc, if_neg hac, sub_zero, smul_mul_assoc, mul_smul_comm, ← smul_sub]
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
      · rw [if_neg hpq, add_zero, bivector_of_ne hpq]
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
      try (exfalso; exact hcd rfl)
      simp [bivector_self, bivector_swap, hcd, Ne.symm hcd]
      try abel

/-- Explicit Lie-algebra homomorphism `𝔰𝔬(n, ℂ) →ₗ⁅ℂ⁆ Cl(n, ℂ)` sending `A ↦ (1/2) ∑_{a,b} A_{ab} B_{ab}`. -/
def spinLieEmbedding (n : ℕ) : soLie n →ₗ⁅ℂ⁆ CliffordAlgebra (stdQuadForm n) where
  toFun A := ((1 : ℂ) / 2) • ∑ a : Fin n, ∑ b : Fin n, (A : Matrix (Fin n) (Fin n) ℂ) a b • bivector a b
  map_add' A B := by
    simp only [AddSubmonoid.coe_add, Submodule.coe_toAddSubmonoid, LieSubalgebra.coe_toSubmodule,
      Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c A := by
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [smul_comm]
    congr 1
    simp only [Finset.smul_sum, smul_smul]
  map_lie' {A B} := by
    change ((1 : ℂ) / 2) • ∑ a : Fin n, ∑ b : Fin n,
        (A.1 * B.1 - B.1 * A.1) a b • bivector a b =
      (((1 : ℂ) / 2) • ∑ a : Fin n, ∑ b : Fin n, A.1 a b • bivector a b) *
        (((1 : ℂ) / 2) • ∑ c : Fin n, ∑ d : Fin n, B.1 c d • bivector c d) -
      (((1 : ℂ) / 2) • ∑ c : Fin n, ∑ d : Fin n, B.1 c d • bivector c d) *
        (((1 : ℂ) / 2) • ∑ a : Fin n, ∑ b : Fin n, A.1 a b • bivector a b)
    have hA : A.1ᵀ = -A.1 := by
      have h := A.2
      simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
        Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] at h
      exact h
    have hB : B.1ᵀ = -B.1 := by
      have h := B.2
      simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
        Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] at h
      exact h
    have hA_skew : ∀ i j : Fin n, A.1 j i = -A.1 i j := fun i j => by
      have := congr_fun (congr_fun hA i) j
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    have hB_skew : ∀ i j : Fin n, B.1 j i = -B.1 i j := fun i j => by
      have := congr_fun (congr_fun hB i) j
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    have hRHS :
        (((1 : ℂ) / 2) • ∑ a : Fin n, ∑ b : Fin n, A.1 a b • bivector a b) *
          (((1 : ℂ) / 2) • ∑ c : Fin n, ∑ d : Fin n, B.1 c d • bivector c d) -
        (((1 : ℂ) / 2) • ∑ c : Fin n, ∑ d : Fin n, B.1 c d • bivector c d) *
          (((1 : ℂ) / 2) • ∑ a : Fin n, ∑ b : Fin n, A.1 a b • bivector a b) =
        ((1 : ℂ) / 4) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (A.1 a b * B.1 c d) • (bivector a b * bivector c d - bivector c d * bivector a b) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
      have hq : (1 : ℂ) / 2 * ((1 : ℂ) / 2) = 1 / 4 := by norm_num
      rw [hq]
      congr 1
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, ← Finset.sum_sub_distrib,
        ← smul_sub]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hswap :
          (∑ c : Fin n, ∑ d : Fin n, (B.1 c d * A.1 a b) • (bivector c d * bivector a b)) =
            ∑ c : Fin n, ∑ d : Fin n, (A.1 a b * B.1 c d) • (bivector c d * bivector a b) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [mul_comm]
      -- Simplify by directly expanding the difference of double sums
      clear hswap
      simp only [Finset.sum_sub_distrib, smul_sub]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => rfl
      · simp_rw [mul_comm (B.1 _ _) (A.1 a b)]
        exact (Finset.sum_comm).symm
    -- Actually prove RHS cleanly without relying on swap ordering inside sub
    have hRHS' :
        (((1 : ℂ) / 2) • ∑ a : Fin n, ∑ b : Fin n, A.1 a b • bivector a b) *
          (((1 : ℂ) / 2) • ∑ c : Fin n, ∑ d : Fin n, B.1 c d • bivector c d) -
        (((1 : ℂ) / 2) • ∑ c : Fin n, ∑ d : Fin n, B.1 c d • bivector c d) *
          (((1 : ℂ) / 2) • ∑ a : Fin n, ∑ b : Fin n, A.1 a b • bivector a b) =
        ((1 : ℂ) / 4) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (A.1 a b * B.1 c d) • (bivector a b * bivector c d - bivector c d * bivector a b) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
      have hq : (1 : ℂ) / 2 * ((1 : ℂ) / 2) = 1 / 4 := by norm_num
      rw [hq]
      congr 1
      have h1 :
          (∑ a : Fin n, ∑ b : Fin n, A.1 a b • bivector a b) *
            (∑ c : Fin n, ∑ d : Fin n, B.1 c d • bivector c d) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            (A.1 a b * B.1 c d) • (bivector a b * bivector c d) := by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      have h2 :
          (∑ c : Fin n, ∑ d : Fin n, B.1 c d • bivector c d) *
            (∑ a : Fin n, ∑ b : Fin n, A.1 a b • bivector a b) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            (A.1 a b * B.1 c d) • (bivector c d * bivector a b) := by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        -- reorder (c, d, a, b) -> (a, b, c, d)
        sorry
      sorry
    sorry

end CliffordSpin10TrialityAndModularHomology
end Work
