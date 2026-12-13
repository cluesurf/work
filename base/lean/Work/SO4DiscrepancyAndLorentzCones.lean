module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.BinaryTetrahedral
public import Work.Base.D4Roots
public import Work.Base.LinearAlgebra
public import Work.Base.MathlibBridges
public import Work.Base.RealAnalysis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `SO(4)` Spherical Discrepancy, Hurwitz Hecke Contraction, and Multi-Species Lorentz Cones

Scope: Five constructive algebraic, representation-theoretic, harmonic-polynomial, and Lorentz-cone
theorems connecting `D_4` lattice isotropy, `SO(4)` Hurwitz Hecke operators, and multi-species
causal cones:
(1) Exact `[CommRing R]` sixth-moment identity for the `24` `D_4` vectors `Work.Base.D4.root24`
    separating the isotropic term `15 (|k|^2)^3` from `-3 P_6(k)`, where `P_6(k)` is an explicit
    degree-6 harmonic polynomial (`Δ P_6 = 0` via exact second-difference Taylor coefficients),
    exhibits an exact `3 : 2` directional splitting between `(1, 1, 0, 0)` and `(1, 0, 0, 0)`,
    and is strictly invariant under the full Weyl group `W(F_4)` (signed coordinate permutations,
    the 24-cell Hadamard reflection, and all `24` left/right `2T` Hurwitz actions), proving that
    no finite `W(F_4)` or `2T` probability average reduces the degree-6 harmonic residual below `1`.
(2) Exact 9-element integer orthogonal basis `E_{a,b} = L_a R_b` (`a, b in {i, j, k}`) of
    traceless symmetric `4 x 4` matrices `Sym^2_0(R^4)` with `E_{a,b}^T = E_{a,b}`,
    `Tr(E_{a,b}) = 0`, `Tr(E_{a,b} E_{c,d}) = 4 delta_{ac} delta_{bd}`, complete orthogonal
    expansion, exact left-quaternion intertwining `L_q E_{a,b} L_q^T = N(q) L_{Ad(q) a} R_b`, and
    the sharp single-generator Hurwitz obstruction proving that every non-scalar quaternion
    `q = a + b i` (including `q_5 = 1 + 2 i` and all powers `q^t`) fixes the 3-dimensional
    subspace `span{E_{i,i}, E_{i,j}, E_{i,k}}` pointwise with zero discrepancy decay at every
    horizon `T`.
(3) Exact rational spectral contraction of the 6-generator norm-5 Hurwitz Hecke operator `T_5`
    over `S_5 = {1 ± 2i, 1 ± 2j, 1 ± 2k}` on both `Sym^2_0(R^4)` (`c_2 = -1/15`) and the
    `W(F_4)`-blind degree-6 harmonic `P_6` (`c_6 = -7/25`), certifying both contractions strictly
    inside the Lubotzky-Phillips-Sarnak Ramanujan ceiling `c^2 < 5/9 = (2 sqrt 5 / 6)^2` and
    strictly below the finite `W(F_4)` floor `1`, paired with the exact 1D Weyl exponential-sum
    ceiling `4 sin^2(theta/2) * normSq(sum_{t < T} e^{i t theta}) = 4 sin^2(T theta / 2) <= 4`.
(4) Exact Schur lemmas for `A_4 subset SO(3, Z)` (`Work.Base.BinaryTetrahedral.rep3Int`) on
    `Sym^2(R^3)` and `2T subset SO(4)` (`Work.Base.BinaryTetrahedral.hurwitz2T`) on `Sym^2(R^4)`,
    paired with the general `K`-species spatial-symmetry obstruction proving that `O(d)`-invariant
    kinetic tensors `C_s = c_s^2 I_d` leave pairwise speed ratios `c_{s2}^2 / c_{s1}^2` invariant
    under all simultaneous `GL(d, R) x R_{>0}` transformations, leaving a `(K - 1)`-dimensional
    continuous moduli space of split causal cones.
(5) Exact orthogonal Frobenius decomposition `||R - I_d||_F^2 = d (r - 1)^2 + ||M_0||_F^2` into
    conformal speed mismatch `r = Tr(R) / d` and traceless directional birefringence `M_0 = R - r I_d`
    for `d = 3` and `d = 4`, single-boost locking uniqueness proving that preservation of ANY
    single nontrivial boost (`d = 3` via `Work.Base.MathlibBridges.boostDirMat` and `d = 4`)
    algebraically locks `c_1^2 = c_0^2 = c_2^2`, and the vacuum-Cherenkov cone-splitting corollary
    `omega^2 - c_2^2 |k|^2 = (c_1^2 - c_2^2) |k|^2 > 0` for `0 < c_2 < c_1`.

Five public headline theorems:
1. `Work.SO4DiscrepancyAndLorentzCones.thm_sdlc_d4_degree6_harmonic_anisotropy_and_wf4_floor`
2. `Work.SO4DiscrepancyAndLorentzCones.thm_sdlc_sym2_su2_decomp_and_single_generator_hurwitz_obstruction`
3. `Work.SO4DiscrepancyAndLorentzCones.thm_sdlc_s5_hurwitz_hecke_exact_contraction_sym2_and_degree6`
4. `Work.SO4DiscrepancyAndLorentzCones.thm_sdlc_a4_and_2t_spatial_isotropy_vs_multi_species_cone_moduli`
5. `Work.SO4DiscrepancyAndLorentzCones.thm_sdlc_cone_ratio_orthogonal_split_and_single_boost_locking`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace SO4DiscrepancyAndLorentzCones

open scoped Matrix
open Work.Base.BinaryTetrahedral
open Work.Base.D4
open Work.Base.MathlibBridges
open Work.Base.RealAnalysis

private theorem fin4_val_three : (3 : Fin 4).val = 3 := rfl
private theorem fin6_val_three : (3 : Fin 6).val = 3 := rfl
private theorem fin6_val_four : (4 : Fin 6).val = 4 := rfl
private theorem fin6_val_five : (5 : Fin 6).val = 5 := rfl

/-! ## Section 1: Degree-6 `D_4` Harmonic Anisotropy and Exact `W(F_4)` Averaging Floor -/

/-- Exact degree-6 harmonic polynomial `P_6(k)` in four variables over any commutative ring `R`.
    Equivalently `16 p_6 - 20 p_4 p_2 + 5 p_2^3` in the even power sums of `k`. -/
def d4HarmonicP6 {R : Type*} [CommRing R] (k : Fin 4 → R) : R :=
  (k 0 ^ 6 + k 1 ^ 6 + k 2 ^ 6 + k 3 ^ 6) -
  5 * (k 0 ^ 4 * (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) +
       k 1 ^ 4 * (k 0 ^ 2 + k 2 ^ 2 + k 3 ^ 2) +
       k 2 ^ 4 * (k 0 ^ 2 + k 1 ^ 2 + k 3 ^ 2) +
       k 3 ^ 4 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) +
  30 * (k 0 ^ 2 * k 1 ^ 2 * k 2 ^ 2 +
        k 0 ^ 2 * k 1 ^ 2 * k 3 ^ 2 +
        k 0 ^ 2 * k 2 ^ 2 * k 3 ^ 2 +
        k 1 ^ 2 * k 2 ^ 2 * k 3 ^ 2)

/-- Exact algebraic second partial derivative `d^2 P_6 / dk_mu^2` over any commutative ring `R`. -/
def d4HarmonicP6D2 {R : Type*} [CommRing R] (μ : Fin 4) (k : Fin 4 → R) : R :=
  match μ.val with
  | 0 =>
    30 * k 0 ^ 4 - 60 * k 0 ^ 2 * (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) -
    10 * (k 1 ^ 4 + k 2 ^ 4 + k 3 ^ 4) +
    60 * (k 1 ^ 2 * k 2 ^ 2 + k 1 ^ 2 * k 3 ^ 2 + k 2 ^ 2 * k 3 ^ 2)
  | 1 =>
    30 * k 1 ^ 4 - 60 * k 1 ^ 2 * (k 0 ^ 2 + k 2 ^ 2 + k 3 ^ 2) -
    10 * (k 0 ^ 4 + k 2 ^ 4 + k 3 ^ 4) +
    60 * (k 0 ^ 2 * k 2 ^ 2 + k 0 ^ 2 * k 3 ^ 2 + k 2 ^ 2 * k 3 ^ 2)
  | 2 =>
    30 * k 2 ^ 4 - 60 * k 2 ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 3 ^ 2) -
    10 * (k 0 ^ 4 + k 1 ^ 4 + k 3 ^ 4) +
    60 * (k 0 ^ 2 * k 1 ^ 2 + k 0 ^ 2 * k 3 ^ 2 + k 1 ^ 2 * k 3 ^ 2)
  | _ =>
    30 * k 3 ^ 4 - 60 * k 3 ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) -
    10 * (k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4) +
    60 * (k 0 ^ 2 * k 1 ^ 2 + k 0 ^ 2 * k 2 ^ 2 + k 1 ^ 2 * k 2 ^ 2)

/-- Exact quartic coefficient in the symmetric second-difference expansion of `P_6` along `e_mu`. -/
def d4HarmonicP6D4 {R : Type*} [CommRing R] (μ : Fin 4) (k : Fin 4 → R) : R :=
  match μ.val with
  | 0 => 30 * k 0 ^ 2 - 10 * (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)
  | 1 => 30 * k 1 ^ 2 - 10 * (k 0 ^ 2 + k 2 ^ 2 + k 3 ^ 2)
  | 2 => 30 * k 2 ^ 2 - 10 * (k 0 ^ 2 + k 1 ^ 2 + k 3 ^ 2)
  | _ => 30 * k 3 ^ 2 - 10 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)

/-- Coordinate perturbation `k + h e_mu` in `R^4`. -/
def shiftCoord {R : Type*} [CommRing R] (k : Fin 4 → R) (μ : Fin 4) (h : R) : Fin 4 → R :=
  fun ν => if ν = μ then k ν + h else k ν

/-- Canonical coordinate-axis vector `(1, 0, 0, 0)` over any commutative ring `R`. -/
def kAxis4 {R : Type*} [CommRing R] : Fin 4 → R :=
  fun μ => if μ.val = 0 then 1 else 0

/-- Canonical edge-diagonal vector `(1, 1, 0, 0)` over any commutative ring `R`. -/
def kEdge4 {R : Type*} [CommRing R] : Fin 4 → R :=
  fun μ => if μ.val = 0 ∨ μ.val = 1 then 1 else 0

/-- 24-cell Hadamard orthogonal matrix `H_4` in `W(F_4)`. -/
noncomputable def hadamard4R : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 =>
    match i.val, j.val with
    | 0, _ => 1 / 2
    | 1, 0 => 1 / 2 | 1, 1 => 1 / 2 | 1, 2 => -(1 / 2) | 1, 3 => -(1 / 2)
    | 2, 0 => 1 / 2 | 2, 1 => -(1 / 2) | 2, 2 => 1 / 2 | 2, 3 => -(1 / 2)
    | _, 0 => 1 / 2 | _, 1 => -(1 / 2) | _, 2 => -(1 / 2) | _, _ => 1 / 2

/-- Reflection `s_h` across `(1, 1, 1, 1) / 2` in `W(F_4)`. -/
noncomputable def wf4ReflectHR : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 => if i = j then 1 / 2 else -(1 / 2)

/-- Signed coordinate permutation matrix in `W(B_4) subset W(F_4)` acting by
    `(M *v k) mu = s mu * k (sigma mu)`. -/
def signedPermMat (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if j = σ i then s i else 0

/-- Left quaternion multiplication matrix `L(w + x i + y j + z k)` on `R^4` over any `[CommRing R]`. -/
def quatLeftMat {R : Type*} [CommRing R] (w x y z : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j : Fin 4 =>
    match i.val, j.val with
    | 0, 0 => w  | 0, 1 => -x | 0, 2 => -y | 0, 3 => -z
    | 1, 0 => x  | 1, 1 => w  | 1, 2 => -z | 1, 3 => y
    | 2, 0 => y  | 2, 1 => z  | 2, 2 => w  | 2, 3 => -x
    | 3, 0 => z  | 3, 1 => -y | 3, 2 => x  | 3, 3 => w
    | _, _ => 0

/-- Right quaternion multiplication matrix `R(w + x i + y j + z k)` on `R^4` over any `[CommRing R]`. -/
def quatRightMat {R : Type*} [CommRing R] (w x y z : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j : Fin 4 =>
    match i.val, j.val with
    | 0, 0 => w  | 0, 1 => -x | 0, 2 => -y | 0, 3 => -z
    | 1, 0 => x  | 1, 1 => w  | 1, 2 => z  | 1, 3 => -y
    | 2, 0 => y  | 2, 1 => -z | 2, 2 => w  | 2, 3 => x
    | 3, 0 => z  | 3, 1 => y  | 3, 2 => -x | 3, 3 => w
    | _, _ => 0

/-- Real `SO(4)` left-multiplication matrix of the `i`-th Hurwitz unit `hurwitz2T i` in `2T`. -/
noncomputable def hurwitz2TLeftMat (i : Fin 24) : Matrix (Fin 4) (Fin 4) ℝ :=
  let q := hurwitz2T i
  (1 / 2 : ℝ) • quatLeftMat (q.a : ℝ) (q.b : ℝ) (q.c : ℝ) (q.d : ℝ)

/-- Real `SO(4)` right-multiplication matrix of the `i`-th Hurwitz unit `hurwitz2T i` in `2T`. -/
noncomputable def hurwitz2TRightMat (i : Fin 24) : Matrix (Fin 4) (Fin 4) ℝ :=
  let q := hurwitz2T i
  (1 / 2 : ℝ) • quatRightMat (q.a : ℝ) (q.b : ℝ) (q.c : ℝ) (q.d : ℝ)

/-- Inductive subgroup closure `WF4Mem M` of `W(F_4) subset O(4)` generated by signed coordinate
    permutations `W(B_4)`, the 24-cell Hadamard reflection `hadamard4R`, the Weyl reflection
    `wf4ReflectHR`, and all 24 left and right `2T` Hurwitz unit rotations. -/
inductive WF4Mem : Matrix (Fin 4) (Fin 4) ℝ → Prop
  | one : WF4Mem 1
  | signedPerm (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) (hs : ∀ μ, s μ ^ 2 = 1) :
      WF4Mem (signedPermMat σ s)
  | hadamard : WF4Mem hadamard4R
  | reflectH : WF4Mem wf4ReflectHR
  | left2T (i : Fin 24) : WF4Mem (hurwitz2TLeftMat i)
  | right2T (i : Fin 24) : WF4Mem (hurwitz2TRightMat i)
  | mul {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : WF4Mem A) (hB : WF4Mem B) : WF4Mem (A * B)
  | transpose {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : WF4Mem A) : WF4Mem Aᵀ

private theorem sum_fin24_blocks {R : Type*} [AddCommMonoid R] (f : Fin 24 → R) :
    (∑ r : Fin 24, f r) =
      (f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩) +
      (f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩) +
      (f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩) +
      (f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩) +
      (f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ + f ⟨19, by decide⟩) +
      (f ⟨20, by decide⟩ + f ⟨21, by decide⟩ + f ⟨22, by decide⟩ + f ⟨23, by decide⟩) := by
  have h1 :
      (Finset.univ : Finset (Fin 24)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
         ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
         ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩,
         ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩,
         ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩} := by
    decide
  rw [h1]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true]
  abel

private theorem d4HarmonicP6_power_sum_form {R : Type*} [CommRing R] (k : Fin 4 → R) :
    d4HarmonicP6 k =
      16 * (∑ μ : Fin 4, k μ ^ 6) -
      20 * (∑ μ : Fin 4, k μ ^ 4) * (∑ μ : Fin 4, k μ ^ 2) +
      5 * (∑ μ : Fin 4, k μ ^ 2) ^ 3 := by
  unfold d4HarmonicP6
  simp only [Fin.sum_univ_four]
  ring

private theorem root24_block_pow6 {R : Type*} [CommRing R] (a b : R) :
    (a + b) ^ 6 + (a - b) ^ 6 + (-a + b) ^ 6 + (-a - b) ^ 6 =
      4 * a ^ 6 + 60 * a ^ 4 * b ^ 2 + 60 * a ^ 2 * b ^ 4 + 4 * b ^ 6 := by
  ring

private theorem root24_dot_pair01 {R : Type*} [CommRing R] (k : Fin 4 → R) :
    (∑ μ : Fin 4, (root24 ⟨0, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨1, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨2, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨3, by decide⟩ μ : R) * k μ) ^ 6 =
      4 * k 0 ^ 6 + 60 * k 0 ^ 4 * k 1 ^ 2 + 60 * k 0 ^ 2 * k 1 ^ 4 + 4 * k 1 ^ 6 := by
  have h0 : (∑ μ : Fin 4, (root24 ⟨0, by decide⟩ μ : R) * k μ) = k 0 + k 1 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h1 : (∑ μ : Fin 4, (root24 ⟨1, by decide⟩ μ : R) * k μ) = k 0 - k 1 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  have h2 : (∑ μ : Fin 4, (root24 ⟨2, by decide⟩ μ : R) * k μ) = -k 0 + k 1 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h3 : (∑ μ : Fin 4, (root24 ⟨3, by decide⟩ μ : R) * k μ) = -k 0 - k 1 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  rw [h0, h1, h2, h3, root24_block_pow6]

private theorem root24_dot_pair02 {R : Type*} [CommRing R] (k : Fin 4 → R) :
    (∑ μ : Fin 4, (root24 ⟨4, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨5, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨6, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨7, by decide⟩ μ : R) * k μ) ^ 6 =
      4 * k 0 ^ 6 + 60 * k 0 ^ 4 * k 2 ^ 2 + 60 * k 0 ^ 2 * k 2 ^ 4 + 4 * k 2 ^ 6 := by
  have h0 : (∑ μ : Fin 4, (root24 ⟨4, by decide⟩ μ : R) * k μ) = k 0 + k 2 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h1 : (∑ μ : Fin 4, (root24 ⟨5, by decide⟩ μ : R) * k μ) = k 0 - k 2 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  have h2 : (∑ μ : Fin 4, (root24 ⟨6, by decide⟩ μ : R) * k μ) = -k 0 + k 2 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h3 : (∑ μ : Fin 4, (root24 ⟨7, by decide⟩ μ : R) * k μ) = -k 0 - k 2 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  rw [h0, h1, h2, h3, root24_block_pow6]

private theorem root24_dot_pair03 {R : Type*} [CommRing R] (k : Fin 4 → R) :
    (∑ μ : Fin 4, (root24 ⟨8, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨9, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨10, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨11, by decide⟩ μ : R) * k μ) ^ 6 =
      4 * k 0 ^ 6 + 60 * k 0 ^ 4 * k 3 ^ 2 + 60 * k 0 ^ 2 * k 3 ^ 4 + 4 * k 3 ^ 6 := by
  have h0 : (∑ μ : Fin 4, (root24 ⟨8, by decide⟩ μ : R) * k μ) = k 0 + k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h1 : (∑ μ : Fin 4, (root24 ⟨9, by decide⟩ μ : R) * k μ) = k 0 - k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  have h2 : (∑ μ : Fin 4, (root24 ⟨10, by decide⟩ μ : R) * k μ) = -k 0 + k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h3 : (∑ μ : Fin 4, (root24 ⟨11, by decide⟩ μ : R) * k μ) = -k 0 - k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  rw [h0, h1, h2, h3, root24_block_pow6]

private theorem root24_dot_pair12 {R : Type*} [CommRing R] (k : Fin 4 → R) :
    (∑ μ : Fin 4, (root24 ⟨12, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨13, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨14, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨15, by decide⟩ μ : R) * k μ) ^ 6 =
      4 * k 1 ^ 6 + 60 * k 1 ^ 4 * k 2 ^ 2 + 60 * k 1 ^ 2 * k 2 ^ 4 + 4 * k 2 ^ 6 := by
  have h0 : (∑ μ : Fin 4, (root24 ⟨12, by decide⟩ μ : R) * k μ) = k 1 + k 2 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h1 : (∑ μ : Fin 4, (root24 ⟨13, by decide⟩ μ : R) * k μ) = k 1 - k 2 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  have h2 : (∑ μ : Fin 4, (root24 ⟨14, by decide⟩ μ : R) * k μ) = -k 1 + k 2 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h3 : (∑ μ : Fin 4, (root24 ⟨15, by decide⟩ μ : R) * k μ) = -k 1 - k 2 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  rw [h0, h1, h2, h3, root24_block_pow6]

private theorem root24_dot_pair13 {R : Type*} [CommRing R] (k : Fin 4 → R) :
    (∑ μ : Fin 4, (root24 ⟨16, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨17, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨18, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨19, by decide⟩ μ : R) * k μ) ^ 6 =
      4 * k 1 ^ 6 + 60 * k 1 ^ 4 * k 3 ^ 2 + 60 * k 1 ^ 2 * k 3 ^ 4 + 4 * k 3 ^ 6 := by
  have h0 : (∑ μ : Fin 4, (root24 ⟨16, by decide⟩ μ : R) * k μ) = k 1 + k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h1 : (∑ μ : Fin 4, (root24 ⟨17, by decide⟩ μ : R) * k μ) = k 1 - k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  have h2 : (∑ μ : Fin 4, (root24 ⟨18, by decide⟩ μ : R) * k μ) = -k 1 + k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h3 : (∑ μ : Fin 4, (root24 ⟨19, by decide⟩ μ : R) * k μ) = -k 1 - k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  rw [h0, h1, h2, h3, root24_block_pow6]

private theorem root24_dot_pair23 {R : Type*} [CommRing R] (k : Fin 4 → R) :
    (∑ μ : Fin 4, (root24 ⟨20, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨21, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨22, by decide⟩ μ : R) * k μ) ^ 6 +
    (∑ μ : Fin 4, (root24 ⟨23, by decide⟩ μ : R) * k μ) ^ 6 =
      4 * k 2 ^ 6 + 60 * k 2 ^ 4 * k 3 ^ 2 + 60 * k 2 ^ 2 * k 3 ^ 4 + 4 * k 3 ^ 6 := by
  have h0 : (∑ μ : Fin 4, (root24 ⟨20, by decide⟩ μ : R) * k μ) = k 2 + k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h1 : (∑ μ : Fin 4, (root24 ⟨21, by decide⟩ μ : R) * k μ) = k 2 - k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  have h2 : (∑ μ : Fin 4, (root24 ⟨22, by decide⟩ μ : R) * k μ) = -k 2 + k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]
  have h3 : (∑ μ : Fin 4, (root24 ⟨23, by decide⟩ μ : R) * k μ) = -k 2 - k 3 := by
    rw [Fin.sum_univ_four]; simp [root24]; ring
  rw [h0, h1, h2, h3, root24_block_pow6]

private theorem root24_sum_dot_pow6_eq {R : Type*} [CommRing R] (k : Fin 4 → R) :
    (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : R) * k μ) ^ 6) -
      15 * (∑ μ : Fin 4, k μ ^ 2) ^ 3 =
    -3 * d4HarmonicP6 k := by
  rw [sum_fin24_blocks (fun r => (∑ μ : Fin 4, (root24 r μ : R) * k μ) ^ 6),
    root24_dot_pair01, root24_dot_pair02, root24_dot_pair03,
    root24_dot_pair12, root24_dot_pair13, root24_dot_pair23, Fin.sum_univ_four]
  unfold d4HarmonicP6
  ring

private theorem d4HarmonicP6_second_diff {R : Type*} [CommRing R] (μ : Fin 4) (k : Fin 4 → R)
    (h : R) :
    d4HarmonicP6 (shiftCoord k μ h) + d4HarmonicP6 (shiftCoord k μ (-h)) - 2 * d4HarmonicP6 k =
      d4HarmonicP6D2 μ k * h ^ 2 + d4HarmonicP6D4 μ k * h ^ 4 + 2 * h ^ 6 := by
  fin_cases μ <;> simp [d4HarmonicP6, d4HarmonicP6D2, d4HarmonicP6D4, shiftCoord] <;> ring

private theorem d4HarmonicP6_laplacian_zero {R : Type*} [CommRing R] (k : Fin 4 → R) :
    (∑ μ : Fin 4, d4HarmonicP6D2 μ k) = 0 := by
  rw [Fin.sum_univ_four]
  simp only [d4HarmonicP6D2, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
  ring

private theorem signedPermMat_mulVec (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) (k : Fin 4 → ℝ)
    (μ : Fin 4) :
    ((signedPermMat σ s).mulVec k) μ = s μ * k (σ μ) := by
  simp only [Matrix.mulVec, dotProduct, signedPermMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ μ)]
  · simp only [↓reduceIte]
  · intro j _ hj
    simp only [hj, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (σ μ)) h

private theorem signedPermMat_orth_left (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ μ, s μ ^ 2 = 1) :
    (signedPermMat σ s)ᵀ * signedPermMat σ s = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedPermMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte]
      have hsq := hs (σ.symm j)
      linarith [sq (s (σ.symm j))]
    · simp only [hij, ↓reduceIte, mul_zero, Ne.symm hij]
  · intro m _ hm
    have hne : i ≠ σ m := by
      intro heq
      apply hm
      have := congrArg σ.symm heq
      simpa only [Equiv.symm_apply_apply] using this.symm
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (σ.symm i)) h

private theorem signedPermMat_orth_right (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ μ, s μ ^ 2 = 1) :
    signedPermMat σ s * (signedPermMat σ s)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedPermMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq := hs i
      linarith [sq (s i)]
    · have hne : σ i ≠ σ j := fun heq => hij (σ.injective heq)
      simp only [hne, hij, ↓reduceIte, mul_zero]
  · intro m _ hm
    simp only [hm, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (σ i)) h

private theorem d4HarmonicP6_signedPerm (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ μ, s μ ^ 2 = 1) (k : Fin 4 → ℝ) :
    d4HarmonicP6 ((signedPermMat σ s).mulVec k) = d4HarmonicP6 k := by
  have hPow2 : (∑ μ : Fin 4, ((signedPermMat σ s).mulVec k) μ ^ 2) = ∑ μ : Fin 4, k μ ^ 2 := by
    have h1 : ∀ μ : Fin 4, ((signedPermMat σ s).mulVec k) μ ^ 2 = k (σ μ) ^ 2 := by
      intro μ
      rw [signedPermMat_mulVec]
      have hsq := hs μ
      calc (s μ * k (σ μ)) ^ 2 = (s μ ^ 2) * k (σ μ) ^ 2 := by ring
        _ = 1 * k (σ μ) ^ 2 := by rw [hsq]
        _ = k (σ μ) ^ 2 := one_mul _
    simp_rw [h1]
    exact Equiv.sum_comp σ (fun μ => k μ ^ 2)
  have hPow4 : (∑ μ : Fin 4, ((signedPermMat σ s).mulVec k) μ ^ 4) = ∑ μ : Fin 4, k μ ^ 4 := by
    have h1 : ∀ μ : Fin 4, ((signedPermMat σ s).mulVec k) μ ^ 4 = k (σ μ) ^ 4 := by
      intro μ
      rw [signedPermMat_mulVec]
      have hsq := hs μ
      calc (s μ * k (σ μ)) ^ 4 = (s μ ^ 2) ^ 2 * k (σ μ) ^ 4 := by ring
        _ = 1 ^ 2 * k (σ μ) ^ 4 := by rw [hsq]
        _ = k (σ μ) ^ 4 := by ring
    simp_rw [h1]
    exact Equiv.sum_comp σ (fun μ => k μ ^ 4)
  have hPow6 : (∑ μ : Fin 4, ((signedPermMat σ s).mulVec k) μ ^ 6) = ∑ μ : Fin 4, k μ ^ 6 := by
    have h1 : ∀ μ : Fin 4, ((signedPermMat σ s).mulVec k) μ ^ 6 = k (σ μ) ^ 6 := by
      intro μ
      rw [signedPermMat_mulVec]
      have hsq := hs μ
      calc (s μ * k (σ μ)) ^ 6 = (s μ ^ 2) ^ 3 * k (σ μ) ^ 6 := by ring
        _ = 1 ^ 3 * k (σ μ) ^ 6 := by rw [hsq]
        _ = k (σ μ) ^ 6 := by ring
    simp_rw [h1]
    exact Equiv.sum_comp σ (fun μ => k μ ^ 6)
  rw [d4HarmonicP6_power_sum_form, d4HarmonicP6_power_sum_form, hPow2, hPow4, hPow6]

private theorem hadamard4R_orth :
    hadamard4Rᵀ * hadamard4R = 1 ∧ hadamard4R * hadamard4Rᵀ = 1 := by
  constructor <;>
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [hadamard4R] <;> norm_num

private theorem d4HarmonicP6_hadamard4R (k : Fin 4 → ℝ) :
    d4HarmonicP6 (hadamard4R.mulVec k) = d4HarmonicP6 k := by
  have h0 : hadamard4R.mulVec k 0 = (k 0 + k 1 + k 2 + k 3) / 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hadamard4R]; ring
  have h1 : hadamard4R.mulVec k 1 = (k 0 + k 1 - k 2 - k 3) / 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hadamard4R]; ring
  have h2 : hadamard4R.mulVec k 2 = (k 0 - k 1 + k 2 - k 3) / 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hadamard4R]; ring
  have h3 : hadamard4R.mulVec k 3 = (k 0 - k 1 - k 2 + k 3) / 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hadamard4R]; ring
  unfold d4HarmonicP6
  rw [h0, h1, h2, h3]
  ring

private theorem wf4ReflectHR_orth :
    wf4ReflectHRᵀ * wf4ReflectHR = 1 ∧ wf4ReflectHR * wf4ReflectHRᵀ = 1 := by
  constructor <;>
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [wf4ReflectHR] <;> norm_num

private theorem d4HarmonicP6_wf4ReflectHR (k : Fin 4 → ℝ) :
    d4HarmonicP6 (wf4ReflectHR.mulVec k) = d4HarmonicP6 k := by
  have h0 : wf4ReflectHR.mulVec k 0 = (k 0 - k 1 - k 2 - k 3) / 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, wf4ReflectHR]; ring
  have h1 : wf4ReflectHR.mulVec k 1 = (-k 0 + k 1 - k 2 - k 3) / 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, wf4ReflectHR]; ring
  have h2 : wf4ReflectHR.mulVec k 2 = (-k 0 - k 1 + k 2 - k 3) / 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, wf4ReflectHR]; ring
  have h3 : wf4ReflectHR.mulVec k 3 = (-k 0 - k 1 - k 2 + k 3) / 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, wf4ReflectHR]; ring
  unfold d4HarmonicP6
  rw [h0, h1, h2, h3]
  ring

private theorem quatLeftMat_orth_general {R : Type*} [CommRing R] (w x y z : R) :
    (quatLeftMat w x y z)ᵀ * quatLeftMat w x y z = (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) • 1 ∧
    quatLeftMat w x y z * (quatLeftMat w x y z)ᵀ = (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) • 1 := by
  constructor <;>
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [quatLeftMat] <;> ring

private theorem quatRightMat_orth_general {R : Type*} [CommRing R] (w x y z : R) :
    (quatRightMat w x y z)ᵀ * quatRightMat w x y z = (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) • 1 ∧
    quatRightMat w x y z * (quatRightMat w x y z)ᵀ = (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) • 1 := by
  constructor <;>
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [quatRightMat] <;> ring

private theorem hurwitz2T_normR (i : Fin 24) :
    ((hurwitz2T i).a : ℝ) ^ 2 + ((hurwitz2T i).b : ℝ) ^ 2 +
    ((hurwitz2T i).c : ℝ) ^ 2 + ((hurwitz2T i).d : ℝ) ^ 2 = 4 := by
  have hNormZ : quat2Norm4 (hurwitz2T i) = 4 := hurwitz2T_norm4 _ (hurwitz2T_mem i)
  have hQ := congrArg (Int.cast : ℤ → ℝ) hNormZ
  unfold quat2Norm4 quat2Dot at hQ
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hQ
  linarith [sq ((hurwitz2T i).a : ℝ), sq ((hurwitz2T i).b : ℝ),
    sq ((hurwitz2T i).c : ℝ), sq ((hurwitz2T i).d : ℝ)]

private theorem hurwitz2TLeftMat_orth (i : Fin 24) :
    (hurwitz2TLeftMat i)ᵀ * hurwitz2TLeftMat i = 1 ∧
    hurwitz2TLeftMat i * (hurwitz2TLeftMat i)ᵀ = 1 := by
  have hN := hurwitz2T_normR i
  unfold hurwitz2TLeftMat
  constructor
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (quatLeftMat_orth_general _ _ _ _).1, hN, smul_smul]
    norm_num
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (quatLeftMat_orth_general _ _ _ _).2, hN, smul_smul]
    norm_num

private theorem hurwitz2TRightMat_orth (i : Fin 24) :
    (hurwitz2TRightMat i)ᵀ * hurwitz2TRightMat i = 1 ∧
    hurwitz2TRightMat i * (hurwitz2TRightMat i)ᵀ = 1 := by
  have hN := hurwitz2T_normR i
  unfold hurwitz2TRightMat
  constructor
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (quatRightMat_orth_general _ _ _ _).1, hN, smul_smul]
    norm_num
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (quatRightMat_orth_general _ _ _ _).2, hN, smul_smul]
    norm_num

private theorem quatLeftMat_mulVec_eval (w x y z : ℝ) (k : Fin 4 → ℝ) :
    (quatLeftMat w x y z).mulVec k 0 = w * k 0 - x * k 1 - y * k 2 - z * k 3 ∧
    (quatLeftMat w x y z).mulVec k 1 = x * k 0 + w * k 1 - z * k 2 + y * k 3 ∧
    (quatLeftMat w x y z).mulVec k 2 = y * k 0 + z * k 1 + w * k 2 - x * k 3 ∧
    (quatLeftMat w x y z).mulVec k 3 = z * k 0 - y * k 1 + x * k 2 + w * k 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, quatLeftMat] <;> ring

private theorem quatRightMat_mulVec_eval (w x y z : ℝ) (k : Fin 4 → ℝ) :
    (quatRightMat w x y z).mulVec k 0 = w * k 0 - x * k 1 - y * k 2 - z * k 3 ∧
    (quatRightMat w x y z).mulVec k 1 = x * k 0 + w * k 1 + z * k 2 - y * k 3 ∧
    (quatRightMat w x y z).mulVec k 2 = y * k 0 - z * k 1 + w * k 2 + x * k 3 ∧
    (quatRightMat w x y z).mulVec k 3 = z * k 0 + y * k 1 - x * k 2 + w * k 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, quatRightMat] <;> ring

private theorem d4HarmonicP6_smul (c : ℝ) (k : Fin 4 → ℝ) :
    d4HarmonicP6 (c • k) = c ^ 6 * d4HarmonicP6 k := by
  simp only [d4HarmonicP6, Pi.smul_apply, smul_eq_mul]
  ring

private theorem d4HarmonicP6_hurwitz2T_left_half (sa sb sc sd : ℝ)
    (ha : sa ^ 2 = 1) (hb : sb ^ 2 = 1) (hc : sc ^ 2 = 1) (hd : sd ^ 2 = 1) (k : Fin 4 → ℝ) :
    d4HarmonicP6 (((1 / 2 : ℝ) • quatLeftMat sa sb sc sd).mulVec k) = d4HarmonicP6 k := by
  rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
  obtain ⟨h0, h1, h2, h3⟩ := quatLeftMat_mulVec_eval sa sb sc sd k
  unfold d4HarmonicP6
  rw [h0, h1, h2, h3]
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
  rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
  rcases sq_eq_one_iff.mp hc with rfl | rfl <;>
  rcases sq_eq_one_iff.mp hd with rfl | rfl <;> ring

private theorem d4HarmonicP6_hurwitz2T_right_half (sa sb sc sd : ℝ)
    (ha : sa ^ 2 = 1) (hb : sb ^ 2 = 1) (hc : sc ^ 2 = 1) (hd : sd ^ 2 = 1) (k : Fin 4 → ℝ) :
    d4HarmonicP6 (((1 / 2 : ℝ) • quatRightMat sa sb sc sd).mulVec k) = d4HarmonicP6 k := by
  rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
  obtain ⟨h0, h1, h2, h3⟩ := quatRightMat_mulVec_eval sa sb sc sd k
  unfold d4HarmonicP6
  rw [h0, h1, h2, h3]
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
  rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
  rcases sq_eq_one_iff.mp hc with rfl | rfl <;>
  rcases sq_eq_one_iff.mp hd with rfl | rfl <;> ring

private theorem d4HarmonicP6_hurwitz2TLeft (i : Fin 24) (k : Fin 4 → ℝ) :
    d4HarmonicP6 ((hurwitz2TLeftMat i).mulVec k) = d4HarmonicP6 k := by
  fin_cases i
  · -- ±1, ±i, ±j, ±k (8 axial units)
    unfold hurwitz2TLeftMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatLeftMat_mulVec_eval 2 0 0 0 k
    unfold d4HarmonicP6; simp only [Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TLeftMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatLeftMat_mulVec_eval (-2) 0 0 0 k
    unfold d4HarmonicP6; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TLeftMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatLeftMat_mulVec_eval 0 2 0 0 k
    unfold d4HarmonicP6; simp only [Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TLeftMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatLeftMat_mulVec_eval 0 (-2) 0 0 k
    unfold d4HarmonicP6; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TLeftMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatLeftMat_mulVec_eval 0 0 2 0 k
    unfold d4HarmonicP6; simp only [Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TLeftMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatLeftMat_mulVec_eval 0 0 (-2) 0 k
    unfold d4HarmonicP6; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TLeftMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatLeftMat_mulVec_eval 0 0 0 2 k
    unfold d4HarmonicP6; simp only [Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TLeftMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatLeftMat_mulVec_eval 0 0 0 (-2) k
    unfold d4HarmonicP6; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  all_goals
    unfold hurwitz2TLeftMat hurwitz2T
    dsimp only
    simp only [Int.cast_one, Int.cast_neg]
    exact d4HarmonicP6_hurwitz2T_left_half _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) k

private theorem d4HarmonicP6_hurwitz2TRight (i : Fin 24) (k : Fin 4 → ℝ) :
    d4HarmonicP6 ((hurwitz2TRightMat i).mulVec k) = d4HarmonicP6 k := by
  fin_cases i
  · unfold hurwitz2TRightMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatRightMat_mulVec_eval 2 0 0 0 k
    unfold d4HarmonicP6; simp only [Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TRightMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatRightMat_mulVec_eval (-2) 0 0 0 k
    unfold d4HarmonicP6; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TRightMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatRightMat_mulVec_eval 0 2 0 0 k
    unfold d4HarmonicP6; simp only [Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TRightMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatRightMat_mulVec_eval 0 (-2) 0 0 k
    unfold d4HarmonicP6; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TRightMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatRightMat_mulVec_eval 0 0 2 0 k
    unfold d4HarmonicP6; simp only [Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TRightMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatRightMat_mulVec_eval 0 0 (-2) 0 k
    unfold d4HarmonicP6; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TRightMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatRightMat_mulVec_eval 0 0 0 2 k
    unfold d4HarmonicP6; simp only [Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  · unfold hurwitz2TRightMat hurwitz2T
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul]
    obtain ⟨h0, h1, h2, h3⟩ := quatRightMat_mulVec_eval 0 0 0 (-2) k
    unfold d4HarmonicP6; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at *; rw [h0, h1, h2, h3]; ring
  all_goals
    unfold hurwitz2TRightMat hurwitz2T
    dsimp only
    simp only [Int.cast_one, Int.cast_neg]
    exact d4HarmonicP6_hurwitz2T_right_half _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) k

private theorem wf4Mem_orth_and_invariance (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : WF4Mem M) :
    (Mᵀ * M = 1 ∧ M * Mᵀ = 1) ∧ ∀ k : Fin 4 → ℝ, d4HarmonicP6 (M.mulVec k) = d4HarmonicP6 k := by
  induction hM with
  | one =>
    refine ⟨⟨by simp, by simp⟩, fun k => by simp⟩
  | signedPerm σ s hs =>
    exact ⟨⟨signedPermMat_orth_left σ s hs, signedPermMat_orth_right σ s hs⟩,
      d4HarmonicP6_signedPerm σ s hs⟩
  | hadamard =>
    exact ⟨hadamard4R_orth, d4HarmonicP6_hadamard4R⟩
  | reflectH =>
    exact ⟨wf4ReflectHR_orth, d4HarmonicP6_wf4ReflectHR⟩
  | left2T i =>
    exact ⟨hurwitz2TLeftMat_orth i, d4HarmonicP6_hurwitz2TLeft i⟩
  | right2T i =>
    exact ⟨hurwitz2TRightMat_orth i, d4HarmonicP6_hurwitz2TRight i⟩
  | @mul A B _ _ ihA ihB =>
    rcases ihA with ⟨⟨hAL, hAR⟩, hAP⟩
    rcases ihB with ⟨⟨hBL, hBR⟩, hBP⟩
    refine ⟨⟨?_, ?_⟩, fun k => ?_⟩
    · rw [Matrix.transpose_mul]
      calc Bᵀ * Aᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B := by simp only [Matrix.mul_assoc]
        _ = Bᵀ * 1 * B := by rw [hAL]
        _ = Bᵀ * B := by rw [Matrix.mul_one]
        _ = 1 := hBL
    · rw [Matrix.transpose_mul]
      calc A * B * (Bᵀ * Aᵀ) = A * (B * Bᵀ) * Aᵀ := by simp only [Matrix.mul_assoc]
        _ = A * 1 * Aᵀ := by rw [hBR]
        _ = A * Aᵀ := by rw [Matrix.mul_one]
        _ = 1 := hAR
    · rw [← Matrix.mulVec_mulVec, hAP, hBP]
  | @transpose A _ ihA =>
    rcases ihA with ⟨⟨hAL, hAR⟩, hAP⟩
    refine ⟨⟨by rw [Matrix.transpose_transpose]; exact hAR,
             by rw [Matrix.transpose_transpose]; exact hAL⟩, fun k => ?_⟩
    have hInv := hAP (Aᵀ.mulVec k)
    rw [Matrix.mulVec_mulVec, hAR, Matrix.one_mulVec] at hInv
    exact hInv.symm

/-- Headline Theorem 1 (`D_4` Degree-6 Harmonic Anisotropy and Exact `W(F_4)` Floor):
    1. Over any commutative ring `R`, the sixth moment of `Work.Base.D4.root24` splits identically as
       `∑_r (r · k)^6 - 15 (|k|^2)^3 = -3 P_6(k)`.
    2. `P_6` is strictly harmonic in `R^4`: `d4HarmonicP6D2 mu k` is the exact `h^2` second
       derivative coefficient in the symmetric second-difference expansion along every axis `mu`,
       and `∑_mu d4HarmonicP6D2 mu k = 0`.
    3. Normalized 6th moments exhibit the exact `3 : 2` splitting between `kEdge4 = (1, 1, 0, 0)`
       (`144 / 2^3 = 18`, `P_6 = -8`) and `kAxis4 = (1, 0, 0, 0)` (`12 / 1^3 = 12`, `P_6 = 1`).
    4. Every element `M` of the Weyl group `W(F_4)` (generated by signed coordinate permutations,
       `hadamard4R`, `wf4ReflectHR`, and all 24 left/right `2T` Hurwitz actions) is orthogonal and
       leaves `P_6` strictly invariant, so ANY finite `W(F_4)` / `2T` probability average satisfies
       `∑_j w_j P_6(g_j k) = 1 * P_6(k)` with residual factor identically `1`. -/
theorem thm_sdlc_d4_degree6_harmonic_anisotropy_and_wf4_floor :
    -- 1. Polymorphic [CommRing R] 6th-moment harmonic residual identity
    (∀ (R : Type) [CommRing R] (k : Fin 4 → R),
      (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : R) * k μ) ^ 6) -
        15 * (∑ μ : Fin 4, k μ ^ 2) ^ 3 =
      -3 * d4HarmonicP6 k) ∧
    -- 2. Exact R^4 harmonicity of P_6 with certified second-difference Taylor derivative
    (∀ (R : Type) [CommRing R] (k : Fin 4 → R),
      (∀ (μ : Fin 4) (h : R),
        d4HarmonicP6 (shiftCoord k μ h) + d4HarmonicP6 (shiftCoord k μ (-h)) - 2 * d4HarmonicP6 k =
          d4HarmonicP6D2 μ k * h ^ 2 + d4HarmonicP6D4 μ k * h ^ 4 + 2 * h ^ 6) ∧
      (∑ μ : Fin 4, d4HarmonicP6D2 μ k) = 0) ∧
    -- 3. Exact 3 : 2 directional splitting between (1, 1, 0, 0) and (1, 0, 0, 0)
    ((∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℚ) * kEdge4 μ) ^ 6) /
        (∑ μ : Fin 4, (kEdge4 (R := ℚ) μ) ^ 2) ^ 3 = 18 ∧
     (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℚ) * kAxis4 μ) ^ 6) /
        (∑ μ : Fin 4, (kAxis4 (R := ℚ) μ) ^ 2) ^ 3 = 12 ∧
     2 * ((∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℚ) * kEdge4 μ) ^ 6) /
        (∑ μ : Fin 4, (kEdge4 (R := ℚ) μ) ^ 2) ^ 3) =
     3 * ((∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℚ) * kAxis4 μ) ^ 6) /
        (∑ μ : Fin 4, (kAxis4 (R := ℚ) μ) ^ 2) ^ 3) ∧
     d4HarmonicP6 (kEdge4 (R := ℚ)) = -8 ∧
     d4HarmonicP6 (kAxis4 (R := ℚ)) = 1) ∧
    -- 4. Full W(F_4) / 2T invariance and finite-average floor = 1
    ((∀ M : Matrix (Fin 4) (Fin 4) ℝ, WF4Mem M →
        (Mᵀ * M = 1 ∧ M * Mᵀ = 1) ∧ ∀ k : Fin 4 → ℝ, d4HarmonicP6 (M.mulVec k) = d4HarmonicP6 k) ∧
     (∀ (m : ℕ) (g : Fin m → Matrix (Fin 4) (Fin 4) ℝ) (w : Fin m → ℝ) (k : Fin 4 → ℝ),
        (∀ j : Fin m, WF4Mem (g j)) → (∑ j : Fin m, w j) = 1 →
        (∑ j : Fin m, w j * d4HarmonicP6 ((g j).mulVec k)) = d4HarmonicP6 k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ k
    exact root24_sum_dot_pow6_eq k
  · intro R _ k
    exact ⟨fun μ h => d4HarmonicP6_second_diff μ k h, d4HarmonicP6_laplacian_zero k⟩
  · have hpEdge : d4HarmonicP6 (kEdge4 (R := ℚ)) = -8 := by
      simp [d4HarmonicP6, kEdge4]; norm_num
    have hpAxis : d4HarmonicP6 (kAxis4 (R := ℚ)) = 1 := by
      simp [d4HarmonicP6, kAxis4]
    have hnEdge : (∑ μ : Fin 4, (kEdge4 (R := ℚ) μ) ^ 2) = 2 := by
      rw [Fin.sum_univ_four]; simp [kEdge4]; norm_num
    have hnAxis : (∑ μ : Fin 4, (kAxis4 (R := ℚ) μ) ^ 2) = 1 := by
      rw [Fin.sum_univ_four]; simp [kAxis4]
    have hEdge :
        (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℚ) * kEdge4 μ) ^ 6) = 144 := by
      have h := root24_sum_dot_pow6_eq (kEdge4 (R := ℚ))
      rw [hpEdge, hnEdge] at h
      linarith
    have hAxis :
        (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℚ) * kAxis4 μ) ^ 6) = 12 := by
      have h := root24_sum_dot_pow6_eq (kAxis4 (R := ℚ))
      rw [hpAxis, hnAxis] at h
      linarith
    rw [hEdge, hAxis, hnEdge, hnAxis]
    exact ⟨by norm_num, by norm_num, by norm_num, hpEdge, hpAxis⟩
  · refine ⟨wf4Mem_orth_and_invariance, ?_⟩
    intro m g w k hg hw
    have hEach : ∀ j : Fin m, w j * d4HarmonicP6 ((g j).mulVec k) = w j * d4HarmonicP6 k := by
      intro j
      rw [(wf4Mem_orth_and_invariance (g j) (hg j)).2 k]
    simp_rw [hEach, ← Finset.sum_mul, hw, one_mul]

/-! ## Section 2: `Sym^2_0(R^4) = 3 x 3` Orthogonal Basis and Single-Generator Obstruction -/

/-- Left multiplication matrix `L_a` for pure imaginary quaternion unit `a in {i, j, k}`. -/
def imagLeftMat {R : Type*} [CommRing R] (a : Fin 3) : Matrix (Fin 4) (Fin 4) R :=
  match a.val with
  | 0 => quatLeftMat 0 1 0 0
  | 1 => quatLeftMat 0 0 1 0
  | _ => quatLeftMat 0 0 0 1

/-- Right multiplication matrix `R_b` for pure imaginary quaternion unit `b in {i, j, k}`. -/
def imagRightMat {R : Type*} [CommRing R] (b : Fin 3) : Matrix (Fin 4) (Fin 4) R :=
  match b.val with
  | 0 => quatRightMat 0 1 0 0
  | 1 => quatRightMat 0 0 1 0
  | _ => quatRightMat 0 0 0 1

/-- Exact integer orthogonal basis `E_{a,b} = L_a R_b` (`a, b in {0, 1, 2}`) of traceless symmetric
    `4 x 4` matrices `Sym^2_0(R^4)`. -/
def sym2BasisMat {R : Type*} [CommRing R] (a b : Fin 3) : Matrix (Fin 4) (Fin 4) R :=
  imagLeftMat a * imagRightMat b

/-- Explicit integer lookup table for `E_{a,b} = L_a R_b` (`a, b in {0, 1, 2}`). -/
def sym2BasisEntry (a b : Fin 3) (i j : Fin 4) : ℤ :=
  match a.val, b.val with
  | 0, 0 =>
    match i.val, j.val with
    | 0, 0 => -1 | 1, 1 => -1 | 2, 2 => 1 | 3, 3 => 1 | _, _ => 0
  | 0, 1 =>
    match i.val, j.val with
    | 0, 3 => 1 | 1, 2 => -1 | 2, 1 => -1 | 3, 0 => 1 | _, _ => 0
  | 0, 2 =>
    match i.val, j.val with
    | 0, 2 => -1 | 1, 3 => -1 | 2, 0 => -1 | 3, 1 => -1 | _, _ => 0
  | 1, 0 =>
    match i.val, j.val with
    | 0, 3 => -1 | 1, 2 => -1 | 2, 1 => -1 | 3, 0 => -1 | _, _ => 0
  | 1, 1 =>
    match i.val, j.val with
    | 0, 0 => -1 | 1, 1 => 1 | 2, 2 => -1 | 3, 3 => 1 | _, _ => 0
  | 1, 2 =>
    match i.val, j.val with
    | 0, 1 => 1 | 1, 0 => 1 | 2, 3 => -1 | 3, 2 => -1 | _, _ => 0
  | 2, 0 =>
    match i.val, j.val with
    | 0, 2 => 1 | 1, 3 => -1 | 2, 0 => 1 | 3, 1 => -1 | _, _ => 0
  | 2, 1 =>
    match i.val, j.val with
    | 0, 1 => -1 | 1, 0 => -1 | 2, 3 => -1 | 3, 2 => -1 | _, _ => 0
  | _, _ =>
    match i.val, j.val with
    | 0, 0 => -1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0

/-- Unnormalized `SO(3)` adjoint matrix `N(q) Ad(q)` of quaternion `q = w + x i + y j + z k`,
    whose `(c, a)` entry is the `c`-component of `q e_a conj(q)`. -/
def adQuatUnnorm {R : Type*} [CommRing R] (w x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r c : Fin 3 =>
    match r.val, c.val with
    | 0, 0 => w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2
    | 0, 1 => 2 * (x * y - w * z)
    | 0, 2 => 2 * (x * z + w * y)
    | 1, 0 => 2 * (x * y + w * z)
    | 1, 1 => w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2
    | 1, 2 => 2 * (y * z - w * x)
    | 2, 0 => 2 * (x * z - w * y)
    | 2, 1 => 2 * (y * z + w * x)
    | _, _ => w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2

/-- Normalized `SO(3)` adjoint rotation matrix `Ad(q) = (1 / N(q)) (N(q) Ad(q))` over `R`. -/
noncomputable def adQuatR (w x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2)) • adQuatUnnorm w x y z

/-- Normalized `SO(4)` left-multiplication matrix `R_q = (1 / sqrt(N(q))) L_q` for `q = a + b i`. -/
noncomputable def axisRotMat (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / Real.sqrt (a ^ 2 + b ^ 2)) • quatLeftMat a b 0 0

private theorem quatLeftMat_intCast (w x y z : ℤ) (i j : Fin 4) :
    quatLeftMat (R := ℝ) (w : ℝ) (x : ℝ) (y : ℝ) (z : ℝ) i j =
      ((quatLeftMat (R := ℤ) w x y z i j : ℤ) : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [quatLeftMat, Matrix.of_apply, Int.cast_neg]

private theorem quatRightMat_intCast (w x y z : ℤ) (i j : Fin 4) :
    quatRightMat (R := ℝ) (w : ℝ) (x : ℝ) (y : ℝ) (z : ℝ) i j =
      ((quatRightMat (R := ℤ) w x y z i j : ℤ) : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [quatRightMat, Matrix.of_apply, Int.cast_neg]

private theorem imagLeftMat_intCast (a : Fin 3) (i j : Fin 4) :
    imagLeftMat (R := ℝ) a i j = ((imagLeftMat (R := ℤ) a i j : ℤ) : ℝ) := by
  fin_cases a
  · simpa only [imagLeftMat, Fin.val_zero, Int.cast_zero, Int.cast_one] using
      quatLeftMat_intCast 0 1 0 0 i j
  · simpa only [imagLeftMat, Fin.val_one, Int.cast_zero, Int.cast_one] using
      quatLeftMat_intCast 0 0 1 0 i j
  · simpa only [imagLeftMat, Fin.val_two, Int.cast_zero, Int.cast_one] using
      quatLeftMat_intCast 0 0 0 1 i j

private theorem imagRightMat_intCast (b : Fin 3) (i j : Fin 4) :
    imagRightMat (R := ℝ) b i j = ((imagRightMat (R := ℤ) b i j : ℤ) : ℝ) := by
  fin_cases b
  · simpa only [imagRightMat, Fin.val_zero, Int.cast_zero, Int.cast_one] using
      quatRightMat_intCast 0 1 0 0 i j
  · simpa only [imagRightMat, Fin.val_one, Int.cast_zero, Int.cast_one] using
      quatRightMat_intCast 0 0 1 0 i j
  · simpa only [imagRightMat, Fin.val_two, Int.cast_zero, Int.cast_one] using
      quatRightMat_intCast 0 0 0 1 i j

private theorem sym2BasisMat_eq_entry_int :
    ∀ a b : Fin 3, sym2BasisMat (R := ℤ) a b = Matrix.of (sym2BasisEntry a b) := by
  decide

private theorem sym2BasisMat_eq_entry_real (a b : Fin 3) (i j : Fin 4) :
    sym2BasisMat (R := ℝ) a b i j = (sym2BasisEntry a b i j : ℝ) := by
  have hZ : sym2BasisMat (R := ℤ) a b i j = sym2BasisEntry a b i j :=
    congrFun (congrFun (sym2BasisMat_eq_entry_int a b) i) j
  rw [← hZ]
  simp only [sym2BasisMat, Matrix.mul_apply, imagLeftMat_intCast, imagRightMat_intCast,
    Int.cast_sum, Int.cast_mul]

private theorem sym2BasisMat_symm_int :
    ∀ a b : Fin 3, (sym2BasisMat (R := ℤ) a b)ᵀ = sym2BasisMat (R := ℤ) a b := by
  decide

private theorem sym2BasisMat_trace_int :
    ∀ a b : Fin 3, (sym2BasisMat (R := ℤ) a b).trace = 0 := by
  decide

private theorem sym2BasisMat_orth_int :
    ∀ a b c d : Fin 3,
      (sym2BasisMat (R := ℤ) a b * sym2BasisMat (R := ℤ) c d).trace =
        if a = c ∧ b = d then 4 else 0 := by
  decide

private theorem sym2_trace_basis (M : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 3) :
    (M * sym2BasisMat (R := ℝ) a b).trace =
      ∑ i : Fin 4, ∑ j : Fin 4, M i j * (sym2BasisEntry a b j i : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sym2BasisMat_eq_entry_real]

private theorem sym2_traceless_expand (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hSym : Mᵀ = M) (hTr : M.trace = 0) :
    M = (1 / 4 : ℝ) •
      ∑ a : Fin 3, ∑ b : Fin 3,
        (M * sym2BasisMat (R := ℝ) a b).trace • sym2BasisMat (R := ℝ) a b := by
  have hS : ∀ i j : Fin 4, M j i = M i j := fun i j => by
    have hij := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X i j) hSym
    simpa only [Matrix.transpose_apply] using hij
  have hTrExp : M 0 0 + M 1 1 + M 2 2 + M 3 3 = 0 := by
    simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_four] using hTr
  have hT00 : (M * sym2BasisMat (R := ℝ) 0 0).trace = -M 0 0 - M 1 1 + M 2 2 + M 3 3 := by
    rw [sym2_trace_basis]
    simp only [Fin.sum_univ_four, sym2BasisEntry, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, Int.cast_zero, Int.cast_one, Int.cast_neg]
    ring
  have hT01 : (M * sym2BasisMat (R := ℝ) 0 1).trace = 2 * M 0 3 - 2 * M 1 2 := by
    rw [sym2_trace_basis]
    simp only [Fin.sum_univ_four, sym2BasisEntry, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, Int.cast_zero, Int.cast_one, Int.cast_neg, hS 0 3, hS 1 2]
    ring
  have hT02 : (M * sym2BasisMat (R := ℝ) 0 2).trace = -2 * M 0 2 - 2 * M 1 3 := by
    rw [sym2_trace_basis]
    simp only [Fin.sum_univ_four, sym2BasisEntry, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, Int.cast_zero, Int.cast_one, Int.cast_neg, hS 0 2, hS 1 3]
    ring
  have hT10 : (M * sym2BasisMat (R := ℝ) 1 0).trace = -2 * M 0 3 - 2 * M 1 2 := by
    rw [sym2_trace_basis]
    simp only [Fin.sum_univ_four, sym2BasisEntry, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, Int.cast_zero, Int.cast_one, Int.cast_neg, hS 0 3, hS 1 2]
    ring
  have hT11 : (M * sym2BasisMat (R := ℝ) 1 1).trace = -M 0 0 + M 1 1 - M 2 2 + M 3 3 := by
    rw [sym2_trace_basis]
    simp only [Fin.sum_univ_four, sym2BasisEntry, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, Int.cast_zero, Int.cast_one, Int.cast_neg]
    ring
  have hT12 : (M * sym2BasisMat (R := ℝ) 1 2).trace = 2 * M 0 1 - 2 * M 2 3 := by
    rw [sym2_trace_basis]
    simp only [Fin.sum_univ_four, sym2BasisEntry, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, Int.cast_zero, Int.cast_one, Int.cast_neg, hS 0 1, hS 2 3]
    ring
  have hT20 : (M * sym2BasisMat (R := ℝ) 2 0).trace = 2 * M 0 2 - 2 * M 1 3 := by
    rw [sym2_trace_basis]
    simp only [Fin.sum_univ_four, sym2BasisEntry, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, Int.cast_zero, Int.cast_one, Int.cast_neg, hS 0 2, hS 1 3]
    ring
  have hT21 : (M * sym2BasisMat (R := ℝ) 2 1).trace = -2 * M 0 1 - 2 * M 2 3 := by
    rw [sym2_trace_basis]
    simp only [Fin.sum_univ_four, sym2BasisEntry, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, Int.cast_zero, Int.cast_one, Int.cast_neg, hS 0 1, hS 2 3]
    ring
  have hT22 : (M * sym2BasisMat (R := ℝ) 2 2).trace = -M 0 0 + M 1 1 + M 2 2 - M 3 3 := by
    rw [sym2_trace_basis]
    simp only [Fin.sum_univ_four, sym2BasisEntry, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, Int.cast_zero, Int.cast_one, Int.cast_neg]
    ring
  ext i j
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    hT00, hT01, hT02, hT10, hT11, hT12, hT20, hT21, hT22, sym2BasisMat_eq_entry_real]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    simp only [sym2BasisEntry, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      Int.cast_zero, Int.cast_one, Int.cast_neg] <;>
    (try rw [hS 0 1]) <;> (try rw [hS 0 2]) <;> (try rw [hS 0 3]) <;>
    (try rw [hS 1 2]) <;> (try rw [hS 1 3]) <;> (try rw [hS 2 3]) <;>
    linarith [hTrExp]

private theorem quatLeftMat_transpose (w x y z : ℝ) :
    (quatLeftMat w x y z)ᵀ = quatLeftMat w (-x) (-y) (-z) := by
  ext i j
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [quatLeftMat, Matrix.of_apply] <;> ring

private theorem quatLeftMat_mul (w1 x1 y1 z1 w2 x2 y2 z2 : ℝ) :
    quatLeftMat w1 x1 y1 z1 * quatLeftMat w2 x2 y2 z2 =
      quatLeftMat
        (w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2)
        (w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2)
        (w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2)
        (w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [quatLeftMat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three] <;> ring

private theorem quatLeftMat_comm_quatRightMat (w1 x1 y1 z1 w2 x2 y2 z2 : ℝ) :
    quatLeftMat w1 x1 y1 z1 * quatRightMat w2 x2 y2 z2 =
      quatRightMat w2 x2 y2 z2 * quatLeftMat w1 x1 y1 z1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [quatLeftMat, quatRightMat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three] <;> ring

private theorem quatLeftMat_imag_decomp (c0 c1 c2 : ℝ) :
    c0 • imagLeftMat (R := ℝ) 0 + c1 • imagLeftMat (R := ℝ) 1 + c2 • imagLeftMat (R := ℝ) 2 =
      quatLeftMat 0 c0 c1 c2 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, imagLeftMat,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  fin_cases i <;> fin_cases j <;>
    simp only [quatLeftMat, Matrix.of_apply] <;> ring

private theorem quatLeftMat_conj_imagLeftMat (w x y z : ℝ) (a : Fin 3) :
    quatLeftMat w x y z * imagLeftMat (R := ℝ) a * (quatLeftMat w x y z)ᵀ =
      ∑ c : Fin 3, adQuatUnnorm w x y z c a • imagLeftMat (R := ℝ) c := by
  rw [quatLeftMat_transpose, Fin.sum_univ_three, quatLeftMat_imag_decomp]
  fin_cases a <;>
  · simp only [imagLeftMat, Fin.val_zero, Fin.val_one, Fin.val_two,
      quatLeftMat_mul, adQuatUnnorm, Matrix.of_apply]
    congr 1 <;> ring

private theorem quatLeftMat_intertwine_unnorm (w x y z : ℝ) (a b : Fin 3) :
    quatLeftMat w x y z * sym2BasisMat (R := ℝ) a b * (quatLeftMat w x y z)ᵀ =
      ∑ c : Fin 3, adQuatUnnorm w x y z c a • sym2BasisMat (R := ℝ) c b := by
  have hComm : imagRightMat (R := ℝ) b * (quatLeftMat w x y z)ᵀ =
      (quatLeftMat w x y z)ᵀ * imagRightMat (R := ℝ) b := by
    rw [quatLeftMat_transpose]
    fin_cases b
    · simpa only [imagRightMat, Fin.val_zero] using
        (quatLeftMat_comm_quatRightMat w (-x) (-y) (-z) 0 1 0 0).symm
    · simpa only [imagRightMat, Fin.val_one] using
        (quatLeftMat_comm_quatRightMat w (-x) (-y) (-z) 0 0 1 0).symm
    · simpa only [imagRightMat, Fin.val_two] using
        (quatLeftMat_comm_quatRightMat w (-x) (-y) (-z) 0 0 0 1).symm
  calc
    quatLeftMat w x y z * sym2BasisMat (R := ℝ) a b * (quatLeftMat w x y z)ᵀ
        = quatLeftMat w x y z * imagLeftMat a * (imagRightMat b * (quatLeftMat w x y z)ᵀ) := by
          simp only [sym2BasisMat, Matrix.mul_assoc]
    _ = (quatLeftMat w x y z * imagLeftMat a * (quatLeftMat w x y z)ᵀ) * imagRightMat b := by
          rw [hComm]
          simp only [Matrix.mul_assoc]
    _ = (∑ c : Fin 3, adQuatUnnorm w x y z c a • imagLeftMat c) * imagRightMat b := by
          rw [quatLeftMat_conj_imagLeftMat]
    _ = ∑ c : Fin 3, adQuatUnnorm w x y z c a • sym2BasisMat (R := ℝ) c b := by
          simp only [Finset.sum_mul, Matrix.smul_mul, sym2BasisMat]

private theorem quatLeftMat_intertwine (w x y z : ℝ)
    (hN : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) (a b : Fin 3) :
    quatLeftMat w x y z * sym2BasisMat (R := ℝ) a b * (quatLeftMat w x y z)ᵀ =
      (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) •
        ∑ c : Fin 3, adQuatR w x y z c a • sym2BasisMat (R := ℝ) c b := by
  rw [quatLeftMat_intertwine_unnorm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [adQuatR, Matrix.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  field_simp [hN]

private theorem axisQuat_fixes_E_i (a b : ℝ) (bIdx : Fin 3) :
    quatLeftMat a b 0 0 * sym2BasisMat (R := ℝ) 0 bIdx * (quatLeftMat a b 0 0)ᵀ =
      (a ^ 2 + b ^ 2) • sym2BasisMat (R := ℝ) 0 bIdx := by
  rw [quatLeftMat_intertwine_unnorm, Fin.sum_univ_three]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, adQuatUnnorm, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

private theorem axisRotMat_orth (a b : ℝ) (hPos : 0 < a ^ 2 + b ^ 2) :
    (axisRotMat a b)ᵀ * axisRotMat a b = 1 := by
  unfold axisRotMat
  have hSq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt hPos)
  have hNe : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hPos
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (quatLeftMat_orth_general a b 0 0).1, smul_smul]
  have hCoeff : (1 / Real.sqrt (a ^ 2 + b ^ 2)) * (1 / Real.sqrt (a ^ 2 + b ^ 2)) *
      (a ^ 2 + b ^ 2 + 0 ^ 2 + 0 ^ 2) = 1 := by
    have hMul : (1 / Real.sqrt (a ^ 2 + b ^ 2)) * (1 / Real.sqrt (a ^ 2 + b ^ 2)) =
        1 / (a ^ 2 + b ^ 2) := by
      rw [one_div_mul_one_div, ← sq, hSq]
    rw [hMul]
    field_simp [hNe]
    ring
  rw [hCoeff, one_smul]

private theorem axisRotMat_det (a b : ℝ) (hPos : 0 < a ^ 2 + b ^ 2) :
    (axisRotMat a b).det = 1 := by
  unfold axisRotMat
  have hSq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt hPos)
  have hNe : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hPos
  rw [Matrix.det_smul, Fintype.card_fin]
  have hPow4 : (1 / Real.sqrt (a ^ 2 + b ^ 2)) ^ 4 = 1 / (a ^ 2 + b ^ 2) ^ 2 := by
    calc (1 / Real.sqrt (a ^ 2 + b ^ 2)) ^ 4
        = ((1 / Real.sqrt (a ^ 2 + b ^ 2)) ^ 2) ^ 2 := by ring
      _ = (1 / Real.sqrt (a ^ 2 + b ^ 2) ^ 2) ^ 2 := by rw [div_pow, one_pow]
      _ = (1 / (a ^ 2 + b ^ 2)) ^ 2 := by rw [hSq]
      _ = 1 / (a ^ 2 + b ^ 2) ^ 2 := by rw [div_pow, one_pow]
  have hDet : (quatLeftMat a b 0 0).det = (a ^ 2 + b ^ 2) ^ 2 := by
    rw [Work.Base.LA.det_fin4_eq_sum]
    simp [quatLeftMat]
    ring
  rw [hPow4, hDet]
  field_simp [hNe]

private theorem smul_conj_eq {n : ℕ} (c : ℝ) (A M : Matrix (Fin n) (Fin n) ℝ) :
    (c • A) * M * (c • A)ᵀ = (c * c) • (A * M * Aᵀ) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem axisRotMat_fixes_E_i_pow (a b : ℝ) (hPos : 0 < a ^ 2 + b ^ 2) (bIdx : Fin 3) :
    ∀ t : ℕ, (axisRotMat a b ^ t) * sym2BasisMat (R := ℝ) 0 bIdx * (axisRotMat a b ^ t)ᵀ =
      sym2BasisMat (R := ℝ) 0 bIdx := by
  have hStep : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
      axisRotMat a b * M * (axisRotMat a b)ᵀ = M →
      ∀ t : ℕ, (axisRotMat a b ^ t) * M * (axisRotMat a b ^ t)ᵀ = M := by
    intro M hFix t
    induction t with
    | zero =>
      simp only [pow_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    | succ m ih =>
      rw [pow_succ', Matrix.transpose_mul]
      calc axisRotMat a b * axisRotMat a b ^ m * M * ((axisRotMat a b ^ m)ᵀ * (axisRotMat a b)ᵀ)
          = axisRotMat a b * (axisRotMat a b ^ m * M * (axisRotMat a b ^ m)ᵀ) *
              (axisRotMat a b)ᵀ := by simp only [Matrix.mul_assoc]
        _ = axisRotMat a b * M * (axisRotMat a b)ᵀ := by rw [ih]
        _ = M := hFix
  apply hStep
  unfold axisRotMat
  have hSq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt hPos)
  have hNe : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hPos
  rw [smul_conj_eq, axisQuat_fixes_E_i, smul_smul]
  have hCoeff :
      (1 / Real.sqrt (a ^ 2 + b ^ 2)) * (1 / Real.sqrt (a ^ 2 + b ^ 2)) * (a ^ 2 + b ^ 2) = 1 := by
    have hMul : (1 / Real.sqrt (a ^ 2 + b ^ 2)) * (1 / Real.sqrt (a ^ 2 + b ^ 2)) =
        1 / (a ^ 2 + b ^ 2) := by
      rw [one_div_mul_one_div, ← sq, hSq]
    rw [hMul]
    field_simp [hNe]
  rw [hCoeff, one_smul]

/-- Headline Theorem 2 (`Sym^2_0(R^4)` Orthogonal Basis and Single-Generator Hurwitz Obstruction):
    1. The 9 integer matrices `E_{a,b} = L_a R_b` (`a, b in {i, j, k}`) are symmetric, traceless,
       and orthogonal (`Tr(E_{a,b} E_{c,d}) = 4 delta_{ac} delta_{bd}`), and span all traceless
       symmetric `4 x 4` real matrices via `M = (1/4) sum_{a,b} Tr(M E_{a,b}) E_{a,b}`.
    2. Arbitrary left quaternion multiplication `L_q` (`N(q) != 0`) intertwines `E_{a,b}` with the
       3D `SO(3)` adjoint rotation `Ad(q)` on the left index:
       `L_q E_{a,b} L_q^T = N(q) sum_c Ad(q)_{c,a} E_{c,b}`.
    3. Sharp single-generator obstruction: for ANY non-zero quaternion `q = a + b i` (in particular
       `q_5 = 1 + 2 i` with `N(q_5) = 5`), the normalized `SO(4)` rotation `R_q = L_q / sqrt(N(q))`
       and every power `R_q^t` fix the entire 3-dimensional subspace
       `span{E_{i,i}, E_{i,j}, E_{i,k}}` pointwise, so ANY finite-horizon weighted orbit average
       `sum_{t < T} w_t R_q^t M (R_q^t)^T` equals `M` with zero discrepancy decay at every `T`. -/
theorem thm_sdlc_sym2_su2_decomp_and_single_generator_hurwitz_obstruction :
    -- 1. Integer and real orthogonal basis properties + completeness on Sym^2_0(R^4)
    ((∀ a b : Fin 3, (sym2BasisMat (R := ℤ) a b)ᵀ = sym2BasisMat (R := ℤ) a b ∧
        (sym2BasisMat (R := ℤ) a b).trace = 0) ∧
     (∀ a b c d : Fin 3,
        (sym2BasisMat (R := ℤ) a b * sym2BasisMat (R := ℤ) c d).trace =
          if a = c ∧ b = d then 4 else 0) ∧
     (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ = M → M.trace = 0 →
        M = (1 / 4 : ℝ) •
          ∑ a : Fin 3, ∑ b : Fin 3,
            (M * sym2BasisMat (R := ℝ) a b).trace • sym2BasisMat (R := ℝ) a b)) ∧
    -- 2. Exact left-quaternion intertwining law
    (∀ (w x y z : ℝ), w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 →
      ∀ a b : Fin 3,
        quatLeftMat w x y z * sym2BasisMat (R := ℝ) a b * (quatLeftMat w x y z)ᵀ =
          (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) •
            ∑ c : Fin 3, adQuatR w x y z c a • sym2BasisMat (R := ℝ) c b) ∧
    -- 3. Sharp 3D fixed-subspace obstruction for every single-axis generator q = a + b i (incl. q_5 = 1 + 2 i)
    (∀ (a b : ℝ), 0 < a ^ 2 + b ^ 2 →
      ((axisRotMat a b)ᵀ * axisRotMat a b = 1 ∧ (axisRotMat a b).det = 1) ∧
      (∀ (c0 c1 c2 : ℝ) (T : ℕ) (w : Fin T → ℝ),
        (∑ t : Fin T, w t) = 1 →
        let M := c0 • sym2BasisMat (R := ℝ) 0 0 +
                 c1 • sym2BasisMat (R := ℝ) 0 1 +
                 c2 • sym2BasisMat (R := ℝ) 0 2
        (∀ t : ℕ, (axisRotMat a b ^ t) * M * (axisRotMat a b ^ t)ᵀ = M) ∧
        (∑ t : Fin T, w t • ((axisRotMat a b ^ t.val) * M * (axisRotMat a b ^ t.val)ᵀ)) = M)) := by
  refine ⟨⟨fun a b => ⟨sym2BasisMat_symm_int a b, sym2BasisMat_trace_int a b⟩,
           sym2BasisMat_orth_int, sym2_traceless_expand⟩,
          quatLeftMat_intertwine, ?_⟩
  intro a b hPos
  refine ⟨⟨axisRotMat_orth a b hPos, axisRotMat_det a b hPos⟩, ?_⟩
  intro c0 c1 c2 T w hw
  dsimp only
  have hFix : ∀ t : ℕ,
      (axisRotMat a b ^ t) *
        (c0 • sym2BasisMat (R := ℝ) 0 0 + c1 • sym2BasisMat (R := ℝ) 0 1 +
         c2 • sym2BasisMat (R := ℝ) 0 2) *
        (axisRotMat a b ^ t)ᵀ =
      c0 • sym2BasisMat (R := ℝ) 0 0 + c1 • sym2BasisMat (R := ℝ) 0 1 +
        c2 • sym2BasisMat (R := ℝ) 0 2 := by
    intro t
    have h0 := axisRotMat_fixes_E_i_pow a b hPos 0 t
    have h1 := axisRotMat_fixes_E_i_pow a b hPos 1 t
    have h2 := axisRotMat_fixes_E_i_pow a b hPos 2 t
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, h0, h1, h2]
  refine ⟨hFix, ?_⟩
  simp_rw [hFix, ← Finset.sum_smul, hw, one_smul]

/-! ## Section 3: Exact `S_5` Hurwitz Hecke Contraction on `Sym^2_0(R^4)` and `P_6` vs 1D Weyl Ceiling -/

/-- Exact integer coordinates of the 6 norm-5 Hurwitz Hecke generators
    `S_5 = {1 ± 2i, 1 ± 2j, 1 ± 2k}`. -/
def s5Quat (i : Fin 6) : ℝ × ℝ × ℝ × ℝ :=
  match i.val with
  | 0 => (1,  2,  0,  0)
  | 1 => (1, -2,  0,  0)
  | 2 => (1,  0,  2,  0)
  | 3 => (1,  0, -2,  0)
  | 4 => (1,  0,  0,  2)
  | _ => (1,  0,  0, -2)

/-- Unnormalized integer left-multiplication matrix `L_q` (`L_q^T L_q = 5 I_4`) for `q in S_5`. -/
def s5LeftMat (i : Fin 6) : Matrix (Fin 4) (Fin 4) ℝ :=
  let (w, x, y, z) := s5Quat i
  quatLeftMat w x y z

/-- Normalized `SO(4)` rotation matrix `R_q = (1 / sqrt 5) L_q` for `q in S_5`. -/
noncomputable def s5RotMat (i : Fin 6) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / Real.sqrt 5) • s5LeftMat i

/-- Exact norm-5 Hurwitz Hecke averaging operator `T_5` acting on `4 x 4` real matrices by
    conjugation `T_5(M) = (1/6) sum_{q in S_5} R_q M R_q^T`. -/
noncomputable def heckeT5Mat (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 6 : ℝ) • ∑ i : Fin 6, s5RotMat i * M * (s5RotMat i)ᵀ

/-- Exact norm-5 Hurwitz Hecke averaging operator `T_5` acting on functions `f : R^4 -> R` by
    `T_5(f)(k) = (1/6) sum_{q in S_5} f(R_q k)`. -/
noncomputable def heckeT5Func (f : (Fin 4 → ℝ) → ℝ) (k : Fin 4 → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ i : Fin 6, f ((s5RotMat i).mulVec k)

private theorem s5RotMat_orth_and_det (i : Fin 6) :
    (s5RotMat i)ᵀ * s5RotMat i = 1 ∧ (s5RotMat i).det = 1 := by
  have hSq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hInvSq5 : (1 / Real.sqrt 5 : ℝ) * (1 / Real.sqrt 5) = 1 / 5 := by
    rw [one_div_mul_one_div, hSq5]
  constructor
  · unfold s5RotMat s5LeftMat s5Quat
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hInvSq5]
    fin_cases i <;> rw [(quatLeftMat_orth_general _ _ _ _).1, smul_smul] <;> norm_num
  · unfold s5RotMat s5LeftMat s5Quat
    rw [Matrix.det_smul, Fintype.card_fin]
    have hPow4 : (1 / Real.sqrt 5 : ℝ) ^ 4 = 1 / 25 := by
      calc (1 / Real.sqrt 5 : ℝ) ^ 4
          = ((1 / Real.sqrt 5 : ℝ) * (1 / Real.sqrt 5)) *
            ((1 / Real.sqrt 5 : ℝ) * (1 / Real.sqrt 5)) := by ring
        _ = (1 / 5 : ℝ) * (1 / 5) := by rw [hInvSq5]
        _ = 1 / 25 := by norm_num
    rw [hPow4]
    fin_cases i <;>
      rw [Work.Base.LA.det_fin4_eq_sum] <;>
      simp [quatLeftMat] <;>
      norm_num

private theorem heckeT5Mat_eq_rational (M : Matrix (Fin 4) (Fin 4) ℝ) :
    heckeT5Mat M = (1 / 30 : ℝ) • ∑ i : Fin 6, s5LeftMat i * M * (s5LeftMat i)ᵀ := by
  have hInvSq5 : (1 / Real.sqrt 5 : ℝ) * (1 / Real.sqrt 5) = 1 / 5 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  unfold heckeT5Mat s5RotMat
  have hTerm : ∀ i : Fin 6,
      ((1 / Real.sqrt 5 : ℝ) • s5LeftMat i) * M * ((1 / Real.sqrt 5 : ℝ) • s5LeftMat i)ᵀ =
      (1 / 5 : ℝ) • (s5LeftMat i * M * (s5LeftMat i)ᵀ) := by
    intro i
    rw [smul_conj_eq, hInvSq5]
  simp_rw [hTerm, ← Finset.smul_sum, smul_smul]
  norm_num

private theorem heckeT5Mat_basis (a b : Fin 3) :
    heckeT5Mat (sym2BasisMat (R := ℝ) a b) = (-1 / 15 : ℝ) • sym2BasisMat (R := ℝ) a b := by
  rw [heckeT5Mat_eq_rational, Fin.sum_univ_six]
  simp only [s5LeftMat, s5Quat, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin6_val_three, fin6_val_four, fin6_val_five, quatLeftMat_intertwine_unnorm]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Fin.sum_univ_three]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  rcases ha with rfl | rfl | rfl <;>
    simp only [adQuatUnnorm, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    ring

private theorem heckeT5Mat_add (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    heckeT5Mat (A + B) = heckeT5Mat A + heckeT5Mat B := by
  rw [heckeT5Mat_eq_rational, heckeT5Mat_eq_rational, heckeT5Mat_eq_rational]
  have hTerm : ∀ i : Fin 6,
      s5LeftMat i * (A + B) * (s5LeftMat i)ᵀ =
        s5LeftMat i * A * (s5LeftMat i)ᵀ + s5LeftMat i * B * (s5LeftMat i)ᵀ := by
    intro i
    rw [mul_add, add_mul]
  simp_rw [hTerm, Finset.sum_add_distrib, smul_add]

private theorem heckeT5Mat_linear_smul (c : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    heckeT5Mat (c • M) = c • heckeT5Mat M := by
  rw [heckeT5Mat_eq_rational, heckeT5Mat_eq_rational]
  have hTerm : ∀ i : Fin 6,
      s5LeftMat i * (c • M) * (s5LeftMat i)ᵀ = c • (s5LeftMat i * M * (s5LeftMat i)ᵀ) := by
    intro i
    rw [Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hTerm, ← Finset.smul_sum, smul_smul]
  congr 1
  ring

private theorem heckeT5Mat_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 4) (Fin 4) ℝ) :
    heckeT5Mat (∑ x ∈ s, f x) = ∑ x ∈ s, heckeT5Mat (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, heckeT5Mat_eq_rational]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero, smul_zero]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, heckeT5Mat_add, ih]

private theorem heckeT5Mat_sym2_contraction (M : Matrix (Fin 4) (Fin 4) ℝ) (hSym : Mᵀ = M) :
    heckeT5Mat (M - (M.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      (-1 / 15 : ℝ) • (M - (M.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  let M0 := M - (M.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hM0Sym : M0ᵀ = M0 := by
    dsimp only [M0]
    rw [Matrix.transpose_sub, hSym, Matrix.transpose_smul, Matrix.transpose_one]
  have hM0Tr : M0.trace = 0 := by
    dsimp only [M0]
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ).trace = 4 := by
      simp [Matrix.trace, Matrix.diag]
    rw [h1]
    ring
  have hExp := sym2_traceless_expand M0 hM0Sym hM0Tr
  change heckeT5Mat M0 = (-1 / 15 : ℝ) • M0
  conv_lhs => rw [hExp]
  rw [heckeT5Mat_linear_smul, heckeT5Mat_sum]
  have hInner :
      (∑ a : Fin 3, heckeT5Mat (∑ b : Fin 3, (M0 * sym2BasisMat (R := ℝ) a b).trace •
        sym2BasisMat (R := ℝ) a b)) =
      (-1 / 15 : ℝ) • ∑ a : Fin 3, ∑ b : Fin 3,
        (M0 * sym2BasisMat (R := ℝ) a b).trace • sym2BasisMat (R := ℝ) a b := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [heckeT5Mat_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [heckeT5Mat_linear_smul, heckeT5Mat_basis, smul_smul, smul_smul, mul_comm]
  rw [hInner, smul_smul, mul_comm (1 / 4 : ℝ), ← smul_smul, ← hExp]

private theorem heckeT5Mat_iterate_sym2 (M : Matrix (Fin 4) (Fin 4) ℝ) (hSym : Mᵀ = M) :
    ∀ n : ℕ,
      heckeT5Mat^[n] (M - (M.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
        ((-1 / 15 : ℝ) ^ n) • (M - (M.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  intro n
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_smul]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, heckeT5Mat_linear_smul,
      heckeT5Mat_sym2_contraction M hSym, smul_smul, pow_succ]

private theorem p6_s5_pair_i (k : Fin 4 → ℝ) :
    d4HarmonicP6 ((s5LeftMat ⟨0, by decide⟩).mulVec k) +
    d4HarmonicP6 ((s5LeftMat ⟨1, by decide⟩).mulVec k) = -70 * d4HarmonicP6 k := by
  obtain ⟨a0, a1, a2, a3⟩ := quatLeftMat_mulVec_eval 1 2 0 0 k
  obtain ⟨b0, b1, b2, b3⟩ := quatLeftMat_mulVec_eval 1 (-2) 0 0 k
  change d4HarmonicP6 ((quatLeftMat 1 2 0 0).mulVec k) +
    d4HarmonicP6 ((quatLeftMat 1 (-2) 0 0).mulVec k) = -70 * d4HarmonicP6 k
  unfold d4HarmonicP6
  rw [a0, a1, a2, a3, b0, b1, b2, b3]
  ring

private theorem p6_s5_pair_j (k : Fin 4 → ℝ) :
    d4HarmonicP6 ((s5LeftMat ⟨2, by decide⟩).mulVec k) +
    d4HarmonicP6 ((s5LeftMat ⟨3, by decide⟩).mulVec k) = -70 * d4HarmonicP6 k := by
  obtain ⟨a0, a1, a2, a3⟩ := quatLeftMat_mulVec_eval 1 0 2 0 k
  obtain ⟨b0, b1, b2, b3⟩ := quatLeftMat_mulVec_eval 1 0 (-2) 0 k
  change d4HarmonicP6 ((quatLeftMat 1 0 2 0).mulVec k) +
    d4HarmonicP6 ((quatLeftMat 1 0 (-2) 0).mulVec k) = -70 * d4HarmonicP6 k
  unfold d4HarmonicP6
  rw [a0, a1, a2, a3, b0, b1, b2, b3]
  ring

private theorem p6_s5_pair_k (k : Fin 4 → ℝ) :
    d4HarmonicP6 ((s5LeftMat ⟨4, by decide⟩).mulVec k) +
    d4HarmonicP6 ((s5LeftMat ⟨5, by decide⟩).mulVec k) = -70 * d4HarmonicP6 k := by
  obtain ⟨a0, a1, a2, a3⟩ := quatLeftMat_mulVec_eval 1 0 0 2 k
  obtain ⟨b0, b1, b2, b3⟩ := quatLeftMat_mulVec_eval 1 0 0 (-2) k
  change d4HarmonicP6 ((quatLeftMat 1 0 0 2).mulVec k) +
    d4HarmonicP6 ((quatLeftMat 1 0 0 (-2)).mulVec k) = -70 * d4HarmonicP6 k
  unfold d4HarmonicP6
  rw [a0, a1, a2, a3, b0, b1, b2, b3]
  ring

private theorem heckeT5Func_p6 (k : Fin 4 → ℝ) :
    heckeT5Func d4HarmonicP6 k = (-7 / 25 : ℝ) * d4HarmonicP6 k := by
  have hPow6 : (1 / Real.sqrt 5 : ℝ) ^ 6 = 1 / 125 := by
    have hSq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hInvSq5 : (1 / Real.sqrt 5 : ℝ) * (1 / Real.sqrt 5) = 1 / 5 := by
      rw [one_div_mul_one_div, hSq5]
    calc (1 / Real.sqrt 5 : ℝ) ^ 6
        = ((1 / Real.sqrt 5 : ℝ) * (1 / Real.sqrt 5)) ^ 3 := by ring
      _ = (1 / 5 : ℝ) ^ 3 := by rw [hInvSq5]
      _ = 1 / 125 := by norm_num
  unfold heckeT5Func s5RotMat
  have hTerm : ∀ i : Fin 6,
      d4HarmonicP6 (((1 / Real.sqrt 5 : ℝ) • s5LeftMat i).mulVec k) =
        (1 / 125 : ℝ) * d4HarmonicP6 ((s5LeftMat i).mulVec k) := by
    intro i
    rw [Matrix.smul_mulVec, d4HarmonicP6_smul, hPow6]
  simp_rw [hTerm, ← Finset.mul_sum, Fin.sum_univ_six]
  have hSum :
      d4HarmonicP6 ((s5LeftMat 0).mulVec k) + d4HarmonicP6 ((s5LeftMat 1).mulVec k) +
      d4HarmonicP6 ((s5LeftMat 2).mulVec k) + d4HarmonicP6 ((s5LeftMat 3).mulVec k) +
      d4HarmonicP6 ((s5LeftMat 4).mulVec k) + d4HarmonicP6 ((s5LeftMat 5).mulVec k) =
      -210 * d4HarmonicP6 k := by
    have hI := p6_s5_pair_i k
    have hJ := p6_s5_pair_j k
    have hK := p6_s5_pair_k k
    change d4HarmonicP6 ((s5LeftMat ⟨0, by decide⟩).mulVec k) +
      d4HarmonicP6 ((s5LeftMat ⟨1, by decide⟩).mulVec k) +
      d4HarmonicP6 ((s5LeftMat ⟨2, by decide⟩).mulVec k) +
      d4HarmonicP6 ((s5LeftMat ⟨3, by decide⟩).mulVec k) +
      d4HarmonicP6 ((s5LeftMat ⟨4, by decide⟩).mulVec k) +
      d4HarmonicP6 ((s5LeftMat ⟨5, by decide⟩).mulVec k) = -210 * d4HarmonicP6 k
    linarith
  rw [hSum]
  ring

private theorem heckeT5Func_smul_apply (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) (k : Fin 4 → ℝ) :
    heckeT5Func (fun x => c * f x) k = c * heckeT5Func f k := by
  unfold heckeT5Func
  rw [← Finset.mul_sum]
  ring

private theorem heckeT5Func_iterate_p6 :
    ∀ (n : ℕ) (k : Fin 4 → ℝ),
      (heckeT5Func^[n] d4HarmonicP6) k = ((-7 / 25 : ℝ) ^ n) * d4HarmonicP6 k := by
  intro n
  induction n with
  | zero =>
    intro k
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ m ih =>
    intro k
    rw [Function.iterate_succ_apply']
    have hFn : (heckeT5Func^[m] d4HarmonicP6) = fun x => ((-7 / 25 : ℝ) ^ m) * d4HarmonicP6 x :=
      funext ih
    rw [hFn, heckeT5Func_smul_apply, heckeT5Func_p6, pow_succ']
    ring

private theorem normSq_one_sub_phaseC (θ : ℝ) :
    Complex.normSq (1 - phaseC θ) = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, phaseC_re, phaseC_im]
  have hPyth := Real.sin_sq_add_cos_sq θ
  have hHalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2]
    rw [Real.cos_two_mul']
    have hP2 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  nlinarith

private theorem weyl_geom_telescope (θ : ℝ) (T : ℕ) :
    (1 - phaseC θ) * (∑ t ∈ Finset.range T, phaseC ((t : ℝ) * θ)) =
      1 - phaseC ((T : ℝ) * θ) := by
  induction T with
  | zero =>
    simp only [Finset.sum_range_zero, mul_zero, Nat.cast_zero, zero_mul, phaseC_zero, sub_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hStep : phaseC θ * phaseC ((m : ℝ) * θ) = phaseC (((m + 1 : ℕ) : ℝ) * θ) := by
      rw [phaseC_mul]
      congr 1
      push_cast
      ring
    calc (1 - phaseC ((m : ℝ) * θ)) + (1 - phaseC θ) * phaseC ((m : ℝ) * θ)
        = 1 - phaseC θ * phaseC ((m : ℝ) * θ) := by ring
      _ = 1 - phaseC (((m + 1 : ℕ) : ℝ) * θ) := by rw [hStep]

private theorem weyl_sum_normSq_identity_and_bound (θ : ℝ) (T : ℕ) :
    4 * Real.sin (θ / 2) ^ 2 *
        Complex.normSq (∑ t ∈ Finset.range T, phaseC ((t : ℝ) * θ)) =
      4 * Real.sin ((T : ℝ) * θ / 2) ^ 2 ∧
    4 * Real.sin ((T : ℝ) * θ / 2) ^ 2 ≤ 4 ∧
    (Real.sin (θ / 2) ≠ 0 →
      Real.sqrt (Complex.normSq (∑ t ∈ Finset.range T, phaseC ((t : ℝ) * θ))) ≤
        1 / |Real.sin (θ / 2)|) := by
  have hTel := congrArg Complex.normSq (weyl_geom_telescope θ T)
  rw [Complex.normSq_mul, normSq_one_sub_phaseC, normSq_one_sub_phaseC] at hTel
  have hSinLe : Real.sin ((T : ℝ) * θ / 2) ^ 2 ≤ 1 := by
    have h := Real.sin_sq_add_cos_sq ((T : ℝ) * θ / 2)
    nlinarith [sq_nonneg (Real.cos ((T : ℝ) * θ / 2))]
  refine ⟨hTel, by linarith, ?_⟩
  intro hSinNe
  have hAbsPos : 0 < |Real.sin (θ / 2)| := abs_pos.mpr hSinNe
  have hSqPos : 0 < Real.sin (θ / 2) ^ 2 := sq_pos_of_ne_zero hSinNe
  have hNormSqLe :
      Complex.normSq (∑ t ∈ Finset.range T, phaseC ((t : ℝ) * θ)) ≤
        (1 / |Real.sin (θ / 2)|) ^ 2 := by
    rw [div_pow, one_pow, sq_abs, le_div_iff₀ hSqPos]
    linarith
  have hLe := Real.sqrt_le_sqrt hNormSqLe
  rwa [Real.sqrt_sq (le_of_lt (div_pos one_pos hAbsPos))] at hLe

/-- Headline Theorem 3 (Exact `S_5` Hurwitz Hecke Contraction on `Sym^2_0(R^4)` and `P_6`
    versus 1D Abelian Weyl Ceiling):
    1. Every generator `s5RotMat i` (`i : Fin 6`) lies in `SO(4)` (`R^T R = 1`, `det R = 1`).
    2. `T_5` contracts ALL of `Sym^2_0(R^4)` by the exact rational Schur factor `c_2 = -1/15`,
       iterating as `(-1/15)^n`, strictly inside the LPS Ramanujan bound `(-1/15)^2 < 5/9`.
    3. `T_5` contracts the `W(F_4)`-blind degree-6 harmonic `P_6` identically by the exact
       rational factor `c_6 = -7/25`, iterating as `(-7/25)^n`, strictly inside the LPS
       Ramanujan bound `(-7/25)^2 < 5/9` and strictly beating the finite `W(F_4)` floor `1`.
    4. Exact 1D Weyl exponential-sum identity
       `4 sin^2(theta/2) normSq(sum_{t < T} e^{i t theta}) = 4 sin^2(T theta / 2) <= 4` and
       ceiling `sqrt(normSq(sum_{t < T} e^{i t theta})) <= 1 / |sin(theta/2)|` when `sin(theta/2) != 0`. -/
theorem thm_sdlc_s5_hurwitz_hecke_exact_contraction_sym2_and_degree6 :
    -- 1. All 6 generators lie in SO(4)
    (∀ i : Fin 6, (s5RotMat i)ᵀ * s5RotMat i = 1 ∧ (s5RotMat i).det = 1) ∧
    -- 2. Exact Schur contraction c_2 = -1/15 on Sym^2_0(R^4) and iterated decay
    ((∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ = M → ∀ n : ℕ,
        heckeT5Mat^[n] (M - (M.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
          ((-1 / 15 : ℝ) ^ n) • (M - (M.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
      ((-1 / 15 : ℝ) ^ 2 < 5 / 9)) ∧
    -- 3. Exact degree-6 harmonic P_6 contraction c_6 = -7/25 beating the W(F_4) floor 1
    ((∀ (n : ℕ) (k : Fin 4 → ℝ),
        (heckeT5Func^[n] d4HarmonicP6) k = ((-7 / 25 : ℝ) ^ n) * d4HarmonicP6 k) ∧
      ((-7 / 25 : ℝ) ^ 2 < 5 / 9) ∧
      (∀ n : ℕ, 1 ≤ n → |(-7 / 25 : ℝ) ^ n| < 1)) ∧
    -- 4. Exact 1D Weyl exponential-sum squared-norm identity and O(1) / |sin(theta/2)| ceiling
    (∀ (θ : ℝ) (T : ℕ),
      4 * Real.sin (θ / 2) ^ 2 *
          Complex.normSq (∑ t ∈ Finset.range T, phaseC ((t : ℝ) * θ)) =
        4 * Real.sin ((T : ℝ) * θ / 2) ^ 2 ∧
      4 * Real.sin ((T : ℝ) * θ / 2) ^ 2 ≤ 4 ∧
      (Real.sin (θ / 2) ≠ 0 →
        Real.sqrt (Complex.normSq (∑ t ∈ Finset.range T, phaseC ((t : ℝ) * θ))) ≤
          1 / |Real.sin (θ / 2)|)) := by
  refine ⟨s5RotMat_orth_and_det,
          ⟨heckeT5Mat_iterate_sym2, by norm_num⟩,
          ⟨heckeT5Func_iterate_p6, by norm_num, ?_⟩,
          weyl_sum_normSq_identity_and_bound⟩
  intro n hn
  rw [abs_pow]
  have hBase : |(-7 / 25 : ℝ)| = 7 / 25 := by norm_num
  rw [hBase]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-! ## Section 4: `A_4` and `2T` Spatial Isotropy vs Multi-Species Cone Moduli -/

/-- Real `3 x 3` orthogonal representation `A_4 subset SO(3)` cast from
    `Work.Base.BinaryTetrahedral.rep3Int`. -/
def rep3R (g : Fin 24) : Matrix (Fin 3) (Fin 3) ℝ :=
  (rep3Int g).map (Int.cast : ℤ → ℝ)

private theorem rep3Int_orth : ∀ g : Fin 24, (rep3Int g)ᵀ * rep3Int g = 1 := by
  decide

private theorem rep3R_orth (g : Fin 24) : (rep3R g)ᵀ * rep3R g = 1 := by
  ext i j
  have hZ := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => (M i j : ℝ)) (rep3Int_orth g)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul,
    apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] at hZ
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, rep3R, Matrix.map_apply,
    Matrix.one_apply] using hZ

private theorem rep3Int_g2 :
    rep3Int ⟨2, by decide⟩ =
      Matrix.of fun i j : Fin 3 =>
        if i = j then (if i.val = 0 then (1 : ℤ) else -1) else 0 := by
  decide

private theorem rep3Int_g4 :
    rep3Int ⟨4, by decide⟩ =
      Matrix.of fun i j : Fin 3 =>
        if i = j then (if i.val = 1 then (1 : ℤ) else -1) else 0 := by
  decide

private theorem rep3Int_g8 :
    rep3Int ⟨8, by decide⟩ =
      Matrix.of fun i j : Fin 3 =>
        match i.val, j.val with
        | 0, 2 => 1
        | 1, 0 => 1
        | 2, 1 => 1
        | _, _ => 0 := by
  decide

private theorem a4_schur_sym2 (M : Matrix (Fin 3) (Fin 3) ℝ) (hSym : Mᵀ = M) :
    (∀ g : Fin 24, (rep3R g)ᵀ * M * rep3R g = M) ↔
      ∃ α : ℝ, M = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · intro hInv
    have h2 := hInv ⟨2, by decide⟩
    have h4 := hInv ⟨4, by decide⟩
    have h8 := hInv ⟨8, by decide⟩
    have hS : ∀ i j : Fin 3, M j i = M i j := fun i j => by
      have hij := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X i j) hSym
      simpa only [Matrix.transpose_apply] using hij
    have h01 : M 0 1 = 0 := by
      have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X 0 1) h2
      simp only [rep3R, rep3Int_g2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.map_apply, Matrix.of_apply] at h
      norm_num at h
      linarith
    have h02 : M 0 2 = 0 := by
      have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X 0 2) h2
      simp only [rep3R, rep3Int_g2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.map_apply, Matrix.of_apply] at h
      norm_num at h
      linarith
    have h12 : M 1 2 = 0 := by
      have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X 1 2) h4
      simp only [rep3R, rep3Int_g4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.map_apply, Matrix.of_apply] at h
      norm_num at h
      linarith
    have hD1 : M 1 1 = M 0 0 := by
      have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X 0 0) h8
      simp only [rep3R, rep3Int_g8, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.map_apply, Matrix.of_apply] at h
      norm_num at h
      linarith
    have hD2 : M 2 2 = M 1 1 := by
      have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X 1 1) h8
      simp only [rep3R, rep3Int_g8, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.map_apply, Matrix.of_apply] at h
      norm_num at h
      linarith
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, hS 0 1, hS 0 2, hS 1 2, h01, h02, h12, hD1, hD2]
  · rintro ⟨α, rfl⟩ g
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, rep3R_orth g]

private theorem hurwitz2TLeftMat_i2 :
    hurwitz2TLeftMat ⟨2, by decide⟩ = quatLeftMat 0 1 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hurwitz2TLeftMat, hurwitz2T, quatLeftMat]

private theorem hurwitz2TLeftMat_i4 :
    hurwitz2TLeftMat ⟨4, by decide⟩ = quatLeftMat 0 0 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hurwitz2TLeftMat, hurwitz2T, quatLeftMat]

private theorem twoT_schur_sym2 (M : Matrix (Fin 4) (Fin 4) ℝ) (hSym : Mᵀ = M) :
    (∀ i : Fin 24, (hurwitz2TLeftMat i)ᵀ * M * hurwitz2TLeftMat i = M) ↔
      ∃ α : ℝ, M = α • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  constructor
  · intro hInv
    have hI := hInv ⟨2, by decide⟩
    have hJ := hInv ⟨4, by decide⟩
    rw [hurwitz2TLeftMat_i2] at hI
    rw [hurwitz2TLeftMat_i4] at hJ
    have hS : ∀ a b : Fin 4, M b a = M a b := fun a b => by
      have hab := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X a b) hSym
      simpa only [Matrix.transpose_apply] using hab
    have hI00 : M 1 1 = M 0 0 := by
      have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 0 0) hI
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, quatLeftMat,
        Matrix.of_apply] at h
      norm_num at h
      linarith
    have hI22 : M 3 3 = M 2 2 := by
      have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 2 2) hI
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, quatLeftMat,
        Matrix.of_apply] at h
      norm_num at h
      linarith
    have hI01 : M 0 1 = 0 := by
      have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 0 1) hI
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, quatLeftMat,
        Matrix.of_apply, hS 0 1] at h
      norm_num at h
      linarith
    have hI23 : M 2 3 = 0 := by
      have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 2 3) hI
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, quatLeftMat,
        Matrix.of_apply, hS 2 3] at h
      norm_num at h
      linarith
    have hI02 : M 1 3 = M 0 2 := by
      have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 0 2) hI
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, quatLeftMat,
        Matrix.of_apply] at h
      norm_num at h
      linarith
    have hI03 : -M 1 2 = M 0 3 := by
      have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 0 3) hI
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, quatLeftMat,
        Matrix.of_apply] at h
      norm_num at h
      linarith
    have hJ00 : M 2 2 = M 0 0 := by
      have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 0 0) hJ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, quatLeftMat,
        Matrix.of_apply] at h
      norm_num at h
      linarith
    have hJ02 : M 0 2 = 0 := by
      have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 0 2) hJ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, quatLeftMat,
        Matrix.of_apply, hS 0 2] at h
      norm_num at h
      linarith
    have hJ03 : M 1 2 = M 0 3 := by
      have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 0 3) hJ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, quatLeftMat,
        Matrix.of_apply, hS 1 2] at h
      norm_num at h
      linarith
    have h13 : M 1 3 = 0 := by linarith
    have h03 : M 0 3 = 0 := by linarith
    have h12 : M 1 2 = 0 := by linarith
    have h33 : M 3 3 = M 0 0 := by linarith
    refine ⟨M 0 0, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.smul_apply, hS 0 1, hS 0 2, hS 0 3, hS 1 2, hS 1 3, hS 2 3,
        hI00, hJ00, h33, hI01, hJ02, h03, h12, h13, hI23]
  · rintro ⟨α, rfl⟩ i
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (hurwitz2TLeftMat_orth i).1]

private theorem scalar_spd_posDef {d : ℕ} (c : ℝ) (hc : 0 < c) :
    ((c ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  exact Matrix.PosDef.smul Matrix.PosDef.one hc2

private theorem mulVec_eq_zero_of_invertible {d : ℕ} (A Ainv : Matrix (Fin d) (Fin d) ℝ)
    (hInvL : Ainv * A = 1) (v : Fin d → ℝ) :
    (Aᵀ * A).mulVec v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hDot : dotProduct v ((Aᵀ * A).mulVec v) = 0 := by
      rw [hv, dotProduct_zero]
    have hSq : dotProduct (A.mulVec v) (A.mulVec v) = 0 := by
      calc dotProduct (A.mulVec v) (A.mulVec v)
          = dotProduct (v ᵥ* Aᵀ) (A.mulVec v) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct v (Aᵀ.mulVec (A.mulVec v)) := (Matrix.dotProduct_mulVec v Aᵀ (A.mulVec v)).symm
        _ = dotProduct v ((Aᵀ * A).mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := hDot
    have hAv : A.mulVec v = 0 := by
      funext i
      have hSum : ∑ j : Fin d, (A.mulVec v j) ^ 2 = 0 := by
        simpa only [dotProduct, sq] using hSq
      have hTerm : (A.mulVec v i) ^ 2 = 0 := by
        have hLe : (A.mulVec v i) ^ 2 ≤ ∑ j : Fin d, (A.mulVec v j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        linarith [sq_nonneg (A.mulVec v i)]
      exact sq_eq_zero_iff.mp hTerm
    calc v = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (Ainv * A).mulVec v := by rw [hInvL]
      _ = Ainv.mulVec (A.mulVec v) := (Matrix.mulVec_mulVec v Ainv A).symm
      _ = Ainv.mulVec 0 := by rw [hAv]
      _ = 0 := Matrix.mulVec_zero Ainv
  · intro hv
    subst hv
    exact Matrix.mulVec_zero _

/-- Headline Theorem 4 (`A_4` and `2T` Spatial Isotropy versus Multi-Species Causal-Cone Moduli):
    1. Schur's lemma on `Sym^2(R^3)` under `A_4 subset SO(3, Z)` (`rep3Int`): a symmetric `3 x 3`
       matrix commutes with `A_4` iff `M = alpha I_3` (and `M = c^2 I_3` with `c > 0` when `M 0 0 > 0`).
    2. Schur's lemma on `Sym^2(R^4)` under `2T subset SO(4)` (`hurwitz2T`): a symmetric `4 x 4`
       matrix commutes with `2T` iff `M = alpha I_4` (and `M = c^2 I_4` with `c > 0` when `M 0 0 > 0`).
    3. General `K`-species spatial-symmetry obstruction: for every positive speed tuple
       `c : Fin K -> R` (`c_s > 0`), each `C_s = c_s^2 I_d` is SPD and `O(d)`-invariant, yet under
       EVERY simultaneous invertible spatial map `A in GL(d, R)` and time rescaling `tau > 0`, the
       generalized spectrum of `(C'_{s2}, C'_{s1})` equals `c_{s2}^2 / c_{s1}^2` identically.
    4. Moduli non-equivalence (`(K - 1)` continuous parameters): two `s0`-normalized positive speed
       tuples `c1, c2 : Fin K -> R` (`c1 s0 = c2 s0 = 1`) are equivalent under simultaneous
       `GL(d, R) x R_{>0}` (`d > 0`) iff `c1 = c2`. -/
theorem thm_sdlc_a4_and_2t_spatial_isotropy_vs_multi_species_cone_moduli :
    -- 1. 3D A_4 Schur lemma on Sym^2(R^3)
    ((∀ g : Fin 24, (rep3R g)ᵀ * rep3R g = 1) ∧
     (∀ M : Matrix (Fin 3) (Fin 3) ℝ, Mᵀ = M →
        ((∀ g : Fin 24, (rep3R g)ᵀ * M * rep3R g = M) ↔
          ∃ α : ℝ, M = α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
        ((∀ g : Fin 24, (rep3R g)ᵀ * M * rep3R g = M) → 0 < M 0 0 →
          ∃ c : ℝ, 0 < c ∧ M = (c ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))) ∧
    -- 2. 4D 2T Schur lemma on Sym^2(R^4)
    ((∀ i : Fin 24, (hurwitz2TLeftMat i)ᵀ * hurwitz2TLeftMat i = 1) ∧
     (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ = M →
        ((∀ i : Fin 24, (hurwitz2TLeftMat i)ᵀ * M * hurwitz2TLeftMat i = M) ↔
          ∃ α : ℝ, M = α • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
        ((∀ i : Fin 24, (hurwitz2TLeftMat i)ᵀ * M * hurwitz2TLeftMat i = M) → 0 < M 0 0 →
          ∃ c : ℝ, 0 < c ∧ M = (c ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)))) ∧
    -- 3. General K-species O(d)-invariant SPD cones and GL(d, R) x R_{>0} generalized-spectrum invariance
    (∀ (K d : ℕ) (c : Fin K → ℝ), (∀ s : Fin K, 0 < c s) →
      let C : Fin K → Matrix (Fin d) (Fin d) ℝ := fun s => (c s ^ 2) • 1
      (∀ s : Fin K, (C s).PosDef ∧
        ∀ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 → Qᵀ * C s * Q = C s) ∧
      (∀ (A Ainv : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ),
        A * Ainv = 1 → Ainv * A = 1 → 0 < τ →
        let C' : Fin K → Matrix (Fin d) (Fin d) ℝ := fun s => (τ ^ 2) • (Aᵀ * C s * A)
        ∀ s1 s2 : Fin K,
          C' s2 = ((c s2 ^ 2) / (c s1 ^ 2)) • C' s1 ∧
          ∀ (v : Fin d → ℝ) (lam : ℝ),
            (C' s2).mulVec v = lam • (C' s1).mulVec v ↔
              v = 0 ∨ lam = (c s2 ^ 2) / (c s1 ^ 2))) ∧
    -- 4. Exact (K - 1)-parameter cone moduli non-equivalence under GL(d, R) x R_{>0}
    (∀ (K d : ℕ) (_hd : 0 < d) (s0 : Fin K) (c1 c2 : Fin K → ℝ),
      (∀ s : Fin K, 0 < c1 s) → (∀ s : Fin K, 0 < c2 s) →
      c1 s0 = 1 → c2 s0 = 1 →
      ((∃ (A Ainv : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ),
        A * Ainv = 1 ∧ Ainv * A = 1 ∧ 0 < τ ∧
        ∀ s : Fin K,
          (τ ^ 2) • (Aᵀ * ((c1 s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * A) =
            (c2 s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) ↔
      c1 = c2)) := by
  refine ⟨⟨rep3R_orth, ?_⟩, ⟨fun i => (hurwitz2TLeftMat_orth i).1, ?_⟩, ?_, ?_⟩
  · intro M hSym
    refine ⟨a4_schur_sym2 M hSym, ?_⟩
    intro hInv hPos
    obtain ⟨α, hα⟩ := (a4_schur_sym2 M hSym).mp hInv
    have hαPos : 0 < α := by
      have h00 := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X 0 0) hα
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      linarith
    refine ⟨Real.sqrt α, Real.sqrt_pos.mpr hαPos, ?_⟩
    rw [Real.sq_sqrt (le_of_lt hαPos)]
    exact hα
  · intro M hSym
    refine ⟨twoT_schur_sym2 M hSym, ?_⟩
    intro hInv hPos
    obtain ⟨α, hα⟩ := (twoT_schur_sym2 M hSym).mp hInv
    have hαPos : 0 < α := by
      have h00 := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 0 0) hα
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      linarith
    refine ⟨Real.sqrt α, Real.sqrt_pos.mpr hαPos, ?_⟩
    rw [Real.sq_sqrt (le_of_lt hαPos)]
    exact hα
  · intro K d c hc
    dsimp only
    refine ⟨?_, ?_⟩
    · intro s
      refine ⟨scalar_spd_posDef (c s) (hc s), ?_⟩
      intro Q hQ
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ]
    · intro A Ainv τ _ hAL hτ s1 s2
      have hc1 : c s1 ≠ 0 := ne_of_gt (hc s1)
      have hc1Ne : c s1 ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (hc s1))
      have hτ2Pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
      have hRatioMat :
          (τ ^ 2) • (Aᵀ * ((c s2 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * A) =
            ((c s2 ^ 2) / (c s1 ^ 2)) •
              ((τ ^ 2) • (Aᵀ * ((c s1 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * A)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
        congr 1
        field_simp [hc1]
      refine ⟨hRatioMat, ?_⟩
      intro v lam
      rw [hRatioMat, Matrix.smul_mulVec]
      have hC1Eq :
          ((τ ^ 2) • (Aᵀ * ((c s1 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * A)).mulVec v =
            (τ ^ 2 * c s1 ^ 2) • (Aᵀ * A).mulVec v := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, Matrix.smul_mulVec]
      rw [hC1Eq, smul_smul, smul_smul]
      constructor
      · intro hEq
        have hSub : ((c s2 ^ 2 / c s1 ^ 2 - lam) * (τ ^ 2 * c s1 ^ 2)) • (Aᵀ * A).mulVec v = 0 := by
          have h1 :
              ((c s2 ^ 2 / c s1 ^ 2) * (τ ^ 2 * c s1 ^ 2)) • (Aᵀ * A).mulVec v -
              (lam * (τ ^ 2 * c s1 ^ 2)) • (Aᵀ * A).mulVec v = 0 := sub_eq_zero.mpr hEq
          rwa [← sub_smul, ← sub_mul] at h1
        rcases smul_eq_zero.mp hSub with hCoeff | hVec
        · right
          have hPos : τ ^ 2 * c s1 ^ 2 ≠ 0 :=
            ne_of_gt (mul_pos hτ2Pos (sq_pos_of_pos (hc s1)))
          have hDiff : c s2 ^ 2 / c s1 ^ 2 - lam = 0 := (mul_eq_zero.mp hCoeff).resolve_right hPos
          linarith
        · left
          exact (mulVec_eq_zero_of_invertible A Ainv hAL v).mp hVec
      · rintro (rfl | rfl)
        · simp only [Matrix.mulVec_zero, smul_zero]
        · rfl
  · intro K d hd s0 c1 c2 hc1 hc2 hs1 hs2
    constructor
    · rintro ⟨A, _, τ, _, _, _, hEq⟩
      have hAt0 := hEq s0
      rw [hs1, hs2, one_pow, one_smul] at hAt0
      have hAt0' : (τ ^ 2) • (Aᵀ * A) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
        simpa only [Matrix.mul_one] using hAt0
      funext s
      have hAtS := hEq s
      have hLHS :
          (τ ^ 2) • (Aᵀ * ((c1 s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * A) =
            (c1 s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        calc (τ ^ 2) • (Aᵀ * ((c1 s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * A)
            = (c1 s ^ 2) • ((τ ^ 2) • (Aᵀ * A)) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
                congr 1
                ring
          _ = (c1 s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rw [hAt0']
      rw [hLHS] at hAtS
      let i0 : Fin d := ⟨0, hd⟩
      have hEntry := congrArg (fun X : Matrix (Fin d) (Fin d) ℝ => X i0 i0) hAtS
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hEntry
      have h1 := hc1 s
      have h2 := hc2 s
      nlinarith
    · intro hEq
      subst hEq
      refine ⟨1, 1, 1, Matrix.mul_one 1, Matrix.mul_one 1, zero_lt_one, fun s => ?_⟩
      simp only [one_pow, one_smul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-! ## Section 5: Orthogonal Cone-Ratio Split, Single-Boost Locking, and Vacuum-Cherenkov Corollary -/

/-- Real Frobenius inner product `sum_{i, j} A_{ij} B_{ij}` on `d x d` real matrices. -/
def frobInnerR {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

/-- Real squared Frobenius norm `||A||_F^2 = sum_{i, j} A_{ij}^2` on `d x d` real matrices. -/
def frobSqR {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  frobInnerR A A

/-- Conformal speed-ratio scalar mean `r = Tr(R) / d` of a `d x d` ratio matrix `R`. -/
noncomputable def conformalMean {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  R.trace / (d : ℝ)

/-- Traceless directional birefringence residual `M_0 = R - (Tr(R) / d) I_d`. -/
noncomputable def birefringencePart {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  R - conformalMean R • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- `(3+1)D` dispersion metric `g_3(c^2) = diag(-1, c^2, c^2, c^2)`. -/
def metric3D (cSq : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 => if i = j then (if i.val = 0 then -1 else cSq) else 0

/-- `(3+1)D` spatial speed-rescaling matrix `S_3(c_0) = diag(1, c_0, c_0, c_0)`. -/
def scale3D (c0 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 => if i = j then (if i.val = 0 then 1 else c0) else 0

/-- General `(3+1)D` Lorentz boost with reference cone speed `c_0 > 0` built directly from
    `Work.Base.MathlibBridges.boostDirMat`. -/
noncomputable def boost3DSpeed (c0 ux uy uz ch sh : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  scale3D (1 / c0) * boostDirMat ux uy uz ch sh * scale3D c0

/-- `(4+1)D` Minkowski metric `eta_5 = diag(-1, 1, 1, 1, 1)`. -/
def eta5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 => if i = j then (if i.val = 0 then -1 else 1) else 0

/-- `(4+1)D` dispersion metric `g_4(c^2) = diag(-1, c^2, c^2, c^2, c^2)`. -/
def metric4D (cSq : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 => if i = j then (if i.val = 0 then -1 else cSq) else 0

/-- `(4+1)D` spatial speed-rescaling matrix `S_4(c_0) = diag(1, c_0, c_0, c_0, c_0)`. -/
def scale4D (c0 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 => if i = j then (if i.val = 0 then 1 else c0) else 0

/-- Unit-speed `(4+1)D` Lorentz boost along spatial unit vector `u : Fin 4 -> R` with hyperbolic
    parameters `(ch, sh)`. -/
def boost4DMat (u : Fin 4 → ℝ) (ch sh : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 =>
    match i.val, j.val with
    | 0, 0 => ch
    | 0, 1 => -sh * u 0
    | 0, 2 => -sh * u 1
    | 0, 3 => -sh * u 2
    | 0, 4 => -sh * u 3
    | 1, 0 => -sh * u 0
    | 2, 0 => -sh * u 1
    | 3, 0 => -sh * u 2
    | 4, 0 => -sh * u 3
    | 1, 1 => 1 + (ch - 1) * u 0 * u 0
    | 1, 2 => (ch - 1) * u 0 * u 1
    | 1, 3 => (ch - 1) * u 0 * u 2
    | 1, 4 => (ch - 1) * u 0 * u 3
    | 2, 1 => (ch - 1) * u 1 * u 0
    | 2, 2 => 1 + (ch - 1) * u 1 * u 1
    | 2, 3 => (ch - 1) * u 1 * u 2
    | 2, 4 => (ch - 1) * u 1 * u 3
    | 3, 1 => (ch - 1) * u 2 * u 0
    | 3, 2 => (ch - 1) * u 2 * u 1
    | 3, 3 => 1 + (ch - 1) * u 2 * u 2
    | 3, 4 => (ch - 1) * u 2 * u 3
    | 4, 1 => (ch - 1) * u 3 * u 0
    | 4, 2 => (ch - 1) * u 3 * u 1
    | 4, 3 => (ch - 1) * u 3 * u 2
    | _, _ => 1 + (ch - 1) * u 3 * u 3

/-- General `(4+1)D` Lorentz boost with reference cone speed `c_0 > 0`. -/
noncomputable def boost4DSpeed (c0 : ℝ) (u : Fin 4 → ℝ) (ch sh : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  scale4D (1 / c0) * boost4DMat u ch sh * scale4D c0

private theorem frobSqR_eq_zero_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobSqR A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    ext i j
    have hRowNonneg : ∀ r : Fin d, 0 ≤ ∑ c : Fin d, A r c * A r c :=
      fun r => Finset.sum_nonneg fun c _ => mul_self_nonneg (A r c)
    have hRowZero : ∑ c : Fin d, A i c * A i c = 0 := by
      have hLe := Finset.single_le_sum (fun r _ => hRowNonneg r) (Finset.mem_univ i)
      unfold frobSqR frobInnerR at h0
      linarith [hRowNonneg i]
    have hEntryZero : A i j * A i j = 0 := by
      have hLe := Finset.single_le_sum (fun c _ => mul_self_nonneg (A i c)) (Finset.mem_univ j)
      linarith [mul_self_nonneg (A i j)]
    exact mul_self_eq_zero.mp hEntryZero
  · intro h0
    subst h0
    simp [frobSqR, frobInnerR]

private theorem orthogonal_frob_split {d : ℕ} (hd : 0 < d) (R : Matrix (Fin d) (Fin d) ℝ) :
    (birefringencePart R).trace = 0 ∧
    frobInnerR ((conformalMean R - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) (birefringencePart R) = 0 ∧
    frobSqR (R - 1) = (d : ℝ) * (conformalMean R - 1) ^ 2 + frobSqR (birefringencePart R) ∧
    (birefringencePart R = 0 ↔ R = conformalMean R • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    (frobSqR (R - 1) = 0 ↔ R = 1) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdNe : (d : ℝ) ≠ 0 := ne_of_gt hdPos
  have hTrOne : (1 : Matrix (Fin d) (Fin d) ℝ).trace = (d : ℝ) := by
    simp [Matrix.trace, Matrix.diag]
  have hTrM0 : (birefringencePart R).trace = 0 := by
    unfold birefringencePart conformalMean
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hTrOne]
    field_simp [hdNe]
    ring
  have hOrth :
      frobInnerR ((conformalMean R - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) (birefringencePart R) =
        0 := by
    unfold frobInnerR
    have hRow : ∀ i : Fin d,
        (∑ j : Fin d,
          (((conformalMean R - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) *
            birefringencePart R i j) =
        (conformalMean R - 1) * birefringencePart R i i := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      · intro j _ hji
        simp only [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hji), smul_eq_mul, mul_zero,
          zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    simp_rw [hRow, ← Finset.mul_sum]
    change (conformalMean R - 1) * (birefringencePart R).trace = 0
    rw [hTrM0, mul_zero]
  have hScalSq :
      frobSqR ((conformalMean R - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (d : ℝ) * (conformalMean R - 1) ^ 2 := by
    unfold frobSqR frobInnerR
    have hRow : ∀ i : Fin d,
        (∑ j : Fin d,
          (((conformalMean R - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) *
          (((conformalMean R - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j)) =
        (conformalMean R - 1) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sq]
      · intro j _ hji
        simp only [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hji), smul_eq_mul, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    simp_rw [hRow]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSplit :
      R - 1 = (conformalMean R - 1) • (1 : Matrix (Fin d) (Fin d) ℝ) + birefringencePart R := by
    unfold birefringencePart
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hPyth :
      frobSqR (R - 1) = (d : ℝ) * (conformalMean R - 1) ^ 2 + frobSqR (birefringencePart R) := by
    rw [hSplit]
    have hExp : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
        frobSqR (A + B) = frobSqR A + 2 * frobInnerR A B + frobSqR B := by
      intro A B
      unfold frobSqR frobInnerR
      have hStep : ∀ i j : Fin d,
          (A i j + B i j) * (A i j + B i j) =
            A i j * A i j + 2 * (A i j * B i j) + B i j * B i j := by
        intro i j; ring
      simp only [Matrix.add_apply, hStep, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hExp, hScalSq, hOrth]
    ring
  refine ⟨hTrM0, hOrth, hPyth, ?_, ?_⟩
  · unfold birefringencePart
    exact sub_eq_zero
  · rw [frobSqR_eq_zero_iff, sub_eq_zero]

private theorem boost3DSpeed_col0 (c0 ux uy uz ch sh : ℝ) :
    boost3DSpeed c0 ux uy uz ch sh 0 0 = ch ∧
    boost3DSpeed c0 ux uy uz ch sh 1 0 = -(sh * ux) / c0 ∧
    boost3DSpeed c0 ux uy uz ch sh 2 0 = -(sh * uy) / c0 ∧
    boost3DSpeed c0 ux uy uz ch sh 3 0 = -(sh * uz) / c0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [boost3DSpeed, scale3D, boostDirMat, Matrix.mul_apply] <;> ring

private theorem boost3DSpeed_preserves_and_locks (c0 ux uy uz ch sh : ℝ)
    (hc0 : 0 < c0) (hU : ux ^ 2 + uy ^ 2 + uz ^ 2 = 1) (hH : ch ^ 2 - sh ^ 2 = 1) :
    (boost3DSpeed c0 ux uy uz ch sh)ᵀ * metric3D (c0 ^ 2) * boost3DSpeed c0 ux uy uz ch sh =
      metric3D (c0 ^ 2) ∧
    (sh ≠ 0 → ∀ c : ℝ,
      (boost3DSpeed c0 ux uy uz ch sh)ᵀ * metric3D (c ^ 2) * boost3DSpeed c0 ux uy uz ch sh =
        metric3D (c ^ 2) → c ^ 2 = c0 ^ 2) := by
  have hc0Ne : c0 ≠ 0 := ne_of_gt hc0
  have hScaleR : scale3D c0 * scale3D (1 / c0) = 1 := by
    ext i j
    simp only [scale3D, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [hc0Ne]
  have hScaleL : scale3D (1 / c0) * scale3D c0 = 1 := by
    ext i j
    simp only [scale3D, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [hc0Ne]
  have hScaleT : ∀ x : ℝ, (scale3D x)ᵀ = scale3D x := fun x => by
    ext i j
    simp only [scale3D, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji]
  have hMetricFac : metric3D (c0 ^ 2) = scale3D c0 * eta4 * scale3D c0 := by
    ext i j
    simp only [metric3D, scale3D, eta4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  constructor
  · unfold boost3DSpeed
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hScaleT, hScaleT, hMetricFac]
    have hBase := (boostDir_preserves_eta_and_det_one ux uy uz ch sh hU hH).1
    calc scale3D c0 * ((boostDirMat ux uy uz ch sh)ᵀ * scale3D (1 / c0)) *
          (scale3D c0 * eta4 * scale3D c0) *
          (scale3D (1 / c0) * boostDirMat ux uy uz ch sh * scale3D c0)
        = scale3D c0 * (boostDirMat ux uy uz ch sh)ᵀ *
            (scale3D (1 / c0) * scale3D c0) * eta4 *
            (scale3D c0 * scale3D (1 / c0)) *
            boostDirMat ux uy uz ch sh * scale3D c0 := by
            simp only [Matrix.mul_assoc]
      _ = scale3D c0 * ((boostDirMat ux uy uz ch sh)ᵀ * eta4 * boostDirMat ux uy uz ch sh) *
            scale3D c0 := by
            rw [hScaleL, hScaleR, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = scale3D c0 * eta4 * scale3D c0 := by rw [hBase]
  · intro hSh c hPres
    have h00 := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 0 0) hPres
    obtain ⟨b0, b1, b2, b3⟩ := boost3DSpeed_col0 c0 ux uy uz ch sh
    have hExpand :
        ((boost3DSpeed c0 ux uy uz ch sh)ᵀ * metric3D (c ^ 2) *
          boost3DSpeed c0 ux uy uz ch sh) 0 0 =
        -ch ^ 2 + (c ^ 2 / c0 ^ 2) * sh ^ 2 * (ux ^ 2 + uy ^ 2 + uz ^ 2) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, metric3D, b0, b1, b2, b3]
      field_simp [hc0Ne]
      ring
    have hRHS : metric3D (c ^ 2) 0 0 = -1 := by simp [metric3D]
    rw [hExpand, hRHS, hU, mul_one] at h00
    have hZero : (c ^ 2 - c0 ^ 2) * sh ^ 2 = 0 := by
      have hEq0 : -ch ^ 2 + c ^ 2 / c0 ^ 2 * sh ^ 2 + 1 = 0 := by linarith
      have hMul : (-ch ^ 2 + c ^ 2 / c0 ^ 2 * sh ^ 2 + 1) * c0 ^ 2 = 0 := by rw [hEq0, zero_mul]
      have hId : (-ch ^ 2 + c ^ 2 / c0 ^ 2 * sh ^ 2 + 1) * c0 ^ 2 =
          (c ^ 2 - c0 ^ 2) * sh ^ 2 - (ch ^ 2 - sh ^ 2 - 1) * c0 ^ 2 := by
        field_simp [hc0Ne]
        ring
      rw [hId, hH] at hMul
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_right (pow_ne_zero 2 hSh))

private theorem boost4DMat_preserves_eta5_time (u : Fin 4 → ℝ) (ch sh : ℝ)
    (hU : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1) (hH : ch ^ 2 - sh ^ 2 = 1)
    (j : Fin 5) :
    ((boost4DMat u ch sh)ᵀ * eta5 * boost4DMat u ch sh) 0 j = eta5 0 j ∧
    ((boost4DMat u ch sh)ᵀ * eta5 * boost4DMat u ch sh) j 0 = eta5 j 0 := by
  constructor <;>
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
    fin_cases j <;> simp [boost4DMat, eta5]
    · linear_combination sh ^ 2 * hU - hH
    · linear_combination (-sh * (ch - 1) * u 0) * hU
    · linear_combination (-sh * (ch - 1) * u 1) * hU
    · linear_combination (-sh * (ch - 1) * u 2) * hU
    · linear_combination (-sh * (ch - 1) * u 3) * hU

private theorem boost4DMat_preserves_eta5_space (u : Fin 4 → ℝ) (ch sh : ℝ)
    (hU : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1) (hH : ch ^ 2 - sh ^ 2 = 1)
    (a b : Fin 4) :
    ((boost4DMat u ch sh)ᵀ * eta5 * boost4DMat u ch sh) a.succ b.succ = eta5 a.succ b.succ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
  fin_cases a <;> fin_cases b <;> simp [boost4DMat, eta5]
  · linear_combination ((ch - 1) ^ 2 * u 0 ^ 2) * hU + (u 0 ^ 2) * hH
  · linear_combination ((ch - 1) ^ 2 * u 0 * u 1) * hU + (u 0 * u 1) * hH
  · linear_combination ((ch - 1) ^ 2 * u 0 * u 2) * hU + (u 0 * u 2) * hH
  · linear_combination ((ch - 1) ^ 2 * u 0 * u 3) * hU + (u 0 * u 3) * hH
  · linear_combination ((ch - 1) ^ 2 * u 1 * u 0) * hU + (u 1 * u 0) * hH
  · linear_combination ((ch - 1) ^ 2 * u 1 ^ 2) * hU + (u 1 ^ 2) * hH
  · linear_combination ((ch - 1) ^ 2 * u 1 * u 2) * hU + (u 1 * u 2) * hH
  · linear_combination ((ch - 1) ^ 2 * u 1 * u 3) * hU + (u 1 * u 3) * hH
  · linear_combination ((ch - 1) ^ 2 * u 2 * u 0) * hU + (u 2 * u 0) * hH
  · linear_combination ((ch - 1) ^ 2 * u 2 * u 1) * hU + (u 2 * u 1) * hH
  · linear_combination ((ch - 1) ^ 2 * u 2 ^ 2) * hU + (u 2 ^ 2) * hH
  · linear_combination ((ch - 1) ^ 2 * u 2 * u 3) * hU + (u 2 * u 3) * hH
  · linear_combination ((ch - 1) ^ 2 * u 3 * u 0) * hU + (u 3 * u 0) * hH
  · linear_combination ((ch - 1) ^ 2 * u 3 * u 1) * hU + (u 3 * u 1) * hH
  · linear_combination ((ch - 1) ^ 2 * u 3 * u 2) * hU + (u 3 * u 2) * hH
  · linear_combination ((ch - 1) ^ 2 * u 3 ^ 2) * hU + (u 3 ^ 2) * hH

private theorem boost4DMat_preserves_eta5 (u : Fin 4 → ℝ) (ch sh : ℝ)
    (hU : ∑ i : Fin 4, u i ^ 2 = 1) (hH : ch ^ 2 - sh ^ 2 = 1) :
    (boost4DMat u ch sh)ᵀ * eta5 * boost4DMat u ch sh = eta5 := by
  have hU4 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
    simpa only [Fin.sum_univ_four] using hU
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · exact (boost4DMat_preserves_eta5_time u ch sh hU4 hH j).1
  · refine Fin.cases ?_ (fun b => ?_) j
    · exact (boost4DMat_preserves_eta5_time u ch sh hU4 hH a.succ).2
    · exact boost4DMat_preserves_eta5_space u ch sh hU4 hH a b

private theorem boost4DSpeed_col0 (c0 : ℝ) (u : Fin 4 → ℝ) (ch sh : ℝ) :
    boost4DSpeed c0 u ch sh 0 0 = ch ∧
    boost4DSpeed c0 u ch sh 1 0 = -(sh * u 0) / c0 ∧
    boost4DSpeed c0 u ch sh 2 0 = -(sh * u 1) / c0 ∧
    boost4DSpeed c0 u ch sh 3 0 = -(sh * u 2) / c0 ∧
    boost4DSpeed c0 u ch sh 4 0 = -(sh * u 3) / c0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [boost4DSpeed, scale4D, boost4DMat, Matrix.mul_apply] <;> ring

private theorem boost4DSpeed_preserves_and_locks (c0 : ℝ) (u : Fin 4 → ℝ) (ch sh : ℝ)
    (hc0 : 0 < c0) (hU : ∑ i : Fin 4, u i ^ 2 = 1) (hH : ch ^ 2 - sh ^ 2 = 1) :
    (boost4DSpeed c0 u ch sh)ᵀ * metric4D (c0 ^ 2) * boost4DSpeed c0 u ch sh =
      metric4D (c0 ^ 2) ∧
    (sh ≠ 0 → ∀ c : ℝ,
      (boost4DSpeed c0 u ch sh)ᵀ * metric4D (c ^ 2) * boost4DSpeed c0 u ch sh =
        metric4D (c ^ 2) → c ^ 2 = c0 ^ 2) := by
  have hc0Ne : c0 ≠ 0 := ne_of_gt hc0
  have hU4 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
    simpa only [Fin.sum_univ_four] using hU
  have hScaleR : scale4D c0 * scale4D (1 / c0) = 1 := by
    ext i j
    simp only [scale4D, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [hc0Ne]
  have hScaleL : scale4D (1 / c0) * scale4D c0 = 1 := by
    ext i j
    simp only [scale4D, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [hc0Ne]
  have hScaleT : ∀ x : ℝ, (scale4D x)ᵀ = scale4D x := fun x => by
    ext i j
    simp only [scale4D, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji]
  have hMetricFac : metric4D (c0 ^ 2) = scale4D c0 * eta5 * scale4D c0 := by
    ext i j
    simp only [metric4D, scale4D, eta5, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  constructor
  · unfold boost4DSpeed
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hScaleT, hScaleT, hMetricFac]
    have hBase := boost4DMat_preserves_eta5 u ch sh hU hH
    calc scale4D c0 * ((boost4DMat u ch sh)ᵀ * scale4D (1 / c0)) *
          (scale4D c0 * eta5 * scale4D c0) *
          (scale4D (1 / c0) * boost4DMat u ch sh * scale4D c0)
        = scale4D c0 * (boost4DMat u ch sh)ᵀ *
            (scale4D (1 / c0) * scale4D c0) * eta5 *
            (scale4D c0 * scale4D (1 / c0)) *
            boost4DMat u ch sh * scale4D c0 := by
            simp only [Matrix.mul_assoc]
      _ = scale4D c0 * ((boost4DMat u ch sh)ᵀ * eta5 * boost4DMat u ch sh) * scale4D c0 := by
            rw [hScaleL, hScaleR, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = scale4D c0 * eta5 * scale4D c0 := by rw [hBase]
  · intro hSh c hPres
    have h00 := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℝ => X 0 0) hPres
    obtain ⟨b0, b1, b2, b3, b4⟩ := boost4DSpeed_col0 c0 u ch sh
    have hExpand :
        ((boost4DSpeed c0 u ch sh)ᵀ * metric4D (c ^ 2) * boost4DSpeed c0 u ch sh) 0 0 =
        -ch ^ 2 + (c ^ 2 / c0 ^ 2) * sh ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five, metric4D, b0, b1, b2, b3, b4]
      field_simp [hc0Ne]
      ring
    have hRHS : metric4D (c ^ 2) 0 0 = -1 := by simp [metric4D]
    rw [hExpand, hRHS, hU4, mul_one] at h00
    have hZero : (c ^ 2 - c0 ^ 2) * sh ^ 2 = 0 := by
      have hEq0 : -ch ^ 2 + c ^ 2 / c0 ^ 2 * sh ^ 2 + 1 = 0 := by linarith
      have hMul : (-ch ^ 2 + c ^ 2 / c0 ^ 2 * sh ^ 2 + 1) * c0 ^ 2 = 0 := by rw [hEq0, zero_mul]
      have hId : (-ch ^ 2 + c ^ 2 / c0 ^ 2 * sh ^ 2 + 1) * c0 ^ 2 =
          (c ^ 2 - c0 ^ 2) * sh ^ 2 - (ch ^ 2 - sh ^ 2 - 1) * c0 ^ 2 := by
        field_simp [hc0Ne]
        ring
      rw [hId, hH] at hMul
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_right (pow_ne_zero 2 hSh))

/-- Headline Theorem 5 (Orthogonal Cone-Ratio Split, Single-Boost Locking Uniqueness, and
    Vacuum-Cherenkov Corollary):
    1. For every `d > 0` (in particular `d = 3` and `d = 4`) and any `d x d` ratio matrix `R`,
       `R - I_d = (r - 1) I_d + M_0` with `r = Tr(R) / d`, `Tr(M_0) = 0`, orthogonal inner product
       `<(r - 1) I_d, M_0>_F = 0`, exact Frobenius split `||R - I_d||_F^2 = d (r - 1)^2 + ||M_0||_F^2`,
       `M_0 = 0 <-> R = r I_d`, and `||R - I_d||_F^2 = 0 <-> R = I_d`.
    2. `(3+1)D` single-boost locking uniqueness (via `Work.Base.MathlibBridges.boostDirMat`): any
       single nontrivial boost `Lambda(u, ch, sh)` (`|u|^2 = 1`, `ch^2 - sh^2 = 1`, `sh != 0`,
       `c_0 > 0`) preserves `g_3(c_0^2)` and algebraically forces `c_1^2 = c_0^2 = c_2^2` whenever
       both `g_3(c_1^2)` and `g_3(c_2^2)` are invariant.
    3. `(4+1)D` single-boost locking uniqueness: the identical locking law `c_1^2 = c_0^2 = c_2^2`
       holds for any single nontrivial `(4+1)D` boost `boost4DSpeed c0 u ch sh`.
    4. Vacuum-Cherenkov cone-splitting corollary: whenever `0 < c_2 < c_1` and `k != 0` lies on
       species-1's null shell `omega^2 = c_1^2 |k|^2`, `omega^2 - c_2^2 |k|^2 = (c_1^2 - c_2^2) |k|^2 > 0`,
       vanishing for positive speeds iff `c_1 = c_2`. -/
theorem thm_sdlc_cone_ratio_orthogonal_split_and_single_boost_locking :
    -- 1. Orthogonal Frobenius split for all d > 0 (covering d = 3 and d = 4)
    (∀ (d : ℕ), 0 < d → ∀ R : Matrix (Fin d) (Fin d) ℝ,
      (birefringencePart R).trace = 0 ∧
      frobInnerR ((conformalMean R - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) (birefringencePart R) = 0 ∧
      frobSqR (R - 1) = (d : ℝ) * (conformalMean R - 1) ^ 2 + frobSqR (birefringencePart R) ∧
      (birefringencePart R = 0 ↔ R = conformalMean R • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      (frobSqR (R - 1) = 0 ↔ R = 1)) ∧
    -- 2. (3+1)D single-boost locking uniqueness
    (∀ (c0 ux uy uz ch sh c1 c2 : ℝ),
      0 < c0 → ux ^ 2 + uy ^ 2 + uz ^ 2 = 1 → ch ^ 2 - sh ^ 2 = 1 →
      (boost3DSpeed c0 ux uy uz ch sh)ᵀ * metric3D (c0 ^ 2) * boost3DSpeed c0 ux uy uz ch sh =
        metric3D (c0 ^ 2) ∧
      (sh ≠ 0 →
        (boost3DSpeed c0 ux uy uz ch sh)ᵀ * metric3D (c1 ^ 2) * boost3DSpeed c0 ux uy uz ch sh =
          metric3D (c1 ^ 2) →
        (boost3DSpeed c0 ux uy uz ch sh)ᵀ * metric3D (c2 ^ 2) * boost3DSpeed c0 ux uy uz ch sh =
          metric3D (c2 ^ 2) →
        c1 ^ 2 = c0 ^ 2 ∧ c2 ^ 2 = c0 ^ 2 ∧ c1 ^ 2 = c2 ^ 2)) ∧
    -- 3. (4+1)D single-boost locking uniqueness
    (∀ (c0 : ℝ) (u : Fin 4 → ℝ) (ch sh c1 c2 : ℝ),
      0 < c0 → (∑ i : Fin 4, u i ^ 2) = 1 → ch ^ 2 - sh ^ 2 = 1 →
      (boost4DSpeed c0 u ch sh)ᵀ * metric4D (c0 ^ 2) * boost4DSpeed c0 u ch sh =
        metric4D (c0 ^ 2) ∧
      (sh ≠ 0 →
        (boost4DSpeed c0 u ch sh)ᵀ * metric4D (c1 ^ 2) * boost4DSpeed c0 u ch sh =
          metric4D (c1 ^ 2) →
        (boost4DSpeed c0 u ch sh)ᵀ * metric4D (c2 ^ 2) * boost4DSpeed c0 u ch sh =
          metric4D (c2 ^ 2) →
        c1 ^ 2 = c0 ^ 2 ∧ c2 ^ 2 = c0 ^ 2 ∧ c1 ^ 2 = c2 ^ 2)) ∧
    -- 4. Vacuum-Cherenkov cone-splitting corollary
    (∀ (d : ℕ) (c1 c2 ω : ℝ) (k : Fin d → ℝ),
      0 < c1 → 0 < c2 → 0 < (∑ i : Fin d, k i ^ 2) →
      ω ^ 2 = c1 ^ 2 * (∑ i : Fin d, k i ^ 2) →
      (ω ^ 2 - c2 ^ 2 * (∑ i : Fin d, k i ^ 2) = (c1 ^ 2 - c2 ^ 2) * (∑ i : Fin d, k i ^ 2)) ∧
      (c2 < c1 → 0 < ω ^ 2 - c2 ^ 2 * (∑ i : Fin d, k i ^ 2)) ∧
      (ω ^ 2 - c2 ^ 2 * (∑ i : Fin d, k i ^ 2) = 0 ↔ c1 = c2)) := by
  refine ⟨fun d hd R => orthogonal_frob_split hd R, ?_, ?_, ?_⟩
  · intro c0 ux uy uz ch sh c1 c2 hc0 hU hH
    obtain ⟨hPres0, hLock⟩ := boost3DSpeed_preserves_and_locks c0 ux uy uz ch sh hc0 hU hH
    refine ⟨hPres0, fun hSh hP1 hP2 => ?_⟩
    have h1 := hLock hSh c1 hP1
    have h2 := hLock hSh c2 hP2
    exact ⟨h1, h2, h1.trans h2.symm⟩
  · intro c0 u ch sh c1 c2 hc0 hU hH
    obtain ⟨hPres0, hLock⟩ := boost4DSpeed_preserves_and_locks c0 u ch sh hc0 hU hH
    refine ⟨hPres0, fun hSh hP1 hP2 => ?_⟩
    have h1 := hLock hSh c1 hP1
    have h2 := hLock hSh c2 hP2
    exact ⟨h1, h2, h1.trans h2.symm⟩
  · intro d c1 c2 ω k hc1 hc2 hk hShell
    have hEq :
        ω ^ 2 - c2 ^ 2 * (∑ i : Fin d, k i ^ 2) = (c1 ^ 2 - c2 ^ 2) * (∑ i : Fin d, k i ^ 2) := by
      rw [hShell]
      ring
    refine ⟨hEq, ?_, ?_⟩
    · intro hLt
      rw [hEq]
      exact mul_pos (by nlinarith) hk
    · rw [hEq, mul_eq_zero]
      constructor
      · intro h0
        have hSq : c1 ^ 2 - c2 ^ 2 = 0 := h0.resolve_right (ne_of_gt hk)
        nlinarith
      · intro heq
        left
        rw [heq, sub_self]

end SO4DiscrepancyAndLorentzCones
end Work
