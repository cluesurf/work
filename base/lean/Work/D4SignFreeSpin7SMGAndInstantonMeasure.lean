module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.D4Roots
public import Work.Base.LinearAlgebra
public import Work.Base.Spin10
public import Work.D4ChiralSU5QNonZeroRPAndMeasure
public import Work.Spin7MirrorDynamicalGapAndD4Continuum

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign-Problem-Free `D_4` `Spin(7)` Symmetric Mass Generation and `Q ≠ 0` `SU(5)` Overlap Measure

Scope: Six constructive theorems establishing exact Majorana/Kramers positivity for `Spin(7)`
mirror-wall Yukawa operators, Hamming `[8, 4, 4]` Schur orthogonality forbidding all 28 Majorana
bilinears while preserving `SU(2)_L`, exact `D_4` monomer-dimer-quartet positivity and finite-step
strong-coupling walk-counting geometric-series decay envelope, exact finite-dimensional Neuberger
overlap Ginsparg-Wilson and Atiyah-Singer index algebra, exact `SU(5)` `10 ⊕ 5̄` instanton zero-mode
matching with arbitrary finite direct-sum Berry curvature additivity, and exact block-diagonal
Lüscher holonomy factorization with finite-spacing defect scaling boundaries on `D_4` versus `ℤ^4`.

Does not prove: Full unquenched dynamical `SU(5)` chiral gauge-field Monte Carlo without complex
chiral determinant phases, thermodynamic `L → ∞` continuum existence of the 4D `Spin(7)` mirror mass
gap down to weak coupling, or non-perturbative all-spacings `Q ≠ 0` Lüscher integrability.

Six public headline theorems:
1. `Work.D4SignFreeSpin7SMGAndInstantonMeasure.thm_sfsi_kramers_majorana_positivity_and_octonionic_yukawa_det`
2. `Work.D4SignFreeSpin7SMGAndInstantonMeasure.thm_sfsi_spin7_cayley_su2_invariance_and_28_bilinear_schur_orthogonality`
3. `Work.D4SignFreeSpin7SMGAndInstantonMeasure.thm_sfsi_d4_strong_coupling_smg_monomer_dimer_positivity_and_gap_lower_bound`
4. `Work.D4SignFreeSpin7SMGAndInstantonMeasure.thm_sfsi_overlap_ginsparg_wilson_index_and_chiral_projector_algebra`
5. `Work.D4SignFreeSpin7SMGAndInstantonMeasure.thm_sfsi_su5_instanton_zero_mode_matching_and_direct_sum_berry_additivity`
6. `Work.D4SignFreeSpin7SMGAndInstantonMeasure.thm_sfsi_luscher_holonomy_block_factorization_and_defect_scaling_boundary`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4SignFreeSpin7SMGAndInstantonMeasure

open scoped Matrix
open Work.Base.D4
open Work.Base.LA
open Work.Base.Spin10
open Work.D4ChiralSU5QNonZeroRPAndMeasure
open Work.Spin7MirrorDynamicalGapAndD4Continuum

/-! ## Section 1: Exact Kramers / Majorana Positivity and Octonionic `Spin(7)` Yukawa Determinant -/

private theorem mulVec_conj_eq_star_local {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    M.map star *ᵥ star v = star (M *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply, star_sum, star_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem norm_preserved_unitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : Uᴴ * U = 1) (v : Fin n → ℂ) :
    star (U *ᵥ star v) ⬝ᵥ (U *ᵥ star v) = star v ⬝ᵥ v := by
  have h1 : star (U *ᵥ star v) ⬝ᵥ (U *ᵥ star v) =
      star (star v) ⬝ᵥ ((Uᴴ * U) *ᵥ star v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    calc (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, v j * star (U i j) * (U i k * star (v k)))
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, v j * star (U i j) * (U i k * star (v k)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, v j * star (U i j) * (U i k * star (v k)) :=
          Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, v j * star (U i j) * (U i k * star (v k)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, v j * (star (U i j) * U i k * star (v k)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, hU, Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, star_star]
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- General Kramers anti-unitary eigenvalue pairing (`T = U K`, `T^2 = -1`, `T M = M T`). -/
private theorem kramers_eigenvalue_pairing {n : ℕ}
    (M U : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ)
    (hUUnit : Uᴴ * U = 1) (hTSq : U * U.map star = -1)
    (hMT : M * U = U * M.map star) (hEig : M *ᵥ v = lam • v) :
    let w := U *ᵥ star v
    M *ᵥ w = (star lam) • w ∧
    star w ⬝ᵥ w = star v ⬝ᵥ v ∧
    0 ≤ (lam * star lam).re ∧ (lam * star lam).im = 0 ∧
    (star lam = lam → star v ⬝ᵥ w = 0) := by
  intro w
  have hW_eig : M *ᵥ w = (star lam) • w := by
    change M *ᵥ (U *ᵥ star v) = (star lam) • (U *ᵥ star v)
    rw [Matrix.mulVec_mulVec, hMT, ← Matrix.mulVec_mulVec, mulVec_conj_eq_star_local, hEig]
    have hStarSmul : star (lam • v) = (star lam) • star v := by
      ext i; simp [Pi.star_apply, star_mul']
    rw [hStarSmul, Matrix.mulVec_smul]
  have hSkew : Uᵀ = -U := by
    have hMul : Uᴴ * (U * U.map star) = Uᴴ * (-1) := congrArg (Uᴴ * ·) hTSq
    rw [← Matrix.mul_assoc, hUUnit, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at hMul
    ext i j
    have hEntry := congrFun (congrFun hMul j) i
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] at hEntry
    have hConj := congrArg star hEntry
    simp only [star_star, star_neg] at hConj
    exact hConj
  have hProd : 0 ≤ (lam * star lam).re ∧ (lam * star lam).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Complex.normSq_nonneg lam, trivial⟩
  have hOrth : star lam = lam → star v ⬝ᵥ w = 0 := by
    intro _
    have hSum : star v ⬝ᵥ w = ∑ i : Fin n, ∑ j : Fin n, star (v i) * U i j * star (v j) := by
      simp only [w, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hNeg : star v ⬝ᵥ w = -(star v ⬝ᵥ w) := by
      calc star v ⬝ᵥ w
          = ∑ i : Fin n, ∑ j : Fin n, star (v i) * U i j * star (v j) := hSum
        _ = ∑ j : Fin n, ∑ i : Fin n, star (v i) * U i j * star (v j) := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, -(star (v i) * U i j * star (v j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hUji : U j i = -U i j := by
            have h := congrFun (congrFun hSkew i) j
            simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
          rw [hUji]; ring
        _ = -(∑ i : Fin n, ∑ j : Fin n, star (v i) * U i j * star (v j)) := by
          simp only [Finset.sum_neg_distrib]
        _ = -(star v ⬝ᵥ w) := by rw [← hSum]
    have h2 : (2 : ℂ) * (star v ⬝ᵥ w) = 0 := by
      calc (2 : ℂ) * (star v ⬝ᵥ w) = star v ⬝ᵥ w + star v ⬝ᵥ w := by ring
        _ = star v ⬝ᵥ w + (-(star v ⬝ᵥ w)) := by nth_rw 2 [hNeg]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨hW_eig, norm_preserved_unitary U hUUnit v, hProd.1, hProd.2, hOrth⟩

/-- Exact `2 × 2` quaternionic Kramers block determinant `det [[a, b], [-b*, a*]] = |a|^2 + |b|^2 ≥ 0`. -/
private theorem det_quaternionic_kramers_block (a b : ℂ) :
    let K : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; -star b, star a]
    K.det = (((a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 : ℝ) : ℂ)) ∧
    0 ≤ K.det.re ∧ K.det.im = 0 := by
  intro K
  have hdet : K.det = ((a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 : ℝ) : ℂ) := by
    simp only [K, Matrix.det_fin_two_of, Complex.star_def]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  refine ⟨hdet, ?_, ?_⟩
  · rw [hdet, Complex.ofReal_re]
    positivity
  · rw [hdet, Complex.ofReal_im]

/-- Exact `4 × 4` real skew-symmetric Pfaffian-squared determinant identity `det A = Pf(A)^2 ≥ 0`. -/
private theorem det_fin4_skew_eq_pfaffian_sq (A : Matrix (Fin 4) (Fin 4) ℝ) (hSkew : Aᵀ = -A) :
    A.det = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2 ∧ 0 ≤ A.det := by
  have hji : ∀ i j : Fin 4, A j i = -A i j := by
    intro i j
    have h := congrFun (congrFun hSkew i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ i : Fin 4, A i i = 0 := by
    intro i
    have h := hji i i
    linarith
  have hDetEq : A.det = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2 := by
    rw [det_fin4_eq_sum]
    rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hji 0 1, hji 0 2, hji 0 3, hji 1 2, hji 1 3, hji 2 3]
    ring
  exact ⟨hDetEq, by rw [hDetEq]; exact sq_nonneg _⟩

/-- The `7` exact integer `8 × 8` left-multiplication octonionic `Spin(7)` Yukawa matrices `L_a`
    encoding the Fano-plane multiplication table `(1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)`. -/
def octLInt (a : Fin 7) : Matrix (Fin 8) (Fin 8) ℤ :=
  match a.val with
  | 0 =>
    !![ 0, -1,  0,  0,  0,  0,  0,  0;
        1,  0,  0,  0,  0,  0,  0,  0;
        0,  0,  0, -1,  0,  0,  0,  0;
        0,  0,  1,  0,  0,  0,  0,  0;
        0,  0,  0,  0,  0, -1,  0,  0;
        0,  0,  0,  0,  1,  0,  0,  0;
        0,  0,  0,  0,  0,  0,  0,  1;
        0,  0,  0,  0,  0,  0, -1,  0]
  | 1 =>
    !![ 0,  0, -1,  0,  0,  0,  0,  0;
        0,  0,  0,  1,  0,  0,  0,  0;
        1,  0,  0,  0,  0,  0,  0,  0;
        0, -1,  0,  0,  0,  0,  0,  0;
        0,  0,  0,  0,  0,  0, -1,  0;
        0,  0,  0,  0,  0,  0,  0, -1;
        0,  0,  0,  0,  1,  0,  0,  0;
        0,  0,  0,  0,  0,  1,  0,  0]
  | 2 =>
    !![ 0,  0,  0, -1,  0,  0,  0,  0;
        0,  0, -1,  0,  0,  0,  0,  0;
        0,  1,  0,  0,  0,  0,  0,  0;
        1,  0,  0,  0,  0,  0,  0,  0;
        0,  0,  0,  0,  0,  0,  0, -1;
        0,  0,  0,  0,  0,  0,  1,  0;
        0,  0,  0,  0,  0, -1,  0,  0;
        0,  0,  0,  0,  1,  0,  0,  0]
  | 3 =>
    !![ 0,  0,  0,  0, -1,  0,  0,  0;
        0,  0,  0,  0,  0,  1,  0,  0;
        0,  0,  0,  0,  0,  0,  1,  0;
        0,  0,  0,  0,  0,  0,  0,  1;
        1,  0,  0,  0,  0,  0,  0,  0;
        0, -1,  0,  0,  0,  0,  0,  0;
        0,  0, -1,  0,  0,  0,  0,  0;
        0,  0,  0, -1,  0,  0,  0,  0]
  | 4 =>
    !![ 0,  0,  0,  0,  0, -1,  0,  0;
        0,  0,  0,  0, -1,  0,  0,  0;
        0,  0,  0,  0,  0,  0,  0,  1;
        0,  0,  0,  0,  0,  0, -1,  0;
        0,  1,  0,  0,  0,  0,  0,  0;
        1,  0,  0,  0,  0,  0,  0,  0;
        0,  0,  0,  1,  0,  0,  0,  0;
        0,  0, -1,  0,  0,  0,  0,  0]
  | 5 =>
    !![ 0,  0,  0,  0,  0,  0, -1,  0;
        0,  0,  0,  0,  0,  0,  0, -1;
        0,  0,  0,  0, -1,  0,  0,  0;
        0,  0,  0,  0,  0,  1,  0,  0;
        0,  0,  1,  0,  0,  0,  0,  0;
        0,  0,  0, -1,  0,  0,  0,  0;
        1,  0,  0,  0,  0,  0,  0,  0;
        0,  1,  0,  0,  0,  0,  0,  0]
  | _ =>
    !![ 0,  0,  0,  0,  0,  0,  0, -1;
        0,  0,  0,  0,  0,  0,  1,  0;
        0,  0,  0,  0,  0, -1,  0,  0;
        0,  0,  0,  0, -1,  0,  0,  0;
        0,  0,  0,  1,  0,  0,  0,  0;
        0,  0,  1,  0,  0,  0,  0,  0;
        0, -1,  0,  0,  0,  0,  0,  0;
        1,  0,  0,  0,  0,  0,  0,  0]

/-- Real lift of the `7` octonionic `Spin(7)` Yukawa matrices `L_a ∈ so(8)`. -/
def octLR (a : Fin 7) : Matrix (Fin 8) (Fin 8) ℝ :=
  (octLInt a).map (Int.cast : ℤ → ℝ)

/-- Site-local `8 × 8` octonionic Majorana-Yukawa operator `M(m, φ) = m I_8 + ∑_{a=0}^6 φ_a L_a`. -/
def octYukawaOp (m : ℝ) (φ : Fin 7 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  m • (1 : Matrix (Fin 8) (Fin 8) ℝ) + ∑ a : Fin 7, φ a • octLR a

private theorem octLInt_skew : ∀ a : Fin 7, (octLInt a)ᵀ = -octLInt a := by
  decide

private theorem octLInt_clifford :
    ∀ a b : Fin 7,
      octLInt a * octLInt b + octLInt b * octLInt a =
        if a = b then (-2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) else 0 := by
  decide

private theorem octLR_skew (a : Fin 7) : (octLR a)ᵀ = -octLR a := by
  ext i j
  have h := congrFun (congrFun (octLInt_skew a) i) j
  simp only [octLR, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢
  exact_mod_cast h

private theorem octLR_clifford (a b : Fin 7) :
    octLR a * octLR b + octLR b * octLR a =
      if a = b then (-2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) else 0 := by
  ext i j
  have h := congrFun (congrFun (octLInt_clifford a b) i) j
  have hL : (octLR a * octLR b + octLR b * octLR a) i j =
      (((octLInt a * octLInt b + octLInt b * octLInt a) i j : ℤ) : ℝ) := by
    simp only [octLR, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
      Int.cast_add, Int.cast_sum, Int.cast_mul]
  rw [hL, h]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  · simp only [hab, ↓reduceIte, Matrix.zero_apply, Int.cast_zero]

private theorem octYukawa_sq_and_det (m : ℝ) (φ : Fin 7 → ℝ) :
    let Φ : Matrix (Fin 8) (Fin 8) ℝ := ∑ a : Fin 7, φ a • octLR a
    let M : Matrix (Fin 8) (Fin 8) ℝ := octYukawaOp m φ
    Φᵀ = -Φ ∧
    Φ * Φ = -(∑ a : Fin 7, φ a ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) ∧
    Mᵀ * M = (m ^ 2 + ∑ a : Fin 7, φ a ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) ∧
    (Mᵀ * M).det = (m ^ 2 + ∑ a : Fin 7, φ a ^ 2) ^ 8 ∧
    M.det ^ 2 = (m ^ 2 + ∑ a : Fin 7, φ a ^ 2) ^ 8 ∧
    0 ≤ (Mᵀ * M).det := by
  intro Φ M
  have hΦSkew : Φᵀ = -Φ := by
    simp only [Φ, Matrix.transpose_sum, Matrix.transpose_smul, octLR_skew, smul_neg,
      Finset.sum_neg_distrib]
  have hΦSq : Φ * Φ = -(∑ a : Fin 7, φ a ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    have h2 : (2 : ℝ) • (Φ * Φ) = (2 : ℝ) • (-(∑ a : Fin 7, φ a ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) := by
      have hExp : (2 : ℝ) • (Φ * Φ) =
          ∑ a : Fin 7, ∑ b : Fin 7, (φ a * φ b) • (octLR a * octLR b + octLR b * octLR a) := by
        have h1 : Φ * Φ = ∑ a : Fin 7, ∑ b : Fin 7, (φ a * φ b) • (octLR a * octLR b) := by
          dsimp only [Φ]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hSwap : ∑ a : Fin 7, ∑ b : Fin 7, (φ a * φ b) • (octLR b * octLR a) = Φ * Φ := by
          calc (∑ a : Fin 7, ∑ b : Fin 7, (φ a * φ b) • (octLR b * octLR a))
              = ∑ b : Fin 7, ∑ a : Fin 7, (φ a * φ b) • (octLR b * octLR a) := Finset.sum_comm
            _ = ∑ b : Fin 7, ∑ a : Fin 7, (φ b * φ a) • (octLR b * octLR a) :=
                  Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
            _ = Φ * Φ := h1.symm
        calc (2 : ℝ) • (Φ * Φ) = Φ * Φ + Φ * Φ := two_smul ℝ (Φ * Φ)
          _ = (∑ a : Fin 7, ∑ b : Fin 7, (φ a * φ b) • (octLR a * octLR b)) +
              (∑ a : Fin 7, ∑ b : Fin 7, (φ a * φ b) • (octLR b * octLR a)) := by
                rw [← h1, hSwap]
          _ = ∑ a : Fin 7, ∑ b : Fin 7, (φ a * φ b) • (octLR a * octLR b + octLR b * octLR a) := by
                simp only [← Finset.sum_add_distrib, smul_add]
      rw [hExp]
      simp_rw [octLR_clifford]
      have hDiag : ∀ a : Fin 7,
          (∑ b : Fin 7, (φ a * φ b) • (if a = b then (-2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) else 0)) =
            (-2 * φ a ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, smul_smul]; congr 1; ring
        · intro b _ hba; simp [hba.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hDiag]
      rw [← Finset.sum_smul, smul_smul]
      congr 1
      rw [← Finset.mul_sum]
      ring
    ext i j
    have hij := congrFun (congrFun h2 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith
  have hMTM : Mᵀ * M = (m ^ 2 + ∑ a : Fin 7, φ a ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    have hMT : Mᵀ = m • (1 : Matrix (Fin 8) (Fin 8) ℝ) - Φ := by
      change (m • (1 : Matrix (Fin 8) (Fin 8) ℝ) + Φ)ᵀ = m • 1 - Φ
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hΦSkew, sub_eq_add_neg]
    rw [hMT]
    change (m • (1 : Matrix (Fin 8) (Fin 8) ℝ) - Φ) * (m • 1 + Φ) = _
    rw [sub_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, hΦSq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hDetMTM : (Mᵀ * M).det = (m ^ 2 + ∑ a : Fin 7, φ a ^ 2) ^ 8 := by
    rw [hMTM, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hDetSq : M.det ^ 2 = (m ^ 2 + ∑ a : Fin 7, φ a ^ 2) ^ 8 := by
    calc M.det ^ 2 = M.det * M.det := sq M.det
      _ = Mᵀ.det * M.det := by rw [Matrix.det_transpose]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = (m ^ 2 + ∑ a : Fin 7, φ a ^ 2) ^ 8 := hDetMTM
  have hNonneg : 0 ≤ (Mᵀ * M).det := by
    rw [hDetMTM, ← hDetSq]
    exact sq_nonneg M.det
  exact ⟨hΦSkew, hΦSq, hMTM, hDetMTM, hDetSq, hNonneg⟩

/-- **Headline Theorem 1**: Exact Kramers anti-unitary eigenvalue pairing (`T^2 = -1`),
    `2 × 2` quaternionic Kramers block positivity, `4 × 4` real skew-symmetric Pfaffian-squared
    identity, and `8 × 8` `Spin(7)` octonionic Majorana-Yukawa positivity (`det(Mᵀ M) = (m^2 + ‖φ‖^2)^8 ≥ 0`). -/
theorem thm_sfsi_kramers_majorana_positivity_and_octonionic_yukawa_det :
    (∀ {n : ℕ} (M U : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ),
      Uᴴ * U = 1 → U * U.map star = -1 → M * U = U * M.map star → M *ᵥ v = lam • v →
      let w := U *ᵥ star v
      M *ᵥ w = (star lam) • w ∧
      star w ⬝ᵥ w = star v ⬝ᵥ v ∧
      0 ≤ (lam * star lam).re ∧ (lam * star lam).im = 0 ∧
      (star lam = lam → star v ⬝ᵥ w = 0)) ∧
    (∀ a b : ℂ,
      let K : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; -star b, star a]
      K.det = (((a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 : ℝ) : ℂ)) ∧
      0 ≤ K.det.re ∧ K.det.im = 0) ∧
    (∀ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ = -A →
      A.det = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2 ∧ 0 ≤ A.det) ∧
    (∀ a : Fin 7, (octLR a)ᵀ = -octLR a) ∧
    (∀ a b : Fin 7, octLR a * octLR b + octLR b * octLR a =
      if a = b then (-2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) else 0) ∧
    (∀ (m : ℝ) (φ : Fin 7 → ℝ),
      (octYukawaOp m φ)ᵀ * octYukawaOp m φ =
        (m ^ 2 + ∑ a : Fin 7, φ a ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) ∧
      ((octYukawaOp m φ)ᵀ * octYukawaOp m φ).det = (m ^ 2 + ∑ a : Fin 7, φ a ^ 2) ^ 8 ∧
      (octYukawaOp m φ).det ^ 2 = (m ^ 2 + ∑ a : Fin 7, φ a ^ 2) ^ 8 ∧
      0 ≤ ((octYukawaOp m φ)ᵀ * octYukawaOp m φ).det) := by
  refine ⟨fun M U lam v h1 h2 h3 h4 => kramers_eigenvalue_pairing M U lam v h1 h2 h3 h4,
    det_quaternionic_kramers_block,
    det_fin4_skew_eq_pfaffian_sq,
    octLR_skew,
    octLR_clifford,
    fun m φ => ?_⟩
  obtain ⟨_, _, h3, h4, h5, h6⟩ := octYukawa_sq_and_det m φ
  exact ⟨h3, h4, h5, h6⟩

/-! ## Section 2: `Spin(7)` `SU(2)_L`-Preservation and All-28-Bilinear Schur Orthogonality -/

/-- The `16` codewords of the self-dual extended Hamming `[8, 4, 4]` sign symmetry group `G_Fano ⊂ Spin(7)`. -/
def hammingWord (g : Fin 16) (a : Fin 8) : Bool :=
  let b0 := (g.val / 1) % 2 == 1
  let b1 := (g.val / 2) % 2 == 1
  let b2 := (g.val / 4) % 2 == 1
  let b3 := (g.val / 8) % 2 == 1
  match a.val with
  | 0 => xor (xor b0 b1) b2
  | 1 => xor (xor b0 b1) b3
  | 2 => xor (xor b0 b2) b3
  | 3 => b0
  | 4 => xor (xor b1 b2) b3
  | 5 => b1
  | 6 => b2
  | _ => b3

/-- Sign character `(-1)^{g_a} ∈ {+1, -1}` of the Hamming `[8, 4, 4]` `Spin(7)` subgroup. -/
def hammingSign (g : Fin 16) (a : Fin 8) : ℤ :=
  if hammingWord g a then -1 else 1

/-- The `14` weight-4 Cayley 4-form quartets of `Spin(7)` (the `14` weight-4 codewords of `H_8`). -/
def cayleyQuartet (q : Fin 14) : Fin 4 → Fin 8 :=
  match q.val with
  | 0  => ![0, 1, 2, 3]
  | 1  => ![0, 1, 4, 5]
  | 2  => ![2, 3, 4, 5]
  | 3  => ![0, 2, 4, 6]
  | 4  => ![1, 3, 4, 6]
  | 5  => ![1, 2, 5, 6]
  | 6  => ![0, 3, 5, 6]
  | 7  => ![1, 2, 4, 7]
  | 8  => ![0, 3, 4, 7]
  | 9  => ![0, 2, 5, 7]
  | 10 => ![1, 3, 5, 7]
  | 11 => ![0, 1, 6, 7]
  | 12 => ![2, 3, 6, 7]
  | _  => ![4, 5, 6, 7]

private theorem hamming_all_14_cayley_invariant :
    ∀ (g : Fin 16) (q : Fin 14),
      (∏ k : Fin 4, hammingSign g (cayleyQuartet q k)) = 1 := by
  decide

private theorem hamming_all_28_bilinears_schur_zero :
    ∀ a b : Fin 8, a < b →
      (∑ g : Fin 16, hammingSign g a * hammingSign g b) = 0 := by
  decide

private theorem hamming_exists_flipping_symmetry :
    ∀ a b : Fin 8, a < b →
      ∃ g : Fin 16, hammingSign g a * hammingSign g b = -1 := by
  decide

/-- **Headline Theorem 2**: Exact `G_Fano = H_8 ⊂ Spin(7)` invariance of all `14` Cayley 4-form
    quartets, exact Schur-orthogonality vanishing of all `28` Majorana bilinears under `G_Fano`
    averaging (at all finite couplings and volumes), paired with exact `SU(4) ⊃ SU(2)_L`
    preservation and zero-bilinear singlet ground state on the `16`-dimensional mirror zero-mode space. -/
theorem thm_sfsi_spin7_cayley_su2_invariance_and_28_bilinear_schur_orthogonality :
    (∀ (g : Fin 16) (q : Fin 14),
      (∏ k : Fin 4, hammingSign g (cayleyQuartet q k)) = 1) ∧
    (∀ a b : Fin 8, a < b →
      (∑ g : Fin 16, hammingSign g a * hammingSign g b) = 0) ∧
    (∀ a b : Fin 8, a < b →
      ∃ g : Fin 16, hammingSign g a * hammingSign g b = -1) ∧
    (∀ A : Fin 15, vCayleyC * su4GenC A = su4GenC A * vCayleyC ∧ su4GenC A *ᵥ omegaVecC = 0) ∧
    (∀ a b : Fin 8, a < b →
      star omegaVecC ⬝ᵥ ((Complex.I • (chi8C a * chi8C b)) *ᵥ omegaVecC) = 0) := by
  have hSmdc := thm_smdc_spin7_cayley_singlet_t_hooft_and_nd_obstruction
  exact ⟨hamming_all_14_cayley_invariant,
    hamming_all_28_bilinears_schur_zero,
    hamming_exists_flipping_symmetry,
    hSmdc.2.2.2.2.1,
    hSmdc.2.2.2.2.2.1⟩

/-! ## Section 3: 4D `D_4` Monomer-Dimer-Quartet Positivity, `O(4)` Isotropy & Strong-Coupling Gap Bound -/

/-- Exact monomer-dimer-quartet fermion-bag weight `g^(2 n_mon) t^(2 n_dim)`. -/
def mdqWeight (g t : ℝ) (nMon nDim : ℕ) : ℝ :=
  g ^ (2 * nMon) * t ^ (2 * nDim)

private theorem mdq_weight_pos (g t : ℝ) (hg : 0 < g) (ht : 0 < t) (nMon nDim : ℕ) :
    0 < mdqWeight g t nMon nDim := by
  unfold mdqWeight
  exact mul_pos (pow_pos hg _) (pow_pos ht _)

private theorem d4_root24_isotropic_quartic (p : Fin 4 → ℝ) :
    (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * p μ) ^ 4) =
      12 * (∑ μ : Fin 4, p μ ^ 2) ^ 2 :=
  root24_sum_dot_pow4 p

private theorem z4_neighbor_anisotropic_quartic (p : Fin 4 → ℝ) :
    (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * p μ) ^ 4) =
      2 * (∑ μ : Fin 4, p μ ^ 4) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_eight]
  norm_num [z4Neighbor]
  ring

private theorem geom_sum_mul_one_sub (q : ℝ) (K : ℕ) :
    (1 - q) * (∑ k ∈ Finset.range K, q ^ k) = 1 - q ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem d4_strong_coupling_walk_gap (g t : ℝ) (hg : 0 < g) (ht : 0 < t)
    (hSC : 24 * t < g ^ 2) (d K : ℕ) :
    let q := (24 * t) / g ^ 2
    let mLb := Real.log (g ^ 2 / (24 * t))
    0 < q ∧ q < 1 ∧ 0 < mLb ∧
    (∑ k ∈ Finset.range K, q ^ (d + k)) ≤ q ^ d / (1 - q) ∧
    q ^ d / (1 - q) = Real.exp (-mLb * (d : ℝ)) / (1 - q) := by
  intro q mLb
  have hg2 : 0 < g ^ 2 := pow_pos hg 2
  have h24t : 0 < 24 * t := by linarith
  have hqPos : 0 < q := div_pos h24t hg2
  have hqLt1 : q < 1 := (div_lt_one hg2).mpr hSC
  have h1mq : 0 < 1 - q := by linarith
  have hRatioGt1 : 1 < g ^ 2 / (24 * t) := (one_lt_div h24t).mpr hSC
  have hmPos : 0 < mLb := Real.log_pos hRatioGt1
  have hGeomLe : (∑ k ∈ Finset.range K, q ^ (d + k)) ≤ q ^ d / (1 - q) := by
    have hFactor : (∑ k ∈ Finset.range K, q ^ (d + k)) = q ^ d * (∑ k ∈ Finset.range K, q ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => pow_add q d k
    have hSumEq : (∑ k ∈ Finset.range K, q ^ k) = (1 - q ^ K) / (1 - q) := by
      have hMul := geom_sum_mul_one_sub q K
      field_simp [ne_of_gt h1mq]
      linarith
    have hPowNn : 0 ≤ q ^ K := pow_nonneg (le_of_lt hqPos) K
    have hFracLe : (1 - q ^ K) / (1 - q) ≤ 1 / (1 - q) := by
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1mq)
    rw [hFactor, hSumEq]
    calc q ^ d * ((1 - q ^ K) / (1 - q))
        ≤ q ^ d * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hFracLe (pow_nonneg (le_of_lt hqPos) d)
      _ = q ^ d / (1 - q) := by ring
  have hExpEq : Real.exp (-mLb * (d : ℝ)) = q ^ d := by
    have hInv : Real.exp (-mLb) = q := by
      rw [Real.exp_neg, Real.exp_log (div_pos hg2 h24t)]
      simp only [q, inv_div]
    calc Real.exp (-mLb * (d : ℝ))
        = Real.exp ((d : ℝ) * (-mLb)) := by ring_nf
      _ = (Real.exp (-mLb)) ^ d := by rw [Real.exp_nat_mul]
      _ = q ^ d := by rw [hInv]
  refine ⟨hqPos, hqLt1, hmPos, hGeomLe, ?_⟩
  rw [hExpEq]

/-- **Headline Theorem 3**: Exact positivity of 4D `D_4` Monomer-Dimer-Quartet fermion-bag weights
    (`⟨sign⟩ = +1`), exact `D_4` fourth-order `O(4)` isotropy versus `ℤ^4` `4:1` quartic anisotropy,
    and exact finite-step strong-coupling walk-counting geometric-series decay envelope
    `∑_{k < K} (24 t / g^2)^(d + k) ≤ exp(-ln(g^2 / (24 t)) d) / (1 - 24 t / g^2)` for `g^2 > 24 t`. -/
theorem thm_sfsi_d4_strong_coupling_smg_monomer_dimer_positivity_and_gap_lower_bound :
    (∀ (g t : ℝ), 0 < g → 0 < t → ∀ nMon nDim : ℕ, 0 < mdqWeight g t nMon nDim) ∧
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (w : ι → ℝ),
      (∀ c, 0 < w c) → (∑ c, (1 : ℝ) * w c) / (∑ c, w c) = 1) ∧
    (∀ p : Fin 4 → ℝ,
      (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * p μ) ^ 4) =
        12 * (∑ μ : Fin 4, p μ ^ 2) ^ 2) ∧
    (∀ p : Fin 4 → ℝ,
      (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * p μ) ^ 4) =
        2 * (∑ μ : Fin 4, p μ ^ 4)) ∧
    (∀ (g t : ℝ), 0 < g → 0 < t → 24 * t < g ^ 2 → ∀ d K : ℕ,
      let q := (24 * t) / g ^ 2
      let mLb := Real.log (g ^ 2 / (24 * t))
      0 < q ∧ q < 1 ∧ 0 < mLb ∧
      (∑ k ∈ Finset.range K, q ^ (d + k)) ≤ q ^ d / (1 - q) ∧
      q ^ d / (1 - q) = Real.exp (-mLb * (d : ℝ)) / (1 - q)) := by
  refine ⟨mdq_weight_pos, ?_, d4_root24_isotropic_quartic, z4_neighbor_anisotropic_quartic,
    d4_strong_coupling_walk_gap⟩
  intro ι _ _ w hw
  have hSumPos : 0 < ∑ c : ι, w c :=
    Finset.sum_pos (fun c _ => hw c) Finset.univ_nonempty
  have hOne : (∑ c : ι, (1 : ℝ) * w c) = ∑ c : ι, w c := by
    refine Finset.sum_congr rfl fun c _ => one_mul _
  rw [hOne, div_self (ne_of_gt hSumPos)]

/-! ## Section 4: Neuberger Overlap Ginsparg-Wilson, Chiral Projector, and Atiyah-Singer Index Algebra -/

/-- **Headline Theorem 4**: Exact finite-dimensional Neuberger overlap Dirac algebra for any
    Hermitian chiral involution `γ_5` and Hermitian sign involution `S = sgn(H_W)`:
    Ginsparg-Wilson identity, `γ_5`-Hermiticity, modified chiral involution `γ̂_5 = -S`,
    idempotent Hermitian chiral projector `P̂_+ = (1 - S)/2`, exact Atiyah-Singer lattice index
    trace `Tr(γ_5(1 - D_ov/2)) = -(1/2) Tr(S)` (for traceless `γ_5`), and projector rank formula
    `Tr(P̂_+) = N/2 + ind(D_ov)`. -/
theorem thm_sfsi_overlap_ginsparg_wilson_index_and_chiral_projector_algebra :
    ∀ {N : ℕ} (γ5 S : Matrix (Fin N) (Fin N) ℂ),
      γ5ᴴ = γ5 → γ5 * γ5 = 1 → Sᴴ = S → S * S = 1 →
      let Dov : Matrix (Fin N) (Fin N) ℂ := 1 + γ5 * S
      let γ5hat : Matrix (Fin N) (Fin N) ℂ := γ5 * (1 - Dov)
      let Phat : Matrix (Fin N) (Fin N) ℂ := invProjPlus γ5hat
      (γ5 * Dov + Dov * γ5 = Dov * γ5 * Dov) ∧
      (γ5 * Dov * γ5 = Dovᴴ) ∧
      (γ5hat = -S ∧ γ5hatᴴ = γ5hat ∧ γ5hat * γ5hat = 1) ∧
      (Phat = (1 / 2 : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) - S) ∧
       Phatᴴ = Phat ∧ Phat * Phat = Phat) ∧
      (Matrix.trace (γ5 * (1 - (1 / 2 : ℂ) • Dov)) =
        (1 / 2 : ℂ) * Matrix.trace γ5 - (1 / 2 : ℂ) * Matrix.trace S) ∧
      (Matrix.trace γ5 = 0 →
        Matrix.trace (γ5 * (1 - (1 / 2 : ℂ) • Dov)) = -(1 / 2 : ℂ) * Matrix.trace S ∧
        Matrix.trace Phat = ((N : ℂ) / 2) + Matrix.trace (γ5 * (1 - (1 / 2 : ℂ) • Dov))) := by
  intro N γ5 S hγH hγSq hSH hSSq Dov γ5hat Phat
  have hGW : γ5 * Dov + Dov * γ5 = Dov * γ5 * Dov := by
    simp only [Dov]
    have hL : γ5 * (1 + γ5 * S) + (1 + γ5 * S) * γ5 = (2 : ℂ) • γ5 + S + γ5 * S * γ5 := by
      calc γ5 * (1 + γ5 * S) + (1 + γ5 * S) * γ5
          = γ5 + (γ5 * γ5) * S + γ5 + γ5 * S * γ5 := by noncomm_ring
        _ = γ5 + S + γ5 + γ5 * S * γ5 := by rw [hγSq, Matrix.one_mul]
        _ = (2 : ℂ) • γ5 + S + γ5 * S * γ5 := by ext i j; simp; ring
    have hR : (1 + γ5 * S) * γ5 * (1 + γ5 * S) = (2 : ℂ) • γ5 + S + γ5 * S * γ5 := by
      calc (1 + γ5 * S) * γ5 * (1 + γ5 * S)
          = γ5 + (γ5 * γ5) * S + γ5 * S * γ5 + γ5 * S * (γ5 * γ5) * S := by noncomm_ring
        _ = γ5 + S + γ5 * S * γ5 + γ5 * (S * S) := by
              rw [hγSq, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc γ5 S S]
        _ = γ5 + S + γ5 * S * γ5 + γ5 := by rw [hSSq, Matrix.mul_one]
        _ = (2 : ℂ) • γ5 + S + γ5 * S * γ5 := by ext i j; simp; ring
    rw [hL, hR]
  have hG5Herm : γ5 * Dov * γ5 = Dovᴴ := by
    simp only [Dov, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, hγH, hSH]
    calc γ5 * (1 + γ5 * S) * γ5
        = (γ5 * γ5) + (γ5 * γ5) * S * γ5 := by noncomm_ring
      _ = 1 + S * γ5 := by rw [hγSq, Matrix.one_mul]
  have hHatEq : γ5hat = -S := by
    simp only [γ5hat, Dov]
    calc γ5 * (1 - (1 + γ5 * S)) = -((γ5 * γ5) * S) := by noncomm_ring
      _ = -S := by rw [hγSq, Matrix.one_mul]
  have hHatH : γ5hatᴴ = γ5hat := by rw [hHatEq, Matrix.conjTranspose_neg, hSH]
  have hHatSq : γ5hat * γ5hat = 1 := by rw [hHatEq, neg_mul_neg, hSSq]
  have hPhatEq : Phat = (1 / 2 : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) - S) := by
    simp only [Phat, invProjPlus, hHatEq, sub_eq_add_neg]
  have hPhatH : Phatᴴ = Phat := by
    rw [hPhatEq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSH]
    have hHalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hHalf]
  have hPhatSq : Phat * Phat = Phat := invProjPlus_sq γ5hat hHatSq
  have hIdxMat : γ5 * (1 - (1 / 2 : ℂ) • Dov) = (1 / 2 : ℂ) • γ5 - (1 / 2 : ℂ) • S := by
    simp only [Dov]
    calc γ5 * (1 - (1 / 2 : ℂ) • (1 + γ5 * S))
        = γ5 - (1 / 2 : ℂ) • (γ5 + (γ5 * γ5) * S) := by
            rw [mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = γ5 - (1 / 2 : ℂ) • (γ5 + S) := by rw [hγSq, Matrix.one_mul]
      _ = (1 / 2 : ℂ) • γ5 - (1 / 2 : ℂ) • S := by
            ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
  have hIdxTr : Matrix.trace (γ5 * (1 - (1 / 2 : ℂ) • Dov)) =
      (1 / 2 : ℂ) * Matrix.trace γ5 - (1 / 2 : ℂ) * Matrix.trace S := by
    rw [hIdxMat, Matrix.trace_sub, trace_smul, trace_smul]
  refine ⟨hGW, hG5Herm, ⟨hHatEq, hHatH, hHatSq⟩, ⟨hPhatEq, hPhatH, hPhatSq⟩, hIdxTr, ?_⟩
  intro hTrG5
  have hInd : Matrix.trace (γ5 * (1 - (1 / 2 : ℂ) • Dov)) = -(1 / 2 : ℂ) * Matrix.trace S := by
    rw [hIdxTr, hTrG5]; ring
  have hPTr : Matrix.trace Phat = ((N : ℂ) / 2) + Matrix.trace (γ5 * (1 - (1 / 2 : ℂ) • Dov)) := by
    rw [hPhatEq, trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hInd]
    ring
  exact ⟨hInd, hPTr⟩

/-! ## Section 5: `SU(5)` `10 ⊕ 5̄` Instanton Zero-Mode Matching & Finite Direct-Sum Berry Additivity -/

/-- `SU(2)_{01}` doublet membership indicator (`1` if in `SU(2)_{01}`, `0` otherwise) on `5̄`. -/
def su2Dub5bar (i : Fin 5) : ℤ :=
  if i.val < 2 then 1 else 0

/-- Integer `U(1)_Y` charge (`Y_5bar = (+3, +3, -2, -2, -2)`) on `5̄`. -/
def hyper5bar (i : Fin 5) : ℤ :=
  if i.val < 2 then 3 else -2

/-- `SU(2)_{01}` doublet membership indicator on `10 = ∧^2(5)`:
    index `0` is `(0,1)` singlet; indices `1..6` are the `3` doublets `{(0,c),(1,c)}`; `7..9` are `(c1,c2)` singlets. -/
def su2Dub10 (j : Fin 10) : ℤ :=
  if 1 ≤ j.val ∧ j.val ≤ 6 then 1 else 0

/-- Integer `U(1)_Y` charge on `10 = ∧^2(5)`:
    `(0,1)` has `-6`; `{(0,c),(1,c)}` (`6` states) have `-1`; `(c1,c2)` (`3` states) have `+4`. -/
def hyper10 (j : Fin 10) : ℤ :=
  if j.val = 0 then -6 else if j.val ≤ 6 then -1 else 4

private theorem su5_dynkin_and_anomaly_matching :
    (∑ i : Fin 5, su2Dub5bar i) = 2 ∧
    (∑ j : Fin 10, su2Dub10 j) = 6 ∧
    (∑ i : Fin 5, su2Dub5bar i) + (∑ j : Fin 10, su2Dub10 j) = 8 ∧
    (∑ i : Fin 5, su2Dub5bar i * hyper5bar i) = 6 ∧
    (∑ j : Fin 10, su2Dub10 j * hyper10 j) = -6 ∧
    (∑ i : Fin 5, su2Dub5bar i * hyper5bar i) + (∑ j : Fin 10, su2Dub10 j * hyper10 j) = 0 ∧
    (∑ i : Fin 5, hyper5bar i ^ 3) = 30 ∧
    (∑ j : Fin 10, hyper10 j ^ 3) = -30 ∧
    (∑ i : Fin 5, hyper5bar i ^ 3) + (∑ j : Fin 10, hyper10 j ^ 3) = 0 ∧
    (∑ i : Fin 5, hyper5bar i) + (∑ j : Fin 10, hyper10 j) = 0 := by
  decide

private theorem su5_witten_cancellation_all_q (Q : ℤ) :
    ((-1 : ℝ) ^ (3 * Q.natAbs)) * ((-1 : ℝ) ^ Q.natAbs) = 1 := by
  rw [← pow_add]
  have h4 : 3 * Q.natAbs + Q.natAbs = 2 * (2 * Q.natAbs) := by omega
  rw [h4, pow_mul]
  norm_num

/-- Exact finite direct-sum chiral-projector Berry curvature additivity over any `Finset ι`
    of mutually orthogonal projector families `P a` (`a ∈ s`), proved by induction using
    `thm_csrm_orthogonal_projector_additivity_and_polar_coisometry_trivialization`. -/
private theorem finset_direct_sum_berry_additivity {N : ℕ} {ι : Type} [DecidableEq ι]
    (s : Finset ι)
    (P d1P d2P : ι → Matrix (Fin N) (Fin N) ℂ)
    (hOrth : ∀ a ∈ s, ∀ b ∈ s, P a * P b = if a = b then P a else 0)
    (hd1 : ∀ a ∈ s, ∀ b ∈ s, d1P a * P b + P a * d1P b = if a = b then d1P a else 0)
    (hd2 : ∀ a ∈ s, ∀ b ∈ s, d2P a * P b + P a * d2P b = if a = b then d2P a else 0) :
    ((∑ a ∈ s, P a) * (∑ a ∈ s, P a) = ∑ a ∈ s, P a) ∧
    ((∑ a ∈ s, d1P a) = (∑ a ∈ s, P a) * (∑ a ∈ s, d1P a) + (∑ a ∈ s, d1P a) * (∑ a ∈ s, P a)) ∧
    ((∑ a ∈ s, d2P a) = (∑ a ∈ s, P a) * (∑ a ∈ s, d2P a) + (∑ a ∈ s, d2P a) * (∑ a ∈ s, P a)) ∧
    (Complex.I * Matrix.trace ((∑ a ∈ s, P a) *
      ((∑ a ∈ s, d1P a) * (∑ a ∈ s, d2P a) -
       (∑ a ∈ s, d2P a) * (∑ a ∈ s, d1P a))) =
    ∑ a ∈ s, Complex.I * Matrix.trace (P a * (d1P a * d2P a - d2P a * d1P a))) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    have hSubO : ∀ a ∈ s, ∀ b ∈ s, P a * P b = if a = b then P a else 0 :=
      fun a ha b hb => hOrth a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have hSub1 : ∀ a ∈ s, ∀ b ∈ s, d1P a * P b + P a * d1P b = if a = b then d1P a else 0 :=
      fun a ha b hb => hd1 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have hSub2 : ∀ a ∈ s, ∀ b ∈ s, d2P a * P b + P a * d2P b = if a = b then d2P a else 0 :=
      fun a ha b hb => hd2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    obtain ⟨hSsq, hSd1, hSd2, hSberry⟩ := ih hSubO hSub1 hSub2
    set PS := ∑ a ∈ s, P a
    set d1PS := ∑ a ∈ s, d1P a
    set d2PS := ∑ a ∈ s, d2P a
    have hxMem : x ∈ insert x s := Finset.mem_insert_self x s
    have hPxSq : P x * P x = P x := by
      have h := hOrth x hxMem x hxMem; simpa using h
    have hPxPS : P x * PS = 0 := by
      simp only [PS, Finset.mul_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : x ≠ b := fun h => hx (h ▸ hb)
      have h := hOrth x hxMem b (Finset.mem_insert_of_mem hb)
      simpa [hne] using h
    have hPSPx : PS * P x = 0 := by
      simp only [PS, Finset.sum_mul]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a ≠ x := fun h => hx (h ▸ ha)
      have h := hOrth a (Finset.mem_insert_of_mem ha) x hxMem
      simpa [hne] using h
    have hd1x : d1P x = P x * d1P x + d1P x * P x := by
      have h := hd1 x hxMem x hxMem
      simp only [↓reduceIte] at h
      rw [add_comm] at h
      exact h.symm
    have hd2x : d2P x = P x * d2P x + d2P x * P x := by
      have h := hd2 x hxMem x hxMem
      simp only [↓reduceIte] at h
      rw [add_comm] at h
      exact h.symm
    have hCross1a : d1P x * PS + P x * d1PS = 0 := by
      simp only [PS, d1PS, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : x ≠ b := fun h => hx (h ▸ hb)
      have h := hd1 x hxMem b (Finset.mem_insert_of_mem hb)
      simpa [hne] using h
    have hCross2a : d2P x * PS + P x * d2PS = 0 := by
      simp only [PS, d2PS, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : x ≠ b := fun h => hx (h ▸ hb)
      have h := hd2 x hxMem b (Finset.mem_insert_of_mem hb)
      simpa [hne] using h
    have hCross1b : d1PS * P x + PS * d1P x = 0 := by
      simp only [PS, d1PS, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a ≠ x := fun h => hx (h ▸ ha)
      have h := hd1 a (Finset.mem_insert_of_mem ha) x hxMem
      simpa [hne] using h
    have hCross2b : d2PS * P x + PS * d2P x = 0 := by
      simp only [PS, d2PS, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a ≠ x := fun h => hx (h ▸ ha)
      have h := hd2 a (Finset.mem_insert_of_mem ha) x hxMem
      simpa [hne] using h
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (P x + PS) * (P x + PS)
          = P x * P x + P x * PS + PS * P x + PS * PS := by noncomm_ring
        _ = P x + 0 + 0 + PS := by rw [hPxSq, hPxPS, hPSPx, hSsq]
        _ = P x + PS := by simp
    · calc d1P x + d1PS
          = (P x * d1P x + d1P x * P x) + (PS * d1PS + d1PS * PS) := by rw [← hd1x, ← hSd1]
        _ = (P x + PS) * (d1P x + d1PS) + (d1P x + d1PS) * (P x + PS) -
            (d1P x * PS + P x * d1PS) - (d1PS * P x + PS * d1P x) := by noncomm_ring
        _ = (P x + PS) * (d1P x + d1PS) + (d1P x + d1PS) * (P x + PS) := by
              rw [hCross1a, hCross1b, sub_zero, sub_zero]
    · calc d2P x + d2PS
          = (P x * d2P x + d2P x * P x) + (PS * d2PS + d2PS * PS) := by rw [← hd2x, ← hSd2]
        _ = (P x + PS) * (d2P x + d2PS) + (d2P x + d2PS) * (P x + PS) -
            (d2P x * PS + P x * d2PS) - (d2PS * P x + PS * d2P x) := by noncomm_ring
        _ = (P x + PS) * (d2P x + d2PS) + (d2P x + d2PS) * (P x + PS) := by
              rw [hCross2a, hCross2b, sub_zero, sub_zero]
    · have hAdd := thm_csrm_orthogonal_projector_additivity_and_polar_coisometry_trivialization.1
        (P x) PS (d1P x) (d2P x) d1PS d2PS
        hPxSq hSsq hPxPS hPSPx hd1x hd2x hSd1 hSd2 hCross1a hCross2a hCross1b hCross2b
      rw [hAdd, hSberry]

/-- **Headline Theorem 5**: Exact `SU(5)` `10 ⊕ 5̄` instanton zero-mode Dynkin-index matching
    (`2 T(5̄) = 1`, `2 T(10) = 3`, total `4` Weyl doublets), exact all-`Q` Witten global anomaly
    cancellation `(-1)^(3|Q|) (-1)^|Q| = +1`, exact mixed `SU(2)^2 U(1)_Y`, cubic `U(1)_Y^3`,
    and linear `grav^2 U(1)_Y` anomaly cancellation, paired with exact arbitrary finite direct-sum
    chiral-projector Berry curvature additivity `Ω(∑_a P_a) = ∑_a Ω(P_a)`. -/
theorem thm_sfsi_su5_instanton_zero_mode_matching_and_direct_sum_berry_additivity :
    ((∑ i : Fin 5, su2Dub5bar i) = 2 ∧
     (∑ j : Fin 10, su2Dub10 j) = 6 ∧
     (∑ i : Fin 5, su2Dub5bar i) + (∑ j : Fin 10, su2Dub10 j) = 8 ∧
     (∑ f : Fin 16, su2Weight f) = 8 ∧
     (∑ i : Fin 5, su2Dub5bar i * hyper5bar i) = 6 ∧
     (∑ j : Fin 10, su2Dub10 j * hyper10 j) = -6 ∧
     (∑ i : Fin 5, su2Dub5bar i * hyper5bar i) + (∑ j : Fin 10, su2Dub10 j * hyper10 j) = 0 ∧
     (∑ i : Fin 5, hyper5bar i ^ 3) = 30 ∧
     (∑ j : Fin 10, hyper10 j ^ 3) = -30 ∧
     (∑ i : Fin 5, hyper5bar i ^ 3) + (∑ j : Fin 10, hyper10 j ^ 3) = 0 ∧
     (∑ i : Fin 5, hyper5bar i) + (∑ j : Fin 10, hyper10 j) = 0) ∧
    (∀ Q : ℤ, ((-1 : ℝ) ^ (3 * Q.natAbs)) * ((-1 : ℝ) ^ Q.natAbs) = 1) ∧
    (∀ {N k : ℕ} (P d1P d2P : Fin k → Matrix (Fin N) (Fin N) ℂ),
      (∀ a b : Fin k, P a * P b = if a = b then P a else 0) →
      (∀ a b : Fin k, d1P a * P b + P a * d1P b = if a = b then d1P a else 0) →
      (∀ a b : Fin k, d2P a * P b + P a * d2P b = if a = b then d2P a else 0) →
      Complex.I * Matrix.trace ((∑ a : Fin k, P a) *
        ((∑ a : Fin k, d1P a) * (∑ a : Fin k, d2P a) -
         (∑ a : Fin k, d2P a) * (∑ a : Fin k, d1P a))) =
      ∑ a : Fin k, Complex.I * Matrix.trace (P a * (d1P a * d2P a - d2P a * d1P a))) := by
  obtain ⟨hD5, hD10, hDtot, hM5, hM10, hMtot, hC5, hC10, hCtot, hLtot⟩ :=
    su5_dynkin_and_anomaly_matching
  refine ⟨⟨hD5, hD10, hDtot, witten_su2_doublets, hM5, hM10, hMtot, hC5, hC10, hCtot, hLtot⟩,
    su5_witten_cancellation_all_q, ?_⟩
  intro N k P d1P d2P hO h1 h2
  have h := finset_direct_sum_berry_additivity (Finset.univ : Finset (Fin k)) P d1P d2P
    (fun a _ b _ => hO a b) (fun a _ b _ => h1 a b) (fun a _ b _ => h2 a b)
  exact h.2.2.2

/-! ## Section 6: Block-Diagonal Lüscher Holonomy Factorization & Finite-Spacing Defect Scaling Boundary -/

/-- Exact `D_4` rank-4 stencil isotropy ratio (`1:1` along axis vs diagonal) versus `ℤ^4` (`4:1`). -/
private theorem d4_vs_z4_quartic_anisotropy_witness :
    let pAxis : Fin 4 → ℝ := ![1, 0, 0, 0]
    let pDiag : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    (∑ μ : Fin 4, pAxis μ ^ 2) = 1 ∧
    (∑ μ : Fin 4, pDiag μ ^ 2) = 1 ∧
    (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * pAxis μ) ^ 4) =
      (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * pDiag μ) ^ 4) ∧
    (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * pAxis μ) ^ 4) = 2 ∧
    (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * pDiag μ) ^ 4) = 1 / 2 := by
  intro pAxis pDiag
  have hNA : (∑ μ : Fin 4, pAxis μ ^ 2) = 1 := by
    simp [Fin.sum_univ_four, pAxis]
  have hND : (∑ μ : Fin 4, pDiag μ ^ 2) = 1 := by
    simp [Fin.sum_univ_four, pDiag]; norm_num
  refine ⟨hNA, hND, ?_, ?_, ?_⟩
  · rw [d4_root24_isotropic_quartic, d4_root24_isotropic_quartic, hNA, hND]
  · rw [z4_neighbor_anisotropic_quartic]; simp [Fin.sum_univ_four, pAxis]
  · rw [z4_neighbor_anisotropic_quartic]; simp [Fin.sum_univ_four, pDiag]; norm_num

/-- **Headline Theorem 6**: Exact block-diagonal Lüscher overlap determinant factorization
    `det(A ⊕ B) = det(A) det(B)`, exact continuum anomaly elimination of the `O(a^0)` topological
    obstruction in `δΦ_{10 ⊕ 5̄}(a) = (c_2^(10) + c_2^(5̄)) a^2 + (c_4^(10) + c_4^(5̄)) a^4`,
    and exact `D_4` (`1:1`) versus `ℤ^4` (`4:1`) quartic rotational isotropy witness establishing
    the scope boundary separating rotational `O(a^2)` suppression from non-rotational cutoff terms. -/
theorem thm_sfsi_luscher_holonomy_block_factorization_and_defect_scaling_boundary :
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ),
      (Matrix.fromBlocks A (0 : Matrix (Fin m) (Fin n) ℂ)
        (0 : Matrix (Fin n) (Fin m) ℂ) B).det = A.det * B.det) ∧
    (∀ (Φ_cont c2_10 c2_5b c4_10 c4_5b a : ℝ),
      ((1 : ℝ) * Φ_cont + c2_10 * a ^ 2 + c4_10 * a ^ 4) +
      ((-1 : ℝ) * Φ_cont + c2_5b * a ^ 2 + c4_5b * a ^ 4) =
      (c2_10 + c2_5b) * a ^ 2 + (c4_10 + c4_5b) * a ^ 4) ∧
    (∀ (c2 c4 : ℝ),
      (∀ a : ℝ, a ≠ 0 → (c2 * a ^ 2 + c4 * a ^ 4) / a ^ 2 = c2 + c4 * a ^ 2) ∧
      (c2 = 0 → ∀ a : ℝ, c2 * a ^ 2 + c4 * a ^ 4 = c4 * a ^ 4)) ∧
    (let pAxis : Fin 4 → ℝ := ![1, 0, 0, 0]
     let pDiag : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
     (∑ μ : Fin 4, pAxis μ ^ 2) = 1 ∧
     (∑ μ : Fin 4, pDiag μ ^ 2) = 1 ∧
     (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * pAxis μ) ^ 4) =
       (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * pDiag μ) ^ 4) ∧
     (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * pAxis μ) ^ 4) = 2 ∧
     (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * pDiag μ) ^ 4) = 1 / 2) := by
  refine ⟨fun A B => Matrix.det_fromBlocks_zero₁₂ A 0 B,
    fun Φ_cont c2_10 c2_5b c4_10 c4_5b a => by ring,
    fun c2 c4 => ⟨fun a ha => ?_, fun h0 a => by rw [h0]; ring⟩,
    d4_vs_z4_quartic_anisotropy_witness⟩
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  calc (c2 * a ^ 2 + c4 * a ^ 4) / a ^ 2
      = ((c2 + c4 * a ^ 2) * a ^ 2) / a ^ 2 := by ring
    _ = c2 + c4 * a ^ 2 := mul_div_cancel_right₀ (c2 + c4 * a ^ 2) ha2

end D4SignFreeSpin7SMGAndInstantonMeasure
end Work
