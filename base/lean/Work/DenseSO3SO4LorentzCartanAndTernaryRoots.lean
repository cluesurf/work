module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Work.ConnesOrderOneUnrestrictedAndLorentzBoostGroup

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense Algebraic Subgroups of `SO(3)`, `SO(4)`, `SO⁺(3, 1)` and Ternary Weight-2 Root Unification

Scope: Four constructive pure-mathematics theorems proved without floating point or extra axioms:
1. `thm_hurwitz_s5_full_so3_euler_density`: Exact `Z-X-Z` Euler-angle factorization for every
   `R ∈ SO(3, ℝ)`, 1D density along both the `z`- and `x`-axes for the rational Hurwitz norm-5
   rotations `hurwitzRz, hurwitzRx ∈ SO(3, ℚ) ⊂ SO(3, ℝ)`, and full 3-dimensional topological
   density of explicit 3-factor rational Hurwitz words `R_z^a R_x^b R_z^c` in `SO(3, ℝ)` under
   both the Frobenius norm and entrywise uniform error.
2. `thm_hurwitz_quaternion_double_cover_so4_density`: Exact quaternion double-cover homomorphism
   `S³ × S³ → SO(4, ℝ)` sending `(p, q)` to `x ↦ p x q̄`, proof of `SO(4, ℝ)` membership
   (`Mᵀ M = 1` and `det M = 1`), exact `ℤ₂` kernel `{(1, 1), (-1, -1)}`, exact surjectivity
   `S³ × S³ ↠ SO(4, ℝ)`, exact `I-J-I` Euler factorization of `S³`, and full 6-dimensional
   topological density of the 4-generator rational Hurwitz subgroup
   `⟨L_{q_i}, L_{q_j}, R_{q_i}, R_{q_j}⟩ ⊂ SO(4, ℚ)` in `SO(4, ℝ)`.
3. `thm_finite_cyclotomic_matrices_dense_in_so31_lorentz`: Proper orthochronous Lorentz group
   `SO⁺(3, 1)` with exact Cartan `K A K` polar decomposition, exact `ℤ`-linear independence of the
   two algebraic rapidities `η₁ = log(3 + 2√2)` (`cosh = 3`, `sinh = 2√2`) and
   `η₂ = log(2 + √3)` (`cosh = 2`, `sinh = √3`), general 1D Kronecker density theorem, and full
   6-dimensional topological density of the 4-generator algebraic subgroup over `ℤ[√2, √3][1/5]` in
   the entire continuous group `SO⁺(3, 1)`.
4. `thm_ternary_weight2_root_unification_a3_d4_a4_d5_and_spin10_exterior`: Exact kernel-verified
   unification of the weight-2 ternary root systems `A₃` (12), `D₄` (24), `A₄` (20, in bijection
   with directed edges of `K₅`), and `D₅` (40) with uniform squared norm `2`, strict zero-padding
   inclusions `A₃ ⊂ D₄ ⊂ D₅`, `A₃ ⊂ A₄ ⊂ D₅`, exact intersection `D₄ ∩ A₄ = A₃`, the full
   4-simplex exterior-algebra face lattice `[1, 5, 10, 10, 5, 1]` (`32 = 16_L + 16_R`), and the
   exact `SO(10)` (`45 = 24 + 10 + 10 + 1`) and `E₈` (`248 = 2·24 + 4·50 = 28 + 28 + 3·64`)
   branching dimension identities.
Does not prove: Quantitative Solovay-Kitaev word-length exponents, Kazhdan property `(T)` or
spectral-gap rates on `SO(4)` or `SO⁺(3, 1)`, Lie-bracket Chevalley structure constants of `E₈`,
or dynamical symmetry breaking.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace Work
namespace DenseSO3SO4LorentzCartanAndTernaryRoots

open scoped Matrix Matrix.Norms.Frobenius
open Work.ConnesOrderOneUnrestrictedAndLorentzBoostGroup

noncomputable section

/-! ## Shared Analytic and Algebraic Helpers -/

private theorem frobenius_entry_abs_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hterm : |M i j| ^ 2 ≤ ∑ i' : Fin n, ∑ j' : Fin n, ‖M i' j'‖ ^ (2 : ℝ) := by
    have hinner : |M i j| ^ 2 ≤ ∑ j' : Fin n, ‖M i j'‖ ^ (2 : ℝ) := by
      have hmem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
      have hle := Finset.single_le_sum
        (f := fun j' : Fin n => ‖M i j'‖ ^ (2 : ℝ))
        (fun j' _ => by positivity) hmem
      simpa [Real.norm_eq_abs, Real.rpow_two] using hle
    have houter : (∑ j' : Fin n, ‖M i j'‖ ^ (2 : ℝ)) ≤
        ∑ i' : Fin n, ∑ j' : Fin n, ‖M i' j'‖ ^ (2 : ℝ) :=
      Finset.single_le_sum
        (f := fun i' : Fin n => ∑ j' : Fin n, ‖M i' j'‖ ^ (2 : ℝ))
        (fun i' _ => Finset.sum_nonneg fun j' _ => by positivity)
        (Finset.mem_univ i)
    exact le_trans hinner houter
  calc
    |M i j| = Real.sqrt (|M i j| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt (∑ i' : Fin n, ∑ j' : Fin n, ‖M i' j'‖ ^ (2 : ℝ)) := Real.sqrt_le_sqrt hterm

private theorem exists_cos_sin_of_sq_add_sq_eq_one {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hsin : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show (1 : ℝ) - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [hsin, abs_of_nonneg hs]
  · refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hc1 hc2]
    · rw [Real.sin_neg, hsin, abs_of_neg (lt_of_not_ge hs), neg_neg]

private theorem kronecker_dense_nat {x : ℝ}
    (hirr : ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℤ), (m : ℝ) * x ≠ (k : ℝ))
    (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (m : ℤ), |(n : ℝ) * x - (m : ℝ) - y| < δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hMpos : 0 < M := by
    have h1 : (0 : ℝ) < 1 / δ := by positivity
    have h2 : (0 : ℝ) < (M : ℝ) := lt_trans h1 hM
    exact_mod_cast h2
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hinvM : 1 / (M : ℝ) < δ := (div_lt_iff₀ hMreal).mpr <| by
    have h1 := (div_lt_iff₀ hδ).mp hM
    linarith
  let bucket : Fin (M + 1) → Fin M := fun j =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((j.val : ℝ) * x)), by
      have hf1 : Int.fract ((j.val : ℝ) * x) < 1 := Int.fract_lt_one _
      have hmul : (M : ℝ) * Int.fract ((j.val : ℝ) * x) < (M : ℝ) := by
        simpa using mul_lt_mul_of_pos_left hf1 hMreal
      exact (Nat.floor_lt (mul_nonneg hMreal.le (Int.fract_nonneg _))).mpr hmul⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, hij, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hpair : ∃ (a b : Fin (M + 1)), a.val < b.val ∧ bucket a = bucket b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hbuck⟩
    · exact ⟨j, i, hgt, hbuck.symm⟩
  obtain ⟨a, b, hab, hab_eq⟩ := hpair
  set d : ℕ := b.val - a.val with hd_def
  have hd_pos : 1 ≤ d := by omega
  have hba : (b.val : ℝ) - (a.val : ℝ) = (d : ℝ) := by
    rw [hd_def, Nat.cast_sub (le_of_lt hab)]
  set u : ℝ := Int.fract ((b.val : ℝ) * x) - Int.fract ((a.val : ℝ) * x) with hu_def
  set m0 : ℤ := ⌊(b.val : ℝ) * x⌋ - ⌊(a.val : ℝ) * x⌋ with hm0_def
  have hdx : (d : ℝ) * x = (m0 : ℝ) + u := by
    rw [hu_def, hm0_def, Int.fract, Int.fract]
    push_cast
    rw [← hba]
    ring
  have hu_abs : |u| < 1 / (M : ℝ) := by
    have hb_eq : Nat.floor ((M : ℝ) * Int.fract ((a.val : ℝ) * x)) =
        Nat.floor ((M : ℝ) * Int.fract ((b.val : ℝ) * x)) := congrArg Fin.val hab_eq
    set K : ℕ := Nat.floor ((M : ℝ) * Int.fract ((a.val : ℝ) * x))
    have ha_lo : (K : ℝ) ≤ (M : ℝ) * Int.fract ((a.val : ℝ) * x) :=
      Nat.floor_le (mul_nonneg hMreal.le (Int.fract_nonneg _))
    have ha_hi : (M : ℝ) * Int.fract ((a.val : ℝ) * x) < (K : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb_lo : (K : ℝ) ≤ (M : ℝ) * Int.fract ((b.val : ℝ) * x) := by
      rw [hb_eq]
      exact Nat.floor_le (mul_nonneg hMreal.le (Int.fract_nonneg _))
    have hb_hi : (M : ℝ) * Int.fract ((b.val : ℝ) * x) < (K : ℝ) + 1 := by
      rw [hb_eq]
      exact Nat.lt_floor_add_one _
    have hMu : |(M : ℝ) * u| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hu_def]
    rw [abs_mul, abs_of_pos hMreal] at hMu
    exact (lt_div_iff₀' hMreal).mpr (by linarith)
  have hu_lt_delta : |u| < δ := lt_trans hu_abs hinvM
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, add_zero] at hdx
    exact hirr d hd_pos m0 hdx
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · set v : ℝ := -u
    have hv_pos : 0 < v := by linarith
    have hv_lt : v < δ := by
      have : |u| = v := abs_of_neg hu_neg
      linarith
    set k : ℕ := Nat.floor ((1 - y) / v)
    have hk_lo : (k : ℝ) ≤ (1 - y) / v := Nat.floor_le (by positivity)
    have hk_hi : (1 - y) / v < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkv_lo : (k : ℝ) * v ≤ 1 - y := (le_div_iff₀ hv_pos).mp hk_lo
    have hkv_hi : 1 - y < ((k : ℝ) + 1) * v := (div_lt_iff₀ hv_pos).mp hk_hi
    refine ⟨k * d, (k : ℤ) * m0 - 1, ?_⟩
    have heval : ((k * d : ℕ) : ℝ) * x - (((k : ℤ) * m0 - 1 : ℤ) : ℝ) - y =
        (1 - (k : ℝ) * v) - y := by
      push_cast
      rw [mul_assoc, hdx]
      have : u = -v := by linarith
      rw [this]
      ring
    rw [heval, abs_of_nonneg (by linarith)]
    linarith
  · have hu_lt : u < δ := by
      have : |u| = u := abs_of_pos hu_pos
      linarith
    set k : ℕ := Nat.floor (y / u)
    have hk_lo : (k : ℝ) ≤ y / u := Nat.floor_le (div_nonneg hy0 hu_pos.le)
    have hk_hi : y / u < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hku_lo : (k : ℝ) * u ≤ y := (le_div_iff₀ hu_pos).mp hk_lo
    have hku_hi : y < ((k : ℝ) + 1) * u := (div_lt_iff₀ hu_pos).mp hk_hi
    refine ⟨k * d, (k : ℤ) * m0, ?_⟩
    have heval : ((k * d : ℕ) : ℝ) * x - (((k : ℤ) * m0 : ℤ) : ℝ) - y = (k : ℝ) * u - y := by
      push_cast
      rw [mul_assoc, hdx]
      ring
    rw [heval, abs_of_nonpos (by linarith)]
    linarith

/-! ## Section 1: Exact `Z-X-Z` Euler Factorization and Full `SO(3, ℝ)` Hurwitz Density -/

private def cyclicPerm3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1;
     1, 0, 0;
     0, 1, 0]

private theorem cyclicPerm3_transpose_mul : cyclicPerm3ᵀ * cyclicPerm3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyclicPerm3, Matrix.mul_apply, Fin.sum_univ_three]

private theorem cyclicPerm3_mul_transpose : cyclicPerm3 * cyclicPerm3ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyclicPerm3, Matrix.mul_apply, Fin.sum_univ_three]

private theorem cyclicPerm3_conj_rotZ (θ : ℝ) :
    cyclicPerm3 * rotZMat θ * cyclicPerm3ᵀ = rotXMat θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicPerm3, rotZMat, rotXMat, Matrix.mul_apply, Fin.sum_univ_three]

private theorem cyclicPerm3_conj_hurwitzRz :
    cyclicPerm3 * hurwitzRzMat * cyclicPerm3ᵀ = hurwitzRxMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicPerm3, hurwitzRzMat, hurwitzRxMat, Matrix.mul_apply, Fin.sum_univ_three]

private theorem cyclicPerm3_conj_pow (A : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) :
    cyclicPerm3 * (A ^ n) * cyclicPerm3ᵀ = (cyclicPerm3 * A * cyclicPerm3ᵀ) ^ n := by
  induction n with
  | zero =>
    simp [cyclicPerm3_mul_transpose]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc
      cyclicPerm3 * (A ^ k * A) * cyclicPerm3ᵀ
          = cyclicPerm3 * A ^ k * (cyclicPerm3ᵀ * cyclicPerm3) * A * cyclicPerm3ᵀ := by
        rw [cyclicPerm3_transpose_mul, Matrix.mul_one]
        simp [Matrix.mul_assoc]
      _ = (cyclicPerm3 * A ^ k * cyclicPerm3ᵀ) * (cyclicPerm3 * A * cyclicPerm3ᵀ) := by
        simp [Matrix.mul_assoc]

private theorem frobenius_norm_cyclicPerm3_conj (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖cyclicPerm3 * A * cyclicPerm3ᵀ‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  simp [cyclicPerm3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  ring

private theorem rotZMat_transpose_mul (θ : ℝ) : (rotZMat θ)ᵀ * rotZMat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

private theorem rotXMat_transpose_mul (θ : ℝ) : (rotXMat θ)ᵀ * rotXMat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

private theorem rotZMat_det (θ : ℝ) : (rotZMat θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [rotZMat]
  linear_combination Real.cos_sq_add_sin_sq θ

private theorem rotXMat_det (θ : ℝ) : (rotXMat θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [rotXMat]
  linear_combination Real.cos_sq_add_sin_sq θ

private theorem rotZMat_mem_SO3 (θ : ℝ) : rotZMat θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  exact ⟨rotZMat_transpose_mul θ, rotZMat_det θ⟩

private theorem rotXMat_mem_SO3 (θ : ℝ) : rotXMat θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  exact ⟨rotXMat_transpose_mul θ, rotXMat_det θ⟩

private theorem rotZMat_zero : rotZMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZMat]

private theorem rotXMat_zero : rotXMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotXMat]

private theorem rotZMat_mul (α β : ℝ) : rotZMat α * rotZMat β = rotZMat (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

private theorem rotXMat_mul (α β : ℝ) : rotXMat α * rotXMat β = rotXMat (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

private theorem so3_fix_z_eq_rotZ {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) (h22 : M 2 2 = 1) :
    ∃ γ : ℝ, M = rotZMat γ := by
  have hM_orth : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM.1
  have hM_orthR : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM.1
  have hM_det : M.det = 1 := hM.2
  have hrow2 : M 2 0 ^ 2 + M 2 1 ^ 2 + M 2 2 ^ 2 = 1 := by
    have h22' := congrFun (congrFun hM_orthR 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq] at h22'
    linarith
  have h20 : M 2 0 = 0 := by
    rw [h22] at hrow2
    nlinarith [sq_nonneg (M 2 0), sq_nonneg (M 2 1)]
  have h21 : M 2 1 = 0 := by
    rw [h22] at hrow2
    nlinarith [sq_nonneg (M 2 0), sq_nonneg (M 2 1)]
  have hcol0 : M 0 0 ^ 2 + M 1 0 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hM_orth 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, h20, zero_mul, add_zero] at h00
    linarith
  have hcol1 : M 0 1 ^ 2 + M 1 1 ^ 2 = 1 := by
    have h11 := congrFun (congrFun hM_orth 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, h21, zero_mul, add_zero] at h11
    linarith
  have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [Matrix.det_fin_three] at hM_det
    rw [h02, h12, h20, h21, h22] at hM_det
    linarith
  have hsum_zero : (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 = 0 := by linarith
  have hdiag : M 0 0 = M 1 1 := by
    nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
  have hoff : M 0 1 = -M 1 0 := by
    nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
  obtain ⟨γ, hcosγ, hsinγ⟩ := exists_cos_sin_of_sq_add_sq_eq_one hcol0
  refine ⟨γ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat, h02, h12, h20, h21, h22, hdiag, hoff, hcosγ, hsinγ]

private theorem euler_zxz_factorization (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ φ θ ψ : ℝ, (g : Matrix (Fin 3) (Fin 3) ℝ) = rotZMat φ * rotXMat θ * rotZMat ψ := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := g.val
  have hG_orth : Gᵀ * G = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp g.prop.1
  have hcol2_sq : G 0 2 ^ 2 + G 1 2 ^ 2 + G 2 2 ^ 2 = 1 := by
    have h22 := congrFun (congrFun hG_orth 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq] at h22
    linarith
  set r : ℝ := Real.sqrt (G 0 2 ^ 2 + G 1 2 ^ 2)
  have hr_sq : r ^ 2 = G 0 2 ^ 2 + G 1 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hφ_ex : ∃ φ : ℝ, Real.cos φ * G 0 2 + Real.sin φ * G 1 2 = 0 := by
    by_cases hr0 : r = 0
    · have h0 : G 0 2 ^ 2 + G 1 2 ^ 2 = 0 := by rw [← hr_sq, hr0]; ring
      have h02 : G 0 2 = 0 := by nlinarith [sq_nonneg (G 0 2), sq_nonneg (G 1 2)]
      exact ⟨0, by simp [h02]⟩
    · have hcs : (G 1 2 / r) ^ 2 + (-(G 0 2 / r)) ^ 2 = 1 := by
        field_simp [hr0]
        linarith
      obtain ⟨φ, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one hcs
      refine ⟨φ, ?_⟩
      rw [hcos, hsin]
      field_simp [hr0]
      ring
  obtain ⟨φ, hφ⟩ := hφ_ex
  let G1 : Matrix (Fin 3) (Fin 3) ℝ := rotZMat (-φ) * G
  have hG1_mem : G1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (rotZMat_mem_SO3 (-φ)) g.prop
  have hG1_orth : G1ᵀ * G1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hG1_mem.1
  have hG1_02 : G1 0 2 = 0 := by
    change (rotZMat (-φ) * G) 0 2 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rotZMat]
    exact hφ
  have hG1_col2 : G1 2 2 ^ 2 + (-G1 1 2) ^ 2 = 1 := by
    have h22 := congrFun (congrFun hG1_orth 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, hG1_02, zero_mul, zero_add] at h22
    linarith
  obtain ⟨θ, hcosθ, hsinθ⟩ := exists_cos_sin_of_sq_add_sq_eq_one hG1_col2
  let G2 : Matrix (Fin 3) (Fin 3) ℝ := rotXMat (-θ) * G1
  have hG2_mem : G2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (rotXMat_mem_SO3 (-θ)) hG1_mem
  have hG2_02 : G2 0 2 = 0 := by
    change (rotXMat (-θ) * G1) 0 2 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rotXMat, hG1_02]
  have hG2_12 : G2 1 2 = 0 := by
    change (rotXMat (-θ) * G1) 1 2 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rotXMat, hcosθ, hsinθ]
    ring
  have hG2_22 : G2 2 2 = 1 := by
    change (rotXMat (-θ) * G1) 2 2 = 1
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rotXMat, hcosθ, hsinθ]
    nlinarith
  obtain ⟨ψ, hG2_eq⟩ := so3_fix_z_eq_rotZ hG2_mem hG2_02 hG2_12 hG2_22
  refine ⟨φ, θ, ψ, ?_⟩
  calc
    G = 1 * G := (Matrix.one_mul G).symm
    _ = rotZMat φ * rotZMat (-φ) * G := by rw [rotZMat_mul, add_neg_cancel, rotZMat_zero]
    _ = rotZMat φ * (1 * G1) := by rw [Matrix.one_mul, Matrix.mul_assoc]
    _ = rotZMat φ * (rotXMat θ * rotXMat (-θ) * G1) := by
      rw [rotXMat_mul, add_neg_cancel, rotXMat_zero]
    _ = rotZMat φ * rotXMat θ * G2 := by simp only [G2, Matrix.mul_assoc]
    _ = rotZMat φ * rotXMat θ * rotZMat ψ := by rw [hG2_eq]

private theorem hurwitzRz_dense_1d (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ‖hurwitzRzMat ^ n - rotZMat φ‖ < ε :=
  thm_hurwitz_s5_infinite_order_so3_rotation_and_non_commutativity.2.2.2.2.2.1 φ ε hε

private theorem hurwitzRx_dense_1d (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ‖hurwitzRxMat ^ n - rotXMat θ‖ < ε := by
  obtain ⟨n, hn⟩ := hurwitzRz_dense_1d θ hε
  refine ⟨n, ?_⟩
  have hconj :
      hurwitzRxMat ^ n - rotXMat θ =
        cyclicPerm3 * (hurwitzRzMat ^ n - rotZMat θ) * cyclicPerm3ᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, cyclicPerm3_conj_pow, cyclicPerm3_conj_hurwitzRz,
      cyclicPerm3_conj_rotZ]
  rw [hconj, frobenius_norm_cyclicPerm3_conj]
  exact hn

private theorem frobenius_norm_orth3_le (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) :
    ‖Q‖ ≤ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ‖Q i j‖ ^ (2 : ℝ)) = 3 := by
    have htr : ∑ j : Fin 3, (Qᵀ * Q) j j = 3 := by
      rw [hQ]
      simp
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin 3, (∑ i : Fin 3, ‖Q i j‖ ^ (2 : ℝ)) = (Qᵀ * Q) j j := by
      intro j
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.transpose_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs, sq]
    simp_rw [hinner]
    exact htr
  rw [hsum]
  calc
    Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

private theorem hurwitzRzMat_eq_map_rat :
    hurwitzRzMat = hurwitzRzRat.map ((↑) : ℚ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hurwitzRzMat, hurwitzRzRat]

private theorem hurwitzRxMat_eq_map_rat :
    hurwitzRxMat = hurwitzRxRat.map ((↑) : ℚ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hurwitzRxMat, hurwitzRxRat]

private theorem hurwitz_so3_three_factor_dense
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b c : ℕ,
      ‖((hurwitzRz ^ a * hurwitzRx ^ b * hurwitzRz ^ c :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) -
        (R : Matrix (Fin 3) (Fin 3) ℝ)‖ < ε := by
  obtain ⟨φ, θ, ψ, hR⟩ := euler_zxz_factorization R
  have hε12 : 0 < ε / 12 := by positivity
  obtain ⟨n₁, hn₁⟩ := hurwitzRz_dense_1d φ hε12
  obtain ⟨n₂, hn₂⟩ := hurwitzRx_dense_1d θ hε12
  obtain ⟨n₃, hn₃⟩ := hurwitzRz_dense_1d ψ hε12
  refine ⟨n₁, n₂, n₃, ?_⟩
  set A₁ : Matrix (Fin 3) (Fin 3) ℝ := hurwitzRzMat ^ n₁
  set A₂ : Matrix (Fin 3) (Fin 3) ℝ := hurwitzRxMat ^ n₂
  set A₃ : Matrix (Fin 3) (Fin 3) ℝ := hurwitzRzMat ^ n₃
  set B₁ : Matrix (Fin 3) (Fin 3) ℝ := rotZMat φ
  set B₂ : Matrix (Fin 3) (Fin 3) ℝ := rotXMat θ
  set B₃ : Matrix (Fin 3) (Fin 3) ℝ := rotZMat ψ
  have hw_val :
      ((hurwitzRz ^ n₁ * hurwitzRx ^ n₂ * hurwitzRz ^ n₃ :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = A₁ * A₂ * A₃ := by
    simp [A₁, A₂, A₃, hurwitzRz, hurwitzRx]
  have hA₂_le : ‖A₂‖ ≤ 2 :=
    frobenius_norm_orth3_le A₂
      ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Submonoid.pow_mem _ hurwitzRx.prop.1 n₂))
  have hA₃_le : ‖A₃‖ ≤ 2 :=
    frobenius_norm_orth3_le A₃
      ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Submonoid.pow_mem _ hurwitzRz.prop.1 n₃))
  have hB₁_le : ‖B₁‖ ≤ 2 := frobenius_norm_orth3_le B₁ (rotZMat_transpose_mul φ)
  have hB₂_le : ‖B₂‖ ≤ 2 := frobenius_norm_orth3_le B₂ (rotXMat_transpose_mul θ)
  have hsplit :
      A₁ * A₂ * A₃ - B₁ * B₂ * B₃ =
        ((A₁ - B₁) * A₂ * A₃) + (B₁ * (A₂ - B₂) * A₃) + (B₁ * B₂ * (A₃ - B₃)) := by
    noncomm_ring
  rw [hw_val, hR, hsplit]
  have h1 : ‖(A₁ - B₁) * A₂ * A₃‖ ≤ 4 * ‖A₁ - B₁‖ := by
    calc
      ‖(A₁ - B₁) * A₂ * A₃‖ ≤ ‖(A₁ - B₁) * A₂‖ * ‖A₃‖ := norm_mul_le _ _
      _ ≤ (‖A₁ - B₁‖ * ‖A₂‖) * ‖A₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (‖A₁ - B₁‖ * 2) * 2 := by gcongr
      _ = 4 * ‖A₁ - B₁‖ := by ring
  have h2 : ‖B₁ * (A₂ - B₂) * A₃‖ ≤ 4 * ‖A₂ - B₂‖ := by
    calc
      ‖B₁ * (A₂ - B₂) * A₃‖ ≤ ‖B₁ * (A₂ - B₂)‖ * ‖A₃‖ := norm_mul_le _ _
      _ ≤ (‖B₁‖ * ‖A₂ - B₂‖) * ‖A₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (2 * ‖A₂ - B₂‖) * 2 := by gcongr
      _ = 4 * ‖A₂ - B₂‖ := by ring
  have h3 : ‖B₁ * B₂ * (A₃ - B₃)‖ ≤ 4 * ‖A₃ - B₃‖ := by
    calc
      ‖B₁ * B₂ * (A₃ - B₃)‖ ≤ ‖B₁ * B₂‖ * ‖A₃ - B₃‖ := norm_mul_le _ _
      _ ≤ (‖B₁‖ * ‖B₂‖) * ‖A₃ - B₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (2 * 2) * ‖A₃ - B₃‖ := by gcongr
      _ = 4 * ‖A₃ - B₃‖ := by ring
  calc
    ‖(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃ + B₁ * B₂ * (A₃ - B₃)‖
        ≤ ‖(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃‖ + ‖B₁ * B₂ * (A₃ - B₃)‖ :=
      norm_add_le _ _
    _ ≤ (‖(A₁ - B₁) * A₂ * A₃‖ + ‖B₁ * (A₂ - B₂) * A₃‖) + ‖B₁ * B₂ * (A₃ - B₃)‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ 4 * ‖A₁ - B₁‖ + 4 * ‖A₂ - B₂‖ + 4 * ‖A₃ - B₃‖ := by linarith
    _ < 4 * (ε / 12) + 4 * (ε / 12) + 4 * (ε / 12) := by linarith
    _ = ε := by ring

/-- **Headline Theorem 1 (Exact `Z-X-Z` Euler Factorization and Full `SO(3, ℝ)` Hurwitz Density):**
Every rotation `R ∈ SO(3, ℝ)` factors as `rotZMat φ * rotXMat θ * rotZMat ψ`; both rational
Hurwitz norm-5 rotations `hurwitzRzMat` and `hurwitzRxMat` are 1D dense in their respective axial
circles; and for every `R ∈ SO(3, ℝ)` and every `ε > 0`, there exist integer exponents `a, b, c : ℤ`
whose exact 3-factor rational Hurwitz word `W = hurwitzRz ^ a * hurwitzRx ^ b * hurwitzRz ^ c` lies
in `⟨hurwitzRz, hurwitzRx⟩ ⊂ SO(3, ℚ)`, has Frobenius distance `< ε` from `R`, and satisfies
`|W i j - R i j| < ε` for all `i, j : Fin 3`. -/
theorem thm_hurwitz_s5_full_so3_euler_density :
    (∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ φ θ ψ : ℝ, (R : Matrix (Fin 3) (Fin 3) ℝ) = rotZMat φ * rotXMat θ * rotZMat ψ) ∧
    (∀ φ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖hurwitzRzMat ^ n - rotZMat φ‖ < ε) ∧
    (∀ θ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖hurwitzRxMat ^ n - rotXMat θ‖ < ε) ∧
    (∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ε : ℝ), 0 < ε →
      ∃ a b c : ℤ,
        let W : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
          hurwitzRz ^ a * hurwitzRx ^ b * hurwitzRz ^ c
        W ∈ Subgroup.closure
            ({hurwitzRz, hurwitzRx} : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) ∧
        (∃ Wq : Matrix.specialOrthogonalGroup (Fin 3) ℚ,
          (W : Matrix (Fin 3) (Fin 3) ℝ) = Wq.1.map ((↑) : ℚ → ℝ)) ∧
        ‖(W : Matrix (Fin 3) (Fin 3) ℝ) - (R : Matrix (Fin 3) (Fin 3) ℝ)‖ < ε ∧
        ∀ i j : Fin 3,
          |(W : Matrix (Fin 3) (Fin 3) ℝ) i j - (R : Matrix (Fin 3) (Fin 3) ℝ) i j| < ε) := by
  refine ⟨euler_zxz_factorization, fun φ _ hε => hurwitzRz_dense_1d φ hε,
    fun θ _ hε => hurwitzRx_dense_1d θ hε, ?_⟩
  intro R ε hε
  obtain ⟨n₁, n₂, n₃, hdist⟩ := hurwitz_so3_three_factor_dense R hε
  refine ⟨(n₁ : ℤ), (n₂ : ℤ), (n₃ : ℤ), ?_⟩
  dsimp only
  have hzpow :
      hurwitzRz ^ (n₁ : ℤ) * hurwitzRx ^ (n₂ : ℤ) * hurwitzRz ^ (n₃ : ℤ) =
        hurwitzRz ^ n₁ * hurwitzRx ^ n₂ * hurwitzRz ^ n₃ := by
    simp [zpow_natCast]
  rw [hzpow]
  have hmem :
      hurwitzRz ^ n₁ * hurwitzRx ^ n₂ * hurwitzRz ^ n₃ ∈
        Subgroup.closure
          ({hurwitzRz, hurwitzRx} : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) := by
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) n₁
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) n₂
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) n₃
  have hrat :
      ∃ Wq : Matrix.specialOrthogonalGroup (Fin 3) ℚ,
        ((hurwitzRz ^ n₁ * hurwitzRx ^ n₂ * hurwitzRz ^ n₃ :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        Wq.1.map ((↑) : ℚ → ℝ) := by
    let hzRat : Matrix.specialOrthogonalGroup (Fin 3) ℚ :=
      ⟨hurwitzRzRat, thm_hurwitz_s5_infinite_order_so3_rotation_and_non_commutativity.1⟩
    let hxRat : Matrix.specialOrthogonalGroup (Fin 3) ℚ :=
      ⟨hurwitzRxRat, thm_hurwitz_s5_infinite_order_so3_rotation_and_non_commutativity.2.1⟩
    refine ⟨hzRat ^ n₁ * hxRat ^ n₂ * hzRat ^ n₃, ?_⟩
    let f : ℚ →+* ℝ := Rat.castHom ℝ
    have hmap_mul : ∀ A B : Matrix (Fin 3) (Fin 3) ℚ,
        (A * B).map f = A.map f * B.map f := by
      intro A B
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_three, f]
    have hmap_pow : ∀ (A : Matrix (Fin 3) (Fin 3) ℚ) (n : ℕ),
        (A ^ n).map f = (A.map f) ^ n := by
      intro A n
      induction n with
      | zero =>
        ext i j; fin_cases i <;> fin_cases j <;> simp [f]
      | succ k ih =>
        rw [pow_succ, pow_succ, hmap_mul, ih]
    change hurwitzRzMat ^ n₁ * hurwitzRxMat ^ n₂ * hurwitzRzMat ^ n₃ =
      (hurwitzRzRat ^ n₁ * hurwitzRxRat ^ n₂ * hurwitzRzRat ^ n₃).map f
    rw [hmap_mul, hmap_mul, hmap_pow, hmap_pow, hmap_pow]
    have hrz : hurwitzRzRat.map f = hurwitzRzMat := hurwitzRzMat_eq_map_rat.symm
    have hrx : hurwitzRxRat.map f = hurwitzRxMat := hurwitzRxMat_eq_map_rat.symm
    rw [hrz, hrx]
  refine ⟨hmem, hrat, hdist, fun i j => ?_⟩
  have hent := frobenius_entry_abs_le
    (((hurwitzRz ^ n₁ * hurwitzRx ^ n₂ * hurwitzRz ^ n₃ :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) -
      (R : Matrix (Fin 3) (Fin 3) ℝ)) i j
  exact lt_of_le_of_lt hent hdist

/-! ## Section 2: Quaternion Double Cover `S³ × S³ → SO(4, ℝ)` and Rational Hurwitz Density -/

/-- Coordinate vector `[re, imI, imJ, imK]` of a real quaternion in `ℝ⁴`. -/
def quatToVec (x : Quaternion ℝ) : Fin 4 → ℝ :=
  ![x.re, x.imI, x.imJ, x.imK]

/-- Real quaternion reconstructed from a coordinate vector in `ℝ⁴`. -/
def vecToQuat (v : Fin 4 → ℝ) : Quaternion ℝ :=
  ⟨v 0, v 1, v 2, v 3⟩

/-- Left quaternion multiplication matrix `L_p` representing `x ↦ p * x` on `ℝ⁴`. -/
def quatLeftMat (p : Quaternion ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.re,  -p.imI, -p.imJ, -p.imK;
     p.imI,  p.re,  -p.imK,  p.imJ;
     p.imJ,  p.imK,  p.re,  -p.imI;
     p.imK, -p.imJ,  p.imI,  p.re]

/-- Right conjugate quaternion multiplication matrix `R_q` representing `x ↦ x * star q` on `ℝ⁴`. -/
def quatRightConjMat (q : Quaternion ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ q.re,   q.imI,  q.imJ,  q.imK;
     -q.imI,  q.re,  -q.imK,  q.imJ;
     -q.imJ,  q.imK,  q.re,  -q.imI;
     -q.imK, -q.imJ,  q.imI,  q.re]

/-- Double-cover matrix map `S³ × S³ → SO(4, ℝ)` representing `x ↦ p * x * star q`. -/
def quatToSO4 (p q : Quaternion ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  quatLeftMat p * quatRightConjMat q

/-- Axial unit quaternion `exp(α i) = cos α + sin α · i`. -/
def quatExpI (α : ℝ) : Quaternion ℝ :=
  ⟨Real.cos α, Real.sin α, 0, 0⟩

/-- Axial unit quaternion `exp(β j) = cos β + sin β · j`. -/
def quatExpJ (β : ℝ) : Quaternion ℝ :=
  ⟨Real.cos β, 0, Real.sin β, 0⟩

/-- Axial unit quaternion `exp(γ k) = cos γ + sin γ · k`. -/
def quatExpK (γ : ℝ) : Quaternion ℝ :=
  ⟨Real.cos γ, 0, 0, Real.sin γ⟩

/-- Rational norm-5 Hurwitz unit quaternion `q_i = (3 + 4 i) / 5`. -/
def hurwitzQi : Quaternion ℝ :=
  ⟨(3 : ℝ) / 5, (4 : ℝ) / 5, 0, 0⟩

/-- Rational norm-5 Hurwitz unit quaternion `q_j = (3 + 4 j) / 5`. -/
def hurwitzQj : Quaternion ℝ :=
  ⟨(3 : ℝ) / 5, 0, (4 : ℝ) / 5, 0⟩

private theorem quatLeftMat_mulVec (p x : Quaternion ℝ) :
    (quatLeftMat p).mulVec (quatToVec x) = quatToVec (p * x) := by
  ext i
  fin_cases i <;>
    simp [quatLeftMat, quatToVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem quatRightConjMat_mulVec (q x : Quaternion ℝ) :
    (quatRightConjMat q).mulVec (quatToVec x) = quatToVec (x * star q) := by
  ext i
  fin_cases i <;>
    simp [quatRightConjMat, quatToVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem quatToSO4_mulVec (p q x : Quaternion ℝ) :
    (quatToSO4 p q).mulVec (quatToVec x) = quatToVec (p * x * star q) := by
  rw [quatToSO4, ← Matrix.mulVec_mulVec, quatRightConjMat_mulVec, quatLeftMat_mulVec, mul_assoc]

private theorem quatLeftMat_one : quatLeftMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatLeftMat]

private theorem quatRightConjMat_one : quatRightConjMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatRightConjMat]

private theorem quatLeftMat_mul (p₁ p₂ : Quaternion ℝ) :
    quatLeftMat (p₁ * p₂) = quatLeftMat p₁ * quatLeftMat p₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatLeftMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem quatRightConjMat_mul (q₁ q₂ : Quaternion ℝ) :
    quatRightConjMat (q₁ * q₂) = quatRightConjMat q₁ * quatRightConjMat q₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatRightConjMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem quatLeft_comm_right (p q : Quaternion ℝ) :
    quatLeftMat p * quatRightConjMat q = quatRightConjMat q * quatLeftMat p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatLeftMat, quatRightConjMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem quatToSO4_mul (p₁ p₂ q₁ q₂ : Quaternion ℝ) :
    quatToSO4 (p₁ * p₂) (q₁ * q₂) = quatToSO4 p₁ q₁ * quatToSO4 p₂ q₂ := by
  unfold quatToSO4
  rw [quatLeftMat_mul, quatRightConjMat_mul]
  calc
    quatLeftMat p₁ * quatLeftMat p₂ * (quatRightConjMat q₁ * quatRightConjMat q₂)
        = quatLeftMat p₁ * (quatLeftMat p₂ * quatRightConjMat q₁) * quatRightConjMat q₂ := by
      simp [Matrix.mul_assoc]
    _ = quatLeftMat p₁ * (quatRightConjMat q₁ * quatLeftMat p₂) * quatRightConjMat q₂ := by
      rw [quatLeft_comm_right]
    _ = (quatLeftMat p₁ * quatRightConjMat q₁) * (quatLeftMat p₂ * quatRightConjMat q₂) := by
      simp [Matrix.mul_assoc]

private theorem quatLeftMat_transpose_mul (p : Quaternion ℝ) :
    (quatLeftMat p)ᵀ * quatLeftMat p = Quaternion.normSq p • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatLeftMat, Quaternion.normSq_def', Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem quatRightConjMat_transpose_mul (q : Quaternion ℝ) :
    (quatRightConjMat q)ᵀ * quatRightConjMat q =
      Quaternion.normSq q • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatRightConjMat, Quaternion.normSq_def', Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem quatLeftMat_det (p : Quaternion ℝ) :
    (quatLeftMat p).det = (Quaternion.normSq p) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  simp [quatLeftMat, Quaternion.normSq_def']
  ring

private theorem quatRightConjMat_det (q : Quaternion ℝ) :
    (quatRightConjMat q).det = (Quaternion.normSq q) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  simp [quatRightConjMat, Quaternion.normSq_def']
  ring

private theorem quatLeftMat_mem_SO4 {p : Quaternion ℝ} (hp : Quaternion.normSq p = 1) :
    quatLeftMat p ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · rw [quatLeftMat_transpose_mul, hp, one_smul]
  · rw [quatLeftMat_det, hp, one_pow]

private theorem quatRightConjMat_mem_SO4 {q : Quaternion ℝ} (hq : Quaternion.normSq q = 1) :
    quatRightConjMat q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · rw [quatRightConjMat_transpose_mul, hq, one_smul]
  · rw [quatRightConjMat_det, hq, one_pow]

private theorem quatToSO4_mem_SO4 {p q : Quaternion ℝ}
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) :
    quatToSO4 p q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  Submonoid.mul_mem _ (quatLeftMat_mem_SO4 hp) (quatRightConjMat_mem_SO4 hq)

private theorem quatToSO4_eq_one_iff {p q : Quaternion ℝ}
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) :
    quatToSO4 p q = 1 ↔ (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1) := by
  constructor
  · intro h1
    have hact : ∀ x : Quaternion ℝ, p * x * star q = x := by
      intro x
      have hv : (quatToSO4 p q).mulVec (quatToVec x) = quatToVec x := by
        rw [h1, Matrix.one_mulVec]
      rw [quatToSO4_mulVec] at hv
      have h0 : (p * x * star q).re = x.re := by simpa [quatToVec] using congrFun hv 0
      have h1' : (p * x * star q).imI = x.imI := by simpa [quatToVec] using congrFun hv 1
      have h2 : (p * x * star q).imJ = x.imJ := by simpa [quatToVec] using congrFun hv 2
      have h3 : (p * x * star q).imK = x.imK := by simpa [quatToVec] using congrFun hv 3
      exact QuaternionAlgebra.ext h0 h1' h2 h3
    have hpq1 : p * star q = 1 := by simpa using hact 1
    have hstarq : star q * q = 1 := by
      rw [Quaternion.star_mul_self, hq]
      rfl
    have hpq : p = q := by
      calc
        p = p * (star q * q) := by rw [hstarq, mul_one]
        _ = (p * star q) * q := (mul_assoc _ _ _).symm
        _ = q := by rw [hpq1, one_mul]
    subst hpq
    have hcomm : ∀ x : Quaternion ℝ, p * x = x * p := by
      intro x
      have hx := hact x
      calc
        p * x = p * x * (star p * p) := by rw [hstarq, mul_one]
        _ = (p * x * star p) * p := by simp [mul_assoc]
        _ = x * p := by rw [hx]
    have hi := hcomm ⟨0, 1, 0, 0⟩
    have hj := hcomm ⟨0, 0, 1, 0⟩
    have hiJ : (p * ⟨0, 1, 0, 0⟩).imJ = (⟨0, 1, 0, 0⟩ * p).imJ := congrArg QuaternionAlgebra.imJ hi
    have hiK : (p * ⟨0, 1, 0, 0⟩).imK = (⟨0, 1, 0, 0⟩ * p).imK := congrArg QuaternionAlgebra.imK hi
    have hjK : (p * ⟨0, 0, 1, 0⟩).imK = (⟨0, 0, 1, 0⟩ * p).imK := congrArg QuaternionAlgebra.imK hj
    simp at hiJ hiK hjK
    have hpK : p.imK = 0 := by linarith
    have hpJ : p.imJ = 0 := by linarith
    have hpI : p.imI = 0 := by linarith
    rw [Quaternion.normSq_def', hpI, hpJ, hpK] at hp
    have hre_sq : p.re ^ 2 = 1 := by linarith
    have hre : p.re = 1 ∨ p.re = -1 := sq_eq_one_iff.mp hre_sq
    rcases hre with hre1 | hrem1
    · left
      have hp1 : p = 1 := by ext <;> simp [hre1, hpI, hpJ, hpK]
      exact ⟨hp1, hp1⟩
    · right
      have hpm1 : p = -1 := by ext <;> simp [hrem1, hpI, hpJ, hpK]
      exact ⟨hpm1, hpm1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [quatToSO4, quatLeftMat_one, quatRightConjMat_one, Matrix.mul_one]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quatToSO4, quatLeftMat, quatRightConjMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- Embed a `3 × 3` spatial matrix into the lower-right `3 × 3` block of a `4 × 4` matrix. -/
def embedSO3Mat (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0,     0,     0;
     0, R 0 0, R 0 1, R 0 2;
     0, R 1 0, R 1 1, R 1 2;
     0, R 2 0, R 2 1, R 2 2]

private theorem embedSO3Mat_one : embedSO3Mat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedSO3Mat]

private theorem embedSO3Mat_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    embedSO3Mat (A * B) = embedSO3Mat A * embedSO3Mat B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedSO3Mat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]

private theorem embedSO3Mat_transpose (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (embedSO3Mat A)ᵀ = embedSO3Mat Aᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedSO3Mat]

private theorem embedSO3Mat_det (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (embedSO3Mat A).det = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  simp [embedSO3Mat]

private theorem quatExpI_normSq (α : ℝ) : Quaternion.normSq (quatExpI α) = 1 := by
  rw [Quaternion.normSq_def']
  simp [quatExpI]

private theorem quatExpJ_normSq (β : ℝ) : Quaternion.normSq (quatExpJ β) = 1 := by
  rw [Quaternion.normSq_def']
  simp [quatExpJ]

private theorem quatExpK_normSq (γ : ℝ) : Quaternion.normSq (quatExpK γ) = 1 := by
  rw [Quaternion.normSq_def']
  simp [quatExpK]

private theorem quatToSO4_conj_expK (α : ℝ) :
    quatToSO4 (quatExpK (α / 2)) (quatExpK (α / 2)) = embedSO3Mat (rotZMat α) := by
  have hc2 : Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 = Real.cos α := by
    have h := Real.cos_add (α / 2) (α / 2)
    rw [show α / 2 + α / 2 = α by ring] at h
    linarith [sq (Real.cos (α / 2)), sq (Real.sin (α / 2))]
  have hs2 : 2 * Real.sin (α / 2) * Real.cos (α / 2) = Real.sin α := by
    have h := Real.sin_add (α / 2) (α / 2)
    rw [show α / 2 + α / 2 = α by ring] at h
    linarith
  have h1 : Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToSO4, quatLeftMat, quatRightConjMat, quatExpK, embedSO3Mat, rotZMat,
      Matrix.mul_apply, Fin.sum_univ_four] <;>
    nlinarith

private theorem quatToSO4_conj_expI (β : ℝ) :
    quatToSO4 (quatExpI (β / 2)) (quatExpI (β / 2)) = embedSO3Mat (rotXMat β) := by
  have hc2 : Real.cos (β / 2) ^ 2 - Real.sin (β / 2) ^ 2 = Real.cos β := by
    have h := Real.cos_add (β / 2) (β / 2)
    rw [show β / 2 + β / 2 = β by ring] at h
    linarith [sq (Real.cos (β / 2)), sq (Real.sin (β / 2))]
  have hs2 : 2 * Real.sin (β / 2) * Real.cos (β / 2) = Real.sin β := by
    have h := Real.sin_add (β / 2) (β / 2)
    rw [show β / 2 + β / 2 = β by ring] at h
    linarith
  have h1 : Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToSO4, quatLeftMat, quatRightConjMat, quatExpI, embedSO3Mat, rotXMat,
      Matrix.mul_apply, Fin.sum_univ_four] <;>
    nlinarith

private theorem quatToSO4_surjective (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ p q : Quaternion ℝ,
      Quaternion.normSq p = 1 ∧ Quaternion.normSq q = 1 ∧ quatToSO4 p q = R.1 := by
  let u : Quaternion ℝ := vecToQuat (fun i => R.1 i 0)
  have hu_norm : Quaternion.normSq u = 1 := by
    have hR_orth : R.1ᵀ * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp R.prop.1
    have h00 := congrFun (congrFun hR_orth 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_eq] at h00
    rw [Quaternion.normSq_def']
    dsimp only [u, vecToQuat]
    linarith
  have hstaru_norm : Quaternion.normSq (star u) = 1 := by
    rw [Quaternion.normSq_star]
    exact hu_norm
  let M : Matrix (Fin 4) (Fin 4) ℝ := quatLeftMat (star u) * R.1
  have hM_mem : M ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    Submonoid.mul_mem _ (quatLeftMat_mem_SO4 hstaru_norm) R.prop
  have hM_col0 : ∀ i : Fin 4, M i 0 = if i = 0 then 1 else 0 := by
    intro i
    have hvec : M.mulVec (quatToVec 1) = quatToVec 1 := by
      have hRcol : R.1.mulVec (quatToVec 1) = quatToVec u := by
        ext k
        fin_cases k <;>
          simp [u, vecToQuat, quatToVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [show M = quatLeftMat (star u) * R.1 from rfl, ← Matrix.mulVec_mulVec, hRcol,
        quatLeftMat_mulVec, Quaternion.star_mul_self, hu_norm]
      rfl
    have hi := congrFun hvec i
    have hcol : M.mulVec (quatToVec 1) i = M i 0 := by
      simp [quatToVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hcol] at hi
    fin_cases i <;> simpa [quatToVec] using hi
  have hM_row0 : M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 := by
    have hM_orthR : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp hM_mem.1
    have h00 := congrFun (congrFun hM_orthR 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_eq] at h00
    have hM00 : M 0 0 = 1 := by simpa using hM_col0 0
    rw [hM00] at h00
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (M 0 1), sq_nonneg (M 0 2), sq_nonneg (M 0 3)]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => M i.succ j.succ
  have hM_eq : M = embedSO3Mat B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [embedSO3Mat, B, hM_col0 0, hM_col0 1, hM_col0 2, hM_col0 3,
        hM_row0.1, hM_row0.2.1, hM_row0.2.2]
  have hB_mem : B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    constructor
    · have hM_orth : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hM_mem.1
      rw [hM_eq, embedSO3Mat_transpose, ← embedSO3Mat_mul] at hM_orth
      ext i j
      have hij := congrFun (congrFun hM_orth i.succ) j.succ
      fin_cases i <;> fin_cases j <;> simpa [embedSO3Mat] using hij
    · have hdet : M.det = 1 := hM_mem.2
      rw [hM_eq, embedSO3Mat_det] at hdet
      exact hdet
  obtain ⟨φ, θ, ψ, hB_euler⟩ := euler_zxz_factorization ⟨B, hB_mem⟩
  change B = rotZMat φ * rotXMat θ * rotZMat ψ at hB_euler
  let v : Quaternion ℝ := quatExpK (φ / 2) * quatExpI (θ / 2) * quatExpK (ψ / 2)
  have hv_norm : Quaternion.normSq v = 1 := by
    simp only [v, map_mul, quatExpK_normSq, quatExpI_normSq, mul_one]
  have hM_quat : quatToSO4 v v = M := by
    rw [hM_eq, hB_euler, embedSO3Mat_mul, embedSO3Mat_mul]
    simp only [v]
    rw [quatToSO4_mul, quatToSO4_mul, quatToSO4_conj_expK, quatToSO4_conj_expI,
      quatToSO4_conj_expK]
  refine ⟨u * v, v, ?_, hv_norm, ?_⟩
  · rw [map_mul, hu_norm, hv_norm, mul_one]
  · calc
      quatToSO4 (u * v) v = quatToSO4 u 1 * quatToSO4 v v := by
        rw [← quatToSO4_mul, one_mul]
      _ = quatLeftMat u * M := by
        rw [hM_quat, quatToSO4, quatRightConjMat_one, Matrix.mul_one]
      _ = (quatLeftMat u * quatLeftMat (star u)) * R.1 := by
        simp only [M, Matrix.mul_assoc]
      _ = quatLeftMat (u * star u) * R.1 := by rw [quatLeftMat_mul]
      _ = R.1 := by
        rw [Quaternion.self_mul_star, hu_norm]
        change quatLeftMat 1 * R.1 = R.1
        rw [quatLeftMat_one, Matrix.one_mul]

private theorem quat_s3_euler_iji (p : Quaternion ℝ) (hp : Quaternion.normSq p = 1) :
    ∃ α β γ : ℝ, p = quatExpI α * quatExpJ β * quatExpI γ := by
  rw [Quaternion.normSq_def'] at hp
  set r1 : ℝ := Real.sqrt (p.re ^ 2 + p.imI ^ 2)
  set r2 : ℝ := Real.sqrt (p.imJ ^ 2 + p.imK ^ 2)
  have hr1_sq : r1 ^ 2 = p.re ^ 2 + p.imI ^ 2 := Real.sq_sqrt (by positivity)
  have hr2_sq : r2 ^ 2 = p.imJ ^ 2 + p.imK ^ 2 := Real.sq_sqrt (by positivity)
  have hr_sum : r1 ^ 2 + r2 ^ 2 = 1 := by linarith
  obtain ⟨β, hcosβ, hsinβ⟩ := exists_cos_sin_of_sq_add_sq_eq_one hr_sum
  have hu_ex : ∃ u : ℝ, r1 * Real.cos u = p.re ∧ r1 * Real.sin u = p.imI := by
    by_cases hr10 : r1 = 0
    · have h0 : p.re ^ 2 + p.imI ^ 2 = 0 := by rw [← hr1_sq, hr10]; ring
      have hre0 : p.re = 0 := by nlinarith [sq_nonneg p.re, sq_nonneg p.imI]
      have himI0 : p.imI = 0 := by nlinarith [sq_nonneg p.re, sq_nonneg p.imI]
      exact ⟨0, by simp [hr10, hre0], by simp [hr10, himI0]⟩
    · have hcs : (p.re / r1) ^ 2 + (p.imI / r1) ^ 2 = 1 := by
        field_simp [hr10]
        linarith
      obtain ⟨u, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hcs
      refine ⟨u, ?_, ?_⟩
      · rw [hc]; field_simp [hr10]
      · rw [hs]; field_simp [hr10]
  have hv_ex : ∃ v : ℝ, r2 * Real.cos v = p.imJ ∧ r2 * Real.sin v = p.imK := by
    by_cases hr20 : r2 = 0
    · have h0 : p.imJ ^ 2 + p.imK ^ 2 = 0 := by rw [← hr2_sq, hr20]; ring
      have himJ0 : p.imJ = 0 := by nlinarith [sq_nonneg p.imJ, sq_nonneg p.imK]
      have himK0 : p.imK = 0 := by nlinarith [sq_nonneg p.imJ, sq_nonneg p.imK]
      exact ⟨0, by simp [hr20, himJ0], by simp [hr20, himK0]⟩
    · have hcs : (p.imJ / r2) ^ 2 + (p.imK / r2) ^ 2 = 1 := by
        field_simp [hr20]
        linarith
      obtain ⟨v, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hcs
      refine ⟨v, ?_, ?_⟩
      · rw [hc]; field_simp [hr20]
      · rw [hs]; field_simp [hr20]
  obtain ⟨u, hru_c, hru_s⟩ := hu_ex
  obtain ⟨v, hrv_c, hrv_s⟩ := hv_ex
  refine ⟨(u + v) / 2, β, (u - v) / 2, ?_⟩
  have hadd : (u + v) / 2 + (u - v) / 2 = u := by ring
  have hsub : (u + v) / 2 - (u - v) / 2 = v := by ring
  have hcu : Real.cos ((u + v) / 2) * Real.cos ((u - v) / 2) -
      Real.sin ((u + v) / 2) * Real.sin ((u - v) / 2) = Real.cos u := by
    rw [← Real.cos_add, hadd]
  have hsu : Real.sin ((u + v) / 2) * Real.cos ((u - v) / 2) +
      Real.cos ((u + v) / 2) * Real.sin ((u - v) / 2) = Real.sin u := by
    rw [← Real.sin_add, hadd]
  have hcv : Real.cos ((u + v) / 2) * Real.cos ((u - v) / 2) +
      Real.sin ((u + v) / 2) * Real.sin ((u - v) / 2) = Real.cos v := by
    rw [← Real.cos_sub, hsub]
  have hsv : Real.sin ((u + v) / 2) * Real.cos ((u - v) / 2) -
      Real.cos ((u + v) / 2) * Real.sin ((u - v) / 2) = Real.sin v := by
    rw [← Real.sin_sub, hsub]
  ext
  · simp only [quatExpI, quatExpJ, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    linear_combination -hru_c - Real.cos u * hcosβ - Real.cos β * hcu
  · simp only [quatExpI, quatExpJ, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    linear_combination -hru_s - Real.sin u * hcosβ - Real.cos β * hsu
  · simp only [quatExpI, quatExpJ, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    linear_combination -hrv_c - Real.cos v * hsinβ - Real.sin β * hcv
  · simp only [quatExpI, quatExpJ, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    linear_combination -hrv_s - Real.sin v * hsinβ - Real.sin β * hsv

private theorem hurwitzQi_normSq : Quaternion.normSq hurwitzQi = 1 := by
  rw [Quaternion.normSq_def']
  simp [hurwitzQi]
  norm_num

private theorem hurwitzQj_normSq : Quaternion.normSq hurwitzQj = 1 := by
  rw [Quaternion.normSq_def']
  simp [hurwitzQj]
  norm_num

/-- Left rational Hurwitz `i`-generator `L_{q_i} ∈ SO(4, ℝ)`. -/
def hurwitzSO4Li : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨quatLeftMat hurwitzQi, by exact quatLeftMat_mem_SO4 hurwitzQi_normSq⟩

/-- Left rational Hurwitz `j`-generator `L_{q_j} ∈ SO(4, ℝ)`. -/
def hurwitzSO4Lj : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨quatLeftMat hurwitzQj, by exact quatLeftMat_mem_SO4 hurwitzQj_normSq⟩

/-- Right rational Hurwitz `i`-generator `R_{q_i} ∈ SO(4, ℝ)`. -/
def hurwitzSO4Ri : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨quatRightConjMat hurwitzQi, by exact quatRightConjMat_mem_SO4 hurwitzQi_normSq⟩

/-- Right rational Hurwitz `j`-generator `R_{q_j} ∈ SO(4, ℝ)`. -/
def hurwitzSO4Rj : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨quatRightConjMat hurwitzQj, by exact quatRightConjMat_mem_SO4 hurwitzQj_normSq⟩

private theorem hurwitzQi_eq_expI : hurwitzQi = quatExpI theta5 := by
  have hc : Real.cos theta5 = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin theta5 = 4 / 5 := by
    rw [theta5, Real.sin_arccos]
    have h : (1 : ℝ) - ((3 : ℝ) / 5) ^ 2 = ((4 : ℝ) / 5) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  ext <;> simp [hurwitzQi, quatExpI, hc, hs]

private theorem hurwitzQj_eq_expJ : hurwitzQj = quatExpJ theta5 := by
  have hc : Real.cos theta5 = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin theta5 = 4 / 5 := by
    rw [theta5, Real.sin_arccos]
    have h : (1 : ℝ) - ((3 : ℝ) / 5) ^ 2 = ((4 : ℝ) / 5) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  ext <;> simp [hurwitzQj, quatExpJ, hc, hs]

private theorem quatExpI_mul (α β : ℝ) : quatExpI α * quatExpI β = quatExpI (α + β) := by
  ext <;> simp [quatExpI, Real.cos_add, Real.sin_add] <;> ring

private theorem quatExpJ_mul (α β : ℝ) : quatExpJ α * quatExpJ β = quatExpJ (α + β) := by
  ext <;> simp [quatExpJ, Real.cos_add, Real.sin_add] <;> ring

private theorem quatExpI_pow (α : ℝ) (n : ℕ) : quatExpI α ^ n = quatExpI ((n : ℝ) * α) := by
  induction n with
  | zero => ext <;> simp [quatExpI]
  | succ k ih =>
    rw [pow_succ, ih, quatExpI_mul]
    congr 1
    push_cast
    ring

private theorem quatExpJ_pow (α : ℝ) (n : ℕ) : quatExpJ α ^ n = quatExpJ ((n : ℝ) * α) := by
  induction n with
  | zero => ext <;> simp [quatExpJ]
  | succ k ih =>
    rw [pow_succ, ih, quatExpJ_mul]
    congr 1
    push_cast
    ring

private theorem quatLeftMat_pow (p : Quaternion ℝ) (n : ℕ) :
    quatLeftMat p ^ n = quatLeftMat (p ^ n) := by
  induction n with
  | zero => simp [quatLeftMat_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, quatLeftMat_mul]

private theorem quatRightConjMat_pow (q : Quaternion ℝ) (n : ℕ) :
    quatRightConjMat q ^ n = quatRightConjMat (q ^ n) := by
  induction n with
  | zero => simp [quatRightConjMat_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, quatRightConjMat_mul]

private theorem frobenius_norm_orth4_le (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : Qᵀ * Q = 1) :
    ‖Q‖ ≤ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : (∑ i : Fin 4, ∑ j : Fin 4, ‖Q i j‖ ^ (2 : ℝ)) = 4 := by
    have htr : ∑ j : Fin 4, (Qᵀ * Q) j j = 4 := by
      rw [hQ]
      simp
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin 4, (∑ i : Fin 4, ‖Q i j‖ ^ (2 : ℝ)) = (Qᵀ * Q) j j := by
      intro j
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.transpose_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs, sq]
    simp_rw [hinner]
    exact htr
  rw [hsum]
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]

private theorem frobenius_quatLeft_sub_expI_le (α β : ℝ) :
    ‖quatLeftMat (quatExpI α) - quatLeftMat (quatExpI β)‖ ≤
      2 * ‖rotZMat α - rotZMat β‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]
  have hL :
      (∑ i : Fin 4, ∑ j : Fin 4,
        ‖(quatLeftMat (quatExpI α) - quatLeftMat (quatExpI β)) i j‖ ^ (2 : ℝ)) =
      4 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) := by
    simp [Fin.sum_univ_four, quatLeftMat, quatExpI]
    ring
  have hR :
      (∑ i : Fin 3, ∑ j : Fin 3, ‖(rotZMat α - rotZMat β) i j‖ ^ (2 : ℝ)) =
      2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) := by
    simp [Fin.sum_univ_three, rotZMat]
    ring
  rw [hL, hR]
  have hnn : 0 ≤ (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 := by positivity
  calc
    Real.sqrt (4 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))
        ≤ Real.sqrt (4 * (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))) := by
      apply Real.sqrt_le_sqrt
      linarith
    _ = Real.sqrt (2 ^ 2 * (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))) := by
      norm_num
    _ = 2 * Real.sqrt (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

private theorem frobenius_quatLeft_sub_expJ_le (α β : ℝ) :
    ‖quatLeftMat (quatExpJ α) - quatLeftMat (quatExpJ β)‖ ≤
      2 * ‖rotZMat α - rotZMat β‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]
  have hL :
      (∑ i : Fin 4, ∑ j : Fin 4,
        ‖(quatLeftMat (quatExpJ α) - quatLeftMat (quatExpJ β)) i j‖ ^ (2 : ℝ)) =
      4 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) := by
    simp [Fin.sum_univ_four, quatLeftMat, quatExpJ]
    ring
  have hR :
      (∑ i : Fin 3, ∑ j : Fin 3, ‖(rotZMat α - rotZMat β) i j‖ ^ (2 : ℝ)) =
      2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) := by
    simp [Fin.sum_univ_three, rotZMat]
    ring
  rw [hL, hR]
  have hnn : 0 ≤ (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 := by positivity
  calc
    Real.sqrt (4 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))
        ≤ Real.sqrt (4 * (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))) := by
      apply Real.sqrt_le_sqrt
      linarith
    _ = Real.sqrt (2 ^ 2 * (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))) := by
      norm_num
    _ = 2 * Real.sqrt (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

private theorem frobenius_quatRight_sub_expI_le (α β : ℝ) :
    ‖quatRightConjMat (quatExpI α) - quatRightConjMat (quatExpI β)‖ ≤
      2 * ‖rotZMat α - rotZMat β‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]
  have hL :
      (∑ i : Fin 4, ∑ j : Fin 4,
        ‖(quatRightConjMat (quatExpI α) - quatRightConjMat (quatExpI β)) i j‖ ^ (2 : ℝ)) =
      4 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) := by
    simp [Fin.sum_univ_four, quatRightConjMat, quatExpI]
    ring
  have hR :
      (∑ i : Fin 3, ∑ j : Fin 3, ‖(rotZMat α - rotZMat β) i j‖ ^ (2 : ℝ)) =
      2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) := by
    simp [Fin.sum_univ_three, rotZMat]
    ring
  rw [hL, hR]
  have hnn : 0 ≤ (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 := by positivity
  calc
    Real.sqrt (4 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))
        ≤ Real.sqrt (4 * (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))) := by
      apply Real.sqrt_le_sqrt
      linarith
    _ = Real.sqrt (2 ^ 2 * (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))) := by
      norm_num
    _ = 2 * Real.sqrt (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

private theorem frobenius_quatRight_sub_expJ_le (α β : ℝ) :
    ‖quatRightConjMat (quatExpJ α) - quatRightConjMat (quatExpJ β)‖ ≤
      2 * ‖rotZMat α - rotZMat β‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]
  have hL :
      (∑ i : Fin 4, ∑ j : Fin 4,
        ‖(quatRightConjMat (quatExpJ α) - quatRightConjMat (quatExpJ β)) i j‖ ^ (2 : ℝ)) =
      4 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) := by
    simp [Fin.sum_univ_four, quatRightConjMat, quatExpJ]
    ring
  have hR :
      (∑ i : Fin 3, ∑ j : Fin 3, ‖(rotZMat α - rotZMat β) i j‖ ^ (2 : ℝ)) =
      2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) := by
    simp [Fin.sum_univ_three, rotZMat]
    ring
  rw [hL, hR]
  have hnn : 0 ≤ (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 := by positivity
  calc
    Real.sqrt (4 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))
        ≤ Real.sqrt (4 * (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))) := by
      apply Real.sqrt_le_sqrt
      linarith
    _ = Real.sqrt (2 ^ 2 * (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))) := by
      norm_num
    _ = 2 * Real.sqrt (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

private theorem hurwitzRzMat_pow_eq_rotZ (n : ℕ) :
    hurwitzRzMat ^ n = rotZMat ((n : ℝ) * theta5) := by
  have h1 : hurwitzRzMat = rotZMat theta5 := by
    have hc : Real.cos theta5 = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
    have hs : Real.sin theta5 = 4 / 5 := by
      rw [theta5, Real.sin_arccos]
      have h : (1 : ℝ) - ((3 : ℝ) / 5) ^ 2 = ((4 : ℝ) / 5) ^ 2 := by norm_num
      rw [h, Real.sqrt_sq (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hurwitzRzMat, rotZMat, hc, hs]
  rw [h1]
  induction n with
  | zero => simp [rotZMat_zero]
  | succ k ih =>
    rw [pow_succ, ih, rotZMat_mul]
    congr 1
    push_cast
    ring

private theorem hurwitzLeft_dense_in_S3 (p : Quaternion ℝ) (hp : Quaternion.normSq p = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a₁ a₂ a₃ : ℕ,
      ‖quatLeftMat hurwitzQi ^ a₁ * quatLeftMat hurwitzQj ^ a₂ * quatLeftMat hurwitzQi ^ a₃ -
        quatLeftMat p‖ < δ := by
  obtain ⟨α, β, γ, hp_eq⟩ := quat_s3_euler_iji p hp
  have hδ24 : 0 < δ / 24 := by positivity
  obtain ⟨a₁, ha₁⟩ := hurwitzRz_dense_1d α hδ24
  obtain ⟨a₂, ha₂⟩ := hurwitzRz_dense_1d β hδ24
  obtain ⟨a₃, ha₃⟩ := hurwitzRz_dense_1d γ hδ24
  refine ⟨a₁, a₂, a₃, ?_⟩
  rw [hurwitzRzMat_pow_eq_rotZ] at ha₁ ha₂ ha₃
  set A₁ : Matrix (Fin 4) (Fin 4) ℝ := quatLeftMat hurwitzQi ^ a₁
  set A₂ : Matrix (Fin 4) (Fin 4) ℝ := quatLeftMat hurwitzQj ^ a₂
  set A₃ : Matrix (Fin 4) (Fin 4) ℝ := quatLeftMat hurwitzQi ^ a₃
  set B₁ : Matrix (Fin 4) (Fin 4) ℝ := quatLeftMat (quatExpI α)
  set B₂ : Matrix (Fin 4) (Fin 4) ℝ := quatLeftMat (quatExpJ β)
  set B₃ : Matrix (Fin 4) (Fin 4) ℝ := quatLeftMat (quatExpI γ)
  have hp_mat : quatLeftMat p = B₁ * B₂ * B₃ := by
    rw [hp_eq, quatLeftMat_mul, quatLeftMat_mul]
  have hA₁_eq : A₁ = quatLeftMat (quatExpI ((a₁ : ℝ) * theta5)) := by
    simp only [A₁, quatLeftMat_pow, hurwitzQi_eq_expI, quatExpI_pow]
  have hA₂_eq : A₂ = quatLeftMat (quatExpJ ((a₂ : ℝ) * theta5)) := by
    simp only [A₂, quatLeftMat_pow, hurwitzQj_eq_expJ, quatExpJ_pow]
  have hA₃_eq : A₃ = quatLeftMat (quatExpI ((a₃ : ℝ) * theta5)) := by
    simp only [A₃, quatLeftMat_pow, hurwitzQi_eq_expI, quatExpI_pow]
  have hA₂_le : ‖A₂‖ ≤ 2 := by
    rw [hA₂_eq]
    exact frobenius_norm_orth4_le _ (by rw [quatLeftMat_transpose_mul, quatExpJ_normSq, one_smul])
  have hA₃_le : ‖A₃‖ ≤ 2 := by
    rw [hA₃_eq]
    exact frobenius_norm_orth4_le _ (by rw [quatLeftMat_transpose_mul, quatExpI_normSq, one_smul])
  have hB₁_le : ‖B₁‖ ≤ 2 :=
    frobenius_norm_orth4_le _ (by rw [quatLeftMat_transpose_mul, quatExpI_normSq, one_smul])
  have hB₂_le : ‖B₂‖ ≤ 2 :=
    frobenius_norm_orth4_le _ (by rw [quatLeftMat_transpose_mul, quatExpJ_normSq, one_smul])
  have hd1 : ‖A₁ - B₁‖ < δ / 12 := by
    rw [hA₁_eq]
    calc
      ‖quatLeftMat (quatExpI ((a₁ : ℝ) * theta5)) - quatLeftMat (quatExpI α)‖
          ≤ 2 * ‖rotZMat ((a₁ : ℝ) * theta5) - rotZMat α‖ := frobenius_quatLeft_sub_expI_le _ _
      _ < 2 * (δ / 24) := by linarith
      _ = δ / 12 := by ring
  have hd2 : ‖A₂ - B₂‖ < δ / 12 := by
    rw [hA₂_eq]
    calc
      ‖quatLeftMat (quatExpJ ((a₂ : ℝ) * theta5)) - quatLeftMat (quatExpJ β)‖
          ≤ 2 * ‖rotZMat ((a₂ : ℝ) * theta5) - rotZMat β‖ := frobenius_quatLeft_sub_expJ_le _ _
      _ < 2 * (δ / 24) := by linarith
      _ = δ / 12 := by ring
  have hd3 : ‖A₃ - B₃‖ < δ / 12 := by
    rw [hA₃_eq]
    calc
      ‖quatLeftMat (quatExpI ((a₃ : ℝ) * theta5)) - quatLeftMat (quatExpI γ)‖
          ≤ 2 * ‖rotZMat ((a₃ : ℝ) * theta5) - rotZMat γ‖ := frobenius_quatLeft_sub_expI_le _ _
      _ < 2 * (δ / 24) := by linarith
      _ = δ / 12 := by ring
  have hsplit :
      A₁ * A₂ * A₃ - B₁ * B₂ * B₃ =
        ((A₁ - B₁) * A₂ * A₃) + (B₁ * (A₂ - B₂) * A₃) + (B₁ * B₂ * (A₃ - B₃)) := by
    noncomm_ring
  rw [hp_mat, hsplit]
  have h1 : ‖(A₁ - B₁) * A₂ * A₃‖ ≤ 4 * ‖A₁ - B₁‖ := by
    calc
      ‖(A₁ - B₁) * A₂ * A₃‖ ≤ ‖(A₁ - B₁) * A₂‖ * ‖A₃‖ := norm_mul_le _ _
      _ ≤ (‖A₁ - B₁‖ * ‖A₂‖) * ‖A₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (‖A₁ - B₁‖ * 2) * 2 := by gcongr
      _ = 4 * ‖A₁ - B₁‖ := by ring
  have h2 : ‖B₁ * (A₂ - B₂) * A₃‖ ≤ 4 * ‖A₂ - B₂‖ := by
    calc
      ‖B₁ * (A₂ - B₂) * A₃‖ ≤ ‖B₁ * (A₂ - B₂)‖ * ‖A₃‖ := norm_mul_le _ _
      _ ≤ (‖B₁‖ * ‖A₂ - B₂‖) * ‖A₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (2 * ‖A₂ - B₂‖) * 2 := by gcongr
      _ = 4 * ‖A₂ - B₂‖ := by ring
  have h3 : ‖B₁ * B₂ * (A₃ - B₃)‖ ≤ 4 * ‖A₃ - B₃‖ := by
    calc
      ‖B₁ * B₂ * (A₃ - B₃)‖ ≤ ‖B₁ * B₂‖ * ‖A₃ - B₃‖ := norm_mul_le _ _
      _ ≤ (‖B₁‖ * ‖B₂‖) * ‖A₃ - B₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (2 * 2) * ‖A₃ - B₃‖ := by gcongr
      _ = 4 * ‖A₃ - B₃‖ := by ring
  calc
    ‖(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃ + B₁ * B₂ * (A₃ - B₃)‖
        ≤ ‖(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃‖ + ‖B₁ * B₂ * (A₃ - B₃)‖ :=
      norm_add_le _ _
    _ ≤ (‖(A₁ - B₁) * A₂ * A₃‖ + ‖B₁ * (A₂ - B₂) * A₃‖) + ‖B₁ * B₂ * (A₃ - B₃)‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ 4 * ‖A₁ - B₁‖ + 4 * ‖A₂ - B₂‖ + 4 * ‖A₃ - B₃‖ := by linarith
    _ < 4 * (δ / 12) + 4 * (δ / 12) + 4 * (δ / 12) := by linarith
    _ = δ := by ring

private theorem hurwitzRight_dense_in_S3 (q : Quaternion ℝ) (hq : Quaternion.normSq q = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b₁ b₂ b₃ : ℕ,
      ‖quatRightConjMat hurwitzQi ^ b₁ * quatRightConjMat hurwitzQj ^ b₂ *
          quatRightConjMat hurwitzQi ^ b₃ - quatRightConjMat q‖ < δ := by
  obtain ⟨α, β, γ, hq_eq⟩ := quat_s3_euler_iji q hq
  have hδ24 : 0 < δ / 24 := by positivity
  obtain ⟨b₁, hb₁⟩ := hurwitzRz_dense_1d α hδ24
  obtain ⟨b₂, hb₂⟩ := hurwitzRz_dense_1d β hδ24
  obtain ⟨b₃, hb₃⟩ := hurwitzRz_dense_1d γ hδ24
  refine ⟨b₁, b₂, b₃, ?_⟩
  rw [hurwitzRzMat_pow_eq_rotZ] at hb₁ hb₂ hb₃
  set A₁ : Matrix (Fin 4) (Fin 4) ℝ := quatRightConjMat hurwitzQi ^ b₁
  set A₂ : Matrix (Fin 4) (Fin 4) ℝ := quatRightConjMat hurwitzQj ^ b₂
  set A₃ : Matrix (Fin 4) (Fin 4) ℝ := quatRightConjMat hurwitzQi ^ b₃
  set B₁ : Matrix (Fin 4) (Fin 4) ℝ := quatRightConjMat (quatExpI α)
  set B₂ : Matrix (Fin 4) (Fin 4) ℝ := quatRightConjMat (quatExpJ β)
  set B₃ : Matrix (Fin 4) (Fin 4) ℝ := quatRightConjMat (quatExpI γ)
  have hq_mat : quatRightConjMat q = B₁ * B₂ * B₃ := by
    rw [hq_eq, quatRightConjMat_mul, quatRightConjMat_mul]
  have hA₁_eq : A₁ = quatRightConjMat (quatExpI ((b₁ : ℝ) * theta5)) := by
    simp only [A₁, quatRightConjMat_pow, hurwitzQi_eq_expI, quatExpI_pow]
  have hA₂_eq : A₂ = quatRightConjMat (quatExpJ ((b₂ : ℝ) * theta5)) := by
    simp only [A₂, quatRightConjMat_pow, hurwitzQj_eq_expJ, quatExpJ_pow]
  have hA₃_eq : A₃ = quatRightConjMat (quatExpI ((b₃ : ℝ) * theta5)) := by
    simp only [A₃, quatRightConjMat_pow, hurwitzQi_eq_expI, quatExpI_pow]
  have hA₂_le : ‖A₂‖ ≤ 2 := by
    rw [hA₂_eq]
    exact frobenius_norm_orth4_le _
      (by rw [quatRightConjMat_transpose_mul, quatExpJ_normSq, one_smul])
  have hA₃_le : ‖A₃‖ ≤ 2 := by
    rw [hA₃_eq]
    exact frobenius_norm_orth4_le _
      (by rw [quatRightConjMat_transpose_mul, quatExpI_normSq, one_smul])
  have hB₁_le : ‖B₁‖ ≤ 2 :=
    frobenius_norm_orth4_le _ (by rw [quatRightConjMat_transpose_mul, quatExpI_normSq, one_smul])
  have hB₂_le : ‖B₂‖ ≤ 2 :=
    frobenius_norm_orth4_le _ (by rw [quatRightConjMat_transpose_mul, quatExpJ_normSq, one_smul])
  have hd1 : ‖A₁ - B₁‖ < δ / 12 := by
    rw [hA₁_eq]
    calc
      ‖quatRightConjMat (quatExpI ((b₁ : ℝ) * theta5)) - quatRightConjMat (quatExpI α)‖
          ≤ 2 * ‖rotZMat ((b₁ : ℝ) * theta5) - rotZMat α‖ := frobenius_quatRight_sub_expI_le _ _
      _ < 2 * (δ / 24) := by linarith
      _ = δ / 12 := by ring
  have hd2 : ‖A₂ - B₂‖ < δ / 12 := by
    rw [hA₂_eq]
    calc
      ‖quatRightConjMat (quatExpJ ((b₂ : ℝ) * theta5)) - quatRightConjMat (quatExpJ β)‖
          ≤ 2 * ‖rotZMat ((b₂ : ℝ) * theta5) - rotZMat β‖ := frobenius_quatRight_sub_expJ_le _ _
      _ < 2 * (δ / 24) := by linarith
      _ = δ / 12 := by ring
  have hd3 : ‖A₃ - B₃‖ < δ / 12 := by
    rw [hA₃_eq]
    calc
      ‖quatRightConjMat (quatExpI ((b₃ : ℝ) * theta5)) - quatRightConjMat (quatExpI γ)‖
          ≤ 2 * ‖rotZMat ((b₃ : ℝ) * theta5) - rotZMat γ‖ := frobenius_quatRight_sub_expI_le _ _
      _ < 2 * (δ / 24) := by linarith
      _ = δ / 12 := by ring
  have hsplit :
      A₁ * A₂ * A₃ - B₁ * B₂ * B₃ =
        ((A₁ - B₁) * A₂ * A₃) + (B₁ * (A₂ - B₂) * A₃) + (B₁ * B₂ * (A₃ - B₃)) := by
    noncomm_ring
  rw [hq_mat, hsplit]
  have h1 : ‖(A₁ - B₁) * A₂ * A₃‖ ≤ 4 * ‖A₁ - B₁‖ := by
    calc
      ‖(A₁ - B₁) * A₂ * A₃‖ ≤ ‖(A₁ - B₁) * A₂‖ * ‖A₃‖ := norm_mul_le _ _
      _ ≤ (‖A₁ - B₁‖ * ‖A₂‖) * ‖A₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (‖A₁ - B₁‖ * 2) * 2 := by gcongr
      _ = 4 * ‖A₁ - B₁‖ := by ring
  have h2 : ‖B₁ * (A₂ - B₂) * A₃‖ ≤ 4 * ‖A₂ - B₂‖ := by
    calc
      ‖B₁ * (A₂ - B₂) * A₃‖ ≤ ‖B₁ * (A₂ - B₂)‖ * ‖A₃‖ := norm_mul_le _ _
      _ ≤ (‖B₁‖ * ‖A₂ - B₂‖) * ‖A₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (2 * ‖A₂ - B₂‖) * 2 := by gcongr
      _ = 4 * ‖A₂ - B₂‖ := by ring
  have h3 : ‖B₁ * B₂ * (A₃ - B₃)‖ ≤ 4 * ‖A₃ - B₃‖ := by
    calc
      ‖B₁ * B₂ * (A₃ - B₃)‖ ≤ ‖B₁ * B₂‖ * ‖A₃ - B₃‖ := norm_mul_le _ _
      _ ≤ (‖B₁‖ * ‖B₂‖) * ‖A₃ - B₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (2 * 2) * ‖A₃ - B₃‖ := by gcongr
      _ = 4 * ‖A₃ - B₃‖ := by ring
  calc
    ‖(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃ + B₁ * B₂ * (A₃ - B₃)‖
        ≤ ‖(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃‖ + ‖B₁ * B₂ * (A₃ - B₃)‖ :=
      norm_add_le _ _
    _ ≤ (‖(A₁ - B₁) * A₂ * A₃‖ + ‖B₁ * (A₂ - B₂) * A₃‖) + ‖B₁ * B₂ * (A₃ - B₃)‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ 4 * ‖A₁ - B₁‖ + 4 * ‖A₂ - B₂‖ + 4 * ‖A₃ - B₃‖ := by linarith
    _ < 4 * (δ / 12) + 4 * (δ / 12) + 4 * (δ / 12) := by linarith
    _ = δ := by ring

private theorem hurwitzSO4_gens_rational :
    (∃ Q : Matrix.specialOrthogonalGroup (Fin 4) ℚ,
      hurwitzSO4Li.1 = Q.1.map ((↑) : ℚ → ℝ)) ∧
    (∃ Q : Matrix.specialOrthogonalGroup (Fin 4) ℚ,
      hurwitzSO4Lj.1 = Q.1.map ((↑) : ℚ → ℝ)) ∧
    (∃ Q : Matrix.specialOrthogonalGroup (Fin 4) ℚ,
      hurwitzSO4Ri.1 = Q.1.map ((↑) : ℚ → ℝ)) ∧
    (∃ Q : Matrix.specialOrthogonalGroup (Fin 4) ℚ,
      hurwitzSO4Rj.1 = Q.1.map ((↑) : ℚ → ℝ)) := by
  have mkRat : ∀ (A : Matrix (Fin 4) (Fin 4) ℚ),
      Aᵀ * A = 1 → A.det = 1 →
      ∀ (B : Matrix (Fin 4) (Fin 4) ℝ), B = A.map ((↑) : ℚ → ℝ) →
      ∃ Q : Matrix.specialOrthogonalGroup (Fin 4) ℚ, B = Q.1.map ((↑) : ℚ → ℝ) := by
    intro A hA hdet B hB
    refine ⟨⟨A, ?_⟩, hB⟩
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    exact ⟨hA, hdet⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine mkRat
      !![(3 : ℚ) / 5, -((4 : ℚ) / 5), 0, 0;
         (4 : ℚ) / 5,   (3 : ℚ) / 5,  0, 0;
         0,             0,            (3 : ℚ) / 5, -((4 : ℚ) / 5);
         0,             0,            (4 : ℚ) / 5,   (3 : ℚ) / 5] ?_ ?_ _ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.succAbove]
      norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hurwitzSO4Li, quatLeftMat, hurwitzQi]
  · refine mkRat
      !![(3 : ℚ) / 5, 0, -((4 : ℚ) / 5), 0;
         0,           (3 : ℚ) / 5, 0, (4 : ℚ) / 5;
         (4 : ℚ) / 5, 0, (3 : ℚ) / 5, 0;
         0, -((4 : ℚ) / 5), 0, (3 : ℚ) / 5] ?_ ?_ _ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.succAbove]
      norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hurwitzSO4Lj, quatLeftMat, hurwitzQj]
  · refine mkRat
      !![(3 : ℚ) / 5,   (4 : ℚ) / 5, 0, 0;
         -((4 : ℚ) / 5), (3 : ℚ) / 5, 0, 0;
         0,             0,            (3 : ℚ) / 5, -((4 : ℚ) / 5);
         0,             0,            (4 : ℚ) / 5,   (3 : ℚ) / 5] ?_ ?_ _ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.succAbove]
      norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hurwitzSO4Ri, quatRightConjMat, hurwitzQi]
  · refine mkRat
      !![(3 : ℚ) / 5, 0, (4 : ℚ) / 5, 0;
         0,           (3 : ℚ) / 5, 0, (4 : ℚ) / 5;
         -((4 : ℚ) / 5), 0, (3 : ℚ) / 5, 0;
         0, -((4 : ℚ) / 5), 0, (3 : ℚ) / 5] ?_ ?_ _ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.succAbove]
      norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hurwitzSO4Rj, quatRightConjMat, hurwitzQj]

/-- **Headline Theorem 2 (Quaternion Double Cover `S³ × S³ → SO(4, ℝ)` and Rational Hurwitz Density):**
The bilinear map `quatToSO4 p q` (`x ↦ p * x * star q`) satisfies:
1. Exact action `(quatToSO4 p q).mulVec (quatToVec x) = quatToVec (p * x * star q)`;
2. Exact membership `quatToSO4 p q ∈ SO(4, ℝ)` (`Mᵀ M = 1` and `det M = 1`) for unit quaternions;
3. Exact group homomorphism `quatToSO4 (p₁ * p₂) (q₁ * q₂) = quatToSO4 p₁ q₁ * quatToSO4 p₂ q₂`;
4. Exact `ℤ₂` kernel `quatToSO4 p q = 1 ↔ (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1)`;
5. Exact surjectivity `S³ × S³ ↠ SO(4, ℝ)` and exact `I-J-I` Euler factorization of `S³`;
6. Rationality of all 4 Hurwitz norm-5 generators `{L_{q_i}, L_{q_j}, R_{q_i}, R_{q_j}} ⊂ SO(4, ℚ)`
   and full 6-dimensional topological density of their 6-factor words in `SO(4, ℝ)`. -/
theorem thm_hurwitz_quaternion_double_cover_so4_density :
    (∀ p q x : Quaternion ℝ, (quatToSO4 p q).mulVec (quatToVec x) = quatToVec (p * x * star q)) ∧
    (∀ p q : Quaternion ℝ, Quaternion.normSq p = 1 → Quaternion.normSq q = 1 →
      quatToSO4 p q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
    (∀ p₁ p₂ q₁ q₂ : Quaternion ℝ,
      quatToSO4 (p₁ * p₂) (q₁ * q₂) = quatToSO4 p₁ q₁ * quatToSO4 p₂ q₂) ∧
    (∀ p q : Quaternion ℝ, Quaternion.normSq p = 1 → Quaternion.normSq q = 1 →
      (quatToSO4 p q = 1 ↔ (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1))) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      ∃ p q : Quaternion ℝ,
        Quaternion.normSq p = 1 ∧ Quaternion.normSq q = 1 ∧ quatToSO4 p q = R.1) ∧
    (∀ p : Quaternion ℝ, Quaternion.normSq p = 1 →
      ∃ α β γ : ℝ, p = quatExpI α * quatExpJ β * quatExpI γ) ∧
    ((∃ Q : Matrix.specialOrthogonalGroup (Fin 4) ℚ, hurwitzSO4Li.1 = Q.1.map ((↑) : ℚ → ℝ)) ∧
     (∃ Q : Matrix.specialOrthogonalGroup (Fin 4) ℚ, hurwitzSO4Lj.1 = Q.1.map ((↑) : ℚ → ℝ)) ∧
     (∃ Q : Matrix.specialOrthogonalGroup (Fin 4) ℚ, hurwitzSO4Ri.1 = Q.1.map ((↑) : ℚ → ℝ)) ∧
     (∃ Q : Matrix.specialOrthogonalGroup (Fin 4) ℚ, hurwitzSO4Rj.1 = Q.1.map ((↑) : ℚ → ℝ))) ∧
    (∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (ε : ℝ), 0 < ε →
      ∃ a₁ a₂ a₃ b₁ b₂ b₃ : ℤ,
        let W : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
          hurwitzSO4Li ^ a₁ * hurwitzSO4Lj ^ a₂ * hurwitzSO4Li ^ a₃ *
          hurwitzSO4Ri ^ b₁ * hurwitzSO4Rj ^ b₂ * hurwitzSO4Ri ^ b₃
        W ∈ Subgroup.closure
            ({hurwitzSO4Li, hurwitzSO4Lj, hurwitzSO4Ri, hurwitzSO4Rj} :
              Set (Matrix.specialOrthogonalGroup (Fin 4) ℝ)) ∧
        ‖W.1 - R.1‖ < ε ∧
        ∀ i j : Fin 4, |W.1 i j - R.1 i j| < ε) := by
  refine ⟨quatToSO4_mulVec, fun _ _ hp hq => quatToSO4_mem_SO4 hp hq, quatToSO4_mul,
    fun _ _ hp hq => quatToSO4_eq_one_iff hp hq, quatToSO4_surjective, quat_s3_euler_iji,
    hurwitzSO4_gens_rational, ?_⟩
  intro R ε hε
  obtain ⟨p, q, hp, hq, hR⟩ := quatToSO4_surjective R
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨a₁, a₂, a₃, hL⟩ := hurwitzLeft_dense_in_S3 p hp hε4
  obtain ⟨b₁, b₂, b₃, hR'⟩ := hurwitzRight_dense_in_S3 q hq hε4
  refine ⟨(a₁ : ℤ), (a₂ : ℤ), (a₃ : ℤ), (b₁ : ℤ), (b₂ : ℤ), (b₃ : ℤ), ?_⟩
  dsimp only
  have hzpow :
      hurwitzSO4Li ^ (a₁ : ℤ) * hurwitzSO4Lj ^ (a₂ : ℤ) * hurwitzSO4Li ^ (a₃ : ℤ) *
        hurwitzSO4Ri ^ (b₁ : ℤ) * hurwitzSO4Rj ^ (b₂ : ℤ) * hurwitzSO4Ri ^ (b₃ : ℤ) =
      hurwitzSO4Li ^ a₁ * hurwitzSO4Lj ^ a₂ * hurwitzSO4Li ^ a₃ *
        hurwitzSO4Ri ^ b₁ * hurwitzSO4Rj ^ b₂ * hurwitzSO4Ri ^ b₃ := by
    simp [zpow_natCast]
  rw [hzpow]
  set G : Set (Matrix.specialOrthogonalGroup (Fin 4) ℝ) :=
    {hurwitzSO4Li, hurwitzSO4Lj, hurwitzSO4Ri, hurwitzSO4Rj}
  have hmem :
      hurwitzSO4Li ^ a₁ * hurwitzSO4Lj ^ a₂ * hurwitzSO4Li ^ a₃ *
        hurwitzSO4Ri ^ b₁ * hurwitzSO4Rj ^ b₂ * hurwitzSO4Ri ^ b₃ ∈ Subgroup.closure G := by
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [G])) a₁
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [G])) a₂
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [G])) a₃
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [G])) b₁
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [G])) b₂
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [G])) b₃
  set L' : Matrix (Fin 4) (Fin 4) ℝ :=
    quatLeftMat hurwitzQi ^ a₁ * quatLeftMat hurwitzQj ^ a₂ * quatLeftMat hurwitzQi ^ a₃
  set Rw' : Matrix (Fin 4) (Fin 4) ℝ :=
    quatRightConjMat hurwitzQi ^ b₁ * quatRightConjMat hurwitzQj ^ b₂ *
      quatRightConjMat hurwitzQi ^ b₃
  have hW_val :
      ((hurwitzSO4Li ^ a₁ * hurwitzSO4Lj ^ a₂ * hurwitzSO4Li ^ a₃ *
        hurwitzSO4Ri ^ b₁ * hurwitzSO4Rj ^ b₂ * hurwitzSO4Ri ^ b₃ :
        Matrix.specialOrthogonalGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) = L' * Rw' := by
    simp [L', Rw', hurwitzSO4Li, hurwitzSO4Lj, hurwitzSO4Ri, hurwitzSO4Rj, Matrix.mul_assoc]
  have hRw'_orth : Rw'ᵀ * Rw' = 1 := by
    have hmemR : Rw' ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
      Submonoid.mul_mem _
        (Submonoid.mul_mem _
          (Submonoid.pow_mem _ hurwitzSO4Ri.prop b₁)
          (Submonoid.pow_mem _ hurwitzSO4Rj.prop b₂))
        (Submonoid.pow_mem _ hurwitzSO4Ri.prop b₃)
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hmemR.1
  have hRw'_le : ‖Rw'‖ ≤ 2 := frobenius_norm_orth4_le Rw' hRw'_orth
  have hLp_le : ‖quatLeftMat p‖ ≤ 2 :=
    frobenius_norm_orth4_le _ (by rw [quatLeftMat_transpose_mul, hp, one_smul])
  have hdist :
      ‖((hurwitzSO4Li ^ a₁ * hurwitzSO4Lj ^ a₂ * hurwitzSO4Li ^ a₃ *
        hurwitzSO4Ri ^ b₁ * hurwitzSO4Rj ^ b₂ * hurwitzSO4Ri ^ b₃ :
        Matrix.specialOrthogonalGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) - R.1‖ < ε := by
    rw [hW_val, ← hR, quatToSO4]
    have hsplit :
        L' * Rw' - quatLeftMat p * quatRightConjMat q =
          (L' - quatLeftMat p) * Rw' + quatLeftMat p * (Rw' - quatRightConjMat q) := by
      noncomm_ring
    rw [hsplit]
    have h1 : ‖(L' - quatLeftMat p) * Rw'‖ ≤ 2 * ‖L' - quatLeftMat p‖ := by
      calc
        ‖(L' - quatLeftMat p) * Rw'‖ ≤ ‖L' - quatLeftMat p‖ * ‖Rw'‖ := norm_mul_le _ _
        _ ≤ ‖L' - quatLeftMat p‖ * 2 := by gcongr
        _ = 2 * ‖L' - quatLeftMat p‖ := by ring
    have h2 : ‖quatLeftMat p * (Rw' - quatRightConjMat q)‖ ≤
        2 * ‖Rw' - quatRightConjMat q‖ := by
      calc
        ‖quatLeftMat p * (Rw' - quatRightConjMat q)‖
            ≤ ‖quatLeftMat p‖ * ‖Rw' - quatRightConjMat q‖ := norm_mul_le _ _
        _ ≤ 2 * ‖Rw' - quatRightConjMat q‖ := by gcongr
    calc
      ‖(L' - quatLeftMat p) * Rw' + quatLeftMat p * (Rw' - quatRightConjMat q)‖
          ≤ ‖(L' - quatLeftMat p) * Rw'‖ + ‖quatLeftMat p * (Rw' - quatRightConjMat q)‖ :=
        norm_add_le _ _
      _ ≤ 2 * ‖L' - quatLeftMat p‖ + 2 * ‖Rw' - quatRightConjMat q‖ := by linarith
      _ < 2 * (ε / 4) + 2 * (ε / 4) := by linarith
      _ = ε := by ring
  refine ⟨hmem, hdist, fun i j => ?_⟩
  have hent := frobenius_entry_abs_le
    (((hurwitzSO4Li ^ a₁ * hurwitzSO4Lj ^ a₂ * hurwitzSO4Li ^ a₃ *
        hurwitzSO4Ri ^ b₁ * hurwitzSO4Rj ^ b₂ * hurwitzSO4Ri ^ b₃ :
        Matrix.specialOrthogonalGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) - R.1) i j
  exact lt_of_le_of_lt hent hdist

/-! ## Section 3: Cartan `K A K` Decomposition and Full `SO⁺(3, 1)` Algebraic Density -/

/-- The proper orthochronous Lorentz group `SO⁺(3, 1)`: real `4 × 4` matrices preserving the
Minkowski metric `eta31 = diag(-1, 1, 1, 1)` with determinant `+1` and `Λ 0 0 ≥ 1`. -/
structure ProperOrthochronousLorentz31 where
  val : Matrix (Fin 4) (Fin 4) ℝ
  isLorentz : valᵀ * eta31 * val = eta31
  det_eq_one : val.det = 1
  orthochronous : 1 ≤ val 0 0

private theorem eta31_sq : eta31 * eta31 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta31, Matrix.mul_apply, Fin.sum_univ_four]

private theorem eta31_transpose : eta31ᵀ = eta31 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta31]

private theorem eta31_det : eta31.det = -1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  simp [eta31]

private theorem lorentz31_right_inv {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : Mᵀ * eta31 * M = eta31) : M * eta31 * Mᵀ = eta31 := by
  have hleft : (eta31 * Mᵀ * eta31) * M = 1 := by
    calc
      (eta31 * Mᵀ * eta31) * M = eta31 * (Mᵀ * eta31 * M) := by simp [Matrix.mul_assoc]
      _ = eta31 * eta31 := by rw [hM]
      _ = 1 := eta31_sq
  have hright : M * (eta31 * Mᵀ * eta31) = 1 := mul_eq_one_comm.mp hleft
  calc
    M * eta31 * Mᵀ = M * eta31 * Mᵀ * 1 := (Matrix.mul_one _).symm
    _ = M * eta31 * Mᵀ * (eta31 * eta31) := by rw [eta31_sq]
    _ = (M * (eta31 * Mᵀ * eta31)) * eta31 := by simp [Matrix.mul_assoc]
    _ = 1 * eta31 := by rw [hright]
    _ = eta31 := Matrix.one_mul _

private theorem lorentz31_mul_orthochronous {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * eta31 * A = eta31) (hA0 : 1 ≤ A 0 0)
    (hB : Bᵀ * eta31 * B = eta31) (hB0 : 1 ≤ B 0 0) :
    1 ≤ (A * B) 0 0 := by
  have hAR := lorentz31_right_inv hA
  have hrowA : A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2 = A 0 0 ^ 2 - 1 := by
    have h00 := congrFun (congrFun hAR 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, eta31, Matrix.diagonal_apply,
      Fin.sum_univ_four] at h00
    simp at h00
    linarith
  have hcolB : B 1 0 ^ 2 + B 2 0 ^ 2 + B 3 0 ^ 2 = B 0 0 ^ 2 - 1 := by
    have h00 := congrFun (congrFun hB 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, eta31, Matrix.diagonal_apply,
      Fin.sum_univ_four] at h00
    simp at h00
    linarith
  set s : ℝ := A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0
  have hcs : s ^ 2 ≤ (A 0 0 ^ 2 - 1) * (B 0 0 ^ 2 - 1) := by
    have hlag :
        (A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2) * (B 1 0 ^ 2 + B 2 0 ^ 2 + B 3 0 ^ 2) - s ^ 2 =
          (A 0 1 * B 2 0 - A 0 2 * B 1 0) ^ 2 +
          (A 0 1 * B 3 0 - A 0 3 * B 1 0) ^ 2 +
          (A 0 2 * B 3 0 - A 0 3 * B 2 0) ^ 2 := by
      simp only [s]; ring
    rw [hrowA, hcolB] at hlag
    nlinarith [sq_nonneg (A 0 1 * B 2 0 - A 0 2 * B 1 0),
      sq_nonneg (A 0 1 * B 3 0 - A 0 3 * B 1 0),
      sq_nonneg (A 0 2 * B 3 0 - A 0 3 * B 2 0)]
  have hid : (A 0 0 * B 0 0 - 1) ^ 2 - (A 0 0 ^ 2 - 1) * (B 0 0 ^ 2 - 1) = (A 0 0 - B 0 0) ^ 2 := by
    ring
  have hs_le : s ^ 2 ≤ (A 0 0 * B 0 0 - 1) ^ 2 := by
    nlinarith [sq_nonneg (A 0 0 - B 0 0)]
  have hprod_ge : 0 ≤ A 0 0 * B 0 0 - 1 := by nlinarith
  have hs_ge : -(A 0 0 * B 0 0 - 1) ≤ s := by
    nlinarith [sq_nonneg (s + (A 0 0 * B 0 0 - 1))]
  have h00 : (A * B) 0 0 = A 0 0 * B 0 0 + s := by
    simp only [s, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  linarith

instance : Group ProperOrthochronousLorentz31 where
  one := ⟨1, by simp, Matrix.det_one, by simp⟩
  mul A B :=
    ⟨A.val * B.val,
     by
       calc
         (A.val * B.val)ᵀ * eta31 * (A.val * B.val)
             = B.valᵀ * (A.valᵀ * eta31 * A.val) * B.val := by
           rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
         _ = B.valᵀ * eta31 * B.val := by rw [A.isLorentz]
         _ = eta31 := B.isLorentz,
     by rw [Matrix.det_mul, A.det_eq_one, B.det_eq_one, mul_one],
     by exact lorentz31_mul_orthochronous A.isLorentz A.orthochronous B.isLorentz B.orthochronous⟩
  inv A :=
    ⟨eta31 * A.valᵀ * eta31,
     by
       have hR := lorentz31_right_inv A.isLorentz
       calc
         (eta31 * A.valᵀ * eta31)ᵀ * eta31 * (eta31 * A.valᵀ * eta31)
             = eta31 * A.val * (eta31 * eta31) * eta31 * A.valᵀ * eta31 := by
           simp only [Matrix.transpose_mul, Matrix.transpose_transpose, eta31_transpose,
             Matrix.mul_assoc]
         _ = eta31 * (A.val * eta31 * A.valᵀ) * eta31 := by
           rw [eta31_sq, Matrix.mul_one]; simp [Matrix.mul_assoc]
         _ = eta31 * eta31 * eta31 := by rw [hR]
         _ = eta31 := by rw [eta31_sq, Matrix.one_mul],
     by
       rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, eta31_det, A.det_eq_one]
       ring,
     by
       have h00 : (eta31 * A.valᵀ * eta31) 0 0 = A.val 0 0 := by
         simp [eta31, Matrix.mul_apply, Fin.sum_univ_four]
       rw [h00]
       exact A.orthochronous⟩
  mul_assoc A B C := by
    cases A; cases B; cases C
    change ProperOrthochronousLorentz31.mk _ _ _ _ = ProperOrthochronousLorentz31.mk _ _ _ _
    congr 1
    exact Matrix.mul_assoc _ _ _
  one_mul A := by
    cases A
    change ProperOrthochronousLorentz31.mk _ _ _ _ = _
    congr 1
    exact Matrix.one_mul _
  mul_one A := by
    cases A
    change ProperOrthochronousLorentz31.mk _ _ _ _ = _
    congr 1
    exact Matrix.mul_one _
  inv_mul_cancel A := by
    cases A with
    | mk M hM hdet hM0 =>
      change ProperOrthochronousLorentz31.mk _ _ _ _ = ProperOrthochronousLorentz31.mk _ _ _ _
      congr 1
      calc
        eta31 * Mᵀ * eta31 * M = eta31 * (Mᵀ * eta31 * M) := by simp [Matrix.mul_assoc]
        _ = eta31 * eta31 := by rw [hM]
        _ = 1 := eta31_sq

private theorem lorentz31_ext {A B : ProperOrthochronousLorentz31} (h : A.val = B.val) :
    A = B := by
  cases A; cases B; simpa using h

private theorem lorentz31_mul_val (A B : ProperOrthochronousLorentz31) :
    (A * B).val = A.val * B.val := rfl

private theorem lorentz31_one_val : (1 : ProperOrthochronousLorentz31).val = 1 := rfl

private theorem lorentz31_pow_val (A : ProperOrthochronousLorentz31) (n : ℕ) :
    (A ^ n).val = A.val ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, lorentz31_mul_val, ih]

private theorem embedSO3Mat_comm_eta31 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    embedSO3Mat A * eta31 = eta31 * embedSO3Mat A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedSO3Mat, eta31, Matrix.mul_apply, Fin.sum_univ_four]

private theorem embedSO3_lorentz31_props (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (embedSO3Mat R.1)ᵀ * eta31 * embedSO3Mat R.1 = eta31 ∧
    (embedSO3Mat R.1).det = 1 ∧
    1 ≤ embedSO3Mat R.1 0 0 := by
  have hR_orth : R.1ᵀ * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.prop.1
  refine ⟨?_, ?_, ?_⟩
  · calc
      (embedSO3Mat R.1)ᵀ * eta31 * embedSO3Mat R.1
          = (embedSO3Mat R.1ᵀ * eta31) * embedSO3Mat R.1 := by rw [embedSO3Mat_transpose]
      _ = (eta31 * embedSO3Mat R.1ᵀ) * embedSO3Mat R.1 := by rw [embedSO3Mat_comm_eta31]
      _ = eta31 * embedSO3Mat (R.1ᵀ * R.1) := by rw [Matrix.mul_assoc, embedSO3Mat_mul]
      _ = eta31 := by rw [hR_orth, embedSO3Mat_one, Matrix.mul_one]
  · rw [embedSO3Mat_det]
    exact R.prop.2
  · simp [embedSO3Mat]

/-- Canonical subgroup embedding `SO(3, ℝ) ↪ SO⁺(3, 1)`. -/
def embedSO3Lorentz (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ProperOrthochronousLorentz31 :=
  ⟨embedSO3Mat R.1,
   by exact (embedSO3_lorentz31_props R).1,
   by exact (embedSO3_lorentz31_props R).2.1,
   by exact (embedSO3_lorentz31_props R).2.2⟩

private theorem lorentzBoost31_zero : lorentzBoost31 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lorentzBoost31]

private theorem lorentzBoost31_mul (η₁ η₂ : ℝ) :
    lorentzBoost31 η₁ * lorentzBoost31 η₂ = lorentzBoost31 (η₁ + η₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzBoost31, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_add, Real.sinh_add] <;>
    ring

private theorem lorentzBoost31_props (η : ℝ) :
    (lorentzBoost31 η)ᵀ * eta31 * lorentzBoost31 η = eta31 ∧
    (lorentzBoost31 η).det = 1 ∧
    1 ≤ lorentzBoost31 η 0 0 := by
  have hcs : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentzBoost31, eta31, Matrix.mul_apply, Fin.sum_univ_four]
    · nlinarith
    · ring
    · ring
    · nlinarith
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.succAbove]
    simp [lorentzBoost31]
    linarith
  · simp only [lorentzBoost31, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    nlinarith [Real.cosh_pos η, sq_nonneg (Real.sinh η)]

/-- Pure `x₁`-axis Lorentz boost `B_x(η) ∈ SO⁺(3, 1)` of rapidity `η`. -/
def lorentzBoost31Elem (η : ℝ) : ProperOrthochronousLorentz31 :=
  ⟨lorentzBoost31 η,
   by exact (lorentzBoost31_props η).1,
   by exact (lorentzBoost31_props η).2.1,
   by exact (lorentzBoost31_props η).2.2⟩

private theorem lorentzBoost31Elem_mul (η₁ η₂ : ℝ) :
    lorentzBoost31Elem η₁ * lorentzBoost31Elem η₂ = lorentzBoost31Elem (η₁ + η₂) :=
  lorentz31_ext (lorentzBoost31_mul η₁ η₂)

private theorem lorentzBoost31Elem_inv (η : ℝ) :
    (lorentzBoost31Elem η)⁻¹ = lorentzBoost31Elem (-η) := by
  apply lorentz31_ext
  change eta31 * (lorentzBoost31 η)ᵀ * eta31 = lorentzBoost31 (-η)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzBoost31, eta31, Matrix.mul_apply, Fin.sum_univ_four]

private theorem lorentzBoost31Elem_zpow (η : ℝ) (m : ℤ) :
    lorentzBoost31Elem η ^ m = lorentzBoost31Elem ((m : ℝ) * η) := by
  have hnat : ∀ k : ℕ, lorentzBoost31Elem η ^ k = lorentzBoost31Elem ((k : ℝ) * η) := by
    intro k
    induction k with
    | zero =>
      apply lorentz31_ext
      simp [lorentzBoost31Elem, lorentz31_one_val, lorentzBoost31_zero]
    | succ k ih =>
      rw [pow_succ, ih, lorentzBoost31Elem_mul]
      congr 1
      push_cast
      ring
  cases m with
  | ofNat k =>
    simpa [zpow_natCast] using hnat k
  | negSucc k =>
    rw [zpow_negSucc, hnat (k + 1), lorentzBoost31Elem_inv]
    congr 1
    push_cast
    ring

private theorem eq_zero_of_sum_three_sq {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
   by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
   by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]⟩

private theorem embedSO3Mat_eq_one_imp {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h : embedSO3Mat M = 1) : M = 1 := by
  ext i j
  have hij := congrFun (congrFun h i.succ) j.succ
  fin_cases i <;> fin_cases j <;> simpa [embedSO3Mat] using hij

private theorem lorentz_fix_e0_is_embedSO3 (G : ProperOrthochronousLorentz31)
    (h00 : G.val 0 0 = 1) (h10 : G.val 1 0 = 0) (h20 : G.val 2 0 = 0) (h30 : G.val 3 0 = 0) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, G.val = embedSO3Mat R.1 := by
  have hG_row0 : G.val 0 1 = 0 ∧ G.val 0 2 = 0 ∧ G.val 0 3 = 0 := by
    have hGR := lorentz31_right_inv G.isLorentz
    have h0 := congrFun (congrFun hGR 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, eta31, Matrix.diagonal_apply,
      Fin.sum_univ_four] at h0
    simp [h00] at h0
    have hsq0 : G.val 0 1 ^ 2 + G.val 0 2 ^ 2 + G.val 0 3 ^ 2 = 0 := by linarith
    exact eq_zero_of_sum_three_sq hsq0
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => G.val i.succ j.succ
  have hG_embed : G.val = embedSO3Mat B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [embedSO3Mat, B, h00, h10, h20, h30, hG_row0.1, hG_row0.2.1, hG_row0.2.2]
  have hB_mem : B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    constructor
    · have hL := G.isLorentz
      rw [hG_embed, embedSO3Mat_transpose, embedSO3Mat_comm_eta31, Matrix.mul_assoc,
        ← embedSO3Mat_mul] at hL
      have hB1 : embedSO3Mat (Bᵀ * B) = 1 := by
        calc
          embedSO3Mat (Bᵀ * B) = (eta31 * eta31) * embedSO3Mat (Bᵀ * B) := by
            rw [eta31_sq, Matrix.one_mul]
          _ = eta31 * (eta31 * embedSO3Mat (Bᵀ * B)) := by rw [Matrix.mul_assoc]
          _ = eta31 * eta31 := by rw [hL]
          _ = 1 := eta31_sq
      exact embedSO3Mat_eq_one_imp hB1
    · have hdet := G.det_eq_one
      rw [hG_embed, embedSO3Mat_det] at hdet
      exact hdet
  exact ⟨⟨B, hB_mem⟩, hG_embed⟩

private theorem cartan_kak_so31 (Λ : ProperOrthochronousLorentz31) :
    ∃ (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (η : ℝ),
      Λ.val = embedSO3Mat R₁.1 * lorentzBoost31 η * embedSO3Mat R₂.1 := by
  set c : ℝ := Λ.val 0 0
  set v0 : ℝ := Λ.val 1 0
  set v1 : ℝ := Λ.val 2 0
  set v2 : ℝ := Λ.val 3 0
  have hc1 : 1 ≤ c := Λ.orthochronous
  have hv_sq : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = c ^ 2 - 1 := by
    have h00 := congrFun (congrFun Λ.isLorentz 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, eta31, Matrix.diagonal_apply,
      Fin.sum_univ_four] at h00
    simp at h00
    dsimp only [c, v0, v1, v2]
    linarith
  set s : ℝ := Real.sqrt (v0 ^ 2 + v1 ^ 2 + v2 ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs_id : c ^ 2 - s ^ 2 = 1 := by linarith
  set η : ℝ := Real.log (c + s)
  have hcs_pos : 0 < c + s := by linarith
  have hexp : Real.exp η = c + s := Real.exp_log hcs_pos
  have hexp_neg : Real.exp (-η) = c - s := by
    rw [Real.exp_neg, hexp]
    exact inv_eq_of_mul_eq_one_right (by linarith)
  have hcoshη : Real.cosh η = c := by
    rw [Real.cosh_eq, hexp, hexp_neg]; ring
  have hsinhη : Real.sinh η = s := by
    rw [Real.sinh_eq, hexp, hexp_neg]; ring
  set ryz : ℝ := Real.sqrt (v1 ^ 2 + v2 ^ 2)
  have hryz_sq : ryz ^ 2 = v1 ^ 2 + v2 ^ 2 := Real.sq_sqrt (by positivity)
  have hα_ex : ∃ α : ℝ,
      Real.cos α * v1 + Real.sin α * v2 = ryz ∧ -Real.sin α * v1 + Real.cos α * v2 = 0 := by
    by_cases hryz0 : ryz = 0
    · have h0 : v1 ^ 2 + v2 ^ 2 = 0 := by rw [← hryz_sq, hryz0]; ring
      have hv10 : v1 = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2]
      have hv20 : v2 = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2]
      exact ⟨0, by simp [hryz0, hv10, hv20], by simp [hv10, hv20]⟩
    · have hcs : (v1 / ryz) ^ 2 + (v2 / ryz) ^ 2 = 1 := by
        field_simp [hryz0]
        linarith
      obtain ⟨α, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hcs
      refine ⟨α, ?_, ?_⟩
      · rw [hc, hs]; field_simp [hryz0]; linarith
      · rw [hc, hs]; field_simp [hryz0]; ring
  obtain ⟨α, hα1, hα2⟩ := hα_ex
  have hβ_ex : ∃ β : ℝ,
      Real.cos β * v0 + Real.sin β * ryz = s ∧ -Real.sin β * v0 + Real.cos β * ryz = 0 := by
    by_cases hs0 : s = 0
    · have h0 : v0 ^ 2 + ryz ^ 2 = 0 := by nlinarith
      have hv00 : v0 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg ryz]
      have hryz0 : ryz = 0 := by nlinarith [sq_nonneg v0, sq_nonneg ryz]
      exact ⟨0, by simp [hs0, hv00, hryz0], by simp [hv00, hryz0]⟩
    · have hcs : (v0 / s) ^ 2 + (ryz / s) ^ 2 = 1 := by
        field_simp [hs0]
        linarith
      obtain ⟨β, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hcs
      refine ⟨β, ?_, ?_⟩
      · rw [hc, hs]; field_simp [hs0]; linarith
      · rw [hc, hs]; field_simp [hs0]; ring
  obtain ⟨β, hβ1, hβ2⟩ := hβ_ex
  let R₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨rotXMat α * rotZMat β, Submonoid.mul_mem _ (rotXMat_mem_SO3 α) (rotZMat_mem_SO3 β)⟩
  let R₁inv : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨rotZMat (-β) * rotXMat (-α),
      Submonoid.mul_mem _ (rotZMat_mem_SO3 (-β)) (rotXMat_mem_SO3 (-α))⟩
  have hR1_cancel : R₁.1 * R₁inv.1 = 1 := by
    change (rotXMat α * rotZMat β) * (rotZMat (-β) * rotXMat (-α)) = 1
    calc
      (rotXMat α * rotZMat β) * (rotZMat (-β) * rotXMat (-α))
          = rotXMat α * (rotZMat β * rotZMat (-β)) * rotXMat (-α) := by
        simp [Matrix.mul_assoc]
      _ = rotXMat α * rotXMat (-α) := by
        rw [rotZMat_mul, add_neg_cancel, rotZMat_zero, Matrix.mul_one]
      _ = 1 := by rw [rotXMat_mul, add_neg_cancel, rotXMat_zero]
  let G : ProperOrthochronousLorentz31 :=
    lorentzBoost31Elem (-η) * embedSO3Lorentz R₁inv * Λ
  set M1 : Matrix (Fin 4) (Fin 4) ℝ := embedSO3Mat (rotXMat (-α)) * Λ.val
  have hstep1 : M1 0 0 = c ∧ M1 1 0 = v0 ∧ M1 2 0 = ryz ∧ M1 3 0 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [M1, embedSO3Mat, rotXMat, Matrix.vecMul, dotProduct, Fin.sum_univ_four, c]
    · simp [M1, embedSO3Mat, rotXMat, Matrix.vecMul, dotProduct, Fin.sum_univ_four, v0]
    · simp [M1, embedSO3Mat, rotXMat, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      exact hα1
    · simp [M1, embedSO3Mat, rotXMat, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      linear_combination hα2
  set M2 : Matrix (Fin 4) (Fin 4) ℝ := embedSO3Mat R₁inv.1 * Λ.val
  have hM2_eq : M2 = embedSO3Mat (rotZMat (-β)) * M1 := by
    change embedSO3Mat (rotZMat (-β) * rotXMat (-α)) * Λ.val = _
    rw [embedSO3Mat_mul, Matrix.mul_assoc]
  have hM1_col0 : M2 0 0 = Real.cosh η ∧ M2 1 0 = Real.sinh η ∧ M2 2 0 = 0 ∧ M2 3 0 = 0 := by
    rw [hM2_eq, hcoshη, hsinhη]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [embedSO3Mat, rotZMat, Matrix.mul_apply, Fin.sum_univ_four, hstep1.1]
    · simp [embedSO3Mat, rotZMat, Matrix.mul_apply, Fin.sum_univ_four, hstep1.2.1, hstep1.2.2.1]
      exact hβ1
    · simp [embedSO3Mat, rotZMat, Matrix.mul_apply, Fin.sum_univ_four, hstep1.2.1, hstep1.2.2.1]
      linear_combination hβ2
    · simp [embedSO3Mat, rotZMat, Matrix.mul_apply, Fin.sum_univ_four, hstep1.2.2.2]
  have hG_col0 : G.val 0 0 = 1 ∧ G.val 1 0 = 0 ∧ G.val 2 0 = 0 ∧ G.val 3 0 = 0 := by
    have hG_eq : G.val = lorentzBoost31 (-η) * M2 := by
      change lorentzBoost31 (-η) * embedSO3Mat R₁inv.1 * Λ.val = _
      rw [Matrix.mul_assoc]
    rw [hG_eq]
    have hcs1 : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [lorentzBoost31, Matrix.mul_apply, Fin.sum_univ_four,
        hM1_col0.1, hM1_col0.2.1]
      nlinarith
    · simp [lorentzBoost31, Matrix.mul_apply, Fin.sum_univ_four,
        hM1_col0.1, hM1_col0.2.1]
      ring
    · simp [lorentzBoost31, Matrix.mul_apply, Fin.sum_univ_four, hM1_col0.2.2.1]
    · simp [lorentzBoost31, Matrix.mul_apply, Fin.sum_univ_four, hM1_col0.2.2.2]
  obtain ⟨R₂, hG_embed⟩ :=
    lorentz_fix_e0_is_embedSO3 G hG_col0.1 hG_col0.2.1 hG_col0.2.2.1 hG_col0.2.2.2
  refine ⟨R₁, R₂, η, ?_⟩
  calc
    Λ.val = 1 * Λ.val := (Matrix.one_mul _).symm
    _ = embedSO3Mat (R₁.1 * R₁inv.1) * Λ.val := by rw [hR1_cancel, embedSO3Mat_one]
    _ = embedSO3Mat R₁.1 * (1 * (embedSO3Mat R₁inv.1 * Λ.val)) := by
      rw [embedSO3Mat_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = embedSO3Mat R₁.1 * ((lorentzBoost31 η * lorentzBoost31 (-η)) *
          (embedSO3Mat R₁inv.1 * Λ.val)) := by
      rw [lorentzBoost31_mul, add_neg_cancel, lorentzBoost31_zero]
    _ = embedSO3Mat R₁.1 * lorentzBoost31 η * G.val := by
      change _ = embedSO3Mat R₁.1 * lorentzBoost31 η *
        (lorentzBoost31 (-η) * embedSO3Mat R₁inv.1 * Λ.val)
      simp [Matrix.mul_assoc]
    _ = embedSO3Mat R₁.1 * lorentzBoost31 η * embedSO3Mat R₂.1 := by rw [hG_embed]

/-- `{3, 4, 3, 4}` Coxeter boost rapidity `η₁ = log(3 + 2√2)` (`cosh = 3`, `sinh = 2√2`). -/
def eta3434 : ℝ := Real.log (3 + 2 * Real.sqrt 2)

/-- Second `ℤ[ζ₇₂]` boost rapidity `η₂ = log(2 + √3)` (`cosh = 2`, `sinh = √3`). -/
def etaZ72 : ℝ := Real.log (2 + Real.sqrt 3)

private theorem cosh_sinh_eta3434 :
    Real.cosh eta3434 = 3 ∧ Real.sinh eta3434 = 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 3 + 2 * Real.sqrt 2 := by positivity
  have hexp : Real.exp eta3434 = 3 + 2 * Real.sqrt 2 := Real.exp_log hpos
  have hexp_neg : Real.exp (-eta3434) = 3 - 2 * Real.sqrt 2 := by
    rw [Real.exp_neg, hexp]
    exact inv_eq_of_mul_eq_one_right (by nlinarith)
  exact ⟨by rw [Real.cosh_eq, hexp, hexp_neg]; ring,
    by rw [Real.sinh_eq, hexp, hexp_neg]; ring⟩

private theorem cosh_sinh_etaZ72 :
    Real.cosh etaZ72 = 2 ∧ Real.sinh etaZ72 = Real.sqrt 3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
  have hexp : Real.exp etaZ72 = 2 + Real.sqrt 3 := Real.exp_log hpos
  have hexp_neg : Real.exp (-etaZ72) = 2 - Real.sqrt 3 := by
    rw [Real.exp_neg, hexp]
    exact inv_eq_of_mul_eq_one_right (by nlinarith)
  exact ⟨by rw [Real.cosh_eq, hexp, hexp_neg]; ring,
    by rw [Real.sinh_eq, hexp, hexp_neg]; ring⟩

private def pell2 : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
      let p := pell2 k
      (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

private def pell3 : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
      let p := pell3 k
      (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

private theorem pell2_eval (n : ℕ) :
    (3 + 2 * Real.sqrt 2) ^ n = ((pell2 n).1 : ℝ) + ((pell2 n).2 : ℝ) * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  induction n with
  | zero => simp [pell2]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [pell2]
    push_cast
    nlinarith

private theorem pell3_eval (n : ℕ) :
    (2 + Real.sqrt 3) ^ n = ((pell3 n).1 : ℝ) + ((pell3 n).2 : ℝ) * Real.sqrt 3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  induction n with
  | zero => simp [pell3]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [pell3]
    push_cast
    nlinarith

private theorem pell2_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (pell2 n).1 ∧ 1 ≤ (pell2 n).2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [pell2]
    | succ m =>
      have ⟨h1, h2⟩ := ih (by omega)
      change 1 ≤ 3 * (pell2 (m + 1)).1 + 4 * (pell2 (m + 1)).2 ∧
        1 ≤ 2 * (pell2 (m + 1)).1 + 3 * (pell2 (m + 1)).2
      omega

private theorem pell3_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (pell3 n).1 ∧ 1 ≤ (pell3 n).2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [pell3]
    | succ m =>
      have ⟨h1, h2⟩ := ih (by omega)
      change 1 ≤ 2 * (pell3 (m + 1)).1 + 3 * (pell3 (m + 1)).2 ∧
        1 ≤ (pell3 (m + 1)).1 + 2 * (pell3 (m + 1)).2
      omega

private theorem not_six_mul_sq_eq_sq : ∀ q p : ℕ, 0 < q → 6 * q ^ 2 ≠ p ^ 2 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hq h
    have hp2 : p % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · exact h0
      · exfalso
        have hodd : (p ^ 2) % 2 = 1 := by
          rw [sq, Nat.mul_mod, h1]
        omega
    have h3 : 3 * q ^ 2 = 2 * (p / 2) ^ 2 := by
      have hp : p = 2 * (p / 2) := by omega
      rw [hp] at h
      ring_nf at h
      omega
    have hq2 : q % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exact h0
      · exfalso
        have hodd : (3 * q ^ 2) % 2 = 1 := by
          rw [sq, Nat.mul_mod, Nat.mul_mod q q, h1]
        omega
    have hq' : 0 < q / 2 := by omega
    have hlt : q / 2 < q := by omega
    apply ih (q / 2) hlt (p / 2) hq'
    have hp : p = 2 * (p / 2) := by omega
    have hqeq : q = 2 * (q / 2) := by omega
    rw [hp, hqeq] at h
    linarith

private theorem eta3434_pos : 0 < eta3434 := by
  unfold eta3434
  apply Real.log_pos
  have h : (0 : ℝ) < Real.sqrt 2 := by positivity
  linarith

private theorem etaZ72_pos : 0 < etaZ72 := by
  unfold etaZ72
  apply Real.log_pos
  have h : (0 : ℝ) < Real.sqrt 3 := by positivity
  linarith

private theorem rapidities_z_indep :
    ∀ m n : ℤ, (m : ℝ) * eta3434 + (n : ℝ) * etaZ72 = 0 → m = 0 ∧ n = 0 := by
  have hnat_contra : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (3 + 2 * Real.sqrt 2) ^ a ≠ (2 + Real.sqrt 3) ^ b := by
    intro a b ha hb heq
    rw [pell2_eval, pell3_eval] at heq
    have ⟨_, hBpos⟩ := pell2_pos ha
    have ⟨_, hDpos⟩ := pell3_pos hb
    set A : ℕ := (pell2 a).1
    set B : ℕ := (pell2 a).2
    set C : ℕ := (pell3 b).1
    set D : ℕ := (pell3 b).2
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have h6sq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    set K : ℤ := (C : ℤ) - (A : ℤ)
    have hlin : (B : ℝ) * Real.sqrt 2 - (D : ℝ) * Real.sqrt 3 = (K : ℝ) := by
      simp only [K]; push_cast; linarith
    have hsq_real :
        (2 * (B : ℝ) * (D : ℝ)) * Real.sqrt 6 =
          2 * (B : ℝ) ^ 2 + 3 * (D : ℝ) ^ 2 - (K : ℝ) ^ 2 := by
      have hsq : ((B : ℝ) * Real.sqrt 2 - (D : ℝ) * Real.sqrt 3) ^ 2 = (K : ℝ) ^ 2 := by
        rw [hlin]
      linear_combination
        -hsq + (B : ℝ) ^ 2 * h2 + (D : ℝ) ^ 2 * h3 - 2 * (B : ℝ) * (D : ℝ) * h6
    set qZ : ℤ := 2 * (B : ℤ) * (D : ℤ)
    set pZ : ℤ := 2 * (B : ℤ) ^ 2 + 3 * (D : ℤ) ^ 2 - K ^ 2
    have hrel : (qZ : ℝ) * Real.sqrt 6 = (pZ : ℝ) := by
      simp only [qZ, pZ]
      push_cast
      exact hsq_real
    have hsq_z_real : (6 : ℝ) * (qZ : ℝ) ^ 2 = (pZ : ℝ) ^ 2 := by
      have h1 : ((qZ : ℝ) * Real.sqrt 6) ^ 2 = (pZ : ℝ) ^ 2 := by rw [hrel]
      nlinarith
    have hsq_z : (6 : ℤ) * qZ ^ 2 = pZ ^ 2 := by exact_mod_cast hsq_z_real
    have hsq_n : 6 * qZ.natAbs ^ 2 = pZ.natAbs ^ 2 := by
      have hcast : ((6 * qZ.natAbs ^ 2 : ℕ) : ℤ) = ((pZ.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs]
        exact hsq_z
      exact_mod_cast hcast
    have hq_pos : 0 < qZ.natAbs := by
      have hq_gt : 0 < qZ := by
        simp only [qZ]
        have : (0 : ℤ) < (B : ℤ) := by omega
        have : (0 : ℤ) < (D : ℤ) := by omega
        nlinarith
      omega
    exact not_six_mul_sq_eq_sq qZ.natAbs pZ.natAbs hq_pos hsq_n
  have hpos_case : ∀ m n : ℤ, 0 < m → (m : ℝ) * eta3434 + (n : ℝ) * etaZ72 ≠ 0 := by
    intro m n hm heq
    have hm_pos : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hm
    have h1 := eta3434_pos
    have h2 := etaZ72_pos
    have hneg_n : 0 < -n := by
      have hnr : (0 : ℝ) < ((-n : ℤ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast hnr
    set a : ℕ := m.toNat
    set b : ℕ := (-n).toNat
    have ha_eq : (a : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm)
    have hb_eq : (b : ℤ) = -n := Int.toNat_of_nonneg (le_of_lt hneg_n)
    have ha_pos : 1 ≤ a := by omega
    have hb_pos : 1 ≤ b := by omega
    have heq_ab : (a : ℝ) * eta3434 = (b : ℝ) * etaZ72 := by
      have hm_r : (m : ℝ) = (a : ℝ) := by exact_mod_cast ha_eq.symm
      have hn_r : (n : ℝ) = -(b : ℝ) := by
        have : n = -(b : ℤ) := by omega
        exact_mod_cast this
      rw [hm_r, hn_r] at heq
      linarith
    have hexp_eq : Real.exp ((a : ℝ) * eta3434) = Real.exp ((b : ℝ) * etaZ72) :=
      congrArg Real.exp heq_ab
    rw [Real.exp_nat_mul, Real.exp_nat_mul, eta3434, etaZ72,
      Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp_eq
    exact hnat_contra a b ha_pos hb_pos hexp_eq
  intro m n heq
  rcases lt_trichotomy m 0 with hm_neg | hm_zero | hm_pos
  · exfalso
    apply hpos_case (-m) (-n) (by omega)
    push_cast
    linarith
  · subst hm_zero
    simp only [Int.cast_zero, zero_mul, zero_add] at heq
    have hn0 : (n : ℝ) = 0 := (mul_eq_zero.mp heq).resolve_right etaZ72_pos.ne'
    exact ⟨rfl, by exact_mod_cast hn0⟩
  · exact absurd heq (hpos_case m n hm_pos)

private theorem kronecker_1d_density :
    ∀ α β : ℝ, 0 < α → 0 < β →
      (∀ m n : ℤ, (m : ℝ) * α + (n : ℝ) * β = 0 → m = 0 ∧ n = 0) →
      ∀ x ε : ℝ, 0 < ε → ∃ m n : ℤ, |(m : ℝ) * α + (n : ℝ) * β - x| < ε := by
  intro α β hα hβ hindep x ε hε
  have hirr : ∀ (k : ℕ), 1 ≤ k → ∀ (j : ℤ), (k : ℝ) * (α / β) ≠ (j : ℝ) := by
    intro k hk j heq
    have hmul : (k : ℝ) * α + ((-j : ℤ) : ℝ) * β = 0 := by
      have h1 : (k : ℝ) * α = (j : ℝ) * β := by
        have h2 : ((k : ℝ) * α) / β = (j : ℝ) := by simpa [mul_div_assoc] using heq
        exact (div_eq_iff hβ.ne').mp h2
      push_cast
      linarith
    have hk0 : ((k : ℤ) : ℝ) * α + ((-j : ℤ) : ℝ) * β = 0 := by simpa using hmul
    have ⟨hkz, _⟩ := hindep (k : ℤ) (-j) hk0
    omega
  set q : ℤ := ⌊x / β⌋
  set y : ℝ := Int.fract (x / β)
  have hδ : 0 < ε / β := by positivity
  obtain ⟨m_nat, k_int, hmk⟩ :=
    kronecker_dense_nat hirr y (Int.fract_nonneg _) (Int.fract_lt_one _) hδ
  refine ⟨(m_nat : ℤ), q - k_int, ?_⟩
  have hx : x = ((q : ℝ) + y) * β := by
    have hf : x / β = (q : ℝ) + y := by
      simp only [y, Int.fract, q]
      ring
    exact (div_eq_iff hβ.ne').mp hf
  have hdiff :
      ((m_nat : ℤ) : ℝ) * α + ((q - k_int : ℤ) : ℝ) * β - x =
        ((m_nat : ℝ) * (α / β) - (k_int : ℝ) - y) * β := by
    rw [hx]
    push_cast
    field_simp [hβ.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos hβ]
  calc
    |(m_nat : ℝ) * (α / β) - (k_int : ℝ) - y| * β < (ε / β) * β := by gcongr
    _ = ε := div_mul_cancel₀ ε hβ.ne'

/-- Exact subring `ℤ[√2, √3][1/5] ⊂ ℝ` containing all four `SO⁺(3, 1)` algebraic generators. -/
def MemZSqrt2Sqrt3Div5 (r : ℝ) : Prop :=
  ∃ (a b c d : ℤ) (k : ℕ),
    r = ((a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 + (d : ℝ) * Real.sqrt 6) /
      (5 : ℝ) ^ k

private theorem memZSqrt2Sqrt3Div5_zero : MemZSqrt2Sqrt3Div5 0 :=
  ⟨0, 0, 0, 0, 0, by simp⟩

private theorem memZSqrt2Sqrt3Div5_one : MemZSqrt2Sqrt3Div5 1 :=
  ⟨1, 0, 0, 0, 0, by simp⟩

private theorem memZSqrt2Sqrt3Div5_add {x y : ℝ}
    (hx : MemZSqrt2Sqrt3Div5 x) (hy : MemZSqrt2Sqrt3Div5 y) :
    MemZSqrt2Sqrt3Div5 (x + y) := by
  rcases hx with ⟨a1, b1, c1, d1, k1, rfl⟩
  rcases hy with ⟨a2, b2, c2, d2, k2, rfl⟩
  refine ⟨a1 * 5 ^ k2 + a2 * 5 ^ k1, b1 * 5 ^ k2 + b2 * 5 ^ k1,
    c1 * 5 ^ k2 + c2 * 5 ^ k1, d1 * 5 ^ k2 + d2 * 5 ^ k1, k1 + k2, ?_⟩
  have h51 : (5 : ℝ) ^ k1 ≠ 0 := by positivity
  have h52 : (5 : ℝ) ^ k2 ≠ 0 := by positivity
  rw [pow_add]
  push_cast
  field_simp [h51, h52]
  ring

private theorem memZSqrt2Sqrt3Div5_mul {x y : ℝ}
    (hx : MemZSqrt2Sqrt3Div5 x) (hy : MemZSqrt2Sqrt3Div5 y) :
    MemZSqrt2Sqrt3Div5 (x * y) := by
  rcases hx with ⟨a1, b1, c1, d1, k1, rfl⟩
  rcases hy with ⟨a2, b2, c2, d2, k2, rfl⟩
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h6sq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← h6, ← mul_assoc, h2]
  have h36 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
    rw [← h6]
    linear_combination Real.sqrt 2 * h3
  refine ⟨a1 * a2 + 2 * b1 * b2 + 3 * c1 * c2 + 6 * d1 * d2,
    a1 * b2 + b1 * a2 + 3 * c1 * d2 + 3 * d1 * c2,
    a1 * c2 + c1 * a2 + 2 * b1 * d2 + 2 * d1 * b2,
    a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2, k1 + k2, ?_⟩
  have h51 : (5 : ℝ) ^ k1 ≠ 0 := by positivity
  have h52 : (5 : ℝ) ^ k2 ≠ 0 := by positivity
  rw [pow_add]
  push_cast
  field_simp [h51, h52]
  linear_combination
    ((b1 : ℝ) * (b2 : ℝ)) * h2 +
    ((c1 : ℝ) * (c2 : ℝ)) * h3 +
    ((d1 : ℝ) * (d2 : ℝ)) * h6sq +
    ((b1 : ℝ) * (c2 : ℝ) + (c1 : ℝ) * (b2 : ℝ)) * h6 +
    ((b1 : ℝ) * (d2 : ℝ) + (d1 : ℝ) * (b2 : ℝ)) * h26 +
    ((c1 : ℝ) * (d2 : ℝ) + (d1 : ℝ) * (c2 : ℝ)) * h36

private theorem memZSqrt2Sqrt3Div5_neg {x : ℝ} (hx : MemZSqrt2Sqrt3Div5 x) :
    MemZSqrt2Sqrt3Div5 (-x) := by
  rcases hx with ⟨a, b, c, d, k, rfl⟩
  refine ⟨-a, -b, -c, -d, k, ?_⟩
  push_cast
  ring

private theorem memZSqrt2Sqrt3Div5_mat_mul {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, MemZSqrt2Sqrt3Div5 (A i j)) (hB : ∀ i j, MemZSqrt2Sqrt3Div5 (B i j)) :
    ∀ i j, MemZSqrt2Sqrt3Div5 ((A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  exact memZSqrt2Sqrt3Div5_add
    (memZSqrt2Sqrt3Div5_add
      (memZSqrt2Sqrt3Div5_add
        (memZSqrt2Sqrt3Div5_mul (hA i 0) (hB 0 j))
        (memZSqrt2Sqrt3Div5_mul (hA i 1) (hB 1 j)))
      (memZSqrt2Sqrt3Div5_mul (hA i 2) (hB 2 j)))
    (memZSqrt2Sqrt3Div5_mul (hA i 3) (hB 3 j))

/-- Embedded Hurwitz `z`-rotation generator `embedSO3 hurwitzRz ∈ SO⁺(3, 1)`. -/
def lorentzGenRz : ProperOrthochronousLorentz31 :=
  embedSO3Lorentz hurwitzRz

/-- Embedded Hurwitz `x`-rotation generator `embedSO3 hurwitzRx ∈ SO⁺(3, 1)`. -/
def lorentzGenRx : ProperOrthochronousLorentz31 :=
  embedSO3Lorentz hurwitzRx

/-- `{3, 4, 3, 4}` algebraic Coxeter boost generator `B_x(log(3 + 2√2)) ∈ SO⁺(3, 1)`. -/
def lorentzGenBoost3434 : ProperOrthochronousLorentz31 :=
  lorentzBoost31Elem eta3434

/-- Second `ℤ[ζ₇₂]` algebraic boost generator `B_x(log(2 + √3)) ∈ SO⁺(3, 1)`. -/
def lorentzGenBoostZ72 : ProperOrthochronousLorentz31 :=
  lorentzBoost31Elem etaZ72

private theorem lorentzGens_mem_ring :
    (∀ i j, MemZSqrt2Sqrt3Div5 (lorentzGenRz.val i j)) ∧
    (∀ i j, MemZSqrt2Sqrt3Div5 (lorentzGenRx.val i j)) ∧
    (∀ i j, MemZSqrt2Sqrt3Div5 (lorentzGenBoost3434.val i j)) ∧
    (∀ i j, MemZSqrt2Sqrt3Div5 (lorentzGenBoostZ72.val i j)) := by
  have h0 : MemZSqrt2Sqrt3Div5 0 := memZSqrt2Sqrt3Div5_zero
  have h1 : MemZSqrt2Sqrt3Div5 1 := memZSqrt2Sqrt3Div5_one
  have h35 : MemZSqrt2Sqrt3Div5 ((3 : ℝ) / 5) := ⟨3, 0, 0, 0, 1, by norm_num⟩
  have h45 : MemZSqrt2Sqrt3Div5 ((4 : ℝ) / 5) := ⟨4, 0, 0, 0, 1, by norm_num⟩
  have hm45 : MemZSqrt2Sqrt3Div5 (-((4 : ℝ) / 5)) := ⟨-4, 0, 0, 0, 1, by norm_num⟩
  have h3 : MemZSqrt2Sqrt3Div5 3 := ⟨3, 0, 0, 0, 0, by norm_num⟩
  have h2 : MemZSqrt2Sqrt3Div5 2 := ⟨2, 0, 0, 0, 0, by norm_num⟩
  have h2s2 : MemZSqrt2Sqrt3Div5 (2 * Real.sqrt 2) := ⟨0, 2, 0, 0, 0, by simp⟩
  have hs3 : MemZSqrt2Sqrt3Div5 (Real.sqrt 3) := ⟨0, 0, 1, 0, 0, by simp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentzGenRz, embedSO3Lorentz, embedSO3Mat, hurwitzRz, hurwitzRzMat,
        h0, h1, h35, h45, hm45]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentzGenRx, embedSO3Lorentz, embedSO3Mat, hurwitzRx, hurwitzRxMat,
        h0, h1, h35, h45, hm45]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentzGenBoost3434, lorentzBoost31Elem, lorentzBoost31,
        cosh_sinh_eta3434.1, cosh_sinh_eta3434.2, h0, h1, h3, h2s2]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentzGenBoostZ72, lorentzBoost31Elem, lorentzBoost31,
        cosh_sinh_etaZ72.1, cosh_sinh_etaZ72.2, h0, h1, h2, hs3]

private theorem lorentz31_closure_mem_ring {W : ProperOrthochronousLorentz31}
    (hW : W ∈ Subgroup.closure
      ({lorentzGenRz, lorentzGenRx, lorentzGenBoost3434, lorentzGenBoostZ72} :
        Set ProperOrthochronousLorentz31)) :
    ∀ i j : Fin 4, MemZSqrt2Sqrt3Div5 (W.val i j) := by
  have heta : ∀ i j : Fin 4, MemZSqrt2Sqrt3Div5 (eta31 i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [eta31, memZSqrt2Sqrt3Div5_zero, memZSqrt2Sqrt3Div5_one,
        memZSqrt2Sqrt3Div5_neg memZSqrt2Sqrt3Div5_one]
  refine Subgroup.closure_induction
    (p := fun A _ => ∀ i j : Fin 4, MemZSqrt2Sqrt3Div5 (A.val i j))
    ?_ ?_ ?_ ?_ hW
  · intro g hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact lorentzGens_mem_ring.1
    · exact lorentzGens_mem_ring.2.1
    · exact lorentzGens_mem_ring.2.2.1
    · exact lorentzGens_mem_ring.2.2.2
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentz31_one_val, memZSqrt2Sqrt3Div5_zero, memZSqrt2Sqrt3Div5_one]
  · intro x y _ _ hx hy
    exact memZSqrt2Sqrt3Div5_mat_mul hx hy
  · intro x _ hx
    change ∀ i j, MemZSqrt2Sqrt3Div5 ((eta31 * x.valᵀ * eta31) i j)
    exact memZSqrt2Sqrt3Div5_mat_mul
      (memZSqrt2Sqrt3Div5_mat_mul heta (fun i j => hx j i)) heta

private theorem abs_exp_sub_one_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp t - 1| ≤ 2 * |t| := by
  rw [abs_le] at ht
  by_cases h0 : 0 ≤ t
  · have hge : 1 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h1mt_pos : 0 < 1 - t := by linarith
    have hinv_le : 1 - t ≤ (Real.exp t)⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-t)]
    have hexp_le : Real.exp t ≤ (1 - t)⁻¹ := by
      have h1 := one_div_le_one_div_of_le h1mt_pos hinv_le
      simpa using h1
    have hdiff : (1 - t)⁻¹ - 1 ≤ 2 * t := by
      rw [inv_eq_one_div, div_sub_one h1mt_pos.ne']
      rw [div_le_iff₀ h1mt_pos]
      nlinarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
    linarith
  · have hlt : t < 0 := lt_of_not_ge h0
    have hle1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr hlt.le
    have hge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    rw [abs_of_nonpos (by linarith), abs_of_neg hlt]
    linarith

private theorem frobenius_lorentzBoost31_sub_le {x y : ℝ} (hxy : |x - y| ≤ 1 / 2) :
    ‖lorentzBoost31 x - lorentzBoost31 y‖ ≤ 4 * Real.cosh y * |x - y| := by
  have hpos_e : 0 < Real.exp y := Real.exp_pos y
  have hpos_en : 0 < Real.exp (-y) := Real.exp_pos (-y)
  have hexp_p : |Real.exp x - Real.exp y| ≤ 2 * Real.exp y * |x - y| := by
    have hfac : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hfac, abs_mul, abs_of_pos hpos_e]
    have hb := abs_exp_sub_one_le hxy
    nlinarith
  have hexp_n : |Real.exp (-x) - Real.exp (-y)| ≤ 2 * Real.exp (-y) * |x - y| := by
    have hfac : Real.exp (-x) - Real.exp (-y) = Real.exp (-y) * (Real.exp (-(x - y)) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have harg : -y + -(x - y) = -x := by ring
      rw [harg]
    rw [hfac, abs_mul, abs_of_pos hpos_en]
    have hb : |Real.exp (-(x - y)) - 1| ≤ 2 * |-(x - y)| :=
      abs_exp_sub_one_le (by rw [abs_neg]; exact hxy)
    rw [abs_neg] at hb
    nlinarith
  have hcosh_diff : |Real.cosh x - Real.cosh y| ≤ 2 * Real.cosh y * |x - y| := by
    have hrew : Real.cosh x - Real.cosh y =
        ((Real.exp x - Real.exp y) + (Real.exp (-x) - Real.exp (-y))) / 2 := by
      rw [Real.cosh_eq, Real.cosh_eq]; ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le (Real.exp x - Real.exp y) (Real.exp (-x) - Real.exp (-y))
    rw [Real.cosh_eq]
    linarith
  have hsinh_diff : |Real.sinh x - Real.sinh y| ≤ 2 * Real.cosh y * |x - y| := by
    have hrew : Real.sinh x - Real.sinh y =
        ((Real.exp x - Real.exp y) - (Real.exp (-x) - Real.exp (-y))) / 2 := by
      rw [Real.sinh_eq, Real.sinh_eq]; ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub (Real.exp x - Real.exp y) (Real.exp (-x) - Real.exp (-y))
    rw [Real.cosh_eq]
    linarith
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum :
      (∑ i : Fin 4, ∑ j : Fin 4, ‖(lorentzBoost31 x - lorentzBoost31 y) i j‖ ^ (2 : ℝ)) =
      2 * ((Real.cosh x - Real.cosh y) ^ 2 + (Real.sinh x - Real.sinh y) ^ 2) := by
    simp [Fin.sum_univ_four, lorentzBoost31]
    ring
  rw [hsum]
  have hcy_pos : 0 < Real.cosh y := Real.cosh_pos y
  have hbound_nn : 0 ≤ 2 * Real.cosh y * |x - y| := by positivity
  have hsq1 : (Real.cosh x - Real.cosh y) ^ 2 ≤ (2 * Real.cosh y * |x - y|) ^ 2 := by
    rw [← sq_abs (Real.cosh x - Real.cosh y)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.cosh x - Real.cosh y)]) hcosh_diff
  have hsq2 : (Real.sinh x - Real.sinh y) ^ 2 ≤ (2 * Real.cosh y * |x - y|) ^ 2 := by
    rw [← sq_abs (Real.sinh x - Real.sinh y)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sinh x - Real.sinh y)]) hsinh_diff
  have htot :
      2 * ((Real.cosh x - Real.cosh y) ^ 2 + (Real.sinh x - Real.sinh y) ^ 2) ≤
        (4 * Real.cosh y * |x - y|) ^ 2 := by
    nlinarith
  calc
    Real.sqrt (2 * ((Real.cosh x - Real.cosh y) ^ 2 + (Real.sinh x - Real.sinh y) ^ 2))
        ≤ Real.sqrt ((4 * Real.cosh y * |x - y|) ^ 2) := Real.sqrt_le_sqrt htot
    _ = 4 * Real.cosh y * |x - y| := Real.sqrt_sq (by positivity)

private theorem frobenius_lorentzBoost31 (η : ℝ) :
    ‖lorentzBoost31 η‖ = 2 * Real.cosh η := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum :
      (∑ i : Fin 4, ∑ j : Fin 4, ‖lorentzBoost31 η i j‖ ^ (2 : ℝ)) =
      (2 * Real.cosh η) ^ 2 := by
    have hcs : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
    simp [Fin.sum_univ_four, lorentzBoost31]
    nlinarith
  rw [hsum, Real.sqrt_sq (by positivity)]

private theorem frobenius_embedSO3_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖embedSO3Mat A - embedSO3Mat B‖ = ‖A - B‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  simp [embedSO3Mat, Fin.sum_univ_four, Fin.sum_univ_three]

private theorem frobenius_embedSO3_le (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖embedSO3Mat R.1‖ ≤ 2 := by
  have horth : (embedSO3Mat R.1)ᵀ * embedSO3Mat R.1 = 1 := by
    have hR : R.1ᵀ * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.prop.1
    rw [embedSO3Mat_transpose, ← embedSO3Mat_mul, hR, embedSO3Mat_one]
  exact frobenius_norm_orth4_le _ horth

private theorem embedSO3Lorentz_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    embedSO3Lorentz (R₁ * R₂) = embedSO3Lorentz R₁ * embedSO3Lorentz R₂ :=
  lorentz31_ext (embedSO3Mat_mul R₁.1 R₂.1)

private theorem embedSO3Lorentz_pow (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (n : ℕ) :
    embedSO3Lorentz (R ^ n) = embedSO3Lorentz R ^ n := by
  induction n with
  | zero =>
    apply lorentz31_ext
    simp [embedSO3Lorentz, embedSO3Mat_one, lorentz31_one_val]
  | succ k ih =>
    rw [pow_succ, pow_succ, embedSO3Lorentz_mul, ih]

/-- **Headline Theorem 3 (Cartan `K A K` Decomposition, Algebraic Rapidity Independence,
Kronecker 1D Density, and Full 6D Density of 4 Algebraic Matrices in `SO⁺(3, 1)`):**
1. Every `Λ ∈ SO⁺(3, 1)` admits an exact Cartan `K A K` polar decomposition
   `Λ = embedSO3Mat R₁ * lorentzBoost31 η * embedSO3Mat R₂`;
2. The `{3, 4, 3, 4}` Coxeter rapidity `η₁ = log(3 + 2√2)` (`cosh = 3, sinh = 2√2`) and the
   `ℤ[ζ₇₂]` rapidity `η₂ = log(2 + √3)` (`cosh = 2, sinh = √3`) are strictly `ℤ`-linearly
   independent (`m η₁ + n η₂ = 0 → m = 0 ∧ n = 0`);
3. General Kronecker 1D density holds for any `ℤ`-independent positive reals `α, β`;
4. All four generators `{lorentzGenRz, lorentzGenRx, lorentzGenBoost3434, lorentzGenBoostZ72}`
   and every element of the subgroup they generate have entries in `ℤ[√2, √3][1/5]`;
5. The 4-generator subgroup `⟨lorentzGenRz, lorentzGenRx, lorentzGenBoost3434, lorentzGenBoostZ72⟩`
   is topologically dense in the entire 6-dimensional continuous proper orthochronous Lorentz group
   `SO⁺(3, 1)` under both the Frobenius norm and entrywise uniform error. -/
theorem thm_finite_cyclotomic_matrices_dense_in_so31_lorentz :
    (∀ Λ : ProperOrthochronousLorentz31,
      ∃ (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (η : ℝ),
        Λ.val = embedSO3Mat R₁.1 * lorentzBoost31 η * embedSO3Mat R₂.1) ∧
    (Real.cosh eta3434 = 3 ∧ Real.sinh eta3434 = 2 * Real.sqrt 2) ∧
    (Real.cosh etaZ72 = 2 ∧ Real.sinh etaZ72 = Real.sqrt 3) ∧
    (∀ m n : ℤ, (m : ℝ) * eta3434 + (n : ℝ) * etaZ72 = 0 → m = 0 ∧ n = 0) ∧
    (∀ α β : ℝ, 0 < α → 0 < β →
      (∀ m n : ℤ, (m : ℝ) * α + (n : ℝ) * β = 0 → m = 0 ∧ n = 0) →
      ∀ x ε : ℝ, 0 < ε → ∃ m n : ℤ, |(m : ℝ) * α + (n : ℝ) * β - x| < ε) ∧
    (∀ g ∈ ({lorentzGenRz, lorentzGenRx, lorentzGenBoost3434, lorentzGenBoostZ72} :
        Set ProperOrthochronousLorentz31),
      ∀ i j : Fin 4, MemZSqrt2Sqrt3Div5 (g.val i j)) ∧
    (∀ (Λ : ProperOrthochronousLorentz31) (ε : ℝ), 0 < ε →
      ∃ a₁ b₁ c₁ m n a₂ b₂ c₂ : ℤ,
        let W : ProperOrthochronousLorentz31 :=
          lorentzGenRz ^ a₁ * lorentzGenRx ^ b₁ * lorentzGenRz ^ c₁ *
          lorentzGenBoost3434 ^ m * lorentzGenBoostZ72 ^ n *
          lorentzGenRz ^ a₂ * lorentzGenRx ^ b₂ * lorentzGenRz ^ c₂
        W ∈ Subgroup.closure
            ({lorentzGenRz, lorentzGenRx, lorentzGenBoost3434, lorentzGenBoostZ72} :
              Set ProperOrthochronousLorentz31) ∧
        (∀ i j : Fin 4, MemZSqrt2Sqrt3Div5 (W.val i j)) ∧
        ‖W.val - Λ.val‖ < ε ∧
        ∀ i j : Fin 4, |W.val i j - Λ.val i j| < ε) := by
  refine ⟨cartan_kak_so31, cosh_sinh_eta3434, cosh_sinh_etaZ72, rapidities_z_indep,
    kronecker_1d_density, ?_, ?_⟩
  · intro g hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact lorentzGens_mem_ring.1
    · exact lorentzGens_mem_ring.2.1
    · exact lorentzGens_mem_ring.2.2.1
    · exact lorentzGens_mem_ring.2.2.2
  · intro Λ ε hε
    obtain ⟨R₁, R₂, η, hΛ⟩ := cartan_kak_so31 Λ
    set C : ℝ := Real.cosh η
    have hC_pos : 0 < C := Real.cosh_pos η
    have hδ1 : 0 < ε / (24 * C) := by positivity
    have hδ2 : 0 < ε / (12 * C) := by positivity
    have hδA : 0 < min (1 / 2) (ε / (48 * C)) := lt_min (by norm_num) (by positivity)
    obtain ⟨a₁, b₁, c₁, hK1⟩ := hurwitz_so3_three_factor_dense R₁ hδ1
    obtain ⟨a₂, b₂, c₂, hK2⟩ := hurwitz_so3_three_factor_dense R₂ hδ2
    obtain ⟨m, n, hmn⟩ := kronecker_1d_density eta3434 etaZ72 eta3434_pos etaZ72_pos
      rapidities_z_indep η (min (1 / 2) (ε / (48 * C))) hδA
    refine ⟨(a₁ : ℤ), (b₁ : ℤ), (c₁ : ℤ), m, n, (a₂ : ℤ), (b₂ : ℤ), (c₂ : ℤ), ?_⟩
    dsimp only
    set S : Set ProperOrthochronousLorentz31 :=
      {lorentzGenRz, lorentzGenRx, lorentzGenBoost3434, lorentzGenBoostZ72}
    set W : ProperOrthochronousLorentz31 :=
      lorentzGenRz ^ (a₁ : ℤ) * lorentzGenRx ^ (b₁ : ℤ) * lorentzGenRz ^ (c₁ : ℤ) *
      lorentzGenBoost3434 ^ m * lorentzGenBoostZ72 ^ n *
      lorentzGenRz ^ (a₂ : ℤ) * lorentzGenRx ^ (b₂ : ℤ) * lorentzGenRz ^ (c₂ : ℤ)
    have hmem : W ∈ Subgroup.closure S := by
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S])) _
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S])) _
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S])) _
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S])) _
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S])) _
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S])) _
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S])) _
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S])) _
    have hring : ∀ i j : Fin 4, MemZSqrt2Sqrt3Div5 (W.val i j) :=
      lorentz31_closure_mem_ring hmem
    let U₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      hurwitzRz ^ a₁ * hurwitzRx ^ b₁ * hurwitzRz ^ c₁
    let U₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      hurwitzRz ^ a₂ * hurwitzRx ^ b₂ * hurwitzRz ^ c₂
    set η' : ℝ := (m : ℝ) * eta3434 + (n : ℝ) * etaZ72
    have hW_eq : W.val = embedSO3Mat U₁.1 * lorentzBoost31 η' * embedSO3Mat U₂.1 := by
      have hU1 :
          lorentzGenRz ^ (a₁ : ℤ) * lorentzGenRx ^ (b₁ : ℤ) * lorentzGenRz ^ (c₁ : ℤ) =
            embedSO3Lorentz U₁ := by
        simp only [zpow_natCast, U₁, lorentzGenRz, lorentzGenRx,
          embedSO3Lorentz_mul, embedSO3Lorentz_pow]
      have hU2 :
          lorentzGenRz ^ (a₂ : ℤ) * lorentzGenRx ^ (b₂ : ℤ) * lorentzGenRz ^ (c₂ : ℤ) =
            embedSO3Lorentz U₂ := by
        simp only [zpow_natCast, U₂, lorentzGenRz, lorentzGenRx,
          embedSO3Lorentz_mul, embedSO3Lorentz_pow]
      have hB :
          lorentzGenBoost3434 ^ m * lorentzGenBoostZ72 ^ n = lorentzBoost31Elem η' := by
        simp only [lorentzGenBoost3434, lorentzGenBoostZ72, lorentzBoost31Elem_zpow,
          lorentzBoost31Elem_mul, η']
      have hW_grp : W = embedSO3Lorentz U₁ * lorentzBoost31Elem η' * embedSO3Lorentz U₂ := by
        calc
          W = (lorentzGenRz ^ (a₁ : ℤ) * lorentzGenRx ^ (b₁ : ℤ) * lorentzGenRz ^ (c₁ : ℤ)) *
                (lorentzGenBoost3434 ^ m * lorentzGenBoostZ72 ^ n) *
                (lorentzGenRz ^ (a₂ : ℤ) * lorentzGenRx ^ (b₂ : ℤ) * lorentzGenRz ^ (c₂ : ℤ)) := by
            simp only [W, mul_assoc]
          _ = embedSO3Lorentz U₁ * lorentzBoost31Elem η' * embedSO3Lorentz U₂ := by
            rw [hU1, hB, hU2]
      rw [hW_grp]
      rfl
    have hη_half : |η' - η| ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hmn (min_le_left _ _))
    have hη_eps : |η' - η| < ε / (48 * C) := lt_of_lt_of_le hmn (min_le_right _ _)
    have hA_diff : ‖lorentzBoost31 η' - lorentzBoost31 η‖ < ε / 12 := by
      calc
        ‖lorentzBoost31 η' - lorentzBoost31 η‖ ≤ 4 * C * |η' - η| :=
          frobenius_lorentzBoost31_sub_le hη_half
        _ < 4 * C * (ε / (48 * C)) := by gcongr
        _ = ε / 12 := by field_simp [hC_pos.ne']; ring
    have hA'_le : ‖lorentzBoost31 η'‖ ≤ 4 * C := by
      have htri : ‖lorentzBoost31 η'‖ ≤
          ‖lorentzBoost31 η' - lorentzBoost31 η‖ + ‖lorentzBoost31 η‖ := by
        have h := norm_add_le (lorentzBoost31 η' - lorentzBoost31 η) (lorentzBoost31 η)
        simpa [sub_add_cancel] using h
      have hdiff_le : ‖lorentzBoost31 η' - lorentzBoost31 η‖ ≤ 2 * C := by
        calc
          ‖lorentzBoost31 η' - lorentzBoost31 η‖ ≤ 4 * C * |η' - η| :=
            frobenius_lorentzBoost31_sub_le hη_half
          _ ≤ 4 * C * (1 / 2) := by gcongr
          _ = 2 * C := by ring
      have hA_eq : ‖lorentzBoost31 η‖ = 2 * C := frobenius_lorentzBoost31 η
      linarith
    have hA_le : ‖lorentzBoost31 η‖ ≤ 2 * C := le_of_eq (frobenius_lorentzBoost31 η)
    have hK1_le : ‖embedSO3Mat U₁.1 - embedSO3Mat R₁.1‖ < ε / (24 * C) := by
      rw [frobenius_embedSO3_sub]; exact hK1
    have hK2_le : ‖embedSO3Mat U₂.1 - embedSO3Mat R₂.1‖ < ε / (12 * C) := by
      rw [frobenius_embedSO3_sub]; exact hK2
    have hU2_norm : ‖embedSO3Mat U₂.1‖ ≤ 2 := frobenius_embedSO3_le U₂
    have hR1_norm : ‖embedSO3Mat R₁.1‖ ≤ 2 := frobenius_embedSO3_le R₁
    set K1' : Matrix (Fin 4) (Fin 4) ℝ := embedSO3Mat U₁.1
    set K2' : Matrix (Fin 4) (Fin 4) ℝ := embedSO3Mat U₂.1
    set K1 : Matrix (Fin 4) (Fin 4) ℝ := embedSO3Mat R₁.1
    set K2 : Matrix (Fin 4) (Fin 4) ℝ := embedSO3Mat R₂.1
    set A' : Matrix (Fin 4) (Fin 4) ℝ := lorentzBoost31 η'
    set A : Matrix (Fin 4) (Fin 4) ℝ := lorentzBoost31 η
    have hdist : ‖W.val - Λ.val‖ < ε := by
      rw [hW_eq, hΛ]
      have hsplit :
          K1' * A' * K2' - K1 * A * K2 =
            ((K1' - K1) * A' * K2') + (K1 * (A' - A) * K2') + (K1 * A * (K2' - K2)) := by
        noncomm_ring
      change ‖K1' * A' * K2' - K1 * A * K2‖ < ε
      rw [hsplit]
      have ht1 : ‖(K1' - K1) * A' * K2'‖ < ε / 3 := by
        calc
          ‖(K1' - K1) * A' * K2'‖ ≤ ‖(K1' - K1) * A'‖ * ‖K2'‖ := norm_mul_le _ _
          _ ≤ (‖K1' - K1‖ * ‖A'‖) * ‖K2'‖ := by gcongr; exact norm_mul_le _ _
          _ ≤ (‖K1' - K1‖ * (4 * C)) * 2 := by gcongr
          _ = 8 * C * ‖K1' - K1‖ := by ring
          _ < 8 * C * (ε / (24 * C)) := by gcongr
          _ = ε / 3 := by field_simp [hC_pos.ne']; ring
      have ht2 : ‖K1 * (A' - A) * K2'‖ < ε / 3 := by
        calc
          ‖K1 * (A' - A) * K2'‖ ≤ ‖K1 * (A' - A)‖ * ‖K2'‖ := norm_mul_le _ _
          _ ≤ (‖K1‖ * ‖A' - A‖) * ‖K2'‖ := by gcongr; exact norm_mul_le _ _
          _ ≤ (2 * ‖A' - A‖) * 2 := by gcongr
          _ = 4 * ‖A' - A‖ := by ring
          _ < 4 * (ε / 12) := by linarith
          _ = ε / 3 := by ring
      have ht3 : ‖K1 * A * (K2' - K2)‖ < ε / 3 := by
        calc
          ‖K1 * A * (K2' - K2)‖ ≤ ‖K1 * A‖ * ‖K2' - K2‖ := norm_mul_le _ _
          _ ≤ (‖K1‖ * ‖A‖) * ‖K2' - K2‖ := by gcongr; exact norm_mul_le _ _
          _ ≤ (2 * (2 * C)) * ‖K2' - K2‖ := by gcongr
          _ = 4 * C * ‖K2' - K2‖ := by ring
          _ < 4 * C * (ε / (12 * C)) := by gcongr
          _ = ε / 3 := by field_simp [hC_pos.ne']; ring
      calc
        ‖(K1' - K1) * A' * K2' + K1 * (A' - A) * K2' + K1 * A * (K2' - K2)‖
            ≤ ‖(K1' - K1) * A' * K2' + K1 * (A' - A) * K2'‖ + ‖K1 * A * (K2' - K2)‖ :=
          norm_add_le _ _
        _ ≤ (‖(K1' - K1) * A' * K2'‖ + ‖K1 * (A' - A) * K2'‖) + ‖K1 * A * (K2' - K2)‖ := by
          gcongr; exact norm_add_le _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    refine ⟨hmem, hring, hdist, fun i j => ?_⟩
    exact lt_of_le_of_lt (frobenius_entry_abs_le (W.val - Λ.val) i j) hdist

end

/-! ## Section 4: Ternary Weight-2 Root Unification (`A₃, D₄, A₄, D₅`) and `Spin(10)` Exterior Lattice -/

/-- Balanced ternary vector of length `n`, encoded by `Fin 3` (`0 ↦ -1, 1 ↦ 0, 2 ↦ +1`). -/
abbrev TernaryVec (n : ℕ) := Fin n → Fin 3

/-- Signed integer value of a balanced ternary digit (`0 ↦ -1, 1 ↦ 0, 2 ↦ +1`). -/
def tritVal : Fin 3 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 1

/-- Hamming weight (number of nonzero entries) of a balanced ternary vector. -/
def hammingWeight (n : ℕ) (x : TernaryVec n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => tritVal (x i) ≠ 0).card

/-- Coordinate sum `∑ i, tritVal (x i)` of a balanced ternary vector. -/
def coordSum (n : ℕ) (x : TernaryVec n) : ℤ :=
  ∑ i : Fin n, tritVal (x i)

/-- Squared Euclidean norm `∑ i, (tritVal (x i))²` of a balanced ternary vector. -/
def ternaryNormSq (n : ℕ) (x : TernaryVec n) : ℤ :=
  ∑ i : Fin n, tritVal (x i) ^ 2

/-- Zero-padding embedding `TernaryVec 4 ↪ TernaryVec 5` appending a `0`-trit (`1 : Fin 3`). -/
def zeroPad45 (x : TernaryVec 4) : TernaryVec 5 :=
  ![x 0, x 1, x 2, x 3, (1 : Fin 3)]

/-- `A₃` roots (`SU(4)` Pati-Salam): length-4 balanced ternary vectors of weight 2 and sum 0. -/
def rootsA3 : Finset (TernaryVec 4) :=
  Finset.univ.filter fun x => hammingWeight 4 x = 2 ∧ coordSum 4 x = 0

/-- `D₄` roots (24-cell / `Spin(8)`): length-4 balanced ternary vectors of weight 2. -/
def rootsD4 : Finset (TernaryVec 4) :=
  Finset.univ.filter fun x => hammingWeight 4 x = 2

/-- `A₄` roots (`SU(5)` / directed edges of `K₅`): length-5 weight-2 zero-sum ternary vectors. -/
def rootsA4 : Finset (TernaryVec 5) :=
  Finset.univ.filter fun x => hammingWeight 5 x = 2 ∧ coordSum 5 x = 0

/-- `D₅` roots (`Spin(10)`): length-5 balanced ternary vectors of weight 2. -/
def rootsD5 : Finset (TernaryVec 5) :=
  Finset.univ.filter fun x => hammingWeight 5 x = 2

/-- Zero-padded image of `A₃` inside `TernaryVec 5`. -/
def rootsA3In5 : Finset (TernaryVec 5) :=
  rootsA3.image zeroPad45

/-- Zero-padded image of `D₄` inside `TernaryVec 5`. -/
def rootsD4In5 : Finset (TernaryVec 5) :=
  rootsD4.image zeroPad45

/-- Directed edges `{(i, j) | i ≠ j}` of the complete graph `K₅`. -/
def directedEdgesK5 : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun e => e.1 ≠ e.2

/-- Canonical root vector `e_i - e_j` of a directed edge `(i, j)` of `K₅`. -/
def dirEdgeToA4 (e : Fin 5 × Fin 5) : TernaryVec 5 :=
  fun k => if k = e.1 then (2 : Fin 3) else if k = e.2 then (0 : Fin 3) else (1 : Fin 3)

/-- Full exterior-algebra basis / 4-simplex `K₅` face lattice `Λ• ℂ⁵ = 𝒫(Fin 5)`. -/
def exteriorBasis5 : Finset (Finset (Fin 5)) :=
  Finset.powerset (Finset.univ : Finset (Fin 5))

/-- Degree-`k` exterior-algebra basis `Λ^k ℂ⁵`. -/
def exteriorGrade5 (k : ℕ) : Finset (Finset (Fin 5)) :=
  exteriorBasis5.filter fun s => s.card = k

/-- Even-degree exterior-algebra basis `Λ^{even} ℂ⁵` (`16_L` chiral spinor of `Spin(10)`). -/
def exteriorEven5 : Finset (Finset (Fin 5)) :=
  exteriorBasis5.filter fun s => Even s.card

/-- Odd-degree exterior-algebra basis `Λ^{odd} ℂ⁵` (`16_R` anti-chiral spinor of `Spin(10)`). -/
def exteriorOdd5 : Finset (Finset (Fin 5)) :=
  exteriorBasis5.filter fun s => Odd s.card

/-- Even-degree exterior-algebra basis `Λ^{even} ℂ⁴` (`8_s` half-spinor of `Spin(8)`). -/
def exteriorEven4 : Finset (Finset (Fin 4)) :=
  (Finset.powerset (Finset.univ : Finset (Fin 4))).filter fun s => Even s.card

private theorem zeroPad45_injective : Function.Injective zeroPad45 := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

private theorem tritVal_sq_eq_one_iff (t : Fin 3) :
    tritVal t ^ 2 = if tritVal t ≠ 0 then 1 else 0 := by
  fin_cases t <;> decide

private theorem ternaryNormSq_eq_hammingWeight (n : ℕ) (x : TernaryVec n) :
    ternaryNormSq n x = (hammingWeight n x : ℤ) := by
  unfold ternaryNormSq hammingWeight
  have hsum :
      (∑ i : Fin n, tritVal (x i) ^ 2) =
        ∑ i : Fin n, if tritVal (x i) ≠ 0 then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun i _ => tritVal_sq_eq_one_iff (x i)
  rw [hsum, Finset.sum_boole]

private theorem zeroPad45_hammingWeight (x : TernaryVec 4) :
    hammingWeight 5 (zeroPad45 x) = hammingWeight 4 x := by
  have h1 : (hammingWeight 5 (zeroPad45 x) : ℤ) = (hammingWeight 4 x : ℤ) := by
    rw [← ternaryNormSq_eq_hammingWeight, ← ternaryNormSq_eq_hammingWeight]
    simp [ternaryNormSq, zeroPad45, Fin.sum_univ_five, Fin.sum_univ_four, tritVal]
  exact_mod_cast h1

private theorem zeroPad45_coordSum (x : TernaryVec 4) :
    coordSum 5 (zeroPad45 x) = coordSum 4 x := by
  simp [coordSum, zeroPad45, Fin.sum_univ_five, Fin.sum_univ_four, tritVal]

private theorem rootsA3_card : rootsA3.card = 12 := by
  have heq : rootsA3.card =
      ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3)).filter fun t =>
        hammingWeight 4 ![t.1, t.2.1, t.2.2.1, t.2.2.2] = 2 ∧
        coordSum 4 ![t.1, t.2.1, t.2.2.1, t.2.2.2] = 0).card := by
    refine Finset.card_bij (fun x _ => (x 0, x 1, x 2, x 3)) ?_ ?_ ?_
    · intro x hx
      simp only [rootsA3, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hvec : ![x 0, x 1, x 2, x 3] = x := by
        ext i; fin_cases i <;> rfl
      simpa [hvec] using hx
    · intro x₁ _ x₂ _ h
      simp only [Prod.mk.injEq] at h
      ext i; fin_cases i <;> simp [h]
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨![t.1, t.2.1, t.2.2.1, t.2.2.2], ?_, rfl⟩
      simpa [rootsA3] using ht
  rw [heq]
  decide

private theorem rootsD4_card : rootsD4.card = 24 := by
  have heq : rootsD4.card =
      ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3)).filter fun t =>
        hammingWeight 4 ![t.1, t.2.1, t.2.2.1, t.2.2.2] = 2).card := by
    refine Finset.card_bij (fun x _ => (x 0, x 1, x 2, x 3)) ?_ ?_ ?_
    · intro x hx
      simp only [rootsD4, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hvec : ![x 0, x 1, x 2, x 3] = x := by
        ext i; fin_cases i <;> rfl
      simpa [hvec] using hx
    · intro x₁ _ x₂ _ h
      simp only [Prod.mk.injEq] at h
      ext i; fin_cases i <;> simp [h]
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨![t.1, t.2.1, t.2.2.1, t.2.2.2], ?_, rfl⟩
      simpa [rootsD4] using ht
  rw [heq]
  decide

private theorem rootsA4_card : rootsA4.card = 20 := by
  have heq : rootsA4.card =
      ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)).filter fun t =>
        hammingWeight 5 ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2] = 2 ∧
        coordSum 5 ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2] = 0).card := by
    refine Finset.card_bij (fun x _ => (x 0, x 1, x 2, x 3, x 4)) ?_ ?_ ?_
    · intro x hx
      simp only [rootsA4, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hvec : ![x 0, x 1, x 2, x 3, x 4] = x := by
        ext i; fin_cases i <;> rfl
      simpa [hvec] using hx
    · intro x₁ _ x₂ _ h
      simp only [Prod.mk.injEq] at h
      ext i; fin_cases i <;> simp [h]
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2], ?_, rfl⟩
      simpa [rootsA4] using ht
  rw [heq]
  decide

private theorem rootsD5_card : rootsD5.card = 40 := by
  have heq : rootsD5.card =
      ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)).filter fun t =>
        hammingWeight 5 ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2] = 2).card := by
    refine Finset.card_bij (fun x _ => (x 0, x 1, x 2, x 3, x 4)) ?_ ?_ ?_
    · intro x hx
      simp only [rootsD5, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hvec : ![x 0, x 1, x 2, x 3, x 4] = x := by
        ext i; fin_cases i <;> rfl
      simpa [hvec] using hx
    · intro x₁ _ x₂ _ h
      simp only [Prod.mk.injEq] at h
      ext i; fin_cases i <;> simp [h]
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2], ?_, rfl⟩
      simpa [rootsD5] using ht
  rw [heq]
  decide

private theorem rootsA3_ssubset_rootsD4 : rootsA3 ⊂ rootsD4 := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    simp only [rootsA3, rootsD4, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  · intro h
    have hc := congrArg Finset.card h
    rw [rootsA3_card, rootsD4_card] at hc
    omega

private theorem rootsA3In5_card : rootsA3In5.card = 12 := by
  rw [rootsA3In5, Finset.card_image_of_injective _ zeroPad45_injective, rootsA3_card]

private theorem rootsD4In5_card : rootsD4In5.card = 24 := by
  rw [rootsD4In5, Finset.card_image_of_injective _ zeroPad45_injective, rootsD4_card]

private theorem rootsA3In5_ssubset_rootsD4In5 : rootsA3In5 ⊂ rootsD4In5 := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · exact Finset.image_subset_image rootsA3_ssubset_rootsD4.subset
  · intro h
    have hc := congrArg Finset.card h
    rw [rootsA3In5_card, rootsD4In5_card] at hc
    omega

private theorem rootsD4In5_ssubset_rootsD5 : rootsD4In5 ⊂ rootsD5 := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [rootsD4, rootsD5, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [zeroPad45_hammingWeight]
    exact hx
  · intro h
    have hc := congrArg Finset.card h
    rw [rootsD4In5_card, rootsD5_card] at hc
    omega

private theorem rootsA3In5_ssubset_rootsA4 : rootsA3In5 ⊂ rootsA4 := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [rootsA3, rootsA4, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [zeroPad45_hammingWeight, zeroPad45_coordSum]
    exact hx
  · intro h
    have hc := congrArg Finset.card h
    rw [rootsA3In5_card, rootsA4_card] at hc
    omega

private theorem rootsA4_ssubset_rootsD5 : rootsA4 ⊂ rootsD5 := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    simp only [rootsA4, rootsD5, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  · intro h
    have hc := congrArg Finset.card h
    rw [rootsA4_card, rootsD5_card] at hc
    omega

private theorem rootsD4In5_inter_rootsA4 : rootsD4In5 ∩ rootsA4 = rootsA3In5 := by
  ext y
  simp only [Finset.mem_inter, rootsD4In5, rootsA3In5, Finset.mem_image, rootsD4, rootsA4,
    rootsA3, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, hxw, rfl⟩, _, hy_sum⟩
    refine ⟨x, ⟨hxw, ?_⟩, rfl⟩
    rwa [zeroPad45_coordSum] at hy_sum
  · rintro ⟨x, ⟨hxw, hxs⟩, rfl⟩
    refine ⟨⟨x, hxw, rfl⟩, ?_, ?_⟩
    · rw [zeroPad45_hammingWeight]; exact hxw
    · rw [zeroPad45_coordSum]; exact hxs

private theorem dirEdgeToA4_image : directedEdgesK5.image dirEdgeToA4 = rootsA4 := by
  have hsub : directedEdgesK5.image dirEdgeToA4 ⊆ rootsA4 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
    simp only [directedEdgesK5, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [rootsA4, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases e with ⟨i, j⟩
    dsimp only at he
    fin_cases i <;> fin_cases j <;>
      first | contradiction | decide
  have hinj : Set.InjOn dirEdgeToA4 (directedEdgesK5 : Set (Fin 5 × Fin 5)) := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_coe, directedEdgesK5, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have h1 : dirEdgeToA4 e₁ e₁.1 = (2 : Fin 3) := by simp [dirEdgeToA4]
    have h2 : dirEdgeToA4 e₂ e₁.1 = (2 : Fin 3) := by rw [← heq, h1]
    have hfst : e₁.1 = e₂.1 := by
      by_contra hne
      simp [dirEdgeToA4, hne] at h2
      split_ifs at h2 <;> contradiction
    have h3 : dirEdgeToA4 e₁ e₁.2 = (0 : Fin 3) := by
      simp [dirEdgeToA4, Ne.symm he₁]
    have h4 : dirEdgeToA4 e₂ e₁.2 = (0 : Fin 3) := by rw [← heq, h3]
    have hsnd : e₁.2 = e₂.2 := by
      by_contra hne
      have hne1 : e₁.2 ≠ e₂.1 := by rw [← hfst]; exact Ne.symm he₁
      simp [dirEdgeToA4, hne1, hne] at h4
    exact Prod.ext hfst hsnd
  have hcard : (directedEdgesK5.image dirEdgeToA4).card = rootsA4.card := by
    rw [Finset.card_image_of_injOn hinj, rootsA4_card]
    decide
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

private theorem exterior5_lattice_props :
    (List.range 6).map (fun k => (exteriorGrade5 k).card) = [1, 5, 10, 10, 5, 1] ∧
    exteriorBasis5.card = 32 ∧
    exteriorEven5.card = 16 ∧
    exteriorOdd5.card = 16 ∧
    exteriorEven4.card = 8 ∧
    Disjoint exteriorEven5 exteriorOdd5 ∧
    exteriorEven5 ∪ exteriorOdd5 = exteriorBasis5 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro s hsE hsO
    simp only [exteriorEven5, exteriorOdd5, Finset.mem_filter] at hsE hsO
    exact (Nat.not_even_iff_odd.mpr hsO.2) hsE.2
  · ext s
    simp only [Finset.mem_union, exteriorEven5, exteriorOdd5, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      rcases Nat.even_or_odd s.card with he | ho
      · exact Or.inl ⟨hs, he⟩
      · exact Or.inr ⟨hs, ho⟩

/-- **Headline Theorem 4 (Ternary Weight-2 Root Unification `A₃, D₄, A₄, D₅` and `Spin(10)` Exterior Lattice):**
Exact kernel-verified unification of the weight-2 ternary root systems and `K₅` exterior algebra:
1. Exact root cardinalities: `|A₃| = 12`, `|D₄| = 24`, `|A₄| = 20`, `|D₅| = 40`, every root having
   squared Euclidean norm `2`;
2. Exact strict inclusions under zero-padding `Fin 4 ↪ Fin 5`: `A₃ ⊂ D₄ ⊂ D₅`, `A₃ ⊂ A₄ ⊂ D₅`,
   and exact intersection `D₄ ∩ A₄ = A₃`;
3. Exact bijection between the `20` directed edges of `K₅` and `rootsA4`;
4. Exact 4-simplex exterior-algebra face lattice `Λ• ℂ⁵` with grade counts `[1, 5, 10, 10, 5, 1]`,
   total `32`, disjoint chiral split `16_L + 16_R` (`1 + 10 + 5 = 16`, `5 + 10 + 1 = 16`);
5. Exact Lie-algebra branching dimension identities connecting the computed root and exterior
   cardinalities: `dim SO(10) = 40 + 5 = 45 = 24 + 10 + 10 + 1` and
   `dim E₈ = 248 = 2 · 24 + 4 · 50 = 28 + 28 + 3 · 64` (`A₄ ⊕ A₄` vs `D₄ ⊕ D₄`). -/
theorem thm_ternary_weight2_root_unification_a3_d4_a4_d5_and_spin10_exterior :
    (rootsA3.card = 12 ∧ rootsD4.card = 24 ∧ rootsA4.card = 20 ∧ rootsD5.card = 40) ∧
    ((∀ x ∈ rootsD4, ternaryNormSq 4 x = 2) ∧ (∀ x ∈ rootsD5, ternaryNormSq 5 x = 2)) ∧
    (Function.Injective zeroPad45 ∧
     rootsA3 ⊂ rootsD4 ∧
     rootsA3In5 ⊂ rootsD4In5 ∧
     rootsD4In5 ⊂ rootsD5 ∧
     rootsA3In5 ⊂ rootsA4 ∧
     rootsA4 ⊂ rootsD5 ∧
     rootsD4In5 ∩ rootsA4 = rootsA3In5) ∧
    (directedEdgesK5.image dirEdgeToA4 = rootsA4 ∧ directedEdgesK5.card = 20) ∧
    ((List.range 6).map (fun k => (exteriorGrade5 k).card) = [1, 5, 10, 10, 5, 1] ∧
     exteriorBasis5.card = 32 ∧
     exteriorEven5.card = 16 ∧
     exteriorOdd5.card = 16 ∧
     Disjoint exteriorEven5 exteriorOdd5 ∧
     exteriorEven5 ∪ exteriorOdd5 = exteriorBasis5) ∧
    (rootsD5.card + 5 = 45 ∧
     rootsD5.card + 5 =
       (rootsA4.card + 4) + (exteriorGrade5 2).card + (exteriorGrade5 3).card +
         (exteriorGrade5 0).card ∧
     2 * (rootsA4.card + 4) + 4 * ((exteriorGrade5 1).card * (exteriorGrade5 2).card) = 248 ∧
     (rootsD4.card + 4) + (rootsD4.card + 4) + 3 * (exteriorEven4.card * exteriorEven4.card) = 248) := by
  have hnorm4 : ∀ x ∈ rootsD4, ternaryNormSq 4 x = 2 := by
    intro x hx
    simp only [rootsD4, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [ternaryNormSq_eq_hammingWeight, hx]
    rfl
  have hnorm5 : ∀ x ∈ rootsD5, ternaryNormSq 5 x = 2 := by
    intro x hx
    simp only [rootsD5, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [ternaryNormSq_eq_hammingWeight, hx]
    rfl
  have hext := exterior5_lattice_props
  have hg0 : (exteriorGrade5 0).card = 1 := by decide
  have hg1 : (exteriorGrade5 1).card = 5 := by decide
  have hg2 : (exteriorGrade5 2).card = 10 := by decide
  have hg3 : (exteriorGrade5 3).card = 10 := by decide
  refine ⟨⟨rootsA3_card, rootsD4_card, rootsA4_card, rootsD5_card⟩,
    ⟨hnorm4, hnorm5⟩,
    ⟨zeroPad45_injective, rootsA3_ssubset_rootsD4, rootsA3In5_ssubset_rootsD4In5,
      rootsD4In5_ssubset_rootsD5, rootsA3In5_ssubset_rootsA4, rootsA4_ssubset_rootsD5,
      rootsD4In5_inter_rootsA4⟩,
    ⟨dirEdgeToA4_image, by decide⟩,
    ⟨hext.1, hext.2.1, hext.2.2.1, hext.2.2.2.1, hext.2.2.2.2.2.1, hext.2.2.2.2.2.2⟩,
    ⟨by rw [rootsD5_card],
     by rw [rootsD5_card, rootsA4_card, hg2, hg3, hg0],
     by rw [rootsA4_card, hg1, hg2],
     by rw [rootsD4_card, hext.2.2.2.2.1]⟩⟩

end DenseSO3SO4LorentzCartanAndTernaryRoots
end Work
