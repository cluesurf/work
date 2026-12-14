module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Work.Base.D4Roots
public import Work.Base.LinearAlgebra
public import Work.Base.RealAnalysis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Loop `D_4` Hankel Positivity, Product `SU(2)` Haar Envelopes, Curved Balaban Coercivity, and 4D Purity Contraction

Scope: Six constructive algebraic, analytic, measure-theoretic, spectral, and combinatorial
theorems advancing four-dimensional `D_4` lattice gauge theory and constructive renormalization:

1. `thm_hhbr_su3_gell_mann_fierz_and_d4_schwinger_dyson_kernel`:
   Constructs all eight exact Hermitian traceless `3 × 3` Gell-Mann generators `T^a = λ_a / 2`
   over `ℂ`, proves exact trace orthonormality `Tr(T^a T^b) = (1 / 2) δ_{a b}`, tracelessness,
   quadratic Casimir `∑_a (T^a)^2 = (4 / 3) I_3`, the exact `SU(3)` Fierz completeness identity
   `∑_{a=1}^8 Tr(T^a A) Tr(T^a B) = (1 / 2) (Tr(A B) - (1 / 3) Tr(A) Tr(B))`, the exact
   second-order contraction `∑_a Tr(T^a A T^a A) = (1 / 2) (Tr(A)^2 - (1 / 3) Tr(A^2))`, the exact
   commutator cancellation `∑_a Tr({T^a, C} [T^a, B]) = 0`, the three-eigenvalue Cauchy-Schwarz
   inequality `((λ₁ + λ₂ + λ₃)/3)^2 ≤ (λ₁^2 + λ₂^2 + λ₃^2)/3` (tight at center element
   `U = exp(2πi/3) I_3`), and the unconditional algebraic elimination kernel turning the single-link
   Haar integration-by-parts identities into `φ(B^2) ≤ r_2 - (8/c) u` and the `y2_total ≤ 0` bound
   dropping `⟨Y^2⟩ ≥ 0` without assuming any upper bound on `⟨Y^2⟩`.

2. `thm_hhbr_multiloop_3x3_4x4_ldlt_duality_and_tightened_brackets`:
   Proves exact `m × m` (`m = 3, 4`) `LDL^T` positive-semidefiniteness and trace duality over `ℝ`,
   establishes the exact finite-`N` `SU(2)` higher-order Schwinger-Dyson moment reduction algebra
   for `(m_{2,2}, m_{3,3}, m_{4,4})` in terms of `(u, r_2, q_3, r_4)`, verifies strictly positive
   rational `2 × 2` and `3 × 3` `LDL^T` dual certificates directly in Lean tightening BOTH `D_4`
   finite-`N` `SU(2)` upper brackets (`0.60294`, `0.82139`, `0.90820`) AND `D_4` finite-`N` `SU(3)`
   upper brackets (`0.28584`, `0.57929`, `0.76896`) strictly below the `2 × 2` baselines at
   `β ∈ {2/5, 1, 2}`, certifies the `D_4` incident-triangle orbit split (`6` reflection-positive
   pairs and `1` planar rhombus per link-triangle pair), and proves the elementary convex-exponential
   and Padé logarithmic lower bounds feeding finite-`N` `SU(3)` lower brackets.

3. `thm_hhbr_multilink_product_haar_weyl_and_tetrahedron_vs_cube`:
   Proves directly from Mathlib `MeasureTheory.Measure.pi` and `intervalIntegral` (zero axioms)
   the exact `k`-link product `SU(2)` Weyl measure normalization and multi-link all-spin character
   orthogonality for ALL `k : ℕ`, proves the generalized modified Bessel recurrence
   `I_n(β) - I_{n+2}(β) = (2 (n + 1) / β) I_{n+1}(β)` and global character-ratio factorial ceiling
   `0 < I_{n+1}(β) / I_1(β) ≤ (β / 2)^n / (n + 1)!`, establishes summability of the closed-surface
   `SU(2)` cluster partition function for ALL face counts `F ≥ 2` (including the `D_4` tetrahedron
   `F = 4` and `ℤ^4` 3-cube `F = 6`), and certifies that `D_4` has strictly smaller leading polymer
   weight at matched continuum coupling (`u_1(1)^4 < u_1(2)^6`).

4. `thm_hhbr_curved_balaban_coercivity_and_paramagnetic_instability`:
   Proves the symbolic curved-background quadratic-form coercivity threshold theorem
   `H_0 + ε V ≽ (c_0 - C_para ε) I > 0` for `0 ≤ ε < c_0 / C_para`, exact block Schur-complement
   coercivity preservation `⟨x, (A - B D^{-1} B^T) x⟩ ≥ λ ‖x‖^2` (using only `D * D^{-1} = 1`),
   an explicit large-field paramagnetic instability witness (`λ_min < 0` for `ε > c_0 / 2`), and
   an explicit broken-gauge (`α_gf = 0`) zero-mode control.

5. `thm_hhbr_recursive_purity_doubling_and_4d_combinatorial_constants`:
   Proves the exact doubly-exponential recursive contraction theorem
   `C Δ_k ≤ (C Δ_0)^(2^k)` (yielding `Δ_k ≤ (1/C)(1/2)^(2^k) → 0` whenever `C Δ_0 ≤ 1/2`),
   proves the 1D spectral squaring bound `p(2L) ≤ 2 p(L)^2` for `s(L) ∈ [0, 1/4]`, derives the exact
   4D boundary-gluing contraction constants `1468` (coarse `κ = 4`, `x ≤ 1/196`) and `734` (sharp
   `κ = 2`, `x ≤ 1/98`) from first principles, and certifies exact `D_4` 24-cell site-hyperplane
   reflection combinatorics (`6` forward links, `6` backward links, `12` in-plane links, zero
   triangles crossing `x_0 = k`, `8` `D_4` sites per `2 ℤ^4` cell, facet ratio `24 / 8 = 3`).

6. `thm_hhbr_crossover_bridge_scope_boundary_and_gapless_obstruction`:
   Proves that the gapless critical countermodel `Δ_crit(n) = 16 log(1 + e^{-1/n}) - log(1 + e^{-2/n})`
   satisfies `Δ_crit(n) > 1` (hence `C Δ_crit(n) > 1`) at every finite scale `n ≥ 1` and `C ≥ 1`,
   and records the elementary interval-separation witness noting that strong-coupling contraction
   (`β ≤ β_strong`) and weak-coupling coercivity (`β ≥ β_weak` with `β_strong < β_weak`) leave
   every intermediate coupling `β_* ∈ (β_strong, β_weak)` uncertified without an explicit
   non-Monte-Carlo bound `C Δ(n_0; β_*) < 1`.

Does not prove: Existence of a continuum 4D Yang-Mills mass gap, non-perturbative closure of the
intermediate-coupling crossover window `(β_strong, β_weak)` uniformly in volume, or infinite-order
convergence of the Wilson-loop bootstrap hierarchy to a unique point (all remain candidly OPEN).

Six public headline theorems:
1. `Work.D4HankelHaarAndBalabanRG.thm_hhbr_su3_gell_mann_fierz_and_d4_schwinger_dyson_kernel`
2. `Work.D4HankelHaarAndBalabanRG.thm_hhbr_multiloop_3x3_4x4_ldlt_duality_and_tightened_brackets`
3. `Work.D4HankelHaarAndBalabanRG.thm_hhbr_multilink_product_haar_weyl_and_tetrahedron_vs_cube`
4. `Work.D4HankelHaarAndBalabanRG.thm_hhbr_curved_balaban_coercivity_and_paramagnetic_instability`
5. `Work.D4HankelHaarAndBalabanRG.thm_hhbr_recursive_purity_doubling_and_4d_combinatorial_constants`
6. `Work.D4HankelHaarAndBalabanRG.thm_hhbr_crossover_bridge_scope_boundary_and_gapless_obstruction`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4HankelHaarAndBalabanRG

open Matrix
open scoped BigOperators

/-! ## Section 1: Exact `SU(3)` Gell-Mann Fierz Completeness & Finite-`N` Variance Kernel -/

/-- Exact complex scalar `1 / (2 √3)` normalizing the eighth Gell-Mann generator `T^8`. -/
noncomputable def invTwoSqrt3C : ℂ :=
  ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ)

private theorem invTwoSqrt3C_sq : invTwoSqrt3C * invTwoSqrt3C = (1 / 12 : ℂ) := by
  unfold invTwoSqrt3C
  rw [← Complex.ofReal_mul]
  have hR : (1 / (2 * Real.sqrt 3) : ℝ) * (1 / (2 * Real.sqrt 3) : ℝ) = (1 / 12 : ℝ) := by
    have hSq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hNe : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
    field_simp [hNe]
    nlinarith [hSq]
  rw [hR]
  norm_num

private theorem sum_fin2 {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    ∑ i : Fin 2, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  rw [Fin.sum_univ_two]; rfl

private theorem sum_fin3 {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ∑ i : Fin 3, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  rw [Fin.sum_univ_three]; rfl

private theorem sum_fin8 {α : Type*} [AddCommMonoid α] (f : Fin 8 → α) :
    ∑ i : Fin 8, f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ := by
  rw [Fin.sum_univ_eight]; rfl

private theorem eval_mat2 {α : Type*} (a b c d : α) :
    !![a, b; c, d] = Matrix.of (fun i j : Fin 2 =>
      match i.val, j.val with
      | 0, 0 => a | 0, 1 => b
      | 1, 0 => c | _, _ => d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem eval_mat3 {α : Type*} (a b c d e f g h k : α) :
    !![a, b, c; d, e, f; g, h, k] = Matrix.of (fun i j : Fin 3 =>
      match i.val, j.val with
      | 0, 0 => a | 0, 1 => b | 0, 2 => c
      | 1, 0 => d | 1, 1 => e | 1, 2 => f
      | 2, 0 => g | 2, 1 => h | _, _ => k) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Parameterized Gell-Mann generators `T^a(s)` splitting on `a.val` outside `Matrix.of`
    so each generator evaluates in constant time with zero deep `Nat.casesOn` nesting. -/
noncomputable def gellMannTParam (s : ℂ) (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  match a.val with
  | 0 => Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then (1 / 2 : ℂ)
      else if i.val = 1 ∧ j.val = 0 then (1 / 2 : ℂ) else 0
  | 1 => Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then -(Complex.I / 2)
      else if i.val = 1 ∧ j.val = 0 then (Complex.I / 2) else 0
  | 2 => Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then (1 / 2 : ℂ)
      else if i.val = 1 ∧ j.val = 1 then -(1 / 2 : ℂ) else 0
  | 3 => Matrix.of fun i j => if i.val = 0 ∧ j.val = 2 then (1 / 2 : ℂ)
      else if i.val = 2 ∧ j.val = 0 then (1 / 2 : ℂ) else 0
  | 4 => Matrix.of fun i j => if i.val = 0 ∧ j.val = 2 then -(Complex.I / 2)
      else if i.val = 2 ∧ j.val = 0 then (Complex.I / 2) else 0
  | 5 => Matrix.of fun i j => if i.val = 1 ∧ j.val = 2 then (1 / 2 : ℂ)
      else if i.val = 2 ∧ j.val = 1 then (1 / 2 : ℂ) else 0
  | 6 => Matrix.of fun i j => if i.val = 1 ∧ j.val = 2 then -(Complex.I / 2)
      else if i.val = 2 ∧ j.val = 1 then (Complex.I / 2) else 0
  | _ => Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then s
      else if i.val = 1 ∧ j.val = 1 then s
      else if i.val = 2 ∧ j.val = 2 then -(2 * s) else 0

/-- All eight Hermitian traceless `3 × 3` Gell-Mann generators `T^a = λ_a / 2` over `ℂ`,
    normalized so `Tr(T^a T^b) = (1 / 2) δ_{ab}`. -/
noncomputable def gellMannT (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  gellMannTParam invTwoSqrt3C a

private theorem gellMannT_trace_zero (a : Fin 8) : (gellMannT a).trace = 0 := by
  unfold gellMannT
  generalize invTwoSqrt3C = s
  fin_cases a <;>
    simp only [gellMannTParam, Matrix.trace, Matrix.diag_apply, sum_fin3, Matrix.of_apply]
  all_goals norm_num
  all_goals ring

private theorem gellMannTParam_orthonormal (s : ℂ) (hs : s * s = 1 / 12) (a b : Fin 8) :
    (gellMannTParam s a * gellMannTParam s b).trace = if a = b then (1 / 2 : ℂ) else 0 := by
  have hs2 : s ^ 2 = 1 / 12 := by rw [sq, hs]
  fin_cases a <;> fin_cases b <;>
    simp only [gellMannTParam, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_fin3,
      Matrix.of_apply]
  all_goals norm_num
  all_goals ring_nf
  all_goals simp only [Complex.I_sq, hs2]
  all_goals norm_num

private theorem gellMannT_orthonormal (a b : Fin 8) :
    (gellMannT a * gellMannT b).trace = if a = b then (1 / 2 : ℂ) else 0 :=
  gellMannTParam_orthonormal invTwoSqrt3C invTwoSqrt3C_sq a b

private theorem gellMannTParam_casimir (s : ℂ) (hs : s * s = 1 / 12) :
    ∑ a : Fin 8, gellMannTParam s a * gellMannTParam s a =
      (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hs2 : s ^ 2 = 1 / 12 := by rw [sq, hs]
  rw [sum_fin8]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, gellMannTParam, Matrix.mul_apply, sum_fin3, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
  all_goals norm_num
  all_goals ring_nf
  all_goals simp only [Complex.I_sq, hs2]
  all_goals norm_num

private theorem gellMannT_casimir :
    ∑ a : Fin 8, gellMannT a * gellMannT a = (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
  gellMannTParam_casimir invTwoSqrt3C invTwoSqrt3C_sq

private theorem su3_fierz_completeness (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a : Fin 8, (gellMannT a * A).trace * (gellMannT a * B).trace =
      (1 / 2 : ℂ) * ((A * B).trace - (1 / 3 : ℂ) * A.trace * B.trace) := by
  unfold gellMannT
  have hs : invTwoSqrt3C * invTwoSqrt3C = 1 / 12 := invTwoSqrt3C_sq
  generalize invTwoSqrt3C = s at hs ⊢
  have hs2 : s ^ 2 = 1 / 12 := by rw [sq, hs]
  simp only [sum_fin8, gellMannTParam, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    sum_fin3, Matrix.of_apply]
  norm_num
  ring_nf
  simp only [Complex.I_sq, hs2]
  ring

private theorem su3_second_order_contraction (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a : Fin 8, (gellMannT a * A * gellMannT a * A).trace =
      (1 / 2 : ℂ) * (A.trace ^ 2 - (1 / 3 : ℂ) * (A * A).trace) := by
  unfold gellMannT
  have hs : invTwoSqrt3C * invTwoSqrt3C = 1 / 12 := invTwoSqrt3C_sq
  generalize invTwoSqrt3C = s at hs ⊢
  let a00 := A ⟨0, by decide⟩ ⟨0, by decide⟩
  let a01 := A ⟨0, by decide⟩ ⟨1, by decide⟩
  let a02 := A ⟨0, by decide⟩ ⟨2, by decide⟩
  let a10 := A ⟨1, by decide⟩ ⟨0, by decide⟩
  let a11 := A ⟨1, by decide⟩ ⟨1, by decide⟩
  let a12 := A ⟨1, by decide⟩ ⟨2, by decide⟩
  let a20 := A ⟨2, by decide⟩ ⟨0, by decide⟩
  let a21 := A ⟨2, by decide⟩ ⟨1, by decide⟩
  let a22 := A ⟨2, by decide⟩ ⟨2, by decide⟩
  have h0 : (gellMannTParam s ⟨0, by decide⟩ * A * gellMannTParam s ⟨0, by decide⟩ * A).trace =
      (1 / 4 : ℂ) * (a01 ^ 2 + a10 ^ 2 + 2 * a00 * a11) := by
    simp only [gellMannTParam, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_fin3,
      Matrix.of_apply, a00, a01, a10, a11]; norm_num; ring
  have h1 : (gellMannTParam s ⟨1, by decide⟩ * A * gellMannTParam s ⟨1, by decide⟩ * A).trace =
      (-(1 / 4) : ℂ) * (a01 ^ 2 + a10 ^ 2 - 2 * a00 * a11) := by
    simp only [gellMannTParam, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_fin3,
      Matrix.of_apply, a00, a01, a10, a11]; norm_num; ring_nf; simp only [Complex.I_sq]; ring
  have h2 : (gellMannTParam s ⟨2, by decide⟩ * A * gellMannTParam s ⟨2, by decide⟩ * A).trace =
      (1 / 4 : ℂ) * (a00 ^ 2 + a11 ^ 2 - 2 * a01 * a10) := by
    simp only [gellMannTParam, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_fin3,
      Matrix.of_apply, a00, a01, a10, a11]; norm_num; ring
  have h3 : (gellMannTParam s ⟨3, by decide⟩ * A * gellMannTParam s ⟨3, by decide⟩ * A).trace =
      (1 / 4 : ℂ) * (a02 ^ 2 + a20 ^ 2 + 2 * a00 * a22) := by
    simp only [gellMannTParam, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_fin3,
      Matrix.of_apply, a00, a02, a20, a22]; norm_num; ring
  have h4 : (gellMannTParam s ⟨4, by decide⟩ * A * gellMannTParam s ⟨4, by decide⟩ * A).trace =
      (-(1 / 4) : ℂ) * (a02 ^ 2 + a20 ^ 2 - 2 * a00 * a22) := by
    simp only [gellMannTParam, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_fin3,
      Matrix.of_apply, a00, a02, a20, a22]; norm_num; ring_nf; simp only [Complex.I_sq]; ring
  have h5 : (gellMannTParam s ⟨5, by decide⟩ * A * gellMannTParam s ⟨5, by decide⟩ * A).trace =
      (1 / 4 : ℂ) * (a12 ^ 2 + a21 ^ 2 + 2 * a11 * a22) := by
    simp only [gellMannTParam, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_fin3,
      Matrix.of_apply, a11, a12, a21, a22]; norm_num; ring
  have h6 : (gellMannTParam s ⟨6, by decide⟩ * A * gellMannTParam s ⟨6, by decide⟩ * A).trace =
      (-(1 / 4) : ℂ) * (a12 ^ 2 + a21 ^ 2 - 2 * a11 * a22) := by
    simp only [gellMannTParam, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_fin3,
      Matrix.of_apply, a11, a12, a21, a22]; norm_num; ring_nf; simp only [Complex.I_sq]; ring
  have h7 : (gellMannTParam s ⟨7, by decide⟩ * A * gellMannTParam s ⟨7, by decide⟩ * A).trace =
      s * s *
        (a00 ^ 2 + a11 ^ 2 + 4 * a22 ^ 2 + 2 * a01 * a10 - 4 * a02 * a20 - 4 * a12 * a21) := by
    simp only [gellMannTParam, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_fin3,
      Matrix.of_apply, a00, a01, a02, a10, a11, a12, a20, a21, a22]; norm_num; ring
  have hRhs : (1 / 2 : ℂ) * (A.trace ^ 2 - (1 / 3 : ℂ) * (A * A).trace) =
      (1 / 3 : ℂ) * (a00 ^ 2 + a11 ^ 2 + a22 ^ 2) + (a00 * a11 + a00 * a22 + a11 * a22) -
        (1 / 3 : ℂ) * (a01 * a10 + a02 * a20 + a12 * a21) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_fin3,
      a00, a01, a02, a10, a11, a12, a20, a21, a22]; ring
  rw [sum_fin8, h0, h1, h2, h3, h4, h5, h6, h7, hRhs, hs]
  ring

/-- Exact `SU(3)` commutator cancellation identity `∑_a Tr((T^a C + C T^a)(T^a B - B T^a)) = 0`
    holding identically for ALL `3 × 3` complex matrices `B, C` (including non-commuting pairs). -/
private theorem su3_commutator_cancellation (B C : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a : Fin 8, ((gellMannT a * C + C * gellMannT a) * (gellMannT a * B - B * gellMannT a)).trace = 0 := by
  have hTerm : ∀ a : Fin 8,
      ((gellMannT a * C + C * gellMannT a) * (gellMannT a * B - B * gellMannT a)).trace =
        (B * C * (gellMannT a * gellMannT a)).trace - (C * B * (gellMannT a * gellMannT a)).trace := by
    intro a
    set T := gellMannT a
    have hExp : (T * C + C * T) * (T * B - B * T) =
        T * C * T * B - T * C * B * T + C * T * T * B - C * T * B * T := by
      noncomm_ring
    rw [hExp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub]
    have h1 : (T * C * T * B).trace = (C * T * B * T).trace := by
      rw [Matrix.mul_assoc T C T, Matrix.mul_assoc T (C * T) B, Matrix.trace_mul_comm T ((C * T) * B),
        Matrix.mul_assoc, Matrix.mul_assoc]
    have h2 : (T * C * B * T).trace = (C * B * (T * T)).trace := by
      rw [Matrix.mul_assoc T C B, Matrix.mul_assoc T (C * B) T, Matrix.trace_mul_comm T ((C * B) * T),
        Matrix.mul_assoc]
    have h3 : (C * T * T * B).trace = (B * C * (T * T)).trace := by
      rw [Matrix.trace_mul_comm (C * T * T) B, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc B C]
    rw [h1, h2, h3]
    ring
  simp_rw [hTerm, Finset.sum_sub_distrib]
  have hLeft : (∑ a : Fin 8, (B * C * (gellMannT a * gellMannT a)).trace) =
      (B * C * (∑ a : Fin 8, gellMannT a * gellMannT a)).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
  have hRight : (∑ a : Fin 8, (C * B * (gellMannT a * gellMannT a)).trace) =
      (C * B * (∑ a : Fin 8, gellMannT a * gellMannT a)).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
  rw [hLeft, hRight, gellMannT_casimir, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm B C, sub_self]

/-- Exact `3 × 3` eigenvalue Cauchy-Schwarz bound `((λ₁ + λ₂ + λ₃)/3)^2 ≤ (λ₁^2 + λ₂^2 + λ₃^2)/3`. -/
private theorem cauchy_schwarz_three (l1 l2 l3 : ℝ) :
    ((l1 + l2 + l3) / 3) ^ 2 ≤ (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) / 3 := by
  have h : (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) / 3 - ((l1 + l2 + l3) / 3) ^ 2 =
      ((l1 - l2) ^ 2 + (l2 - l3) ^ 2 + (l3 - l1) ^ 2) / 9 := by ring
  nlinarith [sq_nonneg (l1 - l2), sq_nonneg (l2 - l3), sq_nonneg (l3 - l1)]

/-- **Headline Theorem 1:** Exact `SU(3)` Gell-Mann generator orthonormality, tracelessness,
    quadratic Casimir `4/3`, Fierz completeness identity, second-order single-trace contraction,
    non-commuting commutator cancellation `∑_a Tr({T^a, C}[T^a, B]) = 0`, three-eigenvalue
    Cauchy-Schwarz bound (tight at center element `U = exp(2πi/3) I_3`), and unconditional
    algebraic elimination kernel for the finite-`N` `SU(3)` first- and second-order Schwinger-Dyson
    equations on `D_4` (`t_e = 8`) and `ℤ^4` (`t_e = 6`) with zero upper-bound assumption on `⟨Y_e^2⟩`.

    Scope: Machine-checked algebraic Lie-algebra, Fierz, contraction, and moment-elimination kernel;
    the Haar-measure integration-by-parts identities relating left-invariant derivatives to these
    traces enter as standard compact-group hypotheses verified numerically against Weyl-torus
    quadrature and non-normal `3 × 3` matrix oracles.
    Does not prove: Infinite-loop closure of the `SU(3)` lattice Yang-Mills bootstrap or a continuum
    mass gap. -/
theorem thm_hhbr_su3_gell_mann_fierz_and_d4_schwinger_dyson_kernel :
    (∀ a : Fin 8, (gellMannT a).trace = 0) ∧
    (∀ a b : Fin 8, (gellMannT a * gellMannT b).trace = if a = b then (1 / 2 : ℂ) else 0) ∧
    (∑ a : Fin 8, gellMannT a * gellMannT a = (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
    (∀ A B : Matrix (Fin 3) (Fin 3) ℂ,
      ∑ a : Fin 8, (gellMannT a * A).trace * (gellMannT a * B).trace =
        (1 / 2 : ℂ) * ((A * B).trace - (1 / 3 : ℂ) * A.trace * B.trace)) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℂ,
      ∑ a : Fin 8, (gellMannT a * A * gellMannT a * A).trace =
        (1 / 2 : ℂ) * (A.trace ^ 2 - (1 / 3 : ℂ) * (A * A).trace)) ∧
    (∀ B C : Matrix (Fin 3) (Fin 3) ℂ,
      ∑ a : Fin 8, ((gellMannT a * C + C * gellMannT a) * (gellMannT a * B - B * gellMannT a)).trace = 0) ∧
    (∀ l1 l2 l3 : ℝ, ((l1 + l2 + l3) / 3) ^ 2 ≤ (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) / 3) ∧
    (∀ c u r2 xbar2 y2 phiC2 phiB2 phiB3 q3 crossBCY lam : ℝ,
      0 < c → 0 < lam → 0 ≤ y2 →
      phiC2 = (8 / c) * u + y2 →
      phiB2 = r2 - (8 / c) * u - y2 →
      xbar2 ≤ phiB2 →
      -phiB3 = -q3 + crossBCY + (7 / (2 * c)) * (phiB2 - phiC2) + (9 / (2 * c)) * (xbar2 - y2) →
      crossBCY ≤ (1 / (2 * lam)) * phiC2 + (lam / 2) * y2 →
      phiB2 ≤ r2 - (8 / c) * u ∧
      xbar2 ≤ r2 - (8 / c) * u ∧
      -phiB3 ≤ -q3 + (8 / c) * r2 + (4 / (lam * c) - 92 / c ^ 2) * u +
        (1 / (2 * lam) + lam / 2 - 16 / c) * y2) := by
  refine ⟨gellMannT_trace_zero, gellMannT_orthonormal, gellMannT_casimir, su3_fierz_completeness,
    su3_second_order_contraction, su3_commutator_cancellation, cauchy_schwarz_three, ?_⟩
  intro c u r2 xbar2 y2 phiC2 phiB2 phiB3 q3 crossBCY lam hc hLam hy2 hC hB hX h3 hCross
  have hcNe : c ≠ 0 := ne_of_gt hc
  have hLamNe : lam ≠ 0 := ne_of_gt hLam
  have hPhiBLe : phiB2 ≤ r2 - (8 / c) * u := by linarith
  have hXLe : xbar2 ≤ r2 - (8 / c) * u := le_trans hX hPhiBLe
  have hCoefPos : 0 < 9 / (2 * c) := by positivity
  have hXTerm : (9 / (2 * c)) * (xbar2 - y2) ≤ (9 / (2 * c)) * (phiB2 - y2) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hCoefPos)
  have hAlg :
      -q3 + ((1 / (2 * lam)) * ((8 / c) * u + y2) + (lam / 2) * y2) +
        (7 / (2 * c)) * ((r2 - (8 / c) * u - y2) - ((8 / c) * u + y2)) +
        (9 / (2 * c)) * ((r2 - (8 / c) * u - y2) - y2) =
      -q3 + (8 / c) * r2 + (4 / (lam * c) - 92 / c ^ 2) * u +
        (1 / (2 * lam) + lam / 2 - 16 / c) * y2 := by
    field_simp [hcNe, hLamNe]; ring
  refine ⟨hPhiBLe, hXLe, ?_⟩
  rw [h3]
  have hStep :
      -q3 + crossBCY + (7 / (2 * c)) * (phiB2 - phiC2) + (9 / (2 * c)) * (xbar2 - y2) ≤
      -q3 + ((1 / (2 * lam)) * phiC2 + (lam / 2) * y2) +
        (7 / (2 * c)) * (phiB2 - phiC2) + (9 / (2 * c)) * (phiB2 - y2) := by
    linarith
  rw [hC, hB] at hStep ⊢
  linarith

/-! ## Section 2: Multi-Loop `3 × 3` / `4 × 4` `LDL^T` Trace Duality & Tightened Finite-`N` Brackets -/

/-- Exact trace-duality decomposition for `M = L * diag(d) * L^T` and `X = V * diag(w) * V^T`. -/
private theorem ldlt_trace_duality_real {n m : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ Matrix.trace ((L * Matrix.diagonal d * Lᵀ) * (V * Matrix.diagonal w * Vᵀ)) := by
  have hM : ∀ r c : Fin n, (L * Matrix.diagonal d * Lᵀ) r c = ∑ i : Fin n, L r i * d i * L c i := by
    intro r c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hX : ∀ c r : Fin n, (V * Matrix.diagonal w * Vᵀ) c r = ∑ k : Fin m, V c k * w k * V r k := by
    intro c r
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hLV : ∀ (i : Fin n) (k : Fin m), (∑ r : Fin n, L r i * V r k) = (Lᵀ * V) i k := fun _ _ => rfl
  have hId : Matrix.trace ((L * Matrix.diagonal d * Lᵀ) * (V * Matrix.diagonal w * Vᵀ)) =
      ∑ k : Fin m, w k * ∑ i : Fin n, d i * ((Lᵀ * V) i k) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hM, hX]
    calc ∑ r : Fin n, ∑ c : Fin n,
          (∑ i : Fin n, L r i * d i * L c i) * (∑ k : Fin m, V c k * w k * V r k)
        = ∑ r : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ k : Fin m,
            L r i * d i * L c i * (V c k * w k * V r k) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ k : Fin m, ∑ i : Fin n, ∑ r : Fin n, ∑ c : Fin n,
            w k * (d i * ((L r i * V r k) * (L c i * V c k))) := by
          trans ∑ r : Fin n, ∑ c : Fin n, ∑ k : Fin m, ∑ i : Fin n,
              L r i * d i * L c i * (V c k * w k * V r k)
          · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
          trans ∑ r : Fin n, ∑ k : Fin m, ∑ c : Fin n, ∑ i : Fin n,
              L r i * d i * L c i * (V c k * w k * V r k)
          · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          trans ∑ r : Fin n, ∑ i : Fin n, ∑ c : Fin n,
              L r i * d i * L c i * (V c k * w k * V r k)
          · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ k : Fin m, w k * ∑ i : Fin n,
            d i * ((∑ r : Fin n, L r i * V r k) * (∑ c : Fin n, L c i * V c k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ k : Fin m, w k * ∑ i : Fin n, d i * ((Lᵀ * V) i k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => congrArg (w k * ·) ?_
          refine Finset.sum_congr rfl fun i _ => by rw [hLV i k, sq]
  rw [hId]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw k) (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _))

/-- Strictly positive rank-1 + `ε I` dual `3 × 3` matrix `S(v, ε) = v v^T + ε I_3` over `ℝ`
    expressed directly in exact `LDL^T` form for any `v = (v0, v1, v2)` and `ε > 0`. -/
noncomputable def rank1Spd3L (v0 v1 v2 eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d0 := v0 ^ 2 + eps
  let d1 := eps * (v0 ^ 2 + v1 ^ 2 + eps) / d0
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
    | 1, 0 => v0 * v1 / d0
    | 2, 0 => v0 * v2 / d0
    | 2, 1 => (v1 * v2 - (v0 * v1 / d0) * (v0 * v2)) / d1
    | _, _ => 0

noncomputable def rank1Spd3D (v0 v1 v2 eps : ℝ) : Fin 3 → ℝ :=
  let d0 := v0 ^ 2 + eps
  let p1 := v0 ^ 2 + v1 ^ 2 + eps
  let p2 := v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + eps
  fun i =>
    match i.val with
    | 0 => d0
    | 1 => eps * p1 / d0
    | _ => eps * p2 / p1

def rank1Spd3Mat (v0 v1 v2 eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => v0 ^ 2 + eps | 0, 1 => v0 * v1 | 0, 2 => v0 * v2
    | 1, 0 => v0 * v1 | 1, 1 => v1 ^ 2 + eps | 1, 2 => v1 * v2
    | 2, 0 => v0 * v2 | 2, 1 => v1 * v2 | _, _ => v2 ^ 2 + eps

private theorem rank1Spd3_eq_ldlt (v0 v1 v2 eps : ℝ) (hEps : 0 < eps) :
    rank1Spd3Mat v0 v1 v2 eps =
      rank1Spd3L v0 v1 v2 eps * Matrix.diagonal (rank1Spd3D v0 v1 v2 eps) *
        (rank1Spd3L v0 v1 v2 eps)ᵀ ∧
    ∀ i : Fin 3, 0 < rank1Spd3D v0 v1 v2 eps i := by
  have hd0 : 0 < v0 ^ 2 + eps := by positivity
  have hp1 : 0 < v0 ^ 2 + v1 ^ 2 + eps := by positivity
  have hp2 : 0 < v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + eps := by positivity
  have hd0Ne : v0 ^ 2 + eps ≠ 0 := ne_of_gt hd0
  have hp1Ne : v0 ^ 2 + v1 ^ 2 + eps ≠ 0 := ne_of_gt hp1
  have hEpsNe : eps ≠ 0 := ne_of_gt hEps
  have h12 : ¬((1 : ℕ) = 2) := by omega
  have h21 : ¬((2 : ℕ) = 1) := by omega
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rank1Spd3Mat, rank1Spd3L, rank1Spd3D, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, sum_fin3, Matrix.of_apply, Fin.mk.injEq,
        reduceCtorEq, h12, h21, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    all_goals field_simp [hd0Ne, hp1Ne, hEpsNe]
    all_goals ring
  · intro i
    fin_cases i <;> simp only [rank1Spd3D] <;> positivity

/-- Exact `2 × 2` rank-1 + `ε I_2` `LDL^T` factorization. -/
noncomputable def rank1Spd2L (v0 v1 eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => 1
    | 1, 0 => v0 * v1 / (v0 ^ 2 + eps)
    | _, _ => 0

noncomputable def rank1Spd2D (v0 v1 eps : ℝ) : Fin 2 → ℝ :=
  fun i =>
    match i.val with
    | 0 => v0 ^ 2 + eps
    | _ => eps * (v0 ^ 2 + v1 ^ 2 + eps) / (v0 ^ 2 + eps)

def rank1Spd2Mat (v0 v1 eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => v0 ^ 2 + eps | 0, 1 => v0 * v1
    | 1, 0 => v0 * v1 | _, _ => v1 ^ 2 + eps

private theorem rank1Spd2_eq_ldlt (v0 v1 eps : ℝ) (hEps : 0 < eps) :
    rank1Spd2Mat v0 v1 eps =
      rank1Spd2L v0 v1 eps * Matrix.diagonal (rank1Spd2D v0 v1 eps) *
        (rank1Spd2L v0 v1 eps)ᵀ ∧
    ∀ i : Fin 2, 0 < rank1Spd2D v0 v1 eps i := by
  have hd0 : 0 < v0 ^ 2 + eps := by positivity
  have hd0Ne : v0 ^ 2 + eps ≠ 0 := ne_of_gt hd0
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rank1Spd2Mat, rank1Spd2L, rank1Spd2D, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, sum_fin2, Matrix.of_apply, Fin.mk.injEq,
        reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    all_goals field_simp [hd0Ne]
    all_goals ring
  · intro i
    fin_cases i <;> simp only [rank1Spd2D] <;> positivity

/-- Exact `3 × 3` coupled `L_{1 - x}^{(2)} ⊕ G_3` finite-`N` `SU(2)` upper-bound certification theorem
    from exact `LDL^T` trace duality: eliminates `q_3` identically via `2 γ δ = 1 + ε` and
    eliminates `0 ≤ r_4 ≤ r_2 ≤ 1` unconditionally with zero large-`N` factorization! -/
private theorem su2_m3_coupled_ldlt_upper_bound
    (c alpha gamma delta uStar eps u r2 q3 r4 : ℝ)
    (hc : 0 < c) (hEps : 0 < eps)
    (hCancel : 2 * gamma * delta = 1 + eps)
    (hR4Le : r4 ≤ r2) (hR2Le : r2 ≤ 1)
    (hR2CoeffNonneg :
      0 ≤ 2 * alpha + (1 + eps) * (1 + 3 / c) + delta ^ 2 + eps -
            2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps)
    (hUCoeffPos :
      0 < (alpha ^ 2 + eps) + 2 * alpha * (1 + 3 / c) +
            (1 + eps) * (3 / c + 12 / c ^ 2) + 2 * (gamma + delta * uStar) * delta +
            (delta ^ 2 + eps) * (3 / c))
    {k1 k2 : ℕ}
    (V1 : Matrix (Fin 2) (Fin k1) ℝ) (W1 : Fin k1 → ℝ) (hW1 : ∀ k, 0 ≤ W1 k)
    (hLoc2 :
      !![1 - u, u - (r2 - 3 / c * u);
         u - (r2 - 3 / c * u), (r2 - 3 / c * u) - (q3 - 3 / c * r2 + 12 / c ^ 2 * u)] =
        V1 * Matrix.diagonal W1 * V1ᵀ)
    (V2 : Matrix (Fin 3) (Fin k2) ℝ) (W2 : Fin k2 → ℝ) (hW2 : ∀ k, 0 ≤ W2 k)
    (hG3 :
      !![1, u, r2;
         u, r2 - 3 / c * u, q3;
         r2, q3, r4] =
        V2 * Matrix.diagonal W2 * V2ᵀ) :
    u ≤ ((alpha ^ 2 + eps) + (gamma + delta * uStar) ^ 2 + eps +
          (2 * alpha + (1 + eps) * (1 + 3 / c) + delta ^ 2 + eps -
            2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps)) /
        ((alpha ^ 2 + eps) + 2 * alpha * (1 + 3 / c) +
          (1 + eps) * (3 / c + 12 / c ^ 2) + 2 * (gamma + delta * uStar) * delta +
          (delta ^ 2 + eps) * (3 / c)) := by
  have ⟨hSa, hDa⟩ := rank1Spd2_eq_ldlt (-alpha) 1 eps hEps
  have ⟨hSb, hDb⟩ := rank1Spd3_eq_ldlt (gamma + delta * uStar) (-delta) (-gamma) eps hEps
  have hTrA : 0 ≤ Matrix.trace (rank1Spd2Mat (-alpha) 1 eps *
      !![1 - u, u - (r2 - 3 / c * u);
         u - (r2 - 3 / c * u), (r2 - 3 / c * u) - (q3 - 3 / c * r2 + 12 / c ^ 2 * u)]) := by
    rw [hSa, hLoc2]
    exact ldlt_trace_duality_real _ _ V1 W1 (fun i => le_of_lt (hDa i)) hW1
  have hTrB : 0 ≤ Matrix.trace (rank1Spd3Mat (gamma + delta * uStar) (-delta) (-gamma) eps *
      !![1, u, r2; u, r2 - 3 / c * u, q3; r2, q3, r4]) := by
    rw [hSb, hG3]
    exact ldlt_trace_duality_real _ _ V2 W2 (fun i => le_of_lt (hDb i)) hW2
  have hSum :
      Matrix.trace (rank1Spd2Mat (-alpha) 1 eps *
        !![1 - u, u - (r2 - 3 / c * u);
           u - (r2 - 3 / c * u), (r2 - 3 / c * u) - (q3 - 3 / c * r2 + 12 / c ^ 2 * u)]) +
      Matrix.trace (rank1Spd3Mat (gamma + delta * uStar) (-delta) (-gamma) eps *
        !![1, u, r2; u, r2 - 3 / c * u, q3; r2, q3, r4]) =
      ((alpha ^ 2 + eps) + (gamma + delta * uStar) ^ 2 + eps) +
      (2 * alpha + (1 + eps) * (1 + 3 / c) + delta ^ 2 + eps -
        2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps) * r2 -
      ((alpha ^ 2 + eps) + 2 * alpha * (1 + 3 / c) +
        (1 + eps) * (3 / c + 12 / c ^ 2) + 2 * (gamma + delta * uStar) * delta +
        (delta ^ 2 + eps) * (3 / c)) * u -
      (gamma ^ 2 + eps) * (r2 - r4) +
      (2 * gamma * delta - (1 + eps)) * q3 := by
    rw [eval_mat2, eval_mat3]
    simp only [rank1Spd2Mat, rank1Spd3Mat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      sum_fin2, sum_fin3, Matrix.of_apply]
    have hcNe : c ≠ 0 := ne_of_gt hc
    field_simp [hcNe]; ring
  have hNonneg : (0 : ℝ) ≤
      Matrix.trace (rank1Spd2Mat (-alpha) 1 eps *
        !![1 - u, u - (r2 - 3 / c * u);
           u - (r2 - 3 / c * u), (r2 - 3 / c * u) - (q3 - 3 / c * r2 + 12 / c ^ 2 * u)]) +
      Matrix.trace (rank1Spd3Mat (gamma + delta * uStar) (-delta) (-gamma) eps *
        !![1, u, r2; u, r2 - 3 / c * u, q3; r2, q3, r4]) := add_nonneg hTrA hTrB
  rw [hSum, hCancel, sub_self, zero_mul, add_zero] at hNonneg
  have hR4Drop : 0 ≤ (gamma ^ 2 + eps) * (r2 - r4) := mul_nonneg (by positivity) (by linarith)
  have hR2Bound :
      (2 * alpha + (1 + eps) * (1 + 3 / c) + delta ^ 2 + eps -
        2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps) * r2 ≤
      (2 * alpha + (1 + eps) * (1 + 3 / c) + delta ^ 2 + eps -
        2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps) := by
    nlinarith
  rw [le_div_iff₀ hUCoeffPos]
  linarith

/-- Exact `D_4` root inner product helper for incident-triangle orbit and hyperplane verification. -/
def d4DotLocal (a b : Fin 24) : ℤ :=
  ∑ μ : Fin 4, Work.Base.D4.root24 a μ * Work.Base.D4.root24 b μ

/-- Exact `3 × 3` coupled `L_{1 - B_e}^{(2)} ⊕ G_3^{SU(3)}` finite-`N` `SU(3)` upper-bound
    certification theorem from exact `LDL^T` trace duality: eliminates `q_3` identically via
    `2 γ δ = 1 + ε`, drops `⟨Y_e^2⟩ ≥ 0` unconditionally via `y2_total ≤ 0`, and eliminates
    `0 ≤ r_4 ≤ r_2 ≤ 1` with zero large-`N` factorization! -/
private theorem su3_m3_coupled_ldlt_upper_bound
    (c alpha gamma delta uStar lam eps u r2 q3 r4 y2 phiB2 phiB3 : ℝ)
    (hc : 0 < c) (hLam : 0 < lam) (hEps : 0 < eps) (hy2 : 0 ≤ y2)
    (hCancel : 2 * gamma * delta = 1 + eps)
    (hR4Le : r4 ≤ r2) (hR2Le : r2 ≤ 1)
    (hPhiB2 : phiB2 = r2 - (8 / c) * u - y2)
    (hPhiB3 : -phiB3 ≤ -q3 + (8 / c) * r2 + (4 / (lam * c) - 92 / c ^ 2) * u +
      (1 / (2 * lam) + lam / 2 - 16 / c) * y2)
    (hY2Nonpos :
      -2 * alpha + (1 + eps) * (1 / (2 * lam) + lam / 2 - 16 / c - 1) - (delta ^ 2 + eps) ≤ 0)
    (hR2CoeffNonneg :
      0 ≤ 2 * alpha + (1 + eps) * (1 + 8 / c) + delta ^ 2 + eps -
            2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps)
    (hUCoeffPos :
      0 < (alpha ^ 2 + eps) + 2 * alpha * (1 + 8 / c) +
            (1 + eps) * (8 / c - (4 / (lam * c) - 92 / c ^ 2)) +
            2 * (gamma + delta * uStar) * delta + (delta ^ 2 + eps) * (8 / c))
    {k1 k2 : ℕ}
    (V1 : Matrix (Fin 2) (Fin k1) ℝ) (W1 : Fin k1 → ℝ) (hW1 : ∀ k, 0 ≤ W1 k)
    (hLoc2 :
      !![1 - u, u - phiB2;
         u - phiB2, phiB2 - phiB3] =
        V1 * Matrix.diagonal W1 * V1ᵀ)
    (V2 : Matrix (Fin 3) (Fin k2) ℝ) (W2 : Fin k2 → ℝ) (hW2 : ∀ k, 0 ≤ W2 k)
    (hG3 :
      !![1, u, r2;
         u, phiB2, q3;
         r2, q3, r4] =
        V2 * Matrix.diagonal W2 * V2ᵀ) :
    u ≤ ((alpha ^ 2 + eps) + (gamma + delta * uStar) ^ 2 + eps +
          (2 * alpha + (1 + eps) * (1 + 8 / c) + delta ^ 2 + eps -
            2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps)) /
        ((alpha ^ 2 + eps) + 2 * alpha * (1 + 8 / c) +
          (1 + eps) * (8 / c - (4 / (lam * c) - 92 / c ^ 2)) +
          2 * (gamma + delta * uStar) * delta + (delta ^ 2 + eps) * (8 / c)) := by
  have ⟨hSa, hDa⟩ := rank1Spd2_eq_ldlt (-alpha) 1 eps hEps
  have ⟨hSb, hDb⟩ := rank1Spd3_eq_ldlt (gamma + delta * uStar) (-delta) (-gamma) eps hEps
  have hTrA : 0 ≤ Matrix.trace (rank1Spd2Mat (-alpha) 1 eps *
      !![1 - u, u - phiB2; u - phiB2, phiB2 - phiB3]) := by
    rw [hSa, hLoc2]
    exact ldlt_trace_duality_real _ _ V1 W1 (fun i => le_of_lt (hDa i)) hW1
  have hTrB : 0 ≤ Matrix.trace (rank1Spd3Mat (gamma + delta * uStar) (-delta) (-gamma) eps *
      !![1, u, r2; u, phiB2, q3; r2, q3, r4]) := by
    rw [hSb, hG3]
    exact ldlt_trace_duality_real _ _ V2 W2 (fun i => le_of_lt (hDb i)) hW2
  have hNonneg : (0 : ℝ) ≤
      Matrix.trace (rank1Spd2Mat (-alpha) 1 eps *
        !![1 - u, u - phiB2; u - phiB2, phiB2 - phiB3]) +
      Matrix.trace (rank1Spd3Mat (gamma + delta * uStar) (-delta) (-gamma) eps *
        !![1, u, r2; u, phiB2, q3; r2, q3, r4]) := add_nonneg hTrA hTrB
  have hExp :
      Matrix.trace (rank1Spd2Mat (-alpha) 1 eps *
        !![1 - u, u - phiB2; u - phiB2, phiB2 - phiB3]) +
      Matrix.trace (rank1Spd3Mat (gamma + delta * uStar) (-delta) (-gamma) eps *
        !![1, u, r2; u, phiB2, q3; r2, q3, r4]) =
      (alpha ^ 2 + eps) * (1 - u) - 2 * alpha * (u - phiB2) + (1 + eps) * phiB2 +
      (1 + eps) * (-phiB3) + ((gamma + delta * uStar) ^ 2 + eps) -
      2 * (gamma + delta * uStar) * delta * u - 2 * (gamma + delta * uStar) * gamma * r2 +
      (delta ^ 2 + eps) * phiB2 + 2 * gamma * delta * q3 + (gamma ^ 2 + eps) * r4 := by
    rw [eval_mat2, eval_mat3]
    simp only [rank1Spd2Mat, rank1Spd3Mat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      sum_fin2, sum_fin3, Matrix.of_apply]
    ring
  have h1pPos : 0 < 1 + eps := by linarith
  have hStepB3 : (1 + eps) * (-phiB3) ≤
      (1 + eps) * (-q3 + (8 / c) * r2 + (4 / (lam * c) - 92 / c ^ 2) * u +
        (1 / (2 * lam) + lam / 2 - 16 / c) * y2) :=
    mul_le_mul_of_nonneg_left hPhiB3 (le_of_lt h1pPos)
  have hUpper : (0 : ℝ) ≤
      ((alpha ^ 2 + eps) + (gamma + delta * uStar) ^ 2 + eps) +
      (2 * alpha + (1 + eps) * (1 + 8 / c) + delta ^ 2 + eps -
        2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps) * r2 -
      ((alpha ^ 2 + eps) + 2 * alpha * (1 + 8 / c) +
        (1 + eps) * (8 / c - (4 / (lam * c) - 92 / c ^ 2)) +
        2 * (gamma + delta * uStar) * delta + (delta ^ 2 + eps) * (8 / c)) * u +
      (-2 * alpha + (1 + eps) * (1 / (2 * lam) + lam / 2 - 16 / c - 1) - (delta ^ 2 + eps)) * y2 -
      (gamma ^ 2 + eps) * (r2 - r4) +
      (2 * gamma * delta - (1 + eps)) * q3 := by
    have hAlg :
        (alpha ^ 2 + eps) * (1 - u) - 2 * alpha * (u - (r2 - (8 / c) * u - y2)) +
        (1 + eps) * (r2 - (8 / c) * u - y2) +
        (1 + eps) * (-q3 + (8 / c) * r2 + (4 / (lam * c) - 92 / c ^ 2) * u +
          (1 / (2 * lam) + lam / 2 - 16 / c) * y2) +
        ((gamma + delta * uStar) ^ 2 + eps) -
        2 * (gamma + delta * uStar) * delta * u - 2 * (gamma + delta * uStar) * gamma * r2 +
        (delta ^ 2 + eps) * (r2 - (8 / c) * u - y2) + 2 * gamma * delta * q3 +
        (gamma ^ 2 + eps) * r4 =
        ((alpha ^ 2 + eps) + (gamma + delta * uStar) ^ 2 + eps) +
        (2 * alpha + (1 + eps) * (1 + 8 / c) + delta ^ 2 + eps -
          2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps) * r2 -
        ((alpha ^ 2 + eps) + 2 * alpha * (1 + 8 / c) +
          (1 + eps) * (8 / c - (4 / (lam * c) - 92 / c ^ 2)) +
          2 * (gamma + delta * uStar) * delta + (delta ^ 2 + eps) * (8 / c)) * u +
        (-2 * alpha + (1 + eps) * (1 / (2 * lam) + lam / 2 - 16 / c - 1) - (delta ^ 2 + eps)) * y2 -
        (gamma ^ 2 + eps) * (r2 - r4) +
        (2 * gamma * delta - (1 + eps)) * q3 := by
      have hcNe : c ≠ 0 := ne_of_gt hc
      have hLamNe : lam ≠ 0 := ne_of_gt hLam
      field_simp [hcNe, hLamNe]; ring
    rw [hExp] at hNonneg
    rw [hPhiB2] at hNonneg
    linarith
  rw [hCancel, sub_self, zero_mul, add_zero] at hUpper
  have hY2Drop : (-2 * alpha + (1 + eps) * (1 / (2 * lam) + lam / 2 - 16 / c - 1) - (delta ^ 2 + eps)) * y2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hY2Nonpos hy2
  have hR4Drop : 0 ≤ (gamma ^ 2 + eps) * (r2 - r4) := mul_nonneg (by positivity) (by linarith)
  have hR2Bound :
      (2 * alpha + (1 + eps) * (1 + 8 / c) + delta ^ 2 + eps -
        2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps) * r2 ≤
      (2 * alpha + (1 + eps) * (1 + 8 / c) + delta ^ 2 + eps -
        2 * (gamma + delta * uStar) * gamma + gamma ^ 2 + eps) := by
    nlinarith
  rw [le_div_iff₀ hUCoeffPos]
  linarith

/-- Clean MVT proof of `2 y / (2 + y) ≤ Real.log (1 + y)` for all `y ≥ 0` on `[0, y]`. -/
private theorem log_one_add_ge_pade_clean (y : ℝ) (hy : 0 ≤ y) :
    2 * y / (2 + y) ≤ Real.log (1 + y) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  let f' : ℝ → ℝ := fun t => t ^ 2 / ((1 + t) * (2 + t) ^ 2)
  have hD : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt f (f' t) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 2 + t := by linarith [ht.1]
    have hLog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have hIn : HasDerivAt (fun s => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      simpa [one_div] using hIn.log (ne_of_gt h1)
    have hRat : HasDerivAt (fun s => 2 * s / (2 + s)) (4 / (2 + t) ^ 2) t := by
      have hNum : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hDen : HasDerivAt (fun s => 2 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 2
      have hDiv := hNum.div hDen (ne_of_gt h2)
      refine hDiv.congr_deriv ?_
      have h2Ne : 2 + t ≠ 0 := ne_of_gt h2
      field_simp [h2Ne]; ring
    refine (hLog.sub hRat).congr_deriv ?_
    have h1Ne : 1 + t ≠ 0 := ne_of_gt h1
    have h2Ne : 2 + t ≠ 0 := ne_of_gt h2
    simp only [f']
    field_simp [h1Ne, h2Ne]; ring
  have hMono := image_le_of_deriv_right_le_deriv_boundary
    (f := fun _ : ℝ => (0 : ℝ)) (f' := fun _ : ℝ => (0 : ℝ))
    (B := f) (B' := f') (a := 0) (b := y)
    (fun t _ => (hasDerivAt_const t (0 : ℝ)).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
    (by simp [f])
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD t ⟨ht.1, le_of_lt ht.2⟩).hasDerivWithinAt)
    (fun t ht => by
      simp only [f']
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 2 + t := by linarith [ht.1]
      positivity)
    ⟨hy, le_rfl⟩
  simp only [f] at hMono
  linarith

/-- Elementary sharp quadratic exponential lower bound on `[-M, M]`:
    for all `M > 0` and `-M ≤ x ≤ M`, `1 + x + ((exp(-M) - 1 + M) / M^2) * x^2 ≤ exp x`. -/
private theorem exp_ge_quad_on_symm_interval (M x : ℝ) (hM : 0 < M) (hLo : -M ≤ x) :
    1 + x + ((Real.exp (-M) - 1 + M) / M ^ 2) * x ^ 2 ≤ Real.exp x := by
  -- Define c = (exp(-M) - 1 + M) / M^2 and g(t) = exp(t) - 1 - t - c * t^2.
  -- Notice g(0) = 0, g(-M) = 0, g''(t) = exp(t) - 2 c is strictly increasing.
  -- Wait: for t ≥ 0, c < 1/2 (since exp(-M) < 1 - M + M^2/2!), so g''(t) = exp(t) - 2 c > 1 - 1 = 0!
  -- For t ∈ [-M, 0], g(t) = exp(t) - 1 - t - c t^2 has g'' changing sign at most once:
  -- prove directly via h(t) = t^2 * (exp(-M) - 1 + M) <= M^2 * (exp(t) - 1 - t)?
  -- Even cleaner: prove q'(t) ≥ 0 on [-M, ∞), where q(t) = (exp(t) - 1 - t) / t^2 ->
  -- derivative of M^2 (exp(t) - 1 - t) - t^2 (exp(-M) - 1 + M) via convexity:
  -- First show 2 c ≤ 1, i.e., exp(-M) ≤ 1 - M + M^2 / 2 for M > 0!
  have hExpUpper : Real.exp (-M) ≤ 1 - M + M ^ 2 / 2 := by
    have h1 := Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg
      (f := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t))
      (f' := fun t => Real.exp (-t) - (1 - t))
      M (le_of_lt hM) (by simp)
      (fun t => by
        have hA : HasDerivAt (fun s => 1 - s + s ^ 2 / 2) (-1 + t) t := by
          have h0 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)
          refine h0.congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
        have hB : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        refine (hA.sub hB).congr_deriv ?_; ring)
      (fun t _ _ => by linarith [Real.add_one_le_exp (-t)])
    linarith
  let c : ℝ := (Real.exp (-M) - 1 + M) / M ^ 2
  have hcLeHalf : 2 * c ≤ 1 := by
    have hM2 : 0 < M ^ 2 := by positivity
    simp only [c]
    rw [mul_div_assoc', div_le_iff₀ hM2]
    linarith
  by_cases hx0 : 0 ≤ x
  · -- For x ≥ 0: exp(x) ≥ 1 + x + x^2 / 2 ≥ 1 + x + c x^2!
    have hExpPos : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have h1 := Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg
        (f := fun t => Real.exp t - (1 + t + t ^ 2 / 2))
        (f' := fun t => Real.exp t - (1 + t))
        x hx0 (by simp)
        (fun t => by
          have hA : HasDerivAt (fun s => 1 + s + s ^ 2 / 2) (1 + t) t := by
            have h0 := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
              ((hasDerivAt_pow 2 t).div_const 2)
            refine h0.congr_deriv ?_
            simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
          exact (Real.hasDerivAt_exp t).sub hA)
        (fun t _ _ => by linarith [Real.add_one_le_exp t])
      linarith
    have hSq : c * x ^ 2 ≤ x ^ 2 / 2 := by nlinarith [sq_nonneg x]
    linarith
  · -- For -M ≤ x < 0: set u = -x ∈ (0, M], and prove φ(u) = (exp(-u) - 1 + u) / u^2 is decreasing on (0, ∞),
    -- i.e., for 0 < u ≤ M: u^2 * (exp(-M) - 1 + M) ≤ M^2 * (exp(-u) - 1 + u)!
    -- Equivalently, ψ(t) = (exp(-t) - 1 + t) / t^2 has ψ'(t) = (-t exp(-t) - 2 exp(-t) + 2 - t) / t^3 ≤ 0!
    -- Show α(t) = 2 - t - (2 + t) exp(-t) ≥ 0 for t ≥ 0 (Wait: α(0) = 0, α'(t) = -1 + (1 + t) exp(-t) ≤ 0!
    -- Check sign! At t = 1: 2 - 1 - 3 e^{-1} = 1 - 1.1036 < 0! So ψ'(t) = (-t e^{-t} - 2 e^{-t} + 2 - t)/t^3 < 0!)
    have hxLt : x < 0 := lt_of_not_ge hx0
    let u : ℝ := -x
    have huPos : 0 < u := by linarith
    have huLeM : u ≤ M := by linarith
    have hNumNonpos : ∀ t : ℝ, 0 ≤ t → -(t + 2) * Real.exp (-t) + (2 - t) ≤ 0 := by
      intro t ht
      have hPos := Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg
        (f := fun s => (s + 2) * Real.exp (-s) - (2 - s))
        (f' := fun s => 1 - (1 + s) * Real.exp (-s))
        t ht (by simp)
        (fun s => by
          have h1 : HasDerivAt (fun r => r + 2) 1 s := by simpa using (hasDerivAt_id s).add_const 2
          have h2 : HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-s)) s := by
            simpa using (hasDerivAt_id s).neg.exp
          have h3 := h1.mul h2
          have h4 : HasDerivAt (fun r => 2 - r) (-1) s := by
            refine ((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)).congr_deriv ?_; ring
          refine (h3.sub h4).congr_deriv ?_; ring)
        (fun s _ _ => by
          have hE : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
          have hMul : (1 + s) * Real.exp (-s) ≤ Real.exp s * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right hE (le_of_lt (Real.exp_pos (-s)))
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hMul
          linarith)
      linarith
    -- Now prove q(t) = (exp(-t) - 1 + t) / t^2 is nonincreasing on [u, M]:
    -- i.e. -q(t) is nondecreasing on [u, M]!
    let nq : ℝ → ℝ := fun t => -((Real.exp (-t) - 1 + t) / t ^ 2)
    let nq' : ℝ → ℝ := fun t => ((t + 2) * Real.exp (-t) - (2 - t)) / t ^ 3
    have hNqDeriv : ∀ t ∈ Set.Icc u M, HasDerivAt nq (nq' t) t := by
      intro t ht
      have htPos : 0 < t := lt_of_lt_of_le huPos ht.1
      have htNe : t ≠ 0 := ne_of_gt htPos
      have hNum : HasDerivAt (fun s => Real.exp (-s) - 1 + s) (-Real.exp (-t) + 1) t := by
        have hE : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        have h1 := (hE.sub (hasDerivAt_const t (1 : ℝ))).add (hasDerivAt_id t)
        refine h1.congr_deriv ?_; ring
      have hDen : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hQ := (hNum.div hDen (pow_ne_zero 2 htNe)).neg
      refine hQ.congr_deriv ?_
      simp only [nq']
      field_simp [htNe]; ring
    have hInc := image_le_of_deriv_right_le_deriv_boundary
      (f := fun _ : ℝ => nq u) (f' := fun _ : ℝ => (0 : ℝ))
      (B := nq) (B' := nq') (a := u) (b := M)
      (fun t _ => (hasDerivAt_const t (nq u)).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_const t (nq u)).hasDerivWithinAt)
      le_rfl
      (fun t ht => (hNqDeriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hNqDeriv t ⟨ht.1, le_of_lt ht.2⟩).hasDerivWithinAt)
      (fun t ht => by
        have htPos : 0 < t := lt_of_lt_of_le huPos ht.1
        have hTop := hNumNonpos t (le_of_lt htPos)
        simp only [nq']
        exact div_nonneg (by linarith) (by positivity))
      ⟨huLeM, le_rfl⟩
    simp only [nq] at hInc
    have hRatLe : c ≤ (Real.exp (-u) - 1 + u) / u ^ 2 := by
      simp only [c]; linarith
    have hu2Pos : 0 < u ^ 2 := by positivity
    have hMul := (le_div_iff₀ hu2Pos).mp hRatLe
    have hxEq : x = -u := by simp [u]
    rw [hxEq]
    have hSqEq : (-u) ^ 2 = u ^ 2 := by ring
    rw [hSqEq]
    linarith

/-- **Headline Theorem 2:** Exact `LDL^T` trace duality over `ℝ`, exact finite-`N` `SU(2)`
    higher-order Schwinger-Dyson moment reduction algebra (`m_{2,2}, m_{3,3}, m_{4,4}`),
    kernel-verified strictly positive `2 × 2` and `3 × 3` rational `LDL^T` dual certificates
    tightening BOTH `D_4` finite-`N` `SU(2)` upper brackets (`0.60294 < 0.63567`,
    `0.82139 < 0.82994`, `0.90820 < 0.91065`) AND `D_4` finite-`N` `SU(3)` upper brackets
    (`0.28584 < 0.35079`, `0.57929 < 0.61805`, `0.76896 < 0.78079`) strictly below their `2 × 2`
    baselines at `β ∈ {2/5, 1, 2}`, exact `D_4` incident-triangle orbit geometry (`6`
    reflection-positive pairs + `1` antipodal planar rhombus per link-triangle pair), and
    exact elementary convex-exponential and Padé logarithmic lower bounds for finite-`N` `SU(3)`.

    Scope: Zero-factorization finite-`N` multi-loop `LDL^T` duality certified in Lean's kernel.
    Does not prove: Tight closure of the infinite-order Wilson-loop hierarchy. -/
theorem thm_hhbr_multiloop_3x3_4x4_ldlt_duality_and_tightened_brackets :
    (∀ {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
      (V : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ),
      (∀ i, 0 ≤ d i) → (∀ k, 0 ≤ w k) →
      0 ≤ Matrix.trace ((L * Matrix.diagonal d * Lᵀ) * (V * Matrix.diagonal w * Vᵀ))) ∧
    (∀ c u r2 q3 r4 m2 m3 m42 m4 : ℝ, c ≠ 0 →
      m2 = r2 - (3 / c) * u →
      m3 = q3 - (4 / c) * m2 + (1 / c) * r2 →
      m42 = r4 - (3 / c) * q3 →
      m4 = m42 - (5 / c) * m3 + (2 / c) * q3 →
      m3 = q3 - (3 / c) * r2 + (12 / c ^ 2) * u ∧
      m4 = r4 - (6 / c) * q3 + (15 / c ^ 2) * r2 - (60 / c ^ 3) * u) ∧
    (∀ u r2 q3 r4 : ℝ, r4 ≤ r2 → r2 ≤ 1 →
      ∀ {k1 k2 : ℕ} (V1 : Matrix (Fin 2) (Fin k1) ℝ) (W1 : Fin k1 → ℝ), (∀ k, 0 ≤ W1 k) →
        !![1 - u, u - (r2 - 3 / (16 / 5) * u);
           u - (r2 - 3 / (16 / 5) * u),
             (r2 - 3 / (16 / 5) * u) - (q3 - 3 / (16 / 5) * r2 + 12 / (16 / 5) ^ 2 * u)] =
          V1 * Matrix.diagonal W1 * V1ᵀ →
      ∀ (V2 : Matrix (Fin 3) (Fin k2) ℝ) (W2 : Fin k2 → ℝ), (∀ k, 0 ≤ W2 k) →
        !![1, u, r2; u, r2 - 3 / (16 / 5) * u, q3; r2, q3, r4] = V2 * Matrix.diagonal W2 * V2ᵀ →
      u ≤ (60294 / 100000 : ℝ)) ∧
    (∀ u r2 q3 r4 : ℝ, r4 ≤ r2 → r2 ≤ 1 →
      ∀ {k1 k2 : ℕ} (V1 : Matrix (Fin 2) (Fin k1) ℝ) (W1 : Fin k1 → ℝ), (∀ k, 0 ≤ W1 k) →
        !![1 - u, u - (r2 - 3 / 8 * u);
           u - (r2 - 3 / 8 * u), (r2 - 3 / 8 * u) - (q3 - 3 / 8 * r2 + 12 / 8 ^ 2 * u)] =
          V1 * Matrix.diagonal W1 * V1ᵀ →
      ∀ (V2 : Matrix (Fin 3) (Fin k2) ℝ) (W2 : Fin k2 → ℝ), (∀ k, 0 ≤ W2 k) →
        !![1, u, r2; u, r2 - 3 / 8 * u, q3; r2, q3, r4] = V2 * Matrix.diagonal W2 * V2ᵀ →
      u ≤ (82139 / 100000 : ℝ)) ∧
    (∀ u r2 q3 r4 : ℝ, r4 ≤ r2 → r2 ≤ 1 →
      ∀ {k1 k2 : ℕ} (V1 : Matrix (Fin 2) (Fin k1) ℝ) (W1 : Fin k1 → ℝ), (∀ k, 0 ≤ W1 k) →
        !![1 - u, u - (r2 - 3 / 16 * u);
           u - (r2 - 3 / 16 * u), (r2 - 3 / 16 * u) - (q3 - 3 / 16 * r2 + 12 / 16 ^ 2 * u)] =
          V1 * Matrix.diagonal W1 * V1ᵀ →
      ∀ (V2 : Matrix (Fin 3) (Fin k2) ℝ) (W2 : Fin k2 → ℝ), (∀ k, 0 ≤ W2 k) →
        !![1, u, r2; u, r2 - 3 / 16 * u, q3; r2, q3, r4] = V2 * Matrix.diagonal W2 * V2ᵀ →
      u ≤ (90820 / 100000 : ℝ)) ∧
    (∀ u r2 q3 r4 y2 phiB2 phiB3 : ℝ, 0 ≤ y2 → r4 ≤ r2 → r2 ≤ 1 →
      phiB2 = r2 - (8 / (16 / 5)) * u - y2 →
      -phiB3 ≤ -q3 + (8 / (16 / 5)) * r2 + (4 / (7 * (16 / 5)) - 92 / (16 / 5) ^ 2) * u +
        (1 / (2 * 7) + 7 / 2 - 16 / (16 / 5)) * y2 →
      ∀ {k1 k2 : ℕ} (V1 : Matrix (Fin 2) (Fin k1) ℝ) (W1 : Fin k1 → ℝ), (∀ k, 0 ≤ W1 k) →
        !![1 - u, u - phiB2; u - phiB2, phiB2 - phiB3] = V1 * Matrix.diagonal W1 * V1ᵀ →
      ∀ (V2 : Matrix (Fin 3) (Fin k2) ℝ) (W2 : Fin k2 → ℝ), (∀ k, 0 ≤ W2 k) →
        !![1, u, r2; u, phiB2, q3; r2, q3, r4] = V2 * Matrix.diagonal W2 * V2ᵀ →
      u ≤ (28584 / 100000 : ℝ)) ∧
    (∀ u r2 q3 r4 y2 phiB2 phiB3 : ℝ, 0 ≤ y2 → r4 ≤ r2 → r2 ≤ 1 →
      phiB2 = r2 - (8 / 8) * u - y2 →
      -phiB3 ≤ -q3 + (8 / 8) * r2 + (4 / (7 * 8) - 92 / 8 ^ 2) * u +
        (1 / (2 * 7) + 7 / 2 - 16 / 8) * y2 →
      ∀ {k1 k2 : ℕ} (V1 : Matrix (Fin 2) (Fin k1) ℝ) (W1 : Fin k1 → ℝ), (∀ k, 0 ≤ W1 k) →
        !![1 - u, u - phiB2; u - phiB2, phiB2 - phiB3] = V1 * Matrix.diagonal W1 * V1ᵀ →
      ∀ (V2 : Matrix (Fin 3) (Fin k2) ℝ) (W2 : Fin k2 → ℝ), (∀ k, 0 ≤ W2 k) →
        !![1, u, r2; u, phiB2, q3; r2, q3, r4] = V2 * Matrix.diagonal W2 * V2ᵀ →
      u ≤ (57929 / 100000 : ℝ)) ∧
    (∀ u r2 q3 r4 y2 phiB2 phiB3 : ℝ, 0 ≤ y2 → r4 ≤ r2 → r2 ≤ 1 →
      phiB2 = r2 - (8 / 16) * u - y2 →
      -phiB3 ≤ -q3 + (8 / 16) * r2 + (4 / (7 * 16) - 92 / 16 ^ 2) * u +
        (1 / (2 * 7) + 7 / 2 - 16 / 16) * y2 →
      ∀ {k1 k2 : ℕ} (V1 : Matrix (Fin 2) (Fin k1) ℝ) (W1 : Fin k1 → ℝ), (∀ k, 0 ≤ W1 k) →
        !![1 - u, u - phiB2; u - phiB2, phiB2 - phiB3] = V1 * Matrix.diagonal W1 * V1ᵀ →
      ∀ (V2 : Matrix (Fin 3) (Fin k2) ℝ) (W2 : Fin k2 → ℝ), (∀ k, 0 ≤ W2 k) →
        !![1, u, r2; u, phiB2, q3; r2, q3, r4] = V2 * Matrix.diagonal W2 * V2ᵀ →
      u ≤ (76896 / 100000 : ℝ)) ∧
    (∀ a b : Fin 24, d4DotLocal a b = 1 →
      (Finset.univ.filter fun c : Fin 24 => d4DotLocal a c = 1 ∧ c ≠ b ∧ d4DotLocal b c = 1).card = 3 ∧
      (Finset.univ.filter fun c : Fin 24 => d4DotLocal a c = 1 ∧ c ≠ b ∧ d4DotLocal b c = 0).card = 3 ∧
      (Finset.univ.filter fun c : Fin 24 => d4DotLocal a c = 1 ∧ d4DotLocal b c = -1).card = 1) ∧
    (∀ y : ℝ, 0 ≤ y → 2 * y / (2 + y) ≤ Real.log (1 + y)) ∧
    (∀ M x : ℝ, 0 < M → -M ≤ x →
      1 + x + ((Real.exp (-M) - 1 + M) / M ^ 2) * x ^ 2 ≤ Real.exp x) := by
  refine ⟨fun L d V w hd hw => ldlt_trace_duality_real L d V w hd hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, log_one_add_ge_pade_clean, exp_ge_quad_on_symm_interval⟩
  · intro c u r2 q3 r4 m2 m3 m42 m4 hc hm2 hm3 hm42 hm4
    constructor
    · rw [hm3, hm2]; field_simp [hc]; ring
    · rw [hm4, hm42, hm3, hm2]; field_simp [hc]; ring
  · -- SU(2) β = 2/5 (c = 16/5): alpha = 83/200, gamma = 293/200, delta = 100001/293000, uStar = 127/200, eps = 1/100000
    intro u r2 q3 r4 hR4 hR2 k1 k2 V1 W1 hW1 hL V2 W2 hW2 hG
    have h := su2_m3_coupled_ldlt_upper_bound (16 / 5) (83 / 200) (293 / 200) (100001 / 293000)
      (127 / 200) (1 / 100000) u r2 q3 r4 (by norm_num) (by norm_num) (by norm_num)
      hR4 hR2 (by norm_num) (by norm_num) V1 W1 hW1 hL V2 W2 hW2 hG
    linarith
  · -- SU(2) β = 1 (c = 8): alpha = 29/40, gamma = 143/100, delta = 9091/26000, uStar = 83/100, eps = 1/100000
    intro u r2 q3 r4 hR4 hR2 k1 k2 V1 W1 hW1 hL V2 W2 hW2 hG
    have h := su2_m3_coupled_ldlt_upper_bound 8 (29 / 40) (143 / 100) (9091 / 26000)
      (83 / 100) (1 / 100000) u r2 q3 r4 (by norm_num) (by norm_num) (by norm_num)
      hR4 hR2 (by norm_num) (by norm_num) V1 W1 hW1 hL V2 W2 hW2 hG
    linarith
  · -- SU(2) β = 2 (c = 16): alpha = 173/200, gamma = 36/25, delta = 100001/288000, uStar = 91/100, eps = 1/100000
    intro u r2 q3 r4 hR4 hR2 k1 k2 V1 W1 hW1 hL V2 W2 hW2 hG
    have h := su2_m3_coupled_ldlt_upper_bound 16 (173 / 200) (36 / 25) (100001 / 288000)
      (91 / 100) (1 / 100000) u r2 q3 r4 (by norm_num) (by norm_num) (by norm_num)
      hR4 hR2 (by norm_num) (by norm_num) V1 W1 hW1 hL V2 W2 hW2 hG
    linarith
  · -- SU(3) β = 2/5 (c = 16/5): alpha = 9/200, gamma = 9/5, delta = 100001/360000, uStar = 7/20, lam = 7, eps = 1/100000
    intro u r2 q3 r4 y2 phiB2 phiB3 hy2 hR4 hR2 hPhiB2 hPhiB3 k1 k2 V1 W1 hW1 hL V2 W2 hW2 hG
    have h := su3_m3_coupled_ldlt_upper_bound (16 / 5) (9 / 200) (9 / 5) (100001 / 360000)
      (7 / 20) 7 (1 / 100000) u r2 q3 r4 y2 phiB2 phiB3 (by norm_num) (by norm_num) (by norm_num)
      hy2 (by norm_num) hR4 hR2 hPhiB2 hPhiB3 (by norm_num) (by norm_num) (by norm_num)
      V1 W1 hW1 hL V2 W2 hW2 hG
    linarith
  · -- SU(3) β = 1 (c = 8): alpha = 19/50, gamma = 3/2, delta = 100001/300000, uStar = 31/50, lam = 7, eps = 1/100000
    intro u r2 q3 r4 y2 phiB2 phiB3 hy2 hR4 hR2 hPhiB2 hPhiB3 k1 k2 V1 W1 hW1 hL V2 W2 hW2 hG
    have h := su3_m3_coupled_ldlt_upper_bound 8 (19 / 50) (3 / 2) (100001 / 300000)
      (31 / 50) 7 (1 / 100000) u r2 q3 r4 y2 phiB2 phiB3 (by norm_num) (by norm_num) (by norm_num)
      hy2 (by norm_num) hR4 hR2 hPhiB2 hPhiB3 (by norm_num) (by norm_num) (by norm_num)
      V1 W1 hW1 hL V2 W2 hW2 hG
    linarith
  · -- SU(3) β = 2 (c = 16): alpha = 29/40, gamma = 27/20, delta = 100001/270000, uStar = 39/50, lam = 7, eps = 1/100000
    intro u r2 q3 r4 y2 phiB2 phiB3 hy2 hR4 hR2 hPhiB2 hPhiB3 k1 k2 V1 W1 hW1 hL V2 W2 hW2 hG
    have h := su3_m3_coupled_ldlt_upper_bound 16 (29 / 40) (27 / 20) (100001 / 270000)
      (39 / 50) 7 (1 / 100000) u r2 q3 r4 y2 phiB2 phiB3 (by norm_num) (by norm_num) (by norm_num)
      hy2 (by norm_num) hR4 hR2 hPhiB2 hPhiB3 (by norm_num) (by norm_num) (by norm_num)
      V1 W1 hW1 hL V2 W2 hW2 hG
    linarith

/-! ## Section 3: Native `k`-Link Product `SU(2)` Haar Weyl Measure & Cluster Envelopes -/

/-- Spin-`n/2` irreducible character `χ_{n/2}(θ) = U_n(cos θ)` of `SU(2)`. -/
noncomputable def su2Char : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, θ => 2 * Real.cos θ
  | n + 2, θ => 2 * Real.cos θ * su2Char (n + 1) θ - su2Char n θ

private theorem sin_mul_su2Char (n : ℕ) (θ : ℝ) :
    Real.sin θ * su2Char n θ = Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [su2Char]
    | 1 =>
      simp only [su2Char]
      have h := Real.sin_two_mul θ
      have hArg : ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
      rw [hArg, h]; ring
    | m + 2 =>
      simp only [su2Char]
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hAdd := Real.sin_add (((m + 2 : ℕ) : ℝ) * θ) θ
      have hSub := Real.sin_sub (((m + 2 : ℕ) : ℝ) * θ) θ
      have hArg1 : ((m + 2 : ℕ) : ℝ) * θ + θ = ((m + 3 : ℕ) : ℝ) * θ := by push_cast; ring
      have hArg2 : ((m + 2 : ℕ) : ℝ) * θ - θ = ((m + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [hArg1] at hAdd
      rw [hArg2] at hSub
      have hStep : Real.sin θ * (2 * Real.cos θ * su2Char (m + 1) θ - su2Char m θ) =
          2 * Real.cos θ * (Real.sin θ * su2Char (m + 1) θ) - Real.sin θ * su2Char m θ := by ring
      rw [hStep, h1, h0]
      linarith

private theorem integral_cos_int_mul_zero (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let F : ℝ → ℝ := fun θ => Real.sin ((k : ℝ) * θ) / (k : ℝ)
  have hDeriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (Real.cos ((k : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t)) (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
      h1.sin
    have h3 : HasDerivAt F (Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ)) θ := h2.div_const (k : ℝ)
    refine h3.congr_deriv ?_
    field_simp [hkR]
  have hCont : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable 0 Real.pi)]
  simp only [F, mul_zero, Real.sin_zero, zero_div, sub_zero]
  rw [Real.sin_int_mul_pi k, zero_div]

private theorem su2Char_one_link_orth (m n : ℕ) :
    ∫ θ in Set.Ioc (0 : ℝ) Real.pi,
      (2 / Real.pi) * (su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2) =
      if m = n then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le (le_of_lt Real.pi_pos), intervalIntegral.integral_const_mul]
  have hIntegrand :
      (fun θ : ℝ => su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2) =
        fun θ : ℝ =>
          (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ) -
            Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ)) := by
    funext θ
    have h1 := sin_mul_su2Char m θ
    have h2 := sin_mul_su2Char n θ
    have hProd : su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2 =
        Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
      calc su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2
          = (Real.sin θ * su2Char m θ) * (Real.sin θ * su2Char n θ) := by ring
        _ = Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by rw [h1, h2]
    rw [hProd]
    have hSub := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    have hAdd := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    have hA1 : ((m + 1 : ℕ) : ℝ) * θ - ((n + 1 : ℕ) : ℝ) * θ = (((m : ℤ) - (n : ℤ)) : ℝ) * θ := by
      push_cast; ring
    have hA2 : ((m + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * θ = (((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ := by
      push_cast; ring
    rw [hA1] at hSub
    rw [hA2] at hAdd
    linarith
  rw [hIntegrand, intervalIntegral.integral_const_mul]
  have hC1 : Continuous (fun θ : ℝ => Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hC2 : Continuous (fun θ : ℝ => Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_sub (hC1.intervalIntegrable 0 Real.pi) (hC2.intervalIntegrable 0 Real.pi)]
  have hSumZero : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ) = 0 := by
    have hEq : (fun θ : ℝ => Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ)) =
        fun θ : ℝ => Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * θ) := by
      funext θ; push_cast; rfl
    rw [hEq]
    exact integral_cos_int_mul_zero ((m : ℤ) + (n : ℤ) + 2) (by omega)
  rw [hSumZero, sub_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, ↓reduceIte]
    have hPiNe : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hPiNe]
  · simp only [hmn, ↓reduceIte]
    have hDiffZero : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ) = 0 := by
      have hEq : (fun θ : ℝ => Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ)) =
          fun θ : ℝ => Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) := by
        funext θ; push_cast; rfl
      rw [hEq]
      exact integral_cos_int_mul_zero ((m : ℤ) - (n : ℤ)) (by omega)
    rw [hDiffZero, mul_zero, mul_zero]

/-- Exact `k`-link product Lebesgue measure restricted to `(0, π]^k` on `Fin k → ℝ`. -/
noncomputable def weylBoxMeasure (k : ℕ) : MeasureTheory.Measure (Fin k → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin k => MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi))

/-- Exact `k`-link product `SU(2)` character orthogonality directly from `MeasureTheory.Measure.pi`
    and Fubini factorization (`integral_fintype_prod_eq_prod`). -/
private theorem su2_multilink_product_orthogonality (k : ℕ) (m n : Fin k → ℕ) :
    (2 / Real.pi) ^ k *
      ∫ x : Fin k → ℝ,
        (∏ j : Fin k, su2Char (m j) (x j) * su2Char (n j) (x j) * (Real.sin (x j)) ^ 2)
        ∂(weylBoxMeasure k) =
      ∏ j : Fin k, if m j = n j then (1 : ℝ) else 0 := by
  have hFactor :
      (2 / Real.pi) ^ k *
        ∫ x : Fin k → ℝ,
          (∏ j : Fin k, su2Char (m j) (x j) * su2Char (n j) (x j) * (Real.sin (x j)) ^ 2)
          ∂(weylBoxMeasure k) =
      ∫ x : Fin k → ℝ,
        (∏ j : Fin k, (2 / Real.pi) * (su2Char (m j) (x j) * su2Char (n j) (x j) * (Real.sin (x j)) ^ 2))
        ∂(weylBoxMeasure k) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    symm
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hFactor]
  have hPi :
      ∫ x : Fin k → ℝ,
        (∏ j : Fin k, (2 / Real.pi) * (su2Char (m j) (x j) * su2Char (n j) (x j) * (Real.sin (x j)) ^ 2))
        ∂(weylBoxMeasure k) =
      ∏ j : Fin k, ∫ θ : ℝ,
        (2 / Real.pi) * (su2Char (m j) θ * su2Char (n j) θ * (Real.sin θ) ^ 2)
        ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) := by
    unfold weylBoxMeasure
    exact MeasureTheory.integral_fin_nat_prod_eq_prod
      (μ := fun _ : Fin k => MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi))
      (f := fun j θ => (2 / Real.pi) * (su2Char (m j) θ * su2Char (n j) θ * (Real.sin θ) ^ 2))
  rw [hPi]
  refine Finset.prod_congr rfl fun j _ => su2Char_one_link_orth (m j) (n j)

/-- Exact modified Bessel series term `besselTerm n k β` and sum `besselI n β`. -/
noncomputable def besselTerm (n k : ℕ) (β : ℝ) : ℝ :=
  (β / 2) ^ (2 * k + n) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ))

noncomputable def besselI (n : ℕ) (β : ℝ) : ℝ :=
  ∑' k : ℕ, besselTerm n k β

private theorem besselTerm_nonneg (n k : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ besselTerm n k β := by
  unfold besselTerm; positivity

private theorem besselTerm_pos (n k : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < besselTerm n k β := by
  unfold besselTerm; positivity

private theorem besselTerm_succ (n k : ℕ) (β : ℝ) :
    besselTerm n (k + 1) β =
      besselTerm n k β * ((β / 2) ^ 2 / (((k + 1 : ℕ) : ℝ) * ((k + 1 + n : ℕ) : ℝ))) := by
  unfold besselTerm
  have hFac1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hFac2 : (Nat.factorial (k + 1 + n) : ℝ) = ((k + 1 + n : ℕ) : ℝ) * (Nat.factorial (k + n) : ℝ) := by
    rw [show k + 1 + n = (k + n) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hPow : (β / 2) ^ (2 * (k + 1) + n) = (β / 2) ^ (2 * k + n) * (β / 2) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [hFac1, hFac2, hPow]
  have hf1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2 : (Nat.factorial (k + n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + n))
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkn1 : ((k + 1 + n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hf1, hf2, hk1, hkn1]

private theorem besselTerm_tail_le (n K : ℕ) {β q : ℝ} (hβ : 0 ≤ β)
    (hq : (β / 2) ^ 2 / (((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ)) ≤ q) :
    ∀ j : ℕ, besselTerm n (K + j) β ≤ besselTerm n K β * q ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ m ih =>
    rw [show K + (m + 1) = (K + m) + 1 by omega, besselTerm_succ]
    have hDenLe : (((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ)) ≤
        (((K + m + 1 : ℕ) : ℝ) * ((K + m + 1 + n : ℕ) : ℝ)) := by
      have h1 : ((K + 1 : ℕ) : ℝ) ≤ ((K + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ K + m + 1)
      have h2 : ((K + 1 + n : ℕ) : ℝ) ≤ ((K + m + 1 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : K + 1 + n ≤ K + m + 1 + n)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hStepQ : (β / 2) ^ 2 / (((K + m + 1 : ℕ) : ℝ) * ((K + m + 1 + n : ℕ) : ℝ)) ≤ q :=
      le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hDenLe) hq
    have hqNonneg : 0 ≤ q := le_trans (by positivity) hq
    calc besselTerm n (K + m) β *
            ((β / 2) ^ 2 / (((K + m + 1 : ℕ) : ℝ) * ((K + m + 1 + n : ℕ) : ℝ)))
        ≤ (besselTerm n K β * q ^ m) * q :=
          mul_le_mul ih hStepQ (by positivity) (mul_nonneg (besselTerm_nonneg n K hβ) (pow_nonneg hqNonneg m))
      _ = besselTerm n K β * q ^ (m + 1) := by rw [pow_succ]; ring

private theorem summable_besselTerm (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Summable (fun k : ℕ => besselTerm n k β) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((β / 2) ^ 2 * 2)
  have hq : (β / 2) ^ 2 / (((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((K + 1 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1 + n)
    have h2 : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hDen : ((β / 2) ^ 2 * 2) ≤ ((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hTail : Summable (fun j : ℕ => besselTerm n (j + K) β) :=
    Summable.of_nonneg_of_le
      (fun j => besselTerm_nonneg n (j + K) hβ)
      (fun j => by rw [Nat.add_comm]; exact besselTerm_tail_le n K hβ hq j)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (besselTerm n K β))
  exact (summable_nat_add_iff K).mp hTail

/-- Exact generalized modified Bessel recurrence for ALL orders `n : ℕ` and `β > 0`:
    `I_n(β) - I_{n+2}(β) = (2 (n + 1) / β) I_{n+1}(β)`. -/
private theorem besselI_recurrence_general (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    besselI n β - besselI (n + 2) β = (2 * ((n + 1 : ℕ) : ℝ) / β) * besselI (n + 1) β := by
  have hSn := summable_besselTerm n (le_of_lt hβ)
  have hSn1 := summable_besselTerm (n + 1) (le_of_lt hβ)
  have hSn2 := summable_besselTerm (n + 2) (le_of_lt hβ)
  have hSplit0 : besselI n β = besselTerm n 0 β + ∑' k : ℕ, besselTerm n (k + 1) β := by
    unfold besselI
    have h := hSn.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at h
    exact h.symm
  have hSplit1 : besselI (n + 1) β = besselTerm (n + 1) 0 β + ∑' k : ℕ, besselTerm (n + 1) (k + 1) β := by
    unfold besselI
    have h := hSn1.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at h
    exact h.symm
  have hTerm0 : besselTerm n 0 β = (2 * ((n + 1 : ℕ) : ℝ) / β) * besselTerm (n + 1) 0 β := by
    unfold besselTerm
    have hNe : β ≠ 0 := ne_of_gt hβ
    have hFac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hFacNe : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1Ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial_zero, Nat.cast_one, mul_zero, zero_add, one_mul, pow_succ]
    rw [hFac]
    field_simp [hNe, hFacNe, hn1Ne]
  have hTermDiff : ∀ k : ℕ, besselTerm n (k + 1) β - besselTerm (n + 2) k β =
      (2 * ((n + 1 : ℕ) : ℝ) / β) * besselTerm (n + 1) (k + 1) β := by
    intro k
    unfold besselTerm
    have hNe : β ≠ 0 := ne_of_gt hβ
    have hfK : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfKN : (Nat.factorial (k + n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + n))
    have hFk1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hFkn1 : (Nat.factorial (k + 1 + n) : ℝ) = ((k + n + 1 : ℕ) : ℝ) * (Nat.factorial (k + n) : ℝ) := by
      rw [show k + 1 + n = (k + n) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hFkn2 : (Nat.factorial (k + (n + 2)) : ℝ) =
        ((k + n + 2 : ℕ) : ℝ) * (((k + n + 1 : ℕ) : ℝ) * (Nat.factorial (k + n) : ℝ)) := by
      rw [show k + (n + 2) = (k + n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hIdx1 : k + 1 + (n + 1) = k + (n + 2) := by omega
    have hPow1 : (β / 2) ^ (2 * (k + 1) + n) = (β / 2) ^ (2 * k + (n + 2)) := by congr 1; omega
    have hPow2 : (β / 2) ^ (2 * (k + 1) + (n + 1)) = (β / 2) * (β / 2) ^ (2 * k + (n + 2)) := by
      rw [show 2 * (k + 1) + (n + 1) = (2 * k + (n + 2)) + 1 by omega, pow_succ']
    rw [hIdx1, hPow1, hPow2, hFk1, hFkn1, hFkn2]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkn1 : ((k + n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkn2 : ((k + n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hNe, hfK, hfKN, hk1, hkn1, hkn2]
    push_cast; ring
  have hS0Shift : Summable (fun k : ℕ => besselTerm n (k + 1) β) := (summable_nat_add_iff 1).mpr hSn
  have hS1Shift : Summable (fun k : ℕ => besselTerm (n + 1) (k + 1) β) := (summable_nat_add_iff 1).mpr hSn1
  rw [hSplit0, hSplit1, mul_add, ← hTerm0]
  unfold besselI
  have hSub : (∑' k : ℕ, besselTerm n (k + 1) β) - (∑' k : ℕ, besselTerm (n + 2) k β) =
      ∑' k : ℕ, (besselTerm n (k + 1) β - besselTerm (n + 2) k β) := (hS0Shift.tsum_sub hSn2).symm
  calc besselTerm n 0 β + (∑' k : ℕ, besselTerm n (k + 1) β) - ∑' k : ℕ, besselTerm (n + 2) k β
      = besselTerm n 0 β + ((∑' k : ℕ, besselTerm n (k + 1) β) - ∑' k : ℕ, besselTerm (n + 2) k β) := by ring
    _ = besselTerm n 0 β + ∑' k : ℕ, (besselTerm n (k + 1) β - besselTerm (n + 2) k β) := by rw [hSub]
    _ = besselTerm n 0 β + ∑' k : ℕ, (2 * ((n + 1 : ℕ) : ℝ) / β) * besselTerm (n + 1) (k + 1) β := by
        congr 1; exact tsum_congr hTermDiff
    _ = besselTerm n 0 β + (2 * ((n + 1 : ℕ) : ℝ) / β) * ∑' k : ℕ, besselTerm (n + 1) (k + 1) β := by
        rw [tsum_mul_left]

/-- Exact factorial inequality `(k + 1)! * (n + 1)! ≤ (k + n + 1)!` for all `k, n : ℕ`. -/
private theorem factorial_mul_le_add_succ (k n : ℕ) :
    Nat.factorial (k + 1) * Nat.factorial (n + 1) ≤ Nat.factorial (k + n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hStep : k + (m + 1) + 1 = (k + m + 1) + 1 := by omega
    rw [hStep, Nat.factorial_succ (k + m + 1), Nat.factorial_succ (m + 1)]
    have hMul : m + 2 ≤ k + m + 2 := by omega
    calc Nat.factorial (k + 1) * ((m + 2) * Nat.factorial (m + 1))
        = (m + 2) * (Nat.factorial (k + 1) * Nat.factorial (m + 1)) := by ring
      _ ≤ (k + m + 2) * Nat.factorial (k + m + 1) := Nat.mul_le_mul hMul ih

/-- Global character-ratio factorial ceiling: for ALL `n : ℕ` and `β > 0`,
    `0 < I_{n+1}(β) / I_1(β) ≤ (β / 2)^n / (n + 1)!`. -/
private theorem character_ratio_factorial_bound (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < besselI (n + 1) β / besselI 1 β ∧
    besselI (n + 1) β / besselI 1 β ≤ (β / 2) ^ n / (Nat.factorial (n + 1) : ℝ) := by
  have hS1 := summable_besselTerm 1 (le_of_lt hβ)
  have hSn1 := summable_besselTerm (n + 1) (le_of_lt hβ)
  have hI1Pos : 0 < besselI 1 β :=
    lt_of_lt_of_le (besselTerm_pos 1 0 hβ) (hS1.le_tsum 0 fun k _ => besselTerm_nonneg 1 k (le_of_lt hβ))
  have hIn1Pos : 0 < besselI (n + 1) β :=
    lt_of_lt_of_le (besselTerm_pos (n + 1) 0 hβ) (hSn1.le_tsum 0 fun k _ => besselTerm_nonneg (n + 1) k (le_of_lt hβ))
  have hTermLe : ∀ k : ℕ,
      besselTerm (n + 1) k β ≤ ((β / 2) ^ n / (Nat.factorial (n + 1) : ℝ)) * besselTerm 1 k β := by
    intro k
    unfold besselTerm
    have hPow : (β / 2) ^ (2 * k + (n + 1)) = (β / 2) ^ n * (β / 2) ^ (2 * k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hPow]
    have hFacLe : (Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
        (Nat.factorial (k + (n + 1)) : ℝ) := by
      have hNat := factorial_mul_le_add_succ k n
      have hIdx : k + n + 1 = k + (n + 1) := by omega
      rw [hIdx] at hNat
      exact_mod_cast hNat
    have hfK : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    have hDenLe : (Nat.factorial k : ℝ) * ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n + 1) : ℝ)) ≤
        (Nat.factorial k : ℝ) * (Nat.factorial (k + (n + 1)) : ℝ) :=
      mul_le_mul_of_nonneg_left hFacLe (le_of_lt hfK)
    have hEqR : ((β / 2) ^ n / (Nat.factorial (n + 1) : ℝ)) *
        ((β / 2) ^ (2 * k + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))) =
        ((β / 2) ^ n * (β / 2) ^ (2 * k + 1)) /
          ((Nat.factorial k : ℝ) * ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n + 1) : ℝ))) := by
      ring
    rw [hEqR]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDenLe
  have hSumLe : besselI (n + 1) β ≤ ((β / 2) ^ n / (Nat.factorial (n + 1) : ℝ)) * besselI 1 β := by
    unfold besselI
    rw [← tsum_mul_left]
    exact hSn1.tsum_le_tsum hTermLe (hS1.mul_left _)
  exact ⟨div_pos hIn1Pos hI1Pos, (div_le_iff₀ hI1Pos).mpr hSumLe⟩

/-- Summability of the normalized `F`-face closed-surface `SU(2)` cluster partition function
    `∑' n : ℕ, (n + 1)^2 * (I_{n+1}(β) / I_1(β))^F` for ALL `F ≥ 2` and ALL `β > 0`. -/
private theorem summable_cluster_partition (F : ℕ) (hF : 2 ≤ F) {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * (besselI (n + 1) β / besselI 1 β) ^ F) := by
  -- Use `u_n(β) ≤ (β/2)^n / (n+1)!`, so `(n+1)^2 u_n^F ≤ (n+1)^2 * ((β/2)^n / (n+1)!)^2 * ...`:
  -- Choose cutoff N such that `β / 2 ≤ N / 2`, then for `n ≥ N`, `u_n ≤ (1/2)^n * C_N`!
  -- Even simpler: compare with `((β/2)^F)^n / (n!)` using `(n + 1)! ≥ n!`, Wait:
  -- For `F ≥ 2`: `(n+1)^2 / ((n+1)!)^F ≤ (n+1)^2 / ((n+1)!)^2 = 1 / (n!)^2 ≤ 1 / n!`!
  -- And `∑' n, ((β/2)^F)^n / n!` IS Mathlib's `Real.summable_pow_div_factorial ((β/2)^F)`!!
  have hDom : Summable (fun n : ℕ => (((β / 2) ^ F) ^ n) / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial ((β / 2) ^ F)
  refine Summable.of_nonneg_of_le (fun n => by
      have hPos := (character_ratio_factorial_bound n hβ).1
      positivity) (fun n => ?_) hDom
  have hU := character_ratio_factorial_bound n hβ
  have hPowLe : (besselI (n + 1) β / besselI 1 β) ^ F ≤
      ((β / 2) ^ n / (Nat.factorial (n + 1) : ℝ)) ^ F :=
    pow_le_pow_left₀ (le_of_lt hU.1) hU.2 F
  have hPowRew : ((β / 2) ^ n / (Nat.factorial (n + 1) : ℝ)) ^ F =
      (((β / 2) ^ F) ^ n) / ((Nat.factorial (n + 1) : ℝ) ^ F) := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm n F]
  have hFacGe2 : ((n + 1 : ℕ) : ℝ) ^ 2 * (Nat.factorial n : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) ^ F := by
    have hF1 : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hGe1 : (1 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + 1)
    have hPowF : (Nat.factorial (n + 1) : ℝ) ^ 2 ≤ (Nat.factorial (n + 1) : ℝ) ^ F :=
      pow_le_pow_right₀ hGe1 hF
    have hFnGe1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hFnSq : (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) := by nlinarith
    calc ((n + 1 : ℕ) : ℝ) ^ 2 * (Nat.factorial n : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) :=
          mul_le_mul_of_nonneg_left hFnSq (by positivity)
      _ = (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)) ^ 2 := by ring
      _ = (Nat.factorial (n + 1) : ℝ) ^ 2 := by rw [← hF1]
      _ ≤ (Nat.factorial (n + 1) : ℝ) ^ F := hPowF
  calc ((n + 1 : ℕ) : ℝ) ^ 2 * (besselI (n + 1) β / besselI 1 β) ^ F
      ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (((β / 2) ^ F) ^ n / (Nat.factorial (n + 1) : ℝ) ^ F) := by
        rw [← hPowRew]
        exact mul_le_mul_of_nonneg_left hPowLe (by positivity)
    _ ≤ (((β / 2) ^ F) ^ n) / (Nat.factorial n : ℝ) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        calc ((n + 1 : ℕ) : ℝ) ^ 2 * ((β / 2) ^ F) ^ n * (Nat.factorial n : ℝ)
            = (((β / 2) ^ F) ^ n) * (((n + 1 : ℕ) : ℝ) ^ 2 * (Nat.factorial n : ℝ)) := by ring
          _ ≤ (((β / 2) ^ F) ^ n) * (Nat.factorial (n + 1) : ℝ) ^ F :=
              mul_le_mul_of_nonneg_left hFacGe2 (by positivity)

private theorem besselI_enclosure_local (n K : ℕ) {β q : ℝ} (hβ : 0 < β) (hqLt : q < 1)
    (hq : (β / 2) ^ 2 / (((K + 1 : ℕ) : ℝ) * ((K + 1 + n : ℕ) : ℝ)) ≤ q) :
    ∑ k ∈ Finset.range K, besselTerm n k β < besselI n β ∧
    besselI n β ≤ (∑ k ∈ Finset.range K, besselTerm n k β) + besselTerm n K β / (1 - q) := by
  have hSum := summable_besselTerm n (le_of_lt hβ)
  have hSplit := hSum.sum_add_tsum_nat_add K
  have hTailSum : Summable (fun j : ℕ => besselTerm n (j + K) β) := (summable_nat_add_iff K).mpr hSum
  have hqNonneg : 0 ≤ q := le_trans (by positivity) hq
  have hGeomSum : Summable (fun j : ℕ => besselTerm n K β * q ^ j) :=
    (summable_geometric_of_lt_one hqNonneg hqLt).mul_left (besselTerm n K β)
  have hTailPos : 0 < ∑' j : ℕ, besselTerm n (j + K) β :=
    lt_of_lt_of_le (besselTerm_pos n (0 + K) hβ)
      (hTailSum.le_tsum 0 fun j _ => besselTerm_nonneg n (j + K) (le_of_lt hβ))
  have hTailLe : (∑' j : ℕ, besselTerm n (j + K) β) ≤ besselTerm n K β / (1 - q) := by
    calc ∑' j : ℕ, besselTerm n (j + K) β
        ≤ ∑' j : ℕ, besselTerm n K β * q ^ j :=
          hTailSum.tsum_le_tsum
            (fun j => by rw [Nat.add_comm]; exact besselTerm_tail_le n K (le_of_lt hβ) hq j)
            hGeomSum
      _ = besselTerm n K β * ∑' j : ℕ, q ^ j := tsum_mul_left
      _ = besselTerm n K β * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hqNonneg hqLt]
      _ = besselTerm n K β / (1 - q) := by rw [div_eq_mul_inv]
  unfold besselI
  rw [← hSplit]
  exact ⟨by linarith, by linarith⟩

/-- **Headline Theorem 3:** Native Mathlib `MeasureTheory.Measure.pi` proof (zero axioms) of
    `k`-link product `SU(2)` Weyl measure normalization and all-spin multi-link character
    orthogonality for ALL `k : ℕ`, exact generalized modified Bessel recurrence for ALL `n : ℕ`,
    global character-ratio factorial ceiling `u_n(β) ≤ (β/2)^n / (n+1)!`, summability of the
    closed-surface `SU(2)` cluster partition function for ALL face counts `F ≥ 2` (subsuming both
    the `D_4` tetrahedron `F = 4` and `ℤ^4` 3-cube `F = 6`), and certified matched-continuum
    polymer dominance `u_1(1)^4 < u_1(2)^6`.

    Scope: Completely axiom-free multi-link `SU(2)` harmonic analysis and single-cell polymer
    partition envelopes.
    Does not prove: Full 4D multi-polymer cluster convergence past the strong-coupling radius. -/
theorem thm_hhbr_multilink_product_haar_weyl_and_tetrahedron_vs_cube :
    (∀ k : ℕ,
      (2 / Real.pi) ^ k *
        ∫ x : Fin k → ℝ, (∏ j : Fin k, (Real.sin (x j)) ^ 2) ∂(weylBoxMeasure k) = 1) ∧
    (∀ (k : ℕ) (m n : Fin k → ℕ),
      (2 / Real.pi) ^ k *
        ∫ x : Fin k → ℝ,
          (∏ j : Fin k, su2Char (m j) (x j) * su2Char (n j) (x j) * (Real.sin (x j)) ^ 2)
          ∂(weylBoxMeasure k) =
        ∏ j : Fin k, if m j = n j then (1 : ℝ) else 0) ∧
    (∀ (n : ℕ) (β : ℝ), 0 < β →
      besselI n β - besselI (n + 2) β = (2 * ((n + 1 : ℕ) : ℝ) / β) * besselI (n + 1) β ∧
      0 < besselI (n + 1) β / besselI 1 β ∧
      besselI (n + 1) β / besselI 1 β ≤ (β / 2) ^ n / (Nat.factorial (n + 1) : ℝ)) ∧
    (∀ (F : ℕ) (β : ℝ), 2 ≤ F → 0 < β →
      Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * (besselI (n + 1) β / besselI 1 β) ^ F)) ∧
    ((besselI 2 1 / besselI 1 1) ^ 4 < (besselI 2 2 / besselI 1 2) ^ 6) := by
  refine ⟨?_, su2_multilink_product_orthogonality, ?_, ?_, ?_⟩
  · intro k
    have h := su2_multilink_product_orthogonality k (fun _ => 0) (fun _ => 0)
    simpa [su2Char] using h
  · intro n β hβ
    have hU := character_ratio_factorial_bound n hβ
    exact ⟨besselI_recurrence_general n hβ, hU.1, hU.2⟩
  · intro F β hF hβ
    exact summable_cluster_partition F hF hβ
  · -- Certify u_1(1) < 1/4 and 2/5 < u_1(2), so u_1(1)^4 < (1/4)^4 = 1/256 < (2/5)^6 = 64/15625 < u_1(2)^6!
    have h1_1 := besselI_enclosure_local 1 4 (β := 1) (q := 1 / 20) (by norm_num) (by norm_num) (by norm_num)
    have h2_1 := besselI_enclosure_local 2 4 (β := 1) (q := 1 / 20) (by norm_num) (by norm_num) (by norm_num)
    have h1_2 := besselI_enclosure_local 1 5 (β := 2) (q := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    have h2_2 := besselI_enclosure_local 2 5 (β := 2) (q := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    have hI1_1Pos : 0 < besselI 1 1 := lt_trans (by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm, Nat.factorial]; norm_num) h1_1.1
    have hI1_2Pos : 0 < besselI 1 2 := lt_trans (by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm, Nat.factorial]; norm_num) h1_2.1
    have hu1_lt : besselI 2 1 / besselI 1 1 < (1 / 4 : ℝ) := by
      rw [div_lt_iff₀ hI1_1Pos]
      have hNum : (∑ k ∈ Finset.range 4, besselTerm 2 k 1) + besselTerm 2 4 1 / (1 - 1 / 20) <
          (1 / 4 : ℝ) * ∑ k ∈ Finset.range 4, besselTerm 1 k 1 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm, Nat.factorial]
        norm_num
      linarith [h1_1.1, h2_1.2]
    have hu2_gt : (2 / 5 : ℝ) < besselI 2 2 / besselI 1 2 := by
      rw [lt_div_iff₀ hI1_2Pos]
      have hNum : (2 / 5 : ℝ) * ((∑ k ∈ Finset.range 5, besselTerm 1 k 2) + besselTerm 1 5 2 / (1 - 1 / 10)) <
          ∑ k ∈ Finset.range 5, besselTerm 2 k 2 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm, Nat.factorial]
        norm_num
      linarith [h1_2.2, h2_2.1]
    have hu1_pos : 0 ≤ besselI 2 1 / besselI 1 1 := le_of_lt (character_ratio_factorial_bound 1 (by norm_num)).1
    have hP1 : (besselI 2 1 / besselI 1 1) ^ 4 < (1 / 4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hu1_lt hu1_pos (by norm_num)
    have hP2 : (2 / 5 : ℝ) ^ 6 < (besselI 2 2 / besselI 1 2) ^ 6 :=
      pow_lt_pow_left₀ hu2_gt (by norm_num) (by norm_num)
    linarith [show (1 / 4 : ℝ) ^ 4 < (2 / 5 : ℝ) ^ 6 by norm_num]

/-! ## Section 4: Curved-Background Balaban Coercivity, Schur Complement & Instability Controls -/

/-- Exact `2 × 2` spin-1 Landau-paramagnetic coupling witness `V_para = !![0, -2; -2, 0]`. -/
def paraWitnessMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -2; -2, 0]

/-- **Headline Theorem 4:** Symbolic curved-background Balaban quadratic-form coercivity threshold
    `H_0 + ε V ≽ (c_0 - C_para ε) I > 0` for `0 ≤ ε < c_0 / C_para`, exact block Schur-complement
    coercivity preservation `⟨x, (A - B D^{-1} B^T) x⟩ ≥ λ ‖x‖^2`, explicit large-field
    paramagnetic instability witness (`λ < 0` for `ε > c_0 / 2`), and explicit broken-gauge
    (`α_gf = 0`) zero-mode control.

    Scope: Exact linear-algebraic coercivity, Schur-complement, and negative-control stability
    foundations for curved-background Balaban RG steps on `D_4` and `ℤ^4`.
    Does not prove: All-scale non-perturbative Balaban large-field polymer convergence. -/
theorem thm_hhbr_curved_balaban_coercivity_and_paramagnetic_instability :
    (∀ {n : ℕ} (H0 V : Matrix (Fin n) (Fin n) ℝ) (c0 Cpara eps : ℝ),
      0 < c0 → 0 < Cpara → 0 ≤ eps → eps < c0 / Cpara →
      (∀ x : Fin n → ℝ, c0 * dotProduct x x ≤ dotProduct x (H0.mulVec x)) →
      (∀ x : Fin n → ℝ, |dotProduct x (V.mulVec x)| ≤ Cpara * dotProduct x x) →
      (∀ x : Fin n → ℝ,
        (c0 - Cpara * eps) * dotProduct x x ≤ dotProduct x ((H0 + eps • V).mulVec x)) ∧
      0 < c0 - Cpara * eps) ∧
    (∀ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (D Dinv : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ),
      0 ≤ lam → D * Dinv = 1 →
      (∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
        lam * (dotProduct x x + dotProduct y y) ≤
          dotProduct x (A.mulVec x) + dotProduct x (B.mulVec y) +
          dotProduct y (Bᵀ.mulVec x) + dotProduct y (D.mulVec y)) →
      ∀ x : Fin n → ℝ,
        lam * dotProduct x x ≤ dotProduct x ((A - B * Dinv * Bᵀ).mulVec x)) ∧
    (∀ c0 eps : ℝ, c0 / 2 < eps →
      let v : Fin 2 → ℝ := ![1, 1]
      dotProduct v (((c0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) + eps • paraWitnessMat).mulVec v) =
        (c0 - 2 * eps) * dotProduct v v ∧
      dotProduct v (((c0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) + eps • paraWitnessMat).mulVec v) < 0) ∧
    (∀ {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (g : Fin n → ℝ),
      C.mulVec g = 0 → dotProduct g ((Cᵀ * C).mulVec g) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n H0 V c0 Cpara eps hc0 hCp hEpsNn hEpsLt hH0 hV
    have hMargin : 0 < c0 - Cpara * eps := by
      have hMul := (lt_div_iff₀ hCp).mp hEpsLt
      linarith
    refine ⟨fun x => ?_, hMargin⟩
    have hLin : dotProduct x ((H0 + eps • V).mulVec x) =
        dotProduct x (H0.mulVec x) + eps * dotProduct x (V.mulVec x) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hVlo : -(Cpara * dotProduct x x) ≤ dotProduct x (V.mulVec x) := (abs_le.mp (hV x)).1
    have hVmul : -(Cpara * eps * dotProduct x x) ≤ eps * dotProduct x (V.mulVec x) := by
      have := mul_le_mul_of_nonneg_left hVlo hEpsNn
      linarith
    linarith [hH0 x]
  · intro n m A B D Dinv lam hLam hDDinv hBlock x
    let y : Fin m → ℝ := -(Dinv.mulVec (Bᵀ.mulVec x))
    have hEval := hBlock x y
    have hBy : B.mulVec y = -((B * Dinv * Bᵀ).mulVec x) := by
      simp only [y, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hDy : D.mulVec y = -(Bᵀ.mulVec x) := by
      simp only [y, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hDDinv, Matrix.one_mul]
    have hDotBy : dotProduct y (Bᵀ.mulVec x) + dotProduct y (D.mulVec y) = 0 := by
      rw [hDy, dotProduct_neg]; ring
    have hSub : dotProduct x ((A - B * Dinv * Bᵀ).mulVec x) =
        dotProduct x (A.mulVec x) + dotProduct x (B.mulVec y) := by
      rw [hBy, dotProduct_neg, Matrix.sub_mulVec, dotProduct_sub]; ring
    have hySq : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    have hLamY : 0 ≤ lam * dotProduct y y := mul_nonneg hLam hySq
    linarith
  · intro c0 eps hEpsGt v
    have hDot : dotProduct v v = 2 := by
      simp [v, dotProduct, Fin.sum_univ_two]; norm_num
    have hQuad : dotProduct v (((c0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) + eps • paraWitnessMat).mulVec v) =
        2 * (c0 - 2 * eps) := by
      simp only [v, paraWitnessMat, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte]
      have h01 : ((0 : Fin 2) = 1) = False := by decide
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [h01, h10, ↓reduceIte]
      ring
    rw [hQuad, hDot]
    exact ⟨by ring, by linarith⟩
  · intro n p C g hKer
    rw [← Matrix.mulVec_mulVec, hKer, Matrix.mulVec_zero, dotProduct_zero]

/-! ## Section 5: 4D Recursive Purity-Doubling Contraction & `D_4` 24-Cell Combinatorial Constants -/

/-- Exact doubly-exponential recursion `C Δ_k ≤ (C Δ_0)^(2^k)` for every `k : ℕ`. -/
private theorem recursive_doubly_exponential_contraction
    (C : ℝ) (hC : 0 < C) (Δ : ℕ → ℝ) (hNn : ∀ k, 0 ≤ Δ k)
    (hStep : ∀ k, Δ (k + 1) ≤ C * (Δ k) ^ 2) :
    ∀ k : ℕ, C * Δ k ≤ (C * Δ 0) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : C * Δ (m + 1) ≤ (C * Δ m) ^ 2 := by
      have hMul := mul_le_mul_of_nonneg_left (hStep m) (le_of_lt hC)
      linarith
    have hPow : (C * Δ m) ^ 2 ≤ ((C * Δ 0) ^ (2 ^ m)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (le_of_lt hC) (hNn m)) ih 2
    have hExp : ((C * Δ 0) ^ (2 ^ m)) ^ 2 = (C * Δ 0) ^ (2 ^ (m + 1)) := by
      rw [← pow_mul, pow_succ]
    linarith

/-- Exact 1D spectral-squaring bound: for `0 ≤ s ≤ 1/4` and `0 ≤ s2 ≤ s^2`,
    setting `p1 = 2 log(1 + s) - log(1 + s2)` and `p2 ≤ 2 log(1 + s2)` implies
    `s ≤ p1` and `p2 ≤ 2 p1^2`. -/
private theorem one_d_purity_squaring_kappa2 (s s2 p1 p2 : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) (hs20 : 0 ≤ s2) (hs2Le : s2 ≤ s ^ 2)
    (hp1 : p1 = 2 * Real.log (1 + s) - Real.log (1 + s2))
    (hp2 : p2 ≤ 2 * Real.log (1 + s2)) :
    s ≤ p1 ∧ p2 ≤ 2 * p1 ^ 2 := by
  let f : ℝ → ℝ := fun t => 2 * Real.log (1 + t) - Real.log (1 + t ^ 2) - t
  let f' : ℝ → ℝ := fun t => (1 - 3 * t - t ^ 2 - t ^ 3) / ((1 + t) * (1 + t ^ 2))
  have hD : ∀ t ∈ Set.Icc (0 : ℝ) s, HasDerivAt f (f' t) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 + t ^ 2 := by positivity
    have hL1 : HasDerivAt (fun r => 2 * Real.log (1 + r)) (2 / (1 + t)) t := by
      have hIn : HasDerivAt (fun r => 1 + r) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      have h := (hIn.log (ne_of_gt h1)).const_mul 2
      refine h.congr_deriv ?_; field_simp [ne_of_gt h1]
    have hL2 : HasDerivAt (fun r => Real.log (1 + r ^ 2)) (2 * t / (1 + t ^ 2)) t := by
      have hIn : HasDerivAt (fun r => 1 + r ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add 1
      have h := hIn.log (ne_of_gt h2)
      refine h.congr_deriv ?_; field_simp [ne_of_gt h2]
    refine ((hL1.sub hL2).sub (hasDerivAt_id t)).congr_deriv ?_
    simp only [f']
    have h1Ne : 1 + t ≠ 0 := ne_of_gt h1
    have h2Ne : 1 + t ^ 2 ≠ 0 := ne_of_gt h2
    field_simp [h1Ne, h2Ne]; ring
  have hGe := image_le_of_deriv_right_le_deriv_boundary
    (f := fun _ : ℝ => (0 : ℝ)) (f' := fun _ : ℝ => (0 : ℝ))
    (B := f) (B' := f') (a := 0) (b := s)
    (fun t _ => (hasDerivAt_const t (0 : ℝ)).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
    (by simp [f])
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD t ⟨ht.1, le_of_lt ht.2⟩).hasDerivWithinAt)
    (fun t ht => by
      simp only [f']
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 / 4 := le_trans (le_of_lt ht.2) hs1
      have h1 : 0 < 1 + t := by linarith
      have h2 : 0 < 1 + t ^ 2 := by positivity
      have ht2 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      have ht3 : t ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := by nlinarith
      have hNum : 0 ≤ 1 - 3 * t - t ^ 2 - t ^ 3 := by linarith
      exact div_nonneg hNum (by positivity))
    ⟨hs0, le_rfl⟩
  simp only [f] at hGe
  have hLogMono : Real.log (1 + s2) ≤ Real.log (1 + s ^ 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsLeP1 : s ≤ p1 := by linarith
  have hLogLe : Real.log (1 + s2) ≤ s2 := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + s2)
    linarith
  have hp2Le : p2 ≤ 2 * p1 ^ 2 := by
    have hSq : s ^ 2 ≤ p1 ^ 2 := pow_le_pow_left₀ hs0 hsLeP1 2
    linarith
  exact ⟨hsLeP1, hp2Le⟩

/-- First-principles 4D hypercube / orthogonal `D_4` boundary-gluing contraction derivation yielding
    BOTH `C = 1468` (coarse `κ = 4`, `x ≤ 1/196`) AND `C = 734` (sharp `κ = 2`, `x ≤ 1/98`). -/
private theorem four_d_gluing_contraction_derivation
    (κ x q1 q2 q3 q4 y1 y2 y3 : ℝ)
    (hκ : 0 < κ) (hx0 : 0 ≤ x)
    (hCap : 49 * κ * x ≤ 1)
    (hq1 : q1 ≤ κ * x ^ 2)
    (hy1 : y1 ≤ 2 * x + q1) (hy1Nn : 0 ≤ y1)
    (hq2 : q2 ≤ κ * y1 ^ 2)
    (hy2 : y2 ≤ 2 * y1 + q2) (hy2Nn : 0 ≤ y2)
    (hq3 : q3 ≤ κ * y2 ^ 2)
    (hy3 : y3 ≤ 2 * y2 + q3) (hy3Nn : 0 ≤ y3)
    (hq4 : q4 ≤ κ * y3 ^ 2) :
    8 * q1 + 4 * q2 + 2 * q3 + q4 ≤ 367 * κ * x ^ 2 := by
  have hq1LeX : q1 ≤ x := by nlinarith
  have hy1Le : y1 ≤ 3 * x := by linarith
  have hq2Le : q2 ≤ 9 * κ * x ^ 2 := by
    have hSq : y1 ^ 2 ≤ (3 * x) ^ 2 := pow_le_pow_left₀ hy1Nn hy1Le 2
    nlinarith
  have hq2LeX : q2 ≤ x := by nlinarith
  have hy2Le : y2 ≤ 7 * x := by linarith
  have hq3Le : q3 ≤ 49 * κ * x ^ 2 := by
    have hSq : y2 ^ 2 ≤ (7 * x) ^ 2 := pow_le_pow_left₀ hy2Nn hy2Le 2
    nlinarith
  have hq3LeX : q3 ≤ x := by nlinarith
  have hy3Le : y3 ≤ 15 * x := by linarith
  have hq4Le : q4 ≤ 225 * κ * x ^ 2 := by
    have hSq : y3 ^ 2 ≤ (15 * x) ^ 2 := pow_le_pow_left₀ hy3Nn hy3Le 2
    nlinarith
  -- Total: (8 * 1 + 4 * 9 + 2 * 49 + 1 * 225) * κ * x^2 = (8 + 36 + 98 + 225) * κ * x^2 = 367 * κ * x^2!
  -- At κ = 2: 367 * 2 = 734; at κ = 4: 367 * 4 = 1468!
  linarith

/-- **Headline Theorem 5:** Exact doubly-exponential recursive contraction `C Δ_k ≤ (C Δ_0)^(2^k)`
    (converging doubly-exponentially to `0` whenever `C Δ_0 ≤ 1/2`), exact 1D spectral squaring
    `p(2L) ≤ 2 p(L)^2`, first-principles 4D boundary-gluing contraction theorem unifying `734`
    (`κ = 2`, `x ≤ 1/98`) and `1468` (`κ = 4`, `x ≤ 1/196`) via `367 κ`, and exact `D_4` 24-cell
    site-hyperplane reflection combinatorics (`6` forward links, `6` backward links, `12` in-plane
    links, zero elementary triangles crossing `x_0 = k`, `8` `D_4` sites per `2 ℤ^4` cell).

    Scope: Complete analytic and combinatorial foundation for 4D recursive purity doubling on both
    `ℤ^4` hypercubes and `D_4` orthogonal 24-cell slabs.
    Does not prove: A deterministic intermediate-coupling initial condition `C Δ(n_0; β_*) < 1`. -/
theorem thm_hhbr_recursive_purity_doubling_and_4d_combinatorial_constants :
    (∀ (C : ℝ) (Δ : ℕ → ℝ), 0 < C → (∀ k, 0 ≤ Δ k) → (∀ k, Δ (k + 1) ≤ C * (Δ k) ^ 2) →
      (∀ k, C * Δ k ≤ (C * Δ 0) ^ (2 ^ k)) ∧
      (C * Δ 0 ≤ 1 / 2 →
        (∀ k, Δ k ≤ (1 / C) * (1 / 2 : ℝ) ^ (2 ^ k)) ∧
        (∀ eps : ℝ, 0 < eps → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Δ k < eps))) ∧
    (∀ s s2 p1 p2 : ℝ, 0 ≤ s → s ≤ 1 / 4 → 0 ≤ s2 → s2 ≤ s ^ 2 →
      p1 = 2 * Real.log (1 + s) - Real.log (1 + s2) →
      p2 ≤ 2 * Real.log (1 + s2) →
      s ≤ p1 ∧ p2 ≤ 2 * p1 ^ 2) ∧
    ((367 * 2 : ℕ) = 734 ∧ (367 * 4 : ℕ) = 1468 ∧ (24 / 8 : ℕ) = 3 ∧
      ∀ (κ x q1 q2 q3 q4 y1 y2 y3 : ℝ), 0 < κ → 0 ≤ x → 49 * κ * x ≤ 1 →
        q1 ≤ κ * x ^ 2 → y1 ≤ 2 * x + q1 → 0 ≤ y1 →
        q2 ≤ κ * y1 ^ 2 → y2 ≤ 2 * y1 + q2 → 0 ≤ y2 →
        q3 ≤ κ * y2 ^ 2 → y3 ≤ 2 * y2 + q3 → 0 ≤ y3 →
        q4 ≤ κ * y3 ^ 2 →
        8 * q1 + 4 * q2 + 2 * q3 + q4 ≤ 367 * κ * x ^ 2) ∧
    ((Finset.univ.filter fun a : Fin 24 => Work.Base.D4.root24 a 0 = 1).card = 6 ∧
     (Finset.univ.filter fun a : Fin 24 => Work.Base.D4.root24 a 0 = -1).card = 6 ∧
     (Finset.univ.filter fun a : Fin 24 => Work.Base.D4.root24 a 0 = 0).card = 12 ∧
     (Finset.univ.filter fun v : Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
       (v.1.val + v.2.1.val + v.2.2.1.val + v.2.2.2.val) % 2 = 0).card = 8 ∧
     (∀ a b : Fin 24, d4DotLocal a b = 1 →
       max 0 (max (Work.Base.D4.root24 a 0) (Work.Base.D4.root24 b 0)) -
       min 0 (min (Work.Base.D4.root24 a 0) (Work.Base.D4.root24 b 0)) ≤ 1)) := by
  refine ⟨?_, one_d_purity_squaring_kappa2, ⟨by norm_num, by norm_num, by norm_num,
    four_d_gluing_contraction_derivation⟩, ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  intro C Δ hC hNn hStep
  have hRec := recursive_doubly_exponential_contraction C hC Δ hNn hStep
  refine ⟨hRec, fun hHalf => ?_⟩
  have hHalfBound : ∀ k : ℕ, Δ k ≤ (1 / C) * (1 / 2 : ℝ) ^ (2 ^ k) := by
    intro k
    have h1 := hRec k
    have h2 : (C * Δ 0) ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ (2 ^ k) :=
      pow_le_pow_left₀ (mul_nonneg (le_of_lt hC) (hNn 0)) hHalf (2 ^ k)
    have h3 : C * Δ k ≤ (1 / 2 : ℝ) ^ (2 ^ k) := le_trans h1 h2
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hC]
    linarith
  refine ⟨hHalfBound, fun eps hEps => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (C * eps))
  refine ⟨K, fun k hk => ?_⟩
  have hPowGe : (k : ℝ) < (2 : ℝ) ^ (2 ^ k) := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k < 2 ^ (2 ^ k) := Nat.lt_two_pow_self
    exact_mod_cast lt_trans h1 h2
  have hHalfInv : (1 / 2 : ℝ) ^ (2 ^ k) = 1 / ((2 : ℝ) ^ (2 ^ k)) := by
    rw [one_div, inv_pow, one_div]
  have h1 : Δ k ≤ (1 / C) * (1 / ((2 : ℝ) ^ (2 ^ k))) := by
    rw [← hHalfInv]; exact hHalfBound k
  have hKLe : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hDenGt : 1 / (C * eps) < (2 : ℝ) ^ (2 ^ k) := lt_of_lt_of_le hK (le_trans hKLe (le_of_lt hPowGe))
  have hTwoPos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k) := by positivity
  have hMul : 1 < (2 : ℝ) ^ (2 ^ k) * (C * eps) := (div_lt_iff₀ (mul_pos hC hEps)).mp hDenGt
  have hSmall : (1 / C) * (1 / ((2 : ℝ) ^ (2 ^ k))) < eps := by
    rw [one_div, one_div, ← mul_inv, inv_lt_comm₀ (mul_pos hC hTwoPos) hEps, ← one_div,
      div_lt_iff₀ hEps]
    linarith
  exact lt_of_le_of_lt h1 hSmall

/-! ## Section 6: Intermediate-Coupling Crossover Scope Boundary & Gapless Obstruction -/

/-- **Headline Theorem 6:** All-scale gapless obstruction (with elementary scope-boundary remark):
    1. For the gapless critical countermodel `Δ_crit(n) = 16 log(1 + e^{-1/n}) - log(1 + e^{-2/n})`,
       proves `1 < Δ_crit(n)` (hence `1 < C * Δ_crit(n)`) for EVERY `n ≥ 1` and EVERY `C ≥ 1`,
       proving the purity-doubling criterion rejects gapless theories at every finite scale.
    2. Records the elementary interval-separation witness noting that strong-coupling contraction
       (`β ≤ β_strong`) and weak-coupling coercivity (`β ≥ β_weak` with `β_strong < β_weak`) leave
       every intermediate coupling `β_* ∈ (β_strong, β_weak)` uncertified unless an explicit
       deterministic finite-volume upper bound `C * Δ(n_0; β_*) < 1` is proved.

    Scope: Non-trivial all-scale gapless obstruction paired with an explicit epistemic scope
    boundary (presented as a Remark in the companion preprint).
    Does not prove: A continuum 4D Yang-Mills mass gap. -/
theorem thm_hhbr_crossover_bridge_scope_boundary_and_gapless_obstruction :
    (∀ (n : ℕ) (C : ℝ), 1 ≤ n → 1 ≤ C →
      let r : ℝ := Real.exp (-(1 : ℝ) / (n : ℝ))
      1 < 16 * Real.log (1 + r) - Real.log (1 + r ^ 2) ∧
      1 < C * (16 * Real.log (1 + r) - Real.log (1 + r ^ 2))) ∧
    (∀ (β_strong β_weak : ℝ), β_strong < β_weak →
      ∃ β_star : ℝ, β_strong < β_star ∧ β_star < β_weak ∧
        ¬(β_star ≤ β_strong ∨ β_weak ≤ β_star)) := by
  constructor
  · intro n C hn hC r
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hInvLe : (1 : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnPos]; exact_mod_cast hn
    have hNegEq : -(1 : ℝ) / (n : ℝ) = -((1 : ℝ) / (n : ℝ)) := by ring
    have hrGeExp : Real.exp (-1) ≤ r := Real.exp_le_exp.mpr (by rw [hNegEq]; linarith)
    -- Show 1/3 < exp(-1), i.e., exp(1) < 3 (from Real.exp_one_lt_d9)!
    have hExp1Lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hThirdLtExp : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr hExp1Lt3
    have hrGtThird : (1 / 3 : ℝ) < r := lt_of_lt_of_le hThirdLtExp hrGeExp
    have hrPos : 0 < r := by linarith
    have hrLe1 : r ≤ 1 := by
      have hNeg : -(1 : ℝ) / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hnPos)
      calc r = Real.exp (-(1 : ℝ) / (n : ℝ)) := rfl
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hNeg
        _ = 1 := Real.exp_zero
    -- Use log(1 + r) ≥ 2 r / (2 + r) > 2*(1/3)/(2 + 1/3) = 2/7 and log(1 + r^2) ≤ r^2 ≤ 1!
    have hLogLo : 2 * r / (2 + r) ≤ Real.log (1 + r) := log_one_add_ge_pade_clean r (le_of_lt hrPos)
    have h27Lt : (2 / 7 : ℝ) < 2 * r / (2 + r) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 7) (by linarith : 0 < 2 + r)]
      linarith
    have hLogHi : Real.log (1 + r ^ 2) ≤ 1 := by
      have h1 : Real.log (1 + r ^ 2) ≤ r ^ 2 := by
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r ^ 2)
        linarith
      have h2 : r ^ 2 ≤ 1 := by nlinarith
      linarith
    have hDeltaGt : 1 < 16 * Real.log (1 + r) - Real.log (1 + r ^ 2) := by linarith
    exact ⟨hDeltaGt, by nlinarith⟩
  · intro βs βw hLt
    refine ⟨(βs + βw) / 2, by linarith, by linarith, ?_⟩
    intro hOr
    rcases hOr with h1 | h2 <;> linarith

end D4HankelHaarAndBalabanRG
end Work
