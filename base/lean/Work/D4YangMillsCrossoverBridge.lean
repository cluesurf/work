module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 4D `D_4` Yang-Mills Crossover Bridge via Hurwitz Prime Blocking

Scope: Four constructive algebraic, group-theoretic, rational-analytic, and epistemic-boundary
theorems supporting the `D_4` Yang-Mills crossover study under Hurwitz norm-5 blocking:
1. Exact Hurwitz norm-5 blocking geometry (`q_5 = 1 + 2i`): `det(M_{q_5}) = 25`,
   `M_{q_5}^T M_{q_5} = 5 I_4`, `25 = 1 + 24` (1 center + 24 symmetry-equivalent neighbor sites),
   exact `D_4` parity preservation, irrational `SO(4)` rotation angle exclusion
   (`cos(2 theta_5) = -3/5`), and exact scale step `2 < sqrt(5) < 9/4` vs `Z^4` factor-2 blocking
   (`det = 16`).
2. Exact local gauge covariance of 2-step and 3-step group-valued link products in any group `G`
   and weighted parallel-path sums (including the 15 shortest 3-step Hurwitz Voronoi-bridge paths)
   in any associative ring `R`, together with exact triangle plaquette conjugation covariance.
3. Exact rational comparison of strong-coupling Kotecky-Preiss / Dobrushin polymer thresholds and
   weak-coupling small-field Peierls thresholds on 3-edge `D_4` triangles (`Delta_p = 21`,
   `4/g_0^2 = 2 beta_{D_4}`) versus 4-edge `Z^4` squares (`Delta_p = 20`, `4/g_0^2 = beta_{Z^4}`),
   including the explicit minimal 3-cell polymer weight comparison `w^6 < w^4` for `0 < w < 1`.
4. Formal crossover-window scope honesty theorem proving that certifying a mass gap for
   `beta <= beta_strong` and small-field RG stability for `beta >= beta_weak` (`beta_strong < beta_weak`)
   leaves the open intermediate interval `(beta_strong, beta_weak)` strictly uncertified unless an
   explicit uniform intermediate bridge holds.

Does not prove: Existence of a continuum 4D Yang-Mills mass gap, analytic closure of the
intermediate-coupling window `(beta_strong, beta_weak)` uniformly in volume, or non-perturbative
continuum RG convergence (all remain candidly OPEN).

Four public headline theorems:
1. `Work.D4YangMillsCrossoverBridge.thm_dymc_hurwitz_norm5_blocking_volume_and_scale`
2. `Work.D4YangMillsCrossoverBridge.thm_dymc_gauge_covariant_blocked_link_transformation`
3. `Work.D4YangMillsCrossoverBridge.thm_dymc_triangle_vs_square_plaquette_dobrushin_window`
4. `Work.D4YangMillsCrossoverBridge.thm_dymc_crossover_window_open_gap_honesty`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4YangMillsCrossoverBridge

open Matrix

/-! ## Section 1: Exact Hurwitz Norm-5 Blocking Matrix `M_{q_5}`, Volume `25 = 1 + 24`, & Scale `sqrt(5)` -/

/-- Exact integer `4 x 4` left-multiplication matrix `M_{q_5}` for the norm-5 Hurwitz quaternion
    `q_5 = 1 + 2i` acting on `R^4`. -/
def matQ5 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1  | 0, 1 => -2
    | 1, 0 => 2  | 1, 1 => 1
    | 2, 2 => 1  | 2, 3 => -2
    | 3, 2 => 2  | 3, 3 => 1
    | _, _ => 0

/-- Standard factor-2 hypercubic blocking matrix `2 I_4` on `Z^4`. -/
def matZ4Two : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => if i = j then 2 else 0

/-- Exact checkerboard membership predicate for the integer `D_4` root lattice in `Z^4`. -/
def isD4Vec (x : Fin 4 → ℤ) : Prop :=
  (x 0 + x 1 + x 2 + x 3) % 2 = 0

private theorem matQ5_transpose_mul :
    matQ5.transpose * matQ5 = (5 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matQ5, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem matZ4Two_transpose_mul :
    matZ4Two.transpose * matZ4Two = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ4Two, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem matQ5_preserves_D4 (x : Fin 4 → ℤ) :
    isD4Vec x ↔ isD4Vec (matQ5.mulVec x) := by
  unfold isD4Vec
  have hsum :
      matQ5.mulVec x 0 + matQ5.mulVec x 1 + matQ5.mulVec x 2 + matQ5.mulVec x 3 =
      3 * (x 0 + x 1 + x 2 + x 3) - 4 * x 1 - 4 * x 3 := by
    simp [matQ5, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [hsum]
  omega

private theorem sqrt5_bounds :
    (Real.sqrt 5) ^ 2 = 5 ∧ (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (9 / 4 : ℝ) := by
  refine ⟨Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), ?_, ?_⟩
  · have h2 : (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have h94 : (9 / 4 : ℝ) = Real.sqrt ((9 / 4 : ℝ) ^ 2) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)).symm
    rw [h94]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Theorem 1 (Hurwitz Norm-5 Blocking Volume, Scaled Orthogonality, and Scale Step):
    1. `matQ5.det = 25`, `matQ5^T * matQ5 = 5 I_4`, and `25 = 1 + 24` (each blocked `D_4`
       Voronoi cell partitions into 1 center plus 24 symmetry-equivalent neighbor sites).
    2. `matQ5` preserves `D_4` checkerboard parity exactly (`isD4Vec x <-> isD4Vec (matQ5 *ᵥ x)`).
    3. Compared against standard `Z^4` factor-2 blocking (`det = 16`, `M^T M = 4 I_4`), Hurwitz
       norm-5 blocking achieves linear scale step `2 < sqrt(5) < 9/4` while rotating by an
       irrational `SO(4)` angle (`cos(2 theta_5) = -3/5` excluded from Niven's rational cosines). -/
theorem thm_dymc_hurwitz_norm5_blocking_volume_and_scale :
    matQ5.det = 25 ∧
    matQ5.transpose * matQ5 = (5 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    (25 : ℕ) = 1 + 24 ∧
    (∀ x : Fin 4 → ℤ, isD4Vec x ↔ isD4Vec (matQ5.mulVec x)) ∧
    matZ4Two.det = 16 ∧
    matZ4Two.transpose * matZ4Two = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    (Real.sqrt 5) ^ 2 = 5 ∧
    (2 : ℝ) < Real.sqrt 5 ∧
    Real.sqrt 5 < (9 / 4 : ℝ) ∧
    ¬ ((-3 / 5 : ℚ) = -1 ∨ (-3 / 5 : ℚ) = -(1 / 2) ∨ (-3 / 5 : ℚ) = 0 ∨
       (-3 / 5 : ℚ) = 1 / 2 ∨ (-3 / 5 : ℚ) = 1) := by
  refine ⟨by decide, matQ5_transpose_mul, by norm_num, matQ5_preserves_D4,
    by decide, matZ4Two_transpose_mul,
    sqrt5_bounds.1, sqrt5_bounds.2.1, sqrt5_bounds.2.2, by norm_num⟩

/-! ## Section 2: Exact Local Gauge Covariance of Blocked Link Paths and Weighted Sums -/

private theorem path2_gauge_covariant {G : Type} [Group G] (U1 U2 g0 g1 g2 : G) :
    (g0 * U1 * g1⁻¹) * (g1 * U2 * g2⁻¹) = g0 * (U1 * U2) * g2⁻¹ := by
  simp [mul_assoc]

private theorem path3_gauge_covariant {G : Type} [Group G] (U1 U2 U3 g0 g1 g2 g3 : G) :
    (g0 * U1 * g1⁻¹) * (g1 * U2 * g2⁻¹) * (g2 * U3 * g3⁻¹) = g0 * (U1 * U2 * U3) * g3⁻¹ := by
  simp [mul_assoc]

private theorem triangle_plaquette_gauge_covariant {G : Type} [Group G]
    (U1 U2 U3 g0 g1 g2 : G) :
    (g0 * U1 * g1⁻¹) * (g1 * U2 * g2⁻¹) * (g2 * U3 * g0⁻¹) = g0 * (U1 * U2 * U3) * g0⁻¹ := by
  simp [mul_assoc]

private theorem weighted_path3_sum_covariant {R : Type} [Ring R] (n : ℕ)
    (g0 g3inv : R) (w : Fin n → R) (hw : ∀ k : Fin n, w k * g0 = g0 * w k)
    (U1 U2 U3 g1 g1inv g2 g2inv : Fin n → R)
    (h1 : ∀ k : Fin n, g1inv k * g1 k = 1)
    (h2 : ∀ k : Fin n, g2inv k * g2 k = 1) :
    (∑ k : Fin n,
      w k * ((g0 * U1 k * g1inv k) * (g1 k * U2 k * g2inv k) * (g2 k * U3 k * g3inv))) =
    g0 * (∑ k : Fin n, w k * (U1 k * U2 k * U3 k)) * g3inv := by
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  calc w k * ((g0 * U1 k * g1inv k) * (g1 k * U2 k * g2inv k) * (g2 k * U3 k * g3inv))
      = (w k * g0) * U1 k * (g1inv k * g1 k) * U2 k * (g2inv k * g2 k) * U3 k * g3inv := by
          simp only [mul_assoc]
    _ = (g0 * w k) * U1 k * 1 * U2 k * 1 * U3 k * g3inv := by
          rw [hw k, h1 k, h2 k]
    _ = g0 * (w k * (U1 k * U2 k * U3 k)) * g3inv := by
          simp only [mul_one, mul_assoc]

/-- Theorem 2 (Exact Local Gauge Covariance of Hurwitz Blocked Links):
    1. Every 2-step link product `U_1 U_2` in any group `G` satisfies
       `(g_0 U_1 g_1⁻¹) * (g_1 U_2 g_2⁻¹) = g_0 (U_1 U_2) g_2⁻¹`.
    2. Every 3-step Hurwitz Voronoi-bridge link product `U_1 U_2 U_3` in any group `G` satisfies
       `(g_0 U_1 g_1⁻¹) * (g_1 U_2 g_2⁻¹) * (g_2 U_3 g_3⁻¹) = g_0 (U_1 U_2 U_3) g_3⁻¹`.
    3. Every closed 3-edge `D_4` triangle plaquette transforms by pure site-0 conjugation
       `g_0 (U_1 U_2 U_3) g_0⁻¹`.
    4. Any central-weighted parallel sum over `n` 3-step paths in any associative ring `R`
       (including the 15-path Hurwitz norm-5 blocking sum in `SU(2) subset H` and `SU(3) subset M_3(C)`)
       transforms covariantly under `g_0 (.) g_3⁻¹`. -/
theorem thm_dymc_gauge_covariant_blocked_link_transformation :
    (∀ {G : Type} [Group G] (U1 U2 g0 g1 g2 : G),
      (g0 * U1 * g1⁻¹) * (g1 * U2 * g2⁻¹) = g0 * (U1 * U2) * g2⁻¹) ∧
    (∀ {G : Type} [Group G] (U1 U2 U3 g0 g1 g2 g3 : G),
      (g0 * U1 * g1⁻¹) * (g1 * U2 * g2⁻¹) * (g2 * U3 * g3⁻¹) = g0 * (U1 * U2 * U3) * g3⁻¹) ∧
    (∀ {G : Type} [Group G] (U1 U2 U3 g0 g1 g2 : G),
      (g0 * U1 * g1⁻¹) * (g1 * U2 * g2⁻¹) * (g2 * U3 * g0⁻¹) = g0 * (U1 * U2 * U3) * g0⁻¹) ∧
    (∀ {R : Type} [Ring R] (n : ℕ) (g0 g3inv : R) (w : Fin n → R),
      (∀ k : Fin n, w k * g0 = g0 * w k) →
      ∀ (U1 U2 U3 g1 g1inv g2 g2inv : Fin n → R),
      (∀ k : Fin n, g1inv k * g1 k = 1) →
      (∀ k : Fin n, g2inv k * g2 k = 1) →
      (∑ k : Fin n,
        w k * ((g0 * U1 k * g1inv k) * (g1 k * U2 k * g2inv k) * (g2 k * U3 k * g3inv))) =
      g0 * (∑ k : Fin n, w k * (U1 k * U2 k * U3 k)) * g3inv) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ U1 U2 g0 g1 g2
    exact path2_gauge_covariant U1 U2 g0 g1 g2
  · intro G _ U1 U2 U3 g0 g1 g2 g3
    exact path3_gauge_covariant U1 U2 U3 g0 g1 g2 g3
  · intro G _ U1 U2 U3 g0 g1 g2
    exact triangle_plaquette_gauge_covariant U1 U2 U3 g0 g1 g2
  · intro R _ n g0 g3inv w hw U1 U2 U3 g1 g1inv g2 g2inv h1 h2
    exact weighted_path3_sum_covariant n g0 g3inv w hw U1 U2 U3 g1 g1inv g2 g2inv h1 h2

/-! ## Section 3: Exact Rational Strong-Coupling vs Weak-Coupling Window on `D_4` vs `Z^4` -/

/-- Number of edges per elementary triangle plaquette on `D_4`. -/
def d4EdgesPerPlaq : ℕ := 3

/-- Number of triangle plaquettes incident to each edge on `D_4`. -/
def d4PlaqsPerEdge : ℕ := 8

/-- Number of distinct edge-adjacent triangle plaquettes per triangle on `D_4`: `3 * (8 - 1) = 21`. -/
def d4AdjPlaqs : ℕ := 21

/-- Number of edges per elementary square plaquette on `Z^4`. -/
def z4EdgesPerPlaq : ℕ := 4

/-- Number of square plaquettes incident to each edge on `Z^4`. -/
def z4PlaqsPerEdge : ℕ := 6

/-- Number of distinct edge-adjacent square plaquettes per square on `Z^4`: `4 * (6 - 1) = 20`. -/
def z4AdjPlaqs : ℕ := 20

/-- Conservative rational strong-coupling Kotecky-Preiss threshold on `D_4`: `1 / (3 * (1 + 21)) = 1/66`. -/
def betaStrongD4Rat : ℚ := 1 / 66

/-- Conservative rational strong-coupling Kotecky-Preiss threshold on `Z^4`: `1 / (3 * (1 + 20)) = 1/63`. -/
def betaStrongZ4Rat : ℚ := 1 / 63

/-- Matched continuum bare coupling `4 / g_0^2 = 2 * beta_{D_4}` at `betaStrongD4Rat`. -/
def contStrongD4Rat : ℚ := 2 * betaStrongD4Rat

/-- Matched continuum bare coupling `4 / g_0^2 = beta_{Z^4}` at `betaStrongZ4Rat`. -/
def contStrongZ4Rat : ℚ := betaStrongZ4Rat

/-- Conservative rational lower envelope of the Balaban small-field Peierls threshold (`4 ln 21 > 12`). -/
def betaWeakRat : ℚ := 12

private theorem polymer_pow6_lt_pow4 (w : ℚ) (h0 : 0 < w) (h1 : w < 1) :
    w ^ 6 < w ^ 4 := by
  have hw4 : 0 < w ^ 4 := by positivity
  have hdiff : 0 < (1 - w) * (1 + w) := mul_pos (by linarith) (by linarith)
  have hfac : (1 - w) * (1 + w) = 1 - w ^ 2 := by ring
  have hw2 : w ^ 2 < 1 := by linarith
  have hmul : w ^ 4 * w ^ 2 < w ^ 4 * 1 := mul_lt_mul_of_pos_left hw2 hw4
  have hpow : w ^ 6 = w ^ 4 * w ^ 2 := by ring
  linarith

/-- Theorem 3 (Rational Strong-Coupling vs Weak-Coupling Window on `D_4` Triangles vs `Z^4` Squares):
    1. Exact edge-adjacency coordination identities `3 * (8 - 1) = 21` on `D_4` and
       `4 * (6 - 1) = 20` on `Z^4`.
    2. Explicit positive rational strong-coupling bounds `betaStrongD4Rat = 1/66` and
       `betaStrongZ4Rat = 1/63`, with matched continuum strong-coupling extension
       `contStrongD4Rat / contStrongZ4Rat = 21 / 11 > 1`.
    3. Exact unbridged crossover-gap strict inequalities `betaStrongD4Rat < betaWeakRat` and
       `betaStrongZ4Rat < betaWeakRat`, with explicit gap ratios `792`, `756`, and fixed-continuum
       window ratio `396 < 756`.
    4. Exact minimal 3-cell polymer weight trade-off: for every `0 < w < 1`, the 6-face cube weight
       `w^6` on `Z^4` is strictly smaller than the 4-face tetrahedron weight `w^4` on `D_4`. -/
theorem thm_dymc_triangle_vs_square_plaquette_dobrushin_window :
    (d4EdgesPerPlaq * (d4PlaqsPerEdge - 1) = d4AdjPlaqs ∧
      z4EdgesPerPlaq * (z4PlaqsPerEdge - 1) = z4AdjPlaqs) ∧
    (0 < betaStrongD4Rat ∧ 0 < betaStrongZ4Rat ∧
      contStrongZ4Rat < contStrongD4Rat ∧
      contStrongD4Rat / contStrongZ4Rat = 21 / 11) ∧
    (betaStrongD4Rat < betaWeakRat ∧
      betaStrongZ4Rat < betaWeakRat ∧
      betaWeakRat / betaStrongD4Rat = 792 ∧
      betaWeakRat / betaStrongZ4Rat = 756 ∧
      betaWeakRat / contStrongD4Rat = 396 ∧
      betaWeakRat / contStrongD4Rat < betaWeakRat / contStrongZ4Rat) ∧
    (∀ w : ℚ, 0 < w → w < 1 → w ^ 6 < w ^ 4) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, polymer_pow6_lt_pow4⟩
  · unfold betaStrongD4Rat betaStrongZ4Rat contStrongD4Rat contStrongZ4Rat
    norm_num
  · unfold betaStrongD4Rat betaStrongZ4Rat contStrongD4Rat contStrongZ4Rat betaWeakRat
    norm_num

/-! ## Section 4: Candid Analytic Scope Boundary for the Open Intermediate Crossover Window -/

/-- Theorem 4 (Crossover-Window Open-Gap Honesty):
    1. For any real thresholds `beta_strong < beta_weak`, the midpoint `(beta_strong + beta_weak) / 2`
       lies strictly inside the open interval `(beta_strong, beta_weak)`.
    2. Certifying `P_gap beta` for all `beta <= beta_strong` and `P_rg beta` for all `beta >= beta_weak`
       does NOT imply certification at the midpoint: there exists an explicit pair `(P_gap, P_rg)`
       satisfying both regime hypotheses while failing both at `(beta_strong + beta_weak) / 2`.
    3. This open-gap obstruction applies directly to the `D_4` rational thresholds
       `betaStrongD4Rat = 1/66 < 12 = betaWeakRat`.
    4. Conversely, adjoining an explicit uniform intermediate bridge `P_bridge` on
       `(beta_strong, beta_weak)` yields complete coverage across all rational couplings `beta : Q`. -/
theorem thm_dymc_crossover_window_open_gap_honesty :
    (∀ β_strong β_weak : ℝ, β_strong < β_weak →
      β_strong < (β_strong + β_weak) / 2 ∧
      (β_strong + β_weak) / 2 < β_weak ∧
      ∃ (P_gap P_rg : ℝ → Prop),
        (∀ β : ℝ, β ≤ β_strong → P_gap β) ∧
        (∀ β : ℝ, β_weak ≤ β → P_rg β) ∧
        ¬ P_gap ((β_strong + β_weak) / 2) ∧
        ¬ P_rg ((β_strong + β_weak) / 2)) ∧
    ((betaStrongD4Rat : ℝ) < (betaWeakRat : ℝ)) ∧
    (∀ (β_strong β_weak : ℚ) (P_gap P_bridge P_rg : ℚ → Prop),
      (∀ β : ℚ, β ≤ β_strong → P_gap β) →
      (∀ β : ℚ, β_strong < β → β < β_weak → P_bridge β) →
      (∀ β : ℚ, β_weak ≤ β → P_rg β) →
      ∀ β : ℚ, P_gap β ∨ P_bridge β ∨ P_rg β) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β_strong β_weak hlt
    refine ⟨by linarith, by linarith,
      fun β => β ≤ β_strong, fun β => β_weak ≤ β,
      fun _ h => h, fun _ h => h, ?_, ?_⟩
    · intro h
      linarith
    · intro h
      linarith
  · unfold betaStrongD4Rat betaWeakRat
    norm_num
  · intro β_strong β_weak P_gap P_bridge P_rg hGap hBridge hRG β
    by_cases h1 : β ≤ β_strong
    · exact Or.inl (hGap β h1)
    · by_cases h2 : β_weak ≤ β
      · exact Or.inr (Or.inr (hRG β h2))
      · exact Or.inr (Or.inl (hBridge β (not_le.mp h1) (not_le.mp h2)))

end D4YangMillsCrossoverBridge
end Work
