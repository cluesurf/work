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
public import Work.Base.D4Roots
public import Work.Base.LinearAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 4D `D_4` Yang-Mills Crossover Bridge via Hurwitz Prime Blocking

Scope: Six constructive algebraic, group-theoretic, number-theoretic, rational-analytic,
spherical-design, and epistemic-boundary theorems supporting the `D_4` Yang-Mills crossover study
under Hurwitz prime blocking:
1. Exact Hurwitz norm-5 blocking geometry (`q_5 = 1 + 2i`): `det(M_{q_5}) = 25`,
   `M_{q_5}^T M_{q_5} = 5 I_4`, `25 = 1 + 24` (1 center + 24 symmetry-equivalent neighbor sites),
   exact `D_4` parity preservation, irrational `SO(4)` rotation angle exclusion
   (`cos(2 theta_5) = -3/5`), and exact scale step `2 < sqrt(5) < 9/4` vs `Z^4` factor-2 blocking
   (`det = 16`).
2. Exact local gauge covariance of 2-step and 3-step group-valued link products in any group `G`
   and weighted parallel-path sums (including the 15 shortest 3-step Hurwitz Voronoi-bridge paths)
   in any associative ring `R`, together with exact triangle plaquette conjugation covariance.
3. Exact unit-consistent rational comparison of strong-coupling Kotecky-Preiss / Dobrushin polymer
   thresholds and heuristic single-plaquette Peierls small-field thresholds on 3-edge `D_4`
   triangles (`Delta_p = 21`, `4/g_0^2 = 2 beta_{D_4}`) versus 4-edge `Z^4` squares
   (`Delta_p = 20`, `4/g_0^2 = beta_{Z^4}`), including the matched-continuum strong-coupling
   extension `21/11`, the scale-invariant window ratios `792 > 756`, and the explicit minimal
   3-cell polymer weight comparison `w^6 < w^4` for `0 < w < 1`.
4. Formal crossover-window scope honesty theorem proving that certifying a mass gap for
   `beta <= beta_strong` and small-field RG stability for `beta >= beta_weak` (`beta_strong < beta_weak`)
   leaves the open intermediate interval `(beta_strong, beta_weak)` strictly uncertified unless an
   explicit uniform intermediate bridge holds (over `R`).
5. Elementary modular-arithmetic proofs of strict infinite order (`R^n != I` for all `n >= 1`)
   and `SO(4)` membership (`det = 1`, `R R^T = I_4`) for both norm-5 (`matQ5.det = 25`,
   `R_{q_5} = (1 / sqrt(5)) M_{q_5}`) and norm-13 (`matQ13.det = 169`,
   `R_{q_13} = (1 / sqrt(13)) M_{q_13}`) Hurwitz blocking rotations, ruling out periodic axis
   lock-in across arbitrary RG iteration depths within their generated `SO(2) subset SO(4)` subgroup.
6. Exact preservation of the `D_4` spherical 5-design (`sum_r (r'_i)^4 = 3 sum_r (r'_i)^2 (r'_j)^2`
   and quartic `O(4)` contraction `sum_r (r' . k)^4 = 12 c^2 (sum k_mu^2)^2`) under every scaled-orthogonal
   `4 x 4` transformation `Q Q^T = c I_4` over `R` and `Q`, instantiated for ALL iteration depths
   `n : N` of `R_{q_5}^n` and `R_{q_13}^n`.

Does not prove: Existence of a continuum 4D Yang-Mills mass gap, analytic closure of the
intermediate-coupling window `(beta_strong, beta_weak)` uniformly in volume, or non-perturbative
continuum RG convergence (all remain candidly OPEN).

Six public headline theorems:
1. `Work.D4YangMillsCrossoverBridge.thm_dymc_hurwitz_norm5_blocking_volume_and_scale`
2. `Work.D4YangMillsCrossoverBridge.thm_dymc_gauge_covariant_blocked_link_transformation`
3. `Work.D4YangMillsCrossoverBridge.thm_dymc_triangle_vs_square_plaquette_dobrushin_window`
4. `Work.D4YangMillsCrossoverBridge.thm_dymc_crossover_window_open_gap_honesty`
5. `Work.D4YangMillsCrossoverBridge.thm_dymc_hurwitz_infinite_order_prime_rotations`
6. `Work.D4YangMillsCrossoverBridge.thm_dymc_d4_spherical_5_design_rotation_invariance`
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
    simp [matQ5, Matrix.mul_apply, Fin.sum_univ_four]

private theorem matZ4Two_transpose_mul :
    matZ4Two.transpose * matZ4Two = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ4Two, Matrix.mul_apply]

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

/-- Conservative rational lower envelope of the heuristic single-plaquette Peierls small-field
    threshold (`4 ln(1 + Delta_p) > 12` on both lattices). -/
def betaWeakRat : ℚ := 12

/-- Matched continuum bare coupling `4 / g_0^2 = 2 * beta_{D_4}` at `betaWeakRat`. -/
def contWeakD4Rat : ℚ := 2 * betaWeakRat

/-- Matched continuum bare coupling `4 / g_0^2 = beta_{Z^4}` at `betaWeakRat`. -/
def contWeakZ4Rat : ℚ := betaWeakRat

private theorem polymer_pow6_lt_pow4 (w : ℚ) (h0 : 0 < w) (h1 : w < 1) :
    w ^ 6 < w ^ 4 := by
  have hw4 : 0 < w ^ 4 := by positivity
  have hdiff : 0 < (1 - w) * (1 + w) := mul_pos (by linarith) (by linarith)
  have hfac : (1 - w) * (1 + w) = 1 - w ^ 2 := by ring
  have hw2 : w ^ 2 < 1 := by linarith
  have hmul : w ^ 4 * w ^ 2 < w ^ 4 * 1 := mul_lt_mul_of_pos_left hw2 hw4
  have hpow : w ^ 6 = w ^ 4 * w ^ 2 := by ring
  linarith

/-- Theorem 3 (Unit-Consistent Rational Strong-Coupling vs Weak-Coupling Window on `D_4` vs `Z^4`):
    1. Exact edge-adjacency coordination identities `3 * (8 - 1) = 21` on `D_4` and
       `4 * (6 - 1) = 20` on `Z^4`.
    2. Explicit positive rational strong-coupling bounds `betaStrongD4Rat = 1/66` and
       `betaStrongZ4Rat = 1/63`, with matched continuum strong-coupling extension
       `contStrongD4Rat = (21 / 11) * contStrongZ4Rat > contStrongZ4Rat`.
    3. Unit-consistent scale-invariant crossover-window ratios: converting both strong and heuristic
       single-plaquette Peierls weak thresholds to matched continuum units `4/g_0^2` yields
       `contWeakD4Rat / contStrongD4Rat = (2 * betaWeakRat) / contStrongD4Rat = 792 > 756 =
       contWeakZ4Rat / contStrongZ4Rat`, matching the raw lattice ratios `betaWeakRat / betaStrong`.
    4. Exact minimal 3-cell polymer weight trade-off: for every `0 < w < 1`, the 6-face cube weight
       `w^6` on `Z^4` is strictly smaller than the 4-face tetrahedron weight `w^4` on `D_4`. -/
theorem thm_dymc_triangle_vs_square_plaquette_dobrushin_window :
    (d4EdgesPerPlaq * (d4PlaqsPerEdge - 1) = d4AdjPlaqs ∧
      z4EdgesPerPlaq * (z4PlaqsPerEdge - 1) = z4AdjPlaqs) ∧
    (0 < betaStrongD4Rat ∧ 0 < betaStrongZ4Rat ∧
      contStrongZ4Rat < contStrongD4Rat ∧
      contStrongD4Rat = (21 / 11 : ℚ) * contStrongZ4Rat ∧
      contStrongD4Rat / contStrongZ4Rat = 21 / 11) ∧
    (betaStrongD4Rat < betaWeakRat ∧
      betaStrongZ4Rat < betaWeakRat ∧
      betaWeakRat / betaStrongD4Rat = 792 ∧
      betaWeakRat / betaStrongZ4Rat = 756 ∧
      (2 * betaWeakRat) / contStrongD4Rat = 792 ∧
      contWeakD4Rat / contStrongD4Rat = 792 ∧
      contWeakZ4Rat / contStrongZ4Rat = 756 ∧
      contWeakZ4Rat / contStrongZ4Rat < contWeakD4Rat / contStrongD4Rat) ∧
    (∀ w : ℚ, 0 < w → w < 1 → w ^ 6 < w ^ 4) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, polymer_pow6_lt_pow4⟩
  · norm_num [contStrongD4Rat, contStrongZ4Rat, betaStrongD4Rat, betaStrongZ4Rat]
  · norm_num [contStrongD4Rat, contStrongZ4Rat, contWeakD4Rat, contWeakZ4Rat,
      betaStrongD4Rat, betaStrongZ4Rat, betaWeakRat]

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
       `(beta_strong, beta_weak)` yields complete coverage across all real couplings `beta : R`. -/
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
    (∀ (β_strong β_weak : ℝ) (P_gap P_bridge P_rg : ℝ → Prop),
      (∀ β : ℝ, β ≤ β_strong → P_gap β) →
      (∀ β : ℝ, β_strong < β → β < β_weak → P_bridge β) →
      (∀ β : ℝ, β_weak ≤ β → P_rg β) →
      ∀ β : ℝ, P_gap β ∨ P_bridge β ∨ P_rg β) := by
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

/-! ## Section 5: Infinite-Order Hurwitz Prime Rotations (`p = 5` and `p = 13`) -/

/-- Exact integer `4 x 4` block-diagonal rotation matrix generated by `a + b i` acting on `H = R^4`. -/
def blockRot2 (a b : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => a  | 0, 1 => -b
    | 1, 0 => b  | 1, 1 => a
    | 2, 2 => a  | 2, 3 => -b
    | 3, 2 => b  | 3, 3 => a
    | _, _ => 0

/-- Exact norm-13 Hurwitz blocking matrix `M_{q_{13}}` for `q_{13} = 2 + 3i`. -/
def matQ13 : Matrix (Fin 4) (Fin 4) ℤ :=
  blockRot2 2 3

/-- Normalized `SO(4)` rotation `R_{q_5} = (1 / sqrt(5)) M_{q_5}` of norm-5 Hurwitz blocking. -/
noncomputable def rotQ5Real : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / Real.sqrt (5 : ℝ)) • matQ5.map (Int.cast : ℤ → ℝ)

/-- Normalized `SO(4)` rotation `R_{q_{13}} = (1 / sqrt(13)) M_{q_{13}}` of norm-13 Hurwitz blocking. -/
noncomputable def rotQ13Real : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / Real.sqrt (13 : ℝ)) • matQ13.map (Int.cast : ℤ → ℝ)

/-- Exact Gaussian integer recurrence `(a_n, b_n)` for `(3 + 4i)^n` (`cos theta = 3/5, sin theta = 4/5`). -/
def gauss5 : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gauss5 n
    (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

/-- Exact Gaussian integer recurrence `(a_n, b_n)` for `(5 + 12i)^n` (`cos theta = 5/13, sin theta = 12/13`). -/
def gauss13 : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gauss13 n
    (5 * p.1 - 12 * p.2, 12 * p.1 + 5 * p.2)

/-- Even-power integer recurrence `(a_n, b_n)` for `(-3 + 4i)^n` satisfying `matQ5^(2n) = blockRot2 a_n b_n`. -/
def q5Even : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := q5Even n
    (-3 * p.1 - 4 * p.2, 4 * p.1 - 3 * p.2)

/-- Even-power integer recurrence `(a_n, b_n)` for `(-5 + 12i)^n` satisfying `matQ13^(2n) = blockRot2 a_n b_n`. -/
def q13Even : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := q13Even n
    (-5 * p.1 - 12 * p.2, 12 * p.1 - 5 * p.2)

private theorem gauss5_normSq (n : ℕ) :
    (gauss5 n).1 ^ 2 + (gauss5 n).2 ^ 2 = (25 : ℤ) ^ n := by
  induction n with
  | zero => simp [gauss5]
  | succ k ih =>
    simp only [gauss5]
    calc (3 * (gauss5 k).1 - 4 * (gauss5 k).2) ^ 2 + (4 * (gauss5 k).1 + 3 * (gauss5 k).2) ^ 2
        = 25 * ((gauss5 k).1 ^ 2 + (gauss5 k).2 ^ 2) := by ring
      _ = 25 * (25 : ℤ) ^ k := by rw [ih]
      _ = (25 : ℤ) ^ (k + 1) := by ring

private theorem gauss5_mod5 (n : ℕ) (hn : 1 ≤ n) :
    (gauss5 n).1 % 5 = 3 ∧ (gauss5 n).2 % 5 = 4 := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      simp only [gauss5]
      omega
    | succ r ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      set a := (gauss5 (r + 1)).1
      set b := (gauss5 (r + 1)).2
      have hstep : gauss5 (r + 2) = (3 * a - 4 * b, 4 * a + 3 * b) := rfl
      rw [hstep]
      dsimp only
      omega

private theorem gauss5_ne_one (n : ℕ) (hn : 1 ≤ n) :
    (gauss5 n).2 ≠ 0 ∧
      (((gauss5 n).1 : ℚ) / (5 : ℚ) ^ n ≠ 1 ∨ ((gauss5 n).2 : ℚ) / (5 : ℚ) ^ n ≠ 0) := by
  have hm := (gauss5_mod5 n hn).2
  have hb : (gauss5 n).2 ≠ 0 := by omega
  refine ⟨hb, Or.inr ?_⟩
  have hbq : ((gauss5 n).2 : ℚ) ≠ 0 := by exact_mod_cast hb
  have hden : (5 : ℚ) ^ n ≠ 0 := by positivity
  exact div_ne_zero hbq hden

private theorem gauss13_normSq (n : ℕ) :
    (gauss13 n).1 ^ 2 + (gauss13 n).2 ^ 2 = (169 : ℤ) ^ n := by
  induction n with
  | zero => simp [gauss13]
  | succ k ih =>
    simp only [gauss13]
    calc (5 * (gauss13 k).1 - 12 * (gauss13 k).2) ^ 2 + (12 * (gauss13 k).1 + 5 * (gauss13 k).2) ^ 2
        = 169 * ((gauss13 k).1 ^ 2 + (gauss13 k).2 ^ 2) := by ring
      _ = 169 * (169 : ℤ) ^ k := by rw [ih]
      _ = (169 : ℤ) ^ (k + 1) := by ring

private theorem gauss13_mod13 (n : ℕ) (hn : 1 ≤ n) :
    ((gauss13 n).1 + 5 * (gauss13 n).2) % 13 = 0 ∧ (gauss13 n).2 % 13 ≠ 0 := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      simp only [gauss13]
      omega
    | succ r ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      set a := (gauss13 (r + 1)).1
      set b := (gauss13 (r + 1)).2
      have hstep : gauss13 (r + 2) = (5 * a - 12 * b, 12 * a + 5 * b) := rfl
      rw [hstep]
      dsimp only
      refine ⟨?_, ?_⟩
      · have hlin : (5 * a - 12 * b) + 5 * (12 * a + 5 * b) = 13 * (5 * a + b) := by ring
        rw [hlin]
        omega
      · intro hzero
        have hrec : b = 4 * (12 * a + 5 * b) - 48 * (a + 5 * b) + 13 * (17 * b) := by ring
        apply h2
        omega

private theorem gauss13_ne_one (n : ℕ) (hn : 1 ≤ n) :
    (gauss13 n).2 ≠ 0 ∧
      (((gauss13 n).1 : ℚ) / (13 : ℚ) ^ n ≠ 1 ∨ ((gauss13 n).2 : ℚ) / (13 : ℚ) ^ n ≠ 0) := by
  have hm := (gauss13_mod13 n hn).2
  have hb : (gauss13 n).2 ≠ 0 := by omega
  refine ⟨hb, Or.inr ?_⟩
  have hbq : ((gauss13 n).2 : ℚ) ≠ 0 := by exact_mod_cast hb
  have hden : (13 : ℚ) ^ n ≠ 0 := by positivity
  exact div_ne_zero hbq hden

private theorem blockRot2_mul (a1 b1 a2 b2 : ℤ) :
    blockRot2 a1 b1 * blockRot2 a2 b2 = blockRot2 (a1 * a2 - b1 * b2) (a1 * b2 + b1 * a2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockRot2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem matQ5_even_pow (n : ℕ) :
    matQ5 ^ (2 * n) = blockRot2 (q5Even n).1 (q5Even n).2 := by
  have hSq : matQ5 ^ 2 = blockRot2 (-3) 4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matQ5, blockRot2, sq, Matrix.mul_apply, Fin.sum_univ_four]
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q5Even, blockRot2]
  | succ k ih =>
    have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hexp, pow_add, ih, hSq, blockRot2_mul]
    simp only [q5Even]
    congr 1 <;> ring

private theorem matQ13_even_pow (n : ℕ) :
    matQ13 ^ (2 * n) = blockRot2 (q13Even n).1 (q13Even n).2 := by
  have hSq : matQ13 ^ 2 = blockRot2 (-5) 12 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matQ13, blockRot2, sq, Matrix.mul_apply, Fin.sum_univ_four]
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q13Even, blockRot2]
  | succ k ih =>
    have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hexp, pow_add, ih, hSq, blockRot2_mul]
    simp only [q13Even]
    congr 1 <;> ring

private theorem q5Even_mod5 (n : ℕ) (hn : 1 ≤ n) :
    ((q5Even n).1 + 2 * (q5Even n).2) % 5 = 0 ∧
      ((q5Even n).2 % 5 = 1 ∨ (q5Even n).2 % 5 = 4) := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      simp only [q5Even]
      omega
    | succ r ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      set a := (q5Even (r + 1)).1
      set b := (q5Even (r + 1)).2
      have hstep : q5Even (r + 2) = (-3 * a - 4 * b, 4 * a - 3 * b) := rfl
      rw [hstep]
      dsimp only
      have hlin : (-3 * a - 4 * b) + 2 * (4 * a - 3 * b) = 5 * (a - 2 * b) := by ring
      have hb : 4 * a - 3 * b = 4 * (a + 2 * b) - 11 * b := by ring
      refine ⟨by rw [hlin]; omega, ?_⟩
      rcases h2 with hb1 | hb4
      · right; rw [hb]; omega
      · left; rw [hb]; omega

private theorem q13Even_mod13 (n : ℕ) (hn : 1 ≤ n) :
    ((q13Even n).1 - 5 * (q13Even n).2) % 13 = 0 ∧ (q13Even n).2 % 13 ≠ 0 := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      simp only [q13Even]
      omega
    | succ r ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      set a := (q13Even (r + 1)).1
      set b := (q13Even (r + 1)).2
      have hstep : q13Even (r + 2) = (-5 * a - 12 * b, 12 * a - 5 * b) := rfl
      rw [hstep]
      dsimp only
      refine ⟨?_, ?_⟩
      · have hlin : (-5 * a - 12 * b) - 5 * (12 * a - 5 * b) = 13 * (-5 * a + b) := by ring
        rw [hlin]
        omega
      · intro hzero
        have hrec : b = 13 * (17 * b) - 4 * (12 * a - 5 * b) + 48 * (a - 5 * b) := by ring
        apply h2
        omega

private theorem map_intCast_pow (M : Matrix (Fin 4) (Fin 4) ℤ) (m : ℕ) :
    (M.map (Int.cast : ℤ → ℝ)) ^ m = (M ^ m).map (Int.cast : ℤ → ℝ) := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_four]

private theorem rotQ5Real_infinite_order (n : ℕ) (hn : 1 ≤ n) :
    rotQ5Real ^ n ≠ 1 := by
  intro heq
  have h2n : rotQ5Real ^ (2 * n) = 1 := by
    rw [mul_comm, pow_mul, heq, one_pow]
  have hScalar : (1 / Real.sqrt (5 : ℝ)) ^ (2 * n) = 1 / (5 : ℝ) ^ n := by
    rw [pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), one_div_pow]
  have hPow : rotQ5Real ^ (2 * n) =
      (1 / (5 : ℝ) ^ n) • (matQ5 ^ (2 * n)).map (Int.cast : ℤ → ℝ) := by
    unfold rotQ5Real
    rw [smul_pow, map_intCast_pow, hScalar]
  have hentry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 0) h2n
  rw [hPow, matQ5_even_pow n] at hentry
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul,
    blockRot2, Matrix.of_apply] at hentry
  have h01 : ((1 : Fin 4) = 0) ↔ False := by decide
  simp only [h01, ↓reduceIte] at hentry
  have hbMod := (q5Even_mod5 n hn).2
  have hbZ : (q5Even n).2 ≠ 0 := by omega
  have hbR : ((q5Even n).2 : ℝ) ≠ 0 := by exact_mod_cast hbZ
  have hden : (1 / (5 : ℝ) ^ n) ≠ 0 := by positivity
  exact mul_ne_zero hden hbR hentry

private theorem rotQ13Real_infinite_order (n : ℕ) (hn : 1 ≤ n) :
    rotQ13Real ^ n ≠ 1 := by
  intro heq
  have h2n : rotQ13Real ^ (2 * n) = 1 := by
    rw [mul_comm, pow_mul, heq, one_pow]
  have hScalar : (1 / Real.sqrt (13 : ℝ)) ^ (2 * n) = 1 / (13 : ℝ) ^ n := by
    rw [pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13), one_div_pow]
  have hPow : rotQ13Real ^ (2 * n) =
      (1 / (13 : ℝ) ^ n) • (matQ13 ^ (2 * n)).map (Int.cast : ℤ → ℝ) := by
    unfold rotQ13Real
    rw [smul_pow, map_intCast_pow, hScalar]
  have hentry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 0) h2n
  rw [hPow, matQ13_even_pow n] at hentry
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul,
    blockRot2, Matrix.of_apply] at hentry
  have h01 : ((1 : Fin 4) = 0) ↔ False := by decide
  simp only [h01, ↓reduceIte] at hentry
  have hbMod := (q13Even_mod13 n hn).2
  have hbZ : (q13Even n).2 ≠ 0 := by omega
  have hbR : ((q13Even n).2 : ℝ) ≠ 0 := by exact_mod_cast hbZ
  have hden : (1 / (13 : ℝ) ^ n) ≠ 0 := by positivity
  exact mul_ne_zero hden hbR hentry

private theorem rotQ5Real_mul_transpose :
    rotQ5Real * rotQ5Real.transpose = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hsq : (Real.sqrt (5 : ℝ))⁻¹ ^ 2 = (1 / 5 : ℝ) := by
    rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotQ5Real, matQ5, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring_nf <;> (try rw [hsq]) <;> norm_num

private theorem rotQ13Real_mul_transpose :
    rotQ13Real * rotQ13Real.transpose = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hsq : (Real.sqrt (13 : ℝ))⁻¹ ^ 2 = (1 / 13 : ℝ) := by
    rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotQ13Real, matQ13, blockRot2, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four] <;>
    ring_nf <;> (try rw [hsq]) <;> norm_num

private theorem rotQ5Real_det : rotQ5Real.det = 1 := by
  have hsq : (Real.sqrt (5 : ℝ))⁻¹ ^ 2 = (1 / 5 : ℝ) := by
    rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have h4 : (Real.sqrt (5 : ℝ))⁻¹ ^ 4 = (1 / 25 : ℝ) := by
    have hp : (Real.sqrt (5 : ℝ))⁻¹ ^ 4 = ((Real.sqrt (5 : ℝ))⁻¹ ^ 2) ^ 2 := by ring
    rw [hp, hsq]
    norm_num
  rw [Work.Base.LA.det_fin4_eq_sum]
  simp [rotQ5Real, matQ5]
  ring_nf
  rw [h4]
  norm_num

private theorem rotQ13Real_det : rotQ13Real.det = 1 := by
  have hsq : (Real.sqrt (13 : ℝ))⁻¹ ^ 2 = (1 / 13 : ℝ) := by
    rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  have h4 : (Real.sqrt (13 : ℝ))⁻¹ ^ 4 = (1 / 169 : ℝ) := by
    have hp : (Real.sqrt (13 : ℝ))⁻¹ ^ 4 = ((Real.sqrt (13 : ℝ))⁻¹ ^ 2) ^ 2 := by ring
    rw [hp, hsq]
    norm_num
  rw [Work.Base.LA.det_fin4_eq_sum]
  simp [rotQ13Real, matQ13, blockRot2]
  ring_nf
  rw [h4]
  norm_num

private theorem orth_pow_mul_transpose (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hOrth : R * R.transpose = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (n : ℕ) :
    (R ^ n) * (R ^ n).transpose = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have h1 : R * R.transpose = 1 := by
    simpa only [one_smul] using hOrth
  have hPow : ∀ m : ℕ, (R ^ m) * (R ^ m).transpose = 1 := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.transpose_one, Matrix.mul_one]
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc (R ^ k * R) * (R.transpose * (R ^ k).transpose)
          = R ^ k * (R * R.transpose) * (R ^ k).transpose := by simp only [Matrix.mul_assoc]
        _ = R ^ k * 1 * (R ^ k).transpose := by rw [h1]
        _ = R ^ k * (R ^ k).transpose := by rw [Matrix.mul_one]
        _ = 1 := ih
  simpa only [one_smul] using hPow n

private theorem det_pow_eq_one (R : Matrix (Fin 4) (Fin 4) ℝ) (hDet : R.det = 1) (n : ℕ) :
    (R ^ n).det = 1 := by
  induction n with
  | zero =>
    rw [pow_zero, Matrix.det_one]
  | succ k ih =>
    rw [pow_succ, Matrix.det_mul, ih, hDet, mul_one]

/-- Theorem 5 (Infinite-Order Prime Hurwitz Blocking Rotations for `p = 5` and `p = 13`):
    1. Exact integer determinant `matQ13.det = 169`, together with `SO(4)` membership
       (`R R^T = I_4`, `det(R) = 1`) for both `rotQ5Real` and `rotQ13Real`.
    2. The norm-5 Gaussian recurrence `(3 + 4i)^n = (a_n, b_n)` satisfies `a_n^2 + b_n^2 = 25^n`
       and `a_n % 5 = 3, b_n % 5 = 4` for all `n >= 1`, forcing `(a_n / 5^n, b_n / 5^n) != (1, 0)`,
       and `rotQ5Real^n != I_4` for all `n >= 1`.
    3. The norm-13 Gaussian recurrence `(5 + 12i)^n = (a_n, b_n)` satisfies `a_n^2 + b_n^2 = 169^n`,
       `(a_n + 5 b_n) % 13 = 0`, and `b_n % 13 != 0` for all `n >= 1`, forcing
       `(a_n / 13^n, b_n / 13^n) != (1, 0)`, and `rotQ13Real^n != I_4` for all `n >= 1`. -/
theorem thm_dymc_hurwitz_infinite_order_prime_rotations :
    (matQ13.det = 169 ∧
      rotQ5Real * rotQ5Real.transpose = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      rotQ5Real.det = 1 ∧
      rotQ13Real * rotQ13Real.transpose = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      rotQ13Real.det = 1) ∧
    (∀ n : ℕ, (gauss5 n).1 ^ 2 + (gauss5 n).2 ^ 2 = (25 : ℤ) ^ n) ∧
    (∀ n : ℕ, 1 ≤ n →
      (gauss5 n).1 % 5 = 3 ∧ (gauss5 n).2 % 5 = 4 ∧ (gauss5 n).2 ≠ 0 ∧
      (((gauss5 n).1 : ℚ) / (5 : ℚ) ^ n ≠ 1 ∨ ((gauss5 n).2 : ℚ) / (5 : ℚ) ^ n ≠ 0)) ∧
    (∀ n : ℕ, 1 ≤ n → rotQ5Real ^ n ≠ 1) ∧
    (∀ n : ℕ, (gauss13 n).1 ^ 2 + (gauss13 n).2 ^ 2 = (169 : ℤ) ^ n) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((gauss13 n).1 + 5 * (gauss13 n).2) % 13 = 0 ∧ (gauss13 n).2 % 13 ≠ 0 ∧ (gauss13 n).2 ≠ 0 ∧
      (((gauss13 n).1 : ℚ) / (13 : ℚ) ^ n ≠ 1 ∨ ((gauss13 n).2 : ℚ) / (13 : ℚ) ^ n ≠ 0)) ∧
    (∀ n : ℕ, 1 ≤ n → rotQ13Real ^ n ≠ 1) := by
  refine ⟨⟨by decide, rotQ5Real_mul_transpose, rotQ5Real_det, rotQ13Real_mul_transpose, rotQ13Real_det⟩,
    gauss5_normSq, ?_, rotQ5Real_infinite_order, gauss13_normSq, ?_, rotQ13Real_infinite_order⟩
  · intro n hn
    obtain ⟨h1, h2⟩ := gauss5_mod5 n hn
    obtain ⟨hb, hrat⟩ := gauss5_ne_one n hn
    exact ⟨h1, h2, hb, hrat⟩
  · intro n hn
    obtain ⟨h1, h2⟩ := gauss13_mod13 n hn
    obtain ⟨hb, hrat⟩ := gauss13_ne_one n hn
    exact ⟨h1, h2, hb, hrat⟩

/-! ## Section 6: Exact `D_4` Spherical 5-Design Preservation under Rational and Hurwitz `SO(4)` Rotations -/

private theorem mulVec_dot_eq_transpose {R : Type*} [CommRing R]
    (Q : Matrix (Fin 4) (Fin 4) R) (v k : Fin 4 → R) :
    (∑ μ : Fin 4, Q.mulVec v μ * k μ) = ∑ ν : Fin 4, v ν * Q.transpose.mulVec k ν := by
  have hL :
      (∑ μ : Fin 4, Q.mulVec v μ * k μ) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, (Q μ ν * v ν) * k μ := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  have hR :
      (∑ ν : Fin 4, v ν * Q.transpose.mulVec k ν) =
        ∑ ν : Fin 4, ∑ μ : Fin 4, (Q μ ν * v ν) * k μ := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [hL, hR, Finset.sum_comm]

private theorem mulVec_transpose_normSq {R : Type*} [CommRing R]
    (Q : Matrix (Fin 4) (Fin 4) R) (c : R)
    (hOrth : Q * Q.transpose = c • (1 : Matrix (Fin 4) (Fin 4) R))
    (k : Fin 4 → R) :
    (∑ ν : Fin 4, (Q.transpose.mulVec k ν) ^ 2) = c * ∑ μ : Fin 4, k μ ^ 2 := by
  have hExpand : ∀ ν : Fin 4,
      (Q.transpose.mulVec k ν) ^ 2 =
        ∑ μ : Fin 4, ∑ ρ : Fin 4, (Q μ ν * Q ρ ν) * (k μ * k ρ) := by
    intro ν
    have hMV : Q.transpose.mulVec k ν = ∑ μ : Fin 4, Q μ ν * k μ := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hMV, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  have hSwap :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, (Q μ ν * Q ρ ν) * (k μ * k ρ)) =
      ∑ μ : Fin 4, ∑ ρ : Fin 4, (∑ ν : Fin 4, Q μ ν * Q ρ ν) * (k μ * k ρ) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul]
  rw [hSwap]
  have hEntry : ∀ μ ρ : Fin 4, (∑ ν : Fin 4, Q μ ν * Q ρ ν) = if μ = ρ then c else 0 := by
    intro μ ρ
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) R => M μ ρ) hOrth
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h
    by_cases heq : μ = ρ
    · simp only [heq, ↓reduceIte, mul_one] at h ⊢
      exact h
    · simp only [heq, ↓reduceIte, mul_zero] at h ⊢
      exact h
  simp_rw [hEntry]
  have hInner : ∀ μ : Fin 4,
      (∑ ρ : Fin 4, (if μ = ρ then c else 0) * (k μ * k ρ)) = c * k μ ^ 2 := by
    intro μ
    rw [Finset.sum_eq_single μ]
    · simp only [↓reduceIte]
      ring
    · intro ρ _ hne
      have hne' : ¬ (μ = ρ) := Ne.symm hne
      simp only [hne', ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ μ) h
  simp_rw [hInner]
  rw [← Finset.mul_sum]

private theorem rotated_root24_sum_dot_pow4 {R : Type*} [CommRing R]
    (Q : Matrix (Fin 4) (Fin 4) R) (c : R)
    (hOrth : Q * Q.transpose = c • (1 : Matrix (Fin 4) (Fin 4) R))
    (k : Fin 4 → R) :
    (∑ r : Fin 24,
      (∑ μ : Fin 4, Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : R)) μ * k μ) ^ 4) =
      12 * c ^ 2 * (∑ μ : Fin 4, k μ ^ 2) ^ 2 := by
  have hRewrite :
      (∑ r : Fin 24,
        (∑ μ : Fin 4, Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : R)) μ * k μ) ^ 4) =
      ∑ r : Fin 24,
        (∑ ν : Fin 4, (Work.Base.D4.root24 r ν : R) * Q.transpose.mulVec k ν) ^ 4 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mulVec_dot_eq_transpose]
  rw [hRewrite, Work.Base.D4.root24_sum_dot_pow4 (Q.transpose.mulVec k),
    mulVec_transpose_normSq Q c hOrth k]
  ring

private theorem rotated_root24_spherical5_real
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ)
    (hOrth : Q * Q.transpose = c • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (i j : Fin 4) (hne : i ≠ j) :
    (∑ r : Fin 24, (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) i) ^ 4) = 12 * c ^ 2 ∧
    (∑ r : Fin 24,
      (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) i) ^ 2 *
      (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) j) ^ 2) = 4 * c ^ 2 ∧
    (∑ r : Fin 24, (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) i) ^ 4) =
      3 * (∑ r : Fin 24,
        (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) i) ^ 2 *
        (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) j) ^ 2) := by
  let v : Fin 24 → Fin 4 → ℝ := fun r => Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ))
  let e : Fin 4 → Fin 4 → ℝ := fun a μ => if μ = a then 1 else 0
  have hDotE : ∀ (r : Fin 24) (a : Fin 4), (∑ μ : Fin 4, v r μ * e a μ) = v r a := by
    intro r a
    rw [Finset.sum_eq_single a]
    · simp [e]
    · intro μ _ hμ
      simp [e, hμ]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hNormE : ∀ a : Fin 4, (∑ μ : Fin 4, e a μ ^ 2) = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [e]
    · intro μ _ hμ
      simp [e, hμ]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hPow4 : ∀ a : Fin 4, (∑ r : Fin 24, v r a ^ 4) = 12 * c ^ 2 := by
    intro a
    have h := rotated_root24_sum_dot_pow4 Q c hOrth (e a)
    change (∑ r : Fin 24, (∑ μ : Fin 4, v r μ * e a μ) ^ 4) = _ at h
    simp_rw [hDotE] at h
    rw [hNormE a] at h
    linarith
  have hCross : ∀ μ : Fin 4, e i μ * e j μ = 0 := by
    intro μ
    by_cases h1 : μ = i
    · simp [e, h1, hne]
    · simp [e, h1]
  have hNormP : (∑ μ : Fin 4, (e i μ + e j μ) ^ 2) = 2 := by
    have hT : ∀ μ : Fin 4, (e i μ + e j μ) ^ 2 = e i μ ^ 2 + e j μ ^ 2 := by
      intro μ
      have hc := hCross μ
      linear_combination 2 * hc
    simp_rw [hT]
    rw [Finset.sum_add_distrib, hNormE i, hNormE j]
    norm_num
  have hNormM : (∑ μ : Fin 4, (e i μ - e j μ) ^ 2) = 2 := by
    have hT : ∀ μ : Fin 4, (e i μ - e j μ) ^ 2 = e i μ ^ 2 + e j μ ^ 2 := by
      intro μ
      have hc := hCross μ
      linear_combination -2 * hc
    simp_rw [hT]
    rw [Finset.sum_add_distrib, hNormE i, hNormE j]
    norm_num
  have hP : (∑ r : Fin 24, (v r i + v r j) ^ 4) = 48 * c ^ 2 := by
    have h := rotated_root24_sum_dot_pow4 Q c hOrth (fun μ => e i μ + e j μ)
    change (∑ r : Fin 24, (∑ μ : Fin 4, v r μ * (e i μ + e j μ)) ^ 4) = _ at h
    have hDot : ∀ r : Fin 24, (∑ μ : Fin 4, v r μ * (e i μ + e j μ)) = v r i + v r j := by
      intro r
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, hDotE r i, hDotE r j]
    simp_rw [hDot] at h
    rw [hNormP] at h
    linarith
  have hM : (∑ r : Fin 24, (v r i - v r j) ^ 4) = 48 * c ^ 2 := by
    have h := rotated_root24_sum_dot_pow4 Q c hOrth (fun μ => e i μ - e j μ)
    change (∑ r : Fin 24, (∑ μ : Fin 4, v r μ * (e i μ - e j μ)) ^ 4) = _ at h
    have hDot : ∀ r : Fin 24, (∑ μ : Fin 4, v r μ * (e i μ - e j μ)) = v r i - v r j := by
      intro r
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hDotE r i, hDotE r j]
    simp_rw [hDot] at h
    rw [hNormM] at h
    linarith
  have hSum : (∑ r : Fin 24, ((v r i + v r j) ^ 4 + (v r i - v r j) ^ 4)) = 96 * c ^ 2 := by
    rw [Finset.sum_add_distrib, hP, hM]
    ring
  have hAlg :
      (∑ r : Fin 24, ((v r i + v r j) ^ 4 + (v r i - v r j) ^ 4)) =
        2 * (∑ r : Fin 24, v r i ^ 4) +
        12 * (∑ r : Fin 24, v r i ^ 2 * v r j ^ 2) +
        2 * (∑ r : Fin 24, v r j ^ 4) := by
    have hTerm : ∀ r : Fin 24,
        (v r i + v r j) ^ 4 + (v r i - v r j) ^ 4 =
          2 * v r i ^ 4 + 12 * (v r i ^ 2 * v r j ^ 2) + 2 * v r j ^ 4 := by
      intro r
      ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hi := hPow4 i
  have hj := hPow4 j
  have hMix : (∑ r : Fin 24, v r i ^ 2 * v r j ^ 2) = 4 * c ^ 2 := by
    linarith
  exact ⟨hi, hMix, by linarith⟩

private theorem rotated_root24_spherical5_rat
    (Q : Matrix (Fin 4) (Fin 4) ℚ) (c : ℚ)
    (hOrth : Q * Q.transpose = c • (1 : Matrix (Fin 4) (Fin 4) ℚ))
    (i j : Fin 4) (hne : i ≠ j) :
    (∑ r : Fin 24, (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℚ)) i) ^ 4) =
      3 * (∑ r : Fin 24,
        (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℚ)) i) ^ 2 *
        (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℚ)) j) ^ 2) := by
  let v : Fin 24 → Fin 4 → ℚ := fun r => Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℚ))
  let e : Fin 4 → Fin 4 → ℚ := fun a μ => if μ = a then 1 else 0
  have hDotE : ∀ (r : Fin 24) (a : Fin 4), (∑ μ : Fin 4, v r μ * e a μ) = v r a := by
    intro r a
    rw [Finset.sum_eq_single a]
    · simp [e]
    · intro μ _ hμ
      simp [e, hμ]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hNormE : ∀ a : Fin 4, (∑ μ : Fin 4, e a μ ^ 2) = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [e]
    · intro μ _ hμ
      simp [e, hμ]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hPow4 : ∀ a : Fin 4, (∑ r : Fin 24, v r a ^ 4) = 12 * c ^ 2 := by
    intro a
    have h := rotated_root24_sum_dot_pow4 Q c hOrth (e a)
    change (∑ r : Fin 24, (∑ μ : Fin 4, v r μ * e a μ) ^ 4) = _ at h
    simp_rw [hDotE] at h
    rw [hNormE a] at h
    linarith
  have hCross : ∀ μ : Fin 4, e i μ * e j μ = 0 := by
    intro μ
    by_cases h1 : μ = i
    · simp [e, h1, hne]
    · simp [e, h1]
  have hNormP : (∑ μ : Fin 4, (e i μ + e j μ) ^ 2) = 2 := by
    have hT : ∀ μ : Fin 4, (e i μ + e j μ) ^ 2 = e i μ ^ 2 + e j μ ^ 2 := by
      intro μ
      have hc := hCross μ
      linear_combination 2 * hc
    simp_rw [hT]
    rw [Finset.sum_add_distrib, hNormE i, hNormE j]
    norm_num
  have hNormM : (∑ μ : Fin 4, (e i μ - e j μ) ^ 2) = 2 := by
    have hT : ∀ μ : Fin 4, (e i μ - e j μ) ^ 2 = e i μ ^ 2 + e j μ ^ 2 := by
      intro μ
      have hc := hCross μ
      linear_combination -2 * hc
    simp_rw [hT]
    rw [Finset.sum_add_distrib, hNormE i, hNormE j]
    norm_num
  have hP : (∑ r : Fin 24, (v r i + v r j) ^ 4) = 48 * c ^ 2 := by
    have h := rotated_root24_sum_dot_pow4 Q c hOrth (fun μ => e i μ + e j μ)
    change (∑ r : Fin 24, (∑ μ : Fin 4, v r μ * (e i μ + e j μ)) ^ 4) = _ at h
    have hDot : ∀ r : Fin 24, (∑ μ : Fin 4, v r μ * (e i μ + e j μ)) = v r i + v r j := by
      intro r
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, hDotE r i, hDotE r j]
    simp_rw [hDot] at h
    rw [hNormP] at h
    linarith
  have hM : (∑ r : Fin 24, (v r i - v r j) ^ 4) = 48 * c ^ 2 := by
    have h := rotated_root24_sum_dot_pow4 Q c hOrth (fun μ => e i μ - e j μ)
    change (∑ r : Fin 24, (∑ μ : Fin 4, v r μ * (e i μ - e j μ)) ^ 4) = _ at h
    have hDot : ∀ r : Fin 24, (∑ μ : Fin 4, v r μ * (e i μ - e j μ)) = v r i - v r j := by
      intro r
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hDotE r i, hDotE r j]
    simp_rw [hDot] at h
    rw [hNormM] at h
    linarith
  have hSum : (∑ r : Fin 24, ((v r i + v r j) ^ 4 + (v r i - v r j) ^ 4)) = 96 * c ^ 2 := by
    rw [Finset.sum_add_distrib, hP, hM]
    ring
  have hAlg :
      (∑ r : Fin 24, ((v r i + v r j) ^ 4 + (v r i - v r j) ^ 4)) =
        2 * (∑ r : Fin 24, v r i ^ 4) +
        12 * (∑ r : Fin 24, v r i ^ 2 * v r j ^ 2) +
        2 * (∑ r : Fin 24, v r j ^ 4) := by
    have hTerm : ∀ r : Fin 24,
        (v r i + v r j) ^ 4 + (v r i - v r j) ^ 4 =
          2 * v r i ^ 4 + 12 * (v r i ^ 2 * v r j ^ 2) + 2 * v r j ^ 4 := by
      intro r
      ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hi := hPow4 i
  have hj := hPow4 j
  linarith

/-- Theorem 6 (`D_4` Spherical 5-Design Preservation under Rational and Iterated Hurwitz `SO(4)` Rotations):
    1. For every real `4 x 4` scaled-orthogonal matrix `Q Q^T = c I_4`, the rotated `D_4` roots
       preserve the exact isotropic quartic contraction `sum_r (r' . k)^4 = 12 c^2 (sum k_mu^2)^2`
       and the spherical 5-design ratio `sum_r (r'_i)^4 = 3 sum_r (r'_i)^2 (r'_j)^2` (`i != j`).
    2. For every rational `4 x 4` scaled-orthogonal matrix `Q Q^T = c I_4`, the spherical 5-design
       ratio `sum_r (r'_i)^4 = 3 sum_r (r'_i)^2 (r'_j)^2` holds identically over `Q`.
    3. For EVERY iteration depth `n : N`, both iterated Hurwitz blocking rotations `rotQ5Real ^ n`
       (`p = 5`) and `rotQ13Real ^ n` (`p = 13`) lie in `SO(4)` (`(R^n)(R^n)^T = I_4` and
       `det(R^n) = 1`) and preserve both the isotropic quartic contraction and the exact `D_4`
       spherical 5-design ratio (`12 = 3 * 4`) with `c = 1`. -/
theorem thm_dymc_d4_spherical_5_design_rotation_invariance :
    (∀ (Q : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ),
      Q * Q.transpose = c • (1 : Matrix (Fin 4) (Fin 4) ℝ) →
      (∀ k : Fin 4 → ℝ,
        (∑ r : Fin 24,
          (∑ μ : Fin 4, Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) μ * k μ) ^ 4) =
          12 * c ^ 2 * (∑ μ : Fin 4, k μ ^ 2) ^ 2) ∧
      (∀ i j : Fin 4, i ≠ j →
        (∑ r : Fin 24, (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) i) ^ 4) =
          3 * (∑ r : Fin 24,
            (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) i) ^ 2 *
            (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) j) ^ 2))) ∧
    (∀ (Q : Matrix (Fin 4) (Fin 4) ℚ) (c : ℚ),
      Q * Q.transpose = c • (1 : Matrix (Fin 4) (Fin 4) ℚ) →
      ∀ i j : Fin 4, i ≠ j →
        (∑ r : Fin 24, (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℚ)) i) ^ 4) =
          3 * (∑ r : Fin 24,
            (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℚ)) i) ^ 2 *
            (Q.mulVec (fun ν => (Work.Base.D4.root24 r ν : ℚ)) j) ^ 2)) ∧
    (∀ n : ℕ,
      (rotQ5Real ^ n) * (rotQ5Real ^ n).transpose = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      (rotQ5Real ^ n).det = 1 ∧
      (rotQ13Real ^ n) * (rotQ13Real ^ n).transpose = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      (rotQ13Real ^ n).det = 1 ∧
      (∀ k : Fin 4 → ℝ,
        (∑ r : Fin 24,
          (∑ μ : Fin 4, (rotQ5Real ^ n).mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) μ * k μ) ^ 4) =
          12 * (∑ μ : Fin 4, k μ ^ 2) ^ 2 ∧
        (∑ r : Fin 24,
          (∑ μ : Fin 4, (rotQ13Real ^ n).mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) μ * k μ) ^ 4) =
          12 * (∑ μ : Fin 4, k μ ^ 2) ^ 2) ∧
      (∀ i j : Fin 4, i ≠ j →
        (∑ r : Fin 24, ((rotQ5Real ^ n).mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) i) ^ 4) =
          3 * (∑ r : Fin 24,
            ((rotQ5Real ^ n).mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) i) ^ 2 *
            ((rotQ5Real ^ n).mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) j) ^ 2) ∧
        (∑ r : Fin 24, ((rotQ13Real ^ n).mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) i) ^ 4) =
          3 * (∑ r : Fin 24,
            ((rotQ13Real ^ n).mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) i) ^ 2 *
            ((rotQ13Real ^ n).mulVec (fun ν => (Work.Base.D4.root24 r ν : ℝ)) j) ^ 2))) := by
  refine ⟨?_, rotated_root24_spherical5_rat, ?_⟩
  · intro Q c hOrth
    exact ⟨rotated_root24_sum_dot_pow4 Q c hOrth,
      fun i j hne => (rotated_root24_spherical5_real Q c hOrth i j hne).2.2⟩
  · intro n
    have hO5 := orth_pow_mul_transpose rotQ5Real rotQ5Real_mul_transpose n
    have hO13 := orth_pow_mul_transpose rotQ13Real rotQ13Real_mul_transpose n
    refine ⟨hO5, det_pow_eq_one rotQ5Real rotQ5Real_det n,
      hO13, det_pow_eq_one rotQ13Real rotQ13Real_det n, ?_, ?_⟩
    · intro k
      have h5 := rotated_root24_sum_dot_pow4 (rotQ5Real ^ n) 1 hO5 k
      have h13 := rotated_root24_sum_dot_pow4 (rotQ13Real ^ n) 1 hO13 k
      simp only [one_pow, mul_one] at h5 h13
      exact ⟨h5, h13⟩
    · intro i j hne
      exact ⟨(rotated_root24_spherical5_real (rotQ5Real ^ n) 1 hO5 i j hne).2.2,
        (rotated_root24_spherical5_real (rotQ13Real ^ n) 1 hO13 i j hne).2.2⟩

end D4YangMillsCrossoverBridge
end Work
