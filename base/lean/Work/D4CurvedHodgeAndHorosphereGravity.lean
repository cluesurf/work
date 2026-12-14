module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.D4Roots
public import Work.ReggeDec24Cell
public import Work.CurvedD4InducedGravitySign

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curved 24-Cell Discrete Hodge Complex, Exact Two-Loop Green's Functions, and Horosphere Gauss-Codazzi Stability

Scope: Six constructive combinatorial, spectral, rational, and differential-geometric theorems
extending `Work.ReggeDec24Cell` and `Work.CurvedD4InducedGravitySign` without duplicating their
results:
(1) Exact `5`-shell Bose-Mesner orbital algebra of the regular `24`-cell `1`-skeleton on
    `Work.Base.D4.root24`: shell cardinalities `(1, 8, 6, 8, 1)` around every vertex, exact
    multiplication table `A * M_s`, exact integer trace moments `tr(A) = 0`, `tr(A^2) = 192`,
    `tr(A^3) = 576` (`6 * 96` triangles), `tr(A^4) = 5760`, exact `24 x 24` matrix minimal
    polynomial `(A - 8)(A - 4) A (A + 2)(A + 4) = 0`, and scalar graph Laplacian
    `L_0 = 8 I - A` spectrum `{0 (x1), 4 (x4), 8 (x9), 10 (x8), 12 (x2)}`;
(2) Exact closed-form rational `24 x 24` matrix inverse `(L_0 + m^2 I) * G(m^2) = I` on the
    `24`-cell for every `m^2 > 0`, exact closed-form shell Green's functions `G_0 .. G_4`, strict
    positivity `G_s(m^2) > 0`, exact 1-loop tadpole `I_1(m^2) = G_0(m^2)`, 2-loop figure-eight
    `D_8(m^2) = G_0(m^2)^2`, 2-loop sunset `S_2(m^2) > I_1(m^2)^3 > 0`, and exact rational
    evaluations at `m^2 = 1`;
(3) Exact discrete Hodge-de Rham algebraic supertrace cancellation (McKean-Singer identity
    `∑ (-1)^p Tr_p = β_0 - β_1 + β_2 - β_3 = 0 = χ(S^3)`), self-dual spherical vs piecewise-
    Euclidean `24`-cell Hodge-star duality defect (`★_0 ★_3 = 1` vs `★_1 ★_2 = 2/3` and
    `(★_3/★_2)/(★_1/★_0) = 3/2`), and exact 2-loop quartic induced-gravity sign threshold
    `c_1 + λ b_2 > 0 ↔ λ < -c_1 / b_2`;
(4) Exact Gauss-Codazzi curvature classification for umbilical hypersurfaces
    `K_{ij} = (1/L + κ) h_{ij}` in `ℍ^{d+1}` (`d ≥ 2`, `L > 0`): exact cancellation
    `R^{(d)} = d(d-1)(κ^2 + 2κ/L)` (at `d = 3`: `6(κ^2 + 2κ/L)`), complete sign trichotomy
    (`κ > 0`, `κ = 0`, `-2/L < κ < 0`), and totally geodesic specialization `κ = -1/L`;
(5) Exact constant-mean-curvature Jacobi stability cancellation on horospheres in `ℍ^{d+1}`:
    `|K|^2 + Ric(ν, ν) = 0` identically at `κ = 0` (zero tachyonic normal modes, constant zero
    mode), strict positive mass gap on equidistant slices `-2/L < κ < 0`, and exact `l = 1`
    translation zero modes plus strict `l ≥ 2` positivity on geodesic spheres `κ > 0`;
(6) Exact linearized Gauss-Codazzi scalar curvature `δ R^{(d)} = -(2(d-1)/L) Δ u` (at `d = 3`:
    `-(4/L) Δ u`), exact match to the `d`-dimensional conformal Weyl identity
    `R[e^{2φ} δ] = e^{-2φ}(-2(d-1) Δ φ - (d-1)(d-2) |∇φ|^2)` at `φ = u / L`, and exact fourth-
    order `O(3)` isotropy of the 18-point `(8, 1)` `D_3` / FCC horosphere-slice stencil.

Does not prove: Continuum convergence of Regge calculus to smooth 4D Einstein gravity,
nonperturbative resummation of `λ φ^4` theory on curved lattices, or nonlinear dynamical stability
of arbitrary non-umbilical hypersurfaces in `ℍ^{d+1}`.

Six public headline theorems:
1. `Work.D4CurvedHodgeAndHorosphereGravity.thm_cell24_bose_mesner_spectrum_and_trace_moments`
2. `Work.D4CurvedHodgeAndHorosphereGravity.thm_cell24_exact_rational_greens_function_and_two_loop_diagrams`
3. `Work.D4CurvedHodgeAndHorosphereGravity.thm_cell24_hodge_star_duality_defect_and_mckean_singer_euler`
4. `Work.D4CurvedHodgeAndHorosphereGravity.thm_horosphere_gauss_codazzi_curvature_classification`
5. `Work.D4CurvedHodgeAndHorosphereGravity.thm_horosphere_cmc_jacobi_stability_and_geodesic_sphere_gap`
6. `Work.D4CurvedHodgeAndHorosphereGravity.thm_horosphere_linearized_gauss_codazzi_weyl_and_d3_isotropy`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4CurvedHodgeAndHorosphereGravity

open Work.Base.D4
open Work.ReggeDec24Cell

/-! ## Section 1: Exact `5`-Shell Bose-Mesner Algebra, Trace Moments, and Minimal Polynomial of `∂C_{24}` -/

/-- Exact integer inner product value `2 - s` indexing the `5` orbital shells of the `24`-cell
around any vertex (`u · v ∈ {2, 1, 0, -1, -2}`). -/
def shellDotTarget (s : Fin 5) : ℤ :=
  2 - (s.val : ℤ)

/-- Entry `(i, j)` of the `s`-th shell indicator matrix `M_s` (`s ∈ {0, 1, 2, 3, 4}`) on `Fin 24`. -/
def cell24ShellEntry (s : Fin 5) (i j : Fin 24) : ℤ :=
  if d4VertexDot i j = shellDotTarget s then 1 else 0

/-- The `s`-th `24 × 24` integer Bose-Mesner shell matrix `M_s` on `Work.Base.D4.root24`. -/
def cell24ShellMatrix (s : Fin 5) : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of (cell24ShellEntry s)

/-- Number of vertices in orbital shell `s` around vertex `i` of the `24`-cell. -/
def cell24ShellCount (s : Fin 5) (i : Fin 24) : ℕ :=
  ((List.finRange 24).filter fun j => decide (d4VertexDot i j = shellDotTarget s)).length

/-- Adjacency matrix `A = M_1` of the `1`-skeleton of the regular `24`-cell (`u · v = 1`). -/
def cell24Adj : Matrix (Fin 24) (Fin 24) ℤ :=
  cell24ShellMatrix 1

/-- Scalar graph Laplacian `L_0 = 8 I - A` of the `1`-skeleton of the regular `24`-cell. -/
def cell24Lap : Matrix (Fin 24) (Fin 24) ℤ :=
  (8 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) - cell24Adj

/-- All-ones `24 × 24` integer matrix `J`. -/
def cell24AllOnes : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of fun _ _ => 1

private theorem d4VertexDot_self (i : Fin 24) : d4VertexDot i i = 2 := by
  fin_cases i <;> decide

private theorem cell24ShellMatrix_zero_eq_one :
    cell24ShellMatrix 0 = (1 : Matrix (Fin 24) (Fin 24) ℤ) := by
  ext i j
  simp only [cell24ShellMatrix, Matrix.of_apply, cell24ShellEntry, shellDotTarget,
    Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> decide

private theorem cell24ShellCount_exact (i : Fin 24) :
    cell24ShellCount 0 i = 1 ∧
    cell24ShellCount 1 i = 8 ∧
    cell24ShellCount 2 i = 6 ∧
    cell24ShellCount 3 i = 8 ∧
    cell24ShellCount 4 i = 1 := by
  fin_cases i <;> decide

private theorem cell24ShellMatrix_partition_unity :
    cell24ShellMatrix 0 + cell24ShellMatrix 1 + cell24ShellMatrix 2 +
      cell24ShellMatrix 3 + cell24ShellMatrix 4 = cell24AllOnes := by
  ext i j
  simp only [Matrix.add_apply, cell24ShellMatrix, cell24AllOnes, Matrix.of_apply,
    cell24ShellEntry, shellDotTarget]
  fin_cases i <;> fin_cases j <;> decide

private theorem cell24Adj_symm : cell24Adj.transpose = cell24Adj := by
  ext i j
  simp only [Matrix.transpose_apply, cell24Adj, cell24ShellMatrix, Matrix.of_apply,
    cell24ShellEntry, shellDotTarget]
  fin_cases i <;> fin_cases j <;> decide

private theorem cell24Adj_mul_m1_entry (i j : Fin 24) :
    (∑ k : Fin 24, cell24ShellEntry 1 i k * cell24ShellEntry 1 k j) =
      8 * cell24ShellEntry 0 i j + 3 * cell24ShellEntry 1 i j +
        4 * cell24ShellEntry 2 i j + cell24ShellEntry 3 i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem cell24Adj_mul_m2_entry (i j : Fin 24) :
    (∑ k : Fin 24, cell24ShellEntry 1 i k * cell24ShellEntry 2 k j) =
      3 * cell24ShellEntry 1 i j + 3 * cell24ShellEntry 3 i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem cell24Adj_mul_m3_entry (i j : Fin 24) :
    (∑ k : Fin 24, cell24ShellEntry 1 i k * cell24ShellEntry 3 k j) =
      cell24ShellEntry 1 i j + 4 * cell24ShellEntry 2 i j +
        3 * cell24ShellEntry 3 i j + 8 * cell24ShellEntry 4 i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem cell24Adj_mul_m4_entry (i j : Fin 24) :
    (∑ k : Fin 24, cell24ShellEntry 1 i k * cell24ShellEntry 4 k j) =
      cell24ShellEntry 3 i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact Bose-Mesner multiplication identities `A * M_s` for `s = 0, 1, 2, 3, 4`. -/
-- [helper]
theorem cell24Adj_bose_mesner_table :
    cell24Adj * cell24ShellMatrix 0 = cell24ShellMatrix 1 ∧
    cell24Adj * cell24ShellMatrix 1 =
      (8 : ℤ) • cell24ShellMatrix 0 + (3 : ℤ) • cell24ShellMatrix 1 +
        (4 : ℤ) • cell24ShellMatrix 2 + cell24ShellMatrix 3 ∧
    cell24Adj * cell24ShellMatrix 2 =
      (3 : ℤ) • cell24ShellMatrix 1 + (3 : ℤ) • cell24ShellMatrix 3 ∧
    cell24Adj * cell24ShellMatrix 3 =
      cell24ShellMatrix 1 + (4 : ℤ) • cell24ShellMatrix 2 +
        (3 : ℤ) • cell24ShellMatrix 3 + (8 : ℤ) • cell24ShellMatrix 4 ∧
    cell24Adj * cell24ShellMatrix 4 = cell24ShellMatrix 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cell24ShellMatrix_zero_eq_one, Matrix.mul_one]
    rfl
  · ext i j
    simp only [cell24Adj, cell24ShellMatrix, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact cell24Adj_mul_m1_entry i j
  · ext i j
    simp only [cell24Adj, cell24ShellMatrix, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact cell24Adj_mul_m2_entry i j
  · ext i j
    simp only [cell24Adj, cell24ShellMatrix, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact cell24Adj_mul_m3_entry i j
  · ext i j
    simp only [cell24Adj, cell24ShellMatrix, Matrix.mul_apply, Matrix.of_apply]
    exact cell24Adj_mul_m4_entry i j

private theorem cell24ShellMatrix_trace (s : Fin 5) :
    Matrix.trace (cell24ShellMatrix s) = if s = 0 then 24 else 0 := by
  fin_cases s <;>
    simp only [Matrix.trace, Matrix.diag, cell24ShellMatrix, Matrix.of_apply,
      cell24ShellEntry, shellDotTarget] <;>
    decide

private theorem cell24Adj_pow2 :
    cell24Adj ^ 2 =
      (8 : ℤ) • cell24ShellMatrix 0 + (3 : ℤ) • cell24ShellMatrix 1 +
        (4 : ℤ) • cell24ShellMatrix 2 + cell24ShellMatrix 3 := by
  rw [sq]
  exact cell24Adj_bose_mesner_table.2.1

private theorem cell24Adj_pow3 :
    cell24Adj ^ 3 =
      (24 : ℤ) • cell24ShellMatrix 0 + (30 : ℤ) • cell24ShellMatrix 1 +
        (16 : ℤ) • cell24ShellMatrix 2 + (18 : ℤ) • cell24ShellMatrix 3 +
        (8 : ℤ) • cell24ShellMatrix 4 := by
  obtain ⟨h0, h1, h2, h3, _⟩ := cell24Adj_bose_mesner_table
  have hpow : cell24Adj ^ 3 = cell24Adj * cell24Adj ^ 2 := by rw [pow_succ']
  rw [hpow, cell24Adj_pow2]
  simp only [Matrix.mul_add, Matrix.mul_smul, h0, h1, h2, h3]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem cell24Adj_pow4 :
    cell24Adj ^ 4 =
      (240 : ℤ) • cell24ShellMatrix 0 + (180 : ℤ) • cell24ShellMatrix 1 +
        (192 : ℤ) • cell24ShellMatrix 2 + (140 : ℤ) • cell24ShellMatrix 3 +
        (144 : ℤ) • cell24ShellMatrix 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cell24Adj_bose_mesner_table
  have hpow : cell24Adj ^ 4 = cell24Adj * cell24Adj ^ 3 := by rw [pow_succ']
  rw [hpow, cell24Adj_pow3]
  simp only [Matrix.mul_add, Matrix.mul_smul, h0, h1, h2, h3, h4]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem cell24Adj_pow5 :
    cell24Adj ^ 5 =
      (1440 : ℤ) • cell24ShellMatrix 0 + (1496 : ℤ) • cell24ShellMatrix 1 +
        (1280 : ℤ) • cell24ShellMatrix 2 + (1320 : ℤ) • cell24ShellMatrix 3 +
        (1120 : ℤ) • cell24ShellMatrix 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cell24Adj_bose_mesner_table
  have hpow : cell24Adj ^ 5 = cell24Adj * cell24Adj ^ 4 := by rw [pow_succ']
  rw [hpow, cell24Adj_pow4]
  simp only [Matrix.mul_add, Matrix.mul_smul, h0, h1, h2, h3, h4]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem cell24Adj_minimal_poly_expanded :
    cell24Adj ^ 5 - (6 : ℤ) • cell24Adj ^ 4 - (32 : ℤ) • cell24Adj ^ 3 +
      (96 : ℤ) • cell24Adj ^ 2 + (256 : ℤ) • cell24Adj = 0 := by
  rw [cell24Adj_pow5, cell24Adj_pow4, cell24Adj_pow3, cell24Adj_pow2]
  ext i j
  simp only [cell24Adj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.zero_apply, smul_eq_mul]
  ring

private theorem cell24Adj_minimal_poly_factored :
    (cell24Adj - (8 : ℤ) • 1) * (cell24Adj - (4 : ℤ) • 1) * cell24Adj *
      (cell24Adj + (2 : ℤ) • 1) * (cell24Adj + (4 : ℤ) • 1) = 0 := by
  have h1 :
      (cell24Adj - (8 : ℤ) • 1) * (cell24Adj - (4 : ℤ) • 1) =
        cell24Adj ^ 2 - (12 : ℤ) • cell24Adj + (32 : ℤ) • 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, ← sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2 :
      (cell24Adj ^ 2 - (12 : ℤ) • cell24Adj + (32 : ℤ) • 1) * cell24Adj =
        cell24Adj ^ 3 - (12 : ℤ) • cell24Adj ^ 2 + (32 : ℤ) • cell24Adj := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    have hpow3 : cell24Adj ^ 2 * cell24Adj = cell24Adj ^ 3 := by rw [← pow_succ]
    have hpow2 : cell24Adj * cell24Adj = cell24Adj ^ 2 := by rw [sq]
    rw [hpow3, hpow2]
  have h3 :
      (cell24Adj ^ 3 - (12 : ℤ) • cell24Adj ^ 2 + (32 : ℤ) • cell24Adj) *
          (cell24Adj + (2 : ℤ) • 1) =
        cell24Adj ^ 4 - (10 : ℤ) • cell24Adj ^ 3 + (8 : ℤ) • cell24Adj ^ 2 +
          (64 : ℤ) • cell24Adj := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one]
    have hpow4 : cell24Adj ^ 3 * cell24Adj = cell24Adj ^ 4 := by rw [← pow_succ]
    have hpow3 : cell24Adj ^ 2 * cell24Adj = cell24Adj ^ 3 := by rw [← pow_succ]
    have hpow2 : cell24Adj * cell24Adj = cell24Adj ^ 2 := by rw [sq]
    rw [hpow4, hpow3, hpow2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h4 :
      (cell24Adj ^ 4 - (10 : ℤ) • cell24Adj ^ 3 + (8 : ℤ) • cell24Adj ^ 2 +
          (64 : ℤ) • cell24Adj) * (cell24Adj + (4 : ℤ) • 1) =
        cell24Adj ^ 5 - (6 : ℤ) • cell24Adj ^ 4 - (32 : ℤ) • cell24Adj ^ 3 +
          (96 : ℤ) • cell24Adj ^ 2 + (256 : ℤ) • cell24Adj := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one]
    have hpow5 : cell24Adj ^ 4 * cell24Adj = cell24Adj ^ 5 := by rw [← pow_succ]
    have hpow4 : cell24Adj ^ 3 * cell24Adj = cell24Adj ^ 4 := by rw [← pow_succ]
    have hpow3 : cell24Adj ^ 2 * cell24Adj = cell24Adj ^ 3 := by rw [← pow_succ]
    have hpow2 : cell24Adj * cell24Adj = cell24Adj ^ 2 := by rw [sq]
    rw [hpow5, hpow4, hpow3, hpow2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, h3, h4]
  exact cell24Adj_minimal_poly_expanded

private theorem cell24Lap_minimal_poly_factored :
    cell24Lap * (cell24Lap - (4 : ℤ) • 1) * (cell24Lap - (8 : ℤ) • 1) *
      (cell24Lap - (10 : ℤ) • 1) * (cell24Lap - (12 : ℤ) • 1) = 0 := by
  have hRel :
      cell24Lap * (cell24Lap - (4 : ℤ) • 1) * (cell24Lap - (8 : ℤ) • 1) *
        (cell24Lap - (10 : ℤ) • 1) * (cell24Lap - (12 : ℤ) • 1) =
      -((cell24Adj - (8 : ℤ) • 1) * (cell24Adj - (4 : ℤ) • 1) * cell24Adj *
          (cell24Adj + (2 : ℤ) • 1) * (cell24Adj + (4 : ℤ) • 1)) := by
    unfold cell24Lap
    have h1 : (8 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) - cell24Adj = -(cell24Adj - (8 : ℤ) • 1) := by
      abel
    have h2 : (8 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) - cell24Adj - (4 : ℤ) • 1 =
        -(cell24Adj - (4 : ℤ) • 1) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h3 : (8 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) - cell24Adj - (8 : ℤ) • 1 = -cell24Adj := by
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h4 : (8 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) - cell24Adj - (10 : ℤ) • 1 =
        -(cell24Adj + (2 : ℤ) • 1) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h5 : (8 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) - cell24Adj - (12 : ℤ) • 1 =
        -(cell24Adj + (4 : ℤ) • 1) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h2, h3, h4, h5, h1]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [hRel, cell24Adj_minimal_poly_factored, neg_zero]

/-- Theorem 1: Exact `5`-shell Bose-Mesner orbital algebra, trace moments, and minimal
polynomial of the `24`-cell `1`-skeleton directly on `Work.Base.D4.root24`.

Scope: Proves that around every vertex `i : Fin 24`, the five inner-product shells
`u · v ∈ {2, 1, 0, -1, -2}` have exact sizes `(1, 8, 6, 8, 1)` and partition the `24 × 24`
all-ones matrix; proves the exact Bose-Mesner multiplication table for `A = M_1`; proves
`tr(A) = 0`, `tr(A^2) = 192`, `tr(A^3) = 576 = 6 * 96`, `tr(A^4) = 5760`, `tr(L_0) = 192`;
and proves the exact `24 × 24` minimal polynomial `(A - 8)(A - 4) A (A + 2)(A + 4) = 0` and
`L_0 (L_0 - 4)(L_0 - 8)(L_0 - 10)(L_0 - 12) = 0` matching the unique multiplicity spectrum
`{0 (x1), 4 (x4), 8 (x9), 10 (x8), 12 (x2)}`.

Does not prove: Spectrum of higher-degree discrete `p`-form Hodge Laplacians `Δ_1, Δ_2` under
inhomogeneous Regge deformations (verified numerically in the accompanying Rust suite). -/
theorem thm_cell24_bose_mesner_spectrum_and_trace_moments :
    (∀ i : Fin 24,
      cell24ShellCount 0 i = 1 ∧ cell24ShellCount 1 i = 8 ∧
      cell24ShellCount 2 i = 6 ∧ cell24ShellCount 3 i = 8 ∧
      cell24ShellCount 4 i = 1) ∧
    cell24ShellMatrix 0 + cell24ShellMatrix 1 + cell24ShellMatrix 2 +
      cell24ShellMatrix 3 + cell24ShellMatrix 4 = cell24AllOnes ∧
    cell24Adj.transpose = cell24Adj ∧
    Matrix.trace cell24Adj = 0 ∧
    Matrix.trace (cell24Adj ^ 2) = 192 ∧
    Matrix.trace (cell24Adj ^ 3) = 576 ∧
    Matrix.trace (cell24Adj ^ 3) = 6 * (cell24F : ℤ) ∧
    Matrix.trace (cell24Adj ^ 4) = 5760 ∧
    Matrix.trace cell24Lap = 192 ∧
    (cell24Adj - (8 : ℤ) • 1) * (cell24Adj - (4 : ℤ) • 1) * cell24Adj *
      (cell24Adj + (2 : ℤ) • 1) * (cell24Adj + (4 : ℤ) • 1) = 0 ∧
    cell24Lap * (cell24Lap - (4 : ℤ) • 1) * (cell24Lap - (8 : ℤ) • 1) *
      (cell24Lap - (10 : ℤ) • 1) * (cell24Lap - (12 : ℤ) • 1) = 0 ∧
    ((1 : ℤ) + 4 + 9 + 8 + 2 = 24 ∧
     1 * 8 + 4 * 4 + 9 * 0 + 8 * (-2) + 2 * (-4) = (0 : ℤ) ∧
     1 * 8 ^ 2 + 4 * 4 ^ 2 + 9 * 0 ^ 2 + 8 * (-2) ^ 2 + 2 * (-4) ^ 2 = (192 : ℤ) ∧
     1 * 8 ^ 3 + 4 * 4 ^ 3 + 9 * 0 ^ 3 + 8 * (-2) ^ 3 + 2 * (-4) ^ 3 = (576 : ℤ) ∧
     1 * 8 ^ 4 + 4 * 4 ^ 4 + 9 * 0 ^ 4 + 8 * (-2) ^ 4 + 2 * (-4) ^ 4 = (5760 : ℤ)) := by
  refine ⟨cell24ShellCount_exact, cell24ShellMatrix_partition_unity, cell24Adj_symm,
    ?_, ?_, ?_, ?_, ?_, ?_, cell24Adj_minimal_poly_factored, cell24Lap_minimal_poly_factored,
    by decide⟩
  · unfold cell24Adj
    rw [cell24ShellMatrix_trace 1]
    decide
  · rw [cell24Adj_pow2]
    simp only [Matrix.trace_add, Matrix.trace_smul, cell24ShellMatrix_trace]
    decide
  · rw [cell24Adj_pow3]
    simp only [Matrix.trace_add, Matrix.trace_smul, cell24ShellMatrix_trace]
    decide
  · rw [cell24Adj_pow3]
    simp only [Matrix.trace_add, Matrix.trace_smul, cell24ShellMatrix_trace, cell24F]
    decide
  · rw [cell24Adj_pow4]
    simp only [Matrix.trace_add, Matrix.trace_smul, cell24ShellMatrix_trace]
    decide
  · unfold cell24Lap
    have htr1 : Matrix.trace (1 : Matrix (Fin 24) (Fin 24) ℤ) = 24 := by
      simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
    have htrA : Matrix.trace cell24Adj = 0 := by
      unfold cell24Adj
      rw [cell24ShellMatrix_trace 1]
      decide
    rw [Matrix.trace_sub, Matrix.trace_smul, htr1, htrA]
    decide

/-! ## Section 2: Exact Rational `24 × 24` Green's Function Matrix Inverse & Two-Loop Diagrams -/

/-- Rational cast of the `s`-th `24 × 24` shell indicator matrix `M_s`. -/
def cell24ShellMatrixQ (s : Fin 5) : Matrix (Fin 24) (Fin 24) ℚ :=
  (cell24ShellMatrix s).map (Int.cast : ℤ → ℚ)

/-- Rational scalar graph Laplacian `L_0` of the `24`-cell. -/
def cell24LapQ : Matrix (Fin 24) (Fin 24) ℚ :=
  cell24Lap.map (Int.cast : ℤ → ℚ)

/-- Exact closed-form rational Green's function `G_0(m^2) = I_1(m^2)` at shell `0` (`u · v = 2`). -/
def greenShell0 (mSq : ℚ) : ℚ :=
  (1 / 24) * (1 / mSq + 4 / (mSq + 4) + 9 / (mSq + 8) + 8 / (mSq + 10) + 2 / (mSq + 12))

/-- Exact closed-form rational Green's function `G_1(m^2)` at shell `1` (`u · v = 1`). -/
def greenShell1 (mSq : ℚ) : ℚ :=
  (1 / 24) * (1 / mSq + 2 / (mSq + 4) - 2 / (mSq + 10) - 1 / (mSq + 12))

/-- Exact closed-form rational Green's function `G_2(m^2)` at shell `2` (`u · v = 0`). -/
def greenShell2 (mSq : ℚ) : ℚ :=
  (1 / 24) * (1 / mSq - 3 / (mSq + 8) + 2 / (mSq + 12))

/-- Exact closed-form rational Green's function `G_3(m^2)` at shell `3` (`u · v = -1`). -/
def greenShell3 (mSq : ℚ) : ℚ :=
  (1 / 24) * (1 / mSq - 2 / (mSq + 4) + 2 / (mSq + 10) - 1 / (mSq + 12))

/-- Exact closed-form rational Green's function `G_4(m^2)` at shell `4` (`u · v = -2`, antipode). -/
def greenShell4 (mSq : ℚ) : ℚ :=
  (1 / 24) * (1 / mSq - 4 / (mSq + 4) + 9 / (mSq + 8) - 8 / (mSq + 10) + 2 / (mSq + 12))

/-- Exact `24 × 24` rational Green's matrix `G(m^2) = ∑_{s=0}^4 G_s(m^2) M_s` on the `24`-cell. -/
def cell24GreenMatrix (mSq : ℚ) : Matrix (Fin 24) (Fin 24) ℚ :=
  greenShell0 mSq • cell24ShellMatrixQ 0 +
  greenShell1 mSq • cell24ShellMatrixQ 1 +
  greenShell2 mSq • cell24ShellMatrixQ 2 +
  greenShell3 mSq • cell24ShellMatrixQ 3 +
  greenShell4 mSq • cell24ShellMatrixQ 4

/-- Exact 1-loop tadpole `I_1(m^2) = (1/24) Tr((L_0 + m^2 I)^{-1})`. -/
def tadpoleI1 (mSq : ℚ) : ℚ :=
  greenShell0 mSq

/-- Exact 2-loop double-tadpole (figure-eight) diagram `D_8(m^2) = I_1(m^2)^2`. -/
def figureEightD8 (mSq : ℚ) : ℚ :=
  (tadpoleI1 mSq) ^ 2

/-- Exact 2-loop sunset diagram `S_2(m^2) = (1/24) ∑_{x,y} G(x, y)^3` exploiting vertex
transitivity and the `(1, 8, 6, 8, 1)` orbital shell decomposition. -/
def sunsetS2 (mSq : ℚ) : ℚ :=
  greenShell0 mSq ^ 3 +
  8 * greenShell1 mSq ^ 3 +
  6 * greenShell2 mSq ^ 3 +
  8 * greenShell3 mSq ^ 3 +
  greenShell4 mSq ^ 3

/-- Exact 3-loop quartic watermelon diagram `W_3(m^2) = (1/24) ∑_{x,y} G(x, y)^4`. -/
def watermelonW3 (mSq : ℚ) : ℚ :=
  greenShell0 mSq ^ 4 +
  8 * greenShell1 mSq ^ 4 +
  6 * greenShell2 mSq ^ 4 +
  8 * greenShell3 mSq ^ 4 +
  greenShell4 mSq ^ 4

private theorem cast_matrix_mul (A B : Matrix (Fin 24) (Fin 24) ℤ) :
    (A * B).map (Int.cast : ℤ → ℚ) =
      A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

private theorem cell24ShellMatrixQ_zero_eq_one :
    cell24ShellMatrixQ 0 = (1 : Matrix (Fin 24) (Fin 24) ℚ) := by
  unfold cell24ShellMatrixQ
  rw [cell24ShellMatrix_zero_eq_one]
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private theorem cell24LapQ_eq :
    cell24LapQ = (8 : ℚ) • cell24ShellMatrixQ 0 - cell24ShellMatrixQ 1 := by
  unfold cell24LapQ cell24Lap cell24Adj cell24ShellMatrixQ
  rw [← cell24ShellMatrix_zero_eq_one]
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

private theorem cell24ShellMatrixQ_bose_mesner :
    cell24ShellMatrixQ 1 * cell24ShellMatrixQ 0 = cell24ShellMatrixQ 1 ∧
    cell24ShellMatrixQ 1 * cell24ShellMatrixQ 1 =
      (8 : ℚ) • cell24ShellMatrixQ 0 + (3 : ℚ) • cell24ShellMatrixQ 1 +
        (4 : ℚ) • cell24ShellMatrixQ 2 + cell24ShellMatrixQ 3 ∧
    cell24ShellMatrixQ 1 * cell24ShellMatrixQ 2 =
      (3 : ℚ) • cell24ShellMatrixQ 1 + (3 : ℚ) • cell24ShellMatrixQ 3 ∧
    cell24ShellMatrixQ 1 * cell24ShellMatrixQ 3 =
      cell24ShellMatrixQ 1 + (4 : ℚ) • cell24ShellMatrixQ 2 +
        (3 : ℚ) • cell24ShellMatrixQ 3 + (8 : ℚ) • cell24ShellMatrixQ 4 ∧
    cell24ShellMatrixQ 1 * cell24ShellMatrixQ 4 = cell24ShellMatrixQ 3 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cell24Adj_bose_mesner_table
  unfold cell24Adj at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cell24ShellMatrixQ
    rw [← cast_matrix_mul, h0]
  · unfold cell24ShellMatrixQ
    rw [← cast_matrix_mul, h1]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  · unfold cell24ShellMatrixQ
    rw [← cast_matrix_mul, h2]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  · unfold cell24ShellMatrixQ
    rw [← cast_matrix_mul, h3]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  · unfold cell24ShellMatrixQ
    rw [← cast_matrix_mul, h4]

private theorem greenShell_closed_forms (mSq : ℚ) (hm : 0 < mSq) :
    greenShell1 mSq =
      (mSq ^ 2 + 13 * mSq + 20) / (mSq * (mSq + 4) * (mSq + 10) * (mSq + 12)) ∧
    greenShell2 mSq =
      4 / (mSq * (mSq + 8) * (mSq + 12)) ∧
    greenShell3 mSq =
      (mSq + 20) / (mSq * (mSq + 4) * (mSq + 10) * (mSq + 12)) ∧
    greenShell4 mSq =
      8 * (mSq + 20) / (mSq * (mSq + 4) * (mSq + 8) * (mSq + 10) * (mSq + 12)) := by
  have h0 : mSq ≠ 0 := by linarith
  have h4 : mSq + 4 ≠ 0 := by linarith
  have h8 : mSq + 8 ≠ 0 := by linarith
  have h10 : mSq + 10 ≠ 0 := by linarith
  have h12 : mSq + 12 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold greenShell1; field_simp; ring
  · unfold greenShell2; field_simp; ring
  · unfold greenShell3; field_simp; ring
  · unfold greenShell4; field_simp; ring

private theorem greenShell_linear_system (mSq : ℚ) (hm : 0 < mSq) :
    (mSq + 8) * greenShell0 mSq - 8 * greenShell1 mSq = 1 ∧
    -greenShell0 mSq + (mSq + 5) * greenShell1 mSq - 3 * greenShell2 mSq - greenShell3 mSq = 0 ∧
    -4 * greenShell1 mSq + (mSq + 8) * greenShell2 mSq - 4 * greenShell3 mSq = 0 ∧
    -greenShell1 mSq - 3 * greenShell2 mSq + (mSq + 5) * greenShell3 mSq - greenShell4 mSq = 0 ∧
    -8 * greenShell3 mSq + (mSq + 8) * greenShell4 mSq = 0 := by
  have h0 : mSq ≠ 0 := by linarith
  have h4 : mSq + 4 ≠ 0 := by linarith
  have h8 : mSq + 8 ≠ 0 := by linarith
  have h10 : mSq + 10 ≠ 0 := by linarith
  have h12 : mSq + 12 ≠ 0 := by linarith
  unfold greenShell0 greenShell1 greenShell2 greenShell3 greenShell4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp; ring)

private theorem cell24_green_matrix_inverse (mSq : ℚ) (hm : 0 < mSq) :
    (cell24LapQ + mSq • (1 : Matrix (Fin 24) (Fin 24) ℚ)) * cell24GreenMatrix mSq = 1 := by
  obtain ⟨hbm0, hbm1, hbm2, hbm3, hbm4⟩ := cell24ShellMatrixQ_bose_mesner
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := greenShell_linear_system mSq hm
  rw [cell24LapQ_eq, ← cell24ShellMatrixQ_zero_eq_one]
  unfold cell24GreenMatrix
  have hL :
      (8 : ℚ) • cell24ShellMatrixQ 0 - cell24ShellMatrixQ 1 + mSq • cell24ShellMatrixQ 0 =
        (mSq + 8) • cell24ShellMatrixQ 0 - cell24ShellMatrixQ 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hL, Matrix.sub_mul]
  have hIdMul : ∀ s : Fin 5, cell24ShellMatrixQ 0 * cell24ShellMatrixQ s = cell24ShellMatrixQ s := by
    intro s
    rw [cell24ShellMatrixQ_zero_eq_one, Matrix.one_mul]
  simp only [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, hIdMul,
    hbm0, hbm1, hbm2, hbm3, hbm4]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hComb :
      greenShell0 mSq * ((mSq + 8) * cell24ShellMatrixQ 0 i j) +
      greenShell1 mSq * ((mSq + 8) * cell24ShellMatrixQ 1 i j) +
      greenShell2 mSq * ((mSq + 8) * cell24ShellMatrixQ 2 i j) +
      greenShell3 mSq * ((mSq + 8) * cell24ShellMatrixQ 3 i j) +
      greenShell4 mSq * ((mSq + 8) * cell24ShellMatrixQ 4 i j) -
        (greenShell0 mSq * cell24ShellMatrixQ 1 i j +
         greenShell1 mSq *
           (8 * cell24ShellMatrixQ 0 i j + 3 * cell24ShellMatrixQ 1 i j +
            4 * cell24ShellMatrixQ 2 i j + cell24ShellMatrixQ 3 i j) +
         greenShell2 mSq *
           (3 * cell24ShellMatrixQ 1 i j + 3 * cell24ShellMatrixQ 3 i j) +
         greenShell3 mSq *
           (cell24ShellMatrixQ 1 i j + 4 * cell24ShellMatrixQ 2 i j +
            3 * cell24ShellMatrixQ 3 i j + 8 * cell24ShellMatrixQ 4 i j) +
         greenShell4 mSq * cell24ShellMatrixQ 3 i j) =
      ((mSq + 8) * greenShell0 mSq - 8 * greenShell1 mSq) * cell24ShellMatrixQ 0 i j +
      (-greenShell0 mSq + (mSq + 5) * greenShell1 mSq - 3 * greenShell2 mSq - greenShell3 mSq) *
        cell24ShellMatrixQ 1 i j +
      (-4 * greenShell1 mSq + (mSq + 8) * greenShell2 mSq - 4 * greenShell3 mSq) *
        cell24ShellMatrixQ 2 i j +
      (-greenShell1 mSq - 3 * greenShell2 mSq + (mSq + 5) * greenShell3 mSq - greenShell4 mSq) *
        cell24ShellMatrixQ 3 i j +
      (-8 * greenShell3 mSq + (mSq + 8) * greenShell4 mSq) * cell24ShellMatrixQ 4 i j := by
    ring
  rw [hComb, hr0, hr1, hr2, hr3, hr4]
  ring

private theorem cell24ShellMatrixQ_trace (s : Fin 5) :
    Matrix.trace (cell24ShellMatrixQ s) = if s = 0 then (24 : ℚ) else 0 := by
  have hZ : (((Matrix.trace (cell24ShellMatrix s)) : ℤ) : ℚ) =
      (((if s = 0 then (24 : ℤ) else 0) : ℤ) : ℚ) :=
    congrArg (Int.cast : ℤ → ℚ) (cell24ShellMatrix_trace s)
  have hMap :
      Matrix.trace (cell24ShellMatrixQ s) = (((Matrix.trace (cell24ShellMatrix s)) : ℤ) : ℚ) := by
    simp only [Matrix.trace, Matrix.diag, cell24ShellMatrixQ, Matrix.map_apply, Int.cast_sum]
  rw [hMap, hZ]
  split_ifs <;> norm_num

/-- Theorem 2: Exact rational `24 × 24` Green's function matrix inverse, closed-form shell
factorizations, strict positivity, and 2-loop diagram identities on the `24`-cell.

Scope: For every rational `mSq > 0`, proves that the explicit `24 × 24` matrix
`cell24GreenMatrix mSq` is the exact right inverse of `cell24LapQ + mSq • 1`, proves
`(1/24) Tr(G(m^2)) = G_0(m^2) = I_1(m^2)`, proves exact reduced rational factorizations and
strict positivity `G_s(m^2) > 0` for all five shells `s ∈ {0, 1, 2, 3, 4}`, proves
`0 < D_8(m^2)` and `0 < I_1(m^2)^3 < S_2(m^2)`, and certifies exact rational evaluations at
`m^2 = 1`.

Does not prove: Nonperturbative Borel summability of `λ φ^4` perturbation theory or continuum
UV renormalization on infinite 4D lattices. -/
theorem thm_cell24_exact_rational_greens_function_and_two_loop_diagrams :
    (∀ mSq : ℚ, 0 < mSq →
      (cell24LapQ + mSq • (1 : Matrix (Fin 24) (Fin 24) ℚ)) * cell24GreenMatrix mSq = 1) ∧
    (∀ mSq : ℚ, (1 / 24 : ℚ) * Matrix.trace (cell24GreenMatrix mSq) = tadpoleI1 mSq) ∧
    (∀ mSq : ℚ, 0 < mSq →
      greenShell1 mSq =
        (mSq ^ 2 + 13 * mSq + 20) / (mSq * (mSq + 4) * (mSq + 10) * (mSq + 12)) ∧
      greenShell2 mSq = 4 / (mSq * (mSq + 8) * (mSq + 12)) ∧
      greenShell3 mSq = (mSq + 20) / (mSq * (mSq + 4) * (mSq + 10) * (mSq + 12)) ∧
      greenShell4 mSq =
        8 * (mSq + 20) / (mSq * (mSq + 4) * (mSq + 8) * (mSq + 10) * (mSq + 12))) ∧
    (∀ mSq : ℚ, 0 < mSq →
      0 < greenShell0 mSq ∧ 0 < greenShell1 mSq ∧ 0 < greenShell2 mSq ∧
      0 < greenShell3 mSq ∧ 0 < greenShell4 mSq ∧
      0 < figureEightD8 mSq ∧ tadpoleI1 mSq ^ 3 < sunsetS2 mSq) ∧
    (greenShell0 1 = 329 / 2145 ∧
     greenShell1 1 = 34 / 715 ∧
     greenShell2 1 = 4 / 117 ∧
     greenShell3 1 = 21 / 715 ∧
     greenShell4 1 = 56 / 2145 ∧
     figureEightD8 1 = 108241 / 4601025) := by
  refine ⟨cell24_green_matrix_inverse, ?_, greenShell_closed_forms, ?_, ?_⟩
  · intro mSq
    unfold cell24GreenMatrix tadpoleI1
    simp only [Matrix.trace_add, Matrix.trace_smul, cell24ShellMatrixQ_trace, smul_eq_mul]
    norm_num
    ring
  · intro mSq hm
    obtain ⟨h1, h2, h3, h4⟩ := greenShell_closed_forms mSq hm
    have hg0 : 0 < greenShell0 mSq := by
      unfold greenShell0
      positivity
    have hg1 : 0 < greenShell1 mSq := by
      rw [h1]
      positivity
    have hg2 : 0 < greenShell2 mSq := by
      rw [h2]
      positivity
    have hg3 : 0 < greenShell3 mSq := by
      rw [h3]
      positivity
    have hg4 : 0 < greenShell4 mSq := by
      rw [h4]
      positivity
    have hd8 : 0 < figureEightD8 mSq := by
      unfold figureEightD8 tadpoleI1
      positivity
    have hs2 : tadpoleI1 mSq ^ 3 < sunsetS2 mSq := by
      unfold sunsetS2 tadpoleI1
      have hrest :
          0 < 8 * greenShell1 mSq ^ 3 + 6 * greenShell2 mSq ^ 3 +
            8 * greenShell3 mSq ^ 3 + greenShell4 mSq ^ 3 := by
        positivity
      linarith
    exact ⟨hg0, hg1, hg2, hg3, hg4, hd8, hs2⟩
  · unfold figureEightD8 tadpoleI1 greenShell0 greenShell1 greenShell2 greenShell3 greenShell4
    norm_num

/-! ## Section 3: Discrete Hodge Supertrace Cancellation, Packing Defect, and Two-Loop Coupling Threshold -/

/-- Exact rational piecewise-Euclidean circumcentric/barycentric Hodge star `★_p` (`p = 0,1,2,3`)
on the regular `24`-cell boundary (`ℓ = √2`, `Vol_c = 4/3`, `A_f = √3/2`). -/
def euclideanHodgeStar (p : Fin 4) : ℚ :=
  match p.val with
  | 0 => 4 / 3
  | 1 => 1 / 2
  | 2 => 4 / 3
  | _ => 3 / 4

/-- Discrete McKean-Singer alternating supertrace for a `3`-complex with harmonic counts
`(β_0, β_1, β_2, β_3)` and paired nonzero coboundary/codifferential heat traces `(E_0, E_1, E_2)`. -/
def hodgeSupertrace (b0 b1 b2 b3 e0 e1 e2 : ℚ) : ℚ :=
  (b0 + e0) - (b1 + e0 + e1) + (b2 + e1 + e2) - (b3 + e2)

/-- Effective induced-gravity coupling combining 1-loop coefficient `c1` and 2-loop quartic
correction `λ * b2`. -/
def twoLoopEffectiveGravity (c1 b2 lam : ℚ) : ℚ :=
  c1 + lam * b2

/-- Theorem 3: Exact discrete McKean-Singer supertrace cancellation, self-dual spherical vs
piecewise-Euclidean `24`-cell Hodge-star packing defect, and 2-loop quartic induced-gravity
sign-preservation threshold.

Scope: Proves that for every `3`-complex whose nonzero `d_p^* d_p` and `d_p d_p^*` spectra pair
(`E_0, E_1, E_2`), the alternating Hodge heat-kernel supertrace equals `β_0 - β_1 + β_2 - β_3`
identically (vanishing to `0 = cell24Euler` on `S^3`); proves that self-dual spherical Hodge
stars `(v, r, 1/r, 1/v)` satisfy exact primal/dual ratio matching `★_1 / ★_0 = ★_3 / ★_2`,
whereas the piecewise-Euclidean `24`-cell stars `(4/3, 1/2, 4/3, 3/4)` satisfy `★_0 ★_3 = 1`
while breaking `★_1 ★_2 = 2/3` with exact primal/dual Laplacian ratio `(★_3/★_2)/(★_1/★_0) = 3/2`;
and proves both symmetric 2-loop quartic sign thresholds: for `b_2 < 0`,
`c_1 + λ b_2 > 0 ↔ λ < -c_1 / b_2` (and unconditional preservation for `c_1 > 0, b_2 ≥ 0, λ ≥ 0`);
and for `b_2 > 0` (the sign regime realized on the curved `24`-cell where `c_1 < 0, b_2 > 0`),
`c_1 + λ b_2 < 0 ↔ λ < -c_1 / b_2` and `0 < c_1 + λ b_2 ↔ -c_1 / b_2 < λ` (with unconditional
preservation for `c_1 < 0, b_2 ≤ 0, λ ≥ 0`).

Does not prove: Numerical eigenvalue spectra of curved Regge-deformed `Δ_1, Δ_2` or continuum
Seeley-DeWitt limits (audited quantitatively in the accompanying Rust suite). -/
theorem thm_cell24_hodge_star_duality_defect_and_mckean_singer_euler :
    (∀ b0 b1 b2 b3 e0 e1 e2 : ℚ,
      hodgeSupertrace b0 b1 b2 b3 e0 e1 e2 = b0 - b1 + b2 - b3) ∧
    (∀ e0 e1 e2 : ℚ,
      hodgeSupertrace 1 0 0 1 e0 e1 e2 = (cell24Euler : ℚ) ∧
      hodgeSupertrace 1 0 0 1 e0 e1 e2 = 0) ∧
    (∀ v r : ℚ, 0 < v → 0 < r →
      v * (1 / v) = 1 ∧
      r * (1 / r) = 1 ∧
      r / v = (1 / v) / (1 / r)) ∧
    (euclideanHodgeStar 0 * euclideanHodgeStar 3 = 1 ∧
     euclideanHodgeStar 1 * euclideanHodgeStar 2 = 2 / 3 ∧
     (euclideanHodgeStar 3 / euclideanHodgeStar 2) /
       (euclideanHodgeStar 1 / euclideanHodgeStar 0) = 3 / 2) ∧
    (∀ c1 b2 lam : ℚ, b2 < 0 →
      (0 < twoLoopEffectiveGravity c1 b2 lam ↔ lam < -c1 / b2)) ∧
    (∀ c1 b2 lam : ℚ, 0 < c1 → 0 ≤ b2 → 0 ≤ lam →
      0 < twoLoopEffectiveGravity c1 b2 lam) ∧
    (∀ c1 b2 lam : ℚ, 0 < b2 →
      (twoLoopEffectiveGravity c1 b2 lam < 0 ↔ lam < -c1 / b2) ∧
      (0 < twoLoopEffectiveGravity c1 b2 lam ↔ -c1 / b2 < lam)) ∧
    (∀ c1 b2 lam : ℚ, c1 < 0 → b2 ≤ 0 → 0 ≤ lam →
      twoLoopEffectiveGravity c1 b2 lam < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b0 b1 b2 b3 e0 e1 e2
    unfold hodgeSupertrace
    ring
  · intro e0 e1 e2
    unfold hodgeSupertrace cell24Euler cell24V cell24E cell24F cell24C
    constructor <;> (norm_num; ring)
  · intro v r hv hr
    have hvne : v ≠ 0 := ne_of_gt hv
    have hrne : r ≠ 0 := ne_of_gt hr
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · unfold euclideanHodgeStar
    norm_num
  · intro c1 b2 lam hb2
    unfold twoLoopEffectiveGravity
    have hpos : 0 < -b2 := by linarith
    have hne : b2 ≠ 0 := ne_of_lt hb2
    have hmul : (-c1 / b2) * b2 = -c1 := div_mul_cancel₀ (-c1) hne
    constructor
    · intro h
      have h1 : lam * (-b2) < c1 := by linarith
      have h2 : (-c1 / b2) * (-b2) = c1 := by linarith
      nlinarith [h1, h2, hpos]
    · intro h
      nlinarith [h, hpos, hmul]
  · intro c1 b2 lam hc1 hb2 hlam
    unfold twoLoopEffectiveGravity
    nlinarith
  · intro c1 b2 lam hb2
    unfold twoLoopEffectiveGravity
    have hne : b2 ≠ 0 := ne_of_gt hb2
    have hmul : (-c1 / b2) * b2 = -c1 := div_mul_cancel₀ (-c1) hne
    constructor
    · constructor
      · intro h
        have h1 : lam * b2 < -c1 := by linarith
        nlinarith [h1, hmul, hb2]
      · intro h
        nlinarith [h, hmul, hb2]
    · constructor
      · intro h
        have h1 : -c1 < lam * b2 := by linarith
        nlinarith [h1, hmul, hb2]
      · intro h
        nlinarith [h, hmul, hb2]
  · intro c1 b2 lam hc1 hb2 hlam
    unfold twoLoopEffectiveGravity
    nlinarith

/-! ## Section 4: Exact Gauss-Codazzi Geometry of Umbilical & Gently Curved Horospheres in `ℍ^{d+1}` -/

/-- Exact Gauss-Codazzi intrinsic sectional curvature factor `(1/L + κ)^2 - 1/L^2` of an umbilical
hypersurface `K_{ij} = (1/L + κ) h_{ij}` in `ℍ^{d+1}` of ambient sectional curvature `-1/L^2`. -/
def umbilicalSectionalCurv (L kappa : ℚ) : ℚ :=
  (1 / L + kappa) ^ 2 - 1 / L ^ 2

/-- Exact Gauss-Codazzi intrinsic scalar curvature `R^{(d)} = -d(d-1)/L^2 + H^2 - |K|^2`
for an umbilical hypersurface `K_{ij} = (1/L + κ) h_{ij}` in `ℍ^{d+1}`. -/
def horosphereScalarCurv (d L kappa : ℚ) : ℚ :=
  -(d * (d - 1)) / L ^ 2 + (d * (1 / L + kappa)) ^ 2 - d * (1 / L + kappa) ^ 2

/-- Theorem 4: Exact Gauss-Codazzi curvature cancellation and complete sign classification for
umbilical hypersurfaces `K_{ij} = (1/L + κ) h_{ij}` in `ℍ^{d+1}` (`d ≥ 2`, `L > 0`).

Scope: Proves that the horosphere (`κ = 0`) cancels ambient hyperbolic curvature identically
(`R^{(d)}_{ijkl} = 0`, `R^{(d)} = 0`), that general umbilical perturbations yield
`R^{(d)} = d(d-1)(κ^2 + 2κ/L)` (specializing at `d = 3` to `6(κ^2 + 2κ/L)`), proves the exact
trichotomy classifying geodesic spheres (`R^{(d)} > 0 ↔ κ > 0 ∨ κ < -2/L`), horospheres
(`R^{(d)} = 0 ↔ κ = 0 ∨ κ = -2/L`), and equidistant hypercycles (`R^{(d)} < 0 ↔ -2/L < κ < 0`),
and verifies the totally geodesic specialization `κ = -1/L` (`R^{(d)} = -d(d-1)/L^2`).

Does not prove: Global isometric embedding theorems for non-umbilical curved 3-manifolds inside
`ℍ^4`. -/
theorem thm_horosphere_gauss_codazzi_curvature_classification :
    (∀ L kappa : ℚ, L ≠ 0 →
      umbilicalSectionalCurv L kappa = kappa ^ 2 + 2 * kappa / L) ∧
    (∀ L : ℚ, L ≠ 0 → umbilicalSectionalCurv L 0 = 0) ∧
    (∀ d L kappa : ℚ, L ≠ 0 →
      horosphereScalarCurv d L kappa = d * (d - 1) * (kappa ^ 2 + 2 * kappa / L)) ∧
    (∀ L kappa : ℚ, L ≠ 0 →
      horosphereScalarCurv 3 L kappa = 6 * (kappa ^ 2 + 2 * kappa / L)) ∧
    (∀ d L kappa : ℚ, 2 ≤ d → 0 < L →
      (horosphereScalarCurv d L kappa = 0 ↔ kappa = 0 ∨ kappa = -(2 / L)) ∧
      (0 < horosphereScalarCurv d L kappa ↔ 0 < kappa ∨ kappa < -(2 / L)) ∧
      (horosphereScalarCurv d L kappa < 0 ↔ -(2 / L) < kappa ∧ kappa < 0)) ∧
    (∀ d L : ℚ, L ≠ 0 →
      horosphereScalarCurv d L (-(1 / L)) = -(d * (d - 1)) / L ^ 2) := by
  have hFactor : ∀ d L kappa : ℚ, L ≠ 0 →
      horosphereScalarCurv d L kappa = d * (d - 1) * (kappa * (kappa + 2 / L)) := by
    intro d L kappa hL
    unfold horosphereScalarCurv
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L kappa hL
    unfold umbilicalSectionalCurv
    field_simp
    ring
  · intro L hL
    unfold umbilicalSectionalCurv
    field_simp
    ring
  · intro d L kappa hL
    unfold horosphereScalarCurv
    field_simp
    ring
  · intro L kappa hL
    unfold horosphereScalarCurv
    field_simp
    ring
  · intro d L kappa hd hL
    have hLne : L ≠ 0 := ne_of_gt hL
    have hdPos : 0 < d * (d - 1) := by nlinarith
    rw [hFactor d L kappa hLne]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        have hmul0 : kappa * (kappa + 2 / L) = 0 := by
          rcases mul_eq_zero.mp h with h1 | h2
          · linarith
          · exact h2
        rcases mul_eq_zero.mp hmul0 with hk | hk2
        · exact Or.inl hk
        · exact Or.inr (by linarith)
      · intro h
        rcases h with hk | hk2
        · rw [hk]; ring
        · rw [hk2]; ring
    · constructor
      · intro h
        have hprod : 0 < kappa * (kappa + 2 / L) := by nlinarith
        by_cases hk : 0 < kappa
        · exact Or.inl hk
        · by_cases hk0 : kappa = 0
          · rw [hk0] at hprod; norm_num at hprod
          · have hkNeg : kappa < 0 := lt_of_le_of_ne (not_lt.mp hk) hk0
            have h2Neg : kappa + 2 / L < 0 := by nlinarith
            exact Or.inr (by linarith)
      · intro h
        rcases h with hk | hk2
        · have h2Pos : 0 < kappa + 2 / L := by positivity
          have hprod : 0 < kappa * (kappa + 2 / L) := mul_pos hk h2Pos
          exact mul_pos hdPos hprod
        · have hkNeg : kappa < 0 := by
            have h2L : 0 < 2 / L := by positivity
            linarith
          have h2Neg : kappa + 2 / L < 0 := by linarith
          have hprod : 0 < kappa * (kappa + 2 / L) := mul_pos_of_neg_of_neg hkNeg h2Neg
          exact mul_pos hdPos hprod
    · constructor
      · intro h
        have hprod : kappa * (kappa + 2 / L) < 0 := by nlinarith
        have h2L : 0 < 2 / L := by positivity
        by_cases hk : 0 ≤ kappa
        · have h2Pos : 0 < kappa + 2 / L := by linarith
          nlinarith
        · have hkNeg : kappa < 0 := not_le.mp hk
          have h2Pos : 0 < kappa + 2 / L := by nlinarith
          exact ⟨by linarith, hkNeg⟩
      · intro ⟨hlo, hhi⟩
        have h2Pos : 0 < kappa + 2 / L := by linarith
        have hprod : kappa * (kappa + 2 / L) < 0 := mul_neg_of_neg_of_pos hhi h2Pos
        exact mul_neg_of_pos_of_neg hdPos hprod
  · intro d L hL
    unfold horosphereScalarCurv
    field_simp
    ring

/-! ## Section 5: Exact CMC Jacobi Stability Cancellation & Geodesic-Sphere Mode Gap -/

/-- Zeroth-order normal Jacobi potential `q_J = |K|^2 + Ric_{ℍ^{d+1}}(ν, ν)` for an umbilical
hypersurface `K_{ij} = (1/L + κ) h_{ij}` in `ℍ^{d+1}` (where `Ric(ν, ν) = -d / L^2`). -/
def jacobiPotential (d L kappa : ℚ) : ℚ :=
  d * (1 / L + kappa) ^ 2 + (-(d / L ^ 2))

/-- Normal Jacobi quadratic form `⟨u, J u⟩ = E_dirichlet - q_J * normSq` for a test perturbation
`u` with Dirichlet energy `dirichletEnergy ≥ 0` and `L^2` norm squared `normSq ≥ 0`. -/
def jacobiQuadraticForm (d L kappa dirichletEnergy normSq : ℚ) : ℚ :=
  dirichletEnergy - jacobiPotential d L kappa * normSq

/-- Eigenvalue of the normal Jacobi operator `J = -Δ_{S^d} - q_J` on degree-`l` spherical harmonics
of a geodesic sphere `κ > 0` in `ℍ^{d+1}` (where `λ_l(-Δ_{S^d}) = l (l + d - 1) K_0`). -/
def geodesicSphereJacobiEigenvalue (d L kappa l : ℚ) : ℚ :=
  l * (l + d - 1) * umbilicalSectionalCurv L kappa - jacobiPotential d L kappa

/-- Theorem 5: Exact CMC Jacobi stability cancellation on horospheres in `ℍ^{d+1}`, equidistant
mass gap, and geodesic-sphere `l = 1` translation zero modes with strict `l ≥ 2` stability.

Scope: Proves `|K|^2 + Ric(ν, ν) = 0` identically on every horosphere (`κ = 0`), rendering the
Jacobi quadratic form equal to the nonnegative Dirichlet energy (`⟨u, J u⟩ ≥ 0`, vanishing iff
`E_dirichlet = 0`, i.e., constant horosphere translations); proves `(d - 1) q_J = R^{(d)}`;
proves a strictly positive Jacobi mass gap on equidistant slices (`-2/L < κ < 0`); and proves
that on geodesic spheres (`κ > 0`, `d ≥ 2`), the `l = 1` mode is an exact Killing translation
zero mode while every `l ≥ 2` mode is strictly positive.

Does not prove: Nonlinear PDE well-posedness of mean-curvature flow over noncompact horospheres. -/
theorem thm_horosphere_cmc_jacobi_stability_and_geodesic_sphere_gap :
    (∀ d L : ℚ, L ≠ 0 → jacobiPotential d L 0 = 0) ∧
    (∀ d L dirichletEnergy normSq : ℚ, L ≠ 0 →
      jacobiQuadraticForm d L 0 dirichletEnergy normSq = dirichletEnergy ∧
      (0 ≤ dirichletEnergy → 0 ≤ jacobiQuadraticForm d L 0 dirichletEnergy normSq)) ∧
    (∀ d L kappa : ℚ, L ≠ 0 →
      jacobiPotential d L kappa = d * (kappa ^ 2 + 2 * kappa / L) ∧
      (d - 1) * jacobiPotential d L kappa = horosphereScalarCurv d L kappa) ∧
    (∀ d L kappa : ℚ, 0 < d → 0 < L → -(2 / L) < kappa → kappa < 0 →
      jacobiPotential d L kappa < 0 ∧
      ∀ dirichletEnergy normSq : ℚ, 0 ≤ dirichletEnergy → 0 < normSq →
        0 < jacobiQuadraticForm d L kappa dirichletEnergy normSq) ∧
    (∀ d L kappa : ℚ, L ≠ 0 →
      geodesicSphereJacobiEigenvalue d L kappa 1 = 0) ∧
    (∀ d L kappa l : ℚ, 2 ≤ d → 0 < L → 0 < kappa → 2 ≤ l →
      0 < geodesicSphereJacobiEigenvalue d L kappa l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d L hL
    unfold jacobiPotential
    field_simp
    ring
  · intro d L dirichletEnergy normSq hL
    have h0 : jacobiPotential d L 0 = 0 := by
      unfold jacobiPotential; field_simp; ring
    unfold jacobiQuadraticForm
    rw [h0, zero_mul, sub_zero]
    exact ⟨rfl, fun h => h⟩
  · intro d L kappa hL
    unfold jacobiPotential horosphereScalarCurv
    constructor <;> (field_simp; ring)
  · intro d L kappa hd hL hlo hhi
    have hLne : L ≠ 0 := ne_of_gt hL
    have hjp : jacobiPotential d L kappa = d * (kappa * (kappa + 2 / L)) := by
      unfold jacobiPotential; field_simp; ring
    have h2pos : 0 < kappa + 2 / L := by linarith
    have hneg : jacobiPotential d L kappa < 0 := by
      rw [hjp]
      have hp : kappa * (kappa + 2 / L) < 0 := mul_neg_of_neg_of_pos hhi h2pos
      exact mul_neg_of_pos_of_neg hd hp
    refine ⟨hneg, ?_⟩
    intro dirichletEnergy normSq hE hN
    unfold jacobiQuadraticForm
    have hprod : jacobiPotential d L kappa * normSq < 0 := mul_neg_of_neg_of_pos hneg hN
    linarith
  · intro d L kappa hL
    unfold geodesicSphereJacobiEigenvalue umbilicalSectionalCurv jacobiPotential
    field_simp
    ring
  · intro d L kappa l hd hL hkappa hl
    have hLne : L ≠ 0 := ne_of_gt hL
    have hFac :
        geodesicSphereJacobiEigenvalue d L kappa l =
          (l - 1) * (l + d) * (kappa * (kappa + 2 / L)) := by
      unfold geodesicSphereJacobiEigenvalue umbilicalSectionalCurv jacobiPotential
      field_simp
      ring
    rw [hFac]
    have h1 : 0 < l - 1 := by linarith
    have h2 : 0 < l + d := by linarith
    have h3 : 0 < kappa + 2 / L := by positivity
    have h4 : 0 < kappa * (kappa + 2 / L) := mul_pos hkappa h3
    exact mul_pos (mul_pos h1 h2) h4

/-! ## Section 6: Linearized Gauss-Codazzi / Conformal Weyl Identity & `D_3` 18-Point Fourth-Order Isotropy -/

/-- Linearized Gauss-Codazzi scalar curvature variation `δ R^{(d)} = 2 H δ H - (2 / L) δ H`
around a horosphere (`H = d / L`, `K = (1 / L) I`) for a normal graph with `δ H = -lapU`. -/
def linearizedGaussCodazziScalar (d L lapU : ℚ) : ℚ :=
  2 * (d / L) * (-lapU) - (2 / L) * (-lapU)

/-- Exact conformal Weyl scalar curvature factor `-2(d - 1) Δ φ - (d - 1)(d - 2) |∇φ|^2`
multiplying `e^{-2φ}` in `R[e^{2φ} δ]`. -/
def conformalWeylFactor (d lapPhi gradPhiSq : ℚ) : ℚ :=
  -(2 * (d - 1)) * lapPhi - (d - 1) * (d - 2) * gradPhiSq

/-- The `12` nearest-neighbor vectors `±e_i ± e_j` (`0 ≤ i < j ≤ 2`) of the 3D `D_3` / FCC
horosphere slice of `D_4`. -/
def d3NearestNeighbor (r : Fin 12) (μ : Fin 3) : ℤ :=
  match r.val, μ.val with
  | 0, 0 => 1  | 0, 1 => 1
  | 1, 0 => 1  | 1, 1 => -1
  | 2, 0 => -1 | 2, 1 => 1
  | 3, 0 => -1 | 3, 1 => -1
  | 4, 0 => 1  | 4, 2 => 1
  | 5, 0 => 1  | 5, 2 => -1
  | 6, 0 => -1 | 6, 2 => 1
  | 7, 0 => -1 | 7, 2 => -1
  | 8, 1 => 1  | 8, 2 => 1
  | 9, 1 => 1  | 9, 2 => -1
  | 10, 1 => -1 | 10, 2 => 1
  | 11, 1 => -1 | 11, 2 => -1
  | _, _ => 0

/-- The `6` next-nearest-neighbor axial vectors `±2 e_i` of the 3D `D_3` / FCC lattice. -/
def d3NextNearestNeighbor (r : Fin 6) (μ : Fin 3) : ℤ :=
  match r.val, μ.val with
  | 0, 0 => 2
  | 1, 0 => -2
  | 2, 1 => 2
  | 3, 1 => -2
  | 4, 2 => 2
  | 5, 2 => -2
  | _, _ => 0

/-- The `6` nearest-neighbor axial vectors `±e_i` of the 3D simple cubic `ℤ^3` lattice. -/
def z3NearestNeighbor (r : Fin 6) (μ : Fin 3) : ℤ :=
  match r.val, μ.val with
  | 0, 0 => 1
  | 1, 0 => -1
  | 2, 1 => 1
  | 3, 1 => -1
  | 4, 2 => 1
  | 5, 2 => -1
  | _, _ => 0

private theorem d3NearestNeighbor_sum_dot_sq (k : Fin 3 → ℚ) :
    (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℚ) * k μ) ^ 2) =
      8 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by
  rw [Fin.sum_univ_add (a := 6) (b := 6)]
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, Fin.castAdd, Fin.natAdd, d3NearestNeighbor]
  norm_num
  ring

private theorem d3NearestNeighbor_sum_dot_pow4 (k : Fin 3 → ℚ) :
    (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℚ) * k μ) ^ 4) =
      12 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 2 - 4 * (k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4) := by
  rw [Fin.sum_univ_add (a := 6) (b := 6)]
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, Fin.castAdd, Fin.natAdd, d3NearestNeighbor]
  norm_num
  ring

private theorem d3NextNearestNeighbor_sum_dot_sq (k : Fin 3 → ℚ) :
    (∑ r : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor r μ : ℚ) * k μ) ^ 2) =
      8 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, d3NextNearestNeighbor]
  norm_num
  ring

private theorem d3NextNearestNeighbor_sum_dot_pow4 (k : Fin 3 → ℚ) :
    (∑ r : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor r μ : ℚ) * k μ) ^ 4) =
      32 * (k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4) := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, d3NextNearestNeighbor]
  norm_num
  ring

/-- Theorem 6: Exact linearized Gauss-Codazzi / conformal Weyl scalar-curvature equivalence on
horospheres in `ℍ^{d+1}` and exact rank-4 `O(3)` isotropy of the 18-point `(8, 1)` `D_3` / FCC
horosphere-slice stencil.

Scope: Proves `δ R^{(d)} = -(2(d-1)/L) Δ u` (at `d = 3`: `-(4/L) Δ u`), proves exact agreement
with the linearized `d`-dimensional conformal Weyl formula `R[e^{2φ} δ] = e^{-2φ}(-2(d-1) Δ φ
- (d-1)(d-2) |∇φ|^2)` at `φ = u / L` (specializing at `d = 3` to `-4 Δ φ - 2 |∇φ|^2`), and
proves exact polynomial moment identities for 3D `ℤ^3` (`6`-NN), `D_3` (`12`-NN), and the
18-point `(8, 1)` `D_3` stencil (`8 ∑_{NN} (v·k)^4 + ∑_{NNN} (w·k)^4 = 96 |k|^4` identically for
all `k : Fin 3 → ℚ`, eliminating the leading `O(a^2)` quartic anisotropy).

Does not prove: Sixth-order `O(a^4)` isotropy on 3D lattices (not possible with a two-shell
cubic-symmetry stencil). -/
theorem thm_horosphere_linearized_gauss_codazzi_weyl_and_d3_isotropy :
    (∀ d L lapU : ℚ, L ≠ 0 →
      linearizedGaussCodazziScalar d L lapU = -(2 * (d - 1) / L) * lapU) ∧
    (∀ L lapU : ℚ, L ≠ 0 →
      linearizedGaussCodazziScalar 3 L lapU = -(4 / L) * lapU) ∧
    (∀ lapPhi gradPhiSq : ℚ,
      conformalWeylFactor 3 lapPhi gradPhiSq = -(4 * lapPhi) - 2 * gradPhiSq) ∧
    (∀ d L lapU : ℚ, L ≠ 0 →
      conformalWeylFactor d (lapU / L) 0 = linearizedGaussCodazziScalar d L lapU) ∧
    (∀ k : Fin 3 → ℚ,
      (∑ r : Fin 6, (∑ μ : Fin 3, (z3NearestNeighbor r μ : ℚ) * k μ) ^ 2) =
        2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) ∧
    (∀ k : Fin 3 → ℚ,
      (∑ r : Fin 6, (∑ μ : Fin 3, (z3NearestNeighbor r μ : ℚ) * k μ) ^ 4) =
        2 * (k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4)) ∧
    (∀ k : Fin 3 → ℚ,
      (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℚ) * k μ) ^ 2) =
        8 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) ∧
    (∀ k : Fin 3 → ℚ,
      (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℚ) * k μ) ^ 4) =
        12 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 2 - 4 * (k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4)) ∧
    (∀ k : Fin 3 → ℚ,
      8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℚ) * k μ) ^ 2) +
        (∑ r : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor r μ : ℚ) * k μ) ^ 2) =
          72 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) ∧
    (∀ k : Fin 3 → ℚ,
      8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℚ) * k μ) ^ 4) +
        (∑ r : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor r μ : ℚ) * k μ) ^ 4) =
          96 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, d3NearestNeighbor_sum_dot_sq, d3NearestNeighbor_sum_dot_pow4,
    ?_, ?_⟩
  · intro d L lapU hL
    unfold linearizedGaussCodazziScalar
    field_simp
    ring
  · intro L lapU hL
    unfold linearizedGaussCodazziScalar
    field_simp
    ring
  · intro lapPhi gradPhiSq
    unfold conformalWeylFactor
    ring
  · intro d L lapU hL
    unfold conformalWeylFactor linearizedGaussCodazziScalar
    field_simp
    ring
  · intro k
    simp only [Fin.sum_univ_six, Fin.sum_univ_three, z3NearestNeighbor]
    norm_num
    ring
  · intro k
    simp only [Fin.sum_univ_six, Fin.sum_univ_three, z3NearestNeighbor]
    norm_num
    ring
  · intro k
    rw [d3NearestNeighbor_sum_dot_sq, d3NextNearestNeighbor_sum_dot_sq]
    ring
  · intro k
    rw [d3NearestNeighbor_sum_dot_pow4, d3NextNearestNeighbor_sum_dot_pow4]
    ring

end D4CurvedHodgeAndHorosphereGravity
end Work
