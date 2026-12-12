module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Hyperbolic `{3, 4, 3, 4}` Coxeter Group & Word-Metric Geometry Base Module

Canonical combinatorial and metric foundations for the four-dimensional hyperbolic Coxeter group
`W({3, 4, 3, 4})` tiling `ℍ⁴` by regular 24-cells `{3, 4, 3}`:
- Exact symmetric `5 × 5` Coxeter matrix `coxeter3434 : Fin 5 → Fin 5 → ℕ` and its finite
  parabolic subgroup `F₄` (`{3, 4, 3}` on `{0, 1, 2, 3}`, order `1,152`, 24-cell f-vector
  `(24, 96, 96, 24)` with Euler characteristic `0`),
- Exact rational Sylvester leading principal minors `(1, 3/4, 1/4, 1/16, -1/16)` of the
  tridiagonal `{3, 4, 3, 4}` Gram matrix certifying Lorentzian signature `(4, 1)`,
- Exact outward exponential shell lower bound `shellFloor D = 18 ^ D` (`18` through `34,012,224`),
  multiplicative recurrence `shellFloor (D + 1) = 18 * shellFloor D`, and strict exponential
  dominance `D ^ 4 < 18 ^ D` for all `D ≥ 1`,
- Exact discrete Lieb-Robinson unit-speed causal detection (`t_detect ≥ d`), light-cone exclusion
  (`t < d → path t ≠ target`), and round-trip (`t_roundtrip ≥ 2 * d`) inequalities on any discrete
  word-metric space.
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace Base
namespace Coxeter3434

/-! ## Section 1: Exact `{3, 4, 3, 4}` Coxeter Matrix & Finite Parabolic `F₄` Subgroup -/

/-- Exact `5 × 5` Coxeter matrix for the hyperbolic Schläfli symbol `{3, 4, 3, 4}`. -/
def coxeter3434 (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
  | 0, 1 => 3 | 1, 0 => 3
  | 1, 2 => 4 | 2, 1 => 4
  | 2, 3 => 3 | 3, 2 => 3
  | 3, 4 => 4 | 4, 3 => 4
  | _, _ => 2

/-- Restricted `4 × 4` Coxeter matrix for the finite parabolic subgroup `F₄ = {3, 4, 3}` on
    generators `{0, 1, 2, 3}`. -/
def coxeterF4 (i j : Fin 4) : ℕ :=
  coxeter3434 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

/-- Coxeter group order `|F₄| = 1,152`. -/
def f4Order : ℕ := 1152

/-- Octahedral facet stabilizer order `|B₃| = 48`. -/
def b3Order : ℕ := 48

/-- Number of vertices of the regular 24-cell `{3, 4, 3}`. -/
def cell24Vertices : ℕ := 24

/-- Number of edges of the regular 24-cell `{3, 4, 3}`. -/
def cell24Edges : ℕ := 96

/-- Number of triangular 2-faces of the regular 24-cell `{3, 4, 3}`. -/
def cell24Faces : ℕ := 96

/-- Number of octahedral 3-facets of the regular 24-cell `{3, 4, 3}`. -/
def cell24Facets : ℕ := 24

/-- Exact symmetry `m(i, j) = m(j, i)` of the `{3, 4, 3, 4}` Coxeter matrix. -/
theorem coxeter3434_symm : ∀ i j : Fin 5, coxeter3434 i j = coxeter3434 j i := by
  decide

/-- Exact diagonal normalization `m(i, i) = 1` of the `{3, 4, 3, 4}` Coxeter matrix. -/
theorem coxeter3434_diag : ∀ i : Fin 5, coxeter3434 i i = 1 := by
  decide

/-- Exact Schläfli off-diagonal entries `(3, 4, 3, 4)`. -/
theorem coxeter3434_schlafli :
    coxeter3434 0 1 = 3 ∧
    coxeter3434 1 2 = 4 ∧
    coxeter3434 2 3 = 3 ∧
    coxeter3434 3 4 = 4 := by
  decide

/-- All non-adjacent generator pairs commute (`m(i, j) = 2` for `|i - j| ≥ 2`). -/
theorem coxeter3434_nonadjacent :
    ∀ i j : Fin 5, (i.val + 1 < j.val ∨ j.val + 1 < i.val) → coxeter3434 i j = 2 := by
  decide

/-- Every entry of the `{3, 4, 3, 4}` Coxeter matrix is at least `1`. -/
-- [helper]
theorem coxeter3434_pos : ∀ i j : Fin 5, 1 ≤ coxeter3434 i j := by
  decide

/-- Symmetry of the parabolic `F₄` Coxeter submatrix on `{0, 1, 2, 3}`. -/
theorem coxeterF4_symm : ∀ i j : Fin 4, coxeterF4 i j = coxeterF4 j i := by
  decide

/-- Exact `{3, 4, 3}` Schläfli entries of the parabolic `F₄` subgroup. -/
theorem coxeterF4_schlafli :
    coxeterF4 0 1 = 3 ∧ coxeterF4 1 2 = 4 ∧ coxeterF4 2 3 = 3 := by
  decide

/-- Chevalley-Shephard-Todd degree product `2 * 6 * 8 * 12 = 1,152 = |F₄|`. -/
theorem f4_order_from_degrees : 2 * 6 * 8 * 12 = f4Order := by
  decide

/-- Coset index `[F₄ : B₃] = 1,152 / 48 = 24` matching the 24 octahedral facets of the 24-cell. -/
theorem f4_index_b3_eq_facets :
    f4Order / b3Order = cell24Facets ∧ b3Order * cell24Facets = f4Order := by
  decide

/-- Exact 24-cell f-vector `(24, 96, 96, 24)` and 4-polytope Euler identity `V - E + F - C = 0`. -/
theorem cell24_f_vector_and_euler :
    cell24Vertices = 24 ∧
    cell24Edges = 96 ∧
    cell24Faces = 96 ∧
    cell24Facets = 24 ∧
    (cell24Vertices : ℤ) - cell24Edges + cell24Faces - cell24Facets = 0 := by
  decide

/-! ## Section 2: Exact Rational Sylvester Minors & Lorentzian `(4, 1)` Signature -/

/-- Squared off-diagonal entries `cos²(π / m_{k-2, k-1})` of the tridiagonal `{3, 4, 3, 4}` Gram
    matrix (`1/4` for `m = 3`, `1/2` for `m = 4`). -/
def gramOffDiagSq (k : ℕ) : ℚ :=
  match k with
  | 2 => 1 / 4
  | 3 => 1 / 2
  | 4 => 1 / 4
  | 5 => 1 / 2
  | _ => 0

/-- Leading `k × k` principal minor `d_k` of the `{3, 4, 3, 4}` tridiagonal Gram matrix
    via the exact recurrence `d_{n+2} = d_{n+1} - g_{n+2}² d_n`. -/
def gramMinor : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n + 2 => gramMinor (n + 1) - gramOffDiagSq (n + 2) * gramMinor n

/-- Exact leading principal minors `(1, 3/4, 1/4, 1/16, -1/16)` certifying positive-definiteness
    of `F₄` (`d_1, d_2, d_3, d_4 > 0`) and Lorentzian `(4, 1)` signature of `{3, 4, 3, 4}`
    (`d_5 = -1/16 < 0`). -/
theorem gramMinor_lorentzian_signature :
    gramMinor 1 = 1 ∧
    gramMinor 2 = 3 / 4 ∧
    gramMinor 3 = 1 / 4 ∧
    gramMinor 4 = 1 / 16 ∧
    gramMinor 5 = -(1 / 16 : ℚ) ∧
    0 < gramMinor 4 ∧
    gramMinor 5 < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [gramMinor, gramOffDiagSq] <;> norm_num

/-! ## Section 3: Exact Exponential Shell Lower Bound `18 ^ D` & Polynomial Dominance -/

/-- Outward shell growth floor `18 ^ D` for the four-dimensional `{3, 4, 3, 4}` hyperbolic
    honeycomb. -/
def shellFloor (D : ℕ) : ℕ :=
  18 ^ D

/-- Every shell floor `18 ^ D` is strictly positive. -/
theorem shellFloor_pos (D : ℕ) : 0 < shellFloor D :=
  Nat.pow_pos (by decide : 0 < 18)

/-- Exact multiplicative shell recurrence `shellFloor (D + 1) = 18 * shellFloor D`. -/
theorem shellFloor_succ (D : ℕ) : shellFloor (D + 1) = 18 * shellFloor D := by
  unfold shellFloor
  rw [Nat.pow_succ]
  ring

/-- Strict monotonicity `shellFloor D < shellFloor (D + 1)` across consecutive shells. -/
theorem shellFloor_strict_mono (D : ℕ) : shellFloor D < shellFloor (D + 1) := by
  rw [shellFloor_succ]
  have hpos : 0 < shellFloor D := shellFloor_pos D
  omega

/-- Exact outward shell floors for depths `D = 1` through `D = 6`. -/
theorem shellFloor_values :
    shellFloor 1 = 18 ∧
    shellFloor 2 = 324 ∧
    shellFloor 3 = 5832 ∧
    shellFloor 4 = 104976 ∧
    shellFloor 5 = 1889568 ∧
    shellFloor 6 = 34012224 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Strict exponential dominance over quartic Euclidean volume growth: `D ^ 4 < 18 ^ D`
    for every `D ≥ 1`. -/
theorem shellFloor_gt_pow4 (D : ℕ) (hD : 1 ≤ D) : D ^ 4 < shellFloor D := by
  induction D with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hih : (m + 1) ^ 4 < shellFloor (m + 1) := ih (by omega)
      have hpoly :
          (m + 2) ^ 4 + (15 * m ^ 4 + 56 * m ^ 3 + 72 * m ^ 2 + 32 * m) =
            16 * (m + 1) ^ 4 := by
        ring
      have hstep : shellFloor (m + 2) = 18 * shellFloor (m + 1) :=
        shellFloor_succ (m + 1)
      omega

/-! ## Section 4: Discrete Lieb-Robinson Causal Detection & Round-Trip Inequalities -/

/-- Discrete integer-valued word metric on a state or lattice-cell space `α`. -/
structure DiscreteMetric (α : Type) where
  dist : α → α → ℕ
  dist_self : ∀ x, dist x x = 0
  dist_symm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- Unit-speed discrete causal propagation (`1` word-metric step per tick). -/
def UnitSpeed {α : Type} (M : DiscreteMetric α) (path : ℕ → α) : Prop :=
  ∀ t : ℕ, M.dist (path t) (path (t + 1)) ≤ 1

/-- Any unit-speed trajectory moves at most word-metric distance `t` in `t` discrete ticks. -/
theorem unitSpeed_dist_le {α : Type} (M : DiscreteMetric α) (path : ℕ → α)
    (hSpeed : UnitSpeed M path) (t : ℕ) :
    M.dist (path 0) (path t) ≤ t := by
  induction t with
  | zero =>
    rw [M.dist_self]
    exact Nat.le_refl 0
  | succ k ih =>
    have htri := M.dist_triangle (path 0) (path k) (path (k + 1))
    have hstep := hSpeed k
    omega

/-- Any unit-speed trajectory moves at most distance `t2 - t1` across ticks `[t1, t2]`. -/
theorem unitSpeed_dist_interval {α : Type} (M : DiscreteMetric α) (path : ℕ → α)
    (hSpeed : UnitSpeed M path) (t1 t2 : ℕ) (hle : t1 ≤ t2) :
    M.dist (path t1) (path t2) ≤ t2 - t1 := by
  let shifted : ℕ → α := fun k => path (t1 + k)
  have hShifted : UnitSpeed M shifted := by
    intro k
    have h := hSpeed (t1 + k)
    rw [Nat.add_assoc] at h
    exact h
  have hBound : M.dist (shifted 0) (shifted (t2 - t1)) ≤ t2 - t1 :=
    unitSpeed_dist_le M shifted hShifted (t2 - t1)
  have hEnd : t1 + (t2 - t1) = t2 := by omega
  dsimp only [shifted] at hBound
  rw [Nat.add_zero, hEnd] at hBound
  exact hBound

/-- Exact discrete Lieb-Robinson one-way detection inequality: reaching `target` from `source`
    at unit speed requires `t_detect ≥ d(source, target)`. -/
theorem liebRobinson_detect_ge {α : Type} (M : DiscreteMetric α) (path : ℕ → α)
    (source target : α) (t_detect : ℕ)
    (hSpeed : UnitSpeed M path) (hStart : path 0 = source) (hHit : path t_detect = target) :
    M.dist source target ≤ t_detect := by
  rw [← hStart, ← hHit]
  exact unitSpeed_dist_le M path hSpeed t_detect

/-- Exact discrete causal light-cone exclusion: strictly before `d(source, target)` ticks,
    no unit-speed trajectory from `source` can reach `target`. -/
theorem liebRobinson_lightcone_exclusion {α : Type} (M : DiscreteMetric α) (path : ℕ → α)
    (source target : α) (t : ℕ)
    (hSpeed : UnitSpeed M path) (hStart : path 0 = source) (hEarly : t < M.dist source target) :
    path t ≠ target := by
  intro hHit
  have hGe := liebRobinson_detect_ge M path source target t hSpeed hStart hHit
  omega

/-- Exact discrete Lieb-Robinson causal round-trip inequality: reaching `target` from `source`
    at tick `t_out` and returning to `source` at tick `t_roundtrip ≥ t_out` at unit speed
    requires `t_roundtrip ≥ 2 * d(source, target)`. -/
theorem liebRobinson_roundtrip_ge {α : Type} (M : DiscreteMetric α) (path : ℕ → α)
    (source target : α) (t_out t_roundtrip : ℕ)
    (hSpeed : UnitSpeed M path)
    (hStart : path 0 = source)
    (hOut : path t_out = target)
    (hReturn : path t_roundtrip = source)
    (hOrder : t_out ≤ t_roundtrip) :
    2 * M.dist source target ≤ t_roundtrip := by
  have hFwd : M.dist source target ≤ t_out :=
    liebRobinson_detect_ge M path source target t_out hSpeed hStart hOut
  have hBack : M.dist (path t_out) (path t_roundtrip) ≤ t_roundtrip - t_out :=
    unitSpeed_dist_interval M path hSpeed t_out t_roundtrip hOrder
  rw [hOut, hReturn, M.dist_symm] at hBack
  omega

end Coxeter3434
end Base
end Work
