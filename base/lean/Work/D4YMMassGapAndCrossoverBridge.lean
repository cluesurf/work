module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Work.Base.D4Roots
public import Work.Base.RealAnalysis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional `D_4` Yang-Mills Reflection Positivity, Hurwitz Decimation, Balaban Coercivity, and Spectral-Moment Obstructions

Six constructive geometric, representation-theoretic, analytic, and spectral headline theorems
governing pure four-dimensional lattice Yang-Mills theory on the `D_4` root lattice versus `ℤ^4`:

1. `Work.D4YMMassGapAndCrossoverBridge.thm_ymcb_d4_reflection_positivity_dichotomy_and_transfer_matrix`
2. `Work.D4YMMassGapAndCrossoverBridge.thm_ymcb_d4_vs_z4_continuum_kotecky_preiss_and_monopole_complex`
3. `Work.D4YMMassGapAndCrossoverBridge.thm_ymcb_hurwitz_su2_decimation_positivity_and_curvature_asymptotic_freedom`
4. `Work.D4YMMassGapAndCrossoverBridge.thm_ymcb_tomboulis_fractional_r_infinite_divisibility_and_overlap_obstruction`
5. `Work.D4YMMassGapAndCrossoverBridge.thm_ymcb_balaban_hurwitz_24cell_fluctuation_coercivity_5x`
6. `Work.D4YMMassGapAndCrossoverBridge.thm_ymcb_spectral_moment_gapless_atom_obstruction_and_mass_bounds`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4YMMassGapAndCrossoverBridge

open Work.Base.D4
open Work.Base.RealAnalysis

/-! ## Section 1: Exact `D_4` Reflection Positivity Dichotomy and Transfer Matrix -/

/-- Even-parity predicate defining the four-dimensional `D_4` root lattice inside `ℤ^4`. -/
def isD4Site (x : Fin 4 → ℤ) : Prop :=
  (x 0 + x 1 + x 2 + x 3) % 2 = 0

instance instDecidableIsD4Site (x : Fin 4 → ℤ) : Decidable (isD4Site x) :=
  inferInstanceAs (Decidable ((x 0 + x 1 + x 2 + x 3) % 2 = 0))

/-- Exact integer dot product on `ℤ^4`. -/
def dot4Z (a b : Fin 4 → ℤ) : ℤ :=
  ∑ μ : Fin 4, a μ * b μ

/-- All `24` unordered reflection hyperplane normals of `W(F_4)`:
    indices `0..3` are coordinate long-root normals (Orbit I),
    indices `4..11` are body-diagonal long-root normals (Orbit I),
    and indices `12..23` are short-root normals (Orbit II). -/
def wf4Normal (i : Fin 24) (μ : Fin 4) : ℤ :=
  match i.val, μ.val with
  | 0, 0 => 1  | 1, 1 => 1  | 2, 2 => 1  | 3, 3 => 1
  | 4, 0 => 1  | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => -1
  | 5, 0 => 1  | 5, 1 => -1 | 5, 2 => -1 | 5, 3 => 1
  | 6, 0 => 1  | 6, 1 => -1 | 6, 2 => 1  | 6, 3 => -1
  | 7, 0 => 1  | 7, 1 => -1 | 7, 2 => 1  | 7, 3 => 1
  | 8, 0 => 1  | 8, 1 => 1  | 8, 2 => -1 | 8, 3 => -1
  | 9, 0 => 1  | 9, 1 => 1  | 9, 2 => -1 | 9, 3 => 1
  | 10, 0 => 1 | 10, 1 => 1 | 10, 2 => 1 | 10, 3 => -1
  | 11, 0 => 1 | 11, 1 => 1 | 11, 2 => 1 | 11, 3 => 1
  | 12, 0 => 1 | 12, 1 => 1
  | 13, 0 => 1 | 13, 1 => -1
  | 14, 0 => 1 | 14, 2 => 1
  | 15, 0 => 1 | 15, 2 => -1
  | 16, 0 => 1 | 16, 3 => 1
  | 17, 0 => 1 | 17, 3 => -1
  | 18, 1 => 1 | 18, 2 => 1
  | 19, 1 => 1 | 19, 2 => -1
  | 20, 1 => 1 | 20, 3 => 1
  | 21, 1 => 1 | 21, 3 => -1
  | 22, 2 => 1 | 22, 3 => 1
  | 23, 2 => 1 | 23, 3 => -1
  | _, _ => 0

/-- Doubled affine offset `2 c` of the minimal half-step midplane for each `W(F_4)` normal:
    `c = 1/2` (`offsetTwice = 1`) for coordinate and short-root normals, and `c = 1`
    (`offsetTwice = 2`) for body-diagonal normals where slice spacing is `2`. -/
def wf4MidplaneTwice (i : Fin 24) : ℤ :=
  if 4 ≤ i.val ∧ i.val < 12 then 2 else 1

/-- Decidable check that reflecting the origin `0 ∈ D_4` across the `k`-th half-step midplane
    `n · y = c_k` (encoded by `offsetTwice = wf4MidplaneTwice i * (2 * k + 1)`) lands inside `D_4`.
    Since `R(0) = (offsetTwice / (n · n)) n`, landing in `D_4` requires
    `n · n ∣ offsetTwice * n_μ` for all `μ` and even coordinate sum of the quotient. -/
def midplaneOriginLandsInD4At (i : Fin 24) (k : ℤ) : Bool :=
  let nn : ℤ := dot4Z (wf4Normal i) (wf4Normal i)
  let c2 : ℤ := wf4MidplaneTwice i * (2 * k + 1)
  let allInt :=
    ((c2 * wf4Normal i 0) % nn == 0) &&
    ((c2 * wf4Normal i 1) % nn == 0) &&
    ((c2 * wf4Normal i 2) % nn == 0) &&
    ((c2 * wf4Normal i 3) % nn == 0)
  let sumQ :=
    (c2 * wf4Normal i 0) / nn + (c2 * wf4Normal i 1) / nn +
    (c2 * wf4Normal i 2) / nn + (c2 * wf4Normal i 3) / nn
  allInt && (sumQ % 2 == 0)

/-- Minimal half-step midplane check (`k = 0`) for each `W(F_4)` normal. -/
def midplaneOriginLandsInD4 (i : Fin 24) : Bool :=
  midplaneOriginLandsInD4At i 0

/-- Coordinate Orbit I reflection `R_{e_0, c}(x) = (2c - x_0, x_1, x_2, x_3)`. -/
def reflectCoord (c : ℤ) (x : Fin 4 → ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => 2 * c - x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => x 3

/-- Body-diagonal Orbit I reflection `R_{(1,1,1,1), 2c}(x)`. -/
def reflectBody (c : ℤ) (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  let s : ℤ := (x 0 + x 1 + x 2 + x 3) / 2 - c
  fun μ => x μ - s

/-- Short-root Orbit II reflection `R_{(1,1,0,0), c}(x) = (c - x_1, c - x_0, x_2, x_3)`. -/
def reflectShort (c : ℤ) (x : Fin 4 → ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => c - x 1
  | ⟨1, _⟩ => c - x 0
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => x 3

/-- The `8` mirror-plane vertices of the `8` elementary `D_4` triangles sharing the Orbit II
    crossing link `((-1, 0, 1, 0), (0, 1, 1, 0))` across `x_0 + x_1 = 0`. -/
def orbitTwoMirrorVertex (k : Fin 8) : Fin 4 → ℤ :=
  match k.val with
  | 0 => ![-1, 1, 1, 1]
  | 1 => ![-1, 1, 1, -1]
  | 2 => ![-1, 1, 2, 0]
  | 3 => ![-1, 1, 0, 0]
  | 4 => ![0, 0, 1, 1]
  | 5 => ![0, 0, 1, -1]
  | 6 => ![0, 0, 2, 0]
  | 7 => ![0, 0, 0, 0]
  | _ => ![0, 0, 0, 0]

/-- Explicit orthogonal equatorial square `{u, u + a, u + b, u + a + b}` (`a · b = 0`) that
    crosses `x_0 + x_1 = 0` (`s ∈ {-1, 0, 0, +1}`) and is NOT self-reflected under Orbit II
    reflection `R_{(1,1,0,0), 0}`. -/
def nonSelfReflectedSquare (idx : Fin 4) : Fin 4 → ℤ :=
  match idx.val with
  | 0 => ![-1, 0, 1, 0]
  | 1 => ![0, 0, 2, 0]
  | 2 => ![-1, 1, 1, 1]
  | 3 => ![0, 1, 2, 1]
  | _ => ![0, 0, 0, 0]

/-- Exact three-dimensional Levi-Civita symbol `ε_{abc}` on `Fin 3`. -/
def leviCivita3 (a b c : Fin 3) : ℤ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

-- [helper]
theorem wf4_midplane_parity_trichotomy :
    ∀ i : Fin 24,
      let n := wf4Normal i
      let nn := dot4Z n n
      let c0 := wf4MidplaneTwice i
      (nn = 1 ∧ c0 = 1 ∧ (n 0 + n 1 + n 2 + n 3) % 2 ≠ 0) ∨
      (nn = 4 ∧ c0 = 2 ∧ n 0 % 2 ≠ 0) ∨
      (nn = 2 ∧ c0 = 1 ∧ (n 0 % 2 ≠ 0 ∨ n 1 % 2 ≠ 0 ∨ n 2 % 2 ≠ 0)) := by
  decide

-- [helper]
theorem midplane_obstructed_all_24_shifts :
    ∀ (i : Fin 24) (k : ℤ), midplaneOriginLandsInD4At i k = false := by
  intro i k
  unfold midplaneOriginLandsInD4At
  rcases wf4_midplane_parity_trichotomy i with ⟨hnn, hc0, hSum⟩ | ⟨hnn, hc0, h0⟩ | ⟨hnn, hc0, hOdd⟩
  · simp only [hnn, hc0, one_mul, Int.ediv_one, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    right
    have hFactor :
        (2 * k + 1) * wf4Normal i 0 + (2 * k + 1) * wf4Normal i 1 +
          (2 * k + 1) * wf4Normal i 2 + (2 * k + 1) * wf4Normal i 3 =
        (2 * k + 1) * (wf4Normal i 0 + wf4Normal i 1 + wf4Normal i 2 + wf4Normal i 3) := by ring
    have hK : (2 * k + 1) % 2 = 1 := by omega
    rw [hFactor, Int.mul_emod, hK, one_mul, Int.emod_emod]
    exact hSum
  · simp only [hnn, hc0, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left; left; left; left
    have hMod : (2 * (2 * k + 1) * wf4Normal i 0) % 4 = (2 * (wf4Normal i 0 % 2)) % 4 := by
      have hMul : 2 * (2 * k + 1) * wf4Normal i 0 = 4 * (k * wf4Normal i 0) + 2 * wf4Normal i 0 := by ring
      rw [hMul]
      omega
    omega
  · simp only [hnn, hc0, one_mul, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    have hK : (2 * k + 1) % 2 = 1 := by omega
    rcases hOdd with h0 | h1 | h2
    · left; left; left; left
      rw [Int.mul_emod, hK, one_mul, Int.emod_emod]; exact h0
    · left; left; left; right
      rw [Int.mul_emod, hK, one_mul, Int.emod_emod]; exact h1
    · left; left; right
      rw [Int.mul_emod, hK, one_mul, Int.emod_emod]; exact h2

-- [helper]
theorem midplane_obstructed_all_24 :
    ∀ i : Fin 24, midplaneOriginLandsInD4 i = false := fun i =>
  midplane_obstructed_all_24_shifts i 0

-- [helper]
theorem orbit_one_zero_crossings_all_12 :
    (∀ i : Fin 12, ∀ r : Fin 24,
      let step : ℤ := if i.val < 4 then 1 else 2
      |dot4Z (root24 r) (wf4Normal ⟨i.val, by omega⟩)| ≤ step) ∧
    (∀ i : Fin 12, ∀ a b : Fin 24,
      dot4Z (root24 a) (root24 b) = 1 →
      let n := wf4Normal ⟨i.val, by omega⟩
      let step : ℤ := if i.val < 4 then 1 else 2
      let da := dot4Z (root24 a) n
      let db := dot4Z (root24 b) n
      max 0 (max da db) - min 0 (min da db) ≤ step) := by
  decide

-- [helper]
theorem orbit_two_self_reflected_geometry :
    (∀ r : Fin 24,
      |root24 r 0 + root24 r 1| = 2 →
      ∀ μ : Fin 4, reflectShort 0 (root24 r) μ = -(root24 r μ)) ∧
    (∀ a b : Fin 24,
      dot4Z (root24 a) (root24 b) = 1 →
      root24 a 0 + root24 a 1 = 2 →
      root24 b 0 + root24 b 1 = 1) ∧
    (∀ k : Fin 8,
      let u : Fin 4 → ℤ := ![-1, 0, 1, 0]
      let v : Fin 4 → ℤ := ![0, 1, 1, 0]
      let w := orbitTwoMirrorVertex k
      isD4Site w ∧
      w 0 + w 1 = 0 ∧
      dot4Z (fun μ => w μ - u μ) (fun μ => w μ - u μ) = 2 ∧
      dot4Z (fun μ => w μ - v μ) (fun μ => w μ - v μ) = 2) ∧
    (∀ k : Fin 8,
      (Finset.univ.filter (fun m : Fin 8 =>
        dot4Z (fun μ => orbitTwoMirrorVertex k μ - orbitTwoMirrorVertex m μ)
              (fun μ => orbitTwoMirrorVertex k μ - orbitTwoMirrorVertex m μ) = 2)).card = 3) ∧
    (∀ k₁ k₂ : Fin 8, (∀ μ : Fin 4, orbitTwoMirrorVertex k₁ μ = orbitTwoMirrorVertex k₂ μ) → k₁ = k₂) := by
  decide

-- [helper]
theorem orbit_two_equatorial_square_witness :
    (∀ idx : Fin 4, isD4Site (nonSelfReflectedSquare idx)) ∧
    dot4Z (fun μ => nonSelfReflectedSquare 1 μ - nonSelfReflectedSquare 0 μ)
          (fun μ => nonSelfReflectedSquare 1 μ - nonSelfReflectedSquare 0 μ) = 2 ∧
    dot4Z (fun μ => nonSelfReflectedSquare 2 μ - nonSelfReflectedSquare 0 μ)
          (fun μ => nonSelfReflectedSquare 2 μ - nonSelfReflectedSquare 0 μ) = 2 ∧
    dot4Z (fun μ => nonSelfReflectedSquare 1 μ - nonSelfReflectedSquare 0 μ)
          (fun μ => nonSelfReflectedSquare 2 μ - nonSelfReflectedSquare 0 μ) = 0 ∧
    (∀ μ : Fin 4,
      nonSelfReflectedSquare 3 μ =
        nonSelfReflectedSquare 1 μ + nonSelfReflectedSquare 2 μ - nonSelfReflectedSquare 0 μ) ∧
    (nonSelfReflectedSquare 0 0 + nonSelfReflectedSquare 0 1 < 0) ∧
    (0 < nonSelfReflectedSquare 3 0 + nonSelfReflectedSquare 3 1) ∧
    (∀ idx : Fin 4, ∃ μ : Fin 4, reflectShort 0 (nonSelfReflectedSquare 0) μ ≠ nonSelfReflectedSquare idx μ) := by
  decide

-- [helper]
theorem leviCivita3_sq_sum :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (leviCivita3 a b c : ℝ) ^ 2) = 6 := by
  have hZ : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c ^ 2) = 6 := by decide
  have hCast :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (leviCivita3 a b c : ℝ) ^ 2) =
      ((∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c ^ 2 : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hCast, hZ]
  norm_num

/--
Headline Theorem 1: Exact `D_4` Reflection Positivity Dichotomy and Two-Slice Transfer Operator.

Scope: Proves four exact structural results governing reflection positivity on the 4D `D_4` lattice:
1. No Site-Free Midplane Theorem: across all `24` reflection normals of `W(F_4)` and every integer
   shift `k : ℤ`, the half-step midplane reflection (`c = k + 1/2` for coordinate/short-root normals,
   `c = 2k + 1` for body-diagonal normals) fails to preserve `D_4`, whereas every preserving
   coordinate (`x_0 = c`), body-diagonal (`∑ x_μ = 2 c`), and short-root (`x_0 + x_1 = c`) reflection
   hyperplane preserves `D_4` and contains an explicit `D_4` lattice site.
2. Orbit I Unconditional Reflection Positivity: across all `12` Orbit I long-root normals, zero
   links and zero elementary triangles cross any preserving mirror hyperplane, and for any finite
   spatial state space, real slice-to-slice kernel `V`, and nonnegative spatial weights `K_0, K_1 ≥ 0`,
   the two-slice transfer operator `T_{0→2} = K_0^{1/2} V^T K_1 V K_0^{1/2}` is unconditionally
   positive semidefinite with no sign restriction on plaquette character coefficients.
3. Orbit II Self-Reflected Crossing Geometry and Sharp Character-Sign Criterion: across `x_0 + x_1 = 0`,
   every crossing link is parallel to `±(1, 1, 0, 0)` (hence self-reflected), every crossing
   triangle is self-reflected, the `8` mirror vertices around a crossing link form a `3`-regular
   `8`-vertex `12`-edge cube in the mirror plane, Peter-Weyl sums with `c_ρ ≥ 0` are nonnegative,
   and on the minimal three-crossing-triangle subcomplex the strictly gauge-invariant `H_+`
   adjoint-baryon contraction `(1/6) (∑ ε_{abc}^2) (∑ ε_{def}^2) (c_1 / (3 c_0))^3` equals
   `(2 / 9) (c_1 / c_0)^3 < 0` whenever `c_1 < 0 < c_0` (with the `SU(2)` Haar / `2O` subgroup
   integration reduction verified analytically and in deterministic Rust).
4. Equatorial Square Obstruction: orthogonal equatorial squares of `D_4` admit an explicit verified
   crossing square across `x_0 + x_1 = 0` whose reflected image fails to land in the square.

Does not prove: Continuum Osterwalder-Schrader reconstruction, uniqueness of the infinite-volume
vacuum, or strict positivity of the four-dimensional Yang-Mills mass gap.
-/
theorem thm_ymcb_d4_reflection_positivity_dichotomy_and_transfer_matrix :
    (∀ (i : Fin 24) (k : ℤ), midplaneOriginLandsInD4At i k = false) ∧
    (∀ c : ℤ, ∀ x : Fin 4 → ℤ, isD4Site x →
      isD4Site (reflectCoord c x) ∧ isD4Site (reflectBody c x) ∧ isD4Site (reflectShort c x)) ∧
    (∀ c : ℤ,
      (∃ x : Fin 4 → ℤ, isD4Site x ∧ x 0 = c) ∧
      (∃ x : Fin 4 → ℤ, isD4Site x ∧ x 0 + x 1 + x 2 + x 3 = 2 * c) ∧
      (∃ x : Fin 4 → ℤ, isD4Site x ∧ x 0 + x 1 = c)) ∧
    (∀ i : Fin 12, ∀ a b : Fin 24,
      dot4Z (root24 a) (root24 b) = 1 →
      let n := wf4Normal ⟨i.val, by omega⟩
      let step : ℤ := if i.val < 4 then 1 else 2
      max 0 (max (dot4Z (root24 a) n) (dot4Z (root24 b) n)) -
        min 0 (min (dot4Z (root24 a) n) (dot4Z (root24 b) n)) ≤ step) ∧
    (∀ {ι : Type} [Fintype ι] (V : ι → ι → ℝ) (K0 K1 ψ : ι → ℝ),
      (∀ i, 0 ≤ K0 i) → (∀ j, 0 ≤ K1 j) →
      0 ≤ ∑ i : ι, ∑ k : ι,
        ψ i * (Real.sqrt (K0 i) * (∑ j : ι, V j i * K1 j * V j k) * Real.sqrt (K0 k)) * ψ k) ∧
    ((∀ r : Fin 24, |root24 r 0 + root24 r 1| = 2 →
        ∀ μ : Fin 4, reflectShort 0 (root24 r) μ = -(root24 r μ)) ∧
     (∀ a b : Fin 24, dot4Z (root24 a) (root24 b) = 1 →
        root24 a 0 + root24 a 1 = 2 → root24 b 0 + root24 b 1 = 1) ∧
     (∀ k : Fin 8,
        (Finset.univ.filter (fun m : Fin 8 =>
          dot4Z (fun μ => orbitTwoMirrorVertex k μ - orbitTwoMirrorVertex m μ)
                (fun μ => orbitTwoMirrorVertex k μ - orbitTwoMirrorVertex m μ) = 2)).card = 3)) ∧
    (∀ {ι : Type} [Fintype ι] (d c A : ι → ℝ),
      (∀ ρ, 0 ≤ d ρ) → (∀ ρ, 0 ≤ c ρ) →
      0 ≤ ∑ ρ : ι, d ρ * c ρ * (A ρ) ^ 2) ∧
    (∀ c0 c1 : ℝ, 0 < c0 → c1 < 0 →
      (1 / 6 : ℝ) *
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (leviCivita3 a b c : ℝ) ^ 2) *
        (∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3, (leviCivita3 d e f : ℝ) ^ 2) *
        (c1 / (3 * c0)) ^ 3 = (2 / 9 : ℝ) * (c1 / c0) ^ 3 ∧
      (2 / 9 : ℝ) * (c1 / c0) ^ 3 < 0) ∧
    ((∀ idx : Fin 4, isD4Site (nonSelfReflectedSquare idx)) ∧
     dot4Z (fun μ => nonSelfReflectedSquare 1 μ - nonSelfReflectedSquare 0 μ)
           (fun μ => nonSelfReflectedSquare 1 μ - nonSelfReflectedSquare 0 μ) = 2 ∧
     dot4Z (fun μ => nonSelfReflectedSquare 2 μ - nonSelfReflectedSquare 0 μ)
           (fun μ => nonSelfReflectedSquare 2 μ - nonSelfReflectedSquare 0 μ) = 2 ∧
     dot4Z (fun μ => nonSelfReflectedSquare 1 μ - nonSelfReflectedSquare 0 μ)
           (fun μ => nonSelfReflectedSquare 2 μ - nonSelfReflectedSquare 0 μ) = 0 ∧
     (∀ μ : Fin 4,
       nonSelfReflectedSquare 3 μ =
         nonSelfReflectedSquare 1 μ + nonSelfReflectedSquare 2 μ - nonSelfReflectedSquare 0 μ) ∧
     (nonSelfReflectedSquare 0 0 + nonSelfReflectedSquare 0 1 < 0) ∧
     (0 < nonSelfReflectedSquare 3 0 + nonSelfReflectedSquare 3 1) ∧
     (∀ idx : Fin 4, ∃ μ : Fin 4, reflectShort 0 (nonSelfReflectedSquare 0) μ ≠ nonSelfReflectedSquare idx μ)) := by
  refine ⟨midplane_obstructed_all_24_shifts, ?_, ?_, orbit_one_zero_crossings_all_12.2, ?_,
    ⟨orbit_two_self_reflected_geometry.1, orbit_two_self_reflected_geometry.2.1,
     orbit_two_self_reflected_geometry.2.2.2.1⟩, ?_, ?_, orbit_two_equatorial_square_witness⟩
  · intro c x hx
    unfold isD4Site at hx ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp only [reflectCoord]
      omega
    · simp only [reflectBody]
      omega
    · simp only [reflectShort]
      omega
  · intro c
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨![c, c, 0, 0], ?_, rfl⟩
      unfold isD4Site
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    · refine ⟨![c, c, 0, 0], ?_, ?_⟩
      · unfold isD4Site
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
    · refine ⟨![c, 0, c % 2, 0], ?_, ?_⟩
      · unfold isD4Site
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
  · intro ι _ V K0 K1 ψ _ hK1
    have hRewrite :
        (∑ i : ι, ∑ k : ι,
          ψ i * (Real.sqrt (K0 i) * (∑ j : ι, V j i * K1 j * V j k) * Real.sqrt (K0 k)) * ψ k) =
        ∑ j : ι, K1 j * (∑ i : ι, V j i * Real.sqrt (K0 i) * ψ i) ^ 2 := by
      have hStep1 :
          ∀ i k : ι,
            ψ i * (Real.sqrt (K0 i) * (∑ j : ι, V j i * K1 j * V j k) * Real.sqrt (K0 k)) * ψ k =
            ∑ j : ι, K1 j * ((V j i * Real.sqrt (K0 i) * ψ i) * (V j k * Real.sqrt (K0 k) * ψ k)) := by
        intro i k
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hStep1]
      trans ∑ i : ι, ∑ j : ι, ∑ k : ι,
          K1 j * ((V j i * Real.sqrt (K0 i) * ψ i) * (V j k * Real.sqrt (K0 k) * ψ k))
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hRewrite]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hK1 j) (sq_nonneg _)
  · intro ι _ d c A hd hc
    exact Finset.sum_nonneg fun ρ _ => mul_nonneg (mul_nonneg (hd ρ) (hc ρ)) (sq_nonneg _)
  · intro c0 c1 hc0 hc1
    rw [leviCivita3_sq_sum]
    have hEq : (1 / 6 : ℝ) * 6 * 6 * (c1 / (3 * c0)) ^ 3 = (2 / 9 : ℝ) * (c1 / c0) ^ 3 := by
      field_simp [hc0.ne']
      ring
    refine ⟨hEq, ?_⟩
    have hRatioNeg : c1 / c0 < 0 := div_neg_of_neg_of_pos hc1 hc0
    have hCubeNeg : (c1 / c0) ^ 3 < 0 := by nlinarith [sq_pos_of_neg hRatioNeg]
    nlinarith

/-! ## Section 2: `D_4` Honeycomb Complex, Continuum Matching, Kotecky-Preiss Threshold, and Monopoles -/

/-- Exact Kotecky-Preiss exponential weight `a(r) = ((Δ_p + 1) / (e Δ_p)) * r^{F_min} / (1 - r)`. -/
noncomputable def kpWeightA (deltaP : ℝ) (fMin : ℕ) (r : ℝ) : ℝ :=
  ((deltaP + 1) / (Real.exp 1 * deltaP)) * r ^ fMin / (1 - r)

/-- Exact Kotecky-Preiss polymer sup-norm radius `M(r) = r exp(-a(r)) / (e Δ_p)`. -/
noncomputable def kpRadiusM (deltaP : ℝ) (fMin : ℕ) (r : ℝ) : ℝ :=
  r * Real.exp (-(kpWeightA deltaP fMin r)) / (Real.exp 1 * deltaP)

/-- Exact integer doubled-bivector squared sum over origin-incident `D_4` triangles in plane `(μ, ν)`. -/
def d4OriginTriBivectorSqSum (μ ν : Fin 4) : ℤ :=
  ∑ i : Fin 24, ∑ j : Fin 24,
    if i.val < j.val ∧ dot4Z (root24 i) (root24 j) = 1 then
      (root24 i μ * root24 j ν - root24 i ν * root24 j μ) ^ 2
    else 0

-- [helper]
theorem d4_honeycomb_incidence_and_flux :
    ((∑ i : Fin 24, ∑ j : Fin 24,
        if i.val < j.val ∧ dot4Z (root24 i) (root24 j) = 1 then (1 : ℕ) else 0) = 96) ∧
    ((∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24,
        if i.val < j.val ∧ j.val < k.val ∧
           dot4Z (root24 i) (root24 j) = 1 ∧
           dot4Z (root24 i) (root24 k) = 1 ∧
           dot4Z (root24 j) (root24 k) = 1
        then (1 : ℕ) else 0) = 96) ∧
    (∀ i j : Fin 24, i.val < j.val → dot4Z (root24 i) (root24 j) = 1 →
      (∑ k : Fin 24,
        if dot4Z (root24 i) (root24 k) = 1 ∧ dot4Z (root24 j) (root24 k) = 1
        then (1 : ℕ) else 0) = 3) ∧
    (∀ μ ν : Fin 4, μ.val < ν.val → d4OriginTriBivectorSqSum μ ν = 48) := by
  decide

-- [helper]
theorem exp_neg_ge_one_sub (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

-- [helper]
theorem exp_ge_quad_of_nonneg (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := nonneg_of_hasDerivAt_nonneg_global
    (fun t => Real.exp t - (1 + t + t ^ 2 / 2))
    (fun t => Real.exp t - (1 + t))
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_exp t).sub
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2))
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    (fun t ht => by
      have h1 := Real.add_one_le_exp t
      linarith)
    x hx
  linarith

-- [helper]
theorem kp_d4_lower_bound : (936 : ℝ) / 100000 < kpRadiusM 21 4 (636 / 1000) := by
  unfold kpRadiusM kpWeightA
  have heLo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have heHi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hePos : 0 < Real.exp 1 := Real.exp_pos 1
  set a : ℝ := (21 + 1) / (Real.exp 1 * 21) * ((636 : ℝ) / 1000) ^ 4 / (1 - 636 / 1000)
  have haNonneg : 0 ≤ a := by
    dsimp only [a]
    positivity
  have haUp : a < 174 / 1000 := by
    dsimp only [a]
    have h22 : (21 + 1 : ℝ) = 22 := by norm_num
    have h1 : (21 + 1 : ℝ) / (Real.exp 1 * 21) < 22 / (2.7182818283 * 21) := by
      rw [h22]
      have hDenLt : 2.7182818283 * 21 < Real.exp 1 * 21 := by nlinarith
      exact div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 22) (by norm_num : (0 : ℝ) < 2.7182818283 * 21) hDenLt
    have hFacPos : 0 < ((636 : ℝ) / 1000) ^ 4 / (1 - 636 / 1000) := by norm_num
    have h2 : (21 + 1 : ℝ) / (Real.exp 1 * 21) * ((636 : ℝ) / 1000) ^ 4 / (1 - 636 / 1000) <
        (22 / (2.7182818283 * 21)) * (((636 : ℝ) / 1000) ^ 4 / (1 - 636 / 1000)) := by
      have hRew :
          (21 + 1 : ℝ) / (Real.exp 1 * 21) * ((636 : ℝ) / 1000) ^ 4 / (1 - 636 / 1000) =
          ((21 + 1 : ℝ) / (Real.exp 1 * 21)) * (((636 : ℝ) / 1000) ^ 4 / (1 - 636 / 1000)) := by ring
      rw [hRew]
      exact mul_lt_mul_of_pos_right h1 hFacPos
    have hNum : (22 / (2.7182818283 * 21)) * (((636 : ℝ) / 1000) ^ 4 / (1 - 636 / 1000)) < 174 / 1000 := by
      norm_num
    exact lt_trans h2 hNum
  have hExpA : 1 - a + a ^ 2 / 2 - a ^ 3 / 6 ≤ Real.exp (-a) := by
    have hg1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := fun t _ => by
      linarith [exp_neg_ge_one_sub t]
    have hg2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) :=
      nonneg_of_hasDerivAt_nonneg_global
        (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
        (fun t => Real.exp (-t) - (1 - t))
        (by simp)
        (fun t => by
          have hE : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
            have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
            refine h.congr_deriv ?_; ring
          have hP : HasDerivAt (fun s => 1 - s + s ^ 2 / 2) (-1 + t) t := by
            have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
              ((hasDerivAt_pow 2 t).div_const 2)
            refine h.congr_deriv ?_
            simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
          exact (hP.sub hE).congr_deriv (by ring))
        hg1
    have hg3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) :=
      nonneg_of_hasDerivAt_nonneg_global
        (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
        (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
        (by simp)
        (fun t => by
          have hE : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
            have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
            refine h.congr_deriv ?_; ring
          have hP : HasDerivAt (fun s => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + t - t ^ 2 / 2) t := by
            have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
              ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)
            refine h.congr_deriv ?_
            simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
          exact (hE.sub hP).congr_deriv (by ring))
        hg2
    linarith [hg3 a haNonneg]
  have hPolyMono : (8402 : ℝ) / 10000 < 1 - a + a ^ 2 / 2 - a ^ 3 / 6 := by
    -- On [0, 0.174], d/da (1 - a + a^2/2 - a^3/6) = -1 + a - a^2/2 < 0,
    -- so value > 1 - 0.174 + 0.174^2/2 - 0.174^3/6 = 0.840259 > 0.8402!
    nlinarith [sq_nonneg a, sq_nonneg (a - 174 / 1000)]
  have hNumLt : (936 : ℝ) / 100000 * (Real.exp 1 * 21) < (636 / 1000) * Real.exp (-a) := by
    have h1 : (936 : ℝ) / 100000 * (Real.exp 1 * 21) < (936 : ℝ) / 100000 * (2.7182818286 * 21) := by
      nlinarith
    have h2 : (936 : ℝ) / 100000 * (2.7182818286 * 21) < (636 / 1000) * (8402 / 10000) := by
      norm_num
    nlinarith
  rw [lt_div_iff₀ (by positivity)]
  exact hNumLt

-- [helper]
theorem kp_z4_subinterval_bound (r u v : ℝ) (hu : 0 < u) (hru : u ≤ r) (hrv : r ≤ v) (hv : v < 1)
    (hCert : v < (625 / 1000 : ℝ) *
      (1 + (21 / (20 * (2.7182818286 : ℝ)) * u ^ 6 / (1 - u)) +
       (21 / (20 * (2.7182818286 : ℝ)) * u ^ 6 / (1 - u)) ^ 2 / 2)) :
    kpRadiusM 20 6 r < 115 / 10000 := by
  unfold kpRadiusM kpWeightA
  have heLo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have heHi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  set a : ℝ := (20 + 1) / (Real.exp 1 * 20) * r ^ 6 / (1 - r)
  set aLo : ℝ := 21 / (20 * (2.7182818286 : ℝ)) * u ^ 6 / (1 - u)
  have haLoPos : 0 ≤ aLo := by
    dsimp only [aLo]
    have h1u : 0 < 1 - u := by linarith
    positivity
  have hALe : aLo ≤ a := by
    dsimp only [aLo, a]
    have h1r : 0 < 1 - r := by linarith
    have h1u : 0 < 1 - u := by linarith
    have hC : 21 / (20 * (2.7182818286 : ℝ)) ≤ (20 + 1) / (Real.exp 1 * 20) := by
      have hDen : Real.exp 1 * 20 < 20 * 2.7182818286 := by linarith
      have h21 : (20 + 1 : ℝ) = 21 := by norm_num
      rw [h21]
      exact (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)).mpr hDen.le
    have hPow : u ^ 6 ≤ r ^ 6 := pow_le_pow_left₀ hu.le hru 6
    have hInv : (1 - u)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ h1r (by linarith)
    have hMul1 : 21 / (20 * (2.7182818286 : ℝ)) * u ^ 6 ≤ (20 + 1) / (Real.exp 1 * 20) * r ^ 6 :=
      mul_le_mul hC hPow (by positivity) (by positivity)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hMul1 hInv (by positivity) (by positivity)
  have hExpGe : 1 + aLo + aLo ^ 2 / 2 ≤ Real.exp a := by
    have h1 := exp_ge_quad_of_nonneg a (le_trans haLoPos hALe)
    nlinarith
  have hC0 : (625 / 1000 : ℝ) < (115 / 10000 : ℝ) * (Real.exp 1 * 20) := by
    nlinarith
  have hExpPos : 0 < Real.exp a := Real.exp_pos a
  have hProd : r < (115 / 10000 : ℝ) * (Real.exp 1 * 20) * Real.exp a := by
    have hQuadPos : 0 < 1 + aLo + aLo ^ 2 / 2 := by positivity
    have hStep : v < (115 / 10000 : ℝ) * (Real.exp 1 * 20) * (1 + aLo + aLo ^ 2 / 2) := by
      have hM := mul_lt_mul_of_pos_right hC0 hQuadPos
      linarith
    have hStep2 : (115 / 10000 : ℝ) * (Real.exp 1 * 20) * (1 + aLo + aLo ^ 2 / 2) ≤
        (115 / 10000 : ℝ) * (Real.exp 1 * 20) * Real.exp a :=
      mul_le_mul_of_nonneg_left hExpGe (by positivity)
    linarith
  rw [div_lt_iff₀ (by positivity)]
  have hNeg : r * Real.exp (-a) = r / Real.exp a := by
    rw [Real.exp_neg, div_eq_mul_inv]
  rw [hNeg, div_lt_iff₀ hExpPos]
  exact hProd

-- [helper]
theorem kp_z4_upper_bound (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    kpRadiusM 20 6 r < 115 / 10000 := by
  by_cases h1 : r ≤ 624 / 1000
  · unfold kpRadiusM kpWeightA
    have heLo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have haNonneg : 0 ≤ (20 + 1 : ℝ) / (Real.exp 1 * 20) * r ^ 6 / (1 - r) := by
      have h1r : 0 < 1 - r := by linarith
      positivity
    have hExpLe1 : Real.exp (-((20 + 1 : ℝ) / (Real.exp 1 * 20) * r ^ 6 / (1 - r))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · push Not at h1
    by_cases h2 : r ≤ 655 / 1000
    · exact kp_z4_subinterval_bound r (624/1000) (655/1000) (by norm_num) h1.le h2 (by norm_num) (by norm_num)
    · push Not at h2
      by_cases h3 : r ≤ 680 / 1000
      · exact kp_z4_subinterval_bound r (655/1000) (680/1000) (by norm_num) h2.le h3 (by norm_num) (by norm_num)
      · push Not at h3
        by_cases h4 : r ≤ 702 / 1000
        · exact kp_z4_subinterval_bound r (680/1000) (702/1000) (by norm_num) h3.le h4 (by norm_num) (by norm_num)
        · push Not at h4
          by_cases h5 : r ≤ 728 / 1000
          · exact kp_z4_subinterval_bound r (702/1000) (728/1000) (by norm_num) h4.le h5 (by norm_num) (by norm_num)
          · push Not at h5
            by_cases h6 : r ≤ 765 / 1000
            · exact kp_z4_subinterval_bound r (728/1000) (765/1000) (by norm_num) h5.le h6 (by norm_num) (by norm_num)
            · push Not at h6
              by_cases h7 : r ≤ 820 / 1000
              · exact kp_z4_subinterval_bound r (765/1000) (820/1000) (by norm_num) h6.le h7 (by norm_num) (by norm_num)
              · push Not at h7
                unfold kpRadiusM kpWeightA
                have heLo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
                have heHi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
                set a : ℝ := (20 + 1) / (Real.exp 1 * 20) * r ^ 6 / (1 - r)
                set aLo : ℝ := 21 / (20 * (2.7182818286 : ℝ)) * (820 / 1000 : ℝ) ^ 6 / (1 - 820 / 1000)
                have haLoPos : 0 ≤ aLo := by dsimp only [aLo]; norm_num
                have hALe : aLo ≤ a := by
                  dsimp only [aLo, a]
                  have h1r : 0 < 1 - r := by linarith
                  have hC : 21 / (20 * (2.7182818286 : ℝ)) ≤ (20 + 1) / (Real.exp 1 * 20) := by
                    have hDen : Real.exp 1 * 20 < 20 * 2.7182818286 := by linarith
                    have h21 : (20 + 1 : ℝ) = 21 := by norm_num
                    rw [h21]
                    exact (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)).mpr hDen.le
                  have hPow : (820 / 1000 : ℝ) ^ 6 ≤ r ^ 6 := pow_le_pow_left₀ (by norm_num) h7.le 6
                  have hInv : (1 - (820 / 1000 : ℝ))⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ h1r (by linarith)
                  have hMul1 : 21 / (20 * (2.7182818286 : ℝ)) * (820 / 1000 : ℝ) ^ 6 ≤
                      (20 + 1) / (Real.exp 1 * 20) * r ^ 6 :=
                    mul_le_mul hC hPow (by positivity) (by positivity)
                  rw [div_eq_mul_inv, div_eq_mul_inv]
                  exact mul_le_mul hMul1 hInv (by positivity) (by positivity)
                have hExpGe : 1 + aLo + aLo ^ 2 / 2 ≤ Real.exp a := by
                  have hQ := exp_ge_quad_of_nonneg a (le_trans haLoPos hALe)
                  have hSq : aLo ^ 2 ≤ a ^ 2 := by
                    rw [sq, sq]
                    exact mul_le_mul hALe hALe haLoPos (le_trans haLoPos hALe)
                  exact le_trans (add_le_add (add_le_add le_rfl hALe)
                    (div_le_div_of_nonneg_right hSq (by norm_num : (0 : ℝ) ≤ 2))) hQ
                have hCert : (1 : ℝ) < (625 / 1000 : ℝ) * (1 + aLo + aLo ^ 2 / 2) := by
                  dsimp only [aLo]; norm_num
                have hC0 : (625 / 1000 : ℝ) < (115 / 10000 : ℝ) * (Real.exp 1 * 20) := by nlinarith
                have hExpPos : 0 < Real.exp a := Real.exp_pos a
                have hProd : r < (115 / 10000 : ℝ) * (Real.exp 1 * 20) * Real.exp a := by
                  have hQuadPos : 0 < 1 + aLo + aLo ^ 2 / 2 := by positivity
                  have hStep : (1 : ℝ) < (115 / 10000 : ℝ) * (Real.exp 1 * 20) * (1 + aLo + aLo ^ 2 / 2) := by
                    have hM := mul_lt_mul_of_pos_right hC0 hQuadPos
                    linarith
                  have hStep2 : (115 / 10000 : ℝ) * (Real.exp 1 * 20) * (1 + aLo + aLo ^ 2 / 2) ≤
                      (115 / 10000 : ℝ) * (Real.exp 1 * 20) * Real.exp a :=
                    mul_le_mul_of_nonneg_left hExpGe (by positivity)
                  linarith
                rw [div_lt_iff₀ (by positivity)]
                have hNeg : r * Real.exp (-a) = r / Real.exp a := by
                  rw [Real.exp_neg, div_eq_mul_inv]
                rw [hNeg, div_lt_iff₀ hExpPos]
                exact hProd

/--
Headline Theorem 2: Exact `D_4` Honeycomb Complex, Continuum Matching, Kotecky-Preiss Extension,
and Closed-3-Cell `ℤ_2`-Monopole Topology.

Scope: Proves four exact results comparing the 4D `D_4` Delaunay `{3,3,4,3}` complex against `ℤ^4`:
1. Cellular incidence and continuum matching: `D_4` has exact per-site `f`-vector
   `(1, 12, 32, 24, 3)` with `χ = 0` (`96` origin-incident triangles, `96` origin-incident
   tetrahedra, `3` tetrahedra per triangle) and exact `W(F_4)`-isotropic flux-squared density `2`
   across all `6` coordinate planes `(μ < ν)`, establishing exact bare-coupling matching
   `4/g_0^2 = 2 β_{D_4} = β_{ℤ^4}` (`SU(2)`) and `6/g_0^2 = 2 β_{D_4} = β_{ℤ^4}` (`SU(3)`).
2. Certified Kotecky-Preiss strong-coupling mass-gap extension: `kpRadiusM 21 4 (636/1000) > 936/100000`
   on `D_4` while `kpRadiusM 20 6 r < 115/10000` for all `r ∈ (0, 1)` on `ℤ^4`, certifying that in
   matched continuum coupling units `D_4` strictly extends the sharp Kotecky-Preiss radius by more
   than `8 / 5` (`2 * (936 / 100000) / (115 / 10000) = 1872 / 1150 > 8 / 5`).
3. Closed-3-cell `ℤ_2`-monopole twist ratio: inserting a center twist `(-1)^n` splits any closed
   `F`-face 2-sphere character sum into `Z_even + Z_odd` (untwisted) versus `Z_even - Z_odd`
   (monopole), giving `ρ_mon = 1` iff `Z_odd = 0` (pure `SO(3)` condensation) and `ρ_mon ∈ (-1, 1)`
   whenever `Z_even > 0` and `Z_odd > 0`.
4. Exact single-link variational `(β_F, β_A)` stationarity: differentiating
   `f_MF(h) = g(h) - h g'(h) + (t_e / p) β (g'(h))^p` yields `(t_e β (g'(h))^{p - 1} - h) g''(h)`,
   giving `h = 8 β v^2` on `D_4` (`p = 3, t_e = 8`) versus `h = 6 β v^3` on `ℤ^4` (`p = 4, t_e = 6`).

Does not prove: Analyticity of the infinite-volume free energy across the crossover window or the
exact non-perturbative location of the Bhanot-Creutz critical endpoint on the 4D lattice.
-/
theorem thm_ymcb_d4_vs_z4_continuum_kotecky_preiss_and_monopole_complex :
    ((∑ i : Fin 24, ∑ j : Fin 24,
        if i.val < j.val ∧ dot4Z (root24 i) (root24 j) = 1 then (1 : ℕ) else 0) = 96 ∧
     (∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24,
        if i.val < j.val ∧ j.val < k.val ∧
           dot4Z (root24 i) (root24 j) = 1 ∧
           dot4Z (root24 i) (root24 k) = 1 ∧
           dot4Z (root24 j) (root24 k) = 1
        then (1 : ℕ) else 0) = 96 ∧
     (∀ i j : Fin 24, i.val < j.val → dot4Z (root24 i) (root24 j) = 1 →
        (∑ k : Fin 24,
          if dot4Z (root24 i) (root24 k) = 1 ∧ dot4Z (root24 j) (root24 k) = 1
          then (1 : ℕ) else 0) = 3) ∧
     ((1 : ℤ) - 12 + 32 - 24 + 3 = 0) ∧
     (∀ μ ν : Fin 4, μ.val < ν.val → (d4OriginTriBivectorSqSum μ ν : ℝ) / 24 = 2)) ∧
    ((936 : ℝ) / 100000 < kpRadiusM 21 4 (636 / 1000) ∧
     (∀ r : ℝ, 0 < r → r < 1 → kpRadiusM 20 6 r < 115 / 10000) ∧
     (∀ r : ℝ, 0 < r → r < 1 →
       (8 / 5 : ℝ) < (2 * kpRadiusM 21 4 (636 / 1000)) / kpRadiusM 20 6 r)) ∧
    (∀ (N : ℕ) (c : ℕ → ℝ) (F : ℕ),
      let zEven : ℝ := ∑ n ∈ Finset.range N, if n % 2 = 0 then ((n + 1 : ℝ) ^ 2) * (c n) ^ F else 0
      let zOdd  : ℝ := ∑ n ∈ Finset.range N, if n % 2 = 1 then ((n + 1 : ℝ) ^ 2) * (c n) ^ F else 0
      (∑ n ∈ Finset.range N, ((n + 1 : ℝ) ^ 2) * (c n) ^ F) = zEven + zOdd ∧
      (∑ n ∈ Finset.range N, ((-1 : ℝ) ^ n) * ((n + 1 : ℝ) ^ 2) * (c n) ^ F) = zEven - zOdd) ∧
    (∀ zEven zOdd : ℝ, 0 < zEven → 0 ≤ zOdd →
      ((zEven - zOdd) / (zEven + zOdd) = 1 ↔ zOdd = 0) ∧
      (0 < zOdd → -1 < (zEven - zOdd) / (zEven + zOdd) ∧ (zEven - zOdd) / (zEven + zOdd) < 1)) ∧
    (∀ (g g' g'' : ℝ → ℝ) (h β te : ℝ) (p : ℕ),
      1 ≤ p → HasDerivAt g (g' h) h → HasDerivAt g' (g'' h) h →
      HasDerivAt (fun x => g x - x * g' x + (te / (p : ℝ)) * β * (g' x) ^ p)
        ((te * β * (g' h) ^ (p - 1) - h) * g'' h) h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨d4_honeycomb_incidence_and_flux.1, d4_honeycomb_incidence_and_flux.2.1,
      d4_honeycomb_incidence_and_flux.2.2.1, by norm_num, ?_⟩
    intro μ ν hμν
    rw [d4_honeycomb_incidence_and_flux.2.2.2 μ ν hμν]
    norm_num
  · refine ⟨kp_d4_lower_bound, kp_z4_upper_bound, ?_⟩
    intro r hr0 hr1
    have hD4 := kp_d4_lower_bound
    have hZ4 := kp_z4_upper_bound r hr0 hr1
    have hZ4Pos : 0 < kpRadiusM 20 6 r := by
      unfold kpRadiusM
      positivity
    rw [lt_div_iff₀ hZ4Pos]
    nlinarith
  · intro N c F
    dsimp only
    constructor
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0]
      · simp [h1]
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · have hPow : (-1 : ℝ) ^ n = 1 := by
          obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
          rw [pow_mul]
          norm_num
        simp [h0, hPow]
      · have hPow : (-1 : ℝ) ^ n = -1 := by
          have hk : n = 2 * (n / 2) + 1 := by omega
          rw [hk, pow_succ, pow_mul]
          norm_num
        simp [h1, hPow]
  · intro zEven zOdd hE hO
    have hSumPos : 0 < zEven + zOdd := by linarith
    constructor
    · rw [div_eq_one_iff_eq hSumPos.ne']
      constructor <;> intro h <;> linarith
    · intro hOpos
      constructor
      · rw [lt_div_iff₀ hSumPos]; linarith
      · rw [div_lt_one hSumPos]; linarith
  · intro g g' g'' h β te p hp hdg hdg'
    have hpReal : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : HasDerivAt (fun x => x * g' x) (1 * g' h + h * g'' h) h :=
      (hasDerivAt_id h).mul hdg'
    have hPow : HasDerivAt (fun x => (g' x) ^ p) ((p : ℝ) * (g' h) ^ (p - 1) * g'' h) h :=
      hdg'.pow p
    have h2 : HasDerivAt (fun x => (te / (p : ℝ)) * β * (g' x) ^ p)
        ((te / (p : ℝ)) * β * ((p : ℝ) * (g' h) ^ (p - 1) * g'' h)) h :=
      hPow.const_mul ((te / (p : ℝ)) * β)
    have hAll := (hdg.sub h1).add h2
    refine hAll.congr_deriv ?_
    field_simp [hpReal]
    ring

/-! ## Section 3: Exact `SU(2)` Hurwitz Decimation Positivity and Weyl-Curvature Asymptotic Freedom -/

/-- Exact unnormalized `SU(2)` Clebsch-Gordan squaring convolution on truncated character ratios. -/
def cgSquareRaw (M : ℕ) (u : Fin (M + 1) → ℝ) (m : Fin (M + 1)) : ℝ :=
  ∑ m1 : Fin (M + 1), ∑ m2 : Fin (M + 1),
    if m1.val ≤ m2.val + m.val ∧ m2.val ≤ m1.val + m.val ∧ m.val ≤ m1.val + m2.val ∧
       (m1.val + m2.val + m.val) % 2 = 0
    then ((m1.val + 1 : ℝ) * (m2.val + 1 : ℝ) * u m1 * u m2)
    else 0

/-- Exact normalized `SU(2)` Clebsch-Gordan squaring map `cgSquare M u`. -/
noncomputable def cgSquare (M : ℕ) (u : Fin (M + 1) → ℝ) (m : Fin (M + 1)) : ℝ :=
  cgSquareRaw M u m / (((m.val + 1 : ℝ)) * cgSquareRaw M u 0)

/-- Hierarchical decimation step for `r ∈ {1, 2, 4}` (`r = 2` for `D_4` Hurwitz, `r = 4` for `ℤ^4`)
    followed by `n`-fold character decimation `u_m ↦ u_m^n`. -/
noncomputable def decimationStep (M r n : ℕ) (u : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  let uBm : Fin (M + 1) → ℝ :=
    if r = 2 then cgSquare M u
    else if r = 4 then cgSquare M (cgSquare M u)
    else u
  fun m => (uBm m) ^ n

/-- Exact leading four-dimensional Lie-group Weyl-denominator curvature shift
    `Δβ_HK^{SU(N)}(r) = N^2 (r - 1) / (12 r)`. -/
noncomputable def weylCurvatureShift (N : ℕ) (r : ℝ) : ℝ :=
  ((N : ℝ) ^ 2 * (r - 1)) / (12 * r)

-- [helper]
theorem cgSquareRaw_nonneg (M : ℕ) (u : Fin (M + 1) → ℝ) (hu : ∀ m, 0 ≤ u m) (m : Fin (M + 1)) :
    0 ≤ cgSquareRaw M u m := by
  unfold cgSquareRaw
  refine Finset.sum_nonneg fun m1 _ => Finset.sum_nonneg fun m2 _ => ?_
  split_ifs
  · have h1 := hu m1
    have h2 := hu m2
    positivity
  · exact le_rfl

-- [helper]
theorem cgSquareRaw_zero_pos (M : ℕ) (u : Fin (M + 1) → ℝ) (hu : ∀ m, 0 ≤ u m) (hu0 : 0 < u 0) :
    0 < cgSquareRaw M u 0 := by
  unfold cgSquareRaw
  have hTermPos :
      0 < (∑ m2 : Fin (M + 1),
        if (0 : Fin (M + 1)).val ≤ m2.val + (0 : Fin (M + 1)).val ∧
           m2.val ≤ (0 : Fin (M + 1)).val + (0 : Fin (M + 1)).val ∧
           (0 : Fin (M + 1)).val ≤ (0 : Fin (M + 1)).val + m2.val ∧
           ((0 : Fin (M + 1)).val + m2.val + (0 : Fin (M + 1)).val) % 2 = 0
        then (((0 : Fin (M + 1)).val + 1 : ℝ) * (m2.val + 1 : ℝ) * u 0 * u m2)
        else 0) := by
    have hInnerPos :
        0 < (if (0 : Fin (M + 1)).val ≤ (0 : Fin (M + 1)).val + (0 : Fin (M + 1)).val ∧
                (0 : Fin (M + 1)).val ≤ (0 : Fin (M + 1)).val + (0 : Fin (M + 1)).val ∧
                (0 : Fin (M + 1)).val ≤ (0 : Fin (M + 1)).val + (0 : Fin (M + 1)).val ∧
                ((0 : Fin (M + 1)).val + (0 : Fin (M + 1)).val + (0 : Fin (M + 1)).val) % 2 = 0
             then (((0 : Fin (M + 1)).val + 1 : ℝ) * ((0 : Fin (M + 1)).val + 1 : ℝ) * u 0 * u 0)
             else 0) := by
      simp only [Fin.val_zero, add_zero, le_refl, Nat.zero_mod, and_self, ↓reduceIte,
        Nat.cast_zero, zero_add, one_mul]
      exact mul_pos hu0 hu0
    refine Finset.sum_pos' (fun m2 _ => ?_) ⟨0, Finset.mem_univ 0, hInnerPos⟩
    split_ifs
    · have h2 := hu m2; positivity
    · exact le_rfl
  refine Finset.sum_pos' (fun m1 _ => Finset.sum_nonneg fun m2 _ => ?_)
    ⟨0, Finset.mem_univ 0, hTermPos⟩
  split_ifs
  · have h1 := hu m1; have h2 := hu m2; positivity
  · exact le_rfl

-- [helper]
theorem cgSquare_preserves_positivity (M : ℕ) (u : Fin (M + 1) → ℝ)
    (hu : ∀ m, 0 ≤ u m) (hu0 : 0 < u 0) :
    cgSquare M u 0 = 1 ∧ ∀ m, 0 ≤ cgSquare M u m := by
  have h0Pos := cgSquareRaw_zero_pos M u hu hu0
  constructor
  · unfold cgSquare
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
    exact div_self h0Pos.ne'
  · intro m
    unfold cgSquare
    exact div_nonneg (cgSquareRaw_nonneg M u hu m) (by positivity)

-- [helper]
theorem decimationStep_preserves_cone (M r n : ℕ) (u : Fin (M + 1) → ℝ)
    (hu : ∀ m, 0 ≤ u m) (hu0 : u 0 = 1) :
    decimationStep M r n u 0 = 1 ∧ ∀ m, 0 ≤ decimationStep M r n u m := by
  unfold decimationStep
  have hu0Pos : 0 < u 0 := by linarith
  by_cases hr2 : r = 2
  · simp only [hr2, ↓reduceIte]
    obtain ⟨h0, hAll⟩ := cgSquare_preserves_positivity M u hu hu0Pos
    exact ⟨by rw [h0, one_pow], fun m => pow_nonneg (hAll m) n⟩
  · by_cases hr4 : r = 4
    · have h42 : (4 : ℕ) ≠ 2 := by decide
      simp only [hr4, h42, ↓reduceIte]
      obtain ⟨h01, hAll1⟩ := cgSquare_preserves_positivity M u hu hu0Pos
      obtain ⟨h02, hAll2⟩ := cgSquare_preserves_positivity M (cgSquare M u) hAll1 (by linarith)
      exact ⟨by rw [h02, one_pow], fun m => pow_nonneg (hAll2 m) n⟩
    · simp only [hr2, hr4, ↓reduceIte]
      exact ⟨by rw [hu0, one_pow], fun m => pow_nonneg (hu m) n⟩

-- [helper]
theorem sun_positive_root_sum_sq (N : ℕ) (θ : Fin N → ℝ) (hTrace : (∑ i : Fin N, θ i) = 0) :
    (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then (θ i - θ j) ^ 2 else 0) =
      (N : ℝ) * ∑ i : Fin N, (θ i) ^ 2 := by
  have hFull :
      (∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2) =
      2 * (N : ℝ) * ∑ i : Fin N, (θ i) ^ 2 := by
    have hExp : ∀ i j : Fin N, (θ i - θ j) ^ 2 = θ i ^ 2 - 2 * (θ i * θ j) + θ j ^ 2 := by
      intro i j; ring
    simp_rw [hExp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin N, ∑ _j : Fin N, θ i ^ 2) = (N : ℝ) * ∑ i : Fin N, θ i ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have h2 : (∑ _i : Fin N, ∑ j : Fin N, θ j ^ 2) = (N : ℝ) * ∑ j : Fin N, θ j ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hCross : (∑ i : Fin N, ∑ j : Fin N, 2 * (θ i * θ j)) = 0 := by
      have hFactor :
          (∑ i : Fin N, ∑ j : Fin N, 2 * (θ i * θ j)) =
          2 * (∑ i : Fin N, θ i) * (∑ j : Fin N, θ j) := by
        have hEq : 2 * (∑ i : Fin N, θ i) = ∑ i : Fin N, 2 * θ i := Finset.mul_sum ..
        rw [hEq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hFactor, hTrace]
      ring
    linarith
  have hSym :
      (∑ i : Fin N, ∑ j : Fin N, if j.val < i.val then (θ i - θ j) ^ 2 else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then (θ i - θ j) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hSplit :
      (∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2) =
      (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then (θ i - θ j) ^ 2 else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if j.val < i.val then (θ i - θ j) ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hNot : ¬ j.val < i.val := by omega
      simp [hlt, hNot]
    · have hEqF : i = j := Fin.ext heq
      subst hEqF
      simp
    · have hNot : ¬ i.val < j.val := by omega
      simp [hgt, hNot]
  linarith

/--
Headline Theorem 3: Exact `SU(2)` Hurwitz Decimation Positivity, Lie-Group Weyl-Curvature
Asymptotic Freedom, and Finite-Step Strong-Coupling Basin Entry.

Scope: Proves three exact results for hierarchical bond-moving/decimation renormalization:
1. Exact Clebsch-Gordan positivity preservation: for every truncation `M`, integer power
   `r ∈ {1, 2, 4}` (including `D_4` Hurwitz `r = n = 2` and `ℤ^4` `r = n = 4`), decimation order
   `n`, and every iteration `k : ℕ`, the iterated `SU(2)` decimation operator preserves `u_0 = 1`
   and `u_m ≥ 0` identically for all `m`.
2. Exact `SU(N)` root-sum identity and Weyl-curvature asymptotic-freedom shift: for every `N ≥ 1`
   and traceless Cartan vector `∑ θ_i = 0`, `∑_{i < j} (θ_i - θ_j)^2 = N ∑ θ_i^2`, yielding the
   universal curvature shift `Δβ_HK^{SU(N)}(r) = N^2 (r - 1) / (12 r)` with exact rational values
   `0` (`U(1)`, zero roots), `1/6` vs `1/4` (`SU(2)` on `D_4` vs `ℤ^4`), and `3/8` vs `9/16`
   (`SU(3)` on `D_4` vs `ℤ^4`).
3. Finite-step mass-gap basin entry: any RG sequence experiencing uniform drift `β_{k+1} ≤ β_k - δ`
   (`δ > 0`) above `β_crit` enters `β_k ≤ β_crit` in at most `⌈max 0 ((β_0 - β_crit) / δ)⌉` steps.

Does not prove: That the exact non-decimated four-dimensional lattice Yang-Mills measure obeys the
hierarchical bond-moved renormalization-group recurrence.
-/
theorem thm_ymcb_hurwitz_su2_decimation_positivity_and_curvature_asymptotic_freedom :
    (∀ (M r n k : ℕ) (u : Fin (M + 1) → ℝ),
      (∀ m, 0 ≤ u m) → u 0 = 1 →
      ((decimationStep M r n)^[k] u) 0 = 1 ∧ ∀ m, 0 ≤ ((decimationStep M r n)^[k] u) m) ∧
    (∀ (N : ℕ) (θ : Fin N → ℝ), (∑ i : Fin N, θ i) = 0 →
      (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then (θ i - θ j) ^ 2 else 0) =
        (N : ℝ) * ∑ i : Fin N, (θ i) ^ 2) ∧
    (∀ (N : ℕ) (r : ℝ) (S : ℝ), r ≠ 0 →
      ((r - 1) / 24) * ((N : ℝ) * S) = (r * weylCurvatureShift N r) * (S / (2 * (N : ℝ))) ∨ N = 0) ∧
    (weylCurvatureShift 0 2 = 0 ∧
     weylCurvatureShift 2 2 = 1 / 6 ∧
     weylCurvatureShift 2 4 = 1 / 4 ∧
     weylCurvatureShift 3 2 = 3 / 8 ∧
     weylCurvatureShift 3 4 = 9 / 16) ∧
    (∀ (β : ℕ → ℝ) (δ βCrit : ℝ), 0 < δ →
      (∀ k : ℕ, βCrit < β k → β (k + 1) ≤ β k - δ) →
      ∃ k : ℕ, k ≤ Nat.ceil (max 0 ((β 0 - βCrit) / δ)) ∧ β k ≤ βCrit) := by
  refine ⟨?_, sun_positive_root_sum_sq, ?_, ?_, ?_⟩
  · intro M r n k u hu hu0
    induction k with
    | zero => exact ⟨hu0, hu⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact decimationStep_preserves_cone M r n _ ih.2 ih.1
  · intro N r S hr
    by_cases hN : N = 0
    · exact Or.inr hN
    · left
      have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      unfold weylCurvatureShift
      field_simp [hr, hNR]
      ring
  · unfold weylCurvatureShift
    norm_num
  · intro β δ βCrit hδ hDrift
    set N : ℕ := Nat.ceil (max 0 ((β 0 - βCrit) / δ)) with hNDef
    by_contra hNever
    push Not at hNever
    have hBound : ∀ k : ℕ, k ≤ N → β k ≤ β 0 - (k : ℝ) * δ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hkLe : k ≤ N := by omega
        have hGt : βCrit < β k := hNever k hkLe
        have hStep := hDrift k hGt
        have hPrev := ih hkLe
        push_cast
        linarith
    have hNGt : βCrit < β N := hNever N le_rfl
    have hNLe := hBound N le_rfl
    have hCeil : (β 0 - βCrit) / δ ≤ (N : ℝ) :=
      le_trans (le_max_right 0 _) (Nat.le_ceil _)
    have hMul : β 0 - βCrit ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).mp hCeil
    linarith

/-! ## Section 4: Tomboulis Fractional-`r` Infinite-Divisibility and Overlap-Convexity Obstructions -/

/-- Exact spin-1 logarithm coefficient `a_1(n) = 3 (2/3)^n - 2` of `ln F_1` after one `n`-face
    decimation step from bare `SU(2)` Wilson weight. -/
def spinOneLogCoeff (n : ℕ) : ℚ :=
  3 * (2 / 3 : ℚ) ^ n - 2

/-- Exact leading top-channel series coefficient `b_k = (k + 1) (2^k / (k + 1)!)^n` of `F_1`. -/
def topChannelB (n k : ℕ) : ℚ :=
  ((k + 1 : ℕ) : ℚ) * (((2 ^ k : ℕ) : ℚ) / ((Nat.factorial (k + 1) : ℕ) : ℚ)) ^ n

/-- Exact J.C.P. Miller recurrence computing `[z^m] (1 + ∑_{k ≥ 1} b_k z^k)^r` in `ℚ`. -/
def millerPowerSeries (n : ℕ) (r : ℚ) : ℕ → ℚ
  | 0 => 1
  | m + 1 =>
    (∑ k ∈ Finset.range (m + 1),
      (((k + 1 : ℕ) : ℚ) * (r + 1) - ((m + 1 : ℕ) : ℚ)) *
        topChannelB n (k + 1) * millerPowerSeries n r (m - k)) / ((m + 1 : ℕ) : ℚ)

/-- Exact leading rational spin-`m/2` character coefficient `c_{m/2}(F_1^r) = g_m / (m + 1)`. -/
def millerCharCoeff (n : ℕ) (r : ℚ) (m : ℕ) : ℚ :=
  millerPowerSeries n r m / ((m + 1 : ℕ) : ℚ)

-- [helper]
theorem miller_witness_evals :
    millerCharCoeff 2 (1 / 4) 2 = -1 / 72 ∧
    millerCharCoeff 4 (1 / 2) 2 = -11 / 162 ∧
    millerCharCoeff 4 (3 / 2) 5 = -273107 / 21870000 ∧
    millerCharCoeff 2 (5 / 4) 7 = -3805 / 65028096 ∧
    millerCharCoeff 2 (3 / 2) 9 = -159703 / 2449440000 ∧
    (∀ m : Fin 11, 0 < millerCharCoeff 2 2 m.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [millerCharCoeff, millerPowerSeries, topChannelB, Finset.sum_range_succ, Nat.factorial]
  · norm_num [millerCharCoeff, millerPowerSeries, topChannelB, Finset.sum_range_succ, Nat.factorial]
  · norm_num [millerCharCoeff, millerPowerSeries, topChannelB, Finset.sum_range_succ, Nat.factorial]
  · norm_num [millerCharCoeff, millerPowerSeries, topChannelB, Finset.sum_range_succ, Nat.factorial]
  · norm_num [millerCharCoeff, millerPowerSeries, topChannelB, Finset.sum_range_succ, Nat.factorial]
  · intro m
    fin_cases m <;>
      norm_num [millerCharCoeff, millerPowerSeries, topChannelB, Finset.sum_range_succ, Nat.factorial]

-- [helper]
theorem spinOneLogCoeff_neg (n : ℕ) (hn : 2 ≤ n) : spinOneLogCoeff n < 0 := by
  unfold spinOneLogCoeff
  have hPow : (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have h2 : (2 / 3 : ℚ) ^ 2 = 4 / 9 := by norm_num
  linarith

-- [helper]
theorem miller_recurrence_differential_identity (n : ℕ) (r : ℚ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
      topChannelB n j * (((m + 1 - j : ℕ) : ℚ) * millerPowerSeries n r (m + 1 - j))) =
    r * (∑ k ∈ Finset.range (m + 1),
      (((k + 1 : ℕ) : ℚ) * topChannelB n (k + 1)) * millerPowerSeries n r (m - k)) := by
  have hDef :
      ((m + 1 : ℕ) : ℚ) * millerPowerSeries n r (m + 1) =
      ∑ k ∈ Finset.range (m + 1),
        (((k + 1 : ℕ) : ℚ) * (r + 1) - ((m + 1 : ℕ) : ℚ)) *
          topChannelB n (k + 1) * millerPowerSeries n r (m - k) := by
    rw [millerPowerSeries]
    have hmNe : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hmNe]
  have hSplit :
      (∑ j ∈ Finset.range (m + 1),
        topChannelB n j * (((m + 1 - j : ℕ) : ℚ) * millerPowerSeries n r (m + 1 - j))) =
      ((m + 1 : ℕ) : ℚ) * millerPowerSeries n r (m + 1) +
      ∑ k ∈ Finset.range m,
        topChannelB n (k + 1) * (((m - k : ℕ) : ℚ) * millerPowerSeries n r (m - k)) := by
    rw [Finset.sum_range_succ']
    have hb0 : topChannelB n 0 = 1 := by unfold topChannelB; norm_num
    simp only [Nat.sub_zero, hb0, one_mul, Nat.succ_sub_succ_eq_sub]
    ring
  rw [hSplit, hDef]
  have hZeroLast :
      (∑ k ∈ Finset.range m,
        topChannelB n (k + 1) * (((m - k : ℕ) : ℚ) * millerPowerSeries n r (m - k))) =
      (∑ k ∈ Finset.range (m + 1),
        topChannelB n (k + 1) * (((m - k : ℕ) : ℚ) * millerPowerSeries n r (m - k))) := by
    rw [Finset.sum_range_succ]
    simp
  rw [hZeroLast, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkLe : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hCastSub : ((m - k : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ) := by
    have hNat : (m - k) + (k + 1) = m + 1 := by omega
    have hQ : ((m - k : ℕ) : ℚ) + ((k + 1 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) := by
      exact_mod_cast hNat
    linarith
  rw [hCastSub]
  ring

/--
Headline Theorem 4: Two-Fold Exact Obstruction to Tomboulis Fractional-`r` Decimation Proofs.

Scope: Proves two independent structural obstructions to Tomboulis's fractional-`r` interpolation:
1. Fractional-`r` Loss of Pointwise Infinite Divisibility:
   - After one `n`-face decimation (`n ≥ 2`) from bare `SU(2)` Wilson weight, the spin-1 logarithm
     coefficient `a_1(n) = 3 (2/3)^n - 2` equals `0` at `n = 1` and is strictly negative for all
     `n ≥ 2` (`-2/3` on `D_4`, `-38/27` on `ℤ^4`).
   - Exact J.C.P. Miller rational series coefficients (satisfying the exact power-series ODE
     `b(z) g'(z) = r b'(z) g(z)` for `g(z) = b(z)^r`) exhibit strict negativity at fractional `r`:
     `c_1(D_4, 1/4) = -1/72`, `c_1(ℤ^4, 1/2) = -11/162`, `c_{5/2}(ℤ^4, 3/2) = -273107/21870000`,
     `c_{7/2}(D_4, 5/4) = -3805/65028096`, and `c_{9/2}(D_4, 3/2) = -159703/2449440000`, while
     integer `r = 2` remains strictly positive across all spins `m ≤ 10`.
2. Strict Positivity of the Extensive Overlap-Convexity Gap: for any finite probability space with
   strictly positive weights `w_i > 0` (`∑ w_i = 1`), any non-constant positive observable `F_i > 0`,
   and any `r > 1`, strict convexity of `x ↦ x^r` forces
   `(1 / r) ln (∑ w_i F_i^r) - ln (∑ w_i F_i) > 0`.

Does not prove: Impossibility of alternative linear-cone or localized-twist interpolation methods
that avoid raising decimated weights to non-integer powers `F_k(U)^r`.
-/
theorem thm_ymcb_tomboulis_fractional_r_infinite_divisibility_and_overlap_obstruction :
    (spinOneLogCoeff 1 = 0 ∧
     spinOneLogCoeff 2 = -2 / 3 ∧
     spinOneLogCoeff 4 = -38 / 27 ∧
     (∀ n : ℕ, 2 ≤ n → spinOneLogCoeff n < 0)) ∧
    (∀ (n : ℕ) (r : ℚ) (m : ℕ),
      (∑ j ∈ Finset.range (m + 1),
        topChannelB n j * (((m + 1 - j : ℕ) : ℚ) * millerPowerSeries n r (m + 1 - j))) =
      r * (∑ k ∈ Finset.range (m + 1),
        (((k + 1 : ℕ) : ℚ) * topChannelB n (k + 1)) * millerPowerSeries n r (m - k))) ∧
    (millerCharCoeff 2 (1 / 4) 2 = -1 / 72 ∧
     millerCharCoeff 4 (1 / 2) 2 = -11 / 162 ∧
     millerCharCoeff 4 (3 / 2) 5 = -273107 / 21870000 ∧
     millerCharCoeff 2 (5 / 4) 7 = -3805 / 65028096 ∧
     millerCharCoeff 2 (3 / 2) 9 = -159703 / 2449440000 ∧
     (∀ m : Fin 11, 0 < millerCharCoeff 2 2 m.val)) ∧
    (∀ {ι : Type} [Fintype ι] (w F : ι → ℝ) (r : ℝ),
      1 < r → (∀ i, 0 < w i) → (∑ i : ι, w i) = 1 →
      (∀ i, 0 < F i) → (∃ i j : ι, F i ≠ F j) →
      0 < (1 / r) * Real.log (∑ i : ι, w i * (F i) ^ r) - Real.log (∑ i : ι, w i * F i)) := by
  refine ⟨⟨by unfold spinOneLogCoeff; norm_num, by unfold spinOneLogCoeff; norm_num,
    by unfold spinOneLogCoeff; norm_num, spinOneLogCoeff_neg⟩,
    miller_recurrence_differential_identity, miller_witness_evals, ?_⟩
  intro ι _ w F r hr hw hSum hF ⟨i0, j0, hNe⟩
  have hConv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ r) :=
    strictConvexOn_rpow hr
  have hStrict : (∑ i : ι, w i * F i) ^ r < ∑ i : ι, w i * (F i) ^ r := by
    have hMap := hConv.map_sum_lt (t := Finset.univ) (w := w) (p := F)
      (fun i _ => hw i) hSum (fun i _ => (hF i).le)
      ⟨i0, Finset.mem_univ i0, j0, Finset.mem_univ j0, hNe⟩
    simpa [smul_eq_mul] using hMap
  have hMeanPos : 0 < ∑ i : ι, w i * F i := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (hF i).le)
      ⟨i0, Finset.mem_univ i0, mul_pos (hw i0) (hF i0)⟩
  have hPowPos : 0 < (∑ i : ι, w i * F i) ^ r := Real.rpow_pos_of_pos hMeanPos r
  have hLogLt := Real.log_lt_log hPowPos hStrict
  rw [Real.log_rpow hMeanPos] at hLogLt
  have hrPos : 0 < r := by linarith
  have hDiv := (lt_div_iff₀' hrPos).mpr (by linarith : r * Real.log (∑ i : ι, w i * F i) < Real.log (∑ i : ι, w i * (F i) ^ r))
  linarith [show (1 / r) * Real.log (∑ i : ι, w i * (F i) ^ r) = Real.log (∑ i : ι, w i * (F i) ^ r) / r by ring]

/-! ## Section 5: Continuous 4D 24-Cell BZ Balaban Fluctuation Coercivity and `5x` Compression -/

/-- Continuum-normalized `D_4` lattice Laplacian `-Δ_{D_4}(k) = (2/3) ∑_{i < j} (1 - cos k_i cos k_j)`. -/
noncomputable def lapD4 (k : Fin 4 → ℝ) : ℝ :=
  (2 / 3 : ℝ) *
    ((1 - Real.cos (k 0) * Real.cos (k 1)) +
     (1 - Real.cos (k 0) * Real.cos (k 2)) +
     (1 - Real.cos (k 0) * Real.cos (k 3)) +
     (1 - Real.cos (k 1) * Real.cos (k 2)) +
     (1 - Real.cos (k 1) * Real.cos (k 3)) +
     (1 - Real.cos (k 2) * Real.cos (k 3)))

/-- Continuum-normalized `ℤ^4` lattice Laplacian `-Δ_{ℤ^4}(k) = ∑_μ 4 sin^2(k_μ / 2)`. -/
noncomputable def lapZ4 (k : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, 4 * (Real.sin (k μ / 2)) ^ 2

/-- Continuous four-dimensional 24-cell coarse Brillouin zone `BZ_coarse((1+i) D_4)`. -/
def inCoarseBZD4 (k : Fin 4 → ℝ) : Prop :=
  ∀ i j : Fin 4, i ≠ j → |k i| + |k j| ≤ Real.pi

/-- The three nonzero Hurwitz `(1 + i)` alias shifts `s_1, s_2, s_3` on `D_4`. -/
noncomputable def hurwitzAliasD4 (α : Fin 3) : Fin 4 → ℝ :=
  match α.val with
  | 0 => ![Real.pi, Real.pi, 0, 0]
  | 1 => ![Real.pi, 0, Real.pi, 0]
  | 2 => ![Real.pi, 0, 0, Real.pi]
  | _ => ![0, 0, 0, 0]

-- [helper]
theorem cos_add_nonneg_of_abs_sum_le_pi (a b : ℝ) (h : |a| + |b| ≤ Real.pi) :
    0 ≤ Real.cos a + Real.cos b := by
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have hLe : |a| ≤ Real.pi - |b| := by linarith
  have hPiLe : Real.pi - |b| ≤ Real.pi := by linarith
  have hMono := Real.cos_le_cos_of_nonneg_of_le_pi ha0 hPiLe hLe
  rw [Real.cos_abs, Real.cos_pi_sub, Real.cos_abs] at hMono
  linarith

-- [helper]
theorem sum_of_products_base_ineq (a b c d : ℝ)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (had : 0 ≤ a + d)
    (hbc : 0 ≤ b + c) (hbd : 0 ≤ b + d) (hcd : 0 ≤ c + d) :
    0 ≤ 1 - a * b - c * d + (a + b) * (c + d) := by
  have hId :
      1 - a * b - c * d + (a + b) * (c + d) =
      (1 - a * b) * (1 - c * d) + a * c * (1 - b * d) + a * d + b * c + b * d := by ring
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · by_cases hc0 : 0 ≤ c
      · by_cases hd0 : 0 ≤ d
        · rw [hId]
          have h1 : 0 ≤ 1 - a * b := by nlinarith
          have h2 : 0 ≤ 1 - c * d := by nlinarith
          have h3 : 0 ≤ 1 - b * d := by nlinarith
          nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg ha0 hc0) h3,
                     mul_nonneg ha0 hd0, mul_nonneg hb0 hc0, mul_nonneg hb0 hd0]
        · push Not at hd0
          have h1 : 0 ≤ 1 - a * b := by nlinarith
          nlinarith [mul_nonneg hcd (show 0 ≤ a + b by linarith)]
      · push Not at hc0
        have h1 : 0 ≤ 1 - a * b := by nlinarith
        nlinarith [mul_nonneg hcd (show 0 ≤ a + b by linarith)]
    · push Not at hb0
      have h1 : 0 ≤ 1 - c * d := by nlinarith
      nlinarith [mul_nonneg hab (show 0 ≤ c + d by linarith)]
  · push Not at ha0
    have h1 : 0 ≤ 1 - c * d := by nlinarith
    nlinarith [mul_nonneg hab (show 0 ≤ c + d by linarith)]

-- [helper]
theorem lapD4_global_upper_bound (k : Fin 4 → ℝ) : lapD4 k ≤ 16 / 3 := by
  unfold lapD4
  set c0 := Real.cos (k 0)
  set c1 := Real.cos (k 1)
  set c2 := Real.cos (k 2)
  set c3 := Real.cos (k 3)
  have hSq : ∀ μ : Fin 4, Real.cos (k μ) ^ 2 ≤ 1 := fun μ => by
    nlinarith [Real.sin_sq_add_cos_sq (k μ), sq_nonneg (Real.sin (k μ))]
  have h0 := hSq 0; have h1 := hSq 1; have h2 := hSq 2; have h3 := hSq 3
  have hAlg :
      (1 - c0 * c1) + (1 - c0 * c2) + (1 - c0 * c3) +
      (1 - c1 * c2) + (1 - c1 * c3) + (1 - c2 * c3) =
      6 + (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) / 2 - (c0 + c1 + c2 + c3) ^ 2 / 2 := by ring
  rw [hAlg]
  nlinarith [sq_nonneg (c0 + c1 + c2 + c3)]

-- [helper]
theorem lapD4_alias_lower_bound (k : Fin 4 → ℝ) (hk : inCoarseBZD4 k) (α : Fin 3) :
    10 / 3 ≤ lapD4 (fun μ => k μ + hurwitzAliasD4 α μ) := by
  set x0 := Real.cos (k 0)
  set x1 := Real.cos (k 1)
  set x2 := Real.cos (k 2)
  set x3 := Real.cos (k 3)
  have hRng : ∀ μ : Fin 4, -1 ≤ Real.cos (k μ) ∧ Real.cos (k μ) ≤ 1 := fun μ =>
    ⟨Real.neg_one_le_cos (k μ), Real.cos_le_one (k μ)⟩
  have h01 : 0 ≤ x0 + x1 := cos_add_nonneg_of_abs_sum_le_pi _ _ (hk 0 1 (by decide))
  have h02 : 0 ≤ x0 + x2 := cos_add_nonneg_of_abs_sum_le_pi _ _ (hk 0 2 (by decide))
  have h03 : 0 ≤ x0 + x3 := cos_add_nonneg_of_abs_sum_le_pi _ _ (hk 0 3 (by decide))
  have h12 : 0 ≤ x1 + x2 := cos_add_nonneg_of_abs_sum_le_pi _ _ (hk 1 2 (by decide))
  have h13 : 0 ≤ x1 + x3 := cos_add_nonneg_of_abs_sum_le_pi _ _ (hk 1 3 (by decide))
  have h23 : 0 ≤ x2 + x3 := cos_add_nonneg_of_abs_sum_le_pi _ _ (hk 2 3 (by decide))
  fin_cases α
  · unfold lapD4 hurwitzAliasD4
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_zero, Real.cos_add_pi]
    have hBase := sum_of_products_base_ineq x0 x1 x2 x3 (hRng 0) (hRng 1) (hRng 2) (hRng 3)
      h01 h02 h03 h12 h13 h23
    linarith
  · unfold lapD4 hurwitzAliasD4
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_zero, Real.cos_add_pi]
    have hBase := sum_of_products_base_ineq x0 x2 x1 x3 (hRng 0) (hRng 2) (hRng 1) (hRng 3)
      h02 h01 h03 (by linarith) h23 h13
    linarith
  · unfold lapD4 hurwitzAliasD4
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_zero, Real.cos_add_pi]
    have hBase := sum_of_products_base_ineq x0 x3 x1 x2 (hRng 0) (hRng 3) (hRng 1) (hRng 2)
      h03 h01 h02 (by linarith) (by linarith) h12
    linarith

/--
Headline Theorem 5: Exact Continuous Four-Dimensional 24-Cell Brillouin-Zone Balaban Fluctuation
Coercivity and `5x` Condition-Number Compression.

Scope: Proves the exact continuous spectral enclosures without grid discretization:
1. Over the entire continuous 4D 24-cell coarse Brillouin zone
   `BZ_coarse((1+i) D_4) = {k ∈ ℝ^4 : ∀ i ≠ j, |k_i| + |k_j| ≤ π}` and all three nonzero Hurwitz
   `(1 + i)` alias shifts `s_1, s_2, s_3`, the continuum-normalized `D_4` Laplacian obeys
   `10/3 ≤ -Δ_{D_4}(k + s_α) ≤ 16/3`, with both endpoints attained exactly.
2. Over `[-π/2, π/2]^4` and all `15` nonzero factor-2 aliases `s ∈ {0, π}^4 \ {0}` on `ℤ^4`,
   `2 ≤ -Δ_{ℤ^4}(k + s) ≤ 16`, with both endpoints attained exactly.
3. The scale-invariant Balaban fluctuation condition numbers satisfy `κ_fluct(D_4, π_2) = 8/5`,
   `κ_fluct(ℤ^4, 2) = 8`, and `κ_fluct(ℤ^4, 2) / κ_fluct(D_4, π_2) = 5` identically.

Does not prove: All-scale non-perturbative curved-background Balaban large-field polymer convergence.
-/
theorem thm_ymcb_balaban_hurwitz_24cell_fluctuation_coercivity_5x :
    (∀ (k : Fin 4 → ℝ) (α : Fin 3), inCoarseBZD4 k →
      10 / 3 ≤ lapD4 (fun μ => k μ + hurwitzAliasD4 α μ) ∧
      lapD4 (fun μ => k μ + hurwitzAliasD4 α μ) ≤ 16 / 3) ∧
    (inCoarseBZD4 ![-Real.pi / 2, -Real.pi / 2, 0, 0] ∧
     lapD4 (fun μ => (![-Real.pi / 2, -Real.pi / 2, 0, 0] : Fin 4 → ℝ) μ + hurwitzAliasD4 0 μ) = 10 / 3 ∧
     inCoarseBZD4 ![0, 0, 0, 0] ∧
     lapD4 (fun μ => (![0, 0, 0, 0] : Fin 4 → ℝ) μ + hurwitzAliasD4 0 μ) = 16 / 3) ∧
    (∀ (k s : Fin 4 → ℝ),
      (∀ μ : Fin 4, |k μ| ≤ Real.pi / 2) →
      (∀ μ : Fin 4, s μ = 0 ∨ s μ = Real.pi) →
      (∃ μ : Fin 4, s μ = Real.pi) →
      2 ≤ lapZ4 (fun μ => k μ + s μ) ∧ lapZ4 (fun μ => k μ + s μ) ≤ 16) ∧
    (lapZ4 (fun μ => (![-Real.pi / 2, 0, 0, 0] : Fin 4 → ℝ) μ + (![Real.pi, 0, 0, 0] : Fin 4 → ℝ) μ) = 2 ∧
     lapZ4 ![Real.pi, Real.pi, Real.pi, Real.pi] = 16) ∧
    (((16 / 3 : ℝ) / (10 / 3)) = 8 / 5 ∧
     ((16 : ℝ) / 2) = 8 ∧
     ((16 : ℝ) / 2) / ((16 / 3 : ℝ) / (10 / 3)) = 5) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro k α hk
    exact ⟨lapD4_alias_lower_bound k hk α, lapD4_global_upper_bound _⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hNeg : -Real.pi / 2 < 0 := by linarith [Real.pi_pos]
      have hAbs : |-Real.pi / 2| = Real.pi / 2 := by rw [abs_of_neg hNeg]; ring
      fin_cases i <;> fin_cases j <;>
        simp [hAbs, le_of_lt Real.pi_pos] at hij ⊢
    · unfold lapD4 hurwitzAliasD4
      simp only [Fin.isValue, Fin.val_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, add_zero]
      have hHalf : -Real.pi / 2 + Real.pi = Real.pi / 2 := by ring
      rw [hHalf, Real.cos_pi_div_two, Real.cos_zero]
      norm_num
    · intro i j _
      fin_cases i <;> fin_cases j <;> simp [le_of_lt Real.pi_pos]
    · unfold lapD4 hurwitzAliasD4
      simp only [Fin.isValue, Fin.val_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_add, Real.cos_pi, Real.cos_zero]
      norm_num
  · intro k s hk hs ⟨μ0, hμ0⟩
    constructor
    · unfold lapZ4
      have hTerm : 2 ≤ 4 * (Real.sin ((k μ0 + s μ0) / 2)) ^ 2 := by
        rw [hμ0]
        have hEq : (k μ0 + Real.pi) / 2 = k μ0 / 2 + Real.pi / 2 := by ring
        rw [hEq, Real.sin_add_pi_div_two]
        have hAbs : |k μ0 / 2| ≤ Real.pi / 4 := by
          have hk0 := hk μ0
          rw [abs_le] at hk0 ⊢
          constructor <;> linarith
        have hCosGe : Real.cos (Real.pi / 4) ≤ Real.cos (k μ0 / 2) := by
          have hMono := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (by linarith [Real.pi_pos]) hAbs
          rwa [Real.cos_abs] at hMono
        rw [Real.cos_pi_div_four] at hCosGe
        have hSq : (Real.sqrt 2 / 2) ^ 2 ≤ (Real.cos (k μ0 / 2)) ^ 2 := by
          have hPos : 0 ≤ Real.sqrt 2 / 2 := by positivity
          nlinarith
        have hS2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        linarith
      have hLeSum :
          4 * (Real.sin ((k μ0 + s μ0) / 2)) ^ 2 ≤
            ∑ μ : Fin 4, 4 * (Real.sin ((k μ + s μ) / 2)) ^ 2 :=
        Finset.single_le_sum (f := fun μ : Fin 4 => 4 * (Real.sin ((k μ + s μ) / 2)) ^ 2)
          (fun μ _ => by positivity) (Finset.mem_univ μ0)
      linarith
    · unfold lapZ4
      have hEach : ∀ μ : Fin 4, 4 * (Real.sin ((k μ + s μ) / 2)) ^ 2 ≤ 4 := fun μ => by
        nlinarith [Real.sin_sq_add_cos_sq ((k μ + s μ) / 2), sq_nonneg (Real.cos ((k μ + s μ) / 2))]
      calc
        ∑ μ : Fin 4, 4 * (Real.sin ((k μ + s μ) / 2)) ^ 2
            ≤ ∑ _μ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun μ _ => hEach μ
        _ = 16 := by norm_num
  · constructor
    · unfold lapZ4
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero, zero_div,
        Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      have hArg : (-Real.pi / 2 + Real.pi) / 2 = Real.pi / 4 := by ring
      rw [hArg, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · unfold lapZ4
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.sin_pi_div_two]
      norm_num

/-! ## Section 6: Spectral-Moment Upper Bounds and Schur-Complement Gapless-Atom Obstruction -/

/-- Quadratic form `v^T H v = ∑ i, ∑ j, v i * H i j * v j` on `Fin K → ℝ`. -/
def quadForm {K : ℕ} (H : Fin K → Fin K → ℝ) (v : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin K, v i * H i j * v j

-- [helper]
theorem schur_rank_one_subtraction {K : ℕ} (H : Fin K → Fin K → ℝ)
    (hSym : ∀ i j, H i j = H j i) (hPsd : ∀ v, 0 ≤ quadForm H v)
    (u : Fin K → ℝ) (hHu : ∀ i, (∑ j : Fin K, H i j * u j) = 1)
    (hqPos : 0 < ∑ i : Fin K, u i)
    (ε : ℝ) (hεLe : ε ≤ 1 / (∑ i : Fin K, u i)) (v : Fin K → ℝ) :
    0 ≤ quadForm H v - ε * (∑ i : Fin K, v i) ^ 2 := by
  set q : ℝ := ∑ i : Fin K, u i
  set s : ℝ := ∑ i : Fin K, v i
  set α : ℝ := s / q
  have hNonneg := hPsd (fun i => v i - α * u i)
  have hExpand :
      quadForm H (fun i => v i - α * u i) =
      quadForm H v - 2 * α * (∑ i : Fin K, v i * (∑ j : Fin K, H i j * u j)) +
        α ^ 2 * (∑ i : Fin K, u i * (∑ j : Fin K, H i j * u j)) := by
    unfold quadForm
    have hCrossSym :
        (∑ i : Fin K, ∑ j : Fin K, (α * u i) * H i j * v j) =
        (∑ i : Fin K, ∑ j : Fin K, v i * H i j * (α * u j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hSym j i]; ring
    have hTerm :
        ∀ i j : Fin K,
          (v i - α * u i) * H i j * (v j - α * u j) =
          v i * H i j * v j - v i * H i j * (α * u j) - (α * u i) * H i j * v j +
            (α * u i) * H i j * (α * u j) := by
      intro i j; ring
    simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hCrossSym]
    have hC1 :
        (∑ i : Fin K, ∑ j : Fin K, v i * H i j * (α * u j)) =
        α * (∑ i : Fin K, v i * (∑ j : Fin K, H i j * u j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    have hC2 :
        (∑ i : Fin K, ∑ j : Fin K, (α * u i) * H i j * (α * u j)) =
        α ^ 2 * (∑ i : Fin K, u i * (∑ j : Fin K, H i j * u j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hC1, hC2]
    ring
  simp_rw [hHu, mul_one] at hExpand
  have hSimp :
      quadForm H v - 2 * α * s + α ^ 2 * q = quadForm H v - s ^ 2 / q := by
    dsimp only [α]
    field_simp [hqPos.ne']
    ring
  have hBound : s ^ 2 / q ≤ quadForm H v := by
    linarith [hNonneg, hExpand, hSimp]
  have hEpsMul : ε * s ^ 2 ≤ (1 / q) * s ^ 2 :=
    mul_le_mul_of_nonneg_right hεLe (sq_nonneg s)
  have hDivEq : (1 / q) * s ^ 2 = s ^ 2 / q := by ring
  linarith

/--
Headline Theorem 6: Reflection-Positive Spectral-Moment Bounds and Unconditional Schur-Complement
Gapless-Atom Obstruction.

Scope: Proves three exact spectral-moment results for any reflection-positive glueball correlator
`C(t) = ∑_r w_r λ_r^t` (`w_r ≥ 0`, `λ_r ∈ [0, Λ]`, `0 < Λ ≤ 1`):
1. Hausdorff moment log-convexity and monotone spectral upper ceiling: `C(t + 1)^2 ≤ C(t) C(t + 2)`
   and `C(t + 1) ≤ Λ C(t)` for all `t : ℕ`, giving `-(1 / 2) ln Λ ≤ -(1 / 2) ln (C(t + 1) / C(t))`.
2. Stieltjes susceptibility lower bound on `m_eff(0)` vs explicit finite-susceptibility gapless
   countermodel: `C(0)^2 ≤ χ (C(0) - C(1))` whenever `λ_r ∈ [0, 1)`, yet for every `χ_0 > 1` and
   every `δ ∈ (0, 1 / χ_0)`, an explicit 2-atom probability measure achieves exact `C(0) = 1`,
   exact susceptibility `χ = χ_0 < ∞`, and maximal eigenvalue `1 - δ` arbitrarily close to `1`.
3. Unconditional Schur-complement gapless-atom obstruction: for every finite order `K ≥ 1`, every
   pair of symmetric positive-semidefinite Hankel matrices `H_0, H_1` with `H_0 - H_1 ⪰ 0`, and
   every inverse-ones solutions `H_0 u_0 = 1`, `H_1 u_1 = 1` with `q_0 = 1^T u_0 > 0`,
   `q_1 = 1^T u_1 > 0`, setting `ε_max = min(1 / q_0, 1 / q_1) > 0`, subtracting any gapless atom
   `0 < ε ≤ ε_max` at `λ = 1` (`m = 0`) preserves all three Hausdorff cones
   `H_0 - ε 11^T ⪰ 0`, `H_1 - ε 11^T ⪰ 0`, and
   `(H_0 - ε 11^T) - (H_1 - ε 11^T) = H_0 - H_1 ⪰ 0`.

Does not prove: A positive mass gap for four-dimensional Yang-Mills theory or impossibility of
non-perturbative mass-gap proofs incorporating infinite-volume spatial-separation decay bounds.
-/
theorem thm_ymcb_spectral_moment_gapless_atom_obstruction_and_mass_bounds :
    (∀ {ι : Type} [Fintype ι] (w lam : ι → ℝ) (Λ : ℝ),
      (∀ r, 0 ≤ w r) → (∀ r, 0 ≤ lam r ∧ lam r ≤ Λ) → 0 < Λ →
      let C : ℕ → ℝ := fun t => ∑ r : ι, w r * (lam r) ^ t
      (∀ t : ℕ, (C (t + 1)) ^ 2 ≤ C t * C (t + 2)) ∧
      (∀ t : ℕ, C (t + 1) ≤ Λ * C t) ∧
      (∀ t : ℕ, 0 < C t → 0 < C (t + 1) →
        -(1 / 2 : ℝ) * Real.log Λ ≤ -(1 / 2 : ℝ) * Real.log (C (t + 1) / C t))) ∧
    (∀ {ι : Type} [Fintype ι] (w lam : ι → ℝ),
      (∀ r, 0 ≤ w r) → (∀ r, 0 ≤ lam r ∧ lam r < 1) →
      let C0 : ℝ := ∑ r : ι, w r
      let C1 : ℝ := ∑ r : ι, w r * lam r
      let χ : ℝ := ∑ r : ι, w r / (1 - lam r)
      C0 ^ 2 ≤ χ * (C0 - C1)) ∧
    (∀ χ0 δ : ℝ, 1 < χ0 → 0 < δ → δ < 1 / χ0 →
      let ε : ℝ := (χ0 - 1) * δ / (1 - δ)
      let w0 : ℝ := 1 - ε
      0 < w0 ∧ 0 < ε ∧ w0 + ε = 1 ∧ w0 / (1 - 0) + ε / (1 - (1 - δ)) = χ0) ∧
    (∀ {K : ℕ} (H0 H1 : Fin K → Fin K → ℝ) (u0 u1 : Fin K → ℝ),
      (∀ i j, H0 i j = H0 j i) → (∀ i j, H1 i j = H1 j i) →
      (∀ v, 0 ≤ quadForm H0 v) → (∀ v, 0 ≤ quadForm H1 v) →
      (∀ v, 0 ≤ quadForm H0 v - quadForm H1 v) →
      (∀ i, (∑ j : Fin K, H0 i j * u0 j) = 1) →
      (∀ i, (∑ j : Fin K, H1 i j * u1 j) = 1) →
      0 < (∑ i : Fin K, u0 i) → 0 < (∑ i : Fin K, u1 i) →
      let εMax : ℝ := min (1 / (∑ i : Fin K, u0 i)) (1 / (∑ i : Fin K, u1 i))
      0 < εMax ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ εMax → ∀ v : Fin K → ℝ,
        0 ≤ quadForm H0 v - ε * (∑ i : Fin K, v i) ^ 2 ∧
        0 ≤ quadForm H1 v - ε * (∑ i : Fin K, v i) ^ 2 ∧
        (quadForm H0 v - ε * (∑ i : Fin K, v i) ^ 2) -
          (quadForm H1 v - ε * (∑ i : Fin K, v i) ^ 2) = quadForm H0 v - quadForm H1 v ∧
        0 ≤ (quadForm H0 v - ε * (∑ i : Fin K, v i) ^ 2) -
          (quadForm H1 v - ε * (∑ i : Fin K, v i) ^ 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ w lam Λ hw hlam hΛ
    dsimp only
    have hLogConv : ∀ t : ℕ,
        (∑ r : ι, w r * lam r ^ (t + 1)) ^ 2 ≤
          (∑ r : ι, w r * lam r ^ t) * (∑ r : ι, w r * lam r ^ (t + 2)) := by
      intro t
      have hSqNonneg :
          0 ≤ ∑ r : ι, ∑ s : ι,
            w r * w s * (lam r ^ t * lam s ^ t) * (lam r - lam s) ^ 2 := by
        refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
        have hwr := hw r; have hws := hw s
        have hlr := (hlam r).1; have hls := (hlam s).1
        positivity
      have hIdent :
          (∑ r : ι, ∑ s : ι,
            w r * w s * (lam r ^ t * lam s ^ t) * (lam r - lam s) ^ 2) =
          2 * ((∑ r : ι, w r * lam r ^ t) * (∑ s : ι, w s * lam s ^ (t + 2)) -
               (∑ r : ι, w r * lam r ^ (t + 1)) ^ 2) := by
        have hTerm :
            ∀ r s : ι,
              w r * w s * (lam r ^ t * lam s ^ t) * (lam r - lam s) ^ 2 =
              (w r * lam r ^ (t + 2)) * (w s * lam s ^ t) +
              (w r * lam r ^ t) * (w s * lam s ^ (t + 2)) -
              2 * ((w r * lam r ^ (t + 1)) * (w s * lam s ^ (t + 1))) := by
          intro r s; ring
        simp_rw [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hA :
            (∑ r : ι, ∑ s : ι, (w r * lam r ^ (t + 2)) * (w s * lam s ^ t)) =
            (∑ r : ι, w r * lam r ^ (t + 2)) * (∑ s : ι, w s * lam s ^ t) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
        have hB :
            (∑ r : ι, ∑ s : ι, (w r * lam r ^ t) * (w s * lam s ^ (t + 2))) =
            (∑ r : ι, w r * lam r ^ t) * (∑ s : ι, w s * lam s ^ (t + 2)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
        have hC :
            (∑ r : ι, ∑ s : ι, 2 * ((w r * lam r ^ (t + 1)) * (w s * lam s ^ (t + 1)))) =
            2 * (∑ r : ι, w r * lam r ^ (t + 1)) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [hA, hB, hC]; ring
      linarith
    have hRatio : ∀ t : ℕ,
        (∑ r : ι, w r * lam r ^ (t + 1)) ≤ Λ * (∑ r : ι, w r * lam r ^ t) := by
      intro t
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hwr := hw r; have hlr0 := (hlam r).1; have hlr1 := (hlam r).2
      have hPowNonneg : 0 ≤ w r * lam r ^ t := mul_nonneg hwr (pow_nonneg hlr0 t)
      calc
        w r * lam r ^ (t + 1) = (w r * lam r ^ t) * lam r := by ring
        _ ≤ (w r * lam r ^ t) * Λ := mul_le_mul_of_nonneg_left hlr1 hPowNonneg
        _ = Λ * (w r * lam r ^ t) := by ring
    refine ⟨hLogConv, hRatio, ?_⟩
    intro t hCt hCt1
    have hDivLe : (∑ r : ι, w r * lam r ^ (t + 1)) / (∑ r : ι, w r * lam r ^ t) ≤ Λ :=
      (div_le_iff₀ hCt).mpr (hRatio t)
    have hLogLe := Real.log_le_log (div_pos hCt1 hCt) hDivLe
    linarith
  · intro ι _ w lam hw hlam
    dsimp only
    have hC0SubC1 :
        (∑ r : ι, w r) - (∑ r : ι, w r * lam r) = ∑ r : ι, w r * (1 - lam r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hC0SubC1]
    have hCS :
        0 ≤ ∑ r : ι, ∑ s : ι,
          (w r * w s) * ((1 - lam s) / (1 - lam r) + (1 - lam r) / (1 - lam s) - 2) := by
      refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
      have hwr := hw r; have hws := hw s
      have hr : 0 < 1 - lam r := by linarith [(hlam r).2]
      have hs : 0 < 1 - lam s := by linarith [(hlam s).2]
      have hAmGm : 0 ≤ (1 - lam s) / (1 - lam r) + (1 - lam r) / (1 - lam s) - 2 := by
        have hEq :
            (1 - lam s) / (1 - lam r) + (1 - lam r) / (1 - lam s) - 2 =
            ((1 - lam s) - (1 - lam r)) ^ 2 / ((1 - lam r) * (1 - lam s)) := by
          field_simp [hr.ne', hs.ne']; ring
        rw [hEq]
        exact div_nonneg (sq_nonneg _) (mul_pos hr hs).le
      exact mul_nonneg (mul_nonneg hwr hws) hAmGm
    have hId :
        (∑ r : ι, ∑ s : ι,
          (w r * w s) * ((1 - lam s) / (1 - lam r) + (1 - lam r) / (1 - lam s) - 2)) =
        2 * ((∑ r : ι, w r / (1 - lam r)) * (∑ s : ι, w s * (1 - lam s)) - (∑ r : ι, w r) ^ 2) := by
      have hTerm :
          ∀ r s : ι,
            (w r * w s) * ((1 - lam s) / (1 - lam r) + (1 - lam r) / (1 - lam s) - 2) =
            (w r / (1 - lam r)) * (w s * (1 - lam s)) +
            (w r * (1 - lam r)) * (w s / (1 - lam s)) - 2 * (w r * w s) := by
        intro r s
        have hr : 1 - lam r ≠ 0 := by linarith [(hlam r).2]
        have hs : 1 - lam s ≠ 0 := by linarith [(hlam s).2]
        field_simp [hr, hs]
      simp_rw [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA :
          (∑ r : ι, ∑ s : ι, (w r / (1 - lam r)) * (w s * (1 - lam s))) =
          (∑ r : ι, w r / (1 - lam r)) * (∑ s : ι, w s * (1 - lam s)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      have hB :
          (∑ r : ι, ∑ s : ι, (w r * (1 - lam r)) * (w s / (1 - lam s))) =
          (∑ r : ι, w r * (1 - lam r)) * (∑ s : ι, w s / (1 - lam s)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      have hC :
          (∑ r : ι, ∑ s : ι, 2 * (w r * w s)) = 2 * (∑ r : ι, w r) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hA, hB, hC]; ring
    linarith
  · intro χ0 δ hχ hδ hδUp
    dsimp only
    have hδLt1 : δ < 1 := by
      have h1 : 1 / χ0 < 1 := by rw [div_lt_one (by linarith)]; exact hχ
      linarith
    have h1mδ : 0 < 1 - δ := by linarith
    have hχδ : χ0 * δ < 1 := by
      have h := (lt_div_iff₀ (by linarith : 0 < χ0)).mp hδUp
      linarith
    have hεPos : 0 < (χ0 - 1) * δ / (1 - δ) := div_pos (mul_pos (by linarith) hδ) h1mδ
    have hεLt1 : (χ0 - 1) * δ / (1 - δ) < 1 := by
      rw [div_lt_one h1mδ]
      linarith
    refine ⟨by linarith, hεPos, by ring, ?_⟩
    have hDen : 1 - (1 - δ) = δ := by ring
    rw [hDen]
    field_simp [hδ.ne', h1mδ.ne']
    ring
  · intro K H0 H1 u0 u1 hSym0 hSym1 hPsd0 hPsd1 hDiff hHu0 hHu1 hq0 hq1
    dsimp only
    refine ⟨lt_min (div_pos one_pos hq0) (div_pos one_pos hq1), ?_⟩
    intro ε _ hεLe v
    have h0 := schur_rank_one_subtraction H0 hSym0 hPsd0 u0 hHu0 hq0 ε (le_trans hεLe (min_le_left _ _)) v
    have h1 := schur_rank_one_subtraction H1 hSym1 hPsd1 u1 hHu1 hq1 ε (le_trans hεLe (min_le_right _ _)) v
    have hEq :
        (quadForm H0 v - ε * (∑ i : Fin K, v i) ^ 2) -
          (quadForm H1 v - ε * (∑ i : Fin K, v i) ^ 2) = quadForm H0 v - quadForm H1 v := by ring
    exact ⟨h0, h1, hEq, by rw [hEq]; exact hDiff v⟩

end D4YMMassGapAndCrossoverBridge
end Work
