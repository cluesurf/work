module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.D4Roots

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Regge 4-Simplex Calculus, 24-Cell Complex, and Discrete Exterior Calculus

Scope: Three constructive combinatorial, homological, and algebraic theorems for 4D discrete
geometry and Regge calculus:
(1) Exact 24-cell `{3, 4, 3}` f-vector `(V = 24, E = 96, F = 96, C = 24)`: Euler characteristic
    `24 - 96 + 96 - 24 = 0`, self-duality `(V, E, F, C) = (C, F, E, V)`, cube vertex figure (`8`
    vertices, `χ = 2`), octahedral cell facets (`8` triangles, `χ = 2`), direct verification from
    `Work.Base.D4.root24` that every vertex has `8` nearest neighbors (`2 E = 192`), and flat-hinge
    zero deficit for `6` equilateral triangles (`6 * 60 = 360`);
(2) Exact oriented 4-simplex `Δ^4` chain/cochain complex `(5, 10, 10, 5, 1)`: Euler characteristic
    `5 - 10 + 10 - 5 + 1 = 1`, boundary `∂Δ^4` Euler characteristic `0`, explicit signed integer
    coboundary matrices `d_0 (10 × 5)`, `d_1 (10 × 10)`, `d_2 (5 × 10)`, and `d_3 (1 × 5)`, and
    exact nilpotency `d_1 * d_0 = 0`, `d_2 * d_1 = 0`, and `d_3 * d_2 = 0` over `ℤ`;
(3) Exact algebraic Regge deficit and discrete 3+1D Gauss-Codazzi / Israel hypersurface junction
    identities: flat-hinge vanishing iff total dihedral angle equals `2 π` (`360°`), general
    `d`-dimensional trace relation `tr(K - h tr(K)) = (1 - d) tr(K)`, exact `d = 3` Lanczos trace
    `-2 tr(K_jump)`, exact `d = 3` trace-reversal involution, and Israel junction trace relation
    for `K_jump = K_+ - K_-`.

Three public headline theorems:
1. `Work.ReggeDec24Cell.thm_regge_cell24_fvector_self_dual_and_flat_hinge`
2. `Work.ReggeDec24Cell.thm_regge_simplex4_chain_complex_and_coboundary_nilpotency`
3. `Work.ReggeDec24Cell.thm_regge_deficit_and_gauss_codazzi_junction_trace`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace ReggeDec24Cell

/-! ## Section 1: Exact 24-Cell f-Vector, Self-Duality, and `D_4` Nearest-Neighbor Graph -/

/-- Number of vertices of the regular 24-cell `{3, 4, 3}`. -/
def cell24V : ℕ := 24

/-- Number of edges of the regular 24-cell `{3, 4, 3}`. -/
def cell24E : ℕ := 96

/-- Number of triangular 2-faces of the regular 24-cell `{3, 4, 3}`. -/
def cell24F : ℕ := 96

/-- Number of octahedral 3-cells of the regular 24-cell `{3, 4, 3}`. -/
def cell24C : ℕ := 24

/-- Boundary Euler characteristic `V - E + F - C` of the 24-cell (`S^3` boundary). -/
def cell24Euler : ℤ :=
  (cell24V : ℤ) - (cell24E : ℤ) + (cell24F : ℤ) - (cell24C : ℤ)

/-- Vertex-figure cube f-vector `(8, 12, 6)` and its 2-sphere Euler characteristic. -/
def cubeV : ℕ := 8
def cubeE : ℕ := 12
def cubeF : ℕ := 6
def cubeEuler : ℤ := (cubeV : ℤ) - (cubeE : ℤ) + (cubeF : ℤ)

/-- Facet octahedron f-vector `(6, 12, 8)` and its 2-sphere Euler characteristic. -/
def octV : ℕ := 6
def octE : ℕ := 12
def octF : ℕ := 8
def octEuler : ℤ := (octV : ℤ) - (octE : ℤ) + (octF : ℤ)

/-- Integer inner product `u · v` between two `D_4` vertices of the 24-cell. -/
def d4VertexDot (i j : Fin 24) : ℤ :=
  Work.Base.D4.root24 i 0 * Work.Base.D4.root24 j 0 +
  Work.Base.D4.root24 i 1 * Work.Base.D4.root24 j 1 +
  Work.Base.D4.root24 i 2 * Work.Base.D4.root24 j 2 +
  Work.Base.D4.root24 i 3 * Work.Base.D4.root24 j 3

/-- `d4VertexDot` agrees with the `Fin 4` inner-product sum. -/
-- [helper]
theorem d4VertexDot_eq_sum (i j : Fin 24) :
    d4VertexDot i j = ∑ μ : Fin 4, Work.Base.D4.root24 i μ * Work.Base.D4.root24 j μ := by
  simp only [d4VertexDot, Fin.sum_univ_four]

/-- Number of nearest neighbors (`u · v = 1`, squared edge length `2`) of vertex `i` in `D_4`. -/
def d4NeighborCount (i : Fin 24) : ℕ :=
  ((List.finRange 24).filter fun j => decide (d4VertexDot i j = 1)).length

private theorem d4NeighborCount_eq_eight (i : Fin 24) : d4NeighborCount i = 8 := by
  fin_cases i <;> decide

private theorem d4NeighborCount_sum : (∑ i : Fin 24, d4NeighborCount i) = 2 * cell24E := by
  simp only [d4NeighborCount_eq_eight]
  decide

/-- Theorem 1: The regular 24-cell has exact f-vector `(24, 96, 96, 24)`, Euler characteristic `0`,
self-duality `(V, E, F, C) = (C, F, E, V)`, cube vertex figure (`8` vertices) and octahedral cell
facets (`8` triangles) with `χ = 2`, exact `8`-regularity directly on `Work.Base.D4.root24`, and
zero flat-hinge deficit for `6` equilateral triangles (`6 * 60° = 360°`). -/
theorem thm_regge_cell24_fvector_self_dual_and_flat_hinge :
    cell24Euler = 0 ∧
    (cell24V, cell24E, cell24F, cell24C) = (cell24C, cell24F, cell24E, cell24V) ∧
    cubeV = 8 ∧
    octF = 8 ∧
    cubeEuler = 2 ∧
    octEuler = 2 ∧
    cell24V * cubeV = 2 * cell24E ∧
    cell24C * octF = 2 * cell24F ∧
    (∀ i : Fin 24, d4NeighborCount i = 8) ∧
    (∑ i : Fin 24, d4NeighborCount i) = 2 * cell24E ∧
    (6 * 60 : ℤ) = 360 ∧
    (360 : ℚ) - 6 * 60 = 0 ∧
    (2 : ℚ) - 6 * (1 / 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, d4NeighborCount_eq_eight, d4NeighborCount_sum,
    ?_, ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num
  · norm_num

/-! ## Section 2: Oriented 4-Simplex Chain Complex & Exact Coboundary Matrices -/

/-- Euler characteristic `5 - 10 + 10 - 5 + 1 = 1` of the closed 4-simplex `Δ^4`. -/
def simplex4Euler : ℤ :=
  5 - 10 + 10 - 5 + 1

/-- Euler characteristic `5 - 10 + 10 - 5 = 0` of the 3-sphere boundary `∂Δ^4`. -/
def simplex4BoundaryEuler : ℤ :=
  5 - 10 + 10 - 5

/-- Canonical lexicographic ordering of the `10` oriented edges `(a, b)` (`a < b`) of `Δ^4`. -/
def simplex4Edge (e : Fin 10) : ℕ × ℕ :=
  match e.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | _ => (3, 4)

/-- Canonical lexicographic ordering of the `10` oriented triangles `(a, b, c)` (`a < b < c`) of `Δ^4`. -/
def simplex4Tri (f : Fin 10) : ℕ × ℕ × ℕ :=
  match f.val with
  | 0 => (0, 1, 2)
  | 1 => (0, 1, 3)
  | 2 => (0, 1, 4)
  | 3 => (0, 2, 3)
  | 4 => (0, 2, 4)
  | 5 => (0, 3, 4)
  | 6 => (1, 2, 3)
  | 7 => (1, 2, 4)
  | 8 => (1, 3, 4)
  | _ => (2, 3, 4)

/-- Canonical lexicographic ordering of the `5` oriented tetrahedra `(a, b, c, d)` of `Δ^4`. -/
def simplex4Tet (t : Fin 5) : ℕ × ℕ × ℕ × ℕ :=
  match t.val with
  | 0 => (0, 1, 2, 3)
  | 1 => (0, 1, 2, 4)
  | 2 => (0, 1, 3, 4)
  | 3 => (0, 2, 3, 4)
  | _ => (1, 2, 3, 4)

/-- Signed integer entry of `d_0 : C^0(Δ^4) → C^1(Δ^4)` (`(d_0 f)(a, b) = f(b) - f(a)`). -/
def simplex4D0Entry (e : Fin 10) (v : Fin 5) : ℤ :=
  let (a, b) := simplex4Edge e
  if v.val = b then 1 else if v.val = a then -1 else 0

/-- Signed integer entry of `d_1 : C^1(Δ^4) → C^2(Δ^4)` (`(d_1 α)(a, b, c) = α(b,c) - α(a,c) + α(a,b)`). -/
def simplex4D1Entry (f e : Fin 10) : ℤ :=
  let (a, b, c) := simplex4Tri f
  let (u, v) := simplex4Edge e
  if u = b ∧ v = c then 1
  else if u = a ∧ v = c then -1
  else if u = a ∧ v = b then 1
  else 0

/-- Signed integer entry of `d_2 : C^2(Δ^4) → C^3(Δ^4)`. -/
def simplex4D2Entry (t : Fin 5) (f : Fin 10) : ℤ :=
  let (a, b, c, d) := simplex4Tet t
  let (x, y, z) := simplex4Tri f
  if x = b ∧ y = c ∧ z = d then 1
  else if x = a ∧ y = c ∧ z = d then -1
  else if x = a ∧ y = b ∧ z = d then 1
  else if x = a ∧ y = b ∧ z = c then -1
  else 0

/-- Signed integer entry of `d_3 : C^3(Δ^4) → C^4(Δ^4)`. -/
def simplex4D3Entry (_ : Fin 1) (t : Fin 5) : ℤ :=
  match t.val with
  | 0 => 1
  | 1 => -1
  | 2 => 1
  | 3 => -1
  | _ => 1

/-- Explicit signed integer coboundary matrix `d_0 : C^0(Δ^4) → C^1(Δ^4)` (`10 × 5`). -/
def simplex4D0 : Matrix (Fin 10) (Fin 5) ℤ :=
  Matrix.of simplex4D0Entry

/-- Explicit signed integer coboundary matrix `d_1 : C^1(Δ^4) → C^2(Δ^4)` (`10 × 10`). -/
def simplex4D1 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of simplex4D1Entry

/-- Explicit signed integer coboundary matrix `d_2 : C^2(Δ^4) → C^3(Δ^4)` (`5 × 10`). -/
def simplex4D2 : Matrix (Fin 5) (Fin 10) ℤ :=
  Matrix.of simplex4D2Entry

/-- Explicit signed integer coboundary matrix `d_3 : C^3(Δ^4) → C^4(Δ^4)` (`1 × 5`). -/
def simplex4D3 : Matrix (Fin 1) (Fin 5) ℤ :=
  Matrix.of simplex4D3Entry

private theorem simplex4_d1_d0_entry :
    ∀ (f : Fin 10) (v : Fin 5), (∑ e : Fin 10, simplex4D1Entry f e * simplex4D0Entry e v) = 0 := by
  decide

private theorem simplex4_d2_d1_entry :
    ∀ (t : Fin 5) (e : Fin 10), (∑ f : Fin 10, simplex4D2Entry t f * simplex4D1Entry f e) = 0 := by
  decide

private theorem simplex4_d3_d2_entry :
    ∀ (s : Fin 1) (f : Fin 10), (∑ t : Fin 5, simplex4D3Entry s t * simplex4D2Entry t f) = 0 := by
  decide

/-- Theorem 2: The oriented 4-simplex chain complex `(5, 10, 10, 5, 1)` has Euler characteristic
`1` (boundary `0`), and its explicit integer coboundary matrices satisfy exact nilpotency
`d_1 * d_0 = 0`, `d_2 * d_1 = 0`, and `d_3 * d_2 = 0` identically over `ℤ`. -/
theorem thm_regge_simplex4_chain_complex_and_coboundary_nilpotency :
    simplex4Euler = 1 ∧
    simplex4BoundaryEuler = 0 ∧
    simplex4D1 * simplex4D0 = 0 ∧
    simplex4D2 * simplex4D1 = 0 ∧
    simplex4D3 * simplex4D2 = 0 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · ext f v
    simp only [Matrix.mul_apply, Matrix.zero_apply, simplex4D1, simplex4D0, Matrix.of_apply]
    exact simplex4_d1_d0_entry f v
  · ext t e
    simp only [Matrix.mul_apply, Matrix.zero_apply, simplex4D2, simplex4D1, Matrix.of_apply]
    exact simplex4_d2_d1_entry t e
  · ext s f
    simp only [Matrix.mul_apply, Matrix.zero_apply, simplex4D3, simplex4D2, Matrix.of_apply]
    exact simplex4_d3_d2_entry s f

/-! ## Section 3: Algebraic Regge Deficit & Discrete 3+1D Gauss-Codazzi / Israel Junction -/

/-- Regge deficit angle `ε_h / π = 2 - ∑ (θ_h / π)` around a triangular hinge in units of `π`. -/
def reggeDeficitPi (sumThetaPi : ℚ) : ℚ :=
  2 - sumThetaPi

/-- Regge deficit angle `ε_h = 360 - ∑ θ_h` in degrees. -/
def reggeDeficitDeg (sumThetaDeg : ℚ) : ℚ :=
  360 - sumThetaDeg

/-- Regge Einstein-Hilbert hinge action density `A_h * ε_h`. -/
def reggeHingeAction (area deficit : ℚ) : ℚ :=
  area * deficit

/-- Extrinsic curvature jump `K_jump = K_+ - K_-` across a 3D spatial hypersurface. -/
def extrinsicJump (kPlus kMinus : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  kPlus - kMinus

/-- 3D Lanczos-Israel tensor `L = K_jump - tr(K_jump) I_3` in an orthonormal frame (`h = I_3`). -/
def lanczosTensor3 (kJump : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  kJump - Matrix.trace kJump • (1 : Matrix (Fin 3) (Fin 3) ℚ)

/-- General `d`-dimensional spatial trace `tr(K - h tr(K)) = tr(K) - d tr(K)`. -/
def generalLanczosTrace (d trK : ℚ) : ℚ :=
  trK - d * trK

/-- Exact `d = 3` Lanczos trace identity `tr(K_jump - I_3 tr(K_jump)) = -2 tr(K_jump)`. -/
-- [helper]
theorem lanczosTensor3_trace (kJump : Matrix (Fin 3) (Fin 3) ℚ) :
    Matrix.trace (lanczosTensor3 kJump) = -2 * Matrix.trace kJump := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, lanczosTensor3,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  ring

/-- Exact `d = 3` trace-reversal recovery `L - (1/2) tr(L) I_3 = K_jump`. -/
-- [helper]
theorem lanczosTensor3_recover (kJump : Matrix (Fin 3) (Fin 3) ℚ) :
    lanczosTensor3 kJump -
      ((1 : ℚ) / 2) • (Matrix.trace (lanczosTensor3 kJump) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) =
    kJump := by
  rw [lanczosTensor3_trace]
  ext i j
  simp only [lanczosTensor3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Theorem 3: Exact algebraic Regge deficit criteria and discrete 3+1D Gauss-Codazzi / Israel
hypersurface junction identities: flat hinge vanishing iff `∑ θ = 2 π` (`6 * 60° = 360°`),
`d`-dimensional trace relation `tr(K - h tr(K)) = (1 - d) tr(K)` specializing at `d = 3` to
`-2 tr(K_jump)`, exact `d = 3` trace-reversal recovery, and junction trace coupling for
`K_jump = K_+ - K_-`. -/
theorem thm_regge_deficit_and_gauss_codazzi_junction_trace :
    (∀ s : ℚ, reggeDeficitPi s = 0 ↔ s = 2) ∧
    (∀ s : ℚ, 0 < reggeDeficitPi s ↔ s < 2) ∧
    (∀ s : ℚ, reggeDeficitPi s < 0 ↔ 2 < s) ∧
    reggeDeficitDeg (6 * 60) = 0 ∧
    reggeDeficitPi (6 * (1 / 3)) = 0 ∧
    (∀ a s : ℚ, reggeDeficitPi s = 0 → reggeHingeAction a (reggeDeficitPi s) = 0) ∧
    (∀ d trK : ℚ, generalLanczosTrace d trK = (1 - d) * trK) ∧
    (∀ trK : ℚ, generalLanczosTrace 3 trK = -2 * trK) ∧
    (∀ kJump : Matrix (Fin 3) (Fin 3) ℚ,
      Matrix.trace (lanczosTensor3 kJump) = -2 * Matrix.trace kJump) ∧
    (∀ kJump : Matrix (Fin 3) (Fin 3) ℚ,
      lanczosTensor3 kJump -
        ((1 : ℚ) / 2) • (Matrix.trace (lanczosTensor3 kJump) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) =
      kJump) ∧
    (∀ (kPlus kMinus S : Matrix (Fin 3) (Fin 3) ℚ) (eightPiG : ℚ),
      lanczosTensor3 (extrinsicJump kPlus kMinus) = eightPiG • S →
      -2 * Matrix.trace (extrinsicJump kPlus kMinus) = eightPiG * Matrix.trace S) ∧
    (∀ (kPlus kMinus S : Matrix (Fin 3) (Fin 3) ℚ) (eightPiG : ℚ),
      extrinsicJump kPlus kMinus = eightPiG • S →
      Matrix.trace (lanczosTensor3 (extrinsicJump kPlus kMinus)) =
        -2 * (eightPiG * Matrix.trace S)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, lanczosTensor3_trace, lanczosTensor3_recover, ?_, ?_⟩
  · intro s
    unfold reggeDeficitPi
    constructor <;> intro h <;> linarith
  · intro s
    unfold reggeDeficitPi
    constructor <;> intro h <;> linarith
  · intro s
    unfold reggeDeficitPi
    constructor <;> intro h <;> linarith
  · unfold reggeDeficitDeg
    norm_num
  · unfold reggeDeficitPi
    norm_num
  · intro a s hs
    unfold reggeHingeAction
    rw [hs, mul_zero]
  · intro d trK
    unfold generalLanczosTrace
    ring
  · intro trK
    unfold generalLanczosTrace
    ring
  · intro kPlus kMinus S eightPiG hEq
    have hTr := congrArg Matrix.trace hEq
    rw [lanczosTensor3_trace] at hTr
    have hSmul : Matrix.trace (eightPiG • S) = eightPiG * Matrix.trace S := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hSmul] at hTr
    exact hTr
  · intro kPlus kMinus S eightPiG hEq
    rw [lanczosTensor3_trace, hEq]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
    ring

end ReggeDec24Cell
end Work
