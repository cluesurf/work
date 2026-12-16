module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `E_8 = D_4 ⊕ D_4*` Glued by Triality and the Albert Algebra `J_3(𝕆)` for Three Chiral Generations

Constructive formalization resolving the bare `D_4` triality chirality obstruction (`8_v, 8_s, 8_c`
having mixed vector/spinor/cospinor representations) by gluing `E_8` from `D_4 ⊕ D_4` via `D_4`
triality and extracting three identical positive-chirality `16_L` generations under
`E_8 ⊃ E_6 × SU(3)_F ⊃ Spin(10) × U(1)_ψ × SU(3)_F`, together with the exact 27-dimensional
exceptional Jordan (Albert) algebra `J_3(𝕆)` over Cayley-Dickson octonions `𝕆`:

1. `thm_e8_d4_triality_gluing_and_automorphism`:
   - Explicit construction of all `240` roots of `E_8` in doubled integer coordinates `2 r ∈ ℤ^8`
     as the disjoint union `(D_4 ⊕ 0) ⊔ (0 ⊕ D_4) ⊔ (8_v × 8_v) ⊔ (8_s × 8_s) ⊔ (8_c × 8_c)`
     (`24 + 24 + 64 + 64 + 64 = 240`).
   - Exact pairwise distinctness, uniform squared norm `‖2r‖² = 8` (`‖r‖² = 2`), and even
     unimodular inner products `4 ∣ (2r)·(2s)` and `|(2r)·(2s)| ≤ 8` (`(r, s) ∈ {-2, -1, 0, 1, 2}`).
   - Order-3 simultaneous `D_4` triality automorphism `T ⊕ T` (`T³ = I_4`, `Tᵀ T = I_4`) preserving
     `E_8` and cycling `(8_v × 8_v) → (8_c × 8_c) → (8_s × 8_s) → (8_v × 8_v)`.

2. `thm_e8_branching_three_identical_chiral_16L_generations`:
   - Exact root partition of `E_8` under `E_6 × SU(3)_F`: `240 = 72 + 6 + 3 × 27 + 3 × 27`
     (`248 = 78 + 8 + 3·27 + 3·27̄` including the `6 + 2 = 8` Cartan generators).
   - Inside each of the `3` fundamental `SU(3)_F` generations `g ∈ {1, 2, 3}`, exact `U(1)_ψ`
     branching `27 = 16_L(+1) ⊕ 10(-2) ⊕ 1(+4)` with exact anomaly cancellation
     `Tr_{27}(Q_ψ) = 0` and `Tr_{27}(Q_ψ³) = 0`.
   - Exact identity of the `16`-element `Spin(10)` weight set across all three generations, every
     weight lying in `{±1}^5` with an even number of minus signs (`16_L`), resolving the bare `D_4`
     chirality obstruction.
   - Explicit formalization of the `E_8` reality/mirror-generation involution `x ↦ -x` mapping
     `(27, 3)` bijectively onto `(27̄, 3̄)` and flipping `16_L(+1)` to `16̄_L(-1)` (odd minus
     count), proving why isolating chiral `(27, 3)` requires chiral projection or orbifold breaking.

3. `thm_cayley_dickson_octonions_norm_and_alternativity`:
   - Exact Cayley-Dickson octonions `𝕆` over `ℝ` with Degen's 8-square norm multiplicativity
     `N(x y) = N(x) N(y)`, left/right alternativity, flexibility, cyclic associativity of the real
     part `Re((x y) z) = Re(x (y z))`, and explicit non-associativity witness.

4. `thm_albert_algebra_freudenthal_koide_cone_and_hierarchy`:
   - Exact 27-dimensional Albert algebra `J_3(𝕆)` with Jordan trace `T(X)`, quadratic invariant
     `S(X)`, Freudenthal cubic determinant `det(X)`, exact trace-of-square identity
     `T(X²) = T(X)² - 2 S(X)`, and exact traceless-norm identity `‖X_0‖_F² = (2/3) T(X)² - 2 S(X)`.
   - Exact Jordan-Koide cone equivalence: `‖X_0‖_F² = (1/3) T(X)² ↔ T(X)² = 6 S(X)` and for any
     eigenvalues `(λ_1, λ_2, λ_3)` with `λ_1 + λ_2 + λ_3 ≠ 0`,
     `(λ_1² + λ_2² + λ_3²) / (λ_1 + λ_2 + λ_3)² = 2/3 ↔ T² = 6 S`.
   - Exact rank-1 (`S = 0` ⇒ at most one nonzero eigenvalue `(T, 0, 0)`) and rank-2 (`det = 0`,
     `S > 0` ⇒ exactly one zero and two positive eigenvalues) mass-hierarchy theorems.
   - Exact trace of the cubic Cayley-Hamilton polynomial `T(X³ - T(X) X² + S(X) X - det(X) I) = 0`.

5. `thm_e8_d4_triality_albert_three_generations_unified_certificate`:
   - Unified theorem bundling Pillars 1–4.

Does not prove: A dynamical symmetry-breaking mechanism selecting `E_8 → E_6 × SU(3)_F` or a
chiral orbifold/domain-wall projection eliminating the `(27̄, 3̄)` mirror generations; dynamical
selection of the `T² = 6 S` Koide cone; or first-principles derivation of quark and lepton masses.
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace E8D4TrialityAlbertThreeGenerations

/-! ## Section 1: Exact `E_8 = D_4 ⊕ D_4` Glued by `D_4` Triality (`240 = 24 + 24 + 3 × 64`) -/

/-- Exact doubled (`× 2`) integer coordinates of the `24` `D_4` roots `(±2, ±2, 0, 0)` in `ℤ^4`. -/
def d4Root2 (i : Fin 24) (μ : Fin 4) : ℤ :=
  match i.val, μ.val with
  | 0, 0 => 2   | 0, 1 => 2
  | 1, 0 => 2   | 1, 1 => -2
  | 2, 0 => -2  | 2, 1 => 2
  | 3, 0 => -2  | 3, 1 => -2
  | 4, 0 => 2   | 4, 2 => 2
  | 5, 0 => 2   | 5, 2 => -2
  | 6, 0 => -2  | 6, 2 => 2
  | 7, 0 => -2  | 7, 2 => -2
  | 8, 0 => 2   | 8, 3 => 2
  | 9, 0 => 2   | 9, 3 => -2
  | 10, 0 => -2 | 10, 3 => 2
  | 11, 0 => -2 | 11, 3 => -2
  | 12, 1 => 2  | 12, 2 => 2
  | 13, 1 => 2  | 13, 2 => -2
  | 14, 1 => -2 | 14, 2 => 2
  | 15, 1 => -2 | 15, 2 => -2
  | 16, 1 => 2  | 16, 3 => 2
  | 17, 1 => 2  | 17, 3 => -2
  | 18, 1 => -2 | 18, 3 => 2
  | 19, 1 => -2 | 19, 3 => -2
  | 20, 2 => 2  | 20, 3 => 2
  | 21, 2 => 2  | 21, 3 => -2
  | 22, 2 => -2 | 22, 3 => 2
  | 23, 2 => -2 | 23, 3 => -2
  | _, _ => 0

/-- Doubled (`× 2`) integer coordinates of the `8` vector `D_4*` weights `8_v = {±2 e_μ}`. -/
def cosetV2 (i : Fin 8) (μ : Fin 4) : ℤ :=
  match i.val, μ.val with
  | 0, 0 => 2  | 1, 0 => -2
  | 2, 1 => 2  | 3, 1 => -2
  | 4, 2 => 2  | 5, 2 => -2
  | 6, 3 => 2  | 7, 3 => -2
  | _, _ => 0

/-- Doubled (`× 2`) integer coordinates of the `8` spinor `D_4*` weights `8_s` (even minus count). -/
def cosetS2 (i : Fin 8) (μ : Fin 4) : ℤ :=
  match i.val, μ.val with
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => -1
  | 3, 0 => 1  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1
  | 4, 0 => -1 | 4, 1 => 1  | 4, 2 => 1  | 4, 3 => -1
  | 5, 0 => -1 | 5, 1 => 1  | 5, 2 => -1 | 5, 3 => 1
  | 6, 0 => -1 | 6, 1 => -1 | 6, 2 => 1  | 6, 3 => 1
  | 7, 0 => -1 | 7, 1 => -1 | 7, 2 => -1 | 7, 3 => -1
  | _, _ => 0

/-- Doubled (`× 2`) integer coordinates of the `8` cospinor `D_4*` weights `8_c` (odd minus count). -/
def cosetC2 (i : Fin 8) (μ : Fin 4) : ℤ :=
  match i.val, μ.val with
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => -1
  | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => 1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => 1
  | 3, 0 => -1 | 3, 1 => 1  | 3, 2 => 1  | 3, 3 => 1
  | 4, 0 => -1 | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => 1
  | 5, 0 => -1 | 5, 1 => -1 | 5, 2 => 1  | 5, 3 => -1
  | 6, 0 => -1 | 6, 1 => 1  | 6, 2 => -1 | 6, 3 => -1
  | 7, 0 => 1  | 7, 1 => -1 | 7, 2 => -1 | 7, 3 => -1
  | _, _ => 0

/-- Euclidean inner product in `ℤ^4`. -/
def dot4 (u v : Fin 4 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Euclidean inner product in `ℤ^8`. -/
def dot8 (u v : Fin 8 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 +
  u 4 * v 4 + u 5 * v 5 + u 6 * v 6 + u 7 * v 7

/-- Pair two `4D` vectors into an `8D` vector `(u, v) ∈ ℤ^4 ⊕ ℤ^4`. -/
def pair4 (u v : Fin 4 → ℤ) (μ : Fin 8) : ℤ :=
  if h : μ.val < 4 then u ⟨μ.val, h⟩ else v ⟨μ.val - 4, by omega⟩

/-- The zero vector in `ℤ^4`. -/
def zero4 : Fin 4 → ℤ := fun _ => 0

/-- Dot product of paired `4D` vectors splits additively. -/
-- [helper]
theorem dot8_pair4 (u1 v1 u2 v2 : Fin 4 → ℤ) :
    dot8 (pair4 u1 v1) (pair4 u2 v2) = dot4 u1 u2 + dot4 v1 v2 := by
  simp [dot8, dot4, pair4]
  ring

/-- Equality of paired `4D` vectors is componentwise. -/
-- [helper]
theorem pair4_eq_iff (u1 v1 u2 v2 : Fin 4 → ℤ) :
    pair4 u1 v1 = pair4 u2 v2 ↔ u1 = u2 ∧ v1 = v2 := by
  constructor
  · intro h
    constructor
    · funext μ
      have hμ := congrFun h ⟨μ.val, by omega⟩
      simpa [pair4, μ.isLt] using hμ
    · funext μ
      have hμ := congrFun h ⟨μ.val + 4, by omega⟩
      have hnot : ¬ (μ.val + 4 < 4) := by omega
      have hsub : μ.val + 4 - 4 = μ.val := by omega
      simpa [pair4, hnot, hsub] using hμ
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Exact `240` roots of `E_8` in doubled coordinates `2r ∈ ℤ^8`, built as the disjoint union
    `(D_4 ⊕ 0) ⊔ (0 ⊕ D_4) ⊔ (8_v × 8_v) ⊔ (8_s × 8_s) ⊔ (8_c × 8_c)`. -/
def e8Root2 (k : Fin 240) : Fin 8 → ℤ :=
  if h1 : k.val < 24 then
    pair4 (d4Root2 ⟨k.val, h1⟩) zero4
  else if h2 : k.val < 48 then
    pair4 zero4 (d4Root2 ⟨k.val - 24, by omega⟩)
  else if h3 : k.val < 112 then
    pair4 (cosetV2 ⟨(k.val - 48) / 8, by omega⟩) (cosetV2 ⟨(k.val - 48) % 8, by omega⟩)
  else if h4 : k.val < 176 then
    pair4 (cosetS2 ⟨(k.val - 112) / 8, by omega⟩) (cosetS2 ⟨(k.val - 112) % 8, by omega⟩)
  else
    pair4 (cosetC2 ⟨(k.val - 176) / 8, by omega⟩) (cosetC2 ⟨(k.val - 176) % 8, by omega⟩)

/-! ### 4D Building-Block Lemmas (Fast Kernel Verification) -/

-- [helper]
theorem d4Root2_normSq : ∀ i : Fin 24, dot4 (d4Root2 i) (d4Root2 i) = 8 := by decide

-- [helper]
theorem cosetV2_normSq : ∀ i : Fin 8, dot4 (cosetV2 i) (cosetV2 i) = 4 := by decide

-- [helper]
theorem cosetS2_normSq : ∀ i : Fin 8, dot4 (cosetS2 i) (cosetS2 i) = 4 := by decide

-- [helper]
theorem cosetC2_normSq : ∀ i : Fin 8, dot4 (cosetC2 i) (cosetC2 i) = 4 := by decide

-- [helper]
theorem d4Root2_injective : ∀ i j : Fin 24, d4Root2 i = d4Root2 j → i = j := by decide

-- [helper]
theorem cosetV2_injective : ∀ i j : Fin 8, cosetV2 i = cosetV2 j → i = j := by decide

-- [helper]
theorem cosetS2_injective : ∀ i j : Fin 8, cosetS2 i = cosetS2 j → i = j := by decide

-- [helper]
theorem cosetC2_injective : ∀ i j : Fin 8, cosetC2 i = cosetC2 j → i = j := by decide

-- [helper]
theorem d4_disjoint_zero : ∀ i : Fin 24, d4Root2 i ≠ zero4 := by decide

-- [helper]
theorem cosetV_disjoint_zero : ∀ i : Fin 8, cosetV2 i ≠ zero4 := by decide

-- [helper]
theorem cosetS_disjoint_zero : ∀ i : Fin 8, cosetS2 i ≠ zero4 := by decide

-- [helper]
theorem cosetC_disjoint_zero : ∀ i : Fin 8, cosetC2 i ≠ zero4 := by decide

-- [helper]
theorem cosetV_disjoint_d4 : ∀ i : Fin 8, ∀ j : Fin 24, cosetV2 i ≠ d4Root2 j := by decide

-- [helper]
theorem cosetS_disjoint_d4 : ∀ i : Fin 8, ∀ j : Fin 24, cosetS2 i ≠ d4Root2 j := by decide

-- [helper]
theorem cosetC_disjoint_d4 : ∀ i : Fin 8, ∀ j : Fin 24, cosetC2 i ≠ d4Root2 j := by decide

-- [helper]
theorem cosetV_disjoint_S : ∀ i j : Fin 8, cosetV2 i ≠ cosetS2 j := by decide

-- [helper]
theorem cosetV_disjoint_C : ∀ i j : Fin 8, cosetV2 i ≠ cosetC2 j := by decide

-- [helper]
theorem cosetS_disjoint_C : ∀ i j : Fin 8, cosetS2 i ≠ cosetC2 j := by decide

-- [helper]
theorem d4_dot_d4_props :
    ∀ i j : Fin 24,
      (dot4 (d4Root2 i) (d4Root2 j)) % 4 = 0 ∧
      -8 ≤ dot4 (d4Root2 i) (d4Root2 j) ∧ dot4 (d4Root2 i) (d4Root2 j) ≤ 8 := by decide

-- [helper]
theorem d4_dot_V_props :
    ∀ i : Fin 24, ∀ j : Fin 8,
      (dot4 (d4Root2 i) (cosetV2 j)) % 4 = 0 ∧
      -4 ≤ dot4 (d4Root2 i) (cosetV2 j) ∧ dot4 (d4Root2 i) (cosetV2 j) ≤ 4 := by decide

-- [helper]
theorem d4_dot_S_props :
    ∀ i : Fin 24, ∀ j : Fin 8,
      (dot4 (d4Root2 i) (cosetS2 j)) % 4 = 0 ∧
      -4 ≤ dot4 (d4Root2 i) (cosetS2 j) ∧ dot4 (d4Root2 i) (cosetS2 j) ≤ 4 := by decide

-- [helper]
theorem d4_dot_C_props :
    ∀ i : Fin 24, ∀ j : Fin 8,
      (dot4 (d4Root2 i) (cosetC2 j)) % 4 = 0 ∧
      -4 ≤ dot4 (d4Root2 i) (cosetC2 j) ∧ dot4 (d4Root2 i) (cosetC2 j) ≤ 4 := by decide

-- [helper]
theorem V_dot_V_props :
    ∀ i j : Fin 8,
      (dot4 (cosetV2 i) (cosetV2 j)) % 4 = 0 ∧
      -4 ≤ dot4 (cosetV2 i) (cosetV2 j) ∧ dot4 (cosetV2 i) (cosetV2 j) ≤ 4 := by decide

-- [helper]
theorem S_dot_S_props :
    ∀ i j : Fin 8,
      (dot4 (cosetS2 i) (cosetS2 j)) % 4 = 0 ∧
      -4 ≤ dot4 (cosetS2 i) (cosetS2 j) ∧ dot4 (cosetS2 i) (cosetS2 j) ≤ 4 := by decide

-- [helper]
theorem C_dot_C_props :
    ∀ i j : Fin 8,
      (dot4 (cosetC2 i) (cosetC2 j)) % 4 = 0 ∧
      -4 ≤ dot4 (cosetC2 i) (cosetC2 j) ∧ dot4 (cosetC2 i) (cosetC2 j) ≤ 4 := by decide

-- [helper]
theorem V_dot_S_props :
    ∀ i j : Fin 8,
      (dot4 (cosetV2 i) (cosetS2 j)) % 4 = 2 ∧
      -2 ≤ dot4 (cosetV2 i) (cosetS2 j) ∧ dot4 (cosetV2 i) (cosetS2 j) ≤ 2 := by decide

-- [helper]
theorem V_dot_C_props :
    ∀ i j : Fin 8,
      (dot4 (cosetV2 i) (cosetC2 j)) % 4 = 2 ∧
      -2 ≤ dot4 (cosetV2 i) (cosetC2 j) ∧ dot4 (cosetV2 i) (cosetC2 j) ≤ 2 := by decide

-- [helper]
theorem S_dot_C_props :
    ∀ i j : Fin 8,
      (dot4 (cosetS2 i) (cosetC2 j)) % 4 = 2 ∧
      -2 ≤ dot4 (cosetS2 i) (cosetC2 j) ∧ dot4 (cosetS2 i) (cosetC2 j) ≤ 2 := by decide

-- [helper]
theorem dot4_comm (u v : Fin 4 → ℤ) : dot4 u v = dot4 v u := by
  simp [dot4]; ring

-- [helper]
theorem dot4_zero_left (v : Fin 4 → ℤ) : dot4 zero4 v = 0 := by
  simp [dot4, zero4]

-- [helper]
theorem dot4_zero_right (u : Fin 4 → ℤ) : dot4 u zero4 = 0 := by
  simp [dot4, zero4]

/-- Every `E_8` root constructed from `D_4 ⊕ D_4` + triality cosets has squared norm `‖2r‖² = 8`
    (equivalently `‖r‖² = 2`). -/
-- [helper]
theorem e8Root2_normSq_eq_eight (k : Fin 240) : dot8 (e8Root2 k) (e8Root2 k) = 8 := by
  unfold e8Root2
  split_ifs with h1 h2 h3 h4
  · rw [dot8_pair4, d4Root2_normSq, dot4_zero_left]; rfl
  · rw [dot8_pair4, dot4_zero_left, d4Root2_normSq]; rfl
  · rw [dot8_pair4, cosetV2_normSq, cosetV2_normSq]; rfl
  · rw [dot8_pair4, cosetS2_normSq, cosetS2_normSq]; rfl
  · rw [dot8_pair4, cosetC2_normSq, cosetC2_normSq]; rfl

/-- All `240` `E_8` roots are pairwise distinct (`e8Root2` is injective). -/
-- [helper]
theorem e8Root2_injective : Function.Injective e8Root2 := by
  intro i j hij
  unfold e8Root2 at hij
  split_ifs at hij with hi1 hi2 hi3 hi4 hj1 hj2 hj3 hj4
  all_goals rw [pair4_eq_iff] at hij
  · have h := d4Root2_injective _ _ hij.1; exact Fin.ext (by simpa using congrArg Fin.val h)
  · exact absurd hij.1 (d4_disjoint_zero _)
  · exact absurd hij.2.symm (cosetV_disjoint_zero _)
  · exact absurd hij.2.symm (cosetS_disjoint_zero _)
  · exact absurd hij.2.symm (cosetC_disjoint_zero _)
  · exact absurd hij.1.symm (d4_disjoint_zero _)
  · have h := d4Root2_injective _ _ hij.2; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · exact absurd hij.1.symm (cosetV_disjoint_zero _)
  · exact absurd hij.1.symm (cosetS_disjoint_zero _)
  · exact absurd hij.1.symm (cosetC_disjoint_zero _)
  · exact absurd hij.2 (cosetV_disjoint_zero _)
  · exact absurd hij.1 (cosetV_disjoint_zero _)
  · have h1 := cosetV2_injective _ _ hij.1
    have h2 := cosetV2_injective _ _ hij.2
    have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    dsimp at hv1 hv2; exact Fin.ext (by omega)
  · exact absurd hij.1 (cosetV_disjoint_S _ _)
  · exact absurd hij.1 (cosetV_disjoint_C _ _)
  · exact absurd hij.2 (cosetS_disjoint_zero _)
  · exact absurd hij.1 (cosetS_disjoint_zero _)
  · exact absurd hij.1.symm (cosetV_disjoint_S _ _)
  · have h1 := cosetS2_injective _ _ hij.1
    have h2 := cosetS2_injective _ _ hij.2
    have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    dsimp at hv1 hv2; exact Fin.ext (by omega)
  · exact absurd hij.1 (cosetS_disjoint_C _ _)
  · exact absurd hij.2 (cosetC_disjoint_zero _)
  · exact absurd hij.1 (cosetC_disjoint_zero _)
  · exact absurd hij.1.symm (cosetV_disjoint_C _ _)
  · exact absurd hij.1.symm (cosetS_disjoint_C _ _)
  · have h1 := cosetC2_injective _ _ hij.1
    have h2 := cosetC2_injective _ _ hij.2
    have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    dsimp at hv1 hv2; exact Fin.ext (by omega)

/-- Every pair of `E_8` roots has exact integer inner product `(r, s) ∈ {-2, -1, 0, 1, 2}`,
    equivalently `4 ∣ (2r)·(2s)` and `-8 ≤ (2r)·(2s) ≤ 8`. -/
-- [helper]
theorem e8Root2_even_unimodular_inner_products (i j : Fin 240) :
    (dot8 (e8Root2 i) (e8Root2 j)) % 4 = 0 ∧
    -8 ≤ dot8 (e8Root2 i) (e8Root2 j) ∧
    dot8 (e8Root2 i) (e8Root2 j) ≤ 8 := by
  unfold e8Root2
  split_ifs with hi1 hi2 hi3 hi4 hj1 hj2 hj3 hj4
  all_goals rw [dot8_pair4]
  · rw [dot4_zero_left]; simpa using d4_dot_d4_props _ _
  · rw [dot4_zero_left, dot4_zero_right]; omega
  · rw [dot4_zero_left]; have h := d4_dot_V_props ⟨i.val, hi1⟩ ⟨(j.val - 48) / 8, by omega⟩; omega
  · rw [dot4_zero_left]; have h := d4_dot_S_props ⟨i.val, hi1⟩ ⟨(j.val - 112) / 8, by omega⟩; omega
  · rw [dot4_zero_left]; have h := d4_dot_C_props ⟨i.val, hi1⟩ ⟨(j.val - 176) / 8, by omega⟩; omega
  · rw [dot4_zero_left, dot4_zero_right]; omega
  · rw [dot4_zero_left]; simpa using d4_dot_d4_props _ _
  · rw [dot4_zero_left]; have h := d4_dot_V_props ⟨i.val - 24, by omega⟩ ⟨(j.val - 48) % 8, by omega⟩; omega
  · rw [dot4_zero_left]; have h := d4_dot_S_props ⟨i.val - 24, by omega⟩ ⟨(j.val - 112) % 8, by omega⟩; omega
  · rw [dot4_zero_left]; have h := d4_dot_C_props ⟨i.val - 24, by omega⟩ ⟨(j.val - 176) % 8, by omega⟩; omega
  · rw [dot4_zero_right, dot4_comm]; have h := d4_dot_V_props ⟨j.val, by omega⟩ ⟨(i.val - 48) / 8, by omega⟩; omega
  · rw [dot4_zero_right, dot4_comm]; have h := d4_dot_V_props ⟨j.val - 24, by omega⟩ ⟨(i.val - 48) % 8, by omega⟩; omega
  · have h1 := V_dot_V_props ⟨(i.val - 48) / 8, by omega⟩ ⟨(j.val - 48) / 8, by omega⟩
    have h2 := V_dot_V_props ⟨(i.val - 48) % 8, by omega⟩ ⟨(j.val - 48) % 8, by omega⟩; omega
  · have h1 := V_dot_S_props ⟨(i.val - 48) / 8, by omega⟩ ⟨(j.val - 112) / 8, by omega⟩
    have h2 := V_dot_S_props ⟨(i.val - 48) % 8, by omega⟩ ⟨(j.val - 112) % 8, by omega⟩; omega
  · have h1 := V_dot_C_props ⟨(i.val - 48) / 8, by omega⟩ ⟨(j.val - 176) / 8, by omega⟩
    have h2 := V_dot_C_props ⟨(i.val - 48) % 8, by omega⟩ ⟨(j.val - 176) % 8, by omega⟩; omega
  · rw [dot4_zero_right, dot4_comm]; have h := d4_dot_S_props ⟨j.val, by omega⟩ ⟨(i.val - 112) / 8, by omega⟩; omega
  · rw [dot4_zero_right, dot4_comm]; have h := d4_dot_S_props ⟨j.val - 24, by omega⟩ ⟨(i.val - 112) % 8, by omega⟩; omega
  · rw [dot4_comm (cosetS2 _) (cosetV2 _), dot4_comm (cosetS2 _) (cosetV2 _)]
    have h1 := V_dot_S_props ⟨(j.val - 48) / 8, by omega⟩ ⟨(i.val - 112) / 8, by omega⟩
    have h2 := V_dot_S_props ⟨(j.val - 48) % 8, by omega⟩ ⟨(i.val - 112) % 8, by omega⟩; omega
  · have h1 := S_dot_S_props ⟨(i.val - 112) / 8, by omega⟩ ⟨(j.val - 112) / 8, by omega⟩
    have h2 := S_dot_S_props ⟨(i.val - 112) % 8, by omega⟩ ⟨(j.val - 112) % 8, by omega⟩; omega
  · have h1 := S_dot_C_props ⟨(i.val - 112) / 8, by omega⟩ ⟨(j.val - 176) / 8, by omega⟩
    have h2 := S_dot_C_props ⟨(i.val - 112) % 8, by omega⟩ ⟨(j.val - 176) % 8, by omega⟩; omega
  · rw [dot4_zero_right, dot4_comm]; have h := d4_dot_C_props ⟨j.val, by omega⟩ ⟨(i.val - 176) / 8, by omega⟩; omega
  · rw [dot4_zero_right, dot4_comm]; have h := d4_dot_C_props ⟨j.val - 24, by omega⟩ ⟨(i.val - 176) % 8, by omega⟩; omega
  · rw [dot4_comm (cosetC2 _) (cosetV2 _), dot4_comm (cosetC2 _) (cosetV2 _)]
    have h1 := V_dot_C_props ⟨(j.val - 48) / 8, by omega⟩ ⟨(i.val - 176) / 8, by omega⟩
    have h2 := V_dot_C_props ⟨(j.val - 48) % 8, by omega⟩ ⟨(i.val - 176) % 8, by omega⟩; omega
  · rw [dot4_comm (cosetC2 _) (cosetS2 _), dot4_comm (cosetC2 _) (cosetS2 _)]
    have h1 := S_dot_C_props ⟨(j.val - 112) / 8, by omega⟩ ⟨(i.val - 176) / 8, by omega⟩
    have h2 := S_dot_C_props ⟨(j.val - 112) % 8, by omega⟩ ⟨(i.val - 176) % 8, by omega⟩; omega
  · have h1 := C_dot_C_props ⟨(i.val - 176) / 8, by omega⟩ ⟨(j.val - 176) / 8, by omega⟩
    have h2 := C_dot_C_props ⟨(i.val - 176) % 8, by omega⟩ ⟨(j.val - 176) % 8, by omega⟩; omega

/-- Scaled (`× 2`) integer matrix of the order-3 `D_4` triality outer automorphism `T ∈ Out(D_4)`. -/
def trialityMat2 (i j : Fin 4) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => -1
  | 3, 0 => -1 | 3, 1 => 1  | 3, 2 => 1  | 3, 3 => -1
  | _, _ => 0

/-- Apply the order-3 `D_4` triality operator `T` to a doubled `4D` vector `v ∈ ℤ^4`. -/
def applyTriality4 (v : Fin 4 → ℤ) (i : Fin 4) : ℤ :=
  (trialityMat2 i 0 * v 0 + trialityMat2 i 1 * v 1 +
   trialityMat2 i 2 * v 2 + trialityMat2 i 3 * v 3) / 2

/-- Apply the simultaneous diagonal triality `T ⊕ T` to an `8D` vector `(u, v) ∈ ℤ^4 ⊕ ℤ^4`. -/
def applyTriality8 (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  pair4 (applyTriality4 fun μ => x ⟨μ.val, by omega⟩)
        (applyTriality4 fun μ => x ⟨μ.val + 4, by omega⟩)

/-- `T` is orthogonal (`(2T)ᵀ (2T) = 4 I_4`) and has exact order 3 (`(2T)³ = 8 I_4`). -/
-- [helper]
theorem trialityMat2_orthog_and_order3 :
    (∀ i j : Fin 4,
      (∑ k : Fin 4, trialityMat2 k i * trialityMat2 k j) = if i = j then 4 else 0) ∧
    (∀ i j : Fin 4,
      (∑ k : Fin 4, ∑ l : Fin 4,
        trialityMat2 i k * trialityMat2 k l * trialityMat2 l j) = if i = j then 8 else 0) := by
  decide

/-- `T` maps `D_4` into `D_4` and cycles the three `D_4*` cosets `8_v → 8_c → 8_s → 8_v`. -/
-- [helper]
theorem applyTriality4_sector_action :
    (∀ i : Fin 24, ∃ j : Fin 24, applyTriality4 (d4Root2 i) = d4Root2 j) ∧
    (∀ i : Fin 8, ∃ j : Fin 8, applyTriality4 (cosetV2 i) = cosetC2 j) ∧
    (∀ i : Fin 8, ∃ j : Fin 8, applyTriality4 (cosetC2 i) = cosetS2 j) ∧
    (∀ i : Fin 8, ∃ j : Fin 8, applyTriality4 (cosetS2 i) = cosetV2 j) ∧
    applyTriality4 zero4 = zero4 := by
  decide

/-- Theorem 1: Exact `E_8 = D_4 ⊕ D_4` gluing by `D_4` triality (`24 + 24 + 3 × 64 = 240`),
    even unimodular root-system verification, and `T ⊕ T` invariance cycling the three
    `64`-root triality-glued sectors `(8_v × 8_v) → (8_c × 8_c) → (8_s × 8_s) → (8_v × 8_v)`. -/
theorem thm_e8_d4_triality_gluing_and_automorphism :
    Function.Injective e8Root2 ∧
    (∀ k : Fin 240, dot8 (e8Root2 k) (e8Root2 k) = 8) ∧
    (∀ i j : Fin 240,
      (dot8 (e8Root2 i) (e8Root2 j)) % 4 = 0 ∧
      -8 ≤ dot8 (e8Root2 i) (e8Root2 j) ∧
      dot8 (e8Root2 i) (e8Root2 j) ≤ 8) ∧
    (∀ k : Fin 240, ∃ k' : Fin 240, applyTriality8 (e8Root2 k) = e8Root2 k') ∧
    (∀ a b : Fin 8, ∃ a' b' : Fin 8,
      applyTriality8 (pair4 (cosetV2 a) (cosetV2 b)) = pair4 (cosetC2 a') (cosetC2 b')) ∧
    (∀ a b : Fin 8, ∃ a' b' : Fin 8,
      applyTriality8 (pair4 (cosetC2 a) (cosetC2 b)) = pair4 (cosetS2 a') (cosetS2 b')) ∧
    (∀ a b : Fin 8, ∃ a' b' : Fin 8,
      applyTriality8 (pair4 (cosetS2 a) (cosetS2 b)) = pair4 (cosetV2 a') (cosetV2 b')) := by
  have hact := applyTriality4_sector_action
  have hpair : ∀ u v : Fin 4 → ℤ,
      applyTriality8 (pair4 u v) = pair4 (applyTriality4 u) (applyTriality4 v) := by
    intro u v
    unfold applyTriality8
    have hL : (fun μ : Fin 4 => pair4 u v ⟨μ.val, by omega⟩) = u := by
      funext μ; simp [pair4, μ.isLt]
    have hR : (fun μ : Fin 4 => pair4 u v ⟨μ.val + 4, by omega⟩) = v := by
      funext μ
      have hnot : ¬ (μ.val + 4 < 4) := by omega
      have hsub : μ.val + 4 - 4 = μ.val := by omega
      simp [pair4, hnot, hsub]
    rw [hL, hR]
  refine ⟨e8Root2_injective, e8Root2_normSq_eq_eight, e8Root2_even_unimodular_inner_products, ?_, ?_, ?_, ?_⟩
  · intro k
    unfold e8Root2
    split_ifs with h1 h2 h3 h4
    · rw [hpair, hact.2.2.2.2]
      obtain ⟨j, hj⟩ := hact.1 ⟨k.val, h1⟩
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      simp only [j.isLt, ↓reduceDIte, hj]
    · rw [hpair, hact.2.2.2.2]
      obtain ⟨j, hj⟩ := hact.1 ⟨k.val - 24, by omega⟩
      refine ⟨⟨j.val + 24, by omega⟩, ?_⟩
      have hlt1 : ¬ (j.val + 24 < 24) := by omega
      have hlt2 : j.val + 24 < 48 := by omega
      have hsub : j.val + 24 - 24 = j.val := by omega
      simp only [hlt1, hlt2, ↓reduceDIte, hsub, hj]
    · rw [hpair]
      obtain ⟨a', ha'⟩ := hact.2.1 ⟨(k.val - 48) / 8, by omega⟩
      obtain ⟨b', hb'⟩ := hact.2.1 ⟨(k.val - 48) % 8, by omega⟩
      refine ⟨⟨176 + 8 * a'.val + b'.val, by omega⟩, ?_⟩
      have h1' : ¬ (176 + 8 * a'.val + b'.val < 24) := by omega
      have h2' : ¬ (176 + 8 * a'.val + b'.val < 48) := by omega
      have h3' : ¬ (176 + 8 * a'.val + b'.val < 112) := by omega
      have h4' : ¬ (176 + 8 * a'.val + b'.val < 176) := by omega
      have hdiv : (176 + 8 * a'.val + b'.val - 176) / 8 = a'.val := by omega
      have hmod : (176 + 8 * a'.val + b'.val - 176) % 8 = b'.val := by omega
      simp only [h1', h2', h3', h4', ↓reduceDIte, hdiv, hmod, ha', hb']
    · rw [hpair]
      obtain ⟨a', ha'⟩ := hact.2.2.2.1 ⟨(k.val - 112) / 8, by omega⟩
      obtain ⟨b', hb'⟩ := hact.2.2.2.1 ⟨(k.val - 112) % 8, by omega⟩
      refine ⟨⟨48 + 8 * a'.val + b'.val, by omega⟩, ?_⟩
      have h1' : ¬ (48 + 8 * a'.val + b'.val < 24) := by omega
      have h2' : ¬ (48 + 8 * a'.val + b'.val < 48) := by omega
      have h3' : 48 + 8 * a'.val + b'.val < 112 := by omega
      have hdiv : (48 + 8 * a'.val + b'.val - 48) / 8 = a'.val := by omega
      have hmod : (48 + 8 * a'.val + b'.val - 48) % 8 = b'.val := by omega
      simp only [h1', h2', h3', ↓reduceDIte, hdiv, hmod, ha', hb']
    · rw [hpair]
      obtain ⟨a', ha'⟩ := hact.2.2.1 ⟨(k.val - 176) / 8, by omega⟩
      obtain ⟨b', hb'⟩ := hact.2.2.1 ⟨(k.val - 176) % 8, by omega⟩
      refine ⟨⟨112 + 8 * a'.val + b'.val, by omega⟩, ?_⟩
      have h1' : ¬ (112 + 8 * a'.val + b'.val < 24) := by omega
      have h2' : ¬ (112 + 8 * a'.val + b'.val < 48) := by omega
      have h3' : ¬ (112 + 8 * a'.val + b'.val < 112) := by omega
      have h4' : 112 + 8 * a'.val + b'.val < 176 := by omega
      have hdiv : (112 + 8 * a'.val + b'.val - 112) / 8 = a'.val := by omega
      have hmod : (112 + 8 * a'.val + b'.val - 112) % 8 = b'.val := by omega
      simp only [h1', h2', h3', h4', ↓reduceDIte, hdiv, hmod, ha', hb']
  · intro a b; rw [hpair]; obtain ⟨a', ha'⟩ := hact.2.1 a; obtain ⟨b', hb'⟩ := hact.2.1 b
    exact ⟨a', b', by rw [ha', hb']⟩
  · intro a b; rw [hpair]; obtain ⟨a', ha'⟩ := hact.2.2.1 a; obtain ⟨b', hb'⟩ := hact.2.2.1 b
    exact ⟨a', b', by rw [ha', hb']⟩
  · intro a b; rw [hpair]; obtain ⟨a', ha'⟩ := hact.2.2.2.1 a; obtain ⟨b', hb'⟩ := hact.2.2.2.1 b
    exact ⟨a', b', by rw [ha', hb']⟩

/-! ## Section 2: `E_8 ⊃ E_6 × SU(3)_F ⊃ Spin(10) × U(1)_ψ × SU(3)_F` ⇒ `3 × 16_L` Chiral Generations -/

/-- `SU(3)_F` Dynkin labels `(w_1, w_2) = (r · (e_5 - e_6), r · (e_6 - e_7))` on doubled `E_8`
    coordinates `2r ∈ ℤ^8`. -/
def su3Weight (x : Fin 8 → ℤ) : ℤ × ℤ :=
  ((x 5 - x 6) / 2, (x 6 - x 7) / 2)

/-- `U(1)_ψ` charge `q_ψ = -(x_5 + x_6 + x_7)` orthogonal to both `Spin(10)` (coords `0..4`) and
    `SU(3)_F` (`e_5 - e_6`, `e_6 - e_7`). -/
def qPsi (x : Fin 8 → ℤ) : ℤ :=
  -(x 5 + x 6 + x 7)

/-- Projection of an `E_8` root onto the `Spin(10)` Cartan coordinates `(x_0, x_1, x_2, x_3, x_4)`. -/
def spin10Weight (x : Fin 8 → ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (x 0, x 1, x 2, x 3, x 4)

/-- Predicate asserting a `Spin(10)` weight lies in the positive-chirality `16_L` spinor hypercube
    `{±1}^5` with an even number of minus signs (product `+1`). -/
def isSpin10Chiral16L (w : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (a, b, c, d, e) := w
  (a = 1 || a = -1) && (b = 1 || b = -1) && (c = 1 || c = -1) &&
  (d = 1 || d = -1) && (e = 1 || e = -1) && (a * b * c * d * e == 1)

/-- Predicate asserting a `Spin(10)` weight lies in the opposite-chirality `16̄_L` spinor hypercube
    `{±1}^5` with an odd number of minus signs (product `-1`). -/
def isSpin10AntiChiral16Bar (w : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (a, b, c, d, e) := w
  (a = 1 || a = -1) && (b = 1 || b = -1) && (c = 1 || c = -1) &&
  (d = 1 || d = -1) && (e = 1 || e = -1) && (a * b * c * d * e == -1)

/-- The `3` weights of the fundamental `3` of `SU(3)_F`. -/
def su3FundWeight (g : Fin 3) : ℤ × ℤ :=
  match g.val with
  | 0 => (1, 0)
  | 1 => (-1, 1)
  | _ => (0, -1)

/-- The `3` weights of the anti-fundamental `3̄` of `SU(3)_F`. -/
def su3AntiFundWeight (g : Fin 3) : ℤ × ℤ :=
  match g.val with
  | 0 => (-1, 0)
  | 1 => (1, -1)
  | _ => (0, 1)

/-- The `6` nonzero roots of the adjoint `8` of `SU(3)_F`. -/
def isSU3RootWeight (w : ℤ × ℤ) : Bool :=
  w == (2, -1) || w == (-1, 2) || w == (1, 1) ||
  w == (-2, 1) || w == (1, -2) || w == (-1, -1)

/-- `E_6` root indices inside `Fin 240` (`SU(3)_F` weight `(0, 0)`). -/
def e6RootSet : Finset (Fin 240) :=
  Finset.univ.filter fun k => su3Weight (e8Root2 k) = (0, 0)

/-- `SU(3)_F` root indices inside `Fin 240`. -/
def su3RootSet : Finset (Fin 240) :=
  Finset.univ.filter fun k => isSU3RootWeight (su3Weight (e8Root2 k)) = true

/-- Generation `g ∈ {0, 1, 2}` `27`-multiplet indices inside `(27, 3)`. -/
def gen27Set (g : Fin 3) : Finset (Fin 240) :=
  Finset.univ.filter fun k => su3Weight (e8Root2 k) = su3FundWeight g

/-- Mirror generation `g ∈ {0, 1, 2}` `27̄`-multiplet indices inside `(27̄, 3̄)`. -/
def antiGen27Set (g : Fin 3) : Finset (Fin 240) :=
  Finset.univ.filter fun k => su3Weight (e8Root2 k) = su3AntiFundWeight g

/-- Chiral `16_L(+1)` subset of generation `g`. -/
def gen16LSet (g : Fin 3) : Finset (Fin 240) :=
  (gen27Set g).filter fun k => qPsi (e8Root2 k) = 1

/-- Vector `10(-2)` subset of generation `g`. -/
def gen10Set (g : Fin 3) : Finset (Fin 240) :=
  (gen27Set g).filter fun k => qPsi (e8Root2 k) = -2

/-- Singlet `1(+4)` subset of generation `g`. -/
def gen1Set (g : Fin 3) : Finset (Fin 240) :=
  (gen27Set g).filter fun k => qPsi (e8Root2 k) = 4

/-- Exact `E_8 ⊃ E_6 × SU(3)_F` root counts: `72 + 6 + 3 × 27 + 3 × 27 = 240`. -/
-- [helper]
theorem e8_branching_root_counts :
    e6RootSet.card = 72 ∧
    su3RootSet.card = 6 ∧
    (∀ g : Fin 3, (gen27Set g).card = 27) ∧
    (∀ g : Fin 3, (antiGen27Set g).card = 27) ∧
    (∀ g : Fin 3, (gen16LSet g).card = 16 ∧ (gen10Set g).card = 10 ∧ (gen1Set g).card = 1) := by
  decide

set_option maxRecDepth 2048 in
/-- Exact `U(1)_ψ` anomaly cancellation (`Tr_{27}(Q_ψ) = 0`, `Tr_{27}(Q_ψ³) = 0`) and positive
    chirality `16_L` across all three generations `g ∈ {0, 1, 2}`. -/
-- [helper]
theorem e8_three_generations_anomalies_and_chirality :
    (∀ g : Fin 3, (∑ k ∈ gen27Set g, qPsi (e8Root2 k)) = 0) ∧
    (∀ g : Fin 3, (∑ k ∈ gen27Set g, (qPsi (e8Root2 k)) ^ 3) = 0) ∧
    (∀ g : Fin 3, ∀ k ∈ gen16LSet g, isSpin10Chiral16L (spin10Weight (e8Root2 k)) = true) := by
  decide

/-- Explicit map transporting any `16_L` root from generation `g1` to the matching `16_L` root
    in generation `g2` with the exact same `Spin(10)` weight `(x_0, x_1, x_2, x_3, x_4)`. -/
def shiftGen16LIdx (g2 : Fin 3) (k : Fin 240) : Fin 240 :=
  if h1 : 112 ≤ k.val ∧ k.val < 176 then
    let a := (k.val - 112) / 8
    let b := if g2.val = 0 then 1 else if g2.val = 1 then 2 else 3
    ⟨112 + 8 * a + b, by dsimp [a, b]; split_ifs <;> omega⟩
  else if h2 : 176 ≤ k.val then
    let a := (k.val - 176) / 8
    let b := if g2.val = 0 then 6 else if g2.val = 1 then 5 else 4
    ⟨176 + 8 * a + b, by dsimp [a, b]; split_ifs <;> omega⟩
  else k

/-- Explicit negation involution index on `Fin 240` satisfying `e8Root2 (e8NegIdx k) = -e8Root2 k`. -/
def e8NegIdx (k : Fin 240) : Fin 240 :=
  if h1 : k.val < 24 then
    ⟨(k.val / 4) * 4 + (3 - k.val % 4), by omega⟩
  else if h2 : k.val < 48 then
    let r := k.val - 24
    ⟨24 + (r / 4) * 4 + (3 - r % 4), by omega⟩
  else if h3 : k.val < 112 then
    let r := k.val - 48
    let a := r / 8
    let b := r % 8
    let a' := (a / 2) * 2 + (1 - a % 2)
    let b' := (b / 2) * 2 + (1 - b % 2)
    ⟨48 + 8 * a' + b', by omega⟩
  else if h4 : k.val < 176 then
    let r := k.val - 112
    let a := r / 8
    let b := r % 8
    ⟨112 + 8 * (7 - a) + (7 - b), by omega⟩
  else
    let r := k.val - 176
    let a := r / 8
    let b := r % 8
    let a' := (a + 4) % 8
    let b' := (b + 4) % 8
    ⟨176 + 8 * a' + b', by omega⟩

set_option maxRecDepth 2048 in
/-- Every `16_L` `Spin(10)` weight in generation `g1` appears identically in generation `g2`,
    and all `16` weights inside each generation are pairwise distinct. -/
-- [helper]
theorem e8_three_generations_same_spin10_weights :
    (∀ g1 g2 : Fin 3, ∀ k1 ∈ gen16LSet g1,
      ∃ k2 ∈ gen16LSet g2, spin10Weight (e8Root2 k1) = spin10Weight (e8Root2 k2)) ∧
    (∀ g : Fin 3, ∀ k1 ∈ gen16LSet g, ∀ k2 ∈ gen16LSet g,
      spin10Weight (e8Root2 k1) = spin10Weight (e8Root2 k2) → k1 = k2) := by
  constructor
  · intro g1 g2 k1 hk1
    refine ⟨shiftGen16LIdx g2 k1, ?_, ?_⟩
    · revert g1 g2 k1 hk1
      decide
    · revert g1 g2 k1 hk1
      decide
  · intro g k1 hk1 k2 hk2 heq
    have hinj : ∀ g : Fin 3, ∀ k1 k2 : Fin 240,
        k1 ∈ gen16LSet g → k2 ∈ gen16LSet g →
        spin10Weight (e8Root2 k1) = spin10Weight (e8Root2 k2) → k1 = k2 := by
      intro g' k1' k2' h1' h2' hsw
      apply e8Root2_injective
      have h567 : ∀ g'' : Fin 3, ∀ k : Fin 240,
          k ∈ gen16LSet g'' →
          (e8Root2 k 5, e8Root2 k 6, e8Root2 k 7) =
            match g''.val with | 0 => (1, -1, -1) | 1 => (-1, 1, -1) | _ => (-1, -1, 1) := by
        decide
      have ha := h567 g' k1' h1'
      have hb := h567 g' k2' h2'
      have htail : (e8Root2 k1' 5, e8Root2 k1' 6, e8Root2 k1' 7) =
          (e8Root2 k2' 5, e8Root2 k2' 6, e8Root2 k2' 7) := ha.trans hb.symm
      funext μ
      fin_cases μ
      · exact congrArg (fun t => t.1) hsw
      · exact congrArg (fun t => t.2.1) hsw
      · exact congrArg (fun t => t.2.2.1) hsw
      · exact congrArg (fun t => t.2.2.2.1) hsw
      · exact congrArg (fun t => t.2.2.2.2) hsw
      · exact congrArg (fun t => t.1) htail
      · exact congrArg (fun t => t.2.1) htail
      · exact congrArg (fun t => t.2.2) htail
    exact hinj g k1 k2 hk1 hk2 heq

set_option maxRecDepth 2048 in
/-- Mirror-generation reality involution: for every `16_L(+1)` state in `(27, 3)`, its exact
    negative `-r` is an `E_8` root in the mirror sector `(27̄, 3̄)` with `q_ψ = -1` and opposite
    `Spin(10)` chirality `16̄_L` (odd number of minus signs). -/
-- [helper]
theorem e8_mirror_generation_involution :
    ∀ g : Fin 3, ∀ k ∈ gen16LSet g,
      ∃ k' ∈ antiGen27Set g,
        (∀ μ : Fin 8, e8Root2 k' μ = -e8Root2 k μ) ∧
        qPsi (e8Root2 k') = -1 ∧
        isSpin10AntiChiral16Bar (spin10Weight (e8Root2 k')) = true := by
  intro g k hk
  refine ⟨e8NegIdx k, ?_, ?_, ?_, ?_⟩
  · revert g k hk; decide
  · revert g k hk; decide
  · revert g k hk; decide
  · revert g k hk; decide

/-- Theorem 2: Exact `E_8 ⊃ E_6 × SU(3)_F ⊃ Spin(10) × U(1)_ψ × SU(3)_F` branching yielding
    three identical positive-chirality `16_L` generations (`248 = 78 + 8 + 3·27 + 3·27̄`),
    exact `U(1)_ψ` anomaly cancellation, and the explicit mirror-generation involution. -/
theorem thm_e8_branching_three_identical_chiral_16L_generations :
    (e6RootSet.card = 72 ∧ su3RootSet.card = 6 ∧
      (∀ g : Fin 3, (gen27Set g).card = 27 ∧ (antiGen27Set g).card = 27) ∧
      e6RootSet.card + su3RootSet.card +
        (∑ g : Fin 3, (gen27Set g).card) + (∑ g : Fin 3, (antiGen27Set g).card) = 240) ∧
    (∀ g : Fin 3, (gen16LSet g).card = 16 ∧ (gen10Set g).card = 10 ∧ (gen1Set g).card = 1) ∧
    (∀ g : Fin 3, (∑ k ∈ gen27Set g, qPsi (e8Root2 k)) = 0 ∧
      (∑ k ∈ gen27Set g, (qPsi (e8Root2 k)) ^ 3) = 0) ∧
    (∀ g : Fin 3, ∀ k ∈ gen16LSet g, isSpin10Chiral16L (spin10Weight (e8Root2 k)) = true) ∧
    ((∀ g1 g2 : Fin 3, ∀ k1 ∈ gen16LSet g1,
        ∃ k2 ∈ gen16LSet g2, spin10Weight (e8Root2 k1) = spin10Weight (e8Root2 k2)) ∧
     (∀ g : Fin 3, ∀ k1 ∈ gen16LSet g, ∀ k2 ∈ gen16LSet g,
        spin10Weight (e8Root2 k1) = spin10Weight (e8Root2 k2) → k1 = k2)) ∧
    (∀ g : Fin 3, ∀ k ∈ gen16LSet g,
      ∃ k' ∈ antiGen27Set g,
        (∀ μ : Fin 8, e8Root2 k' μ = -e8Root2 k μ) ∧
        qPsi (e8Root2 k') = -1 ∧
        isSpin10AntiChiral16Bar (spin10Weight (e8Root2 k')) = true) := by
  obtain ⟨he6, hsu3, hg27, hag27, hsplit⟩ := e8_branching_root_counts
  obtain ⟨hlin, hcub, hchiral⟩ := e8_three_generations_anomalies_and_chirality
  refine ⟨⟨he6, hsu3, fun g => ⟨hg27 g, hag27 g⟩, ?_⟩, hsplit,
    fun g => ⟨hlin g, hcub g⟩, hchiral, e8_three_generations_same_spin10_weights,
    e8_mirror_generation_involution⟩
  rw [he6, hsu3]
  simp [hg27, hag27]

/-! ## Section 3: Exact Cayley-Dickson Octonions `𝕆` (8-Square Identity & Alternativity) -/

/-- Exact Hamilton quaternion `ℍ` over `ℝ`. -/
@[ext]
structure Quat where
  a0 : ℝ
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ

/-- Quaternion addition. -/
def Quat.add (x y : Quat) : Quat :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩

/-- Quaternion subtraction. -/
def Quat.sub (x y : Quat) : Quat :=
  ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3⟩

/-- Quaternion negation. -/
def Quat.neg (x : Quat) : Quat :=
  ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩

/-- Quaternion conjugation. -/
def Quat.conj (x : Quat) : Quat :=
  ⟨x.a0, -x.a1, -x.a2, -x.a3⟩

/-- Quaternion multiplication. -/
def Quat.mul (x y : Quat) : Quat :=
  ⟨x.a0 * y.a0 - x.a1 * y.a1 - x.a2 * y.a2 - x.a3 * y.a3,
   x.a0 * y.a1 + x.a1 * y.a0 + x.a2 * y.a3 - x.a3 * y.a2,
   x.a0 * y.a2 - x.a1 * y.a3 + x.a2 * y.a0 + x.a3 * y.a1,
   x.a0 * y.a3 + x.a1 * y.a2 - x.a2 * y.a1 + x.a3 * y.a0⟩

/-- Quaternion squared norm. -/
def Quat.normSq (x : Quat) : ℝ :=
  x.a0 ^ 2 + x.a1 ^ 2 + x.a2 ^ 2 + x.a3 ^ 2

/-- Exact Cayley-Dickson octonion `𝕆 = ℍ ⊕ ℍ` over `ℝ`. -/
@[ext]
structure Oct where
  p : Quat
  q : Quat

/-- Octonion zero. -/
def Oct.zero : Oct := ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

/-- Octonion addition. -/
def Oct.add (x y : Oct) : Oct := ⟨x.p.add y.p, x.q.add y.q⟩

/-- Octonion scalar multiplication. -/
def Oct.smul (c : ℝ) (x : Oct) : Oct :=
  ⟨⟨c * x.p.a0, c * x.p.a1, c * x.p.a2, c * x.p.a3⟩,
   ⟨c * x.q.a0, c * x.q.a1, c * x.q.a2, c * x.q.a3⟩⟩

/-- Cayley-Dickson octonion conjugation `(p, q)̄ = (p̄, -q)`. -/
def Oct.conj (x : Oct) : Oct := ⟨x.p.conj, x.q.neg⟩

/-- Cayley-Dickson octonion multiplication `(p, q)(r, s) = (p r - s̄ q, s p + q r̄)`. -/
def Oct.mul (x y : Oct) : Oct :=
  ⟨(x.p.mul y.p).sub (y.q.conj.mul x.q), (y.q.mul x.p).add (x.q.mul y.p.conj)⟩

/-- Octonion real part. -/
def Oct.re (x : Oct) : ℝ := x.p.a0

/-- Octonion squared Euclidean norm `N(x) = ∑_{i=0}^7 x_i²`. -/
def Oct.normSq (x : Oct) : ℝ := x.p.normSq + x.q.normSq

/-- Degen's 8-square identity: `N(x y) = N(x) N(y)` for all `x, y ∈ 𝕆`. -/
-- [helper]
theorem oct_normSq_mul (x y : Oct) : (x.mul y).normSq = x.normSq * y.normSq := by
  simp only [Oct.mul, Oct.normSq, Quat.normSq, Quat.mul, Quat.sub, Quat.add, Quat.conj]
  ring

/-- Left alternativity of `𝕆`: `(x x) y = x (x y)`. -/
-- [helper]
theorem oct_left_alternative (x y : Oct) : (x.mul x).mul y = x.mul (x.mul y) := by
  ext <;> simp only [Oct.mul, Quat.mul, Quat.sub, Quat.add, Quat.conj] <;> ring

/-- Right alternativity of `𝕆`: `(y x) x = y (x x)`. -/
-- [helper]
theorem oct_right_alternative (x y : Oct) : (y.mul x).mul x = y.mul (x.mul x) := by
  ext <;> simp only [Oct.mul, Quat.mul, Quat.sub, Quat.add, Quat.conj] <;> ring

/-- Flexibility of `𝕆`: `(x y) x = x (y x)`. -/
-- [helper]
theorem oct_flexible (x y : Oct) : (x.mul y).mul x = x.mul (y.mul x) := by
  ext <;> simp only [Oct.mul, Quat.mul, Quat.sub, Quat.add, Quat.conj] <;> ring

/-- Commutativity of the octonionic real part `Re(x y) = Re(y x)`. -/
-- [helper]
theorem oct_re_mul_comm (x y : Oct) : (x.mul y).re = (y.mul x).re := by
  simp only [Oct.mul, Oct.re, Quat.mul, Quat.sub, Quat.conj]
  ring

/-- Associativity of the octonionic real part `Re((x y) z) = Re(x (y z))`, ensuring the
    Freudenthal cubic term `2 Re((x_1 x_2) x_3)` is unambiguous. -/
-- [helper]
theorem oct_re_mul_assoc (x y z : Oct) : ((x.mul y).mul z).re = (x.mul (y.mul z)).re := by
  simp only [Oct.mul, Oct.re, Quat.mul, Quat.sub, Quat.add, Quat.conj]
  ring

/-- Non-associativity witness in `𝕆`: `(e_1 e_2) e_4 ≠ e_1 (e_2 e_4)`. -/
-- [helper]
theorem oct_nonassociative : ∃ x y z : Oct, (x.mul y).mul z ≠ x.mul (y.mul z) := by
  refine ⟨⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩, ?_⟩
  intro h
  have hq3 := congrArg (fun o : Oct => o.q.a3) h
  simp [Oct.mul, Quat.mul, Quat.sub, Quat.add, Quat.conj] at hq3
  linarith

/-- Theorem 3: Exact Cayley-Dickson octonions `𝕆` satisfy Degen's 8-square norm multiplicativity,
    left/right alternativity, flexibility, real-part associativity/commutativity, and genuine
    non-associativity. -/
theorem thm_cayley_dickson_octonions_norm_and_alternativity :
    (∀ x y : Oct, (x.mul y).normSq = x.normSq * y.normSq) ∧
    (∀ x y : Oct, (x.mul x).mul y = x.mul (x.mul y)) ∧
    (∀ x y : Oct, (y.mul x).mul x = y.mul (x.mul x)) ∧
    (∀ x y : Oct, (x.mul y).mul x = x.mul (y.mul x)) ∧
    (∀ x y z : Oct, ((x.mul y).mul z).re = (x.mul (y.mul z)).re) ∧
    (∃ x y z : Oct, (x.mul y).mul z ≠ x.mul (y.mul z)) :=
  ⟨oct_normSq_mul, oct_left_alternative, oct_right_alternative,
   oct_flexible, oct_re_mul_assoc, oct_nonassociative⟩

/-! ## Section 4: `27`-Dimensional Albert Algebra `J_3(𝕆)`, Freudenthal Determinant & Koide Cone -/

/-- Element `X ∈ J_3(𝕆)` of the `27`-dimensional exceptional Jordan (Albert) algebra of `3 × 3`
    Hermitian octonionic matrices: `3` real diagonals `(d1, d2, d3)` and `3` off-diagonal
    octonions `(x1, x2, x3)` (`X_{23} = x1`, `X_{31} = x2`, `X_{12} = x3`). -/
@[ext]
structure Albert where
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  x1 : Oct
  x2 : Oct
  x3 : Oct

/-- Identity matrix `I ∈ J_3(𝕆)`. -/
def Albert.one : Albert := ⟨1, 1, 1, Oct.zero, Oct.zero, Oct.zero⟩

/-- Addition in `J_3(𝕆)`. -/
def Albert.add (X Y : Albert) : Albert :=
  ⟨X.d1 + Y.d1, X.d2 + Y.d2, X.d3 + Y.d3,
   X.x1.add Y.x1, X.x2.add Y.x2, X.x3.add Y.x3⟩

/-- Scalar multiplication in `J_3(𝕆)`. -/
def Albert.smul (c : ℝ) (X : Albert) : Albert :=
  ⟨c * X.d1, c * X.d2, c * X.d3,
   X.x1.smul c, X.x2.smul c, X.x3.smul c⟩

/-- Jordan trace `T(X) = ξ_1 + ξ_2 + ξ_3`. -/
def Albert.trace (X : Albert) : ℝ :=
  X.d1 + X.d2 + X.d3

/-- Quadratic Jordan invariant `S(X) = ξ_1 ξ_2 + ξ_2 ξ_3 + ξ_3 ξ_1 - N(x_1) - N(x_2) - N(x_3)`. -/
def Albert.quadInv (X : Albert) : ℝ :=
  X.d1 * X.d2 + X.d2 * X.d3 + X.d3 * X.d1 - X.x1.normSq - X.x2.normSq - X.x3.normSq

/-- Freudenthal cubic determinant
    `det(X) = ξ_1 ξ_2 ξ_3 - ξ_1 N(x_1) - ξ_2 N(x_2) - ξ_3 N(x_3) + 2 Re((x_1 x_2) x_3)`. -/
def Albert.det (X : Albert) : ℝ :=
  X.d1 * X.d2 * X.d3 - X.d1 * X.x1.normSq - X.d2 * X.x2.normSq - X.d3 * X.x3.normSq +
  2 * ((X.x1.mul X.x2).mul X.x3).re

/-- Exact Jordan square `X² = X ∘ X` in `J_3(𝕆)`. -/
def Albert.sq (X : Albert) : Albert :=
  ⟨X.d1 ^ 2 + X.x3.normSq + X.x2.normSq,
   X.d2 ^ 2 + X.x3.normSq + X.x1.normSq,
   X.d3 ^ 2 + X.x2.normSq + X.x1.normSq,
   (X.x1.smul (X.d2 + X.d3)).add (X.x3.conj.mul X.x2.conj),
   (X.x2.smul (X.d3 + X.d1)).add (X.x1.conj.mul X.x3.conj),
   (X.x3.smul (X.d1 + X.d2)).add (X.x2.conj.mul X.x1.conj)⟩

/-- Traceless part `X_0 = X - (T(X)/3) I ∈ J_3(𝕆)`. -/
noncomputable def Albert.traceless (X : Albert) : Albert :=
  X.add (Albert.one.smul (-(X.trace / 3)))

/-- Exact Jordan trace of the square: `T(X²) = T(X)² - 2 S(X)`. -/
-- [helper]
theorem albert_trace_sq (X : Albert) : X.sq.trace = X.trace ^ 2 - 2 * X.quadInv := by
  simp only [Albert.sq, Albert.trace, Albert.quadInv]
  ring

/-- Exact Frobenius norm squared of the traceless part `X_0`:
    `‖X_0‖_F² = T(X_0²) = (2/3) T(X)² - 2 S(X)`. -/
-- [helper]
theorem albert_traceless_normSq (X : Albert) :
    X.traceless.sq.trace = (2 / 3 : ℝ) * X.trace ^ 2 - 2 * X.quadInv := by
  simp only [Albert.traceless, Albert.add, Albert.smul, Albert.one, Albert.sq, Albert.trace,
    Albert.quadInv, Oct.zero, Oct.add, Oct.smul, Oct.normSq, Quat.add, Quat.normSq]
  ring

/-- Exact Jordan-Koide `45°` cone characterization in `J_3(𝕆)`:
    `‖X_0‖_F² = (1/3) T(X)² ↔ T(X)² = 6 S(X)`. -/
-- [helper]
theorem albert_koide_cone_iff (X : Albert) :
    X.traceless.sq.trace = (1 / 3 : ℝ) * X.trace ^ 2 ↔ X.trace ^ 2 = 6 * X.quadInv := by
  rw [albert_traceless_normSq]
  constructor <;> intro h <;> linarith

/-- Exact algebraic Koide ratio characterization for any three real eigenvalues `(λ_1, λ_2, λ_3)`
    with `λ_1 + λ_2 + λ_3 ≠ 0` (modeling `λ_i = √m_i ≥ 0`):
    `(λ_1² + λ_2² + λ_3²) / (λ_1 + λ_2 + λ_3)² = 2/3` iff `T² = 6 S`. -/
-- [helper]
theorem koide_ratio_eq_two_thirds_iff (l1 l2 l3 : ℝ) (hsum : l1 + l2 + l3 ≠ 0) :
    (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) / (l1 + l2 + l3) ^ 2 = 2 / 3 ↔
    (l1 + l2 + l3) ^ 2 = 6 * (l1 * l2 + l2 * l3 + l3 * l1) := by
  have hsq : (l1 + l2 + l3) ^ 2 ≠ 0 := pow_ne_zero 2 hsum
  rw [div_eq_iff hsq]
  constructor <;> intro h <;> linarith

/-- Exact rank-1 primitive idempotent hierarchy theorem: for non-negative eigenvalues
    `λ_1, λ_2, λ_3 ≥ 0`, `S = λ_1 λ_2 + λ_2 λ_3 + λ_3 λ_1 = 0` holds if and only if at least
    two eigenvalues vanish identically (yielding the rank-1 spectrum `(T, 0, 0)`). -/
-- [helper]
theorem albert_rank1_hierarchy (l1 l2 l3 : ℝ) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ l3) :
    l1 * l2 + l2 * l3 + l3 * l1 = 0 ↔
    (l1 = 0 ∧ l2 = 0) ∨ (l2 = 0 ∧ l3 = 0) ∨ (l3 = 0 ∧ l1 = 0) := by
  constructor
  · intro hS
    have h12 : 0 ≤ l1 * l2 := mul_nonneg h1 h2
    have h23 : 0 ≤ l2 * l3 := mul_nonneg h2 h3
    have h31 : 0 ≤ l3 * l1 := mul_nonneg h3 h1
    have h12z : l1 * l2 = 0 := by linarith
    have h23z : l2 * l3 = 0 := by linarith
    have h31z : l3 * l1 = 0 := by linarith
    rcases mul_eq_zero.mp h12z with rfl | rfl
    · rcases mul_eq_zero.mp h23z with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rcases mul_eq_zero.mp h31z with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- Exact rank-2 hierarchy theorem: for `λ_1, λ_2, λ_3 ≥ 0`, `det = λ_1 λ_2 λ_3 = 0` and
    `S = λ_1 λ_2 + λ_2 λ_3 + λ_3 λ_1 > 0` hold if and only if one eigenvalue vanishes while the
    other two are strictly positive. -/
-- [helper]
theorem albert_rank2_hierarchy (l1 l2 l3 : ℝ) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ l3) :
    (l1 * l2 * l3 = 0 ∧ 0 < l1 * l2 + l2 * l3 + l3 * l1) ↔
    (l1 = 0 ∧ 0 < l2 ∧ 0 < l3) ∨
    (l2 = 0 ∧ 0 < l1 ∧ 0 < l3) ∨
    (l3 = 0 ∧ 0 < l1 ∧ 0 < l2) := by
  constructor
  · rintro ⟨hdet, hS⟩
    rcases mul_eq_zero.mp hdet with h12 | rfl
    · rcases mul_eq_zero.mp h12 with rfl | rfl
      · refine Or.inl ⟨rfl, ?_, ?_⟩
        · by_contra hle; have h2z : l2 = 0 := by linarith
          rw [h2z] at hS; linarith
        · by_contra hle; have h3z : l3 = 0 := by linarith
          rw [h3z] at hS; linarith
      · refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
        · by_contra hle; have h1z : l1 = 0 := by linarith
          rw [h1z] at hS; linarith
        · by_contra hle; have h3z : l3 = 0 := by linarith
          rw [h3z] at hS; linarith
    · refine Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)
      · by_contra hle; have h1z : l1 = 0 := by linarith
        rw [h1z] at hS; linarith
      · by_contra hle; have h2z : l2 = 0 := by linarith
        rw [h2z] at hS; linarith
  · rintro (⟨rfl, hp2, hp3⟩ | ⟨rfl, hp1, hp3⟩ | ⟨rfl, hp1, hp2⟩)
    · exact ⟨by ring, by nlinarith⟩
    · exact ⟨by ring, by nlinarith⟩
    · exact ⟨by ring, by nlinarith⟩

/-- Trace of the Jordan cube `T(X³) = T(X ∘ X²)` in `J_3(𝕆)`, computed directly from the
    Hermitian inner product `∑_i X_{ii} (X²)_{ii} + 2 ∑_{i<j} Re(X_{ij} (X²)_{ij}̄)`. -/
def Albert.traceCube (X : Albert) : ℝ :=
  let Y := X.sq
  X.d1 * Y.d1 + X.d2 * Y.d2 + X.d3 * Y.d3 +
  2 * (X.x1.mul Y.x1.conj).re +
  2 * (X.x2.mul Y.x2.conj).re +
  2 * (X.x3.mul Y.x3.conj).re

/-- Exact Newton-Freudenthal cubic trace identity in `J_3(𝕆)`:
    `T(X³) - T(X) T(X²) + S(X) T(X) - 3 det(X) = 0`
    (equivalently `T(X³ - T(X) X² + S(X) X - det(X) I) = 0`) for EVERY `X ∈ J_3(𝕆)`. -/
-- [helper]
theorem albert_cayley_hamilton_trace (X : Albert) :
    X.traceCube - X.trace * X.sq.trace + X.quadInv * X.trace - 3 * X.det = 0 := by
  simp only [Albert.traceCube, Albert.sq, Albert.trace, Albert.quadInv, Albert.det,
    Oct.mul, Oct.add, Oct.smul, Oct.conj, Oct.re, Oct.normSq,
    Quat.mul, Quat.add, Quat.sub, Quat.neg, Quat.conj, Quat.normSq]
  ring

/-- Theorem 4: Exact `27`-dimensional Albert algebra `J_3(𝕆)` invariants, Jordan-Koide `45°` cone
    equivalence `‖X_0‖_F² = (1/3) T(X)² ↔ T(X)² = 6 S(X)`, rank-1/rank-2 hierarchy theorems, and
    exact Newton-Freudenthal cubic trace identity. -/
theorem thm_albert_algebra_freudenthal_koide_cone_and_hierarchy :
    (∀ X : Albert, X.sq.trace = X.trace ^ 2 - 2 * X.quadInv) ∧
    (∀ X : Albert, X.traceless.sq.trace = (1 / 3 : ℝ) * X.trace ^ 2 ↔ X.trace ^ 2 = 6 * X.quadInv) ∧
    (∀ l1 l2 l3 : ℝ, l1 + l2 + l3 ≠ 0 →
      ((l1 ^ 2 + l2 ^ 2 + l3 ^ 2) / (l1 + l2 + l3) ^ 2 = 2 / 3 ↔
       (l1 + l2 + l3) ^ 2 = 6 * (l1 * l2 + l2 * l3 + l3 * l1))) ∧
    (∀ l1 l2 l3 : ℝ, 0 ≤ l1 → 0 ≤ l2 → 0 ≤ l3 →
      (l1 * l2 + l2 * l3 + l3 * l1 = 0 ↔
       (l1 = 0 ∧ l2 = 0) ∨ (l2 = 0 ∧ l3 = 0) ∨ (l3 = 0 ∧ l1 = 0))) ∧
    (∀ l1 l2 l3 : ℝ, 0 ≤ l1 → 0 ≤ l2 → 0 ≤ l3 →
      ((l1 * l2 * l3 = 0 ∧ 0 < l1 * l2 + l2 * l3 + l3 * l1) ↔
       (l1 = 0 ∧ 0 < l2 ∧ 0 < l3) ∨
       (l2 = 0 ∧ 0 < l1 ∧ 0 < l3) ∨
       (l3 = 0 ∧ 0 < l1 ∧ 0 < l2))) ∧
    (∀ X : Albert, X.traceCube - X.trace * X.sq.trace + X.quadInv * X.trace - 3 * X.det = 0) :=
  ⟨albert_trace_sq, albert_koide_cone_iff, koide_ratio_eq_two_thirds_iff,
   albert_rank1_hierarchy, albert_rank2_hierarchy, albert_cayley_hamilton_trace⟩

/-! ## Section 5: Unified Certificate Theorem -/

/-- Theorem 5: Unified certificate combining `E_8 = D_4 ⊕ D_4` triality gluing, `E_8 ⊃ E_6 × SU(3)_F`
    branching to three identical chiral `16_L` generations with explicit mirror involution,
    Cayley-Dickson octonion norm/alternativity, and the `27`-dimensional Albert algebra `J_3(𝕆)`
    Freudenthal cubic determinant, Jordan-Koide cone, and rank-1/rank-2 hierarchy theorems. -/
theorem thm_e8_d4_triality_albert_three_generations_unified_certificate :
    (Function.Injective e8Root2 ∧
      (∀ k : Fin 240, dot8 (e8Root2 k) (e8Root2 k) = 8) ∧
      (∀ k : Fin 240, ∃ k' : Fin 240, applyTriality8 (e8Root2 k) = e8Root2 k')) ∧
    (e6RootSet.card = 72 ∧ su3RootSet.card = 6 ∧
      (∀ g : Fin 3, (gen16LSet g).card = 16 ∧ (gen10Set g).card = 10 ∧ (gen1Set g).card = 1) ∧
      (∀ g1 g2 : Fin 3, ∀ k1 ∈ gen16LSet g1,
        ∃ k2 ∈ gen16LSet g2, spin10Weight (e8Root2 k1) = spin10Weight (e8Root2 k2))) ∧
    ((∀ x y : Oct, (x.mul y).normSq = x.normSq * y.normSq) ∧
      (∀ x y : Oct, (x.mul x).mul y = x.mul (x.mul y)) ∧
      (∃ x y z : Oct, (x.mul y).mul z ≠ x.mul (y.mul z))) ∧
    ((∀ X : Albert, X.traceless.sq.trace = (1 / 3 : ℝ) * X.trace ^ 2 ↔
        X.trace ^ 2 = 6 * X.quadInv) ∧
      (∀ X : Albert, X.traceCube - X.trace * X.sq.trace + X.quadInv * X.trace - 3 * X.det = 0)) := by
  have h1 := thm_e8_d4_triality_gluing_and_automorphism
  have h2 := thm_e8_branching_three_identical_chiral_16L_generations
  have h3 := thm_cayley_dickson_octonions_norm_and_alternativity
  have h4 := thm_albert_algebra_freudenthal_koide_cone_and_hierarchy
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.2.1⟩,
    ⟨h2.1.1, h2.1.2.1, h2.2.1, h2.2.2.2.2.1.1⟩,
    ⟨h3.1, h3.2.1, h3.2.2.2.2.2⟩,
    ⟨h4.2.1, h4.2.2.2.2.2⟩⟩

end E8D4TrialityAlbertThreeGenerations
end Work
