module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.D4Roots
public import Work.ReggeDec24Cell
public import Work.D4CurvedHodgeAndHorosphereGravity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interacting Two-Loop Pure Yang-Mills Polyakov Potentials on the 24-Cell, Linearized Regge-Einstein Bianchi & Spin-2 Lichnerowicz Positivity, and Higher-Dimensional Modular Locality

Scope: Six constructive algebraic, spectral, representation-theoretic, and analytic theorems
extending `Work.ReggeDec24Cell`, `Work.D4CurvedHodgeAndHorosphereGravity`, and
`Work.ModularLocalityAndGapBootstrap` without duplicating their results:
(1) Exact `SU(N)` Cartan-Weyl double-index thermal 2-loop color-trace identity
    `∑_{¬(a=b=c)} 1 = N (N^2 - 1)` with exact large-`N` scaling `1 - 1 / N^2`, exact `SU(2)`
    Levi-Civita structure-constant identity, exact `U(1)` (`N = 1`) and free-theory (`g = 0`)
    vanishing negative controls, and the exact Landau-Ginzburg first-order versus second-order
    Polyakov deconfinement trichotomy (`a_c = b^2 / (4 c)` for `b > 0` vs continuous transition
    for `b ≤ 0`);
(2) Exact 1-form Hodge decomposition counts on `∂C_{24}` (`1 + 23 = 24`, `23 + 73 = 96`,
    `rank(d_0) = 23` exact longitudinal modes and `73` coexact transverse modes), exact algebraic
    mutual annihilation `L_ex * L_coex = 0` and Symanzik polynomial additivity
    `P(L_ex + L_coex) = P(L_ex) + P(L_coex)` for any cochain complex with `d_1 * d_0 = 0`, and
    the exact Symanzik ghost-free positivity threshold `1 + c_2 λ > 0`;
(3) Exact discrete simplicial Schläfli-Bianchi variational conservation theorem
    (`(∀ ξ, ⟨G, D ξ⟩ = 0) ↔ Dᵀ G = 0`), exact symmetry, linearized diffeomorphism invariance
    `G^{(1)}(K; K_μ ξ_ν + K_ν ξ_μ) = 0`, and exact contracted Bianchi identity
    `∑_μ K_μ G^{(1)}_{μν}(K; h) = 0` for arbitrary 4D wavevector or `D_4` difference symbol `K`,
    paired with exact `Δ^4` coboundary adjoint conservation `d_0ᵀ (d_1ᵀ y) = 0`;
(4) Exact 4D transverse-traceless spin-2 Lichnerowicz kinetic positivity
    `h : G^{(1)}(k; h) = (1/2) |k|^2 ‖h‖_F^2 > 0`, exact `D_4` fourth-order `O(4)` isotropic
    dispersion directly on `Work.Base.D4.root24`, exact conformal-mode negative kinetic sign
    `-3 |k|^2 φ^2`, and the exact Barnes-Rivers spin-0 inverse-propagator determinant theorem
    `det(2 D_0(p^2)) = m^2 (2 (α - 1) p^2 + (1 - 4 α) m^2)`, proving exact `α = 1` Fierz-Pauli
    ghost decoupling (`det = -3 m^4`) versus exact `-1 / 2` ghost residue for every detuning
    `α ≠ 1`;
(5) Exact linked-cluster / Baker-Campbell-Hausdorff `k ≥ 3` nonlocal modular tail bounds
    `∑_{k=r}^{r+M-1} C_0 η^{k-2} ≤ C_0 η^{r-2} / (1 - η)`, quadratic `O((g / Δ)^2)` Frobenius
    suppression of the `≥ 3`-body fraction `f_{≥3}`, and exact dimensional coordination hierarchy
    `6 : 12 : 24` (`1 : 2 : 4`) across `2D A_2`, `3D D_3`, and `4D D_4`;
(6) Exact `n`-qubit Pauli-weight nonlocal fractions for `n ∈ {4, 5, 6, 7}` (`63/85`, `306/341`,
    `438/455`, `5391/5461`), an explicit constructive pure-nonlocal `n`-body modular operator
    counterexample with `f_1 = 0`, `f_2 = 0`, `f_{≥3} = 1`, and a universal volume-law dominance
    lower bound `f_{≥3}^{Haar}(n) ≥ 63 / 85 > 1 / 2` for every `n ≥ 4`.

Does not prove: Nonperturbative continuum confinement of 4D `SU(N)` Yang-Mills, full 3-loop
1PI AMMPV continuum renormalization on smooth `S^3`, nonlinear stability of 4D quantum Regge
gravity, or continuum interacting `3+1D` Bisognano-Wichmann wedge duality.

Six public headline theorems:
1. `Work.Cell24YMPolyakovReggeAndModular.thm_ym_sun_double_index_color_trace_and_abelian_zero`
2. `Work.Cell24YMPolyakovReggeAndModular.thm_cell24_hodge_one_form_exact_coexact_decomposition_and_symanzik`
3. `Work.Cell24YMPolyakovReggeAndModular.thm_regge_linearized_bianchi_and_schlafli_conservation`
4. `Work.Cell24YMPolyakovReggeAndModular.thm_d4_spin2_lichnerowicz_positivity_and_fierz_pauli_ghost_wall`
5. `Work.Cell24YMPolyakovReggeAndModular.thm_bch_cluster_modular_locality_bound_and_gap_scaling`
6. `Work.Cell24YMPolyakovReggeAndModular.thm_modular_volume_law_scrambling_counterexample_and_pauli_weight_wall`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace Cell24YMPolyakovReggeAndModular

open Work.Base.D4
open Work.ReggeDec24Cell
open Work.D4CurvedHodgeAndHorosphereGravity

/-! ## Section 1: Exact `SU(N)` Two-Loop Color Trace & Landau-Ginzburg Polyakov Trichotomy -/

/-- Exact `SU(N)` Cartan-Weyl double-index thermal 2-loop sum over color triples `(a, b, c)`,
excluding the commuting diagonal triples `a = b = c` (`U(1)` Cartan kernel). -/
def polyakovDoubleIndexSum (N : ℕ) (F : ℚ → ℚ → ℚ → ℚ) (α : Fin N → ℚ) : ℚ :=
  ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
    if a = b ∧ b = c then 0 else F (α a - α b) (α b - α c) (α c - α a)

/-- Explicit `SU(2)` Levi-Civita structure constant `ε_{ABC}` on `Fin 3`. -/
def su2Eps (a b c : Fin 3) : ℤ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Explicit `SU(2)` root-phase assignment for Cartan holonomy `diag(θ, -θ)`:
root `0` carries `2θ`, root `1` carries `-2θ`, Cartan `2` carries `0`. -/
def su2RootPhase (θ : ℚ) (a : Fin 3) : ℚ :=
  match a.val with
  | 0 => 2 * θ
  | 1 => -2 * θ
  | _ => 0

/-- Direct `SU(2)` structure-constant sum `∑_{A,B,C} (ε_{ABC})^2 F(φ_A, φ_B, φ_C)`. -/
def su2StructConstSum (F : ℚ → ℚ → ℚ → ℚ) (θ : ℚ) : ℚ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    ((su2Eps a b c : ℚ) ^ 2) * F (su2RootPhase θ a) (su2RootPhase θ b) (su2RootPhase θ c)

/-- Landau-Ginzburg Polyakov effective action `S_eff(u) = a u^2 - b u^4 + c u^6`. -/
def polyakovEffectiveAction (a b c u : ℚ) : ℚ :=
  a * u ^ 2 - b * u ^ 4 + c * u ^ 6

/-- Perturbative two-loop thermal effective potential scaling `g^2 * C`. -/
def twoLoopCouplingAction (gSq colorSum : ℚ) : ℚ :=
  gSq * colorSum

private theorem polyakovDoubleIndexSum_const_one (N : ℕ) (α : Fin N → ℚ) :
    polyakovDoubleIndexSum N (fun _ _ _ => 1) α = (N : ℚ) * ((N : ℚ) ^ 2 - 1) := by
  unfold polyakovDoubleIndexSum
  have hSplit :
      ∀ a : Fin N,
        (∑ b : Fin N, ∑ c : Fin N, if a = b ∧ b = c then (0 : ℚ) else 1) =
          (N : ℚ) ^ 2 - 1 := by
    intro a
    have hInner :
        ∀ b : Fin N,
          (∑ c : Fin N, if a = b ∧ b = c then (0 : ℚ) else 1) =
            (N : ℚ) - (if a = b then (1 : ℚ) else 0) := by
      intro b
      by_cases hab : a = b
      · subst hab
        simp only [true_and, ↓reduceIte]
        have hSub :
            (∑ c : Fin N, if a = c then (0 : ℚ) else (1 : ℚ)) =
              (∑ c : Fin N, (1 : ℚ)) - ∑ c : Fin N, if a = c then (1 : ℚ) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hac : a = c <;> simp [hac]
        rw [hSub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [Finset.sum_ite_eq Finset.univ a (fun _ => (1 : ℚ))]
        simp
      · simp only [hab, false_and, ↓reduceIte, sub_zero]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp_rw [hInner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_ite_eq Finset.univ a (fun _ => (1 : ℚ))]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hSplit]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem polyakovDoubleIndexSum_u1_zero (F : ℚ → ℚ → ℚ → ℚ) (α : Fin 1 → ℚ) :
    polyakovDoubleIndexSum 1 F α = 0 := by
  unfold polyakovDoubleIndexSum
  simp only [Fin.sum_univ_one, and_self, ↓reduceIte]

private theorem polyakovDoubleIndexSum_su2_eq_struct
    (F : ℚ → ℚ → ℚ → ℚ)
    (θ : ℚ) :
    polyakovDoubleIndexSum 2 F (fun i => if i.val = 0 then θ else -θ) =
      su2StructConstSum F θ := by
  unfold polyakovDoubleIndexSum su2StructConstSum
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    su2Eps, su2RootPhase, ↓reduceIte, Nat.one_ne_zero]
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  simp only [h01, h10, and_self, and_false, false_and, ↓reduceIte]
  have ha : θ - θ = 0 := by ring
  have hb : -θ - -θ = 0 := by ring
  have hc : θ - -θ = 2 * θ := by ring
  have hd : -θ - θ = -(2 * θ) := by ring
  have he : -2 * θ = -(2 * θ) := by ring
  simp only [ha, hb, hc, hd, he]
  norm_num
  ring

/-- Theorem 1: Exact `SU(N)` Cartan-Weyl double-index thermal 2-loop color-trace identity,
`U(1)` and free-theory zero controls, large-`N` scaling, and Landau-Ginzburg deconfinement
order trichotomy.

Scope: Proves that the `SU(N)` double-index thermal sum excluding `a = b = c` evaluates to
`N (N^2 - 1)` on the unit kernel (matching the `SU(N)` adjoint structure-constant weight
`∑ |f^{ABC}|^2 = N (N^2 - 1)`), satisfies exact large-`N` normalization
`N(N^2 - 1) / N^3 = 1 - 1 / N^2` with exact rational values `3/4, 8/9, 15/16, 24/25` at
`N = 2, 3, 4, 5`, matches the explicit `SU(2)` Levi-Civita sum `∑ (ε_{ABC})^2 F` identically for
every rational kernel `F : ℚ → ℚ → ℚ → ℚ` (no parity hypothesis required), vanishes identically
for Abelian `U(1)` (`N = 1`) and free theory (`g^2 = 0`), and establishes the exact
Landau-Ginzburg first-order Hawking-Page transition at `a_c = b^2 / (4 c) > 0` whenever
`b > 0, c > 0` versus strict nonnegativity at `a ≥ 0` whenever `b ≤ 0, c > 0`.

Does not prove: Explicit Gell-Mann structure-constant contraction for `N ≥ 3` (verified directly
for `SU(3)` in the accompanying Rust test suite), nonperturbative confinement on infinite lattices,
or continuum 3-loop 1PI renormalization of Yang-Mills theory on smooth `S^3`. -/
theorem thm_ym_sun_double_index_color_trace_and_abelian_zero :
    (∀ (N : ℕ) (α : Fin N → ℚ),
      polyakovDoubleIndexSum N (fun _ _ _ => 1) α = (N : ℚ) * ((N : ℚ) ^ 2 - 1)) ∧
    (∀ (N : ℕ), 1 ≤ N →
      ((N : ℚ) * ((N : ℚ) ^ 2 - 1)) / (N : ℚ) ^ 3 = 1 - 1 / (N : ℚ) ^ 2) ∧
    (((2 : ℚ) * (2 ^ 2 - 1) / 2 ^ 3 = 3 / 4) ∧
     ((3 : ℚ) * (3 ^ 2 - 1) / 3 ^ 3 = 8 / 9) ∧
     ((4 : ℚ) * (4 ^ 2 - 1) / 4 ^ 3 = 15 / 16) ∧
     ((5 : ℚ) * (5 ^ 2 - 1) / 5 ^ 3 = 24 / 25)) ∧
    (∀ (F : ℚ → ℚ → ℚ → ℚ) (α : Fin 1 → ℚ), polyakovDoubleIndexSum 1 F α = 0) ∧
    (∀ colorSum : ℚ, twoLoopCouplingAction 0 colorSum = 0) ∧
    (∀ (F : ℚ → ℚ → ℚ → ℚ) (θ : ℚ),
      polyakovDoubleIndexSum 2 F (fun i => if i.val = 0 then θ else -θ) =
        su2StructConstSum F θ) ∧
    (∀ (b c : ℚ), 0 < b → 0 < c →
      (∀ u : ℚ,
        polyakovEffectiveAction (b ^ 2 / (4 * c)) b c u =
          c * u ^ 2 * (u ^ 2 - b / (2 * c)) ^ 2) ∧
      (∀ u : ℚ, 0 ≤ polyakovEffectiveAction (b ^ 2 / (4 * c)) b c u) ∧
      (∀ u : ℚ, 0 < u ^ 2 → u ^ 2 < b / c →
        polyakovEffectiveAction 0 b c u < 0)) ∧
    (∀ (a b c u : ℚ), 0 ≤ a → b ≤ 0 → 0 < c →
      0 ≤ polyakovEffectiveAction a b c u) := by
  refine ⟨polyakovDoubleIndexSum_const_one, ?_, by norm_num, polyakovDoubleIndexSum_u1_zero,
    ?_, polyakovDoubleIndexSum_su2_eq_struct, ?_, ?_⟩
  · intro N hN
    have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
    have hNne : (N : ℚ) ≠ 0 := ne_of_gt hNpos
    field_simp
  · intro colorSum
    unfold twoLoopCouplingAction
    ring
  · intro b c hb hc
    have hcne : c ≠ 0 := ne_of_gt hc
    refine ⟨?_, ?_, ?_⟩
    · intro u
      unfold polyakovEffectiveAction
      field_simp
      ring
    · intro u
      have hFac :
          polyakovEffectiveAction (b ^ 2 / (4 * c)) b c u =
            c * u ^ 2 * (u ^ 2 - b / (2 * c)) ^ 2 := by
        unfold polyakovEffectiveAction
        field_simp
        ring
      rw [hFac]
      positivity
    · intro u huPos huLt
      unfold polyakovEffectiveAction
      have hMul : c * u ^ 2 < b := by
        have h1 : u ^ 2 * c < (b / c) * c := mul_lt_mul_of_pos_right huLt hc
        rw [div_mul_cancel₀ b hcne] at h1
        linarith
      have hFact : 0 * u ^ 2 - b * u ^ 4 + c * u ^ 6 = u ^ 4 * (c * u ^ 2 - b) := by ring
      rw [hFact]
      have hu4Pos : 0 < u ^ 4 := by
        have : u ^ 4 = (u ^ 2) ^ 2 := by ring
        rw [this]
        positivity
      have hDiffNeg : c * u ^ 2 - b < 0 := by linarith
      nlinarith
  · intro a b c u ha hb hc
    unfold polyakovEffectiveAction
    have h1 : 0 ≤ a * u ^ 2 := mul_nonneg ha (sq_nonneg u)
    have h2 : 0 ≤ (-b) * u ^ 4 := mul_nonneg (by linarith) (by positivity)
    have h3 : 0 ≤ c * u ^ 6 := mul_nonneg (le_of_lt hc) (by positivity)
    linarith

/-! ## Section 2: `∂C_{24}` 1-Form Hodge Decomposition & Symanzik Spectral Improvement -/

/-- Number of exact longitudinal 1-form modes on `∂C_{24}` (`V - β_0 = 24 - 1 = 23`). -/
def cell24ExactOneForms : ℕ := cell24V - 1

/-- Number of coexact transverse 1-form modes on `∂C_{24}` (`E - (V - 1) = 96 - 23 = 73`). -/
def cell24CoexactOneForms : ℕ := cell24E - cell24ExactOneForms

/-- Tree-level Symanzik polynomial dispersion `P(c_2; λ) = λ + c_2 λ^2`. -/
def symanzikDispersion (c2 lam : ℚ) : ℚ :=
  lam + c2 * lam ^ 2

/-- Matrix Symanzik polynomial `P(c_2; L) = L + c_2 • L^2` on an `m × m` rational matrix. -/
def symanzikMatrix {m : ℕ} (c2 : ℚ) (L : Matrix (Fin m) (Fin m) ℚ) :
    Matrix (Fin m) (Fin m) ℚ :=
  L + c2 • (L * L)

private theorem hodge_exact_coexact_orth {n0 n1 n2 : ℕ}
    (D0 : Matrix (Fin n1) (Fin n0) ℚ) (D1 : Matrix (Fin n2) (Fin n1) ℚ)
    (hNil : D1 * D0 = 0) :
    let Lex := D0 * D0.transpose
    let Lco := D1.transpose * D1
    Lex * Lco = 0 ∧ Lco * Lex = 0 ∧
      (Lex + Lco) * (Lex + Lco) = Lex * Lex + Lco * Lco := by
  intro Lex Lco
  have hNilT : D0.transpose * D1.transpose = 0 := by
    rw [← Matrix.transpose_mul, hNil, Matrix.transpose_zero]
  have h1 : Lex * Lco = 0 := by
    dsimp only [Lex, Lco]
    calc (D0 * D0.transpose) * (D1.transpose * D1)
        = D0 * ((D0.transpose * D1.transpose) * D1) := by simp only [Matrix.mul_assoc]
      _ = D0 * ((0 : Matrix (Fin n0) (Fin n2) ℚ) * D1) := by rw [hNilT]
      _ = 0 := by simp
  have h2 : Lco * Lex = 0 := by
    dsimp only [Lex, Lco]
    calc (D1.transpose * D1) * (D0 * D0.transpose)
        = D1.transpose * ((D1 * D0) * D0.transpose) := by simp only [Matrix.mul_assoc]
      _ = D1.transpose * ((0 : Matrix (Fin n2) (Fin n0) ℚ) * D0.transpose) := by rw [hNil]
      _ = 0 := by simp
  have h3 : (Lex + Lco) * (Lex + Lco) = Lex * Lex + Lco * Lco := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, add_zero, zero_add]
  exact ⟨h1, h2, h3⟩

/-- Rational scalar graph Laplacian `L_0 = 8 I - A` on the `24`-cell `1`-skeleton, cast directly
from `Work.D4CurvedHodgeAndHorosphereGravity.cell24Lap`. -/
def cell24LapQ : Matrix (Fin 24) (Fin 24) ℚ :=
  Work.D4CurvedHodgeAndHorosphereGravity.cell24Lap.map (Int.cast : ℤ → ℚ)

private theorem cell24_adj_row_sum_int (i : Fin 24) :
    (∑ j : Fin 24, if d4VertexDot i j = 1 then (1 : ℤ) else 0) = 8 := by
  fin_cases i <;> decide

private theorem cell24_adj_row_sum (i : Fin 24) :
    (∑ j : Fin 24, if d4VertexDot i j = 1 then (1 : ℚ) else 0) = 8 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (cell24_adj_row_sum_int i)
  simpa [Int.cast_sum] using h

private theorem cell24_adj_symm_dot (i j : Fin 24) :
    d4VertexDot i j = d4VertexDot j i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem cell24_graph_diameter_le_3 (i : Fin 24) :
    ∃ a b : Fin 24,
      (a = 0 ∨ d4VertexDot 0 a = 1) ∧
      (b = a ∨ d4VertexDot a b = 1) ∧
      (i = b ∨ d4VertexDot b i = 1) := by
  fin_cases i <;> decide

private theorem cell24LapQ_apply (i j : Fin 24) :
    cell24LapQ i j =
      (if i = j then (8 : ℚ) else 0) - (if d4VertexDot i j = 1 then 1 else 0) := by
  have hS : Work.D4CurvedHodgeAndHorosphereGravity.shellDotTarget 1 = 1 := by decide
  unfold cell24LapQ Work.D4CurvedHodgeAndHorosphereGravity.cell24Lap
    Work.D4CurvedHodgeAndHorosphereGravity.cell24Adj
    Work.D4CurvedHodgeAndHorosphereGravity.cell24ShellMatrix
    Work.D4CurvedHodgeAndHorosphereGravity.cell24ShellEntry
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, hS]
  by_cases hij : i = j <;> by_cases hd : d4VertexDot i j = 1 <;> simp [hij, hd]

private theorem cell24LapQ_dirichlet_form (v : Fin 24 → ℚ) :
    (∑ i : Fin 24, ∑ j : Fin 24, if d4VertexDot i j = 1 then (v i - v j) ^ 2 else 0) =
      2 * ∑ i : Fin 24, v i * cell24LapQ.mulVec v i := by
  have hExpand :
      (∑ i : Fin 24, ∑ j : Fin 24, if d4VertexDot i j = 1 then (v i - v j) ^ 2 else 0) =
      (∑ i : Fin 24, ∑ j : Fin 24, if d4VertexDot i j = 1 then v i ^ 2 else 0) +
      (∑ i : Fin 24, ∑ j : Fin 24, if d4VertexDot i j = 1 then v j ^ 2 else 0) -
      2 * (∑ i : Fin 24, ∑ j : Fin 24, if d4VertexDot i j = 1 then v i * v j else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : d4VertexDot i j = 1 <;> simp [h]
    ring
  have h1 :
      (∑ i : Fin 24, ∑ j : Fin 24, if d4VertexDot i j = 1 then v i ^ 2 else 0) =
        8 * ∑ i : Fin 24, v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hFactor :
        (∑ j : Fin 24, if d4VertexDot i j = 1 then v i ^ 2 else 0) =
          v i ^ 2 * ∑ j : Fin 24, if d4VertexDot i j = 1 then (1 : ℚ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : d4VertexDot i j = 1 <;> simp [h]
    rw [hFactor, cell24_adj_row_sum i]
    ring
  have h2 :
      (∑ i : Fin 24, ∑ j : Fin 24, if d4VertexDot i j = 1 then v j ^ 2 else 0) =
        8 * ∑ i : Fin 24, v i ^ 2 := by
    rw [Finset.sum_comm]
    have hSymm :
        (∑ j : Fin 24, ∑ i : Fin 24, if d4VertexDot i j = 1 then v j ^ 2 else 0) =
          ∑ j : Fin 24, ∑ i : Fin 24, if d4VertexDot j i = 1 then v j ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [cell24_adj_symm_dot i j]
    rw [hSymm, h1]
  have hRhs :
      (∑ i : Fin 24, v i * cell24LapQ.mulVec v i) =
        8 * (∑ i : Fin 24, v i ^ 2) -
          ∑ i : Fin 24, ∑ j : Fin 24, if d4VertexDot i j = 1 then v i * v j else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Matrix.mulVec dotProduct
    have hMul :
        v i * (∑ j : Fin 24, cell24LapQ i j * v j) =
        ∑ j : Fin 24, ((if i = j then (8 : ℚ) * v i * v j else 0) -
          (if d4VertexDot i j = 1 then v i * v j else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cell24LapQ_apply]
      by_cases hd : d4VertexDot i j = 1 <;> simp only [hd, ↓reduceIte] <;>
        (by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring)
    rw [hMul, Finset.sum_sub_distrib]
    have hDiag : (∑ j : Fin 24, if i = j then (8 : ℚ) * v i * v j else 0) = 8 * v i ^ 2 := by
      rw [Finset.sum_ite_eq Finset.univ i (fun j => (8 : ℚ) * v i * v j)]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hDiag]
  rw [hExpand, h1, h2, hRhs]
  ring

private theorem cell24LapQ_ker_iff_const (v : Fin 24 → ℚ) :
    cell24LapQ.mulVec v = 0 ↔ ∀ i : Fin 24, v i = v 0 := by
  constructor
  · intro hKer
    have hDir :
        (∑ i : Fin 24, ∑ j : Fin 24, if d4VertexDot i j = 1 then (v i - v j) ^ 2 else 0) = 0 := by
      rw [cell24LapQ_dirichlet_form]
      have hZ : (∑ i : Fin 24, v i * cell24LapQ.mulVec v i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : cell24LapQ.mulVec v i = 0 := congrArg (fun f => f i) hKer
        rw [hi, mul_zero]
      rw [hZ, mul_zero]
    have hEdgeEq : ∀ i j : Fin 24, d4VertexDot i j = 1 → v i = v j := by
      intro i j hij
      have hOuterNN : ∀ x ∈ (Finset.univ : Finset (Fin 24)),
          (0 : ℚ) ≤ ∑ y : Fin 24, if d4VertexDot x y = 1 then (v x - v y) ^ 2 else 0 := by
        intro x _
        refine Finset.sum_nonneg fun y _ => ?_
        by_cases h : d4VertexDot x y = 1 <;> simp [h, sq_nonneg]
      have hRowZero := (Finset.sum_eq_zero_iff_of_nonneg hOuterNN).mp hDir i (Finset.mem_univ i)
      have hInnerNN : ∀ y ∈ (Finset.univ : Finset (Fin 24)),
          (0 : ℚ) ≤ if d4VertexDot i y = 1 then (v i - v y) ^ 2 else 0 := by
        intro y _
        by_cases h : d4VertexDot i y = 1 <;> simp [h, sq_nonneg]
      have hTermZero := (Finset.sum_eq_zero_iff_of_nonneg hInnerNN).mp hRowZero j (Finset.mem_univ j)
      simp only [hij, ↓reduceIte] at hTermZero
      have hDiff : v i - v j = 0 := sq_eq_zero_iff.mp hTermZero
      linarith
    intro i
    obtain ⟨a, b, ha, hb, hi⟩ := cell24_graph_diameter_le_3 i
    have hva : v a = v 0 := by
      rcases ha with rfl | hdot
      · rfl
      · exact (hEdgeEq 0 a hdot).symm
    have hvb : v b = v a := by
      rcases hb with rfl | hdot
      · rfl
      · exact (hEdgeEq a b hdot).symm
    have hvi : v i = v b := by
      rcases hi with rfl | hdot
      · rfl
      · exact (hEdgeEq b i hdot).symm
    rw [hvi, hvb, hva]
  · intro hConst
    ext i
    unfold Matrix.mulVec dotProduct
    simp only [Pi.zero_apply]
    have hSum :
        (∑ j : Fin 24, cell24LapQ i j * v j) =
        v 0 * ((∑ j : Fin 24, if i = j then (8 : ℚ) else 0) -
          ∑ j : Fin 24, if d4VertexDot i j = 1 then (1 : ℚ) else 0) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hConst j, cell24LapQ_apply]
      by_cases hd : d4VertexDot i j = 1 <;> simp only [hd, ↓reduceIte] <;>
        (by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring)
    rw [hSum, cell24_adj_row_sum i]
    have h8 : (∑ j : Fin 24, if i = j then (8 : ℚ) else 0) = 8 := by
      rw [Finset.sum_ite_eq Finset.univ i (fun _ => (8 : ℚ))]
      simp
    rw [h8]
    ring

/-- Theorem 2: Exact `∂C_{24}` scalar Laplacian connectivity (`ker L_0 = span(1)`, `rank L_0 = 23`),
Betti-number 1-form dimension splitting (`23 + 73 = 96`), algebraic exact-coexact mutual
annihilation and Symanzik additivity for any cochain complex with `D_1 D_0 = 0`, and exact
Symanzik ghost-free positivity threshold.

Scope: Proves directly from the `24 × 24` Bose-Mesner scalar graph Laplacian `cell24LapQ` on
`Work.Base.D4.root24` (linked to `Work.D4CurvedHodgeAndHorosphereGravity.thm_cell24_bose_mesner_spectrum_and_trace_moments`)
that `ker(L_0) = span(1)` (`β_0 = 1`), fixing `rank(d_0) = 24 - 1 = 23` exact longitudinal modes
and (given `β_1(S^3) = 0`) `96 - 23 = 73` orthogonal coexact transverse modes (`23 + 73 = 96`,
matching the Bose-Mesner nonzero multiplicity sum `4 + 9 + 8 + 2 = 23`); proves that for ANY
finite cochain complex `(D_0, D_1)` with `D_1 D_0 = 0`, the exact Laplacian `L_ex = D_0 D_0ᵀ` and
coexact Laplacian `L_co = D_1ᵀ D_1` mutually annihilate (`L_ex L_co = L_co L_ex = 0`) and decouple
under the spectral `L_2`-improved Symanzik polynomial
`P(c_2; L_ex + L_co) = P(c_2; L_ex) + P(c_2; L_co)`; and proves the exact positivity criterion
`P(c_2; λ) > 0 ↔ 1 + c_2 λ > 0` for `λ > 0`, showing unconditional positivity for `c_2 ≥ 0`
versus an explicit negative ghost mode whenever `c_2 < -1 / λ`.

Does not prove: Explicit `96 × 96` signed cellular coboundary matrices `(d_0, d_1)` or numerical
eigenvalues of the `96 × 96` coexact 1-form Laplacian `L_1^{coex}` on `∂C_{24}` (constructed and
diagonalized directly from scratch in the accompanying Rust suite). -/
theorem thm_cell24_hodge_one_form_exact_coexact_decomposition_and_symanzik :
    ((∀ v : Fin 24 → ℚ, cell24LapQ.mulVec v = 0 ↔ ∀ i : Fin 24, v i = v 0) ∧
     Work.D4CurvedHodgeAndHorosphereGravity.cell24Lap *
       (Work.D4CurvedHodgeAndHorosphereGravity.cell24Lap - (4 : ℤ) • 1) *
       (Work.D4CurvedHodgeAndHorosphereGravity.cell24Lap - (8 : ℤ) • 1) *
       (Work.D4CurvedHodgeAndHorosphereGravity.cell24Lap - (10 : ℤ) • 1) *
       (Work.D4CurvedHodgeAndHorosphereGravity.cell24Lap - (12 : ℤ) • 1) = 0 ∧
     cell24ExactOneForms = 23 ∧
     cell24CoexactOneForms = 73 ∧
     cell24ExactOneForms + cell24CoexactOneForms = cell24E ∧
     (4 + 9 + 8 + 2 : ℕ) = cell24ExactOneForms ∧
     1 + cell24ExactOneForms = cell24V) ∧
    (∀ {n0 n1 n2 : ℕ} (D0 : Matrix (Fin n1) (Fin n0) ℚ) (D1 : Matrix (Fin n2) (Fin n1) ℚ)
      (c2 : ℚ), D1 * D0 = 0 →
      (D0 * D0.transpose) * (D1.transpose * D1) = 0 ∧
      (D1.transpose * D1) * (D0 * D0.transpose) = 0 ∧
      symanzikMatrix c2 (D0 * D0.transpose + D1.transpose * D1) =
        symanzikMatrix c2 (D0 * D0.transpose) + symanzikMatrix c2 (D1.transpose * D1)) ∧
    (∀ c2 lam : ℚ, 0 < lam →
      (0 < symanzikDispersion c2 lam ↔ 0 < 1 + c2 * lam) ∧
      (symanzikDispersion c2 lam < 0 ↔ c2 < -1 / lam)) ∧
    (∀ c2 lam : ℚ, 0 ≤ c2 → 0 < lam → lam ≤ symanzikDispersion c2 lam) := by
  refine ⟨⟨cell24LapQ_ker_iff_const,
      Work.D4CurvedHodgeAndHorosphereGravity.thm_cell24_bose_mesner_spectrum_and_trace_moments.2.2.2.2.2.2.2.2.2.2.1,
      by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro n0 n1 n2 D0 D1 c2 hNil
    obtain ⟨h1, h2, h3⟩ := hodge_exact_coexact_orth D0 D1 hNil
    refine ⟨h1, h2, ?_⟩
    unfold symanzikMatrix
    rw [h3, smul_add]
    abel
  · intro c2 lam hlam
    have hlamNe : lam ≠ 0 := ne_of_gt hlam
    have hFac : symanzikDispersion c2 lam = lam * (1 + c2 * lam) := by
      unfold symanzikDispersion; ring
    constructor
    · rw [hFac]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    · rw [hFac]
      have hMulInv : (-1 / lam) * lam = -1 := div_mul_cancel₀ (-1) hlamNe
      constructor
      · intro h
        have hNeg : 1 + c2 * lam < 0 := by nlinarith
        nlinarith
      · intro h
        have hNeg : 1 + c2 * lam < 0 := by nlinarith
        nlinarith
  · intro c2 lam hc2 hlam
    unfold symanzikDispersion
    have : 0 ≤ c2 * lam ^ 2 := mul_nonneg hc2 (sq_nonneg lam)
    linarith

/-! ## Section 3: Discrete Linearized Regge-Einstein Bianchi Identity & Schläfli Conservation -/

/-- Discrete linearized Regge-Einstein diffeomorphism pairing `∑_e G_e (D ξ)_e`. -/
def reggeDiffeoPairing {nE nV : ℕ} (D : Matrix (Fin nE) (Fin nV) ℚ)
    (G : Fin nE → ℚ) (ξ : Fin nV → ℚ) : ℚ :=
  ∑ e : Fin nE, G e * (∑ v : Fin nV, D e v * ξ v)

/-- Discrete contracted Bianchi divergence `(Dᵀ G)_v = ∑_e D_{e,v} G_e`. -/
def reggeDiscreteBianchiDiv {nE nV : ℕ} (D : Matrix (Fin nE) (Fin nV) ℚ)
    (G : Fin nE → ℚ) (v : Fin nV) : ℚ :=
  ∑ e : Fin nE, D e v * G e

/-- Linearized 4D Einstein tensor `G^{(1)}_{μν}(K; h)` for arbitrary 4-vector symbol `K : Fin 4 → ℚ`
(continuum momentum or discrete `D_4` difference symbol) acting on a `4 × 4` metric perturbation `h`. -/
def linEinstein4 (K : Fin 4 → ℚ) (h : Matrix (Fin 4) (Fin 4) ℚ) :
    Matrix (Fin 4) (Fin 4) ℚ :=
  let kSq : ℚ := ∑ α : Fin 4, K α ^ 2
  let trH : ℚ := ∑ α : Fin 4, h α α
  let divH : Fin 4 → ℚ := fun ν => ∑ α : Fin 4, K α * h α ν
  let div2H : ℚ := ∑ α : Fin 4, ∑ β : Fin 4, K α * K β * h α β
  Matrix.of fun μ ν =>
    (1 / 2 : ℚ) *
      (kSq * h μ ν
        - K μ * divH ν
        - K ν * divH μ
        + K μ * K ν * trH
        + (if μ = ν then (1 : ℚ) else 0) * (div2H - kSq * trH))

/-- Pure linearized diffeomorphism perturbation `h^{(ξ)}_{μν} = K_μ ξ_ν + K_ν ξ_μ`. -/
def linDiffeoPert (K ξ : Fin 4 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun μ ν => K μ * ξ ν + K ν * ξ μ

private theorem regge_diffeo_pairing_eq_div {nE nV : ℕ}
    (D : Matrix (Fin nE) (Fin nV) ℚ) (G : Fin nE → ℚ) (ξ : Fin nV → ℚ) :
    reggeDiffeoPairing D G ξ = ∑ v : Fin nV, reggeDiscreteBianchiDiv D G v * ξ v := by
  unfold reggeDiffeoPairing reggeDiscreteBianchiDiv
  have h1 :
      (∑ e : Fin nE, G e * ∑ v : Fin nV, D e v * ξ v) =
        ∑ e : Fin nE, ∑ v : Fin nV, (D e v * G e) * ξ v := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]

private theorem linEinstein4_symm (K : Fin 4 → ℚ) (h : Matrix (Fin 4) (Fin 4) ℚ)
    (hSymm : ∀ μ ν : Fin 4, h μ ν = h ν μ) :
    ∀ μ ν : Fin 4, linEinstein4 K h μ ν = linEinstein4 K h ν μ := by
  intro μ ν
  unfold linEinstein4
  simp only [Matrix.of_apply]
  have hEq : (if μ = ν then (1 : ℚ) else 0) = (if ν = μ then (1 : ℚ) else 0) := by
    by_cases hμν : μ = ν
    · subst hμν; simp
    · have hνμ : ν ≠ μ := Ne.symm hμν
      simp [hμν, hνμ]
  rw [hSymm μ ν, hEq]
  ring

private theorem linEinstein4_diffeo_zero (K ξ : Fin 4 → ℚ) :
    linEinstein4 K (linDiffeoPert K ξ) = 0 := by
  ext μ ν
  unfold linEinstein4 linDiffeoPert
  simp only [Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp <;> ring

private theorem linEinstein4_bianchi_zero (K : Fin 4 → ℚ) (h : Matrix (Fin 4) (Fin 4) ℚ)
    (hSymm : ∀ μ ν : Fin 4, h μ ν = h ν μ) :
    ∀ ν : Fin 4, (∑ μ : Fin 4, K μ * linEinstein4 K h μ ν) = 0 := by
  intro ν
  unfold linEinstein4
  simp only [Matrix.of_apply, Fin.sum_univ_four]
  have h10 := hSymm 1 0
  have h20 := hSymm 2 0
  have h21 := hSymm 2 1
  have h30 := hSymm 3 0
  have h31 := hSymm 3 1
  have h32 := hSymm 3 2
  fin_cases ν <;> simp [h10, h20, h21, h30, h31, h32] <;> ring

/-- Theorem 3: Exact discrete simplicial Schläfli-Bianchi variational conservation, exact 4D
linearized Einstein symmetry, diffeomorphism invariance, and contracted Bianchi identity
`∑_μ K_μ G^{(1)}_{μν}(K; h) = 0` for any 4-vector or `D_4` lattice difference symbol `K`, plus
exact 4-simplex `Δ^4` coboundary adjoint conservation `d_0ᵀ (d_1ᵀ y) = 0`.

Scope: Proves that on ANY finite simplicial/cellular complex with linearized diffeomorphism
Jacobian `D`, exact diffeomorphism invariance of the Schläfli-reduced Regge variation
`∀ ξ, ⟨G, D ξ⟩ = 0` is equivalent to the exact discrete contracted Bianchi identity
`Dᵀ G = 0`; proves that for every 4-vector symbol `K : Fin 4 → ℚ` and every symmetric `4 × 4`
perturbation `h`, `linEinstein4 K h` is symmetric, annihilates every linearized diffeomorphism
`K_μ ξ_ν + K_ν ξ_μ`, and satisfies `∑_μ K_μ G^{(1)}_{μν}(K; h) = 0` identically; and certifies
exact `Δ^4` adjoint conservation `d_0ᵀ * d_1ᵀ = 0` directly on `Work.ReggeDec24Cell.simplex4D0/D1`.

Does not prove: Nonlinear Bianchi identity for finite-amplitude curved Regge triangulations
(audited quantitatively on flat vs curved `Δ_4^{(2h)}` complexes in the accompanying Rust suite). -/
theorem thm_regge_linearized_bianchi_and_schlafli_conservation :
    (∀ {nE nV : ℕ} (D : Matrix (Fin nE) (Fin nV) ℚ) (G : Fin nE → ℚ),
      (∀ ξ : Fin nV → ℚ, reggeDiffeoPairing D G ξ = 0) ↔
      (∀ v : Fin nV, reggeDiscreteBianchiDiv D G v = 0)) ∧
    (∀ (K : Fin 4 → ℚ) (h : Matrix (Fin 4) (Fin 4) ℚ),
      (∀ μ ν : Fin 4, h μ ν = h ν μ) →
      (∀ μ ν : Fin 4, linEinstein4 K h μ ν = linEinstein4 K h ν μ) ∧
      (∀ ν : Fin 4, (∑ μ : Fin 4, K μ * linEinstein4 K h μ ν) = 0)) ∧
    (∀ K ξ : Fin 4 → ℚ, linEinstein4 K (linDiffeoPert K ξ) = 0) ∧
    (simplex4D0.transpose * simplex4D1.transpose = 0) := by
  refine ⟨?_, ?_, linEinstein4_diffeo_zero, ?_⟩
  · intro nE nV D G
    constructor
    · intro hAll v
      let e_v : Fin nV → ℚ := fun w => if w = v then 1 else 0
      have hEval := hAll e_v
      rw [regge_diffeo_pairing_eq_div] at hEval
      have hSingle :
          (∑ w : Fin nV, reggeDiscreteBianchiDiv D G w * e_v w) =
            reggeDiscreteBianchiDiv D G v := by
        rw [Finset.sum_eq_single v]
        · simp [e_v]
        · intro w _ hwv; simp [e_v, hwv]
        · intro hNot; exact absurd (Finset.mem_univ v) hNot
      rw [hSingle] at hEval
      exact hEval
    · intro hDiv ξ
      rw [regge_diffeo_pairing_eq_div]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [hDiv v, zero_mul]
  · intro K h hSymm
    exact ⟨linEinstein4_symm K h hSymm, linEinstein4_bianchi_zero K h hSymm⟩
  · rw [← Matrix.transpose_mul,
      thm_regge_simplex4_chain_complex_and_coboundary_nilpotency.2.2.1, Matrix.transpose_zero]

/-! ## Section 4: `D_4` Spin-2 Lichnerowicz Graviton Positivity & Fierz-Pauli Ghost Wall -/

/-- Quadratic Einstein-Hilbert / Lichnerowicz action density `h : G^{(1)}(K; h)`. -/
def lichnerowiczEnergy (K : Fin 4 → ℚ) (h : Matrix (Fin 4) (Fin 4) ℚ) : ℚ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, h μ ν * linEinstein4 K h μ ν

/-- Squared Euclidean norm `|K|^2 = ∑_μ K_μ^2` on `Fin 4`. -/
def vec4NormSq (K : Fin 4 → ℚ) : ℚ :=
  ∑ μ : Fin 4, K μ ^ 2

/-- Squared Frobenius norm `‖h‖_F^2 = ∑_{μ,ν} h_{μν}^2` on `4 × 4` matrices. -/
def mat4FrobSq (h : Matrix (Fin 4) (Fin 4) ℚ) : ℚ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, h μ ν ^ 2

/-- Pure conformal metric perturbation `h_{μν} = φ δ_{μν}`. -/
def conformalPert (φ : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  φ • (1 : Matrix (Fin 4) (Fin 4) ℚ)

/-- Exact Barnes-Rivers spin-0 inverse-propagator determinant `det(2 D_0(p^2))` for the massive
spin-2 Lichnerowicz operator with detuned Fierz-Pauli mass parameter `α`:
`M_{ss} = -2 p^2 + m^2 (1 - 3 α)`, `M_{ww} = m^2 (1 - α)`, `M_{sw}^2 = 3 α^2 m^4`. -/
def spin0InvPropDet (pSq mSq alpha : ℚ) : ℚ :=
  (-2 * pSq + mSq * (1 - 3 * alpha)) * (mSq * (1 - alpha)) - 3 * alpha ^ 2 * mSq ^ 2

/-- Ghost pole squared mass `m_ghost^2 = (4 α - 1) / (2 (1 - α)) * m^2` for detuned `α ≠ 1`. -/
def fierzPauliGhostMassSq (mSq alpha : ℚ) : ℚ :=
  ((4 * alpha - 1) / (2 * (1 - alpha))) * mSq

/-- Spin-0 `(e_s, e_s)` propagator element `(2 D_0(p^2))^{-1}_{ss} = m^2 (1 - α) / det(2 D_0)`. -/
def spin0PropSS (pSq mSq alpha : ℚ) : ℚ :=
  (mSq * (1 - alpha)) / spin0InvPropDet pSq mSq alpha

/-- `3+1` Fierz-Pauli lapse-squared mass coefficient `1 - α` multiplying `h_{00}^2`. -/
def fierzPauliLapseSqCoeff (alpha : ℚ) : ℚ :=
  1 - alpha

private theorem lichnerowicz_tt_exact (K : Fin 4 → ℚ) (h : Matrix (Fin 4) (Fin 4) ℚ)
    (hTrans : ∀ ν : Fin 4, (∑ α : Fin 4, K α * h α ν) = 0)
    (hTrace : (∑ α : Fin 4, h α α) = 0) :
    lichnerowiczEnergy K h = (1 / 2 : ℚ) * vec4NormSq K * mat4FrobSq h := by
  have hDiv2 : (∑ α : Fin 4, ∑ β : Fin 4, K α * K β * h α β) = 0 := by
    have hSwap :
        (∑ α : Fin 4, ∑ β : Fin 4, K α * K β * h α β) =
          ∑ β : Fin 4, K β * (∑ α : Fin 4, K α * h α β) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hSwap]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [hTrans β, mul_zero]
  have hG : ∀ μ ν : Fin 4, linEinstein4 K h μ ν = (1 / 2 : ℚ) * vec4NormSq K * h μ ν := by
    intro μ ν
    unfold linEinstein4 vec4NormSq
    simp only [Matrix.of_apply, hTrans, hTrace, hDiv2]
    ring
  unfold lichnerowiczEnergy mat4FrobSq
  simp_rw [hG]
  have hFac :
      (∑ μ : Fin 4, ∑ ν : Fin 4, h μ ν * ((1 / 2 : ℚ) * vec4NormSq K * h μ ν)) =
        (1 / 2 : ℚ) * vec4NormSq K * (∑ μ : Fin 4, ∑ ν : Fin 4, h μ ν ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  exact hFac

private theorem lichnerowicz_conformal_negative (K : Fin 4 → ℚ) (φ : ℚ) :
    lichnerowiczEnergy K (conformalPert φ) = -3 * vec4NormSq K * φ ^ 2 := by
  unfold lichnerowiczEnergy conformalPert linEinstein4 vec4NormSq
  simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_four]
  norm_num
  ring

/-- Theorem 4: Ghost-free transverse-traceless spin-2 Lichnerowicz graviton kinetic positivity on
`D_4`, fourth-order `O(4)` isotropy on `Work.Base.D4.root24`, conformal-mode negative sign, and
exact Barnes-Rivers Fierz-Pauli spin-0 ghost wall.

Scope: Proves that for every transverse-traceless `4 × 4` perturbation `h` and wavevector `K`,
`lichnerowiczEnergy K h = (1 / 2) |K|^2 ‖h‖_F^2 ≥ 0` (strictly positive when `K ≠ 0` and
`h ≠ 0`); proves exact quadratic and quartic `O(4)` isotropic `D_4` dispersion
`(1 / 12) ∑_{r : Fin 24} (r · K)^2 = |K|^2` and `(1 / 12) ∑_{r : Fin 24} (r · K)^4 = |K|^4`;
proves the exact conformal negative kinetic energy `-3 |K|^2 φ^2`; proves the exact Barnes-Rivers
determinant identity `det(2 D_0(p^2)) = m^2 (2 (α - 1) p^2 + (1 - 4 α) m^2)`, showing that at
exact Fierz-Pauli tuning `α = 1` the lapse-squared coefficient `1 - α` vanishes and `det(2 D_0) =
-3 m^4` is strictly `p^2`-independent (zero sixth scalar ghost pole), whereas for EVERY detuning
`α ≠ 1` (`m^2 > 0`) the `(e_s, e_s)` propagator develops a propagating sixth scalar pole at
`p^2 = -m_ghost^2(α)` with exact negative ghost residue `-1 / 2` (opposite the `+1` TT residue).

Does not prove: Nonlinear Boulware-Deser ghost analysis of dRGT massive gravity or curved-manifold
EPRL spin-foam saddle spectra (computed directly in the accompanying Rust suite). -/
theorem thm_d4_spin2_lichnerowicz_positivity_and_fierz_pauli_ghost_wall :
    (∀ (K : Fin 4 → ℚ) (h : Matrix (Fin 4) (Fin 4) ℚ),
      (∀ ν : Fin 4, (∑ α : Fin 4, K α * h α ν) = 0) →
      (∑ α : Fin 4, h α α) = 0 →
      lichnerowiczEnergy K h = (1 / 2 : ℚ) * vec4NormSq K * mat4FrobSq h ∧
      0 ≤ lichnerowiczEnergy K h) ∧
    (∀ (K : Fin 4 → ℚ) (h : Matrix (Fin 4) (Fin 4) ℚ),
      (∀ ν : Fin 4, (∑ α : Fin 4, K α * h α ν) = 0) →
      (∑ α : Fin 4, h α α) = 0 →
      0 < vec4NormSq K → 0 < mat4FrobSq h →
      0 < lichnerowiczEnergy K h) ∧
    (∀ K : Fin 4 → ℚ,
      (1 / 12 : ℚ) * (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℚ) * K μ) ^ 2) =
        vec4NormSq K ∧
      (1 / 12 : ℚ) * (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℚ) * K μ) ^ 4) =
        vec4NormSq K ^ 2) ∧
    (∀ (K : Fin 4 → ℚ) (φ : ℚ),
      lichnerowiczEnergy K (conformalPert φ) = -3 * vec4NormSq K * φ ^ 2) ∧
    (∀ pSq mSq alpha : ℚ,
      spin0InvPropDet pSq mSq alpha =
        mSq * (2 * (alpha - 1) * pSq + (1 - 4 * alpha) * mSq)) ∧
    (∀ pSq mSq : ℚ,
      fierzPauliLapseSqCoeff 1 = 0 ∧
      spin0InvPropDet pSq mSq 1 = -3 * mSq ^ 2) ∧
    (∀ pSq mSq alpha : ℚ, 0 < mSq → alpha ≠ 1 →
      pSq + fierzPauliGhostMassSq mSq alpha ≠ 0 →
      fierzPauliLapseSqCoeff alpha ≠ 0 ∧
      spin0PropSS pSq mSq alpha =
        (-1 / 2 : ℚ) / (pSq + fierzPauliGhostMassSq mSq alpha)) := by
  refine ⟨?_, ?_, ?_, lichnerowicz_conformal_negative, ?_, ?_, ?_⟩
  · intro K h hT hTr
    have hEq := lichnerowicz_tt_exact K h hT hTr
    refine ⟨hEq, ?_⟩
    rw [hEq]
    have hK : 0 ≤ vec4NormSq K := Finset.sum_nonneg fun μ _ => sq_nonneg _
    have hH : 0 ≤ mat4FrobSq h :=
      Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => sq_nonneg _
    positivity
  · intro K h hT hTr hK hH
    rw [lichnerowicz_tt_exact K h hT hTr]
    positivity
  · intro K
    have h2 := root24_sum_dot_sq (R := ℚ) K
    have h4 := root24_sum_dot_pow4 (R := ℚ) K
    unfold vec4NormSq
    rw [h2, h4]
    constructor <;> ring
  · intro pSq mSq alpha
    unfold spin0InvPropDet
    ring
  · intro pSq mSq
    unfold fierzPauliLapseSqCoeff spin0InvPropDet
    constructor <;> ring
  · intro pSq mSq alpha hm hne hPole
    have h1a : 1 - alpha ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hmNe : mSq ≠ 0 := ne_of_gt hm
    refine ⟨h1a, ?_⟩
    unfold fierzPauliGhostMassSq at hPole
    unfold spin0PropSS spin0InvPropDet fierzPauliGhostMassSq
    have hDenNe :
        (-2 * pSq + mSq * (1 - 3 * alpha)) * (mSq * (1 - alpha)) - 3 * alpha ^ 2 * mSq ^ 2 ≠ 0 := by
      have hRel :
          (-2 * pSq + mSq * (1 - 3 * alpha)) * (mSq * (1 - alpha)) - 3 * alpha ^ 2 * mSq ^ 2 =
            -2 * mSq * (1 - alpha) * (pSq + (4 * alpha - 1) / (2 * (1 - alpha)) * mSq) := by
        field_simp
        ring
      rw [hRel]
      have hPref : -2 * mSq * (1 - alpha) ≠ 0 := by
        intro hZero
        rcases mul_eq_zero.mp hZero with hA | hB
        · rcases mul_eq_zero.mp hA with hC | hD
          · norm_num at hC
          · exact hmNe hD
        · exact h1a hB
      exact mul_ne_zero hPref hPole
    rw [div_eq_div_iff hDenNe hPole]
    field_simp
    ring

/-! ## Section 5: Higher-Dimensional Linked-Cluster / BCH Modular Locality Bounds -/

/-- Exact coordination numbers of the `2D A_2` (triangular), `3D D_3` (FCC), and `4D D_4`
root lattices. -/
def coordA2 : ℕ := 6
def coordD3 : ℕ := 12
def coordD4 : ℕ := 24

/-- Dimensionless linked-cluster expansion parameter `η = z * g / Δ`. -/
def clusterParam (z : ℕ) (g Δ : ℚ) : ℚ :=
  (z : ℚ) * g / Δ

/-- Partial geometric sum `∑_{j=0}^{M-1} C_0 η^{r - 2 + j}` bounding nonlocal modular terms of
body-weight `k ∈ [r, r + M - 1]` (`r ≥ 3`). -/
def bchClusterPartialTail (C0 η : ℚ) (r M : ℕ) : ℚ :=
  ∑ j ∈ Finset.range M, C0 * η ^ (r - 2 + j)

/-- Exact Frobenius weight fraction `f_{≥3} = δ^2 / (M_0^2 + δ^2)` from local norm `M_0` and
nonlocal tail norm `δ`. -/
def nonlocalFrobFraction (M0 δ : ℚ) : ℚ :=
  δ ^ 2 / (M0 ^ 2 + δ ^ 2)

private theorem geom_sum_le_inv (η : ℚ) (h0 : 0 ≤ η) (h1 : η < 1) (M : ℕ) :
    (∑ j ∈ Finset.range M, η ^ j) ≤ 1 / (1 - η) := by
  have h1m : 0 < 1 - η := by linarith
  have h1mNe : 1 - η ≠ 0 := ne_of_gt h1m
  have hId : (1 - η) * (∑ j ∈ Finset.range M, η ^ j) = 1 - η ^ M := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hPowNN : 0 ≤ η ^ M := pow_nonneg h0 M
  have hMul : (1 - η) * (∑ j ∈ Finset.range M, η ^ j) ≤ 1 := by linarith
  have hDiv : (∑ j ∈ Finset.range M, η ^ j) ≤ 1 / (1 - η) := by
    rw [le_div_iff₀ h1m]
    linarith
  exact hDiv

/-- Theorem 5: Exact Baker-Campbell-Hausdorff / linked-cluster nonlocal modular tail bounds,
quadratic `O((g / Δ)^2)` suppression of the `≥ 3`-body Frobenius fraction, and exact dimensional
coordination hierarchy across `2D A_2` (`z = 6`), `3D D_3` (`z = 12`), and `4D D_4` (`z = 24`).

Scope: Proves that for any gapped local Hamiltonian whose `k`-body modular commutator terms satisfy
`‖ΔK^{(k)}‖ ≤ C_0 η^{k - 2}` (`k ≥ 3`, `0 ≤ η < 1`, `C_0 ≥ 0`), every finite partial sum of
body-weights `k ∈ [r, r + M - 1]` (`r ≥ 3`) obeys the uniform volume-independent geometric bound
`bchClusterPartialTail C_0 η r M ≤ C_0 η^{r - 2} / (1 - η)` (specializing at `r = 3` to
`C_0 η / (1 - η)`); proves that whenever the local modular norm satisfies `M_0 > 0` and the
nonlocal tail satisfies `0 ≤ δ`, the `≥ 3`-body Frobenius fraction satisfies both
`0 ≤ f_{≥3} ≤ δ^2 / M_0^2` and monotonicity in `δ`; and proves the exact coordination ratios
`η_{D_3} = 2 η_{A_2}` and `η_{D_4} = 2 η_{D_3} = 4 η_{A_2}` across `2D A_2`, `3D D_3`, and `4D D_4`.

Does not prove: Nonperturbative persistence of a spectral gap across phase transitions or exact
finite-cluster eigenstate values (computed by exact dense diagonalization in the Rust suite). -/
theorem thm_bch_cluster_modular_locality_bound_and_gap_scaling :
    (∀ (C0 η : ℚ) (r M : ℕ), 0 ≤ C0 → 0 ≤ η → η < 1 → 3 ≤ r →
      bchClusterPartialTail C0 η r M ≤ C0 * η ^ (r - 2) / (1 - η)) ∧
    (∀ (C0 η : ℚ) (M : ℕ), 0 ≤ C0 → 0 ≤ η → η < 1 →
      bchClusterPartialTail C0 η 3 M ≤ C0 * η / (1 - η)) ∧
    (∀ (M0 δ : ℚ), 0 < M0 → 0 ≤ δ →
      0 ≤ nonlocalFrobFraction M0 δ ∧
      nonlocalFrobFraction M0 δ < 1 ∧
      nonlocalFrobFraction M0 δ ≤ (δ / M0) ^ 2) ∧
    (∀ (M0 δ1 δ2 : ℚ), 0 < M0 → 0 ≤ δ1 → δ1 ≤ δ2 →
      nonlocalFrobFraction M0 δ1 ≤ nonlocalFrobFraction M0 δ2) ∧
    (coordA2 = 6 ∧ coordD3 = 12 ∧ coordD4 = 24 ∧
     coordD3 = 2 * coordA2 ∧ coordD4 = 2 * coordD3 ∧ coordD4 = 4 * coordA2) ∧
    (∀ g Δ : ℚ,
      clusterParam coordD3 g Δ = 2 * clusterParam coordA2 g Δ ∧
      clusterParam coordD4 g Δ = 2 * clusterParam coordD3 g Δ ∧
      clusterParam coordD4 g Δ = 4 * clusterParam coordA2 g Δ) := by
  refine ⟨?_, ?_, ?_, ?_, by decide, ?_⟩
  · intro C0 η r M hC0 h0 h1 _
    unfold bchClusterPartialTail
    have hFactor :
        (∑ j ∈ Finset.range M, C0 * η ^ (r - 2 + j)) =
          (C0 * η ^ (r - 2)) * (∑ j ∈ Finset.range M, η ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      ring
    rw [hFactor]
    have hPrefNN : 0 ≤ C0 * η ^ (r - 2) := mul_nonneg hC0 (pow_nonneg h0 _)
    have hGeom := geom_sum_le_inv η h0 h1 M
    have hMul := mul_le_mul_of_nonneg_left hGeom hPrefNN
    calc (C0 * η ^ (r - 2)) * (∑ j ∈ Finset.range M, η ^ j)
        ≤ (C0 * η ^ (r - 2)) * (1 / (1 - η)) := hMul
      _ = C0 * η ^ (r - 2) / (1 - η) := by ring
  · intro C0 η M hC0 h0 h1
    unfold bchClusterPartialTail
    have hFactor :
        (∑ j ∈ Finset.range M, C0 * η ^ (3 - 2 + j)) =
          (C0 * η) * (∑ j ∈ Finset.range M, η ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hExp : 3 - 2 + j = 1 + j := by omega
      rw [hExp, pow_add, pow_one]
      ring
    rw [hFactor]
    have hPrefNN : 0 ≤ C0 * η := mul_nonneg hC0 h0
    have hGeom := geom_sum_le_inv η h0 h1 M
    have hMul := mul_le_mul_of_nonneg_left hGeom hPrefNN
    calc (C0 * η) * (∑ j ∈ Finset.range M, η ^ j)
        ≤ (C0 * η) * (1 / (1 - η)) := hMul
      _ = C0 * η / (1 - η) := by ring
  · intro M0 δ hM0 hδ
    unfold nonlocalFrobFraction
    have hM0Sq : 0 < M0 ^ 2 := sq_pos_of_pos hM0
    have hDenPos : 0 < M0 ^ 2 + δ ^ 2 := by positivity
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_lt_one hDenPos]
      linarith
    · rw [div_pow, div_le_div_iff₀ hDenPos hM0Sq]
      nlinarith [sq_nonneg δ]
  · intro M0 δ1 δ2 hM0 h1 h12
    unfold nonlocalFrobFraction
    have hD1 : 0 < M0 ^ 2 + δ1 ^ 2 := by positivity
    have hD2 : 0 < M0 ^ 2 + δ2 ^ 2 := by positivity
    rw [div_le_div_iff₀ hD1 hD2]
    have hSq : δ1 ^ 2 ≤ δ2 ^ 2 := by nlinarith
    have hM0Sq : 0 < M0 ^ 2 := sq_pos_of_pos hM0
    nlinarith
  · intro g Δ
    unfold clusterParam coordA2 coordD3 coordD4
    refine ⟨by ring, by ring, by ring⟩

/-! ## Section 6: Volume-Law Scrambling Counterexample & Multi-Qubit Pauli-Weight Wall -/

/-- Total non-identity Pauli operators on `n` qubits: `4^n - 1`. -/
def pauliTotal (n : ℕ) : ℕ :=
  4 ^ n - 1

/-- Local (`1`-body + `2`-body) Pauli operator count on `n` qubits:
`3 n + 9 n (n - 1) / 2`. -/
def pauliLocalCount (n : ℕ) : ℕ :=
  3 * n + 9 * (n * (n - 1) / 2)

/-- Nonlocal (`≥ 3`-body) Pauli operator count on `n` qubits. -/
def pauliNonlocalCount (n : ℕ) : ℕ :=
  pauliTotal n - pauliLocalCount n

/-- Exact rational Haar / isotropic scrambling fraction `f_{≥3}^{Haar}(n)` on `n` qubits. -/
def pauliHaarNonlocalFraction (n : ℕ) : ℚ :=
  (pauliNonlocalCount n : ℚ) / (pauliTotal n : ℚ)

/-- An `n`-qubit Pauli string `P : Fin n → Fin 4` (`0 = I, 1 = X, 2 = Y, 3 = Z`). -/
abbrev PauliString (n : ℕ) := Fin n → Fin 4

/-- Exact Pauli Hamming weight `|P| = #{i : P i ≠ I}` of an `n`-qubit Pauli string. -/
def pauliWeight {n : ℕ} (P : PauliString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => P i ≠ 0).card

/-- The pure `n`-body string `Z^{\otimes n}` (`3` at every qubit site). -/
def allZString (n : ℕ) : PauliString n :=
  fun _ => 3

/-- Pauli expansion coefficients of the pure `n`-body modular operator `K = α Z^{\otimes n}`
across all `4^n` Pauli strings `P : Fin n → Fin 4`. -/
def allZModularCoeff (n : ℕ) (α : ℚ) (P : PauliString n) : ℚ :=
  if P = allZString n then α else 0

/-- Exact Frobenius weight squared summed over all `n`-qubit Pauli strings satisfying `pred |P|`. -/
def pauliSectorWeightSq {n : ℕ} (c : PauliString n → ℚ)
    (pred : ℕ → Prop) [DecidablePred pred] : ℚ :=
  ∑ P : PauliString n, if pred (pauliWeight P) then (c P) ^ 2 else 0

private theorem pauliWeight_allZ (n : ℕ) :
    pauliWeight (allZString n) = n := by
  unfold pauliWeight allZString
  have hNe : (3 : Fin 4) ≠ 0 := by decide
  simp [hNe]

private theorem pauliSectorWeightSq_allZ (n : ℕ) (α : ℚ)
    (pred : ℕ → Prop) [DecidablePred pred] :
    pauliSectorWeightSq (allZModularCoeff n α) pred =
      if pred n then α ^ 2 else 0 := by
  unfold pauliSectorWeightSq allZModularCoeff
  rw [Finset.sum_eq_single (allZString n)]
  · simp [pauliWeight_allZ]
  · intro P _ hNe
    simp [hNe]
  · intro hAbs
    exact absurd (Finset.mem_univ (allZString n)) hAbs

private theorem local_count_bound_for_n_ge_4 (n : ℕ) (hn : 4 ≤ n) :
    85 * pauliLocalCount n ≤ 22 * pauliTotal n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    unfold pauliLocalCount pauliTotal at ih ⊢
    have hTri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      have hk1 : k = (k - 1) + 1 := by omega
      have h1 : (k + 1) * k = k * (k - 1) + 2 * k := by
        calc (k + 1) * k = k * (k + 1) := by ring
          _ = k * (((k - 1) + 1) + 1) := by rw [← hk1]
          _ = k * (k - 1) + 2 * k := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have h4pow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    have h4ge : 256 ≤ 4 ^ k := by
      have hMono : 4 ^ 4 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk
      simpa using hMono
    have hStep : 85 * (3 + 9 * k) ≤ 22 * (3 * 4 ^ k) := by
      clear ih hTri h4pow h4ge
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ m hm ihm =>
        have hP : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ]; ring
        have h4m : 256 ≤ 4 ^ m := by
          have hMono : 4 ^ 4 ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) hm
          simpa using hMono
        omega
    have hSub : (k + 1) - 1 = k := by omega
    rw [hSub, hTri, h4pow]
    omega

/-- Theorem 6: Exact `n`-qubit Pauli-weight volume-law scrambling wall and explicit pure-nonlocal
modular counterexample (`f_{≥3} = 1`) over the full `4^n`-element Pauli string basis.

Scope: Proves exact reduced rational Haar/isotropic nonlocal fractions `f_{≥3}^{Haar}(n)` for
`n ∈ {4, 5, 6, 7}` (`63/85`, `306/341`, `438/455`, `5391/5461`), proves the uniform universal
lower bound `63 / 85 ≤ f_{≥3}^{Haar}(n)` (hence `1 / 2 < f_{≥3}^{Haar}(n)`) for EVERY `n ≥ 4`,
and defines the full `n`-qubit Pauli-string basis `Fin n → Fin 4` with explicit Hamming weight
`pauliWeight` to prove that for EVERY `n ≥ 3` and `α ≠ 0`, the pure `n`-body modular operator
`K = α Z^{\otimes n}` puts 100% of its traceless Frobenius weight in the `≥ 3`-body sector
(`f_1 = 0`, `f_2 = 0`, `f_{≥3} = 1`), proving `O(1)` nonlocal dominance without gap protection.

Does not prove: Eigenstate thermalization hypothesis for arbitrary non-integrable Hamiltonians
(benchmarked directly via exact dense mid-spectrum diagonalization on `2D A_2`, `3D D_3`, and
`4D D_4` clusters in the accompanying Rust suite). -/
theorem thm_modular_volume_law_scrambling_counterexample_and_pauli_weight_wall :
    (pauliHaarNonlocalFraction 4 = 63 / 85 ∧
     pauliHaarNonlocalFraction 5 = 306 / 341 ∧
     pauliHaarNonlocalFraction 6 = 438 / 455 ∧
     pauliHaarNonlocalFraction 7 = 5391 / 5461) ∧
    (∀ n : ℕ, 4 ≤ n →
      (63 / 85 : ℚ) ≤ pauliHaarNonlocalFraction n ∧
      (1 / 2 : ℚ) < pauliHaarNonlocalFraction n) ∧
    (∀ (n : ℕ) (α : ℚ), 3 ≤ n → α ≠ 0 →
      let c := allZModularCoeff n α
      let w1 := pauliSectorWeightSq c (fun w => w = 1)
      let w2 := pauliSectorWeightSq c (fun w => w = 2)
      let w3p := pauliSectorWeightSq c (fun w => 3 ≤ w)
      let wTot := pauliSectorWeightSq c (fun w => 1 ≤ w)
      0 < wTot ∧ w1 / wTot = 0 ∧ w2 / wTot = 0 ∧ w3p / wTot = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pauliHaarNonlocalFraction pauliNonlocalCount pauliLocalCount pauliTotal
    norm_num
  · intro n hn
    have hBound := local_count_bound_for_n_ge_4 n hn
    have hTotPosNat : 0 < pauliTotal n := by
      unfold pauliTotal
      have h4 : 4 ^ 4 ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn
      omega
    have hLocLe : pauliLocalCount n ≤ pauliTotal n := by omega
    have hTotPos : (0 : ℚ) < (pauliTotal n : ℚ) := by exact_mod_cast hTotPosNat
    have hNonlocCast :
        (pauliNonlocalCount n : ℚ) = (pauliTotal n : ℚ) - (pauliLocalCount n : ℚ) := by
      unfold pauliNonlocalCount
      exact Nat.cast_sub hLocLe
    have hBoundQ : (85 : ℚ) * (pauliLocalCount n : ℚ) ≤ 22 * (pauliTotal n : ℚ) := by
      exact_mod_cast hBound
    have h63 : (63 / 85 : ℚ) ≤ pauliHaarNonlocalFraction n := by
      unfold pauliHaarNonlocalFraction
      rw [hNonlocCast, le_div_iff₀ hTotPos]
      linarith
    exact ⟨h63, by linarith⟩
  · intro n α hn hα
    dsimp only
    rw [pauliSectorWeightSq_allZ, pauliSectorWeightSq_allZ,
      pauliSectorWeightSq_allZ, pauliSectorWeightSq_allZ]
    have hNot1 : ¬ (n = 1) := by omega
    have hNot2 : ¬ (n = 2) := by omega
    have hGe1 : 1 ≤ n := by omega
    have hSqPos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    have hSqNe : α ^ 2 ≠ 0 := ne_of_gt hSqPos
    simp only [hNot1, hNot2, hn, hGe1, ↓reduceIte]
    exact ⟨hSqPos, zero_div _, zero_div _, div_self hSqNe⟩

end Cell24YMPolyakovReggeAndModular
end Work
