module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator Lie-Trotter, Strang-Suzuki, Graph Lieb-Robinson, and Floquet-Magnus Bounds in Complete Normed Algebras

Scope:
Over any complete normed unital `ℝ`-algebra `𝓐` (`[NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]`,
not restricted to finite-dimensional matrices or `NormOneClass`), this module proves four operator-theoretic
theorems using Mathlib's `NormedSpace.exp`, Bochner interval integration, and Grönwall's inequality:
1. `thm_banach_duhamel_and_lie_trotter_commutator_bound`: exact Duhamel commutator integral identities,
   sharp `t^2 / 2` commutator norm bound, `n`-step `O(1 / n)` Lie-Trotter product error bound, and
   operator-norm convergence `Filter.Tendsto`.
2. `thm_banach_strang_suzuki_second_order_cancellation`: exact vanishing of `O(t)` and `O(t^2)` errors
   for the palindromic Strang-Suzuki split, BCH-sharp `1 / 24` and `1 / 12` double-commutator `|t|^3`
   bound, `O(1 / n^2)` global product bound, and operator-norm convergence.
3. `thm_graph_lieb_robinson_exponential_light_cone`: finite-graph Heisenberg commutator light-cone bound
   via closed-form Nachtergaele-Sims interaction-picture Duhamel evolution and exponential-weighted
   Grönwall iteration, with specialization to degree-24 `{3, 4, 3, 4}` interaction balls.
4. `thm_banach_floquet_magnus_operator_prethermalization`: operator-valued Floquet-Magnus series for
   periodic piecewise-constant unitary drives of period `T = 2π / ω`, exact low-order iterated
   commutators `Ω₁`, `Ω₂`, `Ω₃`, `O((3 J T)^{m+1})` stroboscopic matching, and exponentially long
   `N`-cycle prethermal quasi-conservation `‖[U(T)^N, H_eff^{(m)}]‖`.

Does not prove:
Unbounded generator Trotter-Kato semigroups, infinite-volume thermodynamic limits beyond finite
interaction graphs, or many-body localization beyond finite-order prethermal plateaus.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace BanachOperatorLieTrotterAndLiebRobinson

open Filter Set Topology
open scoped BigOperators Nat

/-! ## Section 1: Public Operator Definitions -/

/-- Algebra commutator `[A, B] = A * B - B * A` in a normed unital algebra `𝓐`. -/
def comm {𝓐 : Type*} [Ring 𝓐] (A B : 𝓐) : 𝓐 :=
  A * B - B * A

/-- Palindromic second-order Strang-Suzuki product split `exp((t/2) A) * exp(t B) * exp((t/2) A)`. -/
def strangSplit {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (A B : 𝓐) (t : ℝ) : 𝓐 :=
  NormedSpace.exp ((t / 2) • A) * NormedSpace.exp (t • B) * NormedSpace.exp ((t / 2) • A)

/-- Heisenberg conjugation evolution `τ_t(A) = exp(t H) * A * exp(-t H)` in `𝓐`. -/
def heisenbergEvol {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (H : 𝓐) (t : ℝ) (A : 𝓐) : 𝓐 :=
  NormedSpace.exp (t • H) * A * NormedSpace.exp ((-t) • H)

/-- Set of interactions whose vertex support intersects `X`. -/
def boundaryEdges {V E : Type*} [Fintype E] [DecidableEq V]
    (supp : E → Finset V) (X : Finset V) : Finset E :=
  Finset.univ.filter fun e => ¬ Disjoint (supp e) X

/-- Set of interactions whose vertex support overlaps `supp e`. -/
def overlapNeighbors {V E : Type*} [Fintype E] [DecidableEq V]
    (supp : E → Finset V) (e : E) : Finset E :=
  Finset.univ.filter fun e' => ¬ Disjoint (supp e') (supp e)

/-- `EdgeChain supp k e₁ e₂` holds when there is an overlapping chain of `k` steps from `e₁` to `e₂`. -/
def EdgeChain {V E : Type*} (supp : E → Finset V) : ℕ → E → E → Prop
  | 0, e₁, e₂ => e₁ = e₂
  | k + 1, e₁, e₂ => ∃ e', ¬ Disjoint (supp e₁) (supp e') ∧ EdgeChain supp k e' e₂

/-- `SeparatedBy supp X Y d` states that `X` and `Y` are disjoint and at least `d` overlapping
interaction supports are required to connect `X` to `Y` (`dist(X, Y) ≥ d`). -/
def SeparatedBy {V E : Type*} (supp : E → Finset V) (X Y : Finset V) (d : ℕ) : Prop :=
  Disjoint X Y ∧
    ∀ k : ℕ, k + 1 < d → ∀ e₁ e₂ : E,
      ¬ Disjoint (supp e₁) X → ¬ Disjoint (supp e₂) Y → ¬ EdgeChain supp k e₁ e₂

/-! ## Section 2: Private Algebraic and Norm Helpers -/

section RingHelpers

variable {𝓐 : Type*} [Ring 𝓐]

private lemma comm_self_eq (A : 𝓐) : comm A A = 0 := by
  simp [comm]

private lemma comm_antisymm (A B : 𝓐) : comm A B = -comm B A := by
  simp [comm]

private lemma comm_neg_neg (A B : 𝓐) : comm (-A) (-B) = comm A B := by
  simp [comm]

private lemma comm_neg_right (A B : 𝓐) : comm A (-B) = -comm A B := by
  simp [comm]
  abel

private lemma comm_neg_left (A B : 𝓐) : comm (-A) B = -comm A B := by
  simp [comm]
  abel

/-- Exact algebraic telescoping identity for `X ^ n - Y ^ n` in any associative ring. -/
private lemma pow_sub_pow_eq_sum (X Y : 𝓐) : ∀ n : ℕ,
    X ^ n - Y ^ n = ∑ k ∈ Finset.range n, X ^ k * (X - Y) * Y ^ (n - 1 - k)
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hprev := pow_sub_pow_eq_sum X Y n
      have hterm : ∑ k ∈ Finset.range n, X ^ k * (X - Y) * Y ^ (n - k) =
          (∑ k ∈ Finset.range n, X ^ k * (X - Y) * Y ^ (n - 1 - k)) * Y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hexp : n - 1 - k + 1 = n - k := by omega
        rw [← hexp, pow_succ, ← mul_assoc]
      rw [hterm, ← hprev]
      rw [pow_succ, pow_succ]
      simp only [sub_mul, mul_sub]
      abel

end RingHelpers

section NormedRingHelpers

variable {𝓐 : Type*} [NormedRing 𝓐]

private lemma norm_comm_symm (A B : 𝓐) : ‖comm A B‖ = ‖comm B A‖ := by
  rw [comm_antisymm, norm_neg]

private lemma norm_pow_mul_le (x y : 𝓐) : ∀ n : ℕ, ‖x ^ n * y‖ ≤ ‖x‖ ^ n * ‖y‖
  | 0 => by simp
  | n + 1 => by
      calc
        ‖x ^ (n + 1) * y‖ = ‖x * (x ^ n * y)‖ := by rw [pow_succ', mul_assoc]
        _ ≤ ‖x‖ * ‖x ^ n * y‖ := norm_mul_le _ _
        _ ≤ ‖x‖ * (‖x‖ ^ n * ‖y‖) :=
            mul_le_mul_of_nonneg_left (norm_pow_mul_le x y n) (norm_nonneg x)
        _ = ‖x‖ ^ (n + 1) * ‖y‖ := by rw [pow_succ', mul_assoc]

private lemma norm_mul_pow_le (y x : 𝓐) : ∀ n : ℕ, ‖y * x ^ n‖ ≤ ‖y‖ * ‖x‖ ^ n
  | 0 => by simp
  | n + 1 => by
      calc
        ‖y * x ^ (n + 1)‖ = ‖(y * x ^ n) * x‖ := by rw [pow_succ, mul_assoc]
        _ ≤ ‖y * x ^ n‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ (‖y‖ * ‖x‖ ^ n) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_pow_le y x n) (norm_nonneg x)
        _ = ‖y‖ * ‖x‖ ^ (n + 1) := by rw [pow_succ, mul_assoc]

/-- General `n`-step operator telescoping norm bound when left multiplication by `X`
and right multiplication by `Y` have growth factor `≤ e^a`. -/
private lemma norm_pow_sub_pow_le_of_step {X Y : 𝓐} {a ε : ℝ}
    (hX : ∀ Z : 𝓐, ‖X * Z‖ ≤ Real.exp a * ‖Z‖)
    (hY : ∀ Z : 𝓐, ‖Z * Y‖ ≤ ‖Z‖ * Real.exp a)
    (hstep : ‖X - Y‖ ≤ ε * Real.exp a) (n : ℕ) :
    ‖X ^ n - Y ^ n‖ ≤ (n : ℝ) * ε * Real.exp ((n : ℝ) * a) := by
  have hpowX : ∀ (k : ℕ) (Z : 𝓐), ‖X ^ k * Z‖ ≤ Real.exp ((k : ℝ) * a) * ‖Z‖ := by
    intro k
    induction k with
    | zero => intro Z; simp
    | succ k ih =>
        intro Z
        calc
          ‖X ^ (k + 1) * Z‖ = ‖X * (X ^ k * Z)‖ := by rw [pow_succ', mul_assoc]
          _ ≤ Real.exp a * ‖X ^ k * Z‖ := hX _
          _ ≤ Real.exp a * (Real.exp ((k : ℝ) * a) * ‖Z‖) :=
              mul_le_mul_of_nonneg_left (ih Z) (Real.exp_nonneg _)
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * a) * ‖Z‖ := by
              rw [← mul_assoc, ← Real.exp_add]
              congr 2
              push_cast
              ring
  have hpowY : ∀ (m : ℕ) (Z : 𝓐), ‖Z * Y ^ m‖ ≤ ‖Z‖ * Real.exp ((m : ℝ) * a) := by
    intro m
    induction m with
    | zero => intro Z; simp
    | succ m ih =>
        intro Z
        calc
          ‖Z * Y ^ (m + 1)‖ = ‖(Z * Y ^ m) * Y‖ := by rw [pow_succ, mul_assoc]
          _ ≤ ‖Z * Y ^ m‖ * Real.exp a := hY _
          _ ≤ (‖Z‖ * Real.exp ((m : ℝ) * a)) * Real.exp a :=
              mul_le_mul_of_nonneg_right (ih Z) (Real.exp_nonneg _)
          _ = ‖Z‖ * Real.exp (((m + 1 : ℕ) : ℝ) * a) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2
              push_cast
              ring
  rw [pow_sub_pow_eq_sum]
  calc
    ‖∑ k ∈ Finset.range n, X ^ k * (X - Y) * Y ^ (n - 1 - k)‖
        ≤ ∑ k ∈ Finset.range n, ‖X ^ k * (X - Y) * Y ^ (n - 1 - k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, ε * Real.exp ((n : ℝ) * a) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hnat : k + 1 + (n - 1 - k) = n := by omega
        have hcast : ((k : ℝ) + 1 + ((n - 1 - k : ℕ) : ℝ)) = (n : ℝ) := by
          exact_mod_cast hnat
        have hexp : (k : ℝ) * a + a + ((n - 1 - k : ℕ) : ℝ) * a = (n : ℝ) * a := by
          calc
            (k : ℝ) * a + a + ((n - 1 - k : ℕ) : ℝ) * a
                = ((k : ℝ) + 1 + ((n - 1 - k : ℕ) : ℝ)) * a := by ring
            _ = (n : ℝ) * a := by rw [hcast]
        calc
          ‖X ^ k * (X - Y) * Y ^ (n - 1 - k)‖
              ≤ ‖X ^ k * (X - Y)‖ * Real.exp (((n - 1 - k : ℕ) : ℝ) * a) := hpowY _ _
          _ ≤ (Real.exp ((k : ℝ) * a) * ‖X - Y‖) * Real.exp (((n - 1 - k : ℕ) : ℝ) * a) :=
              mul_le_mul_of_nonneg_right (hpowX k _) (Real.exp_nonneg _)
          _ ≤ (Real.exp ((k : ℝ) * a) * (ε * Real.exp a)) * Real.exp (((n - 1 - k : ℕ) : ℝ) * a) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)) (Real.exp_nonneg _)
          _ = ε * Real.exp ((k : ℝ) * a + a + ((n - 1 - k : ℕ) : ℝ) * a) := by
              rw [Real.exp_add, Real.exp_add]
              ring
          _ = ε * Real.exp ((n : ℝ) * a) := by rw [hexp]
    _ = (n : ℝ) * ε * Real.exp ((n : ℝ) * a) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end NormedRingHelpers

/-! ## Section 3: Private Banach-Algebra Exponential and Calculus Helpers -/

section BanachHelpers

variable {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]

private lemma exp_add_commute {x y : 𝓐} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  let _ : NormedAlgebra ℚ 𝓐 := .restrictScalars ℚ ℝ 𝓐
  exact NormedSpace.exp_add_of_commute hxy

private lemma exp_nsmul_eq (n : ℕ) (x : 𝓐) :
    NormedSpace.exp (n • x) = NormedSpace.exp x ^ n := by
  let _ : NormedAlgebra ℚ 𝓐 := .restrictScalars ℚ ℝ 𝓐
  exact NormedSpace.exp_nsmul n x

private lemma exp_continuous_real : Continuous (NormedSpace.exp : 𝓐 → 𝓐) := by
  let _ : NormedAlgebra ℚ 𝓐 := .restrictScalars ℚ ℝ 𝓐
  exact NormedSpace.exp_continuous

private lemma exp_neg_mul_exp (x : 𝓐) :
    NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
  rw [← exp_add_commute (Commute.refl x).neg_left, neg_add_cancel, NormedSpace.exp_zero]

private lemma exp_mul_exp_neg (x : 𝓐) :
    NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
  rw [← exp_add_commute (Commute.refl x).neg_right, add_neg_cancel, NormedSpace.exp_zero]

private lemma real_exp_eq_tsum_inv (r : ℝ) :
    Real.exp r = ∑' n : ℕ, (n !⁻¹ : ℝ) * r ^ n := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun n => ?_
  simp [smul_eq_mul]

private lemma real_exp_summable_inv (r : ℝ) :
    Summable fun n : ℕ => (n !⁻¹ : ℝ) * r ^ n := by
  have h := NormedSpace.expSeries_summable' (𝕂 := ℝ) (𝔸 := ℝ) r
  simpa [smul_eq_mul] using h

private lemma inv_factorial_nonneg (n : ℕ) : (0 : ℝ) ≤ (n !⁻¹ : ℝ) :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

private lemma norm_exp_mul_le (x y : 𝓐) :
    ‖NormedSpace.exp x * y‖ ≤ Real.exp ‖x‖ * ‖y‖ := by
  have hnorm_bound : ∀ n : ℕ, ‖((n !⁻¹ : ℝ) • x ^ n) * y‖ ≤ (n !⁻¹ : ℝ) * ‖x‖ ^ n * ‖y‖ := by
    intro n
    rw [smul_mul_assoc, norm_smul, Real.norm_of_nonneg (inv_factorial_nonneg n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_pow_mul_le x y n) (inv_factorial_nonneg n)
  have hmaj : Summable fun n : ℕ => (n !⁻¹ : ℝ) * ‖x‖ ^ n * ‖y‖ :=
    (real_exp_summable_inv ‖x‖).mul_right ‖y‖
  have hnorm_sum : Summable fun n : ℕ => ‖((n !⁻¹ : ℝ) • x ^ n) * y‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_bound hmaj
  have hrew : NormedSpace.exp x * y = ∑' n : ℕ, ((n !⁻¹ : ℝ) • x ^ n) * y := by
    rw [NormedSpace.exp_eq_tsum ℝ, (NormedSpace.expSeries_summable' (𝕂 := ℝ) x).tsum_mul_right y]
  calc
    ‖NormedSpace.exp x * y‖ = ‖∑' n : ℕ, ((n !⁻¹ : ℝ) • x ^ n) * y‖ := by rw [hrew]
    _ ≤ ∑' n : ℕ, ‖((n !⁻¹ : ℝ) • x ^ n) * y‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (n !⁻¹ : ℝ) * ‖x‖ ^ n * ‖y‖ := hnorm_sum.tsum_le_tsum hnorm_bound hmaj
    _ = (∑' n : ℕ, (n !⁻¹ : ℝ) * ‖x‖ ^ n) * ‖y‖ := (real_exp_summable_inv ‖x‖).tsum_mul_right ‖y‖
    _ = Real.exp ‖x‖ * ‖y‖ := by rw [real_exp_eq_tsum_inv]

private lemma norm_mul_exp_le (y x : 𝓐) :
    ‖y * NormedSpace.exp x‖ ≤ ‖y‖ * Real.exp ‖x‖ := by
  have hnorm_bound : ∀ n : ℕ, ‖y * ((n !⁻¹ : ℝ) • x ^ n)‖ ≤ ‖y‖ * ((n !⁻¹ : ℝ) * ‖x‖ ^ n) := by
    intro n
    rw [mul_smul_comm, norm_smul, Real.norm_of_nonneg (inv_factorial_nonneg n)]
    have h1 := mul_le_mul_of_nonneg_left (norm_mul_pow_le y x n) (inv_factorial_nonneg n)
    linarith
  have hmaj : Summable fun n : ℕ => ‖y‖ * ((n !⁻¹ : ℝ) * ‖x‖ ^ n) :=
    (real_exp_summable_inv ‖x‖).mul_left ‖y‖
  have hnorm_sum : Summable fun n : ℕ => ‖y * ((n !⁻¹ : ℝ) • x ^ n)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_bound hmaj
  have hrew : y * NormedSpace.exp x = ∑' n : ℕ, y * ((n !⁻¹ : ℝ) • x ^ n) := by
    rw [NormedSpace.exp_eq_tsum ℝ, (NormedSpace.expSeries_summable' (𝕂 := ℝ) x).tsum_mul_left y]
  calc
    ‖y * NormedSpace.exp x‖ = ‖∑' n : ℕ, y * ((n !⁻¹ : ℝ) • x ^ n)‖ := by rw [hrew]
    _ ≤ ∑' n : ℕ, ‖y * ((n !⁻¹ : ℝ) • x ^ n)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖y‖ * ((n !⁻¹ : ℝ) * ‖x‖ ^ n) := hnorm_sum.tsum_le_tsum hnorm_bound hmaj
    _ = ‖y‖ * ∑' n : ℕ, (n !⁻¹ : ℝ) * ‖x‖ ^ n := (real_exp_summable_inv ‖x‖).tsum_mul_left ‖y‖
    _ = ‖y‖ * Real.exp ‖x‖ := by rw [real_exp_eq_tsum_inv]

private lemma norm_exp_mul_mul_exp_le (x y z : 𝓐) :
    ‖NormedSpace.exp x * y * NormedSpace.exp z‖ ≤ Real.exp ‖x‖ * ‖y‖ * Real.exp ‖z‖ := by
  calc
    ‖NormedSpace.exp x * y * NormedSpace.exp z‖
        ≤ ‖NormedSpace.exp x * y‖ * Real.exp ‖z‖ := norm_mul_exp_le _ _
    _ ≤ (Real.exp ‖x‖ * ‖y‖) * Real.exp ‖z‖ :=
        mul_le_mul_of_nonneg_right (norm_exp_mul_le x y) (Real.exp_nonneg _)

private lemma hasDerivAt_exp_linear (X : 𝓐) (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((a * s + b) • X))
      (a • (NormedSpace.exp ((a * t + b) • X) * X)) t := by
  have hlin : HasDerivAt (fun s : ℝ => a * s + b) a t := by
    simpa using ((hasDerivAt_id' t).const_mul a).add_const b
  have hexp : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X))
      (NormedSpace.exp ((a * t + b) • X) * X) (a * t + b) :=
    hasDerivAt_exp_smul_const X (a * t + b)
  exact hexp.scomp t hlin

private lemma hasDerivAt_exp_linear' (X : 𝓐) (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((a * s + b) • X))
      (a • (X * NormedSpace.exp ((a * t + b) • X))) t := by
  have hlin : HasDerivAt (fun s : ℝ => a * s + b) a t := by
    simpa using ((hasDerivAt_id' t).const_mul a).add_const b
  have hexp : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X))
      (X * NormedSpace.exp ((a * t + b) • X)) (a * t + b) :=
    hasDerivAt_exp_smul_const' X (a * t + b)
  exact hexp.scomp t hlin

private lemma hasDerivAt_exp_sub (X : 𝓐) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((t - u) • X))
      (-(X * NormedSpace.exp ((t - s) • X))) s := by
  have h := hasDerivAt_exp_linear' X (-1) t s
  have hfun : (fun u : ℝ => NormedSpace.exp ((-1 * u + t) • X)) =
      (fun u : ℝ => NormedSpace.exp ((t - u) • X)) := by
    ext u
    congr 2
    ring
  rw [hfun] at h
  have hval : (-1 : ℝ) • (X * NormedSpace.exp ((-1 * s + t) • X)) =
      -(X * NormedSpace.exp ((t - s) • X)) := by
    rw [neg_one_smul]
    have hs : (-1 : ℝ) * s + t = t - s := by ring
    rw [hs]
  rwa [hval] at h

private lemma hasDerivAt_exp_half (X : 𝓐) (s : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((u / 2) • X))
      ((1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * X)) s := by
  have h := hasDerivAt_exp_linear X (1 / 2) 0 s
  have hfun : (fun u : ℝ => NormedSpace.exp ((1 / 2 * u + 0) • X)) =
      (fun u : ℝ => NormedSpace.exp ((u / 2) • X)) := by
    ext u
    congr 2
    ring
  rw [hfun] at h
  have hs : (1 / 2 : ℝ) * s + 0 = s / 2 := by ring
  rwa [hs] at h

private lemma hasDerivAt_exp_half' (X : 𝓐) (s : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((u / 2) • X))
      ((1 / 2 : ℝ) • (X * NormedSpace.exp ((s / 2) • X))) s := by
  have h := hasDerivAt_exp_linear' X (1 / 2) 0 s
  have hfun : (fun u : ℝ => NormedSpace.exp ((1 / 2 * u + 0) • X)) =
      (fun u : ℝ => NormedSpace.exp ((u / 2) • X)) := by
    ext u
    congr 2
    ring
  rw [hfun] at h
  have hs : (1 / 2 : ℝ) * s + 0 = s / 2 := by ring
  rwa [hs] at h

private lemma hasDerivAt_exp_sub_half (X : 𝓐) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (((t - u) / 2) • X))
      (-((1 / 2 : ℝ) • (X * NormedSpace.exp (((t - s) / 2) • X)))) s := by
  have h := hasDerivAt_exp_linear' X (-(1 / 2)) (t / 2) s
  have hfun : (fun u : ℝ => NormedSpace.exp ((-(1 / 2) * u + t / 2) • X)) =
      (fun u : ℝ => NormedSpace.exp (((t - u) / 2) • X)) := by
    ext u
    congr 2
    ring
  rw [hfun] at h
  have hs : -(1 / 2 : ℝ) * s + t / 2 = (t - s) / 2 := by ring
  rw [hs, neg_smul] at h
  exact h

private lemma integral_const_mul_banach (a : 𝓐) (f : ℝ → 𝓐) {u v : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume u v) :
    (∫ s in u..v, a * f s) = a * ∫ s in u..v, f s := by
  let L : 𝓐 →L[ℝ] 𝓐 := ContinuousLinearMap.mul ℝ 𝓐 a
  simpa [L] using L.intervalIntegral_comp_comm hf

private lemma integral_mul_const_banach (f : ℝ → 𝓐) (b : 𝓐) {u v : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume u v) :
    (∫ s in u..v, f s * b) = (∫ s in u..v, f s) * b := by
  let R : 𝓐 →L[ℝ] 𝓐 := (ContinuousLinearMap.mul ℝ 𝓐).flip b
  simpa [R] using R.intervalIntegral_comp_comm hf

/-- Exact commutator-exponential integral identity:
`A * exp(s B) - exp(s B) * A = ∫_0^s exp(u B) * [A, B] * exp((s - u) B) du`. -/
private lemma comm_exp_eq_integral (A B : 𝓐) (s : ℝ) :
    A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A =
      ∫ u in (0 : ℝ)..s,
        NormedSpace.exp (u • B) * comm A B * NormedSpace.exp ((s - u) • B) := by
  let phi : ℝ → 𝓐 := fun u => NormedSpace.exp (u • B) * A * NormedSpace.exp ((s - u) • B)
  have hderiv : ∀ u : ℝ,
      HasDerivAt phi (-(NormedSpace.exp (u • B) * comm A B * NormedSpace.exp ((s - u) • B))) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => NormedSpace.exp (x • B) * A)
        ((NormedSpace.exp (u • B) * B) * A) u :=
      (hasDerivAt_exp_smul_const B u).mul_const A
    have h2 : HasDerivAt (fun x : ℝ => NormedSpace.exp ((s - x) • B))
        (-(B * NormedSpace.exp ((s - u) • B))) u :=
      hasDerivAt_exp_sub B s u
    have hmul := h1.mul h2
    convert hmul using 1
    simp only [comm, mul_sub, sub_mul, mul_neg, mul_assoc]
    abel
  have hcont : Continuous fun u : ℝ =>
      -(NormedSpace.exp (u • B) * comm A B * NormedSpace.exp ((s - u) • B)) := by
    have hce := exp_continuous_real (𝓐 := 𝓐)
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hderiv u) (hcont.intervalIntegrable 0 s)
  have hneg : ∫ u in (0 : ℝ)..s,
      -(NormedSpace.exp (u • B) * comm A B * NormedSpace.exp ((s - u) • B)) =
      -(∫ u in (0 : ℝ)..s,
        NormedSpace.exp (u • B) * comm A B * NormedSpace.exp ((s - u) • B)) :=
    intervalIntegral.integral_neg
  rw [hneg] at hftc
  have h0 : phi 0 = A * NormedSpace.exp (s • B) := by
    simp [phi, NormedSpace.exp_zero]
  have hs : phi s = NormedSpace.exp (s • B) * A := by
    simp [phi, NormedSpace.exp_zero]
  rw [h0, hs] at hftc
  calc
    A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A
        = -(NormedSpace.exp (s • B) * A - A * NormedSpace.exp (s • B)) := by abel
    _ = -(-(∫ u in (0 : ℝ)..s,
        NormedSpace.exp (u • B) * comm A B * NormedSpace.exp ((s - u) • B))) := by rw [← hftc]
    _ = ∫ u in (0 : ℝ)..s,
        NormedSpace.exp (u • B) * comm A B * NormedSpace.exp ((s - u) • B) := neg_neg _

/-- Sharp norm bound on `[A, exp(s B)]`:
`‖A * exp(s B) - exp(s B) * A‖ ≤ |s| * ‖[A, B]‖ * Real.exp (|s| * ‖B‖)`. -/
private lemma norm_comm_exp_le (A B : 𝓐) (s : ℝ) :
    ‖A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A‖ ≤
      |s| * ‖comm A B‖ * Real.exp (|s| * ‖B‖) := by
  have hnonneg : ∀ (X Y : 𝓐) (r : ℝ), 0 ≤ r →
      ‖X * NormedSpace.exp (r • Y) - NormedSpace.exp (r • Y) * X‖ ≤
        r * ‖comm X Y‖ * Real.exp (r * ‖Y‖) := by
    intro X Y r hr
    rw [comm_exp_eq_integral X Y r]
    have hbound : ∀ u ∈ uIoc (0 : ℝ) r,
        ‖NormedSpace.exp (u • Y) * comm X Y * NormedSpace.exp ((r - u) • Y)‖ ≤
          ‖comm X Y‖ * Real.exp (r * ‖Y‖) := by
      intro u hu
      rw [Set.uIoc_of_le hr] at hu
      have hu0 : 0 ≤ u := le_of_lt hu.1
      have hur : 0 ≤ r - u := sub_nonneg.mpr hu.2
      calc
        ‖NormedSpace.exp (u • Y) * comm X Y * NormedSpace.exp ((r - u) • Y)‖
            ≤ Real.exp ‖u • Y‖ * ‖comm X Y‖ * Real.exp ‖(r - u) • Y‖ :=
              norm_exp_mul_mul_exp_le _ _ _
        _ = ‖comm X Y‖ * (Real.exp (u * ‖Y‖) * Real.exp ((r - u) * ‖Y‖)) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hu0, Real.norm_of_nonneg hur]
              ring
        _ = ‖comm X Y‖ * Real.exp (r * ‖Y‖) := by
              rw [← Real.exp_add]
              congr 2
              ring
    calc
      ‖∫ u in (0 : ℝ)..r,
          NormedSpace.exp (u • Y) * comm X Y * NormedSpace.exp ((r - u) • Y)‖
          ≤ (‖comm X Y‖ * Real.exp (r * ‖Y‖)) * |r - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = r * ‖comm X Y‖ * Real.exp (r * ‖Y‖) := by
            rw [sub_zero, abs_of_nonneg hr]
            ring
  rcases le_total 0 s with hs | hs
  · simpa [abs_of_nonneg hs] using hnonneg A B s hs
  · have hns : 0 ≤ -s := neg_nonneg.mpr hs
    have hrew : s • B = (-s) • (-B) := by simp
    rw [hrew, abs_of_nonpos hs]
    have h1 := hnonneg A (-B) (-s) hns
    rw [comm_neg_right, norm_neg, norm_neg] at h1
    exact h1

/-- Derivative of the Lie-Trotter homotopy `s ↦ exp(s A) * exp(s B) * exp((t - s) (A + B))`. -/
private lemma hasDerivAt_lie_trotter_homotopy (A B : 𝓐) (t s : ℝ) :
    HasDerivAt
      (fun u : ℝ => NormedSpace.exp (u • A) * NormedSpace.exp (u • B) *
        NormedSpace.exp ((t - u) • (A + B)))
      (NormedSpace.exp (s • A) * (A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A) *
        NormedSpace.exp ((t - s) • (A + B))) s := by
  have hA := hasDerivAt_exp_smul_const A s
  have hB := hasDerivAt_exp_smul_const' B s
  have hAB := hasDerivAt_exp_sub (A + B) t s
  have hmul := (hA.mul hB).mul hAB
  convert hmul using 1
  dsimp only [Pi.mul_apply]
  have hcommB : B * NormedSpace.exp (s • B) = NormedSpace.exp (s • B) * B :=
    (((Commute.refl B).smul_right s).exp_right).eq
  rw [hcommB]
  simp only [mul_sub, sub_mul, add_mul, mul_add, mul_neg, mul_assoc]
  abel

/-- Exact Duhamel integral identity for `exp(t A) * exp(t B) - exp(t (A + B))`. -/
private lemma duhamel_lie_trotter_eq_integral (A B : 𝓐) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B)) =
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp (s • A) * (A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A) *
          NormedSpace.exp ((t - s) • (A + B)) := by
  let Ψ : ℝ → 𝓐 := fun s =>
    NormedSpace.exp (s • A) * NormedSpace.exp (s • B) * NormedSpace.exp ((t - s) • (A + B))
  have hcont : Continuous fun s : ℝ =>
      NormedSpace.exp (s • A) * (A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A) *
        NormedSpace.exp ((t - s) • (A + B)) := by
    have hce := exp_continuous_real (𝓐 := 𝓐)
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_lie_trotter_homotopy A B t s) (hcont.intervalIntegrable 0 t)
  have h0 : Ψ 0 = NormedSpace.exp (t • (A + B)) := by
    simp [Ψ, NormedSpace.exp_zero]
  have ht : Ψ t = NormedSpace.exp (t • A) * NormedSpace.exp (t • B) := by
    simp [Ψ, NormedSpace.exp_zero]
  simpa [Ψ, h0, ht] using hftc.symm

/-- Sharp single-step commutator bound for `exp(t A) * exp(t B) - exp(t (A + B))`. -/
private lemma norm_lie_trotter_step_le (A B : 𝓐) (t : ℝ) :
    ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B))‖ ≤
      (t ^ 2 / 2) * ‖comm A B‖ * Real.exp (|t| * (‖A‖ + ‖B‖)) := by
  have hnonneg : ∀ (X Y : 𝓐) (r : ℝ), 0 ≤ r →
      ‖NormedSpace.exp (r • X) * NormedSpace.exp (r • Y) - NormedSpace.exp (r • (X + Y))‖ ≤
        (r ^ 2 / 2) * ‖comm X Y‖ * Real.exp (r * (‖X‖ + ‖Y‖)) := by
    intro X Y r hr
    let Ψ : ℝ → 𝓐 := fun s =>
      NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) * NormedSpace.exp ((r - s) • (X + Y))
    let f : ℝ → 𝓐 := fun s => Ψ s - Ψ 0
    let f' : ℝ → 𝓐 := fun s =>
      NormedSpace.exp (s • X) * (X * NormedSpace.exp (s • Y) - NormedSpace.exp (s • Y) * X) *
        NormedSpace.exp ((r - s) • (X + Y))
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s =>
      (hasDerivAt_lie_trotter_homotopy X Y r s).sub_const (Ψ 0)
    let C : ℝ := ‖comm X Y‖ * Real.exp (r * (‖X‖ + ‖Y‖))
    let Bfun : ℝ → ℝ := fun s => (s ^ 2 / 2) * C
    have hBfun : ∀ s : ℝ, HasDerivAt Bfun (s * C) s := by
      intro s
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
      have hdiv : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * s ^ (2 - 1)) / 2) s := hsq.div_const 2
      convert hdiv.mul_const C using 1
      ring
    have hbound : ∀ s ∈ Ico (0 : ℝ) r, ‖f' s‖ ≤ s * C := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hsr : 0 ≤ r - s := sub_nonneg.mpr (le_of_lt hs.2)
      have hcomm_s := norm_comm_exp_le X Y s
      rw [abs_of_nonneg hs0] at hcomm_s
      have hexp_le : s * ‖X‖ + s * ‖Y‖ + (r - s) * ‖X + Y‖ ≤ r * (‖X‖ + ‖Y‖) := by
        have htri : ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := norm_add_le X Y
        nlinarith
      calc
        ‖f' s‖ ≤ Real.exp ‖s • X‖ * ‖X * NormedSpace.exp (s • Y) - NormedSpace.exp (s • Y) * X‖ *
            Real.exp ‖(r - s) • (X + Y)‖ := norm_exp_mul_mul_exp_le _ _ _
        _ ≤ Real.exp (s * ‖X‖) * (s * ‖comm X Y‖ * Real.exp (s * ‖Y‖)) *
            Real.exp ((r - s) * ‖X + Y‖) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hsr]
              gcongr
        _ = s * ‖comm X Y‖ * Real.exp (s * ‖X‖ + s * ‖Y‖ + (r - s) * ‖X + Y‖) := by
              rw [Real.exp_add, Real.exp_add]
              ring
        _ ≤ s * ‖comm X Y‖ * Real.exp (r * (‖X‖ + ‖Y‖)) := by
              have hsc : 0 ≤ s * ‖comm X Y‖ := mul_nonneg hs0 (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hsc
        _ = s * C := by simp [C, mul_assoc]
    have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hf_deriv s).hasDerivWithinAt)
      (by simp [f, Bfun])
      hBfun
      hbound
      (right_mem_Icc.mpr hr)
    have hfr : f r = NormedSpace.exp (r • X) * NormedSpace.exp (r • Y) -
        NormedSpace.exp (r • (X + Y)) := by
      simp [f, Ψ, NormedSpace.exp_zero]
    rw [hfr] at hfence
    simpa [Bfun, C, mul_assoc] using hfence
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using hnonneg A B t ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have h1 := hnonneg (-A) (-B) (-t) hnt
    have hrewA : (-t) • (-A) = t • A := by simp
    have hrewB : (-t) • (-B) = t • B := by simp
    have hrewAB : (-t) • (-A + -B) = t • (A + B) := by
      rw [← neg_add, smul_neg, neg_smul, neg_neg]
    rw [hrewA, hrewB, hrewAB, comm_neg_neg, norm_neg, norm_neg] at h1
    simpa [abs_of_nonpos ht] using h1

/-! ### Private Strang-Suzuki Helpers -/

private lemma strang_duhamel_residual_norm_le (A B : 𝓐) (s : ℝ) (hs : 0 ≤ s) :
    ‖(1 / 2 : ℝ) •
        (NormedSpace.exp ((s / 2) • A) *
          (A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A) *
          NormedSpace.exp ((s / 2) • A)) +
      NormedSpace.exp ((s / 2) • A) * NormedSpace.exp (s • B) *
        (B * NormedSpace.exp ((s / 2) • A) - NormedSpace.exp ((s / 2) • A) * B)‖ ≤
      ((s ^ 2 / 8) * ‖comm A (comm A B)‖ + (s ^ 2 / 4) * ‖comm B (comm A B)‖) *
        Real.exp (s * (‖A‖ + ‖B‖)) := by
  let C : 𝓐 := comm A B
  let EA : 𝓐 := NormedSpace.exp ((s / 2) • A)
  let EB : 𝓐 := NormedSpace.exp (s • B)
  have hce := exp_continuous_real (𝓐 := 𝓐)
  have hAB_int : A * EB - EB * A =
      ∫ u in (0 : ℝ)..s, NormedSpace.exp (u • B) * C * NormedSpace.exp ((s - u) • B) :=
    comm_exp_eq_integral A B s
  have hBA_int : B * EA - EA * B =
      ∫ u in (0 : ℝ)..s,
        -((1 / 2 : ℝ) •
          (NormedSpace.exp ((u / 2) • A) * C * NormedSpace.exp (((s - u) / 2) • A))) := by
    let ψ : ℝ → 𝓐 := fun u =>
      NormedSpace.exp ((u / 2) • A) * B * NormedSpace.exp (((s - u) / 2) • A)
    have hderiv : ∀ u : ℝ, HasDerivAt ψ
        ((1 / 2 : ℝ) •
          (NormedSpace.exp ((u / 2) • A) * C * NormedSpace.exp (((s - u) / 2) • A))) u := by
      intro u
      have h1 := (hasDerivAt_exp_half A u).mul_const B
      have h2 := hasDerivAt_exp_sub_half A s u
      have hmul := h1.mul h2
      convert hmul using 1
      simp only [C, comm, smul_mul_assoc, mul_smul_comm, mul_neg, mul_sub, sub_mul, smul_sub,
        mul_assoc]
      abel
    have hcont : Continuous fun u : ℝ =>
        (1 / 2 : ℝ) •
          (NormedSpace.exp ((u / 2) • A) * C * NormedSpace.exp (((s - u) / 2) • A)) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hderiv u) (hcont.intervalIntegrable 0 s)
    have h0 : ψ 0 = B * EA := by simp [ψ, EA, NormedSpace.exp_zero]
    have hsψ : ψ s = EA * B := by simp [ψ, EA, NormedSpace.exp_zero]
    rw [h0, hsψ] at hftc
    rw [intervalIntegral.integral_neg, hftc]
    abel
  let f₁ : ℝ → 𝓐 := fun u =>
    NormedSpace.exp (u • B) * C * NormedSpace.exp ((s - u) • B)
  let f₂ : ℝ → 𝓐 := fun u =>
    -((1 / 2 : ℝ) •
      (NormedSpace.exp ((u / 2) • A) * C * NormedSpace.exp (((s - u) / 2) • A)))
  have hf₁_int : IntervalIntegrable f₁ MeasureTheory.volume 0 s :=
    (show Continuous f₁ by dsimp [f₁]; fun_prop).intervalIntegrable 0 s
  have hf₂_int : IntervalIntegrable f₂ MeasureTheory.volume 0 s :=
    (show Continuous f₂ by dsimp [f₂]; fun_prop).intervalIntegrable 0 s
  have hterm1 : (1 / 2 : ℝ) • (EA * (A * EB - EB * A) * EA) =
      ∫ u in (0 : ℝ)..s, (1 / 2 : ℝ) • (EA * f₁ u * EA) := by
    rw [hAB_int, ← integral_const_mul_banach EA f₁ hf₁_int]
    have h1 : IntervalIntegrable (fun u => EA * f₁ u) MeasureTheory.volume 0 s :=
      (show Continuous (fun u => EA * f₁ u) by dsimp [f₁]; fun_prop).intervalIntegrable 0 s
    rw [← integral_mul_const_banach (fun u => EA * f₁ u) EA h1, ← intervalIntegral.integral_smul]
  have hterm2 : EA * EB * (B * EA - EA * B) =
      ∫ u in (0 : ℝ)..s, (EA * EB) * f₂ u := by
    rw [hBA_int, ← integral_const_mul_banach (EA * EB) f₂ hf₂_int]
  have hI1 : IntervalIntegrable (fun u => (1 / 2 : ℝ) • (EA * f₁ u * EA)) MeasureTheory.volume 0 s :=
    (show Continuous (fun u => (1 / 2 : ℝ) • (EA * f₁ u * EA)) by dsimp [f₁]; fun_prop).intervalIntegrable 0 s
  have hI2 : IntervalIntegrable (fun u => (EA * EB) * f₂ u) MeasureTheory.volume 0 s :=
    (show Continuous (fun u => (EA * EB) * f₂ u) by dsimp [f₂]; fun_prop).intervalIntegrable 0 s
  have hcomb : (1 / 2 : ℝ) • (EA * (A * EB - EB * A) * EA) + EA * EB * (B * EA - EA * B) =
      ∫ u in (0 : ℝ)..s, ((1 / 2 : ℝ) • (EA * f₁ u * EA) + (EA * EB) * f₂ u) := by
    rw [hterm1, hterm2, ← intervalIntegral.integral_add hI1 hI2]
  have hint_eq : ∀ u : ℝ,
      (1 / 2 : ℝ) • (EA * f₁ u * EA) + (EA * EB) * f₂ u =
        (1 / 2 : ℝ) •
          (EA * NormedSpace.exp (u • B) *
            ((C * NormedSpace.exp ((s - u) • B) - NormedSpace.exp ((s - u) • B) * C) *
                NormedSpace.exp ((u / 2) • A) +
              NormedSpace.exp ((s - u) • B) *
                (C * NormedSpace.exp ((u / 2) • A) - NormedSpace.exp ((u / 2) • A) * C)) *
            NormedSpace.exp (((s - u) / 2) • A)) := by
    intro u
    have hsplitA : NormedSpace.exp ((u / 2) • A) * NormedSpace.exp (((s - u) / 2) • A) = EA := by
      rw [← exp_add_commute (((Commute.refl A).smul_left _).smul_right _)]
      dsimp [EA]
      congr 1
      rw [← add_smul]
      congr 1
      ring
    have hsplitB : NormedSpace.exp (u • B) * NormedSpace.exp ((s - u) • B) = EB := by
      rw [← exp_add_commute (((Commute.refl B).smul_left _).smul_right _)]
      dsimp [EB]
      congr 1
      rw [← add_smul]
      congr 1
      ring
    have hinner :
        (C * NormedSpace.exp ((s - u) • B) - NormedSpace.exp ((s - u) • B) * C) *
            NormedSpace.exp ((u / 2) • A) +
          NormedSpace.exp ((s - u) • B) *
            (C * NormedSpace.exp ((u / 2) • A) - NormedSpace.exp ((u / 2) • A) * C) =
        C * NormedSpace.exp ((s - u) • B) * NormedSpace.exp ((u / 2) • A) -
          NormedSpace.exp ((s - u) • B) * NormedSpace.exp ((u / 2) • A) * C := by
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [hinner]
    dsimp [f₁, f₂]
    simp only [mul_neg, mul_smul_comm, mul_sub, sub_mul, mul_assoc]
    rw [← sub_eq_add_neg, ← smul_sub]
    congr 1
    have hL : EA * (NormedSpace.exp (u • B) * (C * (NormedSpace.exp ((s - u) • B) *
        (NormedSpace.exp ((u / 2) • A) * NormedSpace.exp (((s - u) / 2) • A))))) =
        EA * (NormedSpace.exp (u • B) * (C * (NormedSpace.exp ((s - u) • B) * EA))) := by
      rw [hsplitA]
    have hR : EA * (NormedSpace.exp (u • B) * (NormedSpace.exp ((s - u) • B) *
        (NormedSpace.exp ((u / 2) • A) * (C * NormedSpace.exp (((s - u) / 2) • A))))) =
        EA * (EB * (NormedSpace.exp ((u / 2) • A) * (C * NormedSpace.exp (((s - u) / 2) • A)))) := by
      rw [← mul_assoc (NormedSpace.exp (u • B)), hsplitB]
    rw [hL, hR]
  let Econst : ℝ := Real.exp (s * (‖A‖ + ‖B‖))
  let g : ℝ → ℝ := fun u =>
    ((1 / 2 : ℝ) * ((s - u) * ‖comm B C‖ + (u / 2) * ‖comm A C‖)) * Econst
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 s :=
    (show Continuous g by dsimp [g]; fun_prop).intervalIntegrable 0 s
  have hpoint : ∀ u ∈ Ioc (0 : ℝ) s,
      ‖(1 / 2 : ℝ) • (EA * f₁ u * EA) + (EA * EB) * f₂ u‖ ≤ g u := by
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu.1
    have hsu : 0 ≤ s - u := sub_nonneg.mpr hu.2
    rw [hint_eq u, norm_smul, Real.norm_of_nonneg (by positivity)]
    set M :=
      (C * NormedSpace.exp ((s - u) • B) - NormedSpace.exp ((s - u) • B) * C) *
          NormedSpace.exp ((u / 2) • A) +
        NormedSpace.exp ((s - u) • B) *
          (C * NormedSpace.exp ((u / 2) • A) - NormedSpace.exp ((u / 2) • A) * C)
    have hM : ‖M‖ ≤ ((s - u) * ‖comm B C‖ + (u / 2) * ‖comm A C‖) *
        Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖) := by
      have h1 : ‖(C * NormedSpace.exp ((s - u) • B) - NormedSpace.exp ((s - u) • B) * C) *
          NormedSpace.exp ((u / 2) • A)‖ ≤
          (s - u) * ‖comm B C‖ * Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖) := by
        calc
          ‖(C * NormedSpace.exp ((s - u) • B) - NormedSpace.exp ((s - u) • B) * C) *
              NormedSpace.exp ((u / 2) • A)‖
              ≤ ‖C * NormedSpace.exp ((s - u) • B) - NormedSpace.exp ((s - u) • B) * C‖ *
                Real.exp ‖(u / 2) • A‖ := norm_mul_exp_le _ _
          _ ≤ ((s - u) * ‖comm C B‖ * Real.exp ((s - u) * ‖B‖)) *
                Real.exp ((u / 2) * ‖A‖) := by
              have hc := norm_comm_exp_le C B (s - u)
              rw [abs_of_nonneg hsu] at hc
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              gcongr
          _ = (s - u) * ‖comm B C‖ * Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖) := by
              rw [norm_comm_symm C B, Real.exp_add]
              ring
      have h2 : ‖NormedSpace.exp ((s - u) • B) *
          (C * NormedSpace.exp ((u / 2) • A) - NormedSpace.exp ((u / 2) • A) * C)‖ ≤
          (u / 2) * ‖comm A C‖ * Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖) := by
        calc
          ‖NormedSpace.exp ((s - u) • B) *
              (C * NormedSpace.exp ((u / 2) • A) - NormedSpace.exp ((u / 2) • A) * C)‖
              ≤ Real.exp ‖(s - u) • B‖ *
                ‖C * NormedSpace.exp ((u / 2) • A) - NormedSpace.exp ((u / 2) • A) * C‖ :=
                norm_exp_mul_le _ _
          _ ≤ Real.exp ((s - u) * ‖B‖) *
                ((u / 2) * ‖comm C A‖ * Real.exp ((u / 2) * ‖A‖)) := by
              have hc := norm_comm_exp_le C A (u / 2)
              rw [abs_of_nonneg (by positivity)] at hc
              rw [norm_smul, Real.norm_of_nonneg hsu]
              gcongr
          _ = (u / 2) * ‖comm A C‖ * Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖) := by
              rw [norm_comm_symm C A, Real.exp_add]
              ring
      calc
        ‖M‖ ≤ ‖(C * NormedSpace.exp ((s - u) • B) - NormedSpace.exp ((s - u) • B) * C) *
              NormedSpace.exp ((u / 2) • A)‖ +
            ‖NormedSpace.exp ((s - u) • B) *
              (C * NormedSpace.exp ((u / 2) • A) - NormedSpace.exp ((u / 2) • A) * C)‖ :=
            norm_add_le _ _
        _ ≤ (s - u) * ‖comm B C‖ * Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖) +
            (u / 2) * ‖comm A C‖ * Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖) := add_le_add h1 h2
        _ = ((s - u) * ‖comm B C‖ + (u / 2) * ‖comm A C‖) *
            Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖) := by ring
    have houter : ‖EA * NormedSpace.exp (u • B) * M * NormedSpace.exp (((s - u) / 2) • A)‖ ≤
        Real.exp ((s / 2) * ‖A‖) * Real.exp (u * ‖B‖) * ‖M‖ *
          Real.exp (((s - u) / 2) * ‖A‖) := by
      calc
        ‖EA * NormedSpace.exp (u • B) * M * NormedSpace.exp (((s - u) / 2) • A)‖
            ≤ ‖EA * NormedSpace.exp (u • B) * M‖ * Real.exp ‖((s - u) / 2) • A‖ :=
              norm_mul_exp_le _ _
        _ = ‖EA * (NormedSpace.exp (u • B) * M)‖ * Real.exp (((s - u) / 2) * ‖A‖) := by
              rw [mul_assoc, norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ (Real.exp ‖(s / 2) • A‖ * ‖NormedSpace.exp (u • B) * M‖) *
              Real.exp (((s - u) / 2) * ‖A‖) :=
              mul_le_mul_of_nonneg_right (norm_exp_mul_le _ _) (Real.exp_nonneg _)
        _ ≤ (Real.exp ((s / 2) * ‖A‖) * (Real.exp ‖u • B‖ * ‖M‖)) *
              Real.exp (((s - u) / 2) * ‖A‖) := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              gcongr
              exact norm_exp_mul_le _ _
        _ = Real.exp ((s / 2) * ‖A‖) * Real.exp (u * ‖B‖) * ‖M‖ *
              Real.exp (((s - u) / 2) * ‖A‖) := by
              rw [norm_smul, Real.norm_of_nonneg hu0]
              ring
    have hexp_sum :
        Real.exp ((s / 2) * ‖A‖) * Real.exp (u * ‖B‖) *
          Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖) * Real.exp (((s - u) / 2) * ‖A‖) = Econst := by
      dsimp [Econst]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      (1 / 2 : ℝ) * ‖EA * NormedSpace.exp (u • B) * M * NormedSpace.exp (((s - u) / 2) • A)‖
          ≤ (1 / 2 : ℝ) * (Real.exp ((s / 2) * ‖A‖) * Real.exp (u * ‖B‖) * ‖M‖ *
              Real.exp (((s - u) / 2) * ‖A‖)) :=
            mul_le_mul_of_nonneg_left houter (by positivity)
      _ ≤ (1 / 2 : ℝ) * (Real.exp ((s / 2) * ‖A‖) * Real.exp (u * ‖B‖) *
            (((s - u) * ‖comm B C‖ + (u / 2) * ‖comm A C‖) *
              Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖)) *
            Real.exp (((s - u) / 2) * ‖A‖)) := by
            gcongr
      _ = g u := by
            dsimp [g]
            calc
              (1 / 2 : ℝ) * (Real.exp ((s / 2) * ‖A‖) * Real.exp (u * ‖B‖) *
                  (((s - u) * ‖comm B C‖ + (u / 2) * ‖comm A C‖) *
                    Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖)) *
                  Real.exp (((s - u) / 2) * ‖A‖))
                  = ((1 / 2 : ℝ) * ((s - u) * ‖comm B C‖ + (u / 2) * ‖comm A C‖)) *
                    (Real.exp ((s / 2) * ‖A‖) * Real.exp (u * ‖B‖) *
                      Real.exp ((s - u) * ‖B‖ + (u / 2) * ‖A‖) *
                      Real.exp (((s - u) / 2) * ‖A‖)) := by ring
              _ = ((1 / 2 : ℝ) * ((s - u) * ‖comm B C‖ + (u / 2) * ‖comm A C‖)) * Econst := by
                    rw [hexp_sum]
  let G : ℝ → ℝ := fun u =>
    ((1 / 2 : ℝ) * ((s * u - u ^ 2 / 2) * ‖comm B C‖ + (u ^ 2 / 4) * ‖comm A C‖)) * Econst
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (g u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => s * x - x ^ 2 / 2) (s - u) u := by
      have hlin : HasDerivAt (fun x : ℝ => s * x) s u := by
        simpa using (hasDerivAt_id' u).const_mul s
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        convert (hasDerivAt_pow 2 u).div_const 2 using 1
        ring
      exact hlin.sub hsq
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (u / 2) u := by
      convert (hasDerivAt_pow 2 u).div_const 4 using 1
      ring
    have h3 := ((h1.mul_const ‖comm B C‖).add (h2.mul_const ‖comm A C‖)).const_mul (1 / 2 : ℝ)
    exact h3.mul_const Econst
  have hG_int : ∫ u in (0 : ℝ)..s, g u = G s - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hG_deriv u) hg_int
  rw [hcomb]
  calc
    ‖∫ u in (0 : ℝ)..s, ((1 / 2 : ℝ) • (EA * f₁ u * EA) + (EA * EB) * f₂ u)‖
        ≤ ∫ u in (0 : ℝ)..s, g u :=
          intervalIntegral.norm_integral_le_of_norm_le hs
            (Filter.Eventually.of_forall hpoint) hg_int
    _ = G s - G 0 := hG_int
    _ = ((s ^ 2 / 8) * ‖comm A (comm A B)‖ + (s ^ 2 / 4) * ‖comm B (comm A B)‖) *
        Real.exp (s * (‖A‖ + ‖B‖)) := by
          dsimp [G, C, Econst]
          ring

/-- BCH-sharp single-step third-order double-commutator bound for Strang-Suzuki splitting. -/
private lemma norm_strang_step_le (A B : 𝓐) (t : ℝ) :
    ‖strangSplit A B t - NormedSpace.exp (t • (A + B))‖ ≤
      |t| ^ 3 * ((1 / 24 : ℝ) * ‖comm A (comm A B)‖ + (1 / 12 : ℝ) * ‖comm B (comm A B)‖) *
        Real.exp (|t| * (‖A‖ + ‖B‖)) := by
  have hnonneg : ∀ (X Y : 𝓐) (r : ℝ), 0 ≤ r →
      ‖strangSplit X Y r - NormedSpace.exp (r • (X + Y))‖ ≤
        r ^ 3 * ((1 / 24 : ℝ) * ‖comm X (comm X Y)‖ + (1 / 12 : ℝ) * ‖comm Y (comm X Y)‖) *
          Real.exp (r * (‖X‖ + ‖Y‖)) := by
    intro X Y r hr
    let Θ : ℝ → 𝓐 := fun s => strangSplit X Y s * NormedSpace.exp ((r - s) • (X + Y))
    let f : ℝ → 𝓐 := fun s => Θ s - Θ 0
    let R : ℝ → 𝓐 := fun s =>
      (1 / 2 : ℝ) •
          (NormedSpace.exp ((s / 2) • X) *
            (X * NormedSpace.exp (s • Y) - NormedSpace.exp (s • Y) * X) *
            NormedSpace.exp ((s / 2) • X)) +
        NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
          (Y * NormedSpace.exp ((s / 2) • X) - NormedSpace.exp ((s / 2) • X) * Y)
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (R s * NormedSpace.exp ((r - s) • (X + Y))) s := by
      intro s
      have hE1 := hasDerivAt_exp_half X s
      have hEY := hasDerivAt_exp_smul_const' Y s
      have hE2 := hasDerivAt_exp_half' X s
      have hS : HasDerivAt (strangSplit X Y)
          (((1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * X) * NormedSpace.exp (s • Y) +
              NormedSpace.exp ((s / 2) • X) * (Y * NormedSpace.exp (s • Y))) *
              NormedSpace.exp ((s / 2) • X) +
            NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
              ((1 / 2 : ℝ) • (X * NormedSpace.exp ((s / 2) • X)))) s :=
        (hE1.mul hEY).mul hE2
      have hXY := hasDerivAt_exp_sub (X + Y) r s
      have hmul := (hS.mul hXY).sub_const (Θ 0)
      convert hmul using 1
      have hcommX : X * NormedSpace.exp ((s / 2) • X) = NormedSpace.exp ((s / 2) • X) * X :=
        (((Commute.refl X).smul_right (s / 2)).exp_right).eq
      have hcommY : Y * NormedSpace.exp (s • Y) = NormedSpace.exp (s • Y) * Y :=
        (((Commute.refl Y).smul_right s).exp_right).eq
      have hSdiff :
          ((1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * X) * NormedSpace.exp (s • Y) +
              NormedSpace.exp ((s / 2) • X) * (Y * NormedSpace.exp (s • Y))) *
              NormedSpace.exp ((s / 2) • X) +
            NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
              ((1 / 2 : ℝ) • (X * NormedSpace.exp ((s / 2) • X))) -
            strangSplit X Y s * (X + Y) = R s := by
        dsimp only [strangSplit, R]
        have hhalf : ∀ Z : 𝓐, (1 / 2 : ℝ) • Z + (1 / 2 : ℝ) • Z = Z := by
          intro Z
          rw [← add_smul]
          norm_num
        have hXterm :
            NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
              (NormedSpace.exp ((s / 2) • X) * X) =
            (1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
                (X * NormedSpace.exp ((s / 2) • X))) +
              (1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
                (X * NormedSpace.exp ((s / 2) • X))) := by
          rw [← hcommX, hhalf]
        calc
          ((1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * X) * NormedSpace.exp (s • Y) +
              NormedSpace.exp ((s / 2) • X) * (Y * NormedSpace.exp (s • Y))) *
              NormedSpace.exp ((s / 2) • X) +
            NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
              ((1 / 2 : ℝ) • (X * NormedSpace.exp ((s / 2) • X))) -
            NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
              NormedSpace.exp ((s / 2) • X) * (X + Y)
              = (1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * X * NormedSpace.exp (s • Y) *
                    NormedSpace.exp ((s / 2) • X)) +
                  NormedSpace.exp ((s / 2) • X) * (NormedSpace.exp (s • Y) * Y) *
                    NormedSpace.exp ((s / 2) • X) +
                  (1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
                    (X * NormedSpace.exp ((s / 2) • X))) -
                  NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
                    (NormedSpace.exp ((s / 2) • X) * X) -
                  NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
                    (NormedSpace.exp ((s / 2) • X) * Y) := by
                rw [hcommY]
                simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
                abel
          _ = (1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * X * NormedSpace.exp (s • Y) *
                    NormedSpace.exp ((s / 2) • X)) -
                (1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
                    (X * NormedSpace.exp ((s / 2) • X))) +
                (NormedSpace.exp ((s / 2) • X) * (NormedSpace.exp (s • Y) * Y) *
                    NormedSpace.exp ((s / 2) • X) -
                  NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
                    (NormedSpace.exp ((s / 2) • X) * Y)) := by
                rw [hXterm]
                abel
          _ = (1 / 2 : ℝ) •
                  (NormedSpace.exp ((s / 2) • X) *
                    (X * NormedSpace.exp (s • Y) - NormedSpace.exp (s • Y) * X) *
                    NormedSpace.exp ((s / 2) • X)) +
                NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
                  (Y * NormedSpace.exp ((s / 2) • X) - NormedSpace.exp ((s / 2) • X) * Y) := by
                rw [← smul_sub]
                simp only [mul_sub, sub_mul, mul_assoc]
      calc
        R s * NormedSpace.exp ((r - s) • (X + Y))
            = (((1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * X) * NormedSpace.exp (s • Y) +
                  NormedSpace.exp ((s / 2) • X) * (Y * NormedSpace.exp (s • Y))) *
                  NormedSpace.exp ((s / 2) • X) +
                NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
                  ((1 / 2 : ℝ) • (X * NormedSpace.exp ((s / 2) • X))) -
                strangSplit X Y s * (X + Y)) * NormedSpace.exp ((r - s) • (X + Y)) := by
              rw [hSdiff]
        _ = (((1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • X) * X) * NormedSpace.exp (s • Y) +
                NormedSpace.exp ((s / 2) • X) * (Y * NormedSpace.exp (s • Y))) *
                NormedSpace.exp ((s / 2) • X) +
              NormedSpace.exp ((s / 2) • X) * NormedSpace.exp (s • Y) *
                ((1 / 2 : ℝ) • (X * NormedSpace.exp ((s / 2) • X)))) *
              NormedSpace.exp ((r - s) • (X + Y)) +
            strangSplit X Y s * -((X + Y) * NormedSpace.exp ((r - s) • (X + Y))) := by
              simp only [sub_mul, mul_neg, mul_assoc]
              abel
    let K : ℝ := ((1 / 8 : ℝ) * ‖comm X (comm X Y)‖ + (1 / 4 : ℝ) * ‖comm Y (comm X Y)‖) *
      Real.exp (r * (‖X‖ + ‖Y‖))
    let Bfun : ℝ → ℝ := fun s => (s ^ 3 / 3) * K
    have hBfun : ∀ s : ℝ, HasDerivAt Bfun (s ^ 2 * K) s := by
      intro s
      have hcu : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ (3 - 1)) s := hasDerivAt_pow 3 s
      convert (hcu.div_const 3).mul_const K using 1
      ring
    have hbound : ∀ s ∈ Ico (0 : ℝ) r,
        ‖R s * NormedSpace.exp ((r - s) • (X + Y))‖ ≤ s ^ 2 * K := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hsr : 0 ≤ r - s := sub_nonneg.mpr (le_of_lt hs.2)
      have hRs := strang_duhamel_residual_norm_le X Y s hs0
      have hexp_le : s * (‖X‖ + ‖Y‖) + (r - s) * ‖X + Y‖ ≤ r * (‖X‖ + ‖Y‖) := by
        have htri : ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := norm_add_le X Y
        nlinarith
      calc
        ‖R s * NormedSpace.exp ((r - s) • (X + Y))‖
            ≤ ‖R s‖ * Real.exp ‖(r - s) • (X + Y)‖ := norm_mul_exp_le _ _
        _ ≤ (((s ^ 2 / 8) * ‖comm X (comm X Y)‖ + (s ^ 2 / 4) * ‖comm Y (comm X Y)‖) *
              Real.exp (s * (‖X‖ + ‖Y‖))) * Real.exp ((r - s) * ‖X + Y‖) := by
              rw [norm_smul, Real.norm_of_nonneg hsr]
              exact mul_le_mul_of_nonneg_right hRs (Real.exp_nonneg _)
        _ = s ^ 2 * ((1 / 8 : ℝ) * ‖comm X (comm X Y)‖ + (1 / 4 : ℝ) * ‖comm Y (comm X Y)‖) *
              Real.exp (s * (‖X‖ + ‖Y‖) + (r - s) * ‖X + Y‖) := by
              rw [Real.exp_add]
              ring
        _ ≤ s ^ 2 * ((1 / 8 : ℝ) * ‖comm X (comm X Y)‖ + (1 / 4 : ℝ) * ‖comm Y (comm X Y)‖) *
              Real.exp (r * (‖X‖ + ‖Y‖)) := by
              have hpre : 0 ≤ s ^ 2 *
                  ((1 / 8 : ℝ) * ‖comm X (comm X Y)‖ + (1 / 4 : ℝ) * ‖comm Y (comm X Y)‖) := by
                positivity
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hpre
        _ = s ^ 2 * K := by simp [K, mul_assoc]
    have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hf_deriv s).hasDerivWithinAt)
      (by simp [f, Bfun])
      hBfun
      hbound
      (right_mem_Icc.mpr hr)
    have hfr : f r = strangSplit X Y r - NormedSpace.exp (r • (X + Y)) := by
      simp [f, Θ, strangSplit, NormedSpace.exp_zero]
    rw [hfr] at hfence
    calc
      ‖strangSplit X Y r - NormedSpace.exp (r • (X + Y))‖ ≤ Bfun r := hfence
      _ = r ^ 3 * ((1 / 24 : ℝ) * ‖comm X (comm X Y)‖ + (1 / 12 : ℝ) * ‖comm Y (comm X Y)‖) *
            Real.exp (r * (‖X‖ + ‖Y‖)) := by
            dsimp [Bfun, K]
            ring
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using hnonneg A B t ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have h1 := hnonneg (-A) (-B) (-t) hnt
    have hS : strangSplit (-A) (-B) (-t) = strangSplit A B t := by
      simp only [strangSplit]
      have h1' : ((-t) / 2) • (-A) = (t / 2) • A := by
        rw [neg_div, smul_neg, neg_smul, neg_neg]
      have h2' : (-t) • (-B) = t • B := by simp
      rw [h1', h2']
    have hAB : (-t) • (-A + -B) = t • (A + B) := by
      rw [← neg_add, smul_neg, neg_smul, neg_neg]
    have hCA : ‖comm (-A) (comm (-A) (-B))‖ = ‖comm A (comm A B)‖ := by
      rw [comm_neg_neg, comm_neg_left, norm_neg]
    have hCB : ‖comm (-B) (comm (-A) (-B))‖ = ‖comm B (comm A B)‖ := by
      rw [comm_neg_neg, comm_neg_left, norm_neg]
    rw [hS, hAB, hCA, hCB, norm_neg, norm_neg] at h1
    simpa [abs_of_nonpos ht] using h1

end BanachHelpers

/-! ## Section 4: Theorem 1 — Banach Duhamel Identity and Lie-Trotter Product Formula -/

/--
**Theorem 1 (`thm_banach_duhamel_and_lie_trotter_commutator_bound`).**
Over any complete normed unital `ℝ`-algebra `𝓐` and any two (not necessarily commuting) elements
`A, B : 𝓐`:
1. Exact commutator-exponential integral identity for all `s : ℝ`.
2. Exact Duhamel integral identity for `exp(t A) * exp(t B) - exp(t (A + B))` for all `t : ℝ`.
3. Sharp single-step commutator bound with optimal constant `t^2 / 2` for all `t : ℝ`.
4. Full non-commutative `n`-step Lie-Trotter product error bound `O(1 / n)` for all `t : ℝ`
   and all `n ≥ 1`.
5. Genuine operator-norm convergence of `(exp((t / n) • A) * exp((t / n) • B)) ^ n` to
   `exp(t • (A + B))` as `n → ∞` for all `t : ℝ`.
-/
theorem thm_banach_duhamel_and_lie_trotter_commutator_bound
    {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    (A B : 𝓐) :
    (∀ s : ℝ,
      A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A =
        ∫ u in (0 : ℝ)..s,
          NormedSpace.exp (u • B) * comm A B * NormedSpace.exp ((s - u) • B)) ∧
    (∀ t : ℝ,
      NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B)) =
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp (s • A) * (A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A) *
            NormedSpace.exp ((t - s) • (A + B))) ∧
    (∀ t : ℝ,
      ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B))‖ ≤
        (t ^ 2 / 2) * ‖comm A B‖ * Real.exp (|t| * (‖A‖ + ‖B‖))) ∧
    (∀ (t : ℝ) (n : ℕ), 1 ≤ n →
      ‖(NormedSpace.exp ((t / (n : ℝ)) • A) * NormedSpace.exp ((t / (n : ℝ)) • B)) ^ n -
          NormedSpace.exp (t • (A + B))‖ ≤
        (t ^ 2 / (2 * (n : ℝ))) * ‖comm A B‖ * Real.exp (|t| * (‖A‖ + ‖B‖))) ∧
    (∀ t : ℝ,
      Tendsto
        (fun n : ℕ =>
          (NormedSpace.exp ((t / (n : ℝ)) • A) * NormedSpace.exp ((t / (n : ℝ)) • B)) ^ n)
        atTop (𝓝 (NormedSpace.exp (t • (A + B))))) := by
  have h1 : ∀ s : ℝ,
      A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A =
        ∫ u in (0 : ℝ)..s,
          NormedSpace.exp (u • B) * comm A B * NormedSpace.exp ((s - u) • B) :=
    comm_exp_eq_integral A B
  have h2 : ∀ t : ℝ,
      NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B)) =
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp (s • A) * (A * NormedSpace.exp (s • B) - NormedSpace.exp (s • B) * A) *
            NormedSpace.exp ((t - s) • (A + B)) :=
    duhamel_lie_trotter_eq_integral A B
  have h3 : ∀ t : ℝ,
      ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B))‖ ≤
        (t ^ 2 / 2) * ‖comm A B‖ * Real.exp (|t| * (‖A‖ + ‖B‖)) :=
    norm_lie_trotter_step_le A B
  have h4 : ∀ (t : ℝ) (n : ℕ), 1 ≤ n →
      ‖(NormedSpace.exp ((t / (n : ℝ)) • A) * NormedSpace.exp ((t / (n : ℝ)) • B)) ^ n -
          NormedSpace.exp (t • (A + B))‖ ≤
        (t ^ 2 / (2 * (n : ℝ))) * ‖comm A B‖ * Real.exp (|t| * (‖A‖ + ‖B‖)) := by
    intro t n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    let h := t / (n : ℝ)
    let X : 𝓐 := NormedSpace.exp (h • A) * NormedSpace.exp (h • B)
    let Y : 𝓐 := NormedSpace.exp (h • (A + B))
    have hYn : Y ^ n = NormedSpace.exp (t • (A + B)) := by
      rw [← exp_nsmul_eq n, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul]
      congr 2
      dsimp [h]
      field_simp [hn_ne]
    let a : ℝ := |h| * (‖A‖ + ‖B‖)
    have hX : ∀ Z : 𝓐, ‖X * Z‖ ≤ Real.exp a * ‖Z‖ := by
      intro Z
      calc
        ‖X * Z‖ = ‖NormedSpace.exp (h • A) * (NormedSpace.exp (h • B) * Z)‖ := by
              simp [X, mul_assoc]
        _ ≤ Real.exp ‖h • A‖ * ‖NormedSpace.exp (h • B) * Z‖ := norm_exp_mul_le _ _
        _ ≤ Real.exp ‖h • A‖ * (Real.exp ‖h • B‖ * ‖Z‖) :=
              mul_le_mul_of_nonneg_left (norm_exp_mul_le _ _) (Real.exp_nonneg _)
        _ = Real.exp a * ‖Z‖ := by
              rw [← mul_assoc, ← Real.exp_add, norm_smul, norm_smul, Real.norm_eq_abs]
              congr 2
              dsimp [a]
              ring
    have hY : ∀ Z : 𝓐, ‖Z * Y‖ ≤ ‖Z‖ * Real.exp a := by
      intro Z
      have hle : |h| * ‖A + B‖ ≤ a := by
        dsimp [a]
        exact mul_le_mul_of_nonneg_left (norm_add_le A B) (abs_nonneg h)
      calc
        ‖Z * Y‖ ≤ ‖Z‖ * Real.exp ‖h • (A + B)‖ := norm_mul_exp_le _ _
        _ = ‖Z‖ * Real.exp (|h| * ‖A + B‖) := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖Z‖ * Real.exp a :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg Z)
    have hstep : ‖X - Y‖ ≤ ((h ^ 2 / 2) * ‖comm A B‖) * Real.exp a := by
      simpa [X, Y, a, mul_assoc] using h3 h
    have htele := norm_pow_sub_pow_le_of_step hX hY hstep n
    rw [hYn] at htele
    have hna : (n : ℝ) * a = |t| * (‖A‖ + ‖B‖) := by
      dsimp [a, h]
      rw [abs_div, abs_of_pos hn_pos]
      field_simp [hn_ne]
    have hcoeff : (n : ℝ) * ((h ^ 2 / 2) * ‖comm A B‖) = (t ^ 2 / (2 * (n : ℝ))) * ‖comm A B‖ := by
      dsimp [h]
      field_simp [hn_ne]
    rw [hna, hcoeff] at htele
    exact htele
  have h5 : ∀ t : ℝ,
      Tendsto
        (fun n : ℕ =>
          (NormedSpace.exp ((t / (n : ℝ)) • A) * NormedSpace.exp ((t / (n : ℝ)) • B)) ^ n)
        atTop (𝓝 (NormedSpace.exp (t • (A + B)))) := by
    intro t
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C : ℝ := (t ^ 2 / 2) * ‖comm A B‖ * Real.exp (|t| * (‖A‖ + ‖B‖))
    have hC_tend : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hC_tend
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hle := h4 t n hn
    calc
      ‖(NormedSpace.exp ((t / (n : ℝ)) • A) * NormedSpace.exp ((t / (n : ℝ)) • B)) ^ n -
          NormedSpace.exp (t • (A + B))‖
          ≤ (t ^ 2 / (2 * (n : ℝ))) * ‖comm A B‖ * Real.exp (|t| * (‖A‖ + ‖B‖)) := hle
      _ = C / (n : ℝ) := by
            dsimp [C]
            ring
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## Section 5: Theorem 2 — Strang-Suzuki Second-Order Cancellation and `O(1 / n²)` Convergence -/

/--
**Theorem 2 (`thm_banach_strang_suzuki_second_order_cancellation`).**
Over any complete normed unital `ℝ`-algebra `𝓐` and any two (not necessarily commuting) elements
`A, B : 𝓐`, the palindromic Strang-Suzuki splitting
`S(t) = exp((t / 2) • A) * exp(t • B) * exp((t / 2) • A)` satisfies:
1. Exact first-order cancellation: `d/dt [S(t) - exp(t • (A + B))]|_{t=0} = 0`.
2. Exact second-order cancellation: `(t^2)⁻¹ • (S(t) - exp(t • (A + B))) → 0` as `t → 0, t ≠ 0`.
3. Exact BCH-sharp third-order iterated-commutator remainder bound with optimal constants
   `1 / 24` and `1 / 12` for all `t : ℝ`.
4. Full `n`-step `O(1 / n^2)` global product error bound for all `t : ℝ` and `n ≥ 1`.
5. Genuine operator-norm convergence `(S(t / n)) ^ n → exp(t • (A + B))` as `n → ∞`.
-/
theorem thm_banach_strang_suzuki_second_order_cancellation
    {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    (A B : 𝓐) :
    HasDerivAt (fun t : ℝ => strangSplit A B t - NormedSpace.exp (t • (A + B))) 0 0 ∧
    Tendsto
      (fun t : ℝ => (t ^ 2)⁻¹ • (strangSplit A B t - NormedSpace.exp (t • (A + B))))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) ∧
    (∀ t : ℝ,
      ‖strangSplit A B t - NormedSpace.exp (t • (A + B))‖ ≤
        |t| ^ 3 * ((1 / 24 : ℝ) * ‖comm A (comm A B)‖ + (1 / 12 : ℝ) * ‖comm B (comm A B)‖) *
          Real.exp (|t| * (‖A‖ + ‖B‖))) ∧
    (∀ (t : ℝ) (n : ℕ), 1 ≤ n →
      ‖(strangSplit A B (t / (n : ℝ))) ^ n - NormedSpace.exp (t • (A + B))‖ ≤
        (|t| ^ 3 / (n : ℝ) ^ 2) *
          ((1 / 24 : ℝ) * ‖comm A (comm A B)‖ + (1 / 12 : ℝ) * ‖comm B (comm A B)‖) *
          Real.exp (|t| * (‖A‖ + ‖B‖))) ∧
    (∀ t : ℝ,
      Tendsto
        (fun n : ℕ => (strangSplit A B (t / (n : ℝ))) ^ n)
        atTop (𝓝 (NormedSpace.exp (t • (A + B))))) := by
  let K : ℝ := (1 / 24 : ℝ) * ‖comm A (comm A B)‖ + (1 / 12 : ℝ) * ‖comm B (comm A B)‖
  have h3 : ∀ t : ℝ,
      ‖strangSplit A B t - NormedSpace.exp (t • (A + B))‖ ≤
        |t| ^ 3 * K * Real.exp (|t| * (‖A‖ + ‖B‖)) :=
    norm_strang_step_le A B
  have h1 : HasDerivAt (fun t : ℝ => strangSplit A B t - NormedSpace.exp (t • (A + B))) 0 0 := by
    have hE1 := hasDerivAt_exp_half A (0 : ℝ)
    have hEB := hasDerivAt_exp_smul_const' B (0 : ℝ)
    have hE2 := hasDerivAt_exp_half' A (0 : ℝ)
    have hS : HasDerivAt (strangSplit A B)
        (((1 / 2 : ℝ) • (NormedSpace.exp (((0 : ℝ) / 2) • A) * A) *
            NormedSpace.exp ((0 : ℝ) • B) +
          NormedSpace.exp (((0 : ℝ) / 2) • A) * (B * NormedSpace.exp ((0 : ℝ) • B))) *
          NormedSpace.exp (((0 : ℝ) / 2) • A) +
        NormedSpace.exp (((0 : ℝ) / 2) • A) * NormedSpace.exp ((0 : ℝ) • B) *
          ((1 / 2 : ℝ) • (A * NormedSpace.exp (((0 : ℝ) / 2) • A)))) 0 :=
      (hE1.mul hEB).mul hE2
    have hAB := hasDerivAt_exp_smul_const (A + B) (0 : ℝ)
    convert hS.sub hAB using 1
    simp only [zero_div, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
    have hhalf : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • A = A := by
      rw [← add_smul]
      norm_num
    calc
      (0 : 𝓐) = ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • A + B) - (A + B) := by rw [hhalf]; abel
      _ = (1 / 2 : ℝ) • A + B + (1 / 2 : ℝ) • A - (A + B) := by abel
  have h2 : Tendsto
      (fun t : ℝ => (t ^ 2)⁻¹ • (strangSplit A B t - NormedSpace.exp (t • (A + B))))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hbound_tend : Tendsto (fun t : ℝ => |t| * K * Real.exp (|t| * (‖A‖ + ‖B‖)))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous fun t : ℝ => |t| * K * Real.exp (|t| * (‖A‖ + ‖B‖)) := by fun_prop
      have h0 : |((0 : ℝ))| * K * Real.exp (|(0 : ℝ)| * (‖A‖ + ‖B‖)) = 0 := by simp
      simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hbound_tend
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have ht_abs : 0 < |t| := abs_pos.mpr ht
    have hsq : |t ^ 2| = |t| ^ 2 := abs_pow t 2
    calc
      ‖(t ^ 2)⁻¹ • (strangSplit A B t - NormedSpace.exp (t • (A + B)))‖
          = (|t| ^ 2)⁻¹ * ‖strangSplit A B t - NormedSpace.exp (t • (A + B))‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, hsq]
      _ ≤ (|t| ^ 2)⁻¹ * (|t| ^ 3 * K * Real.exp (|t| * (‖A‖ + ‖B‖))) :=
            mul_le_mul_of_nonneg_left (h3 t) (by positivity)
      _ = |t| * K * Real.exp (|t| * (‖A‖ + ‖B‖)) := by
            have hne : |t| ≠ 0 := ne_of_gt ht_abs
            field_simp [hne]
  have h4 : ∀ (t : ℝ) (n : ℕ), 1 ≤ n →
      ‖(strangSplit A B (t / (n : ℝ))) ^ n - NormedSpace.exp (t • (A + B))‖ ≤
        (|t| ^ 3 / (n : ℝ) ^ 2) * K * Real.exp (|t| * (‖A‖ + ‖B‖)) := by
    intro t n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    let h := t / (n : ℝ)
    let X : 𝓐 := strangSplit A B h
    let Y : 𝓐 := NormedSpace.exp (h • (A + B))
    have hYn : Y ^ n = NormedSpace.exp (t • (A + B)) := by
      rw [← exp_nsmul_eq n, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul]
      congr 2
      dsimp [h]
      field_simp [hn_ne]
    let a : ℝ := |h| * (‖A‖ + ‖B‖)
    have hX : ∀ Z : 𝓐, ‖X * Z‖ ≤ Real.exp a * ‖Z‖ := by
      intro Z
      have hhalf : |(h / 2)| = |h| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        ‖X * Z‖ = ‖NormedSpace.exp ((h / 2) • A) *
            (NormedSpace.exp (h • B) * (NormedSpace.exp ((h / 2) • A) * Z))‖ := by
              simp [X, strangSplit, mul_assoc]
        _ ≤ Real.exp ‖(h / 2) • A‖ * ‖NormedSpace.exp (h • B) * (NormedSpace.exp ((h / 2) • A) * Z)‖ :=
              norm_exp_mul_le _ _
        _ ≤ Real.exp ‖(h / 2) • A‖ *
              (Real.exp ‖h • B‖ * ‖NormedSpace.exp ((h / 2) • A) * Z‖) :=
              mul_le_mul_of_nonneg_left (norm_exp_mul_le _ _) (Real.exp_nonneg _)
        _ ≤ Real.exp ‖(h / 2) • A‖ *
              (Real.exp ‖h • B‖ * (Real.exp ‖(h / 2) • A‖ * ‖Z‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (norm_exp_mul_le _ _) (Real.exp_nonneg _))
                (Real.exp_nonneg _)
        _ = Real.exp a * ‖Z‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hhalf]
              rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
              congr 2
              dsimp [a]
              ring
    have hY : ∀ Z : 𝓐, ‖Z * Y‖ ≤ ‖Z‖ * Real.exp a := by
      intro Z
      have hle : |h| * ‖A + B‖ ≤ a := by
        dsimp [a]
        exact mul_le_mul_of_nonneg_left (norm_add_le A B) (abs_nonneg h)
      calc
        ‖Z * Y‖ ≤ ‖Z‖ * Real.exp ‖h • (A + B)‖ := norm_mul_exp_le _ _
        _ = ‖Z‖ * Real.exp (|h| * ‖A + B‖) := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖Z‖ * Real.exp a :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg Z)
    have hstep : ‖X - Y‖ ≤ (|h| ^ 3 * K) * Real.exp a := by
      simpa [X, Y, a, mul_assoc] using h3 h
    have htele := norm_pow_sub_pow_le_of_step hX hY hstep n
    rw [hYn] at htele
    have hna : (n : ℝ) * a = |t| * (‖A‖ + ‖B‖) := by
      dsimp [a, h]
      rw [abs_div, abs_of_pos hn_pos]
      field_simp [hn_ne]
    have hcoeff : (n : ℝ) * (|h| ^ 3 * K) = (|t| ^ 3 / (n : ℝ) ^ 2) * K := by
      dsimp [h]
      rw [abs_div, abs_of_pos hn_pos]
      field_simp [hn_ne]
    rw [hna, hcoeff] at htele
    exact htele
  have h5 : ∀ t : ℝ,
      Tendsto
        (fun n : ℕ => (strangSplit A B (t / (n : ℝ))) ^ n)
        atTop (𝓝 (NormedSpace.exp (t • (A + B)))) := by
    intro t
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C : ℝ := |t| ^ 3 * K * Real.exp (|t| * (‖A‖ + ‖B‖))
    have hC_tend : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hC_tend
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hle := h4 t n hn
    have hC_nonneg : 0 ≤ C := by dsimp [C, K]; positivity
    calc
      ‖(strangSplit A B (t / (n : ℝ))) ^ n - NormedSpace.exp (t • (A + B))‖
          ≤ (|t| ^ 3 / (n : ℝ) ^ 2) * K * Real.exp (|t| * (‖A‖ + ‖B‖)) := hle
      _ = C / (n : ℝ) ^ 2 := by dsimp [C]; ring
      _ ≤ C / (n : ℝ) := div_le_div_of_nonneg_left hC_nonneg hn_pos hsq
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## Section 6: Theorem 3 — Graph Lieb-Robinson Exponential Light-Cone Bound -/

section LiebRobinsonHelpers

private lemma comm_jacobi {𝓐 : Type*} [Ring 𝓐] (X Y Z : 𝓐) :
    comm (comm X Y) Z = comm X (comm Y Z) - comm Y (comm X Z) := by
  simp only [comm, mul_sub, sub_mul, mul_assoc]
  abel

private lemma comm_add_left {𝓐 : Type*} [Ring 𝓐] (X Y Z : 𝓐) :
    comm (X + Y) Z = comm X Z + comm Y Z := by
  simp only [comm, add_mul, mul_add]
  abel

private lemma comm_finset_sum_left {ι 𝓐 : Type*} [Ring 𝓐]
    (s : Finset ι) (f : ι → 𝓐) (Z : 𝓐) :
    comm (∑ i ∈ s, f i) Z = ∑ i ∈ s, comm (f i) Z := by
  simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma comm_finset_sum_right {ι 𝓐 : Type*} [Ring 𝓐]
    (s : Finset ι) (Z : 𝓐) (f : ι → 𝓐) :
    comm Z (∑ i ∈ s, f i) = ∑ i ∈ s, comm Z (f i) := by
  simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma norm_comm_le {𝓐 : Type*} [NormedRing 𝓐] (X Y : 𝓐) :
    ‖comm X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  calc
    ‖comm X Y‖ = ‖X * Y - Y * X‖ := rfl
    _ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖X‖ * ‖Y‖ := by ring

private lemma heisenbergEvol_zero {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (H A : 𝓐) : heisenbergEvol H 0 A = A := by
  simp [heisenbergEvol, NormedSpace.exp_zero]

private lemma heisenbergEvol_zero_gen {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (t : ℝ) (A : 𝓐) : heisenbergEvol (0 : 𝓐) t A = A := by
  simp [heisenbergEvol, NormedSpace.exp_zero]

private lemma heisenbergEvol_comm {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    [CompleteSpace 𝓐] (H : 𝓐) (t : ℝ) (X Y : 𝓐) :
    heisenbergEvol H t (comm X Y) = comm (heisenbergEvol H t X) (heisenbergEvol H t Y) := by
  have hcancel : NormedSpace.exp ((-t) • H) * NormedSpace.exp (t • H) = 1 := by
    rw [neg_smul]
    exact exp_neg_mul_exp (t • H)
  have hmul : ∀ U V : 𝓐,
      heisenbergEvol H t U * heisenbergEvol H t V = heisenbergEvol H t (U * V) := by
    intro U V
    dsimp only [heisenbergEvol]
    calc
      NormedSpace.exp (t • H) * U * NormedSpace.exp ((-t) • H) *
          (NormedSpace.exp (t • H) * V * NormedSpace.exp ((-t) • H))
          = NormedSpace.exp (t • H) * U *
              (NormedSpace.exp ((-t) • H) * NormedSpace.exp (t • H)) * V *
              NormedSpace.exp ((-t) • H) := by simp only [mul_assoc]
      _ = NormedSpace.exp (t • H) * (U * V) * NormedSpace.exp ((-t) • H) := by
            rw [hcancel]
            simp only [mul_one, mul_assoc]
  dsimp only [comm]
  rw [hmul, hmul]
  simp only [heisenbergEvol, mul_sub, sub_mul]

private lemma heisenbergEvol_finset_sum {ι 𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (H : 𝓐) (t : ℝ) (s : Finset ι) (f : ι → 𝓐) :
    heisenbergEvol H t (∑ i ∈ s, f i) = ∑ i ∈ s, heisenbergEvol H t (f i) := by
  simp only [heisenbergEvol, Finset.mul_sum, Finset.sum_mul]

private lemma hasDerivAt_heisenbergEvol {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    [CompleteSpace 𝓐] (H A : 𝓐) (s : ℝ) :
    HasDerivAt (fun u : ℝ => heisenbergEvol H u A) (heisenbergEvol H s (comm H A)) s := by
  have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • H) * A)
      ((NormedSpace.exp (s • H) * H) * A) s :=
    (hasDerivAt_exp_smul_const H s).mul_const A
  have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • H))
      (-(H * NormedSpace.exp ((-s) • H))) s := by
    have h := hasDerivAt_exp_sub H 0 s
    have hfun : (fun u : ℝ => NormedSpace.exp ((0 - u) • H)) =
        (fun u : ℝ => NormedSpace.exp ((-u) • H)) := by
      ext u
      simp
    rw [hfun] at h
    simpa using h
  have hmul : HasDerivAt (fun u : ℝ => heisenbergEvol H u A)
      (NormedSpace.exp (s • H) * H * A * NormedSpace.exp ((-s) • H) +
        NormedSpace.exp (s • H) * A * -(H * NormedSpace.exp ((-s) • H))) s :=
    h1.mul h2
  convert hmul using 1
  simp only [heisenbergEvol, comm, mul_sub, sub_mul, mul_neg, mul_assoc]
  abel

/-- Closed-form Nachtergaele-Sims interaction-picture integral inequality on any finite interaction
graph under isometric Heisenberg sub-evolutions. -/
private lemma nachtergaele_sims_integral_bound
    {V E 𝓐 : Type*} [Fintype E] [DecidableEq V]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    (supp : E → Finset V) (h : E → 𝓐)
    (hiso : ∀ (S : Finset E) (s : ℝ) (Z : 𝓐), ‖heisenbergEvol (∑ e ∈ S, h e) s Z‖ ≤ ‖Z‖)
    (X : Finset V) (A B : 𝓐)
    (hA_supp : ∀ e : E, Disjoint (supp e) X → comm (h e) A = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖ ≤
      ‖comm A B‖ +
        2 * ‖A‖ * ∑ e ∈ boundaryEdges supp X,
          ∫ s in (0 : ℝ)..t, ‖comm (heisenbergEvol (∑ e' : E, h e') s (h e)) B‖ := by
  classical
  let Sout : Finset E := Finset.univ.filter fun e => Disjoint (supp e) X
  let Sbdry : Finset E := boundaryEdges supp X
  let H : 𝓐 := ∑ e : E, h e
  let Hout : 𝓐 := ∑ e ∈ Sout, h e
  let Hbdry : 𝓐 := ∑ e ∈ Sbdry, h e
  have hH_split : Hout + Hbdry = H := by
    dsimp [Hout, Hbdry, H, Sout, Sbdry, boundaryEdges]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => Disjoint (supp e) X) h
  have hcomm_out : comm Hout A = 0 := by
    rw [comm_finset_sum_left]
    exact Finset.sum_eq_zero fun e he => hA_supp e (Finset.mem_filter.mp he).2
  have hcomm_HA : comm H A = comm Hbdry A := by
    rw [← hH_split, comm_add_left, hcomm_out, zero_add]
  let Vfun : ℝ → 𝓐 := fun s => NormedSpace.exp (s • H) * NormedSpace.exp ((-s) • Hout)
  let Wfun : ℝ → 𝓐 := fun s => NormedSpace.exp (s • Hout) * NormedSpace.exp ((-s) • H)
  let g : ℝ → 𝓐 := fun s => comm (heisenbergEvol H s A) B
  let Q : ℝ → 𝓐 := fun s => Wfun s * g s * Vfun s
  have hV_deriv : ∀ s : ℝ, HasDerivAt Vfun (heisenbergEvol H s Hbdry * Vfun s) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const H s
    have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • Hout))
        (-(Hout * NormedSpace.exp ((-s) • Hout))) s := by
      have hsub := hasDerivAt_exp_sub Hout 0 s
      have hfun : (fun u : ℝ => NormedSpace.exp ((0 - u) • Hout)) =
          (fun u : ℝ => NormedSpace.exp ((-u) • Hout)) := by ext u; simp
      rw [hfun] at hsub
      simpa using hsub
    have hmul := h1.mul h2
    convert hmul using 1
    have hcancel : NormedSpace.exp ((-s) • H) * NormedSpace.exp (s • H) = 1 := by
      rw [neg_smul]
      exact exp_neg_mul_exp (s • H)
    dsimp [heisenbergEvol, Vfun]
    calc
      NormedSpace.exp (s • H) * Hbdry * NormedSpace.exp ((-s) • H) *
          (NormedSpace.exp (s • H) * NormedSpace.exp ((-s) • Hout))
          = NormedSpace.exp (s • H) * Hbdry *
              (NormedSpace.exp ((-s) • H) * NormedSpace.exp (s • H)) *
              NormedSpace.exp ((-s) • Hout) := by simp only [mul_assoc]
      _ = NormedSpace.exp (s • H) * Hbdry * NormedSpace.exp ((-s) • Hout) := by
            rw [hcancel, mul_one]
      _ = NormedSpace.exp (s • H) * (H - Hout) * NormedSpace.exp ((-s) • Hout) := by
            have : Hbdry = H - Hout := eq_sub_of_add_eq' hH_split
            rw [this]
      _ = NormedSpace.exp (s • H) * H * NormedSpace.exp ((-s) • Hout) +
            NormedSpace.exp (s • H) * -(Hout * NormedSpace.exp ((-s) • Hout)) := by
            simp only [mul_sub, sub_mul, mul_neg, mul_assoc]
            abel
  have hW_deriv : ∀ s : ℝ, HasDerivAt Wfun (-(Wfun s * heisenbergEvol H s Hbdry)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const Hout s
    have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • H))
        (-(H * NormedSpace.exp ((-s) • H))) s := by
      have hsub := hasDerivAt_exp_sub H 0 s
      have hfun : (fun u : ℝ => NormedSpace.exp ((0 - u) • H)) =
          (fun u : ℝ => NormedSpace.exp ((-u) • H)) := by ext u; simp
      rw [hfun] at hsub
      simpa using hsub
    have hmul := h1.mul h2
    convert hmul using 1
    have hcancel : NormedSpace.exp ((-s) • H) * NormedSpace.exp (s • H) = 1 := by
      rw [neg_smul]
      exact exp_neg_mul_exp (s • H)
    dsimp [heisenbergEvol, Wfun]
    calc
      -(NormedSpace.exp (s • Hout) * NormedSpace.exp ((-s) • H) *
          (NormedSpace.exp (s • H) * Hbdry * NormedSpace.exp ((-s) • H)))
          = -(NormedSpace.exp (s • Hout) *
              (NormedSpace.exp ((-s) • H) * NormedSpace.exp (s • H)) *
              Hbdry * NormedSpace.exp ((-s) • H)) := by simp only [mul_assoc]
      _ = -(NormedSpace.exp (s • Hout) * Hbdry * NormedSpace.exp ((-s) • H)) := by
            rw [hcancel, mul_one]
      _ = -(NormedSpace.exp (s • Hout) * (H - Hout) * NormedSpace.exp ((-s) • H)) := by
            have : Hbdry = H - Hout := eq_sub_of_add_eq' hH_split
            rw [this]
      _ = NormedSpace.exp (s • Hout) * Hout * NormedSpace.exp ((-s) • H) +
            NormedSpace.exp (s • Hout) * -(H * NormedSpace.exp ((-s) • H)) := by
            simp only [mul_sub, sub_mul, mul_neg, mul_assoc]
            abel
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (comm (heisenbergEvol H s Hbdry) (g s) -
        comm (heisenbergEvol H s A) (comm (heisenbergEvol H s Hbdry) B)) s := by
    intro s
    have hA' := hasDerivAt_heisenbergEvol H A s
    have hg' : HasDerivAt g (comm (heisenbergEvol H s (comm H A)) B) s :=
      (hA'.mul_const B).sub (hA'.const_mul B)
    convert hg' using 1
    rw [hcomm_HA, heisenbergEvol_comm, comm_jacobi]
  let Q' : ℝ → 𝓐 := fun s =>
    -(Wfun s * comm (heisenbergEvol H s A) (comm (heisenbergEvol H s Hbdry) B) * Vfun s)
  have hQ_deriv : ∀ s : ℝ, HasDerivAt Q (Q' s) s := by
    intro s
    have hmul := ((hW_deriv s).mul (hg_deriv s)).mul (hV_deriv s)
    convert hmul using 1
    dsimp [Q', comm]
    simp only [neg_mul, mul_sub, sub_mul, add_mul, mul_assoc]
    abel
  have hce := exp_continuous_real (𝓐 := 𝓐)
  have hQ'_cont : Continuous Q' := by
    dsimp [Q', Wfun, Vfun, heisenbergEvol, comm]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hQ_deriv s) (hQ'_cont.intervalIntegrable 0 t)
  have hQ0 : Q 0 = comm A B := by
    simp [Q, Wfun, Vfun, g, heisenbergEvol, NormedSpace.exp_zero]
  have hW_V_conj : ∀ (s : ℝ) (Z : 𝓐),
      Wfun s * Z * Vfun s = heisenbergEvol Hout s (heisenbergEvol H (-s) Z) := by
    intro s Z
    dsimp [Wfun, Vfun, heisenbergEvol]
    simp only [neg_neg, mul_assoc]
  have hV_W_recover : g t = heisenbergEvol H t (heisenbergEvol Hout (-t) (Q t)) := by
    have h1 : NormedSpace.exp ((-t) • Hout) * NormedSpace.exp (t • Hout) = 1 := by
      rw [neg_smul]
      exact exp_neg_mul_exp (t • Hout)
    have h2 : NormedSpace.exp (t • H) * NormedSpace.exp ((-t) • H) = 1 := by
      rw [neg_smul]
      exact exp_mul_exp_neg (t • H)
    have h3 : NormedSpace.exp (t • Hout) * NormedSpace.exp ((-t) • Hout) = 1 := by
      rw [neg_smul]
      exact exp_mul_exp_neg (t • Hout)
    have h4 : NormedSpace.exp ((-t) • H) * NormedSpace.exp (t • H) = 1 := by
      rw [neg_smul]
      exact exp_neg_mul_exp (t • H)
    dsimp [Q, Wfun, Vfun, heisenbergEvol]
    simp only [neg_neg]
    calc
      g t = 1 * (1 * g t * 1) * 1 := by simp
      _ = NormedSpace.exp (t • H) * (NormedSpace.exp ((-t) • Hout) *
            (NormedSpace.exp (t • Hout) * NormedSpace.exp ((-t) • H) * g t *
              (NormedSpace.exp (t • H) * NormedSpace.exp ((-t) • Hout))) *
            NormedSpace.exp (t • Hout)) * NormedSpace.exp ((-t) • H) := by
          have hL : NormedSpace.exp (t • H) *
              (NormedSpace.exp ((-t) • Hout) * NormedSpace.exp (t • Hout)) *
              NormedSpace.exp ((-t) • H) = 1 := by
            rw [h1, mul_one, h2]
          have hR : NormedSpace.exp ((-t) • Hout) * NormedSpace.exp (t • Hout) = 1 := h1
          have hR2 : NormedSpace.exp (t • H) * NormedSpace.exp ((-t) • H) = 1 := h2
          calc
            1 * (1 * g t * 1) * 1 = g t := by simp
            _ = (NormedSpace.exp (t • H) *
                  (NormedSpace.exp ((-t) • Hout) * NormedSpace.exp (t • Hout)) *
                  NormedSpace.exp ((-t) • H)) * g t *
                (NormedSpace.exp (t • H) *
                  (NormedSpace.exp ((-t) • Hout) * NormedSpace.exp (t • Hout)) *
                  NormedSpace.exp ((-t) • H)) := by
                  rw [hL, one_mul, mul_one]
            _ = _ := by simp only [mul_assoc]
  have hgt_le : ‖g t‖ ≤ ‖Q t‖ := by
    rw [hV_W_recover]
    calc
      ‖heisenbergEvol H t (heisenbergEvol Hout (-t) (Q t))‖
          ≤ ‖heisenbergEvol Hout (-t) (Q t)‖ := hiso Finset.univ t _
      _ ≤ ‖Q t‖ := hiso Sout (-t) _
  let rhs : ℝ → ℝ := fun s =>
    2 * ‖A‖ * ∑ e ∈ Sbdry, ‖comm (heisenbergEvol H s (h e)) B‖
  have hQ'_bound : ∀ s : ℝ, ‖Q' s‖ ≤ rhs s := by
    intro s
    have hA_iso : ‖heisenbergEvol H s A‖ ≤ ‖A‖ := hiso Finset.univ s A
    calc
      ‖Q' s‖ = ‖Wfun s * comm (heisenbergEvol H s A) (comm (heisenbergEvol H s Hbdry) B) *
            Vfun s‖ := by rw [norm_neg]
      _ = ‖heisenbergEvol Hout s (heisenbergEvol H (-s)
            (comm (heisenbergEvol H s A) (comm (heisenbergEvol H s Hbdry) B)))‖ := by
            rw [hW_V_conj]
      _ ≤ ‖heisenbergEvol H (-s)
            (comm (heisenbergEvol H s A) (comm (heisenbergEvol H s Hbdry) B))‖ :=
            hiso Sout s _
      _ ≤ ‖comm (heisenbergEvol H s A) (comm (heisenbergEvol H s Hbdry) B)‖ :=
            hiso Finset.univ (-s) _
      _ ≤ 2 * ‖heisenbergEvol H s A‖ * ‖comm (heisenbergEvol H s Hbdry) B‖ := norm_comm_le _ _
      _ ≤ 2 * ‖A‖ * ‖comm (heisenbergEvol H s Hbdry) B‖ := by gcongr
      _ = 2 * ‖A‖ * ‖∑ e ∈ Sbdry, comm (heisenbergEvol H s (h e)) B‖ := by
            dsimp [Hbdry]
            rw [heisenbergEvol_finset_sum, comm_finset_sum_left]
      _ ≤ 2 * ‖A‖ * ∑ e ∈ Sbdry, ‖comm (heisenbergEvol H s (h e)) B‖ := by
            gcongr
            exact norm_sum_le _ _
  have hterm_cont : ∀ e : E, Continuous fun s : ℝ => ‖comm (heisenbergEvol H s (h e)) B‖ := by
    intro e
    dsimp [heisenbergEvol, comm]
    fun_prop
  have hrhs_int : IntervalIntegrable rhs MeasureTheory.volume 0 t := by
    have hcont : Continuous rhs := by
      dsimp [rhs]
      exact continuous_const.mul (continuous_finsetSum Sbdry fun e _ => hterm_cont e)
    exact hcont.intervalIntegrable 0 t
  have hQt_le : ‖Q t‖ ≤ ‖Q 0‖ + ∫ s in (0 : ℝ)..t, rhs s := by
    have htri : ‖Q t‖ ≤ ‖Q 0‖ + ‖Q t - Q 0‖ := by
      calc
        ‖Q t‖ = ‖Q 0 + (Q t - Q 0)‖ := by abel_nf
        _ ≤ ‖Q 0‖ + ‖Q t - Q 0‖ := norm_add_le _ _
    have hint : ‖Q t - Q 0‖ ≤ ∫ s in (0 : ℝ)..t, rhs s := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_of_norm_le ht
        (Filter.Eventually.of_forall fun s _ => hQ'_bound s) hrhs_int
    linarith
  have hrhs_eq : ∫ s in (0 : ℝ)..t, rhs s =
      2 * ‖A‖ * ∑ e ∈ Sbdry, ∫ s in (0 : ℝ)..t, ‖comm (heisenbergEvol H s (h e)) B‖ := by
    dsimp [rhs]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_finsetSum fun e _ => (hterm_cont e).intervalIntegrable 0 t
  calc
    ‖comm (heisenbergEvol H t A) B‖ = ‖g t‖ := rfl
    _ ≤ ‖Q t‖ := hgt_le
    _ ≤ ‖Q 0‖ + ∫ s in (0 : ℝ)..t, rhs s := hQt_le
    _ = ‖comm A B‖ +
          2 * ‖A‖ * ∑ e ∈ Sbdry, ∫ s in (0 : ℝ)..t, ‖comm (heisenbergEvol H s (h e)) B‖ := by
          rw [hQ0, hrhs_eq]

/-- Truncated edge-chain distance from interaction `e` to target region `Y`, capped at `m`. -/
private noncomputable def distWeight {V E : Type*} (supp : E → Finset V) (Y : Finset V)
    (m : ℕ) (e : E) : ℕ :=
  open Classical in
  if h : ∃ k ≤ m, ∃ e₂ : E, ¬ Disjoint (supp e₂) Y ∧ EdgeChain supp k e e₂
  then Nat.find h
  else m

private lemma distWeight_le {V E : Type*} (supp : E → Finset V) (Y : Finset V)
    (m : ℕ) (e : E) : distWeight supp Y m e ≤ m := by
  classical
  dsimp [distWeight]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

private lemma distWeight_eq_zero_of_not_disjoint {V E : Type*} (supp : E → Finset V)
    (Y : Finset V) (m : ℕ) (e : E) (hY : ¬ Disjoint (supp e) Y) :
    distWeight supp Y m e = 0 := by
  classical
  have hex : ∃ k ≤ m, ∃ e₂ : E, ¬ Disjoint (supp e₂) Y ∧ EdgeChain supp k e e₂ :=
    ⟨0, Nat.zero_le m, e, hY, rfl⟩
  dsimp [distWeight]
  rw [dite_eq_left hex]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex ⟨Nat.zero_le m, e, hY, rfl⟩)

private lemma distWeight_step_le {V E : Type*} (supp : E → Finset V) (Y : Finset V)
    (m : ℕ) {e e' : E} (hov : ¬ Disjoint (supp e) (supp e')) :
    distWeight supp Y m e ≤ distWeight supp Y m e' + 1 := by
  classical
  dsimp [distWeight]
  split_ifs with h h' h'
  · let k' := Nat.find h'
    obtain ⟨hk'_le, e₂, he₂Y, hchain⟩ := Nat.find_spec h'
    by_cases hsucc : k' + 1 ≤ m
    · exact Nat.find_min' h ⟨hsucc, e₂, he₂Y, ⟨e', hov, hchain⟩⟩
    · have hk'_eq : k' = m := by omega
      calc
        Nat.find h ≤ m := (Nat.find_spec h).1
        _ ≤ m + 1 := Nat.le_succ m
        _ = k' + 1 := by rw [hk'_eq]
  · exact le_trans (Nat.find_spec h).1 (Nat.le_succ m)
  · obtain ⟨hk'_le, e₂, he₂Y, hchain⟩ := Nat.find_spec h'
    by_cases hsucc : Nat.find h' + 1 ≤ m
    · exact False.elim (h ⟨Nat.find h' + 1, hsucc, e₂, he₂Y, ⟨e', hov, hchain⟩⟩)
    · omega
  · exact Nat.le_succ m

private lemma distWeight_eq_of_separated {V E : Type*} (supp : E → Finset V)
    (X Y : Finset V) (m : ℕ) (hsep : SeparatedBy supp X Y (m + 1))
    {e : E} (heX : ¬ Disjoint (supp e) X) :
    distWeight supp Y m e = m := by
  classical
  dsimp [distWeight]
  split_ifs with h
  · obtain ⟨hk_le, e₂, he₂Y, hchain⟩ := Nat.find_spec h
    by_contra hne
    have hlt : Nat.find h < m := lt_of_le_of_ne hk_le hne
    exact hsep.2 (Nat.find h) (by omega) e e₂ heX he₂Y hchain
  · rfl

private lemma continuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : ℝ => s.sup' hs (fun i => f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf a (Finset.mem_singleton_self a)
      · have hfun : (fun x : ℝ => (insert a t).sup' hs (fun i => f i x)) =
            fun x : ℝ => max (f a x) (t.sup' ht (fun i => f i x)) := by
          ext x
          exact Finset.sup'_insert ht (fun i => f i x)
        rw [hfun]
        exact (hf a (Finset.mem_insert_self a t)).max
          (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma boundaryEdges_card_le_mul_degree {V E : Type*} [Fintype E] [DecidableEq V]
    (supp : E → Finset V) (X : Finset V) (Δ : ℕ)
    (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ) :
    (boundaryEdges supp X).card ≤ X.card * Δ := by
  classical
  have hsub : boundaryEdges supp X ⊆
      X.biUnion fun v => Finset.univ.filter fun e : E => v ∈ supp e := by
    intro e he
    rw [boundaryEdges, Finset.mem_filter] at he
    rw [Finset.not_disjoint_iff] at he
    obtain ⟨v, hve, hvX⟩ := he.2
    exact Finset.mem_biUnion.mpr ⟨v, hvX, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hve⟩⟩
  have hv_card : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ supp e).card ≤ Δ := by
    intro v
    by_cases hne : (Finset.univ.filter fun e : E => v ∈ supp e).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      have hv0 : v ∈ supp e₀ := (Finset.mem_filter.mp he₀).2
      have hsub_ov : (Finset.univ.filter fun e : E => v ∈ supp e) ⊆ overlapNeighbors supp e₀ := by
        intro e he
        rw [overlapNeighbors, Finset.mem_filter]
        refine ⟨Finset.mem_univ e, ?_⟩
        rw [Finset.not_disjoint_iff]
        exact ⟨v, (Finset.mem_filter.mp he).2, hv0⟩
      exact le_trans (Finset.card_le_card hsub_ov) (hdeg e₀)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le Δ
  calc
    (boundaryEdges supp X).card
        ≤ (X.biUnion fun v => Finset.univ.filter fun e : E => v ∈ supp e).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ v ∈ X, (Finset.univ.filter fun e : E => v ∈ supp e).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ X, Δ := Finset.sum_le_sum fun v _ => hv_card v
    _ = X.card * Δ := by simp

/-- Core non-negative-time Lieb-Robinson exponential light-cone bound via exponential-weighted
Grönwall iteration. -/
private lemma graph_lieb_robinson_nonneg
    {V E 𝓐 : Type*} [Fintype E] [DecidableEq V]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    (supp : E → Finset V) (h : E → 𝓐)
    (J : ℝ) (hJ : 0 ≤ J) (hnorm : ∀ e : E, ‖h e‖ ≤ J)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) → comm (h e₁) (h e₂) = 0)
    (hiso : ∀ (S : Finset E) (s : ℝ) (Z : 𝓐), ‖heisenbergEvol (∑ e ∈ S, h e) s Z‖ ≤ ‖Z‖)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ)
    (X Y : Finset V) (d : ℕ) (hd : 1 ≤ d) (hsep : SeparatedBy supp X Y d)
    (A B : 𝓐)
    (hA_supp : ∀ e : E, Disjoint (supp e) X → comm (h e) A = 0)
    (hB_supp : ∀ e : E, Disjoint (supp e) Y → comm (h e) B = 0)
    (hAB_comm : Disjoint X Y → comm A B = 0)
    (μ : ℝ) (hμ : 0 < μ) (t : ℝ) (ht : 0 ≤ t) :
    ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((boundaryEdges supp X).card / (Δ : ℝ)) *
        (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * t) - 1) * Real.exp (-μ * (d : ℝ)) := by
  classical
  have hcommAB : comm A B = 0 := hAB_comm hsep.1
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hΔ)
  by_cases hE_empty : IsEmpty E
  · have hH0 : (∑ e : E, h e) = 0 := by simp
    rw [hH0, heisenbergEvol_zero_gen, hcommAB, norm_zero]
    have hexp_ge : (0 : ℝ) ≤ Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * t) - 1 := by
      have harg : 0 ≤ 2 * J * (Δ : ℝ) * Real.exp μ * t := by positivity
      linarith [Real.one_le_exp harg]
    positivity
  · have : Nonempty E := not_isEmpty_iff.mp hE_empty
    rcases eq_or_lt_of_le hJ with rfl | hJ_pos
    · have hh0 : ∀ e : E, h e = 0 := fun e => norm_le_zero_iff.mp (hnorm e)
      have hH0 : (∑ e : E, h e) = 0 := Finset.sum_eq_zero fun e _ => hh0 e
      rw [hH0, heisenbergEvol_zero_gen, hcommAB, norm_zero]
      simp
    · let m : ℕ := d - 1
      have hmd : m + 1 = d := Nat.sub_add_cancel hd
      have hsep' : SeparatedBy supp X Y (m + 1) := by rwa [hmd]
      let H : 𝓐 := ∑ e : E, h e
      let w : E → ℕ := distWeight supp Y m
      let c : E → ℝ → ℝ := fun e s => ‖comm (heisenbergEvol H s (h e)) B‖
      let M : ℝ → ℝ := fun s =>
        Finset.univ.sup' Finset.univ_nonempty fun e : E => Real.exp (μ * (w e : ℝ)) * c e s
      let I : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, M s
      have hce := exp_continuous_real (𝓐 := 𝓐)
      have hc_cont : ∀ e : E, Continuous (c e) := by
        intro e
        dsimp [c, heisenbergEvol, comm]
        fun_prop
      have hM_cont : Continuous M :=
        continuous_finset_sup' Finset.univ Finset.univ_nonempty
          (fun e s => Real.exp (μ * (w e : ℝ)) * c e s)
          (fun e _ => continuous_const.mul (hc_cont e))
      have hM_nonneg : ∀ s : ℝ, 0 ≤ M s := by
        intro s
        obtain ⟨e₀⟩ := ‹Nonempty E›
        have hle := Finset.le_sup' (f := fun e : E => Real.exp (μ * (w e : ℝ)) * c e s)
          (Finset.mem_univ e₀)
        have h0 : 0 ≤ Real.exp (μ * (w e₀ : ℝ)) * c e₀ s := by
          dsimp [c]
          positivity
        exact le_trans h0 hle
      have hI_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ I r := fun r hr =>
        intervalIntegral.integral_nonneg hr fun s _ => hM_nonneg s
      have hI_deriv : ∀ r : ℝ, HasDerivAt I (M r) r := fun r =>
        intervalIntegral.integral_hasDerivAt_right (hM_cont.intervalIntegrable 0 r)
          (hM_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 r)) hM_cont.continuousAt
      let K : ℝ := 2 * J * (Δ : ℝ) * Real.exp μ
      let δ : ℝ := 2 * J * ‖B‖
      have hK_pos : 0 < K := by dsimp [K]; positivity
      have hM_gron : ∀ r : ℝ, 0 ≤ r → M r ≤ K * I r + δ := by
        intro r hr
        refine Finset.sup'_le Finset.univ_nonempty _ fun e _ => ?_
        have hns := nachtergaele_sims_integral_bound supp h hiso (supp e) (h e) B
          (fun e' hd' => hloc e' e hd') r hr
        have h0_le : Real.exp (μ * (w e : ℝ)) * ‖comm (h e) B‖ ≤ δ := by
          by_cases hY : Disjoint (supp e) Y
          · rw [hB_supp e hY, norm_zero, mul_zero]
            dsimp [δ]
            positivity
          · have hw0 : w e = 0 := distWeight_eq_zero_of_not_disjoint supp Y m e hY
            rw [hw0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
            calc
              ‖comm (h e) B‖ ≤ 2 * ‖h e‖ * ‖B‖ := norm_comm_le _ _
              _ ≤ 2 * J * ‖B‖ := by gcongr; exact hnorm e
        have hsum_le :
            Real.exp (μ * (w e : ℝ)) *
              (2 * ‖h e‖ * ∑ e' ∈ boundaryEdges supp (supp e), ∫ s in (0 : ℝ)..r, c e' s) ≤
            K * I r := by
          have hterm : ∀ e' ∈ boundaryEdges supp (supp e),
              Real.exp (μ * (w e : ℝ)) * ∫ s in (0 : ℝ)..r, c e' s ≤ Real.exp μ * I r := by
            intro e' he'
            have hov : ¬ Disjoint (supp e) (supp e') := by
              have h1 := (Finset.mem_filter.mp he').2
              exact fun hd' => h1 hd'.symm
            have hw_step : (w e : ℝ) ≤ (w e' : ℝ) + 1 := by
              exact_mod_cast distWeight_step_le supp Y m hov
            have hexp_step : Real.exp (μ * (w e : ℝ)) ≤
                Real.exp μ * Real.exp (μ * (w e' : ℝ)) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              nlinarith
            have hmono : ∫ s in (0 : ℝ)..r, Real.exp (μ * (w e' : ℝ)) * c e' s ≤ I r := by
              refine intervalIntegral.integral_mono_on hr
                ((continuous_const.mul (hc_cont e')).intervalIntegrable 0 r)
                (hM_cont.intervalIntegrable 0 r) fun s _ => ?_
              exact Finset.le_sup' (f := fun e'' : E => Real.exp (μ * (w e'' : ℝ)) * c e'' s)
                (Finset.mem_univ e')
            have hc_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..r, c e' s :=
              intervalIntegral.integral_nonneg hr fun s _ => norm_nonneg _
            calc
              Real.exp (μ * (w e : ℝ)) * ∫ s in (0 : ℝ)..r, c e' s
                  ≤ (Real.exp μ * Real.exp (μ * (w e' : ℝ))) * ∫ s in (0 : ℝ)..r, c e' s :=
                    mul_le_mul_of_nonneg_right hexp_step hc_int_nonneg
              _ = Real.exp μ * ∫ s in (0 : ℝ)..r, Real.exp (μ * (w e' : ℝ)) * c e' s := by
                    rw [mul_assoc, ← intervalIntegral.integral_const_mul]
              _ ≤ Real.exp μ * I r := mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _)
          have hcard_le : ((boundaryEdges supp (supp e)).card : ℝ) ≤ (Δ : ℝ) := by
            exact_mod_cast hdeg e
          have hI_nn : 0 ≤ I r := hI_nonneg r hr
          calc
            Real.exp (μ * (w e : ℝ)) *
                (2 * ‖h e‖ * ∑ e' ∈ boundaryEdges supp (supp e), ∫ s in (0 : ℝ)..r, c e' s)
                = 2 * ‖h e‖ * ∑ e' ∈ boundaryEdges supp (supp e),
                    (Real.exp (μ * (w e : ℝ)) * ∫ s in (0 : ℝ)..r, c e' s) := by
                  rw [← mul_assoc, mul_comm (Real.exp (μ * (w e : ℝ))) (2 * ‖h e‖),
                    mul_assoc, Finset.mul_sum]
            _ ≤ 2 * J * ∑ _e' ∈ boundaryEdges supp (supp e), (Real.exp μ * I r) := by
                  have hsum_step :
                      ∑ e' ∈ boundaryEdges supp (supp e),
                        (Real.exp (μ * (w e : ℝ)) * ∫ s in (0 : ℝ)..r, c e' s) ≤
                      ∑ _e' ∈ boundaryEdges supp (supp e), (Real.exp μ * I r) :=
                    Finset.sum_le_sum hterm
                  have hsum_nn : 0 ≤ ∑ e' ∈ boundaryEdges supp (supp e),
                      (Real.exp (μ * (w e : ℝ)) * ∫ s in (0 : ℝ)..r, c e' s) :=
                    Finset.sum_nonneg fun e' _ =>
                      mul_nonneg (Real.exp_nonneg _)
                        (intervalIntegral.integral_nonneg hr fun s _ => norm_nonneg _)
                  calc
                    2 * ‖h e‖ * ∑ e' ∈ boundaryEdges supp (supp e),
                        (Real.exp (μ * (w e : ℝ)) * ∫ s in (0 : ℝ)..r, c e' s)
                        ≤ 2 * J * ∑ e' ∈ boundaryEdges supp (supp e),
                            (Real.exp (μ * (w e : ℝ)) * ∫ s in (0 : ℝ)..r, c e' s) := by
                          gcongr
                          exact hnorm e
                    _ ≤ 2 * J * ∑ _e' ∈ boundaryEdges supp (supp e), (Real.exp μ * I r) :=
                          mul_le_mul_of_nonneg_left hsum_step (by positivity)
            _ = 2 * J * ((boundaryEdges supp (supp e)).card : ℝ) * (Real.exp μ * I r) := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
            _ ≤ 2 * J * (Δ : ℝ) * (Real.exp μ * I r) := by
                  have hpre : 0 ≤ Real.exp μ * I r := mul_nonneg (Real.exp_nonneg _) hI_nn
                  have h1 := mul_le_mul_of_nonneg_left hcard_le (by positivity : (0 : ℝ) ≤ 2 * J)
                  exact mul_le_mul_of_nonneg_right h1 hpre
            _ = K * I r := by dsimp [K]; ring
        calc
          Real.exp (μ * (w e : ℝ)) * c e r
              ≤ Real.exp (μ * (w e : ℝ)) *
                  (‖comm (h e) B‖ +
                    2 * ‖h e‖ * ∑ e' ∈ boundaryEdges supp (supp e), ∫ s in (0 : ℝ)..r, c e' s) :=
                mul_le_mul_of_nonneg_left hns (Real.exp_nonneg _)
          _ = Real.exp (μ * (w e : ℝ)) * ‖comm (h e) B‖ +
                Real.exp (μ * (w e : ℝ)) *
                  (2 * ‖h e‖ * ∑ e' ∈ boundaryEdges supp (supp e), ∫ s in (0 : ℝ)..r, c e' s) := by
                ring
          _ ≤ δ + K * I r := add_le_add h0_le hsum_le
          _ = K * I r + δ := add_comm _ _
      -- Apply Mathlib's Grönwall inequality (`Analysis.ODE.Gronwall`) to `I` on `[0, t]`.
      have hI_gron : I t ≤ gronwallBound 0 K δ t := by
        have hI_norm := norm_le_gronwallBound_of_norm_deriv_right_le
          (f := I) (f' := M) (δ := 0) (K := K) (ε := δ) (a := 0) (b := t)
          (fun r _ => (hI_deriv r).continuousAt.continuousWithinAt)
          (fun r _ => (hI_deriv r).hasDerivWithinAt)
          (by simp [I])
          (fun r hr => by
            rw [Real.norm_of_nonneg (hM_nonneg r), Real.norm_of_nonneg (hI_nonneg r hr.1)]
            exact hM_gron r hr.1)
          t (right_mem_Icc.mpr ht)
        rw [Real.norm_of_nonneg (hI_nonneg t ht), sub_zero] at hI_norm
        exact hI_norm
      have hgron_eval : gronwallBound 0 K δ t =
          (‖B‖ / ((Δ : ℝ) * Real.exp μ)) * (Real.exp (K * t) - 1) := by
        rw [gronwallBound_of_K_ne_0 (ne_of_gt hK_pos)]
        dsimp [K, δ]
        have hJne : J ≠ 0 := ne_of_gt hJ_pos
        have hΔne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔ_pos
        have hEne : Real.exp μ ≠ 0 := Real.exp_ne_zero μ
        field_simp [hJne, hΔne, hEne]
        ring
      have hI_le : I t ≤ (‖B‖ / ((Δ : ℝ) * Real.exp μ)) * (Real.exp (K * t) - 1) := by
        rwa [hgron_eval] at hI_gron
      -- Insert `I t` into the Nachtergaele-Sims integral bound for `A`.
      have hnsA := nachtergaele_sims_integral_bound supp h hiso X A B hA_supp t ht
      rw [hcommAB, norm_zero, zero_add] at hnsA
      have hsumA : ∑ e ∈ boundaryEdges supp X, ∫ s in (0 : ℝ)..t, c e s ≤
          ((boundaryEdges supp X).card : ℝ) * (Real.exp (-μ * (m : ℝ)) * I t) := by
        have htermA : ∀ e ∈ boundaryEdges supp X,
            ∫ s in (0 : ℝ)..t, c e s ≤ Real.exp (-μ * (m : ℝ)) * I t := by
          intro e he
          have heX : ¬ Disjoint (supp e) X := (Finset.mem_filter.mp he).2
          have hwm : w e = m := distWeight_eq_of_separated supp X Y m hsep' heX
          have hmono : ∫ s in (0 : ℝ)..t, Real.exp (μ * (m : ℝ)) * c e s ≤ I t := by
            refine intervalIntegral.integral_mono_on ht
              ((continuous_const.mul (hc_cont e)).intervalIntegrable 0 t)
              (hM_cont.intervalIntegrable 0 t) fun s _ => ?_
            rw [← hwm]
            exact Finset.le_sup' (f := fun e' : E => Real.exp (μ * (w e' : ℝ)) * c e' s)
              (Finset.mem_univ e)
          rw [intervalIntegral.integral_const_mul] at hmono
          have hinv : Real.exp (-μ * (m : ℝ)) * Real.exp (μ * (m : ℝ)) = 1 := by
            rw [← Real.exp_add]
            have : -μ * (m : ℝ) + μ * (m : ℝ) = 0 := by ring
            rw [this, Real.exp_zero]
          calc
            ∫ s in (0 : ℝ)..t, c e s
                = Real.exp (-μ * (m : ℝ)) * (Real.exp (μ * (m : ℝ)) * ∫ s in (0 : ℝ)..t, c e s) := by
                  rw [← mul_assoc, hinv, one_mul]
            _ ≤ Real.exp (-μ * (m : ℝ)) * I t :=
                  mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _)
        calc
          ∑ e ∈ boundaryEdges supp X, ∫ s in (0 : ℝ)..t, c e s
              ≤ ∑ _e ∈ boundaryEdges supp X, (Real.exp (-μ * (m : ℝ)) * I t) :=
                Finset.sum_le_sum htermA
          _ = ((boundaryEdges supp X).card : ℝ) * (Real.exp (-μ * (m : ℝ)) * I t) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      have hexp_d : Real.exp (-μ * (m : ℝ)) / Real.exp μ = Real.exp (-μ * (d : ℝ)) := by
        rw [← Real.exp_sub]
        congr 1
        have hmd_cast : (m : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hmd
        rw [← hmd_cast]
        ring
      calc
        ‖comm (heisenbergEvol H t A) B‖
            ≤ 2 * ‖A‖ * ∑ e ∈ boundaryEdges supp X, ∫ s in (0 : ℝ)..t, c e s := hnsA
        _ ≤ 2 * ‖A‖ * (((boundaryEdges supp X).card : ℝ) * (Real.exp (-μ * (m : ℝ)) * I t)) :=
              mul_le_mul_of_nonneg_left hsumA (by positivity)
        _ ≤ 2 * ‖A‖ * (((boundaryEdges supp X).card : ℝ) *
              (Real.exp (-μ * (m : ℝ)) *
                ((‖B‖ / ((Δ : ℝ) * Real.exp μ)) * (Real.exp (K * t) - 1)))) := by
              gcongr
        _ = 2 * ‖A‖ * ‖B‖ * ((boundaryEdges supp X).card / (Δ : ℝ)) *
              (Real.exp (K * t) - 1) * (Real.exp (-μ * (m : ℝ)) / Real.exp μ) := by
              ring
        _ = 2 * ‖A‖ * ‖B‖ * ((boundaryEdges supp X).card / (Δ : ℝ)) *
              (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * t) - 1) * Real.exp (-μ * (d : ℝ)) := by
              rw [hexp_d]

end LiebRobinsonHelpers

/--
**Theorem 3 (`thm_graph_lieb_robinson_exponential_light_cone`).**
On ANY finite interaction graph `(V, E, supp)` of maximum interaction-overlap degree `Δ ≥ 1` with
local interaction generators `h : E → 𝓐` (`‖h e‖ ≤ J`, pairwise commuting on disjoint supports,
generating isometric Heisenberg sub-evolutions `heisenbergEvol`) over ANY complete normed unital
`ℝ`-algebra `𝓐`:
For any two regions `X, Y ⊆ V` separated by edge-chain distance `d ≥ 1` (`SeparatedBy supp X Y d`),
any operators `A, B : 𝓐` supported on `X` and `Y` respectively, any decay rate `μ > 0`, and ANY
real time `t : ℝ`:
1. Sharp boundary-area exponential light-cone commutator bound:
   `‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ (|∂X| / Δ) (exp(2 J Δ e^μ |t|) - 1) exp(-μ d)`.
2. Vertex-cardinality Lieb-Robinson bound:
   `‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ |X| (exp(2 J Δ e^μ |t|) - 1) exp(-μ d)`.
3. Exponentially suppressed outside-the-light-cone commutator bound with Lieb-Robinson velocity
   `v_LR = 2 J Δ e^μ / μ`: whenever `2 J Δ e^μ |t| ≤ (μ / 2) d`,
   `‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ |X| exp(-(μ / 2) d)`.
-/
theorem thm_graph_lieb_robinson_exponential_light_cone
    {V E 𝓐 : Type*} [Fintype E] [DecidableEq V]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    (supp : E → Finset V) (h : E → 𝓐)
    (J : ℝ) (hJ : 0 ≤ J) (hnorm : ∀ e : E, ‖h e‖ ≤ J)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) → comm (h e₁) (h e₂) = 0)
    (hiso : ∀ (S : Finset E) (s : ℝ) (Z : 𝓐), ‖heisenbergEvol (∑ e ∈ S, h e) s Z‖ ≤ ‖Z‖)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ)
    (X Y : Finset V) (d : ℕ) (hd : 1 ≤ d) (hsep : SeparatedBy supp X Y d)
    (A B : 𝓐)
    (hA_supp : ∀ e : E, Disjoint (supp e) X → comm (h e) A = 0)
    (hB_supp : ∀ e : E, Disjoint (supp e) Y → comm (h e) B = 0)
    (hAB_comm : Disjoint X Y → comm A B = 0)
    (μ : ℝ) (hμ : 0 < μ) (t : ℝ) :
    ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((boundaryEdges supp X).card / (Δ : ℝ)) *
        (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) - 1) * Real.exp (-μ * (d : ℝ)) ∧
    ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * (X.card : ℝ) *
        (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) - 1) * Real.exp (-μ * (d : ℝ)) ∧
    (2 * J * (Δ : ℝ) * Real.exp μ * |t| ≤ (μ / 2) * (d : ℝ) →
      ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖ ≤
        2 * ‖A‖ * ‖B‖ * (X.card : ℝ) * Real.exp (-(μ / 2) * (d : ℝ))) := by
  have h1 : ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((boundaryEdges supp X).card / (Δ : ℝ)) *
        (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) - 1) * Real.exp (-μ * (d : ℝ)) := by
    rcases le_total 0 t with ht | ht
    · simpa [abs_of_nonneg ht] using
        graph_lieb_robinson_nonneg supp h J hJ hnorm hloc hiso Δ hΔ hdeg X Y d hd hsep
          A B hA_supp hB_supp hAB_comm μ hμ t ht
    · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
      have hneg_norm : ∀ e : E, ‖-h e‖ ≤ J := fun e => by rw [norm_neg]; exact hnorm e
      have hneg_loc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) → comm (-h e₁) (-h e₂) = 0 :=
        fun e₁ e₂ hd' => by rw [comm_neg_neg]; exact hloc e₁ e₂ hd'
      have hneg_iso : ∀ (S : Finset E) (s : ℝ) (Z : 𝓐),
          ‖heisenbergEvol (∑ e ∈ S, -h e) s Z‖ ≤ ‖Z‖ := by
        intro S s Z
        have hrew : heisenbergEvol (∑ e ∈ S, -h e) s Z = heisenbergEvol (∑ e ∈ S, h e) (-s) Z := by
          simp only [heisenbergEvol, Finset.sum_neg_distrib, smul_neg, neg_smul, neg_neg]
        rw [hrew]
        exact hiso S (-s) Z
      have hneg_A : ∀ e : E, Disjoint (supp e) X → comm (-h e) A = 0 := fun e hd' => by
        rw [comm_neg_left, hA_supp e hd', neg_zero]
      have hneg_B : ∀ e : E, Disjoint (supp e) Y → comm (-h e) B = 0 := fun e hd' => by
        rw [comm_neg_left, hB_supp e hd', neg_zero]
      have hres := graph_lieb_robinson_nonneg supp (fun e => -h e) J hJ hneg_norm hneg_loc
        hneg_iso Δ hΔ hdeg X Y d hd hsep A B hneg_A hneg_B hAB_comm μ hμ (-t) hnt
      have hrew_tot : heisenbergEvol (∑ e : E, -h e) (-t) A =
          heisenbergEvol (∑ e : E, h e) t A := by
        simp only [heisenbergEvol, Finset.sum_neg_distrib, smul_neg, neg_smul, neg_neg]
      rw [hrew_tot] at hres
      simpa [abs_of_nonpos ht] using hres
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hΔ)
  have hcard_ratio : ((boundaryEdges supp X).card : ℝ) / (Δ : ℝ) ≤ (X.card : ℝ) := by
    rw [div_le_iff₀ hΔ_pos]
    exact_mod_cast boundaryEdges_card_le_mul_degree supp X Δ hdeg
  have hexp_ge : (0 : ℝ) ≤ Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) - 1 := by
    have harg : 0 ≤ 2 * J * (Δ : ℝ) * Real.exp μ * |t| := by positivity
    linarith [Real.one_le_exp harg]
  have h2 : ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * (X.card : ℝ) *
        (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) - 1) * Real.exp (-μ * (d : ℝ)) := by
    calc
      ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖
          ≤ 2 * ‖A‖ * ‖B‖ * ((boundaryEdges supp X).card / (Δ : ℝ)) *
              (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) - 1) * Real.exp (-μ * (d : ℝ)) := h1
      _ ≤ 2 * ‖A‖ * ‖B‖ * (X.card : ℝ) *
            (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) - 1) * Real.exp (-μ * (d : ℝ)) := by
          gcongr
  have h3 : 2 * J * (Δ : ℝ) * Real.exp μ * |t| ≤ (μ / 2) * (d : ℝ) →
      ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖ ≤
        2 * ‖A‖ * ‖B‖ * (X.card : ℝ) * Real.exp (-(μ / 2) * (d : ℝ)) := by
    intro hcone
    have hsub1 : Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) - 1 ≤
        Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) := by linarith
    calc
      ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖
          ≤ 2 * ‖A‖ * ‖B‖ * (X.card : ℝ) *
              (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) - 1) * Real.exp (-μ * (d : ℝ)) := h2
      _ ≤ 2 * ‖A‖ * ‖B‖ * (X.card : ℝ) *
            Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t|) * Real.exp (-μ * (d : ℝ)) := by
          gcongr
      _ = 2 * ‖A‖ * ‖B‖ * (X.card : ℝ) *
            Real.exp (2 * J * (Δ : ℝ) * Real.exp μ * |t| + -μ * (d : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ 2 * ‖A‖ * ‖B‖ * (X.card : ℝ) * Real.exp (-(μ / 2) * (d : ℝ)) := by
          have hexp : 2 * J * (Δ : ℝ) * Real.exp μ * |t| + -μ * (d : ℝ) ≤ -(μ / 2) * (d : ℝ) := by
            linarith
          have hpre : 0 ≤ 2 * ‖A‖ * ‖B‖ * (X.card : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hpre
  exact ⟨h1, h2, h3⟩

/--
**Corollary 3a (`thm_coxeter3434_lieb_robinson_light_cone`).**
Specialization of `thm_graph_lieb_robinson_exponential_light_cone` to finite balls of the
4D `{3, 4, 3, 4}` hyperbolic 24-cell honeycomb with coordination degree `Δ = 24`, yielding
Lieb-Robinson velocity `48 J e^μ / μ` and exponential causal light-cone suppression `e^{-μ d}`.
-/
theorem thm_coxeter3434_lieb_robinson_light_cone
    {V E 𝓐 : Type*} [Fintype E] [DecidableEq V]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    (supp : E → Finset V) (h : E → 𝓐)
    (J : ℝ) (hJ : 0 ≤ J) (hnorm : ∀ e : E, ‖h e‖ ≤ J)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) → comm (h e₁) (h e₂) = 0)
    (hiso : ∀ (S : Finset E) (s : ℝ) (Z : 𝓐), ‖heisenbergEvol (∑ e ∈ S, h e) s Z‖ ≤ ‖Z‖)
    (hdeg24 : ∀ e : E, (overlapNeighbors supp e).card ≤ 24)
    (X Y : Finset V) (d : ℕ) (hd : 1 ≤ d) (hsep : SeparatedBy supp X Y d)
    (A B : 𝓐)
    (hA_supp : ∀ e : E, Disjoint (supp e) X → comm (h e) A = 0)
    (hB_supp : ∀ e : E, Disjoint (supp e) Y → comm (h e) B = 0)
    (hAB_comm : Disjoint X Y → comm A B = 0)
    (μ : ℝ) (hμ : 0 < μ) (t : ℝ) :
    ‖comm (heisenbergEvol (∑ e : E, h e) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * (X.card : ℝ) *
        (Real.exp (48 * J * Real.exp μ * |t|) - 1) * Real.exp (-μ * (d : ℝ)) := by
  have hmain := (thm_graph_lieb_robinson_exponential_light_cone supp h J hJ hnorm hloc hiso
    24 (by norm_num) hdeg24 X Y d hd hsep A B hA_supp hB_supp hAB_comm μ hμ t).2.1
  have h48 : (2 : ℝ) * J * ((24 : ℕ) : ℝ) * Real.exp μ * |t| = 48 * J * Real.exp μ * |t| := by
    push_cast
    ring
  rwa [h48] at hmain

end BanachOperatorLieTrotterAndLiebRobinson
end Work
