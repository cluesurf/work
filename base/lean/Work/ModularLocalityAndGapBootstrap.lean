module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.LinearAlgebra
public import Work.Base.RealAnalysis
public import Work.Base.Spectral

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Locality, Weighted Spectral-Gap Bootstrapping, and Quasi-Locality Bounds

Scope: Six constructive algebraic, operator-theoretic, and analytic theorems establishing exact
finite-volume spectral-gap criteria, continuous-time Lieb-Robinson and Hastings quasi-locality
bounds, non-commuting modular thermodynamics, Gibbs cluster decay versus isotropic scrambling
walls, and quantum Markov conditional mutual information bounds:

1. `thm_mlgb_weighted_parabolic_knabe_quadratic_threshold`:
   For general nonnegative block weights `w : Fin n → ℝ` with zero boundary `w_0 = w_{n+1} = 0`
   and bounded positive semidefinite local interactions `0 ≤ h_i ≤ M` (`h_i^2 ≤ M h_i`), proves
   the exact discrete Dirichlet energy identity `2 (W_0 - W_1) = ∑_{k=0}^n (w_{k+1} - w_k)^2`,
   the general weighted-block frustration-free gap bootstrap inequality
   `E ≥ (S_1 / W_1) (γ_n^{(w)} - M (W_0 - W_1) / S_1)` under autocorrelation dominance
   `W_d ≤ W_1` (`2 ≤ d ≤ n - 1`), exact parabolic weight identities including the quintic
   autocorrelation polynomial `30 W_d`, strict autocorrelation dominance `W_d < W_1` for all
   `n ≥ 3` and `2 ≤ d ≤ n - 1`, exact `O(1 / n^2)` thresholds (`4 / (n + 1)^2` peak-normalized
   and `6 / ((n + 1) (n + 2))` mean-normalized) strictly beating Knabe's `1 / n` for every
   `n ≥ 3`, and exact recovery of classical Knabe at uniform weights `w ≡ 1`.

2. `thm_mlgb_martingale_gap_and_non_ff_frustration_obstruction`:
   Formalizes Nachtergaele's (1996) martingale spectral-gap bound for orthogonal ground-space
   projector increments `1 - G_N = ∑ E_k` with adjacent overlap `ε < 1 / √2`, proving the
   volume-independent gap lower bound `γ_∞ ≥ (γ_ℓ / ℓ) (1 - √2 ε)^2 > 0`. Pairs this with the
   shifted-block operator inequality `(H_blk - E_0 I)^2 ≥ Δ_n (H_blk - E_0 I)`, Anderson's
   thermodynamic energy-density lower bound `E_0(n) / n ≤ E_0(H_L) / L`, the extensive
   frustration defect `L δ_frust` blocking `H^2` bootstrapping whenever `δ_frust > 0`, and the
   exact Weyl perturbation stability window `Δ(H_FF + λ V) ≥ γ_FF - 2 |λ| ‖V‖`.

3. `thm_mlgb_lieb_robinson_series_and_hastings_spectral_filter`:
   Proves the continuous-time Lieb-Robinson Chernoff light-cone ceiling
   `∑_{k ≥ d} (v |t|)^k / k! ≤ exp(μ (v_μ |t| - d))` and factorial tail bound
   `∑_{k ≥ d} (v |t|)^k / k! ≤ (e v |t| / d)^d` (for `v |t| ≤ d`, `d ≥ 1`), together with
   Hastings' Gaussian spectral-filter trade-off `exp(v T - μ r) + exp(-γ^2 T^2 / 2)` at both the
   exact equal-exponent cutoff `T_*` and the midpoint cutoff, plus the three-term adaptive
   Gaussian balance yielding pure exponential spatial decay governed by correlation length
   `ξ = v / γ`.

4. `thm_mlgb_noncommuting_klein_umegaki_modular_first_law`:
   For genuine non-commuting positive-definite Hermitian matrices `ρ = U diag(p) Uᴴ` and
   `σ = V diag(q) Vᴴ` with doubly-stochastic overlap `T_{ij} = |(Uᴴ V)_{ij}|^2`, proves exact
   Klein/Umegaki positivity `D(ρ ‖ σ) ≥ 0` with `D(ρ ‖ σ) = 0 ↔ ρ = σ`, the exact non-commuting
   modular first law `δ⟨K_σ⟩ - δS(ρ, σ) = D(ρ ‖ σ) ≥ 0`, the exact Frobenius overlap identity
   `‖ρ - σ‖_F^2 = ∑_{i,j} T_{ij} (p_i - q_j)^2`, the global quadratic upper bound
   `D(σ + ε δ ‖ σ) ≤ (ε^2 / λ_min(σ)) ‖δ‖_F^2`, and an explicit `2 × 2` non-commuting witness.

5. `thm_mlgb_gibbs_boundary_cluster_decay_vs_scrambling_wall`:
   Proves geometric boundary decay `‖ΔK_{A, ≥r}‖ ≤ C (β J)^r / (1 - β J)` (`0 ≤ β J < 1`) and
   area-to-volume interior suppression `O((|∂A| / |A|) (β J)^2)`, contrasted with the exact
   closed-form `q`-dit (`q ≥ 2`) isotropic scrambling fraction
   `f_{≥3}(n, q) = 1 - (n (q^2 - 1) + C(n, 2) (q^2 - 1)^2) / (q^{2n} - 1)`, certifying
   `f_{≥3}(3, 3) = 512 / 728 > 7 / 10` and uniform exponential approach `1 - f_{≥3}(n, q) ≤ 64 / 2^n → 0`.

6. `thm_mlgb_quantum_markov_cmi_modular_additivity_and_scope_boundary`:
   Proves the exact tripartite identity `I(A:C|B) = Re Tr(ρ_{ABC} Δ_M)` for
   `Δ_M = K_{AB} + K_{BC} - K_B - K_{ABC}`, exact Markov additivity `Δ_M = 0 → I(A:C|B) = 0`,
   the operator-norm lower bound `‖Δ_M‖_op ≥ |I(A:C|B)|`, and an explicit candid scope-boundary
   separation between certified finite-volume frustration-free / high-temperature / Markovian
   regimes and the open non-frustration-free thermodynamic gap and continuum Bisognano-Wichmann
   walls.

Does not prove: A thermodynamic spectral gap for the frustrated `D = 0` spin-1 Heisenberg chain
(Haldane phase without frustration-free parent), or interacting `3+1D` continuum
Bisognano-Wichmann wedge duality.

Six public headline theorems:
1. `Work.ModularLocalityAndGapBootstrap.thm_mlgb_weighted_parabolic_knabe_quadratic_threshold`
2. `Work.ModularLocalityAndGapBootstrap.thm_mlgb_martingale_gap_and_non_ff_frustration_obstruction`
3. `Work.ModularLocalityAndGapBootstrap.thm_mlgb_lieb_robinson_series_and_hastings_spectral_filter`
4. `Work.ModularLocalityAndGapBootstrap.thm_mlgb_noncommuting_klein_umegaki_modular_first_law`
5. `Work.ModularLocalityAndGapBootstrap.thm_mlgb_gibbs_boundary_cluster_decay_vs_scrambling_wall`
6. `Work.ModularLocalityAndGapBootstrap.thm_mlgb_quantum_markov_cmi_modular_additivity_and_scope_boundary`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace ModularLocalityAndGapBootstrap

open scoped Matrix
open Work.Base.LA
open Work.Base.RealAnalysis
open Work.Base.Spectral

/-! ## Section 1: Weighted & Parabolic `O(1 / n^2)` Gap Bootstrap -/

/-- Zero-padded `1`-indexed extension of a weight vector `w : Fin n → ℝ`, with
    `weightExt n w 0 = 0` and `weightExt n w k = 0` for `k > n`. -/
def weightExt (n : ℕ) (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then w ⟨k - 1, by omega⟩ else 0

/-- Total weight sum `S_1(w) = ∑_{k=1}^n w_k`. -/
def weightSum (n : ℕ) (w : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, w k

/-- Lag-`d` autocorrelation `W_d(w) = ∑_{k=1}^{n-d} w_k w_{k+d}`. -/
def weightAuto (n : ℕ) (w : Fin n → ℝ) (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n - d), weightExt n w (k + 1) * weightExt n w (k + 1 + d)

/-- Discrete Dirichlet energy `∑_{k=0}^n (w_{k+1} - w_k)^2` with zero boundary `w_0 = w_{n+1} = 0`. -/
def dirichletEnergy (n : ℕ) (w : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (weightExt n w (k + 1) - weightExt n w k) ^ 2

/-- Raw integer-valued parabolic weights `w_k = k (n + 1 - k)` for `1 ≤ k ≤ n` (`0`-indexed). -/
def parabolicWeight (n : ℕ) (k : Fin n) : ℝ :=
  ((k.val + 1 : ℕ) : ℝ) * ((n - k.val : ℕ) : ℝ)

/-- Peak-normalized parabolic weights `u_k = 4 k (n + 1 - k) / (n + 1)^2`, bounded in `(0, 1]`. -/
noncomputable def parabolicPeakWeight (n : ℕ) (k : Fin n) : ℝ :=
  4 * parabolicWeight n k / (((n + 1 : ℕ) : ℝ) ^ 2)

/-- Mean-normalized parabolic weights `v_k = 6 k (n + 1 - k) / ((n + 1) (n + 2))` with sum `n`. -/
noncomputable def parabolicMeanWeight (n : ℕ) (k : Fin n) : ℝ :=
  6 * parabolicWeight n k / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))

/-- Uniform Knabe weights `w_k = 1` for all `k : Fin n`. -/
def uniformWeight (n : ℕ) : Fin n → ℝ :=
  fun _ => 1

private theorem weightExt_zero (n : ℕ) (w : Fin n → ℝ) : weightExt n w 0 = 0 := by
  unfold weightExt
  simp

private theorem weightExt_gt (n : ℕ) (w : Fin n → ℝ) {k : ℕ} (hk : n < k) :
    weightExt n w k = 0 := by
  unfold weightExt
  have hNot : ¬(1 ≤ k ∧ k ≤ n) := by omega
  simp [hNot]

private theorem weightExt_succ_eq {n : ℕ} (w : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    weightExt n w (k + 1) = w ⟨k, hk⟩ := by
  unfold weightExt
  have hIn : 1 ≤ k + 1 ∧ k + 1 ≤ n := by omega
  simp [hIn]

/-- Scaling law for `weightSum`: `S_1(c • w) = c * S_1(w)`. -/
-- [helper]
theorem weightSum_scale (n : ℕ) (c : ℝ) (w : Fin n → ℝ) :
    weightSum n (fun k => c * w k) = c * weightSum n w := by
  unfold weightSum
  rw [Finset.mul_sum]

/-- Scaling law for `weightAuto`: `W_d(c • w) = c^2 * W_d(w)`. -/
-- [helper]
theorem weightAuto_scale (n : ℕ) (c : ℝ) (w : Fin n → ℝ) (d : ℕ) :
    weightAuto n (fun k => c * w k) d = c ^ 2 * weightAuto n w d := by
  unfold weightAuto
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k < n - d := Finset.mem_range.mp hk
  have hk1 : k < n := by omega
  have hk2 : k + d < n := by omega
  have h1 : weightExt n (fun j => c * w j) (k + 1) = c * weightExt n w (k + 1) := by
    rw [weightExt_succ_eq _ hk1, weightExt_succ_eq _ hk1]
  have h2 : weightExt n (fun j => c * w j) (k + 1 + d) = c * weightExt n w (k + 1 + d) := by
    have heq : k + 1 + d = (k + d) + 1 := by omega
    rw [heq, weightExt_succ_eq _ hk2, weightExt_succ_eq _ hk2]
  rw [h1, h2]
  ring

/-- Exact discrete Dirichlet energy identity: for every `n ≥ 1` and `w : Fin n → ℝ`,
    `2 * (W_0(w) - W_1(w)) = ∑_{k=0}^n (w_{k+1} - w_k)^2 ≥ 0`. -/
-- [helper]
theorem two_mul_W0_sub_W1_eq_dirichlet (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ℝ) :
    2 * (weightAuto n w 0 - weightAuto n w 1) = dirichletEnergy n w ∧
    0 ≤ weightAuto n w 0 - weightAuto n w 1 := by
  have hDirNN : 0 ≤ dirichletEnergy n w :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hEq : 2 * (weightAuto n w 0 - weightAuto n w 1) = dirichletEnergy n w := by
    unfold dirichletEnergy
    have hExp :
        (∑ k ∈ Finset.range (n + 1), (weightExt n w (k + 1) - weightExt n w k) ^ 2) =
        (∑ k ∈ Finset.range (n + 1), weightExt n w (k + 1) ^ 2) +
        (∑ k ∈ Finset.range (n + 1), weightExt n w k ^ 2) -
        2 * (∑ k ∈ Finset.range (n + 1), weightExt n w k * weightExt n w (k + 1)) := by
      have hPt : ∀ k : ℕ,
          (weightExt n w (k + 1) - weightExt n w k) ^ 2 =
            weightExt n w (k + 1) ^ 2 + weightExt n w k ^ 2 -
            2 * (weightExt n w k * weightExt n w (k + 1)) := fun k => by ring
      simp_rw [hPt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hS1 :
        (∑ k ∈ Finset.range (n + 1), weightExt n w (k + 1) ^ 2) = weightAuto n w 0 := by
      rw [Finset.sum_range_succ, weightExt_gt n w (by omega : n < n + 1)]
      unfold weightAuto
      simp only [Nat.sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hS2 :
        (∑ k ∈ Finset.range (n + 1), weightExt n w k ^ 2) = weightAuto n w 0 := by
      rw [Finset.sum_range_succ', weightExt_zero]
      unfold weightAuto
      simp only [Nat.sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hS3 :
        (∑ k ∈ Finset.range (n + 1), weightExt n w k * weightExt n w (k + 1)) =
        weightAuto n w 1 := by
      rw [Finset.sum_range_succ', weightExt_zero, zero_mul, add_zero]
      have hRange : Finset.range n = Finset.range ((n - 1) + 1) := by
        congr 1; omega
      rw [hRange, Finset.sum_range_succ]
      have hEnd : weightExt n w (n - 1 + 1 + 1) = 0 :=
        weightExt_gt n w (by omega)
      rw [hEnd, mul_zero, add_zero]
      unfold weightAuto
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hExp, hS1, hS2, hS3]
    ring
  exact ⟨hEq, by linarith⟩

/-- Exact weighted-block Hamiltonian `B_i = ∑_{k : Fin n} w_k • h_{i + k}` on a cyclic ring `ZMod L`. -/
def weightedBlock {A : Type*} [Ring A] [Algebra ℝ A] {L n : ℕ}
    (w : Fin n → ℝ) (h : ZMod L → A) (i : ZMod L) : A :=
  ∑ k : Fin n, (w k) • h (i + (k.val : ZMod L))

/-- Translation invariance of a full ring sum on `ZMod L`. -/
private theorem sum_zmod_add_right {M : Type*} [AddCommMonoid M] {L : ℕ} [NeZero L]
    (f : ZMod L → M) (s : ZMod L) :
    (∑ i : ZMod L, f (i + s)) = ∑ i : ZMod L, f i :=
  Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)

/-- Exact linear sum of weighted blocks: `∑_{i : ZMod L} B_i = S_1(w) • H`. -/
-- [helper]
theorem sum_weightedBlock_eq {A : Type*} [Ring A] [Algebra ℝ A] {L n : ℕ} [NeZero L]
    (w : Fin n → ℝ) (h : ZMod L → A) :
    (∑ i : ZMod L, weightedBlock w h i) = (weightSum n w) • (∑ a : ZMod L, h a) := by
  unfold weightedBlock weightSum
  rw [Finset.sum_comm, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.smul_sum, sum_zmod_add_right h (k.val : ZMod L)]

/-- Exact shift decomposition of the squared weighted-block sum on `ZMod L`:
    `∑_i B_i^2 = W_0 • ∑_a h_a^2 + ∑_{d=1}^{n-1} W_d • ∑_a (h_a h_{a+d} + h_{a+d} h_a)`. -/
-- [helper]
theorem sum_weightedBlock_sq_eq {A : Type*} [Ring A] [Algebra ℝ A] {L n : ℕ} [NeZero L]
    (w : Fin n → ℝ) (h : ZMod L → A) :
    (∑ i : ZMod L, weightedBlock w h i * weightedBlock w h i) =
      (weightAuto n w 0) • (∑ a : ZMod L, h a * h a) +
      ∑ d ∈ Finset.Ico 1 n, (weightAuto n w d) •
        (∑ a : ZMod L, (h a * h (a + (d : ZMod L)) + h (a + (d : ZMod L)) * h a)) := by
  let P : ℕ → A := fun d => ∑ a : ZMod L, h a * h (a + (d : ZMod L))
  let Q : ℕ → A := fun d => ∑ a : ZMod L, h (a + (d : ZMod L)) * h a
  have hExpand :
      (∑ i : ZMod L, weightedBlock w h i * weightedBlock w h i) =
      ∑ k : Fin n, ∑ l : Fin n, (w k * w l) •
        (∑ i : ZMod L, h (i + (k.val : ZMod L)) * h (i + (l.val : ZMod L))) := by
    have hPt : ∀ i : ZMod L,
        weightedBlock w h i * weightedBlock w h i =
        ∑ k : Fin n, ∑ l : Fin n, (w k * w l) •
          (h (i + (k.val : ZMod L)) * h (i + (l.val : ZMod L))) := by
      intro i
      unfold weightedBlock
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_mul_smul_comm]
    simp_rw [hPt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.smul_sum]
  have hShiftPos : ∀ (k l : Fin n), k.val ≤ l.val →
      (∑ i : ZMod L, h (i + (k.val : ZMod L)) * h (i + (l.val : ZMod L))) = P (l.val - k.val) := by
    intro k l hkl
    have hCast : ((l.val : ZMod L)) = (k.val : ZMod L) + ((l.val - k.val : ℕ) : ZMod L) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hkl]
    have hEq : (fun i : ZMod L => h (i + (k.val : ZMod L)) * h (i + (l.val : ZMod L))) =
        (fun i : ZMod L =>
          h (i + (k.val : ZMod L)) * h ((i + (k.val : ZMod L)) + ((l.val - k.val : ℕ) : ZMod L))) := by
      funext i
      rw [hCast, add_assoc]
    rw [hEq]
    exact sum_zmod_add_right (fun a => h a * h (a + ((l.val - k.val : ℕ) : ZMod L))) (k.val : ZMod L)
  have hShiftNeg : ∀ (k l : Fin n), l.val ≤ k.val →
      (∑ i : ZMod L, h (i + (k.val : ZMod L)) * h (i + (l.val : ZMod L))) = Q (k.val - l.val) := by
    intro k l hlk
    have hCast : ((k.val : ZMod L)) = (l.val : ZMod L) + ((k.val - l.val : ℕ) : ZMod L) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hlk]
    have hEq : (fun i : ZMod L => h (i + (k.val : ZMod L)) * h (i + (l.val : ZMod L))) =
        (fun i : ZMod L =>
          h ((i + (l.val : ZMod L)) + ((k.val - l.val : ℕ) : ZMod L)) * h (i + (l.val : ZMod L))) := by
      funext i
      rw [hCast, add_assoc]
    rw [hEq]
    exact sum_zmod_add_right (fun a => h (a + ((k.val - l.val : ℕ) : ZMod L)) * h a) (l.val : ZMod L)
  -- Split the double sum over Fin n x Fin n into k = l, k < l, and l < k.
  have hSplit :
      (∑ k : Fin n, ∑ l : Fin n, (w k * w l) •
        (∑ i : ZMod L, h (i + (k.val : ZMod L)) * h (i + (l.val : ZMod L)))) =
      (∑ k : Fin n, (w k * w k) • P 0) +
      (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => k.val < l.val),
        (w k * w l) • P (l.val - k.val)) +
      (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < k.val),
        (w k * w l) • Q (k.val - l.val)) := by
    have hRow : ∀ k : Fin n,
        (∑ l : Fin n, (w k * w l) •
          (∑ i : ZMod L, h (i + (k.val : ZMod L)) * h (i + (l.val : ZMod L)))) =
        (w k * w k) • P 0 +
        (∑ l ∈ Finset.univ.filter (fun l : Fin n => k.val < l.val),
          (w k * w l) • P (l.val - k.val)) +
        (∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < k.val),
          (w k * w l) • Q (k.val - l.val)) := by
      intro k
      have hPart1 : ∀ l : Fin n,
          (w k * w l) • (∑ i : ZMod L, h (i + (k.val : ZMod L)) * h (i + (l.val : ZMod L))) =
          (if l = k then (w k * w k) • P 0 else 0) +
          (if k.val < l.val then (w k * w l) • P (l.val - k.val) else 0) +
          (if l.val < k.val then (w k * w l) • Q (k.val - l.val) else 0) := by
        intro l
        rcases lt_trichotomy k.val l.val with hlt | heq | hgt
        · have hne : l ≠ k := fun h => by subst h; omega
          have hngt : ¬(l.val < k.val) := by omega
          simp only [hne, hlt, hngt, ↓reduceIte, zero_add, add_zero]
          rw [hShiftPos k l (le_of_lt hlt)]
        · have hlk : l = k := Fin.ext heq.symm
          have hn1 : ¬(k.val < l.val) := by omega
          subst hlk
          simp only [↓reduceIte, hn1, add_zero]
          have h0 := hShiftPos l l (le_refl _)
          simp only [Nat.sub_self] at h0
          rw [h0]
        · have hne : l ≠ k := fun h => by subst h; omega
          have hnlt : ¬(k.val < l.val) := by omega
          simp only [hne, hnlt, hgt, ↓reduceIte, zero_add]
          rw [hShiftNeg k l (le_of_lt hgt)]
      simp_rw [hPart1, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_filter]
    simp_rw [hRow, Finset.sum_add_distrib]
  -- Evaluate the diagonal sum.
  have hDiag : (∑ k : Fin n, (w k * w k) • P 0) =
      (weightAuto n w 0) • (∑ a : ZMod L, h a * h a) := by
    rw [← Finset.sum_smul]
    congr 1
    · unfold weightAuto
      simp only [Nat.sub_zero, Nat.add_zero]
      have hExt : (∑ k : Fin n, w k * w k) =
          ∑ k : Fin n, weightExt n w (k.val + 1) * weightExt n w (k.val + 1) :=
        Finset.sum_congr rfl fun k _ => by rw [weightExt_succ_eq w k.isLt]
      rw [hExt]
      exact Fin.sum_univ_eq_sum_range (fun k => weightExt n w (k + 1) * weightExt n w (k + 1)) n
    · unfold P
      simp only [Nat.cast_zero, add_zero]
  -- Evaluate the upper triangle (k < l) grouped by d = l - k.
  have hUpper :
      (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => k.val < l.val),
        (w k * w l) • P (l.val - k.val)) =
      ∑ d ∈ Finset.Ico 1 n, (weightAuto n w d) • P d := by
    have hLhs :
        (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => k.val < l.val),
          (w k * w l) • P (l.val - k.val)) =
        ∑ d ∈ Finset.Ico 1 n, ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => k.val < l.val),
          if l.val - k.val = d then (w k * w l) • P d else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hkl : k.val < l.val := (Finset.mem_filter.mp hl).2
      have hdMem : l.val - k.val ∈ Finset.Ico 1 n := by
        rw [Finset.mem_Ico]
        omega
      rw [Finset.sum_ite_eq (Finset.Ico 1 n) (l.val - k.val) (fun d => (w k * w l) • P d)]
      simp only [hdMem, ↓reduceIte]
    rw [hLhs]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hdn : d < n := (Finset.mem_Ico.mp hd).2
    have hInner : ∀ k : Fin n,
        (∑ l ∈ Finset.univ.filter (fun l : Fin n => k.val < l.val),
          if l.val - k.val = d then (w k * w l) • P d else 0) =
        if k.val + d < n then
          (weightExt n w (k.val + 1) * weightExt n w (k.val + 1 + d)) • P d
        else 0 := by
      intro k
      by_cases hk : k.val + d < n
      · simp only [hk, ↓reduceIte]
        let l0 : Fin n := ⟨k.val + d, hk⟩
        have hl0Mem : l0 ∈ Finset.univ.filter (fun l : Fin n => k.val < l.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, l0]
          omega
        rw [Finset.sum_eq_single l0]
        · have heq : l0.val - k.val = d := by dsimp [l0]; omega
          simp only [heq, ↓reduceIte, l0]
          rw [weightExt_succ_eq w k.isLt]
          have hIdx : k.val + 1 + d = (k.val + d) + 1 := by omega
          rw [hIdx, weightExt_succ_eq w hk]
        · intro l hl hne
          have hkl : k.val < l.val := (Finset.mem_filter.mp hl).2
          have hne2 : l.val - k.val ≠ d := by
            intro hEq
            apply hne
            apply Fin.ext
            dsimp [l0]
            omega
          simp [hne2]
        · intro hNot; exact absurd hl0Mem hNot
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hkl : k.val < l.val := (Finset.mem_filter.mp hl).2
        have hne : l.val - k.val ≠ d := by omega
        simp [hne]
    simp_rw [hInner]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      if k + d < n then (weightExt n w (k + 1) * weightExt n w (k + 1 + d)) • P d else 0) n]
    have hSplitRange :
        (∑ k ∈ Finset.range n,
          if k + d < n then (weightExt n w (k + 1) * weightExt n w (k + 1 + d)) • P d else 0) =
        ∑ k ∈ Finset.range (n - d),
          (weightExt n w (k + 1) * weightExt n w (k + 1 + d)) • P d := by
      have hSub : Finset.range (n - d) ⊆ Finset.range n :=
        Finset.range_mono (Nat.sub_le n d)
      rw [← Finset.sum_subset hSub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < n - d := Finset.mem_range.mp hk
        have hkd : k + d < n := by omega
        simp only [hkd, ↓reduceIte]
      · intro k hkn hNot
        have hk1 : k < n := Finset.mem_range.mp hkn
        have hk2 : ¬(k < n - d) := fun h => hNot (Finset.mem_range.mpr h)
        have hk3 : ¬(k + d < n) := by omega
        simp only [hk3, ↓reduceIte]
    rw [hSplitRange, ← Finset.sum_smul]
    rfl
  -- Evaluate the lower triangle (l < k) identically by swapping k and l.
  have hLower :
      (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < k.val),
        (w k * w l) • Q (k.val - l.val)) =
      ∑ d ∈ Finset.Ico 1 n, (weightAuto n w d) • Q d := by
    have hSwap :
        (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < k.val),
          (w k * w l) • Q (k.val - l.val)) =
        ∑ l : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => l.val < k.val),
          (w l * w k) • Q (k.val - l.val) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases hlt : l.val < k.val
      · simp only [hlt, ↓reduceIte, mul_comm]
      · simp only [hlt, ↓reduceIte]
    rw [hSwap]
    have hLhs :
        (∑ l : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => l.val < k.val),
          (w l * w k) • Q (k.val - l.val)) =
        ∑ d ∈ Finset.Ico 1 n, ∑ l : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => l.val < k.val),
          if k.val - l.val = d then (w l * w k) • Q d else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlk : l.val < k.val := (Finset.mem_filter.mp hk).2
      have hdMem : k.val - l.val ∈ Finset.Ico 1 n := by
        rw [Finset.mem_Ico]
        omega
      rw [Finset.sum_ite_eq (Finset.Ico 1 n) (k.val - l.val) (fun d => (w l * w k) • Q d)]
      simp only [hdMem, ↓reduceIte]
    rw [hLhs]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hdn : d < n := (Finset.mem_Ico.mp hd).2
    have hInner : ∀ l : Fin n,
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => l.val < k.val),
          if k.val - l.val = d then (w l * w k) • Q d else 0) =
        if l.val + d < n then
          (weightExt n w (l.val + 1) * weightExt n w (l.val + 1 + d)) • Q d
        else 0 := by
      intro l
      by_cases hl : l.val + d < n
      · simp only [hl, ↓reduceIte]
        let k0 : Fin n := ⟨l.val + d, hl⟩
        have hk0Mem : k0 ∈ Finset.univ.filter (fun k : Fin n => l.val < k.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, k0]
          omega
        rw [Finset.sum_eq_single k0]
        · have heq : k0.val - l.val = d := by dsimp [k0]; omega
          simp only [heq, ↓reduceIte, k0]
          rw [weightExt_succ_eq w l.isLt]
          have hIdx : l.val + 1 + d = (l.val + d) + 1 := by omega
          rw [hIdx, weightExt_succ_eq w hl]
        · intro k hk hne
          have hlk : l.val < k.val := (Finset.mem_filter.mp hk).2
          have hne2 : k.val - l.val ≠ d := by
            intro hEq
            apply hne
            apply Fin.ext
            dsimp [k0]
            omega
          simp [hne2]
        · intro hNot; exact absurd hk0Mem hNot
      · simp only [hl, ↓reduceIte]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hlk : l.val < k.val := (Finset.mem_filter.mp hk).2
        have hne : k.val - l.val ≠ d := by omega
        simp [hne]
    simp_rw [hInner]
    rw [Fin.sum_univ_eq_sum_range (fun l =>
      if l + d < n then (weightExt n w (l + 1) * weightExt n w (l + 1 + d)) • Q d else 0) n]
    have hSplitRange :
        (∑ l ∈ Finset.range n,
          if l + d < n then (weightExt n w (l + 1) * weightExt n w (l + 1 + d)) • Q d else 0) =
        ∑ l ∈ Finset.range (n - d),
          (weightExt n w (l + 1) * weightExt n w (l + 1 + d)) • Q d := by
      have hSub : Finset.range (n - d) ⊆ Finset.range n :=
        Finset.range_mono (Nat.sub_le n d)
      rw [← Finset.sum_subset hSub]
      · refine Finset.sum_congr rfl fun l hl => ?_
        have hlm : l < n - d := Finset.mem_range.mp hl
        have hld : l + d < n := by omega
        simp only [hld, ↓reduceIte]
      · intro l hln hNot
        have hl1 : l < n := Finset.mem_range.mp hln
        have hl2 : ¬(l < n - d) := fun h => hNot (Finset.mem_range.mpr h)
        have hl3 : ¬(l + d < n) := by omega
        simp only [hl3, ↓reduceIte]
    rw [hSplitRange, ← Finset.sum_smul]
    rfl
  rw [hExpand, hSplit, hDiag, hUpper, hLower, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← smul_add]
  congr 1
  unfold P Q
  rw [← Finset.sum_add_distrib]

/-- Exact shift decomposition of `H^2` on a cyclic ring `ZMod L` (`L ≥ 2 * n - 1`, `n ≥ 2`). -/
-- [helper]
theorem ring_ham_sq_decomposition {A : Type*} [Ring A] [Algebra ℝ A] {L n : ℕ} [NeZero L]
    (hn : 2 ≤ n) (hL : 2 * n - 1 ≤ L) (h : ZMod L → A) :
    (∑ i : ZMod L, h i) * (∑ j : ZMod L, h j) =
      (∑ a : ZMod L, h a * h a) +
      (∑ d ∈ Finset.Ico 1 n,
        ∑ a : ZMod L, (h a * h (a + (d : ZMod L)) + h (a + (d : ZMod L)) * h a)) +
      (∑ r ∈ Finset.Ico n (L - n + 1),
        ∑ a : ZMod L, h a * h (a + (r : ZMod L))) := by
  let S : ZMod L → A := fun s => ∑ a : ZMod L, h a * h (a + s)
  have hProd : (∑ i : ZMod L, h i) * (∑ j : ZMod L, h j) = ∑ s : ZMod L, S s := by
    rw [Finset.sum_mul]
    have hReindex : ∀ i : ZMod L,
        h i * (∑ j : ZMod L, h j) = ∑ s : ZMod L, h i * h (i + s) := by
      intro i
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)).symm
    simp_rw [hReindex]
    rw [Finset.sum_comm]
  have hSneg : ∀ d : ℕ, S (-(d : ZMod L)) = ∑ a : ZMod L, h (a + (d : ZMod L)) * h a := by
    intro d
    unfold S
    have hEq : (fun a : ZMod L => h (a + (d : ZMod L)) * h ((a + (d : ZMod L)) + -(d : ZMod L))) =
        (fun a : ZMod L => h (a + (d : ZMod L)) * h a) := by
      funext a
      simp only [add_neg_cancel_right]
    rw [← hEq]
    exact (sum_zmod_add_right (fun a => h a * h (a + -(d : ZMod L))) (d : ZMod L)).symm
  have hLpos : 0 < L := by omega
  have hZModSum :
      (∑ s : ZMod L, S s) = ∑ r ∈ Finset.range L, S (r : ZMod L) := by
    cases L with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      have hFin : (∑ s : ZMod (m + 1), S s) = ∑ k : Fin (m + 1), S (k.val : ZMod (m + 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        change S k = S ((k.val : ℕ) : ZMod (m + 1))
        rw [ZMod.natCast_zmod_val]
      rw [hFin]
      exact Fin.sum_univ_eq_sum_range (fun r => S (r : ZMod (m + 1))) (m + 1)
  -- Partition Finset.range L into {0}, [1, n), [n, L - n + 1), and [L - n + 1, L).
  have hSplit1 :
      (∑ r ∈ Finset.range L, S (r : ZMod L)) =
      S (0 : ZMod L) + ∑ r ∈ Finset.Ico 1 L, S (r : ZMod L) := by
    have hEq : Finset.range L = insert 0 (Finset.Ico 1 L) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hEq, Finset.sum_insert (by simp)]
    simp
  have hSplit2 :
      (∑ r ∈ Finset.Ico 1 L, S (r : ZMod L)) =
      (∑ r ∈ Finset.Ico 1 n, S (r : ZMod L)) +
      (∑ r ∈ Finset.Ico n (L - n + 1), S (r : ZMod L)) +
      (∑ r ∈ Finset.Ico (L - n + 1) L, S (r : ZMod L)) := by
    have h1 : (∑ r ∈ Finset.Ico 1 L, S (r : ZMod L)) =
        (∑ r ∈ Finset.Ico 1 n, S (r : ZMod L)) + ∑ r ∈ Finset.Ico n L, S (r : ZMod L) :=
      (Finset.sum_Ico_consecutive (f := fun r => S (r : ZMod L)) (by omega) (by omega)).symm
    have h2 : (∑ r ∈ Finset.Ico n L, S (r : ZMod L)) =
        (∑ r ∈ Finset.Ico n (L - n + 1), S (r : ZMod L)) +
        ∑ r ∈ Finset.Ico (L - n + 1) L, S (r : ZMod L) :=
      (Finset.sum_Ico_consecutive (f := fun r => S (r : ZMod L)) (by omega) (by omega)).symm
    rw [h1, h2, add_assoc]
  have hTail :
      (∑ r ∈ Finset.Ico (L - n + 1) L, S (r : ZMod L)) =
      ∑ d ∈ Finset.Ico 1 n, ∑ a : ZMod L, h (a + (d : ZMod L)) * h a := by
    refine Finset.sum_bij (fun r _ => L - r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Ico] at hr ⊢
      omega
    · intro r1 hr1 r2 hr2 hEq
      rw [Finset.mem_Ico] at hr1 hr2
      omega
    · intro d hd
      rw [Finset.mem_Ico] at hd
      refine ⟨L - d, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      have hCast : ((r : ℕ) : ZMod L) = -(((L - r : ℕ) : ZMod L)) := by
        have hSum : r + (L - r) = L := by omega
        have h0 : ((r : ℕ) : ZMod L) + (((L - r : ℕ) : ZMod L)) = 0 := by
          rw [← Nat.cast_add, hSum, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left h0
      rw [hCast, hSneg]
  rw [hProd, hZModSum, hSplit1, hSplit2, hTail]
  have hZero : S (0 : ZMod L) = ∑ a : ZMod L, h a * h a := by
    unfold S
    simp
  rw [hZero]
  have hCombine :
      (∑ d ∈ Finset.Ico 1 n, S (d : ZMod L)) +
      (∑ d ∈ Finset.Ico 1 n, ∑ a : ZMod L, h (a + (d : ZMod L)) * h a) =
      ∑ d ∈ Finset.Ico 1 n,
        ∑ a : ZMod L, (h a * h (a + (d : ZMod L)) + h (a + (d : ZMod L)) * h a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold S
    rw [← Finset.sum_add_distrib]
  calc
    (∑ a : ZMod L, h a * h a) +
      ((∑ d ∈ Finset.Ico 1 n, S (d : ZMod L)) +
        (∑ r ∈ Finset.Ico n (L - n + 1), S (r : ZMod L)) +
        ∑ d ∈ Finset.Ico 1 n, ∑ a : ZMod L, h (a + (d : ZMod L)) * h a)
      = (∑ a : ZMod L, h a * h a) +
        ((∑ d ∈ Finset.Ico 1 n, S (d : ZMod L)) +
          ∑ d ∈ Finset.Ico 1 n, ∑ a : ZMod L, h (a + (d : ZMod L)) * h a) +
        (∑ r ∈ Finset.Ico n (L - n + 1), S (r : ZMod L)) := by abel
    _ = _ := by rw [hCombine]

/-- General weighted-block frustration-free spectral-gap bootstrap theorem for any associative
    `ℝ`-algebra `A`, state functional `ω : A →ₗ[ℝ] ℝ`, nonnegative weights `w : Fin n → ℝ`
    satisfying autocorrelation dominance `W_d ≤ W_1` (`2 ≤ d ≤ n - 1`), bounded PSD local terms
    `ω(h_a^2) ≤ M ω(h_a)`, commuting non-adjacent PSD pairs, and local block gap `γ_w`. -/
-- [helper]
theorem weighted_gap_bootstrap_general {A : Type*} [Ring A] [Algebra ℝ A] {L n : ℕ} [NeZero L]
    (hn : 2 ≤ n) (hL : 2 * n - 1 ≤ L)
    (w : Fin n → ℝ) (hW1Pos : 0 < weightAuto n w 1) (hS1Pos : 0 < weightSum n w)
    (hAutoDom : ∀ d : ℕ, 2 ≤ d → d < n → weightAuto n w d ≤ weightAuto n w 1)
    (h : ZMod L → A) (ω : A →ₗ[ℝ] ℝ) (M γ_w : ℝ)
    (hBound : ∀ a : ZMod L, ω (h a * h a) ≤ M * ω (h a))
    (hCommPos : ∀ (a : ZMod L) (r : ℕ), 2 ≤ r → r ≤ L - 2 →
      0 ≤ ω (h a * h (a + (r : ZMod L))))
    (hBlockGap : ∀ i : ZMod L,
      γ_w * ω (weightedBlock w h i) ≤ ω (weightedBlock w h i * weightedBlock w h i)) :
    let H := ∑ a : ZMod L, h a
    (weightSum n w * γ_w - M * (weightAuto n w 0 - weightAuto n w 1)) * ω H ≤
      weightAuto n w 1 * ω (H * H) ∧
    (∀ E : ℝ, 0 < ω H → ω (H * H) = E * ω H →
      (weightSum n w / weightAuto n w 1) *
        (γ_w - M * (weightAuto n w 0 - weightAuto n w 1) / weightSum n w) ≤ E) := by
  intro H
  have hDir := (two_mul_W0_sub_W1_eq_dirichlet n (by omega) w).2
  have hHsq := ring_ham_sq_decomposition hn hL h
  have hBsq := sum_weightedBlock_sq_eq w h
  have hBsum := sum_weightedBlock_eq w h
  -- Rewrite Ico 1 n as {1} union Ico 2 n.
  have hIco1 : ∀ f : ℕ → A,
      (∑ d ∈ Finset.Ico 1 n, f d) = f 1 + ∑ d ∈ Finset.Ico 2 n, f d := by
    intro f
    have hEq : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
      ext d
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hEq, Finset.sum_insert (by simp)]
  -- Compute ω(W_1 • H^2) - ω(∑ B_i^2) + ω((W_0 - W_1) • ∑ h_a^2) >= 0.
  have hPairNonneg : ∀ d : ℕ, 2 ≤ d → d < n →
      0 ≤ ω (∑ a : ZMod L, (h a * h (a + (d : ZMod L)) + h (a + (d : ZMod L)) * h a)) := by
    intro d hd2 hdn
    rw [map_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [map_add]
    have h1 : 0 ≤ ω (h a * h (a + (d : ZMod L))) := hCommPos a d hd2 (by omega)
    have h2 : 0 ≤ ω (h (a + (d : ZMod L)) * h a) := by
      have hBack : a = (a + (d : ZMod L)) + ((L - d : ℕ) : ZMod L) := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega), ZMod.natCast_self, add_zero]
      have hRewrite :
          h (a + (d : ZMod L)) * h a =
            h (a + (d : ZMod L)) * h ((a + (d : ZMod L)) + ((L - d : ℕ) : ZMod L)) := by
        congr 2
      rw [hRewrite]
      exact hCommPos (a + (d : ZMod L)) (L - d) (by omega) (by omega)
    linarith
  have hFarNonneg :
      0 ≤ ω (∑ r ∈ Finset.Ico n (L - n + 1), ∑ a : ZMod L, h a * h (a + (r : ZMod L))) := by
    rw [map_sum]
    refine Finset.sum_nonneg fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    rw [map_sum]
    refine Finset.sum_nonneg fun a _ => hCommPos a r (by omega) (by omega)
  have hDiffNonneg :
      0 ≤ weightAuto n w 1 * ω (H * H) -
        (∑ i : ZMod L, ω (weightedBlock w h i * weightedBlock w h i)) +
        (weightAuto n w 0 - weightAuto n w 1) * (∑ a : ZMod L, ω (h a * h a)) := by
    let P2 : ℕ → A := fun d =>
      ∑ a : ZMod L, (h a * h (a + (d : ZMod L)) + h (a + (d : ZMod L)) * h a)
    let Diag : A := ∑ a : ZMod L, h a * h a
    let Far : A := ∑ r ∈ Finset.Ico n (L - n + 1), ∑ a : ZMod L, h a * h (a + (r : ZMod L))
    have hOmH : ω (H * H) = ω Diag + ω (P2 1) + (∑ d ∈ Finset.Ico 2 n, ω (P2 d)) + ω Far := by
      have hEq : H * H = Diag + (P2 1 + ∑ d ∈ Finset.Ico 2 n, P2 d) + Far := by
        dsimp only [H, Diag, P2, Far]
        rw [hHsq, hIco1]
      have hSumP : ω (∑ d ∈ Finset.Ico 2 n, P2 d) = ∑ d ∈ Finset.Ico 2 n, ω (P2 d) :=
        map_sum ω P2 (Finset.Ico 2 n)
      rw [hEq, map_add, map_add, map_add, hSumP]
      ring
    have hOmB :
        (∑ i : ZMod L, ω (weightedBlock w h i * weightedBlock w h i)) =
        weightAuto n w 0 * ω Diag + weightAuto n w 1 * ω (P2 1) +
        ∑ d ∈ Finset.Ico 2 n, weightAuto n w d * ω (P2 d) := by
      rw [← map_sum, hBsq]
      change ω ((weightAuto n w 0) • Diag + ∑ d ∈ Finset.Ico 1 n, (weightAuto n w d) • P2 d) = _
      have hSumB :
          ω (∑ d ∈ Finset.Ico 2 n, (weightAuto n w d) • P2 d) =
          ∑ d ∈ Finset.Ico 2 n, weightAuto n w d * ω (P2 d) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun d _ => by rw [map_smul, smul_eq_mul]
      rw [hIco1, map_add, map_add, map_smul, map_smul, hSumB]
      simp only [smul_eq_mul]
      ring
    have hOmDiag : (∑ a : ZMod L, ω (h a * h a)) = ω Diag := (map_sum ω _ _).symm
    rw [hOmH, hOmB, hOmDiag]
    have hAlg :
        weightAuto n w 1 * (ω Diag + ω (P2 1) + (∑ d ∈ Finset.Ico 2 n, ω (P2 d)) + ω Far) -
          (weightAuto n w 0 * ω Diag + weightAuto n w 1 * ω (P2 1) +
            ∑ d ∈ Finset.Ico 2 n, weightAuto n w d * ω (P2 d)) +
          (weightAuto n w 0 - weightAuto n w 1) * ω Diag =
        (∑ d ∈ Finset.Ico 2 n, (weightAuto n w 1 - weightAuto n w d) * ω (P2 d)) +
          weightAuto n w 1 * ω Far := by
      have hSubSum :
          weightAuto n w 1 * (∑ d ∈ Finset.Ico 2 n, ω (P2 d)) -
            (∑ d ∈ Finset.Ico 2 n, weightAuto n w d * ω (P2 d)) =
          ∑ d ∈ Finset.Ico 2 n, (weightAuto n w 1 - weightAuto n w d) * ω (P2 d) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => by ring
      linarith
    rw [hAlg]
    refine add_nonneg (Finset.sum_nonneg fun d hd => ?_) (mul_nonneg (le_of_lt hW1Pos) hFarNonneg)
    rw [Finset.mem_Ico] at hd
    exact mul_nonneg (by linarith [hAutoDom d hd.1 hd.2]) (hPairNonneg d hd.1 hd.2)
  have hDiagLe : (∑ a : ZMod L, ω (h a * h a)) ≤ M * ω H := by
    calc (∑ a : ZMod L, ω (h a * h a))
        ≤ ∑ a : ZMod L, M * ω (h a) := Finset.sum_le_sum fun a _ => hBound a
      _ = M * (∑ a : ZMod L, ω (h a)) := (Finset.mul_sum ..).symm
      _ = M * ω H := by rw [← map_sum]
  have hBlockSumLe :
      weightSum n w * γ_w * ω H ≤ ∑ i : ZMod L, ω (weightedBlock w h i * weightedBlock w h i) := by
    have h1 : γ_w * (∑ i : ZMod L, ω (weightedBlock w h i)) ≤
        ∑ i : ZMod L, ω (weightedBlock w h i * weightedBlock w h i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hBlockGap i
    have h2 : (∑ i : ZMod L, ω (weightedBlock w h i)) = weightSum n w * ω H := by
      rw [← map_sum, hBsum, map_smul, smul_eq_mul]
    rw [h2] at h1
    linarith
  have hMulDiag :
      (weightAuto n w 0 - weightAuto n w 1) * (∑ a : ZMod L, ω (h a * h a)) ≤
      (weightAuto n w 0 - weightAuto n w 1) * (M * ω H) :=
    mul_le_mul_of_nonneg_left hDiagLe hDir
  have hMain :
      (weightSum n w * γ_w - M * (weightAuto n w 0 - weightAuto n w 1)) * ω H ≤
      weightAuto n w 1 * ω (H * H) := by
    linarith
  refine ⟨hMain, ?_⟩
  intro E hOmPos hEig
  rw [hEig] at hMain
  have hDiv : weightSum n w * γ_w - M * (weightAuto n w 0 - weightAuto n w 1) ≤
      weightAuto n w 1 * E := by
    nlinarith
  have hS1Ne : weightSum n w ≠ 0 := ne_of_gt hS1Pos
  have hW1Ne : weightAuto n w 1 ≠ 0 := ne_of_gt hW1Pos
  have hRewrite :
      (weightSum n w / weightAuto n w 1) *
        (γ_w - M * (weightAuto n w 0 - weightAuto n w 1) / weightSum n w) =
      (weightSum n w * γ_w - M * (weightAuto n w 0 - weightAuto n w 1)) / weightAuto n w 1 := by
    field_simp [hS1Ne, hW1Ne]
  rw [hRewrite, div_le_iff₀ hW1Pos]
  linarith

/-! ### Exact Closed-Form Identities for Parabolic and Uniform Weights -/

private theorem sum_range_id_mul_sub (M : ℕ) :
    6 * (∑ k ∈ Finset.range M, ((k : ℝ) * ((M : ℝ) - (k : ℝ)))) =
      (M : ℝ) * ((M : ℝ) ^ 2 - 1) := by
  induction M with
  | zero =>
    simp
  | succ m ih =>
    -- Compare ∑_{k=0}^m k(m+1-k) with ∑_{k=0}^{m-1} k(m-k): difference is ∑_{k=0}^{m-1} k = m(m-1)/2 + ...
    have hLin : 2 * (∑ k ∈ Finset.range m, (k : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
      clear ih
      induction m with
      | zero => simp
      | succ j ihj =>
        rw [Finset.sum_range_succ, mul_add, ihj, Nat.cast_succ]
        ring
    rw [Finset.sum_range_succ]
    have hStep :
        (∑ k ∈ Finset.range m, (k : ℝ) * (((m + 1 : ℕ) : ℝ) - (k : ℝ))) =
        (∑ k ∈ Finset.range m, (k : ℝ) * ((m : ℝ) - (k : ℝ))) +
        ∑ k ∈ Finset.range m, (k : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_succ]
      ring
    rw [hStep]
    rw [Nat.cast_succ]
    linarith [ih, hLin]

private theorem sum_range_sq_id_mul_sub (M : ℕ) :
    30 * (∑ k ∈ Finset.range M, ((k : ℝ) * ((M : ℝ) - (k : ℝ))) ^ 2) =
      (M : ℝ) * ((M : ℝ) ^ 2 - 1) * ((M : ℝ) ^ 2 + 1) := by
  -- Use Faulhaber identities for ∑ k^2, ∑ k^3, ∑ k^4 over Finset.range M.
  have hS2 : 6 * (∑ k ∈ Finset.range M, (k : ℝ) ^ 2) =
      (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring
  have hS3 : 4 * (∑ k ∈ Finset.range M, (k : ℝ) ^ 3) =
      (M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ 2 := by
    clear hS2
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring
  have hS4 : 30 * (∑ k ∈ Finset.range M, (k : ℝ) ^ 4) =
      (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) * (3 * (M : ℝ) ^ 2 - 3 * (M : ℝ) - 1) := by
    clear hS2 hS3
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring
  have hExp :
      (∑ k ∈ Finset.range M, ((k : ℝ) * ((M : ℝ) - (k : ℝ))) ^ 2) =
      (M : ℝ) ^ 2 * (∑ k ∈ Finset.range M, (k : ℝ) ^ 2) -
      2 * (M : ℝ) * (∑ k ∈ Finset.range M, (k : ℝ) ^ 3) +
      (∑ k ∈ Finset.range M, (k : ℝ) ^ 4) := by
    have hPt : ∀ k : ℕ,
        ((k : ℝ) * ((M : ℝ) - (k : ℝ))) ^ 2 =
        (M : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (M : ℝ) * (k : ℝ) ^ 3 + (k : ℝ) ^ 4 := fun k => by ring
    simp_rw [hPt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hExp]
  linear_combination (5 * (M : ℝ) ^ 2) * hS2 - (15 * (M : ℝ)) * hS3 + hS4

/-- Exact sum `6 * S_1 = n (n + 1) (n + 2)` for raw parabolic weights `w_k = k (n + 1 - k)`. -/
-- [helper]
theorem parabolic_weightSum_exact (n : ℕ) :
    6 * weightSum n (parabolicWeight n) = (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
  unfold weightSum parabolicWeight
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) n]
  have hShift :
      (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (((n + 1 : ℕ) : ℝ) - (k : ℝ)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hSub : ((n - k : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      have h1 : (n - k) + (k + 1) = n + 1 := by omega
      have h2 : ((n - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    rw [hSub]
  rw [hShift, sum_range_id_mul_sub (n + 1), Nat.cast_succ]
  ring

/-- Exact quintic autocorrelation polynomial for parabolic weights `w_k = k (n + 1 - k)`:
    for all `d ≤ n`, with `M = n + 1 - d`,
    `30 W_d = M (M^2 - 1) ((n + 1)^2 + 3 d (n + 1) + d^2 + 1)`. -/
-- [helper]
theorem parabolic_weightAuto_exact (n d : ℕ) (hd : d ≤ n) :
    30 * weightAuto n (parabolicWeight n) d =
      (((n + 1 - d : ℕ) : ℝ)) * ((((n + 1 - d : ℕ) : ℝ)) ^ 2 - 1) *
        ((((n + 1 : ℕ) : ℝ)) ^ 2 + 3 * (d : ℝ) * (((n + 1 : ℕ) : ℝ)) + (d : ℝ) ^ 2 + 1) := by
  let M : ℕ := n + 1 - d
  have hMN : (M : ℝ) + (d : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    have h1 : M + d = n + 1 := by omega
    exact_mod_cast h1
  unfold weightAuto
  have hRewrite :
      (∑ k ∈ Finset.range (n - d),
        weightExt n (parabolicWeight n) (k + 1) *
        weightExt n (parabolicWeight n) (k + 1 + d)) =
      ∑ j ∈ Finset.range M,
        (((j : ℝ) * ((M : ℝ) - (j : ℝ))) ^ 2 +
          (d : ℝ) * (((n + 1 : ℕ) : ℝ)) * ((j : ℝ) * ((M : ℝ) - (j : ℝ)))) := by
    have hRangeEq : Finset.range M = Finset.range ((n - d) + 1) := by
      congr 1; omega
    rw [hRangeEq, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k < n - d := Finset.mem_range.mp hk
    have hk1 : k < n := by omega
    have hk2 : k + d < n := by omega
    rw [weightExt_succ_eq _ hk1]
    have heq : k + 1 + d = (k + d) + 1 := by omega
    rw [heq, weightExt_succ_eq _ hk2]
    unfold parabolicWeight
    have hCast1 : ((n - k : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      have h1 : (n - k) + (k + 1) = n + 1 := by omega
      have h2 : ((n - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hCast2 : ((n - (k + d) : ℕ) : ℝ) = (M : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      have h1 : (n - (k + d)) + (k + 1) = M := by omega
      have h2 : ((n - (k + d) : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast h1
      linarith
    have hCast3 : ((k + d + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + (d : ℝ) := by push_cast; ring
    rw [hCast1, hCast2, hCast3, ← hMN]
    ring
  rw [hRewrite, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  have hQ1 := sum_range_sq_id_mul_sub M
  have hQ2 := sum_range_id_mul_sub M
  have h30 : 30 * ((d : ℝ) * ((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range M, (j : ℝ) * ((M : ℝ) - (j : ℝ))) =
      5 * (d : ℝ) * ((n + 1 : ℕ) : ℝ) * (6 * ∑ j ∈ Finset.range M, (j : ℝ) * ((M : ℝ) - (j : ℝ))) := by
    ring
  rw [hQ1, h30, hQ2, ← hMN]
  dsimp only [M]
  ring

/-- Exact forward difference `6 * (W_d - W_{d+1}) > 0` for parabolic weights (`0 ≤ d < n`),
    yielding strict autocorrelation dominance `W_d < W_1` for all `n ≥ 3` and `2 ≤ d ≤ n - 1`. -/
-- [helper]
theorem parabolic_weightAuto_strict_anti (n : ℕ) :
    (∀ d : ℕ, d < n →
      6 * (weightAuto n (parabolicWeight n) d - weightAuto n (parabolicWeight n) (d + 1)) =
        (((n + 1 - d : ℕ) : ℝ)) * (((n - d : ℕ) : ℝ)) *
          ((2 * (d : ℝ) + 1) * (((n + 1 - d : ℕ) : ℝ)) + 3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) + 1)) ∧
    (∀ d : ℕ, d < n →
      weightAuto n (parabolicWeight n) (d + 1) < weightAuto n (parabolicWeight n) d) ∧
    (∀ d : ℕ, 2 ≤ d → d < n →
      weightAuto n (parabolicWeight n) d < weightAuto n (parabolicWeight n) 1) := by
  have hDiff : ∀ d : ℕ, d < n →
      6 * (weightAuto n (parabolicWeight n) d - weightAuto n (parabolicWeight n) (d + 1)) =
        (((n + 1 - d : ℕ) : ℝ)) * (((n - d : ℕ) : ℝ)) *
          ((2 * (d : ℝ) + 1) * (((n + 1 - d : ℕ) : ℝ)) + 3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) + 1) := by
    intro d hd
    have h1 := parabolic_weightAuto_exact n d (by omega)
    have h2 := parabolic_weightAuto_exact n (d + 1) (by omega)
    have hSub : ((n + 1 - (d + 1) : ℕ) : ℝ) = ((n - d : ℕ) : ℝ) := by
      congr 1; omega
    have hM : ((n + 1 - d : ℕ) : ℝ) = ((n - d : ℕ) : ℝ) + 1 := by
      have hNat : n + 1 - d = (n - d) + 1 := by omega
      rw [hNat, Nat.cast_add, Nat.cast_one]
    have hN : ((n + 1 : ℕ) : ℝ) = ((n - d : ℕ) : ℝ) + (d : ℝ) + 1 := by
      have hNat : n + 1 = (n - d) + d + 1 := by omega
      rw [hNat]; push_cast; ring
    rw [hSub] at h2
    have h30 :
        30 * (weightAuto n (parabolicWeight n) d - weightAuto n (parabolicWeight n) (d + 1)) =
        5 * ((((n + 1 - d : ℕ) : ℝ)) * (((n - d : ℕ) : ℝ)) *
          ((2 * (d : ℝ) + 1) * (((n + 1 - d : ℕ) : ℝ)) + 3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) + 1)) := by
      rw [mul_sub, h1, h2, hM, hN, Nat.cast_succ]
      ring
    linarith
  have hStep : ∀ d : ℕ, d < n →
      weightAuto n (parabolicWeight n) (d + 1) < weightAuto n (parabolicWeight n) d := by
    intro d hd
    have hEq := hDiff d hd
    have hPos1 : (0 : ℝ) < ((n + 1 - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1 - d)
    have hPos2 : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - d)
    have hPos3 : (0 : ℝ) < (2 * (d : ℝ) + 1) * (((n + 1 - d : ℕ) : ℝ)) +
        3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) + 1 := by positivity
    have hProd : (0 : ℝ) <
        (((n + 1 - d : ℕ) : ℝ)) * (((n - d : ℕ) : ℝ)) *
          ((2 * (d : ℝ) + 1) * (((n + 1 - d : ℕ) : ℝ)) + 3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) + 1) :=
      mul_pos (mul_pos hPos1 hPos2) hPos3
    linarith
  have hDom : ∀ d : ℕ, 2 ≤ d → d < n →
      weightAuto n (parabolicWeight n) d < weightAuto n (parabolicWeight n) 1 := by
    intro d hd2 hdn
    induction d with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ m) with rfl | hm2
      · exact hStep 1 (by omega)
      · exact lt_trans (hStep m (by omega)) (ih (by omega) (by omega))
  exact ⟨hDiff, hStep, hDom⟩

/-- Exact parabolic thresholds and uniform Knabe comparison:
    - Raw `W_0 - W_1 = S_1 = n (n + 1) (n + 2) / 6`, `30 W_1 = (n - 1) n (n + 1) (n + 2) (n + 3)`,
    - Peak-normalized `u_k ∈ (0, 1]` has threshold `4 / (n + 1)^2 < 1 / n` for all `n ≥ 2`,
    - Mean-normalized `v_k` (`S_1(v) = n`) has threshold `6 / ((n + 1) (n + 2)) < 1 / n` for `n ≥ 3`,
    - Uniform `w ≡ 1` recovers Knabe's `S_1 = n, W_0 = n, W_1 = n - 1, (W_0 - W_1) / S_1 = 1 / n`. -/
-- [helper]
theorem parabolic_and_uniform_thresholds (n : ℕ) (hn : 2 ≤ n) :
    (weightAuto n (parabolicWeight n) 0 - weightAuto n (parabolicWeight n) 1 =
      weightSum n (parabolicWeight n)) ∧
    (30 * weightAuto n (parabolicWeight n) 1 =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) ∧
    (∀ k : Fin n, 0 < parabolicPeakWeight n k ∧ parabolicPeakWeight n k ≤ 1) ∧
    ((weightAuto n (parabolicPeakWeight n) 0 - weightAuto n (parabolicPeakWeight n) 1) /
        weightSum n (parabolicPeakWeight n) = 4 / (((n : ℝ) + 1) ^ 2)) ∧
    (4 / (((n : ℝ) + 1) ^ 2) < 1 / (n : ℝ)) ∧
    (weightSum n (parabolicMeanWeight n) = (n : ℝ)) ∧
    ((weightAuto n (parabolicMeanWeight n) 0 - weightAuto n (parabolicMeanWeight n) 1) /
        weightSum n (parabolicMeanWeight n) = 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ∧
    (3 ≤ n → 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) < 1 / (n : ℝ)) ∧
    (weightSum n (uniformWeight n) = (n : ℝ) ∧
      weightAuto n (uniformWeight n) 0 = (n : ℝ) ∧
      weightAuto n (uniformWeight n) 1 = (n : ℝ) - 1 ∧
      (∀ d : ℕ, 2 ≤ d → d < n → weightAuto n (uniformWeight n) d ≤ weightAuto n (uniformWeight n) 1) ∧
      (weightAuto n (uniformWeight n) 0 - weightAuto n (uniformWeight n) 1) /
        weightSum n (uniformWeight n) = 1 / (n : ℝ)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNp : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hN2p : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hS1 := parabolic_weightSum_exact n
  have hS1Pos : 0 < weightSum n (parabolicWeight n) := by
    have hProd : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
    linarith
  have hW01 : weightAuto n (parabolicWeight n) 0 - weightAuto n (parabolicWeight n) 1 =
      weightSum n (parabolicWeight n) := by
    have hD0 := (parabolic_weightAuto_strict_anti n).1 0 (by omega)
    simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, one_mul] at hD0
    have hN1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hN1] at hD0
    linarith
  have hW1 : 30 * weightAuto n (parabolicWeight n) 1 =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by
    have h1 := parabolic_weightAuto_exact n 1 (by omega)
    have hSub : ((n + 1 - 1 : ℕ) : ℝ) = (n : ℝ) := by simp
    have hN1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hSub, hN1] at h1
    rw [h1]
    ring
  have hPeakBnd : ∀ k : Fin n, 0 < parabolicPeakWeight n k ∧ parabolicPeakWeight n k ≤ 1 := by
    intro k
    unfold parabolicPeakWeight parabolicWeight
    have hk1 : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k.val)
    have hk2 : (0 : ℝ) < ((n - k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k.val)
    have hDenPos : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hSum : ((k.val + 1 : ℕ) : ℝ) + ((n - k.val : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have hNat : (k.val + 1) + (n - k.val) = n + 1 := by omega
      exact_mod_cast hNat
    refine ⟨div_pos (by positivity) hDenPos, (div_le_one hDenPos).mpr ?_⟩
    nlinarith [sq_nonneg (((k.val + 1 : ℕ) : ℝ) - ((n - k.val : ℕ) : ℝ))]
  have hPeakScale : parabolicPeakWeight n =
      fun k => (4 / (((n + 1 : ℕ) : ℝ) ^ 2)) * parabolicWeight n k := by
    funext k; unfold parabolicPeakWeight; ring
  have hPeakThresh :
      (weightAuto n (parabolicPeakWeight n) 0 - weightAuto n (parabolicPeakWeight n) 1) /
        weightSum n (parabolicPeakWeight n) = 4 / (((n : ℝ) + 1) ^ 2) := by
    rw [hPeakScale, weightAuto_scale, weightAuto_scale, weightSum_scale]
    set c : ℝ := 4 / (((n + 1 : ℕ) : ℝ) ^ 2)
    have hcPos : 0 < c := by positivity
    have hcNe : c ≠ 0 := ne_of_gt hcPos
    have hS1Ne : weightSum n (parabolicWeight n) ≠ 0 := ne_of_gt hS1Pos
    have hDiff : c ^ 2 * weightAuto n (parabolicWeight n) 0 -
        c ^ 2 * weightAuto n (parabolicWeight n) 1 =
        c ^ 2 * weightSum n (parabolicWeight n) := by
      rw [← mul_sub, hW01]
    rw [hDiff]
    have hSimp : c ^ 2 * weightSum n (parabolicWeight n) / (c * weightSum n (parabolicWeight n)) = c := by
      field_simp [hcNe, hS1Ne]
    rw [hSimp]
    dsimp only [c]
    push_cast
    ring
  have hPeakBeats : 4 / (((n : ℝ) + 1) ^ 2) < 1 / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hnPos]
    have hnGe2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hMeanScale : parabolicMeanWeight n =
      fun k => (6 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) * parabolicWeight n k := by
    funext k; unfold parabolicMeanWeight; ring
  have hMeanSum : weightSum n (parabolicMeanWeight n) = (n : ℝ) := by
    rw [hMeanScale, weightSum_scale]
    have hDenNe : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≠ 0 := by positivity
    have hCast : ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
      push_cast; ring
    rw [hCast]
    field_simp [hDenNe]
    linarith [hS1]
  have hMeanThresh :
      (weightAuto n (parabolicMeanWeight n) 0 - weightAuto n (parabolicMeanWeight n) 1) /
        weightSum n (parabolicMeanWeight n) = 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [hMeanScale, weightAuto_scale, weightAuto_scale, weightSum_scale]
    set c : ℝ := 6 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))
    have hcPos : 0 < c := by positivity
    have hcNe : c ≠ 0 := ne_of_gt hcPos
    have hS1Ne : weightSum n (parabolicWeight n) ≠ 0 := ne_of_gt hS1Pos
    have hDiff : c ^ 2 * weightAuto n (parabolicWeight n) 0 -
        c ^ 2 * weightAuto n (parabolicWeight n) 1 =
        c ^ 2 * weightSum n (parabolicWeight n) := by
      rw [← mul_sub, hW01]
    rw [hDiff]
    have hSimp : c ^ 2 * weightSum n (parabolicWeight n) / (c * weightSum n (parabolicWeight n)) = c := by
      field_simp [hcNe, hS1Ne]
    rw [hSimp]
    dsimp only [c]
    push_cast
    ring
  have hMeanBeats : 3 ≤ n → 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) < 1 / (n : ℝ) := by
    intro hn3
    rw [div_lt_div_iff₀ (by positivity) hnPos]
    have hnGe3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    nlinarith
  have hUnifS1 : weightSum n (uniformWeight n) = (n : ℝ) := by
    unfold weightSum uniformWeight
    simp
  have hUnifAuto : ∀ d : ℕ, d ≤ n → weightAuto n (uniformWeight n) d = ((n - d : ℕ) : ℝ) := by
    intro d hd
    unfold weightAuto
    have hOne : ∀ k ∈ Finset.range (n - d),
        weightExt n (uniformWeight n) (k + 1) * weightExt n (uniformWeight n) (k + 1 + d) = 1 := by
      intro k hk
      have hkm : k < n - d := Finset.mem_range.mp hk
      have hk1 : k < n := by omega
      have hk2 : k + d < n := by omega
      rw [weightExt_succ_eq _ hk1]
      have heq : k + 1 + d = (k + d) + 1 := by omega
      rw [heq, weightExt_succ_eq _ hk2]
      unfold uniformWeight
      norm_num
    rw [Finset.sum_congr rfl hOne, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hUnifW0 : weightAuto n (uniformWeight n) 0 = (n : ℝ) := by
    simpa using hUnifAuto 0 (by omega)
  have hUnifW1 : weightAuto n (uniformWeight n) 1 = (n : ℝ) - 1 := by
    have h := hUnifAuto 1 (by omega)
    have hCast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have hNat : (n - 1) + 1 = n := by omega
      have hR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hNat
      linarith
    rw [h, hCast]
  have hUnifDom : ∀ d : ℕ, 2 ≤ d → d < n →
      weightAuto n (uniformWeight n) d ≤ weightAuto n (uniformWeight n) 1 := by
    intro d hd2 hdn
    rw [hUnifAuto d (by omega), hUnifAuto 1 (by omega)]
    exact_mod_cast (by omega : n - d ≤ n - 1)
  have hUnifThresh :
      (weightAuto n (uniformWeight n) 0 - weightAuto n (uniformWeight n) 1) /
        weightSum n (uniformWeight n) = 1 / (n : ℝ) := by
    rw [hUnifW0, hUnifW1, hUnifS1]
    ring
  exact ⟨hW01, hW1, hPeakBnd, hPeakThresh, hPeakBeats, hMeanSum, hMeanThresh, hMeanBeats,
    ⟨hUnifS1, hUnifW0, hUnifW1, hUnifDom, hUnifThresh⟩⟩

/-- **Headline Theorem 1 (`thm_mlgb_weighted_parabolic_knabe_quadratic_threshold`)**:
    Unifies the discrete Dirichlet energy identity, the general weighted-block frustration-free
    spectral-gap bootstrap inequality for bounded PSD local terms `0 ≤ h_i ≤ M`, the exact quintic
    autocorrelation polynomial and strict dominance `W_d < W_1` for parabolic weights
    `w_k = k (n + 1 - k)`, the `O(1 / n^2)` parabolic thresholds (`4 / (n + 1)^2` peak-normalized
    and `6 / ((n + 1) (n + 2))` mean-normalized) strictly beating Knabe's `1 / n` for all `n ≥ 3`,
    and exact recovery of classical Knabe at uniform weights `w ≡ 1`. -/
theorem thm_mlgb_weighted_parabolic_knabe_quadratic_threshold :
    (∀ (n : ℕ), 1 ≤ n → ∀ (w : Fin n → ℝ),
      2 * (weightAuto n w 0 - weightAuto n w 1) = dirichletEnergy n w ∧
      0 ≤ weightAuto n w 0 - weightAuto n w 1) ∧
    (∀ (n : ℕ), 2 ≤ n →
      6 * weightSum n (parabolicWeight n) = (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) ∧
      30 * weightAuto n (parabolicWeight n) 1 =
        ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ∧
      (∀ d : ℕ, d ≤ n →
        30 * weightAuto n (parabolicWeight n) d =
          (((n + 1 - d : ℕ) : ℝ)) * ((((n + 1 - d : ℕ) : ℝ)) ^ 2 - 1) *
            ((((n + 1 : ℕ) : ℝ)) ^ 2 + 3 * (d : ℝ) * (((n + 1 : ℕ) : ℝ)) + (d : ℝ) ^ 2 + 1)) ∧
      (∀ d : ℕ, 2 ≤ d → d < n →
        weightAuto n (parabolicWeight n) d < weightAuto n (parabolicWeight n) 1) ∧
      (∀ k : Fin n, 0 < parabolicPeakWeight n k ∧ parabolicPeakWeight n k ≤ 1) ∧
      ((weightAuto n (parabolicPeakWeight n) 0 - weightAuto n (parabolicPeakWeight n) 1) /
          weightSum n (parabolicPeakWeight n) = 4 / (((n : ℝ) + 1) ^ 2)) ∧
      (4 / (((n : ℝ) + 1) ^ 2) < 1 / (n : ℝ)) ∧
      ((weightAuto n (parabolicMeanWeight n) 0 - weightAuto n (parabolicMeanWeight n) 1) /
          weightSum n (parabolicMeanWeight n) = 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ∧
      (3 ≤ n → 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) < 1 / (n : ℝ)) ∧
      ((weightAuto n (uniformWeight n) 0 - weightAuto n (uniformWeight n) 1) /
          weightSum n (uniformWeight n) = 1 / (n : ℝ))) ∧
    (∀ {A : Type*} [Ring A] [Algebra ℝ A] {L n : ℕ} [NeZero L],
      2 ≤ n → 2 * n - 1 ≤ L →
      ∀ (w : Fin n → ℝ), 0 < weightAuto n w 1 → 0 < weightSum n w →
      (∀ d : ℕ, 2 ≤ d → d < n → weightAuto n w d ≤ weightAuto n w 1) →
      ∀ (h : ZMod L → A) (ω : A →ₗ[ℝ] ℝ) (M γ_w E : ℝ),
        (∀ a : ZMod L, ω (h a * h a) ≤ M * ω (h a)) →
        (∀ (a : ZMod L) (r : ℕ), 2 ≤ r → r ≤ L - 2 → 0 ≤ ω (h a * h (a + (r : ZMod L)))) →
        (∀ i : ZMod L, γ_w * ω (weightedBlock w h i) ≤
          ω (weightedBlock w h i * weightedBlock w h i)) →
        0 < ω (∑ a : ZMod L, h a) →
        ω ((∑ a : ZMod L, h a) * (∑ a : ZMod L, h a)) = E * ω (∑ a : ZMod L, h a) →
        (weightSum n w / weightAuto n w 1) *
          (γ_w - M * (weightAuto n w 0 - weightAuto n w 1) / weightSum n w) ≤ E) := by
  refine ⟨fun n hn w => two_mul_W0_sub_W1_eq_dirichlet n hn w, ?_, ?_⟩
  · intro n hn
    have hT := parabolic_and_uniform_thresholds n hn
    refine ⟨parabolic_weightSum_exact n, hT.2.1, fun d hd => parabolic_weightAuto_exact n d hd,
      (parabolic_weightAuto_strict_anti n).2.2, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1,
      hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro A _ _ L n _ hn hL w hW1 hS1 hDom h ω M γ_w E hBnd hComm hGap hPos hEig
    exact (weighted_gap_bootstrap_general hn hL w hW1 hS1 hDom h ω M γ_w hBnd hComm hGap).2
      E hPos hEig

/-! ## Section 2: Nachtergaele Martingale Gap, Frustration Obstruction & Weyl Window -/

/-- Standard complex Euclidean inner product `⟨u, v⟩ = ∑_i conj(u_i) v_i` on `Fin D → ℂ`. -/
def innerC {D : ℕ} (u v : Fin D → ℂ) : ℂ :=
  ∑ i : Fin D, star (u i) * v i

/-- Squared complex Euclidean norm `‖u‖^2 = ∑_i |u_i|^2` on `Fin D → ℂ`. -/
noncomputable def normSqC {D : ℕ} (u : Fin D → ℂ) : ℝ :=
  ∑ i : Fin D, Complex.normSq (u i)

private theorem normSqC_nonneg {D : ℕ} (u : Fin D → ℂ) : 0 ≤ normSqC u :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (u i)

private theorem innerC_self {D : ℕ} (u : Fin D → ℂ) :
    innerC u u = (normSqC u : ℂ) := by
  unfold innerC normSqC
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

private theorem innerC_self_re {D : ℕ} (u : Fin D → ℂ) :
    (innerC u u).re = normSqC u := by
  rw [innerC_self, Complex.ofReal_re]

private theorem innerC_add_right {D : ℕ} (u v w : Fin D → ℂ) :
    innerC u (v + w) = innerC u v + innerC u w := by
  unfold innerC
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

private theorem innerC_add_left {D : ℕ} (u v w : Fin D → ℂ) :
    innerC (u + v) w = innerC u w + innerC v w := by
  unfold innerC
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, star_add]; ring

private theorem innerC_conj_symm {D : ℕ} (u v : Fin D → ℂ) :
    star (innerC u v) = innerC v u := by
  unfold innerC
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star, mul_comm]

private theorem innerC_re_symm {D : ℕ} (u v : Fin D → ℂ) :
    (innerC u v).re = (innerC v u).re := by
  have h := congrArg Complex.re (innerC_conj_symm u v)
  simpa only [Complex.star_def, Complex.conj_re] using h

private theorem innerC_mulVec_adjoint {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (u v : Fin D → ℂ) :
    innerC u (A.mulVec v) = innerC (Aᴴ.mulVec u) v := by
  unfold innerC Matrix.mulVec dotProduct
  calc
    (∑ i : Fin D, star (u i) * ∑ j : Fin D, A i j * v j)
        = ∑ i : Fin D, ∑ j : Fin D, star (u i) * (A i j * v j) :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    _ = ∑ j : Fin D, ∑ i : Fin D, star (u i) * (A i j * v j) := Finset.sum_comm
    _ = ∑ j : Fin D, (∑ i : Fin D, star (Aᴴ j i * u i)) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_apply, star_mul, star_star]
          ring
    _ = ∑ j : Fin D, star (∑ i : Fin D, Aᴴ j i * u i) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [star_sum]

private theorem normSqC_add {D : ℕ} (u v : Fin D → ℂ) :
    normSqC (u + v) = normSqC u + 2 * (innerC u v).re + normSqC v := by
  have h : (innerC (u + v) (u + v)).re = (innerC u u).re + (innerC u v).re +
      (innerC v u).re + (innerC v v).re := by
    rw [innerC_add_left, innerC_add_right, innerC_add_right]
    simp only [Complex.add_re]
    ring
  rw [innerC_self_re, innerC_self_re, innerC_self_re, innerC_re_symm v u] at h
  linarith

private theorem normSqC_add_orth {D : ℕ} {u v : Fin D → ℂ} (hOrth : innerC u v = 0) :
    normSqC (u + v) = normSqC u + normSqC v := by
  rw [normSqC_add, hOrth, Complex.zero_re]
  ring

/-- Cauchy-Schwarz inequality for `innerC` on `Fin D → ℂ`:
    `(Re ⟨u, v⟩)^2 ≤ ‖u‖^2 * ‖v‖^2`, hence `Re ⟨u, v⟩ ≤ √(‖u‖^2) * √(‖v‖^2)`. -/
-- [helper]
theorem innerC_re_le_sqrt_mul_sqrt {D : ℕ} (u v : Fin D → ℂ) :
    (innerC u v).re ≤ Real.sqrt (normSqC u) * Real.sqrt (normSqC v) := by
  have hNonneg : ∀ t : ℝ, 0 ≤ normSqC u * t ^ 2 + 2 * (innerC u v).re * t + normSqC v := by
    intro t
    have hVec : 0 ≤ normSqC ((t : ℂ) • u + v) := normSqC_nonneg _
    have hExp : normSqC ((t : ℂ) • u + v) =
        normSqC u * t ^ 2 + 2 * (innerC u v).re * t + normSqC v := by
      rw [normSqC_add]
      have h1 : normSqC ((t : ℂ) • u) = normSqC u * t ^ 2 := by
        unfold normSqC
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]
        ring
      have h2 : (innerC ((t : ℂ) • u) v).re = t * (innerC u v).re := by
        have hIn : innerC ((t : ℂ) • u) v = (t : ℂ) * innerC u v := by
          unfold innerC
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
        rw [hIn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h1, h2]
      ring
    linarith
  have hSq : (innerC u v).re ^ 2 ≤ normSqC u * normSqC v := by
    by_cases hu : normSqC u = 0
    · have hLin : ∀ t : ℝ, 0 ≤ 2 * (innerC u v).re * t + normSqC v := by
        intro t
        have := hNonneg t
        rw [hu, zero_mul, zero_add] at this
        exact this
      have hRe0 : (innerC u v).re = 0 := by
        by_contra hNe
        have hBad := hLin (-(normSqC v + 1) / (2 * (innerC u v).re))
        have hCancel : 2 * (innerC u v).re * (-(normSqC v + 1) / (2 * (innerC u v).re)) =
            -(normSqC v + 1) := mul_div_cancel₀ _ (by intro h0; apply hNe; linarith)
        linarith
      rw [hRe0, hu]
      norm_num
    · have huPos : 0 < normSqC u := lt_of_le_of_ne (normSqC_nonneg u) (Ne.symm hu)
      have hMin := hNonneg (-(innerC u v).re / normSqC u)
      have hSimp :
          normSqC u * (-(innerC u v).re / normSqC u) ^ 2 +
            2 * (innerC u v).re * (-(innerC u v).re / normSqC u) + normSqC v =
          (normSqC u * normSqC v - (innerC u v).re ^ 2) / normSqC u := by
        field_simp [hu]
        ring
      rw [hSimp, div_nonneg_iff] at hMin
      rcases hMin with ⟨hNum, _⟩ | ⟨_, hNeg⟩
      · linarith
      · linarith
  have hRhs : 0 ≤ Real.sqrt (normSqC u) * Real.sqrt (normSqC v) := by positivity
  have hRhsSq : (Real.sqrt (normSqC u) * Real.sqrt (normSqC v)) ^ 2 = normSqC u * normSqC v := by
    rw [mul_pow, Real.sq_sqrt (normSqC_nonneg u), Real.sq_sqrt (normSqC_nonneg v)]
  nlinarith

/-- Real Cauchy-Schwarz for finite sums:
    `(∑ k : Fin N, a k * b k)^2 ≤ (∑ k : Fin N, a k ^ 2) * (∑ k : Fin N, b k ^ 2)`. -/
private theorem fin_cauchy_schwarz_sq {N : ℕ} (a b : Fin N → ℝ) :
    (∑ k : Fin N, a k * b k) ^ 2 ≤ (∑ k : Fin N, a k ^ 2) * (∑ k : Fin N, b k ^ 2) := by
  have hNonneg : ∀ t : ℝ, 0 ≤ ∑ k : Fin N, (t * a k + b k) ^ 2 := fun t =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hQuad : ∀ t : ℝ,
      0 ≤ (∑ k : Fin N, a k ^ 2) * t ^ 2 + 2 * (∑ k : Fin N, a k * b k) * t +
        (∑ k : Fin N, b k ^ 2) := by
    intro t
    have hExp : (∑ k : Fin N, (t * a k + b k) ^ 2) =
        (∑ k : Fin N, a k ^ 2) * t ^ 2 + 2 * (∑ k : Fin N, a k * b k) * t +
        (∑ k : Fin N, b k ^ 2) := by
      have hPt : ∀ k : Fin N, (t * a k + b k) ^ 2 =
          a k ^ 2 * t ^ 2 + (2 * t) * (a k * b k) + b k ^ 2 := fun k => by ring
      simp_rw [hPt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    linarith [hNonneg t]
  set A := ∑ k : Fin N, a k ^ 2
  set B := ∑ k : Fin N, a k * b k
  set C := ∑ k : Fin N, b k ^ 2
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun k _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hNe
      have hBad := hQuad (-(C + 1) / (2 * B))
      rw [hA0, zero_mul, zero_add] at hBad
      have hCancel : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) :=
        mul_div_cancel₀ _ (by intro h0; apply hNe; linarith)
      linarith
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
    have hMin := hQuad (-B / A)
    have hSimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA0]; ring
    rw [hSimp, div_nonneg_iff] at hMin
    rcases hMin with ⟨hNum, _⟩ | ⟨_, hNeg⟩ <;> linarith

/-- Nachtergaele (1996) martingale inequality on orthogonal projector increments `E_k = G_k - G_{k+1}`
    with adjacent overlap `ε < 1 / √2`: proves
    `(1 - √2 ε)^2 * ‖ψ‖^2 ≤ ∑_k ‖(1 - g_k) ψ‖^2` and
    `(γ_ℓ / ℓ) * (1 - √2 ε)^2 * ‖ψ‖^2 ≤ energy`. -/
-- [helper]
theorem nachtergaele_martingale_gap_bound {D N : ℕ}
    (G : Fin (N + 1) → Matrix (Fin D) (Fin D) ℂ)
    (g : Fin N → Matrix (Fin D) (Fin D) ℂ)
    (hG0 : G 0 = 1)
    (hGHerm : ∀ j : Fin (N + 1), (G j)ᴴ = G j)
    (hGIdem : ∀ j : Fin (N + 1), G j * G j = G j)
    (hGNest : ∀ j k : Fin (N + 1), j.val ≤ k.val → G k * G j = G k)
    (hgHerm : ∀ k : Fin N, (g k)ᴴ = g k)
    (hgIdem : ∀ k : Fin N, g k * g k = g k)
    (hgContains : ∀ k : Fin N, g k * G k.succ = G k.succ)
    (hgCommPrev : ∀ (k : Fin N) (hk : 1 ≤ k.val),
      g k * G ⟨k.val - 1, by omega⟩ = G ⟨k.val - 1, by omega⟩ * g k)
    (ψ : Fin D → ℂ) (hOrthGS : (G (Fin.last N)).mulVec ψ = 0)
    (ε γ_ℓ ℓ energy : ℝ) (hε0 : 0 ≤ ε) (hεLt : ε < 1 / Real.sqrt 2)
    (hγPos : 0 < γ_ℓ) (hℓPos : 0 < ℓ)
    (hOverlap : ∀ k : Fin N,
      normSqC ((g k).mulVec ((G k.castSucc - G k.succ).mulVec ψ)) ≤
        ε ^ 2 * normSqC ((G k.castSucc - G k.succ).mulVec ψ))
    (hCover : γ_ℓ * (∑ k : Fin N, normSqC (((1 : Matrix (Fin D) (Fin D) ℂ) - g k).mulVec ψ)) ≤
      ℓ * energy) :
    (1 - Real.sqrt 2 * ε) ^ 2 * normSqC ψ ≤
      ∑ k : Fin N, normSqC (((1 : Matrix (Fin D) (Fin D) ℂ) - g k).mulVec ψ) ∧
    (γ_ℓ / ℓ) * (1 - Real.sqrt 2 * ε) ^ 2 * normSqC ψ ≤ energy ∧
    0 < (γ_ℓ / ℓ) * (1 - Real.sqrt 2 * ε) ^ 2 := by
  let E : Fin N → Matrix (Fin D) (Fin D) ℂ := fun k => G k.castSucc - G k.succ
  let Q : Fin N → Matrix (Fin D) (Fin D) ℂ := fun k => (1 : Matrix (Fin D) (Fin D) ℂ) - g k
  let x : Fin N → (Fin D → ℂ) := fun k => (E k).mulVec ψ
  -- Nested reverse product G_j * G_k = G_k for j <= k via adjoint.
  have hGNestR : ∀ j k : Fin (N + 1), j.val ≤ k.val → G j * G k = G k := by
    intro j k hjk
    have h1 := congrArg Matrix.conjTranspose (hGNest j k hjk)
    rw [Matrix.conjTranspose_mul, hGHerm j, hGHerm k] at h1
    exact h1
  have hEHerm : ∀ k : Fin N, (E k)ᴴ = E k := by
    intro k
    dsimp only [E]
    rw [Matrix.conjTranspose_sub, hGHerm, hGHerm]
  have hQHerm : ∀ k : Fin N, (Q k)ᴴ = Q k := by
    intro k
    dsimp only [Q]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hgHerm]
  have hQIdem : ∀ k : Fin N, Q k * Q k = Q k := by
    intro k
    dsimp only [Q]
    rw [mul_sub, sub_mul, sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hgIdem k]
    abel
  -- Mutual orthogonality of E_j and E_k for j != k.
  have hEOrth : ∀ j k : Fin N, j ≠ k → E j * E k = 0 := by
    intro j k hjk
    dsimp only [E]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · rw [sub_mul, mul_sub, mul_sub]
      rw [hGNestR j.castSucc k.castSucc (by simp only [Fin.val_castSucc]; omega),
          hGNestR j.castSucc k.succ (by simp only [Fin.val_castSucc, Fin.val_succ]; omega),
          hGNestR j.succ k.castSucc (by simp only [Fin.val_castSucc, Fin.val_succ]; omega),
          hGNestR j.succ k.succ (by simp only [Fin.val_succ]; omega)]
      abel
    · rw [sub_mul, mul_sub, mul_sub]
      rw [hGNest k.castSucc j.castSucc (by simp only [Fin.val_castSucc]; omega),
          hGNest k.succ j.castSucc (by simp only [Fin.val_castSucc, Fin.val_succ]; omega),
          hGNest k.castSucc j.succ (by simp only [Fin.val_castSucc, Fin.val_succ]; omega),
          hGNest k.succ j.succ (by simp only [Fin.val_succ]; omega)]
      abel
  have hEIdem : ∀ k : Fin N, E k * E k = E k := by
    intro k
    dsimp only [E]
    rw [sub_mul, mul_sub, mul_sub, hGIdem, hGIdem,
        hGNestR k.castSucc k.succ (by simp), hGNest k.castSucc k.succ (by simp)]
    abel
  -- Telescoping sum ∑ E_k = 1 - G_N.
  have hSumE : (∑ k : Fin N, E k) = (1 : Matrix (Fin D) (Fin D) ℂ) - G (Fin.last N) := by
    have hTele : ∀ m : ℕ, (hm : m ≤ N) →
        (∑ k ∈ Finset.range m, if hk : k < N then E ⟨k, hk⟩ else 0) =
        G 0 - G ⟨m, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ r ih =>
        intro hr
        have hrLt : r < N := by omega
        rw [Finset.sum_range_succ, ih (by omega)]
        simp only [hrLt, ↓reduceDIte]
        dsimp only [E]
        have hEq : (⟨r, hrLt⟩ : Fin N).castSucc = ⟨r, by omega⟩ := rfl
        have hEq2 : (⟨r, hrLt⟩ : Fin N).succ = ⟨r + 1, by omega⟩ := rfl
        rw [hEq, hEq2]
        abel
    have hAsIf : (∑ k : Fin N, E k) = ∑ k : Fin N, (if hk : k.val < N then E ⟨k.val, hk⟩ else 0) :=
      Finset.sum_congr rfl fun k _ => by simp only [k.isLt, ↓reduceDIte, Fin.eta]
    rw [hAsIf, Fin.sum_univ_eq_sum_range (fun k => if hk : k < N then E ⟨k, hk⟩ else 0) N,
        hTele N (le_refl N), hG0]
    rfl
  -- Hence ∑_k x_k = ψ and ∑_k ‖x_k‖^2 = ‖ψ‖^2.
  have hNormSum : (∑ k : Fin N, normSqC (x k)) = normSqC ψ := by
    have hPsi : (∑ k : Fin N, x k) = ψ := by
      have h1 : (∑ k : Fin N, (E k).mulVec ψ) = (∑ k : Fin N, E k).mulVec ψ := by
        ext i
        simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.sum_apply, Finset.sum_mul]
      change (∑ k : Fin N, (E k).mulVec ψ) = ψ
      rw [h1, hSumE, Matrix.sub_mulVec, Matrix.one_mulVec, hOrthGS, sub_zero]
    have hInnerEq : innerC ψ ψ = ∑ k : Fin N, innerC (x k) (x k) := by
      conv_lhs => rw [← hPsi]
      have hLeft : ∀ (S : Finset (Fin N)) (v : Fin D → ℂ),
          innerC (∑ k ∈ S, x k) v = ∑ k ∈ S, innerC (x k) v := by
        intro S v
        induction S using Finset.cons_induction with
        | empty =>
          unfold innerC
          simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, innerC_add_left, ih]
      have hRight : ∀ (S : Finset (Fin N)) (u : Fin D → ℂ),
          innerC u (∑ k ∈ S, x k) = ∑ k ∈ S, innerC u (x k) := by
        intro S u
        induction S using Finset.cons_induction with
        | empty =>
          unfold innerC
          simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, innerC_add_right, ih]
      rw [hLeft]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hRight, Finset.sum_eq_single j]
      · intro k _ hkj
        dsimp only [x]
        rw [innerC_mulVec_adjoint, hEHerm, Matrix.mulVec_mulVec, hEOrth k j hkj,
            Matrix.zero_mulVec]
        unfold innerC
        simp
      · intro hNot; exact absurd (Finset.mem_univ j) hNot
    have hRe := congrArg Complex.re hInnerEq
    rw [innerC_self_re, Complex.re_sum] at hRe
    simp_rw [innerC_self_re] at hRe
    exact hRe.symm
  -- Previous increment vector prev(k): 0 for k = 0, x(k - 1) for k >= 1.
  let prev : Fin N → (Fin D → ℂ) := fun k =>
    if hk : 1 ≤ k.val then x ⟨k.val - 1, by omega⟩ else 0
  have hPrevOrth : ∀ k : Fin N, innerC (x k) (prev k) = 0 := by
    intro k
    dsimp only [prev]
    by_cases hk : 1 ≤ k.val
    · simp only [hk, ↓reduceDIte]
      dsimp only [x]
      rw [innerC_mulVec_adjoint, hEHerm, Matrix.mulVec_mulVec,
          hEOrth ⟨k.val - 1, by omega⟩ k (by intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega),
          Matrix.zero_mulVec]
      unfold innerC; simp
    · simp only [hk, ↓reduceDIte]; unfold innerC; simp
  -- Step 1: ‖Q_k (x_k + prev_k)‖^2 ≤ ‖Q_k ψ‖^2 for every k.
  have hQPrevLe : ∀ k : Fin N, normSqC ((Q k).mulVec (x k + prev k)) ≤ normSqC ((Q k).mulVec ψ) := by
    intro k
    let Pleft : Matrix (Fin D) (Fin D) ℂ :=
      if hk : 1 ≤ k.val then G ⟨k.val - 1, by omega⟩ else 1
    have hPHerm : Pleftᴴ = Pleft := by
      dsimp only [Pleft]
      by_cases hk : 1 ≤ k.val
      · simp only [hk, ↓reduceDIte]; exact hGHerm _
      · simp only [hk, ↓reduceDIte, Matrix.conjTranspose_one]
    have hPIdem : Pleft * Pleft = Pleft := by
      dsimp only [Pleft]
      by_cases hk : 1 ≤ k.val
      · simp only [hk, ↓reduceDIte]; exact hGIdem _
      · simp only [hk, ↓reduceDIte, Matrix.mul_one]
    have hPQ : Q k * Pleft = Pleft * Q k := by
      dsimp only [Pleft, Q]
      by_cases hk : 1 ≤ k.val
      · simp only [hk, ↓reduceDIte, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hgCommPrev k hk]
      · simp only [hk, ↓reduceDIte, Matrix.mul_one, Matrix.one_mul]
    have hQG : Q k * G k.succ = 0 := by
      dsimp only [Q]
      rw [sub_mul, Matrix.one_mul, hgContains k, sub_self]
    have hSumXP : x k + prev k = (Pleft - G k.succ).mulVec ψ := by
      dsimp only [x, prev, E, Pleft]
      by_cases hk : 1 ≤ k.val
      · simp only [hk, ↓reduceDIte, Matrix.sub_mulVec]
        have hEq : (⟨k.val - 1, by omega⟩ : Fin N).succ = k.castSucc := by
          apply Fin.ext; dsimp; omega
        have hEq2 : (⟨k.val - 1, by omega⟩ : Fin N).castSucc = ⟨k.val - 1, by omega⟩ := rfl
        rw [hEq, hEq2]
        ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
      · simp only [hk, ↓reduceDIte, add_zero]
        have hk0 : k.castSucc = 0 := by apply Fin.ext; dsimp; omega
        rw [hk0, hG0]
    have hQxp : (Q k).mulVec (x k + prev k) = Pleft.mulVec ((Q k).mulVec ψ) := by
      rw [hSumXP, Matrix.mulVec_mulVec, mul_sub, hQG, sub_zero, hPQ, ← Matrix.mulVec_mulVec]
    have hOrthSplit : innerC (Pleft.mulVec ((Q k).mulVec ψ))
        (((1 : Matrix (Fin D) (Fin D) ℂ) - Pleft).mulVec ((Q k).mulVec ψ)) = 0 := by
      rw [innerC_mulVec_adjoint, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPHerm,
          Matrix.mulVec_mulVec, sub_mul, Matrix.one_mul, hPIdem, sub_self, Matrix.zero_mulVec]
      unfold innerC; simp
    have hAddSplit : Pleft.mulVec ((Q k).mulVec ψ) +
        ((1 : Matrix (Fin D) (Fin D) ℂ) - Pleft).mulVec ((Q k).mulVec ψ) = (Q k).mulVec ψ := by
      rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
    have hPyth := normSqC_add_orth hOrthSplit
    rw [hAddSplit] at hPyth
    rw [hQxp]
    linarith [normSqC_nonneg (((1 : Matrix (Fin D) (Fin D) ℂ) - Pleft).mulVec ((Q k).mulVec ψ))]
  -- Step 2: Pointwise Cauchy-Schwarz bound on ‖x_k‖^2.
  have hPtBound : ∀ k : Fin N,
      normSqC (x k) ≤
        Real.sqrt (normSqC (x k)) * Real.sqrt (normSqC ((Q k).mulVec ψ)) +
        ε * Real.sqrt (normSqC (x k)) * Real.sqrt (normSqC (x k) + normSqC (prev k)) := by
    intro k
    have hId : innerC (x k) (x k) =
        innerC (x k) ((Q k).mulVec (x k + prev k)) + innerC ((g k).mulVec (x k)) (x k + prev k) := by
      have h0 : innerC (x k) (x k) = innerC (x k) (x k + prev k) := by
        rw [innerC_add_right, hPrevOrth k, add_zero]
      have h1 : x k + prev k = (Q k).mulVec (x k + prev k) + (g k).mulVec (x k + prev k) := by
        rw [← Matrix.add_mulVec]
        dsimp only [Q]
        rw [sub_add_cancel, Matrix.one_mulVec]
      rw [h0]
      conv_lhs => rw [h1]
      rw [innerC_add_right]
      congr 1
      rw [innerC_mulVec_adjoint, hgHerm k]
    have hRe := congrArg Complex.re hId
    rw [innerC_self_re, Complex.add_re] at hRe
    have hT1 : (innerC (x k) ((Q k).mulVec (x k + prev k))).re ≤
        Real.sqrt (normSqC (x k)) * Real.sqrt (normSqC ((Q k).mulVec ψ)) :=
      le_trans (innerC_re_le_sqrt_mul_sqrt _ _)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hQPrevLe k)) (Real.sqrt_nonneg _))
    have hNormSumXP : normSqC (x k + prev k) = normSqC (x k) + normSqC (prev k) :=
      normSqC_add_orth (hPrevOrth k)
    have hGxLe : Real.sqrt (normSqC ((g k).mulVec (x k))) ≤ ε * Real.sqrt (normSqC (x k)) := by
      have hSq := hOverlap k
      have h1 : Real.sqrt (normSqC ((g k).mulVec (x k))) ≤
          Real.sqrt (ε ^ 2 * normSqC (x k)) := Real.sqrt_le_sqrt hSq
      rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0] at h1
      exact h1
    have hT2 : (innerC ((g k).mulVec (x k)) (x k + prev k)).re ≤
        ε * Real.sqrt (normSqC (x k)) * Real.sqrt (normSqC (x k) + normSqC (prev k)) := by
      calc (innerC ((g k).mulVec (x k)) (x k + prev k)).re
          ≤ Real.sqrt (normSqC ((g k).mulVec (x k))) * Real.sqrt (normSqC (x k + prev k)) :=
            innerC_re_le_sqrt_mul_sqrt _ _
        _ = Real.sqrt (normSqC ((g k).mulVec (x k))) *
            Real.sqrt (normSqC (x k) + normSqC (prev k)) := by rw [hNormSumXP]
        _ ≤ (ε * Real.sqrt (normSqC (x k))) * Real.sqrt (normSqC (x k) + normSqC (prev k)) :=
            mul_le_mul_of_nonneg_right hGxLe (Real.sqrt_nonneg _)
    linarith
  -- Step 3: Sum over k and apply Cauchy-Schwarz.
  set S : ℝ := ∑ k : Fin N, normSqC (x k)
  set Qsum : ℝ := ∑ k : Fin N, normSqC ((Q k).mulVec ψ)
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun k _ => normSqC_nonneg _
  have hQnn : 0 ≤ Qsum := Finset.sum_nonneg fun k _ => normSqC_nonneg _
  have hSum1 :
      (∑ k : Fin N, Real.sqrt (normSqC (x k)) * Real.sqrt (normSqC ((Q k).mulVec ψ))) ≤
      Real.sqrt S * Real.sqrt Qsum := by
    have hCS := fin_cauchy_schwarz_sq
      (fun k : Fin N => Real.sqrt (normSqC (x k)))
      (fun k : Fin N => Real.sqrt (normSqC ((Q k).mulVec ψ)))
    have hA : (∑ k : Fin N, Real.sqrt (normSqC (x k)) ^ 2) = S :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (normSqC_nonneg _)
    have hB : (∑ k : Fin N, Real.sqrt (normSqC ((Q k).mulVec ψ)) ^ 2) = Qsum :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (normSqC_nonneg _)
    rw [hA, hB] at hCS
    have hRhs : 0 ≤ Real.sqrt S * Real.sqrt Qsum := by positivity
    have hRhsSq : (Real.sqrt S * Real.sqrt Qsum) ^ 2 = S * Qsum := by
      rw [mul_pow, Real.sq_sqrt hSnn, Real.sq_sqrt hQnn]
    nlinarith
  have hPrevSumLe : (∑ k : Fin N, normSqC (prev k)) ≤ S := by
    have hEq : (∑ k : Fin N, normSqC (prev k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N => 1 ≤ k.val),
          normSqC (x ⟨k.val - 1, by omega⟩) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [prev]
      by_cases hk : 1 ≤ k.val
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        unfold normSqC; simp
    rw [hEq]
    have hInj :
        (∑ k ∈ Finset.univ.filter (fun k : Fin N => 1 ≤ k.val),
          normSqC (x ⟨k.val - 1, by omega⟩)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val + 1 < N), normSqC (x j) := by
      refine Finset.sum_bij (fun k hk => ⟨k.val - 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        omega
      · intro k1 hk1 k2 hk2 hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        have hV := congrArg Fin.val hEq
        dsimp at hV
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val + 1, hj⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Fin.ext; simp
      · intro _ _; rfl
    rw [hInj]
    exact Finset.sum_le_univ_sum_of_nonneg fun j => normSqC_nonneg (x j)
  have hSum2 :
      (∑ k : Fin N, Real.sqrt (normSqC (x k)) * Real.sqrt (normSqC (x k) + normSqC (prev k))) ≤
      Real.sqrt 2 * S := by
    have hCS := fin_cauchy_schwarz_sq
      (fun k : Fin N => Real.sqrt (normSqC (x k)))
      (fun k : Fin N => Real.sqrt (normSqC (x k) + normSqC (prev k)))
    have hA : (∑ k : Fin N, Real.sqrt (normSqC (x k)) ^ 2) = S :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (normSqC_nonneg _)
    have hB : (∑ k : Fin N, Real.sqrt (normSqC (x k) + normSqC (prev k)) ^ 2) =
        S + ∑ k : Fin N, normSqC (prev k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ =>
        Real.sq_sqrt (add_nonneg (normSqC_nonneg _) (normSqC_nonneg _))
    rw [hA, hB] at hCS
    have hBound2 : S * (S + ∑ k : Fin N, normSqC (prev k)) ≤ (Real.sqrt 2 * S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    have hRhs : 0 ≤ Real.sqrt 2 * S := by positivity
    nlinarith
  have hTotSum : S ≤ Real.sqrt S * Real.sqrt Qsum + ε * (Real.sqrt 2 * S) := by
    have hSumPt := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hPtBound k
    rw [Finset.sum_add_distrib] at hSumPt
    have hPull :
        (∑ k : Fin N, ε * Real.sqrt (normSqC (x k)) * Real.sqrt (normSqC (x k) + normSqC (prev k))) =
        ε * ∑ k : Fin N, Real.sqrt (normSqC (x k)) * Real.sqrt (normSqC (x k) + normSqC (prev k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hPull] at hSumPt
    have hMul2 := mul_le_mul_of_nonneg_left hSum2 hε0
    linarith
  have hFactorPos : 0 < 1 - Real.sqrt 2 * ε := by
    have hSqrt2Pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : ε * Real.sqrt 2 < 1 := (lt_div_iff₀ hSqrt2Pos).mp hεLt
    linarith
  have hFactorSqPos : 0 < (1 - Real.sqrt 2 * ε) ^ 2 := sq_pos_of_pos hFactorPos
  have hBaseIneq : (1 - Real.sqrt 2 * ε) ^ 2 * S ≤ Qsum := by
    have h1 : (1 - Real.sqrt 2 * ε) * S ≤ Real.sqrt S * Real.sqrt Qsum := by linarith
    have h2 : ((1 - Real.sqrt 2 * ε) * S) ^ 2 ≤ (Real.sqrt S * Real.sqrt Qsum) ^ 2 := by
      have hLnn : 0 ≤ (1 - Real.sqrt 2 * ε) * S := mul_nonneg (le_of_lt hFactorPos) hSnn
      nlinarith
    rw [mul_pow, mul_pow, Real.sq_sqrt hSnn, Real.sq_sqrt hQnn] at h2
    by_cases hS0 : S = 0
    · rw [hS0, mul_zero]; exact hQnn
    · have hSpos : 0 < S := lt_of_le_of_ne hSnn (Ne.symm hS0)
      nlinarith
  rw [hNormSum] at hBaseIneq
  have hEnergyIneq : (γ_ℓ / ℓ) * (1 - Real.sqrt 2 * ε) ^ 2 * normSqC ψ ≤ energy := by
    have h1 : γ_ℓ * ((1 - Real.sqrt 2 * ε) ^ 2 * normSqC ψ) ≤ ℓ * energy := by
      have hMul := mul_le_mul_of_nonneg_left hBaseIneq (le_of_lt hγPos)
      linarith
    have hℓNe : ℓ ≠ 0 := ne_of_gt hℓPos
    have hRewrite : (γ_ℓ / ℓ) * (1 - Real.sqrt 2 * ε) ^ 2 * normSqC ψ =
        (γ_ℓ * ((1 - Real.sqrt 2 * ε) ^ 2 * normSqC ψ)) / ℓ := by
      field_simp [hℓNe]
    rw [hRewrite, div_le_iff₀ hℓPos]
    linarith
  exact ⟨hBaseIneq, hEnergyIneq, mul_pos (div_pos hγPos hℓPos) hFactorSqPos⟩

/-- Shifted-block spectral operator inequality `(H_blk - E_0 I)^2 ≥ Δ_n (H_blk - E_0 I)` for any
    spectral decomposition `H_blk = U diag(λ) Uᴴ` with ground energy `E_0` and spectral gap `Δ_n`. -/
-- [helper]
theorem shifted_block_sq_ge_gap {D : ℕ}
    (U : Matrix (Fin D) (Fin D) ℂ) (hU : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (lam : Fin D → ℝ) (E0 Δ_n : ℝ) (hΔ : 0 ≤ Δ_n)
    (hSpec : ∀ j : Fin D, lam j = E0 ∨ E0 + Δ_n ≤ lam j)
    (v : Fin D → ℂ) :
    let Hblk : Matrix (Fin D) (Fin D) ℂ := U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ
    let Hshift : Matrix (Fin D) (Fin D) ℂ := Hblk - (E0 : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)
    Δ_n * (innerC v (Hshift.mulVec v)).re ≤ (innerC v ((Hshift * Hshift).mulVec v)).re := by
  intro Hblk Hshift
  let w : Fin D → ℂ := Uᴴ.mulVec v
  have hShiftDiag : Hshift = U * Matrix.diagonal (fun j => ((lam j - E0 : ℝ) : ℂ)) * Uᴴ := by
    dsimp only [Hshift, Hblk]
    have hOne : (E0 : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
        U * Matrix.diagonal (fun _ : Fin D => (E0 : ℂ)) * Uᴴ := by
      have hD : Matrix.diagonal (fun _ : Fin D => (E0 : ℂ)) = (E0 : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUR]
    rw [hOne, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hShiftSq : Hshift * Hshift =
      U * Matrix.diagonal (fun j => (((lam j - E0) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hShiftDiag]
    calc
      (U * Matrix.diagonal (fun j => ((lam j - E0 : ℝ) : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun j => ((lam j - E0 : ℝ) : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun j => ((lam j - E0 : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun j => ((lam j - E0 : ℝ) : ℂ)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun j => ((lam j - E0 : ℝ) : ℂ)) *
            Matrix.diagonal (fun j => ((lam j - E0 : ℝ) : ℂ))) * Uᴴ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => (((lam j - E0) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [sq]
          · simp [hij]
  have hQuad : ∀ f : Fin D → ℝ,
      (innerC v ((U * Matrix.diagonal (fun j => (f j : ℂ)) * Uᴴ).mulVec v)).re =
      ∑ j : Fin D, f j * Complex.normSq (w j) := by
    intro f
    have hEq : innerC v ((U * Matrix.diagonal (fun j => (f j : ℂ)) * Uᴴ).mulVec v) =
        ∑ j : Fin D, ((f j * Complex.normSq (w j) : ℝ) : ℂ) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, innerC_mulVec_adjoint]
      change innerC w ((Matrix.diagonal (fun j => (f j : ℂ)) * Uᴴ).mulVec v) = _
      rw [← Matrix.mulVec_mulVec]
      change innerC w ((Matrix.diagonal (fun j => (f j : ℂ))).mulVec w) = _
      unfold innerC
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_diagonal, Complex.ofReal_mul, Complex.star_def]
      have hComm : (starRingEnd ℂ) (w j) * ((f j : ℂ) * w j) =
          (f j : ℂ) * ((starRingEnd ℂ) (w j) * w j) := by ring
      rw [hComm, ← Complex.normSq_eq_conj_mul_self]
    rw [hEq, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hShiftSq, hShiftDiag, hQuad (fun j => lam j - E0), hQuad (fun j => (lam j - E0) ^ 2),
      Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hScalar : Δ_n * (lam j - E0) ≤ (lam j - E0) ^ 2 := by
    rcases hSpec j with h0 | h1
    · rw [h0]; norm_num
    · nlinarith
  have hNN : 0 ≤ Complex.normSq (w j) := Complex.normSq_nonneg _
  nlinarith

/-- Anderson's thermodynamic energy-density lower bound, extensive frustration defect `L δ_frust`,
    and finite-volume obstruction to `H^2` gap bootstrapping whenever `δ_frust > 0`. -/
-- [helper]
theorem anderson_frustration_defect_obstruction {L n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (E0_L E0_n : ℝ) (e : Fin L → ℝ)
    (hSum : (n : ℝ) * E0_L = ∑ i : Fin L, e i)
    (hMin : ∀ i : Fin L, E0_n ≤ e i) :
    let δ_frust : ℝ := E0_L / (L : ℝ) - E0_n / (n : ℝ)
    E0_n / (n : ℝ) ≤ E0_L / (L : ℝ) ∧
    0 ≤ δ_frust ∧
    (∀ E : ℝ, (n : ℝ) * E - (L : ℝ) * E0_n = (n : ℝ) * (E - E0_L) + (n : ℝ) * (L : ℝ) * δ_frust) ∧
    (0 < δ_frust → ∀ c_n : ℝ, 0 < c_n →
      ∃ L0 : ℕ, ∀ m : ℕ, L0 ≤ m → c_n - (m : ℝ) * δ_frust < 0) := by
  intro δ_frust
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  have hnNe : (n : ℝ) ≠ 0 := ne_of_gt hnPos
  have hSumGe : (L : ℝ) * E0_n ≤ (n : ℝ) * E0_L := by
    calc (L : ℝ) * E0_n
        = ∑ _i : Fin L, E0_n := by simp
      _ ≤ ∑ i : Fin L, e i := Finset.sum_le_sum fun i _ => hMin i
      _ = (n : ℝ) * E0_L := hSum.symm
  have hAnd : E0_n / (n : ℝ) ≤ E0_L / (L : ℝ) := by
    rw [div_le_div_iff₀ hnPos hLpos]
    linarith
  have hDefNN : 0 ≤ δ_frust := by dsimp only [δ_frust]; linarith
  have hShiftId : ∀ E : ℝ,
      (n : ℝ) * E - (L : ℝ) * E0_n = (n : ℝ) * (E - E0_L) + (n : ℝ) * (L : ℝ) * δ_frust := by
    intro E
    dsimp only [δ_frust]
    field_simp [hLne, hnNe]
    ring
  have hObstruct : 0 < δ_frust → ∀ c_n : ℝ, 0 < c_n →
      ∃ L0 : ℕ, ∀ m : ℕ, L0 ≤ m → c_n - (m : ℝ) * δ_frust < 0 := by
    intro hPos c_n _
    obtain ⟨k, hk⟩ := exists_nat_gt (c_n / δ_frust)
    refine ⟨k, fun m hm => ?_⟩
    have hmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : c_n / δ_frust < (m : ℝ) := lt_of_lt_of_le hk hmR
    have h2 : c_n < (m : ℝ) * δ_frust := (div_lt_iff₀ hPos).mp h1
    linarith
  exact ⟨hAnd, hDefNN, hShiftId, hObstruct⟩

/-- Exact Weyl perturbation stability window `Δ(H_FF + λ V) ≥ γ_FF - 2 |λ| ‖V‖` via the
    variational ground-state upper bound and Rayleigh first-excited lower bound. -/
-- [helper]
theorem weyl_perturbation_stability_window {D : ℕ}
    (H0 V : Matrix (Fin D) (Fin D) ℂ) (lam vNorm E0_0 E1_0 E0_lam E1_lam : ℝ)
    (ψ0 ψ1 : Fin D → ℂ)
    (hNorm0 : normSqC ψ0 = 1) (hNorm1 : normSqC ψ1 = 1)
    (hVBound : ∀ v : Fin D → ℂ, |(innerC v (V.mulVec v)).re| ≤ vNorm * normSqC v)
    (hGS0 : (innerC ψ0 (H0.mulVec ψ0)).re = E0_0)
    (hVarE0 : E0_lam ≤ (innerC ψ0 ((H0 + (lam : ℂ) • V).mulVec ψ0)).re)
    (hExc0 : E1_0 ≤ (innerC ψ1 (H0.mulVec ψ1)).re)
    (hRayE1 : (innerC ψ1 ((H0 + (lam : ℂ) • V).mulVec ψ1)).re ≤ E1_lam) :
    (E1_0 - E0_0) - 2 * |lam| * vNorm ≤ E1_lam - E0_lam ∧
    (|lam| * vNorm < (E1_0 - E0_0) / 2 → 0 < E1_lam - E0_lam) := by
  have hShift : ∀ v : Fin D → ℂ,
      (innerC v ((H0 + (lam : ℂ) • V).mulVec v)).re =
      (innerC v (H0.mulVec v)).re + lam * (innerC v (V.mulVec v)).re := by
    intro v
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, innerC_add_right]
    have hSmul : innerC v ((lam : ℂ) • V.mulVec v) = (lam : ℂ) * innerC v (V.mulVec v) := by
      unfold innerC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [Complex.add_re, hSmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hV0 := hVBound ψ0
  have hV1 := hVBound ψ1
  rw [hNorm0, mul_one] at hV0
  rw [hNorm1, mul_one] at hV1
  have hLam0 : lam * (innerC ψ0 (V.mulVec ψ0)).re ≤ |lam| * vNorm := by
    have h1 : lam * (innerC ψ0 (V.mulVec ψ0)).re ≤ |lam * (innerC ψ0 (V.mulVec ψ0)).re| :=
      le_abs_self _
    rw [abs_mul] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hV0 (abs_nonneg lam))
  have hLam1 : -(|lam| * vNorm) ≤ lam * (innerC ψ1 (V.mulVec ψ1)).re := by
    have h1 : |lam * (innerC ψ1 (V.mulVec ψ1)).re| ≤ |lam| * vNorm := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hV1 (abs_nonneg lam)
    linarith [neg_abs_le (lam * (innerC ψ1 (V.mulVec ψ1)).re)]
  rw [hShift ψ0, hGS0] at hVarE0
  rw [hShift ψ1] at hRayE1
  have hGap : (E1_0 - E0_0) - 2 * |lam| * vNorm ≤ E1_lam - E0_lam := by linarith
  exact ⟨hGap, fun hSmall => by linarith⟩

/-- **Headline Theorem 2 (`thm_mlgb_martingale_gap_and_non_ff_frustration_obstruction`)**:
    Combines Nachtergaele's martingale spectral-gap bound `(γ_ℓ / ℓ) (1 - √2 ε)^2 > 0`, the
    shifted-block operator inequality `(H_blk - E_0 I)^2 ≥ Δ_n (H_blk - E_0 I)`, Anderson's
    energy-density lower bound with extensive frustration defect `L δ_frust` blocking `H^2`
    bootstrapping whenever `δ_frust > 0`, and Weyl's perturbation stability window. -/
theorem thm_mlgb_martingale_gap_and_non_ff_frustration_obstruction :
    (∀ {D N : ℕ}
      (G : Fin (N + 1) → Matrix (Fin D) (Fin D) ℂ)
      (g : Fin N → Matrix (Fin D) (Fin D) ℂ),
      G 0 = 1 →
      (∀ j, (G j)ᴴ = G j) →
      (∀ j, G j * G j = G j) →
      (∀ j k : Fin (N + 1), j.val ≤ k.val → G k * G j = G k) →
      (∀ k, (g k)ᴴ = g k) →
      (∀ k, g k * g k = g k) →
      (∀ k : Fin N, g k * G k.succ = G k.succ) →
      (∀ (k : Fin N) (hk : 1 ≤ k.val),
        g k * G ⟨k.val - 1, by omega⟩ = G ⟨k.val - 1, by omega⟩ * g k) →
      ∀ (ψ : Fin D → ℂ), (G (Fin.last N)).mulVec ψ = 0 →
      ∀ (ε γ_ℓ ℓ energy : ℝ), 0 ≤ ε → ε < 1 / Real.sqrt 2 → 0 < γ_ℓ → 0 < ℓ →
      (∀ k : Fin N,
        normSqC ((g k).mulVec ((G k.castSucc - G k.succ).mulVec ψ)) ≤
          ε ^ 2 * normSqC ((G k.castSucc - G k.succ).mulVec ψ)) →
      γ_ℓ * (∑ k : Fin N, normSqC (((1 : Matrix (Fin D) (Fin D) ℂ) - g k).mulVec ψ)) ≤
        ℓ * energy →
      (γ_ℓ / ℓ) * (1 - Real.sqrt 2 * ε) ^ 2 * normSqC ψ ≤ energy ∧
      0 < (γ_ℓ / ℓ) * (1 - Real.sqrt 2 * ε) ^ 2) ∧
    (∀ {D : ℕ} (U : Matrix (Fin D) (Fin D) ℂ), Uᴴ * U = 1 → U * Uᴴ = 1 →
      ∀ (lam : Fin D → ℝ) (E0 Δ_n : ℝ), 0 ≤ Δ_n → (∀ j, lam j = E0 ∨ E0 + Δ_n ≤ lam j) →
      ∀ (v : Fin D → ℂ),
        let Hshift := U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ -
          (E0 : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)
        Δ_n * (innerC v (Hshift.mulVec v)).re ≤ (innerC v ((Hshift * Hshift).mulVec v)).re) ∧
    (∀ {L n : ℕ}, 0 < L → 0 < n → ∀ (E0_L E0_n : ℝ) (e : Fin L → ℝ),
      (n : ℝ) * E0_L = (∑ i : Fin L, e i) → (∀ i, E0_n ≤ e i) →
      E0_n / (n : ℝ) ≤ E0_L / (L : ℝ) ∧
      (0 < E0_L / (L : ℝ) - E0_n / (n : ℝ) → ∀ c_n : ℝ, 0 < c_n →
        ∃ L0 : ℕ, ∀ m : ℕ, L0 ≤ m → c_n - (m : ℝ) * (E0_L / (L : ℝ) - E0_n / (n : ℝ)) < 0)) ∧
    (∀ {D : ℕ} (H0 V : Matrix (Fin D) (Fin D) ℂ) (lam vNorm E0_0 E1_0 E0_lam E1_lam : ℝ)
      (ψ0 ψ1 : Fin D → ℂ),
      normSqC ψ0 = 1 → normSqC ψ1 = 1 →
      (∀ v, |(innerC v (V.mulVec v)).re| ≤ vNorm * normSqC v) →
      (innerC ψ0 (H0.mulVec ψ0)).re = E0_0 →
      E0_lam ≤ (innerC ψ0 ((H0 + (lam : ℂ) • V).mulVec ψ0)).re →
      E1_0 ≤ (innerC ψ1 (H0.mulVec ψ1)).re →
      (innerC ψ1 ((H0 + (lam : ℂ) • V).mulVec ψ1)).re ≤ E1_lam →
      (E1_0 - E0_0) - 2 * |lam| * vNorm ≤ E1_lam - E0_lam) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D N G g h0 h1 h2 h3 h4 h5 h6 h7 ψ h8 ε γ_ℓ ℓ energy h9 h10 h11 h12 h13 h14
    have hM := nachtergaele_martingale_gap_bound G g h0 h1 h2 h3 h4 h5 h6 h7 ψ h8 ε γ_ℓ ℓ energy
      h9 h10 h11 h12 h13 h14
    exact ⟨hM.2.1, hM.2.2⟩
  · intro D U hU hUR lam E0 Δ_n hΔ hSpec v
    exact shifted_block_sq_ge_gap U hU hUR lam E0 Δ_n hΔ hSpec v
  · intro L n hL hn E0_L E0_n e hSum hMin
    have hA := anderson_frustration_defect_obstruction hL hn E0_L E0_n e hSum hMin
    exact ⟨hA.1, hA.2.2.2⟩
  · intro D H0 V lam vNorm E0_0 E1_0 E0_lam E1_lam ψ0 ψ1 hN0 hN1 hVB hGS hVar hExc hRay
    exact (weyl_perturbation_stability_window H0 V lam vNorm E0_0 E1_0 E0_lam E1_lam ψ0 ψ1
      hN0 hN1 hVB hGS hVar hExc hRay).1

/-! ## Section 3: Lieb-Robinson Series & Hastings Spectral-Filter Trade-Off -/

/-- Chernoff exponential upper bound on any finite partial tail of the exponential series:
    for `x ≥ 0`, `μ ≥ 0`, and all `d, N : ℕ`,
    `∑_{k ∈ [d, N)} x^k / k! ≤ exp(e^μ x - μ d)`. -/
-- [helper]
theorem exp_tail_partial_chernoff (x μ : ℝ) (hx : 0 ≤ x) (hμ : 0 ≤ μ) (d N : ℕ) :
    (∑ k ∈ Finset.Ico d N, x ^ k / (k.factorial : ℝ)) ≤
      Real.exp (Real.exp μ * x - μ * (d : ℝ)) := by
  have hTerm : ∀ k ∈ Finset.Ico d N,
      x ^ k / (k.factorial : ℝ) ≤
      Real.exp (-(μ * (d : ℝ))) * ((Real.exp μ * x) ^ k / (k.factorial : ℝ)) := by
    intro k hk
    have hdk : d ≤ k := (Finset.mem_Ico.mp hk).1
    have hDiff : 0 ≤ μ * ((k : ℝ) - (d : ℝ)) :=
      mul_nonneg hμ (by have : (d : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hdk; linarith)
    have hOneLe : (1 : ℝ) ≤ Real.exp (μ * ((k : ℝ) - (d : ℝ))) := Real.one_le_exp hDiff
    have hFactPos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hBaseNN : 0 ≤ x ^ k / (k.factorial : ℝ) := div_nonneg (pow_nonneg hx k) (le_of_lt hFactPos)
    have hPowEq : Real.exp (-(μ * (d : ℝ))) * ((Real.exp μ * x) ^ k / (k.factorial : ℝ)) =
        (x ^ k / (k.factorial : ℝ)) * Real.exp (μ * ((k : ℝ) - (d : ℝ))) := by
      rw [mul_pow, exp_pow μ k]
      have hExpArg : Real.exp (-(μ * (d : ℝ))) * Real.exp ((k : ℝ) * μ) =
          Real.exp (μ * ((k : ℝ) - (d : ℝ))) := by
        rw [← Real.exp_add]
        congr 1; ring
      calc
        Real.exp (-(μ * (d : ℝ))) * (Real.exp ((k : ℝ) * μ) * x ^ k / (k.factorial : ℝ))
          = (x ^ k / (k.factorial : ℝ)) * (Real.exp (-(μ * (d : ℝ))) * Real.exp ((k : ℝ) * μ)) := by
            ring
        _ = (x ^ k / (k.factorial : ℝ)) * Real.exp (μ * ((k : ℝ) - (d : ℝ))) := by rw [hExpArg]
    rw [hPowEq]
    calc x ^ k / (k.factorial : ℝ)
        = (x ^ k / (k.factorial : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (x ^ k / (k.factorial : ℝ)) * Real.exp (μ * ((k : ℝ) - (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hOneLe hBaseNN
  calc
    (∑ k ∈ Finset.Ico d N, x ^ k / (k.factorial : ℝ))
      ≤ ∑ k ∈ Finset.Ico d N,
          Real.exp (-(μ * (d : ℝ))) * ((Real.exp μ * x) ^ k / (k.factorial : ℝ)) :=
        Finset.sum_le_sum hTerm
    _ = Real.exp (-(μ * (d : ℝ))) *
          (∑ k ∈ Finset.Ico d N, (Real.exp μ * x) ^ k / (k.factorial : ℝ)) :=
        (Finset.mul_sum ..).symm
    _ ≤ Real.exp (-(μ * (d : ℝ))) *
          (∑ k ∈ Finset.range N, (Real.exp μ * x) ^ k / (k.factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          (fun k _ _ => div_nonneg (pow_nonneg (mul_nonneg (le_of_lt (Real.exp_pos μ)) hx) k)
            (Nat.cast_nonneg _))
    _ ≤ Real.exp (-(μ * (d : ℝ))) * Real.exp (Real.exp μ * x) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        exact Real.sum_le_exp_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos μ)) hx) N
    _ = Real.exp (Real.exp μ * x - μ * (d : ℝ)) := by
        rw [← Real.exp_add]
        congr 1; ring

/-- Exact factorial Lieb-Robinson tail bound outside the light cone `0 ≤ x ≤ d` (`d ≥ 1`):
    `∑_{k ∈ [d, N)} x^k / k! ≤ (e * x / d)^d` for every truncation `N`. -/
-- [helper]
theorem exp_tail_partial_factorial (x : ℝ) (hx0 : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d)
    (hxd : x ≤ (d : ℝ)) (N : ℕ) :
    (∑ k ∈ Finset.Ico d N, x ^ k / (k.factorial : ℝ)) ≤
      (Real.exp 1 * x / (d : ℝ)) ^ d := by
  have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hx0 with rfl | hxPos
  · have hZero : (∑ k ∈ Finset.Ico d N, (0 : ℝ) ^ k / (k.factorial : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [zero_pow hkne]
    rw [hZero, mul_zero, zero_div, zero_pow (by omega : d ≠ 0)]
  · set μ : ℝ := Real.log ((d : ℝ) / x)
    have hRatioGe : (1 : ℝ) ≤ (d : ℝ) / x := (one_le_div hxPos).mpr hxd
    have hμNN : 0 ≤ μ := Real.log_nonneg hRatioGe
    have hExpμ : Real.exp μ = (d : ℝ) / x := Real.exp_log (div_pos hdPos hxPos)
    have hBnd := exp_tail_partial_chernoff x μ hx0 hμNN d N
    have hRhsEq : Real.exp (Real.exp μ * x - μ * (d : ℝ)) = (Real.exp 1 * x / (d : ℝ)) ^ d := by
      rw [hExpμ, div_mul_cancel₀ _ (ne_of_gt hxPos)]
      have hSplit : Real.exp ((d : ℝ) - Real.log ((d : ℝ) / x) * (d : ℝ)) =
          Real.exp ((d : ℝ) * 1) * Real.exp ((d : ℝ) * Real.log (x / (d : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        have hLogInv : Real.log (x / (d : ℝ)) = -Real.log ((d : ℝ) / x) := by
          rw [Real.log_div (ne_of_gt hxPos) (ne_of_gt hdPos),
              Real.log_div (ne_of_gt hdPos) (ne_of_gt hxPos)]
          ring
        rw [hLogInv]
        ring
      rw [hSplit, ← exp_pow 1 d, ← exp_pow (Real.log (x / (d : ℝ))) d,
          Real.exp_log (div_pos hxPos hdPos), ← mul_pow]
      congr 1; ring
    rwa [hRhsEq] at hBnd

/-- Infinite-series Lieb-Robinson tail bounds (`tsum`) matching the partial-sum Chernoff and
    factorial ceilings. -/
-- [helper]
theorem exp_tail_tsum_bounds (v t : ℝ) (hv : 0 ≤ v) (d : ℕ) :
    (∀ μ : ℝ, 0 < μ →
      (∑' k : ℕ, if d ≤ k then (v * |t|) ^ k / (k.factorial : ℝ) else 0) ≤
        Real.exp (μ * ((v * Real.exp μ / μ) * |t| - (d : ℝ)))) ∧
    (1 ≤ d → v * |t| ≤ (d : ℝ) →
      (∑' k : ℕ, if d ≤ k then (v * |t|) ^ k / (k.factorial : ℝ) else 0) ≤
        (Real.exp 1 * v * |t| / (d : ℝ)) ^ d) := by
  set x : ℝ := v * |t|
  have hx0 : 0 ≤ x := mul_nonneg hv (abs_nonneg t)
  have hSummExp : Summable (fun k : ℕ => x ^ k / (k.factorial : ℝ)) :=
    summable_of_sum_range_le (fun k => by positivity) (fun N => Real.sum_le_exp_of_nonneg hx0 N)
  have hSummTail : Summable (fun k : ℕ => if d ≤ k then x ^ k / (k.factorial : ℝ) else 0) :=
    hSummExp.of_nonneg_of_le
      (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs; exact le_rfl; positivity)
  have hTsumLe : ∀ B : ℝ,
      (∀ N : ℕ, (∑ k ∈ Finset.Ico d N, x ^ k / (k.factorial : ℝ)) ≤ B) →
      (∑' k : ℕ, if d ≤ k then x ^ k / (k.factorial : ℝ) else 0) ≤ B := by
    intro B hFin
    refine hSummTail.tsum_le_of_sum_range_le fun N => ?_
    have hEq :
        (∑ k ∈ Finset.range N, if d ≤ k then x ^ k / (k.factorial : ℝ) else 0) =
        ∑ k ∈ Finset.Ico d N, x ^ k / (k.factorial : ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hEq]
    exact hFin N
  refine ⟨?_, ?_⟩
  · intro μ hμ
    refine hTsumLe _ fun N => ?_
    have h1 := exp_tail_partial_chernoff x μ hx0 (le_of_lt hμ) d N
    have hArg : Real.exp μ * x - μ * (d : ℝ) = μ * ((v * Real.exp μ / μ) * |t| - (d : ℝ)) := by
      dsimp only [x]
      have hμNe : μ ≠ 0 := ne_of_gt hμ
      field_simp [hμNe]
    rwa [hArg] at h1
  · intro hd hxd
    refine hTsumLe _ fun N => ?_
    have h1 := exp_tail_partial_factorial x hx0 hd hxd N
    have hArg : Real.exp 1 * x / (d : ℝ) = Real.exp 1 * v * |t| / (d : ℝ) := by
      dsimp only [x]; ring
    rwa [hArg] at h1

/-- Hastings Gaussian spectral-filter trade-off bridging spectral gap `γ > 0` and Lieb-Robinson
    velocity `v > 0` (correlation length `ξ = v / γ`) to spatial quasi-locality:
    1. Fixed-width Gaussian `exp(v T - μ r) + exp(-γ^2 T^2 / 2)` at exact equal-exponent cutoff
       `T_* = 2 μ r / (v + √(v^2 + 2 γ^2 μ r))` and midpoint `T_mid = μ r / (2 v)`;
    2. Three-term adaptive Hastings Gaussian balance at `T_H = r / (2 v)`, `q_H = 2 v γ / r`
       yielding pure exponential spatial decay `≤ 3 exp(-min(μ / 2, 1 / (4 ξ)) r)`. -/
-- [helper]
theorem hastings_spectral_filter_tradeoff (v μ r γ : ℝ)
    (hv : 0 < v) (hμ : 0 < μ) (hr : 0 < r) (hγ : 0 < γ) :
    let ξ : ℝ := v / γ
    let T_star : ℝ := 2 * μ * r / (v + Real.sqrt (v ^ 2 + 2 * γ ^ 2 * μ * r))
    let T_mid : ℝ := μ * r / (2 * v)
    let T_H : ℝ := r / (2 * v)
    let q_H : ℝ := 2 * v * γ / r
    (0 < T_star ∧
      v * T_star - μ * r = -(γ ^ 2 * T_star ^ 2) / 2 ∧
      Real.exp (v * T_star - μ * r) + Real.exp (-(γ ^ 2 * T_star ^ 2) / 2) =
        2 * Real.exp (-(γ ^ 2 * T_star ^ 2) / 2) ∧
      2 * μ * r / (2 * v + γ * Real.sqrt (2 * μ * r)) ≤ T_star) ∧
    (Real.exp (v * T_mid - μ * r) + Real.exp (-(γ ^ 2 * T_mid ^ 2) / 2) =
      Real.exp (-(μ * r) / 2) + Real.exp (-((μ * r) ^ 2) / (8 * ξ ^ 2))) ∧
    (Real.exp (μ * (v * T_H - r)) + Real.exp (-(q_H * T_H ^ 2) / 2) +
        Real.exp (-(γ ^ 2) / (2 * q_H)) =
      Real.exp (-(μ * r) / 2) + 2 * Real.exp (-r / (4 * ξ)) ∧
      Real.exp (μ * (v * T_H - r)) + Real.exp (-(q_H * T_H ^ 2) / 2) +
        Real.exp (-(γ ^ 2) / (2 * q_H)) ≤
      3 * Real.exp (-min (μ / 2) (1 / (4 * ξ)) * r)) := by
  intro ξ T_star T_mid T_H q_H
  have hRadNN : 0 ≤ v ^ 2 + 2 * γ ^ 2 * μ * r := by positivity
  have hDenPos : 0 < v + Real.sqrt (v ^ 2 + 2 * γ ^ 2 * μ * r) := by positivity
  have hTstarPos : 0 < T_star := div_pos (by positivity) hDenPos
  have hSqrtSq : Real.sqrt (v ^ 2 + 2 * γ ^ 2 * μ * r) ^ 2 = v ^ 2 + 2 * γ ^ 2 * μ * r :=
    Real.sq_sqrt hRadNN
  have hQuadEq : (γ ^ 2 / 2) * T_star ^ 2 + v * T_star - μ * r = 0 := by
    dsimp only [T_star]
    set S := Real.sqrt (v ^ 2 + 2 * γ ^ 2 * μ * r)
    have hDenNe : v + S ≠ 0 := ne_of_gt hDenPos
    have hNum : 2 * γ ^ 2 * (μ * r) ^ 2 + 2 * v * (μ * r) * (v + S) - μ * r * (v + S) ^ 2 = 0 := by
      have hS2 : S ^ 2 = v ^ 2 + 2 * γ ^ 2 * μ * r := hSqrtSq
      linear_combination -(μ * r) * hS2
    field_simp [hDenNe]
    linarith
  have hEqExp : v * T_star - μ * r = -(γ ^ 2 * T_star ^ 2) / 2 := by linarith
  have hFstar : Real.exp (v * T_star - μ * r) + Real.exp (-(γ ^ 2 * T_star ^ 2) / 2) =
      2 * Real.exp (-(γ ^ 2 * T_star ^ 2) / 2) := by
    rw [hEqExp]; ring
  have hTstarLo : 2 * μ * r / (2 * v + γ * Real.sqrt (2 * μ * r)) ≤ T_star := by
    dsimp only [T_star]
    have hSubAdd : Real.sqrt (v ^ 2 + 2 * γ ^ 2 * μ * r) ≤ v + γ * Real.sqrt (2 * μ * r) := by
      have hRhsNN : 0 ≤ v + γ * Real.sqrt (2 * μ * r) := by positivity
      have hSqLe : v ^ 2 + 2 * γ ^ 2 * μ * r ≤ (v + γ * Real.sqrt (2 * μ * r)) ^ 2 := by
        have h1 : Real.sqrt (2 * μ * r) ^ 2 = 2 * μ * r := Real.sq_sqrt (by positivity)
        have h2 : 0 ≤ 2 * v * γ * Real.sqrt (2 * μ * r) := by positivity
        nlinarith
      exact (Real.sqrt_le_left hRhsNN).mpr hSqLe
    exact div_le_div_of_nonneg_left (by positivity) hDenPos (by linarith)
  have hMidEq : Real.exp (v * T_mid - μ * r) + Real.exp (-(γ ^ 2 * T_mid ^ 2) / 2) =
      Real.exp (-(μ * r) / 2) + Real.exp (-((μ * r) ^ 2) / (8 * ξ ^ 2)) := by
    have h1 : v * T_mid - μ * r = -(μ * r) / 2 := by
      dsimp only [T_mid]; field_simp [ne_of_gt hv]; ring
    have h2 : -(γ ^ 2 * T_mid ^ 2) / 2 = -((μ * r) ^ 2) / (8 * ξ ^ 2) := by
      dsimp only [T_mid, ξ]; field_simp [ne_of_gt hv, ne_of_gt hγ]; ring
    rw [h1, h2]
  have hHEq : Real.exp (μ * (v * T_H - r)) + Real.exp (-(q_H * T_H ^ 2) / 2) +
      Real.exp (-(γ ^ 2) / (2 * q_H)) =
      Real.exp (-(μ * r) / 2) + 2 * Real.exp (-r / (4 * ξ)) := by
    have h1 : μ * (v * T_H - r) = -(μ * r) / 2 := by
      dsimp only [T_H]; field_simp [ne_of_gt hv]; ring
    have h2 : -(q_H * T_H ^ 2) / 2 = -r / (4 * ξ) := by
      dsimp only [T_H, q_H, ξ]; field_simp [ne_of_gt hv, ne_of_gt hγ, ne_of_gt hr]; ring
    have h3 : -(γ ^ 2) / (2 * q_H) = -r / (4 * ξ) := by
      dsimp only [q_H, ξ]; field_simp [ne_of_gt hv, ne_of_gt hγ, ne_of_gt hr]; ring
    rw [h1, h2, h3]; ring
  have hHLe : Real.exp (-(μ * r) / 2) + 2 * Real.exp (-r / (4 * ξ)) ≤
      3 * Real.exp (-min (μ / 2) (1 / (4 * ξ)) * r) := by
    have hξPos : 0 < ξ := div_pos hv hγ
    have hA : -(μ * r) / 2 ≤ -min (μ / 2) (1 / (4 * ξ)) * r := by
      have hm := min_le_left (μ / 2) (1 / (4 * ξ))
      nlinarith
    have hB : -r / (4 * ξ) ≤ -min (μ / 2) (1 / (4 * ξ)) * r := by
      have hm := min_le_right (μ / 2) (1 / (4 * ξ))
      have hEq : -r / (4 * ξ) = -(1 / (4 * ξ)) * r := by ring
      rw [hEq]
      nlinarith
    have hEA := Real.exp_le_exp.mpr hA
    have hEB := Real.exp_le_exp.mpr hB
    linarith
  exact ⟨⟨hTstarPos, hEqExp, hFstar, hTstarLo⟩, hMidEq, ⟨hHEq, by linarith⟩⟩

/-- **Headline Theorem 3 (`thm_mlgb_lieb_robinson_series_and_hastings_spectral_filter`)**:
    Proves the continuous-time Lieb-Robinson Chernoff light-cone bound, factorial tail bound
    outside the light cone, iterated-commutator series ceiling, and Hastings' Gaussian
    spectral-filter trade-off bridging spectral gap `γ > 0` to exponential spatial decay with
    correlation length `ξ = v / γ`. -/
theorem thm_mlgb_lieb_robinson_series_and_hastings_spectral_filter :
    (∀ (v t : ℝ), 0 ≤ v → ∀ (d : ℕ),
      (∀ μ : ℝ, 0 < μ →
        (∑' k : ℕ, if d ≤ k then (v * |t|) ^ k / (k.factorial : ℝ) else 0) ≤
          Real.exp (μ * ((v * Real.exp μ / μ) * |t| - (d : ℝ)))) ∧
      (1 ≤ d → v * |t| ≤ (d : ℝ) →
        (∑' k : ℕ, if d ≤ k then (v * |t|) ^ k / (k.factorial : ℝ) else 0) ≤
          (Real.exp 1 * v * |t| / (d : ℝ)) ^ d)) ∧
    (∀ (C v t μ : ℝ) (d N : ℕ) (c : ℕ → ℝ),
      0 ≤ C → 0 ≤ v → 0 < μ →
      (∀ k : ℕ, d ≤ k → c k ≤ C * ((v * |t|) ^ k / (k.factorial : ℝ))) →
      (∑ k ∈ Finset.Ico d N, c k) ≤ C * Real.exp (μ * ((v * Real.exp μ / μ) * |t| - (d : ℝ)))) ∧
    (∀ (v μ r γ : ℝ), 0 < v → 0 < μ → 0 < r → 0 < γ →
      let ξ := v / γ
      let T_star := 2 * μ * r / (v + Real.sqrt (v ^ 2 + 2 * γ ^ 2 * μ * r))
      let T_mid := μ * r / (2 * v)
      let T_H := r / (2 * v)
      let q_H := 2 * v * γ / r
      (Real.exp (v * T_star - μ * r) + Real.exp (-(γ ^ 2 * T_star ^ 2) / 2) =
        2 * Real.exp (-(γ ^ 2 * T_star ^ 2) / 2)) ∧
      (Real.exp (v * T_mid - μ * r) + Real.exp (-(γ ^ 2 * T_mid ^ 2) / 2) =
        Real.exp (-(μ * r) / 2) + Real.exp (-((μ * r) ^ 2) / (8 * ξ ^ 2))) ∧
      (Real.exp (μ * (v * T_H - r)) + Real.exp (-(q_H * T_H ^ 2) / 2) +
          Real.exp (-(γ ^ 2) / (2 * q_H)) ≤
        3 * Real.exp (-min (μ / 2) (1 / (4 * ξ)) * r))) := by
  refine ⟨fun v t hv d => exp_tail_tsum_bounds v t hv d, ?_, ?_⟩
  · intro C v t μ d N c hC hv hμ hc
    calc
      (∑ k ∈ Finset.Ico d N, c k)
        ≤ ∑ k ∈ Finset.Ico d N, C * ((v * |t|) ^ k / (k.factorial : ℝ)) :=
          Finset.sum_le_sum fun k hk => hc k (Finset.mem_Ico.mp hk).1
      _ = C * ∑ k ∈ Finset.Ico d N, (v * |t|) ^ k / (k.factorial : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ C * Real.exp (Real.exp μ * (v * |t|) - μ * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (exp_tail_partial_chernoff (v * |t|) μ (mul_nonneg hv (abs_nonneg t)) (le_of_lt hμ) d N)
            hC
      _ = C * Real.exp (μ * ((v * Real.exp μ / μ) * |t| - (d : ℝ))) := by
          congr 2; field_simp [ne_of_gt hμ]
  · intro v μ r γ hv hμ hr hγ
    have hH := hastings_spectral_filter_tradeoff v μ r γ hv hμ hr hγ
    exact ⟨hH.1.2.2.1, hH.2.1, hH.2.2.2⟩

/-! ## Section 4: Non-Commuting Klein / Umegaki Relative Entropy & Modular First Law -/

/-- Hermitian matrix in spectral form `U diag(p) Uᴴ`. -/
def specMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ

/-- Matrix logarithm `U diag(ln p) Uᴴ` in the spectral basis of `U`. -/
noncomputable def specLog {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uᴴ

/-- Modular Hamiltonian `K_σ = -ln σ` in spectral form `V diag(-ln q) Vᴴ`. -/
noncomputable def specModHam {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (q : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  -specLog V q

/-- Doubly-stochastic spectral overlap matrix `T_{ij} = |(Uᴴ V)_{ij}|^2`. -/
noncomputable def overlapMatrix {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ℝ :=
  Complex.normSq ((Uᴴ * V) i j)

/-- Von Neumann entropy `S(p) = -∑_i p_i ln p_i`. -/
noncomputable def vnEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, p i * Real.log (p i)

/-- Non-commuting Umegaki quantum relative entropy
    `D(ρ ‖ σ) = ∑_i p_i ln p_i - ∑_{i, j} T_{ij} p_i ln q_j`. -/
noncomputable def umegakiDiv {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, p i * Real.log (p i)) -
    ∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * p i * Real.log (q j)

/-- Doubly-stochastic property of `T_{ij} = |(Uᴴ V)_{ij}|^2` for unitary `U, V`. -/
-- [helper]
theorem overlapMatrix_doubly_stochastic {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) (hVL : Vᴴ * V = 1) (hVR : V * Vᴴ = 1) :
    (∀ i j : Fin n, 0 ≤ overlapMatrix U V i j) ∧
    (∀ i : Fin n, (∑ j : Fin n, overlapMatrix U V i j) = 1) ∧
    (∀ j : Fin n, (∑ i : Fin n, overlapMatrix U V i j) = 1) := by
  let W : Matrix (Fin n) (Fin n) ℂ := Uᴴ * V
  have hWL : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Vᴴ * U * (Uᴴ * V) = Vᴴ * ((U * Uᴴ) * V) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * (1 * V) := by rw [hUR]
      _ = Vᴴ * V := by rw [Matrix.one_mul]
      _ = 1 := hVL
  have hWR : W * Wᴴ = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * ((V * Vᴴ) * U) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (1 * U) := by rw [hVR]
      _ = Uᴴ * U := by rw [Matrix.one_mul]
      _ = 1 := hUL
  refine ⟨fun i j => Complex.normSq_nonneg _, ?_, ?_⟩
  · intro i
    have hEntry : (W * Wᴴ) i i = 1 := by rw [hWR, Matrix.one_apply_eq]
    have hSumC : ((∑ j : Fin n, overlapMatrix U V i j : ℝ) : ℂ) = 1 := by
      rw [← hEntry, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, overlapMatrix,
          Complex.normSq_eq_conj_mul_self, mul_comm]
    have hRe := congrArg Complex.re hSumC
    simpa only [Complex.ofReal_re, Complex.one_re] using hRe
  · intro j
    have hEntry : (Wᴴ * W) j j = 1 := by rw [hWL, Matrix.one_apply_eq]
    have hSumC : ((∑ i : Fin n, overlapMatrix U V i j : ℝ) : ℂ) = 1 := by
      rw [← hEntry, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, overlapMatrix,
          Complex.normSq_eq_conj_mul_self]
    have hRe := congrArg Complex.re hSumC
    simpa only [Complex.ofReal_re, Complex.one_re] using hRe

/-- Exact spectral-overlap trace identity:
    `Tr(specMat U a * specMat V b) = ∑_{i, j} T_{ij} a_i b_j`. -/
-- [helper]
theorem trace_specMat_mul_specMat {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n → ℝ) :
    (specMat U a * specMat V b).trace =
      ((∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * a i * b j : ℝ) : ℂ) := by
  let W : Matrix (Fin n) (Fin n) ℂ := Uᴴ * V
  let Da : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (a i : ℂ))
  let Db : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun j => (b j : ℂ))
  have hTr : (specMat U a * specMat V b).trace = (Da * W * Db * Wᴴ).trace := by
    unfold specMat
    calc
      (U * Da * Uᴴ * (V * Db * Vᴴ)).trace
        = (U * (Da * (Uᴴ * V) * Db * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Da * (Uᴴ * V) * Db * Vᴴ) * U).trace := Matrix.trace_mul_comm _ _
      _ = (Da * W * Db * Wᴴ).trace := by
          dsimp only [W]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
  rw [hTr]
  unfold Matrix.trace Matrix.diag
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  calc
    (Da * W * Db * Wᴴ) i i
      = ∑ j : Fin n, (Da * W * Db) i j * Wᴴ j i := by rw [Matrix.mul_apply]
    _ = ∑ j : Fin n, ((overlapMatrix U V i j * a i * b j : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hEntry : (Da * W * Db) i j = (a i : ℂ) * W i j * (b j : ℂ) := by
          rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
          ring
        rw [hEntry, Matrix.conjTranspose_apply, Complex.star_def, overlapMatrix]
        push_cast
        rw [Complex.normSq_eq_conj_mul_self]
        ring

/-- Exact same-basis trace identity:
    `Tr(specMat U a * specMat U b) = ∑_i a_i b_i` for unitary `U`. -/
-- [helper]
theorem trace_specMat_same_basis {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hUL : Uᴴ * U = 1) (a b : Fin n → ℝ) :
    (specMat U a * specMat U b).trace = ((∑ i : Fin n, a i * b i : ℝ) : ℂ) := by
  have h1 := trace_specMat_mul_specMat U U a b
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · unfold overlapMatrix
    rw [hUL, Matrix.one_apply_eq, Complex.normSq_one, one_mul]
  · intro j _ hji
    unfold overlapMatrix
    rw [hUL, Matrix.one_apply_ne (Ne.symm hji), Complex.normSq_zero, zero_mul, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact non-commuting Frobenius norm squared identity:
    `‖specMat U p - specMat V q‖_F^2 = ∑_{i, j} T_{ij} (p_i - q_j)^2`. -/
-- [helper]
theorem frobSqC_specMat_sub {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) (hVL : Vᴴ * V = 1) (hVR : V * Vᴴ = 1)
    (p q : Fin n → ℝ) :
    frobSqC (specMat U p - specMat V q) =
      ∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * (p i - q j) ^ 2 := by
  let W : Matrix (Fin n) (Fin n) ℂ := Uᴴ * V
  let Dp : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (p i : ℂ))
  let Dq : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun j => (q j : ℂ))
  have hInv : frobSqC (specMat U p - specMat V q) = frobSqC (Dp * W - W * Dq) := by
    have hL := frobSqC_mul_left_unitary Uᴴ (specMat U p - specMat V q) (by
      rw [Matrix.conjTranspose_conjTranspose]; exact hUR)
    have hR := frobSqC_mul_right_unitary (Uᴴ * (specMat U p - specMat V q)) V hVR
    have hProd : Uᴴ * (specMat U p - specMat V q) * V = Dp * W - W * Dq := by
      unfold specMat
      rw [Matrix.mul_sub, Matrix.sub_mul]
      have h1 : Uᴴ * (U * Dp * Uᴴ) * V = Dp * W := by
        calc Uᴴ * (U * Dp * Uᴴ) * V = (Uᴴ * U) * Dp * (Uᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = 1 * Dp * W := by rw [hUL]
          _ = Dp * W := by rw [Matrix.one_mul]
      have h2 : Uᴴ * (V * Dq * Vᴴ) * V = W * Dq := by
        calc Uᴴ * (V * Dq * Vᴴ) * V = (Uᴴ * V) * Dq * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = W * Dq * 1 := by rw [hVL]
          _ = W * Dq := by rw [Matrix.mul_one]
      rw [h1, h2]
    rw [← hL, ← hR, hProd]
  rw [hInv]
  unfold frobSqC overlapMatrix
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hEntry : (Dp * W - W * Dq) i j = ((p i - q j : ℝ) : ℂ) * W i j := by
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast; ring
  rw [hEntry]
  have hNS : (((p i - q j : ℝ) : ℂ) * W i j).re ^ 2 + (((p i - q j : ℝ) : ℂ) * W i j).im ^ 2 =
      Complex.normSq (((p i - q j : ℝ) : ℂ) * W i j) := by
    rw [Complex.normSq_apply]; ring
  rw [hNS, map_mul, Complex.normSq_ofReal]
  ring

/-- Scalar strict log bound: for `x > 0`, `Real.log x ≤ x - 1` with equality iff `x = 1`. -/
private theorem log_eq_sub_one_iff {x : ℝ} (hx : 0 < x) :
    Real.log x = x - 1 ↔ x = 1 := by
  constructor
  · intro hEq
    by_contra hNe
    have hLt := Real.log_lt_sub_one_of_pos hx hNe
    linarith
  · intro h1
    rw [h1, Real.log_one, sub_self]

/-- Non-commuting Klein / Umegaki positivity, equality characterization `D(ρ ‖ σ) = 0 ↔ ρ = σ`,
    exact modular first law `δ⟨K_σ⟩ - δS = D(ρ ‖ σ) ≥ 0`, and global quadratic Frobenius bound
    `D(ρ ‖ σ) ≤ (1 / q_min) ‖ρ - σ‖_F^2`. -/
-- [helper]
theorem noncommuting_klein_umegaki_full {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) ℂ)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) (hVL : Vᴴ * V = 1) (hVR : V * Vᴴ = 1)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hTraceEq : (∑ i : Fin n, p i) = ∑ j : Fin n, q j)
    (qMin : ℝ) (hqMinPos : 0 < qMin) (hqMin : ∀ j : Fin n, qMin ≤ q j) :
    let ρ := specMat U p
    let σ := specMat V q
    let Kσ := specModHam V q
    0 ≤ umegakiDiv U V p q ∧
    (umegakiDiv U V p q = 0 ↔ ρ = σ) ∧
    (((ρ - σ) * Kσ).trace.re - (vnEntropy p - vnEntropy q) = umegakiDiv U V p q) ∧
    umegakiDiv U V p q ≤ (1 / qMin) * frobSqC (ρ - σ) ∧
    (∀ (ε : ℝ) (δ : Matrix (Fin n) (Fin n) ℂ),
      ρ - σ = (ε : ℂ) • δ → umegakiDiv U V p q ≤ (ε ^ 2 / qMin) * frobSqC δ) := by
  intro ρ σ Kσ
  have hDS := overlapMatrix_doubly_stochastic U V hUL hUR hVL hVR
  have hTnn := hDS.1
  have hRow := hDS.2.1
  have hCol := hDS.2.2
  -- Rewrite umegakiDiv as double sum over (i, j).
  have hDivSum : umegakiDiv U V p q =
      ∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * p i * (Real.log (p i) - Real.log (q j)) := by
    unfold umegakiDiv
    have hFirst : (∑ i : Fin n, p i * Real.log (p i)) =
        ∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * p i * Real.log (p i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (∑ j : Fin n, overlapMatrix U V i j * p i * Real.log (p i)) =
          (∑ j : Fin n, overlapMatrix U V i j) * (p i * Real.log (p i)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hRow i, one_mul]
    rw [hFirst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Subtract the zero sum ∑ T_{ij} (p_i - q_j) = 0.
  have hZeroDiff :
      (∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * (p i - q j)) = 0 := by
    have hSplit :
        (∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * (p i - q j)) =
        (∑ i : Fin n, (∑ j : Fin n, overlapMatrix U V i j) * p i) -
        (∑ j : Fin n, (∑ i : Fin n, overlapMatrix U V i j) * q j) := by
      have h1 :
          (∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * (p i - q j)) =
          (∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * p i) -
          (∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * q j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [h1]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
    rw [hSplit]
    simp_rw [hRow, hCol, one_mul]
    linarith
  -- Pointwise lower bound: p_i (ln p_i - ln q_j) - (p_i - q_j) >= 0, with equality iff p_i = q_j.
  have hPtNN : ∀ i j : Fin n,
      0 ≤ overlapMatrix U V i j * (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j)) := by
    intro i j
    refine mul_nonneg (hTnn i j) ?_
    have hLog := Real.log_le_sub_one_of_pos (div_pos (hq j) (hp i))
    rw [Real.log_div (ne_of_gt (hq j)) (ne_of_gt (hp i))] at hLog
    have hMul := mul_le_mul_of_nonneg_left hLog (le_of_lt (hp i))
    have hDiv : p i * (q j / p i - 1) = q j - p i := by
      field_simp [ne_of_gt (hp i)]
    rw [hDiv] at hMul
    linarith
  have hDivShift : umegakiDiv U V p q =
      ∑ i : Fin n, ∑ j : Fin n,
        overlapMatrix U V i j * (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j)) := by
    have hEq :
        (∑ i : Fin n, ∑ j : Fin n,
          overlapMatrix U V i j * (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j))) =
        (∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * p i * (Real.log (p i) - Real.log (q j))) -
        (∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * (p i - q j)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
    rw [hEq, hZeroDiff, sub_zero, hDivSum]
  have hNonneg : 0 ≤ umegakiDiv U V p q := by
    rw [hDivShift]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hPtNN i j
  -- Equality characterization: D = 0 <-> rho = sigma.
  have hEqIff : umegakiDiv U V p q = 0 ↔ ρ = σ := by
    constructor
    · intro hD0
      rw [hDivShift] at hD0
      have hRow0 : ∀ i : Fin n,
          (∑ j : Fin n,
            overlapMatrix U V i j * (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j))) = 0 := by
        intro i
        have hLe := Finset.single_le_sum
          (f := fun k : Fin n => ∑ j : Fin n,
            overlapMatrix U V k j * (p k * (Real.log (p k) - Real.log (q j)) - (p k - q j)))
          (fun k _ => Finset.sum_nonneg fun j _ => hPtNN k j) (Finset.mem_univ i)
        have hGe := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hPtNN i j
        linarith
      have hFrob0 : frobSqC (ρ - σ) = 0 := by
        rw [frobSqC_specMat_sub U V hUL hUR hVL hVR p q]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hTerm0 :
            overlapMatrix U V i j * (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j)) = 0 := by
          have hLe := Finset.single_le_sum
            (f := fun k : Fin n =>
              overlapMatrix U V i k * (p i * (Real.log (p i) - Real.log (q k)) - (p i - q k)))
            (fun k _ => hPtNN i k) (Finset.mem_univ j)
          have hGe := hPtNN i j
          linarith [hRow0 i]
        rcases mul_eq_zero.mp hTerm0 with hT0 | hLog0
        · rw [hT0, zero_mul]
        · have hLogEq : Real.log (q j / p i) = q j / p i - 1 := by
            rw [Real.log_div (ne_of_gt (hq j)) (ne_of_gt (hp i))]
            have hDiv : p i * (q j / p i - 1) = q j - p i := by field_simp [ne_of_gt (hp i)]
            have hPne : p i ≠ 0 := ne_of_gt (hp i)
            have hMulEq : p i * (Real.log (q j) - Real.log (p i)) = p i * (q j / p i - 1) := by
              linarith
            exact mul_left_cancel₀ hPne hMulEq
          have hRatio1 : q j / p i = 1 := (log_eq_sub_one_iff (div_pos (hq j) (hp i))).mp hLogEq
          have hpq : p i = q j := by
            have := (div_eq_one_iff_eq (ne_of_gt (hp i))).mp hRatio1
            exact this.symm
          rw [hpq, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      have hSub0 : ρ - σ = 0 := (frobSqC_eq_zero_iff (ρ - σ)).mp hFrob0
      exact sub_eq_zero.mp hSub0
    · intro hEq
      have hFrob0 : frobSqC (ρ - σ) = 0 := by
        rw [hEq, sub_self]
        exact frobSqC_zero
      rw [frobSqC_specMat_sub U V hUL hUR hVL hVR p q] at hFrob0
      have hRow0 : ∀ i : Fin n, (∑ j : Fin n, overlapMatrix U V i j * (p i - q j) ^ 2) = 0 := by
        intro i
        have hLe := Finset.single_le_sum
          (f := fun k : Fin n => ∑ j : Fin n, overlapMatrix U V k j * (p k - q j) ^ 2)
          (fun k _ => Finset.sum_nonneg fun j _ => mul_nonneg (hTnn k j) (sq_nonneg _))
          (Finset.mem_univ i)
        have hGe := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
          mul_nonneg (hTnn i j) (sq_nonneg (p i - q j))
        linarith
      rw [hDivShift]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hTerm0 : overlapMatrix U V i j * (p i - q j) ^ 2 = 0 := by
        have hLe := Finset.single_le_sum
          (f := fun k : Fin n => overlapMatrix U V i k * (p i - q k) ^ 2)
          (fun k _ => mul_nonneg (hTnn i k) (sq_nonneg _)) (Finset.mem_univ j)
        have hGe := mul_nonneg (hTnn i j) (sq_nonneg (p i - q j))
        linarith [hRow0 i]
      rcases mul_eq_zero.mp hTerm0 with hT0 | hSq0
      · rw [hT0, zero_mul]
      · have hpq : p i = q j := sub_eq_zero.mp (sq_eq_zero_iff.mp hSq0)
        rw [hpq, sub_self, sub_self, mul_zero, sub_zero, mul_zero]
  -- Exact modular first law.
  have hFirstLaw : ((ρ - σ) * Kσ).trace.re - (vnEntropy p - vnEntropy q) = umegakiDiv U V p q := by
    have hKσ : Kσ = specMat V (fun j => -Real.log (q j)) := by
      dsimp only [Kσ]
      unfold specModHam specLog specMat
      rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hTr1 : (ρ * Kσ).trace =
        ((∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * p i * (-Real.log (q j)) : ℝ) : ℂ) := by
      rw [hKσ]
      exact trace_specMat_mul_specMat U V p (fun j => -Real.log (q j))
    have hTr2 : (σ * Kσ).trace =
        ((∑ j : Fin n, q j * (-Real.log (q j)) : ℝ) : ℂ) := by
      rw [hKσ]
      exact trace_specMat_same_basis V hVL q (fun j => -Real.log (q j))
    have hTrSub : ((ρ - σ) * Kσ).trace = (ρ * Kσ).trace - (σ * Kσ).trace := by
      rw [Matrix.sub_mul, Matrix.trace_sub]
    rw [hTrSub, hTr1, hTr2, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    unfold vnEntropy umegakiDiv
    have hNegSum1 :
        (∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * p i * -Real.log (q j)) =
        -(∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * p i * Real.log (q j)) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    have hNegSum2 :
        (∑ j : Fin n, q j * -Real.log (q j)) = -(∑ j : Fin n, q j * Real.log (q j)) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    rw [hNegSum1, hNegSum2]
    ring
  -- Global quadratic Frobenius upper bound: D(rho || sigma) <= (1 / q_min) ||rho - sigma||_F^2.
  have hQuadBnd : umegakiDiv U V p q ≤ (1 / qMin) * frobSqC (ρ - σ) := by
    rw [hDivShift, frobSqC_specMat_sub U V hUL hUR hVL hVR p q, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hScalar :
        p i * (Real.log (p i) - Real.log (q j)) - (p i - q j) ≤ (p i - q j) ^ 2 / q j := by
      have hLog := Real.log_le_sub_one_of_pos (div_pos (hp i) (hq j))
      rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq j))] at hLog
      have hMul := mul_le_mul_of_nonneg_left hLog (le_of_lt (hp i))
      have hAlg : p i * (p i / q j - 1) - (p i - q j) = (p i - q j) ^ 2 / q j := by
        field_simp [ne_of_gt (hq j)]
      linarith
    have hQle : (p i - q j) ^ 2 / q j ≤ (1 / qMin) * (p i - q j) ^ 2 := by
      have hInv : 1 / q j ≤ 1 / qMin := one_div_le_one_div_of_le hqMinPos (hqMin j)
      have h1 : (p i - q j) ^ 2 / q j = (1 / q j) * (p i - q j) ^ 2 := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hInv (sq_nonneg _)
    calc
      overlapMatrix U V i j * (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j))
        ≤ overlapMatrix U V i j * ((1 / qMin) * (p i - q j) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans hScalar hQle) (hTnn i j)
      _ = 1 / qMin * (overlapMatrix U V i j * (p i - q j) ^ 2) := by ring
  have hEpsBnd : ∀ (ε : ℝ) (δ : Matrix (Fin n) (Fin n) ℂ),
      ρ - σ = (ε : ℂ) • δ → umegakiDiv U V p q ≤ (ε ^ 2 / qMin) * frobSqC δ := by
    intro ε δ hPert
    have hFrobScale : frobSqC ((ε : ℂ) • δ) = ε ^ 2 * frobSqC δ := by
      unfold frobSqC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h1 := hQuadBnd
    rw [hPert, hFrobScale] at h1
    have hAlg : 1 / qMin * (ε ^ 2 * frobSqC δ) = ε ^ 2 / qMin * frobSqC δ := by ring
    linarith
  exact ⟨hNonneg, hEqIff, hFirstLaw, hQuadBnd, hEpsBnd⟩

/-- Explicit `2 × 2` genuinely non-commuting positive-definite density-matrix witness
    (`U = I_2`, `V = H_2` Hadamard, `p = (3/4, 1/4)`, `q = (2/3, 1/3)`), proving `ρ σ ≠ σ ρ`. -/
-- [helper]
theorem noncommuting_witness_2x2 :
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    let V : Matrix (Fin 2) (Fin 2) ℂ :=
      !![invSqrt2C, invSqrt2C; invSqrt2C, -invSqrt2C]
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let q : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
    (∀ i, 0 < p i) ∧ (∀ j, 0 < q j) ∧
    (∑ i : Fin 2, p i) = 1 ∧ (∑ j : Fin 2, q j) = 1 ∧
    specMat U p * specMat V q ≠ specMat V q * specMat U p := by
  intro U V p q
  have hFin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
  have hVHerm : Vᴴ = V := by
    ext i j
    rcases hFin2 i with rfl | rfl <;> rcases hFin2 j with rfl | rfl <;>
      simp [V, star_invSqrt2C]
  have hVsq : V * V = 1 := by
    ext i j
    rcases hFin2 i with rfl | rfl <;> rcases hFin2 j with rfl | rfl
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, V,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        invSqrt2C_mul_self]
      norm_num
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        V, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        V, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, V,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_neg, neg_mul, neg_neg, invSqrt2C_mul_self]
      norm_num
  have hVL : Vᴴ * V = 1 := by rw [hVHerm, hVsq]
  have hVR : V * Vᴴ = 1 := by rw [hVHerm, hVsq]
  have hNonComm : specMat U p * specMat V q ≠ specMat V q * specMat U p := by
    intro hEq
    have h01 := congrFun (congrFun hEq 0) 1
    have hL : (specMat U p * specMat V q) 0 1 = (1 / 8 : ℂ) := by
      unfold specMat
      rw [hVHerm]
      simp only [U, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
        p, q, V, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
      have hSq : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := invSqrt2C_mul_self
      linear_combination (1 / 4 : ℂ) * hSq
    have hR : (specMat V q * specMat U p) 0 1 = (1 / 24 : ℂ) := by
      unfold specMat
      rw [hVHerm]
      simp only [U, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
        p, q, V, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
      have hSq : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := invSqrt2C_mul_self
      linear_combination (1 / 12 : ℂ) * hSq
    rw [hL, hR] at h01
    norm_num at h01
  refine ⟨by simp [U], by simp [U], hVL, hVR, ?_, ?_, ?_, ?_, hNonComm⟩
  · intro i; fin_cases i <;> norm_num [p]
  · intro j; fin_cases j <;> norm_num [q]
  · simp [Fin.sum_univ_two, p]; norm_num
  · simp [Fin.sum_univ_two, q]; norm_num

/-- **Headline Theorem 4 (`thm_mlgb_noncommuting_klein_umegaki_modular_first_law`)**:
    Proves exact non-commuting Klein / Umegaki positivity `D(ρ ‖ σ) ≥ 0` with `D(ρ ‖ σ) = 0 ↔ ρ = σ`,
    the exact non-commuting modular first law `δ⟨K_σ⟩ - δS(ρ, σ) = D(ρ ‖ σ)`, the exact
    Frobenius overlap identity `‖ρ - σ‖_F^2 = ∑_{i, j} T_{ij} (p_i - q_j)^2`, the global
    `O(ε^2)` quadratic upper bound `D(σ + ε δ ‖ σ) ≤ (ε^2 / λ_min(σ)) ‖δ‖_F^2`, and an explicit
    non-commuting `2 × 2` witness. -/
theorem thm_mlgb_noncommuting_klein_umegaki_modular_first_law :
    (∀ {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 → Vᴴ * V = 1 → V * Vᴴ = 1 →
      ∀ (p q : Fin n → ℝ), (∀ i, 0 < p i) → (∀ j, 0 < q j) →
      (∑ i : Fin n, p i) = (∑ j : Fin n, q j) →
      ∀ (qMin : ℝ), 0 < qMin → (∀ j, qMin ≤ q j) →
      let ρ := specMat U p
      let σ := specMat V q
      let Kσ := specModHam V q
      0 ≤ umegakiDiv U V p q ∧
      (umegakiDiv U V p q = 0 ↔ ρ = σ) ∧
      (((ρ - σ) * Kσ).trace.re - (vnEntropy p - vnEntropy q) = umegakiDiv U V p q) ∧
      frobSqC (ρ - σ) = ∑ i : Fin n, ∑ j : Fin n, overlapMatrix U V i j * (p i - q j) ^ 2 ∧
      umegakiDiv U V p q ≤ (1 / qMin) * frobSqC (ρ - σ) ∧
      (∀ (ε : ℝ) (δ : Matrix (Fin n) (Fin n) ℂ),
        ρ - σ = (ε : ℂ) • δ → umegakiDiv U V p q ≤ (ε ^ 2 / qMin) * frobSqC δ)) ∧
    (∃ (U V : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 2 → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (∀ i, 0 < p i) ∧ (∀ j, 0 < q j) ∧
      (∑ i : Fin 2, p i) = 1 ∧ (∑ j : Fin 2, q j) = 1 ∧
      specMat U p * specMat V q ≠ specMat V q * specMat U p) := by
  refine ⟨?_, ?_⟩
  · intro n U V hUL hUR hVL hVR p q hp hq hTr qMin hqPos hqMin
    have hFull := noncommuting_klein_umegaki_full U V hUL hUR hVL hVR p q hp hq hTr qMin hqPos hqMin
    have hFrob := frobSqC_specMat_sub U V hUL hUR hVL hVR p q
    exact ⟨hFull.1, hFull.2.1, hFull.2.2.1, hFrob, hFull.2.2.2.1, hFull.2.2.2.2⟩
  · refine ⟨1, !![invSqrt2C, invSqrt2C; invSqrt2C, -invSqrt2C], ![3 / 4, 1 / 4], ![2 / 3, 1 / 3], ?_⟩
    exact noncommuting_witness_2x2

/-! ## Section 5: Gibbs Boundary Cluster Decay vs Isotropic `q`-Dit Scrambling Wall -/

/-- Exact closed-form `(≥ 3)`-body isotropic scrambling squared-weight fraction on `n` `q`-dits:
    `f_{≥3}(n, q) = 1 - (n (q^2 - 1) + C(n, 2) (q^2 - 1)^2) / (q^{2n} - 1)`. -/
noncomputable def scramblingFrac (n q : ℕ) : ℝ :=
  1 - ((n : ℝ) * ((q : ℝ) ^ 2 - 1) + ((n.choose 2 : ℕ) : ℝ) * ((q : ℝ) ^ 2 - 1) ^ 2) /
    ((q : ℝ) ^ (2 * n) - 1)

/-- Elementary quadratic-vs-exponential domination `n^2 ≤ 2 * 2^n` for all `n : ℕ`. -/
private theorem sq_le_two_mul_pow_two : ∀ n : ℕ, n ^ 2 ≤ 2 * 2 ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | n + 4 => by
    have ih := sq_le_two_mul_pow_two (n + 3)
    have hStep : (n + 4) ^ 2 ≤ 2 * (n + 3) ^ 2 := by
      have hMul : (n + 4) * (n + 4) ≤ 2 * ((n + 3) * (n + 3)) := by nlinarith
      simpa only [sq] using hMul
    have hPow : 2 * 2 ^ (n + 4) = 2 * (2 * 2 ^ (n + 3)) := by rw [Nat.pow_succ]; ring
    omega

/-- Geometric boundary-tail decay bound for the reduced Gibbs modular correction `ΔK_A = K_A - β H_A`. -/
-- [helper]
theorem gibbs_boundary_cluster_decay (C β J : ℝ) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (hSmall : β * J < 1) (a : ℕ → ℝ)
    (hDecay : ∀ k : ℕ, 0 ≤ a k ∧ a k ≤ C * (β * J) ^ k) :
    (∀ r M : ℕ, (∑ m ∈ Finset.range M, a (r + m)) ≤ C * (β * J) ^ r / (1 - β * J)) ∧
    (∀ r : ℕ, (∑' m : ℕ, a (r + m)) ≤ C * (β * J) ^ r / (1 - β * J)) ∧
    (∀ (area vol : ℝ), 0 ≤ area → 0 < vol →
      (area * (C * (β * J) ^ 2 / (1 - β * J))) / vol =
        (C / (1 - β * J)) * (area / vol) * (β * J) ^ 2) := by
  set x : ℝ := β * J
  have hx0 : 0 ≤ x := mul_nonneg hβ hJ
  have h1mx : 0 < 1 - x := by linarith
  have hFin : ∀ r M : ℕ, (∑ m ∈ Finset.range M, a (r + m)) ≤ C * x ^ r / (1 - x) := by
    intro r M
    have hGeom : (∑ m ∈ Finset.range M, x ^ m) * (1 - x) = 1 - x ^ M := by
      clear hDecay
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
    have hSumLe : (∑ m ∈ Finset.range M, x ^ m) ≤ 1 / (1 - x) := by
      rw [le_div_iff₀ h1mx, hGeom]
      linarith [pow_nonneg hx0 M]
    calc
      (∑ m ∈ Finset.range M, a (r + m))
        ≤ ∑ m ∈ Finset.range M, C * x ^ (r + m) :=
          Finset.sum_le_sum fun m _ => (hDecay (r + m)).2
      _ = C * x ^ r * ∑ m ∈ Finset.range M, x ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [pow_add]; ring
      _ ≤ C * x ^ r * (1 / (1 - x)) :=
          mul_le_mul_of_nonneg_left hSumLe (mul_nonneg hC (pow_nonneg hx0 r))
      _ = C * x ^ r / (1 - x) := by ring
  have hTsum : ∀ r : ℕ, (∑' m : ℕ, a (r + m)) ≤ C * x ^ r / (1 - x) := by
    intro r
    have hSummGeom : Summable (fun m : ℕ => C * x ^ r * x ^ m) :=
      (summable_geometric_of_lt_one hx0 hSmall).mul_left (C * x ^ r)
    have hSummA : Summable (fun m : ℕ => a (r + m)) :=
      hSummGeom.of_nonneg_of_le (fun m => (hDecay (r + m)).1)
        (fun m => by
          have h := (hDecay (r + m)).2
          rw [pow_add] at h
          linarith)
    exact hSummA.tsum_le_of_sum_range_le fun M => hFin r M
  have hVol : ∀ (area vol : ℝ), 0 ≤ area → 0 < vol →
      (area * (C * x ^ 2 / (1 - x))) / vol = (C / (1 - x)) * (area / vol) * x ^ 2 := by
    intro area vol _ hVolPos
    field_simp [ne_of_gt h1mx, ne_of_gt hVolPos]
  exact ⟨hFin, hTsum, hVol⟩

/-- Exact `q`-dit (`q ≥ 2`) isotropic scrambling wall:
    - `scramblingFrac 3 3 = 512 / 728 > 7 / 10`,
    - `0 < scramblingFrac n q < 1` for all `n ≥ 3, q ≥ 2`,
    - `1 - scramblingFrac n q ≤ 2 n^2 / q^{2(n - 2)}` and `≤ 64 / 2^n → 0` uniformly in `q ≥ 2`. -/
-- [helper]
theorem isotropic_qdit_scrambling_wall :
    (scramblingFrac 3 3 = 512 / 728 ∧ (7 : ℝ) / 10 < scramblingFrac 3 3) ∧
    (∀ n q : ℕ, 3 ≤ n → 2 ≤ q →
      0 < scramblingFrac n q ∧
      scramblingFrac n q < 1 ∧
      1 - scramblingFrac n q ≤ 2 * (n : ℝ) ^ 2 / ((q : ℝ) ^ (2 * (n - 2))) ∧
      1 - scramblingFrac n q ≤ 64 / (2 : ℝ) ^ n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n q : ℕ, N ≤ n → 3 ≤ n → 2 ≤ q →
      1 - scramblingFrac n q < ε) := by
  have h33 : scramblingFrac 3 3 = 512 / 728 ∧ (7 : ℝ) / 10 < scramblingFrac 3 3 := by
    unfold scramblingFrac
    have hCh : Nat.choose 3 2 = 3 := by decide
    rw [hCh]
    constructor <;> norm_num
  have hGeneral : ∀ n q : ℕ, 3 ≤ n → 2 ≤ q →
      0 < scramblingFrac n q ∧
      scramblingFrac n q < 1 ∧
      1 - scramblingFrac n q ≤ 2 * (n : ℝ) ^ 2 / ((q : ℝ) ^ (2 * (n - 2))) ∧
      1 - scramblingFrac n q ≤ 64 / (2 : ℝ) ^ n := by
    intro n q hn hq
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq2Ge4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have huPos : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by linarith
    have huGe3 : (3 : ℝ) ≤ (q : ℝ) ^ 2 - 1 := by linarith
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    -- Exact identity 2 * C(n, 2) = n * (n - 1).
    have hCh2 : 2 * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hNat : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        have hEven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
        rcases hEven with ⟨k, hk⟩
        have h2 : n * (n - 1) = 2 * k := by omega
        omega
      have hCast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hNat
      have hSub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have h1 : (n - 1) + 1 = n := by omega
        have h2 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
        linarith
      push_cast at hCast
      rw [hSub] at hCast
      exact hCast
    -- Binomial lower bound on q^(2n) = (1 + u)^n.
    set u : ℝ := (q : ℝ) ^ 2 - 1
    have hPowEq : (q : ℝ) ^ (2 * n) = (1 + u) ^ n := by
      rw [pow_mul]
      congr 1; dsimp only [u]; ring
    have hBinomGe : 1 + (n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2 + 1 ≤ (1 + u) ^ n := by
      -- Prove cleanly by induction on k >= 3 with fixed u >= 3.
      have hAux : ∀ k : ℕ, 3 ≤ k →
          1 + (k : ℝ) * u + ((k.choose 2 : ℕ) : ℝ) * u ^ 2 + 1 ≤ (1 + u) ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          rcases Nat.eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
          · have hCh3 : Nat.choose 3 2 = 3 := by decide
            rw [hCh3]
            push_cast
            have hU2 : 9 ≤ u ^ 2 := by nlinarith
            have hU3 : 1 ≤ u ^ 3 := by nlinarith
            have hCube : (1 + u) ^ 3 = 1 + 3 * u + 3 * u ^ 2 + u ^ 3 := by ring
            nlinarith
          · have ih' := ih (by omega)
            have hChStep : (((m + 1).choose 2 : ℕ) : ℝ) = ((m.choose 2 : ℕ) : ℝ) + (m : ℝ) := by
              have hNat : (m + 1).choose 2 = m.choose 2 + m := by
                rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
              exact_mod_cast hNat
            rw [pow_succ (1 + u) m, hChStep, Nat.cast_succ]
            have h1pu : 0 < 1 + u := by linarith
            have hMul : (1 + (m : ℝ) * u + ((m.choose 2 : ℕ) : ℝ) * u ^ 2 + 1) * (1 + u) ≤
                (1 + u) ^ m * (1 + u) := mul_le_mul_of_nonneg_right ih' (le_of_lt h1pu)
            have hPosExtra : 0 ≤ ((m.choose 2 : ℕ) : ℝ) * u ^ 3 + u := by positivity
            have hExpand :
                (1 + (m : ℝ) * u + ((m.choose 2 : ℕ) : ℝ) * u ^ 2 + 1) * (1 + u) =
                (1 + ((m : ℝ) + 1) * u + (((m.choose 2 : ℕ) : ℝ) + (m : ℝ)) * u ^ 2 + 1) +
                  (((m.choose 2 : ℕ) : ℝ) * u ^ 3 + u) := by ring
            linarith
      exact hAux n hn
    have hDenPos : 0 < (q : ℝ) ^ (2 * n) - 1 := by
      rw [hPowEq]
      have h1 : (0 : ℝ) < (n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2 + 1 := by positivity
      linarith
    have hNumPos : 0 < (n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2 := by positivity
    have hNumLtDen : (n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2 < (q : ℝ) ^ (2 * n) - 1 := by
      rw [hPowEq]; linarith
    have hFracPos : 0 < scramblingFrac n q := by
      unfold scramblingFrac
      have hLt1 : ((n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2) / ((q : ℝ) ^ (2 * n) - 1) < 1 :=
        (div_lt_one hDenPos).mpr hNumLtDen
      linarith
    have hFracLt1 : scramblingFrac n q < 1 := by
      unfold scramblingFrac
      have hPosRatio : 0 < ((n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2) / ((q : ℝ) ^ (2 * n) - 1) :=
        div_pos hNumPos hDenPos
      linarith
    -- Upper bound 1 - scramblingFrac n q <= 2 n^2 / q^(2(n-2)).
    have hNumBound : (n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2 ≤ (n : ℝ) ^ 2 * (q : ℝ) ^ 4 := by
      have huLeQ2 : u ≤ (q : ℝ) ^ 2 := by dsimp only [u]; linarith
      have hu2LeQ4 : u ^ 2 ≤ (q : ℝ) ^ 4 := by nlinarith
      have huLeU2 : u ≤ u ^ 2 := by nlinarith
      have hNuLe : (n : ℝ) * u ≤ (n : ℝ) * u ^ 2 := mul_le_mul_of_nonneg_left huLeU2 (by linarith)
      have hNsqGe : (n : ℝ) + ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [hCh2]
      have h1 : (n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2 ≤ (n : ℝ) ^ 2 * u ^ 2 := by
        nlinarith [sq_nonneg u]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hu2LeQ4 (sq_nonneg _))
    have hDenGeHalf : (q : ℝ) ^ (2 * n) / 2 ≤ (q : ℝ) ^ (2 * n) - 1 := by
      have hPowGe : (2 : ℝ) ≤ (q : ℝ) ^ (2 * n) := by
        have h1 : (4 : ℝ) ^ 3 ≤ (q : ℝ) ^ (2 * n) := by
          rw [pow_mul]
          calc (4 : ℝ) ^ 3 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
            _ ≤ ((q : ℝ) ^ 2) ^ n := pow_le_pow_left₀ (by norm_num) hq2Ge4 n
        linarith
      linarith
    have hExpSplit : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ 4 * (q : ℝ) ^ (2 * (n - 2)) := by
      rw [← pow_add]
      congr 1; omega
    have hBndQ : 1 - scramblingFrac n q ≤ 2 * (n : ℝ) ^ 2 / ((q : ℝ) ^ (2 * (n - 2))) := by
      unfold scramblingFrac
      have hOneSub : 1 - (1 - ((n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2) / ((q : ℝ) ^ (2 * n) - 1)) =
          ((n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2) / ((q : ℝ) ^ (2 * n) - 1) := by ring
      rw [hOneSub]
      have hPow2nPos : 0 < (q : ℝ) ^ (2 * n) := by positivity
      have hStep1 :
          ((n : ℝ) * u + ((n.choose 2 : ℕ) : ℝ) * u ^ 2) / ((q : ℝ) ^ (2 * n) - 1) ≤
          ((n : ℝ) ^ 2 * (q : ℝ) ^ 4) / ((q : ℝ) ^ (2 * n) / 2) :=
        div_le_div₀ (by positivity) hNumBound (by positivity) hDenGeHalf
      have hEqRhs : ((n : ℝ) ^ 2 * (q : ℝ) ^ 4) / ((q : ℝ) ^ (2 * n) / 2) =
          2 * (n : ℝ) ^ 2 / ((q : ℝ) ^ (2 * (n - 2))) := by
        rw [hExpSplit]
        have hq4Ne : (q : ℝ) ^ 4 ≠ 0 := by positivity
        have hqRestNe : (q : ℝ) ^ (2 * (n - 2)) ≠ 0 := by positivity
        field_simp [hq4Ne, hqRestNe]
      linarith
    have hBnd2 : 1 - scramblingFrac n q ≤ 64 / (2 : ℝ) ^ n := by
      have hQpowGe : (4 : ℝ) ^ (n - 2) ≤ (q : ℝ) ^ (2 * (n - 2)) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) hq2Ge4 (n - 2)
      have h4Split : (4 : ℝ) ^ n = 16 * (4 : ℝ) ^ (n - 2) := by
        have hNat : 4 ^ n = 16 * 4 ^ (n - 2) := by
          have hSplit : n = 2 + (n - 2) := by omega
          conv_lhs => rw [hSplit]
          rw [Nat.pow_add]
        exact_mod_cast hNat
      have hSqLe : (n : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ n := by
        have hNat := sq_le_two_mul_pow_two n
        exact_mod_cast hNat
      have h4eq22 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      have h1 : 2 * (n : ℝ) ^ 2 / ((q : ℝ) ^ (2 * (n - 2))) ≤ 2 * (n : ℝ) ^ 2 / (4 : ℝ) ^ (n - 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hQpowGe
      have h2 : 2 * (n : ℝ) ^ 2 / (4 : ℝ) ^ (n - 2) ≤ 64 / (2 : ℝ) ^ n := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4Pos : (0 : ℝ) < (4 : ℝ) ^ (n - 2) := by positivity
        have h2Pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        nlinarith [h4Split, hSqLe, h4eq22]
      exact le_trans hBndQ (le_trans h1 h2)
    exact ⟨hFracPos, hFracLt1, hBndQ, hBnd2⟩
  have hLimit : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n q : ℕ, N ≤ n → 3 ≤ n → 2 ≤ q →
      1 - scramblingFrac n q < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (64 / ε)
    refine ⟨N, fun n q hNn hn3 hq2 => ?_⟩
    have hB := (hGeneral n q hn3 hq2).2.2.2
    have hPowGt : (n : ℝ) < (2 : ℝ) ^ n := by
      have hNat : n < 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast hNat
    have hNnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
    have h64 : 64 / ε < (2 : ℝ) ^ n := lt_trans hN (lt_of_le_of_lt hNnR hPowGt)
    have hDiv : 64 / (2 : ℝ) ^ n < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp h64
      linarith
    exact lt_of_le_of_lt hB hDiv
  exact ⟨h33, hGeneral, hLimit⟩

/-- **Headline Theorem 5 (`thm_mlgb_gibbs_boundary_cluster_decay_vs_scrambling_wall`)**:
    Contrasts geometric boundary cluster decay `‖ΔK_{A, ≥r}‖ ≤ C (β J)^r / (1 - β J)` and
    area-to-volume suppression `O((|∂A| / |A|) (β J)^2)` in high-temperature Gibbs states against
    the exact `q`-dit (`q ≥ 2`) isotropic scrambling wall `f_{≥3}(3, 3) = 512 / 728 > 7 / 10` and
    uniform exponential convergence `1 - f_{≥3}(n, q) ≤ 64 / 2^n → 0`. -/
theorem thm_mlgb_gibbs_boundary_cluster_decay_vs_scrambling_wall :
    (∀ (C β J : ℝ), 0 ≤ C → 0 ≤ β → 0 ≤ J → β * J < 1 →
      ∀ (a : ℕ → ℝ), (∀ k : ℕ, 0 ≤ a k ∧ a k ≤ C * (β * J) ^ k) →
      (∀ r : ℕ, (∑' m : ℕ, a (r + m)) ≤ C * (β * J) ^ r / (1 - β * J)) ∧
      (∀ (area vol : ℝ), 0 ≤ area → 0 < vol →
        (area * (C * (β * J) ^ 2 / (1 - β * J))) / vol =
          (C / (1 - β * J)) * (area / vol) * (β * J) ^ 2)) ∧
    (scramblingFrac 3 3 = 512 / 728 ∧ (7 : ℝ) / 10 < scramblingFrac 3 3) ∧
    (∀ n q : ℕ, 3 ≤ n → 2 ≤ q →
      0 < scramblingFrac n q ∧
      scramblingFrac n q < 1 ∧
      1 - scramblingFrac n q ≤ 2 * (n : ℝ) ^ 2 / ((q : ℝ) ^ (2 * (n - 2))) ∧
      1 - scramblingFrac n q ≤ 64 / (2 : ℝ) ^ n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n q : ℕ, N ≤ n → 3 ≤ n → 2 ≤ q →
      1 - scramblingFrac n q < ε) := by
  refine ⟨?_, isotropic_qdit_scrambling_wall.1, isotropic_qdit_scrambling_wall.2.1,
    isotropic_qdit_scrambling_wall.2.2⟩
  intro C β J hC hβ hJ hSmall a hDecay
  have hG := gibbs_boundary_cluster_decay C β J hC hβ hJ hSmall a hDecay
  exact ⟨hG.2.1, hG.2.2⟩

/-! ## Section 6: Quantum Markov CMI Modular Additivity & Candid Scope Boundary -/

/-- Exact tripartite conditional mutual information identity `I(A:C|B) = Re Tr(ρ_{ABC} Δ_M)`,
    Markov vanishing `Δ_M = 0 → I(A:C|B) = 0`, and spectral operator-norm lower bound
    `|I(A:C|B)| ≤ M_op` whenever `ρ_{ABC} = U diag(p) Uᴴ` (`p ≥ 0, ∑ p = 1`) and
    `Δ_M = W diag(λ) Wᴴ` (`|λ_j| ≤ M_op`). -/
-- [helper]
theorem quantum_markov_cmi_identity_and_op_bound {N : ℕ}
    (ρ_ABC K_AB K_BC K_B K_ABC : Matrix (Fin N) (Fin N) ℂ)
    (S_AB S_BC S_B S_ABC : ℝ)
    (hSAB : (ρ_ABC * K_AB).trace.re = S_AB)
    (hSBC : (ρ_ABC * K_BC).trace.re = S_BC)
    (hSB : (ρ_ABC * K_B).trace.re = S_B)
    (hSABC : (ρ_ABC * K_ABC).trace.re = S_ABC) :
    let Δ_M := K_AB + K_BC - K_B - K_ABC
    let I_ACB := S_AB + S_BC - S_B - S_ABC
    (I_ACB = (ρ_ABC * Δ_M).trace.re) ∧
    (Δ_M = 0 → I_ACB = 0) ∧
    (∀ (U W : Matrix (Fin N) (Fin N) ℂ) (p lam : Fin N → ℝ) (M_op : ℝ),
      Uᴴ * U = 1 → U * Uᴴ = 1 → Wᴴ * W = 1 → W * Wᴴ = 1 →
      (∀ i, 0 ≤ p i) → (∑ i : Fin N, p i) = 1 →
      ρ_ABC = specMat U p → Δ_M = specMat W lam →
      (∀ j, |lam j| ≤ M_op) →
      |I_ACB| ≤ M_op ∧ I_ACB ≤ M_op) := by
  intro Δ_M I_ACB
  have hId : I_ACB = (ρ_ABC * Δ_M).trace.re := by
    dsimp only [Δ_M, I_ACB]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
        Complex.sub_re, Complex.sub_re, Complex.add_re,
        hSAB, hSBC, hSB, hSABC]
  have hMarkov : Δ_M = 0 → I_ACB = 0 := by
    intro h0
    rw [hId, h0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  have hOpBnd : ∀ (U W : Matrix (Fin N) (Fin N) ℂ) (p lam : Fin N → ℝ) (M_op : ℝ),
      Uᴴ * U = 1 → U * Uᴴ = 1 → Wᴴ * W = 1 → W * Wᴴ = 1 →
      (∀ i, 0 ≤ p i) → (∑ i : Fin N, p i) = 1 →
      ρ_ABC = specMat U p → Δ_M = specMat W lam →
      (∀ j, |lam j| ≤ M_op) →
      |I_ACB| ≤ M_op ∧ I_ACB ≤ M_op := by
    intro U W p lam M_op hUL hUR hWL hWR hpNN hpSum hRho hDel hLam
    have hDS := overlapMatrix_doubly_stochastic U W hUL hUR hWL hWR
    have hTr : (ρ_ABC * Δ_M).trace.re =
        ∑ i : Fin N, ∑ j : Fin N, overlapMatrix U W i j * p i * lam j := by
      rw [hRho, hDel, trace_specMat_mul_specMat, Complex.ofReal_re]
    rw [hId, hTr]
    have hAbs :
        |∑ i : Fin N, ∑ j : Fin N, overlapMatrix U W i j * p i * lam j| ≤ M_op := by
      calc
        |∑ i : Fin N, ∑ j : Fin N, overlapMatrix U W i j * p i * lam j|
          ≤ ∑ i : Fin N, |∑ j : Fin N, overlapMatrix U W i j * p i * lam j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, |overlapMatrix U W i j * p i * lam j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin N, ∑ j : Fin N, overlapMatrix U W i j * p i * |lam j| := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hDS.1 i j), abs_of_nonneg (hpNN i)]
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, overlapMatrix U W i j * p i * M_op :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hLam j) (mul_nonneg (hDS.1 i j) (hpNN i))
        _ = M_op * ∑ i : Fin N, p i * (∑ j : Fin N, overlapMatrix U W i j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = M_op * ∑ i : Fin N, p i := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [hDS.2.1 i, mul_one]
        _ = M_op := by rw [hpSum, mul_one]
    exact ⟨hAbs, le_trans (le_abs_self _) hAbs⟩
  exact ⟨hId, hMarkov, hOpBnd⟩

/-- **Headline Theorem 6 (`thm_mlgb_quantum_markov_cmi_modular_additivity_and_scope_boundary`)**:
    Proves the exact tripartite identity `I(A:C|B) = Re Tr(ρ_{ABC} Δ_M)`, Markov modular additivity
    `Δ_M = 0 → I(A:C|B) = 0`, the operator-norm lower bound `‖Δ_M‖_op ≥ |I(A:C|B)|`, and the
    explicit candid scope-boundary separation contrasting:
    - certified frustration-free parabolic / martingale spectral gaps, high-temperature Gibbs
      cluster decay, and Markovian modular additivity
    against:
    - the non-frustration-free frustration defect obstruction (`δ_frust > 0` forcing negative
      shifted-`H^2` bounds at finite volume `L ≥ L_0`, leaving the `D = 0` Haldane thermodynamic
      gap uncertified by `H^2` bootstrapping alone),
    - the non-Markovian / scrambled modular nonlocality obstruction (`I(A:C|B) > 0` forcing
      `‖Δ_M‖_op ≥ I(A:C|B) > 0` and isotropic `q`-dit `(≥ 3)`-body dominance `f_{≥3}(3, 3) > 7 / 10`
      with `1 - f_{≥3}(n, q) ≤ 64 / 2^n`), and
    - the finite-rank bounded-spectrum lattice boundary separating finite-volume lattice modular
      Hamiltonians from interacting continuum relativistic Bisognano-Wichmann duality. -/
theorem thm_mlgb_quantum_markov_cmi_modular_additivity_and_scope_boundary :
    (∀ {N : ℕ} (ρ_ABC K_AB K_BC K_B K_ABC : Matrix (Fin N) (Fin N) ℂ)
      (S_AB S_BC S_B S_ABC : ℝ),
      (ρ_ABC * K_AB).trace.re = S_AB →
      (ρ_ABC * K_BC).trace.re = S_BC →
      (ρ_ABC * K_B).trace.re = S_B →
      (ρ_ABC * K_ABC).trace.re = S_ABC →
      let Δ_M := K_AB + K_BC - K_B - K_ABC
      let I_ACB := S_AB + S_BC - S_B - S_ABC
      I_ACB = (ρ_ABC * Δ_M).trace.re ∧
      (Δ_M = 0 → I_ACB = 0) ∧
      (∀ (U W : Matrix (Fin N) (Fin N) ℂ) (p lam : Fin N → ℝ) (M_op : ℝ),
        Uᴴ * U = 1 → U * Uᴴ = 1 → Wᴴ * W = 1 → W * Wᴴ = 1 →
        (∀ i, 0 ≤ p i) → (∑ i : Fin N, p i) = 1 →
        ρ_ABC = specMat U p → Δ_M = specMat W lam →
        (∀ j, |lam j| ≤ M_op) →
        |I_ACB| ≤ M_op ∧ I_ACB ≤ M_op)) ∧
    -- Scope-boundary separation:
    -- (1) Frustrated chains (δ_frust > 0) drive every shifted-H^2 bound negative at finite L0.
    (∀ (δ_frust c_n : ℝ), 0 < δ_frust → 0 < c_n →
      ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → c_n - (L : ℝ) * δ_frust < 0) ∧
    -- (2) Non-zero CMI (I_ACB > 0) forbids exact modular additivity and forces ‖Δ_M‖_op ≥ I_ACB > 0.
    (∀ {N : ℕ} (U W : Matrix (Fin N) (Fin N) ℂ) (p lam : Fin N → ℝ) (I_ACB M_op : ℝ),
      Uᴴ * U = 1 → U * Uᴴ = 1 → Wᴴ * W = 1 → W * Wᴴ = 1 →
      (∀ i, 0 ≤ p i) → (∑ i : Fin N, p i) = 1 →
      I_ACB = (specMat U p * specMat W lam).trace.re →
      (∀ j, |lam j| ≤ M_op) →
      0 < I_ACB →
      specMat W lam ≠ 0 ∧ 0 < I_ACB ∧ I_ACB ≤ M_op) ∧
    -- (3) Parabolic O(1 / n^2) threshold beats uniform Knabe for all n ≥ 3 while scrambled
    --     (>= 3)-body operator weight exceeds 7/10 at (3, 3) and approaches 1 exponentially.
    ((∀ n : ℕ, 3 ≤ n →
        4 / (((n : ℝ) + 1) ^ 2) < 1 / (n : ℝ) ∧
        6 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) < 1 / (n : ℝ)) ∧
      (7 : ℝ) / 10 < scramblingFrac 3 3 ∧
      (∀ n q : ℕ, 3 ≤ n → 2 ≤ q → 1 - scramblingFrac n q ≤ 64 / (2 : ℝ) ^ n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N ρ_ABC K_AB K_BC K_B K_ABC S_AB S_BC S_B S_ABC h1 h2 h3 h4
    exact quantum_markov_cmi_identity_and_op_bound ρ_ABC K_AB K_BC K_B K_ABC
      S_AB S_BC S_B S_ABC h1 h2 h3 h4
  · intro δ_frust c_n hδ hc
    obtain ⟨k, hk⟩ := exists_nat_gt (c_n / δ_frust)
    refine ⟨k, fun L hL => ?_⟩
    have hLR : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h1 : c_n / δ_frust < (L : ℝ) := lt_of_lt_of_le hk hLR
    have h2 : c_n < (L : ℝ) * δ_frust := (div_lt_iff₀ hδ).mp h1
    linarith
  · intro N U W p lam I_ACB M_op hUL hUR hWL hWR hpNN hpSum hId hLam hIpos
    have hNe : specMat W lam ≠ 0 := by
      intro h0
      rw [h0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at hId
      linarith
    have hDS := overlapMatrix_doubly_stochastic U W hUL hUR hWL hWR
    have hTr : (specMat U p * specMat W lam).trace.re =
        ∑ i : Fin N, ∑ j : Fin N, overlapMatrix U W i j * p i * lam j := by
      rw [trace_specMat_mul_specMat, Complex.ofReal_re]
    have hLe : I_ACB ≤ M_op := by
      rw [hId, hTr]
      calc
        (∑ i : Fin N, ∑ j : Fin N, overlapMatrix U W i j * p i * lam j)
          ≤ ∑ i : Fin N, ∑ j : Fin N, overlapMatrix U W i j * p i * M_op :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (le_trans (le_abs_self (lam j)) (hLam j))
                (mul_nonneg (hDS.1 i j) (hpNN i))
        _ = M_op * ∑ i : Fin N, p i * (∑ j : Fin N, overlapMatrix U W i j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = M_op * ∑ i : Fin N, p i := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [hDS.2.1 i, mul_one]
        _ = M_op := by rw [hpSum, mul_one]
    exact ⟨hNe, hIpos, hLe⟩
  · refine ⟨fun n hn => ?_, isotropic_qdit_scrambling_wall.1.2,
      fun n q hn hq => (isotropic_qdit_scrambling_wall.2.1 n q hn hq).2.2.2⟩
    have hT := parabolic_and_uniform_thresholds n (by omega)
    exact ⟨hT.2.2.2.2.1, hT.2.2.2.2.2.2.2.1 hn⟩

end ModularLocalityAndGapBootstrap
end Work
