module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Shell Typicality, Envariance Uniqueness, and Reversible Measurement Boundaries

Scope: Five constructive algebraic, combinatorial, and model-theoretic theorems on finite-shell
record broadcasting, Zurek envariance, rational Born-weight uniqueness, and the sharp boundary
between deterministic reversible dynamics and single-shot stochastic actualization:
(1) Outward hyperbolic `{3,4,3,4}` shell growth floor `shellFloor D = 18 ^ D` (`18, 324, 5832,
    104976`), exponential classical record-redundancy scaling across independent outward branches,
    basis-record broadcast injectivity, and the exact linear no-cloning obstruction on `ℚ^2`;
(2) Exact Zurek envariance on the equal-amplitude bipartite Schmidt state `|0,0⟩ + |1,1⟩` over
    `Fin 2 × Fin 2` (system basis swap is nontrivial yet undone identically by environment swap),
    forcing every system-covariant, environment-invariant weight assignment to satisfy `w 0 = w 1`
    and (under normalization) uniquely `w 0 = 1 / 2 ∧ w 1 = 1 / 2`;
(3) Rational Born-weight uniqueness for unequal rational squared weights `p / (p + q)` and
    `q / (p + q)` (`p, q > 0`) via fine-graining into `p + q` equal-amplitude bipartite environment
    counters: pair-transposition envariance on `Fin (p + q) × Fin (p + q)` forces every
    system-transposition covariant, environment-transposition invariant bipartite weight rule `W`
    to assign equal weights across all `p + q` fine counters (`1 / (p + q)` under normalization)
    and uniquely assigns exact additive coarse-branch Born weights `p / (p + q)` and `q / (p + q)`;
(4) Sharp deterministic-bijection single-shot no-go theorem: any deterministic bijection
    `U : State → State` determines a unique trajectory from each initial state `s0`, forbids two
    distinct single-shot outcomes from the same deterministic state under any deterministic
    readout, and on any finite state space `Fin N` forces every orbit to be constructively
    eventually periodic (`∃ i j, i < j ∧ j ≤ N ∧ U^[i] s0 = U^[j] s0`) and purely periodic with
    period `1 ≤ T ≤ N` (`∀ t, U^[t + T] s0 = U^[t] s0`), ruling out internal generation of
    infinite Martin-Löf-random single-shot sequences without an external sampling axiom;
(5) Formal two-model independence proof (zero boolean-flag smuggling) constructing two measurement
    models sharing the exact same reversible bijection `U` and identical rational envariance
    weights `(p / (p + q), q / (p + q))`, where one satisfies unique single-shot actualization and
    the other preserves simultaneous unitary branch coexistence, isolating the irreducible Born
    sampling/actualization axiom.

Does not prove: A derivation of single-shot probabilistic collapse from unitary dynamics alone,
infinite-dimensional continuum measure theory on Hilbert space, or physical decoherence timescales
for specific laboratory Hamiltonians.

Five public headline theorems:
1. `Work.HyperbolicTypicalityBoundary.thm_htb_hyperbolic_shell_growth_and_record_redundancy`
2. `Work.HyperbolicTypicalityBoundary.thm_htb_equal_amplitude_envariance_symmetry`
3. `Work.HyperbolicTypicalityBoundary.thm_htb_rational_born_fine_graining_uniqueness`
4. `Work.HyperbolicTypicalityBoundary.thm_htb_deterministic_bijection_single_shot_no_go`
5. `Work.HyperbolicTypicalityBoundary.thm_htb_irreducible_born_axiom_separation`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace HyperbolicTypicalityBoundary

/-! ## Section 1: Hyperbolic Outward Shell Growth, Record Redundancy, and No-Cloning -/

/-- Outward shell growth floor `18 ^ D` for the four-dimensional `{3,4,3,4}` hyperbolic honeycomb. -/
def shellFloor (D : Nat) : Nat :=
  18 ^ D

/-- Total classical record copies produced when `R` independent outward branches expand to depth `D`. -/
def recordCopies (R D : Nat) : Nat :=
  R * shellFloor D

/-- Classical basis-record broadcast copying a fixed pointer outcome `b : Fin m` across `R`
    independent outward environment registers. -/
def broadcastRecord {m : Nat} (R : Nat) (b : Fin m) : Fin R → Fin m :=
  fun _ => b

/-- Every shell floor `18 ^ D` is strictly positive. -/
-- [helper]
theorem shellFloor_pos (D : Nat) : 0 < shellFloor D :=
  Nat.pow_pos (by decide : 0 < 18)

/-- Strict exponential growth of outward hyperbolic shell floors: `18 ^ D < 18 ^ (D + 1)`. -/
-- [helper]
theorem shellFloor_strict_mono (D : Nat) : shellFloor D < shellFloor (D + 1) := by
  unfold shellFloor
  rw [Nat.pow_succ]
  have hpos : 0 < 18 ^ D := Nat.pow_pos (by decide : 0 < 18)
  omega

/-- Exact outward shell floors for depths `D = 1, 2, 3, 4`. -/
-- [helper]
theorem shellFloor_exact_values :
    shellFloor 1 = 18 ∧
    shellFloor 2 = 324 ∧
    shellFloor 3 = 5832 ∧
    shellFloor 4 = 104976 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Each outward shell step multiplies classical record redundancy by `18`. -/
-- [helper]
theorem recordCopies_succ (R D : Nat) :
    recordCopies R (D + 1) = 18 * recordCopies R D := by
  unfold recordCopies shellFloor
  rw [Nat.pow_succ]
  ring

/-- Broadcasting a basis record across `R > 0` outward registers faithfully distinguishes pointer
    outcomes (`m = 2` binary, `m = 3` ternary, or any finite alphabet `m`). -/
-- [helper]
theorem broadcastRecord_injective {m : Nat} (R : Nat) (hR : 0 < R) :
    Function.Injective (broadcastRecord (m := m) R) := by
  intro b1 b2 h
  exact congrFun h ⟨0, hR⟩

/-- Exact linear no-cloning obstruction over `ℚ^2`: no additive map `C : (Fin 2 → ℚ) → (Fin 2 × Fin 2 → ℚ)`
    can satisfy `C v (i, j) = v i * v j` for all input states `v`. -/
-- [helper]
theorem no_linear_cloner_fin2 :
    ¬ ∃ C : (Fin 2 → ℚ) → (Fin 2 × Fin 2 → ℚ),
      (∀ v w p, C (fun i => v i + w i) p = C v p + C w p) ∧
      (∀ v i j, C v (i, j) = v i * v j) := by
  rintro ⟨C, hAdd, hClone⟩
  let e0 : Fin 2 → ℚ := fun i => if i = 0 then 1 else 0
  let e1 : Fin 2 → ℚ := fun i => if i = 1 then 1 else 0
  have hEq : C (fun i => e0 i + e1 i) (0, 1) = C e0 (0, 1) + C e1 (0, 1) :=
    hAdd e0 e1 (0, 1)
  rw [hClone, hClone, hClone] at hEq
  have h00 : e0 0 = 1 := rfl
  have h01 : e0 1 = 0 := rfl
  have h10 : e1 0 = 0 := rfl
  have h11 : e1 1 = 1 := rfl
  rw [h00, h01, h10, h11] at hEq
  norm_num at hEq

/-- Headline Theorem 1: Outward hyperbolic shell floor `18 ^ D` grows strictly exponentially with
    exact depth floors `(18, 324, 5832, 104976)`, multiplies classical binary/ternary pointer
    record redundancy by `18` per shell with faithful broadcast injectivity, and coexists with
    the exact linear no-cloning obstruction forbidding arbitrary unknown-state copying. -/
theorem thm_htb_hyperbolic_shell_growth_and_record_redundancy :
    (∀ D : Nat, shellFloor D < shellFloor (D + 1)) ∧
    (shellFloor 1 = 18 ∧ shellFloor 2 = 324 ∧ shellFloor 3 = 5832 ∧ shellFloor 4 = 104976) ∧
    (∀ R D : Nat, recordCopies R (D + 1) = 18 * recordCopies R D) ∧
    (∀ R D : Nat, 0 < R → recordCopies R D < recordCopies R (D + 1)) ∧
    (∀ R : Nat, 0 < R → Function.Injective (broadcastRecord (m := 2) R)) ∧
    (∀ R : Nat, 0 < R → Function.Injective (broadcastRecord (m := 3) R)) ∧
    (¬ ∃ C : (Fin 2 → ℚ) → (Fin 2 × Fin 2 → ℚ),
      (∀ v w p, C (fun i => v i + w i) p = C v p + C w p) ∧
      (∀ v i j, C v (i, j) = v i * v j)) := by
  refine ⟨shellFloor_strict_mono, shellFloor_exact_values, recordCopies_succ, ?_, ?_, ?_,
    no_linear_cloner_fin2⟩
  · intro R D hR
    unfold recordCopies
    exact Nat.mul_lt_mul_of_pos_left (shellFloor_strict_mono D) hR
  · intro R hR
    exact broadcastRecord_injective (m := 2) R hR
  · intro R hR
    exact broadcastRecord_injective (m := 3) R hR

/-! ## Section 2: Equal-Amplitude Bipartite Envariance Symmetry -/

/-- Basis swap `(0 ↔ 1)` on a two-level register `Fin 2`. -/
def swap2 : Fin 2 → Fin 2 :=
  fun i => if i = 0 then 1 else 0

/-- Exact equal-amplitude bipartite Schmidt state `|0,0⟩ + |1,1⟩` over `Fin 2 × Fin 2`. -/
def equalSchmidtState : Fin 2 × Fin 2 → ℚ :=
  fun x => if x.1 = x.2 then 1 else 0

/-- Local system swap `U_S ⊗ I_E` acting on bipartite states over `Fin 2 × Fin 2`. -/
def applySysSwap (ψ : Fin 2 × Fin 2 → ℚ) : Fin 2 × Fin 2 → ℚ :=
  fun x => ψ (swap2 x.1, x.2)

/-- Local environment counterswap `I_S ⊗ U_E` acting on bipartite states over `Fin 2 × Fin 2`. -/
def applyEnvSwap (ψ : Fin 2 × Fin 2 → ℚ) : Fin 2 × Fin 2 → ℚ :=
  fun x => ψ (x.1, swap2 x.2)

/-- `swap2` is an involution on `Fin 2`. -/
-- [helper]
theorem swap2_involutive (i : Fin 2) : swap2 (swap2 i) = i := by
  fin_cases i <;> rfl

/-- Exact Zurek envariance of `|0,0⟩ + |1,1⟩`: swapping system basis states is undone identically
    by swapping environment basis states, while the system swap alone alters the bipartite state. -/
-- [helper]
theorem equalSchmidtState_envariant :
    applyEnvSwap (applySysSwap equalSchmidtState) = equalSchmidtState ∧
    applySysSwap equalSchmidtState ≠ equalSchmidtState := by
  refine ⟨?_, ?_⟩
  · funext x
    rcases x with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    have h00 : applySysSwap equalSchmidtState (0, 0) = equalSchmidtState (0, 0) :=
      congrFun h (0, 0)
    have hL : applySysSwap equalSchmidtState (0, 0) = 0 := rfl
    have hR : equalSchmidtState (0, 0) = 1 := rfl
    rw [hL, hR] at h00
    norm_num at h00

/-- Headline Theorem 2: On the equal-amplitude bipartite Schmidt state `|0,0⟩ + |1,1⟩` over
    `Fin 2 × Fin 2`, system basis swap `(0 ↔ 1)` is nontrivial yet identically reversed by
    environment basis swap `(0 ↔ 1)`. Consequently:
    (a) any bipartite weight rule `W` that is system-swap covariant and environment-swap invariant
        assigns equal weights `W equalSchmidtState 0 = W equalSchmidtState 1`, and under
        normalization uniquely `(1/2, 1/2)`;
    (b) any permutation-invariant weight vector `w : Fin 2 → ℚ` satisfies `w 0 = w 1` and under
        `w 0 + w 1 = 1` uniquely `w 0 = 1/2 ∧ w 1 = 1/2`. -/
theorem thm_htb_equal_amplitude_envariance_symmetry :
    (applyEnvSwap (applySysSwap equalSchmidtState) = equalSchmidtState) ∧
    (applySysSwap equalSchmidtState ≠ equalSchmidtState) ∧
    (∀ W : (Fin 2 × Fin 2 → ℚ) → Fin 2 → ℚ,
      (∀ ψ i, W (applySysSwap ψ) i = W ψ (swap2 i)) →
      (∀ ψ i, W (applyEnvSwap ψ) i = W ψ i) →
      W equalSchmidtState 0 = W equalSchmidtState 1 ∧
      (W equalSchmidtState 0 + W equalSchmidtState 1 = 1 →
        W equalSchmidtState 0 = 1 / 2 ∧ W equalSchmidtState 1 = 1 / 2)) ∧
    (∀ w : Fin 2 → ℚ,
      (∀ i, w (swap2 i) = w i) →
      w 0 = w 1 ∧ (w 0 + w 1 = 1 → w 0 = 1 / 2 ∧ w 1 = 1 / 2)) := by
  refine ⟨equalSchmidtState_envariant.1, equalSchmidtState_envariant.2, ?_, ?_⟩
  · intro W hSys hEnv
    have hEq : W equalSchmidtState 0 = W equalSchmidtState 1 := by
      calc
        W equalSchmidtState 0
            = W (applyEnvSwap (applySysSwap equalSchmidtState)) 0 := by
              rw [equalSchmidtState_envariant.1]
        _ = W (applySysSwap equalSchmidtState) 0 := hEnv (applySysSwap equalSchmidtState) 0
        _ = W equalSchmidtState (swap2 0) := hSys equalSchmidtState 0
        _ = W equalSchmidtState 1 := rfl
    refine ⟨hEq, fun hNorm => ?_⟩
    constructor <;> linarith
  · intro w hSym
    have hEq : w 0 = w 1 := by
      have h := hSym 0
      change w 1 = w 0 at h
      exact h.symm
    refine ⟨hEq, fun hNorm => ?_⟩
    constructor <;> linarith

/-! ## Section 3: Rational Born-Weight Uniqueness via Fine-Grained Counters -/

/-- Elementary transposition on `Fin n` swapping `a` and `b` while fixing all other indices. -/
def swapFin {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

/-- Equal-amplitude fine-grained bipartite Schmidt state `∑_k |k, k⟩` on `Fin n × Fin n`. -/
def fineSchmidtState (n : Nat) : Fin n × Fin n → ℚ :=
  fun x => if x.1 = x.2 then 1 else 0

/-- Local system transposition action on `Fin n × Fin n`. -/
def applySysSwapFin {n : Nat} (a b : Fin n) (ψ : Fin n × Fin n → ℚ) : Fin n × Fin n → ℚ :=
  fun x => ψ (swapFin a b x.1, x.2)

/-- Local environment transposition action on `Fin n × Fin n`. -/
def applyEnvSwapFin {n : Nat} (a b : Fin n) (ψ : Fin n × Fin n → ℚ) : Fin n × Fin n → ℚ :=
  fun x => ψ (x.1, swapFin a b x.2)

/-- First coarse outcome branch: the `p` fine-grained counters with index `k < p`. -/
def coarseBranch0 (p q : Nat) : Finset (Fin (p + q)) :=
  Finset.univ.filter (fun k : Fin (p + q) => k.val < p)

/-- Second coarse outcome branch: the `q` fine-grained counters with index `p ≤ k`. -/
def coarseBranch1 (p q : Nat) : Finset (Fin (p + q)) :=
  Finset.univ.filter (fun k : Fin (p + q) => p ≤ k.val)

/-- Additive weight assigned to coarse branch 0 from fine-grained weights `wf`. -/
def coarseWeight0 (p q : Nat) (wf : Fin (p + q) → ℚ) : ℚ :=
  ∑ k ∈ coarseBranch0 p q, wf k

/-- Additive weight assigned to coarse branch 1 from fine-grained weights `wf`. -/
def coarseWeight1 (p q : Nat) (wf : Fin (p + q) → ℚ) : ℚ :=
  ∑ k ∈ coarseBranch1 p q, wf k

/-- `swapFin a b a = b`. -/
-- [helper]
theorem swapFin_left {n : Nat} (a b : Fin n) : swapFin a b a = b := by
  simp [swapFin]

/-- `swapFin a b b = a`. -/
-- [helper]
theorem swapFin_right {n : Nat} (a b : Fin n) : swapFin a b b = a := by
  unfold swapFin
  by_cases h : b = a
  · subst h
    simp
  · simp [h]

/-- `swapFin a b` is an involution on `Fin n`. -/
-- [helper]
theorem swapFin_involutive {n : Nat} (a b i : Fin n) :
    swapFin a b (swapFin a b i) = i := by
  unfold swapFin
  by_cases hia : i = a
  · subst hia
    by_cases hbi : b = i <;> simp [hbi]
  · by_cases hib : i = b
    · subst hib
      simp [hia]
    · simp [hia, hib]

/-- Elementary transposition `swapFin a b` packaged as a self-inverse bijection on `Fin n`. -/
def swapFinEquiv {n : Nat} (a b : Fin n) : Fin n ≃ Fin n where
  toFun := swapFin a b
  invFun := swapFin a b
  left_inv := swapFin_involutive a b
  right_inv := swapFin_involutive a b

/-- `swapFin a b` is injective on `Fin n`. -/
-- [helper]
theorem swapFin_injective {n : Nat} (a b : Fin n) : Function.Injective (swapFin a b) := by
  intro x y h
  have h' := congrArg (swapFin a b) h
  rw [swapFin_involutive, swapFin_involutive] at h'
  exact h'

/-- Exact transposition envariance of the equal-amplitude `n`-counter Schmidt state. -/
-- [helper]
theorem fineSchmidtState_envariant (n : Nat) (a b : Fin n) :
    applyEnvSwapFin a b (applySysSwapFin a b (fineSchmidtState n)) = fineSchmidtState n := by
  funext x
  unfold applyEnvSwapFin applySysSwapFin fineSchmidtState
  dsimp only
  by_cases hEq : x.1 = x.2
  · simp [hEq]
  · have hNe : swapFin a b x.1 ≠ swapFin a b x.2 :=
      fun h => hEq (swapFin_injective a b h)
    simp [hEq, hNe]

/-- Exact cardinality of coarse branch 0: `|coarseBranch0 p q| = p`. -/
-- [helper]
theorem coarseBranch0_card (p q : Nat) : (coarseBranch0 p q).card = p := by
  have hEq : (Finset.univ : Finset (Fin p)).card = (coarseBranch0 p q).card := by
    refine Finset.card_bij
      (fun (i : Fin p) _ =>
        (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ : Fin (p + q)))
      ?_ ?_ ?_
    · intro i _
      simp only [coarseBranch0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact i.isLt
    · intro i1 _ i2 _ h
      have hv : i1.val = i2.val := congrArg (Fin.val : Fin (p + q) → Nat) h
      exact Fin.ext hv
    · intro k hk
      simp only [coarseBranch0, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← hEq, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of coarse branch 1: `|coarseBranch1 p q| = q`. -/
-- [helper]
theorem coarseBranch1_card (p q : Nat) : (coarseBranch1 p q).card = q := by
  have hEq : (Finset.univ : Finset (Fin q)).card = (coarseBranch1 p q).card := by
    refine Finset.card_bij
      (fun (j : Fin q) _ =>
        (⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ : Fin (p + q)))
      ?_ ?_ ?_
    · intro j _
      simp only [coarseBranch1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.le_add_right p j.val
    · intro j1 _ j2 _ h
      have hv : p + j1.val = p + j2.val := congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel hv)
    · intro k hk
      simp only [coarseBranch1, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨k.val - p, ?_⟩, Finset.mem_univ _, ?_⟩
      · have hlt : k.val < p + q := k.isLt
        omega
      · apply Fin.ext
        dsimp only
        omega
  rw [← hEq, Finset.card_univ, Fintype.card_fin]

/-- Any system-transposition covariant, environment-transposition invariant bipartite weight rule `W`
    assigns equal weights to every pair of counters on `fineSchmidtState n`, derived directly from
    `fineSchmidtState_envariant`. -/
-- [helper]
theorem fineRule_equal_on_schmidt (n : Nat)
    (W : (Fin n × Fin n → ℚ) → Fin n → ℚ)
    (hSys : ∀ ψ (a b x : Fin n), W (applySysSwapFin a b ψ) (swapFin a b x) = W ψ x)
    (hEnv : ∀ ψ (a b x : Fin n), W (applyEnvSwapFin a b ψ) x = W ψ x)
    (a b : Fin n) :
    W (fineSchmidtState n) a = W (fineSchmidtState n) b := by
  calc
    W (fineSchmidtState n) a
        = W (applyEnvSwapFin a b (applySysSwapFin a b (fineSchmidtState n))) a := by
          rw [fineSchmidtState_envariant n a b]
    _ = W (applySysSwapFin a b (fineSchmidtState n)) a :=
          hEnv (applySysSwapFin a b (fineSchmidtState n)) a b a
    _ = W (applySysSwapFin a b (fineSchmidtState n)) (swapFin a b b) := by
          rw [swapFin_right]
    _ = W (fineSchmidtState n) b :=
          hSys (fineSchmidtState n) a b b

/-- Every pairwise-equal normalized rational weight vector on `Fin (p + q)` (`p + q > 0`)
    is uniquely uniform: `wf k = 1 / (p + q)`. -/
-- [helper]
theorem fineWeight_unique_uniform (p q : Nat) (hpos : 0 < p + q)
    (wf : Fin (p + q) → ℚ)
    (hEq : ∀ a b : Fin (p + q), wf a = wf b)
    (hNorm : ∑ k : Fin (p + q), wf k = 1) :
    ∀ k : Fin (p + q), wf k = 1 / ((p + q : Nat) : ℚ) := by
  intro k
  have hConst : ∀ j : Fin (p + q), wf j = wf k := fun j => hEq j k
  have hSum : ∑ j : Fin (p + q), wf j = ((p + q : Nat) : ℚ) * wf k := by
    calc
      ∑ j : Fin (p + q), wf j = ∑ _j : Fin (p + q), wf k :=
        Finset.sum_congr rfl (fun j _ => hConst j)
      _ = (Finset.univ : Finset (Fin (p + q))).card • wf k := Finset.sum_const _
      _ = ((p + q : Nat) : ℚ) * wf k := by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hProd : ((p + q : Nat) : ℚ) * wf k = 1 := by
    rw [← hSum, hNorm]
  have hne : ((p + q : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    wf k = 1 * wf k := (one_mul _).symm
    _ = (1 / ((p + q : Nat) : ℚ) * ((p + q : Nat) : ℚ)) * wf k := by
      rw [one_div_mul_cancel hne]
    _ = 1 / ((p + q : Nat) : ℚ) * (((p + q : Nat) : ℚ) * wf k) := by ring
    _ = 1 / ((p + q : Nat) : ℚ) * 1 := by rw [hProd]
    _ = 1 / ((p + q : Nat) : ℚ) := mul_one _

/-- Headline Theorem 3: Rational Born-weight uniqueness from fine-grained bipartite envariance.
    For any positive integers `p, q > 0`, the fine-grained `p + q` counter Schmidt state
    `fineSchmidtState (p + q)` is envariant under every pair transposition `swapFin a b`.
    Consequently, every bipartite weight rule `W` that is system-transposition covariant and
    environment-transposition invariant derives equal weights across all `p + q` counters on
    `fineSchmidtState (p + q)`, and under normalization uniquely assigns `1 / (p + q)` to each
    counter and exact additive coarse-branch Born weights `p / (p + q)` and `q / (p + q)`
    (summing to `1`). -/
theorem thm_htb_rational_born_fine_graining_uniqueness (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    (∀ a b : Fin (p + q),
      applyEnvSwapFin a b (applySysSwapFin a b (fineSchmidtState (p + q))) =
        fineSchmidtState (p + q)) ∧
    (∀ W : (Fin (p + q) × Fin (p + q) → ℚ) → Fin (p + q) → ℚ,
      (∀ ψ (a b x : Fin (p + q)), W (applySysSwapFin a b ψ) (swapFin a b x) = W ψ x) →
      (∀ ψ (a b x : Fin (p + q)), W (applyEnvSwapFin a b ψ) x = W ψ x) →
      (∀ a b : Fin (p + q),
        W (fineSchmidtState (p + q)) a = W (fineSchmidtState (p + q)) b) ∧
      ((∑ k : Fin (p + q), W (fineSchmidtState (p + q)) k = 1) →
        (∀ k : Fin (p + q), W (fineSchmidtState (p + q)) k = 1 / ((p + q : Nat) : ℚ)) ∧
        coarseWeight0 p q (W (fineSchmidtState (p + q))) = (p : ℚ) / ((p + q : Nat) : ℚ) ∧
        coarseWeight1 p q (W (fineSchmidtState (p + q))) = (q : ℚ) / ((p + q : Nat) : ℚ) ∧
        coarseWeight0 p q (W (fineSchmidtState (p + q))) +
          coarseWeight1 p q (W (fineSchmidtState (p + q))) = 1)) := by
  refine ⟨fun a b => fineSchmidtState_envariant (p + q) a b, ?_⟩
  intro W hSys hEnv
  have hEq : ∀ a b : Fin (p + q),
      W (fineSchmidtState (p + q)) a = W (fineSchmidtState (p + q)) b :=
    fun a b => fineRule_equal_on_schmidt (p + q) W hSys hEnv a b
  refine ⟨hEq, ?_⟩
  intro hNorm
  have hpos : 0 < p + q := Nat.add_pos hp hq
  have hne : ((p + q : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let wf : Fin (p + q) → ℚ := W (fineSchmidtState (p + q))
  have hUnif : ∀ k : Fin (p + q), wf k = 1 / ((p + q : Nat) : ℚ) :=
    fineWeight_unique_uniform p q hpos wf hEq hNorm
  have hw0 : coarseWeight0 p q wf = (p : ℚ) / ((p + q : Nat) : ℚ) := by
    calc
      coarseWeight0 p q wf = ∑ k ∈ coarseBranch0 p q, wf k := rfl
      _ = ∑ _k ∈ coarseBranch0 p q, (1 / ((p + q : Nat) : ℚ)) :=
        Finset.sum_congr rfl (fun k _ => hUnif k)
      _ = (coarseBranch0 p q).card • (1 / ((p + q : Nat) : ℚ)) := Finset.sum_const _
      _ = ((coarseBranch0 p q).card : ℚ) * (1 / ((p + q : Nat) : ℚ)) := nsmul_eq_mul _ _
      _ = (p : ℚ) * (1 / ((p + q : Nat) : ℚ)) := by rw [coarseBranch0_card p q]
      _ = (p : ℚ) / ((p + q : Nat) : ℚ) := by rw [mul_one_div]
  have hw1 : coarseWeight1 p q wf = (q : ℚ) / ((p + q : Nat) : ℚ) := by
    calc
      coarseWeight1 p q wf = ∑ k ∈ coarseBranch1 p q, wf k := rfl
      _ = ∑ _k ∈ coarseBranch1 p q, (1 / ((p + q : Nat) : ℚ)) :=
        Finset.sum_congr rfl (fun k _ => hUnif k)
      _ = (coarseBranch1 p q).card • (1 / ((p + q : Nat) : ℚ)) := Finset.sum_const _
      _ = ((coarseBranch1 p q).card : ℚ) * (1 / ((p + q : Nat) : ℚ)) := nsmul_eq_mul _ _
      _ = (q : ℚ) * (1 / ((p + q : Nat) : ℚ)) := by rw [coarseBranch1_card p q]
      _ = (q : ℚ) / ((p + q : Nat) : ℚ) := by rw [mul_one_div]
  have hSum : coarseWeight0 p q wf + coarseWeight1 p q wf = 1 := by
    rw [hw0, hw1, ← add_div, ← Nat.cast_add, div_self hne]
  exact ⟨hUnif, hw0, hw1, hSum⟩

/-! ## Section 4: Sharp Deterministic-Bijection Single-Shot No-Go & Finite Orbit Periodicity -/

/-- Constructive search for an index `< k` mapped to `target` by `g : Fin m → Fin n`. -/
def findPreimageAux {m n : Nat} (g : Fin m → Fin n) (target : Fin n) :
    (k : Nat) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
      if g ⟨k, hk⟩ = target then some ⟨k, hk⟩
      else findPreimageAux g target k (Nat.le_of_lt hk)

private theorem findPreimageAux_some {m n : Nat} (g : Fin m → Fin n) (target : Fin n)
    (k : Nat) (hk : k ≤ m) (idx : Fin m)
    (h : findPreimageAux g target k hk = some idx) :
    g idx = target := by
  induction k with
  | zero =>
      simp only [findPreimageAux] at h
      cases h
  | succ k ih =>
      simp only [findPreimageAux] at h
      split at h
      · rename_i hEq
        injection h with hIdx
        rw [← hIdx]
        exact hEq
      · exact ih (Nat.le_of_lt hk) h

private theorem findPreimageAux_none {m n : Nat} (g : Fin m → Fin n) (target : Fin n)
    (k : Nat) (hk : k ≤ m)
    (h : findPreimageAux g target k hk = none) :
    ∀ i : Fin m, i.val < k → g i ≠ target := by
  induction k with
  | zero =>
      intro i hi
      omega
  | succ k ih =>
      simp only [findPreimageAux] at h
      split at h
      · cases h
      · rename_i hNe
        intro i hi
        cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with
        | inl hlt => exact ih (Nat.le_of_lt hk) h i hlt
        | inr heq =>
            have hFin : i = ⟨k, hk⟩ := Fin.ext heq
            rw [hFin]
            exact hNe

/-- Collapse `Fin (N + 1) \ {y}` injectively into `Fin N`. -/
def punchHole {N : Nat} (y z : Fin (N + 1)) (hzy : z ≠ y) : Fin N :=
  if hlt : z.val < y.val then
    ⟨z.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ y.isLt)⟩
  else
    ⟨z.val - 1, by
      have hne : z.val ≠ y.val := fun h => hzy (Fin.ext h)
      have hle : z.val ≤ N := Nat.le_of_lt_succ z.isLt
      omega⟩

private theorem punchHole_injective {N : Nat} (y z1 z2 : Fin (N + 1))
    (h1 : z1 ≠ y) (h2 : z2 ≠ y)
    (heq : punchHole y z1 h1 = punchHole y z2 h2) : z1 = z2 := by
  have hval : (punchHole y z1 h1).val = (punchHole y z2 h2).val := congrArg Fin.val heq
  unfold punchHole at hval
  have hne1 : z1.val ≠ y.val := fun h => h1 (Fin.ext h)
  have hne2 : z2.val ≠ y.val := fun h => h2 (Fin.ext h)
  split at hval <;> split at hval <;> dsimp only at hval <;> (apply Fin.ext; omega)

/-- Constructive finite pigeonhole principle on `Fin (N + 1) → Fin N`: every map from `N + 1`
    steps into `N` states has a strict collision `i < j` with `f i = f j`. -/
-- [helper]
theorem pigeonhole_fin_succ (N : Nat) (f : Fin (N + 1) → Fin N) :
    ∃ (i j : Fin (N + 1)), i.val < j.val ∧ f i = f j := by
  induction N with
  | zero =>
      exact Fin.elim0 (f ⟨0, Nat.zero_lt_one⟩)
  | succ N ih =>
      let last : Fin (N + 2) := ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
      let g : Fin (N + 1) → Fin (N + 1) := fun k => f k.castSucc
      cases hSearch : findPreimageAux g (f last) (N + 1) (Nat.le_refl (N + 1)) with
      | some k =>
          have hEq : f k.castSucc = f last :=
            findPreimageAux_some g (f last) (N + 1) (Nat.le_refl (N + 1)) k hSearch
          exact ⟨k.castSucc, last, k.isLt, hEq⟩
      | none =>
          have hNe : ∀ k : Fin (N + 1), f k.castSucc ≠ f last := fun k =>
            findPreimageAux_none g (f last) (N + 1) (Nat.le_refl (N + 1)) hSearch k k.isLt
          let h : Fin (N + 1) → Fin N := fun k => punchHole (f last) (f k.castSucc) (hNe k)
          obtain ⟨i, j, hij, hhij⟩ := ih h
          have hfeq : f i.castSucc = f j.castSucc :=
            punchHole_injective (f last) (f i.castSucc) (f j.castSucc) (hNe i) (hNe j) hhij
          exact ⟨i.castSucc, j.castSucc, hij, hfeq⟩

private theorem iter_succ_apply_left {State : Type} (f : State → State) (n : Nat) (x : State) :
    f^[n + 1] x = f (f^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

private theorem iter_add_apply {State : Type} (f : State → State) (m n : Nat) (x : State) :
    f^[m + n] x = f^[m] (f^[n] x) := by
  induction m with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ m ih =>
      rw [Nat.succ_add, iter_succ_apply_left, iter_succ_apply_left, ih]

private theorem iter_injective {State : Type} {f : State → State}
    (hf : Function.Injective f) (k : Nat) :
    Function.Injective (f^[k]) := by
  induction k with
  | zero =>
      intro x y h
      exact h
  | succ k ih =>
      intro x y h
      rw [iter_succ_apply_left, iter_succ_apply_left] at h
      exact ih (hf h)

/-- Headline Theorem 4 (Sharp Deterministic-Bijection Single-Shot No-Go):
    For any deterministic bijection `U : State → State` on any state space `State`, any readout
    map `readout : State → Outcome`, and any finite reversible bijection `Ufin : Fin N → Fin N`:
    (a) identical initial states determine identical trajectories `U^[t] s1 = U^[t] s2`;
    (b) two distinct single-shot outcomes `o1 ≠ o2` cannot both occur from the same deterministic
        state `s0` at step `t` under `readout`;
    (c) every finite-state orbit `t ↦ Ufin^[t] s0` collides within `N` steps (`i < j ≤ N`) and,
        because `Ufin` is bijective, is strictly purely periodic from `t = 0` with period
        `1 ≤ T ≤ N` (`∀ t, Ufin^[t + T] s0 = Ufin^[t] s0`), forcing every deterministic readout
        sequence to repeat with period `T ≤ N`. -/
theorem thm_htb_deterministic_bijection_single_shot_no_go :
    (∀ (State : Type) (U : State → State), Function.Bijective U →
      ∀ (t : Nat) (s1 s2 : State), s1 = s2 → U^[t] s1 = U^[t] s2) ∧
    (∀ (State Outcome : Type) (U : State → State) (readout : State → Outcome),
      Function.Bijective U →
      ∀ (t : Nat) (s0 : State) (o1 o2 : Outcome),
        o1 ≠ o2 → readout (U^[t] s0) = o1 → readout (U^[t] s0) = o2 → False) ∧
    (∀ (N : Nat) (Ufin : Fin N → Fin N), Function.Bijective Ufin →
      ∀ (s0 : Fin N),
        (∃ i j : Nat, i < j ∧ j ≤ N ∧ Ufin^[i] s0 = Ufin^[j] s0) ∧
        (∃ T : Nat, 0 < T ∧ T ≤ N ∧
          Ufin^[T] s0 = s0 ∧
          (∀ t : Nat, Ufin^[t + T] s0 = Ufin^[t] s0) ∧
          (∀ (Outcome : Type) (readout : Fin N → Outcome) (t : Nat),
            readout (Ufin^[t + T] s0) = readout (Ufin^[t] s0)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro State U _ t s1 s2 hEq
    rw [hEq]
  · intro State Outcome U readout _ t s0 o1 o2 hNe h1 h2
    exact hNe (h1.symm.trans h2)
  · intro N Ufin hBij s0
    obtain ⟨a, b, hab, hOrbitEq⟩ :=
      pigeonhole_fin_succ N (fun k : Fin (N + 1) => Ufin^[k.val] s0)
    have hbLe : b.val ≤ N := Nat.le_of_lt_succ b.isLt
    refine ⟨⟨a.val, b.val, hab, hbLe, hOrbitEq⟩, ?_⟩
    let T : Nat := b.val - a.val
    have hTpos : 0 < T := by omega
    have hTle : T ≤ N := by omega
    have hAdd : a.val + T = b.val := by omega
    have hIterEq : Ufin^[a.val] (Ufin^[T] s0) = Ufin^[a.val] s0 := by
      rw [← iter_add_apply, hAdd]
      exact hOrbitEq.symm
    have hCycle0 : Ufin^[T] s0 = s0 := iter_injective hBij.1 a.val hIterEq
    have hPeriodic : ∀ t : Nat, Ufin^[t + T] s0 = Ufin^[t] s0 := fun t => by
      rw [iter_add_apply, hCycle0]
    refine ⟨T, hTpos, hTle, hCycle0, hPeriodic, ?_⟩
    intro Outcome readout t
    rw [hPeriodic t]

/-! ## Section 5: Formal Two-Model Independence of the Single-Shot Born Actualization Axiom -/

/-- Reversible cyclic-shift bijection `k ↦ (k + 1) mod n` on `Fin n`. -/
def cycleShift (n : Nat) : Fin n ≃ Fin n where
  toFun k := ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
  invFun k := ⟨(k.val + (n - 1)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hk : k.val < n := k.isLt
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with
    | inl hlt =>
        rw [Nat.mod_eq_of_lt hlt]
        have hsum : k.val + 1 + (n - 1) = k.val + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    | inr heq =>
        have heq' : k.val + 1 = n := heq
        rw [heq', Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        omega
  right_inv k := by
    apply Fin.ext
    dsimp only
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hk : k.val < n := k.isLt
    cases hk0 : k.val with
    | zero =>
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        have hsum : n - 1 + 1 = n := by omega
        rw [hsum, Nat.mod_self]
    | succ m =>
        have hsum : m + 1 + (n - 1) = m + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m < n),
          Nat.mod_eq_of_lt (by omega : m + 1 < n)]

/-- Coarse binary branch label (`0` for `k < p`, `1` for `p ≤ k`) on `Fin (p + q)`. -/
def coarseOfIndex (p q : Nat) (k : Fin (p + q)) : Fin 2 :=
  if k.val < p then 0 else 1

/-- Total squared rational norm `∑_{i,j} ψ(i, j)^2` of a bipartite state on `Fin n × Fin n`. -/
def stateNormSq (n : Nat) (ψ : Fin n × Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, ψ (i, j) * ψ (i, j)

/-- Rational Born marginal weight rule `i ↦ (∑_j ψ(i, j)^2) / stateNormSq n ψ` on
    bipartite states `Fin n × Fin n → ℚ` (returning `0` on the zero state). -/
def bornWeightRule (n : Nat) (ψ : Fin n × Fin n → ℚ) (i : Fin n) : ℚ :=
  if stateNormSq n ψ = 0 then 0 else (∑ j : Fin n, ψ (i, j) * ψ (i, j)) / stateNormSq n ψ

-- [helper]
theorem stateNormSq_sysSwap (n : Nat) (a b : Fin n) (ψ : Fin n × Fin n → ℚ) :
    stateNormSq n (applySysSwapFin a b ψ) = stateNormSq n ψ := by
  unfold stateNormSq applySysSwapFin
  exact Equiv.sum_comp (swapFinEquiv a b) (fun i => ∑ j : Fin n, ψ (i, j) * ψ (i, j))

-- [helper]
theorem stateNormSq_envSwap (n : Nat) (a b : Fin n) (ψ : Fin n × Fin n → ℚ) :
    stateNormSq n (applyEnvSwapFin a b ψ) = stateNormSq n ψ := by
  unfold stateNormSq applyEnvSwapFin
  refine Finset.sum_congr rfl ?_
  intro i _
  exact Equiv.sum_comp (swapFinEquiv a b) (fun j => ψ (i, j) * ψ (i, j))

-- [helper]
theorem bornWeightRule_sysCovariant (n : Nat) (ψ : Fin n × Fin n → ℚ) (a b x : Fin n) :
    bornWeightRule n (applySysSwapFin a b ψ) (swapFin a b x) = bornWeightRule n ψ x := by
  have hNum :
      (∑ j : Fin n,
        applySysSwapFin a b ψ (swapFin a b x, j) *
          applySysSwapFin a b ψ (swapFin a b x, j)) =
        ∑ j : Fin n, ψ (x, j) * ψ (x, j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold applySysSwapFin
    dsimp only
    rw [swapFin_involutive a b x]
  simp only [bornWeightRule, stateNormSq_sysSwap, hNum]

-- [helper]
theorem bornWeightRule_envInvariant (n : Nat) (ψ : Fin n × Fin n → ℚ) (a b x : Fin n) :
    bornWeightRule n (applyEnvSwapFin a b ψ) x = bornWeightRule n ψ x := by
  have hNum :
      (∑ j : Fin n,
        applyEnvSwapFin a b ψ (x, j) * applyEnvSwapFin a b ψ (x, j)) =
        ∑ j : Fin n, ψ (x, j) * ψ (x, j) :=
    Equiv.sum_comp (swapFinEquiv a b) (fun j => ψ (x, j) * ψ (x, j))
  simp only [bornWeightRule, stateNormSq_envSwap, hNum]

-- [helper]
theorem fineSchmidt_rowSq (n : Nat) (i : Fin n) :
    (∑ j : Fin n, fineSchmidtState n (i, j) * fineSchmidtState n (i, j)) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp [fineSchmidtState]
  · intro j _ hji
    have hij : i ≠ j := Ne.symm hji
    simp [fineSchmidtState, hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

-- [helper]
theorem stateNormSq_fineSchmidt (n : Nat) :
    stateNormSq n (fineSchmidtState n) = (n : ℚ) := by
  unfold stateNormSq
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        fineSchmidtState n (i, j) * fineSchmidtState n (i, j))
        = ∑ _i : Fin n, (1 : ℚ) := Finset.sum_congr rfl (fun i _ => fineSchmidt_rowSq n i)
    _ = (Finset.univ : Finset (Fin n)).card • (1 : ℚ) := Finset.sum_const _
    _ = (n : ℚ) := by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

-- [helper]
theorem bornWeightRule_fineSchmidt_eval (n : Nat) (hn : 0 < n) (k : Fin n) :
    bornWeightRule n (fineSchmidtState n) k = 1 / (n : ℚ) := by
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [bornWeightRule, stateNormSq_fineSchmidt, hne, ↓reduceIte, fineSchmidt_rowSq]

-- [helper]
theorem bornWeightRule_fineSchmidt_sum (p q : Nat) (hpos : 0 < p + q) :
    ∑ k : Fin (p + q), bornWeightRule (p + q) (fineSchmidtState (p + q)) k = 1 := by
  have hne : ((p + q : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    ∑ k : Fin (p + q), bornWeightRule (p + q) (fineSchmidtState (p + q)) k
        = ∑ _k : Fin (p + q), (1 / ((p + q : Nat) : ℚ)) :=
          Finset.sum_congr rfl (fun k _ => bornWeightRule_fineSchmidt_eval (p + q) hpos k)
    _ = (Finset.univ : Finset (Fin (p + q))).card • (1 / ((p + q : Nat) : ℚ)) :=
          Finset.sum_const _
    _ = ((p + q : Nat) : ℚ) * (1 / ((p + q : Nat) : ℚ)) := by
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 1 := mul_one_div_cancel hne

/-- Measurement model bundling a reversible bijection on `Fin (p + q)`, a system-transposition
    covariant and environment-transposition invariant bipartite weight rule normalized on
    `fineSchmidtState (p + q)`, and a predicate `admissibleActualization` recording which coarse
    outcomes (`Fin 2`) are physically actualized at `(s0, t)`. -/
structure MeasurementModel (p q : Nat) where
  dynamics : Fin (p + q) ≃ Fin (p + q)
  weightRule : (Fin (p + q) × Fin (p + q) → ℚ) → Fin (p + q) → ℚ
  sysCovariant : ∀ ψ (a b x : Fin (p + q)),
    weightRule (applySysSwapFin a b ψ) (swapFin a b x) = weightRule ψ x
  envInvariant : ∀ ψ (a b x : Fin (p + q)),
    weightRule (applyEnvSwapFin a b ψ) x = weightRule ψ x
  normalized : ∑ k : Fin (p + q), weightRule (fineSchmidtState (p + q)) k = 1
  admissibleActualization : Fin (p + q) → Nat → Fin 2 → Prop

/-- Single-shot unique actualization postulate: at every `(s0, t)`, exactly one coarse outcome
    `o : Fin 2` is actualized. -/
def SingleShotUniqueActualization {p q : Nat} (M : MeasurementModel p q) : Prop :=
  ∀ (s0 : Fin (p + q)) (t : Nat),
    ∃ o : Fin 2, M.admissibleActualization s0 t o ∧
      ∀ o' : Fin 2, M.admissibleActualization s0 t o' → o' = o

/-- Model A: reversible bijection + rational Born envariance weight rule + single-shot outcome
    selection. -/
def modelSingleShotActualization (p q : Nat) (hp : 0 < p) : MeasurementModel p q where
  dynamics := cycleShift (p + q)
  weightRule := bornWeightRule (p + q)
  sysCovariant := bornWeightRule_sysCovariant (p + q)
  envInvariant := bornWeightRule_envInvariant (p + q)
  normalized := bornWeightRule_fineSchmidt_sum p q (by omega)
  admissibleActualization := fun s0 t o =>
    o = coarseOfIndex p q ((cycleShift (p + q)).toFun^[t] s0)

/-- Model B: the exact same reversible bijection and rational Born envariance weight rule, staying
    purely unitary-branching (both nonzero-weight coarse branches coexist without single-shot
    collapse). -/
def modelUnitaryBranching (p q : Nat) (hp : 0 < p) : MeasurementModel p q where
  dynamics := cycleShift (p + q)
  weightRule := bornWeightRule (p + q)
  sysCovariant := bornWeightRule_sysCovariant (p + q)
  envInvariant := bornWeightRule_envInvariant (p + q)
  normalized := bornWeightRule_fineSchmidt_sum p q (by omega)
  admissibleActualization := fun _ _ _ => True

/-- Headline Theorem 5 (Irreducible Born Sampling/Actualization Axiom Separation):
    For any positive integers `p, q > 0`, `modelSingleShotActualization p q` and
    `modelUnitaryBranching p q` share the exact same reversible dynamics bijection `U`, the exact
    same bipartite envariance weight rule `bornWeightRule (p + q)`, and the exact same coarse Born
    weights `(p / (p + q), q / (p + q))`, yet `SingleShotUniqueActualization` holds in the first
    model and is refuted in the second — proving that reversible unitary dynamics plus envariance
    weight uniqueness do not logically entail single-shot stochastic actualization. -/
theorem thm_htb_irreducible_born_axiom_separation (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    let M1 := modelSingleShotActualization p q hp
    let M2 := modelUnitaryBranching p q hp
    M1.dynamics = M2.dynamics ∧
    M1.weightRule = M2.weightRule ∧
    coarseWeight0 p q (M1.weightRule (fineSchmidtState (p + q))) = (p : ℚ) / ((p + q : Nat) : ℚ) ∧
    coarseWeight1 p q (M1.weightRule (fineSchmidtState (p + q))) = (q : ℚ) / ((p + q : Nat) : ℚ) ∧
    coarseWeight0 p q (M2.weightRule (fineSchmidtState (p + q))) = (p : ℚ) / ((p + q : Nat) : ℚ) ∧
    coarseWeight1 p q (M2.weightRule (fineSchmidtState (p + q))) = (q : ℚ) / ((p + q : Nat) : ℚ) ∧
    SingleShotUniqueActualization M1 ∧
    ¬ SingleShotUniqueActualization M2 := by
  intro M1 M2
  have hBorn := (thm_htb_rational_born_fine_graining_uniqueness p q hp hq).2
  have hM1Born := (hBorn M1.weightRule M1.sysCovariant M1.envInvariant).2 M1.normalized
  have hM2Born := (hBorn M2.weightRule M2.sysCovariant M2.envInvariant).2 M2.normalized
  refine ⟨rfl, rfl, hM1Born.2.1, hM1Born.2.2.1, hM2Born.2.1, hM2Born.2.2.1, ?_, ?_⟩
  · intro s0 t
    refine ⟨coarseOfIndex p q ((cycleShift (p + q)).toFun^[t] s0), rfl, ?_⟩
    intro o' ho'
    exact ho'
  · intro hUnique
    let s0 : Fin (p + q) := ⟨0, by omega⟩
    obtain ⟨o, _, hOnly⟩ := hUnique s0 0
    have h0 : (0 : Fin 2) = o := hOnly 0 trivial
    have h1 : (1 : Fin 2) = o := hOnly 1 trivial
    have h01 : (0 : Fin 2) = 1 := h0.trans h1.symm
    exact absurd h01 (by decide)

end HyperbolicTypicalityBoundary
end Work
