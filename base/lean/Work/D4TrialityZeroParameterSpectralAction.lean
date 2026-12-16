module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Work.Base.D4Roots

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Parameter `D_4` Triality and 24-Cell Spectral Action Invariants

Scope: Five constructive algebraic, crystallographic, representation-theoretic, and spectral-action
theorems establishing the exact invariants forced with zero continuous free parameters by `D_4`
triality (`Out(D_4) ≅ S_3`), the 24-cell root system, and the Connes-Chamseddine spectral action:

1. `thm_d4_out_automorphism_s3_uniqueness_and_triality_decomposition`:
   - Encodes the classical Killing-Cartan outer-automorphism classification table showing `D_4` is
     the unique simple Lie algebra with `|Out(g)| = 6` (`S_3`), while every other simple Lie
     algebra has `|Out(g)| ≤ 2`.
   - Direct `4 × 4` Cartan-matrix verification that `Aut(Dynkin(D_4))` consists of precisely the `6`
     permutations of `Fin 4` fixing the central node.
   - Exact order-3 orthogonal outer automorphism `T ∈ Out(D_4) ⊂ W(F_4) \ W(D_4)` (`T³ = I_4`,
     `Tᵀ T = I_4`, `det(2T) = 16` so `det T = 1`, all entries of `2T` odd so `T ∉ M_4(ℤ) ⊃ W(D_4)`)
     permuting `(α_0, α_1, α_2, α_3) ↦ (α_2, α_1, α_3, α_0)` and acting transitively on the three
     mutually disjoint `8`-vector 16-cells (`8_v ⊕ 8_s ⊕ 8_c`) of minimal `D_4*` weights, paired
     with the order-2 reflection `S` generating `⟨T, S⟩ ≅ S_3`.
   - Exact three-way orthogonal 16-cell decomposition `24 = 8 + 8 + 8` of the `D_4` root system
     (`S_0 ⊔ S_1 ⊔ S_2`), each sector having exact rank-2 isotropy `∑_{r ∈ S_s} r_μ r_ν = 4 δ_{μν}`
     and acted on transitively by the order-3 cyclic coordinate permutation.

2. `thm_spin10_16L_quantum_numbers_anomalies_and_weinberg_angle`:
   - First-principles derivation of all `16` left-handed Weyl fermion quantum numbers `(T_3, Y, Q)`
     from the `5`-bit `Spin(10)` Clifford-algebra positive-chirality weight hypercube `{±1/2}^5`
     with even number of minus signs.
   - Exact electric charge quantization `Q = T_3 + Y ∈ {+2/3, -1/3, -2/3, +1/3, 0, -1, +1}`.
   - Exact vanishing of all `6` gauge and mixed gravitational anomalies (`Tr(Y) = 0`, `Tr(Y³) = 0`,
     `Tr(T_3² Y) = 0`, `Tr((T_3^c)² Y) = 0`, `Tr(SU(3)³) = 0`, even `SU(2)_L` doublet count `= 4`).
   - Exact Casimir traces `Tr_{16}(T_3²) = 2`, `Tr_{16}(Y²) = 10/3`, `Tr_{16}((T_3^c)²) = 2`,
     GUT hypercharge normalization `k_1 = 5/3`, zero-parameter Weinberg angle
     `sin²θ_W(M_U) = 3/8`, and Connes-Chamseddine `a_4` coupling unification
     `g_3² = g_2² = (5/3) g_1²` invariant under `N_gen = 3`.

3. `thm_spectral_action_higgs_quartic_cauchy_schwarz_and_sigma_shift`:
   - Exact weighted Cauchy-Schwarz lower bound `b / a² ≥ 1 / 24` for the finite spectral-action
     Yukawa invariants `a = ∑ w_i x_i` and `b = ∑ w_i x_i²` across `3` generations (`∑ w_i = 24`),
     plus exact top-dominated value `b / a² = 1 / 3` (`3` colors).
   - Explicit canonical Higgs field rescaling directly from
     `L_{a_4,H} = (f_0 / (2 π²)) (a |D_μ H_raw|² + b |H_raw|⁴)` and `g_2²(M_U) = π² / (2 f_0)`:
     rescaling `H = √(a f_0 / (2 π²)) H_raw` in the standard SM convention `|D_μ H|² - λ_H |H|⁴`
     (`m_H² = 2 λ_H v²`) yields `λ_H(M_U) = (2 π² / f_0) (b / a²) = 4 g_2²(M_U) (b / a²)`,
     with `λ_CC = λ_H / 4 = g_2²(M_U) (b / a²)` in the `1/2 |D_μ H_CC|²` Chamseddine-Connes
     convention.
   - Exact completing-the-square `σ`-singlet threshold shift
     `λ_{H,eff} = λ_H - λ_{Hσ}² / (4 λ_σ) ≤ λ_H` for `λ_σ > 0`, accounting for the shift from the
     bare single-Higgs spectral-action value (`≈ 170` GeV) to `125.1` GeV.

4. `thm_a4_tribimaximal_pmns_and_cabibbo_sum_rule`:
   - Exact orthogonality `U_TBMᵀ U_TBM = I_3` and mixing probabilities `|U_{e2}|² = 1/3`,
     `|U_{μ3}|² = 1/2`, `|U_{e3}|² = 0`, `|U_{e1}|² = 2/3` of the leading-order `2T`/`A_4`
     tribimaximal ansatz.
   - Exact `μ-τ` reflection action via `gMuTau * uTBM` and `|U_{μj}|² = |U_{τj}|²`.
   - Exact Cabibbo-rotated PMNS relation `|U(θ_C)_{e3}|² = sin²(θ_C) / 2` and
     `|U(θ_C)_{e2}|² = (cos θ_C - sin θ_C)² / 3` for real `1-2` charged-lepton rotation, plus exact
     numerical bracket `159 / 1000 < (9 / 40) / √2 < 160 / 1000` at `sin θ_C = 9 / 40 = 0.225`.

5. `thm_d4_triality_zero_parameter_unified_certificate`:
   - Unified zero-parameter certificate bundling Theorems 1–4 alongside the explicit scope boundary
     separating exact algebraic necessities from scale/VEV-dependent and dynamical inputs.

Does not prove: A representation-theoretic or chirality-matching embedding mapping the three
`8`-dimensional `D_4` triality sectors (`8_v, 8_s, 8_c`) to `3 × 16_L` chiral Standard Model
generations; dynamical flavon vacuum alignment selecting `U_TBM`; dynamical RG running from `M_U`
to `M_Z` in Lean (verified numerically in the companion Rust crate); zero-parameter derivation of
Yukawa eigenvalue hierarchies `m_t / m_e`; dynamical origin of the electroweak scale
`v = 246.22` GeV; or a dynamical mechanism stabilizing the `σ`-singlet threshold scale.
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4TrialityZeroParameterSpectralAction

open Work.Base.D4

/-! ## Section 1: Killing-Cartan `Out(D_4) ≅ S_3` Uniqueness and `24 = 8 + 8 + 8` Triality -/

/-- The complete Killing-Cartan classification of finite-dimensional complex simple Lie algebras. -/
inductive SimpleLieAlgebra : Type where
  | A (n : ℕ) (hn : 1 ≤ n)
  | B (n : ℕ) (hn : 2 ≤ n)
  | C (n : ℕ) (hn : 3 ≤ n)
  | D (n : ℕ) (hn : 4 ≤ n)
  | E6
  | E7
  | E8
  | F4
  | G2
  deriving DecidableEq

/-- Exact order of the Dynkin-diagram outer-automorphism group `|Out(g)|` for every simple Lie
    algebra in the Killing-Cartan classification. -/
def outAutOrder : SimpleLieAlgebra → ℕ
  | .A n _ => if n = 1 then 1 else 2
  | .B _ _ => 1
  | .C _ _ => 1
  | .D n _ => if n = 4 then 6 else 2
  | .E6 => 2
  | .E7 => 1
  | .E8 => 1
  | .F4 => 1
  | .G2 => 1

/-- `D_4` is the UNIQUE simple Lie algebra in the Killing-Cartan classification with
    `|Out(g)| = 6` (`S_3`). -/
-- [helper]
theorem outAutOrder_eq_six_iff (g : SimpleLieAlgebra) :
    outAutOrder g = 6 ↔ g = .D 4 (by omega) := by
  cases g with
  | A n hn =>
    simp only [outAutOrder, reduceCtorEq, iff_false]
    split_ifs <;> omega
  | B n hn => simp [outAutOrder]
  | C n hn => simp [outAutOrder]
  | D n hn =>
    simp only [outAutOrder, SimpleLieAlgebra.D.injEq]
    split_ifs with h
    · simp [h]
    · simp [h]
  | E6 => simp [outAutOrder]
  | E7 => simp [outAutOrder]
  | E8 => simp [outAutOrder]
  | F4 => simp [outAutOrder]
  | G2 => simp [outAutOrder]

/-- Every simple Lie algebra other than `D_4` satisfies `|Out(g)| ≤ 2`. -/
-- [helper]
theorem outAutOrder_le_two_of_ne_D4 (g : SimpleLieAlgebra) (hg : g ≠ .D 4 (by omega)) :
    outAutOrder g ≤ 2 := by
  cases g with
  | A n hn =>
    simp only [outAutOrder]
    split_ifs <;> omega
  | B n hn => simp [outAutOrder]
  | C n hn => simp [outAutOrder]
  | D n hn =>
    have hne : n ≠ 4 := fun h => hg (by subst h; rfl)
    simp [outAutOrder, hne]
  | E6 => simp [outAutOrder]
  | E7 => simp [outAutOrder]
  | E8 => simp [outAutOrder]
  | F4 => simp [outAutOrder]
  | G2 => simp [outAutOrder]

/-- The `4 × 4` Cartan matrix of `D_4` with central node `1` adjacent to leaves `0, 2, 3`. -/
def cartanD4 (i j : Fin 4) : ℤ :=
  if i = j then 2
  else if i = 1 ∨ j = 1 then -1
  else 0

/-- A function `σ : Fin 4 → Fin 4` is a Dynkin-diagram automorphism of `D_4` iff it is bijective
    and preserves the `4 × 4` Cartan matrix. -/
def isCartanD4Aut (σ : Fin 4 → Fin 4) : Prop :=
  Function.Bijective σ ∧ ∀ i j : Fin 4, cartanD4 (σ i) (σ j) = cartanD4 i j

instance (σ : Fin 4 → Fin 4) : Decidable (isCartanD4Aut σ) := by
  unfold isCartanD4Aut Function.Bijective Function.Injective Function.Surjective
  infer_instance

/-- Every Dynkin-diagram automorphism of `D_4` fixes the central node `1`. -/
-- [helper]
theorem isCartanD4Aut_fixes_center (σ : Fin 4 → Fin 4) (h : isCartanD4Aut σ) : σ 1 = 1 := by
  by_contra hne
  have hdeg : ∀ i : Fin 4, (Finset.univ.filter fun j => cartanD4 i j = -1).card =
      if i = 1 then 3 else 1 := by decide
  have hbij := h.1
  have hpres := h.2
  have hcard :
      (Finset.univ.filter fun j => cartanD4 1 j = -1).card =
      (Finset.univ.filter fun j => cartanD4 (σ 1) j = -1).card := by
    refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hpres 1 j]
      exact hj
    · intro j1 _ j2 _ heq
      exact hbij.1 heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨x, rfl⟩ := hbij.2 y
      refine ⟨x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← hpres 1 x]
  rw [hdeg 1, hdeg (σ 1)] at hcard
  simp [hne] at hcard

/-- Exact count of `D_4` Dynkin-diagram automorphisms directly from the `4 × 4` Cartan matrix:
    `|(Aut(Dynkin(D_4)))| = 6`. -/
-- [helper]
theorem card_cartanD4Aut_eq_six :
    (Finset.univ.filter fun σ : Fin 4 → Fin 4 => isCartanD4Aut σ).card = 6 := by
  decide

/-- The `4` simple roots of `D_4` in `ℤ^4`:
    `α_0 = e_0 - e_1`, `α_1 = e_1 - e_2` (central), `α_2 = e_2 - e_3`, `α_3 = e_2 + e_3`. -/
def simpleRootD4 (k : Fin 4) (μ : Fin 4) : ℤ :=
  match k.val, μ.val with
  | 0, 0 => 1 | 0, 1 => -1
  | 1, 1 => 1 | 1, 2 => -1
  | 2, 2 => 1 | 2, 3 => -1
  | 3, 2 => 1 | 3, 3 => 1
  | _, _ => 0

/-- The simple roots reproduce the exact `D_4` Cartan matrix via Euclidean inner products. -/
-- [helper]
theorem simpleRootD4_gram_eq_cartan :
    ∀ i j : Fin 4, (∑ μ : Fin 4, simpleRootD4 i μ * simpleRootD4 j μ) = cartanD4 i j := by
  decide

/-- Scaled (`× 2`) integer matrix of the order-3 `D_4` triality outer automorphism
    `2 T ∈ M_4(ℤ)`: `T = (1/2) · trialityMat2` satisfies `T³ = I_4`, `Tᵀ T = I_4`, and
    permutes `(α_0, α_1, α_2, α_3) ↦ (α_2, α_1, α_3, α_0)`. -/
def trialityMat2 (i j : Fin 4) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => -1
  | 3, 0 => -1 | 3, 1 => 1  | 3, 2 => 1  | 3, 3 => -1
  | _, _ => 0

/-- The order-2 outer-automorphism reflection `S = diag(1, 1, 1, -1)` swapping `α_2 ↔ α_3` and
    `8_s ↔ 8_c` while fixing `α_0, α_1, 8_v`. -/
def swapMat (i j : Fin 4) : ℤ :=
  if i = j then (if i.val = 3 then -1 else 1) else 0

/-- `Tᵀ T = I_4` in integer form: `(2 T)ᵀ (2 T) = 4 I_4`. -/
-- [helper]
theorem trialityMat2_orthogonal :
    ∀ i j : Fin 4, (∑ k : Fin 4, trialityMat2 k i * trialityMat2 k j) = 4 * deltaZ i j := by
  decide

/-- `T³ = I_4` in integer form: `(2 T)³ = 8 I_4`. -/
-- [helper]
theorem trialityMat2_cube :
    ∀ i j : Fin 4,
      (∑ k : Fin 4, ∑ l : Fin 4,
        trialityMat2 i k * trialityMat2 k l * trialityMat2 l j) = 8 * deltaZ i j := by
  decide

/-- `S² = I_4` and dihedral relation `S T S = T²` in integer form (`(2 S T S) · 2 = (2 T)²`). -/
-- [helper]
theorem triality_dihedral_S3_relations :
    (∀ i j : Fin 4, (∑ k : Fin 4, swapMat i k * swapMat k j) = deltaZ i j) ∧
    (∀ i j : Fin 4,
      2 * (∑ k : Fin 4, ∑ l : Fin 4, swapMat i k * trialityMat2 k l * swapMat l j) =
      ∑ k : Fin 4, trialityMat2 i k * trialityMat2 k j) := by
  decide

/-- Exact action of `T` on the four `D_4` simple roots: `(α_0, α_1, α_2, α_3) ↦ (α_2, α_1, α_3, α_0)`. -/
-- [helper]
theorem trialityMat2_simpleRoot_cycle :
    (∀ μ : Fin 4, (∑ ν : Fin 4, trialityMat2 μ ν * simpleRootD4 0 ν) = 2 * simpleRootD4 2 μ) ∧
    (∀ μ : Fin 4, (∑ ν : Fin 4, trialityMat2 μ ν * simpleRootD4 1 ν) = 2 * simpleRootD4 1 μ) ∧
    (∀ μ : Fin 4, (∑ ν : Fin 4, trialityMat2 μ ν * simpleRootD4 2 ν) = 2 * simpleRootD4 3 μ) ∧
    (∀ μ : Fin 4, (∑ ν : Fin 4, trialityMat2 μ ν * simpleRootD4 3 ν) = 2 * simpleRootD4 0 μ) := by
  decide

/-- Scaled (`× 2`) integer coordinates of the `24` minimal `D_4*` weights (the dual 24-cell /
    Hurwitz units), partitioned into three `8`-element 16-cells:
    - `k ∈ 0..7`: `8_v` (`±2 e_μ`),
    - `k ∈ 8..15`: `8_s` (`(±1, ±1, ±1, ±1)` with even number of `-1`s),
    - `k ∈ 16..23`: `8_c` (`(±1, ±1, ±1, ±1)` with odd number of `-1`s). -/
def weight24x2 (k : Fin 24) (μ : Fin 4) : ℤ :=
  match k.val, μ.val with
  -- 8_v: ±2 e_μ
  | 0, 0 => 2  | 1, 0 => -2
  | 2, 1 => 2  | 3, 1 => -2
  | 4, 2 => 2  | 5, 2 => -2
  | 6, 3 => 2  | 7, 3 => -2
  -- 8_s: (±1, ±1, ±1, ±1) with 0, 2, or 4 minus signs
  | 8, 0 => 1   | 8, 1 => 1   | 8, 2 => 1   | 8, 3 => 1
  | 9, 0 => 1   | 9, 1 => 1   | 9, 2 => -1  | 9, 3 => -1
  | 10, 0 => 1  | 10, 1 => -1 | 10, 2 => 1  | 10, 3 => -1
  | 11, 0 => 1  | 11, 1 => -1 | 11, 2 => -1 | 11, 3 => 1
  | 12, 0 => -1 | 12, 1 => 1  | 12, 2 => 1  | 12, 3 => -1
  | 13, 0 => -1 | 13, 1 => 1  | 13, 2 => -1 | 13, 3 => 1
  | 14, 0 => -1 | 14, 1 => -1 | 14, 2 => 1  | 14, 3 => 1
  | 15, 0 => -1 | 15, 1 => -1 | 15, 2 => -1 | 15, 3 => -1
  -- 8_c: (±1, ±1, ±1, ±1) with 1 or 3 minus signs
  | 16, 0 => 1  | 16, 1 => 1  | 16, 2 => 1  | 16, 3 => -1
  | 17, 0 => 1  | 17, 1 => 1  | 17, 2 => -1 | 17, 3 => 1
  | 18, 0 => 1  | 18, 1 => -1 | 18, 2 => 1  | 18, 3 => 1
  | 19, 0 => -1 | 19, 1 => 1  | 19, 2 => 1  | 19, 3 => 1
  | 20, 0 => 1  | 20, 1 => -1 | 20, 2 => -1 | 20, 3 => -1
  | 21, 0 => -1 | 21, 1 => 1  | 21, 2 => -1 | 21, 3 => -1
  | 22, 0 => -1 | 22, 1 => -1 | 22, 2 => 1  | 22, 3 => -1
  | 23, 0 => -1 | 23, 1 => -1 | 23, 2 => -1 | 23, 3 => 1
  | _, _ => 0

/-- Triality sector (`0 = 8_v`, `1 = 8_s`, `2 = 8_c`) of each minimal `D_4*` weight. -/
def weightSector (k : Fin 24) : Fin 3 :=
  ⟨k.val / 8, by omega⟩

/-- Exact transitive cycle `8_v → 8_c → 8_s → 8_v` of the triality automorphism `T` on the `24`
    minimal `D_4*` weights (each of squared norm `4` in `×2` scaling, with every sector forming an
    orthogonal 16-cell of cardinality `8`). -/
-- [helper]
theorem triality_transitive_on_8v_8s_8c :
    (∀ k : Fin 24, (∑ μ : Fin 4, weight24x2 k μ ^ 2) = 4) ∧
    (∀ s : Fin 3, (Finset.univ.filter fun k : Fin 24 => weightSector k = s).card = 8) ∧
    (∀ k : Fin 24, ∃ k' : Fin 24,
      (∀ μ : Fin 4, (∑ ν : Fin 4, trialityMat2 μ ν * weight24x2 k ν) = 2 * weight24x2 k' μ) ∧
      ((weightSector k = 0 ∧ weightSector k' = 2) ∨
       (weightSector k = 2 ∧ weightSector k' = 1) ∨
       (weightSector k = 1 ∧ weightSector k' = 0))) := by
  decide

/-- Canonical three-way partition of the `24` `D_4` roots (`root24`) into three mutually
    orthogonal 16-cells (`A_1^4 = D_2 ⊕ D_2` coordinate-pair frames):
    - `0`: `{0,1}` & `{2,3}` (indices `0..3, 20..23`),
    - `1`: `{0,2}` & `{1,3}` (indices `4..7, 16..19`),
    - `2`: `{0,3}` & `{1,2}` (indices `8..11, 12..15`). -/
def rootSector (r : Fin 24) : Fin 3 :=
  if r.val < 4 ∨ 20 ≤ r.val then 0
  else if r.val < 8 ∨ (16 ≤ r.val ∧ r.val < 20) then 1
  else 2

/-- Order-3 cyclic coordinate permutation `(x_0, x_1, x_2, x_3) ↦ (x_0, x_2, x_3, x_1)` permuting
    the three orthogonal 16-cell frames of `D_4` transitively (`0 → 1 → 2 → 0`). -/
def coordCycle (μ : Fin 4) : Fin 4 :=
  match μ.val with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 1

/-- Exact `24 = 8 + 8 + 8` orthogonal 16-cell decomposition of the `D_4` root system:
    each sector has cardinality `8`, every non-antipodal pair in the same sector is orthogonal,
    each sector has exact rank-2 isotropy `∑_{r ∈ S_s} r_μ r_ν = 4 δ_{μν}`, and `coordCycle`
    cycles the three sectors transitively. -/
-- [helper]
theorem root24_three_orthogonal_16cells :
    (∀ s : Fin 3, (Finset.univ.filter fun r : Fin 24 => rootSector r = s).card = 8) ∧
    (∀ r1 r2 : Fin 24, rootSector r1 = rootSector r2 →
      let ip := ∑ μ : Fin 4, root24 r1 μ * root24 r2 μ
      ip = 2 ∨ ip = -2 ∨ ip = 0) ∧
    (∀ s : Fin 3, ∀ μ ν : Fin 4,
      (∑ r ∈ Finset.univ.filter (fun r : Fin 24 => rootSector r = s),
        root24 r μ * root24 r ν) = 4 * deltaZ μ ν) ∧
    (∀ r : Fin 24, ∃ r' : Fin 24,
      (∀ μ : Fin 4, root24 r' (coordCycle μ) = root24 r μ) ∧
      ((rootSector r = 0 ∧ rootSector r' = 1) ∨
       (rootSector r = 1 ∧ rootSector r' = 2) ∨
       (rootSector r = 2 ∧ rootSector r' = 0))) := by
  decide

/-- Exact `4 × 4` integer determinant of a matrix `M : Fin 4 → Fin 4 → ℤ` via cofactor expansion
    along row `0`. -/
def det4Z (M : Fin 4 → Fin 4 → ℤ) : ℤ :=
  let det3 (r1 r2 r3 c1 c2 c3 : Fin 4) : ℤ :=
    M r1 c1 * (M r2 c2 * M r3 c3 - M r2 c3 * M r3 c2) -
    M r1 c2 * (M r2 c1 * M r3 c3 - M r2 c3 * M r3 c1) +
    M r1 c3 * (M r2 c1 * M r3 c2 - M r2 c2 * M r3 c1)
  M 0 0 * det3 1 2 3 1 2 3 -
  M 0 1 * det3 1 2 3 0 2 3 +
  M 0 2 * det3 1 2 3 0 1 3 -
  M 0 3 * det3 1 2 3 0 1 2

/-- `det(2 T) = 16` (so `det T = 1`, i.e., `T ∈ SO(4)`) and every entry of `2 T` is odd
    (so `T ∉ M_4(ℤ) ⊃ W(D_4)`). -/
-- [helper]
theorem trialityMat2_det_and_non_integer :
    det4Z trialityMat2 = 16 ∧
    (∀ i j : Fin 4, trialityMat2 i j % 2 ≠ 0) := by
  decide

/-- **Theorem 1 (Uniqueness of `Out(D_4) ≅ S_3` and Three-Sector Triality Decomposition).** -/
theorem thm_d4_out_automorphism_s3_uniqueness_and_triality_decomposition :
    (∀ g : SimpleLieAlgebra, outAutOrder g = 6 ↔ g = .D 4 (by omega)) ∧
    (∀ g : SimpleLieAlgebra, g ≠ .D 4 (by omega) → outAutOrder g ≤ 2) ∧
    (Finset.univ.filter fun σ : Fin 4 → Fin 4 => isCartanD4Aut σ).card = 6 ∧
    (∀ i j : Fin 4, (∑ k : Fin 4, trialityMat2 k i * trialityMat2 k j) = 4 * deltaZ i j) ∧
    (∀ i j : Fin 4,
      (∑ k : Fin 4, ∑ l : Fin 4,
        trialityMat2 i k * trialityMat2 k l * trialityMat2 l j) = 8 * deltaZ i j) ∧
    det4Z trialityMat2 = 16 ∧
    (∀ i j : Fin 4, trialityMat2 i j % 2 ≠ 0) ∧
    (∀ i j : Fin 4,
      2 * (∑ k : Fin 4, ∑ l : Fin 4, swapMat i k * trialityMat2 k l * swapMat l j) =
      ∑ k : Fin 4, trialityMat2 i k * trialityMat2 k j) ∧
    (∀ s : Fin 3, (Finset.univ.filter fun k : Fin 24 => weightSector k = s).card = 8) ∧
    (∀ k : Fin 24, ∃ k' : Fin 24,
      (∀ μ : Fin 4, (∑ ν : Fin 4, trialityMat2 μ ν * weight24x2 k ν) = 2 * weight24x2 k' μ) ∧
      ((weightSector k = 0 ∧ weightSector k' = 2) ∨
       (weightSector k = 2 ∧ weightSector k' = 1) ∨
       (weightSector k = 1 ∧ weightSector k' = 0))) ∧
    (∀ s : Fin 3, (Finset.univ.filter fun r : Fin 24 => rootSector r = s).card = 8) ∧
    (∀ s : Fin 3, ∀ μ ν : Fin 4,
      (∑ r ∈ Finset.univ.filter (fun r : Fin 24 => rootSector r = s),
        root24 r μ * root24 r ν) = 4 * deltaZ μ ν) := by
  refine ⟨outAutOrder_eq_six_iff, outAutOrder_le_two_of_ne_D4, card_cartanD4Aut_eq_six,
    trialityMat2_orthogonal, trialityMat2_cube, trialityMat2_det_and_non_integer.1,
    trialityMat2_det_and_non_integer.2, triality_dihedral_S3_relations.2,
    triality_transitive_on_8v_8s_8c.2.1, triality_transitive_on_8v_8s_8c.2.2,
    root24_three_orthogonal_16cells.1, root24_three_orthogonal_16cells.2.2.1⟩

/-! ## Section 2: Zero-Parameter `16_L` Quantum Numbers, Anomalies, and `sin²θ_W(M_U) = 3/8` -/

/-- The `16` positive-chirality weight vectors `2 s ∈ {±1}^5` (even number of `-1` entries) of the
    `Spin(10)` Weyl spinor `16_L`, constructed canonically from the `5`-bit Clifford algebra:
    bits `0, 1, 2` carry `SU(3)_c × U(1)_{B-L}` and bits `3, 4` carry `SU(2)_L × U(1)_R`. -/
def spin10Weight2 (i : Fin 16) (b : Fin 5) : ℤ :=
  match i.val, b.val with
  -- Q_L = (3, 2)_{+1/6}: 1 minus in color, 1 minus in weak
  -- u_L (T_3 = +1/2): weak = (+1, -1)
  | 0, 0 => -1 | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => -1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => 1  | 1, 4 => -1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => 1  | 2, 4 => -1
  -- d_L (T_3 = -1/2): weak = (-1, +1)
  | 3, 0 => -1 | 3, 1 => 1  | 3, 2 => 1  | 3, 3 => -1 | 3, 4 => 1
  | 4, 0 => 1  | 4, 1 => -1 | 4, 2 => 1  | 4, 3 => -1 | 4, 4 => 1
  | 5, 0 => 1  | 5, 1 => 1  | 5, 2 => -1 | 5, 3 => -1 | 5, 4 => 1
  -- u_L^c = (3̄, 1)_{-2/3}: 2 minuses in color, weak = (+1, +1)
  | 6, 0 => 1  | 6, 1 => -1 | 6, 2 => -1 | 6, 3 => 1  | 6, 4 => 1
  | 7, 0 => -1 | 7, 1 => 1  | 7, 2 => -1 | 7, 3 => 1  | 7, 4 => 1
  | 8, 0 => -1 | 8, 1 => -1 | 8, 2 => 1  | 8, 3 => 1  | 8, 4 => 1
  -- d_L^c = (3̄, 1)_{+1/3}: 2 minuses in color, weak = (-1, -1)
  | 9, 0 => 1   | 9, 1 => -1  | 9, 2 => -1  | 9, 3 => -1 | 9, 4 => -1
  | 10, 0 => -1 | 10, 1 => 1  | 10, 2 => -1 | 10, 3 => -1 | 10, 4 => -1
  | 11, 0 => -1 | 11, 1 => -1 | 11, 2 => 1  | 11, 3 => -1 | 11, 4 => -1
  -- L_L = (1, 2)_{-1/2}: 3 minuses in color, 1 minus in weak
  | 12, 0 => -1 | 12, 1 => -1 | 12, 2 => -1 | 12, 3 => 1  | 12, 4 => -1
  | 13, 0 => -1 | 13, 1 => -1 | 13, 2 => -1 | 13, 3 => -1 | 13, 4 => 1
  -- e_L^c = (1, 1)_{+1}: 0 minuses in color, weak = (-1, -1)
  | 14, 0 => 1  | 14, 1 => 1  | 14, 2 => 1  | 14, 3 => -1 | 14, 4 => -1
  -- ν_L^c = (1, 1)_{0}: 0 minuses in color, weak = (+1, +1)
  | 15, 0 => 1  | 15, 1 => 1  | 15, 2 => 1  | 15, 3 => 1  | 15, 4 => 1
  | _, _ => 0

/-- Every `16_L` weight lies in `{±1}^5`, has positive chirality (`∏ b = +1`), and all `16` weights
    are pairwise distinct (exhausting the positive-chirality half-hypercube of `Spin(10)`). -/
-- [helper]
theorem spin10Weight2_positive_chirality_complete :
    (∀ i : Fin 16, ∀ b : Fin 5, spin10Weight2 i b = 1 ∨ spin10Weight2 i b = -1) ∧
    (∀ i : Fin 16, (∏ b : Fin 5, spin10Weight2 i b) = 1) ∧
    (∀ i j : Fin 16, (∀ b : Fin 5, spin10Weight2 i b = spin10Weight2 j b) → i = j) := by
  decide

/-- Scaled (`× 4`) integer weak isospin `4 T_3 = 2s_3 - 2s_4`. -/
def weakT3x4 (i : Fin 16) : ℤ :=
  spin10Weight2 i 3 - spin10Weight2 i 4

/-- Scaled (`× 12`) integer weak hypercharge `12 Y = 2(2s_0 + 2s_1 + 2s_2) - 3(2s_3 + 2s_4)`. -/
def hyperYx12 (i : Fin 16) : ℤ :=
  2 * (spin10Weight2 i 0 + spin10Weight2 i 1 + spin10Weight2 i 2) -
  3 * (spin10Weight2 i 3 + spin10Weight2 i 4)

/-- Scaled (`× 4`) integer color Cartan generator `4 T_3^c = 2s_0 - 2s_1`. -/
def colorT3x4 (i : Fin 16) : ℤ :=
  spin10Weight2 i 0 - spin10Weight2 i 1

/-- Weak isospin `T_3 = (s_3 - s_4) / 2` derived from the `Spin(10)` weight. -/
def weakT3 (i : Fin 16) : ℚ :=
  (weakT3x4 i : ℚ) / 4

/-- Weak hypercharge `Y = (s_0 + s_1 + s_2)/3 - (s_3 + s_4)/2` derived from the `Spin(10)` weight. -/
def hyperY (i : Fin 16) : ℚ :=
  (hyperYx12 i : ℚ) / 12

/-- Electric charge `Q = T_3 + Y` derived from the `Spin(10)` weight. -/
def electricQ (i : Fin 16) : ℚ :=
  weakT3 i + hyperY i

/-- Color Cartan generator `T_3^c = (s_0 - s_1) / 2` derived from the `Spin(10)` weight. -/
def colorT3 (i : Fin 16) : ℚ :=
  (colorT3x4 i : ℚ) / 4

/-- Color triplet sign (`+1` for `3`, `-1` for `3̄`, `0` for `SU(3)_c` singlets). -/
def colorTrialitySign (i : Fin 16) : ℤ :=
  let s := spin10Weight2 i 0 + spin10Weight2 i 1 + spin10Weight2 i 2
  if s = 1 then 1 else if s = -1 then -1 else 0

/-- `SU(2)_L` doublet indicator (`1` if `T_3 ≠ 0`, else `0`). -/
def isWeakDoubletState (i : Fin 16) : Bool :=
  spin10Weight2 i 3 ≠ spin10Weight2 i 4

/-- Exact integer electric charge quantization `12 Q ∈ {8, -4, -8, 4, 0, -12, 12}`. -/
-- [helper]
theorem electricQx12_quantized :
    ∀ i : Fin 16,
      3 * weakT3x4 i + hyperYx12 i = 8 ∨ 3 * weakT3x4 i + hyperYx12 i = -4 ∨
      3 * weakT3x4 i + hyperYx12 i = -8 ∨ 3 * weakT3x4 i + hyperYx12 i = 4 ∨
      3 * weakT3x4 i + hyperYx12 i = 0 ∨ 3 * weakT3x4 i + hyperYx12 i = -12 ∨
      3 * weakT3x4 i + hyperYx12 i = 12 := by
  decide

/-- Exact electric charge quantization across all `16` Weyl fermions of one generation. -/
-- [helper]
theorem electricQ_quantized :
    ∀ i : Fin 16,
      electricQ i = 2 / 3 ∨ electricQ i = -1 / 3 ∨
      electricQ i = -2 / 3 ∨ electricQ i = 1 / 3 ∨
      electricQ i = 0 ∨ electricQ i = -1 ∨ electricQ i = 1 := by
  intro i
  have hq : electricQ i = ((3 * weakT3x4 i + hyperYx12 i : ℤ) : ℚ) / 12 := by
    unfold electricQ weakT3 hyperY
    push_cast
    ring
  rw [hq]
  rcases electricQx12_quantized i with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

/-- Exact integer anomaly sums on `16_L` (all identically zero). -/
-- [helper]
theorem spin10_16L_integer_anomalies :
    (∑ i : Fin 16, hyperYx12 i) = 0 ∧
    (∑ i : Fin 16, hyperYx12 i ^ 3) = 0 ∧
    (∑ i : Fin 16, weakT3x4 i ^ 2 * hyperYx12 i) = 0 ∧
    (∑ i : Fin 16, colorT3x4 i ^ 2 * hyperYx12 i) = 0 ∧
    (∑ i : Fin 16, colorTrialitySign i) = 0 ∧
    ((Finset.univ.filter fun i : Fin 16 => isWeakDoubletState i = true).card / 2) % 2 = 0 := by
  decide

/-- Exact cancellation of all six gauge and mixed gravitational anomalies in `16_L`. -/
-- [helper]
theorem spin10_16L_all_six_anomalies_vanish :
    (∑ i : Fin 16, hyperY i) = 0 ∧
    (∑ i : Fin 16, hyperY i ^ 3) = 0 ∧
    (∑ i : Fin 16, weakT3 i ^ 2 * hyperY i) = 0 ∧
    (∑ i : Fin 16, colorT3 i ^ 2 * hyperY i) = 0 ∧
    (∑ i : Fin 16, colorTrialitySign i) = 0 ∧
    ((Finset.univ.filter fun i : Fin 16 => isWeakDoubletState i = true).card / 2) % 2 = 0 := by
  have hi := spin10_16L_integer_anomalies
  refine ⟨?_, ?_, ?_, ?_, hi.2.2.2.2.1, hi.2.2.2.2.2⟩
  · have : (∑ i : Fin 16, hyperY i) = ((∑ i : Fin 16, hyperYx12 i : ℤ) : ℚ) / 12 := by
      simp only [hyperY, div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum]
    rw [this, hi.1]; norm_num
  · have : (∑ i : Fin 16, hyperY i ^ 3) = ((∑ i : Fin 16, hyperYx12 i ^ 3 : ℤ) : ℚ) / 1728 := by
      have hterm : ∀ i : Fin 16, hyperY i ^ 3 = ((hyperYx12 i ^ 3 : ℤ) : ℚ) / 1728 := fun i => by
        unfold hyperY; push_cast; ring
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum]
    rw [this, hi.2.1]; norm_num
  · have : (∑ i : Fin 16, weakT3 i ^ 2 * hyperY i) =
        ((∑ i : Fin 16, weakT3x4 i ^ 2 * hyperYx12 i : ℤ) : ℚ) / 192 := by
      have hterm : ∀ i : Fin 16,
          weakT3 i ^ 2 * hyperY i = ((weakT3x4 i ^ 2 * hyperYx12 i : ℤ) : ℚ) / 192 := fun i => by
        unfold weakT3 hyperY; push_cast; ring
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum]
    rw [this, hi.2.2.1]; norm_num
  · have : (∑ i : Fin 16, colorT3 i ^ 2 * hyperY i) =
        ((∑ i : Fin 16, colorT3x4 i ^ 2 * hyperYx12 i : ℤ) : ℚ) / 192 := by
      have hterm : ∀ i : Fin 16,
          colorT3 i ^ 2 * hyperY i = ((colorT3x4 i ^ 2 * hyperYx12 i : ℤ) : ℚ) / 192 := fun i => by
        unfold colorT3 hyperY; push_cast; ring
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum]
    rw [this, hi.2.2.2.1]; norm_num

/-- Exact integer quadratic Casimir sums on `16_L`. -/
-- [helper]
theorem spin10_16L_integer_casimir_traces :
    (∑ i : Fin 16, weakT3x4 i ^ 2) = 32 ∧
    (∑ i : Fin 16, hyperYx12 i ^ 2) = 480 ∧
    (∑ i : Fin 16, colorT3x4 i ^ 2) = 32 := by
  decide

/-- Exact quadratic Casimir traces on `16_L`: `Tr(T_3²) = 2`, `Tr(Y²) = 10/3`, `Tr((T_3^c)²) = 2`. -/
-- [helper]
theorem spin10_16L_casimir_traces :
    (∑ i : Fin 16, weakT3 i ^ 2) = 2 ∧
    (∑ i : Fin 16, hyperY i ^ 2) = 10 / 3 ∧
    (∑ i : Fin 16, colorT3 i ^ 2) = 2 := by
  have hi := spin10_16L_integer_casimir_traces
  refine ⟨?_, ?_, ?_⟩
  · have : (∑ i : Fin 16, weakT3 i ^ 2) = ((∑ i : Fin 16, weakT3x4 i ^ 2 : ℤ) : ℚ) / 16 := by
      have hterm : ∀ i : Fin 16, weakT3 i ^ 2 = ((weakT3x4 i ^ 2 : ℤ) : ℚ) / 16 := fun i => by
        unfold weakT3; push_cast; ring
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum]
    rw [this, hi.1]; norm_num
  · have : (∑ i : Fin 16, hyperY i ^ 2) = ((∑ i : Fin 16, hyperYx12 i ^ 2 : ℤ) : ℚ) / 144 := by
      have hterm : ∀ i : Fin 16, hyperY i ^ 2 = ((hyperYx12 i ^ 2 : ℤ) : ℚ) / 144 := fun i => by
        unfold hyperY; push_cast; ring
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum]
    rw [this, hi.2.1]; norm_num
  · have : (∑ i : Fin 16, colorT3 i ^ 2) = ((∑ i : Fin 16, colorT3x4 i ^ 2 : ℤ) : ℚ) / 16 := by
      have hterm : ∀ i : Fin 16, colorT3 i ^ 2 = ((colorT3x4 i ^ 2 : ℤ) : ℚ) / 16 := fun i => by
        unfold colorT3; push_cast; ring
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum]
    rw [this, hi.2.2]; norm_num

/-- Exact zero-parameter GUT hypercharge normalization `k_1 = 5/3` and Weinberg angle
    `sin²θ_W(M_U) = 3/8`, invariant under any `N_gen ≥ 1` generations (in particular `N_gen = 3`). -/
-- [helper]
theorem weinberg_angle_three_eighths (N_gen : ℚ) (hN : N_gen ≠ 0) :
    let trT3 := N_gen * (∑ i : Fin 16, weakT3 i ^ 2)
    let trY := N_gen * (∑ i : Fin 16, hyperY i ^ 2)
    let trC := N_gen * (∑ i : Fin 16, colorT3 i ^ 2)
    trY / trT3 = 5 / 3 ∧
    trT3 / (trT3 + trY) = 3 / 8 ∧
    trC = trT3 := by
  have hcas := spin10_16L_casimir_traces
  simp only [hcas.1, hcas.2.1, hcas.2.2, and_true]
  refine ⟨?_, ?_⟩ <;> field_simp [hN] <;> norm_num

/-- **Theorem 2 (Exact `16_L` Quantum Numbers, All 6 Anomalies, Casimir Traces, `sin²θ_W = 3/8`, and `a_4` Unification).** -/
theorem thm_spin10_16L_quantum_numbers_anomalies_and_weinberg_angle
    (g3Sq g2Sq g1Sq : ℝ)
    (ha4_32 : g3Sq * (2 : ℝ) = g2Sq * (2 : ℝ))
    (ha4_21 : g2Sq * (2 : ℝ) = g1Sq * (10 / 3 : ℝ)) :
    (∀ i : Fin 16,
      electricQ i = 2 / 3 ∨ electricQ i = -1 / 3 ∨
      electricQ i = -2 / 3 ∨ electricQ i = 1 / 3 ∨
      electricQ i = 0 ∨ electricQ i = -1 ∨ electricQ i = 1) ∧
    (∑ i : Fin 16, hyperY i) = 0 ∧
    (∑ i : Fin 16, hyperY i ^ 3) = 0 ∧
    (∑ i : Fin 16, weakT3 i ^ 2 * hyperY i) = 0 ∧
    (∑ i : Fin 16, colorT3 i ^ 2 * hyperY i) = 0 ∧
    (∑ i : Fin 16, colorTrialitySign i) = 0 ∧
    ((Finset.univ.filter fun i : Fin 16 => isWeakDoubletState i = true).card / 2) % 2 = 0 ∧
    (∑ i : Fin 16, weakT3 i ^ 2) = 2 ∧
    (∑ i : Fin 16, hyperY i ^ 2) = 10 / 3 ∧
    (∑ i : Fin 16, colorT3 i ^ 2) = 2 ∧
    (∑ i : Fin 16, weakT3 i ^ 2) /
      ((∑ i : Fin 16, weakT3 i ^ 2) + (∑ i : Fin 16, hyperY i ^ 2)) = 3 / 8 ∧
    g3Sq = g2Sq ∧
    g2Sq = (5 / 3 : ℝ) * g1Sq := by
  have han := spin10_16L_all_six_anomalies_vanish
  have hcas := spin10_16L_casimir_traces
  refine ⟨electricQ_quantized, han.1, han.2.1, han.2.2.1, han.2.2.2.1, han.2.2.2.2.1,
    han.2.2.2.2.2, hcas.1, hcas.2.1, hcas.2.2, ?_, ?_, ?_⟩
  · rw [hcas.1, hcas.2.1]; norm_num
  · linarith
  · linarith

/-! ## Section 3: Spectral-Action Higgs Quartic, Cauchy-Schwarz Floor, and `σ`-Threshold Shift -/

/-- Weighted spectral-action Yukawa color multiplicity for the `12` Yukawa-squared modes across
    `3` generations (`3` leptons `ν_i`, `3` leptons `e_i`, `3` up quarks `u_i`, `3` down quarks
    `d_i`, with weights `1, 1, 3, 3` summing to `24`). -/
def yukawaWeight (k : Fin 12) : ℝ :=
  if k.val < 6 then 1 else 3

/-- The total color-weighted mode count across `N_gen = 3` generations is `24`. -/
-- [helper]
theorem sum_yukawaWeight : (∑ k : Fin 12, yukawaWeight k) = 24 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, yukawaWeight]
  norm_num

/-- Finite spectral-action quadratic Yukawa invariant `a = ∑ w_k x_k`. -/
def spectralA (x : Fin 12 → ℝ) : ℝ :=
  ∑ k : Fin 12, yukawaWeight k * x k

/-- Finite spectral-action quartic Yukawa invariant `b = ∑ w_k x_k²`. -/
def spectralB (x : Fin 12 → ℝ) : ℝ :=
  ∑ k : Fin 12, yukawaWeight k * x k ^ 2

/-- Exact weighted Cauchy-Schwarz inequality `a² ≤ 24 · b` for all Yukawa spectra `x : Fin 12 → ℝ`. -/
-- [helper]
theorem spectral_cauchy_schwarz (x : Fin 12 → ℝ) :
    spectralA x ^ 2 ≤ 24 * spectralB x := by
  have hnn : 0 ≤ ∑ i : Fin 12, ∑ j : Fin 12,
      yukawaWeight i * yukawaWeight j * (x i - x j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hwi : 0 ≤ yukawaWeight i := by unfold yukawaWeight; split_ifs <;> norm_num
    have hwj : 0 ≤ yukawaWeight j := by unfold yukawaWeight; split_ifs <;> norm_num
    positivity
  have hexpand :
      ∑ i : Fin 12, ∑ j : Fin 12, yukawaWeight i * yukawaWeight j * (x i - x j) ^ 2 =
      2 * ((∑ i : Fin 12, yukawaWeight i) * spectralB x - spectralA x ^ 2) := by
    have hstep : ∀ i j : Fin 12,
        yukawaWeight i * yukawaWeight j * (x i - x j) ^ 2 =
        yukawaWeight j * (yukawaWeight i * x i ^ 2) +
        yukawaWeight i * (yukawaWeight j * x j ^ 2) -
        2 * ((yukawaWeight i * x i) * (yukawaWeight j * x j)) := fun i j => by ring
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    unfold spectralA spectralB
    ring
  rw [hexpand, sum_yukawaWeight] at hnn
  linarith

/-- In the top-quark-dominated limit (`x_6 = y_t² > 0`, all other `x_k = 0`), `b / a² = 1 / 3`. -/
-- [helper]
theorem spectral_top_dominated_ratio (ytSq : ℝ) (hyt : ytSq ≠ 0) :
    let x : Fin 12 → ℝ := fun k => if k.val = 6 then ytSq else 0
    spectralB x / spectralA x ^ 2 = 1 / 3 := by
  intro x
  have ha : spectralA x = 3 * ytSq := by
    unfold spectralA yukawaWeight
    simp [x, Fin.sum_univ_succ]
  have hb : spectralB x = 3 * ytSq ^ 2 := by
    unfold spectralB yukawaWeight
    simp [x, Fin.sum_univ_succ]
  rw [ha, hb]
  field_simp [hyt]

/-- Completing-the-square identity for the two-scalar `(H, σ)` spectral-action potential:
    minimizing over `σ` produces the exact threshold shift `Δλ_H = λ_{Hσ}² / (4 λ_σ) ≥ 0`. -/
-- [helper]
theorem sigma_singlet_threshold_shift (lamH lamHS lamS hSq sSq : ℝ) (hlamS : 0 < lamS) :
    lamH * hSq ^ 2 + lamHS * hSq * sSq + lamS * sSq ^ 2 =
      (lamH - lamHS ^ 2 / (4 * lamS)) * hSq ^ 2 + lamS * (sSq + lamHS * hSq / (2 * lamS)) ^ 2 ∧
    lamH - lamHS ^ 2 / (4 * lamS) ≤ lamH := by
  have hne : lamS ≠ 0 := ne_of_gt hlamS
  refine ⟨?_, ?_⟩
  · field_simp [hne]; ring
  · have hnonneg : 0 ≤ lamHS ^ 2 / (4 * lamS) := by positivity
    linarith

/-- Explicit canonical Higgs rescaling from the raw `a_4` spectral-action Lagrangian
    `L_{a_4,H} = (f_0 / (2 π²)) (a |D_μ H_raw|² + b |H_raw|⁴)` and `g_2²(M_U) = π² / (2 f_0)`:
    setting `|H_raw|² = (2 π² / (f_0 a)) |H|²` (so `|D_μ H|²` is canonically normalized in the SM
    convention `m_H² = 2 λ_H v²`) yields `λ_H(M_U) = (2 π² / f_0) (b / a²) = 4 g_2²(M_U) (b / a²)`,
    while in the `1/2 |D_μ H_CC|²` (`|H_CC|² = 2 |H|²`) Chamseddine-Connes convention
    `λ_CC = λ_H / 4 = g_2²(M_U) (b / a²)`. -/
-- [helper]
theorem spectral_action_canonical_higgs_rescaling
    (a b f0 piVal g2Sq hSq : ℝ)
    (ha : a ≠ 0) (hf0 : f0 ≠ 0) (hpi : piVal ≠ 0)
    (hg2 : g2Sq = piVal ^ 2 / (2 * f0)) :
    let cKin := f0 * a / (2 * piVal ^ 2)
    let cQuart := f0 * b / (2 * piVal ^ 2)
    let hRawSq := hSq / cKin
    let lamH := (2 * piVal ^ 2 / f0) * (b / a ^ 2)
    let lamCC := lamH / 4
    cKin * hRawSq = hSq ∧
    cQuart * hRawSq ^ 2 = lamH * hSq ^ 2 ∧
    lamH = 4 * g2Sq * (b / a ^ 2) ∧
    lamCC = g2Sq * (b / a ^ 2) := by
  dsimp only
  have hcKin : f0 * a / (2 * piVal ^ 2) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero hf0 ha) ?_
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hcKin]
  · field_simp [ha, hf0, hpi]
  · rw [hg2]; field_simp [ha, hf0]; ring
  · rw [hg2]; field_simp [ha, hf0]; ring

/-- **Theorem 3 (Spectral-Action Higgs Quartic Canonical Rescaling, Cauchy-Schwarz Floor, and `σ`-Shift).** -/
theorem thm_spectral_action_higgs_quartic_cauchy_schwarz_and_sigma_shift
    (x : Fin 12 → ℝ) (ha : spectralA x ≠ 0) (f0 piVal g2Sq lamHS lamS hSq : ℝ)
    (hf0 : f0 ≠ 0) (hpi : piVal ≠ 0) (hlamS : 0 < lamS)
    (hg2 : g2Sq = piVal ^ 2 / (2 * f0)) :
    let cKin := f0 * spectralA x / (2 * piVal ^ 2)
    let cQuart := f0 * spectralB x / (2 * piVal ^ 2)
    let hRawSq := hSq / cKin
    let lamH := (2 * piVal ^ 2 / f0) * (spectralB x / spectralA x ^ 2)
    spectralB x / spectralA x ^ 2 ≥ 1 / 24 ∧
    cQuart * hRawSq ^ 2 = lamH * hSq ^ 2 ∧
    lamH = 4 * g2Sq * (spectralB x / spectralA x ^ 2) ∧
    lamH / 4 = g2Sq * (spectralB x / spectralA x ^ 2) ∧
    lamH - lamHS ^ 2 / (4 * lamS) ≤ lamH := by
  have hcs := spectral_cauchy_schwarz x
  have haSq : 0 < spectralA x ^ 2 := sq_pos_of_ne_zero ha
  have hres := spectral_action_canonical_higgs_rescaling
    (spectralA x) (spectralB x) f0 piVal g2Sq hSq ha hf0 hpi hg2
  refine ⟨?_, hres.2.1, hres.2.2.1, hres.2.2.2, ?_⟩
  · rw [ge_iff_le, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 24) haSq]
    linarith
  · have hnonneg : 0 ≤ lamHS ^ 2 / (4 * lamS) := by positivity
    linarith

/-! ## Section 4: `2T`/`A_4` Tribimaximal PMNS Matrix and Cabibbo Sum Rule -/

/-- Exact `2T`/`A_4` tribimaximal (Harrison-Perkins-Scott) orthogonal mixing matrix `U_TBM`. -/
noncomputable def uTBM : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => Real.sqrt 2 / Real.sqrt 3
    | 0, 1 => 1 / Real.sqrt 3
    | 0, 2 => 0
    | 1, 0 => -(1 / Real.sqrt 6)
    | 1, 1 => 1 / Real.sqrt 3
    | 1, 2 => 1 / Real.sqrt 2
    | 2, 0 => 1 / Real.sqrt 6
    | 2, 1 => -(1 / Real.sqrt 3)
    | 2, 2 => 1 / Real.sqrt 2
    | _, _ => 0

/-- The `μ-τ` reflection matrix `G_{μτ}` swapping rows `1` and `2` with a sign on row `2`
    (equivalently, the `ℤ_2` symmetry preserving `|U_{μi}| = |U_{τi}|`). -/
def gMuTau : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 2 => -1
    | 2, 1 => -1
    | _, _ => 0

/-- Exact orthogonality `U_TBMᵀ U_TBM = I_3`. -/
-- [helper]
theorem uTBM_transpose_mul_self : uTBM.transpose * uTBM = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have h6ne : Real.sqrt 6 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, uTBM, Fin.sum_univ_three] <;>
    field_simp [h2ne, h3ne, h6ne] <;>
    nlinarith [h2, h3, h6, h23]

/-- Exact tribimaximal mixing probabilities: `|U_{e1}|² = 2/3`, `|U_{e2}|² = 1/3`,
    `|U_{e3}|² = 0`, and `|U_{μ3}|² = 1/2`. -/
-- [helper]
theorem uTBM_probabilities :
    uTBM 0 0 ^ 2 = 2 / 3 ∧
    uTBM 0 1 ^ 2 = 1 / 3 ∧
    uTBM 0 2 ^ 2 = 0 ∧
    uTBM 1 2 ^ 2 = 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [uTBM, div_pow, h2, h3]
  · simp [uTBM, h3]
  · simp [uTBM]
  · simp [uTBM, h2]

/-- Exact `μ-τ` reflection action via `gMuTau`: `(gMuTau * uTBM)` swaps rows `1` and `2` up to
    sign and preserves `|U_{μj}|² = |U_{τj}|²` for all `j ∈ Fin 3`. -/
-- [helper]
theorem uTBM_mu_tau_symmetry :
    (∀ j : Fin 3, (gMuTau * uTBM) 1 j = -uTBM 2 j ∧ (gMuTau * uTBM) 2 j = -uTBM 1 j) ∧
    (∀ j : Fin 3, uTBM 1 j ^ 2 = uTBM 2 j ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> simp [Matrix.mul_apply, gMuTau, uTBM, Fin.sum_univ_three]
  · intro j
    fin_cases j <;> simp [uTBM]

/-- Real `1-2` charged-lepton Cabibbo rotation matrix `R_{12}(θ_C)`. -/
noncomputable def rot12 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => Real.cos θ
    | 0, 1 => Real.sin θ
    | 1, 0 => -Real.sin θ
    | 1, 1 => Real.cos θ
    | 2, 2 => 1
    | _, _ => 0

/-- Cabibbo-rotated PMNS matrix `U(θ_C) = R_{12}(θ_C)ᵀ U_TBM`. -/
noncomputable def uPMNSCabibbo (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (rot12 θ).transpose * uTBM

/-- Exact first-order `D_4`-triality-breaking Cabibbo sum rule:
    `|U(θ_C)_{e3}|² = sin²(θ_C) / 2` and `|U(θ_C)_{e2}|² = (cos θ_C - sin θ_C)² / 3`. -/
-- [helper]
theorem uPMNSCabibbo_sum_rule (θ : ℝ) :
    uPMNSCabibbo θ 0 2 = -(Real.sin θ / Real.sqrt 2) ∧
    uPMNSCabibbo θ 0 2 ^ 2 = Real.sin θ ^ 2 / 2 ∧
    uPMNSCabibbo θ 0 1 ^ 2 = (Real.cos θ - Real.sin θ) ^ 2 / 3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h02 : uPMNSCabibbo θ 0 2 = -(Real.sin θ / Real.sqrt 2) := by
    simp [uPMNSCabibbo, Matrix.mul_apply, Matrix.transpose_apply, rot12, uTBM, Fin.sum_univ_three]
    ring
  have h01 : uPMNSCabibbo θ 0 1 = (Real.cos θ - Real.sin θ) / Real.sqrt 3 := by
    simp [uPMNSCabibbo, Matrix.mul_apply, Matrix.transpose_apply, rot12, uTBM, Fin.sum_univ_three]
    ring
  refine ⟨h02, ?_, ?_⟩
  · rw [h02, neg_sq, div_pow, h2]
  · rw [h01, div_pow, h3]

/-- Exact numerical bracket at the PDG Cabibbo parameter `sin θ_C = 9 / 40 = 0.225`:
    `0.159 < (0.225) / √2 < 0.160`. -/
-- [helper]
theorem cabibbo_reactor_angle_bracket :
    (159 / 1000 : ℝ) < (9 / 40 : ℝ) / Real.sqrt 2 ∧
    (9 / 40 : ℝ) / Real.sqrt 2 < (160 / 1000 : ℝ) := by
  have h2pos : 0 < Real.sqrt 2 := by positivity
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : (159 / 1000 : ℝ) * Real.sqrt 2 < 9 / 40 := by
    nlinarith [sq_nonneg ((159 / 1000 : ℝ) * Real.sqrt 2 - 9 / 40), h2sq, h2pos]
  have hhi : (9 / 40 : ℝ) < (160 / 1000 : ℝ) * Real.sqrt 2 := by
    nlinarith [sq_nonneg ((160 / 1000 : ℝ) * Real.sqrt 2 - 9 / 40), h2sq, h2pos]
  exact ⟨(lt_div_iff₀ h2pos).2 hlo, (div_lt_iff₀ h2pos).2 hhi⟩

/-- **Theorem 4 (Exact `2T`/`A_4` Tribimaximal PMNS Matrix and Cabibbo Sum Rule).** -/
theorem thm_a4_tribimaximal_pmns_and_cabibbo_sum_rule (θ : ℝ) :
    uTBM.transpose * uTBM = 1 ∧
    uTBM 0 0 ^ 2 = 2 / 3 ∧
    uTBM 0 1 ^ 2 = 1 / 3 ∧
    uTBM 0 2 ^ 2 = 0 ∧
    uTBM 1 2 ^ 2 = 1 / 2 ∧
    (∀ j : Fin 3, uTBM 1 j ^ 2 = uTBM 2 j ^ 2) ∧
    uPMNSCabibbo θ 0 2 ^ 2 = Real.sin θ ^ 2 / 2 ∧
    uPMNSCabibbo θ 0 1 ^ 2 = (Real.cos θ - Real.sin θ) ^ 2 / 3 ∧
    ((159 / 1000 : ℝ) < (9 / 40 : ℝ) / Real.sqrt 2 ∧
     (9 / 40 : ℝ) / Real.sqrt 2 < (160 / 1000 : ℝ)) := by
  have hp := uTBM_probabilities
  have hs := uPMNSCabibbo_sum_rule θ
  exact ⟨uTBM_transpose_mul_self, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
    uTBM_mu_tau_symmetry.2, hs.2.1, hs.2.2, cabibbo_reactor_angle_bracket⟩

/-! ## Section 5: Unified Zero-Parameter Certificate and Candid Scope Boundary -/

/-- **Theorem 5 (Unified Zero-Parameter `D_4` Triality and 24-Cell Spectral-Action Certificate).**
    Bundles all exact zero-parameter algebraic necessities established in Theorems 1–4.
    Scale-dependent RG running (`M_U → M_Z`), the representation-theoretic embedding from `D_4`
    triality to `3 × 16_L` generations, Yukawa eigenvalue ratios, and the `σ`-singlet threshold
    scale are explicitly outside the zero-parameter algebraic base and are documented in the
    companion numerical audit and preprint. -/
theorem thm_d4_triality_zero_parameter_unified_certificate
    (θ : ℝ) (x : Fin 12 → ℝ) (ha : spectralA x ≠ 0) :
    (∀ g : SimpleLieAlgebra, outAutOrder g = 6 ↔ g = .D 4 (by omega)) ∧
    (Finset.univ.filter fun σ : Fin 4 → Fin 4 => isCartanD4Aut σ).card = 6 ∧
    (∀ s : Fin 3, (Finset.univ.filter fun k : Fin 24 => weightSector k = s).card = 8) ∧
    (∀ s : Fin 3, (Finset.univ.filter fun r : Fin 24 => rootSector r = s).card = 8) ∧
    (∑ i : Fin 16, hyperY i) = 0 ∧
    (∑ i : Fin 16, hyperY i ^ 3) = 0 ∧
    (∑ i : Fin 16, weakT3 i ^ 2 * hyperY i) = 0 ∧
    (∑ i : Fin 16, colorT3 i ^ 2 * hyperY i) = 0 ∧
    (∑ i : Fin 16, weakT3 i ^ 2) /
      ((∑ i : Fin 16, weakT3 i ^ 2) + (∑ i : Fin 16, hyperY i ^ 2)) = 3 / 8 ∧
    spectralB x / spectralA x ^ 2 ≥ 1 / 24 ∧
    uTBM.transpose * uTBM = 1 ∧
    uPMNSCabibbo θ 0 2 ^ 2 = Real.sin θ ^ 2 / 2 := by
  have han := spin10_16L_all_six_anomalies_vanish
  have hcas := spin10_16L_casimir_traces
  have hcs := spectral_cauchy_schwarz x
  have haSq : 0 < spectralA x ^ 2 := sq_pos_of_ne_zero ha
  refine ⟨outAutOrder_eq_six_iff, card_cartanD4Aut_eq_six,
    triality_transitive_on_8v_8s_8c.2.1, root24_three_orthogonal_16cells.1,
    han.1, han.2.1, han.2.2.1, han.2.2.2.1, ?_, ?_, uTBM_transpose_mul_self,
    (uPMNSCabibbo_sum_rule θ).2.1⟩
  · rw [hcas.1, hcas.2.1]; norm_num
  · rw [ge_iff_le, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 24) haSq]
    linarith

end D4TrialityZeroParameterSpectralAction
end Work
