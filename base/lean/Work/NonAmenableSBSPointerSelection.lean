module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.LinearAlgebra

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectrum Broadcast Structure, Non-Circular Pointer Selection, and Non-Amenable Baths

Scope: Six constructive algebraic, operator-theoretic, and combinatorial theorems on finite-dimensional
open quantum systems, Spectrum Broadcast Structure (SBS), non-circular Kraus pointer-subalgebra
selection, unmodified local unitary collision trichotomies, non-amenable vs amenable bath scaling,
and the exact boundary between multi-observer objectivity and single-shot outcome actualization:

1. `thm_nsps_sbs_orthogonality_zero_disturbance_and_agreement`:
   For any finite-dimensional multipartite Spectrum Broadcast Structure state with probability weights
   `p` and mutually orthogonal fragment projections `Π k j` resolving the fragment supports `σ k i`,
   proves mutual fragment orthogonality `σ k i * σ k j = 0` (`i ≠ j`), exact Lüders zero-disturbance
   invariance on any single fragment and on any pair of distinct fragments, exact zero-discord
   classical-classical joint statistics on `(S, E_k)`, and exact pairwise inter-observer consensus
   (`P(j₁, j₂) = δ_{j₁, j₂} p_{j₁}`, total agreement `1`) across arbitrary independent fragments.

2. `thm_nsps_finite_overlap_sbs_stability_and_doubly_exponential_decay`:
   For any coherent superposition `|ψ_S⟩ = ∑ c_i |i⟩` (`p_i = |c_i|^2`, `∑ p_i = 1`) branching into
   `M` independent environment fragments with per-fragment overlap bound `cAbs (γ k i j) ≤ ε`
   (`0 ≤ ε < 1`), proves exact off-diagonal suppression `≤ √(p_i p_j) ε^M`, exact entrywise `ℓ¹`
   error ceiling `≤ (∑_{i ≠ j} √(p_i p_j)) ε^M ≤ (d - 1) ε^M`, exact pure-state Gram-Schmidt
   orthogonalization distance `2 η` for overlap `η < 1`, and the combined macro-fragment SBS ceiling
   `2 √(p_0 p_1) ε^{M_unobs} + 2 min(p_0, p_1) K ε^m ≤ ε^{M_unobs} + K ε^m` collapsing doubly
   exponentially (`ε^{18^D}`) on non-amenable branching baths.

3. `thm_nsps_kraus_multiplicative_domain_pointer_subalgebra`:
   For arbitrary finite dimension `d` and arbitrary CPTP Kraus family `{K_α}` (`∑ K_αᴴ K_α = 1`,
   without assuming unitality or pre-wired copy couplings), proves the exact Heisenberg commutator
   remainder identity `∑ [A, K_α]ᴴ [A, K_α] = Φ^*(Aᴴ A) - Φ^*(Aᴴ) A - Aᴴ Φ^*(A) + Aᴴ A`, the exact
   Frobenius trace identity, the exact general non-unital noiseless-observable equivalence
   `(Φ^*(A) = A ∧ Φ^*(Aᴴ A) = Aᴴ A) ↔ ∀ α, K_α A = A K_α`, the symmetric `*-subalgebra` equivalence
   with `pointerAlgebra K`, the unital Lindblad-Kribs fixed-point reduction `Φ^*(A) = A ↔ pointerAlgebra K A`,
   and full `*-subalgebra` closure (`1`, `+`, `•`, `*`, `ᴴ`).

4. `thm_nsps_three_regime_unitary_collision_trichotomy`:
   Constructs three explicit, unmodified local unitary collision matrices over `ℂ` (`Uᴴ U = 1`,
   `U Uᴴ = 1`, rational angle `cos θ = 3/5, sin θ = 4/5`) and extracts their exact CPTP Kraus
   operators `K_α = ⟨α| U |0⟩`:
   (A) anisotropic `Z ⊗ X` collision selecting a unique nontrivial strictly commutative diagonal
       pointer algebra `ℂ ⊕ ℂ` with exact single-collision overlap `7/25`;
   (B) collective two-qubit `((Z_1 + Z_2)/2) ⊗ X_E` collision preserving a non-Abelian `M_2(ℂ)`
       decoherence-free subsystem (`∃ X_L Z_L ∈ pointerAlgebra, X_L Z_L ≠ Z_L X_L`), refuting
       universal commutativity of pointer algebras;
   (C) isotropic partial-SWAP Heisenberg collision generating a strictly non-unital channel with
       trivial commutant `ℂ I`, refuting universal pointer survival.

5. `thm_nsps_nonamenable_growth_vs_amenable_dominance`:
   Proves that the exponential non-amenable shell volume `18^D` strictly dominates the amenable
   `ℤ^d` ball volume `(2 D + 1)^d` for every dimension `d : ℕ` beyond the explicit threshold
   `D ≥ d (d + 2) + 1` (with tight thresholds `D ≥ 1` for `d = 1, 2`, `D ≥ 2` for `d = 3`,
   and `D ≥ 3` for `d = 4`),
   strictly dominates amenable coherence suppression `ε^{18^D} < ε^{(2D+1)^d}` for all `0 < ε < 1`,
   and simultaneously supports `K` macro-fragments of size `m` alongside `M_unobs ≥ K m` unobserved
   spins whenever `2 K m ≤ 18^D`.

6. `thm_nsps_sbs_mixedness_and_single_shot_measurement_boundary`:
   Proves the exact purity deficit `∑ p_i^2 ≤ 1 - 2 p_{i₀} p_{i₁} < 1` for any distribution with
   two active branches (`p_{i₀} > 0, p_{i₁} > 0`), showing that every nontrivial SBS state has
   strictly sub-unit purity and can never equal any pure rank-1 state (`P^2 = P, Tr(P) = 1`),
   contrasted with exact global unitary purity conservation `Tr((U^t ρ (U^t)ᴴ)^2) = Tr(ρ^2)` and
   exact finite-order cavity coherence revival `U^T = 1 → evolveU U (t + T) ρ = evolveU U t ρ`.

Does not prove: Infinite-dimensional von Neumann / Type III continuum extensions, generic
non-integrable interacting bath dynamics without independent fragment collisions, or a derivation
of single-shot stochastic outcome actualization from unitary evolution alone.

Six public headline theorems:
1. `Work.NonAmenableSBSPointerSelection.thm_nsps_sbs_orthogonality_zero_disturbance_and_agreement`
2. `Work.NonAmenableSBSPointerSelection.thm_nsps_finite_overlap_sbs_stability_and_doubly_exponential_decay`
3. `Work.NonAmenableSBSPointerSelection.thm_nsps_kraus_multiplicative_domain_pointer_subalgebra`
4. `Work.NonAmenableSBSPointerSelection.thm_nsps_three_regime_unitary_collision_trichotomy`
5. `Work.NonAmenableSBSPointerSelection.thm_nsps_nonamenable_growth_vs_amenable_dominance`
6. `Work.NonAmenableSBSPointerSelection.thm_nsps_sbs_mixedness_and_single_shot_measurement_boundary`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace NonAmenableSBSPointerSelection

open scoped Matrix
open Work.Base.LA

/-! ## Section 1: Tensor Operators & Exact Horodecki-Korbicz SBS Algebra -/

/-- Explicit Kronecker tensor product `A ⊗ B` of two complex matrices on product index types. -/
def tensorOp {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun x y => A x.1 y.1 * B x.2 y.2

/-- Computational rank-1 diagonal projector `|i⟩⟨i|` on `Fin d`. -/
def projBasis {d : ℕ} (i : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if a = i ∧ b = i then 1 else 0

/-- Exact product law `(A₁ ⊗ B₁) * (A₂ ⊗ B₂) = (A₁ * A₂) ⊗ (B₁ * B₂)`. -/
-- [helper]
theorem tensorOp_mul {α β : Type*} [Fintype α] [Fintype β]
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    tensorOp A₁ B₁ * tensorOp A₂ B₂ = tensorOp (A₁ * A₂) (B₁ * B₂) := by
  ext x y
  simp only [Matrix.mul_apply, tensorOp]
  rw [Fintype.sum_prod_type]
  calc ∑ a : α, ∑ b : β, (A₁ x.1 a * B₁ x.2 b) * (A₂ a y.1 * B₂ b y.2)
      = ∑ a : α, ∑ b : β, (A₁ x.1 a * A₂ a y.1) * (B₁ x.2 b * B₂ b y.2) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a : α, (A₁ x.1 a * A₂ a y.1) * (∑ b : β, B₁ x.2 b * B₂ b y.2) := by
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    _ = (∑ a : α, A₁ x.1 a * A₂ a y.1) * (∑ b : β, B₁ x.2 b * B₂ b y.2) := by
          rw [Finset.sum_mul]

/-- Exact adjoint law `(A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`. -/
-- [helper]
theorem tensorOp_conjTranspose {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (tensorOp A B)ᴴ = tensorOp Aᴴ Bᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensorOp, star_mul']

/-- Exact unit law `1 ⊗ 1 = 1` on product index types. -/
-- [helper]
theorem tensorOp_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    tensorOp (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
  ext x y
  simp only [tensorOp, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2]

/-- Exact trace factorization `Tr(A ⊗ B) = Tr(A) * Tr(B)`. -/
-- [helper]
theorem trace_tensorOp {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (tensorOp A B).trace = A.trace * B.trace := by
  unfold Matrix.trace Matrix.diag
  simp only [tensorOp]
  rw [Fintype.sum_prod_type]
  calc ∑ a : α, ∑ b : β, A a a * B b b
      = ∑ a : α, A a a * (∑ b : β, B b b) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    _ = (∑ a : α, A a a) * (∑ b : β, B b b) := (Finset.sum_mul ..).symm

/-- Exact product of diagonal basis projectors: `|i⟩⟨i| * |j⟩⟨j| = δ_{ij} |i⟩⟨i|`. -/
-- [helper]
theorem projBasis_mul {d : ℕ} (i j : Fin d) :
    projBasis i * projBasis j = if i = j then projBasis i else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, projBasis]
    rw [Finset.sum_eq_single i]
    · by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
    · intro k _ hki
      simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte, Matrix.zero_apply, projBasis]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]

/-- Trace of each basis projector `|i⟩⟨i|` equals `1`. -/
-- [helper]
theorem trace_projBasis {d : ℕ} (i : Fin d) : (projBasis i).trace = 1 := by
  unfold Matrix.trace Matrix.diag projBasis
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Trace of the identity matrix `1 : Matrix (Fin d) (Fin d) ℂ` equals `(d : ℂ)`. -/
-- [helper]
theorem trace_one_fin {d : ℕ} : (1 : Matrix (Fin d) (Fin d) ℂ).trace = (d : ℂ) := by
  unfold Matrix.trace Matrix.diag
  simp

/-- Finite-sum matrix trace linearity. -/
-- [helper]
theorem trace_sum_fin {α ι : Type*} [Fintype α] [Fintype ι]
    (f : ι → Matrix α α ℂ) : (∑ k : ι, f k).trace = ∑ k : ι, (f k).trace := by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.sum_apply]
  exact Finset.sum_comm

/-- Scalar-matrix trace linearity on arbitrary finite index types. -/
-- [helper]
theorem trace_smul_gen {α : Type*} [Fintype α] (c : ℂ) (A : Matrix α α ℂ) :
    (c • A).trace = c * A.trace := by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Bipartite Spectrum Broadcast Structure state `ρ_{S E_k} = ∑_i p_i |i⟩⟨i|_S ⊗ σ_{k}^{(i)}`. -/
def sbsBipartite {d dimE : ℕ} (p : Fin d → ℝ)
    (σ : Fin d → Matrix (Fin dimE) (Fin dimE) ℂ) :
    Matrix (Fin d × Fin dimE) (Fin d × Fin dimE) ℂ :=
  ∑ i : Fin d, (p i : ℂ) • tensorOp (projBasis i) (σ i)

/-- Tripartite Spectrum Broadcast Structure state on system `S` and two independent fragments
    `E_{k₁}, E_{k₂}`: `ρ_{S E_{k₁} E_{k₂}} = ∑_i p_i |i⟩⟨i|_S ⊗ σ_{k₁}^{(i)} ⊗ σ_{k₂}^{(i)}`. -/
def sbsTripartite {d dimE : ℕ} (p : Fin d → ℝ)
    (σ₁ σ₂ : Fin d → Matrix (Fin dimE) (Fin dimE) ℂ) :
    Matrix (Fin d × (Fin dimE × Fin dimE)) (Fin d × (Fin dimE × Fin dimE)) ℂ :=
  ∑ i : Fin d, (p i : ℂ) • tensorOp (projBasis i) (tensorOp (σ₁ i) (σ₂ i))

/-- Lüders projective measurement channel on fragment `E` of a bipartite state `ρ_{SE}` using
    projectors `proj : Fin d → Matrix (Fin dimE) (Fin dimE) ℂ`. -/
def ludersBipartite {d dimE : ℕ}
    (proj : Fin d → Matrix (Fin dimE) (Fin dimE) ℂ)
    (ρ : Matrix (Fin d × Fin dimE) (Fin d × Fin dimE) ℂ) :
    Matrix (Fin d × Fin dimE) (Fin d × Fin dimE) ℂ :=
  ∑ j : Fin d, tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (proj j) * ρ *
    tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (proj j)

/-- Joint Lüders projective measurement channel on two independent fragments `E_{k₁}, E_{k₂}`
    of a tripartite state `ρ_{S E_{k₁} E_{k₂}}`. -/
def ludersTripartite {d dimE : ℕ}
    (proj₁ proj₂ : Fin d → Matrix (Fin dimE) (Fin dimE) ℂ)
    (ρ : Matrix (Fin d × (Fin dimE × Fin dimE)) (Fin d × (Fin dimE × Fin dimE)) ℂ) :
    Matrix (Fin d × (Fin dimE × Fin dimE)) (Fin d × (Fin dimE × Fin dimE)) ℂ :=
  ∑ j₁ : Fin d, ∑ j₂ : Fin d,
    tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (tensorOp (proj₁ j₁) (proj₂ j₂)) * ρ *
    tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (tensorOp (proj₁ j₁) (proj₂ j₂))

/-- Exact Horodecki-Korbicz fragment support-orthogonality specification across `M` fragments. -/
structure SBSFragmentFamily (d M dimE : ℕ) where
  p : Fin d → ℝ
  hpNonneg : ∀ i : Fin d, 0 ≤ p i
  hpSum : ∑ i : Fin d, p i = 1
  σ : Fin M → Fin d → Matrix (Fin dimE) (Fin dimE) ℂ
  proj : Fin M → Fin d → Matrix (Fin dimE) (Fin dimE) ℂ
  hσTrace : ∀ (k : Fin M) (i : Fin d), (σ k i).trace = 1
  hProjMul : ∀ (k : Fin M) (i j : Fin d), proj k i * proj k j = if i = j then proj k i else 0
  hProjLeft : ∀ (k : Fin M) (i j : Fin d), proj k j * σ k i = if j = i then σ k i else 0
  hProjRight : ∀ (k : Fin M) (i j : Fin d), σ k i * proj k j = if j = i then σ k i else 0

/-- Headline Theorem 1 (Exact Horodecki-Korbicz SBS Algebraic Characterization):
    For any finite-dimensional multipartite SBS family across `M` environment fragments:
    (1) distinct pointer states on every fragment have mutually orthogonal supports
        (`σ k i * σ k j = 0` for `i ≠ j`);
    (2) projective Lüders measurement on any fragment `k` leaves the global system-fragment state
        `ρ_{S E_k}` identically undisturbed (`ludersBipartite (proj k) ρ_k = ρ_k`);
    (3) joint system-fragment measurement statistics are strictly classical-classical with zero
        discord (`Tr((|i⟩⟨i| ⊗ proj k j) ρ_k) = δ_{ij} p_i`);
    (4) on any pair of fragments `(k₁, k₂)`, joint fragment measurement leaves `ρ_{S E_{k₁} E_{k₂}}`
        identically invariant, produces exact consensus (`P(j₁, j₂) = δ_{j₁, j₂} p_{j₁}`), assigns
        zero probability to disagreement (`j₁ ≠ j₂ → P(j₁, j₂) = 0`), and sums to total agreement `1`. -/
theorem thm_nsps_sbs_orthogonality_zero_disturbance_and_agreement
    {d M dimE : ℕ} (F : SBSFragmentFamily d M dimE) :
    (∀ (k : Fin M) (i j : Fin d), i ≠ j → F.σ k i * F.σ k j = 0) ∧
    (∀ (k : Fin M),
      ludersBipartite (F.proj k) (sbsBipartite F.p (F.σ k)) = sbsBipartite F.p (F.σ k)) ∧
    (∀ (k : Fin M) (i j : Fin d),
      (tensorOp (projBasis i) (F.proj k j) * sbsBipartite F.p (F.σ k)).trace =
        if i = j then (F.p i : ℂ) else 0) ∧
    (∀ (k₁ k₂ : Fin M),
      ludersTripartite (F.proj k₁) (F.proj k₂) (sbsTripartite F.p (F.σ k₁) (F.σ k₂)) =
        sbsTripartite F.p (F.σ k₁) (F.σ k₂) ∧
      (∀ (j₁ j₂ : Fin d),
        (tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (tensorOp (F.proj k₁ j₁) (F.proj k₂ j₂)) *
          sbsTripartite F.p (F.σ k₁) (F.σ k₂)).trace =
          if j₁ = j₂ then (F.p j₁ : ℂ) else 0) ∧
      (∑ j : Fin d,
        (tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (tensorOp (F.proj k₁ j) (F.proj k₂ j)) *
          sbsTripartite F.p (F.σ k₁) (F.σ k₂)).trace) = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    have hL : F.σ k i * F.proj k i = F.σ k i := by simpa using F.hProjRight k i i
    have hR : F.proj k j * F.σ k j = F.σ k j := by simpa using F.hProjLeft k j j
    have hOrth : F.proj k i * F.proj k j = 0 := by simpa [hij] using F.hProjMul k i j
    calc F.σ k i * F.σ k j
        = (F.σ k i * F.proj k i) * (F.proj k j * F.σ k j) := by rw [hL, hR]
      _ = F.σ k i * (F.proj k i * F.proj k j) * F.σ k j := by simp only [Matrix.mul_assoc]
      _ = F.σ k i * 0 * F.σ k j := by rw [hOrth]
      _ = 0 := by simp
  · intro k
    unfold ludersBipartite sbsBipartite
    have hTerm : ∀ (j i : Fin d),
        tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (F.proj k j) *
          ((F.p i : ℂ) • tensorOp (projBasis i) (F.σ k i)) *
          tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (F.proj k j) =
        if j = i then (F.p i : ℂ) • tensorOp (projBasis i) (F.σ k i) else 0 := by
      intro j i
      rw [Matrix.mul_smul, Matrix.smul_mul, tensorOp_mul, tensorOp_mul,
        Matrix.one_mul, Matrix.mul_one, F.hProjLeft k i j]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, F.hProjRight k j j]
      · simp only [hji, ↓reduceIte, Matrix.zero_mul]
        have hZ : tensorOp (projBasis i) (0 : Matrix (Fin dimE) (Fin dimE) ℂ) = 0 := by
          ext x y; simp [tensorOp]
        rw [hZ, smul_zero]
    calc ∑ j : Fin d, tensorOp 1 (F.proj k j) *
            (∑ i : Fin d, (F.p i : ℂ) • tensorOp (projBasis i) (F.σ k i)) * tensorOp 1 (F.proj k j)
        = ∑ j : Fin d, ∑ i : Fin d,
            tensorOp 1 (F.proj k j) * ((F.p i : ℂ) • tensorOp (projBasis i) (F.σ k i)) *
              tensorOp 1 (F.proj k j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ i : Fin d, ∑ j : Fin d,
            if j = i then (F.p i : ℂ) • tensorOp (projBasis i) (F.σ k i) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hTerm j i
      _ = ∑ i : Fin d, (F.p i : ℂ) • tensorOp (projBasis i) (F.σ k i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro k i j
    unfold sbsBipartite
    rw [Matrix.mul_sum, trace_sum_fin]
    have hEntry : ∀ r : Fin d,
        (tensorOp (projBasis i) (F.proj k j) *
          ((F.p r : ℂ) • tensorOp (projBasis r) (F.σ k r))).trace =
        if r = i ∧ j = i then (F.p i : ℂ) else 0 := by
      intro r
      rw [Matrix.mul_smul, trace_smul_gen, tensorOp_mul, trace_tensorOp,
        projBasis_mul, F.hProjLeft k r j]
      by_cases hri : r = i
      · subst hri
        by_cases hji : j = r
        · subst hji
          simp only [↓reduceIte, and_self, trace_projBasis, F.hσTrace k j, mul_one]
        · simp only [↓reduceIte, hji, and_false, Matrix.trace_zero, mul_zero]
      · have hir : i ≠ r := Ne.symm hri
        simp only [hir, hri, false_and, ↓reduceIte, Matrix.trace_zero, zero_mul, mul_zero]
    calc ∑ r : Fin d,
            (tensorOp (projBasis i) (F.proj k j) *
              ((F.p r : ℂ) • tensorOp (projBasis r) (F.σ k r))).trace
        = ∑ r : Fin d, if r = i ∧ j = i then (F.p i : ℂ) else 0 :=
          Finset.sum_congr rfl fun r _ => hEntry r
      _ = if i = j then (F.p i : ℂ) else 0 := by
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, and_true, Finset.sum_ite_eq', Finset.mem_univ]
          · have hji : j ≠ i := Ne.symm hij
            simp only [hij, hji, and_false, ↓reduceIte, Finset.sum_const_zero]
  · intro k₁ k₂
    have hConsensus : ∀ j₁ j₂ : Fin d,
        (tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (tensorOp (F.proj k₁ j₁) (F.proj k₂ j₂)) *
          sbsTripartite F.p (F.σ k₁) (F.σ k₂)).trace =
        if j₁ = j₂ then (F.p j₁ : ℂ) else 0 := by
      intro j₁ j₂
      unfold sbsTripartite
      rw [Matrix.mul_sum, trace_sum_fin]
      have hEntry : ∀ r : Fin d,
          (tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (tensorOp (F.proj k₁ j₁) (F.proj k₂ j₂)) *
            ((F.p r : ℂ) • tensorOp (projBasis r) (tensorOp (F.σ k₁ r) (F.σ k₂ r)))).trace =
          if r = j₁ ∧ j₁ = j₂ then (F.p j₁ : ℂ) else 0 := by
        intro r
        rw [Matrix.mul_smul, trace_smul_gen, tensorOp_mul, Matrix.one_mul, tensorOp_mul,
          trace_tensorOp, trace_tensorOp, trace_projBasis, one_mul,
          F.hProjLeft k₁ r j₁, F.hProjLeft k₂ r j₂]
        by_cases h1 : j₁ = r
        · subst h1
          by_cases h2 : j₂ = j₁
          · subst h2
            simp only [↓reduceIte, and_self, F.hσTrace k₁ j₂, F.hσTrace k₂ j₂, mul_one]
          · have h2' : j₁ ≠ j₂ := Ne.symm h2
            simp only [↓reduceIte, h2, h2', and_false, Matrix.trace_zero, mul_zero]
        · have h1' : r ≠ j₁ := Ne.symm h1
          simp only [h1, h1', false_and, ↓reduceIte, Matrix.trace_zero, zero_mul, mul_zero]
      calc ∑ r : Fin d,
              (tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (tensorOp (F.proj k₁ j₁) (F.proj k₂ j₂)) *
                ((F.p r : ℂ) • tensorOp (projBasis r) (tensorOp (F.σ k₁ r) (F.σ k₂ r)))).trace
          = ∑ r : Fin d, if r = j₁ ∧ j₁ = j₂ then (F.p j₁ : ℂ) else 0 :=
            Finset.sum_congr rfl fun r _ => hEntry r
        _ = if j₁ = j₂ then (F.p j₁ : ℂ) else 0 := by
            by_cases h12 : j₁ = j₂
            · subst h12
              simp only [↓reduceIte, and_true, Finset.sum_ite_eq', Finset.mem_univ]
            · simp only [h12, and_false, ↓reduceIte, Finset.sum_const_zero]
    refine ⟨?_, hConsensus, ?_⟩
    · unfold ludersTripartite sbsTripartite
      have hTerm : ∀ (j₁ j₂ i : Fin d),
          tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (tensorOp (F.proj k₁ j₁) (F.proj k₂ j₂)) *
            ((F.p i : ℂ) • tensorOp (projBasis i) (tensorOp (F.σ k₁ i) (F.σ k₂ i))) *
            tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (tensorOp (F.proj k₁ j₁) (F.proj k₂ j₂)) =
          if j₁ = i ∧ j₂ = i then
            (F.p i : ℂ) • tensorOp (projBasis i) (tensorOp (F.σ k₁ i) (F.σ k₂ i))
          else 0 := by
        intro j₁ j₂ i
        rw [Matrix.mul_smul, Matrix.smul_mul, tensorOp_mul, tensorOp_mul,
          Matrix.one_mul, Matrix.mul_one, tensorOp_mul, tensorOp_mul,
          F.hProjLeft k₁ i j₁, F.hProjLeft k₂ i j₂]
        by_cases h1 : j₁ = i
        · subst h1
          by_cases h2 : j₂ = j₁
          · subst h2
            simp only [↓reduceIte, and_self, F.hProjRight k₁ j₂ j₂, F.hProjRight k₂ j₂ j₂]
          · simp only [↓reduceIte, h2, and_false, Matrix.zero_mul]
            have hZ : tensorOp (projBasis j₁)
                (tensorOp (F.σ k₁ j₁ * F.proj k₁ j₁) (0 : Matrix (Fin dimE) (Fin dimE) ℂ)) = 0 := by
              ext x y; simp [tensorOp]
            rw [hZ, smul_zero]
        · simp only [h1, false_and, ↓reduceIte, Matrix.zero_mul]
          have hZ : tensorOp (projBasis i)
              (tensorOp (0 : Matrix (Fin dimE) (Fin dimE) ℂ)
                ((if j₂ = i then F.σ k₂ i else 0) * F.proj k₂ j₂)) = 0 := by
            ext x y; simp [tensorOp]
          rw [hZ, smul_zero]
      calc ∑ j₁ : Fin d, ∑ j₂ : Fin d,
              tensorOp 1 (tensorOp (F.proj k₁ j₁) (F.proj k₂ j₂)) *
                (∑ i : Fin d, (F.p i : ℂ) • tensorOp (projBasis i) (tensorOp (F.σ k₁ i) (F.σ k₂ i))) *
                tensorOp 1 (tensorOp (F.proj k₁ j₁) (F.proj k₂ j₂))
          = ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ i : Fin d,
              if j₁ = i ∧ j₂ = i then
                (F.p i : ℂ) • tensorOp (projBasis i) (tensorOp (F.σ k₁ i) (F.σ k₂ i))
              else 0 := by
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Matrix.mul_sum, Matrix.sum_mul]
            exact Finset.sum_congr rfl fun i _ => hTerm j₁ j₂ i
        _ = ∑ i : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d,
              (if j₁ = i ∧ j₂ = i then
                (F.p i : ℂ) • tensorOp (projBasis i) (tensorOp (F.σ k₁ i) (F.σ k₂ i))
              else 0) := by
            have hSwap1 :
                (∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ i : Fin d,
                  (if j₁ = i ∧ j₂ = i then
                    (F.p i : ℂ) • tensorOp (projBasis i) (tensorOp (F.σ k₁ i) (F.σ k₂ i))
                  else 0)) =
                ∑ j₁ : Fin d, ∑ i : Fin d, ∑ j₂ : Fin d,
                  (if j₁ = i ∧ j₂ = i then
                    (F.p i : ℂ) • tensorOp (projBasis i) (tensorOp (F.σ k₁ i) (F.σ k₂ i))
                  else 0) := Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
            exact hSwap1.trans Finset.sum_comm
        _ = ∑ i : Fin d, (F.p i : ℂ) • tensorOp (projBasis i) (tensorOp (F.σ k₁ i) (F.σ k₂ i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hInner :
                (∑ j₁ : Fin d, ∑ j₂ : Fin d,
                  (if j₁ = i ∧ j₂ = i then
                    (F.p i : ℂ) • tensorOp (projBasis i) (tensorOp (F.σ k₁ i) (F.σ k₂ i))
                  else 0)) =
                ∑ j₁ : Fin d, (if j₁ = i then
                    (F.p i : ℂ) • tensorOp (projBasis i) (tensorOp (F.σ k₁ i) (F.σ k₂ i))
                  else 0) := by
              refine Finset.sum_congr rfl fun j₁ _ => ?_
              by_cases h1 : j₁ = i
              · subst h1
                simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
            rw [hInner]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · calc ∑ j : Fin d,
              (tensorOp (1 : Matrix (Fin d) (Fin d) ℂ) (tensorOp (F.proj k₁ j) (F.proj k₂ j)) *
                sbsTripartite F.p (F.σ k₁) (F.σ k₂)).trace
          = ∑ j : Fin d, (F.p j : ℂ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simpa only [↓reduceIte] using hConsensus j j
        _ = ((∑ j : Fin d, F.p j : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
        _ = (1 : ℂ) := by rw [F.hpSum, Complex.ofReal_one]

/-! ## Section 2: Finite-Overlap SBS Stability & Doubly-Exponential Convergence -/

/-- Exact complex modulus `|z| = √(normSq z)` built directly on `Complex.normSq` and `Real.sqrt`. -/
noncomputable def cAbs (z : ℂ) : ℝ :=
  Real.sqrt (Complex.normSq z)

/-- Nonnegativity of `cAbs`. -/
-- [helper]
theorem cAbs_nonneg (z : ℂ) : 0 ≤ cAbs z :=
  Real.sqrt_nonneg _

/-- Exact square `cAbs z ^ 2 = Complex.normSq z`. -/
-- [helper]
theorem cAbs_sq (z : ℂ) : cAbs z ^ 2 = Complex.normSq z :=
  Real.sq_sqrt (Complex.normSq_nonneg z)

/-- Multiplicativity `cAbs (z * w) = cAbs z * cAbs w`. -/
-- [helper]
theorem cAbs_mul (z w : ℂ) : cAbs (z * w) = cAbs z * cAbs w := by
  unfold cAbs
  rw [Complex.normSq_mul, Real.sqrt_mul (Complex.normSq_nonneg z)]

/-- Conjugation invariance `cAbs (star z) = cAbs z`. -/
-- [helper]
theorem cAbs_star (z : ℂ) : cAbs (star z) = cAbs z := by
  unfold cAbs
  rw [Complex.star_def, Complex.normSq_conj]

/-- Modulus of a finite product equals the product of moduli. -/
-- [helper]
theorem cAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    cAbs (∏ k ∈ s, f k) = ∏ k ∈ s, cAbs (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, cAbs, Complex.normSq_one, Real.sqrt_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, cAbs_mul, ih]

/-- Reduced system density matrix after `M` independent environment collisions with initial
    amplitudes `c : Fin d → ℂ` and per-fragment overlaps `γ : Fin M → Fin d → Fin d → ℂ`. -/
def reducedDecoheredState {d M : ℕ} (c : Fin d → ℂ)
    (γ : Fin M → Fin d → Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => c i * star (c j) * (∏ k : Fin M, γ k i j)

/-- Exact diagonal pointer density matrix `diag(p)` with `p i = |c i|^2`. -/
def pointerDiagState {d : ℕ} (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if i = j then (p i : ℂ) else 0

/-- Cauchy-Schwarz off-diagonal coherence ceiling: for any probability vector `p : Fin d → ℝ`
    (`p i ≥ 0`, `∑ p i = 1`, `d ≥ 1`), `∑_{i ≠ j} √(p_i p_j) ≤ d - 1`. -/
-- [helper]
theorem offDiag_sqrt_prob_sum_le {d : ℕ} (p : Fin d → ℝ)
    (hpNN : ∀ i : Fin d, 0 ≤ p i) (hpSum : ∑ i : Fin d, p i = 1) :
    (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else Real.sqrt (p i * p j)) ≤ (d : ℝ) - 1 := by
  have hDiffNN : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (Real.sqrt (p i) - Real.sqrt (p j)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hExpand :
      (∑ i : Fin d, ∑ j : Fin d, (Real.sqrt (p i) - Real.sqrt (p j)) ^ 2) =
      2 * (d : ℝ) * (∑ i : Fin d, p i) - 2 * (∑ i : Fin d, Real.sqrt (p i)) ^ 2 := by
    have hTerm : ∀ i j : Fin d,
        (Real.sqrt (p i) - Real.sqrt (p j)) ^ 2 =
        p i + p j - 2 * (Real.sqrt (p i) * Real.sqrt (p j)) := by
      intro i j
      have hSqI : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hpNN i)
      have hSqJ : Real.sqrt (p j) ^ 2 = p j := Real.sq_sqrt (hpNN j)
      nlinarith
    simp_rw [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hSum1 : (∑ i : Fin d, ∑ _j : Fin d, p i) = (d : ℝ) * ∑ i : Fin d, p i := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]
    have hSum2 : (∑ _i : Fin d, ∑ j : Fin d, p j) = (d : ℝ) * ∑ j : Fin d, p j := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hSum3 :
        (∑ i : Fin d, ∑ j : Fin d, 2 * (Real.sqrt (p i) * Real.sqrt (p j))) =
        2 * (∑ i : Fin d, Real.sqrt (p i)) ^ 2 := by
      calc ∑ i : Fin d, ∑ j : Fin d, 2 * (Real.sqrt (p i) * Real.sqrt (p j))
          = 2 * ∑ i : Fin d, ∑ j : Fin d, Real.sqrt (p i) * Real.sqrt (p j) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        _ = 2 * ∑ i : Fin d, Real.sqrt (p i) * (∑ j : Fin d, Real.sqrt (p j)) := by
              congr 1
              exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        _ = 2 * ((∑ i : Fin d, Real.sqrt (p i)) * (∑ j : Fin d, Real.sqrt (p j))) := by
              rw [Finset.sum_mul]
        _ = 2 * (∑ i : Fin d, Real.sqrt (p i)) ^ 2 := by ring
    rw [hSum1, hSum2, hSum3]
    ring
  rw [hpSum, mul_one] at hExpand
  have hCS : (∑ i : Fin d, Real.sqrt (p i)) ^ 2 ≤ (d : ℝ) := by linarith
  have hSplit :
      (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else Real.sqrt (p i * p j)) +
      (∑ i : Fin d, p i) = (∑ i : Fin d, Real.sqrt (p i)) ^ 2 := by
    have hDiag : (∑ i : Fin d, p i) =
        ∑ i : Fin d, ∑ j : Fin d, if i = j then Real.sqrt (p i * p j) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Real.sqrt_mul_self (hpNN i)]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hDiag, ← Finset.sum_add_distrib]
    have hMerge :
        (∑ i : Fin d,
          ((∑ j : Fin d, if i = j then (0 : ℝ) else Real.sqrt (p i * p j)) +
           (∑ j : Fin d, if i = j then Real.sqrt (p i * p j) else 0))) =
        ∑ i : Fin d, ∑ j : Fin d, Real.sqrt (p i) * Real.sqrt (p j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, zero_add, Real.sqrt_mul (hpNN i)]
      · simp only [hij, ↓reduceIte, add_zero, Real.sqrt_mul (hpNN i)]
    rw [hMerge]
    calc ∑ i : Fin d, ∑ j : Fin d, Real.sqrt (p i) * Real.sqrt (p j)
        = ∑ i : Fin d, Real.sqrt (p i) * (∑ j : Fin d, Real.sqrt (p j)) :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = (∑ i : Fin d, Real.sqrt (p i)) * (∑ j : Fin d, Real.sqrt (p j)) := (Finset.sum_mul ..).symm
      _ = (∑ i : Fin d, Real.sqrt (p i)) ^ 2 := by ring
  linarith

/-- Standard Hermitian inner product `⟨u | v⟩ = ∑ a, star (u a) * v a` on `ℂ^{dimE}`. -/
def cInner {dimE : ℕ} (u v : Fin dimE → ℂ) : ℂ :=
  ∑ a : Fin dimE, star (u a) * v a

/-- Gram-Schmidt orthogonalized replacement vector `|v_⊥⟩` orthogonal to unit vector `|u⟩`. -/
noncomputable def gramSchmidtOrth {dimE : ℕ} (u v : Fin dimE → ℂ) : Fin dimE → ℂ :=
  let ip := cInner u v
  let s := Real.sqrt (1 - Complex.normSq ip)
  fun a => ((1 / s : ℝ) : ℂ) * (v a - ip * u a)

/-- Exact pure-state orthogonalization lemma: for unit vectors `u, v` with overlap `η = cAbs ⟨u|v⟩ < 1`,
    `v_⊥ = gramSchmidtOrth u v` satisfies `⟨u | v_⊥⟩ = 0`, `⟨v_⊥ | v_⊥⟩ = 1`, `cAbs ⟨v | v_⊥⟩ = √(1 - η^2)`,
    and exact pure-state Schatten-1 trace distance `2 √(1 - |⟨v | v_⊥⟩|^2) = 2 η`. -/
-- [helper]
theorem gramSchmidtOrth_exact_distance {dimE : ℕ} (u v : Fin dimE → ℂ)
    (hu : cInner u u = 1) (hv : cInner v v = 1) (hLt : cAbs (cInner u v) < 1) :
    let ip := cInner u v
    let η := cAbs ip
    let vOrth := gramSchmidtOrth u v
    cInner u vOrth = 0 ∧
    cInner vOrth vOrth = 1 ∧
    cInner v vOrth = ((Real.sqrt (1 - η ^ 2) : ℝ) : ℂ) ∧
    2 * Real.sqrt (1 - Complex.normSq (cInner v vOrth)) = 2 * η := by
  intro ip η vOrth
  have hηNN : 0 ≤ η := cAbs_nonneg ip
  have hηSq : η ^ 2 = Complex.normSq ip := cAbs_sq ip
  have hOneSubPos : 0 < 1 - η ^ 2 := by nlinarith
  have hOneSubPos' : 0 < 1 - Complex.normSq ip := by rwa [← hηSq]
  have hsPos : 0 < Real.sqrt (1 - Complex.normSq ip) := Real.sqrt_pos.mpr hOneSubPos'
  have hsNe : Real.sqrt (1 - Complex.normSq ip) ≠ 0 := ne_of_gt hsPos
  have hsSq : Real.sqrt (1 - Complex.normSq ip) ^ 2 = 1 - Complex.normSq ip :=
    Real.sq_sqrt (le_of_lt hOneSubPos')
  have hVu : cInner v u = star ip := by
    change ∑ a : Fin dimE, star (v a) * u a = star (∑ a : Fin dimE, star (u a) * v a)
    rw [star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_mul', star_star, mul_comm]
  have hOrth : cInner u vOrth = 0 := by
    unfold cInner vOrth gramSchmidtOrth
    calc ∑ a : Fin dimE, star (u a) * (((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) * (v a - ip * u a))
        = ((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) *
            ((∑ a : Fin dimE, star (u a) * v a) - ip * (∑ a : Fin dimE, star (u a) * u a)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = ((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) * (ip - ip * 1) := by
          change ((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) * (ip - ip * cInner u u) = _
          rw [hu]
      _ = 0 := by ring
  have hNormSqVal :
      ∑ a : Fin dimE, star (v a - ip * u a) * (v a - ip * u a) = ((1 - Complex.normSq ip : ℝ) : ℂ) := by
    have hExp : ∀ a : Fin dimE,
        star (v a - ip * u a) * (v a - ip * u a) =
        star (v a) * v a - ip * (star (v a) * u a) - star ip * (star (u a) * v a) +
          (star ip * ip) * (star (u a) * u a) := by
      intro a
      rw [star_sub, star_mul']
      ring
    simp_rw [hExp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change cInner v v - ip * cInner v u - star ip * ip + (star ip * ip) * cInner u u = _
    rw [hv, hu, hVu, mul_one]
    have hConjMul : star ip * ip = (Complex.normSq ip : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    have hMulConj : ip * star ip = (Complex.normSq ip : ℂ) := by
      rw [mul_comm, hConjMul]
    rw [hConjMul, hMulConj, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hNorm : cInner vOrth vOrth = 1 := by
    unfold cInner vOrth gramSchmidtOrth
    have hStarC : star (((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ)) =
        ((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    calc ∑ a : Fin dimE,
            star (((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) * (v a - ip * u a)) *
            (((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) * (v a - ip * u a))
        = (((1 / Real.sqrt (1 - Complex.normSq ip)) ^ 2 : ℝ) : ℂ) *
            ∑ a : Fin dimE, star (v a - ip * u a) * (v a - ip * u a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [star_mul', hStarC, sq, Complex.ofReal_mul]
          ring
      _ = (((1 / Real.sqrt (1 - Complex.normSq ip)) ^ 2 * (1 - Complex.normSq ip) : ℝ) : ℂ) := by
          rw [hNormSqVal, Complex.ofReal_mul]
      _ = 1 := by
          have hR : (1 / Real.sqrt (1 - Complex.normSq ip)) ^ 2 * (1 - Complex.normSq ip) = 1 := by
            rw [div_pow, one_pow, hsSq]
            exact one_div_mul_cancel (ne_of_gt hOneSubPos')
          rw [hR, Complex.ofReal_one]
  have hOverlap : cInner v vOrth = ((Real.sqrt (1 - η ^ 2) : ℝ) : ℂ) := by
    unfold cInner vOrth gramSchmidtOrth
    calc ∑ a : Fin dimE, star (v a) *
            (((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) * (v a - ip * u a))
        = ((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) *
            ((∑ a : Fin dimE, star (v a) * v a) - ip * (∑ a : Fin dimE, star (v a) * u a)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = ((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) * (1 - ip * star ip) := by
          change ((1 / Real.sqrt (1 - Complex.normSq ip) : ℝ) : ℂ) * (cInner v v - ip * cInner v u) = _
          rw [hv, hVu]
      _ = (((1 / Real.sqrt (1 - Complex.normSq ip)) * (1 - Complex.normSq ip) : ℝ) : ℂ) := by
          have hMulConj : ip * star ip = (Complex.normSq ip : ℂ) := by
            rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
          rw [hMulConj, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      _ = ((Real.sqrt (1 - η ^ 2) : ℝ) : ℂ) := by
          congr 1
          rw [hηSq]
          have hMul1 : (1 / Real.sqrt (1 - Complex.normSq ip)) * Real.sqrt (1 - Complex.normSq ip) = 1 :=
            one_div_mul_cancel hsNe
          calc (1 / Real.sqrt (1 - Complex.normSq ip)) * (1 - Complex.normSq ip)
              = (1 / Real.sqrt (1 - Complex.normSq ip)) *
                  (Real.sqrt (1 - Complex.normSq ip) * Real.sqrt (1 - Complex.normSq ip)) := by
                rw [← sq, hsSq]
            _ = ((1 / Real.sqrt (1 - Complex.normSq ip)) * Real.sqrt (1 - Complex.normSq ip)) *
                  Real.sqrt (1 - Complex.normSq ip) := by ring
            _ = 1 * Real.sqrt (1 - Complex.normSq ip) := by rw [hMul1]
            _ = Real.sqrt (1 - Complex.normSq ip) := one_mul _
  refine ⟨hOrth, hNorm, hOverlap, ?_⟩
  rw [hOverlap, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (le_of_lt hOneSubPos)]
  have hSimp : 1 - (1 - η ^ 2) = η ^ 2 := by ring
  rw [hSimp, Real.sqrt_sq hηNN]

/-- Headline Theorem 2 (Finite-Overlap SBS Stability & Doubly-Exponential Non-Amenable Decay):
    (1) For any normalized coherent state `c : Fin d → ℂ` (`p_i = |c_i|^2`, `∑ p_i = 1`) and `M`
        independent environment fragments with per-fragment overlap bound `cAbs (γ k i j) ≤ ε`
        (`0 ≤ ε ≤ 1`, `γ k i i = 1`), the reduced system state `rho = reducedDecoheredState c γ`
        matches `diag(p)` on every diagonal entry, satisfies the exact off-diagonal suppression
        `cAbs (rho i j) ≤ √(p_i p_j) ε^M` (`i ≠ j`), and obeys both the state-dependent `ℓ¹` ceiling
        `≤ (∑_{i ≠ j} √(p_i p_j)) ε^M` and the universal dimension ceiling `≤ (d - 1) ε^M`;
    (2) For any two unit fragment vectors `u, v` with overlap `η = cAbs ⟨u|v⟩ < 1`, Gram-Schmidt
        orthogonalization yields an exact orthogonal state `v_⊥` at exact pure-state trace distance
        `2 η`;
    (3) Combining `M_unobs` unobserved spins and `K` macro-fragments of `m` spins each on a binary
        superposition `(p0, p1)` (`p0, p1 ≥ 0`, `p0 + p1 = 1`), the total multipartite SBS error
        ceiling satisfies `2 √(p0 p1) ε^{M_unobs} + 2 min(p0, p1) K ε^m ≤ ε^{M_unobs} + K ε^m`,
        and for shell depth `D` with `M(D) = 18^D` and `0 ≤ ε < 1`, `ε^{18^(D+1)} ≤ ε^{18^D}`
        strictly whenever `0 < ε`. -/
theorem thm_nsps_finite_overlap_sbs_stability_and_doubly_exponential_decay
    {d M dimE : ℕ} (c : Fin d → ℂ) (γ : Fin M → Fin d → Fin d → ℂ)
    (ε : ℝ) (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
    (hNorm : ∑ i : Fin d, Complex.normSq (c i) = 1)
    (hDiag : ∀ (k : Fin M) (i : Fin d), γ k i i = 1)
    (hOff : ∀ (k : Fin M) (i j : Fin d), i ≠ j → cAbs (γ k i j) ≤ ε) :
    let p : Fin d → ℝ := fun i => Complex.normSq (c i)
    let Δ := reducedDecoheredState c γ - pointerDiagState p
    (∀ i : Fin d, Δ i i = 0) ∧
    (∀ i j : Fin d, i ≠ j → cAbs (Δ i j) ≤ Real.sqrt (p i * p j) * ε ^ M) ∧
    ((∑ i : Fin d, ∑ j : Fin d, cAbs (Δ i j)) ≤
      (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else Real.sqrt (p i * p j)) * ε ^ M) ∧
    ((∑ i : Fin d, ∑ j : Fin d, cAbs (Δ i j)) ≤ ((d : ℝ) - 1) * ε ^ M) ∧
    (∀ (u v : Fin dimE → ℂ), cInner u u = 1 → cInner v v = 1 → cAbs (cInner u v) < 1 →
      cInner u (gramSchmidtOrth u v) = 0 ∧
      cInner (gramSchmidtOrth u v) (gramSchmidtOrth u v) = 1 ∧
      2 * Real.sqrt (1 - Complex.normSq (cInner v (gramSchmidtOrth u v))) =
        2 * cAbs (cInner u v)) ∧
    (∀ (p0 p1 : ℝ) (M_unobs K m : ℕ), 0 ≤ p0 → 0 ≤ p1 → p0 + p1 = 1 →
      2 * Real.sqrt (p0 * p1) * ε ^ M_unobs + 2 * min p0 p1 * (K : ℝ) * ε ^ m ≤
        ε ^ M_unobs + (K : ℝ) * ε ^ m) ∧
    (∀ D : ℕ, 0 < ε → ε < 1 → ε ^ (18 ^ (D + 1)) < ε ^ (18 ^ D)) := by
  intro p Δ
  have hpNN : ∀ i : Fin d, 0 ≤ p i := fun i => Complex.normSq_nonneg (c i)
  have hDiagZero : ∀ i : Fin d, Δ i i = 0 := by
    intro i
    change reducedDecoheredState c γ i i - pointerDiagState p i i = 0
    unfold reducedDecoheredState pointerDiagState
    have hProd : (∏ k : Fin M, γ k i i) = 1 :=
      Finset.prod_eq_one fun k _ => hDiag k i
    rw [hProd, mul_one]
    simp only [↓reduceIte]
    have hMul : c i * star (c i) = (p i : ℂ) := by
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    rw [hMul, sub_self]
  have hOffBound : ∀ i j : Fin d, i ≠ j → cAbs (Δ i j) ≤ Real.sqrt (p i * p j) * ε ^ M := by
    intro i j hij
    have hΔij : Δ i j = c i * star (c j) * (∏ k : Fin M, γ k i j) := by
      change reducedDecoheredState c γ i j - pointerDiagState p i j = _
      unfold reducedDecoheredState pointerDiagState
      simp only [hij, ↓reduceIte, sub_zero]
    rw [hΔij, cAbs_mul, cAbs_mul, cAbs_star, cAbs_prod]
    have hProdLe : (∏ k : Fin M, cAbs (γ k i j)) ≤ ε ^ M := by
      have hGen : ∀ s : Finset (Fin M), (∏ k ∈ s, cAbs (γ k i j)) ≤ ∏ _k ∈ s, ε := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hOff a i j hij) ih (Finset.prod_nonneg fun k _ => cAbs_nonneg _) hε0
      calc (∏ k : Fin M, cAbs (γ k i j))
          ≤ ∏ _k : Fin M, ε := hGen Finset.univ
        _ = ε ^ M := by simp
    have hSqrtEq : cAbs (c i) * cAbs (c j) = Real.sqrt (p i * p j) := by
      unfold cAbs p
      rw [← Real.sqrt_mul (Complex.normSq_nonneg (c i))]
    rw [hSqrtEq]
    exact mul_le_mul_of_nonneg_left hProdLe (Real.sqrt_nonneg _)
  have hL1State :
      (∑ i : Fin d, ∑ j : Fin d, cAbs (Δ i j)) ≤
      (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else Real.sqrt (p i * p j)) * ε ^ M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [hDiagZero i]
      simp only [↓reduceIte, zero_mul, cAbs, Complex.normSq_zero, Real.sqrt_zero, le_refl]
    · simp only [hij, ↓reduceIte]
      exact hOffBound i j hij
  have hL1Dim :
      (∑ i : Fin d, ∑ j : Fin d, cAbs (Δ i j)) ≤ ((d : ℝ) - 1) * ε ^ M := by
    have hCS := offDiag_sqrt_prob_sum_le p hpNN hNorm
    have hPowNN : 0 ≤ ε ^ M := pow_nonneg hε0 M
    exact le_trans hL1State (mul_le_mul_of_nonneg_right hCS hPowNN)
  refine ⟨hDiagZero, hOffBound, hL1State, hL1Dim, ?_, ?_, ?_⟩
  · intro u v hu hv hlt
    have hGS := gramSchmidtOrth_exact_distance u v hu hv hlt
    exact ⟨hGS.1, hGS.2.1, hGS.2.2.2⟩
  · intro p0 p1 M_unobs K m hp0 hp1 hpSum
    have hAMGM : 2 * Real.sqrt (p0 * p1) ≤ 1 := by
      have hSq : 0 ≤ (Real.sqrt p0 - Real.sqrt p1) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt p0 ^ 2 = p0 := Real.sq_sqrt hp0
      have h2 : Real.sqrt p1 ^ 2 = p1 := Real.sq_sqrt hp1
      have hMul : Real.sqrt (p0 * p1) = Real.sqrt p0 * Real.sqrt p1 := Real.sqrt_mul hp0 p1
      nlinarith
    have hMin : 2 * min p0 p1 ≤ 1 := by
      have hle0 : min p0 p1 ≤ p0 := min_le_left p0 p1
      have hle1 : min p0 p1 ≤ p1 := min_le_right p0 p1
      linarith
    have hPowU : 0 ≤ ε ^ M_unobs := pow_nonneg hε0 M_unobs
    have hPowM : 0 ≤ ε ^ m := pow_nonneg hε0 m
    have hKNN : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    have h1 : 2 * Real.sqrt (p0 * p1) * ε ^ M_unobs ≤ 1 * ε ^ M_unobs :=
      mul_le_mul_of_nonneg_right hAMGM hPowU
    have h2 : 2 * min p0 p1 * ((K : ℝ) * ε ^ m) ≤ 1 * ((K : ℝ) * ε ^ m) :=
      mul_le_mul_of_nonneg_right hMin (mul_nonneg hKNN hPowM)
    linarith
  · intro D hPos hLt1
    have hExp : 18 ^ D < 18 ^ (D + 1) := by
      rw [Nat.pow_succ]
      have hP : 0 < 18 ^ D := Nat.pow_pos (by decide : 0 < 18)
      omega
    exact pow_lt_pow_of_lt_one_real hPos hLt1 hExp

/-! ## Section 3: Non-Circular Kraus Multiplicative-Domain & Pointer-Subalgebra Selection -/

/-- Heisenberg dual channel `Φ^*(A) = ∑_α K_αᴴ A K_α` for an arbitrary finite Kraus family. -/
def heisenbergDual {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ α : Fin m, (K α)ᴴ * A * K α

/-- CPTP trace-preservation condition `∑_α K_αᴴ K_α = 1`. -/
def IsCPTP {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∑ α : Fin m, (K α)ᴴ * K α = 1

/-- Unitality condition `∑_α K_α K_αᴴ = 1` (not required for the general multiplicative-domain
    theorem). -/
def IsUnital {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∑ α : Fin m, K α * (K α)ᴴ = 1

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def commutator {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A * B - B * A

/-- Symmetric Kraus commutant `*-subalgebra` `{K_α, K_αᴴ}'`: all observables commuting with
    every Kraus operator and its adjoint. -/
def pointerAlgebra {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ α : Fin m, K α * A = A * K α ∧ (K α)ᴴ * A = A * (K α)ᴴ

/-- Adjoint preservation of `heisenbergDual`: `Φ^*(Aᴴ) = (Φ^*(A))ᴴ`. -/
-- [helper]
theorem heisenbergDual_conjTranspose {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    heisenbergDual K Aᴴ = (heisenbergDual K A)ᴴ := by
  unfold heisenbergDual
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Trace of `Aᴴ * A` equals `(frobSqC A : ℂ)` (exposed locally for general trace reductions). -/
-- [helper]
theorem trace_conjMul_self_eq_frobSqC {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (Aᴴ * A).trace = (frobSqC A : ℂ) := by
  unfold Matrix.trace Matrix.diag frobSqC
  rw [Complex.ofReal_sum]
  calc ∑ j : Fin d, (Aᴴ * A) j j
      = ∑ j : Fin d, ∑ i : Fin d, star (A i j) * A i j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_apply]
    _ = ∑ i : Fin d, ∑ j : Fin d, star (A i j) * A i j := Finset.sum_comm
    _ = ∑ i : Fin d, ((∑ j : Fin d, ((A i j).re ^ 2 + (A i j).im ^ 2) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hNorm : (A i j).re ^ 2 + (A i j).im ^ 2 = Complex.normSq (A i j) := by
            rw [Complex.normSq_apply]; ring
          rw [hNorm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

/-- Exact general CPTP Heisenberg commutator remainder identity (zero unitality required):
    `∑_α [A, K_α]ᴴ [A, K_α] = Φ^*(Aᴴ A) - Φ^*(Aᴴ) A - Aᴴ Φ^*(A) + Aᴴ A`. -/
-- [helper]
theorem heisenberg_commutator_remainder_identity {d m : ℕ}
    (K : Fin m → Matrix (Fin d) (Fin d) ℂ) (hCPTP : IsCPTP K)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (∑ α : Fin m, (commutator A (K α))ᴴ * commutator A (K α)) =
      heisenbergDual K (Aᴴ * A) - heisenbergDual K Aᴴ * A - Aᴴ * heisenbergDual K A + Aᴴ * A := by
  have hTerm : ∀ α : Fin m,
      (commutator A (K α))ᴴ * commutator A (K α) =
      ((K α)ᴴ * (Aᴴ * A) * K α - ((K α)ᴴ * Aᴴ * K α) * A) -
        Aᴴ * ((K α)ᴴ * A * K α) + Aᴴ * ((K α)ᴴ * K α) * A := by
    intro α
    unfold commutator
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ α : Fin m, (K α)ᴴ * (Aᴴ * A) * K α) = heisenbergDual K (Aᴴ * A) := rfl
  have h2 : (∑ α : Fin m, ((K α)ᴴ * Aᴴ * K α) * A) = heisenbergDual K Aᴴ * A := by
    rw [← Matrix.sum_mul]; rfl
  have h3 : (∑ α : Fin m, Aᴴ * ((K α)ᴴ * A * K α)) = Aᴴ * heisenbergDual K A := by
    rw [← Matrix.mul_sum]; rfl
  have h4 : (∑ α : Fin m, Aᴴ * ((K α)ᴴ * K α) * A) = Aᴴ * A := by
    calc (∑ α : Fin m, Aᴴ * ((K α)ᴴ * K α) * A)
        = (∑ α : Fin m, Aᴴ * ((K α)ᴴ * K α)) * A := (Matrix.sum_mul _ _ _).symm
      _ = (Aᴴ * (∑ α : Fin m, (K α)ᴴ * K α)) * A := by rw [Matrix.mul_sum]
      _ = (Aᴴ * 1) * A := by rw [hCPTP]
      _ = Aᴴ * A := by rw [Matrix.mul_one]
  rw [h1, h2, h3, h4]

/-- Headline Theorem 3 (Non-Circular Kraus Multiplicative-Domain & Pointer-Subalgebra Selection):
    For any finite dimension `d` and arbitrary CPTP Kraus family `K : Fin m → M_d(ℂ)` (without
    assuming unitality or pre-wired copy couplings):
    (1) Exact operator commutator remainder identity:
        `∑ [A, K_α]ᴴ [A, K_α] = Φ^*(Aᴴ A) - Φ^*(Aᴴ) A - Aᴴ Φ^*(A) + Aᴴ A`;
    (2) Exact Frobenius trace identity:
        `∑ frobSqC [A, K_α] = Re Tr(Φ^*(Aᴴ A) - Φ^*(Aᴴ) A - Aᴴ Φ^*(A) + Aᴴ A)`;
    (3) General (non-unital) noiseless-observable equivalence:
        `(Φ^*(A) = A ∧ Φ^*(Aᴴ A) = Aᴴ A) ↔ (∀ α, K_α A = A K_α)`;
    (4) General (non-unital) symmetric noiseless-algebra equivalence:
        `(Φ^*(A) = A ∧ Φ^*(Aᴴ A) = Aᴴ A ∧ Φ^*(A Aᴴ) = A Aᴴ) ↔ pointerAlgebra K A`;
    (5) Unital Lindblad-Kribs reduction: if additionally `IsUnital K`, then
        `Φ^*(A) = A ↔ pointerAlgebra K A` automatically (zero variance check needed);
    (6) `pointerAlgebra K` is a unital `*-subalgebra` of `M_d(ℂ)` (contains `1`, closed under
        `+`, `•`, `*`, and `ᴴ`). -/
theorem thm_nsps_kraus_multiplicative_domain_pointer_subalgebra
    {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℂ) (hCPTP : IsCPTP K) :
    (∀ A : Matrix (Fin d) (Fin d) ℂ,
      (∑ α : Fin m, (commutator A (K α))ᴴ * commutator A (K α)) =
        heisenbergDual K (Aᴴ * A) - heisenbergDual K Aᴴ * A - Aᴴ * heisenbergDual K A + Aᴴ * A) ∧
    (∀ A : Matrix (Fin d) (Fin d) ℂ,
      (∑ α : Fin m, frobSqC (commutator A (K α))) =
        (heisenbergDual K (Aᴴ * A) - heisenbergDual K Aᴴ * A - Aᴴ * heisenbergDual K A +
          Aᴴ * A).trace.re) ∧
    (∀ A : Matrix (Fin d) (Fin d) ℂ,
      (heisenbergDual K A = A ∧ heisenbergDual K (Aᴴ * A) = Aᴴ * A) ↔
        (∀ α : Fin m, K α * A = A * K α)) ∧
    (∀ A : Matrix (Fin d) (Fin d) ℂ,
      (heisenbergDual K A = A ∧ heisenbergDual K (Aᴴ * A) = Aᴴ * A ∧
        heisenbergDual K (A * Aᴴ) = A * Aᴴ) ↔ pointerAlgebra K A) ∧
    (IsUnital K → ∀ A : Matrix (Fin d) (Fin d) ℂ,
      heisenbergDual K A = A ↔ pointerAlgebra K A) ∧
    (pointerAlgebra K 1 ∧
      (∀ A B, pointerAlgebra K A → pointerAlgebra K B → pointerAlgebra K (A + B)) ∧
      (∀ (c : ℂ) A, pointerAlgebra K A → pointerAlgebra K (c • A)) ∧
      (∀ A B, pointerAlgebra K A → pointerAlgebra K B → pointerAlgebra K (A * B)) ∧
      (∀ A, pointerAlgebra K A → pointerAlgebra K Aᴴ)) := by
  have hOp := heisenberg_commutator_remainder_identity K hCPTP
  have hFrob : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      (∑ α : Fin m, frobSqC (commutator A (K α))) =
        (heisenbergDual K (Aᴴ * A) - heisenbergDual K Aᴴ * A - Aᴴ * heisenbergDual K A +
          Aᴴ * A).trace.re := by
    intro A
    have hTr := congrArg Matrix.trace (hOp A)
    rw [trace_sum_fin] at hTr
    have hLHS :
        (∑ α : Fin m, ((commutator A (K α))ᴴ * commutator A (K α)).trace) =
        ((∑ α : Fin m, frobSqC (commutator A (K α)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun α _ => trace_conjMul_self_eq_frobSqC _
    rw [hLHS] at hTr
    have hRe := congrArg Complex.re hTr
    simpa only [Complex.ofReal_re] using hRe
  have hNoiseless : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      (heisenbergDual K A = A ∧ heisenbergDual K (Aᴴ * A) = Aᴴ * A) ↔
        (∀ α : Fin m, K α * A = A * K α) := by
    intro A
    constructor
    · rintro ⟨hFix, hVar⟩
      have hAdj : heisenbergDual K Aᴴ = Aᴴ := by
        rw [heisenbergDual_conjTranspose, hFix]
      have hSum0 : (∑ α : Fin m, frobSqC (commutator A (K α))) = 0 := by
        rw [hFrob A, hVar, hAdj, hFix]
        have hZ : Aᴴ * A - Aᴴ * A - Aᴴ * A + Aᴴ * A = 0 := by abel
        rw [hZ, Matrix.trace_zero, Complex.zero_re]
      intro α
      have hLe : frobSqC (commutator A (K α)) ≤ ∑ β : Fin m, frobSqC (commutator A (K β)) :=
        Finset.single_le_sum (f := fun β => frobSqC (commutator A (K β)))
          (fun β _ => frobSqC_nonneg _) (Finset.mem_univ α)
      have hGe : 0 ≤ frobSqC (commutator A (K α)) := frobSqC_nonneg _
      have hEq0 : frobSqC (commutator A (K α)) = 0 := by linarith
      have hComm0 : A * K α - K α * A = 0 := (frobSqC_eq_zero_iff _).mp hEq0
      exact (sub_eq_zero.mp hComm0).symm
    · intro hComm
      constructor
      · unfold heisenbergDual
        calc ∑ α : Fin m, (K α)ᴴ * A * K α
            = ∑ α : Fin m, (K α)ᴴ * (K α * A) := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Matrix.mul_assoc, ← hComm α]
          _ = (∑ α : Fin m, (K α)ᴴ * K α) * A := by
                rw [Matrix.sum_mul]
                exact Finset.sum_congr rfl fun α _ => (Matrix.mul_assoc _ _ _).symm
          _ = 1 * A := by rw [hCPTP]
          _ = A := Matrix.one_mul A
      · unfold heisenbergDual
        calc ∑ α : Fin m, (K α)ᴴ * (Aᴴ * A) * K α
            = ∑ α : Fin m, (A * K α)ᴴ * (A * K α) := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Matrix.conjTranspose_mul]
                simp only [Matrix.mul_assoc]
          _ = ∑ α : Fin m, (K α * A)ᴴ * (K α * A) := by
                refine Finset.sum_congr rfl fun α _ => by rw [← hComm α]
          _ = ∑ α : Fin m, Aᴴ * ((K α)ᴴ * K α) * A := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Matrix.conjTranspose_mul]
                simp only [Matrix.mul_assoc]
          _ = Aᴴ * (∑ α : Fin m, (K α)ᴴ * K α) * A := by
                rw [Matrix.mul_sum, Matrix.sum_mul]
          _ = Aᴴ * 1 * A := by rw [hCPTP]
          _ = Aᴴ * A := by rw [Matrix.mul_one]
  have hSymm : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      (heisenbergDual K A = A ∧ heisenbergDual K (Aᴴ * A) = Aᴴ * A ∧
        heisenbergDual K (A * Aᴴ) = A * Aᴴ) ↔ pointerAlgebra K A := by
    intro A
    constructor
    · rintro ⟨hFix, hVar1, hVar2⟩
      have h1 : ∀ α : Fin m, K α * A = A * K α := (hNoiseless A).mp ⟨hFix, hVar1⟩
      have hFixAdj : heisenbergDual K Aᴴ = Aᴴ := by rw [heisenbergDual_conjTranspose, hFix]
      have hVarAdj : heisenbergDual K ((Aᴴ)ᴴ * Aᴴ) = (Aᴴ)ᴴ * Aᴴ := by
        simpa only [Matrix.conjTranspose_conjTranspose] using hVar2
      have h2 : ∀ α : Fin m, K α * Aᴴ = Aᴴ * K α := (hNoiseless Aᴴ).mp ⟨hFixAdj, hVarAdj⟩
      intro α
      refine ⟨h1 α, ?_⟩
      have hC := congrArg Matrix.conjTranspose (h2 α)
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hC
      exact hC.symm
    · intro hPA
      have h1 : heisenbergDual K A = A ∧ heisenbergDual K (Aᴴ * A) = Aᴴ * A :=
        (hNoiseless A).mpr (fun α => (hPA α).1)
      have hCommAdj : ∀ α : Fin m, K α * Aᴴ = Aᴴ * K α := by
        intro α
        have hC := congrArg Matrix.conjTranspose (hPA α).2
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hC
        exact hC.symm
      have h2 := ((hNoiseless Aᴴ).mpr hCommAdj).2
      simp only [Matrix.conjTranspose_conjTranspose] at h2
      exact ⟨h1.1, h1.2, h2⟩
  refine ⟨hOp, hFrob, hNoiseless, hSymm, ?_, ?_⟩
  · intro hUnital A
    constructor
    · intro hFix
      have hTrDual : (heisenbergDual K (Aᴴ * A)).trace = (Aᴴ * A).trace := by
        unfold heisenbergDual
        rw [trace_sum_fin]
        calc ∑ α : Fin m, ((K α)ᴴ * (Aᴴ * A) * K α).trace
            = ∑ α : Fin m, (Aᴴ * A * (K α * (K α)ᴴ)).trace := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          _ = (∑ α : Fin m, Aᴴ * A * (K α * (K α)ᴴ)).trace := (trace_sum_fin _).symm
          _ = (Aᴴ * A * (∑ α : Fin m, K α * (K α)ᴴ)).trace := by rw [Matrix.mul_sum]
          _ = (Aᴴ * A * 1).trace := by rw [hUnital]
          _ = (Aᴴ * A).trace := by rw [Matrix.mul_one]
      have hFixAdj : heisenbergDual K Aᴴ = Aᴴ := by rw [heisenbergDual_conjTranspose, hFix]
      have hCommOfFix : ∀ B : Matrix (Fin d) (Fin d) ℂ,
          heisenbergDual K B = B → ∀ α : Fin m, K α * B = B * K α := by
        intro B hBFix
        have hBAdj : heisenbergDual K Bᴴ = Bᴴ := by rw [heisenbergDual_conjTranspose, hBFix]
        have hBTr : (heisenbergDual K (Bᴴ * B)).trace = (Bᴴ * B).trace := by
          unfold heisenbergDual
          rw [trace_sum_fin]
          calc ∑ α : Fin m, ((K α)ᴴ * (Bᴴ * B) * K α).trace
              = ∑ α : Fin m, (Bᴴ * B * (K α * (K α)ᴴ)).trace := by
                  refine Finset.sum_congr rfl fun α _ => ?_
                  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
            _ = (Bᴴ * B * (∑ α : Fin m, K α * (K α)ᴴ)).trace := by
                  rw [← trace_sum_fin, Matrix.mul_sum]
            _ = (Bᴴ * B).trace := by rw [hUnital, Matrix.mul_one]
        have hSum0 : (∑ α : Fin m, frobSqC (commutator B (K α))) = 0 := by
          rw [hFrob B, hBAdj, hBFix]
          have hT : (heisenbergDual K (Bᴴ * B) - Bᴴ * B - Bᴴ * B + Bᴴ * B).trace = 0 := by
            rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hBTr]
            ring
          rw [hT, Complex.zero_re]
        intro α
        have hLe : frobSqC (commutator B (K α)) ≤ ∑ β : Fin m, frobSqC (commutator B (K β)) :=
          Finset.single_le_sum (f := fun β => frobSqC (commutator B (K β)))
            (fun β _ => frobSqC_nonneg _) (Finset.mem_univ α)
        have hGe : 0 ≤ frobSqC (commutator B (K α)) := frobSqC_nonneg _
        have hEq0 : frobSqC (commutator B (K α)) = 0 := by linarith
        exact (sub_eq_zero.mp ((frobSqC_eq_zero_iff _).mp hEq0)).symm
      have h1 := hCommOfFix A hFix
      have h2 := hCommOfFix Aᴴ hFixAdj
      intro α
      refine ⟨h1 α, ?_⟩
      have hC := congrArg Matrix.conjTranspose (h2 α)
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hC
      exact hC.symm
    · intro hPA
      exact ((hSymm A).mpr hPA).1
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro α; exact ⟨by rw [Matrix.mul_one, Matrix.one_mul], by rw [Matrix.mul_one, Matrix.one_mul]⟩
    · intro A B hA hB α
      refine ⟨?_, ?_⟩
      · rw [Matrix.mul_add, Matrix.add_mul, (hA α).1, (hB α).1]
      · rw [Matrix.mul_add, Matrix.add_mul, (hA α).2, (hB α).2]
    · intro c A hA α
      refine ⟨?_, ?_⟩
      · rw [Matrix.mul_smul, Matrix.smul_mul, (hA α).1]
      · rw [Matrix.mul_smul, Matrix.smul_mul, (hA α).2]
    · intro A B hA hB α
      refine ⟨?_, ?_⟩
      · calc K α * (A * B) = (K α * A) * B := (Matrix.mul_assoc _ _ _).symm
          _ = (A * K α) * B := by rw [(hA α).1]
          _ = A * (K α * B) := Matrix.mul_assoc _ _ _
          _ = A * (B * K α) := by rw [(hB α).1]
          _ = (A * B) * K α := (Matrix.mul_assoc _ _ _).symm
      · calc (K α)ᴴ * (A * B) = ((K α)ᴴ * A) * B := (Matrix.mul_assoc _ _ _).symm
          _ = (A * (K α)ᴴ) * B := by rw [(hA α).2]
          _ = A * ((K α)ᴴ * B) := Matrix.mul_assoc _ _ _
          _ = A * (B * (K α)ᴴ) := by rw [(hB α).2]
          _ = (A * B) * (K α)ᴴ := (Matrix.mul_assoc _ _ _).symm
    · intro A hA α
      refine ⟨?_, ?_⟩
      · have hC := congrArg Matrix.conjTranspose (hA α).2
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hC
        exact hC.symm
      · have hC := congrArg Matrix.conjTranspose (hA α).1
        simp only [Matrix.conjTranspose_mul] at hC
        exact hC.symm

/-! ## Section 4: Three-Regime Unitary Collision Trichotomy (Concrete Unmodified Witnesses) -/

/-- Exact Kraus extraction `K_α = ⟨α| U |e₀⟩` from a joint system-environment unitary matrix `U`. -/
def krausFromUnitary {dS dE : ℕ}
    (U : Matrix (Fin dS × Fin dE) (Fin dS × Fin dE) ℂ) (e0 : Fin dE)
    (α : Fin dE) : Matrix (Fin dS) (Fin dS) ℂ :=
  fun i j => U (i, α) (j, e0)

/-- Any joint unitary `U` (`Uᴴ * U = 1`) induces an exact CPTP Kraus family `krausFromUnitary U e0`. -/
-- [helper]
theorem krausFromUnitary_isCPTP {dS dE : ℕ}
    (U : Matrix (Fin dS × Fin dE) (Fin dS × Fin dE) ℂ)
    (hU : Uᴴ * U = 1) (e0 : Fin dE) :
    IsCPTP (krausFromUnitary U e0) := by
  unfold IsCPTP
  ext i j
  rw [Matrix.sum_apply]
  have hEq :
      (∑ α : Fin dE, ((krausFromUnitary U e0 α)ᴴ * krausFromUnitary U e0 α) i j) =
      (Uᴴ * U) (i, e0) (j, e0) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, krausFromUnitary]
  rw [hEq, hU, Matrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Pauli `X` matrix on `Fin 2`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i ≠ j then 1 else 0

/-- Pauli `Z` matrix on `Fin 2`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

/-- Rational angle constants `cos θ = 3/5`, `sin θ = 4/5` (`cos²θ + sin²θ = 1`). -/
noncomputable def cosRat : ℂ := (3 / 5 : ℂ)
noncomputable def sinRat : ℂ := (4 / 5 : ℂ)

/-- Witness A: unmodified anisotropic Ising collision `U_A = (3/5) I⊗I - i (4/5) Z⊗X`. -/
noncomputable def unitaryAnisotropicZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  cosRat • tensorOp (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (sinRat * Complex.I) • tensorOp pauliZ pauliX

/-- Witness B: unmodified collective two-qubit coupling `U_B = exp(-i θ ((Z₁ + Z₂)/2) ⊗ X_E)`
    with `cos θ = 3/5, sin θ = 4/5`, acting on `Fin 4 × Fin 2`. -/
noncomputable def unitaryCollectiveDFS : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  fun x y =>
    if x.1 = y.1 then
      if x.1 = 0 then (cosRat • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (sinRat * Complex.I) • pauliX) x.2 y.2
      else if x.1 = 3 then (cosRat • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (sinRat * Complex.I) • pauliX) x.2 y.2
      else (1 : Matrix (Fin 2) (Fin 2) ℂ) x.2 y.2
    else 0

/-- Logical Pauli `X_L = |01⟩⟨10| + |10⟩⟨01|` on the zero-magnetization DFS `{1, 2} ⊂ Fin 4`. -/
def logicalXDFS : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- Logical Pauli `Z_L = |01⟩⟨01| - |10⟩⟨10|` on the zero-magnetization DFS `{1, 2} ⊂ Fin 4`. -/
def logicalZDFS : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then -1 else 0

/-- Two-qubit SWAP operator on `Fin 2 × Fin 2`. -/
def swapMat2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

/-- Witness C: unmodified `SU(2)`-isotropic partial-SWAP Heisenberg collision
    `U_C = (3/5) I - i (4/5) SWAP` on `Fin 2 × Fin 2`. -/
noncomputable def unitaryPartialSwap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  cosRat • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - (sinRat * Complex.I) • swapMat2

private theorem pauliX_herm : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

private theorem pauliZ_herm : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

private theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply]

private theorem swapMat2_herm : swapMat2ᴴ = swapMat2 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [swapMat2, Matrix.conjTranspose_apply]

private theorem swapMat2_sq : swapMat2 * swapMat2 = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [swapMat2, Fin.sum_univ_two]

private theorem rat_unit_sum :
    cosRat * cosRat + sinRat * sinRat = 1 := by
  unfold cosRat sinRat; norm_num

private theorem invol_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℂ) (hH : Hᴴ = H) (hSq : H * H = 1) (sgn : ℂ) (hSgn : sgn = 1 ∨ sgn = -1) :
    let U := cosRat • (1 : Matrix α α ℂ) - (sgn * sinRat * Complex.I) • H
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro U
  have hStarSgn : star sgn = sgn := by
    rcases hSgn with rfl | rfl <;> simp
  have hSgnSq : sgn * sgn = 1 := by
    rcases hSgn with rfl | rfl <;> norm_num
  have hUAdj : Uᴴ = cosRat • (1 : Matrix α α ℂ) + (sgn * sinRat * Complex.I) • H := by
    unfold U
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH]
    have hC1 : star cosRat = cosRat := by unfold cosRat; simp
    have hC2 : star (sgn * sinRat * Complex.I) = -(sgn * sinRat * Complex.I) := by
      have hS : star sinRat = sinRat := by unfold sinRat; simp
      rw [star_mul', star_mul', hStarSgn, hS, Complex.star_def, Complex.conj_I]
      ring
    rw [hC1, hC2, neg_smul, sub_neg_eq_add]
  have hProd : (cosRat • (1 : Matrix α α ℂ) + (sgn * sinRat * Complex.I) • H) *
      (cosRat • (1 : Matrix α α ℂ) - (sgn * sinRat * Complex.I) • H) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    simp only [Matrix.one_mul, Matrix.mul_one, hSq]
    have hCoeff : -(sgn * sinRat * Complex.I * (sgn * sinRat * Complex.I)) = sinRat * sinRat := by
      calc -(sgn * sinRat * Complex.I * (sgn * sinRat * Complex.I))
          = -(sgn * sgn * (sinRat * sinRat) * (Complex.I * Complex.I)) := by ring
        _ = -(1 * (sinRat * sinRat) * (-1)) := by rw [hSgnSq, Complex.I_mul_I]
        _ = sinRat * sinRat := by ring
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hC : cosRat * cosRat - sgn * sinRat * Complex.I * (sgn * sinRat * Complex.I) = 1 := by
      have := rat_unit_sum
      linear_combination this + hCoeff
    calc cosRat * cosRat * (1 : Matrix α α ℂ) i j -
            cosRat * (sgn * sinRat * Complex.I) * H i j +
          (sgn * sinRat * Complex.I * cosRat * H i j -
            sgn * sinRat * Complex.I * (sgn * sinRat * Complex.I) * (1 : Matrix α α ℂ) i j)
        = (cosRat * cosRat - sgn * sinRat * Complex.I * (sgn * sinRat * Complex.I)) *
            (1 : Matrix α α ℂ) i j := by ring
      _ = 1 * (1 : Matrix α α ℂ) i j := by rw [hC]
      _ = (1 : Matrix α α ℂ) i j := one_mul _
  have hProd2 : (cosRat • (1 : Matrix α α ℂ) - (sgn * sinRat * Complex.I) • H) *
      (cosRat • (1 : Matrix α α ℂ) + (sgn * sinRat * Complex.I) • H) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    simp only [Matrix.one_mul, Matrix.mul_one, hSq]
    have hCoeff : -(sgn * sinRat * Complex.I * (sgn * sinRat * Complex.I)) = sinRat * sinRat := by
      calc -(sgn * sinRat * Complex.I * (sgn * sinRat * Complex.I))
          = -(sgn * sgn * (sinRat * sinRat) * (Complex.I * Complex.I)) := by ring
        _ = -(1 * (sinRat * sinRat) * (-1)) := by rw [hSgnSq, Complex.I_mul_I]
        _ = sinRat * sinRat := by ring
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hC : cosRat * cosRat - sgn * sinRat * Complex.I * (sgn * sinRat * Complex.I) = 1 := by
      have := rat_unit_sum
      linear_combination this + hCoeff
    calc cosRat * cosRat * (1 : Matrix α α ℂ) i j +
            cosRat * (sgn * sinRat * Complex.I) * H i j -
          (sgn * sinRat * Complex.I * cosRat * H i j +
            sgn * sinRat * Complex.I * (sgn * sinRat * Complex.I) * (1 : Matrix α α ℂ) i j)
        = (cosRat * cosRat - sgn * sinRat * Complex.I * (sgn * sinRat * Complex.I)) *
            (1 : Matrix α α ℂ) i j := by ring
      _ = 1 * (1 : Matrix α α ℂ) i j := by rw [hC]
      _ = (1 : Matrix α α ℂ) i j := one_mul _
  exact ⟨by rw [hUAdj]; exact hProd, by rw [hUAdj]; exact hProd2⟩

/-- Headline Theorem 4 (Three-Regime Algebraic Trichotomy for Unmodified Local Unitary Collisions):
    Three explicit, unmodified local unitary collisions `U_A, U_B, U_C` (`Uᴴ U = 1, U Uᴴ = 1`)
    with honest Kraus extraction `K_α = ⟨α| U |0⟩` realize all three structural pointer regimes:
    (A) Anisotropic `Z ⊗ X` collision `unitaryAnisotropicZ`: CPTP, selects a unique nontrivial
        strictly commutative diagonal pointer algebra (`pauliZ ∈ pointerAlgebra`, `pauliZ ≠ c • 1`,
        `∀ A B ∈ pointerAlgebra, A * B = B * A`), with exact single-collision environment state
        overlap `cAbs ⟨φ^{(0)}|φ^{(1)}⟩ = 7 / 25 < 1`;
    (B) Collective symmetric `((Z₁ + Z₂)/2) ⊗ X_E` collision `unitaryCollectiveDFS`: CPTP,
        preserves a strictly non-Abelian `M_2(ℂ)` decoherence-free subsystem (`logicalXDFS` and
        `logicalZDFS` both lie in `pointerAlgebra` with `logicalXDFS * logicalZDFS ≠ logicalZDFS * logicalXDFS`);
    (C) Isotropic partial-SWAP Heisenberg collision `unitaryPartialSwap`: CPTP, strictly non-unital
        (`¬ IsUnital K_C`), and has trivial commutant `ℂ I` (`∀ A ∈ pointerAlgebra, ∃ c, A = c • 1`). -/
theorem thm_nsps_three_regime_unitary_collision_trichotomy :
    let K_A := krausFromUnitary unitaryAnisotropicZ 0
    let K_B := krausFromUnitary unitaryCollectiveDFS 0
    let K_C := krausFromUnitary unitaryPartialSwap 0
    let φ0 : Fin 2 → ℂ := fun α => unitaryAnisotropicZ (0, α) (0, 0)
    let φ1 : Fin 2 → ℂ := fun α => unitaryAnisotropicZ (1, α) (1, 0)
    (unitaryAnisotropicZᴴ * unitaryAnisotropicZ = 1 ∧
      unitaryAnisotropicZ * unitaryAnisotropicZᴴ = 1 ∧
      IsCPTP K_A ∧
      pointerAlgebra K_A pauliZ ∧
      (∀ c : ℂ, pauliZ ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ A B, pointerAlgebra K_A A → pointerAlgebra K_A B → A * B = B * A) ∧
      cAbs (cInner φ0 φ1) = (7 / 25 : ℝ)) ∧
    (unitaryCollectiveDFSᴴ * unitaryCollectiveDFS = 1 ∧
      unitaryCollectiveDFS * unitaryCollectiveDFSᴴ = 1 ∧
      IsCPTP K_B ∧
      pointerAlgebra K_B logicalXDFS ∧
      pointerAlgebra K_B logicalZDFS ∧
      logicalXDFS * logicalZDFS ≠ logicalZDFS * logicalXDFS) ∧
    (unitaryPartialSwapᴴ * unitaryPartialSwap = 1 ∧
      unitaryPartialSwap * unitaryPartialSwapᴴ = 1 ∧
      IsCPTP K_C ∧
      ¬ IsUnital K_C ∧
      (∀ A, pointerAlgebra K_C A → ∃ c : ℂ, A = c • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  intro K_A K_B K_C φ0 φ1
  -- Witness A unitarity
  have hUA : unitaryAnisotropicZᴴ * unitaryAnisotropicZ = 1 ∧
      unitaryAnisotropicZ * unitaryAnisotropicZᴴ = 1 := by
    have hH : (tensorOp pauliZ pauliX)ᴴ = tensorOp pauliZ pauliX := by
      rw [tensorOp_conjTranspose, pauliZ_herm, pauliX_herm]
    have hSq : tensorOp pauliZ pauliX * tensorOp pauliZ pauliX = 1 := by
      rw [tensorOp_mul, pauliZ_sq, pauliX_sq, tensorOp_one]
    have hEq : unitaryAnisotropicZ =
        cosRat • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          (1 * sinRat * Complex.I) • tensorOp pauliZ pauliX := by
      unfold unitaryAnisotropicZ
      rw [tensorOp_one, one_mul]
    rw [hEq]
    exact invol_unitary (tensorOp pauliZ pauliX) hH hSq 1 (Or.inl rfl)
  -- Witness B unitarity (block-diagonal in Fin 4)
  have hBlockPlus := invol_unitary pauliX pauliX_herm pauliX_sq 1 (Or.inl rfl)
  have hBlockMinus := invol_unitary pauliX pauliX_herm pauliX_sq (-1) (Or.inr rfl)
  have hUB : unitaryCollectiveDFSᴴ * unitaryCollectiveDFS = 1 ∧
      unitaryCollectiveDFS * unitaryCollectiveDFSᴴ = 1 := by
    let V : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
      if s = 0 then cosRat • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (sinRat * Complex.I) • pauliX
      else if s = 3 then cosRat • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (sinRat * Complex.I) • pauliX
      else 1
    have hVUnit : ∀ s : Fin 4, (V s)ᴴ * V s = 1 ∧ V s * (V s)ᴴ = 1 := by
      intro s
      fin_cases s
      · change (V 0)ᴴ * V 0 = 1 ∧ V 0 * (V 0)ᴴ = 1
        have hV0 : V 0 = cosRat • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (1 * sinRat * Complex.I) • pauliX := by
          simp only [V, ↓reduceIte, one_mul]
        rw [hV0]
        exact hBlockPlus
      · simp [V]
      · simp [V]
      · change (V 3)ᴴ * V 3 = 1 ∧ V 3 * (V 3)ᴴ = 1
        have hV3 : V 3 = cosRat • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            ((-1 : ℂ) * sinRat * Complex.I) • pauliX := by
          ext i j
          simp only [V, Fin.isValue]
          norm_num
        rw [hV3]
        exact hBlockMinus
    have hUBDef : ∀ (x y : Fin 4 × Fin 2),
        unitaryCollectiveDFS x y = if x.1 = y.1 then V x.1 x.2 y.2 else 0 := by
      intro x y
      unfold unitaryCollectiveDFS
      by_cases h1 : x.1 = y.1
      · simp only [h1, ↓reduceIte, V]
        by_cases h0 : y.1 = 0
        · simp [h0]
        · by_cases h3 : y.1 = 3
          · simp [h3]
          · simp [h0, h3]
      · simp [h1]
    constructor
    · ext ⟨s1, e1⟩ ⟨s2, e2⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.conjTranspose_apply, hUBDef]
      by_cases hs : s1 = s2
      · subst hs
        rw [Finset.sum_eq_single s1]
        · have hSum : (∑ b : Fin 2, star (V s1 b e1) * V s1 b e2) = ((V s1)ᴴ * V s1) e1 e2 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun b _ => rfl
          simp only [↓reduceIte, hSum, (hVUnit s1).1, Matrix.one_apply, Prod.mk.injEq, true_and]
        · intro s _ hss1
          simp [hss1]
        · intro h; exact absurd (Finset.mem_univ s1) h
      · have hZ : (∑ s : Fin 4, ∑ b : Fin 2,
            star (if s = s1 then V s b e1 else 0) * (if s = s2 then V s b e2 else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro s _
          apply Finset.sum_eq_zero
          intro b _
          by_cases h1 : s = s1
          · subst h1; simp [hs]
          · simp [h1]
        rw [hZ, Matrix.one_apply]
        simp [hs]
    · ext ⟨s1, e1⟩ ⟨s2, e2⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.conjTranspose_apply, hUBDef]
      by_cases hs : s1 = s2
      · subst hs
        rw [Finset.sum_eq_single s1]
        · have hSum : (∑ b : Fin 2, V s1 e1 b * star (V s1 e2 b)) = (V s1 * (V s1)ᴴ) e1 e2 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun b _ => rfl
          simp only [↓reduceIte, hSum, (hVUnit s1).2, Matrix.one_apply, Prod.mk.injEq, true_and]
        · intro s _ hss1
          simp [Ne.symm hss1]
        · intro h; exact absurd (Finset.mem_univ s1) h
      · have hZ : (∑ s : Fin 4, ∑ b : Fin 2,
            (if s1 = s then V s1 e1 b else 0) * star (if s2 = s then V s2 e2 b else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro s _
          apply Finset.sum_eq_zero
          intro b _
          by_cases h1 : s1 = s
          · subst h1; simp [Ne.symm hs]
          · simp [h1]
        rw [hZ, Matrix.one_apply]
        simp [hs]
  -- Witness C unitarity
  have hUC : unitaryPartialSwapᴴ * unitaryPartialSwap = 1 ∧
      unitaryPartialSwap * unitaryPartialSwapᴴ = 1 := by
    have hEq : unitaryPartialSwap =
        cosRat • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          (1 * sinRat * Complex.I) • swapMat2 := by
      unfold unitaryPartialSwap; rw [one_mul]
    rw [hEq]
    exact invol_unitary swapMat2 swapMat2_herm swapMat2_sq 1 (Or.inl rfl)
  -- Explicit Kraus formulas for A
  have hKA0 : K_A 0 = cosRat • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K_A, krausFromUnitary, unitaryAnisotropicZ, tensorOp, pauliZ, pauliX]
  have hKA1 : K_A 1 = -(sinRat * Complex.I) • pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K_A, krausFromUnitary, unitaryAnisotropicZ, tensorOp, pauliZ, pauliX]
  refine ⟨⟨hUA.1, hUA.2, krausFromUnitary_isCPTP unitaryAnisotropicZ hUA.1 0, ?_, ?_, ?_, ?_⟩,
    ⟨hUB.1, hUB.2, krausFromUnitary_isCPTP unitaryCollectiveDFS hUB.1 0, ?_, ?_, ?_⟩,
    ⟨hUC.1, hUC.2, krausFromUnitary_isCPTP unitaryPartialSwap hUC.1 0, ?_, ?_⟩⟩
  -- A: pauliZ ∈ pointerAlgebra K_A
  · intro α
    fin_cases α
    · dsimp only
      change K_A 0 * pauliZ = pauliZ * K_A 0 ∧ (K_A 0)ᴴ * pauliZ = pauliZ * (K_A 0)ᴴ
      rw [hKA0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      exact ⟨by simp, by simp⟩
    · dsimp only
      change K_A 1 * pauliZ = pauliZ * K_A 1 ∧ (K_A 1)ᴴ * pauliZ = pauliZ * (K_A 1)ᴴ
      rw [hKA1, Matrix.conjTranspose_smul, pauliZ_herm]
      exact ⟨by simp, by simp⟩
  -- A: pauliZ ≠ c • 1
  · intro c hEq
    have h00 := congrFun (congrFun hEq 0) 0
    have h11 := congrFun (congrFun hEq 1) 1
    simp [pauliZ] at h00 h11
    have hBad : (1 : ℂ) = -1 := h00.trans h11.symm
    norm_num at hBad
  -- A: pointerAlgebra K_A is strictly commutative (all elements diagonal)
  · intro A B hA hB
    have hDiag : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, pointerAlgebra K_A X →
        X 0 1 = 0 ∧ X 1 0 = 0 := by
      intro X hX
      have h1 := (hX 1).1
      rw [hKA1] at h1
      have h01 := congrFun (congrFun h1 0) 1
      have h10 := congrFun (congrFun h1 1) 0
      simp [pauliZ, Matrix.mul_apply, sinRat] at h01 h10
      have hCoeffNe : -(4 / 5 : ℂ) * Complex.I ≠ 0 := by
        intro hZ
        have hIm := congrArg Complex.im hZ
        norm_num at hIm
      constructor
      · have hEq : (-(4 / 5 : ℂ) * Complex.I) * (2 * X 0 1) = 0 := by linear_combination h01
        rcases mul_eq_zero.mp hEq with hC | hX01
        · exact absurd hC hCoeffNe
        · exact (mul_eq_zero.mp hX01).resolve_left (by norm_num)
      · have hEq : (-(4 / 5 : ℂ) * Complex.I) * (2 * X 1 0) = 0 := by linear_combination -h10
        rcases mul_eq_zero.mp hEq with hC | hX10
        · exact absurd hC hCoeffNe
        · exact (mul_eq_zero.mp hX10).resolve_left (by norm_num)
    have hAD := hDiag A hA
    have hBD := hDiag B hB
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hAD.1, hAD.2, hBD.1, hBD.2, mul_comm]
  -- A: exact single-collision overlap |⟨φ0|φ1⟩| = 7/25
  · have hIP : cInner φ0 φ1 = (-7 / 25 : ℂ) := by
      unfold cInner φ0 φ1
      rw [Fin.sum_univ_two]
      simp [unitaryAnisotropicZ, tensorOp, pauliZ, pauliX, cosRat, sinRat]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (16 / 25 : ℂ) * hI
    rw [hIP]
    unfold cAbs
    have hN : Complex.normSq (-7 / 25 : ℂ) = (7 / 25 : ℝ) ^ 2 := by
      have hCast : (-7 / 25 : ℂ) = ((-7 / 25 : ℝ) : ℂ) := by norm_num
      rw [hCast, Complex.normSq_ofReal]
      norm_num
    rw [hN, Real.sqrt_sq (by norm_num)]
  -- B: logicalXDFS ∈ pointerAlgebra K_B
  · intro α
    fin_cases α
    · refine ⟨?_, ?_⟩
      · ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [K_B, krausFromUnitary, unitaryCollectiveDFS, logicalXDFS, pauliX]
      · ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [K_B, krausFromUnitary, unitaryCollectiveDFS, logicalXDFS, pauliX,
            Matrix.conjTranspose_apply]
    · refine ⟨?_, ?_⟩
      · ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [K_B, krausFromUnitary, unitaryCollectiveDFS, logicalXDFS, pauliX]
      · ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [K_B, krausFromUnitary, unitaryCollectiveDFS, logicalXDFS, pauliX,
            Matrix.conjTranspose_apply]
  -- B: logicalZDFS ∈ pointerAlgebra K_B
  · intro α
    fin_cases α
    · refine ⟨?_, ?_⟩
      · ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [K_B, krausFromUnitary, unitaryCollectiveDFS, logicalZDFS, pauliX]
      · ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [K_B, krausFromUnitary, unitaryCollectiveDFS, logicalZDFS, pauliX,
            Matrix.conjTranspose_apply]
    · refine ⟨?_, ?_⟩
      · ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [K_B, krausFromUnitary, unitaryCollectiveDFS, logicalZDFS, pauliX]
      · ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [K_B, krausFromUnitary, unitaryCollectiveDFS, logicalZDFS, pauliX,
            Matrix.conjTranspose_apply]
  -- B: logicalXDFS * logicalZDFS ≠ logicalZDFS * logicalXDFS
  · intro hEq
    have h12 := congrFun (congrFun hEq 1) 2
    simp [logicalXDFS, logicalZDFS, Matrix.mul_apply] at h12
    norm_num at h12
  -- C: ¬ IsUnital K_C (entry (0, 0) of ∑ K_α K_αᴴ equals 41/25 ≠ 1)
  · intro hUn
    have h00 := congrFun (congrFun hUn 0) 0
    rw [Matrix.sum_apply, Fin.sum_univ_two] at h00
    simp only [K_C, krausFromUnitary, unitaryPartialSwap, swapMat2, cosRat, sinRat,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h00
    have hRe := congrArg Complex.re h00
    norm_num at hRe
  -- C: pointerAlgebra K_C = ℂ • 1
  · intro A hA
    have hK1 := (hA 1).1
    have hK1Adj := (hA 1).2
    have h10 := congrFun (congrFun hK1 0) 0
    have h01 := congrFun (congrFun hK1 0) 1
    have hAdj00 := congrFun (congrFun hK1Adj 0) 0
    simp [K_C, krausFromUnitary, unitaryPartialSwap, swapMat2, sinRat,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h10 h01 hAdj00
    have hCoeffNePos : (4 / 5 : ℂ) * Complex.I ≠ 0 := by
      intro hZ
      have hIm := congrArg Complex.im hZ
      norm_num at hIm
    have hADiag : A 1 1 = A 0 0 := by
      have hEq : ((4 / 5 : ℂ) * Complex.I) * (A 1 1 - A 0 0) = 0 := by linear_combination h01
      exact sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left hCoeffNePos)
    refine ⟨A 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, hAdj00, hADiag]

/-! ## Section 5: Non-Amenable Growth (`18^D`) vs Amenable `ℤ^d` Dominance -/

/-- Upper bound on the `ℓ_∞` ball volume of radius `D` in the amenable Euclidean lattice `ℤ^d`. -/
def amenableVolume (d D : ℕ) : ℕ :=
  (2 * D + 1) ^ d

private theorem two_mul_succ_le_six_pow (k : ℕ) (hk : 1 ≤ k) : 2 * (k + 1) ≤ 6 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ r =>
      have hPrev : 2 * (r + 1 + 1) ≤ 6 ^ (r + 1) := ih (by omega)
      rw [Nat.pow_succ]
      omega

private theorem lt_three_pow_self (d : ℕ) : d < 3 ^ d := by
  have h1 : d < 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by omega) d
  omega

/-- Headline Theorem 5 (Non-Amenable Exponential Bath Growth vs Amenable `ℤ^d` Domination):
    (1) Tight low-dimensional separation: `(2 D + 1)^d < 18^D` for all `D ≥ 1` in `d = 1, 2`,
        for all `D ≥ 2` in `d = 3`, and for all `D ≥ 3` in `d = 4`;
    (2) Universal arbitrary-dimension super-polynomial domination: for EVERY spatial dimension
        `d : ℕ` and every depth `D ≥ d (d + 2) + 1`, `amenableVolume d D < 18^D`;
    (3) Strict decoherence/SBS dominance: for every `0 < ε < 1`, every `d : ℕ`, and every
        `D ≥ d (d + 2) + 1`, `ε^(18^D) < ε^(amenableVolume d D)`;
    (4) Simultaneous macro-observer scalability: whenever `2 K m ≤ 18^D`, splitting the `18^D`
        shell into `M_unobs = 18^D - K m` unobserved spins and `K` macro-fragments of `m` spins
        gives `ε^{M_unobs} + K ε^m ≤ (1 + K) ε^m` for all `0 ≤ ε ≤ 1`. -/
theorem thm_nsps_nonamenable_growth_vs_amenable_dominance :
    (∀ D : ℕ, 1 ≤ D → amenableVolume 1 D < 18 ^ D) ∧
    (∀ D : ℕ, 1 ≤ D → amenableVolume 2 D < 18 ^ D) ∧
    (∀ D : ℕ, 2 ≤ D → amenableVolume 3 D < 18 ^ D) ∧
    (∀ D : ℕ, 3 ≤ D → amenableVolume 4 D < 18 ^ D) ∧
    (∀ d D : ℕ, d * (d + 2) + 1 ≤ D → amenableVolume d D < 18 ^ D) ∧
    (∀ (ε : ℝ) (d D : ℕ), 0 < ε → ε < 1 → d * (d + 2) + 1 ≤ D →
      ε ^ (18 ^ D) < ε ^ (amenableVolume d D)) ∧
    (∀ (ε : ℝ) (D K m : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ K → 2 * K * m ≤ 18 ^ D →
      ε ^ (18 ^ D - K * m) + (K : ℝ) * ε ^ m ≤ (1 + (K : ℝ)) * ε ^ m) := by
  have hD1 : ∀ D : ℕ, 1 ≤ D → amenableVolume 1 D < 18 ^ D := by
    intro D hD
    unfold amenableVolume
    rw [pow_one]
    induction D with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => norm_num
      | succ s =>
        have hPrev := ih (by omega)
        have hPow : 18 ^ (s + 2) = 18 ^ (s + 1) * 18 := Nat.pow_succ 18 (s + 1)
        omega
  have hD2 : ∀ D : ℕ, 1 ≤ D → amenableVolume 2 D < 18 ^ D := by
    intro D hD
    unfold amenableVolume
    induction D with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => norm_num
      | succ s =>
        have hPrev : (2 * (s + 1) + 1) ^ 2 < 18 ^ (s + 1) := ih (by omega)
        change (2 * (s + 2) + 1) ^ 2 < 18 ^ (s + 2)
        have hBase : 2 * (s + 2) + 1 ≤ 2 * (2 * (s + 1) + 1) := by omega
        have hStep : (2 * (s + 2) + 1) ^ 2 ≤ 4 * (2 * (s + 1) + 1) ^ 2 := by
          calc (2 * (s + 2) + 1) ^ 2
              ≤ (2 * (2 * (s + 1) + 1)) ^ 2 := Nat.pow_le_pow_left hBase 2
            _ = 4 * (2 * (s + 1) + 1) ^ 2 := by ring
        have hPow : 18 ^ (s + 2) = 18 ^ (s + 1) * 18 := Nat.pow_succ 18 (s + 1)
        omega
  have hD3 : ∀ D : ℕ, 2 ≤ D → amenableVolume 3 D < 18 ^ D := by
    intro D hD
    unfold amenableVolume
    induction D with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => omega
      | succ s =>
        cases s with
        | zero => norm_num
        | succ t =>
          have hPrev : (2 * (t + 2) + 1) ^ 3 < 18 ^ (t + 2) := ih (by omega)
          change (2 * (t + 3) + 1) ^ 3 < 18 ^ (t + 3)
          have hBase : 2 * (t + 3) + 1 ≤ 2 * (2 * (t + 2) + 1) := by omega
          have hStep : (2 * (t + 3) + 1) ^ 3 ≤ 8 * (2 * (t + 2) + 1) ^ 3 := by
            calc (2 * (t + 3) + 1) ^ 3
                ≤ (2 * (2 * (t + 2) + 1)) ^ 3 := Nat.pow_le_pow_left hBase 3
              _ = 8 * (2 * (t + 2) + 1) ^ 3 := by ring
          have hPow : 18 ^ (t + 3) = 18 ^ (t + 2) * 18 := Nat.pow_succ 18 (t + 2)
          omega
  have hD4 : ∀ D : ℕ, 3 ≤ D → amenableVolume 4 D < 18 ^ D := by
    intro D hD
    unfold amenableVolume
    induction D with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => omega
      | succ s =>
        cases s with
        | zero => omega
        | succ t =>
          cases t with
          | zero => norm_num
          | succ u =>
            have hPrev : (2 * (u + 3) + 1) ^ 4 < 18 ^ (u + 3) := ih (by omega)
            change (2 * (u + 4) + 1) ^ 4 < 18 ^ (u + 4)
            have hBase : 2 * (u + 4) + 1 ≤ 2 * (2 * (u + 3) + 1) := by omega
            have hStep : (2 * (u + 4) + 1) ^ 4 ≤ 16 * (2 * (u + 3) + 1) ^ 4 := by
              calc (2 * (u + 4) + 1) ^ 4
                  ≤ (2 * (2 * (u + 3) + 1)) ^ 4 := Nat.pow_le_pow_left hBase 4
                _ = 16 * (2 * (u + 3) + 1) ^ 4 := by ring
            have hPow : 18 ^ (u + 4) = 18 ^ (u + 3) * 18 := Nat.pow_succ 18 (u + 3)
            omega
  have hGen : ∀ d D : ℕ, d * (d + 2) + 1 ≤ D → amenableVolume d D < 18 ^ D := by
    intro d D hD
    unfold amenableVolume
    cases d with
    | zero =>
      simp only [pow_zero]
      have h1 : 1 ≤ D := by omega
      have h2 : 18 ^ 1 ≤ 18 ^ D := Nat.pow_le_pow_right (by omega) h1
      omega
    | succ d' =>
      set n := d' + 1
      have hnPos : 0 < n := Nat.succ_pos d'
      set k := D / n
      have hkGe : n + 2 ≤ k := by
        have h1 : n * (n + 2) ≤ D := by omega
        exact (Nat.le_div_iff_mul_le hnPos).mpr (by rw [mul_comm]; exact h1)
      have hMod : D < n * (k + 1) := by
        have hDiv : n * k + D % n = D := Nat.div_add_mod D n
        have hLt : D % n < n := Nat.mod_lt D hnPos
        have hMul : n * (k + 1) = n * k + n := by ring
        omega
      have hLin : 2 * D + 1 ≤ n * (2 * (k + 1)) := by nlinarith
      have h3k : n < 3 ^ k := lt_of_lt_of_le (lt_three_pow_self n)
        (Nat.pow_le_pow_right (by omega) (by omega : n ≤ k))
      have h6k : 2 * (k + 1) ≤ 6 ^ k := two_mul_succ_le_six_pow k (by omega)
      have hProd : n * (2 * (k + 1)) < 3 ^ k * 6 ^ k :=
        Nat.mul_lt_mul_of_lt_of_le' h3k h6k (by omega)
      have h18k : 3 ^ k * 6 ^ k = 18 ^ k := by
        rw [← Nat.mul_pow]
      have hBaseLt : 2 * D + 1 < 18 ^ k := by omega
      have hPowLt : (2 * D + 1) ^ n < (18 ^ k) ^ n :=
        Nat.pow_lt_pow_left hBaseLt (by omega)
      have hMulLe : k * n ≤ D := by
        rw [mul_comm]
        exact Nat.mul_div_le D n
      have hPowLe : (18 ^ k) ^ n ≤ 18 ^ D := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by omega) hMulLe
      exact lt_of_lt_of_le hPowLt hPowLe
  refine ⟨hD1, hD2, hD3, hD4, hGen, ?_, ?_⟩
  · intro ε d D hPos hLt1 hD
    exact pow_lt_pow_of_lt_one_real hPos hLt1 (hGen d D hD)
  · intro ε D K m hε0 hε1 hK hCap
    have hGe : m ≤ 18 ^ D - K * m := by
      have hKm : m ≤ K * m := Nat.le_mul_of_pos_left m (by omega)
      have hTwo : 2 * K * m = K * m + K * m := by ring
      omega
    have hPowLe : ε ^ (18 ^ D - K * m) ≤ ε ^ m := pow_antitone_exp_real hε0 hε1 hGe
    linarith

/-! ## Section 6: SBS Mixedness, Unitary Purity Conservation & Finite-Cavity Revival Boundary -/

/-- Exact discrete unitary evolution `ρ(t) = U^t ρ (U^t)ᴴ`. -/
def evolveUnitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (t : ℕ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (U ^ t) * ρ * (U ^ t)ᴴ

/-- Exact unitary power invariance `(U^t)ᴴ * U^t = 1` and `U^t * (U^t)ᴴ = 1`. -/
-- [helper]
theorem unitary_pow_unitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1) :
    ∀ t : ℕ, (U ^ t)ᴴ * (U ^ t) = 1 ∧ (U ^ t) * (U ^ t)ᴴ = 1 := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    constructor
    · rw [pow_succ, Matrix.conjTranspose_mul]
      calc Uᴴ * (U ^ k)ᴴ * (U ^ k * U)
          = Uᴴ * (((U ^ k)ᴴ * U ^ k) * U) := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (1 * U) := by rw [ih.1]
        _ = Uᴴ * U := by rw [Matrix.one_mul]
        _ = 1 := hL
    · rw [pow_succ, Matrix.conjTranspose_mul]
      calc U ^ k * U * (Uᴴ * (U ^ k)ᴴ)
          = U ^ k * ((U * Uᴴ) * (U ^ k)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = U ^ k * (1 * (U ^ k)ᴴ) := by rw [hR]
        _ = U ^ k * (U ^ k)ᴴ := by rw [Matrix.one_mul]
        _ = 1 := ih.2

/-- Exact purity deficit for any probability vector with two strictly positive entries. -/
-- [helper]
theorem sum_sq_prob_strict_lt_one {d : ℕ} (p : Fin d → ℝ)
    (hpNN : ∀ i : Fin d, 0 ≤ p i) (hpSum : ∑ i : Fin d, p i = 1)
    (i₀ i₁ : Fin d) (hNe : i₀ ≠ i₁) (hp0 : 0 < p i₀) (hp1 : 0 < p i₁) :
    (∑ i : Fin d, p i ^ 2) ≤ 1 - 2 * p i₀ * p i₁ ∧ (∑ i : Fin d, p i ^ 2) < 1 := by
  have hExpand :
      (∑ i : Fin d, p i) ^ 2 =
      (∑ i : Fin d, p i ^ 2) +
      (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else p i * p j) := by
    have hSq : (∑ i : Fin d, p i) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, p i * p j := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    rw [hSq]
    have hDiag : (∑ i : Fin d, p i ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d, if i = j then p i * p j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hDiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  have hPair : 2 * p i₀ * p i₁ ≤
      ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else p i * p j := by
    have hOuterNN : ∀ i : Fin d, 0 ≤ ∑ j : Fin d, if i = j then (0 : ℝ) else p i * p j := by
      intro i
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]; exact mul_nonneg (hpNN i) (hpNN j)
    have hPairOuter :
        (∑ j : Fin d, if i₀ = j then (0 : ℝ) else p i₀ * p j) +
        (∑ j : Fin d, if i₁ = j then (0 : ℝ) else p i₁ * p j) ≤
        ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else p i * p j := by
      have hSub : ({i₀, i₁} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      have hLe := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _ => hOuterNN i)
      rwa [Finset.sum_pair hNe] at hLe
    have hTerm01 : p i₀ * p i₁ ≤ ∑ j : Fin d, if i₀ = j then (0 : ℝ) else p i₀ * p j := by
      have hS := Finset.single_le_sum (f := fun j => if i₀ = j then (0 : ℝ) else p i₀ * p j)
        (fun j _ => by by_cases h : i₀ = j <;> simp [h, mul_nonneg (hpNN i₀) (hpNN j)])
        (Finset.mem_univ i₁)
      simpa [hNe] using hS
    have hTerm10 : p i₁ * p i₀ ≤ ∑ j : Fin d, if i₁ = j then (0 : ℝ) else p i₁ * p j := by
      have hS := Finset.single_le_sum (f := fun j => if i₁ = j then (0 : ℝ) else p i₁ * p j)
        (fun j _ => by by_cases h : i₁ = j <;> simp [h, mul_nonneg (hpNN i₁) (hpNN j)])
        (Finset.mem_univ i₀)
      simpa [Ne.symm hNe] using hS
    linarith
  rw [hpSum, one_pow] at hExpand
  have hProdPos : 0 < p i₀ * p i₁ := mul_pos hp0 hp1
  exact ⟨by linarith, by linarith⟩

/-- Headline Theorem 6 (Exact SBS Mixedness vs Single-Shot Measurement & Finite-Cavity Revival Boundary):
    (1) For any SBS state `ρ_k = sbsBipartite F.p (F.σ k)` with sub-unit fragment purities
        `((F.σ k i * F.σ k i).trace).re ≤ 1` and two active pointer branches (`i₀ ≠ i₁`,
        `0 < F.p i₀`, `0 < F.p i₁`), the bipartite purity obeys
        `Re Tr(ρ_k^2) = ∑_i p_i^2 Re Tr((σ k i)^2) ≤ ∑_i p_i^2 ≤ 1 - 2 p_{i₀} p_{i₁} < 1`;
    (2) Consequently, NO pure rank-1 state (`P * P = P ∧ P.trace = 1`) can equal `ρ_k`, proving
        that exact SBS objectivity does not collapse a nontrivial superposition into a single
        pure outcome branch without an additional actualization postulate;
    (3) Global unitary purity conservation: under any finite-dimensional closed unitary `U`,
        `Tr((evolveUnitary U t ρ)^2) = Tr(ρ^2)` for all `t : ℕ`;
    (4) Finite-order cavity exact revival: if `U^T = 1`, then `evolveUnitary U (t + T) ρ = evolveUnitary U t ρ`
        for every `t : ℕ` (in particular `evolveUnitary U T ρ = ρ`). -/
theorem thm_nsps_sbs_mixedness_and_single_shot_measurement_boundary
    {d M dimE n : ℕ} (F : SBSFragmentFamily d M dimE) (k : Fin M)
    (hFragPurity : ∀ i : Fin d, ((F.σ k i * F.σ k i).trace).re ≤ 1)
    (i₀ i₁ : Fin d) (hNe : i₀ ≠ i₁) (hp0 : 0 < F.p i₀) (hp1 : 0 < F.p i₁) :
    let ρ_k := sbsBipartite F.p (F.σ k)
    ((ρ_k * ρ_k).trace.re = ∑ i : Fin d, F.p i ^ 2 * ((F.σ k i * F.σ k i).trace).re) ∧
    ((ρ_k * ρ_k).trace.re ≤ 1 - 2 * F.p i₀ * F.p i₁) ∧
    ((ρ_k * ρ_k).trace.re < 1) ∧
    (∀ P : Matrix (Fin d × Fin dimE) (Fin d × Fin dimE) ℂ,
      P * P = P → P.trace = 1 → ρ_k ≠ P) ∧
    (∀ (U : Matrix (Fin n) (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ) (t : ℕ),
      Uᴴ * U = 1 → U * Uᴴ = 1 →
      ((evolveUnitary U t ρ) * (evolveUnitary U t ρ)).trace = (ρ * ρ).trace) ∧
    (∀ (U : Matrix (Fin n) (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ) (T t : ℕ),
      U ^ T = 1 → evolveUnitary U (t + T) ρ = evolveUnitary U t ρ) := by
  intro ρ_k
  have hSqTrace :
      (ρ_k * ρ_k).trace = ∑ i : Fin d, ((F.p i ^ 2 : ℝ) : ℂ) * (F.σ k i * F.σ k i).trace := by
    unfold ρ_k sbsBipartite
    rw [Matrix.sum_mul, trace_sum_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, trace_sum_fin]
    have hCross : ∀ j : Fin d,
        (((F.p i : ℂ) • tensorOp (projBasis i) (F.σ k i)) *
          ((F.p j : ℂ) • tensorOp (projBasis j) (F.σ k j))).trace =
        if j = i then ((F.p i ^ 2 : ℝ) : ℂ) * (F.σ k i * F.σ k i).trace else 0 := by
      intro j
      rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul_gen, trace_smul_gen, tensorOp_mul,
        trace_tensorOp, projBasis_mul]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, trace_projBasis, one_mul, sq, Complex.ofReal_mul, mul_assoc]
      · have hij : i ≠ j := Ne.symm hji
        simp only [hij, hji, ↓reduceIte, Matrix.trace_zero, zero_mul, mul_zero]
    calc ∑ j : Fin d,
            (((F.p i : ℂ) • tensorOp (projBasis i) (F.σ k i)) *
              ((F.p j : ℂ) • tensorOp (projBasis j) (F.σ k j))).trace
        = ∑ j : Fin d, if j = i then ((F.p i ^ 2 : ℝ) : ℂ) * (F.σ k i * F.σ k i).trace else 0 :=
          Finset.sum_congr rfl fun j _ => hCross j
      _ = ((F.p i ^ 2 : ℝ) : ℂ) * (F.σ k i * F.σ k i).trace := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hPurityEq : (ρ_k * ρ_k).trace.re =
      ∑ i : Fin d, F.p i ^ 2 * ((F.σ k i * F.σ k i).trace).re := by
    rw [hSqTrace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hPurityLeSum : (ρ_k * ρ_k).trace.re ≤ ∑ i : Fin d, F.p i ^ 2 := by
    rw [hPurityEq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hSqNN : 0 ≤ F.p i ^ 2 := sq_nonneg (F.p i)
    calc F.p i ^ 2 * ((F.σ k i * F.σ k i).trace).re
        ≤ F.p i ^ 2 * 1 := mul_le_mul_of_nonneg_left (hFragPurity i) hSqNN
      _ = F.p i ^ 2 := mul_one _
  have hDef := sum_sq_prob_strict_lt_one F.p F.hpNonneg F.hpSum i₀ i₁ hNe hp0 hp1
  have hPurityLeDef : (ρ_k * ρ_k).trace.re ≤ 1 - 2 * F.p i₀ * F.p i₁ :=
    le_trans hPurityLeSum hDef.1
  have hPurityLt1 : (ρ_k * ρ_k).trace.re < 1 :=
    lt_of_le_of_lt hPurityLeSum hDef.2
  refine ⟨hPurityEq, hPurityLeDef, hPurityLt1, ?_, ?_, ?_⟩
  · intro P hIdem hTr hEq
    rw [hEq, hIdem, hTr, Complex.one_re] at hPurityLt1
    exact lt_irrefl 1 hPurityLt1
  · intro U ρ t hL hR
    have hUt := unitary_pow_unitary U hL hR t
    unfold evolveUnitary
    calc (U ^ t * ρ * (U ^ t)ᴴ * (U ^ t * ρ * (U ^ t)ᴴ)).trace
        = (U ^ t * (ρ * ((U ^ t)ᴴ * U ^ t) * ρ) * (U ^ t)ᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (U ^ t * (ρ * 1 * ρ) * (U ^ t)ᴴ).trace := by rw [hUt.1]
      _ = (U ^ t * (ρ * ρ) * (U ^ t)ᴴ).trace := by rw [Matrix.mul_one]
      _ = ((U ^ t)ᴴ * (U ^ t * (ρ * ρ))).trace := Matrix.trace_mul_comm _ _
      _ = (((U ^ t)ᴴ * U ^ t) * (ρ * ρ)).trace := by simp only [Matrix.mul_assoc]
      _ = (1 * (ρ * ρ)).trace := by rw [hUt.1]
      _ = (ρ * ρ).trace := by rw [Matrix.one_mul]
  · intro U ρ T t hPer
    unfold evolveUnitary
    have hPow : U ^ (t + T) = U ^ t := by
      rw [pow_add, hPer, Matrix.mul_one]
    rw [hPow]

end NonAmenableSBSPointerSelection
end Work
