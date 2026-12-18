module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.OsterwalderSchraderReconstructionAndBalabanCoercivity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balaban `D₄` Covariant Block-Averaging, Combes-Thomas Green Decay, Small-Field Fluctuation Determinants, and Tomboulis Reflection-Positive Block Decimation

Scope: Four theorems formalizing the analytic and operator-theoretic pillars of Balaban-type
multi-scale renormalization-group blocking on `D₄` and finite weighted lattice graphs together with
Tomboulis reflection-positive block-decimation mass-gap transfer:
1. `thm_d4_covariant_block_averaging_and_gauge_equivariance`: Exact local gauge equivariance
   `Q_{g U}(g φ) = g_coarse (Q_U φ)` of covariant path-averaged block kernels `Q_U` with unitary
   link transport `U_e ∈ U(N)`, volume-weighted `L²` and unweighted `ℓ²` norm contractions
   `‖Q_U φ‖ ≤ ‖φ‖`, exact reduction to constant block averaging at `U = 1`, exact right-invertibility
   `Q_U Q_U^* = I`, explicit self-adjointness `⟨φ, P_U η⟩ = ⟨P_U φ, η⟩`, positivity, idempotence,
   and orthogonal Pythagorean splitting of the induced block projection `P_U = Q_U^* Q_U`, plus an
   explicit complete 16-site `b = 2` `D₄ / 2 D₄` coset block partition routed along explicit `D₄`
   root-step paths of length `≤ 2`.
2. `thm_combes_thomas_covariant_laplacian_exponential_green_decay`: On any finite weighted lattice
   graph with reversible unitary link transport `U_{y,x} = U_{x,y}⁻¹`, maximum weighted degree
   `Δ_max`, and mass squared `m² > 0`, exact Hermiticity and Dirichlet energy representation of the
   gauge-covariant Laplacian `-Δ_U`, strict coercivity `Re ⟨φ, (-Δ_U + m²) φ⟩ ≥ m² ‖φ‖²`, exact
   two-sided linear invertibility defining the Green operator `G_U = (-Δ_U + m²)⁻¹`, sharp
   Combes-Thomas exponential tilt decay `‖G_U(x, y) v‖₂ ≤ (2 / m²) exp(-α d(x, y)) ‖v‖₂` for every
   `α ≥ 0` with `(cosh α - 1) Δ_max ≤ m² / 2` and at the explicit gauge-uniform positive rate
   `α(m², Δ_max) = log(1 + m² / (2 (Δ_max + 1))) > 0`, and exact local gauge covariance
   `G_{g U}(x, y) = g(x) G_U(x, y) g(y)ᴴ`.
3. `thm_nonabelian_small_field_fluctuation_determinant_bounds`: General finite-dimensional
   Hermitian positive-definite fluctuation-Hessian bounds applicable to non-Abelian small-field
   quadratic forms `H = H₀ + δH` (`H₀ ≥ c₀ I`, `‖δH‖_op ≤ ε c₀`, `0 ≤ ε < 1`): exact two-sided
   Loewner quadratic-form bounds `(1 - ε) H₀ ≤ H ≤ (1 + ε) H₀`, Ostrowski ordered eigenvalue ratio
   stability `(1 - ε) λ_k↑(H₀) ≤ λ_k↑(H) ≤ (1 + ε) λ_k↑(H₀)`, exact two-sided spectral inverse
   identities `H₀ * H₀⁻¹ = 1` and `H₀⁻¹ * H₀ = 1`, exact determinant sandwich
   `(1 - ε)^d det H₀ ≤ det H ≤ (1 + ε)^d det H₀`, sharp `log det` quadratic remainder control
   `|log det(I + B) - Tr(B)| ≤ ‖B‖_F²` for every Hermitian `B` with `‖B‖_op ≤ 1 / 2`, and the
   resulting Hessian fluctuation expansion
   `|log det H - log det H₀ - Tr(H₀⁻¹ δH)| ≤ c₀⁻² ‖δH‖_F²` when `ε ≤ 1 / 2`.
4. `thm_tomboulis_reflection_positive_block_decimation_gap_transfer`: Conditional inductive
   preservation of Osterwalder-Schrader reflection positivity and strict transfer-matrix spectral
   gap `γ_k > 0` across arbitrary finite `k`-step multi-scale block decimations, given a
   `TomboulisTransferFamily` satisfying per-scale 1-step transfer positivity (`step_one_nonneg`)
   and the single-step block-overlap transfer inequality (`decimation_transfer_le`) with explicit
   block-overlap contraction `η_k ∈ (0, 1)` and blocking factor `b_k ≥ 1`, proving the closed-form
   recursion `γ_{k+1} = -log(1 - η_k (1 - exp(-b_k γ_k))) > 0`, the elementary lower bound
   `η_k (1 - exp(-b_k γ_k)) ≤ γ_{k+1}`, exact `n`-step exponential clustering on centered
   observables at every scale `k`, monotonicity in `η_k`, exact scale-preserving limit
   `γ_{k+1} = b_k γ_k` at `η_k = 1`, and a non-vacuous concrete 2-state sharpness model satisfying
   the universal `k = 0` base-gap hypothesis and achieving the gap recursion with equality.

Does not prove: Non-perturbative existence of a 4D continuum `SU(N)` Yang-Mills quantum field
theory, derivation of `decimation_transfer_le`, `step_one_nonneg`, or explicit `η_k > 0` from a
concrete 4D `SU(N)` Wilson/Migdal-Kadanoff plaquette decimation kernel, full multi-step Balaban
small/large-field polymer renormalization-group iteration on infinite 4D lattices, non-perturbative
absence of a bulk phase transition across intermediate coupling `g ~ O(1)`, or uniform `k → ∞`
physical-scale mass-gap stability `inf_k (γ_k / (a₀ ∏_{j < k} b_j)) > 0` across `g ~ O(1)` (which
remains the open Clay Millennium Yang-Mills Mass Gap Problem).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace BalabanD4CovariantGreenFunctionAndTomboulisDecimation

open Work.OsterwalderSchraderReconstructionAndBalabanCoercivity
open scoped ComplexConjugate Matrix

/-! ## Section 0: Shared Hermitian Fiber and Lattice Field Inner-Product Primitives -/

/-- Standard Hermitian inner product on the color fiber `ℂ^N` (conjugate-linear in the first slot,
    linear in the second slot). -/
def fiberInner {N : ℕ} (u v : Fin N → ℂ) : ℂ :=
  ∑ a : Fin N, starRingEnd ℂ (u a) * v a

/-- Squared Euclidean norm `‖u‖₂² = ∑_a ‖u a‖²` on the color fiber `ℂ^N`. -/
def fiberNormSq {N : ℕ} (u : Fin N → ℂ) : ℝ :=
  ∑ a : Fin N, ‖u a‖ ^ 2

/-- Euclidean norm `‖u‖₂ = √(∑_a ‖u a‖²)` on the color fiber `ℂ^N`. -/
def fiberNorm {N : ℕ} (u : Fin N → ℂ) : ℝ :=
  Real.sqrt (fiberNormSq u)

/-- Unweighted `ℓ²` inner product on lattice fields `V → ℂ^N`. -/
def fieldInner {V : Type*} [Fintype V] {N : ℕ} (φ ψ : V → Fin N → ℂ) : ℂ :=
  ∑ x : V, fiberInner (φ x) (ψ x)

/-- Unweighted squared `ℓ²` norm on lattice fields `V → ℂ^N`. -/
def fieldNormSq {V : Type*} [Fintype V] {N : ℕ} (φ : V → Fin N → ℂ) : ℝ :=
  ∑ x : V, fiberNormSq (φ x)

/-- Unweighted `ℓ²` norm on lattice fields `V → ℂ^N`. -/
def fieldNorm {V : Type*} [Fintype V] {N : ℕ} (φ : V → Fin N → ℂ) : ℝ :=
  Real.sqrt (fieldNormSq φ)

/-- Block-volume-weighted `L²` inner product on coarse fields `C → ℂ^N`. -/
def weightedFieldInner {C : Type*} [Fintype C] {N : ℕ}
    (w : C → ℝ) (φ ψ : C → Fin N → ℂ) : ℂ :=
  ∑ y : C, (w y : ℂ) * fiberInner (φ y) (ψ y)

/-- Block-volume-weighted squared `L²` norm on coarse fields `C → ℂ^N`. -/
def weightedFieldNormSq {C : Type*} [Fintype C] {N : ℕ}
    (w : C → ℝ) (φ : C → Fin N → ℂ) : ℝ :=
  ∑ y : C, w y * fiberNormSq (φ y)

/-- Block-volume-weighted `L²` norm on coarse fields `C → ℂ^N`. -/
def weightedFieldNorm {C : Type*} [Fintype C] {N : ℕ}
    (w : C → ℝ) (φ : C → Fin N → ℂ) : ℝ :=
  Real.sqrt (weightedFieldNormSq w φ)

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i,j} ‖A i j‖²` of a complex `d × d` matrix. -/
def frobeniusNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2

private lemma fiberNormSq_nonneg {N : ℕ} (u : Fin N → ℂ) : 0 ≤ fiberNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma fiberNorm_nonneg {N : ℕ} (u : Fin N → ℂ) : 0 ≤ fiberNorm u :=
  Real.sqrt_nonneg _

private lemma fiberNorm_sq {N : ℕ} (u : Fin N → ℂ) : (fiberNorm u) ^ 2 = fiberNormSq u :=
  Real.sq_sqrt (fiberNormSq_nonneg u)

private lemma fieldNormSq_nonneg {V : Type*} [Fintype V] {N : ℕ} (φ : V → Fin N → ℂ) :
    0 ≤ fieldNormSq φ :=
  Finset.sum_nonneg fun _ _ => fiberNormSq_nonneg _

private lemma fieldNorm_nonneg {V : Type*} [Fintype V] {N : ℕ} (φ : V → Fin N → ℂ) :
    0 ≤ fieldNorm φ :=
  Real.sqrt_nonneg _

private lemma fieldNorm_sq {V : Type*} [Fintype V] {N : ℕ} (φ : V → Fin N → ℂ) :
    (fieldNorm φ) ^ 2 = fieldNormSq φ :=
  Real.sq_sqrt (fieldNormSq_nonneg φ)

private lemma weightedFieldNormSq_nonneg {C : Type*} [Fintype C] {N : ℕ}
    {w : C → ℝ} (hw : ∀ y : C, 0 ≤ w y) (φ : C → Fin N → ℂ) :
    0 ≤ weightedFieldNormSq w φ :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (fiberNormSq_nonneg _)

private lemma fiberInner_self {N : ℕ} (u : Fin N → ℂ) :
    fiberInner u u = (fiberNormSq u : ℂ) := by
  unfold fiberInner fiberNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.conj_mul', Complex.ofReal_pow]

private lemma fiberInner_self_re {N : ℕ} (u : Fin N → ℂ) :
    (fiberInner u u).re = fiberNormSq u := by
  rw [fiberInner_self, Complex.ofReal_re]

private lemma fiberInner_self_im {N : ℕ} (u : Fin N → ℂ) :
    (fiberInner u u).im = 0 := by
  rw [fiberInner_self, Complex.ofReal_im]

private lemma fiberInner_conj_symm {N : ℕ} (u v : Fin N → ℂ) :
    fiberInner u v = starRingEnd ℂ (fiberInner v u) := by
  unfold fiberInner
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

private lemma fiberInner_add_left {N : ℕ} (u₁ u₂ v : Fin N → ℂ) :
    fiberInner (u₁ + u₂) v = fiberInner u₁ v + fiberInner u₂ v := by
  unfold fiberInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, map_add, add_mul]

private lemma fiberInner_add_right {N : ℕ} (u v₁ v₂ : Fin N → ℂ) :
    fiberInner u (v₁ + v₂) = fiberInner u v₁ + fiberInner u v₂ := by
  unfold fiberInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, mul_add]

private lemma fiberInner_sub_right {N : ℕ} (u v₁ v₂ : Fin N → ℂ) :
    fiberInner u (v₁ - v₂) = fiberInner u v₁ - fiberInner u v₂ := by
  unfold fiberInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.sub_apply, mul_sub]

private lemma fiberInner_smul_left {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    fiberInner (c • u) v = starRingEnd ℂ c * fiberInner u v := by
  unfold fiberInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private lemma fiberInner_smul_right {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    fiberInner u (c • v) = c * fiberInner u v := by
  unfold fiberInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma fiberInner_sum_right {ι : Type*} {N : ℕ}
    (s : Finset ι) (u : Fin N → ℂ) (f : ι → Fin N → ℂ) :
    fiberInner u (∑ i ∈ s, f i) = ∑ i ∈ s, fiberInner u (f i) := by
  unfold fiberInner
  have h1 : ∀ a : Fin N, starRingEnd ℂ (u a) * (∑ i ∈ s, f i) a =
      ∑ i ∈ s, starRingEnd ℂ (u a) * f i a := by
    intro a
    rw [Finset.sum_apply, Finset.mul_sum]
  simp_rw [h1]
  exact Finset.sum_comm

private lemma fiberInner_mulVec_adjoint {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (u v : Fin N → ℂ) :
    fiberInner u (A *ᵥ v) = fiberInner (Aᴴ *ᵥ u) v := by
  unfold fiberInner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, ← starRingEnd_apply]
  have hL : ∀ a : Fin N, starRingEnd ℂ (u a) * ∑ b : Fin N, A a b * v b =
      ∑ b : Fin N, starRingEnd ℂ (u a) * (A a b * v b) :=
    fun a => Finset.mul_sum _ _ _
  have hR : ∀ b : Fin N, starRingEnd ℂ (∑ a : Fin N, starRingEnd ℂ (A a b) * u a) * v b =
      ∑ a : Fin N, (A a b * starRingEnd ℂ (u a)) * v b := by
    intro b
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.conj_conj]
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private lemma unitary_coe_inv_eq_conjTranspose {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  rfl

private lemma unitary_conjTranspose_mul {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp U.2

private lemma unitary_mul_conjTranspose {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff).mp U.2

private lemma fiberInner_unitary {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (u v : Fin N → ℂ) :
    fiberInner ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ u) ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) =
      fiberInner u v := by
  rw [fiberInner_mulVec_adjoint, Matrix.mulVec_mulVec, unitary_conjTranspose_mul, Matrix.one_mulVec]

private lemma fiberNormSq_unitary {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (u : Fin N → ℂ) :
    fiberNormSq ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ u) = fiberNormSq u := by
  have h := fiberInner_unitary U u u
  have hRe := congrArg Complex.re h
  simpa [fiberInner_self_re] using hRe

private lemma fiberNorm_unitary {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (u : Fin N → ℂ) :
    fiberNorm ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ u) = fiberNorm u := by
  unfold fiberNorm
  rw [fiberNormSq_unitary]

private lemma fiberNormSq_smul {N : ℕ} (c : ℂ) (u : Fin N → ℂ) :
    fiberNormSq (c • u) = ‖c‖ ^ 2 * fiberNormSq u := by
  unfold fiberNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

private lemma fiberNormSq_eq_zero_iff {N : ℕ} (u : Fin N → ℂ) :
    fiberNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext a
    have hNonneg : ∀ b ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤ ‖u b‖ ^ 2 :=
      fun _ _ => sq_nonneg _
    have hEach : ‖u a‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp h a (Finset.mem_univ a)
    have hNorm0 : ‖u a‖ = 0 := by nlinarith [norm_nonneg (u a)]
    exact norm_eq_zero.mp hNorm0
  · intro hu
    subst hu
    simp [fiberNormSq]

private lemma fiberNormSq_sub_expand {N : ℕ} (u v : Fin N → ℂ) :
    fiberNormSq (u - v) = fiberNormSq u + fiberNormSq v - 2 * (fiberInner u v).re := by
  have h := fiberInner_self_re (u - v)
  rw [← h]
  have hExp : fiberInner (u - v) (u - v) =
      fiberInner u u + fiberInner v v - fiberInner u v - fiberInner v u := by
    have hSub : u - v = u + (-1 : ℂ) • v := by
      ext a
      simp [sub_eq_add_neg]
    rw [hSub, fiberInner_add_left, fiberInner_add_right, fiberInner_add_right,
      fiberInner_smul_left, fiberInner_smul_right, fiberInner_smul_left, fiberInner_smul_right]
    simp only [map_neg, map_one]
    ring
  rw [hExp]
  have hSymmRe : (fiberInner v u).re = (fiberInner u v).re := by
    rw [fiberInner_conj_symm v u, Complex.conj_re]
  simp only [Complex.sub_re, Complex.add_re, fiberInner_self_re, hSymmRe]
  ring

private lemma fiberInner_cauchy_schwarz_sq {N : ℕ} (u v : Fin N → ℂ) :
    ‖fiberInner u v‖ ^ 2 ≤ fiberNormSq u * fiberNormSq v := by
  set z : ℂ := fiberInner u v
  set d : ℝ := fiberNormSq u
  set a : ℝ := fiberNormSq v
  set b : ℝ := ‖z‖ ^ 2
  have ha0 : 0 ≤ a := fiberNormSq_nonneg v
  have hb0 : 0 ≤ b := sq_nonneg _
  have hQuad : ∀ t : ℝ, 0 ≤ d + 2 * t * b + t ^ 2 * b * a := by
    intro t
    set s : ℂ := (t : ℂ) * starRingEnd ℂ z
    have hPos : 0 ≤ (fiberInner (u + s • v) (u + s • v)).re := by
      rw [fiberInner_self_re]
      exact fiberNormSq_nonneg _
    have hExp :
        fiberInner (u + s • v) (u + s • v) =
          fiberInner u u + s * z + starRingEnd ℂ s * starRingEnd ℂ z +
            (starRingEnd ℂ s * s) * fiberInner v v := by
      rw [fiberInner_add_left, fiberInner_add_right, fiberInner_add_right,
        fiberInner_smul_right, fiberInner_smul_left, fiberInner_smul_left, fiberInner_smul_right,
        fiberInner_conj_symm v u]
      ring
    have hsz : s * z = ((t * b : ℝ) : ℂ) := by
      have hNorm : starRingEnd ℂ z * z = (b : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      calc
        s * z = (t : ℂ) * (starRingEnd ℂ z * z) := by simp [s, mul_assoc]
        _ = (t : ℂ) * (b : ℂ) := by rw [hNorm]
        _ = ((t * b : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
    have hss : starRingEnd ℂ s * s = ((t ^ 2 * b : ℝ) : ℂ) := by
      have hNorm : z * starRingEnd ℂ z = (b : ℂ) := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow]
      calc
        starRingEnd ℂ s * s = ((t : ℂ) * (t : ℂ)) * (z * starRingEnd ℂ z) := by
          simp only [s, map_mul, Complex.conj_ofReal, Complex.conj_conj]
          ring
        _ = ((t ^ 2 : ℝ) : ℂ) * (b : ℂ) := by rw [hNorm, ← Complex.ofReal_mul, ← sq]
        _ = ((t ^ 2 * b : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
    have hRe : (fiberInner (u + s • v) (u + s • v)).re = d + 2 * t * b + t ^ 2 * b * a := by
      rw [hExp, hsz, hss]
      have hConj : (starRingEnd ℂ s * starRingEnd ℂ z).re = t * b := by
        rw [← map_mul, hsz, Complex.conj_ofReal, Complex.ofReal_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        fiberInner_self_re, fiberInner_self_im, hConj, d, a]
      ring
    linarith
  rcases eq_or_lt_of_le ha0 with haEq | haPos
  · have hbEq : b = 0 := by
      by_contra hbNe
      have hbPos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbNe)
      have hEval := hQuad (-(d + 1) / (2 * b))
      rw [← haEq] at hEval
      have hSimp :
          d + 2 * (-(d + 1) / (2 * b)) * b + (-(d + 1) / (2 * b)) ^ 2 * b * 0 = -1 := by
        field_simp [hbPos.ne']
        ring
      linarith
    rw [hbEq, ← haEq]
    norm_num
  · have hEval := hQuad (-(1 / a))
    have hSimp :
        d + 2 * (-(1 / a)) * b + (-(1 / a)) ^ 2 * b * a = d - b / a := by
      field_simp [haPos.ne']
      ring
    have hSub : 0 ≤ d - b / a := by linarith
    have hDiv : b / a ≤ d := by linarith
    exact (div_le_iff₀ haPos).mp hDiv

private lemma fiberInner_cauchy_schwarz {N : ℕ} (u v : Fin N → ℂ) :
    ‖fiberInner u v‖ ≤ fiberNorm u * fiberNorm v := by
  have hSq := fiberInner_cauchy_schwarz_sq u v
  have h1 : ‖fiberInner u v‖ ≤ Real.sqrt (fiberNormSq u * fiberNormSq v) := by
    calc
      ‖fiberInner u v‖ = Real.sqrt (‖fiberInner u v‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (fiberNormSq u * fiberNormSq v) := Real.sqrt_le_sqrt hSq
  rw [Real.sqrt_mul (fiberNormSq_nonneg u)] at h1
  exact h1

private lemma fieldInner_self {V : Type*} [Fintype V] {N : ℕ} (φ : V → Fin N → ℂ) :
    fieldInner φ φ = (fieldNormSq φ : ℂ) := by
  unfold fieldInner fieldNormSq
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => fiberInner_self (φ x)

private lemma fieldInner_self_re {V : Type*} [Fintype V] {N : ℕ} (φ : V → Fin N → ℂ) :
    (fieldInner φ φ).re = fieldNormSq φ := by
  rw [fieldInner_self, Complex.ofReal_re]

private lemma fieldInner_self_im {V : Type*} [Fintype V] {N : ℕ} (φ : V → Fin N → ℂ) :
    (fieldInner φ φ).im = 0 := by
  rw [fieldInner_self, Complex.ofReal_im]

private lemma fieldInner_conj_symm {V : Type*} [Fintype V] {N : ℕ} (φ ψ : V → Fin N → ℂ) :
    fieldInner φ ψ = starRingEnd ℂ (fieldInner ψ φ) := by
  unfold fieldInner
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => fiberInner_conj_symm (φ x) (ψ x)

private lemma fieldInner_add_left {V : Type*} [Fintype V] {N : ℕ} (φ₁ φ₂ ψ : V → Fin N → ℂ) :
    fieldInner (φ₁ + φ₂) ψ = fieldInner φ₁ ψ + fieldInner φ₂ ψ := by
  unfold fieldInner
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => fiberInner_add_left (φ₁ x) (φ₂ x) (ψ x)

private lemma fieldInner_add_right {V : Type*} [Fintype V] {N : ℕ} (φ ψ₁ ψ₂ : V → Fin N → ℂ) :
    fieldInner φ (ψ₁ + ψ₂) = fieldInner φ ψ₁ + fieldInner φ ψ₂ := by
  unfold fieldInner
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => fiberInner_add_right (φ x) (ψ₁ x) (ψ₂ x)

private lemma fieldInner_sub_right {V : Type*} [Fintype V] {N : ℕ} (φ ψ₁ ψ₂ : V → Fin N → ℂ) :
    fieldInner φ (ψ₁ - ψ₂) = fieldInner φ ψ₁ - fieldInner φ ψ₂ := by
  unfold fieldInner
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => fiberInner_sub_right (φ x) (ψ₁ x) (ψ₂ x)

private lemma fieldInner_smul_left {V : Type*} [Fintype V] {N : ℕ}
    (c : ℂ) (φ ψ : V → Fin N → ℂ) :
    fieldInner (c • φ) ψ = starRingEnd ℂ c * fieldInner φ ψ := by
  unfold fieldInner
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => fiberInner_smul_left c (φ x) (ψ x)

private lemma fieldInner_smul_right {V : Type*} [Fintype V] {N : ℕ}
    (c : ℂ) (φ ψ : V → Fin N → ℂ) :
    fieldInner φ (c • ψ) = c * fieldInner φ ψ := by
  unfold fieldInner
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => fiberInner_smul_right c (φ x) (ψ x)

private lemma fieldNormSq_eq_zero_iff {V : Type*} [Fintype V] {N : ℕ} (φ : V → Fin N → ℂ) :
    fieldNormSq φ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    ext x a
    have hNonneg : ∀ y ∈ (Finset.univ : Finset V), (0 : ℝ) ≤ fiberNormSq (φ y) :=
      fun _ _ => fiberNormSq_nonneg _
    have hx : fiberNormSq (φ x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp h x (Finset.mem_univ x)
    have hφx : φ x = 0 := (fiberNormSq_eq_zero_iff (φ x)).mp hx
    simp [hφx]
  · intro hφ
    subst hφ
    simp [fieldNormSq, fiberNormSq]

private lemma fieldInner_cauchy_schwarz {V : Type*} [Fintype V] {N : ℕ} (φ ψ : V → Fin N → ℂ) :
    ‖fieldInner φ ψ‖ ≤ fieldNorm φ * fieldNorm ψ := by
  have hTri : ‖fieldInner φ ψ‖ ≤ ∑ x : V, fiberNorm (φ x) * fiberNorm (ψ x) := by
    calc
      ‖fieldInner φ ψ‖ ≤ ∑ x : V, ‖fiberInner (φ x) (ψ x)‖ := norm_sum_le _ _
      _ ≤ ∑ x : V, fiberNorm (φ x) * fiberNorm (ψ x) :=
        Finset.sum_le_sum fun x _ => fiberInner_cauchy_schwarz (φ x) (ψ x)
  have hCS : (∑ x : V, fiberNorm (φ x) * fiberNorm (ψ x)) ^ 2 ≤
      fieldNormSq φ * fieldNormSq ψ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun x => fiberNorm (φ x)) (fun x => fiberNorm (ψ x))
    simpa only [fiberNorm_sq, fieldNormSq] using h
  have hSumNonneg : 0 ≤ ∑ x : V, fiberNorm (φ x) * fiberNorm (ψ x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (fiberNorm_nonneg _) (fiberNorm_nonneg _)
  have hSqrt : ∑ x : V, fiberNorm (φ x) * fiberNorm (ψ x) ≤ fieldNorm φ * fieldNorm ψ := by
    calc
      ∑ x : V, fiberNorm (φ x) * fiberNorm (ψ x)
          = Real.sqrt ((∑ x : V, fiberNorm (φ x) * fiberNorm (ψ x)) ^ 2) :=
        (Real.sqrt_sq hSumNonneg).symm
      _ ≤ Real.sqrt (fieldNormSq φ * fieldNormSq ψ) := Real.sqrt_le_sqrt hCS
      _ = fieldNorm φ * fieldNorm ψ := Real.sqrt_mul (fieldNormSq_nonneg φ) _
  exact hTri.trans hSqrt

private lemma weightedFieldInner_self {C : Type*} [Fintype C] {N : ℕ}
    (w : C → ℝ) (φ : C → Fin N → ℂ) :
    weightedFieldInner w φ φ = (weightedFieldNormSq w φ : ℂ) := by
  unfold weightedFieldInner weightedFieldNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [fiberInner_self, Complex.ofReal_mul]

private lemma fiberNormSq_sum_le_card_mul_sum {ι : Type*} {N : ℕ}
    (s : Finset ι) (f : ι → Fin N → ℂ) :
    fiberNormSq (∑ i ∈ s, f i) ≤ (s.card : ℝ) * ∑ i ∈ s, fiberNormSq (f i) := by
  unfold fiberNormSq
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hNorm : ‖(∑ i ∈ s, f i) a‖ ≤ ∑ i ∈ s, ‖f i a‖ := by
    rw [Finset.sum_apply]
    exact norm_sum_le _ _
  have hSq1 : ‖(∑ i ∈ s, f i) a‖ ^ 2 ≤ (∑ i ∈ s, ‖f i a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hSq2 : (∑ i ∈ s, ‖f i a‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i a‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i a‖)
    simpa using h
  have hPull : ∑ i ∈ s, (s.card : ℝ) * ‖f i a‖ ^ 2 = (s.card : ℝ) * ∑ i ∈ s, ‖f i a‖ ^ 2 :=
    (Finset.mul_sum s (fun i => ‖f i a‖ ^ 2) (s.card : ℝ)).symm
  rw [hPull]
  exact hSq1.trans hSq2

private lemma frobeniusNormSq_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobeniusNormSq_eq_conjTranspose_mul_trace_re {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ((Aᴴ * A).trace).re = frobeniusNormSq A := by
  have hTr : (Aᴴ * A).trace = ∑ i : Fin d, ∑ j : Fin d, starRingEnd ℂ (A i j) * A i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ← starRingEnd_apply]
    exact Finset.sum_comm
  rw [hTr, Complex.re_sum]
  unfold frobeniusNormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma frobeniusNormSq_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNormSq Aᴴ = frobeniusNormSq A := by
  unfold frobeniusNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

/-! ## Section 1: Balaban `D₄` Covariant `b = 2` Block-Averaging and Gauge Equivariance -/

/-- A lattice gauge configuration assigning a unitary parallel-transport matrix `U u v ∈ U(N)` to
    every ordered pair of fine lattice sites `(u, v)`. -/
abbrev UnitaryLinkField (V : Type*) (N : ℕ) : Type _ :=
  V → V → Matrix.unitaryGroup (Fin N) ℂ

/-- A local `U(N)` gauge transformation assigning `g x ∈ U(N)` to every site `x : V`. -/
abbrev UnitaryGaugeTransform (V : Type*) (N : ℕ) : Type _ :=
  V → Matrix.unitaryGroup (Fin N) ℂ

/-- Local gauge transformation of a unitary link field: `(g · U)(u, v) = g(u) U(u, v) g(v)⁻¹`. -/
def gaugeTransformUnitaryLink {V : Type*} {N : ℕ}
    (g : UnitaryGaugeTransform V N) (U : UnitaryLinkField V N) : UnitaryLinkField V N :=
  fun u v => g u * U u v * (g v)⁻¹

/-- Local gauge action on a matter or fluctuation field `φ : V → ℂ^N`: `(g · φ)(x) = g(x) φ(x)`. -/
def gaugeActField {V : Type*} {N : ℕ}
    (g : UnitaryGaugeTransform V N) (φ : V → Fin N → ℂ) : V → Fin N → ℂ :=
  fun x => (g x : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x

/-- Trivial flat unitary link configuration `U(u, v) = I_N`. -/
def trivialUnitaryLinkField (V : Type*) (N : ℕ) : UnitaryLinkField V N :=
  fun _ _ => 1

/-- Terminal vertex reached by walking from `u` along a vertex list `γ : List V`. -/
def pathEnd {V : Type*} : V → List V → V
  | u, [] => u
  | _, w :: rest => pathEnd w rest

/-- Ordered unitary parallel transport `W_U(u; γ) ∈ U(N)` along the path starting at `u` and
    visiting vertices `γ : List V`. -/
def pathTransport {V : Type*} {N : ℕ} (U : UnitaryLinkField V N) :
    V → List V → Matrix.unitaryGroup (Fin N) ℂ
  | _, [] => 1
  | u, w :: rest => U u w * pathTransport U w rest

private lemma pathTransport_gaugeTransform {V : Type*} {N : ℕ}
    (g : UnitaryGaugeTransform V N) (U : UnitaryLinkField V N) (u : V) (γ : List V) :
    pathTransport (gaugeTransformUnitaryLink g U) u γ =
      g u * pathTransport U u γ * (g (pathEnd u γ))⁻¹ := by
  induction γ generalizing u with
  | nil =>
    simp [pathTransport, pathEnd]
  | cons w rest ih =>
    simp only [pathTransport, pathEnd, gaugeTransformUnitaryLink]
    rw [ih w]
    group

private lemma pathTransport_trivial {V : Type*} {N : ℕ} (u : V) (γ : List V) :
    pathTransport (trivialUnitaryLinkField V N) u γ = 1 := by
  induction γ generalizing u with
  | nil => rfl
  | cons w rest ih =>
    simp [pathTransport, trivialUnitaryLinkField, ih w]

/-- A finite lattice block-averaging kernel partitioning fine sites `V` into disjoint nonempty coarse
    blocks indexed by `C`, each with a designated coarse center `center y ∈ V` and an explicit path
    `pathFromCenter x` routing from `center (blockOf x)` to `x`. -/
structure BlockAveragingKernel (V C : Type*) [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] where
  /-- Unique coarse block assigned to each fine site `x : V`. -/
  blockOf : V → C
  /-- Representative fine site at the center of coarse block `y : C`. -/
  center : C → V
  /-- Every coarse center belongs to its own block (ensuring every block is nonempty). -/
  center_in_block : ∀ y : C, blockOf (center y) = y
  /-- Directed lattice path from `center (blockOf x)` to `x`. -/
  pathFromCenter : V → List V
  /-- The routing path terminates at `x`. -/
  pathFromCenter_end : ∀ x : V, pathEnd (center (blockOf x)) (pathFromCenter x) = x

/-- Set of fine sites lying inside coarse block `y : C`. -/
def BlockAveragingKernel.blockSites {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (K : BlockAveragingKernel V C) (y : C) : Finset V :=
  Finset.univ.filter fun x => K.blockOf x = y

/-- Real block volume `|B_y|` of coarse block `y : C`. -/
def BlockAveragingKernel.blockCard {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (K : BlockAveragingKernel V C) (y : C) : ℝ :=
  ((K.blockSites y).card : ℝ)

/-- Induced coarse gauge transformation `g_coarse(y) = g(center y)`. -/
def coarseGaugeTransform {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {N : ℕ}
    (K : BlockAveragingKernel V C) (g : UnitaryGaugeTransform V N) : UnitaryGaugeTransform C N :=
  fun y => g (K.center y)

/-- Balaban gauge-covariant block-averaging operator `Q_U : (V → ℂ^N) → (C → ℂ^N)`:
    `(Q_U φ)(y) = |B_y|⁻¹ ∑_{x ∈ B_y} W_U(center y → x) φ(x)`. -/
def covariantBlockAvg {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {N : ℕ}
    (K : BlockAveragingKernel V C) (U : UnitaryLinkField V N)
    (φ : V → Fin N → ℂ) : C → Fin N → ℂ :=
  fun y =>
    (((K.blockCard y)⁻¹ : ℝ) : ℂ) •
      ∑ x ∈ K.blockSites y,
        ((pathTransport U (K.center y) (K.pathFromCenter x) : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x)

/-- Adjoint covariant pullback operator `Q_U^* : (C → ℂ^N) → (V → ℂ^N)` with respect to the
    volume-weighted coarse inner product `⟨·, ·⟩_{C, |B|}` and fine inner product `⟨·, ·⟩_V`:
    `(Q_U^* ψ)(x) = W_U(center(blockOf x) → x)ᴴ ψ(blockOf x)`. -/
def covariantBlockAdjoint {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {N : ℕ}
    (K : BlockAveragingKernel V C) (U : UnitaryLinkField V N)
    (ψ : C → Fin N → ℂ) : V → Fin N → ℂ :=
  fun x =>
    (((pathTransport U (K.center (K.blockOf x)) (K.pathFromCenter x))⁻¹ :
        Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ ψ (K.blockOf x)

/-- Induced covariant block projection `P_U = Q_U^* Q_U : (V → ℂ^N) → (V → ℂ^N)`. -/
def covariantBlockProj {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {N : ℕ}
    (K : BlockAveragingKernel V C) (U : UnitaryLinkField V N)
    (φ : V → Fin N → ℂ) : V → Fin N → ℂ :=
  covariantBlockAdjoint K U (covariantBlockAvg K U φ)

private lemma blockSites_card_pos {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (K : BlockAveragingKernel V C) (y : C) :
    0 < (K.blockSites y).card := by
  refine Finset.card_pos.mpr ⟨K.center y, ?_⟩
  simp [BlockAveragingKernel.blockSites, K.center_in_block y]

private lemma blockCard_ge_one {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (K : BlockAveragingKernel V C) (y : C) :
    1 ≤ K.blockCard y := by
  unfold BlockAveragingKernel.blockCard
  have hPos : 1 ≤ (K.blockSites y).card := blockSites_card_pos K y
  exact_mod_cast hPos

private lemma blockCard_pos {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (K : BlockAveragingKernel V C) (y : C) :
    0 < K.blockCard y :=
  lt_of_lt_of_le zero_lt_one (blockCard_ge_one K y)

private lemma sum_over_blocks {V C α : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [AddCommMonoid α]
    (K : BlockAveragingKernel V C) (f : V → α) :
    ∑ y : C, ∑ x ∈ K.blockSites y, f x = ∑ x : V, f x := by
  simpa [BlockAveragingKernel.blockSites] using
    (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset C)) (g := K.blockOf) (f := f)
      (fun _ _ => Finset.mem_univ _))

private lemma covariantBlockAvg_gaugeEquiv {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {N : ℕ}
    (K : BlockAveragingKernel V C) (g : UnitaryGaugeTransform V N)
    (U : UnitaryLinkField V N) (φ : V → Fin N → ℂ) :
    covariantBlockAvg K (gaugeTransformUnitaryLink g U) (gaugeActField g φ) =
      gaugeActField (coarseGaugeTransform K g) (covariantBlockAvg K U φ) := by
  ext y a
  unfold covariantBlockAvg gaugeActField coarseGaugeTransform
  have hTerm : ∀ x ∈ K.blockSites y,
      ((pathTransport (gaugeTransformUnitaryLink g U) (K.center y) (K.pathFromCenter x) :
          Matrix (Fin N) (Fin N) ℂ) *ᵥ ((g x : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x)) =
        (g (K.center y) : Matrix (Fin N) (Fin N) ℂ) *ᵥ
          ((pathTransport U (K.center y) (K.pathFromCenter x) :
            Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x) := by
    intro x hx
    have hBlk : K.blockOf x = y := (Finset.mem_filter.mp hx).2
    have hEnd : pathEnd (K.center y) (K.pathFromCenter x) = x := by
      rw [← hBlk]
      exact K.pathFromCenter_end x
    rw [pathTransport_gaugeTransform, hEnd]
    simp only [Submonoid.coe_mul, Matrix.mulVec_mulVec]
    have hCancel :
        ((g x)⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) * (g x : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      rw [unitary_coe_inv_eq_conjTranspose, unitary_conjTranspose_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hCancel, Matrix.mul_one]
  rw [Finset.sum_congr rfl hTerm]
  have hLin :
      (∑ x ∈ K.blockSites y,
        (g (K.center y) : Matrix (Fin N) (Fin N) ℂ) *ᵥ
          ((pathTransport U (K.center y) (K.pathFromCenter x) :
            Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x)) =
      (g (K.center y) : Matrix (Fin N) (Fin N) ℂ) *ᵥ
        ∑ x ∈ K.blockSites y,
          ((pathTransport U (K.center y) (K.pathFromCenter x) :
            Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x) := by
    have hM := map_sum (Matrix.mulVecLin (g (K.center y) : Matrix (Fin N) (Fin N) ℂ))
      (fun x => (pathTransport U (K.center y) (K.pathFromCenter x) :
        Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x) (K.blockSites y)
    simp only [Matrix.mulVecLin_apply] at hM
    exact hM.symm
  rw [hLin, Matrix.mulVec_smul]

private lemma covariantBlockAdjoint_gaugeEquiv {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {N : ℕ}
    (K : BlockAveragingKernel V C) (g : UnitaryGaugeTransform V N)
    (U : UnitaryLinkField V N) (ψ : C → Fin N → ℂ) :
    covariantBlockAdjoint K (gaugeTransformUnitaryLink g U)
        (gaugeActField (coarseGaugeTransform K g) ψ) =
      gaugeActField g (covariantBlockAdjoint K U ψ) := by
  ext x a
  unfold covariantBlockAdjoint gaugeActField coarseGaugeTransform
  rw [pathTransport_gaugeTransform, K.pathFromCenter_end x]
  have hInv :
      (g (K.center (K.blockOf x)) *
        pathTransport U (K.center (K.blockOf x)) (K.pathFromCenter x) * (g x)⁻¹)⁻¹ =
      g x * (pathTransport U (K.center (K.blockOf x)) (K.pathFromCenter x))⁻¹ *
        (g (K.center (K.blockOf x)))⁻¹ := by
    group
  rw [hInv]
  simp only [Submonoid.coe_mul, Matrix.mulVec_mulVec]
  have hCancel :
      ((g (K.center (K.blockOf x)))⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) *
        (g (K.center (K.blockOf x)) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [unitary_coe_inv_eq_conjTranspose, unitary_conjTranspose_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hCancel, Matrix.mul_one]

private lemma covariantBlockAvg_weightedNormSq_le {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {N : ℕ}
    (K : BlockAveragingKernel V C) (U : UnitaryLinkField V N) (φ : V → Fin N → ℂ) :
    weightedFieldNormSq K.blockCard (covariantBlockAvg K U φ) ≤ fieldNormSq φ := by
  unfold weightedFieldNormSq fieldNormSq
  rw [← sum_over_blocks K (fun x => fiberNormSq (φ x))]
  refine Finset.sum_le_sum fun y _ => ?_
  unfold covariantBlockAvg
  have hcPos : 0 < K.blockCard y := blockCard_pos K y
  rw [fiberNormSq_smul]
  have hNormInv : ‖(((K.blockCard y)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (K.blockCard y)⁻¹ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hcPos.le)]
  rw [hNormInv]
  have hSumLe := fiberNormSq_sum_le_card_mul_sum (K.blockSites y)
    (fun x => (pathTransport U (K.center y) (K.pathFromCenter x) :
      Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x)
  have hUnitSum :
      ∑ x ∈ K.blockSites y,
        fiberNormSq ((pathTransport U (K.center y) (K.pathFromCenter x) :
          Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x) =
      ∑ x ∈ K.blockSites y, fiberNormSq (φ x) :=
    Finset.sum_congr rfl fun x _ => fiberNormSq_unitary _ (φ x)
  rw [hUnitSum] at hSumLe
  have hCardEq : ((K.blockSites y).card : ℝ) = K.blockCard y := rfl
  rw [hCardEq] at hSumLe
  calc
    K.blockCard y * ((K.blockCard y)⁻¹ ^ 2 *
        fiberNormSq (∑ x ∈ K.blockSites y,
          ((pathTransport U (K.center y) (K.pathFromCenter x) :
            Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x)))
        ≤ K.blockCard y * ((K.blockCard y)⁻¹ ^ 2 *
            (K.blockCard y * ∑ x ∈ K.blockSites y, fiberNormSq (φ x))) := by
          refine mul_le_mul_of_nonneg_left ?_ hcPos.le
          exact mul_le_mul_of_nonneg_left hSumLe (sq_nonneg _)
    _ = ∑ x ∈ K.blockSites y, fiberNormSq (φ x) := by
          field_simp [hcPos.ne']

private lemma covariantBlockAvg_adjoint_inner {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {N : ℕ}
    (K : BlockAveragingKernel V C) (U : UnitaryLinkField V N)
    (ψ : C → Fin N → ℂ) (φ : V → Fin N → ℂ) :
    weightedFieldInner K.blockCard ψ (covariantBlockAvg K U φ) =
      fieldInner (covariantBlockAdjoint K U ψ) φ := by
  unfold weightedFieldInner fieldInner covariantBlockAvg covariantBlockAdjoint
  rw [← sum_over_blocks K]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcPos : 0 < K.blockCard y := blockCard_pos K y
  rw [fiberInner_smul_right, ← mul_assoc]
  have hCancel : (K.blockCard y : ℂ) * (((K.blockCard y)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hcPos.ne', Complex.ofReal_one]
  rw [hCancel, one_mul, fiberInner_sum_right]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hBlk : K.blockOf x = y := (Finset.mem_filter.mp hx).2
  rw [fiberInner_mulVec_adjoint]
  simp only [hBlk, unitary_coe_inv_eq_conjTranspose]

private lemma covariantBlockAvg_comp_adjoint {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {N : ℕ}
    (K : BlockAveragingKernel V C) (U : UnitaryLinkField V N) (ψ : C → Fin N → ℂ) :
    covariantBlockAvg K U (covariantBlockAdjoint K U ψ) = ψ := by
  ext y a
  unfold covariantBlockAvg covariantBlockAdjoint
  have hcPos : 0 < K.blockCard y := blockCard_pos K y
  have hEach : ∀ x ∈ K.blockSites y,
      ((pathTransport U (K.center y) (K.pathFromCenter x) : Matrix (Fin N) (Fin N) ℂ) *ᵥ
        (((pathTransport U (K.center (K.blockOf x)) (K.pathFromCenter x))⁻¹ :
          Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ ψ (K.blockOf x)) =
      ψ y := by
    intro x hx
    have hBlk : K.blockOf x = y := (Finset.mem_filter.mp hx).2
    rw [hBlk, Matrix.mulVec_mulVec, unitary_coe_inv_eq_conjTranspose,
      unitary_mul_conjTranspose, Matrix.one_mulVec]
  rw [Finset.sum_congr rfl hEach, Finset.sum_const]
  have hCard : (((K.blockCard y)⁻¹ : ℝ) : ℂ) * ((K.blockSites y).card : ℂ) = 1 := by
    unfold BlockAveragingKernel.blockCard
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀]
    · simp
    · exact_mod_cast (blockSites_card_pos K y).ne'
  rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, nsmul_eq_mul, ← mul_assoc, hCard, one_mul]

/-- Four-dimensional integer lattice vector used for the `D₄` root lattice. -/
abbrev D4Vec : Type := Fin 4 → ℤ

/-- Predicate stating that `v ∈ ℤ⁴` belongs to the `D₄` root lattice (even coordinate sum). -/
def isInD4 (v : D4Vec) : Prop :=
  Even (∑ i : Fin 4, v i)

/-- Predicate stating that `v ∈ ℤ⁴` is one of the 24 `D₄` root vectors `±e_i ± e_j` (`‖v‖² = 2`). -/
def isD4Root (v : D4Vec) : Prop :=
  (∑ i : Fin 4, (v i) ^ 2) = 2

/-- Equivalence modulo `2 D₄`: `u - v = 2 y` for some `y ∈ D₄`. -/
def sameD4DoubledCoset (u v : D4Vec) : Prop :=
  ∃ y : D4Vec, isInD4 y ∧ ∀ i : Fin 4, u i - v i = 2 * y i

/-- Helper constructor for explicit 4-component integer vectors. -/
def mkD4 (a b c d : ℤ) : D4Vec :=
  ![a, b, c, d]

/-- Explicit list of all 16 coset representatives of the `b = 2` blocking quotient `D₄ / 2 D₄`:
    the origin (`1` site), `12` nearest-neighbor `D₄` roots (`e_i ± e_j`), and `3` length-2
    `D₄` root sums (`(2,0,0,0)`, `(1,1,1,1)`, `(1,1,1,-1)`). -/
def d4CosetRep (r : Fin 16) : D4Vec :=
  match r.val with
  | 0  => mkD4 0 0 0 0
  | 1  => mkD4 2 0 0 0
  | 2  => mkD4 1 1 0 0
  | 3  => mkD4 1 (-1) 0 0
  | 4  => mkD4 1 0 1 0
  | 5  => mkD4 1 0 (-1) 0
  | 6  => mkD4 1 0 0 1
  | 7  => mkD4 1 0 0 (-1)
  | 8  => mkD4 0 1 1 0
  | 9  => mkD4 0 1 (-1) 0
  | 10 => mkD4 0 1 0 1
  | 11 => mkD4 0 1 0 (-1)
  | 12 => mkD4 0 0 1 1
  | 13 => mkD4 0 0 1 (-1)
  | 14 => mkD4 1 1 1 1
  | 15 => mkD4 1 1 1 (-1)
  | _  => mkD4 0 0 0 0

/-- Explicit `D₄`-root routing paths (length `≤ 2`) from the coarse block center `0` to
    each of the 16 coset representatives of `D₄ / 2 D₄`. -/
def d4CosetPath (r : Fin 16) : List (Fin 16) :=
  match r.val with
  | 0  => []
  | 1  => [⟨2, by omega⟩, ⟨1, by omega⟩]
  | 2  => [⟨2, by omega⟩]
  | 3  => [⟨3, by omega⟩]
  | 4  => [⟨4, by omega⟩]
  | 5  => [⟨5, by omega⟩]
  | 6  => [⟨6, by omega⟩]
  | 7  => [⟨7, by omega⟩]
  | 8  => [⟨8, by omega⟩]
  | 9  => [⟨9, by omega⟩]
  | 10 => [⟨10, by omega⟩]
  | 11 => [⟨11, by omega⟩]
  | 12 => [⟨12, by omega⟩]
  | 13 => [⟨13, by omega⟩]
  | 14 => [⟨2, by omega⟩, ⟨14, by omega⟩]
  | 15 => [⟨2, by omega⟩, ⟨15, by omega⟩]
  | _  => []

/-- Predicate checking that every consecutive step along a path of `Fin 16` coset vertices starting
    at `u` traverses a `D₄` root vector `d4CosetRep w - d4CosetRep u`. -/
def isD4RootStepPath : Fin 16 → List (Fin 16) → Prop
  | _, [] => True
  | u, w :: rest => isD4Root (fun i => d4CosetRep w i - d4CosetRep u i) ∧ isD4RootStepPath w rest

/-- Concrete `b = 2` `D₄` Balaban block-averaging kernel over any finite coarse lattice `C`, with
    fine lattice `C × Fin 16` representing the 16-site `D₄ / 2 D₄` blocks routed along `d4CosetPath`. -/
def d4BlockKernel (C : Type*) [Fintype C] [DecidableEq C] :
    BlockAveragingKernel (C × Fin 16) C where
  blockOf p := p.1
  center y := (y, 0)
  center_in_block _ := rfl
  pathFromCenter p := (d4CosetPath p.2).map fun r => (p.1, r)
  pathFromCenter_end p := by
    rcases p with ⟨y, r⟩
    fin_cases r <;> rfl

private lemma d4CosetRep_in_D4 (r : Fin 16) : isInD4 (d4CosetRep r) := by
  fin_cases r <;> (simp [isInD4, d4CosetRep, mkD4, Fin.sum_univ_four]; try exact ⟨2, rfl⟩)

private lemma d4CosetPath_root_steps (r : Fin 16) :
    isD4RootStepPath 0 (d4CosetPath r) ∧ (d4CosetPath r).length ≤ 2 := by
  fin_cases r <;>
    simp [isD4RootStepPath, isD4Root, d4CosetPath, d4CosetRep, mkD4, Fin.sum_univ_four]

private def d4CosetTag (v : D4Vec) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (v 0 % 2, v 1 % 2, v 2 % 2, v 3 % 2, (v 0 + v 1 + v 2 + v 3) % 4)

private lemma d4CosetTag_eq_of_same_coset {u v : D4Vec} (h : sameD4DoubledCoset u v) :
    d4CosetTag u = d4CosetTag v := by
  rcases h with ⟨y, ⟨m, hm⟩, hyEq⟩
  have h0 := hyEq 0
  have h1 := hyEq 1
  have h2 := hyEq 2
  have h3 := hyEq 3
  have hSum : y 0 + y 1 + y 2 + y 3 = m + m := by
    simpa [Fin.sum_univ_four] using hm
  dsimp only [d4CosetTag]
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma d4CosetTag_rep_injective :
    ∀ r₁ r₂ : Fin 16, d4CosetTag (d4CosetRep r₁) = d4CosetTag (d4CosetRep r₂) → r₁ = r₂ := by
  decide

private lemma d4CosetRep_distinct (r₁ r₂ : Fin 16) (hne : r₁ ≠ r₂) :
    ¬ sameD4DoubledCoset (d4CosetRep r₁) (d4CosetRep r₂) :=
  fun hSame => hne (d4CosetTag_rep_injective r₁ r₂ (d4CosetTag_eq_of_same_coset hSame))

private lemma sameD4DoubledCoset_of_tag_eq {u v : D4Vec} (h : d4CosetTag u = d4CosetTag v) :
    sameD4DoubledCoset u v := by
  dsimp only [d4CosetTag] at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨h0, h1, h2, h3, hS⟩
  refine ⟨mkD4 ((u 0 - v 0) / 2) ((u 1 - v 1) / 2) ((u 2 - v 2) / 2) ((u 3 - v 3) / 2), ?_, ?_⟩
  · refine ⟨((u 0 - v 0) / 2 + (u 1 - v 1) / 2 + (u 2 - v 2) / 2 + (u 3 - v 3) / 2) / 2, ?_⟩
    rw [Fin.sum_univ_four]
    change (u 0 - v 0) / 2 + (u 1 - v 1) / 2 + (u 2 - v 2) / 2 + (u 3 - v 3) / 2 = _ + _
    omega
  · intro i
    fin_cases i <;> simp [mkD4] <;> omega

private lemma d4CosetTag_surjective_fin :
    ∀ (b0 b1 b2 b3 s2 : Fin 2), (b0.val + b1.val + b2.val + b3.val) % 2 = 0 →
      ∃ r : Fin 16, d4CosetTag (d4CosetRep r) =
        ((b0.val : ℤ), (b1.val : ℤ), (b2.val : ℤ), (b3.val : ℤ), 2 * (s2.val : ℤ)) := by
  decide

private lemma d4CosetRep_complete (v : D4Vec) (hv : isInD4 v) :
    ∃ r : Fin 16, sameD4DoubledCoset v (d4CosetRep r) := by
  rcases hv with ⟨m, hm⟩
  have hSum : v 0 + v 1 + v 2 + v 3 = m + m := by
    simpa [Fin.sum_univ_four] using hm
  let b0 : Fin 2 := ⟨(v 0 % 2).toNat, by omega⟩
  let b1 : Fin 2 := ⟨(v 1 % 2).toNat, by omega⟩
  let b2 : Fin 2 := ⟨(v 2 % 2).toNat, by omega⟩
  let b3 : Fin 2 := ⟨(v 3 % 2).toNat, by omega⟩
  let s2 : Fin 2 := ⟨((v 0 + v 1 + v 2 + v 3) % 4 / 2).toNat, by omega⟩
  have hParity : (b0.val + b1.val + b2.val + b3.val) % 2 = 0 := by
    dsimp only [b0, b1, b2, b3]
    omega
  rcases d4CosetTag_surjective_fin b0 b1 b2 b3 s2 hParity with ⟨r, hr⟩
  refine ⟨r, sameD4DoubledCoset_of_tag_eq ?_⟩
  rw [hr]
  dsimp only [d4CosetTag, b0, b1, b2, b3, s2]
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma d4BlockKernel_card {C : Type*} [Fintype C] [DecidableEq C] (y : C) :
    ((d4BlockKernel C).blockSites y).card = 16 := by
  have hEq : (d4BlockKernel C).blockSites y = Finset.univ.image (fun r : Fin 16 => (y, r)) := by
    ext ⟨y', r⟩
    simp [BlockAveragingKernel.blockSites, d4BlockKernel, eq_comm]
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h
    exact (Prod.mk.inj h).2

/-- **Theorem 1 (Balaban `D₄` Covariant Block-Averaging, Gauge Equivariance, and Orthogonal
    Block Projection).**

    Scope: Proves for every finite block-averaging kernel `K : BlockAveragingKernel V C`, every
    color rank `N : ℕ`, every unitary link field `U : UnitaryLinkField V N`, every local gauge
    transformation `g : UnitaryGaugeTransform V N`, and all fine/coarse fields `φ, η : V → ℂ^N`,
    `ψ : C → ℂ^N`:
    1. Exact local gauge equivariance of `Q_U`, `Q_U^*`, and `P_U = Q_U^* Q_U`.
    2. Exact norm contractions `‖Q_U φ‖_{C, |B|} ≤ ‖φ‖_V`, `‖Q_U φ‖_C ≤ ‖φ‖_V`, and
       `‖P_U φ‖_V ≤ ‖φ‖_V`.
    3. Exact reduction to constant block averaging at trivial gauge `U = 1` (preserving
       block-constant fields identically).
    4. Exact adjointness, right-invertibility `Q_U Q_U^* = I`, explicit self-adjointness
       `⟨φ, P_U η⟩ = ⟨P_U φ, η⟩`, positivity `⟨φ, P_U φ⟩ = ‖Q_U φ‖_{C, |B|}² ≥ 0`, idempotence
       `P_U² = P_U`, orthogonality `⟨P_U φ, η - P_U η⟩ = 0`, and Pythagorean norm decomposition
       `‖φ‖² = ‖P_U φ‖² + ‖φ - P_U φ‖²`.
    5. Concrete complete 4D `D₄` `b = 2` coset block realization: all 16 coset representatives of
       `D₄ / 2 D₄` lie in `D₄`, occupy 16 distinct cosets of `2 D₄`, exhaust every element of `D₄`
       modulo `2 D₄`, connect to the coarse center via `D₄` root-step paths of length `≤ 2`, and
       induce uniform block volume `|B_y| = 16` on `d4BlockKernel C`.

    Does not prove: Non-Abelian Balaban small-field gauge-fixing of block-averaged link variables
    `Q_U(U) ∈ U(N)`, Faddeev-Popov determinant bounds for nonlinear covariant averaging of group-valued
    links, or multi-step renormalization-group stability across strong coupling. -/
theorem thm_d4_covariant_block_averaging_and_gauge_equivariance
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (K : BlockAveragingKernel V C) (N : ℕ)
    (U : UnitaryLinkField V N) (g : UnitaryGaugeTransform V N)
    (φ η : V → Fin N → ℂ) (ψ : C → Fin N → ℂ) :
    (covariantBlockAvg K (gaugeTransformUnitaryLink g U) (gaugeActField g φ) =
        gaugeActField (coarseGaugeTransform K g) (covariantBlockAvg K U φ) ∧
      covariantBlockAdjoint K (gaugeTransformUnitaryLink g U)
          (gaugeActField (coarseGaugeTransform K g) ψ) =
        gaugeActField g (covariantBlockAdjoint K U ψ) ∧
      covariantBlockProj K (gaugeTransformUnitaryLink g U) (gaugeActField g φ) =
        gaugeActField g (covariantBlockProj K U φ)) ∧
    (weightedFieldNorm K.blockCard (covariantBlockAvg K U φ) ≤ fieldNorm φ ∧
      fieldNorm (covariantBlockAvg K U φ) ≤ fieldNorm φ ∧
      fieldNorm (covariantBlockProj K U φ) ≤ fieldNorm φ) ∧
    ((∀ y : C,
        covariantBlockAvg K (trivialUnitaryLinkField V N) φ y =
          (((K.blockCard y)⁻¹ : ℝ) : ℂ) • ∑ x ∈ K.blockSites y, φ x) ∧
      (∀ c : C → Fin N → ℂ,
        covariantBlockAvg K (trivialUnitaryLinkField V N) (fun x => c (K.blockOf x)) = c ∧
        covariantBlockProj K (trivialUnitaryLinkField V N) (fun x => c (K.blockOf x)) =
          fun x => c (K.blockOf x))) ∧
    (weightedFieldInner K.blockCard ψ (covariantBlockAvg K U φ) =
        fieldInner (covariantBlockAdjoint K U ψ) φ ∧
      covariantBlockAvg K U (covariantBlockAdjoint K U ψ) = ψ ∧
      fieldInner φ (covariantBlockProj K U η) =
        weightedFieldInner K.blockCard (covariantBlockAvg K U φ) (covariantBlockAvg K U η) ∧
      fieldInner φ (covariantBlockProj K U η) = fieldInner (covariantBlockProj K U φ) η ∧
      (fieldInner φ (covariantBlockProj K U φ)).re =
        weightedFieldNormSq K.blockCard (covariantBlockAvg K U φ) ∧
      0 ≤ (fieldInner φ (covariantBlockProj K U φ)).re ∧
      covariantBlockProj K U (covariantBlockProj K U φ) = covariantBlockProj K U φ ∧
      fieldInner (covariantBlockProj K U φ) (η - covariantBlockProj K U η) = 0 ∧
      fieldNormSq φ =
        fieldNormSq (covariantBlockProj K U φ) +
          fieldNormSq (φ - covariantBlockProj K U φ)) ∧
    ((∀ r : Fin 16, isInD4 (d4CosetRep r)) ∧
      (∀ r₁ r₂ : Fin 16, r₁ ≠ r₂ → ¬ sameD4DoubledCoset (d4CosetRep r₁) (d4CosetRep r₂)) ∧
      (∀ v : D4Vec, isInD4 v → ∃ r : Fin 16, sameD4DoubledCoset v (d4CosetRep r)) ∧
      (∀ r : Fin 16, isD4RootStepPath 0 (d4CosetPath r) ∧ (d4CosetPath r).length ≤ 2) ∧
      (∀ y : C, ((d4BlockKernel C).blockSites y).card = 16)) := by
  have hAvgEq := covariantBlockAvg_gaugeEquiv K g U φ
  have hAdjEq := covariantBlockAdjoint_gaugeEquiv K g U ψ
  have hProjEq :
      covariantBlockProj K (gaugeTransformUnitaryLink g U) (gaugeActField g φ) =
        gaugeActField g (covariantBlockProj K U φ) := by
    unfold covariantBlockProj
    rw [hAvgEq, covariantBlockAdjoint_gaugeEquiv]
  have hWLeSq := covariantBlockAvg_weightedNormSq_le K U φ
  have hWLe : weightedFieldNorm K.blockCard (covariantBlockAvg K U φ) ≤ fieldNorm φ :=
    Real.sqrt_le_sqrt hWLeSq
  have hUnwLeSq : fieldNormSq (covariantBlockAvg K U φ) ≤
      weightedFieldNormSq K.blockCard (covariantBlockAvg K U φ) := by
    unfold fieldNormSq weightedFieldNormSq
    refine Finset.sum_le_sum fun y _ => ?_
    calc
      fiberNormSq (covariantBlockAvg K U φ y)
          = 1 * fiberNormSq (covariantBlockAvg K U φ y) := (one_mul _).symm
      _ ≤ K.blockCard y * fiberNormSq (covariantBlockAvg K U φ y) :=
          mul_le_mul_of_nonneg_right (blockCard_ge_one K y) (fiberNormSq_nonneg _)
  have hUnwLe : fieldNorm (covariantBlockAvg K U φ) ≤ fieldNorm φ :=
    Real.sqrt_le_sqrt (hUnwLeSq.trans hWLeSq)
  have hAdjInner := covariantBlockAvg_adjoint_inner K U ψ φ
  have hRightInv := covariantBlockAvg_comp_adjoint K U ψ
  have hProjInner : ∀ φ₁ φ₂ : V → Fin N → ℂ,
      fieldInner φ₁ (covariantBlockProj K U φ₂) =
        weightedFieldInner K.blockCard (covariantBlockAvg K U φ₁) (covariantBlockAvg K U φ₂) := by
    intro φ₁ φ₂
    unfold covariantBlockProj
    rw [fieldInner_conj_symm, ← covariantBlockAvg_adjoint_inner]
    unfold weightedFieldInner
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← fiberInner_conj_symm]
  have hProjSelfRe :
      (fieldInner φ (covariantBlockProj K U φ)).re =
        weightedFieldNormSq K.blockCard (covariantBlockAvg K U φ) := by
    rw [hProjInner φ φ, weightedFieldInner_self, Complex.ofReal_re]
  have hProjPos : 0 ≤ (fieldInner φ (covariantBlockProj K U φ)).re := by
    rw [hProjSelfRe]
    exact weightedFieldNormSq_nonneg (fun y => (blockCard_pos K y).le) _
  have hProjIdem :
      covariantBlockProj K U (covariantBlockProj K U φ) = covariantBlockProj K U φ := by
    unfold covariantBlockProj
    rw [covariantBlockAvg_comp_adjoint]
  have hProjNormSq :
      fieldNormSq (covariantBlockProj K U φ) =
        weightedFieldNormSq K.blockCard (covariantBlockAvg K U φ) := by
    rw [← fieldInner_self_re]
    have hId : fieldInner (covariantBlockProj K U φ) (covariantBlockProj K U φ) =
        fieldInner (covariantBlockProj K U φ) (covariantBlockProj K U (covariantBlockProj K U φ)) := by
      rw [hProjIdem]
    rw [hId, hProjInner]
    unfold covariantBlockProj
    rw [covariantBlockAvg_comp_adjoint, weightedFieldInner_self, Complex.ofReal_re]
  have hProjNormLe : fieldNorm (covariantBlockProj K U φ) ≤ fieldNorm φ := by
    unfold fieldNorm
    rw [hProjNormSq]
    exact Real.sqrt_le_sqrt hWLeSq
  have hOrth : fieldInner (covariantBlockProj K U φ) (η - covariantBlockProj K U η) = 0 := by
    rw [fieldInner_sub_right]
    have h1 : fieldInner (covariantBlockProj K U φ) (covariantBlockProj K U η) =
        fieldInner (covariantBlockProj K U φ) η := by
      rw [hProjInner]
      unfold covariantBlockProj
      rw [covariantBlockAvg_comp_adjoint, covariantBlockAvg_adjoint_inner]
    rw [h1, sub_self]
  have hPyth :
      fieldNormSq φ =
        fieldNormSq (covariantBlockProj K U φ) +
          fieldNormSq (φ - covariantBlockProj K U φ) := by
    have hSplit : φ = covariantBlockProj K U φ + (φ - covariantBlockProj K U φ) := by
      ext x a
      simp
    have hInnerSplit :
        fieldInner φ φ =
          fieldInner (covariantBlockProj K U φ) (covariantBlockProj K U φ) +
            fieldInner (covariantBlockProj K U φ) (φ - covariantBlockProj K U φ) +
            fieldInner (φ - covariantBlockProj K U φ) (covariantBlockProj K U φ) +
            fieldInner (φ - covariantBlockProj K U φ) (φ - covariantBlockProj K U φ) := by
      conv_lhs => rw [hSplit]
      rw [fieldInner_add_left, fieldInner_add_right, fieldInner_add_right]
      ring
    have hOrthSelf : fieldInner (covariantBlockProj K U φ) (φ - covariantBlockProj K U φ) = 0 := by
      rw [fieldInner_sub_right]
      have h1 : fieldInner (covariantBlockProj K U φ) (covariantBlockProj K U φ) =
          fieldInner (covariantBlockProj K U φ) φ := by
        rw [hProjInner]
        unfold covariantBlockProj
        rw [covariantBlockAvg_comp_adjoint, covariantBlockAvg_adjoint_inner]
      rw [h1, sub_self]
    have hOrthSymm : fieldInner (φ - covariantBlockProj K U φ) (covariantBlockProj K U φ) = 0 := by
      rw [fieldInner_conj_symm, hOrthSelf, map_zero]
    rw [hOrthSelf, hOrthSymm, add_zero, add_zero] at hInnerSplit
    have hRe := congrArg Complex.re hInnerSplit
    simpa [fieldInner_self_re] using hRe
  have hTrivAvgAll : ∀ (f : V → Fin N → ℂ) (y : C),
      covariantBlockAvg K (trivialUnitaryLinkField V N) f y =
        (((K.blockCard y)⁻¹ : ℝ) : ℂ) • ∑ x ∈ K.blockSites y, f x := by
    intro f y
    unfold covariantBlockAvg
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pathTransport_trivial]
    simp
  have hTrivConst : ∀ c : C → Fin N → ℂ,
      covariantBlockAvg K (trivialUnitaryLinkField V N) (fun x => c (K.blockOf x)) = c ∧
      covariantBlockProj K (trivialUnitaryLinkField V N) (fun x => c (K.blockOf x)) =
        fun x => c (K.blockOf x) := by
    intro c
    have hAvgC : covariantBlockAvg K (trivialUnitaryLinkField V N)
        (fun x => c (K.blockOf x)) = c := by
      ext y a
      rw [hTrivAvgAll]
      have hSum : ∑ x ∈ K.blockSites y, c (K.blockOf x) = (K.blockSites y).card • c y := by
        have hEq : ∀ x ∈ K.blockSites y, c (K.blockOf x) = c y := fun x hx => by
          rw [(Finset.mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl hEq, Finset.sum_const]
      rw [hSum]
      have hCard : (((K.blockCard y)⁻¹ : ℝ) : ℂ) * ((K.blockSites y).card : ℂ) = 1 := by
        unfold BlockAveragingKernel.blockCard
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀]
        · simp
        · exact_mod_cast (blockSites_card_pos K y).ne'
      rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, nsmul_eq_mul, ← mul_assoc, hCard, one_mul]
    refine ⟨hAvgC, ?_⟩
    unfold covariantBlockProj
    rw [hAvgC]
    ext x a
    unfold covariantBlockAdjoint
    rw [pathTransport_trivial, inv_one]
    simp
  have hProjSelfAdj :
      fieldInner φ (covariantBlockProj K U η) = fieldInner (covariantBlockProj K U φ) η := by
    rw [hProjInner φ η]
    unfold covariantBlockProj
    rw [covariantBlockAvg_adjoint_inner]
  exact ⟨⟨hAvgEq, hAdjEq, hProjEq⟩, ⟨hWLe, hUnwLe, hProjNormLe⟩, ⟨hTrivAvgAll φ, hTrivConst⟩,
    ⟨hAdjInner, hRightInv, hProjInner φ η, hProjSelfAdj, hProjSelfRe, hProjPos, hProjIdem,
      hOrth, hPyth⟩,
    ⟨d4CosetRep_in_D4, d4CosetRep_distinct, d4CosetRep_complete, d4CosetPath_root_steps,
      d4BlockKernel_card⟩⟩

/-! ## Section 2: Combes-Thomas Covariant Laplacian Exponential Green Decay -/

/-- A finite symmetric non-negatively weighted lattice graph with explicit maximum weighted degree
    bound `maxDegree`. -/
structure WeightedLatticeGraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Non-negative symmetric edge conductance/weight `w(x, y)`. -/
  weight : V → V → ℝ
  /-- Edge weights are non-negative. -/
  weight_nonneg : ∀ x y : V, 0 ≤ weight x y
  /-- Edge weights are symmetric. -/
  weight_symm : ∀ x y : V, weight x y = weight y x
  /-- Uniform upper bound `Δ_max` on vertex weighted degree. -/
  maxDegree : ℝ
  /-- Non-negativity of `Δ_max`. -/
  maxDegree_nonneg : 0 ≤ maxDegree
  /-- Weighted degree bound at every vertex `x : V`. -/
  degree_le : ∀ x : V, ∑ y : V, weight x y ≤ maxDegree

/-- A graph-edge `1`-Lipschitz distance function `d : V → V → ℝ` on a weighted graph `G`. -/
structure GraphLipschitzDistance {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedLatticeGraph V) where
  /-- Distance `d(x, y)` between lattice sites. -/
  dist : V → V → ℝ
  /-- Zero self-distance `d(x, x) = 0`. -/
  dist_self : ∀ x : V, dist x x = 0
  /-- Non-negativity `0 ≤ d(x, y)`. -/
  dist_nonneg : ∀ x y : V, 0 ≤ dist x y
  /-- Every positive-weight graph edge changes distance to any target `z` by at most `1`. -/
  edge_lip : ∀ x y z : V, 0 < G.weight x y → |dist x z - dist y z| ≤ 1

/-- Reversibility (orientation anti-symmetry) of a unitary link field: `U(y, x) = U(x, y)⁻¹`. -/
def ReversibleUnitaryLinkField {V : Type*} {N : ℕ} (U : UnitaryLinkField V N) : Prop :=
  ∀ x y : V, U y x = (U x y)⁻¹

/-- Gauge-covariant graph Laplacian `(-Δ_U)` acting on lattice fields `V → ℂ^N`:
    `((-Δ_U) φ)(x) = ∑_y w(x, y) (φ(x) - U(x, y) φ(y))`. -/
def covariantLaplacian {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N) :
    (V → Fin N → ℂ) →ₗ[ℂ] (V → Fin N → ℂ) where
  toFun φ x :=
    ∑ y : V, (G.weight x y : ℂ) • (φ x - (U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)
  map_add' φ ψ := by
    ext x a
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.mulVec_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  map_smul' c φ := by
    ext x a
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.mulVec_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- Massive gauge-covariant elliptic operator `H_U = -Δ_U + m² I` on `V → ℂ^N`. -/
def covariantMassiveOp {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N) (mSq : ℝ) :
    (V → Fin N → ℂ) →ₗ[ℂ] (V → Fin N → ℂ) :=
  covariantLaplacian G U + (mSq : ℂ) • LinearMap.id

/-- Explicit gauge-uniform positive Combes-Thomas decay rate
    `α(m², Δ_max) = log(1 + m² / (2 (Δ_max + 1))) > 0`. -/
def combesThomasRate (mSq maxDegree : ℝ) : ℝ :=
  Real.log (1 + mSq / (2 * (maxDegree + 1)))

/-- Localized point source `δ_{y, v} : V → ℂ^N` supported at site `y` with color vector `v`. -/
def pointSource {V : Type*} [DecidableEq V] {N : ℕ} (y : V) (v : Fin N → ℂ) :
    V → Fin N → ℂ :=
  fun x => if x = y then v else 0

private lemma covariantLaplacian_hermitian {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N)
    (hU : ReversibleUnitaryLinkField U) (φ ψ : V → Fin N → ℂ) :
    fieldInner φ (covariantLaplacian G U ψ) = fieldInner (covariantLaplacian G U φ) ψ := by
  unfold fieldInner
  have hExpandL :
      ∑ x : V, fiberInner (φ x) (covariantLaplacian G U ψ x) =
        ∑ x : V, ∑ y : V, (G.weight x y : ℂ) * fiberInner (φ x) (ψ x) -
          ∑ x : V, ∑ y : V, (G.weight x y : ℂ) *
            fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ ψ y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [covariantLaplacian, LinearMap.coe_mk, AddHom.coe_mk]
    rw [fiberInner_sum_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [fiberInner_smul_right, fiberInner_sub_right, mul_sub]
  have hExpandR :
      ∑ x : V, fiberInner (covariantLaplacian G U φ x) (ψ x) =
        ∑ x : V, ∑ y : V, (G.weight x y : ℂ) * fiberInner (φ x) (ψ x) -
          ∑ x : V, ∑ y : V, (G.weight x y : ℂ) *
            fiberInner ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) (ψ x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [fiberInner_conj_symm]
    simp only [covariantLaplacian, LinearMap.coe_mk, AddHom.coe_mk]
    rw [fiberInner_sum_right, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [fiberInner_smul_right, fiberInner_sub_right, map_mul, Complex.conj_ofReal, map_sub,
      ← fiberInner_conj_symm, ← fiberInner_conj_symm, mul_sub]
  rw [hExpandL, hExpandR]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [G.weight_symm y x, fiberInner_mulVec_adjoint]
  have hRev : ((U x y : Matrix (Fin N) (Fin N) ℂ)ᴴ) = (U y x : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hU x y, unitary_coe_inv_eq_conjTranspose]
  rw [hRev]

private lemma covariantLaplacian_dirichlet_form {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N)
    (_hU : ReversibleUnitaryLinkField U) (φ : V → Fin N → ℂ) :
    (fieldInner φ (covariantLaplacian G U φ)).re =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        G.weight x y * fiberNormSq (φ x - (U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) := by
  have hMain :
      (fieldInner φ (covariantLaplacian G U φ)).re =
        ∑ x : V, ∑ y : V, G.weight x y * fiberNormSq (φ x) -
          ∑ x : V, ∑ y : V, G.weight x y *
            (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re := by
    unfold fieldInner
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [covariantLaplacian, LinearMap.coe_mk, AddHom.coe_mk]
    rw [fiberInner_sum_right, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [fiberInner_smul_right, fiberInner_sub_right, mul_sub]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      fiberInner_self_re, zero_mul, sub_zero]
  have hSwapDiag :
      ∑ x : V, ∑ y : V, G.weight x y * fiberNormSq ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) =
        ∑ x : V, ∑ y : V, G.weight x y * fiberNormSq (φ x) := by
    have hUnit : ∀ x y : V,
        G.weight x y * fiberNormSq ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) =
          G.weight x y * fiberNormSq (φ y) := fun x y => by rw [fiberNormSq_unitary]
    simp_rw [hUnit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [G.weight_symm y x]
  have hExpandDir :
      ∑ x : V, ∑ y : V,
          G.weight x y * fiberNormSq (φ x - (U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) =
        2 * (∑ x : V, ∑ y : V, G.weight x y * fiberNormSq (φ x) -
          ∑ x : V, ∑ y : V, G.weight x y *
            (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re) := by
    have hStep :
        ∑ x : V, ∑ y : V,
            G.weight x y * fiberNormSq (φ x - (U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) =
          (∑ x : V, ∑ y : V, G.weight x y * fiberNormSq (φ x)) +
            (∑ x : V, ∑ y : V,
              G.weight x y * fiberNormSq ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)) -
            2 * ∑ x : V, ∑ y : V, G.weight x y *
              (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re := by
      simp_rw [fiberNormSq_sub_expand, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      have hTwo :
          ∑ x : V, ∑ y : V,
              G.weight x y *
                (2 * (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re) =
            2 * ∑ x : V, ∑ y : V,
              G.weight x y * (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hTwo]
    rw [hStep, hSwapDiag]
    ring
  rw [hMain, hExpandDir]
  ring

private lemma covariantMassiveOp_coercive {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N)
    (hU : ReversibleUnitaryLinkField U) (mSq : ℝ) (φ : V → Fin N → ℂ) :
    mSq * fieldNormSq φ ≤ (fieldInner φ (covariantMassiveOp G U mSq φ)).re := by
  have hSplit :
      fieldInner φ (covariantMassiveOp G U mSq φ) =
        fieldInner φ (covariantLaplacian G U φ) + (mSq : ℂ) * fieldInner φ φ := by
    simp only [covariantMassiveOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [fieldInner_add_right, fieldInner_smul_right]
  rw [hSplit, Complex.add_re, covariantLaplacian_dirichlet_form G U hU φ]
  have hMassRe : ((mSq : ℂ) * fieldInner φ φ).re = mSq * fieldNormSq φ := by
    rw [fieldInner_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hMassRe]
  have hDirNonneg :
      0 ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        G.weight x y * fiberNormSq (φ x - (U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
    exact mul_nonneg (G.weight_nonneg x y) (fiberNormSq_nonneg _)
  linarith

private lemma covariantMassiveOp_bijective {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N)
    (hU : ReversibleUnitaryLinkField U) {mSq : ℝ} (hm : 0 < mSq) :
    Function.Bijective (covariantMassiveOp G U mSq) := by
  have hInj : Function.Injective (covariantMassiveOp G U mSq) := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    have hCoer := covariantMassiveOp_coercive G U hU mSq φ
    rw [hφ] at hCoer
    have hZero : fieldInner φ (0 : V → Fin N → ℂ) = 0 := by
      simp [fieldInner, fiberInner]
    rw [hZero, Complex.zero_re] at hCoer
    have hNorm0 : fieldNormSq φ = 0 := by
      nlinarith [fieldNormSq_nonneg φ]
    exact (fieldNormSq_eq_zero_iff φ).mp hNorm0
  exact ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩

/-- Linear equivalence induced by the strictly coercive elliptic operator `(-Δ_U + m²)` on a finite
    weighted lattice graph. -/
def covariantMassiveEquiv {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N)
    (hU : ReversibleUnitaryLinkField U) {mSq : ℝ} (hm : 0 < mSq) :
    (V → Fin N → ℂ) ≃ₗ[ℂ] (V → Fin N → ℂ) :=
  LinearEquiv.ofBijective (covariantMassiveOp G U mSq)
    (by exact covariantMassiveOp_bijective G U hU hm)

/-- Exact Green operator `G_U = (-Δ_U + m²)⁻¹ : (V → ℂ^N) →ₗ[ℂ] (V → ℂ^N)`. -/
def covariantGreenOp {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N)
    (hU : ReversibleUnitaryLinkField U) {mSq : ℝ} (hm : 0 < mSq) :
    (V → Fin N → ℂ) →ₗ[ℂ] (V → Fin N → ℂ) :=
  (covariantMassiveEquiv G U hU hm).symm.toLinearMap

/-- Color-matrix Green block `G_U(x, y) ∈ M_N(ℂ)` satisfying
    `G_U(x, y) *ᵥ v = (G_U (δ_{y, v})) x`. -/
def covariantGreenBlock {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N)
    (hU : ReversibleUnitaryLinkField U) {mSq : ℝ} (hm : 0 < mSq)
    (x y : V) : Matrix (Fin N) (Fin N) ℂ :=
  fun a b => covariantGreenOp G U hU hm (pointSource y (Pi.single b (1 : ℂ))) x a

private lemma covariantGreenBlock_mulVec {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N)
    (hU : ReversibleUnitaryLinkField U) {mSq : ℝ} (hm : 0 < mSq)
    (x y : V) (v : Fin N → ℂ) :
    covariantGreenBlock G U hU hm x y *ᵥ v =
      covariantGreenOp G U hU hm (pointSource y v) x := by
  have hDecomp : pointSource y v = ∑ b : Fin N, v b • pointSource y (Pi.single b (1 : ℂ)) := by
    ext z a
    by_cases hz : z = y
    · subst hz
      simp only [pointSource, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp [Pi.single_eq_of_ne (Ne.symm hba)]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    · simp [pointSource, hz]
  rw [hDecomp, map_sum]
  ext a
  simp only [Matrix.mulVec, dotProduct, covariantGreenBlock, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma gaugeTransform_reversible {V : Type*} {N : ℕ}
    (g : UnitaryGaugeTransform V N) (U : UnitaryLinkField V N)
    (hU : ReversibleUnitaryLinkField U) :
    ReversibleUnitaryLinkField (gaugeTransformUnitaryLink g U) := by
  intro x y
  unfold gaugeTransformUnitaryLink
  rw [hU x y]
  group

private lemma covariantMassiveOp_gaugeEquiv {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (g : UnitaryGaugeTransform V N)
    (U : UnitaryLinkField V N) (mSq : ℝ) (φ : V → Fin N → ℂ) :
    covariantMassiveOp G (gaugeTransformUnitaryLink g U) mSq (gaugeActField g φ) =
      gaugeActField g (covariantMassiveOp G U mSq φ) := by
  ext x a
  simp only [covariantMassiveOp, covariantLaplacian, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    gaugeActField]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hSum :
      (g x : Matrix (Fin N) (Fin N) ℂ) *ᵥ
        ∑ y : V, (G.weight x y : ℂ) • (φ x - (U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) =
      ∑ y : V, (G.weight x y : ℂ) •
        ((g x : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x -
          ((gaugeTransformUnitaryLink g U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ
            ((g y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y))) := by
    have hMap := map_sum (Matrix.mulVecLin (g x : Matrix (Fin N) (Fin N) ℂ))
      (fun y => (G.weight x y : ℂ) • (φ x - (U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y))
      Finset.univ
    simp only [Matrix.mulVecLin_apply] at hMap
    refine hMap.trans (Finset.sum_congr rfl fun y _ => ?_)
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub]
    congr 2
    unfold gaugeTransformUnitaryLink
    simp only [Submonoid.coe_mul, Matrix.mulVec_mulVec]
    have hCancel :
        ((g y)⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) * (g y : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      rw [unitary_coe_inv_eq_conjTranspose, unitary_conjTranspose_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hCancel, Matrix.mul_one]
  simp only [Pi.add_apply, Pi.smul_apply, hSum]

private lemma cosh_sub_one_monotone_abs {α t : ℝ} (hα : 0 ≤ α) (ht : |t| ≤ 1) :
    Real.cosh (α * t) - 1 ≤ Real.cosh α - 1 := by
  have hAbsLe : |α * t| ≤ α := by
    rw [abs_mul, abs_of_nonneg hα]
    calc
      α * |t| ≤ α * 1 := mul_le_mul_of_nonneg_left ht hα
      _ = α := mul_one α
  have hExp1 : Real.exp (α * t) + Real.exp (-(α * t)) ≤ Real.exp α + Real.exp (-α) := by
    have hGe : 0 ≤ (Real.exp α - Real.exp (α * t)) * (1 - Real.exp (-(α + α * t))) := by
      have h1 : α * t ≤ α := (le_abs_self _).trans hAbsLe
      have h2 : -(α + α * t) ≤ 0 := by
        have := neg_le_of_abs_le hAbsLe
        linarith
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h1))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr h2))
    have hExpand :
        (Real.exp α - Real.exp (α * t)) * (1 - Real.exp (-(α + α * t))) =
          Real.exp α + Real.exp (-α) - (Real.exp (α * t) + Real.exp (-(α * t))) := by
      have hA : Real.exp α * Real.exp (-(α + α * t)) = Real.exp (-(α * t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hB : Real.exp (α * t) * Real.exp (-(α + α * t)) = Real.exp (-α) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith [show (Real.exp α - Real.exp (α * t)) * (1 - Real.exp (-(α + α * t))) =
        Real.exp α - Real.exp α * Real.exp (-(α + α * t)) - Real.exp (α * t) +
          Real.exp (α * t) * Real.exp (-(α + α * t)) by ring]
    linarith
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith

private lemma cosh_sub_one_nonneg (x : ℝ) : 0 ≤ Real.cosh x - 1 := by
  rw [Real.cosh_eq]
  have hSq : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
  have hId : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 =
      Real.exp x + Real.exp (-x) - 2 := by
    have h1 : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    linarith [show (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 =
      Real.exp (x / 2) ^ 2 - 2 * (Real.exp (x / 2) * Real.exp (-(x / 2))) +
        Real.exp (-(x / 2)) ^ 2 by ring]
  linarith

private lemma combesThomasRate_pos {mSq maxDegree : ℝ}
    (hm : 0 < mSq) (hΔ : 0 ≤ maxDegree) :
    0 < combesThomasRate mSq maxDegree := by
  unfold combesThomasRate
  refine Real.log_pos ?_
  have hDen : 0 < 2 * (maxDegree + 1) := by linarith
  have hFrac : 0 < mSq / (2 * (maxDegree + 1)) := div_pos hm hDen
  linarith

private lemma combesThomasRate_cosh_bound {mSq maxDegree : ℝ}
    (hm : 0 < mSq) (hΔ : 0 ≤ maxDegree) :
    (Real.cosh (combesThomasRate mSq maxDegree) - 1) * maxDegree ≤ mSq / 2 := by
  set α := combesThomasRate mSq maxDegree
  have hαPos : 0 < α := combesThomasRate_pos hm hΔ
  have hCoshLe : Real.cosh α - 1 ≤ Real.exp α - 1 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-α) ≤ Real.exp α := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hExpVal : Real.exp α = 1 + mSq / (2 * (maxDegree + 1)) := by
    have hArgPos : 0 < 1 + mSq / (2 * (maxDegree + 1)) := by
      have hDen : 0 < 2 * (maxDegree + 1) := by linarith
      have hFrac : 0 < mSq / (2 * (maxDegree + 1)) := div_pos hm hDen
      linarith
    exact Real.exp_log hArgPos
  have hSub : Real.exp α - 1 = mSq / (2 * (maxDegree + 1)) := by linarith
  have hProdLe : (mSq / (2 * (maxDegree + 1))) * maxDegree ≤ mSq / 2 := by
    have hDen : 0 < maxDegree + 1 := by linarith
    have hFracLe : maxDegree / (maxDegree + 1) ≤ 1 := (div_le_one hDen).mpr (by linarith)
    have hRewrite : (mSq / (2 * (maxDegree + 1))) * maxDegree =
        (mSq / 2) * (maxDegree / (maxDegree + 1)) := by
      field_simp [hDen.ne']
    rw [hRewrite]
    calc
      (mSq / 2) * (maxDegree / (maxDegree + 1)) ≤ (mSq / 2) * 1 :=
        mul_le_mul_of_nonneg_left hFracLe (by linarith)
      _ = mSq / 2 := mul_one _
  calc
    (Real.cosh α - 1) * maxDegree ≤ (Real.exp α - 1) * maxDegree :=
      mul_le_mul_of_nonneg_right hCoshLe hΔ
    _ = (mSq / (2 * (maxDegree + 1))) * maxDegree := by rw [hSub]
    _ ≤ mSq / 2 := hProdLe

private lemma combes_thomas_tilted_coercivity {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N)
    (hU : ReversibleUnitaryLinkField U) (D : GraphLipschitzDistance G)
    {mSq α : ℝ} (hα : 0 ≤ α) (hRate : (Real.cosh α - 1) * G.maxDegree ≤ mSq / 2)
    (y₀ : V) (φ : V → Fin N → ℂ) :
    let expMul : ℝ → (V → Fin N → ℂ) → (V → Fin N → ℂ) :=
      fun s ψ x => (Real.exp (s * D.dist x y₀) : ℂ) • ψ x
    (mSq / 2) * fieldNormSq φ ≤
      (fieldInner φ (expMul α (covariantMassiveOp G U mSq (expMul (-α) φ)))).re := by
  intro expMul
  let Wφ : V → Fin N → ℂ := fun x =>
    ∑ y : V, (G.weight x y : ℂ) •
      (((1 - Real.exp (α * (D.dist x y₀ - D.dist y y₀)) : ℝ) : ℂ) •
        ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y))
  have hTiltEq : expMul α (covariantMassiveOp G U mSq (expMul (-α) φ)) =
      covariantMassiveOp G U mSq φ + Wφ := by
    ext x a
    simp only [expMul, Wφ, covariantMassiveOp, covariantLaplacian, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    have hExp1 : (Real.exp (α * D.dist x y₀) : ℂ) * (Real.exp (-α * D.dist x y₀) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      have : α * D.dist x y₀ + -α * D.dist x y₀ = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one]
    have hMass :
        (Real.exp (α * D.dist x y₀) : ℂ) *
            ((mSq : ℂ) * ((Real.exp (-α * D.dist x y₀) : ℂ) * φ x a)) =
          (mSq : ℂ) * φ x a := by
      calc
        (Real.exp (α * D.dist x y₀) : ℂ) *
            ((mSq : ℂ) * ((Real.exp (-α * D.dist x y₀) : ℂ) * φ x a))
            = (mSq : ℂ) * ((Real.exp (α * D.dist x y₀) : ℂ) *
                (Real.exp (-α * D.dist x y₀) : ℂ)) * φ x a := by ring
        _ = (mSq : ℂ) * φ x a := by rw [hExp1, mul_one]
    have hSumEq :
        ∑ y : V, (Real.exp (α * D.dist x y₀) : ℂ) *
            ((G.weight x y : ℂ) *
              ((Real.exp (-α * D.dist x y₀) : ℂ) * φ x a -
                ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ
                  ((Real.exp (-α * D.dist y y₀) : ℂ) • φ y)) a)) =
        (∑ y : V, (G.weight x y : ℂ) *
            (φ x a - ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) a)) +
          ∑ y : V, (G.weight x y : ℂ) *
            (((1 - Real.exp (α * (D.dist x y₀ - D.dist y y₀)) : ℝ) : ℂ) *
              ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hExp2 :
          (Real.exp (α * D.dist x y₀) : ℂ) * (Real.exp (-α * D.dist y y₀) : ℂ) =
            (Real.exp (α * (D.dist x y₀ - D.dist y y₀)) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      calc
        (Real.exp (α * D.dist x y₀) : ℂ) * ((G.weight x y : ℂ) *
            ((Real.exp (-α * D.dist x y₀) : ℂ) * φ x a -
              (Real.exp (-α * D.dist y y₀) : ℂ) * ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) a))
            = (G.weight x y : ℂ) *
                (((Real.exp (α * D.dist x y₀) : ℂ) * (Real.exp (-α * D.dist x y₀) : ℂ)) * φ x a -
                  ((Real.exp (α * D.dist x y₀) : ℂ) * (Real.exp (-α * D.dist y y₀) : ℂ)) *
                    ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) a) := by ring
        _ = (G.weight x y : ℂ) * (φ x a - ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) a) +
              (G.weight x y : ℂ) *
                ((1 - (Real.exp (α * (D.dist x y₀ - D.dist y y₀)) : ℂ)) *
                  ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y) a) := by
            rw [hExp1, hExp2]
            ring
    rw [hSumEq, hMass]
    ring
  rw [hTiltEq, fieldInner_add_right, Complex.add_re]
  have hCoer := covariantMassiveOp_coercive G U hU mSq φ
  have hWRe :
      (fieldInner φ Wφ).re =
        -∑ x : V, ∑ y : V,
          G.weight x y * (Real.cosh (α * (D.dist x y₀ - D.dist y y₀)) - 1) *
            (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re := by
    have h1 :
        (fieldInner φ Wφ).re =
          ∑ x : V, ∑ y : V,
            G.weight x y * (1 - Real.exp (α * (D.dist x y₀ - D.dist y y₀))) *
              (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re := by
      unfold fieldInner Wφ
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [fiberInner_sum_right, Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [fiberInner_smul_right, fiberInner_smul_right, ← mul_assoc, ← Complex.ofReal_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hSwap :
        ∑ x : V, ∑ y : V,
            G.weight x y * (1 - Real.exp (α * (D.dist x y₀ - D.dist y y₀))) *
              (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re =
          ∑ x : V, ∑ y : V,
            G.weight x y * (1 - Real.exp (-(α * (D.dist x y₀ - D.dist y y₀)))) *
              (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [G.weight_symm y x]
      have hNeg : α * (D.dist y y₀ - D.dist x y₀) = -(α * (D.dist x y₀ - D.dist y y₀)) := by ring
      rw [hNeg]
      have hInnerRe :
          (fiberInner (φ y) ((U y x : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ x)).re =
            (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re := by
        rw [fiberInner_mulVec_adjoint]
        have hRev : ((U y x : Matrix (Fin N) (Fin N) ℂ)ᴴ) = (U x y : Matrix (Fin N) (Fin N) ℂ) := by
          rw [hU x y, unitary_coe_inv_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        rw [hRev, fiberInner_conj_symm, Complex.conj_re]
      rw [hInnerRe]
    have hDouble :
        2 * (fieldInner φ Wφ).re =
          -2 * ∑ x : V, ∑ y : V,
            G.weight x y * (Real.cosh (α * (D.dist x y₀ - D.dist y y₀)) - 1) *
              (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re := by
      calc
        2 * (fieldInner φ Wφ).re = (fieldInner φ Wφ).re + (fieldInner φ Wφ).re := by ring
        _ = (∑ x : V, ∑ y : V,
              G.weight x y * (1 - Real.exp (α * (D.dist x y₀ - D.dist y y₀))) *
                (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re) +
            (∑ x : V, ∑ y : V,
              G.weight x y * (1 - Real.exp (-(α * (D.dist x y₀ - D.dist y y₀)))) *
                (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re) := by
          conv_lhs => rw [h1]
          rw [← hSwap]
        _ = ∑ x : V, ∑ y : V,
              G.weight x y *
                (2 - Real.exp (α * (D.dist x y₀ - D.dist y y₀)) -
                  Real.exp (-(α * (D.dist x y₀ - D.dist y y₀)))) *
                (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        _ = -2 * ∑ x : V, ∑ y : V,
              G.weight x y * (Real.cosh (α * (D.dist x y₀ - D.dist y y₀)) - 1) *
                (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Real.cosh_eq]
          ring
    linarith
  have hWBound :
      -(fieldInner φ Wφ).re ≤ (Real.cosh α - 1) * G.maxDegree * fieldNormSq φ := by
    rw [hWRe, neg_neg]
    have hPoint :
        ∑ x : V, ∑ y : V,
            G.weight x y * (Real.cosh (α * (D.dist x y₀ - D.dist y y₀)) - 1) *
              (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re ≤
          ∑ x : V, ∑ y : V,
            G.weight x y * (Real.cosh α - 1) *
              ((1 / 2 : ℝ) * (fiberNormSq (φ x) + fiberNormSq (φ y))) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      rcases eq_or_lt_of_le (G.weight_nonneg x y) with hW0 | hWPos
      · rw [← hW0]
        simp
      · have hCoshNonneg : 0 ≤ Real.cosh (α * (D.dist x y₀ - D.dist y y₀)) - 1 :=
          cosh_sub_one_nonneg _
        have hCoshLe : Real.cosh (α * (D.dist x y₀ - D.dist y y₀)) - 1 ≤ Real.cosh α - 1 :=
          cosh_sub_one_monotone_abs hα (D.edge_lip x y y₀ hWPos)
        have hInnerLe :
            (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re ≤
              (1 / 2 : ℝ) * (fiberNormSq (φ x) + fiberNormSq (φ y)) := by
          have h1 :
              (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re ≤
                ‖fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)‖ :=
            Complex.re_le_norm _
          have h2 :
              ‖fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)‖ ≤
                fiberNorm (φ x) * fiberNorm (φ y) := by
            simpa [fiberNorm_unitary] using
              fiberInner_cauchy_schwarz (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)
          have hAMGM :
              fiberNorm (φ x) * fiberNorm (φ y) ≤
                (1 / 2 : ℝ) * (fiberNormSq (φ x) + fiberNormSq (φ y)) := by
            have hSq : 0 ≤ (fiberNorm (φ x) - fiberNorm (φ y)) ^ 2 := sq_nonneg _
            have hFx := fiberNorm_sq (φ x)
            have hFy := fiberNorm_sq (φ y)
            nlinarith
          exact (h1.trans h2).trans hAMGM
        have hRhsNonneg : 0 ≤ (1 / 2 : ℝ) * (fiberNormSq (φ x) + fiberNormSq (φ y)) :=
          mul_nonneg (by norm_num) (add_nonneg (fiberNormSq_nonneg _) (fiberNormSq_nonneg _))
        calc
          G.weight x y * (Real.cosh (α * (D.dist x y₀ - D.dist y y₀)) - 1) *
              (fiberInner (φ x) ((U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)).re
              ≤ G.weight x y * (Real.cosh (α * (D.dist x y₀ - D.dist y y₀)) - 1) *
                  ((1 / 2 : ℝ) * (fiberNormSq (φ x) + fiberNormSq (φ y))) :=
                mul_le_mul_of_nonneg_left hInnerLe (mul_nonneg hWPos.le hCoshNonneg)
          _ ≤ G.weight x y * (Real.cosh α - 1) *
                  ((1 / 2 : ℝ) * (fiberNormSq (φ x) + fiberNormSq (φ y))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hCoshLe hWPos.le) hRhsNonneg
    have hFactor :
        ∑ x : V, ∑ y : V,
            G.weight x y * (Real.cosh α - 1) *
              ((1 / 2 : ℝ) * (fiberNormSq (φ x) + fiberNormSq (φ y))) =
          (Real.cosh α - 1) * ∑ x : V, (∑ y : V, G.weight x y) * fiberNormSq (φ x) := by
      have hSplitSum :
          ∑ x : V, ∑ y : V,
              G.weight x y * (Real.cosh α - 1) *
                ((1 / 2 : ℝ) * (fiberNormSq (φ x) + fiberNormSq (φ y))) =
            (Real.cosh α - 1) * (1 / 2 : ℝ) *
              ((∑ x : V, ∑ y : V, G.weight x y * fiberNormSq (φ x)) +
                (∑ x : V, ∑ y : V, G.weight x y * fiberNormSq (φ y))) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hSymmPart :
          ∑ x : V, ∑ y : V, G.weight x y * fiberNormSq (φ y) =
            ∑ x : V, ∑ y : V, G.weight x y * fiberNormSq (φ x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [G.weight_symm y x]
      rw [hSplitSum, hSymmPart]
      have hPull :
          ∑ x : V, ∑ y : V, G.weight x y * fiberNormSq (φ x) =
            ∑ x : V, (∑ y : V, G.weight x y) * fiberNormSq (φ x) :=
        Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      rw [hPull]
      ring
    have hDegBound :
        (Real.cosh α - 1) * ∑ x : V, (∑ y : V, G.weight x y) * fiberNormSq (φ x) ≤
          (Real.cosh α - 1) * G.maxDegree * fieldNormSq φ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (cosh_sub_one_nonneg α)
      unfold fieldNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (G.degree_le x) (fiberNormSq_nonneg _)
    exact (hPoint.trans_eq hFactor).trans hDegBound
  have hRateScaled :
      (Real.cosh α - 1) * G.maxDegree * fieldNormSq φ ≤ (mSq / 2) * fieldNormSq φ :=
    mul_le_mul_of_nonneg_right hRate (fieldNormSq_nonneg φ)
  linarith

private lemma combes_thomas_green_decay_of_rate {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (G : WeightedLatticeGraph V) (U : UnitaryLinkField V N)
    (hU : ReversibleUnitaryLinkField U) (D : GraphLipschitzDistance G)
    {mSq α : ℝ} (hm : 0 < mSq) (hα : 0 ≤ α)
    (hRate : (Real.cosh α - 1) * G.maxDegree ≤ mSq / 2)
    (x y : V) (v : Fin N → ℂ) :
    fiberNorm (covariantGreenBlock G U hU hm x y *ᵥ v) ≤
      (2 / mSq) * Real.exp (-α * D.dist x y) * fiberNorm v := by
  let expMul : ℝ → (V → Fin N → ℂ) → (V → Fin N → ℂ) :=
    fun s ψ z => (Real.exp (s * D.dist z y) : ℂ) • ψ z
  let ψ : V → Fin N → ℂ := covariantGreenOp G U hU hm (pointSource y v)
  let φ : V → Fin N → ℂ := expMul α ψ
  have hInv : expMul (-α) φ = ψ := by
    ext z a
    simp only [expMul, φ, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add]
    have hZ : -α * D.dist z y + α * D.dist z y = 0 := by ring
    rw [hZ, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hHψ : covariantMassiveOp G U mSq ψ = pointSource y v :=
    (covariantMassiveEquiv G U hU hm).apply_symm_apply (pointSource y v)
  have hTiltApply :
      expMul α (covariantMassiveOp G U mSq (expMul (-α) φ)) = pointSource y v := by
    rw [hInv, hHψ]
    ext z a
    by_cases hz : z = y
    · subst hz
      simp [expMul, pointSource, D.dist_self]
    · simp [expMul, pointSource, hz]
  have hCoer : (mSq / 2) * fieldNormSq φ ≤
      (fieldInner φ (expMul α (covariantMassiveOp G U mSq (expMul (-α) φ)))).re :=
    combes_thomas_tilted_coercivity G U hU D hα hRate y φ
  rw [hTiltApply] at hCoer
  have hCS : (fieldInner φ (pointSource y v)).re ≤ fieldNorm φ * fieldNorm (pointSource y v) :=
    (Complex.re_le_norm _).trans (fieldInner_cauchy_schwarz φ (pointSource y v))
  have hSrcNormSq : fieldNormSq (pointSource y v) = fiberNormSq v := by
    unfold fieldNormSq
    rw [Finset.sum_eq_single y]
    · simp [pointSource]
    · intro z _ hzy
      simp [pointSource, hzy, fiberNormSq]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  have hSrcNorm : fieldNorm (pointSource y v) = fiberNorm v := by
    unfold fieldNorm fiberNorm
    rw [hSrcNormSq]
  rw [hSrcNorm] at hCS
  have hPhiNormLe : fieldNorm φ ≤ (2 / mSq) * fiberNorm v := by
    rcases eq_or_lt_of_le (fieldNorm_nonneg φ) with h0 | hPos
    · rw [← h0]
      exact mul_nonneg (by positivity) (fiberNorm_nonneg v)
    · have hSq : (mSq / 2) * (fieldNorm φ * fieldNorm φ) ≤ fieldNorm φ * fiberNorm v := by
        have hS := fieldNorm_sq φ
        nlinarith
      have hCancel : (mSq / 2) * fieldNorm φ ≤ fiberNorm v := by
        nlinarith
      have hInvPos : 0 < 2 / mSq := by positivity
      calc
        fieldNorm φ = (2 / mSq) * ((mSq / 2) * fieldNorm φ) := by
          field_simp [hm.ne']
        _ ≤ (2 / mSq) * fiberNorm v := mul_le_mul_of_nonneg_left hCancel hInvPos.le
  have hSiteLe : fiberNorm (φ x) ≤ fieldNorm φ := by
    unfold fiberNorm fieldNorm fieldNormSq
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (f := fun z : V => fiberNormSq (φ z))
      (fun z _ => fiberNormSq_nonneg _) (Finset.mem_univ x)
  have hPhiX : fiberNorm (φ x) = Real.exp (α * D.dist x y) * fiberNorm (ψ x) := by
    unfold fiberNorm φ expMul
    rw [fiberNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  rw [covariantGreenBlock_mulVec]
  have hProd : Real.exp (α * D.dist x y) * fiberNorm (ψ x) ≤ (2 / mSq) * fiberNorm v := by
    rw [← hPhiX]
    exact hSiteLe.trans hPhiNormLe
  have hExpPos : 0 < Real.exp (-α * D.dist x y) := Real.exp_pos _
  have hExpCancel : Real.exp (-α * D.dist x y) * Real.exp (α * D.dist x y) = 1 := by
    rw [← Real.exp_add]
    have : -α * D.dist x y + α * D.dist x y = 0 := by ring
    rw [this, Real.exp_zero]
  calc
    fiberNorm (ψ x)
        = Real.exp (-α * D.dist x y) * (Real.exp (α * D.dist x y) * fiberNorm (ψ x)) := by
          rw [← mul_assoc, hExpCancel, one_mul]
    _ ≤ Real.exp (-α * D.dist x y) * ((2 / mSq) * fiberNorm v) :=
          mul_le_mul_of_nonneg_left hProd hExpPos.le
    _ = (2 / mSq) * Real.exp (-α * D.dist x y) * fiberNorm v := by ring

/-- **Theorem 2 (Combes-Thomas Covariant Laplacian Coercivity, Invertibility, Exponential Green
    Decay, and Gauge Covariance).**

    Scope: On any finite weighted lattice graph `G : WeightedLatticeGraph V` with maximum weighted
    degree `G.maxDegree`, any color rank `N : ℕ`, any reversible unitary link field
    `U : UnitaryLinkField V N` (`U y x = (U x y)⁻¹`), any mass squared `mSq > 0`, and any
    graph-edge `1`-Lipschitz distance `D : GraphLipschitzDistance G`:
    1. Exact Hermiticity, Dirichlet energy identity, and non-negativity of `-Δ_U`.
    2. Strict coercivity `mSq * ‖φ‖² ≤ Re ⟨φ, (-Δ_U + m²) φ⟩`.
    3. Exact two-sided linear invertibility of `H_U = -Δ_U + m²` with Green operator `G_U`
       satisfying `‖G_U φ‖ ≤ mSq⁻¹ ‖φ‖`.
    4. Sharp Combes-Thomas exponential tilt decay
       `‖G_U(x, y) v‖₂ ≤ (2 / m²) exp(-α d(x, y)) ‖v‖₂` for every `α ≥ 0` with
       `(cosh α - 1) Δ_max ≤ m² / 2`, instantiated at the explicit gauge-independent rate
       `α_* = combesThomasRate mSq G.maxDegree > 0` for both operator norm and every matrix entry
       `G_U(x, y) a b`.
    5. Exact local gauge covariance `G_{g U}(x, y) = g(x) G_U(x, y) g(y)ᴴ`.

    Does not prove: Infinite-volume weak-limit uniqueness of `G_U` on non-compact graphs, massless
    (`m² = 0`) algebraic decay bounds, or small-field regularity of the covariant Green function
    under multi-step Balaban gauge fixing in 4D non-Abelian Yang-Mills theory. -/
theorem thm_combes_thomas_covariant_laplacian_exponential_green_decay
    {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedLatticeGraph V)
    (N : ℕ) (U : UnitaryLinkField V N) (hU : ReversibleUnitaryLinkField U)
    (D : GraphLipschitzDistance G) {mSq : ℝ} (hm : 0 < mSq) :
    ((∀ φ ψ : V → Fin N → ℂ,
        fieldInner φ (covariantLaplacian G U ψ) = fieldInner (covariantLaplacian G U φ) ψ) ∧
      (∀ φ : V → Fin N → ℂ,
        (fieldInner φ (covariantLaplacian G U φ)).re =
          (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
            G.weight x y * fiberNormSq (φ x - (U x y : Matrix (Fin N) (Fin N) ℂ) *ᵥ φ y)) ∧
      (∀ φ : V → Fin N → ℂ, 0 ≤ (fieldInner φ (covariantLaplacian G U φ)).re) ∧
      (∀ φ : V → Fin N → ℂ, mSq * fieldNormSq φ ≤ (fieldInner φ (covariantMassiveOp G U mSq φ)).re)) ∧
    ((∀ φ : V → Fin N → ℂ,
        covariantMassiveOp G U mSq (covariantGreenOp G U hU hm φ) = φ ∧
        covariantGreenOp G U hU hm (covariantMassiveOp G U mSq φ) = φ) ∧
      (∀ φ : V → Fin N → ℂ, fieldNorm (covariantGreenOp G U hU hm φ) ≤ (1 / mSq) * fieldNorm φ)) ∧
    (0 < combesThomasRate mSq G.maxDegree ∧
      (∀ α : ℝ, 0 ≤ α → (Real.cosh α - 1) * G.maxDegree ≤ mSq / 2 →
        ∀ (x y : V) (v : Fin N → ℂ),
          fiberNorm (covariantGreenBlock G U hU hm x y *ᵥ v) ≤
            (2 / mSq) * Real.exp (-α * D.dist x y) * fiberNorm v) ∧
      (∀ (x y : V) (v : Fin N → ℂ),
        fiberNorm (covariantGreenBlock G U hU hm x y *ᵥ v) ≤
          (2 / mSq) * Real.exp (-combesThomasRate mSq G.maxDegree * D.dist x y) * fiberNorm v) ∧
      (∀ (x y : V) (a b : Fin N),
        ‖covariantGreenBlock G U hU hm x y a b‖ ≤
          (2 / mSq) * Real.exp (-combesThomasRate mSq G.maxDegree * D.dist x y))) ∧
    (∀ (g : UnitaryGaugeTransform V N) (x y : V),
      covariantGreenBlock G (gaugeTransformUnitaryLink g U)
          (by exact gaugeTransform_reversible g U hU) hm x y =
        (g x : Matrix (Fin N) (Fin N) ℂ) * covariantGreenBlock G U hU hm x y *
          (g y : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
  have hDirNonneg : ∀ φ : V → Fin N → ℂ, 0 ≤ (fieldInner φ (covariantLaplacian G U φ)).re := by
    intro φ
    rw [covariantLaplacian_dirichlet_form G U hU φ]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
    exact mul_nonneg (G.weight_nonneg x y) (fiberNormSq_nonneg _)
  have hInvEq : ∀ φ : V → Fin N → ℂ,
      covariantMassiveOp G U mSq (covariantGreenOp G U hU hm φ) = φ ∧
      covariantGreenOp G U hU hm (covariantMassiveOp G U mSq φ) = φ := by
    intro φ
    exact ⟨(covariantMassiveEquiv G U hU hm).apply_symm_apply φ,
      (covariantMassiveEquiv G U hU hm).symm_apply_apply φ⟩
  have hOpNorm : ∀ φ : V → Fin N → ℂ,
      fieldNorm (covariantGreenOp G U hU hm φ) ≤ (1 / mSq) * fieldNorm φ := by
    intro φ
    set ψ := covariantGreenOp G U hU hm φ
    have hCoer := covariantMassiveOp_coercive G U hU mSq ψ
    rw [(hInvEq φ).1] at hCoer
    have hCS : (fieldInner ψ φ).re ≤ fieldNorm ψ * fieldNorm φ :=
      (Complex.re_le_norm _).trans (fieldInner_cauchy_schwarz ψ φ)
    rcases eq_or_lt_of_le (fieldNorm_nonneg ψ) with h0 | hPos
    · rw [← h0]
      exact mul_nonneg (by positivity) (fieldNorm_nonneg φ)
    · have hSq : mSq * (fieldNorm ψ * fieldNorm ψ) ≤ fieldNorm ψ * fieldNorm φ := by
        have hS := fieldNorm_sq ψ
        nlinarith
      have hCancel : mSq * fieldNorm ψ ≤ fieldNorm φ := by nlinarith
      calc
        fieldNorm ψ = (1 / mSq) * (mSq * fieldNorm ψ) := by field_simp [hm.ne']
        _ ≤ (1 / mSq) * fieldNorm φ := mul_le_mul_of_nonneg_left hCancel (by positivity)
  have hRatePos : 0 < combesThomasRate mSq G.maxDegree :=
    combesThomasRate_pos hm G.maxDegree_nonneg
  have hRateCosh := combesThomasRate_cosh_bound hm G.maxDegree_nonneg
  have hGeneralDecay :
      ∀ α : ℝ, 0 ≤ α → (Real.cosh α - 1) * G.maxDegree ≤ mSq / 2 →
        ∀ (x y : V) (v : Fin N → ℂ),
          fiberNorm (covariantGreenBlock G U hU hm x y *ᵥ v) ≤
            (2 / mSq) * Real.exp (-α * D.dist x y) * fiberNorm v :=
    fun α hα hC x y v => combes_thomas_green_decay_of_rate G U hU D hm hα hC x y v
  have hInstDecay :
      ∀ (x y : V) (v : Fin N → ℂ),
        fiberNorm (covariantGreenBlock G U hU hm x y *ᵥ v) ≤
          (2 / mSq) * Real.exp (-combesThomasRate mSq G.maxDegree * D.dist x y) * fiberNorm v :=
    hGeneralDecay (combesThomasRate mSq G.maxDegree) hRatePos.le hRateCosh
  have hEntryDecay :
      ∀ (x y : V) (a b : Fin N),
        ‖covariantGreenBlock G U hU hm x y a b‖ ≤
          (2 / mSq) * Real.exp (-combesThomasRate mSq G.maxDegree * D.dist x y) := by
    intro x y a b
    let eb : Fin N → ℂ := Pi.single b (1 : ℂ)
    have hEbSq : fiberNormSq eb = 1 := by
      unfold fiberNormSq eb
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb
        simp [Pi.single_eq_of_ne hcb]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    have hEbNorm : fiberNorm eb = 1 := by
      unfold fiberNorm
      rw [hEbSq, Real.sqrt_one]
    have hEntryEq : (covariantGreenBlock G U hU hm x y *ᵥ eb) a =
        covariantGreenBlock G U hU hm x y a b := by
      simp only [Matrix.mulVec, dotProduct, eb]
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb
        simp [Pi.single_eq_of_ne hcb]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    have hCompLe : ‖(covariantGreenBlock G U hU hm x y *ᵥ eb) a‖ ≤
        fiberNorm (covariantGreenBlock G U hU hm x y *ᵥ eb) := by
      unfold fiberNorm fiberNormSq
      calc
        ‖(covariantGreenBlock G U hU hm x y *ᵥ eb) a‖
            = Real.sqrt (‖(covariantGreenBlock G U hU hm x y *ᵥ eb) a‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (∑ c : Fin N, ‖(covariantGreenBlock G U hU hm x y *ᵥ eb) c‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.single_le_sum
            (f := fun c : Fin N => ‖(covariantGreenBlock G U hU hm x y *ᵥ eb) c‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    have hInst := hInstDecay x y eb
    rw [hEbNorm, mul_one] at hInst
    rw [← hEntryEq]
    exact hCompLe.trans hInst
  have hGaugeCov :
      ∀ (g : UnitaryGaugeTransform V N) (x y : V),
        covariantGreenBlock G (gaugeTransformUnitaryLink g U)
            (by exact gaugeTransform_reversible g U hU) hm x y =
          (g x : Matrix (Fin N) (Fin N) ℂ) * covariantGreenBlock G U hU hm x y *
            (g y : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    intro g x y
    have hRevG := gaugeTransform_reversible g U hU
    have hOpCov : ∀ η : V → Fin N → ℂ,
        covariantGreenOp G (gaugeTransformUnitaryLink g U) hRevG hm η =
          gaugeActField g (covariantGreenOp G U hU hm
            (gaugeActField (fun z => (g z)⁻¹) η)) := by
      intro η
      have hInj := (covariantMassiveOp_bijective G (gaugeTransformUnitaryLink g U) hRevG hm).1
      apply hInj
      have hLeft :
          covariantMassiveOp G (gaugeTransformUnitaryLink g U) mSq
            (covariantGreenOp G (gaugeTransformUnitaryLink g U) hRevG hm η) = η :=
        (covariantMassiveEquiv G (gaugeTransformUnitaryLink g U) hRevG hm).apply_symm_apply η
      rw [hLeft, covariantMassiveOp_gaugeEquiv]
      have hRight :
          covariantMassiveOp G U mSq
            (covariantGreenOp G U hU hm (gaugeActField (fun z => (g z)⁻¹) η)) =
            gaugeActField (fun z => (g z)⁻¹) η :=
        (covariantMassiveEquiv G U hU hm).apply_symm_apply _
      rw [hRight]
      ext z a
      simp only [gaugeActField, Matrix.mulVec_mulVec, unitary_coe_inv_eq_conjTranspose,
        unitary_mul_conjTranspose, Matrix.one_mulVec]
    have hMulEq : ∀ v : Fin N → ℂ,
        covariantGreenBlock G (gaugeTransformUnitaryLink g U) hRevG hm x y *ᵥ v =
          ((g x : Matrix (Fin N) (Fin N) ℂ) * covariantGreenBlock G U hU hm x y *
            (g y : Matrix (Fin N) (Fin N) ℂ)ᴴ) *ᵥ v := by
      intro v
      rw [covariantGreenBlock_mulVec, hOpCov]
      have hSrc : gaugeActField (fun z => (g z)⁻¹) (pointSource y v) =
          pointSource y ((g y : Matrix (Fin N) (Fin N) ℂ)ᴴ *ᵥ v) := by
        ext z a
        by_cases hz : z = y
        · subst hz
          simp [gaugeActField, pointSource, Matrix.star_eq_conjTranspose]
        · simp [gaugeActField, pointSource, hz]
      rw [hSrc]
      simp only [gaugeActField]
      rw [← covariantGreenBlock_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    ext a b
    have hCol := congrFun (hMulEq (Pi.single b (1 : ℂ))) a
    simpa [Matrix.mulVec_single, mul_one] using hCol
  exact ⟨⟨covariantLaplacian_hermitian G U hU, covariantLaplacian_dirichlet_form G U hU,
      hDirNonneg, covariantMassiveOp_coercive G U hU mSq⟩,
    ⟨hInvEq, hOpNorm⟩,
    ⟨hRatePos, hGeneralDecay, hInstDecay, hEntryDecay⟩,
    hGaugeCov⟩

/-! ## Section 3: Non-Abelian Small-Field Fluctuation Determinant Bounds -/

/-- Spectral positive square root `H₀^{1/2} = U diag(√λ_j) Uᴴ` of a Hermitian matrix `H₀`. -/
def hermitianSqrt {d : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hH₀.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun j : Fin d => (Real.sqrt (hH₀.eigenvalues j) : ℂ)) *
    (hH₀.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

/-- Spectral inverse square root `H₀^{-1/2} = U diag((√λ_j)⁻¹) Uᴴ` of a Hermitian matrix `H₀`. -/
def hermitianInvSqrt {d : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hH₀.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
    (hH₀.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

/-- Spectral inverse `H₀⁻¹ = U diag(λ_j⁻¹) Uᴴ` of a Hermitian matrix `H₀`. -/
def hermitianInv {d : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hH₀.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun j : Fin d => ((hH₀.eigenvalues j)⁻¹ : ℂ)) *
    (hH₀.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

private lemma hermitian_spectral_decomp {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun j : Fin d => (hX.eigenvalues j : ℂ)) *
      (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  have hS := hX.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hS

private lemma hermitian_quad_form_spectral {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (v : Fin d → ℂ) :
    let c : Fin d → ℂ := (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ v
    fiberInner v (X *ᵥ v) = ∑ j : Fin d, (hX.eigenvalues j : ℂ) * ((‖c j‖ ^ 2 : ℝ) : ℂ) ∧
    (fiberInner v (X *ᵥ v)).re = ∑ j : Fin d, hX.eigenvalues j * ‖c j‖ ^ 2 ∧
    fiberNormSq c = fiberNormSq v := by
  intro c
  set U : Matrix.unitaryGroup (Fin d) ℂ := hX.eigenvectorUnitary
  have hSpec := hermitian_spectral_decomp X hX
  have hNormEq : fiberNormSq c = fiberNormSq v := by
    have hInv : (U⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := rfl
    simpa [c, hInv] using fiberNormSq_unitary U⁻¹ v
  have hInner :
      fiberInner v (X *ᵥ v) = ∑ j : Fin d, (hX.eigenvalues j : ℂ) * ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hSpec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, fiberInner_mulVec_adjoint, ← Matrix.mulVec_mulVec]
    change fiberInner c (Matrix.diagonal (fun j : Fin d => (hX.eigenvalues j : ℂ)) *ᵥ c) = _
    unfold fiberInner
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_diagonal]
    have hMul : starRingEnd ℂ (c j) * ((hX.eigenvalues j : ℂ) * c j) =
        (hX.eigenvalues j : ℂ) * (starRingEnd ℂ (c j) * c j) := by ring
    rw [hMul, Complex.conj_mul', Complex.ofReal_pow]
  have hRe : (fiberInner v (X *ᵥ v)).re = ∑ j : Fin d, hX.eigenvalues j * ‖c j‖ ^ 2 := by
    rw [hInner, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact ⟨hInner, hRe, hNormEq⟩

private lemma hermitian_eigenvalue_eq_quad_form {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (j : Fin d) :
    let v : Fin d → ℂ := (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single j (1 : ℂ)
    fiberNormSq v = 1 ∧ (fiberInner v (X *ᵥ v)).re = hX.eigenvalues j := by
  intro v
  have hSpec := hermitian_quad_form_spectral X hX v
  have hC : (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ v = Pi.single j (1 : ℂ) := by
    simp only [v, Matrix.mulVec_mulVec, unitary_conjTranspose_mul, Matrix.one_mulVec]
  have hNormSingle : fiberNormSq (Pi.single j (1 : ℂ)) = 1 := by
    unfold fiberNormSq
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hNormV : fiberNormSq v = 1 := by
    rw [← hSpec.2.2]
    simpa [hC] using hNormSingle
  have hRe : (fiberInner v (X *ᵥ v)).re = hX.eigenvalues j := by
    rw [hSpec.2.1]
    simp only [hC]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  exact ⟨hNormV, hRe⟩

private lemma hermitian_det_eq_prod_eigenvalues {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) :
    X.det = ∏ j : Fin d, (hX.eigenvalues j : ℂ) := by
  have hSpec := hermitian_spectral_decomp X hX
  conv_lhs => rw [hSpec]
  rw [Matrix.det_mul, Matrix.det_mul,
    mul_comm (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ).det,
    mul_assoc, ← Matrix.det_mul, unitary_mul_conjTranspose, Matrix.det_one, mul_one,
    Matrix.det_diagonal]

private lemma hermitian_trace_re_eq_sum_eigenvalues {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) :
    (X.trace).re = ∑ j : Fin d, hX.eigenvalues j := by
  set U : Matrix.unitaryGroup (Fin d) ℂ := hX.eigenvectorUnitary
  have hSpec := hermitian_spectral_decomp X hX
  have hTr : X.trace = ∑ j : Fin d, (hX.eigenvalues j : ℂ) := by
    conv_lhs => rw [hSpec]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [hTr, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _

private lemma hermitian_frobeniusNormSq_eq_sum_sq_eigenvalues {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) :
    frobeniusNormSq X = ∑ j : Fin d, (hX.eigenvalues j) ^ 2 := by
  set U : Matrix.unitaryGroup (Fin d) ℂ := hX.eigenvectorUnitary
  rw [← frobeniusNormSq_eq_conjTranspose_mul_trace_re, hX.eq]
  have hSpec := hermitian_spectral_decomp X hX
  have hXX : X * X = (U : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun j : Fin d => (hX.eigenvalues j : ℂ) ^ 2) *
      (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    conv_lhs => rw [hSpec]
    calc
      ((U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => (hX.eigenvalues j : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
        ((U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => (hX.eigenvalues j : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
          = (U : Matrix (Fin d) (Fin d) ℂ) *
              Matrix.diagonal (fun j : Fin d => (hX.eigenvalues j : ℂ)) *
              (((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) *
                Matrix.diagonal (fun j : Fin d => (hX.eigenvalues j : ℂ))) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) *
            (Matrix.diagonal (fun j : Fin d => (hX.eigenvalues j : ℂ)) *
              Matrix.diagonal (fun j : Fin d => (hX.eigenvalues j : ℂ))) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
          rw [unitary_conjTranspose_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun j : Fin d => (hX.eigenvalues j : ℂ) ^ 2) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          congr 1
          ext j
          ring
  have hTr : (X * X).trace = ∑ j : Fin d, ((hX.eigenvalues j : ℂ) ^ 2) := by
    rw [hXX, Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul,
      Matrix.one_mul, Matrix.trace_diagonal]
  rw [hTr, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma hermitian_one_add_det_eq_prod {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsHermitian) :
    (1 + B).det = ∏ j : Fin d, ((1 + hB.eigenvalues j : ℝ) : ℂ) := by
  set U : Matrix.unitaryGroup (Fin d) ℂ := hB.eigenvectorUnitary
  have hSpec := hermitian_spectral_decomp B hB
  have hOne : (1 : Matrix (Fin d) (Fin d) ℂ) =
      (U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun _ : Fin d => (1 : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose]
  have hSum : (1 + B) =
      (U : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun j : Fin d => ((1 + hB.eigenvalues j : ℝ) : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    conv_lhs => rw [hOne, hSpec]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hSum, Matrix.det_mul, Matrix.det_mul, mul_comm (U : Matrix (Fin d) (Fin d) ℂ).det,
    mul_assoc, ← Matrix.det_mul, unitary_mul_conjTranspose, Matrix.det_one, mul_one,
    Matrix.det_diagonal]

private lemma hermitianInvSqrt_isHermitian {d : ℕ}
    (H₀ : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian) :
    (hermitianInvSqrt H₀ hH₀).IsHermitian := by
  unfold hermitianInvSqrt Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma hermitianSqrt_mul_self {d : ℕ}
    (H₀ : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian)
    (hPos : ∀ j : Fin d, 0 ≤ hH₀.eigenvalues j) :
    hermitianSqrt H₀ hH₀ * hermitianSqrt H₀ hH₀ = H₀ := by
  set U : Matrix.unitaryGroup (Fin d) ℂ := hH₀.eigenvectorUnitary
  unfold hermitianSqrt
  calc
    ((U : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun j : Fin d => (Real.sqrt (hH₀.eigenvalues j) : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
      ((U : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun j : Fin d => (Real.sqrt (hH₀.eigenvalues j) : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        = (U : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun j : Fin d => (Real.sqrt (hH₀.eigenvalues j) : ℂ)) *
            (((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) *
              Matrix.diagonal (fun j : Fin d => (Real.sqrt (hH₀.eigenvalues j) : ℂ))) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) *
          (Matrix.diagonal (fun j : Fin d => (Real.sqrt (hH₀.eigenvalues j) : ℂ)) *
            Matrix.diagonal (fun j : Fin d => (Real.sqrt (hH₀.eigenvalues j) : ℂ))) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
        rw [unitary_conjTranspose_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => (hH₀.eigenvalues j : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2
        congr 1
        ext j
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hPos j)]
    _ = H₀ := (hermitian_spectral_decomp H₀ hH₀).symm

private lemma hermitianInvSqrt_mul_self {d : ℕ}
    (H₀ : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian)
    (hPos : ∀ j : Fin d, 0 ≤ hH₀.eigenvalues j) :
    hermitianInvSqrt H₀ hH₀ * hermitianInvSqrt H₀ hH₀ = hermitianInv H₀ hH₀ := by
  set U : Matrix.unitaryGroup (Fin d) ℂ := hH₀.eigenvectorUnitary
  unfold hermitianInvSqrt hermitianInv
  calc
    ((U : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
      ((U : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        = (U : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
            (((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) *
              Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ))) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) *
          (Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
            Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ))) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
        rw [unitary_conjTranspose_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => ((hH₀.eigenvalues j)⁻¹ : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2
        congr 1
        ext j
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hPos j),
          Complex.ofReal_inv]

private lemma hermitianInvSqrt_mul_H0_mul_invSqrt {d : ℕ}
    (H₀ : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian)
    (hPos : ∀ j : Fin d, 0 < hH₀.eigenvalues j) :
    hermitianInvSqrt H₀ hH₀ * H₀ * hermitianInvSqrt H₀ hH₀ = 1 := by
  set U : Matrix.unitaryGroup (Fin d) ℂ := hH₀.eigenvectorUnitary
  have hSpec := hermitian_spectral_decomp H₀ hH₀
  unfold hermitianInvSqrt
  conv_lhs =>
    arg 1
    arg 2
    rw [hSpec]
  have hStep :
      ((U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
        ((U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => (hH₀.eigenvalues j : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
        ((U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) =
      (U : Matrix (Fin d) (Fin d) ℂ) *
        (Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
          Matrix.diagonal (fun j : Fin d => (hH₀.eigenvalues j : ℂ)) *
          Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ))) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    calc
      _ = (U : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
            (((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) *
              Matrix.diagonal (fun j : Fin d => (hH₀.eigenvalues j : ℂ))) *
            (((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) *
              Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ))) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
          simp only [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [hStep, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hDiag1 :
      Matrix.diagonal (fun j : Fin d =>
          ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ) * (hH₀.eigenvalues j : ℂ) *
            ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext j
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hSqrtPos : 0 < Real.sqrt (hH₀.eigenvalues j) := Real.sqrt_pos.mpr (hPos j)
    have hEq : (Real.sqrt (hH₀.eigenvalues j))⁻¹ * hH₀.eigenvalues j *
        (Real.sqrt (hH₀.eigenvalues j))⁻¹ = 1 := by
      have hSq := Real.sq_sqrt (hPos j).le
      field_simp [hSqrtPos.ne']
      linarith
    rw [hEq, Complex.ofReal_one]
  rw [hDiag1, Matrix.mul_one, unitary_mul_conjTranspose]

private lemma hermitianInvSqrt_mul_sqrt {d : ℕ}
    (H₀ : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian)
    (hPos : ∀ j : Fin d, 0 < hH₀.eigenvalues j) :
    hermitianInvSqrt H₀ hH₀ * hermitianSqrt H₀ hH₀ = 1 := by
  set U : Matrix.unitaryGroup (Fin d) ℂ := hH₀.eigenvectorUnitary
  unfold hermitianInvSqrt hermitianSqrt
  calc
    ((U : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
      ((U : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun j : Fin d => (Real.sqrt (hH₀.eigenvalues j) : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        = (U : Matrix (Fin d) (Fin d) ℂ) *
            (Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ)) *
              (((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) *
                Matrix.diagonal (fun j : Fin d => (Real.sqrt (hH₀.eigenvalues j) : ℂ)))) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d =>
            ((Real.sqrt (hH₀.eigenvalues j))⁻¹ : ℂ) * (Real.sqrt (hH₀.eigenvalues j) : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
        rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) * 1 * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
        congr 2
        rw [← Matrix.diagonal_one]
        congr 1
        ext j
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hPos j)).ne')
    _ = 1 := by rw [Matrix.mul_one, unitary_mul_conjTranspose]

private lemma real_log_one_add_sub_bounds {x : ℝ} (hx : |x| ≤ 1 / 2) :
    -x ^ 2 ≤ Real.log (1 + x) - x ∧ Real.log (1 + x) - x ≤ 0 := by
  have hxLower : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hxPos : 0 < 1 + x := by linarith
  have hUpper : Real.log (1 + x) - x ≤ 0 := by
    have h := Real.log_le_sub_one_of_pos hxPos
    linarith
  let f : ℝ → ℝ := fun t => t ^ 2 - t + Real.log (1 + t)
  have hDeriv : ∀ t : ℝ, -(1 / 2 : ℝ) < t →
      HasDerivAt f (t * (2 * t + 1) / (1 + t)) t := by
    intro t ht
    have htPos : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hLog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [div_eq_mul_inv] using h3.log htPos.ne'
    have hComb := (h1.sub h2).add hLog
    convert hComb using 1
    field_simp [htPos.ne']
    ring
  have hCont : ContinuousOn f (Set.Ici (-(1 / 2 : ℝ))) := by
    refine ((continuous_pow 2).sub continuous_id).continuousOn.add ?_
    refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn ?_
    intro t ht
    have htGe : -(1 / 2 : ℝ) ≤ t := ht
    linarith
  have hLower : 0 ≤ f x := by
    rcases le_or_gt 0 x with hx0 | hx0
    · have hMono : MonotoneOn f (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (hCont.mono fun t ht => by
            have htGe : (0 : ℝ) ≤ t := ht
            exact show -(1 / 2 : ℝ) ≤ t by linarith)
          (fun t ht => by
            rw [interior_Ici] at ht
            have htPos : (0 : ℝ) < t := ht
            exact (hDeriv t (by linarith)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            have htPos : (0 : ℝ) < t := ht
            rw [(hDeriv t (by linarith)).deriv]
            have hNum : 0 ≤ t * (2 * t + 1) := by nlinarith
            have hDen : 0 < 1 + t := by linarith
            exact div_nonneg hNum hDen.le)
      have h0 : f 0 ≤ f x := hMono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx0 hx0
      simpa [f] using h0
    · have hAnti : AntitoneOn f (Set.Icc (-(1 / 2 : ℝ)) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (hCont.mono fun t ht => ht.1)
          (fun t ht => by
            rw [interior_Icc] at ht
            exact (hDeriv t ht.1).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hDeriv t ht.1).deriv]
            have hNum : t * (2 * t + 1) ≤ 0 := by nlinarith [ht.1, ht.2]
            have hDen : 0 < 1 + t := by linarith [ht.1]
            exact div_nonpos_of_nonpos_of_nonneg hNum hDen.le)
      have h0 : f 0 ≤ f x :=
        hAnti ⟨hxLower, hx0.le⟩ ⟨by norm_num, le_rfl⟩ hx0.le
      simpa [f] using h0
  exact ⟨by dsimp only [f] at hLower; linarith, hUpper⟩

private lemma hermitian_log_det_one_add_bound {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsHermitian)
    (hOp : ∀ v : Fin d → ℂ, fiberNorm (B *ᵥ v) ≤ (1 / 2 : ℝ) * fiberNorm v) :
    (1 + B).det.im = 0 ∧
    0 < (1 + B).det.re ∧
    -frobeniusNormSq B ≤ Real.log ((1 + B).det.re) - (B.trace).re ∧
    Real.log ((1 + B).det.re) - (B.trace).re ≤ 0 ∧
    |Real.log ((1 + B).det.re) - (B.trace).re| ≤ frobeniusNormSq B := by
  have hEigLe : ∀ j : Fin d, |hB.eigenvalues j| ≤ 1 / 2 := by
    intro j
    let v : Fin d → ℂ := (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single j (1 : ℂ)
    have hV := hermitian_eigenvalue_eq_quad_form B hB j
    dsimp only at hV
    have hNormV : fiberNorm v = 1 := by
      unfold fiberNorm
      rw [hV.1, Real.sqrt_one]
    have hCS : |(fiberInner v (B *ᵥ v)).re| ≤ fiberNorm v * fiberNorm (B *ᵥ v) :=
      (Complex.abs_re_le_norm _).trans (fiberInner_cauchy_schwarz v (B *ᵥ v))
    have hBv := hOp v
    rw [hNormV, mul_one] at hBv
    rw [hV.2, hNormV, one_mul] at hCS
    exact hCS.trans hBv
  have hDetEq := hermitian_one_add_det_eq_prod B hB
  have hDetReal : (1 + B).det = ((∏ j : Fin d, (1 + hB.eigenvalues j) : ℝ) : ℂ) := by
    rw [hDetEq, Complex.ofReal_prod]
  have hDetIm : (1 + B).det.im = 0 := by rw [hDetReal, Complex.ofReal_im]
  have hDetRe : (1 + B).det.re = ∏ j : Fin d, (1 + hB.eigenvalues j) := by
    rw [hDetReal, Complex.ofReal_re]
  have hFactorPos : ∀ j : Fin d, 0 < 1 + hB.eigenvalues j := by
    intro j
    have := (abs_le.mp (hEigLe j)).1
    linarith
  have hDetPos : 0 < (1 + B).det.re := by
    rw [hDetRe]
    exact Finset.prod_pos fun j _ => hFactorPos j
  have hLogProd : Real.log ((1 + B).det.re) = ∑ j : Fin d, Real.log (1 + hB.eigenvalues j) := by
    rw [hDetRe, Real.log_prod]
    intro j _
    exact (hFactorPos j).ne'
  have hTr := hermitian_trace_re_eq_sum_eigenvalues B hB
  have hFrob := hermitian_frobeniusNormSq_eq_sum_sq_eigenvalues B hB
  have hDiff : Real.log ((1 + B).det.re) - (B.trace).re =
      ∑ j : Fin d, (Real.log (1 + hB.eigenvalues j) - hB.eigenvalues j) := by
    rw [hLogProd, hTr, Finset.sum_sub_distrib]
  have hLower : -frobeniusNormSq B ≤ Real.log ((1 + B).det.re) - (B.trace).re := by
    rw [hDiff, hFrob, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => (real_log_one_add_sub_bounds (hEigLe j)).1
  have hUpper : Real.log ((1 + B).det.re) - (B.trace).re ≤ 0 := by
    rw [hDiff]
    exact Finset.sum_nonpos fun j _ => (real_log_one_add_sub_bounds (hEigLe j)).2
  have hAbs : |Real.log ((1 + B).det.re) - (B.trace).re| ≤ frobeniusNormSq B :=
    abs_le.mpr ⟨hLower, hUpper.trans (frobeniusNormSq_nonneg B)⟩
  exact ⟨hDetIm, hDetPos, hLower, hUpper, hAbs⟩

private lemma exists_monotone_perm {d : ℕ} (f : Fin d → ℝ) :
    ∃ σ : Equiv.Perm (Fin d), Monotone (f ∘ σ) :=
  ⟨Tuple.sort f, Tuple.monotone_sort f⟩

private lemma eig_subspace_finrank {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (S : Finset (Fin d)) :
    let W : Submodule ℂ (Fin d → ℂ) :=
      Submodule.span ℂ (Set.range fun i : {j : Fin d // j ∈ S} =>
        (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single i.1 (1 : ℂ))
    Module.finrank ℂ W = S.card ∧
    ∀ v ∈ W, ∀ j : Fin d, j ∉ S →
      ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ v) j = 0 := by
  intro W
  have hLinIndep :
      LinearIndependent ℂ (fun i : {j : Fin d // j ∈ S} =>
        (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single i.1 (1 : ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hApply := congrArg (fun w => (U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ w) hc
    have hLHS :
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ
          ∑ k : {j : Fin d // j ∈ S},
            c k • ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single k.1 (1 : ℂ)) =
        ∑ k : {j : Fin d // j ∈ S}, c k • Pi.single k.1 (1 : ℂ) := by
      have hMap := map_sum (Matrix.mulVecLin (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        (fun k : {j : Fin d // j ∈ S} =>
          c k • ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single k.1 (1 : ℂ)))
        Finset.univ
      simp only [Matrix.mulVecLin_apply] at hMap
      refine hMap.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, unitary_conjTranspose_mul, Matrix.one_mulVec]
    rw [hLHS, Matrix.mulVec_zero] at hApply
    have hAt := congrFun hApply i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hAt
    rw [Finset.sum_eq_single i] at hAt
    · simpa using hAt
    · intro k _ hki
      have hNe : i.1 ≠ k.1 := fun h => hki (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne hNe]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hRank : Module.finrank ℂ W = S.card := by
    rw [finrank_span_eq_card hLinIndep, Fintype.card_coe]
  have hSupport : ∀ v ∈ W, ∀ j : Fin d, j ∉ S →
      ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ v) j = 0 := by
    intro v hv j hj
    refine Submodule.span_induction
      (p := fun w _ => ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ w) j = 0) ?_ ?_ ?_ ?_ hv
    · intro w hw
      rcases hw with ⟨i, rfl⟩
      rw [Matrix.mulVec_mulVec, unitary_conjTranspose_mul, Matrix.one_mulVec]
      have hNe : j ≠ i.1 := fun h => hj (h ▸ i.2)
      simp [Pi.single_eq_of_ne hNe]
    · simp
    · intro w₁ w₂ _ _ h₁ h₂
      simp [Matrix.mulVec_add, h₁, h₂]
    · intro a w _ hw
      simp [Matrix.mulVec_smul, hw]
  exact ⟨hRank, hSupport⟩

private lemma ostrowski_eigenvalue_comparison {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {s : ℝ} (hs : 0 ≤ s)
    (hLoewner : ∀ v : Fin d → ℂ, s * (fiberInner v (A *ᵥ v)).re ≤ (fiberInner v (B *ᵥ v)).re)
    (σA σB : Equiv.Perm (Fin d))
    (hMonoA : Monotone (hA.eigenvalues ∘ σA)) (hMonoB : Monotone (hB.eigenvalues ∘ σB))
    (k : Fin d) :
    s * hA.eigenvalues (σA k) ≤ hB.eigenvalues (σB k) := by
  let SA : Finset (Fin d) := Finset.univ.filter fun r => k ≤ σA.symm r
  let SB : Finset (Fin d) := Finset.univ.filter fun r => σB.symm r ≤ k
  have hCardA : SA.card = d - k.val := by
    have hEq : SA = (Finset.univ.filter fun i : Fin d => k ≤ i).image σA := by
      ext r
      simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        exact ⟨σA.symm r, h, σA.apply_symm_apply r⟩
      · rintro ⟨i, hi, rfl⟩
        simpa using hi
    rw [hEq, Finset.card_image_of_injective _ σA.injective]
    have hCount : (Finset.univ.filter fun i : Fin d => k ≤ i).card = d - k.val := by
      have hBij :
          (Finset.univ.filter fun i : Fin d => k ≤ i) =
            (Finset.Ico k.val d).attach.image
              (fun m => (⟨m.1, (Finset.mem_Ico.mp m.2).2⟩ : Fin d)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        constructor
        · intro hi
          exact ⟨i.val, ⟨hi, i.isLt⟩, rfl⟩
        · rintro ⟨m, ⟨hm1, _⟩, hmEq⟩
          have hVal : m = i.val := congrArg Fin.val hmEq
          exact Fin.le_def.mpr (by omega)
      rw [hBij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Ico]
      · intro m₁ m₂ hm
        exact Subtype.ext (congrArg Fin.val hm)
    exact hCount
  have hCardB : SB.card = k.val + 1 := by
    have hEq : SB = (Finset.univ.filter fun i : Fin d => i ≤ k).image σB := by
      ext r
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        exact ⟨σB.symm r, h, σB.apply_symm_apply r⟩
      · rintro ⟨i, hi, rfl⟩
        simpa using hi
    rw [hEq, Finset.card_image_of_injective _ σB.injective]
    have hBij :
        (Finset.univ.filter fun i : Fin d => i ≤ k) =
          (Finset.Iic k.val).attach.image
            (fun m => (⟨m.1, lt_of_le_of_lt (Finset.mem_Iic.mp m.2) k.isLt⟩ : Fin d)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Iic]
      constructor
      · intro hi
        exact ⟨i.val, hi, rfl⟩
      · rintro ⟨m, hm1, hmEq⟩
        have hVal : m = i.val := congrArg Fin.val hmEq
        exact Fin.le_def.mpr (by omega)
    rw [hBij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Iic]
    · intro m₁ m₂ hm
      exact Subtype.ext (congrArg Fin.val hm)
  let WA : Submodule ℂ (Fin d → ℂ) :=
    Submodule.span ℂ (Set.range fun i : {j : Fin d // j ∈ SA} =>
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single i.1 (1 : ℂ))
  let WB : Submodule ℂ (Fin d → ℂ) :=
    Submodule.span ℂ (Set.range fun i : {j : Fin d // j ∈ SB} =>
      (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single i.1 (1 : ℂ))
  have hInfoA := eig_subspace_finrank hA.eigenvectorUnitary SA
  have hInfoB := eig_subspace_finrank hB.eigenvectorUnitary SB
  have hRankSum : Module.finrank ℂ WA + Module.finrank ℂ WB = d + 1 := by
    rw [hInfoA.1, hInfoB.1, hCardA, hCardB]
    omega
  have hSupLe : Module.finrank ℂ ↥(WA ⊔ WB) ≤ d := by
    have hLe := Submodule.finrank_le (WA ⊔ WB)
    simpa [Module.finrank_pi] using hLe
  have hInfPos : 0 < Module.finrank ℂ ↥(WA ⊓ WB) := by
    have hEq := Submodule.finrank_sup_add_finrank_inf_eq WA WB
    omega
  have hInfNeBot : (WA ⊓ WB) ≠ ⊥ := by
    intro hBot
    rw [hBot, finrank_bot] at hInfPos
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hInfNeBot with ⟨v, hvMem, hvNe⟩
  have hvA : v ∈ WA := hvMem.1
  have hvB : v ∈ WB := hvMem.2
  have hNormPos : 0 < fiberNormSq v :=
    lt_of_le_of_ne (fiberNormSq_nonneg v) (fun h => hvNe ((fiberNormSq_eq_zero_iff v).mp h.symm))
  have hQuadA : hA.eigenvalues (σA k) * fiberNormSq v ≤ (fiberInner v (A *ᵥ v)).re := by
    have hSp := hermitian_quad_form_spectral A hA v
    rw [hSp.2.1, ← hSp.2.2]
    unfold fiberNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hr : r ∈ SA
    · have hkLe : k ≤ σA.symm r := (Finset.mem_filter.mp hr).2
      have hEigLe : hA.eigenvalues (σA k) ≤ hA.eigenvalues r := by
        simpa [Function.comp_def] using hMonoA hkLe
      exact mul_le_mul_of_nonneg_right hEigLe (sq_nonneg _)
    · have hZero := hInfoA.2 v hvA r hr
      simp [hZero]
  have hQuadB : (fiberInner v (B *ᵥ v)).re ≤ hB.eigenvalues (σB k) * fiberNormSq v := by
    have hSp := hermitian_quad_form_spectral B hB v
    rw [hSp.2.1, ← hSp.2.2]
    unfold fiberNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hr : r ∈ SB
    · have hLeK : σB.symm r ≤ k := (Finset.mem_filter.mp hr).2
      have hEigLe : hB.eigenvalues r ≤ hB.eigenvalues (σB k) := by
        simpa [Function.comp_def] using hMonoB hLeK
      exact mul_le_mul_of_nonneg_right hEigLe (sq_nonneg _)
    · have hZero := hInfoB.2 v hvB r hr
      simp [hZero]
  have hChain :
      s * (hA.eigenvalues (σA k) * fiberNormSq v) ≤ hB.eigenvalues (σB k) * fiberNormSq v :=
    ((mul_le_mul_of_nonneg_left hQuadA hs).trans (hLoewner v)).trans hQuadB
  nlinarith

private lemma frobeniusNormSq_invSqrt_conj_le {d : ℕ}
    (H₀ δH : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hEigGe : ∀ j : Fin d, c₀ ≤ hH₀.eigenvalues j) :
    frobeniusNormSq (hermitianInvSqrt H₀ hH₀ * δH * hermitianInvSqrt H₀ hH₀) ≤
      c₀⁻¹ ^ 2 * frobeniusNormSq δH := by
  have hEigPos : ∀ j : Fin d, 0 < hH₀.eigenvalues j := fun j => lt_of_lt_of_le hc₀ (hEigGe j)
  have hInvQuad : ∀ (X : Matrix (Fin d) (Fin d) ℂ),
      frobeniusNormSq (hermitianInvSqrt H₀ hH₀ * X) ≤ c₀⁻¹ * frobeniusNormSq X := by
    intro X
    have hLeft :
        frobeniusNormSq (hermitianInvSqrt H₀ hH₀ * X) =
          ∑ k : Fin d, (fiberInner (X *ᵥ Pi.single k (1 : ℂ))
            (hermitianInv H₀ hH₀ *ᵥ (X *ᵥ Pi.single k (1 : ℂ)))).re := by
      rw [← frobeniusNormSq_eq_conjTranspose_mul_trace_re]
      have hS := hermitianInvSqrt_isHermitian H₀ hH₀
      have hMul :
          (hermitianInvSqrt H₀ hH₀ * X)ᴴ * (hermitianInvSqrt H₀ hH₀ * X) =
            Xᴴ * (hermitianInv H₀ hH₀ * X) := by
        rw [Matrix.conjTranspose_mul, hS.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (hermitianInvSqrt H₀ hH₀),
          hermitianInvSqrt_mul_self H₀ hH₀ (fun j => (hEigPos j).le)]
      rw [hMul]
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hCol : (Xᴴ * (hermitianInv H₀ hH₀ * X)) k k =
          fiberInner (X *ᵥ Pi.single k (1 : ℂ))
            (hermitianInv H₀ hH₀ *ᵥ (X *ᵥ Pi.single k (1 : ℂ))) := by
        unfold fiberInner
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
          Matrix.mulVec, dotProduct, Matrix.col_apply]
      rw [hCol]
    have hRight :
        frobeniusNormSq X = ∑ k : Fin d, fiberNormSq (X *ᵥ Pi.single k (1 : ℂ)) := by
      unfold frobeniusNormSq fiberNormSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mulVec_single]
    rw [hLeft, hRight, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    set v := X *ᵥ Pi.single k (1 : ℂ)
    set U : Matrix.unitaryGroup (Fin d) ℂ := hH₀.eigenvectorUnitary
    set c : Fin d → ℂ := (U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ v
    have hNormC : fiberNormSq c = fiberNormSq v := by
      have hInv : (U⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := rfl
      simpa [c, hInv] using fiberNormSq_unitary U⁻¹ v
    have hEval : (fiberInner v (hermitianInv H₀ hH₀ *ᵥ v)).re =
        ∑ j : Fin d, (hH₀.eigenvalues j)⁻¹ * ‖c j‖ ^ 2 := by
      unfold hermitianInv
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, fiberInner_mulVec_adjoint, ← Matrix.mulVec_mulVec]
      change (fiberInner c (Matrix.diagonal (fun j : Fin d => ((hH₀.eigenvalues j)⁻¹ : ℂ)) *ᵥ c)).re = _
      unfold fiberInner
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_diagonal]
      have hMul : starRingEnd ℂ (c j) * (((hH₀.eigenvalues j)⁻¹ : ℂ) * c j) =
          (((hH₀.eigenvalues j)⁻¹ * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.conj_mul']
        ring
      rw [hMul, Complex.ofReal_re]
    rw [hEval, ← hNormC]
    unfold fiberNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hInvLe : (hH₀.eigenvalues j)⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ (hEigGe j)
    exact mul_le_mul_of_nonneg_right hInvLe (sq_nonneg _)
  have hS := hermitianInvSqrt_isHermitian H₀ hH₀
  have hStep1 :
      frobeniusNormSq (hermitianInvSqrt H₀ hH₀ * δH * hermitianInvSqrt H₀ hH₀) ≤
        c₀⁻¹ * frobeniusNormSq (δH * hermitianInvSqrt H₀ hH₀) := by
    rw [Matrix.mul_assoc]
    exact hInvQuad (δH * hermitianInvSqrt H₀ hH₀)
  have hStep2 :
      frobeniusNormSq (δH * hermitianInvSqrt H₀ hH₀) ≤ c₀⁻¹ * frobeniusNormSq δH := by
    rw [← frobeniusNormSq_conjTranspose (δH * hermitianInvSqrt H₀ hH₀),
      Matrix.conjTranspose_mul, hS.eq]
    calc
      frobeniusNormSq (hermitianInvSqrt H₀ hH₀ * δHᴴ)
          ≤ c₀⁻¹ * frobeniusNormSq δHᴴ := hInvQuad δHᴴ
      _ = c₀⁻¹ * frobeniusNormSq δH := by rw [frobeniusNormSq_conjTranspose]
  calc
    frobeniusNormSq (hermitianInvSqrt H₀ hH₀ * δH * hermitianInvSqrt H₀ hH₀)
        ≤ c₀⁻¹ * frobeniusNormSq (δH * hermitianInvSqrt H₀ hH₀) := hStep1
    _ ≤ c₀⁻¹ * (c₀⁻¹ * frobeniusNormSq δH) :=
        mul_le_mul_of_nonneg_left hStep2 (inv_nonneg.mpr hc₀.le)
    _ = c₀⁻¹ ^ 2 * frobeniusNormSq δH := by ring

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hProdNonneg : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    exact mul_le_mul hga (ih hft hgt) hProdNonneg (hfa.trans hga)

private lemma hermitian_mul_inv {d : ℕ}
    (H₀ : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian)
    (hPos : ∀ j : Fin d, 0 < hH₀.eigenvalues j) :
    H₀ * hermitianInv H₀ hH₀ = 1 ∧ hermitianInv H₀ hH₀ * H₀ = 1 := by
  set U : Matrix.unitaryGroup (Fin d) ℂ := hH₀.eigenvectorUnitary
  have hSpec := hermitian_spectral_decomp H₀ hH₀
  constructor
  · unfold hermitianInv
    conv_lhs =>
      arg 1
      rw [hSpec]
    calc
      ((U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => (hH₀.eigenvalues j : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
        ((U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => ((hH₀.eigenvalues j)⁻¹ : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
          = (U : Matrix (Fin d) (Fin d) ℂ) *
              (Matrix.diagonal (fun j : Fin d => (hH₀.eigenvalues j : ℂ)) *
                (((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) *
                  Matrix.diagonal (fun j : Fin d => ((hH₀.eigenvalues j)⁻¹ : ℂ)))) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun j : Fin d =>
              (hH₀.eigenvalues j : ℂ) * ((hH₀.eigenvalues j)⁻¹ : ℂ)) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
          rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) * 1 * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
          congr 2
          rw [← Matrix.diagonal_one]
          congr 1
          ext j
          exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hPos j).ne')
      _ = 1 := by rw [Matrix.mul_one, unitary_mul_conjTranspose]
  · unfold hermitianInv
    conv_lhs =>
      arg 2
      rw [hSpec]
    calc
      ((U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => ((hH₀.eigenvalues j)⁻¹ : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
        ((U : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j : Fin d => (hH₀.eigenvalues j : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
          = (U : Matrix (Fin d) (Fin d) ℂ) *
              (Matrix.diagonal (fun j : Fin d => ((hH₀.eigenvalues j)⁻¹ : ℂ)) *
                (((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) *
                  Matrix.diagonal (fun j : Fin d => (hH₀.eigenvalues j : ℂ)))) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun j : Fin d =>
              ((hH₀.eigenvalues j)⁻¹ : ℂ) * (hH₀.eigenvalues j : ℂ)) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
          rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) * 1 * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
          congr 2
          rw [← Matrix.diagonal_one]
          congr 1
          ext j
          exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hPos j).ne')
      _ = 1 := by rw [Matrix.mul_one, unitary_mul_conjTranspose]

/-- **Theorem 3 (Non-Abelian Small-Field Fluctuation Hessian Stability, Determinant Sandwich, and
    `log det` Quadratic Remainder Control).**

    Scope: Establishes general finite-dimensional Hermitian positive-definite fluctuation-Hessian
    bounds applicable to non-Abelian small-field quadratic forms, for any dimension `d : ℕ`, any
    Hermitian positive-definite background Hessian `H₀ : Matrix (Fin d) (Fin d) ℂ` with coercivity
    `c₀ > 0`, and any Hermitian fluctuation perturbation `δH` with operator norm `‖δH‖_op ≤ ε c₀`
    (`0 ≤ ε < 1`), writing `H = H₀ + δH`:
    1. Exact two-sided Loewner quadratic-form bounds
       `(1 - ε) ⟨v, H₀ v⟩ ≤ ⟨v, H v⟩ ≤ (1 + ε) ⟨v, H₀ v⟩` and strict coercivity `(1 - ε) c₀ I ≤ H`.
    2. Spectral and Ostrowski ordered eigenvalue stability:
       - `∀ j, c₀ ≤ λ_j(H₀)` and `(1 - ε) c₀ ≤ λ_j(H)`,
       - Normalized fluctuation spectrum `|λ_j(H₀^{-1/2} δH H₀^{-1/2})| ≤ ε`,
       - For every pair of sorting permutations `σ₀, σ : Equiv.Perm (Fin d)` ordering the
         eigenvalues of `H₀` and `H` monotonically (whose existence is also proved),
         `(1 - ε) λ_{σ₀ k}(H₀) ≤ λ_{σ k}(H) ≤ (1 + ε) λ_{σ₀ k}(H₀)`.
    3. Exact two-sided spectral inverse identities `H₀ * hermitianInv H₀ hH₀ = 1` and
       `hermitianInv H₀ hH₀ * H₀ = 1`, exact determinant positivity `H₀.det.im = 0`, `0 < H₀.det.re`,
       `H.det.im = 0`, `0 < H.det.re`, and two-sided determinant sandwich
       `(1 - ε)^d H₀.det.re ≤ H.det.re ≤ (1 + ε)^d H₀.det.re`.
    4. Exact `log det` quadratic remainder control:
       - For every Hermitian `B` with `‖B‖_op ≤ 1 / 2`:
         `-‖B‖_F² ≤ log det(I + B) - Tr(B) ≤ 0` and `|log det(I + B) - Tr(B)| ≤ ‖B‖_F²`.
       - When `ε ≤ 1 / 2`, direct Hessian expansion
         `|log det H - log det H₀ - Tr(H₀⁻¹ δH)| ≤ ‖H₀^{-1/2} δH H₀^{-1/2}‖_F² ≤ c₀⁻² ‖δH‖_F²`.

    Does not prove: Non-Gaussian cubic/quartic remainder integration in the full 4D Wilson gauge
    effective action, infinite-volume determinant renormalization counterterms, or large-field
    regions where `‖δH‖_op ≥ c₀`. -/
theorem thm_nonabelian_small_field_fluctuation_determinant_bounds
    (d : ℕ) (H₀ δH : Matrix (Fin d) (Fin d) ℂ)
    (hH₀ : H₀.IsHermitian) (hδH : δH.IsHermitian)
    {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hCoer : ∀ v : Fin d → ℂ, c₀ * fiberNormSq v ≤ (fiberInner v (H₀ *ᵥ v)).re)
    (hSmall : ∀ v : Fin d → ℂ, fiberNorm (δH *ᵥ v) ≤ ε * c₀ * fiberNorm v) :
    let H : Matrix (Fin d) (Fin d) ℂ := H₀ + δH
    let hH : H.IsHermitian := hH₀.add hδH
    let A : Matrix (Fin d) (Fin d) ℂ :=
      hermitianInvSqrt H₀ hH₀ * δH * hermitianInvSqrt H₀ hH₀
    let hA : A.IsHermitian := by
      unfold Matrix.IsHermitian
      have hS := hermitianInvSqrt_isHermitian H₀ hH₀
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS.eq, hδH.eq, ← Matrix.mul_assoc]
    ((∀ v : Fin d → ℂ,
        |(fiberInner v (δH *ᵥ v)).re| ≤ ε * c₀ * fiberNormSq v ∧
        (1 - ε) * (fiberInner v (H₀ *ᵥ v)).re ≤ (fiberInner v (H *ᵥ v)).re ∧
        (fiberInner v (H *ᵥ v)).re ≤ (1 + ε) * (fiberInner v (H₀ *ᵥ v)).re ∧
        (1 - ε) * c₀ * fiberNormSq v ≤ (fiberInner v (H *ᵥ v)).re)) ∧
    ((∀ j : Fin d, c₀ ≤ hH₀.eigenvalues j) ∧
      (∀ j : Fin d, (1 - ε) * c₀ ≤ hH.eigenvalues j) ∧
      (∀ j : Fin d, |hA.eigenvalues j| ≤ ε) ∧
      (∃ σ₀ : Equiv.Perm (Fin d), Monotone (hH₀.eigenvalues ∘ σ₀)) ∧
      (∃ σ : Equiv.Perm (Fin d), Monotone (hH.eigenvalues ∘ σ)) ∧
      (∀ σ₀ σ : Equiv.Perm (Fin d),
        Monotone (hH₀.eigenvalues ∘ σ₀) → Monotone (hH.eigenvalues ∘ σ) →
        ∀ k : Fin d,
          (1 - ε) * hH₀.eigenvalues (σ₀ k) ≤ hH.eigenvalues (σ k) ∧
          hH.eigenvalues (σ k) ≤ (1 + ε) * hH₀.eigenvalues (σ₀ k))) ∧
    (H₀ * hermitianInv H₀ hH₀ = 1 ∧ hermitianInv H₀ hH₀ * H₀ = 1 ∧
      H₀.det.im = 0 ∧ 0 < H₀.det.re ∧ H.det.im = 0 ∧ 0 < H.det.re ∧
      (1 - ε) ^ d * H₀.det.re ≤ H.det.re ∧ H.det.re ≤ (1 + ε) ^ d * H₀.det.re) ∧
    ((∀ (B : Matrix (Fin d) (Fin d) ℂ) (_hB : B.IsHermitian),
        (∀ v : Fin d → ℂ, fiberNorm (B *ᵥ v) ≤ (1 / 2 : ℝ) * fiberNorm v) →
        (1 + B).det.im = 0 ∧ 0 < (1 + B).det.re ∧
        -frobeniusNormSq B ≤ Real.log ((1 + B).det.re) - (B.trace).re ∧
        Real.log ((1 + B).det.re) - (B.trace).re ≤ 0 ∧
        |Real.log ((1 + B).det.re) - (B.trace).re| ≤ frobeniusNormSq B) ∧
      (ε ≤ 1 / 2 →
        |Real.log (H.det.re) - Real.log (H₀.det.re) - ((hermitianInv H₀ hH₀ * δH).trace).re| ≤
          frobeniusNormSq A ∧
        frobeniusNormSq A ≤ c₀⁻¹ ^ 2 * frobeniusNormSq δH ∧
        |Real.log (H.det.re) - Real.log (H₀.det.re) - ((hermitianInv H₀ hH₀ * δH).trace).re| ≤
          c₀⁻¹ ^ 2 * frobeniusNormSq δH)) := by
  intro H hH A hA
  have hQuadδ : ∀ v : Fin d → ℂ, |(fiberInner v (δH *ᵥ v)).re| ≤ ε * c₀ * fiberNormSq v := by
    intro v
    have hCS : |(fiberInner v (δH *ᵥ v)).re| ≤ fiberNorm v * fiberNorm (δH *ᵥ v) :=
      (Complex.abs_re_le_norm _).trans (fiberInner_cauchy_schwarz v (δH *ᵥ v))
    have hSm := hSmall v
    calc
      |(fiberInner v (δH *ᵥ v)).re|
          ≤ fiberNorm v * fiberNorm (δH *ᵥ v) := hCS
      _ ≤ fiberNorm v * (ε * c₀ * fiberNorm v) :=
          mul_le_mul_of_nonneg_left hSm (fiberNorm_nonneg v)
      _ = ε * c₀ * (fiberNorm v) ^ 2 := by ring
      _ = ε * c₀ * fiberNormSq v := by rw [fiberNorm_sq]
  have hLoewner : ∀ v : Fin d → ℂ,
      |(fiberInner v (δH *ᵥ v)).re| ≤ ε * c₀ * fiberNormSq v ∧
      (1 - ε) * (fiberInner v (H₀ *ᵥ v)).re ≤ (fiberInner v (H *ᵥ v)).re ∧
      (fiberInner v (H *ᵥ v)).re ≤ (1 + ε) * (fiberInner v (H₀ *ᵥ v)).re ∧
      (1 - ε) * c₀ * fiberNormSq v ≤ (fiberInner v (H *ᵥ v)).re := by
    intro v
    have hδ := hQuadδ v
    have hC := hCoer v
    have hAbs := abs_le.mp hδ
    have hSplit : (fiberInner v (H *ᵥ v)).re =
        (fiberInner v (H₀ *ᵥ v)).re + (fiberInner v (δH *ᵥ v)).re := by
      simp only [H, Matrix.add_mulVec, fiberInner_add_right, Complex.add_re]
    have hScaled : ε * c₀ * fiberNormSq v ≤ ε * (fiberInner v (H₀ *ᵥ v)).re := by
      have : ε * (c₀ * fiberNormSq v) ≤ ε * (fiberInner v (H₀ *ᵥ v)).re :=
        mul_le_mul_of_nonneg_left hC hε0
      linarith
    refine ⟨hδ, by linarith, by linarith, ?_⟩
    have h1 : (1 - ε) * (c₀ * fiberNormSq v) ≤ (1 - ε) * (fiberInner v (H₀ *ᵥ v)).re :=
      mul_le_mul_of_nonneg_left hC (by linarith)
    linarith
  have hEigH0Ge : ∀ j : Fin d, c₀ ≤ hH₀.eigenvalues j := by
    intro j
    have hV := hermitian_eigenvalue_eq_quad_form H₀ hH₀ j
    dsimp only at hV
    have hC := hCoer ((hH₀.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single j (1 : ℂ))
    rw [hV.1, hV.2, mul_one] at hC
    exact hC
  have hEigH0Pos : ∀ j : Fin d, 0 < hH₀.eigenvalues j :=
    fun j => lt_of_lt_of_le hc₀ (hEigH0Ge j)
  have hEigHGe : ∀ j : Fin d, (1 - ε) * c₀ ≤ hH.eigenvalues j := by
    intro j
    have hV := hermitian_eigenvalue_eq_quad_form H hH j
    dsimp only at hV
    have hC := (hLoewner ((hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single j (1 : ℂ))).2.2.2
    rw [hV.1, hV.2, mul_one] at hC
    exact hC
  have hS := hermitianInvSqrt_isHermitian H₀ hH₀
  have hAQuad : ∀ w : Fin d → ℂ, |(fiberInner w (A *ᵥ w)).re| ≤ ε * fiberNormSq w := by
    intro w
    let v : Fin d → ℂ := hermitianInvSqrt H₀ hH₀ *ᵥ w
    have hInnerA : fiberInner w (A *ᵥ w) = fiberInner v (δH *ᵥ v) := by
      simp only [A, v]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, fiberInner_mulVec_adjoint, hS.eq,
        ← Matrix.mulVec_mulVec]
    have hInnerH0 : fiberInner v (H₀ *ᵥ v) = fiberInner w w := by
      simp only [v]
      conv_lhs =>
        arg 1
        rw [← hS.eq]
      rw [← fiberInner_mulVec_adjoint, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hermitianInvSqrt_mul_H0_mul_invSqrt H₀ hH₀ hEigH0Pos, Matrix.one_mulVec]
    have hH0Re : (fiberInner v (H₀ *ᵥ v)).re = fiberNormSq w := by
      rw [hInnerH0, fiberInner_self_re]
    rw [hInnerA]
    have hδ := hQuadδ v
    have hC := hCoer v
    rw [hH0Re] at hC
    calc
      |(fiberInner v (δH *ᵥ v)).re| ≤ ε * (c₀ * fiberNormSq v) := by linarith
      _ ≤ ε * fiberNormSq w := mul_le_mul_of_nonneg_left hC hε0
  have hEigALe : ∀ j : Fin d, |hA.eigenvalues j| ≤ ε := by
    intro j
    have hV := hermitian_eigenvalue_eq_quad_form A hA j
    dsimp only at hV
    have hQ := hAQuad ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single j (1 : ℂ))
    rw [hV.1, hV.2, mul_one] at hQ
    exact hQ
  have hOstrowski :
      ∀ σ₀ σ : Equiv.Perm (Fin d),
        Monotone (hH₀.eigenvalues ∘ σ₀) → Monotone (hH.eigenvalues ∘ σ) →
        ∀ k : Fin d,
          (1 - ε) * hH₀.eigenvalues (σ₀ k) ≤ hH.eigenvalues (σ k) ∧
          hH.eigenvalues (σ k) ≤ (1 + ε) * hH₀.eigenvalues (σ₀ k) := by
    intro σ₀ σ hM0 hM k
    refine ⟨ostrowski_eigenvalue_comparison H₀ H hH₀ hH (by linarith)
        (fun v => (hLoewner v).2.1) σ₀ σ hM0 hM k, ?_⟩
    have hInv : 0 ≤ (1 + ε)⁻¹ := by positivity
    have hComp := ostrowski_eigenvalue_comparison H H₀ hH hH₀ hInv
      (fun v => by
        have hUp := (hLoewner v).2.2.1
        have h1p : 0 < 1 + ε := by linarith
        have hM1 := mul_le_mul_of_nonneg_left hUp hInv
        have hCancel : (1 + ε)⁻¹ * ((1 + ε) * (fiberInner v (H₀ *ᵥ v)).re) =
            (fiberInner v (H₀ *ᵥ v)).re := by field_simp [h1p.ne']
        linarith) σ σ₀ hM hM0 k
    have h1p : 0 < 1 + ε := by linarith
    have hMul := mul_le_mul_of_nonneg_left hComp h1p.le
    have hCancel : (1 + ε) * ((1 + ε)⁻¹ * hH.eigenvalues (σ k)) = hH.eigenvalues (σ k) := by
      field_simp [h1p.ne']
    linarith
  have hDetH0Eq : H₀.det = ((∏ j : Fin d, hH₀.eigenvalues j : ℝ) : ℂ) := by
    rw [hermitian_det_eq_prod_eigenvalues H₀ hH₀, Complex.ofReal_prod]
  have hDetH0Im : H₀.det.im = 0 := by rw [hDetH0Eq, Complex.ofReal_im]
  have hDetH0Re : H₀.det.re = ∏ j : Fin d, hH₀.eigenvalues j := by
    rw [hDetH0Eq, Complex.ofReal_re]
  have hDetH0Pos : 0 < H₀.det.re := by
    rw [hDetH0Re]
    exact Finset.prod_pos fun j _ => hEigH0Pos j
  have hCongr : hermitianInvSqrt H₀ hH₀ * H * hermitianInvSqrt H₀ hH₀ = 1 + A := by
    simp only [H, A, Matrix.mul_add, Matrix.add_mul,
      hermitianInvSqrt_mul_H0_mul_invSqrt H₀ hH₀ hEigH0Pos]
  have hDetFactor : H.det = H₀.det * (1 + A).det := by
    have hSDet : (hermitianSqrt H₀ hH₀).det * (hermitianSqrt H₀ hH₀).det = H₀.det := by
      rw [← Matrix.det_mul, hermitianSqrt_mul_self H₀ hH₀ (fun j => (hEigH0Pos j).le)]
    have hInvDet : (hermitianInvSqrt H₀ hH₀).det * (hermitianSqrt H₀ hH₀).det = 1 := by
      rw [← Matrix.det_mul, hermitianInvSqrt_mul_sqrt H₀ hH₀ hEigH0Pos, Matrix.det_one]
    have hEq1 : (1 + A).det =
        (hermitianInvSqrt H₀ hH₀).det * H.det * (hermitianInvSqrt H₀ hH₀).det := by
      rw [← hCongr, Matrix.det_mul, Matrix.det_mul]
    calc
      H.det = ((hermitianSqrt H₀ hH₀).det * (hermitianInvSqrt H₀ hH₀).det) * H.det *
            ((hermitianInvSqrt H₀ hH₀).det * (hermitianSqrt H₀ hH₀).det) := by
          rw [mul_comm (hermitianSqrt H₀ hH₀).det, hInvDet, one_mul, mul_one]
      _ = ((hermitianSqrt H₀ hH₀).det * (hermitianSqrt H₀ hH₀).det) *
            ((hermitianInvSqrt H₀ hH₀).det * H.det * (hermitianInvSqrt H₀ hH₀).det) := by ring
      _ = H₀.det * (1 + A).det := by rw [hSDet, ← hEq1]
  have hDet1AEq : (1 + A).det = ((∏ j : Fin d, (1 + hA.eigenvalues j) : ℝ) : ℂ) := by
    rw [hermitian_one_add_det_eq_prod A hA, Complex.ofReal_prod]
  have hDet1AIm : (1 + A).det.im = 0 := by rw [hDet1AEq, Complex.ofReal_im]
  have hDet1ARe : (1 + A).det.re = ∏ j : Fin d, (1 + hA.eigenvalues j) := by
    rw [hDet1AEq, Complex.ofReal_re]
  have hDet1ALower : (1 - ε) ^ d ≤ (1 + A).det.re := by
    rw [hDet1ARe]
    have hProd : (∏ _j : Fin d, (1 - ε)) ≤ ∏ j : Fin d, (1 + hA.eigenvalues j) :=
      prod_le_prod_nonneg Finset.univ (fun _ => 1 - ε) (fun j => 1 + hA.eigenvalues j)
        (fun _ _ => by linarith) (fun j _ => by have := (abs_le.mp (hEigALe j)).1; linarith)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hProd
  have hDet1AUpper : (1 + A).det.re ≤ (1 + ε) ^ d := by
    rw [hDet1ARe]
    have hProd : (∏ j : Fin d, (1 + hA.eigenvalues j)) ≤ ∏ _j : Fin d, (1 + ε) :=
      prod_le_prod_nonneg Finset.univ (fun j => 1 + hA.eigenvalues j) (fun _ => 1 + ε)
        (fun j _ => by have := (abs_le.mp (hEigALe j)).1; linarith)
        (fun j _ => by have := (abs_le.mp (hEigALe j)).2; linarith)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hProd
  have hDet1APos : 0 < (1 + A).det.re :=
    lt_of_lt_of_le (pow_pos (by linarith) d) hDet1ALower
  have hDetHIm : H.det.im = 0 := by
    rw [hDetFactor, Complex.mul_im, hDetH0Im, hDet1AIm]
    ring
  have hDetHRe : H.det.re = H₀.det.re * (1 + A).det.re := by
    rw [hDetFactor, Complex.mul_re, hDetH0Im, hDet1AIm]
    ring
  have hDetHPos : 0 < H.det.re := by
    rw [hDetHRe]
    exact mul_pos hDetH0Pos hDet1APos
  have hDetSandwichL : (1 - ε) ^ d * H₀.det.re ≤ H.det.re := by
    rw [hDetHRe, mul_comm H₀.det.re]
    exact mul_le_mul_of_nonneg_right hDet1ALower hDetH0Pos.le
  have hDetSandwichU : H.det.re ≤ (1 + ε) ^ d * H₀.det.re := by
    rw [hDetHRe, mul_comm H₀.det.re]
    exact mul_le_mul_of_nonneg_right hDet1AUpper hDetH0Pos.le
  have hLogDetGeneral :
      ∀ (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsHermitian),
        (∀ v : Fin d → ℂ, fiberNorm (B *ᵥ v) ≤ (1 / 2 : ℝ) * fiberNorm v) →
        (1 + B).det.im = 0 ∧ 0 < (1 + B).det.re ∧
        -frobeniusNormSq B ≤ Real.log ((1 + B).det.re) - (B.trace).re ∧
        Real.log ((1 + B).det.re) - (B.trace).re ≤ 0 ∧
        |Real.log ((1 + B).det.re) - (B.trace).re| ≤ frobeniusNormSq B :=
    fun B hB hOp => hermitian_log_det_one_add_bound B hB hOp
  have hLogDetHessian :
      ε ≤ 1 / 2 →
        |Real.log (H.det.re) - Real.log (H₀.det.re) - ((hermitianInv H₀ hH₀ * δH).trace).re| ≤
          frobeniusNormSq A ∧
        frobeniusNormSq A ≤ c₀⁻¹ ^ 2 * frobeniusNormSq δH ∧
        |Real.log (H.det.re) - Real.log (H₀.det.re) - ((hermitianInv H₀ hH₀ * δH).trace).re| ≤
          c₀⁻¹ ^ 2 * frobeniusNormSq δH := by
    intro hεHalf
    have hAOp : ∀ v : Fin d → ℂ, fiberNorm (A *ᵥ v) ≤ (1 / 2 : ℝ) * fiberNorm v := by
      intro v
      set U : Matrix.unitaryGroup (Fin d) ℂ := hA.eigenvectorUnitary
      set c : Fin d → ℂ := (U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ v
      have hSpecA := hermitian_spectral_decomp A hA
      have hNormC : fiberNormSq c = fiberNormSq v := by
        have hInv : (U⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := rfl
        simpa [c, hInv] using fiberNormSq_unitary U⁻¹ v
      have hAvSq : fiberNormSq (A *ᵥ v) = ∑ j : Fin d, (hA.eigenvalues j) ^ 2 * ‖c j‖ ^ 2 := by
        conv_lhs => rw [hSpecA]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, fiberNormSq_unitary, ← Matrix.mulVec_mulVec]
        change fiberNormSq (Matrix.diagonal (fun j : Fin d => (hA.eigenvalues j : ℂ)) *ᵥ c) = _
        unfold fiberNormSq
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      have hSqLe : fiberNormSq (A *ᵥ v) ≤ (1 / 2 : ℝ) ^ 2 * fiberNormSq v := by
        rw [hAvSq, ← hNormC]
        unfold fiberNormSq
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hE : (hA.eigenvalues j) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have h1 : |hA.eigenvalues j| ≤ 1 / 2 := (hEigALe j).trans hεHalf
          have h2 : |hA.eigenvalues j| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
          simpa [sq_abs] using h2
        exact mul_le_mul_of_nonneg_right hE (sq_nonneg _)
      unfold fiberNorm
      calc
        Real.sqrt (fiberNormSq (A *ᵥ v))
            ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2 * fiberNormSq v) := Real.sqrt_le_sqrt hSqLe
        _ = (1 / 2 : ℝ) * Real.sqrt (fiberNormSq v) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have hBoundA := (hLogDetGeneral A hA hAOp).2.2.2.2
    have hTrEq : (hermitianInv H₀ hH₀ * δH).trace = A.trace := by
      have hInvSq := hermitianInvSqrt_mul_self H₀ hH₀ (fun j => (hEigH0Pos j).le)
      rw [← hInvSq, Matrix.mul_assoc, Matrix.trace_mul_comm]
    have hLogDiff : Real.log (H.det.re) - Real.log (H₀.det.re) = Real.log ((1 + A).det.re) := by
      rw [hDetHRe, Real.log_mul hDetH0Pos.ne' hDet1APos.ne']
      ring
    have hFrobLe := frobeniusNormSq_invSqrt_conj_le H₀ δH hH₀ hc₀ hEigH0Ge
    rw [hLogDiff, hTrEq]
    exact ⟨hBoundA, hFrobLe, hBoundA.trans hFrobLe⟩
  have hInvId := hermitian_mul_inv H₀ hH₀ hEigH0Pos
  exact ⟨hLoewner,
    ⟨hEigH0Ge, hEigHGe, hEigALe, exists_monotone_perm hH₀.eigenvalues,
      exists_monotone_perm hH.eigenvalues, hOstrowski⟩,
    ⟨hInvId.1, hInvId.2, hDetH0Im, hDetH0Pos, hDetHIm, hDetHPos, hDetSandwichL, hDetSandwichU⟩,
    ⟨hLogDetGeneral, hLogDetHessian⟩⟩

/-! ## Section 4: Tomboulis Reflection-Positive Multi-Scale Block-Decimation Gap Transfer -/

/-- Reflection-positive block-decimation pullback of an OS Hermitian form `B` along a finite
    non-negatively weighted family of linear block-observable embeddings `J : I → (V' →ₗ[ℂ] V)`. -/
def decimateOSForm {V V' I : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [Fintype I]
    (B : OSHermitianForm V) (w : I → ℝ) (hw : ∀ i : I, 0 ≤ w i)
    (J : I → (V' →ₗ[ℂ] V)) : OSHermitianForm V' where
  form f g := ∑ i : I, (w i : ℂ) * B.form (J i f) (J i g)
  self_re_nonneg f := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hw i) (B.self_re_nonneg (J i f))
  self_im_zero f := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, B.self_im_zero,
      mul_zero, zero_mul, add_zero]
  conj_symm f g := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← B.conj_symm]
  add_left f₁ f₂ g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, B.add_left, mul_add]
  smul_left c f g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, B.smul_left]
    ring
  add_right f g₁ g₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, B.add_right, mul_add]
  smul_right c f g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, B.smul_right]
    ring

/-- Single-step Tomboulis renormalized mass-gap map with blocking factor `b ≥ 1` and block-overlap
    contraction `η ∈ (0, 1]`:
    `γ' = -log(1 - η (1 - exp(-b γ)))`. -/
def tomboulisGapStep (b : ℕ) (η γ : ℝ) : ℝ :=
  -Real.log (1 - η * (1 - Real.exp (-(b : ℝ) * γ)))

/-- Recursively renormalized spectral gap `γ_k` after `k` successive Tomboulis block-decimation
    steps starting from base gap `γ₀`. -/
def tomboulisRenormalizedGap (b : ℕ → ℕ) (η : ℕ → ℝ) (γ₀ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | k + 1 => tomboulisGapStep (b k) (η k) (tomboulisRenormalizedGap b η γ₀ k)

/-- Multi-scale hierarchy of complex positive-time observable spaces, centered subspaces, and
    reflection-positive coarse-graining kernels generating the `k`-times decimated effective OS
    forms recursively from the base reflection-positive form `baseForm`. -/
structure TomboulisDecimationTower where
  /-- Observable space at decimation scale `k`. -/
  space : ℕ → Type
  /-- Additive group structure at scale `k`. -/
  addCommGroup : ∀ k : ℕ, AddCommGroup (space k)
  /-- Complex vector-space structure at scale `k`. -/
  module : ∀ k : ℕ, @Module ℂ (space k) _ (addCommGroup k).toAddCommMonoid
  /-- Centered (vacuum-orthogonal) observable subspace at scale `k`. -/
  centered : ∀ k : ℕ, @Submodule ℂ (space k) _ (addCommGroup k).toAddCommMonoid (module k)
  /-- Base (`k = 0`) reflection-positive OS Hermitian form. -/
  baseForm : @OSHermitianForm (space 0) (addCommGroup 0) (module 0)
  /-- Finite decimation branch index set at step `k → k + 1`. -/
  branch : ℕ → Type
  /-- Finiteness of the decimation branch index set. -/
  branchFintype : ∀ k : ℕ, Fintype (branch k)
  /-- Non-negative reflection-positive decimation weights at step `k`. -/
  weight : ∀ k : ℕ, branch k → ℝ
  /-- Non-negativity of all decimation weights. -/
  weight_nonneg : ∀ (k : ℕ) (i : branch k), 0 ≤ weight k i
  /-- Linear coarse-to-fine pullback maps at step `k`. -/
  pullback : ∀ k : ℕ, branch k →
    (@LinearMap ℂ ℂ _ _ (RingHom.id ℂ) (space (k + 1)) (space k)
      (addCommGroup (k + 1)).toAddCommMonoid (addCommGroup k).toAddCommMonoid
      (module (k + 1)) (module k))
  /-- Pullbacks preserve the centered (connected) observable subspace. -/
  pullback_centered : ∀ (k : ℕ) (i : branch k) (f : space (k + 1)),
    f ∈ centered (k + 1) → pullback k i f ∈ centered k
  /-- Scale blocking factor `b_k ≥ 1` at step `k` (e.g. `b_k = 2`). -/
  blockFactor : ℕ → ℕ
  /-- Every blocking factor is at least `1`. -/
  blockFactor_pos : ∀ k : ℕ, 1 ≤ blockFactor k
  /-- Explicit block-overlap contraction parameter `η_k ∈ (0, 1)`. -/
  overlap : ℕ → ℝ
  /-- Positivity `0 < η_k`. -/
  overlap_pos : ∀ k : ℕ, 0 < overlap k
  /-- Strict upper bound `η_k < 1`. -/
  overlap_lt_one : ∀ k : ℕ, overlap k < 1

attribute [instance] TomboulisDecimationTower.addCommGroup
attribute [instance] TomboulisDecimationTower.module
attribute [instance] TomboulisDecimationTower.branchFintype

/-- Recursively constructed `k`-times decimated reflection-positive OS Hermitian form on
    `tower.space k`. -/
def towerForm (tower : TomboulisDecimationTower) :
    ∀ k : ℕ, OSHermitianForm (tower.space k)
  | 0 => tower.baseForm
  | k + 1 =>
    decimateOSForm (towerForm tower k) (tower.weight k) (tower.weight_nonneg k) (tower.pullback k)

/-- Family of symmetric positive-semidefinite transfer semigroups on a `TomboulisDecimationTower`
    satisfying the multi-scale Tomboulis block-overlap decimation transfer inequality. -/
structure TomboulisTransferFamily (tower : TomboulisDecimationTower) where
  /-- Symmetric OS linear transfer semigroup at scale `k`. -/
  semigroup : ∀ k : ℕ, OSLinearSemigroup (towerForm tower k)
  /-- Transfer semigroup preserves the centered observable subspace. -/
  centered_invariant : ∀ (k n : ℕ) (f : tower.space k),
    f ∈ tower.centered k → (semigroup k).step n f ∈ tower.centered k
  /-- Positivity of the 1-step transfer operator on centered observables (Osterwalder-Seiler /
      Tomboulis reflection positivity). -/
  step_one_nonneg : ∀ (k : ℕ) (f : tower.space k),
    f ∈ tower.centered k → 0 ≤ ((towerForm tower k).form f ((semigroup k).step 1 f)).re
  /-- Tomboulis block-overlap transfer inequality linking scale `k + 1` to `b_k` steps at scale `k`. -/
  decimation_transfer_le : ∀ (k : ℕ) (f : tower.space (k + 1)),
    f ∈ tower.centered (k + 1) →
      ((towerForm tower (k + 1)).form f ((semigroup (k + 1)).step 1 f)).re ≤
        (1 - tower.overlap k) * ((towerForm tower (k + 1)).form f f).re +
          tower.overlap k * ∑ i : tower.branch k,
            tower.weight k i *
              ((towerForm tower k).form (tower.pullback k i f)
                ((semigroup k).step (tower.blockFactor k) (tower.pullback k i f))).re

private lemma os_cauchy_schwarz_general {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (f g : V) :
    ‖B.form f g‖ ^ 2 ≤ (B.form f f).re * (B.form g g).re := by
  set z : ℂ := B.form f g
  set d : ℝ := (B.form f f).re
  set a : ℝ := (B.form g g).re
  set b : ℝ := ‖z‖ ^ 2
  have ha0 : 0 ≤ a := B.self_re_nonneg g
  have hb0 : 0 ≤ b := sq_nonneg _
  have hQuad : ∀ t : ℝ, 0 ≤ d + 2 * t * b + t ^ 2 * b * a := by
    intro t
    set s : ℂ := (t : ℂ) * starRingEnd ℂ z
    have hPos : 0 ≤ (B.form (f + s • g) (f + s • g)).re := B.self_re_nonneg (f + s • g)
    have hExp :
        B.form (f + s • g) (f + s • g) =
          B.form f f + s * z + starRingEnd ℂ s * starRingEnd ℂ z +
            (starRingEnd ℂ s * s) * B.form g g := by
      rw [B.add_left, B.add_right, B.add_right,
        B.smul_right, B.smul_left, B.smul_left, B.smul_right, B.conj_symm g f]
      ring
    have hsz : s * z = ((t * b : ℝ) : ℂ) := by
      have hNorm : starRingEnd ℂ z * z = (b : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      calc
        s * z = (t : ℂ) * (starRingEnd ℂ z * z) := by simp [s, mul_assoc]
        _ = (t : ℂ) * (b : ℂ) := by rw [hNorm]
        _ = ((t * b : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
    have hss : starRingEnd ℂ s * s = ((t ^ 2 * b : ℝ) : ℂ) := by
      have hNorm : z * starRingEnd ℂ z = (b : ℂ) := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow]
      calc
        starRingEnd ℂ s * s = ((t : ℂ) * (t : ℂ)) * (z * starRingEnd ℂ z) := by
          simp only [s, map_mul, Complex.conj_ofReal, Complex.conj_conj]
          ring
        _ = ((t ^ 2 : ℝ) : ℂ) * (b : ℂ) := by rw [hNorm, ← Complex.ofReal_mul, ← sq]
        _ = ((t ^ 2 * b : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
    have hRe : (B.form (f + s • g) (f + s • g)).re = d + 2 * t * b + t ^ 2 * b * a := by
      rw [hExp, hsz, hss]
      have hConj : (starRingEnd ℂ s * starRingEnd ℂ z).re = t * b := by
        rw [← map_mul, hsz, Complex.conj_ofReal, Complex.ofReal_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        hConj, B.self_im_zero g, d, a]
      ring
    linarith
  rcases eq_or_lt_of_le ha0 with haEq | haPos
  · have hbEq : b = 0 := by
      by_contra hbNe
      have hbPos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbNe)
      have hEval := hQuad (-(d + 1) / (2 * b))
      rw [← haEq] at hEval
      have hSimp :
          d + 2 * (-(d + 1) / (2 * b)) * b + (-(d + 1) / (2 * b)) ^ 2 * b * 0 = -1 := by
        field_simp [hbPos.ne']
        ring
      linarith
    rw [hbEq, ← haEq]
    norm_num
  · have hEval := hQuad (-(1 / a))
    have hSimp :
        d + 2 * (-(1 / a)) * b + (-(1 / a)) ^ 2 * b * a = d - b / a := by
      field_simp [haPos.ne']
      ring
    have hSub : 0 ≤ d - b / a := by linarith
    have hDiv : b / a ≤ d := by linarith
    exact (div_le_iff₀ haPos).mp hDiv

private lemma os_semigroup_step_one_norm_contraction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (T : OSLinearSemigroup B) (W : Submodule ℂ V)
    (hInv : ∀ (n : ℕ) (f : V), f ∈ W → T.step n f ∈ W)
    (hPos1 : ∀ f : V, f ∈ W → 0 ≤ (B.form f (T.step 1 f)).re)
    {r : ℝ} (hr : 0 ≤ r)
    (hGap1 : ∀ f : V, f ∈ W → (B.form f (T.step 1 f)).re ≤ r * (B.form f f).re)
    (f : V) (hf : f ∈ W) :
    (B.form (T.step 1 f) (T.step 1 f)).re ≤ r ^ 2 * (B.form f f).re := by
  let A : OSHermitianForm W :=
    { form := fun u v => B.form u.1 (T.step 1 v.1)
      self_re_nonneg := fun u => hPos1 u.1 u.2
      self_im_zero := fun u => by
        have hSym := T.step_symm 1 u.1 u.1
        have hConj := B.conj_symm u.1 (T.step 1 u.1)
        have hEq : B.form u.1 (T.step 1 u.1) = starRingEnd ℂ (B.form u.1 (T.step 1 u.1)) := by
          calc
            B.form u.1 (T.step 1 u.1) = starRingEnd ℂ (B.form (T.step 1 u.1) u.1) := hConj
            _ = starRingEnd ℂ (B.form u.1 (T.step 1 u.1)) := by rw [hSym]
        have hIm := congrArg Complex.im hEq
        simp only [Complex.conj_im] at hIm
        linarith
      conj_symm := fun u v => by
        rw [B.conj_symm, T.step_symm]
      add_left := fun u₁ u₂ v => B.add_left u₁.1 u₂.1 (T.step 1 v.1)
      smul_left := fun c u v => B.smul_left c u.1 (T.step 1 v.1)
      add_right := fun u v₁ v₂ => by
        change B.form u.1 (T.step 1 (v₁.1 + v₂.1)) = _
        rw [map_add, B.add_right]
      smul_right := fun c u v => by
        change B.form u.1 (T.step 1 (c • v.1)) = _
        rw [map_smul, B.smul_right] }
  let u : W := ⟨f, hf⟩
  let Tu : W := ⟨T.step 1 f, hInv 1 f hf⟩
  have hCS := os_cauchy_schwarz_general A u Tu
  have hATu : A.form u Tu = B.form (T.step 1 f) (T.step 1 f) := by
    change B.form f (T.step 1 (T.step 1 f)) = B.form (T.step 1 f) (T.step 1 f)
    rw [← T.step_symm 1 f (T.step 1 f)]
  have hNormEq : ‖A.form u Tu‖ = (B.form (T.step 1 f) (T.step 1 f)).re := by
    rw [hATu]
    have hReal : B.form (T.step 1 f) (T.step 1 f) =
        (((B.form (T.step 1 f) (T.step 1 f)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · exact (Complex.ofReal_re _).symm
      · simp [B.self_im_zero]
    conv_lhs => rw [hReal]
    rw [Complex.norm_real, Real.norm_of_nonneg (B.self_re_nonneg _)]
  rw [hNormEq] at hCS
  have hRhs1 : (A.form u u).re ≤ r * (B.form f f).re := hGap1 f hf
  have hRhs2 : (A.form Tu Tu).re ≤ r * (B.form (T.step 1 f) (T.step 1 f)).re :=
    hGap1 (T.step 1 f) (hInv 1 f hf)
  have hProdLe : (A.form u u).re * (A.form Tu Tu).re ≤
      (r * (B.form f f).re) * (r * (B.form (T.step 1 f) (T.step 1 f)).re) :=
    mul_le_mul hRhs1 hRhs2 (hPos1 _ (hInv 1 f hf)) (mul_nonneg hr (B.self_re_nonneg f))
  have hSqLe : ((B.form (T.step 1 f) (T.step 1 f)).re) ^ 2 ≤
      (r ^ 2 * (B.form f f).re) * (B.form (T.step 1 f) (T.step 1 f)).re := by
    have hTrans := hCS.trans hProdLe
    nlinarith
  rcases eq_or_lt_of_le (B.self_re_nonneg (T.step 1 f)) with h0 | hPos
  · rw [← h0]
    exact mul_nonneg (sq_nonneg r) (B.self_re_nonneg f)
  · nlinarith

private lemma os_semigroup_n_step_clustering {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : OSHermitianForm V) (T : OSLinearSemigroup B) (W : Submodule ℂ V)
    (hInv : ∀ (n : ℕ) (f : V), f ∈ W → T.step n f ∈ W)
    (hPos1 : ∀ f : V, f ∈ W → 0 ≤ (B.form f (T.step 1 f)).re)
    {γ : ℝ}
    (hGap1 : ∀ f : V, f ∈ W → (B.form f (T.step 1 f)).re ≤ Real.exp (-γ) * (B.form f f).re) :
    (∀ (n : ℕ) (f : V), f ∈ W →
      (B.form (T.step n f) (T.step n f)).re ≤
        Real.exp (-2 * (n : ℝ) * γ) * (B.form f f).re) ∧
    (∀ (n : ℕ) (f : V), f ∈ W →
      0 ≤ (B.form f (T.step n f)).re ∧
      (B.form f (T.step n f)).re ≤ Real.exp (-(n : ℝ) * γ) * (B.form f f).re) ∧
    (∀ (n : ℕ) (f g : V), f ∈ W → g ∈ W →
      ‖B.form f (T.step n g)‖ ≤
        Real.exp (-(n : ℝ) * γ) * Real.sqrt ((B.form f f).re * (B.form g g).re)) := by
  have hNormN : ∀ (n : ℕ) (f : V), f ∈ W →
      (B.form (T.step n f) (T.step n f)).re ≤
        Real.exp (-2 * (n : ℝ) * γ) * (B.form f f).re := by
    intro n
    induction n with
    | zero =>
      intro f _
      simp [T.step_zero]
    | succ m ih =>
      intro f hf
      have hComp : T.step (m + 1) f = T.step 1 (T.step m f) := by
        have hAdd : m + 1 = 1 + m := by omega
        rw [hAdd, T.step_add 1 m]
        rfl
      rw [hComp]
      have hStep1 := os_semigroup_step_one_norm_contraction B T W hInv hPos1
        (Real.exp_pos (-γ)).le hGap1 (T.step m f) (hInv m f hf)
      have hStepM := ih f hf
      have hExpComb : Real.exp (-γ) ^ 2 * Real.exp (-2 * (m : ℝ) * γ) =
          Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * γ) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
      calc
        (B.form (T.step 1 (T.step m f)) (T.step 1 (T.step m f))).re
            ≤ Real.exp (-γ) ^ 2 * (B.form (T.step m f) (T.step m f)).re := hStep1
        _ ≤ Real.exp (-γ) ^ 2 * (Real.exp (-2 * (m : ℝ) * γ) * (B.form f f).re) :=
            mul_le_mul_of_nonneg_left hStepM (sq_nonneg _)
        _ = (Real.exp (-γ) ^ 2 * Real.exp (-2 * (m : ℝ) * γ)) * (B.form f f).re := by ring
        _ = Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * γ) * (B.form f f).re := by rw [hExpComb]
  have hCluster : ∀ (n : ℕ) (f g : V), f ∈ W → g ∈ W →
      ‖B.form f (T.step n g)‖ ≤
        Real.exp (-(n : ℝ) * γ) * Real.sqrt ((B.form f f).re * (B.form g g).re) := by
    intro n f g _ hg
    have hCS := os_cauchy_schwarz_general B f (T.step n g)
    have hG := hNormN n g hg
    have hProd : (B.form f f).re * (B.form (T.step n g) (T.step n g)).re ≤
        (Real.exp (-(n : ℝ) * γ)) ^ 2 * ((B.form f f).re * (B.form g g).re) := by
      have hExpSq : (Real.exp (-(n : ℝ) * γ)) ^ 2 = Real.exp (-2 * (n : ℝ) * γ) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hExpSq]
      have hMul := mul_le_mul_of_nonneg_left hG (B.self_re_nonneg f)
      linarith
    calc
      ‖B.form f (T.step n g)‖
          = Real.sqrt (‖B.form f (T.step n g)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.exp (-(n : ℝ) * γ)) ^ 2 * ((B.form f f).re * (B.form g g).re)) :=
          Real.sqrt_le_sqrt (hCS.trans hProd)
      _ = Real.exp (-(n : ℝ) * γ) * Real.sqrt ((B.form f f).re * (B.form g g).re) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hPosAndUpper : ∀ (n : ℕ) (f : V), f ∈ W →
      0 ≤ (B.form f (T.step n f)).re ∧
      (B.form f (T.step n f)).re ≤ Real.exp (-(n : ℝ) * γ) * (B.form f f).re := by
    intro n f hf
    have hPosN : 0 ≤ (B.form f (T.step n f)).re := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hEq : T.step (2 * m) f = T.step m (T.step m f) := by
          have h2 : 2 * m = m + m := by omega
          rw [h2, T.step_add m m]
          rfl
        rw [hEq, ← T.step_symm m f (T.step m f)]
        exact B.self_re_nonneg _
      · have hEq : T.step (2 * m + 1) f = T.step m (T.step 1 (T.step m f)) := by
          have hSplit : 2 * m + 1 = m + (1 + m) := by omega
          rw [hSplit, T.step_add m (1 + m), T.step_add 1 m]
          rfl
        rw [hEq, ← T.step_symm m f (T.step 1 (T.step m f))]
        exact hPos1 (T.step m f) (hInv m f hf)
    have hUpN : (B.form f (T.step n f)).re ≤ Real.exp (-(n : ℝ) * γ) * (B.form f f).re := by
      have hC := hCluster n f f hf hf
      have hSqrt : Real.sqrt ((B.form f f).re * (B.form f f).re) = (B.form f f).re := by
        rw [← sq, Real.sqrt_sq (B.self_re_nonneg f)]
      rw [hSqrt] at hC
      exact (Complex.re_le_norm _).trans hC
    exact ⟨hPosN, hUpN⟩
  exact ⟨hNormN, hPosAndUpper, hCluster⟩

private lemma tomboulisGapStep_properties {b : ℕ} (hb : 1 ≤ b) {η γ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ : 0 < γ) :
    let lam : ℝ := 1 - η * (1 - Real.exp (-(b : ℝ) * γ))
    0 < lam ∧ lam < 1 ∧
    0 < tomboulisGapStep b η γ ∧
    Real.exp (-tomboulisGapStep b η γ) = lam ∧
    η * (1 - Real.exp (-(b : ℝ) * γ)) ≤ tomboulisGapStep b η γ := by
  intro lam
  have hbReal : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbγPos : 0 < (b : ℝ) * γ := mul_pos (by linarith) hγ
  have hExpPos : 0 < Real.exp (-(b : ℝ) * γ) := Real.exp_pos _
  have hExpLt1 : Real.exp (-(b : ℝ) * γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hOneSubPos : 0 < 1 - Real.exp (-(b : ℝ) * γ) := by linarith
  have hOneSubLt1 : 1 - Real.exp (-(b : ℝ) * γ) < 1 := by linarith
  have hProdPos : 0 < η * (1 - Real.exp (-(b : ℝ) * γ)) := mul_pos hη0 hOneSubPos
  have hProdLt1 : η * (1 - Real.exp (-(b : ℝ) * γ)) < 1 := by
    calc
      η * (1 - Real.exp (-(b : ℝ) * γ))
          ≤ 1 * (1 - Real.exp (-(b : ℝ) * γ)) := mul_le_mul_of_nonneg_right hη1 hOneSubPos.le
      _ < 1 := by linarith
  have hLamPos : 0 < lam := by dsimp only [lam]; linarith
  have hLamLt1 : lam < 1 := by dsimp only [lam]; linarith
  have hGapPos : 0 < tomboulisGapStep b η γ := by
    unfold tomboulisGapStep
    have hLogNeg : Real.log lam < 0 := Real.log_neg hLamPos hLamLt1
    linarith
  have hExpGap : Real.exp (-tomboulisGapStep b η γ) = lam := by
    unfold tomboulisGapStep
    rw [neg_neg]
    exact Real.exp_log hLamPos
  have hElem : η * (1 - Real.exp (-(b : ℝ) * γ)) ≤ tomboulisGapStep b η γ := by
    unfold tomboulisGapStep
    have hLogLe : Real.log lam ≤ lam - 1 := Real.log_le_sub_one_of_pos hLamPos
    dsimp only [lam] at hLogLe
    linarith
  exact ⟨hLamPos, hLamLt1, hGapPos, hExpGap, hElem⟩

private lemma tomboulisGapStep_mono {b : ℕ} (hb : 1 ≤ b) {η₁ η₂ γ : ℝ}
    (hη₁ : 0 < η₁) (hηLe : η₁ ≤ η₂) (hη₂ : η₂ ≤ 1) (hγ : 0 < γ) :
    tomboulisGapStep b η₁ γ ≤ tomboulisGapStep b η₂ γ := by
  have hP1 := tomboulisGapStep_properties hb hη₁ (hηLe.trans hη₂) hγ
  have hP2 := tomboulisGapStep_properties hb (lt_of_lt_of_le hη₁ hηLe) hη₂ hγ
  have hbReal : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hOneSubPos : 0 ≤ 1 - Real.exp (-(b : ℝ) * γ) := by
    have : Real.exp (-(b : ℝ) * γ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hLamLe : 1 - η₂ * (1 - Real.exp (-(b : ℝ) * γ)) ≤
      1 - η₁ * (1 - Real.exp (-(b : ℝ) * γ)) := by
    have := mul_le_mul_of_nonneg_right hηLe hOneSubPos
    linarith
  unfold tomboulisGapStep
  have hLogLe := Real.log_le_log hP2.1 hLamLe
  linarith

private lemma tomboulisGapStep_at_one {b : ℕ} {γ : ℝ} :
    tomboulisGapStep b 1 γ = (b : ℝ) * γ := by
  unfold tomboulisGapStep
  have hSimp : 1 - 1 * (1 - Real.exp (-(b : ℝ) * γ)) = Real.exp (-(b : ℝ) * γ) := by ring
  rw [hSimp, Real.log_exp]
  ring

private def concreteTwoStateOSForm : OSHermitianForm (Fin 2 → ℂ) where
  form u v := fiberInner u v
  self_re_nonneg u := by rw [fiberInner_self_re]; exact fiberNormSq_nonneg u
  self_im_zero u := fiberInner_self_im u
  conj_symm u v := fiberInner_conj_symm u v
  add_left u₁ u₂ v := fiberInner_add_left u₁ u₂ v
  smul_left c u v := fiberInner_smul_left c u v
  add_right u v₁ v₂ := fiberInner_add_right u v₁ v₂
  smul_right c u v := fiberInner_smul_right c u v

private def concreteCenteredSubmodule : Submodule ℂ (Fin 2 → ℂ) where
  carrier := { u : Fin 2 → ℂ | u 0 = 0 }
  add_mem' := fun {u v} hu hv => by
    change u 0 = 0 at hu
    change v 0 = 0 at hv
    change u 0 + v 0 = 0
    simp [hu, hv]
  zero_mem' := rfl
  smul_mem' := fun c {u} hu => by
    change u 0 = 0 at hu
    change c * u 0 = 0
    simp [hu]

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private def concreteScaleSemigroup (γVal : ℝ) : OSLinearSemigroup concreteTwoStateOSForm where
  step n :=
    { toFun := fun u i =>
        if i = 0 then u 0 else ((Real.exp (-(n : ℝ) * γVal) : ℝ) : ℂ) * u 1
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c u => by
        ext i
        fin_cases i <;> simp; ring }
  step_zero := by
    ext u i
    fin_cases i <;> simp
  step_add m n := by
    apply LinearMap.ext
    intro u
    funext i
    fin_cases i
    · simp
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, fin2_one_ne_zero,
        ↓reduceIte, Nat.cast_add]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have hArg : -((m : ℝ) + (n : ℝ)) * γVal = -(m : ℝ) * γVal + -(n : ℝ) * γVal := by ring
      rw [hArg]
  step_symm n u v := by
    unfold concreteTwoStateOSForm fiberInner
    simp only [Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, fin2_one_ne_zero]
    rw [map_mul, Complex.conj_ofReal]
    ring

private def concreteTwoStateTower (η : ℕ → ℝ) (hη0 : ∀ k, 0 < η k) (hη1 : ∀ k, η k < 1) :
    TomboulisDecimationTower where
  space _ := Fin 2 → ℂ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  centered _ := concreteCenteredSubmodule
  baseForm := concreteTwoStateOSForm
  branch _ := Unit
  branchFintype _ := inferInstance
  weight _ _ := 1
  weight_nonneg _ _ := zero_le_one
  pullback _ _ := LinearMap.id
  pullback_centered _ _ _ hf := hf
  blockFactor _ := 2
  blockFactor_pos _ := by omega
  overlap := η
  overlap_pos := hη0
  overlap_lt_one := hη1

private lemma concreteTwoStateTower_form_eq (η : ℕ → ℝ)
    (hη0 : ∀ k, 0 < η k) (hη1 : ∀ k, η k < 1) (k : ℕ) :
    towerForm (concreteTwoStateTower η hη0 hη1) k = concreteTwoStateOSForm := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change decimateOSForm (towerForm (concreteTwoStateTower η hη0 hη1) m)
      (fun _ : Unit => (1 : ℝ)) _ (fun _ : Unit => LinearMap.id) = concreteTwoStateOSForm
    rw [ih]
    cases hB : concreteTwoStateOSForm with
    | mk f _ _ _ _ _ _ _ =>
      unfold decimateOSForm
      congr 1
      funext u v
      simp

private def concreteTwoStateFamily {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (η : ℕ → ℝ) (hη0 : ∀ k, 0 < η k) (hη1 : ∀ k, η k < 1) :
    TomboulisTransferFamily (concreteTwoStateTower η hη0 hη1) where
  semigroup k :=
    (concreteTwoStateTower_form_eq η hη0 hη1 k).symm ▸
      concreteScaleSemigroup (tomboulisRenormalizedGap (fun _ => 2) η γ₀ k)
  centered_invariant k n f hf := by
    have hEq := concreteTwoStateTower_form_eq η hη0 hη1 k
    have hStep : ∀ (B : OSHermitianForm (Fin 2 → ℂ)) (h : B = concreteTwoStateOSForm),
        ((h.symm ▸ concreteScaleSemigroup
          (tomboulisRenormalizedGap (fun _ => 2) η γ₀ k) : OSLinearSemigroup B).step n f) 0 = 0 := by
      rintro _ rfl
      exact hf
    exact hStep (towerForm (concreteTwoStateTower η hη0 hη1) k) hEq
  step_one_nonneg k f hf := by
    have hEq := concreteTwoStateTower_form_eq η hη0 hη1 k
    have hAux : ∀ (B : OSHermitianForm (Fin 2 → ℂ)) (h : B = concreteTwoStateOSForm),
        0 ≤ (B.form f ((h.symm ▸ concreteScaleSemigroup
          (tomboulisRenormalizedGap (fun _ => 2) η γ₀ k) : OSLinearSemigroup B).step 1 f)).re := by
      rintro _ rfl
      change 0 ≤ (fiberInner f ((concreteScaleSemigroup
        (tomboulisRenormalizedGap (fun _ => 2) η γ₀ k)).step 1 f)).re
      unfold fiberInner concreteScaleSemigroup
      have hf0 : f 0 = 0 := hf
      simp only [Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
        fin2_one_ne_zero, hf0, map_zero, zero_mul, zero_add]
      have hMul : starRingEnd ℂ (f 1) *
          (((Real.exp (-(1 : ℕ) * tomboulisRenormalizedGap (fun _ => 2) η γ₀ k) : ℝ) : ℂ) * f 1) =
          (((Real.exp (-(1 : ℕ) * tomboulisRenormalizedGap (fun _ => 2) η γ₀ k) *
            ‖f 1‖ ^ 2 : ℝ)) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
        ring
      rw [hMul, Complex.ofReal_re]
      exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    exact hAux (towerForm (concreteTwoStateTower η hη0 hη1) k) hEq
  decimation_transfer_le k f hf := by
    let T := concreteTwoStateTower η hη0 hη1
    have hGapPos : ∀ m : ℕ, 0 < tomboulisRenormalizedGap (fun _ => 2) η γ₀ m := by
      intro m
      induction m with
      | zero => exact hγ₀
      | succ j ih =>
        exact (tomboulisGapStep_properties (b := 2) (by omega) (hη0 j) (hη1 j).le ih).2.2.1
    have hExpEq :=
      (tomboulisGapStep_properties (b := 2) (by omega) (hη0 k) (hη1 k).le (hGapPos k)).2.2.2.1
    have hEqk : towerForm T k = concreteTwoStateOSForm := concreteTwoStateTower_form_eq η hη0 hη1 k
    have hEqk1 : towerForm T (k + 1) = concreteTwoStateOSForm :=
      concreteTwoStateTower_form_eq η hη0 hη1 (k + 1)
    let f' : Fin 2 → ℂ := f
    have hf0 : f' 0 = 0 := hf
    have hMain : ∀ (B₁ B₀ : OSHermitianForm (Fin 2 → ℂ))
        (h₁ : B₁ = concreteTwoStateOSForm) (h₀ : B₀ = concreteTwoStateOSForm),
        (B₁.form f' ((h₁.symm ▸ concreteScaleSemigroup
          (tomboulisRenormalizedGap (fun _ => 2) η γ₀ (k + 1)) : OSLinearSemigroup B₁).step 1 f')).re ≤
        (1 - η k) * (B₁.form f' f').re +
          η k * ∑ _i : Unit, (1 : ℝ) *
            (B₀.form f' ((h₀.symm ▸ concreteScaleSemigroup
              (tomboulisRenormalizedGap (fun _ => 2) η γ₀ k) : OSLinearSemigroup B₀).step 2 f')).re := by
      rintro _ _ rfl rfl
      have hEvalStep : ∀ (m n : ℕ),
          (concreteTwoStateOSForm.form f'
            ((concreteScaleSemigroup (tomboulisRenormalizedGap (fun _ => 2) η γ₀ m)).step n f')).re =
          Real.exp (-(n : ℝ) * tomboulisRenormalizedGap (fun _ => 2) η γ₀ m) * ‖f' 1‖ ^ 2 := by
        intro m n
        change (fiberInner f' ((concreteScaleSemigroup
          (tomboulisRenormalizedGap (fun _ => 2) η γ₀ m)).step n f')).re = _
        unfold fiberInner concreteScaleSemigroup
        simp only [Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
          fin2_one_ne_zero, hf0, map_zero, zero_mul, zero_add]
        have hMul : starRingEnd ℂ (f' 1) *
            (((Real.exp (-(n : ℝ) * tomboulisRenormalizedGap (fun _ => 2) η γ₀ m) : ℝ) : ℂ) * f' 1) =
            (((Real.exp (-(n : ℝ) * tomboulisRenormalizedGap (fun _ => 2) η γ₀ m) *
              ‖f' 1‖ ^ 2 : ℝ)) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
          ring
        rw [hMul, Complex.ofReal_re]
      have hSelf : (concreteTwoStateOSForm.form f' f').re = ‖f' 1‖ ^ 2 := by
        change (fiberInner f' f').re = ‖f' 1‖ ^ 2
        rw [fiberInner_self_re]
        simp [fiberNormSq, Fin.sum_univ_two, hf0]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul]
      rw [hEvalStep (k + 1) 1, hEvalStep k 2, hSelf]
      have hExp1' : Real.exp (-((1 : ℕ) : ℝ) * tomboulisRenormalizedGap (fun _ => 2) η γ₀ (k + 1)) =
          1 - η k * (1 - Real.exp (-((2 : ℕ) : ℝ) * tomboulisRenormalizedGap (fun _ => 2) η γ₀ k)) := by
        simpa [tomboulisRenormalizedGap] using hExpEq
      rw [hExp1']
      linarith [show (1 - η k *
          (1 - Real.exp (-((2 : ℕ) : ℝ) * tomboulisRenormalizedGap (fun _ => 2) η γ₀ k))) * ‖f' 1‖ ^ 2 =
          (1 - η k) * ‖f' 1‖ ^ 2 +
            η k * (Real.exp (-((2 : ℕ) : ℝ) * tomboulisRenormalizedGap (fun _ => 2) η γ₀ k) *
              ‖f' 1‖ ^ 2) by ring]
    exact hMain (towerForm T (k + 1)) (towerForm T k) hEqk1 hEqk

/-- **Theorem 4 (Tomboulis Reflection-Positive Multi-Scale Block-Decimation Gap Transfer).**

    Scope: Proves conditional inductive gap propagation by induction on the decimation depth
    `k : ℕ`, given any `TomboulisDecimationTower` `tower`, any compatible `TomboulisTransferFamily
    tower` `family` satisfying per-scale 1-step transfer positivity (`step_one_nonneg`) and the
    single-step block-overlap transfer inequality (`decimation_transfer_le`), and any initial
    transfer spectral gap `γ₀ > 0` on centered observables `tower.centered 0`:
    1. Every `k`-times decimated effective OS form `towerForm tower k` remains reflection-positive
       (`0 ≤ ((towerForm tower k).form f f).re` and `((towerForm tower k).form f f).im = 0`).
    2. The recursively renormalized spectral gap `γ k = tomboulisRenormalizedGap tower.blockFactor
       tower.overlap γ₀ k` satisfies `0 < γ k` and the explicit elementary step lower bound
       `tower.overlap k * (1 - exp(-b_k γ_k)) ≤ γ (k + 1)`.
    3. At every scale `k : ℕ` and for every centered observable `f ∈ tower.centered k`:
       - One-step transfer contraction
         `Re B_k(f, T_k 1 f) ≤ exp(-γ_k) Re B_k(f, f)`,
       - Hamiltonian spectral-gap inequality
         `(1 - exp(-γ_k)) Re B_k(f, f) ≤ Re (B_k(f, f) - B_k(f, T_k 1 f))`.
    4. At every scale `k : ℕ`, every step `n : ℕ`, and all centered observables `f, g ∈ tower.centered k`:
       - Transfer positivity `0 ≤ Re B_k(f, T_k n f)`,
       - Diagonal exponential decay `Re B_k(f, T_k n f) ≤ exp(-n γ_k) Re B_k(f, f)`,
       - Off-diagonal connected clustering
         `‖B_k(f, T_k n g)‖ ≤ exp(-n γ_k) √(Re B_k(f, f) * Re B_k(g, g))`.
    5. Monotonicity of `tomboulisGapStep b η γ` in the overlap contraction `η ∈ (0, 1]` and exact
       scale-preserving limit `tomboulisGapStep b 1 γ = b * γ`.
    6. Concrete 2-state sharpness model witness: for every `γ₀ > 0` and every overlap sequence
       `η : ℕ → (0, 1)`, there exists an explicit `b_k = 2` 2-state decimation tower and transfer
       family satisfying the universal `k = 0` base-gap inequality on `T.centered 0` and achieving
       exact equality in the renormalized gap recursion at every scale `k : ℕ`.

    Does not prove: Derivation of `decimation_transfer_le`, `step_one_nonneg`, or explicit
    `η_k > 0` from a concrete 4D `SU(N)` Wilson/Migdal-Kadanoff plaquette decimation kernel,
    uniform `k → ∞` physical-scale mass-gap stability `inf_k (γ_k / (a₀ ∏_{j < k} b_j)) > 0`
    across the non-perturbative intermediate-coupling crossover `g ~ O(1)`, absence of a bulk
    phase transition in 4D `SU(N)` Wilson lattice gauge theory, or existence of a continuum 4D
    Yang-Mills quantum field theory (which remain the open Clay Millennium Problem). -/
theorem thm_tomboulis_reflection_positive_block_decimation_gap_transfer
    (tower : TomboulisDecimationTower) (family : TomboulisTransferFamily tower)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hBaseGap : ∀ f : tower.space 0, f ∈ tower.centered 0 →
      ((towerForm tower 0).form f ((family.semigroup 0).step 1 f)).re ≤
        Real.exp (-γ₀) * ((towerForm tower 0).form f f).re) :
    let γ : ℕ → ℝ := tomboulisRenormalizedGap tower.blockFactor tower.overlap γ₀
    (∀ (k : ℕ) (f : tower.space k),
      0 ≤ ((towerForm tower k).form f f).re ∧ ((towerForm tower k).form f f).im = 0) ∧
    (∀ k : ℕ,
      0 < γ k ∧
      tower.overlap k * (1 - Real.exp (-(tower.blockFactor k : ℝ) * γ k)) ≤ γ (k + 1) ∧
      (∀ f : tower.space k, f ∈ tower.centered k →
        ((towerForm tower k).form f ((family.semigroup k).step 1 f)).re ≤
          Real.exp (-γ k) * ((towerForm tower k).form f f).re) ∧
      (∀ f : tower.space k, f ∈ tower.centered k →
        (1 - Real.exp (-γ k)) * ((towerForm tower k).form f f).re ≤
          ((towerForm tower k).form f f -
            (towerForm tower k).form f ((family.semigroup k).step 1 f)).re) ∧
      (∀ (n : ℕ) (f : tower.space k), f ∈ tower.centered k →
        0 ≤ ((towerForm tower k).form f ((family.semigroup k).step n f)).re ∧
        ((towerForm tower k).form f ((family.semigroup k).step n f)).re ≤
          Real.exp (-(n : ℝ) * γ k) * ((towerForm tower k).form f f).re) ∧
      (∀ (n : ℕ) (f g : tower.space k), f ∈ tower.centered k → g ∈ tower.centered k →
        ‖(towerForm tower k).form f ((family.semigroup k).step n g)‖ ≤
          Real.exp (-(n : ℝ) * γ k) *
            Real.sqrt (((towerForm tower k).form f f).re *
              ((towerForm tower k).form g g).re))) ∧
    ((∀ (b : ℕ), 1 ≤ b → ∀ (η₁ η₂ γ' : ℝ),
        0 < η₁ → η₁ ≤ η₂ → η₂ ≤ 1 → 0 < γ' →
        tomboulisGapStep b η₁ γ' ≤ tomboulisGapStep b η₂ γ') ∧
      (∀ (b : ℕ) (γ' : ℝ), tomboulisGapStep b 1 γ' = (b : ℝ) * γ')) ∧
    (∀ (γInit : ℝ) (_hInit : 0 < γInit) (η : ℕ → ℝ)
        (_hη0 : ∀ k, 0 < η k) (_hη1 : ∀ k, η k < 1),
      ∃ (T : TomboulisDecimationTower) (F : TomboulisTransferFamily T),
        (∀ k, T.blockFactor k = 2 ∧ T.overlap k = η k) ∧
        (∀ f : T.space 0, f ∈ T.centered 0 →
          ((towerForm T 0).form f ((F.semigroup 0).step 1 f)).re ≤
            Real.exp (-γInit) * ((towerForm T 0).form f f).re) ∧
        ∀ k, ∃ e : T.space k, e ∈ T.centered k ∧ ((towerForm T k).form e e).re = 1 ∧
          ((towerForm T k).form e ((F.semigroup k).step 1 e)).re =
            Real.exp (-tomboulisRenormalizedGap T.blockFactor T.overlap γInit k) *
              ((towerForm T k).form e e).re) := by
  intro γ
  have hRP : ∀ (k : ℕ) (f : tower.space k),
      0 ≤ ((towerForm tower k).form f f).re ∧ ((towerForm tower k).form f f).im = 0 :=
    fun k f => ⟨(towerForm tower k).self_re_nonneg f, (towerForm tower k).self_im_zero f⟩
  have hInd : ∀ k : ℕ,
      0 < γ k ∧
      (∀ f : tower.space k, f ∈ tower.centered k →
        ((towerForm tower k).form f ((family.semigroup k).step 1 f)).re ≤
          Real.exp (-γ k) * ((towerForm tower k).form f f).re) := by
    intro k
    induction k with
    | zero =>
      exact ⟨hγ₀, hBaseGap⟩
    | succ m ih =>
      rcases ih with ⟨hγmPos, hGapM⟩
      have hClustM := os_semigroup_n_step_clustering (towerForm tower m) (family.semigroup m)
        (tower.centered m) (family.centered_invariant m) (family.step_one_nonneg m) hGapM
      have hStepProps := tomboulisGapStep_properties (tower.blockFactor_pos m)
        (tower.overlap_pos m) (tower.overlap_lt_one m).le hγmPos
      refine ⟨hStepProps.2.2.1, ?_⟩
      intro f hf
      have hDec := family.decimation_transfer_le m f hf
      have hSumBound :
          ∑ i : tower.branch m,
              tower.weight m i *
                ((towerForm tower m).form (tower.pullback m i f)
                  ((family.semigroup m).step (tower.blockFactor m) (tower.pullback m i f))).re ≤
            Real.exp (-(tower.blockFactor m : ℝ) * γ m) *
              ((towerForm tower (m + 1)).form f f).re := by
        have hSelfNext :
            ((towerForm tower (m + 1)).form f f).re =
              ∑ i : tower.branch m,
                tower.weight m i *
                  ((towerForm tower m).form (tower.pullback m i f) (tower.pullback m i f)).re := by
          change (∑ i : tower.branch m,
            (tower.weight m i : ℂ) *
              (towerForm tower m).form (tower.pullback m i f) (tower.pullback m i f)).re = _
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hSelfNext, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hPull := (hClustM.2.1 (tower.blockFactor m) (tower.pullback m i f)
          (tower.pullback_centered m i f hf)).2
        have hW := tower.weight_nonneg m i
        calc
          tower.weight m i *
              ((towerForm tower m).form (tower.pullback m i f)
                ((family.semigroup m).step (tower.blockFactor m) (tower.pullback m i f))).re
              ≤ tower.weight m i *
                  (Real.exp (-(tower.blockFactor m : ℝ) * γ m) *
                    ((towerForm tower m).form (tower.pullback m i f)
                      (tower.pullback m i f)).re) :=
                mul_le_mul_of_nonneg_left hPull hW
          _ = Real.exp (-(tower.blockFactor m : ℝ) * γ m) *
                (tower.weight m i *
                  ((towerForm tower m).form (tower.pullback m i f)
                    (tower.pullback m i f)).re) := by ring
      have hComb :
          ((towerForm tower (m + 1)).form f ((family.semigroup (m + 1)).step 1 f)).re ≤
            (1 - tower.overlap m) * ((towerForm tower (m + 1)).form f f).re +
              tower.overlap m *
                (Real.exp (-(tower.blockFactor m : ℝ) * γ m) *
                  ((towerForm tower (m + 1)).form f f).re) :=
        hDec.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hSumBound (tower.overlap_pos m).le))
      have hFactor :
          (1 - tower.overlap m) * ((towerForm tower (m + 1)).form f f).re +
            tower.overlap m *
              (Real.exp (-(tower.blockFactor m : ℝ) * γ m) *
                ((towerForm tower (m + 1)).form f f).re) =
          (1 - tower.overlap m * (1 - Real.exp (-(tower.blockFactor m : ℝ) * γ m))) *
            ((towerForm tower (m + 1)).form f f).re := by ring
      rw [hFactor, ← hStepProps.2.2.2.1] at hComb
      exact hComb
  have hAllScales : ∀ k : ℕ,
      0 < γ k ∧
      tower.overlap k * (1 - Real.exp (-(tower.blockFactor k : ℝ) * γ k)) ≤ γ (k + 1) ∧
      (∀ f : tower.space k, f ∈ tower.centered k →
        ((towerForm tower k).form f ((family.semigroup k).step 1 f)).re ≤
          Real.exp (-γ k) * ((towerForm tower k).form f f).re) ∧
      (∀ f : tower.space k, f ∈ tower.centered k →
        (1 - Real.exp (-γ k)) * ((towerForm tower k).form f f).re ≤
          ((towerForm tower k).form f f -
            (towerForm tower k).form f ((family.semigroup k).step 1 f)).re) ∧
      (∀ (n : ℕ) (f : tower.space k), f ∈ tower.centered k →
        0 ≤ ((towerForm tower k).form f ((family.semigroup k).step n f)).re ∧
        ((towerForm tower k).form f ((family.semigroup k).step n f)).re ≤
          Real.exp (-(n : ℝ) * γ k) * ((towerForm tower k).form f f).re) ∧
      (∀ (n : ℕ) (f g : tower.space k), f ∈ tower.centered k → g ∈ tower.centered k →
        ‖(towerForm tower k).form f ((family.semigroup k).step n g)‖ ≤
          Real.exp (-(n : ℝ) * γ k) *
            Real.sqrt (((towerForm tower k).form f f).re *
              ((towerForm tower k).form g g).re)) := by
    intro k
    rcases hInd k with ⟨hγkPos, hGapK⟩
    have hStepK := tomboulisGapStep_properties (tower.blockFactor_pos k)
      (tower.overlap_pos k) (tower.overlap_lt_one k).le hγkPos
    have hClustK := os_semigroup_n_step_clustering (towerForm tower k) (family.semigroup k)
      (tower.centered k) (family.centered_invariant k) (family.step_one_nonneg k) hGapK
    refine ⟨hγkPos, hStepK.2.2.2.2, hGapK, ?_, hClustK.2.1, hClustK.2.2⟩
    intro f hf
    have h1 := hGapK f hf
    rw [Complex.sub_re]
    linarith
  have hWitness :
      ∀ (γInit : ℝ) (hInit : 0 < γInit) (η : ℕ → ℝ)
          (hη0 : ∀ k, 0 < η k) (hη1 : ∀ k, η k < 1),
        ∃ (T : TomboulisDecimationTower) (F : TomboulisTransferFamily T),
          (∀ k, T.blockFactor k = 2 ∧ T.overlap k = η k) ∧
          (∀ f : T.space 0, f ∈ T.centered 0 →
            ((towerForm T 0).form f ((F.semigroup 0).step 1 f)).re ≤
              Real.exp (-γInit) * ((towerForm T 0).form f f).re) ∧
          ∀ k, ∃ e : T.space k, e ∈ T.centered k ∧ ((towerForm T k).form e e).re = 1 ∧
            ((towerForm T k).form e ((F.semigroup k).step 1 e)).re =
              Real.exp (-tomboulisRenormalizedGap T.blockFactor T.overlap γInit k) *
                ((towerForm T k).form e e).re := by
    intro γInit hInit η hη0 hη1
    refine ⟨concreteTwoStateTower η hη0 hη1, concreteTwoStateFamily hInit η hη0 hη1,
      fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro f hf
      let f' : Fin 2 → ℂ := f
      have hf0 : f' 0 = 0 := hf
      have hEq0 : towerForm (concreteTwoStateTower η hη0 hη1) 0 = concreteTwoStateOSForm :=
        concreteTwoStateTower_form_eq η hη0 hη1 0
      have hBaseAux : ∀ (B : OSHermitianForm (Fin 2 → ℂ)) (h : B = concreteTwoStateOSForm),
          (B.form f' ((h.symm ▸ concreteScaleSemigroup
            (tomboulisRenormalizedGap (fun _ => 2) η γInit 0) : OSLinearSemigroup B).step 1 f')).re ≤
          Real.exp (-γInit) * (B.form f' f').re := by
        rintro _ rfl
        change (fiberInner f' ((concreteScaleSemigroup γInit).step 1 f')).re ≤
          Real.exp (-γInit) * (fiberInner f' f').re
        have hLHS : (fiberInner f' ((concreteScaleSemigroup γInit).step 1 f')).re =
            Real.exp (-γInit) * ‖f' 1‖ ^ 2 := by
          unfold fiberInner concreteScaleSemigroup
          simp only [Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
            fin2_one_ne_zero, hf0, map_zero, zero_mul, zero_add, Nat.cast_one, neg_mul, one_mul]
          have hMul : starRingEnd ℂ (f' 1) * (((Real.exp (-γInit) : ℝ) : ℂ) * f' 1) =
              (((Real.exp (-γInit) * ‖f' 1‖ ^ 2 : ℝ)) : ℂ) := by
            rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
            ring
          rw [hMul, Complex.ofReal_re]
        have hRHS : (fiberInner f' f').re = ‖f' 1‖ ^ 2 := by
          rw [fiberInner_self_re]
          simp [fiberNormSq, Fin.sum_univ_two, hf0]
        rw [hLHS, hRHS]
      exact hBaseAux (towerForm (concreteTwoStateTower η hη0 hη1) 0) hEq0
    · intro k
      let e : Fin 2 → ℂ := ![0, 1]
      have hEqk := concreteTwoStateTower_form_eq η hη0 hη1 k
      have hNorm : ((towerForm (concreteTwoStateTower η hη0 hη1) k).form e e).re = 1 := by
        rw [hEqk]
        change (fiberInner e e).re = 1
        rw [fiberInner_self_re]
        simp [fiberNormSq, Fin.sum_univ_two, e]
      have hStep1 :
          ((towerForm (concreteTwoStateTower η hη0 hη1) k).form e
            (((concreteTwoStateFamily hInit η hη0 hη1).semigroup k).step 1 e)).re =
          Real.exp (-tomboulisRenormalizedGap (fun _ => 2) η γInit k) *
            ((towerForm (concreteTwoStateTower η hη0 hη1) k).form e e).re := by
        rw [hNorm, mul_one]
        have hAux : ∀ (B : OSHermitianForm (Fin 2 → ℂ)) (h : B = concreteTwoStateOSForm),
            (B.form e ((h.symm ▸ concreteScaleSemigroup
              (tomboulisRenormalizedGap (fun _ => 2) η γInit k) : OSLinearSemigroup B).step 1 e)).re =
            Real.exp (-tomboulisRenormalizedGap (fun _ => 2) η γInit k) := by
          rintro _ rfl
          change (fiberInner e ((concreteScaleSemigroup
            (tomboulisRenormalizedGap (fun _ => 2) η γInit k)).step 1 e)).re = _
          unfold fiberInner concreteScaleSemigroup
          simp only [Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
            fin2_one_ne_zero, e, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_mul,
            zero_add, map_one, one_mul, mul_one, Nat.cast_one, neg_mul, one_mul, Complex.ofReal_re]
        exact hAux (towerForm (concreteTwoStateTower η hη0 hη1) k) hEqk
      exact ⟨e, rfl, hNorm, hStep1⟩
  exact ⟨hRP, hAllScales,
    ⟨fun _ hb _ _ _ h1 hLe h2 hγ => tomboulisGapStep_mono hb h1 hLe h2 hγ,
      fun _ _ => tomboulisGapStep_at_one⟩,
    hWitness⟩

end BalabanD4CovariantGreenFunctionAndTomboulisDecimation
end Work

end
