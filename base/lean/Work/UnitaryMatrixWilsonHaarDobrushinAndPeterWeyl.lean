module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import Work.HaarGaugeReflectionPositivityAndClusterConvergence
public import Work.InfiniteVolumeWilsonOSAndUrsellClusterAnalyticity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Unitary-Matrix Wilson Haar OS Positivity, Dobrushin Uniqueness, Fekete Pressure, and Peter-Weyl

Scope: Four theorems connecting compact matrix groups, statistical-mechanics uniqueness,
thermodynamic limits, and compact-group harmonic analysis:
1. `thm_unitary_matrix_wilson_plaquette_haar_os_positivity`: Compactness and unique probability
   Haar measure of `Matrix.unitaryGroup (Fin N) ℂ`, exact matrix-entry factorization of
   `Re Tr(V_neg⁻¹ * V_pos)`, unitary conjugation invariance `Re Tr(g U g⁻¹) = Re Tr(U)`,
   unconditional Osterwalder-Schrader reflection positivity of the non-Abelian matrix Wilson
   action `exp(β ∑_p Re Tr(U_p))` for all `β ≥ 0` and all `N : ℕ`, Hermitian symmetry, OS
   Cauchy-Schwarz, and explicit strict positivity bounds on the finite-volume Wilson partition
   function.
2. `thm_dobrushin_uniqueness_wasserstein_contraction_and_infinite_volume_limit`: Dobrushin
   uniqueness theorem on `ℕ → S` for any single-site Feller specification satisfying the
   variational total-variation interdependence bound `∑'_j C i j ≤ α < 1`: derivation of
   single-site oscillation inequalities `siteOsc (γ i f) j ≤ siteOsc f j + C i j * siteOsc f i`,
   exact 1-step and `k`-step full-sweep contractions `totalOsc (T^[k] f) ≤ α^k * totalOsc f`,
   existence of the canonical infinite-volume limit expectation `μ_∞`, uniqueness of DLR Gibbs
   states (`|μ₁ f - μ₂ f| ≤ α^k * totalOsc f` and `μ₁ f = μ₂ f`), and Cauchy convergence of every
   exhausting sequence of finite-volume DLR expectations `(μ_n)` to `μ_∞` independent of boundary
   conditions.
3. `thm_fekete_subadditive_pressure_and_ursell_cluster_convergence`: Fekete's subadditive lemma
   proved from first principles over `ℝ`, paired with
   `thm_polymer_zero_free_polydisk_and_log_partition_bound` to establish existence of the
   thermodynamic pressure `p_∞ = lim_{n → ∞} (1/n) log ‖Z(n)‖ ∈ [-M, M]` for both
   sub-multiplicative and super-multiplicative Kotecký-Preiss polymer families, together with
   exact Cauchy-integral Ursell series convergence `Complex.exp (∑'_k u_k z^k) = Z(z • w)` and
   absolute geometric majorant convergence `∑'_k ‖u_k‖ r^k < ∞` on every compact sub-disk `r < R`.
4. `thm_compact_group_schur_lemma_and_peter_weyl_orthogonality`: For any compact topological group
   `G` with probability Haar measure `μ` and continuous unitary matrix representations `ρ, σ`,
   construction and exact equivariance of the Haar-averaged intertwiner
   `P_M = ∫ g, (ρ g).1 * M * ((σ g).1)ᴴ ∂μ`, Schur's lemma over `ℂ` (vanishing between
   non-isomorphic irreps and scalar rigidity `c • 1` for self-intertwiners via complex
   eigenvalues), Peter-Weyl matrix-coefficient orthogonality relations, and character
   orthonormality.

Does not prove: Continuum 4D Yang-Mills existence or mass gap as `β → ∞`, non-perturbative
existence of a Dobrushin-regime phase for 4D lattice Yang-Mills at arbitrarily large `β`,
Peter-Weyl `L^2(G)` density/completeness of matrix coefficients across all irreducible
representations, or analytic continuation of the Ursell series outside the Kotecký-Preiss disk.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace UnitaryMatrixWilsonHaarDobrushinAndPeterWeyl

open MeasureTheory MeasureTheory.Measure Filter
open Work.HaarGaugeReflectionPositivityAndClusterConvergence
open Work.InfiniteVolumeWilsonOSAndUrsellClusterAnalyticity
open scoped ComplexConjugate Matrix Topology

/-! ## Section 1: Concrete Unitary-Matrix `U(N)` Wilson Plaquette Haar OS Positivity -/

/-- Crossing plaquette holonomy `V_p(Θ U_neg)⁻¹ * V_p(U_pos)` valued in
    `Matrix.unitaryGroup (Fin N) ℂ`, where each half-space staple `V p` depends measurably on
    the positive-half links and crossing links. -/
def wilsonCrossPlaquette {E Epos Eneg E₀ : Type*} {N m : ℕ}
    (P : HalfSpacePartition E Epos Eneg E₀)
    (V : Fin m → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ)
    (p : Fin m) (U : E → Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  (V p (P.reflectNeg (P.projNeg U)) (P.projCross U))⁻¹ *
    V p (P.projPos U) (P.projCross U)

/-- Real-valued crossing Wilson matrix action `∑ p, Re Tr(U_p)` on `E → U(N)`. -/
def wilsonMatrixAction {E Epos Eneg E₀ : Type*} {N m : ℕ}
    (P : HalfSpacePartition E Epos Eneg E₀)
    (V : Fin m → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ)
    (U : E → Matrix.unitaryGroup (Fin N) ℂ) : ℝ :=
  ∑ p : Fin m, ((wilsonCrossPlaquette P V p U).1.trace).re

/-- Genuine non-Abelian matrix Wilson Osterwalder-Schrader sesquilinear form on `U(N)`. -/
def wilsonMatrixOsForm {E Epos Eneg E₀ : Type*} [Fintype E] {N m : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin N) ℂ))
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos : (Epos → Matrix.unitaryGroup (Fin N) ℂ) → ℂ)
    (β : ℝ)
    (V : Fin m → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ)
    (F G_obs : (Epos → Matrix.unitaryGroup (Fin N) ℂ) → ℂ) : ℂ :=
  ∫ U : E → Matrix.unitaryGroup (Fin N) ℂ,
    starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
    G_obs (P.projPos U) *
    starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
    Wpos (P.projPos U) *
    (Real.exp (β * wilsonMatrixAction P V U) : ℂ)
    ∂(Measure.pi fun _ : E => μ)

private lemma compactSpace_unitaryGroup_fin (N : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := by
  rw [← isCompact_univ_iff]
  have hSub : (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) ⊆
      Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N => Metric.closedBall (0 : ℂ) 1 := by
    intro U hU i _ j _
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      entry_norm_bound_of_unitary hU i j
  have hCompBox : IsCompact
      (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hClosed : IsClosed (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    isClosed_unitary
  have hComp : IsCompact (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    hCompBox.of_isClosed_subset hClosed hSub
  exact isCompact_iff_isCompact_univ.mp hComp

private lemma existsUnique_haar_prob_unitaryGroup_fin (N : ℕ) :
    ∃! ν : Measure (Matrix.unitaryGroup (Fin N) ℂ),
      IsHaarMeasure ν ∧ IsProbabilityMeasure ν := by
  have : CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := compactSpace_unitaryGroup_fin N
  let K₀ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin N) ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ₀ : Measure (Matrix.unitaryGroup (Fin N) ℂ) := haarMeasure K₀
  have hHaar : IsHaarMeasure μ₀ := isHaarMeasure_haarMeasure K₀
  have hProb : IsProbabilityMeasure μ₀ := ⟨by simpa [μ₀, K₀] using haarMeasure_self (K₀ := K₀)⟩
  refine ⟨μ₀, ⟨hHaar, hProb⟩, fun ν ⟨hνH, hνP⟩ => ?_⟩
  exact isHaarMeasure_eq_of_isProbabilityMeasure ν μ₀

private lemma unitary_inv_val {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ).1 = U.1ᴴ := rfl

private lemma unitary_trace_inv_mul {N : ℕ}
    (Vneg Vpos : Matrix.unitaryGroup (Fin N) ℂ) :
    ((Vneg⁻¹ * Vpos : Matrix.unitaryGroup (Fin N) ℂ).1.trace) =
      ∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b := by
  have hMul : (Vneg⁻¹ * Vpos : Matrix.unitaryGroup (Fin N) ℂ).1 = Vneg.1ᴴ * Vpos.1 := rfl
  rw [hMul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply]
  rw [Finset.sum_comm]

private lemma unitary_re_trace_inv_mul {N : ℕ}
    (Vneg Vpos : Matrix.unitaryGroup (Fin N) ℂ) :
    ((Vneg⁻¹ * Vpos : Matrix.unitaryGroup (Fin N) ℂ).1.trace).re =
      (∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b).re := by
  rw [unitary_trace_inv_mul]

private lemma unitary_ofReal_re_trace_inv_mul {N : ℕ}
    (Vneg Vpos : Matrix.unitaryGroup (Fin N) ℂ) :
    ((((Vneg⁻¹ * Vpos : Matrix.unitaryGroup (Fin N) ℂ).1.trace).re : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) * ∑ a : Fin N, ∑ b : Fin N,
        (starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b +
          starRingEnd ℂ (Vpos.1 a b) * Vneg.1 a b) := by
  rw [unitary_re_trace_inv_mul]
  have hReSum :
      ((∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b).re : ℂ) =
        ∑ a : Fin N, ∑ b : Fin N,
          ((starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b).re : ℂ) := by
    simp only [Complex.re_sum, Complex.ofReal_sum]
  rw [hReSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  apply Complex.ext <;> simp <;> ring

private lemma unitary_trace_conj_inv {N : ℕ}
    (g U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((g * U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ).1.trace) = U.1.trace := by
  have hMul : (g * U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ).1 = g.1 * U.1 * g⁻¹.1 := rfl
  have hInv : g⁻¹.1 * g.1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simpa [unitary_inv_val, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp g.2)
  rw [hMul, Matrix.trace_mul_comm (g.1 * U.1) g⁻¹.1, ← Matrix.mul_assoc, hInv, Matrix.one_mul]

private lemma unitary_re_trace_bound {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    |((U.1.trace).re)| ≤ (N : ℝ) := by
  have hTr : ((U.1.trace).re) = ∑ a : Fin N, (U.1 a a).re := by
    simp [Matrix.trace]
  rw [hTr]
  calc
    |∑ a : Fin N, (U.1 a a).re| ≤ ∑ a : Fin N, |(U.1 a a).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin N, ‖U.1 a a‖ :=
        Finset.sum_le_sum fun a _ => Complex.abs_re_le_norm (U.1 a a)
    _ ≤ ∑ _a : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => entry_norm_bound_of_unitary U.2 a a
    _ = (N : ℝ) := by simp

private def wilsonEntryObs {Epos E₀ : Type*} {N m : ℕ}
    (V : Fin m → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ) :
    (Fin m × (Fin N × Fin N) × Bool) →
      (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → ℂ
  | (p, (a, b), false), Upos, U₀ => (V p Upos U₀).1 a b
  | (p, (a, b), true), Upos, U₀ => starRingEnd ℂ ((V p Upos U₀).1 a b)

private lemma bm_wilsonEntryObs {Epos E₀ : Type*} {N m : ℕ}
    (V : Fin m → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ)
    (hV : ∀ p, Measurable (Function.uncurry (V p)))
    (α : Fin m × (Fin N × Fin N) × Bool) :
    BoundedMeasurable (Function.uncurry (wilsonEntryObs V α)) := by
  rcases α with ⟨p, ⟨a, b⟩, flag⟩
  have hCoord : Measurable (fun U : Matrix.unitaryGroup (Fin N) ℂ => U.1 a b) :=
    (Matrix.measurable_apply (i := a) (j := b)).comp measurable_subtype_coe
  cases flag with
  | false =>
    refine ⟨hCoord.comp (hV p), 1, fun q => ?_⟩
    exact entry_norm_bound_of_unitary (V p q.1 q.2).2 a b
  | true =>
    refine ⟨Complex.continuous_conj.measurable.comp (hCoord.comp (hV p)), 1, fun q => ?_⟩
    simpa only [Function.uncurry, wilsonEntryObs, RCLike.norm_conj] using
      entry_norm_bound_of_unitary (V p q.1 q.2).2 a b

private lemma crossWeight_wilsonEntryObs_eq {E Epos Eneg E₀ : Type*} {N m : ℕ}
    (P : HalfSpacePartition E Epos Eneg E₀)
    (V : Fin m → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ)
    (U : E → Matrix.unitaryGroup (Fin N) ℂ) :
    crossWeight P
      (fun (_ : Fin m × (Fin N × Fin N) × Bool) _ => (1 / 2 : ℝ))
      (wilsonEntryObs V) U = (wilsonMatrixAction P V U : ℂ) := by
  unfold crossWeight wilsonMatrixAction wilsonCrossPlaquette
  rw [Complex.ofReal_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hStep := unitary_ofReal_re_trace_inv_mul
    (V p (P.reflectNeg (P.projNeg U)) (P.projCross U))
    (V p (P.projPos U) (P.projCross U))
  rw [hStep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fintype.sum_bool, wilsonEntryObs, Complex.conj_conj]
  ring

private lemma measurable_wilsonMatrixAction {E Epos Eneg E₀ : Type*} {N m : ℕ}
    (P : HalfSpacePartition E Epos Eneg E₀)
    (V : Fin m → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ)
    (hV : ∀ p, Measurable (Function.uncurry (V p))) :
    Measurable (wilsonMatrixAction P V) := by
  have hmPos : Measurable (P.projPos (G := Matrix.unitaryGroup (Fin N) ℂ)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmCross : Measurable (P.projCross (G := Matrix.unitaryGroup (Fin N) ℂ)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmRef : Measurable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
      P.reflectNeg (P.projNeg U)) := by
    refine Measurable.of_eval fun e => ?_
    unfold HalfSpacePartition.reflectNeg HalfSpacePartition.projNeg linkReflectMap
    cases P.flip e with
    | true => exact measurable_inv.comp (measurable_pi_apply _)
    | false => exact measurable_pi_apply _
  have hCoord : ∀ a b : Fin N, Measurable (fun A : Matrix.unitaryGroup (Fin N) ℂ => A.1 a b) :=
    fun a b => (Matrix.measurable_apply (i := a) (j := b)).comp measurable_subtype_coe
  unfold wilsonMatrixAction wilsonCrossPlaquette
  refine Finset.measurable_sum Finset.univ fun p _ => ?_
  have hVpNeg : Measurable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
      V p (P.reflectNeg (P.projNeg U)) (P.projCross U)) :=
    (hV p).comp (hmRef.prodMk hmCross)
  have hVpPos : Measurable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
      V p (P.projPos U) (P.projCross U)) :=
    (hV p).comp (hmPos.prodMk hmCross)
  have hEq : (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
      (((V p (P.reflectNeg (P.projNeg U)) (P.projCross U))⁻¹ *
        V p (P.projPos U) (P.projCross U)).1.trace).re) =
      fun U => (∑ a : Fin N, ∑ b : Fin N,
        starRingEnd ℂ ((V p (P.reflectNeg (P.projNeg U)) (P.projCross U)).1 a b) *
        (V p (P.projPos U) (P.projCross U)).1 a b).re := by
    ext U
    exact unitary_re_trace_inv_mul _ _
  rw [hEq]
  refine Complex.continuous_re.measurable.comp ?_
  refine Finset.measurable_sum Finset.univ fun a _ =>
    Finset.measurable_sum Finset.univ fun b _ => ?_
  exact (Complex.continuous_conj.measurable.comp ((hCoord a b).comp hVpNeg)).mul
    ((hCoord a b).comp hVpPos)

/-- **Theorem 1 (Unitary-Matrix `U(N)` Wilson Plaquette Haar OS Positivity).**
    Directly on the concrete compact topological matrix group `Matrix.unitaryGroup (Fin N) ℂ`
    for arbitrary `N : ℕ`:
    1. `Matrix.unitaryGroup (Fin N) ℂ` is compact and admits a unique probability Haar measure.
    2. Exact matrix-entry factorization of every crossing plaquette trace:
       `Re Tr(V_neg⁻¹ * V_pos) = Re(∑ a b, conj(V_neg a b) * V_pos a b)` and
       `(Re Tr(V_neg⁻¹ * V_pos) : ℂ) = (1/2) ∑ a b, (conj(V_neg a b) V_pos a b + conj(V_pos a b) V_neg a b)`.
    3. Exact real-trace conjugation invariance `Re Tr(g U g⁻¹) = Re Tr(U)` for all `g, U ∈ U(N)`.
    4. For every finite half-space partition `P`, every coupling `β ≥ 0`, every bounded measurable
       positive-half weight `Wpos`, and every finite family of measurable half-space staples
       `V : Fin m → (Epos → U(N)) → (E₀ → U(N)) → U(N)` (automatically bounded by unitary entry
       norm `‖U a b‖ ≤ 1`), the genuine non-Abelian matrix Wilson OS form `wilsonMatrixOsForm`
       satisfies unconditional OS reflection positivity (`0 ≤ re ∧ im = 0`), Hermitian symmetry,
       and OS Cauchy-Schwarz.
    5. Explicit strict positivity and exponential bounds on the finite-volume Wilson partition
       function `Z = ∫ U, exp(β ∑_p Re Tr(U_p)) ∂(Measure.pi μ)`:
       `0 < exp(-(β * m * N)) ≤ Z ≤ exp(β * m * N)`. -/
theorem thm_unitary_matrix_wilson_plaquette_haar_os_positivity
    {E Epos Eneg E₀ : Type*} [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀]
    (N m : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin N) ℂ))
    [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos : (Epos → Matrix.unitaryGroup (Fin N) ℂ) → ℂ)
    (hW : BoundedMeasurable Wpos)
    (β : ℝ) (hβ : 0 ≤ β)
    (V : Fin m → (Epos → Matrix.unitaryGroup (Fin N) ℂ) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → Matrix.unitaryGroup (Fin N) ℂ)
    (hV : ∀ p, Measurable (Function.uncurry (V p))) :
    (CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) ∧
      ∃! ν : Measure (Matrix.unitaryGroup (Fin N) ℂ),
        IsHaarMeasure ν ∧ IsProbabilityMeasure ν) ∧
    (∀ Vneg Vpos : Matrix.unitaryGroup (Fin N) ℂ,
      ((Vneg⁻¹ * Vpos : Matrix.unitaryGroup (Fin N) ℂ).1.trace).re =
        (∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b).re ∧
      ((((Vneg⁻¹ * Vpos : Matrix.unitaryGroup (Fin N) ℂ).1.trace).re : ℝ) : ℂ) =
        ((1 / 2 : ℝ) : ℂ) * ∑ a : Fin N, ∑ b : Fin N,
          (starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b +
            starRingEnd ℂ (Vpos.1 a b) * Vneg.1 a b)) ∧
    (∀ g U : Matrix.unitaryGroup (Fin N) ℂ,
      ((g * U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ).1.trace).re = (U.1.trace).re) ∧
    (∀ F : (Epos → Matrix.unitaryGroup (Fin N) ℂ) → ℂ, BoundedMeasurable F →
      0 ≤ (wilsonMatrixOsForm μ P Wpos β V F F).re ∧
      (wilsonMatrixOsForm μ P Wpos β V F F).im = 0) ∧
    (∀ F G_obs : (Epos → Matrix.unitaryGroup (Fin N) ℂ) → ℂ,
      BoundedMeasurable F → BoundedMeasurable G_obs →
      wilsonMatrixOsForm μ P Wpos β V G_obs F =
        starRingEnd ℂ (wilsonMatrixOsForm μ P Wpos β V F G_obs) ∧
      ‖wilsonMatrixOsForm μ P Wpos β V F G_obs‖ ^ 2 ≤
        (wilsonMatrixOsForm μ P Wpos β V F F).re *
          (wilsonMatrixOsForm μ P Wpos β V G_obs G_obs).re) ∧
    (0 < ∫ U : E → Matrix.unitaryGroup (Fin N) ℂ,
        Real.exp (β * wilsonMatrixAction P V U) ∂(Measure.pi fun _ : E => μ) ∧
      Real.exp (-(β * (m : ℝ) * (N : ℝ))) ≤
        ∫ U : E → Matrix.unitaryGroup (Fin N) ℂ,
          Real.exp (β * wilsonMatrixAction P V U) ∂(Measure.pi fun _ : E => μ) ∧
      ∫ U : E → Matrix.unitaryGroup (Fin N) ℂ,
          Real.exp (β * wilsonMatrixAction P V U) ∂(Measure.pi fun _ : E => μ) ≤
        Real.exp (β * (m : ℝ) * (N : ℝ))) := by
  have : CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := compactSpace_unitaryGroup_fin N
  let c : (Fin m × (Fin N × Fin N) × Bool) →
      (E₀ → Matrix.unitaryGroup (Fin N) ℂ) → ℝ := fun _ _ => (1 / 2 : ℝ)
  let h := wilsonEntryObs V
  have hc : ∀ α, BoundedMeasurable (c α) := fun _ => ⟨measurable_const, 1 / 2, fun _ => by norm_num⟩
  have hcPos : ∀ α U₀, 0 ≤ c α U₀ := fun _ _ => by norm_num
  have hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)) := bm_wilsonEntryObs V hV
  have hFormEq : ∀ F G_obs,
      wilsonMatrixOsForm μ P Wpos β V F G_obs = expOsForm μ P Wpos β c h F G_obs := by
    intro F G_obs
    unfold wilsonMatrixOsForm expOsForm expCrossWeight
    congr 1
    ext U
    rw [crossWeight_wilsonEntryObs_eq P V U, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hExpOS := thm_wilson_exponential_tsum_haar_os_positivity
    μ P Wpos β hβ c h hW hc hcPos hh
  have hZBounds :
      Real.exp (-(β * (m : ℝ) * (N : ℝ))) ≤
        ∫ U : E → Matrix.unitaryGroup (Fin N) ℂ,
          Real.exp (β * wilsonMatrixAction P V U) ∂(Measure.pi fun _ : E => μ) ∧
      ∫ U : E → Matrix.unitaryGroup (Fin N) ℂ,
          Real.exp (β * wilsonMatrixAction P V U) ∂(Measure.pi fun _ : E => μ) ≤
        Real.exp (β * (m : ℝ) * (N : ℝ)) := by
    have hActBound : ∀ U : E → Matrix.unitaryGroup (Fin N) ℂ,
        |wilsonMatrixAction P V U| ≤ (m : ℝ) * (N : ℝ) := by
      intro U
      unfold wilsonMatrixAction
      calc
        |∑ p : Fin m, ((wilsonCrossPlaquette P V p U).1.trace).re|
          ≤ ∑ p : Fin m, |((wilsonCrossPlaquette P V p U).1.trace).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin m, (N : ℝ) :=
            Finset.sum_le_sum fun p _ => unitary_re_trace_bound _
        _ = (m : ℝ) * (N : ℝ) := by simp
    have hLowPt : ∀ U : E → Matrix.unitaryGroup (Fin N) ℂ,
        Real.exp (-(β * (m : ℝ) * (N : ℝ))) ≤ Real.exp (β * wilsonMatrixAction P V U) := by
      intro U
      apply Real.exp_le_exp.mpr
      have h1 : -((m : ℝ) * (N : ℝ)) ≤ wilsonMatrixAction P V U := (abs_le.mp (hActBound U)).1
      nlinarith
    have hHighPt : ∀ U : E → Matrix.unitaryGroup (Fin N) ℂ,
        Real.exp (β * wilsonMatrixAction P V U) ≤ Real.exp (β * (m : ℝ) * (N : ℝ)) := by
      intro U
      apply Real.exp_le_exp.mpr
      have h1 : wilsonMatrixAction P V U ≤ (m : ℝ) * (N : ℝ) := (abs_le.mp (hActBound U)).2
      nlinarith
    have hInt : Integrable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
        Real.exp (β * wilsonMatrixAction P V U)) (Measure.pi fun _ : E => μ) := by
      have hm : Measurable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
          Real.exp (β * wilsonMatrixAction P V U)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_wilsonMatrixAction P V hV))
      refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (β * (m : ℝ) * (N : ℝ)))
        (Eventually.of_forall fun U => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hHighPt U
    have hLowInt :
        ∫ _U : E → Matrix.unitaryGroup (Fin N) ℂ,
            Real.exp (-(β * (m : ℝ) * (N : ℝ))) ∂(Measure.pi fun _ : E => μ) ≤
          ∫ U : E → Matrix.unitaryGroup (Fin N) ℂ,
            Real.exp (β * wilsonMatrixAction P V U) ∂(Measure.pi fun _ : E => μ) :=
      integral_mono (integrable_const _) hInt hLowPt
    have hHighInt :
        ∫ U : E → Matrix.unitaryGroup (Fin N) ℂ,
            Real.exp (β * wilsonMatrixAction P V U) ∂(Measure.pi fun _ : E => μ) ≤
          ∫ _U : E → Matrix.unitaryGroup (Fin N) ℂ,
            Real.exp (β * (m : ℝ) * (N : ℝ)) ∂(Measure.pi fun _ : E => μ) :=
      integral_mono hInt (integrable_const _) hHighPt
    exact ⟨by simpa only [integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul] using hLowInt,
      by simpa only [integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul] using hHighInt⟩
  refine ⟨⟨compactSpace_unitaryGroup_fin N, existsUnique_haar_prob_unitaryGroup_fin N⟩,
    fun Vneg Vpos => ⟨unitary_re_trace_inv_mul Vneg Vpos, unitary_ofReal_re_trace_inv_mul Vneg Vpos⟩,
    fun g U => congrArg Complex.re (unitary_trace_conj_inv g U),
    fun F hF => ?_, fun F G_obs hF hG => ?_,
    ⟨lt_of_lt_of_le (Real.exp_pos _) hZBounds.1, hZBounds.1, hZBounds.2⟩⟩
  · rw [hFormEq F F]
    exact hExpOS.2.1 F hF
  · rw [hFormEq G_obs F, hFormEq F G_obs, hFormEq F F, hFormEq G_obs G_obs]
    exact hExpOS.2.2.1 F G_obs hF hG

/-! ## Section 2: Dobrushin Uniqueness, Oscillation Contraction, and Infinite-Volume Limit -/

/-- Two configurations `ω, η : ℕ → S` agree at every site except possibly site `j`. -/
def AgreeOff {S : Type*} (j : ℕ) (ω η : ℕ → S) : Prop :=
  ∀ k : ℕ, k ≠ j → ω k = η k

/-- Uniformly bounded observable on `ℕ → S`. -/
def BoundedObs {S : Type*} (f : (ℕ → S) → ℝ) : Prop :=
  ∃ B : ℝ, ∀ ω : ℕ → S, |f ω| ≤ B

/-- Quasilocality (uniform continuity in the product topology on `ℕ → S`): for every `ε > 0`,
    configurations agreeing on a sufficiently large finite prefix `0, ..., N - 1` have values
    within `ε`. -/
def IsQuasilocal {S : Type*} (f : (ℕ → S) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ ω η : ℕ → S, (∀ i < N, ω i = η i) → |f ω - f η| ≤ ε

/-- Strictly local observable depending only on sites in a finite set `Λ : Finset ℕ`. -/
def DependsOnlyOn {S : Type*} (Λ : Finset ℕ) (f : (ℕ → S) → ℝ) : Prop :=
  ∀ ω η : ℕ → S, (∀ i ∈ Λ, ω i = η i) → f ω = f η

/-- Single-site oscillation `δ_j(f) = sup_{ω =_j^c η} |f ω - f η|`. -/
def siteOsc {S : Type*} (f : (ℕ → S) → ℝ) (j : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ ω η : ℕ → S, AgreeOff j ω η ∧ r = |f ω - f η| }

/-- Total Dobrushin oscillation seminorm `∑'_j δ_j(f)`. -/
def totalOsc {S : Type*} (f : (ℕ → S) → ℝ) : ℝ :=
  ∑' j : ℕ, siteOsc f j

/-- Dobrushin observable space: bounded, quasilocal observables with finite total oscillation. -/
def DobrushinObs {S : Type*} (f : (ℕ → S) → ℝ) : Prop :=
  BoundedObs f ∧ IsQuasilocal f ∧ Summable (siteOsc f)

/-- A normalized, linear, monotone probability expectation functional on bounded observables
    over `ℕ → S`. -/
structure ProbExpectation (S : Type*) where
  /-- Expectation functional `f ↦ ∫ f dμ`. -/
  eval : ((ℕ → S) → ℝ) → ℝ
  /-- Normalization on constants. -/
  eval_const : ∀ c : ℝ, eval (fun _ => c) = c
  /-- Additivity on bounded observables. -/
  eval_add : ∀ f g : (ℕ → S) → ℝ, BoundedObs f → BoundedObs g →
    eval (fun x => f x + g x) = eval f + eval g
  /-- Homogeneity on bounded observables. -/
  eval_smul : ∀ (a : ℝ) (f : (ℕ → S) → ℝ), BoundedObs f →
    eval (fun x => a * f x) = a * eval f
  /-- Monotonicity on bounded observables. -/
  eval_mono : ∀ f g : (ℕ → S) → ℝ, BoundedObs f → BoundedObs g →
    (∀ x, f x ≤ g x) → eval f ≤ eval g

/-- Single-site Feller specification satisfying Dobrushin's uniqueness condition
    `∑'_j C i j ≤ α < 1` via the variational total-variation interdependence matrix `C i j`. -/
structure DobrushinSpec (S : Type*) where
  /-- Single-site conditional expectation kernels `γ i : ((ℕ → S) → ℝ) → ((ℕ → S) → ℝ)`. -/
  γ : ℕ → ((ℕ → S) → ℝ) → ((ℕ → S) → ℝ)
  /-- Dobrushin interdependence matrix `C i j ≥ d_TV(γ_i(·|ω), γ_i(·|η))` for `ω =_j^c η`. -/
  C : ℕ → ℕ → ℝ
  /-- Uniform Dobrushin contraction constant `α ∈ [0, 1)`. -/
  α : ℝ
  /-- Nonnegativity of `α`. -/
  α_nonneg : 0 ≤ α
  /-- Strict contraction `α < 1`. -/
  α_lt_one : α < 1
  /-- Nonnegativity of `C i j`. -/
  C_nonneg : ∀ i j : ℕ, 0 ≤ C i j
  /-- Zero diagonal `C i i = 0`. -/
  C_diag : ∀ i : ℕ, C i i = 0
  /-- Summability of every row `C i`. -/
  C_summable : ∀ i : ℕ, Summable (C i)
  /-- Dobrushin row-sum condition `∑'_j C i j ≤ α`. -/
  C_row_sum : ∀ i : ℕ, ∑' j : ℕ, C i j ≤ α
  /-- Constant preservation of `γ i`. -/
  map_const : ∀ (i : ℕ) (c : ℝ) (ω : ℕ → S), γ i (fun _ => c) ω = c
  /-- Additivity of `γ i` on bounded observables. -/
  map_add : ∀ (i : ℕ) (f g : (ℕ → S) → ℝ) (ω : ℕ → S),
    BoundedObs f → BoundedObs g → γ i (fun x => f x + g x) ω = γ i f ω + γ i g ω
  /-- Scalar linearity of `γ i` on bounded observables. -/
  map_smul : ∀ (i : ℕ) (a : ℝ) (f : (ℕ → S) → ℝ) (ω : ℕ → S),
    BoundedObs f → γ i (fun x => a * f x) ω = a * γ i f ω
  /-- Local fiber monotonicity: `γ i · ω` averages only over configurations agreeing with `ω` off `i`. -/
  local_mono : ∀ (i : ℕ) (f g : (ℕ → S) → ℝ) (ω : ℕ → S),
    BoundedObs f → BoundedObs g → (∀ x, AgreeOff i x ω → f x ≤ g x) → γ i f ω ≤ γ i g ω
  /-- Site-`i` resampling ignores the old coordinate `ω i`. -/
  indep_site : ∀ (i : ℕ) (f : (ℕ → S) → ℝ) (ω η : ℕ → S),
    BoundedObs f → AgreeOff i ω η → γ i f ω = γ i f η
  /-- Feller property: `γ i` preserves quasilocality on bounded observables. -/
  feller : ∀ (i : ℕ) (f : (ℕ → S) → ℝ), BoundedObs f → IsQuasilocal f → IsQuasilocal (γ i f)
  /-- Variational total-variation interdependence bound for single-site observables `φ : S → ℝ`. -/
  dobrushin_tv : ∀ (i j : ℕ) (ω η : ℕ → S) (φ : S → ℝ) (a b : ℝ),
    j ≠ i → AgreeOff j ω η → (∀ s : S, a ≤ φ s ∧ φ s ≤ b) →
    |γ i (fun x => φ (x i)) ω - γ i (fun x => φ (x i)) η| ≤ C i j * (b - a)

/-- Finite prefix Glauber sweep updating sites `0, 1, ..., n - 1` sequentially. -/
def dobrushinPrefixSweep {S : Type*} (spec : DobrushinSpec S) :
    ℕ → ((ℕ → S) → ℝ) → ((ℕ → S) → ℝ)
  | 0, f => f
  | n + 1, f => spec.γ n (dobrushinPrefixSweep spec n f)

/-- Full-lattice Dobrushin sweep operator `T f ω = lim_{n → ∞} (dobrushinPrefixSweep spec n f ω)`. -/
def dobrushinFullSweep {S : Type*} (spec : DobrushinSpec S)
    (f : (ℕ → S) → ℝ) (ω : ℕ → S) : ℝ :=
  limUnder atTop (fun n : ℕ => dobrushinPrefixSweep spec n f ω)

private lemma boundedObs_const {S : Type*} (c : ℝ) : BoundedObs (fun _ : ℕ → S => c) :=
  ⟨|c|, fun _ => le_rfl⟩

private lemma boundedObs_add {S : Type*} {f g : (ℕ → S) → ℝ}
    (hf : BoundedObs f) (hg : BoundedObs g) : BoundedObs (fun x => f x + g x) := by
  rcases hf with ⟨Bf, hBf⟩
  rcases hg with ⟨Bg, hBg⟩
  exact ⟨Bf + Bg, fun x => (abs_add_le _ _).trans (add_le_add (hBf x) (hBg x))⟩

private lemma boundedObs_smul {S : Type*} (a : ℝ) {f : (ℕ → S) → ℝ}
    (hf : BoundedObs f) : BoundedObs (fun x => a * f x) := by
  rcases hf with ⟨Bf, hBf⟩
  exact ⟨|a| * Bf, fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBf x) (abs_nonneg _)⟩

private lemma boundedObs_sub {S : Type*} {f g : (ℕ → S) → ℝ}
    (hf : BoundedObs f) (hg : BoundedObs g) : BoundedObs (fun x => f x - g x) := by
  have hEq : (fun x => f x - g x) = fun x => f x + (-1) * g x := by ext x; ring
  rw [hEq]
  exact boundedObs_add hf (boundedObs_smul (-1) hg)

private lemma siteOsc_set_nonempty {S : Type*} [Nonempty S] (f : (ℕ → S) → ℝ) (j : ℕ) :
    { r : ℝ | ∃ ω η : ℕ → S, AgreeOff j ω η ∧ r = |f ω - f η| }.Nonempty := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  refine ⟨0, fun _ => s₀, fun _ => s₀, fun _ _ => rfl, ?_⟩
  simp

private lemma siteOsc_set_bddAbove {S : Type*} {f : (ℕ → S) → ℝ} (hf : BoundedObs f) (j : ℕ) :
    BddAbove { r : ℝ | ∃ ω η : ℕ → S, AgreeOff j ω η ∧ r = |f ω - f η| } := by
  rcases hf with ⟨B, hB⟩
  refine ⟨2 * B, ?_⟩
  rintro r ⟨ω, η, _, rfl⟩
  calc
    |f ω - f η| ≤ |f ω| + |f η| := abs_sub _ _
    _ ≤ B + B := add_le_add (hB ω) (hB η)
    _ = 2 * B := by ring

private lemma siteOsc_nonneg {S : Type*} [Nonempty S] {f : (ℕ → S) → ℝ}
    (hf : BoundedObs f) (j : ℕ) : 0 ≤ siteOsc f j := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hMem : (0 : ℝ) ∈ { r : ℝ | ∃ ω η : ℕ → S, AgreeOff j ω η ∧ r = |f ω - f η| } :=
    ⟨fun _ => s₀, fun _ => s₀, fun _ _ => rfl, by simp⟩
  exact le_csSup (siteOsc_set_bddAbove hf j) hMem

private lemma abs_sub_le_siteOsc {S : Type*} {f : (ℕ → S) → ℝ}
    (hf : BoundedObs f) {j : ℕ} {ω η : ℕ → S} (hAgree : AgreeOff j ω η) :
    |f ω - f η| ≤ siteOsc f j :=
  le_csSup (siteOsc_set_bddAbove hf j) ⟨ω, η, hAgree, rfl⟩

private lemma siteOsc_le_of_forall {S : Type*} [Nonempty S] {f : (ℕ → S) → ℝ} {j : ℕ} {c : ℝ}
    (hBound : ∀ ω η : ℕ → S, AgreeOff j ω η → |f ω - f η| ≤ c) :
    siteOsc f j ≤ c := by
  refine csSup_le (siteOsc_set_nonempty f j) ?_
  rintro r ⟨ω, η, hAgree, rfl⟩
  exact hBound ω η hAgree

private lemma dobrushinObs_of_local {S : Type*} [Nonempty S] {Λ : Finset ℕ}
    {f : (ℕ → S) → ℝ} (hB : BoundedObs f) (hLoc : DependsOnlyOn Λ f) :
    DobrushinObs f := by
  refine ⟨hB, ?_, ?_⟩
  · intro ε hε
    let N : ℕ := Λ.sup id + 1
    refine ⟨N, fun ω η hEq => ?_⟩
    have hOn : ∀ i ∈ Λ, ω i = η i := fun i hi =>
      hEq i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    rw [hLoc ω η hOn, sub_self, abs_zero]
    exact hε.le
  · refine summable_of_ne_finset_zero (s := Λ) fun j hj => ?_
    have hLe : siteOsc f j ≤ 0 := siteOsc_le_of_forall fun ω η hAgree => by
      have hOn : ∀ i ∈ Λ, ω i = η i := fun i hi => hAgree i (fun hEq => hj (hEq ▸ hi))
      rw [hLoc ω η hOn, sub_self, abs_zero]
    exact le_antisymm hLe (siteOsc_nonneg hB j)

private lemma abs_sub_le_totalOsc {S : Type*} [Nonempty S] {f : (ℕ → S) → ℝ}
    (hf : DobrushinObs f) (ω η : ℕ → S) :
    |f ω - f η| ≤ totalOsc f := by
  rcases hf with ⟨hB, hQL, hSum⟩
  let ζ : ℕ → ℕ → S := fun n k => if k < n then ω k else η k
  have hStep : ∀ k : ℕ, |f (ζ (k + 1)) - f (ζ k)| ≤ siteOsc f k := by
    intro k
    refine abs_sub_le_siteOsc hB (j := k) fun i hi => ?_
    simp only [ζ]
    by_cases hlt : i < k
    · have hlt' : i < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · have hge : ¬ i < k + 1 := by omega
      simp [hlt, hge]
  have hPrefix : ∀ n : ℕ, |f (ζ n) - f η| ≤ ∑ k ∈ Finset.range n, siteOsc f k := by
    intro n
    induction n with
    | zero =>
      have hZ0 : ζ 0 = η := by ext k; simp [ζ]
      rw [hZ0, sub_self, abs_zero, Finset.sum_range_zero]
    | succ n ih =>
      calc
        |f (ζ (n + 1)) - f η| = |(f (ζ (n + 1)) - f (ζ n)) + (f (ζ n) - f η)| := by ring_nf
        _ ≤ |f (ζ (n + 1)) - f (ζ n)| + |f (ζ n) - f η| := abs_add_le _ _
        _ ≤ siteOsc f n + ∑ k ∈ Finset.range n, siteOsc f k := add_le_add (hStep n) ih
        _ = ∑ k ∈ Finset.range (n + 1), siteOsc f k := by rw [Finset.sum_range_succ, add_comm]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := hQL ε hε
  have hAgreeN : ∀ i < N, ω i = ζ N i := fun i hi => by simp [ζ, hi]
  have hTail : |f ω - f (ζ N)| ≤ ε := hN ω (ζ N) hAgreeN
  have hSumLe : ∑ k ∈ Finset.range N, siteOsc f k ≤ totalOsc f :=
    hSum.sum_le_tsum (Finset.range N) fun j _ => siteOsc_nonneg hB j
  have hTri : |f ω - f η| ≤ |f ω - f (ζ N)| + |f (ζ N) - f η| := by
    calc
      |f ω - f η| = |(f ω - f (ζ N)) + (f (ζ N) - f η)| := by ring_nf
      _ ≤ |f ω - f (ζ N)| + |f (ζ N) - f η| := abs_add_le _ _
  linarith [hPrefix N]

private lemma spec_bound_preserve {S : Type*} (spec : DobrushinSpec S) (i : ℕ)
    {f : (ℕ → S) → ℝ} {B : ℝ} (hB : ∀ ω : ℕ → S, |f ω| ≤ B) :
    ∀ ω : ℕ → S, |spec.γ i f ω| ≤ B := by
  intro ω
  rw [abs_le]
  constructor
  · have hLow := spec.local_mono i (fun _ => -B) f ω (boundedObs_const (-B)) ⟨B, hB⟩
      (fun x _ => (abs_le.mp (hB x)).1)
    rwa [spec.map_const] at hLow
  · have hHigh := spec.local_mono i f (fun _ => B) ω ⟨B, hB⟩ (boundedObs_const B)
      (fun x _ => (abs_le.mp (hB x)).2)
    rwa [spec.map_const] at hHigh

private lemma spec_bounded {S : Type*} (spec : DobrushinSpec S) (i : ℕ) {f : (ℕ → S) → ℝ}
    (hf : BoundedObs f) : BoundedObs (spec.γ i f) := by
  rcases hf with ⟨B, hB⟩
  exact ⟨B, spec_bound_preserve spec i hB⟩

private lemma spec_local_eq {S : Type*} (spec : DobrushinSpec S) (i : ℕ)
    {f g : (ℕ → S) → ℝ} (ω : ℕ → S)
    (hf : BoundedObs f) (hg : BoundedObs g)
    (hEq : ∀ x, AgreeOff i x ω → f x = g x) :
    spec.γ i f ω = spec.γ i g ω :=
  le_antisymm
    (spec.local_mono i f g ω hf hg fun x hx => (hEq x hx).le)
    (spec.local_mono i g f ω hg hf fun x hx => (hEq x hx).symm.le)

private lemma spec_abs_sub_le {S : Type*} (spec : DobrushinSpec S) (i : ℕ)
    {f g : (ℕ → S) → ℝ} (ω : ℕ → S)
    (hf : BoundedObs f) (hg : BoundedObs g) {c : ℝ}
    (hDiff : ∀ x, AgreeOff i x ω → |f x - g x| ≤ c) :
    |spec.γ i f ω - spec.γ i g ω| ≤ c := by
  rw [abs_le]
  have hSub : spec.γ i (fun x => f x - g x) ω = spec.γ i f ω - spec.γ i g ω := by
    have hEq : (fun x => f x - g x) = fun x => f x + (-1) * g x := by ext x; ring
    rw [hEq, spec.map_add i f (fun x => (-1) * g x) ω hf (boundedObs_smul (-1) hg),
      spec.map_smul i (-1) g ω hg]
    ring
  rw [← hSub]
  constructor
  · have hLow := spec.local_mono i (fun _ => -c) (fun x => f x - g x) ω
      (boundedObs_const (-c)) (boundedObs_sub hf hg) (fun x hx => (abs_le.mp (hDiff x hx)).1)
    rwa [spec.map_const] at hLow
  · have hHigh := spec.local_mono i (fun x => f x - g x) (fun _ => c) ω
      (boundedObs_sub hf hg) (boundedObs_const c) (fun x hx => (abs_le.mp (hDiff x hx)).2)
    rwa [spec.map_const] at hHigh

private lemma siteOsc_gamma_self {S : Type*} [Nonempty S] (spec : DobrushinSpec S) (i : ℕ)
    {f : (ℕ → S) → ℝ} (hf : BoundedObs f) :
    siteOsc (spec.γ i f) i = 0 := by
  have hB := spec_bounded spec i hf
  refine le_antisymm ?_ (siteOsc_nonneg hB i)
  refine siteOsc_le_of_forall fun ω η hAgree => ?_
  rw [spec.indep_site i f ω η hf hAgree, sub_self, abs_zero]

private lemma siteOsc_gamma_ne {S : Type*} [Nonempty S] (spec : DobrushinSpec S)
    (i j : ℕ) (hne : j ≠ i) {f : (ℕ → S) → ℝ} (hf : BoundedObs f) :
    siteOsc (spec.γ i f) j ≤ siteOsc f j + spec.C i j * siteOsc f i := by
  refine siteOsc_le_of_forall fun ω η hAgree => ?_
  let fη : (ℕ → S) → ℝ := fun x => f (Function.update x j (η j))
  rcases hf with ⟨B, hB⟩
  have hfB : BoundedObs f := ⟨B, hB⟩
  have hfηB : BoundedObs fη := ⟨B, fun x => hB _⟩
  have hStep1 : |spec.γ i f ω - spec.γ i fη ω| ≤ siteOsc f j := by
    refine spec_abs_sub_le spec i ω hfB hfηB fun x _ => ?_
    refine abs_sub_le_siteOsc hfB (j := j) fun k hk => ?_
    simp [Function.update_of_ne hk]
  let φ : S → ℝ := fun s => f (Function.update η i s)
  let gφ : (ℕ → S) → ℝ := fun x => φ (x i)
  have hgφB : BoundedObs gφ := ⟨B, fun x => hB _⟩
  have hEqω : spec.γ i fη ω = spec.γ i gφ ω := by
    refine spec_local_eq spec i ω hfηB hgφB fun x hx => ?_
    simp only [fη, gφ, φ]
    congr 1
    ext k
    by_cases hki : k = i
    · subst hki
      rw [Function.update_of_ne (Ne.symm hne), Function.update_self]
    · by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self, Function.update_of_ne hne]
      · rw [Function.update_of_ne hkj, Function.update_of_ne hki, hx k hki, hAgree k hkj]
  have hEqη : spec.γ i f η = spec.γ i gφ η := by
    refine spec_local_eq spec i η hfB hgφB fun x hx => ?_
    simp only [gφ, φ]
    congr 1
    ext k
    by_cases hki : k = i
    · subst hki; rw [Function.update_self]
    · rw [Function.update_of_ne hki, hx k hki]
  let a : ℝ := sInf (Set.range φ)
  let b : ℝ := sSup (Set.range φ)
  have hRangeNE : (Set.range φ).Nonempty := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact ⟨φ s₀, s₀, rfl⟩
  have hRangeBddAbove : BddAbove (Set.range φ) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (abs_le.mp (hB _)).2
  have hRangeBddBelow : BddBelow (Set.range φ) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (abs_le.mp (hB _)).1
  have hRangeBounds : ∀ s : S, a ≤ φ s ∧ φ s ≤ b := fun s =>
    ⟨csInf_le hRangeBddBelow ⟨s, rfl⟩, le_csSup hRangeBddAbove ⟨s, rfl⟩⟩
  have hSpan : b - a ≤ siteOsc f i := by
    have hPair : ∀ s₁ s₂ : S, φ s₁ ≤ φ s₂ + siteOsc f i := by
      intro s₁ s₂
      have hA : AgreeOff i (Function.update η i s₁) (Function.update η i s₂) := fun k hk => by
        simp [Function.update_of_ne hk]
      have hD : |φ s₁ - φ s₂| ≤ siteOsc f i := abs_sub_le_siteOsc hfB hA
      linarith [(abs_le.mp hD).2]
    have hUpper : ∀ s₂ : S, b ≤ φ s₂ + siteOsc f i := fun s₂ =>
      csSup_le hRangeNE (by rintro _ ⟨s₁, rfl⟩; exact hPair s₁ s₂)
    have hLower : b - siteOsc f i ≤ a :=
      le_csInf hRangeNE (by rintro _ ⟨s₂, rfl⟩; linarith [hUpper s₂])
    linarith
  have hStep2 : |spec.γ i gφ ω - spec.γ i gφ η| ≤ spec.C i j * siteOsc f i :=
    (spec.dobrushin_tv i j ω η φ a b hne hAgree hRangeBounds).trans
      (mul_le_mul_of_nonneg_left hSpan (spec.C_nonneg i j))
  calc
    |spec.γ i f ω - spec.γ i f η|
      = |(spec.γ i f ω - spec.γ i fη ω) + (spec.γ i gφ ω - spec.γ i gφ η)| := by
        rw [hEqω, hEqη]; ring_nf
    _ ≤ |spec.γ i f ω - spec.γ i fη ω| + |spec.γ i gφ ω - spec.γ i gφ η| := abs_add_le _ _
    _ ≤ siteOsc f j + spec.C i j * siteOsc f i := add_le_add hStep1 hStep2

private lemma spec_dobrushinObs {S : Type*} [Nonempty S] (spec : DobrushinSpec S) (i : ℕ)
    {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) : DobrushinObs (spec.γ i f) := by
  rcases hf with ⟨hB, hQL, hSum⟩
  have hB' := spec_bounded spec i hB
  refine ⟨hB', spec.feller i f hB hQL, ?_⟩
  have hDom : Summable (fun j : ℕ => siteOsc f j + spec.C i j * siteOsc f i) :=
    hSum.add ((spec.C_summable i).mul_right (siteOsc f i))
  refine Summable.of_nonneg_of_le (fun j => siteOsc_nonneg hB' j) (fun j => ?_) hDom
  by_cases hji : j = i
  · subst hji
    rw [siteOsc_gamma_self spec j hB, spec.C_diag j, zero_mul, add_zero]
    exact siteOsc_nonneg hB j
  · exact siteOsc_gamma_ne spec i j hji hB

private lemma totalOsc_gamma_step {S : Type*} [Nonempty S] (spec : DobrushinSpec S) (i : ℕ)
    {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) :
    totalOsc (spec.γ i f) + (1 - spec.α) * siteOsc f i ≤ totalOsc f := by
  have hB := hf.1
  have hSum := hf.2.2
  have hSum' := (spec_dobrushinObs spec i hf).2.2
  have hPt : ∀ j : ℕ, siteOsc (spec.γ i f) j ≤
      (if j = i then 0 else siteOsc f j) + spec.C i j * siteOsc f i := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [siteOsc_gamma_self spec j hB, spec.C_diag j]
    · simp only [hji, ↓reduceIte]
      exact siteOsc_gamma_ne spec i j hji hB
  have hSumDrop : Summable (fun j : ℕ => if j = i then (0 : ℝ) else siteOsc f j) :=
    Summable.of_nonneg_of_le
      (fun j => by split_ifs <;> [exact le_rfl; exact siteOsc_nonneg hB j])
      (fun j => by split_ifs <;> [exact siteOsc_nonneg hB j; exact le_rfl])
      hSum
  have hSumC : Summable (fun j : ℕ => spec.C i j * siteOsc f i) :=
    (spec.C_summable i).mul_right (siteOsc f i)
  have hDropEq : (∑' j : ℕ, if j = i then (0 : ℝ) else siteOsc f j) + siteOsc f i = totalOsc f := by
    have hInd : ∀ j : ℕ, (if j = i then (0 : ℝ) else siteOsc f j) +
        (if j = i then siteOsc f i else 0) = siteOsc f j := by
      intro j; by_cases hji : j = i <;> simp [hji]
    have hSingle : Summable (fun j : ℕ => if j = i then siteOsc f i else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := {i}) fun j hj => by
        have hne : j ≠ i := fun h => hj (Finset.mem_singleton.mpr h)
        simp [hne]
    have hSingleEq : (∑' j : ℕ, if j = i then siteOsc f i else (0 : ℝ)) = siteOsc f i := by
      rw [tsum_eq_single i]
      · simp
      · intro j hj; simp [hj]
    calc
      (∑' j : ℕ, if j = i then (0 : ℝ) else siteOsc f j) + siteOsc f i
        = (∑' j : ℕ, if j = i then (0 : ℝ) else siteOsc f j) +
            (∑' j : ℕ, if j = i then siteOsc f i else (0 : ℝ)) := by rw [hSingleEq]
      _ = ∑' j : ℕ, ((if j = i then (0 : ℝ) else siteOsc f j) +
            (if j = i then siteOsc f i else (0 : ℝ))) := (hSumDrop.tsum_add hSingle).symm
      _ = totalOsc f := by simp_rw [hInd]; rfl
  have hLe : totalOsc (spec.γ i f) ≤
      (∑' j : ℕ, if j = i then (0 : ℝ) else siteOsc f j) +
        (∑' j : ℕ, spec.C i j) * siteOsc f i := by
    calc
      totalOsc (spec.γ i f)
        ≤ ∑' j : ℕ, ((if j = i then (0 : ℝ) else siteOsc f j) + spec.C i j * siteOsc f i) :=
          hSum'.tsum_le_tsum hPt (hSumDrop.add hSumC)
      _ = (∑' j : ℕ, if j = i then (0 : ℝ) else siteOsc f j) +
            ∑' j : ℕ, spec.C i j * siteOsc f i := hSumDrop.tsum_add hSumC
      _ = (∑' j : ℕ, if j = i then (0 : ℝ) else siteOsc f j) +
            (∑' j : ℕ, spec.C i j) * siteOsc f i := by rw [tsum_mul_right]
  have hRow : (∑' j : ℕ, spec.C i j) * siteOsc f i ≤ spec.α * siteOsc f i :=
    mul_le_mul_of_nonneg_right (spec.C_row_sum i) (siteOsc_nonneg hB i)
  linarith

private lemma prefixSweep_bound {S : Type*} (spec : DobrushinSpec S)
    {f : (ℕ → S) → ℝ} {B : ℝ} (hB : ∀ ω : ℕ → S, |f ω| ≤ B) (n : ℕ) :
    ∀ ω : ℕ → S, |dobrushinPrefixSweep spec n f ω| ≤ B := by
  induction n with
  | zero => exact hB
  | succ n ih => exact spec_bound_preserve spec n ih

private lemma prefixSweep_dobrushinObs {S : Type*} [Nonempty S] (spec : DobrushinSpec S)
    {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) (n : ℕ) :
    DobrushinObs (dobrushinPrefixSweep spec n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact spec_dobrushinObs spec n ih

private lemma prefixSweep_step_abs_le {S : Type*} (spec : DobrushinSpec S)
    {f : (ℕ → S) → ℝ} (hf : BoundedObs f) (n : ℕ) (ω : ℕ → S) :
    |dobrushinPrefixSweep spec (n + 1) f ω - dobrushinPrefixSweep spec n f ω| ≤
      siteOsc (dobrushinPrefixSweep spec n f) n := by
  have hBn : BoundedObs (dobrushinPrefixSweep spec n f) := by
    rcases hf with ⟨B, hB⟩
    exact ⟨B, prefixSweep_bound spec hB n⟩
  have hConst : spec.γ n (fun _ => dobrushinPrefixSweep spec n f ω) ω =
      dobrushinPrefixSweep spec n f ω := spec.map_const n _ ω
  change |spec.γ n (dobrushinPrefixSweep spec n f) ω - dobrushinPrefixSweep spec n f ω| ≤ _
  rw [← hConst]
  refine spec_abs_sub_le spec n ω hBn (boundedObs_const _) fun x hx => ?_
  exact abs_sub_le_siteOsc hBn hx

private lemma prefixSweep_diag_summable {S : Type*} [Nonempty S] (spec : DobrushinSpec S)
    {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) :
    Summable (fun k : ℕ => siteOsc (dobrushinPrefixSweep spec k f) k) ∧
      ∑' k : ℕ, siteOsc (dobrushinPrefixSweep spec k f) k ≤ totalOsc f / (1 - spec.α) := by
  have h1m : 0 < 1 - spec.α := by linarith [spec.α_lt_one]
  have hNonneg : ∀ k : ℕ, 0 ≤ siteOsc (dobrushinPrefixSweep spec k f) k := fun k =>
    siteOsc_nonneg (prefixSweep_dobrushinObs spec hf k).1 k
  have hPartial : ∀ n : ℕ,
      (1 - spec.α) * ∑ k ∈ Finset.range n, siteOsc (dobrushinPrefixSweep spec k f) k ≤
        totalOsc f := by
    intro n
    have hTel : ∀ m : ℕ,
        totalOsc (dobrushinPrefixSweep spec m f) +
          (1 - spec.α) * ∑ k ∈ Finset.range m, siteOsc (dobrushinPrefixSweep spec k f) k ≤
        totalOsc f := by
      intro m
      induction m with
      | zero => simp [dobrushinPrefixSweep]
      | succ m ih =>
        have hStep : totalOsc (dobrushinPrefixSweep spec (m + 1) f) +
            (1 - spec.α) * siteOsc (dobrushinPrefixSweep spec m f) m ≤
            totalOsc (dobrushinPrefixSweep spec m f) :=
          totalOsc_gamma_step spec m (prefixSweep_dobrushinObs spec hf m)
        rw [Finset.sum_range_succ, mul_add]
        linarith
    have hTotNonneg : 0 ≤ totalOsc (dobrushinPrefixSweep spec n f) :=
      tsum_nonneg fun j => siteOsc_nonneg (prefixSweep_dobrushinObs spec hf n).1 j
    linarith [hTel n]
  have hBdd : ∀ s : Finset ℕ,
      ∑ k ∈ s, siteOsc (dobrushinPrefixSweep spec k f) k ≤ totalOsc f / (1 - spec.α) := by
    intro s
    let N : ℕ := s.sup id + 1
    have hSub : s ⊆ Finset.range N := fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have hLe1 : ∑ k ∈ s, siteOsc (dobrushinPrefixSweep spec k f) k ≤
        ∑ k ∈ Finset.range N, siteOsc (dobrushinPrefixSweep spec k f) k :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub fun k _ _ => hNonneg k
    have hLe2 : ∑ k ∈ Finset.range N, siteOsc (dobrushinPrefixSweep spec k f) k ≤
        totalOsc f / (1 - spec.α) := by
      rw [le_div_iff₀ h1m]
      linarith [hPartial N]
    exact hLe1.trans hLe2
  have hSum : Summable (fun k : ℕ => siteOsc (dobrushinPrefixSweep spec k f) k) :=
    summable_of_sum_le hNonneg hBdd
  exact ⟨hSum, hSum.tsum_le_of_sum_le hBdd⟩

private lemma prefixSweep_uniform_tendsto {S : Type*} [Nonempty S] (spec : DobrushinSpec S)
    {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) :
    (∀ ω : ℕ → S,
      Tendsto (fun n : ℕ => dobrushinPrefixSweep spec n f ω) atTop
        (𝓝 (dobrushinFullSweep spec f ω))) ∧
    (∀ n : ℕ, ∀ ω : ℕ → S,
      |dobrushinFullSweep spec f ω - dobrushinPrefixSweep spec n f ω| ≤
        ∑' k : ℕ, if n ≤ k then siteOsc (dobrushinPrefixSweep spec k f) k else 0) := by
  have hDiag := (prefixSweep_diag_summable spec hf).1
  have hNonneg : ∀ k : ℕ, 0 ≤ siteOsc (dobrushinPrefixSweep spec k f) k := fun k =>
    siteOsc_nonneg (prefixSweep_dobrushinObs spec hf k).1 k
  have hDiffBound : ∀ m n : ℕ, n ≤ m → ∀ ω : ℕ → S,
      |dobrushinPrefixSweep spec m f ω - dobrushinPrefixSweep spec n f ω| ≤
        ∑ k ∈ Finset.Ico n m, siteOsc (dobrushinPrefixSweep spec k f) k := by
    intro m n hnm ω
    induction m with
    | zero =>
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnm
      subst hn0; simp
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
      · simp
      · have hle : n ≤ m := Nat.le_of_lt_succ hlt
        calc
          |dobrushinPrefixSweep spec (m + 1) f ω - dobrushinPrefixSweep spec n f ω|
            = |(dobrushinPrefixSweep spec (m + 1) f ω - dobrushinPrefixSweep spec m f ω) +
                (dobrushinPrefixSweep spec m f ω - dobrushinPrefixSweep spec n f ω)| := by ring_nf
          _ ≤ |dobrushinPrefixSweep spec (m + 1) f ω - dobrushinPrefixSweep spec m f ω| +
                |dobrushinPrefixSweep spec m f ω - dobrushinPrefixSweep spec n f ω| := abs_add_le _ _
          _ ≤ siteOsc (dobrushinPrefixSweep spec m f) m +
                ∑ k ∈ Finset.Ico n m, siteOsc (dobrushinPrefixSweep spec k f) k :=
              add_le_add (prefixSweep_step_abs_le spec hf.1 m ω) (ih hle)
          _ = ∑ k ∈ Finset.Ico n (m + 1), siteOsc (dobrushinPrefixSweep spec k f) k := by
              rw [Finset.sum_Ico_succ_top hle, add_comm]
  have hCauchy : ∀ ω : ℕ → S, CauchySeq (fun n : ℕ => dobrushinPrefixSweep spec n f ω) := by
    intro ω
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (hDiag.hasSum.tendsto_sum_nat.eventually
      (Metric.ball_mem_nhds _ (half_pos hε))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hTail : ∀ a b : ℕ, N ≤ a → a ≤ b →
        ∑ k ∈ Finset.Ico a b, siteOsc (dobrushinPrefixSweep spec k f) k < ε := by
      intro a b ha hab
      have hSub : ∑ k ∈ Finset.Ico a b, siteOsc (dobrushinPrefixSweep spec k f) k =
          (∑ k ∈ Finset.range b, siteOsc (dobrushinPrefixSweep spec k f) k) -
            (∑ k ∈ Finset.range a, siteOsc (dobrushinPrefixSweep spec k f) k) := by
        have := Finset.sum_range_add_sum_Ico
          (f := fun k => siteOsc (dobrushinPrefixSweep spec k f) k) hab
        linarith
      rw [hSub]
      have hA := hN a ha
      have hB := hN b (ha.trans hab)
      rw [Real.dist_eq] at hA hB
      have hDiff : |(∑ k ∈ Finset.range b, siteOsc (dobrushinPrefixSweep spec k f) k) -
          (∑ k ∈ Finset.range a, siteOsc (dobrushinPrefixSweep spec k f) k)| < ε := by
        calc
          |(∑ k ∈ Finset.range b, siteOsc (dobrushinPrefixSweep spec k f) k) -
              (∑ k ∈ Finset.range a, siteOsc (dobrushinPrefixSweep spec k f) k)|
            = |((∑ k ∈ Finset.range b, siteOsc (dobrushinPrefixSweep spec k f) k) -
                ∑' k, siteOsc (dobrushinPrefixSweep spec k f) k) -
               ((∑ k ∈ Finset.range a, siteOsc (dobrushinPrefixSweep spec k f) k) -
                ∑' k, siteOsc (dobrushinPrefixSweep spec k f) k)| := by ring_nf
          _ ≤ |(∑ k ∈ Finset.range b, siteOsc (dobrushinPrefixSweep spec k f) k) -
                ∑' k, siteOsc (dobrushinPrefixSweep spec k f) k| +
              |(∑ k ∈ Finset.range a, siteOsc (dobrushinPrefixSweep spec k f) k) -
                ∑' k, siteOsc (dobrushinPrefixSweep spec k f) k| := abs_sub _ _
          _ < ε / 2 + ε / 2 := add_lt_add hB hA
          _ = ε := add_halves ε
      exact (le_abs_self _).trans_lt hDiff
    rcases le_total n m with hnm | hmn
    · exact (hDiffBound m n hnm ω).trans_lt (hTail n m hn hnm)
    · rw [abs_sub_comm]
      exact (hDiffBound n m hmn ω).trans_lt (hTail m n hm hmn)
  have hConv : ∀ ω : ℕ → S,
      Tendsto (fun n : ℕ => dobrushinPrefixSweep spec n f ω) atTop
        (𝓝 (dobrushinFullSweep spec f ω)) := by
    intro ω
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hCauchy ω)
    have hEq : dobrushinFullSweep spec f ω = L := hL.limUnder_eq
    rwa [hEq]
  refine ⟨hConv, fun n ω => ?_⟩
  have hTailSum : Summable (fun k : ℕ => if n ≤ k then siteOsc (dobrushinPrefixSweep spec k f) k else 0) :=
    Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact hNonneg k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact hNonneg k])
      hDiag
  have hBoundAll : ∀ m : ℕ, n ≤ m →
      |dobrushinPrefixSweep spec m f ω - dobrushinPrefixSweep spec n f ω| ≤
        ∑' k : ℕ, if n ≤ k then siteOsc (dobrushinPrefixSweep spec k f) k else 0 := by
    intro m hnm
    calc
      |dobrushinPrefixSweep spec m f ω - dobrushinPrefixSweep spec n f ω|
        ≤ ∑ k ∈ Finset.Ico n m, siteOsc (dobrushinPrefixSweep spec k f) k := hDiffBound m n hnm ω
      _ = ∑ k ∈ Finset.Ico n m,
            if n ≤ k then siteOsc (dobrushinPrefixSweep spec k f) k else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp [(Finset.mem_Ico.mp hk).1]
      _ ≤ ∑' k : ℕ, if n ≤ k then siteOsc (dobrushinPrefixSweep spec k f) k else 0 :=
          hTailSum.sum_le_tsum (Finset.Ico n m) fun k _ => by
            split_ifs <;> [exact hNonneg k; exact le_rfl]
  have hLim : Tendsto (fun m : ℕ =>
      |dobrushinPrefixSweep spec m f ω - dobrushinPrefixSweep spec n f ω|) atTop
      (𝓝 |dobrushinFullSweep spec f ω - dobrushinPrefixSweep spec n f ω|) :=
    ((hConv ω).sub tendsto_const_nhds).abs
  exact le_of_tendsto hLim (eventually_atTop.mpr ⟨n, hBoundAll⟩)

private lemma tail_tendsto_zero {u : ℕ → ℝ} (hu : Summable u) (hNonneg : ∀ k, 0 ≤ u k) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, if n ≤ k then u k else 0) atTop (𝓝 0) := by
  have hEq : ∀ n : ℕ, (∑' k : ℕ, if n ≤ k then u k else 0) =
      (∑' k : ℕ, u k) - ∑ k ∈ Finset.range n, u k := by
    intro n
    have hTail : Summable (fun k : ℕ => if n ≤ k then u k else 0) :=
      Summable.of_nonneg_of_le
        (fun k => by split_ifs <;> [exact hNonneg k; exact le_rfl])
        (fun k => by split_ifs <;> [exact le_rfl; exact hNonneg k])
        hu
    have hHead : Summable (fun k : ℕ => if k < n then u k else 0) :=
      summable_of_ne_finset_zero (s := Finset.range n) fun k hk => by
        have hnot : ¬ k < n := fun h => hk (Finset.mem_range.mpr h)
        simp [hnot]
    have hHeadEq : (∑' k : ℕ, if k < n then u k else 0) = ∑ k ∈ Finset.range n, u k := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
      · intro k hk
        have hnot : ¬ k < n := fun h => hk (Finset.mem_range.mpr h)
        simp [hnot]
    have hSplit : ∀ k : ℕ, (if k < n then u k else 0) + (if n ≤ k then u k else 0) = u k := by
      intro k
      by_cases hk : k < n
      · have hnot : ¬ n ≤ k := by omega
        simp [hk, hnot]
      · have hge : n ≤ k := by omega
        simp [hk, hge]
    have hSumAdd : (∑' k : ℕ, if k < n then u k else 0) + (∑' k : ℕ, if n ≤ k then u k else 0) =
        ∑' k : ℕ, u k := by
      rw [← hHead.tsum_add hTail]
      simp_rw [hSplit]
    linarith
  simp_rw [hEq]
  have hLim : Tendsto (fun n : ℕ => (∑' k : ℕ, u k) - ∑ k ∈ Finset.range n, u k) atTop
      (𝓝 ((∑' k : ℕ, u k) - ∑' k : ℕ, u k)) :=
    (tendsto_const_nhds (x := ∑' k : ℕ, u k)).sub hu.hasSum.tendsto_sum_nat
  simpa only [sub_self] using hLim

private lemma prefixSweep_lyapunov {S : Type*} [Nonempty S] (spec : DobrushinSpec S)
    {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) (n : ℕ) :
    (∑ j ∈ Finset.range n, siteOsc (dobrushinPrefixSweep spec n f) j) +
      spec.α * (∑' j : ℕ, if n ≤ j then siteOsc (dobrushinPrefixSweep spec n f) j else 0) ≤
    spec.α * totalOsc f := by
  induction n with
  | zero =>
    simp [dobrushinPrefixSweep, totalOsc]
  | succ n ih =>
    let g := dobrushinPrefixSweep spec n f
    let g' := dobrushinPrefixSweep spec (n + 1) f
    have hg : DobrushinObs g := prefixSweep_dobrushinObs spec hf n
    have hg' : DobrushinObs g' := prefixSweep_dobrushinObs spec hf (n + 1)
    have hSelf : siteOsc g' n = 0 := siteOsc_gamma_self spec n hg.1
    have hStep : ∀ j : ℕ, j ≠ n → siteOsc g' j ≤ siteOsc g j + spec.C n j * siteOsc g n :=
      fun j hne => siteOsc_gamma_ne spec n j hne hg.1
    have hHead : ∑ j ∈ Finset.range (n + 1), siteOsc g' j ≤
        (∑ j ∈ Finset.range n, siteOsc g j) +
          (∑ j ∈ Finset.range n, spec.C n j) * siteOsc g n := by
      rw [Finset.sum_range_succ, hSelf, add_zero]
      calc
        ∑ j ∈ Finset.range n, siteOsc g' j
          ≤ ∑ j ∈ Finset.range n, (siteOsc g j + spec.C n j * siteOsc g n) :=
            Finset.sum_le_sum fun j hj => hStep j (ne_of_lt (Finset.mem_range.mp hj))
        _ = (∑ j ∈ Finset.range n, siteOsc g j) +
              (∑ j ∈ Finset.range n, spec.C n j) * siteOsc g n := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hTailG' : Summable (fun j : ℕ => if n + 1 ≤ j then siteOsc g' j else 0) :=
      Summable.of_nonneg_of_le
        (fun j => by split_ifs <;> [exact siteOsc_nonneg hg'.1 j; exact le_rfl])
        (fun j => by split_ifs <;> [exact le_rfl; exact siteOsc_nonneg hg'.1 j])
        hg'.2.2
    have hTailG : Summable (fun j : ℕ => if n + 1 ≤ j then siteOsc g j else 0) :=
      Summable.of_nonneg_of_le
        (fun j => by split_ifs <;> [exact siteOsc_nonneg hg.1 j; exact le_rfl])
        (fun j => by split_ifs <;> [exact le_rfl; exact siteOsc_nonneg hg.1 j])
        hg.2.2
    have hTailC : Summable (fun j : ℕ => if n + 1 ≤ j then spec.C n j else 0) :=
      Summable.of_nonneg_of_le
        (fun j => by split_ifs <;> [exact spec.C_nonneg n j; exact le_rfl])
        (fun j => by split_ifs <;> [exact le_rfl; exact spec.C_nonneg n j])
        (spec.C_summable n)
    have hTailLe :
        (∑' j : ℕ, if n + 1 ≤ j then siteOsc g' j else 0) ≤
          (∑' j : ℕ, if n + 1 ≤ j then siteOsc g j else 0) +
            (∑' j : ℕ, if n + 1 ≤ j then spec.C n j else 0) * siteOsc g n := by
      have hPt : ∀ j : ℕ, (if n + 1 ≤ j then siteOsc g' j else 0) ≤
          (if n + 1 ≤ j then siteOsc g j else 0) +
            (if n + 1 ≤ j then spec.C n j else 0) * siteOsc g n := by
        intro j
        by_cases hj : n + 1 ≤ j
        · simp only [hj, ↓reduceIte]
          exact hStep j (by omega)
        · simp [hj]
      calc
        (∑' j : ℕ, if n + 1 ≤ j then siteOsc g' j else 0)
          ≤ ∑' j : ℕ, ((if n + 1 ≤ j then siteOsc g j else 0) +
              (if n + 1 ≤ j then spec.C n j else 0) * siteOsc g n) :=
            hTailG'.tsum_le_tsum hPt (hTailG.add (hTailC.mul_right (siteOsc g n)))
        _ = (∑' j : ℕ, if n + 1 ≤ j then siteOsc g j else 0) +
              (∑' j : ℕ, if n + 1 ≤ j then spec.C n j else 0) * siteOsc g n := by
            rw [hTailG.tsum_add (hTailC.mul_right (siteOsc g n)), tsum_mul_right]
    have hTailSplitG :
        (∑' j : ℕ, if n ≤ j then siteOsc g j else 0) =
          siteOsc g n + ∑' j : ℕ, if n + 1 ≤ j then siteOsc g j else 0 := by
      have hSingle : Summable (fun j : ℕ => if j = n then siteOsc g n else (0 : ℝ)) :=
        summable_of_ne_finset_zero (s := {n}) fun j hj => by
          have hne : j ≠ n := fun h => hj (Finset.mem_singleton.mpr h)
          simp [hne]
      have hSingleEq : (∑' j : ℕ, if j = n then siteOsc g n else (0 : ℝ)) = siteOsc g n := by
        rw [tsum_eq_single n]
        · simp
        · intro j hj; simp [hj]
      rw [← hSingleEq, ← hSingle.tsum_add hTailG]
      congr 1; ext j
      by_cases hj : j = n
      · subst hj; simp
      · by_cases hge : n ≤ j
        · have hge' : n + 1 ≤ j := by omega
          simp [hj, hge, hge']
        · have hlt' : ¬ n + 1 ≤ j := by omega
          simp [hj, hge, hlt']
    have hCSumLe :
        (∑ j ∈ Finset.range n, spec.C n j) +
          spec.α * (∑' j : ℕ, if n + 1 ≤ j then spec.C n j else 0) ≤ spec.α := by
      have hTailCNonneg : 0 ≤ ∑' j : ℕ, if n + 1 ≤ j then spec.C n j else 0 :=
        tsum_nonneg fun j => by split_ifs <;> [exact spec.C_nonneg n j; exact le_rfl]
      have hMulLe : spec.α * (∑' j : ℕ, if n + 1 ≤ j then spec.C n j else 0) ≤
          ∑' j : ℕ, if n + 1 ≤ j then spec.C n j else 0 := by
        nlinarith [spec.α_lt_one]
      have hHeadC : Summable (fun j : ℕ => if j < n then spec.C n j else 0) :=
        summable_of_ne_finset_zero (s := Finset.range n) fun j hj => by
          have hnot : ¬ j < n := fun h => hj (Finset.mem_range.mpr h)
          simp [hnot]
      have hHeadCEq : (∑' j : ℕ, if j < n then spec.C n j else 0) =
          ∑ j ∈ Finset.range n, spec.C n j := by
        rw [tsum_eq_sum (s := Finset.range n)]
        · refine Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
        · intro j hj
          have hnot : ¬ j < n := fun h => hj (Finset.mem_range.mpr h)
          simp [hnot]
      have hBoth : (∑ j ∈ Finset.range n, spec.C n j) +
          (∑' j : ℕ, if n + 1 ≤ j then spec.C n j else 0) ≤ ∑' j : ℕ, spec.C n j := by
        rw [← hHeadCEq, ← hHeadC.tsum_add hTailC]
        refine (hHeadC.add hTailC).tsum_le_tsum (fun j => ?_) (spec.C_summable n)
        by_cases hlt : j < n
        · have hnot : ¬ n + 1 ≤ j := by omega
          simp [hlt, hnot]
        · by_cases hge : n + 1 ≤ j
          · simp [hlt, hge]
          · simp [hlt, hge, spec.C_nonneg n j]
      have hRow := spec.C_row_sum n
      linarith
    have hαTail := mul_le_mul_of_nonneg_left hTailLe spec.α_nonneg
    have hDNonneg : 0 ≤ siteOsc g n := siteOsc_nonneg hg.1 n
    have hCombined :
        (∑ j ∈ Finset.range (n + 1), siteOsc g' j) +
          spec.α * (∑' j : ℕ, if n + 1 ≤ j then siteOsc g' j else 0) ≤
        (∑ j ∈ Finset.range n, siteOsc g j) +
          spec.α * (∑' j : ℕ, if n + 1 ≤ j then siteOsc g j else 0) +
          ((∑ j ∈ Finset.range n, spec.C n j) +
            spec.α * (∑' j : ℕ, if n + 1 ≤ j then spec.C n j else 0)) * siteOsc g n := by
      linarith
    have hLast :
        ((∑ j ∈ Finset.range n, spec.C n j) +
          spec.α * (∑' j : ℕ, if n + 1 ≤ j then spec.C n j else 0)) * siteOsc g n ≤
        spec.α * siteOsc g n := mul_le_mul_of_nonneg_right hCSumLe hDNonneg
    have hStepEq :
        (∑ j ∈ Finset.range n, siteOsc g j) +
          spec.α * (∑' j : ℕ, if n + 1 ≤ j then siteOsc g j else 0) + spec.α * siteOsc g n =
        (∑ j ∈ Finset.range n, siteOsc g j) +
          spec.α * (∑' j : ℕ, if n ≤ j then siteOsc g j else 0) := by
      rw [hTailSplitG]; ring
    linarith

private lemma fullSweep_dobrushinObs_and_contraction {S : Type*} [Nonempty S]
    (spec : DobrushinSpec S) {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) :
    DobrushinObs (dobrushinFullSweep spec f) ∧
      totalOsc (dobrushinFullSweep spec f) ≤ spec.α * totalOsc f := by
  rcases hf with ⟨⟨B, hB⟩, hQL, hSum⟩
  have hfFull : DobrushinObs f := ⟨⟨B, hB⟩, hQL, hSum⟩
  obtain ⟨hConv, hTailBound⟩ := prefixSweep_uniform_tendsto spec hfFull
  have hDiag := (prefixSweep_diag_summable spec hfFull).1
  have hTailZero := tail_tendsto_zero hDiag
    (fun k => siteOsc_nonneg (prefixSweep_dobrushinObs spec hfFull k).1 k)
  let tail : ℕ → ℝ := fun n =>
    ∑' k : ℕ, if n ≤ k then siteOsc (dobrushinPrefixSweep spec k f) k else 0
  have hBoundT : BoundedObs (dobrushinFullSweep spec f) := by
    refine ⟨B, fun ω => ?_⟩
    exact le_of_tendsto (hConv ω).abs (Eventually.of_forall fun n => prefixSweep_bound spec hB n ω)
  have hQLT : IsQuasilocal (dobrushinFullSweep spec f) := by
    intro ε hε
    obtain ⟨n, hn⟩ := (hTailZero.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
    have hQLn : IsQuasilocal (dobrushinPrefixSweep spec n f) :=
      (prefixSweep_dobrushinObs spec hfFull n).2.1
    obtain ⟨N, hN⟩ := hQLn (ε / 3) (by linarith)
    refine ⟨N, fun ω η hAgree => ?_⟩
    have h1 := hTailBound n ω
    have h2 := hTailBound n η
    have h3 := hN ω η hAgree
    have hTri : |dobrushinFullSweep spec f ω - dobrushinFullSweep spec f η| ≤
        |dobrushinFullSweep spec f ω - dobrushinPrefixSweep spec n f ω| +
        |dobrushinPrefixSweep spec n f ω - dobrushinPrefixSweep spec n f η| +
        |dobrushinPrefixSweep spec n f η - dobrushinFullSweep spec f η| := by
      calc
        |dobrushinFullSweep spec f ω - dobrushinFullSweep spec f η|
          = |(dobrushinFullSweep spec f ω - dobrushinPrefixSweep spec n f ω) +
              ((dobrushinPrefixSweep spec n f ω - dobrushinPrefixSweep spec n f η) +
                (dobrushinPrefixSweep spec n f η - dobrushinFullSweep spec f η))| := by ring_nf
        _ ≤ |dobrushinFullSweep spec f ω - dobrushinPrefixSweep spec n f ω| +
              |(dobrushinPrefixSweep spec n f ω - dobrushinPrefixSweep spec n f η) +
                (dobrushinPrefixSweep spec n f η - dobrushinFullSweep spec f η)| := abs_add_le _ _
        _ ≤ |dobrushinFullSweep spec f ω - dobrushinPrefixSweep spec n f ω| +
              (|dobrushinPrefixSweep spec n f ω - dobrushinPrefixSweep spec n f η| +
                |dobrushinPrefixSweep spec n f η - dobrushinFullSweep spec f η|) := by
              gcongr; exact abs_add_le _ _
        _ = _ := by ring
    rw [abs_sub_comm (dobrushinPrefixSweep spec n f η)] at hTri
    linarith
  have hOscPoint : ∀ j n : ℕ,
      siteOsc (dobrushinFullSweep spec f) j ≤
        siteOsc (dobrushinPrefixSweep spec n f) j + 2 * tail n := by
    intro j n
    refine siteOsc_le_of_forall fun ω η hAgree => ?_
    have h1 := hTailBound n ω
    have h2 := hTailBound n η
    have h3 : |dobrushinPrefixSweep spec n f ω - dobrushinPrefixSweep spec n f η| ≤
        siteOsc (dobrushinPrefixSweep spec n f) j :=
      abs_sub_le_siteOsc (prefixSweep_dobrushinObs spec hfFull n).1 hAgree
    have hTri : |dobrushinFullSweep spec f ω - dobrushinFullSweep spec f η| ≤
        |dobrushinFullSweep spec f ω - dobrushinPrefixSweep spec n f ω| +
        |dobrushinPrefixSweep spec n f ω - dobrushinPrefixSweep spec n f η| +
        |dobrushinFullSweep spec f η - dobrushinPrefixSweep spec n f η| := by
      calc
        |dobrushinFullSweep spec f ω - dobrushinFullSweep spec f η|
          = |(dobrushinFullSweep spec f ω - dobrushinPrefixSweep spec n f ω) +
              ((dobrushinPrefixSweep spec n f ω - dobrushinPrefixSweep spec n f η) -
                (dobrushinFullSweep spec f η - dobrushinPrefixSweep spec n f η))| := by ring_nf
        _ ≤ |dobrushinFullSweep spec f ω - dobrushinPrefixSweep spec n f ω| +
              |(dobrushinPrefixSweep spec n f ω - dobrushinPrefixSweep spec n f η) -
                (dobrushinFullSweep spec f η - dobrushinPrefixSweep spec n f η)| := abs_add_le _ _
        _ ≤ |dobrushinFullSweep spec f ω - dobrushinPrefixSweep spec n f ω| +
              (|dobrushinPrefixSweep spec n f ω - dobrushinPrefixSweep spec n f η| +
                |dobrushinFullSweep spec f η - dobrushinPrefixSweep spec n f η|) := by
              gcongr; exact abs_sub _ _
        _ = _ := by ring
    linarith
  have hRangeBound : ∀ M : ℕ,
      ∑ j ∈ Finset.range M, siteOsc (dobrushinFullSweep spec f) j ≤ spec.α * totalOsc f := by
    intro M
    have hTailLim : Tendsto (fun n : ℕ => spec.α * totalOsc f + 2 * (M : ℝ) * tail n) atTop
        (𝓝 (spec.α * totalOsc f)) := by
      have hMul : Tendsto (fun n : ℕ => 2 * (M : ℝ) * tail n) atTop (𝓝 (2 * (M : ℝ) * 0)) :=
        tendsto_const_nhds.mul hTailZero
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add hMul
    refine ge_of_tendsto hTailLim (eventually_atTop.mpr ⟨M, fun n hn => ?_⟩)
    have hSumM : ∑ j ∈ Finset.range M, siteOsc (dobrushinFullSweep spec f) j ≤
        (∑ j ∈ Finset.range M, siteOsc (dobrushinPrefixSweep spec n f) j) +
          2 * (M : ℝ) * tail n := by
      calc
        ∑ j ∈ Finset.range M, siteOsc (dobrushinFullSweep spec f) j
          ≤ ∑ j ∈ Finset.range M, (siteOsc (dobrushinPrefixSweep spec n f) j + 2 * tail n) :=
            Finset.sum_le_sum fun j _ => hOscPoint j n
        _ = (∑ j ∈ Finset.range M, siteOsc (dobrushinPrefixSweep spec n f) j) +
              (M : ℝ) * (2 * tail n) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (∑ j ∈ Finset.range M, siteOsc (dobrushinPrefixSweep spec n f) j) +
              2 * (M : ℝ) * tail n := by ring
    have hSubM : ∑ j ∈ Finset.range M, siteOsc (dobrushinPrefixSweep spec n f) j ≤
        ∑ j ∈ Finset.range n, siteOsc (dobrushinPrefixSweep spec n f) j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ =>
        siteOsc_nonneg (prefixSweep_dobrushinObs spec hfFull n).1 j
    have hLyap := prefixSweep_lyapunov spec hfFull n
    have hTailNonneg : 0 ≤ spec.α *
        (∑' j : ℕ, if n ≤ j then siteOsc (dobrushinPrefixSweep spec n f) j else 0) :=
      mul_nonneg spec.α_nonneg (tsum_nonneg fun j => by
        split_ifs <;> [exact siteOsc_nonneg (prefixSweep_dobrushinObs spec hfFull n).1 j; exact le_rfl])
    linarith
  have hFinsetBound : ∀ s : Finset ℕ,
      ∑ j ∈ s, siteOsc (dobrushinFullSweep spec f) j ≤ spec.α * totalOsc f := by
    intro s
    let M : ℕ := s.sup id + 1
    have hSub : s ⊆ Finset.range M := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun j _ _ =>
      siteOsc_nonneg hBoundT j).trans (hRangeBound M)
  have hSumT : Summable (siteOsc (dobrushinFullSweep spec f)) :=
    summable_of_sum_le (fun j => siteOsc_nonneg hBoundT j) hFinsetBound
  exact ⟨⟨hBoundT, hQLT, hSumT⟩, hSumT.tsum_le_of_sum_le hFinsetBound⟩

private lemma fullSweep_iterate_contraction {S : Type*} [Nonempty S]
    (spec : DobrushinSpec S) {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) (k : ℕ) :
    DobrushinObs ((dobrushinFullSweep spec)^[k] f) ∧
      totalOsc ((dobrushinFullSweep spec)^[k] f) ≤ spec.α ^ k * totalOsc f := by
  induction k with
  | zero =>
    simp [hf]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hStep := fullSweep_dobrushinObs_and_contraction spec ih.1
    refine ⟨hStep.1, ?_⟩
    calc
      totalOsc (dobrushinFullSweep spec ((dobrushinFullSweep spec)^[k] f))
        ≤ spec.α * totalOsc ((dobrushinFullSweep spec)^[k] f) := hStep.2
      _ ≤ spec.α * (spec.α ^ k * totalOsc f) := mul_le_mul_of_nonneg_left ih.2 spec.α_nonneg
      _ = spec.α ^ (k + 1) * totalOsc f := by rw [pow_succ']; ring

private lemma fullSweep_range_bounds {S : Type*} [Nonempty S]
    (spec : DobrushinSpec S) {f : (ℕ → S) → ℝ} (hf : DobrushinObs f)
    {a b : ℝ} (hab : ∀ ω : ℕ → S, a ≤ f ω ∧ f ω ≤ b) :
    ∀ ω : ℕ → S, a ≤ dobrushinFullSweep spec f ω ∧ dobrushinFullSweep spec f ω ≤ b := by
  have hStep : ∀ n : ℕ, ∀ ω : ℕ → S,
      a ≤ dobrushinPrefixSweep spec n f ω ∧ dobrushinPrefixSweep spec n f ω ≤ b := by
    intro n
    induction n with
    | zero => exact hab
    | succ n ih =>
      intro ω
      have hBn : BoundedObs (dobrushinPrefixSweep spec n f) :=
        (prefixSweep_dobrushinObs spec hf n).1
      constructor
      · have hL := spec.local_mono n (fun _ => a) (dobrushinPrefixSweep spec n f) ω
          (boundedObs_const a) hBn fun x _ => (ih x).1
        rwa [spec.map_const] at hL
      · have hU := spec.local_mono n (dobrushinPrefixSweep spec n f) (fun _ => b) ω
          hBn (boundedObs_const b) fun x _ => (ih x).2
        rwa [spec.map_const] at hU
  intro ω
  have hConv := (prefixSweep_uniform_tendsto spec hf).1 ω
  exact ⟨ge_of_tendsto hConv (Eventually.of_forall fun n => (hStep n ω).1),
    le_of_tendsto hConv (Eventually.of_forall fun n => (hStep n ω).2)⟩

private lemma fullSweep_step_abs_le_totalOsc {S : Type*} [Nonempty S]
    (spec : DobrushinSpec S) {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) (ω : ℕ → S) :
    |dobrushinFullSweep spec f ω - f ω| ≤ totalOsc f := by
  have hBounds : ∀ x : ℕ → S, f ω - totalOsc f ≤ f x ∧ f x ≤ f ω + totalOsc f := fun x => by
    have hD := abs_sub_le_totalOsc hf x ω
    exact ⟨by linarith [(abs_le.mp hD).1], by linarith [(abs_le.mp hD).2]⟩
  have hT := fullSweep_range_bounds spec hf hBounds ω
  rw [abs_le]
  exact ⟨by linarith [hT.1], by linarith [hT.2]⟩

private lemma probExpectation_abs_sub_le {S : Type*} (μ : ProbExpectation S)
    {f g : (ℕ → S) → ℝ} (hf : BoundedObs f) (hg : BoundedObs g) {c : ℝ}
    (hDiff : ∀ ω : ℕ → S, |f ω - g ω| ≤ c) :
    |μ.eval f - μ.eval g| ≤ c := by
  have hSub : μ.eval (fun x => f x - g x) = μ.eval f - μ.eval g := by
    have hEq : (fun x => f x - g x) = fun x => f x + (-1) * g x := by ext x; ring
    rw [hEq, μ.eval_add f (fun x => (-1) * g x) hf (boundedObs_smul (-1) hg),
      μ.eval_smul (-1) g hg]
    ring
  rw [← hSub, abs_le]
  constructor
  · have hL := μ.eval_mono (fun _ => -c) (fun x => f x - g x)
      (boundedObs_const (-c)) (boundedObs_sub hf hg) fun x => (abs_le.mp (hDiff x)).1
    rwa [μ.eval_const] at hL
  · have hU := μ.eval_mono (fun x => f x - g x) (fun _ => c)
      (boundedObs_sub hf hg) (boundedObs_const c) fun x => (abs_le.mp (hDiff x)).2
    rwa [μ.eval_const] at hU

private lemma probExpectation_bounds_osc {S : Type*} [Nonempty S]
    (μ₁ μ₂ : ProbExpectation S) {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) :
    |μ₁.eval f - μ₂.eval f| ≤ totalOsc f := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let ω₀ : ℕ → S := fun _ => s₀
  rcases hf.1 with ⟨B, hB⟩
  let a : ℝ := sInf (Set.range f)
  let b : ℝ := sSup (Set.range f)
  have hNE : (Set.range f).Nonempty := ⟨f ω₀, ω₀, rfl⟩
  have hBA : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hB x)).2⟩
  have hBB : BddBelow (Set.range f) := ⟨-B, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hB x)).1⟩
  have ha : ∀ x, a ≤ f x := fun x => csInf_le hBB ⟨x, rfl⟩
  have hb : ∀ x, f x ≤ b := fun x => le_csSup hBA ⟨x, rfl⟩
  have hSpan : b - a ≤ totalOsc f := by
    have hPair : ∀ x y : ℕ → S, f x ≤ f y + totalOsc f := fun x y => by
      linarith [(abs_le.mp (abs_sub_le_totalOsc hf x y)).2]
    have hU : ∀ y : ℕ → S, b ≤ f y + totalOsc f := fun y =>
      csSup_le hNE (by rintro _ ⟨x, rfl⟩; exact hPair x y)
    have hL : b - totalOsc f ≤ a := le_csInf hNE (by rintro _ ⟨y, rfl⟩; linarith [hU y])
    linarith
  have h1a : a ≤ μ₁.eval f := by
    have h := μ₁.eval_mono (fun _ => a) f (boundedObs_const a) hf.1 ha
    rwa [μ₁.eval_const] at h
  have h1b : μ₁.eval f ≤ b := by
    have h := μ₁.eval_mono f (fun _ => b) hf.1 (boundedObs_const b) hb
    rwa [μ₁.eval_const] at h
  have h2a : a ≤ μ₂.eval f := by
    have h := μ₂.eval_mono (fun _ => a) f (boundedObs_const a) hf.1 ha
    rwa [μ₂.eval_const] at h
  have h2b : μ₂.eval f ≤ b := by
    have h := μ₂.eval_mono f (fun _ => b) hf.1 (boundedObs_const b) hb
    rwa [μ₂.eval_const] at h
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma dlr_implies_fullSweep_invariant {S : Type*} [Nonempty S]
    (spec : DobrushinSpec S) (μ : ProbExpectation S)
    (hDLR : ∀ i : ℕ, ∀ g : (ℕ → S) → ℝ, DobrushinObs g → μ.eval (spec.γ i g) = μ.eval g)
    {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) :
    μ.eval (dobrushinFullSweep spec f) = μ.eval f := by
  have hPrefEq : ∀ n : ℕ, μ.eval (dobrushinPrefixSweep spec n f) = μ.eval f := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [dobrushinPrefixSweep, hDLR n _ (prefixSweep_dobrushinObs spec hf n), ih]
  obtain ⟨_, hTailBound⟩ := prefixSweep_uniform_tendsto spec hf
  have hDiag := (prefixSweep_diag_summable spec hf).1
  have hTailZero := tail_tendsto_zero hDiag
    (fun k => siteOsc_nonneg (prefixSweep_dobrushinObs spec hf k).1 k)
  have hT := (fullSweep_dobrushinObs_and_contraction spec hf).1
  have hAbsLe : ∀ n : ℕ, |μ.eval (dobrushinFullSweep spec f) - μ.eval f| ≤
      ∑' k : ℕ, if n ≤ k then siteOsc (dobrushinPrefixSweep spec k f) k else 0 := by
    intro n
    rw [← hPrefEq n]
    exact probExpectation_abs_sub_le μ hT.1 (prefixSweep_dobrushinObs spec hf n).1 (hTailBound n)
  have hLe0 : |μ.eval (dobrushinFullSweep spec f) - μ.eval f| ≤ 0 :=
    ge_of_tendsto hTailZero (Eventually.of_forall hAbsLe)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hLe0)

private lemma fullSweep_iterates_converge {S : Type*} [Nonempty S]
    (spec : DobrushinSpec S) {f : (ℕ → S) → ℝ} (hf : DobrushinObs f) :
    ∃ L : ℝ, ∀ ω : ℕ → S,
      Tendsto (fun k : ℕ => (dobrushinFullSweep spec)^[k] f ω) atTop (𝓝 L) ∧
      ∀ k : ℕ, |(dobrushinFullSweep spec)^[k] f ω - L| ≤ spec.α ^ k * totalOsc f := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let ω₀ : ℕ → S := fun _ => s₀
  have hStep : ∀ k : ℕ,
      |(dobrushinFullSweep spec)^[k + 1] f ω₀ - (dobrushinFullSweep spec)^[k] f ω₀| ≤
        spec.α ^ k * totalOsc f := by
    intro k
    have hk := fullSweep_iterate_contraction spec hf k
    rw [Function.iterate_succ_apply']
    exact (fullSweep_step_abs_le_totalOsc spec hk.1 ω₀).trans hk.2
  have hGeomSum : Summable (fun k : ℕ => spec.α ^ k * totalOsc f) :=
    (summable_geometric_of_lt_one spec.α_nonneg spec.α_lt_one).mul_right (totalOsc f)
  have hCauchy : CauchySeq (fun k : ℕ => (dobrushinFullSweep spec)^[k] f ω₀) := by
    refine cauchySeq_of_summable_dist ?_
    refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) (fun k => ?_) hGeomSum
    rw [Real.dist_eq, abs_sub_comm]
    exact hStep k
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨L, fun ω => ?_⟩
  have hDiffω : ∀ k : ℕ,
      |(dobrushinFullSweep spec)^[k] f ω - (dobrushinFullSweep spec)^[k] f ω₀| ≤
        spec.α ^ k * totalOsc f := by
    intro k
    have hk := fullSweep_iterate_contraction spec hf k
    exact (abs_sub_le_totalOsc hk.1 ω ω₀).trans hk.2
  have hPowZero : Tendsto (fun k : ℕ => spec.α ^ k * totalOsc f) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one spec.α_nonneg spec.α_lt_one).mul_const (totalOsc f)
  have hConvω : Tendsto (fun k : ℕ => (dobrushinFullSweep spec)^[k] f ω) atTop (𝓝 L) := by
    have hDiffZero : Tendsto (fun k : ℕ =>
        (dobrushinFullSweep spec)^[k] f ω - (dobrushinFullSweep spec)^[k] f ω₀) atTop (𝓝 0) :=
      squeeze_zero_norm hDiffω hPowZero
    simpa only [sub_add_cancel, zero_add] using hDiffZero.add hL
  refine ⟨hConvω, fun k => ?_⟩
  have hBounds : ∀ m : ℕ,
      (dobrushinFullSweep spec)^[k] f ω - spec.α ^ k * totalOsc f ≤
        (dobrushinFullSweep spec)^[k + m] f ω ∧
      (dobrushinFullSweep spec)^[k + m] f ω ≤
        (dobrushinFullSweep spec)^[k] f ω + spec.α ^ k * totalOsc f := by
    intro m
    have hAll : ∀ x : ℕ → S,
        (dobrushinFullSweep spec)^[k] f ω - spec.α ^ k * totalOsc f ≤
          (dobrushinFullSweep spec)^[k + m] f x ∧
        (dobrushinFullSweep spec)^[k + m] f x ≤
          (dobrushinFullSweep spec)^[k] f ω + spec.α ^ k * totalOsc f := by
      induction m with
      | zero =>
        intro x
        rw [add_zero]
        have hk := fullSweep_iterate_contraction spec hf k
        have hD := (abs_sub_le_totalOsc hk.1 x ω).trans hk.2
        exact ⟨by linarith [(abs_le.mp hD).1], by linarith [(abs_le.mp hD).2]⟩
      | succ m ih =>
        intro x
        have hEq : k + (m + 1) = (k + m) + 1 := by omega
        rw [hEq, Function.iterate_succ_apply']
        exact fullSweep_range_bounds spec (fullSweep_iterate_contraction spec hf (k + m)).1 ih x
    exact hAll ω
  have hShift : Tendsto (fun m : ℕ => (dobrushinFullSweep spec)^[k + m] f ω) atTop (𝓝 L) :=
    hConvω.comp ((tendsto_add_atTop_nat k).congr fun m => add_comm m k)
  have hLow : (dobrushinFullSweep spec)^[k] f ω - spec.α ^ k * totalOsc f ≤ L :=
    ge_of_tendsto hShift (Eventually.of_forall fun m => (hBounds m).1)
  have hHigh : L ≤ (dobrushinFullSweep spec)^[k] f ω + spec.α ^ k * totalOsc f :=
    le_of_tendsto hShift (Eventually.of_forall fun m => (hBounds m).2)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2 (Dobrushin Uniqueness, Oscillation Contraction, and Infinite-Volume Limit).**
    For any nonempty single-site state space `S` and any single-site Feller specification
    `spec : DobrushinSpec S` satisfying Dobrushin's variational total-variation interdependence
    bound `∑'_j C i j ≤ α < 1`:
    1. Every bounded local observable (`DependsOnlyOn Λ f`) belongs to `DobrushinObs`, and every
       `f ∈ DobrushinObs` satisfies the global oscillation bound `|f ω - f η| ≤ totalOsc f`.
    2. Single-site oscillation inequalities derived directly from `dobrushin_tv`:
       `siteOsc (spec.γ i f) i = 0` and `∀ j ≠ i, siteOsc (spec.γ i f) j ≤ siteOsc f j + C i j * siteOsc f i`.
    3. Exact 1-step and `k`-step geometric contraction of the full-lattice sweep
       `T = dobrushinFullSweep spec`:
       `totalOsc (T f) ≤ α * totalOsc f` and `totalOsc (T^[k] f) ≤ α^k * totalOsc f`.
    4. **Existence & Uniqueness of DLR Gibbs States**: there exists a canonical infinite-volume
       limit functional `μ_∞ : ((ℕ → S) → ℝ) → ℝ` (with `|T^[k] f ω - μ_∞ f| ≤ α^k * totalOsc f`
       uniformly in `ω`) such that for EVERY pair of probability expectations `μ₁, μ₂` satisfying
       either single-site DLR (`∀ i g, DobrushinObs g → μ_r (γ i g) = μ_r g`) or `T`-invariance
       (`∀ g, DobrushinObs g → μ_r (T g) = μ_r g`),
       `∀ k, |μ₁ f - μ₂ f| ≤ α^k * totalOsc f` and `μ₁ f = μ_∞ f ∧ μ₂ f = μ_∞ f ∧ μ₁ f = μ₂ f`.
    5. **Infinite-Volume Cauchy Convergence Independent of Boundary Conditions**: for EVERY
       exhausting sequence of finite-volume DLR expectations `(μ_n)_{n : ℕ}` consistent on
       `{0, ..., n - 1}` (`∀ n i, i < n → ∀ g, DobrushinObs g → μ_n (γ i g) = μ_n g`, with
       completely arbitrary boundary conditions outside `Finset.range n`), `(fun n => μ_n f)` is
       a Cauchy sequence in `ℝ` converging to `μ_∞ f` (and `μ_∞` satisfies every single-site DLR
       equation `μ_∞ (γ i f) = μ_∞ f`). -/
theorem thm_dobrushin_uniqueness_wasserstein_contraction_and_infinite_volume_limit
    {S : Type*} [Nonempty S] (spec : DobrushinSpec S) :
    (∀ (Λ : Finset ℕ) (f : (ℕ → S) → ℝ), BoundedObs f → DependsOnlyOn Λ f → DobrushinObs f) ∧
    (∀ f : (ℕ → S) → ℝ, DobrushinObs f → ∀ ω η : ℕ → S, |f ω - f η| ≤ totalOsc f) ∧
    (∀ (i : ℕ) (f : (ℕ → S) → ℝ), BoundedObs f →
      siteOsc (spec.γ i f) i = 0 ∧
      ∀ j : ℕ, j ≠ i → siteOsc (spec.γ i f) j ≤ siteOsc f j + spec.C i j * siteOsc f i) ∧
    (∀ f : (ℕ → S) → ℝ, DobrushinObs f →
      DobrushinObs (dobrushinFullSweep spec f) ∧
      totalOsc (dobrushinFullSweep spec f) ≤ spec.α * totalOsc f ∧
      ∀ k : ℕ, DobrushinObs ((dobrushinFullSweep spec)^[k] f) ∧
        totalOsc ((dobrushinFullSweep spec)^[k] f) ≤ spec.α ^ k * totalOsc f) ∧
    (∃ μ_inf : ((ℕ → S) → ℝ) → ℝ,
      (∀ f : (ℕ → S) → ℝ, DobrushinObs f → ∀ ω : ℕ → S,
        Tendsto (fun k : ℕ => (dobrushinFullSweep spec)^[k] f ω) atTop (𝓝 (μ_inf f)) ∧
        ∀ k : ℕ, |(dobrushinFullSweep spec)^[k] f ω - μ_inf f| ≤ spec.α ^ k * totalOsc f) ∧
      (∀ (μ₁ μ₂ : ProbExpectation S),
        (∀ g : (ℕ → S) → ℝ, DobrushinObs g → μ₁.eval (dobrushinFullSweep spec g) = μ₁.eval g) →
        (∀ g : (ℕ → S) → ℝ, DobrushinObs g → μ₂.eval (dobrushinFullSweep spec g) = μ₂.eval g) →
        ∀ f : (ℕ → S) → ℝ, DobrushinObs f →
          (∀ k : ℕ, |μ₁.eval f - μ₂.eval f| ≤ spec.α ^ k * totalOsc f) ∧
          μ₁.eval f = μ_inf f ∧ μ₂.eval f = μ_inf f ∧ μ₁.eval f = μ₂.eval f) ∧
      (∀ (μ₁ μ₂ : ProbExpectation S),
        (∀ i : ℕ, ∀ g : (ℕ → S) → ℝ, DobrushinObs g → μ₁.eval (spec.γ i g) = μ₁.eval g) →
        (∀ i : ℕ, ∀ g : (ℕ → S) → ℝ, DobrushinObs g → μ₂.eval (spec.γ i g) = μ₂.eval g) →
        ∀ f : (ℕ → S) → ℝ, DobrushinObs f →
          μ₁.eval f = μ_inf f ∧ μ₂.eval f = μ_inf f ∧ μ₁.eval f = μ₂.eval f) ∧
      (∀ (μ_seq : ℕ → ProbExpectation S),
        (∀ n i : ℕ, i < n → ∀ g : (ℕ → S) → ℝ, DobrushinObs g →
          (μ_seq n).eval (spec.γ i g) = (μ_seq n).eval g) →
        (∀ f : (ℕ → S) → ℝ, DobrushinObs f →
          CauchySeq (fun n : ℕ => (μ_seq n).eval f) ∧
          Tendsto (fun n : ℕ => (μ_seq n).eval f) atTop (𝓝 (μ_inf f))) ∧
        (∀ i : ℕ, ∀ f : (ℕ → S) → ℝ, DobrushinObs f → μ_inf (spec.γ i f) = μ_inf f))) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let ω₀ : ℕ → S := fun _ => s₀
  let μ_inf : ((ℕ → S) → ℝ) → ℝ := fun f =>
    limUnder atTop (fun k : ℕ => (dobrushinFullSweep spec)^[k] f ω₀)
  have hInfProp : ∀ f : (ℕ → S) → ℝ, DobrushinObs f → ∀ ω : ℕ → S,
      Tendsto (fun k : ℕ => (dobrushinFullSweep spec)^[k] f ω) atTop (𝓝 (μ_inf f)) ∧
      ∀ k : ℕ, |(dobrushinFullSweep spec)^[k] f ω - μ_inf f| ≤ spec.α ^ k * totalOsc f := by
    intro f hf
    obtain ⟨L, hL⟩ := fullSweep_iterates_converge spec hf
    have hEq : μ_inf f = L := (hL ω₀).1.limUnder_eq
    simpa only [hEq] using hL
  have hIterInvAny : ∀ (μ : ProbExpectation S),
      (∀ g : (ℕ → S) → ℝ, DobrushinObs g → μ.eval (dobrushinFullSweep spec g) = μ.eval g) →
      ∀ f : (ℕ → S) → ℝ, DobrushinObs f → ∀ k : ℕ,
        μ.eval ((dobrushinFullSweep spec)^[k] f) = μ.eval f := by
    intro μ hInv f hf k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', hInv _ (fullSweep_iterate_contraction spec hf k).1, ih]
  have hMuEqInf : ∀ (μ : ProbExpectation S),
      (∀ g : (ℕ → S) → ℝ, DobrushinObs g → μ.eval (dobrushinFullSweep spec g) = μ.eval g) →
      ∀ f : (ℕ → S) → ℝ, DobrushinObs f → μ.eval f = μ_inf f := by
    intro μ hInv f hf
    have hDistK : ∀ k : ℕ, |μ.eval f - μ_inf f| ≤ spec.α ^ k * totalOsc f := by
      intro k
      rw [← hIterInvAny μ hInv f hf k, ← μ.eval_const (μ_inf f)]
      exact probExpectation_abs_sub_le μ (fullSweep_iterate_contraction spec hf k).1.1
        (boundedObs_const _) fun ω => (hInfProp f hf ω).2 k
    have hPowZero : Tendsto (fun k : ℕ => spec.α ^ k * totalOsc f) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one spec.α_nonneg spec.α_lt_one).mul_const (totalOsc f)
    have hLe0 : |μ.eval f - μ_inf f| ≤ 0 := ge_of_tendsto hPowZero (Eventually.of_forall hDistK)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hLe0)
  refine ⟨fun _ _ hB hLoc => dobrushinObs_of_local hB hLoc,
    fun _ hf => abs_sub_le_totalOsc hf,
    fun i _ hf => ⟨siteOsc_gamma_self spec i hf, fun j hne => siteOsc_gamma_ne spec i j hne hf⟩,
    fun _ hf => ⟨(fullSweep_dobrushinObs_and_contraction spec hf).1,
      (fullSweep_dobrushinObs_and_contraction spec hf).2,
      fun k => fullSweep_iterate_contraction spec hf k⟩,
    ⟨μ_inf, hInfProp, ?_, ?_, ?_⟩⟩
  · intro μ₁ μ₂ hInv₁ hInv₂ f hf
    have h1 := hMuEqInf μ₁ hInv₁ f hf
    have h2 := hMuEqInf μ₂ hInv₂ f hf
    refine ⟨fun k => ?_, h1, h2, h1.trans h2.symm⟩
    rw [← hIterInvAny μ₁ hInv₁ f hf k, ← hIterInvAny μ₂ hInv₂ f hf k]
    exact (probExpectation_bounds_osc μ₁ μ₂ (fullSweep_iterate_contraction spec hf k).1).trans
      (fullSweep_iterate_contraction spec hf k).2
  · intro μ₁ μ₂ hDLR₁ hDLR₂ f hf
    have hInv₁ : ∀ g, DobrushinObs g → μ₁.eval (dobrushinFullSweep spec g) = μ₁.eval g :=
      fun _ hg => dlr_implies_fullSweep_invariant spec μ₁ hDLR₁ hg
    have hInv₂ : ∀ g, DobrushinObs g → μ₂.eval (dobrushinFullSweep spec g) = μ₂.eval g :=
      fun _ hg => dlr_implies_fullSweep_invariant spec μ₂ hDLR₂ hg
    have h1 := hMuEqInf μ₁ hInv₁ f hf
    have h2 := hMuEqInf μ₂ hInv₂ f hf
    exact ⟨h1, h2, h1.trans h2.symm⟩
  · intro μ_seq hFinDLR
    have hConvSeq : ∀ f : (ℕ → S) → ℝ, DobrushinObs f →
        Tendsto (fun n : ℕ => (μ_seq n).eval f) atTop (𝓝 (μ_inf f)) := by
      intro f hf
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hPowZero : Tendsto (fun k : ℕ => spec.α ^ k * totalOsc f) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one spec.α_nonneg spec.α_lt_one).mul_const (totalOsc f)
      obtain ⟨K, hK⟩ := (hPowZero.eventually (Iio_mem_nhds (half_pos hε))).exists
      have hTailSumZero :
          Tendsto (fun n : ℕ =>
            ∑ r ∈ Finset.range K,
              ∑' j : ℕ, if n ≤ j then
                siteOsc (dobrushinPrefixSweep spec j ((dobrushinFullSweep spec)^[r] f)) j
              else 0) atTop (𝓝 0) := by
        have hEach : ∀ r ∈ Finset.range K,
            Tendsto (fun n : ℕ =>
              ∑' j : ℕ, if n ≤ j then
                siteOsc (dobrushinPrefixSweep spec j ((dobrushinFullSweep spec)^[r] f)) j
              else 0) atTop (𝓝 0) := by
          intro r _
          have hr := (fullSweep_iterate_contraction spec hf r).1
          exact tail_tendsto_zero (prefixSweep_diag_summable spec hr).1
            (fun j => siteOsc_nonneg (prefixSweep_dobrushinObs spec hr j).1 j)
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range K) hEach
      obtain ⟨N₀, hN₀⟩ := (hTailSumZero.eventually
        (Iio_mem_nhds (half_pos hε))).exists_forall_of_atTop
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hStepN : ∀ r : ℕ,
          |(μ_seq n).eval ((dobrushinFullSweep spec)^[r + 1] f) -
            (μ_seq n).eval ((dobrushinFullSweep spec)^[r] f)| ≤
          ∑' j : ℕ, if n ≤ j then
            siteOsc (dobrushinPrefixSweep spec j ((dobrushinFullSweep spec)^[r] f)) j
          else 0 := by
        intro r
        have hr := (fullSweep_iterate_contraction spec hf r).1
        have hPrefEq : (μ_seq n).eval (dobrushinPrefixSweep spec n ((dobrushinFullSweep spec)^[r] f)) =
            (μ_seq n).eval ((dobrushinFullSweep spec)^[r] f) := by
          have hAux : ∀ m : ℕ, m ≤ n →
              (μ_seq n).eval (dobrushinPrefixSweep spec m ((dobrushinFullSweep spec)^[r] f)) =
                (μ_seq n).eval ((dobrushinFullSweep spec)^[r] f) := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ih =>
              rw [dobrushinPrefixSweep,
                hFinDLR n m (Nat.lt_of_succ_le hm) _ (prefixSweep_dobrushinObs spec hr m),
                ih (Nat.le_of_succ_le hm)]
          exact hAux n le_rfl
        rw [Function.iterate_succ_apply', ← hPrefEq]
        exact probExpectation_abs_sub_le (μ_seq n)
          (fullSweep_dobrushinObs_and_contraction spec hr).1.1
          (prefixSweep_dobrushinObs spec hr n).1
          ((prefixSweep_uniform_tendsto spec hr).2 n)
      have hTelK : |(μ_seq n).eval ((dobrushinFullSweep spec)^[K] f) - (μ_seq n).eval f| ≤
          ∑ r ∈ Finset.range K,
            ∑' j : ℕ, if n ≤ j then
              siteOsc (dobrushinPrefixSweep spec j ((dobrushinFullSweep spec)^[r] f)) j
            else 0 := by
        clear hK hN₀ hTailSumZero hn N₀
        induction K with
        | zero => simp
        | succ m ih =>
          calc
            |(μ_seq n).eval ((dobrushinFullSweep spec)^[m + 1] f) - (μ_seq n).eval f|
              = |((μ_seq n).eval ((dobrushinFullSweep spec)^[m + 1] f) -
                  (μ_seq n).eval ((dobrushinFullSweep spec)^[m] f)) +
                 ((μ_seq n).eval ((dobrushinFullSweep spec)^[m] f) - (μ_seq n).eval f)| := by ring_nf
            _ ≤ |(μ_seq n).eval ((dobrushinFullSweep spec)^[m + 1] f) -
                  (μ_seq n).eval ((dobrushinFullSweep spec)^[m] f)| +
                |(μ_seq n).eval ((dobrushinFullSweep spec)^[m] f) - (μ_seq n).eval f| := abs_add_le _ _
            _ ≤ (∑' j : ℕ, if n ≤ j then
                  siteOsc (dobrushinPrefixSweep spec j ((dobrushinFullSweep spec)^[m] f)) j else 0) +
                ∑ r ∈ Finset.range m, ∑' j : ℕ, if n ≤ j then
                  siteOsc (dobrushinPrefixSweep spec j ((dobrushinFullSweep spec)^[r] f)) j else 0 :=
                add_le_add (hStepN m) ih
            _ = ∑ r ∈ Finset.range (m + 1), ∑' j : ℕ, if n ≤ j then
                  siteOsc (dobrushinPrefixSweep spec j ((dobrushinFullSweep spec)^[r] f)) j else 0 := by
                rw [Finset.sum_range_succ, add_comm]
      have hCloseInf : |(μ_seq n).eval ((dobrushinFullSweep spec)^[K] f) - μ_inf f| ≤
          spec.α ^ K * totalOsc f := by
        rw [← (μ_seq n).eval_const (μ_inf f)]
        exact probExpectation_abs_sub_le (μ_seq n)
          (fullSweep_iterate_contraction spec hf K).1.1 (boundedObs_const _)
          fun ω => (hInfProp f hf ω).2 K
      have hTri : |(μ_seq n).eval f - μ_inf f| ≤
          |(μ_seq n).eval ((dobrushinFullSweep spec)^[K] f) - (μ_seq n).eval f| +
          |(μ_seq n).eval ((dobrushinFullSweep spec)^[K] f) - μ_inf f| := by
        calc
          |(μ_seq n).eval f - μ_inf f|
            = |((μ_seq n).eval f - (μ_seq n).eval ((dobrushinFullSweep spec)^[K] f)) +
                ((μ_seq n).eval ((dobrushinFullSweep spec)^[K] f) - μ_inf f)| := by ring_nf
          _ ≤ |(μ_seq n).eval f - (μ_seq n).eval ((dobrushinFullSweep spec)^[K] f)| +
                |(μ_seq n).eval ((dobrushinFullSweep spec)^[K] f) - μ_inf f| := abs_add_le _ _
          _ = |(μ_seq n).eval ((dobrushinFullSweep spec)^[K] f) - (μ_seq n).eval f| +
                |(μ_seq n).eval ((dobrushinFullSweep spec)^[K] f) - μ_inf f| := by rw [abs_sub_comm]
      have hN₀' := hN₀ n hn
      linarith
    refine ⟨fun f hf => ⟨(hConvSeq f hf).cauchySeq, hConvSeq f hf⟩, fun i f hf => ?_⟩
    have h1 := hConvSeq (spec.γ i f) (spec_dobrushinObs spec i hf)
    have h2 := hConvSeq f hf
    have hEv : (fun n : ℕ => (μ_seq n).eval (spec.γ i f)) =ᶠ[atTop]
        (fun n : ℕ => (μ_seq n).eval f) :=
      eventually_atTop.mpr ⟨i + 1, fun n hn => hFinDLR n i (Nat.lt_of_succ_le hn) f hf⟩
    exact tendsto_nhds_unique (h1.congr' hEv) h2

/-! ## Section 3: Fekete's Subadditive Lemma, Polymer Pressure Limit, and Ursell Series Convergence -/

private lemma fekete_subadditive_lemma (a : ℕ → ℝ)
    (hSub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n)
    (hLow : ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ a n) :
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop
      (𝓝 (sInf { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = a k / (k : ℝ) })) := by
  let S : Set ℝ := { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = a k / (k : ℝ) }
  let L : ℝ := sInf S
  have hNE : S.Nonempty := ⟨a 1 / ((1 : ℕ) : ℝ), 1, le_rfl, rfl⟩
  have hBB : BddBelow S := by
    rcases hLow with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro x ⟨k, hk, rfl⟩
    have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    exact (le_div_iff₀ hkPos).mpr (hc k hk)
  have hLeAll : ∀ n : ℕ, 1 ≤ n → L ≤ a n / (n : ℝ) := fun n hn =>
    csInf_le hBB ⟨n, hn, rfl⟩
  have hMulSub : ∀ q k : ℕ, 1 ≤ q → 1 ≤ k → a (q * k) ≤ (q : ℝ) * a k := by
    intro q k hq hk
    induction q with
    | zero => omega
    | succ q ih =>
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have hqk1 : 1 ≤ q * k := Nat.mul_pos hq1 hk
        have hEq : (q + 1) * k = q * k + k := by ring
        rw [hEq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [hSub (q * k) k hqk1 hk, ih hq1]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, ⟨k, hk, rfl⟩, hxLt⟩ := exists_lt_of_csInf_lt hNE (by linarith : L < L + ε / 2)
  have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  let B : ℝ := (Finset.Icc 1 k).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩ fun r => |a r|
  have hBNonneg : 0 ≤ B := le_trans (abs_nonneg (a 1))
    (Finset.le_sup' (f := fun r => |a r|) (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩))
  have hBGe : ∀ r : ℕ, 1 ≤ r → r ≤ k → a r ≤ B := fun r hr1 hrk =>
    (le_abs_self (a r)).trans
      (Finset.le_sup' (f := fun j => |a j|) (Finset.mem_Icc.mpr ⟨hr1, hrk⟩))
  let C : ℝ := (k : ℝ) * |a k / (k : ℝ)| + B
  have hCNonneg : 0 ≤ C := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / (ε / 2))
  let N₀ : ℕ := max k (max 1 N₁)
  refine ⟨N₀, fun n hn => ?_⟩
  have hnk : k ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hLowN : L ≤ a n / (n : ℝ) := hLeAll n hn1
  let q : ℕ := n / k
  let r : ℕ := n % k
  have hDiv : q * k + r = n := by
    simpa only [q, r, mul_comm] using Nat.div_add_mod n k
  have hq1 : 1 ≤ q := Nat.div_pos hnk (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hrLt : r < k := Nat.mod_lt n (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hUpperN : a n / (n : ℝ) < L + ε := by
    by_cases hr0 : r = 0
    · have hnEq : n = q * k := by omega
      have hLe : a n ≤ (q : ℝ) * a k := by rw [hnEq]; exact hMulSub q k hq1 hk
      have hDivLe : a n / (n : ℝ) ≤ a k / (k : ℝ) := by
        rw [div_le_iff₀ hnPos]
        have hCast : (n : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hnEq
        have hEqR : a k / (k : ℝ) * (n : ℝ) = (q : ℝ) * a k := by
          rw [hCast]; field_simp [hkPos.ne']
        linarith
      linarith
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hqk1 : 1 ≤ q * k := Nat.mul_pos hq1 hk
      have hAnLe : a n ≤ (q : ℝ) * a k + B := by
        calc
          a n = a (q * k + r) := by rw [hDiv]
          _ ≤ a (q * k) + a r := hSub (q * k) r hqk1 hr1
          _ ≤ (q : ℝ) * a k + B := add_le_add (hMulSub q k hq1 hk) (hBGe r hr1 hrLt.le)
      have hCast : (q : ℝ) * (k : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hDiv
      have hQak : (q : ℝ) * a k = ((n : ℝ) - (r : ℝ)) * (a k / (k : ℝ)) := by
        have hqEq : (q : ℝ) = ((n : ℝ) - (r : ℝ)) / (k : ℝ) := by
          rw [eq_div_iff hkPos.ne']; linarith
        rw [hqEq]; ring
      have hRLeK : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrLt.le
      have hNegBound : -(r : ℝ) * (a k / (k : ℝ)) ≤ (k : ℝ) * |a k / (k : ℝ)| := by
        calc
          -(r : ℝ) * (a k / (k : ℝ)) ≤ |-(r : ℝ) * (a k / (k : ℝ))| := le_abs_self _
          _ = (r : ℝ) * |a k / (k : ℝ)| := by rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg r)]
          _ ≤ (k : ℝ) * |a k / (k : ℝ)| := mul_le_mul_of_nonneg_right hRLeK (abs_nonneg _)
      have hNumLe : a n ≤ (n : ℝ) * (a k / (k : ℝ)) + C := by
        have h1 : (q : ℝ) * a k = (n : ℝ) * (a k / (k : ℝ)) + (-(r : ℝ) * (a k / (k : ℝ))) := by
          rw [hQak]; ring
        linarith
      have hDivLe : a n / (n : ℝ) ≤ a k / (k : ℝ) + C / (n : ℝ) := by
        rw [div_le_iff₀ hnPos, add_mul, div_mul_cancel₀ _ hnPos.ne']
        linarith
      have hCNLt : C / (n : ℝ) < ε / 2 := by
        have h1 : C / (ε / 2) < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hnN₁)
        rw [div_lt_iff₀ hnPos]
        have h2 := (div_lt_iff₀ (half_pos hε)).mp h1
        linarith
      linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Exact Ursell / cluster-expansion Taylor coefficients `u_k` of `log Z(z • w)` extracted via
    Cauchy's power series of the logarithmic derivative `Z'(z) / Z(z)` on the Kotecký-Preiss
    unit disk `‖z‖ ≤ 1`. -/
def polymerUrsellCoeff {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (w : Poly → ℂ) (Λ : Finset Poly) : ℕ → ℂ
  | 0 => 0
  | k + 1 =>
    let Zline : ℂ → ℂ := fun z => polymerZ incompat (fun γ => z * w γ) Λ
    let logDeriv : ℂ → ℂ := fun z => deriv Zline z / Zline z
    cauchyPowerSeries logDeriv 0 (1 : NNReal) k (fun _ => (1 : ℂ)) / ((k + 1 : ℕ) : ℂ)

private lemma fps_scalar_coeff_summable (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (r : NNReal) (hr : (r : ENNReal) < p.radius) :
    Summable (fun k : ℕ => ‖p k (fun _ => (1 : ℂ))‖ * (r : ℝ) ^ k) := by
  have hNormSum : Summable (fun k : ℕ => ‖p k‖ * (r : ℝ) ^ k) :=
    p.summable_norm_mul_pow hr
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hNormSum
  have hLe : ‖p k (fun _ => (1 : ℂ))‖ ≤ ‖p k‖ := by
    simpa only [norm_one, Finset.prod_const_one, mul_one] using
      (p k).le_opNorm (fun _ : Fin k => (1 : ℂ))
  exact mul_le_mul_of_nonneg_right hLe (pow_nonneg r.2 k)

private lemma polymer_ursell_expansion {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (R a : Poly → ℝ) (Λ : Finset Poly)
    (hRKP : RadiusKoteckyPreissCond incompat R a Λ)
    (w : Poly → ℂ) (hw : w ∈ ClosedPolymerPolydisk R Λ) :
    (∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ => ‖polymerUrsellCoeff incompat w Λ k‖ * r ^ k)) ∧
    (∀ z : ℂ, ‖z‖ < 1 →
      Summable (fun k : ℕ => polymerUrsellCoeff incompat w Λ k * z ^ k) ∧
      Complex.exp (∑' k : ℕ, polymerUrsellCoeff incompat w Λ k * z ^ k) =
        polymerZ incompat (fun γ => z * w γ) Λ ∧
      Real.log ‖polymerZ incompat (fun γ => z * w γ) Λ‖ =
        (∑' k : ℕ, polymerUrsellCoeff incompat w Λ k * z ^ k).re) := by
  let Zline : ℂ → ℂ := fun z => polymerZ incompat (fun γ => z * w γ) Λ
  let logDeriv : ℂ → ℂ := fun z => deriv Zline z / Zline z
  let p := cauchyPowerSeries logDeriv 0 (1 : NNReal)
  have hThm4 := thm_polymer_zero_free_polydisk_and_log_partition_bound
    incompat hRefl hSymm R a Λ hRKP
  have hDiffZ : Differentiable ℂ Zline := by
    have h0 : (fun _ : Poly => (0 : ℂ)) ∈ ClosedPolymerPolydisk R Λ := fun γ hγ => by
      have hNonneg : 0 ≤ R γ := le_trans (norm_nonneg (w γ)) (hw γ hγ)
      simpa only [norm_zero] using hNonneg
    have hLine := (hThm4 (fun _ => 0) h0 Λ Finset.Subset.rfl).1.2.2 w
    have hEq : (fun z : ℂ => polymerZ incompat (fun γ => (0 : ℂ) + z * w γ) Λ) = Zline := by
      ext z; simp [Zline]
    rwa [hEq] at hLine
  have hZneBall : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 : NNReal), Zline z ≠ 0 := by
    intro z hz
    have hzLe : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzw : (fun γ => z * w γ) ∈ ClosedPolymerPolydisk R Λ := by
      intro γ hγ
      rw [norm_mul]
      calc
        ‖z‖ * ‖w γ‖ ≤ 1 * R γ := mul_le_mul hzLe (hw γ hγ) (norm_nonneg _) zero_le_one
        _ = R γ := one_mul _
    exact (hThm4 (fun γ => z * w γ) hzw Λ Finset.Subset.rfl).1.1
  have hDiffLogDeriv : DifferentiableOn ℂ logDeriv (Metric.closedBall (0 : ℂ) (1 : NNReal)) :=
    hDiffZ.deriv.differentiableOn.div hDiffZ.differentiableOn hZneBall
  have hFPS : HasFPowerSeriesOnBall logDeriv p 0 (1 : NNReal) :=
    hDiffLogDeriv.hasFPowerSeriesOnBall zero_lt_one
  have hCoeffSum : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ => ‖p k (fun _ => (1 : ℂ))‖ * r ^ k) := by
    intro r hr0 hr1
    let r' : NNReal := ⟨r, hr0⟩
    have hrLt : (r' : ENNReal) < p.radius := by
      have h1 : (r' : ENNReal) < ((1 : NNReal) : ENNReal) := ENNReal.coe_lt_coe.mpr hr1
      exact h1.trans_le hFPS.r_le
    exact fps_scalar_coeff_summable p r' hrLt
  have hUrsellAbs : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ => ‖polymerUrsellCoeff incompat w Λ k‖ * r ^ k) := by
    intro r hr0 hr1
    rw [← summable_nat_add_iff 1]
    have hDom : Summable (fun k : ℕ => ‖p k (fun _ => (1 : ℂ))‖ * r ^ k * r) :=
      (hCoeffSum r hr0 hr1).mul_right r
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hDom
    change ‖p k (fun _ => (1 : ℂ)) / ((k + 1 : ℕ) : ℂ)‖ * r ^ (k + 1) ≤ _
    rw [norm_div, Complex.norm_natCast, pow_succ]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hDivLe : ‖p k (fun _ => (1 : ℂ))‖ / ((k + 1 : ℕ) : ℝ) ≤ ‖p k (fun _ => (1 : ℂ))‖ :=
      div_le_self (norm_nonneg _) hk1
    calc
      ‖p k (fun _ => (1 : ℂ))‖ / ((k + 1 : ℕ) : ℝ) * (r ^ k * r)
        ≤ ‖p k (fun _ => (1 : ℂ))‖ * (r ^ k * r) :=
          mul_le_mul_of_nonneg_right hDivLe (by positivity)
      _ = ‖p k (fun _ => (1 : ℂ))‖ * r ^ k * r := by ring
  refine ⟨hUrsellAbs, fun z hz => ?_⟩
  have hSumZ : Summable (fun k : ℕ => polymerUrsellCoeff incompat w Λ k * z ^ k) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, norm_pow] using hUrsellAbs ‖z‖ (norm_nonneg z) hz
  let L : ℂ → ℂ := fun ζ => ∑' k : ℕ, polymerUrsellCoeff incompat w Λ k * ζ ^ k
  set r₀ : ℝ := (‖z‖ + 1) / 2 with hr₀Def
  have hr₀Pos : 0 < r₀ := by rw [hr₀Def]; linarith [norm_nonneg z]
  have hr₀Lt1 : r₀ < 1 := by rw [hr₀Def]; linarith
  have hzInBall : z ∈ Metric.ball (0 : ℂ) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, hr₀Def]; linarith
  have h0InBall : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := Metric.mem_ball_self hr₀Pos
  have hDerivL : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, HasDerivAt L (logDeriv ζ) ζ := by
    intro ζ hζ
    let g : ℕ → ℂ → ℂ := fun n y => polymerUrsellCoeff incompat w Λ n * y ^ n
    let g' : ℕ → ℂ → ℂ := fun n y =>
      match n with
      | 0 => 0
      | k + 1 => p k (fun _ => (1 : ℂ)) * y ^ k
    let u : ℕ → ℝ := fun n =>
      match n with
      | 0 => 0
      | k + 1 => ‖p k (fun _ => (1 : ℂ))‖ * r₀ ^ k
    have hu : Summable u := by
      rw [← summable_nat_add_iff 1]
      exact hCoeffSum r₀ hr₀Pos.le hr₀Lt1
    have hg : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) r₀, HasDerivAt (g n) (g' n y) y := by
      intro n y _
      cases n with
      | zero =>
        simpa [g, g', polymerUrsellCoeff] using hasDerivAt_const y (0 : ℂ)
      | succ k =>
        have hPow := hasDerivAt_pow (k + 1) y
        have hMul := hPow.const_mul (polymerUrsellCoeff incompat w Λ (k + 1))
        have hkNe : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hEq : polymerUrsellCoeff incompat w Λ (k + 1) * (((k : ℂ) + 1) * y ^ k) =
            g' (k + 1) y := by
          change (p k (fun _ => (1 : ℂ)) / ((k + 1 : ℕ) : ℂ)) * (((k : ℂ) + 1) * y ^ k) =
            p k (fun _ => (1 : ℂ)) * y ^ k
          rw [Nat.cast_add, Nat.cast_one]
          field_simp [hkNe]
        have hMul' : HasDerivAt (g (k + 1))
            (polymerUrsellCoeff incompat w Λ (k + 1) * (((k : ℂ) + 1) * y ^ k)) y := by
          simpa [g, Nat.cast_add, Nat.cast_one] using hMul
        rwa [hEq] at hMul'
    have hg' : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) r₀, ‖g' n y‖ ≤ u n := by
      intro n y hy
      have hyLe : ‖y‖ ≤ r₀ := (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < r₀).le
      cases n with
      | zero => simp [g', u]
      | succ k =>
        simp only [g', u, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hyLe k) (norm_nonneg _)
    have hg0 : Summable (fun n : ℕ => g n 0) := by
      refine summable_of_ne_finset_zero (s := ∅) fun n _ => ?_
      cases n with
      | zero => simp [g, polymerUrsellCoeff]
      | succ k => simp [g]
    have hRaw := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball (0 : ℂ) r₀).isPreconnected hg hg' h0InBall hg0 hζ
    have hTsumEq : ∑' n : ℕ, g' n ζ = logDeriv ζ := by
      have hSumG' : Summable (fun n : ℕ => g' n ζ) :=
        Summable.of_norm_bounded hu fun n => hg' n ζ hζ
      rw [hSumG'.tsum_eq_zero_add]
      simp only [g', zero_add]
      have hζBall1 : ζ ∈ Metric.eball (0 : ℂ) ((1 : NNReal) : ENNReal) := by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
        have hLt1 : ‖ζ‖ < 1 := lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hζ) hr₀Lt1
        exact ENNReal.coe_lt_coe.mpr hLt1
      have hHasSum := hFPS.hasSum hζBall1
      simp only [zero_add] at hHasSum
      have hEval : ∀ k : ℕ, p k (fun _ : Fin k => ζ) = p k (fun _ : Fin k => (1 : ℂ)) * ζ ^ k := by
        intro k
        have hSmul : (fun _ : Fin k => ζ) = fun _ : Fin k => ζ • (1 : ℂ) := by
          ext _; simp
        rw [hSmul, ContinuousMultilinearMap.map_smul_univ]
        simp [mul_comm]
      simp_rw [hEval] at hHasSum
      exact hHasSum.tsum_eq
    rwa [hTsumEq] at hRaw
  let H : ℂ → ℂ := fun ζ => Complex.exp (-L ζ) * Zline ζ
  have hDiffH : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) r₀) := by
    intro ζ hζ
    have hLζ := (hDerivL ζ hζ).neg.cexp
    have hZζ := (hDiffZ ζ).hasDerivAt
    exact (hLζ.mul hZζ).differentiableAt.differentiableWithinAt
  have hDerivH0 : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, deriv H ζ = 0 := by
    intro ζ hζ
    have hLζ := hDerivL ζ hζ
    have hZζ := (hDiffZ ζ).hasDerivAt
    have hHζ : HasDerivAt H
        (Complex.exp (-L ζ) * -logDeriv ζ * Zline ζ + Complex.exp (-L ζ) * deriv Zline ζ) ζ :=
      (hLζ.neg.cexp).mul hZζ
    have hZne : Zline ζ ≠ 0 := hZneBall ζ (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hζ) hr₀Lt1).le)
    rw [hHζ.deriv]
    simp only [logDeriv]
    field_simp [hZne]
    ring
  have hHconst : H z = H 0 :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r₀).isPreconnected
      hDiffH hDerivH0 hzInBall h0InBall
  have hL0 : L 0 = 0 := by
    have hAll0 : ∀ k : ℕ, polymerUrsellCoeff incompat w Λ k * (0 : ℂ) ^ k = 0 := by
      intro k
      cases k with
      | zero => simp [polymerUrsellCoeff]
      | succ k => simp
    simp only [L, hAll0, tsum_zero]
  have hZ0 : Zline 0 = 1 := by
    unfold Zline polymerZ
    have hSing : ∀ Γ ∈ Λ.powerset.filter (Compatible incompat),
        (∏ _γ ∈ Γ, ((0 : ℂ) * w _γ)) = if Γ = ∅ then (1 : ℂ) else 0 := by
      intro Γ _
      by_cases hE : Γ = ∅
      · subst hE; simp
      · obtain ⟨γ₀, hγ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        simp only [hE, ↓reduceIte, zero_mul]
        exact Finset.prod_eq_zero hγ₀ rfl
    rw [Finset.sum_congr rfl hSing, Finset.sum_ite_eq']
    have hEmptyMem : (∅ : Finset Poly) ∈ Λ.powerset.filter (Compatible incompat) := by
      simp [Compatible]
    simp [hEmptyMem]
  have hH0 : H 0 = 1 := by simp [H, hL0, hZ0]
  have hHz : Complex.exp (-L z) * Zline z = 1 := by simpa [H, hH0] using hHconst
  have hExpEq : Complex.exp (L z) = Zline z := by
    calc
      Complex.exp (L z) = Complex.exp (L z) * (Complex.exp (-L z) * Zline z) := by
        rw [hHz, mul_one]
      _ = (Complex.exp (L z) * Complex.exp (-L z)) * Zline z := by ring
      _ = Zline z := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hLogNorm : Real.log ‖Zline z‖ = (L z).re := by
    rw [← hExpEq, Complex.norm_exp, Real.log_exp]
  exact ⟨hSumZ, hExpEq, hLogNorm⟩

private lemma cauchy_majorant_power_series_convergence
    (u : ℕ → ℂ) (R C : ℝ) (hR : 0 < R) (_hC : 0 ≤ C)
    (hBound : ∀ k : ℕ, ‖u k‖ * R ^ k ≤ C)
    (r : ℝ) (hr0 : 0 ≤ r) (hrLt : r < R) :
    Summable (fun k : ℕ => ‖u k‖ * r ^ k) ∧
    (∑' k : ℕ, ‖u k‖ * r ^ k) ≤ C / (1 - r / R) ∧
    ∀ z : ℂ, ‖z‖ ≤ r →
      Summable (fun k : ℕ => u k * z ^ k) ∧
      ∀ N : ℕ,
        ‖(∑' k : ℕ, u k * z ^ k) - ∑ k ∈ Finset.range N, u k * z ^ k‖ ≤
          C * (r / R) ^ N / (1 - r / R) := by
  let q : ℝ := r / R
  have hq0 : 0 ≤ q := div_nonneg hr0 hR.le
  have hq1 : q < 1 := (div_lt_one hR).mpr hrLt
  have hGeom : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hTermLe : ∀ k : ℕ, ‖u k‖ * r ^ k ≤ C * q ^ k := by
    intro k
    have hRkPos : 0 < R ^ k := pow_pos hR k
    have hU : ‖u k‖ ≤ C / R ^ k := (le_div_iff₀ hRkPos).mpr (hBound k)
    calc
      ‖u k‖ * r ^ k ≤ (C / R ^ k) * r ^ k := mul_le_mul_of_nonneg_right hU (pow_nonneg hr0 k)
      _ = C * (r / R) ^ k := by rw [div_pow]; ring
  have hAbsSum : Summable (fun k : ℕ => ‖u k‖ * r ^ k) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hTermLe hGeom
  have hTotalLe : ∑' k : ℕ, ‖u k‖ * r ^ k ≤ C / (1 - q) := by
    calc
      ∑' k : ℕ, ‖u k‖ * r ^ k ≤ ∑' k : ℕ, C * q ^ k := hAbsSum.tsum_le_tsum hTermLe hGeom
      _ = C * ∑' k : ℕ, q ^ k := tsum_mul_left
      _ = C * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
      _ = C / (1 - q) := div_eq_mul_inv C (1 - q) |>.symm
  refine ⟨hAbsSum, hTotalLe, fun z hz => ?_⟩
  have hTermZ : ∀ k : ℕ, ‖u k * z ^ k‖ ≤ ‖u k‖ * r ^ k := fun k => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)
  have hSumZ : Summable (fun k : ℕ => u k * z ^ k) := Summable.of_norm_bounded hAbsSum hTermZ
  refine ⟨hSumZ, fun N => ?_⟩
  have hTailEq : (∑' k : ℕ, u k * z ^ k) - ∑ k ∈ Finset.range N, u k * z ^ k =
      ∑' k : ℕ, u (k + N) * z ^ (k + N) := by
    have hSplit := hSumZ.sum_add_tsum_nat_add N
    exact sub_eq_of_eq_add' hSplit.symm
  rw [hTailEq]
  have hShiftSum : Summable (fun k : ℕ => C * q ^ (k + N)) :=
    (summable_nat_add_iff N).mpr hGeom
  have hShiftNorm : Summable (fun k : ℕ => ‖u (k + N) * z ^ (k + N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => (hTermZ (k + N)).trans (hTermLe (k + N))) hShiftSum
  calc
    ‖∑' k : ℕ, u (k + N) * z ^ (k + N)‖
      ≤ ∑' k : ℕ, ‖u (k + N) * z ^ (k + N)‖ := norm_tsum_le_tsum_norm hShiftNorm
    _ ≤ ∑' k : ℕ, C * q ^ (k + N) :=
        hShiftNorm.tsum_le_tsum (fun k => (hTermZ (k + N)).trans (hTermLe (k + N))) hShiftSum
    _ = ∑' k : ℕ, (C * q ^ N) * q ^ k := by
        congr 1; ext k; rw [pow_add]; ring
    _ = (C * q ^ N) * ∑' k : ℕ, q ^ k := tsum_mul_left
    _ = (C * q ^ N) * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = C * q ^ N / (1 - q) := by rw [div_eq_mul_inv]

/-- **Theorem 3 (Fekete's Subadditive Lemma, Polymer Pressure Limit, and Ursell Convergence).**
    1. **Fekete's Subadditive Lemma**: for ANY sequence `a : ℕ → ℝ` satisfying
       `∀ m n, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n` and `∃ c, ∀ n ≥ 1, c * n ≤ a n`,
       `a n / n → sInf { a k / k | k ≥ 1 }`.
    2. **Thermodynamic Pressure Limit for Kotecký-Preiss Polymer Families**: given any polymer
       space `(Poly, incompat)` with reflexive symmetric `incompat`, radii `R`, weights `a`,
       uniform cap `M ≥ 0`, activity tuple `w`, and finite-volume family `(Λ n)` with
       `(Λ n).card = n`, `RadiusKoteckyPreissCond incompat R a (Λ n)`, `w ∈ ClosedPolymerPolydisk R (Λ n)`,
       and `∀ γ ∈ Λ n, max (a γ) (R γ) ≤ M` for all `n ≥ 1`:
       - If `‖polymerZ incompat w (Λ n)‖` is sub-multiplicative (`‖Z(m+n)‖ ≤ ‖Z(m)‖ * ‖Z(n)‖`),
         then `p_∞ = lim_{n → ∞} (1/n) log ‖Z(Λ n)‖` exists in `[-M, M]` and equals
         `sInf { (1/k) log ‖Z(Λ k)‖ | k ≥ 1 }`.
       - If `‖polymerZ incompat w (Λ n)‖` is super-multiplicative (`‖Z(m)‖ * ‖Z(n)‖ ≤ ‖Z(m+n)‖`),
         then `p_∞ = lim_{n → ∞} (1/n) log ‖Z(Λ n)‖` exists in `[-M, M]` and equals
         `sSup { (1/k) log ‖Z(Λ k)‖ | k ≥ 1 }`.
    3. **Ursell Cluster-Expansion Analytic Convergence**:
       - For every finite Kotecký-Preiss volume `Λ` and `w ∈ ClosedPolymerPolydisk R Λ`, the exact
         Ursell series `∑'_k polymerUrsellCoeff incompat w Λ k * z^k` converges absolutely on every
         compact sub-disk `r < 1` and satisfies the exact exponential identity
         `Complex.exp (∑'_k u_k z^k) = polymerZ incompat (fun γ => z * w γ) Λ` and
         `Real.log ‖polymerZ incompat (fun γ => z * w γ) Λ‖ = (∑'_k u_k z^k).re` for all `‖z‖ < 1`.
       - For any complex coefficient sequence `u : ℕ → ℂ` satisfying the Cauchy polydisk bound
         `∀ k, ‖u k‖ * R^k ≤ C` (`R > 0`, `C ≥ 0`), `∑'_k ‖u k‖ * r^k ≤ C / (1 - r / R)` with
         geometric truncation remainder `≤ C * (r / R)^N / (1 - r / R)` for all `0 ≤ r < R`. -/
theorem thm_fekete_subadditive_pressure_and_ursell_cluster_convergence :
    (∀ a : ℕ → ℝ,
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n) →
      (∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ a n) →
      Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop
        (𝓝 (sInf { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = a k / (k : ℝ) }))) ∧
    (∀ {Poly : Type*} [DecidableEq Poly]
      (incompat : Poly → Poly → Prop) [DecidableRel incompat]
      (_hRefl : ∀ γ, incompat γ γ)
      (_hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
      (R a : Poly → ℝ) (w : Poly → ℂ) (Λ : ℕ → Finset Poly) (M : ℝ),
      0 ≤ M →
      (∀ n : ℕ, 1 ≤ n →
        (Λ n).card = n ∧
        RadiusKoteckyPreissCond incompat R a (Λ n) ∧
        w ∈ ClosedPolymerPolydisk R (Λ n) ∧
        (∀ γ ∈ Λ n, max (a γ) (R γ) ≤ M)) →
      ((∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
          ‖polymerZ incompat w (Λ (m + n))‖ ≤
            ‖polymerZ incompat w (Λ m)‖ * ‖polymerZ incompat w (Λ n)‖) →
        ∃ p_inf : ℝ, -M ≤ p_inf ∧ p_inf ≤ M ∧
          Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log ‖polymerZ incompat w (Λ n)‖) atTop
            (𝓝 p_inf)) ∧
      ((∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
          ‖polymerZ incompat w (Λ m)‖ * ‖polymerZ incompat w (Λ n)‖ ≤
            ‖polymerZ incompat w (Λ (m + n))‖) →
        ∃ p_inf : ℝ, -M ≤ p_inf ∧ p_inf ≤ M ∧
          Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log ‖polymerZ incompat w (Λ n)‖) atTop
            (𝓝 p_inf))) ∧
    (∀ {Poly : Type*} [DecidableEq Poly]
      (incompat : Poly → Poly → Prop) [DecidableRel incompat]
      (_hRefl : ∀ γ, incompat γ γ)
      (_hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
      (R a : Poly → ℝ) (Λ : Finset Poly),
      RadiusKoteckyPreissCond incompat R a Λ →
      ∀ w ∈ ClosedPolymerPolydisk R Λ,
        (∀ r : ℝ, 0 ≤ r → r < 1 →
          Summable (fun k : ℕ => ‖polymerUrsellCoeff incompat w Λ k‖ * r ^ k)) ∧
        (∀ z : ℂ, ‖z‖ < 1 →
          Summable (fun k : ℕ => polymerUrsellCoeff incompat w Λ k * z ^ k) ∧
          Complex.exp (∑' k : ℕ, polymerUrsellCoeff incompat w Λ k * z ^ k) =
            polymerZ incompat (fun γ => z * w γ) Λ ∧
          Real.log ‖polymerZ incompat (fun γ => z * w γ) Λ‖ =
            (∑' k : ℕ, polymerUrsellCoeff incompat w Λ k * z ^ k).re)) ∧
    (∀ (u : ℕ → ℂ) (R C r : ℝ), 0 < R → 0 ≤ C → (∀ k : ℕ, ‖u k‖ * R ^ k ≤ C) →
      0 ≤ r → r < R →
      Summable (fun k : ℕ => ‖u k‖ * r ^ k) ∧
      (∑' k : ℕ, ‖u k‖ * r ^ k) ≤ C / (1 - r / R) ∧
      ∀ z : ℂ, ‖z‖ ≤ r →
        Summable (fun k : ℕ => u k * z ^ k) ∧
        ∀ N : ℕ,
          ‖(∑' k : ℕ, u k * z ^ k) - ∑ k ∈ Finset.range N, u k * z ^ k‖ ≤
            C * (r / R) ^ N / (1 - r / R)) := by
  refine ⟨fekete_subadditive_lemma, ?_, ?_, fun u R C r hR hC hB hr0 hrLt =>
    cauchy_majorant_power_series_convergence u R C hR hC hB r hr0 hrLt⟩
  · intro Poly _ incompat _ hRefl hSymm R a w Λ M hM0 hVol
    have hZpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖polymerZ incompat w (Λ n)‖ := fun n hn => by
      rcases hVol n hn with ⟨_, hRKP, hw, _⟩
      exact (thm_polymer_zero_free_polydisk_and_log_partition_bound
        incompat hRefl hSymm R a (Λ n) hRKP w hw (Λ n) Finset.Subset.rfl).1.2.1
    have hLogAbs : ∀ n : ℕ, 1 ≤ n →
        |(1 / (n : ℝ)) * Real.log ‖polymerZ incompat w (Λ n)‖| ≤ M := fun n hn => by
      rcases hVol n hn with ⟨hCard, hRKP, hw, hCap⟩
      have hB := (thm_polymer_zero_free_polydisk_and_log_partition_bound
        incompat hRefl hSymm R a (Λ n) hRKP w hw (Λ n) Finset.Subset.rfl).2.2.2.2.2 M hM0 hCap
      simpa only [hCard] using hB
    have hDivEq : ∀ n : ℕ,
        (1 / (n : ℝ)) * Real.log ‖polymerZ incompat w (Λ n)‖ =
          Real.log ‖polymerZ incompat w (Λ n)‖ / (n : ℝ) := fun n => by ring
    constructor
    · intro hSubMul
      let seq : ℕ → ℝ := fun n => Real.log ‖polymerZ incompat w (Λ n)‖
      have hSub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → seq (m + n) ≤ seq m + seq n := fun m n hm hn => by
        have hmPos := hZpos m hm
        have hnPos := hZpos n hn
        have hmnPos := hZpos (m + n) (by omega)
        calc
          Real.log ‖polymerZ incompat w (Λ (m + n))‖
            ≤ Real.log (‖polymerZ incompat w (Λ m)‖ * ‖polymerZ incompat w (Λ n)‖) :=
              Real.log_le_log hmnPos (hSubMul m n hm hn)
          _ = Real.log ‖polymerZ incompat w (Λ m)‖ + Real.log ‖polymerZ incompat w (Λ n)‖ :=
              Real.log_mul hmPos.ne' hnPos.ne'
      have hLow : ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ seq n := by
        refine ⟨-M, fun n hn => ?_⟩
        have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
        have h1 : -M ≤ (1 / (n : ℝ)) * seq n := (abs_le.mp (hLogAbs n hn)).1
        have h2 := mul_le_mul_of_nonneg_left h1 hnPos.le
        have hSimp : (n : ℝ) * ((1 / (n : ℝ)) * seq n) = seq n := by field_simp [hnPos.ne']
        linarith
      have hLim := fekete_subadditive_lemma seq hSub hLow
      let p_inf := sInf { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = seq k / (k : ℝ) }
      have hLim' : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log ‖polymerZ incompat w (Λ n)‖)
          atTop (𝓝 p_inf) := by simpa only [hDivEq] using hLim
      have hLo : -M ≤ p_inf :=
        ge_of_tendsto hLim' (eventually_atTop.mpr ⟨1, fun n hn => (abs_le.mp (hLogAbs n hn)).1⟩)
      have hHi : p_inf ≤ M :=
        le_of_tendsto hLim' (eventually_atTop.mpr ⟨1, fun n hn => (abs_le.mp (hLogAbs n hn)).2⟩)
      exact ⟨p_inf, hLo, hHi, hLim'⟩
    · intro hSuperMul
      let seq : ℕ → ℝ := fun n => -Real.log ‖polymerZ incompat w (Λ n)‖
      have hSub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → seq (m + n) ≤ seq m + seq n := fun m n hm hn => by
        have hmPos := hZpos m hm
        have hnPos := hZpos n hn
        have hProdPos : 0 < ‖polymerZ incompat w (Λ m)‖ * ‖polymerZ incompat w (Λ n)‖ :=
          mul_pos hmPos hnPos
        have hLogGe : Real.log ‖polymerZ incompat w (Λ m)‖ + Real.log ‖polymerZ incompat w (Λ n)‖ ≤
            Real.log ‖polymerZ incompat w (Λ (m + n))‖ := by
          rw [← Real.log_mul hmPos.ne' hnPos.ne']
          exact Real.log_le_log hProdPos (hSuperMul m n hm hn)
        simp only [seq]; linarith
      have hLow : ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ seq n := by
        refine ⟨-M, fun n hn => ?_⟩
        have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
        have h1 : (1 / (n : ℝ)) * Real.log ‖polymerZ incompat w (Λ n)‖ ≤ M :=
          (abs_le.mp (hLogAbs n hn)).2
        have h2 := mul_le_mul_of_nonneg_left h1 hnPos.le
        have hSimp : (n : ℝ) * ((1 / (n : ℝ)) * Real.log ‖polymerZ incompat w (Λ n)‖) =
            Real.log ‖polymerZ incompat w (Λ n)‖ := by field_simp [hnPos.ne']
        simp only [seq]; linarith
      have hLimNeg := fekete_subadditive_lemma seq hSub hLow
      let q_inf := sInf { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = seq k / (k : ℝ) }
      let p_inf := -q_inf
      have hLim' : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log ‖polymerZ incompat w (Λ n)‖)
          atTop (𝓝 p_inf) := by
        have hNeg := hLimNeg.neg
        have hEqFn : (fun n : ℕ => -(seq n / (n : ℝ))) =
            fun n : ℕ => (1 / (n : ℝ)) * Real.log ‖polymerZ incompat w (Λ n)‖ := by
          ext n; simp only [seq]; ring
        rwa [hEqFn] at hNeg
      have hLo : -M ≤ p_inf :=
        ge_of_tendsto hLim' (eventually_atTop.mpr ⟨1, fun n hn => (abs_le.mp (hLogAbs n hn)).1⟩)
      have hHi : p_inf ≤ M :=
        le_of_tendsto hLim' (eventually_atTop.mpr ⟨1, fun n hn => (abs_le.mp (hLogAbs n hn)).2⟩)
      exact ⟨p_inf, hLo, hHi, hLim'⟩
  · intro Poly _ incompat _ hRefl hSymm R a Λ hRKP w hw
    exact polymer_ursell_expansion incompat hRefl hSymm R a Λ hRKP w hw

/-! ## Section 4: Compact-Group Haar Intertwiners, Schur's Lemma, and Peter-Weyl Orthogonality -/

/-- Haar-averaged matrix intertwiner `P_M = ∫ g, (ρ g).1 * M * ((σ g).1)ᴴ ∂μ`, defined entrywise
    for arbitrary finite-dimensional unitary matrix representations `ρ, σ`. -/
def haarIntertwiner {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) {d₁ d₂ : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d₁) ℂ)
    (σ : G →* Matrix.unitaryGroup (Fin d₂) ℂ)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₂) ℂ :=
  Matrix.of fun i k => ∫ g : G, ((ρ g).1 * M * ((σ g).1)ᴴ) i k ∂μ

/-- A `ℂ`-linear subspace `W ⊆ (Fin d → ℂ)` is invariant under a unitary matrix representation
    `ρ : G →* U(d)` iff `(ρ g).1 *ᵥ v ∈ W` for all `g : G` and `v ∈ W`. -/
def IsInvariantSubmodule {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (W : Submodule ℂ (Fin d → ℂ)) : Prop :=
  ∀ g : G, ∀ v ∈ W, (ρ g).1 *ᵥ v ∈ W

/-- Irreducibility of a finite-dimensional unitary matrix representation `ρ : G →* U(d)`:
    positive dimension `0 < d` and no proper nontrivial `ρ`-invariant `ℂ`-subspaces. -/
def IsIrreducibleRep {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  0 < d ∧ ∀ W : Submodule ℂ (Fin d → ℂ), IsInvariantSubmodule ρ W → W = ⊥ ∨ W = ⊤

/-- Equivalence (isomorphism) of two matrix representations `ρ : G →* U(d₁)` and `σ : G →* U(d₂)`:
    existence of an intertwining `ℂ`-linear equivalence `A : (Fin d₂ → ℂ) ≃ₗ[ℂ] (Fin d₁ → ℂ)`. -/
def IsEquivRep {G : Type*} [Group G] {d₁ d₂ : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d₁) ℂ)
    (σ : G →* Matrix.unitaryGroup (Fin d₂) ℂ) : Prop :=
  ∃ A : (Fin d₂ → ℂ) ≃ₗ[ℂ] (Fin d₁ → ℂ),
    ∀ g : G, ∀ v : Fin d₂ → ℂ, (ρ g).1 *ᵥ (A v) = A ((σ g).1 *ᵥ v)

/-- Character `χ_ρ(g) = Tr((ρ g).1)` of a finite-dimensional unitary matrix representation `ρ`. -/
def repChar {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) : ℂ :=
  ((ρ g).1).trace

private lemma continuous_unitary_entry {G : Type*} [TopologicalSpace G] [Group G] {d : ℕ}
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (i j : Fin d) :
    Continuous (fun g : G => (ρ g).1 i j) :=
  (continuous_subtype_val.comp hρ).matrix_elem i j

private lemma integrable_of_continuous_compact {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    {f : G → ℂ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun g => hC g (Set.mem_univ g))

private lemma continuous_conj_entry_mul_entry {G : Type*} [TopologicalSpace G] [Group G]
    {d₁ d₂ : ℕ}
    {ρ : G →* Matrix.unitaryGroup (Fin d₁) ℂ} {σ : G →* Matrix.unitaryGroup (Fin d₂) ℂ}
    (hρ : Continuous ρ) (hσ : Continuous σ)
    (i j : Fin d₁) (k l : Fin d₂) :
    Continuous (fun g : G => starRingEnd ℂ ((σ g).1 k l) * (ρ g).1 i j) :=
  (Complex.continuous_conj.comp (continuous_unitary_entry hσ k l)).mul
    (continuous_unitary_entry hρ i j)

private lemma continuous_intertwiner_integrand {G : Type*} [TopologicalSpace G] [Group G]
    {d₁ d₂ : ℕ}
    {ρ : G →* Matrix.unitaryGroup (Fin d₁) ℂ} {σ : G →* Matrix.unitaryGroup (Fin d₂) ℂ}
    (hρ : Continuous ρ) (hσ : Continuous σ)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (i : Fin d₁) (k : Fin d₂) :
    Continuous (fun g : G => ((ρ g).1 * M * ((σ g).1)ᴴ) i k) := by
  have hEq : (fun g : G => ((ρ g).1 * M * ((σ g).1)ᴴ) i k) =
      fun g => ∑ b : Fin d₂, (∑ a : Fin d₁, (ρ g).1 i a * M a b) *
        starRingEnd ℂ ((σ g).1 k b) := by
    ext g
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply]
  rw [hEq]
  refine continuous_finsetSum Finset.univ fun b _ => ?_
  refine (continuous_finsetSum Finset.univ fun a _ => ?_).mul
    (Complex.continuous_conj.comp (continuous_unitary_entry hσ k b))
  exact (continuous_unitary_entry hρ i a).mul continuous_const

private lemma haarIntertwiner_equivariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {d₁ d₂ : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d₁) ℂ) (hρ : Continuous ρ)
    (σ : G →* Matrix.unitaryGroup (Fin d₂) ℂ) (hσ : Continuous σ)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (h : G) :
    (ρ h).1 * haarIntertwiner μ ρ σ M = haarIntertwiner μ ρ σ M * (σ h).1 := by
  ext i k
  have hInt : ∀ a : Fin d₁, ∀ b : Fin d₂,
      Integrable (fun g : G => ((ρ g).1 * M * ((σ g).1)ᴴ) a b) μ :=
    fun a b => integrable_of_continuous_compact μ (continuous_intertwiner_integrand hρ hσ M a b)
  have hLHS : ((ρ h).1 * haarIntertwiner μ ρ σ M) i k =
      ∫ g : G, ((ρ (h * g)).1 * M * ((σ g).1)ᴴ) i k ∂μ := by
    rw [Matrix.mul_apply]
    simp_rw [haarIntertwiner, Matrix.of_apply, ← integral_const_mul]
    rw [← integral_finsetSum Finset.univ fun a _ => (hInt a k).const_mul ((ρ h).1 i a)]
    congr 1; ext g
    have hProd : ((ρ (h * g)).1 * M * ((σ g).1)ᴴ) =
        (ρ h).1 * ((ρ g).1 * M * ((σ g).1)ᴴ) := by
      have hMul : (ρ (h * g)).1 = (ρ h).1 * (ρ g).1 := by rw [map_mul]; rfl
      rw [hMul]
      simp only [Matrix.mul_assoc]
    rw [hProd, Matrix.mul_apply]
  have hRHS : (haarIntertwiner μ ρ σ M * (σ h).1) i k =
      ∫ g : G, (((ρ g).1 * M * ((σ g).1)ᴴ) * (σ h).1) i k ∂μ := by
    rw [Matrix.mul_apply]
    simp_rw [haarIntertwiner, Matrix.of_apply, ← integral_mul_const]
    rw [← integral_finsetSum Finset.univ fun b _ => (hInt i b).mul_const ((σ h).1 b k)]
    congr 1
  rw [hLHS, hRHS]
  have hShift := integral_mul_left_eq_self (μ := μ)
    (fun g : G => ((ρ (h * g)).1 * M * ((σ g).1)ᴴ) i k) h⁻¹
  rw [← hShift]
  congr 1; ext g
  have hRho : (ρ (h * (h⁻¹ * g))).1 = (ρ g).1 := by
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hSig : ((σ (h⁻¹ * g)).1)ᴴ = ((σ g).1)ᴴ * (σ h).1 := by
    have hMul : (σ (h⁻¹ * g)).1 = (σ h)⁻¹.1 * (σ g).1 := by rw [map_mul, map_inv]; rfl
    rw [hMul, Matrix.conjTranspose_mul, unitary_inv_val, Matrix.conjTranspose_conjTranspose]
  rw [hRho, hSig]
  simp only [Matrix.mul_assoc]

private lemma schur_lemma_intertwiner_eq_zero
    {G : Type*} [Group G] {d₁ d₂ : ℕ}
    {ρ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    {σ : G →* Matrix.unitaryGroup (Fin d₂) ℂ}
    (hρ : IsIrreducibleRep ρ) (hσ : IsIrreducibleRep σ)
    (hNeq : ¬ IsEquivRep ρ σ)
    (T : Matrix (Fin d₁) (Fin d₂) ℂ)
    (hInt : ∀ g : G, (ρ g).1 * T = T * (σ g).1) :
    T = 0 := by
  by_contra hTne
  let L : (Fin d₂ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ) := Matrix.toLin' T
  have hLcomm : ∀ g : G, ∀ v : Fin d₂ → ℂ, (ρ g).1 *ᵥ (L v) = L ((σ g).1 *ᵥ v) := by
    intro g v
    change (ρ g).1 *ᵥ (T *ᵥ v) = T *ᵥ ((σ g).1 *ᵥ v)
    rw [Matrix.mulVec_mulVec, hInt g, ← Matrix.mulVec_mulVec]
  have hKerInv : IsInvariantSubmodule σ (LinearMap.ker L) := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← hLcomm g v, hv, Matrix.mulVec_zero]
  have hRangeInv : IsInvariantSubmodule ρ (LinearMap.range L) := by
    intro g w hw
    rcases LinearMap.mem_range.mp hw with ⟨v, rfl⟩
    exact LinearMap.mem_range.mpr ⟨(σ g).1 *ᵥ v, (hLcomm g v).symm⟩
  have hLne : L ≠ 0 := fun h0 => hTne (Matrix.toLin'.injective (by simpa [L] using h0))
  have hKerBot : LinearMap.ker L = ⊥ := by
    rcases hσ.2 (LinearMap.ker L) hKerInv with hBot | hTop
    · exact hBot
    · exfalso
      apply hLne
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ LinearMap.ker L := by rw [hTop]; trivial
      exact LinearMap.mem_ker.mp hv
  have hRangeTop : LinearMap.range L = ⊤ := by
    rcases hρ.2 (LinearMap.range L) hRangeInv with hBot | hTop
    · exfalso
      apply hLne
      refine LinearMap.ext fun v => ?_
      have hv : L v ∈ LinearMap.range L := LinearMap.mem_range_self L v
      rw [hBot, Submodule.mem_bot] at hv
      exact hv
    · exact hTop
  have hBij : Function.Bijective L :=
    ⟨LinearMap.ker_eq_bot.mp hKerBot, LinearMap.range_eq_top.mp hRangeTop⟩
  exact hNeq ⟨LinearEquiv.ofBijective L hBij, hLcomm⟩

private lemma schur_lemma_self_intertwiner_scalar
    {G : Type*} [Group G] {d : ℕ}
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ}
    (hρ : IsIrreducibleRep ρ)
    (T : Matrix (Fin d) (Fin d) ℂ)
    (hInt : ∀ g : G, (ρ g).1 * T = T * (ρ g).1) :
    ∃ c : ℂ, T = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hρ.1⟩⟩
  have : Nontrivial (Fin d → ℂ) := inferInstance
  let L : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' T
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue L
  refine ⟨c, ?_⟩
  let S : Matrix (Fin d) (Fin d) ℂ := T - c • (1 : Matrix (Fin d) (Fin d) ℂ)
  let LS : Module.End ℂ (Fin d → ℂ) := L - c • LinearMap.id
  have hLSeq : LS = Matrix.toLin' S := by
    refine LinearMap.ext fun v => ?_
    ext i
    simp [LS, L, S]
  have hScomm : ∀ g : G, (ρ g).1 * S = S * (ρ g).1 := by
    intro g
    simp only [S, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hInt g]
  have hLScomm : ∀ g : G, ∀ v : Fin d → ℂ, (ρ g).1 *ᵥ (LS v) = LS ((ρ g).1 *ᵥ v) := by
    intro g v
    rw [hLSeq]
    change (ρ g).1 *ᵥ (S *ᵥ v) = S *ᵥ ((ρ g).1 *ᵥ v)
    rw [Matrix.mulVec_mulVec, hScomm g, ← Matrix.mulVec_mulVec]
  have hKerInv : IsInvariantSubmodule ρ (LinearMap.ker LS) := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← hLScomm g v, hv, Matrix.mulVec_zero]
  have hKerNeBot : LinearMap.ker LS ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    intro hBot
    have hvMem : v ∈ LinearMap.ker LS := by
      rw [LinearMap.mem_ker]
      simp [LS, hv.apply_eq_smul]
    rw [hBot, Submodule.mem_bot] at hvMem
    exact hv.2 hvMem
  have hKerTop : LinearMap.ker LS = ⊤ := by
    rcases hρ.2 (LinearMap.ker LS) hKerInv with hBot | hTop
    · exact (hKerNeBot hBot).elim
    · exact hTop
  have hLS0 : LS = 0 := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ LinearMap.ker LS := by rw [hKerTop]; trivial
    exact LinearMap.mem_ker.mp hv
  have hS0 : S = 0 := Matrix.toLin'.injective (by rw [← hLSeq, hLS0, map_zero])
  exact sub_eq_zero.mp hS0

private lemma haarIntertwiner_single_apply
    {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) {d₁ d₂ : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d₁) ℂ)
    (σ : G →* Matrix.unitaryGroup (Fin d₂) ℂ)
    (i j : Fin d₁) (k l : Fin d₂) :
    haarIntertwiner μ ρ σ (Matrix.single j l (1 : ℂ)) i k =
      ∫ g : G, starRingEnd ℂ ((σ g).1 k l) * (ρ g).1 i j ∂μ := by
  simp only [haarIntertwiner, Matrix.of_apply]
  congr 1; ext g
  rw [Matrix.mul_apply]
  have hTerm : ∀ b : Fin d₂,
      ((ρ g).1 * Matrix.single j l (1 : ℂ)) i b * ((σ g).1)ᴴ b k =
        if b = l then (ρ g).1 i j * starRingEnd ℂ ((σ g).1 k l) else 0 := by
    intro b
    rw [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply]
    by_cases hbl : b = l
    · subst hbl
      have hInner : (∑ a : Fin d₁, (ρ g).1 i a * Matrix.single j b (1 : ℂ) a b) = (ρ g).1 i j := by
        rw [Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro a _ haj
          simp [Matrix.single, Ne.symm haj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      simp [hInner]
    · have hInner : (∑ a : Fin d₁, (ρ g).1 i a * Matrix.single j l (1 : ℂ) a b) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [Matrix.single, Ne.symm hbl]
      simp [hbl, hInner]
  simp_rw [hTerm]
  simp [mul_comm]

/-- **Theorem 4 (Compact-Group Haar Intertwiners, Schur's Lemma, and Peter-Weyl Orthogonality).**
    For any compact topological group `G` with normalized probability Haar measure `μ` and any
    continuous finite-dimensional unitary matrix representations
    `ρ : G →* Matrix.unitaryGroup (Fin d₁) ℂ` and `σ : G →* Matrix.unitaryGroup (Fin d₂) ℂ`:
    1. **Haar-Averaged Intertwiner Equivariance**: for every matrix `M : Matrix (Fin d₁) (Fin d₂) ℂ`,
       `∀ h : G, (ρ h).1 * haarIntertwiner μ ρ σ M = haarIntertwiner μ ρ σ M * (σ h).1`.
    2. **Schur's Lemma over `ℂ`**:
       - If `ρ, σ` are irreducible and non-isomorphic (`¬ IsEquivRep ρ σ`), every intertwiner
         `T` (`∀ g, (ρ g).1 * T = T * (σ g).1`) vanishes (`T = 0`).
       - If `ρ` is irreducible, every self-intertwiner `T` (`∀ g, (ρ g).1 * T = T * (ρ g).1`) is a
         scalar multiple `∃ c : ℂ, T = c • 1`.
    3. **Peter-Weyl Matrix-Coefficient Orthogonality**:
       - Non-isomorphic irreps `ρ, σ`:
         `∀ i j k l, ∫ g : G, starRingEnd ℂ ((σ g).1 k l) * (ρ g).1 i j ∂μ = 0`.
       - Same irrep `ρ`:
         `∀ i j k l, ∫ g : G, starRingEnd ℂ ((ρ g).1 k l) * (ρ g).1 i j ∂μ = if i = k ∧ j = l then (1 : ℂ) / (d₁ : ℂ) else 0`.
    4. **Character Orthonormality**:
       - Non-isomorphic irreps `ρ, σ`: `∫ g : G, starRingEnd ℂ (repChar σ g) * repChar ρ g ∂μ = 0`.
       - Same irrep `ρ`: `∫ g : G, starRingEnd ℂ (repChar ρ g) * repChar ρ g ∂μ = 1`. -/
theorem thm_compact_group_schur_lemma_and_peter_weyl_orthogonality
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {d₁ d₂ : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d₁) ℂ) (hρC : Continuous ρ)
    (σ : G →* Matrix.unitaryGroup (Fin d₂) ℂ) (hσC : Continuous σ) :
    (∀ M : Matrix (Fin d₁) (Fin d₂) ℂ, ∀ h : G,
      (ρ h).1 * haarIntertwiner μ ρ σ M = haarIntertwiner μ ρ σ M * (σ h).1) ∧
    (IsIrreducibleRep ρ → IsIrreducibleRep σ → ¬ IsEquivRep ρ σ →
      (∀ T : Matrix (Fin d₁) (Fin d₂) ℂ, (∀ g : G, (ρ g).1 * T = T * (σ g).1) → T = 0) ∧
      (∀ i j : Fin d₁, ∀ k l : Fin d₂,
        ∫ g : G, starRingEnd ℂ ((σ g).1 k l) * (ρ g).1 i j ∂μ = 0) ∧
      (∫ g : G, starRingEnd ℂ (repChar σ g) * repChar ρ g ∂μ = 0)) ∧
    (IsIrreducibleRep ρ →
      (∀ T : Matrix (Fin d₁) (Fin d₁) ℂ, (∀ g : G, (ρ g).1 * T = T * (ρ g).1) →
        ∃ c : ℂ, T = c • (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) ∧
      (∀ i j k l : Fin d₁,
        ∫ g : G, starRingEnd ℂ ((ρ g).1 k l) * (ρ g).1 i j ∂μ =
          if i = k ∧ j = l then (1 : ℂ) / (d₁ : ℂ) else 0) ∧
      (∫ g : G, starRingEnd ℂ (repChar ρ g) * repChar ρ g ∂μ = 1)) := by
  refine ⟨fun M h => haarIntertwiner_equivariant μ ρ hρC σ hσC M h, ?_, ?_⟩
  · intro hρI hσI hNeq
    have hSchur := fun T hT => schur_lemma_intertwiner_eq_zero hρI hσI hNeq T hT
    have hPW : ∀ i j : Fin d₁, ∀ k l : Fin d₂,
        ∫ g : G, starRingEnd ℂ ((σ g).1 k l) * (ρ g).1 i j ∂μ = 0 := by
      intro i j k l
      have hP0 : haarIntertwiner μ ρ σ (Matrix.single j l (1 : ℂ)) = 0 :=
        hSchur _ (haarIntertwiner_equivariant μ ρ hρC σ hσC (Matrix.single j l (1 : ℂ)))
      rw [← haarIntertwiner_single_apply μ ρ σ i j k l, hP0]
      rfl
    have hChar : ∫ g : G, starRingEnd ℂ (repChar σ g) * repChar ρ g ∂μ = 0 := by
      have hIntPair : ∀ k : Fin d₂, ∀ i : Fin d₁,
          Integrable (fun g : G => starRingEnd ℂ ((σ g).1 k k) * (ρ g).1 i i) μ :=
        fun k i => integrable_of_continuous_compact μ (continuous_conj_entry_mul_entry hρC hσC i i k k)
      have hExpand : (fun g : G => starRingEnd ℂ (repChar σ g) * repChar ρ g) =
          fun g => ∑ k : Fin d₂, ∑ i : Fin d₁, starRingEnd ℂ ((σ g).1 k k) * (ρ g).1 i i := by
        ext g
        simp only [repChar, Matrix.trace, Matrix.diag_apply, _root_.map_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
      rw [hExpand, integral_finsetSum Finset.univ fun k _ =>
        integrable_finsetSum Finset.univ fun i _ => hIntPair k i]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_finsetSum Finset.univ fun i _ => hIntPair k i]
      exact Finset.sum_eq_zero fun i _ => hPW i i k k
    exact ⟨hSchur, hPW, hChar⟩
  · intro hρI
    have hSchurSelf := fun T hT => schur_lemma_self_intertwiner_scalar hρI T hT
    have hdNe : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρI.1)
    have hPWSelf : ∀ i j k l : Fin d₁,
        ∫ g : G, starRingEnd ℂ ((ρ g).1 k l) * (ρ g).1 i j ∂μ =
          if i = k ∧ j = l then (1 : ℂ) / (d₁ : ℂ) else 0 := by
      intro i j k l
      let E : Matrix (Fin d₁) (Fin d₁) ℂ := Matrix.single j l (1 : ℂ)
      obtain ⟨c, hc⟩ := hSchurSelf (haarIntertwiner μ ρ ρ E)
        (haarIntertwiner_equivariant μ ρ hρC ρ hρC E)
      have hTrRight : (haarIntertwiner μ ρ ρ E).trace = c * (d₁ : ℂ) := by
        rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have hTrLeft : (haarIntertwiner μ ρ ρ E).trace = if j = l then (1 : ℂ) else 0 := by
        have hIntDiag : ∀ a : Fin d₁,
            Integrable (fun g : G => ((ρ g).1 * E * ((ρ g).1)ᴴ) a a) μ :=
          fun a => integrable_of_continuous_compact μ
            (continuous_intertwiner_integrand hρC hρC E a a)
        calc
          (haarIntertwiner μ ρ ρ E).trace
            = ∑ a : Fin d₁, ∫ g : G, ((ρ g).1 * E * ((ρ g).1)ᴴ) a a ∂μ := by
              simp [Matrix.trace, haarIntertwiner]
          _ = ∫ g : G, ∑ a : Fin d₁, ((ρ g).1 * E * ((ρ g).1)ᴴ) a a ∂μ :=
              (integral_finsetSum Finset.univ fun a _ => hIntDiag a).symm
          _ = ∫ g : G, ((ρ g).1 * E * ((ρ g).1)ᴴ).trace ∂μ := rfl
          _ = ∫ _g : G, E.trace ∂μ := by
              congr 1; ext g
              have hInv : ((ρ g).1)ᴴ * (ρ g).1 = (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
                simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (ρ g).2)
              rw [Matrix.trace_mul_comm ((ρ g).1 * E) ((ρ g).1)ᴴ, ← Matrix.mul_assoc, hInv,
                Matrix.one_mul]
          _ = E.trace := by
              simp [integral_const, Measure.real, measure_univ]
          _ = if j = l then (1 : ℂ) else 0 := by
              simp only [E, Matrix.trace, Matrix.diag_apply, Matrix.single]
              by_cases hjl : j = l
              · subst hjl
                simp [Finset.sum_ite_eq]
              · simp [hjl, Ne.symm hjl]
      have hcEq : c = (if j = l then (1 : ℂ) else 0) / (d₁ : ℂ) := by
        rw [eq_div_iff hdNe]
        exact hTrRight.symm.trans hTrLeft
      rw [← haarIntertwiner_single_apply μ ρ ρ i j k l]
      change (haarIntertwiner μ ρ ρ E) i k = _
      rw [hc, hcEq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
    have hCharSelf : ∫ g : G, starRingEnd ℂ (repChar ρ g) * repChar ρ g ∂μ = 1 := by
      have hIntPair : ∀ k i : Fin d₁,
          Integrable (fun g : G => starRingEnd ℂ ((ρ g).1 k k) * (ρ g).1 i i) μ :=
        fun k i => integrable_of_continuous_compact μ (continuous_conj_entry_mul_entry hρC hρC i i k k)
      have hExpand : (fun g : G => starRingEnd ℂ (repChar ρ g) * repChar ρ g) =
          fun g => ∑ k : Fin d₁, ∑ i : Fin d₁, starRingEnd ℂ ((ρ g).1 k k) * (ρ g).1 i i := by
        ext g
        simp only [repChar, Matrix.trace, Matrix.diag_apply, _root_.map_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
      rw [hExpand, integral_finsetSum Finset.univ fun k _ =>
        integrable_finsetSum Finset.univ fun i _ => hIntPair k i]
      have hInner : ∀ k : Fin d₁,
          (∫ g : G, ∑ i : Fin d₁, starRingEnd ℂ ((ρ g).1 k k) * (ρ g).1 i i ∂μ) =
            (1 : ℂ) / (d₁ : ℂ) := by
        intro k
        rw [integral_finsetSum Finset.univ fun i _ => hIntPair k i]
        simp_rw [hPWSelf _ _ k k]
        simp
      simp_rw [hInner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hdNe]
    exact ⟨hSchurSelf, hPWSelf, hCharSelf⟩

end UnitaryMatrixWilsonHaarDobrushinAndPeterWeyl
end Work
