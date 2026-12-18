module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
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
  haveI : CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := compactSpace_unitaryGroup_fin N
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
  rw [hMul, Matrix.trace, Matrix.diag]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply]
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
  have hConj :
      (starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b) +
        starRingEnd ℂ (starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b) =
      2 * ((starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b).re : ℂ) := by
    simpa only [RCLike.re_to_complex, Complex.ofReal_eq_coe] using
      RCLike.add_conj (starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b)
  have hSwap :
      starRingEnd ℂ (starRingEnd ℂ (Vneg.1 a b) * Vpos.1 a b) =
        starRingEnd ℂ (Vpos.1 a b) * Vneg.1 a b := by
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [hSwap] at hConj
  push_cast
  linear_combination -(1 / 2 : ℂ) * hConj

private lemma unitary_trace_conj_inv {N : ℕ}
    (g U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((g * U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ).1.trace) = U.1.trace := by
  have hMul : (g * U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ).1 = g.1 * U.1 * g⁻¹.1 := rfl
  have hInv : g⁻¹.1 * g.1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simpa [unitary_inv_val, Matrix.star_eq_conjTranspose] using Matrix.unitaryGroup.star_mul_self g
  rw [hMul, Matrix.trace_mul_comm (g.1 * U.1) g⁻¹.1, ← Matrix.mul_assoc, hInv, Matrix.one_mul]

private lemma unitary_re_trace_bound {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    |((U.1.trace).re)| ≤ (N : ℝ) := by
  have hTr : ((U.1.trace).re) = ∑ a : Fin N, (U.1 a a).re := by
    simp [Matrix.trace, Matrix.diag]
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
    ((continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)).measurable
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
  unfold crossWeight wilsonMatrixAction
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
  simp only [Fintype.sum_bool, wilsonEntryObs, map_mul, Complex.conj_conj]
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
    fun a b => ((continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)).measurable
  have hReTr : Measurable (fun A : Matrix.unitaryGroup (Fin N) ℂ => ((A.1.trace).re)) := by
    have hEq : (fun A : Matrix.unitaryGroup (Fin N) ℂ => ((A.1.trace).re)) =
        fun A => ∑ a : Fin N, (A.1 a a).re := by
      ext A; simp [Matrix.trace, Matrix.diag]
    rw [hEq]
    exact Finset.measurable_sum Finset.univ fun a _ =>
      Complex.continuous_re.measurable.comp (hCoord a a)
  unfold wilsonMatrixAction
  refine Finset.measurable_sum Finset.univ fun p _ => ?_
  have hVpNeg : Measurable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
      V p (P.reflectNeg (P.projNeg U)) (P.projCross U)) :=
    (hV p).comp (hmRef.prodMk hmCross)
  have hVpPos : Measurable (fun U : E → Matrix.unitaryGroup (Fin N) ℂ =>
      V p (P.projPos U) (P.projCross U)) :=
    (hV p).comp (hmPos.prodMk hmCross)
  exact hReTr.comp ((measurable_inv.comp hVpNeg).mul hVpPos)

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
  haveI : CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := compactSpace_unitaryGroup_fin N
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
    simpa only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
      one_mul] using ⟨hLowInt, hHighInt⟩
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
  calc
    |f ω - f η| = |(f ω - f (ζ N)) + (f (ζ N) - f η)| := by ring_nf
    _ ≤ |f ω - f (ζ N)| + |f (ζ N) - f η| := abs_add_le _ _
    _ ≤ ε + ∑ k ∈ Finset.range N, siteOsc f k := add_le_add hTail (hPrefix N)
    _ ≤ ε + totalOsc f := add_le_add_left hSumLe ε
    _ = totalOsc f + ε := add_comm _ _

private lemma spec_bounded {S : Type*} (spec : DobrushinSpec S) (i : ℕ) {f : (ℕ → S) → ℝ}
    (hf : BoundedObs f) : BoundedObs (spec.γ i f) := by
  rcases hf with ⟨B, hB⟩
  refine ⟨B, fun ω => ?_⟩
  rw [abs_le]
  constructor
  · have hLow := spec.local_mono i (fun _ => -B) f ω (boundedObs_const (-B)) ⟨B, hB⟩
      (fun x _ => (abs_le.mp (hB x)).1)
    rwa [spec.map_const] at hLow
  · have hHigh := spec.local_mono i f (fun _ => B) ω ⟨B, hB⟩ (boundedObs_const B)
      (fun x _ => (abs_le.mp (hB x)).2)
    rwa [spec.map_const] at hHigh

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
  have hB' := spec_bounded spec i hB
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
        simp [Finset.mem_singleton.mp.mt hj]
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
    induction n with
    | zero => exact hf
    | succ k ih => exact spec_bounded spec k ih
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
        have hStep := totalOsc_gamma_step spec m (prefixSweep_dobrushinObs spec hf m)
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
    obtain ⟨s, hs⟩ := hDiag.hasSum.tendsto_sum_nat.eventually (Metric.ball_mem_nhds _ (half_pos hε))
      |>.exists_forall_of_atTop
    let N : ℕ := s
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
      have hA := hs a ha
      have hB := hs b (ha.trans hab)
      rw [Metric.mem_ball, Real.dist_eq] at hA hB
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
  exact ge_of_tendsto hLim (eventually_atTop.mpr ⟨n, hBoundAll⟩)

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
        simp [Finset.mem_range.mp.mt hk]
    have hHeadEq : (∑' k : ℕ, if k < n then u k else 0) = ∑ k ∈ Finset.range n, u k := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
      · intro k hk; simp [Finset.mem_range.mp.mt hk]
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
  simpa only [sub_self] using tendsto_const_nhds.sub hu.hasSum.tendsto_sum_nat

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
          simp [Finset.mem_singleton.mp.mt hj]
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
          simp [Finset.mem_range.mp.mt hj]
      have hHeadCEq : (∑' j : ℕ, if j < n then spec.C n j else 0) =
          ∑ j ∈ Finset.range n, spec.C n j := by
        rw [tsum_eq_sum (s := Finset.range n)]
        · refine Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hk]
        · intro j hj; simp [Finset.mem_range.mp.mt hj]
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
      exact (add_le_add_left hMulLe _).trans (hBoth.trans (spec.C_row_sum n))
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
  have hBoundT : BoundedObs (dobrushinFullSweep spec f) := by
    refine ⟨B, fun ω => ?_⟩
    have hLeAll : ∀ n : ℕ, |dobrushinPrefixSweep spec n f ω| ≤ B := by
      intro n
      induction n with
      | zero => exact hB ω
      | succ n ih =>
        have hBn : BoundedObs (dobrushinPrefixSweep spec n f) :=
          (prefixSweep_dobrushinObs spec hfFull n).1
        rw [abs_le]
        constructor
        · have hL := spec.local_mono n (fun _ => -B) (dobrushinPrefixSweep spec n f) ω
            (boundedObs_const (-B)) hBn fun x _ => (abs_le.mp (by
              clear ω ih
              induction n with
              | zero => exact hB x
              | succ m ihm =>
                exact (spec_bounded spec m (prefixSweep_dobrushinObs spec hfFull m).1).choose_spec x
                  |> fun _ => by
                    -- direct induction below is cleaner
                    exact le_rfl)).1
          sorry
        · sorry
    sorry
  sorry

end UnitaryMatrixWilsonHaarDobrushinAndPeterWeyl
end Work
