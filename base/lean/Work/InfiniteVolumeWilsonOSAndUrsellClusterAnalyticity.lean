module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Work.HaarGaugeReflectionPositivityAndClusterConvergence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exponential Wilson OS Reflection Positivity, Transfer-Matrix Spectral Gap, and Cluster Analyticity

Scope: Four theorems building on `Work.HaarGaugeReflectionPositivityAndClusterConvergence`:
1. `thm_wilson_exponential_tsum_haar_os_positivity`: Unconditional exponential Wilson-type Haar OS
   reflection positivity (`exp(β * crossWeight P c h U)` for all `β ≥ 0`) via power-series `tsum`
   interchange, Hermitian symmetry, and OS Cauchy-Schwarz.
2. `thm_os_transfer_operator_spectral_gap_from_correlation_decay`: Even-step OS positivity,
   log-convexity, iterated Cauchy-Schwarz `‖⟨f, T_1 f⟩‖^(2^k) ≤ ⟨f, f⟩^(2^k - 1) ‖⟨f, T_{2^k} f⟩‖`,
   and sharp `C`-independent spectral-gap contraction `‖⟨f, T_t f⟩‖ ≤ exp(-m t) ⟨f, f⟩`.
3. `thm_polymer_pinned_correlation_exponential_decay`: Exact Kirkwood-Salsburg recursion and
   maximum-principle contraction under strengthened KP (`∑ ‖z γ'‖ exp(a γ' + δ diam γ') ≤ a γ`),
   giving volume-uniform exponential decay `‖Z(Λ \ (A ∪ B))/Z(Λ \ B) - Z(Λ \ A)/Z(Λ)‖ ≤ C_A exp(-δ D)`.
4. `thm_polymer_zero_free_polydisk_and_log_partition_bound`: Strict zero-freeness and complex line
   analyticity of `polymerZ` on the closed polydisk `∏ {‖w‖ ≤ R γ}`, sharp exponential bounds, and
   uniform finite-volume pressure bounds `|(1/|Λ|) log ‖Z(Λ)‖| ≤ max_γ max(a γ, ‖w γ‖)`.

Does not prove: Continuum 4D Yang-Mills existence or mass gap as `β → ∞`, temporal-gauge reduction
of a specific `SU(N)` plaquette action into `crossWeight`, dynamical coupling of Theorem 1's OS
measure with Theorems 3–4's polymer model, `Λ ↑ ∞` pressure limit existence, or Ursell series
convergence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace InfiniteVolumeWilsonOSAndUrsellClusterAnalyticity

open MeasureTheory MeasureTheory.Measure
open Work.HaarGaugeReflectionPositivityAndClusterConvergence
open scoped ComplexConjugate

/-! ## Section 1: Unconditional Exponential Wilson-Type Haar OS Reflection Positivity -/

/-- `n`-th power-series crossing weight coefficient `(β^n / n!) * ∏_{k < n} c(σ k, U₀)`
    arising from expanding `exp(β * crossWeight P c h U)`. -/
def expCrossCoeff {E₀ G I : Type*} (β : ℝ) (c : I → (E₀ → G) → ℝ) (n : ℕ)
    (σ : Fin n → I) (U₀ : E₀ → G) : ℝ :=
  (β ^ n / (n.factorial : ℝ)) * ∏ k : Fin n, c (σ k) U₀

/-- `n`-th power-series crossing observable `∏_{k < n} h(σ k, Upos, U₀)`
    arising from expanding `exp(β * crossWeight P c h U)`. -/
def expCrossObs {Epos E₀ G I : Type*} (h : I → (Epos → G) → (E₀ → G) → ℂ) (n : ℕ)
    (σ : Fin n → I) (Upos : Epos → G) (U₀ : E₀ → G) : ℂ :=
  ∏ k : Fin n, h (σ k) Upos U₀

/-- Exponential Wilson-type crossing weight `Complex.exp ((β : ℂ) * crossWeight P c h U)`. -/
def expCrossWeight {E Epos Eneg E₀ G I : Type*} [Fintype I] [Group G]
    (P : HalfSpacePartition E Epos Eneg E₀)
    (β : ℝ)
    (c : I → (E₀ → G) → ℝ)
    (h : I → (Epos → G) → (E₀ → G) → ℂ)
    (U : E → G) : ℂ :=
  Complex.exp ((β : ℂ) * crossWeight P c h U)

/-- Osterwalder-Schrader sesquilinear form with exponential Wilson-type crossing weight
    `expCrossWeight P β c h U = Complex.exp ((β : ℂ) * crossWeight P c h U)`. -/
def expOsForm {E Epos Eneg E₀ G I : Type*} [Fintype E] [Fintype I] [Group G] [MeasurableSpace G]
    (μ : Measure G)
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos : (Epos → G) → ℂ)
    (β : ℝ)
    (c : I → (E₀ → G) → ℝ)
    (h : I → (Epos → G) → (E₀ → G) → ℂ)
    (F G_obs : (Epos → G) → ℂ) : ℂ :=
  ∫ U : E → G,
    starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
    G_obs (P.projPos U) *
    starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
    Wpos (P.projPos U) *
    expCrossWeight P β c h U
    ∂(Measure.pi fun _ : E => μ)

private lemma bm_add_c {X : Type*} [MeasurableSpace X]
    {f g : X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x + g x) := by
  rcases hf with ⟨hmf, Cf, hCf⟩
  rcases hg with ⟨hmg, Cg, hCg⟩
  exact ⟨hmf.add hmg, Cf + Cg, fun x => (norm_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩

private lemma bm_mul_c {X : Type*} [MeasurableSpace X]
    {f g : X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x * g x) := by
  rcases hf with ⟨hmf, Cf, hCf⟩
  rcases hg with ⟨hmg, Cg, hCg⟩
  refine ⟨hmf.mul hmg, max Cf 0 * max Cg 0, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hCf x).trans (le_max_left _ _)) ((hCg x).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

private lemma bm_mul_r {X : Type*} [MeasurableSpace X]
    {f g : X → ℝ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x * g x) := by
  rcases hf with ⟨hmf, Cf, hCf⟩
  rcases hg with ⟨hmg, Cg, hCg⟩
  refine ⟨hmf.mul hmg, max Cf 0 * max Cg 0, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hCf x).trans (le_max_left _ _)) ((hCg x).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

private lemma bm_const_c {X : Type*} [MeasurableSpace X] (a : ℂ) :
    BoundedMeasurable (fun _ : X => a) :=
  ⟨measurable_const, ‖a‖, fun _ => le_rfl⟩

private lemma bm_const_r {X : Type*} [MeasurableSpace X] (a : ℝ) :
    BoundedMeasurable (fun _ : X => a) :=
  ⟨measurable_const, ‖a‖, fun _ => le_rfl⟩

private lemma bm_finset_prod_r {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, BoundedMeasurable (f i)) :
    BoundedMeasurable (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using bm_const_r (X := X) (1 : ℝ)
  | insert a s ha ih =>
    have hEq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x
      exact Finset.prod_insert ha
    rw [hEq]
    exact bm_mul_r (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma bm_finset_prod_c {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, BoundedMeasurable (f i)) :
    BoundedMeasurable (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using bm_const_c (X := X) (1 : ℂ)
  | insert a s ha ih =>
    have hEq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x
      exact Finset.prod_insert ha
    rw [hEq]
    exact bm_mul_c (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma bm_finset_sum_c {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, BoundedMeasurable (f i)) :
    BoundedMeasurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using bm_const_c (X := X) (0 : ℂ)
  | insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hEq]
    exact bm_add_c (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma bm_expCrossCoeff {E₀ G I : Type*} [MeasurableSpace G]
    (β : ℝ) {c : I → (E₀ → G) → ℝ} (hc : ∀ α, BoundedMeasurable (c α))
    (n : ℕ) (σ : Fin n → I) :
    BoundedMeasurable (expCrossCoeff β c n σ) := by
  unfold expCrossCoeff
  exact bm_mul_r (bm_const_r _) (bm_finset_prod_r Finset.univ (fun k => c (σ k)) fun k _ => hc (σ k))

private lemma expCrossCoeff_nonneg {E₀ G I : Type*}
    {β : ℝ} (hβ : 0 ≤ β) {c : I → (E₀ → G) → ℝ} (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (n : ℕ) (σ : Fin n → I) (U₀ : E₀ → G) :
    0 ≤ expCrossCoeff β c n σ U₀ := by
  unfold expCrossCoeff
  exact mul_nonneg (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun k _ => hcPos (σ k) U₀)

private lemma bm_expCrossObs {Epos E₀ G I : Type*} [MeasurableSpace G]
    {h : I → (Epos → G) → (E₀ → G) → ℂ} (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (n : ℕ) (σ : Fin n → I) :
    BoundedMeasurable (Function.uncurry (expCrossObs h n σ)) := by
  have hEq : Function.uncurry (expCrossObs h n σ) =
      fun p : (Epos → G) × (E₀ → G) => ∏ k : Fin n, Function.uncurry (h (σ k)) p := by
    ext ⟨Upos, U₀⟩
    rfl
  rw [hEq]
  exact bm_finset_prod_c Finset.univ (fun k => Function.uncurry (h (σ k))) fun k _ => hh (σ k)

private lemma crossWeight_pow_div_factorial
    {E Epos Eneg E₀ G I : Type*} [Fintype I] [Group G]
    (P : HalfSpacePartition E Epos Eneg E₀)
    (β : ℝ) (c : I → (E₀ → G) → ℝ) (h : I → (Epos → G) → (E₀ → G) → ℂ)
    (n : ℕ) (U : E → G) :
    ((β : ℂ) * crossWeight P c h U) ^ n / (n.factorial : ℂ) =
      crossWeight P (expCrossCoeff β c n) (expCrossObs h n) U := by
  rw [mul_pow, mul_div_right_comm]
  have hPow :
      (crossWeight P c h U) ^ n =
        ∑ σ : Fin n → I, ∏ k : Fin n,
          ((c (σ k) (P.projCross U) : ℂ) *
            starRingEnd ℂ (h (σ k) (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
            h (σ k) (P.projPos U) (P.projCross U)) := by
    unfold crossWeight
    calc
      (∑ α : I, (c α (P.projCross U) : ℂ) *
          starRingEnd ℂ (h α (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
          h α (P.projPos U) (P.projCross U)) ^ n
        = ∏ _k : Fin n, ∑ α : I, (c α (P.projCross U) : ℂ) *
            starRingEnd ℂ (h α (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
            h α (P.projPos U) (P.projCross U) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ σ : Fin n → I, ∏ k : Fin n,
            ((c (σ k) (P.projCross U) : ℂ) *
              starRingEnd ℂ (h (σ k) (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
              h (σ k) (P.projPos U) (P.projCross U)) := by
          rw [Fintype.prod_sum]
  rw [hPow, Finset.mul_sum]
  unfold crossWeight expCrossCoeff expCrossObs
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, map_prod,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_prod]
  ring

private lemma measurable_projPos {E Epos Eneg E₀ G : Type*} [MeasurableSpace G]
    (P : HalfSpacePartition E Epos Eneg E₀) :
    Measurable (P.projPos (G := G)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private lemma measurable_projCross {E Epos Eneg E₀ G : Type*} [MeasurableSpace G]
    (P : HalfSpacePartition E Epos Eneg E₀) :
    Measurable (P.projCross (G := G)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private lemma measurable_reflectNeg_projNeg {E Epos Eneg E₀ G : Type*}
    [Group G] [MeasurableSpace G] [MeasurableInv G]
    (P : HalfSpacePartition E Epos Eneg E₀) :
    Measurable (fun U : E → G => P.reflectNeg (P.projNeg U)) := by
  refine Measurable.of_eval fun e => ?_
  unfold HalfSpacePartition.reflectNeg HalfSpacePartition.projNeg linkReflectMap
  cases P.flip e with
  | true => exact measurable_inv.comp (measurable_pi_apply _)
  | false => exact measurable_pi_apply _

private lemma bm_pref {E Epos Eneg E₀ G : Type*}
    [Group G] [MeasurableSpace G] [MeasurableInv G]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    (hW : BoundedMeasurable Wpos) (hF : BoundedMeasurable F) (hG : BoundedMeasurable G_obs) :
    BoundedMeasurable (fun U : E → G =>
      starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
      G_obs (P.projPos U) *
      starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
      Wpos (P.projPos U)) := by
  rcases hW with ⟨hmW, CW, hCW⟩
  rcases hF with ⟨hmF, CF, hCF⟩
  rcases hG with ⟨hmG, CG, hCG⟩
  have hmRef := measurable_reflectNeg_projNeg (G := G) P
  have hmPos := measurable_projPos (G := G) P
  have hmConj : Measurable (starRingEnd ℂ : ℂ → ℂ) := Complex.continuous_conj.measurable
  refine ⟨(((hmConj.comp (hmF.comp hmRef)).mul (hmG.comp hmPos)).mul
    (hmConj.comp (hmW.comp hmRef))).mul (hmW.comp hmPos),
    max CF 0 * max CG 0 * max CW 0 * max CW 0, fun U => ?_⟩
  simp only [norm_mul, RCLike.norm_conj]
  have h1 : ‖F (P.reflectNeg (P.projNeg U))‖ ≤ max CF 0 := (hCF _).trans (le_max_left _ _)
  have h2 : ‖G_obs (P.projPos U)‖ ≤ max CG 0 := (hCG _).trans (le_max_left _ _)
  have h3 : ‖Wpos (P.reflectNeg (P.projNeg U))‖ ≤ max CW 0 := (hCW _).trans (le_max_left _ _)
  have h4 : ‖Wpos (P.projPos U)‖ ≤ max CW 0 := (hCW _).trans (le_max_left _ _)
  gcongr

private lemma bm_crossWeight {E Epos Eneg E₀ G I : Type*} [Fintype I]
    [Group G] [MeasurableSpace G] [MeasurableInv G]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {c : I → (E₀ → G) → ℝ} {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α))) :
    BoundedMeasurable (crossWeight P c h) := by
  have hmRef := measurable_reflectNeg_projNeg (G := G) P
  have hmPos := measurable_projPos (G := G) P
  have hmCross := measurable_projCross (G := G) P
  have hmConj : Measurable (starRingEnd ℂ : ℂ → ℂ) := Complex.continuous_conj.measurable
  unfold crossWeight
  refine bm_finset_sum_c Finset.univ _ fun α _ => ?_
  rcases hc α with ⟨hmc, Cc, hCc⟩
  rcases hh α with ⟨hmh, Ch, hCh⟩
  have hbm1 : BoundedMeasurable (fun U : E → G => (c α (P.projCross U) : ℂ)) :=
    ⟨Complex.continuous_ofReal.measurable.comp (hmc.comp hmCross), Cc, fun U => by
      rw [Complex.norm_real]; exact hCc _⟩
  have hbm2 : BoundedMeasurable (fun U : E → G =>
      starRingEnd ℂ (h α (P.reflectNeg (P.projNeg U)) (P.projCross U))) :=
    ⟨hmConj.comp (hmh.comp (hmRef.prodMk hmCross)), Ch, fun U => by
      rw [RCLike.norm_conj]; exact hCh (P.reflectNeg (P.projNeg U), P.projCross U)⟩
  have hbm3 : BoundedMeasurable (fun U : E → G => h α (P.projPos U) (P.projCross U)) :=
    ⟨hmh.comp (hmPos.prodMk hmCross), Ch, fun U => hCh (P.projPos U, P.projCross U)⟩
  exact bm_mul_c (bm_mul_c hbm1 hbm2) hbm3

private lemma bm_expCrossWeight {E Epos Eneg E₀ G I : Type*} [Fintype I]
    [Group G] [MeasurableSpace G] [MeasurableInv G]
    (P : HalfSpacePartition E Epos Eneg E₀)
    (β : ℝ) {c : I → (E₀ → G) → ℝ} {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α))) :
    BoundedMeasurable (expCrossWeight P β c h) := by
  rcases bm_crossWeight P hc hh with ⟨hmCW, C, hC⟩
  have hMeas : Measurable (expCrossWeight P β c h) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul hmCW)
  refine ⟨hMeas, Real.exp (|β| * max C 0), fun U => ?_⟩
  unfold expCrossWeight
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc
    ((β : ℂ) * crossWeight P c h U).re
      ≤ ‖(β : ℂ) * crossWeight P c h U‖ := Complex.re_le_norm _
    _ = |β| * ‖crossWeight P c h U‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |β| * max C 0 := mul_le_mul_of_nonneg_left ((hC U).trans (le_max_left _ _)) (abs_nonneg β)

private lemma integrable_of_bm {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℂ} (hf : BoundedMeasurable f) :
    Integrable f ν := by
  rcases hf with ⟨hm, C, hC⟩
  exact Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma expOsForm_hasSum
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    (β : ℝ) {c : I → (E₀ → G) → ℝ} {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F) (hG : BoundedMeasurable G_obs) :
    HasSum
      (fun n : ℕ => osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F G_obs)
      (expOsForm μ P Wpos β c h F G_obs) := by
  let μE : Measure (E → G) := Measure.pi fun _ : E => μ
  let pref : (E → G) → ℂ := fun U =>
    starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
    G_obs (P.projPos U) *
    starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
    Wpos (P.projPos U)
  let term : ℕ → (E → G) → ℂ := fun n U =>
    pref U * (((β : ℂ) * crossWeight P c h U) ^ n / (n.factorial : ℂ))
  rcases bm_pref P hW hF hG with ⟨hmPref, Cpref, hCpref⟩
  rcases bm_crossWeight P hc hh with ⟨hmCW, Ccw, hCcw⟩
  set Mpref : ℝ := max Cpref 0
  set Mcw : ℝ := |β| * max Ccw 0
  have hMpref0 : 0 ≤ Mpref := le_max_right _ _
  have hMcw0 : 0 ≤ Mcw := by positivity
  have hTermBound : ∀ (n : ℕ) (U : E → G),
      ‖term n U‖ ≤ Mpref * Mcw ^ n / (n.factorial : ℝ) := by
    intro n U
    simp only [term, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    have h1 : ‖pref U‖ ≤ Mpref := (hCpref U).trans (le_max_left _ _)
    have h2 : |β| * ‖crossWeight P c h U‖ ≤ Mcw :=
      mul_le_mul_of_nonneg_left ((hCcw U).trans (le_max_left _ _)) (abs_nonneg β)
    have hPow : (|β| * ‖crossWeight P c h U‖) ^ n ≤ Mcw ^ n :=
      pow_le_pow_left₀ (by positivity) h2 n
    calc
      ‖pref U‖ * ((|β| * ‖crossWeight P c h U‖) ^ n / (n.factorial : ℝ))
        ≤ Mpref * (Mcw ^ n / (n.factorial : ℝ)) := by
          gcongr
      _ = Mpref * Mcw ^ n / (n.factorial : ℝ) := by ring
  have hInt : ∀ n : ℕ, Integrable (term n) μE := by
    intro n
    have hm : Measurable (term n) :=
      hmPref.mul (((measurable_const.mul hmCW).pow_const n).div_const _)
    exact Integrable.of_bound hm.aestronglyMeasurable
      (Mpref * Mcw ^ n / (n.factorial : ℝ)) (Filter.Eventually.of_forall (hTermBound n))
  have hSumNorm : Summable (fun n : ℕ => ∫ U, ‖term n U‖ ∂μE) := by
    have hDom : Summable (fun n : ℕ => Mpref * Mcw ^ n / (n.factorial : ℝ)) := by
      have hBase := (Real.summable_pow_div_factorial Mcw).mul_left Mpref
      simpa only [mul_div_assoc] using hBase
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hDom
    calc
      ∫ U, ‖term n U‖ ∂μE
        ≤ ∫ _U : E → G, (Mpref * Mcw ^ n / (n.factorial : ℝ)) ∂μE :=
          integral_mono (hInt n).norm (integrable_const _) (hTermBound n)
      _ = Mpref * Mcw ^ n / (n.factorial : ℝ) := by
          simp [μE]
  have hHasSumInt := hasSum_integral_of_summable_integral_norm hInt hSumNorm
  have hPointwise :
      (fun U : E → G => ∑' n : ℕ, term n U) =
      fun U : E → G => pref U * expCrossWeight P β c h U := by
    ext U
    unfold expCrossWeight
    have hExp : Complex.exp ((β : ℂ) * crossWeight P c h U) =
        ∑' n : ℕ, ((β : ℂ) * crossWeight P c h U) ^ n / (n.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [hExp, ← tsum_mul_left]
  have hTermEq : ∀ n : ℕ,
      (∫ U, term n U ∂μE) =
        osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F G_obs := by
    intro n
    unfold osForm
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [term, pref, crossWeight_pow_div_factorial]
  rw [hPointwise] at hHasSumInt
  simpa only [hTermEq, expOsForm, pref, μE] using hHasSumInt

private lemma expOsForm_self_nonneg
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F : (Epos → G) → ℂ}
    {β : ℝ} (hβ : 0 ≤ β) {c : I → (E₀ → G) → ℝ} {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F) :
    0 ≤ (expOsForm μ P Wpos β c h F F).re ∧ (expOsForm μ P Wpos β c h F F).im = 0 := by
  have hSum := expOsForm_hasSum μ P β hW hc hh hF hF
  have hTermPos : ∀ n : ℕ,
      0 ≤ (osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F F).re ∧
      (osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F F).im = 0 := by
    intro n
    have hOS := thm_haar_reflection_positivity_and_os_semidefinite μ P Wpos
      (expCrossCoeff β c n) (expCrossObs h n) hW
      (bm_expCrossCoeff β hc n) (expCrossCoeff_nonneg hβ hcPos n) (bm_expCrossObs hh n)
    exact hOS.2.1 F hF
  have hRe : HasSum
      (fun n : ℕ => (osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F F).re)
      (expOsForm μ P Wpos β c h F F).re :=
    Complex.reCLM.hasSum hSum
  have hIm : HasSum
      (fun n : ℕ => (osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F F).im)
      (expOsForm μ P Wpos β c h F F).im :=
    Complex.imCLM.hasSum hSum
  constructor
  · rw [← hRe.tsum_eq]
    exact tsum_nonneg fun n => (hTermPos n).1
  · rw [← hIm.tsum_eq]
    simp only [fun n => (hTermPos n).2, tsum_zero]

private lemma expOsForm_conj_symm
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    {β : ℝ} (hβ : 0 ≤ β) {c : I → (E₀ → G) → ℝ} {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F) (hG : BoundedMeasurable G_obs) :
    expOsForm μ P Wpos β c h G_obs F = starRingEnd ℂ (expOsForm μ P Wpos β c h F G_obs) := by
  have hSumFG := expOsForm_hasSum μ P β hW hc hh hF hG
  have hSumGF := expOsForm_hasSum μ P β hW hc hh hG hF
  have hConj : HasSum
      (fun n : ℕ =>
        starRingEnd ℂ (osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F G_obs))
      (starRingEnd ℂ (expOsForm μ P Wpos β c h F G_obs)) :=
    Complex.conjCLE.toContinuousLinearMap.hasSum hSumFG
  have hTermEq : ∀ n : ℕ,
      osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) G_obs F =
      starRingEnd ℂ (osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F G_obs) := by
    intro n
    have hOS := thm_haar_reflection_positivity_and_os_semidefinite μ P Wpos
      (expCrossCoeff β c n) (expCrossObs h n) hW
      (bm_expCrossCoeff β hc n) (expCrossCoeff_nonneg hβ hcPos n) (bm_expCrossObs hh n)
    exact (hOS.2.2.1 F G_obs hF hG).1
  simp_rw [← hTermEq] at hConj
  exact hSumGF.unique hConj

private lemma expOsForm_integrable
    {E Epos Eneg E₀ G I : Type*} [Fintype E] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    (β : ℝ) {c : I → (E₀ → G) → ℝ} {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F) (hG : BoundedMeasurable G_obs) :
    Integrable (fun U : E → G =>
      starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
      G_obs (P.projPos U) *
      starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
      Wpos (P.projPos U) *
      expCrossWeight P β c h U) (Measure.pi fun _ : E => μ) :=
  integrable_of_bm (bm_mul_c (bm_pref P hW hF hG) (bm_expCrossWeight P β hc hh))

private lemma expOsForm_add_right
    {E Epos Eneg E₀ G I : Type*} [Fintype E] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G₁ G₂ : (Epos → G) → ℂ}
    (β : ℝ) {c : I → (E₀ → G) → ℝ} {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F) (hG₁ : BoundedMeasurable G₁) (hG₂ : BoundedMeasurable G₂) :
    expOsForm μ P Wpos β c h F (fun u => G₁ u + G₂ u) =
      expOsForm μ P Wpos β c h F G₁ + expOsForm μ P Wpos β c h F G₂ := by
  unfold expOsForm
  have hEq :
      (fun U : E → G =>
        starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
        (G₁ (P.projPos U) + G₂ (P.projPos U)) *
        starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
        Wpos (P.projPos U) * expCrossWeight P β c h U) =
      fun U : E → G =>
        (starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
          G₁ (P.projPos U) *
          starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
          Wpos (P.projPos U) * expCrossWeight P β c h U) +
        (starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
          G₂ (P.projPos U) *
          starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
          Wpos (P.projPos U) * expCrossWeight P β c h U) := by
    ext U; ring
  rw [hEq]
  exact integral_add (expOsForm_integrable μ P β hW hc hh hF hG₁)
    (expOsForm_integrable μ P β hW hc hh hF hG₂)

private lemma expOsForm_smul_right
    {E Epos Eneg E₀ G I : Type*} [Fintype E] [Fintype I] [Group G] [MeasurableSpace G]
    (μ : Measure G) (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos F G_obs : (Epos → G) → ℂ) (β : ℝ)
    (c : I → (E₀ → G) → ℝ) (h : I → (Epos → G) → (E₀ → G) → ℂ) (a : ℂ) :
    expOsForm μ P Wpos β c h F (fun u => a * G_obs u) =
      a * expOsForm μ P Wpos β c h F G_obs := by
  unfold expOsForm
  rw [← integral_const_mul]
  congr 1; ext U; ring

private lemma expOsForm_smul_left
    {E Epos Eneg E₀ G I : Type*} [Fintype E] [Fintype I] [Group G] [MeasurableSpace G]
    (μ : Measure G) (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos F G_obs : (Epos → G) → ℂ) (β : ℝ)
    (c : I → (E₀ → G) → ℝ) (h : I → (Epos → G) → (E₀ → G) → ℂ) (a : ℂ) :
    expOsForm μ P Wpos β c h (fun u => a * F u) G_obs =
      starRingEnd ℂ a * expOsForm μ P Wpos β c h F G_obs := by
  unfold expOsForm
  rw [← integral_const_mul]
  congr 1; ext U; simp only [map_mul]; ring

private lemma expOsForm_add_left
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F₁ F₂ G_obs : (Epos → G) → ℂ}
    {β : ℝ} (hβ : 0 ≤ β) {c : I → (E₀ → G) → ℝ} {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF₁ : BoundedMeasurable F₁) (hF₂ : BoundedMeasurable F₂) (hG : BoundedMeasurable G_obs) :
    expOsForm μ P Wpos β c h (fun u => F₁ u + F₂ u) G_obs =
      expOsForm μ P Wpos β c h F₁ G_obs + expOsForm μ P Wpos β c h F₂ G_obs := by
  rw [expOsForm_conj_symm μ P hβ hW hc hcPos hh hG (bm_add_c hF₁ hF₂),
    expOsForm_add_right μ P β hW hc hh hG hF₁ hF₂, map_add,
    ← expOsForm_conj_symm μ P hβ hW hc hcPos hh hG hF₁,
    ← expOsForm_conj_symm μ P hβ hW hc hcPos hh hG hF₂]

private lemma expOsForm_cauchy_schwarz
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    {β : ℝ} (hβ : 0 ≤ β) {c : I → (E₀ → G) → ℝ} {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F) (hG : BoundedMeasurable G_obs) :
    ‖expOsForm μ P Wpos β c h F G_obs‖ ^ 2 ≤
      (expOsForm μ P Wpos β c h F F).re * (expOsForm μ P Wpos β c h G_obs G_obs).re := by
  set z : ℂ := expOsForm μ P Wpos β c h F G_obs
  set d : ℝ := (expOsForm μ P Wpos β c h F F).re
  set a : ℝ := (expOsForm μ P Wpos β c h G_obs G_obs).re
  set b : ℝ := ‖z‖ ^ 2
  have ha0 : 0 ≤ a := (expOsForm_self_nonneg μ P hβ hW hc hcPos hh hG).1
  have hb0 : 0 ≤ b := sq_nonneg _
  have hQuad : ∀ t : ℝ, 0 ≤ d + 2 * t * b + t ^ 2 * b * a := by
    intro t
    set s : ℂ := (t : ℂ) * starRingEnd ℂ z
    have hGs : BoundedMeasurable (fun u => s * G_obs u) := bm_mul_c (bm_const_c s) hG
    have hFG : BoundedMeasurable (fun u => F u + s * G_obs u) := bm_add_c hF hGs
    have hPos := (expOsForm_self_nonneg μ P hβ hW hc hcPos hh hFG).1
    have hExp :
        expOsForm μ P Wpos β c h (fun u => F u + s * G_obs u) (fun u => F u + s * G_obs u) =
        expOsForm μ P Wpos β c h F F + s * z + starRingEnd ℂ s * starRingEnd ℂ z +
          (starRingEnd ℂ s * s) * expOsForm μ P Wpos β c h G_obs G_obs := by
      rw [expOsForm_add_left μ P hβ hW hc hcPos hh hF hGs hFG,
        expOsForm_add_right μ P β hW hc hh hF hF hGs,
        expOsForm_add_right μ P β hW hc hh hGs hF hGs,
        expOsForm_smul_right, expOsForm_smul_left, expOsForm_smul_left, expOsForm_smul_right,
        expOsForm_conj_symm μ P hβ hW hc hcPos hh hF hG]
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
          simp only [s, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
        _ = ((t ^ 2 : ℝ) : ℂ) * (b : ℂ) := by rw [hNorm, ← Complex.ofReal_mul, ← sq]
        _ = ((t ^ 2 * b : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
    have hImG : (expOsForm μ P Wpos β c h G_obs G_obs).im = 0 :=
      (expOsForm_self_nonneg μ P hβ hW hc hcPos hh hG).2
    have hRe :
        (expOsForm μ P Wpos β c h (fun u => F u + s * G_obs u) (fun u => F u + s * G_obs u)).re =
        d + 2 * t * b + t ^ 2 * b * a := by
      rw [hExp, hsz, hss]
      have hConj : (starRingEnd ℂ s * starRingEnd ℂ z).re = t * b := by
        rw [← map_mul, hsz, Complex.conj_ofReal, Complex.ofReal_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        hConj, hImG, d, a]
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
        field_simp [hbPos.ne']; ring
      linarith
    rw [hbEq, ← haEq]; norm_num
  · have hEval := hQuad (-1 / a)
    have hSimp : d + 2 * (-1 / a) * b + (-1 / a) ^ 2 * b * a = d - b / a := by
      field_simp [haPos.ne']; ring
    have hDiv : b / a ≤ d := by linarith
    exact (div_le_iff₀ haPos).mp hDiv

/-- **Theorem 1 (Unconditional Exponential Wilson-Type Haar OS Reflection Positivity).**
    For any compact topological group `G` with probability Haar measure `μ`, any finite half-space
    partition `P : HalfSpacePartition E Epos Eneg E₀`, any coupling `β ≥ 0`, any bounded measurable
    positive-half weight `Wpos`, and any finite family of bounded measurable nonnegative crossing
    coefficients `c` and observables `h`:
    1. Exact convergent power-series expansion of `expOsForm` into finite-sum Haar OS forms:
       `HasSum (fun n => osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F G_obs)
         (expOsForm μ P Wpos β c h F G_obs)`.
    2. Unconditional reflection positivity for ALL `β ≥ 0`:
       `0 ≤ (expOsForm μ P Wpos β c h F F).re ∧ (expOsForm μ P Wpos β c h F F).im = 0`.
    3. Hermitian symmetry and exact OS Cauchy-Schwarz:
       `‖expOsForm μ P Wpos β c h F G_obs‖^2 ≤ (expOsForm F F).re * (expOsForm G_obs G_obs).re`.
    4. Pure crossing specialization (`Wpos = 1`, `c = 1`): for any finite family
       `f : Fin m → (Epos → G) → (E₀ → G) → ℂ` of bounded measurable observables and any bounded
       measurable `F`, the exponential Wilson crossing integral satisfies
       `0 ≤ (∫ U, conj(F (Θ Uneg)) * F Upos * exp(β * ∑ j, conj(f j (Θ Uneg) U₀) * f j Upos U₀) ∂μ_E).re`. -/
theorem thm_wilson_exponential_tsum_haar_os_positivity
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos : (Epos → G) → ℂ)
    (β : ℝ) (hβ : 0 ≤ β)
    (c : I → (E₀ → G) → ℝ)
    (h : I → (Epos → G) → (E₀ → G) → ℂ)
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α))) :
    (∀ F G_obs : (Epos → G) → ℂ, BoundedMeasurable F → BoundedMeasurable G_obs →
      HasSum (fun n : ℕ => osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F G_obs)
        (expOsForm μ P Wpos β c h F G_obs) ∧
      expOsForm μ P Wpos β c h F G_obs =
        ∑' n : ℕ, osForm μ P Wpos (expCrossCoeff β c n) (expCrossObs h n) F G_obs) ∧
    (∀ F : (Epos → G) → ℂ, BoundedMeasurable F →
      0 ≤ (expOsForm μ P Wpos β c h F F).re ∧ (expOsForm μ P Wpos β c h F F).im = 0) ∧
    (∀ F G_obs : (Epos → G) → ℂ, BoundedMeasurable F → BoundedMeasurable G_obs →
      expOsForm μ P Wpos β c h G_obs F = starRingEnd ℂ (expOsForm μ P Wpos β c h F G_obs) ∧
      ‖expOsForm μ P Wpos β c h F G_obs‖ ^ 2 ≤
        (expOsForm μ P Wpos β c h F F).re * (expOsForm μ P Wpos β c h G_obs G_obs).re) ∧
    (∀ (m : ℕ) (f : Fin m → (Epos → G) → (E₀ → G) → ℂ),
      (∀ j, BoundedMeasurable (Function.uncurry (f j))) →
      ∀ F : (Epos → G) → ℂ, BoundedMeasurable F →
        0 ≤ (∫ U : E → G,
          starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
          F (P.projPos U) *
          Complex.exp ((β : ℂ) * ∑ j : Fin m,
            starRingEnd ℂ (f j (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
            f j (P.projPos U) (P.projCross U))
          ∂(Measure.pi fun _ : E => μ)).re) := by
  refine ⟨fun F G_obs hF hG => ?_,
    fun F hF => expOsForm_self_nonneg μ P hβ hW hc hcPos hh hF,
    fun F G_obs hF hG =>
      ⟨expOsForm_conj_symm μ P hβ hW hc hcPos hh hF hG,
        expOsForm_cauchy_schwarz μ P hβ hW hc hcPos hh hF hG⟩,
    ?_⟩
  · have hSum := expOsForm_hasSum μ P β hW hc hh hF hG
    exact ⟨hSum, hSum.tsum_eq.symm⟩
  · intro m f hf F hF
    have hUnit := expOsForm_self_nonneg μ P hβ
      (Wpos := fun _ => (1 : ℂ)) (c := fun (_ : Fin m) _ => (1 : ℝ)) (h := f)
      (bm_const_c 1) (fun _ => bm_const_r 1) (fun _ _ => zero_le_one) hf hF
    have hEq :
        expOsForm μ P (fun _ => (1 : ℂ)) β (fun (_ : Fin m) _ => (1 : ℝ)) f F F =
        ∫ U : E → G,
          starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
          F (P.projPos U) *
          Complex.exp ((β : ℂ) * ∑ j : Fin m,
            starRingEnd ℂ (f j (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
            f j (P.projPos U) (P.projCross U))
          ∂(Measure.pi fun _ : E => μ) := by
      unfold expOsForm expCrossWeight crossWeight
      congr 1; ext U
      simp only [map_one, mul_one, Complex.ofReal_one, one_mul]
    rw [← hEq]
    exact hUnit.1

/-! ## Section 2: OS Transfer-Operator Contraction & Mass-Gap Criterion -/

/-- An Osterwalder-Schrader positive-semidefinite Hermitian pre-Hilbert form on an observable
    space `V`. -/
structure OSPreHilbertForm (V : Type*) where
  /-- Complex-valued Hermitian OS pairing `⟨f, g⟩_OS`. -/
  inner : V → V → ℂ
  /-- Reflection positivity: `0 ≤ (⟨f, f⟩_OS).re`. -/
  self_re_nonneg : ∀ f : V, 0 ≤ (inner f f).re
  /-- Reality on the diagonal: `(⟨f, f⟩_OS).im = 0`. -/
  self_im_zero : ∀ f : V, (inner f f).im = 0
  /-- Hermitian conjugate symmetry: `⟨g, f⟩_OS = conj ⟨f, g⟩_OS`. -/
  conj_symm : ∀ f g : V, inner g f = starRingEnd ℂ (inner f g)
  /-- OS Cauchy-Schwarz inequality: `‖⟨f, g⟩_OS‖^2 ≤ (⟨f, f⟩_OS).re * (⟨g, g⟩_OS).re`. -/
  cauchy_schwarz : ∀ f g : V, ‖inner f g‖ ^ 2 ≤ (inner f f).re * (inner g g).re

/-- A discrete Euclidean time-translation semigroup `T : ℕ → V → V` symmetric with respect to an
    OS pre-Hilbert form `B`. -/
structure OSTransferSemigroup {V : Type*} (B : OSPreHilbertForm V) where
  /-- Euclidean time-translation operator `T t` for `t : ℕ` lattice steps. -/
  step : ℕ → V → V
  /-- Identity at `t = 0`: `T 0 f = f`. -/
  step_zero : ∀ f : V, step 0 f = f
  /-- Semigroup composition: `T (s + t) f = T s (T t f)`. -/
  step_add : ∀ s t : ℕ, ∀ f : V, step (s + t) f = step s (step t f)
  /-- OS symmetry: `⟨T t f, g⟩_OS = ⟨f, T t g⟩_OS`. -/
  step_symm : ∀ t : ℕ, ∀ f g : V, B.inner (step t f) g = B.inner f (step t g)

/-- Construct the `OSPreHilbertForm` induced by Theorem 1's exponential Wilson OS form on the
    subtype of bounded measurable positive-half observables. -/
def expOsPreHilbertForm
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos : (Epos → G) → ℂ) (β : ℝ) (hβ : 0 ≤ β)
    (c : I → (E₀ → G) → ℝ) (h : I → (Epos → G) → (E₀ → G) → ℂ)
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α))) :
    OSPreHilbertForm { F : (Epos → G) → ℂ // BoundedMeasurable F } where
  inner F G_obs := expOsForm μ P Wpos β c h F.1 G_obs.1
  self_re_nonneg F :=
    ((thm_wilson_exponential_tsum_haar_os_positivity μ P Wpos β hβ c h hW hc hcPos hh).2.1
      F.1 F.2).1
  self_im_zero F :=
    ((thm_wilson_exponential_tsum_haar_os_positivity μ P Wpos β hβ c h hW hc hcPos hh).2.1
      F.1 F.2).2
  conj_symm F G_obs :=
    ((thm_wilson_exponential_tsum_haar_os_positivity μ P Wpos β hβ c h hW hc hcPos hh).2.2.1
      F.1 G_obs.1 F.2 G_obs.2).1
  cauchy_schwarz F G_obs :=
    ((thm_wilson_exponential_tsum_haar_os_positivity μ P Wpos β hβ c h hW hc hcPos hh).2.2.1
      F.1 G_obs.1 F.2 G_obs.2).2

private lemma os_semigroup_inner_shift {V : Type*} {B : OSPreHilbertForm V}
    (T : OSTransferSemigroup B) (s t : ℕ) (f : V) :
    B.inner (T.step s f) (T.step t f) = B.inner f (T.step (s + t) f) := by
  rw [T.step_symm, T.step_add]

private lemma os_semigroup_even_pos {V : Type*} {B : OSPreHilbertForm V}
    (T : OSTransferSemigroup B) (n : ℕ) (f : V) :
    0 ≤ (B.inner f (T.step (2 * n) f)).re ∧ (B.inner f (T.step (2 * n) f)).im = 0 := by
  have hEq : B.inner f (T.step (2 * n) f) = B.inner (T.step n f) (T.step n f) := by
    rw [two_mul, ← os_semigroup_inner_shift]
  rw [hEq]
  exact ⟨B.self_re_nonneg _, B.self_im_zero _⟩

private lemma os_semigroup_log_convexity {V : Type*} {B : OSPreHilbertForm V}
    (T : OSTransferSemigroup B) (s t : ℕ) (f : V) :
    ‖B.inner f (T.step (s + t) f)‖ ^ 2 ≤
      (B.inner f (T.step (2 * s) f)).re * (B.inner f (T.step (2 * t) f)).re := by
  have hL : B.inner f (T.step (s + t) f) = B.inner (T.step s f) (T.step t f) :=
    (os_semigroup_inner_shift T s t f).symm
  have hR1 : B.inner f (T.step (2 * s) f) = B.inner (T.step s f) (T.step s f) := by
    rw [two_mul, ← os_semigroup_inner_shift]
  have hR2 : B.inner f (T.step (2 * t) f) = B.inner (T.step t f) (T.step t f) := by
    rw [two_mul, ← os_semigroup_inner_shift]
  rw [hL, hR1, hR2]
  exact B.cauchy_schwarz (T.step s f) (T.step t f)

private lemma os_semigroup_iterated_cs {V : Type*} {B : OSPreHilbertForm V}
    (T : OSTransferSemigroup B) (f : V) :
    ∀ k : ℕ,
      ‖B.inner f (T.step 1 f)‖ ^ (2 ^ k) ≤
        (B.inner f f).re ^ (2 ^ k - 1) * ‖B.inner f (T.step (2 ^ k) f)‖ := by
  intro k
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have hr0 : 0 ≤ (B.inner f f).re := B.self_re_nonneg f
    have hPowEq : 2 ^ (m + 1) = 2 ^ m * 2 := by ring
    have hSq :
        ‖B.inner f (T.step 1 f)‖ ^ (2 ^ (m + 1)) ≤
          ((B.inner f f).re ^ (2 ^ m - 1)) ^ 2 * ‖B.inner f (T.step (2 ^ m) f)‖ ^ 2 := by
      rw [hPowEq, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
    have hStep :
        ‖B.inner f (T.step (2 ^ m) f)‖ ^ 2 ≤
          (B.inner f f).re * (B.inner f (T.step (2 ^ (m + 1)) f)).re := by
      have hLC := os_semigroup_log_convexity T 0 (2 ^ m) f
      simpa only [zero_add, mul_zero, T.step_zero, pow_succ'] using hLC
    have hReLeNorm :
        (B.inner f (T.step (2 ^ (m + 1)) f)).re ≤ ‖B.inner f (T.step (2 ^ (m + 1)) f)‖ :=
      Complex.re_le_norm _
    have hExpEq : (2 ^ m - 1) * 2 + 1 = 2 ^ (m + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := by ring
      omega
    calc
      ‖B.inner f (T.step 1 f)‖ ^ (2 ^ (m + 1))
        ≤ ((B.inner f f).re ^ (2 ^ m - 1)) ^ 2 * ‖B.inner f (T.step (2 ^ m) f)‖ ^ 2 := hSq
      _ ≤ ((B.inner f f).re ^ (2 ^ m - 1)) ^ 2 *
            ((B.inner f f).re * (B.inner f (T.step (2 ^ (m + 1)) f)).re) :=
          mul_le_mul_of_nonneg_left hStep (sq_nonneg _)
      _ ≤ ((B.inner f f).re ^ (2 ^ m - 1)) ^ 2 *
            ((B.inner f f).re * ‖B.inner f (T.step (2 ^ (m + 1)) f)‖) := by
          gcongr
      _ = (B.inner f f).re ^ ((2 ^ m - 1) * 2 + 1) * ‖B.inner f (T.step (2 ^ (m + 1)) f)‖ := by
          rw [← pow_mul, pow_succ]
          ring
      _ = (B.inner f f).re ^ (2 ^ (m + 1) - 1) * ‖B.inner f (T.step (2 ^ (m + 1)) f)‖ := by
          rw [hExpEq]

private lemma os_semigroup_single_step_gap {V : Type*} {B : OSPreHilbertForm V}
    (T : OSTransferSemigroup B) (f : V) (m C : ℝ)
    (hDecay : ∀ n : ℕ, 1 ≤ n → ‖B.inner f (T.step n f)‖ ≤ C * Real.exp (-m * (n : ℝ))) :
    ‖B.inner f (T.step 1 f)‖ ≤ Real.exp (-m) * (B.inner f f).re := by
  set x : ℝ := ‖B.inner f (T.step 1 f)‖
  set r : ℝ := (B.inner f f).re
  have hx0 : 0 ≤ x := norm_nonneg _
  have hr0 : 0 ≤ r := B.self_re_nonneg f
  rcases eq_or_lt_of_le hr0 with hrEq | hrPos
  · have hCS := os_semigroup_log_convexity T 0 1 f
    simp only [zero_add, mul_zero, T.step_zero] at hCS
    have hCS' : x ^ 2 ≤ r * (B.inner f (T.step (2 * 1) f)).re := hCS
    rw [← hrEq, zero_mul] at hCS'
    have hxZero : x = 0 := by nlinarith
    rw [hxZero, ← hrEq, mul_zero]
  · set ρ : ℝ := (x * Real.exp m) / r
    have hRhoBound : ∀ k : ℕ, ρ ^ (2 ^ k) ≤ C / r := by
      intro k
      have hPowPos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hIter := os_semigroup_iterated_cs T f k
      have hDec := hDecay (2 ^ k) hPowPos
      have hComb : x ^ (2 ^ k) ≤ r ^ (2 ^ k - 1) * (C * Real.exp (-m * ((2 ^ k : ℕ) : ℝ))) :=
        hIter.trans (mul_le_mul_of_nonneg_left hDec (pow_nonneg hr0 _))
      have hExpPow : (Real.exp m) ^ (2 ^ k) = Real.exp (m * ((2 ^ k : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_comm]
      have hCancelExp :
          Real.exp (-m * ((2 ^ k : ℕ) : ℝ)) * (Real.exp m) ^ (2 ^ k) = 1 := by
        rw [hExpPow, ← Real.exp_add]
        have hZero : -m * ((2 ^ k : ℕ) : ℝ) + m * ((2 ^ k : ℕ) : ℝ) = 0 := by ring
        rw [hZero, Real.exp_zero]
      have hMulExp : (x * Real.exp m) ^ (2 ^ k) ≤ r ^ (2 ^ k - 1) * C := by
        rw [mul_pow]
        calc
          x ^ (2 ^ k) * (Real.exp m) ^ (2 ^ k)
            ≤ (r ^ (2 ^ k - 1) * (C * Real.exp (-m * ((2 ^ k : ℕ) : ℝ)))) *
                (Real.exp m) ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_right hComb (pow_nonneg (Real.exp_pos m).le _)
          _ = r ^ (2 ^ k - 1) * C *
                (Real.exp (-m * ((2 ^ k : ℕ) : ℝ)) * (Real.exp m) ^ (2 ^ k)) := by ring
          _ = r ^ (2 ^ k - 1) * C := by rw [hCancelExp, mul_one]
      have hrPowSplit : r ^ (2 ^ k) = r ^ (2 ^ k - 1) * r := by
        have hEq : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel hPowPos).symm
        conv_lhs => rw [hEq, pow_succ]
      rw [div_pow, div_le_div_iff₀ (pow_pos hrPos _) hrPos]
      rw [hrPowSplit]
      calc
        (x * Real.exp m) ^ (2 ^ k) * r
          ≤ (r ^ (2 ^ k - 1) * C) * r := mul_le_mul_of_nonneg_right hMulExp hrPos.le
        _ = C * (r ^ (2 ^ k - 1) * r) := by ring
    have hRhoLeOne : ρ ≤ 1 := by
      by_contra hGt
      push Not at hGt
      have hTendPow : Filter.Tendsto (fun n : ℕ => ρ ^ n) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hGt
      have hTendTwo : Filter.Tendsto (fun k : ℕ => (2 : ℕ) ^ k) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun k => Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))
          Filter.tendsto_id
      have hComp : Filter.Tendsto (fun k : ℕ => ρ ^ (2 ^ k)) Filter.atTop Filter.atTop :=
        hTendPow.comp hTendTwo
      have hEv := hComp.eventually (Filter.eventually_gt_atTop (C / r))
      rcases hEv.exists with ⟨k, hk⟩
      linarith [hRhoBound k]
    have hxExp : x * Real.exp m ≤ r := (div_le_one hrPos).mp hRhoLeOne
    have hMul := mul_le_mul_of_nonneg_left hxExp (Real.exp_pos (-m)).le
    have hCancel : Real.exp (-m) * Real.exp m = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      x = x * (Real.exp (-m) * Real.exp m) := by rw [hCancel, mul_one]
      _ = Real.exp (-m) * (x * Real.exp m) := by ring
      _ ≤ Real.exp (-m) * r := hMul

private lemma complex_norm_eq_re_of_nonneg {z : ℂ} (hre : 0 ≤ z.re) (him : z.im = 0) :
    ‖z‖ = z.re := by
  have hEq : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  conv_lhs => rw [hEq]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

private def strideSemigroup {V : Type*} {B : OSPreHilbertForm V}
    (T : OSTransferSemigroup B) (t : ℕ) : OSTransferSemigroup B where
  step k := T.step (t * k)
  step_zero f := by simp [T.step_zero]
  step_add a b f := by rw [Nat.mul_add, T.step_add]
  step_symm k f g := T.step_symm (t * k) f g

/-- **Theorem 2 (OS Transfer-Operator Contraction & Mass-Gap Criterion).**
    For any OS reflection-positive Hermitian pre-Hilbert form `B : OSPreHilbertForm V`, any
    symmetric discrete Euclidean time-translation semigroup `T : OSTransferSemigroup B`, and any
    observable `f : V`:
    1. Automatic even-step reflection positivity:
       `∀ n : ℕ, 0 ≤ (B.inner f (T.step (2 * n) f)).re ∧ (B.inner f (T.step (2 * n) f)).im = 0`.
    2. Exact correlation log-convexity for all `s t : ℕ`:
       `‖B.inner f (T.step (s + t) f)‖^2 ≤ (B.inner f (T.step (2 * s) f)).re * (B.inner f (T.step (2 * t) f)).re`.
    3. Exact iterated Cauchy-Schwarz power inequality for all `k : ℕ`:
       `‖B.inner f (T.step 1 f)‖^(2^k) ≤ (B.inner f f).re^(2^k - 1) * ‖B.inner f (T.step (2^k) f)‖`,
       and whenever `B.inner f (T.step 1 f)` is real nonnegative,
       `(B.inner f (T.step 1 f)).re^(2^k) ≤ (B.inner f f).re^(2^k - 1) * (B.inner f (T.step (2^k) f)).re`.
    4. Sharp `C`-independent spectral-gap & transfer-matrix contraction: whenever
       `∀ n ≥ 1, ‖B.inner f (T.step n f)‖ ≤ C * Real.exp (-m * (n : ℝ))` (for any `m, C : ℝ`),
       the single-step and `t`-step transfer ratios and OS norms satisfy:
       - `‖B.inner f (T.step 1 f)‖ ≤ Real.exp (-m) * (B.inner f f).re`,
       - `(B.inner f (T.step 1 f)).re ≤ Real.exp (-m) * (B.inner f f).re`,
       - `∀ t : ℕ, ‖B.inner f (T.step t f)‖ ≤ Real.exp (-m * (t : ℝ)) * (B.inner f f).re`,
       - `∀ t : ℕ, Real.sqrt (B.inner (T.step t f) (T.step t f)).re ≤ Real.exp (-m * (t : ℝ)) * Real.sqrt (B.inner f f).re`. -/
theorem thm_os_transfer_operator_spectral_gap_from_correlation_decay
    {V : Type*} (B : OSPreHilbertForm V) (T : OSTransferSemigroup B) (f : V) :
    (∀ n : ℕ, 0 ≤ (B.inner f (T.step (2 * n) f)).re ∧ (B.inner f (T.step (2 * n) f)).im = 0) ∧
    (∀ s t : ℕ, ‖B.inner f (T.step (s + t) f)‖ ^ 2 ≤
      (B.inner f (T.step (2 * s) f)).re * (B.inner f (T.step (2 * t) f)).re) ∧
    (∀ k : ℕ, ‖B.inner f (T.step 1 f)‖ ^ (2 ^ k) ≤
      (B.inner f f).re ^ (2 ^ k - 1) * ‖B.inner f (T.step (2 ^ k) f)‖) ∧
    ((0 ≤ (B.inner f (T.step 1 f)).re ∧ (B.inner f (T.step 1 f)).im = 0) →
      ∀ k : ℕ, (B.inner f (T.step 1 f)).re ^ (2 ^ k) ≤
        (B.inner f f).re ^ (2 ^ k - 1) * (B.inner f (T.step (2 ^ k) f)).re) ∧
    (∀ m C : ℝ,
      (∀ n : ℕ, 1 ≤ n → ‖B.inner f (T.step n f)‖ ≤ C * Real.exp (-m * (n : ℝ))) →
      ‖B.inner f (T.step 1 f)‖ ≤ Real.exp (-m) * (B.inner f f).re ∧
      (B.inner f (T.step 1 f)).re ≤ Real.exp (-m) * (B.inner f f).re ∧
      (∀ t : ℕ, ‖B.inner f (T.step t f)‖ ≤ Real.exp (-m * (t : ℝ)) * (B.inner f f).re) ∧
      (∀ t : ℕ, Real.sqrt (B.inner (T.step t f) (T.step t f)).re ≤
        Real.exp (-m * (t : ℝ)) * Real.sqrt (B.inner f f).re)) := by
  refine ⟨fun n => os_semigroup_even_pos T n f,
    fun s t => os_semigroup_log_convexity T s t f,
    os_semigroup_iterated_cs T f,
    ?_, ?_⟩
  · rintro ⟨hRe1, hIm1⟩ k
    have hNorm1 : ‖B.inner f (T.step 1 f)‖ = (B.inner f (T.step 1 f)).re :=
      complex_norm_eq_re_of_nonneg hRe1 hIm1
    have hIter := os_semigroup_iterated_cs T f k
    rw [hNorm1] at hIter
    cases k with
    | zero =>
      simp only [pow_zero, Nat.sub_self, pow_one, one_mul]
      exact le_rfl
    | succ m =>
      have hEvenPos := os_semigroup_even_pos T (2 ^ m) f
      have hTwoPow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have hNormPow : ‖B.inner f (T.step (2 ^ (m + 1)) f)‖ =
          (B.inner f (T.step (2 ^ (m + 1)) f)).re := by
        rw [hTwoPow]
        exact complex_norm_eq_re_of_nonneg hEvenPos.1 hEvenPos.2
      rwa [hNormPow] at hIter
  · intro m C hDecay
    have hStep1 := os_semigroup_single_step_gap T f m C hDecay
    have hAll : ∀ t : ℕ, ‖B.inner f (T.step t f)‖ ≤ Real.exp (-m * (t : ℝ)) * (B.inner f f).re := by
      intro t
      cases t with
      | zero =>
        simp only [T.step_zero, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
        exact le_of_eq (complex_norm_eq_re_of_nonneg (B.self_re_nonneg f) (B.self_im_zero f))
      | succ t' =>
        let S := strideSemigroup T (t' + 1)
        have hDecS : ∀ n : ℕ, 1 ≤ n →
            ‖B.inner f (S.step n f)‖ ≤ C * Real.exp (-(m * ((t' + 1 : ℕ) : ℝ)) * (n : ℝ)) := by
          intro n hn
          have hGe : 1 ≤ (t' + 1) * n := Nat.mul_pos (Nat.succ_pos t') hn
          have hD := hDecay ((t' + 1) * n) hGe
          have hArg : -m * ((((t' + 1) * n : ℕ) : ℝ)) = -(m * ((t' + 1 : ℕ) : ℝ)) * (n : ℝ) := by
            push_cast; ring
          simpa only [S, strideSemigroup, hArg] using hD
        have hGapS := os_semigroup_single_step_gap S f (m * ((t' + 1 : ℕ) : ℝ)) C hDecS
        simpa only [S, strideSemigroup, mul_one, neg_mul] using hGapS
    refine ⟨hStep1, (Complex.re_le_norm _).trans hStep1, hAll, fun t => ?_⟩
    have hNormSq : (B.inner (T.step t f) (T.step t f)).re ≤
        (Real.exp (-m * (t : ℝ))) ^ 2 * (B.inner f f).re := by
      have hShift : B.inner (T.step t f) (T.step t f) = B.inner f (T.step (2 * t) f) := by
        rw [two_mul, os_semigroup_inner_shift]
      rw [hShift]
      have h2t := (Complex.re_le_norm _).trans (hAll (2 * t))
      have hExpSq : Real.exp (-m * ((2 * t : ℕ) : ℝ)) = (Real.exp (-m * (t : ℝ))) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1; push_cast; ring
      rwa [hExpSq] at h2t
    calc
      Real.sqrt (B.inner (T.step t f) (T.step t f)).re
        ≤ Real.sqrt ((Real.exp (-m * (t : ℝ))) ^ 2 * (B.inner f f).re) :=
          Real.sqrt_le_sqrt hNormSq
      _ = Real.sqrt ((Real.exp (-m * (t : ℝ))) ^ 2) * Real.sqrt (B.inner f f).re :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = Real.exp (-m * (t : ℝ)) * Real.sqrt (B.inner f f).re := by
          rw [Real.sqrt_sq (Real.exp_pos _).le]

/-! ## Section 3: Strengthened Kotecký-Preiss Exponential Decay of Pinned Correlation Ratios -/

/-- Strengthened Kotecký-Preiss criterion with spatial-decay margin `δ` and polymer diameter
    weight `diam`: `∀ γ ∈ Λ₀, ∑_{γ' ∈ N_{Λ₀}(γ)} ‖z γ'‖ * exp(a γ' + δ * diam γ') ≤ a γ`. -/
def StrengthenedKoteckyPreissCond {Poly : Type*} (incompat : Poly → Poly → Prop)
    [DecidableRel incompat] (z : Poly → ℂ) (a diam : Poly → ℝ) (δ : ℝ)
    (Λ₀ : Finset Poly) : Prop :=
  ∀ γ ∈ Λ₀, ∑ γ' ∈ incompatNbr incompat Λ₀ γ,
    ‖z γ'‖ * Real.exp (a γ' + δ * diam γ') ≤ a γ

/-- Incompatible neighborhood of a finite polymer set `Γ` inside `Λ`:
    all `η ∈ Λ` incompatible with at least one `γ ∈ Γ`. -/
def incompatNbrSet {Poly : Type*} (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (Λ Γ : Finset Poly) : Finset Poly :=
  Λ.filter (fun η => ∃ γ ∈ Γ, incompat γ η)

/-- Multi-polymer correlation function `ρ_Λ(Γ) = (∏_{γ ∈ Γ} z γ) * Z(Λ \ N_Λ(Γ)) / Z(Λ)`
    when `Γ ⊆ Λ` is pairwise compatible, and `0` otherwise. -/
def polymerCorr {Poly : Type*} [DecidableEq Poly] (incompat : Poly → Poly → Prop)
    [DecidableRel incompat] (z : Poly → ℂ) (Λ Γ : Finset Poly) : ℂ :=
  if Γ ⊆ Λ ∧ Compatible incompat Γ then
    (∏ γ ∈ Γ, z γ) *
      (polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ) / polymerZ incompat z Λ)
  else 0

/-- A connected incompatibility chain in `Λ` starting at `γ`, stepping through the elements of
    `π : List Poly`, and ending at `η`. -/
def IsPolymerChain {Poly : Type*} (incompat : Poly → Poly → Prop) (Λ : Finset Poly) :
    Poly → Poly → List Poly → Prop
  | γ, η, [] => γ = η ∧ γ ∈ Λ
  | γ, η, step :: rest => γ ∈ Λ ∧ incompat γ step ∧ IsPolymerChain incompat Λ step η rest

/-- Total diameter accumulated along the steps `π` of a polymer incompatibility chain. -/
def chainDiam {Poly : Type*} (diam : Poly → ℝ) (π : List Poly) : ℝ :=
  (π.map diam).sum

private lemma strengthened_kp_subset {Poly : Type*}
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (z : Poly → ℂ) (a diam : Poly → ℝ) (δ : ℝ) {Λ Λ₀ : Finset Poly}
    (hSub : Λ ⊆ Λ₀) (hSKP : StrengthenedKoteckyPreissCond incompat z a diam δ Λ₀) :
    StrengthenedKoteckyPreissCond incompat z a diam δ Λ := by
  intro γ hγ
  have hNbr : incompatNbr incompat Λ γ ⊆ incompatNbr incompat Λ₀ γ :=
    Finset.filter_subset_filter _ hSub
  have hLe :
      ∑ γ' ∈ incompatNbr incompat Λ γ, ‖z γ'‖ * Real.exp (a γ' + δ * diam γ') ≤
      ∑ γ' ∈ incompatNbr incompat Λ₀ γ, ‖z γ'‖ * Real.exp (a γ' + δ * diam γ') :=
    Finset.sum_le_sum_of_subset_of_nonneg hNbr fun _ _ _ => by positivity
  exact hLe.trans (hSKP γ (hSub hγ))

private lemma strengthened_kp_to_kp {Poly : Type*}
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (z : Poly → ℂ) (a diam : Poly → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (Λ₀ : Finset Poly)
    (hDiam : ∀ γ ∈ Λ₀, 0 ≤ diam γ)
    (hSKP : StrengthenedKoteckyPreissCond incompat z a diam δ Λ₀) :
    KoteckyPreissCond incompat z a Λ₀ := by
  intro γ hγ
  have hLe :
      ∑ γ' ∈ incompatNbr incompat Λ₀ γ, ‖z γ'‖ * Real.exp (a γ') ≤
      ∑ γ' ∈ incompatNbr incompat Λ₀ γ, ‖z γ'‖ * Real.exp (a γ' + δ * diam γ') := by
    refine Finset.sum_le_sum fun γ' hγ' => ?_
    have hγ'Λ₀ : γ' ∈ Λ₀ := (Finset.mem_filter.mp hγ').1
    have hExp : Real.exp (a γ') ≤ Real.exp (a γ' + δ * diam γ') :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hδ (hDiam γ' hγ'Λ₀)))
    exact mul_le_mul_of_nonneg_left hExp (norm_nonneg _)
  exact hLe.trans (hSKP γ hγ)

private lemma incompatNbrSet_eq_biUnion {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat] (Λ Γ : Finset Poly) :
    incompatNbrSet incompat Λ Γ = Γ.biUnion (incompatNbr incompat Λ) := by
  ext η
  simp only [incompatNbrSet, incompatNbr, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hη, γ, hγ, hInc⟩; exact ⟨γ, hγ, hη, hInc⟩
  · rintro ⟨γ, hγ, hη, hInc⟩; exact ⟨hη, γ, hγ, hInc⟩

private lemma incompatNbrSet_union {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat] (Λ Γ₁ Γ₂ : Finset Poly) :
    incompatNbrSet incompat Λ (Γ₁ ∪ Γ₂) =
      incompatNbrSet incompat Λ Γ₁ ∪ incompatNbrSet incompat Λ Γ₂ := by
  ext η
  simp only [incompatNbrSet, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hη, γ, hγ | hγ, hInc⟩
    · exact Or.inl ⟨hη, γ, hγ, hInc⟩
    · exact Or.inr ⟨hη, γ, hγ, hInc⟩
  · rintro (⟨hη, γ, hγ, hInc⟩ | ⟨hη, γ, hγ, hInc⟩)
    · exact ⟨hη, γ, Or.inl hγ, hInc⟩
    · exact ⟨hη, γ, Or.inr hγ, hInc⟩

private lemma incompatNbrSet_singleton {Poly : Type*}
    (incompat : Poly → Poly → Prop) [DecidableRel incompat] (Λ : Finset Poly) (γ : Poly) :
    incompatNbrSet incompat Λ {γ} = incompatNbr incompat Λ γ := by
  ext η
  simp [incompatNbrSet, incompatNbr]

private lemma incompatNbrSet_empty {Poly : Type*}
    (incompat : Poly → Poly → Prop) [DecidableRel incompat] (Λ : Finset Poly) :
    incompatNbrSet incompat Λ ∅ = ∅ := by
  ext η
  simp [incompatNbrSet]

private lemma finset_sum_biUnion_le_real {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hUnion : ∑ b ∈ t a ∪ s'.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s'.biUnion t, f b := by
      have hEq := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
      have hInter : 0 ≤ ∑ b ∈ t a ∩ s'.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    exact hUnion.trans (add_le_add le_rfl ih)

private lemma finset_prod_le_prod_real {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s')
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s')
    have hfs : 0 ≤ ∏ x ∈ s', f x :=
      Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hProd : ∏ x ∈ s', f x ≤ ∏ x ∈ s', g x :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hga hProd hfs (hfa.trans hga)

private lemma finset_prod_le_prod_of_subset_of_one_le_real {α : Type*} [DecidableEq α]
    {s t : Finset α} (hst : s ⊆ t) (f : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ t, a ∉ s → 1 ≤ f a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ t, f a := by
  have hEq : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hEq, Finset.prod_union Finset.disjoint_sdiff]
  have h1 : 1 ≤ ∏ a ∈ t \ s, f a := by
    calc
      (1 : ℝ) = ∏ _a ∈ t \ s, (1 : ℝ) := Finset.prod_const_one.symm
      _ ≤ ∏ a ∈ t \ s, f a :=
        finset_prod_le_prod_real (t \ s) (fun _ => 1) f (fun _ _ => zero_le_one)
          fun a ha => hf1 a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2
  have h0 : 0 ≤ ∏ a ∈ s, f a := Finset.prod_nonneg hf0
  calc
    ∏ a ∈ s, f a = (∏ a ∈ s, f a) * 1 := (mul_one _).symm
    _ ≤ (∏ a ∈ s, f a) * ∏ a ∈ t \ s, f a := mul_le_mul_of_nonneg_left h1 h0

private lemma polymerCorr_norm_le {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (a : Poly → ℝ) (Λ₀ : Finset Poly)
    (hKP : KoteckyPreissCond incompat z a Λ₀)
    {Λ : Finset Poly} (hSub : Λ ⊆ Λ₀) (Γ : Finset Poly) :
    ‖polymerCorr incompat z Λ Γ‖ ≤ ∏ γ ∈ Γ, ‖z γ‖ * Real.exp (a γ) := by
  unfold polymerCorr
  split_ifs with hCond
  · rcases hCond with ⟨hΓΛ, _hComp⟩
    have hThm3 := thm_kotecky_preiss_abstract_polymer_cluster_expansion
      incompat hRefl hSymm z a Λ₀ hKP Λ hSub
    have hSubRatio := hThm3.2.2 (Λ \ incompatNbrSet incompat Λ Γ) Finset.sdiff_subset
    have hDiffEq : Λ \ (Λ \ incompatNbrSet incompat Λ Γ) = incompatNbrSet incompat Λ Γ := by
      ext x
      simp only [Finset.mem_sdiff, incompatNbrSet, Finset.mem_filter]
      constructor
      · rintro ⟨hxΛ, hNot⟩
        by_contra hNotIn
        exact hNot ⟨hxΛ, hNotIn⟩
      · rintro ⟨hxΛ, hEx⟩
        exact ⟨hxΛ, fun h => h.2 ⟨hxΛ, hEx⟩⟩
    conv at hSubRatio => rhs; rw [hDiffEq, incompatNbrSet_eq_biUnion]
    have hBiUnion :
        ∑ η ∈ Γ.biUnion (incompatNbr incompat Λ), ‖z η‖ * Real.exp (a η) ≤
        ∑ γ ∈ Γ, ∑ η ∈ incompatNbr incompat Λ γ, ‖z η‖ * Real.exp (a η) :=
      finset_sum_biUnion_le_real Γ (incompatNbr incompat Λ)
        (fun η => ‖z η‖ * Real.exp (a η)) fun _ => by positivity
    have hSumA :
        ∑ γ ∈ Γ, ∑ η ∈ incompatNbr incompat Λ γ, ‖z η‖ * Real.exp (a η) ≤ ∑ γ ∈ Γ, a γ := by
      refine Finset.sum_le_sum fun γ hγ => ?_
      have hNbrSub : incompatNbr incompat Λ γ ⊆ incompatNbr incompat Λ₀ γ :=
        Finset.filter_subset_filter _ hSub
      have hLe :
          ∑ η ∈ incompatNbr incompat Λ γ, ‖z η‖ * Real.exp (a η) ≤
          ∑ η ∈ incompatNbr incompat Λ₀ γ, ‖z η‖ * Real.exp (a η) :=
        Finset.sum_le_sum_of_subset_of_nonneg hNbrSub fun _ _ _ => by positivity
      exact hLe.trans (hKP γ (hSub (hΓΛ hγ)))
    have hExpLe :
        Real.exp (∑ η ∈ Γ.biUnion (incompatNbr incompat Λ), ‖z η‖ * Real.exp (a η)) ≤
        ∏ γ ∈ Γ, Real.exp (a γ) := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hBiUnion.trans hSumA)
    rw [norm_mul, norm_prod, Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left (hSubRatio.trans hExpLe) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · rw [norm_zero]
    exact Finset.prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

private lemma polymerZ_empty_local {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat] (z : Poly → ℂ) :
    polymerZ incompat z ∅ = 1 := by
  have hFilt : (∅ : Finset Poly).powerset.filter (Compatible incompat) = {∅} := by
    ext Γ
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
      and_iff_left_iff_imp]
    intro hΓ; subst hΓ
    intro γ₁ h₁; exact (Finset.notMem_empty γ₁ h₁).elim
  rw [polymerZ, hFilt, Finset.sum_singleton, Finset.prod_empty]

private lemma polymerZ_recursion_local {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (Λ : Finset Poly) {γ : Poly} (hγ : γ ∈ Λ) :
    polymerZ incompat z Λ =
      polymerZ incompat z (Λ.erase γ) +
      z γ * polymerZ incompat z (Λ \ incompatNbr incompat Λ γ) := by
  unfold polymerZ
  set S := Λ.powerset.filter (Compatible incompat)
  set S₀ := S.filter (fun Γ => γ ∉ Γ)
  set S₁ := S.filter (fun Γ => γ ∈ Γ)
  have hSplit :
      ∑ Γ ∈ S, ∏ δ ∈ Γ, z δ =
        (∑ Γ ∈ S₁, ∏ δ ∈ Γ, z δ) + (∑ Γ ∈ S₀, ∏ δ ∈ Γ, z δ) := by
    simpa [S₀, S₁] using
      (Finset.sum_filter_add_sum_filter_not S (fun Γ : Finset Poly => γ ∈ Γ)
        (fun Γ => ∏ δ ∈ Γ, z δ)).symm
  have hS₀ : S₀ = (Λ.erase γ).powerset.filter (Compatible incompat) := by
    ext Γ
    simp only [S₀, S, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hSub, hComp⟩, hNot⟩
      exact ⟨Finset.subset_erase.mpr ⟨hSub, hNot⟩, hComp⟩
    · rintro ⟨hSub, hComp⟩
      rcases Finset.subset_erase.mp hSub with ⟨hSub', hNot⟩
      exact ⟨⟨hSub', hComp⟩, hNot⟩
  have hS₁ :
      ∑ Γ ∈ S₁, ∏ δ ∈ Γ, z δ =
        z γ * ∑ Γ' ∈ (Λ \ incompatNbr incompat Λ γ).powerset.filter (Compatible incompat),
          ∏ δ ∈ Γ', z δ := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun Γ _ => Γ.erase γ) ?_ ?_ ?_ ?_
    · intro Γ hΓ
      simp only [S₁, S, Finset.mem_filter, Finset.mem_powerset] at hΓ
      rcases hΓ with ⟨⟨hSub, hComp⟩, hMem⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro δ hδ
        rcases Finset.mem_erase.mp hδ with ⟨hNe, hδΓ⟩
        refine Finset.mem_sdiff.mpr ⟨hSub hδΓ, ?_⟩
        intro hInc
        exact hComp γ hMem δ hδΓ hNe.symm (Finset.mem_filter.mp hInc).2
      · intro δ₁ h₁ δ₂ h₂ hNe
        exact hComp δ₁ (Finset.mem_of_mem_erase h₁) δ₂ (Finset.mem_of_mem_erase h₂) hNe
    · intro Γ₁ h₁ Γ₂ h₂ hEq
      simp only [S₁, Finset.mem_filter] at h₁ h₂
      calc
        Γ₁ = insert γ (Γ₁.erase γ) := (Finset.insert_erase h₁.2).symm
        _ = insert γ (Γ₂.erase γ) := by rw [hEq]
        _ = Γ₂ := Finset.insert_erase h₂.2
    · intro Γ' hΓ'
      simp only [Finset.mem_filter, Finset.mem_powerset] at hΓ'
      rcases hΓ' with ⟨hSub, hComp⟩
      have hNotMem : γ ∉ Γ' := by
        intro hIn
        have hSdiff := hSub hIn
        simp only [Finset.mem_sdiff, incompatNbr, Finset.mem_filter] at hSdiff
        exact hSdiff.2 ⟨hγ, hRefl γ⟩
      refine ⟨insert γ Γ', ?_, Finset.erase_insert hNotMem⟩
      simp only [S₁, S, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self γ Γ'⟩
      · intro δ hδ
        rcases Finset.mem_insert.mp hδ with rfl | hδ'
        · exact hγ
        · exact (Finset.mem_sdiff.mp (hSub hδ')).1
      · intro δ₁ h₁ δ₂ h₂ hNe
        rcases Finset.mem_insert.mp h₁ with rfl | h₁'
        · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact (hNe rfl).elim
          · intro hInc
            have hSd := Finset.mem_sdiff.mp (hSub h₂')
            exact hSd.2 (Finset.mem_filter.mpr ⟨hSd.1, hInc⟩)
        · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · intro hInc
            have hSd := Finset.mem_sdiff.mp (hSub h₁')
            exact hSd.2 (Finset.mem_filter.mpr ⟨hSd.1, hSymm δ₁ δ₂ hInc⟩)
          · exact hComp δ₁ h₁' δ₂ h₂' hNe
    · intro Γ hΓ
      simp only [S₁, Finset.mem_filter] at hΓ
      exact (Finset.mul_prod_erase Γ z hΓ.2).symm
  rw [hSplit, hS₀, hS₁, add_comm]

private lemma polymerCorr_singleton_eq {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (Λ : Finset Poly) {γ : Poly} (hγ : γ ∈ Λ)
    (hZne : polymerZ incompat z Λ ≠ 0) :
    polymerCorr incompat z Λ {γ} =
      1 - polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ := by
  have hComp : Compatible incompat ({γ} : Finset Poly) := by
    intro a ha b hb hNe
    simp only [Finset.mem_singleton] at ha hb
    exact (hNe (ha.trans hb.symm)).elim
  have hSub : ({γ} : Finset Poly) ⊆ Λ := Finset.singleton_subset_iff.mpr hγ
  unfold polymerCorr
  simp only [hSub, hComp, and_self, ↓reduceIte, Finset.prod_singleton, incompatNbrSet_singleton]
  have hRec := polymerZ_recursion_local incompat hRefl hSymm z Λ hγ
  have hSubEq :
      z γ * polymerZ incompat z (Λ \ incompatNbr incompat Λ γ) =
        polymerZ incompat z Λ - polymerZ incompat z (Λ.erase γ) := by
    rw [hRec]; ring
  calc
    z γ * (polymerZ incompat z (Λ \ incompatNbr incompat Λ γ) / polymerZ incompat z Λ)
      = (z γ * polymerZ incompat z (Λ \ incompatNbr incompat Λ γ)) / polymerZ incompat z Λ := by
        ring
    _ = (polymerZ incompat z Λ - polymerZ incompat z (Λ.erase γ)) / polymerZ incompat z Λ := by
        rw [hSubEq]
    _ = 1 - polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ := by
        rw [sub_div, div_self hZne]

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ Y ∈ S.powerset, (-1 : ℂ) ^ Y.card = if S = ∅ then 1 else 0 := by
  have hEq :
      ∑ Y ∈ S.powerset, (-1 : ℂ) ^ Y.card =
        ∑ Y ∈ S.powerset, ∏ _x ∈ Y, (-1 : ℂ) := by
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.prod_const]
  rw [hEq, ← Finset.prod_one_add]
  simp only [add_neg_cancel, Finset.prod_const]
  by_cases hS : S = ∅
  · subst hS; simp
  · have hPos : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    simp [hS, zero_pow hPos]

/-- Exact Kirkwood-Salsburg inclusion-exclusion identity for `polymerZ`. -/
private lemma polymerZ_inclusion_exclusion {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (Λ Γ : Finset Poly) {γ₁ : Poly}
    (hγ₁ : γ₁ ∈ Γ) :
    polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ) =
      ∑ Y ∈ (incompatNbr incompat Λ γ₁ \ incompatNbrSet incompat Λ (Γ.erase γ₁)).powerset.filter
          (Compatible incompat),
        ((-1 : ℂ) ^ Y.card) * (∏ η ∈ Y, z η) *
          polymerZ incompat z (Λ \ incompatNbrSet incompat Λ (Γ.erase γ₁ ∪ Y)) := by
  set Γ' := Γ.erase γ₁
  set U := incompatNbr incompat Λ γ₁ \ incompatNbrSet incompat Λ Γ'
  set Λ' := Λ \ incompatNbrSet incompat Λ Γ'
  have hΓeq : Γ = insert γ₁ Γ' := (Finset.insert_erase hγ₁).symm
  have hSetEq : Λ \ incompatNbrSet incompat Λ Γ = Λ' \ U := by
    ext x
    simp only [Λ', U, incompatNbrSet, incompatNbr, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hxΛ, hxNot⟩
      refine ⟨⟨hxΛ, ?_⟩, ?_⟩
      · rintro ⟨_, γ, hγ', hInc⟩
        exact hxNot ⟨hxΛ, γ, Finset.mem_of_mem_erase hγ', hInc⟩
      · rintro ⟨⟨_, hInc⟩, _⟩
        exact hxNot ⟨hxΛ, γ₁, hγ₁, hInc⟩
    · rintro ⟨⟨hxΛ, hxNot'⟩, hxNotU⟩
      refine ⟨hxΛ, ?_⟩
      rintro ⟨_, γ, hγ, hInc⟩
      by_cases hEq : γ = γ₁
      · subst hEq
        exact hxNotU ⟨⟨hxΛ, hInc⟩, hxNot'⟩
      · exact hxNot' ⟨hxΛ, γ, Finset.mem_erase.mpr ⟨hEq, hγ⟩, hInc⟩
  have hLHS :
      polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ) =
        ∑ X ∈ Λ'.powerset.filter (Compatible incompat),
          (if X ∩ U = ∅ then (1 : ℂ) else 0) * ∏ x ∈ X, z x := by
    rw [hSetEq, polymerZ]
    have hFiltEq :
        (Λ' \ U).powerset.filter (Compatible incompat) =
        (Λ'.powerset.filter (Compatible incompat)).filter (fun X => X ∩ U = ∅) := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff,
        Finset.disjoint_iff_inter_eq_empty]
      tauto
    rw [hFiltEq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ => ?_
    split_ifs <;> simp
  rw [hLHS]
  have hIE :
      ∑ X ∈ Λ'.powerset.filter (Compatible incompat),
          (if X ∩ U = ∅ then (1 : ℂ) else 0) * ∏ x ∈ X, z x =
        ∑ X ∈ Λ'.powerset.filter (Compatible incompat),
          ∑ Y ∈ (X ∩ U).powerset, ((-1 : ℂ) ^ Y.card) * ∏ x ∈ X, z x := by
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← sum_powerset_neg_one_pow (X ∩ U), Finset.sum_mul]
  rw [hIE]
  have hSwap :
      ∑ X ∈ Λ'.powerset.filter (Compatible incompat),
          ∑ Y ∈ (X ∩ U).powerset, ((-1 : ℂ) ^ Y.card) * ∏ x ∈ X, z x =
        ∑ Y ∈ U.powerset.filter (Compatible incompat),
          ∑ X ∈ (Λ'.powerset.filter (Compatible incompat)).filter (fun X => Y ⊆ X),
            ((-1 : ℂ) ^ Y.card) * ∏ x ∈ X, z x := by
    calc
      ∑ X ∈ Λ'.powerset.filter (Compatible incompat),
          ∑ Y ∈ (X ∩ U).powerset, ((-1 : ℂ) ^ Y.card) * ∏ x ∈ X, z x
        = ∑ X ∈ Λ'.powerset.filter (Compatible incompat),
            ∑ Y ∈ U.powerset.filter (Compatible incompat),
              if Y ⊆ X then ((-1 : ℂ) ^ Y.card) * ∏ x ∈ X, z x else 0 := by
          refine Finset.sum_congr rfl fun X hX => ?_
          have hCompX : Compatible incompat X := (Finset.mem_filter.mp hX).2
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext Y
          simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
          constructor
          · intro ⟨hYX, hYU⟩
            refine ⟨⟨hYU, fun a ha b hb hNe => hCompX a (hYX ha) b (hYX hb) hNe⟩, hYX⟩
          · rintro ⟨⟨hYU, _⟩, hYX⟩
            exact ⟨hYX, hYU⟩
      _ = ∑ Y ∈ U.powerset.filter (Compatible incompat),
            ∑ X ∈ Λ'.powerset.filter (Compatible incompat),
              if Y ⊆ X then ((-1 : ℂ) ^ Y.card) * ∏ x ∈ X, z x else 0 := Finset.sum_comm
      _ = ∑ Y ∈ U.powerset.filter (Compatible incompat),
            ∑ X ∈ (Λ'.powerset.filter (Compatible incompat)).filter (fun X => Y ⊆ X),
              ((-1 : ℂ) ^ Y.card) * ∏ x ∈ X, z x := by
          refine Finset.sum_congr rfl fun Y _ => ?_
          exact (Finset.sum_filter (s := Λ'.powerset.filter (Compatible incompat))
            (p := fun X => Y ⊆ X) (f := fun X => ((-1 : ℂ) ^ Y.card) * ∏ x ∈ X, z x)).symm
  rw [hSwap]
  refine Finset.sum_congr rfl fun Y hY => ?_
  have hYU : Y ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
  have hCompY : Compatible incompat Y := (Finset.mem_filter.mp hY).2
  have hYsubΛ' : Y ⊆ Λ' := by
    intro η hη
    have hηU := hYU hη
    rcases Finset.mem_sdiff.mp hηU with ⟨hηNbr, hηNot'⟩
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hηNbr).1, hηNot'⟩
  unfold polymerZ
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun X _ => X \ Y) ?_ ?_ ?_ ?_
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_powerset] at hX
    rcases hX with ⟨⟨hXΛ', hCompX⟩, hYX⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxNotY⟩
      rcases Finset.mem_sdiff.mp (hXΛ' hxX) with ⟨hxΛ, hxNotΓ'⟩
      refine Finset.mem_sdiff.mpr ⟨hxΛ, ?_⟩
      rw [incompatNbrSet_union, Finset.mem_union]
      rintro (hInΓ' | hInY)
      · exact hxNotΓ' hInΓ'
      · rcases (Finset.mem_filter.mp hInY).2 with ⟨η, hηY, hInc⟩
        have hNe : η ≠ x := by rintro rfl; exact hxNotY hηY
        exact hCompX η (hYX hηY) x hxX hNe hInc
    · intro a ha b hb hNe
      exact hCompX a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hNe
  · intro X₁ h₁ X₂ h₂ hEq
    have hYX₁ : Y ⊆ X₁ := (Finset.mem_filter.mp h₁).2
    have hYX₂ : Y ⊆ X₂ := (Finset.mem_filter.mp h₂).2
    calc
      X₁ = (X₁ \ Y) ∪ Y := (Finset.sdiff_union_of_subset hYX₁).symm
      _ = (X₂ \ Y) ∪ Y := by rw [hEq]
      _ = X₂ := Finset.sdiff_union_of_subset hYX₂
  · intro X' hX'
    simp only [Finset.mem_filter, Finset.mem_powerset] at hX'
    rcases hX' with ⟨hX'sub, hCompX'⟩
    have hDisj : Disjoint X' Y := by
      rw [Finset.disjoint_left]
      intro x hxX' hxY
      have hSd := Finset.mem_sdiff.mp (hX'sub hxX')
      apply hSd.2
      rw [incompatNbrSet_union, Finset.mem_union]
      exact Or.inr (Finset.mem_filter.mpr ⟨hSd.1, x, hxY, hRefl x⟩)
    refine ⟨X' ∪ Y, ?_, Finset.union_sdiff_cancel_right hDisj⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨?_, ?_⟩, Finset.subset_union_right⟩
    · refine Finset.union_subset ?_ hYsubΛ'
      intro x hxX'
      have hSd := Finset.mem_sdiff.mp (hX'sub hxX')
      refine Finset.mem_sdiff.mpr ⟨hSd.1, ?_⟩
      intro hInΓ'
      apply hSd.2
      rw [incompatNbrSet_union, Finset.mem_union]
      exact Or.inl hInΓ'
    · intro a ha b hb hNe
      rcases Finset.mem_union.mp ha with ha' | haY
      · rcases Finset.mem_union.mp hb with hb' | hbY
        · exact hCompX' a ha' b hb' hNe
        · intro hInc
          have hSd := Finset.mem_sdiff.mp (hX'sub ha')
          apply hSd.2
          rw [incompatNbrSet_union, Finset.mem_union]
          exact Or.inr (Finset.mem_filter.mpr ⟨hSd.1, b, hbY, hSymm a b hInc⟩)
      · rcases Finset.mem_union.mp hb with hb' | hbY
        · intro hInc
          have hSd := Finset.mem_sdiff.mp (hX'sub hb')
          apply hSd.2
          rw [incompatNbrSet_union, Finset.mem_union]
          exact Or.inr (Finset.mem_filter.mpr ⟨hSd.1, a, haY, hInc⟩)
        · exact hCompY a haY b hbY hNe
  · intro X hX
    have hYX : Y ⊆ X := (Finset.mem_filter.mp hX).2
    have hProd : ∏ x ∈ X, z x = (∏ η ∈ Y, z η) * ∏ x ∈ X \ Y, z x := by
      have hUeq : Y ∪ (X \ Y) = X := Finset.union_sdiff_of_subset hYX
      conv_lhs => rw [← hUeq]
      rw [Finset.prod_union Finset.disjoint_sdiff]
    rw [hProd]; ring

/-- Exact Kirkwood-Salsburg equation for the multi-polymer correlation function `polymerCorr`. -/
private lemma polymerCorr_ks_eq {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (Λ Γ : Finset Poly) {γ₁ : Poly}
    (hΓΛ : Γ ⊆ Λ) (hComp : Compatible incompat Γ) (hγ₁ : γ₁ ∈ Γ) :
    (1 + z γ₁) * polymerCorr incompat z Λ Γ =
      z γ₁ * (polymerCorr incompat z Λ (Γ.erase γ₁) +
        ∑ Y ∈ (((incompatNbr incompat Λ γ₁ \ incompatNbrSet incompat Λ (Γ.erase γ₁)).erase γ₁).powerset.filter
            (Compatible incompat)).filter Finset.Nonempty,
          ((-1 : ℂ) ^ Y.card) * polymerCorr incompat z Λ (Γ.erase γ₁ ∪ Y)) := by
  set Γ' := Γ.erase γ₁
  set U := incompatNbr incompat Λ γ₁ \ incompatNbrSet incompat Λ Γ'
  have hIE := polymerZ_inclusion_exclusion incompat hRefl hSymm z Λ Γ hγ₁
  have hγ₁U : γ₁ ∈ U := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hΓΛ hγ₁, hRefl γ₁⟩, ?_⟩
    rintro hIn
    rcases (Finset.mem_filter.mp hIn).2 with ⟨γ, hγ', hInc⟩
    exact hComp γ (Finset.mem_of_mem_erase hγ') γ₁ hγ₁ (Finset.mem_erase.mp hγ').1 hInc
  set All := U.powerset.filter (Compatible incompat)
  set Rem := ((U.erase γ₁).powerset.filter (Compatible incompat)).filter Finset.Nonempty
  have hEmptyMem : (∅ : Finset Poly) ∈ All := by
    simp only [All, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, fun a ha => (Finset.notMem_empty a ha).elim⟩
  have hSingMem : ({γ₁} : Finset Poly) ∈ All := by
    simp only [All, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.singleton_subset_iff.mpr hγ₁U, fun a ha b hb hNe => ?_⟩
    simp only [Finset.mem_singleton] at ha hb
    exact (hNe (ha.trans hb.symm)).elim
  have hSingNeEmpty : ({γ₁} : Finset Poly) ≠ ∅ := Finset.singleton_ne_empty γ₁
  have hAllEq : All = insert ∅ (insert {γ₁} Rem) := by
    ext Y
    simp only [All, Rem, Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hYU, hCompY⟩
      by_cases hE : Y = ∅
      · exact Or.inl hE
      · right
        by_cases hIn : γ₁ ∈ Y
        · left
          ext η
          simp only [Finset.mem_singleton]
          constructor
          · intro hη
            by_contra hNe
            have hηU := hYU hη
            have hInc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hηU).1).2
            exact hCompY γ₁ hIn η hη (Ne.symm hNe) hInc
          · rintro rfl; exact hIn
        · right
          refine ⟨⟨Finset.subset_erase.mpr ⟨hYU, hIn⟩, hCompY⟩,
            Finset.nonempty_iff_ne_empty.mpr hE⟩
    · rintro (rfl | rfl | ⟨⟨hYUe, hCompY⟩, _⟩)
      · exact ⟨Finset.empty_subset _, fun a ha => (Finset.notMem_empty a ha).elim⟩
      · exact ⟨Finset.singleton_subset_iff.mpr hγ₁U, fun a ha b hb hNe => by
          simp only [Finset.mem_singleton] at ha hb
          exact (hNe (ha.trans hb.symm)).elim⟩
      · exact ⟨hYUe.trans (Finset.erase_subset _ _), hCompY⟩
  have hNotRemEmpty : (∅ : Finset Poly) ∉ Rem := by
    simp [Rem]
  have hNotRemSing : ({γ₁} : Finset Poly) ∉ Rem := by
    simp [Rem]
  have hNotIn2 : (∅ : Finset Poly) ∉ insert ({γ₁} : Finset Poly) Rem := by
    simp [hSingNeEmpty.symm, hNotRemEmpty]
  rw [hAllEq, Finset.sum_insert hNotIn2, Finset.sum_insert hNotRemSing] at hIE
  have hUnionSing : Γ.erase γ₁ ∪ {γ₁} = Γ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (⟨_, hx⟩ | rfl)
      · exact hx
      · exact hγ₁
    · intro hx
      by_cases hEq : x = γ₁
      · exact Or.inr hEq
      · exact Or.inl ⟨hEq, hx⟩
  simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul, Finset.union_empty,
    Finset.card_singleton, pow_one, Finset.prod_singleton, hUnionSing] at hIE
  have hMove :
      (1 + z γ₁) * polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ) =
        polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ') +
        ∑ Y ∈ Rem, ((-1 : ℂ) ^ Y.card) * (∏ η ∈ Y, z η) *
          polymerZ incompat z (Λ \ incompatNbrSet incompat Λ (Γ' ∪ Y)) := by
    linear_combination hIE
  have hCompΓ' : Compatible incompat Γ' :=
    fun a ha b hb hNe => hComp a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hNe
  have hΓ'Λ : Γ' ⊆ Λ := (Finset.erase_subset _ _).trans hΓΛ
  have hProdΓ : ∏ γ ∈ Γ, z γ = z γ₁ * ∏ γ ∈ Γ', z γ := (Finset.mul_prod_erase Γ z hγ₁).symm
  have hCorrΓ : polymerCorr incompat z Λ Γ =
      (∏ γ ∈ Γ, z γ) * (polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ) / polymerZ incompat z Λ) := by
    unfold polymerCorr; simp only [hΓΛ, hComp, and_self, ↓reduceIte]
  have hCorrΓ' : polymerCorr incompat z Λ Γ' =
      (∏ γ ∈ Γ', z γ) * (polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ') / polymerZ incompat z Λ) := by
    unfold polymerCorr; simp only [hΓ'Λ, hCompΓ', and_self, ↓reduceIte]
  have hCorrY : ∀ Y ∈ Rem,
      polymerCorr incompat z Λ (Γ' ∪ Y) =
        (∏ γ ∈ Γ', z γ) * (∏ η ∈ Y, z η) *
          (polymerZ incompat z (Λ \ incompatNbrSet incompat Λ (Γ' ∪ Y)) / polymerZ incompat z Λ) := by
    intro Y hY
    simp only [Rem, Finset.mem_filter, Finset.mem_powerset] at hY
    rcases hY with ⟨⟨hYsub, hCompY⟩, _⟩
    have hYU : Y ⊆ U := hYsub.trans (Finset.erase_subset _ _)
    have hYΛ : Y ⊆ Λ := fun η hη => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hYU hη)).1).1
    have hNoInc : ∀ γ ∈ Γ', ∀ η ∈ Y, ¬ incompat γ η := by
      intro γ hγ' η hη hInc
      have hNot := (Finset.mem_sdiff.mp (hYU hη)).2
      exact hNot (Finset.mem_filter.mpr ⟨hYΛ hη, γ, hγ', hInc⟩)
    have hDisj : Disjoint Γ' Y := by
      rw [Finset.disjoint_left]
      intro γ hγ' hγY
      exact hNoInc γ hγ' γ hγY (hRefl γ)
    have hCompU : Compatible incompat (Γ' ∪ Y) := by
      intro a ha b hb hNe
      rcases Finset.mem_union.mp ha with ha' | haY
      · rcases Finset.mem_union.mp hb with hb' | hbY
        · exact hCompΓ' a ha' b hb' hNe
        · exact hNoInc a ha' b hbY
      · rcases Finset.mem_union.mp hb with hb' | hbY
        · intro hInc; exact hNoInc b hb' a haY (hSymm a b hInc)
        · exact hCompY a haY b hbY hNe
    have hUsub : Γ' ∪ Y ⊆ Λ := Finset.union_subset hΓ'Λ hYΛ
    unfold polymerCorr
    simp only [hUsub, hCompU, and_self, ↓reduceIte, Finset.prod_union hDisj]
  rw [hCorrΓ, hCorrΓ', hProdΓ]
  calc
    (1 + z γ₁) * (z γ₁ * (∏ γ ∈ Γ', z γ) *
        (polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ) / polymerZ incompat z Λ))
      = z γ₁ * ((∏ γ ∈ Γ', z γ) / polymerZ incompat z Λ) *
          ((1 + z γ₁) * polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ)) := by ring
    _ = z γ₁ * ((∏ γ ∈ Γ', z γ) / polymerZ incompat z Λ) *
          (polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ') +
            ∑ Y ∈ Rem, ((-1 : ℂ) ^ Y.card) * (∏ η ∈ Y, z η) *
              polymerZ incompat z (Λ \ incompatNbrSet incompat Λ (Γ' ∪ Y))) := by rw [hMove]
    _ = z γ₁ * ((∏ γ ∈ Γ', z γ) *
            (polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ') / polymerZ incompat z Λ) +
          ∑ Y ∈ Rem, ((-1 : ℂ) ^ Y.card) *
            ((∏ γ ∈ Γ', z γ) * (∏ η ∈ Y, z η) *
              (polymerZ incompat z (Λ \ incompatNbrSet incompat Λ (Γ' ∪ Y)) /
                polymerZ incompat z Λ))) := by
        rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun Y _ => ?_; ring
    _ = z γ₁ * ((∏ γ ∈ Γ', z γ) *
            (polymerZ incompat z (Λ \ incompatNbrSet incompat Λ Γ') / polymerZ incompat z Λ) +
          ∑ Y ∈ Rem, ((-1 : ℂ) ^ Y.card) * polymerCorr incompat z Λ (Γ' ∪ Y)) := by
        congr 2
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [hCorrY Y hY]

private lemma polymerCorr_diff_ks_eq {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) {Λ₁ Λ₂ : Finset Poly} (hSub : Λ₂ ⊆ Λ₁)
    {Γ : Finset Poly} {γ₁ : Poly}
    (hΓ₂ : Γ ⊆ Λ₂) (hComp : Compatible incompat Γ) (hγ₁ : γ₁ ∈ Γ) :
    (1 + z γ₁) * (polymerCorr incompat z Λ₁ Γ - polymerCorr incompat z Λ₂ Γ) =
      z γ₁ * ((polymerCorr incompat z Λ₁ (Γ.erase γ₁) - polymerCorr incompat z Λ₂ (Γ.erase γ₁)) +
        ∑ Y ∈ (((incompatNbr incompat Λ₁ γ₁ \ incompatNbrSet incompat Λ₁ (Γ.erase γ₁)).erase γ₁).powerset.filter
            (Compatible incompat)).filter Finset.Nonempty,
          ((-1 : ℂ) ^ Y.card) *
            (polymerCorr incompat z Λ₁ (Γ.erase γ₁ ∪ Y) - polymerCorr incompat z Λ₂ (Γ.erase γ₁ ∪ Y))) := by
  set Γ' := Γ.erase γ₁
  set U₁ := incompatNbr incompat Λ₁ γ₁ \ incompatNbrSet incompat Λ₁ Γ'
  set U₂ := incompatNbr incompat Λ₂ γ₁ \ incompatNbrSet incompat Λ₂ Γ'
  have hKS₁ := polymerCorr_ks_eq incompat hRefl hSymm z Λ₁ Γ (hΓ₂.trans hSub) hComp hγ₁
  have hKS₂ := polymerCorr_ks_eq incompat hRefl hSymm z Λ₂ Γ hΓ₂ hComp hγ₁
  set Rem₁ := ((U₁.erase γ₁).powerset.filter (Compatible incompat)).filter Finset.Nonempty
  set Rem₂ := ((U₂.erase γ₁).powerset.filter (Compatible incompat)).filter Finset.Nonempty
  have hU₂Sub : U₂.erase γ₁ ⊆ U₁.erase γ₁ := by
    intro η hη
    rcases Finset.mem_erase.mp hη with ⟨hNe, hηU₂⟩
    rcases Finset.mem_sdiff.mp hηU₂ with ⟨hNbr₂, hNot₂⟩
    rcases Finset.mem_filter.mp hNbr₂ with ⟨hηΛ₂, hInc⟩
    refine Finset.mem_erase.mpr ⟨hNe, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hSub hηΛ₂, hInc⟩, ?_⟩⟩
    intro hIn₁
    rcases (Finset.mem_filter.mp hIn₁).2 with ⟨γ, hγ', hIncγ⟩
    exact hNot₂ (Finset.mem_filter.mpr ⟨hηΛ₂, γ, hγ', hIncγ⟩)
  have hRemSub : Rem₂ ⊆ Rem₁ := by
    intro Y hY
    simp only [Rem₁, Rem₂, Finset.mem_filter, Finset.mem_powerset] at hY ⊢
    exact ⟨⟨hY.1.1.trans hU₂Sub, hY.1.2⟩, hY.2⟩
  have hZeroOutside : ∀ Y ∈ Rem₁, Y ∉ Rem₂ → polymerCorr incompat z Λ₂ (Γ' ∪ Y) = 0 := by
    intro Y hY₁ hNot₂
    simp only [Rem₁, Finset.mem_filter, Finset.mem_powerset] at hY₁
    have hNotSubΛ₂ : ¬ (Γ' ∪ Y ⊆ Λ₂) := by
      intro hUnionSub
      apply hNot₂
      simp only [Rem₂, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨?_, hY₁.1.2⟩, hY₁.2⟩
      intro η hηY
      have hηU₁e := hY₁.1.1 hηY
      rcases Finset.mem_erase.mp hηU₁e with ⟨hNe, hηU₁⟩
      rcases Finset.mem_sdiff.mp hηU₁ with ⟨hNbr₁, hNot₁⟩
      have hηΛ₂ : η ∈ Λ₂ := hUnionSub (Finset.mem_union_right _ hηY)
      refine Finset.mem_erase.mpr ⟨hNe, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hηΛ₂, (Finset.mem_filter.mp hNbr₁).2⟩, ?_⟩⟩
      intro hIn₂
      rcases (Finset.mem_filter.mp hIn₂).2 with ⟨γ, hγ', hIncγ⟩
      exact hNot₁ (Finset.mem_filter.mpr ⟨hSub hηΛ₂, γ, hγ', hIncγ⟩)
    have hNotCond : ¬ (Γ' ∪ Y ⊆ Λ₂ ∧ Compatible incompat (Γ' ∪ Y)) := fun h => hNotSubΛ₂ h.1
    unfold polymerCorr
    simp only [hNotCond, ↓reduceIte]
  have hSum₂Eq :
      ∑ Y ∈ Rem₂, ((-1 : ℂ) ^ Y.card) * polymerCorr incompat z Λ₂ (Γ' ∪ Y) =
      ∑ Y ∈ Rem₁, ((-1 : ℂ) ^ Y.card) * polymerCorr incompat z Λ₂ (Γ' ∪ Y) := by
    refine Finset.sum_subset hRemSub fun Y hY₁ hNot₂ => ?_
    rw [hZeroOutside Y hY₁ hNot₂, mul_zero]
  change (1 + z γ₁) * polymerCorr incompat z Λ₂ Γ =
      z γ₁ * (polymerCorr incompat z Λ₂ Γ' +
        ∑ Y ∈ Rem₂, ((-1 : ℂ) ^ Y.card) * polymerCorr incompat z Λ₂ (Γ' ∪ Y)) at hKS₂
  rw [hSum₂Eq] at hKS₂
  calc
    (1 + z γ₁) * (polymerCorr incompat z Λ₁ Γ - polymerCorr incompat z Λ₂ Γ)
      = (1 + z γ₁) * polymerCorr incompat z Λ₁ Γ - (1 + z γ₁) * polymerCorr incompat z Λ₂ Γ := by
        ring
    _ = z γ₁ * (polymerCorr incompat z Λ₁ Γ' +
          ∑ Y ∈ Rem₁, ((-1 : ℂ) ^ Y.card) * polymerCorr incompat z Λ₁ (Γ' ∪ Y)) -
        z γ₁ * (polymerCorr incompat z Λ₂ Γ' +
          ∑ Y ∈ Rem₁, ((-1 : ℂ) ^ Y.card) * polymerCorr incompat z Λ₂ (Γ' ∪ Y)) := by
        rw [hKS₁, hKS₂]
    _ = z γ₁ * ((polymerCorr incompat z Λ₁ Γ' - polymerCorr incompat z Λ₂ Γ') +
          ∑ Y ∈ Rem₁, ((-1 : ℂ) ^ Y.card) *
            (polymerCorr incompat z Λ₁ (Γ' ∪ Y) - polymerCorr incompat z Λ₂ (Γ' ∪ Y))) := by
        rw [← mul_sub]
        congr 1
        have hSubSum :
            (∑ Y ∈ Rem₁, ((-1 : ℂ) ^ Y.card) * polymerCorr incompat z Λ₁ (Γ' ∪ Y)) -
            (∑ Y ∈ Rem₁, ((-1 : ℂ) ^ Y.card) * polymerCorr incompat z Λ₂ (Γ' ∪ Y)) =
            ∑ Y ∈ Rem₁, ((-1 : ℂ) ^ Y.card) *
              (polymerCorr incompat z Λ₁ (Γ' ∪ Y) - polymerCorr incompat z Λ₂ (Γ' ∪ Y)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun Y _ => by ring
        linear_combination hSubSum

private lemma exp_neg_lt_norm_one_add {w : ℂ} {a d δ : ℝ}
    (hw : w ≠ 0) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (hBound : ‖w‖ * Real.exp (a + δ * d) ≤ a) :
    Real.exp (-(‖w‖ * Real.exp (a + δ * d))) < ‖(1 : ℂ) + w‖ := by
  set t : ℝ := ‖w‖ * Real.exp (a + δ * d)
  have htPos : 0 < t := mul_pos (norm_pos_iff.mpr hw) (Real.exp_pos _)
  have htLe : t ≤ a + δ * d := hBound.trans (le_add_of_nonneg_right (mul_nonneg hδ hd))
  have hNormW : ‖w‖ ≤ t * Real.exp (-t) := by
    have hExpLe : Real.exp t ≤ Real.exp (a + δ * d) := Real.exp_le_exp.mpr htLe
    have hMul := mul_le_mul_of_nonneg_left hExpLe (norm_nonneg w)
    have h1 : ‖w‖ * Real.exp t ≤ t := hMul
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t)).le
    have hCancel : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      ‖w‖ = ‖w‖ * (Real.exp t * Real.exp (-t)) := by rw [hCancel, mul_one]
      _ = (‖w‖ * Real.exp t) * Real.exp (-t) := by ring
      _ ≤ t * Real.exp (-t) := h2
  have hStrict : t + 1 < Real.exp t := Real.add_one_lt_exp htPos.ne'
  have hExpLt : Real.exp (-t) < 1 - t * Real.exp (-t) := by
    have hMul := mul_lt_mul_of_pos_right hStrict (Real.exp_pos (-t))
    have hCancel : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hTri : 1 - ‖w‖ ≤ ‖(1 : ℂ) + w‖ := by
    have h1 : (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    have h2 : ‖(1 : ℂ)‖ = ‖((1 : ℂ) + w) - w‖ := by ring_nf
    have h3 : ‖((1 : ℂ) + w) - w‖ ≤ ‖(1 : ℂ) + w‖ + ‖w‖ := norm_sub_le _ _
    linarith
  linarith

private lemma polymerCorr_diff_potential_bound {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (a diam : Poly → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (Λ₀ : Finset Poly) (hDiam : ∀ γ ∈ Λ₀, 0 ≤ diam γ)
    (hSKP : StrengthenedKoteckyPreissCond incompat z a diam δ Λ₀)
    {Λ₁ Λ₂ : Finset Poly} (hSub₂₁ : Λ₂ ⊆ Λ₁) (hSub₁₀ : Λ₁ ⊆ Λ₀)
    (φ : Poly → ℝ)
    (hφNonneg : ∀ γ ∈ Λ₁, 0 ≤ φ γ)
    (hφZero : ∀ γ ∈ Λ₁ \ Λ₂, φ γ = 0)
    (hφLip : ∀ γ ∈ Λ₁, ∀ step ∈ incompatNbr incompat Λ₁ γ, φ γ ≤ φ step + diam step) :
    ∀ Γ : Finset Poly, (hΓ : Γ.Nonempty) → Γ ⊆ Λ₁ → Compatible incompat Γ →
      ‖polymerCorr incompat z Λ₁ Γ - polymerCorr incompat z Λ₂ Γ‖ ≤
        (∏ γ ∈ Γ, ‖z γ‖ * Real.exp (a γ)) * Real.exp (-δ * Γ.inf' hΓ φ) := by
  have hKP := strengthened_kp_to_kp incompat z a diam hδ Λ₀ hDiam hSKP
  have hSKP₁ := strengthened_kp_subset incompat z a diam δ hSub₁₀ hSKP
  have hZ₁ : polymerZ incompat z Λ₁ ≠ 0 :=
    (thm_kotecky_preiss_abstract_polymer_cluster_expansion incompat hRefl hSymm z a Λ₀ hKP Λ₁ hSub₁₀).1
  have hZ₂ : polymerZ incompat z Λ₂ ≠ 0 :=
    (thm_kotecky_preiss_abstract_polymer_cluster_expansion incompat hRefl hSymm z a Λ₀ hKP Λ₂
      (hSub₂₁.trans hSub₁₀)).1
  let c : Poly → ℝ := fun γ => ‖z γ‖ * Real.exp (a γ)
  let cδ : Poly → ℝ := fun γ => ‖z γ‖ * Real.exp (a γ + δ * diam γ)
  let Spos : Finset (Finset Poly) :=
    (Λ₁.powerset.filter (Compatible incompat)).filter (fun Γ => Γ.Nonempty ∧ ∀ γ ∈ Γ, z γ ≠ 0)
  let ratio : Finset Poly → ℝ := fun Γ =>
    if hΓ : Γ.Nonempty then
      ‖polymerCorr incompat z Λ₁ Γ - polymerCorr incompat z Λ₂ Γ‖ /
        ((∏ γ ∈ Γ, c γ) * Real.exp (-δ * Γ.inf' hΓ φ))
    else 0
  have hDenomPos : ∀ Γ ∈ Spos, (hΓ : Γ.Nonempty) →
      0 < (∏ γ ∈ Γ, c γ) * Real.exp (-δ * Γ.inf' hΓ φ) := by
    intro Γ hΓS hΓ
    have hNz : ∀ γ ∈ Γ, z γ ≠ 0 := (Finset.mem_filter.mp hΓS).2.2
    refine mul_pos (Finset.prod_pos fun γ hγ => ?_) (Real.exp_pos _)
    exact mul_pos (norm_pos_iff.mpr (hNz γ hγ)) (Real.exp_pos _)
  have hAllPosLeOne : ∀ Γ ∈ Spos, ratio Γ ≤ 1 := by
    by_cases hNonempty : Spos.Nonempty
    · rcases Finset.exists_max_image Spos ratio hNonempty with ⟨Γstar, hStarMem, hStarMax⟩
      suffices hMle : ratio Γstar ≤ 1 from fun Γ hΓ => (hStarMax Γ hΓ).trans hMle
      by_contra hGt
      push Not at hGt
      set M : ℝ := ratio Γstar
      have hMpos : 0 < M := by linarith
      have hStarInfo := Finset.mem_filter.mp hStarMem
      have hStarSub : Γstar ⊆ Λ₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hStarInfo.1).1
      have hStarComp : Compatible incompat Γstar := (Finset.mem_filter.mp hStarInfo.1).2
      have hStarNE : Γstar.Nonempty := hStarInfo.2.1
      have hStarNz : ∀ γ ∈ Γstar, z γ ≠ 0 := hStarInfo.2.2
      have hDenStarPos := hDenomPos Γstar hStarMem hStarNE
      have hDiffStarEq :
          ‖polymerCorr incompat z Λ₁ Γstar - polymerCorr incompat z Λ₂ Γstar‖ =
            M * ((∏ γ ∈ Γstar, c γ) * Real.exp (-δ * Γstar.inf' hStarNE φ)) := by
        have hMdef : M = ‖polymerCorr incompat z Λ₁ Γstar - polymerCorr incompat z Λ₂ Γstar‖ /
            ((∏ γ ∈ Γstar, c γ) * Real.exp (-δ * Γstar.inf' hStarNE φ)) := by
          simp only [M, ratio, hStarNE, ↓reduceDIte]
        rw [hMdef, div_mul_cancel₀ _ hDenStarPos.ne']
      have hDiffStarPos : 0 < ‖polymerCorr incompat z Λ₁ Γstar - polymerCorr incompat z Λ₂ Γstar‖ := by
        rw [hDiffStarEq]; exact mul_pos hMpos hDenStarPos
      by_cases hSub₂ : Γstar ⊆ Λ₂
      · rcases Finset.exists_mem_eq_inf' hStarNE φ with ⟨γ₁, hγ₁Star, hφMin⟩
        let Γ' := Γstar.erase γ₁
        let U₁ := incompatNbr incompat Λ₁ γ₁ \ incompatNbrSet incompat Λ₁ Γ'
        set Rem₁ := ((U₁.erase γ₁).powerset.filter (Compatible incompat)).filter Finset.Nonempty
        have hKS := polymerCorr_diff_ks_eq incompat hRefl hSymm z hSub₂₁
          hSub₂ hStarComp hγ₁Star
        have hBoundAny : ∀ (Δ : Finset Poly) (hΔ : Δ.Nonempty),
            Δ ⊆ Λ₁ → Compatible incompat Δ →
            ‖polymerCorr incompat z Λ₁ Δ - polymerCorr incompat z Λ₂ Δ‖ ≤
              M * ((∏ γ ∈ Δ, c γ) * Real.exp (-δ * Δ.inf' hΔ φ)) := by
          intro Δ hΔ hΔSub hΔComp
          by_cases hNz : ∀ γ ∈ Δ, z γ ≠ 0
          · have hΔS : Δ ∈ Spos := by
              simp only [Spos, Finset.mem_filter, Finset.mem_powerset]
              exact ⟨⟨hΔSub, hΔComp⟩, hΔ, hNz⟩
            have hLe := hStarMax Δ hΔS
            simp only [ratio, hΔ, ↓reduceDIte] at hLe
            exact (div_le_iff₀ (hDenomPos Δ hΔS hΔ)).mp hLe
          · push Not at hNz
            rcases hNz with ⟨γ₀, hγ₀Δ, hZero⟩
            have hProd0 : ∏ γ ∈ Δ, z γ = 0 := Finset.prod_eq_zero hγ₀Δ hZero
            have hC1 : polymerCorr incompat z Λ₁ Δ = 0 := by
              unfold polymerCorr; split_ifs <;> simp [hProd0]
            have hC2 : polymerCorr incompat z Λ₂ Δ = 0 := by
              unfold polymerCorr; split_ifs <;> simp [hProd0]
            rw [hC1, hC2, sub_self, norm_zero]
            exact mul_nonneg hMpos.le
              (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le)
        have hBoundΓ' :
            ‖polymerCorr incompat z Λ₁ Γ' - polymerCorr incompat z Λ₂ Γ'‖ ≤
              M * ((∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁)) := by
          by_cases hΓ'NE : Γ'.Nonempty
          · have hΓ'Sub : Γ' ⊆ Λ₁ := (Finset.erase_subset _ _).trans hStarSub
            have hΓ'Comp : Compatible incompat Γ' :=
              fun a ha b hb hNe => hStarComp a (Finset.mem_of_mem_erase ha)
                b (Finset.mem_of_mem_erase hb) hNe
            have hB := hBoundAny Γ' hΓ'NE hΓ'Sub hΓ'Comp
            have hInfLe : φ γ₁ ≤ Γ'.inf' hΓ'NE φ := by
              rw [← hφMin]
              exact Finset.le_inf' hΓ'NE _ fun γ hγ =>
                Finset.inf'_le φ (Finset.mem_of_mem_erase hγ)
            have hExpLe : Real.exp (-δ * Γ'.inf' hΓ'NE φ) ≤ Real.exp (-δ * φ γ₁) :=
              Real.exp_le_exp.mpr (by nlinarith)
            refine hB.trans ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hExpLe (Finset.prod_nonneg fun _ _ => by positivity))
              hMpos.le
          · rw [Finset.not_nonempty_iff_eq_empty] at hΓ'NE
            rw [hΓ'NE]
            have hEmptyComp : Compatible incompat (∅ : Finset Poly) :=
              fun a ha => (Finset.notMem_empty a ha).elim
            have hC1 : polymerCorr incompat z Λ₁ ∅ = 1 := by
              unfold polymerCorr
              simp only [Finset.empty_subset, hEmptyComp, and_self, ↓reduceIte,
                Finset.prod_empty, incompatNbrSet_empty, Finset.sdiff_empty, div_self hZ₁, one_mul]
            have hC2 : polymerCorr incompat z Λ₂ ∅ = 1 := by
              unfold polymerCorr
              simp only [Finset.empty_subset, hEmptyComp, and_self, ↓reduceIte,
                Finset.prod_empty, incompatNbrSet_empty, Finset.sdiff_empty, div_self hZ₂, one_mul]
            rw [hC1, hC2, sub_self, norm_zero]
            exact mul_nonneg hMpos.le (mul_nonneg (by simp) (Real.exp_pos _).le)
        have hBoundY : ∀ Y ∈ Rem₁,
            ‖((-1 : ℂ) ^ Y.card) *
              (polymerCorr incompat z Λ₁ (Γ' ∪ Y) - polymerCorr incompat z Λ₂ (Γ' ∪ Y))‖ ≤
            M * ((∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁)) * (∏ η ∈ Y, cδ η) := by
          intro Y hY
          simp only [Rem₁, Finset.mem_filter, Finset.mem_powerset] at hY
          rcases hY with ⟨⟨hYsub, hCompY⟩, hYNE⟩
          have hYU : Y ⊆ U₁ := hYsub.trans (Finset.erase_subset _ _)
          have hYΛ₁ : Y ⊆ Λ₁ := fun η hη => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hYU hη)).1).1
          have hNoInc : ∀ γ ∈ Γ', ∀ η ∈ Y, ¬ incompat γ η := by
            intro γ hγ' η hη hInc
            exact (Finset.mem_sdiff.mp (hYU hη)).2 (Finset.mem_filter.mpr ⟨hYΛ₁ hη, γ, hγ', hInc⟩)
          have hDisj : Disjoint Γ' Y := by
            rw [Finset.disjoint_left]
            intro γ hγ' hγY
            exact hNoInc γ hγ' γ hγY (hRefl γ)
          have hCompU : Compatible incompat (Γ' ∪ Y) := by
            intro a ha b hb hNe
            rcases Finset.mem_union.mp ha with ha' | haY
            · rcases Finset.mem_union.mp hb with hb' | hbY
              · exact hStarComp a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hNe
              · exact hNoInc a ha' b hbY
            · rcases Finset.mem_union.mp hb with hb' | hbY
              · intro hInc; exact hNoInc b hb' a haY (hSymm a b hInc)
              · exact hCompY a haY b hbY hNe
          have hUNE : (Γ' ∪ Y).Nonempty := hYNE.mono Finset.subset_union_right
          have hUSub : Γ' ∪ Y ⊆ Λ₁ := Finset.union_subset ((Finset.erase_subset _ _).trans hStarSub) hYΛ₁
          have hB := hBoundAny (Γ' ∪ Y) hUNE hUSub hCompU
          have hPhiIneq : φ γ₁ ≤ (Γ' ∪ Y).inf' hUNE φ + ∑ η ∈ Y, diam η := by
            have hEach : ∀ x ∈ Γ' ∪ Y, φ γ₁ - ∑ η ∈ Y, diam η ≤ φ x := by
              intro x hx
              rcases Finset.mem_union.mp hx with hx' | hxY
              · have h1 : φ γ₁ ≤ φ x := by
                  rw [← hφMin]; exact Finset.inf'_le φ (Finset.mem_of_mem_erase hx')
                have h2 : 0 ≤ ∑ η ∈ Y, diam η :=
                  Finset.sum_nonneg fun η hη => hDiam η (hSub₁₀ (hYΛ₁ hη))
                linarith
              · have hStep : x ∈ incompatNbr incompat Λ₁ γ₁ := (Finset.mem_sdiff.mp (hYU hxY)).1
                have hLip := hφLip γ₁ (hStarSub hγ₁Star) x hStep
                have hSingle : diam x ≤ ∑ η ∈ Y, diam η :=
                  Finset.single_le_sum (fun η hη => hDiam η (hSub₁₀ (hYΛ₁ hη))) hxY
                linarith
            have hInf := Finset.le_inf' hUNE _ hEach
            linarith
          have hExpU : Real.exp (-δ * (Γ' ∪ Y).inf' hUNE φ) ≤
              Real.exp (-δ * φ γ₁) * ∏ η ∈ Y, Real.exp (δ * diam η) := by
            rw [← Real.exp_sum, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hMul : δ * φ γ₁ ≤ δ * ((Γ' ∪ Y).inf' hUNE φ + ∑ η ∈ Y, diam η) :=
              mul_le_mul_of_nonneg_left hPhiIneq hδ
            rw [mul_add, Finset.mul_sum] at hMul
            linarith
          have hNormSign : ‖(-1 : ℂ) ^ Y.card‖ = 1 := by simp
          rw [norm_mul, hNormSign, one_mul]
          refine hB.trans ?_
          rw [Finset.prod_union hDisj]
          have hProdCδ : (∏ η ∈ Y, c η) * (∏ η ∈ Y, Real.exp (δ * diam η)) = ∏ η ∈ Y, cδ η := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun η _ => ?_
            simp only [c, cδ, Real.exp_add]; ring
          calc
            M * (((∏ γ ∈ Γ', c γ) * ∏ η ∈ Y, c η) * Real.exp (-δ * (Γ' ∪ Y).inf' hUNE φ))
              ≤ M * (((∏ γ ∈ Γ', c γ) * ∏ η ∈ Y, c η) *
                  (Real.exp (-δ * φ γ₁) * ∏ η ∈ Y, Real.exp (δ * diam η))) := by
                gcongr
            _ = M * ((∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁)) *
                  ((∏ η ∈ Y, c η) * ∏ η ∈ Y, Real.exp (δ * diam η)) := by ring
            _ = M * ((∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁)) * ∏ η ∈ Y, cδ η := by rw [hProdCδ]
        have hSumY :
            1 + ∑ Y ∈ Rem₁, ∏ η ∈ Y, cδ η ≤ Real.exp (a γ₁ - cδ γ₁) := by
          have hSubPow : Rem₁ ⊆ (U₁.erase γ₁).powerset.erase ∅ := by
            intro Y hY
            simp only [Rem₁, Finset.mem_filter, Finset.mem_powerset] at hY
            exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hY.2,
              Finset.mem_powerset.mpr hY.1.1⟩
          have hLePow :
              1 + ∑ Y ∈ Rem₁, ∏ η ∈ Y, cδ η ≤ ∏ η ∈ U₁.erase γ₁, (1 + cδ η) := by
            have hEmptyIn : (∅ : Finset Poly) ∈ (U₁.erase γ₁).powerset :=
              Finset.mem_powerset.mpr (Finset.empty_subset _)
            have hSplit :
                ∑ Y ∈ (U₁.erase γ₁).powerset, ∏ η ∈ Y, cδ η =
                  1 + ∑ Y ∈ (U₁.erase γ₁).powerset.erase ∅, ∏ η ∈ Y, cδ η := by
              have h := (Finset.add_sum_erase ((U₁.erase γ₁).powerset)
                (fun Y => ∏ η ∈ Y, cδ η) hEmptyIn).symm
              simpa only [Finset.prod_empty] using h
            rw [Finset.prod_one_add, hSplit]
            refine add_le_add le_rfl ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg hSubPow fun Y _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity
          have hLeNbr : ∏ η ∈ U₁.erase γ₁, (1 + cδ η) ≤
              ∏ η ∈ (incompatNbr incompat Λ₁ γ₁).erase γ₁, (1 + cδ η) := by
            have hSubE : U₁.erase γ₁ ⊆ (incompatNbr incompat Λ₁ γ₁).erase γ₁ :=
              Finset.erase_subset_erase _ Finset.sdiff_subset
            refine finset_prod_le_prod_of_subset_of_one_le_real hSubE (fun η => 1 + cδ η)
              (fun _ _ => by positivity) fun η _ _ => ?_
            have : 0 ≤ cδ η := by positivity
            linarith
          have hLeExp :
              ∏ η ∈ (incompatNbr incompat Λ₁ γ₁).erase γ₁, (1 + cδ η) ≤
              Real.exp (∑ η ∈ (incompatNbr incompat Λ₁ γ₁).erase γ₁, cδ η) := by
            rw [Real.exp_sum]
            refine finset_prod_le_prod_real _ _ _ (fun _ _ => by positivity) fun η _ => ?_
            linarith [Real.add_one_le_exp (cδ η)]
          have hγ₁Nbr : γ₁ ∈ incompatNbr incompat Λ₁ γ₁ :=
            Finset.mem_filter.mpr ⟨hStarSub hγ₁Star, hRefl γ₁⟩
          have hKPγ₁ := hSKP₁ γ₁ (hStarSub hγ₁Star)
          have hEraseSum : ∑ η ∈ (incompatNbr incompat Λ₁ γ₁).erase γ₁, cδ η ≤ a γ₁ - cδ γ₁ := by
            have hAdd := Finset.add_sum_erase (incompatNbr incompat Λ₁ γ₁) cδ hγ₁Nbr
            linarith
          exact (hLePow.trans hLeNbr).trans (hLeExp.trans (Real.exp_le_exp.mpr hEraseSum))
        have hLHSBound :
            ‖(1 : ℂ) + z γ₁‖ * ‖polymerCorr incompat z Λ₁ Γstar - polymerCorr incompat z Λ₂ Γstar‖ ≤
              Real.exp (-cδ γ₁) *
                ‖polymerCorr incompat z Λ₁ Γstar - polymerCorr incompat z Λ₂ Γstar‖ := by
          rw [← norm_mul, hKS, norm_mul]
          have hInner :
              ‖(polymerCorr incompat z Λ₁ Γ' - polymerCorr incompat z Λ₂ Γ') +
                ∑ Y ∈ Rem₁, ((-1 : ℂ) ^ Y.card) *
                  (polymerCorr incompat z Λ₁ (Γ' ∪ Y) - polymerCorr incompat z Λ₂ (Γ' ∪ Y))‖ ≤
              M * ((∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁)) *
                (1 + ∑ Y ∈ Rem₁, ∏ η ∈ Y, cδ η) := by
            calc
              ‖(polymerCorr incompat z Λ₁ Γ' - polymerCorr incompat z Λ₂ Γ') +
                  ∑ Y ∈ Rem₁, ((-1 : ℂ) ^ Y.card) *
                    (polymerCorr incompat z Λ₁ (Γ' ∪ Y) - polymerCorr incompat z Λ₂ (Γ' ∪ Y))‖
                ≤ ‖polymerCorr incompat z Λ₁ Γ' - polymerCorr incompat z Λ₂ Γ'‖ +
                    ∑ Y ∈ Rem₁, ‖((-1 : ℂ) ^ Y.card) *
                      (polymerCorr incompat z Λ₁ (Γ' ∪ Y) - polymerCorr incompat z Λ₂ (Γ' ∪ Y))‖ :=
                  (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
              _ ≤ M * ((∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁)) +
                    ∑ Y ∈ Rem₁, M * ((∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁)) * ∏ η ∈ Y, cδ η :=
                  add_le_add hBoundΓ' (Finset.sum_le_sum hBoundY)
              _ = M * ((∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁)) *
                    (1 + ∑ Y ∈ Rem₁, ∏ η ∈ Y, cδ η) := by
                  rw [← Finset.mul_sum]; ring
          have hProdStar : c γ₁ * ∏ γ ∈ Γ', c γ = ∏ γ ∈ Γstar, c γ :=
            Finset.mul_prod_erase Γstar c hγ₁Star
          calc
            ‖z γ₁‖ * ‖(polymerCorr incompat z Λ₁ Γ' - polymerCorr incompat z Λ₂ Γ') +
                ∑ Y ∈ Rem₁, ((-1 : ℂ) ^ Y.card) *
                  (polymerCorr incompat z Λ₁ (Γ' ∪ Y) - polymerCorr incompat z Λ₂ (Γ' ∪ Y))‖
              ≤ ‖z γ₁‖ * (M * ((∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁)) *
                  (1 + ∑ Y ∈ Rem₁, ∏ η ∈ Y, cδ η)) :=
                mul_le_mul_of_nonneg_left hInner (norm_nonneg _)
            _ ≤ ‖z γ₁‖ * (M * ((∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁)) *
                  Real.exp (a γ₁ - cδ γ₁)) := by
                gcongr
            _ = Real.exp (-cδ γ₁) *
                  (M * ((c γ₁ * ∏ γ ∈ Γ', c γ) * Real.exp (-δ * φ γ₁))) := by
                simp only [c, sub_eq_add_neg, Real.exp_add]; ring
            _ = Real.exp (-cδ γ₁) *
                  ‖polymerCorr incompat z Λ₁ Γstar - polymerCorr incompat z Λ₂ Γstar‖ := by
                rw [hProdStar, ← hφMin, hDiffStarEq]
        have hCancel := le_of_mul_le_mul_right hLHSBound hDiffStarPos
        have hSingleBound : ‖z γ₁‖ * Real.exp (a γ₁ + δ * diam γ₁) ≤ a γ₁ := by
          have hγ₁Nbr : γ₁ ∈ incompatNbr incompat Λ₁ γ₁ :=
            Finset.mem_filter.mpr ⟨hStarSub hγ₁Star, hRefl γ₁⟩
          exact (Finset.single_le_sum (fun _ _ => by positivity) hγ₁Nbr).trans
            (hSKP₁ γ₁ (hStarSub hγ₁Star))
        have hContra := exp_neg_lt_norm_one_add (hStarNz γ₁ hγ₁Star) hδ
          (hDiam γ₁ (hSub₁₀ (hStarSub hγ₁Star))) hSingleBound
        linarith
      · rw [Finset.not_subset] at hSub₂
        rcases hSub₂ with ⟨γ₀, hγ₀Star, hγ₀Not₂⟩
        have hγ₀Diff : γ₀ ∈ Λ₁ \ Λ₂ := Finset.mem_sdiff.mpr ⟨hStarSub hγ₀Star, hγ₀Not₂⟩
        have hInfZero : Γstar.inf' hStarNE φ = 0 := by
          apply le_antisymm
          · exact (Finset.inf'_le φ hγ₀Star).trans (le_of_eq (hφZero γ₀ hγ₀Diff))
          · exact Finset.le_inf' hStarNE φ fun γ hγ => hφNonneg γ (hStarSub hγ)
        have hC2Zero : polymerCorr incompat z Λ₂ Γstar = 0 := by
          have hNotCond : ¬ (Γstar ⊆ Λ₂ ∧ Compatible incompat Γstar) :=
            fun h => hγ₀Not₂ (h.1 hγ₀Star)
          unfold polymerCorr
          simp only [hNotCond, ↓reduceIte]
        have hNorm1 : ‖polymerCorr incompat z Λ₁ Γstar‖ ≤ ∏ γ ∈ Γstar, c γ :=
          polymerCorr_norm_le incompat hRefl hSymm z a Λ₀ hKP hSub₁₀ Γstar
        have hMle1 : M ≤ 1 := by
          have hMdef : M = ‖polymerCorr incompat z Λ₁ Γstar - polymerCorr incompat z Λ₂ Γstar‖ /
              ((∏ γ ∈ Γstar, c γ) * Real.exp (-δ * Γstar.inf' hStarNE φ)) := by
            simp only [M, ratio, hStarNE, ↓reduceDIte]
          rw [hMdef, hC2Zero, sub_zero, hInfZero, mul_zero, Real.exp_zero, mul_one]
          have hProdPos : 0 < ∏ γ ∈ Γstar, c γ :=
            Finset.prod_pos fun γ hγ => mul_pos (norm_pos_iff.mpr (hStarNz γ hγ)) (Real.exp_pos _)
          exact (div_le_one hProdPos).mpr hNorm1
        linarith
    · intro Γ hΓ; exact (hNonempty ⟨Γ, hΓ⟩).elim
  intro Γ hΓ hΓSub hΓComp
  by_cases hNz : ∀ γ ∈ Γ, z γ ≠ 0
  · have hΓS : Γ ∈ Spos := by
      simp only [Spos, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨⟨hΓSub, hΓComp⟩, hΓ, hNz⟩
    have hLe := hAllPosLeOne Γ hΓS
    simp only [ratio, hΓ, ↓reduceDIte] at hLe
    simpa only [one_mul] using (div_le_iff₀ (hDenomPos Γ hΓS hΓ)).mp hLe
  · push Not at hNz
    rcases hNz with ⟨γ₀, hγ₀Γ, hZero⟩
    have hProd0 : ∏ γ ∈ Γ, z γ = 0 := Finset.prod_eq_zero hγ₀Γ hZero
    have hC1 : polymerCorr incompat z Λ₁ Γ = 0 := by
      unfold polymerCorr; split_ifs <;> simp [hProd0]
    have hC2 : polymerCorr incompat z Λ₂ Γ = 0 := by
      unfold polymerCorr; split_ifs <;> simp [hProd0]
    rw [hC1, hC2, sub_self, norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le

private lemma chainDiam_nonneg {Poly : Type*} {incompat : Poly → Poly → Prop}
    {diam : Poly → ℝ} {Λ : Finset Poly} (hDiam : ∀ γ ∈ Λ, 0 ≤ diam γ) :
    ∀ {γ η : Poly} {π : List Poly}, IsPolymerChain incompat Λ γ η π → 0 ≤ chainDiam diam π := by
  intro γ η π
  induction π generalizing γ with
  | nil =>
    intro _; simp [chainDiam]
  | cons step rest ih =>
    rintro ⟨_, _, hRest⟩
    have hStepMem : step ∈ Λ := by
      cases rest with
      | nil => exact hRest.2
      | cons _ _ => exact hRest.1
    simp only [chainDiam, List.map_cons, List.sum_cons]
    exact add_nonneg (hDiam step hStepMem) (ih hRest)

/-- Minimal connected incompatibility-chain diameter from `γ` to `B` inside `Λ`, capped at `D`. -/
private def chainDistPotential {Poly : Type*} (incompat : Poly → Poly → Prop)
    (diam : Poly → ℝ) (Λ B : Finset Poly) (D : ℝ) (γ : Poly) : ℝ :=
  sInf { r : ℝ | r = D ∨ ∃ η ∈ B, ∃ π : List Poly,
    IsPolymerChain incompat Λ γ η π ∧ r = chainDiam diam π }

private lemma chainDistPotential_props {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (diam : Poly → ℝ) (Λ A B : Finset Poly) {D : ℝ} (hD : 0 ≤ D)
    (hDiam : ∀ γ ∈ Λ, 0 ≤ diam γ)
    (hSep : ∀ γ ∈ A, ∀ η ∈ B, ∀ π : List Poly,
      IsPolymerChain incompat Λ γ η π → D ≤ chainDiam diam π) :
    (∀ γ ∈ Λ, 0 ≤ chainDistPotential incompat diam Λ B D γ) ∧
    (∀ γ ∈ Λ ∩ B, chainDistPotential incompat diam Λ B D γ = 0) ∧
    (∀ γ ∈ Λ, ∀ step ∈ incompatNbr incompat Λ γ,
      chainDistPotential incompat diam Λ B D γ ≤
        chainDistPotential incompat diam Λ B D step + diam step) ∧
    (∀ γ ∈ A, D ≤ chainDistPotential incompat diam Λ B D γ) := by
  have hNonempty : ∀ γ : Poly,
      ({ r : ℝ | r = D ∨ ∃ η ∈ B, ∃ π : List Poly,
        IsPolymerChain incompat Λ γ η π ∧ r = chainDiam diam π }).Nonempty :=
    fun _ => ⟨D, Or.inl rfl⟩
  have hBdd : ∀ γ : Poly,
      BddBelow { r : ℝ | r = D ∨ ∃ η ∈ B, ∃ π : List Poly,
        IsPolymerChain incompat Λ γ η π ∧ r = chainDiam diam π } := by
    intro γ
    refine ⟨0, ?_⟩
    rintro r (rfl | ⟨η, _, π, hCh, rfl⟩)
    · exact hD
    · exact chainDiam_nonneg hDiam hCh
  have hNonneg : ∀ γ : Poly, 0 ≤ chainDistPotential incompat diam Λ B D γ := fun γ =>
    le_csInf (hNonempty γ) (by
      rintro r (rfl | ⟨η, _, π, hCh, rfl⟩)
      · exact hD
      · exact chainDiam_nonneg hDiam hCh)
  refine ⟨fun γ _ => hNonneg γ, ?_, ?_, ?_⟩
  · intro γ hγ
    rcases Finset.mem_inter.mp hγ with ⟨hγΛ, hγB⟩
    apply le_antisymm
    · refine csInf_le (hBdd γ) (Or.inr ⟨γ, hγB, [], ⟨rfl, hγΛ⟩, ?_⟩)
      simp [chainDiam]
    · exact hNonneg γ
  · intro γ hγ step hStep
    rcases Finset.mem_filter.mp hStep with ⟨hStepΛ, hInc⟩
    have hSubLe : chainDistPotential incompat diam Λ B D γ - diam step ≤
        chainDistPotential incompat diam Λ B D step := by
      refine le_csInf (hNonempty step) ?_
      rintro r (hr | ⟨η, hηB, π, hCh, hr⟩)
      · rw [hr]
        have hLeD : chainDistPotential incompat diam Λ B D γ ≤ D :=
          csInf_le (hBdd γ) (Or.inl rfl)
        have hDiamStep : 0 ≤ diam step := hDiam step hStepΛ
        linarith
      · rw [hr]
        have hCh' : IsPolymerChain incompat Λ γ η (step :: π) := ⟨hγ, hInc, hCh⟩
        have hMem : diam step + chainDiam diam π ∈
            { r : ℝ | r = D ∨ ∃ η ∈ B, ∃ π : List Poly,
              IsPolymerChain incompat Λ γ η π ∧ r = chainDiam diam π } :=
          Or.inr ⟨η, hηB, step :: π, hCh', by simp [chainDiam]⟩
        have hLe : chainDistPotential incompat diam Λ B D γ ≤ diam step + chainDiam diam π :=
          csInf_le (hBdd γ) hMem
        linarith
    linarith
  · intro γ hγ
    refine le_csInf (hNonempty γ) ?_
    rintro r (rfl | ⟨η, hηB, π, hCh, rfl⟩)
    · exact le_rfl
    · exact hSep γ hγ η hηB π hCh

private lemma pinned_ratio_diff_set_bound {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (a diam : Poly → ℝ) {δ D : ℝ} (hδ : 0 ≤ δ)
    (Λ₀ : Finset Poly) (hDiam : ∀ γ ∈ Λ₀, 0 ≤ diam γ)
    (hSKP : StrengthenedKoteckyPreissCond incompat z a diam δ Λ₀)
    {Λ B : Finset Poly} (hΛsub : Λ ⊆ Λ₀) (hBsub : B ⊆ Λ)
    (φ : Poly → ℝ)
    (hφNonneg : ∀ γ ∈ Λ, 0 ≤ φ γ)
    (hφZero : ∀ γ ∈ B, φ γ = 0)
    (hφLip : ∀ γ ∈ Λ, ∀ step ∈ incompatNbr incompat Λ γ, φ γ ≤ φ step + diam step) :
    ∀ A : Finset Poly, A ⊆ Λ → Disjoint A B → (∀ γ ∈ A, D ≤ φ γ) →
      ‖polymerZ incompat z (Λ \ (A ∪ B)) / polymerZ incompat z (Λ \ B) -
        polymerZ incompat z (Λ \ A) / polymerZ incompat z Λ‖ ≤
        (∑ γ ∈ A, ‖z γ‖ * Real.exp (a γ)) *
          Real.exp (∑ γ ∈ A, ‖z γ‖ * Real.exp (a γ)) * Real.exp (-δ * D) := by
  have hKP := strengthened_kp_to_kp incompat z a diam hδ Λ₀ hDiam hSKP
  have hThm3 := thm_kotecky_preiss_abstract_polymer_cluster_expansion
    incompat hRefl hSymm z a Λ₀ hKP
  let b : Poly → ℝ := fun γ => ‖z γ‖ * Real.exp (a γ)
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _ _ _
    have hZΛ : polymerZ incompat z Λ ≠ 0 := (hThm3 Λ hΛsub).1
    have hZΛB : polymerZ incompat z (Λ \ B) ≠ 0 := (hThm3 (Λ \ B) (Finset.sdiff_subset.trans hΛsub)).1
    simp [div_self hZΛ, div_self hZΛB]
  | insert γ A' hγNot ih =>
    intro hAsub hDisj hPhiA
    have hA'sub : A' ⊆ Λ := (Finset.subset_insert γ A').trans hAsub
    have hγΛ : γ ∈ Λ := hAsub (Finset.mem_insert_self γ A')
    have hDisj' : Disjoint A' B := hDisj.mono_left (Finset.subset_insert γ A')
    have hγNotB : γ ∉ B := Finset.disjoint_left.mp hDisj (Finset.mem_insert_self γ A')
    have hPhiA' : ∀ η ∈ A', D ≤ φ η := fun η hη => hPhiA η (Finset.mem_insert_of_mem hη)
    have hPhiγ : D ≤ φ γ := hPhiA γ (Finset.mem_insert_self γ A')
    have hIH := ih hA'sub hDisj' hPhiA'
    let Λ₁' := Λ \ A'
    let Λ₂' := (Λ \ B) \ A'
    have hΛ₁'sub : Λ₁' ⊆ Λ₀ := Finset.sdiff_subset.trans hΛsub
    have hΛ₂'sub₁' : Λ₂' ⊆ Λ₁' :=
      Finset.sdiff_subset_sdiff Finset.sdiff_subset (Finset.Subset.refl _)
    have hDiffEq : Λ₁' \ Λ₂' = B := by
      ext x
      simp only [Λ₁', Λ₂', Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxΛ, hxNotA'⟩, hNot⟩
        by_contra hxNotB
        exact hNot ⟨⟨hxΛ, hxNotB⟩, hxNotA'⟩
      · intro hxB
        have hxNotA' : x ∉ A' := Finset.disjoint_right.mp hDisj' hxB
        exact ⟨⟨hBsub hxB, hxNotA'⟩, fun h => h.1.2 hxB⟩
    have hγΛ₁' : γ ∈ Λ₁' := Finset.mem_sdiff.mpr ⟨hγΛ, hγNot⟩
    have hγΛ₂' : γ ∈ Λ₂' := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hγΛ, hγNotB⟩, hγNot⟩
    have hZ₁' : polymerZ incompat z Λ₁' ≠ 0 := (hThm3 Λ₁' hΛ₁'sub).1
    have hZ₂' : polymerZ incompat z Λ₂' ≠ 0 := (hThm3 Λ₂' (hΛ₂'sub₁'.trans hΛ₁'sub)).1
    have hZΛ : polymerZ incompat z Λ ≠ 0 := (hThm3 Λ hΛsub).1
    have hZΛB : polymerZ incompat z (Λ \ B) ≠ 0 := (hThm3 (Λ \ B) (Finset.sdiff_subset.trans hΛsub)).1
    have hSingCorr := polymerCorr_diff_potential_bound incompat hRefl hSymm z a diam hδ Λ₀ hDiam hSKP
      hΛ₂'sub₁' hΛ₁'sub φ
      (fun x hx => hφNonneg x (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hφZero x (by rwa [hDiffEq] at hx))
      (fun x hx step hStep =>
        hφLip x (Finset.mem_sdiff.mp hx).1 step
          (Finset.filter_subset_filter _ Finset.sdiff_subset hStep))
      {γ} (Finset.singleton_nonempty γ) (Finset.singleton_subset_iff.mpr hγΛ₁')
      (fun a ha b hb hNe => by
        simp only [Finset.mem_singleton] at ha hb; exact (hNe (ha.trans hb.symm)).elim)
    rw [polymerCorr_singleton_eq incompat hRefl hSymm z Λ₁' hγΛ₁' hZ₁',
      polymerCorr_singleton_eq incompat hRefl hSymm z Λ₂' hγΛ₂' hZ₂',
      Finset.prod_singleton, Finset.inf'_singleton] at hSingCorr
    have hSingRatio :
        ‖polymerZ incompat z (Λ₂'.erase γ) / polymerZ incompat z Λ₂' -
          polymerZ incompat z (Λ₁'.erase γ) / polymerZ incompat z Λ₁'‖ ≤
        b γ * Real.exp (-δ * D) := by
      have hSubEq :
          (1 - polymerZ incompat z (Λ₁'.erase γ) / polymerZ incompat z Λ₁') -
          (1 - polymerZ incompat z (Λ₂'.erase γ) / polymerZ incompat z Λ₂') =
          polymerZ incompat z (Λ₂'.erase γ) / polymerZ incompat z Λ₂' -
          polymerZ incompat z (Λ₁'.erase γ) / polymerZ incompat z Λ₁' := by ring
      rw [hSubEq] at hSingCorr
      exact hSingCorr.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
    have hSet1 : Λ \ (insert γ A' ∪ B) = Λ₂'.erase γ := by
      ext x
      simp only [Λ₂', Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hSet2 : Λ \ insert γ A' = Λ₁'.erase γ := by
      ext x
      simp only [Λ₁', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hSet3 : Λ \ (A' ∪ B) = Λ₂' := by
      ext x
      simp only [Λ₂', Finset.mem_sdiff, Finset.mem_union]
      tauto
    set u₁ := polymerZ incompat z (Λ₂'.erase γ) / polymerZ incompat z Λ₂'
    set v₁ := polymerZ incompat z Λ₂' / polymerZ incompat z (Λ \ B)
    set u₂ := polymerZ incompat z (Λ₁'.erase γ) / polymerZ incompat z Λ₁'
    set v₂ := polymerZ incompat z Λ₁' / polymerZ incompat z Λ
    have hFact :
        polymerZ incompat z (Λ \ (insert γ A' ∪ B)) / polymerZ incompat z (Λ \ B) -
          polymerZ incompat z (Λ \ insert γ A') / polymerZ incompat z Λ =
        (u₁ - u₂) * v₁ + u₂ * (v₁ - v₂) := by
      rw [hSet1, hSet2]
      have h1 : polymerZ incompat z (Λ₂'.erase γ) / polymerZ incompat z (Λ \ B) = u₁ * v₁ := by
        simp only [u₁, v₁]; field_simp [hZ₂', hZΛB]
      have h2 : polymerZ incompat z (Λ₁'.erase γ) / polymerZ incompat z Λ = u₂ * v₂ := by
        simp only [u₂, v₂]; field_simp [hZ₁', hZΛ]
      rw [h1, h2]; ring
    have hv₁Bound : ‖v₁‖ ≤ Real.exp (∑ η ∈ A', b η) := by
      have hR := (hThm3 (Λ \ B) (Finset.sdiff_subset.trans hΛsub)).2.2 Λ₂' Finset.sdiff_subset
      have hDiff : (Λ \ B) \ Λ₂' = A' := by
        ext x
        simp only [Λ₂', Finset.mem_sdiff]
        constructor
        · rintro ⟨hx, hNot⟩
          by_contra hxNotA'
          exact hNot ⟨hx, hxNotA'⟩
        · intro hxA'
          exact ⟨⟨hA'sub hxA', Finset.disjoint_left.mp hDisj' hxA'⟩, fun h => h.2 hxA'⟩
      rw [hDiff] at hR
      exact hR
    have hu₂Bound : ‖u₂‖ ≤ Real.exp (b γ) :=
      ((hThm3 Λ₁' hΛ₁'sub).2.1 γ hγΛ₁').1
    rw [hSet3] at hIH
    rw [hFact]
    have hSumInsert : ∑ η ∈ insert γ A', b η = b γ + ∑ η ∈ A', b η := Finset.sum_insert hγNot
    have hbγ0 : 0 ≤ b γ := by positivity
    have hOneLeExp : 1 ≤ Real.exp (b γ) := Real.one_le_exp hbγ0
    calc
      ‖(u₁ - u₂) * v₁ + u₂ * (v₁ - v₂)‖
        ≤ ‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ (b γ * Real.exp (-δ * D)) * Real.exp (∑ η ∈ A', b η) +
            Real.exp (b γ) * ((∑ η ∈ A', b η) * Real.exp (∑ η ∈ A', b η) * Real.exp (-δ * D)) :=
          add_le_add
            (mul_le_mul hSingRatio hv₁Bound (norm_nonneg _) (by positivity))
            (mul_le_mul hu₂Bound hIH (norm_nonneg _) (Real.exp_pos _).le)
      _ ≤ (b γ * Real.exp (b γ) * Real.exp (-δ * D)) * Real.exp (∑ η ∈ A', b η) +
            Real.exp (b γ) * ((∑ η ∈ A', b η) * Real.exp (∑ η ∈ A', b η) * Real.exp (-δ * D)) := by
          gcongr
          calc
            b γ = b γ * 1 := (mul_one _).symm
            _ ≤ b γ * Real.exp (b γ) := mul_le_mul_of_nonneg_left hOneLeExp hbγ0
      _ = (b γ + ∑ η ∈ A', b η) * (Real.exp (b γ) * Real.exp (∑ η ∈ A', b η)) *
            Real.exp (-δ * D) := by ring
      _ = (∑ η ∈ insert γ A', b η) * Real.exp (∑ η ∈ insert γ A', b η) * Real.exp (-δ * D) := by
          rw [hSumInsert, Real.exp_add]

/-- **Theorem 3 (Exponential Decay of Pinned Polymer Correlations under Strengthened KP).**
    On any finite polymer space `(Poly, incompat, z, a)` with reflexive symmetric `incompat`,
    nonnegative polymer diameter weight `diam`, and spatial-decay margin `δ ≥ 0` satisfying the
    strengthened Kotecký-Preiss condition
    `∀ γ ∈ Λ₀, ∑_{γ' ∈ N_{Λ₀}(γ)} ‖z γ'‖ * exp(a γ' + δ * diam γ') ≤ a γ`:
    for EVERY subvolume `Λ ⊆ Λ₀` and ANY two disjoint sets `A, B ⊆ Λ` separated by minimal
    connected incompatibility-chain diameter `D ≥ 0` (every chain in `Λ` from `γ ∈ A` to `η ∈ B`
    has `D ≤ chainDiam diam π`):
    1. Every single-polymer pinned ratio obeys the sharp exponential sensitivity bound:
       `∀ γ ∈ A, ‖Z(Λ \ B \ {γ}) / Z(Λ \ B) - Z(Λ \ {γ}) / Z(Λ)‖ ≤ ‖z γ‖ * exp(a γ) * exp(-δ * D)`.
    2. Every nonempty compatible multi-polymer configuration `Γ ⊆ A` obeys:
       `‖ρ_Λ(Γ) - ρ_{Λ \ B}(Γ)‖ ≤ (∏_{γ ∈ Γ} ‖z γ‖ * exp(a γ)) * exp(-δ * D)`.
    3. The full pinned correlation-ratio sensitivity between `A` and `B` obeys:
       `‖Z(Λ \ (A ∪ B)) / Z(Λ \ B) - Z(Λ \ A) / Z(Λ)‖ ≤ (∑_{γ ∈ A} ‖z γ‖ * exp(a γ)) * exp(∑_{γ ∈ A} ‖z γ‖ * exp(a γ)) * exp(-δ * D)`
       (and hence `≤ (∑_{γ ∈ A} a γ) * exp(∑_{γ ∈ A} a γ) * exp(-δ * D)`), uniformly in `Λ`. -/
theorem thm_polymer_pinned_correlation_exponential_decay
    {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (a diam : Poly → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (Λ₀ : Finset Poly)
    (hDiam : ∀ γ ∈ Λ₀, 0 ≤ diam γ)
    (hSKP : StrengthenedKoteckyPreissCond incompat z a diam δ Λ₀) :
    ∀ (Λ A B : Finset Poly) (D : ℝ),
      Λ ⊆ Λ₀ → A ⊆ Λ → B ⊆ Λ → Disjoint A B → 0 ≤ D →
      (∀ γ ∈ A, ∀ η ∈ B, ∀ π : List Poly,
        IsPolymerChain incompat Λ γ η π → D ≤ chainDiam diam π) →
      (∀ γ ∈ A,
        ‖polymerZ incompat z ((Λ \ B).erase γ) / polymerZ incompat z (Λ \ B) -
          polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ‖ ≤
          ‖z γ‖ * Real.exp (a γ) * Real.exp (-δ * D)) ∧
      (∀ Γ : Finset Poly, Γ.Nonempty → Γ ⊆ A → Compatible incompat Γ →
        ‖polymerCorr incompat z Λ Γ - polymerCorr incompat z (Λ \ B) Γ‖ ≤
          (∏ γ ∈ Γ, ‖z γ‖ * Real.exp (a γ)) * Real.exp (-δ * D)) ∧
      (‖polymerZ incompat z (Λ \ (A ∪ B)) / polymerZ incompat z (Λ \ B) -
          polymerZ incompat z (Λ \ A) / polymerZ incompat z Λ‖ ≤
          (∑ γ ∈ A, ‖z γ‖ * Real.exp (a γ)) *
            Real.exp (∑ γ ∈ A, ‖z γ‖ * Real.exp (a γ)) * Real.exp (-δ * D)) ∧
      (‖polymerZ incompat z (Λ \ (A ∪ B)) / polymerZ incompat z (Λ \ B) -
          polymerZ incompat z (Λ \ A) / polymerZ incompat z Λ‖ ≤
          (∑ γ ∈ A, a γ) * Real.exp (∑ γ ∈ A, a γ) * Real.exp (-δ * D)) := by
  intro Λ A B D hΛsub hAsub hBsub hDisj hD hSep
  have hKP := strengthened_kp_to_kp incompat z a diam hδ Λ₀ hDiam hSKP
  have hThm3 := thm_kotecky_preiss_abstract_polymer_cluster_expansion
    incompat hRefl hSymm z a Λ₀ hKP
  let φ := chainDistPotential incompat diam Λ B D
  have hProps := chainDistPotential_props incompat diam Λ A B hD
    (fun γ hγ => hDiam γ (hΛsub hγ)) hSep
  have hφZeroB : ∀ γ ∈ B, φ γ = 0 := fun γ hγ =>
    hProps.2.1 γ (Finset.mem_inter.mpr ⟨hBsub hγ, hγ⟩)
  have hDiffEq : Λ \ (Λ \ B) = B := by
    ext x
    simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨_, hNot⟩ => by_contra fun hxB => hNot ⟨‹_›, hxB⟩,
      fun hxB => ⟨hBsub hxB, fun h => h.2 hxB⟩⟩
  have hMulti : ∀ Γ : Finset Poly, Γ.Nonempty → Γ ⊆ A → Compatible incompat Γ →
      ‖polymerCorr incompat z Λ Γ - polymerCorr incompat z (Λ \ B) Γ‖ ≤
        (∏ γ ∈ Γ, ‖z γ‖ * Real.exp (a γ)) * Real.exp (-δ * D) := by
    intro Γ hΓ hΓA hComp
    have hBound := polymerCorr_diff_potential_bound incompat hRefl hSymm z a diam hδ Λ₀ hDiam hSKP
      Finset.sdiff_subset hΛsub φ hProps.1
      (fun γ hγ => hφZeroB γ (by rwa [hDiffEq] at hγ))
      hProps.2.2.1 Γ hΓ (hΓA.trans hAsub) hComp
    have hInfGe : D ≤ Γ.inf' hΓ φ :=
      Finset.le_inf' hΓ φ fun γ hγ => hProps.2.2.2 γ (hΓA hγ)
    exact hBound.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (Finset.prod_nonneg fun _ _ => by positivity))
  have hSingle : ∀ γ ∈ A,
      ‖polymerZ incompat z ((Λ \ B).erase γ) / polymerZ incompat z (Λ \ B) -
        polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ‖ ≤
        ‖z γ‖ * Real.exp (a γ) * Real.exp (-δ * D) := by
    intro γ hγA
    have hγΛ : γ ∈ Λ := hAsub hγA
    have hγΛB : γ ∈ Λ \ B := Finset.mem_sdiff.mpr ⟨hγΛ, Finset.disjoint_left.mp hDisj hγA⟩
    have hZΛ : polymerZ incompat z Λ ≠ 0 := (hThm3 Λ hΛsub).1
    have hZΛB : polymerZ incompat z (Λ \ B) ≠ 0 := (hThm3 (Λ \ B) (Finset.sdiff_subset.trans hΛsub)).1
    have hM := hMulti {γ} (Finset.singleton_nonempty γ) (Finset.singleton_subset_iff.mpr hγA)
      (fun a ha b hb hNe => by
        simp only [Finset.mem_singleton] at ha hb; exact (hNe (ha.trans hb.symm)).elim)
    rw [polymerCorr_singleton_eq incompat hRefl hSymm z Λ hγΛ hZΛ,
      polymerCorr_singleton_eq incompat hRefl hSymm z (Λ \ B) hγΛB hZΛB,
      Finset.prod_singleton] at hM
    have hSubEq :
        (1 - polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ) -
        (1 - polymerZ incompat z ((Λ \ B).erase γ) / polymerZ incompat z (Λ \ B)) =
        polymerZ incompat z ((Λ \ B).erase γ) / polymerZ incompat z (Λ \ B) -
        polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ := by ring
    rwa [hSubEq] at hM
  have hSetBound := pinned_ratio_diff_set_bound incompat hRefl hSymm z a diam hδ Λ₀ hDiam hSKP
    hΛsub hBsub φ hProps.1 hφZeroB hProps.2.2.1 A hAsub hDisj hProps.2.2.2
  have hSumLeA : ∑ γ ∈ A, ‖z γ‖ * Real.exp (a γ) ≤ ∑ γ ∈ A, a γ := by
    refine Finset.sum_le_sum fun γ hγ => ?_
    exact ((hThm3 Λ hΛsub).2.1 γ (hAsub hγ)).2.2.2.2
  refine ⟨hSingle, hMulti, hSetBound, hSetBound.trans ?_⟩
  have hS0 : 0 ≤ ∑ γ ∈ A, ‖z γ‖ * Real.exp (a γ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hA0 : 0 ≤ ∑ γ ∈ A, a γ := hS0.trans hSumLeA
  gcongr

/-! ## Section 4: Zero-Free Complex Polydisk & Uniform Finite-Volume Pressure Bounds -/

/-- Real-radius Kotecký-Preiss condition on `Λ₀`:
    `∀ γ ∈ Λ₀, ∑_{γ' ∈ N_{Λ₀}(γ)} R γ' * Real.exp (a γ') ≤ a γ`. -/
def RadiusKoteckyPreissCond {Poly : Type*} (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (R a : Poly → ℝ) (Λ₀ : Finset Poly) : Prop :=
  ∀ γ ∈ Λ₀, ∑ γ' ∈ incompatNbr incompat Λ₀ γ, R γ' * Real.exp (a γ') ≤ a γ

/-- Closed complex polydisk `{ w : Poly → ℂ | ∀ γ ∈ Λ₀, ‖w γ‖ ≤ R γ }` centered at the origin. -/
def ClosedPolymerPolydisk {Poly : Type*} (R : Poly → ℝ) (Λ₀ : Finset Poly) : Set (Poly → ℂ) :=
  { w | ∀ γ ∈ Λ₀, ‖w γ‖ ≤ R γ }

private lemma differentiable_polymerZ_line {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (w v : Poly → ℂ) (Λ : Finset Poly) :
    Differentiable ℂ (fun t : ℂ => polymerZ incompat (fun γ => w γ + t * v γ) Λ) := by
  unfold polymerZ
  have hSum : ∀ S : Finset (Finset Poly),
      Differentiable ℂ (fun t : ℂ => ∑ Γ ∈ S, ∏ γ ∈ Γ, (w γ + t * v γ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using differentiable_const (0 : ℂ)
    | insert Γ S' hNot ih =>
      have hEq :
          (fun t : ℂ => ∑ Δ ∈ insert Γ S', ∏ γ ∈ Δ, (w γ + t * v γ)) =
          fun t : ℂ => (∏ γ ∈ Γ, (w γ + t * v γ)) + ∑ Δ ∈ S', ∏ γ ∈ Δ, (w γ + t * v γ) := by
        ext t; exact Finset.sum_insert hNot
      rw [hEq]
      refine Differentiable.add ?_ ih
      clear hEq hNot ih S'
      induction Γ using Finset.induction_on with
      | empty =>
        simpa only [Finset.prod_empty] using differentiable_const (1 : ℂ)
      | insert γ Γ' hγNot ihΓ =>
        have hEqP :
            (fun t : ℂ => ∏ η ∈ insert γ Γ', (w η + t * v η)) =
            fun t : ℂ => (w γ + t * v γ) * ∏ η ∈ Γ', (w η + t * v η) := by
          ext t; exact Finset.prod_insert hγNot
        rw [hEqP]
        have hLin : Differentiable ℂ (fun t : ℂ => w γ + t * v γ) :=
          (differentiable_const (w γ)).add (differentiable_id.mul (differentiable_const (v γ)))
        exact hLin.mul ihΓ
  exact hSum _

/-- **Theorem 4 (Zero-Free Complex Polydisk & Uniform Finite-Volume Pressure Bounds).**
    On any finite polymer space `(Poly, incompat)` with reflexive symmetric `incompat`, if real
    radii `R` and weights `a` satisfy `RadiusKoteckyPreissCond incompat R a Λ₀`, then for EVERY
    activity tuple `w ∈ ClosedPolymerPolydisk R Λ₀` (`∀ γ ∈ Λ₀, ‖w γ‖ ≤ R γ`) and EVERY subvolume
    `Λ ⊆ Λ₀`:
    1. Strict non-vanishing on the entire closed complex polydisk:
       `polymerZ incompat w Λ ≠ 0 ∧ 0 < ‖polymerZ incompat w Λ‖`,
       and `t ↦ polymerZ incompat (fun γ => w γ + t * v γ) Λ` is entire holomorphic for every `v`.
    2. Exact upper and lower partition-function bounds:
       - `‖polymerZ incompat w Λ‖ ≤ ∏ γ ∈ Λ, (1 + ‖w γ‖)` and `≤ ∏ γ ∈ Λ, (1 + R γ)`,
       - `∏ γ ∈ Λ, Real.exp (-a γ) ≤ ∏ γ ∈ Λ, Real.exp (-(‖w γ‖ * Real.exp (a γ))) ≤ ‖polymerZ incompat w Λ‖`.
    3. Sharp log-partition and uniform finite-volume free-energy / pressure bounds:
       - `-(∑ γ ∈ Λ, a γ) ≤ Real.log ‖polymerZ incompat w Λ‖ ≤ ∑ γ ∈ Λ, ‖w γ‖`,
       - for every nonempty `Λ ⊆ Λ₀`,
         `|(1 / (Λ.card : ℝ)) * Real.log ‖polymerZ incompat w Λ‖| ≤ Λ.sup' hΛ (fun γ => max (a γ) ‖w γ‖)`
         and `|(1 / (Λ.card : ℝ)) * Real.log ‖polymerZ incompat w Λ‖| ≤ Λ.sup' hΛ a`,
       - for any volume-independent cap `M ≥ 0` with `∀ γ ∈ Λ₀, max (a γ) (R γ) ≤ M`,
         `|(1 / (Λ.card : ℝ)) * Real.log ‖polymerZ incompat w Λ‖| ≤ M` uniformly in `|Λ|`. -/
theorem thm_polymer_zero_free_polydisk_and_log_partition_bound
    {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (R a : Poly → ℝ) (Λ₀ : Finset Poly)
    (hRKP : RadiusKoteckyPreissCond incompat R a Λ₀) :
    ∀ w ∈ ClosedPolymerPolydisk R Λ₀, ∀ Λ : Finset Poly, Λ ⊆ Λ₀ →
      (polymerZ incompat w Λ ≠ 0 ∧ 0 < ‖polymerZ incompat w Λ‖ ∧
        ∀ v : Poly → ℂ, Differentiable ℂ (fun t : ℂ => polymerZ incompat (fun γ => w γ + t * v γ) Λ)) ∧
      (‖polymerZ incompat w Λ‖ ≤ ∏ γ ∈ Λ, (1 + ‖w γ‖) ∧
        ‖polymerZ incompat w Λ‖ ≤ ∏ γ ∈ Λ, (1 + R γ) ∧
        ∏ γ ∈ Λ, Real.exp (-a γ) ≤ ∏ γ ∈ Λ, Real.exp (-(‖w γ‖ * Real.exp (a γ))) ∧
        ∏ γ ∈ Λ, Real.exp (-(‖w γ‖ * Real.exp (a γ))) ≤ ‖polymerZ incompat w Λ‖) ∧
      (-(∑ γ ∈ Λ, a γ) ≤ Real.log ‖polymerZ incompat w Λ‖ ∧
        Real.log ‖polymerZ incompat w Λ‖ ≤ ∑ γ ∈ Λ, ‖w γ‖ ∧
        (∀ hΛ : Λ.Nonempty,
          |(1 / (Λ.card : ℝ)) * Real.log ‖polymerZ incompat w Λ‖| ≤
            Λ.sup' hΛ (fun γ => max (a γ) ‖w γ‖) ∧
          |(1 / (Λ.card : ℝ)) * Real.log ‖polymerZ incompat w Λ‖| ≤ Λ.sup' hΛ a) ∧
        (∀ M : ℝ, 0 ≤ M → (∀ γ ∈ Λ₀, max (a γ) (R γ) ≤ M) →
          |(1 / (Λ.card : ℝ)) * Real.log ‖polymerZ incompat w Λ‖| ≤ M)) := by
  intro w hw Λ hSub
  have hKPw : KoteckyPreissCond incompat w a Λ₀ := by
    intro γ hγ
    have hLe :
        ∑ γ' ∈ incompatNbr incompat Λ₀ γ, ‖w γ'‖ * Real.exp (a γ') ≤
        ∑ γ' ∈ incompatNbr incompat Λ₀ γ, R γ' * Real.exp (a γ') := by
      refine Finset.sum_le_sum fun γ' hγ' => ?_
      have hγ'Λ₀ : γ' ∈ Λ₀ := (Finset.mem_filter.mp hγ').1
      exact mul_le_mul_of_nonneg_right (hw γ' hγ'Λ₀) (Real.exp_pos _).le
    exact hLe.trans (hRKP γ hγ)
  have hThm3 := thm_kotecky_preiss_abstract_polymer_cluster_expansion
    incompat hRefl hSymm w a Λ₀ hKPw Λ hSub
  have hZne : polymerZ incompat w Λ ≠ 0 := hThm3.1
  have hZpos : 0 < ‖polymerZ incompat w Λ‖ := norm_pos_iff.mpr hZne
  have hUpperW : ‖polymerZ incompat w Λ‖ ≤ ∏ γ ∈ Λ, (1 + ‖w γ‖) := by
    unfold polymerZ
    calc
      ‖∑ Γ ∈ Λ.powerset.filter (Compatible incompat), ∏ γ ∈ Γ, w γ‖
        ≤ ∑ Γ ∈ Λ.powerset.filter (Compatible incompat), ‖∏ γ ∈ Γ, w γ‖ := norm_sum_le _ _
      _ = ∑ Γ ∈ Λ.powerset.filter (Compatible incompat), ∏ γ ∈ Γ, ‖w γ‖ := by
          refine Finset.sum_congr rfl fun Γ _ => norm_prod _ _
      _ ≤ ∑ Γ ∈ Λ.powerset, ∏ γ ∈ Γ, ‖w γ‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun Γ _ _ =>
            Finset.prod_nonneg fun _ _ => norm_nonneg _
      _ = ∏ γ ∈ Λ, (1 + ‖w γ‖) := by rw [Finset.prod_one_add]
  have hUpperR : ‖polymerZ incompat w Λ‖ ≤ ∏ γ ∈ Λ, (1 + R γ) := by
    refine hUpperW.trans ?_
    refine finset_prod_le_prod_real _ _ _ (fun _ _ => by positivity) fun γ hγ => ?_
    linarith [hw γ (hSub hγ)]
  have hLowerExp : ∏ γ ∈ Λ, Real.exp (-(‖w γ‖ * Real.exp (a γ))) ≤ ‖polymerZ incompat w Λ‖ := by
    have hEmptyRatio := hThm3.2.2 ∅ (Finset.empty_subset Λ)
    rw [polymerZ_empty_local, Finset.sdiff_empty, norm_div, norm_one] at hEmptyRatio
    have hInv : Real.exp (-(∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ))) ≤ ‖polymerZ incompat w Λ‖ := by
      have hMul := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hZpos).mp hEmptyRatio) (Real.exp_pos (-(∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ)))).le
      have hCancel :
          Real.exp (∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ)) *
            Real.exp (-(∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        Real.exp (-(∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ)))
          = 1 * Real.exp (-(∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ))) := (one_mul _).symm
        _ ≤ (Real.exp (∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ)) * ‖polymerZ incompat w Λ‖) *
              Real.exp (-(∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ))) := hMul
        _ = (Real.exp (∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ)) *
              Real.exp (-(∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ)))) * ‖polymerZ incompat w Λ‖ := by ring
        _ = ‖polymerZ incompat w Λ‖ := by rw [hCancel, one_mul]
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
    exact hInv
  have hLowerA :
      ∏ γ ∈ Λ, Real.exp (-a γ) ≤ ∏ γ ∈ Λ, Real.exp (-(‖w γ‖ * Real.exp (a γ))) := by
    refine finset_prod_le_prod_real _ _ _ (fun _ _ => (Real.exp_pos _).le) fun γ hγ => ?_
    have hbLeA := (hThm3.2.1 γ hγ).2.2.2.2
    exact Real.exp_le_exp.mpr (neg_le_neg hbLeA)
  have hLogUpper : Real.log ‖polymerZ incompat w Λ‖ ≤ ∑ γ ∈ Λ, ‖w γ‖ := by
    have hExpUpper : ‖polymerZ incompat w Λ‖ ≤ Real.exp (∑ γ ∈ Λ, ‖w γ‖) := by
      refine hUpperW.trans ?_
      rw [Real.exp_sum]
      refine finset_prod_le_prod_real _ _ _ (fun _ _ => by positivity) fun γ _ => ?_
      linarith [Real.add_one_le_exp ‖w γ‖]
    calc
      Real.log ‖polymerZ incompat w Λ‖
        ≤ Real.log (Real.exp (∑ γ ∈ Λ, ‖w γ‖)) := Real.log_le_log hZpos hExpUpper
      _ = ∑ γ ∈ Λ, ‖w γ‖ := Real.log_exp _
  have hLogLower : -(∑ γ ∈ Λ, a γ) ≤ Real.log ‖polymerZ incompat w Λ‖ := by
    have hExpLower : Real.exp (-(∑ γ ∈ Λ, a γ)) ≤ ‖polymerZ incompat w Λ‖ := by
      have hProdEq : ∏ γ ∈ Λ, Real.exp (-a γ) = Real.exp (-(∑ γ ∈ Λ, a γ)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
      rw [← hProdEq]
      exact hLowerA.trans hLowerExp
    calc
      -(∑ γ ∈ Λ, a γ)
        = Real.log (Real.exp (-(∑ γ ∈ Λ, a γ))) := (Real.log_exp _).symm
      _ ≤ Real.log ‖polymerZ incompat w Λ‖ := Real.log_le_log (Real.exp_pos _) hExpLower
  have hWleA : ∀ γ ∈ Λ, ‖w γ‖ ≤ a γ := by
    intro γ hγ
    have hbLeA : ‖w γ‖ * Real.exp (a γ) ≤ a γ := (hThm3.2.1 γ hγ).2.2.2.2
    have ha0 : 0 ≤ a γ := le_trans (by positivity) hbLeA
    have hOneLe : 1 ≤ Real.exp (a γ) := Real.one_le_exp ha0
    calc
      ‖w γ‖ = ‖w γ‖ * 1 := (mul_one _).symm
      _ ≤ ‖w γ‖ * Real.exp (a γ) := mul_le_mul_of_nonneg_left hOneLe (norm_nonneg _)
      _ ≤ a γ := hbLeA
  have hAbsFromBound : ∀ M : ℝ, 0 ≤ M → (∀ γ ∈ Λ, a γ ≤ M) → (∀ γ ∈ Λ, ‖w γ‖ ≤ M) →
      |(1 / (Λ.card : ℝ)) * Real.log ‖polymerZ incompat w Λ‖| ≤ M := by
    intro M hM0 haM hwM
    by_cases hE : Λ = ∅
    · subst hE
      simp [hM0]
    · have hCardPos : (0 : ℝ) < (Λ.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE))
      have hSumW : ∑ γ ∈ Λ, ‖w γ‖ ≤ (Λ.card : ℝ) * M := by
        calc
          ∑ γ ∈ Λ, ‖w γ‖ ≤ ∑ _γ ∈ Λ, M := Finset.sum_le_sum fun γ hγ => hwM γ hγ
          _ = (Λ.card : ℝ) * M := by simp [nsmul_eq_mul]
      have hSumA : ∑ γ ∈ Λ, a γ ≤ (Λ.card : ℝ) * M := by
        calc
          ∑ γ ∈ Λ, a γ ≤ ∑ _γ ∈ Λ, M := Finset.sum_le_sum fun γ hγ => haM γ hγ
          _ = (Λ.card : ℝ) * M := by simp [nsmul_eq_mul]
      rw [abs_le]
      constructor
      · have h1 : -((Λ.card : ℝ) * M) ≤ Real.log ‖polymerZ incompat w Λ‖ := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hCardPos.le)
        have hSimp : (1 / (Λ.card : ℝ)) * -((Λ.card : ℝ) * M) = -M := by
          field_simp [hCardPos.ne']
        linarith
      · have h1 : Real.log ‖polymerZ incompat w Λ‖ ≤ (Λ.card : ℝ) * M := hLogUpper.trans hSumW
        have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hCardPos.le)
        have hSimp : (1 / (Λ.card : ℝ)) * ((Λ.card : ℝ) * M) = M := by
          field_simp [hCardPos.ne']
        linarith
  refine ⟨⟨hZne, hZpos, fun v => differentiable_polymerZ_line incompat w v Λ⟩,
    ⟨hUpperW, hUpperR, hLowerA, hLowerExp⟩,
    ⟨hLogLower, hLogUpper, ?_, ?_⟩⟩
  · intro hΛ
    rcases hΛ with ⟨γ₀, hγ₀⟩
    have hNonempty : Λ.Nonempty := ⟨γ₀, hγ₀⟩
    have ha0 : 0 ≤ a γ₀ := le_trans (norm_nonneg _) (hWleA γ₀ hγ₀)
    have hSupA0 : 0 ≤ Λ.sup' hNonempty a := ha0.trans (Finset.le_sup' a hγ₀)
    have hSupMax0 : 0 ≤ Λ.sup' hNonempty (fun γ => max (a γ) ‖w γ‖) :=
      ha0.trans ((le_max_left (a γ₀) ‖w γ₀‖).trans
        (Finset.le_sup' (fun γ => max (a γ) ‖w γ‖) hγ₀))
    refine ⟨hAbsFromBound _ hSupMax0
        (fun γ hγ => (le_max_left _ _).trans (Finset.le_sup' (fun γ => max (a γ) ‖w γ‖) hγ))
        (fun γ hγ => (le_max_right _ _).trans (Finset.le_sup' (fun γ => max (a γ) ‖w γ‖) hγ)),
      hAbsFromBound _ hSupA0
        (fun γ hγ => Finset.le_sup' a hγ)
        (fun γ hγ => (hWleA γ hγ).trans (Finset.le_sup' a hγ))⟩
  · intro M hM0 hM
    exact hAbsFromBound M hM0
      (fun γ hγ => (le_max_left _ _).trans (hM γ (hSub hγ)))
      (fun γ hγ => (hw γ (hSub hγ)).trans ((le_max_right _ _).trans (hM γ (hSub hγ))))

end InfiniteVolumeWilsonOSAndUrsellClusterAnalyticity
end Work
