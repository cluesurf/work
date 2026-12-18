module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Work.Base.D4Roots

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact-Group Haar Gauge Invariance, OS Reflection Positivity, and Kotecký-Preiss Cluster Convergence

Scope: Four measure-theoretic and combinatorial theorems over compact topological groups `G` with
probability Haar measure `μ` and finite oriented lattices:
1. `thm_haar_lattice_local_gauge_invariance`: Unimodularity and inversion invariance of `μ`, strict
   invariance of `μ_E = Measure.pi (fun _ : E => μ)` and `ℝ`/`ℂ` Bochner integrals under every local
   gauge map `U e ↦ g (src e) * U e * (g (tgt e))⁻¹`, and closed-loop Wilson holonomy covariance.
2. `thm_haar_reflection_positivity_and_os_semidefinite`: Osterwalder-Schrader reflection positivity
   on any half-space partition `E ≃ (Epos ⊕ Eneg) ⊕ E₀` with a finite (`[Fintype I]`) pre-factorized
   positive crossing weight via Fubini factorization of `Measure.pi`, OS Cauchy-Schwarz, and
   pre-Hilbert null-space quotient closure.
3. `thm_kotecky_preiss_abstract_polymer_cluster_expansion`: Full Kotecký-Preiss (1986) / Dobrushin
   (1996) non-vanishing (`Z Λ ≠ 0`) and cluster-pinning ratio bounds on any finite polymer space.
4. `thm_d4_six_forward_slice_os_and_polymer_bridge`: Concrete 4D `D_4` six-forward-link slice
   (`Fin 6` crossing links/site) and `D_4` polymer (`area ≥ 4`, `u ≤ 1/120`) instantiations of
   Theorems 1–3 packaged alongside the verified `D_4` root-slice geometry.

Does not prove: Continuum 4D Yang-Mills existence or mass gap, analytic continuation across the
intermediate-coupling crossover window, the `N → ∞` character-expansion limit of `exp(β Re Tr U_p)`
into Theorem 2's finite `[Fintype I]` crossing sum, explicit Ursell `log Z` series convergence in
Theorem 3, dynamical coupling of `L`/`osForm`/`Poly` into one single measure in Theorem 4, or
the higher-genus `D_4` surface growth constant `C = 21`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace HaarGaugeReflectionPositivityAndClusterConvergence

open MeasureTheory MeasureTheory.Measure
open Work.Base.D4
open scoped ComplexConjugate

/-! ## Section 1: Compact-Group Product Haar Measure & Local Gauge Invariance -/

/-- A finite oriented lattice with vertex set `V` and directed link set `E`. -/
structure OrientedLattice (V E : Type*) where
  /-- Source vertex of a directed link. -/
  src : E → V
  /-- Target vertex of a directed link. -/
  tgt : E → V

/-- Local gauge transformation `(gaugeAct L g U) e = g (src e) * U e * (g (tgt e))⁻¹`
    acting on link configurations `U : E → G`. -/
def gaugeAct {V E G : Type*} [Group G] (L : OrientedLattice V E)
    (g : V → G) (U : E → G) : E → G :=
  fun e => g (L.src e) * U e * (g (L.tgt e))⁻¹

/-- A single oriented step along a lattice edge (`forward = true` traverses `src → tgt`,
    `forward = false` traverses `tgt → src`). -/
structure OrientedStep (E : Type*) where
  /-- Underlying lattice link. -/
  edge : E
  /-- Orientation flag (`true` = forward, `false` = reverse). -/
  forward : Bool

/-- Start vertex of an oriented step. -/
def OrientedStep.startVertex {V E : Type*} (L : OrientedLattice V E) (s : OrientedStep E) : V :=
  if s.forward then L.src s.edge else L.tgt s.edge

/-- End vertex of an oriented step. -/
def OrientedStep.endVertex {V E : Type*} (L : OrientedLattice V E) (s : OrientedStep E) : V :=
  if s.forward then L.tgt s.edge else L.src s.edge

/-- Group element contributed by an oriented step under link configuration `U`. -/
def OrientedStep.eval {E G : Type*} [Group G] (s : OrientedStep E) (U : E → G) : G :=
  if s.forward then U s.edge else (U s.edge)⁻¹

/-- Path-ordered product (Wilson line holonomy) along a list of oriented steps. -/
def pathHolonomy {E G : Type*} [Group G] : List (OrientedStep E) → (E → G) → G
  | [], _ => 1
  | s :: rest, U => s.eval U * pathHolonomy rest U

/-- Predicate asserting that a list of oriented steps forms a contiguous path from `u` to `v`. -/
def IsValidPath {V E : Type*} (L : OrientedLattice V E) :
    V → V → List (OrientedStep E) → Prop
  | u, v, [] => u = v
  | u, v, s :: rest => s.startVertex L = u ∧ IsValidPath L (s.endVertex L) v rest

/-- Every probability Haar measure on a compact topological group is automatically
    right-invariant (unimodularity of compact groups). -/
private lemma compact_haar_isMulRightInvariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    IsMulRightInvariant μ := by
  refine ⟨fun g => ?_⟩
  have hMeas : Measurable (fun x : G => x * g) := measurable_mul_const g
  have : IsProbabilityMeasure (Measure.map (· * g) μ) :=
    ⟨by rw [Measure.map_apply hMeas .univ, Set.preimage_univ, measure_univ]⟩
  have : IsMulLeftInvariant (Measure.map (· * g) μ) :=
    isMulLeftInvariant_map_mul_right g
  have hEq : Measure.map (· * g) μ =
      haarScalarFactor (Measure.map (· * g) μ) μ • μ :=
    isMulInvariant_eq_smul_of_compactSpace (Measure.map (· * g) μ) μ
  have hUniv : (Measure.map (· * g) μ) Set.univ =
      (haarScalarFactor (Measure.map (· * g) μ) μ • μ) Set.univ :=
    congrArg (fun ν => ν Set.univ) hEq
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hUniv
  have hOne : haarScalarFactor (Measure.map (· * g) μ) μ = 1 :=
    ENNReal.coe_injective (by simpa only [ENNReal.coe_one] using hUniv.symm)
  rw [hEq, hOne, one_smul]

/-- Every probability Haar measure on a compact topological group is automatically
    inversion-invariant (`Measure.map Inv.inv μ = μ`). -/
private lemma compact_haar_isInvInvariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    IsInvInvariant μ := by
  have : IsMulRightInvariant μ := compact_haar_isMulRightInvariant μ
  have : IsProbabilityMeasure μ.inv :=
    ⟨by
      rw [Measure.inv, Measure.map_apply continuous_inv.measurable .univ, Set.preimage_univ,
        measure_univ]⟩
  have hEq : μ.inv = haarScalarFactor μ.inv μ • μ :=
    isMulInvariant_eq_smul_of_compactSpace μ.inv μ
  have hUniv : μ.inv Set.univ = (haarScalarFactor μ.inv μ • μ) Set.univ :=
    congrArg (fun ν => ν Set.univ) hEq
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hUniv
  have hOne : haarScalarFactor μ.inv μ = 1 :=
    ENNReal.coe_injective (by simpa only [ENNReal.coe_one] using hUniv.symm)
  refine ⟨?_⟩
  rw [hEq, hOne, one_smul]

/-- Measurable equivalence on `G` given by two-sided translation `u ↦ a * u * b`. -/
private def twoSidedMulEquiv {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (a b : G) : G ≃ᵐ G :=
  (MeasurableEquiv.mulLeft a).trans (MeasurableEquiv.mulRight b)

private lemma measurePreserving_twoSidedMul {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsMulRightInvariant μ] (a b : G) :
    MeasurePreserving (twoSidedMulEquiv a b) μ μ :=
  (measurePreserving_mul_right μ b).comp (measurePreserving_mul_left μ a)

/-- Measurable equivalence implementing a local gauge transformation on `E → G`. -/
private def gaugeActMeasurableEquiv {V E G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G]
    (L : OrientedLattice V E) (g : V → G) : (E → G) ≃ᵐ (E → G) :=
  MeasurableEquiv.piCongrRight fun e => twoSidedMulEquiv (g (L.src e)) (g (L.tgt e))⁻¹

private lemma measurePreserving_gaugeAct
    {V E G : Type*} [Fintype E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (L : OrientedLattice V E) (g : V → G) :
    MeasurePreserving (gaugeActMeasurableEquiv L g)
      (Measure.pi fun _ : E => μ) (Measure.pi fun _ : E => μ) := by
  have : IsMulRightInvariant μ := compact_haar_isMulRightInvariant μ
  exact measurePreserving_pi (fun _ : E => μ) (fun _ : E => μ) fun e =>
    measurePreserving_twoSidedMul μ (g (L.src e)) (g (L.tgt e))⁻¹

private lemma orientedStep_eval_gaugeAct {V E G : Type*} [Group G]
    (L : OrientedLattice V E) (g : V → G) (U : E → G) (s : OrientedStep E) :
    s.eval (gaugeAct L g U) =
      g (s.startVertex L) * s.eval U * (g (s.endVertex L))⁻¹ := by
  cases hf : s.forward with
  | true =>
    simp [OrientedStep.eval, OrientedStep.startVertex, OrientedStep.endVertex, gaugeAct, hf]
  | false =>
    simp [OrientedStep.eval, OrientedStep.startVertex, OrientedStep.endVertex, gaugeAct, hf,
      mul_assoc]

private lemma pathHolonomy_gaugeAct {V E G : Type*} [Group G]
    (L : OrientedLattice V E) (g : V → G) (U : E → G)
    {u v : V} {γ : List (OrientedStep E)} (hγ : IsValidPath L u v γ) :
    pathHolonomy γ (gaugeAct L g U) = g u * pathHolonomy γ U * (g v)⁻¹ := by
  induction γ generalizing u with
  | nil =>
    simp only [IsValidPath] at hγ
    subst hγ
    simp [pathHolonomy]
  | cons s rest ih =>
    rcases hγ with ⟨hs, hrest⟩
    subst hs
    simp only [pathHolonomy, orientedStep_eval_gaugeAct, ih hrest]
    group

/-- **Theorem 1 (Compact-Group Product Haar Local Gauge Invariance).**
    For any compact topological group `G` equipped with a probability Haar measure `μ` and any
    finite oriented lattice `L : OrientedLattice V E` with product Haar measure
    `μ_E = Measure.pi (fun _ : E => μ)`:
    1. `μ` is automatically unimodular (`IsMulRightInvariant μ`) and inversion-invariant
       (`IsInvInvariant μ`).
    2. `gaugeAct L` is a left group action of `V → G` on `E → G`.
    3. For every local gauge transformation `g : V → G`, `gaugeAct L g` strictly preserves
       `μ_E` (`Measure.map (gaugeAct L g) μ_E = μ_E`), preserves Bochner integrability, and leaves
       every `ℝ`-valued and `ℂ`-valued Bochner integral strictly invariant:
       `∫ U, Φ (gaugeAct L g U) ∂μ_E = ∫ U, Φ U ∂μ_E`.
    4. Every closed lattice loop `γ` based at `v₀` transforms covariantly as
       `pathHolonomy γ (gaugeAct L g U) = g v₀ * pathHolonomy γ U * (g v₀)⁻¹`, so every
       conjugation-invariant class function `χ` of a closed loop is pointwise gauge-invariant. -/
theorem thm_haar_lattice_local_gauge_invariance
    {V E G : Type*} [Fintype E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (L : OrientedLattice V E) :
    (IsMulRightInvariant μ ∧ IsInvInvariant μ) ∧
    (∀ U : E → G, gaugeAct L 1 U = U) ∧
    (∀ g₁ g₂ : V → G, ∀ U : E → G,
      gaugeAct L (g₁ * g₂) U = gaugeAct L g₁ (gaugeAct L g₂ U)) ∧
    (∀ g : V → G,
      Measure.map (gaugeAct L g) (Measure.pi fun _ : E => μ) = Measure.pi fun _ : E => μ) ∧
    (∀ g : V → G, ∀ Φ : (E → G) → ℝ,
      (Integrable (fun U => Φ (gaugeAct L g U)) (Measure.pi fun _ : E => μ) ↔
        Integrable Φ (Measure.pi fun _ : E => μ)) ∧
      (∫ U, Φ (gaugeAct L g U) ∂(Measure.pi fun _ : E => μ) =
        ∫ U, Φ U ∂(Measure.pi fun _ : E => μ))) ∧
    (∀ g : V → G, ∀ Φ : (E → G) → ℂ,
      (Integrable (fun U => Φ (gaugeAct L g U)) (Measure.pi fun _ : E => μ) ↔
        Integrable Φ (Measure.pi fun _ : E => μ)) ∧
      (∫ U, Φ (gaugeAct L g U) ∂(Measure.pi fun _ : E => μ) =
        ∫ U, Φ U ∂(Measure.pi fun _ : E => μ))) ∧
    (∀ g : V → G, ∀ U : E → G, ∀ v₀ : V, ∀ γ : List (OrientedStep E),
      IsValidPath L v₀ v₀ γ →
      pathHolonomy γ (gaugeAct L g U) = g v₀ * pathHolonomy γ U * (g v₀)⁻¹ ∧
      ∀ χ : G → ℂ, (∀ h x : G, χ (h * x * h⁻¹) = χ x) →
        χ (pathHolonomy γ (gaugeAct L g U)) = χ (pathHolonomy γ U)) := by
  refine ⟨⟨compact_haar_isMulRightInvariant μ, compact_haar_isInvInvariant μ⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U
    ext e
    simp [gaugeAct]
  · intro g₁ g₂ U
    ext e
    simp [gaugeAct, mul_assoc]
  · intro g
    exact (measurePreserving_gaugeAct μ L g).map_eq
  · intro g Φ
    have hmp := measurePreserving_gaugeAct μ L g
    constructor
    · exact hmp.integrable_comp_emb (gaugeActMeasurableEquiv L g).measurableEmbedding
    · exact hmp.integral_comp' Φ
  · intro g Φ
    have hmp := measurePreserving_gaugeAct μ L g
    constructor
    · exact hmp.integrable_comp_emb (gaugeActMeasurableEquiv L g).measurableEmbedding
    · exact hmp.integral_comp' Φ
  · intro g U v₀ γ hγ
    have hHol := pathHolonomy_gaugeAct L g U hγ
    refine ⟨hHol, fun χ hχ => ?_⟩
    rw [hHol, hχ]

/-! ## Section 2: Unconditional Haar Osterwalder-Schrader Reflection Positivity & Pre-Hilbert Structure -/

/-- A bounded measurable observable `f : X → E` (the `L^∞` observable algebra of a compact group
    gauge configuration space). -/
def BoundedMeasurable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [Norm E]
    (f : X → E) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x : X, ‖f x‖ ≤ C

/-- Orientation-reversing (`true ↦ u⁻¹`) or orientation-preserving (`false ↦ u`) reflection map
    on a single link variable `u : G`. -/
def linkReflectMap {G : Type*} [Group G] (flip : Bool) (u : G) : G :=
  if flip then u⁻¹ else u

/-- Partition of a finite link set `E` into positive half `Epos`, negative half `Eneg` paired via
    a reflection bijection `theta : Epos ≃ Eneg`, and crossing links `E₀`, together with per-link
    reflection orientation parity `flip : Epos → Bool`. -/
structure HalfSpacePartition (E Epos Eneg E₀ : Type*) where
  /-- Bijection decomposing `E` into `(Epos ⊕ Eneg) ⊕ E₀`. -/
  part : E ≃ (Epos ⊕ Eneg) ⊕ E₀
  /-- Reflection bijection from positive-half links to negative-half links. -/
  theta : Epos ≃ Eneg
  /-- Per-link orientation parity under time reflection (`true` = invert link, `false` = keep). -/
  flip : Epos → Bool

/-- Restrict a full lattice gauge configuration `U : E → G` to positive-half links `Epos`. -/
def HalfSpacePartition.projPos {E Epos Eneg E₀ G : Type*}
    (P : HalfSpacePartition E Epos Eneg E₀) (U : E → G) : Epos → G :=
  fun e => U (P.part.symm (Sum.inl (Sum.inl e)))

/-- Restrict a full lattice gauge configuration `U : E → G` to negative-half links `Eneg`. -/
def HalfSpacePartition.projNeg {E Epos Eneg E₀ G : Type*}
    (P : HalfSpacePartition E Epos Eneg E₀) (U : E → G) : Eneg → G :=
  fun e => U (P.part.symm (Sum.inl (Sum.inr e)))

/-- Restrict a full lattice gauge configuration `U : E → G` to crossing links `E₀`. -/
def HalfSpacePartition.projCross {E Epos Eneg E₀ G : Type*}
    (P : HalfSpacePartition E Epos Eneg E₀) (U : E → G) : E₀ → G :=
  fun e => U (P.part.symm (Sum.inr e))

/-- Reflect a negative-half link configuration `Uneg : Eneg → G` onto positive-half links
    `Epos → G`. -/
def HalfSpacePartition.reflectNeg {E Epos Eneg E₀ G : Type*} [Group G]
    (P : HalfSpacePartition E Epos Eneg E₀) (Uneg : Eneg → G) : Epos → G :=
  fun e => linkReflectMap (P.flip e) (Uneg (P.theta e))

/-- Crossing Boltzmann weight `W_cross(U) = ∑_α c_α(U₀) * conj(h_α(Θ Uneg, U₀)) * h_α(Upos, U₀)`
    in reflection-positive factorized form. -/
def crossWeight {E Epos Eneg E₀ G I : Type*} [Fintype I] [Group G]
    (P : HalfSpacePartition E Epos Eneg E₀)
    (c : I → (E₀ → G) → ℝ)
    (h : I → (Epos → G) → (E₀ → G) → ℂ)
    (U : E → G) : ℂ :=
  ∑ α : I, (c α (P.projCross U) : ℂ) *
    starRingEnd ℂ (h α (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
    h α (P.projPos U) (P.projCross U)

/-- Osterwalder-Schrader sesquilinear form `⟨F, G⟩_OS` on positive-half observables with respect
    to the product Haar measure `μ_E = Measure.pi (fun _ : E => μ)`, positive-half action weight
    `Wpos`, and crossing weight `crossWeight P c h`. -/
def osForm {E Epos Eneg E₀ G I : Type*} [Fintype E] [Fintype I] [Group G] [MeasurableSpace G]
    (μ : Measure G)
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos : (Epos → G) → ℂ)
    (c : I → (E₀ → G) → ℝ)
    (h : I → (Epos → G) → (E₀ → G) → ℂ)
    (F G_obs : (Epos → G) → ℂ) : ℂ :=
  ∫ U : E → G,
    starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
    G_obs (P.projPos U) *
    starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
    Wpos (P.projPos U) *
    crossWeight P c h U
    ∂(Measure.pi fun _ : E => μ)

/-- Zero-norm (OS null) observable subspace `{ F | BoundedMeasurable F ∧ (osForm ... F F).re = 0 }`. -/
def osNullSpace {E Epos Eneg E₀ G I : Type*} [Fintype E] [Fintype I] [Group G] [MeasurableSpace G]
    (μ : Measure G)
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos : (Epos → G) → ℂ)
    (c : I → (E₀ → G) → ℝ)
    (h : I → (Epos → G) → (E₀ → G) → ℂ) : Set ((Epos → G) → ℂ) :=
  { F | BoundedMeasurable F ∧ (osForm μ P Wpos c h F F).re = 0 }

private def linkReflectMeasurableEquiv {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    (flip : Bool) : G ≃ᵐ G :=
  match flip with
  | true => MeasurableEquiv.inv G
  | false => MeasurableEquiv.refl G

private lemma linkReflectMeasurableEquiv_apply {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G] (flip : Bool) (u : G) :
    linkReflectMeasurableEquiv flip u = linkReflectMap flip u := by
  cases flip <;> rfl

private lemma measurePreserving_linkReflect {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G]
    (μ : Measure G) [IsInvInvariant μ] (flip : Bool) :
    MeasurePreserving (linkReflectMeasurableEquiv flip) μ μ := by
  cases flip with
  | true =>
    exact ⟨measurable_inv, Measure.map_inv_eq_self μ⟩
  | false =>
    exact MeasurePreserving.id μ

private def reflectNegMeasurableEquiv {E Epos Eneg E₀ G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G]
    (P : HalfSpacePartition E Epos Eneg E₀) : (Eneg → G) ≃ᵐ (Epos → G) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Epos => G) P.theta.symm).trans
    (MeasurableEquiv.piCongrRight fun e => linkReflectMeasurableEquiv (P.flip e))

private lemma reflectNegMeasurableEquiv_apply {E Epos Eneg E₀ G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G]
    (P : HalfSpacePartition E Epos Eneg E₀) (Uneg : Eneg → G) :
    reflectNegMeasurableEquiv P Uneg = P.reflectNeg Uneg := by
  ext e
  have hTheta :
      (MeasurableEquiv.piCongrLeft (fun _ : Epos => G) P.theta.symm) Uneg e =
      Uneg (P.theta e) := by
    simpa only [Equiv.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Epos => G) P.theta.symm Uneg (P.theta e)
  change linkReflectMeasurableEquiv (P.flip e)
    ((MeasurableEquiv.piCongrLeft (fun _ : Epos => G) P.theta.symm) Uneg e) =
    linkReflectMap (P.flip e) (Uneg (P.theta e))
  rw [linkReflectMeasurableEquiv_apply, hTheta]

private lemma measurePreserving_reflectNeg {E Epos Eneg E₀ G : Type*}
    [Fintype Epos] [Fintype Eneg]
    [Group G] [MeasurableSpace G] [MeasurableInv G]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsInvInvariant μ]
    (P : HalfSpacePartition E Epos Eneg E₀) :
    MeasurePreserving (reflectNegMeasurableEquiv P)
      (Measure.pi fun _ : Eneg => μ) (Measure.pi fun _ : Epos => μ) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Epos => G) P.theta.symm)
      (Measure.pi fun _ : Eneg => μ) (Measure.pi fun _ : Epos => μ) :=
    measurePreserving_piCongrLeft (fun _ : Epos => μ) P.theta.symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun e : Epos => linkReflectMeasurableEquiv (P.flip e))
      (Measure.pi fun _ : Epos => μ) (Measure.pi fun _ : Epos => μ) :=
    measurePreserving_pi (fun _ : Epos => μ) (fun _ : Epos => μ) fun e =>
      measurePreserving_linkReflect μ (P.flip e)
  exact h2.comp h1

/-- Measure-preserving measurable equivalence decomposing `(E → G)` into
    `((Epos → G) × (Eneg → G)) × (E₀ → G)`. -/
private def splitMeasurableEquiv {E Epos Eneg E₀ G : Type*} [MeasurableSpace G]
    (P : HalfSpacePartition E Epos Eneg E₀) :
    (E → G) ≃ᵐ ((Epos → G) × (Eneg → G)) × (E₀ → G) :=
  (MeasurableEquiv.piCongrLeft (fun _ : (Epos ⊕ Eneg) ⊕ E₀ => G) P.part).trans <|
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Epos ⊕ Eneg) ⊕ E₀ => G)).trans <|
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Epos ⊕ Eneg => G)).prodCongr
        (MeasurableEquiv.refl (E₀ → G))

private lemma splitMeasurableEquiv_apply {E Epos Eneg E₀ G : Type*} [MeasurableSpace G]
    (P : HalfSpacePartition E Epos Eneg E₀) (U : E → G) :
    splitMeasurableEquiv P U = ((P.projPos U, P.projNeg U), P.projCross U) := by
  have hPart : ∀ y : (Epos ⊕ Eneg) ⊕ E₀,
      (MeasurableEquiv.piCongrLeft (fun _ : (Epos ⊕ Eneg) ⊕ E₀ => G) P.part) U y =
      U (P.part.symm y) := by
    intro y
    simpa only [Equiv.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : (Epos ⊕ Eneg) ⊕ E₀ => G)
        P.part U (P.part.symm y)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · ext e
    change (MeasurableEquiv.piCongrLeft (fun _ : (Epos ⊕ Eneg) ⊕ E₀ => G) P.part) U
      (Sum.inl (Sum.inl e)) = U (P.part.symm (Sum.inl (Sum.inl e)))
    exact hPart (Sum.inl (Sum.inl e))
  · ext e
    change (MeasurableEquiv.piCongrLeft (fun _ : (Epos ⊕ Eneg) ⊕ E₀ => G) P.part) U
      (Sum.inl (Sum.inr e)) = U (P.part.symm (Sum.inl (Sum.inr e)))
    exact hPart (Sum.inl (Sum.inr e))
  · ext e
    change (MeasurableEquiv.piCongrLeft (fun _ : (Epos ⊕ Eneg) ⊕ E₀ => G) P.part) U
      (Sum.inr e) = U (P.part.symm (Sum.inr e))
    exact hPart (Sum.inr e)

private lemma measurePreserving_split {E Epos Eneg E₀ G : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀]
    [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀) :
    MeasurePreserving (splitMeasurableEquiv P)
      (Measure.pi fun _ : E => μ)
      (((Measure.pi fun _ : Epos => μ).prod (Measure.pi fun _ : Eneg => μ)).prod
        (Measure.pi fun _ : E₀ => μ)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : (Epos ⊕ Eneg) ⊕ E₀ => G) P.part)
      (Measure.pi fun _ : E => μ)
      (Measure.pi fun _ : (Epos ⊕ Eneg) ⊕ E₀ => μ) :=
    measurePreserving_piCongrLeft (fun _ : (Epos ⊕ Eneg) ⊕ E₀ => μ) P.part
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Epos ⊕ Eneg) ⊕ E₀ => G))
      (Measure.pi fun _ : (Epos ⊕ Eneg) ⊕ E₀ => μ)
      ((Measure.pi fun _ : Epos ⊕ Eneg => μ).prod (Measure.pi fun _ : E₀ => μ)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : (Epos ⊕ Eneg) ⊕ E₀ => μ)
  have h3 : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Epos ⊕ Eneg => G)).prodCongr
        (MeasurableEquiv.refl (E₀ → G)))
      ((Measure.pi fun _ : Epos ⊕ Eneg => μ).prod (Measure.pi fun _ : E₀ => μ))
      (((Measure.pi fun _ : Epos => μ).prod (Measure.pi fun _ : Eneg => μ)).prod
        (Measure.pi fun _ : E₀ => μ)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Epos ⊕ Eneg => μ)).prod (MeasurePreserving.id _)
  exact h3.comp (h2.comp h1)

private lemma boundedMeasurable_zero {X : Type*} [MeasurableSpace X] :
    BoundedMeasurable (fun _ : X => (0 : ℂ)) :=
  ⟨measurable_const, 0, fun _ => by simp⟩

private lemma boundedMeasurable_add {X : Type*} [MeasurableSpace X]
    {f g : X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x + g x) := by
  rcases hf with ⟨hmf, Cf, hCf⟩
  rcases hg with ⟨hmg, Cg, hCg⟩
  refine ⟨hmf.add hmg, Cf + Cg, fun x => ?_⟩
  exact (norm_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))

private lemma boundedMeasurable_smul {X : Type*} [MeasurableSpace X]
    (a : ℂ) {f : X → ℂ} (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun x => a * f x) := by
  rcases hf with ⟨hmf, Cf, hCf⟩
  refine ⟨measurable_const.mul hmf, ‖a‖ * Cf, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hCf x) (norm_nonneg a)

private lemma integrable_of_boundedMeasurable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℂ}
    (hf : BoundedMeasurable f) : Integrable f ν := by
  rcases hf with ⟨hm, C, hC⟩
  exact Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma os_term_boundedMeasurable_on_prod
    {E Epos Eneg E₀ G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    {cα : (E₀ → G) → ℝ}
    {hα : (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : BoundedMeasurable cα)
    (hh : BoundedMeasurable (Function.uncurry hα))
    (hF : BoundedMeasurable F)
    (hG : BoundedMeasurable G_obs) :
    BoundedMeasurable
      (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) =>
        starRingEnd ℂ (F (P.reflectNeg p.1.2)) *
        G_obs p.1.1 *
        starRingEnd ℂ (Wpos (P.reflectNeg p.1.2)) *
        Wpos p.1.1 *
        ((cα p.2 : ℂ) *
          starRingEnd ℂ (hα (P.reflectNeg p.1.2) p.2) *
          hα p.1.1 p.2)) := by
  rcases hW with ⟨hmW, CW, hCW⟩
  rcases hc with ⟨hmc, Cc, hCc⟩
  rcases hh with ⟨hmh, Ch, hCh⟩
  rcases hF with ⟨hmF, CF, hCF⟩
  rcases hG with ⟨hmG, CG, hCG⟩
  have hmPos : Measurable (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hmNegRef :
      Measurable (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) => P.reflectNeg p.1.2) := by
    have hEq : (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) => P.reflectNeg p.1.2) =
        fun p => reflectNegMeasurableEquiv P p.1.2 := by
      ext p e
      exact (congrFun (reflectNegMeasurableEquiv_apply P p.1.2) e).symm
    rw [hEq]
    exact (reflectNegMeasurableEquiv P).measurable.comp (measurable_snd.comp measurable_fst)
  have hmCross : Measurable (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) => p.2) := measurable_snd
  have hmConj : Measurable (starRingEnd ℂ : ℂ → ℂ) := Complex.continuous_conj.measurable
  have hm1 : Measurable (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) =>
      starRingEnd ℂ (F (P.reflectNeg p.1.2))) := hmConj.comp (hmF.comp hmNegRef)
  have hm2 : Measurable (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) => G_obs p.1.1) :=
    hmG.comp hmPos
  have hm3 : Measurable (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) =>
      starRingEnd ℂ (Wpos (P.reflectNeg p.1.2))) := hmConj.comp (hmW.comp hmNegRef)
  have hm4 : Measurable (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) => Wpos p.1.1) :=
    hmW.comp hmPos
  have hm5 : Measurable (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) => (cα p.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hmc.comp hmCross)
  have hm6 : Measurable (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) =>
      starRingEnd ℂ (hα (P.reflectNeg p.1.2) p.2)) :=
    hmConj.comp (hmh.comp (hmNegRef.prodMk hmCross))
  have hm7 : Measurable (fun p : ((Epos → G) × (Eneg → G)) × (E₀ → G) => hα p.1.1 p.2) :=
    hmh.comp (hmPos.prodMk hmCross)
  refine ⟨(((hm1.mul hm2).mul hm3).mul hm4).mul ((hm5.mul hm6).mul hm7),
    max CF 0 * max CG 0 * max CW 0 * max CW 0 * (max Cc 0 * max Ch 0 * max Ch 0), fun p => ?_⟩
  have h1 : ‖starRingEnd ℂ (F (P.reflectNeg p.1.2))‖ ≤ max CF 0 := by
    rw [RCLike.norm_conj]
    exact (hCF _).trans (le_max_left _ _)
  have h2 : ‖G_obs p.1.1‖ ≤ max CG 0 := (hCG _).trans (le_max_left _ _)
  have h3 : ‖starRingEnd ℂ (Wpos (P.reflectNeg p.1.2))‖ ≤ max CW 0 := by
    rw [RCLike.norm_conj]
    exact (hCW _).trans (le_max_left _ _)
  have h4 : ‖Wpos p.1.1‖ ≤ max CW 0 := (hCW _).trans (le_max_left _ _)
  have h5 : ‖(cα p.2 : ℂ)‖ ≤ max Cc 0 := by
    rw [Complex.norm_real]
    exact (hCc _).trans (le_max_left _ _)
  have h6 : ‖starRingEnd ℂ (hα (P.reflectNeg p.1.2) p.2)‖ ≤ max Ch 0 := by
    rw [RCLike.norm_conj]
    exact (hCh (P.reflectNeg p.1.2, p.2)).trans (le_max_left _ _)
  have h7 : ‖hα p.1.1 p.2‖ ≤ max Ch 0 := (hCh (p.1.1, p.2)).trans (le_max_left _ _)
  simp only [norm_mul]
  gcongr

private lemma os_single_term_factorization
    {E Epos Eneg E₀ G : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    {cα : (E₀ → G) → ℝ}
    {hα : (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : BoundedMeasurable cα)
    (hh : BoundedMeasurable (Function.uncurry hα))
    (hF : BoundedMeasurable F)
    (hG : BoundedMeasurable G_obs) :
    (∫ U : E → G,
      starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
      G_obs (P.projPos U) *
      starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
      Wpos (P.projPos U) *
      ((cα (P.projCross U) : ℂ) *
        starRingEnd ℂ (hα (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
        hα (P.projPos U) (P.projCross U))
      ∂(Measure.pi fun _ : E => μ)) =
    ∫ U₀ : E₀ → G,
      (cα U₀ : ℂ) *
        starRingEnd ℂ (∫ Upos : Epos → G, F Upos * Wpos Upos * hα Upos U₀
          ∂(Measure.pi fun _ : Epos => μ)) *
        (∫ Upos : Epos → G, G_obs Upos * Wpos Upos * hα Upos U₀
          ∂(Measure.pi fun _ : Epos => μ))
      ∂(Measure.pi fun _ : E₀ => μ) := by
  have : IsInvInvariant μ := compact_haar_isInvInvariant μ
  let μpos : Measure (Epos → G) := Measure.pi fun _ : Epos => μ
  let μneg : Measure (Eneg → G) := Measure.pi fun _ : Eneg => μ
  let μ₀ : Measure (E₀ → G) := Measure.pi fun _ : E₀ => μ
  let fProd : ((Epos → G) × (Eneg → G)) × (E₀ → G) → ℂ := fun p =>
    starRingEnd ℂ (F (P.reflectNeg p.1.2)) *
    G_obs p.1.1 *
    starRingEnd ℂ (Wpos (P.reflectNeg p.1.2)) *
    Wpos p.1.1 *
    ((cα p.2 : ℂ) *
      starRingEnd ℂ (hα (P.reflectNeg p.1.2) p.2) *
      hα p.1.1 p.2)
  have hSplit :
      (∫ U : E → G, fProd (splitMeasurableEquiv P U) ∂(Measure.pi fun _ : E => μ)) =
      ∫ p : ((Epos → G) × (Eneg → G)) × (E₀ → G), fProd p ∂((μpos.prod μneg).prod μ₀) :=
    (measurePreserving_split μ P).integral_comp' fProd
  have hIntProd : Integrable fProd ((μpos.prod μneg).prod μ₀) :=
    integrable_of_boundedMeasurable
      (os_term_boundedMeasurable_on_prod P hW hc hh hF hG)
  have hEqFn :
      (fun U : E → G =>
        starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
        G_obs (P.projPos U) *
        starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
        Wpos (P.projPos U) *
        ((cα (P.projCross U) : ℂ) *
          starRingEnd ℂ (hα (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
          hα (P.projPos U) (P.projCross U))) =
      fun U : E → G => fProd (splitMeasurableEquiv P U) := by
    ext U
    simp only [fProd, splitMeasurableEquiv_apply]
  rw [hEqFn, hSplit, MeasureTheory.integral_prod_symm fProd hIntProd]
  congr 1
  ext U₀
  have hRewr :
      (fun q : (Epos → G) × (Eneg → G) => fProd (q, U₀)) =
      fun q : (Epos → G) × (Eneg → G) =>
        (cα U₀ : ℂ) *
          ((G_obs q.1 * Wpos q.1 * hα q.1 U₀) *
            starRingEnd ℂ
              (F (P.reflectNeg q.2) * Wpos (P.reflectNeg q.2) * hα (P.reflectNeg q.2) U₀)) := by
    ext q
    simp only [fProd, map_mul]
    ring
  rw [hRewr, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_prod_mul
      (f := fun Upos : Epos → G => G_obs Upos * Wpos Upos * hα Upos U₀)
      (g := fun Uneg : Eneg → G =>
        starRingEnd ℂ
          (F (P.reflectNeg Uneg) * Wpos (P.reflectNeg Uneg) * hα (P.reflectNeg Uneg) U₀))]
  have hRef :
      (∫ Uneg : Eneg → G,
        starRingEnd ℂ
          (F (P.reflectNeg Uneg) * Wpos (P.reflectNeg Uneg) * hα (P.reflectNeg Uneg) U₀) ∂μneg) =
      ∫ Upos : Epos → G, starRingEnd ℂ (F Upos * Wpos Upos * hα Upos U₀) ∂μpos := by
    have hEq :
        (fun Uneg : Eneg → G =>
          starRingEnd ℂ
            (F (P.reflectNeg Uneg) * Wpos (P.reflectNeg Uneg) * hα (P.reflectNeg Uneg) U₀)) =
        fun Uneg : Eneg → G =>
          (fun Upos : Epos → G => starRingEnd ℂ (F Upos * Wpos Upos * hα Upos U₀))
            (reflectNegMeasurableEquiv P Uneg) := by
      ext Uneg
      rw [reflectNegMeasurableEquiv_apply]
    rw [hEq]
    exact (measurePreserving_reflectNeg μ P).integral_comp'
      (fun Upos : Epos → G => starRingEnd ℂ (F Upos * Wpos Upos * hα Upos U₀))
  rw [hRef, integral_conj]
  ring

private lemma osForm_factorization
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    {c : I → (E₀ → G) → ℝ}
    {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F)
    (hG : BoundedMeasurable G_obs) :
    osForm μ P Wpos c h F G_obs =
      ∑ α : I, ∫ U₀ : E₀ → G,
        (c α U₀ : ℂ) *
          starRingEnd ℂ (∫ Upos : Epos → G, F Upos * Wpos Upos * h α Upos U₀
            ∂(Measure.pi fun _ : Epos => μ)) *
          (∫ Upos : Epos → G, G_obs Upos * Wpos Upos * h α Upos U₀
            ∂(Measure.pi fun _ : Epos => μ))
        ∂(Measure.pi fun _ : E₀ => μ) := by
  have : IsInvInvariant μ := compact_haar_isInvInvariant μ
  unfold osForm crossWeight
  have hDist :
      (fun U : E → G =>
        starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
        G_obs (P.projPos U) *
        starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
        Wpos (P.projPos U) *
        ∑ α : I, (c α (P.projCross U) : ℂ) *
          starRingEnd ℂ (h α (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
          h α (P.projPos U) (P.projCross U)) =
      fun U : E → G =>
        ∑ α : I,
          starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
          G_obs (P.projPos U) *
          starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
          Wpos (P.projPos U) *
          ((c α (P.projCross U) : ℂ) *
            starRingEnd ℂ (h α (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
            h α (P.projPos U) (P.projCross U)) := by
    ext U
    rw [Finset.mul_sum]
  rw [hDist, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    exact os_single_term_factorization μ P hW (hc α) (hh α) hF hG
  · intro α _
    let fProd : ((Epos → G) × (Eneg → G)) × (E₀ → G) → ℂ := fun p =>
      starRingEnd ℂ (F (P.reflectNeg p.1.2)) *
      G_obs p.1.1 *
      starRingEnd ℂ (Wpos (P.reflectNeg p.1.2)) *
      Wpos p.1.1 *
      ((c α p.2 : ℂ) *
        starRingEnd ℂ (h α (P.reflectNeg p.1.2) p.2) *
        h α p.1.1 p.2)
    have hProdInt : Integrable fProd
        (((Measure.pi fun _ : Epos => μ).prod (Measure.pi fun _ : Eneg => μ)).prod
          (Measure.pi fun _ : E₀ => μ)) :=
      integrable_of_boundedMeasurable
        (os_term_boundedMeasurable_on_prod P hW (hc α) (hh α) hF hG)
    have hComp : Integrable (fProd ∘ splitMeasurableEquiv P) (Measure.pi fun _ : E => μ) :=
      ((measurePreserving_split μ P).integrable_comp_emb
        (splitMeasurableEquiv P).measurableEmbedding).mpr hProdInt
    have hEqFn :
        (fun U : E → G =>
          starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
          G_obs (P.projPos U) *
          starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
          Wpos (P.projPos U) *
          ((c α (P.projCross U) : ℂ) *
            starRingEnd ℂ (h α (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
            h α (P.projPos U) (P.projCross U))) =
        fProd ∘ splitMeasurableEquiv P := by
      ext U
      simp only [Function.comp_apply, fProd, splitMeasurableEquiv_apply]
    rwa [hEqFn]

private lemma osForm_self_eq_ofReal
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F : (Epos → G) → ℂ}
    {c : I → (E₀ → G) → ℝ}
    {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F) :
    osForm μ P Wpos c h F F =
      ((∑ α : I, ∫ U₀ : E₀ → G,
        c α U₀ *
          Complex.normSq (∫ Upos : Epos → G, F Upos * Wpos Upos * h α Upos U₀
            ∂(Measure.pi fun _ : Epos => μ))
        ∂(Measure.pi fun _ : E₀ => μ) : ℝ) : ℂ) := by
  rw [osForm_factorization μ P hW hc hh hF hF, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← integral_complex_ofReal]
  congr 1
  ext U₀
  rw [Complex.ofReal_mul, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.normSq_eq_norm_sq]

private lemma osForm_self_nonneg
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F : (Epos → G) → ℂ}
    {c : I → (E₀ → G) → ℝ}
    {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F) :
    0 ≤ (osForm μ P Wpos c h F F).re ∧ (osForm μ P Wpos c h F F).im = 0 := by
  rw [osForm_self_eq_ofReal μ P hW hc hh hF, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨Finset.sum_nonneg fun α _ => ?_, rfl⟩
  exact MeasureTheory.integral_nonneg fun U₀ =>
    mul_nonneg (hcPos α U₀) (Complex.normSq_nonneg _)

private lemma osForm_conj_symm
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    {c : I → (E₀ → G) → ℝ}
    {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F)
    (hG : BoundedMeasurable G_obs) :
    osForm μ P Wpos c h G_obs F = starRingEnd ℂ (osForm μ P Wpos c h F G_obs) := by
  rw [osForm_factorization μ P hW hc hh hG hF, osForm_factorization μ P hW hc hh hF hG,
    _root_.map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← integral_conj]
  congr 1
  ext U₀
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

private lemma osForm_integrable_total
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    {c : I → (E₀ → G) → ℝ}
    {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F)
    (hG : BoundedMeasurable G_obs) :
    Integrable (fun U : E → G =>
      starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
      G_obs (P.projPos U) *
      starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
      Wpos (P.projPos U) *
      crossWeight P c h U) (Measure.pi fun _ : E => μ) := by
  have : IsInvInvariant μ := compact_haar_isInvInvariant μ
  have hDist :
      (fun U : E → G =>
        starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
        G_obs (P.projPos U) *
        starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
        Wpos (P.projPos U) *
        crossWeight P c h U) =
      fun U : E → G =>
        ∑ α : I,
          starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
          G_obs (P.projPos U) *
          starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
          Wpos (P.projPos U) *
          ((c α (P.projCross U) : ℂ) *
            starRingEnd ℂ (h α (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
            h α (P.projPos U) (P.projCross U)) := by
    ext U
    unfold crossWeight
    rw [Finset.mul_sum]
  rw [hDist]
  refine MeasureTheory.integrable_finsetSum _ fun α _ => ?_
  let fProd : ((Epos → G) × (Eneg → G)) × (E₀ → G) → ℂ := fun p =>
    starRingEnd ℂ (F (P.reflectNeg p.1.2)) *
    G_obs p.1.1 *
    starRingEnd ℂ (Wpos (P.reflectNeg p.1.2)) *
    Wpos p.1.1 *
    ((c α p.2 : ℂ) *
      starRingEnd ℂ (h α (P.reflectNeg p.1.2) p.2) *
      h α p.1.1 p.2)
  have hProdInt : Integrable fProd
      (((Measure.pi fun _ : Epos => μ).prod (Measure.pi fun _ : Eneg => μ)).prod
        (Measure.pi fun _ : E₀ => μ)) :=
    integrable_of_boundedMeasurable
      (os_term_boundedMeasurable_on_prod P hW (hc α) (hh α) hF hG)
  have hComp : Integrable (fProd ∘ splitMeasurableEquiv P) (Measure.pi fun _ : E => μ) :=
    ((measurePreserving_split μ P).integrable_comp_emb
      (splitMeasurableEquiv P).measurableEmbedding).mpr hProdInt
  have hEqFn :
      (fun U : E → G =>
        starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
        G_obs (P.projPos U) *
        starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
        Wpos (P.projPos U) *
        ((c α (P.projCross U) : ℂ) *
          starRingEnd ℂ (h α (P.reflectNeg (P.projNeg U)) (P.projCross U)) *
          h α (P.projPos U) (P.projCross U))) =
      fProd ∘ splitMeasurableEquiv P := by
    ext U
    simp only [Function.comp_apply, fProd, splitMeasurableEquiv_apply]
  rwa [hEqFn]

private lemma osForm_add_right
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G₁ G₂ : (Epos → G) → ℂ}
    {c : I → (E₀ → G) → ℝ}
    {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F)
    (hG₁ : BoundedMeasurable G₁)
    (hG₂ : BoundedMeasurable G₂) :
    osForm μ P Wpos c h F (fun u => G₁ u + G₂ u) =
      osForm μ P Wpos c h F G₁ + osForm μ P Wpos c h F G₂ := by
  unfold osForm
  have hEq :
      (fun U : E → G =>
        starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
        (G₁ (P.projPos U) + G₂ (P.projPos U)) *
        starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
        Wpos (P.projPos U) *
        crossWeight P c h U) =
      fun U : E → G =>
        (starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
          G₁ (P.projPos U) *
          starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
          Wpos (P.projPos U) *
          crossWeight P c h U) +
        (starRingEnd ℂ (F (P.reflectNeg (P.projNeg U))) *
          G₂ (P.projPos U) *
          starRingEnd ℂ (Wpos (P.reflectNeg (P.projNeg U))) *
          Wpos (P.projPos U) *
          crossWeight P c h U) := by
    ext U
    ring
  rw [hEq]
  exact MeasureTheory.integral_add
    (osForm_integrable_total μ P hW hc hh hF hG₁)
    (osForm_integrable_total μ P hW hc hh hF hG₂)

private lemma osForm_smul_right
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype I] [Group G] [MeasurableSpace G]
    (μ : Measure G)
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos F G_obs : (Epos → G) → ℂ)
    (c : I → (E₀ → G) → ℝ)
    (h : I → (Epos → G) → (E₀ → G) → ℂ)
    (a : ℂ) :
    osForm μ P Wpos c h F (fun u => a * G_obs u) = a * osForm μ P Wpos c h F G_obs := by
  unfold osForm
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  ext U
  ring

private lemma osForm_add_left
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F₁ F₂ G_obs : (Epos → G) → ℂ}
    {c : I → (E₀ → G) → ℝ}
    {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF₁ : BoundedMeasurable F₁)
    (hF₂ : BoundedMeasurable F₂)
    (hG : BoundedMeasurable G_obs) :
    osForm μ P Wpos c h (fun u => F₁ u + F₂ u) G_obs =
      osForm μ P Wpos c h F₁ G_obs + osForm μ P Wpos c h F₂ G_obs := by
  rw [osForm_conj_symm μ P hW hc hh hG (boundedMeasurable_add hF₁ hF₂),
    osForm_add_right μ P hW hc hh hG hF₁ hF₂, map_add,
    ← osForm_conj_symm μ P hW hc hh hG hF₁,
    ← osForm_conj_symm μ P hW hc hh hG hF₂]

private lemma osForm_smul_left
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype I] [Group G] [MeasurableSpace G]
    (μ : Measure G)
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos F G_obs : (Epos → G) → ℂ)
    (c : I → (E₀ → G) → ℝ)
    (h : I → (Epos → G) → (E₀ → G) → ℂ)
    (a : ℂ) :
    osForm μ P Wpos c h (fun u => a * F u) G_obs =
      starRingEnd ℂ a * osForm μ P Wpos c h F G_obs := by
  unfold osForm
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  ext U
  simp only [map_mul]
  ring

private lemma osForm_cauchy_schwarz
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    {Wpos F G_obs : (Epos → G) → ℂ}
    {c : I → (E₀ → G) → ℝ}
    {h : I → (Epos → G) → (E₀ → G) → ℂ}
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (hF : BoundedMeasurable F)
    (hG : BoundedMeasurable G_obs) :
    ‖osForm μ P Wpos c h F G_obs‖ ^ 2 ≤
      (osForm μ P Wpos c h F F).re * (osForm μ P Wpos c h G_obs G_obs).re := by
  set z : ℂ := osForm μ P Wpos c h F G_obs
  set d : ℝ := (osForm μ P Wpos c h F F).re
  set a : ℝ := (osForm μ P Wpos c h G_obs G_obs).re
  set b : ℝ := ‖z‖ ^ 2
  have ha0 : 0 ≤ a := (osForm_self_nonneg μ P hW hc hcPos hh hG).1
  have hb0 : 0 ≤ b := sq_nonneg _
  have hQuad : ∀ t : ℝ, 0 ≤ d + 2 * t * b + t ^ 2 * b * a := by
    intro t
    set s : ℂ := (t : ℂ) * starRingEnd ℂ z
    have hGs : BoundedMeasurable (fun u => s * G_obs u) := boundedMeasurable_smul s hG
    have hFG : BoundedMeasurable (fun u => F u + s * G_obs u) := boundedMeasurable_add hF hGs
    have hPos := (osForm_self_nonneg μ P hW hc hcPos hh hFG).1
    have hExp :
        osForm μ P Wpos c h (fun u => F u + s * G_obs u) (fun u => F u + s * G_obs u) =
        osForm μ P Wpos c h F F + s * z + starRingEnd ℂ s * starRingEnd ℂ z +
          (starRingEnd ℂ s * s) * osForm μ P Wpos c h G_obs G_obs := by
      rw [osForm_add_left μ P hW hc hh hF hGs hFG,
        osForm_add_right μ P hW hc hh hF hF hGs,
        osForm_add_right μ P hW hc hh hGs hF hGs,
        osForm_smul_right, osForm_smul_left, osForm_smul_left, osForm_smul_right,
        osForm_conj_symm μ P hW hc hh hF hG]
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
    have hImG : (osForm μ P Wpos c h G_obs G_obs).im = 0 :=
      (osForm_self_nonneg μ P hW hc hcPos hh hG).2
    have hRe :
        (osForm μ P Wpos c h (fun u => F u + s * G_obs u) (fun u => F u + s * G_obs u)).re =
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
      have hSimp : d + 2 * (-(d + 1) / (2 * b)) * b + (-(d + 1) / (2 * b)) ^ 2 * b * 0 = -1 := by
        field_simp [hbPos.ne']
        ring
      linarith
    rw [hbEq, ← haEq]
    norm_num
  · have hEval := hQuad (-1 / a)
    have hSimp : d + 2 * (-1 / a) * b + (-1 / a) ^ 2 * b * a = d - b / a := by
      field_simp [haPos.ne']
      ring
    have hSub : 0 ≤ d - b / a := by linarith
    have hDiv : b / a ≤ d := by linarith
    exact (div_le_iff₀ haPos).mp hDiv

/-- **Theorem 2 (Unconditional Haar Osterwalder-Schrader Reflection Positivity & Pre-Hilbert Structure).**
    For any compact topological group `G` with probability Haar measure `μ`, any finite half-space
    partition `P : HalfSpacePartition E Epos Eneg E₀` with reflection bijection `theta : Epos ≃ Eneg`
    and per-link orientation parity `flip : Epos → Bool`, any bounded measurable positive-half action
    weight `Wpos`, and any finite positive crossing-weight decomposition
    `crossWeight P c h U = ∑_α c_α(U₀) conj(h_α(Θ Uneg, U₀)) h_α(Upos, U₀)` with `c_α ≥ 0`:
    1. Exact Fubini factorization of `osForm` into `∑_α ∫_{U₀} c_α(U₀) conj(I_α(F, U₀)) I_α(G, U₀) dμ₀`.
    2. Unconditional reflection positivity: `0 ≤ (osForm F F).re` and `(osForm F F).im = 0`.
    3. Hermitian symmetry and exact OS Cauchy-Schwarz:
       `‖osForm F G‖^2 ≤ (osForm F F).re * (osForm G G).re`.
    4. Zero-norm subspace closure (`0 ∈ N`, `F₁ + F₂ ∈ N`, `a • F ∈ N`, orthogonality to all
       observables, and well-definedness of `osForm` on quotient classes `F₁ - F₂ ∈ N`). -/
theorem thm_haar_reflection_positivity_and_os_semidefinite
    {E Epos Eneg E₀ G I : Type*}
    [Fintype E] [Fintype Epos] [Fintype Eneg] [Fintype E₀] [Fintype I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (P : HalfSpacePartition E Epos Eneg E₀)
    (Wpos : (Epos → G) → ℂ)
    (c : I → (E₀ → G) → ℝ)
    (h : I → (Epos → G) → (E₀ → G) → ℂ)
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α))) :
    (∀ F G_obs : (Epos → G) → ℂ, BoundedMeasurable F → BoundedMeasurable G_obs →
      osForm μ P Wpos c h F G_obs =
        ∑ α : I, ∫ U₀ : E₀ → G,
          (c α U₀ : ℂ) *
            starRingEnd ℂ (∫ Upos : Epos → G, F Upos * Wpos Upos * h α Upos U₀
              ∂(Measure.pi fun _ : Epos => μ)) *
            (∫ Upos : Epos → G, G_obs Upos * Wpos Upos * h α Upos U₀
              ∂(Measure.pi fun _ : Epos => μ))
          ∂(Measure.pi fun _ : E₀ => μ)) ∧
    (∀ F : (Epos → G) → ℂ, BoundedMeasurable F →
      0 ≤ (osForm μ P Wpos c h F F).re ∧ (osForm μ P Wpos c h F F).im = 0) ∧
    (∀ F G_obs : (Epos → G) → ℂ, BoundedMeasurable F → BoundedMeasurable G_obs →
      osForm μ P Wpos c h G_obs F = starRingEnd ℂ (osForm μ P Wpos c h F G_obs) ∧
      ‖osForm μ P Wpos c h F G_obs‖ ^ 2 ≤
        (osForm μ P Wpos c h F F).re * (osForm μ P Wpos c h G_obs G_obs).re) ∧
    ((fun _ : Epos → G => (0 : ℂ)) ∈ osNullSpace μ P Wpos c h ∧
      (∀ F₁ F₂ : (Epos → G) → ℂ,
        F₁ ∈ osNullSpace μ P Wpos c h → F₂ ∈ osNullSpace μ P Wpos c h →
        (fun u => F₁ u + F₂ u) ∈ osNullSpace μ P Wpos c h) ∧
      (∀ (a : ℂ) (F : (Epos → G) → ℂ),
        F ∈ osNullSpace μ P Wpos c h →
        (fun u => a * F u) ∈ osNullSpace μ P Wpos c h) ∧
      (∀ F G_obs : (Epos → G) → ℂ,
        F ∈ osNullSpace μ P Wpos c h → BoundedMeasurable G_obs →
        osForm μ P Wpos c h F G_obs = 0 ∧ osForm μ P Wpos c h G_obs F = 0) ∧
      (∀ F₁ F₂ G₁ G₂ : (Epos → G) → ℂ,
        BoundedMeasurable F₁ → BoundedMeasurable F₂ →
        BoundedMeasurable G₁ → BoundedMeasurable G₂ →
        (fun u => F₁ u - F₂ u) ∈ osNullSpace μ P Wpos c h →
        (fun u => G₁ u - G₂ u) ∈ osNullSpace μ P Wpos c h →
        osForm μ P Wpos c h F₁ G₁ = osForm μ P Wpos c h F₂ G₂)) := by
  have hNullOrtho : ∀ F G_obs : (Epos → G) → ℂ,
      F ∈ osNullSpace μ P Wpos c h → BoundedMeasurable G_obs →
      osForm μ P Wpos c h F G_obs = 0 ∧ osForm μ P Wpos c h G_obs F = 0 := by
    intro F G_obs hF hG
    have hCS := osForm_cauchy_schwarz μ P hW hc hcPos hh hF.1 hG
    rw [hF.2, zero_mul] at hCS
    have hNormZero : ‖osForm μ P Wpos c h F G_obs‖ = 0 := by
      nlinarith [norm_nonneg (osForm μ P Wpos c h F G_obs)]
    have hZero : osForm μ P Wpos c h F G_obs = 0 := norm_eq_zero.mp hNormZero
    refine ⟨hZero, ?_⟩
    rw [osForm_conj_symm μ P hW hc hh hF.1 hG, hZero, map_zero]
  refine ⟨fun F G_obs hF hG => osForm_factorization μ P hW hc hh hF hG,
    fun F hF => osForm_self_nonneg μ P hW hc hcPos hh hF,
    fun F G_obs hF hG =>
      ⟨osForm_conj_symm μ P hW hc hh hF hG,
        osForm_cauchy_schwarz μ P hW hc hcPos hh hF hG⟩,
    ?_, ?_, ?_, hNullOrtho, ?_⟩
  · refine ⟨boundedMeasurable_zero, ?_⟩
    have h0 : osForm μ P Wpos c h (fun _ => 0) (fun _ => 0) = 0 := by
      unfold osForm
      simp
    simp [h0]
  · intro F₁ F₂ h₁ h₂
    refine ⟨boundedMeasurable_add h₁.1 h₂.1, ?_⟩
    have hAdd :
        osForm μ P Wpos c h (fun u => F₁ u + F₂ u) (fun u => F₁ u + F₂ u) =
        osForm μ P Wpos c h F₁ F₁ + osForm μ P Wpos c h F₁ F₂ +
        osForm μ P Wpos c h F₂ F₁ + osForm μ P Wpos c h F₂ F₂ := by
      rw [osForm_add_left μ P hW hc hh h₁.1 h₂.1 (boundedMeasurable_add h₁.1 h₂.1),
        osForm_add_right μ P hW hc hh h₁.1 h₁.1 h₂.1,
        osForm_add_right μ P hW hc hh h₂.1 h₁.1 h₂.1]
      ring
    rw [hAdd, (hNullOrtho F₁ F₂ h₁ h₂.1).1, (hNullOrtho F₁ F₂ h₁ h₂.1).2]
    simp [h₁.2, h₂.2]
  · intro a F hF
    refine ⟨boundedMeasurable_smul a hF.1, ?_⟩
    rw [osForm_smul_left, osForm_smul_right]
    have hSelf : osForm μ P Wpos c h F F = 0 :=
      Complex.ext hF.2 (osForm_self_nonneg μ P hW hc hcPos hh hF.1).2
    simp [hSelf]
  · intro F₁ F₂ G₁ G₂ _hF₁ hF₂ _hG₁ hG₂ hDF hDG
    have hEqF : F₁ = fun u => F₂ u + (F₁ u - F₂ u) := by ext u; ring
    have hEqG : G₁ = fun u => G₂ u + (G₁ u - G₂ u) := by ext u; ring
    rw [hEqF, hEqG]
    rw [osForm_add_left μ P hW hc hh hF₂ hDF.1 (boundedMeasurable_add hG₂ hDG.1),
      osForm_add_right μ P hW hc hh hF₂ hG₂ hDG.1,
      (hNullOrtho _ _ hDG hF₂).2,
      (hNullOrtho _ _ hDF (boundedMeasurable_add hG₂ hDG.1)).1]
    simp

/-! ## Section 3: Full Abstract Kotecký-Preiss / Dobrushin Polymer Cluster Expansion Theorem -/

/-- Pairwise compatibility of a finite set of polymers `Γ` under incompatibility relation
    `incompat`: no two distinct elements of `Γ` are incompatible. -/
def Compatible {Poly : Type*} (incompat : Poly → Poly → Prop) (Γ : Finset Poly) : Prop :=
  ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → ¬ incompat γ₁ γ₂

instance decidableCompatible {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat] (Γ : Finset Poly) :
    Decidable (Compatible incompat Γ) := by
  unfold Compatible
  infer_instance

/-- Incompatible neighborhood of polymer `γ` inside a finite polymer volume `Λ`. -/
def incompatNbr {Poly : Type*} (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (Λ : Finset Poly) (γ : Poly) : Finset Poly :=
  Λ.filter (incompat γ)

/-- Abstract polymer partition function `Z(Λ) = ∑_{Γ ⊆ Λ compatible} ∏_{γ ∈ Γ} z(γ)`. -/
def polymerZ {Poly : Type*} [DecidableEq Poly] (incompat : Poly → Poly → Prop)
    [DecidableRel incompat] (z : Poly → ℂ) (Λ : Finset Poly) : ℂ :=
  ∑ Γ ∈ Λ.powerset.filter (Compatible incompat), ∏ γ ∈ Γ, z γ

/-- Kotecký-Preiss (1986) convergence criterion on a finite polymer volume `Λ₀`:
    for every `γ ∈ Λ₀`, `∑_{γ' ∈ N_{Λ₀}(γ)} ‖z(γ')‖ exp(a(γ')) ≤ a(γ)`. -/
def KoteckyPreissCond {Poly : Type*} (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (z : Poly → ℂ) (a : Poly → ℝ) (Λ₀ : Finset Poly) : Prop :=
  ∀ γ ∈ Λ₀, ∑ γ' ∈ incompatNbr incompat Λ₀ γ, ‖z γ'‖ * Real.exp (a γ') ≤ a γ

private lemma polymerZ_empty {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat] (z : Poly → ℂ) :
    polymerZ incompat z ∅ = 1 := by
  have hFilt : (∅ : Finset Poly).powerset.filter (Compatible incompat) = {∅} := by
    ext Γ
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
      and_iff_left_iff_imp]
    intro hΓ
    subst hΓ
    intro γ₁ h₁
    exact (Finset.notMem_empty γ₁ h₁).elim
  rw [polymerZ, hFilt, Finset.sum_singleton, Finset.prod_empty]

private lemma polymerZ_recursion {Poly : Type*} [DecidableEq Poly]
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
        simp only [incompatNbr, Finset.mem_filter] at hInc
        exact hComp γ hMem δ hδΓ hNe.symm hInc.2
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

private lemma kp_cond_subset {Poly : Type*} (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (z : Poly → ℂ) (a : Poly → ℝ) {Λ Λ₀ : Finset Poly} (hSub : Λ ⊆ Λ₀)
    (hKP : KoteckyPreissCond incompat z a Λ₀) :
    KoteckyPreissCond incompat z a Λ := by
  intro γ hγ
  have hNbrSub : incompatNbr incompat Λ γ ⊆ incompatNbr incompat Λ₀ γ :=
    Finset.filter_subset_filter _ hSub
  have hLe :
      ∑ γ' ∈ incompatNbr incompat Λ γ, ‖z γ'‖ * Real.exp (a γ') ≤
      ∑ γ' ∈ incompatNbr incompat Λ₀ γ, ‖z γ'‖ * Real.exp (a γ') :=
    Finset.sum_le_sum_of_subset_of_nonneg hNbrSub fun γ' _ _ =>
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  exact hLe.trans (hKP γ (hSub hγ))

private lemma kp_telescoping_ratio {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (z : Poly → ℂ) (a : Poly → ℝ) (Λ₀ : Finset Poly) (n : ℕ)
    (hIH : ∀ Δ : Finset Poly, Δ.card ≤ n → Δ ⊆ Λ₀ →
      ∀ δ ∈ Δ, ‖polymerZ incompat z (Δ.erase δ)‖ ≤
        Real.exp (‖z δ‖ * Real.exp (a δ)) * ‖polymerZ incompat z Δ‖) :
    ∀ {A B : Finset Poly}, B.card ≤ n → B ⊆ Λ₀ → A ⊆ B →
      ‖polymerZ incompat z A‖ ≤
        Real.exp (∑ δ ∈ B \ A, ‖z δ‖ * Real.exp (a δ)) * ‖polymerZ incompat z B‖ := by
  intro A B
  suffices ∀ k : ℕ, ∀ B : Finset Poly, (B \ A).card = k → B.card ≤ n → B ⊆ Λ₀ → A ⊆ B →
      ‖polymerZ incompat z A‖ ≤
        Real.exp (∑ δ ∈ B \ A, ‖z δ‖ * Real.exp (a δ)) * ‖polymerZ incompat z B‖ by
    exact this (B \ A).card B rfl
  intro k
  induction k with
  | zero =>
    intro B hCard _ _ hAB
    have hEmpty : B \ A = ∅ := Finset.card_eq_zero.mp hCard
    have hEq : A = B := Finset.Subset.antisymm hAB (Finset.sdiff_eq_empty_iff_subset.mp hEmpty)
    subst hEq
    simp
  | succ m ih =>
    intro B hCard hBcard hBsub hAB
    have hNonempty : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
    rcases hNonempty with ⟨δ, hδ⟩
    have hδB : δ ∈ B := (Finset.mem_sdiff.mp hδ).1
    have hδNotA : δ ∉ A := (Finset.mem_sdiff.mp hδ).2
    let B' := B.erase δ
    have hSub' : A ⊆ B' := Finset.subset_erase.mpr ⟨hAB, hδNotA⟩
    have hB'sub : B' ⊆ Λ₀ := (Finset.erase_subset δ B).trans hBsub
    have hB'card : B'.card ≤ n := (Finset.card_erase_le).trans hBcard
    have hDiffEq : B' \ A = (B \ A).erase δ := by
      ext x
      simp only [B', Finset.mem_sdiff, Finset.mem_erase]
      tauto
    have hDiffCard : (B' \ A).card = m := by
      rw [hDiffEq, Finset.card_erase_of_mem hδ, hCard]
      omega
    have hStep1 := ih B' hDiffCard hB'card hB'sub hSub'
    have hStep2 := hIH B hBcard hBsub δ hδB
    have hSumEq :
        ∑ η ∈ B \ A, ‖z η‖ * Real.exp (a η) =
          ‖z δ‖ * Real.exp (a δ) + ∑ η ∈ (B \ A).erase δ, ‖z η‖ * Real.exp (a η) :=
      (Finset.add_sum_erase (B \ A) (fun η => ‖z η‖ * Real.exp (a η)) hδ).symm
    calc
      ‖polymerZ incompat z A‖
        ≤ Real.exp (∑ η ∈ B' \ A, ‖z η‖ * Real.exp (a η)) * ‖polymerZ incompat z B'‖ := hStep1
      _ ≤ Real.exp (∑ η ∈ (B \ A).erase δ, ‖z η‖ * Real.exp (a η)) *
            (Real.exp (‖z δ‖ * Real.exp (a δ)) * ‖polymerZ incompat z B‖) := by
          rw [hDiffEq]
          exact mul_le_mul_of_nonneg_left hStep2 (Real.exp_pos _).le
      _ = Real.exp (∑ η ∈ B \ A, ‖z η‖ * Real.exp (a η)) * ‖polymerZ incompat z B‖ := by
          rw [hSumEq, Real.exp_add]
          ring

private lemma kp_strong_induction {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (a : Poly → ℝ) (Λ₀ : Finset Poly)
    (hKP : KoteckyPreissCond incompat z a Λ₀) :
    ∀ n : ℕ, ∀ Λ : Finset Poly, Λ.card ≤ n → Λ ⊆ Λ₀ →
      polymerZ incompat z Λ ≠ 0 ∧
      ∀ γ ∈ Λ, ‖polymerZ incompat z (Λ.erase γ)‖ ≤
        Real.exp (‖z γ‖ * Real.exp (a γ)) * ‖polymerZ incompat z Λ‖ := by
  intro n
  induction n with
  | zero =>
    intro Λ hCard _
    have hEmpty : Λ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hCard)
    subst hEmpty
    refine ⟨?_, fun γ hγ => (Finset.notMem_empty γ hγ).elim⟩
    rw [polymerZ_empty]
    exact one_ne_zero
  | succ m ih =>
    intro Λ hCard hSub
    by_cases hEmpty : Λ = ∅
    · subst hEmpty
      refine ⟨?_, fun γ hγ => (Finset.notMem_empty γ hγ).elim⟩
      rw [polymerZ_empty]
      exact one_ne_zero
    · have hNonempty : Λ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hStep : ∀ γ ∈ Λ,
          polymerZ incompat z Λ ≠ 0 ∧
          ‖polymerZ incompat z (Λ.erase γ)‖ ≤
            Real.exp (‖z γ‖ * Real.exp (a γ)) * ‖polymerZ incompat z Λ‖ := by
        intro γ hγ
        let Λ' := Λ.erase γ
        have hΛ'sub : Λ' ⊆ Λ₀ := (Finset.erase_subset γ Λ).trans hSub
        have hΛ'card : Λ'.card ≤ m := by
          have h1 : Λ'.card = Λ.card - 1 := Finset.card_erase_of_mem hγ
          omega
        have hZ'ne : polymerZ incompat z Λ' ≠ 0 := (ih Λ' hΛ'card hΛ'sub).1
        have hZ'pos : 0 < ‖polymerZ incompat z Λ'‖ := norm_pos_iff.mpr hZ'ne
        let A := Λ \ incompatNbr incompat Λ γ
        have hAsub : A ⊆ Λ' := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxΛ, hxNot⟩
          refine Finset.mem_erase.mpr ⟨?_, hxΛ⟩
          intro hEq
          subst hEq
          exact hxNot (Finset.mem_filter.mpr ⟨hγ, hRefl x⟩)
        have hDiff : Λ' \ A = (incompatNbr incompat Λ γ).erase γ := by
          ext x
          simp only [Λ', A, incompatNbr, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
          tauto
        have hTele := kp_telescoping_ratio incompat z a Λ₀ m
          (fun Δ hΔcard hΔsub => (ih Δ hΔcard hΔsub).2) hΛ'card hΛ'sub hAsub
        rw [hDiff] at hTele
        have hγNbr : γ ∈ incompatNbr incompat Λ γ :=
          Finset.mem_filter.mpr ⟨hγ, hRefl γ⟩
        have hKPΛ := kp_cond_subset incompat z a hSub hKP γ hγ
        set bγ : ℝ := ‖z γ‖ * Real.exp (a γ)
        have hSumBound :
            ∑ δ ∈ (incompatNbr incompat Λ γ).erase γ, ‖z δ‖ * Real.exp (a δ) ≤ a γ - bγ := by
          have hSplitSum :
              bγ + ∑ δ ∈ (incompatNbr incompat Λ γ).erase γ, ‖z δ‖ * Real.exp (a δ) =
              ∑ δ ∈ incompatNbr incompat Λ γ, ‖z δ‖ * Real.exp (a δ) :=
            Finset.add_sum_erase (incompatNbr incompat Λ γ)
              (fun δ => ‖z δ‖ * Real.exp (a δ)) hγNbr
          linarith
        have hExpBound :
            Real.exp (∑ δ ∈ (incompatNbr incompat Λ γ).erase γ, ‖z δ‖ * Real.exp (a δ)) ≤
            Real.exp (a γ) * Real.exp (-bγ) := by
          calc
            Real.exp (∑ δ ∈ (incompatNbr incompat Λ γ).erase γ, ‖z δ‖ * Real.exp (a δ))
              ≤ Real.exp (a γ - bγ) := Real.exp_le_exp.mpr hSumBound
            _ = Real.exp (a γ) * Real.exp (-bγ) := by rw [sub_eq_add_neg, Real.exp_add]
        have hTermBound :
            ‖z γ * polymerZ incompat z A‖ ≤
              bγ * Real.exp (-bγ) * ‖polymerZ incompat z Λ'‖ := by
          rw [norm_mul]
          calc
            ‖z γ‖ * ‖polymerZ incompat z A‖
              ≤ ‖z γ‖ *
                (Real.exp (∑ δ ∈ (incompatNbr incompat Λ γ).erase γ, ‖z δ‖ * Real.exp (a δ)) *
                  ‖polymerZ incompat z Λ'‖) :=
                mul_le_mul_of_nonneg_left hTele (norm_nonneg _)
            _ ≤ ‖z γ‖ * ((Real.exp (a γ) * Real.exp (-bγ)) * ‖polymerZ incompat z Λ'‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hExpBound (norm_nonneg _)) (norm_nonneg _)
            _ = bγ * Real.exp (-bγ) * ‖polymerZ incompat z Λ'‖ := by
                simp only [bγ]
                ring
        have hRec : polymerZ incompat z Λ = polymerZ incompat z Λ' + z γ * polymerZ incompat z A :=
          polymerZ_recursion incompat hRefl hSymm z Λ hγ
        have hTri : ‖polymerZ incompat z Λ'‖ ≤
            ‖polymerZ incompat z Λ‖ + ‖z γ * polymerZ incompat z A‖ := by
          have hSubEq : polymerZ incompat z Λ' =
              polymerZ incompat z Λ - z γ * polymerZ incompat z A := by
            rw [hRec]
            ring
          calc
            ‖polymerZ incompat z Λ'‖
              = ‖polymerZ incompat z Λ - z γ * polymerZ incompat z A‖ := by rw [hSubEq]
            _ ≤ ‖polymerZ incompat z Λ‖ + ‖z γ * polymerZ incompat z A‖ := norm_sub_le _ _
        have hExpIneq : Real.exp (-bγ) ≤ 1 - bγ * Real.exp (-bγ) := by
          have hAddOne : bγ + 1 ≤ Real.exp bγ := Real.add_one_le_exp bγ
          have hMul := mul_le_mul_of_nonneg_right hAddOne (Real.exp_pos (-bγ)).le
          have hCancel : Real.exp bγ * Real.exp (-bγ) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linarith
        have hLower : Real.exp (-bγ) * ‖polymerZ incompat z Λ'‖ ≤ ‖polymerZ incompat z Λ‖ := by
          have h1 : (1 - bγ * Real.exp (-bγ)) * ‖polymerZ incompat z Λ'‖ ≤
              ‖polymerZ incompat z Λ‖ := by
            linarith
          exact (mul_le_mul_of_nonneg_right hExpIneq (norm_nonneg _)).trans h1
        have hZpos : 0 < ‖polymerZ incompat z Λ‖ :=
          lt_of_lt_of_le (mul_pos (Real.exp_pos (-bγ)) hZ'pos) hLower
        have hZne : polymerZ incompat z Λ ≠ 0 := norm_pos_iff.mp hZpos
        have hRatio : ‖polymerZ incompat z Λ'‖ ≤ Real.exp bγ * ‖polymerZ incompat z Λ‖ := by
          have hMul := mul_le_mul_of_nonneg_left hLower (Real.exp_pos bγ).le
          have hCancel : Real.exp bγ * Real.exp (-bγ) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc
            ‖polymerZ incompat z Λ'‖
              = (Real.exp bγ * Real.exp (-bγ)) * ‖polymerZ incompat z Λ'‖ := by rw [hCancel, one_mul]
            _ = Real.exp bγ * (Real.exp (-bγ) * ‖polymerZ incompat z Λ'‖) := by ring
            _ ≤ Real.exp bγ * ‖polymerZ incompat z Λ‖ := hMul
        exact ⟨hZne, hRatio⟩
      rcases hNonempty with ⟨γ₀, hγ₀⟩
      exact ⟨(hStep γ₀ hγ₀).1, fun γ hγ => (hStep γ hγ).2⟩

/-- **Theorem 3 (Full Abstract Kotecký-Preiss / Dobrushin Polymer Cluster Expansion Theorem).**
    On any finite polymer space `Poly` with reflexive symmetric incompatibility relation `incompat`,
    complex activities `z : Poly → ℂ`, and weights `a : Poly → ℝ`, if a volume `Λ₀ : Finset Poly`
    satisfies the Kotecký-Preiss condition
    `∀ γ ∈ Λ₀, ∑ γ' ∈ incompatNbr incompat Λ₀ γ, ‖z γ'‖ * Real.exp (a γ') ≤ a γ`,
    then for EVERY subvolume `Λ ⊆ Λ₀`:
    1. Non-vanishing: `polymerZ incompat z Λ ≠ 0`.
    2. Single-polymer deletion ratio bound (sharp Dobrushin and standard KP forms):
       `‖polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ‖ ≤ Real.exp (‖z γ‖ * Real.exp (a γ))`
       and `‖polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ‖ ≤ Real.exp (a γ)`.
    3. Full-neighborhood cluster-pinning ratio bound:
       `‖polymerZ incompat z (Λ \ incompatNbr incompat Λ γ) / polymerZ incompat z Λ‖ ≤ Real.exp (a γ)`.
    4. Exact pinning-difference bound:
       `‖(polymerZ incompat z Λ - polymerZ incompat z (Λ.erase γ)) / polymerZ incompat z Λ‖ ≤ ‖z γ‖ * Real.exp (a γ) ≤ a γ`.
    5. Arbitrary subvolume ratio bound for every `Δ ⊆ Λ`:
       `‖polymerZ incompat z Δ / polymerZ incompat z Λ‖ ≤ Real.exp (∑ δ ∈ Λ \ Δ, ‖z δ‖ * Real.exp (a δ))`. -/
theorem thm_kotecky_preiss_abstract_polymer_cluster_expansion
    {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (a : Poly → ℝ)
    (Λ₀ : Finset Poly)
    (hKP : KoteckyPreissCond incompat z a Λ₀) :
    ∀ Λ : Finset Poly, Λ ⊆ Λ₀ →
      polymerZ incompat z Λ ≠ 0 ∧
      (∀ γ ∈ Λ,
        ‖polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ‖ ≤
          Real.exp (‖z γ‖ * Real.exp (a γ)) ∧
        ‖polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ‖ ≤ Real.exp (a γ) ∧
        ‖polymerZ incompat z (Λ \ incompatNbr incompat Λ γ) / polymerZ incompat z Λ‖ ≤
          Real.exp (a γ) ∧
        ‖(polymerZ incompat z Λ - polymerZ incompat z (Λ.erase γ)) / polymerZ incompat z Λ‖ ≤
          ‖z γ‖ * Real.exp (a γ) ∧
        ‖z γ‖ * Real.exp (a γ) ≤ a γ) ∧
      (∀ Δ : Finset Poly, Δ ⊆ Λ →
        ‖polymerZ incompat z Δ / polymerZ incompat z Λ‖ ≤
          Real.exp (∑ δ ∈ Λ \ Δ, ‖z δ‖ * Real.exp (a δ))) := by
  have hMain := kp_strong_induction incompat hRefl hSymm z a Λ₀ hKP
  intro Λ hSub
  have hZne : polymerZ incompat z Λ ≠ 0 := (hMain Λ.card Λ le_rfl hSub).1
  have hZpos : 0 < ‖polymerZ incompat z Λ‖ := norm_pos_iff.mpr hZne
  have hSubRatio : ∀ Δ : Finset Poly, Δ ⊆ Λ →
      ‖polymerZ incompat z Δ / polymerZ incompat z Λ‖ ≤
        Real.exp (∑ δ ∈ Λ \ Δ, ‖z δ‖ * Real.exp (a δ)) := by
    intro Δ hΔ
    have hTele := kp_telescoping_ratio incompat z a Λ₀ Λ.card
      (fun Γ hΓcard hΓsub => (hMain Λ.card Γ hΓcard hΓsub).2) le_rfl hSub hΔ
    rw [norm_div]
    exact (div_le_iff₀ hZpos).mpr hTele
  refine ⟨hZne, ?_, hSubRatio⟩
  intro γ hγ
  have hErase := (hMain Λ.card Λ le_rfl hSub).2 γ hγ
  have hEraseDiv :
      ‖polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ‖ ≤
        Real.exp (‖z γ‖ * Real.exp (a γ)) := by
    rw [norm_div]
    exact (div_le_iff₀ hZpos).mpr hErase
  have hγNbr : γ ∈ incompatNbr incompat Λ γ := Finset.mem_filter.mpr ⟨hγ, hRefl γ⟩
  have hKPΛ := kp_cond_subset incompat z a hSub hKP γ hγ
  have hbLeA : ‖z γ‖ * Real.exp (a γ) ≤ a γ := by
    have hSingle :
        ‖z γ‖ * Real.exp (a γ) ≤ ∑ δ ∈ incompatNbr incompat Λ γ, ‖z δ‖ * Real.exp (a δ) :=
      Finset.single_le_sum (fun δ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hγNbr
    exact hSingle.trans hKPΛ
  have hEraseA :
      ‖polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ‖ ≤ Real.exp (a γ) :=
    hEraseDiv.trans (Real.exp_le_exp.mpr hbLeA)
  have hNbrDiv :
      ‖polymerZ incompat z (Λ \ incompatNbr incompat Λ γ) / polymerZ incompat z Λ‖ ≤
        Real.exp (a γ) := by
    have hDiffEq : Λ \ (Λ \ incompatNbr incompat Λ γ) = incompatNbr incompat Λ γ := by
      ext x
      simp only [Finset.mem_sdiff, incompatNbr, Finset.mem_filter]
      tauto
    have hR := hSubRatio (Λ \ incompatNbr incompat Λ γ) Finset.sdiff_subset
    rw [hDiffEq] at hR
    exact hR.trans (Real.exp_le_exp.mpr hKPΛ)
  have hPinDiff :
      ‖(polymerZ incompat z Λ - polymerZ incompat z (Λ.erase γ)) / polymerZ incompat z Λ‖ ≤
        ‖z γ‖ * Real.exp (a γ) := by
    have hRec := polymerZ_recursion incompat hRefl hSymm z Λ hγ
    have hSubEq :
        polymerZ incompat z Λ - polymerZ incompat z (Λ.erase γ) =
        z γ * polymerZ incompat z (Λ \ incompatNbr incompat Λ γ) := by
      rw [hRec]
      ring
    rw [hSubEq, mul_div_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left hNbrDiv (norm_nonneg _)
  exact ⟨hEraseDiv, hEraseA, hNbrDiv, hPinDiff, hbLeA⟩

/-! ## Section 4: Concrete 4D `D_4` Six-Forward-Link Slice & Strong-Coupling Polymer Bridge -/

/-- The `6` forward-time `D_4` root vectors `(+1, ±1, 0, 0), (+1, 0, ±1, 0), (+1, 0, 0, ±1)`
    crossing a constant-`x_0` hyperplane. -/
def d4ForwardRoot (j : Fin 6) (μ : Fin 4) : ℤ :=
  posRoot ⟨j.val, by omega⟩ μ

/-- The `6` purely spatial `D_4` root vectors `(0, ±1, ±1, 0), (0, ±1, 0, ±1), (0, 0, ±1, ±1)`
    lying inside a constant-`x_0` hyperplane. -/
def d4SpatialRoot (j : Fin 6) (μ : Fin 4) : ℤ :=
  posRoot ⟨j.val + 6, by omega⟩ μ

/-- Euclidean time reflection `(x_0, x_1, x_2, x_3) ↦ (-x_0, x_1, x_2, x_3)`. -/
def d4TimeReflect (v : Fin 4 → ℤ) (μ : Fin 4) : ℤ :=
  if μ = 0 then -v 0 else v μ

/-- Link set of a finite 4D `D_4` reflection slice with positive half `Epos`, reflected negative
    half `Epos`, and `Fin 6` forward-time crossing links anchored at each spatial hyperplane site
    `s : S`. -/
abbrev D4SliceEdge (Epos S : Type*) : Type _ :=
  (Epos ⊕ Epos) ⊕ (S × Fin 6)

/-- Canonical Osterwalder-Schrader half-space partition of a 4D `D_4` six-forward-link slice. -/
def d4SlicePartition (Epos S : Type*) (flip : Epos → Bool) :
    HalfSpacePartition (D4SliceEdge Epos S) Epos Epos (S × Fin 6) where
  part := Equiv.refl _
  theta := Equiv.refl Epos
  flip := flip

private lemma d4_root_slice_geometry :
    (∀ j : Fin 6, d4ForwardRoot j 0 = 1) ∧
    (∀ j : Fin 6, (∑ μ : Fin 4, d4ForwardRoot j μ ^ 2) = 2) ∧
    (∀ j : Fin 6, d4SpatialRoot j 0 = 0) ∧
    (∀ j : Fin 6, (∑ μ : Fin 4, d4SpatialRoot j μ ^ 2) = 2) ∧
    (∀ j : Fin 6, d4TimeReflect (d4SpatialRoot j) = d4SpatialRoot j) ∧
    (∀ j : Fin 6, d4TimeReflect (d4ForwardRoot j) 0 = -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · intro j
    ext μ
    fin_cases j <;> fin_cases μ <;> decide
  · decide

private lemma geom_partial_sum_le_inv_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hId : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hMul : (1 - r) * ∑ k ∈ Finset.range N, r ^ k ≤ 1 := by linarith
  rw [le_div_iff₀ h1r]
  linarith

private lemma d4_polymer_surface_counting_kp
    {Poly : Type*} [DecidableEq Poly]
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (z : Poly → ℂ) (area : Poly → ℕ) (Λ₀ : Finset Poly)
    (u C α : ℝ)
    (hu0 : 0 ≤ u) (hC0 : 0 ≤ C) (_hα0 : 0 < α)
    (hAreaMin : ∀ γ ∈ Λ₀, 4 ≤ area γ)
    (hAct : ∀ γ ∈ Λ₀, ‖z γ‖ ≤ u ^ area γ)
    (hCount : ∀ γ ∈ Λ₀, ∀ k : ℕ,
      (((incompatNbr incompat Λ₀ γ).filter (fun γ' => area γ' = k)).card : ℝ) ≤
        (area γ : ℝ) * C ^ k)
    (hrLt : C * u * Real.exp α < 1)
    (hRad : (C * u * Real.exp α) ^ 4 / (1 - C * u * Real.exp α) ≤ α) :
    KoteckyPreissCond incompat z (fun γ => α * (area γ : ℝ)) Λ₀ := by
  intro γ hγ
  set r : ℝ := C * u * Real.exp α
  have hr0 : 0 ≤ r := by positivity
  set N : Finset Poly := incompatNbr incompat Λ₀ γ
  set K : ℕ := N.sup area + 1
  have hFiber :
      ∑ γ' ∈ N, ‖z γ'‖ * Real.exp (α * (area γ' : ℝ)) ≤
      ∑ k ∈ Finset.range K,
        ∑ γ' ∈ N.filter (fun δ => area δ = k), (u * Real.exp α) ^ k := by
    have hBoundTerm :
        ∑ γ' ∈ N, ‖z γ'‖ * Real.exp (α * (area γ' : ℝ)) ≤
        ∑ γ' ∈ N, (u * Real.exp α) ^ area γ' := by
      refine Finset.sum_le_sum fun γ' hγ' => ?_
      have hγ'Λ₀ : γ' ∈ Λ₀ := (Finset.mem_filter.mp hγ').1
      have hExpPow : Real.exp (α * (area γ' : ℝ)) = (Real.exp α) ^ area γ' := by
        rw [← Real.exp_nat_mul, mul_comm]
      rw [hExpPow, mul_pow]
      exact mul_le_mul_of_nonneg_right (hAct γ' hγ'Λ₀) (pow_nonneg (Real.exp_pos α).le _)
    refine hBoundTerm.trans_eq ?_
    have hMaps : ∀ γ' ∈ N, area γ' ∈ Finset.range K := by
      intro γ' hγ'
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := area) hγ'))
    rw [← Finset.sum_fiberwise_of_maps_to hMaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun γ' hγ' => ?_
    rw [(Finset.mem_filter.mp hγ').2]
  have hSplitRange :
      ∑ k ∈ Finset.range K,
        ∑ γ' ∈ N.filter (fun δ => area δ = k), (u * Real.exp α) ^ k ≤
      (area γ : ℝ) * ∑ j ∈ Finset.range K, r ^ (4 + j) := by
    have hShift :
        ∑ k ∈ Finset.range K,
          (if 4 ≤ k then (area γ : ℝ) * r ^ k else 0) ≤
        (area γ : ℝ) * ∑ j ∈ Finset.range K, r ^ (4 + j) := by
      rw [Finset.mul_sum]
      calc
        ∑ k ∈ Finset.range K, (if 4 ≤ k then (area γ : ℝ) * r ^ k else 0)
          = ∑ k ∈ (Finset.range K).filter (fun k => 4 ≤ k), (area γ : ℝ) * r ^ k := by
              rw [Finset.sum_filter]
        _ ≤ ∑ k ∈ (Finset.range K).image (fun j => 4 + j), (area γ : ℝ) * r ^ k := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro k hk
              rcases Finset.mem_filter.mp hk with ⟨hkR, hk4⟩
              have hkLt : k < K := Finset.mem_range.mp hkR
              exact Finset.mem_image.mpr ⟨k - 4, Finset.mem_range.mpr (by omega), by omega⟩
        _ = ∑ j ∈ Finset.range K, (area γ : ℝ) * r ^ (4 + j) := by
              rw [Finset.sum_image]
              intro j₁ _ j₂ _ hEq
              dsimp only at hEq
              omega
    refine le_trans ?_ hShift
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk4 : 4 ≤ k
    · simp only [hk4, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      have hCnt := hCount γ hγ k
      have hPowNonneg : 0 ≤ (u * Real.exp α) ^ k := pow_nonneg (by positivity) k
      calc
        ((N.filter (fun δ => area δ = k)).card : ℝ) * (u * Real.exp α) ^ k
          ≤ ((area γ : ℝ) * C ^ k) * (u * Real.exp α) ^ k :=
            mul_le_mul_of_nonneg_right hCnt hPowNonneg
        _ = (area γ : ℝ) * r ^ k := by
            simp only [r]
            rw [mul_assoc, ← mul_pow, mul_assoc]
    · simp only [hk4, ↓reduceIte]
      have hEmptyFilt : N.filter (fun δ => area δ = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro δ hδ hEq
        have hδΛ₀ : δ ∈ Λ₀ := (Finset.mem_filter.mp hδ).1
        have hMin := hAreaMin δ hδΛ₀
        omega
      simp [hEmptyFilt]
  have hGeom : ∑ j ∈ Finset.range K, r ^ (4 + j) ≤ r ^ 4 / (1 - r) := by
    have hFac : ∑ j ∈ Finset.range K, r ^ (4 + j) = r ^ 4 * ∑ j ∈ Finset.range K, r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
    rw [hFac]
    calc
      r ^ 4 * ∑ j ∈ Finset.range K, r ^ j
        ≤ r ^ 4 * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_partial_sum_le_inv_real hr0 hrLt K) (pow_nonneg hr0 4)
      _ = r ^ 4 / (1 - r) := by ring
  calc
    ∑ γ' ∈ N, ‖z γ'‖ * Real.exp (α * (area γ' : ℝ))
      ≤ (area γ : ℝ) * ∑ j ∈ Finset.range K, r ^ (4 + j) := hFiber.trans hSplitRange
    _ ≤ (area γ : ℝ) * (r ^ 4 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hGeom (Nat.cast_nonneg _)
    _ ≤ (area γ : ℝ) * α :=
        mul_le_mul_of_nonneg_left hRad (Nat.cast_nonneg _)
    _ = α * (area γ : ℝ) := mul_comm _ _

/-- **Theorem 4 (Concrete 4D `D_4` Six-Forward-Link Slice & Polymer Instantiations).**
    Packages four concrete `D_4` instantiations of the `D_4` root-slice geometry and Theorems 1–3
    (with independent lattice, crossing-weight, and polymer inputs rather than a single coupled
    Wilson-plaquette character-expansion derivation):
    1. Exact 4D `D_4` root slice geometry: `6` forward roots with `x_0 = +1`, `6` spatial roots
       with `x_0 = 0`, uniform squared norm `2`, and exact time-reflection action.
    2. Exact product Haar local gauge invariance on `D4SliceEdge Epos S` (from Theorem 1).
    3. `Measure.pi` Osterwalder-Schrader reflection positivity and Cauchy-Schwarz across the
       `S × Fin 6` crossing links for any finite pre-factorized positive crossing weight (from Theorem 2).
    4. Certified complex polymer non-vanishing `Z(Λ) ≠ 0` and exponential cluster-pinning ratio
       bounds `‖Z(Λ \ N(γ)) / Z(Λ)‖ ≤ exp(area γ)` for every subvolume `Λ ⊆ Λ₀` and every
       activity radius `0 ≤ u ≤ 1 / 120` (from Theorem 3). -/
theorem thm_d4_six_forward_slice_os_and_polymer_bridge
    {V Epos S G I Poly : Type*}
    [Fintype Epos] [Fintype S] [Fintype I] [DecidableEq Poly]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (L : OrientedLattice V (D4SliceEdge Epos S))
    (flip : Epos → Bool)
    (Wpos : (Epos → G) → ℂ)
    (c : I → ((S × Fin 6) → G) → ℝ)
    (h : I → (Epos → G) → ((S × Fin 6) → G) → ℂ)
    (hW : BoundedMeasurable Wpos)
    (hc : ∀ α, BoundedMeasurable (c α))
    (hcPos : ∀ α U₀, 0 ≤ c α U₀)
    (hh : ∀ α, BoundedMeasurable (Function.uncurry (h α)))
    (incompat : Poly → Poly → Prop) [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : Poly → ℂ) (area : Poly → ℕ) (Λ₀ : Finset Poly)
    (u : ℝ) (hu0 : 0 ≤ u) (huLe : u ≤ 1 / 120)
    (hAreaMin : ∀ γ ∈ Λ₀, 4 ≤ area γ)
    (hAct : ∀ γ ∈ Λ₀, ‖z γ‖ ≤ u ^ area γ)
    (hCount : ∀ γ ∈ Λ₀, ∀ k : ℕ,
      (((incompatNbr incompat Λ₀ γ).filter (fun γ' => area γ' = k)).card : ℝ) ≤
        (area γ : ℝ) * (21 : ℝ) ^ k) :
    ((∀ j : Fin 6, d4ForwardRoot j 0 = 1) ∧
      (∀ j : Fin 6, (∑ μ : Fin 4, d4ForwardRoot j μ ^ 2) = 2) ∧
      (∀ j : Fin 6, d4SpatialRoot j 0 = 0) ∧
      (∀ j : Fin 6, (∑ μ : Fin 4, d4SpatialRoot j μ ^ 2) = 2) ∧
      (∀ j : Fin 6, d4TimeReflect (d4SpatialRoot j) = d4SpatialRoot j) ∧
      (∀ j : Fin 6, d4TimeReflect (d4ForwardRoot j) 0 = -1) ∧
      Fintype.card (S × Fin 6) = 6 * Fintype.card S) ∧
    (∀ g : V → G,
      (Measure.map (gaugeAct L g) (Measure.pi fun _ : D4SliceEdge Epos S => μ) =
        Measure.pi fun _ : D4SliceEdge Epos S => μ) ∧
      ∀ Φ : (D4SliceEdge Epos S → G) → ℂ,
        ∫ U, Φ (gaugeAct L g U) ∂(Measure.pi fun _ : D4SliceEdge Epos S => μ) =
          ∫ U, Φ U ∂(Measure.pi fun _ : D4SliceEdge Epos S => μ)) ∧
    (∀ F G_obs : (Epos → G) → ℂ, BoundedMeasurable F → BoundedMeasurable G_obs →
      0 ≤ (osForm μ (d4SlicePartition Epos S flip) Wpos c h F F).re ∧
      (osForm μ (d4SlicePartition Epos S flip) Wpos c h F F).im = 0 ∧
      ‖osForm μ (d4SlicePartition Epos S flip) Wpos c h F G_obs‖ ^ 2 ≤
        (osForm μ (d4SlicePartition Epos S flip) Wpos c h F F).re *
        (osForm μ (d4SlicePartition Epos S flip) Wpos c h G_obs G_obs).re) ∧
    (∀ Λ : Finset Poly, Λ ⊆ Λ₀ →
      polymerZ incompat z Λ ≠ 0 ∧
      ∀ γ ∈ Λ,
        ‖polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ‖ ≤
          Real.exp (area γ : ℝ) ∧
        ‖polymerZ incompat z (Λ \ incompatNbr incompat Λ γ) / polymerZ incompat z Λ‖ ≤
          Real.exp (area γ : ℝ)) := by
  have hGauge := thm_haar_lattice_local_gauge_invariance μ L
  have hOS := thm_haar_reflection_positivity_and_os_semidefinite
    μ (d4SlicePartition Epos S flip) Wpos c h hW hc hcPos hh
  have heLt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hrLeHalf : 21 * u * Real.exp 1 ≤ 1 / 2 := by
    have hExpPos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hrLtOne : 21 * u * Real.exp 1 < 1 := by linarith
  have hRad : (21 * u * Real.exp 1) ^ 4 / (1 - 21 * u * Real.exp 1) ≤ 1 := by
    set r : ℝ := 21 * u * Real.exp 1
    have hr0 : 0 ≤ r := by positivity
    have h1r : 1 / 2 ≤ 1 - r := by linarith
    have h1rPos : 0 < 1 - r := by linarith
    have hr4 : r ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hr0 hrLeHalf 4
    rw [div_le_iff₀ h1rPos]
    nlinarith
  have hKP : KoteckyPreissCond incompat z (fun γ => (1 : ℝ) * (area γ : ℝ)) Λ₀ :=
    d4_polymer_surface_counting_kp incompat z area Λ₀ u 21 1
      hu0 (by norm_num) (by norm_num) hAreaMin hAct hCount hrLtOne hRad
  have hPoly := thm_kotecky_preiss_abstract_polymer_cluster_expansion
    incompat hRefl hSymm z (fun γ => (1 : ℝ) * (area γ : ℝ)) Λ₀ hKP
  refine ⟨⟨d4_root_slice_geometry.1, d4_root_slice_geometry.2.1,
    d4_root_slice_geometry.2.2.1, d4_root_slice_geometry.2.2.2.1,
    d4_root_slice_geometry.2.2.2.2.1, d4_root_slice_geometry.2.2.2.2.2, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  · intro g
    exact ⟨hGauge.2.2.2.1 g, fun Φ => (hGauge.2.2.2.2.2.1 g Φ).2⟩
  · intro F G_obs hF hG
    exact ⟨(hOS.2.1 F hF).1, (hOS.2.1 F hF).2, (hOS.2.2.1 F G_obs hF hG).2⟩
  · intro Λ hSub
    refine ⟨(hPoly Λ hSub).1, fun γ hγ => ?_⟩
    have hBound := (hPoly Λ hSub).2.1 γ hγ
    have h1 := hBound.2.1
    have h2 := hBound.2.2.1
    rw [one_mul] at h1 h2
    exact ⟨h1, h2⟩

end HaarGaugeReflectionPositivityAndClusterConvergence
end Work
