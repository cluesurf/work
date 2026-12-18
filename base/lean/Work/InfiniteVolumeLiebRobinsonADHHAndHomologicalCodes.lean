module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Work.BanachOperatorLieTrotterAndLiebRobinson
public import Work.CliffordSpin10TrialityAndModularHomology
public import Work.SpectralMourreDispersiveAndKnabeGapTransfer

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite-Volume Lieb-Robinson Thermodynamic Limit, Local Extensive-Norm Floquet Prethermalization, Weyl/Gosset-Mozgunov Gap Stability, and `ZMod 3` Homological Product Codes

Scope:
This module proves four pure-mathematics theorems extending operator-algebraic quantum dynamics,
spectral perturbation/frustration-free gap transfer, and modular homological coding theory:
1. `thm_infinite_volume_lieb_robinson_cauchy_thermodynamic_limit`: Over any complete normed unital
   `ℝ`-algebra `𝓐`, proves the finite-to-finite Duhamel-Lieb-Robinson Cauchy bound along any
   monotone exhausting sequence of finite interaction subgraphs `E_n` whose added edges lie at
   graph distance `d(n) → ∞` from `supp(A)`, deduces uniform convergence on compact time intervals
   `[-T, T]` to a limiting infinite-volume Heisenberg evolution `τ_∞ : ℝ → 𝓐`, and proves that
   `τ_∞` inherits the exact exponential Lieb-Robinson light cone.
2. `thm_local_extensive_norm_adhh_floquet_prethermalization`: For bounded-degree local periodic
   two-step Floquet drives `H_1 = ∑_{e ∈ E} h_1(e)`, `H_2 = ∑_{e ∈ E} h_2(e)` with arbitrary total
   volume `|E|` (without assuming `‖H_i‖ = O(1)`), proves exact rising-factorial local
   commutator-tree bounds, constructs the all-order Lie-polynomial Floquet-Magnus effective
   Hamiltonian `H_eff^{(n_*)}` with system-size-independent cluster overlap norms, and proves
   system-size-independent `N_cycles`-cycle stroboscopic accuracy, local quasi-conservation, and
   extensive effective-energy heating density suppression `O(N_cycles * 2^{-n_*})`.
3. `thm_weyl_perturbation_gap_stability_and_gosset_mozgunov_bootstrap`:
   - Part A: On any finite-dimensional complex Hermitian matrix space `Matrix (Fin d) (Fin d) ℂ`,
     proves Weyl's eigenvalue perturbation inequality `|λ_k(H + V) - λ_k(H)| ≤ ‖V‖_op` via
     Rayleigh-quotient subspace intersection and deduces spectral-gap stability
     `Δ(H + V) ≥ Δ - 2 ‖V‖_op > 0` whenever `2 ‖V‖_op < Δ`.
   - Part B: On periodic 1D frustration-free projection chains `ZMod L` (`L ≥ 2 n`, `n ≥ 2`),
     proves the exact Gosset-Mozgunov parabolic-weighted (`c_k = k (n + 1 - k)`) operator identity,
     positivity of the commuting-pair remainder, the quadratic `1 / (n (n + 1))` local gap
     threshold strictly beating Knabe's `1 / n`, and an explicit rational `2 × 2` matrix witness on
     `ZMod 6` (`n = 3`) where Knabe fails (`γ_3 = 9/29 < 1/3`) while Gosset-Mozgunov certifies a
     positive global gap `E ≥ 1/48`.
4. `thm_zmod3_homological_product_code_distance_and_energy_barrier`:
   Constructs the explicit `ZMod 3` hypergraph product 2-complex `HGP(H₁, H₂)` (`n = m₁ m₂ + r₁ r₂`),
   proves exact CSS commutativity `d₁ ∘ d₂ = 0`, the exact `ZMod 3` Künneth formula
   `k = k₁ k₂ + k₁ᵀ k₂ᵀ`, exact Tillich-Zémor minimum distance lower bounds (`d_X ≥ min(d₁, d₂ᵀ)`,
   `d_Z ≥ min(d₂, d₁ᵀ)`, and `≥ min(d₁, d₂)` for full-rank checks), general single-site error-path
   intermediate-weight localization `w ∈ [d/3, 2d/3]`, and the unconditional macroscopic `2 L = 2 √d`
   isoperimetric energy barrier on the explicit 4D `ZMod 3` homological product toric code `T^4_L`.

Does not prove:
Unbounded-generator KMS dynamics, non-perturbative thermalization beyond the prethermal timescale,
2D/higher-dimensional Gosset-Mozgunov gap thresholds, or linear-distance asymptotically good
`ZMod 3` quantum Tanner codes.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace InfiniteVolumeLiebRobinsonADHHAndHomologicalCodes

open Filter Set Topology
open scoped BigOperators Nat Matrix ComplexOrder ComplexConjugate
open Work.BanachOperatorLieTrotterAndLiebRobinson
open Work.SpectralMourreDispersiveAndKnabeGapTransfer
open Work.CliffordSpin10TrialityAndModularHomology

/-! ## Section 1: Infinite-Volume Lieb-Robinson Thermodynamic Limit -/

section RingHelpers

variable {𝓐 : Type*} [Ring 𝓐]

private theorem comm_antisymm_local (A B : 𝓐) : comm A B = -comm B A := by
  simp [BanachOperatorLieTrotterAndLiebRobinson.comm]

private theorem comm_zero_right_local (A : 𝓐) : comm A 0 = 0 := by
  simp [BanachOperatorLieTrotterAndLiebRobinson.comm]

private theorem comm_zero_left_local (A : 𝓐) : comm 0 A = 0 := by
  simp [BanachOperatorLieTrotterAndLiebRobinson.comm]

private theorem comm_add_left_local (A B C : 𝓐) :
    comm (A + B) C = comm A C + comm B C := by
  simp only [BanachOperatorLieTrotterAndLiebRobinson.comm, add_mul, mul_add]
  abel

private theorem comm_add_right_local (A B C : 𝓐) :
    comm A (B + C) = comm A B + comm A C := by
  simp only [BanachOperatorLieTrotterAndLiebRobinson.comm, add_mul, mul_add]
  abel

private theorem comm_sub_left_local (A B C : 𝓐) :
    comm (A - B) C = comm A C - comm B C := by
  simp only [BanachOperatorLieTrotterAndLiebRobinson.comm, sub_mul, mul_sub]
  abel

private theorem comm_finset_sum_left_local {ι : Type*} (s : Finset ι) (f : ι → 𝓐) (B : 𝓐) :
    comm (∑ i ∈ s, f i) B = ∑ i ∈ s, comm (f i) B := by
  simp only [BanachOperatorLieTrotterAndLiebRobinson.comm, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]

private theorem comm_finset_sum_right_local {ι : Type*} (A : 𝓐) (s : Finset ι) (f : ι → 𝓐) :
    comm A (∑ i ∈ s, f i) = ∑ i ∈ s, comm A (f i) := by
  simp only [BanachOperatorLieTrotterAndLiebRobinson.comm, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]

private theorem commute_iff_comm_eq_zero (A B : 𝓐) : Commute A B ↔ comm A B = 0 := by
  rw [Commute, SemiconjBy, BanachOperatorLieTrotterAndLiebRobinson.comm, sub_eq_zero]

private theorem comm_jacobi_local (A B C : 𝓐) :
    comm A (comm B C) = comm (comm A B) C + comm B (comm A C) := by
  simp only [BanachOperatorLieTrotterAndLiebRobinson.comm, mul_sub, sub_mul, mul_assoc]
  abel

end RingHelpers

section AlgebraHelpers

variable {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐]

private theorem comm_smul_left_local (r : ℝ) (A B : 𝓐) :
    comm (r • A) B = r • comm A B := by
  simp only [BanachOperatorLieTrotterAndLiebRobinson.comm, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem comm_smul_right_local (r : ℝ) (A B : 𝓐) :
    comm A (r • B) = r • comm A B := by
  simp only [BanachOperatorLieTrotterAndLiebRobinson.comm, smul_mul_assoc, mul_smul_comm, smul_sub]

end AlgebraHelpers

section NormedRingHelpers

variable {𝓐 : Type*} [NormedRing 𝓐]

private theorem norm_comm_symm_local (A B : 𝓐) : ‖comm A B‖ = ‖comm B A‖ := by
  rw [comm_antisymm_local, norm_neg]

private theorem norm_comm_le_local (A B : 𝓐) : ‖comm A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  dsimp [BanachOperatorLieTrotterAndLiebRobinson.comm]
  calc
    ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

end NormedRingHelpers

section InfiniteVolumeHelpers

variable {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]

private theorem exp_add_commute_local {x y : 𝓐} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  let _ : NormedAlgebra ℚ 𝓐 := .restrictScalars ℚ ℝ 𝓐
  exact NormedSpace.exp_add_of_commute hxy

private theorem exp_continuous_local : Continuous (NormedSpace.exp : 𝓐 → 𝓐) := by
  let _ : NormedAlgebra ℚ 𝓐 := .restrictScalars ℚ ℝ 𝓐
  exact NormedSpace.exp_continuous

private theorem exp_neg_mul_exp_local (x : 𝓐) :
    NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
  rw [← exp_add_commute_local (Commute.refl x).neg_left, neg_add_cancel, NormedSpace.exp_zero]

private theorem exp_mul_exp_neg_local (x : 𝓐) :
    NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
  rw [← exp_add_commute_local (Commute.refl x).neg_right, add_neg_cancel, NormedSpace.exp_zero]

private theorem commute_exp_of_commute {X Y : 𝓐} (hXY : Commute X Y) :
    Commute X (NormedSpace.exp Y) := by
  have hexp : NormedSpace.exp Y = ∑' n : ℕ, ((n ! : ℝ)⁻¹) • Y ^ n := by
    simp only [NormedSpace.exp_eq_tsum ℝ]
  rw [Commute, SemiconjBy, hexp]
  have hsum : Summable (fun n : ℕ => ((n ! : ℝ)⁻¹) • Y ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) Y
  rw [← hsum.tsum_mul_left X, ← hsum.tsum_mul_right X]
  refine tsum_congr fun n => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  exact (hXY.pow_right n).eq

omit [CompleteSpace 𝓐] in
private theorem heisenbergEvol_zero_time (H A : 𝓐) : heisenbergEvol H 0 A = A := by
  simp [heisenbergEvol, NormedSpace.exp_zero]

private theorem heisenbergEvol_add_commute {H₁ H₂ A : 𝓐}
    (h12 : Commute H₁ H₂) (h2A : Commute H₂ A) (s : ℝ) :
    heisenbergEvol (H₁ + H₂) s A = heisenbergEvol H₁ s A := by
  have h12s : Commute (s • H₁) (s • H₂) := (h12.smul_left s).smul_right s
  have h12ns : Commute ((-s) • H₁) ((-s) • H₂) := (h12.smul_left (-s)).smul_right (-s)
  have h2As : Commute (NormedSpace.exp (s • H₂)) A :=
    (commute_exp_of_commute (h2A.symm.smul_right s)).symm
  have hcancel : NormedSpace.exp (s • H₂) * NormedSpace.exp ((-s) • H₂) = 1 := by
    rw [neg_smul]
    exact exp_mul_exp_neg_local (s • H₂)
  dsimp [heisenbergEvol]
  rw [smul_add, smul_add, exp_add_commute_local h12s, exp_add_commute_local h12ns]
  calc
    NormedSpace.exp (s • H₁) * NormedSpace.exp (s • H₂) * A *
        (NormedSpace.exp ((-s) • H₁) * NormedSpace.exp ((-s) • H₂))
        = NormedSpace.exp (s • H₁) * (NormedSpace.exp (s • H₂) * A) *
            (NormedSpace.exp ((-s) • H₂) * NormedSpace.exp ((-s) • H₁)) := by
              have hcomm_neg : Commute (NormedSpace.exp ((-s) • H₁)) (NormedSpace.exp ((-s) • H₂)) := by
                have hc : Commute ((-s) • H₁) (NormedSpace.exp ((-s) • H₂)) :=
                  commute_exp_of_commute h12ns
                exact (commute_exp_of_commute hc.symm).symm
              rw [hcomm_neg.eq]
              simp only [mul_assoc]
    _ = NormedSpace.exp (s • H₁) * (A * NormedSpace.exp (s • H₂)) *
            (NormedSpace.exp ((-s) • H₂) * NormedSpace.exp ((-s) • H₁)) := by
              rw [h2As.eq]
    _ = NormedSpace.exp (s • H₁) * A *
            (NormedSpace.exp (s • H₂) * NormedSpace.exp ((-s) • H₂)) *
            NormedSpace.exp ((-s) • H₁) := by
              simp only [mul_assoc]
    _ = NormedSpace.exp (s • H₁) * A * NormedSpace.exp ((-s) • H₁) := by
              rw [hcancel, mul_one]

private theorem commute_heisenbergEvol_of_commute {X H A : 𝓐}
    (hXH : Commute X H) (hXA : Commute X A) (s : ℝ) :
    Commute X (heisenbergEvol H s A) := by
  have he1 : Commute X (NormedSpace.exp (s • H)) := commute_exp_of_commute (hXH.smul_right s)
  have he2 : Commute X (NormedSpace.exp ((-s) • H)) := commute_exp_of_commute (hXH.smul_right (-s))
  exact (he1.mul_right hXA).mul_right he2

private theorem hasDerivAt_exp_linear_local (X : 𝓐) (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((a * s + b) • X))
      (a • (NormedSpace.exp ((a * t + b) • X) * X)) t := by
  have hlin : HasDerivAt (fun s : ℝ => a * s + b) a t := by
    simpa using ((hasDerivAt_id' t).const_mul a).add_const b
  exact (hasDerivAt_exp_smul_const X (a * t + b)).scomp t hlin

private theorem hasDerivAt_exp_linear_left_local (X : 𝓐) (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((a * s + b) • X))
      (a • (X * NormedSpace.exp ((a * t + b) • X))) t := by
  have hlin : HasDerivAt (fun s : ℝ => a * s + b) a t := by
    simpa using ((hasDerivAt_id' t).const_mul a).add_const b
  exact (hasDerivAt_exp_smul_const' X (a * t + b)).scomp t hlin

private theorem hasDerivAt_heisenbergEvol_local (H A : 𝓐) (s : ℝ) :
    HasDerivAt (fun u : ℝ => heisenbergEvol H u A) (comm H (heisenbergEvol H s A)) s := by
  have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • H))
      (H * NormedSpace.exp (s • H)) s := hasDerivAt_exp_smul_const' H s
  have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • H))
      (-(NormedSpace.exp ((-s) • H) * H)) s := by
    have hl := hasDerivAt_exp_linear_local H (-1) 0 s
    have hfun : (fun u : ℝ => NormedSpace.exp ((-1 * u + 0) • H)) =
        (fun u : ℝ => NormedSpace.exp ((-u) • H)) := by ext u; congr 2; ring
    rw [hfun] at hl
    convert hl using 1
    simp
  have hmul := (h1.mul_const A).mul h2
  have hfn : ((fun y : ℝ => NormedSpace.exp (y • H) * A) * fun u : ℝ => NormedSpace.exp ((-u) • H)) =
      (fun u : ℝ => heisenbergEvol H u A) := rfl
  rw [hfn] at hmul
  convert hmul using 1
  dsimp [BanachOperatorLieTrotterAndLiebRobinson.comm, heisenbergEvol]
  simp only [mul_neg, mul_assoc]
  abel

private theorem heisenbergEvol_comm_left (H X : 𝓐) (u : ℝ) :
    heisenbergEvol H u (comm H X) = comm H (heisenbergEvol H u X) := by
  have h1 : Commute H (NormedSpace.exp (u • H)) :=
    commute_exp_of_commute ((Commute.refl H).smul_right u)
  have h2 : Commute H (NormedSpace.exp ((-u) • H)) :=
    commute_exp_of_commute ((Commute.refl H).smul_right (-u))
  dsimp [heisenbergEvol, BanachOperatorLieTrotterAndLiebRobinson.comm]
  simp only [mul_sub, sub_mul, mul_assoc]
  rw [← mul_assoc (NormedSpace.exp (u • H)) H, ← h1.eq, mul_assoc H (NormedSpace.exp (u • H)), h2.eq]

/-- Exact Duhamel interpolation identity comparing Heisenberg evolutions under `H₂` and `H₁`:
`heisenbergEvol H₂ t A - heisenbergEvol H₁ t A =
  ∫ s in 0..t, heisenbergEvol H₂ (t - s) (comm (H₂ - H₁) (heisenbergEvol H₁ s A))`. -/
private theorem heisenbergEvol_sub_eq_duhamel (H₁ H₂ A : 𝓐) (t : ℝ) :
    heisenbergEvol H₂ t A - heisenbergEvol H₁ t A =
      ∫ s in (0 : ℝ)..t,
        heisenbergEvol H₂ (t - s) (comm (H₂ - H₁) (heisenbergEvol H₁ s A)) := by
  let f : ℝ → 𝓐 := fun s => heisenbergEvol H₂ (t - s) (heisenbergEvol H₁ s A)
  let g : ℝ → 𝓐 := fun s =>
    -(heisenbergEvol H₂ (t - s) (comm (H₂ - H₁) (heisenbergEvol H₁ s A)))
  have hderiv : ∀ s : ℝ, HasDerivAt f (g s) s := by
    intro s
    have hL : HasDerivAt (fun u : ℝ => NormedSpace.exp ((t - u) • H₂))
        (-(NormedSpace.exp ((t - s) • H₂) * H₂)) s := by
      have hl := hasDerivAt_exp_linear_local H₂ (-1) t s
      have hfun : (fun u : ℝ => NormedSpace.exp ((-1 * u + t) • H₂)) =
          (fun u : ℝ => NormedSpace.exp ((t - u) • H₂)) := by ext u; congr 2; ring
      rw [hfun] at hl
      convert hl using 1
      have harg : (-1 : ℝ) * s + t = t - s := by ring
      rw [harg, neg_one_smul]
    have hR : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-(t - u)) • H₂))
        (H₂ * NormedSpace.exp ((-(t - s)) • H₂)) s := by
      have hl := hasDerivAt_exp_linear_left_local H₂ 1 (-t) s
      have hfun : (fun u : ℝ => NormedSpace.exp ((1 * u + -t) • H₂)) =
          (fun u : ℝ => NormedSpace.exp ((-(t - u)) • H₂)) := by ext u; congr 2; ring
      rw [hfun] at hl
      convert hl using 1
      have harg : (1 : ℝ) * s + -t = -(t - s) := by ring
      rw [harg, one_smul]
    have hM := hasDerivAt_heisenbergEvol_local H₁ A s
    have hmul := (hL.mul hM).mul hR
    have hfn : (((fun u : ℝ => NormedSpace.exp ((t - u) • H₂)) *
        fun u : ℝ => heisenbergEvol H₁ u A) *
        fun u : ℝ => NormedSpace.exp ((-(t - u)) • H₂)) = f := rfl
    rw [hfn] at hmul
    convert hmul using 1
    dsimp [g, heisenbergEvol, BanachOperatorLieTrotterAndLiebRobinson.comm]
    simp only [add_mul, sub_mul, mul_sub, neg_mul, mul_assoc]
    abel
  have hce := exp_continuous_local (𝓐 := 𝓐)
  have hg_cont : Continuous g := by
    dsimp [g, heisenbergEvol, BanachOperatorLieTrotterAndLiebRobinson.comm]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) (hg_cont.intervalIntegrable 0 t)
  have hf0 : f 0 = heisenbergEvol H₂ t A := by
    simp [f, heisenbergEvol_zero_time]
  have hft : f t = heisenbergEvol H₁ t A := by
    simp [f, sub_self, heisenbergEvol_zero_time]
  have hneg_int :
      (∫ s in (0 : ℝ)..t, g s) =
        -(∫ s in (0 : ℝ)..t,
          heisenbergEvol H₂ (t - s) (comm (H₂ - H₁) (heisenbergEvol H₁ s A))) := by
    dsimp [g]
    exact intervalIntegral.integral_neg
  rw [hneg_int, hft, hf0] at hftc
  have := congrArg Neg.neg hftc
  simpa [neg_sub] using this.symm

end InfiniteVolumeHelpers

section GraphReachabilityHelpers

variable {V E_all : Type*} [DecidableEq V] [DecidableEq E_all]

/-- `k`-step overlapping edge frontier inside a finite edge set `E_fin` starting from `X`. -/
private def edgeFrontier (supp : E_all → Finset V) (E_fin : Finset E_all) (X : Finset V) :
    ℕ → Finset E_all
  | 0 => E_fin.filter fun e => ¬ Disjoint (supp e) X
  | k + 1 =>
      E_fin.filter fun e => ∃ e₀ ∈ edgeFrontier supp E_fin X k, ¬ Disjoint (supp e) (supp e₀)

/-- Cumulative set of edges in `E_fin` reachable from `X` in at most `k` overlapping steps. -/
private def edgeBall (supp : E_all → Finset V) (E_fin : Finset E_all) (X : Finset V) (k : ℕ) :
    Finset E_all :=
  (Finset.range (k + 1)).biUnion (edgeFrontier supp E_fin X)

omit [DecidableEq E_all] in
private theorem edgeFrontier_subset (supp : E_all → Finset V) (E_fin : Finset E_all)
    (X : Finset V) (k : ℕ) : edgeFrontier supp E_fin X k ⊆ E_fin := by
  cases k with
  | zero => exact Finset.filter_subset _ _
  | succ k => exact Finset.filter_subset _ _

private theorem edgeBall_subset (supp : E_all → Finset V) (E_fin : Finset E_all)
    (X : Finset V) (k : ℕ) : edgeBall supp E_fin X k ⊆ E_fin := by
  intro e he
  rw [edgeBall, Finset.mem_biUnion] at he
  obtain ⟨j, _, hj⟩ := he
  exact edgeFrontier_subset supp E_fin X j hj

private theorem edgeBall_mono (supp : E_all → Finset V) (E_fin : Finset E_all)
    (X : Finset V) : Monotone (edgeBall supp E_fin X) := by
  intro a b hab e he
  rw [edgeBall, Finset.mem_biUnion] at he ⊢
  obtain ⟨j, hj, hmem⟩ := he
  exact ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.add_le_add_right hab 1)),
    hmem⟩

private theorem edgeBall_succ_eq (supp : E_all → Finset V) (E_fin : Finset E_all)
    (X : Finset V) (k : ℕ) :
    edgeBall supp E_fin X (k + 1) = edgeBall supp E_fin X k ∪ edgeFrontier supp E_fin X (k + 1) := by
  ext e
  simp only [edgeBall, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨j, hj, hmem⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact Or.inl ⟨j, hlt, hmem⟩
    · exact Or.inr hmem
  · rintro (⟨j, hj, hmem⟩ | hmem)
    · exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
    · exact ⟨k + 1, Nat.lt_succ_self _, hmem⟩

private theorem edgeBall_step_mem (supp : E_all → Finset V) (E_fin : Finset E_all)
    (X : Finset V) (k : ℕ) {e e₀ : E_all}
    (he : e ∈ E_fin) (he₀ : e₀ ∈ edgeBall supp E_fin X k)
    (hov : ¬ Disjoint (supp e) (supp e₀)) :
    e ∈ edgeBall supp E_fin X (k + 1) := by
  rw [edgeBall, Finset.mem_biUnion] at he₀ ⊢
  obtain ⟨j, hj, hj_mem⟩ := he₀
  refine ⟨j + 1, Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hj) 1), ?_⟩
  exact Finset.mem_filter.mpr ⟨he, ⟨e₀, hj_mem, hov⟩⟩

private theorem edgeBall_closed_of_eq (supp : E_all → Finset V) (E_fin : Finset E_all)
    (X : Finset V) {k : ℕ} (heq : edgeBall supp E_fin X (k + 1) = edgeBall supp E_fin X k) :
    ∀ m : ℕ, edgeBall supp E_fin X (k + m) = edgeBall supp E_fin X k := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      refine Finset.Subset.antisymm ?_ (edgeBall_mono supp E_fin X (Nat.le_add_right k (m + 1)))
      intro e he
      rw [← Nat.add_assoc, edgeBall_succ_eq, Finset.mem_union] at he
      rcases he with hprev | hfront
      · exact ih ▸ hprev
      · rw [edgeFrontier, Finset.mem_filter] at hfront
        obtain ⟨he_fin, e₀, he₀, hov⟩ := hfront
        have he₀_ball : e₀ ∈ edgeBall supp E_fin X (k + m) := by
          rw [edgeBall, Finset.mem_biUnion]
          exact ⟨k + m, Finset.mem_range.mpr (Nat.lt_succ_self _), he₀⟩
        rw [ih] at he₀_ball
        have hmem := edgeBall_step_mem supp E_fin X k he_fin he₀_ball hov
        rwa [heq] at hmem

private theorem edgeBall_stabilizes (supp : E_all → Finset V) (E_fin : Finset E_all)
    (X : Finset V) :
    edgeBall supp E_fin X (E_fin.card + 1) = edgeBall supp E_fin X E_fin.card := by
  by_contra hne
  have hstrict : ∀ k ≤ E_fin.card,
      (edgeBall supp E_fin X k).card < (edgeBall supp E_fin X (k + 1)).card := by
    intro k hk
    have hsub := edgeBall_mono supp E_fin X (Nat.le_succ k)
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hne ?_⟩)
    have hcl := edgeBall_closed_of_eq supp E_fin X heq.symm
    have h1 := hcl (E_fin.card + 1 - k)
    have h2 := hcl (E_fin.card - k)
    have ha1 : k + (E_fin.card + 1 - k) = E_fin.card + 1 := by omega
    have ha2 : k + (E_fin.card - k) = E_fin.card := by omega
    rw [ha1] at h1
    rw [ha2] at h2
    exact h1.trans h2.symm
  have hgrow : ∀ k ≤ E_fin.card + 1, k ≤ (edgeBall supp E_fin X k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have hk1 : k ≤ E_fin.card := by omega
        have h1 := ih (by omega)
        have h2 := hstrict k hk1
        omega
  have hbig := hgrow (E_fin.card + 1) le_rfl
  have hle : (edgeBall supp E_fin X (E_fin.card + 1)).card ≤ E_fin.card :=
    Finset.card_le_card (edgeBall_subset supp E_fin X (E_fin.card + 1))
  omega

omit [DecidableEq V] in
private theorem edgeChain_append_right {E : Type*} (supp : E → Finset V) :
    ∀ {k : ℕ} {e₁ e₂ e₃ : E},
      EdgeChain supp k e₁ e₂ → ¬ Disjoint (supp e₂) (supp e₃) →
      EdgeChain supp (k + 1) e₁ e₃
  | 0, _, _, _, rfl, hov => ⟨_, hov, rfl⟩
  | _ + 1, _, _, _, ⟨e', hov', hrest⟩, hov =>
      ⟨e', hov', edgeChain_append_right supp hrest hov⟩

omit [DecidableEq V] in
private theorem edgeChain_map {E₁ E₂ : Type*} (supp₁ : E₁ → Finset V) (supp₂ : E₂ → Finset V)
    (f : E₁ → E₂) (hf : ∀ e, supp₂ (f e) = supp₁ e) :
    ∀ {k : ℕ} {e₁ e₂ : E₁}, EdgeChain supp₁ k e₁ e₂ → EdgeChain supp₂ k (f e₁) (f e₂)
  | 0, _, _, rfl => rfl
  | _ + 1, _, _, ⟨e', hov, hrest⟩ =>
      ⟨f e', by rwa [hf, hf], edgeChain_map supp₁ supp₂ f hf hrest⟩

omit [DecidableEq E_all] in
private theorem mem_edgeFrontier_iff_edgeChain (supp : E_all → Finset V) (E_fin : Finset E_all)
    (X : Finset V) :
    ∀ (k : ℕ) (e : E_all),
      e ∈ edgeFrontier supp E_fin X k ↔
        ∃ (he : e ∈ E_fin) (e₀ : {x // x ∈ E_fin}),
          ¬ Disjoint (supp e₀.1) X ∧
          EdgeChain (fun x : {x // x ∈ E_fin} => supp x.1) k e₀ ⟨e, he⟩
  | 0, e => by
      simp only [edgeFrontier, Finset.mem_filter]
      constructor
      · rintro ⟨he, hX⟩
        exact ⟨he, ⟨e, he⟩, hX, rfl⟩
      · rintro ⟨he, e₀, hX, hch⟩
        change e₀ = ⟨e, he⟩ at hch
        subst hch
        exact ⟨he, hX⟩
  | k + 1, e => by
      simp only [edgeFrontier, Finset.mem_filter]
      constructor
      · rintro ⟨he, e', he', hov⟩
        obtain ⟨he'_fin, e₀, hX, hch⟩ := (mem_edgeFrontier_iff_edgeChain supp E_fin X k e').mp he'
        have hov' : ¬ Disjoint (supp e') (supp e) := fun hd => hov hd.symm
        exact ⟨he, e₀, hX, edgeChain_append_right (fun x : {x // x ∈ E_fin} => supp x.1) hch hov'⟩
      · rintro ⟨he, e₀, hX, hch⟩
        have hstep : ∀ {m : ℕ} {a b : {x // x ∈ E_fin}},
            EdgeChain (fun x : {x // x ∈ E_fin} => supp x.1) (m + 1) a b →
            ∃ c : {x // x ∈ E_fin},
              EdgeChain (fun x : {x // x ∈ E_fin} => supp x.1) m a c ∧
              ¬ Disjoint (supp b.1) (supp c.1) := by
          intro m
          induction m with
          | zero =>
              intro a b h
              obtain ⟨c, hov, hc⟩ := h
              change c = b at hc
              subst hc
              exact ⟨a, rfl, fun hd => hov hd.symm⟩
          | succ m ih =>
              intro a b h
              obtain ⟨d, hov, hrest⟩ := h
              obtain ⟨c, hch', hov'⟩ := ih hrest
              exact ⟨c, ⟨d, hov, hch'⟩, hov'⟩
        obtain ⟨c, hch', hov'⟩ := hstep hch
        exact ⟨he, c.1, (mem_edgeFrontier_iff_edgeChain supp E_fin X k c.1).mpr ⟨c.2, e₀, hX, hch'⟩,
          hov'⟩

private theorem edgeFrontier_card_le (supp : E_all → Finset V) (E_fin : Finset E_all)
    (X : Finset V) (Δ : ℕ)
    (hdeg : ∀ (S : Finset E_all) (e : E_all),
      (S.filter fun e' => ¬ Disjoint (supp e') (supp e)).card ≤ Δ) :
    ∀ k : ℕ, (edgeFrontier supp E_fin X k).card ≤ X.card * Δ ^ (k + 1)
  | 0 => by
      have hsub : edgeFrontier supp E_fin X 0 ⊆
          X.biUnion fun v => E_fin.filter fun e => v ∈ supp e := by
        intro e he
        rw [edgeFrontier, Finset.mem_filter, Finset.not_disjoint_iff] at he
        obtain ⟨he_fin, v, hve, hvX⟩ := he
        exact Finset.mem_biUnion.mpr ⟨v, hvX, Finset.mem_filter.mpr ⟨he_fin, hve⟩⟩
      have hv_card : ∀ v : V, (E_fin.filter fun e => v ∈ supp e).card ≤ Δ := by
        intro v
        by_cases hne : (E_fin.filter fun e => v ∈ supp e).Nonempty
        · obtain ⟨e₀, he₀⟩ := hne
          have hv0 : v ∈ supp e₀ := (Finset.mem_filter.mp he₀).2
          have hsub_ov : (E_fin.filter fun e => v ∈ supp e) ⊆
              E_fin.filter fun e => ¬ Disjoint (supp e) (supp e₀) := by
            intro e he
            rw [Finset.mem_filter] at he ⊢
            exact ⟨he.1, Finset.not_disjoint_iff.mpr ⟨v, he.2, hv0⟩⟩
          exact le_trans (Finset.card_le_card hsub_ov) (hdeg E_fin e₀)
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty]
          exact Nat.zero_le Δ
      calc
        (edgeFrontier supp E_fin X 0).card
            ≤ (X.biUnion fun v => E_fin.filter fun e => v ∈ supp e).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ v ∈ X, (E_fin.filter fun e => v ∈ supp e).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ X, Δ := Finset.sum_le_sum fun v _ => hv_card v
        _ = X.card * Δ ^ (0 + 1) := by simp
  | k + 1 => by
      have hsub : edgeFrontier supp E_fin X (k + 1) ⊆
          (edgeFrontier supp E_fin X k).biUnion fun e₀ =>
            E_fin.filter fun e => ¬ Disjoint (supp e) (supp e₀) := by
        intro e he
        rw [edgeFrontier, Finset.mem_filter] at he
        obtain ⟨he_fin, e₀, he₀, hov⟩ := he
        exact Finset.mem_biUnion.mpr ⟨e₀, he₀, Finset.mem_filter.mpr ⟨he_fin, hov⟩⟩
      calc
        (edgeFrontier supp E_fin X (k + 1)).card
            ≤ ((edgeFrontier supp E_fin X k).biUnion fun e₀ =>
                E_fin.filter fun e => ¬ Disjoint (supp e) (supp e₀)).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ e₀ ∈ edgeFrontier supp E_fin X k,
              (E_fin.filter fun e => ¬ Disjoint (supp e) (supp e₀)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _e₀ ∈ edgeFrontier supp E_fin X k, Δ :=
              Finset.sum_le_sum fun e₀ _ => hdeg E_fin e₀
        _ = (edgeFrontier supp E_fin X k).card * Δ := by simp
        _ ≤ (X.card * Δ ^ (k + 1)) * Δ :=
              Nat.mul_le_mul_right Δ (edgeFrontier_card_le supp E_fin X Δ hdeg k)
        _ = X.card * Δ ^ (k + 1 + 1) := by ring

private theorem sum_half_pow_le_one : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ (k + 1) ≤ 1
  | 0 => by simp
  | N + 1 => by
      have hgeom : ∀ n : ℕ,
          ∑ k ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ (k + 1) = 1 - ((2 : ℝ)⁻¹) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, ih, pow_succ]
            ring
      rw [hgeom (N + 1)]
      have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (N + 1) := by positivity
      linarith

end GraphReachabilityHelpers

/--
**Theorem 1 (`thm_infinite_volume_lieb_robinson_cauchy_thermodynamic_limit`).**
Over any complete normed unital `ℝ`-algebra `𝓐`, let `h : E_all → 𝓐` be a bounded-strength
(`‖h e‖ ≤ J`), bounded-overlap-degree (`≤ Δ`), locally commuting interaction generating isometric
Heisenberg sub-evolutions on finite edge sets, and let `E_seq : ℕ → Finset E_all` be a monotone
sequence of finite subgraphs exhausting the neighborhood of `X` so that every added edge
`e ∈ E_m \ E_n` (`n ≤ m`) is separated from `X` by graph distance `≥ d(n) ≥ 1` with `d(n) → ∞`.
Then for any observable `A` supported on `X` and decay rate `μ > 0`:
1. **Uniform Finite-to-Finite Cauchy Bound**: For all `T ≥ 0`, `n ≤ m`, and `|t| ≤ T`,
   `‖τ_t^{E_m}(A) - τ_t^{E_n}(A)‖ ≤ 2 ‖A‖ J |X|^2 Δ T (exp(4 J Δ^2 e^μ T) - 1) exp(-μ d(n))`.
2. **Existence and Compact-Interval Uniform Convergence**: By completeness of `𝓐`, there exists a
   limiting infinite-volume trajectory `τ_inf : ℝ → 𝓐` such that `τ_t^{E_n}(A) → τ_inf t`
   pointwise for all `t : ℝ`, uniformly on every compact interval `[-T, T]`, with explicit
   exponential tail error `‖τ_inf t - τ_t^{E_n}(A)‖ ≤ C(X, A, T) exp(-μ d(n))`.
3. **Inherited Infinite-Volume Lieb-Robinson Light Cone**: For every finite region `Y` separated
   from `X` by `d_XY ≥ 1`, every observable `B` supported on `Y`, every `μ' > 0`, and every `t : ℝ`,
   `‖[τ_inf t, B]‖ ≤ 2 ‖A‖ ‖B‖ |X| (exp(2 J Δ e^{μ'} |t|) - 1) exp(-μ' d_XY)`.
-/
theorem thm_infinite_volume_lieb_robinson_cauchy_thermodynamic_limit
    {V E_all 𝓐 : Type*} [DecidableEq V] [DecidableEq E_all]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    (supp : E_all → Finset V) (h : E_all → 𝓐)
    (J : ℝ) (hJ : 0 ≤ J) (hnorm : ∀ e : E_all, ‖h e‖ ≤ J)
    (hloc : ∀ e₁ e₂ : E_all, Disjoint (supp e₁) (supp e₂) → comm (h e₁) (h e₂) = 0)
    (hiso : ∀ (S : Finset E_all) (s : ℝ) (Z : 𝓐),
      ‖heisenbergEvol (∑ e ∈ S, h e) s Z‖ ≤ ‖Z‖)
    (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ (S : Finset E_all) (e : E_all),
      (S.filter fun e' => ¬ Disjoint (supp e') (supp e)).card ≤ Δ)
    (E_seq : ℕ → Finset E_all) (hMono : Monotone E_seq)
    (X : Finset V) (A : 𝓐)
    (hA_supp : ∀ e : E_all, Disjoint (supp e) X → comm (h e) A = 0)
    (d : ℕ → ℕ)
    (hd_inf : Tendsto d atTop atTop)
    (hdist : ∀ n m : ℕ, n ≤ m → ∀ e ∈ E_seq m \ E_seq n, SeparatedBy supp X (supp e) (d n))
    (μ : ℝ) (hμ : 0 < μ) :
    (∀ (T : ℝ), 0 ≤ T → ∀ (n m : ℕ), n ≤ m → ∀ (t : ℝ), |t| ≤ T →
      ‖heisenbergEvol (∑ e ∈ E_seq m, h e) t A - heisenbergEvol (∑ e ∈ E_seq n, h e) t A‖ ≤
        2 * ‖A‖ * J * ((X.card : ℝ) ^ 2) * (Δ : ℝ) * T *
          (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1) *
          Real.exp (-μ * (d n : ℝ))) ∧
    (∃ τ_inf : ℝ → 𝓐,
      (∀ t : ℝ, Tendsto (fun n => heisenbergEvol (∑ e ∈ E_seq n, h e) t A) atTop (𝓝 (τ_inf t))) ∧
      (∀ T : ℝ, 0 ≤ T →
        TendstoUniformlyOn (fun n t => heisenbergEvol (∑ e ∈ E_seq n, h e) t A)
          τ_inf atTop (Set.Icc (-T) T)) ∧
      (∀ (T : ℝ), 0 ≤ T → ∀ (n : ℕ) (t : ℝ), |t| ≤ T →
        ‖τ_inf t - heisenbergEvol (∑ e ∈ E_seq n, h e) t A‖ ≤
          2 * ‖A‖ * J * ((X.card : ℝ) ^ 2) * (Δ : ℝ) * T *
            (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1) *
            Real.exp (-μ * (d n : ℝ))) ∧
      (∀ (Y : Finset V) (d_XY : ℕ), 1 ≤ d_XY → SeparatedBy supp X Y d_XY →
        ∀ (B : 𝓐),
          (∀ e : E_all, Disjoint (supp e) Y → comm (h e) B = 0) →
          (Disjoint X Y → comm A B = 0) →
          ∀ (μ' : ℝ), 0 < μ' → ∀ (t : ℝ),
            ‖comm (τ_inf t) B‖ ≤
              2 * ‖A‖ * ‖B‖ * (X.card : ℝ) *
                (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ' * |t|) - 1) *
                Real.exp (-μ' * (d_XY : ℝ)))) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hΔ)
  -- Step 1: Finite-volume Lieb-Robinson bound restricted to any `E_seq n`.
  have hLR_fin : ∀ (n : ℕ) (Y : Finset V) (d_XY : ℕ), 1 ≤ d_XY →
      SeparatedBy (fun e : {x // x ∈ E_seq n} => supp e.1) X Y d_XY →
      ∀ (B : 𝓐),
        (∀ e : E_all, Disjoint (supp e) Y → comm (h e) B = 0) →
        (Disjoint X Y → comm A B = 0) →
        ∀ (ν : ℝ), 0 < ν → ∀ (s : ℝ),
          ‖comm (heisenbergEvol (∑ e ∈ E_seq n, h e) s A) B‖ ≤
            2 * ‖A‖ * ‖B‖ * (X.card : ℝ) *
              (Real.exp (2 * J * (Δ : ℝ) * Real.exp ν * |s|) - 1) *
              Real.exp (-ν * (d_XY : ℝ)) := by
    intro n Y d_XY hd_XY hsep_n B hB_supp hAB_comm ν hν s
    let En := {x : E_all // x ∈ E_seq n}
    have hsum_eq : (∑ e : En, h e.1) = ∑ e ∈ E_seq n, h e := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (E_seq n) h
    have hiso_n : ∀ (S : Finset En) (u : ℝ) (Z : 𝓐),
        ‖heisenbergEvol (∑ e ∈ S, h e.1) u Z‖ ≤ ‖Z‖ := by
      intro S u Z
      have hmap : (∑ e ∈ S, h e.1) = ∑ e ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, h e := by
        rw [Finset.sum_map]
        rfl
      rw [hmap]
      exact hiso _ u Z
    have hdeg_n : ∀ e : En, (overlapNeighbors (fun x : En => supp x.1) e).card ≤ Δ := by
      intro e
      have hcard : (overlapNeighbors (fun x : En => supp x.1) e).card ≤
          ((E_seq n).filter fun x => ¬ Disjoint (supp x) (supp e.1)).card := by
        let f : En ↪ E_all := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub : (overlapNeighbors (fun x : En => supp x.1) e).map f ⊆
            (E_seq n).filter fun x => ¬ Disjoint (supp x) (supp e.1) := by
          intro x hx
          rw [Finset.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          rw [overlapNeighbors, Finset.mem_filter] at hy
          exact Finset.mem_filter.mpr ⟨y.2, hy.2⟩
        rw [← Finset.card_map f]
        exact Finset.card_le_card hsub
      exact le_trans hcard (hdeg (E_seq n) e.1)
    have hmain := (thm_graph_lieb_robinson_exponential_light_cone
      (fun e : En => supp e.1) (fun e : En => h e.1)
      J hJ (fun e => hnorm e.1) (fun e₁ e₂ hd' => hloc e₁.1 e₂.1 hd')
      hiso_n Δ hΔ hdeg_n X Y d_XY hd_XY hsep_n A B
      (fun e hd' => hA_supp e.1 hd') (fun e hd' => hB_supp e.1 hd') hAB_comm ν hν s).2.1
    rwa [hsum_eq] at hmain
  -- Step 2: Uniform finite-to-finite Cauchy bound via Duhamel + connected-component shell decomposition.
  have hCauchy : ∀ (T : ℝ), 0 ≤ T → ∀ (n m : ℕ), n ≤ m → ∀ (t : ℝ), |t| ≤ T →
      ‖heisenbergEvol (∑ e ∈ E_seq m, h e) t A - heisenbergEvol (∑ e ∈ E_seq n, h e) t A‖ ≤
        2 * ‖A‖ * J * ((X.card : ℝ) ^ 2) * (Δ : ℝ) * T *
          (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1) *
          Real.exp (-μ * (d n : ℝ)) := by
    intro T hT n m hnm t htT
    let Hn : 𝓐 := ∑ e ∈ E_seq n, h e
    let Hm : 𝓐 := ∑ e ∈ E_seq m, h e
    have hsub_E : E_seq n ⊆ E_seq m := hMono hnm
    have hHdiff : Hm - Hn = ∑ e ∈ E_seq m \ E_seq n, h e := by
      dsimp [Hm, Hn]
      have hsplit := Finset.sum_sdiff hsub_E (f := h)
      exact (eq_sub_of_add_eq hsplit).symm
    -- Isolate the connected component `CX` of `X` inside `E_seq n`.
    let CX : Finset E_all := edgeBall supp (E_seq n) X (E_seq n).card
    have hCX_sub : CX ⊆ E_seq n := edgeBall_subset supp (E_seq n) X (E_seq n).card
    let H_CX : 𝓐 := ∑ e ∈ CX, h e
    let H_out : 𝓐 := ∑ e ∈ E_seq n \ CX, h e
    have hHn_split : H_CX + H_out = Hn := by
      dsimp [H_CX, H_out, Hn]
      rw [add_comm]
      exact Finset.sum_sdiff hCX_sub (f := h)
    have hCX_comm_out : Commute H_CX H_out := by
      rw [commute_iff_comm_eq_zero, comm_finset_sum_left_local]
      refine Finset.sum_eq_zero fun e₁ he₁ => ?_
      rw [comm_finset_sum_right_local]
      refine Finset.sum_eq_zero fun e₂ he₂ => ?_
      rw [Finset.mem_sdiff] at he₂
      apply hloc e₁ e₂
      by_contra hov
      have hmem := edgeBall_step_mem supp (E_seq n) X (E_seq n).card he₂.1 he₁
        (fun hd => hov hd.symm)
      rw [edgeBall_stabilizes supp (E_seq n) X] at hmem
      exact he₂.2 hmem
    have hout_comm_A : Commute H_out A := by
      rw [commute_iff_comm_eq_zero, comm_finset_sum_left_local]
      refine Finset.sum_eq_zero fun e he => ?_
      rw [Finset.mem_sdiff] at he
      apply hA_supp e
      by_contra hov
      have hmem0 : e ∈ edgeFrontier supp (E_seq n) X 0 := Finset.mem_filter.mpr ⟨he.1, hov⟩
      have hmemB : e ∈ CX := by
        dsimp [CX]
        rw [edgeBall, Finset.mem_biUnion]
        exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), hmem0⟩
      exact he.2 hmemB
    have hHn_eq_CX : ∀ s : ℝ, heisenbergEvol Hn s A = heisenbergEvol H_CX s A := by
      intro s
      rw [← hHn_split]
      exact heisenbergEvol_add_commute hCX_comm_out hout_comm_A s
    -- Choose elevated decay rate `ν = μ + log(2 Δ) > 0` so `exp(ν) = 2 Δ exp(μ)`.
    let ν : ℝ := μ + Real.log (2 * (Δ : ℝ))
    have h2Δ_gt1 : (1 : ℝ) < 2 * (Δ : ℝ) := by
      have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    have h2Δ_pos : (0 : ℝ) < 2 * (Δ : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (2 * (Δ : ℝ)) := Real.log_pos h2Δ_gt1
    have hν_pos : 0 < ν := add_pos hμ hlog_pos
    have hexp_ν : Real.exp ν = Real.exp μ * (2 * (Δ : ℝ)) := by
      dsimp [ν]
      rw [Real.exp_add, Real.exp_log h2Δ_pos]
    have hrate_eq : 2 * J * (Δ : ℝ) * Real.exp ν = 4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ := by
      rw [hexp_ν]
      ring
    -- Integrand bound uniformly for `|s| ≤ T`.
    let C_int : ℝ :=
      2 * ‖A‖ * J * ((X.card : ℝ) ^ 2) * (Δ : ℝ) *
        (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1) *
        Real.exp (-μ * (d n : ℝ))
    have hint_bound : ∀ s : ℝ, |s| ≤ T →
        ‖heisenbergEvol Hm (t - s) (comm (Hm - Hn) (heisenbergEvol Hn s A))‖ ≤ C_int := by
      intro s hsT
      have hiso_step :
          ‖heisenbergEvol Hm (t - s) (comm (Hm - Hn) (heisenbergEvol Hn s A))‖ ≤
            ‖comm (Hm - Hn) (heisenbergEvol Hn s A)‖ :=
        hiso (E_seq m) (t - s) _
      -- Split `E_seq m \ E_seq n` into edges touching `CX` (`Active`) and edges disjoint from `CX`.
      let Active : Finset E_all :=
        (E_seq m \ E_seq n).filter fun e => ∃ e' ∈ CX, ¬ Disjoint (supp e) (supp e')
      have hcomm_active :
          comm (Hm - Hn) (heisenbergEvol Hn s A) =
            ∑ e ∈ Active, comm (h e) (heisenbergEvol Hn s A) := by
        rw [hHdiff, comm_finset_sum_left_local]
        have hpart := (Finset.sum_filter_add_sum_filter_not (E_seq m \ E_seq n)
          (fun e => ∃ e' ∈ CX, ¬ Disjoint (supp e) (supp e'))
          (fun e => comm (h e) (heisenbergEvol Hn s A))).symm
        rw [hpart]
        have hinactive :
            ∑ e ∈ (E_seq m \ E_seq n).filter
                (fun e => ¬ ∃ e' ∈ CX, ¬ Disjoint (supp e) (supp e')),
              comm (h e) (heisenbergEvol Hn s A) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          rw [Finset.mem_filter] at he
          push Not at he
          rw [hHn_eq_CX s, ← commute_iff_comm_eq_zero]
          refine commute_heisenbergEvol_of_commute ?_ ?_ s
          · rw [commute_iff_comm_eq_zero, comm_finset_sum_right_local]
            refine Finset.sum_eq_zero fun e' he' => hloc e e' (he.2 e' he')
          · rw [commute_iff_comm_eq_zero]
            exact hA_supp e (hdist n m hnm e he.1).1.symm
        rw [hinactive, add_zero]
      -- Assign each active edge `e` its minimum frontier shell `shell e ≤ (E_seq n).card`.
      let hitSet : E_all → Finset ℕ := fun e =>
        (Finset.range ((E_seq n).card + 1)).filter fun k =>
          ∃ e' ∈ edgeFrontier supp (E_seq n) X k, ¬ Disjoint (supp e) (supp e')
      have hhit_nonempty : ∀ e ∈ Active, (hitSet e).Nonempty := by
        intro e he
        rw [Finset.mem_filter] at he
        obtain ⟨_, e', he'CX, hov⟩ := he
        dsimp [CX] at he'CX
        rw [edgeBall, Finset.mem_biUnion] at he'CX
        obtain ⟨k, hk, hfk⟩ := he'CX
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, ⟨e', hfk, hov⟩⟩⟩
      let shell : E_all → ℕ := fun e =>
        if hne : (hitSet e).Nonempty then (hitSet e).min' hne else 0
      have hshell_maps : ∀ e ∈ Active, shell e ∈ Finset.range ((E_seq n).card + 1) := by
        intro e he
        have hne := hhit_nonempty e he
        dsimp [shell]
        rw [dite_eq_left hne]
        exact (Finset.mem_filter.mp ((hitSet e).min'_mem hne)).1
      have hterm_le : ∀ k ∈ Finset.range ((E_seq n).card + 1),
          ∀ e ∈ Active.filter (fun x => shell x = k),
            ‖comm (h e) (heisenbergEvol Hn s A)‖ ≤
              2 * ‖A‖ * J * (X.card : ℝ) *
                (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1) *
                Real.exp (-ν * ((k + 1 : ℕ) : ℝ)) ∧
              d n ≤ k + 1 := by
        intro k _ e he
        rw [Finset.mem_filter] at he
        obtain ⟨heAct, hsh⟩ := he
        have heDiff : e ∈ E_seq m \ E_seq n := (Finset.mem_filter.mp heAct).1
        have hne := hhit_nonempty e heAct
        have hsh_eq : (hitSet e).min' hne = k := by
          dsimp [shell] at hsh
          rwa [dite_eq_left hne] at hsh
        have hk_mem : k ∈ hitSet e := by
          rw [← hsh_eq]
          exact (hitSet e).min'_mem hne
        obtain ⟨_, e', he'F, hov'⟩ := Finset.mem_filter.mp hk_mem
        -- Lower bound `d n ≤ k + 1` from `hdist`.
        have hdn_le : d n ≤ k + 1 := by
          obtain ⟨_, e₀, hX₀, hch⟩ :=
            (mem_edgeFrontier_iff_edgeChain supp (E_seq n) X k e').mp he'F
          have hch_all : EdgeChain supp k e₀.1 e' :=
            edgeChain_map (fun x : {x // x ∈ E_seq n} => supp x.1) supp Subtype.val
              (fun _ => rfl) hch
          have hov_e' : ¬ Disjoint (supp e') (supp e) := fun hd => hov' hd.symm
          by_contra hlt
          push Not at hlt
          exact (hdist n m hnm e heDiff).2 k hlt e₀.1 e' hX₀ hov_e' hch_all
        -- Exact separation `k + 1` inside `E_seq n` by minimality of `k`.
        have hsep_k : SeparatedBy (fun x : {x // x ∈ E_seq n} => supp x.1) X (supp e) (k + 1) := by
          refine ⟨(hdist n m hnm e heDiff).1, ?_⟩
          intro j hj e₁ e₂ he₁X he₂Y hch
          have hjlt : j < k := by omega
          have hj_lt_range : j < (E_seq n).card + 1 :=
            lt_trans hjlt (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
          have he₂F : e₂.1 ∈ edgeFrontier supp (E_seq n) X j :=
            (mem_edgeFrontier_iff_edgeChain supp (E_seq n) X j e₂.1).mpr ⟨e₂.2, e₁, he₁X, hch⟩
          have hj_hit : j ∈ hitSet e :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt_range,
              ⟨e₂.1, he₂F, fun hd => he₂Y hd.symm⟩⟩
          have hmin_le : k ≤ j := by
            rw [← hsh_eq]
            exact Finset.min'_le _ _ hj_hit
          omega
        have hlr := hLR_fin n (supp e) (k + 1) (Nat.succ_pos k) hsep_k (h e)
          (fun e₁ hd₁ => hloc e₁ e hd₁)
          (fun hdisj => by
            rw [comm_antisymm_local, hA_supp e hdisj.symm, neg_zero])
          ν hν_pos s
        have hexp_mono : Real.exp (2 * J * (Δ : ℝ) * Real.exp ν * |s|) - 1 ≤
            Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1 := by
          rw [hrate_eq]
          have hcoef : 0 ≤ 4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ := by positivity
          have hmul : 4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * |s| ≤
              4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T :=
            mul_le_mul_of_nonneg_left hsT hcoef
          linarith [Real.exp_le_exp.mpr hmul]
        refine ⟨?_, hdn_le⟩
        rw [norm_comm_symm_local]
        have hnn_exp : 0 ≤ Real.exp (2 * J * (Δ : ℝ) * Real.exp ν * |s|) - 1 := by
          have : 0 ≤ 2 * J * (Δ : ℝ) * Real.exp ν * |s| := by positivity
          linarith [Real.one_le_exp this]
        have hnn_expT : 0 ≤ Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1 := by
          have : 0 ≤ 4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T := by positivity
          linarith [Real.one_le_exp this]
        calc
          ‖comm (heisenbergEvol Hn s A) (h e)‖
              ≤ 2 * ‖A‖ * ‖h e‖ * (X.card : ℝ) *
                  (Real.exp (2 * J * (Δ : ℝ) * Real.exp ν * |s|) - 1) *
                  Real.exp (-ν * ((k + 1 : ℕ) : ℝ)) := hlr
          _ ≤ 2 * ‖A‖ * J * (X.card : ℝ) *
                  (Real.exp (2 * J * (Δ : ℝ) * Real.exp ν * |s|) - 1) *
                  Real.exp (-ν * ((k + 1 : ℕ) : ℝ)) := by
                have h1 : 2 * ‖A‖ * ‖h e‖ ≤ 2 * ‖A‖ * J :=
                  mul_le_mul_of_nonneg_left (hnorm e) (by positivity)
                have h2 : 2 * ‖A‖ * ‖h e‖ * (X.card : ℝ) ≤ 2 * ‖A‖ * J * (X.card : ℝ) :=
                  mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
                have h3 : 2 * ‖A‖ * ‖h e‖ * (X.card : ℝ) *
                      (Real.exp (2 * J * (Δ : ℝ) * Real.exp ν * |s|) - 1) ≤
                    2 * ‖A‖ * J * (X.card : ℝ) *
                      (Real.exp (2 * J * (Δ : ℝ) * Real.exp ν * |s|) - 1) :=
                  mul_le_mul_of_nonneg_right h2 hnn_exp
                exact mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
          _ ≤ 2 * ‖A‖ * J * (X.card : ℝ) *
                  (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1) *
                  Real.exp (-ν * ((k + 1 : ℕ) : ℝ)) := by
                have hpre : 0 ≤ 2 * ‖A‖ * J * (X.card : ℝ) :=
                  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg A)) hJ)
                    (Nat.cast_nonneg _)
                have h1 : 2 * ‖A‖ * J * (X.card : ℝ) *
                      (Real.exp (2 * J * (Δ : ℝ) * Real.exp ν * |s|) - 1) ≤
                    2 * ‖A‖ * J * (X.card : ℝ) *
                      (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1) :=
                  mul_le_mul_of_nonneg_left hexp_mono hpre
                exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      -- Bound cardinality of each shell fiber `S_k`.
      have hfiber_card : ∀ k ∈ Finset.range ((E_seq n).card + 1),
          (Active.filter (fun x => shell x = k)).card ≤ X.card * Δ ^ (k + 2) := by
        intro k _
        have hsub : Active.filter (fun x => shell x = k) ⊆
            (edgeFrontier supp (E_seq n) X k).biUnion fun e' =>
              (E_seq m).filter fun e => ¬ Disjoint (supp e) (supp e') := by
          intro e he
          rw [Finset.mem_filter] at he
          obtain ⟨heAct, hsh⟩ := he
          have hne := hhit_nonempty e heAct
          have hsh_eq : (hitSet e).min' hne = k := by
            dsimp [shell] at hsh
            rwa [dite_eq_left hne] at hsh
          have hk_mem : k ∈ hitSet e := by rw [← hsh_eq]; exact (hitSet e).min'_mem hne
          obtain ⟨_, e', he'F, hov⟩ := Finset.mem_filter.mp hk_mem
          have he_m : e ∈ E_seq m := (Finset.mem_sdiff.mp (Finset.mem_filter.mp heAct).1).1
          exact Finset.mem_biUnion.mpr ⟨e', he'F, Finset.mem_filter.mpr ⟨he_m, hov⟩⟩
        calc
          (Active.filter (fun x => shell x = k)).card
              ≤ ((edgeFrontier supp (E_seq n) X k).biUnion fun e' =>
                  (E_seq m).filter fun e => ¬ Disjoint (supp e) (supp e')).card :=
                Finset.card_le_card hsub
          _ ≤ ∑ e' ∈ edgeFrontier supp (E_seq n) X k,
                ((E_seq m).filter fun e => ¬ Disjoint (supp e) (supp e')).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ _e' ∈ edgeFrontier supp (E_seq n) X k, Δ :=
                Finset.sum_le_sum fun e' _ => hdeg (E_seq m) e'
          _ = (edgeFrontier supp (E_seq n) X k).card * Δ := by simp
          _ ≤ (X.card * Δ ^ (k + 1)) * Δ :=
                Nat.mul_le_mul_right Δ (edgeFrontier_card_le supp (E_seq n) X Δ hdeg k)
          _ = X.card * Δ ^ (k + 2) := by ring
      -- Assemble shell sum and cancel `Δ^{k+1}` against `exp(-ν (k + 1))`.
      let B_pre : ℝ :=
        2 * ‖A‖ * J * (X.card : ℝ) *
          (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1)
      have hB_pre_nn : 0 ≤ B_pre := by
        have harg : 0 ≤ 4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T := by positivity
        have hexp_ge : 0 ≤ Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1 := by
          linarith [Real.one_le_exp harg]
        dsimp [B_pre]
        positivity
      have hshell_sum :
          ∑ k ∈ Finset.range ((E_seq n).card + 1),
            ∑ e ∈ Active.filter (fun x => shell x = k),
              ‖comm (h e) (heisenbergEvol Hn s A)‖ ≤
            C_int := by
        have hper_k : ∀ k ∈ Finset.range ((E_seq n).card + 1),
            ∑ e ∈ Active.filter (fun x => shell x = k),
              ‖comm (h e) (heisenbergEvol Hn s A)‖ ≤
              C_int * ((2 : ℝ)⁻¹) ^ (k + 1) := by
          intro k hk
          by_cases hemp : (Active.filter (fun x => shell x = k)).Nonempty
          · obtain ⟨e₀, he₀⟩ := hemp
            have hdn_le : d n ≤ k + 1 := (hterm_le k hk e₀ he₀).2
            have hexp_factor :
                Real.exp (-ν * ((k + 1 : ℕ) : ℝ)) =
                  Real.exp (-μ * ((k + 1 : ℕ) : ℝ)) * ((2 * (Δ : ℝ))⁻¹) ^ (k + 1) := by
              have h1 : -ν * ((k + 1 : ℕ) : ℝ) =
                  (-μ * ((k + 1 : ℕ) : ℝ)) + (((k + 1 : ℕ) : ℝ) * (-Real.log (2 * (Δ : ℝ)))) := by
                dsimp [ν]; ring
              rw [h1, Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_log h2Δ_pos]
            have hdn_exp : Real.exp (-μ * ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-μ * (d n : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hcast : (d n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hdn_le
              nlinarith
            have hcard_cast : ((Active.filter (fun x => shell x = k)).card : ℝ) ≤
                (X.card : ℝ) * (Δ : ℝ) ^ (k + 2) := by
              exact_mod_cast hfiber_card k hk
            have hcancel :
                (Δ : ℝ) ^ (k + 2) * ((2 * (Δ : ℝ))⁻¹) ^ (k + 1) =
                  (Δ : ℝ) * ((2 : ℝ)⁻¹) ^ (k + 1) := by
              have hne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔ_pos
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, mul_inv, mul_pow]
              calc
                (Δ : ℝ) ^ (k + 1) * (Δ : ℝ) * (((2 : ℝ)⁻¹) ^ (k + 1) * ((Δ : ℝ)⁻¹) ^ (k + 1))
                    = ((Δ : ℝ) * (Δ : ℝ)⁻¹) ^ (k + 1) * ((Δ : ℝ) * ((2 : ℝ)⁻¹) ^ (k + 1)) := by
                        rw [mul_pow]; ring
                _ = (Δ : ℝ) * ((2 : ℝ)⁻¹) ^ (k + 1) := by
                        rw [mul_inv_cancel₀ hne, one_pow, one_mul]
            calc
              ∑ e ∈ Active.filter (fun x => shell x = k),
                  ‖comm (h e) (heisenbergEvol Hn s A)‖
                  ≤ ∑ _e ∈ Active.filter (fun x => shell x = k),
                      (B_pre * Real.exp (-ν * ((k + 1 : ℕ) : ℝ))) :=
                    Finset.sum_le_sum fun e he => (hterm_le k hk e he).1
              _ = ((Active.filter (fun x => shell x = k)).card : ℝ) *
                    (B_pre * Real.exp (-ν * ((k + 1 : ℕ) : ℝ))) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((X.card : ℝ) * (Δ : ℝ) ^ (k + 2)) *
                    (B_pre * Real.exp (-ν * ((k + 1 : ℕ) : ℝ))) := by
                    exact mul_le_mul_of_nonneg_right hcard_cast
                      (mul_nonneg hB_pre_nn (Real.exp_nonneg _))
              _ = B_pre * (X.card : ℝ) *
                    ((Δ : ℝ) ^ (k + 2) * ((2 * (Δ : ℝ))⁻¹) ^ (k + 1)) *
                    Real.exp (-μ * ((k + 1 : ℕ) : ℝ)) := by
                    rw [hexp_factor]; ring
              _ = B_pre * (X.card : ℝ) * (Δ : ℝ) *
                    Real.exp (-μ * ((k + 1 : ℕ) : ℝ)) * ((2 : ℝ)⁻¹) ^ (k + 1) := by
                    rw [hcancel]; ring
              _ ≤ B_pre * (X.card : ℝ) * (Δ : ℝ) *
                    Real.exp (-μ * (d n : ℝ)) * ((2 : ℝ)⁻¹) ^ (k + 1) := by
                    have hpre_nn : 0 ≤ B_pre * (X.card : ℝ) * (Δ : ℝ) := by positivity
                    have hpow_nn : 0 ≤ ((2 : ℝ)⁻¹) ^ (k + 1) := by positivity
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hdn_exp hpre_nn) hpow_nn
              _ = C_int * ((2 : ℝ)⁻¹) ^ (k + 1) := by
                    dsimp [C_int, B_pre]; ring
          · rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Finset.sum_empty]
            have hC_nn : 0 ≤ C_int := by
              have harg : 0 ≤ 4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T := by positivity
              have hexp_ge : 0 ≤ Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1 := by
                linarith [Real.one_le_exp harg]
              dsimp [C_int]
              positivity
            positivity
        calc
          ∑ k ∈ Finset.range ((E_seq n).card + 1),
              ∑ e ∈ Active.filter (fun x => shell x = k),
                ‖comm (h e) (heisenbergEvol Hn s A)‖
              ≤ ∑ k ∈ Finset.range ((E_seq n).card + 1), C_int * ((2 : ℝ)⁻¹) ^ (k + 1) :=
                Finset.sum_le_sum hper_k
          _ = C_int * ∑ k ∈ Finset.range ((E_seq n).card + 1), ((2 : ℝ)⁻¹) ^ (k + 1) := by
                rw [← Finset.mul_sum]
          _ ≤ C_int * 1 := by
                have hC_nn : 0 ≤ C_int := by
                  have harg : 0 ≤ 4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T := by positivity
                  have hexp_ge : 0 ≤ Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1 := by
                    linarith [Real.one_le_exp harg]
                  dsimp [C_int]
                  positivity
                exact mul_le_mul_of_nonneg_left
                  (sum_half_pow_le_one ((E_seq n).card + 1)) hC_nn
          _ = C_int := mul_one C_int
      calc
        ‖heisenbergEvol Hm (t - s) (comm (Hm - Hn) (heisenbergEvol Hn s A))‖
            ≤ ‖comm (Hm - Hn) (heisenbergEvol Hn s A)‖ := hiso_step
        _ = ‖∑ e ∈ Active, comm (h e) (heisenbergEvol Hn s A)‖ := by rw [hcomm_active]
        _ ≤ ∑ e ∈ Active, ‖comm (h e) (heisenbergEvol Hn s A)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range ((E_seq n).card + 1),
              ∑ e ∈ Active.filter (fun x => shell x = k),
                ‖comm (h e) (heisenbergEvol Hn s A)‖ :=
              (Finset.sum_fiberwise_of_maps_to hshell_maps _).symm
        _ ≤ C_int := hshell_sum
    -- Integrate the Duhamel norm bound over `0..t`.
    rw [heisenbergEvol_sub_eq_duhamel Hn Hm A t]
    have huIoc_abs : ∀ s ∈ Set.uIoc (0 : ℝ) t, |s| ≤ T := by
      intro s hs
      have hst : |s| ≤ |t| := by
        rw [Set.mem_uIoc] at hs
        rcases hs with ⟨h0s, hst⟩ | ⟨hts, hs0⟩
        · rw [abs_of_pos h0s, abs_of_pos (lt_of_lt_of_le h0s hst)]
          exact hst
        · rw [abs_of_nonpos hs0, abs_of_neg (lt_of_lt_of_le hts hs0)]
          linarith
      exact le_trans hst htT
    have hC_nn : 0 ≤ C_int := by
      have harg : 0 ≤ 4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T := by positivity
      have hexp_ge : 0 ≤ Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1 := by
        linarith [Real.one_le_exp harg]
      dsimp [C_int]
      positivity
    calc
      ‖∫ s in (0 : ℝ)..t, heisenbergEvol Hm (t - s) (comm (Hm - Hn) (heisenbergEvol Hn s A))‖
          ≤ C_int * |t - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const
              (fun s hs => hint_bound s (huIoc_abs s hs))
      _ = C_int * |t| := by rw [sub_zero]
      _ ≤ C_int * T := mul_le_mul_of_nonneg_left htT hC_nn
      _ = 2 * ‖A‖ * J * ((X.card : ℝ) ^ 2) * (Δ : ℝ) * T *
            (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1) *
            Real.exp (-μ * (d n : ℝ)) := by
            dsimp [C_int]; ring
  -- Step 3: Exponential decay `exp(-μ d(n)) → 0`.
  have hexp_zero : Tendsto (fun n : ℕ => Real.exp (-μ * (d n : ℝ))) atTop (𝓝 0) := by
    have hd_real : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hd_inf
    have hneg : Tendsto (fun n : ℕ => -μ * (d n : ℝ)) atTop atBot := by
      have hpos : Tendsto (fun n : ℕ => μ * (d n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop hμ hd_real
      have := tendsto_neg_atTop_atBot.comp hpos
      simpa [Function.comp_def, neg_mul] using this
    exact Real.tendsto_exp_atBot.comp hneg
  -- Step 4: Pointwise CauchySeq and completeness give `τ_inf : ℝ → 𝓐`.
  have hex_lim : ∀ t : ℝ, ∃ L : 𝓐,
      Tendsto (fun n => heisenbergEvol (∑ e ∈ E_seq n, h e) t A) atTop (𝓝 L) := by
    intro t
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let K : ℝ := 2 * ‖A‖ * J * ((X.card : ℝ) ^ 2) * (Δ : ℝ) * |t| *
      (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * |t|) - 1)
    have hK_nn : 0 ≤ K := by
      have harg : 0 ≤ 4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * |t| := by positivity
      have hexp_ge : 0 ≤ Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * |t|) - 1 := by
        linarith [Real.one_le_exp harg]
      dsimp [K]
      positivity
    have hK_zero : Tendsto (fun n : ℕ => K * Real.exp (-μ * (d n : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using hexp_zero.const_mul K
    have hev := (Metric.tendsto_atTop.mp hK_zero) ε hε
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    rcases le_total n m with hnm | hmn
    · have h1 := hCauchy |t| (abs_nonneg t) n m hnm t le_rfl
      have h2 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_nn (Real.exp_nonneg _))] at h2
      exact lt_of_le_of_lt h1 h2
    · have h1 := hCauchy |t| (abs_nonneg t) m n hmn t le_rfl
      have h2 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_nn (Real.exp_nonneg _))] at h2
      rw [← norm_neg, neg_sub]
      exact lt_of_le_of_lt h1 h2
  choose τ_inf hτ_tendsto using hex_lim
  -- Step 5: Tail error bound `‖τ_inf t - τ_n t‖ ≤ C(T) exp(-μ d(n))`.
  have hTail : ∀ (T : ℝ), 0 ≤ T → ∀ (n : ℕ) (t : ℝ), |t| ≤ T →
      ‖τ_inf t - heisenbergEvol (∑ e ∈ E_seq n, h e) t A‖ ≤
        2 * ‖A‖ * J * ((X.card : ℝ) ^ 2) * (Δ : ℝ) * T *
          (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1) *
          Real.exp (-μ * (d n : ℝ)) := by
    intro T hT n t htT
    have hnorm_tend :
        Tendsto (fun m : ℕ =>
            ‖heisenbergEvol (∑ e ∈ E_seq m, h e) t A - heisenbergEvol (∑ e ∈ E_seq n, h e) t A‖)
          atTop (𝓝 ‖τ_inf t - heisenbergEvol (∑ e ∈ E_seq n, h e) t A‖) :=
      ((hτ_tendsto t).sub tendsto_const_nhds).norm
    exact le_of_tendsto hnorm_tend
      (Filter.eventually_atTop.mpr ⟨n, fun m hnm => hCauchy T hT n m hnm t htT⟩)
  -- Step 6: Uniform convergence on `Icc (-T) T`.
  have hUnif : ∀ T : ℝ, 0 ≤ T →
      TendstoUniformlyOn (fun n t => heisenbergEvol (∑ e ∈ E_seq n, h e) t A)
        τ_inf atTop (Set.Icc (-T) T) := by
    intro T hT
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let K : ℝ := 2 * ‖A‖ * J * ((X.card : ℝ) ^ 2) * (Δ : ℝ) * T *
      (Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1)
    have hK_nn : 0 ≤ K := by
      have harg : 0 ≤ 4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T := by positivity
      have hexp_ge : 0 ≤ Real.exp (4 * J * ((Δ : ℝ) ^ 2) * Real.exp μ * T) - 1 := by
        linarith [Real.one_le_exp harg]
      dsimp [K]
      positivity
    have hK_zero : Tendsto (fun n : ℕ => K * Real.exp (-μ * (d n : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using hexp_zero.const_mul K
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hK_zero) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn t ht => ?_⟩
    have htT : |t| ≤ T := abs_le.mpr ht
    rw [dist_eq_norm]
    have h1 := hTail T hT n t htT
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_nn (Real.exp_nonneg _))] at h2
    exact lt_of_le_of_lt h1 h2
  -- Step 7: Inherited infinite-volume Lieb-Robinson light cone.
  have hLR_inf : ∀ (Y : Finset V) (d_XY : ℕ), 1 ≤ d_XY → SeparatedBy supp X Y d_XY →
      ∀ (B : 𝓐),
        (∀ e : E_all, Disjoint (supp e) Y → comm (h e) B = 0) →
        (Disjoint X Y → comm A B = 0) →
        ∀ (μ' : ℝ), 0 < μ' → ∀ (t : ℝ),
          ‖comm (τ_inf t) B‖ ≤
            2 * ‖A‖ * ‖B‖ * (X.card : ℝ) *
              (Real.exp (2 * J * (Δ : ℝ) * Real.exp μ' * |t|) - 1) *
              Real.exp (-μ' * (d_XY : ℝ)) := by
    intro Y d_XY hd_XY hsep B hB_supp hAB_comm μ' hμ' t
    have hcomm_tend :
        Tendsto (fun n : ℕ => ‖comm (heisenbergEvol (∑ e ∈ E_seq n, h e) t A) B‖)
          atTop (𝓝 ‖comm (τ_inf t) B‖) := by
      have hsub : Tendsto (fun n : ℕ =>
          heisenbergEvol (∑ e ∈ E_seq n, h e) t A * B -
            B * heisenbergEvol (∑ e ∈ E_seq n, h e) t A)
          atTop (𝓝 (τ_inf t * B - B * τ_inf t)) :=
        ((hτ_tendsto t).mul_const B).sub ((hτ_tendsto t).const_mul B)
      exact hsub.norm
    refine le_of_tendsto hcomm_tend (Filter.Eventually.of_forall fun n => ?_)
    have hsep_n : SeparatedBy (fun x : {x // x ∈ E_seq n} => supp x.1) X Y d_XY := by
      refine ⟨hsep.1, ?_⟩
      intro k hk e₁ e₂ he₁ he₂ hch
      have hch_all : EdgeChain supp k e₁.1 e₂.1 :=
        edgeChain_map (fun x : {x // x ∈ E_seq n} => supp x.1) supp Subtype.val (fun _ => rfl) hch
      exact hsep.2 k hk e₁.1 e₂.1 he₁ he₂ hch_all
    exact hLR_fin n Y d_XY hd_XY hsep_n B hB_supp hAB_comm μ' hμ' t
  exact ⟨hCauchy, τ_inf, hτ_tendsto, hUnif, hTail, hLR_inf⟩

/-! ## Section 2: Local Extensive-Norm ADHH / KMS Floquet Prethermalization -/

/-- Iterated commutator sequence `ad_{H_{a_1}} ⋯ ad_{H_{a_m}}(O)` indexed by `a : List Bool`,
where `true` selects `H₁` and `false` selects `H₂`. -/
def iterAd {𝓐 : Type*} [Ring 𝓐] (H₁ H₂ : 𝓐) : List Bool → 𝓐 → 𝓐
  | [], O => O
  | b :: rest, O => comm (if b then H₁ else H₂) (iterAd H₁ H₂ rest O)

/-- `k`-fold adjoint action `ad_X^k(Y)` in any ring `𝓐`. -/
def iterCommPow {𝓐 : Type*} [Ring 𝓐] (X : 𝓐) : ℕ → 𝓐 → 𝓐
  | 0, Y => Y
  | k + 1, Y => comm X (iterCommPow X k Y)

/-- Exact Bernoulli generating-series coefficients `b_k = B_k / k!` satisfying
`∑_{j=0}^n ((j+1)!)⁻¹ b_{n-j} = δ_{n,0}`. -/
def bernoulliSeriesCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      -(∑ j : Fin (k + 1), (((j.1 + 2)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (k - j.1))

/-- Right-logarithmic derivative terms `C_1 = X + Y`, `C_{r+2} = ((r+1)!)⁻¹ ad_X^{r+1}(Y)` of
`exp(t X) exp(t Y)`. -/
def bchDriveTerm {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (X Y : 𝓐) : ℕ → 𝓐
  | 0 => 0
  | 1 => X + Y
  | r + 2 => (((r + 1)! : ℕ) : ℝ)⁻¹ • iterCommPow X (r + 1) Y

/-- Degree-graded iterated Lie bracket `(ad_Ω^k(C))_m` used in the Magnus-BCH recursion. -/
def magnusIterBracket {𝓐 : Type*} [Ring 𝓐] (Ω C : ℕ → 𝓐) : ℕ → ℕ → 𝓐
  | 0, m => C m
  | k + 1, m =>
      ∑ j ∈ Finset.Icc 1 (m - 1), comm (Ω j) (magnusIterBracket Ω C k (m - j))

/-- All-order Lie-polynomial Baker-Campbell-Hausdorff / Floquet-Magnus coefficient `Ω_m(X, Y)`,
built purely from nested commutators of `X` and `Y`. -/
def magnusLieCoeff {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (X Y : 𝓐) : ℕ → 𝓐
  | 0 => 0
  | 1 => X + Y
  | m + 2 =>
      (((m + 2 : ℕ) : ℝ)⁻¹) •
        (bchDriveTerm X Y (m + 2) +
          ∑ k ∈ Finset.Icc 1 (m + 1),
            bernoulliSeriesCoeff k •
              magnusIterBracket (fun j => if j < m + 2 then magnusLieCoeff X Y j else 0)
                (bchDriveTerm X Y) k (m + 2))
termination_by m => m

/-- `n`-th order Lie-polynomial truncated Floquet-Magnus effective Hamiltonian
`H_eff^{(n)}(T) = ∑_{m=1}^n T^{m-1} Ω_m((1/2) H₁, (1/2) H₂)`. -/
def localEffectiveHamiltonian {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐]
    (H₁ H₂ : 𝓐) (n : ℕ) (T : ℝ) : 𝓐 :=
  ∑ m ∈ Finset.Icc 1 n, (T ^ (m - 1)) • magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m

/-- One-cycle Heisenberg stroboscopic map `Φ_T(O) = U(T) O U(T)⁻¹` for the periodic two-step
Floquet drive `U(T) = exp((T/2) H₁) exp((T/2) H₂)`. -/
def floquetCycleHeisenberg {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (H₁ H₂ : 𝓐) (T : ℝ) (O : 𝓐) : 𝓐 :=
  heisenbergEvol H₁ (T / 2) (heisenbergEvol H₂ (T / 2) O)

section FormalMagnusSeries

/-! ### Part 2.1: Exact Formal Power-Series `dexp` and All-Order Magnus-BCH Matching -/

private theorem two_pow_le_succ_factorial : ∀ k : ℕ, 2 ^ k ≤ (k + 1)!
  | 0 => by norm_num
  | k + 1 => by
      have ih := two_pow_le_succ_factorial k
      rw [pow_succ, Nat.factorial_succ]
      have h2 : 2 ≤ k + 2 := by omega
      calc
        2 ^ k * 2 ≤ (k + 1)! * 2 := Nat.mul_le_mul_right 2 ih
        _ ≤ (k + 1)! * (k + 2) := Nat.mul_le_mul_left _ h2
        _ = (k + 2) * (k + 1)! := Nat.mul_comm _ _

private theorem bernoulliSeriesCoeff_abs_le_one : ∀ k : ℕ, |bernoulliSeriesCoeff k| ≤ 1
  | 0 => by simp [bernoulliSeriesCoeff]
  | k + 1 => by
      rw [bernoulliSeriesCoeff, abs_neg]
      have htri :
          |∑ j : Fin (k + 1), (((j.1 + 2)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (k - j.1)| ≤
            ∑ j : Fin (k + 1), |(((j.1 + 2)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (k - j.1)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hterm : ∀ j : Fin (k + 1),
          |(((j.1 + 2)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (k - j.1)| ≤
            ((2 : ℝ)⁻¹) ^ (j.1 + 1) := by
        intro j
        have hrec : |bernoulliSeriesCoeff (k - j.1)| ≤ 1 :=
          bernoulliSeriesCoeff_abs_le_one (k - j.1)
        have hfac_pos : (0 : ℝ) < (((j.1 + 2)! : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (j.1 + 2)
        have hpow_le : (2 : ℝ) ^ (j.1 + 1) ≤ (((j.1 + 2)! : ℕ) : ℝ) := by
          exact_mod_cast two_pow_le_succ_factorial (j.1 + 1)
        have hinv_le : (((j.1 + 2)! : ℕ) : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (j.1 + 1))⁻¹ :=
          inv_anti₀ (by positivity) hpow_le
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hfac_pos))]
        calc
          (((j.1 + 2)! : ℕ) : ℝ)⁻¹ * |bernoulliSeriesCoeff (k - j.1)|
              ≤ (((j.1 + 2)! : ℕ) : ℝ)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hrec (inv_nonneg.mpr (le_of_lt hfac_pos))
          _ = (((j.1 + 2)! : ℕ) : ℝ)⁻¹ := mul_one _
          _ ≤ ((2 : ℝ) ^ (j.1 + 1))⁻¹ := hinv_le
          _ = ((2 : ℝ)⁻¹) ^ (j.1 + 1) := by rw [inv_pow]
      have hsum_fin :
          ∑ j : Fin (k + 1), ((2 : ℝ)⁻¹) ^ (j.1 + 1) =
            ∑ j ∈ Finset.range (k + 1), ((2 : ℝ)⁻¹) ^ (j + 1) :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ => ((2 : ℝ)⁻¹) ^ (j + 1)) (k + 1)
      calc
        |∑ j : Fin (k + 1), (((j.1 + 2)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (k - j.1)|
            ≤ ∑ j : Fin (k + 1), |(((j.1 + 2)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (k - j.1)| := htri
        _ ≤ ∑ j : Fin (k + 1), ((2 : ℝ)⁻¹) ^ (j.1 + 1) := Finset.sum_le_sum fun j _ => hterm j
        _ = ∑ j ∈ Finset.range (k + 1), ((2 : ℝ)⁻¹) ^ (j + 1) := hsum_fin
        _ ≤ 1 := sum_half_pow_le_one (k + 1)
termination_by k => k

private theorem bernoulli_inv_sum : ∀ n : ℕ,
    ∑ j ∈ Finset.range (n + 1), (((j + 1)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (n - j) =
      if n = 0 then 1 else 0
  | 0 => by simp [bernoulliSeriesCoeff]
  | n + 1 => by
      simp only [Nat.succ_ne_zero, ite_false]
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Nat.sub_zero]
      have hshift :
          ∑ k ∈ Finset.range (n + 1), (((k + 1 + 1)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (n + 1 - (k + 1)) =
            ∑ j : Fin (n + 1), (((j.1 + 2)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (n - j.1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => (((k + 2)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (n - k)) (n + 1)]
        refine Finset.sum_congr rfl fun k _ => by simp
      rw [hshift, bernoulliSeriesCoeff]
      ring

private def seriesOne {R : Type*} [Ring R] : ℕ → R
  | 0 => 1
  | _ + 1 => 0

private def seriesMul {R : Type*} [Ring R] (f g : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (k + 1), f i * g (k - i)

private def seriesPow {R : Type*} [Ring R] (f : ℕ → R) : ℕ → ℕ → R
  | 0 => seriesOne
  | n + 1 => seriesMul (seriesPow f n) f

private def seriesDeriv {R : Type*} [Ring R] [Algebra ℝ R] (f : ℕ → R) (k : ℕ) : R :=
  ((k + 1 : ℕ) : ℝ) • f (k + 1)

private def seriesComm {R : Type*} [Ring R] (f g : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (k + 1), comm (f i) (g (k - i))

private def seriesIterComm {R : Type*} [Ring R] (f : ℕ → R) : ℕ → (ℕ → R) → ℕ → R
  | 0, g => g
  | j + 1, g => seriesComm f (seriesIterComm f j g)

private def seriesExp {R : Type*} [Ring R] [Algebra ℝ R] (A : ℕ → R) (k : ℕ) : R :=
  ∑ r ∈ Finset.range (k + 1), (((r ! : ℕ) : ℝ)⁻¹) • seriesPow A r k

section FormalSeriesAlgebra

variable {R : Type*} [Ring R]

private theorem seriesMul_assoc (f g h : ℕ → R) :
    seriesMul (seriesMul f g) h = seriesMul f (seriesMul g h) := by
  ext k
  unfold seriesMul
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, ⟨p.1 - p.2, p.1⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, _, rfl⟩
    rfl
  · rintro ⟨b, ⟨c, d⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨b + c, b⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq]
      refine ⟨rfl, by omega, ?_⟩
      -- Wait: `d` is fixed by `b + c = d`? Let's use `k` directly!
      omega
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : k - b - (a - b) = k - a := by omega
    rw [h1]

end FormalSeriesAlgebra

end FormalMagnusSeries

end InfiniteVolumeLiebRobinsonADHHAndHomologicalCodes
end Work

