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

import Mathlib.Analysis.Calculus.Deriv.Pow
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
     `ZMod 6` (`n = 3`) where Knabe fails (`γ_Knabe ≤ 9/29 < 1/3`) while Gosset-Mozgunov (`γ_GM = 7/80 > 1/12`)
     certifies a positive global gap `E ≥ 1/48`.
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
set_option relaxedAutoImplicit false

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
        rw [Fin.sum_univ_eq_sum_range (fun k => (((k + 2)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (n - k)) (n + 1)]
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
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨rfl, hsub⟩ := heq
    congr 1
    omega
  · rintro ⟨b, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨b + c, b⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      omega
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : k - b - (a - b) = k - a := by omega
    rw [h1]

private theorem seriesMul_one (f : ℕ → R) : seriesMul f seriesOne = f := by
  ext k
  unfold seriesMul
  rw [Finset.sum_eq_single k]
  · simp [seriesOne]
  · intro i hi hne
    have hlt : i < k := by
      have := Finset.mem_range.mp hi
      omega
    have hpos : k - i ≠ 0 := by omega
    cases h : k - i with
    | zero => exact (hpos h).elim
    | succ m => simp [seriesOne]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim

private theorem one_seriesMul (f : ℕ → R) : seriesMul seriesOne f = f := by
  ext k
  unfold seriesMul
  rw [Finset.sum_eq_single 0]
  · simp [seriesOne]
  · intro i _ hne
    cases i with
    | zero => exact (hne rfl).elim
    | succ m => simp [seriesOne]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ k))).elim

private theorem seriesMul_zero_left (f : ℕ → R) : seriesMul (0 : ℕ → R) f = 0 := by
  ext k; simp [seriesMul]

private theorem seriesMul_zero_right (f : ℕ → R) : seriesMul f (0 : ℕ → R) = 0 := by
  ext k; simp [seriesMul]

private theorem seriesMul_add_left (f₁ f₂ g : ℕ → R) :
    seriesMul (f₁ + f₂) g = seriesMul f₁ g + seriesMul f₂ g := by
  ext k; simp [seriesMul, add_mul, Finset.sum_add_distrib]

private theorem seriesMul_add_right (f g₁ g₂ : ℕ → R) :
    seriesMul f (g₁ + g₂) = seriesMul f g₁ + seriesMul f g₂ := by
  ext k; simp [seriesMul, mul_add, Finset.sum_add_distrib]

private theorem seriesMul_sub_left (f₁ f₂ g : ℕ → R) :
    seriesMul (f₁ - f₂) g = seriesMul f₁ g - seriesMul f₂ g := by
  ext k; simp [seriesMul, sub_mul, Finset.sum_sub_distrib]

private theorem seriesMul_sub_right (f g₁ g₂ : ℕ → R) :
    seriesMul f (g₁ - g₂) = seriesMul f g₁ - seriesMul f g₂ := by
  ext k; simp [seriesMul, mul_sub, Finset.sum_sub_distrib]

private theorem seriesMul_neg_left (f g : ℕ → R) :
    seriesMul (-f) g = -seriesMul f g := by
  ext k; simp [seriesMul]

private theorem seriesMul_neg_right (f g : ℕ → R) :
    seriesMul f (-g) = -seriesMul f g := by
  ext k; simp [seriesMul]

private theorem seriesComm_eq_sub (f g : ℕ → R) :
    seriesComm f g = seriesMul f g - seriesMul g f := by
  ext k
  unfold seriesComm seriesMul
  simp only [Pi.sub_apply, BanachOperatorLieTrotterAndLiebRobinson.comm, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hsub : k - (k - i) = i := by omega
    rw [hsub]

private theorem seriesComm_add_right (f g₁ g₂ : ℕ → R) :
    seriesComm f (g₁ + g₂) = seriesComm f g₁ + seriesComm f g₂ := by
  ext k
  simp [seriesComm, comm_add_right_local, Finset.sum_add_distrib]

private theorem seriesComm_finset_sum_right {ι : Type*} (f : ℕ → R) (s : Finset ι) (g : ι → ℕ → R) :
    seriesComm f (∑ i ∈ s, g i) = ∑ i ∈ s, seriesComm f (g i) := by
  ext k
  simp only [seriesComm, Finset.sum_apply, comm_finset_sum_right_local]
  rw [Finset.sum_comm]

private theorem seriesPow_add (f : ℕ → R) (p : ℕ) :
    ∀ q : ℕ, seriesMul (seriesPow f p) (seriesPow f q) = seriesPow f (p + q)
  | 0 => by simp [seriesPow, seriesMul_one]
  | q + 1 => by
      rw [seriesPow, ← seriesMul_assoc, seriesPow_add f p q, ← Nat.add_assoc, seriesPow]

private theorem seriesPow_succ_left (f : ℕ → R) (n : ℕ) :
    seriesPow f (n + 1) = seriesMul f (seriesPow f n) := by
  have h := seriesPow_add f 1 n
  rw [Nat.add_comm 1 n] at h
  rw [← h, seriesPow, seriesPow, one_seriesMul]

private theorem seriesPow_neg (f : ℕ → R) :
    ∀ n : ℕ, seriesPow (-f) n = ((-1 : ℤ) ^ n) • seriesPow f n
  | 0 => by simp [seriesPow]
  | n + 1 => by
      ext k
      rw [seriesPow, seriesPow_neg f n, seriesPow, pow_succ]
      simp only [seriesMul, Pi.smul_apply, Pi.neg_apply, zsmul_eq_mul, mul_neg, neg_mul,
        Int.cast_mul, Int.cast_neg, Int.cast_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc, one_mul]

private theorem seriesPow_zero_of_lt {A : ℕ → R} (hA0 : A 0 = 0) :
    ∀ {r k : ℕ}, k < r → seriesPow A r k = 0
  | 0, k, h => (Nat.not_lt_zero k h).elim
  | r + 1, k, h => by
      rw [seriesPow_succ_left, seriesMul]
      refine Finset.sum_eq_zero fun i hi => ?_
      cases i with
      | zero => rw [hA0, zero_mul]
      | succ j =>
          have hlt : k - (j + 1) < r := by
            have := Finset.mem_range.mp hi
            omega
          rw [seriesPow_zero_of_lt hA0 hlt, mul_zero]

private theorem seriesMul_congr_le {f₁ f₂ g₁ g₂ : ℕ → R} {n : ℕ}
    (hf : ∀ k ≤ n, f₁ k = f₂ k) (hg : ∀ k ≤ n, g₁ k = g₂ k) :
    ∀ k ≤ n, seriesMul f₁ g₁ k = seriesMul f₂ g₂ k := by
  intro k hk
  unfold seriesMul
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [hf i (by omega), hg (k - i) (by omega)]

private theorem seriesPow_congr_le {A B : ℕ → R} {n : ℕ} (hAB : ∀ k ≤ n, A k = B k) :
    ∀ (r k : ℕ), k ≤ n → seriesPow A r k = seriesPow B r k
  | 0, _, _ => rfl
  | r + 1, k, hk =>
      seriesMul_congr_le (fun j hj => seriesPow_congr_le hAB r j hj) hAB k hk

private theorem seriesIterComm_add_right (f : ℕ → R) :
    ∀ (j : ℕ) (g₁ g₂ : ℕ → R),
      seriesIterComm f j (g₁ + g₂) = seriesIterComm f j g₁ + seriesIterComm f j g₂
  | 0, _, _ => rfl
  | j + 1, g₁, g₂ => by
      rw [seriesIterComm, seriesIterComm, seriesIterComm, seriesIterComm_add_right f j g₁ g₂,
        seriesComm_add_right]

private theorem seriesIterComm_finset_sum_right {ι : Type*} (f : ℕ → R) (s : Finset ι) :
    ∀ (j : ℕ) (g : ι → ℕ → R),
      seriesIterComm f j (∑ i ∈ s, g i) = ∑ i ∈ s, seriesIterComm f j (g i)
  | 0, _ => rfl
  | j + 1, g => by
      rw [seriesIterComm, seriesIterComm_finset_sum_right f s j g, seriesComm_finset_sum_right]
      rfl

private theorem seriesIterComm_add_idx (f : ℕ → R) (j₁ : ℕ) :
    ∀ (j₂ : ℕ) (g : ℕ → R),
      seriesIterComm f j₁ (seriesIterComm f j₂ g) = seriesIterComm f (j₁ + j₂) g
  | 0, _ => by simp [seriesIterComm]
  | j₂ + 1, g => by
      induction j₁ with
      | zero => simp [seriesIterComm]
      | succ a ih =>
          rw [seriesIterComm, ih, show a + 1 + (j₂ + 1) = (a + (j₂ + 1)) + 1 by omega,
            seriesIterComm]

private theorem seriesIterComm_zero_of_lt {f : ℕ → R} (hf0 : f 0 = 0) :
    ∀ {j k : ℕ} (g : ℕ → R), k < j → seriesIterComm f j g k = 0
  | 0, k, _, h => (Nat.not_lt_zero k h).elim
  | j + 1, k, g, h => by
      rw [seriesIterComm, seriesComm]
      refine Finset.sum_eq_zero fun i hi => ?_
      cases i with
      | zero => rw [hf0, comm_zero_left_local]
      | succ m =>
          have hlt : k - (m + 1) < j := by
            have := Finset.mem_range.mp hi
            omega
          rw [seriesIterComm_zero_of_lt hf0 g hlt, comm_zero_right_local]

end FormalSeriesAlgebra

section FormalSeriesRealAlgebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

private theorem seriesMul_smul_left (c : ℝ) (f g : ℕ → R) :
    seriesMul (c • f) g = c • seriesMul f g := by
  ext k; simp [seriesMul, Finset.smul_sum]

private theorem seriesMul_smul_right (c : ℝ) (f g : ℕ → R) :
    seriesMul f (c • g) = c • seriesMul f g := by
  ext k; simp [seriesMul, Finset.smul_sum]

private theorem seriesComm_smul_right (c : ℝ) (f g : ℕ → R) :
    seriesComm f (c • g) = c • seriesComm f g := by
  ext k; simp [seriesComm, comm_smul_right_local, Finset.smul_sum]

private theorem seriesIterComm_smul_right (c : ℝ) (f : ℕ → R) :
    ∀ (j : ℕ) (g : ℕ → R), seriesIterComm f j (c • g) = c • seriesIterComm f j g
  | 0, _ => rfl
  | j + 1, g => by
      rw [seriesIterComm, seriesIterComm, seriesIterComm_smul_right c f j g,
        seriesComm_smul_right]

private theorem seriesDeriv_zero : seriesDeriv (0 : ℕ → R) = 0 := by
  ext k; simp [seriesDeriv]

private theorem seriesDeriv_one : seriesDeriv (seriesOne : ℕ → R) = 0 := by
  ext k; simp [seriesDeriv, seriesOne]

private theorem seriesDeriv_add (f g : ℕ → R) :
    seriesDeriv (f + g) = seriesDeriv f + seriesDeriv g := by
  ext k; simp [seriesDeriv, smul_add]

private theorem seriesDeriv_smul (c : ℝ) (f : ℕ → R) :
    seriesDeriv (c • f) = c • seriesDeriv f := by
  ext k; simp only [seriesDeriv, Pi.smul_apply]; exact smul_comm _ _ _

private theorem seriesDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → R) :
    seriesDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, seriesDeriv (f i) := by
  ext k
  simp [seriesDeriv, Finset.smul_sum]

private theorem seriesDeriv_mul (f g : ℕ → R) :
    seriesDeriv (seriesMul f g) =
      seriesMul (seriesDeriv f) g + seriesMul f (seriesDeriv g) := by
  ext k
  unfold seriesDeriv seriesMul
  simp only [Pi.add_apply, Finset.smul_sum]
  have hsplit :
      ∑ i ∈ Finset.range (k + 2), ((k + 1 : ℕ) : ℝ) • (f i * g (k + 1 - i)) =
        (∑ i ∈ Finset.range (k + 2), (i : ℝ) • (f i * g (k + 1 - i))) +
        (∑ i ∈ Finset.range (k + 2), ((k + 1 - i : ℕ) : ℝ) • (f i * g (k + 1 - i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← add_smul]
    congr 1
    exact_mod_cast (Nat.add_sub_of_le hi').symm
  rw [hsplit]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, show k + 1 - (j + 1) = k - j by omega]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    rw [mul_smul_comm]
    congr 2
    · exact_mod_cast (by omega : k + 1 - i = k - i + 1)
    · congr 1; omega

private theorem eq_seriesOne_of_deriv_zero {f : ℕ → R}
    (hf0 : f 0 = 1) (hderiv : seriesDeriv f = 0) : f = seriesOne := by
  ext k
  cases k with
  | zero => exact hf0
  | succ m =>
      have hk := congrFun hderiv m
      simp only [seriesDeriv, Pi.zero_apply] at hk
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hmul := congrArg (fun x => (((m + 1 : ℕ) : ℝ)⁻¹) • x) hk
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hmul
      exact hmul

private theorem seriesExp_eq_sum_ge {A : ℕ → R} (hA0 : A 0 = 0) {k N : ℕ} (hkN : k ≤ N) :
    seriesExp A k = ∑ r ∈ Finset.range (N + 1), (((r ! : ℕ) : ℝ)⁻¹) • seriesPow A r k := by
  unfold seriesExp
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hkN 1)) ?_
  intro r _ hr
  rw [Finset.mem_range] at hr
  have hlt : k < r := by omega
  rw [seriesPow_zero_of_lt hA0 hlt, smul_zero]

private theorem seriesExp_zero_apply (A : ℕ → R) : seriesExp A 0 = 1 := by
  simp [seriesExp, seriesPow, seriesOne]

private theorem seriesExp_mul_neg {A : ℕ → R} (hA0 : A 0 = 0) :
    seriesMul (seriesExp A) (seriesExp (-A)) = seriesOne := by
  ext k
  unfold seriesMul
  have hterm : ∀ i ∈ Finset.range (k + 1),
      seriesExp A i * seriesExp (-A) (k - i) =
        (∑ p ∈ Finset.range (k + 1), (((p ! : ℕ) : ℝ)⁻¹) • seriesPow A p i) *
        (∑ q ∈ Finset.range (k + 1), (((q ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ q) • seriesPow A q (k - i)) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hki : k - i ≤ k := Nat.sub_le k i
    have hneg0 : (-A) 0 = 0 := by simp [hA0]
    rw [seriesExp_eq_sum_ge hA0 hi', seriesExp_eq_sum_ge hneg0 hki]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [seriesPow_neg A q]
    simp only [Pi.smul_apply, zsmul_eq_mul]
    have hcast : (((-1 : ℤ) ^ q : ℤ) : R) = ((-1 : ℝ) ^ q) • (1 : R) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      push_cast
      simp
    rw [hcast, smul_mul_assoc, one_mul, smul_smul]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  have hinner : ∀ p ∈ Finset.range (k + 1),
      ∑ i ∈ Finset.range (k + 1),
        ∑ q ∈ Finset.range (k + 1),
          ((((p ! : ℕ) : ℝ)⁻¹ * (((q ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ q)) •
            (seriesPow A p i * seriesPow A q (k - i))) =
      ∑ q ∈ Finset.range (k + 1),
        ((((p ! : ℕ) : ℝ)⁻¹ * (((q ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ q)) •
          seriesPow A (p + q) k) := by
    intro p _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    exact congrFun (seriesPow_add A p q) k
  rw [Finset.sum_congr rfl hinner]
  have hdiag :
      ∑ p ∈ Finset.range (k + 1),
        ∑ q ∈ Finset.range (k + 1),
          ((((p ! : ℕ) : ℝ)⁻¹ * (((q ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ q)) •
            seriesPow A (p + q) k) =
      ∑ r ∈ Finset.range (k + 1),
        (∑ p ∈ Finset.range (r + 1),
          (((p ! : ℕ) : ℝ)⁻¹ * ((((r - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (r - p)))) •
          seriesPow A r k := by
    simp_rw [Finset.sum_smul]
    rw [← Finset.sum_product']
    have hkill :
        ∑ x ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
          ((((x.1 ! : ℕ) : ℝ)⁻¹ * (((x.2 ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ x.2)) •
            seriesPow A (x.1 + x.2) k) =
        ∑ x ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun x => x.1 + x.2 ≤ k),
          ((((x.1 ! : ℕ) : ℝ)⁻¹ * (((x.2 ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ x.2)) •
            seriesPow A (x.1 + x.2) k) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x _ hx
      rw [Finset.mem_filter] at hx
      have hlt : k < x.1 + x.2 := by
        by_contra hle
        exact hx ⟨‹_›, by omega⟩
      rw [seriesPow_zero_of_lt hA0 hlt, smul_zero]
    rw [hkill, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨p₁, q₁⟩ hx₁ ⟨p₂, q₂⟩ hx₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hsum, rfl⟩ := heq
      congr 1; omega
    · rintro ⟨r, p⟩ hr
      simp only [Finset.mem_sigma, Finset.mem_range] at hr
      refine ⟨(p, r - p), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
    · rintro ⟨p, q⟩ _
      have hsub : p + q - p = q := Nat.add_sub_cancel_left p q
      simp [hsub]
  rw [hdiag]
  have hbinom : ∀ r : ℕ,
      ∑ p ∈ Finset.range (r + 1),
        (((p ! : ℕ) : ℝ)⁻¹ * ((((r - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (r - p))) =
        if r = 0 then 1 else 0 := by
    intro r
    have hfac_ne : ((r ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    have hterm_b : ∀ p ∈ Finset.range (r + 1),
        (((p ! : ℕ) : ℝ)⁻¹ * ((((r - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (r - p))) =
          ((r ! : ℕ) : ℝ)⁻¹ * ((r.choose p : ℝ) * (1 : ℝ) ^ p * (-1 : ℝ) ^ (r - p)) := by
      intro p hp
      have hpr : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hch : (r.choose p : ℝ) * ((p ! : ℕ) : ℝ) * (((r - p)! : ℕ) : ℝ) = ((r ! : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hpr
      have hp_ne : ((p ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
      have hq_ne : (((r - p)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - p)
      rw [one_pow, mul_one]
      have hch' : (r.choose p : ℝ) =
          ((r ! : ℕ) : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * (((r - p)! : ℕ) : ℝ)⁻¹) := by
        field_simp [hp_ne, hq_ne]
        linarith
      rw [hch']
      field_simp [hfac_ne, hp_ne, hq_ne]
    rw [Finset.sum_congr rfl hterm_b, ← Finset.mul_sum]
    have hadd := add_pow (1 : ℝ) (-1 : ℝ) r
    have hsum_eq : ∑ p ∈ Finset.range (r + 1), (r.choose p : ℝ) * (1 : ℝ) ^ p * (-1 : ℝ) ^ (r - p) =
        ((1 : ℝ) + (-1 : ℝ)) ^ r := by
      rw [hadd]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsum_eq, add_neg_cancel]
    cases r with
    | zero => simp
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  simp_rw [hbinom]
  rw [Finset.sum_eq_single 0]
  · simp [seriesPow]
  · intro r _ hr; simp [hr]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ k))).elim

private theorem seriesExp_neg_mul {A : ℕ → R} (hA0 : A 0 = 0) :
    seriesMul (seriesExp (-A)) (seriesExp A) = seriesOne := by
  have h := seriesExp_mul_neg (A := -A) (by simp [hA0])
  simpa [neg_neg] using h

/-- Homogeneous layer `F_j` in the algebraic `dexp` identity for `D(exp A) * exp(-A)`. -/
private def dexpLayer (A : ℕ → R) (j : ℕ) : ℕ → R :=
  ∑ p ∈ Finset.range (j + 1),
    (((p ! : ℕ) : ℝ)⁻¹ * ((((j - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j - p))) •
      seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A (j - p))

private theorem dexpLayer_zero (A : ℕ → R) : dexpLayer A 0 = 0 := by
  simp [dexpLayer, seriesPow, seriesDeriv_one, seriesMul_zero_left]

private theorem dexpLayer_recurrence (A : ℕ → R) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) • dexpLayer A (j + 1) =
      (if j = 0 then seriesDeriv A else 0) + seriesComm A (dexpLayer A j) := by
  unfold dexpLayer
  rw [Finset.smul_sum]
  have hsplit :
      ∑ p ∈ Finset.range (j + 2),
        ((j + 1 : ℕ) : ℝ) •
          ((((p ! : ℕ) : ℝ)⁻¹ * ((((j + 1 - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j + 1 - p))) •
            seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A (j + 1 - p))) =
      (∑ p ∈ Finset.range (j + 2),
        ((p : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((j + 1 - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j + 1 - p)))) •
          seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A (j + 1 - p))) +
      (∑ p ∈ Finset.range (j + 2),
        (((j + 1 - p : ℕ) : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((j + 1 - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j + 1 - p)))) •
          seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A (j + 1 - p))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [smul_smul, ← add_smul, ← add_mul]
    congr 2
    exact_mod_cast (Nat.add_sub_of_le hp').symm
  rw [hsplit]
  -- First sum: reindex `p = m + 1`, use `seriesDeriv_mul` on `A^{m+1} = A * A^m`.
  have hfirst :
      ∑ p ∈ Finset.range (j + 2),
        ((p : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((j + 1 - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j + 1 - p)))) •
          seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A (j + 1 - p)) =
      (if j = 0 then seriesDeriv A else 0) +
        seriesMul A (∑ m ∈ Finset.range (j + 1),
          (((m ! : ℕ) : ℝ)⁻¹ * ((((j - m)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j - m))) •
            seriesMul (seriesDeriv (seriesPow A m)) (seriesPow A (j - m))) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero]
    have hstep : ∀ m ∈ Finset.range (j + 1),
        (((m + 1 : ℕ) : ℝ) * ((((m + 1)! : ℕ) : ℝ)⁻¹ * ((((j + 1 - (m + 1))! : ℕ) : ℝ)⁻¹ *
            (-1 : ℝ) ^ (j + 1 - (m + 1))))) •
          seriesMul (seriesDeriv (seriesPow A (m + 1))) (seriesPow A (j + 1 - (m + 1))) =
        ((((m ! : ℕ) : ℝ)⁻¹ * ((((j - m)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j - m))) •
          seriesMul (seriesDeriv A) (seriesPow A j)) +
        ((((m ! : ℕ) : ℝ)⁻¹ * ((((j - m)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j - m))) •
          seriesMul A (seriesMul (seriesDeriv (seriesPow A m)) (seriesPow A (j - m)))) := by
      intro m hm
      have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : j + 1 - (m + 1) = j - m := by omega
      have hcoef : ((m + 1 : ℕ) : ℝ) * (((m + 1)! : ℕ) : ℝ)⁻¹ = ((m ! : ℕ) : ℝ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        field_simp [hne]
      rw [hsub, ← mul_assoc, hcoef, seriesPow_succ_left, seriesDeriv_mul, seriesMul_add_left,
        seriesMul_assoc, seriesPow_add, Nat.add_sub_of_le hmj, seriesMul_assoc, smul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_smul]
      have hbinom :
          ∑ m ∈ Finset.range (j + 1),
            (((m ! : ℕ) : ℝ)⁻¹ * ((((j - m)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j - m))) =
            if j = 0 then 1 else 0 := by
        have hfac_ne : ((j ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        have htb : ∀ m ∈ Finset.range (j + 1),
            (((m ! : ℕ) : ℝ)⁻¹ * ((((j - m)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j - m))) =
              ((j ! : ℕ) : ℝ)⁻¹ * ((j.choose m : ℝ) * (1 : ℝ) ^ m * (-1 : ℝ) ^ (j - m)) := by
          intro m hm
          have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hch : (j.choose m : ℝ) * ((m ! : ℕ) : ℝ) * (((j - m)! : ℕ) : ℝ) = ((j ! : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
          have hm_ne : ((m ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
          have hq_ne : (((j - m)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j - m)
          rw [one_pow, mul_one]
          have hch' : (j.choose m : ℝ) =
              ((j ! : ℕ) : ℝ) * (((m ! : ℕ) : ℝ)⁻¹ * (((j - m)! : ℕ) : ℝ)⁻¹) := by
            field_simp [hm_ne, hq_ne]; linarith
          rw [hch']; field_simp [hfac_ne, hm_ne, hq_ne]
        rw [Finset.sum_congr rfl htb, ← Finset.mul_sum]
        have hsum_eq : ∑ m ∈ Finset.range (j + 1),
            (j.choose m : ℝ) * (1 : ℝ) ^ m * (-1 : ℝ) ^ (j - m) = ((1 : ℝ) + (-1 : ℝ)) ^ j := by
          rw [add_pow]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [hsum_eq, add_neg_cancel]
        cases j with
        | zero => simp
        | succ t => simp [zero_pow (Nat.succ_ne_zero t)]
      rw [hbinom]
      cases j with
      | zero => simp [seriesPow, seriesMul_one]
      | succ t => simp
    · ext k
      simp only [seriesMul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.smul_sum]
  -- Second sum: drop `p = j + 1`, pull out `-A` on the right.
  have hsecond :
      ∑ p ∈ Finset.range (j + 2),
        (((j + 1 - p : ℕ) : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((j + 1 - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j + 1 - p)))) •
          seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A (j + 1 - p)) =
      -seriesMul (∑ p ∈ Finset.range (j + 1),
          (((p ! : ℕ) : ℝ)⁻¹ * ((((j - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j - p))) •
            seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A (j - p))) A := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
    have hstep : ∀ p ∈ Finset.range (j + 1),
        (((j + 1 - p : ℕ) : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((j + 1 - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j + 1 - p)))) •
          seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A (j + 1 - p)) =
        -((((p ! : ℕ) : ℝ)⁻¹ * ((((j - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j - p))) •
          seriesMul (seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A (j - p))) A) := by
      intro p hp
      have hpj : p ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hsub : j + 1 - p = (j - p) + 1 := by omega
      have hne : (((j - p + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j - p)
      have hcoef :
          ((j - p + 1 : ℕ) : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((j - p + 1)! : ℕ) : ℝ)⁻¹ *
            (-1 : ℝ) ^ (j - p + 1))) =
          -(((p ! : ℕ) : ℝ)⁻¹ * ((((j - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (j - p))) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ]
        field_simp [hne]
      rw [hsub, hcoef, neg_smul, seriesPow, ← seriesMul_assoc]
    rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib]
    congr 1
    ext k
    simp only [seriesMul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.smul_sum]
  rw [hfirst, hsecond, seriesComm_eq_sub, add_assoc, ← sub_eq_add_neg]

private theorem dexpLayer_eq_iterComm (A : ℕ → R) :
    ∀ j : ℕ, dexpLayer A (j + 1) = (((j + 1)! : ℕ) : ℝ)⁻¹ • seriesIterComm A j (seriesDeriv A)
  | 0 => by
      have h := dexpLayer_recurrence A 0
      rw [dexpLayer_zero] at h
      have hcz : seriesComm A (0 : ℕ → R) = 0 := by
        ext k; simp [seriesComm, comm_zero_right_local]
      rw [hcz, add_zero] at h
      simpa [seriesIterComm] using h
  | j + 1 => by
      have h := dexpLayer_recurrence A (j + 1)
      simp only [Nat.succ_ne_zero, ite_false, zero_add] at h
      rw [dexpLayer_eq_iterComm A j, seriesComm_smul_right] at h
      have hne : ((j + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j + 1)
      have hmul := congrArg (fun x => (((j + 2 : ℕ) : ℝ)⁻¹) • x) h
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at hmul
      rw [hmul, seriesIterComm]
      congr 1
      conv_rhs => rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]

private theorem seriesDeriv_seriesExp_mul_inv {A : ℕ → R} (hA0 : A 0 = 0) (k : ℕ) :
    seriesMul (seriesDeriv (seriesExp A)) (seriesExp (-A)) k =
      ∑ j ∈ Finset.range (k + 1), (((j + 1)! : ℕ) : ℝ)⁻¹ • seriesIterComm A j (seriesDeriv A) k := by
  have hneg0 : (-A) 0 = 0 := by simp [hA0]
  have hD : ∀ i ≤ k, seriesDeriv (seriesExp A) i =
      ∑ p ∈ Finset.range (k + 2), (((p ! : ℕ) : ℝ)⁻¹) • seriesDeriv (seriesPow A p) i := by
    intro i hi
    unfold seriesDeriv
    rw [seriesExp_eq_sum_ge hA0 (show i + 1 ≤ k + 1 by omega), Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_comm]
  have hE : ∀ i ≤ k, seriesExp (-A) (k - i) =
      ∑ q ∈ Finset.range (k + 2),
        (((q ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ q) • seriesPow A q (k - i) := by
    intro i _
    rw [seriesExp_eq_sum_ge hneg0 (show k - i ≤ k + 1 by omega)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [seriesPow_neg A q]
    simp only [Pi.smul_apply, zsmul_eq_mul]
    have hcast : (((-1 : ℤ) ^ q : ℤ) : R) = ((-1 : ℝ) ^ q) • (1 : R) := by
      rw [← Algebra.algebraMap_eq_smul_one]; push_cast; simp
    rw [hcast, smul_mul_assoc, one_mul, smul_smul]
  have hmul :
      seriesMul (seriesDeriv (seriesExp A)) (seriesExp (-A)) k =
        ∑ p ∈ Finset.range (k + 2), ∑ q ∈ Finset.range (k + 2),
          (((p ! : ℕ) : ℝ)⁻¹ * (((q ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ q)) •
            seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A q) k := by
    unfold seriesMul
    have hstep : ∀ i ∈ Finset.range (k + 1),
        seriesDeriv (seriesExp A) i * seriesExp (-A) (k - i) =
          (∑ p ∈ Finset.range (k + 2), (((p ! : ℕ) : ℝ)⁻¹) • seriesDeriv (seriesPow A p) i) *
          (∑ q ∈ Finset.range (k + 2),
            (((q ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ q) • seriesPow A q (k - i)) := by
      intro i hi
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hD i hi', hE i hi']
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.smul_sum]
  rw [hmul]
  have hkill_high :
      ∀ p q : ℕ, k + 1 < p + q →
        seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A q) k = 0 := by
    intro p q hgt
    unfold seriesMul seriesDeriv
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hp : i + 1 < p
    · rw [seriesPow_zero_of_lt hA0 hp, smul_zero, zero_mul]
    · have hq : k - i < q := by omega
      rw [seriesPow_zero_of_lt hA0 hq, mul_zero]
  have hgroup :
      ∑ p ∈ Finset.range (k + 2), ∑ q ∈ Finset.range (k + 2),
        (((p ! : ℕ) : ℝ)⁻¹ * (((q ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ q)) •
          seriesMul (seriesDeriv (seriesPow A p)) (seriesPow A q) k =
      ∑ r ∈ Finset.range (k + 2), dexpLayer A r k := by
    simp_rw [dexpLayer, Finset.sum_apply, Pi.smul_apply]
    rw [← Finset.sum_product']
    have hsub :
        ∑ x ∈ Finset.range (k + 2) ×ˢ Finset.range (k + 2),
          (((x.1 ! : ℕ) : ℝ)⁻¹ * (((x.2 ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ x.2)) •
            seriesMul (seriesDeriv (seriesPow A x.1)) (seriesPow A x.2) k =
        ∑ x ∈ (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun x => x.1 + x.2 ≤ k + 1),
          (((x.1 ! : ℕ) : ℝ)⁻¹ * (((x.2 ! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ x.2)) •
            seriesMul (seriesDeriv (seriesPow A x.1)) (seriesPow A x.2) k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x _ hx
      rw [Finset.mem_filter] at hx
      have hgt : k + 1 < x.1 + x.2 := by
        by_contra hle
        exact hx ⟨‹_›, by omega⟩
      rw [hkill_high x.1 x.2 hgt, smul_zero]
    rw [hsub, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hsum, rfl⟩ := heq
      congr 1; omega
    · rintro ⟨r, p⟩ hr
      simp only [Finset.mem_sigma, Finset.mem_range] at hr
      refine ⟨(p, r - p), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
    · rintro ⟨p, q⟩ _
      have hsub' : p + q - p = q := Nat.add_sub_cancel_left p q
      simp [hsub']
  rw [hgroup, Finset.sum_range_succ', dexpLayer_zero, Pi.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dexpLayer_eq_iterComm A j]
  rfl

omit [Algebra ℝ R] in
private theorem magnusIterBracket_congr {Ω₁ Ω₂ C : ℕ → R} {m : ℕ}
    (hΩ : ∀ j < m, Ω₁ j = Ω₂ j) :
    ∀ (k r : ℕ), r ≤ m → magnusIterBracket Ω₁ C k r = magnusIterBracket Ω₂ C k r
  | 0, _, _ => rfl
  | k + 1, r, hrm => by
      simp only [magnusIterBracket]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [hΩ j (by omega), magnusIterBracket_congr hΩ k (r - j) (by omega)]

omit [Algebra ℝ R] in
private theorem magnusIterBracket_eq_seriesIterComm {Ω C : ℕ → R} (hΩ0 : Ω 0 = 0) :
    ∀ (k m : ℕ), 1 ≤ m →
      magnusIterBracket Ω C k m = seriesIterComm Ω k (fun r => C (r + 1)) (m - 1)
  | 0, m, hm => by
      simp [magnusIterBracket, seriesIterComm, Nat.sub_add_cancel hm]
  | k + 1, m, hm => by
      rw [magnusIterBracket, seriesIterComm, seriesComm]
      have hrange : Finset.range (m - 1 + 1) = insert 0 (Finset.Icc 1 (m - 1)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrange, Finset.sum_insert (by simp), hΩ0, comm_zero_left_local, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hmj : 1 ≤ m - j := by omega
      have hsub : m - 1 - j = m - j - 1 := by omega
      rw [hsub, magnusIterBracket_eq_seriesIterComm hΩ0 k (m - j) hmj]

private theorem seriesDeriv_magnusLieCoeff (X Y : R) (k : ℕ) :
    seriesDeriv (magnusLieCoeff X Y) k =
      ∑ j ∈ Finset.range (k + 1),
        bernoulliSeriesCoeff j •
          seriesIterComm (magnusLieCoeff X Y) j (fun r => bchDriveTerm X Y (r + 1)) k := by
  cases k with
  | zero =>
      simp [seriesDeriv, magnusLieCoeff, bernoulliSeriesCoeff, seriesIterComm, bchDriveTerm]
  | succ m =>
      unfold seriesDeriv
      rw [magnusLieCoeff]
      have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      have hrange : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), bernoulliSeriesCoeff, one_smul, seriesIterComm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1
      have hcongr :
          magnusIterBracket (fun i => if i < m + 2 then magnusLieCoeff X Y i else 0)
            (bchDriveTerm X Y) j (m + 2) =
          magnusIterBracket (magnusLieCoeff X Y) (bchDriveTerm X Y) j (m + 2) :=
        magnusIterBracket_congr (fun i hi => by simp [hi]) j (m + 2) le_rfl
      rw [hcongr, magnusIterBracket_eq_seriesIterComm (by simp [magnusLieCoeff]) j (m + 2) (by omega)]
      rfl

private def linSeries (X : R) : ℕ → R
  | 1 => X
  | _ => 0

omit [Algebra ℝ R] in
private theorem seriesPow_linSeries (X : R) :
    ∀ (p k : ℕ), seriesPow (linSeries X) p k = if k = p then X ^ p else 0
  | 0, k => by cases k <;> simp [seriesPow, seriesOne]
  | p + 1, k => by
      rw [seriesPow, seriesMul]
      cases k with
      | zero => simp [linSeries]
      | succ m =>
          rw [Finset.sum_eq_single m]
          · rw [seriesPow_linSeries X p m]
            have hsub : m + 1 - m = 1 := by omega
            rw [hsub, linSeries]
            by_cases hmp : m = p
            · subst hmp; simp [pow_succ]
            · simp [hmp]
          · intro i hi hne
            have hi' := Finset.mem_range.mp hi
            have h1 : m + 1 - i ≠ 1 := by omega
            cases h : m + 1 - i with
            | zero => simp [linSeries]
            | succ t =>
                cases t with
                | zero => exact (h1 h).elim
                | succ _ => simp [linSeries]
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem seriesExp_linSeries (X : R) (k : ℕ) :
    seriesExp (linSeries X) k = (((k ! : ℕ) : ℝ)⁻¹) • X ^ k := by
  unfold seriesExp
  rw [Finset.sum_eq_single k]
  · simp [seriesPow_linSeries]
  · intro r _ hne; simp [seriesPow_linSeries, hne.symm]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim

private theorem seriesDeriv_seriesExp_linSeries (X : R) :
    seriesDeriv (seriesExp (linSeries X)) =
      seriesMul (fun k => if k = 0 then X else 0) (seriesExp (linSeries X)) := by
  ext k
  rw [seriesDeriv, seriesExp_linSeries, seriesMul, Finset.sum_eq_single 0]
  · simp only [ite_true, Nat.sub_zero, seriesExp_linSeries, mul_smul_comm, smul_smul]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hcoef : ((k + 1 : ℕ) : ℝ) * (((k + 1)! : ℕ) : ℝ)⁻¹ = ((k ! : ℕ) : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; field_simp [hne]
    rw [hcoef, pow_succ']
  · intro i _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ k))).elim

private theorem seriesExp_conj_linSeries (X Y : R) :
    seriesMul (seriesExp (linSeries X))
      (seriesMul (fun k => if k = 0 then Y else 0) (seriesExp (linSeries (-X)))) =
      fun k => (((k ! : ℕ) : ℝ)⁻¹) • iterCommPow X k Y := by
  have h1 : ∀ k : ℕ,
      seriesMul (seriesExp (linSeries X))
        (seriesMul (fun m => if m = 0 then Y else 0) (seriesExp (linSeries (-X)))) k =
      ∑ p ∈ Finset.range (k + 1),
        (((p ! : ℕ) : ℝ)⁻¹ * ((((k - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (k - p))) •
          (X ^ p * Y * X ^ (k - p)) := by
    intro k
    unfold seriesMul
    refine Finset.sum_congr rfl fun p hp => ?_
    have hneg_pow : ∀ m : ℕ, (-X) ^ m = ((-1 : ℝ) ^ m) • X ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
          rw [pow_succ, pow_succ, ihm, smul_mul_assoc, mul_neg, smul_neg, ← neg_smul, pow_succ]
          congr 1; ring
    rw [Finset.sum_eq_single 0]
    · simp only [ite_true, Nat.sub_zero, seriesExp_linSeries, hneg_pow]
      rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        smul_smul, mul_smul_comm, smul_smul, ← mul_assoc]
      congr 1; ring
    · intro i _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
  ext k
  rw [h1 k]
  induction k with
  | zero => simp [iterCommPow]
  | succ k ih =>
      have hcomm_eq :
          iterCommPow X (k + 1) Y =
            X * iterCommPow X k Y - iterCommPow X k Y * X := rfl
      have hgoal_scaled :
          ((k + 1 : ℕ) : ℝ) •
            ∑ p ∈ Finset.range (k + 2),
              (((p ! : ℕ) : ℝ)⁻¹ * ((((k + 1 - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (k + 1 - p))) •
                (X ^ p * Y * X ^ (k + 1 - p)) =
            ((k ! : ℕ) : ℝ)⁻¹ • iterCommPow X (k + 1) Y := by
        rw [Finset.smul_sum]
        have hsplit :
            ∑ p ∈ Finset.range (k + 2),
              ((k + 1 : ℕ) : ℝ) •
                ((((p ! : ℕ) : ℝ)⁻¹ * ((((k + 1 - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (k + 1 - p))) •
                  (X ^ p * Y * X ^ (k + 1 - p))) =
            (∑ p ∈ Finset.range (k + 2),
              ((p : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((k + 1 - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (k + 1 - p)))) •
                (X ^ p * Y * X ^ (k + 1 - p))) +
            (∑ p ∈ Finset.range (k + 2),
              (((k + 1 - p : ℕ) : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((k + 1 - p)! : ℕ) : ℝ)⁻¹ *
                (-1 : ℝ) ^ (k + 1 - p)))) • (X ^ p * Y * X ^ (k + 1 - p))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp' : p ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [smul_smul, ← add_smul, ← add_mul]
          congr 2
          exact_mod_cast (Nat.add_sub_of_le hp').symm
        rw [hsplit]
        have hA :
            ∑ p ∈ Finset.range (k + 2),
              ((p : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((k + 1 - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (k + 1 - p)))) •
                (X ^ p * Y * X ^ (k + 1 - p)) =
            X * (((k ! : ℕ) : ℝ)⁻¹ • iterCommPow X k Y) := by
          rw [← ih, Finset.mul_sum, Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hsub : k + 1 - (m + 1) = k - m := by omega
          have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          have hcoef : ((m + 1 : ℕ) : ℝ) * (((m + 1)! : ℕ) : ℝ)⁻¹ = ((m ! : ℕ) : ℝ)⁻¹ := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; field_simp [hne]
          rw [hsub, ← mul_assoc, hcoef, mul_smul_comm, pow_succ']
          simp only [mul_assoc]
        have hB :
            ∑ p ∈ Finset.range (k + 2),
              (((k + 1 - p : ℕ) : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((k + 1 - p)! : ℕ) : ℝ)⁻¹ *
                (-1 : ℝ) ^ (k + 1 - p)))) • (X ^ p * Y * X ^ (k + 1 - p)) =
            -((((k ! : ℕ) : ℝ)⁻¹ • iterCommPow X k Y) * X) := by
          rw [← ih, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_range_succ]
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp' : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          have hsub : k + 1 - p = (k - p) + 1 := by omega
          have hne : ((k - p + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k - p)
          have hcoef :
              ((k - p + 1 : ℕ) : ℝ) * (((p ! : ℕ) : ℝ)⁻¹ * ((((k - p + 1)! : ℕ) : ℝ)⁻¹ *
                (-1 : ℝ) ^ (k - p + 1))) =
              -(((p ! : ℕ) : ℝ)⁻¹ * ((((k - p)! : ℕ) : ℝ)⁻¹ * (-1 : ℝ) ^ (k - p))) := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ]
            field_simp [hne]
          rw [hsub, hcoef, neg_smul, smul_mul_assoc, pow_succ]
          simp only [mul_assoc]
        rw [hA, hB, mul_smul_comm, smul_mul_assoc, ← sub_eq_add_neg, ← smul_sub, ← hcomm_eq]
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hmul := congrArg (fun z => (((k + 1 : ℕ) : ℝ)⁻¹) • z) hgoal_scaled
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at hmul
      rw [hmul]
      congr 1
      conv_rhs => rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]

/-- **All-order algebraic Baker-Campbell-Hausdorff / Floquet-Magnus identity** in any associative
`ℝ`-algebra `R` (with zero norm restriction): `exp(Ω(X, Y)) = exp(t X) * exp(t Y)` identically
at every formal power-series degree `k : ℕ`. -/
private theorem seriesExp_magnusLieCoeff_eq (X Y : R) :
    seriesExp (magnusLieCoeff X Y) =
      seriesMul (seriesExp (linSeries X)) (seriesExp (linSeries Y)) := by
  let Ω := magnusLieCoeff X Y
  let D_C : ℕ → R := fun r => bchDriveTerm X Y (r + 1)
  have hΩ0 : Ω 0 = 0 := by simp [Ω, magnusLieCoeff]
  -- Step 1: `D(exp Ω) * exp(-Ω) = D_C` via `dexp` + `bernoulli_inv_sum`.
  have hLHS : seriesMul (seriesDeriv (seriesExp Ω)) (seriesExp (-Ω)) = D_C := by
    ext k
    rw [seriesDeriv_seriesExp_mul_inv hΩ0 k]
    have hD_eq : seriesDeriv Ω =
        fun r => ∑ j ∈ Finset.range (r + 1), bernoulliSeriesCoeff j • seriesIterComm Ω j D_C r := by
      ext r; exact seriesDeriv_magnusLieCoeff X Y r
    have hD_fin : ∀ r ≤ k, seriesDeriv Ω r =
        (∑ j ∈ Finset.range (k + 1), bernoulliSeriesCoeff j • seriesIterComm Ω j D_C) r := by
      intro r hr
      rw [hD_eq]
      simp only [Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hr 1)) ?_
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [seriesIterComm_zero_of_lt hΩ0 D_C (by omega), smul_zero]
    have hiter_congr : ∀ j ≤ k,
        seriesIterComm Ω j (seriesDeriv Ω) k =
          seriesIterComm Ω j
            (∑ l ∈ Finset.range (k + 1), bernoulliSeriesCoeff l • seriesIterComm Ω l D_C) k := by
      have hgen : ∀ (f₁ f₂ : ℕ → R), (∀ r ≤ k, f₁ r = f₂ r) →
          ∀ j r, r ≤ k → seriesIterComm Ω j f₁ r = seriesIterComm Ω j f₂ r := by
        intro f₁ f₂ hfg j
        induction j with
        | zero => intro r hr; exact hfg r hr
        | succ j ih =>
            intro r hr
            simp only [seriesIterComm, seriesComm]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' := Finset.mem_range.mp hi
            rw [ih (r - i) (by omega)]
      intro j _
      exact hgen _ _ hD_fin j k le_rfl
    have hrew :
        ∑ j ∈ Finset.range (k + 1), (((j + 1)! : ℕ) : ℝ)⁻¹ • seriesIterComm Ω j (seriesDeriv Ω) k =
        ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k + 1),
          ((((j + 1)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff l) •
            seriesIterComm Ω (j + l) D_C k := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hiter_congr j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
        seriesIterComm_finset_sum_right]
      simp only [Finset.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [seriesIterComm_smul_right, seriesIterComm_add_idx, Pi.smul_apply, smul_smul]
    rw [hrew, ← Finset.sum_product']
    have hfilt :
        ∑ x ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
          ((((x.1 + 1)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff x.2) •
            seriesIterComm Ω (x.1 + x.2) D_C k =
        ∑ x ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun x => x.1 + x.2 ≤ k),
          ((((x.1 + 1)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff x.2) •
            seriesIterComm Ω (x.1 + x.2) D_C k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x _ hx
      rw [Finset.mem_filter] at hx
      have hgt : k < x.1 + x.2 := by
        by_contra hle; exact hx ⟨‹_›, by omega⟩
      rw [seriesIterComm_zero_of_lt hΩ0 D_C hgt, smul_zero]
    rw [hfilt]
    have hgrp :
        ∑ x ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun x => x.1 + x.2 ≤ k),
          ((((x.1 + 1)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff x.2) •
            seriesIterComm Ω (x.1 + x.2) D_C k =
        ∑ n ∈ Finset.range (k + 1),
          (∑ j ∈ Finset.range (n + 1), (((j + 1)! : ℕ) : ℝ)⁻¹ * bernoulliSeriesCoeff (n - j)) •
            seriesIterComm Ω n D_C k := by
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨j, l⟩ hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
        simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · rintro ⟨j₁, l₁⟩ _ ⟨j₂, l₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨hsum, rfl⟩ := heq
        congr 1; omega
      · rintro ⟨n, j⟩ hn
        simp only [Finset.mem_sigma, Finset.mem_range] at hn
        refine ⟨(j, n - j), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
      · rintro ⟨j, l⟩ _
        have hsub : j + l - j = l := Nat.add_sub_cancel_left j l
        simp [hsub]
    rw [hgrp]
    simp_rw [bernoulli_inv_sum]
    rw [Finset.sum_eq_single 0]
    · simp [seriesIterComm]
    · intro n _ hn; simp [hn]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ k))).elim
  -- Step 2: `D(G) = D_C * G` where `G = exp(t X) * exp(t Y)`.
  let G := seriesMul (seriesExp (linSeries X)) (seriesExp (linSeries Y))
  have hlinX0 : linSeries X 0 = 0 := rfl
  have hnegX : -linSeries X = linSeries (-X) := by
    ext m; cases m with
    | zero => simp [linSeries]
    | succ m => cases m <;> simp [linSeries]
  have hDG : seriesDeriv G = seriesMul D_C G := by
    have hDC_eq :
        D_C = (fun k => if k = 0 then X else 0) +
          seriesMul (seriesExp (linSeries X))
            (seriesMul (fun k => if k = 0 then Y else 0) (seriesExp (linSeries (-X)))) := by
      rw [seriesExp_conj_linSeries]
      ext k
      cases k with
      | zero => simp [D_C, bchDriveTerm, iterCommPow]
      | succ m => simp [D_C, bchDriveTerm]
    dsimp [G]
    rw [seriesDeriv_mul, seriesDeriv_seriesExp_linSeries, seriesDeriv_seriesExp_linSeries,
      hDC_eq, seriesMul_add_left, seriesMul_assoc]
    congr 1
    rw [seriesMul_assoc, seriesMul_assoc, ← seriesMul_assoc (seriesExp (linSeries (-X))),
      ← hnegX, seriesExp_neg_mul hlinX0, one_seriesMul]
  -- Step 3: `D(exp(-Ω) * G) = 0` so `exp(-Ω) * G = 1`, hence `exp Ω = G`.
  have hD_neg : seriesDeriv (seriesExp (-Ω)) = -seriesMul (seriesExp (-Ω)) D_C := by
    have h0 : seriesDeriv (seriesMul (seriesExp (-Ω)) (seriesExp Ω)) = 0 := by
      rw [seriesExp_neg_mul hΩ0, seriesDeriv_one]
    rw [seriesDeriv_mul] at h0
    have h1 := congrArg (fun f => seriesMul f (seriesExp (-Ω))) h0
    rw [seriesMul_add_left, seriesMul_assoc, seriesExp_mul_neg hΩ0, seriesMul_one,
      seriesMul_assoc, hLHS, seriesMul_zero_left] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hD_prod : seriesDeriv (seriesMul (seriesExp (-Ω)) G) = 0 := by
    rw [seriesDeriv_mul, hD_neg, hDG, seriesMul_neg_left, seriesMul_assoc, neg_add_cancel]
  have h0_prod : seriesMul (seriesExp (-Ω)) G 0 = 1 := by
    simp [seriesMul, G, seriesExp_zero_apply]
  have hprod_one : seriesMul (seriesExp (-Ω)) G = seriesOne :=
    eq_seriesOne_of_deriv_zero h0_prod hD_prod
  calc
    seriesExp Ω = seriesMul (seriesExp Ω) seriesOne := (seriesMul_one _).symm
    _ = seriesMul (seriesExp Ω) (seriesMul (seriesExp (-Ω)) G) := by rw [hprod_one]
    _ = seriesMul (seriesMul (seriesExp Ω) (seriesExp (-Ω))) G := (seriesMul_assoc _ _ _).symm
    _ = seriesMul seriesOne G := by rw [seriesExp_mul_neg hΩ0]
    _ = G := one_seriesMul G

/-- Adjoint representation `ad_X : 𝓐 →ₗ[ℝ] 𝓐` as an element of `Module.End ℝ 𝓐`. -/
private def adMap {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (X : 𝓐) : Module.End ℝ 𝓐 where
  toFun Y := comm X Y
  map_add' Y₁ Y₂ := comm_add_right_local X Y₁ Y₂
  map_smul' r Y := comm_smul_right_local r X Y

private theorem adMap_comm {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (X Y : 𝓐) :
    adMap (comm X Y) = comm (adMap X) (adMap Y) := by
  ext Z
  change comm (comm X Y) Z = comm X (comm Y Z) - comm Y (comm X Z)
  have hj := comm_jacobi_local X Y Z
  exact eq_sub_of_add_eq hj.symm

private theorem adMap_add {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (X Y : 𝓐) :
    adMap (X + Y) = adMap X + adMap Y := by
  ext Z; exact comm_add_left_local X Y Z

private theorem adMap_smul {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (r : ℝ) (X : 𝓐) :
    adMap (r • X) = r • adMap X := by
  ext Z; exact comm_smul_left_local r X Z

private theorem adMap_zero {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] :
    adMap (0 : 𝓐) = 0 := by
  ext Z; exact comm_zero_left_local Z

private theorem adMap_finset_sum {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] {ι : Type*}
    (s : Finset ι) (f : ι → 𝓐) :
    adMap (∑ i ∈ s, f i) = ∑ i ∈ s, adMap (f i) := by
  ext Z
  simp only [LinearMap.sum_apply]
  exact comm_finset_sum_left_local s f Z

private theorem adMap_pow_apply {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (X O : 𝓐) :
    ∀ k : ℕ, ((adMap X) ^ k) O = iterCommPow X k O
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ', Module.End.mul_apply, adMap_pow_apply X O k]
      rfl

private theorem adMap_iterCommPow {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (X Y : 𝓐) :
    ∀ k : ℕ, adMap (iterCommPow X k Y) = iterCommPow (adMap X) k (adMap Y)
  | 0 => rfl
  | k + 1 => by
      rw [iterCommPow, iterCommPow, adMap_comm, adMap_iterCommPow X Y k]

private theorem adMap_bchDriveTerm {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (X Y : 𝓐) :
    ∀ m : ℕ, adMap (bchDriveTerm X Y m) = bchDriveTerm (adMap X) (adMap Y) m
  | 0 => adMap_zero
  | 1 => adMap_add X Y
  | r + 2 => by
      simp only [bchDriveTerm, adMap_smul, adMap_iterCommPow]

private theorem adMap_magnusIterBracket {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (Ω C : ℕ → 𝓐) :
    ∀ (k m : ℕ),
      adMap (magnusIterBracket Ω C k m) =
        magnusIterBracket (fun j => adMap (Ω j)) (fun j => adMap (C j)) k m
  | 0, _ => rfl
  | k + 1, m => by
      simp only [magnusIterBracket, adMap_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [adMap_comm, adMap_magnusIterBracket Ω C k (m - j)]

private theorem adMap_magnusLieCoeff {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐] (X Y : 𝓐) :
    ∀ m : ℕ, adMap (magnusLieCoeff X Y m) = magnusLieCoeff (adMap X) (adMap Y) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      match m with
      | 0 => simp [magnusLieCoeff, adMap_zero]
      | 1 => simp [magnusLieCoeff, adMap_add]
      | m + 2 =>
          rw [magnusLieCoeff, magnusLieCoeff, adMap_smul, adMap_add, adMap_bchDriveTerm,
            adMap_finset_sum]
          congr 2
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [adMap_smul, adMap_magnusIterBracket]
          congr 1
          have hC : (fun j => adMap (bchDriveTerm X Y j)) = bchDriveTerm (adMap X) (adMap Y) := by
            funext j; exact adMap_bchDriveTerm X Y j
          rw [hC]
          refine magnusIterBracket_congr (fun j hj => ?_) k (m + 2) le_rfl
          simp only [hj, ite_true]
          exact ih j hj

/-- Exact algebraic matching of the `≤ n` Taylor polynomials of `Φ_T(O)` and `Ψ_T^{(n)}(O)`
in any `ℝ`-algebra `𝓐`, with zero norm assumption on `H₁, H₂`. -/
private theorem truncated_bch_heisenberg_matching {𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐]
    (H₁ H₂ O : 𝓐) (n : ℕ) (T : ℝ) :
    ∑ M ∈ Finset.range (n + 1),
      ∑ q ∈ Finset.range (M + 1),
        (((T / 2) ^ (M - q) / (((M - q)! : ℕ) : ℝ)) * ((T / 2) ^ q / ((q ! : ℕ) : ℝ))) •
          iterCommPow H₁ (M - q) (iterCommPow H₂ q O) =
    ∑ M ∈ Finset.range (n + 1),
      (T ^ M) •
        (∑ r ∈ Finset.range (n + 1),
          (((r ! : ℕ) : ℝ)⁻¹) •
            (seriesPow (fun m => if m ≤ n then adMap (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m) else 0) r M) O) := by
  let X : Module.End ℝ 𝓐 := (2 : ℝ)⁻¹ • adMap H₁
  let Y : Module.End ℝ 𝓐 := (2 : ℝ)⁻¹ • adMap H₂
  let Ω : ℕ → Module.End ℝ 𝓐 := magnusLieCoeff X Y
  let Ωt : ℕ → Module.End ℝ 𝓐 := fun m => if m ≤ n then Ω m else 0
  have hΩ_eq : ∀ m, adMap (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m) = Ω m := by
    intro m
    rw [adMap_magnusLieCoeff, adMap_smul, adMap_smul]
  simp_rw [hΩ_eq]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hMn : M ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
  have hΩt0 : Ωt 0 = 0 := by simp [Ωt, Ω, magnusLieCoeff]
  have hΩ0 : Ω 0 = 0 := by simp [Ω, magnusLieCoeff]
  have hexp_eq : seriesExp Ωt M = seriesExp Ω M := by
    unfold seriesExp
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    exact seriesPow_congr_le (fun k hk => by simp only [Ωt, le_trans hk hMn, ↓reduceIte]) r M le_rfl
  have hbch := congrFun (seriesExp_magnusLieCoeff_eq X Y) M
  rw [← hexp_eq] at hbch
  have hpow_rhs :
      ∑ r ∈ Finset.range (n + 1), (((r ! : ℕ) : ℝ)⁻¹) • (seriesPow Ωt r M) O =
        (seriesExp Ωt M) O := by
    rw [seriesExp_eq_sum_ge hΩt0 hMn]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hpow_rhs, hbch]
  unfold seriesMul
  simp only [LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_bij (fun q _ => M - q) ?_ ?_ ?_ ?_
  · intro q hq; rw [Finset.mem_range] at hq ⊢; omega
  · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_range] at hq₁ hq₂; omega
  · intro p hp
    rw [Finset.mem_range] at hp
    exact ⟨M - p, Finset.mem_range.mpr (by omega), by omega⟩
  · intro q hq
    have hqM : q ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hsub : M - (M - q) = q := Nat.sub_sub_self hqM
    rw [hsub, seriesExp_linSeries, seriesExp_linSeries, Module.End.mul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply]
    have hpowX : X ^ (M - q) = (((2 : ℝ)⁻¹) ^ (M - q)) • (adMap H₁) ^ (M - q) := by
      dsimp [X]; rw [smul_pow]
    have hpowY : Y ^ q = (((2 : ℝ)⁻¹) ^ q) • (adMap H₂) ^ q := by
      dsimp [Y]; rw [smul_pow]
    rw [hpowX, hpowY]
    simp only [LinearMap.smul_apply, map_smul, adMap_pow_apply, smul_smul]
    congr 1
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]
    have hT : T ^ (M - q) * T ^ q = T ^ M := by rw [← pow_add, Nat.sub_add_cancel hqM]
    calc
      T ^ (M - q) * (2 : ℝ)⁻¹ ^ (M - q) * (((M - q)! : ℕ) : ℝ)⁻¹ *
          (T ^ q * (2 : ℝ)⁻¹ ^ q * ((q ! : ℕ) : ℝ)⁻¹)
          = (T ^ (M - q) * T ^ q) *
              ((((M - q)! : ℕ) : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (M - q) * (((q ! : ℕ) : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ q)) := by
            ring
      _ = T ^ M *
            ((((M - q)! : ℕ) : ℝ)⁻¹ * (((q ! : ℕ) : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (M - q) * (2 : ℝ)⁻¹ ^ q))) := by
            rw [hT]; ring
      _ = T ^ M * ((((M - q)! : ℕ) : ℝ)⁻¹ * ((((q ! : ℕ) : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ q) * (2 : ℝ)⁻¹ ^ (M - q))) := by
            ring

end FormalSeriesRealAlgebra

end FormalMagnusSeries

/-! ### Part 2.2: Rising-Factorial Local Commutator-Tree Bounds & Cluster Overlap Norms -/

section LocalClusterEngine

private def edgeTouch {V E : Type*} [DecidableEq V] [DecidableEq E]
    (supp : E → Finset V) (e₁ e₂ : E) : Prop :=
  e₁ = e₂ ∨ ¬ Disjoint (supp e₁) (supp e₂)

private instance instDecidableEdgeTouch {V E : Type*} [DecidableEq V] [DecidableEq E]
    (supp : E → Finset V) (e₁ e₂ : E) : Decidable (edgeTouch supp e₁ e₂) := by
  unfold edgeTouch
  infer_instance

private theorem edgeTouch_refl {V E : Type*} [DecidableEq V] [DecidableEq E]
    (supp : E → Finset V) (e : E) : edgeTouch supp e e :=
  Or.inl rfl

private theorem edgeTouch_symm {V E : Type*} [DecidableEq V] [DecidableEq E]
    (supp : E → Finset V) {e₁ e₂ : E} (h : edgeTouch supp e₁ e₂) : edgeTouch supp e₂ e₁ := by
  rcases h with rfl | hov
  · exact Or.inl rfl
  · exact Or.inr (fun hd => hov hd.symm)

private theorem card_edgeTouch_le {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (supp : E → Finset V) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ) (e₀ : E) :
    (Finset.univ.filter fun e : E => edgeTouch supp e e₀).card ≤ Δ := by
  by_cases hne : (supp e₀).Nonempty
  · have hsub : (Finset.univ.filter fun e : E => edgeTouch supp e e₀) ⊆ overlapNeighbors supp e₀ := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [overlapNeighbors, Finset.mem_filter]
      refine ⟨Finset.mem_univ e, ?_⟩
      rcases he.2 with rfl | hov
      · obtain ⟨v, hv⟩ := hne
        exact Finset.not_disjoint_iff.mpr ⟨v, hv, hv⟩
      · exact hov
    exact le_trans (Finset.card_le_card hsub) (hdeg e₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub : (Finset.univ.filter fun e : E => edgeTouch supp e e₀) ⊆ {e₀} := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_singleton]
      rcases he.2 with rfl | hov
      · rfl
      · exact (hov (by rw [hne]; exact Finset.disjoint_empty_right _)).elim
    exact le_trans (Finset.card_le_card hsub) (by simpa using hΔ)

private theorem card_incident_vertex_le {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (supp : E → Finset V) (Δ : ℕ)
    (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ) (v : V) :
    (Finset.univ.filter fun e : E => v ∈ supp e).card ≤ Δ := by
  by_cases hne : (Finset.univ.filter fun e : E => v ∈ supp e).Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    have hv0 : v ∈ supp e₀ := (Finset.mem_filter.mp he₀).2
    have hsub : (Finset.univ.filter fun e : E => v ∈ supp e) ⊆ overlapNeighbors supp e₀ := by
      intro e he
      rw [overlapNeighbors, Finset.mem_filter]
      exact ⟨Finset.mem_univ e, Finset.not_disjoint_iff.mpr ⟨v, (Finset.mem_filter.mp he).2, hv0⟩⟩
    exact le_trans (Finset.card_le_card hsub) (hdeg e₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le Δ

/-- Algebraic locality predicate: `K` commutes with every operator `Z` that commutes with all
generators `h₁ e, h₂ e` on edge set `F`. -/
private def EdgeGenLocal {E 𝓐 : Type*} [Ring 𝓐] (h₁ h₂ : E → 𝓐) (F : Finset E) (K : 𝓐) : Prop :=
  ∀ Z : 𝓐, (∀ e ∈ F, comm (h₁ e) Z = 0 ∧ comm (h₂ e) Z = 0) → comm K Z = 0

private theorem edgeGenLocal_gen₁ {E 𝓐 : Type*} [Ring 𝓐] (h₁ h₂ : E → 𝓐) (e : E) :
    EdgeGenLocal h₁ h₂ {e} (h₁ e) :=
  fun _ hZ => (hZ e (Finset.mem_singleton_self e)).1

private theorem edgeGenLocal_gen₂ {E 𝓐 : Type*} [Ring 𝓐] (h₁ h₂ : E → 𝓐) (e : E) :
    EdgeGenLocal h₁ h₂ {e} (h₂ e) :=
  fun _ hZ => (hZ e (Finset.mem_singleton_self e)).2

private theorem edgeGenLocal_smul {E 𝓐 : Type*} [Ring 𝓐] [Algebra ℝ 𝓐]
    {h₁ h₂ : E → 𝓐} {F : Finset E} {K : 𝓐} (hK : EdgeGenLocal h₁ h₂ F K) (r : ℝ) :
    EdgeGenLocal h₁ h₂ F (r • K) := by
  intro Z hZ
  rw [comm_smul_left_local, hK Z hZ, smul_zero]

private theorem edgeGenLocal_comm {E 𝓐 : Type*} [DecidableEq E] [Ring 𝓐]
    {h₁ h₂ : E → 𝓐} {F₁ F₂ : Finset E} {K₁ K₂ : 𝓐}
    (hK₁ : EdgeGenLocal h₁ h₂ F₁ K₁) (hK₂ : EdgeGenLocal h₁ h₂ F₂ K₂) :
    EdgeGenLocal h₁ h₂ (F₁ ∪ F₂) (comm K₁ K₂) := by
  intro Z hZ
  have h1 : comm K₁ Z = 0 := hK₁ Z fun e he => hZ e (Finset.mem_union_left F₂ he)
  have h2 : comm K₂ Z = 0 := hK₂ Z fun e he => hZ e (Finset.mem_union_right F₁ he)
  have hj := comm_jacobi_local K₁ K₂ Z
  rw [h2, comm_zero_right_local, h1, comm_zero_right_local, add_zero] at hj
  exact hj.symm

private theorem edgeGenLocal_comm_disjoint {V E 𝓐 : Type*} [DecidableEq V] [Ring 𝓐]
    {supp : E → Finset V} {h₁ h₂ : E → 𝓐}
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0)
    {F₁ F₂ : Finset E} {K₁ K₂ : 𝓐}
    (hK₁ : EdgeGenLocal h₁ h₂ F₁ K₁) (hK₂ : EdgeGenLocal h₁ h₂ F₂ K₂)
    (hdisj : ∀ e₁ ∈ F₁, ∀ e₂ ∈ F₂, Disjoint (supp e₁) (supp e₂)) :
    comm K₁ K₂ = 0 := by
  refine hK₁ K₂ fun e₁ he₁ => ⟨?_, ?_⟩
  · rw [comm_antisymm_local, hK₂ (h₁ e₁) fun e₂ he₂ =>
      ⟨(hloc e₂ e₁ (hdisj e₁ he₁ e₂ he₂).symm).1,
       (hloc e₂ e₁ (hdisj e₁ he₁ e₂ he₂).symm).2.2.1⟩, neg_zero]
  · rw [comm_antisymm_local, hK₂ (h₂ e₁) fun e₂ he₂ =>
      ⟨(hloc e₂ e₁ (hdisj e₁ he₁ e₂ he₂).symm).2.1,
       (hloc e₂ e₁ (hdisj e₁ he₁ e₂ he₂).symm).2.2.2⟩, neg_zero]

/-- Exact rising-factorial local commutator-tree bound for any `a : List Bool` acting on an
observable `O` supported on `(S, F)`, completely independent of total system volume `|E|`. -/
private theorem iterAd_norm_le_ascPoch
    {V E 𝓐 : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [NormedRing 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐)
    (j_loc : ℝ) (hj : 0 ≤ j_loc)
    (hnorm₁ : ∀ e : E, ‖h₁ e‖ ≤ j_loc) (hnorm₂ : ∀ e : E, ‖h₂ e‖ ≤ j_loc)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0)
    (Δ : ℕ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ)
    (a : List Bool) :
    ∀ (S : Finset V) (F : Finset E) (O : 𝓐),
      (∀ e : E, Disjoint (supp e) S → (∀ e' ∈ F, Disjoint (supp e) (supp e')) →
        comm (h₁ e) O = 0 ∧ comm (h₂ e) O = 0) →
      ‖iterAd (∑ e : E, h₁ e) (∑ e : E, h₂ e) a O‖ ≤
        (∏ k ∈ Finset.range a.length, ((S.card + F.card + k : ℕ) : ℝ)) *
          (2 * (Δ : ℝ) * j_loc) ^ a.length * ‖O‖ := by
  let H₁ : 𝓐 := ∑ e : E, h₁ e
  let H₂ : 𝓐 := ∑ e : E, h₂ e
  suffices hrev : ∀ (L : List Bool) (S : Finset V) (F : Finset E) (O : 𝓐),
      (∀ e : E, Disjoint (supp e) S → (∀ e' ∈ F, Disjoint (supp e) (supp e')) →
        comm (h₁ e) O = 0 ∧ comm (h₂ e) O = 0) →
      ‖iterAd H₁ H₂ L.reverse O‖ ≤
        (∏ k ∈ Finset.range L.length, ((S.card + F.card + k : ℕ) : ℝ)) *
          (2 * (Δ : ℝ) * j_loc) ^ L.length * ‖O‖ by
    intro S F O hO
    have h := hrev a.reverse S F O hO
    simpa only [List.reverse_reverse, List.length_reverse] using h
  intro L
  induction L with
  | nil =>
      intro S F O _
      simp [iterAd]
  | cons b rest ih =>
      intro S F O hO
      have hiter_append : ∀ (xs : List Bool) (x : Bool) (Z : 𝓐),
          iterAd H₁ H₂ (xs ++ [x]) Z = iterAd H₁ H₂ xs (comm (if x then H₁ else H₂) Z) := by
        intro xs x Z
        induction xs with
        | nil => simp [iterAd]
        | cons y ys ihy => simp only [List.cons_append, iterAd, ihy]
      rw [List.reverse_cons, hiter_append]
      let hsel : E → 𝓐 := fun e => if b then h₁ e else h₂ e
      have hHsel : (if b then H₁ else H₂) = ∑ e : E, hsel e := by
        cases b <;> rfl
      have hnorm_sel : ∀ e : E, ‖hsel e‖ ≤ j_loc := by
        intro e; cases b
        · exact hnorm₂ e
        · exact hnorm₁ e
      let Touch : Finset E :=
        Finset.univ.filter fun e => ¬ Disjoint (supp e) S ∨ ∃ e' ∈ F, ¬ Disjoint (supp e) (supp e')
      have hcomm_split : comm (if b then H₁ else H₂) O = ∑ e ∈ Touch, comm (hsel e) O := by
        rw [hHsel, comm_finset_sum_left_local]
        symm
        refine Finset.sum_subset (Finset.subset_univ Touch) ?_
        intro e _ he
        rw [Finset.mem_filter] at he
        have hdisj : Disjoint (supp e) S ∧ ∀ e' ∈ F, Disjoint (supp e) (supp e') := by
          by_contra hnot
          push Not at hnot
          refine he ⟨Finset.mem_univ e, ?_⟩
          by_cases hS : Disjoint (supp e) S
          · exact Or.inr (hnot hS)
          · exact Or.inl hS
        have h0 := hO e hdisj.1 hdisj.2
        cases b
        · exact h0.2
        · exact h0.1
      have hiter_sum : ∀ (xs : List Bool) (s : Finset E) (f : E → 𝓐),
          iterAd H₁ H₂ xs (∑ e ∈ s, f e) = ∑ e ∈ s, iterAd H₁ H₂ xs (f e) := by
        intro xs
        induction xs with
        | nil => intro s f; rfl
        | cons y ys ihy =>
            intro s f
            simp only [iterAd, ihy, comm_finset_sum_right_local]
      have hTouch_card : Touch.card ≤ (S.card + F.card) * Δ := by
        have hsub : Touch ⊆
            (S.biUnion fun v => Finset.univ.filter fun e : E => v ∈ supp e) ∪
            (F.biUnion fun e' => overlapNeighbors supp e') := by
          intro e he
          rw [Finset.mem_filter] at he
          rw [Finset.mem_union]
          rcases he.2 with hS | ⟨e', he'F, hov⟩
          · left
            obtain ⟨v, hve, hvS⟩ := Finset.not_disjoint_iff.mp hS
            exact Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hve⟩⟩
          · right
            exact Finset.mem_biUnion.mpr ⟨e', he'F,
              Finset.mem_filter.mpr ⟨Finset.mem_univ e, hov⟩⟩
        calc
          Touch.card
              ≤ ((S.biUnion fun v => Finset.univ.filter fun e : E => v ∈ supp e) ∪
                  (F.biUnion fun e' => overlapNeighbors supp e')).card := Finset.card_le_card hsub
          _ ≤ (S.biUnion fun v => Finset.univ.filter fun e : E => v ∈ supp e).card +
                (F.biUnion fun e' => overlapNeighbors supp e').card := Finset.card_union_le _ _
          _ ≤ (∑ v ∈ S, (Finset.univ.filter fun e : E => v ∈ supp e).card) +
                (∑ e' ∈ F, (overlapNeighbors supp e').card) :=
                Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
          _ ≤ (∑ _v ∈ S, Δ) + (∑ _e' ∈ F, Δ) :=
                Nat.add_le_add (Finset.sum_le_sum fun v _ => card_incident_vertex_le supp Δ hdeg v)
                  (Finset.sum_le_sum fun e' _ => hdeg e')
          _ = (S.card + F.card) * Δ := by simp [add_mul]
      have hterm : ∀ e ∈ Touch,
          ‖iterAd H₁ H₂ rest.reverse (comm (hsel e) O)‖ ≤
            (∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ)) *
              (2 * (Δ : ℝ) * j_loc) ^ rest.length * (2 * j_loc * ‖O‖) := by
        intro e _
        have hO' : ∀ e₁ : E, Disjoint (supp e₁) S →
            (∀ e' ∈ insert e F, Disjoint (supp e₁) (supp e')) →
            comm (h₁ e₁) (comm (hsel e) O) = 0 ∧ comm (h₂ e₁) (comm (hsel e) O) = 0 := by
          intro e₁ hS₁ hF₁
          have hd_e : Disjoint (supp e₁) (supp e) := hF₁ e (Finset.mem_insert_self e F)
          have hO1 := hO e₁ hS₁ (fun e' he' => hF₁ e' (Finset.mem_insert_of_mem he'))
          have hloc1 := hloc e₁ e hd_e
          constructor
          · rw [comm_jacobi_local, hO1.1, comm_zero_right_local, add_zero]
            cases b
            · rw [show hsel e = h₂ e from rfl, hloc1.2.1, comm_zero_left_local]
            · rw [show hsel e = h₁ e from rfl, hloc1.1, comm_zero_left_local]
          · rw [comm_jacobi_local, hO1.2, comm_zero_right_local, add_zero]
            cases b
            · rw [show hsel e = h₂ e from rfl, hloc1.2.2.2, comm_zero_left_local]
            · rw [show hsel e = h₁ e from rfl, hloc1.2.2.1, comm_zero_left_local]
        have hih := ih S (insert e F) (comm (hsel e) O) hO'
        have hcard_ins : S.card + (insert e F).card ≤ S.card + F.card + 1 := by
          have := Finset.card_insert_le e F
          omega
        have hprod_mono :
            ∏ k ∈ Finset.range rest.length, ((S.card + (insert e F).card + k : ℕ) : ℝ) ≤
              ∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k _ => ?_
          exact_mod_cast (by omega : S.card + (insert e F).card + k ≤ S.card + F.card + 1 + k)
        have hnorm_c : ‖comm (hsel e) O‖ ≤ 2 * j_loc * ‖O‖ := by
          calc
            ‖comm (hsel e) O‖ ≤ 2 * ‖hsel e‖ * ‖O‖ := norm_comm_le_local _ _
            _ ≤ 2 * j_loc * ‖O‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hnorm_sel e) (by norm_num)) (norm_nonneg O)
        have hbase_nn : 0 ≤ (2 * (Δ : ℝ) * j_loc) ^ rest.length := by positivity
        have hprod_nn : 0 ≤ ∏ k ∈ Finset.range rest.length,
            ((S.card + F.card + 1 + k : ℕ) : ℝ) :=
          Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
        calc
          ‖iterAd H₁ H₂ rest.reverse (comm (hsel e) O)‖
              ≤ (∏ k ∈ Finset.range rest.length, ((S.card + (insert e F).card + k : ℕ) : ℝ)) *
                  (2 * (Δ : ℝ) * j_loc) ^ rest.length * ‖comm (hsel e) O‖ := hih
          _ ≤ (∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ)) *
                  (2 * (Δ : ℝ) * j_loc) ^ rest.length * ‖comm (hsel e) O‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hprod_mono hbase_nn) (norm_nonneg _)
          _ ≤ (∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ)) *
                  (2 * (Δ : ℝ) * j_loc) ^ rest.length * (2 * j_loc * ‖O‖) :=
                mul_le_mul_of_nonneg_left hnorm_c (mul_nonneg hprod_nn hbase_nn)
      rw [hcomm_split, hiter_sum]
      have hprod_shift :
          ((S.card + F.card : ℕ) : ℝ) *
            (∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ)) =
          ∏ k ∈ Finset.range (rest.length + 1), ((S.card + F.card + k : ℕ) : ℝ) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.add_zero]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        congr 1; omega
      have hcard_cast : (Touch.card : ℝ) ≤ ((S.card + F.card : ℕ) : ℝ) * (Δ : ℝ) := by
        exact_mod_cast hTouch_card
      have hrhs_nn : 0 ≤ (∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ)) *
          (2 * (Δ : ℝ) * j_loc) ^ rest.length * (2 * j_loc * ‖O‖) := by
        have h1 : 0 ≤ ∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ) :=
          Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
        have h2 : 0 ≤ (2 * (Δ : ℝ) * j_loc) ^ rest.length := by positivity
        have h3 : 0 ≤ 2 * j_loc * ‖O‖ := by positivity
        exact mul_nonneg (mul_nonneg h1 h2) h3
      calc
        ‖∑ e ∈ Touch, iterAd H₁ H₂ rest.reverse (comm (hsel e) O)‖
            ≤ ∑ e ∈ Touch, ‖iterAd H₁ H₂ rest.reverse (comm (hsel e) O)‖ := norm_sum_le _ _
        _ ≤ ∑ _e ∈ Touch,
              ((∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ)) *
                (2 * (Δ : ℝ) * j_loc) ^ rest.length * (2 * j_loc * ‖O‖)) :=
              Finset.sum_le_sum hterm
        _ = (Touch.card : ℝ) *
              ((∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ)) *
                (2 * (Δ : ℝ) * j_loc) ^ rest.length * (2 * j_loc * ‖O‖)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((S.card + F.card : ℕ) : ℝ) * (Δ : ℝ)) *
              ((∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ)) *
                (2 * (Δ : ℝ) * j_loc) ^ rest.length * (2 * j_loc * ‖O‖)) :=
              mul_le_mul_of_nonneg_right hcard_cast hrhs_nn
        _ = (((S.card + F.card : ℕ) : ℝ) *
              (∏ k ∈ Finset.range rest.length, ((S.card + F.card + 1 + k : ℕ) : ℝ))) *
              ((2 * (Δ : ℝ) * j_loc) ^ (rest.length + 1)) * ‖O‖ := by
              rw [pow_succ]; ring
        _ = (∏ k ∈ Finset.range (b :: rest).length, ((S.card + F.card + k : ℕ) : ℝ)) *
              (2 * (Δ : ℝ) * j_loc) ^ (b :: rest).length * ‖O‖ := by
              rw [hprod_shift]; rfl

private theorem prod_ascPoch_eq_factorial_mul_choose (s : ℕ) (hs : 1 ≤ s) :
    ∀ m : ℕ, ∏ k ∈ Finset.range m, (s + k) = m ! * Nat.choose (s + m - 1) m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.prod_range_succ, prod_ascPoch_eq_factorial_mul_choose s hs m]
      have h1 : s + (m + 1) - 1 = (s + m - 1) + 1 := by omega
      rw [h1]
      have hch' : (s + m) * Nat.choose (s + m - 1) m = Nat.choose (s + m - 1 + 1) (m + 1) * (m + 1) := by
        have h2 : s + m - 1 + 1 = s + m := by omega
        conv_lhs => rw [← h2]
        exact Nat.add_one_mul_choose_eq (s + m - 1) m
      calc
        m ! * Nat.choose (s + m - 1) m * (s + m)
            = m ! * ((s + m) * Nat.choose (s + m - 1) m) := by ring
        _ = m ! * (Nat.choose (s + m - 1 + 1) (m + 1) * (m + 1)) := by rw [hch']
        _ = (m + 1)! * Nat.choose (s + m - 1 + 1) (m + 1) := by
            rw [Nat.factorial_succ]; ring

private theorem nat_choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hkn : k ≤ n
  · have hsum := Nat.sum_range_choose n
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    calc
      Nat.choose n k ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ n := hsum
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Local cluster representation bound: `K` decomposes into finite-support edge clusters of size
`≤ m` whose overlap sum at every edge `e₀` is at most `Λ`. -/
private def HasClusterBound {V E 𝓐 : Type*} [DecidableEq V] [DecidableEq E] [NormedRing 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐) (m : ℕ) (Λ : ℝ) (K : 𝓐) : Prop :=
  ∃ terms : List (Finset E × 𝓐),
    (terms.map Prod.snd).sum = K ∧
    (∀ p ∈ terms, p.1.Nonempty ∧ p.1.card ≤ m ∧ EdgeGenLocal h₁ h₂ p.1 p.2) ∧
    (∀ e₀ : E,
      ((terms.filter fun p => decide (∃ e ∈ p.1, edgeTouch supp e e₀)).map
        fun p => ‖p.2‖).sum ≤ Λ)

private theorem hasClusterBound_mono_m {V E 𝓐 : Type*} [DecidableEq V] [DecidableEq E] [NormedRing 𝓐]
    {supp : E → Finset V} {h₁ h₂ : E → 𝓐} {m₁ m₂ : ℕ} {Λ : ℝ} {K : 𝓐}
    (hm : m₁ ≤ m₂) (hK : HasClusterBound supp h₁ h₂ m₁ Λ K) :
    HasClusterBound supp h₁ h₂ m₂ Λ K := by
  obtain ⟨terms, hsum, hprop, hbd⟩ := hK
  exact ⟨terms, hsum, fun p hp => ⟨(hprop p hp).1, le_trans (hprop p hp).2.1 hm, (hprop p hp).2.2⟩, hbd⟩

private theorem hasClusterBound_mono_Λ {V E 𝓐 : Type*} [DecidableEq V] [DecidableEq E] [NormedRing 𝓐]
    {supp : E → Finset V} {h₁ h₂ : E → 𝓐} {m : ℕ} {Λ₁ Λ₂ : ℝ} {K : 𝓐}
    (hΛ : Λ₁ ≤ Λ₂) (hK : HasClusterBound supp h₁ h₂ m Λ₁ K) :
    HasClusterBound supp h₁ h₂ m Λ₂ K := by
  obtain ⟨terms, hsum, hprop, hbd⟩ := hK
  exact ⟨terms, hsum, hprop, fun e₀ => le_trans (hbd e₀) hΛ⟩

private theorem hasClusterBound_zero {V E 𝓐 : Type*} [DecidableEq V] [DecidableEq E] [NormedRing 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐) (m : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    HasClusterBound supp h₁ h₂ m Λ (0 : 𝓐) :=
  ⟨[], by simp, fun _ hp => (List.not_mem_nil hp).elim, fun _ => by simpa using hΛ⟩

private theorem hasClusterBound_add {V E 𝓐 : Type*} [DecidableEq V] [DecidableEq E] [NormedRing 𝓐]
    {supp : E → Finset V} {h₁ h₂ : E → 𝓐} {m : ℕ} {Λ₁ Λ₂ : ℝ} {K₁ K₂ : 𝓐}
    (hK₁ : HasClusterBound supp h₁ h₂ m Λ₁ K₁) (hK₂ : HasClusterBound supp h₁ h₂ m Λ₂ K₂) :
    HasClusterBound supp h₁ h₂ m (Λ₁ + Λ₂) (K₁ + K₂) := by
  obtain ⟨t₁, hs₁, hp₁, hb₁⟩ := hK₁
  obtain ⟨t₂, hs₂, hp₂, hb₂⟩ := hK₂
  refine ⟨t₁ ++ t₂, ?_, ?_, ?_⟩
  · rw [List.map_append, List.sum_append, hs₁, hs₂]
  · intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hp₁ p h1
    · exact hp₂ p h2
  · intro e₀
    rw [List.filter_append, List.map_append, List.sum_append]
    exact add_le_add (hb₁ e₀) (hb₂ e₀)

private theorem hasClusterBound_smul {V E 𝓐 : Type*} [DecidableEq V] [DecidableEq E]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    {supp : E → Finset V} {h₁ h₂ : E → 𝓐} {m : ℕ} {Λ : ℝ} {K : 𝓐}
    (r : ℝ) (hK : HasClusterBound supp h₁ h₂ m Λ K) :
    HasClusterBound supp h₁ h₂ m (|r| * Λ) (r • K) := by
  obtain ⟨terms, hsum, hprop, hbd⟩ := hK
  refine ⟨terms.map fun p => (p.1, r • p.2), ?_, ?_, ?_⟩
  · have hmap_sum : ∀ L : List (Finset E × 𝓐),
        ((L.map fun p => (p.1, r • p.2)).map Prod.snd).sum = r • (L.map Prod.snd).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih => simp only [List.map_cons, List.sum_cons, smul_add]; rw [ih]
    rw [hmap_sum, hsum]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(hprop q hq).1, (hprop q hq).2.1, edgeGenLocal_smul (hprop q hq).2.2 r⟩
  · intro e₀
    have hfilt : ∀ M : List (Finset E × 𝓐),
        (((M.map fun p => (p.1, r • p.2)).filter
            fun p => decide (∃ e ∈ p.1, edgeTouch supp e e₀)).map fun p => ‖p.2‖).sum ≤
          |r| * ((M.filter fun p => decide (∃ e ∈ p.1, edgeTouch supp e e₀)).map
            fun p => ‖p.2‖).sum := by
      intro M
      induction M with
      | nil => simp
      | cons a rest ih =>
          cases hcond : decide (∃ e ∈ a.1, edgeTouch supp e e₀)
          · simp only [List.map_cons, List.filter_cons, hcond, Bool.false_eq_true, ↓reduceIte]
            exact ih
          · simp only [List.map_cons, List.filter_cons, hcond, ↓reduceIte, List.sum_cons, mul_add]
            have h1 : ‖r • a.2‖ ≤ |r| * ‖a.2‖ := by
              simpa [Real.norm_eq_abs] using norm_smul_le r a.2
            exact add_le_add h1 ih
    exact le_trans (hfilt terms) (mul_le_mul_of_nonneg_left (hbd e₀) (abs_nonneg r))

private theorem hasClusterBound_finset_sum {V E 𝓐 ι : Type*} [DecidableEq V] [DecidableEq E]
    [NormedRing 𝓐] {supp : E → Finset V} {h₁ h₂ : E → 𝓐} {m : ℕ}
    (s : Finset ι) (Λ : ι → ℝ) (K : ι → 𝓐)
    (hK : ∀ i ∈ s, HasClusterBound supp h₁ h₂ m (Λ i) (K i)) :
    HasClusterBound supp h₁ h₂ m (∑ i ∈ s, Λ i) (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hasClusterBound_zero supp h₁ h₂ m le_rfl
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact hasClusterBound_add (hK a (Finset.mem_insert_self a t))
        (ih fun i hi => hK i (Finset.mem_insert_of_mem hi))

private theorem list_sum_filter_le_of_imp {α : Type*} (L : List α) (p q : α → Bool) (f : α → ℝ)
    (hf : ∀ a ∈ L, 0 ≤ f a) (himp : ∀ a ∈ L, p a = true → q a = true) :
    ((L.filter p).map f).sum ≤ ((L.filter q).map f).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      have ih' := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx hpx => himp x (List.mem_cons_of_mem a hx) hpx)
      cases hp : p a
      · cases hq : q a
        · simp [hp, hq, ih']
        · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons]
          linarith [hf a List.mem_cons_self]
      · have hq : q a = true := himp a List.mem_cons_self hp
        simp only [List.filter_cons, hp, hq, ↓reduceIte, List.map_cons, List.sum_cons]
        linarith

private theorem list_sum_filter_or_le {α : Type*} (L : List α) (p q : α → Bool) (f : α → ℝ)
    (hf : ∀ a ∈ L, 0 ≤ f a) :
    ((L.filter fun a => p a || q a).map f).sum ≤
      ((L.filter p).map f).sum + ((L.filter q).map f).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      have ih' := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
      have hfa := hf a List.mem_cons_self
      cases hp : p a <;> cases hq : q a <;>
        simp only [List.filter_cons, hp, hq, Bool.or_false, Bool.or_true,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> linarith

private theorem list_sum_filter_exists_le {α ι : Type*} (L : List α) (s : Finset ι)
    (P : ι → α → Prop) [∀ i a, Decidable (P i a)] (f : α → ℝ)
    (hf : ∀ a ∈ L, 0 ≤ f a) :
    ((L.filter fun a => decide (∃ i ∈ s, P i a)).map f).sum ≤
      ∑ i ∈ s, ((L.filter fun a => decide (P i a)).map f).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ t hi₀ ih =>
      rw [Finset.sum_insert hi₀]
      have hstep :
          ((L.filter fun a => decide (∃ i ∈ insert i₀ t, P i a)).map f).sum ≤
            ((L.filter fun a => decide (P i₀ a)).map f).sum +
              ((L.filter fun a => decide (∃ i ∈ t, P i a)).map f).sum := by
        have heq :
            (L.filter fun a => decide (∃ i ∈ insert i₀ t, P i a)) =
              L.filter fun a => decide (P i₀ a) || decide (∃ i ∈ t, P i a) := by
          refine List.filter_congr fun a _ => ?_
          simp [Finset.mem_insert]
        rw [heq]
        exact list_sum_filter_or_le L _ _ f hf
      linarith

/-- Master cluster-norm commutator bound: `[K₁, K₂]` has support size `≤ m₁ + m₂` and overlap
norm `≤ 2 (m₁ + m₂) Λ₁ Λ₂`. -/
private theorem hasClusterBound_comm {V E 𝓐 : Type*} [DecidableEq V] [DecidableEq E]
    [NormedRing 𝓐]
    {supp : E → Finset V} {h₁ h₂ : E → 𝓐}
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0)
    {m₁ m₂ : ℕ} {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂) {K₁ K₂ : 𝓐}
    (hK₁ : HasClusterBound supp h₁ h₂ m₁ Λ₁ K₁) (hK₂ : HasClusterBound supp h₁ h₂ m₂ Λ₂ K₂) :
    HasClusterBound supp h₁ h₂ (m₁ + m₂) (2 * ((m₁ + m₂ : ℕ) : ℝ) * Λ₁ * Λ₂) (comm K₁ K₂) := by
  obtain ⟨L₁, hs₁, hp₁, hb₁⟩ := hK₁
  obtain ⟨L₂, hs₂, hp₂, hb₂⟩ := hK₂
  let ov : Finset E → Finset E → Bool :=
    fun F₁ F₂ => decide (∃ e₁ ∈ F₁, ∃ e₂ ∈ F₂, ¬ Disjoint (supp e₁) (supp e₂))
  let L₁₂ : List (Finset E × 𝓐) :=
    L₁.flatMap fun p₁ =>
      (L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => (p₁.1 ∪ p₂.1, comm p₁.2 p₂.2)
  refine ⟨L₁₂, ?_, ?_, ?_⟩
  · -- Sum of kept pairs equals `comm K₁ K₂`.
    have hsum_flat : ∀ M₁ : List (Finset E × 𝓐),
        (∀ p₁ ∈ M₁, EdgeGenLocal h₁ h₂ p₁.1 p₁.2) →
        ((M₁.flatMap fun p₁ =>
            (L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => (p₁.1 ∪ p₂.1, comm p₁.2 p₂.2)).map
          Prod.snd).sum = comm (M₁.map Prod.snd).sum K₂ := by
      intro M₁ hM₁
      induction M₁ with
      | nil => simp [comm_zero_left_local]
      | cons a rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, comm_add_left_local]
          rw [ih fun p hp => hM₁ p (List.mem_cons_of_mem a hp)]
          congr 1
          have ha : EdgeGenLocal h₁ h₂ a.1 a.2 := hM₁ a List.mem_cons_self
          have hinner : ∀ M₂ : List (Finset E × 𝓐),
              (∀ p₂ ∈ M₂, EdgeGenLocal h₁ h₂ p₂.1 p₂.2) →
              (((M₂.filter fun p₂ => ov a.1 p₂.1).map fun p₂ => (a.1 ∪ p₂.1, comm a.2 p₂.2)).map
                Prod.snd).sum = comm a.2 (M₂.map Prod.snd).sum := by
            intro M₂ hM₂
            induction M₂ with
            | nil => simp [comm_zero_right_local]
            | cons b rest₂ ih₂ =>
                have ih₂' := ih₂ fun p hp => hM₂ p (List.mem_cons_of_mem b hp)
                have hb : EdgeGenLocal h₁ h₂ b.1 b.2 := hM₂ b List.mem_cons_self
                simp only [List.filter_cons, List.map_cons, List.sum_cons, comm_add_right_local]
                cases hov : ov a.1 b.1
                · simp only [Bool.false_eq_true, ↓reduceIte, ih₂']
                  have hdisj : ∀ e₁ ∈ a.1, ∀ e₂ ∈ b.1, Disjoint (supp e₁) (supp e₂) := by
                    intro e₁ he₁ e₂ he₂
                    by_contra hnd
                    have ht : ov a.1 b.1 = true :=
                      decide_eq_true ⟨e₁, he₁, e₂, he₂, hnd⟩
                    rw [ht] at hov
                    exact Bool.noConfusion hov
                  rw [edgeGenLocal_comm_disjoint hloc ha hb hdisj, zero_add]
                · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih₂']
          rw [← hs₂]
          exact hinner L₂ fun p hp => (hp₂ p hp).2.2
    rw [← hs₁]
    exact hsum_flat L₁ fun p hp => (hp₁ p hp).2.2
  · -- Support cardinality and locality of each pair.
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨p₁, hp₁_mem, hp_map⟩ := hp
    rw [List.mem_map] at hp_map
    obtain ⟨p₂, hp₂_filt, rfl⟩ := hp_map
    have hp₂_mem := (List.mem_filter.mp hp₂_filt).1
    have h1 := hp₁ p₁ hp₁_mem
    have h2 := hp₂ p₂ hp₂_mem
    refine ⟨h1.1.mono Finset.subset_union_left,
      le_trans (Finset.card_union_le p₁.1 p₂.1) (Nat.add_le_add h1.2.1 h2.2.1),
      edgeGenLocal_comm h1.2.2 h2.2.2⟩
  · -- Overlap norm at every edge `e₀ : E`.
    intro e₀
    let touch : Finset E → Bool := fun F => decide (∃ e ∈ F, edgeTouch supp e e₀)
    have hsplit_flat :
        ((L₁₂.filter fun p => touch p.1).map fun p => ‖p.2‖).sum ≤
          ((L₁.filter fun p₁ => touch p₁.1).map fun p₁ =>
            ((L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum).sum +
          ((L₁.map fun p₁ =>
            ((L₂.filter fun p₂ => ov p₁.1 p₂.1 && touch p₂.1).map fun p₂ =>
              2 * ‖p₁.2‖ * ‖p₂.2‖).sum)).sum := by
      have hgen : ∀ M₁ M₂ : List (Finset E × 𝓐),
          (((M₁.flatMap fun p₁ =>
              (M₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ =>
                (p₁.1 ∪ p₂.1, comm p₁.2 p₂.2)).filter fun p => touch p.1).map fun p => ‖p.2‖).sum ≤
            ((M₁.filter fun p₁ => touch p₁.1).map fun p₁ =>
              ((M₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum).sum +
            ((M₁.map fun p₁ =>
              ((M₂.filter fun p₂ => ov p₁.1 p₂.1 && touch p₂.1).map fun p₂ =>
                2 * ‖p₁.2‖ * ‖p₂.2‖).sum)).sum := by
        intro M₁ M₂
        induction M₁ with
        | nil => simp
        | cons a rest ih =>
            simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append,
              List.filter_cons, List.map_cons, List.sum_cons]
            have hpair : ∀ N₂ : List (Finset E × 𝓐),
                ((((N₂.filter fun p₂ => ov a.1 p₂.1).map fun p₂ => (a.1 ∪ p₂.1, comm a.2 p₂.2)).filter
                    fun p => touch p.1).map fun p => ‖p.2‖).sum ≤
                  (if touch a.1 then
                    ((N₂.filter fun p₂ => ov a.1 p₂.1).map fun p₂ => 2 * ‖a.2‖ * ‖p₂.2‖).sum
                  else 0) +
                  ((N₂.filter fun p₂ => ov a.1 p₂.1 && touch p₂.1).map fun p₂ =>
                    2 * ‖a.2‖ * ‖p₂.2‖).sum := by
              intro N₂
              induction N₂ with
              | nil => simp
              | cons b r₂ ih₂ =>
                  cases hov : ov a.1 b.1
                  · simp only [List.filter_cons, hov, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    exact ih₂
                  · simp only [List.filter_cons, hov, Bool.true_and, ↓reduceIte, List.map_cons]
                    have hnb : ‖comm a.2 b.2‖ ≤ 2 * ‖a.2‖ * ‖b.2‖ := norm_comm_le_local a.2 b.2
                    have hnn : 0 ≤ 2 * ‖a.2‖ * ‖b.2‖ := by positivity
                    cases hta : touch a.1 <;> cases htb : touch b.1
                    · have htu : touch (a.1 ∪ b.1) = false := by
                        simp only [touch, decide_eq_false_iff_not] at hta htb ⊢
                        rintro ⟨e, he, ht⟩
                        rcases Finset.mem_union.mp he with h1 | h2
                        · exact hta ⟨e, h1, ht⟩
                        · exact htb ⟨e, h2, ht⟩
                      simp only [hta, htu, Bool.false_eq_true, ↓reduceIte] at ih₂ ⊢
                      exact ih₂
                    · have htu : touch (a.1 ∪ b.1) = true := by
                        simp only [touch, decide_eq_true_eq] at htb ⊢
                        obtain ⟨e, he, ht⟩ := htb
                        exact ⟨e, Finset.mem_union_right a.1 he, ht⟩
                      simp only [hta, htu, Bool.false_eq_true, ↓reduceIte,
                        List.map_cons, List.sum_cons] at ih₂ ⊢
                      linarith
                    · have htu : touch (a.1 ∪ b.1) = true := by
                        simp only [touch, decide_eq_true_eq] at hta ⊢
                        obtain ⟨e, he, ht⟩ := hta
                        exact ⟨e, Finset.mem_union_left b.1 he, ht⟩
                      simp only [hta, htu, Bool.false_eq_true, ↓reduceIte,
                        List.map_cons, List.sum_cons] at ih₂ ⊢
                      linarith
                    · have htu : touch (a.1 ∪ b.1) = true := by
                        simp only [touch, decide_eq_true_eq] at hta ⊢
                        obtain ⟨e, he, ht⟩ := hta
                        exact ⟨e, Finset.mem_union_left b.1 he, ht⟩
                      simp only [hta, htu, ↓reduceIte, List.map_cons,
                        List.sum_cons] at ih₂ ⊢
                      linarith
            have hpair' := hpair M₂
            cases hta : touch a.1
            · simp only [hta, Bool.false_eq_true, ↓reduceIte, zero_add] at hpair' ⊢
              linarith
            · simp only [hta, ↓reduceIte, List.map_cons, List.sum_cons] at hpair' ⊢
              linarith
      exact hgen L₁ L₂
    -- Bound Term 1: `≤ 2 * m₁ * Λ₁ * Λ₂`.
    have hterm1 :
        ((L₁.filter fun p₁ => touch p₁.1).map fun p₁ =>
          ((L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum).sum ≤
          2 * (m₁ : ℝ) * Λ₁ * Λ₂ := by
      have hinner : ∀ p₁ ∈ L₁,
          ((L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum ≤
            (2 * (m₁ : ℝ) * Λ₂) * ‖p₁.2‖ := by
        intro p₁ hp₁_mem
        have hpull : ∀ M : List (Finset E × 𝓐),
            (M.map fun p₂ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum =
              (2 * ‖p₁.2‖) * (M.map fun p₂ => ‖p₂.2‖).sum := by
          intro M; induction M with
          | nil => simp
          | cons b r ih => simp [ih, mul_add]
        rw [hpull]
        have hsum_L2 :
            ((L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => ‖p₂.2‖).sum ≤ (m₁ : ℝ) * Λ₂ := by
          have himp :
              ((L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => ‖p₂.2‖).sum ≤
                ((L₂.filter fun p₂ =>
                  decide (∃ e₁ ∈ p₁.1, ∃ e₂ ∈ p₂.1, edgeTouch supp e₂ e₁)).map fun p₂ => ‖p₂.2‖).sum :=
            list_sum_filter_le_of_imp L₂ _ _ (fun p₂ => ‖p₂.2‖) (fun _ _ => norm_nonneg _)
              (fun p₂ _ hp2 => by
                simp only [ov, decide_eq_true_eq] at hp2 ⊢
                obtain ⟨e₁, he₁, e₂, he₂, hov⟩ := hp2
                exact ⟨e₁, he₁, e₂, he₂, Or.inr (fun hd => hov hd.symm)⟩)
          have hex := list_sum_filter_exists_le L₂ p₁.1
            (fun e₁ p₂ => ∃ e₂ ∈ p₂.1, edgeTouch supp e₂ e₁) (fun p₂ => ‖p₂.2‖)
            (fun _ _ => norm_nonneg _)
          have hsum_bd :
              ∑ e₁ ∈ p₁.1, ((L₂.filter fun p₂ => decide (∃ e₂ ∈ p₂.1, edgeTouch supp e₂ e₁)).map
                fun p₂ => ‖p₂.2‖).sum ≤ (m₁ : ℝ) * Λ₂ := by
            calc
              ∑ e₁ ∈ p₁.1, ((L₂.filter fun p₂ => decide (∃ e₂ ∈ p₂.1, edgeTouch supp e₂ e₁)).map
                  fun p₂ => ‖p₂.2‖).sum
                  ≤ ∑ _e₁ ∈ p₁.1, Λ₂ := Finset.sum_le_sum fun e₁ _ => hb₂ e₁
              _ = (p₁.1.card : ℝ) * Λ₂ := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (m₁ : ℝ) * Λ₂ :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast (hp₁ p₁ hp₁_mem).2.1) hΛ₂
          exact le_trans himp (le_trans hex hsum_bd)
        have h2p : 0 ≤ 2 * ‖p₁.2‖ := by positivity
        calc
          2 * ‖p₁.2‖ * ((L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => ‖p₂.2‖).sum
              ≤ 2 * ‖p₁.2‖ * ((m₁ : ℝ) * Λ₂) := mul_le_mul_of_nonneg_left hsum_L2 h2p
          _ = (2 * (m₁ : ℝ) * Λ₂) * ‖p₁.2‖ := by ring
      have hlist_le : ∀ M : List (Finset E × 𝓐),
          (∀ p₁ ∈ M,
            ((L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum ≤
              (2 * (m₁ : ℝ) * Λ₂) * ‖p₁.2‖) →
          (M.map fun p₁ =>
            ((L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum).sum ≤
          (2 * (m₁ : ℝ) * Λ₂) * (M.map fun p₁ => ‖p₁.2‖).sum := by
        intro M hM
        induction M with
        | nil => simp
        | cons a rest ih =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            exact add_le_add (hM a List.mem_cons_self)
              (ih fun p hp => hM p (List.mem_cons_of_mem a hp))
      have h1 := hlist_le (L₁.filter fun p₁ => touch p₁.1)
        (fun p₁ hp => hinner p₁ (List.mem_filter.mp hp).1)
      have h2 := mul_le_mul_of_nonneg_left (hb₁ e₀) (by positivity : 0 ≤ 2 * (m₁ : ℝ) * Λ₂)
      calc
        ((L₁.filter fun p₁ => touch p₁.1).map fun p₁ =>
            ((L₂.filter fun p₂ => ov p₁.1 p₂.1).map fun p₂ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum).sum
            ≤ (2 * (m₁ : ℝ) * Λ₂) * ((L₁.filter fun p₁ => touch p₁.1).map fun p₁ => ‖p₁.2‖).sum := h1
        _ ≤ (2 * (m₁ : ℝ) * Λ₂) * Λ₁ := h2
        _ = 2 * (m₁ : ℝ) * Λ₁ * Λ₂ := by ring
    -- Bound Term 2 by swapping the sums over `L₁` and `L₂`: `≤ 2 * m₂ * Λ₁ * Λ₂`.
    have hterm2 :
        ((L₁.map fun p₁ =>
          ((L₂.filter fun p₂ => ov p₁.1 p₂.1 && touch p₂.1).map fun p₂ =>
            2 * ‖p₁.2‖ * ‖p₂.2‖).sum)).sum ≤
          2 * (m₂ : ℝ) * Λ₁ * Λ₂ := by
      have hswap : ∀ M₁ M₂ : List (Finset E × 𝓐),
          (M₁.map fun p₁ =>
            ((M₂.filter fun p₂ => ov p₁.1 p₂.1 && touch p₂.1).map fun p₂ =>
              2 * ‖p₁.2‖ * ‖p₂.2‖).sum).sum =
          ((M₂.filter fun p₂ => touch p₂.1).map fun p₂ =>
            ((M₁.filter fun p₁ => ov p₁.1 p₂.1).map fun p₁ =>
              2 * ‖p₁.2‖ * ‖p₂.2‖).sum).sum := by
        intro M₁ M₂
        induction M₁ with
        | nil =>
            induction M₂ with
            | nil => simp
            | cons b r₂ ih₂ =>
                cases htb : touch b.1 <;> simp [htb]
        | cons a r₁ ih₁ =>
            simp only [List.map_cons, List.sum_cons, ih₁]
            clear ih₁
            induction M₂ with
            | nil => simp
            | cons b r₂ ih₂ =>
                cases htb : touch b.1 <;> cases hov : ov a.1 b.1 <;>
                  simp only [List.filter_cons, htb, hov, Bool.and_false, Bool.and_true,
                    Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at ih₂ ⊢ <;> linarith
      rw [hswap L₁ L₂]
      have hinner : ∀ p₂ ∈ L₂,
          ((L₁.filter fun p₁ => ov p₁.1 p₂.1).map fun p₁ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum ≤
            (2 * (m₂ : ℝ) * Λ₁) * ‖p₂.2‖ := by
        intro p₂ hp₂_mem
        have hpull : ∀ M : List (Finset E × 𝓐),
            (M.map fun p₁ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum =
              (2 * ‖p₂.2‖) * (M.map fun p₁ => ‖p₁.2‖).sum := by
          intro M; induction M with
          | nil => simp
          | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hpull]
        have hsum_L1 :
            ((L₁.filter fun p₁ => ov p₁.1 p₂.1).map fun p₁ => ‖p₁.2‖).sum ≤ (m₂ : ℝ) * Λ₁ := by
          have himp :
              ((L₁.filter fun p₁ => ov p₁.1 p₂.1).map fun p₁ => ‖p₁.2‖).sum ≤
                ((L₁.filter fun p₁ =>
                  decide (∃ e₂ ∈ p₂.1, ∃ e₁ ∈ p₁.1, edgeTouch supp e₁ e₂)).map fun p₁ => ‖p₁.2‖).sum :=
            list_sum_filter_le_of_imp L₁ _ _ (fun p₁ => ‖p₁.2‖) (fun _ _ => norm_nonneg _)
              (fun p₁ _ hp1 => by
                simp only [ov, decide_eq_true_eq] at hp1 ⊢
                obtain ⟨e₁, he₁, e₂, he₂, hov⟩ := hp1
                exact ⟨e₂, he₂, e₁, he₁, Or.inr hov⟩)
          have hex := list_sum_filter_exists_le L₁ p₂.1
            (fun e₂ p₁ => ∃ e₁ ∈ p₁.1, edgeTouch supp e₁ e₂) (fun p₁ => ‖p₁.2‖)
            (fun _ _ => norm_nonneg _)
          have hsum_bd :
              ∑ e₂ ∈ p₂.1, ((L₁.filter fun p₁ => decide (∃ e₁ ∈ p₁.1, edgeTouch supp e₁ e₂)).map
                fun p₁ => ‖p₁.2‖).sum ≤ (m₂ : ℝ) * Λ₁ := by
            calc
              ∑ e₂ ∈ p₂.1, ((L₁.filter fun p₁ => decide (∃ e₁ ∈ p₁.1, edgeTouch supp e₁ e₂)).map
                  fun p₁ => ‖p₁.2‖).sum
                  ≤ ∑ _e₂ ∈ p₂.1, Λ₁ := Finset.sum_le_sum fun e₂ _ => hb₁ e₂
              _ = (p₂.1.card : ℝ) * Λ₁ := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (m₂ : ℝ) * Λ₁ :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast (hp₂ p₂ hp₂_mem).2.1) hΛ₁
          exact le_trans himp (le_trans hex hsum_bd)
        have h2p : 0 ≤ 2 * ‖p₂.2‖ := by positivity
        calc
          2 * ‖p₂.2‖ * ((L₁.filter fun p₁ => ov p₁.1 p₂.1).map fun p₁ => ‖p₁.2‖).sum
              ≤ 2 * ‖p₂.2‖ * ((m₂ : ℝ) * Λ₁) := mul_le_mul_of_nonneg_left hsum_L1 h2p
          _ = (2 * (m₂ : ℝ) * Λ₁) * ‖p₂.2‖ := by ring
      have hlist_le : ∀ M : List (Finset E × 𝓐),
          (∀ p₂ ∈ M,
            ((L₁.filter fun p₁ => ov p₁.1 p₂.1).map fun p₁ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum ≤
              (2 * (m₂ : ℝ) * Λ₁) * ‖p₂.2‖) →
          (M.map fun p₂ =>
            ((L₁.filter fun p₁ => ov p₁.1 p₂.1).map fun p₁ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum).sum ≤
          (2 * (m₂ : ℝ) * Λ₁) * (M.map fun p₂ => ‖p₂.2‖).sum := by
        intro M hM
        induction M with
        | nil => simp
        | cons b rest ih =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            exact add_le_add (hM b List.mem_cons_self)
              (ih fun p hp => hM p (List.mem_cons_of_mem b hp))
      have h1 := hlist_le (L₂.filter fun p₂ => touch p₂.1)
        (fun p₂ hp => hinner p₂ (List.mem_filter.mp hp).1)
      have h2 := mul_le_mul_of_nonneg_left (hb₂ e₀) (by positivity : 0 ≤ 2 * (m₂ : ℝ) * Λ₁)
      calc
        ((L₂.filter fun p₂ => touch p₂.1).map fun p₂ =>
            ((L₁.filter fun p₁ => ov p₁.1 p₂.1).map fun p₁ => 2 * ‖p₁.2‖ * ‖p₂.2‖).sum).sum
            ≤ (2 * (m₂ : ℝ) * Λ₁) * ((L₂.filter fun p₂ => touch p₂.1).map fun p₂ => ‖p₂.2‖).sum := h1
        _ ≤ (2 * (m₂ : ℝ) * Λ₁) * Λ₂ := h2
        _ = 2 * (m₂ : ℝ) * Λ₁ * Λ₂ := by ring
    calc
      ((L₁₂.filter fun p => touch p.1).map fun p => ‖p.2‖).sum
          ≤ 2 * (m₁ : ℝ) * Λ₁ * Λ₂ + 2 * (m₂ : ℝ) * Λ₁ * Λ₂ :=
            le_trans hsplit_flat (add_le_add hterm1 hterm2)
      _ = 2 * ((m₁ + m₂ : ℕ) : ℝ) * Λ₁ * Λ₂ := by push_cast; ring

private theorem hasClusterBound_half_H {V E 𝓐 : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐) (b : Bool)
    (j_loc : ℝ) (hj : 0 ≤ j_loc)
    (hnorm₁ : ∀ e : E, ‖h₁ e‖ ≤ j_loc) (hnorm₂ : ∀ e : E, ‖h₂ e‖ ≤ j_loc)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ) :
    HasClusterBound supp h₁ h₂ 1 ((Δ : ℝ) * j_loc / 2)
      ((2 : ℝ)⁻¹ • ∑ e : E, if b then h₁ e else h₂ e) := by
  let L : List E := Finset.univ.toList
  have hnodup : L.Nodup := Finset.nodup_toList Finset.univ
  let terms : List (Finset E × 𝓐) :=
    L.map fun e => ({e}, (2 : ℝ)⁻¹ • (if b then h₁ e else h₂ e))
  refine ⟨terms, ?_, ?_, ?_⟩
  · have hsum_map : (terms.map Prod.snd).sum =
        (L.map fun e => (2 : ℝ)⁻¹ • (if b then h₁ e else h₂ e)).sum := by
      dsimp [terms]; rw [List.map_map]; rfl
    rw [hsum_map, Finset.smul_sum]
    dsimp [L]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  · intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    refine ⟨Finset.singleton_nonempty e, by simp, ?_⟩
    cases b
    · exact edgeGenLocal_smul (edgeGenLocal_gen₂ h₁ h₂ e) _
    · exact edgeGenLocal_smul (edgeGenLocal_gen₁ h₁ h₂ e) _
  · intro e₀
    have hnorm_each : ∀ e : E, ‖(2 : ℝ)⁻¹ • (if b then h₁ e else h₂ e)‖ ≤ j_loc / 2 := by
      intro e
      have h1 : ‖(2 : ℝ)⁻¹ • (if b then h₁ e else h₂ e)‖ ≤ |(2 : ℝ)⁻¹| * ‖if b then h₁ e else h₂ e‖ := by
        simpa [Real.norm_eq_abs] using norm_smul_le (2 : ℝ)⁻¹ (if b then h₁ e else h₂ e)
      have h2 : ‖if b then h₁ e else h₂ e‖ ≤ j_loc := by
        cases b
        · exact hnorm₂ e
        · exact hnorm₁ e
      have h3 : |(2 : ℝ)⁻¹| = (2 : ℝ)⁻¹ := by norm_num
      rw [h3] at h1
      linarith
    have hfilt_eq :
        ((terms.filter fun p => decide (∃ e ∈ p.1, edgeTouch supp e e₀)).map fun p => ‖p.2‖).sum =
          ((L.filter fun e => decide (edgeTouch supp e e₀)).map
            fun e => ‖(2 : ℝ)⁻¹ • (if b then h₁ e else h₂ e)‖).sum := by
      have hgen : ∀ M : List E,
          (((M.map fun e => (({e} : Finset E), (2 : ℝ)⁻¹ • (if b then h₁ e else h₂ e))).filter
              fun p => decide (∃ e ∈ p.1, edgeTouch supp e e₀)).map fun p => ‖p.2‖).sum =
            ((M.filter fun e => decide (edgeTouch supp e e₀)).map
              fun e => ‖(2 : ℝ)⁻¹ • (if b then h₁ e else h₂ e)‖).sum := by
        intro M
        induction M with
        | nil => simp
        | cons a r ih =>
            have hcond : decide (∃ e ∈ ({a} : Finset E), edgeTouch supp e e₀) =
                decide (edgeTouch supp a e₀) := by simp
            cases hc : decide (edgeTouch supp a e₀) <;>
              simp only [List.map_cons, List.filter_cons, hcond, hc, Bool.false_eq_true,
                ↓reduceIte, List.sum_cons, ih]
      exact hgen L
    rw [hfilt_eq]
    have hle_const : ∀ M : List E,
        (M.map fun e => ‖(2 : ℝ)⁻¹ • (if b then h₁ e else h₂ e)‖).sum ≤ (M.length : ℝ) * (j_loc / 2) := by
      intro M
      induction M with
      | nil => simp
      | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hnorm_each a]
    have hlen : (L.filter fun e => decide (edgeTouch supp e e₀)).length =
        (Finset.univ.filter fun e : E => edgeTouch supp e e₀).card := by
      have hnd : (L.filter fun e => decide (edgeTouch supp e e₀)).Nodup := hnodup.filter _
      have htoFin : (L.filter fun e => decide (edgeTouch supp e e₀)).toFinset =
          Finset.univ.filter fun e : E => edgeTouch supp e e₀ := by
        ext e
        simp [L]
      rw [← htoFin, List.toFinset_card_of_nodup hnd]
    calc
      ((L.filter fun e => decide (edgeTouch supp e e₀)).map
          fun e => ‖(2 : ℝ)⁻¹ • (if b then h₁ e else h₂ e)‖).sum
          ≤ ((L.filter fun e => decide (edgeTouch supp e e₀)).length : ℝ) * (j_loc / 2) := hle_const _
      _ = ((Finset.univ.filter fun e : E => edgeTouch supp e e₀).card : ℝ) * (j_loc / 2) := by rw [hlen]
      _ ≤ (Δ : ℝ) * (j_loc / 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_edgeTouch_le supp Δ hΔ hdeg e₀)
              (by positivity)
      _ = (Δ : ℝ) * j_loc / 2 := by ring

private theorem two_mul_add_factorial_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 * (a + b) * (a - 1)! * (b - 1)! ≤ 4 * (a + b - 1)! := by
  have h1 : (a - 1)! * (b - 1)! ≤ (a + b - 2)! := by
    have hch := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ a + b - 2 by omega)
    have hpos : 1 ≤ Nat.choose (a + b - 2) (a - 1) :=
      Nat.choose_pos (by omega)
    have hsub : a + b - 2 - (a - 1) = b - 1 := by omega
    rw [hsub] at hch
    calc
      (a - 1)! * (b - 1)! = 1 * ((a - 1)! * (b - 1)!) := (one_mul _).symm
      _ ≤ Nat.choose (a + b - 2) (a - 1) * ((a - 1)! * (b - 1)!) :=
            Nat.mul_le_mul_right _ hpos
      _ = Nat.choose (a + b - 2) (a - 1) * (a - 1)! * (b - 1)! := by ring
      _ = (a + b - 2)! := hch
  have h2 : a + b ≤ 2 * (a + b - 1) := by omega
  have hfac : (a + b - 1)! = (a + b - 1) * (a + b - 2)! := by
    have h3 : a + b - 1 = (a + b - 2) + 1 := by omega
    conv_lhs => rw [h3, Nat.factorial_succ]
    rw [← h3]
  calc
    2 * (a + b) * (a - 1)! * (b - 1)!
        = 2 * (a + b) * ((a - 1)! * (b - 1)!) := by ring
    _ ≤ 2 * (2 * (a + b - 1)) * (a + b - 2)! :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h1
    _ = 4 * ((a + b - 1) * (a + b - 2)!) := by ring
    _ = 4 * (a + b - 1)! := by rw [← hfac]

private theorem hasClusterBound_bchDriveTerm {V E 𝓐 : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐)
    (j_loc : ℝ) (hj : 0 ≤ j_loc)
    (hnorm₁ : ∀ e : E, ‖h₁ e‖ ≤ j_loc) (hnorm₂ : ∀ e : E, ‖h₂ e‖ ≤ j_loc)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ) :
    ∀ r : ℕ, 1 ≤ r →
      HasClusterBound supp h₁ h₂ r ((((r - 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ r)
        (bchDriveTerm ((2 : ℝ)⁻¹ • ∑ e : E, h₁ e) ((2 : ℝ)⁻¹ • ∑ e : E, h₂ e) r) := by
  let X : 𝓐 := (2 : ℝ)⁻¹ • ∑ e : E, h₁ e
  let Y : 𝓐 := (2 : ℝ)⁻¹ • ∑ e : E, h₂ e
  have hX : HasClusterBound supp h₁ h₂ 1 ((Δ : ℝ) * j_loc / 2) X :=
    hasClusterBound_half_H supp h₁ h₂ true j_loc hj hnorm₁ hnorm₂ Δ hΔ hdeg
  have hY : HasClusterBound supp h₁ h₂ 1 ((Δ : ℝ) * j_loc / 2) Y :=
    hasClusterBound_half_H supp h₁ h₂ false j_loc hj hnorm₁ hnorm₂ Δ hΔ hdeg
  have hiter : ∀ k : ℕ,
      HasClusterBound supp h₁ h₂ (k + 1) ((((k + 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ (k + 1) / 2)
        (iterCommPow X k Y) := by
    intro k
    induction k with
    | zero => simpa [iterCommPow] using hY
    | succ k ih =>
        have hstep := hasClusterBound_comm hloc (by positivity) (by positivity) hX ih
        have hm : 1 + (k + 1) = k + 2 := by omega
        rw [hm] at hstep
        refine hasClusterBound_mono_Λ ?_ hstep
        refine le_of_eq ?_
        have hfac : (((k + 2)! : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * (((k + 1)! : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac, pow_succ]
        ring
  intro r hr
  match r with
  | 0 => omega
  | 1 =>
      have hadd := hasClusterBound_add hX hY
      refine hasClusterBound_mono_Λ ?_ hadd
      refine le_of_eq (by simp)
  | k + 2 =>
      rw [bchDriveTerm]
      have hsm := hasClusterBound_smul ((((k + 1)! : ℕ) : ℝ)⁻¹) (hiter (k + 1))
      refine hasClusterBound_mono_Λ ?_ hsm
      have hpos : (0 : ℝ) < (((k + 1)! : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      rw [abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
      have hfac : (((k + 2)! : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * (((k + 1)! : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac]
      have hsimp :
          (((k + 1)! : ℕ) : ℝ)⁻¹ * (((k + 2 : ℕ) : ℝ) * (((k + 1)! : ℕ) : ℝ) *
            ((Δ : ℝ) * j_loc) ^ (k + 2) / 2) =
          (((k + 2 : ℕ) : ℝ) / 2) * ((Δ : ℝ) * j_loc) ^ (k + 2) := by
        field_simp [ne_of_gt hpos]
      rw [hsimp]
      have hle : ((k + 2 : ℕ) : ℝ) / 2 ≤ (((k + 1)! : ℕ) : ℝ) := by
        have hnat : k + 2 ≤ 2 * (k + 1)! := by
          cases k with
          | zero => norm_num
          | succ m =>
              rw [Nat.factorial_succ, show m + 1 + 1 = m + 2 by omega]
              have hm : 1 ≤ (m + 1)! := Nat.factorial_pos (m + 1)
              have h2 : (m + 2) * 1 ≤ (m + 2) * (m + 1)! := Nat.mul_le_mul_left _ hm
              omega
        have hcast : ((k + 2 : ℕ) : ℝ) ≤ 2 * (((k + 1)! : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- Scalar Catalan majorant sequence `μ_1 = 1`, `μ_m = 1 + 4 ∑_{a=1}^{m-1} μ_a μ_{m-a}`. -/
private def magnusMajorant : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      1 + 4 * ∑ a ∈ (Finset.Icc 1 (m + 1)).attach,
        magnusMajorant a.1 * magnusMajorant (m + 2 - a.1)
termination_by m => m
decreasing_by
  all_goals
    have ha := Finset.mem_Icc.mp a.2
    omega

private theorem magnusMajorant_succ_succ (m : ℕ) :
    magnusMajorant (m + 2) =
      1 + 4 * ∑ a ∈ Finset.Icc 1 (m + 1),
        magnusMajorant a * magnusMajorant (m + 2 - a) := by
  rw [magnusMajorant]
  congr 2
  exact Finset.sum_attach (Finset.Icc 1 (m + 1))
    (fun a => magnusMajorant a * magnusMajorant (m + 2 - a))

private def bracketMajorant : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 0 else 1
  | k + 1, m =>
      4 * ∑ j ∈ Finset.Icc 1 (m - 1), magnusMajorant j * bracketMajorant k (m - j)

private theorem bracketMajorant_zero_of_le : ∀ k m : ℕ, m ≤ k → bracketMajorant k m = 0
  | 0, 0, _ => rfl
  | 0, m + 1, h => by omega
  | k + 1, m, h => by
      simp only [bracketMajorant]
      have hsum : ∑ j ∈ Finset.Icc 1 (m - 1), magnusMajorant j * bracketMajorant k (m - j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [bracketMajorant_zero_of_le k (m - j) (by omega), mul_zero]
      rw [hsum, mul_zero]

private theorem sum_bracketMajorant_eq_magnusMajorant :
    ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.range m, bracketMajorant k m = magnusMajorant m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm
      match m with
      | 0 => omega
      | 1 => simp [bracketMajorant, magnusMajorant]
      | m + 2 =>
          rw [Finset.sum_range_succ']
          simp only [bracketMajorant, Nat.succ_ne_zero, ite_false]
          rw [add_comm, magnusMajorant_succ_succ]
          congr 1
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          rw [← Finset.mul_sum]
          congr 1
          have hsub : m + 2 - j ≤ m + 1 := by omega
          have htrunc :
              ∑ k ∈ Finset.range (m + 1), bracketMajorant k (m + 2 - j) =
                ∑ k ∈ Finset.range (m + 2 - j), bracketMajorant k (m + 2 - j) := by
            symm
            refine Finset.sum_subset (Finset.range_mono hsub) ?_
            intro k _ hk
            rw [Finset.mem_range] at hk
            exact bracketMajorant_zero_of_le k (m + 2 - j) (by omega)
          rw [htrunc]
          exact ih (m + 2 - j) (by omega) (by omega)

private theorem catalan_pos : ∀ k : ℕ, 1 ≤ catalan k
  | 0 => by simp
  | k + 1 => by
      rw [catalan_succ]
      have hmem : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum (f := fun i : Fin (k + 1) => catalan i.1 * catalan (k - i.1))
        (fun _ _ => Nat.zero_le _) hmem
      have h0 : 1 ≤ catalan 0 * catalan k := by
        simpa using catalan_pos k
      exact le_trans h0 hle

private theorem catalan_le_four_pow (k : ℕ) : catalan k ≤ 4 ^ k := by
  rw [catalan_eq_centralBinom_div]
  calc
    Nat.centralBinom k / (k + 1) ≤ Nat.centralBinom k := Nat.div_le_self _ _
    _ = Nat.choose (2 * k) k := rfl
    _ ≤ 2 ^ (2 * k) := nat_choose_le_two_pow (2 * k) k
    _ = 4 ^ k := by rw [pow_mul]; norm_num

private theorem magnusMajorant_le_catalan :
    ∀ m : ℕ, 1 ≤ m → magnusMajorant m ≤ catalan (m - 1) * 5 ^ (m - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm
      match m with
      | 0 => omega
      | 1 => simp [magnusMajorant]
      | m + 2 =>
          rw [magnusMajorant_succ_succ]
          have hsum :
              ∑ a ∈ Finset.Icc 1 (m + 1), magnusMajorant a * magnusMajorant (m + 2 - a) ≤
                5 ^ m * catalan (m + 1) := by
            have hterm : ∀ a ∈ Finset.Icc 1 (m + 1),
                magnusMajorant a * magnusMajorant (m + 2 - a) ≤
                  5 ^ m * (catalan (a - 1) * catalan (m + 1 - a)) := by
              intro a ha
              rw [Finset.mem_Icc] at ha
              have h1 := ih a (by omega) ha.1
              have h2 := ih (m + 2 - a) (by omega) (by omega)
              have hsub : m + 2 - a - 1 = m + 1 - a := by omega
              rw [hsub] at h2
              calc
                magnusMajorant a * magnusMajorant (m + 2 - a)
                    ≤ (catalan (a - 1) * 5 ^ (a - 1)) * (catalan (m + 1 - a) * 5 ^ (m + 1 - a)) :=
                      Nat.mul_le_mul h1 h2
                _ = (5 ^ (a - 1) * 5 ^ (m + 1 - a)) * (catalan (a - 1) * catalan (m + 1 - a)) := by
                      ring
                _ = 5 ^ m * (catalan (a - 1) * catalan (m + 1 - a)) := by
                      rw [← pow_add, show a - 1 + (m + 1 - a) = m by omega]
            have hcat_sum :
                ∑ a ∈ Finset.Icc 1 (m + 1), catalan (a - 1) * catalan (m + 1 - a) =
                  catalan (m + 1) := by
              rw [catalan_succ]
              refine Finset.sum_bij (fun a ha => ⟨a - 1, by rw [Finset.mem_Icc] at ha; omega⟩)
                (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro a₁ ha₁ a₂ ha₂ heq
                rw [Finset.mem_Icc] at ha₁ ha₂
                have hval := congrArg Fin.val heq
                dsimp at hval; omega
              · intro i _
                exact ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩
              · intro a ha
                rw [Finset.mem_Icc] at ha
                have hsub : m - (a - 1) = m + 1 - a := by omega
                simp [hsub]
            calc
              ∑ a ∈ Finset.Icc 1 (m + 1), magnusMajorant a * magnusMajorant (m + 2 - a)
                  ≤ ∑ a ∈ Finset.Icc 1 (m + 1), 5 ^ m * (catalan (a - 1) * catalan (m + 1 - a)) :=
                    Finset.sum_le_sum hterm
              _ = 5 ^ m * ∑ a ∈ Finset.Icc 1 (m + 1), catalan (a - 1) * catalan (m + 1 - a) := by
                    rw [← Finset.mul_sum]
              _ = 5 ^ m * catalan (m + 1) := by rw [hcat_sum]
          have hpos : 1 ≤ 5 ^ m * catalan (m + 1) :=
            Nat.mul_pos (Nat.pow_pos (by norm_num)) (catalan_pos (m + 1))
          calc
            1 + 4 * ∑ a ∈ Finset.Icc 1 (m + 1), magnusMajorant a * magnusMajorant (m + 2 - a)
                ≤ 1 + 4 * (5 ^ m * catalan (m + 1)) := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hsum) 1
            _ ≤ 5 ^ m * catalan (m + 1) + 4 * (5 ^ m * catalan (m + 1)) := Nat.add_le_add_right hpos _
            _ = catalan (m + 1) * 5 ^ (m + 1) := by rw [pow_succ]; ring

/-- **All-order system-size-independent cluster overlap-norm bound** on the Magnus-BCH Lie
polynomials `Ω_m`: `overlapNorm(Ω_m) ≤ (m - 1)! * (20 Δ j_loc)^m` for every `m ≥ 1`. -/
private theorem hasClusterBound_magnusLieCoeff {V E 𝓐 : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐)
    (j_loc : ℝ) (hj : 0 ≤ j_loc)
    (hnorm₁ : ∀ e : E, ‖h₁ e‖ ≤ j_loc) (hnorm₂ : ∀ e : E, ‖h₂ e‖ ≤ j_loc)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ) :
    ∀ m : ℕ, 1 ≤ m →
      HasClusterBound supp h₁ h₂ m
        (((magnusMajorant m : ℕ) : ℝ) * (((m - 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ m)
        (magnusLieCoeff ((2 : ℝ)⁻¹ • ∑ e : E, h₁ e) ((2 : ℝ)⁻¹ • ∑ e : E, h₂ e) m) := by
  let X : 𝓐 := (2 : ℝ)⁻¹ • ∑ e : E, h₁ e
  let Y : 𝓐 := (2 : ℝ)⁻¹ • ∑ e : E, h₂ e
  have hC := hasClusterBound_bchDriveTerm supp h₁ h₂ j_loc hj hnorm₁ hnorm₂ hloc Δ hΔ hdeg
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm
      match m with
      | 0 => omega
      | 1 =>
          have h1 := hC 1 le_rfl
          simpa [magnusLieCoeff, magnusMajorant, bchDriveTerm] using h1
      | n + 2 =>
          let Ω_prev : ℕ → 𝓐 := fun j => if j < n + 2 then magnusLieCoeff X Y j else 0
          have hbr : ∀ (k r : ℕ), 1 ≤ r → r ≤ n + 2 →
              HasClusterBound supp h₁ h₂ r
                (((bracketMajorant k r : ℕ) : ℝ) * (((r - 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ r)
                (magnusIterBracket Ω_prev (bchDriveTerm X Y) k r) := by
            intro k
            induction k with
            | zero =>
                intro r hr _
                have hne : r ≠ 0 := by omega
                simpa [magnusIterBracket, bracketMajorant, hne] using hC r hr
            | succ k ihk =>
                intro r hr hrn
                rw [magnusIterBracket]
                have hterm : ∀ j ∈ Finset.Icc 1 (r - 1),
                    HasClusterBound supp h₁ h₂ r
                      ((4 * (magnusMajorant j * bracketMajorant k (r - j)) : ℕ) *
                        (((r - 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ r)
                      (comm (Ω_prev j) (magnusIterBracket Ω_prev (bchDriveTerm X Y) k (r - j))) := by
                  intro j hj_mem
                  rw [Finset.mem_Icc] at hj_mem
                  have hj_lt : j < n + 2 := by omega
                  have hΩj : HasClusterBound supp h₁ h₂ j
                      (((magnusMajorant j : ℕ) : ℝ) * (((j - 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ j)
                      (Ω_prev j) := by
                    dsimp [Ω_prev]
                    simp only [hj_lt, ↓reduceIte]
                    exact ih j hj_lt hj_mem.1
                  have hbrk := ihk (r - j) (by omega) (by omega)
                  have hcm := hasClusterBound_comm hloc (by positivity) (by positivity) hΩj hbrk
                  have hadd : j + (r - j) = r := by omega
                  rw [hadd] at hcm
                  refine hasClusterBound_mono_Λ ?_ hcm
                  have hfac := two_mul_add_factorial_le j (r - j) hj_mem.1 (by omega)
                  rw [hadd] at hfac
                  have hfac_r :
                      2 * (r : ℝ) * (((j - 1)! : ℕ) : ℝ) * (((r - j - 1)! : ℕ) : ℝ) ≤
                        4 * (((r - 1)! : ℕ) : ℝ) := by
                    exact_mod_cast hfac
                  have hpow : ((Δ : ℝ) * j_loc) ^ j * ((Δ : ℝ) * j_loc) ^ (r - j) =
                      ((Δ : ℝ) * j_loc) ^ r := by
                    rw [← pow_add, hadd]
                  calc
                    2 * (r : ℝ) *
                        (((magnusMajorant j : ℕ) : ℝ) * (((j - 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ j) *
                        (((bracketMajorant k (r - j) : ℕ) : ℝ) * (((r - j - 1)! : ℕ) : ℝ) *
                          ((Δ : ℝ) * j_loc) ^ (r - j))
                        = (2 * (r : ℝ) * (((j - 1)! : ℕ) : ℝ) * (((r - j - 1)! : ℕ) : ℝ)) *
                            (((magnusMajorant j : ℕ) : ℝ) * ((bracketMajorant k (r - j) : ℕ) : ℝ) *
                              (((Δ : ℝ) * j_loc) ^ j * ((Δ : ℝ) * j_loc) ^ (r - j))) := by ring
                    _ ≤ (4 * (((r - 1)! : ℕ) : ℝ)) *
                            (((magnusMajorant j : ℕ) : ℝ) * ((bracketMajorant k (r - j) : ℕ) : ℝ) *
                              ((Δ : ℝ) * j_loc) ^ r) := by
                          rw [hpow]
                          exact mul_le_mul_of_nonneg_right hfac_r (by positivity)
                    _ = ((4 * (magnusMajorant j * bracketMajorant k (r - j)) : ℕ) : ℝ) *
                          (((r - 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ r := by
                          push_cast; ring
                have hsum := hasClusterBound_finset_sum (Finset.Icc 1 (r - 1)) _ _ hterm
                refine hasClusterBound_mono_Λ ?_ hsum
                simp only [bracketMajorant, Nat.cast_mul, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
                refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
                push_cast; ring
          -- Assemble `magnusLieCoeff X Y (n + 2)`.
          rw [magnusLieCoeff]
          have hsum_k :
              HasClusterBound supp h₁ h₂ (n + 2)
                (∑ k ∈ Finset.Icc 1 (n + 1),
                  ((bracketMajorant k (n + 2) : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ) *
                    ((Δ : ℝ) * j_loc) ^ (n + 2))
                (∑ k ∈ Finset.Icc 1 (n + 1),
                  bernoulliSeriesCoeff k • magnusIterBracket Ω_prev (bchDriveTerm X Y) k (n + 2)) := by
            refine hasClusterBound_finset_sum (Finset.Icc 1 (n + 1)) _ _ fun k _ => ?_
            have hsm := hasClusterBound_smul (bernoulliSeriesCoeff k)
              (hbr k (n + 2) (by omega) le_rfl)
            refine hasClusterBound_mono_Λ ?_ hsm
            have hb1 := bernoulliSeriesCoeff_abs_le_one k
            have hnn : 0 ≤ ((bracketMajorant k (n + 2) : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ) *
                ((Δ : ℝ) * j_loc) ^ (n + 2) := by positivity
            calc
              |bernoulliSeriesCoeff k| *
                  (((bracketMajorant k (n + 2) : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ) *
                    ((Δ : ℝ) * j_loc) ^ (n + 2))
                  ≤ 1 * (((bracketMajorant k (n + 2) : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ) *
                    ((Δ : ℝ) * j_loc) ^ (n + 2)) := mul_le_mul_of_nonneg_right hb1 hnn
              _ = _ := one_mul _
          have htot := hasClusterBound_smul (((n + 2 : ℕ) : ℝ)⁻¹)
            (hasClusterBound_add (hC (n + 2) (by omega)) hsum_k)
          refine hasClusterBound_mono_Λ ?_ htot
          have hinv_le : |(((n + 2 : ℕ) : ℝ)⁻¹)| ≤ 1 := by
            have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + 1)
            rw [abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 2))
          have hsum_maj :
              (1 : ℝ) + ∑ k ∈ Finset.Icc 1 (n + 1), ((bracketMajorant k (n + 2) : ℕ) : ℝ) =
                ((magnusMajorant (n + 2) : ℕ) : ℝ) := by
            have hnat := sum_bracketMajorant_eq_magnusMajorant (n + 2) (by omega)
            have hrange : Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hrange, Finset.sum_insert (by simp)] at hnat
            simp only [bracketMajorant, Nat.succ_ne_zero, ite_false] at hnat
            exact_mod_cast hnat
          have hfact_sum :
              ((((n + 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ (n + 2) +
                ∑ k ∈ Finset.Icc 1 (n + 1),
                  ((bracketMajorant k (n + 2) : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ) *
                    ((Δ : ℝ) * j_loc) ^ (n + 2)) =
              ((magnusMajorant (n + 2) : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ) *
                ((Δ : ℝ) * j_loc) ^ (n + 2) := by
            rw [← hsum_maj, add_mul, add_mul, one_mul, Finset.sum_mul, Finset.sum_mul]
          rw [show n + 2 - 1 = n + 1 by omega]
          rw [hfact_sum]
          calc
            |(((n + 2 : ℕ) : ℝ)⁻¹)| *
                (((magnusMajorant (n + 2) : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ) *
                  ((Δ : ℝ) * j_loc) ^ (n + 2))
                ≤ 1 * (((magnusMajorant (n + 2) : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ) *
                  ((Δ : ℝ) * j_loc) ^ (n + 2)) :=
                  mul_le_mul_of_nonneg_right hinv_le (by positivity)
            _ = _ := one_mul _

private theorem hasClusterBound_magnusLieCoeff_exp {V E 𝓐 : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐)
    (j_loc : ℝ) (hj : 0 ≤ j_loc)
    (hnorm₁ : ∀ e : E, ‖h₁ e‖ ≤ j_loc) (hnorm₂ : ∀ e : E, ‖h₂ e‖ ≤ j_loc)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ)
    (m : ℕ) (hm : 1 ≤ m) :
    HasClusterBound supp h₁ h₂ m
      ((((m - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ m)
      (magnusLieCoeff ((2 : ℝ)⁻¹ • ∑ e : E, h₁ e) ((2 : ℝ)⁻¹ • ∑ e : E, h₂ e) m) := by
  have h1 := hasClusterBound_magnusLieCoeff supp h₁ h₂ j_loc hj hnorm₁ hnorm₂ hloc Δ hΔ hdeg m hm
  refine hasClusterBound_mono_Λ ?_ h1
  have hmaj : magnusMajorant m ≤ 20 ^ m := by
    calc
      magnusMajorant m ≤ catalan (m - 1) * 5 ^ (m - 1) := magnusMajorant_le_catalan m hm
      _ ≤ 4 ^ (m - 1) * 5 ^ (m - 1) := Nat.mul_le_mul_right _ (catalan_le_four_pow (m - 1))
      _ = 20 ^ (m - 1) := by rw [← mul_pow]; norm_num
      _ ≤ 20 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1)
  have hmaj_r : ((magnusMajorant m : ℕ) : ℝ) ≤ (20 : ℝ) ^ m := by exact_mod_cast hmaj
  have hrew : (20 * (Δ : ℝ) * j_loc) ^ m = (20 : ℝ) ^ m * ((Δ : ℝ) * j_loc) ^ m := by
    rw [mul_assoc, mul_pow]
  rw [hrew]
  calc
    ((magnusMajorant m : ℕ) : ℝ) * (((m - 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ m
        ≤ (20 : ℝ) ^ m * (((m - 1)! : ℕ) : ℝ) * ((Δ : ℝ) * j_loc) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmaj_r (Nat.cast_nonneg _)) (by positivity)
    _ = (((m - 1)! : ℕ) : ℝ) * ((20 : ℝ) ^ m * ((Δ : ℝ) * j_loc) ^ m) := by ring

/-- Master iterated cluster-action bound on any local observable `O` supported on `(S, F)`:
applying `r` cluster operators `K_0, ..., K_{r-1}` of sizes `m_j` and overlap norms `Λ_j`
grows at most like `∏_{j=0}^{r-1} (2 * (|S| + |F| + ∑_{i < j} m_i) * Λ_j) * ‖O‖`. -/
private theorem iterClusterComm_norm_le {V E 𝓐 : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    [NormedRing 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0) :
    ∀ (Ks : List (ℕ × ℝ × 𝓐)),
      (∀ t ∈ Ks, 0 ≤ t.2.1 ∧ HasClusterBound supp h₁ h₂ t.1 t.2.1 t.2.2) →
      ∀ (S : Finset V) (F : Finset E) (O : 𝓐),
        (∀ e : E, Disjoint (supp e) S → (∀ e' ∈ F, Disjoint (supp e) (supp e')) →
          comm (h₁ e) O = 0 ∧ comm (h₂ e) O = 0) →
        ‖Ks.foldr (fun t acc => comm t.2.2 acc) O‖ ≤
          (∏ j : Fin Ks.length,
            (2 * ((S.card + F.card +
              ∑ i ∈ Finset.univ.filter (fun i : Fin Ks.length => j.1 < i.1),
                (Ks.get i).1 : ℕ) : ℝ) * (Ks.get j).2.1)) * ‖O‖ := by
  intro Ks
  induction Ks using List.reverseRecOn with
  | nil =>
      intro _ S F O _
      simp
  | append_singleton rest t ih =>
      intro hKs S F O hO
      have ht := hKs t (by simp)
      have hrest : ∀ u ∈ rest, 0 ≤ u.2.1 ∧ HasClusterBound supp h₁ h₂ u.1 u.2.1 u.2.2 :=
        fun u hu => hKs u (List.mem_append_left [t] hu)
      obtain ⟨L, hL_sum, hL_prop, hL_bd⟩ := ht.2
      have hfold_snoc :
          (rest ++ [t]).foldr (fun x acc => comm x.2.2 acc) O =
            rest.foldr (fun x acc => comm x.2.2 acc) (comm t.2.2 O) := by
        rw [List.foldr_append]; rfl
      rw [hfold_snoc]
      -- Keep only terms of `L` touching `S` or `F`.
      let touchSF : Finset E → Bool :=
        fun G => decide ((∃ v ∈ S, ∃ e ∈ G, v ∈ supp e) ∨ (∃ e' ∈ F, ∃ e ∈ G, ¬ Disjoint (supp e) (supp e')))
      have hcomm_filt :
          comm t.2.2 O = ((L.filter fun p => touchSF p.1).map fun p => comm p.2 O).sum := by
        rw [← hL_sum]
        have hsum_L : ∀ M : List (Finset E × 𝓐),
            (∀ p ∈ M, EdgeGenLocal h₁ h₂ p.1 p.2) →
            comm (M.map Prod.snd).sum O =
              ((M.filter fun p => touchSF p.1).map fun p => comm p.2 O).sum := by
          intro M hM
          induction M with
          | nil => simp [comm_zero_left_local]
          | cons a r ihM =>
              simp only [List.map_cons, List.sum_cons, comm_add_left_local, List.filter_cons]
              have ih' := ihM fun p hp => hM p (List.mem_cons_of_mem a hp)
              cases htc : touchSF a.1
              · simp only [Bool.false_eq_true, ↓reduceIte, ih']
                have ha_zero : comm a.2 O = 0 := by
                  refine hM a List.mem_cons_self O fun e he => ?_
                  apply hO e
                  · rw [Finset.disjoint_left]
                    intro v hve hvS
                    have ht' : touchSF a.1 = true :=
                      decide_eq_true (Or.inl ⟨v, hvS, e, he, hve⟩)
                    rw [ht'] at htc; exact Bool.noConfusion htc
                  · intro e' he'F
                    by_contra hov
                    have ht' : touchSF a.1 = true :=
                      decide_eq_true (Or.inr ⟨e', he'F, e, he, hov⟩)
                    rw [ht'] at htc; exact Bool.noConfusion htc
                rw [ha_zero, zero_add]
              · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih']
        exact hsum_L L fun p hp => (hL_prop p hp).2.2
      have hfold_sum : ∀ (xs : List (ℕ × ℝ × 𝓐)) (M : List 𝓐),
          xs.foldr (fun x acc => comm x.2.2 acc) M.sum =
            (M.map fun Z => xs.foldr (fun x acc => comm x.2.2 acc) Z).sum := by
        intro xs
        induction xs with
        | nil => intro M; simp
        | cons x r ihx =>
            intro M
            simp only [List.foldr_cons, ihx]
            induction M with
            | nil => simp [comm_zero_right_local]
            | cons z rz ihr => simp [comm_add_right_local, ihr]
      rw [hcomm_filt, hfold_sum]
      -- Bound each term `p ∈ L` using IH on `(S, F ∪ p.1)` and `comm p.2 O`.
      let P_rest : ℝ :=
        ∏ j : Fin rest.length,
          (2 * ((S.card + F.card + t.1 +
            ∑ i ∈ Finset.univ.filter (fun i : Fin rest.length => j.1 < i.1),
              (rest.get i).1 : ℕ) : ℝ) * (rest.get j).2.1)
      have hP_rest_nn : 0 ≤ P_rest :=
        Finset.prod_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (hrest _ (List.get_mem _ _)).1
      have hterm_le : ∀ p ∈ L,
          ‖rest.foldr (fun x acc => comm x.2.2 acc) (comm p.2 O)‖ ≤
            P_rest * (2 * ‖p.2‖ * ‖O‖) := by
        intro p hp
        have hloc_p := hL_prop p hp
        have hO_p : ∀ e : E, Disjoint (supp e) S →
            (∀ e' ∈ F ∪ p.1, Disjoint (supp e) (supp e')) →
            comm (h₁ e) (comm p.2 O) = 0 ∧ comm (h₂ e) (comm p.2 O) = 0 := by
          intro e hS_e hFp_e
          have h1 := hO e hS_e (fun e' he' => hFp_e e' (Finset.mem_union_left p.1 he'))
          have hdisj_p : ∀ e₁ ∈ ({e} : Finset E), ∀ e₂ ∈ p.1, Disjoint (supp e₁) (supp e₂) := by
            intro e₁ he₁ e₂ he₂
            rw [Finset.mem_singleton] at he₁; subst he₁
            exact hFp_e e₂ (Finset.mem_union_right F he₂)
          have hcp1 : comm (h₁ e) p.2 = 0 :=
            edgeGenLocal_comm_disjoint hloc (edgeGenLocal_gen₁ h₁ h₂ e) hloc_p.2.2 hdisj_p
          have hcp2 : comm (h₂ e) p.2 = 0 :=
            edgeGenLocal_comm_disjoint hloc (edgeGenLocal_gen₂ h₁ h₂ e) hloc_p.2.2 hdisj_p
          exact ⟨by rw [comm_jacobi_local, hcp1, h1.1, comm_zero_left_local, comm_zero_right_local, add_zero],
                 by rw [comm_jacobi_local, hcp2, h1.2, comm_zero_left_local, comm_zero_right_local, add_zero]⟩
        have hih := ih hrest S (F ∪ p.1) (comm p.2 O) hO_p
        have hcard_u : S.card + (F ∪ p.1).card ≤ S.card + F.card + t.1 := by
          have := Finset.card_union_le F p.1
          have := hloc_p.2.1
          omega
        have hprod_le :
            (∏ j : Fin rest.length,
              (2 * ((S.card + (F ∪ p.1).card +
                ∑ i ∈ Finset.univ.filter (fun i : Fin rest.length => j.1 < i.1),
                  (rest.get i).1 : ℕ) : ℝ) * (rest.get j).2.1)) ≤ P_rest := by
          refine Finset.prod_le_prod₀
            (fun j _ => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
              (hrest (rest.get j) (List.get_mem rest j)).1) fun j _ => ?_
          have hnn : 0 ≤ (rest.get j).2.1 := (hrest (rest.get j) (List.get_mem rest j)).1
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hnn
          exact_mod_cast (by omega :
            S.card + (F ∪ p.1).card +
              ∑ i ∈ Finset.univ.filter (fun i : Fin rest.length => j.1 < i.1), (rest.get i).1 ≤
            S.card + F.card + t.1 +
              ∑ i ∈ Finset.univ.filter (fun i : Fin rest.length => j.1 < i.1), (rest.get i).1)
        calc
          ‖rest.foldr (fun x acc => comm x.2.2 acc) (comm p.2 O)‖
              ≤ (∏ j : Fin rest.length,
                  (2 * ((S.card + (F ∪ p.1).card +
                    ∑ i ∈ Finset.univ.filter (fun i : Fin rest.length => j.1 < i.1),
                      (rest.get i).1 : ℕ) : ℝ) * (rest.get j).2.1)) * ‖comm p.2 O‖ := hih
          _ ≤ P_rest * ‖comm p.2 O‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
          _ ≤ P_rest * (2 * ‖p.2‖ * ‖O‖) :=
                mul_le_mul_of_nonneg_left (norm_comm_le_local p.2 O) hP_rest_nn
      -- Sum `‖p.2‖` over `L.filter touchSF`: bounded by `(S.card + F.card) * t.2.1`.
      have htouch_sum :
          ((L.filter fun p => touchSF p.1).map fun p => ‖p.2‖).sum ≤
            ((S.card + F.card : ℕ) : ℝ) * t.2.1 := by
        have hsplit_or :
            ((L.filter fun p => touchSF p.1).map fun p => ‖p.2‖).sum ≤
              ((L.filter fun p => decide (∃ v ∈ S, ∃ e ∈ p.1, v ∈ supp e)).map fun p => ‖p.2‖).sum +
              ((L.filter fun p => decide (∃ e' ∈ F, ∃ e ∈ p.1, ¬ Disjoint (supp e) (supp e'))).map
                fun p => ‖p.2‖).sum := by
          have heq : (L.filter fun p => touchSF p.1) =
              L.filter fun p =>
                decide (∃ v ∈ S, ∃ e ∈ p.1, v ∈ supp e) ||
                decide (∃ e' ∈ F, ∃ e ∈ p.1, ¬ Disjoint (supp e) (supp e')) := by
            refine List.filter_congr fun p _ => by simp [touchSF]
          rw [heq]
          exact list_sum_filter_or_le L _ _ (fun p => ‖p.2‖) (fun _ _ => norm_nonneg _)
        have hS_bd :
            ((L.filter fun p => decide (∃ v ∈ S, ∃ e ∈ p.1, v ∈ supp e)).map fun p => ‖p.2‖).sum ≤
              (S.card : ℝ) * t.2.1 := by
          have hex := list_sum_filter_exists_le L S (fun v p => ∃ e ∈ p.1, v ∈ supp e)
            (fun p => ‖p.2‖) (fun _ _ => norm_nonneg _)
          refine le_trans hex ?_
          calc
            ∑ v ∈ S, ((L.filter fun p => decide (∃ e ∈ p.1, v ∈ supp e)).map fun p => ‖p.2‖).sum
                ≤ ∑ _v ∈ S, t.2.1 := by
                  refine Finset.sum_le_sum fun v _ => ?_
                  by_cases hex_e : ∃ e₀ : E, v ∈ supp e₀
                  · obtain ⟨e₀, he₀⟩ := hex_e
                    refine le_trans (list_sum_filter_le_of_imp L _ _ (fun p => ‖p.2‖)
                      (fun _ _ => norm_nonneg _) fun p _ hpv => ?_) (hL_bd e₀)
                    simp only [decide_eq_true_eq] at hpv ⊢
                    obtain ⟨e, he, hve⟩ := hpv
                    exact ⟨e, he, Or.inr (Finset.not_disjoint_iff.mpr ⟨v, hve, he₀⟩)⟩
                  · push Not at hex_e
                    have hfilt0 : L.filter (fun p => decide (∃ e ∈ p.1, v ∈ supp e)) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro p _
                      simp only [decide_eq_true_eq, not_exists, not_and]
                      exact fun e _ => hex_e e
                    rw [hfilt0]; simpa using ht.1
            _ = (S.card : ℝ) * t.2.1 := by simp [Finset.sum_const, nsmul_eq_mul]
        have hF_bd :
            ((L.filter fun p => decide (∃ e' ∈ F, ∃ e ∈ p.1, ¬ Disjoint (supp e) (supp e'))).map
                fun p => ‖p.2‖).sum ≤ (F.card : ℝ) * t.2.1 := by
          have hex := list_sum_filter_exists_le L F
            (fun e' p => ∃ e ∈ p.1, ¬ Disjoint (supp e) (supp e'))
            (fun p => ‖p.2‖) (fun _ _ => norm_nonneg _)
          refine le_trans hex ?_
          calc
            ∑ e' ∈ F, ((L.filter fun p => decide (∃ e ∈ p.1, ¬ Disjoint (supp e) (supp e'))).map
                fun p => ‖p.2‖).sum
                ≤ ∑ _e' ∈ F, t.2.1 := by
                  refine Finset.sum_le_sum fun e' _ => ?_
                  refine le_trans (list_sum_filter_le_of_imp L _ _ (fun p => ‖p.2‖)
                    (fun _ _ => norm_nonneg _) fun p _ hp => ?_) (hL_bd e')
                  simp only [decide_eq_true_eq] at hp ⊢
                  obtain ⟨e, he, hov⟩ := hp
                  exact ⟨e, he, Or.inr hov⟩
            _ = (F.card : ℝ) * t.2.1 := by simp [Finset.sum_const, nsmul_eq_mul]
        have hcast : ((S.card + F.card : ℕ) : ℝ) = (S.card : ℝ) + (F.card : ℝ) := by push_cast; rfl
        rw [hcast, add_mul]
        linarith
      -- Relate `P_rest * (2 * (S.card + F.card) * t.2.1)` to the product over `Fin (rest ++ [t]).length`.
      have hprod_snoc :
          P_rest * (2 * ((S.card + F.card : ℕ) : ℝ) * t.2.1) =
            ∏ j : Fin (rest ++ [t]).length,
              (2 * ((S.card + F.card +
                ∑ i ∈ Finset.univ.filter (fun i : Fin (rest ++ [t]).length => j.1 < i.1),
                  ((rest ++ [t]).get i).1 : ℕ) : ℝ) * ((rest ++ [t]).get j).2.1) := by
        have hlen : (rest ++ [t]).length = rest.length + 1 := by simp
        let f : Fin (rest.length + 1) → ℝ := fun j =>
          2 * ((S.card + F.card +
            ∑ i ∈ Finset.univ.filter (fun i : Fin (rest.length + 1) => j.1 < i.1),
              ((rest ++ [t]).get ⟨i.1, by omega⟩).1 : ℕ) : ℝ) *
            ((rest ++ [t]).get ⟨j.1, by omega⟩).2.1
        have hcast_prod :
            (∏ j : Fin (rest ++ [t]).length,
              (2 * ((S.card + F.card +
                ∑ i ∈ Finset.univ.filter (fun i : Fin (rest ++ [t]).length => j.1 < i.1),
                  ((rest ++ [t]).get i).1 : ℕ) : ℝ) * ((rest ++ [t]).get j).2.1)) =
            ∏ j : Fin (rest.length + 1), f j := by
          refine Finset.prod_bij (fun j _ => (⟨j.1, by omega⟩ : Fin (rest.length + 1)))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (congrArg (fun x : Fin (rest.length + 1) => x.1) heq)
          · intro j _
            exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩
          · intro j _
            dsimp [f]
            have hsum_eq :
                ∑ i ∈ Finset.univ.filter (fun i : Fin (rest ++ [t]).length => j.1 < i.1),
                  ((rest ++ [t])[i.1]).1 =
                ∑ i ∈ Finset.univ.filter (fun i : Fin (rest.length + 1) => j.1 < i.1),
                  ((rest ++ [t])[i.1]'(by omega)).1 := by
              refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (rest.length + 1)))
                ?_ ?_ ?_ ?_
              · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
              · intro i₁ _ i₂ _ heq
                exact Fin.ext (congrArg (fun x : Fin (rest.length + 1) => x.1) heq)
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
              · intro _ _; rfl
            rw [hsum_eq]
        rw [hcast_prod, Fin.prod_univ_castSucc]
        have hlast : f (Fin.last rest.length) = 2 * ((S.card + F.card : ℕ) : ℝ) * t.2.1 := by
          dsimp [f]
          have hfilt_empty :
              Finset.univ.filter (fun i : Fin (rest.length + 1) => rest.length < i.1) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          simp only [hfilt_empty, Finset.sum_empty, Nat.add_zero]
          simp [List.getElem_append_right]
        rw [hlast]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp [f]
        have hget_j : (rest ++ [t])[j.1]'(by simp) = rest[j.1] :=
          List.getElem_append_left j.isLt
        rw [hget_j]
        have hsum_split :
            ∑ i ∈ Finset.univ.filter (fun i : Fin (rest.length + 1) => j.1 < i.1),
              ((rest ++ [t])[i.1]'(by simp; omega)).1 =
            t.1 + ∑ i ∈ Finset.univ.filter (fun i : Fin rest.length => j.1 < i.1),
              (rest[i.1]).1 := by
          have hmem_last :
              Fin.last rest.length ∈
                Finset.univ.filter (fun i : Fin (rest.length + 1) => j.1 < i.1) := by
            simp [j.isLt]
          rw [← Finset.add_sum_erase _ _ hmem_last]
          have hget_last : (rest ++ [t])[(Fin.last rest.length).1]'(by simp) = t := by simp
          rw [hget_last]
          congr 1
          refine Finset.sum_bij (fun i hi => (⟨i.1, by
              have hne : i ≠ Fin.last rest.length := (Finset.mem_erase.mp hi).1
              have hlt := i.isLt
              have hval_ne : i.1 ≠ rest.length := fun hv => hne (Fin.ext hv)
              omega⟩ : Fin rest.length)) ?_ ?_ ?_ ?_
          · intro i hi
            have hgt := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          · intro i₁ _ i₂ _ heq
            exact Fin.ext (congrArg (fun x : Fin rest.length => x.1) heq)
          · intro i hi
            have hgt := (Finset.mem_filter.mp hi).2
            refine ⟨i.castSucc, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩,
              Fin.ext rfl⟩
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
          · intro i hi
            have hne : i ≠ Fin.last rest.length := (Finset.mem_erase.mp hi).1
            have hlt : i.1 < rest.length := by
              have hval_ne : i.1 ≠ rest.length := fun hv => hne (Fin.ext hv)
              omega
            simp [List.getElem_append_left hlt]
        rw [hsum_split, show S.card + F.card + t.1 +
          ∑ i ∈ Finset.univ.filter (fun i : Fin rest.length => j.1 < i.1), (rest[i.1]).1 =
          S.card + F.card + (t.1 +
          ∑ i ∈ Finset.univ.filter (fun i : Fin rest.length => j.1 < i.1), (rest[i.1]).1) by omega]
      -- Combine list norm bound with `htouch_sum` and `hprod_snoc`.
      have hlist_norm : ∀ M : List (Finset E × 𝓐),
          (∀ p ∈ M, ‖rest.foldr (fun x acc => comm x.2.2 acc) (comm p.2 O)‖ ≤
            P_rest * (2 * ‖p.2‖ * ‖O‖)) →
          ‖((M.map fun p => comm p.2 O).map fun Z =>
              rest.foldr (fun x acc => comm x.2.2 acc) Z).sum‖ ≤
            P_rest * (2 * (M.map fun p => ‖p.2‖).sum * ‖O‖) := by
        intro M hM
        induction M with
        | nil => simp
        | cons a r ihM =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := norm_add_le
              (rest.foldr (fun x acc => comm x.2.2 acc) (comm a.2 O))
              (((r.map fun p => comm p.2 O).map fun Z =>
                rest.foldr (fun x acc => comm x.2.2 acc) Z).sum)
            have h2 := hM a List.mem_cons_self
            have h3 := ihM fun p hp => hM p (List.mem_cons_of_mem a hp)
            linarith
      have hfinal := hlist_norm (L.filter fun p => touchSF p.1)
        (fun p hp => hterm_le p (List.mem_filter.mp hp).1)
      rw [← hprod_snoc]
      calc
        ‖(((L.filter fun p => touchSF p.1).map fun p => comm p.2 O).map
            fun Z => rest.foldr (fun x acc => comm x.2.2 acc) Z).sum‖
            ≤ P_rest * (2 * ((L.filter fun p => touchSF p.1).map fun p => ‖p.2‖).sum * ‖O‖) := hfinal
        _ ≤ P_rest * (2 * (((S.card + F.card : ℕ) : ℝ) * t.2.1) * ‖O‖) := by
              refine mul_le_mul_of_nonneg_left ?_ hP_rest_nn
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg O)
              exact mul_le_mul_of_nonneg_left htouch_sum (by norm_num)
        _ = P_rest * (2 * ((S.card + F.card : ℕ) : ℝ) * t.2.1) * ‖O‖ := by ring

end LocalClusterEngine

/-! ### Part 2.3: Exact Integral Taylor Remainder & System-Size-Independent Prethermalization -/

section FloquetPrethermalHelpers

private theorem heisenbergEvol_taylor_remainder {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    [CompleteSpace 𝓐] (H : 𝓐) (hiso : ∀ (s : ℝ) (Z : 𝓐), ‖heisenbergEvol H s Z‖ ≤ ‖Z‖) :
    ∀ (n : ℕ) (O : 𝓐) (t : ℝ), 0 ≤ t →
      ‖heisenbergEvol H t O -
          ∑ k ∈ Finset.range (n + 1), (t ^ k / ((k ! : ℕ) : ℝ)) • iterCommPow H k O‖ ≤
        (t ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) * ‖iterCommPow H (n + 1) O‖
  | 0, O, t, ht => by
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_smul, iterCommPow, pow_one, Nat.factorial_one]
      have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ => heisenbergEvol H u O)
          (heisenbergEvol H s (comm H O)) s := by
        intro s
        rw [heisenbergEvol_comm_left]
        exact hasDerivAt_heisenbergEvol_local H O s
      have hce := exp_continuous_local (𝓐 := 𝓐)
      have hcont : Continuous fun s : ℝ => heisenbergEvol H s (comm H O) := by
        dsimp [heisenbergEvol]; fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s) (hcont.intervalIntegrable 0 t)
      rw [heisenbergEvol_zero_time] at hftc
      rw [← hftc]
      calc
        ‖∫ s in (0 : ℝ)..t, heisenbergEvol H s (comm H O)‖
            ≤ ‖comm H O‖ * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const
                fun s _ => hiso s (comm H O)
        _ = t * ‖comm H O‖ := by rw [sub_zero, abs_of_nonneg ht, mul_comm]
  | n + 1, O, t, ht => by
      let f : ℝ → 𝓐 := fun s =>
        heisenbergEvol H s O -
          ∑ k ∈ Finset.range (n + 2), (s ^ k / ((k ! : ℕ) : ℝ)) • iterCommPow H k O
      let g : ℝ → 𝓐 := fun s =>
        heisenbergEvol H s (comm H O) -
          ∑ k ∈ Finset.range (n + 1), (s ^ k / ((k ! : ℕ) : ℝ)) • iterCommPow H (k + 1) O
      have hderiv : ∀ s : ℝ, HasDerivAt f (g s) s := by
        intro s
        have h1 : HasDerivAt (fun u : ℝ => heisenbergEvol H u O)
            (heisenbergEvol H s (comm H O)) s := by
          rw [heisenbergEvol_comm_left]
          exact hasDerivAt_heisenbergEvol_local H O s
        have hsum_d : HasDerivAt
            (fun u : ℝ => ∑ k ∈ Finset.range (n + 2),
              (u ^ k / ((k ! : ℕ) : ℝ)) • iterCommPow H k O)
            (∑ k ∈ Finset.range (n + 1),
              (s ^ k / ((k ! : ℕ) : ℝ)) • iterCommPow H (k + 1) O) s := by
          have h2 : HasDerivAt
              (fun u : ℝ => ∑ k ∈ Finset.range (n + 2),
                (u ^ k / ((k ! : ℕ) : ℝ)) • iterCommPow H k O)
              (∑ k ∈ Finset.range (n + 2),
                (((k : ℝ) * s ^ (k - 1)) / ((k ! : ℕ) : ℝ)) • iterCommPow H k O) s := by
            have hd : ∀ k ∈ Finset.range (n + 2),
                HasDerivAt (fun u : ℝ => (u ^ k / ((k ! : ℕ) : ℝ)) • iterCommPow H k O)
                  ((((k : ℝ) * s ^ (k - 1)) / ((k ! : ℕ) : ℝ)) • iterCommPow H k O) s := by
              intro k _
              exact (((hasDerivAt_pow k s).div_const (((k ! : ℕ) : ℝ))).smul_const _)
            simpa using HasDerivAt.fun_sum hd
          convert h2 using 1
          symm
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          field_simp [hne]
        exact h1.sub hsum_d
      have hce := exp_continuous_local (𝓐 := 𝓐)
      have hg_cont : Continuous g := by
        dsimp [g, heisenbergEvol]
        have hsum_c : Continuous fun s : ℝ =>
            ∑ k ∈ Finset.range (n + 1), (s ^ k / ((k ! : ℕ) : ℝ)) • iterCommPow H (k + 1) O :=
          continuous_finsetSum _ fun k _ => by fun_prop
        exact (by fun_prop : Continuous fun s : ℝ =>
          NormedSpace.exp (s • H) * comm H O * NormedSpace.exp ((-s) • H)).sub hsum_c
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s) (hg_cont.intervalIntegrable 0 t)
      have hf0 : f 0 = 0 := by
        dsimp [f]
        rw [heisenbergEvol_zero_time, Finset.sum_range_succ']
        simp [iterCommPow]
      rw [hf0, sub_zero] at hftc
      have hih_on : ∀ s ∈ Set.Ioc (0 : ℝ) t,
          ‖g s‖ ≤ (s ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) * ‖iterCommPow H (n + 2) O‖ := by
        intro s hs
        have hs0 : 0 ≤ s := le_of_lt hs.1
        have hiter_shift : ∀ k : ℕ, iterCommPow H k (comm H O) = iterCommPow H (k + 1) O := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk => simp only [iterCommPow, ihk]
        have h := heisenbergEvol_taylor_remainder H hiso n (comm H O) s hs0
        simp_rw [hiter_shift] at h
        exact h
      have hrhs_int : IntervalIntegrable
          (fun s : ℝ => (s ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) * ‖iterCommPow H (n + 2) O‖)
          MeasureTheory.volume 0 t :=
        ((continuous_pow (n + 1)).div_const _ |>.mul continuous_const).intervalIntegrable 0 t
      have hint_le :
          ‖∫ s in (0 : ℝ)..t, g s‖ ≤
            ∫ s in (0 : ℝ)..t, (s ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) * ‖iterCommPow H (n + 2) O‖ :=
        intervalIntegral.norm_integral_le_of_norm_le ht
          (Filter.Eventually.of_forall hih_on) hrhs_int
      have hint_eval :
          (∫ s in (0 : ℝ)..t, (s ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) * ‖iterCommPow H (n + 2) O‖) =
            (t ^ (n + 2) / (((n + 2)! : ℕ) : ℝ)) * ‖iterCommPow H (n + 2) O‖ := by
        have hderiv_p : ∀ s : ℝ,
            HasDerivAt
              (fun u : ℝ => (u ^ (n + 2) / (((n + 2)! : ℕ) : ℝ)) * ‖iterCommPow H (n + 2) O‖)
              ((s ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) * ‖iterCommPow H (n + 2) O‖) s := by
          intro s
          have hd := ((hasDerivAt_pow (n + 2) s).div_const (((n + 2)! : ℕ) : ℝ)).mul_const
            ‖iterCommPow H (n + 2) O‖
          convert hd using 1
          have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
          have hfac : (((n + 2)! : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          rw [show n + 2 - 1 = n + 1 by omega, hfac]
          field_simp [hne]
        have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv_p s) hrhs_int
        rw [zero_pow (Nat.succ_ne_zero _), zero_div, zero_mul, sub_zero] at he
        exact he
      change ‖f t‖ ≤ _
      rw [← hftc, ← hint_eval]
      exact hint_le

private theorem factorial_le_pow_pred {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    m ! ≤ n ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp
      | succ j =>
          have ih' := ih (by omega) (by omega)
          rw [Nat.factorial_succ, show j + 2 - 1 = (j + 1 - 1) + 1 by omega, pow_succ']
          exact Nat.mul_le_mul hmn ih'

private theorem pred_factorial_le_pow_pred {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m - 1)! ≤ n ^ (m - 1) := by
  calc
    (m - 1)! ≤ m ! := Nat.factorial_le (Nat.sub_le m 1)
    _ ≤ n ^ (m - 1) := factorial_le_pow_pred hm hmn

private theorem geom_sum_le_of_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∀ n : ℕ, ∑ m ∈ Finset.Icc 1 n, x ^ m ≤ x / (1 - x) := by
  intro n
  have h1 : (1 - x) * ∑ m ∈ Finset.Icc 1 n, x ^ m = x - x ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), mul_add, ih, pow_succ]
        ring
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  rw [le_div_iff₀ hpos, mul_comm]
  rw [h1]
  have hnn : 0 ≤ x ^ (n + 1) := pow_nonneg hx0 _
  linarith

private theorem one_cycle_piece1_bound
    {V E 𝓐 : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐)
    (j_loc : ℝ) (hj : 0 ≤ j_loc)
    (hnorm₁ : ∀ e : E, ‖h₁ e‖ ≤ j_loc) (hnorm₂ : ∀ e : E, ‖h₂ e‖ ≤ j_loc)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0)
    (Δ : ℕ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ)
    (n : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 0 ≤ T)
    (hfreq : 20 * (n : ℝ) * (Δ : ℝ) * j_loc * T ≤ 1 / 16)
    (hiso₁ : ∀ (s : ℝ) (Z : 𝓐), ‖heisenbergEvol (∑ e : E, h₁ e) s Z‖ ≤ ‖Z‖)
    (hiso₂ : ∀ (s : ℝ) (Z : 𝓐), ‖heisenbergEvol (∑ e : E, h₂ e) s Z‖ ≤ ‖Z‖)
    (S : Finset V) (F : Finset E) (O : 𝓐)
    (hs_le : S.card + F.card ≤ n)
    (hO : ∀ e : E, Disjoint (supp e) S → (∀ e' ∈ F, Disjoint (supp e) (supp e')) →
      comm (h₁ e) O = 0 ∧ comm (h₂ e) O = 0) :
    ‖floquetCycleHeisenberg (∑ e : E, h₁ e) (∑ e : E, h₂ e) T O -
        ∑ M ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.range (M + 1),
            (((T / 2) ^ (M - q) / (((M - q)! : ℕ) : ℝ)) * ((T / 2) ^ q / ((q ! : ℕ) : ℝ))) •
              iterCommPow (∑ e : E, h₁ e) (M - q) (iterCommPow (∑ e : E, h₂ e) q O)‖ ≤
      ((S.card + F.card : ℕ) : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) := by
  let H₁ : 𝓐 := ∑ e : E, h₁ e
  let H₂ : 𝓐 := ∑ e : E, h₂ e
  let s₀ : ℕ := S.card + F.card
  let x : ℝ := 20 * (n : ℝ) * (Δ : ℝ) * j_loc * T
  have hx_le : x ≤ 1 / 16 := hfreq
  let P_n : 𝓐 :=
    ∑ M ∈ Finset.range (n + 1),
      ∑ q ∈ Finset.range (M + 1),
        (((T / 2) ^ (M - q) / (((M - q)! : ℕ) : ℝ)) * ((T / 2) ^ q / ((q ! : ℕ) : ℝ))) •
          iterCommPow H₁ (M - q) (iterCommPow H₂ q O)
  change ‖floquetCycleHeisenberg H₁ H₂ T O - P_n‖ ≤ (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1)
  · -- Piece 1 body
    let R₂ : 𝓐 :=
      heisenbergEvol H₂ (T / 2) O -
        ∑ q ∈ Finset.range (n + 1), ((T / 2) ^ q / ((q ! : ℕ) : ℝ)) • iterCommPow H₂ q O
    let R₁ : ℕ → 𝓐 := fun q =>
      heisenbergEvol H₁ (T / 2) (iterCommPow H₂ q O) -
        ∑ p ∈ Finset.range (n - q + 1), ((T / 2) ^ p / ((p ! : ℕ) : ℝ)) •
          iterCommPow H₁ p (iterCommPow H₂ q O)
    have hheis_lin_sum : ∀ (s : Finset ℕ) (f : ℕ → 𝓐),
        heisenbergEvol H₁ (T / 2) (∑ i ∈ s, f i) = ∑ i ∈ s, heisenbergEvol H₁ (T / 2) (f i) := by
      intro s f
      simp only [heisenbergEvol, Finset.mul_sum, Finset.sum_mul]
    have hheis_smul : ∀ (c : ℝ) (Z : 𝓐),
        heisenbergEvol H₁ (T / 2) (c • Z) = c • heisenbergEvol H₁ (T / 2) Z := by
      intro c Z
      simp only [heisenbergEvol, mul_smul_comm, smul_mul_assoc]
    have hheis_sub : ∀ (Z₁ Z₂ : 𝓐),
        heisenbergEvol H₁ (T / 2) (Z₁ - Z₂) =
          heisenbergEvol H₁ (T / 2) Z₁ - heisenbergEvol H₁ (T / 2) Z₂ := by
      intro Z₁ Z₂
      simp only [heisenbergEvol, mul_sub, sub_mul]
    have hP_reidx :
        P_n = ∑ q ∈ Finset.range (n + 1),
          ((T / 2) ^ q / ((q ! : ℕ) : ℝ)) •
            ∑ p ∈ Finset.range (n - q + 1),
              ((T / 2) ^ p / ((p ! : ℕ) : ℝ)) • iterCommPow H₁ p (iterCommPow H₂ q O) := by
      dsimp [P_n]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨M, q⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
      · rintro ⟨M₁, q₁⟩ hx₁ ⟨M₂, q₂⟩ hx₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨rfl, hsub⟩ := heq; congr 1; omega
      · rintro ⟨q, p⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        refine ⟨⟨p + q, q⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega
      · rintro ⟨M, q⟩ _
        congr 1; ring
    have hdiff_eq :
        floquetCycleHeisenberg H₁ H₂ T O - P_n =
          heisenbergEvol H₁ (T / 2) R₂ +
            ∑ q ∈ Finset.range (n + 1), ((T / 2) ^ q / ((q ! : ℕ) : ℝ)) • R₁ q := by
      dsimp [floquetCycleHeisenberg, R₂, R₁]
      rw [hheis_sub, hheis_lin_sum, hP_reidx]
      simp_rw [hheis_smul, smul_sub, Finset.sum_sub_distrib]
      abel
    -- Bound any `(n+1)`-fold commutator `iterCommPow H₁ p (iterCommPow H₂ q O)` with `p + q = n + 1`.
    have hcomm_pq : ∀ (p q : ℕ), p + q = n + 1 →
        ‖iterCommPow H₁ p (iterCommPow H₂ q O)‖ ≤
          (s₀ : ℝ) * ((2 * (n : ℝ)) ^ n) * (2 * (Δ : ℝ) * j_loc) ^ (n + 1) * ‖O‖ := by
      intro p q hpq
      let a : List Bool := List.replicate p true ++ List.replicate q false
      have hiter_eq : iterAd H₁ H₂ a O = iterCommPow H₁ p (iterCommPow H₂ q O) := by
        have h1 : ∀ (k : ℕ) (Z : 𝓐), iterAd H₁ H₂ (List.replicate k true) Z = iterCommPow H₁ k Z := by
          intro k Z; induction k with
          | zero => rfl
          | succ k ihk => simp [List.replicate_succ, iterAd, iterCommPow, ihk]
        have h2 : ∀ (k : ℕ) (Z : 𝓐), iterAd H₁ H₂ (List.replicate k false) Z = iterCommPow H₂ k Z := by
          intro k Z; induction k with
          | zero => rfl
          | succ k ihk => simp [List.replicate_succ, iterAd, iterCommPow, ihk]
        have happ : ∀ (l₁ l₂ : List Bool) (Z : 𝓐),
            iterAd H₁ H₂ (l₁ ++ l₂) Z = iterAd H₁ H₂ l₁ (iterAd H₁ H₂ l₂ Z) := by
          intro l₁ l₂ Z; induction l₁ with
          | nil => rfl
          | cons b r ihr => simp [iterAd, ihr]
        rw [happ, h1, h2]
      have hlen : a.length = n + 1 := by simp [a, hpq]
      have hbd := iterAd_norm_le_ascPoch supp h₁ h₂ j_loc hj hnorm₁ hnorm₂ hloc Δ hdeg a S F O hO
      rw [hiter_eq, hlen] at hbd
      have hprod_le :
          (∏ k ∈ Finset.range (n + 1), ((s₀ + k : ℕ) : ℝ)) ≤ (s₀ : ℝ) * (2 * (n : ℝ)) ^ n := by
        rw [Finset.prod_range_succ']
        simp only [Nat.add_zero]
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg s₀)
        calc
          ∏ k ∈ Finset.range n, ((s₀ + (k + 1) : ℕ) : ℝ)
              ≤ ∏ _k ∈ Finset.range n, (2 * (n : ℝ)) := by
                refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k hk => ?_
                have hk' : k < n := Finset.mem_range.mp hk
                have hle : s₀ + (k + 1) ≤ 2 * n := by omega
                exact_mod_cast hle
          _ = (2 * (n : ℝ)) ^ n := by simp
      have hbase_nn : 0 ≤ (2 * (Δ : ℝ) * j_loc) ^ (n + 1) := by positivity
      calc
        ‖iterCommPow H₁ p (iterCommPow H₂ q O)‖
            ≤ (∏ k ∈ Finset.range (n + 1), ((s₀ + k : ℕ) : ℝ)) *
                (2 * (Δ : ℝ) * j_loc) ^ (n + 1) * ‖O‖ := hbd
        _ ≤ ((s₀ : ℝ) * (2 * (n : ℝ)) ^ n) * (2 * (Δ : ℝ) * j_loc) ^ (n + 1) * ‖O‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_le hbase_nn) (norm_nonneg O)
    let M_pq : ℝ := (s₀ : ℝ) * ((2 * (n : ℝ)) ^ n) * (2 * (Δ : ℝ) * j_loc) ^ (n + 1) * ‖O‖
    have hM_nn : 0 ≤ M_pq := by positivity
    have hR2_le : ‖heisenbergEvol H₁ (T / 2) R₂‖ ≤
        ((T / 2) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) * M_pq := by
      have h1 := hiso₁ (T / 2) R₂
      have h2 := heisenbergEvol_taylor_remainder H₂ hiso₂ n O (T / 2) (by linarith)
      have h3 := hcomm_pq 0 (n + 1) (by omega)
      simp only [iterCommPow] at h3
      exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have hR1_le : ∀ q ∈ Finset.range (n + 1),
        ‖((T / 2) ^ q / ((q ! : ℕ) : ℝ)) • R₁ q‖ ≤
          (((T / 2) ^ (n + 1)) / (((q ! : ℕ) : ℝ) * (((n - q + 1)! : ℕ) : ℝ))) * M_pq := by
      intro q hq
      have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have h1 : ‖((T / 2) ^ q / ((q ! : ℕ) : ℝ)) • R₁ q‖ ≤
          ((T / 2) ^ q / ((q ! : ℕ) : ℝ)) * ‖R₁ q‖ := by
        have hpos : 0 ≤ (T / 2) ^ q / ((q ! : ℕ) : ℝ) := by positivity
        rw [norm_smul, Real.norm_of_nonneg hpos]
      have h2 := heisenbergEvol_taylor_remainder H₁ hiso₁ (n - q) (iterCommPow H₂ q O) (T / 2)
        (by linarith)
      have h3 := hcomm_pq (n - q + 1) q (by omega)
      calc
        ‖((T / 2) ^ q / ((q ! : ℕ) : ℝ)) • R₁ q‖
            ≤ ((T / 2) ^ q / ((q ! : ℕ) : ℝ)) *
                (((T / 2) ^ (n - q + 1) / (((n - q + 1)! : ℕ) : ℝ)) * M_pq) :=
              le_trans h1 (mul_le_mul_of_nonneg_left
                (le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity))
        _ = (((T / 2) ^ q * (T / 2) ^ (n - q + 1)) /
              (((q ! : ℕ) : ℝ) * (((n - q + 1)! : ℕ) : ℝ))) * M_pq := by ring
        _ = (((T / 2) ^ (n + 1)) / (((q ! : ℕ) : ℝ) * (((n - q + 1)! : ℕ) : ℝ))) * M_pq := by
              rw [← pow_add, show q + (n - q + 1) = n + 1 by omega]
    have hsum_inv :
        (((n + 1)! : ℕ) : ℝ)⁻¹ +
          ∑ q ∈ Finset.range (n + 1), (((q ! : ℕ) : ℝ) * (((n - q + 1)! : ℕ) : ℝ))⁻¹ =
        (2 : ℝ) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) := by
      have htot :
          ∑ q ∈ Finset.range (n + 2), (((q ! : ℕ) : ℝ) * (((n + 1 - q)! : ℕ) : ℝ))⁻¹ =
            (2 : ℝ) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) := by
        have hfac_ne : (((n + 1)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
        have hterm : ∀ q ∈ Finset.range (n + 2),
            (((q ! : ℕ) : ℝ) * (((n + 1 - q)! : ℕ) : ℝ))⁻¹ =
              ((n + 1).choose q : ℝ) / (((n + 1)! : ℕ) : ℝ) := by
          intro q hq
          have hq' : q ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          have hch : ((n + 1).choose q : ℝ) * ((q ! : ℕ) : ℝ) * (((n + 1 - q)! : ℕ) : ℝ) =
              (((n + 1)! : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hq'
          have hq_ne : ((q ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
          have hr_ne : (((n + 1 - q)! : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero (n + 1 - q)
          field_simp [hfac_ne, hq_ne, hr_ne]
          linarith
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
        congr 1
        exact_mod_cast Nat.sum_range_choose (n + 1)
      rw [← htot]
      conv_rhs =>
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [show n + 1 - q = n - q + 1 by omega]
    have hfac_ge_one : (1 : ℝ) ≤ (((n + 1)! : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + 1)
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcomb :
        (2 : ℝ) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) * (T / 2) ^ (n + 1) * M_pq ≤
          (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) := by
      have hdiv_le : (2 : ℝ) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) :=
        div_le_self (by positivity) hfac_ge_one
      have h4_le : (4 * (n : ℝ) * (Δ : ℝ) * j_loc * T) ≤ (2 : ℝ)⁻¹ := by
        dsimp [x] at hx_le; linarith
      have hpow_le : (4 * (n : ℝ) * (Δ : ℝ) * j_loc * T) ^ (n + 1) ≤ ((2 : ℝ)⁻¹) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) h4_le (n + 1)
      have hfactor :
          (2 : ℝ) ^ (n + 1) * (T / 2) ^ (n + 1) *
            ((2 * (n : ℝ)) ^ n * (2 * (Δ : ℝ) * j_loc) ^ (n + 1)) ≤
          (4 * (n : ℝ) * (Δ : ℝ) * j_loc * T) ^ (n + 1) := by
        have hrewL :
            (2 : ℝ) ^ (n + 1) * (T / 2) ^ (n + 1) *
              ((2 * (n : ℝ)) ^ n * (2 * (Δ : ℝ) * j_loc) ^ (n + 1)) =
            (2 : ℝ) ^ n * (n : ℝ) ^ n * (2 * (Δ : ℝ) * j_loc * T) ^ (n + 1) := by
          rw [div_pow, mul_pow (2 : ℝ), mul_pow (2 * (Δ : ℝ) * j_loc)]
          have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
          field_simp [h2]
        have hrewR :
            (4 * (n : ℝ) * (Δ : ℝ) * j_loc * T) ^ (n + 1) =
            (2 : ℝ) ^ (n + 1) * (n : ℝ) ^ (n + 1) * (2 * (Δ : ℝ) * j_loc * T) ^ (n + 1) := by
          have : 4 * (n : ℝ) * (Δ : ℝ) * j_loc * T =
              2 * (n : ℝ) * (2 * (Δ : ℝ) * j_loc * T) := by ring
          rw [this, mul_pow, mul_pow]
        rw [hrewL, hrewR]
        have h2le : (2 : ℝ) ^ n * (n : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) * (n : ℝ) ^ (n + 1) := by
          rw [pow_succ (2 : ℝ) n, pow_succ (n : ℝ) n]
          have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
          calc
            (2 : ℝ) ^ n * (n : ℝ) ^ n = ((2 : ℝ) ^ n * (n : ℝ) ^ n) * 1 := (mul_one _).symm
            _ ≤ ((2 : ℝ) ^ n * (n : ℝ) ^ n) * (2 * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (2 : ℝ) ^ n * 2 * ((n : ℝ) ^ n * (n : ℝ)) := by ring
        exact mul_le_mul_of_nonneg_right h2le (by positivity)
      calc
        (2 : ℝ) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) * (T / 2) ^ (n + 1) * M_pq
            ≤ (2 : ℝ) ^ (n + 1) * (T / 2) ^ (n + 1) * M_pq :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_le (by positivity)) hM_nn
        _ = (s₀ : ℝ) * ‖O‖ *
              ((2 : ℝ) ^ (n + 1) * (T / 2) ^ (n + 1) *
                ((2 * (n : ℝ)) ^ n * (2 * (Δ : ℝ) * j_loc) ^ (n + 1))) := by
              dsimp [M_pq]; ring
        _ ≤ (s₀ : ℝ) * ‖O‖ * (4 * (n : ℝ) * (Δ : ℝ) * j_loc * T) ^ (n + 1) :=
              mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ ≤ (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc
      ‖floquetCycleHeisenberg H₁ H₂ T O - P_n‖
          = ‖heisenbergEvol H₁ (T / 2) R₂ +
              ∑ q ∈ Finset.range (n + 1), ((T / 2) ^ q / ((q ! : ℕ) : ℝ)) • R₁ q‖ := by
            rw [hdiff_eq]
      _ ≤ ‖heisenbergEvol H₁ (T / 2) R₂‖ +
            ‖∑ q ∈ Finset.range (n + 1), ((T / 2) ^ q / ((q ! : ℕ) : ℝ)) • R₁ q‖ :=
            norm_add_le _ _
      _ ≤ ((T / 2) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) * M_pq +
            ∑ q ∈ Finset.range (n + 1),
              (((T / 2) ^ (n + 1)) / (((q ! : ℕ) : ℝ) * (((n - q + 1)! : ℕ) : ℝ))) * M_pq :=
            add_le_add hR2_le (le_trans (norm_sum_le _ _) (Finset.sum_le_sum hR1_le))
      _ = ((((n + 1)! : ℕ) : ℝ)⁻¹ +
            ∑ q ∈ Finset.range (n + 1), (((q ! : ℕ) : ℝ) * (((n - q + 1)! : ℕ) : ℝ))⁻¹) *
            (T / 2) ^ (n + 1) * M_pq := by
            simp only [div_eq_mul_inv]
            rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun q _ => by ring
      _ = (2 : ℝ) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) * (T / 2) ^ (n + 1) * M_pq := by rw [hsum_inv]
      _ ≤ (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) := hcomb

private theorem one_cycle_tuple_bound
    {V E 𝓐 : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐)
    (j_loc : ℝ) (hj : 0 ≤ j_loc)
    (hnorm₁ : ∀ e : E, ‖h₁ e‖ ≤ j_loc) (hnorm₂ : ∀ e : E, ‖h₂ e‖ ≤ j_loc)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ)
    (n : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 0 ≤ T)
    (S : Finset V) (F : Finset E) (O : 𝓐)
    (hs_le : S.card + F.card ≤ n)
    (hO : ∀ e : E, Disjoint (supp e) S → (∀ e' ∈ F, Disjoint (supp e) (supp e')) →
      comm (h₁ e) O = 0 ∧ comm (h₂ e) O = 0)
    (r : ℕ) (hr : 1 ≤ r) (ms : Fin r → ℕ)
    (hms : ∀ j : Fin r, 1 ≤ ms j ∧ ms j ≤ n) :
    (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) *
      ‖(List.ofFn fun j : Fin r =>
          magnusLieCoeff ((2 : ℝ)⁻¹ • ∑ e : E, h₁ e) ((2 : ℝ)⁻¹ • ∑ e : E, h₂ e) (ms j)).foldr comm O‖ ≤
      ((S.card + F.card : ℕ) : ℝ) * ‖O‖ * (2 : ℝ) ^ r *
        (20 * (n : ℝ) * (Δ : ℝ) * j_loc * T) ^ (∑ j : Fin r, ms j) := by
  let H₁ : 𝓐 := ∑ e : E, h₁ e
  let H₂ : 𝓐 := ∑ e : E, h₂ e
  let Ω : ℕ → 𝓐 := fun m => magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m
  let s₀ : ℕ := S.card + F.card
  let x : ℝ := 20 * (n : ℝ) * (Δ : ℝ) * j_loc * T
  change (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) *
      ‖(List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O‖ ≤
      (s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ r * x ^ (∑ j : Fin r, ms j)
  · -- Tuple bound body
    let Ks : List (ℕ × ℝ × 𝓐) :=
      List.ofFn fun j : Fin r =>
        (ms j, ((((ms j - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ (ms j)), Ω (ms j))
    have hKs_bd : ∀ t ∈ Ks, 0 ≤ t.2.1 ∧ HasClusterBound supp h₁ h₂ t.1 t.2.1 t.2.2 := by
      intro t ht
      rw [List.mem_ofFn] at ht
      obtain ⟨j, rfl⟩ := ht
      exact ⟨by positivity,
        hasClusterBound_magnusLieCoeff_exp supp h₁ h₂ j_loc hj hnorm₁ hnorm₂ hloc Δ hΔ hdeg
          (ms j) (hms j).1⟩
    have hfold_eq :
        Ks.foldr (fun t acc => comm t.2.2 acc) O =
          (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O := by
      have hgen : ∀ (L : List (Fin r)),
          (L.map fun j =>
            (ms j, ((((ms j - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ (ms j)), Ω (ms j))).foldr
            (fun t acc => comm t.2.2 acc) O =
          (L.map fun j => Ω (ms j)).foldr comm O := by
        intro L; induction L with
        | nil => rfl
        | cons a rest ih => simp [ih]
      simpa only [Ks, List.ofFn_eq_map] using hgen (List.finRange r)
    have hiter := iterClusterComm_norm_le supp h₁ h₂ hloc Ks hKs_bd S F O hO
    rw [hfold_eq] at hiter
    have hlen : Ks.length = r := by simp [Ks]
    let M : ℕ := ∑ j : Fin r, ms j
    have hprod_equiv :
        (∏ j : Fin Ks.length,
          (2 * ((S.card + F.card +
            ∑ i ∈ Finset.univ.filter (fun i : Fin Ks.length => j.1 < i.1),
              (Ks.get i).1 : ℕ) : ℝ) * (Ks.get j).2.1)) =
        ∏ j : Fin r,
          (2 * ((s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i : ℕ) : ℝ) *
            ((((ms j - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ (ms j))) := by
      refine Finset.prod_bij (fun j _ => (⟨j.1, by omega⟩ : Fin r))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (congrArg (fun x : Fin r => x.1) heq)
      · intro j _
        exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩
      · intro j _
        have hget_j : Ks.get j =
            (ms ⟨j.1, by omega⟩,
              ((((ms ⟨j.1, by omega⟩ - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ (ms ⟨j.1, by omega⟩)),
              Ω (ms ⟨j.1, by omega⟩)) := by
          simp [Ks]
        rw [hget_j]
        dsimp [s₀]
        have hsum_eq :
            ∑ i ∈ Finset.univ.filter (fun i : Fin Ks.length => j.1 < i.1), (Ks[i.1]).1 =
              ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i := by
          refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin r)) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
          · intro i₁ _ i₂ _ heq
            exact Fin.ext (congrArg (fun x : Fin r => x.1) heq)
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
          · intro i _; simp [Ks]
        rw [hsum_eq]
    rw [hprod_equiv] at hiter
    -- Split product into `2^r * (∏ s_j) * (∏ (ms j - 1)!) * (20 Δ j_loc)^M`.
    have hprod_split :
        ∏ j : Fin r,
          (2 * ((s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i : ℕ) : ℝ) *
            ((((ms j - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ (ms j))) =
        (2 : ℝ) ^ r *
          (∏ j : Fin r, ((s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i : ℕ) : ℝ)) *
          (∏ j : Fin r, (((ms j - 1)! : ℕ) : ℝ)) *
          (20 * (Δ : ℝ) * j_loc) ^ M := by
      simp_rw [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod_split] at hiter
    -- Bound `∏_j (s₀ + ∑_{i > j} ms i) ≤ s₀ * r! * n^{r-1}`.
    have hs_prod :
        ∏ j : Fin r, ((s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i : ℕ) : ℝ) ≤
          (s₀ : ℝ) * ((r ! : ℕ) : ℝ) * (n : ℝ) ^ (r - 1) := by
      have hnat :
          ∏ j : Fin r, (s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i) ≤
            s₀ * r ! * n ^ (r - 1) := by
        have hlast_eq :
            ∏ j : Fin r, (s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i) =
              s₀ * ∏ j ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r),
                (s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨r - 1, by omega⟩ : Fin r))]
          congr 1
          have hemp : Finset.univ.filter (fun i : Fin r => r - 1 < i.1) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [hemp, Finset.sum_empty, Nat.add_zero]
        rw [hlast_eq]
        have hfactor_le : ∀ j ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r),
            s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i ≤
              (r - j.1) * n := by
          intro j _
          have hcard_gt : (Finset.univ.filter (fun i : Fin r => j.1 < i.1)).card = r - 1 - j.1 := by
            have hbij : (Finset.univ.filter (fun i : Fin r => j.1 < i.1)) =
                (Finset.Ioo j.1 r).attach.image fun k => ⟨k.1, (Finset.mem_Ioo.mp k.2).2⟩ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_Ioo]
              constructor
              · intro hlt; exact ⟨i.1, ⟨hlt, i.isLt⟩, rfl⟩
              · rintro ⟨k, ⟨h1, h2⟩, heq⟩; have := congrArg Fin.val heq; dsimp at this; omega
            rw [hbij, Finset.card_image_of_injective]
            · simp [Nat.card_Ioo]; omega
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i ≤
              (r - 1 - j.1) * n := by
            calc
              ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i
                  ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), n :=
                    Finset.sum_le_sum fun i _ => (hms i).2
              _ = (Finset.univ.filter (fun i : Fin r => j.1 < i.1)).card * n := by simp
              _ = (r - 1 - j.1) * n := by rw [hcard_gt]
          have h1 : 1 + (r - 1 - j.1) = r - j.1 := by omega
          calc
            s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i
                ≤ n + (r - 1 - j.1) * n := Nat.add_le_add hs_le hsum_le
            _ = (1 + (r - 1 - j.1)) * n := by ring
            _ = (r - j.1) * n := by rw [h1]
        have hprod_erase :
            ∏ j ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r), ((r - j.1) * n) =
              r ! * n ^ (r - 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
          have hcard_er : (Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r)).card = r - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [hcard_er]
          congr 1
          have hfac :
              ∏ j ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r), (r - j.1) =
                ∏ k ∈ Finset.Icc 2 r, k := by
            refine Finset.prod_bij (fun j _ => r - j.1) ?_ ?_ ?_ ?_
            · intro j hj
              have hne : j ≠ ⟨r - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
              have hval_ne : j.1 ≠ r - 1 := fun hv => hne (Fin.ext hv)
              rw [Finset.mem_Icc]; omega
            · intro j₁ _ j₂ _ heq; exact Fin.ext (by omega)
            · intro k hk
              rw [Finset.mem_Icc] at hk
              refine ⟨⟨r - k, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by dsimp; omega⟩
              intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
            · intro _ _; rfl
          rw [hfac]
          have hIcc : ∀ m : ℕ, ∏ k ∈ Finset.Icc 1 m, k = m ! := by
            intro m
            induction m with
            | zero => simp
            | succ t iht =>
                have hsp : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsp, Finset.prod_insert (by simp), iht, Nat.factorial_succ]
          have h1 : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [← hIcc r, h1, Finset.prod_insert (by simp), one_mul]
        calc
          s₀ * ∏ j ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r),
              (s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i)
              ≤ s₀ * ∏ j ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r), ((r - j.1) * n) :=
                Nat.mul_le_mul_left s₀ (Finset.prod_le_prod hfactor_le)
          _ = s₀ * (r ! * n ^ (r - 1)) := by rw [hprod_erase]
          _ = s₀ * r ! * n ^ (r - 1) := by ring
      exact_mod_cast hnat
    -- Bound `∏_j (ms j - 1)! ≤ n^{M - r}`.
    have hfac_prod :
        ∏ j : Fin r, (((ms j - 1)! : ℕ) : ℝ) ≤ (n : ℝ) ^ (M - r) := by
      have hnat : ∏ j : Fin r, (ms j - 1)! ≤ n ^ (M - r) := by
        have hsum_sub : ∑ j : Fin r, (ms j - 1) = M - r := by
          have h1 : ∑ j : Fin r, (ms j - 1) + r = M := by
            have h2 : ∑ j : Fin r, (ms j - 1 + 1) = ∑ j : Fin r, ms j :=
              Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hms j).1
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one] at h2
            exact h2
          omega
        calc
          ∏ j : Fin r, (ms j - 1)!
              ≤ ∏ j : Fin r, n ^ (ms j - 1) :=
                Finset.prod_le_prod fun j _ => pred_factorial_le_pow_pred (hms j).1 (hms j).2
          _ = n ^ (∑ j : Fin r, (ms j - 1)) := Finset.prod_pow_eq_pow_sum _ _ _
          _ = n ^ (M - r) := by rw [hsum_sub]
      exact_mod_cast hnat
    have hMr : r ≤ M := by
      calc
        r = ∑ _j : Fin r, 1 := by simp
        _ ≤ ∑ j : Fin r, ms j := Finset.sum_le_sum fun j _ => (hms j).1
    have hn_pow : (n : ℝ) ^ (r - 1) * (n : ℝ) ^ (M - r) ≤ (n : ℝ) ^ M := by
      rw [← pow_add]
      have hexp : (r - 1) + (M - r) ≤ M := by omega
      exact pow_le_pow_right₀ (by exact_mod_cast hn) hexp
    have hfac_pos : (0 : ℝ) < ((r ! : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hT_nn : 0 ≤ T ^ M / ((r ! : ℕ) : ℝ) := by positivity
    calc
      (T ^ M / ((r ! : ℕ) : ℝ)) * ‖(List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O‖
          ≤ (T ^ M / ((r ! : ℕ) : ℝ)) *
              ((2 : ℝ) ^ r *
                (∏ j : Fin r, ((s₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), ms i : ℕ) : ℝ)) *
                (∏ j : Fin r, (((ms j - 1)! : ℕ) : ℝ)) *
                (20 * (Δ : ℝ) * j_loc) ^ M * ‖O‖) :=
            mul_le_mul_of_nonneg_left hiter hT_nn
      _ ≤ (T ^ M / ((r ! : ℕ) : ℝ)) *
              ((2 : ℝ) ^ r * ((s₀ : ℝ) * ((r ! : ℕ) : ℝ) * (n : ℝ) ^ (r - 1)) *
                ((n : ℝ) ^ (M - r)) * (20 * (Δ : ℝ) * j_loc) ^ M * ‖O‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hT_nn
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg O)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hs_prod (by positivity))
              hfac_prod (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = (s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ r *
            (((n : ℝ) ^ (r - 1) * (n : ℝ) ^ (M - r)) * (20 * (Δ : ℝ) * j_loc * T) ^ M) := by
            rw [mul_pow (20 * (Δ : ℝ) * j_loc) T]
            field_simp [ne_of_gt hfac_pos]
      _ ≤ (s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ r * ((n : ℝ) ^ M * (20 * (Δ : ℝ) * j_loc * T) ^ M) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hn_pow (by positivity)
      _ = (s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ r * x ^ M := by
            rw [← mul_pow]; congr 2; dsimp [x]; ring

/-- Unified one-cycle stroboscopic accuracy `‖Φ_T(O) - Ψ_T^{(n)}(O)‖ ≤ (3/2) s₀ ‖O‖ 2^{-n}`
for ANY local observable `O` supported on `(S, F)` with `S.card + F.card ≤ n`. -/
private theorem one_cycle_local_prethermal_error
    {V E 𝓐 : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐)
    (j_loc : ℝ) (hj : 0 ≤ j_loc)
    (hnorm₁ : ∀ e : E, ‖h₁ e‖ ≤ j_loc) (hnorm₂ : ∀ e : E, ‖h₂ e‖ ≤ j_loc)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ)
    (n : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 0 ≤ T)
    (hfreq : 20 * (n : ℝ) * (Δ : ℝ) * j_loc * T ≤ 1 / 16)
    (hiso₁ : ∀ (s : ℝ) (Z : 𝓐), ‖heisenbergEvol (∑ e : E, h₁ e) s Z‖ ≤ ‖Z‖)
    (hiso₂ : ∀ (s : ℝ) (Z : 𝓐), ‖heisenbergEvol (∑ e : E, h₂ e) s Z‖ ≤ ‖Z‖)
    (hiso_eff : ∀ (s : ℝ) (Z : 𝓐),
      ‖heisenbergEvol (localEffectiveHamiltonian (∑ e : E, h₁ e) (∑ e : E, h₂ e) n T) s Z‖ ≤ ‖Z‖)
    (S : Finset V) (F : Finset E) (O : 𝓐)
    (hs_le : S.card + F.card ≤ n)
    (hO : ∀ e : E, Disjoint (supp e) S → (∀ e' ∈ F, Disjoint (supp e) (supp e')) →
      comm (h₁ e) O = 0 ∧ comm (h₂ e) O = 0) :
    ‖floquetCycleHeisenberg (∑ e : E, h₁ e) (∑ e : E, h₂ e) T O -
        heisenbergEvol (localEffectiveHamiltonian (∑ e : E, h₁ e) (∑ e : E, h₂ e) n T) T O‖ ≤
      (3 / 2 : ℝ) * ((S.card + F.card : ℕ) : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ n := by
  let H₁ : 𝓐 := ∑ e : E, h₁ e
  let H₂ : 𝓐 := ∑ e : E, h₂ e
  let H_eff : 𝓐 := localEffectiveHamiltonian H₁ H₂ n T
  let Ω : ℕ → 𝓐 := fun m => magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m
  let s₀ : ℕ := S.card + F.card
  let x : ℝ := 20 * (n : ℝ) * (Δ : ℝ) * j_loc * T
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 / 16 := hfreq
  let P_n : 𝓐 :=
    ∑ M ∈ Finset.range (n + 1),
      ∑ q ∈ Finset.range (M + 1),
        (((T / 2) ^ (M - q) / (((M - q)! : ℕ) : ℝ)) * ((T / 2) ^ q / ((q ! : ℕ) : ℝ))) •
          iterCommPow H₁ (M - q) (iterCommPow H₂ q O)
  have hPiece1 : ‖floquetCycleHeisenberg H₁ H₂ T O - P_n‖ ≤
      (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) :=
    one_cycle_piece1_bound supp h₁ h₂ j_loc hj hnorm₁ hnorm₂ hloc Δ hdeg n hn T hT hfreq
      hiso₁ hiso₂ S F O hs_le hO
  have htuple_bound : ∀ (r : ℕ) (hr : 1 ≤ r) (ms : Fin r → ℕ),
      (∀ j : Fin r, 1 ≤ ms j ∧ ms j ≤ n) →
      (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) *
        ‖(List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O‖ ≤
        (s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ r * x ^ (∑ j : Fin r, ms j) :=
    fun r hr ms hms =>
      one_cycle_tuple_bound supp h₁ h₂ j_loc hj hnorm₁ hnorm₂ hloc Δ hΔ hdeg n hn T hT
        S F O hs_le hO r hr ms hms
  -- Expand `(T^r / r!) • iterCommPow H_eff r O` as a sum over tuples `ms : Fin r → Finset.Icc 1 n`.
  have hexpand_Heff : ∀ r : ℕ,
      (T ^ r / ((r ! : ℕ) : ℝ)) • iterCommPow H_eff r O =
        ∑ ms ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
          (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
            (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O := by
    intro r
    have hcore : ∀ (r : ℕ) (Z : 𝓐),
        iterCommPow H_eff r Z =
          ∑ ms ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
            (T ^ (∑ j : Fin r, (ms j - 1))) •
              (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm Z := by
      intro r
      induction r with
      | zero =>
          intro Z
          have hpi : Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 n) = {Fin.elim0} := by
            ext f
            simp only [Fintype.mem_piFinset, Finset.mem_singleton]
            exact ⟨fun _ => Subsingleton.elim f Fin.elim0, fun _ j => Fin.elim0 j⟩
          rw [hpi, Finset.sum_singleton]
          simp [iterCommPow]
      | succ r ihr =>
          intro Z
          rw [iterCommPow, ihr Z]
          dsimp [H_eff, localEffectiveHamiltonian]
          rw [comm_finset_sum_left_local]
          simp_rw [comm_smul_left_local, comm_finset_sum_right_local, comm_smul_right_local,
            Finset.smul_sum, smul_smul, ← pow_add]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
          · rintro ⟨m, ms⟩ hp
            rw [Finset.mem_product, Fintype.mem_piFinset] at hp
            rw [Fintype.mem_piFinset]
            intro j
            refine Fin.cases hp.1 (fun i => hp.2 i) j
          · rintro ⟨m₁, ms₁⟩ _ ⟨m₂, ms₂⟩ _ heq
            have h0 := congrFun heq 0
            simp only [Fin.cons_zero] at h0
            have htail : ms₁ = ms₂ := by
              ext i; have hi := congrFun heq i.succ; simpa only [Fin.cons_succ] using hi
            exact Prod.ext h0 htail
          · intro f hf
            rw [Fintype.mem_piFinset] at hf
            refine ⟨(f 0, fun i => f i.succ),
              Finset.mem_product.mpr ⟨hf 0, Fintype.mem_piFinset.mpr fun i => hf i.succ⟩, ?_⟩
            ext j; refine Fin.cases rfl (fun _ => rfl) j
          · rintro ⟨m, ms⟩ _
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, List.ofFn_succ, List.foldr_cons]
            rfl
    rw [hcore r O, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ms hms => ?_
    rw [Fintype.mem_piFinset] at hms
    rw [smul_smul]
    congr 1
    have hsum_add : r + ∑ j : Fin r, (ms j - 1) = ∑ j : Fin r, ms j := by
      have h1 : ∑ j : Fin r, (1 + (ms j - 1)) = ∑ j : Fin r, ms j :=
        Finset.sum_congr rfl fun j _ => by
          have := (Finset.mem_Icc.mp (hms j)).1; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h1
      exact h1
    rw [div_mul_eq_mul_div, ← pow_add, hsum_add]
  -- Piece 2: `‖heisenbergEvol H_eff T O - ∑_{r=0}^n (T^r/r!) ad(H_eff)^r O‖ ≤ s₀ ‖O‖ (1/2)^{n+1}`.
  have hPiece2 :
      ‖heisenbergEvol H_eff T O -
          ∑ r ∈ Finset.range (n + 1), (T ^ r / ((r ! : ℕ) : ℝ)) • iterCommPow H_eff r O‖ ≤
        (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) := by
    have htay := heisenbergEvol_taylor_remainder H_eff hiso_eff n O T hT
    have hnorm_rem :
        (T ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) * ‖iterCommPow H_eff (n + 1) O‖ ≤
          (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) := by
      have hsc_norm :
          (T ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) * ‖iterCommPow H_eff (n + 1) O‖ =
            ‖(T ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) • iterCommPow H_eff (n + 1) O‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hsc_norm, hexpand_Heff (n + 1)]
      have hterm : ∀ ms ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc 1 n),
          ‖(T ^ (∑ j : Fin (n + 1), ms j) / (((n + 1)! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin (n + 1) => Ω (ms j)).foldr comm O‖ ≤
            (s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ (n + 1) * x ^ (∑ j : Fin (n + 1), ms j) := by
        intro ms hms
        rw [Fintype.mem_piFinset] at hms
        have h1 : ‖(T ^ (∑ j : Fin (n + 1), ms j) / (((n + 1)! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin (n + 1) => Ω (ms j)).foldr comm O‖ ≤
            (T ^ (∑ j : Fin (n + 1), ms j) / (((n + 1)! : ℕ) : ℝ)) *
              ‖(List.ofFn fun j : Fin (n + 1) => Ω (ms j)).foldr comm O‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact le_trans h1 (htuple_bound (n + 1) (Nat.succ_pos n) ms fun j => Finset.mem_Icc.mp (hms j))
      have hsum_pow :
          ∑ ms ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc 1 n),
            x ^ (∑ j : Fin (n + 1), ms j) = (∑ m ∈ Finset.Icc 1 n, x ^ m) ^ (n + 1) := by
        simp_rw [← Finset.prod_pow_eq_pow_sum]
        rw [Finset.sum_pow']
      have hgeom : 2 * ∑ m ∈ Finset.Icc 1 n, x ^ m ≤ (2 : ℝ)⁻¹ := by
        have h1 := geom_sum_le_of_le_inv hx_nn (by linarith) n
        have h2 : x / (1 - x) ≤ (1 / 16 : ℝ) / (1 - 1 / 16) := by
          have hd1 : (0 : ℝ) < 1 - x := by linarith
          have hd2 : (0 : ℝ) < 1 - (1 / 16 : ℝ) := by norm_num
          rw [div_le_div_iff₀ hd1 hd2]; linarith
        linarith
      calc
        ‖∑ ms ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc 1 n),
            (T ^ (∑ j : Fin (n + 1), ms j) / (((n + 1)! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin (n + 1) => Ω (ms j)).foldr comm O‖
            ≤ ∑ ms ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc 1 n),
                ‖(T ^ (∑ j : Fin (n + 1), ms j) / (((n + 1)! : ℕ) : ℝ)) •
                  (List.ofFn fun j : Fin (n + 1) => Ω (ms j)).foldr comm O‖ := norm_sum_le _ _
        _ ≤ ∑ ms ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc 1 n),
              ((s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ (n + 1) * x ^ (∑ j : Fin (n + 1), ms j)) :=
              Finset.sum_le_sum hterm
        _ = (s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ (n + 1) *
              ∑ ms ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc 1 n),
                x ^ (∑ j : Fin (n + 1), ms j) := by rw [← Finset.mul_sum]
        _ = (s₀ : ℝ) * ‖O‖ * (2 * ∑ m ∈ Finset.Icc 1 n, x ^ m) ^ (n + 1) := by
              rw [hsum_pow, mul_assoc, ← mul_pow]
        _ ≤ (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hgeom (n + 1)) (by positivity)
    exact le_trans htay hnorm_rem
  -- Piece 3: `‖∑_{r=0}^n (T^r/r!) ad(H_eff)^r O - P_n‖ ≤ s₀ ‖O‖ (1/2)^{n+1}`.
  have hPiece3 :
      ‖(∑ r ∈ Finset.range (n + 1), (T ^ r / ((r ! : ℕ) : ℝ)) • iterCommPow H_eff r O) - P_n‖ ≤
        (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) := by
    let Ωt : ℕ → Module.End ℝ 𝓐 := fun m => if m ≤ n then adMap (Ω m) else 0
    have hpow_tuple : ∀ (r M : ℕ),
        (seriesPow Ωt r M) O =
          ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
              (fun ms => ∑ j : Fin r, ms j = M),
            (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O := by
      intro r
      induction r with
      | zero =>
          intro M
          have hpi : Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 n) = {Fin.elim0} := by
            ext f
            simp only [Fintype.mem_piFinset, Finset.mem_singleton]
            exact ⟨fun _ => Subsingleton.elim f Fin.elim0, fun _ j => Fin.elim0 j⟩
          rw [hpi]
          cases M with
          | zero => simp [seriesPow, seriesOne]
          | succ m => simp [seriesPow, seriesOne]
      | succ r ihr =>
          intro M
          rw [seriesPow_succ_left, seriesMul]
          simp only [LinearMap.sum_apply, Module.End.mul_apply, ihr, map_sum]
          have hΩt0 : Ωt 0 = 0 := by simp [Ωt, Ω, magnusLieCoeff, adMap_zero]
          have hfilt_i :
              ∑ i ∈ Finset.range (M + 1),
                ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                    (fun ms => ∑ j : Fin r, ms j = M - i),
                  (Ωt i) ((List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O) =
              ∑ i ∈ (Finset.Icc 1 n).filter (fun i => i ≤ M),
                ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                    (fun ms => ∑ j : Fin r, ms j = M - i),
                  comm (Ω i) ((List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O) := by
            have hsub_r : (Finset.Icc 1 n).filter (fun i => i ≤ M) ⊆ Finset.range (M + 1) := by
              intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr (by omega)
            calc
              ∑ i ∈ Finset.range (M + 1),
                  ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                      (fun ms => ∑ j : Fin r, ms j = M - i),
                    (Ωt i) ((List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O)
                  = ∑ i ∈ (Finset.Icc 1 n).filter (fun i => i ≤ M),
                      ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                          (fun ms => ∑ j : Fin r, ms j = M - i),
                        (Ωt i) ((List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O) := by
                    symm
                    refine Finset.sum_subset hsub_r ?_
                    intro i hi hnot
                    rw [Finset.mem_range] at hi
                    rw [Finset.mem_filter, Finset.mem_Icc] at hnot
                    have hzero : Ωt i = 0 := by
                      by_cases hi0 : i = 0
                      · rw [hi0, hΩt0]
                      · have hgt : ¬ i ≤ n := by omega
                        simp [Ωt, hgt]
                    simp [hzero]
              _ = ∑ i ∈ (Finset.Icc 1 n).filter (fun i => i ≤ M),
                    ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                        (fun ms => ∑ j : Fin r, ms j = M - i),
                      comm (Ω i) ((List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O) := by
                    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun ms _ => ?_
                    have hle : i ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
                    simp only [Ωt, hle, ↓reduceIte, adMap, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hfilt_i, Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
          · rintro ⟨i, ms⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
              Fintype.mem_piFinset] at hp
            simp only [Finset.mem_filter, Fintype.mem_piFinset]
            refine ⟨fun j => Fin.cases (Finset.mem_Icc.mpr hp.1.1)
              (fun k => Finset.mem_Icc.mpr (hp.2.1 k)) j, ?_⟩
            rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · rintro ⟨i₁, ms₁⟩ _ ⟨i₂, ms₂⟩ _ heq
            have h0 := congrFun heq 0; simp only [Fin.cons_zero] at h0
            have htail : ms₁ = ms₂ := by
              ext k; have hk := congrFun heq k.succ; simpa only [Fin.cons_succ] using hk
            cases h0; cases htail; rfl
          · intro f hf
            simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
            have hf0 := Finset.mem_Icc.mp (hf.1 0)
            have hsum_f : f 0 + ∑ k : Fin r, f k.succ = M := by
              have := hf.2; rwa [Fin.sum_univ_succ] at this
            refine ⟨⟨f 0, fun k => f k.succ⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Fintype.mem_piFinset]
              exact ⟨⟨hf0, by omega⟩, ⟨fun k => Finset.mem_Icc.mp (hf.1 k.succ), by omega⟩⟩
            · ext j; refine Fin.cases rfl (fun _ => rfl) j
          · rintro ⟨i, ms⟩ _
            simp only [List.ofFn_succ, List.foldr_cons, Fin.cons_zero, Fin.cons_succ]
    -- Rewrite `P_n` via `truncated_bch_heisenberg_matching` and subtract from `∑_{r=0}^n ...`.
    have hP_eq :
        P_n = ∑ r ∈ Finset.range (n + 1),
          ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
              (fun ms => ∑ j : Fin r, ms j ≤ n),
            (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O := by
      have hbch := truncated_bch_heisenberg_matching H₁ H₂ O n T
      dsimp [P_n]
      rw [hbch]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrew : ∀ M ∈ Finset.range (n + 1),
          (T ^ M * ((r ! : ℕ) : ℝ)⁻¹) • (seriesPow Ωt r M) O =
            ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                (fun ms => ∑ j : Fin r, ms j = M),
              (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
                (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O := by
        intro M _
        rw [hpow_tuple r M, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ms hms => ?_
        have hM := (Finset.mem_filter.mp hms).2
        rw [hM, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hrew]
      have hmaps : ∀ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
          (fun ms => ∑ j : Fin r, ms j ≤ n), (∑ j : Fin r, ms j) ∈ Finset.range (n + 1) := by
        intro ms hms; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hms).2)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun M hM => ?_
      have hMn : M ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      congr 1
      ext ms
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    have hdiff_tail :
        (∑ r ∈ Finset.range (n + 1), (T ^ r / ((r ! : ℕ) : ℝ)) • iterCommPow H_eff r O) - P_n =
          ∑ r ∈ Finset.Icc 1 n,
            ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                (fun ms => n + 1 ≤ ∑ j : Fin r, ms j),
              (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
                (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O := by
      simp_rw [hexpand_Heff]
      rw [hP_eq, ← Finset.sum_sub_distrib]
      have hsplit_r : ∀ r ∈ Finset.range (n + 1),
          (∑ ms ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
            (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O) -
          (∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
              (fun ms => ∑ j : Fin r, ms j ≤ n),
            (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O) =
          ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
              (fun ms => n + 1 ≤ ∑ j : Fin r, ms j),
            (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O := by
        intro r _
        have hpart := (Finset.sum_filter_add_sum_filter_not
          (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n))
          (fun ms => ∑ j : Fin r, ms j ≤ n)
          (fun ms => (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
            (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O)).symm
        rw [hpart, add_sub_cancel_left]
        congr 1; ext ms; simp only [Finset.mem_filter, not_le]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [Finset.sum_congr rfl hsplit_r]
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have h0 :
          ((Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 n)).filter
            (fun ms => n + 1 ≤ ∑ j : Fin 0, ms j)) = ∅ := by
        ext ms; simp
      rw [h0, Finset.sum_empty, zero_add]
    rw [hdiff_tail]
    -- Apply `x^M ≤ (1/2)^{n+1} * (2 x)^M` for every `M ≥ n + 1`.
    have hper_r : ∀ r ∈ Finset.Icc 1 n,
        ‖∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
            (fun ms => n + 1 ≤ ∑ j : Fin r, ms j),
          (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
            (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O‖ ≤
        (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) * ((2 : ℝ)⁻¹) ^ r := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hterm : ∀ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
          (fun ms => n + 1 ≤ ∑ j : Fin r, ms j),
          ‖(T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
            (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O‖ ≤
          (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) * (2 : ℝ) ^ r *
            (2 * x) ^ (∑ j : Fin r, ms j) := by
        intro ms hms
        obtain ⟨hms_pi, hM_ge⟩ := Finset.mem_filter.mp hms
        rw [Fintype.mem_piFinset] at hms_pi
        have h1 : ‖(T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O‖ ≤
            (s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ r * x ^ (∑ j : Fin r, ms j) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact htuple_bound r hr1 ms fun j => Finset.mem_Icc.mp (hms_pi j)
        have hx_split : x ^ (∑ j : Fin r, ms j) ≤
            ((2 : ℝ)⁻¹) ^ (n + 1) * (2 * x) ^ (∑ j : Fin r, ms j) := by
          have heq : x ^ (∑ j : Fin r, ms j) =
              ((2 : ℝ)⁻¹) ^ (∑ j : Fin r, ms j) * (2 * x) ^ (∑ j : Fin r, ms j) := by
            rw [← mul_pow]; congr 1; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by positivity) (by norm_num) hM_ge) (by positivity)
        calc
          ‖(T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O‖
              ≤ (s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ r * x ^ (∑ j : Fin r, ms j) := h1
          _ ≤ (s₀ : ℝ) * ‖O‖ * (2 : ℝ) ^ r *
                (((2 : ℝ)⁻¹) ^ (n + 1) * (2 * x) ^ (∑ j : Fin r, ms j)) :=
                mul_le_mul_of_nonneg_left hx_split (by positivity)
          _ = (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) * (2 : ℝ) ^ r *
                (2 * x) ^ (∑ j : Fin r, ms j) := by ring
      have hdrop :
          ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
              (fun ms => n + 1 ≤ ∑ j : Fin r, ms j), (2 * x) ^ (∑ j : Fin r, ms j) ≤
          ∑ ms ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
            (2 * x) ^ (∑ j : Fin r, ms j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have hsum_pow :
          ∑ ms ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
            (2 * x) ^ (∑ j : Fin r, ms j) = (∑ m ∈ Finset.Icc 1 n, (2 * x) ^ m) ^ r := by
        simp_rw [← Finset.prod_pow_eq_pow_sum]
        rw [Finset.sum_pow']
      have hgeom : 2 * ∑ m ∈ Finset.Icc 1 n, (2 * x) ^ m ≤ (2 : ℝ)⁻¹ := by
        have h1 := geom_sum_le_of_le_inv (by positivity : 0 ≤ 2 * x) (by linarith) n
        have h2 : (2 * x) / (1 - 2 * x) ≤ (1 / 8 : ℝ) / (1 - 1 / 8) := by
          have hd1 : (0 : ℝ) < 1 - 2 * x := by linarith
          have hd2 : (0 : ℝ) < 1 - (1 / 8 : ℝ) := by norm_num
          rw [div_le_div_iff₀ hd1 hd2]; linarith
        linarith
      have hC_nn : 0 ≤ (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (pow_nonneg (by norm_num) _)
      have h2x_sum_nn : 0 ≤ 2 * ∑ m ∈ Finset.Icc 1 n, (2 * x) ^ m :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => pow_nonneg (mul_nonneg (by norm_num) hx_nn) _)
      calc
        ‖∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
            (fun ms => n + 1 ≤ ∑ j : Fin r, ms j),
            (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O‖
            ≤ ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                (fun ms => n + 1 ≤ ∑ j : Fin r, ms j),
                ((s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) * (2 : ℝ) ^ r *
                  (2 * x) ^ (∑ j : Fin r, ms j)) :=
              le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
        _ = (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) * (2 : ℝ) ^ r *
              ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                (fun ms => n + 1 ≤ ∑ j : Fin r, ms j), (2 * x) ^ (∑ j : Fin r, ms j) := by
              rw [← Finset.mul_sum]
        _ ≤ (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) * (2 : ℝ) ^ r *
              (∑ m ∈ Finset.Icc 1 n, (2 * x) ^ m) ^ r := by
              rw [← hsum_pow]
              exact mul_le_mul_of_nonneg_left hdrop (mul_nonneg hC_nn (pow_nonneg (by norm_num) _))
        _ = (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) *
              (2 * ∑ m ∈ Finset.Icc 1 n, (2 * x) ^ m) ^ r := by
              rw [mul_assoc ((s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1)), ← mul_pow]
        _ ≤ (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) * ((2 : ℝ)⁻¹) ^ r :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2x_sum_nn hgeom r) hC_nn
    have hsum_half_Icc : ∑ r ∈ Finset.Icc 1 n, ((2 : ℝ)⁻¹) ^ r ≤ 1 := by
      have heq : ∑ r ∈ Finset.Icc 1 n, ((2 : ℝ)⁻¹) ^ r =
          ∑ k ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ (k + 1) := by
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
        · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
        · intro r hr; rw [Finset.mem_Icc] at hr; congr 1; omega
      rw [heq]
      exact sum_half_pow_le_one n
    calc
      ‖∑ r ∈ Finset.Icc 1 n,
          ∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
              (fun ms => n + 1 ≤ ∑ j : Fin r, ms j),
            (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
              (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O‖
          ≤ ∑ r ∈ Finset.Icc 1 n,
              ‖∑ ms ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                  (fun ms => n + 1 ≤ ∑ j : Fin r, ms j),
                (T ^ (∑ j : Fin r, ms j) / ((r ! : ℕ) : ℝ)) •
                  (List.ofFn fun j : Fin r => Ω (ms j)).foldr comm O‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 n,
            ((s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) * ((2 : ℝ)⁻¹) ^ r) :=
            Finset.sum_le_sum hper_r
      _ = (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) * ∑ r ∈ Finset.Icc 1 n, ((2 : ℝ)⁻¹) ^ r := by
            rw [← Finset.mul_sum]
      _ ≤ (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) * 1 :=
            mul_le_mul_of_nonneg_left hsum_half_Icc (by positivity)
      _ = (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) := mul_one _
  -- Combine Pieces 1, 2, 3 via triangle inequality.
  let Q_n : 𝓐 :=
    ∑ r ∈ Finset.range (n + 1), (T ^ r / ((r ! : ℕ) : ℝ)) • iterCommPow H_eff r O
  have htri :
      floquetCycleHeisenberg H₁ H₂ T O - heisenbergEvol H_eff T O =
        (floquetCycleHeisenberg H₁ H₂ T O - P_n) - (Q_n - P_n) -
          (heisenbergEvol H_eff T O - Q_n) := by abel
  calc
    ‖floquetCycleHeisenberg H₁ H₂ T O - heisenbergEvol H_eff T O‖
        = ‖(floquetCycleHeisenberg H₁ H₂ T O - P_n) - (Q_n - P_n) -
            (heisenbergEvol H_eff T O - Q_n)‖ := by rw [htri]
    _ ≤ ‖(floquetCycleHeisenberg H₁ H₂ T O - P_n) - (Q_n - P_n)‖ +
          ‖heisenbergEvol H_eff T O - Q_n‖ := norm_sub_le _ _
    _ ≤ ‖floquetCycleHeisenberg H₁ H₂ T O - P_n‖ + ‖Q_n - P_n‖ +
          ‖heisenbergEvol H_eff T O - Q_n‖ := by linarith [norm_sub_le (floquetCycleHeisenberg H₁ H₂ T O - P_n) (Q_n - P_n)]
    _ ≤ (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) +
          (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) +
          (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ (n + 1) := by linarith [hPiece1, hPiece2, hPiece3]
    _ = (3 / 2 : ℝ) * (s₀ : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ n := by rw [pow_succ]; ring

private theorem floquet_iterate_sub_le {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐]
    (H₁ H₂ : 𝓐) (T : ℝ)
    (hiso₁ : ∀ (s : ℝ) (Z : 𝓐), ‖heisenbergEvol H₁ s Z‖ ≤ ‖Z‖)
    (hiso₂ : ∀ (s : ℝ) (Z : 𝓐), ‖heisenbergEvol H₂ s Z‖ ≤ ‖Z‖)
    (O : 𝓐) :
    ∀ N : ℕ,
      ‖(floquetCycleHeisenberg H₁ H₂ T)^[N] O - O‖ ≤
        (N : ℝ) * ‖floquetCycleHeisenberg H₁ H₂ T O - O‖
  | 0 => by simp
  | N + 1 => by
      have hphi_sub : ∀ Z₁ Z₂ : 𝓐,
          floquetCycleHeisenberg H₁ H₂ T Z₁ - floquetCycleHeisenberg H₁ H₂ T Z₂ =
            floquetCycleHeisenberg H₁ H₂ T (Z₁ - Z₂) := by
        intro Z₁ Z₂; simp [floquetCycleHeisenberg, heisenbergEvol, mul_sub, sub_mul]
      have hphi_iso : ∀ Z : 𝓐, ‖floquetCycleHeisenberg H₁ H₂ T Z‖ ≤ ‖Z‖ := fun Z =>
        le_trans (hiso₁ (T / 2) _) (hiso₂ (T / 2) Z)
      rw [Function.iterate_succ_apply']
      have hsplit :
          floquetCycleHeisenberg H₁ H₂ T ((floquetCycleHeisenberg H₁ H₂ T)^[N] O) - O =
            (floquetCycleHeisenberg H₁ H₂ T ((floquetCycleHeisenberg H₁ H₂ T)^[N] O) -
              floquetCycleHeisenberg H₁ H₂ T O) +
            (floquetCycleHeisenberg H₁ H₂ T O - O) := by abel
      rw [hsplit]
      calc
        ‖(floquetCycleHeisenberg H₁ H₂ T ((floquetCycleHeisenberg H₁ H₂ T)^[N] O) -
              floquetCycleHeisenberg H₁ H₂ T O) +
            (floquetCycleHeisenberg H₁ H₂ T O - O)‖
            ≤ ‖floquetCycleHeisenberg H₁ H₂ T ((floquetCycleHeisenberg H₁ H₂ T)^[N] O - O)‖ +
                ‖floquetCycleHeisenberg H₁ H₂ T O - O‖ := by
              rw [hphi_sub]; exact norm_add_le _ _
        _ ≤ ‖(floquetCycleHeisenberg H₁ H₂ T)^[N] O - O‖ +
              ‖floquetCycleHeisenberg H₁ H₂ T O - O‖ :=
              add_le_add (hphi_iso _) le_rfl
        _ ≤ (N : ℝ) * ‖floquetCycleHeisenberg H₁ H₂ T O - O‖ +
              ‖floquetCycleHeisenberg H₁ H₂ T O - O‖ :=
              add_le_add (floquet_iterate_sub_le H₁ H₂ T hiso₁ hiso₂ O N) le_rfl
        _ = ((N + 1 : ℕ) : ℝ) * ‖floquetCycleHeisenberg H₁ H₂ T O - O‖ := by push_cast; ring

end FloquetPrethermalHelpers

/--
**Theorem 2 (`thm_local_extensive_norm_adhh_floquet_prethermalization`).**
Let `H₁ = ∑_{e ∈ E} h₁ e` and `H₂ = ∑_{e ∈ E} h₂ e` be a two-step periodic many-body Floquet
drive on ANY finite interaction graph `(V, E, supp)` of overlap degree `≤ Δ` (`Δ ≥ 1`) with local
interaction strengths `‖h₁ e‖, ‖h₂ e‖ ≤ j_loc` and **arbitrary total system volume `|E|`** (without
assuming `‖H₁‖, ‖H₂‖ = O(1)` or `|E| * j_loc ≪ ω`). Then:
1. **Exact Local Commutator-Tree Growth Bound (Volume-Independent)**: For any `m`-fold nested
   commutator sequence `a : List Bool` and any local observable `O` supported on `S`:
   - Rising-factorial bound `‖iterAd H₁ H₂ a O‖ ≤ (∏_{k=0}^{m-1} (|S| + k)) (2 Δ j_loc)^m ‖O‖`,
   - Single-site bound (`|S| = 1`): `‖iterAd H₁ H₂ a O‖ ≤ m! (2 Δ j_loc)^m ‖O‖`,
   - General `|S| ≥ 1` bound: `‖iterAd H₁ H₂ a O‖ ≤ 2^{|S|-1} m! (4 Δ j_loc)^m ‖O‖`.
2. **System-Size-Independent Optimal Truncation & Local Prethermal Quasi-Conservation**:
   For driving frequency `ω > 0`, period `T = 2π / ω`, and truncation order `n_* ≥ 1` satisfying
   `20 n_* Δ j_loc T ≤ 1/16` (in particular, explicitly satisfied by
   `n_* = ⌊ω / (640 π Δ j_loc)⌋` whenever `ω ≥ 640 π Δ j_loc > 0`):
   - For EVERY local observable `O` supported on `S` (`S.card ≤ n_*`):
     - One-cycle stroboscopic accuracy `‖Φ_T(O) - τ_T^{H_eff^{(n_*)}}(O)‖ ≤ (3/2) |S| ‖O‖ 2^{-n_*}`,
     - `N_cycles`-cycle quasi-conservation
       `‖Φ_T^{[N_cycles]}(O) - O‖ ≤ (3/2) |S| ‖O‖ N_cycles 2^{-n_*} + N_cycles T ‖[H_eff^{(n_*)}, O]‖`
       (reducing to `(3/2) |S| ‖O‖ N_cycles 2^{-n_*}` whenever `[H_eff^{(n_*)}, O] = 0`).
3. **System-Size-Independent Extensive Effective-Energy Heating Density Bound**:
   For the truncated effective Hamiltonian `H_eff^{(n_*)}` itself (whose total norm scales with
   `|E|`), over `N_cycles` Floquet cycles:
   `‖Φ_T^{[N_cycles]}(H_eff^{(n_*)}) - H_eff^{(n_*)}‖ ≤ 32 |E| Δ j_loc N_cycles 2^{-n_*}`,
   so the absorbed effective energy per interaction edge is bounded by
   `32 Δ j_loc N_cycles 2^{-n_*}`, completely independent of `|E|` even when `|E| j_loc ≫ ω`.
-/
theorem thm_local_extensive_norm_adhh_floquet_prethermalization
    {V E 𝓐 : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    [NormedRing 𝓐] [NormedAlgebra ℝ 𝓐] [CompleteSpace 𝓐]
    (supp : E → Finset V) (h₁ h₂ : E → 𝓐)
    (j_loc : ℝ) (hj : 0 ≤ j_loc)
    (hnorm₁ : ∀ e : E, ‖h₁ e‖ ≤ j_loc) (hnorm₂ : ∀ e : E, ‖h₂ e‖ ≤ j_loc)
    (hloc : ∀ e₁ e₂ : E, Disjoint (supp e₁) (supp e₂) →
      comm (h₁ e₁) (h₁ e₂) = 0 ∧ comm (h₁ e₁) (h₂ e₂) = 0 ∧
      comm (h₂ e₁) (h₁ e₂) = 0 ∧ comm (h₂ e₁) (h₂ e₂) = 0)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ e : E, (overlapNeighbors supp e).card ≤ Δ) :
    -- (1) Exact volume-independent local commutator-tree growth bounds
    (∀ (S : Finset V) (O : 𝓐),
      (∀ e : E, Disjoint (supp e) S → comm (h₁ e) O = 0 ∧ comm (h₂ e) O = 0) →
      ∀ (a : List Bool),
        ‖iterAd (∑ e : E, h₁ e) (∑ e : E, h₂ e) a O‖ ≤
          (∏ k ∈ Finset.range a.length, ((S.card + k : ℕ) : ℝ)) *
            (2 * (Δ : ℝ) * j_loc) ^ a.length * ‖O‖ ∧
        (S.card = 1 →
          ‖iterAd (∑ e : E, h₁ e) (∑ e : E, h₂ e) a O‖ ≤
            ((a.length ! : ℕ) : ℝ) * (2 * (Δ : ℝ) * j_loc) ^ a.length * ‖O‖) ∧
        (1 ≤ S.card →
          ‖iterAd (∑ e : E, h₁ e) (∑ e : E, h₂ e) a O‖ ≤
            (2 : ℝ) ^ (S.card - 1) * ((a.length ! : ℕ) : ℝ) *
              (4 * (Δ : ℝ) * j_loc) ^ a.length * ‖O‖)) ∧
    -- (2) Explicit optimal truncation order witness `n_* = ⌊ω / (640 π Δ j_loc)⌋`
    (∀ (ω : ℝ), 0 < j_loc → 640 * Real.pi * (Δ : ℝ) * j_loc ≤ ω →
      let n_star : ℕ := Nat.floor (ω / (640 * Real.pi * (Δ : ℝ) * j_loc))
      let T : ℝ := 2 * Real.pi / ω
      1 ≤ n_star ∧ 0 ≤ T ∧ 20 * (n_star : ℝ) * (Δ : ℝ) * j_loc * T ≤ 1 / 16) ∧
    -- (3) System-size-independent prethermal accuracy, local quasi-conservation & heating density
    (∀ (ω : ℝ), 0 < ω →
      let T : ℝ := 2 * Real.pi / ω
      ∀ (n_star : ℕ), 1 ≤ n_star → 20 * (n_star : ℝ) * (Δ : ℝ) * j_loc * T ≤ 1 / 16 →
      (∀ (s : ℝ) (Z : 𝓐), ‖heisenbergEvol (∑ e : E, h₁ e) s Z‖ ≤ ‖Z‖) →
      (∀ (s : ℝ) (Z : 𝓐), ‖heisenbergEvol (∑ e : E, h₂ e) s Z‖ ≤ ‖Z‖) →
      (∀ (s : ℝ) (Z : 𝓐),
        ‖heisenbergEvol (localEffectiveHamiltonian (∑ e : E, h₁ e) (∑ e : E, h₂ e) n_star T) s Z‖ ≤
          ‖Z‖) →
      (∀ (S : Finset V) (O : 𝓐), S.card ≤ n_star →
        (∀ e : E, Disjoint (supp e) S → comm (h₁ e) O = 0 ∧ comm (h₂ e) O = 0) →
        ‖floquetCycleHeisenberg (∑ e : E, h₁ e) (∑ e : E, h₂ e) T O -
            heisenbergEvol (localEffectiveHamiltonian (∑ e : E, h₁ e) (∑ e : E, h₂ e) n_star T) T O‖ ≤
          (3 / 2 : ℝ) * (S.card : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ n_star ∧
        ∀ (N_cycles : ℕ),
          ‖(floquetCycleHeisenberg (∑ e : E, h₁ e) (∑ e : E, h₂ e) T)^[N_cycles] O - O‖ ≤
            (3 / 2 : ℝ) * (S.card : ℝ) * ‖O‖ * (N_cycles : ℝ) * ((2 : ℝ)⁻¹) ^ n_star +
              (N_cycles : ℝ) * T *
                ‖comm (localEffectiveHamiltonian (∑ e : E, h₁ e) (∑ e : E, h₂ e) n_star T) O‖) ∧
      (∀ (N_cycles : ℕ),
        ‖(floquetCycleHeisenberg (∑ e : E, h₁ e) (∑ e : E, h₂ e) T)^[N_cycles]
            (localEffectiveHamiltonian (∑ e : E, h₁ e) (∑ e : E, h₂ e) n_star T) -
          localEffectiveHamiltonian (∑ e : E, h₁ e) (∑ e : E, h₂ e) n_star T‖ ≤
          32 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * (N_cycles : ℝ) * ((2 : ℝ)⁻¹) ^ n_star)) := by
  let H₁ : 𝓐 := ∑ e : E, h₁ e
  let H₂ : 𝓐 := ∑ e : E, h₂ e
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Exact local commutator-tree growth bounds
    intro S O hO a
    have hbase := iterAd_norm_le_ascPoch supp h₁ h₂ j_loc hj hnorm₁ hnorm₂ hloc Δ hdeg a S ∅ O
      (fun e hS _ => hO e hS)
    simp only [Finset.card_empty, Nat.add_zero] at hbase
    refine ⟨hbase, ?_, ?_⟩
    · intro hS1
      have hprod_fac :
          (∏ k ∈ Finset.range a.length, ((S.card + k : ℕ) : ℝ)) = ((a.length ! : ℕ) : ℝ) := by
        rw [hS1]
        have hnat := prod_ascPoch_eq_factorial_mul_choose 1 le_rfl a.length
        simp only [Nat.add_sub_cancel_left, Nat.choose_self, mul_one] at hnat
        exact_mod_cast hnat
      rwa [hprod_fac] at hbase
    · intro hS_pos
      have hprod_le :
          (∏ k ∈ Finset.range a.length, ((S.card + k : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (S.card - 1) * ((a.length ! : ℕ) : ℝ) * (2 : ℝ) ^ a.length := by
        have hnat : ∏ k ∈ Finset.range a.length, (S.card + k) ≤
            2 ^ (S.card - 1) * a.length ! * 2 ^ a.length := by
          rw [prod_ascPoch_eq_factorial_mul_choose S.card hS_pos a.length]
          have hch := nat_choose_le_two_pow (S.card + a.length - 1) a.length
          have hexp : S.card + a.length - 1 = (S.card - 1) + a.length := by omega
          conv_rhs at hch => rw [hexp, pow_add]
          calc
            a.length ! * Nat.choose (S.card + a.length - 1) a.length
                ≤ a.length ! * (2 ^ (S.card - 1) * 2 ^ a.length) := Nat.mul_le_mul_left _ hch
            _ = 2 ^ (S.card - 1) * a.length ! * 2 ^ a.length := by ring
        exact_mod_cast hnat
      calc
        ‖iterAd H₁ H₂ a O‖
            ≤ (∏ k ∈ Finset.range a.length, ((S.card + k : ℕ) : ℝ)) *
                (2 * (Δ : ℝ) * j_loc) ^ a.length * ‖O‖ := hbase
        _ ≤ ((2 : ℝ) ^ (S.card - 1) * ((a.length ! : ℕ) : ℝ) * (2 : ℝ) ^ a.length) *
              (2 * (Δ : ℝ) * j_loc) ^ a.length * ‖O‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hprod_le (by positivity)) (norm_nonneg O)
        _ = (2 : ℝ) ^ (S.card - 1) * ((a.length ! : ℕ) : ℝ) *
              ((2 : ℝ) ^ a.length * (2 * (Δ : ℝ) * j_loc) ^ a.length) * ‖O‖ := by ring
        _ = (2 : ℝ) ^ (S.card - 1) * ((a.length ! : ℕ) : ℝ) *
              (4 * (Δ : ℝ) * j_loc) ^ a.length * ‖O‖ := by
              rw [← mul_pow]; congr 2; ring
  · -- Part (2): Explicit optimal truncation witness
    intro ω hj_pos hω
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hΔ)
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hden_pos : 0 < 640 * Real.pi * (Δ : ℝ) * j_loc := by positivity
    have hω_pos : 0 < ω := lt_of_lt_of_le hden_pos hω
    have hq_ge : (1 : ℝ) ≤ ω / (640 * Real.pi * (Δ : ℝ) * j_loc) :=
      (one_le_div hden_pos).mpr hω
    have h1 : 1 ≤ Nat.floor (ω / (640 * Real.pi * (Δ : ℝ) * j_loc)) :=
      Nat.le_floor (by simpa using hq_ge)
    have hT_nn : 0 ≤ 2 * Real.pi / ω := by positivity
    have hfl_le : (Nat.floor (ω / (640 * Real.pi * (Δ : ℝ) * j_loc)) : ℝ) ≤
        ω / (640 * Real.pi * (Δ : ℝ) * j_loc) :=
      Nat.floor_le (by positivity)
    have hbound :
        20 * (Nat.floor (ω / (640 * Real.pi * (Δ : ℝ) * j_loc)) : ℝ) *
          (Δ : ℝ) * j_loc * (2 * Real.pi / ω) ≤ 1 / 16 := by
      have hmul :
          20 * (Nat.floor (ω / (640 * Real.pi * (Δ : ℝ) * j_loc)) : ℝ) *
            (Δ : ℝ) * j_loc * (2 * Real.pi / ω) ≤
          20 * (ω / (640 * Real.pi * (Δ : ℝ) * j_loc)) *
            (Δ : ℝ) * j_loc * (2 * Real.pi / ω) := by
        have h20 : 20 * (Nat.floor (ω / (640 * Real.pi * (Δ : ℝ) * j_loc)) : ℝ) ≤
            20 * (ω / (640 * Real.pi * (Δ : ℝ) * j_loc)) :=
          mul_le_mul_of_nonneg_left hfl_le (by norm_num)
        have hrest_nn : 0 ≤ (Δ : ℝ) * j_loc * (2 * Real.pi / ω) := by positivity
        have := mul_le_mul_of_nonneg_right h20 hrest_nn
        linarith
      have heval :
          20 * (ω / (640 * Real.pi * (Δ : ℝ) * j_loc)) *
            (Δ : ℝ) * j_loc * (2 * Real.pi / ω) = 1 / 16 := by
        field_simp [ne_of_gt hω_pos, ne_of_gt hpi_pos, ne_of_gt hΔ_pos, ne_of_gt hj_pos]
        norm_num
      linarith
    exact ⟨h1, hT_nn, hbound⟩
  · -- Part (3): Local stroboscopic matching, `N_cycles` quasi-conservation, and extensive heating density
    intro ω hω
    dsimp only
    set T : ℝ := 2 * Real.pi / ω
    have hT : 0 ≤ T := by dsimp [T]; positivity
    intro n_star hn_star hfreq hiso₁ hiso₂ hiso_eff
    let H_eff : 𝓐 := localEffectiveHamiltonian H₁ H₂ n_star T
    refine ⟨?_, ?_⟩
    · intro S O hS_le hO
      have h1cyc := one_cycle_local_prethermal_error supp h₁ h₂ j_loc hj hnorm₁ hnorm₂ hloc
        Δ hΔ hdeg n_star hn_star T hT hfreq hiso₁ hiso₂ hiso_eff S ∅ O
        (by simpa using hS_le) (fun e hS _ => hO e hS)
      simp only [Finset.card_empty, Nat.add_zero] at h1cyc
      refine ⟨h1cyc, ?_⟩
      intro N_cycles
      have hheff_step : ‖heisenbergEvol H_eff T O - O‖ ≤ T * ‖comm H_eff O‖ := by
        have h0 := heisenbergEvol_taylor_remainder H_eff hiso_eff 0 O T hT
        simpa [iterCommPow] using h0
      have h1_tot : ‖floquetCycleHeisenberg H₁ H₂ T O - O‖ ≤
          (3 / 2 : ℝ) * (S.card : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ n_star + T * ‖comm H_eff O‖ := by
        have hsp : floquetCycleHeisenberg H₁ H₂ T O - O =
            (floquetCycleHeisenberg H₁ H₂ T O - heisenbergEvol H_eff T O) +
              (heisenbergEvol H_eff T O - O) := by abel
        rw [hsp]
        exact le_trans (norm_add_le _ _) (add_le_add h1cyc hheff_step)
      have hit := floquet_iterate_sub_le H₁ H₂ T hiso₁ hiso₂ O N_cycles
      calc
        ‖(floquetCycleHeisenberg H₁ H₂ T)^[N_cycles] O - O‖
            ≤ (N_cycles : ℝ) * ‖floquetCycleHeisenberg H₁ H₂ T O - O‖ := hit
        _ ≤ (N_cycles : ℝ) *
              ((3 / 2 : ℝ) * (S.card : ℝ) * ‖O‖ * ((2 : ℝ)⁻¹) ^ n_star + T * ‖comm H_eff O‖) :=
              mul_le_mul_of_nonneg_left h1_tot (Nat.cast_nonneg _)
        _ = (3 / 2 : ℝ) * (S.card : ℝ) * ‖O‖ * (N_cycles : ℝ) * ((2 : ℝ)⁻¹) ^ n_star +
              (N_cycles : ℝ) * T * ‖comm H_eff O‖ := by ring
    · -- Extensive effective-energy heating density bound
      intro N_cycles
      have hHeff_fixed : heisenbergEvol H_eff T H_eff = H_eff := by
        have hcomm : Commute H_eff (NormedSpace.exp ((-T) • H_eff)) :=
          commute_exp_of_commute ((Commute.refl H_eff).smul_right (-T))
        have hcancel : NormedSpace.exp (T • H_eff) * NormedSpace.exp ((-T) • H_eff) = 1 := by
          rw [neg_smul]; exact exp_mul_exp_neg_local (T • H_eff)
        dsimp [heisenbergEvol]
        rw [mul_assoc, hcomm.eq, ← mul_assoc, hcancel, one_mul]
      -- Bound one-cycle error `‖Φ_T(H_eff) - H_eff‖ = ‖Φ_T(H_eff) - τ_T^{H_eff}(H_eff)‖`.
      have h1cyc_Heff :
          ‖floquetCycleHeisenberg H₁ H₂ T H_eff - H_eff‖ ≤
            32 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star := by
        have hrew0 :
            floquetCycleHeisenberg H₁ H₂ T H_eff - H_eff =
              floquetCycleHeisenberg H₁ H₂ T H_eff - heisenbergEvol H_eff T H_eff := by
          rw [hHeff_fixed]
        rw [hrew0]
        have hlin_diff : ∀ (Z₁ Z₂ : 𝓐),
            (floquetCycleHeisenberg H₁ H₂ T (Z₁ + Z₂) - heisenbergEvol H_eff T (Z₁ + Z₂)) =
              (floquetCycleHeisenberg H₁ H₂ T Z₁ - heisenbergEvol H_eff T Z₁) +
              (floquetCycleHeisenberg H₁ H₂ T Z₂ - heisenbergEvol H_eff T Z₂) := by
          intro Z₁ Z₂
          simp only [floquetCycleHeisenberg, heisenbergEvol, mul_add, add_mul]
          abel
        have hlin_smul : ∀ (r : ℝ) (Z : 𝓐),
            (floquetCycleHeisenberg H₁ H₂ T (r • Z) - heisenbergEvol H_eff T (r • Z)) =
              r • (floquetCycleHeisenberg H₁ H₂ T Z - heisenbergEvol H_eff T Z) := by
          intro r Z
          simp only [floquetCycleHeisenberg, heisenbergEvol, mul_smul_comm, smul_mul_assoc, smul_sub]
        have hlin_zero :
            floquetCycleHeisenberg H₁ H₂ T (0 : 𝓐) - heisenbergEvol H_eff T (0 : 𝓐) = 0 := by
          simp [floquetCycleHeisenberg, heisenbergEvol]
        have hlin_sum : ∀ (s : Finset ℕ) (f : ℕ → 𝓐),
            floquetCycleHeisenberg H₁ H₂ T (∑ i ∈ s, f i) - heisenbergEvol H_eff T (∑ i ∈ s, f i) =
              ∑ i ∈ s, (floquetCycleHeisenberg H₁ H₂ T (f i) - heisenbergEvol H_eff T (f i)) := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simpa using hlin_zero
          | insert a t ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin_diff, ih]
        have hlin_list : ∀ (L : List 𝓐),
            floquetCycleHeisenberg H₁ H₂ T L.sum - heisenbergEvol H_eff T L.sum =
              (L.map fun Z => floquetCycleHeisenberg H₁ H₂ T Z - heisenbergEvol H_eff T Z).sum := by
          intro L
          induction L with
          | nil => simpa using hlin_zero
          | cons a r ih => simp only [List.sum_cons, List.map_cons, hlin_diff, ih]
        -- Bound each order `m ∈ Icc 1 n_star`.
        have hper_m : ∀ m ∈ Finset.Icc 1 n_star,
            ‖(T ^ (m - 1)) •
              (floquetCycleHeisenberg H₁ H₂ T
                  (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m) -
                heisenbergEvol H_eff T
                  (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m))‖ ≤
            30 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star *
              ((1 / 16 : ℝ) ^ (m - 1)) := by
          intro m hm
          obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
          have hcb := hasClusterBound_magnusLieCoeff_exp supp h₁ h₂ j_loc hj hnorm₁ hnorm₂ hloc
            Δ hΔ hdeg m hm1
          obtain ⟨terms, hsum_t, hprop_t, hbd_t⟩ := hcb
          have hnorm_sum_terms :
              (terms.map fun p => ‖p.2‖).sum ≤
                (Fintype.card E : ℝ) * ((((m - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ m) := by
            have hcover : ∀ M : List (Finset E × 𝓐),
                (∀ p ∈ M, p.1.Nonempty) →
                (M.map fun p => ‖p.2‖).sum ≤
                  ∑ e₀ : E, ((M.filter fun p => decide (∃ e ∈ p.1, edgeTouch supp e e₀)).map
                    fun p => ‖p.2‖).sum := by
              intro M hM
              induction M with
              | nil => simp
              | cons a r ih =>
                  simp only [List.map_cons, List.sum_cons]
                  have ih' := ih fun p hp => hM p (List.mem_cons_of_mem a hp)
                  obtain ⟨e_a, he_a⟩ := hM a List.mem_cons_self
                  have hhead :
                      ∑ e₀ : E,
                        (((a :: r).filter fun p => decide (∃ e ∈ p.1, edgeTouch supp e e₀)).map
                          fun p => ‖p.2‖).sum =
                      (∑ e₀ : E, if decide (∃ e ∈ a.1, edgeTouch supp e e₀) then ‖a.2‖ else 0) +
                      ∑ e₀ : E, ((r.filter fun p => decide (∃ e ∈ p.1, edgeTouch supp e e₀)).map
                        fun p => ‖p.2‖).sum := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun e₀ _ => ?_
                    cases hc : decide (∃ e ∈ a.1, edgeTouch supp e e₀) <;>
                      simp [hc]
                  rw [hhead]
                  have hsingle :
                      ‖a.2‖ ≤ ∑ e₀ : E,
                        if decide (∃ e ∈ a.1, edgeTouch supp e e₀) then ‖a.2‖ else 0 := by
                    have hcond : decide (∃ e ∈ a.1, edgeTouch supp e e_a) = true :=
                      decide_eq_true ⟨e_a, he_a, edgeTouch_refl supp e_a⟩
                    have hle := Finset.single_le_sum
                      (f := fun e₀ : E =>
                        if decide (∃ e ∈ a.1, edgeTouch supp e e₀) then ‖a.2‖ else 0)
                      (fun _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
                      (Finset.mem_univ e_a)
                    simpa [hcond] using hle
                  linarith
            calc
              (terms.map fun p => ‖p.2‖).sum
                  ≤ ∑ e₀ : E, ((terms.filter fun p => decide (∃ e ∈ p.1, edgeTouch supp e e₀)).map
                      fun p => ‖p.2‖).sum := hcover terms fun p hp => (hprop_t p hp).1
              _ ≤ ∑ _e₀ : E, ((((m - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ m) :=
                    Finset.sum_le_sum fun e₀ _ => hbd_t e₀
              _ = (Fintype.card E : ℝ) * ((((m - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ m) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
          -- Bound each cluster term `p ∈ terms` with `one_cycle_local_prethermal_error` on `(∅, p.1)`.
          have hterm_err : ∀ p ∈ terms,
              ‖floquetCycleHeisenberg H₁ H₂ T p.2 - heisenbergEvol H_eff T p.2‖ ≤
                (3 / 2 : ℝ) * (m : ℝ) * ‖p.2‖ * ((2 : ℝ)⁻¹) ^ n_star := by
            intro p hp
            have hpp := hprop_t p hp
            have hO_p : ∀ e : E, Disjoint (supp e) (∅ : Finset V) →
                (∀ e' ∈ p.1, Disjoint (supp e) (supp e')) →
                comm (h₁ e) p.2 = 0 ∧ comm (h₂ e) p.2 = 0 := by
              intro e _ hdisj
              have hdisj' : ∀ e₁ ∈ ({e} : Finset E), ∀ e₂ ∈ p.1, Disjoint (supp e₁) (supp e₂) := by
                intro e₁ he₁ e₂ he₂; rw [Finset.mem_singleton] at he₁; subst he₁; exact hdisj e₂ he₂
              exact ⟨edgeGenLocal_comm_disjoint hloc (edgeGenLocal_gen₁ h₁ h₂ e) hpp.2.2 hdisj',
                     edgeGenLocal_comm_disjoint hloc (edgeGenLocal_gen₂ h₁ h₂ e) hpp.2.2 hdisj'⟩
            have herr := one_cycle_local_prethermal_error supp h₁ h₂ j_loc hj hnorm₁ hnorm₂ hloc
              Δ hΔ hdeg n_star hn_star T hT hfreq hiso₁ hiso₂ hiso_eff ∅ p.1 p.2
              (by simpa using le_trans hpp.2.1 hmn) hO_p
            simp only [Finset.card_empty, Nat.zero_add] at herr
            have hcard_le : (p.1.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpp.2.1
            calc
              ‖floquetCycleHeisenberg H₁ H₂ T p.2 - heisenbergEvol H_eff T p.2‖
                  ≤ (3 / 2 : ℝ) * (p.1.card : ℝ) * ‖p.2‖ * ((2 : ℝ)⁻¹) ^ n_star := herr
              _ ≤ (3 / 2 : ℝ) * (m : ℝ) * ‖p.2‖ * ((2 : ℝ)⁻¹) ^ n_star := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                    exact mul_le_mul_of_nonneg_left hcard_le (by norm_num)
          have hlist_err : ∀ M : List (Finset E × 𝓐),
              (∀ p ∈ M, ‖floquetCycleHeisenberg H₁ H₂ T p.2 - heisenbergEvol H_eff T p.2‖ ≤
                (3 / 2 : ℝ) * (m : ℝ) * ‖p.2‖ * ((2 : ℝ)⁻¹) ^ n_star) →
              ‖((M.map Prod.snd).map fun Z =>
                  floquetCycleHeisenberg H₁ H₂ T Z - heisenbergEvol H_eff T Z).sum‖ ≤
                (3 / 2 : ℝ) * (m : ℝ) * (M.map fun p => ‖p.2‖).sum * ((2 : ℝ)⁻¹) ^ n_star := by
            intro M hM
            induction M with
            | nil => simp
            | cons a r ih =>
                simp only [List.map_cons, List.sum_cons]
                have h1 := norm_add_le
                  (floquetCycleHeisenberg H₁ H₂ T a.2 - heisenbergEvol H_eff T a.2)
                  ((r.map Prod.snd).map (fun Z =>
                    floquetCycleHeisenberg H₁ H₂ T Z - heisenbergEvol H_eff T Z)).sum
                have h2 := hM a List.mem_cons_self
                have h3 := ih fun p hp => hM p (List.mem_cons_of_mem a hp)
                linarith
          have hΩm_err :
              ‖floquetCycleHeisenberg H₁ H₂ T
                  (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m) -
                heisenbergEvol H_eff T
                  (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m)‖ ≤
              (3 / 2 : ℝ) * (m : ℝ) *
                ((Fintype.card E : ℝ) * ((((m - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ m)) *
                ((2 : ℝ)⁻¹) ^ n_star := by
            rw [← hsum_t, hlin_list]
            have h1 := hlist_err terms hterm_err
            calc
              ‖((terms.map Prod.snd).map fun Z =>
                  floquetCycleHeisenberg H₁ H₂ T Z - heisenbergEvol H_eff T Z).sum‖
                  ≤ (3 / 2 : ℝ) * (m : ℝ) * (terms.map fun p => ‖p.2‖).sum * ((2 : ℝ)⁻¹) ^ n_star := h1
              _ ≤ (3 / 2 : ℝ) * (m : ℝ) *
                    ((Fintype.card E : ℝ) * ((((m - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ m)) *
                    ((2 : ℝ)⁻¹) ^ n_star := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact mul_le_mul_of_nonneg_left hnorm_sum_terms (by positivity)
          have hfac_m : (m : ℝ) * (((m - 1)! : ℕ) : ℝ) = ((m ! : ℕ) : ℝ) := by
            have hnat : m * (m - 1)! = m ! := Nat.mul_factorial_pred (by omega)
            exact_mod_cast hnat
          have hfac_le : ((m ! : ℕ) : ℝ) ≤ (n_star : ℝ) ^ (m - 1) := by
            exact_mod_cast factorial_le_pow_pred hm1 hmn
          have hpow_m : (20 * (Δ : ℝ) * j_loc) ^ m =
              (20 * (Δ : ℝ) * j_loc) * (20 * (Δ : ℝ) * j_loc) ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          have hfreq_pow :
              ((n_star : ℝ) * (20 * (Δ : ℝ) * j_loc) * T) ^ (m - 1) ≤ (1 / 16 : ℝ) ^ (m - 1) := by
            have h1 : (n_star : ℝ) * (20 * (Δ : ℝ) * j_loc) * T ≤ 1 / 16 := by linarith
            exact pow_le_pow_left₀ (by positivity) h1 (m - 1)
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hT _)]
          calc
            T ^ (m - 1) *
                ‖floquetCycleHeisenberg H₁ H₂ T
                    (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m) -
                  heisenbergEvol H_eff T
                    (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m)‖
                ≤ T ^ (m - 1) *
                    ((3 / 2 : ℝ) * (m : ℝ) *
                      ((Fintype.card E : ℝ) * ((((m - 1)! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ m)) *
                      ((2 : ℝ)⁻¹) ^ n_star) :=
                  mul_le_mul_of_nonneg_left hΩm_err (pow_nonneg hT _)
            _ = 30 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star *
                  (((m ! : ℕ) : ℝ) * (20 * (Δ : ℝ) * j_loc) ^ (m - 1) * T ^ (m - 1)) := by
                  rw [hpow_m, ← hfac_m]; ring
            _ ≤ 30 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star *
                  ((n_star : ℝ) ^ (m - 1) * (20 * (Δ : ℝ) * j_loc) ^ (m - 1) * T ^ (m - 1)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hfac_le (by positivity)) (by positivity)
            _ = 30 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star *
                  ((n_star : ℝ) * (20 * (Δ : ℝ) * j_loc) * T) ^ (m - 1) := by
                  conv_rhs => rw [mul_pow, mul_pow]
            _ ≤ 30 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star *
                  (1 / 16 : ℝ) ^ (m - 1) :=
                  mul_le_mul_of_nonneg_left hfreq_pow (by positivity)
        -- Sum over `m ∈ Icc 1 n_star`: `30 * ∑_{k=0}^{n_star-1} (1/16)^k ≤ 30 * (16/15) = 32`.
        have hgeom16 : ∑ m ∈ Finset.Icc 1 n_star, (1 / 16 : ℝ) ^ (m - 1) ≤ 16 / 15 := by
          have hshift :
              ∑ m ∈ Finset.Icc 1 n_star, (1 / 16 : ℝ) ^ (m - 1) =
                1 + ∑ k ∈ Finset.Icc 1 (n_star - 1), (1 / 16 : ℝ) ^ k := by
            have h1 : Finset.Icc 1 n_star = insert 1 (Finset.Icc 2 n_star) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [h1, Finset.sum_insert (by simp)]
            simp only [Nat.sub_self, pow_zero]
            congr 1
            refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
            · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
            · intro k hk; rw [Finset.mem_Icc] at hk
              exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
            · intro _ _; rfl
          rw [hshift]
          have hg := geom_sum_le_of_le_inv (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) (n_star - 1)
          linarith
        have hdecomp := hlin_sum (Finset.Icc 1 n_star)
          (fun m => (T ^ (m - 1)) • magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m)
        change floquetCycleHeisenberg H₁ H₂ T H_eff - heisenbergEvol H_eff T H_eff = _ at hdecomp
        rw [hdecomp]
        simp_rw [hlin_smul]
        calc
          ‖∑ m ∈ Finset.Icc 1 n_star,
              (T ^ (m - 1)) •
                (floquetCycleHeisenberg H₁ H₂ T
                    (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m) -
                  heisenbergEvol H_eff T
                    (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m))‖
              ≤ ∑ m ∈ Finset.Icc 1 n_star,
                  ‖(T ^ (m - 1)) •
                    (floquetCycleHeisenberg H₁ H₂ T
                        (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m) -
                      heisenbergEvol H_eff T
                        (magnusLieCoeff ((2 : ℝ)⁻¹ • H₁) ((2 : ℝ)⁻¹ • H₂) m))‖ :=
                norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Icc 1 n_star,
                (30 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star *
                  (1 / 16 : ℝ) ^ (m - 1)) := Finset.sum_le_sum hper_m
          _ = 30 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star *
                ∑ m ∈ Finset.Icc 1 n_star, (1 / 16 : ℝ) ^ (m - 1) := by rw [← Finset.mul_sum]
          _ ≤ 30 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star * (16 / 15) :=
                mul_le_mul_of_nonneg_left hgeom16 (by positivity)
          _ = 32 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star := by ring
      calc
        ‖(floquetCycleHeisenberg H₁ H₂ T)^[N_cycles] H_eff - H_eff‖
            ≤ (N_cycles : ℝ) * ‖floquetCycleHeisenberg H₁ H₂ T H_eff - H_eff‖ :=
              floquet_iterate_sub_le H₁ H₂ T hiso₁ hiso₂ H_eff N_cycles
        _ ≤ (N_cycles : ℝ) *
              (32 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * ((2 : ℝ)⁻¹) ^ n_star) :=
              mul_le_mul_of_nonneg_left h1cyc_Heff (Nat.cast_nonneg _)
        _ = 32 * (Fintype.card E : ℝ) * (Δ : ℝ) * j_loc * (N_cycles : ℝ) * ((2 : ℝ)⁻¹) ^ n_star := by
              ring

/-! ## Section 3: Weyl Spectral-Gap Perturbation Stability & Gosset-Mozgunov `1/(n(n+1))` Bootstrap -/

/-- Euclidean `ℓ²`-operator norm `‖Matrix.toEuclideanCLM M‖` on `Matrix (Fin d) (Fin d) ℂ`. -/
def l2OpNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M‖

/-- Parabolic Gosset-Mozgunov weight `c_j = (j + 1) (n - j)` for `j ∈ {0, ..., n - 1}`. -/
def gmWeight (n j : ℕ) : ℕ :=
  (j + 1) * (n - j)

/-- Unnormalized parabolic local Hamiltonian `B_{n,i} = ∑_{k=0}^{n-1} c_k P_{i+k}` on `ZMod L`. -/
def gmWeightedBlock {d : Type*} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]
    (P : ZMod L → Matrix d d ℂ) (n : ℕ) (i : ZMod L) : Matrix d d ℂ :=
  ∑ k ∈ Finset.range n, ((gmWeight n k : ℕ) : ℝ) • P (i + (k : ZMod L))

/-- Normalized Gosset-Mozgunov local Hamiltonian
    `h̃_{n,i} = (1 / (n (n + 1))) ∑_{k=0}^{n-1} c_k P_{i+k}` on `ZMod L`. -/
def gmLocalHamiltonian {d : Type*} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]
    (P : ZMod L → Matrix d d ℂ) (n : ℕ) (i : ZMod L) : Matrix d d ℂ :=
  (((n * (n + 1) : ℕ) : ℝ)⁻¹) • gmWeightedBlock P n i

/-- Lag-`r` autocorrelation of the parabolic weights:
    `a(n, r) = ∑_{k=0}^{n-1-r} c_k c_{k+r}`. -/
def gmWeightAutocorr (n r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n - r), gmWeight n k * gmWeight n (k + r)

/-- Gosset-Mozgunov commuting-pair remainder `Q_GM` on `ZMod L`:
    `∑_{r=2}^{L-2} (a(n, 1) - (a(n, r) + a(n, L - r))) • knabeLagSum P r`. -/
def gmCommutingRemainder {d : Type*} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]
    (P : ZMod L → Matrix d d ℂ) (n : ℕ) : Matrix d d ℂ :=
  ∑ r ∈ Finset.Ico 2 (L - 1),
    (gmWeightAutocorr n 1 - (gmWeightAutocorr n r + gmWeightAutocorr n (L - r))) •
      knabeLagSum P r

/-- Explicit rational `2 × 2` orthogonal-projection chain on `ZMod 6` (`n = 3`, Pythagorean triple
    `20^2 + 21^2 = 29^2`) separating the quadratic Gosset-Mozgunov threshold `1 / 12` from Knabe's
    `1 / 3`: Knabe's unweighted local gap is `9 / 29 < 1 / 3` (no bound), whereas the weighted
    Gosset-Mozgunov local gap exceeds `7 / 80 > 1 / 12` and certifies global gap `≥ 1 / 48`. -/
def gmWitnessProj : ZMod 6 → Matrix (Fin 2) (Fin 2) ℂ := fun i =>
  match i.val with
  | 0 => !![(1 : ℂ), 0; 0, 0]
  | 1 => ((1 : ℂ) / 841) • !![(400 : ℂ), 420; 420, 441]
  | _ => 0

section WeylPerturbationHelpers

private theorem finrank_sup_add_finrank_inf_complex {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module.Finite ℂ E] (s t : Submodule ℂ E) :
    Module.finrank ℂ (s ⊔ t : Submodule ℂ E) + Module.finrank ℂ (s ⊓ t : Submodule ℂ E) =
      Module.finrank ℂ s + Module.finrank ℂ t := by
  rw [← Nat.cast_inj (R := Cardinal), Nat.cast_add, Nat.cast_add,
    Submodule.finrank_eq_rank, Submodule.finrank_eq_rank,
    Submodule.finrank_eq_rank, Submodule.finrank_eq_rank]
  exact Submodule.rank_sup_add_rank_inf_eq s t

private theorem hermitian_rayleigh_expansion {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℂ (Fin d)) :
    let sA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := sA.eigenvectorBasis finrank_euclideanSpace
    (inner ℂ x (Matrix.toEuclideanLin A x)).re =
      ∑ i : Fin (Fintype.card (Fin d)), hA.eigenvalues₀ i * ‖b.repr x i‖ ^ 2 ∧
    ‖x‖ ^ 2 = ∑ i : Fin (Fintype.card (Fin d)), ‖b.repr x i‖ ^ 2 := by
  intro sA b
  have hexp : x = ∑ i : Fin (Fintype.card (Fin d)), b.repr x i • b i := (b.sum_repr x).symm
  have hTx : Matrix.toEuclideanLin A x =
      ∑ j : Fin (Fintype.card (Fin d)),
        (b.repr x j * ((hA.eigenvalues₀ j : ℝ) : ℂ)) • b j := by
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    have heig := sA.apply_eigenvectorBasis finrank_euclideanSpace j
    change Matrix.toEuclideanLin A (b j) = ((hA.eigenvalues₀ j : ℝ) : ℂ) • b j at heig
    rw [heig, smul_smul]
  have hinner_basis : ∀ i j : Fin (Fintype.card (Fin d)),
      inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      norm_num
    · simp only [hij, ↓reduceIte]
      exact b.orthonormal.2 hij
  have hquad : ∀ (w : Fin (Fintype.card (Fin d)) → ℂ),
      inner ℂ x (∑ j : Fin (Fintype.card (Fin d)), w j • b j) =
        ∑ i : Fin (Fintype.card (Fin d)), starRingEnd ℂ (b.repr x i) * w i := by
    intro w
    conv_lhs => rw [hexp]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, hinner_basis i i]
      simp
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, hinner_basis i j]
      simp [hji.symm]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hmul_conj : ∀ z : ℂ, (starRingEnd ℂ z * z) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · rw [hTx, hquad, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : starRingEnd ℂ (b.repr x i) * (b.repr x i * ((hA.eigenvalues₀ i : ℝ) : ℂ)) =
        ((hA.eigenvalues₀ i * ‖b.repr x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, hmul_conj]
      push_cast; ring
    rw [h1, Complex.ofReal_re]
  · have hnorm : ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x]; push_cast; rfl
    have hre := congrArg Complex.re hnorm
    rw [Complex.ofReal_re] at hre
    have hxx : inner ℂ x x =
        ∑ i : Fin (Fintype.card (Fin d)), starRingEnd ℂ (b.repr x i) * b.repr x i := by
      conv_lhs => rhs; rw [hexp]
      exact hquad (fun i => b.repr x i)
    rw [hre, hxx, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmul_conj, Complex.ofReal_re]

private theorem weyl_eigenvalues₀_upper {d : ℕ} {H V : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (hV : V.IsHermitian)
    (k : Fin (Fintype.card (Fin d))) :
    (hH.add hV).eigenvalues₀ k ≤ hH.eigenvalues₀ k + l2OpNorm V := by
  let hHV : (H + V).IsHermitian := hH.add hV
  let N : ℕ := Fintype.card (Fin d)
  let E := EuclideanSpace ℂ (Fin d)
  let sH := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let sHV := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHV
  let bH := sH.eigenvectorBasis finrank_euclideanSpace
  let bHV := sHV.eigenvectorBasis finrank_euclideanSpace
  -- Define `U = ker fU` (coords `i > k` vanish in `bHV`) and `W = ker fW` (coords `j < k` vanish in `bH`).
  let fU : E →ₗ[ℂ] ({i : Fin N // k < i} → ℂ) :=
    { toFun := fun x i => bHV.repr x i.1
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  let fW : E →ₗ[ℂ] ({j : Fin N // j < k} → ℂ) :=
    { toFun := fun x j => bH.repr x j.1
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
  have hfU_surj : Function.Surjective fU := by
    intro v
    refine ⟨bHV.repr.symm (WithLp.toLp 2 fun i : Fin N => if h : k < i then v ⟨i, h⟩ else 0), ?_⟩
    ext ⟨i, hi⟩
    simp [fU, hi]
  have hfW_surj : Function.Surjective fW := by
    intro v
    refine ⟨bH.repr.symm (WithLp.toLp 2 fun j : Fin N => if h : j < k then v ⟨j, h⟩ else 0), ?_⟩
    ext ⟨j, hj⟩
    simp [fW, hj]
  have hfinE : Module.finrank ℂ E = N := finrank_euclideanSpace
  have hfinU_add : Module.finrank ℂ ({i : Fin N // k < i} → ℂ) +
      Module.finrank ℂ (LinearMap.ker fU) = N := by
    have hq := (LinearMap.ker fU).finrank_quotient_add_finrank
    have hr : LinearMap.range fU = ⊤ := LinearMap.range_eq_top.mpr hfU_surj
    have heq := LinearEquiv.finrank_eq fU.quotKerEquivRange
    rw [hr, finrank_top] at heq
    rw [heq, hfinE] at hq
    exact hq
  have hfinW_add : Module.finrank ℂ ({j : Fin N // j < k} → ℂ) +
      Module.finrank ℂ (LinearMap.ker fW) = N := by
    have hq := (LinearMap.ker fW).finrank_quotient_add_finrank
    have hr : LinearMap.range fW = ⊤ := LinearMap.range_eq_top.mpr hfW_surj
    have heq := LinearEquiv.finrank_eq fW.quotKerEquivRange
    rw [hr, finrank_top] at heq
    rw [heq, hfinE] at hq
    exact hq
  have hcard_gt : Fintype.card {i : Fin N // k < i} = N - 1 - k.1 := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter fun i : Fin N => k < i) =
        (Finset.Ioo k.1 N).attach.image fun m => ⟨m.1, (Finset.mem_Ioo.mp m.2).2⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ioo, Fin.lt_def]
      constructor
      · intro hlt; exact ⟨i.1, ⟨hlt, i.isLt⟩, rfl⟩
      · rintro ⟨m, ⟨h1, h2⟩, heq⟩; have := congrArg Fin.val heq; dsimp at this; omega
    rw [hbij, Finset.card_image_of_injective]
    · simp [Nat.card_Ioo]; omega
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hcard_lt : Fintype.card {j : Fin N // j < k} = k.1 := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter fun j : Fin N => j < k) =
        (Finset.range k.1).attach.image fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) k.isLt⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.lt_def]
      constructor
      · intro hlt; exact ⟨j.1, hlt, rfl⟩
      · rintro ⟨m, hm, heq⟩; have := congrArg Fin.val heq; dsimp at this; omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hrankU : Module.finrank ℂ (LinearMap.ker fU) = k.1 + 1 := by
    have hpi : Module.finrank ℂ ({i : Fin N // k < i} → ℂ) = Fintype.card {i : Fin N // k < i} := by
      simp
    rw [hpi, hcard_gt] at hfinU_add
    have hk : k.1 < N := k.isLt
    omega
  have hrankW : Module.finrank ℂ (LinearMap.ker fW) = N - k.1 := by
    have hpi : Module.finrank ℂ ({j : Fin N // j < k} → ℂ) = Fintype.card {j : Fin N // j < k} := by
      simp
    rw [hpi, hcard_lt] at hfinW_add
    have hk : k.1 < N := k.isLt
    omega
  have hsup_le : Module.finrank ℂ ((LinearMap.ker fU ⊔ LinearMap.ker fW : Submodule ℂ E)) ≤ N :=
    calc Module.finrank ℂ ((LinearMap.ker fU ⊔ LinearMap.ker fW : Submodule ℂ E))
        ≤ Module.finrank ℂ E := Submodule.finrank_le _
      _ = N := hfinE
  have hinf_pos : 1 ≤ Module.finrank ℂ ((LinearMap.ker fU ⊓ LinearMap.ker fW : Submodule ℂ E)) := by
    have hsum := finrank_sup_add_finrank_inf_complex (LinearMap.ker fU) (LinearMap.ker fW)
    rw [hrankU, hrankW] at hsum
    have hk : k.1 < N := k.isLt
    omega
  have hinf_ne_bot : (LinearMap.ker fU ⊓ LinearMap.ker fW : Submodule ℂ E) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne_bot
  obtain ⟨hxU, hxW⟩ := Submodule.mem_inf.mp hx_mem
  have hxU_zero : ∀ i : Fin N, k < i → bHV.repr x i = 0 := by
    intro i hi
    have := congrFun (LinearMap.mem_ker.mp hxU) ⟨i, hi⟩
    simpa [fU] using this
  have hxW_zero : ∀ j : Fin N, j < k → bH.repr x j = 0 := by
    intro j hj
    have := congrFun (LinearMap.mem_ker.mp hxW) ⟨j, hj⟩
    simpa [fW] using this
  -- Rayleigh lower bound for `H + V` on `x ∈ ker fU`.
  obtain ⟨hrayHV, hnormHV⟩ := hermitian_rayleigh_expansion hHV x
  have hlowHV : hHV.eigenvalues₀ k * ‖x‖ ^ 2 ≤ (inner ℂ x (Matrix.toEuclideanLin (H + V) x)).re := by
    rw [hrayHV, hnormHV, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hik : k < i
    · rw [hxU_zero i hik, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
    · have hle : i ≤ k := not_lt.mp hik
      exact mul_le_mul_of_nonneg_right (hHV.eigenvalues₀_antitone hle) (sq_nonneg _)
  -- Rayleigh upper bound for `H` on `x ∈ ker fW`.
  obtain ⟨hrayH, hnormH⟩ := hermitian_rayleigh_expansion hH x
  have hupH : (inner ℂ x (Matrix.toEuclideanLin H x)).re ≤ hH.eigenvalues₀ k * ‖x‖ ^ 2 := by
    rw [hrayH, hnormH, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hjk : j < k
    · rw [hxW_zero j hjk, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
    · have hge : k ≤ j := not_lt.mp hjk
      exact mul_le_mul_of_nonneg_right (hH.eigenvalues₀_antitone hge) (sq_nonneg _)
  -- Operator-norm bound for `V`.
  have hupV : (inner ℂ x (Matrix.toEuclideanLin V x)).re ≤ l2OpNorm V * ‖x‖ ^ 2 := by
    have hclm : Matrix.toEuclideanLin V x = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) V x := rfl
    rw [hclm]
    calc
      (inner ℂ x (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) V x)).re
          ≤ ‖inner ℂ x (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) V x)‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) V x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (l2OpNorm V * ‖x‖) :=
            mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) V) x)
              (norm_nonneg x)
      _ = l2OpNorm V * ‖x‖ ^ 2 := by ring
  -- Combine and divide by `‖x‖ ^ 2 > 0`.
  have hsplit : (inner ℂ x (Matrix.toEuclideanLin (H + V) x)).re =
      (inner ℂ x (Matrix.toEuclideanLin H x)).re + (inner ℂ x (Matrix.toEuclideanLin V x)).re := by
    rw [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hineq : hHV.eigenvalues₀ k * ‖x‖ ^ 2 ≤ (hH.eigenvalues₀ k + l2OpNorm V) * ‖x‖ ^ 2 := by
    rw [add_mul]; linarith
  exact le_of_mul_le_mul_right hineq hnorm_pos

private theorem weyl_eigenvalues₀_abs_sub_le {d : ℕ} {H V : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (hV : V.IsHermitian)
    (k : Fin (Fintype.card (Fin d))) :
    |(hH.add hV).eigenvalues₀ k - hH.eigenvalues₀ k| ≤ l2OpNorm V := by
  have h1 := weyl_eigenvalues₀_upper hH hV k
  have hnegV : (-V).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hV.eq]
  have h2_raw := weyl_eigenvalues₀_upper (hH.add hV) hnegV k
  have hnorm_neg : l2OpNorm (-V) = l2OpNorm V := by
    dsimp [l2OpNorm]
    rw [map_neg, norm_neg]
  have heig_eq : ((hH.add hV).add hnegV).eigenvalues₀ k = hH.eigenvalues₀ k := by
    have hmat : (H + V) + (-V) = H := add_neg_cancel_right H V
    have hchar : ((H + V) + (-V)).charpoly = H.charpoly := by rw [hmat]
    have hfun := (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff ((hH.add hV).add hnegV) hH).mpr hchar
    have hpt := congrFun hfun ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))) k)
    simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at hpt
    exact hpt
  rw [heig_eq, hnorm_neg] at h2_raw
  rw [abs_le]
  constructor <;> linarith

end WeylPerturbationHelpers

section GossetMozgunovHelpers

private theorem gm_real_smul_eq_complex_smul {d : Type*} (r : ℝ) (A : Matrix d d ℂ) :
    (r : ℝ) • A = (r : ℂ) • A := by
  ext i j; simp [Complex.real_smul]

private theorem gm_real_nsmul_eq {d : Type*} (k : ℕ) (M : Matrix d d ℂ) :
    ((k : ℝ) • M) = k • M := by
  induction k with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_smul, one_smul, succ_nsmul, ih]

private theorem gm_isHermitian_real_smul {d : Type*} {A : Matrix d d ℂ}
    (hA : A.IsHermitian) (r : ℝ) : ((r : ℝ) • A).IsHermitian := by
  rw [gm_real_smul_eq_complex_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
  simp

private theorem gm_posSemidef_real_smul {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℝ) • A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gm_isHermitian_real_smul hA.isHermitian r) ?_
  intro x
  have hx := hA.dotProduct_mulVec_nonneg x
  rw [gm_real_smul_eq_complex_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Complex.nonneg_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hr hx.1
  · simp [← hx.2]

private theorem gm_posSemidef_nsmul {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) (k : ℕ) : (k • A).PosSemidef := by
  induction k with
  | zero => simpa using (Matrix.PosSemidef.zero (n := d) (R := ℂ))
  | succ m ih => rw [succ_nsmul]; exact ih.add hA

private theorem gm_posSemidef_commuting_proj_mul {d : Type*} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℂ}
    (hA_proj : A * A = A) (hB_proj : B * B = B)
    (hA_herm : A.IsHermitian) (hB_herm : B.IsHermitian)
    (hComm : A * B = B * A) : (A * B).PosSemidef := by
  have hEq : A * B = (A * B)ᴴ * (A * B) := by
    calc A * B
        = A * (B * B) := by rw [hB_proj]
      _ = (A * B) * B := by rw [Matrix.mul_assoc]
      _ = (B * A) * B := by rw [hComm]
      _ = B * (A * B) := by rw [Matrix.mul_assoc]
      _ = B * ((A * A) * B) := by rw [hA_proj]
      _ = (B * A) * (A * B) := by simp only [Matrix.mul_assoc]
      _ = (Bᴴ * Aᴴ) * (A * B) := by rw [hA_herm.eq, hB_herm.eq]
      _ = (A * B)ᴴ * (A * B) := by rw [Matrix.conjTranspose_mul]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self (A * B)

private theorem gm_zmod_sum_shift {L : ℕ} [NeZero L] {M : Type*} [AddCommMonoid M]
    (f : ZMod L → M) (a : ZMod L) :
    (∑ i : ZMod L, f (i + a)) = ∑ i : ZMod L, f i :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

private theorem gm_zmod_sum_range_eq_univ {L : ℕ} [NeZero L] {M : Type*} [AddCommMonoid M]
    (f : ZMod L → M) :
    (∑ r ∈ Finset.range L, f (r : ZMod L)) = ∑ j : ZMod L, f j := by
  have h1 : (∑ r ∈ Finset.range L, f (r : ZMod L)) = ∑ r : Fin L, f ((r.val : ℕ) : ZMod L) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => f (k : ZMod L)) L]
  rw [h1]
  refine Fintype.sum_equiv (ZMod.finEquiv L).toEquiv _ _ fun r => ?_
  congr 1
  cases L with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => apply Fin.ext; exact ZMod.val_natCast_of_lt r.isLt

private theorem gm_star_dotProduct_self_re_pos {d : Type*} [Fintype d]
    {ψ : d → ℂ} (hψ : ψ ≠ 0) : 0 < (star ψ ⬝ᵥ ψ).re := by
  have hRe : (star ψ ⬝ᵥ ψ).re = ∑ i : d, ((ψ i).re ^ 2 + (ψ i).im ^ 2) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, sq]
  rw [hRe]
  have hExists : ∃ i : d, ψ i ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ (funext hall)
  obtain ⟨i₀, hi₀⟩ := hExists
  refine Finset.sum_pos' (fun i _ => by positivity) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  by_contra hle; push Not at hle
  have hre0 : (ψ i₀).re = 0 := by nlinarith [sq_nonneg (ψ i₀).re, sq_nonneg (ψ i₀).im]
  have him0 : (ψ i₀).im = 0 := by nlinarith [sq_nonneg (ψ i₀).re, sq_nonneg (ψ i₀).im]
  exact hi₀ (Complex.ext hre0 him0)

-- Elementary integer power-sum formulas for exact parabolic weight identities.
private theorem int_sum_range_pow1 : ∀ m : ℕ,
    2 * ∑ k ∈ Finset.range m, (k : ℤ) = (m : ℤ) * ((m : ℤ) - 1)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, mul_add, int_sum_range_pow1 m]; push_cast; ring

private theorem int_sum_range_pow2 : ∀ m : ℕ,
    6 * ∑ k ∈ Finset.range m, ((k : ℤ) ^ 2) = (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, mul_add, int_sum_range_pow2 m]; push_cast; ring

private theorem int_sum_range_pow3 : ∀ m : ℕ,
    4 * ∑ k ∈ Finset.range m, ((k : ℤ) ^ 3) = (m : ℤ) ^ 2 * ((m : ℤ) - 1) ^ 2
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, mul_add, int_sum_range_pow3 m]; push_cast; ring

private theorem int_sum_range_pow4 : ∀ m : ℕ,
    30 * ∑ k ∈ Finset.range m, ((k : ℤ) ^ 4) =
      (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1) * (3 * (m : ℤ) ^ 2 - 3 * (m : ℤ) - 1)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, mul_add, int_sum_range_pow4 m]; push_cast; ring

private theorem gmWeight_sum_closed (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, gmWeight n k = n * (n + 1) * (n + 2) := by
  have hz : (6 : ℤ) * ∑ k ∈ Finset.range n, ((gmWeight n k : ℕ) : ℤ) =
      (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
    have hterm : ∀ k ∈ Finset.range n,
        ((gmWeight n k : ℕ) : ℤ) = ((n : ℤ) + ((n : ℤ) - 1) * (k : ℤ) - (k : ℤ) ^ 2) := by
      intro k hk
      have hkn : k ≤ n := le_of_lt (Finset.mem_range.mp hk)
      simp only [gmWeight, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    have h1 := int_sum_range_pow1 n
    have h2 := int_sum_range_pow2 n
    have h1' : (6 : ℤ) * (((n : ℤ) - 1) * ∑ k ∈ Finset.range n, (k : ℤ)) =
        3 * ((n : ℤ) - 1) * ((n : ℤ) * ((n : ℤ) - 1)) := by
      calc (6 : ℤ) * (((n : ℤ) - 1) * ∑ k ∈ Finset.range n, (k : ℤ))
          = 3 * ((n : ℤ) - 1) * (2 * ∑ k ∈ Finset.range n, (k : ℤ)) := by ring
        _ = 3 * ((n : ℤ) - 1) * ((n : ℤ) * ((n : ℤ) - 1)) := by rw [h1]
    have hlin :
        (6 : ℤ) * ((n : ℤ) * (n : ℤ) + ((n : ℤ) - 1) * ∑ k ∈ Finset.range n, (k : ℤ) -
            ∑ k ∈ Finset.range n, (k : ℤ) ^ 2) =
        6 * (n : ℤ) * (n : ℤ) + 6 * (((n : ℤ) - 1) * ∑ k ∈ Finset.range n, (k : ℤ)) -
            6 * ∑ k ∈ Finset.range n, (k : ℤ) ^ 2 := by ring
    rw [hlin, h1', h2]
    ring
  exact_mod_cast hz

private theorem gmWeightAutocorr_closed (n r : ℕ) (hr : r ≤ n) :
    30 * gmWeightAutocorr n r =
      (n - r) * (n - r + 1) * (n - r + 2) *
        ((n - r + 1) ^ 2 + 1 + 5 * r * (n + 1)) := by
  let m : ℕ := n - r
  have hnr : n = m + r := by omega
  have hz : (30 : ℤ) * ((gmWeightAutocorr n r : ℕ) : ℤ) =
      (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2) *
        (((m : ℤ) + 1) ^ 2 + 1 + 5 * (r : ℤ) * ((m : ℤ) + (r : ℤ) + 1)) := by
    unfold gmWeightAutocorr
    rw [Nat.cast_sum]
    have hterm : ∀ k ∈ Finset.range m,
        ((gmWeight n k * gmWeight n (k + r) : ℕ) : ℤ) =
          (((m : ℤ) * ((m : ℤ) + (r : ℤ)) * ((r : ℤ) + 1)) +
           (2 * (m : ℤ) ^ 2 + (m : ℤ) ^ 2 * (r : ℤ) + (m : ℤ) * (r : ℤ) ^ 2 -
             2 * (m : ℤ) - (r : ℤ) ^ 2 - (r : ℤ)) * (k : ℤ) +
           ((m : ℤ) ^ 2 - (m : ℤ) * (r : ℤ) - (r : ℤ) ^ 2 - 4 * (m : ℤ) - (r : ℤ) + 1) * (k : ℤ) ^ 2 +
           (2 - 2 * (m : ℤ)) * (k : ℤ) ^ 3 +
           (k : ℤ) ^ 4) := by
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have h1 : k ≤ n := by omega
      have h2 : k + r ≤ n := by omega
      simp only [gmWeight, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h1,
        Nat.cast_sub h2]
      have hnrZ : (n : ℤ) = (m : ℤ) + (r : ℤ) := by exact_mod_cast hnr
      rw [hnrZ]
      ring
    rw [show n - r = m from rfl, Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    set S1 := ∑ k ∈ Finset.range m, (k : ℤ)
    set S2 := ∑ k ∈ Finset.range m, (k : ℤ) ^ 2
    set S3 := ∑ k ∈ Finset.range m, (k : ℤ) ^ 3
    set S4 := ∑ k ∈ Finset.range m, (k : ℤ) ^ 4
    have h1 : 2 * S1 = (m : ℤ) * ((m : ℤ) - 1) := int_sum_range_pow1 m
    have h2 : 6 * S2 = (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1) := int_sum_range_pow2 m
    have h3 : 4 * S3 = (m : ℤ) ^ 2 * ((m : ℤ) - 1) ^ 2 := int_sum_range_pow3 m
    have h4 : 30 * S4 = (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1) *
        (3 * (m : ℤ) ^ 2 - 3 * (m : ℤ) - 1) := int_sum_range_pow4 m
    have h1' : 30 * S1 = 15 * ((m : ℤ) * ((m : ℤ) - 1)) := by linarith
    have h2' : 30 * S2 = 5 * ((m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1)) := by linarith
    have h3' : 60 * S3 = 15 * ((m : ℤ) ^ 2 * ((m : ℤ) - 1) ^ 2) := by linarith
    -- Multiply both sides by 2 so every coefficient is an integer multiple of `30*S1, 30*S2, 60*S3, 30*S4`.
    have htwice :
        2 * (30 * ((m : ℤ) * ((m : ℤ) * ((m : ℤ) + (r : ℤ)) * ((r : ℤ) + 1)) +
          (2 * (m : ℤ) ^ 2 + (m : ℤ) ^ 2 * (r : ℤ) + (m : ℤ) * (r : ℤ) ^ 2 -
            2 * (m : ℤ) - (r : ℤ) ^ 2 - (r : ℤ)) * S1 +
          ((m : ℤ) ^ 2 - (m : ℤ) * (r : ℤ) - (r : ℤ) ^ 2 - 4 * (m : ℤ) - (r : ℤ) + 1) * S2 +
          (2 - 2 * (m : ℤ)) * S3 + S4)) =
        2 * ((m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2) *
          (((m : ℤ) + 1) ^ 2 + 1 + 5 * (r : ℤ) * ((m : ℤ) + (r : ℤ) + 1))) := by
      have hlin :
          2 * (30 * ((m : ℤ) * ((m : ℤ) * ((m : ℤ) + (r : ℤ)) * ((r : ℤ) + 1)) +
            (2 * (m : ℤ) ^ 2 + (m : ℤ) ^ 2 * (r : ℤ) + (m : ℤ) * (r : ℤ) ^ 2 -
              2 * (m : ℤ) - (r : ℤ) ^ 2 - (r : ℤ)) * S1 +
            ((m : ℤ) ^ 2 - (m : ℤ) * (r : ℤ) - (r : ℤ) ^ 2 - 4 * (m : ℤ) - (r : ℤ) + 1) * S2 +
            (2 - 2 * (m : ℤ)) * S3 + S4)) =
          60 * ((m : ℤ) * ((m : ℤ) * ((m : ℤ) + (r : ℤ)) * ((r : ℤ) + 1))) +
          2 * (2 * (m : ℤ) ^ 2 + (m : ℤ) ^ 2 * (r : ℤ) + (m : ℤ) * (r : ℤ) ^ 2 -
            2 * (m : ℤ) - (r : ℤ) ^ 2 - (r : ℤ)) * (30 * S1) +
          2 * ((m : ℤ) ^ 2 - (m : ℤ) * (r : ℤ) - (r : ℤ) ^ 2 - 4 * (m : ℤ) - (r : ℤ) + 1) * (30 * S2) +
          (2 - 2 * (m : ℤ)) * (60 * S3) + 2 * (30 * S4) := by ring
      rw [hlin, h1', h2', h3', h4]
      ring
    linarith
  have hz' : (30 : ℤ) * ((gmWeightAutocorr n r : ℕ) : ℤ) =
      ((n - r : ℕ) : ℤ) * (((n - r : ℕ) : ℤ) + 1) * (((n - r : ℕ) : ℤ) + 2) *
        ((((n - r : ℕ) : ℤ) + 1) ^ 2 + 1 + 5 * (r : ℤ) * ((n : ℤ) + 1)) := by
    have hadd : ((m : ℤ) + (r : ℤ)) = (n : ℤ) := by exact_mod_cast hnr.symm
    simpa only [m, hadd] using hz
  exact_mod_cast hz'

private theorem gmWeightAutocorr_zero_eq (n : ℕ) :
    gmWeightAutocorr n 0 = gmWeightAutocorr n 1 + ∑ k ∈ Finset.range n, gmWeight n k := by
  cases n with
  | zero => simp [gmWeightAutocorr]
  | succ m =>
      have h0 := gmWeightAutocorr_closed (m + 1) 0 (Nat.zero_le _)
      have h1 := gmWeightAutocorr_closed (m + 1) 1 (Nat.succ_le_succ (Nat.zero_le _))
      have hW := gmWeight_sum_closed (m + 1)
      have h30 : 30 * gmWeightAutocorr (m + 1) 0 =
          30 * (gmWeightAutocorr (m + 1) 1 + ∑ k ∈ Finset.range (m + 1), gmWeight (m + 1) k) := by
        rw [mul_add, h0, h1, show 30 * ∑ k ∈ Finset.range (m + 1), gmWeight (m + 1) k =
          5 * (6 * ∑ k ∈ Finset.range (m + 1), gmWeight (m + 1) k) by ring, hW]
        simp only [Nat.sub_zero, Nat.add_sub_cancel]
        ring
      omega

private theorem gmWeightAutocorr_one_closed (n : ℕ) (hn : 1 ≤ n) :
    30 * gmWeightAutocorr n 1 = n * (n + 1) * (n + 2) * (n - 1) * (n + 3) := by
  have h1 := gmWeightAutocorr_closed n 1 hn
  rw [h1]
  have hz : ((n - 1 : ℕ) : ℤ) * (((n - 1 : ℕ) : ℤ) + 1) * (((n - 1 : ℕ) : ℤ) + 2) *
      ((((n - 1 : ℕ) : ℤ) + 1) ^ 2 + 1 + 5 * 1 * ((n : ℤ) + 1)) =
      (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n - 1 : ℕ) : ℤ) * ((n : ℤ) + 3) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  exact_mod_cast hz

private theorem gmWeightAutocorr_antitone (n : ℕ) :
    ∀ r : ℕ, gmWeightAutocorr n (r + 1) ≤ gmWeightAutocorr n r := by
  intro r
  by_cases hr : r + 1 ≤ n
  · let m : ℕ := n - (r + 1)
    have hn_eq : n = m + r + 1 := by omega
    have hsub1 : n - r = m + 1 := by omega
    have hsub2 : n - (r + 1) = m := rfl
    have ha := gmWeightAutocorr_closed n r (by omega)
    have hb := gmWeightAutocorr_closed n (r + 1) hr
    rw [hsub1, hn_eq] at ha
    rw [hsub2, hn_eq] at hb
    have hdiff :
        30 * gmWeightAutocorr n r =
          30 * gmWeightAutocorr n (r + 1) +
          (m + 1) * (m + 2) * (10 * r * m + 15 * r ^ 2 + 5 * m + 30 * r + 15) := by
      rw [hn_eq, ha, hb]; ring
    omega
  · have hzero : gmWeightAutocorr n (r + 1) = 0 := by
      unfold gmWeightAutocorr
      rw [show n - (r + 1) = 0 by omega, Finset.range_zero, Finset.sum_empty]
    rw [hzero]
    exact Nat.zero_le _

private theorem gmWeightAutocorr_le_one (n r : ℕ) (hr : 1 ≤ r) :
    gmWeightAutocorr n r ≤ gmWeightAutocorr n 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => simp
  | succ k ih =>
      exact le_trans (gmWeightAutocorr_antitone n (1 + k)) ih

private theorem gm_finset_sum_nsmul {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (s : Finset ι) (f : ι → ℕ) (a : M) :
    (∑ x ∈ s, f x • a) = (∑ x ∈ s, f x) • a := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, add_nsmul]

private theorem gm_sum_weighted_block_eq {d : Type*} [Fintype d] [DecidableEq d]
    {L : ℕ} [NeZero L] (P : ZMod L → Matrix d d ℂ) (n : ℕ) :
    (∑ i : ZMod L, gmWeightedBlock P n i) =
      (∑ k ∈ Finset.range n, gmWeight n k) • knabeGlobalHamiltonian P := by
  unfold gmWeightedBlock knabeGlobalHamiltonian
  rw [Finset.sum_comm]
  have hEach : ∀ k ∈ Finset.range n,
      (∑ i : ZMod L, ((gmWeight n k : ℕ) : ℝ) • P (i + (k : ZMod L))) =
        (gmWeight n k) • ∑ i : ZMod L, P i := by
    intro k _
    rw [← Finset.smul_sum, gm_zmod_sum_shift P (k : ZMod L), gm_real_nsmul_eq]
  rw [Finset.sum_congr rfl hEach, gm_finset_sum_nsmul]

private theorem gm_global_sq_eq_lag_sum {d : Type*} [Fintype d] [DecidableEq d]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (P : ZMod L → Matrix d d ℂ) (hProj : ∀ i : ZMod L, P i * P i = P i) :
    knabeGlobalHamiltonian P * knabeGlobalHamiltonian P =
      knabeGlobalHamiltonian P + ∑ r ∈ Finset.Ico 1 L, knabeLagSum P r := by
  have hMul :
      knabeGlobalHamiltonian P * knabeGlobalHamiltonian P =
        ∑ r ∈ Finset.range L, knabeLagSum P r := by
    unfold knabeGlobalHamiltonian knabeLagSum
    rw [Finset.sum_mul]
    have hInner : ∀ i : ZMod L,
        P i * ∑ j : ZMod L, P j = ∑ r ∈ Finset.range L, P i * P (i + (r : ZMod L)) := by
      intro i
      rw [Finset.mul_sum, ← gm_zmod_sum_shift (fun j => P i * P j) i]
      have hShift : (∑ j : ZMod L, P i * P (j + i)) = ∑ j : ZMod L, P i * P (i + j) :=
        Finset.sum_congr rfl fun j _ => by rw [add_comm]
      rw [hShift, ← gm_zmod_sum_range_eq_univ (fun j => P i * P (i + j))]
    simp_rw [hInner]
    rw [Finset.sum_comm]
  have hSplit :
      (∑ r ∈ Finset.range L, knabeLagSum P r) =
        knabeLagSum P 0 + ∑ r ∈ Finset.Ico 1 L, knabeLagSum P r := by
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < L)]
  have hLag0 : knabeLagSum P 0 = knabeGlobalHamiltonian P := by
    unfold knabeLagSum knabeGlobalHamiltonian
    refine Finset.sum_congr rfl fun i _ => by simp [hProj i]
  rw [hMul, hSplit, hLag0]

private theorem gm_weighted_pair_sum {L n r : ℕ} (hLn : n < L) (hr1 : 1 ≤ r) (hrL : r < L) :
    (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
        (fun p => p.1 ≠ p.2 ∧ ((p.2 : ZMod L) - (p.1 : ZMod L)) = (r : ZMod L)),
        gmWeight n p.1 * gmWeight n p.2) =
      gmWeightAutocorr n r + gmWeightAutocorr n (L - r) := by
  have : NeZero L := ⟨by omega⟩
  let S := (Finset.range n ×ˢ Finset.range n).filter
      fun p => p.1 ≠ p.2 ∧ ((p.2 : ZMod L) - (p.1 : ZMod L)) = (r : ZMod L)
  let S₁ := (Finset.range n ×ˢ Finset.range n).filter fun p => p.2 = p.1 + r
  let S₂ := (Finset.range n ×ˢ Finset.range n).filter fun p => p.1 = p.2 + (L - r)
  have hUnion : S = S₁ ∪ S₂ := by
    ext ⟨a, b⟩
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨ha, hb⟩, hne, hmod⟩
      by_cases hlt : a < b
      · left
        refine ⟨⟨ha, hb⟩, ?_⟩
        have hcast : (((b - a : ℕ) : ZMod L)) = (r : ZMod L) := by
          rw [Nat.cast_sub (le_of_lt hlt)]; exact hmod
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hrL] at hval
        omega
      · right
        refine ⟨⟨ha, hb⟩, ?_⟩
        have hgt : b < a := by omega
        have hcast : (((a - b : ℕ) : ZMod L)) = ((L - r : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (le_of_lt hgt), Nat.cast_sub (le_of_lt hrL), ZMod.natCast_self, zero_sub]
          have hneg := congrArg Neg.neg hmod
          simpa using hneg
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
        omega
    · rintro (⟨⟨ha, hb⟩, hEq⟩ | ⟨⟨ha, hb⟩, hEq⟩)
      · refine ⟨⟨ha, hb⟩, by omega, ?_⟩
        rw [hEq, Nat.cast_add, add_sub_cancel_left]
      · refine ⟨⟨ha, hb⟩, by omega, ?_⟩
        rw [hEq, Nat.cast_add, Nat.cast_sub (le_of_lt hrL), ZMod.natCast_self, zero_sub]; ring
  have hDisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2
    omega
  have hSum₁ : ∑ p ∈ S₁, gmWeight n p.1 * gmWeight n p.2 = gmWeightAutocorr n r := by
    have hBij : S₁ = (Finset.range (n - r)).image (fun a => (a, a + r)) := by
      ext ⟨a, b⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hEq⟩; exact ⟨a, by omega, by simp [hEq]⟩
      · rintro ⟨x, hx, hpair⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨⟨by omega, by omega⟩, rfl⟩
    rw [hBij, Finset.sum_image]
    · rfl
    · intro x _ y _ hxy; exact (Prod.mk.inj hxy).1
  have hSum₂ : ∑ p ∈ S₂, gmWeight n p.1 * gmWeight n p.2 = gmWeightAutocorr n (L - r) := by
    have hBij : S₂ = (Finset.range (n - (L - r))).image (fun b => (b + (L - r), b)) := by
      ext ⟨a, b⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hEq⟩; exact ⟨b, by omega, by simp [hEq]⟩
      · rintro ⟨x, hx, hpair⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨⟨by omega, by omega⟩, rfl⟩
    rw [hBij, Finset.sum_image]
    · unfold gmWeightAutocorr
      refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    · intro x _ y _ hxy; exact (Prod.mk.inj hxy).2
  change ∑ p ∈ S, gmWeight n p.1 * gmWeight n p.2 = _
  rw [hUnion, Finset.sum_union hDisj, hSum₁, hSum₂]

private theorem gm_sum_block_sq_eq {d : Type*} [Fintype d] [DecidableEq d]
    {L n : ℕ} [NeZero L] (hLn : n < L)
    (P : ZMod L → Matrix d d ℂ) (hProj : ∀ i : ZMod L, P i * P i = P i) :
    (∑ i : ZMod L, gmWeightedBlock P n i * gmWeightedBlock P n i) =
      (gmWeightAutocorr n 0) • knabeGlobalHamiltonian P +
      ∑ r ∈ Finset.Ico 1 L,
        (gmWeightAutocorr n r + gmWeightAutocorr n (L - r)) • knabeLagSum P r := by
  have hEach : ∀ i : ZMod L,
      gmWeightedBlock P n i * gmWeightedBlock P n i =
        (∑ k ∈ Finset.range n, (gmWeight n k * gmWeight n k) • P (i + (k : ZMod L))) +
        ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 ≠ p.2),
          (gmWeight n p.1 * gmWeight n p.2) •
            (P (i + (p.1 : ZMod L)) * P (i + (p.2 : ZMod L))) := by
    intro i
    unfold gmWeightedBlock
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm]
    have hsmul_nat : ∀ (a b : ℕ) (M : Matrix d d ℂ),
        (((a : ℝ) * (b : ℝ)) • M) = (a * b) • M := by
      intro a b M; rw [← Nat.cast_mul, gm_real_nsmul_eq]
    simp_rw [hsmul_nat]
    rw [← Finset.sum_product']
    have hSplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.range n ×ˢ Finset.range n) (fun p => p.1 ≠ p.2)
      (fun p => (gmWeight n p.1 * gmWeight n p.2) •
        (P (i + (p.1 : ZMod L)) * P (i + (p.2 : ZMod L))))).symm
    rw [hSplit, add_comm]
    congr 1
    have hSet :
        (Finset.range n ×ˢ Finset.range n).filter (fun p => ¬ p.1 ≠ p.2) =
          (Finset.range n).image (fun k => (k, k)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_not, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨k, hk, hpair⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨⟨hk, hk⟩, rfl⟩
    rw [hSet, Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => by rw [hProj]
    · intro x _ y _ hxy; exact (Prod.mk.inj hxy).1
  simp_rw [hEach]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    have hDiag : ∀ k ∈ Finset.range n,
        (∑ i : ZMod L, (gmWeight n k * gmWeight n k) • P (i + (k : ZMod L))) =
          (gmWeight n k * gmWeight n k) • knabeGlobalHamiltonian P := by
      intro k _
      rw [← Finset.smul_sum, gm_zmod_sum_shift P (k : ZMod L)]; rfl
    rw [Finset.sum_congr rfl hDiag, gm_finset_sum_nsmul]
    rfl
  · rw [Finset.sum_comm]
    have hPairShift : ∀ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 ≠ p.2),
        (∑ i : ZMod L, (gmWeight n p.1 * gmWeight n p.2) •
            (P (i + (p.1 : ZMod L)) * P (i + (p.2 : ZMod L)))) =
          (gmWeight n p.1 * gmWeight n p.2) •
            ∑ i : ZMod L, P i * P (i + ((p.2 : ZMod L) - (p.1 : ZMod L))) := by
      intro p _
      rw [← Finset.smul_sum,
        ← gm_zmod_sum_shift (fun i => P i * P (i + ((p.2 : ZMod L) - (p.1 : ZMod L)))) (p.1 : ZMod L)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by congr 2; ring
    rw [Finset.sum_congr rfl hPairShift]
    let f : ℕ × ℕ → ℕ := fun p => ((p.2 : ZMod L) - (p.1 : ZMod L)).val
    have hMaps : ∀ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 ≠ p.2),
        f p ∈ Finset.Ico 1 L := by
      intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨ha, hb⟩, hne⟩ := hp
      rw [Finset.mem_Ico]
      refine ⟨?_, ZMod.val_lt _⟩
      by_contra h0
      dsimp only [f] at h0
      have hz : ((b : ZMod L) - (a : ZMod L)).val = 0 := by omega
      have hSub0 : (b : ZMod L) - (a : ZMod L) = 0 := by
        rw [← ZMod.natCast_zmod_val ((b : ZMod L) - (a : ZMod L)), hz, Nat.cast_zero]
      have hEqMod : (b : ZMod L) = (a : ZMod L) := sub_eq_zero.mp hSub0
      have hValEq := congrArg ZMod.val hEqMod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hValEq
      exact hne hValEq.symm
    rw [← Finset.sum_fiberwise_of_maps_to hMaps]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have hFiberEq :
        ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 ≠ p.2)).filter (fun p => f p = r) =
          (Finset.range n ×ˢ Finset.range n).filter
            (fun p => p.1 ≠ p.2 ∧ ((p.2 : ZMod L) - (p.1 : ZMod L)) = (r : ZMod L)) := by
      ext p
      simp only [Finset.mem_filter, f]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hfr⟩
        refine ⟨hp1, hp2, ?_⟩
        rw [← hfr, ZMod.natCast_zmod_val]
      · rintro ⟨hp1, hp2, hmod⟩
        refine ⟨⟨hp1, hp2⟩, ?_⟩
        rw [hmod, ZMod.val_natCast, Nat.mod_eq_of_lt hr.2]
    rw [hFiberEq]
    have hTermConst :
        ∀ p ∈ (Finset.range n ×ˢ Finset.range n).filter
            (fun p => p.1 ≠ p.2 ∧ ((p.2 : ZMod L) - (p.1 : ZMod L)) = (r : ZMod L)),
          (gmWeight n p.1 * gmWeight n p.2) •
            (∑ i : ZMod L, P i * P (i + ((p.2 : ZMod L) - (p.1 : ZMod L)))) =
          (gmWeight n p.1 * gmWeight n p.2) • knabeLagSum P r := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2.2]; rfl
    rw [Finset.sum_congr rfl hTermConst, gm_finset_sum_nsmul,
      gm_weighted_pair_sum hLn hr.1 hr.2]

private theorem gm_exact_operator_identity {d : Type*} [Fintype d] [DecidableEq d]
    {L n : ℕ} [NeZero L] (hn : 2 ≤ n) (hL2n : 2 * n ≤ L)
    (P : ZMod L → Matrix d d ℂ) (hProj : ∀ i : ZMod L, P i * P i = P i) :
    ((gmWeightAutocorr n 1 : ℕ) : ℝ) •
        (knabeGlobalHamiltonian P * knabeGlobalHamiltonian P) =
      (∑ i : ZMod L, (gmWeightedBlock P n i * gmWeightedBlock P n i - gmWeightedBlock P n i)) +
      gmCommutingRemainder P n := by
  have hLn : n < L := by omega
  have hL2 : 2 ≤ L := by omega
  rw [gm_real_nsmul_eq, gm_global_sq_eq_lag_sum hL2 P hProj, smul_add, Finset.smul_sum,
    Finset.sum_sub_distrib, gm_sum_block_sq_eq hLn P hProj, gm_sum_weighted_block_eq P n]
  have h01 := gmWeightAutocorr_zero_eq n
  rw [h01, add_nsmul]
  have hsub_cancel :
      (gmWeightAutocorr n 1 • knabeGlobalHamiltonian P +
        (∑ k ∈ Finset.range n, gmWeight n k) • knabeGlobalHamiltonian P +
        ∑ r ∈ Finset.Ico 1 L, (gmWeightAutocorr n r + gmWeightAutocorr n (L - r)) • knabeLagSum P r) -
      (∑ k ∈ Finset.range n, gmWeight n k) • knabeGlobalHamiltonian P =
      gmWeightAutocorr n 1 • knabeGlobalHamiltonian P +
        ∑ r ∈ Finset.Ico 1 L, (gmWeightAutocorr n r + gmWeightAutocorr n (L - r)) • knabeLagSum P r := by
    abel
  rw [hsub_cancel, add_assoc]
  congr 1
  unfold gmCommutingRemainder
  have hIco1 : Finset.Ico 1 L = insert 1 (insert (L - 1) (Finset.Ico 2 (L - 1))) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h1_not : 1 ∉ insert (L - 1) (Finset.Ico 2 (L - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hL1_not : L - 1 ∉ Finset.Ico 2 (L - 1) := by
    simp only [Finset.mem_Ico]; omega
  rw [hIco1, Finset.sum_insert h1_not, Finset.sum_insert hL1_not,
    Finset.sum_insert h1_not, Finset.sum_insert hL1_not]
  have ha_zero : ∀ r : ℕ, n ≤ r → gmWeightAutocorr n r = 0 := by
    intro r hr
    unfold gmWeightAutocorr
    rw [show n - r = 0 by omega, Finset.range_zero, Finset.sum_empty]
  have hc1 : gmWeightAutocorr n 1 + gmWeightAutocorr n (L - 1) = gmWeightAutocorr n 1 := by
    rw [ha_zero (L - 1) (by omega), add_zero]
  have hcL1 : gmWeightAutocorr n (L - 1) + gmWeightAutocorr n (L - (L - 1)) = gmWeightAutocorr n 1 := by
    rw [ha_zero (L - 1) (by omega), show L - (L - 1) = 1 by omega, zero_add]
  rw [hc1, hcL1, add_assoc, add_assoc, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Ico] at hr
  rw [← add_nsmul]
  congr 1
  have hle_sum : gmWeightAutocorr n r + gmWeightAutocorr n (L - r) ≤ gmWeightAutocorr n 1 := by
    by_cases hrn : r < n
    · rw [ha_zero (L - r) (by omega), add_zero]
      exact gmWeightAutocorr_le_one n r (by omega)
    · rw [ha_zero r (by omega), zero_add]
      exact gmWeightAutocorr_le_one n (L - r) (by omega)
  omega

private theorem gm_remainder_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {L n : ℕ} [NeZero L]
    (P : ZMod L → Matrix d d ℂ)
    (hProj : ∀ i : ZMod L, P i * P i = P i)
    (hHerm : ∀ i : ZMod L, (P i).IsHermitian)
    (hComm : ∀ i j : ZMod L, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → P i * P j = P j * P i) :
    (gmCommutingRemainder P n).PosSemidef := by
  unfold gmCommutingRemainder
  refine Matrix.posSemidef_sum _ fun r hr => ?_
  rw [Finset.mem_Ico] at hr
  refine gm_posSemidef_nsmul ?_ _
  unfold knabeLagSum
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  refine gm_posSemidef_commuting_proj_mul (hProj i) (hProj _) (hHerm i) (hHerm _) ?_
  refine hComm i (i + (r : ZMod L)) ?_ ?_ ?_
  · intro hEq
    have hEq' : ((r + 1 : ℕ) : ZMod L) = 0 := by
      have h1 : (r : ZMod L) = -1 := by
        have hsub : (i + (r : ZMod L)) - i = (i - 1) - i := congrArg (fun x => x - i) hEq
        have hL : (i + (r : ZMod L)) - i = (r : ZMod L) := by ring
        have hR : (i - 1) - i = (-1 : ZMod L) := by ring
        rw [hL, hR] at hsub
        exact hsub
      rw [Nat.cast_add, Nat.cast_one, h1, neg_add_cancel]
    have hVal := congrArg ZMod.val hEq'
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hVal
    omega
  · intro hEq
    have hEq' : (r : ZMod L) = 0 := by
      have := congrArg (fun x => x - i) hEq; simpa using this
    have hVal := congrArg ZMod.val hEq'
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hVal
    omega
  · intro hEq
    have hEq' : (r : ZMod L) = (1 : ℕ) := by
      have := congrArg (fun x => x - i) hEq; simpa using this
    have hVal := congrArg ZMod.val hEq'
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hVal
    omega

private theorem posSemidef_2x2_of_sylvester {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : A.IsHermitian)
    (ha : 0 < (A 0 0).re)
    (hdet : 0 ≤ (A 0 0).re * (A 1 1).re - ((A 0 1).re ^ 2 + (A 0 1).im ^ 2)) :
    A.PosSemidef := by
  have h00_im : (A 0 0).im = 0 := by
    have h := congrFun (congrFun hH.eq 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have h11_im : (A 1 1).im = 0 := by
    have h := congrFun (congrFun hH.eq 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have h10 : A 1 0 = starRingEnd ℂ (A 0 1) := by
    have h := congrFun (congrFun hH.eq 1) 0
    simpa only [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [Complex.nonneg_iff]
  have h10_re : (A 1 0).re = (A 0 1).re := by rw [h10, Complex.conj_re]
  have h10_im : (A 1 0).im = -(A 0 1).im := by rw [h10, Complex.conj_im]
  constructor
  · have hre :
        (star x ⬝ᵥ A *ᵥ x).re =
          (A 0 0).re * ((x 0).re ^ 2 + (x 0).im ^ 2) +
          (A 1 1).re * ((x 1).re ^ 2 + (x 1).im ^ 2) +
          2 * ((x 0).re * ((A 0 1).re * (x 1).re - (A 0 1).im * (x 1).im) +
               (x 0).im * ((A 0 1).im * (x 1).re + (A 0 1).re * (x 1).im)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, h00_im, h11_im, h10_re, h10_im]
      ring
    rw [hre]
    have hsq :
        (A 0 0).re *
          ((A 0 0).re * ((x 0).re ^ 2 + (x 0).im ^ 2) +
           (A 1 1).re * ((x 1).re ^ 2 + (x 1).im ^ 2) +
           2 * ((x 0).re * ((A 0 1).re * (x 1).re - (A 0 1).im * (x 1).im) +
                (x 0).im * ((A 0 1).im * (x 1).re + (A 0 1).re * (x 1).im))) =
        ((A 0 0).re * (x 0).re + (A 0 1).re * (x 1).re - (A 0 1).im * (x 1).im) ^ 2 +
        ((A 0 0).re * (x 0).im + (A 0 1).im * (x 1).re + (A 0 1).re * (x 1).im) ^ 2 +
        ((A 0 0).re * (A 1 1).re - ((A 0 1).re ^ 2 + (A 0 1).im ^ 2)) *
          ((x 1).re ^ 2 + (x 1).im ^ 2) := by ring
    have hmul_nn : 0 ≤ (A 0 0).re *
        ((A 0 0).re * ((x 0).re ^ 2 + (x 0).im ^ 2) +
         (A 1 1).re * ((x 1).re ^ 2 + (x 1).im ^ 2) +
         2 * ((x 0).re * ((A 0 1).re * (x 1).re - (A 0 1).im * (x 1).im) +
              (x 0).im * ((A 0 1).im * (x 1).re + (A 0 1).re * (x 1).im))) := by
      rw [hsq]
      nlinarith [sq_nonneg ((A 0 0).re * (x 0).re + (A 0 1).re * (x 1).re - (A 0 1).im * (x 1).im),
        sq_nonneg ((A 0 0).re * (x 0).im + (A 0 1).im * (x 1).re + (A 0 1).re * (x 1).im),
        sq_nonneg (x 1).re, sq_nonneg (x 1).im]
    exact nonneg_of_mul_nonneg_right hmul_nn ha
  · symm
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.add_re, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, h00_im, h11_im, h10_re, h10_im]
    ring

private theorem forall_zmod6 {P : ZMod 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : ZMod 6, P i := by
  intro i
  have hv := ZMod.val_lt i
  rw [← ZMod.natCast_zmod_val i]
  match h : i.val, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | _ + 6, hlt => omega

private theorem gmWitnessProj_0 : gmWitnessProj 0 = !![(1 : ℂ), 0; 0, 0] := rfl
private theorem gmWitnessProj_1 :
    gmWitnessProj 1 = !![(400 / 841 : ℂ), 420 / 841; 420 / 841, 441 / 841] := by
  have h1 : (1 : ZMod 6).val = 1 := by decide
  unfold gmWitnessProj
  rw [h1]
  ext a b; fin_cases a <;> fin_cases b <;> (simp; ring)
private theorem gmWitnessProj_2 : gmWitnessProj 2 = 0 := rfl
private theorem gmWitnessProj_3 : gmWitnessProj 3 = 0 := rfl
private theorem gmWitnessProj_4 : gmWitnessProj 4 = 0 := rfl
private theorem gmWitnessProj_5 : gmWitnessProj 5 = 0 := rfl

private theorem gmLocalHamiltonian_3 (P : ZMod 6 → Matrix (Fin 2) (Fin 2) ℂ) (i : ZMod 6) :
    gmLocalHamiltonian P 3 i =
      (1 / 12 : ℝ) • ((3 : ℝ) • P i + (4 : ℝ) • P (i + 1) + (3 : ℝ) • P (i + 2)) := by
  unfold gmLocalHamiltonian gmWeightedBlock gmWeight
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  norm_num

private theorem gmWitnessProj_properties :
    (∀ i : ZMod 6, gmWitnessProj i * gmWitnessProj i = gmWitnessProj i) ∧
    (∀ i : ZMod 6, (gmWitnessProj i).IsHermitian) ∧
    (∀ i j : ZMod 6, j ≠ i - 1 → j ≠ i → j ≠ i + 1 →
      gmWitnessProj i * gmWitnessProj j = gmWitnessProj j * gmWitnessProj i) ∧
    (∀ γ : ℝ,
      (∀ i : ZMod 6,
        (knabeLocalHamiltonian gmWitnessProj 3 i * knabeLocalHamiltonian gmWitnessProj 3 i -
          γ • knabeLocalHamiltonian gmWitnessProj 3 i).PosSemidef) →
      γ ≤ 9 / 29) ∧
    (∀ i : ZMod 6,
      (gmLocalHamiltonian gmWitnessProj 3 i * gmLocalHamiltonian gmWitnessProj 3 i -
        (7 / 80 : ℝ) • gmLocalHamiltonian gmWitnessProj 3 i).PosSemidef) := by
  have hProj : ∀ i : ZMod 6, gmWitnessProj i * gmWitnessProj i = gmWitnessProj i := by
    refine forall_zmod6 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [gmWitnessProj_0]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [gmWitnessProj_1]; ext a b; fin_cases a <;> fin_cases b <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    · rw [gmWitnessProj_2, zero_mul]
    · rw [gmWitnessProj_3, zero_mul]
    · rw [gmWitnessProj_4, zero_mul]
    · rw [gmWitnessProj_5, zero_mul]
  have hHerm : ∀ i : ZMod 6, (gmWitnessProj i).IsHermitian := by
    refine forall_zmod6 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [gmWitnessProj_0]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]
    · rw [gmWitnessProj_1]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]
    · rw [gmWitnessProj_2]; exact Matrix.isHermitian_zero
    · rw [gmWitnessProj_3]; exact Matrix.isHermitian_zero
    · rw [gmWitnessProj_4]; exact Matrix.isHermitian_zero
    · rw [gmWitnessProj_5]; exact Matrix.isHermitian_zero
  have hComm : ∀ i j : ZMod 6, j ≠ i - 1 → j ≠ i → j ≠ i + 1 →
      gmWitnessProj i * gmWitnessProj j = gmWitnessProj j * gmWitnessProj i := by
    refine forall_zmod6 ?_ ?_ ?_ ?_ ?_ ?_
    · refine forall_zmod6 ?_ ?_ ?_ ?_ ?_ ?_
      · intro _ h2 _; exact (h2 rfl).elim
      · intro _ _ h3; exact (h3 (by decide)).elim
      · intro _ _ _; rw [gmWitnessProj_2, mul_zero, zero_mul]
      · intro _ _ _; rw [gmWitnessProj_3, mul_zero, zero_mul]
      · intro _ _ _; rw [gmWitnessProj_4, mul_zero, zero_mul]
      · intro h1 _ _; exact (h1 (by decide)).elim
    · refine forall_zmod6 ?_ ?_ ?_ ?_ ?_ ?_
      · intro h1 _ _; exact (h1 (by decide)).elim
      · intro _ h2 _; exact (h2 rfl).elim
      · intro _ _ h3; exact (h3 (by decide)).elim
      · intro _ _ _; rw [gmWitnessProj_3, mul_zero, zero_mul]
      · intro _ _ _; rw [gmWitnessProj_4, mul_zero, zero_mul]
      · intro _ _ _; rw [gmWitnessProj_5, mul_zero, zero_mul]
    · intro j _ _ _; rw [gmWitnessProj_2, zero_mul, mul_zero]
    · intro j _ _ _; rw [gmWitnessProj_3, zero_mul, mul_zero]
    · intro j _ _ _; rw [gmWitnessProj_4, zero_mul, mul_zero]
    · intro j _ _ _; rw [gmWitnessProj_5, zero_mul, mul_zero]
  have hKnabe_fail : ∀ γ : ℝ,
      (∀ i : ZMod 6,
        (knabeLocalHamiltonian gmWitnessProj 3 i * knabeLocalHamiltonian gmWitnessProj 3 i -
          γ • knabeLocalHamiltonian gmWitnessProj 3 i).PosSemidef) →
      γ ≤ 9 / 29 := by
    intro γ hK
    have h0 := (hK 0).re_dotProduct_nonneg ![(3 : ℂ), -7]
    have hloc0 : knabeLocalHamiltonian gmWitnessProj 3 0 = gmWitnessProj 0 + gmWitnessProj 1 := by
      unfold knabeLocalHamiltonian
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add]
      have h00 : (0 : ZMod 6) + (0 : ℕ) = 0 := by decide
      have h01 : (0 : ZMod 6) + (1 : ℕ) = 1 := by decide
      have h02 : (0 : ZMod 6) + (2 : ℕ) = 2 := by decide
      rw [h00, h01, h02, gmWitnessProj_2, add_zero]
    have heig : (gmWitnessProj 0 + gmWitnessProj 1) *ᵥ ![(3 : ℂ), -7] =
        (((9 / 29 : ℝ) : ℂ)) • ![(3 : ℂ), -7] := by
      rw [gmWitnessProj_0, gmWitnessProj_1]
      ext a; fin_cases a <;>
        (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
    have hmul2 :
        ((gmWitnessProj 0 + gmWitnessProj 1) * (gmWitnessProj 0 + gmWitnessProj 1)) *ᵥ ![(3 : ℂ), -7] =
          (((9 / 29 * (9 / 29) : ℝ) : ℂ)) • ![(3 : ℂ), -7] := by
      rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul]
      simp [Complex.ofReal_mul]
    rw [hloc0, Matrix.sub_mulVec, hmul2, gm_real_smul_eq_complex_smul, Matrix.smul_mulVec, heig,
      smul_smul, ← sub_smul, dotProduct_smul, smul_eq_mul] at h0
    have hdot : star ![(3 : ℂ), -7] ⬝ᵥ ![(3 : ℂ), -7] = (58 : ℂ) := by
      simp [dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
    rw [hdot] at h0
    change 0 ≤ Complex.re _ at h0
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.mul_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at h0
    linarith
  have hGM_local : ∀ i : ZMod 6,
      (gmLocalHamiltonian gmWitnessProj 3 i * gmLocalHamiltonian gmWitnessProj 3 i -
        (7 / 80 : ℝ) • gmLocalHamiltonian gmWitnessProj 3 i).PosSemidef := by
    have h0_eq : gmLocalHamiltonian gmWitnessProj 3 0 =
        ((1 / 12 : ℝ) • ((3 : ℝ) • gmWitnessProj 0 + (4 : ℝ) • gmWitnessProj 1)) := by
      rw [gmLocalHamiltonian_3]
      have h01 : (0 : ZMod 6) + 1 = 1 := by decide
      have h02 : (0 : ZMod 6) + 2 = 2 := by decide
      rw [h01, h02, gmWitnessProj_2, smul_zero, add_zero]
    have h5_eq : gmLocalHamiltonian gmWitnessProj 3 5 =
        ((1 / 12 : ℝ) • ((4 : ℝ) • gmWitnessProj 0 + (3 : ℝ) • gmWitnessProj 1)) := by
      rw [gmLocalHamiltonian_3]
      have h51 : (5 : ZMod 6) + 1 = 0 := by decide
      have h52 : (5 : ZMod 6) + 2 = 1 := by decide
      rw [h51, h52, gmWitnessProj_5, smul_zero, zero_add]
    have h1_eq : gmLocalHamiltonian gmWitnessProj 3 1 = ((1 / 4 : ℝ) • gmWitnessProj 1) := by
      rw [gmLocalHamiltonian_3]
      have h11 : (1 : ZMod 6) + 1 = 2 := by decide
      have h12 : (1 : ZMod 6) + 2 = 3 := by decide
      rw [h11, h12, gmWitnessProj_2, gmWitnessProj_3, smul_zero, smul_zero, add_zero, add_zero,
        smul_smul]
      congr 1; norm_num
    have h4_eq : gmLocalHamiltonian gmWitnessProj 3 4 = ((1 / 4 : ℝ) • gmWitnessProj 0) := by
      rw [gmLocalHamiltonian_3]
      have h41 : (4 : ZMod 6) + 1 = 5 := by decide
      have h42 : (4 : ZMod 6) + 2 = 0 := by decide
      rw [h41, h42, gmWitnessProj_4, gmWitnessProj_5, smul_zero, smul_zero, zero_add, zero_add,
        smul_smul]
      congr 1; norm_num
    have h2_eq : gmLocalHamiltonian gmWitnessProj 3 2 = 0 := by
      rw [gmLocalHamiltonian_3]
      have h21 : (2 : ZMod 6) + 1 = 3 := by decide
      have h22 : (2 : ZMod 6) + 2 = 4 := by decide
      rw [h21, h22, gmWitnessProj_2, gmWitnessProj_3, gmWitnessProj_4]
      simp only [smul_zero, add_zero]
    have h3_eq : gmLocalHamiltonian gmWitnessProj 3 3 = 0 := by
      rw [gmLocalHamiltonian_3]
      have h31 : (3 : ZMod 6) + 1 = 4 := by decide
      have h32 : (3 : ZMod 6) + 2 = 5 := by decide
      rw [h31, h32, gmWitnessProj_3, gmWitnessProj_4, gmWitnessProj_5]
      simp only [smul_zero, add_zero]
    have hproj_psd : ∀ j : ZMod 6,
        (((1 / 4 : ℝ) • gmWitnessProj j) * ((1 / 4 : ℝ) • gmWitnessProj j) -
          (7 / 80 : ℝ) • ((1 / 4 : ℝ) • gmWitnessProj j)).PosSemidef := by
      intro j
      have hEq :
          (((1 / 4 : ℝ) • gmWitnessProj j) * ((1 / 4 : ℝ) • gmWitnessProj j) -
            (7 / 80 : ℝ) • ((1 / 4 : ℝ) • gmWitnessProj j)) =
          ((13 / 320 : ℝ) • ((gmWitnessProj j)ᴴ * gmWitnessProj j)) := by
        rw [smul_mul_smul_comm, hProj j, smul_smul, ← sub_smul, (hHerm j).eq, hProj j]
        congr 1; norm_num
      rw [hEq]
      exact gm_posSemidef_real_smul (Matrix.posSemidef_conjTranspose_mul_self _) (by norm_num)
    refine forall_zmod6 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h0_eq, gmWitnessProj_0, gmWitnessProj_1]
      refine posSemidef_2x2_of_sylvester ?_ ?_ ?_
      · ext a b; fin_cases a <;> fin_cases b <;>
          (simp [Matrix.conjTranspose_apply]; try ring)
      · simp; norm_num
      · simp; norm_num
    · rw [h1_eq]; exact hproj_psd 1
    · rw [h2_eq]; simpa using (Matrix.PosSemidef.zero (n := Fin 2) (R := ℂ))
    · rw [h3_eq]; simpa using (Matrix.PosSemidef.zero (n := Fin 2) (R := ℂ))
    · rw [h4_eq]; exact hproj_psd 0
    · rw [h5_eq, gmWitnessProj_0, gmWitnessProj_1]
      refine posSemidef_2x2_of_sylvester ?_ ?_ ?_
      · ext a b; fin_cases a <;> fin_cases b <;>
          (simp [Matrix.conjTranspose_apply]; try ring)
      · simp; norm_num
      · simp; norm_num
  exact ⟨hProj, hHerm, hComm, hKnabe_fail, hGM_local⟩

end GossetMozgunovHelpers

/--
**Theorem 3 (`thm_weyl_perturbation_gap_stability_and_gosset_mozgunov_bootstrap`).**
Combines exact finite-dimensional Hermitian spectral perturbation theory with the quadratic
Gosset-Mozgunov frustration-free spectral-gap bootstrap:
- **Part A (Weyl Spectral-Gap Perturbation Stability)**: For any `d : ℕ` and any Hermitian matrices
  `H, V : Matrix (Fin d) (Fin d) ℂ`:
  1. Every ordered eigenvalue `λ_k` (`k : Fin (Fintype.card (Fin d))`) and every indexed
     eigenvalue (`k : Fin d`) satisfies `|λ_k(H + V) - λ_k(H)| ≤ l2OpNorm V`.
  2. Unconditional spectral-gap stability: for any spectral gap `Δ > 0` separating two levels
     `k₁, k₂` (`Δ ≤ λ_{k₁}(H) - λ_{k₂}(H)`) with `2 * l2OpNorm V < Δ`, the perturbed operator
     `H + V` remains strictly gapped with `λ_{k₁}(H + V) - λ_{k₂}(H + V) ≥ Δ - 2 * l2OpNorm V > 0`.
  3. Ground-state sector stability: if `H` has ground-state energy `E₀` with gap `Δ > 0` above `E₀`
     (`∀ j, λ_j(H) = E₀ ∨ E₀ + Δ ≤ λ_j(H)`) and `2 * l2OpNorm V < Δ`, then every perturbed
     ground-sector eigenvalue lies in `[E₀ - ‖V‖, E₀ + ‖V‖]` and every perturbed excited-sector
     eigenvalue lies at least `Δ - 2 * l2OpNorm V > 0` strictly above it.
- **Part B (Gosset-Mozgunov `1 / (n (n + 1))` Frustration-Free Gap Bootstrap)**: For any periodic
  chain `ZMod L` (`n ≥ 2`, `L ≥ 2 n`) of nearest-neighbor-overlapping orthogonal projections
  `P : ZMod L → Matrix d d ℂ`:
  1. Exact parabolic-weighted operator identity `S_1 • H_L^2 = ∑_i (B_{n,i}^2 - B_{n,i}) + Q_GM`
     with `Q_GM.PosSemidef`.
  2. Whenever every normalized parabolic local Hamiltonian satisfies
     `h̃_{n,i}^2 ⪰ γ • h̃_{n,i}`, the global Hamiltonian satisfies
     `H_L^2 ⪰ ((5 n (n + 1) / ((n - 1)(n + 3))) * (γ - 1 / (n (n + 1)))) • H_L` in the Loewner
     order, and every positive eigenvalue `E > 0` of `H_L` satisfies BOTH this sharp bound and
     `(n / (n + 1)) * (γ - 1 / (n (n + 1))) ≤ E` (when `γ ≥ 1 / (n (n + 1))`).
  3. Strict quadratic threshold improvement `1 / (n (n + 1)) < 1 / n` for all `n ≥ 2`.
  4. Explicit rational witness `gmWitnessProj` on `ZMod 6` (`n = 3`) in the gap regime
     `1 / (3 * 4) < 7 / 80 ≤ 1 / 3` where classical Knabe gives no bound (`γ_3 ≤ 9 / 29 < 1 / 3`)
     while Gosset-Mozgunov certifies an explicit positive global gap `1 / 48 ≤ E`.
-/
theorem thm_weyl_perturbation_gap_stability_and_gosset_mozgunov_bootstrap :
    -- Part A: Weyl eigenvalue perturbation & unconditional spectral-gap persistence
    (∀ (d : ℕ) (H V : Matrix (Fin d) (Fin d) ℂ)
      (hH : H.IsHermitian) (hV : V.IsHermitian),
      (∀ k : Fin d, |(hH.add hV).eigenvalues k - hH.eigenvalues k| ≤ l2OpNorm V) ∧
      (∀ k : Fin (Fintype.card (Fin d)),
        |(hH.add hV).eigenvalues₀ k - hH.eigenvalues₀ k| ≤ l2OpNorm V) ∧
      (∀ (k₁ k₂ : Fin (Fintype.card (Fin d))) (Δ : ℝ),
        Δ ≤ hH.eigenvalues₀ k₁ - hH.eigenvalues₀ k₂ →
        2 * l2OpNorm V < Δ →
        0 < Δ - 2 * l2OpNorm V ∧
        Δ - 2 * l2OpNorm V ≤ (hH.add hV).eigenvalues₀ k₁ - (hH.add hV).eigenvalues₀ k₂) ∧
      (∀ (E₀ Δ : ℝ),
        (∀ k : Fin d, hH.eigenvalues k = E₀ ∨ E₀ + Δ ≤ hH.eigenvalues k) →
        2 * l2OpNorm V < Δ →
        ∀ k_g k_e : Fin d, hH.eigenvalues k_g = E₀ → E₀ + Δ ≤ hH.eigenvalues k_e →
          0 < Δ - 2 * l2OpNorm V ∧
          Δ - 2 * l2OpNorm V ≤ (hH.add hV).eigenvalues k_e - (hH.add hV).eigenvalues k_g)) ∧
    -- Part B: Gosset-Mozgunov quadratic `1/(n(n+1))` frustration-free gap bootstrap
    (∀ (d : Type) [Fintype d] [DecidableEq d]
      (L n : ℕ) [NeZero L], 2 ≤ n → 2 * n ≤ L →
      ∀ (P : ZMod L → Matrix d d ℂ),
      (∀ i : ZMod L, P i * P i = P i) →
      (∀ i : ZMod L, (P i).IsHermitian) →
      (∀ i j : ZMod L, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → P i * P j = P j * P i) →
      ∀ (γ : ℝ),
      (∀ i : ZMod L,
        (gmLocalHamiltonian P n i * gmLocalHamiltonian P n i -
          γ • gmLocalHamiltonian P n i).PosSemidef) →
      let δ_GM : ℝ :=
        ((5 * (n : ℝ) * ((n : ℝ) + 1)) / (((n : ℝ) - 1) * ((n : ℝ) + 3))) *
          (γ - 1 / ((n : ℝ) * ((n : ℝ) + 1)))
      (((gmWeightAutocorr n 1 : ℕ) : ℝ) •
          (knabeGlobalHamiltonian P * knabeGlobalHamiltonian P) =
        (∑ i : ZMod L, (gmWeightedBlock P n i * gmWeightedBlock P n i - gmWeightedBlock P n i)) +
        gmCommutingRemainder P n) ∧
      (gmCommutingRemainder P n).PosSemidef ∧
      (knabeGlobalHamiltonian P * knabeGlobalHamiltonian P -
        δ_GM • knabeGlobalHamiltonian P).PosSemidef ∧
      (∀ (E : ℝ) (ψ : d → ℂ), ψ ≠ 0 → 0 < E →
        knabeGlobalHamiltonian P *ᵥ ψ = (E : ℂ) • ψ →
        δ_GM ≤ E ∧
        (1 / ((n : ℝ) * ((n : ℝ) + 1)) ≤ γ →
          ((n : ℝ) / ((n : ℝ) + 1)) * (γ - 1 / ((n : ℝ) * ((n : ℝ) + 1))) ≤ E)) ∧
      (1 / ((n : ℝ) * ((n : ℝ) + 1)) < 1 / (n : ℝ)) ∧
      (1 / ((n : ℝ) * ((n : ℝ) + 1)) < γ → 0 < δ_GM)) ∧
    -- Part B explicit separation witness on `ZMod 6`, `n = 3`
    ((∀ i : ZMod 6, gmWitnessProj i * gmWitnessProj i = gmWitnessProj i) ∧
     (∀ i : ZMod 6, (gmWitnessProj i).IsHermitian) ∧
     (∀ i j : ZMod 6, j ≠ i - 1 → j ≠ i → j ≠ i + 1 →
       gmWitnessProj i * gmWitnessProj j = gmWitnessProj j * gmWitnessProj i) ∧
     (1 / ((3 : ℝ) * (3 + 1)) < (7 / 80 : ℝ) ∧ (7 / 80 : ℝ) ≤ 1 / (3 : ℝ)) ∧
     (∀ γ : ℝ,
       (∀ i : ZMod 6,
         (knabeLocalHamiltonian gmWitnessProj 3 i * knabeLocalHamiltonian gmWitnessProj 3 i -
           γ • knabeLocalHamiltonian gmWitnessProj 3 i).PosSemidef) →
       γ < 1 / (3 : ℝ)) ∧
     (∀ (E : ℝ) (ψ : Fin 2 → ℂ), ψ ≠ 0 → 0 < E →
       knabeGlobalHamiltonian gmWitnessProj *ᵥ ψ = (E : ℂ) • ψ →
       (1 / 48 : ℝ) ≤ E)) := by
  have hPartB :
      ∀ (d : Type) [Fintype d] [DecidableEq d]
        (L n : ℕ) [NeZero L], 2 ≤ n → 2 * n ≤ L →
        ∀ (P : ZMod L → Matrix d d ℂ),
        (∀ i : ZMod L, P i * P i = P i) →
        (∀ i : ZMod L, (P i).IsHermitian) →
        (∀ i j : ZMod L, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → P i * P j = P j * P i) →
        ∀ (γ : ℝ),
        (∀ i : ZMod L,
          (gmLocalHamiltonian P n i * gmLocalHamiltonian P n i -
            γ • gmLocalHamiltonian P n i).PosSemidef) →
        let δ_GM : ℝ :=
          ((5 * (n : ℝ) * ((n : ℝ) + 1)) / (((n : ℝ) - 1) * ((n : ℝ) + 3))) *
            (γ - 1 / ((n : ℝ) * ((n : ℝ) + 1)))
        (((gmWeightAutocorr n 1 : ℕ) : ℝ) •
            (knabeGlobalHamiltonian P * knabeGlobalHamiltonian P) =
          (∑ i : ZMod L, (gmWeightedBlock P n i * gmWeightedBlock P n i - gmWeightedBlock P n i)) +
          gmCommutingRemainder P n) ∧
        (gmCommutingRemainder P n).PosSemidef ∧
        (knabeGlobalHamiltonian P * knabeGlobalHamiltonian P -
          δ_GM • knabeGlobalHamiltonian P).PosSemidef ∧
        (∀ (E : ℝ) (ψ : d → ℂ), ψ ≠ 0 → 0 < E →
          knabeGlobalHamiltonian P *ᵥ ψ = (E : ℂ) • ψ →
          δ_GM ≤ E ∧
          (1 / ((n : ℝ) * ((n : ℝ) + 1)) ≤ γ →
            ((n : ℝ) / ((n : ℝ) + 1)) * (γ - 1 / ((n : ℝ) * ((n : ℝ) + 1))) ≤ E)) ∧
        (1 / ((n : ℝ) * ((n : ℝ) + 1)) < 1 / (n : ℝ)) ∧
        (1 / ((n : ℝ) * ((n : ℝ) + 1)) < γ → 0 < δ_GM) := by
    intro d _ _ L n _ hn hL2n P hProj hHerm hComm γ hLocal
    dsimp only
    let H := knabeGlobalHamiltonian P
    let cN : ℝ := (n : ℝ) * ((n : ℝ) + 1)
    let δ_GM : ℝ :=
      ((5 * (n : ℝ) * ((n : ℝ) + 1)) / (((n : ℝ) - 1) * ((n : ℝ) + 3))) *
        (γ - 1 / ((n : ℝ) * ((n : ℝ) + 1)))
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn1p_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have hn3_pos : (0 : ℝ) < (n : ℝ) + 3 := by linarith
    have hcN_pos : (0 : ℝ) < cN := mul_pos hn_pos hn1p_pos
    have hId := gm_exact_operator_identity hn hL2n P hProj
    have hQpsd := gm_remainder_posSemidef (n := n) P hProj hHerm hComm
    -- Scale local gap `(h̃_{n,i}^2 - γ h̃_{n,i}).PosSemidef` by `(n(n+1))^2 > 0`.
    have hB_local : ∀ i : ZMod L,
        (gmWeightedBlock P n i * gmWeightedBlock P n i -
          (γ * cN) • gmWeightedBlock P n i).PosSemidef := by
      intro i
      have hsc := gm_posSemidef_real_smul (hLocal i) (sq_nonneg cN)
      have heq : cN ^ 2 • (gmLocalHamiltonian P n i * gmLocalHamiltonian P n i -
            γ • gmLocalHamiltonian P n i) =
          gmWeightedBlock P n i * gmWeightedBlock P n i - (γ * cN) • gmWeightedBlock P n i := by
        have hcast : ((n * (n + 1) : ℕ) : ℝ) = cN := by push_cast; rfl
        simp only [gmLocalHamiltonian, hcast, smul_sub, smul_mul_smul_comm, smul_smul]
        congr 1
        · have h1 : cN ^ 2 * (cN⁻¹ * cN⁻¹) = 1 := by field_simp [ne_of_gt hcN_pos]
          rw [h1, one_smul]
        · congr 1
          field_simp [ne_of_gt hcN_pos]
      rwa [heq] at hsc
    have hSumB_psd :
        (∑ i : ZMod L, (gmWeightedBlock P n i * gmWeightedBlock P n i -
            (γ * cN) • gmWeightedBlock P n i)).PosSemidef :=
      Matrix.posSemidef_sum _ fun i _ => hB_local i
    have hS1_real : ((gmWeightAutocorr n 1 : ℕ) : ℝ) =
        (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) - 1) * ((n : ℝ) + 3) / 30 := by
      have hnat := gmWeightAutocorr_one_closed n (by omega)
      have hcast : (30 : ℝ) * ((gmWeightAutocorr n 1 : ℕ) : ℝ) =
          (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n - 1 : ℕ) : ℝ) * ((n : ℝ) + 3) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
      linarith
    have hW_real : ((∑ k ∈ Finset.range n, gmWeight n k : ℕ) : ℝ) =
        (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 := by
      have hnat := gmWeight_sum_closed n
      have hcast : (6 : ℝ) * ((∑ k ∈ Finset.range n, gmWeight n k : ℕ) : ℝ) =
          (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
        exact_mod_cast hnat
      linarith
    have hS1_pos : (0 : ℝ) < ((gmWeightAutocorr n 1 : ℕ) : ℝ) := by
      rw [hS1_real]; positivity
    have hScaleAlg :
        ((gmWeightAutocorr n 1 : ℕ) : ℝ) • (H * H - δ_GM • H) =
          (∑ i : ZMod L, (gmWeightedBlock P n i * gmWeightedBlock P n i -
              (γ * cN) • gmWeightedBlock P n i)) + gmCommutingRemainder P n := by
      have hcoef :
          ((gmWeightAutocorr n 1 : ℕ) : ℝ) * δ_GM =
            ((∑ k ∈ Finset.range n, gmWeight n k : ℕ) : ℝ) * (γ * cN - 1) := by
        rw [hS1_real, hW_real]
        dsimp only [δ_GM, cN]
        field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos, ne_of_gt hn1p_pos, ne_of_gt hn3_pos]
        ring
      have hDiff :
          (∑ i : ZMod L, (gmWeightedBlock P n i * gmWeightedBlock P n i - gmWeightedBlock P n i)) -
          (∑ i : ZMod L, (gmWeightedBlock P n i * gmWeightedBlock P n i -
              (γ * cN) • gmWeightedBlock P n i)) =
          (((∑ k ∈ Finset.range n, gmWeight n k : ℕ) : ℝ) * (γ * cN - 1)) • H := by
        rw [← Finset.sum_sub_distrib]
        have hTerm : ∀ i : ZMod L,
            (gmWeightedBlock P n i * gmWeightedBlock P n i - gmWeightedBlock P n i) -
            (gmWeightedBlock P n i * gmWeightedBlock P n i - (γ * cN) • gmWeightedBlock P n i) =
            (γ * cN - 1) • gmWeightedBlock P n i := by
          intro i; rw [sub_smul, one_smul]; abel
        simp_rw [hTerm, ← Finset.smul_sum, gm_sum_weighted_block_eq P n, ← gm_real_nsmul_eq,
          smul_smul, mul_comm]
        rfl
      have hMain :
          ((gmWeightAutocorr n 1 : ℕ) : ℝ) • (H * H) =
            (∑ i : ZMod L, (gmWeightedBlock P n i * gmWeightedBlock P n i -
                (γ * cN) • gmWeightedBlock P n i)) +
            (((∑ k ∈ Finset.range n, gmWeight n k : ℕ) : ℝ) * (γ * cN - 1)) • H +
            gmCommutingRemainder P n := by
        rw [hId, ← hDiff]; abel
      rw [smul_sub, smul_smul, hcoef, hMain]; abel
    have hGlobalPsd : (H * H - δ_GM • H).PosSemidef := by
      have hEq : H * H - δ_GM • H =
          (((gmWeightAutocorr n 1 : ℕ) : ℝ)⁻¹) •
            (((gmWeightAutocorr n 1 : ℕ) : ℝ) • (H * H - δ_GM • H)) := by
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hS1_pos), one_smul]
      rw [hEq, hScaleAlg]
      exact gm_posSemidef_real_smul (hSumB_psd.add hQpsd) (inv_nonneg.mpr (le_of_lt hS1_pos))
    have hThresh : 1 / ((n : ℝ) * ((n : ℝ) + 1)) < 1 / (n : ℝ) := by
      rw [div_lt_div_iff₀ hcN_pos hn_pos]
      nlinarith
    have hFrac_pos : 0 < (5 * (n : ℝ) * ((n : ℝ) + 1)) / (((n : ℝ) - 1) * ((n : ℝ) + 3)) := by
      positivity
    have hFrac_ge : (n : ℝ) / ((n : ℝ) + 1) ≤
        (5 * (n : ℝ) * ((n : ℝ) + 1)) / (((n : ℝ) - 1) * ((n : ℝ) + 3)) := by
      rw [div_le_div_iff₀ hn1p_pos (mul_pos hn1_pos hn3_pos)]
      nlinarith
    refine ⟨hId, hQpsd, hGlobalPsd, ?_, hThresh, fun hγ => mul_pos hFrac_pos (sub_pos.mpr hγ)⟩
    intro E ψ hψ hE hEig
    have hNonneg := hGlobalPsd.re_dotProduct_nonneg ψ
    have hMul2 : (H * H) *ᵥ ψ = ((E * E : ℝ) : ℂ) • ψ := by
      rw [← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul, hEig, smul_smul]
      simp [Complex.ofReal_mul]
    have hEval : (H * H - δ_GM • H) *ᵥ ψ = ((E * E - δ_GM * E : ℝ) : ℂ) • ψ := by
      rw [Matrix.sub_mulVec, hMul2, gm_real_smul_eq_complex_smul, Matrix.smul_mulVec, hEig,
        smul_smul, ← sub_smul]
      congr 1; push_cast; ring
    rw [hEval, dotProduct_smul, smul_eq_mul] at hNonneg
    have hRe : (((E * E - δ_GM * E : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ)).re =
        (E * E - δ_GM * E) * (star ψ ⬝ᵥ ψ).re := by simp [Complex.mul_re]
    change 0 ≤ (((E * E - δ_GM * E : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ)).re at hNonneg
    rw [hRe] at hNonneg
    have hNormPos := gm_star_dotProduct_self_re_pos hψ
    have hProdNonneg : 0 ≤ E * (E - δ_GM) := by
      have : 0 ≤ E * E - δ_GM * E := nonneg_of_mul_nonneg_left hNonneg hNormPos
      linarith
    have hE_ge : δ_GM ≤ E := by
      have : 0 ≤ E - δ_GM := nonneg_of_mul_nonneg_right hProdNonneg hE
      linarith
    refine ⟨hE_ge, fun hγ_ge => le_trans ?_ hE_ge⟩
    exact mul_le_mul_of_nonneg_right hFrac_ge (sub_nonneg.mpr hγ_ge)
  refine ⟨?_, hPartB, ?_⟩
  · -- Part A: Weyl eigenvalue perturbation & spectral-gap stability
    intro d H V hH hV
    have h0 := weyl_eigenvalues₀_abs_sub_le hH hV
    have h_idx : ∀ k : Fin d, |(hH.add hV).eigenvalues k - hH.eigenvalues k| ≤ l2OpNorm V := by
      intro k
      exact h0 ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm k)
    refine ⟨h_idx, h0, ?_, ?_⟩
    · intro k₁ k₂ Δ hgap hsmall
      have h1 := abs_le.mp (h0 k₁)
      have h2 := abs_le.mp (h0 k₂)
      exact ⟨by linarith, by linarith⟩
    · intro E₀ Δ _ hsmall k_g k_e hg he
      have h1 := abs_le.mp (h_idx k_g)
      have h2 := abs_le.mp (h_idx k_e)
      exact ⟨by linarith, by linarith⟩
  · -- Part B explicit separation witness on `ZMod 6`, `n = 3`
    obtain ⟨hProj, hHerm, hComm, hKnabe, hGM⟩ := gmWitnessProj_properties
    have hB := hPartB (Fin 2) 6 3 (by omega) (by omega) gmWitnessProj hProj hHerm hComm
      (7 / 80 : ℝ) hGM
    refine ⟨hProj, hHerm, hComm, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · intro γ hK
      have hle := hKnabe γ hK
      linarith
    · intro E ψ hψ hE hEig
      have hle := (hB.2.2.2.1 E ψ hψ hE hEig).1
      have hval :
          ((5 * (3 : ℝ) * ((3 : ℝ) + 1)) / (((3 : ℝ) - 1) * ((3 : ℝ) + 3))) *
            ((7 / 80 : ℝ) - 1 / ((3 : ℝ) * ((3 : ℝ) + 1))) = (1 / 48 : ℝ) := by norm_num
      linarith

/-! ## Section 4: `ZMod 3` Homological Product Codes, Künneth Formula, Distance, and 4D Energy Barrier -/

open scoped Work.CliffordSpin10TrialityAndModularHomology

/-- Hamming weight of a `ZMod 3` matrix (count of nonzero entries). -/
def matHammingWeight {a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod 3)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b => A p.1 p.2 ≠ 0).card

/-- Hamming weight of a hypergraph-product 1-chain `(U, V)`. -/
def hgpWeight {m₁ r₁ m₂ r₂ : ℕ}
    (c : Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) : ℕ :=
  matHammingWeight c.1 + matHammingWeight c.2

/-- Explicit bijection `Fin a × Fin b ≃ Fin (a * b)` in row-major order. -/
def hgpIdxProd (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.1 * b + p.2.1, by
    have h1 : (p.1.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b p.1.isLt
    have h2 : p.1.1 * b + p.2.1 < (p.1.1 + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left p.2.isLt _
    exact lt_of_lt_of_le h2 h1⟩
  invFun k :=
    have hb : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      subst hb0
      have := k.isLt
      simp at this
    (⟨k.1 / b, Nat.div_lt_of_lt_mul (by have hk := k.isLt; rwa [mul_comm b a])⟩,
     ⟨k.1 % b, Nat.mod_lt k.1 hb⟩)
  left_inv p := by
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    ext
    · dsimp
      rw [mul_comm p.1.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp
      rw [mul_comm p.1.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    ext
    dsimp only
    rw [mul_comm (k.1 / b) b, Nat.div_add_mod]

/-- Explicit bijection `Fin p ⊕ Fin q ≃ Fin (p + q)`. -/
def hgpIdxSum (p q : ℕ) : Fin p ⊕ Fin q ≃ Fin (p + q) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨p + j.1, by omega⟩
  invFun k :=
    if h : k.1 < p then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - p, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr j =>
        have hnot : ¬ p + j.1 < p := by omega
        simp [hnot]
  right_inv k := by
    by_cases h : k.1 < p
    · simp [h]
    · simp [h]; ext; dsimp; omega

/-- Linear equivalence flattening `Matrix (Fin a) (Fin b) (ZMod 3)` to `Fin (a * b) → ZMod 3`. -/
def hgpMatEquiv (a b : ℕ) : Matrix (Fin a) (Fin b) (ZMod 3) ≃ₗ[ZMod 3] (Fin (a * b) → ZMod 3) where
  toFun A k := A ((hgpIdxProd a b).symm k).1 ((hgpIdxProd a b).symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v i j := v (hgpIdxProd a b (i, j))
  left_inv A := by ext i j; simp
  right_inv v := by ext k; simp

/-- Linear equivalence flattening the hypergraph-product 1-chain space to `Fin (m₁ * m₂ + r₁ * r₂) → ZMod 3`. -/
def hgpC1Equiv (m₁ r₁ m₂ r₂ : ℕ) :
    (Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) ≃ₗ[ZMod 3]
      (Fin (m₁ * m₂ + r₁ * r₂) → ZMod 3) where
  toFun c k :=
    match (hgpIdxSum (m₁ * m₂) (r₁ * r₂)).symm k with
    | Sum.inl i => hgpMatEquiv m₁ m₂ c.1 i
    | Sum.inr j => hgpMatEquiv r₁ r₂ c.2 j
  map_add' c₁ c₂ := by
    ext k
    cases hk : (hgpIdxSum (m₁ * m₂) (r₁ * r₂)).symm k <;> simp [hk]
  map_smul' s c := by
    ext k
    cases hk : (hgpIdxSum (m₁ * m₂) (r₁ * r₂)).symm k <;> simp [hk]
  invFun v :=
    ((hgpMatEquiv m₁ m₂).symm fun i => v (hgpIdxSum (m₁ * m₂) (r₁ * r₂) (Sum.inl i)),
     (hgpMatEquiv r₁ r₂).symm fun j => v (hgpIdxSum (m₁ * m₂) (r₁ * r₂) (Sum.inr j)))
  left_inv c := by
    ext i j <;> simp
  right_inv v := by
    ext k
    cases hk : (hgpIdxSum (m₁ * m₂) (r₁ * r₂)).symm k with
    | inl i =>
        have hk' : hgpIdxSum (m₁ * m₂) (r₁ * r₂) (Sum.inl i) = k := by
          rw [← hk, Equiv.apply_symm_apply]
        simp [hk, hk']
    | inr j =>
        have hk' : hgpIdxSum (m₁ * m₂) (r₁ * r₂) (Sum.inr j) = k := by
          rw [← hk, Equiv.apply_symm_apply]
        simp [hk, hk']

/-- Hypergraph product boundary `∂₂ : C₂ → C₁`, `X ↦ (X * M₂, -(M₁ * X))` over `ZMod 3`. -/
def hgpD2 {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    Matrix (Fin m₁) (Fin r₂) (ZMod 3) →ₗ[ZMod 3]
      (Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) where
  toFun X := (X * M₂, -(M₁ * X))
  map_add' X Y := by ext i j <;> simp [Matrix.add_mul, Matrix.mul_add, add_comm]
  map_smul' c X := by ext i j <;> simp [Matrix.smul_mul, Matrix.mul_smul]

/-- Hypergraph product boundary `∂₁ : C₁ → C₀`, `(U, V) ↦ M₁ * U + V * M₂` over `ZMod 3`. -/
def hgpD1 {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    (Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) →ₗ[ZMod 3]
      Matrix (Fin r₁) (Fin m₂) (ZMod 3) where
  toFun c := M₁ * c.1 + c.2 * M₂
  map_add' c₁ c₂ := by
    ext i j; simp [Matrix.mul_add, Matrix.add_mul]; ring
  map_smul' s c := by
    ext i j; simp [Matrix.mul_smul, Matrix.smul_mul, mul_add]

/-- Dual hypergraph product coboundary `∂₁ᵀ : C₀ → C₁`, `Y ↦ (M₁ᵀ * Y, Y * M₂ᵀ)` over `ZMod 3`. -/
def hgpD1T {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    Matrix (Fin r₁) (Fin m₂) (ZMod 3) →ₗ[ZMod 3]
      (Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) where
  toFun Y := (M₁ᵀ * Y, Y * M₂ᵀ)
  map_add' Y₁ Y₂ := by ext i j <;> simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' s Y := by ext i j <;> simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Dual hypergraph product coboundary `∂₂ᵀ : C₁ → C₂`, `(U, V) ↦ U * M₂ᵀ - M₁ᵀ * V` over `ZMod 3`. -/
def hgpD2T {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    (Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) →ₗ[ZMod 3]
      Matrix (Fin m₁) (Fin r₂) (ZMod 3) where
  toFun c := c.1 * M₂ᵀ - M₁ᵀ * c.2
  map_add' c₁ c₂ := by
    ext i j; simp [Matrix.add_mul, Matrix.mul_add]; ring
  map_smul' s c := by
    ext i j; simp [Matrix.smul_mul, Matrix.mul_smul, mul_sub]

/-- Flattened `∂₂ : (Fin (m₁ * r₂) → ZMod 3) →ₗ (Fin (m₁ * m₂ + r₁ * r₂) → ZMod 3)`. -/
def hgpFlatD2 {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    (Fin (m₁ * r₂) → ZMod 3) →ₗ[ZMod 3] (Fin (m₁ * m₂ + r₁ * r₂) → ZMod 3) :=
  ((hgpC1Equiv m₁ r₁ m₂ r₂).toLinearMap.comp (hgpD2 M₁ M₂)).comp (hgpMatEquiv m₁ r₂).symm.toLinearMap

/-- Flattened `∂₁ : (Fin (m₁ * m₂ + r₁ * r₂) → ZMod 3) →ₗ (Fin (r₁ * m₂) → ZMod 3)`. -/
def hgpFlatD1 {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    (Fin (m₁ * m₂ + r₁ * r₂) → ZMod 3) →ₗ[ZMod 3] (Fin (r₁ * m₂) → ZMod 3) :=
  ((hgpMatEquiv r₁ m₂).toLinearMap.comp (hgpD1 M₁ M₂)).comp (hgpC1Equiv m₁ r₁ m₂ r₂).symm.toLinearMap

/-- Explicit CSS `H_X` parity-check matrix of `HGP(M₁, M₂)` over `ZMod 3`. -/
def hgpHXMat {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    Matrix (Fin (r₁ * m₂)) (Fin (m₁ * m₂ + r₁ * r₂)) (ZMod 3) :=
  fun i j => hgpFlatD1 M₁ M₂ (Pi.single j (1 : ZMod 3)) i

/-- Explicit CSS `H_Z` parity-check matrix of `HGP(M₁, M₂)` over `ZMod 3`. -/
def hgpHZMat {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    Matrix (Fin (m₁ * r₂)) (Fin (m₁ * m₂ + r₁ * r₂)) (ZMod 3) :=
  fun i j => hgpFlatD2 M₁ M₂ (Pi.single i (1 : ZMod 3)) j

/-- Classical linear code minimum distance lower bound predicate for a `ZMod 3` parity-check matrix `M`. -/
def HasMinDistance {r m : ℕ} (M : Matrix (Fin r) (Fin m) (ZMod 3)) (d : ℕ) : Prop :=
  ∀ v : Fin m → ZMod 3, M *ᵥ v = 0 → v ≠ 0 → d ≤ hammingWeight v

/-- Minimum Hamming weight of a `ZMod 3` chain `c` modulo stabilizers `LinearMap.range d`. -/
def reducedWeight {n₃ n₂ : ℕ}
    (d : (Fin n₃ → ZMod 3) →ₗ[ZMod 3] (Fin n₂ → ZMod 3))
    (c : Fin n₂ → ZMod 3) : ℕ :=
  (Finset.univ.image (fun x : Fin n₃ → ZMod 3 => hammingWeight (c + d x))).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Vertices `x ∈ (ZMod L)^4` of the 4D periodic hypercubic lattice `T^4_L`. -/
abbrev Toric4Vertex (L : ℕ) := Fin 4 → ZMod L

/-- Backward lattice shift along axis `μ : Fin 4` on `(ZMod L)^4`. -/
def toric4Shift (L : ℕ) (μ : Fin 4) (x : Toric4Vertex L) : Toric4Vertex L :=
  Function.update x μ (x μ - 1)

/-- Discrete backward difference `∂_μ f (x) = f(x) - f(x - e_μ)` on `(ZMod L)^4`. -/
def toric4Diff (L : ℕ) (μ : Fin 4) (f : Toric4Vertex L → ZMod 3) (x : Toric4Vertex L) : ZMod 3 :=
  f x - f (toric4Shift L μ x)

/-- 4D `ZMod 3` homological product toric code (`R_L^{⊗4}`) 3-cell-to-2-cell boundary `∂₃ : C₃ →ₗ C₂`.
    3-cells are indexed by `Fin 4` (`(0,1,2), (0,1,3), (0,2,3), (1,2,3)`) and 2-cells by `Fin 6`
    (`(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`). -/
def toric4D_d3 (L : ℕ) :
    (Fin 4 → Toric4Vertex L → ZMod 3) →ₗ[ZMod 3] (Fin 6 → Toric4Vertex L → ZMod 3) where
  toFun b p x :=
    match p with
    | ⟨0, _⟩ => toric4Diff L 2 (b 0) x + toric4Diff L 3 (b 1) x
    | ⟨1, _⟩ => -toric4Diff L 1 (b 0) x + toric4Diff L 3 (b 2) x
    | ⟨2, _⟩ => -toric4Diff L 1 (b 1) x - toric4Diff L 2 (b 2) x
    | ⟨3, _⟩ => toric4Diff L 0 (b 0) x + toric4Diff L 3 (b 3) x
    | ⟨4, _⟩ => toric4Diff L 0 (b 1) x - toric4Diff L 2 (b 3) x
    | ⟨5, _⟩ => toric4Diff L 0 (b 2) x + toric4Diff L 1 (b 3) x
  map_add' b₁ b₂ := by
    ext p x
    fin_cases p <;> (dsimp [toric4Diff]; ring)
  map_smul' c b := by
    ext p x
    fin_cases p <;> (dsimp [toric4Diff]; ring)

/-- 4D `ZMod 3` homological product toric code (`R_L^{⊗4}`) 2-cell-to-1-cell boundary `∂₂ : C₂ →ₗ C₁`. -/
def toric4D_d2 (L : ℕ) :
    (Fin 6 → Toric4Vertex L → ZMod 3) →ₗ[ZMod 3] (Fin 4 → Toric4Vertex L → ZMod 3) where
  toFun z μ x :=
    match μ with
    | ⟨0, _⟩ => -toric4Diff L 1 (z 0) x - toric4Diff L 2 (z 1) x - toric4Diff L 3 (z 2) x
    | ⟨1, _⟩ => toric4Diff L 0 (z 0) x - toric4Diff L 2 (z 3) x - toric4Diff L 3 (z 4) x
    | ⟨2, _⟩ => toric4Diff L 0 (z 1) x + toric4Diff L 1 (z 3) x - toric4Diff L 3 (z 5) x
    | ⟨3, _⟩ => toric4Diff L 0 (z 2) x + toric4Diff L 1 (z 4) x + toric4Diff L 2 (z 5) x
  map_add' z₁ z₂ := by
    ext μ x
    fin_cases μ <;> (dsimp [toric4Diff]; ring)
  map_smul' c z := by
    ext μ x
    fin_cases μ <;> (dsimp [toric4Diff]; ring)

/-- Hamming weight of a 2-chain `z ∈ C₂(T^4_L)`. -/
def toric4D_wt2 {L : ℕ} [NeZero L] (z : Fin 6 → Toric4Vertex L → ZMod 3) : ℕ :=
  (Finset.univ.filter fun p : Fin 6 × Toric4Vertex L => z p.1 p.2 ≠ 0).card

/-- Hamming weight of a 1-chain / X-syndrome `s ∈ C₁(T^4_L)`. -/
def toric4D_wt1 {L : ℕ} [NeZero L] (s : Fin 4 → Toric4Vertex L → ZMod 3) : ℕ :=
  (Finset.univ.filter fun p : Fin 4 × Toric4Vertex L => s p.1 p.2 ≠ 0).card

/-- Minimum Hamming weight of a 2-chain `z ∈ C₂(T^4_L)` modulo 3-cell stabilizers `range ∂₃`. -/
def toric4D_reducedWt (L : ℕ) [NeZero L] (z : Fin 6 → Toric4Vertex L → ZMod 3) : ℕ :=
  (Finset.univ.image fun b : Fin 4 → Toric4Vertex L → ZMod 3 =>
      toric4D_wt2 (z + toric4D_d3 L b)).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Coordinate-plane projection `slice_p : C₂(T^4_L) → ((ZMod L) → (ZMod L) → ZMod 3)` summing over
    the two complementary torus axes of plane `p : Fin 6`. -/
def toric4D_slice {L : ℕ} [NeZero L] (p : Fin 6) (z : Fin 6 → Toric4Vertex L → ZMod 3)
    (u v : ZMod L) : ZMod 3 :=
  match p with
  | ⟨0, _⟩ => ∑ s : ZMod L, ∑ t : ZMod L, z 0 ![u, v, s, t]
  | ⟨1, _⟩ => ∑ s : ZMod L, ∑ t : ZMod L, z 1 ![u, s, v, t]
  | ⟨2, _⟩ => ∑ s : ZMod L, ∑ t : ZMod L, z 2 ![u, s, t, v]
  | ⟨3, _⟩ => ∑ s : ZMod L, ∑ t : ZMod L, z 3 ![s, u, v, t]
  | ⟨4, _⟩ => ∑ s : ZMod L, ∑ t : ZMod L, z 4 ![s, u, t, v]
  | ⟨5, _⟩ => ∑ s : ZMod L, ∑ t : ZMod L, z 5 ![s, t, u, v]

/-- Support size `|{(u, v) ∈ (ZMod L)^2 | slice_p z u v ≠ 0}|` of the projected 2-sheet in plane `p`. -/
def toric4D_sliceWt {L : ℕ} [NeZero L] (p : Fin 6) (z : Fin 6 → Toric4Vertex L → ZMod 3) : ℕ :=
  (Finset.univ.filter fun uv : ZMod L × ZMod L => toric4D_slice p z uv.1 uv.2 ≠ 0).card

/-- Fundamental logical 2-sheet supported on plane `p : Fin 6` with the two complementary coordinates
    pinned to `0`, attaining exact weight `L^2`. -/
def toric4D_sheet (L : ℕ) (p : Fin 6) : Fin 6 → Toric4Vertex L → ZMod 3 :=
  fun q x =>
    if q = p then
      match p with
      | ⟨0, _⟩ => if x 2 = 0 ∧ x 3 = 0 then 1 else 0
      | ⟨1, _⟩ => if x 1 = 0 ∧ x 3 = 0 then 1 else 0
      | ⟨2, _⟩ => if x 1 = 0 ∧ x 2 = 0 then 1 else 0
      | ⟨3, _⟩ => if x 0 = 0 ∧ x 3 = 0 then 1 else 0
      | ⟨4, _⟩ => if x 0 = 0 ∧ x 2 = 0 then 1 else 0
      | ⟨5, _⟩ => if x 0 = 0 ∧ x 1 = 0 then 1 else 0
    else 0

section HGPHelpers

private theorem zmod3_vec_sum_single {n : ℕ} (v : Fin n → ZMod 3) :
    v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 3) := by
  ext j; simp [Pi.single_apply]

private theorem zmod3_dot_comm {n : ℕ} (u v : Fin n → ZMod 3) :
    zmod3Dot u v = zmod3Dot v u := by
  unfold zmod3Dot; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem zmod3_dot_mulVec {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) (ZMod 3)) (w : Fin r → ZMod 3) (v : Fin m → ZMod 3) :
    zmod3Dot w (A *ᵥ v) = zmod3Dot (Aᵀ *ᵥ w) v := by
  unfold zmod3Dot
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem zmod3_mem_range_transpose_iff {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) (ZMod 3)) (u : Fin m → ZMod 3) :
    (∀ y : Fin m → ZMod 3, A *ᵥ y = 0 → zmod3Dot u y = 0) ↔
      ∃ w : Fin r → ZMod 3, Aᵀ *ᵥ w = u := by
  constructor
  · intro h
    change u ∈ LinearMap.range Aᵀ.mulVecLin
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro ψ hψ
    let y : Fin m → ZMod 3 := fun j => ψ (Pi.single j (1 : ZMod 3))
    have hψ_eq : ∀ v : Fin m → ZMod 3, ψ v = zmod3Dot v y := by
      intro v
      conv_lhs => rw [zmod3_vec_sum_single v]
      simp [map_sum, map_smul, zmod3Dot, y]
    have hAy : A *ᵥ y = 0 := by
      ext i
      have hmem : Aᵀ *ᵥ Pi.single i (1 : ZMod 3) ∈ LinearMap.range Aᵀ.mulVecLin :=
        ⟨Pi.single i (1 : ZMod 3), rfl⟩
      have h0 : ψ (Aᵀ *ᵥ Pi.single i (1 : ZMod 3)) = 0 :=
        (Submodule.mem_dualAnnihilator ψ).mp hψ _ hmem
      rw [hψ_eq, ← zmod3_dot_mulVec] at h0
      have hdot : zmod3Dot (Pi.single i (1 : ZMod 3)) (A *ᵥ y) = (A *ᵥ y) i := by
        unfold zmod3Dot; simp [Pi.single_apply]
      rw [← hdot, h0]
      rfl
    rw [hψ_eq u]
    exact h y hAy
  · rintro ⟨w, rfl⟩ y hy
    rw [← zmod3_dot_mulVec, hy]
    simp [zmod3Dot]

private theorem zmod3_finrank_range_transpose {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) (ZMod 3)) :
    Module.finrank (ZMod 3) (LinearMap.range Aᵀ.mulVecLin) =
      Module.finrank (ZMod 3) (LinearMap.range A.mulVecLin) := by
  let dotDual : ∀ n : ℕ, (Fin n → ZMod 3) ≃ₗ[ZMod 3] Module.Dual (ZMod 3) (Fin n → ZMod 3) :=
    fun n =>
      { toFun := fun u =>
          { toFun := fun v => zmod3Dot u v
            map_add' := fun v₁ v₂ => by simp [zmod3Dot, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c v => by simp [zmod3Dot, mul_left_comm, Finset.mul_sum] }
        map_add' := fun u₁ u₂ => by
          apply LinearMap.ext; intro v; simp [zmod3Dot, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          apply LinearMap.ext; intro v; simp [zmod3Dot, mul_assoc, Finset.mul_sum]
        invFun := fun ψ i => ψ (Pi.single i (1 : ZMod 3))
        left_inv := fun u => by ext i; simp [zmod3Dot, Pi.single_apply]
        right_inv := fun ψ => by
          apply LinearMap.ext; intro v
          conv_rhs => rw [zmod3_vec_sum_single v]
          simp [zmod3Dot, map_sum, map_smul, mul_comm] }
  have hcomp :
      (dotDual m).toLinearMap.comp Aᵀ.mulVecLin =
        (A.mulVecLin.dualMap).comp (dotDual r).toLinearMap := by
    apply LinearMap.ext; intro w
    apply LinearMap.ext; intro v
    change zmod3Dot (Aᵀ *ᵥ w) v = zmod3Dot w (A *ᵥ v)
    exact (zmod3_dot_mulVec A w v).symm
  have hmap :
      (LinearMap.range Aᵀ.mulVecLin).map (dotDual m).toLinearMap =
        LinearMap.range A.mulVecLin.dualMap := by
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp]
    have hsurj : LinearMap.range (dotDual r).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (dotDual r).surjective
    rw [hsurj, Submodule.map_top]
  rw [(Submodule.equivMapOfInjective (dotDual m).toLinearMap (dotDual m).injective _).finrank_eq,
    hmap]
  exact LinearMap.finrank_range_dualMap_eq_finrank_range A.mulVecLin

private theorem zmod3_finrank_ker_add_range {V W : Type*}
    [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] (f : V →ₗ[ZMod 3] W) :
    Module.finrank (ZMod 3) (LinearMap.range f) + Module.finrank (ZMod 3) (LinearMap.ker f) =
      Module.finrank (ZMod 3) V := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  rw [f.quotKerEquivRange.finrank_eq] at hq
  exact hq

private theorem zmod3_finrank_ker_transpose_relation {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) (ZMod 3)) :
    Module.finrank (ZMod 3) (LinearMap.ker A.mulVecLin) + r =
      m + Module.finrank (ZMod 3) (LinearMap.ker Aᵀ.mulVecLin) := by
  have h1 := zmod3_finrank_ker_add_range A.mulVecLin
  have h2 := zmod3_finrank_ker_add_range Aᵀ.mulVecLin
  have h3 := zmod3_finrank_range_transpose A
  simp only [Module.finrank_fin_fun] at h1 h2
  omega

private theorem zmod3_finrank_mat (a b : ℕ) :
    Module.finrank (ZMod 3) (Matrix (Fin a) (Fin b) (ZMod 3)) = a * b := by
  rw [(hgpMatEquiv a b).finrank_eq, Module.finrank_fin_fun]

private theorem zmod3_finrank_hgpC1 (m₁ r₁ m₂ r₂ : ℕ) :
    Module.finrank (ZMod 3)
      (Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) =
      m₁ * m₂ + r₁ * r₂ := by
  rw [(hgpC1Equiv m₁ r₁ m₂ r₂).finrank_eq, Module.finrank_fin_fun]

private theorem zmod3_finrank_comap_subtype_of_le {V : Type*}
    [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    {S K : Submodule (ZMod 3) V} (hle : S ≤ K) :
    Module.finrank (ZMod 3) (S.comap K.subtype) = Module.finrank (ZMod 3) S := by
  have hmap : (S.comap K.subtype).map K.subtype = S := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
  rw [(Submodule.equivMapOfInjective K.subtype K.injective_subtype (S.comap K.subtype)).finrank_eq,
    hmap]

private theorem hgpMatEquiv_apply {a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod 3))
    (k : Fin (a * b)) :
    hgpMatEquiv a b A k = A ((hgpIdxProd a b).symm k).1 ((hgpIdxProd a b).symm k).2 := rfl

private theorem hgp_d1_comp_d2 {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    (hgpD1 M₁ M₂).comp (hgpD2 M₁ M₂) = 0 := by
  apply LinearMap.ext; intro X
  change M₁ * (X * M₂) + (-(M₁ * X)) * M₂ = 0
  rw [← Matrix.mul_assoc, Matrix.neg_mul, add_neg_cancel]

private theorem hgp_flat_d1_comp_d2 {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    (hgpFlatD1 M₁ M₂).comp (hgpFlatD2 M₁ M₂) = 0 := by
  apply LinearMap.ext; intro x
  ext i
  simp only [hgpFlatD1, hgpFlatD2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.zero_apply, Pi.zero_apply]
  have h0 : hgpD1 M₁ M₂ (hgpD2 M₁ M₂ ((hgpMatEquiv m₁ r₂).symm x)) = 0 :=
    congrArg (fun f => f ((hgpMatEquiv m₁ r₂).symm x)) (hgp_d1_comp_d2 M₁ M₂)
  rw [h0, map_zero, Pi.zero_apply]

private theorem hgp_hx_mul_hz_transpose {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    hgpHXMat M₁ M₂ * (hgpHZMat M₁ M₂)ᵀ = 0 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hgpHXMat, hgpHZMat, Matrix.zero_apply]
  have hsum :
      ∑ j : Fin (m₁ * m₂ + r₁ * r₂),
        hgpFlatD1 M₁ M₂ (Pi.single j (1 : ZMod 3)) i *
          hgpFlatD2 M₁ M₂ (Pi.single k (1 : ZMod 3)) j =
      hgpFlatD1 M₁ M₂ (hgpFlatD2 M₁ M₂ (Pi.single k (1 : ZMod 3))) i := by
    conv_rhs => rw [zmod3_vec_sum_single (hgpFlatD2 M₁ M₂ (Pi.single k (1 : ZMod 3)))]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [map_smul, mul_comm]
  rw [hsum]
  have h0 := congrFun (congrArg (fun f => f (Pi.single k (1 : ZMod 3))) (hgp_flat_d1_comp_d2 M₁ M₂)) i
  exact h0

private theorem hgp_weight_eq_flat {m₁ r₁ m₂ r₂ : ℕ}
    (c : Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) :
    hammingWeight (hgpC1Equiv m₁ r₁ m₂ r₂ c) = hgpWeight c := by
  unfold hammingWeight vecSupport hgpWeight matHammingWeight
  have h1 :
      (Finset.univ.filter fun p : Fin m₁ × Fin m₂ => c.1 p.1 p.2 ≠ 0).card =
        (Finset.univ.filter fun i : Fin (m₁ * m₂) => hgpMatEquiv m₁ m₂ c.1 i ≠ 0).card := by
    refine Finset.card_bij (fun p _ => hgpIdxProd m₁ m₂ p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [hgpMatEquiv_apply, Equiv.symm_apply_apply]
    · intro p₁ _ p₂ _ h; exact (hgpIdxProd m₁ m₂).injective h
    · intro i hi
      refine ⟨(hgpIdxProd m₁ m₂).symm i, ?_, Equiv.apply_symm_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [hgpMatEquiv_apply] at hi
  have h2 :
      (Finset.univ.filter fun p : Fin r₁ × Fin r₂ => c.2 p.1 p.2 ≠ 0).card =
        (Finset.univ.filter fun j : Fin (r₁ * r₂) => hgpMatEquiv r₁ r₂ c.2 j ≠ 0).card := by
    refine Finset.card_bij (fun p _ => hgpIdxProd r₁ r₂ p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [hgpMatEquiv_apply, Equiv.symm_apply_apply]
    · intro p₁ _ p₂ _ h; exact (hgpIdxProd r₁ r₂).injective h
    · intro j hj
      refine ⟨(hgpIdxProd r₁ r₂).symm j, ?_, Equiv.apply_symm_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [hgpMatEquiv_apply] at hj
  rw [h1, h2]
  let S := Finset.univ.filter fun k : Fin (m₁ * m₂ + r₁ * r₂) => hgpC1Equiv m₁ r₁ m₂ r₂ c k ≠ 0
  let S₁ := (Finset.univ.filter fun i : Fin (m₁ * m₂) => hgpMatEquiv m₁ m₂ c.1 i ≠ 0).image
    (fun i => hgpIdxSum (m₁ * m₂) (r₁ * r₂) (Sum.inl i))
  let S₂ := (Finset.univ.filter fun j : Fin (r₁ * r₂) => hgpMatEquiv r₁ r₂ c.2 j ≠ 0).image
    (fun j => hgpIdxSum (m₁ * m₂) (r₁ * r₂) (Sum.inr j))
  have hUnion : S = S₁ ∪ S₂ := by
    ext k
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases hk : (hgpIdxSum (m₁ * m₂) (r₁ * r₂)).symm k with
    | inl i =>
        have hk' : hgpIdxSum (m₁ * m₂) (r₁ * r₂) (Sum.inl i) = k := by
          rw [← hk, Equiv.apply_symm_apply]
        constructor
        · intro hne
          left; refine ⟨i, ?_, hk'⟩
          simpa [hgpC1Equiv, hk] using hne
        · rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
          · have hi_eq : i' = i := by
              have := (hgpIdxSum (m₁ * m₂) (r₁ * r₂)).injective (hEq.trans hk'.symm)
              exact Sum.inl.inj this
            subst hi_eq; simpa [hgpC1Equiv, hk] using hi'
          · have := (hgpIdxSum (m₁ * m₂) (r₁ * r₂)).injective (hEq.trans hk'.symm)
            cases this
    | inr j =>
        have hk' : hgpIdxSum (m₁ * m₂) (r₁ * r₂) (Sum.inr j) = k := by
          rw [← hk, Equiv.apply_symm_apply]
        constructor
        · intro hne
          right; refine ⟨j, ?_, hk'⟩
          simpa [hgpC1Equiv, hk] using hne
        · rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
          · have := (hgpIdxSum (m₁ * m₂) (r₁ * r₂)).injective (hEq.trans hk'.symm)
            cases this
          · have hj_eq : j' = j := by
              have := (hgpIdxSum (m₁ * m₂) (r₁ * r₂)).injective (hEq.trans hk'.symm)
              exact Sum.inr.inj this
            subst hj_eq; simpa [hgpC1Equiv, hk] using hj'
  have hDisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro k h1k h2k
    simp only [S₁, S₂, Finset.mem_image] at h1k h2k
    obtain ⟨i, _, rfl⟩ := h1k
    obtain ⟨j, _, hEq⟩ := h2k
    have := (hgpIdxSum (m₁ * m₂) (r₁ * r₂)).injective hEq
    cases this
  change S.card = _
  rw [hUnion, Finset.card_union_of_disjoint hDisj]
  rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj ((hgpIdxSum _ _).injective h)),
    Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj ((hgpIdxSum _ _).injective h))]

private theorem zmod3_finrank_range_hgpD1_eq_hgpD1T {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    Module.finrank (ZMod 3) (LinearMap.range (hgpD1 M₁ M₂)) =
      Module.finrank (ZMod 3) (LinearMap.range (hgpD1T M₁ M₂)) := by
  let matDot {a b : ℕ} (A B : Matrix (Fin a) (Fin b) (ZMod 3)) : ZMod 3 :=
    ∑ i : Fin a, ∑ j : Fin b, A i j * B i j
  have hmatDot_single : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod 3)) (i : Fin a) (j : Fin b),
      matDot A (Matrix.single i j (1 : ZMod 3)) = A i j := by
    intro a b A i j
    dsimp only [matDot]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hr.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmat_decomp : ∀ {a b : ℕ} (B : Matrix (Fin a) (Fin b) (ZMod 3)),
      B = ∑ i : Fin a, ∑ j : Fin b, B i j • Matrix.single i j (1 : ZMod 3) := by
    intro a b B
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let matDual : ∀ a b : ℕ, Matrix (Fin a) (Fin b) (ZMod 3) ≃ₗ[ZMod 3]
      Module.Dual (ZMod 3) (Matrix (Fin a) (Fin b) (ZMod 3)) := fun a b =>
    { toFun := fun A =>
        { toFun := fun B => matDot A B
          map_add' := fun B₁ B₂ => by
            simp [matDot, mul_add, Finset.sum_add_distrib]
          map_smul' := fun s B => by
            simp [matDot, mul_left_comm, Finset.mul_sum] }
      map_add' := fun A₁ A₂ => by
        apply LinearMap.ext; intro B; simp [matDot, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s A => by
        apply LinearMap.ext; intro B; simp [matDot, mul_assoc, Finset.mul_sum]
      invFun := fun ψ i j => ψ (Matrix.single i j (1 : ZMod 3))
      left_inv := fun A => by
        ext i j
        exact hmatDot_single A i j
      right_inv := fun ψ => by
        apply LinearMap.ext; intro B
        change matDot (fun i j => ψ (Matrix.single i j (1 : ZMod 3))) B = ψ B
        conv_rhs => rw [hmat_decomp B]
        rw [map_sum]
        dsimp only [matDot]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        exact mul_comm _ _ }
  let pairDual :
      (Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) ≃ₗ[ZMod 3]
        Module.Dual (ZMod 3)
          (Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) :=
    { toFun := fun c =>
        { toFun := fun d => matDot c.1 d.1 + matDot c.2 d.2
          map_add' := fun d₁ d₂ => by
            simp [matDot, mul_add, Finset.sum_add_distrib]; ring
          map_smul' := fun s d => by
            simp [matDot, mul_left_comm, Finset.mul_sum, mul_add] }
      map_add' := fun c₁ c₂ => by
        apply LinearMap.ext; intro d; simp [matDot, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun s c => by
        apply LinearMap.ext; intro d; simp [matDot, mul_assoc, Finset.mul_sum, mul_add]
      invFun := fun ψ =>
        (fun i j => ψ (Matrix.single i j (1 : ZMod 3), 0),
         fun i j => ψ (0, Matrix.single i j (1 : ZMod 3)))
      left_inv := fun c => by
        apply Prod.ext
        · ext i j
          change matDot c.1 (Matrix.single i j (1 : ZMod 3)) + matDot c.2 0 = c.1 i j
          rw [hmatDot_single]
          simp [matDot]
        · ext i j
          change matDot c.1 0 + matDot c.2 (Matrix.single i j (1 : ZMod 3)) = c.2 i j
          rw [hmatDot_single]
          simp [matDot]
      right_inv := fun ψ => by
        apply LinearMap.ext; intro d
        have hd : d = (d.1, 0) + (0, d.2) := by ext <;> simp
        have hd1 : (d.1, (0 : Matrix (Fin r₁) (Fin r₂) (ZMod 3))) =
            ∑ i : Fin m₁, ∑ j : Fin m₂, d.1 i j • (Matrix.single i j (1 : ZMod 3), 0) := by
          apply Prod.ext
          · conv_lhs => rw [hmat_decomp d.1]
            simp only [Prod.fst_sum, Prod.smul_fst]
          · simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero]
        have hd2 : ((0 : Matrix (Fin m₁) (Fin m₂) (ZMod 3)), d.2) =
            ∑ i : Fin r₁, ∑ j : Fin r₂, d.2 i j • (0, Matrix.single i j (1 : ZMod 3)) := by
          apply Prod.ext
          · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
          · conv_lhs => rw [hmat_decomp d.2]
            simp only [Prod.snd_sum, Prod.smul_snd]
        conv_rhs => rw [hd, map_add, hd1, hd2]
        change matDot (fun i j => ψ (Matrix.single i j (1 : ZMod 3), 0)) d.1 +
            matDot (fun i j => ψ (0, Matrix.single i j (1 : ZMod 3))) d.2 = _
        congr 1
        · rw [map_sum]; dsimp only [matDot]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul]; exact mul_comm _ _
        · rw [map_sum]; dsimp only [matDot]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul]; exact mul_comm _ _ }
  have hcomp :
      pairDual.toLinearMap.comp (hgpD1T M₁ M₂) =
        (hgpD1 M₁ M₂).dualMap.comp (matDual r₁ m₂).toLinearMap := by
    apply LinearMap.ext; intro Y
    apply LinearMap.ext; rintro ⟨U, V⟩
    change matDot (M₁ᵀ * Y) U + matDot (Y * M₂ᵀ) V = matDot Y (M₁ * U + V * M₂)
    have hA : matDot (M₁ᵀ * Y) U = matDot Y (M₁ * U) := by
      simp only [matDot, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    have hB : matDot (Y * M₂ᵀ) V = matDot Y (V * M₂) := by
      simp only [matDot, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
    have hAdd : matDot Y (M₁ * U + V * M₂) = matDot Y (M₁ * U) + matDot Y (V * M₂) := by
      simp [matDot, mul_add, Finset.sum_add_distrib]
    rw [hAdd, hA, hB]
  have hmap :
      (LinearMap.range (hgpD1T M₁ M₂)).map pairDual.toLinearMap =
        LinearMap.range (hgpD1 M₁ M₂).dualMap := by
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp]
    have hsurj : LinearMap.range (matDual r₁ m₂).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (matDual r₁ m₂).surjective
    rw [hsurj, Submodule.map_top]
  rw [← LinearMap.finrank_range_dualMap_eq_finrank_range (hgpD1 M₁ M₂), ← hmap]
  exact (Submodule.equivMapOfInjective pairDual.toLinearMap pairDual.injective _).finrank_eq.symm

private def bilinKerSubmodule {a b c d : ℕ}
    (A : Matrix (Fin a) (Fin b) (ZMod 3)) (B : Matrix (Fin c) (Fin d) (ZMod 3)) :
    Submodule (ZMod 3) (Matrix (Fin b) (Fin c) (ZMod 3)) where
  carrier := {X | A * X = 0 ∧ X * B = 0}
  zero_mem' := by simp
  add_mem' h₁ h₂ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_add, h₁.1, h₂.1, add_zero]
    · rw [Matrix.add_mul, h₁.2, h₂.2, add_zero]
  smul_mem' s X hX := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, hX.1, smul_zero]
    · rw [Matrix.smul_mul, hX.2, smul_zero]

private theorem zmod3_finrank_bilin_ker {a b c d : ℕ}
    (A : Matrix (Fin a) (Fin b) (ZMod 3)) (B : Matrix (Fin c) (Fin d) (ZMod 3)) :
    Module.finrank (ZMod 3) (bilinKerSubmodule A B) =
      Module.finrank (ZMod 3) (LinearMap.ker A.mulVecLin) *
        Module.finrank (ZMod 3) (LinearMap.ker Bᵀ.mulVecLin) := by
  let bA := Module.finBasis (ZMod 3) (LinearMap.ker A.mulVecLin)
  let bB := Module.finBasis (ZMod 3) (LinearMap.ker Bᵀ.mulVecLin)
  let kA := Module.finrank (ZMod 3) (LinearMap.ker A.mulVecLin)
  let kB := Module.finrank (ZMod 3) (LinearMap.ker Bᵀ.mulVecLin)
  let mkMat : (Fin kA × Fin kB → ZMod 3) → Matrix (Fin b) (Fin c) (ZMod 3) :=
    fun coeff i j => ∑ p : Fin kA, ∑ q : Fin kB, coeff (p, q) * (bA p).1 i * (bB q).1 j
  let Φ : (Fin kA × Fin kB → ZMod 3) →ₗ[ZMod 3] bilinKerSubmodule A B :=
    { toFun := fun coeff =>
        ⟨mkMat coeff,
         ⟨by
            ext r j
            rw [Matrix.mul_apply, Matrix.zero_apply]
            have hsw :
                ∑ i : Fin b, A r i * mkMat coeff i j =
                ∑ p : Fin kA, ∑ q : Fin kB,
                  coeff (p, q) * (A *ᵥ (bA p).1) r * (bB q).1 j := by
              dsimp only [mkMat]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hsw]
            refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
            have hp : A *ᵥ (bA p).1 = 0 := LinearMap.mem_ker.mp (bA p).2
            rw [hp, Pi.zero_apply, mul_zero, zero_mul],
          by
            ext i l
            rw [Matrix.mul_apply, Matrix.zero_apply]
            have hsw :
                ∑ j : Fin c, mkMat coeff i j * B j l =
                ∑ p : Fin kA, ∑ q : Fin kB,
                  coeff (p, q) * (bA p).1 i * (Bᵀ *ᵥ (bB q).1) l := by
              dsimp only [mkMat]
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hsw]
            refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
            have hq : Bᵀ *ᵥ (bB q).1 = 0 := LinearMap.mem_ker.mp (bB q).2
            rw [hq, Pi.zero_apply, mul_zero]⟩⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext; ext i j
        change mkMat (c₁ + c₂) i j = mkMat c₁ i j + mkMat c₂ i j
        dsimp only [mkMat]
        simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        apply Subtype.ext; ext i j
        change mkMat (s • c) i j = s * mkMat c i j
        dsimp only [mkMat]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro coeff h0
    have hMat : ∀ i j, ∑ p : Fin kA, ∑ q : Fin kB, coeff (p, q) * (bA p).1 i * (bB q).1 j = 0 :=
      fun i j => congrFun (congrFun (congrArg Subtype.val h0) i) j
    have hInner : ∀ p : Fin kA, ∀ j : Fin c, ∑ q : Fin kB, coeff (p, q) * (bB q).1 j = 0 := by
      intro p j
      have hcomb : (∑ p' : Fin kA, (∑ q : Fin kB, coeff (p', q) * (bB q).1 j) • bA p') = 0 := by
        apply Subtype.ext
        ext i
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        rw [← hMat i j]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
      exact Fintype.linearIndependent_iff.mp bA.linearIndependent _ hcomb p
    ext ⟨p, q⟩
    have hcomb : (∑ q' : Fin kB, coeff (p, q') • bB q') = 0 := by
      apply Subtype.ext
      ext j
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      exact hInner p j
    exact Fintype.linearIndependent_iff.mp bB.linearIndependent _ hcomb q
  have hsurj : Function.Surjective Φ := by
    intro ⟨X, hAX, hXB⟩
    have hcol : ∀ j : Fin c, (fun i => X i j) ∈ LinearMap.ker A.mulVecLin := by
      intro j
      change A *ᵥ (fun i => X i j) = 0
      ext r; exact congrFun (congrFun hAX r) j
    let α : Fin kA → Fin c → ZMod 3 := fun p j => bA.repr ⟨fun i => X i j, hcol j⟩ p
    have hX_eq : ∀ i j, X i j = ∑ p : Fin kA, α p j * (bA p).1 i := by
      intro i j
      have hsum := congrFun (congrArg Subtype.val (bA.sum_repr ⟨fun i' => X i' j, hcol j⟩)) i
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hsum
      exact hsum.symm
    have hrow : ∀ p : Fin kA, α p ∈ LinearMap.ker Bᵀ.mulVecLin := by
      intro p
      change Bᵀ *ᵥ (α p) = 0
      ext l
      have hcomb : (∑ p' : Fin kA, ((Bᵀ *ᵥ (α p')) l) • bA p') = 0 := by
        apply Subtype.ext
        ext i
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        have h0 : (X * B) i l = 0 := congrFun (congrFun hXB i) l
        rw [← h0, Matrix.mul_apply]
        have hrew :
            ∑ j : Fin c, X i j * B j l =
              ∑ p' : Fin kA, (Bᵀ *ᵥ (α p')) l * (bA p').1 i := by
          simp_rw [hX_eq, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p' _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        exact hrew.symm
      exact Fintype.linearIndependent_iff.mp bA.linearIndependent _ hcomb p
    refine ⟨fun pq => bB.repr ⟨α pq.1, hrow pq.1⟩ pq.2, ?_⟩
    apply Subtype.ext
    ext i j
    change ∑ p : Fin kA, ∑ q : Fin kB,
      bB.repr ⟨α p, hrow p⟩ q * (bA p).1 i * (bB q).1 j = X i j
    rw [hX_eq i j]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hα := congrFun (congrArg Subtype.val (bB.sum_repr ⟨α p, hrow p⟩)) j
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hα
    rw [← hα, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hEquiv := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  rw [← hEquiv.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem hgp_kunneth_finrank {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    Module.finrank (ZMod 3)
        (LinearMap.ker (hgpD1 M₁ M₂) ⧸
          (LinearMap.range (hgpD2 M₁ M₂)).comap (LinearMap.ker (hgpD1 M₁ M₂)).subtype) =
      Module.finrank (ZMod 3) (LinearMap.ker M₁.mulVecLin) *
        Module.finrank (ZMod 3) (LinearMap.ker M₂.mulVecLin) +
      Module.finrank (ZMod 3) (LinearMap.ker M₁ᵀ.mulVecLin) *
        Module.finrank (ZMod 3) (LinearMap.ker M₂ᵀ.mulVecLin) := by
  have hle : LinearMap.range (hgpD2 M₁ M₂) ≤ LinearMap.ker (hgpD1 M₁ M₂) := by
    rintro _ ⟨X, rfl⟩
    change (hgpD1 M₁ M₂).comp (hgpD2 M₁ M₂) X = 0
    rw [hgp_d1_comp_d2]; rfl
  have hquot := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (hgpD2 M₁ M₂)).comap (LinearMap.ker (hgpD1 M₁ M₂)).subtype)
  rw [zmod3_finrank_comap_subtype_of_le hle] at hquot
  have hrn1 := zmod3_finrank_ker_add_range (hgpD1 M₁ M₂)
  rw [zmod3_finrank_hgpC1] at hrn1
  have hrn2 := zmod3_finrank_ker_add_range (hgpD2 M₁ M₂)
  rw [zmod3_finrank_mat] at hrn2
  have hrn1T := zmod3_finrank_ker_add_range (hgpD1T M₁ M₂)
  rw [zmod3_finrank_mat, ← zmod3_finrank_range_hgpD1_eq_hgpD1T] at hrn1T
  have hker2 : LinearMap.ker (hgpD2 M₁ M₂) = bilinKerSubmodule M₁ M₂ := by
    ext X
    simp only [LinearMap.mem_ker, bilinKerSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, hgpD2, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk_eq_zero, neg_eq_zero, and_comm]
  have hker1T : LinearMap.ker (hgpD1T M₁ M₂) = bilinKerSubmodule M₁ᵀ M₂ᵀ := by
    ext Y
    simp only [LinearMap.mem_ker, bilinKerSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, hgpD1T, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk_eq_zero]
  have hdim_ker2 :
      Module.finrank (ZMod 3) (LinearMap.ker (hgpD2 M₁ M₂)) =
        Module.finrank (ZMod 3) (LinearMap.ker M₁.mulVecLin) *
          Module.finrank (ZMod 3) (LinearMap.ker M₂ᵀ.mulVecLin) := by
    rw [hker2, zmod3_finrank_bilin_ker]
  have hdim_ker1T :
      Module.finrank (ZMod 3) (LinearMap.ker (hgpD1T M₁ M₂)) =
        Module.finrank (ZMod 3) (LinearMap.ker M₁ᵀ.mulVecLin) *
          Module.finrank (ZMod 3) (LinearMap.ker M₂.mulVecLin) := by
    rw [hker1T, zmod3_finrank_bilin_ker, Matrix.transpose_transpose]
  have hrel1 := zmod3_finrank_ker_transpose_relation M₁
  have hrel2 := zmod3_finrank_ker_transpose_relation M₂
  set H := Module.finrank (ZMod 3)
      (LinearMap.ker (hgpD1 M₁ M₂) ⧸
        (LinearMap.range (hgpD2 M₁ M₂)).comap (LinearMap.ker (hgpD1 M₁ M₂)).subtype)
  set K1 := Module.finrank (ZMod 3) (LinearMap.ker (hgpD1 M₁ M₂))
  set R1 := Module.finrank (ZMod 3) (LinearMap.range (hgpD1 M₁ M₂))
  set R2 := Module.finrank (ZMod 3) (LinearMap.range (hgpD2 M₁ M₂))
  set k1 := Module.finrank (ZMod 3) (LinearMap.ker M₁.mulVecLin)
  set k2 := Module.finrank (ZMod 3) (LinearMap.ker M₂.mulVecLin)
  set k1T := Module.finrank (ZMod 3) (LinearMap.ker M₁ᵀ.mulVecLin)
  set k2T := Module.finrank (ZMod 3) (LinearMap.ker M₂ᵀ.mulVecLin)
  rw [hdim_ker2] at hrn2
  rw [hdim_ker1T] at hrn1T
  have hZ : (H : ℤ) = (k1 : ℤ) * (k2 : ℤ) + (k1T : ℤ) * (k2T : ℤ) := by
    have hqZ : (H : ℤ) + (R2 : ℤ) = (K1 : ℤ) := by exact_mod_cast hquot
    have hr1Z : (R1 : ℤ) + (K1 : ℤ) = (m₁ : ℤ) * (m₂ : ℤ) + (r₁ : ℤ) * (r₂ : ℤ) := by
      exact_mod_cast hrn1
    have hr2Z : (R2 : ℤ) + (k1 : ℤ) * (k2T : ℤ) = (m₁ : ℤ) * (r₂ : ℤ) := by
      exact_mod_cast hrn2
    have hr1TZ : (R1 : ℤ) + (k1T : ℤ) * (k2 : ℤ) = (r₁ : ℤ) * (m₂ : ℤ) := by
      exact_mod_cast hrn1T
    have h1Z : (k1 : ℤ) + (r₁ : ℤ) = (m₁ : ℤ) + (k1T : ℤ) := by exact_mod_cast hrel1
    have h2Z : (k2 : ℤ) + (r₂ : ℤ) = (m₂ : ℤ) + (k2T : ℤ) := by exact_mod_cast hrel2
    have hprod : ((m₁ : ℤ) - (r₁ : ℤ)) * ((m₂ : ℤ) - (r₂ : ℤ)) =
        ((k1 : ℤ) - (k1T : ℤ)) * ((k2 : ℤ) - (k2T : ℤ)) := by
      have ha : (m₁ : ℤ) - (r₁ : ℤ) = (k1 : ℤ) - (k1T : ℤ) := by linarith
      have hb : (m₂ : ℤ) - (r₂ : ℤ) = (k2 : ℤ) - (k2T : ℤ) := by linarith
      rw [ha, hb]
    linarith
  exact_mod_cast hZ

open CategoryTheory in
private theorem hgp_moduleCatIso_finrank_eq
    {M N : ModuleCat.{0} (ZMod 3)} (e : M ≅ N) :
    Module.finrank (ZMod 3) M = Module.finrank (ZMod 3) N := by
  let f : M ≃ₗ[ZMod 3] N :=
    { toFun := e.hom.hom
      map_add' := map_add e.hom.hom
      map_smul' := map_smul e.hom.hom
      invFun := e.inv.hom
      left_inv := fun x => by
        have h := congrArg (fun m : M ⟶ M => m.hom x) e.hom_inv_id
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] using h
      right_inv := fun y => by
        have h := congrArg (fun m : N ⟶ N => m.hom y) e.inv_hom_id
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] using h }
  exact f.finrank_eq

open CategoryTheory in
private theorem hgp_shortComplex_finrank_homology
    (S : ShortComplex (ModuleCat.{0} (ZMod 3)))
    (hfin : FiniteDimensional (ZMod 3) S.X₂) :
    Module.finrank (ZMod 3) S.homology +
      Module.finrank (ZMod 3) (LinearMap.range S.f.hom) +
      Module.finrank (ZMod 3) (LinearMap.range S.g.hom) =
    Module.finrank (ZMod 3) S.X₂ := by
  have hH :
      Module.finrank (ZMod 3) S.homology =
      Module.finrank (ZMod 3) (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    hgp_moduleCatIso_finrank_eq S.moduleCatHomologyIso
  have hquot :
      Module.finrank (ZMod 3) (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) +
        Module.finrank (ZMod 3) (LinearMap.range S.moduleCatToCycles) =
      Module.finrank (ZMod 3) (LinearMap.ker S.g.hom) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have hrange :
      Module.finrank (ZMod 3) (LinearMap.range S.moduleCatToCycles) =
      Module.finrank (ZMod 3) (LinearMap.range S.f.hom) := by
    have hcomp :
        (LinearMap.ker S.g.hom).subtype.comp S.moduleCatToCycles = S.f.hom := by
      ext x; rfl
    have hmap :
        (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype =
        LinearMap.range S.f.hom := by
      rw [← LinearMap.range_comp, hcomp]
    rw [← hmap]
    exact (Submodule.equivMapOfInjective (LinearMap.ker S.g.hom).subtype
      (LinearMap.ker S.g.hom).injective_subtype _).finrank_eq
  have hrn :
      Module.finrank (ZMod 3) (LinearMap.range S.g.hom) +
        Module.finrank (ZMod 3) (LinearMap.ker S.g.hom) =
      Module.finrank (ZMod 3) S.X₂ := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker S.g.hom)
    rw [S.g.hom.quotKerEquivRange.finrank_eq] at hq
    exact hq
  omega

open CategoryTheory in
private theorem hgp_finrank_range_d_congr {c : ComplexShape ℕ}
    (C : HomologicalComplex (ModuleCat.{0} (ZMod 3)) c) {i₁ i₂ j₁ j₂ : ℕ}
    (hi : i₁ = i₂) (hj : j₁ = j₂) :
    Module.finrank (ZMod 3) (LinearMap.range (C.d i₁ j₁).hom) =
      Module.finrank (ZMod 3) (LinearMap.range (C.d i₂ j₂).hom) := by
  subst hi; subst hj; rfl

private theorem hgp_flat_homology_finrank {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)) :
    Module.finrank (ZMod 3)
        ((cssChainComplex (hgpFlatD2 M₁ M₂) (hgpFlatD1 M₁ M₂) (hgp_flat_d1_comp_d2 M₁ M₂)).homology 2) =
      Module.finrank (ZMod 3) (LinearMap.ker M₁.mulVecLin) *
        Module.finrank (ZMod 3) (LinearMap.ker M₂.mulVecLin) +
      Module.finrank (ZMod 3) (LinearMap.ker M₁ᵀ.mulVecLin) *
        Module.finrank (ZMod 3) (LinearMap.ker M₂ᵀ.mulVecLin) := by
  let C := cssChainComplex (hgpFlatD2 M₁ M₂) (hgpFlatD1 M₁ M₂) (hgp_flat_d1_comp_d2 M₁ M₂)
  have hfin2 : FiniteDimensional (ZMod 3) (C.sc 2).X₂ :=
    inferInstanceAs (FiniteDimensional (ZMod 3) (Fin (m₁ * m₂ + r₁ * r₂) → ZMod 3))
  have hsc : Module.finrank (ZMod 3) (C.homology 2) +
      Module.finrank (ZMod 3) (LinearMap.range (C.sc 2).f.hom) +
      Module.finrank (ZMod 3) (LinearMap.range (C.sc 2).g.hom) =
      Module.finrank (ZMod 3) (C.sc 2).X₂ :=
    hgp_shortComplex_finrank_homology (C.sc 2) hfin2
  have hf : Module.finrank (ZMod 3) (LinearMap.range (C.sc 2).f.hom) =
      Module.finrank (ZMod 3) (LinearMap.range (hgpFlatD2 M₁ M₂)) := by
    change Module.finrank (ZMod 3) (LinearMap.range (C.d ((ComplexShape.down ℕ).prev 2) 2).hom) =
      Module.finrank (ZMod 3) (LinearMap.range (C.d (2 + 1) 2).hom)
    exact hgp_finrank_range_d_congr C (ChainComplex.prev ℕ 2) rfl
  have hg : Module.finrank (ZMod 3) (LinearMap.range (C.sc 2).g.hom) =
      Module.finrank (ZMod 3) (LinearMap.range (hgpFlatD1 M₁ M₂)) := by
    change Module.finrank (ZMod 3) (LinearMap.range (C.d 2 ((ComplexShape.down ℕ).next 2)).hom) =
      Module.finrank (ZMod 3) (LinearMap.range (C.d 2 1).hom)
    exact hgp_finrank_range_d_congr C rfl (ChainComplex.next_nat_succ 1)
  have hX2 : Module.finrank (ZMod 3) (C.sc 2).X₂ = m₁ * m₂ + r₁ * r₂ :=
    Module.finrank_fin_fun (ZMod 3)
  have hrkF := zmod3_finrank_ker_add_range (hgpFlatD1 M₁ M₂)
  rw [Module.finrank_fin_fun] at hrkF
  have hle1 : LinearMap.range (hgpD2 M₁ M₂) ≤ LinearMap.ker (hgpD1 M₁ M₂) := by
    rintro _ ⟨X, rfl⟩
    change (hgpD1 M₁ M₂).comp (hgpD2 M₁ M₂) X = 0
    rw [hgp_d1_comp_d2]; rfl
  have hqB := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (hgpD2 M₁ M₂)).comap (LinearMap.ker (hgpD1 M₁ M₂)).subtype)
  rw [zmod3_finrank_comap_subtype_of_le hle1, hgp_kunneth_finrank M₁ M₂] at hqB
  have hker_eq :
      Module.finrank (ZMod 3) (LinearMap.ker (hgpFlatD1 M₁ M₂)) =
        Module.finrank (ZMod 3) (LinearMap.ker (hgpD1 M₁ M₂)) := by
    have hmap : (LinearMap.ker (hgpD1 M₁ M₂)).map (hgpC1Equiv m₁ r₁ m₂ r₂).toLinearMap =
        LinearMap.ker (hgpFlatD1 M₁ M₂) := by
      ext v
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap, hgpFlatD1,
        LinearMap.comp_apply]
      constructor
      · rintro ⟨c, hc, rfl⟩
        rw [LinearEquiv.symm_apply_apply, hc, map_zero]
      · intro hv
        refine ⟨(hgpC1Equiv m₁ r₁ m₂ r₂).symm v, ?_, LinearEquiv.apply_symm_apply _ _⟩
        exact (hgpMatEquiv r₁ m₂).injective (by simpa using hv)
    rw [← hmap]
    exact (Submodule.equivMapOfInjective (hgpC1Equiv m₁ r₁ m₂ r₂).toLinearMap
      (hgpC1Equiv m₁ r₁ m₂ r₂).injective _).finrank_eq.symm
  have hrange_eq :
      Module.finrank (ZMod 3) (LinearMap.range (hgpFlatD2 M₁ M₂)) =
        Module.finrank (ZMod 3) (LinearMap.range (hgpD2 M₁ M₂)) := by
    have hmap : (LinearMap.range (hgpD2 M₁ M₂)).map (hgpC1Equiv m₁ r₁ m₂ r₂).toLinearMap =
        LinearMap.range (hgpFlatD2 M₁ M₂) := by
      rw [hgpFlatD2, LinearMap.range_comp]
      have hsurj : LinearMap.range (hgpMatEquiv m₁ r₂).symm.toLinearMap = ⊤ :=
        LinearMap.range_eq_top.mpr (hgpMatEquiv m₁ r₂).symm.surjective
      rw [hsurj, Submodule.map_top, LinearMap.range_comp]
    rw [← hmap]
    exact (Submodule.equivMapOfInjective (hgpC1Equiv m₁ r₁ m₂ r₂).toLinearMap
      (hgpC1Equiv m₁ r₁ m₂ r₂).injective _).finrank_eq.symm
  change Module.finrank (ZMod 3) (C.homology 2) = _
  omega

private theorem hammingWeight_mulVec_le_matHammingWeight {a b : ℕ}
    (U : Matrix (Fin a) (Fin b) (ZMod 3)) (y : Fin b → ZMod 3) :
    hammingWeight (U *ᵥ y) ≤ matHammingWeight U := by
  unfold hammingWeight vecSupport matHammingWeight
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : (U *ᵥ y) i = 0
  · simp only [ne_eq, h, not_true_eq_false, ↓reduceIte]; exact Nat.zero_le _
  · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
    have hex : ∃ j : Fin b, U i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h
      simp [Matrix.mulVec, dotProduct, hall]
    obtain ⟨j₀, hj₀⟩ := hex
    calc
      1 = (fun j : Fin b => if U i j ≠ 0 then 1 else 0) j₀ := by simp [hj₀]
      _ ≤ ∑ j : Fin b, if U i j ≠ 0 then 1 else 0 :=
            Finset.single_le_sum (f := fun j : Fin b => if U i j ≠ 0 then 1 else 0)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ j₀)

private theorem matHammingWeight_transpose {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) (ZMod 3)) :
    matHammingWeight Aᵀ = matHammingWeight A := by
  unfold matHammingWeight
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, by simpa [Matrix.transpose_apply] using hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, by simpa [Matrix.transpose_apply] using hp.2⟩

private theorem matHammingWeight_neg {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) (ZMod 3)) :
    matHammingWeight (-A) = matHammingWeight A := by
  unfold matHammingWeight
  congr 1; ext p; simp

private theorem hgp_distance_lower_bound {m₁ r₁ m₂ r₂ d₁ d₂T : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3))
    (hd₁ : HasMinDistance M₁ d₁) (hd₂T : HasMinDistance M₂ᵀ d₂T)
    (c : Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3))
    (hker : c ∈ LinearMap.ker (hgpD1 M₁ M₂)) (hnr : c ∉ LinearMap.range (hgpD2 M₁ M₂)) :
    min d₁ d₂T ≤ hgpWeight c := by
  rcases c with ⟨U, V⟩
  have hUV : M₁ * U + V * M₂ = 0 := LinearMap.mem_ker.mp hker
  by_cases hC1 : ∃ y : Fin m₂ → ZMod 3, M₂ *ᵥ y = 0 ∧ U *ᵥ y ≠ 0
  · obtain ⟨y, hM₂y, hUy⟩ := hC1
    have hM₁Uy : M₁ *ᵥ (U *ᵥ y) = 0 := by
      have h0 : (M₁ * U + V * M₂) *ᵥ y = 0 := by rw [hUV, Matrix.zero_mulVec]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM₂y,
        Matrix.mulVec_zero, add_zero] at h0
      exact h0
    have hle1 : d₁ ≤ hammingWeight (U *ᵥ y) := hd₁ (U *ᵥ y) hM₁Uy hUy
    have hle2 : hammingWeight (U *ᵥ y) ≤ matHammingWeight U :=
      hammingWeight_mulVec_le_matHammingWeight U y
    have hle3 : matHammingWeight U ≤ hgpWeight (U, V) := Nat.le_add_right _ _
    exact le_trans (min_le_left d₁ d₂T) (le_trans hle1 (le_trans hle2 hle3))
  · by_cases hC2 : ∃ p : Fin r₁ → ZMod 3, M₁ᵀ *ᵥ p = 0 ∧ Vᵀ *ᵥ p ≠ 0
    · obtain ⟨p, hM₁p, hVp⟩ := hC2
      have hM₂Vp : M₂ᵀ *ᵥ (Vᵀ *ᵥ p) = 0 := by
        have hT : Uᵀ * M₁ᵀ + M₂ᵀ * Vᵀ = 0 := by
          have := congrArg Matrix.transpose hUV
          simpa [Matrix.transpose_add, Matrix.transpose_mul] using this
        have h0 : (Uᵀ * M₁ᵀ + M₂ᵀ * Vᵀ) *ᵥ p = 0 := by rw [hT, Matrix.zero_mulVec]
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM₁p,
          Matrix.mulVec_zero, zero_add] at h0
        exact h0
      have hle1 : d₂T ≤ hammingWeight (Vᵀ *ᵥ p) := hd₂T (Vᵀ *ᵥ p) hM₂Vp hVp
      have hle2 : hammingWeight (Vᵀ *ᵥ p) ≤ matHammingWeight Vᵀ :=
        hammingWeight_mulVec_le_matHammingWeight Vᵀ p
      rw [matHammingWeight_transpose] at hle2
      have hle3 : matHammingWeight V ≤ hgpWeight (U, V) := Nat.le_add_left _ _
      exact le_trans (min_le_right d₁ d₂T) (le_trans hle1 (le_trans hle2 hle3))
    · -- Neither Case 1 nor Case 2 holds: construct `X + Y` with `hgpD2 M₁ M₂ (X + Y) = (U, V)`.
      exfalso
      apply hnr
      push Not at hC1 hC2
      have hRowU : ∀ i : Fin m₁, ∃ x : Fin r₂ → ZMod 3, M₂ᵀ *ᵥ x = U i := by
        intro i
        rw [← zmod3_mem_range_transpose_iff M₂ (U i)]
        intro y hy
        have hUy0 := hC1 y hy
        have hi := congrFun hUy0 i
        simpa [zmod3Dot, Matrix.mulVec, dotProduct] using hi
      let X : Matrix (Fin m₁) (Fin r₂) (ZMod 3) := Matrix.of fun i => Classical.choose (hRowU i)
      have hXM₂ : X * M₂ = U := by
        ext i j
        rw [Matrix.mul_apply]
        have hx := congrFun (Classical.choose_spec (hRowU i)) j
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, X, mul_comm] using hx
      let W : Matrix (Fin r₁) (Fin r₂) (ZMod 3) := V + M₁ * X
      have hWM₂ : W * M₂ = 0 := by
        dsimp only [W]
        rw [Matrix.add_mul, Matrix.mul_assoc, hXM₂, add_comm]
        exact hUV
      have hW_row : ∀ i : Fin r₁, (W i) ∈ LinearMap.ker M₂ᵀ.mulVecLin := by
        intro i
        change M₂ᵀ *ᵥ (W i) = 0
        ext j
        have h0 := congrFun (congrFun hWM₂ i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          mul_comm] using h0
      have hWT_van : ∀ p : Fin r₁ → ZMod 3, M₁ᵀ *ᵥ p = 0 → Wᵀ *ᵥ p = 0 := by
        intro p hp
        have h1 : Vᵀ *ᵥ p = 0 := hC2 p hp
        have h2 : (M₁ * X)ᵀ *ᵥ p = 0 := by
          rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hp, Matrix.mulVec_zero]
        dsimp only [W]
        rw [Matrix.transpose_add, Matrix.add_mulVec, h1, h2, add_zero]
      let b2 := Module.finBasis (ZMod 3) (LinearMap.ker M₂ᵀ.mulVecLin)
      let s := Module.finrank (ZMod 3) (LinearMap.ker M₂ᵀ.mulVecLin)
      let C : Matrix (Fin r₁) (Fin s) (ZMod 3) := fun i a => b2.repr ⟨W i, hW_row i⟩ a
      have hW_exp : ∀ i j, W i j = ∑ a : Fin s, C i a * (b2 a).1 j := by
        intro i j
        have hsum := congrFun (congrArg Subtype.val (b2.sum_repr ⟨W i, hW_row i⟩)) j
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hsum
        exact hsum.symm
      have hColC : ∀ a : Fin s, ∃ y : Fin m₁ → ZMod 3, M₁ *ᵥ y = fun i => C i a := by
        intro a
        have htrans : (M₁ᵀ)ᵀ = M₁ := Matrix.transpose_transpose M₁
        rw [← htrans]
        rw [← zmod3_mem_range_transpose_iff M₁ᵀ (fun i => C i a)]
        intro p hp
        have hcomb : (∑ a' : Fin s, (zmod3Dot (fun i => C i a') p) • b2 a') = 0 := by
          apply Subtype.ext
          ext j
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
          have h0 : (Wᵀ *ᵥ p) j = 0 := congrFun (hWT_van p hp) j
          rw [← h0, Matrix.mulVec, dotProduct]
          have hrew :
              ∑ i : Fin r₁, Wᵀ j i * p i =
                ∑ a' : Fin s, zmod3Dot (fun i => C i a') p * (b2 a').1 j := by
            simp_rw [Matrix.transpose_apply, hW_exp, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a' _ => ?_
            simp only [zmod3Dot, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          exact hrew.symm
        exact Fintype.linearIndependent_iff.mp b2.linearIndependent _ hcomb a
      let Y : Matrix (Fin m₁) (Fin r₂) (ZMod 3) :=
        Matrix.of fun k j => -∑ a : Fin s, Classical.choose (hColC a) k * (b2 a).1 j
      have hYM₂ : Y * M₂ = 0 := by
        ext k l
        rw [Matrix.mul_apply, Matrix.zero_apply]
        simp only [Y, Matrix.of_apply, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
        rw [neg_eq_zero, Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        have ha : (M₂ᵀ *ᵥ (b2 a).1) l = 0 := congrFun (LinearMap.mem_ker.mp (b2 a).2) l
        have hfac :
            ∑ j : Fin r₂, Classical.choose (hColC a) k * (b2 a).1 j * M₂ j l =
              Classical.choose (hColC a) k * (M₂ᵀ *ᵥ (b2 a).1) l := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfac, ha, mul_zero]
      have hM₁Y : -(M₁ * Y) = W := by
        ext i j
        rw [Matrix.neg_apply, Matrix.mul_apply]
        simp only [Y, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, hW_exp i j]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha := congrFun (Classical.choose_spec (hColC a)) i
        rw [← ha, Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      refine ⟨X + Y, ?_⟩
      change ((X + Y) * M₂, -(M₁ * (X + Y))) = (U, V)
      ext i j
      · simp [Matrix.add_mul, hXM₂, hYM₂]
      · have h2 : -(M₁ * (X + Y)) = V := by
          rw [Matrix.mul_add, neg_add, hM₁Y]; dsimp only [W]; abel
        exact congrFun (congrFun h2 i) j

private theorem hgp_dual_distance_lower_bound {m₁ r₁ m₂ r₂ d₂ d₁T : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)) (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3))
    (hd₂ : HasMinDistance M₂ d₂) (hd₁T : HasMinDistance M₁ᵀ d₁T)
    (c : Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3))
    (hker : c ∈ LinearMap.ker (hgpD2T M₁ M₂)) (hnr : c ∉ LinearMap.range (hgpD1T M₁ M₂)) :
    min d₂ d₁T ≤ hgpWeight c := by
  rcases c with ⟨U, V⟩
  let c' : Matrix (Fin m₂) (Fin m₁) (ZMod 3) × Matrix (Fin r₂) (Fin r₁) (ZMod 3) := (Uᵀ, -Vᵀ)
  have hker' : c' ∈ LinearMap.ker (hgpD1 M₂ M₁) := by
    change M₂ * Uᵀ + (-Vᵀ) * M₁ = 0
    have h0 : U * M₂ᵀ - M₁ᵀ * V = 0 := LinearMap.mem_ker.mp hker
    have hT := congrArg Matrix.transpose h0
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] at hT
    rw [Matrix.neg_mul, ← sub_eq_add_neg]
    exact hT
  have hnr' : c' ∉ LinearMap.range (hgpD2 M₂ M₁) := by
    rintro ⟨Z, hZ⟩
    apply hnr
    refine ⟨Zᵀ, ?_⟩
    have h1 : Z * M₁ = Uᵀ := (Prod.mk.inj hZ).1
    have h2 : -(M₂ * Z) = -Vᵀ := (Prod.mk.inj hZ).2
    have h1T : M₁ᵀ * Zᵀ = U := by
      have := congrArg Matrix.transpose h1
      simpa [Matrix.transpose_mul] using this
    have h2T : Zᵀ * M₂ᵀ = V := by
      have h2' : M₂ * Z = Vᵀ := neg_inj.mp h2
      have := congrArg Matrix.transpose h2'
      simpa [Matrix.transpose_mul] using this
    change (M₁ᵀ * Zᵀ, Zᵀ * M₂ᵀ) = (U, V)
    rw [h1T, h2T]
  have hbd := hgp_distance_lower_bound M₂ M₁ hd₂ hd₁T c' hker' hnr'
  have hwt : hgpWeight c' = hgpWeight (U, V) := by
    dsimp [c', hgpWeight]
    rw [matHammingWeight_neg, matHammingWeight_transpose, matHammingWeight_transpose]
  rwa [hwt] at hbd

private theorem hasMinDistance_of_ker_eq_bot {r m : ℕ}
    (M : Matrix (Fin r) (Fin m) (ZMod 3))
    (hbot : LinearMap.ker M.mulVecLin = ⊥) (d : ℕ) :
    HasMinDistance M d := by
  intro v hv hne
  have hmem : v ∈ LinearMap.ker M.mulVecLin := hv
  rw [hbot, Submodule.mem_bot] at hmem
  exact absurd hmem hne

private theorem exists_nontrivial_quotient_rep {V : Type*}
    [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    {S K : Submodule (ZMod 3) V}
    (hpos : 0 < Module.finrank (ZMod 3) (K ⧸ S.comap K.subtype)) :
    ∃ x ∈ K, x ∉ S := by
  have hnt : Nontrivial (K ⧸ S.comap K.subtype) :=
    Module.nontrivial_of_finrank_pos hpos
  obtain ⟨q, hq⟩ := exists_ne (0 : K ⧸ S.comap K.subtype)
  obtain ⟨⟨x, hxK⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨x, hxK, ?_⟩
  intro hxS
  apply hq
  rw [Submodule.Quotient.mk_eq_zero]
  exact hxS

end HGPHelpers

section GeneralPathHelpers

private theorem hammingWeight_zero {n : ℕ} : hammingWeight (0 : Fin n → ZMod 3) = 0 := by
  simp [hammingWeight, vecSupport]

private theorem hammingWeight_neg {n : ℕ} (v : Fin n → ZMod 3) :
    hammingWeight (-v) = hammingWeight v := by
  unfold hammingWeight vecSupport
  congr 1; ext i; simp

private theorem hammingWeight_add_le {n : ℕ} (u v : Fin n → ZMod 3) :
    hammingWeight (u + v) ≤ hammingWeight u + hammingWeight v := by
  unfold hammingWeight vecSupport
  have hsub :
      (Finset.univ.filter fun i : Fin n => (u + v) i ≠ 0) ⊆
        (Finset.univ.filter fun i : Fin n => u i ≠ 0) ∪
          (Finset.univ.filter fun i : Fin n => v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hi ⊢
    by_contra hboth
    push Not at hboth
    rw [hboth.1, hboth.2, add_zero] at hi
    exact hi rfl
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem reducedWeight_le {n₃ n₂ : ℕ}
    (d : (Fin n₃ → ZMod 3) →ₗ[ZMod 3] (Fin n₂ → ZMod 3))
    (c : Fin n₂ → ZMod 3) (x : Fin n₃ → ZMod 3) :
    reducedWeight d c ≤ hammingWeight (c + d x) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

private theorem reducedWeight_exists {n₃ n₂ : ℕ}
    (d : (Fin n₃ → ZMod 3) →ₗ[ZMod 3] (Fin n₂ → ZMod 3))
    (c : Fin n₂ → ZMod 3) :
    ∃ x : Fin n₃ → ZMod 3, reducedWeight d c = hammingWeight (c + d x) := by
  have hmem := Finset.min'_mem
    (Finset.univ.image (fun x : Fin n₃ → ZMod 3 => hammingWeight (c + d x)))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
  exact ⟨x, hx.symm⟩

private theorem reducedWeight_step_le {n₃ n₂ : ℕ}
    (d : (Fin n₃ → ZMod 3) →ₗ[ZMod 3] (Fin n₂ → ZMod 3))
    (c₁ c₂ : Fin n₂ → ZMod 3) :
    reducedWeight d c₁ ≤ reducedWeight d c₂ + hammingWeight (c₁ - c₂) := by
  obtain ⟨x₂, hx₂⟩ := reducedWeight_exists d c₂
  have h1 := reducedWeight_le d c₁ x₂
  have hEq : c₁ + d x₂ = (c₂ + d x₂) + (c₁ - c₂) := by abel
  rw [hEq] at h1
  calc
    reducedWeight d c₁ ≤ hammingWeight ((c₂ + d x₂) + (c₁ - c₂)) := h1
    _ ≤ hammingWeight (c₂ + d x₂) + hammingWeight (c₁ - c₂) := hammingWeight_add_le _ _
    _ = reducedWeight d c₂ + hammingWeight (c₁ - c₂) := by rw [hx₂]

private theorem discrete_ivt_nat :
    ∀ {T : ℕ} (f : Fin (T + 1) → ℕ) (target : ℕ),
      f 0 ≤ target →
      target ≤ f (Fin.last T) →
      (∀ t : Fin T, f t.succ ≤ f t.castSucc + 1) →
      ∃ t : Fin (T + 1), f t = target
  | 0, f, target, h0, hlast, _ => ⟨0, by
      have : Fin.last 0 = (0 : Fin 1) := rfl
      rw [this] at hlast; omega⟩
  | T + 1, f, target, h0, hlast, hstep => by
      by_cases hprev : target ≤ f (Fin.last T).castSucc
      · obtain ⟨t, ht⟩ := discrete_ivt_nat (fun i : Fin (T + 1) => f i.castSucc) target h0 hprev
          (fun i => hstep i.castSucc)
        exact ⟨t.castSucc, ht⟩
      · have h1 := hstep (Fin.last T)
        have hlt : f (Fin.last T).castSucc < target := lt_of_not_ge hprev
        have heq : f (Fin.last (T + 1)) = target := by
          have : (Fin.last T).succ = Fin.last (T + 1) := by ext; simp
          rw [this] at h1
          omega
        exact ⟨Fin.last (T + 1), heq⟩

end GeneralPathHelpers

section Toric4DHelpers

private theorem toric4Shift_comm (L : ℕ) (μ ν : Fin 4) (x : Toric4Vertex L) :
    toric4Shift L μ (toric4Shift L ν x) = toric4Shift L ν (toric4Shift L μ x) := by
  by_cases h : μ = ν
  · subst h; rfl
  · unfold toric4Shift
    rw [Function.update_of_ne h, Function.update_of_ne (Ne.symm h), Function.update_comm h]

private theorem toric4Diff_comm (L : ℕ) (μ ν : Fin 4) (f : Toric4Vertex L → ZMod 3)
    (x : Toric4Vertex L) :
    toric4Diff L μ (toric4Diff L ν f) x = toric4Diff L ν (toric4Diff L μ f) x := by
  unfold toric4Diff
  rw [toric4Shift_comm L ν μ x]
  ring

private theorem toric4Diff_add (L : ℕ) (μ : Fin 4) (f g : Toric4Vertex L → ZMod 3)
    (x : Toric4Vertex L) :
    toric4Diff L μ (fun y => f y + g y) x = toric4Diff L μ f x + toric4Diff L μ g x := by
  unfold toric4Diff; ring

private theorem toric4Diff_sub (L : ℕ) (μ : Fin 4) (f g : Toric4Vertex L → ZMod 3)
    (x : Toric4Vertex L) :
    toric4Diff L μ (fun y => f y - g y) x = toric4Diff L μ f x - toric4Diff L μ g x := by
  unfold toric4Diff; ring

private theorem toric4Diff_neg (L : ℕ) (μ : Fin 4) (f : Toric4Vertex L → ZMod 3)
    (x : Toric4Vertex L) :
    toric4Diff L μ (fun y => -f y) x = -toric4Diff L μ f x := by
  unfold toric4Diff; ring

private theorem toric4Shift_vec0 (L : ℕ) (a b c d : ZMod L) :
    toric4Shift L 0 ![a, b, c, d] = ![a - 1, b, c, d] := by
  ext i; fin_cases i <;> simp [toric4Shift]

private theorem toric4Shift_vec1 (L : ℕ) (a b c d : ZMod L) :
    toric4Shift L 1 ![a, b, c, d] = ![a, b - 1, c, d] := by
  ext i; fin_cases i <;> simp [toric4Shift]

private theorem toric4Shift_vec2 (L : ℕ) (a b c d : ZMod L) :
    toric4Shift L 2 ![a, b, c, d] = ![a, b, c - 1, d] := by
  ext i; fin_cases i <;> simp [toric4Shift]

private theorem toric4Shift_vec3 (L : ℕ) (a b c d : ZMod L) :
    toric4Shift L 3 ![a, b, c, d] = ![a, b, c, d - 1] := by
  ext i; fin_cases i <;> simp [toric4Shift]

private theorem toric4Vertex_eq_vec {L : ℕ} (x : Toric4Vertex L) :
    x = ![x 0, x 1, x 2, x 3] := by
  ext i; fin_cases i <;> rfl

private theorem zmod_sum_diff_eq_zero {L : ℕ} [NeZero L] (f : ZMod L → ZMod 3) :
    ∑ t : ZMod L, (f t - f (t - 1)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hshift : (∑ t : ZMod L, f (t - 1)) = ∑ t : ZMod L, f t :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun _ => rfl
  rw [hshift, sub_self]

private theorem zmod_sum2_diff_left {L : ℕ} [NeZero L] (f : ZMod L → ZMod L → ZMod 3) :
    (∑ s : ZMod L, ∑ t : ZMod L, f s t) - (∑ s : ZMod L, ∑ t : ZMod L, f (s - 1) t) = 0 := by
  have hshift : (∑ s : ZMod L, ∑ t : ZMod L, f (s - 1) t) = ∑ s : ZMod L, ∑ t : ZMod L, f s t :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun _ => rfl
  rw [hshift, sub_self]

private theorem zmod_sum2_diff_right {L : ℕ} [NeZero L] (f : ZMod L → ZMod L → ZMod 3) :
    (∑ s : ZMod L, ∑ t : ZMod L, f s t) - (∑ s : ZMod L, ∑ t : ZMod L, f s (t - 1)) = 0 := by
  have hshift : (∑ s : ZMod L, ∑ t : ZMod L, f s (t - 1)) = ∑ s : ZMod L, ∑ t : ZMod L, f s t :=
    Finset.sum_congr rfl fun s _ =>
      Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun _ => rfl
  rw [hshift, sub_self]

private theorem toric4D_d2_comp_d3 (L : ℕ) :
    (toric4D_d2 L).comp (toric4D_d3 L) = 0 := by
  apply LinearMap.ext; intro b
  ext μ x
  fin_cases μ
  · change -toric4Diff L 1 (fun y => toric4Diff L 2 (b 0) y + toric4Diff L 3 (b 1) y) x -
        toric4Diff L 2 (fun y => -toric4Diff L 1 (b 0) y + toric4Diff L 3 (b 2) y) x -
        toric4Diff L 3 (fun y => -toric4Diff L 1 (b 1) y - toric4Diff L 2 (b 2) y) x = 0
    simp only [toric4Diff_add, toric4Diff_sub, toric4Diff_neg]
    rw [toric4Diff_comm L 1 2, toric4Diff_comm L 1 3, toric4Diff_comm L 2 3]
    ring
  · change toric4Diff L 0 (fun y => toric4Diff L 2 (b 0) y + toric4Diff L 3 (b 1) y) x -
        toric4Diff L 2 (fun y => toric4Diff L 0 (b 0) y + toric4Diff L 3 (b 3) y) x -
        toric4Diff L 3 (fun y => toric4Diff L 0 (b 1) y - toric4Diff L 2 (b 3) y) x = 0
    simp only [toric4Diff_add, toric4Diff_sub]
    rw [toric4Diff_comm L 0 2, toric4Diff_comm L 0 3, toric4Diff_comm L 2 3]
    ring
  · change toric4Diff L 0 (fun y => -toric4Diff L 1 (b 0) y + toric4Diff L 3 (b 2) y) x +
        toric4Diff L 1 (fun y => toric4Diff L 0 (b 0) y + toric4Diff L 3 (b 3) y) x -
        toric4Diff L 3 (fun y => toric4Diff L 0 (b 2) y + toric4Diff L 1 (b 3) y) x = 0
    simp only [toric4Diff_add, toric4Diff_neg]
    rw [toric4Diff_comm L 0 1, toric4Diff_comm L 0 3, toric4Diff_comm L 1 3]
    ring
  · change toric4Diff L 0 (fun y => -toric4Diff L 1 (b 1) y - toric4Diff L 2 (b 2) y) x +
        toric4Diff L 1 (fun y => toric4Diff L 0 (b 1) y - toric4Diff L 2 (b 3) y) x +
        toric4Diff L 2 (fun y => toric4Diff L 0 (b 2) y + toric4Diff L 1 (b 3) y) x = 0
    simp only [toric4Diff_add, toric4Diff_sub, toric4Diff_neg]
    rw [toric4Diff_comm L 0 1, toric4Diff_comm L 0 2, toric4Diff_comm L 1 2]
    ring

private theorem toric4D_slice_add {L : ℕ} [NeZero L] (p : Fin 6)
    (z₁ z₂ : Fin 6 → Toric4Vertex L → ZMod 3) (u v : ZMod L) :
    toric4D_slice p (z₁ + z₂) u v = toric4D_slice p z₁ u v + toric4D_slice p z₂ u v := by
  fin_cases p <;> simp [toric4D_slice, Finset.sum_add_distrib]

private theorem toric4D_slice_d3 {L : ℕ} [NeZero L] (p : Fin 6)
    (b : Fin 4 → Toric4Vertex L → ZMod 3) (u v : ZMod L) :
    toric4D_slice p (toric4D_d3 L b) u v = 0 := by
  fin_cases p
  · simp only [toric4D_slice, toric4D_d3, LinearMap.coe_mk, AddHom.coe_mk, toric4Diff,
      toric4Shift_vec2, toric4Shift_vec3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [zmod_sum2_diff_left (fun s t => b 0 ![u, v, s, t]),
      zmod_sum2_diff_right (fun s t => b 1 ![u, v, s, t]), add_zero]
  · simp only [toric4D_slice, toric4D_d3, LinearMap.coe_mk, AddHom.coe_mk, toric4Diff,
      toric4Shift_vec1, toric4Shift_vec3, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rw [zmod_sum2_diff_left (fun s t => b 0 ![u, s, v, t]),
      zmod_sum2_diff_right (fun s t => b 2 ![u, s, v, t]), neg_zero, add_zero]
  · simp only [toric4D_slice, toric4D_d3, LinearMap.coe_mk, AddHom.coe_mk, toric4Diff,
      toric4Shift_vec1, toric4Shift_vec2, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [zmod_sum2_diff_left (fun s t => b 1 ![u, s, t, v]),
      zmod_sum2_diff_right (fun s t => b 2 ![u, s, t, v]), neg_zero, sub_zero]
  · simp only [toric4D_slice, toric4D_d3, LinearMap.coe_mk, AddHom.coe_mk, toric4Diff,
      toric4Shift_vec0, toric4Shift_vec3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [zmod_sum2_diff_left (fun s t => b 0 ![s, u, v, t]),
      zmod_sum2_diff_right (fun s t => b 3 ![s, u, v, t]), add_zero]
  · simp only [toric4D_slice, toric4D_d3, LinearMap.coe_mk, AddHom.coe_mk, toric4Diff,
      toric4Shift_vec0, toric4Shift_vec2, Finset.sum_sub_distrib]
    rw [zmod_sum2_diff_left (fun s t => b 1 ![s, u, t, v]),
      zmod_sum2_diff_right (fun s t => b 3 ![s, u, t, v]), sub_zero]
  · simp only [toric4D_slice, toric4D_d3, LinearMap.coe_mk, AddHom.coe_mk, toric4Diff,
      toric4Shift_vec0, toric4Shift_vec1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [zmod_sum2_diff_left (fun s t => b 2 ![s, t, u, v]),
      zmod_sum2_diff_right (fun s t => b 3 ![s, t, u, v]), add_zero]

private def toric4PlaneEmbed {L : ℕ} (p : Fin 6) (u v s t : ZMod L) : Toric4Vertex L :=
  match p with
  | ⟨0, _⟩ => ![u, v, s, t]
  | ⟨1, _⟩ => ![u, s, v, t]
  | ⟨2, _⟩ => ![u, s, t, v]
  | ⟨3, _⟩ => ![s, u, v, t]
  | ⟨4, _⟩ => ![s, u, t, v]
  | ⟨5, _⟩ => ![s, t, u, v]

private def toric4PlaneGradAxisU (p : Fin 6) : Fin 4 :=
  match p with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 3

private def toric4PlaneGradAxisV (p : Fin 6) : Fin 4 :=
  match p with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2

private theorem toric4PlaneGradAxis_ne (p : Fin 6) :
    toric4PlaneGradAxisU p ≠ toric4PlaneGradAxisV p := by
  fin_cases p <;> decide

private theorem toric4PlaneEmbed_injective {L : ℕ} (p : Fin 6) :
    Function.Injective (fun q : (ZMod L × ZMod L) × (ZMod L × ZMod L) =>
      toric4PlaneEmbed p q.1.1 q.1.2 q.2.1 q.2.2) := by
  intro ⟨⟨u₁, v₁⟩, ⟨s₁, t₁⟩⟩ ⟨⟨u₂, v₂⟩, ⟨s₂, t₂⟩⟩ h
  fin_cases p <;>
    (have h0 := congrFun h 0; have h1 := congrFun h 1
     have h2 := congrFun h 2; have h3 := congrFun h 3
     simp only [toric4PlaneEmbed, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val] at h0 h1 h2 h3
     subst h0; subst h1; subst h2; subst h3; rfl)

private theorem toric4D_slice_grad_eq {L : ℕ} [NeZero L] (p : Fin 6)
    (z : Fin 6 → Toric4Vertex L → ZMod 3) (u v : ZMod L) :
    (toric4D_slice p z u v - toric4D_slice p z (u - 1) v =
        ∑ s : ZMod L, ∑ t : ZMod L,
          toric4D_d2 L z (toric4PlaneGradAxisU p) (toric4PlaneEmbed p u v s t)) ∧
    (toric4D_slice p z u v - toric4D_slice p z u (v - 1) =
        -(∑ s : ZMod L, ∑ t : ZMod L,
          toric4D_d2 L z (toric4PlaneGradAxisV p) (toric4PlaneEmbed p u v s t))) := by
  fin_cases p
  · constructor
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisU, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec0, toric4Shift_vec2,
        toric4Shift_vec3, Finset.sum_sub_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 3 ![u, v, s, t]),
        zmod_sum2_diff_right (fun s t => z 4 ![u, v, s, t]), sub_zero, sub_zero]
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisV, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec1, toric4Shift_vec2,
        toric4Shift_vec3, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 1 ![u, v, s, t]),
        zmod_sum2_diff_right (fun s t => z 2 ![u, v, s, t]), sub_zero, sub_zero, neg_neg]
  · constructor
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisU, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec0, toric4Shift_vec1,
        toric4Shift_vec3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 3 ![u, s, v, t]),
        zmod_sum2_diff_right (fun s t => z 5 ![u, s, v, t]), add_zero, sub_zero]
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisV, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec1, toric4Shift_vec2,
        toric4Shift_vec3, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 0 ![u, s, v, t]),
        zmod_sum2_diff_right (fun s t => z 2 ![u, s, v, t]), neg_zero, zero_sub, sub_zero, neg_neg]
  · constructor
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisU, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec0, toric4Shift_vec1,
        toric4Shift_vec2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 4 ![u, s, t, v]),
        zmod_sum2_diff_right (fun s t => z 5 ![u, s, t, v]), add_zero, add_zero]
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisV, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec1, toric4Shift_vec2,
        toric4Shift_vec3, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 0 ![u, s, t, v]),
        zmod_sum2_diff_right (fun s t => z 1 ![u, s, t, v]), neg_zero, sub_zero, zero_sub, neg_neg]
  · constructor
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisU, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec0, toric4Shift_vec1,
        toric4Shift_vec3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 1 ![s, u, v, t]),
        zmod_sum2_diff_right (fun s t => z 5 ![s, u, v, t]), zero_add, sub_zero]
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisV, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec0, toric4Shift_vec2,
        toric4Shift_vec3, Finset.sum_sub_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 0 ![s, u, v, t]),
        zmod_sum2_diff_right (fun s t => z 4 ![s, u, v, t]), zero_sub, sub_zero, neg_neg]
  · constructor
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisU, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec0, toric4Shift_vec1,
        toric4Shift_vec2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 2 ![s, u, t, v]),
        zmod_sum2_diff_right (fun s t => z 5 ![s, u, t, v]), zero_add, add_zero]
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisV, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec0, toric4Shift_vec2,
        toric4Shift_vec3, Finset.sum_sub_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 0 ![s, u, t, v]),
        zmod_sum2_diff_right (fun s t => z 3 ![s, u, t, v]), sub_zero, zero_sub, neg_neg]
  · constructor
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisU, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec0, toric4Shift_vec1,
        toric4Shift_vec2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 2 ![s, t, u, v]),
        zmod_sum2_diff_right (fun s t => z 4 ![s, t, u, v]), zero_add, zero_add]
    · simp only [toric4D_slice, toric4D_d2, toric4PlaneGradAxisV, toric4PlaneEmbed,
        LinearMap.coe_mk, AddHom.coe_mk, toric4Diff, toric4Shift_vec0, toric4Shift_vec1,
        toric4Shift_vec3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [zmod_sum2_diff_left (fun s t => z 1 ![s, t, u, v]),
        zmod_sum2_diff_right (fun s t => z 3 ![s, t, u, v]), zero_add, zero_sub, neg_neg]

private theorem zmod_const_of_diff_eq_zero_ne_zero {L : ℕ} [NeZero L]
    (f : ZMod L → ZMod 3) (h : ∀ t : ZMod L, t ≠ 0 → f t - f (t - 1) = 0) :
    ∀ t : ZMod L, f t = f 0 := by
  have hnat : ∀ k : ℕ, k < L → f (k : ZMod L) = f 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hne : ((k + 1 : ℕ) : ZMod L) ≠ 0 := by
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hk] at hv
          omega
        have hstep := h ((k + 1 : ℕ) : ZMod L) hne
        have hsub : ((k + 1 : ℕ) : ZMod L) - 1 = (k : ZMod L) := by push_cast; ring
        rw [hsub] at hstep
        exact (sub_eq_zero.mp hstep).trans (ih (by omega))
  intro t
  rw [← ZMod.natCast_zmod_val t]
  exact hnat t.val (ZMod.val_lt t)

private theorem toric4D_slice_const_of_ker {L : ℕ} [NeZero L]
    {z : Fin 6 → Toric4Vertex L → ZMod 3} (hz : z ∈ LinearMap.ker (toric4D_d2 L))
    (p : Fin 6) (u v : ZMod L) :
    toric4D_slice p z u v = toric4D_slice p z 0 0 := by
  have hd2 : toric4D_d2 L z = 0 := LinearMap.mem_ker.mp hz
  have hu : ∀ a b : ZMod L, toric4D_slice p z a b = toric4D_slice p z 0 b := fun a b =>
    zmod_const_of_diff_eq_zero_ne_zero (fun x => toric4D_slice p z x b) (fun x _ => by
      rw [(toric4D_slice_grad_eq p z x b).1, hd2]; simp) a
  have hv : ∀ b : ZMod L, toric4D_slice p z 0 b = toric4D_slice p z 0 0 := fun b =>
    zmod_const_of_diff_eq_zero_ne_zero (fun y => toric4D_slice p z 0 y) (fun y _ => by
      rw [(toric4D_slice_grad_eq p z 0 y).2, hd2]; simp) b
  rw [hu u v, hv v]

-- 1D deformation-retraction homotopy operator along axis `μ : Fin 4` (works for every `L ≥ 1`).
private def toric4H (L : ℕ) [NeZero L] (μ : Fin 4) (f : Toric4Vertex L → ZMod 3)
    (x : Toric4Vertex L) : ZMod 3 :=
  -∑ j ∈ (Finset.univ.filter fun j : ZMod L => (x μ).val < j.val), f (Function.update x μ j)

private theorem zmod_sub_one_val_of_ne_zero {L : ℕ} [NeZero L] {a : ZMod L} (ha : a ≠ 0) :
    (a - 1).val = a.val - 1 := by
  have hpos : 0 < a.val := by
    by_contra h0
    have hv0 : a.val = 0 := by omega
    apply ha
    rw [← ZMod.natCast_zmod_val a, hv0, Nat.cast_zero]
  have hlt : a.val - 1 < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a)
  have hcast : (((a.val - 1 : ℕ) : ZMod L)) = a - 1 := by
    have h1 : (((a.val - 1 : ℕ) : ZMod L)) + 1 = a := by
      have hadd : ((a.val - 1 + 1 : ℕ) : ZMod L) = (((a.val - 1 : ℕ) : ZMod L)) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [← hadd, Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val]
    exact eq_sub_of_add_eq h1
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private theorem zmod_neg_one_val {L : ℕ} [NeZero L] :
    ((0 : ZMod L) - 1).val = L - 1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hcast : (((L - 1 : ℕ) : ZMod L)) = (0 : ZMod L) - 1 := by
    have h1 : (((L - 1 : ℕ) : ZMod L)) + 1 = 0 := by
      have hadd : ((L - 1 + 1 : ℕ) : ZMod L) = (((L - 1 : ℕ) : ZMod L)) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [← hadd, Nat.sub_add_cancel hL, ZMod.natCast_self]
    exact eq_sub_of_add_eq h1
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem toric4Diff_toric4H {L : ℕ} [NeZero L] (μ : Fin 4)
    (f : Toric4Vertex L → ZMod 3) (x : Toric4Vertex L) :
    toric4Diff L μ (toric4H L μ f) x =
      f x - (if x μ = 0 then ∑ t : ZMod L, f (Function.update x μ t) else 0) := by
  unfold toric4Diff toric4H toric4Shift
  have hupd_eq : ∀ j : ZMod L,
      Function.update (Function.update x μ (x μ - 1)) μ j = Function.update x μ j := by
    intro j; ext ν; by_cases h : ν = μ <;> simp [h]
  simp only [Function.update_self, hupd_eq]
  by_cases hx0 : x μ = 0
  · simp only [hx0, ↓reduceIte]
    have hgt0 : (Finset.univ.filter fun j : ZMod L => ((0 : ZMod L).val) < j.val) =
        Finset.univ.erase (0 : ZMod L) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        ZMod.val_zero]
      constructor
      · intro hpos h0; subst h0; simp at hpos
      · intro hne
        by_contra h0
        have hv0 : j.val = 0 := by omega
        apply hne; rw [← ZMod.natCast_zmod_val j, hv0, Nat.cast_zero]
    have hempty : (Finset.univ.filter fun j : ZMod L => ((0 : ZMod L) - 1).val < j.val) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        zmod_neg_one_val]
      have hlt := ZMod.val_lt j
      omega
    rw [hgt0, hempty, Finset.sum_empty, neg_zero, sub_zero]
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : ZMod L => f (Function.update x μ j))
      (Finset.mem_univ (0 : ZMod L))
    have hx_upd : Function.update x μ (0 : ZMod L) = x := by
      rw [← hx0, Function.update_eq_self]
    rw [hx_upd] at hsplit
    calc
      -(∑ j ∈ Finset.univ.erase (0 : ZMod L), f (Function.update x μ j))
          = f x - (f x + ∑ j ∈ Finset.univ.erase (0 : ZMod L), f (Function.update x μ j)) := by ring
      _ = f x - ∑ t : ZMod L, f (Function.update x μ t) := by rw [hsplit]
  · simp only [hx0, ↓reduceIte, sub_zero]
    have hval := zmod_sub_one_val_of_ne_zero hx0
    have hpos : 0 < (x μ).val := by
      by_contra h0
      have hv0 : (x μ).val = 0 := by omega
      apply hx0; rw [← ZMod.natCast_zmod_val (x μ), hv0, Nat.cast_zero]
    have hins :
        (Finset.univ.filter fun j : ZMod L => (x μ - 1).val < j.val) =
          insert (x μ) (Finset.univ.filter fun j : ZMod L => (x μ).val < j.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval]
      constructor
      · intro hlt
        by_cases hEq : j.val = (x μ).val
        · left; exact ZMod.val_injective L hEq
        · right; omega
      · rintro (rfl | hgt) <;> omega
    have hnot : x μ ∉ (Finset.univ.filter fun j : ZMod L => (x μ).val < j.val) := by
      simp
    rw [hins, Finset.sum_insert hnot, Function.update_eq_self]
    ring

private theorem toric4H_zero_of_ne_zero {L : ℕ} [NeZero L] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {f : Toric4Vertex L → ZMod 3} (hf : ∀ y, y ν ≠ 0 → f y = 0)
    (x : Toric4Vertex L) (hx : x ν ≠ 0) :
    toric4H L μ f x = 0 := by
  unfold toric4H
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  apply hf
  rw [Function.update_of_ne (Ne.symm hμν)]
  exact hx

private theorem toric4Diff_toric4H_other {L : ℕ} [NeZero L] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {f : Toric4Vertex L → ZMod 3} (hf : ∀ y, toric4Diff L ν f y = 0)
    (x : Toric4Vertex L) :
    toric4Diff L ν (toric4H L μ f) x = 0 := by
  unfold toric4Diff toric4H
  have hcoord : toric4Shift L ν x μ = x μ := Function.update_of_ne hμν _ _
  rw [hcoord, sub_neg_eq_add, neg_add_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsw : Function.update (toric4Shift L ν x) μ j = toric4Shift L ν (Function.update x μ j) := by
    unfold toric4Shift
    rw [Function.update_of_ne (Ne.symm hμν), Function.update_comm hμν]
  rw [hsw]
  exact sub_eq_zero.mp (hf (Function.update x μ j))

private theorem toric4D_ker_sub_range_of_slice_zero {L : ℕ} [NeZero L]
    {z : Fin 6 → Toric4Vertex L → ZMod 3}
    (hz : z ∈ LinearMap.ker (toric4D_d2 L))
    (hslice : ∀ p : Fin 6, toric4D_slice p z 0 0 = 0) :
    z ∈ LinearMap.range (toric4D_d3 L) := by
  have hslice_all : ∀ (w : Fin 6 → Toric4Vertex L → ZMod 3),
      (w - z ∈ LinearMap.range (toric4D_d3 L)) →
      ∀ (p : Fin 6) (u v : ZMod L), toric4D_slice p w u v = 0 := by
    intro w ⟨b, hb⟩ p u v
    have hw : w = z + toric4D_d3 L b := eq_add_of_sub_eq' hb.symm
    rw [hw, toric4D_slice_add, toric4D_slice_d3, add_zero, toric4D_slice_const_of_ker hz, hslice p]
  have hker_of_diff : ∀ (w : Fin 6 → Toric4Vertex L → ZMod 3),
      (w - z ∈ LinearMap.range (toric4D_d3 L)) → toric4D_d2 L w = 0 := by
    intro w ⟨b, hb⟩
    have hw : w = z + toric4D_d3 L b := eq_add_of_sub_eq' hb.symm
    rw [hw, map_add, LinearMap.mem_ker.mp hz, zero_add]
    change (toric4D_d2 L).comp (toric4D_d3 L) b = 0
    rw [toric4D_d2_comp_d3]; rfl
  -- Step 1: Compress `z 0, z 1, z 3` to the `x 3 = 0` hyperplane via `b1, b2, b3`.
  let bStep1 : Fin 4 → Toric4Vertex L → ZMod 3 :=
    fun c => match c with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => toric4H L 3 (z 0)
      | ⟨2, _⟩ => toric4H L 3 (z 1)
      | ⟨3, _⟩ => toric4H L 3 (z 3)
  let z1 := z - toric4D_d3 L bStep1
  have hz1_rel : z1 - z ∈ LinearMap.range (toric4D_d3 L) := by
    refine ⟨-bStep1, ?_⟩
    rw [map_neg]; dsimp only [z1]; abel
  have hz1_ker : toric4D_d2 L z1 = 0 := hker_of_diff z1 hz1_rel
  have hz1_0_supp : ∀ x : Toric4Vertex L, x 3 ≠ 0 → z1 0 x = 0 := by
    intro x hx
    change z 0 x - (toric4Diff L 2 0 x + toric4Diff L 3 (toric4H L 3 (z 0)) x) = 0
    rw [toric4Diff_toric4H]; simp [toric4Diff, hx]
  have hz1_1_supp : ∀ x : Toric4Vertex L, x 3 ≠ 0 → z1 1 x = 0 := by
    intro x hx
    change z 1 x - (-toric4Diff L 1 0 x + toric4Diff L 3 (toric4H L 3 (z 1)) x) = 0
    rw [toric4Diff_toric4H]; simp [toric4Diff, hx]
  have hz1_3_supp : ∀ x : Toric4Vertex L, x 3 ≠ 0 → z1 3 x = 0 := by
    intro x hx
    change z 3 x - (toric4Diff L 0 0 x + toric4Diff L 3 (toric4H L 3 (z 3)) x) = 0
    rw [toric4Diff_toric4H]; simp [toric4Diff, hx]
  -- Deduce `z1 2, z1 4, z1 5` are constant along axis 3.
  have hz1_2_c3 : ∀ x : Toric4Vertex L, toric4Diff L 3 (z1 2) x = 0 := by
    have hconst : ∀ a b c t : ZMod L, z1 2 ![a, b, c, t] = z1 2 ![a, b, c, 0] := fun a b c t =>
      zmod_const_of_diff_eq_zero_ne_zero (fun s => z1 2 ![a, b, c, s]) (fun s hs => by
        have h0 := congrFun (congrFun hz1_ker 0) ![a, b, c, s]
        change -toric4Diff L 1 (z1 0) ![a, b, c, s] - toric4Diff L 2 (z1 1) ![a, b, c, s] -
          toric4Diff L 3 (z1 2) ![a, b, c, s] = 0 at h0
        have ha : toric4Diff L 1 (z1 0) ![a, b, c, s] = 0 := by
          unfold toric4Diff; rw [toric4Shift_vec1, hz1_0_supp _ (by simpa using hs),
            hz1_0_supp _ (by simpa using hs), sub_self]
        have hb : toric4Diff L 2 (z1 1) ![a, b, c, s] = 0 := by
          unfold toric4Diff; rw [toric4Shift_vec2, hz1_1_supp _ (by simpa using hs),
            hz1_1_supp _ (by simpa using hs), sub_self]
        rw [ha, hb] at h0
        have h3 : toric4Diff L 3 (z1 2) ![a, b, c, s] = 0 := by
          simpa using neg_eq_zero.mp (by simpa using h0)
        simpa [toric4Diff, toric4Shift_vec3] using h3) t
    intro x
    rw [toric4Vertex_eq_vec x]
    unfold toric4Diff
    rw [toric4Shift_vec3, hconst (x 0) (x 1) (x 2) (x 3), hconst (x 0) (x 1) (x 2) (x 3 - 1),
      sub_self]
  have hz1_4_c3 : ∀ x : Toric4Vertex L, toric4Diff L 3 (z1 4) x = 0 := by
    have hconst : ∀ a b c t : ZMod L, z1 4 ![a, b, c, t] = z1 4 ![a, b, c, 0] := fun a b c t =>
      zmod_const_of_diff_eq_zero_ne_zero (fun s => z1 4 ![a, b, c, s]) (fun s hs => by
        have h0 := congrFun (congrFun hz1_ker 1) ![a, b, c, s]
        change toric4Diff L 0 (z1 0) ![a, b, c, s] - toric4Diff L 2 (z1 3) ![a, b, c, s] -
          toric4Diff L 3 (z1 4) ![a, b, c, s] = 0 at h0
        have ha : toric4Diff L 0 (z1 0) ![a, b, c, s] = 0 := by
          unfold toric4Diff; rw [toric4Shift_vec0, hz1_0_supp _ (by simpa using hs),
            hz1_0_supp _ (by simpa using hs), sub_self]
        have hb : toric4Diff L 2 (z1 3) ![a, b, c, s] = 0 := by
          unfold toric4Diff; rw [toric4Shift_vec2, hz1_3_supp _ (by simpa using hs),
            hz1_3_supp _ (by simpa using hs), sub_self]
        rw [ha, hb] at h0
        have h3 : toric4Diff L 3 (z1 4) ![a, b, c, s] = 0 := by
          simpa using neg_eq_zero.mp (by simpa using h0)
        simpa [toric4Diff, toric4Shift_vec3] using h3) t
    intro x
    rw [toric4Vertex_eq_vec x]
    unfold toric4Diff
    rw [toric4Shift_vec3, hconst (x 0) (x 1) (x 2) (x 3), hconst (x 0) (x 1) (x 2) (x 3 - 1),
      sub_self]
  have hz1_5_c3 : ∀ x : Toric4Vertex L, toric4Diff L 3 (z1 5) x = 0 := by
    have hconst : ∀ a b c t : ZMod L, z1 5 ![a, b, c, t] = z1 5 ![a, b, c, 0] := fun a b c t =>
      zmod_const_of_diff_eq_zero_ne_zero (fun s => z1 5 ![a, b, c, s]) (fun s hs => by
        have h0 := congrFun (congrFun hz1_ker 2) ![a, b, c, s]
        change toric4Diff L 0 (z1 1) ![a, b, c, s] + toric4Diff L 1 (z1 3) ![a, b, c, s] -
          toric4Diff L 3 (z1 5) ![a, b, c, s] = 0 at h0
        have ha : toric4Diff L 0 (z1 1) ![a, b, c, s] = 0 := by
          unfold toric4Diff; rw [toric4Shift_vec0, hz1_1_supp _ (by simpa using hs),
            hz1_1_supp _ (by simpa using hs), sub_self]
        have hb : toric4Diff L 1 (z1 3) ![a, b, c, s] = 0 := by
          unfold toric4Diff; rw [toric4Shift_vec1, hz1_3_supp _ (by simpa using hs),
            hz1_3_supp _ (by simpa using hs), sub_self]
        rw [ha, hb] at h0
        have h3 : toric4Diff L 3 (z1 5) ![a, b, c, s] = 0 := by
          simpa using neg_eq_zero.mp (by simpa using h0)
        simpa [toric4Diff, toric4Shift_vec3] using h3) t
    intro x
    rw [toric4Vertex_eq_vec x]
    unfold toric4Diff
    rw [toric4Shift_vec3, hconst (x 0) (x 1) (x 2) (x 3), hconst (x 0) (x 1) (x 2) (x 3 - 1),
      sub_self]
  -- Step 2: Kill `z1 0`, then `z1 1`, then `z1 3` using only `b 0` (leaves `z1 2, 4, 5` untouched!).
  let bStep2a : Fin 4 → Toric4Vertex L → ZMod 3 :=
    fun c => match c with | ⟨0, _⟩ => toric4H L 2 (z1 0) | _ => 0
  let z2 := z1 - toric4D_d3 L bStep2a
  have hz2_rel : z2 - z ∈ LinearMap.range (toric4D_d3 L) := by
    obtain ⟨b, hb⟩ := hz1_rel
    refine ⟨b - bStep2a, ?_⟩
    rw [map_sub, hb]; dsimp only [z2]; abel
  have hz2_ker : toric4D_d2 L z2 = 0 := hker_of_diff z2 hz2_rel
  have hz2_0 : ∀ x : Toric4Vertex L, z2 0 x = 0 := by
    intro x
    change z1 0 x - (toric4Diff L 2 (toric4H L 2 (z1 0)) x + toric4Diff L 3 0 x) = 0
    rw [toric4Diff_toric4H]
    simp only [toric4Diff, Pi.zero_apply, sub_zero, add_zero]
    split_ifs with hx2
    · by_cases hx3 : x 3 = 0
      · have hsum : (∑ s : ZMod L, z1 0 (Function.update x 2 s)) = 0 := by
          have hsl := hslice_all z1 hz1_rel 0 (x 0) (x 1)
          simp only [toric4D_slice] at hsl
          rw [← hsl]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single (0 : ZMod L)]
          · congr 1; ext i; fin_cases i <;> simp [hx3]
          · intro t _ ht; exact hz1_0_supp _ (by simpa using ht)
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]; ring
      · have hsum : (∑ s : ZMod L, z1 0 (Function.update x 2 s)) = 0 :=
          Finset.sum_eq_zero fun s _ => hz1_0_supp _ (by simp [hx3])
        rw [hsum]; ring
    · ring
  have hz2_1_supp : ∀ x : Toric4Vertex L, x 3 ≠ 0 → z2 1 x = 0 := by
    intro x hx
    change z1 1 x - (-toric4Diff L 1 (toric4H L 2 (z1 0)) x + toric4Diff L 3 0 x) = 0
    have h0 : toric4Diff L 1 (toric4H L 2 (z1 0)) x = 0 := by
      unfold toric4Diff
      rw [toric4H_zero_of_ne_zero (by decide) hz1_0_supp x hx,
        toric4H_zero_of_ne_zero (by decide) hz1_0_supp _ (by simpa [toric4Shift] using hx),
        sub_self]
    rw [hz1_1_supp x hx, h0]; simp [toric4Diff]
  have hz2_3_supp : ∀ x : Toric4Vertex L, x 3 ≠ 0 → z2 3 x = 0 := by
    intro x hx
    change z1 3 x - (toric4Diff L 0 (toric4H L 2 (z1 0)) x + toric4Diff L 3 0 x) = 0
    have h0 : toric4Diff L 0 (toric4H L 2 (z1 0)) x = 0 := by
      unfold toric4Diff
      rw [toric4H_zero_of_ne_zero (by decide) hz1_0_supp x hx,
        toric4H_zero_of_ne_zero (by decide) hz1_0_supp _ (by simpa [toric4Shift] using hx),
        sub_self]
    rw [hz1_3_supp x hx, h0]; simp [toric4Diff]
  have hz2_2_eq : z2 2 = z1 2 := by ext x; change z1 2 x - (-toric4Diff L 1 0 x - toric4Diff L 2 0 x) = _; simp [toric4Diff]
  have hz2_4_eq : z2 4 = z1 4 := by ext x; change z1 4 x - (toric4Diff L 0 0 x - toric4Diff L 2 0 x) = _; simp [toric4Diff]
  have hz2_5_eq : z2 5 = z1 5 := by ext x; change z1 5 x - (toric4Diff L 0 0 x + toric4Diff L 1 0 x) = _; simp [toric4Diff]
  have hz2_1_c2 : ∀ x : Toric4Vertex L, toric4Diff L 2 (z2 1) x = 0 := by
    intro x
    have h0 := congrFun (congrFun hz2_ker 0) x
    change -toric4Diff L 1 (z2 0) x - toric4Diff L 2 (z2 1) x - toric4Diff L 3 (z2 2) x = 0 at h0
    have h00 : toric4Diff L 1 (z2 0) x = 0 := by unfold toric4Diff; rw [hz2_0, hz2_0, sub_self]
    have h02 : toric4Diff L 3 (z2 2) x = 0 := by rw [hz2_2_eq]; exact hz1_2_c3 x
    rw [h00, h02] at h0
    exact neg_eq_zero.mp (by simpa using h0)
  -- Step 2b: Kill `z2 1` via `b 0 = -toric4H L 1 (z2 1)` (constant in axis 2, so `z2 0` stays `0`!).
  let bStep2b : Fin 4 → Toric4Vertex L → ZMod 3 :=
    fun c => match c with | ⟨0, _⟩ => fun y => -toric4H L 1 (z2 1) y | _ => 0
  let z3 := z2 - toric4D_d3 L bStep2b
  have hz3_rel : z3 - z ∈ LinearMap.range (toric4D_d3 L) := by
    obtain ⟨b, hb⟩ := hz2_rel
    refine ⟨b - bStep2b, ?_⟩
    rw [map_sub, hb]; dsimp only [z3]; abel
  have hz3_ker : toric4D_d2 L z3 = 0 := hker_of_diff z3 hz3_rel
  have hz3_0 : ∀ x : Toric4Vertex L, z3 0 x = 0 := by
    intro x
    change z2 0 x - (toric4Diff L 2 (fun y => -toric4H L 1 (z2 1) y) x + toric4Diff L 3 0 x) = 0
    rw [hz2_0 x, toric4Diff_neg, toric4Diff_toric4H_other (by decide) hz2_1_c2 x]
    simp [toric4Diff]
  have hz3_1 : ∀ x : Toric4Vertex L, z3 1 x = 0 := by
    intro x
    change z2 1 x - (-toric4Diff L 1 (fun y => -toric4H L 1 (z2 1) y) x + toric4Diff L 3 0 x) = 0
    rw [toric4Diff_neg, neg_neg, toric4Diff_toric4H]
    simp only [toric4Diff, Pi.zero_apply, sub_zero, add_zero]
    split_ifs with hx1
    · by_cases hx3 : x 3 = 0
      · have hsum : (∑ s : ZMod L, z2 1 (Function.update x 1 s)) = 0 := by
          have hsl := hslice_all z2 hz2_rel 1 (x 0) (x 2)
          simp only [toric4D_slice] at hsl
          rw [← hsl]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single (0 : ZMod L)]
          · congr 1; ext i; fin_cases i <;> simp [hx3]
          · intro t _ ht; exact hz2_1_supp _ (by simpa using ht)
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]; ring
      · have hsum : (∑ s : ZMod L, z2 1 (Function.update x 1 s)) = 0 :=
          Finset.sum_eq_zero fun s _ => hz2_1_supp _ (by simp [hx3])
        rw [hsum]; ring
    · ring
  have hz3_3_supp : ∀ x : Toric4Vertex L, x 3 ≠ 0 → z3 3 x = 0 := by
    intro x hx
    change z2 3 x - (toric4Diff L 0 (fun y => -toric4H L 1 (z2 1) y) x + toric4Diff L 3 0 x) = 0
    have h0 : toric4Diff L 0 (fun y => -toric4H L 1 (z2 1) y) x = 0 := by
      rw [toric4Diff_neg, neg_eq_zero]
      unfold toric4Diff
      rw [toric4H_zero_of_ne_zero (by decide) hz2_1_supp x hx,
        toric4H_zero_of_ne_zero (by decide) hz2_1_supp _ (by simpa [toric4Shift] using hx),
        sub_self]
    rw [hz2_3_supp x hx, h0]; simp [toric4Diff]
  have hz3_2_eq : z3 2 = z1 2 := by rw [← hz2_2_eq]; ext x; change z2 2 x - (-toric4Diff L 1 0 x - toric4Diff L 2 0 x) = _; simp [toric4Diff]
  have hz3_4_eq : z3 4 = z1 4 := by rw [← hz2_4_eq]; ext x; change z2 4 x - (toric4Diff L 0 0 x - toric4Diff L 2 0 x) = _; simp [toric4Diff]
  have hz3_5_eq : z3 5 = z1 5 := by rw [← hz2_5_eq]; ext x; change z2 5 x - (toric4Diff L 0 0 x + toric4Diff L 1 0 x) = _; simp [toric4Diff]
  have hz3_3_c2 : ∀ x : Toric4Vertex L, toric4Diff L 2 (z3 3) x = 0 := by
    intro x
    have h0 := congrFun (congrFun hz3_ker 1) x
    change toric4Diff L 0 (z3 0) x - toric4Diff L 2 (z3 3) x - toric4Diff L 3 (z3 4) x = 0 at h0
    have h00 : toric4Diff L 0 (z3 0) x = 0 := by unfold toric4Diff; rw [hz3_0, hz3_0, sub_self]
    have h04 : toric4Diff L 3 (z3 4) x = 0 := by rw [hz3_4_eq]; exact hz1_4_c3 x
    rw [h00, h04] at h0
    exact neg_eq_zero.mp (by simpa using h0)
  have hz3_3_c1 : ∀ x : Toric4Vertex L, toric4Diff L 1 (z3 3) x = 0 := by
    intro x
    have h0 := congrFun (congrFun hz3_ker 2) x
    change toric4Diff L 0 (z3 1) x + toric4Diff L 1 (z3 3) x - toric4Diff L 3 (z3 5) x = 0 at h0
    have h01 : toric4Diff L 0 (z3 1) x = 0 := by unfold toric4Diff; rw [hz3_1, hz3_1, sub_self]
    have h05 : toric4Diff L 3 (z3 5) x = 0 := by rw [hz3_5_eq]; exact hz1_5_c3 x
    rw [h01, h05] at h0
    simpa using h0
  -- Step 2c: Kill `z3 3` via `b 0 = toric4H L 0 (z3 3)` (constant in axes 1 and 2, so `z3 0, z3 1` stay `0`!).
  let bStep2c : Fin 4 → Toric4Vertex L → ZMod 3 :=
    fun c => match c with | ⟨0, _⟩ => toric4H L 0 (z3 3) | _ => 0
  let z4 := z3 - toric4D_d3 L bStep2c
  have hz4_rel : z4 - z ∈ LinearMap.range (toric4D_d3 L) := by
    obtain ⟨b, hb⟩ := hz3_rel
    refine ⟨b - bStep2c, ?_⟩
    rw [map_sub, hb]; dsimp only [z4]; abel
  have hz4_ker : toric4D_d2 L z4 = 0 := hker_of_diff z4 hz4_rel
  have hz4_0 : ∀ x : Toric4Vertex L, z4 0 x = 0 := by
    intro x
    change z3 0 x - (toric4Diff L 2 (toric4H L 0 (z3 3)) x + toric4Diff L 3 0 x) = 0
    rw [hz3_0 x, toric4Diff_toric4H_other (by decide) hz3_3_c2 x]
    simp [toric4Diff]
  have hz4_1 : ∀ x : Toric4Vertex L, z4 1 x = 0 := by
    intro x
    change z3 1 x - (-toric4Diff L 1 (toric4H L 0 (z3 3)) x + toric4Diff L 3 0 x) = 0
    rw [hz3_1 x, toric4Diff_toric4H_other (by decide) hz3_3_c1 x]
    simp [toric4Diff]
  have hz4_3 : ∀ x : Toric4Vertex L, z4 3 x = 0 := by
    intro x
    change z3 3 x - (toric4Diff L 0 (toric4H L 0 (z3 3)) x + toric4Diff L 3 0 x) = 0
    rw [toric4Diff_toric4H]
    simp only [toric4Diff, Pi.zero_apply, sub_zero, add_zero]
    split_ifs with hx0
    · by_cases hx3 : x 3 = 0
      · have hsum : (∑ s : ZMod L, z3 3 (Function.update x 0 s)) = 0 := by
          have hsl := hslice_all z3 hz3_rel 3 (x 1) (x 2)
          simp only [toric4D_slice] at hsl
          rw [← hsl]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single (0 : ZMod L)]
          · congr 1; ext i; fin_cases i <;> simp [hx3]
          · intro t _ ht; exact hz3_3_supp _ (by simpa using ht)
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]; ring
      · have hsum : (∑ s : ZMod L, z3 3 (Function.update x 0 s)) = 0 :=
          Finset.sum_eq_zero fun s _ => hz3_3_supp _ (by simp [hx3])
        rw [hsum]; ring
    · ring
  have hz4_2_c3 : ∀ x : Toric4Vertex L, toric4Diff L 3 (z4 2) x = 0 := by
    have hEq : z4 2 = z1 2 := by rw [← hz3_2_eq]; ext x; change z3 2 x - (-toric4Diff L 1 0 x - toric4Diff L 2 0 x) = _; simp [toric4Diff]
    rw [hEq]; exact hz1_2_c3
  have hz4_4_c3 : ∀ x : Toric4Vertex L, toric4Diff L 3 (z4 4) x = 0 := by
    have hEq : z4 4 = z1 4 := by rw [← hz3_4_eq]; ext x; change z3 4 x - (toric4Diff L 0 0 x - toric4Diff L 2 0 x) = _; simp [toric4Diff]
    rw [hEq]; exact hz1_4_c3
  have hz4_5_c3 : ∀ x : Toric4Vertex L, toric4Diff L 3 (z4 5) x = 0 := by
    have hEq : z4 5 = z1 5 := by rw [← hz3_5_eq]; ext x; change z3 5 x - (toric4Diff L 0 0 x + toric4Diff L 1 0 x) = _; simp [toric4Diff]
    rw [hEq]; exact hz1_5_c3
  -- Step 3a: Compress `z4 2, z4 4` to the `x 2 = 0` hyperplane via `b 2, b 3` (constant in axis 3, so `z 0, 1, 3` stay `0`!).
  let bStep3a : Fin 4 → Toric4Vertex L → ZMod 3 :=
    fun c => match c with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => fun y => -toric4H L 2 (z4 2) y
      | ⟨3, _⟩ => fun y => -toric4H L 2 (z4 4) y
  let z5 := z4 - toric4D_d3 L bStep3a
  have hz5_rel : z5 - z ∈ LinearMap.range (toric4D_d3 L) := by
    obtain ⟨b, hb⟩ := hz4_rel
    refine ⟨b - bStep3a, ?_⟩
    rw [map_sub, hb]; dsimp only [z5]; abel
  have hz5_ker : toric4D_d2 L z5 = 0 := hker_of_diff z5 hz5_rel
  have hz5_0 : ∀ x, z5 0 x = 0 := by
    intro x; change z4 0 x - (toric4Diff L 2 0 x + toric4Diff L 3 0 x) = 0; rw [hz4_0]; simp [toric4Diff]
  have hz5_1 : ∀ x, z5 1 x = 0 := by
    intro x
    change z4 1 x - (-toric4Diff L 1 0 x + toric4Diff L 3 (fun y => -toric4H L 2 (z4 2) y) x) = 0
    rw [hz4_1, toric4Diff_neg, toric4Diff_toric4H_other (by decide) hz4_2_c3 x]; simp [toric4Diff]
  have hz5_3 : ∀ x, z5 3 x = 0 := by
    intro x
    change z4 3 x - (toric4Diff L 0 0 x + toric4Diff L 3 (fun y => -toric4H L 2 (z4 4) y) x) = 0
    rw [hz4_3, toric4Diff_neg, toric4Diff_toric4H_other (by decide) hz4_4_c3 x]; simp [toric4Diff]
  have hz5_2_supp : ∀ x : Toric4Vertex L, x 2 ≠ 0 → z5 2 x = 0 := by
    intro x hx
    change z4 2 x - (-toric4Diff L 1 0 x - toric4Diff L 2 (fun y => -toric4H L 2 (z4 2) y) x) = 0
    rw [toric4Diff_neg, toric4Diff_toric4H]; simp [toric4Diff, hx]
  have hz5_4_supp : ∀ x : Toric4Vertex L, x 2 ≠ 0 → z5 4 x = 0 := by
    intro x hx
    change z4 4 x - (toric4Diff L 0 0 x - toric4Diff L 2 (fun y => -toric4H L 2 (z4 4) y) x) = 0
    rw [toric4Diff_neg, toric4Diff_toric4H]; simp [toric4Diff, hx]
  have hz5_2_c3 : ∀ x, toric4Diff L 3 (z5 2) x = 0 := by
    intro x
    have h0 := congrFun (congrFun hz5_ker 0) x
    change -toric4Diff L 1 (z5 0) x - toric4Diff L 2 (z5 1) x - toric4Diff L 3 (z5 2) x = 0 at h0
    have h00 : toric4Diff L 1 (z5 0) x = 0 := by unfold toric4Diff; rw [hz5_0, hz5_0, sub_self]
    have h01 : toric4Diff L 2 (z5 1) x = 0 := by unfold toric4Diff; rw [hz5_1, hz5_1, sub_self]
    rw [h00, h01] at h0; exact neg_eq_zero.mp (by simpa using h0)
  have hz5_4_c3 : ∀ x, toric4Diff L 3 (z5 4) x = 0 := by
    intro x
    have h0 := congrFun (congrFun hz5_ker 1) x
    change toric4Diff L 0 (z5 0) x - toric4Diff L 2 (z5 3) x - toric4Diff L 3 (z5 4) x = 0 at h0
    have h00 : toric4Diff L 0 (z5 0) x = 0 := by unfold toric4Diff; rw [hz5_0, hz5_0, sub_self]
    have h03 : toric4Diff L 2 (z5 3) x = 0 := by unfold toric4Diff; rw [hz5_3, hz5_3, sub_self]
    rw [h00, h03] at h0; exact neg_eq_zero.mp (by simpa using h0)
  have hz5_5_c3 : ∀ x, toric4Diff L 3 (z5 5) x = 0 := by
    intro x
    have h0 := congrFun (congrFun hz5_ker 2) x
    change toric4Diff L 0 (z5 1) x + toric4Diff L 1 (z5 3) x - toric4Diff L 3 (z5 5) x = 0 at h0
    have h01 : toric4Diff L 0 (z5 1) x = 0 := by unfold toric4Diff; rw [hz5_1, hz5_1, sub_self]
    have h03 : toric4Diff L 1 (z5 3) x = 0 := by unfold toric4Diff; rw [hz5_3, hz5_3, sub_self]
    rw [h01, h03] at h0; exact neg_eq_zero.mp (by simpa using h0)
  have hz5_5_c2 : ∀ x, toric4Diff L 2 (z5 5) x = 0 := by
    have hconst : ∀ a b t d : ZMod L, z5 5 ![a, b, t, d] = z5 5 ![a, b, 0, d] := fun a b t d =>
      zmod_const_of_diff_eq_zero_ne_zero (fun s => z5 5 ![a, b, s, d]) (fun s hs => by
        have h0 := congrFun (congrFun hz5_ker 3) ![a, b, s, d]
        change toric4Diff L 0 (z5 2) ![a, b, s, d] + toric4Diff L 1 (z5 4) ![a, b, s, d] +
          toric4Diff L 2 (z5 5) ![a, b, s, d] = 0 at h0
        have ha : toric4Diff L 0 (z5 2) ![a, b, s, d] = 0 := by
          unfold toric4Diff; rw [toric4Shift_vec0, hz5_2_supp _ (by simpa using hs),
            hz5_2_supp _ (by simpa using hs), sub_self]
        have hb : toric4Diff L 1 (z5 4) ![a, b, s, d] = 0 := by
          unfold toric4Diff; rw [toric4Shift_vec1, hz5_4_supp _ (by simpa using hs),
            hz5_4_supp _ (by simpa using hs), sub_self]
        rw [ha, hb] at h0
        simpa [toric4Diff, toric4Shift_vec2] using h0) t
    intro x
    rw [toric4Vertex_eq_vec x]
    unfold toric4Diff
    rw [toric4Shift_vec2, hconst (x 0) (x 1) (x 2) (x 3), hconst (x 0) (x 1) (x 2 - 1) (x 3),
      sub_self]
  -- Step 3b: Kill `z5 5` (constant in axes 2 & 3) in two substeps (`b 3 = h_1(z5 5)`, then `b 2 = h_0(z6 5)`).
  let bStep3b : Fin 4 → Toric4Vertex L → ZMod 3 :=
    fun c => match c with | ⟨3, _⟩ => toric4H L 1 (z5 5) | _ => 0
  let z6 := z5 - toric4D_d3 L bStep3b
  have hz6_rel : z6 - z ∈ LinearMap.range (toric4D_d3 L) := by
    obtain ⟨b, hb⟩ := hz5_rel
    refine ⟨b - bStep3b, ?_⟩
    rw [map_sub, hb]; dsimp only [z6]; abel
  have hz6_0 : ∀ x, z6 0 x = 0 := by intro x; change z5 0 x - (toric4Diff L 2 0 x + toric4Diff L 3 0 x) = 0; rw [hz5_0]; simp [toric4Diff]
  have hz6_1 : ∀ x, z6 1 x = 0 := by intro x; change z5 1 x - (-toric4Diff L 1 0 x + toric4Diff L 3 0 x) = 0; rw [hz5_1]; simp [toric4Diff]
  have hz6_2_eq : z6 2 = z5 2 := by ext x; change z5 2 x - (-toric4Diff L 1 0 x - toric4Diff L 2 0 x) = _; simp [toric4Diff]
  have hz6_3 : ∀ x, z6 3 x = 0 := by
    intro x
    change z5 3 x - (toric4Diff L 0 0 x + toric4Diff L 3 (toric4H L 1 (z5 5)) x) = 0
    rw [hz5_3, toric4Diff_toric4H_other (by decide) hz5_5_c3 x]; simp [toric4Diff]
  have hz6_4_eq : z6 4 = z5 4 := by
    ext x
    change z5 4 x - (toric4Diff L 0 0 x - toric4Diff L 2 (toric4H L 1 (z5 5)) x) = z5 4 x
    rw [toric4Diff_toric4H_other (by decide) hz5_5_c2 x]; simp [toric4Diff]
  have hz6_5_supp : ∀ x : Toric4Vertex L, x 1 ≠ 0 → z6 5 x = 0 := by
    intro x hx
    change z5 5 x - (toric4Diff L 0 0 x + toric4Diff L 1 (toric4H L 1 (z5 5)) x) = 0
    rw [toric4Diff_toric4H]; simp [toric4Diff, hx]
  have hz6_5_c2 : ∀ x, toric4Diff L 2 (z6 5) x = 0 := by
    intro x
    have hEq : z6 5 = fun y => z5 5 y - toric4Diff L 1 (toric4H L 1 (z5 5)) y := by
      ext y; change z5 5 y - (toric4Diff L 0 0 y + toric4Diff L 1 (toric4H L 1 (z5 5)) y) = _
      simp [toric4Diff]
    rw [hEq, toric4Diff_sub, hz5_5_c2 x, toric4Diff_comm L 2 1]
    have h0 : toric4Diff L 1 (toric4Diff L 2 (toric4H L 1 (z5 5))) x = 0 := by
      change toric4Diff L 2 (toric4H L 1 (z5 5)) x -
        toric4Diff L 2 (toric4H L 1 (z5 5)) (toric4Shift L 1 x) = 0
      rw [toric4Diff_toric4H_other (by decide) hz5_5_c2,
        toric4Diff_toric4H_other (by decide) hz5_5_c2, sub_self]
    rw [h0, sub_zero]
  have hz6_5_c3 : ∀ x, toric4Diff L 3 (z6 5) x = 0 := by
    intro x
    have hEq : z6 5 = fun y => z5 5 y - toric4Diff L 1 (toric4H L 1 (z5 5)) y := by
      ext y; change z5 5 y - (toric4Diff L 0 0 y + toric4Diff L 1 (toric4H L 1 (z5 5)) y) = _
      simp [toric4Diff]
    rw [hEq, toric4Diff_sub, hz5_5_c3 x, toric4Diff_comm L 3 1]
    have h0 : toric4Diff L 1 (toric4Diff L 3 (toric4H L 1 (z5 5))) x = 0 := by
      change toric4Diff L 3 (toric4H L 1 (z5 5)) x -
        toric4Diff L 3 (toric4H L 1 (z5 5)) (toric4Shift L 1 x) = 0
      rw [toric4Diff_toric4H_other (by decide) hz5_5_c3,
        toric4Diff_toric4H_other (by decide) hz5_5_c3, sub_self]
    rw [h0, sub_zero]
  let bStep3c : Fin 4 → Toric4Vertex L → ZMod 3 :=
    fun c => match c with | ⟨2, _⟩ => toric4H L 0 (z6 5) | _ => 0
  let z7 := z6 - toric4D_d3 L bStep3c
  have hz7_rel : z7 - z ∈ LinearMap.range (toric4D_d3 L) := by
    obtain ⟨b, hb⟩ := hz6_rel
    refine ⟨b - bStep3c, ?_⟩
    rw [map_sub, hb]; dsimp only [z7]; abel
  have hz7_0 : ∀ x, z7 0 x = 0 := by intro x; change z6 0 x - (toric4Diff L 2 0 x + toric4Diff L 3 0 x) = 0; rw [hz6_0]; simp [toric4Diff]
  have hz7_1 : ∀ x, z7 1 x = 0 := by
    intro x
    change z6 1 x - (-toric4Diff L 1 0 x + toric4Diff L 3 (toric4H L 0 (z6 5)) x) = 0
    rw [hz6_1, toric4Diff_toric4H_other (by decide) hz6_5_c3 x]; simp [toric4Diff]
  have hz7_2_eq : z7 2 = z5 2 := by
    rw [← hz6_2_eq]; ext x
    change z6 2 x - (-toric4Diff L 1 0 x - toric4Diff L 2 (toric4H L 0 (z6 5)) x) = z6 2 x
    rw [toric4Diff_toric4H_other (by decide) hz6_5_c2 x]; simp [toric4Diff]
  have hz7_3 : ∀ x, z7 3 x = 0 := by intro x; change z6 3 x - (toric4Diff L 0 0 x + toric4Diff L 3 0 x) = 0; rw [hz6_3]; simp [toric4Diff]
  have hz7_4_eq : z7 4 = z5 4 := by rw [← hz6_4_eq]; ext x; change z6 4 x - (toric4Diff L 0 0 x - toric4Diff L 2 0 x) = _; simp [toric4Diff]
  have hz7_5 : ∀ x : Toric4Vertex L, z7 5 x = 0 := by
    intro x
    change z6 5 x - (toric4Diff L 0 (toric4H L 0 (z6 5)) x + toric4Diff L 1 0 x) = 0
    rw [toric4Diff_toric4H]
    simp only [toric4Diff, Pi.zero_apply, sub_zero, add_zero]
    split_ifs with hx0
    · by_cases hx1 : x 1 = 0
      · have hsum : (∑ s : ZMod L, z6 5 (Function.update x 0 s)) = 0 := by
          have hsl := hslice_all z6 hz6_rel 5 (x 2) (x 3)
          simp only [toric4D_slice] at hsl
          rw [← hsl]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single (0 : ZMod L)]
          · congr 1; ext i; fin_cases i <;> simp [hx1]
          · intro t _ ht; exact hz6_5_supp _ (by simpa using ht)
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]; ring
      · have hsum : (∑ s : ZMod L, z6 5 (Function.update x 0 s)) = 0 :=
          Finset.sum_eq_zero fun s _ => hz6_5_supp _ (by simp [hx1])
        rw [hsum]; ring
    · ring
  -- Step 4: Kill `z7 2` and `z7 4` using `b 1` (constant in axis 3, so `z 0, 1, 3, 5` stay `0`!).
  let bStep4a : Fin 4 → Toric4Vertex L → ZMod 3 :=
    fun c => match c with | ⟨1, _⟩ => fun y => -toric4H L 1 (z7 2) y | _ => 0
  let z8 := z7 - toric4D_d3 L bStep4a
  have hz8_rel : z8 - z ∈ LinearMap.range (toric4D_d3 L) := by
    obtain ⟨b, hb⟩ := hz7_rel
    refine ⟨b - bStep4a, ?_⟩
    rw [map_sub, hb]; dsimp only [z8]; abel
  have hz8_ker : toric4D_d2 L z8 = 0 := hker_of_diff z8 hz8_rel
  have hz7_2_c3 : ∀ x, toric4Diff L 3 (z7 2) x = 0 := by rw [hz7_2_eq]; exact hz5_2_c3
  have hz7_2_supp : ∀ x : Toric4Vertex L, x 2 ≠ 0 → z7 2 x = 0 := by rw [hz7_2_eq]; exact hz5_2_supp
  have hz7_4_supp : ∀ x : Toric4Vertex L, x 2 ≠ 0 → z7 4 x = 0 := by rw [hz7_4_eq]; exact hz5_4_supp
  have hz8_0 : ∀ x, z8 0 x = 0 := by
    intro x
    change z7 0 x - (toric4Diff L 2 0 x + toric4Diff L 3 (fun y => -toric4H L 1 (z7 2) y) x) = 0
    rw [hz7_0, toric4Diff_neg, toric4Diff_toric4H_other (by decide) hz7_2_c3 x]; simp [toric4Diff]
  have hz8_1 : ∀ x, z8 1 x = 0 := by intro x; change z7 1 x - (-toric4Diff L 1 0 x + toric4Diff L 3 0 x) = 0; rw [hz7_1]; simp [toric4Diff]
  have hz8_2 : ∀ x : Toric4Vertex L, z8 2 x = 0 := by
    intro x
    change z7 2 x - (-toric4Diff L 1 (fun y => -toric4H L 1 (z7 2) y) x - toric4Diff L 2 0 x) = 0
    rw [toric4Diff_neg, neg_neg, toric4Diff_toric4H]
    simp only [toric4Diff, Pi.zero_apply, sub_zero]
    split_ifs with hx1
    · by_cases hx2 : x 2 = 0
      · have hsum : (∑ s : ZMod L, z7 2 (Function.update x 1 s)) = 0 := by
          have hsl := hslice_all z7 hz7_rel 2 (x 0) (x 3)
          simp only [toric4D_slice] at hsl
          rw [← hsl]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single (0 : ZMod L)]
          · congr 1; ext i; fin_cases i <;> simp [hx2]
          · intro t _ ht; exact hz7_2_supp _ (by simpa using ht)
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]; ring
      · have hsum : (∑ s : ZMod L, z7 2 (Function.update x 1 s)) = 0 :=
          Finset.sum_eq_zero fun s _ => hz7_2_supp _ (by simp [hx2])
        rw [hsum]; ring
    · ring
  have hz8_3 : ∀ x, z8 3 x = 0 := by intro x; change z7 3 x - (toric4Diff L 0 0 x + toric4Diff L 3 0 x) = 0; rw [hz7_3]; simp [toric4Diff]
  have hz8_5 : ∀ x, z8 5 x = 0 := by intro x; change z7 5 x - (toric4Diff L 0 0 x + toric4Diff L 1 0 x) = 0; rw [hz7_5]; simp [toric4Diff]
  have hz8_4_supp : ∀ x : Toric4Vertex L, x 2 ≠ 0 → z8 4 x = 0 := by
    intro x hx
    change z7 4 x - (toric4Diff L 0 (fun y => -toric4H L 1 (z7 2) y) x - toric4Diff L 2 0 x) = 0
    have h0 : toric4Diff L 0 (fun y => -toric4H L 1 (z7 2) y) x = 0 := by
      rw [toric4Diff_neg, neg_eq_zero]
      unfold toric4Diff
      rw [toric4H_zero_of_ne_zero (by decide) hz7_2_supp x hx,
        toric4H_zero_of_ne_zero (by decide) hz7_2_supp _ (by simpa [toric4Shift] using hx),
        sub_self]
    rw [hz7_4_supp x hx, h0]; simp [toric4Diff]
  have hz8_4_c3 : ∀ x, toric4Diff L 3 (z8 4) x = 0 := by
    intro x
    have h0 := congrFun (congrFun hz8_ker 1) x
    change toric4Diff L 0 (z8 0) x - toric4Diff L 2 (z8 3) x - toric4Diff L 3 (z8 4) x = 0 at h0
    have h00 : toric4Diff L 0 (z8 0) x = 0 := by unfold toric4Diff; rw [hz8_0, hz8_0, sub_self]
    have h03 : toric4Diff L 2 (z8 3) x = 0 := by unfold toric4Diff; rw [hz8_3, hz8_3, sub_self]
    rw [h00, h03] at h0; exact neg_eq_zero.mp (by simpa using h0)
  have hz8_4_c1 : ∀ x, toric4Diff L 1 (z8 4) x = 0 := by
    intro x
    have h0 := congrFun (congrFun hz8_ker 3) x
    change toric4Diff L 0 (z8 2) x + toric4Diff L 1 (z8 4) x + toric4Diff L 2 (z8 5) x = 0 at h0
    have h02 : toric4Diff L 0 (z8 2) x = 0 := by unfold toric4Diff; rw [hz8_2, hz8_2, sub_self]
    have h05 : toric4Diff L 2 (z8 5) x = 0 := by unfold toric4Diff; rw [hz8_5, hz8_5, sub_self]
    rw [h02, h05] at h0; simpa using h0
  let bStep4b : Fin 4 → Toric4Vertex L → ZMod 3 :=
    fun c => match c with | ⟨1, _⟩ => toric4H L 0 (z8 4) | _ => 0
  let z9 := z8 - toric4D_d3 L bStep4b
  have hz9_rel : z9 - z ∈ LinearMap.range (toric4D_d3 L) := by
    obtain ⟨b, hb⟩ := hz8_rel
    refine ⟨b - bStep4b, ?_⟩
    rw [map_sub, hb]; dsimp only [z9]; abel
  have hz9_zero : z9 = 0 := by
    ext p x
    fin_cases p
    · change z8 0 x - (toric4Diff L 2 0 x + toric4Diff L 3 (toric4H L 0 (z8 4)) x) = 0
      rw [hz8_0, toric4Diff_toric4H_other (by decide) hz8_4_c3 x]; simp [toric4Diff]
    · change z8 1 x - (-toric4Diff L 1 0 x + toric4Diff L 3 0 x) = 0; rw [hz8_1]; simp [toric4Diff]
    · change z8 2 x - (-toric4Diff L 1 (toric4H L 0 (z8 4)) x - toric4Diff L 2 0 x) = 0
      rw [hz8_2, toric4Diff_toric4H_other (by decide) hz8_4_c1 x]; simp [toric4Diff]
    · change z8 3 x - (toric4Diff L 0 0 x + toric4Diff L 3 0 x) = 0; rw [hz8_3]; simp [toric4Diff]
    · change z8 4 x - (toric4Diff L 0 (toric4H L 0 (z8 4)) x - toric4Diff L 2 0 x) = 0
      rw [toric4Diff_toric4H]
      simp only [toric4Diff, Pi.zero_apply, sub_zero]
      split_ifs with hx0
      · by_cases hx2 : x 2 = 0
        · have hsum : (∑ s : ZMod L, z8 4 (Function.update x 0 s)) = 0 := by
            have hsl := hslice_all z8 hz8_rel 4 (x 1) (x 3)
            simp only [toric4D_slice] at hsl
            rw [← hsl]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_eq_single (0 : ZMod L)]
            · congr 1; ext i; fin_cases i <;> simp [hx2]
            · intro t _ ht; exact hz8_4_supp _ (by simpa using ht)
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum]; ring
        · have hsum : (∑ s : ZMod L, z8 4 (Function.update x 0 s)) = 0 :=
            Finset.sum_eq_zero fun s _ => hz8_4_supp _ (by simp [hx2])
          rw [hsum]; ring
      · ring
    · change z8 5 x - (toric4Diff L 0 0 x + toric4Diff L 1 0 x) = 0; rw [hz8_5]; simp [toric4Diff]
  obtain ⟨b, hb⟩ := hz9_rel
  rw [hz9_zero, zero_sub] at hb
  refine ⟨-b, ?_⟩
  rw [map_neg, hb, neg_neg]

private theorem toric4D_sheet_in_ker (L : ℕ) (p : Fin 6) :
    toric4D_sheet L p ∈ LinearMap.ker (toric4D_d2 L) := by
  change toric4D_d2 L (toric4D_sheet L p) = 0
  ext μ x
  fin_cases p <;> fin_cases μ <;>
    simp [toric4D_d2, toric4D_sheet, toric4Diff, toric4Shift]

private theorem zmod_sum2_zero_eq_one {L : ℕ} [NeZero L] :
    (∑ s : ZMod L, ∑ t : ZMod L, if s = 0 ∧ t = 0 then (1 : ZMod 3) else 0) = 1 := by
  rw [Finset.sum_eq_single (0 : ZMod L)]
  · rw [Finset.sum_eq_single (0 : ZMod L)]
    · simp
    · intro t _ ht; simp [ht]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro s _ hs
    refine Finset.sum_eq_zero fun t _ => by simp [hs]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem toric4D_slice_sheet {L : ℕ} [NeZero L] (p q : Fin 6) (u v : ZMod L) :
    toric4D_slice p (toric4D_sheet L q) u v = if p = q then 1 else 0 := by
  fin_cases p <;> fin_cases q <;>
    (simp [toric4D_slice, toric4D_sheet]; try exact zmod_sum2_zero_eq_one)

private theorem toric4D_sheet_wt {L : ℕ} [NeZero L] (p : Fin 6) :
    toric4D_wt2 (toric4D_sheet L p) = L ^ 2 := by
  unfold toric4D_wt2
  have hcard :
      (Finset.univ.filter fun qx : Fin 6 × Toric4Vertex L => toric4D_sheet L p qx.1 qx.2 ≠ 0).card =
        (Finset.univ : Finset (ZMod L × ZMod L)).card := by
    refine Finset.card_bij (fun qx _ =>
      match p with
      | ⟨0, _⟩ => (qx.2 0, qx.2 1)
      | ⟨1, _⟩ => (qx.2 0, qx.2 2)
      | ⟨2, _⟩ => (qx.2 0, qx.2 3)
      | ⟨3, _⟩ => (qx.2 1, qx.2 2)
      | ⟨4, _⟩ => (qx.2 1, qx.2 3)
      | ⟨5, _⟩ => (qx.2 2, qx.2 3)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨q₁, x₁⟩ h1 ⟨q₂, x₂⟩ h2 hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hq1 : q₁ = p := by by_contra hne; exact h1 (by simp [toric4D_sheet, hne])
      have hq2 : q₂ = p := by by_contra hne; exact h2 (by simp [toric4D_sheet, hne])
      subst q₁; subst q₂
      fin_cases p <;>
        (simp only [toric4D_sheet, ↓reduceIte, ne_eq, ite_eq_right_iff, one_ne_zero,
            imp_false, not_not] at h1 h2
         dsimp only at hEq
         obtain ⟨hA, hB⟩ := Prod.mk.inj hEq
         refine Prod.ext rfl ?_
         ext i; fin_cases i <;>
           first | exact hA | exact hB | exact h1.1.trans h2.1.symm | exact h1.2.trans h2.2.symm)
    · intro ⟨u, v⟩ _
      refine ⟨(p, toric4PlaneEmbed p u v 0 0), ?_, ?_⟩
      · fin_cases p <;> simp [toric4D_sheet, toric4PlaneEmbed]
      · fin_cases p <;> simp [toric4PlaneEmbed]
  rw [hcard, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]

private theorem toric4D_homology_finrank (L : ℕ) [NeZero L] :
    Module.finrank (ZMod 3)
      (LinearMap.ker (toric4D_d2 L) ⧸
        (LinearMap.range (toric4D_d3 L)).comap (LinearMap.ker (toric4D_d2 L)).subtype) = 6 := by
  let S := (LinearMap.range (toric4D_d3 L)).comap (LinearMap.ker (toric4D_d2 L)).subtype
  let projMap : LinearMap.ker (toric4D_d2 L) →ₗ[ZMod 3] (Fin 6 → ZMod 3) :=
    { toFun := fun z p => toric4D_slice p z.1 0 0
      map_add' := fun z₁ z₂ => by ext p; exact toric4D_slice_add p z₁.1 z₂.1 0 0
      map_smul' := fun c z => by
        ext p; fin_cases p <;>
          simp [toric4D_slice, Finset.mul_sum] }
  have hS_le : S ≤ LinearMap.ker projMap := by
    rintro ⟨z, _⟩ ⟨b, hb⟩
    ext p
    change toric4D_slice p z 0 0 = 0
    change toric4D_d3 L b = z at hb
    rw [← hb]
    exact toric4D_slice_d3 p b 0 0
  let projQ : (LinearMap.ker (toric4D_d2 L) ⧸ S) →ₗ[ZMod 3] (Fin 6 → ZMod 3) :=
    Submodule.liftQ S projMap hS_le
  have hinj : Function.Injective projQ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective S q
    rw [Submodule.Quotient.mk_eq_zero]
    exact toric4D_ker_sub_range_of_slice_zero hz (fun p => congrFun hq p)
  have hsurj : Function.Surjective projQ := by
    intro v
    let z : Fin 6 → Toric4Vertex L → ZMod 3 := ∑ q : Fin 6, v q • toric4D_sheet L q
    have hz : z ∈ LinearMap.ker (toric4D_d2 L) :=
      Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (toric4D_sheet_in_ker L q)
    refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, ?_⟩
    ext p
    change toric4D_slice p z 0 0 = v p
    have hlin : ∀ s : Finset (Fin 6),
        toric4D_slice p (∑ q ∈ s, v q • toric4D_sheet L q) 0 0 =
          ∑ q ∈ s, v q * toric4D_slice p (toric4D_sheet L q) 0 0 := by
      intro s
      induction s using Finset.induction with
      | empty => fin_cases p <;> simp [toric4D_slice]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, toric4D_slice_add, ih]
          congr 1
          fin_cases p <;> simp [toric4D_slice, Finset.mul_sum]
    rw [hlin]
    simp only [toric4D_slice_sheet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hEquiv := LinearEquiv.ofBijective projQ ⟨hinj, hsurj⟩
  rw [hEquiv.finrank_eq, Module.finrank_fin_fun]

private theorem toric4D_sliceWt_le_wt2 {L : ℕ} [NeZero L] (p : Fin 6)
    (z : Fin 6 → Toric4Vertex L → ZMod 3) :
    toric4D_sliceWt p z ≤ toric4D_wt2 z := by
  unfold toric4D_sliceWt toric4D_wt2
  let P_supp := Finset.univ.filter fun uv : ZMod L × ZMod L => toric4D_slice p z uv.1 uv.2 ≠ 0
  have hex : ∀ uv ∈ P_supp, ∃ st : ZMod L × ZMod L,
      z p (toric4PlaneEmbed p uv.1 uv.2 st.1 st.2) ≠ 0 := by
    intro ⟨u, v⟩ huv
    simp only [P_supp, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    by_contra hall
    push Not at hall
    apply huv
    fin_cases p <;>
      (simp only [toric4D_slice]
       exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => hall (s, t))
  refine Finset.card_le_card_of_injOn
    (fun uv => if h : uv ∈ P_supp then
        (p, toric4PlaneEmbed p uv.1 uv.2 (Classical.choose (hex uv h)).1 (Classical.choose (hex uv h)).2)
      else (p, toric4PlaneEmbed p uv.1 uv.2 0 0)) ?_ ?_
  · intro uv huv
    have huv' : uv ∈ P_supp := Finset.mem_coe.mp huv
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    simp only [huv', ↓reduceDIte]
    exact Classical.choose_spec (hex uv huv')
  · intro uv₁ h1 uv₂ h2 hEq
    have h1' : uv₁ ∈ P_supp := Finset.mem_coe.mp h1
    have h2' : uv₂ ∈ P_supp := Finset.mem_coe.mp h2
    dsimp only at hEq
    simp only [h1', h2', ↓reduceDIte] at hEq
    have hV := (Prod.mk.inj hEq).2
    exact (Prod.mk.inj (toric4PlaneEmbed_injective p hV)).1

private theorem toric4D_sliceWt_le_reducedWt {L : ℕ} [NeZero L] (p : Fin 6)
    (z : Fin 6 → Toric4Vertex L → ZMod 3) :
    toric4D_sliceWt p z ≤ toric4D_reducedWt L z := by
  unfold toric4D_reducedWt
  have hmem := Finset.min'_mem
    (Finset.univ.image fun b : Fin 4 → Toric4Vertex L → ZMod 3 => toric4D_wt2 (z + toric4D_d3 L b))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
  rw [← hb]
  have heq : toric4D_sliceWt p z = toric4D_sliceWt p (z + toric4D_d3 L b) := by
    unfold toric4D_sliceWt
    congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [toric4D_slice_add, toric4D_slice_d3, add_zero]
  rw [heq]
  exact toric4D_sliceWt_le_wt2 p (z + toric4D_d3 L b)

private theorem toric4D_reducedWt_le_wt2 (L : ℕ) [NeZero L]
    (z : Fin 6 → Toric4Vertex L → ZMod 3) :
    toric4D_reducedWt L z ≤ toric4D_wt2 z := by
  unfold toric4D_reducedWt
  have h := Finset.min'_le
    (Finset.univ.image fun b : Fin 4 → Toric4Vertex L → ZMod 3 => toric4D_wt2 (z + toric4D_d3 L b))
    (toric4D_wt2 (z + toric4D_d3 L 0))
    (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
  simpa using h

private theorem toric4D_distance_lower_bound {L : ℕ} [NeZero L]
    {z : Fin 6 → Toric4Vertex L → ZMod 3}
    (hz : z ∈ LinearMap.ker (toric4D_d2 L)) (hnr : z ∉ LinearMap.range (toric4D_d3 L)) :
    (∃ p : Fin 6, toric4D_slice p z 0 0 ≠ 0 ∧ toric4D_sliceWt p z = L ^ 2) ∧
    L ^ 2 ≤ toric4D_wt2 z := by
  have hex : ∃ p : Fin 6, toric4D_slice p z 0 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnr (toric4D_ker_sub_range_of_slice_zero hz hall)
  obtain ⟨p, hp⟩ := hex
  have hwt : toric4D_sliceWt p z = L ^ 2 := by
    unfold toric4D_sliceWt
    have hall : (Finset.univ.filter fun uv : ZMod L × ZMod L => toric4D_slice p z uv.1 uv.2 ≠ 0) =
        Finset.univ := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [toric4D_slice_const_of_ker hz p u v]
      exact hp
    rw [hall, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  exact ⟨⟨p, hp, hwt⟩, hwt ▸ toric4D_sliceWt_le_wt2 p z⟩

-- 1D circle jump lower bound: any non-constant function on `ZMod L` has at least 2 boundary edges.
private theorem circle_two_jumps {L : ℕ} [NeZero L]
    (g : ZMod L → ZMod 3) (hpos : ∃ a : ZMod L, g a ≠ 0) (hzero : ∃ b : ZMod L, g b = 0) :
    2 ≤ (Finset.univ.filter fun x : ZMod L => g x ≠ g (x - 1)).card := by
  obtain ⟨a, ha⟩ := hpos
  obtain ⟨b, hb⟩ := hzero
  have hwalk_up : ∀ (n : ℕ) (s : ZMod L), g s = 0 → g (s + (n : ZMod L)) ≠ 0 →
      ∃ x : ZMod L, g x ≠ 0 ∧ g (x - 1) = 0 := by
    intro n
    induction n with
    | zero => intro s h0 h1; simp at h1; exact absurd h0 h1
    | succ k ih =>
        intro s h0 h1
        by_cases hk : g (s + (k : ZMod L)) = 0
        · refine ⟨s + ((k + 1 : ℕ) : ZMod L), h1, ?_⟩
          have hsub : s + ((k + 1 : ℕ) : ZMod L) - 1 = s + (k : ZMod L) := by push_cast; ring
          rwa [hsub]
        · exact ih s h0 hk
  have hwalk_down : ∀ (n : ℕ) (s : ZMod L), g s ≠ 0 → g (s + (n : ZMod L)) = 0 →
      ∃ x : ZMod L, g x = 0 ∧ g (x - 1) ≠ 0 := by
    intro n
    induction n with
    | zero => intro s h0 h1; simp at h1; exact absurd h1 h0
    | succ k ih =>
        intro s h0 h1
        by_cases hk : g (s + (k : ZMod L)) = 0
        · exact ih s h0 hk
        · refine ⟨s + ((k + 1 : ℕ) : ZMod L), h1, ?_⟩
          have hsub : s + ((k + 1 : ℕ) : ZMod L) - 1 = s + (k : ZMod L) := by push_cast; ring
          rwa [hsub]
  have hab : b + (((a - b).val : ℕ) : ZMod L) = a := by
    rw [ZMod.natCast_zmod_val]; ring
  have hba : a + (((b - a).val : ℕ) : ZMod L) = b := by
    rw [ZMod.natCast_zmod_val]; ring
  have ha' : g (b + (((a - b).val : ℕ) : ZMod L)) ≠ 0 := by rwa [hab]
  have hb' : g (a + (((b - a).val : ℕ) : ZMod L)) = 0 := by rwa [hba]
  obtain ⟨x₁, hx1_ne, hx1_prev⟩ := hwalk_up (a - b).val b hb ha'
  obtain ⟨x₂, hx2_eq, hx2_prev⟩ := hwalk_down (b - a).val a ha hb'
  have hne : x₁ ≠ x₂ := fun hEq => hx1_ne (hEq ▸ hx2_eq)
  have hsub : ({x₁, x₂} : Finset (ZMod L)) ⊆
      Finset.univ.filter fun x : ZMod L => g x ≠ g (x - 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl
    · rw [hx1_prev]; exact hx1_ne
    · rw [hx2_eq]; exact Ne.symm hx2_prev
  calc
    2 = ({x₁, x₂} : Finset (ZMod L)).card := (Finset.card_pair hne).symm
    _ ≤ (Finset.univ.filter fun x : ZMod L => g x ≠ g (x - 1)).card := Finset.card_le_card hsub

-- Exact 2D discrete torus isoperimetric inequality on `(ZMod L)^2`.
private theorem torus2D_isoperimetric {L : ℕ} [NeZero L]
    (F : ZMod L → ZMod L → ZMod 3) :
    let w := (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 ≠ 0).card
    let B₀ := (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 ≠ F (p.1 - 1) p.2).card
    let B₁ := (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 ≠ F p.1 (p.2 - 1)).card
    min (4 * L ^ 2) (16 * min w (L ^ 2 - w)) ≤ (B₀ + B₁) ^ 2 := by
  intro w B₀ B₁
  let R_full := Finset.univ.filter fun v : ZMod L => ∀ u : ZMod L, F u v ≠ 0
  let R_empty := Finset.univ.filter fun v : ZMod L => ∀ u : ZMod L, F u v = 0
  let R_mix := Finset.univ.filter fun v : ZMod L =>
    (∃ u : ZMod L, F u v ≠ 0) ∧ (∃ u : ZMod L, F u v = 0)
  let C_full := Finset.univ.filter fun u : ZMod L => ∀ v : ZMod L, F u v ≠ 0
  let C_empty := Finset.univ.filter fun u : ZMod L => ∀ v : ZMod L, F u v = 0
  let C_mix := Finset.univ.filter fun u : ZMod L =>
    (∃ v : ZMod L, F u v ≠ 0) ∧ (∃ v : ZMod L, F u v = 0)
  have hB0_ge : 2 * R_mix.card ≤ B₀ := by
    have hsum : B₀ = ∑ v : ZMod L,
        (Finset.univ.filter fun u : ZMod L => F u v ≠ F (u - 1) v).card := by
      dsimp only [B₀]
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
    rw [hsum]
    calc
      2 * R_mix.card = ∑ _v ∈ R_mix, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ R_mix, (Finset.univ.filter fun u : ZMod L => F u v ≠ F (u - 1) v).card := by
            refine Finset.sum_le_sum fun v hv => ?_
            simp only [R_mix, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact circle_two_jumps (fun u => F u v) hv.1 hv.2
      _ ≤ ∑ v : ZMod L, (Finset.univ.filter fun u : ZMod L => F u v ≠ F (u - 1) v).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hB1_ge : 2 * C_mix.card ≤ B₁ := by
    have hsum : B₁ = ∑ u : ZMod L,
        (Finset.univ.filter fun v : ZMod L => F u v ≠ F u (v - 1)).card := by
      dsimp only [B₁]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
    rw [hsum]
    calc
      2 * C_mix.card = ∑ _u ∈ C_mix, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ C_mix, (Finset.univ.filter fun v : ZMod L => F u v ≠ F u (v - 1)).card := by
            refine Finset.sum_le_sum fun u hu => ?_
            simp only [C_mix, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact circle_two_jumps (fun v => F u v) hu.1 hu.2
      _ ≤ ∑ u : ZMod L, (Finset.univ.filter fun v : ZMod L => F u v ≠ F u (v - 1)).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hfour : ∀ a b : ℕ, 4 * (a * b) ≤ (a + b) ^ 2 := fun a b => by
    have hZ : (4 : ℤ) * ((a : ℤ) * (b : ℤ)) ≤ ((a : ℤ) + (b : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    exact_mod_cast hZ
  have h16_of_prod : ∀ x : ℕ, x ≤ C_mix.card * R_mix.card → 16 * x ≤ (B₀ + B₁) ^ 2 := by
    intro x hx
    calc
      16 * x ≤ 16 * (C_mix.card * R_mix.card) := Nat.mul_le_mul_left 16 hx
      _ = 4 * ((2 * R_mix.card) * (2 * C_mix.card)) := by ring
      _ ≤ 4 * (B₀ * B₁) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hB0_ge hB1_ge)
      _ ≤ (B₀ + B₁) ^ 2 := hfour B₀ B₁
  have hcomp_card :
      w + (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 = 0).card = L ^ 2 := by
    have hdisj : Disjoint
        (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 ≠ 0)
        (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 = 0) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1 h2
    have hunion :
        (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 ≠ 0) ∪
          (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 = 0) = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq (F p.1 p.2) 0
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_prod, ZMod.card, ← sq] at hcard
    exact hcard.symm
  have hNoRFCE : R_full.Nonempty → C_empty.Nonempty → False := by
    rintro ⟨v, hv⟩ ⟨u, hu⟩
    simp only [R_full, C_empty, Finset.mem_filter, Finset.mem_univ, true_and] at hv hu
    exact hv u (hu v)
  have hNoCFRE : C_full.Nonempty → R_empty.Nonempty → False := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    simp only [C_full, R_empty, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hu v (hv u)
  by_cases hRF : R_full.Nonempty
  · by_cases hRE : R_empty.Nonempty
    · -- Both full and empty rows exist: every column is mixed!
      obtain ⟨v1, hv1⟩ := hRF
      obtain ⟨v0, hv0⟩ := hRE
      simp only [R_full, R_empty, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv0
      have hCall : C_mix = Finset.univ := by
        ext u
        simp only [C_mix, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨⟨v1, hv1 u⟩, ⟨v0, hv0 u⟩⟩
      have hCcard : C_mix.card = L := by rw [hCall, Finset.card_univ, ZMod.card]
      have hB1L : 2 * L ≤ B₁ := hCcard ▸ hB1_ge
      have hsq : 4 * L ^ 2 ≤ (B₀ + B₁) ^ 2 := by nlinarith
      exact le_trans (min_le_left _ _) hsq
    · -- `R_empty = ∅` and `C_empty = ∅` (from `hRF`): every zero point lies in `C_mix ×ˢ R_mix`.
      have hCE : ¬ C_empty.Nonempty := fun h => hNoRFCE hRF h
      have hzero_sub :
          (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 = 0) ⊆ C_mix ×ˢ R_mix := by
        intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, C_mix, R_mix, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ⟨v, hp⟩⟩, ⟨?_, ⟨u, hp⟩⟩⟩
        · by_contra h0; push Not at h0
          exact hCE ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
        · by_contra h0; push Not at h0
          exact hRE ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      have hzero_le : L ^ 2 - w ≤ C_mix.card * R_mix.card := by
        have hc := Finset.card_le_card hzero_sub
        rw [Finset.card_product] at hc
        omega
      have h16 : 16 * (L ^ 2 - w) ≤ (B₀ + B₁) ^ 2 := h16_of_prod _ hzero_le
      exact le_trans (min_le_right _ _)
        (le_trans (Nat.mul_le_mul_left 16 (min_le_right w (L ^ 2 - w))) h16)
  · by_cases hCF : C_full.Nonempty
    · by_cases hCE : C_empty.Nonempty
      · -- Both full and empty columns exist: every row is mixed!
        obtain ⟨u1, hu1⟩ := hCF
        obtain ⟨u0, hu0⟩ := hCE
        simp only [C_full, C_empty, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu0
        have hRall : R_mix = Finset.univ := by
          ext v
          simp only [R_mix, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨⟨u1, hu1 v⟩, ⟨u0, hu0 v⟩⟩
        have hRcard : R_mix.card = L := by rw [hRall, Finset.card_univ, ZMod.card]
        have hB0L : 2 * L ≤ B₀ := hRcard ▸ hB0_ge
        have hsq : 4 * L ^ 2 ≤ (B₀ + B₁) ^ 2 := by nlinarith
        exact le_trans (min_le_left _ _) hsq
      · -- `C_empty = ∅` and `R_empty = ∅` (from `hCF`): every zero point lies in `C_mix ×ˢ R_mix`.
        have hRE : ¬ R_empty.Nonempty := fun h => hNoCFRE hCF h
        have hzero_sub :
            (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 = 0) ⊆ C_mix ×ˢ R_mix := by
          intro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_product, C_mix, R_mix, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ⟨v, hp⟩⟩, ⟨?_, ⟨u, hp⟩⟩⟩
          · by_contra h0; push Not at h0
            exact hCE ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
          · by_contra h0; push Not at h0
            exact hRE ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
        have hzero_le : L ^ 2 - w ≤ C_mix.card * R_mix.card := by
          have hc := Finset.card_le_card hzero_sub
          rw [Finset.card_product] at hc
          omega
        have h16 : 16 * (L ^ 2 - w) ≤ (B₀ + B₁) ^ 2 := h16_of_prod _ hzero_le
        exact le_trans (min_le_right _ _)
          (le_trans (Nat.mul_le_mul_left 16 (min_le_right w (L ^ 2 - w))) h16)
    · -- Neither `R_full` nor `C_full` is nonempty: every nonzero point lies in `C_mix ×ˢ R_mix`.
      have hnz_sub :
          (Finset.univ.filter fun p : ZMod L × ZMod L => F p.1 p.2 ≠ 0) ⊆ C_mix ×ˢ R_mix := by
        intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, C_mix, R_mix, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨⟨v, hp⟩, ?_⟩, ⟨⟨u, hp⟩, ?_⟩⟩
        · by_contra h0; push Not at h0
          exact hCF ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
        · by_contra h0; push Not at h0
          exact hRF ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      have hw_le : w ≤ C_mix.card * R_mix.card := by
        have hc := Finset.card_le_card hnz_sub
        rwa [Finset.card_product] at hc
      have h16 : 16 * w ≤ (B₀ + B₁) ^ 2 := h16_of_prod _ hw_le
      exact le_trans (min_le_right _ _)
        (le_trans (Nat.mul_le_mul_left 16 (min_le_left w (L ^ 2 - w))) h16)

private theorem toric4D_slice_boundary_le_syndrome {L : ℕ} [NeZero L] (p : Fin 6)
    (z : Fin 6 → Toric4Vertex L → ZMod 3) :
    (Finset.univ.filter fun uv : ZMod L × ZMod L =>
        toric4D_slice p z uv.1 uv.2 ≠ toric4D_slice p z (uv.1 - 1) uv.2).card +
      (Finset.univ.filter fun uv : ZMod L × ZMod L =>
        toric4D_slice p z uv.1 uv.2 ≠ toric4D_slice p z uv.1 (uv.2 - 1)).card ≤
      toric4D_wt1 (toric4D_d2 L z) := by
  let S_u := Finset.univ.filter fun uv : ZMod L × ZMod L =>
    toric4D_slice p z uv.1 uv.2 ≠ toric4D_slice p z (uv.1 - 1) uv.2
  let S_v := Finset.univ.filter fun uv : ZMod L × ZMod L =>
    toric4D_slice p z uv.1 uv.2 ≠ toric4D_slice p z uv.1 (uv.2 - 1)
  let W_u := Finset.univ.filter fun qx : Fin 4 × Toric4Vertex L =>
    qx.1 = toric4PlaneGradAxisU p ∧ toric4D_d2 L z qx.1 qx.2 ≠ 0
  let W_v := Finset.univ.filter fun qx : Fin 4 × Toric4Vertex L =>
    qx.1 = toric4PlaneGradAxisV p ∧ toric4D_d2 L z qx.1 qx.2 ≠ 0
  have hSu_le : S_u.card ≤ W_u.card := by
    have hex : ∀ uv ∈ S_u, ∃ st : ZMod L × ZMod L,
        toric4D_d2 L z (toric4PlaneGradAxisU p) (toric4PlaneEmbed p uv.1 uv.2 st.1 st.2) ≠ 0 := by
      intro ⟨u, v⟩ huv
      simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      have hne : toric4D_slice p z u v - toric4D_slice p z (u - 1) v ≠ 0 := sub_ne_zero.mpr huv
      rw [(toric4D_slice_grad_eq p z u v).1] at hne
      by_contra hall
      push Not at hall
      apply hne
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => hall (s, t)
    refine Finset.card_le_card_of_injOn
      (fun uv => if h : uv ∈ S_u then
          (toric4PlaneGradAxisU p,
            toric4PlaneEmbed p uv.1 uv.2 (Classical.choose (hex uv h)).1 (Classical.choose (hex uv h)).2)
        else (toric4PlaneGradAxisU p, toric4PlaneEmbed p uv.1 uv.2 0 0)) ?_ ?_
    · intro uv huv
      have huv' : uv ∈ S_u := Finset.mem_coe.mp huv
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      simp only [huv', ↓reduceDIte]
      exact ⟨trivial, Classical.choose_spec (hex uv huv')⟩
    · intro uv₁ h1 uv₂ h2 hEq
      have h1' : uv₁ ∈ S_u := Finset.mem_coe.mp h1
      have h2' : uv₂ ∈ S_u := Finset.mem_coe.mp h2
      dsimp only at hEq
      simp only [h1', h2', ↓reduceDIte] at hEq
      exact (Prod.mk.inj (toric4PlaneEmbed_injective p (Prod.mk.inj hEq).2)).1
  have hSv_le : S_v.card ≤ W_v.card := by
    have hex : ∀ uv ∈ S_v, ∃ st : ZMod L × ZMod L,
        toric4D_d2 L z (toric4PlaneGradAxisV p) (toric4PlaneEmbed p uv.1 uv.2 st.1 st.2) ≠ 0 := by
      intro ⟨u, v⟩ huv
      simp only [S_v, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      have hne : toric4D_slice p z u v - toric4D_slice p z u (v - 1) ≠ 0 := sub_ne_zero.mpr huv
      rw [(toric4D_slice_grad_eq p z u v).2, neg_ne_zero] at hne
      by_contra hall
      push Not at hall
      apply hne
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => hall (s, t)
    refine Finset.card_le_card_of_injOn
      (fun uv => if h : uv ∈ S_v then
          (toric4PlaneGradAxisV p,
            toric4PlaneEmbed p uv.1 uv.2 (Classical.choose (hex uv h)).1 (Classical.choose (hex uv h)).2)
        else (toric4PlaneGradAxisV p, toric4PlaneEmbed p uv.1 uv.2 0 0)) ?_ ?_
    · intro uv huv
      have huv' : uv ∈ S_v := Finset.mem_coe.mp huv
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      simp only [huv', ↓reduceDIte]
      exact ⟨trivial, Classical.choose_spec (hex uv huv')⟩
    · intro uv₁ h1 uv₂ h2 hEq
      have h1' : uv₁ ∈ S_v := Finset.mem_coe.mp h1
      have h2' : uv₂ ∈ S_v := Finset.mem_coe.mp h2
      dsimp only at hEq
      simp only [h1', h2', ↓reduceDIte] at hEq
      exact (Prod.mk.inj (toric4PlaneEmbed_injective p (Prod.mk.inj hEq).2)).1
  have hDisj : Disjoint W_u W_v := by
    rw [Finset.disjoint_left]
    intro qx h1 h2
    simp only [W_u, W_v, Finset.mem_filter] at h1 h2
    exact toric4PlaneGradAxis_ne p (h1.2.1.symm.trans h2.2.1)
  have hSub : W_u ∪ W_v ⊆
      Finset.univ.filter fun qx : Fin 4 × Toric4Vertex L => toric4D_d2 L z qx.1 qx.2 ≠ 0 := by
    intro qx hqx
    simp only [Finset.mem_union, W_u, W_v, Finset.mem_filter, Finset.mem_univ, true_and] at hqx ⊢
    rcases hqx with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  calc
    S_u.card + S_v.card ≤ W_u.card + W_v.card := Nat.add_le_add hSu_le hSv_le
    _ = (W_u ∪ W_v).card := (Finset.card_union_of_disjoint hDisj).symm
    _ ≤ toric4D_wt1 (toric4D_d2 L z) := Finset.card_le_card hSub

private theorem toric4D_sliceWt_step_le {L : ℕ} [NeZero L] (p : Fin 6)
    (z₁ z₂ : Fin 6 → Toric4Vertex L → ZMod 3) (hstep : toric4D_wt2 (z₁ - z₂) ≤ 1) :
    toric4D_sliceWt p z₁ ≤ toric4D_sliceWt p z₂ + 1 := by
  let D := Finset.univ.filter fun qx : Fin 6 × Toric4Vertex L => (z₁ - z₂) qx.1 qx.2 ≠ 0
  have hDcard : D.card ≤ 1 := hstep
  by_cases hD0 : D.card = 0
  · have hz_eq : z₁ = z₂ := by
      ext q x
      have hmem : (q, x) ∉ D := by rw [Finset.card_eq_zero.mp hD0]; exact Finset.notMem_empty _
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, not_not] at hmem
      exact sub_eq_zero.mp hmem
    rw [hz_eq]; exact Nat.le_succ _
  · have hD1 : D.card = 1 := by omega
    obtain ⟨⟨q₀, x₀⟩, hq₀⟩ := Finset.card_eq_one.mp hD1
    let uv₀ : ZMod L × ZMod L :=
      match p with
      | ⟨0, _⟩ => (x₀ 0, x₀ 1)
      | ⟨1, _⟩ => (x₀ 0, x₀ 2)
      | ⟨2, _⟩ => (x₀ 0, x₀ 3)
      | ⟨3, _⟩ => (x₀ 1, x₀ 2)
      | ⟨4, _⟩ => (x₀ 1, x₀ 3)
      | ⟨5, _⟩ => (x₀ 2, x₀ 3)
    have hsub :
        (Finset.univ.filter fun uv : ZMod L × ZMod L => toric4D_slice p z₁ uv.1 uv.2 ≠ 0) ⊆
          insert uv₀ (Finset.univ.filter fun uv : ZMod L × ZMod L => toric4D_slice p z₂ uv.1 uv.2 ≠ 0) := by
      intro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at huv ⊢
      by_cases heq : (u, v) = uv₀
      · left; exact heq
      · right
        have hslice_eq : toric4D_slice p z₁ u v = toric4D_slice p z₂ u v := by
          have hpt : ∀ s t : ZMod L,
              z₁ p (toric4PlaneEmbed p u v s t) = z₂ p (toric4PlaneEmbed p u v s t) := by
            intro s t
            by_contra hne
            have hmem : (p, toric4PlaneEmbed p u v s t) ∈ D := by
              simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply]
              exact sub_ne_zero.mpr hne
            rw [hq₀, Finset.mem_singleton] at hmem
            have hx_eq : toric4PlaneEmbed p u v s t = x₀ := (Prod.mk.inj hmem).2
            apply heq
            fin_cases p <;>
              (dsimp only [uv₀]
               rw [← hx_eq]
               simp [toric4PlaneEmbed])
          fin_cases p <;>
            (simp only [toric4D_slice]
             refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hpt s t)
        rwa [← hslice_eq]
    calc
      toric4D_sliceWt p z₁
          ≤ (insert uv₀ (Finset.univ.filter fun uv : ZMod L × ZMod L =>
              toric4D_slice p z₂ uv.1 uv.2 ≠ 0)).card := Finset.card_le_card hsub
      _ ≤ toric4D_sliceWt p z₂ + 1 := Finset.card_insert_le _ _

end Toric4DHelpers

/--
**Theorem 4 (`thm_zmod3_homological_product_code_distance_and_energy_barrier`).**
Establishes the full algebraic, coding-theoretic, and topological energy-barrier theory of
homological product CSS codes over `ZMod 3`:
1. **Hypergraph Product CSS Structure and `ZMod 3` Künneth Formula (`HGP(M₁, M₂)`)**:
   For ANY classical `ZMod 3` parity-check matrices `M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3)` and
   `M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)`:
   - Exact chain-complex CSS commutativity `(hgpD1 M₁ M₂).comp (hgpD2 M₁ M₂) = 0`, flattened
     `(hgpFlatD1 M₁ M₂).comp (hgpFlatD2 M₁ M₂) = 0`, and matrix orthogonality
     `hgpHXMat M₁ M₂ * (hgpHZMat M₁ M₂)ᵀ = 0` over `ZMod 3`.
   - Exact physical qudit count `n = m₁ * m₂ + r₁ * r₂` and exact Künneth logical qudit count
     `k = k₁ * k₂ + k₁ᵀ * k₂ᵀ` (both directly as `ker ∂₁ / range ∂₂` and inside Mathlib's
     `cssChainComplex` homology).
   - Exact Tillich-Zémor minimum distance lower bounds: `min d₁ d₂ᵀ ≤ hgpWeight c` for all
     `c ∈ ker ∂₁ \ range ∂₂`, `min d₂ d₁ᵀ ≤ hgpWeight c` for all `c ∈ ker ∂₂ᵀ \ range ∂₁ᵀ`,
     unconditional `min d₁ d₂ ≤ hgpWeight c` in the `HGP(M₁, M₂ᵀ)` orientation, and when `M₁, M₂`
     have full row rank (`ker M₁ᵀ = ⊥`, `ker M₂ᵀ = ⊥`) BOTH `X`- and `Z`-logical distances satisfy
     `≥ min d₁ d₂` with an explicit nontrivial logical codeword whenever `k₁ > 0` and `k₂ > 0`.
2. **General CSS Single-Site Error-Path Intermediate Weight Localization**:
   For ANY finite `ZMod 3` CSS complex of distance `d ≥ 3` and ANY single-site error path from `0`
   to a nontrivial logical codeword, there exist intermediate steps hitting exact weight `d / 2`
   (inside `[d / 3, 2 * d / 3]`) in BOTH `reducedWeight` and `hammingWeight`.
3. **4D `ZMod 3` Homological Product Toric Code `T^4_L = R_L^{⊗4}` (`L ≥ 3`) Exact Distance &
   Macroscopic `2 L = 2 √d` Energy Barrier**:
   - Exact CSS commutativity `(toric4D_d2 L).comp (toric4D_d3 L) = 0`, exact logical qudit count
     `dim H₂(T^4_L) = 6`, and exact minimum distance `d = L^2` (lower bound for every nontrivial
     logical operator, attained by `toric4D_sheet L 0`).
   - Unconditional macroscopic isoperimetric energy barrier: EVERY single-site `ZMod 3` Pauli error
     sequence `γ` from `0` to ANY nontrivial logical operator in `ker ∂₂ \ range ∂₃` passes through
     an intermediate step `t_*` with projected 2-sheet weight `w(t_*) = L^2 / 2 ∈ [d / 3, 2 d / 3]`,
     reduced/raw weight `≥ L^2 / 2`, AND syndrome energy `toric4D_wt1 (∂₂ (γ t_*)) ≥ 2 * L = 2 √d`.
-/
theorem thm_zmod3_homological_product_code_distance_and_energy_barrier :
    -- Part 1: `ZMod 3` hypergraph product `HGP(M₁, M₂)` CSS commutativity, Künneth count & distance
    (∀ (m₁ r₁ m₂ r₂ : ℕ)
      (M₁ : Matrix (Fin r₁) (Fin m₁) (ZMod 3))
      (M₂ : Matrix (Fin r₂) (Fin m₂) (ZMod 3)),
      ((hgpD1 M₁ M₂).comp (hgpD2 M₁ M₂) = 0) ∧
      ((hgpFlatD1 M₁ M₂).comp (hgpFlatD2 M₁ M₂) = 0) ∧
      (hgpHXMat M₁ M₂ * (hgpHZMat M₁ M₂)ᵀ = 0) ∧
      (Module.finrank (ZMod 3)
          (Matrix (Fin m₁) (Fin m₂) (ZMod 3) × Matrix (Fin r₁) (Fin r₂) (ZMod 3)) =
        m₁ * m₂ + r₁ * r₂) ∧
      (Module.finrank (ZMod 3)
          (LinearMap.ker (hgpD1 M₁ M₂) ⧸
            (LinearMap.range (hgpD2 M₁ M₂)).comap (LinearMap.ker (hgpD1 M₁ M₂)).subtype) =
        Module.finrank (ZMod 3) (LinearMap.ker M₁.mulVecLin) *
          Module.finrank (ZMod 3) (LinearMap.ker M₂.mulVecLin) +
        Module.finrank (ZMod 3) (LinearMap.ker M₁ᵀ.mulVecLin) *
          Module.finrank (ZMod 3) (LinearMap.ker M₂ᵀ.mulVecLin)) ∧
      (∀ (hcomp : (hgpFlatD1 M₁ M₂).comp (hgpFlatD2 M₁ M₂) = 0),
        Module.finrank (ZMod 3)
          ((cssChainComplex (hgpFlatD2 M₁ M₂) (hgpFlatD1 M₁ M₂) hcomp).homology 2) =
        Module.finrank (ZMod 3) (LinearMap.ker M₁.mulVecLin) *
          Module.finrank (ZMod 3) (LinearMap.ker M₂.mulVecLin) +
        Module.finrank (ZMod 3) (LinearMap.ker M₁ᵀ.mulVecLin) *
          Module.finrank (ZMod 3) (LinearMap.ker M₂ᵀ.mulVecLin)) ∧
      (∀ (d₁ d₂T : ℕ), HasMinDistance M₁ d₁ → HasMinDistance M₂ᵀ d₂T →
        ∀ c ∈ LinearMap.ker (hgpD1 M₁ M₂), c ∉ LinearMap.range (hgpD2 M₁ M₂) →
          min d₁ d₂T ≤ hgpWeight c ∧ min d₁ d₂T ≤ hammingWeight (hgpC1Equiv m₁ r₁ m₂ r₂ c)) ∧
      (∀ (d₂ d₁T : ℕ), HasMinDistance M₂ d₂ → HasMinDistance M₁ᵀ d₁T →
        ∀ c ∈ LinearMap.ker (hgpD2T M₁ M₂), c ∉ LinearMap.range (hgpD1T M₁ M₂) →
          min d₂ d₁T ≤ hgpWeight c) ∧
      (∀ (d₁ d₂ : ℕ), HasMinDistance M₁ d₁ → HasMinDistance M₂ d₂ →
        ∀ c ∈ LinearMap.ker (hgpD1 M₁ M₂ᵀ), c ∉ LinearMap.range (hgpD2 M₁ M₂ᵀ) →
          min d₁ d₂ ≤ hgpWeight c) ∧
      (∀ (d₁ d₂ : ℕ), HasMinDistance M₁ d₁ → HasMinDistance M₂ d₂ →
        LinearMap.ker M₁ᵀ.mulVecLin = ⊥ → LinearMap.ker M₂ᵀ.mulVecLin = ⊥ →
        (∀ c ∈ LinearMap.ker (hgpD1 M₁ M₂), c ∉ LinearMap.range (hgpD2 M₁ M₂) →
          min d₁ d₂ ≤ hgpWeight c) ∧
        (∀ c ∈ LinearMap.ker (hgpD2T M₁ M₂), c ∉ LinearMap.range (hgpD1T M₁ M₂) →
          min d₁ d₂ ≤ hgpWeight c) ∧
        (0 < Module.finrank (ZMod 3) (LinearMap.ker M₁.mulVecLin) →
         0 < Module.finrank (ZMod 3) (LinearMap.ker M₂.mulVecLin) →
          ∃ c ∈ LinearMap.ker (hgpD1 M₁ M₂),
            c ∉ LinearMap.range (hgpD2 M₁ M₂) ∧ min d₁ d₂ ≤ hgpWeight c))) ∧
    -- Part 2: General `ZMod 3` CSS single-site error-path intermediate weight localization
    (∀ (n₃ n₂ n₁ d T : ℕ)
      (d2 : (Fin n₃ → ZMod 3) →ₗ[ZMod 3] (Fin n₂ → ZMod 3))
      (d1 : (Fin n₂ → ZMod 3) →ₗ[ZMod 3] (Fin n₁ → ZMod 3)),
      d1.comp d2 = 0 →
      3 ≤ d →
      (∀ c ∈ LinearMap.ker d1, c ∉ LinearMap.range d2 → d ≤ hammingWeight c) →
      ∀ (γ : Fin (T + 1) → (Fin n₂ → ZMod 3)),
        γ 0 = 0 →
        γ (Fin.last T) ∈ LinearMap.ker d1 →
        γ (Fin.last T) ∉ LinearMap.range d2 →
        (∀ t : Fin T, hammingWeight (γ t.succ - γ t.castSucc) ≤ 1) →
        (∃ t_r : Fin (T + 1),
          reducedWeight d2 (γ t_r) = d / 2 ∧
          d / 3 ≤ reducedWeight d2 (γ t_r) ∧ reducedWeight d2 (γ t_r) ≤ 2 * d / 3 ∧
          d / 2 ≤ hammingWeight (γ t_r)) ∧
        (∃ t_w : Fin (T + 1),
          hammingWeight (γ t_w) = d / 2 ∧
          d / 3 ≤ hammingWeight (γ t_w) ∧ hammingWeight (γ t_w) ≤ 2 * d / 3)) ∧
    -- Part 3: 4D `ZMod 3` homological product toric code `T^4_L` (`L ≥ 3`) exact distance & `2 L` energy barrier
    (∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ((toric4D_d2 L).comp (toric4D_d3 L) = 0) ∧
      (Module.finrank (ZMod 3)
          (LinearMap.ker (toric4D_d2 L) ⧸
            (LinearMap.range (toric4D_d3 L)).comap (LinearMap.ker (toric4D_d2 L)).subtype) = 6) ∧
      (∀ z ∈ LinearMap.ker (toric4D_d2 L), z ∉ LinearMap.range (toric4D_d3 L) →
        L ^ 2 ≤ toric4D_wt2 z) ∧
      (toric4D_sheet L 0 ∈ LinearMap.ker (toric4D_d2 L) ∧
        toric4D_sheet L 0 ∉ LinearMap.range (toric4D_d3 L) ∧
        toric4D_wt2 (toric4D_sheet L 0) = L ^ 2) ∧
      (∀ (T : ℕ) (γ : Fin (T + 1) → (Fin 6 → Toric4Vertex L → ZMod 3)),
        γ 0 = 0 →
        γ (Fin.last T) ∈ LinearMap.ker (toric4D_d2 L) →
        γ (Fin.last T) ∉ LinearMap.range (toric4D_d3 L) →
        (∀ t : Fin T, toric4D_wt2 (γ t.succ - γ t.castSucc) ≤ 1) →
        ∃ (p : Fin 6) (t_mid : Fin (T + 1)),
          toric4D_sliceWt p (γ t_mid) = L ^ 2 / 2 ∧
          L ^ 2 / 3 ≤ toric4D_sliceWt p (γ t_mid) ∧
          toric4D_sliceWt p (γ t_mid) ≤ 2 * L ^ 2 / 3 ∧
          L ^ 2 / 2 ≤ toric4D_reducedWt L (γ t_mid) ∧
          toric4D_reducedWt L (γ t_mid) ≤ toric4D_wt2 (γ t_mid) ∧
          2 * L ≤ toric4D_wt1 (toric4D_d2 L (γ t_mid)) ∧
          4 * L ^ 2 ≤ (toric4D_wt1 (toric4D_d2 L (γ t_mid))) ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `ZMod 3` hypergraph product `HGP(M₁, M₂)`
    intro m₁ r₁ m₂ r₂ M₁ M₂
    refine ⟨hgp_d1_comp_d2 M₁ M₂, hgp_flat_d1_comp_d2 M₁ M₂, hgp_hx_mul_hz_transpose M₁ M₂,
      zmod3_finrank_hgpC1 m₁ r₁ m₂ r₂, hgp_kunneth_finrank M₁ M₂,
      fun _ => hgp_flat_homology_finrank M₁ M₂, ?_, ?_, ?_, ?_⟩
    · intro d₁ d₂T hd₁ hd₂T c hker hnr
      have hbd := hgp_distance_lower_bound M₁ M₂ hd₁ hd₂T c hker hnr
      exact ⟨hbd, by rw [hgp_weight_eq_flat]; exact hbd⟩
    · intro d₂ d₁T hd₂ hd₁T c hker hnr
      exact hgp_dual_distance_lower_bound M₁ M₂ hd₂ hd₁T c hker hnr
    · intro d₁ d₂ hd₁ hd₂ c hker hnr
      have hd₂TT : HasMinDistance (M₂ᵀ)ᵀ d₂ := by rwa [Matrix.transpose_transpose]
      exact hgp_distance_lower_bound M₁ M₂ᵀ hd₁ hd₂TT c hker hnr
    · intro d₁ d₂ hd₁ hd₂ hbot₁ hbot₂
      have hdistX : ∀ c ∈ LinearMap.ker (hgpD1 M₁ M₂), c ∉ LinearMap.range (hgpD2 M₁ M₂) →
          min d₁ d₂ ≤ hgpWeight c := fun c hker hnr =>
        hgp_distance_lower_bound M₁ M₂ hd₁ (hasMinDistance_of_ker_eq_bot M₂ᵀ hbot₂ d₂) c hker hnr
      have hdistZ : ∀ c ∈ LinearMap.ker (hgpD2T M₁ M₂), c ∉ LinearMap.range (hgpD1T M₁ M₂) →
          min d₁ d₂ ≤ hgpWeight c := fun c hker hnr => by
        rw [min_comm]
        exact hgp_dual_distance_lower_bound M₁ M₂ hd₂
          (hasMinDistance_of_ker_eq_bot M₁ᵀ hbot₁ d₁) c hker hnr
      refine ⟨hdistX, hdistZ, ?_⟩
      intro hk1 hk2
      have hpos :
          0 < Module.finrank (ZMod 3)
            (LinearMap.ker (hgpD1 M₁ M₂) ⧸
              (LinearMap.range (hgpD2 M₁ M₂)).comap (LinearMap.ker (hgpD1 M₁ M₂)).subtype) := by
        rw [hgp_kunneth_finrank]
        exact Nat.add_pos_left (Nat.mul_pos hk1 hk2) _
      obtain ⟨c, hker, hnr⟩ := exists_nontrivial_quotient_rep hpos
      exact ⟨c, hker, hnr, hdistX c hker hnr⟩
  · -- Part 2: General CSS single-site error-path intermediate weight localization
    intro n₃ n₂ n₁ d T d2 d1 hcomp hd3 hdist γ hγ0 hker hnr hstep
    have hred0 : reducedWeight d2 (γ 0) = 0 := by
      rw [hγ0]
      exact Nat.eq_zero_of_le_zero (by simpa [hammingWeight_zero] using reducedWeight_le d2 0 0)
    have hredLast : d ≤ reducedWeight d2 (γ (Fin.last T)) := by
      obtain ⟨x, hx⟩ := reducedWeight_exists d2 (γ (Fin.last T))
      rw [hx]
      have hker' : γ (Fin.last T) + d2 x ∈ LinearMap.ker d1 := by
        rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp hker, zero_add]
        exact congrArg (fun f => f x) hcomp
      have hnr' : γ (Fin.last T) + d2 x ∉ LinearMap.range d2 := by
        intro hmem
        apply hnr
        have hsub : (γ (Fin.last T) + d2 x) - d2 x ∈ LinearMap.range d2 :=
          Submodule.sub_mem _ hmem ⟨x, rfl⟩
        simpa using hsub
      exact hdist _ hker' hnr'
    have hredStep : ∀ t : Fin T,
        reducedWeight d2 (γ t.succ) ≤ reducedWeight d2 (γ t.castSucc) + 1 := fun t =>
      le_trans (reducedWeight_step_le d2 (γ t.succ) (γ t.castSucc))
        (Nat.add_le_add_left (hstep t) _)
    obtain ⟨t_r, ht_r⟩ := discrete_ivt_nat (fun t => reducedWeight d2 (γ t)) (d / 2)
      (by omega) (by omega) hredStep
    have hwt_r : d / 2 ≤ hammingWeight (γ t_r) := by
      rw [← ht_r]
      simpa using reducedWeight_le d2 (γ t_r) 0
    have hwt0 : hammingWeight (γ 0) = 0 := by rw [hγ0, hammingWeight_zero]
    have hwtLast : d ≤ hammingWeight (γ (Fin.last T)) := hdist _ hker hnr
    have hwtStep : ∀ t : Fin T,
        hammingWeight (γ t.succ) ≤ hammingWeight (γ t.castSucc) + 1 := fun t => by
      have hEq : γ t.succ = γ t.castSucc + (γ t.succ - γ t.castSucc) := by abel
      calc
        hammingWeight (γ t.succ)
            = hammingWeight (γ t.castSucc + (γ t.succ - γ t.castSucc)) := congrArg hammingWeight hEq
        _ ≤ hammingWeight (γ t.castSucc) + hammingWeight (γ t.succ - γ t.castSucc) :=
              hammingWeight_add_le _ _
        _ ≤ hammingWeight (γ t.castSucc) + 1 := Nat.add_le_add_left (hstep t) _
    obtain ⟨t_w, ht_w⟩ := discrete_ivt_nat (fun t => hammingWeight (γ t)) (d / 2)
      (by omega) (by omega) hwtStep
    exact ⟨⟨t_r, ht_r, by omega, by omega, hwt_r⟩, ⟨t_w, ht_w, by omega, by omega⟩⟩
  · -- Part 3: 4D `ZMod 3` homological product toric code `T^4_L` (`L ≥ 3`)
    intro L _ hL3
    have hsheet_nr : toric4D_sheet L 0 ∉ LinearMap.range (toric4D_d3 L) := by
      rintro ⟨b, hb⟩
      have hsl := toric4D_slice_d3 (L := L) 0 b 0 0
      rw [hb, toric4D_slice_sheet] at hsl
      simp at hsl
    refine ⟨toric4D_d2_comp_d3 L, toric4D_homology_finrank L,
      fun z hz hnr => (toric4D_distance_lower_bound hz hnr).2,
      ⟨toric4D_sheet_in_ker L 0, hsheet_nr, toric4D_sheet_wt 0⟩, ?_⟩
    intro T γ hγ0 hker hnr hstep
    obtain ⟨⟨p, _, hp_wt⟩, _⟩ := toric4D_distance_lower_bound hker hnr
    have hw0 : toric4D_sliceWt p (γ 0) = 0 := by
      rw [hγ0]
      unfold toric4D_sliceWt
      have hempty : (Finset.univ.filter fun uv : ZMod L × ZMod L =>
          toric4D_slice p (0 : Fin 6 → Toric4Vertex L → ZMod 3) uv.1 uv.2 ≠ 0) = ∅ := by
        ext ⟨u, v⟩
        fin_cases p <;> simp [toric4D_slice]
      rw [hempty, Finset.card_empty]
    have hwStep : ∀ t : Fin T,
        toric4D_sliceWt p (γ t.succ) ≤ toric4D_sliceWt p (γ t.castSucc) + 1 :=
      fun t => toric4D_sliceWt_step_le p (γ t.succ) (γ t.castSucc) (hstep t)
    obtain ⟨t_mid, ht_mid⟩ := discrete_ivt_nat (fun t => toric4D_sliceWt p (γ t)) (L ^ 2 / 2)
      (by omega) (by rw [hp_wt]; omega) hwStep
    have hiso := torus2D_isoperimetric (toric4D_slice p (γ t_mid))
    have hbd_syn := toric4D_slice_boundary_le_syndrome p (γ t_mid)
    have hL2_ge : 9 ≤ L ^ 2 := by nlinarith
    have hmin_ge : 4 * L ^ 2 ≤
        min (4 * L ^ 2) (16 * min (toric4D_sliceWt p (γ t_mid)) (L ^ 2 - toric4D_sliceWt p (γ t_mid))) := by
      rw [le_min_iff]
      refine ⟨le_rfl, ?_⟩
      rw [ht_mid]
      have hmin_w : L ^ 2 / 2 ≤ min (L ^ 2 / 2) (L ^ 2 - L ^ 2 / 2) := by
        rw [le_min_iff]; omega
      have h16 : 4 * L ^ 2 ≤ 16 * (L ^ 2 / 2) := by omega
      exact le_trans h16 (Nat.mul_le_mul_left 16 hmin_w)
    have hB_sq : 4 * L ^ 2 ≤ (toric4D_wt1 (toric4D_d2 L (γ t_mid))) ^ 2 := by
      have h1 : 4 * L ^ 2 ≤
          ((Finset.univ.filter fun uv : ZMod L × ZMod L =>
              toric4D_slice p (γ t_mid) uv.1 uv.2 ≠ toric4D_slice p (γ t_mid) (uv.1 - 1) uv.2).card +
            (Finset.univ.filter fun uv : ZMod L × ZMod L =>
              toric4D_slice p (γ t_mid) uv.1 uv.2 ≠ toric4D_slice p (γ t_mid) uv.1 (uv.2 - 1)).card) ^ 2 :=
        le_trans hmin_ge hiso
      exact le_trans h1 (Nat.pow_le_pow_left hbd_syn 2)
    have hB_lin : 2 * L ≤ toric4D_wt1 (toric4D_d2 L (γ t_mid)) := by
      have h2 : (2 * L) ^ 2 ≤ (toric4D_wt1 (toric4D_d2 L (γ t_mid))) ^ 2 := by
        calc (2 * L) ^ 2 = 4 * L ^ 2 := by ring
          _ ≤ (toric4D_wt1 (toric4D_d2 L (γ t_mid))) ^ 2 := hB_sq
      by_contra hlt
      push Not at hlt
      have hlt2 : (toric4D_wt1 (toric4D_d2 L (γ t_mid))) ^ 2 < (2 * L) ^ 2 :=
        Nat.pow_lt_pow_left hlt (by norm_num)
      omega
    refine ⟨p, t_mid, ht_mid, by omega, by omega,
      ht_mid ▸ toric4D_sliceWt_le_reducedWt p (γ t_mid),
      toric4D_reducedWt_le_wt2 L (γ t_mid), hB_lin, hB_sq⟩

end InfiniteVolumeLiebRobinsonADHHAndHomologicalCodes
end Work

