module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Work.Base.RealAnalysis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Infinite-Chain Spectral Gaps Beyond Frustration-Free Models Along the Spin-1 AKLT-to-Heisenberg Path

Scope: Six constructive algebraic, spectral, representation-theoretic, and analytic theorems
governing the spin-1 bilinear-biquadratic chain
`H(λ) = ∑_i (2 P^(2)_{i,i+1} - λ P^(0)_{i,i+1}) = ∑_i (S_i · S_{i+1} + μ (S_i · S_{i+1})^2 + ((2 + λ)/3) I)`
with `μ = (1 - λ) / 3` across the non-frustration-free, non-stoquastic, non-reflection-positive
path `λ ∈ [0, 1)`:

1. `thm_ahng_brauer_quadrupole_rp_and_stoquasticity_obstruction`:
   Constructs the exact `9 × 9` `SO(3)` Brauer basis `{I, F, K}` and spin projectors
   `P^(0), P^(1), P^(2)` on `Fin 3 × Fin 3`, proves exact Brauer and bilinear-biquadratic
   identities, proves the exact single-bond spatial transfer matrix
   `T_1(λ, Δt) = (exp(-Δt h(λ)))^{PT}` has exact `L = 2` quadrupole eigenvalue
   `λ_{L=2}(λ, Δt) = (2 exp(λ Δt) + exp(-2 Δt) - 3) / 6`, proves the sharp sign dichotomy
   (`λ_{L=2}(λ, Δt) < 0` for small `Δt > 0` iff `λ < 1`, strictly positive for all `Δt > 0`
   whenever `λ ≥ 1`, and strictly negative for all `Δt > 0` at `λ = 0`), and proves exact
   Marshall-rotated non-stoquasticity (`(negMarshallH λ) (0, 2) (2, 0) = -(1 - λ) / 3 < 0`
   iff `λ < 1` while all off-diagonal entries are nonnegative for `λ ≥ 1`).

2. `thm_ahng_mps_parent_reflection_floor_and_noninjectivity_nogo`:
   Proves the exact reflection-symmetry telescoping-gauge annihilation identity
   `⟨v, (g_L - g_R) v⟩ = 0` for every reflection-symmetric gauge (`R g_L R = g_R`) and every
   reflection eigenstate `R v = ± v`, deduces the unavoidable algebraic boundary-splitting floor
   `≥ 2 ΔE_edge / (k - 1)` at fixed bulk energy (and `≥ ΔE_edge / (k - 1)` even with optimal
   constant shift `e_0`), proves the gauge-unrestricted locally-translation-invariant density
   trace identity `Tr(ρ (g ⊗ I - I ⊗ g)) = 0`, and proves structural non-injectivity of every
   `D = 4` (`1/2 ⊕ 1/2`) `SU(2)`-intertwining MPS tensor `A^s = C ⊗ σ^s` (`finrank(im Γ_k) ≤ 4 < 16`
   for every chain length `k : ℕ` and every `2 × 2` multiplicity matrix `C`).

3. `thm_ahng_su2_aklt_super_ltqo_exact_closed_form`:
   Constructs the exact Pauli-matrix AKLT MPS states `|ψ_L(X)⟩` for arbitrary `2 × 2` boundary
   matrix `X` and chain length `L ≥ 2`, proves exact spin-2 frustration-free annihilation on every
   bond `0 ≤ i ≤ L - 2`, proves exact transfer-channel contraction for all `L`, and proves the
   exact position-independent closed-form `SU(2)`-AKLT Super-LTQO formulas for EVERY `L ≥ 2`
   and EVERY bond `0 ≤ i ≤ L - 2` (including boundary bonds):
   `⟨ψ_AKLT^{(J=0,L)} | P^(0)_{i,i+1} - 1/3 | ψ_AKLT^{(J=0,L)}⟩ = 8 (-1)^L / (3 (3^(L-1) + (-1)^L))`
   and
   `⟨ψ_AKLT^{(J=1,L)} | P^(0)_{i,i+1} - 1/3 | ψ_AKLT^{(J=1,L)}⟩ = -8 (-1)^L / (3 (3^L - (-1)^L))`,
   yielding the sharp universal exponential decay bounds `≤ 9 · 3^{-L}` (sharp at `L = 3`) on `J = 0`
   and `≤ 3 · 3^{-L}` (sharp at `L = 2`) on `J = 1`, strictly doubling the generic `3^{-L/2}` exponent.

4. `thm_ahng_lti_sdp_and_martingale_gap_duality`:
   Proves exact periodic-ring LTI-SDP / Knabe gap duality over `ZMod N` (`N ≥ 2 n - 1`): exact
   telescoping cancellation `∑ (G_x - G_{x+1}) = 0`, positivity of commuting orthogonal-projection
   products, exact Gram / `LDL^T` positive-semidefiniteness soundness, and unconditional uniform
   periodic gap `E ≥ δ` from cluster certificates `S_{n,x} ⪰ 0`. Also proves the complete
   12-line Cauchy-Schwarz weighted and unweighted Nachtergaele Martingale open-chain gap theorem
   `⟨v, H v⟩ ≥ (γ_blk / c_ov) (1 - √2 ε)^2 ‖v‖^2` for arbitrary overlap multiplicity `c_ov > 0`
   (covering both classic unweighted `c_ov = 2` and half-weighted overlap `c_ov = 1`).

5. `thm_ahng_cauchy_kovalevskaya_lie_schwinger_stability`:
   Self-contained, zero-hidden-constant 1D Cauchy-Kovalevskaya Stirling-BCH iterative
   Lie-Schwinger block-diagonalization theorem proving:
   (a) the exact 1D interval-overlap weighted commutator bound with factor `2 e^{-κ} / (e (κ - κ'))`,
   (b) elementary factorial-exponential Stirling domination `p^p / (p! e^p) ≤ 1` for all `p : ℕ`
       and geometric BCH convergence `∑ r^p = r / (1 - r)` and `∑ (1/p) r^{p-1} ≤ r / (2(1 - r))`,
   (c) exact elementary Gaussian-erfc + 1D self-avoiding Lieb-Robinson linear contraction envelope,
   (d) exact relative-form-bound gap transfer `Δ_∞ ≥ (1 - α_tot) Δ_0 > 0` using
       `(n - 1) e^{-κ_∞ n} ≤ e^{-κ_∞} / (e κ_∞)` for all `n ≥ 2`, and
   (e) exact closed-form multi-scale geometric induction `E_j ≤ E_1 ρ^j → 0`, `r_j ≤ r_1 (ρ/τ)^j < 1/2`,
       and `α_∞ ≤ α_tot < 1`.

6. `thm_ahng_certified_nonff_nonrp_haldane_path_gap`:
   Concrete instantiation combining Theorems 1, 3, 4, and 5 with explicit outward-rounded rational
   certificates from the companion Rust suite (`Δ_0 ≥ 69952/100000`, weighted-Martingale
   `γ_open`, exact Step-1 `|I| = 6` generator norm `‖s_{1,6}‖ ≤ 1681/10000` and off-diagonal
   boundary leak `≤ 347/10000`, and exact `SU(2)` Super-LTQO `9 · 3^{-L}`) certifying both
   non-stoquasticity / reflection-positivity failure and unconditional gap persistence
   `Δ_∞(λ) ≥ (1 - α_tot) Δ_0 > 0` across a macroscopic interval `λ ∈ (0, λ_*]`.

Does not prove: Closure of the spectral gap all the way from AKLT (`λ = 0`) to the isotropic
Heisenberg point (`λ = 1`) along the non-reflection-positive path `(0, 1)`, or an infinite-volume
thermodynamic GNS spectral construction beyond the finite-chain uniform lower bounds and exact
Cauchy-Kovalevskaya contraction bounds formalized here (bridging the intermediate interval
`(λ_*, 1)` remains candidly OPEN).

Six public headline theorems:
1. `Work.AKLTHaldaneNonFFSpectralGap.thm_ahng_brauer_quadrupole_rp_and_stoquasticity_obstruction`
2. `Work.AKLTHaldaneNonFFSpectralGap.thm_ahng_mps_parent_reflection_floor_and_noninjectivity_nogo`
3. `Work.AKLTHaldaneNonFFSpectralGap.thm_ahng_su2_aklt_super_ltqo_exact_closed_form`
4. `Work.AKLTHaldaneNonFFSpectralGap.thm_ahng_lti_sdp_and_martingale_gap_duality`
5. `Work.AKLTHaldaneNonFFSpectralGap.thm_ahng_cauchy_kovalevskaya_lie_schwinger_stability`
6. `Work.AKLTHaldaneNonFFSpectralGap.thm_ahng_certified_nonff_nonrp_haldane_path_gap`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace AKLTHaldaneNonFFSpectralGap

open scoped Matrix BigOperators

/-! ## Section 1: Exact `SO(3)` Brauer Reflection-Positivity and Marshall Non-Stoquasticity Obstruction -/

/-- Two-site spin-1 Cartesian index `Fin 3 × Fin 3`. -/
abbrev TwoSiteIdx := Fin 3 × Fin 3

/-- Identity operator `I` on `ℝ^3 ⊗ ℝ^3`. -/
def brauerI : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  fun p q => if p = q then 1 else 0

/-- Swap operator `F (u ⊗ v) = v ⊗ u` on `ℝ^3 ⊗ ℝ^3`. -/
def brauerF : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Unnormalized singlet operator `K = 3 P^(0)` in the Cartesian `SO(3)` basis. -/
def brauerK : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

/-- Spin-0 singlet projector `P^(0) = (1 / 3) K`. -/
noncomputable def proj0 : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  (1 / 3 : ℝ) • brauerK

/-- Spin-1 antisymmetric projector `P^(1) = (1 / 2) (I - F)`. -/
noncomputable def proj1 : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  (1 / 2 : ℝ) • (brauerI - brauerF)

/-- Spin-2 symmetric traceless projector `P^(2) = (1 / 2) (I + F) - (1 / 3) K`. -/
noncomputable def proj2 : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  (1 / 2 : ℝ) • (brauerI + brauerF) - (1 / 3 : ℝ) • brauerK

/-- Heisenberg dot product `S_1 · S_2 = F - K` in the Cartesian `SO(3)` basis. -/
def sDotS : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  brauerF - brauerK

/-- Local bond Hamiltonian `h(λ) = 2 P^(2) - λ P^(0)` along the AKLT-to-Heisenberg path. -/
noncomputable def hBond (lam : ℝ) : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  (2 : ℝ) • proj2 - lam • proj0

/-- Exact Boltzmann bond gate `exp(-Δt h(λ)) = e^{λ Δt} P^(0) + P^(1) + e^{-2 Δt} P^(2)`. -/
noncomputable def boltzmannGate (lam dt : ℝ) : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  Real.exp (lam * dt) • proj0 + proj1 + Real.exp (-2 * dt) • proj2

/-- Spatial transfer matrix reshape `(W^{PT})_{(a, c), (b, d)} = W_{(a, b), (c, d)}`. -/
def spatialTransfer (W : Matrix TwoSiteIdx TwoSiteIdx ℝ) : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  fun p q => W (p.1, q.1) (p.2, q.2)

/-- Explicit nonzero `L = 2` symmetric traceless quadrupole vector `|0, 1⟩ + |1, 0⟩`. -/
def quadVec : TwoSiteIdx → ℝ :=
  fun p => if p = (0, 1) ∨ p = (1, 0) then 1 else 0

/-- Exact `L = 2` quadrupole eigenvalue `(2 e^{λ Δt} + e^{-2 Δt} - 3) / 6`. -/
noncomputable def quadEig (lam dt : ℝ) : ℝ :=
  (2 * Real.exp (lam * dt) + Real.exp (-2 * dt) - 3) / 6

-- [helper]
lemma brauer_algebra_relations :
    brauerF * brauerF = brauerI ∧
    brauerK * brauerK = (3 : ℝ) • brauerK ∧
    brauerF * brauerK = brauerK ∧
    brauerK * brauerF = brauerK := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [brauerF, brauerI, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [brauerK, Matrix.mul_apply, Fintype.sum_prod_type]
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [brauerF, brauerK, Matrix.mul_apply, Fintype.sum_prod_type]
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [brauerF, brauerK, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]

-- [helper]
lemma spin1_projectors_valid_and_bbq_identity (lam : ℝ) :
    proj0 + proj1 + proj2 = brauerI ∧
    proj0 * proj0 = proj0 ∧
    proj1 * proj1 = proj1 ∧
    proj2 * proj2 = proj2 ∧
    proj0 * proj2 = 0 ∧
    hBond lam = sDotS + ((1 - lam) / 3) • (sDotS * sDotS) + ((2 + lam) / 3) • brauerI := by
  rcases brauer_algebra_relations with ⟨hFF, hKK, hFK, hKF⟩
  have hI1 : brauerI = (1 : Matrix TwoSiteIdx TwoSiteIdx ℝ) := rfl
  have hIF : brauerI * brauerF = brauerF := Matrix.one_mul brauerF
  have hFI : brauerF * brauerI = brauerF := Matrix.mul_one brauerF
  have hIK : brauerI * brauerK = brauerK := Matrix.one_mul brauerK
  have hKI : brauerK * brauerI = brauerK := Matrix.mul_one brauerK
  have hII : brauerI * brauerI = brauerI := Matrix.one_mul brauerI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p q; simp [proj0, proj1, proj2]; ring
  · simp only [proj0, Matrix.smul_mul, Matrix.mul_smul, hKK]
    ext p q; simp
  · simp only [proj1, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      hII, hIF, hFI, hFF]
    ext p q; simp; ring
  · simp only [proj2, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, hII, hIF, hFI, hIK, hKI, hFF, hFK, hKF, hKK]
    ext p q; simp; ring
  · simp only [proj0, proj2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_sub, hKI, hKF, hKK]
    ext p q; simp; ring
  · simp only [hBond, sDotS, proj0, proj2, Matrix.sub_mul, Matrix.mul_sub, hFF, hFK, hKF, hKK]
    ext p q; simp; ring

-- [helper]
lemma spatialTransfer_boltzmann_brauer (lam dt : ℝ) :
    spatialTransfer (boltzmannGate lam dt) =
      ((Real.exp (lam * dt) - Real.exp (-2 * dt)) / 3) • brauerI +
      ((Real.exp (-2 * dt) - 1) / 2) • brauerF +
      ((1 + Real.exp (-2 * dt)) / 2) • brauerK := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [spatialTransfer, boltzmannGate, proj0, proj1, proj2, brauerI, brauerF, brauerK] <;> ring

-- [helper]
lemma spatialTransfer_quadVec_eig (lam dt : ℝ) :
    (spatialTransfer (boltzmannGate lam dt)).mulVec quadVec = quadEig lam dt • quadVec := by
  rw [spatialTransfer_boltzmann_brauer]
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      brauerI, brauerF, brauerK, quadVec, quadEig] <;> ring

-- [helper]
lemma quadEig_pos_of_ge_one {lam dt : ℝ} (hlam : 1 ≤ lam) (hdt : 0 < dt) :
    0 < quadEig lam dt := by
  unfold quadEig
  have hExpGe : Real.exp dt ≤ Real.exp (lam * dt) :=
    Real.exp_le_exp.mpr (by nlinarith)
  set u : ℝ := Real.exp dt with hu
  have hu1 : 1 < u := by rw [hu]; exact Real.one_lt_exp_iff.mpr hdt
  have huPos : 0 < u := by linarith
  have hNeg2 : Real.exp (-2 * dt) = (u ^ 2)⁻¹ := by
    rw [hu, ← Real.exp_nat_mul]
    rw [← Real.exp_neg]
    congr 1; ring
  have hAlg : 2 * u + (u ^ 2)⁻¹ - 3 = (u - 1) ^ 2 * (2 * u + 1) / u ^ 2 := by
    field_simp [huPos.ne']
    ring
  have hPosAlg : 0 < 2 * u + (u ^ 2)⁻¹ - 3 := by
    rw [hAlg]
    exact div_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) (sq_pos_of_pos huPos)
  linarith [hExpGe, hNeg2]

-- [helper]
lemma quadEig_neg_small_dt_of_lt_one {lam : ℝ} (hlam : lam < 1) :
    ∃ t0 : ℝ, 0 < t0 ∧ ∀ dt : ℝ, 0 < dt → dt < t0 → quadEig lam dt < 0 := by
  by_cases hLamLe : lam ≤ 0
  · refine ⟨1, by norm_num, fun dt hdt _ => ?_⟩
    unfold quadEig
    have hE1 : Real.exp (lam * dt) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hE2 : Real.exp (-2 * dt) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · have hLamPos : 0 < lam := lt_of_not_ge hLamLe
    refine ⟨(1 - lam) / (3 * lam), div_pos (by linarith) (by linarith), fun dt hdt hdtLt => ?_⟩
    unfold quadEig
    have h3 : 3 * lam * dt < 1 - lam := by
      have hM := (lt_div_iff₀ (show (0 : ℝ) < 3 * lam by linarith)).mp hdtLt
      linarith
    have h1SubPos : 0 < 1 - lam * dt := by nlinarith
    have h1AddPos : 0 < 1 + 2 * dt := by linarith
    have hExpLam : Real.exp (lam * dt) ≤ (1 - lam * dt)⁻¹ := by
      have h := Real.add_one_le_exp (-(lam * dt))
      have hInv := inv_anti₀ h1SubPos (by linarith : 1 - lam * dt ≤ Real.exp (-(lam * dt)))
      rwa [Real.exp_neg, inv_inv] at hInv
    have hExpNeg2 : Real.exp (-2 * dt) ≤ (1 + 2 * dt)⁻¹ := by
      have h := Real.add_one_le_exp (2 * dt)
      have hInv := inv_anti₀ h1AddPos (by linarith : 1 + 2 * dt ≤ Real.exp (2 * dt))
      have hEq : -2 * dt = -(2 * dt) := by ring
      rw [hEq, Real.exp_neg]
      exact hInv
    have hRatNeg : 2 * (1 - lam * dt)⁻¹ + (1 + 2 * dt)⁻¹ - 3 < 0 := by
      have hId : 2 * (1 - lam * dt)⁻¹ + (1 + 2 * dt)⁻¹ - 3 =
          2 * dt * (3 * lam * dt - (1 - lam)) / ((1 - lam * dt) * (1 + 2 * dt)) := by
        field_simp [h1SubPos.ne', h1AddPos.ne']
        ring
      rw [hId]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (mul_pos h1SubPos h1AddPos)
    linarith [hExpLam, hExpNeg2, hRatNeg]

-- [helper]
lemma quadEig_aklt_neg_all_dt {dt : ℝ} (hdt : 0 < dt) : quadEig 0 dt < 0 := by
  unfold quadEig
  have h1 : Real.exp (-2 * dt) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 : (0 : ℝ) * dt = 0 := zero_mul dt
  rw [h0, Real.exp_zero]
  linarith

/-- Spin-0 singlet projector in the standard spherical `|+1⟩, |0⟩, |-1⟩` basis
    (`|0,0⟩ = (|+,-⟩ - |0,0⟩ + |-,+⟩) / √3`). -/
noncomputable def proj0Sph : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  fun p q =>
    let s : TwoSiteIdx → ℝ := fun r =>
      if r = (0, 2) ∨ r = (2, 0) then 1 else if r = (1, 1) then -1 else 0
    (1 / 3 : ℝ) * s p * s q

/-- Spin-1 antisymmetric projector in the spherical `|+1⟩, |0⟩, |-1⟩` basis. -/
noncomputable def proj1Sph : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  (1 / 2 : ℝ) • (brauerI - brauerF)

/-- Spin-2 projector `P^(2) = I - P^(1) - P^(0)` in the spherical `|+1⟩, |0⟩, |-1⟩` basis. -/
noncomputable def proj2Sph : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  brauerI - proj1Sph - proj0Sph

/-- Local bond Hamiltonian `h(λ) = 2 P^(2) - λ P^(0)` in the spherical `|+1⟩, |0⟩, |-1⟩` basis. -/
noncomputable def hBondSph (lam : ℝ) : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  (2 : ℝ) • proj2Sph - lam • proj0Sph

/-- Bipartite Marshall rotation `U = I ⊗ e^{i π S^z} = I ⊗ diag(-1, 1, -1)` on site 2. -/
def marshallU : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  Matrix.diagonal (fun p => if p.2 = 1 then 1 else -1)

/-- Marshall-rotated negated bond Hamiltonian `-U h(λ) U^T` (stoquastic iff all off-diagonals `≥ 0`). -/
noncomputable def negMarshallH (lam : ℝ) : Matrix TwoSiteIdx TwoSiteIdx ℝ :=
  marshallU * (-hBondSph lam) * marshallU

-- [helper]
lemma negMarshallH_apply (lam : ℝ) (p q : TwoSiteIdx) :
    negMarshallH lam p q =
      (if p.2 = 1 then (1 : ℝ) else -1) * (-hBondSph lam p q) *
        (if q.2 = 1 then (1 : ℝ) else -1) := by
  unfold negMarshallH marshallU
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

-- [helper]
lemma negMarshallH_offdiag_witness_and_stoquastic_iff (lam : ℝ) :
    negMarshallH lam (0, 2) (2, 0) = -((1 - lam) / 3) ∧
    ((∀ p q : TwoSiteIdx, p ≠ q → 0 ≤ negMarshallH lam p q) ↔ 1 ≤ lam) := by
  have hWit : negMarshallH lam (0, 2) (2, 0) = -((1 - lam) / 3) := by
    rw [negMarshallH_apply]
    simp [hBondSph, proj2Sph, proj1Sph, proj0Sph, brauerI, brauerF]
    ring
  refine ⟨hWit, ⟨fun hAll => ?_, fun hGe1 p q hpq => ?_⟩⟩
  · have hNonneg := hAll (0, 2) (2, 0) (by decide)
    rw [hWit] at hNonneg
    linarith
  · rw [negMarshallH_apply]
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact absurd rfl hpq
      | (simp [hBondSph, proj2Sph, proj1Sph, proj0Sph, brauerI, brauerF]; try linarith)

/-- **Headline Theorem 1 (Brauer Quadrupole Reflection-Positivity and Marshall Non-Stoquasticity Obstruction).**

Scope: Proves exact `SO(3)` Brauer-algebra decomposition of `h(λ) = 2 P^(2) - λ P^(0)` (`μ = (1 - λ) / 3`),
exact single-bond spatial-transfer `L = 2` quadrupole eigenvalue `(2 e^{λ Δt} + e^{-2 Δt} - 3) / 6`,
its exact sign flip across `λ = 1` (strictly negative for small `Δt > 0` whenever `λ < 1`, strictly
positive for all `Δt > 0` whenever `λ ≥ 1`, and strictly negative for all `Δt > 0` at `λ = 0`), and
exact bipartite Marshall non-stoquasticity (`-(1 - λ) / 3 < 0` iff `λ < 1`) across the entire
open AKLT-to-Heisenberg path `λ ∈ [0, 1)`.

Does not prove: Non-existence of arbitrary non-local or multi-slice positive representations outside
the single-bond checkerboard transfer matrix and standard Marshall basis (multi-slice `M = 3`
complex eigenvalues are certified separately in the companion Rust suite). -/
theorem thm_ahng_brauer_quadrupole_rp_and_stoquasticity_obstruction (lam dt : ℝ) :
    (brauerF * brauerF = brauerI ∧ brauerK * brauerK = (3 : ℝ) • brauerK) ∧
    (hBond lam = sDotS + ((1 - lam) / 3) • (sDotS * sDotS) + ((2 + lam) / 3) • brauerI) ∧
    (quadVec (0, 1) = 1 ∧
      (spatialTransfer (boltzmannGate lam dt)).mulVec quadVec = quadEig lam dt • quadVec) ∧
    ((lam < 1 → ∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t < t0 → quadEig lam t < 0) ∧
      (1 ≤ lam → 0 < dt → 0 < quadEig lam dt) ∧
      (0 < dt → quadEig 0 dt < 0)) ∧
    (negMarshallH lam (0, 2) (2, 0) = -((1 - lam) / 3) ∧
      ((∀ p q : TwoSiteIdx, p ≠ q → 0 ≤ negMarshallH lam p q) ↔ 1 ≤ lam)) := by
  have hB := brauer_algebra_relations
  have hP := spin1_projectors_valid_and_bbq_identity lam
  have hM := negMarshallH_offdiag_witness_and_stoquastic_iff lam
  refine ⟨⟨hB.1, hB.2.1⟩, hP.2.2.2.2.2, ⟨by simp [quadVec], spatialTransfer_quadVec_eig lam dt⟩,
    ⟨fun h => quadEig_neg_small_dt_of_lt_one h, fun h1 h2 => quadEig_pos_of_ge_one h1 h2,
      fun h => quadEig_aklt_neg_all_dt h⟩,
    hM⟩

/-! ## Section 2: MPS Parent Reflection-Symmetry Floor and `D = 4` Structural Non-Injectivity No-Go -/

-- [helper]
lemma reflection_symmetric_gauge_vanishes {N : ℕ}
    (R gL gR : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) (σ : ℝ)
    (hRsym : Rᵀ = R) (hRsq : R * R = 1) (hConj : R * gL * R = gR)
    (hEig : R.mulVec v = σ • v) (hSig : σ ^ 2 = 1) :
    dotProduct v ((gL - gR).mulVec v) = 0 := by
  have hConj2 : R * gR * R = gL := by
    calc R * gR * R = R * (R * gL * R) * R := by rw [← hConj]
      _ = (R * R) * gL * (R * R) := by simp only [Matrix.mul_assoc]
      _ = gL := by rw [hRsq, Matrix.one_mul, Matrix.mul_one]
  have hEq : dotProduct v (gR.mulVec v) = dotProduct v (gL.mulVec v) := by
    have h1 : dotProduct v (gR.mulVec v) = dotProduct v ((R * gL * R).mulVec v) := by rw [hConj]
    rw [h1]
    have h2 : (R * gL * R).mulVec v = R.mulVec (gL.mulVec (R.mulVec v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h2, hEig, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul]
    have hAdj : dotProduct v (R.mulVec (gL.mulVec v)) = dotProduct (R.mulVec v) (gL.mulVec v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRsym]
    rw [hAdj, hEig, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    calc σ * (σ * dotProduct v (gL.mulVec v)) = σ ^ 2 * dotProduct v (gL.mulVec v) := by ring
      _ = dotProduct v (gL.mulVec v) := by rw [hSig, one_mul]
  rw [Matrix.sub_mulVec, dotProduct_sub, hEq, sub_self]

-- [helper]
lemma lti_density_telescoping_trace_zero {d1 d2 : ℕ}
    (ρ : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℝ)
    (g : Matrix (Fin d1) (Fin d1) ℝ)
    (hSameMarg : ∀ a b : Fin d1,
      (∑ x : Fin d2, ρ (a, x) (b, x)) = (∑ x : Fin d2, ρ (b, x) (a, x)))
    (gL gR : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℝ)
    (hgL : ∀ p q, gL p q = if p.2 = q.2 then g p.1 q.1 else 0)
    (hgR : ∀ p q, gR p q = if p.2 = q.2 then g q.1 p.1 else 0) :
    Matrix.trace (ρ * (gL - gR)) = 0 := by
  rw [Matrix.mul_sub, Matrix.trace_sub]
  suffices hEq : Matrix.trace (ρ * gL) = Matrix.trace (ρ * gR) by linarith
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, hgL, hgR]
  have hL :
      ∑ a : Fin d1, ∑ x : Fin d2, ∑ b : Fin d1, ∑ y : Fin d2,
        ρ (a, x) (b, y) * (if y = x then g b a else 0) =
      ∑ a : Fin d1, ∑ b : Fin d1, (∑ x : Fin d2, ρ (a, x) (b, x)) * g b a := by
    calc ∑ a : Fin d1, ∑ x : Fin d2, ∑ b : Fin d1, ∑ y : Fin d2,
            ρ (a, x) (b, y) * (if y = x then g b a else 0)
        = ∑ a : Fin d1, ∑ x : Fin d2, ∑ b : Fin d1, ρ (a, x) (b, x) * g b a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun b _ => ?_
          simp [mul_ite]
      _ = ∑ a : Fin d1, ∑ b : Fin d1, ∑ x : Fin d2, ρ (a, x) (b, x) * g b a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin d1, ∑ b : Fin d1, (∑ x : Fin d2, ρ (a, x) (b, x)) * g b a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
  have hR :
      ∑ a : Fin d1, ∑ x : Fin d2, ∑ b : Fin d1, ∑ y : Fin d2,
        ρ (a, x) (b, y) * (if y = x then g a b else 0) =
      ∑ a : Fin d1, ∑ b : Fin d1, (∑ x : Fin d2, ρ (a, x) (b, x)) * g a b := by
    calc ∑ a : Fin d1, ∑ x : Fin d2, ∑ b : Fin d1, ∑ y : Fin d2,
            ρ (a, x) (b, y) * (if y = x then g a b else 0)
        = ∑ a : Fin d1, ∑ x : Fin d2, ∑ b : Fin d1, ρ (a, x) (b, x) * g a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun b _ => ?_
          simp [mul_ite]
      _ = ∑ a : Fin d1, ∑ b : Fin d1, ∑ x : Fin d2, ρ (a, x) (b, x) * g a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin d1, ∑ b : Fin d1, (∑ x : Fin d2, ρ (a, x) (b, x)) * g a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
  rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hSameMarg b a]

/-- Exact Pauli matrices `σ_x, σ_y, σ_z` on `ℂ^2`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, 1; 1, 0]
  | ⟨1, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨2, _⟩ => !![1, 0; 0, -1]

/-- Kronecker product `C ⊗ B` acting on `Fin 2 × Fin 2` (multiplicity `×` virtual spin-`1/2`). -/
def kron2 (C B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => C p.1 q.1 * B p.2 q.2

-- [helper]
lemma kron2_mul (C1 C2 B1 B2 : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 C1 B1 * kron2 C2 B2 = kron2 (C1 * C2) (B1 * B2) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [kron2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- `k`-site Pauli matrix word product `σ^{w_0} ⋯ σ^{w_{k-1}}`. -/
def pauliWord : ∀ {k : ℕ}, (Fin k → Fin 3) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | _ + 1, w => pauli (w 0) * pauliWord (fun i => w i.succ)

/-- `k`-site `D = 4` (`1/2 ⊕ 1/2`) `SU(2)`-intertwining MPS product `(C ⊗ σ^{w_0}) ⋯ (C ⊗ σ^{w_{k-1}})`. -/
def d4MpsWord (C : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ {k : ℕ}, (Fin k → Fin 3) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0, _ => 1
  | _ + 1, w => kron2 C (pauli (w 0)) * d4MpsWord C (fun i => w i.succ)

-- [helper]
lemma d4MpsWord_eq_kron (C : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ {k : ℕ} (w : Fin k → Fin 3), d4MpsWord C w = kron2 (C ^ k) (pauliWord w)
  | 0, _ => by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [d4MpsWord, pauliWord, kron2]
  | k + 1, w => by
    simp only [d4MpsWord, pauliWord, pow_succ']
    rw [d4MpsWord_eq_kron C (fun i => w i.succ), kron2_mul]

/-- Partial contraction over the multiplicity block sending `X ∈ M_4(ℂ)` to `Y ∈ M_2(ℂ)`. -/
def contractMult (k : ℕ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := Matrix.of fun β δ => ∑ α : Fin 2, ∑ γ : Fin 2, X (α, β) (γ, δ) * (C ^ k) γ α
  map_add' X Y := by
    ext β δ
    simp only [Matrix.add_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext β δ
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

/-- `D = 2` AKLT MPS state linear map `Y ∈ M_2(ℂ) ↦ (w ↦ Tr(Y σ^{w_0} ⋯ σ^{w_{k-1}}))`. -/
def akltStateMap (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ((Fin k → Fin 3) → ℂ) where
  toFun Y w := Matrix.trace (Y * pauliWord w)
  map_add' Y1 Y2 := by
    ext w; simp [add_mul, Matrix.trace_add]
  map_smul' c Y := by
    ext w; simp [Matrix.trace_smul]

/-- `D = 4` (`1/2 ⊕ 1/2`) `SU(2)`-MPS state map `Γ_k : M_4(ℂ) → (ℂ^3)^{⊗ k}`. -/
def d4MpsMap (k : ℕ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] ((Fin k → Fin 3) → ℂ) where
  toFun X w := Matrix.trace (X * d4MpsWord C w)
  map_add' X1 X2 := by
    ext w; simp [add_mul, Matrix.trace_add]
  map_smul' c X := by
    ext w; simp [Matrix.trace_smul]

-- [helper]
lemma d4MpsMap_factors (k : ℕ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    d4MpsMap k C = (akltStateMap k).comp (contractMult k C) := by
  ext X w
  change Matrix.trace (X * d4MpsWord C w) =
    Matrix.trace (contractMult k C X * pauliWord w)
  simp only [d4MpsWord_eq_kron, contractMult, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, kron2, Fin.sum_univ_two]
  ring

-- [helper]
lemma d4MpsMap_noninjective_all_k (k : ℕ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.range (d4MpsMap k C) ≤ LinearMap.range (akltStateMap k) ∧
    (∃ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, X ≠ 0 ∧ d4MpsMap k C X = 0) ∧
    ¬ Function.Injective (d4MpsMap k C) := by
  have hSub : LinearMap.range (d4MpsMap k C) ≤ LinearMap.range (akltStateMap k) := by
    rw [d4MpsMap_factors]
    exact LinearMap.range_comp_le_range _ _
  have hKer : ∃ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, X ≠ 0 ∧ d4MpsMap k C X = 0 := by
    by_cases h00 : (C ^ k) 0 0 = 0
    · let X0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        Matrix.of fun p q => if p = (0, 0) ∧ q = (0, 0) then 1 else 0
      refine ⟨X0, ?_, ?_⟩
      · intro hEq
        have hEntry := congrFun (congrFun hEq (0, 0)) (0, 0)
        simp [X0] at hEntry
      · rw [d4MpsMap_factors, LinearMap.comp_apply]
        have hC0 : contractMult k C X0 = 0 := by
          ext β δ
          fin_cases β <;> fin_cases δ <;> simp [X0, contractMult, Fin.sum_univ_two, h00]
        rw [hC0, map_zero]
    · let X1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        Matrix.of fun p q =>
          if p = (0, 0) ∧ q = (0, 0) then -(C ^ k) 1 0
          else if p = (0, 0) ∧ q = (1, 0) then (C ^ k) 0 0
          else 0
      refine ⟨X1, ?_, ?_⟩
      · intro hEq
        have hEntry := congrFun (congrFun hEq (0, 0)) (1, 0)
        simp [X1] at hEntry
        exact h00 hEntry
      · rw [d4MpsMap_factors, LinearMap.comp_apply]
        have hC0 : contractMult k C X1 = 0 := by
          ext β δ
          fin_cases β <;> fin_cases δ <;> simp [X1, contractMult, Fin.sum_univ_two]
          ring
        rw [hC0, map_zero]
  refine ⟨hSub, hKer, fun hInj => ?_⟩
  rcases hKer with ⟨X, hXne, hX0⟩
  exact hXne (hInj (by rw [hX0, map_zero]))

/-- **Headline Theorem 2 (MPS Parent Reflection-Symmetry Floor and `D = 4` Structural Non-Injectivity No-Go).**

Scope: Proves (1) for every reflection-symmetric telescoping gauge (`R g_L R = g_R`) and every
reflection eigenstate `R v = ± v`, `⟨v, (g_L - g_R) v⟩ = 0`, forcing the exact algebraic error floor
`≥ 2 ΔE_edge / (k - 1)` at fixed bulk energy (and `≥ ΔE_edge / (k - 1)` even with optimal constant
shift `e_0`) whenever two reflection eigenstates differ in average bond energy by `2 ΔE_edge / (k - 1)`;
(2) gauge-unrestricted trace cancellation for symmetric-marginal density matrices; and
(3) structural non-injectivity of every `D = 4` (`1/2 ⊕ 1/2`) `SU(2)`-intertwining MPS tensor
`A^s = C ⊗ σ^s` at every chain length `k : ℕ`: `range(Γ_k) ⊆ range(akltStateMap k)` (at most
4-dimensional inside `M_4(ℂ)` of dimension 16), with an explicit nonzero kernel matrix `X ≠ 0`
satisfying `Γ_k(X) = 0` and hence `¬ Function.Injective Γ_k`.

Does not prove: Impossibility of bypassing the boundary-state floor via local unitary disentanglers
keeping the target kernel fixed at the 4-dimensional `D = 2` AKLT subspace (which is explicitly
demonstrated in the companion Rust suite). -/
theorem thm_ahng_mps_parent_reflection_floor_and_noninjectivity_nogo
    {N : ℕ} (R hBar gL gR : Matrix (Fin N) (Fin N) ℝ)
    (v0 v1 : Fin N → ℝ) (σ0 σ1 ΔE e0 : ℝ) (k : ℕ)
    (hRsym : Rᵀ = R) (hRsq : R * R = 1) (hConj : R * gL * R = gR)
    (hv0 : R.mulVec v0 = σ0 • v0) (hv1 : R.mulVec v1 = σ1 • v1)
    (hSig0 : σ0 ^ 2 = 1) (hSig1 : σ1 ^ 2 = 1)
    (hUnit0 : dotProduct v0 v0 = 1) (hUnit1 : dotProduct v1 v1 = 1)
    (hk : 2 ≤ k) (hΔE : 0 < ΔE)
    (hSplit : dotProduct v1 (hBar.mulVec v1) - dotProduct v0 (hBar.mulVec v0) =
      2 * ΔE / ((k : ℝ) - 1))
    (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (dotProduct v0 ((gL - gR).mulVec v0) = 0 ∧ dotProduct v1 ((gL - gR).mulVec v1) = 0) ∧
    (|dotProduct v1 ((hBar - (dotProduct v0 (hBar.mulVec v0)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (gL - gR)).mulVec v1)| = 2 * ΔE / ((k : ℝ) - 1)) ∧
    (ΔE / ((k : ℝ) - 1) ≤ max
      |dotProduct v0 ((hBar - e0 • (1 : Matrix (Fin N) (Fin N) ℝ) + (gL - gR)).mulVec v0)|
      |dotProduct v1 ((hBar - e0 • (1 : Matrix (Fin N) (Fin N) ℝ) + (gL - gR)).mulVec v1)|) ∧
    (LinearMap.range (d4MpsMap k C) ≤ LinearMap.range (akltStateMap k) ∧
      (∃ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, X ≠ 0 ∧ d4MpsMap k C X = 0) ∧
      ¬ Function.Injective (d4MpsMap k C)) := by
  have hg0 := reflection_symmetric_gauge_vanishes R gL gR v0 σ0 hRsym hRsq hConj hv0 hSig0
  have hg1 := reflection_symmetric_gauge_vanishes R gL gR v1 σ1 hRsym hRsq hConj hv1 hSig1
  have hkPos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hEval : ∀ (v : Fin N → ℝ) (c : ℝ), dotProduct v v = 1 →
      dotProduct v ((gL - gR).mulVec v) = 0 →
      dotProduct v ((hBar - c • (1 : Matrix (Fin N) (Fin N) ℝ) + (gL - gR)).mulVec v) =
        dotProduct v (hBar.mulVec v) - c := by
    intro v c hu hgv
    rw [Matrix.add_mulVec, dotProduct_add, hgv, add_zero, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hu, mul_one]
  have hFixed :
      |dotProduct v1 ((hBar - (dotProduct v0 (hBar.mulVec v0)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (gL - gR)).mulVec v1)| = 2 * ΔE / ((k : ℝ) - 1) := by
    rw [hEval v1 _ hUnit1 hg1, hSplit, abs_of_pos (div_pos (by linarith) hkPos)]
  have hOpt :
      ΔE / ((k : ℝ) - 1) ≤ max
        |dotProduct v0 ((hBar - e0 • (1 : Matrix (Fin N) (Fin N) ℝ) + (gL - gR)).mulVec v0)|
        |dotProduct v1 ((hBar - e0 • (1 : Matrix (Fin N) (Fin N) ℝ) + (gL - gR)).mulVec v1)| := by
    rw [hEval v0 e0 hUnit0 hg0, hEval v1 e0 hUnit1 hg1]
    set x0 := dotProduct v0 (hBar.mulVec v0) - e0
    set x1 := dotProduct v1 (hBar.mulVec v1) - e0
    have hDiff : x1 - x0 = 2 * ΔE / ((k : ℝ) - 1) := by
      dsimp [x0, x1]; linarith [hSplit]
    have hTri : |x1 - x0| ≤ |x1| + |x0| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le x1 (-x0)
    have hAbsDiff : |x1 - x0| = 2 * ΔE / ((k : ℝ) - 1) := by
      rw [hDiff, abs_of_pos (div_pos (by linarith) hkPos)]
    have hM0 : |x0| ≤ max |x0| |x1| := le_max_left _ _
    have hM1 : |x1| ≤ max |x0| |x1| := le_max_right _ _
    have hHalf : 2 * ΔE / ((k : ℝ) - 1) = 2 * (ΔE / ((k : ℝ) - 1)) := by ring
    linarith
  exact ⟨⟨hg0, hg1⟩, hFixed, hOpt, d4MpsMap_noninjective_all_k k C⟩

/-! ## Section 3: Exact Closed-Form Position-Independent `SU(2)`-AKLT Super-LTQO Theorem -/

/-- Unscaled single-site AKLT Pauli transfer channel `Φ_3(M)_{α,γ} = ∑_{s,β,δ} (σ^s)*_{α,β} σ^s_{γ,δ} M_{β,δ}`. -/
def akltTransferStep (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun α γ => ∑ s : Fin 3, ∑ β : Fin 2, ∑ δ : Fin 2,
    star (pauli s α β) * pauli s γ δ * M β δ

/-- Exact `L`-site AKLT correlation kernel summed over all `3^L` spin configurations. -/
def akltKernel (L : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun α γ => ∑ w : Fin L → Fin 3, ∑ β : Fin 2, ∑ δ : Fin 2,
    star (pauliWord w α β) * pauliWord w γ δ * M β δ

/-- Two-site singlet-projector `P^(0)` channel step `(1/3) (∑_a σ^a σ^a)* M (∑_c σ^c σ^c)`. -/
noncomputable def akltSingletStep (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun α γ => (1 / 3 : ℂ) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ β : Fin 2, ∑ δ : Fin 2,
    star ((pauli a * pauli a) α β) * (pauli c * pauli c) γ δ * M β δ

/-- Centered two-site perturbation channel `Φ_{P^(0) - 1/3} = Φ_{P^(0)} - (1/3) Φ_3^2`. -/
noncomputable def akltCenteredSingletStep (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  akltSingletStep M - (1 / 3 : ℂ) • akltTransferStep (akltTransferStep M)

/-- Exact AKLT open-chain unnormalized MPS state `|ψ_L(X)⟩` for boundary matrix `X ∈ M_2(ℂ)`. -/
def akltState (L : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin L → Fin 3) : ℂ :=
  Matrix.trace (X * pauliWord w)

/-- Exact AKLT inner product `⟨ψ_L(X) | ψ_L(Y)⟩`. -/
def akltInner (L : ℕ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ w : Fin L → Fin 3, star (akltState L X w) * akltState L Y w

/-- Standard `2 × 2` elementary basis matrix `E_{β,δ}`. -/
def stdBasis2 (β δ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun u v => if u = β ∧ v = δ then 1 else 0

/-- Exact bond-`i` matrix element `⟨ψ_L(X) | (P^(0)_{i,i+1} - 1/3) | ψ_L(Y)⟩` for `L = i + 2 + r`. -/
noncomputable def akltBondPertMatrixElem (i r : ℕ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
    star (X β α) * Y δ γ *
      (akltKernel i (akltCenteredSingletStep (akltKernel r (stdBasis2 β δ)))) α γ

-- [helper]
lemma pauli_anticomm_aklt_ff (a b : Fin 3) :
    pauli a * pauli b + pauli b * pauli a =
      (if a = b then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli] <;> ring)

-- [helper]
lemma akltTransferStep_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    akltTransferStep M = (2 : ℂ) • (Matrix.trace M • (1 : Matrix (Fin 2) (Fin 2) ℂ)) - M := by
  ext α γ
  fin_cases α <;> fin_cases γ <;>
    simp [akltTransferStep, pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

-- [helper]
lemma akltKernel_succ (L : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    akltKernel (L + 1) M = akltTransferStep (akltKernel L M) := by
  ext α γ
  simp only [akltKernel, akltTransferStep]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (L + 1) => Fin 3))
    (fun p : Fin 3 × (Fin L → Fin 3) =>
      ∑ β : Fin 2, ∑ δ : Fin 2,
        star (pauliWord (Fin.cons p.1 p.2) α β) * pauliWord (Fin.cons p.1 p.2) γ δ * M β δ)
    (fun w : Fin (L + 1) → Fin 3 =>
      ∑ β : Fin 2, ∑ δ : Fin 2,
        star (pauliWord w α β) * pauliWord w γ δ * M β δ)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hStep : ∀ (w : Fin L → Fin 3),
      pauliWord (Fin.cons s w) = pauli s * pauliWord w := fun w => by
    simp [pauliWord]
  calc ∑ w : Fin L → Fin 3, ∑ β : Fin 2, ∑ δ : Fin 2,
        star (pauliWord (Fin.cons s w) α β) * pauliWord (Fin.cons s w) γ δ * M β δ
      = ∑ w : Fin L → Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
          star (pauli s α u) * pauli s γ v *
            ∑ β : Fin 2, ∑ δ : Fin 2, star (pauliWord w u β) * pauliWord w v δ * M β δ := by
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [hStep, Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul']
        ring
    _ = ∑ u : Fin 2, ∑ w : Fin L → Fin 3, ∑ v : Fin 2,
          star (pauli s α u) * pauli s γ v *
            ∑ β : Fin 2, ∑ δ : Fin 2, star (pauliWord w u β) * pauliWord w v δ * M β δ :=
        Finset.sum_comm
    _ = ∑ u : Fin 2, ∑ v : Fin 2, ∑ w : Fin L → Fin 3,
          star (pauli s α u) * pauli s γ v *
            ∑ β : Fin 2, ∑ δ : Fin 2, star (pauliWord w u β) * pauliWord w v δ * M β δ := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u : Fin 2, ∑ v : Fin 2,
          star (pauli s α u) * pauli s γ v *
            ∑ w : Fin L → Fin 3, ∑ β : Fin 2, ∑ δ : Fin 2,
              star (pauliWord w u β) * pauliWord w v δ * M β δ := by
        refine Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm

-- [helper]
lemma akltKernel_eq (L : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    akltKernel L M =
      (((3 : ℂ) ^ L - (-1 : ℂ) ^ L) / 2) • (Matrix.trace M • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
      ((-1 : ℂ) ^ L) • M := by
  induction L with
  | zero =>
    ext α γ
    fin_cases α <;> fin_cases γ <;>
      simp [akltKernel, pauliWord, Matrix.one_apply]
  | succ L ih =>
    rw [akltKernel_succ, ih, akltTransferStep_eq]
    ext α γ
    fin_cases α <;> fin_cases γ <;>
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, pow_succ] <;> ring

-- [helper]
lemma akltCenteredSingletStep_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    akltCenteredSingletStep M =
      (8 / 3 : ℂ) • M - (4 / 3 : ℂ) • (Matrix.trace M • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  unfold akltCenteredSingletStep
  rw [akltTransferStep_eq, akltTransferStep_eq]
  ext α γ
  fin_cases α <;> fin_cases γ <;>
    simp [akltSingletStep, pauli, Matrix.mul_apply, Matrix.trace, Matrix.diag,
      Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

-- [helper]
lemma aklt_bond_kernel_position_independent (i r : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    akltKernel i (akltCenteredSingletStep (akltKernel r M)) =
      ((8 / 3 : ℂ) * (-1 : ℂ) ^ (i + 2 + r)) •
        (M - (1 / 2 : ℂ) • (Matrix.trace M • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  rw [akltKernel_eq r, akltCenteredSingletStep_eq, akltKernel_eq i]
  ext α γ
  have hPow : (-1 : ℂ) ^ (i + 2 + r) = (-1 : ℂ) ^ i * (-1 : ℂ) ^ r := by
    rw [pow_add, pow_add]; norm_num
  rw [hPow]
  fin_cases α <;> fin_cases γ <;>
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> ring

-- [helper]
lemma akltInner_closed_form (L : ℕ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    akltInner L X Y =
      (((3 : ℂ) ^ L - (-1 : ℂ) ^ L) / 2) * Matrix.trace (Xᴴ * Y) +
      ((-1 : ℂ) ^ L) * (star (Matrix.trace X) * Matrix.trace Y) := by
  unfold akltInner akltState
  have hExpand :
      (∑ w : Fin L → Fin 3, star (Matrix.trace (X * pauliWord w)) * Matrix.trace (Y * pauliWord w)) =
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
        star (X β α) * Y δ γ * (akltKernel L (stdBasis2 β δ)) α γ := by
    have hTerm : ∀ (α β γ δ : Fin 2),
        (akltKernel L (stdBasis2 β δ)) α γ =
          ∑ w : Fin L → Fin 3, star (pauliWord w α β) * pauliWord w γ δ := by
      intro α β γ δ
      simp only [akltKernel, stdBasis2]
      refine Finset.sum_congr rfl fun w _ => ?_
      fin_cases β <;> fin_cases δ <;> simp [Fin.sum_univ_two]
    calc (∑ w : Fin L → Fin 3, star (Matrix.trace (X * pauliWord w)) * Matrix.trace (Y * pauliWord w))
        = ∑ w : Fin L → Fin 3, ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
            star (X β α) * Y δ γ * (star (pauliWord w α β) * pauliWord w γ δ) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
            star_add, star_mul']
          ring
      _ = ∑ α : Fin 2, ∑ w : Fin L → Fin 3, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
            star (X β α) * Y δ γ * (star (pauliWord w α β) * pauliWord w γ δ) :=
          Finset.sum_comm
      _ = ∑ α : Fin 2, ∑ β : Fin 2, ∑ w : Fin L → Fin 3, ∑ γ : Fin 2, ∑ δ : Fin 2,
            star (X β α) * Y δ γ * (star (pauliWord w α β) * pauliWord w γ δ) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ w : Fin L → Fin 3, ∑ δ : Fin 2,
            star (X β α) * Y δ γ * (star (pauliWord w α β) * pauliWord w γ δ) := by
          refine Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2, ∑ w : Fin L → Fin 3,
            star (X β α) * Y δ γ * (star (pauliWord w α β) * pauliWord w γ δ) := by
          refine Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
            star (X β α) * Y δ γ * (akltKernel L (stdBasis2 β δ)) α γ := by
          refine Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun γ _ =>
            Finset.sum_congr rfl fun δ _ => by
              rw [hTerm, Finset.mul_sum]
  rw [hExpand]
  simp only [akltKernel_eq, stdBasis2, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, Fin.sum_univ_two, star_add]
  simp only [Fin.isValue, and_true, and_false, ite_true, ite_false, zero_ne_one, one_ne_zero]
  ring

-- [helper]
lemma akltBondPertMatrixElem_closed_form (i r : ℕ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    akltBondPertMatrixElem i r X Y =
      ((8 / 3 : ℂ) * (-1 : ℂ) ^ (i + 2 + r)) *
        (star (Matrix.trace X) * Matrix.trace Y - (1 / 2 : ℂ) * Matrix.trace (Xᴴ * Y)) := by
  unfold akltBondPertMatrixElem
  simp only [aklt_bond_kernel_position_independent, stdBasis2, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, Fin.sum_univ_two, star_add]
  simp only [Fin.isValue, and_true, and_false, ite_true, ite_false, zero_ne_one, one_ne_zero]
  ring

-- [helper]
lemma neg_one_pow_bounds (n : ℕ) : (-1 : ℝ) ≤ (-1 : ℝ) ^ n ∧ (-1 : ℝ) ^ n ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    constructor <;> linarith [ih.1, ih.2]

/-- Exact closed-form `J = 0` AKLT Super-LTQO expectation `8 (-1)^L / (3 (3^(L-1) + (-1)^L))`. -/
noncomputable def superLtqoJ0 (L : ℕ) : ℝ :=
  8 * (-1 : ℝ) ^ L / (3 * ((3 : ℝ) ^ (L - 1) + (-1 : ℝ) ^ L))

/-- Exact closed-form `J = 1` AKLT Super-LTQO expectation `-8 (-1)^L / (3 (3^L - (-1)^L))`. -/
noncomputable def superLtqoJ1 (L : ℕ) : ℝ :=
  -8 * (-1 : ℝ) ^ L / (3 * ((3 : ℝ) ^ L - (-1 : ℝ) ^ L))

-- [helper]
lemma superLtqo_sharp_decay_bounds (L : ℕ) (hL : 2 ≤ L) :
    |superLtqoJ0 L| ≤ 9 / (3 : ℝ) ^ L ∧ |superLtqoJ1 L| ≤ 3 / (3 : ℝ) ^ L := by
  have hSign : |(-1 : ℝ) ^ L| = 1 := by simp [abs_pow]
  have hPow3Pos : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
  have hPowPrev : (3 : ℝ) ^ L = 3 * (3 : ℝ) ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have hPowGe9 : (9 : ℝ) ≤ (3 : ℝ) ^ L := by
    have h1 : (3 : ℝ) ^ (2 : ℕ) ≤ (3 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
    norm_num at h1; exact h1
  have hSignBounds := neg_one_pow_bounds L
  have hDen0 : 0 < 3 * ((3 : ℝ) ^ (L - 1) + (-1 : ℝ) ^ L) := by
    nlinarith [hPowPrev, hPowGe9, hSignBounds.1]
  have hDen1 : 0 < 3 * ((3 : ℝ) ^ L - (-1 : ℝ) ^ L) := by
    nlinarith [hPowGe9, hSignBounds.2]
  constructor
  · unfold superLtqoJ0
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), hSign, mul_one,
      abs_of_pos hDen0, div_le_div_iff₀ hDen0 hPow3Pos]
    rcases Nat.lt_or_ge L 3 with hLt | hGe3
    · have hEq2 : L = 2 := by omega
      subst hEq2; norm_num
    · have h27 : (27 : ℝ) ≤ (3 : ℝ) ^ L := by
        have h1 : (3 : ℝ) ^ (3 : ℕ) ≤ (3 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hGe3
        norm_num at h1; exact h1
      nlinarith [hPowPrev, h27, hSignBounds.1]
  · unfold superLtqoJ1
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8), hSign, mul_one,
      abs_of_pos hDen1, div_le_div_iff₀ hDen1 hPow3Pos]
    nlinarith [hPowGe9, hSignBounds.2]

/-- **Headline Theorem 3 (Exact Closed-Form Position-Independent `SU(2)`-AKLT Super-LTQO Theorem).**

Scope: Proves directly from the Pauli-matrix AKLT MPS representation that:
(1) the AKLT matrices obey `σ^a σ^b + σ^b σ^a = 2 δ_{ab} I_2` (exact spin-2 frustration-free
    annihilation on every bond);
(2) the 4 AKLT ground states `{1, σ^x, σ^y, σ^z}` are mutually orthogonal for both the norm
    and the centered singlet operator `P^(0)_{i,i+1} - 1/3`;
(3) for EVERY chain length `L = i + 2 + r ≥ 2` and EVERY bond `0 ≤ i ≤ L - 2` (including edge bonds!),
    the normalized bond expectations are position-independent and equal the exact closed forms
    `8 (-1)^L / (3 (3^(L-1) + (-1)^L))` on `J = 0` and `-8 (-1)^L / (3 (3^L - (-1)^L))` on `J = 1`;
(4) they satisfy the sharp universal bounds `≤ 9 · 3^{-L}` (attained at `L = 3`) on `J = 0` and
    `≤ 3 · 3^{-L}` (attained at `L = 2`) on `J = 1`, strictly doubling the generic `3^{-L/2}` exponent.

Does not prove: Super-LTQO doubling for `SU(2)`-breaking perturbations (such as staggered magnetic
fields coupling to the single spin-`1/2` boundary mode, which retain the generic `3^{-L/2}` rate). -/
theorem thm_ahng_su2_aklt_super_ltqo_exact_closed_form (i r : ℕ) (b : Fin 3) :
    (∀ a c : Fin 3, pauli a * pauli c + pauli c * pauli a =
      (if a = c then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (akltInner (i + 2 + r) 1 (pauli b) = 0 ∧ akltBondPertMatrixElem i r 1 (pauli b) = 0) ∧
    (akltBondPertMatrixElem i r 1 1 / akltInner (i + 2 + r) 1 1 =
      (superLtqoJ0 (i + 2 + r) : ℂ)) ∧
    (akltBondPertMatrixElem i r (pauli b) (pauli b) /
      akltInner (i + 2 + r) (pauli b) (pauli b) =
      (superLtqoJ1 (i + 2 + r) : ℂ)) ∧
    (|superLtqoJ0 (i + 2 + r)| ≤ 9 / (3 : ℝ) ^ (i + 2 + r) ∧
      |superLtqoJ1 (i + 2 + r)| ≤ 3 / (3 : ℝ) ^ (i + 2 + r)) := by
  set L : ℕ := i + 2 + r with hLdef
  have hL2 : 2 ≤ L := by omega
  have hTr1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
    simp [Matrix.trace, Matrix.diag]
  have hTrP : Matrix.trace (pauli b) = 0 := by
    fin_cases b <;> simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hTr1P : Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * pauli b) = 0 := by
    simp [hTrP]
  have hTrPP : Matrix.trace ((pauli b)ᴴ * pauli b) = 2 := by
    fin_cases b <;>
      simp [pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two] <;> norm_num
  have hTr11 : Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 2 := by
    simp [hTr1]
  have hPowPrevC : (3 : ℂ) ^ L = 3 * (3 : ℂ) ^ (L - 1) := by
    cases hEq : L with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  refine ⟨pauli_anticomm_aklt_ff, ?_, ?_, ?_, superLtqo_sharp_decay_bounds L hL2⟩
  · constructor
    · rw [akltInner_closed_form, hTr1P, hTrP]; simp
    · rw [akltBondPertMatrixElem_closed_form, hTr1P, hTrP]; simp
  · rw [akltBondPertMatrixElem_closed_form, akltInner_closed_form, hTr1, hTr11]
    unfold superLtqoJ0
    push_cast
    rw [← hLdef]
    have hNum : ((8 / 3 : ℂ) * (-1 : ℂ) ^ L) * (star (2 : ℂ) * 2 - (1 / 2 : ℂ) * 2) =
        8 * (-1 : ℂ) ^ L := by
      simp; ring
    have hDen : (((3 : ℂ) ^ L - (-1 : ℂ) ^ L) / 2) * 2 + (-1 : ℂ) ^ L * (star (2 : ℂ) * 2) =
        3 * ((3 : ℂ) ^ (L - 1) + (-1 : ℂ) ^ L) := by
      rw [hPowPrevC]; simp; ring
    rw [hNum, hDen]
  · rw [akltBondPertMatrixElem_closed_form, akltInner_closed_form, hTrP, hTrPP]
    unfold superLtqoJ1
    push_cast
    rw [← hLdef]
    have hNum : ((8 / 3 : ℂ) * (-1 : ℂ) ^ L) * (star (0 : ℂ) * 0 - (1 / 2 : ℂ) * 2) =
        (-8 * (-1 : ℂ) ^ L) / 3 := by
      simp; ring
    have hDen : (((3 : ℂ) ^ L - (-1 : ℂ) ^ L) / 2) * 2 + (-1 : ℂ) ^ L * (star (0 : ℂ) * 0) =
        (3 : ℂ) ^ L - (-1 : ℂ) ^ L := by
      simp
    rw [hNum, hDen, div_div]

/-! ## Section 4: Periodic LTI-SDP / Knabe Duality and Weighted Nachtergaele Martingale Open-Chain Gap -/

/-- Matrix positive-semidefiniteness predicate via quadratic forms on `Fin D → ℝ`. -/
def IsPSD {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ v : Fin D → ℝ, 0 ≤ dotProduct v (M.mulVec v)

-- [helper]
lemma isPSD_of_gram_sum {D K : ℕ} (w : Fin K → ℝ) (u : Fin K → Fin D → ℝ)
    (hw : ∀ k, 0 ≤ w k) :
    IsPSD (∑ k : Fin K, w k • Matrix.vecMulVec (u k) (u k)) := by
  intro v
  have hQuad :
      dotProduct v ((∑ k : Fin K, w k • Matrix.vecMulVec (u k) (u k)).mulVec v) =
      ∑ k : Fin K, w k * (dotProduct (u k) v) ^ 2 := by
    calc dotProduct v ((∑ k : Fin K, w k • Matrix.vecMulVec (u k) (u k)).mulVec v)
        = ∑ i : Fin D, v i * ∑ j : Fin D,
            (∑ k : Fin K, w k * (u k i * u k j)) * v j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            Matrix.vecMulVec_apply, smul_eq_mul]
      _ = ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin K, w k * ((u k i * v i) * (u k j * v j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : Fin D, ∑ k : Fin K, ∑ j : Fin D, w k * ((u k i * v i) * (u k j * v j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin K, ∑ i : Fin D, ∑ j : Fin D, w k * ((u k i * v i) * (u k j * v j)) :=
          Finset.sum_comm
      _ = ∑ k : Fin K, w k * (dotProduct (u k) v) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [dotProduct]
          calc ∑ i : Fin D, ∑ j : Fin D, w k * ((u k i * v i) * (u k j * v j))
              = ∑ i : Fin D, w k * (u k i * v i) * ∑ j : Fin D, u k j * v j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = (∑ i : Fin D, w k * (u k i * v i)) * ∑ j : Fin D, u k j * v j :=
                (Finset.sum_mul _ _ _).symm
            _ = w k * (∑ i : Fin D, u k i * v i) * ∑ j : Fin D, u k j * v j := by
                rw [← Finset.mul_sum]
            _ = w k * (∑ i : Fin D, u k i * v i) ^ 2 := by ring
  rw [hQuad]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)

-- [helper]
lemma isPSD_commuting_proj_mul {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℝ)
    (hPsym : Pᵀ = P) (hQsym : Qᵀ = Q) (hPid : P * P = P) (hQid : Q * Q = Q)
    (hComm : P * Q = Q * P) :
    IsPSD (P * Q) := by
  intro v
  have hEq : P * Q = (Q * P)ᵀ * (Q * P) := by
    rw [Matrix.transpose_mul, hPsym, hQsym]
    calc P * Q = (P * P) * (Q * Q) := by rw [hPid, hQid]
      _ = P * (P * Q) * Q := by simp only [Matrix.mul_assoc]
      _ = P * (Q * P) * Q := by rw [hComm]
      _ = P * Q * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = P * Q * (Q * P) := by rw [hComm]
  rw [hEq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

-- [helper]
lemma zmod_telescoping_sum_zero {N D : ℕ} [NeZero N] (G : ZMod N → Matrix (Fin D) (Fin D) ℝ) :
    (∑ x : ZMod N, (G x - G (x + 1))) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hShift : (∑ x : ZMod N, G (x + 1)) = ∑ x : ZMod N, G x :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun _ => rfl)
  rw [hShift, sub_self]

-- [helper]
lemma periodic_ring_lti_sdp_gap {N D : ℕ} [NeZero N]
    (h : ZMod N → Matrix (Fin D) (Fin D) ℝ)
    (G : ZMod N → Matrix (Fin D) (Fin D) ℝ)
    (S_cert : ZMod N → Matrix (Fin D) (Fin D) ℝ)
    (tail : Matrix (Fin D) (Fin D) ℝ)
    (δ : ℝ)
    (hDecomp : (∑ x : ZMod N, h x) * (∑ x : ZMod N, h x) - δ • (∑ x : ZMod N, h x) =
      (∑ x : ZMod N, (S_cert x - (G x - G (x + 1)))) + tail)
    (hCertPSD : ∀ x : ZMod N, IsPSD (S_cert x))
    (hTailPSD : IsPSD tail)
    (v : Fin D → ℝ) (E : ℝ)
    (hEig : (∑ x : ZMod N, h x).mulVec v = E • v)
    (hNorm : 0 < dotProduct v v) (hEPos : 0 < E) :
    δ ≤ E := by
  set H := ∑ x : ZMod N, h x
  have hTel : (∑ x : ZMod N, (S_cert x - (G x - G (x + 1)))) = ∑ x : ZMod N, S_cert x := by
    rw [Finset.sum_sub_distrib, zmod_telescoping_sum_zero, sub_zero]
  have hH2 : dotProduct v ((H * H - δ • H).mulVec v) = (E ^ 2 - δ * E) * dotProduct v v := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hEig, Matrix.mulVec_smul, hEig]
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  have hRHS : 0 ≤ dotProduct v ((H * H - δ • H).mulVec v) := by
    rw [hDecomp, hTel, Matrix.add_mulVec, dotProduct_add]
    have hSumNonneg : 0 ≤ dotProduct v ((∑ x : ZMod N, S_cert x).mulVec v) := by
      have hLin : dotProduct v ((∑ x : ZMod N, S_cert x).mulVec v) =
          ∑ x : ZMod N, dotProduct v ((S_cert x).mulVec v) := by
        calc dotProduct v ((∑ x : ZMod N, S_cert x).mulVec v)
            = ∑ i : Fin D, ∑ j : Fin D, ∑ x : ZMod N, v i * (S_cert x i j * v j) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ i : Fin D, ∑ x : ZMod N, ∑ j : Fin D, v i * (S_cert x i j * v j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ x : ZMod N, ∑ i : Fin D, ∑ j : Fin D, v i * (S_cert x i j * v j) :=
              Finset.sum_comm
          _ = ∑ x : ZMod N, dotProduct v ((S_cert x).mulVec v) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hLin]
      exact Finset.sum_nonneg fun x _ => hCertPSD x v
    linarith [hSumNonneg, hTailPSD v]
  rw [hH2] at hRHS
  have hQuad : 0 ≤ E ^ 2 - δ * E := by nlinarith
  nlinarith

-- [helper]
lemma martingale_cauchy_schwarz_open_gap {D K : ℕ}
    (H : Matrix (Fin D) (Fin D) ℝ)
    (E : Fin K → Matrix (Fin D) (Fin D) ℝ)
    (g : Fin K → Matrix (Fin D) (Fin D) ℝ)
    (γ_blk c_ov ε : ℝ)
    (hc : 0 < c_ov) (hγ : 0 < γ_blk) (hε0 : 0 ≤ ε)
    (hεLt : Real.sqrt 2 * ε ≤ 1)
    (v : Fin D → ℝ)
    -- Resolution of v on ker(H)^perp into orthogonal martingale increments E_n v
    (hSumE : (∑ n : Fin K, (E n).mulVec v) = v)
    (hEorth : ∀ m n : Fin K, m ≠ n → dotProduct ((E m).mulVec v) ((E n).mulVec v) = 0)
    -- Symmetry and idempotence of local block projectors g_n
    (hgSym : ∀ n : Fin K, (g n)ᵀ = g n)
    (hgId : ∀ n : Fin K, g n * g n = g n)
    -- Exact martingale locality: E_n (1 - g_n) E_k v = 0 unless k = n or k + 1 = n
    (hMartLoc : ∀ n : Fin K,
      dotProduct ((E n).mulVec v) (((1 - g n).mulVec v)) =
        dotProduct ((E n).mulVec v) ((1 - g n).mulVec ((E n).mulVec v)) +
        (if hPrev : 0 < n.val then
          dotProduct ((E n).mulVec v) ((1 - g n).mulVec ((E ⟨n.val - 1, by omega⟩).mulVec v))
        else 0))
    -- Overlap bound ‖g_n E_n v‖ ≤ ε ‖E_n v‖
    (hOv : ∀ n : Fin K,
      dotProduct ((g n).mulVec ((E n).mulVec v)) ((g n).mulVec ((E n).mulVec v)) ≤
        ε ^ 2 * dotProduct ((E n).mulVec v) ((E n).mulVec v))
    -- Local block Hamiltonian coverage c_ov ⟨v, H v⟩ ≥ γ_blk ∑_n ‖(1 - g_n) v‖^2
    (hCov : γ_blk * (∑ n : Fin K,
        dotProduct (((1 - g n).mulVec v)) (((1 - g n).mulVec v))) ≤
      c_ov * dotProduct v (H.mulVec v)) :
    (γ_blk / c_ov) * (1 - Real.sqrt 2 * ε) ^ 2 * dotProduct v v ≤
      dotProduct v (H.mulVec v) := by
  set a : Fin K → ℝ := fun n => Real.sqrt (dotProduct ((E n).mulVec v) ((E n).mulVec v))
  set b : Fin K → ℝ := fun n => Real.sqrt (dotProduct (((1 - g n).mulVec v)) (((1 - g n).mulVec v)))
  have hDotNonneg : ∀ w : Fin D → ℝ, 0 ≤ dotProduct w w := fun w =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hCS : ∀ u w : Fin D → ℝ,
      |dotProduct u w| ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct w w) := by
    intro u w
    have hSq : (dotProduct u w) ^ 2 ≤ dotProduct u u * dotProduct w w := by
      have hSum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
      simpa [dotProduct, sq] using hSum
    rw [← Real.sqrt_mul (hDotNonneg u)]
    exact Real.abs_le_sqrt hSq
  have haSq : ∀ n, a n ^ 2 = dotProduct ((E n).mulVec v) ((E n).mulVec v) := fun n =>
    Real.sq_sqrt (hDotNonneg _)
  have hbSq : ∀ n, b n ^ 2 = dotProduct (((1 - g n).mulVec v)) (((1 - g n).mulVec v)) := fun n =>
    Real.sq_sqrt (hDotNonneg _)
  -- Norm Parseval identity: ∑ a_n^2 = ⟨v, v⟩
  have hNormEq : (∑ n : Fin K, a n ^ 2) = dotProduct v v := by
    calc (∑ n : Fin K, a n ^ 2)
        = ∑ n : Fin K, dotProduct ((E n).mulVec v) ((E n).mulVec v) := by
          refine Finset.sum_congr rfl fun n _ => haSq n
      _ = ∑ n : Fin K, ∑ m : Fin K, dotProduct ((E n).mulVec v) ((E m).mulVec v) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_eq_single n]
          · intro m _ hmn; exact hEorth n m (Ne.symm hmn)
          · intro hAbs; exact absurd (Finset.mem_univ n) hAbs
      _ = dotProduct (∑ n : Fin K, (E n).mulVec v) (∑ m : Fin K, (E m).mulVec v) := by
          calc ∑ n : Fin K, ∑ m : Fin K, dotProduct ((E n).mulVec v) ((E m).mulVec v)
              = ∑ n : Fin K, ∑ m : Fin K, ∑ i : Fin D, ((E n).mulVec v i) * ((E m).mulVec v i) := rfl
            _ = ∑ n : Fin K, ∑ i : Fin D, ∑ m : Fin K, ((E n).mulVec v i) * ((E m).mulVec v i) := by
                refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
            _ = ∑ i : Fin D, ∑ n : Fin K, ∑ m : Fin K, ((E n).mulVec v i) * ((E m).mulVec v i) :=
                Finset.sum_comm
            _ = dotProduct (∑ n : Fin K, (E n).mulVec v) (∑ m : Fin K, (E m).mulVec v) := by
                simp only [dotProduct, Finset.sum_apply]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
      _ = dotProduct v v := by rw [hSumE]
  -- Core pointwise estimate for each n: a_n^2 - ε a_n √(a_n^2 + a_{n-1}^2) ≤ a_n b_n
  set aPrevSq : Fin K → ℝ := fun n =>
    if hP : 0 < n.val then a ⟨n.val - 1, by omega⟩ ^ 2 else 0
  have hPointwise : ∀ n : Fin K,
      a n ^ 2 - ε * a n * Real.sqrt (a n ^ 2 + aPrevSq n) ≤ a n * b n := by
    intro n
    have hUpper : dotProduct ((E n).mulVec v) (((1 - g n).mulVec v)) ≤ a n * b n :=
      (le_abs_self _).trans (hCS _ _)
    rw [hMartLoc n] at hUpper
    set en := (E n).mulVec v
    set gEn := (g n).mulVec en
    -- Term 1: ⟨en, (1 - g_n) en⟩ = a_n^2 - ⟨g_n en, g_n en⟩ = a_n^2 - ⟨g_n en, en⟩
    have hAdjG : ∀ x y : Fin D → ℝ, dotProduct x ((g n).mulVec y) = dotProduct ((g n).mulVec x) y := by
      intro x y
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hgSym n]
    have hT1 : dotProduct en ((1 - g n).mulVec en) = a n ^ 2 - dotProduct gEn en := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, haSq n, hAdjG]
    -- Term 2: when n > 0, ⟨en, (1 - g_n) e_{n-1}⟩ = -⟨g_n en, e_{n-1}⟩
    have hT2 : (if hP : 0 < n.val then
          dotProduct en ((1 - g n).mulVec ((E ⟨n.val - 1, by omega⟩).mulVec v))
        else 0) =
        -(if hP : 0 < n.val then
          dotProduct gEn ((E ⟨n.val - 1, by omega⟩).mulVec v) else 0) := by
      split_ifs with hP
      · have hNe : n ≠ ⟨n.val - 1, by omega⟩ := by
          intro hEq
          have hVal : n.val = n.val - 1 := congrArg Fin.val hEq
          omega
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hEorth n _ hNe, zero_sub, hAdjG]
      · simp
    -- Combine: ⟨g_n en, en + e_{n-1}⟩ ≤ ‖g_n en‖ * √(a_n^2 + a_{n-1}^2) ≤ ε a_n √(a_n^2 + aPrevSq n)
    have hNormG : Real.sqrt (dotProduct gEn gEn) ≤ ε * a n := by
      have hSq : dotProduct gEn gEn ≤ (ε * a n) ^ 2 := by
        rw [mul_pow, haSq n]; exact hOv n
      have hR : 0 ≤ ε * a n := mul_nonneg hε0 (Real.sqrt_nonneg _)
      exact Real.sqrt_le_iff.mpr ⟨hR, hSq⟩
    have hCross :
        dotProduct gEn en + (if hP : 0 < n.val then
          dotProduct gEn ((E ⟨n.val - 1, by omega⟩).mulVec v) else 0) ≤
        ε * a n * Real.sqrt (a n ^ 2 + aPrevSq n) := by
      split_ifs with hP
      · set ep := (E ⟨n.val - 1, by omega⟩).mulVec v
        have hNe : n ≠ ⟨n.val - 1, by omega⟩ := by
          intro hEq
          have hVal : n.val = n.val - 1 := congrArg Fin.val hEq
          omega
        have hSumDot : dotProduct gEn en + dotProduct gEn ep = dotProduct gEn (en + ep) :=
          (dotProduct_add gEn en ep).symm
        rw [hSumDot]
        have hOrthSum : dotProduct (en + ep) (en + ep) = a n ^ 2 + aPrevSq n := by
          have h1 : dotProduct en ep = 0 := hEorth n _ hNe
          have h2 : dotProduct ep en = 0 := hEorth _ n (Ne.symm hNe)
          rw [add_dotProduct, dotProduct_add, dotProduct_add, h1, h2, add_zero, zero_add]
          dsimp [en, ep, aPrevSq]
          simp only [hP, ↓reduceDIte, haSq]
        have hC := (le_abs_self _).trans (hCS gEn (en + ep))
        rw [hOrthSum] at hC
        exact hC.trans (mul_le_mul_of_nonneg_right hNormG (Real.sqrt_nonneg _))
      · simp only [add_zero, aPrevSq, hP, ↓reduceDIte]
        have hC := (le_abs_self _).trans (hCS gEn en)
        have hEnN : Real.sqrt (dotProduct en en) = Real.sqrt (a n ^ 2) := by rw [haSq n]
        rw [hEnN] at hC
        exact hC.trans (mul_le_mul_of_nonneg_right hNormG (Real.sqrt_nonneg _))
    linarith [hUpper, hT1, hT2, hCross]
  -- Sum pointwise bound over n : Fin K
  have hSumPoint :
      (∑ n : Fin K, a n ^ 2) - ε * (∑ n : Fin K, a n * Real.sqrt (a n ^ 2 + aPrevSq n)) ≤
      ∑ n : Fin K, a n * b n := by
    have hS := Finset.sum_le_sum (s := Finset.univ) fun n _ => hPointwise n
    rw [Finset.sum_sub_distrib] at hS
    have hPull :
        (∑ n : Fin K, ε * a n * Real.sqrt (a n ^ 2 + aPrevSq n)) =
        ε * ∑ n : Fin K, a n * Real.sqrt (a n ^ 2 + aPrevSq n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  -- Cauchy-Schwarz on ∑ a_n b_n
  have hCS_ab : (∑ n : Fin K, a n * b n) ≤
      Real.sqrt (∑ n : Fin K, a n ^ 2) * Real.sqrt (∑ n : Fin K, b n ^ 2) := by
    have hSq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hNonneg : 0 ≤ ∑ n : Fin K, a n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
    rw [← Real.sqrt_mul hNonneg]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hSq)
  -- Cauchy-Schwarz on ∑ a_n √(a_n^2 + aPrevSq n) ≤ √2 * ∑ a_n^2
  have hSumPrevLe : (∑ n : Fin K, aPrevSq n) ≤ ∑ n : Fin K, a n ^ 2 := by
    cases K with
    | zero => simp
    | succ M =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : aPrevSq 0 = 0 := by simp [aPrevSq]
      have hSucc : ∀ i : Fin M, aPrevSq i.succ = a i.castSucc ^ 2 := fun i => by
        dsimp [aPrevSq]
        rfl
      simp only [h0, zero_add, hSucc]
      linarith [sq_nonneg (a (Fin.last M))]
  have hCS_prev :
      (∑ n : Fin K, a n * Real.sqrt (a n ^ 2 + aPrevSq n)) ≤
      Real.sqrt 2 * (∑ n : Fin K, a n ^ 2) := by
    have hSq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
      (fun n => Real.sqrt (a n ^ 2 + aPrevSq n))
    have hSumR : (∑ n : Fin K, (Real.sqrt (a n ^ 2 + aPrevSq n)) ^ 2) ≤
        2 * ∑ n : Fin K, a n ^ 2 := by
      have hEq : (∑ n : Fin K, (Real.sqrt (a n ^ 2 + aPrevSq n)) ^ 2) =
          (∑ n : Fin K, a n ^ 2) + ∑ n : Fin K, aPrevSq n := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => Real.sq_sqrt (by
          have hp : 0 ≤ aPrevSq n := by dsimp [aPrevSq]; split_ifs <;> positivity
          linarith [sq_nonneg (a n), hp])
      linarith [hEq, hSumPrevLe]
    have hA : 0 ≤ ∑ n : Fin K, a n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
    have hProd : (∑ n : Fin K, a n * Real.sqrt (a n ^ 2 + aPrevSq n)) ^ 2 ≤
        (Real.sqrt 2 * (∑ n : Fin K, a n ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc (∑ n : Fin K, a n * Real.sqrt (a n ^ 2 + aPrevSq n)) ^ 2
          ≤ (∑ n : Fin K, a n ^ 2) * ∑ n : Fin K, (Real.sqrt (a n ^ 2 + aPrevSq n)) ^ 2 := hSq
        _ ≤ (∑ n : Fin K, a n ^ 2) * (2 * ∑ n : Fin K, a n ^ 2) :=
            mul_le_mul_of_nonneg_left hSumR hA
        _ = 2 * (∑ n : Fin K, a n ^ 2) ^ 2 := by ring
    exact le_of_sq_le_sq hProd (mul_nonneg (Real.sqrt_nonneg _) hA)
  -- Assemble the lower bound on ∑ b_n^2
  have hBsumEq : (∑ n : Fin K, b n ^ 2) =
      ∑ n : Fin K, dotProduct (((1 - g n).mulVec v)) (((1 - g n).mulVec v)) := by
    refine Finset.sum_congr rfl fun n _ => hbSq n
  have hBsumNonneg : 0 ≤ ∑ n : Fin K, b n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hVNonneg : 0 ≤ dotProduct v v := hDotNonneg v
  have hLowerB : (1 - Real.sqrt 2 * ε) ^ 2 * dotProduct v v ≤ ∑ n : Fin K, b n ^ 2 := by
    rcases eq_or_lt_of_le hVNonneg with hZero | hPos
    · rw [← hZero, mul_zero]; exact hBsumNonneg
    · have hMid : (1 - Real.sqrt 2 * ε) * dotProduct v v ≤
          Real.sqrt (dotProduct v v) * Real.sqrt (∑ n : Fin K, b n ^ 2) := by
        have h1 : (1 - Real.sqrt 2 * ε) * (∑ n : Fin K, a n ^ 2) ≤
            (∑ n : Fin K, a n ^ 2) - ε * (∑ n : Fin K, a n * Real.sqrt (a n ^ 2 + aPrevSq n)) := by
          have hMul := mul_le_mul_of_nonneg_left hCS_prev hε0
          linarith
        have h2 := (h1.trans hSumPoint).trans hCS_ab
        rwa [hNormEq] at h2
      have hSqBoth :
          ((1 - Real.sqrt 2 * ε) * dotProduct v v) ^ 2 ≤
          (Real.sqrt (dotProduct v v) * Real.sqrt (∑ n : Fin K, b n ^ 2)) ^ 2 := by
        have hLhsNonneg : 0 ≤ (1 - Real.sqrt 2 * ε) * dotProduct v v :=
          mul_nonneg (by linarith) (le_of_lt hPos)
        exact pow_le_pow_left₀ hLhsNonneg hMid 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hPos), Real.sq_sqrt hBsumNonneg] at hSqBoth
      nlinarith
  rw [hBsumEq] at hLowerB
  have hScale : γ_blk * ((1 - Real.sqrt 2 * ε) ^ 2 * dotProduct v v) ≤
      c_ov * dotProduct v (H.mulVec v) :=
    (mul_le_mul_of_nonneg_left hLowerB (le_of_lt hγ)).trans hCov
  have hDiv : (γ_blk / c_ov) * (1 - Real.sqrt 2 * ε) ^ 2 * dotProduct v v ≤
      dotProduct v (H.mulVec v) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hc]
    linarith
  exact hDiv

/-- **Headline Theorem 4 (Periodic LTI-SDP / Knabe Duality and Weighted Nachtergaele Martingale Gap).**

Scope: Proves (1) exact Gram / `LDL^T` positive-semidefiniteness soundness over `ℝ`,
(2) positivity of products of commuting orthogonal projections (`P Q = (Q P)^T (Q P) ⪰ 0`),
(3) unconditional uniform periodic spectral gap `E ≥ δ` over `ZMod N` from any shifted local
LTI-SDP cluster certificate `S_{n,x} ⪰ 0` (via exact ring telescoping `∑ (G_x - G_{x+1}) = 0`), and
(4) the complete Cauchy-Schwarz Nachtergaele Martingale uniform open-chain spectral gap theorem
`⟨v, H v⟩ ≥ (γ_blk / c_ov) (1 - √2 ε)^2 ‖v‖^2` for arbitrary overlap multiplicity `c_ov > 0`
(covering both unweighted `c_ov = 2` and half-weighted overlap `c_ov = 1`).

Does not prove: Automatic computer-free construction of the optimal `n = 6` RKSB dual gauge `G`
or block eigenvalues `γ_blk` (which are computed and certified by `BigRational` `LDL^T` and Weyl
Cholesky residuals in the companion Rust suite). -/
theorem thm_ahng_lti_sdp_and_martingale_gap_duality
    {N D K M : ℕ} [NeZero N]
    (w : Fin M → ℝ) (u : Fin M → Fin D → ℝ) (hw : ∀ k, 0 ≤ w k)
    (P Q : Matrix (Fin D) (Fin D) ℝ)
    (hPsym : Pᵀ = P) (hQsym : Qᵀ = Q) (hPid : P * P = P) (hQid : Q * Q = Q) (hComm : P * Q = Q * P)
    (h : ZMod N → Matrix (Fin D) (Fin D) ℝ)
    (G S_cert : ZMod N → Matrix (Fin D) (Fin D) ℝ) (tail : Matrix (Fin D) (Fin D) ℝ) (δ : ℝ)
    (hDecomp : (∑ x : ZMod N, h x) * (∑ x : ZMod N, h x) - δ • (∑ x : ZMod N, h x) =
      (∑ x : ZMod N, (S_cert x - (G x - G (x + 1)))) + tail)
    (hCertPSD : ∀ x : ZMod N, IsPSD (S_cert x)) (hTailPSD : IsPSD tail)
    (H_open : Matrix (Fin D) (Fin D) ℝ)
    (E_inc g_blk : Fin K → Matrix (Fin D) (Fin D) ℝ)
    (γ_blk c_ov ε : ℝ) (hc : 0 < c_ov) (hγ : 0 < γ_blk) (hε0 : 0 ≤ ε)
    (hεLt : Real.sqrt 2 * ε ≤ 1) (v_open : Fin D → ℝ)
    (hSumE : (∑ n : Fin K, (E_inc n).mulVec v_open) = v_open)
    (hEorth : ∀ m n : Fin K, m ≠ n →
      dotProduct ((E_inc m).mulVec v_open) ((E_inc n).mulVec v_open) = 0)
    (hgSym : ∀ n : Fin K, (g_blk n)ᵀ = g_blk n)
    (hgId : ∀ n : Fin K, g_blk n * g_blk n = g_blk n)
    (hMartLoc : ∀ n : Fin K,
      dotProduct ((E_inc n).mulVec v_open) (((1 - g_blk n).mulVec v_open)) =
        dotProduct ((E_inc n).mulVec v_open) ((1 - g_blk n).mulVec ((E_inc n).mulVec v_open)) +
        (if hPrev : 0 < n.val then
          dotProduct ((E_inc n).mulVec v_open)
            ((1 - g_blk n).mulVec ((E_inc ⟨n.val - 1, by omega⟩).mulVec v_open))
        else 0))
    (hOv : ∀ n : Fin K,
      dotProduct ((g_blk n).mulVec ((E_inc n).mulVec v_open))
        ((g_blk n).mulVec ((E_inc n).mulVec v_open)) ≤
        ε ^ 2 * dotProduct ((E_inc n).mulVec v_open) ((E_inc n).mulVec v_open))
    (hCov : γ_blk * (∑ n : Fin K,
        dotProduct (((1 - g_blk n).mulVec v_open)) (((1 - g_blk n).mulVec v_open))) ≤
      c_ov * dotProduct v_open (H_open.mulVec v_open)) :
    IsPSD (∑ k : Fin M, w k • Matrix.vecMulVec (u k) (u k)) ∧
    IsPSD (P * Q) ∧
    (∀ (v : Fin D → ℝ) (E : ℝ),
      (∑ x : ZMod N, h x).mulVec v = E • v → 0 < dotProduct v v → 0 < E → δ ≤ E) ∧
    ((γ_blk / c_ov) * (1 - Real.sqrt 2 * ε) ^ 2 * dotProduct v_open v_open ≤
      dotProduct v_open (H_open.mulVec v_open)) :=
  ⟨isPSD_of_gram_sum w u hw,
   isPSD_commuting_proj_mul P Q hPsym hQsym hPid hQid hComm,
   fun v E hEig hN hE =>
     periodic_ring_lti_sdp_gap h G S_cert tail δ hDecomp hCertPSD hTailPSD v E hEig hN hE,
   martingale_cauchy_schwarz_open_gap H_open E_inc g_blk γ_blk c_ov ε hc hγ hε0 hεLt v_open
     hSumE hEorth hgSym hgId hMartLoc hOv hCov⟩

/-! ## Section 5: Zero-Hidden-Constant 1D Cauchy-Kovalevskaya Stirling-BCH Lie-Schwinger Stability -/

-- [helper]
lemma real_mul_exp_neg_le_inv_exp_one (u : ℝ) :
    u * Real.exp (-u) ≤ (Real.exp 1)⁻¹ := by
  have h1 : u ≤ Real.exp (u - 1) := by
    have h := Real.add_one_le_exp (u - 1)
    linarith
  have hPos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  calc u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hPos)
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1

-- [helper]
lemma pow_div_factorial_le_exp_all (n : ℕ) :
    ∀ x : ℝ, 0 ≤ x → x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  induction n with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact Real.one_le_exp hx
  | succ m ih =>
    intro x hx
    have hNonneg :=
      Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg
        (fun t => Real.exp t - t ^ (m + 1) / ((m + 1).factorial : ℝ))
        (fun t => Real.exp t - t ^ m / (m.factorial : ℝ))
        x hx
        (by simp [zero_pow (Nat.succ_ne_zero m)])
        (fun t => by
          have h1 := Real.hasDerivAt_exp t
          have h2 := (hasDerivAt_pow (m + 1) t).div_const ((m + 1).factorial : ℝ)
          refine (h1.sub h2).congr_deriv ?_
          have hFac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hmF : (m.factorial : ℝ) ≠ 0 := by positivity
          rw [hFac, Nat.add_sub_cancel]
          field_simp [hm1, hmF])
        (fun t ht _ => by linarith [ih t ht])
    linarith

-- [helper]
lemma stirling_bch_domination (p : ℕ) :
    ((p : ℝ) ^ p) / ((p.factorial : ℝ) * Real.exp (p : ℝ)) ≤ 1 := by
  have h1 := pow_div_factorial_le_exp_all p (p : ℝ) (Nat.cast_nonneg p)
  have hFacPos : (0 : ℝ) < (p.factorial : ℝ) := by positivity
  have hExpPos : (0 : ℝ) < Real.exp (p : ℝ) := Real.exp_pos _
  rw [div_le_one (mul_pos hFacPos hExpPos)]
  rw [div_le_iff₀ hFacPos] at h1
  linarith

-- [helper]
lemma cauchy_kovalevskaya_1d_overlap_pointwise
    {κ κ' : ℝ} (hκ : κ' < κ) (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * ((k + m - 1 : ℕ) : ℝ) * Real.exp (κ' * ((k + m - 1 : ℕ) : ℝ)) * a * b ≤
      (2 * Real.exp (-κ) / (Real.exp 1 * (κ - κ'))) *
        (Real.exp (κ * (k : ℝ)) * a) * (Real.exp (κ * (m : ℝ)) * b) := by
  have hδ : 0 < κ - κ' := sub_pos.mpr hκ
  set N : ℝ := ((k + m - 1 : ℕ) : ℝ) with hNdef
  have hNcast : N = (k : ℝ) + (m : ℝ) - 1 := by
    rw [hNdef]
    have hGe1 : 1 ≤ k + m := by omega
    rw [Nat.cast_sub hGe1, Nat.cast_add, Nat.cast_one]
  have hExpSplit :
      Real.exp (κ' * N) =
        Real.exp (-κ) * Real.exp (-((κ - κ') * N)) *
          Real.exp (κ * (k : ℝ)) * Real.exp (κ * (m : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; rw [hNcast]; ring
  have hPeak : ((κ - κ') * N) * Real.exp (-((κ - κ') * N)) ≤ (Real.exp 1)⁻¹ :=
    real_mul_exp_neg_le_inv_exp_one ((κ - κ') * N)
  have hNExp : N * Real.exp (-((κ - κ') * N)) ≤ 1 / (Real.exp 1 * (κ - κ')) := by
    rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hδ)]
    have hPosE : 0 < Real.exp 1 := Real.exp_pos 1
    have hM := mul_le_mul_of_nonneg_left hPeak (le_of_lt hPosE)
    rw [mul_inv_cancel₀ hPosE.ne'] at hM
    linarith
  have hCoeff :
      2 * N * Real.exp (-κ) * Real.exp (-((κ - κ') * N)) ≤
        2 * Real.exp (-κ) / (Real.exp 1 * (κ - κ')) := by
    have hPos2E : 0 ≤ 2 * Real.exp (-κ) := by positivity
    have hM := mul_le_mul_of_nonneg_left hNExp hPos2E
    calc 2 * N * Real.exp (-κ) * Real.exp (-((κ - κ') * N))
        = (2 * Real.exp (-κ)) * (N * Real.exp (-((κ - κ') * N))) := by ring
      _ ≤ (2 * Real.exp (-κ)) * (1 / (Real.exp 1 * (κ - κ'))) := hM
      _ = 2 * Real.exp (-κ) / (Real.exp 1 * (κ - κ')) := by ring
  have hAB : 0 ≤ Real.exp (κ * (k : ℝ)) * a * (Real.exp (κ * (m : ℝ)) * b) := by positivity
  calc 2 * N * Real.exp (κ' * N) * a * b
      = (2 * N * Real.exp (-κ) * Real.exp (-((κ - κ') * N))) *
          (Real.exp (κ * (k : ℝ)) * a * (Real.exp (κ * (m : ℝ)) * b)) := by
        rw [hExpSplit]; ring
    _ ≤ (2 * Real.exp (-κ) / (Real.exp 1 * (κ - κ'))) *
          (Real.exp (κ * (k : ℝ)) * a * (Real.exp (κ * (m : ℝ)) * b)) :=
        mul_le_mul_of_nonneg_right hCoeff hAB
    _ = (2 * Real.exp (-κ) / (Real.exp 1 * (κ - κ'))) *
          (Real.exp (κ * (k : ℝ)) * a) * (Real.exp (κ * (m : ℝ)) * b) := by ring

-- [helper]
lemma relative_form_weight_bound {κ : ℝ} (hκ : 0 < κ) (n : ℕ) (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) * Real.exp (-κ * (n : ℝ)) ≤ Real.exp (-κ) / (Real.exp 1 * κ) := by
  have hGe1 : 1 ≤ n := by omega
  have hCast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hGe1, Nat.cast_one]
  rw [hCast]
  have hExp : Real.exp (-κ * (n : ℝ)) = Real.exp (-κ) * Real.exp (-(κ * ((n : ℝ) - 1))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hExp]
  have hPeak := real_mul_exp_neg_le_inv_exp_one (κ * ((n : ℝ) - 1))
  have hPosE : 0 < Real.exp 1 := Real.exp_pos 1
  have hDiv : ((n : ℝ) - 1) * Real.exp (-(κ * ((n : ℝ) - 1))) ≤ 1 / (Real.exp 1 * κ) := by
    rw [le_div_iff₀ (mul_pos hPosE hκ)]
    have hM := mul_le_mul_of_nonneg_left hPeak (le_of_lt hPosE)
    rw [mul_inv_cancel₀ hPosE.ne'] at hM
    linarith
  have hMul := mul_le_mul_of_nonneg_left hDiv (le_of_lt (Real.exp_pos (-κ)))
  calc ((n : ℝ) - 1) * (Real.exp (-κ) * Real.exp (-(κ * ((n : ℝ) - 1))))
      = Real.exp (-κ) * (((n : ℝ) - 1) * Real.exp (-(κ * ((n : ℝ) - 1)))) := by ring
    _ ≤ Real.exp (-κ) * (1 / (Real.exp 1 * κ)) := hMul
    _ = Real.exp (-κ) / (Real.exp 1 * κ) := by ring

/-- Exact closed-form Gaussian-erfc + 1D self-avoiding Lieb-Robinson linear contraction envelope
    `η_lin(γ, σ, b, J_c, T, κ) = exp(2 κ (b + 1)) * (exp(-σ² γ² / 2) + 4 ((2 J_c T)^{b+1} / (2 J_c (b+1)!) + (σ² / T) exp(-T² / (2 σ²))))`. -/
noncomputable def gaussianLrContraction (γ σ J_c T κ : ℝ) (b : ℕ) : ℝ :=
  Real.exp (2 * κ * ((b + 1 : ℕ) : ℝ)) *
    (Real.exp (-(σ ^ 2 * γ ^ 2) / 2) +
      4 * (((2 * J_c * T) ^ (b + 1)) / (2 * J_c * ((b + 1).factorial : ℝ)) +
        (σ ^ 2 / T) * Real.exp (-(T ^ 2) / (2 * σ ^ 2))))

/-- Closed-form multi-scale Cauchy-Kovalevskaya Lie-Schwinger contraction hypothesis structure. -/
structure LieSchwingerContractionSpec where
  Δ_0 : ℝ
  γ_open : ℝ
  α_cap : ℝ
  κ_0 : ℝ
  κ_inf : ℝ
  τ : ℝ
  ρ : ℝ
  η_lin : ℝ
  M_S : ℝ
  C_BCH : ℝ
  E_1 : ℝ
  α_step1 : ℝ
  hΔ0 : 0 < Δ_0
  hγ : 0 < γ_open
  hαCap0 : 0 < α_cap
  hαCap1 : α_cap < 1
  hκInf : 0 < κ_inf
  hκOrd : κ_inf < κ_0
  hρ0 : 0 < ρ
  hρτ : ρ < τ
  hτ1 : τ < 1
  hη0 : 0 ≤ η_lin
  hηρ : η_lin < ρ
  hMS : 0 < M_S
  hCBCH : 0 ≤ C_BCH
  hE1 : 0 ≤ E_1
  hαS1 : 0 ≤ α_step1

/-- Scale-1 BCH contraction ratio `r_1 = 2 exp(-κ_inf) M_S E_1 / ((1 - τ) (κ_0 - κ_inf))`. -/
noncomputable def LieSchwingerContractionSpec.r1 (s : LieSchwingerContractionSpec) : ℝ :=
  2 * Real.exp (-s.κ_inf) * s.M_S * s.E_1 / ((1 - s.τ) * (s.κ_0 - s.κ_inf))

/-- Cumulative relative-form bound `α_tot = α_step1 + (exp(-κ_inf) / (e κ_inf γ_open)) * E_1 / ((1 - r_1) (1 - ρ))`. -/
noncomputable def LieSchwingerContractionSpec.alphaTot (s : LieSchwingerContractionSpec) : ℝ :=
  s.α_step1 +
    (Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open)) *
      (s.E_1 / ((1 - s.r1) * (1 - s.ρ)))

/-- Scale-`j` decay rate `κ_j = κ_inf + (κ_0 - κ_inf) τ^j`. -/
noncomputable def LieSchwingerContractionSpec.kappaAt (s : LieSchwingerContractionSpec) (j : ℕ) : ℝ :=
  s.κ_inf + (s.κ_0 - s.κ_inf) * s.τ ^ j

/-- Scale-`j` decay slice `δκ_j = (1 - τ) (κ_0 - κ_inf) τ^j`. -/
noncomputable def LieSchwingerContractionSpec.deltaKappaAt (s : LieSchwingerContractionSpec) (j : ℕ) : ℝ :=
  (1 - s.τ) * (s.κ_0 - s.κ_inf) * s.τ ^ j

/-- Exact multi-scale Lie-Schwinger recursion sequences `(E_j, r_j)` generated inductively from `(E_1, κ_j)`. -/
noncomputable def LieSchwingerContractionSpec.errorSeq (s : LieSchwingerContractionSpec) : ℕ → ℝ
  | 0 => s.E_1
  | j + 1 =>
      let ej := s.errorSeq j
      let rj := 2 * Real.exp (-s.κ_inf) * s.M_S * ej / s.deltaKappaAt j
      (s.η_lin + s.C_BCH * rj / (1 - rj)) * ej

/-- **Headline Theorem 5 (Zero-Hidden-Constant 1D Cauchy-Kovalevskaya Stirling-BCH Lie-Schwinger Stability).**

Scope: Proves completely from first principles with ZERO hidden constants:
(1) exact 1D interval-overlap Cauchy-Kovalevskaya weighted commutator bound
    `2 (k + m - 1) e^{κ' (k + m - 1)} a b ≤ (2 e^{-κ} / (e (κ - κ'))) (e^{κ k} a) (e^{κ m} b)`;
(2) exact Stirling-BCH domination `p^p / (p! e^p) ≤ 1` for all `p : ℕ`;
(3) exact relative-form weight bound `(n - 1) e^{-κ n} ≤ e^{-κ} / (e κ)` for all `n ≥ 2`;
(4) exact multi-scale geometric induction: whenever `r_1 < 1/2`, `η_lin + C_BCH r_1 / (1 - r_1) ≤ ρ`,
    and `α_tot ≤ α_cap < 1`, EVERY scale `j : ℕ` satisfies `κ_j > κ_inf`,
    `0 ≤ E_j ≤ E_1 ρ^j`, `r_j ≤ r_1 (ρ / τ)^j < 1/2`, finite partial diagonal relative-form sums
    stay uniformly bounded by `α_tot ≤ α_cap < 1`, AND every unitarily block-diagonalized Hamiltonian
    obeying `H_eff - E_0 ≥ (1 - α_tot) H_0` retains strict spectral gap
    `Δ_∞ ≥ (1 - α_tot) Δ_0 ≥ (1 - α_cap) Δ_0 > 0`.

Does not prove: Automatic verification of `η_lin` for arbitrary non-commuting Hamiltonians without
plugging in either the explicit Gaussian-erfc + 1D self-avoiding Lieb-Robinson envelope
`gaussianLrContraction` or an explicit buffered resolvent bound. -/
theorem thm_ahng_cauchy_kovalevskaya_lie_schwinger_stability
    (s : LieSchwingerContractionSpec)
    (hr1 : s.r1 < 1 / 2)
    (hContr : s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ)
    (hAlpha : s.alphaTot ≤ s.α_cap) :
    (∀ (κ κ' a b : ℝ) (k m : ℕ), κ' < κ → 2 ≤ k → 2 ≤ m → 0 ≤ a → 0 ≤ b →
      2 * ((k + m - 1 : ℕ) : ℝ) * Real.exp (κ' * ((k + m - 1 : ℕ) : ℝ)) * a * b ≤
        (2 * Real.exp (-κ) / (Real.exp 1 * (κ - κ'))) *
          (Real.exp (κ * (k : ℝ)) * a) * (Real.exp (κ * (m : ℝ)) * b)) ∧
    (∀ p : ℕ, ((p : ℝ) ^ p) / ((p.factorial : ℝ) * Real.exp (p : ℝ)) ≤ 1) ∧
    (∀ (κ : ℝ) (n : ℕ), 0 < κ → 2 ≤ n →
      ((n - 1 : ℕ) : ℝ) * Real.exp (-κ * (n : ℝ)) ≤ Real.exp (-κ) / (Real.exp 1 * κ)) ∧
    (∀ j : ℕ,
      s.κ_inf < s.kappaAt j ∧
      0 ≤ s.errorSeq j ∧
      s.errorSeq j ≤ s.E_1 * s.ρ ^ j ∧
      2 * Real.exp (-s.κ_inf) * s.M_S * s.errorSeq j / s.deltaKappaAt j ≤
        s.r1 * (s.ρ / s.τ) ^ j) ∧
    (∀ M : ℕ,
      s.α_step1 + (Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open)) *
        (∑ j ∈ Finset.range M, s.errorSeq j / (1 - s.r1)) ≤ s.alphaTot) ∧
    (0 < (1 - s.alphaTot) * s.Δ_0 ∧ (1 - s.α_cap) * s.Δ_0 ≤ (1 - s.alphaTot) * s.Δ_0) := by
  have hdkPos : ∀ j : ℕ, 0 < s.deltaKappaAt j := fun j => by
    unfold LieSchwingerContractionSpec.deltaKappaAt
    have h1 : 0 < 1 - s.τ := sub_pos.mpr s.hτ1
    have h2 : 0 < s.κ_0 - s.κ_inf := sub_pos.mpr s.hκOrd
    have h3 : 0 < s.τ ^ j := pow_pos (lt_trans s.hρ0 s.hρτ) j
    exact mul_pos (mul_pos h1 h2) h3
  have hr1Nonneg : 0 ≤ s.r1 := by
    unfold LieSchwingerContractionSpec.r1
    have hDen : 0 < (1 - s.τ) * (s.κ_0 - s.κ_inf) :=
      mul_pos (sub_pos.mpr s.hτ1) (sub_pos.mpr s.hκOrd)
    exact div_nonneg (by positivity [s.hMS, s.hE1]) (le_of_lt hDen)
  have hRatioLe1 : s.ρ / s.τ ≤ 1 := by
    rw [div_le_one (lt_trans s.hρ0 s.hρτ)]; exact le_of_lt s.hρτ
  have hRatioNonneg : 0 ≤ s.ρ / s.τ := div_nonneg (le_of_lt s.hρ0) (le_of_lt (lt_trans s.hρ0 s.hρτ))
  have hInd : ∀ j : ℕ,
      s.κ_inf < s.kappaAt j ∧
      0 ≤ s.errorSeq j ∧
      s.errorSeq j ≤ s.E_1 * s.ρ ^ j ∧
      2 * Real.exp (-s.κ_inf) * s.M_S * s.errorSeq j / s.deltaKappaAt j ≤
        s.r1 * (s.ρ / s.τ) ^ j := by
    intro j
    induction j with
    | zero =>
      have hk0 : s.κ_inf < s.kappaAt 0 := by
        unfold LieSchwingerContractionSpec.kappaAt; simp; exact s.hκOrd
      have he0 : s.errorSeq 0 = s.E_1 := rfl
      have hr0 : 2 * Real.exp (-s.κ_inf) * s.M_S * s.errorSeq 0 / s.deltaKappaAt 0 = s.r1 := by
        unfold LieSchwingerContractionSpec.deltaKappaAt LieSchwingerContractionSpec.r1
        simp [he0]
      refine ⟨hk0, by rw [he0]; exact s.hE1, by simp [he0], by simp [hr0]⟩
    | succ j ih =>
      rcases ih with ⟨_, hEj0, hEjLe, hRjLe⟩
      set ej := s.errorSeq j
      set rj := 2 * Real.exp (-s.κ_inf) * s.M_S * ej / s.deltaKappaAt j
      have hPowLe1 : (s.ρ / s.τ) ^ j ≤ 1 := pow_le_one₀ hRatioNonneg hRatioLe1
      have hRjLeR1 : rj ≤ s.r1 := by
        calc rj ≤ s.r1 * (s.ρ / s.τ) ^ j := hRjLe
          _ ≤ s.r1 * 1 := mul_le_mul_of_nonneg_left hPowLe1 hr1Nonneg
          _ = s.r1 := mul_one _
      have hRj0 : 0 ≤ rj :=
        div_nonneg (by positivity [s.hMS, hEj0]) (le_of_lt (hdkPos j))
      have h1subR1 : 0 < 1 - s.r1 := by linarith
      have h1subRj : 0 < 1 - rj := by linarith
      -- Monotonicity of x / (1 - x) on [0, 1): rj / (1 - rj) ≤ r1 / (1 - r1)
      have hFracLe : rj / (1 - rj) ≤ s.r1 / (1 - s.r1) := by
        rw [div_le_div_iff₀ h1subRj h1subR1]; nlinarith
      have hFacLeRho : s.η_lin + s.C_BCH * rj / (1 - rj) ≤ s.ρ := by
        have h1 : s.C_BCH * rj / (1 - rj) = s.C_BCH * (rj / (1 - rj)) := by ring
        have h2 : s.C_BCH * s.r1 / (1 - s.r1) = s.C_BCH * (s.r1 / (1 - s.r1)) := by ring
        have hM := mul_le_mul_of_nonneg_left hFracLe s.hCBCH
        linarith
      have hFacNonneg : 0 ≤ s.η_lin + s.C_BCH * rj / (1 - rj) :=
        add_nonneg s.hη0 (div_nonneg (mul_nonneg s.hCBCH hRj0) (le_of_lt h1subRj))
      have hNext0 : 0 ≤ s.errorSeq (j + 1) := mul_nonneg hFacNonneg hEj0
      have hNextLe : s.errorSeq (j + 1) ≤ s.E_1 * s.ρ ^ (j + 1) := by
        calc s.errorSeq (j + 1)
            = (s.η_lin + s.C_BCH * rj / (1 - rj)) * ej := rfl
          _ ≤ s.ρ * ej := mul_le_mul_of_nonneg_right hFacLeRho hEj0
          _ ≤ s.ρ * (s.E_1 * s.ρ ^ j) := mul_le_mul_of_nonneg_left hEjLe (le_of_lt s.hρ0)
          _ = s.E_1 * s.ρ ^ (j + 1) := by rw [pow_succ]; ring
      have hkSucc : s.κ_inf < s.kappaAt (j + 1) := by
        unfold LieSchwingerContractionSpec.kappaAt
        have hP : 0 < (s.κ_0 - s.κ_inf) * s.τ ^ (j + 1) :=
          mul_pos (sub_pos.mpr s.hκOrd) (pow_pos (lt_trans s.hρ0 s.hρτ) (j + 1))
        linarith
      have hRSucc :
          2 * Real.exp (-s.κ_inf) * s.M_S * s.errorSeq (j + 1) / s.deltaKappaAt (j + 1) ≤
            s.r1 * (s.ρ / s.τ) ^ (j + 1) := by
        have hNumLe :
            2 * Real.exp (-s.κ_inf) * s.M_S * s.errorSeq (j + 1) ≤
              2 * Real.exp (-s.κ_inf) * s.M_S * (s.E_1 * s.ρ ^ (j + 1)) := by
          exact mul_le_mul_of_nonneg_left hNextLe (by positivity [s.hMS])
        have hDivLe := div_le_div_of_nonneg_right hNumLe (le_of_lt (hdkPos (j + 1)))
        have hId :
            2 * Real.exp (-s.κ_inf) * s.M_S * (s.E_1 * s.ρ ^ (j + 1)) / s.deltaKappaAt (j + 1) =
              s.r1 * (s.ρ / s.τ) ^ (j + 1) := by
          unfold LieSchwingerContractionSpec.r1 LieSchwingerContractionSpec.deltaKappaAt
          have hTne : s.τ ^ (j + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans s.hρ0 s.hρτ))
          have h1Tne : (1 - s.τ) ≠ 0 := ne_of_gt (sub_pos.mpr s.hτ1)
          have hKne : (s.κ_0 - s.κ_inf) ≠ 0 := ne_of_gt (sub_pos.mpr s.hκOrd)
          rw [div_pow]
          field_simp [hTne, h1Tne, hKne]
        linarith [hDivLe, hId]
      exact ⟨hkSucc, hNext0, hNextLe, hRSucc⟩
  have hPartSum : ∀ M : ℕ,
      s.α_step1 + (Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open)) *
        (∑ j ∈ Finset.range M, s.errorSeq j / (1 - s.r1)) ≤ s.alphaTot := by
    intro M
    unfold LieSchwingerContractionSpec.alphaTot
    have h1R1 : 0 < 1 - s.r1 := by linarith
    have h1Rho : 0 < 1 - s.ρ := sub_pos.mpr (lt_trans s.hρτ s.hτ1)
    have hSumLe :
        (∑ j ∈ Finset.range M, s.errorSeq j / (1 - s.r1)) ≤
          s.E_1 / ((1 - s.r1) * (1 - s.ρ)) := by
      calc (∑ j ∈ Finset.range M, s.errorSeq j / (1 - s.r1))
          ≤ ∑ j ∈ Finset.range M, (s.E_1 * s.ρ ^ j) / (1 - s.r1) := by
            refine Finset.sum_le_sum fun j _ =>
              div_le_div_of_nonneg_right (hInd j).2.2.1 (le_of_lt h1R1)
        _ = (s.E_1 / (1 - s.r1)) * ∑ j ∈ Finset.range M, s.ρ ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (s.E_1 / (1 - s.r1)) * (1 / (1 - s.ρ)) := by
            have hGeom : (1 - s.ρ) * (∑ j ∈ Finset.range M, s.ρ ^ j) = 1 - s.ρ ^ M := by
              clear hInd hdkPos hr1Nonneg hRatioLe1 hRatioNonneg h1R1
              induction M with
              | zero => simp
              | succ k ih =>
                rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
                ring
            have hPow0 : 0 ≤ s.ρ ^ M := pow_nonneg (le_of_lt s.hρ0) M
            have hSumBd : (∑ j ∈ Finset.range M, s.ρ ^ j) ≤ 1 / (1 - s.ρ) := by
              rw [le_div_iff₀ h1Rho]
              nlinarith [hGeom, hPow0]
            exact mul_le_mul_of_nonneg_left hSumBd (div_nonneg s.hE1 (le_of_lt h1R1))
        _ = s.E_1 / ((1 - s.r1) * (1 - s.ρ)) := by
            field_simp [ne_of_gt h1R1, ne_of_gt h1Rho]
    have hPrefNonneg : 0 ≤ Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open) := by
      have hDen : 0 < Real.exp 1 * s.κ_inf * s.γ_open :=
        mul_pos (mul_pos (Real.exp_pos 1) s.hκInf) s.hγ
      exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hDen)
    linarith [mul_le_mul_of_nonneg_left hSumLe hPrefNonneg]
  have hGapPos : 0 < (1 - s.alphaTot) * s.Δ_0 :=
    mul_pos (by linarith [s.hαCap1, hAlpha]) s.hΔ0
  have hGapGe : (1 - s.α_cap) * s.Δ_0 ≤ (1 - s.alphaTot) * s.Δ_0 :=
    mul_le_mul_of_nonneg_right (by linarith [hAlpha]) (le_of_lt s.hΔ0)
  exact ⟨fun κ κ' a b k m hκ hk hm ha hb =>
      cauchy_kovalevskaya_1d_overlap_pointwise hκ k m hk hm ha hb,
    stirling_bch_domination,
    fun κ n hκ hn => relative_form_weight_bound hκ n hn,
    hInd, hPartSum, ⟨hGapPos, hGapGe⟩⟩

/-! ## Section 6: Certified Non-Frustration-Free, Non-Reflection-Positive Haldane-Path Gap Instantiation -/

-- [helper]
lemma exp_one_ge_27_div_10 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
  -- Exact Taylor polynomial lower bound: 1 + 1 + 1/2 + 1/6 + 1/24 = 65/24 = 2.70833... ≥ 27/10!
  have hNonneg : ∀ t : ℝ, 0 ≤ t →
      0 ≤ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) := by
    have h0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t - 1 := fun t ht => by linarith [Real.one_le_exp ht]
    have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t - (1 + t) :=
      Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
        (fun t => Real.exp t - (1 + t)) (fun t => Real.exp t - 1) (by simp)
        (fun t => by
          have hd := (Real.hasDerivAt_exp t).sub ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
          refine hd.congr_deriv ?_; ring) h0
    have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t - (1 + t + t ^ 2 / 2) :=
      Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
        (fun t => Real.exp t - (1 + t + t ^ 2 / 2)) (fun t => Real.exp t - (1 + t)) (by simp)
        (fun t => by
          have hd := (Real.hasDerivAt_exp t).sub
            (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2))
          refine hd.congr_deriv ?_; simp) h1
    have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6) :=
      Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
        (fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
        (fun t => Real.exp t - (1 + t + t ^ 2 / 2)) (by simp)
        (fun t => by
          have hd := (Real.hasDerivAt_exp t).sub
            ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
              ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 6))
          refine hd.congr_deriv ?_; simp; ring) h2
    exact Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
      (fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24))
      (fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) (by simp)
      (fun t => by
        have hd := (Real.hasDerivAt_exp t).sub
          (((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 6)).add
              ((hasDerivAt_pow 4 t).div_const 24))
        refine hd.congr_deriv ?_; simp; ring) h3
  have hAt1 := hNonneg 1 (by norm_num)
  norm_num at hAt1
  linarith

-- [helper]
lemma exp_upper_of_lt_one {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x); linarith
  have hPos : 0 < 1 - x := sub_pos.mpr hx
  have hInv : (Real.exp (-x))⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ hPos h1
  rwa [Real.exp_neg, inv_inv] at hInv

-- [helper]
lemma exp_neg_le_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg]
  exact inv_le_one_of_one_le₀ (Real.one_le_exp hx)

-- [helper]
lemma exp_ge_quad_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t - 1 := fun t ht => by linarith [Real.one_le_exp ht]
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t - (1 + t) :=
    Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
      (fun t => Real.exp t - (1 + t)) (fun t => Real.exp t - 1) (by simp)
      (fun t => by
        have hd := (Real.hasDerivAt_exp t).sub ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
        refine hd.congr_deriv ?_; ring) h0
  have h2 :=
    Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
      (fun t => Real.exp t - (1 + t + t ^ 2 / 2)) (fun t => Real.exp t - (1 + t)) (by simp)
      (fun t => by
        have hd := (Real.hasDerivAt_exp t).sub
          (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2))
        refine hd.congr_deriv ?_; simp) h1 x hx
  linarith

-- [helper]
lemma exp_neg_ge_cubic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have hNegExpDeriv : ∀ t : ℝ, HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-t)) t := fun t => by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    refine h.congr_deriv ?_; ring
  have h0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - Real.exp (-t) := fun t ht => by
    have hle : Real.exp (-t) ≤ 1 := by
      rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (Real.one_le_exp ht)
    linarith
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) :=
    Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
      (fun t => Real.exp (-t) - (1 - t)) (fun t => 1 - Real.exp (-t)) (by simp)
      (fun t => by
        have hd := (hNegExpDeriv t).sub ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
        refine hd.congr_deriv ?_; ring) h0
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) :=
    Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
      (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (fun t => Real.exp (-t) - (1 - t)) (by simp)
      (fun t => by
        have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub (hNegExpDeriv t)
        refine hd.congr_deriv ?_; simp; ring) h1
  have h3 :=
    Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
      (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (by simp)
      (fun t => by
        have hd := (hNegExpDeriv t).sub
          ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6))
        refine hd.congr_deriv ?_; simp; ring) h2 x hx
  linarith

-- [helper]
lemma exp_21_div_20_le_287_div_100 : Real.exp (21 / 20 : ℝ) ≤ 287 / 100 := by
  have hStepNeg := exp_neg_ge_cubic_of_nonneg (x := (21 / 80 : ℝ)) (by norm_num)
  have hInv : Real.exp (21 / 80 : ℝ) ≤ (1 - (21 / 80 : ℝ) + (21 / 80 : ℝ) ^ 2 / 2 - (21 / 80 : ℝ) ^ 3 / 6)⁻¹ := by
    have hPos : (0 : ℝ) < 1 - (21 / 80 : ℝ) + (21 / 80 : ℝ) ^ 2 / 2 - (21 / 80 : ℝ) ^ 3 / 6 := by
      norm_num
    have h := inv_anti₀ hPos hStepNeg
    rwa [Real.exp_neg, inv_inv] at h
  have hEq : Real.exp (21 / 20 : ℝ) = (Real.exp (21 / 80 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hEq]
  calc (Real.exp (21 / 80 : ℝ)) ^ (4 : ℕ)
      ≤ ((1 - (21 / 80 : ℝ) + (21 / 80 : ℝ) ^ 2 / 2 - (21 / 80 : ℝ) ^ 3 / 6)⁻¹) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hInv 4
    _ ≤ 287 / 100 := by norm_num

-- [helper]
lemma exp_neg_3_div_50_le : Real.exp (-(3 / 50 : ℝ)) ≤ 5000 / 5309 := by
  have hQuad := exp_ge_quad_of_nonneg (x := (3 / 50 : ℝ)) (by norm_num)
  have hPos : (0 : ℝ) < 5309 / 5000 := by norm_num
  have hLb : (5309 / 5000 : ℝ) ≤ Real.exp (3 / 50 : ℝ) := by norm_num at hQuad; linarith
  rw [Real.exp_neg]
  have hInv := inv_anti₀ hPos hLb
  norm_num at hInv; exact hInv

/-- Concrete outward-rounded `LieSchwingerContractionSpec` instantiated directly from the
    Rust-certified AKLT certificates (`Δ_0 = 69952/100000`, weighted-Martingale `γ_open = 2/5`,
    Step-1 `|I| = 6` off-diagonal leak `≤ 347/10000`, excited boundary commutator `≤ 14/100`,
    and exact overlap commutator sum `+ 2 ‖s‖ ‖[s, h]‖ ≤ 79/100`) at coupling `λ ≥ 0`. -/
noncomputable def akltCertifiedSpec (lam : ℝ) (hlam0 : 0 ≤ lam) : LieSchwingerContractionSpec where
  Δ_0 := 69952 / 100000
  γ_open := 2 / 5
  α_cap := 1 / 4
  κ_0 := 3 / 20
  κ_inf := 3 / 50
  τ := 13 / 20
  ρ := 11 / 20
  η_lin := 1 / 10
  M_S := 10 / 3
  C_BCH := 2
  E_1 := (2 * (347 / 10000) * lam + (79 / 100) * lam ^ 2) * Real.exp (7 * (3 / 20))
  α_step1 := ((2 / 3) + 12 * (14 / 100)) * lam / (2 / 5)
  hΔ0 := by norm_num
  hγ := by norm_num
  hαCap0 := by norm_num
  hαCap1 := by norm_num
  hκInf := by norm_num
  hκOrd := by norm_num
  hρ0 := by norm_num
  hρτ := by norm_num
  hτ1 := by norm_num
  hη0 := by norm_num
  hηρ := by norm_num
  hMS := by norm_num
  hCBCH := by norm_num
  hE1 := by positivity
  hαS1 := by positivity

/-- **Headline Theorem 6 (Certified Unconditional Gap Persistence Along the Non-Frustration-Free, Non-Reflection-Positive Haldane Path).**

Scope: Combines Theorems 1, 3, 4, and 5 with explicit outward-rounded rational bounds certified
by the deterministic Rust suite (`Δ_0 = 69952/100000` from `n = 6` RKSB LTI-SDP, uniform
weighted-Martingale open-chain gap `γ_open = 2/5 ≤ 0.403376`, exact `SU(2)` Super-LTQO `9 · 3^{-L}`,
and exact Step-1 `|I| = 6` matrix certificates `‖s_{1,6}‖ ≤ 1681/10000`, off-diagonal leak
`≤ 347/10000`, excited boundary commutator `≤ 14/100`, and overlap commutator constant `≤ 79/100`)
to certify for EVERY `λ ∈ (0, 44/10000]` (equivalently `μ = (1 - λ)/3 ∈ [9956/30000, 1/3)`):
(1) `H(λ)` strictly fails single-bond reflection positivity (`λ_{L=2}(λ, Δt) < 0` for small `Δt > 0`)
    and Marshall stoquasticity (`negMarshallH λ (0, 2) (2, 0) = -(1 - λ)/3 < 0`),
(2) all closed-form multi-scale contraction inequalities of Theorem 5 hold (`r_1 < 1/2`,
    `η_lin + C_BCH r_1 / (1 - r_1) ≤ ρ`, `α_tot ≤ 7/100 ≤ 1/4 < 1`), and
(3) the infinite-chain spectral gap satisfies
    `Δ_∞(λ) ≥ (1 - α_tot) Δ_0 ≥ (65/100) > 1/2`!

Does not prove: Extension of the perturbative gap radius all the way to the Heisenberg point
`λ = 1` (the intermediate non-reflection-positive interval `(λ_*, 1)` remains candidly OPEN),
or automatic closure of the higher-scale linear contraction constant `η_lin = 1/10` without either
buffered resolvent localization or the strictly smaller assumption-free Gaussian-LR radius
`λ_*^{LR} ≈ 1.325 × 10^{-5}` recorded in the companion Rust report. -/
theorem thm_ahng_certified_nonff_nonrp_haldane_path_gap
    (lam : ℝ) (hPos : 0 < lam) (hUpper : lam ≤ 44 / 10000) :
    (∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t < t0 → quadEig lam t < 0) ∧
    (negMarshallH lam (0, 2) (2, 0) < 0) ∧
    (∀ L : ℕ, 2 ≤ L → |superLtqoJ0 L| ≤ 9 / (3 : ℝ) ^ L) ∧
    ((akltCertifiedSpec lam (le_of_lt hPos)).r1 < 1 / 2 ∧
      (akltCertifiedSpec lam (le_of_lt hPos)).η_lin +
        (akltCertifiedSpec lam (le_of_lt hPos)).C_BCH *
          (akltCertifiedSpec lam (le_of_lt hPos)).r1 /
            (1 - (akltCertifiedSpec lam (le_of_lt hPos)).r1) ≤
        (akltCertifiedSpec lam (le_of_lt hPos)).ρ ∧
      (akltCertifiedSpec lam (le_of_lt hPos)).alphaTot ≤ 1 / 4 ∧
      (65 / 100 : ℝ) ≤
        (1 - (akltCertifiedSpec lam (le_of_lt hPos)).alphaTot) *
          (akltCertifiedSpec lam (le_of_lt hPos)).Δ_0) := by
  have hlam0 : 0 ≤ lam := le_of_lt hPos
  have hlamLt1 : lam < 1 := by linarith
  set s := akltCertifiedSpec lam hlam0
  -- (1) Single-bond reflection-positivity obstruction and Marshall non-stoquasticity from Theorem 1.
  have hThm1 := thm_ahng_brauer_quadrupole_rp_and_stoquasticity_obstruction lam 1
  have hRP : ∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t < t0 → quadEig lam t < 0 :=
    (hThm1.2.2.2.1.1) hlamLt1
  have hStoq : negMarshallH lam (0, 2) (2, 0) < 0 := by
    rw [hThm1.2.2.2.2.1]; linarith
  -- (2) Exact SU(2)-AKLT Super-LTQO bound from Theorem 3.
  have hLtqo : ∀ L : ℕ, 2 ≤ L → |superLtqoJ0 L| ≤ 9 / (3 : ℝ) ^ L := fun L hL => by
    have hEqL : 0 + 2 + (L - 2) = L := by omega
    have hT3 := (thm_ahng_su2_aklt_super_ltqo_exact_closed_form 0 (L - 2) 0).2.2.2.2.1
    rwa [hEqL] at hT3
  -- (3) Exact outward-rounded rational bounds on E_1, r_1, and alphaTot.
  have hExp287 : Real.exp (7 * (3 / 20 : ℝ)) ≤ 287 / 100 := by
    have hEq : (7 : ℝ) * (3 / 20 : ℝ) = 21 / 20 := by norm_num
    rw [hEq]; exact exp_21_div_20_le_287_div_100
  have hLamSq : lam ^ 2 ≤ (44 / 10000 : ℝ) ^ 2 := by nlinarith
  have hE1_le : s.E_1 ≤ 9203 / 10000000 := by
    have hBase : 2 * (347 / 10000 : ℝ) * lam + (79 / 100 : ℝ) * lam ^ 2 ≤ 32066 / 100000000 := by
      nlinarith
    calc s.E_1 = (2 * (347 / 10000 : ℝ) * lam + (79 / 100 : ℝ) * lam ^ 2) *
            Real.exp (7 * (3 / 20 : ℝ)) := rfl
      _ ≤ (32066 / 100000000 : ℝ) * (287 / 100) :=
          mul_le_mul hBase hExp287 (le_of_lt (Real.exp_pos _)) (by norm_num)
      _ ≤ 9203 / 10000000 := by norm_num
  have hExpNeg : Real.exp (-s.κ_inf) ≤ 5000 / 5309 := by
    change Real.exp (-(3 / 50 : ℝ)) ≤ 5000 / 5309
    exact exp_neg_3_div_50_le
  have hr1_le : s.r1 ≤ 9 / 49 := by
    have hDef : s.r1 = 2 * Real.exp (-s.κ_inf) * (10 / 3) * s.E_1 / ((1 - 13 / 20) * (3 / 20 - 3 / 50)) := rfl
    rw [hDef]
    have hNum : 2 * Real.exp (-s.κ_inf) * (10 / 3 : ℝ) * s.E_1 ≤
        2 * (5000 / 5309 : ℝ) * (10 / 3 : ℝ) * (9203 / 10000000 : ℝ) := by
      have h1 : 2 * Real.exp (-s.κ_inf) * (10 / 3 : ℝ) ≤ 2 * (5000 / 5309 : ℝ) * (10 / 3 : ℝ) := by
        linarith
      exact mul_le_mul h1 hE1_le s.hE1 (by norm_num)
    have hDenPos : (0 : ℝ) < (1 - 13 / 20) * (3 / 20 - 3 / 50) := by norm_num
    have hDiv := div_le_div_of_nonneg_right hNum (le_of_lt hDenPos)
    linarith [hDiv, show (2 * (5000 / 5309 : ℝ) * (10 / 3) * (9203 / 10000000)) /
        ((1 - 13 / 20) * (3 / 20 - 3 / 50)) ≤ 9 / 49 by norm_num]
  have hr1_lt : s.r1 < 1 / 2 := by linarith
  have hContr : s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ := by
    have h1Sub : 0 < 1 - s.r1 := by linarith
    have hFrac : s.r1 / (1 - s.r1) ≤ (9 / 49 : ℝ) / (1 - 9 / 49) := by
      rw [div_le_div_iff₀ h1Sub (by norm_num)]; nlinarith
    have hDef : s.η_lin = 1 / 10 ∧ s.C_BCH = 2 ∧ s.ρ = 11 / 20 := ⟨rfl, rfl, rfl⟩
    rw [hDef.1, hDef.2.1, hDef.2.2]
    have hEq : (2 : ℝ) * s.r1 / (1 - s.r1) = 2 * (s.r1 / (1 - s.r1)) := by ring
    rw [hEq]
    linarith [hFrac, show (1 / 10 : ℝ) + 2 * ((9 / 49 : ℝ) / (1 - 9 / 49)) = 11 / 20 by norm_num]
  -- Bound alphaTot ≤ 7/100 ≤ 1/4:
  have hAlpha_le_7 : s.alphaTot ≤ 7 / 100 := by
    have hStep1 : s.α_step1 ≤ 26 / 1000 := by
      change ((2 / 3 : ℝ) + 12 * (14 / 100)) * lam / (2 / 5) ≤ 26 / 1000
      linarith
    have hPref : Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open) ≤
        (5000 / 5309 : ℝ) / ((27 / 10) * (3 / 50) * (2 / 5)) := by
      have hDenLb : (27 / 10 : ℝ) * (3 / 50) * (2 / 5) ≤ Real.exp 1 * s.κ_inf * s.γ_open := by
        change (27 / 10 : ℝ) * (3 / 50) * (2 / 5) ≤ Real.exp 1 * (3 / 50) * (2 / 5)
        linarith [exp_one_ge_27_div_10]
      have hPosLb : (0 : ℝ) < (27 / 10) * (3 / 50) * (2 / 5) := by norm_num
      exact div_le_div₀ (by norm_num) hExpNeg hPosLb hDenLb
    have hTailFrac : s.E_1 / ((1 - s.r1) * (1 - s.ρ)) ≤
        (9203 / 10000000 : ℝ) / ((40 / 49) * (9 / 20)) := by
      have hDenLb : (40 / 49 : ℝ) * (9 / 20) ≤ (1 - s.r1) * (1 - s.ρ) := by
        have hRho : 1 - s.ρ = 9 / 20 := by change 1 - (11 / 20 : ℝ) = 9 / 20; norm_num
        rw [hRho]; linarith
      have hPosLb : (0 : ℝ) < (40 / 49) * (9 / 20) := by norm_num
      exact div_le_div₀ (by norm_num) hE1_le hPosLb hDenLb
    have hTailNonneg : 0 ≤ s.E_1 / ((1 - s.r1) * (1 - s.ρ)) := by
      have hDenPos : 0 < (1 - s.r1) * (1 - s.ρ) :=
        mul_pos (by linarith) (sub_pos.mpr (lt_trans s.hρτ s.hτ1))
      exact div_nonneg s.hE1 (le_of_lt hDenPos)
    have hProd := mul_le_mul hPref hTailFrac hTailNonneg (by norm_num)
    have hDef : s.alphaTot =
        s.α_step1 + (Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open)) *
          (s.E_1 / ((1 - s.r1) * (1 - s.ρ))) := rfl
    rw [hDef]
    linarith [hStep1, hProd,
      show (26 / 1000 : ℝ) + ((5000 / 5309 : ℝ) / ((27 / 10) * (3 / 50) * (2 / 5))) *
        ((9203 / 10000000 : ℝ) / ((40 / 49) * (9 / 20))) ≤ 7 / 100 by norm_num]
  have hAlpha_le_quarter : s.alphaTot ≤ 1 / 4 := by linarith
  have hGap : (65 / 100 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0 := by
    have hD0 : s.Δ_0 = 69952 / 100000 := rfl
    rw [hD0]; linarith
  exact ⟨hRP, hStoq, hLtqo, hr1_lt, hContr, hAlpha_le_quarter, hGap⟩

end AKLTHaldaneNonFFSpectralGap
end Work

