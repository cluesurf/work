module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Pi.Bounds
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
   Cauchy-Schwarz weighted and unweighted Nachtergaele Martingale open-chain gap theorem
   `⟨v, H v⟩ ≥ (γ_blk / c_ov) (1 - √2 ε)^2 ‖v‖^2` for arbitrary overlap multiplicity `c_ov > 0`,
   AND proves analytically via exact positive bivariate Bernstein certificates that the Bell-basis
   AKLT overlap eigenvalues satisfy `≤ (1/7)^2` (`m = 2`) and `≤ (1/20)^2` (`m = 3`) for ALL
   boundary lengths `l, r ≥ 1` (`q_l, q_r ∈ [-1/3, 1/9]`).

5. `thm_ahng_cauchy_kovalevskaya_lie_schwinger_stability`:
   Self-contained, zero-hidden-constant 1D Cauchy-Kovalevskaya Stirling-BCH scalar stability
   theorem proving:
   (a) the exact 1D left-endpoint overlap weighted commutator bound with factor
       `2 e^{-κ} / (e (κ - κ'))`,
   (b) elementary factorial-exponential Stirling domination `p^p / (p! e^p) ≤ 1` for all `p : ℕ`,
   (c) exact relative-form weight bound `(n - 1) e^{-κ_∞ n} ≤ e^{-κ_∞} / (e κ_∞)` for all `n ≥ 2`,
   (d) exact closed-form multi-scale geometric induction `E_j ≤ E_1 ρ^j`,
       `r_j ≤ r_1 (ρ/τ)^j < 1/2`, finite partial relative-form sums uniformly bounded by
       `α_tot` (including explicit broadening factor `B_D` and `1 + C_BCH r_1 / (1 - r_1)`),
       and gap retention `(1 - α_tot) Δ_0 ≥ (1 - α_cap) Δ_0 > 0`.

6. `thm_ahng_certified_nonff_nonrp_haldane_path_gap`:
   Concrete outward-rounded rational instantiation combining Theorems 1, 3, 4, and 5 with the
   complete all-orders Step-1 (`|I| = 6`) BCH remainder to certify BOTH:
   (A) **Unconditional assumption-free all-scales dressed Gaussian-LR contraction** directly
       evaluating `gaussianLrContraction` (`b = 34, σ = 13/5, T = 26/5`) plus dressed Duhamel
       and exterior straddling corrections on `λ ∈ (0, 3 / 10^7]` (`Δ_∞ ≥ 69 / 100`), and
   (B) **Conditional buffered Step-1 benchmark** explicitly conditioned on the higher-scale
       buffered hypothesis (`b_eff = 2, η_lin = 1/10`, with mandatory `e^{4 κ_0}` inside
       `M_S, B_D, C_BCH`) on `λ ∈ (0, 23 / 10000]` (`Δ_∞ ≥ 58 / 100`).

Does not prove: The operator-algebraic Lie-Schwinger conjugation bridge (`e^{ad_S}` on finite and
infinite spin chains) and infinite-volume GNS spectral construction are proved analytically in the
accompanying paper rather than formalized as operator algebras in Lean; the finite-cluster RKSB
SDP certificates (`Δ_0 ≥ 69952/100000`, `γ_open ≥ 2/5`) and Step-1 `|I| = 6` operator norms are
verified by the deterministic Rust suite; closure across the intermediate non-reflection-positive
interval `(λ_*, 1)` to the isotropic Heisenberg point remains candidly OPEN.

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
lemma lti_density_telescoping_trace_zero {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
    (g : Matrix (Fin d) (Fin d) ℝ)
    (hLTI : ∀ a b : Fin d,
      (∑ x : Fin d, ρ (a, x) (b, x)) = (∑ x : Fin d, ρ (x, a) (x, b)))
    (gL gR : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
    (hgL : ∀ p q, gL p q = if p.2 = q.2 then g p.1 q.1 else 0)
    (hgR : ∀ p q, gR p q = if p.1 = q.1 then g p.2 q.2 else 0) :
    Matrix.trace (ρ * (gL - gR)) = 0 := by
  rw [Matrix.mul_sub, Matrix.trace_sub]
  suffices hEq : Matrix.trace (ρ * gL) = Matrix.trace (ρ * gR) by linarith
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, hgL, hgR]
  have hL :
      ∑ a : Fin d, ∑ x : Fin d, ∑ b : Fin d, ∑ y : Fin d,
        ρ (a, x) (b, y) * (if y = x then g b a else 0) =
      ∑ a : Fin d, ∑ b : Fin d, (∑ x : Fin d, ρ (a, x) (b, x)) * g b a := by
    calc ∑ a : Fin d, ∑ x : Fin d, ∑ b : Fin d, ∑ y : Fin d,
            ρ (a, x) (b, y) * (if y = x then g b a else 0)
        = ∑ a : Fin d, ∑ x : Fin d, ∑ b : Fin d, ρ (a, x) (b, x) * g b a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun b _ => ?_
          simp [mul_ite]
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ x : Fin d, ρ (a, x) (b, x) * g b a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, (∑ x : Fin d, ρ (a, x) (b, x)) * g b a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
  have hR :
      ∑ a : Fin d, ∑ x : Fin d, ∑ b : Fin d, ∑ y : Fin d,
        ρ (a, x) (b, y) * (if b = a then g y x else 0) =
      ∑ x : Fin d, ∑ y : Fin d, (∑ a : Fin d, ρ (a, x) (a, y)) * g y x := by
    calc ∑ a : Fin d, ∑ x : Fin d, ∑ b : Fin d, ∑ y : Fin d,
            ρ (a, x) (b, y) * (if b = a then g y x else 0)
        = ∑ a : Fin d, ∑ x : Fin d, ∑ y : Fin d, ρ (a, x) (a, y) * g y x := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
          calc ∑ b : Fin d, ∑ y : Fin d, ρ (a, x) (b, y) * (if b = a then g y x else 0)
              = ∑ b : Fin d, if b = a then ∑ y : Fin d, ρ (a, x) (b, y) * g y x else 0 := by
                refine Finset.sum_congr rfl fun b _ => ?_
                by_cases hba : b = a <;> simp [hba]
            _ = ∑ y : Fin d, ρ (a, x) (a, y) * g y x := by simp
      _ = ∑ x : Fin d, ∑ a : Fin d, ∑ y : Fin d, ρ (a, x) (a, y) * g y x := Finset.sum_comm
      _ = ∑ x : Fin d, ∑ y : Fin d, ∑ a : Fin d, ρ (a, x) (a, y) * g y x := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : Fin d, ∑ y : Fin d, (∑ a : Fin d, ρ (a, x) (a, y)) * g y x := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hLTI a b]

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
    {N d : ℕ} (R hBar gL gR : Matrix (Fin N) (Fin N) ℝ)
    (v0 v1 : Fin N → ℝ) (σ0 σ1 ΔE e0 : ℝ) (k : ℕ)
    (hRsym : Rᵀ = R) (hRsq : R * R = 1) (hConj : R * gL * R = gR)
    (hv0 : R.mulVec v0 = σ0 • v0) (hv1 : R.mulVec v1 = σ1 • v1)
    (hSig0 : σ0 ^ 2 = 1) (hSig1 : σ1 ^ 2 = 1)
    (hUnit0 : dotProduct v0 v0 = 1) (hUnit1 : dotProduct v1 v1 = 1)
    (hk : 2 ≤ k) (hΔE : 0 < ΔE)
    (hSplit : dotProduct v1 (hBar.mulVec v1) - dotProduct v0 (hBar.mulVec v0) =
      2 * ΔE / ((k : ℝ) - 1))
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
    (g_lti : Matrix (Fin d) (Fin d) ℝ)
    (hLTI : ∀ a b : Fin d,
      (∑ x : Fin d, ρ (a, x) (b, x)) = (∑ x : Fin d, ρ (x, a) (x, b)))
    (gTensorL gTensorR : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
    (hgTL : ∀ p q, gTensorL p q = if p.2 = q.2 then g_lti p.1 q.1 else 0)
    (hgTR : ∀ p q, gTensorR p q = if p.1 = q.1 then g_lti p.2 q.2 else 0)
    (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (dotProduct v0 ((gL - gR).mulVec v0) = 0 ∧ dotProduct v1 ((gL - gR).mulVec v1) = 0) ∧
    (Matrix.trace (ρ * (gTensorL - gTensorR)) = 0) ∧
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
  have hLtiZero := lti_density_telescoping_trace_zero ρ g_lti hLTI gTensorL gTensorR hgTL hgTR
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
  exact ⟨⟨hg0, hg1⟩, hLtiZero, hFixed, hOpt, d4MpsMap_noninjective_all_k k C⟩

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
    (akltInner (i + 2 + r) 1 (pauli b) = 0 ∧
      akltBondPertMatrixElem i r 1 (pauli b) = 0 ∧
      ∀ a : Fin 3, a ≠ b →
        akltInner (i + 2 + r) (pauli a) (pauli b) = 0 ∧
        akltBondPertMatrixElem i r (pauli a) (pauli b) = 0) ∧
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
  have hTrP : ∀ c : Fin 3, Matrix.trace (pauli c) = 0 := fun c => by
    fin_cases c <;> simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hTr1P : Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * pauli b) = 0 := by
    simp [hTrP b]
  have hTrPaPb : ∀ a : Fin 3, a ≠ b → Matrix.trace ((pauli a)ᴴ * pauli b) = 0 := fun a hab => by
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (simp [pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two])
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
  · refine ⟨?_, ?_, fun a hab => ⟨?_, ?_⟩⟩
    · rw [akltInner_closed_form, hTr1P, hTrP b]; simp
    · rw [akltBondPertMatrixElem_closed_form, hTr1P, hTrP b]; simp
    · rw [akltInner_closed_form, hTrPaPb a hab, hTrP a, hTrP b]; simp
    · rw [akltBondPertMatrixElem_closed_form, hTrPaPb a hab, hTrP a, hTrP b]; simp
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
  · rw [akltBondPertMatrixElem_closed_form, akltInner_closed_form, hTrP b, hTrPP]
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
    -- Symmetry of local block projectors g_n
    (hgSym : ∀ n : Fin K, (g n)ᵀ = g n)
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

/-- Exact Bell-basis `J = 2` eigenvalue of the AKLT Martingale overlap operator
    `P_A P_B P_A - P_{AB}` for arbitrary left/middle/right lengths `(l, m, r)` parameterized
    by `q_X = (-1 / 3)^X`. -/
noncomputable def akltOverlapJ2 (ql qm qr : ℝ) : ℝ :=
  qm ^ 2 * (1 - ql) * (1 - qr) / ((1 - ql * qm) * (1 - qm * qr))

/-- Exact Bell-basis `J = 0` eigenvalue of `P_A P_B P_A - P_{AB}`. -/
noncomputable def akltOverlapJ0 (ql qm qr : ℝ) : ℝ :=
  qm ^ 2 * (1 + 3 * ql) * (1 - ql) * (1 + 3 * qr) * (1 - qr) /
    ((1 + 3 * ql * qm) * (1 - ql * qm) * (1 + 3 * qm * qr) * (1 - qm * qr))

/-- Exact Bell-basis `J = 1` eigenvalue sum `s_1 = u + v` of `P_A P_B P_A - P_{AB}`. -/
noncomputable def akltOverlapJ1Sum (ql qm qr : ℝ) : ℝ :=
  let aL := 1 + 3 * ql; let bL := 1 - ql
  let aM := 1 + 3 * qm; let bM := 1 - qm
  let aR := 1 + 3 * qr; let bR := 1 - qr
  let aLM := 1 + 3 * ql * qm; let bLM := 1 - ql * qm
  let aMR := 1 + 3 * qm * qr; let bMR := 1 - qm * qr
  (1 / 16 : ℝ) *
    ((aL * aM ^ 2 * bR + 2 * bL * bM ^ 2 * bR) / (aLM * bMR) +
     (bL * bM ^ 2 * bR) / (aLM * aMR) +
     (aL * bM ^ 2 * aR + 2 * bL * bM ^ 2 * aR + 2 * aL * bM ^ 2 * bR +
       2 * bL * (aM ^ 2 + bM ^ 2) * bR) / (bLM * bMR) +
     (bL * aM ^ 2 * aR + 2 * bL * bM ^ 2 * bR) / (bLM * aMR)) -
    1 - akltOverlapJ2 ql qm qr

/-- Exact Bell-basis `J = 1` eigenvalue product `p_1 = u * v = λ_{J=0} λ_{J=2}`. -/
noncomputable def akltOverlapJ1Prod (ql qm qr : ℝ) : ℝ :=
  akltOverlapJ0 ql qm qr * akltOverlapJ2 ql qm qr

-- [helper]
lemma neg_one_third_pow_mem_range (n : ℕ) (hn : 1 ≤ n) :
    (-1 / 3 : ℝ) ≤ (-1 / 3 : ℝ) ^ n ∧ (-1 / 3 : ℝ) ^ n ≤ 1 / 9 := by
  rcases eq_or_lt_of_le hn with rfl | hGe2
  · norm_num
  · have hAbs : |(-1 / 3 : ℝ) ^ n| ≤ 1 / 9 := by
      rw [abs_pow]
      have hBase : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
      rw [hBase]
      have hPow : (1 / 3 : ℝ) ^ n ≤ (1 / 3 : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hPow; exact hPow
    rcases abs_le.mp hAbs with ⟨hLo, hHi⟩
    exact ⟨by linarith, hHi⟩

-- [helper]
lemma quadratic_root_le_of_sum_prod {s p c t : ℝ}
    (hRoot : t ^ 2 - s * t + p = 0) (hTr : s ≤ 2 * c) (hChar : 0 ≤ c ^ 2 - c * s + p) :
    t ≤ c := by
  by_contra hGt
  push Not at hGt
  have h1 : 0 < t - c := sub_pos.mpr hGt
  have h2 : 0 < t + c - s := by linarith
  have hId : (t - c) * (t + c - s) = (t ^ 2 - s * t + p) - (c ^ 2 - c * s + p) := by ring
  nlinarith

-- [helper]
lemma akltOverlap_clear_den (ql qm qr : ℝ)
    (haLM : 1 + 3 * ql * qm ≠ 0) (hbLM : 1 - ql * qm ≠ 0)
    (haMR : 1 + 3 * qm * qr ≠ 0) (hbMR : 1 - qm * qr ≠ 0) :
    let aL := 1 + 3 * ql; let bL := 1 - ql
    let aM := 1 + 3 * qm; let bM := 1 - qm
    let aR := 1 + 3 * qr; let bR := 1 - qr
    let aLM := 1 + 3 * ql * qm; let bLM := 1 - ql * qm
    let aMR := 1 + 3 * qm * qr; let bMR := 1 - qm * qr
    let D := aLM * bLM * aMR * bMR
    let D_s1 := (1 / 16 : ℝ) *
      ((aL * aM ^ 2 * bR + 2 * bL * bM ^ 2 * bR) * bLM * aMR +
       (bL * bM ^ 2 * bR) * bLM * bMR +
       (aL * bM ^ 2 * aR + 2 * bL * bM ^ 2 * aR + 2 * aL * bM ^ 2 * bR +
         2 * bL * (aM ^ 2 + bM ^ 2) * bR) * aLM * aMR +
       (bL * aM ^ 2 * aR + 2 * bL * bM ^ 2 * bR) * aLM * bMR) -
      D - qm ^ 2 * bL * bR * aLM * aMR
    D * akltOverlapJ1Sum ql qm qr = D_s1 ∧
    D * bLM * bMR * akltOverlapJ1Prod ql qm qr =
      qm ^ 4 * aL * bL ^ 2 * aR * bR ^ 2 := by
  dsimp only
  constructor
  · unfold akltOverlapJ1Sum akltOverlapJ2
    dsimp only
    field_simp [haLM, hbLM, haMR, hbMR]
  · unfold akltOverlapJ1Prod akltOverlapJ0 akltOverlapJ2
    field_simp [haLM, hbLM, haMR, hbMR]

-- [helper]
lemma aklt_m2_char_bernstein (u v : ℝ) :
    let ql := -1 / 3 + (4 / 9 : ℝ) * u
    let qr := -1 / 3 + (4 / 9 : ℝ) * v
    let aLM := 1 + 3 * ql * (1 / 9 : ℝ)
    let bLM := 1 - ql * (1 / 9 : ℝ)
    let aMR := 1 + 3 * (1 / 9 : ℝ) * qr
    let bMR := 1 - (1 / 9 : ℝ) * qr
    let D := aLM * bLM * aMR * bMR
    (1 / 49 : ℝ) ^ 2 * (D * bLM * bMR) -
    (1 / 49 : ℝ) *
      ((1 / 16 : ℝ) *
        (((1 + 3 * ql) * (1 + 3 * (1 / 9 : ℝ)) ^ 2 * (1 - qr) +
          2 * (1 - ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 - qr)) * bLM * aMR +
         ((1 - ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 - qr)) * bLM * bMR +
         ((1 + 3 * ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 - ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 + 3 * ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 - qr) +
          2 * (1 - ql) * ((1 + 3 * (1 / 9 : ℝ)) ^ 2 + (1 - (1 / 9 : ℝ)) ^ 2) * (1 - qr)) *
          aLM * aMR +
         ((1 - ql) * (1 + 3 * (1 / 9 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 - ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 - qr)) *
          aLM * bMR) -
        D - (1 / 9 : ℝ) ^ 2 * (1 - ql) * (1 - qr) * aLM * aMR) *
      (bLM * bMR) +
    (1 / 9 : ℝ) ^ 4 * (1 + 3 * ql) * (1 - ql) ^ 2 * (1 + 3 * qr) * (1 - qr) ^ 2 =
    (131072 / 387420489 : ℝ) * (1 - u) ^ 3 * (1 - v) ^ 3 +
    (163840 / 903981141 : ℝ) * (1 - u) ^ 3 * (3 * v * (1 - v) ^ 2) +
    (14958592 / 170852435649 : ℝ) * (1 - u) ^ 3 * (3 * v ^ 2 * (1 - v)) +
    (3604480 / 73222472421 : ℝ) * (1 - u) ^ 3 * v ^ 3 +
    (163840 / 903981141 : ℝ) * (3 * u * (1 - u) ^ 2) * (1 - v) ^ 3 +
    (360448 / 2711943423 : ℝ) * (3 * u * (1 - u) ^ 2) * (3 * v * (1 - v) ^ 2) +
    (425984 / 4921675101 : ℝ) * (3 * u * (1 - u) ^ 2) * (3 * v ^ 2 * (1 - v)) +
    (11190272 / 170852435649 : ℝ) * (3 * u * (1 - u) ^ 2) * v ^ 3 +
    (14958592 / 170852435649 : ℝ) * (3 * u ^ 2 * (1 - u)) * (1 - v) ^ 3 +
    (425984 / 4921675101 : ℝ) * (3 * u ^ 2 * (1 - u)) * (3 * v * (1 - v) ^ 2) +
    (4883775488 / 75345924121209 : ℝ) * (3 * u ^ 2 * (1 - u)) * (3 * v ^ 2 * (1 - v)) +
    (1820524544 / 32291110337661 : ℝ) * (3 * u ^ 2 * (1 - u)) * v ^ 3 +
    (3604480 / 73222472421 : ℝ) * u ^ 3 * (1 - v) ^ 3 +
    (11190272 / 170852435649 : ℝ) * u ^ 3 * (3 * v * (1 - v) ^ 2) +
    (1820524544 / 32291110337661 : ℝ) * u ^ 3 * (3 * v ^ 2 * (1 - v)) +
    (111607808 / 1977006755367 : ℝ) * u ^ 3 * v ^ 3 := by
  dsimp only; ring

-- [helper]
lemma aklt_m3_char_bernstein (u v : ℝ) :
    let ql := -1 / 3 + (4 / 9 : ℝ) * u
    let qr := -1 / 3 + (4 / 9 : ℝ) * v
    let aLM := 1 + 3 * ql * (-1 / 27 : ℝ)
    let bLM := 1 - ql * (-1 / 27 : ℝ)
    let aMR := 1 + 3 * (-1 / 27 : ℝ) * qr
    let bMR := 1 - (-1 / 27 : ℝ) * qr
    let D := aLM * bLM * aMR * bMR
    (1 / 400 : ℝ) ^ 2 * (D * bLM * bMR) -
    (1 / 400 : ℝ) *
      ((1 / 16 : ℝ) *
        (((1 + 3 * ql) * (1 + 3 * (-1 / 27 : ℝ)) ^ 2 * (1 - qr) +
          2 * (1 - ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 - qr)) * bLM * aMR +
         ((1 - ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 - qr)) * bLM * bMR +
         ((1 + 3 * ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 - ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 + 3 * ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 - qr) +
          2 * (1 - ql) * ((1 + 3 * (-1 / 27 : ℝ)) ^ 2 + (1 - (-1 / 27 : ℝ)) ^ 2) * (1 - qr)) *
          aLM * aMR +
         ((1 - ql) * (1 + 3 * (-1 / 27 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 - ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 - qr)) *
          aLM * bMR) -
        D - (-1 / 27 : ℝ) ^ 2 * (1 - ql) * (1 - qr) * aLM * aMR) *
      (bLM * bMR) +
    (-1 / 27 : ℝ) ^ 4 * (1 + 3 * ql) * (1 - ql) ^ 2 * (1 + 3 * qr) * (1 - qr) ^ 2 =
    (1605632 / 282429536481 : ℝ) * (1 - u) ^ 3 * (1 - v) ^ 3 +
    (1555456 / 470715894135 : ℝ) * (1 - u) ^ 3 * (3 * v * (1 - v) ^ 2) +
    (107414272 / 63546645708225 : ℝ) * (1 - u) ^ 3 * (3 * v ^ 2 * (1 - v)) +
    (33668096 / 38127987424935 : ℝ) * (1 - u) ^ 3 * v ^ 3 +
    (1555456 / 470715894135 : ℝ) * (3 * u * (1 - u) ^ 2) * (1 - v) ^ 3 +
    (3600128 / 1412147682405 : ℝ) * (3 * u * (1 - u) ^ 2) * (3 * v * (1 - v) ^ 2) +
    (181944448 / 105911076180375 : ℝ) * (3 * u * (1 - u) ^ 2) * (3 * v ^ 2 * (1 - v)) +
    (78701056 / 63546645708225 : ℝ) * (3 * u * (1 - u) ^ 2) * v ^ 3 +
    (107414272 / 63546645708225 : ℝ) * (3 * u ^ 2 * (1 - u)) * (1 - v) ^ 3 +
    (181944448 / 105911076180375 : ℝ) * (3 * u ^ 2 * (1 - u)) * (3 * v * (1 - v) ^ 2) +
    (19158953744 / 14297995284350625 : ℝ) * (3 * u ^ 2 * (1 - u)) * (3 * v ^ 2 * (1 - v)) +
    (9538548544 / 8578797170610375 : ℝ) * (3 * u ^ 2 * (1 - u)) * v ^ 3 +
    (33668096 / 38127987424935 : ℝ) * u ^ 3 * (1 - v) ^ 3 +
    (78701056 / 63546645708225 : ℝ) * u ^ 3 * (3 * v * (1 - v) ^ 2) +
    (9538548544 / 8578797170610375 : ℝ) * u ^ 3 * (3 * v ^ 2 * (1 - v)) +
    (5427500288 / 5147278302366225 : ℝ) * u ^ 3 * v ^ 3 := by
  dsimp only; ring

-- [helper]
lemma aklt_overlap_m2_uniform_bound {ql qr : ℝ}
    (hL0 : (-1 / 3 : ℝ) ≤ ql) (hL1 : ql ≤ 1 / 9)
    (hR0 : (-1 / 3 : ℝ) ≤ qr) (hR1 : qr ≤ 1 / 9) :
    akltOverlapJ2 ql (1 / 9) qr ≤ 1 / 49 ∧
    akltOverlapJ0 ql (1 / 9) qr ≤ 1 / 49 ∧
    (∀ t : ℝ, t ^ 2 - akltOverlapJ1Sum ql (1 / 9) qr * t +
      akltOverlapJ1Prod ql (1 / 9) qr = 0 → t ≤ 1 / 49) := by
  set u : ℝ := (9 / 4 : ℝ) * (ql + 1 / 3)
  set v : ℝ := (9 / 4 : ℝ) * (qr + 1 / 3)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1 - u := by dsimp [u]; linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : 0 ≤ 1 - v := by dsimp [v]; linarith
  have hql : ql = -1 / 3 + (4 / 9 : ℝ) * u := by dsimp [u]; ring
  have hqr : qr = -1 / 3 + (4 / 9 : ℝ) * v := by dsimp [v]; ring
  have haLM : (0 : ℝ) < 1 + 3 * ql * (1 / 9) := by nlinarith
  have hbLM : (0 : ℝ) < 1 - ql * (1 / 9) := by nlinarith
  have haMR : (0 : ℝ) < 1 + 3 * (1 / 9) * qr := by nlinarith
  have hbMR : (0 : ℝ) < 1 - (1 / 9) * qr := by nlinarith
  have hJ2 : akltOverlapJ2 ql (1 / 9) qr ≤ 1 / 49 := by
    unfold akltOverlapJ2
    rw [div_le_iff₀ (mul_pos hbLM hbMR)]
    have hDiff :
        (1 / 49 : ℝ) * ((1 - ql * (1 / 9)) * (1 - (1 / 9) * qr)) -
          (1 / 9 : ℝ) ^ 2 * (1 - ql) * (1 - qr) =
        (32 / 5103 : ℝ) * (1 - u) * v + (32 / 5103 : ℝ) * u * (1 - v) +
          (1088 / 107163 : ℝ) * u * v := by
      rw [hql, hqr]; ring
    have hPos : 0 ≤ (32 / 5103 : ℝ) * (1 - u) * v + (32 / 5103 : ℝ) * u * (1 - v) +
        (1088 / 107163 : ℝ) * u * v := by positivity
    linarith
  have hJ0 : akltOverlapJ0 ql (1 / 9) qr ≤ 1 / 49 := by
    unfold akltOverlapJ0
    have hDenPos : 0 < (1 + 3 * ql * (1 / 9)) * (1 - ql * (1 / 9)) *
        (1 + 3 * (1 / 9) * qr) * (1 - (1 / 9) * qr) := by positivity
    rw [div_le_iff₀ hDenPos]
    have hOneSide : ∀ q : ℝ, (-1 / 3 : ℝ) ≤ q → q ≤ 1 / 9 →
        0 ≤ (1 + 3 * q) * (1 - q) ∧
        (1 + 3 * q) * (1 - q) ≤ (81 / 70 : ℝ) * ((1 + 3 * q * (1 / 9)) * (1 - q * (1 / 9))) := by
      intro q hq0 hq1
      refine ⟨by nlinarith, ?_⟩
      have hFact : (81 / 70 : ℝ) * ((1 + 3 * q * (1 / 9)) * (1 - q * (1 / 9))) -
          (1 + 3 * q) * (1 - q) =
          (1 / 9 - q) * ((99 / 70 : ℝ) - (207 / 70) * q) := by ring
      have hNonneg : 0 ≤ (1 / 9 - q) * ((99 / 70 : ℝ) - (207 / 70) * q) := by nlinarith
      linarith
    have hL := hOneSide ql hL0 hL1
    have hR := hOneSide qr hR0 hR1
    have hReq : (1 + 3 * qr * (1 / 9)) * (1 - qr * (1 / 9)) =
        (1 + 3 * (1 / 9) * qr) * (1 - (1 / 9) * qr) := by ring
    have hProd := mul_le_mul hL.2 hR.2 hR.1 (by positivity)
    rw [hReq] at hProd
    have hScal : (1 / 9 : ℝ) ^ 2 * ((81 / 70 : ℝ) * (81 / 70)) ≤ 1 / 49 := by norm_num
    nlinarith
  have hClr := akltOverlap_clear_den ql (1 / 9) qr haLM.ne' hbLM.ne' haMR.ne' hbMR.ne'
  set D : ℝ := (1 + 3 * ql * (1 / 9)) * (1 - ql * (1 / 9)) *
      (1 + 3 * (1 / 9) * qr) * (1 - (1 / 9) * qr)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hTr : akltOverlapJ1Sum ql (1 / 9) qr ≤ 2 * (1 / 49 : ℝ) := by
    suffices hNum : 0 ≤ D * (2 * (1 / 49 : ℝ) - akltOverlapJ1Sum ql (1 / 9) qr) by nlinarith
    have hMul : D * (2 * (1 / 49 : ℝ) - akltOverlapJ1Sum ql (1 / 9) qr) =
        2 * (1 / 49 : ℝ) * D - D * akltOverlapJ1Sum ql (1 / 9) qr := by ring
    rw [hMul, hClr.1]
    have hId :
        2 * (1 / 49 : ℝ) * D -
          ((1 / 16 : ℝ) *
            (((1 + 3 * ql) * (1 + 3 * (1 / 9 : ℝ)) ^ 2 * (1 - qr) +
              2 * (1 - ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 - qr)) * (1 - ql * (1 / 9)) * (1 + 3 * (1 / 9) * qr) +
             ((1 - ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 - qr)) * (1 - ql * (1 / 9)) * (1 - (1 / 9) * qr) +
             ((1 + 3 * ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 + 3 * qr) +
              2 * (1 - ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 + 3 * qr) +
              2 * (1 + 3 * ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 - qr) +
              2 * (1 - ql) * ((1 + 3 * (1 / 9 : ℝ)) ^ 2 + (1 - (1 / 9 : ℝ)) ^ 2) * (1 - qr)) *
              (1 + 3 * ql * (1 / 9)) * (1 + 3 * (1 / 9) * qr) +
             ((1 - ql) * (1 + 3 * (1 / 9 : ℝ)) ^ 2 * (1 + 3 * qr) +
              2 * (1 - ql) * (1 - (1 / 9 : ℝ)) ^ 2 * (1 - qr)) *
              (1 + 3 * ql * (1 / 9)) * (1 - (1 / 9) * qr)) -
            D - (1 / 9 : ℝ) ^ 2 * (1 - ql) * (1 - qr) * (1 + 3 * ql * (1 / 9)) * (1 + 3 * (1 / 9) * qr)) =
        (17408 / 531441 : ℝ) * (1 - u) ^ 2 * (1 - v) ^ 2 +
        (261376 / 11160261 : ℝ) * (1 - u) ^ 2 * (2 * v * (1 - v)) +
        (103424 / 4782969 : ℝ) * (1 - u) ^ 2 * v ^ 2 +
        (261376 / 11160261 : ℝ) * (2 * u * (1 - u)) * (1 - v) ^ 2 +
        (3524096 / 234365481 : ℝ) * (2 * u * (1 - u)) * (2 * v * (1 - v)) +
        (1495552 / 100442349 : ℝ) * (2 * u * (1 - u)) * v ^ 2 +
        (103424 / 4782969 : ℝ) * u ^ 2 * (1 - v) ^ 2 +
        (1495552 / 100442349 : ℝ) * u ^ 2 * (2 * v * (1 - v)) +
        (677888 / 43046721 : ℝ) * u ^ 2 * v ^ 2 := by
      dsimp [D]; rw [hql, hqr]; ring
    rw [hId]; positivity
  have hChar :
      0 ≤ (1 / 49 : ℝ) ^ 2 - (1 / 49 : ℝ) * akltOverlapJ1Sum ql (1 / 9) qr +
        akltOverlapJ1Prod ql (1 / 9) qr := by
    have hD2pos : 0 < D * (1 - ql * (1 / 9)) * (1 - (1 / 9) * qr) := by positivity
    suffices hNum :
        0 ≤ (D * (1 - ql * (1 / 9)) * (1 - (1 / 9) * qr)) *
            ((1 / 49 : ℝ) ^ 2 - (1 / 49 : ℝ) * akltOverlapJ1Sum ql (1 / 9) qr +
              akltOverlapJ1Prod ql (1 / 9) qr) by
      nlinarith
    have hMul :
        (D * (1 - ql * (1 / 9)) * (1 - (1 / 9) * qr)) *
            ((1 / 49 : ℝ) ^ 2 - (1 / 49 : ℝ) * akltOverlapJ1Sum ql (1 / 9) qr +
              akltOverlapJ1Prod ql (1 / 9) qr) =
        (1 / 49 : ℝ) ^ 2 * (D * (1 - ql * (1 / 9)) * (1 - (1 / 9) * qr)) -
        (1 / 49 : ℝ) * (D * akltOverlapJ1Sum ql (1 / 9) qr) * ((1 - ql * (1 / 9)) * (1 - (1 / 9) * qr)) +
        D * (1 - ql * (1 / 9)) * (1 - (1 / 9) * qr) * akltOverlapJ1Prod ql (1 / 9) qr := by ring
    rw [hMul, hClr.1, hClr.2]
    dsimp only [D]
    rw [hql, hqr]
    rw [aklt_m2_char_bernstein u v]
    positivity
  exact ⟨hJ2, hJ0, fun t hRoot => quadratic_root_le_of_sum_prod hRoot hTr hChar⟩

-- [helper]
lemma aklt_overlap_m3_uniform_bound {ql qr : ℝ}
    (hL0 : (-1 / 3 : ℝ) ≤ ql) (hL1 : ql ≤ 1 / 9)
    (hR0 : (-1 / 3 : ℝ) ≤ qr) (hR1 : qr ≤ 1 / 9) :
    akltOverlapJ2 ql (-1 / 27) qr ≤ 1 / 400 ∧
    akltOverlapJ0 ql (-1 / 27) qr ≤ 1 / 400 ∧
    (∀ t : ℝ, t ^ 2 - akltOverlapJ1Sum ql (-1 / 27) qr * t +
      akltOverlapJ1Prod ql (-1 / 27) qr = 0 → t ≤ 1 / 400) := by
  set u : ℝ := (9 / 4 : ℝ) * (ql + 1 / 3)
  set v : ℝ := (9 / 4 : ℝ) * (qr + 1 / 3)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1 - u := by dsimp [u]; linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : 0 ≤ 1 - v := by dsimp [v]; linarith
  have hql : ql = -1 / 3 + (4 / 9 : ℝ) * u := by dsimp [u]; ring
  have hqr : qr = -1 / 3 + (4 / 9 : ℝ) * v := by dsimp [v]; ring
  have haLM : (0 : ℝ) < 1 + 3 * ql * (-1 / 27) := by nlinarith
  have hbLM : (0 : ℝ) < 1 - ql * (-1 / 27) := by nlinarith
  have haMR : (0 : ℝ) < 1 + 3 * (-1 / 27) * qr := by nlinarith
  have hbMR : (0 : ℝ) < 1 - (-1 / 27) * qr := by nlinarith
  have hJ2 : akltOverlapJ2 ql (-1 / 27) qr ≤ 1 / 400 := by
    unfold akltOverlapJ2
    rw [div_le_iff₀ (mul_pos hbLM hbMR)]
    have hDiff :
        (1 / 400 : ℝ) * ((1 - ql * (-1 / 27)) * (1 - (-1 / 27) * qr)) -
          (-1 / 27 : ℝ) ^ 2 * (1 - ql) * (1 - qr) =
        (28 / 32805 : ℝ) * (1 - u) * v + (28 / 32805 : ℝ) * u * (1 - v) +
          (707 / 492075 : ℝ) * u * v := by
      rw [hql, hqr]; ring
    have hPos : 0 ≤ (28 / 32805 : ℝ) * (1 - u) * v + (28 / 32805 : ℝ) * u * (1 - v) +
        (707 / 492075 : ℝ) * u * v := by positivity
    linarith
  have hJ0 : akltOverlapJ0 ql (-1 / 27) qr ≤ 1 / 400 := by
    unfold akltOverlapJ0
    have hDenPos : 0 < (1 + 3 * ql * (-1 / 27)) * (1 - ql * (-1 / 27)) *
        (1 + 3 * (-1 / 27) * qr) * (1 - (-1 / 27) * qr) := by positivity
    rw [div_le_iff₀ hDenPos]
    have hProdL : (1 + 3 * ql) * (1 - ql) ≤ 4 / 3 := by nlinarith
    have hProdR : (1 + 3 * qr) * (1 - qr) ≤ 4 / 3 := by nlinarith
    have hProdR0 : 0 ≤ (1 + 3 * qr) * (1 - qr) := by nlinarith
    have hNumLe : (-1 / 27 : ℝ) ^ 2 * (1 + 3 * ql) * (1 - ql) * (1 + 3 * qr) * (1 - qr) ≤
        (-1 / 27 : ℝ) ^ 2 * (4 / 3) * (4 / 3) := by
      have hMul := mul_le_mul hProdL hProdR hProdR0 (by norm_num)
      linarith
    have hDenGe : (80 / 81 : ℝ) * (80 / 81) * (80 / 81) * (80 / 81) ≤
        (1 + 3 * ql * (-1 / 27)) * (1 - ql * (-1 / 27)) *
          (1 + 3 * (-1 / 27) * qr) * (1 - (-1 / 27) * qr) := by
      have h1 : (80 / 81 : ℝ) ≤ 1 + 3 * ql * (-1 / 27) := by linarith
      have h2 : (80 / 81 : ℝ) ≤ 1 - ql * (-1 / 27) := by linarith
      have h3 : (80 / 81 : ℝ) ≤ 1 + 3 * (-1 / 27) * qr := by linarith
      have h4 : (80 / 81 : ℝ) ≤ 1 - (-1 / 27) * qr := by linarith
      have h12 : (80 / 81 : ℝ) * (80 / 81) ≤ (1 + 3 * ql * (-1 / 27)) * (1 - ql * (-1 / 27)) :=
        mul_le_mul h1 h2 (by norm_num) (le_of_lt haLM)
      have h34 : (80 / 81 : ℝ) * (80 / 81) ≤ (1 + 3 * (-1 / 27) * qr) * (1 - (-1 / 27) * qr) :=
        mul_le_mul h3 h4 (by norm_num) (le_of_lt haMR)
      have h1234 := mul_le_mul h12 h34 (by norm_num) (by positivity)
      linarith
    nlinarith
  have hClr := akltOverlap_clear_den ql (-1 / 27) qr haLM.ne' hbLM.ne' haMR.ne' hbMR.ne'
  set D : ℝ := (1 + 3 * ql * (-1 / 27)) * (1 - ql * (-1 / 27)) *
      (1 + 3 * (-1 / 27) * qr) * (1 - (-1 / 27) * qr)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hTr : akltOverlapJ1Sum ql (-1 / 27) qr ≤ 2 * (1 / 400 : ℝ) := by
    suffices hNum : 0 ≤ D * (2 * (1 / 400 : ℝ) - akltOverlapJ1Sum ql (-1 / 27) qr) by nlinarith
    have hMul : D * (2 * (1 / 400 : ℝ) - akltOverlapJ1Sum ql (-1 / 27) qr) =
        2 * (1 / 400 : ℝ) * D - D * akltOverlapJ1Sum ql (-1 / 27) qr := by ring
    rw [hMul, hClr.1]
    have hId :
        2 * (1 / 400 : ℝ) * D -
          ((1 / 16 : ℝ) *
            (((1 + 3 * ql) * (1 + 3 * (-1 / 27 : ℝ)) ^ 2 * (1 - qr) +
              2 * (1 - ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 - qr)) * (1 - ql * (-1 / 27)) * (1 + 3 * (-1 / 27) * qr) +
             ((1 - ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 - qr)) * (1 - ql * (-1 / 27)) * (1 - (-1 / 27) * qr) +
             ((1 + 3 * ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 + 3 * qr) +
              2 * (1 - ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 + 3 * qr) +
              2 * (1 + 3 * ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 - qr) +
              2 * (1 - ql) * ((1 + 3 * (-1 / 27 : ℝ)) ^ 2 + (1 - (-1 / 27 : ℝ)) ^ 2) * (1 - qr)) *
              (1 + 3 * ql * (-1 / 27)) * (1 + 3 * (-1 / 27) * qr) +
             ((1 - ql) * (1 + 3 * (-1 / 27 : ℝ)) ^ 2 * (1 + 3 * qr) +
              2 * (1 - ql) * (1 - (-1 / 27 : ℝ)) ^ 2 * (1 - qr)) *
              (1 + 3 * ql * (-1 / 27)) * (1 - (-1 / 27) * qr)) -
            D - (-1 / 27 : ℝ) ^ 2 * (1 - ql) * (1 - qr) * (1 + 3 * ql * (-1 / 27)) * (1 + 3 * (-1 / 27) * qr)) =
        (213248 / 43046721 : ℝ) * (1 - u) ^ 2 * (1 - v) ^ 2 +
        (2214464 / 645700815 : ℝ) * (1 - u) ^ 2 * (2 * v * (1 - v)) +
        (1121792 / 387420489 : ℝ) * (1 - u) ^ 2 * v ^ 2 +
        (2214464 / 645700815 : ℝ) * (2 * u * (1 - u)) * (1 - v) ^ 2 +
        (22726088 / 9685512225 : ℝ) * (2 * u * (1 - u)) * (2 * v * (1 - v)) +
        (12324032 / 5811307335 : ℝ) * (2 * u * (1 - u)) * v ^ 2 +
        (1121792 / 387420489 : ℝ) * u ^ 2 * (1 - v) ^ 2 +
        (12324032 / 5811307335 : ℝ) * u ^ 2 * (2 * v * (1 - v)) +
        (7142912 / 3486784401 : ℝ) * u ^ 2 * v ^ 2 := by
      dsimp [D]; rw [hql, hqr]; ring
    rw [hId]; positivity
  have hChar :
      0 ≤ (1 / 400 : ℝ) ^ 2 - (1 / 400 : ℝ) * akltOverlapJ1Sum ql (-1 / 27) qr +
        akltOverlapJ1Prod ql (-1 / 27) qr := by
    have hD2pos : 0 < D * (1 - ql * (-1 / 27)) * (1 - (-1 / 27) * qr) := by positivity
    suffices hNum :
        0 ≤ (D * (1 - ql * (-1 / 27)) * (1 - (-1 / 27) * qr)) *
            ((1 / 400 : ℝ) ^ 2 - (1 / 400 : ℝ) * akltOverlapJ1Sum ql (-1 / 27) qr +
              akltOverlapJ1Prod ql (-1 / 27) qr) by
      nlinarith
    have hMul :
        (D * (1 - ql * (-1 / 27)) * (1 - (-1 / 27) * qr)) *
            ((1 / 400 : ℝ) ^ 2 - (1 / 400 : ℝ) * akltOverlapJ1Sum ql (-1 / 27) qr +
              akltOverlapJ1Prod ql (-1 / 27) qr) =
        (1 / 400 : ℝ) ^ 2 * (D * (1 - ql * (-1 / 27)) * (1 - (-1 / 27) * qr)) -
        (1 / 400 : ℝ) * (D * akltOverlapJ1Sum ql (-1 / 27) qr) * ((1 - ql * (-1 / 27)) * (1 - (-1 / 27) * qr)) +
        D * (1 - ql * (-1 / 27)) * (1 - (-1 / 27) * qr) * akltOverlapJ1Prod ql (-1 / 27) qr := by ring
    rw [hMul, hClr.1, hClr.2]
    dsimp only [D]
    rw [hql, hqr]
    rw [aklt_m3_char_bernstein u v]
    positivity
  exact ⟨hJ2, hJ0, fun t hRoot => quadratic_root_le_of_sum_prod hRoot hTr hChar⟩

/-- **Headline Theorem 4 (Periodic LTI-SDP / Knabe Duality, Weighted Martingale Gap, and Exact AKLT Overlap Bounds).**

Scope: Proves (1) exact Gram / `LDL^T` positive-semidefiniteness soundness over `ℝ`,
(2) positivity of products of commuting orthogonal projections (`P Q = (Q P)^T (Q P) ⪰ 0`),
(3) unconditional uniform periodic spectral gap `E ≥ δ` over `ZMod N` from any shifted local
LTI-SDP cluster certificate `S_{n,x} ⪰ 0` (via exact ring telescoping `∑ (G_x - G_{x+1}) = 0`),
(4) the complete Cauchy-Schwarz Nachtergaele Martingale uniform open-chain spectral gap theorem
`⟨v, H v⟩ ≥ (γ_blk / c_ov) (1 - √2 ε)^2 ‖v‖^2` for arbitrary overlap multiplicity `c_ov > 0`
(covering both unweighted `c_ov = 2` and half-weighted overlap `c_ov = 1`), and
(5) exact analytical bivariate Bernstein proofs that every Bell-basis eigenvalue of the AKLT
overlap operator `P_A P_B P_A - P_{AB}` is uniformly bounded by `(1 / 7)^2` (`m = 2`) and
`(1 / 20)^2` (`m = 3`) for ALL boundary chain lengths `l, r ≥ 1`.

Does not prove: Automatic computer-free construction of the optimal `n = 6` RKSB dual gauge `G`
or block eigenvalues `γ_blk` (which are computed and certified by outward-rounded `BigRational`
`LDL^T` and Weyl Cholesky residuals in the companion Rust suite). -/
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
      dotProduct v_open (H_open.mulVec v_open)) ∧
    (∀ l r : ℕ, 1 ≤ l → 1 ≤ r →
      (akltOverlapJ2 ((-1 / 3 : ℝ) ^ l) (1 / 9) ((-1 / 3 : ℝ) ^ r) ≤ 1 / 49 ∧
        akltOverlapJ0 ((-1 / 3 : ℝ) ^ l) (1 / 9) ((-1 / 3 : ℝ) ^ r) ≤ 1 / 49 ∧
        ∀ t : ℝ, t ^ 2 - akltOverlapJ1Sum ((-1 / 3 : ℝ) ^ l) (1 / 9) ((-1 / 3 : ℝ) ^ r) * t +
          akltOverlapJ1Prod ((-1 / 3 : ℝ) ^ l) (1 / 9) ((-1 / 3 : ℝ) ^ r) = 0 → t ≤ 1 / 49) ∧
      (akltOverlapJ2 ((-1 / 3 : ℝ) ^ l) (-1 / 27) ((-1 / 3 : ℝ) ^ r) ≤ 1 / 400 ∧
        akltOverlapJ0 ((-1 / 3 : ℝ) ^ l) (-1 / 27) ((-1 / 3 : ℝ) ^ r) ≤ 1 / 400 ∧
        ∀ t : ℝ, t ^ 2 - akltOverlapJ1Sum ((-1 / 3 : ℝ) ^ l) (-1 / 27) ((-1 / 3 : ℝ) ^ r) * t +
          akltOverlapJ1Prod ((-1 / 3 : ℝ) ^ l) (-1 / 27) ((-1 / 3 : ℝ) ^ r) = 0 → t ≤ 1 / 400)) :=
  ⟨isPSD_of_gram_sum w u hw,
   isPSD_commuting_proj_mul P Q hPsym hQsym hPid hQid hComm,
   fun v E hEig hN hE =>
     periodic_ring_lti_sdp_gap h G S_cert tail δ hDecomp hCertPSD hTailPSD v E hEig hN hE,
   martingale_cauchy_schwarz_open_gap H_open E_inc g_blk γ_blk c_ov ε hc hγ hε0 hεLt v_open
     hSumE hEorth hgSym hMartLoc hOv hCov,
   fun l r hl hr =>
     ⟨aklt_overlap_m2_uniform_bound (neg_one_third_pow_mem_range l hl).1
        (neg_one_third_pow_mem_range l hl).2 (neg_one_third_pow_mem_range r hr).1
        (neg_one_third_pow_mem_range r hr).2,
      aklt_overlap_m3_uniform_bound (neg_one_third_pow_mem_range l hl).1
        (neg_one_third_pow_mem_range l hl).2 (neg_one_third_pow_mem_range r hr).1
        (neg_one_third_pow_mem_range r hr).2⟩⟩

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

/-- Exact bare Gaussian-erfc + 1D single-cut Duhamel Lieb-Robinson + AKLT MPS LTQO
    linear contraction envelope under the left-endpoint norm `‖W‖_κ`:
    `η_bare(γ_eff, σ, J_c, T, κ, b) = exp(2 κ b) * (exp(-σ² γ_eff² / 2) + 2 √(2 / π) (σ / T) exp(-T² / (2 σ²)) + 8 / 3^b) + 2 exp(κ (2b + 1)) (2 J_c T)^{b+1} / (b+1)!`. -/
noncomputable def gaussianLrContraction (γ_eff σ J_c T κ : ℝ) (b : ℕ) : ℝ :=
  Real.exp (2 * κ * (b : ℝ)) *
    (Real.exp (-(σ ^ 2 * γ_eff ^ 2) / 2) +
      2 * Real.sqrt (2 / Real.pi) * (σ / T) * Real.exp (-(T ^ 2) / (2 * σ ^ 2)) +
      8 / (3 : ℝ) ^ b) +
  2 * Real.exp (κ * ((2 * b + 1 : ℕ) : ℝ)) *
    (((2 * J_c * T) ^ (b + 1)) / ((b + 1).factorial : ℝ))

/-- Closed-form multi-scale Cauchy-Kovalevskaya Lie-Schwinger contraction hypothesis structure
    (including explicit diagonal broadening factor `B_D` and `1 + C_BCH r_1 / (1 - r_1)`). -/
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
  B_D : ℝ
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
  hBD : 0 < B_D
  hCBCH : 0 ≤ C_BCH
  hE1 : 0 ≤ E_1
  hαS1 : 0 ≤ α_step1

/-- Scale-1 BCH contraction ratio `r_1 = 2 exp(-κ_inf) M_S E_1 / ((1 - τ) (κ_0 - κ_inf))`. -/
noncomputable def LieSchwingerContractionSpec.r1 (s : LieSchwingerContractionSpec) : ℝ :=
  2 * Real.exp (-s.κ_inf) * s.M_S * s.E_1 / ((1 - s.τ) * (s.κ_0 - s.κ_inf))

/-- Cumulative relative-form bound
    `α_tot = α_step1 + (exp(-κ_inf) / (e κ_inf γ_open)) * B_D * (1 + C_BCH r_1 / (1 - r_1)) * E_1 / (1 - ρ)`,
    valid for all `C_BCH ≥ 0` and explicit buffer broadening factor `B_D > 0`. -/
noncomputable def LieSchwingerContractionSpec.alphaTot (s : LieSchwingerContractionSpec) : ℝ :=
  s.α_step1 +
    (Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open)) *
      (s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ))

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

/-- **Headline Theorem 5 (Zero-Hidden-Constant 1D Cauchy-Kovalevskaya Stirling-BCH Scalar Stability).**

Scope: Proves completely from first principles with ZERO hidden constants:
(1) exact 1D left-endpoint overlap Cauchy-Kovalevskaya weighted commutator bound
    `2 (k + m - 1) e^{κ' (k + m - 1)} a b ≤ (2 e^{-κ} / (e (κ - κ'))) (e^{κ k} a) (e^{κ m} b)`;
(2) exact Stirling-BCH domination `p^p / (p! e^p) ≤ 1` for all `p : ℕ`;
(3) exact relative-form weight bound `(n - 1) e^{-κ n} ≤ e^{-κ} / (e κ)` for all `n ≥ 2`;
(4) exact multi-scale geometric induction: whenever `r_1 < 1/2`, `η_lin + C_BCH r_1 / (1 - r_1) ≤ ρ`,
    and `α_tot ≤ α_cap < 1`, EVERY scale `j : ℕ` satisfies `κ_j > κ_inf`,
    `0 ≤ E_j ≤ E_1 ρ^j`, `r_j ≤ r_1 (ρ / τ)^j < 1/2`, finite partial diagonal relative-form sums
    (weighted by `B_D * (1 + C_BCH r_1 / (1 - r_1))`) stay uniformly bounded by
    `α_tot ≤ α_cap < 1`, and the scalar gap retention factor satisfies
    `(1 - α_tot) Δ_0 ≥ (1 - α_cap) Δ_0 > 0`.

Does not prove: The operator-algebraic conjugation bridge `e^{ad_S}` on finite and infinite spin
chains (proved analytically in Section 6 of the paper using the left-endpoint interaction norm and
1D single-cut Duhamel Lieb-Robinson bound). -/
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
        (∑ j ∈ Finset.range M, s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.errorSeq j) ≤
          s.alphaTot) ∧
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
        (∑ j ∈ Finset.range M, s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.errorSeq j) ≤
          s.alphaTot := by
    intro M
    unfold LieSchwingerContractionSpec.alphaTot
    have h1R1 : 0 < 1 - s.r1 := by linarith
    have h1Rho : 0 < 1 - s.ρ := sub_pos.mpr (lt_trans s.hρτ s.hτ1)
    have hScaleNonneg : 0 ≤ s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) := by
      have hFrac0 : 0 ≤ s.C_BCH * s.r1 / (1 - s.r1) :=
        div_nonneg (mul_nonneg s.hCBCH hr1Nonneg) (le_of_lt h1R1)
      exact mul_nonneg (le_of_lt s.hBD) (by linarith)
    have hSumLe :
        (∑ j ∈ Finset.range M, s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.errorSeq j) ≤
          s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ) := by
      calc (∑ j ∈ Finset.range M, s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.errorSeq j)
          ≤ ∑ j ∈ Finset.range M, s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * (s.E_1 * s.ρ ^ j) := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hInd j).2.2.1 hScaleNonneg
        _ = (s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1) * ∑ j ∈ Finset.range M, s.ρ ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1) * (1 / (1 - s.ρ)) := by
            have hGeom : (1 - s.ρ) * (∑ j ∈ Finset.range M, s.ρ ^ j) = 1 - s.ρ ^ M := by
              clear hInd hdkPos hr1Nonneg hRatioLe1 hRatioNonneg h1R1 hScaleNonneg
              induction M with
              | zero => simp
              | succ k ih =>
                rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
                ring
            have hPow0 : 0 ≤ s.ρ ^ M := pow_nonneg (le_of_lt s.hρ0) M
            have hSumBd : (∑ j ∈ Finset.range M, s.ρ ^ j) ≤ 1 / (1 - s.ρ) := by
              rw [le_div_iff₀ h1Rho]
              nlinarith [hGeom, hPow0]
            exact mul_le_mul_of_nonneg_left hSumBd (mul_nonneg hScaleNonneg s.hE1)
        _ = s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ) := by
            field_simp [ne_of_gt h1Rho]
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
lemma exp_ge_quartic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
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
  have h4 :=
    Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
      (fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24))
      (fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) (by simp)
      (fun t => by
        have hd := (Real.hasDerivAt_exp t).sub
          (((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 6)).add
              ((hasDerivAt_pow 4 t).div_const 24))
        refine hd.congr_deriv ?_; simp; ring) h3 x hx
  linarith

-- [helper]
lemma exp_one_ge_27_div_10 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
  have h := exp_ge_quartic_of_nonneg (x := (1 : ℝ)) (by norm_num)
  norm_num at h; linarith

-- [helper]
lemma exp_neg_le_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg]
  exact inv_le_one_of_one_le₀ (Real.one_le_exp hx)

-- [helper]
lemma exp_ge_quad_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := exp_ge_quartic_of_nonneg hx
  have h34 : 0 ≤ x ^ 3 / 6 + x ^ 4 / 24 := by positivity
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
lemma exp_le_inv_cubic_of_pos {x : ℝ} (hx0 : 0 ≤ x)
    (hPos : 0 < 1 - x + x ^ 2 / 2 - x ^ 3 / 6) :
    Real.exp x ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6)⁻¹ := by
  have h := inv_anti₀ hPos (exp_neg_ge_cubic_of_nonneg hx0)
  rwa [Real.exp_neg, inv_inv] at h

-- [helper]
lemma sqrt_two_div_pi_le_four_fifths : Real.sqrt (2 / Real.pi) ≤ 4 / 5 := by
  have hPi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hDiv : 2 / Real.pi ≤ (4 / 5 : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hDiv⟩

-- [helper]
lemma exp_52_div_5_le_34500 : Real.exp (52 / 5 : ℝ) ≤ 34500 := by
  have h1 : Real.exp (13 / 40 : ℝ) ≤ 277 / 200 := by
    have h := exp_le_inv_cubic_of_pos (x := (13 / 40 : ℝ)) (by norm_num) (by norm_num)
    have hNum : (1 - (13 / 40 : ℝ) + (13 / 40 : ℝ) ^ 2 / 2 - (13 / 40 : ℝ) ^ 3 / 6)⁻¹ ≤ 277 / 200 := by
      norm_num
    linarith
  have hSq : ∀ {a B : ℝ}, Real.exp a ≤ B → Real.exp (2 * a) ≤ B ^ 2 := fun {a B} h => by
    have hEq : Real.exp (2 * a) = (Real.exp a) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    rw [hEq]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h 2
  have h2 : Real.exp (13 / 20 : ℝ) ≤ 192 / 100 := by
    have := hSq h1; norm_num at this ⊢; linarith
  have h4 : Real.exp (13 / 10 : ℝ) ≤ 369 / 100 := by
    have := hSq h2; norm_num at this ⊢; linarith
  have h8 : Real.exp (13 / 5 : ℝ) ≤ 1362 / 100 := by
    have := hSq h4; norm_num at this ⊢; linarith
  have h16 : Real.exp (26 / 5 : ℝ) ≤ 18551 / 100 := by
    have := hSq h8; norm_num at this ⊢; linarith
  have h32 := hSq h16
  norm_num at h32 ⊢; exact h32.trans (by norm_num)

/-- Exact complete all-orders Step-1 (`|I| = 6`) BCH contraction ratio `r_{s1}(λ)` at pre-decay
    `κ_pre = κ_0 + δκ_s1`, using outward-rounded Rust-certified `‖s_{1,6}‖ ≤ 1681/10000`. -/
noncomputable def step1BchRatio (lam k0 dk_s1 : ℝ) : ℝ :=
  2 * Real.exp (-k0) * lam * (1681 / 10000) * Real.exp (6 * (k0 + dk_s1)) / dk_s1

/-- Complete all-orders Step-1 (`|I| = 6`) off-diagonal + LTQO + `O(λ^2)` (7 + 11 + 24 overlaps at
    lengths 7, 11, 12) + `O(λ^3+)` (all `p ≥ 2` BCH terms) remainder `E_1(λ)` under the
    left-endpoint norm at decay `κ_0`. -/
noncomputable def step1CompleteE1 (lam k0 dk_s1 : ℝ) : ℝ :=
  let kpre := k0 + dk_s1
  let r_s1 := step1BchRatio lam k0 dk_s1
  let e1_lin := lam * ((73 / 10000) * Real.exp (6 * k0) + 2 * (347 / 10000) * Real.exp (7 * k0))
  let e1_quad := lam ^ 2 *
    ((1 / 2) * (74 / 100) * Real.exp (7 * k0) +
     11 * (1681 / 10000) * (2 / 3) * Real.exp (11 * k0) +
     24 * (1681 / 10000) * (1395 / 10000) * Real.exp (12 * k0))
  let v_kpre := (2 / 3) * Real.exp (2 * kpre)
  let r1_kpre := (2 / 3) * Real.exp (6 * kpre) + 2 * (1395 / 10000) * Real.exp (7 * kpre)
  e1_lin + e1_quad + lam * (v_kpre + r1_kpre / 3) * (r_s1 ^ 2 / (1 - r_s1))

/-- Exact finite-range Step-1 `Q`-diagonal relative-form bound `α_step1(λ)` (`d_0` length 6 +
    `b_L^{QQ} + b_R^{QQ}` length 7, covering 5 and 12 bonds respectively). -/
noncomputable def step1Alpha (lam gamma_open : ℝ) : ℝ :=
  lam * (5 * (671 / 1000) + 12 * (1392 / 10000)) / gamma_open

/-- Exact finite-range Step-1 `Q`-diagonal norm `‖D^{(1)}‖_{κ_0}`. -/
noncomputable def step1D1Norm (lam k0 : ℝ) : ℝ :=
  lam * ((671 / 1000) * Real.exp (6 * k0) + 2 * (1392 / 10000) * Real.exp (7 * k0))

/-- Exact finite-range Step-1 boundary-straddling sum `∑ (|K| - 1) e^{κ_0 |K|} ‖D^{(1)}_K‖`. -/
noncomputable def step1D1Straddle (lam k0 : ℝ) : ℝ :=
  lam * (5 * (671 / 1000) * Real.exp (6 * k0) + 12 * (1392 / 10000) * Real.exp (7 * k0))

/-- Total all-scales unconditional dressed Gaussian-LR linear contraction rate `η_lin^{tot}(λ)`
    combining `gaussianLrContraction` (bare spectral + cutoff + AKLT LTQO `8/3^b` + 1D single-cut
    Duhamel) + Piece 2 dressed Duhamel correction (`e^{2 T}`) + Piece 3 uniform exterior
    diagonal straddling correction at `b = 34, σ = 13/5, T = 26/5, κ_1 = 1/1000, κ_∞ = 1/4000,
    ρ = 17/20, τ = 37/40, γ_open = 2/5, α_cap = 1/50, γ_eff = 49/125`. -/
noncomputable def akltUnconditionalEtaTot (lam : ℝ) : ℝ :=
  let k1 : ℝ := 1 / 1000
  let kinf : ℝ := 1 / 4000
  let rho : ℝ := 17 / 20
  let tau : ℝ := 37 / 40
  let dk1 : ℝ := (1 - tau) * (k1 - kinf)
  let m_s : ℝ := Real.sqrt (2 / Real.pi) * (13 / 5) * Real.exp (2 * k1 * (34 : ℝ))
  let b_d : ℝ := 2 * Real.exp (2 * k1 * (34 : ℝ))
  let e1 : ℝ := step1CompleteE1 lam k1 (1 / 4)
  let d_tot : ℝ := step1D1Norm lam k1 + b_d * e1 / (1 - rho)
  let eta_bare : ℝ := gaussianLrContraction (49 / 125) (13 / 5) 1 (26 / 5) k1 34
  let eta_dress : ℝ :=
    2 * Real.exp (k1 * ((2 * 34 + 1 : ℕ) : ℝ)) * Real.exp (-2 * kinf) * d_tot * Real.exp (2 * (26 / 5))
  let straddle : ℝ :=
    step1D1Straddle lam k1 + b_d * e1 / (Real.exp 1 * dk1 * (1 - rho / tau))
  let eta_ext : ℝ := 4 * Real.exp (-kinf) * m_s * straddle
  eta_bare + eta_dress + eta_ext

/-- **Part (A) Spec (UNCONDITIONAL assumption-free all-scales dressed Gaussian-LR)** on `(0, 3/10^7]`. -/
noncomputable def akltUnconditionalLrSpec (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hEtaLt : akltUnconditionalEtaTot lam < 17 / 20)
    (hE1Nonneg : 0 ≤ step1CompleteE1 lam (1 / 1000) (1 / 4))
    (hEtaNonneg : 0 ≤ akltUnconditionalEtaTot lam) : LieSchwingerContractionSpec where
  Δ_0 := 69952 / 100000
  γ_open := 2 / 5
  α_cap := 1 / 50
  κ_0 := 1 / 1000
  κ_inf := 1 / 4000
  τ := 37 / 40
  ρ := 17 / 20
  η_lin := akltUnconditionalEtaTot lam
  M_S := Real.sqrt (2 / Real.pi) * (13 / 5) * Real.exp (2 * (1 / 1000) * (34 : ℝ))
  B_D := 2 * Real.exp (2 * (1 / 1000) * (34 : ℝ))
  C_BCH := 1 + Real.exp (2 * (1 / 1000) * (34 : ℝ)) + akltUnconditionalEtaTot lam / 2
  E_1 := step1CompleteE1 lam (1 / 1000) (1 / 4)
  α_step1 := step1Alpha lam (2 / 5)
  hΔ0 := by norm_num
  hγ := by norm_num
  hαCap0 := by norm_num
  hαCap1 := by norm_num
  hκInf := by norm_num
  hκOrd := by norm_num
  hρ0 := by norm_num
  hρτ := by norm_num
  hτ1 := by norm_num
  hη0 := hEtaNonneg
  hηρ := hEtaLt
  hMS := by
    have hPi : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  hBD := by positivity
  hCBCH := by linarith [Real.exp_pos (2 * (1 / 1000 : ℝ) * (34 : ℝ))]
  hE1 := hE1Nonneg
  hαS1 := by unfold step1Alpha; positivity

/-- **Part (B) Spec (CONDITIONAL buffered Step-1 benchmark)** explicitly conditioned on higher-scale
    buffered contraction (`b_eff = 2, η_lin = 1/10`, mandatory `e^{4 κ_0}` inside `M_S, B_D, C_BCH`,
    and complete all-orders Step-1 BCH remainder `E_1(λ)`) on `(0, 23/10000]`. -/
noncomputable def akltConditionalBufferedSpec (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hE1Nonneg : 0 ≤ step1CompleteE1 lam (2 / 25) (3 / 20)) : LieSchwingerContractionSpec where
  Δ_0 := 69952 / 100000
  γ_open := 2 / 5
  α_cap := 1 / 4
  κ_0 := 2 / 25
  κ_inf := 1 / 50
  τ := 13 / 20
  ρ := 11 / 20
  η_lin := 1 / 10
  M_S := Real.exp (4 * (2 / 25)) / (3 / 10)
  B_D := 2 * Real.exp (4 * (2 / 25))
  C_BCH := 1 + Real.exp (4 * (2 / 25)) + (1 / 10) / 2
  E_1 := step1CompleteE1 lam (2 / 25) (3 / 20)
  α_step1 := step1Alpha lam (2 / 5)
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
  hMS := by positivity
  hBD := by positivity
  hCBCH := by positivity
  hE1 := hE1Nonneg
  hαS1 := by unfold step1Alpha; positivity

-- [helper]
lemma aklt_unconditional_bare_bounds :
    Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) ≤ 1071 / 1000 ∧
    Real.exp ((1 / 1000 : ℝ) * ((2 * 34 + 1 : ℕ) : ℝ)) ≤ 1072 / 1000 ∧
    gaussianLrContraction (49 / 125) (13 / 5) 1 (26 / 5) (1 / 1000) 34 ≤ 757 / 1000 ∧
    Real.sqrt (2 / Real.pi) * (13 / 5 : ℝ) * Real.exp (2 * (1 / 1000) * (34 : ℝ)) ≤ 223 / 100 := by
  have hExp68 : Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) ≤ 1071 / 1000 := by
    have hEq : 2 * (1 / 1000 : ℝ) * (34 : ℝ) = 68 / 1000 := by norm_num
    rw [hEq]
    have h := exp_le_inv_cubic_of_pos (x := (68 / 1000 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (68 / 1000 : ℝ) + (68 / 1000 : ℝ) ^ 2 / 2 - (68 / 1000 : ℝ) ^ 3 / 6)⁻¹ ≤
        1071 / 1000 := by norm_num
    linarith
  have hExp69 : Real.exp ((1 / 1000 : ℝ) * ((2 * 34 + 1 : ℕ) : ℝ)) ≤ 1072 / 1000 := by
    have hEq : (1 / 1000 : ℝ) * ((2 * 34 + 1 : ℕ) : ℝ) = 69 / 1000 := by norm_num
    rw [hEq]
    have h := exp_le_inv_cubic_of_pos (x := (69 / 1000 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (69 / 1000 : ℝ) + (69 / 1000 : ℝ) ^ 2 / 2 - (69 / 1000 : ℝ) ^ 3 / 6)⁻¹ ≤
        1072 / 1000 := by norm_num
    linarith
  have hExpSpec : Real.exp (-((13 / 5 : ℝ) ^ 2 * (49 / 125 : ℝ) ^ 2) / 2) ≤ 596 / 1000 := by
    set x : ℝ := ((13 / 5 : ℝ) ^ 2 * (49 / 125 : ℝ) ^ 2) / 2
    have hxEq : -((13 / 5 : ℝ) ^ 2 * (49 / 125 : ℝ) ^ 2) / 2 = -x := by dsimp [x]; ring
    rw [hxEq, Real.exp_neg]
    have hQ := exp_ge_quartic_of_nonneg (x := x) (by dsimp [x]; norm_num)
    have hLb : (1000 / 596 : ℝ) ≤ Real.exp x := by dsimp [x] at hQ; norm_num at hQ; linarith
    have hInv := inv_anti₀ (by norm_num : (0 : ℝ) < 1000 / 596) hLb
    norm_num at hInv; linarith
  have hExpCut : Real.exp (-((26 / 5 : ℝ) ^ 2) / (2 * (13 / 5 : ℝ) ^ 2)) ≤ 1372 / 10000 := by
    have hEq : -((26 / 5 : ℝ) ^ 2) / (2 * (13 / 5 : ℝ) ^ 2) = -(2 : ℝ) := by norm_num
    rw [hEq, Real.exp_neg]
    have h2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hLb : (729 / 100 : ℝ) ≤ Real.exp 2 := by
      rw [← h2]
      have hSq := pow_le_pow_left₀ (by norm_num) exp_one_ge_27_div_10 2
      norm_num at hSq; exact hSq
    have hInv := inv_anti₀ (by norm_num : (0 : ℝ) < 729 / 100) hLb
    norm_num at hInv; linarith
  have hPiBound := sqrt_two_div_pi_le_four_fifths
  have hLrFac : ((2 * (1 : ℝ) * (26 / 5)) ^ (34 + 1)) / (((34 + 1).factorial : ℝ)) ≤ 4 / 100000 := by
    have hFacEq : Nat.factorial 35 = 10333147966386144929666651337523200000000 := by
      decide
    have hFacR : ((34 + 1).factorial : ℝ) = 10333147966386144929666651337523200000000 := by
      exact_mod_cast hFacEq
    rw [hFacR]; norm_num
  have hEtaBare : gaussianLrContraction (49 / 125) (13 / 5) 1 (26 / 5) (1 / 1000) 34 ≤ 757 / 1000 := by
    unfold gaussianLrContraction
    have hCutTerm :
        2 * Real.sqrt (2 / Real.pi) * ((13 / 5 : ℝ) / (26 / 5)) *
          Real.exp (-((26 / 5 : ℝ) ^ 2) / (2 * (13 / 5 : ℝ) ^ 2)) ≤ 1098 / 10000 := by
      have h1 : 2 * Real.sqrt (2 / Real.pi) * ((13 / 5 : ℝ) / (26 / 5)) ≤ 4 / 5 := by
        have hRat : (13 / 5 : ℝ) / (26 / 5) = 1 / 2 := by norm_num
        rw [hRat]; linarith
      have h2 := mul_le_mul h1 hExpCut (le_of_lt (Real.exp_pos _)) (by norm_num)
      linarith
    have hLtqo34 : (8 : ℝ) / (3 : ℝ) ^ (34 : ℕ) ≤ 1 / 1000000 := by norm_num
    have hSumIn :
        Real.exp (-((13 / 5 : ℝ) ^ 2 * (49 / 125 : ℝ) ^ 2) / 2) +
          2 * Real.sqrt (2 / Real.pi) * ((13 / 5 : ℝ) / (26 / 5)) *
            Real.exp (-((26 / 5 : ℝ) ^ 2) / (2 * (13 / 5 : ℝ) ^ 2)) +
          8 / (3 : ℝ) ^ (34 : ℕ) ≤ 705801 / 1000000 := by linarith
    have hSumInPos : 0 ≤ Real.exp (-((13 / 5 : ℝ) ^ 2 * (49 / 125 : ℝ) ^ 2) / 2) +
        2 * Real.sqrt (2 / Real.pi) * ((13 / 5 : ℝ) / (26 / 5)) *
          Real.exp (-((26 / 5 : ℝ) ^ 2) / (2 * (13 / 5 : ℝ) ^ 2)) +
        8 / (3 : ℝ) ^ (34 : ℕ) := by positivity
    have hP1 := mul_le_mul hExp68 hSumIn hSumInPos (by norm_num)
    have hP2 : 2 * Real.exp ((1 / 1000 : ℝ) * ((2 * 34 + 1 : ℕ) : ℝ)) *
        (((2 * (1 : ℝ) * (26 / 5)) ^ (34 + 1)) / ((34 + 1).factorial : ℝ)) ≤ 1 / 10000 := by
      have hA : 0 ≤ ((2 * (1 : ℝ) * (26 / 5)) ^ (34 + 1)) / ((34 + 1).factorial : ℝ) := by positivity
      have hB : 2 * Real.exp ((1 / 1000 : ℝ) * ((2 * 34 + 1 : ℕ) : ℝ)) ≤ 2 * (1072 / 1000) := by
        linarith
      have hM := mul_le_mul hB hLrFac hA (by norm_num)
      linarith
    linarith [hP1, hP2, show (1071 / 1000 : ℝ) * (705801 / 1000000) + 1 / 10000 ≤ 757 / 1000 by norm_num]
  have hMSLe : Real.sqrt (2 / Real.pi) * (13 / 5 : ℝ) * Real.exp (2 * (1 / 1000) * (34 : ℝ)) ≤
      223 / 100 := by
    have h1 : Real.sqrt (2 / Real.pi) * (13 / 5 : ℝ) ≤ (4 / 5) * (13 / 5) := by linarith
    have hM := mul_le_mul h1 hExp68 (le_of_lt (Real.exp_pos _)) (by norm_num)
    exact hM.trans (by norm_num)
  exact ⟨hExp68, hExp69, hEtaBare, hMSLe⟩

-- [helper]
lemma aklt_unconditional_step1_bounds (lam : ℝ) (hPos : 0 < lam) (hUp : lam ≤ 3 / 10000000) :
    0 ≤ step1CompleteE1 lam (1 / 1000) (1 / 4) ∧
    step1CompleteE1 lam (1 / 1000) (1 / 4) ≤ 235 / 10000000000 ∧
    step1D1Norm lam (1 / 1000) ≤ 29 / 100000000 ∧
    step1D1Straddle lam (1 / 1000) ≤ 153 / 100000000 := by
  have hlam0 : 0 ≤ lam := le_of_lt hPos
  have hExpSmall : ∀ {c : ℝ}, 0 ≤ c → c ≤ 12 / 1000 → Real.exp c ≤ 1013 / 1000 := fun {c} hc0 hc1 => by
    have h1 := Real.exp_le_exp.mpr hc1
    have h2 := exp_le_inv_cubic_of_pos (x := (12 / 1000 : ℝ)) (by norm_num) (by norm_num)
    have h3 : (1 - (12 / 1000 : ℝ) + (12 / 1000 : ℝ) ^ 2 / 2 - (12 / 1000 : ℝ) ^ 3 / 6)⁻¹ ≤
        1013 / 1000 := by norm_num
    linarith
  have hExpPre7 : Real.exp (7 * (1 / 1000 + 1 / 4 : ℝ)) ≤ 6 := by
    have hEq : 7 * (1 / 1000 + 1 / 4 : ℝ) = 1757 / 1000 := by norm_num
    rw [hEq]
    have hA : Real.exp (1757 / 8000 : ℝ) ≤ 1246 / 1000 := by
      have h := exp_le_inv_cubic_of_pos (x := (1757 / 8000 : ℝ)) (by norm_num) (by norm_num)
      have hN : (1 - (1757 / 8000 : ℝ) + (1757 / 8000 : ℝ) ^ 2 / 2 - (1757 / 8000 : ℝ) ^ 3 / 6)⁻¹ ≤
          1246 / 1000 := by norm_num
      linarith
    have hPow : Real.exp (1757 / 1000 : ℝ) = (Real.exp (1757 / 8000 : ℝ)) ^ (8 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hPow]
    exact (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hA 8).trans (by norm_num)
  have hRs1 : step1BchRatio lam (1 / 1000) (1 / 4) ≤ 1 / 100000 := by
    unfold step1BchRatio
    have hNeg1 : Real.exp (-(1 / 1000 : ℝ)) ≤ 1 := exp_neg_le_one_of_nonneg (by norm_num)
    have hExp6 : Real.exp (6 * (1 / 1000 + 1 / 4 : ℝ)) ≤ 6 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans hExpPre7
    have hNum : 2 * Real.exp (-(1 / 1000 : ℝ)) * lam * (1681 / 10000) *
        Real.exp (6 * (1 / 1000 + 1 / 4 : ℝ)) ≤ 2 * 1 * (3 / 10000000) * (1681 / 10000) * 6 := by
      have h1 : 2 * Real.exp (-(1 / 1000 : ℝ)) * lam ≤ 2 * 1 * (3 / 10000000) := by
        have ha : 2 * Real.exp (-(1 / 1000 : ℝ)) ≤ 2 * 1 := by linarith
        exact mul_le_mul ha hUp hlam0 (by norm_num)
      have h2 : 2 * Real.exp (-(1 / 1000 : ℝ)) * lam * (1681 / 10000) ≤
          2 * 1 * (3 / 10000000) * (1681 / 10000) := by linarith
      exact mul_le_mul h2 hExp6 (le_of_lt (Real.exp_pos _)) (by norm_num)
    exact (div_le_div_of_nonneg_right hNum (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans (by norm_num)
  have hRs1_0 : 0 ≤ step1BchRatio lam (1 / 1000) (1 / 4) := by
    unfold step1BchRatio; positivity
  have hE1Nonneg : 0 ≤ step1CompleteE1 lam (1 / 1000) (1 / 4) := by
    unfold step1CompleteE1
    have h1Sub : 0 < 1 - step1BchRatio lam (1 / 1000) (1 / 4) := by linarith
    positivity
  have hE1Le : step1CompleteE1 lam (1 / 1000) (1 / 4) ≤ 235 / 10000000000 := by
    unfold step1CompleteE1
    have hE6 := hExpSmall (by norm_num) (show 6 * (1 / 1000 : ℝ) ≤ 12 / 1000 by norm_num)
    have hE7 := hExpSmall (by norm_num) (show 7 * (1 / 1000 : ℝ) ≤ 12 / 1000 by norm_num)
    have hE11 := hExpSmall (by norm_num) (show 11 * (1 / 1000 : ℝ) ≤ 12 / 1000 by norm_num)
    have hE12 := hExpSmall (by norm_num) (show 12 * (1 / 1000 : ℝ) ≤ 12 / 1000 by norm_num)
    have hLin : lam * ((73 / 10000 : ℝ) * Real.exp (6 * (1 / 1000)) +
        2 * (347 / 10000) * Real.exp (7 * (1 / 1000))) ≤ 234 / 10000000000 := by
      have hC : (73 / 10000 : ℝ) * Real.exp (6 * (1 / 1000)) +
          2 * (347 / 10000) * Real.exp (7 * (1 / 1000)) ≤
          ((73 / 10000) + 2 * (347 / 10000)) * (1013 / 1000) := by nlinarith
      exact (mul_le_mul hUp hC (by positivity) (by norm_num)).trans (by norm_num)
    have hQuad : lam ^ 2 *
        ((1 / 2 : ℝ) * (74 / 100) * Real.exp (7 * (1 / 1000)) +
         11 * (1681 / 10000) * (2 / 3) * Real.exp (11 * (1 / 1000)) +
         24 * (1681 / 10000) * (1395 / 10000) * Real.exp (12 * (1 / 1000))) ≤
        1 / 1000000000000 := by
      have hLamSq : lam ^ 2 ≤ (3 / 10000000 : ℝ) ^ 2 := by nlinarith
      have hC : (1 / 2 : ℝ) * (74 / 100) * Real.exp (7 * (1 / 1000)) +
          11 * (1681 / 10000) * (2 / 3) * Real.exp (11 * (1 / 1000)) +
          24 * (1681 / 10000) * (1395 / 10000) * Real.exp (12 * (1 / 1000)) ≤ 3 := by nlinarith
      exact (mul_le_mul hLamSq hC (by positivity) (by norm_num)).trans (by norm_num)
    have hTail : lam *
        ((2 / 3 : ℝ) * Real.exp (2 * (1 / 1000 + 1 / 4)) +
         ((2 / 3) * Real.exp (6 * (1 / 1000 + 1 / 4)) +
          2 * (1395 / 10000) * Real.exp (7 * (1 / 1000 + 1 / 4))) / 3) *
        (step1BchRatio lam (1 / 1000) (1 / 4) ^ 2 /
          (1 - step1BchRatio lam (1 / 1000) (1 / 4))) ≤ 1 / 1000000000000 := by
      have hExp2 : Real.exp (2 * (1 / 1000 + 1 / 4 : ℝ)) ≤ 6 :=
        (Real.exp_le_exp.mpr (by norm_num)).trans hExpPre7
      have hExp6 : Real.exp (6 * (1 / 1000 + 1 / 4 : ℝ)) ≤ 6 :=
        (Real.exp_le_exp.mpr (by norm_num)).trans hExpPre7
      have hW : (2 / 3 : ℝ) * Real.exp (2 * (1 / 1000 + 1 / 4)) +
          ((2 / 3) * Real.exp (6 * (1 / 1000 + 1 / 4)) +
           2 * (1395 / 10000) * Real.exp (7 * (1 / 1000 + 1 / 4))) / 3 ≤ 6 := by
        linarith [hExp2, hExp6, hExpPre7]
      have hRsq : step1BchRatio lam (1 / 1000) (1 / 4) ^ 2 /
          (1 - step1BchRatio lam (1 / 1000) (1 / 4)) ≤ 1 / 1000000000 := by
        rw [div_le_iff₀ (by linarith)]
        have hSq : step1BchRatio lam (1 / 1000) (1 / 4) ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hLW : lam * ((2 / 3 : ℝ) * Real.exp (2 * (1 / 1000 + 1 / 4)) +
          ((2 / 3) * Real.exp (6 * (1 / 1000 + 1 / 4)) +
           2 * (1395 / 10000) * Real.exp (7 * (1 / 1000 + 1 / 4))) / 3) ≤
          (3 / 10000000) * 6 := mul_le_mul hUp hW (by positivity) (by norm_num)
      exact (mul_le_mul hLW hRsq (div_nonneg (sq_nonneg _) (by linarith)) (by norm_num)).trans (by norm_num)
    linarith
  have hD1Norm : step1D1Norm lam (1 / 1000) ≤ 29 / 100000000 := by
    unfold step1D1Norm
    have hE6 := hExpSmall (by norm_num) (show 6 * (1 / 1000 : ℝ) ≤ 12 / 1000 by norm_num)
    have hE7 := hExpSmall (by norm_num) (show 7 * (1 / 1000 : ℝ) ≤ 12 / 1000 by norm_num)
    have hC : (671 / 1000 : ℝ) * Real.exp (6 * (1 / 1000)) +
        2 * (1392 / 10000) * Real.exp (7 * (1 / 1000)) ≤ 962 / 1000 := by nlinarith
    exact (mul_le_mul hUp hC (by positivity) (by norm_num)).trans (by norm_num)
  have hD1Strad : step1D1Straddle lam (1 / 1000) ≤ 153 / 100000000 := by
    unfold step1D1Straddle
    have hE6 := hExpSmall (by norm_num) (show 6 * (1 / 1000 : ℝ) ≤ 12 / 1000 by norm_num)
    have hE7 := hExpSmall (by norm_num) (show 7 * (1 / 1000 : ℝ) ≤ 12 / 1000 by norm_num)
    have hC : 5 * (671 / 1000 : ℝ) * Real.exp (6 * (1 / 1000)) +
        12 * (1392 / 10000) * Real.exp (7 * (1 / 1000)) ≤ 51 / 10 := by nlinarith
    exact (mul_le_mul hUp hC (by positivity) (by norm_num)).trans (by norm_num)
  exact ⟨hE1Nonneg, hE1Le, hD1Norm, hD1Strad⟩

-- [helper]
lemma aklt_unconditional_gaussian_lr_cert (lam : ℝ) (hPos : 0 < lam) (hUp : lam ≤ 3 / 10000000) :
    ∃ (hEtaLt : akltUnconditionalEtaTot lam < 17 / 20)
      (hE1Nonneg : 0 ≤ step1CompleteE1 lam (1 / 1000) (1 / 4))
      (hEtaNonneg : 0 ≤ akltUnconditionalEtaTot lam),
      let s := akltUnconditionalLrSpec lam (le_of_lt hPos) hEtaLt hE1Nonneg hEtaNonneg
      gaussianLrContraction (49 / 125) (13 / 5) 1 (26 / 5) (1 / 1000) 34 < 76 / 100 ∧
      s.r1 < 1 / 2 ∧
      s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ ∧
      s.alphaTot ≤ s.α_cap ∧
      (69 / 100 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0 := by
  have hlam0 : 0 ≤ lam := le_of_lt hPos
  obtain ⟨hExp68, hExp69, hEtaBare, hMSLe⟩ := aklt_unconditional_bare_bounds
  obtain ⟨hE1Nonneg, hE1Le, hD1Norm, hD1Strad⟩ := aklt_unconditional_step1_bounds lam hPos hUp
  have hEtaTotLe : akltUnconditionalEtaTot lam ≤ 843 / 1000 := by
    unfold akltUnconditionalEtaTot
    have hExpNeg2k : Real.exp (-2 * (1 / 4000 : ℝ)) ≤ 1 := by
      have hEq : -2 * (1 / 4000 : ℝ) = -(1 / 2000 : ℝ) := by norm_num
      rw [hEq]; exact exp_neg_le_one_of_nonneg (by norm_num)
    have hExpNegk : Real.exp (-(1 / 4000 : ℝ)) ≤ 1 := exp_neg_le_one_of_nonneg (by norm_num)
    have hDTot : step1D1Norm lam (1 / 1000) +
        2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) *
          step1CompleteE1 lam (1 / 1000) (1 / 4) / (1 - 17 / 20) ≤ 63 / 100000000 := by
      have hB : 2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) ≤ 2 * (1071 / 1000) := by linarith
      have hM := mul_le_mul hB hE1Le hE1Nonneg (by norm_num)
      have hDiv : 2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) *
          step1CompleteE1 lam (1 / 1000) (1 / 4) / (1 - 17 / 20) ≤ 34 / 100000000 :=
        (div_le_div_of_nonneg_right hM (by norm_num : (0 : ℝ) ≤ 1 - 17 / 20)).trans (by norm_num)
      linarith [hD1Norm, hDiv]
    have hDress : 2 * Real.exp ((1 / 1000 : ℝ) * ((2 * 34 + 1 : ℕ) : ℝ)) *
        Real.exp (-2 * (1 / 4000 : ℝ)) *
        (step1D1Norm lam (1 / 1000) +
          2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) *
            step1CompleteE1 lam (1 / 1000) (1 / 4) / (1 - 17 / 20)) *
        Real.exp (2 * (26 / 5 : ℝ)) ≤ 47 / 1000 := by
      have hF1 : 2 * Real.exp ((1 / 1000 : ℝ) * ((2 * 34 + 1 : ℕ) : ℝ)) *
          Real.exp (-2 * (1 / 4000 : ℝ)) ≤ 2 * (1072 / 1000) * 1 := by
        have ha : 2 * Real.exp ((1 / 1000 : ℝ) * ((2 * 34 + 1 : ℕ) : ℝ)) ≤ 2 * (1072 / 1000) := by
          linarith
        exact mul_le_mul ha hExpNeg2k (le_of_lt (Real.exp_pos _)) (by norm_num)
      have hDTot0 : 0 ≤ step1D1Norm lam (1 / 1000) +
          2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) *
            step1CompleteE1 lam (1 / 1000) (1 / 4) / (1 - 17 / 20) := by
        have hD10 : 0 ≤ step1D1Norm lam (1 / 1000) := by unfold step1D1Norm; positivity
        exact add_nonneg hD10 (div_nonneg (by positivity) (by norm_num))
      have hF2 := mul_le_mul hF1 hDTot hDTot0 (by norm_num)
      have hExpT : Real.exp (2 * (26 / 5 : ℝ)) ≤ 34500 := by
        have hEq : 2 * (26 / 5 : ℝ) = 52 / 5 := by norm_num
        rw [hEq]; exact exp_52_div_5_le_34500
      exact (mul_le_mul hF2 hExpT (le_of_lt (Real.exp_pos _)) (by norm_num)).trans (by norm_num)
    have hStrad : step1D1Straddle lam (1 / 1000) +
        2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) *
          step1CompleteE1 lam (1 / 1000) (1 / 4) /
          (Real.exp 1 * ((1 - 37 / 40) * (1 / 1000 - 1 / 4000)) *
            (1 - (17 / 20) / (37 / 40))) ≤ 41 / 10000 := by
      have hB : 2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) ≤ 2 * (1071 / 1000) := by linarith
      have hNum := mul_le_mul hB hE1Le hE1Nonneg (by norm_num)
      have hDenEq :
          Real.exp 1 * ((1 - 37 / 40 : ℝ) * (1 / 1000 - 1 / 4000)) *
            (1 - (17 / 20) / (37 / 40)) =
          Real.exp 1 * (27 / 5920000 : ℝ) := by ring
      rw [hDenEq]
      have hDenLb : (27 / 10 : ℝ) * (27 / 5920000) ≤ Real.exp 1 * (27 / 5920000) :=
        mul_le_mul_of_nonneg_right exp_one_ge_27_div_10 (by norm_num)
      have hDiv := (div_le_div₀ (by norm_num) hNum (by norm_num) hDenLb).trans
        (show (2 * (1071 / 1000 : ℝ) * (235 / 10000000000)) / ((27 / 10) * (27 / 5920000)) ≤
          409 / 100000 by norm_num)
      linarith [hDiv, hD1Strad]
    have hExt : 4 * Real.exp (-(1 / 4000 : ℝ)) *
        (Real.sqrt (2 / Real.pi) * (13 / 5 : ℝ) * Real.exp (2 * (1 / 1000) * (34 : ℝ))) *
        (step1D1Straddle lam (1 / 1000) +
          2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) *
            step1CompleteE1 lam (1 / 1000) (1 / 4) /
            (Real.exp 1 * ((1 - 37 / 40) * (1 / 1000 - 1 / 4000)) *
              (1 - (17 / 20) / (37 / 40)))) ≤ 37 / 1000 := by
      have h1 : 4 * Real.exp (-(1 / 4000 : ℝ)) ≤ 4 := by linarith
      have hMS0 : 0 ≤ Real.sqrt (2 / Real.pi) * (13 / 5 : ℝ) * Real.exp (2 * (1 / 1000) * (34 : ℝ)) := by
        positivity
      have h2 := mul_le_mul h1 hMSLe hMS0 (by norm_num)
      have hStrad0 : 0 ≤ step1D1Straddle lam (1 / 1000) +
          2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) *
            step1CompleteE1 lam (1 / 1000) (1 / 4) /
            (Real.exp 1 * ((1 - 37 / 40) * (1 / 1000 - 1 / 4000)) *
              (1 - (17 / 20) / (37 / 40))) := by
        have hA0 : 0 ≤ step1D1Straddle lam (1 / 1000) := by unfold step1D1Straddle; positivity
        have hP : (0 : ℝ) < Real.exp 1 * ((1 - 37 / 40) * (1 / 1000 - 1 / 4000)) *
            (1 - (17 / 20) / (37 / 40)) := by
          have := Real.exp_pos 1
          have hC : (0 : ℝ) < ((1 - 37 / 40) * (1 / 1000 - 1 / 4000)) * (1 - (17 / 20) / (37 / 40)) := by
            norm_num
          nlinarith
        exact add_nonneg hA0 (div_nonneg (by positivity) (le_of_lt hP))
      exact (mul_le_mul h2 hStrad hStrad0 (by norm_num)).trans (by norm_num)
    linarith [hEtaBare, hDress, hExt]
  have hEtaLt : akltUnconditionalEtaTot lam < 17 / 20 := by linarith
  have hEtaNonneg : 0 ≤ akltUnconditionalEtaTot lam := by
    unfold akltUnconditionalEtaTot
    have hBare0 : 0 ≤ gaussianLrContraction (49 / 125) (13 / 5) 1 (26 / 5) (1 / 1000) 34 := by
      unfold gaussianLrContraction; positivity
    have hD10 : 0 ≤ step1D1Norm lam (1 / 1000) := by unfold step1D1Norm; positivity
    have hS10 : 0 ≤ step1D1Straddle lam (1 / 1000) := by unfold step1D1Straddle; positivity
    have hDT0 : 0 ≤ step1D1Norm lam (1 / 1000) +
        2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) *
          step1CompleteE1 lam (1 / 1000) (1 / 4) / (1 - 17 / 20) :=
      add_nonneg hD10 (div_nonneg (by positivity) (by norm_num))
    have hDress0 : 0 ≤ 2 * Real.exp ((1 / 1000 : ℝ) * ((2 * 34 + 1 : ℕ) : ℝ)) *
        Real.exp (-2 * (1 / 4000 : ℝ)) *
        (step1D1Norm lam (1 / 1000) +
          2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) *
            step1CompleteE1 lam (1 / 1000) (1 / 4) / (1 - 17 / 20)) *
        Real.exp (2 * (26 / 5 : ℝ)) := by positivity
    have hP2 : (0 : ℝ) < Real.exp 1 * ((1 - 37 / 40) * (1 / 1000 - 1 / 4000)) *
        (1 - (17 / 20) / (37 / 40)) := by
      have := Real.exp_pos 1
      have hC : (0 : ℝ) < ((1 - 37 / 40) * (1 / 1000 - 1 / 4000)) * (1 - (17 / 20) / (37 / 40)) := by
        norm_num
      nlinarith
    have hExt0 : 0 ≤ 4 * Real.exp (-(1 / 4000 : ℝ)) *
        (Real.sqrt (2 / Real.pi) * (13 / 5 : ℝ) * Real.exp (2 * (1 / 1000) * (34 : ℝ))) *
        (step1D1Straddle lam (1 / 1000) +
          2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) *
            step1CompleteE1 lam (1 / 1000) (1 / 4) /
            (Real.exp 1 * ((1 - 37 / 40) * (1 / 1000 - 1 / 4000)) *
              (1 - (17 / 20) / (37 / 40)))) :=
      mul_nonneg (by positivity) (add_nonneg hS10 (div_nonneg (by positivity) (le_of_lt hP2)))
    linarith
  refine ⟨hEtaLt, hE1Nonneg, hEtaNonneg, ?_⟩
  set s := akltUnconditionalLrSpec lam hlam0 hEtaLt hE1Nonneg hEtaNonneg
  have hE1LeS : s.E_1 ≤ 235 / 10000000000 := hE1Le
  have hExpNegKinf : Real.exp (-s.κ_inf) ≤ 1 := by
    change Real.exp (-(1 / 4000 : ℝ)) ≤ 1; exact exp_neg_le_one_of_nonneg (by norm_num)
  have hr1Le : s.r1 ≤ 2 / 1000 := by
    have hDef : s.r1 = 2 * Real.exp (-s.κ_inf) * s.M_S * s.E_1 /
        ((1 - 37 / 40) * (1 / 1000 - 1 / 4000)) := rfl
    rw [hDef]
    have hDenEq : (1 - 37 / 40 : ℝ) * (1 / 1000 - 1 / 4000) = 9 / 160000 := by norm_num
    rw [hDenEq]
    have hA : 2 * Real.exp (-s.κ_inf) ≤ 2 := by linarith
    have hB : s.M_S ≤ 223 / 100 := hMSLe
    have hAB := mul_le_mul hA hB (le_of_lt s.hMS) (by norm_num)
    have hNum := mul_le_mul hAB hE1LeS s.hE1 (by norm_num)
    have hDiv := div_le_div_of_nonneg_right hNum (by norm_num : (0 : ℝ) ≤ 9 / 160000)
    norm_num at hDiv; linarith
  have hCBCHLe : s.C_BCH ≤ 25 / 10 := by
    change 1 + Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) + akltUnconditionalEtaTot lam / 2 ≤ 25 / 10
    linarith [hExp68, hEtaTotLe]
  have hFracR1 : s.r1 / (1 - s.r1) ≤ 21 / 10000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hContr : s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ := by
    have hProd : s.C_BCH * (s.r1 / (1 - s.r1)) ≤ (25 / 10) * (21 / 10000) := by
      have hr0 : 0 ≤ s.r1 := by
        unfold LieSchwingerContractionSpec.r1
        have hD : (0 : ℝ) < (1 - s.τ) * (s.κ_0 - s.κ_inf) := mul_pos (sub_pos.mpr s.hτ1) (sub_pos.mpr s.hκOrd)
        exact div_nonneg (by positivity [s.hMS, s.hE1]) (le_of_lt hD)
      exact mul_le_mul hCBCHLe hFracR1 (div_nonneg hr0 (by linarith)) (by norm_num)
    have hEq : s.C_BCH * s.r1 / (1 - s.r1) = s.C_BCH * (s.r1 / (1 - s.r1)) := by ring
    have hRho : s.ρ = 17 / 20 := rfl
    rw [hEq, hRho]; change akltUnconditionalEtaTot lam + _ ≤ _; linarith
  have hAlphaLe : s.alphaTot ≤ 2 / 1000 := by
    have hS1 : s.α_step1 ≤ 1 / 100000 := by
      change lam * (5 * (671 / 1000) + 12 * (1392 / 10000)) / (2 / 5) ≤ 1 / 100000
      linarith
    have hPref : Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open) ≤ 3704 := by
      have hDenLb : (27 / 10 : ℝ) * (1 / 4000) * (2 / 5) ≤ Real.exp 1 * s.κ_inf * s.γ_open := by
        change (27 / 10 : ℝ) * (1 / 4000) * (2 / 5) ≤ Real.exp 1 * (1 / 4000) * (2 / 5)
        linarith [exp_one_ge_27_div_10]
      have hD := div_le_div₀ (by norm_num) hExpNegKinf (by norm_num) hDenLb
      norm_num at hD; linarith
    have hBDLe : s.B_D ≤ 2142 / 1000 := by
      change 2 * Real.exp (2 * (1 / 1000 : ℝ) * (34 : ℝ)) ≤ 2142 / 1000; linarith
    have h1Plus : 1 + s.C_BCH * s.r1 / (1 - s.r1) ≤ 101 / 100 := by
      have hEq : s.C_BCH * s.r1 / (1 - s.r1) = s.C_BCH * (s.r1 / (1 - s.r1)) := by ring
      have hr0 : 0 ≤ s.r1 := by
        unfold LieSchwingerContractionSpec.r1
        have hD : (0 : ℝ) < (1 - s.τ) * (s.κ_0 - s.κ_inf) := mul_pos (sub_pos.mpr s.hτ1) (sub_pos.mpr s.hκOrd)
        exact div_nonneg (by positivity [s.hMS, s.hE1]) (le_of_lt hD)
      have hProd := mul_le_mul hCBCHLe hFracR1 (div_nonneg hr0 (by linarith)) (by norm_num)
      rw [hEq]; linarith
    have hTailNum : s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 ≤
        (2142 / 1000) * (101 / 100) * (235 / 10000000000) := by
      have h10 : 0 ≤ 1 + s.C_BCH * s.r1 / (1 - s.r1) := by
        have hr0 : 0 ≤ s.r1 := by
          unfold LieSchwingerContractionSpec.r1
          have hD : (0 : ℝ) < (1 - s.τ) * (s.κ_0 - s.κ_inf) := mul_pos (sub_pos.mpr s.hτ1) (sub_pos.mpr s.hκOrd)
          exact div_nonneg (by positivity [s.hMS, s.hE1]) (le_of_lt hD)
        have := div_nonneg (mul_nonneg s.hCBCH hr0) (by linarith : (0 : ℝ) ≤ 1 - s.r1)
        linarith
      have h12 := mul_le_mul hBDLe h1Plus h10 (by norm_num)
      exact mul_le_mul h12 hE1LeS s.hE1 (by norm_num)
    have hTailFrac : s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ) ≤
        4 / 10000000 := by
      have hRho : (1 - s.ρ) = 3 / 20 := by change 1 - (17 / 20 : ℝ) = 3 / 20; norm_num
      rw [hRho]
      have hD := div_le_div_of_nonneg_right hTailNum (by norm_num : (0 : ℝ) ≤ 3 / 20)
      norm_num at hD; linarith
    have hTailNonneg : 0 ≤ s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ) := by
      have hRho : (0 : ℝ) < 1 - s.ρ := by change (0 : ℝ) < 1 - 17 / 20; norm_num
      have hr0 : 0 ≤ s.r1 := by
        unfold LieSchwingerContractionSpec.r1
        have hD : (0 : ℝ) < (1 - s.τ) * (s.κ_0 - s.κ_inf) := mul_pos (sub_pos.mpr s.hτ1) (sub_pos.mpr s.hκOrd)
        exact div_nonneg (by positivity [s.hMS, s.hE1]) (le_of_lt hD)
      have hF0 : 0 ≤ 1 + s.C_BCH * s.r1 / (1 - s.r1) := by
        have := div_nonneg (mul_nonneg s.hCBCH hr0) (by linarith : (0 : ℝ) ≤ 1 - s.r1)
        linarith
      exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt s.hBD) hF0) s.hE1) (le_of_lt hRho)
    have hProd := mul_le_mul hPref hTailFrac hTailNonneg (by norm_num)
    unfold LieSchwingerContractionSpec.alphaTot
    linarith [hS1, hProd]
  have hAlphaCap : s.alphaTot ≤ s.α_cap := by change s.alphaTot ≤ 1 / 50; linarith
  have hGap : (69 / 100 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0 := by
    have hD0 : s.Δ_0 = 69952 / 100000 := rfl
    rw [hD0]; linarith
  exact ⟨by linarith [hEtaBare], by linarith [hr1Le], hContr, hAlphaCap, hGap⟩

-- [helper]
lemma aklt_conditional_buffered_step1_cert (lam : ℝ) (hPos : 0 < lam) (hUp : lam ≤ 23 / 10000) :
    ∃ (hE1Nonneg : 0 ≤ step1CompleteE1 lam (2 / 25) (3 / 20)),
      let s := akltConditionalBufferedSpec lam (le_of_lt hPos) hE1Nonneg
      s.r1 < 1 / 2 ∧
      s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ ∧
      s.alphaTot ≤ s.α_cap ∧
      (58 / 100 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0 := by
  have hlam0 : 0 ≤ lam := le_of_lt hPos
  -- Elementary rational exponential bounds at k0 = 2/25 = 0.08, kinf = 1/50 = 0.02, dk_s1 = 3/20 = 0.15:
  have hExpStep : ∀ {x B : ℝ} {n : ℕ}, 0 < n → 0 ≤ x →
      0 < 1 - x / n + (x / n) ^ 2 / 2 - (x / n) ^ 3 / 6 →
      ((1 - x / n + (x / n) ^ 2 / 2 - (x / n) ^ 3 / 6)⁻¹) ^ n ≤ B →
      Real.exp x ≤ B := fun {x B n} hn hx0 hP hB => by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := exp_le_inv_cubic_of_pos (div_nonneg hx0 (le_of_lt hnR)) hP
    have hEq : Real.exp x = (Real.exp (x / n)) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hnR.ne']
    rw [hEq]
    exact (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 n).trans hB
  have hExp4 : Real.exp (4 * (2 / 25 : ℝ)) ≤ 1378 / 1000 := by
    have hEq : 4 * (2 / 25 : ℝ) = 8 / 25 := by norm_num
    rw [hEq]; exact hExpStep (n := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hExp6 : Real.exp (6 * (2 / 25 : ℝ)) ≤ 1617 / 1000 := by
    have hEq : 6 * (2 / 25 : ℝ) = 12 / 25 := by norm_num
    rw [hEq]; exact hExpStep (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hExp7 : Real.exp (7 * (2 / 25 : ℝ)) ≤ 1752 / 1000 := by
    have hEq : 7 * (2 / 25 : ℝ) = 14 / 25 := by norm_num
    rw [hEq]; exact hExpStep (n := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hExp11 : Real.exp (11 * (2 / 25 : ℝ)) ≤ 2415 / 1000 := by
    have hEq : 11 * (2 / 25 : ℝ) = 22 / 25 := by norm_num
    rw [hEq]; exact hExpStep (n := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hExp12 : Real.exp (12 * (2 / 25 : ℝ)) ≤ 2620 / 1000 := by
    have hEq : 12 * (2 / 25 : ℝ) = 24 / 25 := by norm_num
    rw [hEq]; exact hExpStep (n := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hExpPre2 : Real.exp (2 * (2 / 25 + 3 / 20 : ℝ)) ≤ 159 / 100 := by
    have hEq : 2 * (2 / 25 + 3 / 20 : ℝ) = 46 / 100 := by norm_num
    rw [hEq]; exact hExpStep (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hExpPre6 : Real.exp (6 * (2 / 25 + 3 / 20 : ℝ)) ≤ 399 / 100 := by
    have hEq : 6 * (2 / 25 + 3 / 20 : ℝ) = 138 / 100 := by norm_num
    rw [hEq]
    have h1 := exp_le_inv_cubic_of_pos (x := (23 / 100 : ℝ)) (by norm_num) (by norm_num)
    have h1b : Real.exp (23 / 100 : ℝ) ≤ 1259 / 1000 := by
      have hN : (1 - (23 / 100 : ℝ) + (23 / 100 : ℝ) ^ 2 / 2 - (23 / 100 : ℝ) ^ 3 / 6)⁻¹ ≤
          1259 / 1000 := by norm_num
      linarith
    have hPow : Real.exp (138 / 100 : ℝ) = (Real.exp (23 / 100 : ℝ)) ^ (6 : ℕ) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hPow]
    have hP := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1b 6
    norm_num at hP; linarith
  have hExpPre7 : Real.exp (7 * (2 / 25 + 3 / 20 : ℝ)) ≤ 505 / 100 := by
    have hEq : 7 * (2 / 25 + 3 / 20 : ℝ) = 161 / 100 := by norm_num
    rw [hEq]
    have h1 := exp_le_inv_cubic_of_pos (x := (161 / 800 : ℝ)) (by norm_num) (by norm_num)
    have h1b : Real.exp (161 / 800 : ℝ) ≤ 1224 / 1000 := by
      have hN : (1 - (161 / 800 : ℝ) + (161 / 800 : ℝ) ^ 2 / 2 - (161 / 800 : ℝ) ^ 3 / 6)⁻¹ ≤
          1224 / 1000 := by norm_num
      linarith
    have hPow : Real.exp (161 / 100 : ℝ) = (Real.exp (161 / 800 : ℝ)) ^ (8 : ℕ) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hPow]
    have hP := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1b 8
    norm_num at hP; linarith
  have hExpNeg08 : Real.exp (-(2 / 25 : ℝ)) ≤ 924 / 1000 := by
    rw [Real.exp_neg]
    have hQ := exp_ge_quad_of_nonneg (x := (2 / 25 : ℝ)) (by norm_num)
    have hLb : (1000 / 924 : ℝ) ≤ Real.exp (2 / 25 : ℝ) := by norm_num at hQ; linarith
    have hInv := inv_anti₀ (by norm_num : (0 : ℝ) < 1000 / 924) hLb
    norm_num at hInv; linarith
  have hExpNeg02 : Real.exp (-(1 / 50 : ℝ)) ≤ 9803 / 10000 := by
    rw [Real.exp_neg]
    have hQ := exp_ge_quad_of_nonneg (x := (1 / 50 : ℝ)) (by norm_num)
    have hLb : (10000 / 9803 : ℝ) ≤ Real.exp (1 / 50 : ℝ) := by norm_num at hQ; linarith
    have hInv := inv_anti₀ (by norm_num : (0 : ℝ) < 10000 / 9803) hLb
    norm_num at hInv; linarith
  have hRs1 : step1BchRatio lam (2 / 25) (3 / 20) ≤ 2 / 100 := by
    unfold step1BchRatio
    have h1 : 2 * Real.exp (-(2 / 25 : ℝ)) * lam ≤ 2 * (924 / 1000) * (23 / 10000) := by
      have ha : 2 * Real.exp (-(2 / 25 : ℝ)) ≤ 2 * (924 / 1000) := by linarith
      exact mul_le_mul ha hUp hlam0 (by norm_num)
    have h2 : 2 * Real.exp (-(2 / 25 : ℝ)) * lam * (1681 / 10000) ≤
        2 * (924 / 1000) * (23 / 10000) * (1681 / 10000) := by linarith
    have h3 := mul_le_mul h2 hExpPre6 (le_of_lt (Real.exp_pos _)) (by norm_num)
    exact (div_le_div_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 3 / 20)).trans (by norm_num)
  have hRs1_0 : 0 ≤ step1BchRatio lam (2 / 25) (3 / 20) := by unfold step1BchRatio; positivity
  have hE1Nonneg : 0 ≤ step1CompleteE1 lam (2 / 25) (3 / 20) := by
    unfold step1CompleteE1
    have h1Sub : 0 < 1 - step1BchRatio lam (2 / 25) (3 / 20) := by linarith
    positivity
  have hE1Le : step1CompleteE1 lam (2 / 25) (3 / 20) ≤ 338 / 1000000 := by
    unfold step1CompleteE1
    have hLin : lam * ((73 / 10000 : ℝ) * Real.exp (6 * (2 / 25)) +
        2 * (347 / 10000) * Real.exp (7 * (2 / 25))) ≤ 307 / 1000000 := by
      have hC : (73 / 10000 : ℝ) * Real.exp (6 * (2 / 25)) +
          2 * (347 / 10000) * Real.exp (7 * (2 / 25)) ≤
          (73 / 10000) * (1617 / 1000) + 2 * (347 / 10000) * (1752 / 1000) := by linarith
      exact (mul_le_mul hUp hC (by positivity) (by norm_num)).trans (by norm_num)
    have hQuad : lam ^ 2 *
        ((1 / 2 : ℝ) * (74 / 100) * Real.exp (7 * (2 / 25)) +
         11 * (1681 / 10000) * (2 / 3) * Real.exp (11 * (2 / 25)) +
         24 * (1681 / 10000) * (1395 / 10000) * Real.exp (12 * (2 / 25))) ≤ 27 / 1000000 := by
      have hLamSq : lam ^ 2 ≤ (23 / 10000 : ℝ) ^ 2 := by nlinarith
      have hC : (1 / 2 : ℝ) * (74 / 100) * Real.exp (7 * (2 / 25)) +
          11 * (1681 / 10000) * (2 / 3) * Real.exp (11 * (2 / 25)) +
          24 * (1681 / 10000) * (1395 / 10000) * Real.exp (12 * (2 / 25)) ≤ 51 / 10 := by
        linarith [hExp7, hExp11, hExp12]
      exact (mul_le_mul hLamSq hC (by positivity) (by norm_num)).trans (by norm_num)
    have hTail : lam *
        ((2 / 3 : ℝ) * Real.exp (2 * (2 / 25 + 3 / 20)) +
         ((2 / 3) * Real.exp (6 * (2 / 25 + 3 / 20)) +
          2 * (1395 / 10000) * Real.exp (7 * (2 / 25 + 3 / 20))) / 3) *
        (step1BchRatio lam (2 / 25) (3 / 20) ^ 2 /
          (1 - step1BchRatio lam (2 / 25) (3 / 20))) ≤ 3 / 1000000 := by
      have hW : (2 / 3 : ℝ) * Real.exp (2 * (2 / 25 + 3 / 20)) +
          ((2 / 3) * Real.exp (6 * (2 / 25 + 3 / 20)) +
           2 * (1395 / 10000) * Real.exp (7 * (2 / 25 + 3 / 20))) / 3 ≤ 25 / 10 := by
        linarith [hExpPre2, hExpPre6, hExpPre7]
      have hRsq : step1BchRatio lam (2 / 25) (3 / 20) ^ 2 /
          (1 - step1BchRatio lam (2 / 25) (3 / 20)) ≤ 41 / 100000 := by
        rw [div_le_iff₀ (by linarith)]
        have hSq : step1BchRatio lam (2 / 25) (3 / 20) ^ 2 ≤ (2 / 100 : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hLW := mul_le_mul hUp hW (by positivity) (by norm_num)
      exact (mul_le_mul hLW hRsq (div_nonneg (sq_nonneg _) (by linarith)) (by norm_num)).trans (by norm_num)
    linarith
  refine ⟨hE1Nonneg, ?_⟩
  set s := akltConditionalBufferedSpec lam hlam0 hE1Nonneg
  have hE1LeS : s.E_1 ≤ 338 / 1000000 := hE1Le
  have hMSLe : s.M_S ≤ 4594 / 1000 := by
    change Real.exp (4 * (2 / 25 : ℝ)) / (3 / 10) ≤ 4594 / 1000
    linarith [hExp4]
  have hr1Le : s.r1 ≤ 146 / 1000 := by
    have hDef : s.r1 = 2 * Real.exp (-s.κ_inf) * s.M_S * s.E_1 /
        ((1 - 13 / 20) * (2 / 25 - 1 / 50)) := rfl
    rw [hDef]
    have hDenEq : (1 - 13 / 20 : ℝ) * (2 / 25 - 1 / 50) = 21 / 1000 := by norm_num
    rw [hDenEq]
    have h1 : 2 * Real.exp (-s.κ_inf) ≤ 2 * (9803 / 10000) := by
      change 2 * Real.exp (-(1 / 50 : ℝ)) ≤ _; linarith [hExpNeg02]
    have h12 := mul_le_mul h1 hMSLe (le_of_lt s.hMS) (by norm_num)
    have hNum := mul_le_mul h12 hE1LeS s.hE1 (by norm_num)
    have hDiv := div_le_div_of_nonneg_right hNum (by norm_num : (0 : ℝ) ≤ 21 / 1000)
    norm_num at hDiv; linarith
  have hCBCHLe : s.C_BCH ≤ 2428 / 1000 := by
    change 1 + Real.exp (4 * (2 / 25 : ℝ)) + (1 / 10) / 2 ≤ 2428 / 1000; linarith [hExp4]
  have hFracR1 : s.r1 / (1 - s.r1) ≤ 171 / 1000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hContr : s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ := by
    have hr0 : 0 ≤ s.r1 := by
      unfold LieSchwingerContractionSpec.r1
      have hD : (0 : ℝ) < (1 - s.τ) * (s.κ_0 - s.κ_inf) := mul_pos (sub_pos.mpr s.hτ1) (sub_pos.mpr s.hκOrd)
      exact div_nonneg (by positivity [s.hMS, s.hE1]) (le_of_lt hD)
    have hProd := mul_le_mul hCBCHLe hFracR1 (div_nonneg hr0 (by linarith)) (by norm_num)
    have hEq : s.C_BCH * s.r1 / (1 - s.r1) = s.C_BCH * (s.r1 / (1 - s.r1)) := by ring
    have hD : s.η_lin = 1 / 10 ∧ s.ρ = 11 / 20 := ⟨rfl, rfl⟩
    rw [hD.1, hD.2, hEq]; linarith
  have hAlphaLe : s.alphaTot ≤ 165 / 1000 := by
    have hS1 : s.α_step1 ≤ 29 / 1000 := by
      change lam * (5 * (671 / 1000) + 12 * (1392 / 10000)) / (2 / 5) ≤ 29 / 1000
      linarith
    have hPref : Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open) ≤ 454 / 10 := by
      have hDenLb : (27 / 10 : ℝ) * (1 / 50) * (2 / 5) ≤ Real.exp 1 * s.κ_inf * s.γ_open := by
        change (27 / 10 : ℝ) * (1 / 50) * (2 / 5) ≤ Real.exp 1 * (1 / 50) * (2 / 5)
        linarith [exp_one_ge_27_div_10]
      have hD := div_le_div₀ (by norm_num) (show Real.exp (-s.κ_inf) ≤ 9803 / 10000 from hExpNeg02)
        (by norm_num) hDenLb
      norm_num at hD; linarith
    have hBDLe : s.B_D ≤ 2756 / 1000 := by
      change 2 * Real.exp (4 * (2 / 25 : ℝ)) ≤ 2756 / 1000; linarith [hExp4]
    have h1Plus : 1 + s.C_BCH * s.r1 / (1 - s.r1) ≤ 1416 / 1000 := by
      have hr0 : 0 ≤ s.r1 := by
        unfold LieSchwingerContractionSpec.r1
        have hD : (0 : ℝ) < (1 - s.τ) * (s.κ_0 - s.κ_inf) := mul_pos (sub_pos.mpr s.hτ1) (sub_pos.mpr s.hκOrd)
        exact div_nonneg (by positivity [s.hMS, s.hE1]) (le_of_lt hD)
      have hProd := mul_le_mul hCBCHLe hFracR1 (div_nonneg hr0 (by linarith)) (by norm_num)
      have hEq : s.C_BCH * s.r1 / (1 - s.r1) = s.C_BCH * (s.r1 / (1 - s.r1)) := by ring
      rw [hEq]; linarith
    have h10 : 0 ≤ 1 + s.C_BCH * s.r1 / (1 - s.r1) := by
      have hr0 : 0 ≤ s.r1 := by
        unfold LieSchwingerContractionSpec.r1
        have hD : (0 : ℝ) < (1 - s.τ) * (s.κ_0 - s.κ_inf) := mul_pos (sub_pos.mpr s.hτ1) (sub_pos.mpr s.hκOrd)
        exact div_nonneg (by positivity [s.hMS, s.hE1]) (le_of_lt hD)
      have := div_nonneg (mul_nonneg s.hCBCH hr0) (by linarith : (0 : ℝ) ≤ 1 - s.r1)
      linarith
    have hTailNum := mul_le_mul (mul_le_mul hBDLe h1Plus h10 (by norm_num)) hE1LeS s.hE1 (by norm_num)
    have hTailFrac : s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ) ≤
        294 / 100000 := by
      have hRho : (1 - s.ρ) = 9 / 20 := by change 1 - (11 / 20 : ℝ) = 9 / 20; norm_num
      rw [hRho]
      have hD := div_le_div_of_nonneg_right hTailNum (by norm_num : (0 : ℝ) ≤ 9 / 20)
      norm_num at hD; linarith
    have hTailNonneg : 0 ≤ s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ) := by
      have hRho : (0 : ℝ) < 1 - s.ρ := by change (0 : ℝ) < 1 - 11 / 20; norm_num
      exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt s.hBD) h10) s.hE1) (le_of_lt hRho)
    have hProd := mul_le_mul hPref hTailFrac hTailNonneg (by norm_num)
    unfold LieSchwingerContractionSpec.alphaTot
    linarith [hS1, hProd]
  have hAlphaCap : s.alphaTot ≤ s.α_cap := by change s.alphaTot ≤ 1 / 4; linarith
  have hGap : (58 / 100 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0 := by
    have hD0 : s.Δ_0 = 69952 / 100000 := rfl
    rw [hD0]; linarith
  exact ⟨by linarith [hr1Le], hContr, hAlphaCap, hGap⟩

/-- **Headline Theorem 6 (Certified Unconditional Gaussian-LR and Conditional Buffered Gap Persistence Along the Non-Frustration-Free, Non-Reflection-Positive Haldane Path).**

Scope: Combines Theorems 1, 3, 4, and 5 with outward-rounded rational inputs from the deterministic
Rust verifier (`Δ_0 = 69952/100000` from `n = 6` RKSB LTI-SDP, weighted-Martingale `γ_open = 2/5`,
exact `SU(2)` Super-LTQO `9 · 3^{-L}`, and complete all-orders Step-1 `|I| = 6` BCH remainder) to
certify BOTH:
(A) **Unconditional assumption-free all-scales dressed Gaussian-LR theorem** on `λ ∈ (0, 3 / 10^7]`:
    strict failure of reflection positivity and Marshall stoquasticity, direct evaluation
    `gaussianLrContraction (49/125) (13/5) 1 (26/5) (1/1000) 34 < 76/100`, all-scales dressed
    contraction `η_tot + C_BCH r_1 / (1 - r_1) ≤ 17/20`, `α_tot ≤ 1/50`, and
    `(1 - α_tot) Δ_0 ≥ 69/100`;
(B) **Conditional buffered Step-1 benchmark** on `λ ∈ (0, 23 / 10000]`:
    strict failure of reflection positivity and Marshall stoquasticity, plus closure of the
    buffered contraction spec (explicitly conditioned on higher-scale `b_eff = 2, η_lin = 1/10`
    with mandatory `e^{4 κ_0}` in `M_S, B_D, C_BCH`) with `α_tot ≤ 1/4` and
    `(1 - α_tot) Δ_0 ≥ 58/100`.

Does not prove: The operator-algebraic conjugation bridge `e^{ad_S}` on finite/infinite spin chains
(proved analytically in Section 6 of the paper), finite-cluster RKSB SDP or Step-1 matrix norms
(certified by the companion Rust suite), or closure across `(λ_*, 1)` to the Heisenberg point
`λ = 1` (which remains candidly OPEN). -/
theorem thm_ahng_certified_nonff_nonrp_haldane_path_gap :
    (∀ (lam : ℝ) (hPos : 0 < lam), lam ≤ 3 / 10000000 →
      (∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t < t0 → quadEig lam t < 0) ∧
      (negMarshallH lam (0, 2) (2, 0) < 0) ∧
      (∀ L : ℕ, 2 ≤ L → |superLtqoJ0 L| ≤ 9 / (3 : ℝ) ^ L) ∧
      (∃ (hEtaLt : akltUnconditionalEtaTot lam < 17 / 20)
         (hE1Nonneg : 0 ≤ step1CompleteE1 lam (1 / 1000) (1 / 4))
         (hEtaNonneg : 0 ≤ akltUnconditionalEtaTot lam),
        let s := akltUnconditionalLrSpec lam (le_of_lt hPos) hEtaLt hE1Nonneg hEtaNonneg
        gaussianLrContraction (49 / 125) (13 / 5) 1 (26 / 5) (1 / 1000) 34 < 76 / 100 ∧
        s.r1 < 1 / 2 ∧
        s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ ∧
        s.alphaTot ≤ s.α_cap ∧
        (69 / 100 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0)) ∧
    (∀ (lam : ℝ) (hPos : 0 < lam), lam ≤ 23 / 10000 →
      (∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t < t0 → quadEig lam t < 0) ∧
      (negMarshallH lam (0, 2) (2, 0) < 0) ∧
      (∃ (hE1Nonneg : 0 ≤ step1CompleteE1 lam (2 / 25) (3 / 20)),
        let s := akltConditionalBufferedSpec lam (le_of_lt hPos) hE1Nonneg
        s.r1 < 1 / 2 ∧
        s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ ∧
        s.alphaTot ≤ s.α_cap ∧
        (58 / 100 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0)) := by
  refine ⟨fun lam hPos hUp => ?_, fun lam hPos hUp => ?_⟩
  · have hThm1 := thm_ahng_brauer_quadrupole_rp_and_stoquasticity_obstruction lam 1
    have hRP := hThm1.2.2.2.1.1 (by linarith)
    have hStoq : negMarshallH lam (0, 2) (2, 0) < 0 := by rw [hThm1.2.2.2.2.1]; linarith
    have hLtqo : ∀ L : ℕ, 2 ≤ L → |superLtqoJ0 L| ≤ 9 / (3 : ℝ) ^ L := fun L hL => by
      have hEqL : 0 + 2 + (L - 2) = L := by omega
      have hT3 := (thm_ahng_su2_aklt_super_ltqo_exact_closed_form 0 (L - 2) 0).2.2.2.2.1
      rwa [hEqL] at hT3
    exact ⟨hRP, hStoq, hLtqo, aklt_unconditional_gaussian_lr_cert lam hPos hUp⟩
  · have hThm1 := thm_ahng_brauer_quadrupole_rp_and_stoquasticity_obstruction lam 1
    have hRP := hThm1.2.2.2.1.1 (by linarith)
    have hStoq : negMarshallH lam (0, 2) (2, 0) < 0 := by rw [hThm1.2.2.2.2.1]; linarith
    exact ⟨hRP, hStoq, aklt_conditional_buffered_step1_cert lam hPos hUp⟩

end AKLTHaldaneNonFFSpectralGap
end Work

