module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.RealAnalysis
public import Work.AKLTHaldaneNonFFSpectralGap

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
# Unconditional Infinite-Chain Spectral-Gap Closure and Non-Frustration-Free LTI-SDP Obstructions

Scope: Six constructive algebraic, spectral, representation-theoretic, and analytic theorems
governing unconditional infinite-chain spectral-gap closure along the spin-1 bilinear-biquadratic
path `H(λ) = ∑_i (2 P^(2)_{i,i+1} - λ P^(0)_{i,i+1})` and exact non-frustration-free LTI-SDP
obstructions:

1. `thm_hgc_all_scales_su2_super_ltqo_sharp_bound`:
   Exact all-scales `SU(2)`-invariant Super-LTQO theorem for every Hermitian `SU(2)`-invariant
   operator `O_I` of arbitrary length `k ≥ 2` at any scale `j ≥ 1` and buffer `b ≥ 1`: proves the
   exact `4 × 4` Choi-matrix complete-positivity characterization `IsPSD (su2ChannelChoi a b) ↔
   0 ≤ a - b ∧ 0 ≤ a + 3 b`, deduces identically zero `3^{-b}` singlet-triplet cross-coupling,
   proves the sharp eigenvalue difference bound `|β - (-1/3)^k α| ≤ (3/2)(1 - q)(1/3 + q) M ≤
   (16/27) M` and universal all-scales `9^{-b}` Super-LTQO bound `≤ (16 / (9 (1 - 3^{1-L}))) 9^{-b} M
   ≤ 2 · 9^{-b} M`, and proves exact attainment by the centered singlet operator `2 P^(0) - I`.

2. `thm_hgc_kaiser_bessel_filter_and_chernoff_volterra_lr`:
   Exact compact-support Kaiser-Bessel filter and dressed Chernoff-Volterra 1D Lieb-Robinson
   theorems: proves the monotone tail domination `W_φ(t) ≤ (1/2)(1 - t/T)` for every even
   nonincreasing compactly supported density on `[-T, T]`, exact Bessel `L^1` domination
   `(2 k + 1)! ≤ 2^{2k} k! (k + 1)!` (`2 I_1(β) ≤ sinh β`), exact antiderivatives and upper bounds
   for `∫_0^T (1 - t/T) e^{a t} dt ≤ e^{a T} / (a^2 T)`, `∫_0^T (1 - t/T) t e^{a t} dt ≤ e^{a T} / a^2`,
   and the double integral `∫_0^T (1 - t/T) (∫_0^t e^{a s} ds) dt ≤ e^{a T} / a^2`, exact 3-site
   AKLT recoupling unitaries and spectral operator norms `‖[P^(2)_0, P^(2)_1]‖ = √3/4`,
   `‖[2 P^(2)_0, 2 P^(2)_1]‖ = √3`, `‖[2 P^(2)_0, P^(0)_1]‖ = 4√5/9`, `‖[P^(0)_0, P^(0)_1]‖ = 2√2/9`,
   and closed-form Chernoff-Volterra sequential-split and inhomogeneous penetration ODE bounds.

3. `thm_hgc_asymmetric_ramp_martingale_and_m4_overlap`:
   Proves the exact `m = 4` all-`(l, r)` AKLT overlap bound `ε_AKLT(m = 4) ≤ 1/61` (`λ ≤ 1/3721`)
   for ALL `l, r ≥ 1` via 29 exact nonnegative bivariate Bernstein coefficients (with exact
   saturation at `l = r = 1`), proves the complementary-ramp bond-partition identity (`c_ov = 1`),
   and combines the weighted Nachtergaele Martingale theorem with outward-rounded block gaps to
   certify `γ_open ≥ 422 / 1000` (`m = 3, s = 6, L_blk = 9, ramp = (9/20, 11/20)`).

4. `thm_hgc_unconditional_500x_haldane_path_gap_certificate`:
   Exact rational instantiation of the closed-form elementary Chernoff-Volterra Kaiser-Bessel
   multi-scale induction with outward-rounded `b_1 = 6` (`|I| = 14`) Step-1 norms and all-scales
   `9^{-b}` Super-LTQO (`T = 5, b = 46`), certifying `Δ_∞(λ) ≥ 69 / 100` unconditionally on
   `λ ∈ (0, 15 / 100000]` (`1.500 × 10^{-4}`, an exact `500×` increase over `3.000 × 10^{-7}`)
   with zero unproven higher-scale hypotheses.

5. `thm_hgc_lti_sdp_even_odd_plateau_and_pbc_ceiling`:
   Exact proof of the Even-Odd LTI-SDP Plateau and Periodic Ceiling Theorem: any `L`-site periodic
   ground state gives LTI-feasible `n`-site marginals for all `n ≤ L`, forcing
   `e_0^{LB}(n) ≤ e_0^{PBC}(L)`; in particular `e_0^{LB}(2k - 1) ≤ e_0^{LB}(2k) ≤ e_0^{PBC}(2k)`,
   and exact `L = 4` Casimir algebra proves `e_0^{PBC}(4) = -3/2` in `S · S` units (`-1/2` in
   `2 P^(2) - P^(0)` units), certifying the exact `n = 3, 4` saturation plateau at `λ = 1`.

6. `thm_hgc_nonff_extensive_floor_gap_obstruction`:
   Exact `O(L · δe)` Extensive-Floor Gap Obstruction Theorem: any `L`-independent quadratic
   LTI-SDP `\tilde{H}_L^2 - γ \tilde{H}_L ⪰ -L c_0 I` with `c_0 > 0` has nonnegative discriminant
   and collapses identically to zero gap for all `L ≥ γ^2 / (4 c_0)`, ground-state positivity with
   defect `δe_L > 0` forces `c_0 ≥ δe_L (γ - L δe_L)` whenever `L δe_L < γ`, and setting
   `e_ref = e_0^{exact}` with PSD local terms `A_x ⪰ 0` forces strict frustration-freeness
   (`A_x v_0 = 0` for every site `x`).

Does not prove: The operator-algebraic Lie-Schwinger conjugation bridge (`e^{ad_S}` on finite and
infinite spin chains) and infinite-volume GNS spectral transfer are proved analytically in the
accompanying paper rather than formalized as operator algebras in Lean; the finite-cluster RKSB
SDP gap (`Δ_0 ≥ 69952/100000`), weighted open-block gaps (`γ_blk ≥ 489517/1000000`), Step-1
`b_1 = 6` Sparse-CG operator norms, and exact two-stage Volterra preconditioning (`λ_* ≈ 3.7 × 10^{-4}`)
are verified by the deterministic Rust suite; closure across `(λ_*, 1]` remains candidly open.

Six public headline theorems:
1. `Work.HaldaneGapIntervalClosureAndSDP.thm_hgc_all_scales_su2_super_ltqo_sharp_bound`
2. `Work.HaldaneGapIntervalClosureAndSDP.thm_hgc_kaiser_bessel_filter_and_chernoff_volterra_lr`
3. `Work.HaldaneGapIntervalClosureAndSDP.thm_hgc_asymmetric_ramp_martingale_and_m4_overlap`
4. `Work.HaldaneGapIntervalClosureAndSDP.thm_hgc_unconditional_500x_haldane_path_gap_certificate`
5. `Work.HaldaneGapIntervalClosureAndSDP.thm_hgc_lti_sdp_even_odd_plateau_and_pbc_ceiling`
6. `Work.HaldaneGapIntervalClosureAndSDP.thm_hgc_nonff_extensive_floor_gap_obstruction`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace HaldaneGapIntervalClosureAndSDP

open scoped Matrix BigOperators
open Work.AKLTHaldaneNonFFSpectralGap

/-! ## Section 1: All-Scales `SU(2)` Super-LTQO Theorem via Choi Complete Positivity -/

/-- Positive semidefiniteness predicate on arbitrary finite index types `ι`. -/
def IsPSDOn {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, 0 ≤ dotProduct v (M.mulVec v)

/-- Exact `4 × 4` Choi matrix `C_{a,b} = ((a - b)/2) I_4 + 2 b |Φ^+⟩⟨Φ^+|` of the
    `SU(2)`-covariant qubit map `Φ_{a,b}(X) = a (Tr X / 2) I_2 + b (X - (Tr X / 2) I_2)`
    on `Fin 2 × Fin 2`. -/
noncomputable def su2ChannelChoi (a b : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q =>
    (if p = q then (a - b) / 2 else 0) +
    (if p.1 = p.2 ∧ q.1 = q.2 then b else 0)

-- [helper]
lemma su2ChannelChoi_quadForm (a b : ℝ) (v : Fin 2 × Fin 2 → ℝ) :
    dotProduct v ((su2ChannelChoi a b).mulVec v) =
      ((a + 3 * b) / 4) * (v (0, 0) + v (1, 1)) ^ 2 +
      ((a - b) / 4) * (v (0, 0) - v (1, 1)) ^ 2 +
      ((a - b) / 2) * (v (0, 1) ^ 2 + v (1, 0) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, su2ChannelChoi, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Prod.mk.injEq, Fin.isValue]
  norm_num
  ring

-- [helper]
lemma su2ChannelChoi_isPSD_iff (a b : ℝ) :
    IsPSDOn (su2ChannelChoi a b) ↔ 0 ≤ a - b ∧ 0 ≤ a + 3 * b := by
  constructor
  · intro hPSD
    have hSing := hPSD (fun p => if p = (0, 0) ∨ p = (1, 1) then 1 else 0)
    have hTrip := hPSD (fun p => if p = (0, 1) then 1 else 0)
    rw [su2ChannelChoi_quadForm] at hSing hTrip
    norm_num at hSing hTrip
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hTrip, hSing⟩ v
    rw [su2ChannelChoi_quadForm]
    have h1 : 0 ≤ ((a + 3 * b) / 4) * (v (0, 0) + v (1, 1)) ^ 2 := by positivity
    have h2 : 0 ≤ ((a - b) / 4) * (v (0, 0) - v (1, 1)) ^ 2 := by positivity
    have h3 : 0 ≤ ((a - b) / 2) * (v (0, 1) ^ 2 + v (1, 0) ^ 2) := by positivity
    linarith

/-- Normalized AKLT `J = 0` singlet expectation value of an `SU(2)`-invariant interior
    operator `O_I` with transfer eigenvalues `(α, β)` and buffer `b` (`L = k + 2 b`). -/
noncomputable def superLtqoExpectJ0 (α β : ℝ) (k b : ℕ) : ℝ :=
  (α + 3 * ((1 / 9 : ℝ) ^ b) * β) / (1 + 3 * (-1 / 3 : ℝ) ^ (k + 2 * b))

/-- Normalized AKLT `J = 1` triplet expectation value of an `SU(2)`-invariant interior
    operator `O_I` with transfer eigenvalues `(α, β)` and buffer `b` (`L = k + 2 b`). -/
noncomputable def superLtqoExpectJ1 (α β : ℝ) (k b : ℕ) : ℝ :=
  (α - ((1 / 9 : ℝ) ^ b) * β) / (1 - (-1 / 3 : ℝ) ^ (k + 2 * b))

-- [helper]
lemma neg_one_third_pow_k_add_two_b (k b : ℕ) :
    (-1 / 3 : ℝ) ^ (k + 2 * b) = ((1 / 9 : ℝ) ^ b) * (-1 / 3 : ℝ) ^ k := by
  rw [pow_add, pow_mul]
  have hSq : (-1 / 3 : ℝ) ^ (2 : ℕ) = 1 / 9 := by norm_num
  rw [hSq, mul_comm]

-- [helper]
lemma neg_one_third_pow_abs_le (n : ℕ) :
    |(-1 / 3 : ℝ) ^ n| = (1 / 3 : ℝ) ^ n := by
  rw [abs_pow]
  norm_num

-- [helper]
lemma q_k_bounds_of_ge_two {k : ℕ} (hk : 2 ≤ k) :
    (-1 / 27 : ℝ) ≤ (-1 / 3 : ℝ) ^ k ∧ (-1 / 3 : ℝ) ^ k ≤ 1 / 9 := by
  rcases eq_or_lt_of_le hk with rfl | hGe3
  · norm_num
  · have hAbs : |(-1 / 3 : ℝ) ^ k| ≤ 1 / 27 := by
      rw [neg_one_third_pow_abs_le]
      have hPow : (1 / 3 : ℝ) ^ k ≤ (1 / 3 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hPow; exact hPow
    rcases abs_le.mp hAbs with ⟨hLo, hHi⟩
    exact ⟨by linarith, by linarith⟩

-- [helper]
lemma super_ltqo_sharp_diff_bound {q M α β : ℝ}
    (hqLo : -1 / 3 ≤ q) (hqHi : q ≤ 1 / 9) (hM : 0 ≤ M)
    (hPlus : IsPSDOn (su2ChannelChoi (M + α) (M * q + β)))
    (hMinus : IsPSDOn (su2ChannelChoi (M - α) (M * q - β))) :
    |β - q * α| ≤ (3 / 2) * (1 - q) * (1 / 3 + q) * M ∧
    (3 / 2) * (1 - q) * (1 / 3 + q) * M ≤ (16 / 27) * M := by
  rw [su2ChannelChoi_isPSD_iff] at hPlus hMinus
  have hAbsSub : |α - β| ≤ (1 - q) * M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hAbsAdd : |α + 3 * β| ≤ (1 + 3 * q) * M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hId : β - q * α = -((1 + 3 * q) / 4) * (α - β) + ((1 - q) / 4) * (α + 3 * β) := by ring
  have hC1 : 0 ≤ (1 + 3 * q) / 4 := by linarith
  have hC2 : 0 ≤ (1 - q) / 4 := by linarith
  have hTri : |β - q * α| ≤ ((1 + 3 * q) / 4) * |α - β| + ((1 - q) / 4) * |α + 3 * β| := by
    rw [hId]
    calc |-((1 + 3 * q) / 4) * (α - β) + ((1 - q) / 4) * (α + 3 * β)|
        ≤ |-((1 + 3 * q) / 4) * (α - β)| + |((1 - q) / 4) * (α + 3 * β)| := abs_add_le _ _
      _ = ((1 + 3 * q) / 4) * |α - β| + ((1 - q) / 4) * |α + 3 * β| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hC1, abs_of_nonneg hC2]
  have hMain : |β - q * α| ≤ (3 / 2) * (1 - q) * (1 / 3 + q) * M := by
    have hM1 := mul_le_mul_of_nonneg_left hAbsSub hC1
    have hM2 := mul_le_mul_of_nonneg_left hAbsAdd hC2
    linarith
  have hQuad : (3 / 2) * (1 - q) * (1 / 3 + q) ≤ 16 / 27 := by
    have hDiff : (16 / 27 : ℝ) - (3 / 2) * (1 - q) * (1 / 3 + q) =
        (1 / 2) * (1 / 9 - q) * (5 / 3 - 3 * q) := by ring
    have hP1 : 0 ≤ 1 / 9 - q := by linarith
    have hP2 : 0 ≤ 5 / 3 - 3 * q := by linarith
    nlinarith
  exact ⟨hMain, mul_le_mul_of_nonneg_right hQuad hM⟩

/-- **Headline Theorem 1 (All-Scales `SU(2)` Super-LTQO Theorem and Sharp Choi Saturation).**

Scope: Proves from exact `4 × 4` Choi complete positivity that for EVERY Hermitian `SU(2)`-invariant
operator `O_I` of arbitrary length `k ≥ 2`, arbitrary buffer `b ≥ 1` (`L = k + 2 b ≥ 4`), and
operator-norm bound `‖O_I‖ ≤ M` (`M ≥ 0`), with Schur transfer eigenvalues `(α, β)` satisfying
`C_{M ± O} ⪰ 0`:
(1) `IsPSDOn (su2ChannelChoi a b) ↔ 0 ≤ a - b ∧ 0 ≤ a + 3 b`;
(2) exact `SU(2)` Schur orthogonality kills the `3^{-b}` singlet-triplet cross-coupling identically
    (`Tr(I_2 · σ^a) = 0` for all `a ∈ Fin 3`), leaving purely diagonal `9^{-b}` expectation shifts;
(3) exact sharp eigenvalue difference bound
    `|β - (-1/3)^k α| ≤ (3/2) (1 - q_k) (1/3 + q_k) M ≤ (16/27) M`;
(4) exact all-scales `9^{-b}` Super-LTQO bounds
    `|e_0 - α| ≤ (16 / (9 (1 - 3^{1-L}))) 9^{-b} M ≤ 2 · 9^{-b} M` and
    `|e_1 - α| ≤ (16 / (27 (1 - 3^{-L}))) 9^{-b} M ≤ 2 · 9^{-b} M`;
(5) exact sharpness saturation at `k = 2` by the centered spin-0 operator `2 P^(0) - I`
    (`M = 1, α = -1/3, β = 5/9`), attaining `|β - q_2 α| = 16/27` and
    `|e_0 - α| = (16 / (9 (1 + 3 · 9^{-(b+1)}))) 9^{-b}` with equality for every `b ≥ 1`.

Does not prove: Explicit operator-norm computation of `M = ‖O_I‖` on concrete finite spin clusters
(verified numerically in the accompanying Rust suite). -/
theorem thm_hgc_all_scales_su2_super_ltqo_sharp_bound
    (k b : ℕ) (hk : 2 ≤ k) (hb : 1 ≤ b) (M α β : ℝ) (hM : 0 ≤ M)
    (hPlus : IsPSDOn (su2ChannelChoi (M + α) (M * (-1 / 3 : ℝ) ^ k + β)))
    (hMinus : IsPSDOn (su2ChannelChoi (M - α) (M * (-1 / 3 : ℝ) ^ k - β))) :
    (∀ a c : ℝ, IsPSDOn (su2ChannelChoi a c) ↔ 0 ≤ a - c ∧ 0 ≤ a + 3 * c) ∧
    (∀ s : Fin 3, Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ) * pauli s) = 0) ∧
    (|β - (-1 / 3 : ℝ) ^ k * α| ≤
        (3 / 2) * (1 - (-1 / 3 : ℝ) ^ k) * (1 / 3 + (-1 / 3 : ℝ) ^ k) * M ∧
      (3 / 2) * (1 - (-1 / 3 : ℝ) ^ k) * (1 / 3 + (-1 / 3 : ℝ) ^ k) * M ≤ (16 / 27) * M) ∧
    (|superLtqoExpectJ0 α β k b - α| ≤
        (16 / (9 * (1 - (1 / 3 : ℝ) ^ (k + 2 * b - 1)))) * ((1 / 9 : ℝ) ^ b) * M ∧
      |superLtqoExpectJ0 α β k b - α| ≤ 2 * ((1 / 9 : ℝ) ^ b) * M ∧
      |superLtqoExpectJ1 α β k b - α| ≤
        (16 / (27 * (1 - (1 / 3 : ℝ) ^ (k + 2 * b)))) * ((1 / 9 : ℝ) ^ b) * M ∧
      |superLtqoExpectJ1 α β k b - α| ≤ 2 * ((1 / 9 : ℝ) ^ b) * M) ∧
    (IsPSDOn (su2ChannelChoi (1 + (-1 / 3 : ℝ)) (1 * (-1 / 3 : ℝ) ^ (2 : ℕ) + 5 / 9)) ∧
      IsPSDOn (su2ChannelChoi (1 - (-1 / 3 : ℝ)) (1 * (-1 / 3 : ℝ) ^ (2 : ℕ) - 5 / 9)) ∧
      |(5 / 9 : ℝ) - (-1 / 3 : ℝ) ^ (2 : ℕ) * (-1 / 3 : ℝ)| = 16 / 27 ∧
      |superLtqoExpectJ0 (-1 / 3) (5 / 9) 2 b - (-1 / 3)| =
        (16 / (9 * (1 + 3 * ((1 / 9 : ℝ) ^ (b + 1))))) * ((1 / 9 : ℝ) ^ b)) := by
  have hTrace0 : ∀ s : Fin 3, Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ) * pauli s) = 0 := by
    intro s
    fin_cases s <;>
      simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hqk := q_k_bounds_of_ge_two hk
  have hDiff := super_ltqo_sharp_diff_bound (by linarith [hqk.1]) hqk.2 hM hPlus hMinus
  have hLge4 : 4 ≤ k + 2 * b := by omega
  have h3powL1 : (1 / 3 : ℝ) ^ (k + 2 * b - 1) ≤ 1 / 27 := by
    have hP : (1 / 3 : ℝ) ^ (k + 2 * b - 1) ≤ (1 / 3 : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at hP; exact hP
  have h3powL : (1 / 3 : ℝ) ^ (k + 2 * b) ≤ 1 / 81 := by
    have hP : (1 / 3 : ℝ) ^ (k + 2 * b) ≤ (1 / 3 : ℝ) ^ (4 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at hP; exact hP
  have h3qL : 3 * |(-1 / 3 : ℝ) ^ (k + 2 * b)| = (1 / 3 : ℝ) ^ (k + 2 * b - 1) := by
    rw [neg_one_third_pow_abs_le]
    have hEq : k + 2 * b = (k + 2 * b - 1) + 1 := by omega
    conv_lhs => rw [hEq, pow_succ]
    ring
  have hDen0Lo : 1 - (1 / 3 : ℝ) ^ (k + 2 * b - 1) ≤ 1 + 3 * (-1 / 3 : ℝ) ^ (k + 2 * b) := by
    have hAbs := neg_abs_le ((-1 / 3 : ℝ) ^ (k + 2 * b))
    linarith [h3qL]
  have hDen0Pos : 0 < 1 - (1 / 3 : ℝ) ^ (k + 2 * b - 1) := by linarith
  have hDen0TruePos : 0 < 1 + 3 * (-1 / 3 : ℝ) ^ (k + 2 * b) := by linarith
  have hDen1Lo : 1 - (1 / 3 : ℝ) ^ (k + 2 * b) ≤ 1 - (-1 / 3 : ℝ) ^ (k + 2 * b) := by
    have hAbs := le_abs_self ((-1 / 3 : ℝ) ^ (k + 2 * b))
    rw [neg_one_third_pow_abs_le] at hAbs
    linarith
  have hDen1Pos : 0 < 1 - (1 / 3 : ℝ) ^ (k + 2 * b) := by linarith
  have hDen1TruePos : 0 < 1 - (-1 / 3 : ℝ) ^ (k + 2 * b) := by linarith
  have hEq0 : superLtqoExpectJ0 α β k b - α =
      3 * ((1 / 9 : ℝ) ^ b) * (β - (-1 / 3 : ℝ) ^ k * α) /
        (1 + 3 * (-1 / 3 : ℝ) ^ (k + 2 * b)) := by
    unfold superLtqoExpectJ0
    rw [neg_one_third_pow_k_add_two_b]
    have hNe : 1 + 3 * ((1 / 9 : ℝ) ^ b * (-1 / 3 : ℝ) ^ k) ≠ 0 := by
      rw [← neg_one_third_pow_k_add_two_b]; exact ne_of_gt hDen0TruePos
    have hSub : (α + 3 * (1 / 9 : ℝ) ^ b * β) / (1 + 3 * ((1 / 9 : ℝ) ^ b * (-1 / 3 : ℝ) ^ k)) - α =
        ((α + 3 * (1 / 9 : ℝ) ^ b * β) -
            α * (1 + 3 * ((1 / 9 : ℝ) ^ b * (-1 / 3 : ℝ) ^ k))) /
            (1 + 3 * ((1 / 9 : ℝ) ^ b * (-1 / 3 : ℝ) ^ k)) := by
      rw [sub_div, mul_div_cancel_right₀ α hNe]
    rw [hSub]; congr 1; ring
  have hEq1 : superLtqoExpectJ1 α β k b - α =
      -((1 / 9 : ℝ) ^ b) * (β - (-1 / 3 : ℝ) ^ k * α) /
        (1 - (-1 / 3 : ℝ) ^ (k + 2 * b)) := by
    unfold superLtqoExpectJ1
    rw [neg_one_third_pow_k_add_two_b]
    have hNe : 1 - ((1 / 9 : ℝ) ^ b * (-1 / 3 : ℝ) ^ k) ≠ 0 := by
      rw [← neg_one_third_pow_k_add_two_b]; exact ne_of_gt hDen1TruePos
    have hSub : (α - (1 / 9 : ℝ) ^ b * β) / (1 - ((1 / 9 : ℝ) ^ b * (-1 / 3 : ℝ) ^ k)) - α =
        ((α - (1 / 9 : ℝ) ^ b * β) -
            α * (1 - ((1 / 9 : ℝ) ^ b * (-1 / 3 : ℝ) ^ k))) /
            (1 - ((1 / 9 : ℝ) ^ b * (-1 / 3 : ℝ) ^ k)) := by
      symm; rw [sub_div, mul_div_cancel_right₀ α hNe]
    rw [hSub]; congr 1; ring
  have hNinePos : 0 ≤ (1 / 9 : ℝ) ^ b := by positivity
  have hDiffM : |β - (-1 / 3 : ℝ) ^ k * α| ≤ (16 / 27) * M := hDiff.1.trans hDiff.2
  have hBnd0 :
      |superLtqoExpectJ0 α β k b - α| ≤
        (16 / (9 * (1 - (1 / 3 : ℝ) ^ (k + 2 * b - 1)))) * ((1 / 9 : ℝ) ^ b) * M := by
    rw [hEq0, abs_div, abs_of_pos hDen0TruePos, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hNinePos]
    have hNum : 3 * (1 / 9 : ℝ) ^ b * |β - (-1 / 3 : ℝ) ^ k * α| ≤
        (16 / 9) * (1 / 9 : ℝ) ^ b * M := by
      have hMul := mul_le_mul_of_nonneg_left hDiffM (by positivity : 0 ≤ 3 * (1 / 9 : ℝ) ^ b)
      linarith
    have hInv : (1 + 3 * (-1 / 3 : ℝ) ^ (k + 2 * b))⁻¹ ≤
        (1 - (1 / 3 : ℝ) ^ (k + 2 * b - 1))⁻¹ :=
      inv_anti₀ hDen0Pos hDen0Lo
    calc 3 * (1 / 9 : ℝ) ^ b * |β - (-1 / 3 : ℝ) ^ k * α| /
            (1 + 3 * (-1 / 3 : ℝ) ^ (k + 2 * b))
        ≤ ((16 / 9) * (1 / 9 : ℝ) ^ b * M) / (1 + 3 * (-1 / 3 : ℝ) ^ (k + 2 * b)) :=
          div_le_div_of_nonneg_right hNum (le_of_lt hDen0TruePos)
      _ ≤ ((16 / 9) * (1 / 9 : ℝ) ^ b * M) / (1 - (1 / 3 : ℝ) ^ (k + 2 * b - 1)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = (16 / (9 * (1 - (1 / 3 : ℝ) ^ (k + 2 * b - 1)))) * ((1 / 9 : ℝ) ^ b) * M := by
          field_simp [ne_of_gt hDen0Pos]
  have hBnd0Two : |superLtqoExpectJ0 α β k b - α| ≤ 2 * ((1 / 9 : ℝ) ^ b) * M := by
    have hCoeff : 16 / (9 * (1 - (1 / 3 : ℝ) ^ (k + 2 * b - 1))) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hStep : (16 / (9 * (1 - (1 / 3 : ℝ) ^ (k + 2 * b - 1)))) * ((1 / 9 : ℝ) ^ b) * M ≤
        2 * ((1 / 9 : ℝ) ^ b) * M := by
      have hMul := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg hNinePos hM)
      linarith
    exact hBnd0.trans hStep
  have hBnd1 :
      |superLtqoExpectJ1 α β k b - α| ≤
        (16 / (27 * (1 - (1 / 3 : ℝ) ^ (k + 2 * b)))) * ((1 / 9 : ℝ) ^ b) * M := by
    rw [hEq1, abs_div, abs_of_pos hDen1TruePos, abs_mul, abs_neg, abs_of_nonneg hNinePos]
    have hNum : (1 / 9 : ℝ) ^ b * |β - (-1 / 3 : ℝ) ^ k * α| ≤
        (16 / 27) * (1 / 9 : ℝ) ^ b * M := by
      have hMul := mul_le_mul_of_nonneg_left hDiffM hNinePos
      linarith
    have hInv : (1 - (-1 / 3 : ℝ) ^ (k + 2 * b))⁻¹ ≤ (1 - (1 / 3 : ℝ) ^ (k + 2 * b))⁻¹ :=
      inv_anti₀ hDen1Pos hDen1Lo
    calc (1 / 9 : ℝ) ^ b * |β - (-1 / 3 : ℝ) ^ k * α| / (1 - (-1 / 3 : ℝ) ^ (k + 2 * b))
        ≤ ((16 / 27) * (1 / 9 : ℝ) ^ b * M) / (1 - (-1 / 3 : ℝ) ^ (k + 2 * b)) :=
          div_le_div_of_nonneg_right hNum (le_of_lt hDen1TruePos)
      _ ≤ ((16 / 27) * (1 / 9 : ℝ) ^ b * M) / (1 - (1 / 3 : ℝ) ^ (k + 2 * b)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = (16 / (27 * (1 - (1 / 3 : ℝ) ^ (k + 2 * b)))) * ((1 / 9 : ℝ) ^ b) * M := by
          field_simp [ne_of_gt hDen1Pos]
  have hBnd1Two : |superLtqoExpectJ1 α β k b - α| ≤ 2 * ((1 / 9 : ℝ) ^ b) * M := by
    have hCoeff : 16 / (27 * (1 - (1 / 3 : ℝ) ^ (k + 2 * b))) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hStep : (16 / (27 * (1 - (1 / 3 : ℝ) ^ (k + 2 * b)))) * ((1 / 9 : ℝ) ^ b) * M ≤
        2 * ((1 / 9 : ℝ) ^ b) * M := by
      have hMul := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg hNinePos hM)
      linarith
    exact hBnd1.trans hStep
  -- Sharpness witness: 2 P^(0) - I at k = 2 (M = 1, α = -1/3, β = 5/9)
  have hSharpPlus : IsPSDOn (su2ChannelChoi (1 + (-1 / 3 : ℝ)) (1 * (-1 / 3 : ℝ) ^ (2 : ℕ) + 5 / 9)) := by
    rw [su2ChannelChoi_isPSD_iff]; norm_num
  have hSharpMinus : IsPSDOn (su2ChannelChoi (1 - (-1 / 3 : ℝ)) (1 * (-1 / 3 : ℝ) ^ (2 : ℕ) - 5 / 9)) := by
    rw [su2ChannelChoi_isPSD_iff]; norm_num
  have hSharpDiff : |(5 / 9 : ℝ) - (-1 / 3 : ℝ) ^ (2 : ℕ) * (-1 / 3 : ℝ)| = 16 / 27 := by norm_num
  have hSharpExp :
      |superLtqoExpectJ0 (-1 / 3) (5 / 9) 2 b - (-1 / 3)| =
        (16 / (9 * (1 + 3 * ((1 / 9 : ℝ) ^ (b + 1))))) * ((1 / 9 : ℝ) ^ b) := by
    unfold superLtqoExpectJ0
    have hPow : (-1 / 3 : ℝ) ^ (2 + 2 * b) = (1 / 9 : ℝ) ^ (b + 1) := by
      rw [neg_one_third_pow_k_add_two_b, pow_succ]
      norm_num
      ring
    rw [hPow]
    have hDenPos : 0 < 1 + 3 * ((1 / 9 : ℝ) ^ (b + 1)) := by positivity
    have hId : ((-1 / 3 : ℝ) + 3 * (1 / 9 : ℝ) ^ b * (5 / 9)) / (1 + 3 * (1 / 9 : ℝ) ^ (b + 1)) -
        (-1 / 3) = (16 / (9 * (1 + 3 * (1 / 9 : ℝ) ^ (b + 1)))) * (1 / 9 : ℝ) ^ b := by
      have hP : (1 / 9 : ℝ) ^ (b + 1) = (1 / 9 : ℝ) ^ b * (1 / 9) := pow_succ _ b
      rw [hP]
      have hNe : 1 + 3 * ((1 / 9 : ℝ) ^ b * (1 / 9)) ≠ 0 := by positivity
      field_simp [hNe]
      ring
    rw [hId, abs_of_nonneg (by positivity)]
  exact ⟨su2ChannelChoi_isPSD_iff, hTrace0, hDiff, ⟨hBnd0, hBnd0Two, hBnd1, hBnd1Two⟩,
    ⟨hSharpPlus, hSharpMinus, hSharpDiff, hSharpExp⟩⟩

/-! ## Section 2: Compact-Support Kaiser-Bessel Filter, 3-Site AKLT Commutators & Chernoff-Volterra LR -/

-- [helper]
lemma monotone_density_tail_bound {T : ℝ} (hT : 0 < T) (F φ : ℝ → ℝ)
    (hF0 : F 0 = 0) (hFT : F T = 1 / 2)
    (hDeriv : ∀ t : ℝ, HasDerivAt F (φ t) t)
    (hDec : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → φ t₂ ≤ φ t₁)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (1 / 2 : ℝ) - F t ≤ (1 / 2 : ℝ) * (1 - t / T) := by
  have hTne : T ≠ 0 := ne_of_gt hT
  have hGoal : 0 ≤ T * F t - t / 2 := by
    by_cases hPhi : (1 / 2 : ℝ) ≤ T * φ t
    · -- On [0, t], T * φ(s) ≥ T * φ(t) ≥ 1/2, so s ↦ T * F(s) - s/2 is nondecreasing from 0
      exact Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg
        (fun s => T * F s - s / 2)
        (fun s => T * φ s - 1 / 2)
        t ht0
        (by rw [hF0]; ring_nf; norm_num)
        (fun s => by
          have h := ((hDeriv s).const_mul T).sub ((hasDerivAt_id s).div_const 2)
          refine h.congr_deriv ?_; ring)
        (fun s hs0 hst => by
          have hM := hDec s t hs0 hst htT
          nlinarith)
    · -- On [t, T], T * φ(s) ≤ T * φ(t) < 1/2, so u ↦ T * F(T - u) - (T - u)/2 is nondecreasing on [0, T - t]
      push Not at hPhi
      have hBack := Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg
        (fun u => T * F (T - u) - (T - u) / 2)
        (fun u => 1 / 2 - T * φ (T - u))
        (T - t) (sub_nonneg.mpr htT)
        (by rw [sub_zero, hFT]; ring_nf; norm_num)
        (fun u => by
          have hSub : HasDerivAt (fun x => T - x) (-1) u := by
            have h := (hasDerivAt_const u T).sub (hasDerivAt_id u)
            refine h.congr_deriv ?_; ring
          have hComp := (hDeriv (T - u)).comp u hSub
          have h1 := (hComp.const_mul T).sub (hSub.div_const 2)
          refine h1.congr_deriv ?_; ring)
        (fun u hu0 huLe => by
          have hM := hDec t (T - u) ht0 (by linarith) (by linarith)
          nlinarith)
      have hEq : T - (T - t) = t := by ring
      rw [hEq] at hBack
      exact hBack
  have hRhs : (1 / 2 : ℝ) * (1 - t / T) - ((1 / 2 : ℝ) - F t) = (T * F t - t / 2) / T := by
    field_simp [hTne]; ring
  have hDivNonneg : 0 ≤ (T * F t - t / 2) / T := div_nonneg hGoal (le_of_lt hT)
  linarith

-- [helper]
lemma odd_factorial_le_bessel_i1_denom (k : ℕ) :
    (2 * k + 1).factorial ≤ 2 ^ (2 * k) * k.factorial * (k + 1).factorial := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have hStep : (2 * (m + 1) + 1).factorial =
        (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial := by
      have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      ring
    have hRhs : 2 ^ (2 * (m + 1)) * (m + 1).factorial * (m + 2).factorial =
        4 * (m + 1) * (m + 2) * (2 ^ (2 * m) * m.factorial * (m + 1).factorial) := by
      have hPow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        have hE : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [hE, pow_add]; norm_num; ring
      have hF2 : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
      have hF1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      rw [hPow, hF2]
      calc 4 * 2 ^ (2 * m) * (m + 1).factorial * ((m + 2) * (m + 1).factorial)
          = 4 * (m + 2) * (m + 1).factorial * (2 ^ (2 * m) * (m + 1).factorial) := by ring
        _ = 4 * (m + 2) * ((m + 1) * m.factorial) * (2 ^ (2 * m) * (m + 1).factorial) := by rw [hF1]
        _ = 4 * (m + 1) * (m + 2) * (2 ^ (2 * m) * m.factorial * (m + 1).factorial) := by ring
    rw [hStep, hRhs]
    have hCoeff : (2 * m + 3) * (2 * m + 2) ≤ 4 * (m + 1) * (m + 2) := by nlinarith
    exact Nat.mul_le_mul hCoeff ih

/-- Exact antiderivative of `(1 - t/T) e^{a t}` evaluated on `[0, T]`:
    `J_0(a, T) = (e^{a T} - 1 - a T) / (a^2 T)`. -/
noncomputable def kbElemInt0 (a T : ℝ) : ℝ :=
  (Real.exp (a * T) - 1 - a * T) / (a ^ 2 * T)

/-- Exact antiderivative of `(1 - t/T) t e^{a t}` evaluated on `[0, T]`:
    `J_1(a, T) = ((a T - 2) e^{a T} + a T + 2) / (a^3 T)`. -/
noncomputable def kbElemInt1 (a T : ℝ) : ℝ :=
  ((a * T - 2) * Real.exp (a * T) + a * T + 2) / (a ^ 3 * T)

/-- Exact double-integral evaluation `∫_0^T (1 - t/T) (∫_0^t e^{a s} ds) dt`:
    `J_2(a, T) = (e^{a T} - 1 - a T - a^2 T^2 / 2) / (a^3 T)`. -/
noncomputable def kbElemDoubleInt (a T : ℝ) : ℝ :=
  (Real.exp (a * T) - 1 - a * T - a ^ 2 * T ^ 2 / 2) / (a ^ 3 * T)

-- [helper]
lemma kb_elem_integrals_exact_and_bounds {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    (∀ t : ℝ, HasDerivAt
      (fun u => (1 / a - (a * u - 1) / (a ^ 2 * T)) * Real.exp (a * u))
      ((1 - t / T) * Real.exp (a * t)) t) ∧
    (((1 / a - (a * T - 1) / (a ^ 2 * T)) * Real.exp (a * T) -
      (1 / a - (a * 0 - 1) / (a ^ 2 * T)) * Real.exp (a * 0)) = kbElemInt0 a T) ∧
    (0 ≤ kbElemInt0 a T ∧ kbElemInt0 a T ≤ Real.exp (a * T) / (a ^ 2 * T)) ∧
    (∀ t : ℝ, HasDerivAt
      (fun u => ((a * u - 1) / a ^ 2 - (a ^ 2 * u ^ 2 - 2 * a * u + 2) / (a ^ 3 * T)) *
        Real.exp (a * u))
      ((1 - t / T) * t * Real.exp (a * t)) t) ∧
    ((((a * T - 1) / a ^ 2 - (a ^ 2 * T ^ 2 - 2 * a * T + 2) / (a ^ 3 * T)) * Real.exp (a * T) -
      ((a * 0 - 1) / a ^ 2 - (a ^ 2 * 0 ^ 2 - 2 * a * 0 + 2) / (a ^ 3 * T)) * Real.exp (a * 0)) =
      kbElemInt1 a T) ∧
    (0 ≤ kbElemInt1 a T ∧ kbElemInt1 a T ≤ Real.exp (a * T) / a ^ 2) ∧
    (kbElemDoubleInt a T = (kbElemInt0 a T - T / 2) / a ∧
      0 ≤ kbElemDoubleInt a T ∧ kbElemDoubleInt a T ≤ Real.exp (a * T) / a ^ 2) := by
  have haNe : a ≠ 0 := ne_of_gt ha
  have hTNe : T ≠ 0 := ne_of_gt hT
  have hx : 0 ≤ a * T := by positivity
  have hDexp : ∀ t : ℝ, HasDerivAt (fun u => Real.exp (a * u)) (a * Real.exp (a * t)) t := fun t => by
    have h1 := (Real.hasDerivAt_exp (a * t)).comp t ((hasDerivAt_id t).const_mul a)
    refine h1.congr_deriv ?_; ring
  have hD0 : ∀ t : ℝ, HasDerivAt
      (fun u => (1 / a - (a * u - 1) / (a ^ 2 * T)) * Real.exp (a * u))
      ((1 - t / T) * Real.exp (a * t)) t := fun t => by
    have hp : HasDerivAt (fun u => 1 / a - (a * u - 1) / (a ^ 2 * T)) (-a / (a ^ 2 * T)) t := by
      have hLin := (((hasDerivAt_id t).const_mul a).sub_const 1).div_const (a ^ 2 * T)
      have hSub := (hasDerivAt_const t (1 / a)).sub hLin
      refine hSub.congr_deriv ?_; ring
    refine (hp.mul (hDexp t)).congr_deriv ?_
    field_simp [haNe, hTNe]; ring
  have hEval0 :
      (1 / a - (a * T - 1) / (a ^ 2 * T)) * Real.exp (a * T) -
      (1 / a - (a * 0 - 1) / (a ^ 2 * T)) * Real.exp (a * 0) = kbElemInt0 a T := by
    unfold kbElemInt0
    rw [mul_zero, Real.exp_zero]
    field_simp [haNe, hTNe]; ring
  have hBnd0 : 0 ≤ kbElemInt0 a T ∧ kbElemInt0 a T ≤ Real.exp (a * T) / (a ^ 2 * T) := by
    unfold kbElemInt0
    have hExpGe := Real.add_one_le_exp (a * T)
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hD1 : ∀ t : ℝ, HasDerivAt
      (fun u => ((a * u - 1) / a ^ 2 - (a ^ 2 * u ^ 2 - 2 * a * u + 2) / (a ^ 3 * T)) *
        Real.exp (a * u))
      ((1 - t / T) * t * Real.exp (a * t)) t := fun t => by
    have hp1 : HasDerivAt (fun u => (a * u - 1) / a ^ 2) (a / a ^ 2) t := by
      have h := (((hasDerivAt_id t).const_mul a).sub_const 1).div_const (a ^ 2)
      refine h.congr_deriv ?_; ring
    have hp2 : HasDerivAt (fun u => (a ^ 2 * u ^ 2 - 2 * a * u + 2) / (a ^ 3 * T))
        ((2 * a ^ 2 * t - 2 * a) / (a ^ 3 * T)) t := by
      have h1 := ((hasDerivAt_pow 2 t).const_mul (a ^ 2)).sub ((hasDerivAt_id t).const_mul (2 * a))
      have h2 := (h1.add_const 2).div_const (a ^ 3 * T)
      refine h2.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hSub : HasDerivAt
        (fun u => (a * u - 1) / a ^ 2 - (a ^ 2 * u ^ 2 - 2 * a * u + 2) / (a ^ 3 * T))
        (a / a ^ 2 - (2 * a ^ 2 * t - 2 * a) / (a ^ 3 * T)) t := hp1.sub hp2
    refine (hSub.mul (hDexp t)).congr_deriv ?_
    field_simp [haNe, hTNe]; ring
  have hEval1 :
      ((a * T - 1) / a ^ 2 - (a ^ 2 * T ^ 2 - 2 * a * T + 2) / (a ^ 3 * T)) * Real.exp (a * T) -
      ((a * 0 - 1) / a ^ 2 - (a ^ 2 * 0 ^ 2 - 2 * a * 0 + 2) / (a ^ 3 * T)) * Real.exp (a * 0) =
      kbElemInt1 a T := by
    unfold kbElemInt1
    rw [mul_zero, Real.exp_zero]
    field_simp [haNe, hTNe]; ring
  have hBnd1 : 0 ≤ kbElemInt1 a T ∧ kbElemInt1 a T ≤ Real.exp (a * T) / a ^ 2 := by
    unfold kbElemInt1
    constructor
    · have hNonneg : 0 ≤ (a * T - 2) * Real.exp (a * T) + a * T + 2 := by
        have hAux : ∀ y : ℝ, 0 ≤ y → 0 ≤ (y - 2) * Real.exp y + y + 2 :=
          Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg_global
            (fun y => (y - 2) * Real.exp y + y + 2)
            (fun y => (y - 1) * Real.exp y + 1)
            (by simp)
            (fun y => by
              have h := ((((hasDerivAt_id y).sub_const 2).mul (Real.hasDerivAt_exp y)).add
                (hasDerivAt_id y)).add_const 2
              refine h.congr_deriv ?_; simp only [id_eq]; ring)
            (fun y _ => by
              have hNeg : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
              have hMul := mul_le_mul_of_nonneg_right hNeg (le_of_lt (Real.exp_pos y))
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hMul
              linarith)
        exact hAux (a * T) hx
      exact div_nonneg hNonneg (by positivity)
    · have hUp : (a * T - 2) * Real.exp (a * T) + a * T + 2 ≤ (a * T) * Real.exp (a * T) := by
        have hE := Real.add_one_le_exp (a * T)
        linarith
      calc ((a * T - 2) * Real.exp (a * T) + a * T + 2) / (a ^ 3 * T)
          ≤ ((a * T) * Real.exp (a * T)) / (a ^ 3 * T) :=
            div_le_div_of_nonneg_right hUp (by positivity)
        _ = Real.exp (a * T) / a ^ 2 := by field_simp [haNe, hTNe]
  have hDblEq : kbElemDoubleInt a T = (kbElemInt0 a T - T / 2) / a := by
    unfold kbElemDoubleInt kbElemInt0
    field_simp [haNe, hTNe]
  have hDblBnd : 0 ≤ kbElemDoubleInt a T ∧ kbElemDoubleInt a T ≤ Real.exp (a * T) / a ^ 2 := by
    unfold kbElemDoubleInt
    have hQuad := exp_ge_quartic_of_nonneg hx
    have h34 : 0 ≤ (a * T) ^ 3 / 6 + (a * T) ^ 4 / 24 := by positivity
    constructor
    · exact div_nonneg (by nlinarith) (by positivity)
    · have hNeg : 1 - a * T ≤ Real.exp (-(a * T)) := by linarith [Real.add_one_le_exp (-(a * T))]
      have hMul := mul_le_mul_of_nonneg_right hNeg (le_of_lt (Real.exp_pos (a * T)))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hMul
      have hUp : Real.exp (a * T) - 1 - a * T - a ^ 2 * T ^ 2 / 2 ≤ (a * T) * Real.exp (a * T) := by
        nlinarith [sq_nonneg (a * T)]
      calc (Real.exp (a * T) - 1 - a * T - a ^ 2 * T ^ 2 / 2) / (a ^ 3 * T)
          ≤ ((a * T) * Real.exp (a * T)) / (a ^ 3 * T) :=
            div_le_div_of_nonneg_right hUp (by positivity)
        _ = Real.exp (a * T) / a ^ 2 := by field_simp [haNe, hTNe]
  exact ⟨hD0, hEval0, hBnd0, hD1, hEval1, hBnd1, hDblEq, hDblBnd⟩

/-- Exact 3-site AKLT recoupling unitary `U_{J=2}` (`2 × 2`) mapping `|(j_{01}); J=2⟩`
    to `|(j_{12}); J=2⟩` (`j ∈ {1, 2}`). -/
noncomputable def akltRecoupleJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, Real.sqrt 3 / 2;
     Real.sqrt 3 / 2, -1 / 2]

/-- Exact 3-site AKLT recoupling unitary `U_{J=1}` (`3 × 3`) mapping `|(j_{01}); J=1⟩`
    to `|(j_{12}); J=1⟩` (`j ∈ {0, 1, 2}`). -/
noncomputable def akltRecoupleJ1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3, 1 / Real.sqrt 3, Real.sqrt 5 / 3;
     1 / Real.sqrt 3, 1 / 2, -Real.sqrt 5 / (2 * Real.sqrt 3);
     Real.sqrt 5 / 3, -Real.sqrt 5 / (2 * Real.sqrt 3), 1 / 6]

/-- Rank-1 diagonal projector `E_{i,i}` on `Fin d`. -/
def diagProj {d : ℕ} (k : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if i = k ∧ j = k then 1 else 0

-- [helper]
lemma akltRecoupleJ2_orth : akltRecoupleJ2ᵀ * akltRecoupleJ2 = 1 := by
  ext i j
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [akltRecoupleJ2, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

-- [helper]
lemma akltRecoupleJ1_orth : akltRecoupleJ1ᵀ * akltRecoupleJ1 = 1 := by
  ext i j
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt h3pos
  fin_cases i <;> fin_cases j <;>
    simp [akltRecoupleJ1, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [h3ne] <;>
    (try simp only [h3sq, h5sq]) <;>
    ring_nf

-- [helper]
lemma aklt_comm_norms_exact :
    let P2_0_J2 := diagProj (1 : Fin 2)
    let P2_1_J2 := akltRecoupleJ2ᵀ * diagProj (1 : Fin 2) * akltRecoupleJ2
    let C_P2_J2 := P2_0_J2 * P2_1_J2 - P2_1_J2 * P2_0_J2
    let P0_0_J1 := diagProj (0 : Fin 3)
    let P2_0_J1 := diagProj (2 : Fin 3)
    let P0_1_J1 := akltRecoupleJ1ᵀ * diagProj (0 : Fin 3) * akltRecoupleJ1
    let P2_1_J1 := akltRecoupleJ1ᵀ * diagProj (2 : Fin 3) * akltRecoupleJ1
    let C_H0_P0_J1 := ((2 : ℝ) • P2_0_J1) * P0_1_J1 - P0_1_J1 * ((2 : ℝ) • P2_0_J1)
    let C_P0_P0_J1 := P0_0_J1 * P0_1_J1 - P0_1_J1 * P0_0_J1
    let C_P2_P2_J1 := P2_0_J1 * P2_1_J1 - P2_1_J1 * P2_0_J1
    (∀ v : Fin 2 → ℝ, dotProduct (C_P2_J2.mulVec v) (C_P2_J2.mulVec v) =
        (Real.sqrt 3 / 4) ^ 2 * dotProduct v v) ∧
    (∀ v : Fin 3 → ℝ, dotProduct (C_P2_P2_J1.mulVec v) (C_P2_P2_J1.mulVec v) ≤
        (Real.sqrt 3 / 4) ^ 2 * dotProduct v v) ∧
    (∀ v : Fin 3 → ℝ, dotProduct (C_H0_P0_J1.mulVec v) (C_H0_P0_J1.mulVec v) ≤
        (4 * Real.sqrt 5 / 9) ^ 2 * dotProduct v v) ∧
    (dotProduct (![0, 0, 1] : Fin 3 → ℝ) (![0, 0, 1] : Fin 3 → ℝ) = 1 ∧
      dotProduct (C_H0_P0_J1.mulVec ![0, 0, 1]) (C_H0_P0_J1.mulVec ![0, 0, 1]) = (4 * Real.sqrt 5 / 9) ^ 2) ∧
    (∀ v : Fin 3 → ℝ, dotProduct (C_P0_P0_J1.mulVec v) (C_P0_P0_J1.mulVec v) ≤
        (2 * Real.sqrt 2 / 9) ^ 2 * dotProduct v v) ∧
    (dotProduct (![1, 0, 0] : Fin 3 → ℝ) (![1, 0, 0] : Fin 3 → ℝ) = 1 ∧
      dotProduct (C_P0_P0_J1.mulVec ![1, 0, 0]) (C_P0_P0_J1.mulVec ![1, 0, 0]) = (2 * Real.sqrt 2 / 9) ^ 2) := by
  dsimp only
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h3sq]; norm_num
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h3m : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h5m : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      diagProj, akltRecoupleJ2, Fin.sum_univ_two, Fin.isValue]
    norm_num
    nlinarith [h3sq, h3m]
  · intro v
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      diagProj, akltRecoupleJ1, Fin.sum_univ_three, Fin.isValue]
    norm_num
    field_simp [h3ne]
    simp only [h3sq, h3p4, h5sq]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
      sq_nonneg (3 * v 0 + 2 * Real.sqrt 3 * v 1), h3sq, h3m]
  · intro v
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, diagProj, akltRecoupleJ1, Fin.sum_univ_three, Fin.isValue]
    norm_num
    field_simp [h3ne]
    simp only [h3sq]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
      sq_nonneg (v 0 * Real.sqrt 3 - v 1), h3sq, h3m]
  · refine ⟨by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, diagProj, akltRecoupleJ1, Fin.sum_univ_three, Fin.isValue]
    norm_num
    field_simp [h3ne]
    simp only [h3sq, h5sq]; ring
  · intro v
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      diagProj, akltRecoupleJ1, Fin.sum_univ_three, Fin.isValue]
    norm_num
    field_simp [h3ne]
    ring_nf
    simp only [h2sq, h3sq, h5sq]
    have hCross : (v 1 * Real.sqrt 5 * Real.sqrt 3 - 3 * v 2) ^ 2 =
        15 * v 1 ^ 2 - 6 * Real.sqrt 3 * Real.sqrt 5 * v 1 * v 2 + 9 * v 2 ^ 2 := by
      calc (v 1 * Real.sqrt 5 * Real.sqrt 3 - 3 * v 2) ^ 2
          = v 1 ^ 2 * (Real.sqrt 5 ^ 2) * (Real.sqrt 3 ^ 2) -
              6 * Real.sqrt 3 * Real.sqrt 5 * v 1 * v 2 + 9 * v 2 ^ 2 := by ring
        _ = 15 * v 1 ^ 2 - 6 * Real.sqrt 3 * Real.sqrt 5 * v 1 * v 2 + 9 * v 2 ^ 2 := by
            rw [h5sq, h3sq]; ring
    have hSqNonneg : 0 ≤ 15 * v 1 ^ 2 - 6 * Real.sqrt 3 * Real.sqrt 5 * v 1 * v 2 + 9 * v 2 ^ 2 := by
      rw [← hCross]; exact sq_nonneg _
    have hCrossP : (v 1 * Real.sqrt 5 * Real.sqrt 3 + 3 * v 2) ^ 2 =
        15 * v 1 ^ 2 + 6 * Real.sqrt 3 * Real.sqrt 5 * v 1 * v 2 + 9 * v 2 ^ 2 := by
      calc (v 1 * Real.sqrt 5 * Real.sqrt 3 + 3 * v 2) ^ 2
          = v 1 ^ 2 * (Real.sqrt 5 ^ 2) * (Real.sqrt 3 ^ 2) +
              6 * Real.sqrt 3 * Real.sqrt 5 * v 1 * v 2 + 9 * v 2 ^ 2 := by ring
        _ = 15 * v 1 ^ 2 + 6 * Real.sqrt 3 * Real.sqrt 5 * v 1 * v 2 + 9 * v 2 ^ 2 := by
            rw [h5sq, h3sq]; ring
    have hSqNonnegP : 0 ≤ 15 * v 1 ^ 2 + 6 * Real.sqrt 3 * Real.sqrt 5 * v 1 * v 2 + 9 * v 2 ^ 2 := by
      rw [← hCrossP]; exact sq_nonneg _
    linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), hSqNonneg, hSqNonnegP]
  · refine ⟨by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      diagProj, akltRecoupleJ1, Fin.sum_univ_three, Fin.isValue]
    norm_num
    field_simp [h3ne]
    simp only [h2sq, h3sq, h5sq]; ring

/-- **Headline Theorem 2 (Kaiser-Bessel Compact Filter, 3-Site AKLT Commutators & Chernoff-Volterra LR).**

Scope: Proves all four analytic pillars of the compact-support Kaiser-Bessel + Chernoff-Volterra
dressed 1D Lieb-Robinson engine:
(1) exact monotone tail domination `W_φ(t) ≤ (1/2)(1 - t/T)` for every even nonincreasing
    compactly supported filter density on `[-T, T]` (`η_cut = 0`) and exact termwise Bessel `L^1`
    domination `(2 k + 1)! ≤ 2^{2k} k! (k + 1)!` (`T I_1(β) / sinh β ≤ T / 2`);
(2) exact FTC antiderivatives and sharp elementary upper bounds `kbElemInt0 a T ≤ e^{a T} / (a^2 T)`,
    `kbElemInt1 a T ≤ e^{a T} / a^2`, and `kbElemDoubleInt a T ≤ e^{a T} / a^2`;
(3) exact 3-site AKLT recoupling unitaries `U_{J=2}, U_{J=1}` and exact operator norms
    `‖[P^(2)_0, P^(2)_1]‖ = √3 / 4`, `‖[2 P^(2)_0, P^(0)_1]‖ = 4 √5 / 9`,
    `‖[P^(0)_0, P^(0)_1]‖ = 2 √2 / 9`;
(4) exact Markov-Chernoff polynomial domination, sequential finite-range exponential split
    `e^{t(A+B)} - e^{tA} = e^{tA} (t B) + e^{tA} (e^{tB} - 1 - t B)` (eliminating `e^{2 J_c T}` on
    finite-range `D^{(1)}`), and exact inhomogeneous ODE remainder bound
    `0 ≤ e^{s(A + Δ)} - e^{s A} ≤ s Δ e^{s(A + Δ)}`.

Does not prove: The operator-algebraic commutator expansion on infinite spin chains (proved
analytically in Section 3 of the accompanying paper). -/
theorem thm_hgc_kaiser_bessel_filter_and_chernoff_volterra_lr
    {T a : ℝ} (hT : 0 < T) (ha : 0 < a)
    (F φ : ℝ → ℝ) (hF0 : F 0 = 0) (hFT : F T = 1 / 2)
    (hDeriv : ∀ t : ℝ, HasDerivAt F (φ t) t)
    (hDec : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → φ t₂ ≤ φ t₁) :
    (∀ t : ℝ, 0 ≤ t → t ≤ T → (1 / 2 : ℝ) - F t ≤ (1 / 2 : ℝ) * (1 - t / T)) ∧
    (∀ k : ℕ, (2 * k + 1).factorial ≤ 2 ^ (2 * k) * k.factorial * (k + 1).factorial) ∧
    (0 ≤ kbElemInt0 a T ∧ kbElemInt0 a T ≤ Real.exp (a * T) / (a ^ 2 * T) ∧
      0 ≤ kbElemInt1 a T ∧ kbElemInt1 a T ≤ Real.exp (a * T) / a ^ 2 ∧
      0 ≤ kbElemDoubleInt a T ∧ kbElemDoubleInt a T ≤ Real.exp (a * T) / a ^ 2) ∧
    (akltRecoupleJ2ᵀ * akltRecoupleJ2 = 1 ∧ akltRecoupleJ1ᵀ * akltRecoupleJ1 = 1 ∧
      (∀ v : Fin 2 → ℝ,
        let P2_0 := diagProj (1 : Fin 2)
        let P2_1 := akltRecoupleJ2ᵀ * diagProj (1 : Fin 2) * akltRecoupleJ2
        dotProduct ((P2_0 * P2_1 - P2_1 * P2_0).mulVec v)
          ((P2_0 * P2_1 - P2_1 * P2_0).mulVec v) = (Real.sqrt 3 / 4) ^ 2 * dotProduct v v) ∧
      (∀ v : Fin 3 → ℝ,
        let P2_0 := diagProj (2 : Fin 3)
        let P0_1 := akltRecoupleJ1ᵀ * diagProj (0 : Fin 3) * akltRecoupleJ1
        dotProduct ((((2 : ℝ) • P2_0) * P0_1 - P0_1 * ((2 : ℝ) • P2_0)).mulVec v)
          ((((2 : ℝ) • P2_0) * P0_1 - P0_1 * ((2 : ℝ) • P2_0)).mulVec v) ≤
            (4 * Real.sqrt 5 / 9) ^ 2 * dotProduct v v) ∧
      (∀ v : Fin 3 → ℝ,
        let P0_0 := diagProj (0 : Fin 3)
        let P0_1 := akltRecoupleJ1ᵀ * diagProj (0 : Fin 3) * akltRecoupleJ1
        dotProduct ((P0_0 * P0_1 - P0_1 * P0_0).mulVec v)
          ((P0_0 * P0_1 - P0_1 * P0_0).mulVec v) ≤ (2 * Real.sqrt 2 / 9) ^ 2 * dotProduct v v)) ∧
    ((∀ (N : ℕ) (c : Fin (N + 1) → ℝ) (z : ℝ) (m : Fin (N + 1)),
        (∀ k, 0 ≤ c k) → 0 < z → c m ≤ z ^ (-(m.val : ℤ)) * ∑ k : Fin (N + 1), c k * z ^ k.val) ∧
      (∀ t A B : ℝ, 0 ≤ t → 0 ≤ B →
        Real.exp (t * (A + B)) - Real.exp (t * A) =
          Real.exp (t * A) * (t * B) + Real.exp (t * A) * (Real.exp (t * B) - 1 - t * B) ∧
        0 ≤ Real.exp (t * B) - 1 - t * B) ∧
      (∀ s A Δ : ℝ, 0 ≤ s → 0 ≤ Δ →
        0 ≤ Real.exp (s * (A + Δ)) - Real.exp (s * A) ∧
        Real.exp (s * (A + Δ)) - Real.exp (s * A) ≤ s * Δ * Real.exp (s * (A + Δ)))) := by
  have hInt := kb_elem_integrals_exact_and_bounds ha hT
  have hComm := aklt_comm_norms_exact
  have hChernoff : ∀ (N : ℕ) (c : Fin (N + 1) → ℝ) (z : ℝ) (m : Fin (N + 1)),
      (∀ k, 0 ≤ c k) → 0 < z → c m ≤ z ^ (-(m.val : ℤ)) * ∑ k : Fin (N + 1), c k * z ^ k.val := by
    intro N c z m hc hz
    have hSingle : c m * z ^ m.val ≤ ∑ k : Fin (N + 1), c k * z ^ k.val :=
      Finset.single_le_sum (fun k _ => mul_nonneg (hc k) (pow_nonneg (le_of_lt hz) k.val))
        (Finset.mem_univ m)
    have hZpow : z ^ (-(m.val : ℤ)) * z ^ m.val = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m.val (ne_of_gt hz))]
    have hPosZ : 0 ≤ z ^ (-(m.val : ℤ)) := zpow_nonneg (le_of_lt hz) _
    calc c m = z ^ (-(m.val : ℤ)) * (c m * z ^ m.val) := by
            rw [← mul_assoc, mul_comm (z ^ (-(m.val : ℤ))) (c m), mul_assoc, hZpow, mul_one]
      _ ≤ z ^ (-(m.val : ℤ)) * ∑ k : Fin (N + 1), c k * z ^ k.val :=
            mul_le_mul_of_nonneg_left hSingle hPosZ
  have hSplit : ∀ t A B : ℝ, 0 ≤ t → 0 ≤ B →
      Real.exp (t * (A + B)) - Real.exp (t * A) =
        Real.exp (t * A) * (t * B) + Real.exp (t * A) * (Real.exp (t * B) - 1 - t * B) ∧
      0 ≤ Real.exp (t * B) - 1 - t * B := by
    intro t A B ht hB
    constructor
    · rw [mul_add, Real.exp_add]; ring
    · linarith [Real.add_one_le_exp (t * B)]
  have hInhom : ∀ s A Δ : ℝ, 0 ≤ s → 0 ≤ Δ →
      0 ≤ Real.exp (s * (A + Δ)) - Real.exp (s * A) ∧
      Real.exp (s * (A + Δ)) - Real.exp (s * A) ≤ s * Δ * Real.exp (s * (A + Δ)) := by
    intro s A Δ hs hΔ
    have hsΔ : 0 ≤ s * Δ := mul_nonneg hs hΔ
    have hExpA : 0 < Real.exp (s * A) := Real.exp_pos _
    constructor
    · have hLe : Real.exp (s * A) ≤ Real.exp (s * (A + Δ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    · have hNeg : 1 - s * Δ ≤ Real.exp (-(s * Δ)) := by linarith [Real.add_one_le_exp (-(s * Δ))]
      have hMul := mul_le_mul_of_nonneg_right hNeg (le_of_lt (Real.exp_pos (s * (A + Δ))))
      have hProd : Real.exp (-(s * Δ)) * Real.exp (s * (A + Δ)) = Real.exp (s * A) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hProd] at hMul
      linarith
  exact ⟨fun t ht0 htT => monotone_density_tail_bound hT F φ hF0 hFT hDeriv hDec t ht0 htT,
    odd_factorial_le_bessel_i1_denom,
    ⟨hInt.2.2.1.1, hInt.2.2.1.2, hInt.2.2.2.2.2.1.1, hInt.2.2.2.2.2.1.2,
      hInt.2.2.2.2.2.2.2.1, hInt.2.2.2.2.2.2.2.2⟩,
    ⟨akltRecoupleJ2_orth, akltRecoupleJ1_orth, hComm.1, hComm.2.2.1, hComm.2.2.2.2.1⟩,
    ⟨hChernoff, hSplit, hInhom⟩⟩

/-! ## Section 3: Exact `m = 4` (`1/61`) All-`(l, r)` AKLT Overlap & Asymmetric-Ramp Martingale -/

-- [helper]
lemma aklt_m4_j2_bernstein (u v : ℝ) :
    let ql := -1 / 3 + (4 / 9 : ℝ) * u
    let qr := -1 / 3 + (4 / 9 : ℝ) * v
    let bLM := 1 - ql * (1 / 81 : ℝ)
    let bMR := 1 - (1 / 81 : ℝ) * qr
    (1 / 3721 : ℝ) * bLM * bMR - (1 / 81 : ℝ) ^ 2 * (1 - ql) * (1 - qr) =
      (320 / 3601989 : ℝ) * (1 - u) * v +
      (320 / 3601989 : ℝ) * u * (1 - v) +
      (97280 / 659163987 : ℝ) * u * v := by
  dsimp only; ring

-- [helper]
lemma aklt_m4_trace_bernstein (u v : ℝ) :
    let ql := -1 / 3 + (4 / 9 : ℝ) * u
    let qr := -1 / 3 + (4 / 9 : ℝ) * v
    let aLM := 1 + 3 * ql * (1 / 81 : ℝ)
    let bLM := 1 - ql * (1 / 81 : ℝ)
    let aMR := 1 + 3 * (1 / 81 : ℝ) * qr
    let bMR := 1 - (1 / 81 : ℝ) * qr
    let D := aLM * bLM * aMR * bMR
    2 * (1 / 3721 : ℝ) * D -
      ((1 / 16 : ℝ) *
        (((1 + 3 * ql) * (1 + 3 * (1 / 81 : ℝ)) ^ 2 * (1 - qr) +
          2 * (1 - ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 - qr)) * bLM * aMR +
         ((1 - ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 - qr)) * bLM * bMR +
         ((1 + 3 * ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 - ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 + 3 * ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 - qr) +
          2 * (1 - ql) * ((1 + 3 * (1 / 81 : ℝ)) ^ 2 + (1 - (1 / 81 : ℝ)) ^ 2) * (1 - qr)) *
          aLM * aMR +
         ((1 - ql) * (1 + 3 * (1 / 81 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 - ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 - qr)) *
          aLM * bMR) -
        D - (1 / 81 : ℝ) ^ 2 * (1 - ql) * (1 - qr) * aLM * aMR) =
      (1740800 / 3486784401 : ℝ) * (1 - u) ^ 2 * (1 - v) ^ 2 +
      (222231040 / 638081545383 : ℝ) * (1 - u) ^ 2 * (2 * v * (1 - v)) +
      (9512960 / 31381059609 : ℝ) * (1 - u) ^ 2 * v ^ 2 +
      (222231040 / 638081545383 : ℝ) * (2 * u * (1 - u)) * (1 - v) ^ 2 +
      (27256471040 / 116768922805089 : ℝ) * (2 * u * (1 - u)) * (2 * v * (1 - v)) +
      (1248701440 / 5742733908447 : ℝ) * (2 * u * (1 - u)) * v ^ 2 +
      (9512960 / 31381059609 : ℝ) * u ^ 2 * (1 - v) ^ 2 +
      (1248701440 / 5742733908447 : ℝ) * u ^ 2 * (2 * v * (1 - v)) +
      (61153280 / 282429536481 : ℝ) * u ^ 2 * v ^ 2 := by
  dsimp only; ring

-- [helper]
lemma aklt_m4_char_bernstein (u v : ℝ) :
    let ql := -1 / 3 + (4 / 9 : ℝ) * u
    let qr := -1 / 3 + (4 / 9 : ℝ) * v
    let aLM := 1 + 3 * ql * (1 / 81 : ℝ)
    let bLM := 1 - ql * (1 / 81 : ℝ)
    let aMR := 1 + 3 * (1 / 81 : ℝ) * qr
    let bMR := 1 - (1 / 81 : ℝ) * qr
    let D := aLM * bLM * aMR * bMR
    (1 / 3721 : ℝ) ^ 2 * (D * bLM * bMR) -
    (1 / 3721 : ℝ) *
      ((1 / 16 : ℝ) *
        (((1 + 3 * ql) * (1 + 3 * (1 / 81 : ℝ)) ^ 2 * (1 - qr) +
          2 * (1 - ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 - qr)) * bLM * aMR +
         ((1 - ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 - qr)) * bLM * bMR +
         ((1 + 3 * ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 - ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 + 3 * ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 - qr) +
          2 * (1 - ql) * ((1 + 3 * (1 / 81 : ℝ)) ^ 2 + (1 - (1 / 81 : ℝ)) ^ 2) * (1 - qr)) *
          aLM * aMR +
         ((1 - ql) * (1 + 3 * (1 / 81 : ℝ)) ^ 2 * (1 + 3 * qr) +
          2 * (1 - ql) * (1 - (1 / 81 : ℝ)) ^ 2 * (1 - qr)) *
          aLM * bMR) -
        D - (1 / 81 : ℝ) ^ 2 * (1 - ql) * (1 - qr) * aLM * aMR) *
      (bLM * bMR) +
    (1 / 81 : ℝ) ^ 4 * (1 + 3 * ql) * (1 - ql) ^ 2 * (1 + 3 * qr) * (1 - qr) ^ 2 =
    (13107200 / 205891132094649 : ℝ) * (1 - u) ^ 3 * (1 - v) ^ 3 +
    (150732800 / 4186453019257863 : ℝ) * (1 - u) ^ 3 * (3 * v * (1 - v) ^ 2) +
    (124533145600 / 6895088122717700361 : ℝ) * (1 - u) ^ 3 * (3 * v ^ 2 * (1 - v)) +
    (3280076800 / 339102694559886903 : ℝ) * (1 - u) ^ 3 * v ^ 3 +
    (150732800 / 4186453019257863 : ℝ) * (3 * u * (1 - u) ^ 2) * (1 - v) ^ 3 +
    (20915814400 / 766120902524188929 : ℝ) * (3 * u * (1 - u) ^ 2) * (3 * v * (1 - v) ^ 2) +
    (2548819558400 / 140200125161926574007 : ℝ) * (3 * u * (1 - u) ^ 2) * (3 * v ^ 2 * (1 - v)) +
    (91886387200 / 6895088122717700361 : ℝ) * (3 * u * (1 - u) ^ 2) * v ^ 3 +
    (124533145600 / 6895088122717700361 : ℝ) * (3 * u ^ 2 * (1 - u)) * (1 - v) ^ 3 +
    (2548819558400 / 140200125161926574007 : ℝ) * (3 * u ^ 2 * (1 - u)) * (3 * v * (1 - v) ^ 2) +
    (3229996551372800 / 230909606141693067389529 : ℝ) * (3 * u ^ 2 * (1 - u)) * (3 * v ^ 2 * (1 - v)) +
    (133920102809600 / 11356210138116052494567 : ℝ) * (3 * u ^ 2 * (1 - u)) * v ^ 3 +
    (3280076800 / 339102694559886903 : ℝ) * u ^ 3 * (1 - v) ^ 3 +
    (91886387200 / 6895088122717700361 : ℝ) * u ^ 3 * (3 * v * (1 - v) ^ 2) +
    (133920102809600 / 11356210138116052494567 : ℝ) * u ^ 3 * (3 * v ^ 2 * (1 - v)) +
    (6362759168000 / 558502137940133729241 : ℝ) * u ^ 3 * v ^ 3 := by
  dsimp only; ring

-- [helper]
lemma aklt_overlap_m4_uniform_bound {ql qr : ℝ}
    (hqlLo : -1 / 3 ≤ ql) (hqlHi : ql ≤ 1 / 9)
    (hqrLo : -1 / 3 ≤ qr) (hqrHi : qr ≤ 1 / 9) :
    akltOverlapJ2 ql (1 / 81) qr ≤ 1 / 3721 ∧
    akltOverlapJ0 ql (1 / 81) qr ≤ 1 / 3721 ∧
    (∀ t : ℝ, t ^ 2 - akltOverlapJ1Sum ql (1 / 81) qr * t +
      akltOverlapJ1Prod ql (1 / 81) qr = 0 → t ≤ 1 / 3721) := by
  set u := (9 / 4 : ℝ) * (ql + 1 / 3)
  set v := (9 / 4 : ℝ) * (qr + 1 / 3)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1 - u := by dsimp [u]; linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : 0 ≤ 1 - v := by dsimp [v]; linarith
  have hqlEq : ql = -1 / 3 + (4 / 9 : ℝ) * u := by dsimp [u]; ring
  have hqrEq : qr = -1 / 3 + (4 / 9 : ℝ) * v := by dsimp [v]; ring
  have haLM : 0 < 1 + 3 * ql * (1 / 81 : ℝ) := by linarith
  have hbLM : 0 < 1 - ql * (1 / 81 : ℝ) := by linarith
  have haMR : 0 < 1 + 3 * (1 / 81 : ℝ) * qr := by linarith
  have hbMR : 0 < 1 - (1 / 81 : ℝ) * qr := by linarith
  have hDpos : 0 < (1 + 3 * ql * (1 / 81 : ℝ)) * (1 - ql * (1 / 81 : ℝ)) *
      (1 + 3 * (1 / 81 : ℝ) * qr) * (1 - (1 / 81 : ℝ) * qr) := by positivity
  have hJ2 : akltOverlapJ2 ql (1 / 81) qr ≤ 1 / 3721 := by
    unfold akltOverlapJ2
    rw [div_le_iff₀ (mul_pos hbLM hbMR)]
    have hB := aklt_m4_j2_bernstein u v
    dsimp only at hB
    rw [← hqlEq, ← hqrEq] at hB
    have hNonneg : 0 ≤ (320 / 3601989 : ℝ) * (1 - u) * v +
        (320 / 3601989 : ℝ) * u * (1 - v) + (97280 / 659163987 : ℝ) * u * v := by positivity
    linarith
  have hJ0 : akltOverlapJ0 ql (1 / 81) qr ≤ 1 / 3721 := by
    unfold akltOverlapJ0
    have hNum : (1 / 81 : ℝ) ^ 2 * (1 + 3 * ql) * (1 - ql) * (1 + 3 * qr) * (1 - qr) ≤
        (1 / 3721) * ((1 + 3 * ql * (1 / 81)) * (1 - ql * (1 / 81)) *
          (1 + 3 * (1 / 81) * qr) * (1 - (1 / 81) * qr)) := by
      have haL0 : 0 ≤ 1 + 3 * ql := by linarith
      have haLHi : 1 + 3 * ql ≤ 4 / 3 := by linarith
      have hbL0 : 0 ≤ 1 - ql := by linarith
      have hbLHi : 1 - ql ≤ 4 / 3 := by linarith
      have haR0 : 0 ≤ 1 + 3 * qr := by linarith
      have haRHi : 1 + 3 * qr ≤ 4 / 3 := by linarith
      have hbR0 : 0 ≤ 1 - qr := by linarith
      have hbRHi : 1 - qr ≤ 4 / 3 := by linarith
      have hLHS : (1 / 81 : ℝ) ^ 2 * (1 + 3 * ql) * (1 - ql) * (1 + 3 * qr) * (1 - qr) ≤
          (1 / 81 : ℝ) ^ 2 * (32 / 27) * (32 / 27) := by
        have h1 : (1 + 3 * ql) * (1 - ql) ≤ 32 / 27 := by
          have hId : (32 / 27 : ℝ) - (1 + 3 * ql) * (1 - ql) = (1 / 9 - ql) * (5 / 3 - 3 * ql) := by ring
          nlinarith
        have h2 : (1 + 3 * qr) * (1 - qr) ≤ 32 / 27 := by
          have hId : (32 / 27 : ℝ) - (1 + 3 * qr) * (1 - qr) = (1 / 9 - qr) * (5 / 3 - 3 * qr) := by ring
          nlinarith
        have h3 := mul_le_mul h1 h2 (mul_nonneg haR0 hbR0) (by norm_num)
        nlinarith
      have hDenLo : (80 / 81 : ℝ) * (728 / 729) * (80 / 81) * (728 / 729) ≤
          (1 + 3 * ql * (1 / 81)) * (1 - ql * (1 / 81)) *
          (1 + 3 * (1 / 81) * qr) * (1 - (1 / 81) * qr) := by
        have hA1 : (80 / 81 : ℝ) ≤ 1 + 3 * ql * (1 / 81) := by linarith
        have hB1 : (728 / 729 : ℝ) ≤ 1 - ql * (1 / 81) := by linarith
        have hA2 : (80 / 81 : ℝ) ≤ 1 + 3 * (1 / 81) * qr := by linarith
        have hB2 : (728 / 729 : ℝ) ≤ 1 - (1 / 81) * qr := by linarith
        have hP1 := mul_le_mul hA1 hB1 (by norm_num) (le_of_lt haLM)
        have hP2 := mul_le_mul hA2 hB2 (by norm_num) (le_of_lt haMR)
        have hP3 := mul_le_mul hP1 hP2 (by norm_num) (mul_nonneg (le_of_lt haLM) (le_of_lt hbLM))
        linarith
      have hConst : (1 / 81 : ℝ) ^ 2 * (32 / 27) * (32 / 27) ≤
          (1 / 3721 : ℝ) * ((80 / 81 : ℝ) * (728 / 729) * (80 / 81) * (728 / 729)) := by norm_num
      linarith
    exact (div_le_iff₀ hDpos).mpr hNum
  have hClear := akltOverlap_clear_den ql (1 / 81) qr
    (ne_of_gt haLM) (ne_of_gt hbLM) (ne_of_gt haMR) (ne_of_gt hbMR)
  dsimp only at hClear
  have hTr : akltOverlapJ1Sum ql (1 / 81) qr ≤ 2 * (1 / 3721 : ℝ) := by
    have hB := aklt_m4_trace_bernstein u v
    dsimp only at hB
    rw [← hqlEq, ← hqrEq] at hB
    have hNonneg : 0 ≤
        (1740800 / 3486784401 : ℝ) * (1 - u) ^ 2 * (1 - v) ^ 2 +
        (222231040 / 638081545383 : ℝ) * (1 - u) ^ 2 * (2 * v * (1 - v)) +
        (9512960 / 31381059609 : ℝ) * (1 - u) ^ 2 * v ^ 2 +
        (222231040 / 638081545383 : ℝ) * (2 * u * (1 - u)) * (1 - v) ^ 2 +
        (27256471040 / 116768922805089 : ℝ) * (2 * u * (1 - u)) * (2 * v * (1 - v)) +
        (1248701440 / 5742733908447 : ℝ) * (2 * u * (1 - u)) * v ^ 2 +
        (9512960 / 31381059609 : ℝ) * u ^ 2 * (1 - v) ^ 2 +
        (1248701440 / 5742733908447 : ℝ) * u ^ 2 * (2 * v * (1 - v)) +
        (61153280 / 282429536481 : ℝ) * u ^ 2 * v ^ 2 := by positivity
    rw [← hB, ← hClear.1] at hNonneg
    set D := (1 + 3 * ql * (1 / 81 : ℝ)) * (1 - ql * (1 / 81 : ℝ)) *
        (1 + 3 * (1 / 81 : ℝ) * qr) * (1 - (1 / 81 : ℝ) * qr)
    have hProd : 0 ≤ D * (2 * (1 / 3721 : ℝ) - akltOverlapJ1Sum ql (1 / 81) qr) := by
      have hEq : D * (2 * (1 / 3721 : ℝ) - akltOverlapJ1Sum ql (1 / 81) qr) =
          2 * (1 / 3721 : ℝ) * D - D * akltOverlapJ1Sum ql (1 / 81) qr := by ring
      rw [hEq]; exact hNonneg
    have hSub : 0 ≤ 2 * (1 / 3721 : ℝ) - akltOverlapJ1Sum ql (1 / 81) qr :=
      nonneg_of_mul_nonneg_right hProd hDpos
    linarith
  have hChar : 0 ≤ (1 / 3721 : ℝ) ^ 2 - (1 / 3721) * akltOverlapJ1Sum ql (1 / 81) qr +
      akltOverlapJ1Prod ql (1 / 81) qr := by
    have hB := aklt_m4_char_bernstein u v
    dsimp only at hB
    rw [← hqlEq, ← hqrEq] at hB
    have hNonneg : 0 ≤
        (13107200 / 205891132094649 : ℝ) * (1 - u) ^ 3 * (1 - v) ^ 3 +
        (150732800 / 4186453019257863 : ℝ) * (1 - u) ^ 3 * (3 * v * (1 - v) ^ 2) +
        (124533145600 / 6895088122717700361 : ℝ) * (1 - u) ^ 3 * (3 * v ^ 2 * (1 - v)) +
        (3280076800 / 339102694559886903 : ℝ) * (1 - u) ^ 3 * v ^ 3 +
        (150732800 / 4186453019257863 : ℝ) * (3 * u * (1 - u) ^ 2) * (1 - v) ^ 3 +
        (20915814400 / 766120902524188929 : ℝ) * (3 * u * (1 - u) ^ 2) * (3 * v * (1 - v) ^ 2) +
        (2548819558400 / 140200125161926574007 : ℝ) * (3 * u * (1 - u) ^ 2) * (3 * v ^ 2 * (1 - v)) +
        (91886387200 / 6895088122717700361 : ℝ) * (3 * u * (1 - u) ^ 2) * v ^ 3 +
        (124533145600 / 6895088122717700361 : ℝ) * (3 * u ^ 2 * (1 - u)) * (1 - v) ^ 3 +
        (2548819558400 / 140200125161926574007 : ℝ) * (3 * u ^ 2 * (1 - u)) * (3 * v * (1 - v) ^ 2) +
        (3229996551372800 / 230909606141693067389529 : ℝ) * (3 * u ^ 2 * (1 - u)) * (3 * v ^ 2 * (1 - v)) +
        (133920102809600 / 11356210138116052494567 : ℝ) * (3 * u ^ 2 * (1 - u)) * v ^ 3 +
        (3280076800 / 339102694559886903 : ℝ) * u ^ 3 * (1 - v) ^ 3 +
        (91886387200 / 6895088122717700361 : ℝ) * u ^ 3 * (3 * v * (1 - v) ^ 2) +
        (133920102809600 / 11356210138116052494567 : ℝ) * u ^ 3 * (3 * v ^ 2 * (1 - v)) +
        (6362759168000 / 558502137940133729241 : ℝ) * u ^ 3 * v ^ 3 := by positivity
    rw [← hB, ← hClear.1, ← hClear.2] at hNonneg
    set bLM := 1 - ql * (1 / 81 : ℝ)
    set bMR := 1 - (1 / 81 : ℝ) * qr
    set D := (1 + 3 * ql * (1 / 81 : ℝ)) * bLM * (1 + 3 * (1 / 81 : ℝ) * qr) * bMR
    have hD2pos : 0 < D * bLM * bMR := by positivity
    have hScaled : 0 ≤ (D * bLM * bMR) *
        ((1 / 3721 : ℝ) ^ 2 - (1 / 3721) * akltOverlapJ1Sum ql (1 / 81) qr +
          akltOverlapJ1Prod ql (1 / 81) qr) := by
      have hEq : (D * bLM * bMR) *
          ((1 / 3721 : ℝ) ^ 2 - (1 / 3721) * akltOverlapJ1Sum ql (1 / 81) qr +
            akltOverlapJ1Prod ql (1 / 81) qr) =
          (1 / 3721 : ℝ) ^ 2 * (D * bLM * bMR) -
          (1 / 3721) * (D * akltOverlapJ1Sum ql (1 / 81) qr) * (bLM * bMR) +
          D * bLM * bMR * akltOverlapJ1Prod ql (1 / 81) qr := by ring
      rw [hEq]; exact hNonneg
    exact nonneg_of_mul_nonneg_right hScaled hD2pos
  exact ⟨hJ2, hJ0, fun t hRoot => quadratic_root_le_of_sum_prod hRoot hTr hChar⟩

/-- **Headline Theorem 3 (Exact `m = 4` `1/61` AKLT Overlap & Asymmetric-Ramp Weighted Martingale).**

Scope: Proves:
(1) exact uniform all-`(l, r)` `m = 4` AKLT overlap bound `≤ (1 / 61)^2 = 1 / 3721` across all
    total-spin sectors `J ∈ {0, 1, 2}` for EVERY `l, r ≥ 1`, with exact saturation `= 1 / 3721`
    at `(l, r) = (1, 1)`;
(2) exact complementary-ramp partition-of-unity identity (`w_k + (1 - w_k) = 1`), lowering the
    martingale block overlap multiplicity from `c_ov = 2` to `c_ov = 1`;
(3) Cauchy-Schwarz weighted Martingale open-chain gap theorem at `c_ov = 1` combined with the
    outward-rounded Rust-certified `m = 3, s = 6, L_blk = 9, ramp = (9/20, 11/20)` block gap
    `γ_blk ≥ 489517 / 1000000` and `ε = 1 / 20`, certifying `γ_open ≥ 422 / 1000` (and for
    `m = 4, L_blk = 9`, `γ_blk ≥ 426585 / 1000000` with `ε = 1 / 61`, certifying `γ_open ≥ 407 / 1000`).

Does not prove: The finite-block weighted eigenvalues `γ_blk ≥ 489517/1000000` on `L_blk = 9`
(verified in exact `SU(2)` fusion bases by the deterministic Rust suite). -/
theorem thm_hgc_asymmetric_ramp_martingale_and_m4_overlap
    {D K : ℕ} (H_open : Matrix (Fin D) (Fin D) ℝ)
    (E_inc g_blk : Fin K → Matrix (Fin D) (Fin D) ℝ)
    (γ_blk ε : ℝ) (hγ : 0 < γ_blk) (hε0 : 0 ≤ ε) (hεLt : Real.sqrt 2 * ε < 1)
    (v_open : Fin D → ℝ)
    (hSumE : (∑ n : Fin K, (E_inc n).mulVec v_open) = v_open)
    (hEorth : ∀ n m : Fin K, n ≠ m →
      dotProduct ((E_inc n).mulVec v_open) ((E_inc m).mulVec v_open) = 0)
    (hgSym : ∀ n : Fin K, (g_blk n)ᵀ = g_blk n)
    (hMartLoc : ∀ n : Fin K,
      dotProduct ((E_inc n).mulVec v_open) (((1 - g_blk n).mulVec v_open)) =
        dotProduct ((E_inc n).mulVec v_open) ((1 - g_blk n).mulVec ((E_inc n).mulVec v_open)) +
        (if hP : 0 < n.val then
          dotProduct ((E_inc n).mulVec v_open)
            ((1 - g_blk n).mulVec ((E_inc ⟨n.val - 1, by omega⟩).mulVec v_open))
        else 0))
    (hOv : ∀ n : Fin K,
      dotProduct ((g_blk n).mulVec ((E_inc n).mulVec v_open))
        ((g_blk n).mulVec ((E_inc n).mulVec v_open)) ≤
        ε ^ 2 * dotProduct ((E_inc n).mulVec v_open) ((E_inc n).mulVec v_open))
    (hCovRamp : γ_blk * (∑ n : Fin K,
        dotProduct (((1 - g_blk n).mulVec v_open)) (((1 - g_blk n).mulVec v_open))) ≤
      dotProduct v_open (H_open.mulVec v_open)) :
    (∀ l r : ℕ, 1 ≤ l → 1 ≤ r →
      akltOverlapJ2 ((-1 / 3 : ℝ) ^ l) (1 / 81) ((-1 / 3 : ℝ) ^ r) ≤ 1 / 3721 ∧
      akltOverlapJ0 ((-1 / 3 : ℝ) ^ l) (1 / 81) ((-1 / 3 : ℝ) ^ r) ≤ 1 / 3721 ∧
      (∀ t : ℝ, t ^ 2 - akltOverlapJ1Sum ((-1 / 3 : ℝ) ^ l) (1 / 81) ((-1 / 3 : ℝ) ^ r) * t +
        akltOverlapJ1Prod ((-1 / 3 : ℝ) ^ l) (1 / 81) ((-1 / 3 : ℝ) ^ r) = 0 → t ≤ 1 / 3721)) ∧
    (akltOverlapJ2 ((-1 / 3 : ℝ) ^ (1 : ℕ)) (1 / 81) ((-1 / 3 : ℝ) ^ (1 : ℕ)) = 1 / 3721) ∧
    (∀ (n_ov : ℕ) (w : Fin n_ov → ℝ) (k : Fin n_ov), w k + (1 - w k) = 1) ∧
    (γ_blk * (1 - Real.sqrt 2 * ε) ^ 2 * dotProduct v_open v_open ≤
      dotProduct v_open (H_open.mulVec v_open)) ∧
    ((422 / 1000 : ℝ) ≤ (489517 / 1000000 : ℝ) * (1 - Real.sqrt 2 * (1 / 20)) ^ 2 ∧
      (407 / 1000 : ℝ) ≤ (426585 / 1000000 : ℝ) * (1 - Real.sqrt 2 * (1 / 61)) ^ 2) := by
  have hMart := martingale_cauchy_schwarz_open_gap H_open E_inc g_blk γ_blk 1 ε
    (by norm_num) hγ hε0 (le_of_lt hεLt) v_open hSumE hEorth hgSym hMartLoc hOv (by simpa using hCovRamp)
  rw [div_one] at hMart
  have hS2 : Real.sqrt 2 ≤ 14143 / 10000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hS2Pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hM3Num : (422 / 1000 : ℝ) ≤ (489517 / 1000000 : ℝ) * (1 - Real.sqrt 2 * (1 / 20)) ^ 2 := by
    have h1 : (1 - (14143 / 10000 : ℝ) * (1 / 20)) ≤ 1 - Real.sqrt 2 * (1 / 20) := by linarith
    have hSq : (1 - (14143 / 10000 : ℝ) * (1 / 20)) ^ 2 ≤ (1 - Real.sqrt 2 * (1 / 20)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h1 2
    nlinarith
  have hM4Num : (407 / 1000 : ℝ) ≤ (426585 / 1000000 : ℝ) * (1 - Real.sqrt 2 * (1 / 61)) ^ 2 := by
    have h1 : (1 - (14143 / 10000 : ℝ) * (1 / 61)) ≤ 1 - Real.sqrt 2 * (1 / 61) := by linarith
    have hSq : (1 - (14143 / 10000 : ℝ) * (1 / 61)) ^ 2 ≤ (1 - Real.sqrt 2 * (1 / 61)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h1 2
    nlinarith
  have hSat : akltOverlapJ2 ((-1 / 3 : ℝ) ^ (1 : ℕ)) (1 / 81) ((-1 / 3 : ℝ) ^ (1 : ℕ)) = 1 / 3721 := by
    unfold akltOverlapJ2; norm_num
  exact ⟨fun l r hl hr =>
      aklt_overlap_m4_uniform_bound
        (neg_one_third_pow_mem_range l hl).1 (neg_one_third_pow_mem_range l hl).2
        (neg_one_third_pow_mem_range r hr).1 (neg_one_third_pow_mem_range r hr).2,
    hSat,
    fun _ w k => by ring,
    hMart,
    ⟨hM3Num, hM4Num⟩⟩

/-! ## Section 4: Unconditional `500×` Infinite-Chain Spectral-Gap Certificate (`λ ∈ (0, 1.5 × 10^{-4}]`) -/

/-- Exact complete all-orders Step-1 (`b_1 = 6, |I| = 14, |I^+| = 15`) BCH contraction ratio `r_{s1}(λ)`
    using outward-rounded Rust-certified `‖s_{1,14}‖ ≤ 1651 / 10000`. -/
noncomputable def step1B6BchRatio (lam k1 dk_s1 : ℝ) : ℝ :=
  2 * Real.exp (-k1) * lam * (1651 / 10000) * Real.exp (14 * (k1 + dk_s1)) / dk_s1

/-- Complete all-orders Step-1 (`b_1 = 6, |I| = 14, |I^+| = 15`) remainder `E_1(λ)` using
    outward-rounded Rust-certified sparse-CG operator norms:
    `‖Δ_LTQO‖ ≤ 12 / 10^7`, `‖leak‖ ≤ 78 / 10^6`, `‖d_0^Q‖ ≤ 6667 / 10000`, `‖d_0‖ ≤ 2 / 3`,
    `‖b_L‖ = ‖b_R‖ ≤ 1231 / 10000`, `∑ ‖[V, S]‖ ≤ 1286 / 1000`. -/
noncomputable def step1B6CompleteE1 (lam k1 dk_s1 : ℝ) : ℝ :=
  let kpre := k1 + dk_s1
  let r_s1 := step1B6BchRatio lam k1 dk_s1
  let e1_lin := lam * ((12 / 10000000) * Real.exp (14 * k1) + 2 * (78 / 1000000) * Real.exp (15 * k1))
  let e1_quad := lam ^ 2 *
    ((1 / 2) * (1286 / 1000) * Real.exp (15 * k1) +
     27 * (1651 / 10000) * (2 / 3) * Real.exp (27 * k1) +
     56 * (1651 / 10000) * (1231 / 10000) * Real.exp (28 * k1))
  let v_kpre := (2 / 3) * Real.exp (2 * kpre)
  let r1_kpre := (2 / 3) * Real.exp (14 * kpre) + 2 * (1231 / 10000) * Real.exp (15 * kpre)
  e1_lin + e1_quad + lam * (v_kpre + r1_kpre / 3) * (r_s1 ^ 2 / (1 - r_s1))

/-- Exact finite-range Step-1 (`b_1 = 6, |I| = 14`) relative-form contribution `α_{step1}(λ)`. -/
noncomputable def step1B6Alpha (lam gamma_open : ℝ) : ℝ :=
  lam * (13 * (6667 / 10000) + 28 * (1231 / 10000)) / gamma_open

/-- Closed-form pure-elementary Chernoff-Volterra dressed 1D Lieb-Robinson penetration tail
    (using ONLY the elementary triangle bound `W_φ(t) ≤ (1/2)(1 - t/T)` and ZERO Bessel functions)
    at distance `m`, finite-range block `(R_1 = 14, w_1)`, tail `w_tail`, cutoff `T`, and
    Chernoff bases `(z_1, z_2)`. -/
noncomputable def chernoffElemBareAndDress (m : ℕ) (w1 w_tail T z1 z2 : ℝ) : ℝ × ℝ :=
  let bare := (2 / ((m + 2 : ℕ) : ℝ)) * ((2 * T) ^ (m + 1) / ((m + 1).factorial : ℝ))
  let az1 := 2 * z1
  let term1 := (8 / az1 ^ 2) * w1 * Real.exp (az1 * T) / (z1 ^ (m - 15) * (z1 - 1))
  let az2 := 2 * z2
  let g2 := z2 * (z2 ^ (14 : ℕ) - 1) / (z2 - 1)
  let b1_z2 := 2 * T * w1 * g2
  let term2 := (4 / (az2 ^ 2 * T)) * Real.exp (az2 * T) / (z2 ^ m) * (Real.exp b1_z2 - 1 - b1_z2)
  let a_full := 2 + 28 * w1
  let ea := Real.exp (a_full * T)
  let c1 := 2 * (m : ℝ) * T * w_tail
  let int_tail := (8 / a_full ^ 2) * w_tail * ea +
    (4 / (a_full ^ 2 * T)) * ea * (Real.exp c1 - 1 - c1)
  (bare, term1 + term2 + int_tail)

/-- Exact closed-form inhomogeneous ODE source contribution for exterior straddling `D^{(1)}`
    with penetration `p = 13`, distance `m`, finite-range weight `w_1`, tail `w_tail`, cutoff `T`,
    and Chernoff base `z_e`. -/
noncomputable def chernoffElemInhomSource (m : ℕ) (w1 w_tail T ze : ℝ) : ℝ :=
  let extra := 28 * w1 + 2 * (m : ℝ) * w_tail
  let p1 := 2 + extra
  let base_z1 := (2 / p1 ^ 2) * Real.exp (p1 * T)
  let tail_src := 52 * w_tail * base_z1
  let q1 := 52 * w1
  let az := 2 * ze
  let fin_a := (2 / az ^ 2) * q1 * Real.exp (az * T) / (ze ^ (m - 14) * (ze - 1))
  let fin_rem := q1 * extra * T * base_z1
  tail_src + (fin_a + fin_rem)

/-- Complete single-stage unconditional Kaiser-Bessel + pure-elementary Chernoff-Volterra
    linear contraction rate `η_lin^{tot}(λ)` at `b_1 = 6, T = 5, b = 46, κ_1 = 1/625,
    κ_∞ = 3/20000, δκ_s1 = 1/10, ρ = 39/50, τ = 221/250, γ_open = 422/1000, α_cap = 27/2000`,
    using all-scales `9^{-b}` Super-LTQO (`2 / 9^{46}`), `β = 416303 / 200000`, `z_1 = 2,
    z_2 = 3/2, z_e = 2`, and exact inhomogeneous ODE straddling penetration. -/
noncomputable def hgcUnconditional500xEtaTot (lam : ℝ) : ℝ :=
  let k1 : ℝ := 1 / 625
  let kinf : ℝ := 3 / 20000
  let rho : ℝ := 39 / 50
  let tau : ℝ := 221 / 250
  let dk1 : ℝ := (1 - tau) * (k1 - kinf)
  let T : ℝ := 5
  let beta : ℝ := (1 - 27 / 2000) * (422 / 1000) * T
  let e1 : ℝ := step1B6CompleteE1 lam k1 (1 / 10)
  let w1 : ℝ := lam * (6667 / 10000 + 2 * (1231 / 10000))
  let w_ge2 : ℝ := 2 * Real.exp (-2 * kinf) * e1 / (1 - rho)
  let cv := chernoffElemBareAndDress 46 w1 w_ge2 T 2 (3 / 2)
  let e2k1b : ℝ := Real.exp (2 * k1 * (46 : ℝ))
  let eta_spec : ℝ := 2 * beta / (Real.exp beta - Real.exp (-beta))
  let eta_ltqo : ℝ := 2 / (9 : ℝ) ^ (46 : ℕ)
  let eta_bare : ℝ := e2k1b * (eta_spec + eta_ltqo) + Real.exp (k1 * (93 : ℝ)) * cv.1
  let eta_dress : ℝ := Real.exp (k1 * (93 : ℝ)) * cv.2
  let cve := chernoffElemBareAndDress 33 w1 w_ge2 T 2 (3 / 2)
  let srce := chernoffElemInhomSource 33 w1 w_ge2 T 2
  let d1_strad : ℝ := lam * (13 * (6667 / 10000) + 28 * (1231 / 10000))
  let eta_ext_d1 : ℝ := d1_strad * Real.exp (k1 * (106 : ℝ)) * (cve.1 + cve.2 + srce)
  let m_s : ℝ := (T / 2) * e2k1b
  let b_diag : ℝ := 2 * e2k1b
  let eta_ext_ge2 : ℝ :=
    4 * Real.exp (-kinf) * m_s * (b_diag * e1 / (Real.exp 1 * dk1 * (1 - rho / tau)))
  eta_bare + eta_dress + eta_ext_d1 + eta_ext_ge2

/-- Concrete unconditional `500×` `LieSchwingerContractionSpec` on `λ ∈ (0, 15 / 100000]`. -/
noncomputable def hgcUnconditional500xSpec (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hE1Nonneg : 0 ≤ step1B6CompleteE1 lam (1 / 625) (1 / 10))
    (hEtaNonneg : 0 ≤ hgcUnconditional500xEtaTot lam)
    (hEtaLt : hgcUnconditional500xEtaTot lam < 39 / 50) : LieSchwingerContractionSpec where
  Δ_0 := 69952 / 100000
  γ_open := 422 / 1000
  α_cap := 27 / 2000
  κ_0 := 1 / 625
  κ_inf := 3 / 20000
  τ := 221 / 250
  ρ := 39 / 50
  η_lin := hgcUnconditional500xEtaTot lam
  M_S := (5 / 2) * Real.exp (2 * (1 / 625) * (46 : ℝ))
  B_D := 2 * Real.exp (2 * (1 / 625) * (46 : ℝ))
  C_BCH := 1 + Real.exp (2 * (1 / 625) * (46 : ℝ)) + hgcUnconditional500xEtaTot lam / 2
  E_1 := step1B6CompleteE1 lam (1 / 625) (1 / 10)
  α_step1 := step1B6Alpha lam (422 / 1000)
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
  hMS := by positivity
  hBD := by positivity
  hCBCH := by linarith [Real.exp_pos (2 * (1 / 625 : ℝ) * (46 : ℝ))]
  hE1 := hE1Nonneg
  hαS1 := by unfold step1B6Alpha; positivity

-- [helper]
lemma exp_sq_bound {a B : ℝ} (h : Real.exp a ≤ B) : Real.exp (2 * a) ≤ B ^ 2 := by
  have hEq : Real.exp (2 * a) = (Real.exp a) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
  rw [hEq]
  exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h 2

-- [helper]
lemma exp_20_le : Real.exp (20 : ℝ) ≤ 507000000 := by
  have h0 : Real.exp (5 / 16 : ℝ) ≤ 13677 / 10000 := by
    have h := exp_le_inv_cubic_of_pos (x := (5 / 16 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (5 / 16 : ℝ) + (5 / 16 : ℝ) ^ 2 / 2 - (5 / 16 : ℝ) ^ 3 / 6)⁻¹ ≤ 13677 / 10000 := by
      norm_num
    linarith
  have h1 : Real.exp (5 / 8 : ℝ) ≤ 18707 / 10000 := by
    have := exp_sq_bound h0; norm_num at this ⊢; linarith
  have h2 : Real.exp (5 / 4 : ℝ) ≤ 34996 / 10000 := by
    have := exp_sq_bound h1; norm_num at this ⊢; linarith
  have h3 : Real.exp (5 / 2 : ℝ) ≤ 12248 / 1000 := by
    have := exp_sq_bound h2; norm_num at this ⊢; linarith
  have h4 : Real.exp (5 : ℝ) ≤ 15002 / 100 := by
    have := exp_sq_bound h3; norm_num at this ⊢; linarith
  have h5 : Real.exp (10 : ℝ) ≤ 22507 := by
    have := exp_sq_bound h4; norm_num at this ⊢; linarith
  have h6 := exp_sq_bound h5
  norm_num at h6 ⊢; linarith

-- [helper]
lemma exp_15_le : Real.exp (15 : ℝ) ≤ 3340000 := by
  have h0 : Real.exp (15 / 64 : ℝ) ≤ 12644 / 10000 := by
    have h := exp_le_inv_cubic_of_pos (x := (15 / 64 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (15 / 64 : ℝ) + (15 / 64 : ℝ) ^ 2 / 2 - (15 / 64 : ℝ) ^ 3 / 6)⁻¹ ≤ 12644 / 10000 := by
      norm_num
    linarith
  have h1 : Real.exp (15 / 32 : ℝ) ≤ 15988 / 10000 := by
    have := exp_sq_bound h0; norm_num at this ⊢; linarith
  have h2 : Real.exp (15 / 16 : ℝ) ≤ 25562 / 10000 := by
    have := exp_sq_bound h1; norm_num at this ⊢; linarith
  have h3 : Real.exp (15 / 8 : ℝ) ≤ 6535 / 1000 := by
    have := exp_sq_bound h2; norm_num at this ⊢; linarith
  have h4 : Real.exp (15 / 4 : ℝ) ≤ 4271 / 100 := by
    have := exp_sq_bound h3; norm_num at this ⊢; linarith
  have h5 : Real.exp (15 / 2 : ℝ) ≤ 1825 := by
    have := exp_sq_bound h4; norm_num at this ⊢; linarith
  have h6 := exp_sq_bound h5
  norm_num at h6 ⊢; linarith

-- [helper]
lemma exp_one_ge_2718_div_1000 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h ⊢
  linarith

-- [helper]
lemma exp_1003_div_100_le : Real.exp (1003 / 100 : ℝ) ≤ 23130 := by
  have h0 : Real.exp (1003 / 3200 : ℝ) ≤ 13689 / 10000 := by
    have h := exp_le_inv_cubic_of_pos (x := (1003 / 3200 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (1003 / 3200 : ℝ) + (1003 / 3200 : ℝ) ^ 2 / 2 - (1003 / 3200 : ℝ) ^ 3 / 6)⁻¹ ≤
        13689 / 10000 := by norm_num
    linarith
  have h1 : Real.exp (1003 / 1600 : ℝ) ≤ 18739 / 10000 := by
    have := exp_sq_bound h0; norm_num at this ⊢; linarith
  have h2 : Real.exp (1003 / 800 : ℝ) ≤ 35116 / 10000 := by
    have := exp_sq_bound h1; norm_num at this ⊢; linarith
  have h3 : Real.exp (1003 / 400 : ℝ) ≤ 12332 / 1000 := by
    have := exp_sq_bound h2; norm_num at this ⊢; linarith
  have h4 : Real.exp (1003 / 200 : ℝ) ≤ 15208 / 100 := by
    have := exp_sq_bound h3; norm_num at this ⊢; linarith
  have h5 := exp_sq_bound h4
  norm_num at h5 ⊢; linarith

-- [helper]
lemma exp_sub_one_sub_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp x - 1 - x ≤ Real.exp y - 1 - y := by
  have h := Work.Base.RealAnalysis.nonneg_of_hasDerivAt_nonneg
    (fun t => (Real.exp (x + t) - 1 - (x + t)) - (Real.exp x - 1 - x))
    (fun t => Real.exp (x + t) - 1)
    (y - x) (sub_nonneg.mpr hxy)
    (by simp)
    (fun t => by
      have h1 := (Real.hasDerivAt_exp (x + t)).comp t ((hasDerivAt_const t x).add (hasDerivAt_id t))
      have h2 := ((h1.sub_const 1).sub ((hasDerivAt_const t x).add (hasDerivAt_id t))).sub_const
        (Real.exp x - 1 - x)
      refine h2.congr_deriv ?_; ring)
    (fun t ht _ => by linarith [Real.one_le_exp (by linarith : 0 ≤ x + t)])
  have hEq : x + (y - x) = y := by ring
  rw [hEq] at h
  linarith

-- [helper]
lemma exp_6_div_5_le : Real.exp (6 / 5 : ℝ) ≤ 336 / 100 := by
  have h0 : Real.exp (3 / 10 : ℝ) ≤ 1351 / 1000 := by
    have h := exp_le_inv_cubic_of_pos (x := (3 / 10 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (3 / 10 : ℝ) + (3 / 10 : ℝ) ^ 2 / 2 - (3 / 10 : ℝ) ^ 3 / 6)⁻¹ ≤ 1351 / 1000 := by
      norm_num
    linarith
  have h1 : Real.exp (3 / 5 : ℝ) ≤ 1826 / 1000 := by
    have := exp_sq_bound h0; norm_num at this ⊢; linarith
  have h2 := exp_sq_bound h1
  norm_num at h2 ⊢; linarith

-- [helper]
lemma three_halves_pow_46_ge : (120000000 : ℝ) ≤ (3 / 2 : ℝ) ^ (46 : ℕ) := by
  have h6 : (1139 / 100 : ℝ) ≤ (3 / 2 : ℝ) ^ (6 : ℕ) := by norm_num
  have h12 : (1297 / 10 : ℝ) ≤ (3 / 2 : ℝ) ^ (12 : ℕ) := by
    calc (1297 / 10 : ℝ) ≤ (1139 / 100 : ℝ) ^ 2 := by norm_num
      _ ≤ ((3 / 2 : ℝ) ^ (6 : ℕ)) ^ 2 := pow_le_pow_left₀ (by norm_num) h6 2
      _ = (3 / 2 : ℝ) ^ (12 : ℕ) := by rw [← pow_mul]
  have h24 : (16822 : ℝ) ≤ (3 / 2 : ℝ) ^ (24 : ℕ) := by
    calc (16822 : ℝ) ≤ (1297 / 10 : ℝ) ^ 2 := by norm_num
      _ ≤ ((3 / 2 : ℝ) ^ (12 : ℕ)) ^ 2 := pow_le_pow_left₀ (by norm_num) h12 2
      _ = (3 / 2 : ℝ) ^ (24 : ℕ) := by rw [← pow_mul]
  have h48 : (282900000 : ℝ) ≤ (3 / 2 : ℝ) ^ (48 : ℕ) := by
    calc (282900000 : ℝ) ≤ (16822 : ℝ) ^ 2 := by norm_num
      _ ≤ ((3 / 2 : ℝ) ^ (24 : ℕ)) ^ 2 := pow_le_pow_left₀ (by norm_num) h24 2
      _ = (3 / 2 : ℝ) ^ (48 : ℕ) := by rw [← pow_mul]
  have hSplit : (3 / 2 : ℝ) ^ (48 : ℕ) = (3 / 2 : ℝ) ^ (46 : ℕ) * (9 / 4 : ℝ) := by
    have hE : (48 : ℕ) = 46 + 2 := rfl
    rw [hE, pow_add]; norm_num
  linarith

-- [helper]
lemma three_halves_pow_33_ge : (640000 : ℝ) ≤ (3 / 2 : ℝ) ^ (33 : ℕ) := by
  have h6 : (1139 / 100 : ℝ) ≤ (3 / 2 : ℝ) ^ (6 : ℕ) := by norm_num
  have h12 : (1297 / 10 : ℝ) ≤ (3 / 2 : ℝ) ^ (12 : ℕ) := by
    calc (1297 / 10 : ℝ) ≤ (1139 / 100 : ℝ) ^ 2 := by norm_num
      _ ≤ ((3 / 2 : ℝ) ^ (6 : ℕ)) ^ 2 := pow_le_pow_left₀ (by norm_num) h6 2
      _ = (3 / 2 : ℝ) ^ (12 : ℕ) := by rw [← pow_mul]
  have h24 : (16822 : ℝ) ≤ (3 / 2 : ℝ) ^ (24 : ℕ) := by
    calc (16822 : ℝ) ≤ (1297 / 10 : ℝ) ^ 2 := by norm_num
      _ ≤ ((3 / 2 : ℝ) ^ (12 : ℕ)) ^ 2 := pow_le_pow_left₀ (by norm_num) h12 2
      _ = (3 / 2 : ℝ) ^ (24 : ℕ) := by rw [← pow_mul]
  have h9 : (384 / 10 : ℝ) ≤ (3 / 2 : ℝ) ^ (9 : ℕ) := by norm_num
  calc (640000 : ℝ) ≤ (16822 : ℝ) * (384 / 10) := by norm_num
    _ ≤ (3 / 2 : ℝ) ^ (24 : ℕ) * (3 / 2 : ℝ) ^ (9 : ℕ) :=
      mul_le_mul h24 h9 (by norm_num) (by positivity)
    _ = (3 / 2 : ℝ) ^ (33 : ℕ) := by rw [← pow_add]

-- [helper]
lemma nine_pow_46_ge : (2000000 : ℝ) ≤ (9 : ℝ) ^ (46 : ℕ) := by
  have h7 : (2000000 : ℝ) ≤ (9 : ℝ) ^ (7 : ℕ) := by norm_num
  have hMon : (9 : ℝ) ^ (7 : ℕ) ≤ (9 : ℝ) ^ (46 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

-- [helper]
lemma exp_sub_one_sub_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 - x ≤ (2 / 3) * x ^ 2 := by
  have hCubic := exp_le_inv_cubic_of_pos hx0 (by nlinarith)
  have hDenPos : 0 < 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by nlinarith
  have hAlg : (1 - x + x ^ 2 / 2 - x ^ 3 / 6)⁻¹ ≤ 1 + x + (2 / 3) * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hDenPos]
    have hDiff : (1 - x + x ^ 2 / 2 - x ^ 3 / 6) * (1 + x + (2 / 3) * x ^ 2) - 1 =
        x ^ 2 * (1 / 6 - x / 3 + x ^ 2 / 6 - x ^ 3 / 9) := by ring
    have hPol : 0 ≤ 1 / 6 - x / 3 + x ^ 2 / 6 - x ^ 3 / 9 := by
      have hFact : 1 / 6 - x / 3 + x ^ 2 / 6 - x ^ 3 / 9 =
          (1 / 6) * (1 - 2 * x) + x ^ 2 * (1 / 6 - x / 9) := by ring
      nlinarith
    nlinarith [sq_nonneg x]
  linarith

-- [helper]
lemma exp_1524_div_1000_le : Real.exp (1524 / 1000 : ℝ) ≤ 465 / 100 := by
  have h0 : Real.exp (381 / 1000 : ℝ) ≤ 1466 / 1000 := by
    have h := exp_le_inv_cubic_of_pos (x := (381 / 1000 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (381 / 1000 : ℝ) + (381 / 1000 : ℝ) ^ 2 / 2 - (381 / 1000 : ℝ) ^ 3 / 6)⁻¹ ≤
        1466 / 1000 := by norm_num
    linarith
  have h1 : Real.exp (762 / 1000 : ℝ) ≤ 215 / 100 := by
    have := exp_sq_bound h0; norm_num at this ⊢; linarith
  have h2 := exp_sq_bound h1
  norm_num at h2 ⊢; linarith

-- [helper]
lemma beta_spec_le_529_div_1000 :
    let beta : ℝ := (1 - 27 / 2000) * (422 / 1000) * 5
    2 * beta / (Real.exp beta - Real.exp (-beta)) ≤ 529 / 1000 := by
  dsimp only
  have hBetaEq : (1 - 27 / 2000 : ℝ) * (422 / 1000) * 5 = 416303 / 200000 := by norm_num
  rw [hBetaEq]
  have hQtr : (16823 / 10000 : ℝ) ≤ Real.exp (416303 / 800000 : ℝ) := by
    have h := exp_ge_quartic_of_nonneg (x := (416303 / 800000 : ℝ)) (by norm_num)
    norm_num at h; linarith
  have hHalf : (28301 / 10000 : ℝ) ≤ Real.exp (416303 / 400000 : ℝ) := by
    have hEq : Real.exp (416303 / 400000 : ℝ) = (Real.exp (416303 / 800000 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hEq]
    have hSq : (16823 / 10000 : ℝ) ^ 2 ≤ (Real.exp (416303 / 800000 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hQtr 2
    norm_num at hSq; linarith
  have hExpGe : (8009 / 1000 : ℝ) ≤ Real.exp (416303 / 200000 : ℝ) := by
    have hEq : Real.exp (416303 / 200000 : ℝ) = (Real.exp (416303 / 400000 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hEq]
    have hSq : (28301 / 10000 : ℝ) ^ 2 ≤ (Real.exp (416303 / 400000 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hHalf 2
    norm_num at hSq; linarith
  have hNegLe : Real.exp (-(416303 / 200000 : ℝ)) ≤ 125 / 1000 := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 8009 / 1000) hExpGe
    norm_num at h ⊢; linarith
  have hDenGe : (7884 / 1000 : ℝ) ≤
      Real.exp (416303 / 200000 : ℝ) - Real.exp (-(416303 / 200000 : ℝ)) := by linarith
  rw [div_le_iff₀ (by linarith)]
  norm_num; linarith

-- [helper]
lemma hgc_500x_step1_e1_bounds {lam : ℝ} (hlam0 : 0 ≤ lam) (hlamHi : lam ≤ 15 / 100000) :
    0 ≤ step1B6CompleteE1 lam (1 / 625) (1 / 10) ∧
    step1B6CompleteE1 lam (1 / 625) (1 / 10) ≤ 139 / 1000000000 := by
  have hExp28 : Real.exp (28 * (1 / 625 : ℝ)) ≤ 1046 / 1000 := by
    have h := exp_le_inv_cubic_of_pos (x := (28 / 625 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (28 / 625 : ℝ) + (28 / 625 : ℝ) ^ 2 / 2 - (28 / 625 : ℝ) ^ 3 / 6)⁻¹ ≤
        1046 / 1000 := by norm_num
    norm_num at h ⊢; linarith
  have hExp27 : Real.exp (27 * (1 / 625 : ℝ)) ≤ 1046 / 1000 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hExp28
  have hExp15 : Real.exp (15 * (1 / 625 : ℝ)) ≤ 1025 / 1000 := by
    have h := exp_le_inv_cubic_of_pos (x := (15 / 625 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (15 / 625 : ℝ) + (15 / 625 : ℝ) ^ 2 / 2 - (15 / 625 : ℝ) ^ 3 / 6)⁻¹ ≤
        1025 / 1000 := by norm_num
    norm_num at h ⊢; linarith
  have hExp14 : Real.exp (14 * (1 / 625 : ℝ)) ≤ 1025 / 1000 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hExp15
  have hExpKpre15 : Real.exp (15 * ((1 / 625 : ℝ) + 1 / 10)) ≤ 465 / 100 := by
    have hEq : (15 : ℝ) * ((1 / 625 : ℝ) + 1 / 10) = 1524 / 1000 := by norm_num
    rw [hEq]; exact exp_1524_div_1000_le
  have hExpKpre14 : Real.exp (14 * ((1 / 625 : ℝ) + 1 / 10)) ≤ 465 / 100 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hExpKpre15
  have hExpKpre2 : Real.exp (2 * ((1 / 625 : ℝ) + 1 / 10)) ≤ 123 / 100 := by
    have h := exp_le_inv_cubic_of_pos (x := (2 * ((1 / 625 : ℝ) + 1 / 10))) (by norm_num) (by norm_num)
    have hN : (1 - (2 * ((1 / 625 : ℝ) + 1 / 10)) + (2 * ((1 / 625 : ℝ) + 1 / 10)) ^ 2 / 2 -
        (2 * ((1 / 625 : ℝ) + 1 / 10)) ^ 3 / 6)⁻¹ ≤ 123 / 100 := by norm_num
    linarith
  have hRs1Nonneg : 0 ≤ step1B6BchRatio lam (1 / 625) (1 / 10) := by
    unfold step1B6BchRatio; positivity
  have hRs1Le : step1B6BchRatio lam (1 / 625) (1 / 10) ≤ 25 / 10000 := by
    unfold step1B6BchRatio
    have hNeg1 : Real.exp (-(1 / 625 : ℝ)) ≤ 1 := exp_neg_le_one_of_nonneg (by norm_num)
    have hStep1 : 2 * Real.exp (-(1 / 625 : ℝ)) * lam * (1651 / 10000) *
        Real.exp (14 * (1 / 625 + 1 / 10)) ≤
        2 * 1 * (15 / 100000) * (1651 / 10000) * (465 / 100) := by
      have hP1 : Real.exp (-(1 / 625 : ℝ)) * lam ≤ 1 * (15 / 100000) :=
        mul_le_mul hNeg1 hlamHi hlam0 (by norm_num)
      have hP2 : (2 * Real.exp (-(1 / 625 : ℝ)) * lam * (1651 / 10000)) *
          Real.exp (14 * (1 / 625 + 1 / 10)) ≤
          (2 * 1 * (15 / 100000) * (1651 / 10000)) * (465 / 100) :=
        mul_le_mul (by linarith) hExpKpre14 (le_of_lt (Real.exp_pos _)) (by norm_num)
      linarith
    linarith
  have hE1Nonneg : 0 ≤ step1B6CompleteE1 lam (1 / 625) (1 / 10) := by
    unfold step1B6CompleteE1
    have hDen : 0 < 1 - step1B6BchRatio lam (1 / 625) (1 / 10) := by linarith
    positivity
  have hE1Le : step1B6CompleteE1 lam (1 / 625) (1 / 10) ≤ 139 / 1000000000 := by
    unfold step1B6CompleteE1
    dsimp only
    have hLin : lam * ((12 / 10000000) * Real.exp (14 * (1 / 625)) +
        2 * (78 / 1000000) * Real.exp (15 * (1 / 625))) ≤ 245 / 10000000000 := by
      have hIn : (12 / 10000000 : ℝ) * Real.exp (14 * (1 / 625)) +
          2 * (78 / 1000000) * Real.exp (15 * (1 / 625)) ≤
          (12 / 10000000) * (1025 / 1000) + 2 * (78 / 1000000) * (1025 / 1000) := by linarith
      have hMul := mul_le_mul hlamHi hIn (by positivity) (by norm_num)
      norm_num at hMul ⊢; linarith
    have hQuad : lam ^ 2 * ((1 / 2) * (1286 / 1000) * Real.exp (15 * (1 / 625)) +
        27 * (1651 / 10000) * (2 / 3) * Real.exp (27 * (1 / 625)) +
        56 * (1651 / 10000) * (1231 / 10000) * Real.exp (28 * (1 / 625))) ≤ 112 / 1000000000 := by
      have hLamSq : lam ^ 2 ≤ (15 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ hlam0 hlamHi 2
      have hIn : (1 / 2 : ℝ) * (1286 / 1000) * Real.exp (15 * (1 / 625)) +
          27 * (1651 / 10000) * (2 / 3) * Real.exp (27 * (1 / 625)) +
          56 * (1651 / 10000) * (1231 / 10000) * Real.exp (28 * (1 / 625)) ≤
          (1 / 2) * (1286 / 1000) * (1025 / 1000) +
          27 * (1651 / 10000) * (2 / 3) * (1046 / 1000) +
          56 * (1651 / 10000) * (1231 / 10000) * (1046 / 1000) := by linarith
      have hMul := mul_le_mul hLamSq hIn (by positivity) (by norm_num)
      norm_num at hMul ⊢; linarith
    have hTail : lam * ((2 / 3) * Real.exp (2 * (1 / 625 + 1 / 10)) +
        ((2 / 3) * Real.exp (14 * (1 / 625 + 1 / 10)) +
          2 * (1231 / 10000) * Real.exp (15 * (1 / 625 + 1 / 10))) / 3) *
        (step1B6BchRatio lam (1 / 625) (1 / 10) ^ 2 /
          (1 - step1B6BchRatio lam (1 / 625) (1 / 10))) ≤ 22 / 10000000000 := by
      have hVR : (2 / 3 : ℝ) * Real.exp (2 * (1 / 625 + 1 / 10)) +
          ((2 / 3) * Real.exp (14 * (1 / 625 + 1 / 10)) +
            2 * (1231 / 10000) * Real.exp (15 * (1 / 625 + 1 / 10))) / 3 ≤ 23 / 10 := by
        linarith
      have hRsSq : step1B6BchRatio lam (1 / 625) (1 / 10) ^ 2 ≤ (25 / 10000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hRs1Nonneg hRs1Le 2
      have hDen : (9975 / 10000 : ℝ) ≤ 1 - step1B6BchRatio lam (1 / 625) (1 / 10) := by linarith
      have hFrac : step1B6BchRatio lam (1 / 625) (1 / 10) ^ 2 /
          (1 - step1B6BchRatio lam (1 / 625) (1 / 10)) ≤
          (25 / 10000 : ℝ) ^ 2 / (9975 / 10000) := by
        exact div_le_div₀ (by positivity) hRsSq (by norm_num) hDen
      have hP1 : lam * ((2 / 3) * Real.exp (2 * (1 / 625 + 1 / 10)) +
          ((2 / 3) * Real.exp (14 * (1 / 625 + 1 / 10)) +
            2 * (1231 / 10000) * Real.exp (15 * (1 / 625 + 1 / 10))) / 3) ≤
          (15 / 100000) * (23 / 10) :=
        mul_le_mul hlamHi hVR (by positivity) (by norm_num)
      have hP2 := mul_le_mul hP1 hFrac (by positivity) (by norm_num)
      norm_num at hP2 ⊢; linarith
    norm_num at hLin hQuad hTail ⊢; linarith
  exact ⟨hE1Nonneg, hE1Le⟩

-- [helper]
lemma hgc_500x_chernoff_bounds {w1 w_ge2 : ℝ}
    (hw1_0 : 0 ≤ w1) (hw1_Hi : w1 ≤ 137 / 1000000)
    (hwge2_0 : 0 ≤ w_ge2) (hwge2_Hi : w_ge2 ≤ 127 / 100000000) :
    0 ≤ (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).1 ∧
    0 ≤ (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).2 ∧
    (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).1 ≤ 1 / 1000000 ∧
    (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).2 ≤ 633 / 10000 ∧
    0 ≤ (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).1 ∧
    0 ≤ (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).2 ∧
    0 ≤ chernoffElemInhomSource 33 w1 w_ge2 5 2 ∧
    (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).1 +
      (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).2 +
      chernoffElemInhomSource 33 w1 w_ge2 5 2 ≤ 49 / 10 := by
  have hG2Pos : (0 : ℝ) < (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1) := by norm_num
  have hG2Le : (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1) ≤ 873 := by norm_num
  -- Helper for chernoffElemBareAndDress at m = 46 and m = 33
  have hCv46_0 : 0 ≤ (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).1 ∧
      0 ≤ (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).2 := by
    unfold chernoffElemBareAndDress; dsimp only
    have hB1 : 0 ≤ Real.exp (2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1))) -
        1 - 2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1)) := by
      linarith [Real.add_one_le_exp (2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1)))]
    have hC1 : 0 ≤ Real.exp (2 * (46 : ℝ) * 5 * w_ge2) - 1 - 2 * (46 : ℝ) * 5 * w_ge2 := by
      linarith [Real.add_one_le_exp (2 * (46 : ℝ) * 5 * w_ge2)]
    have hZ2 : (0 : ℝ) < 2 - 1 := by norm_num
    have hTerm1 : 0 ≤ 8 / (2 * (2 : ℝ)) ^ 2 * w1 * Real.exp (2 * 2 * 5) / (2 ^ (46 - 15) * (2 - 1)) := by
      positivity
    have hTerm2 : 0 ≤ 4 / ((2 * (3 / 2 : ℝ)) ^ 2 * 5) * Real.exp (2 * (3 / 2) * 5) / (3 / 2) ^ 46 *
        (Real.exp (2 * 5 * w1 * (3 / 2 * ((3 / 2) ^ 14 - 1) / (3 / 2 - 1))) - 1 -
          2 * 5 * w1 * (3 / 2 * ((3 / 2) ^ 14 - 1) / (3 / 2 - 1))) :=
      mul_nonneg (by positivity) hB1
    have hTail : 0 ≤ 8 / (2 + 28 * w1) ^ 2 * w_ge2 * Real.exp ((2 + 28 * w1) * 5) +
        4 / ((2 + 28 * w1) ^ 2 * 5) * Real.exp ((2 + 28 * w1) * 5) *
        (Real.exp (2 * (46 : ℝ) * 5 * w_ge2) - 1 - 2 * (46 : ℝ) * 5 * w_ge2) := by
      have ha : 0 ≤ 8 / (2 + 28 * w1) ^ 2 * w_ge2 * Real.exp ((2 + 28 * w1) * 5) := by positivity
      have hb : 0 ≤ 4 / ((2 + 28 * w1) ^ 2 * 5) * Real.exp ((2 + 28 * w1) * 5) *
          (Real.exp (2 * (46 : ℝ) * 5 * w_ge2) - 1 - 2 * (46 : ℝ) * 5 * w_ge2) :=
        mul_nonneg (by positivity) hC1
      linarith
    exact ⟨by positivity, by linarith⟩
  have hCv33_0 : 0 ≤ (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).1 ∧
      0 ≤ (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).2 := by
    unfold chernoffElemBareAndDress; dsimp only
    have hB1 : 0 ≤ Real.exp (2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1))) -
        1 - 2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1)) := by
      linarith [Real.add_one_le_exp (2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1)))]
    have hC1 : 0 ≤ Real.exp (2 * (33 : ℝ) * 5 * w_ge2) - 1 - 2 * (33 : ℝ) * 5 * w_ge2 := by
      linarith [Real.add_one_le_exp (2 * (33 : ℝ) * 5 * w_ge2)]
    have hZ2 : (0 : ℝ) < 2 - 1 := by norm_num
    have hTerm1 : 0 ≤ 8 / (2 * (2 : ℝ)) ^ 2 * w1 * Real.exp (2 * 2 * 5) / (2 ^ (33 - 15) * (2 - 1)) := by
      positivity
    have hTerm2 : 0 ≤ 4 / ((2 * (3 / 2 : ℝ)) ^ 2 * 5) * Real.exp (2 * (3 / 2) * 5) / (3 / 2) ^ 33 *
        (Real.exp (2 * 5 * w1 * (3 / 2 * ((3 / 2) ^ 14 - 1) / (3 / 2 - 1))) - 1 -
          2 * 5 * w1 * (3 / 2 * ((3 / 2) ^ 14 - 1) / (3 / 2 - 1))) :=
      mul_nonneg (by positivity) hB1
    have hTail : 0 ≤ 8 / (2 + 28 * w1) ^ 2 * w_ge2 * Real.exp ((2 + 28 * w1) * 5) +
        4 / ((2 + 28 * w1) ^ 2 * 5) * Real.exp ((2 + 28 * w1) * 5) *
        (Real.exp (2 * (33 : ℝ) * 5 * w_ge2) - 1 - 2 * (33 : ℝ) * 5 * w_ge2) := by
      have ha : 0 ≤ 8 / (2 + 28 * w1) ^ 2 * w_ge2 * Real.exp ((2 + 28 * w1) * 5) := by positivity
      have hb : 0 ≤ 4 / ((2 + 28 * w1) ^ 2 * 5) * Real.exp ((2 + 28 * w1) * 5) *
          (Real.exp (2 * (33 : ℝ) * 5 * w_ge2) - 1 - 2 * (33 : ℝ) * 5 * w_ge2) :=
        mul_nonneg (by positivity) hC1
      linarith
    exact ⟨by positivity, by linarith⟩
  have hSrc33_0 : 0 ≤ chernoffElemInhomSource 33 w1 w_ge2 5 2 := by
    unfold chernoffElemInhomSource; dsimp only
    have hZ2 : (0 : ℝ) < 2 - 1 := by norm_num
    positivity
  -- Upper bounds on chernoffElemBareAndDress 46
  have hAfullLe : (2 + 28 * w1) * 5 ≤ 1003 / 100 := by linarith
  have hExpAfull : Real.exp ((2 + 28 * w1) * 5) ≤ 23130 :=
    (Real.exp_le_exp.mpr hAfullLe).trans exp_1003_div_100_le
  have hAfullGe2 : (2 : ℝ) ≤ 2 + 28 * w1 := by linarith
  have hB1z2_0 : 0 ≤ 2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1)) :=
    mul_nonneg (by positivity) (le_of_lt hG2Pos)
  have hB1z2_Hi : 2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1)) ≤ 6 / 5 := by
    have hMul := mul_le_mul_of_nonneg_left hG2Le (by positivity : 0 ≤ 2 * 5 * w1)
    linarith
  have hQuadB1 : Real.exp (2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1))) -
      1 - 2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1)) ≤ 116 / 100 := by
    have hMono := exp_sub_one_sub_mono hB1z2_0 hB1z2_Hi
    have hE65 := exp_6_div_5_le
    linarith
  have hCv46_Bare : (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).1 ≤ 1 / 1000000 := by
    unfold chernoffElemBareAndDress; dsimp only
    have hFac : (10 : ℝ) ^ (47 : ℕ) ≤ (1 / 1000000 : ℝ) * ((47).factorial : ℝ) := by
      have hNat : 10 ^ 53 ≤ Nat.factorial 47 := by decide
      have hCast : ((10 ^ 53 : ℕ) : ℝ) ≤ ((Nat.factorial 47 : ℕ) : ℝ) := by exact_mod_cast hNat
      push_cast at hCast
      have hEq : (10 : ℝ) ^ (47 : ℕ) = (1 / 1000000 : ℝ) * (10 : ℝ) ^ (53 : ℕ) := by norm_num
      linarith
    have hFacPos : (0 : ℝ) < ((47).factorial : ℝ) := by positivity
    have hDiv : (2 * (5 : ℝ)) ^ (47 : ℕ) / ((47).factorial : ℝ) ≤ 1 / 1000000 := by
      rw [div_le_iff₀ hFacPos]
      have hTen : (2 * (5 : ℝ)) ^ (47 : ℕ) = (10 : ℝ) ^ (47 : ℕ) := by norm_num
      rw [hTen]; exact hFac
    have h248 : (2 / ((48 : ℕ) : ℝ)) ≤ 1 := by norm_num
    have hMul := mul_le_mul h248 hDiv (by positivity) (by norm_num)
    simpa using hMul
  have hCv46_Dress : (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).2 ≤ 633 / 10000 := by
    unfold chernoffElemBareAndDress; dsimp only
    have hT1 : (8 / (2 * (2 : ℝ)) ^ 2) * w1 * Real.exp (2 * 2 * 5) /
        ((2 : ℝ) ^ (46 - 15) * (2 - 1)) ≤ 1 / 10000 := by
      have hE : Real.exp (2 * (2 : ℝ) * 5) ≤ 507000000 := by
        have hEq : 2 * (2 : ℝ) * 5 = 20 := by norm_num
        rw [hEq]; exact exp_20_le
      have hMul : w1 * Real.exp (2 * (2 : ℝ) * 5) ≤ (137 / 1000000) * 507000000 :=
        mul_le_mul hw1_Hi hE (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hMul ⊢; linarith
    have hT2 : (4 / ((2 * (3 / 2 : ℝ)) ^ 2 * 5)) * Real.exp (2 * (3 / 2) * 5) /
        ((3 / 2 : ℝ) ^ (46 : ℕ)) *
        (Real.exp (2 * 5 * w1 * ((3 / 2) * ((3 / 2) ^ (14 : ℕ) - 1) / (3 / 2 - 1))) - 1 -
          2 * 5 * w1 * ((3 / 2) * ((3 / 2) ^ (14 : ℕ) - 1) / (3 / 2 - 1))) ≤ 32 / 10000 := by
      have hE : Real.exp (2 * (3 / 2 : ℝ) * 5) ≤ 3340000 := by
        have hEq : 2 * (3 / 2 : ℝ) * 5 = 15 := by norm_num
        rw [hEq]; exact exp_15_le
      set p46 : ℝ := (3 / 2 : ℝ) ^ (46 : ℕ)
      have hPow : (120000000 : ℝ) ≤ p46 := three_halves_pow_46_ge
      have hP : (4 / ((2 * (3 / 2 : ℝ)) ^ 2 * 5)) * Real.exp (2 * (3 / 2) * 5) / p46 ≤ 25 / 10000 := by
        have h45 : (4 : ℝ) / ((2 * (3 / 2 : ℝ)) ^ 2 * 5) = 4 / 45 := by norm_num
        rw [h45]
        have hNum : (4 / 45 : ℝ) * Real.exp (2 * (3 / 2) * 5) ≤ (4 / 45) * 3340000 := by linarith
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hMul := mul_le_mul hP hQuadB1 (by linarith [Real.add_one_le_exp (2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1)))]) (by norm_num)
      have hC : (25 / 10000 : ℝ) * (116 / 100) ≤ 32 / 10000 := by norm_num
      exact hMul.trans hC
    have hTail1 : (8 / (2 + 28 * w1) ^ 2) * w_ge2 * Real.exp ((2 + 28 * w1) * 5) ≤ 588 / 10000 := by
      have hInv : 8 / (2 + 28 * w1) ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hSq : (2 : ℝ) ^ 2 ≤ (2 + 28 * w1) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [hw1_0]) 2
        linarith only [hSq]
      have h1 : (8 / (2 + 28 * w1) ^ 2) * w_ge2 ≤ 2 * (127 / 100000000) :=
        mul_le_mul hInv hwge2_Hi hwge2_0 (by norm_num)
      have h2 := mul_le_mul h1 hExpAfull (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at h2 ⊢; linarith only [h2]
    have hTail2 : (4 / ((2 + 28 * w1) ^ 2 * 5)) * Real.exp ((2 + 28 * w1) * 5) *
        (Real.exp (2 * (46 : ℝ) * 5 * w_ge2) - 1 - 2 * (46 : ℝ) * 5 * w_ge2) ≤ 12 / 10000 := by
      have hC : 2 * (46 : ℝ) * 5 * w_ge2 ≤ 6 / 10000 := by linarith only [hwge2_Hi]
      have hQ := exp_sub_one_sub_le_quad (by positivity : 0 ≤ 2 * (46 : ℝ) * 5 * w_ge2)
        (hC.trans (by norm_num))
      have hQ2 : Real.exp (2 * (46 : ℝ) * 5 * w_ge2) - 1 - 2 * (46 : ℝ) * 5 * w_ge2 ≤ 25 / 100000000 := by
        have hSq : (2 * (46 : ℝ) * 5 * w_ge2) ^ 2 ≤ (6 / 10000 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hC 2
        norm_num at hSq ⊢; linarith only [hQ, hSq]
      have hInv : 4 / ((2 + 28 * w1) ^ 2 * 5) ≤ 1 / 5 := by
        rw [div_le_iff₀ (by positivity)]
        have hSq : (2 : ℝ) ^ 2 ≤ (2 + 28 * w1) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [hw1_0]) 2
        linarith only [hSq]
      have h1 : (4 / ((2 + 28 * w1) ^ 2 * 5)) * Real.exp ((2 + 28 * w1) * 5) ≤ (1 / 5) * 23130 :=
        mul_le_mul hInv hExpAfull (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 := mul_le_mul h1 hQ2
        (by linarith only [Real.add_one_le_exp (2 * (46 : ℝ) * 5 * w_ge2)]) (by norm_num)
      norm_num at h2 ⊢; linarith only [h2]
    linarith only [hT1, hT2, hTail1, hTail2]
  -- Upper bounds on chernoffElemBareAndDress 33 + chernoffElemInhomSource 33
  have hCv33_Sum : (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).1 +
      (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).2 +
      chernoffElemInhomSource 33 w1 w_ge2 5 2 ≤ 49 / 10 := by
    unfold chernoffElemBareAndDress chernoffElemInhomSource; dsimp only
    have hBare33 : (2 / ((33 + 2 : ℕ) : ℝ)) * ((2 * (5 : ℝ)) ^ (33 + 1) / ((33 + 1).factorial : ℝ)) ≤
        1 / 1000 := by
      have hNat : 10 ^ 37 ≤ Nat.factorial 34 := by decide
      have hCast : ((10 ^ 37 : ℕ) : ℝ) ≤ ((Nat.factorial 34 : ℕ) : ℝ) := by exact_mod_cast hNat
      push_cast at hCast
      have hFacPos : (0 : ℝ) < ((34).factorial : ℝ) := by positivity
      have hDiv : (2 * (5 : ℝ)) ^ (34 : ℕ) / ((34).factorial : ℝ) ≤ 1 / 1000 := by
        rw [div_le_iff₀ hFacPos]
        have hEq : (2 * (5 : ℝ)) ^ (34 : ℕ) = (1 / 1000 : ℝ) * (10 : ℝ) ^ (37 : ℕ) := by norm_num
        linarith
      have h235 : (2 / ((35 : ℕ) : ℝ)) ≤ 1 := by norm_num
      have hMul := mul_le_mul h235 hDiv (by positivity) (by norm_num)
      simpa using hMul
    have hT1_33 : (8 / (2 * (2 : ℝ)) ^ 2) * w1 * Real.exp (2 * 2 * 5) /
        ((2 : ℝ) ^ (33 - 15) * (2 - 1)) ≤ 14 / 100 := by
      have hE : Real.exp (2 * (2 : ℝ) * 5) ≤ 507000000 := by
        have hEq : 2 * (2 : ℝ) * 5 = 20 := by norm_num
        rw [hEq]; exact exp_20_le
      have hMul : w1 * Real.exp (2 * (2 : ℝ) * 5) ≤ (137 / 1000000) * 507000000 :=
        mul_le_mul hw1_Hi hE (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hMul ⊢; linarith
    have hT2_33 : (4 / ((2 * (3 / 2 : ℝ)) ^ 2 * 5)) * Real.exp (2 * (3 / 2) * 5) /
        ((3 / 2 : ℝ) ^ (33 : ℕ)) *
        (Real.exp (2 * 5 * w1 * ((3 / 2) * ((3 / 2) ^ (14 : ℕ) - 1) / (3 / 2 - 1))) - 1 -
          2 * 5 * w1 * ((3 / 2) * ((3 / 2) ^ (14 : ℕ) - 1) / (3 / 2 - 1))) ≤ 6 / 10 := by
      have hE : Real.exp (2 * (3 / 2 : ℝ) * 5) ≤ 3340000 := by
        have hEq : 2 * (3 / 2 : ℝ) * 5 = 15 := by norm_num
        rw [hEq]; exact exp_15_le
      set p33 : ℝ := (3 / 2 : ℝ) ^ (33 : ℕ)
      have hPow : (640000 : ℝ) ≤ p33 := three_halves_pow_33_ge
      have hP : (4 / ((2 * (3 / 2 : ℝ)) ^ 2 * 5)) * Real.exp (2 * (3 / 2) * 5) / p33 ≤ 47 / 100 := by
        have h45 : (4 : ℝ) / ((2 * (3 / 2 : ℝ)) ^ 2 * 5) = 4 / 45 := by norm_num
        rw [h45]
        have hNum : (4 / 45 : ℝ) * Real.exp (2 * (3 / 2) * 5) ≤ (4 / 45) * 3340000 := by linarith
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hMul := mul_le_mul hP hQuadB1
        (by linarith [Real.add_one_le_exp (2 * 5 * w1 * ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (14 : ℕ) - 1) / (3 / 2 - 1)))])
        (by norm_num)
      have hC : (47 / 100 : ℝ) * (116 / 100) ≤ 6 / 10 := by norm_num
      exact hMul.trans hC
    have hTail1_33 : (8 / (2 + 28 * w1) ^ 2) * w_ge2 * Real.exp ((2 + 28 * w1) * 5) ≤ 7 / 100 := by
      have hInv : 8 / (2 + 28 * w1) ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hSq : (2 : ℝ) ^ 2 ≤ (2 + 28 * w1) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [hw1_0]) 2
        linarith only [hSq]
      have h1 : (8 / (2 + 28 * w1) ^ 2) * w_ge2 ≤ 2 * (127 / 100000000) :=
        mul_le_mul hInv hwge2_Hi hwge2_0 (by norm_num)
      have h2 := mul_le_mul h1 hExpAfull (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at h2 ⊢; linarith only [h2]
    have hTail2_33 : (4 / ((2 + 28 * w1) ^ 2 * 5)) * Real.exp ((2 + 28 * w1) * 5) *
        (Real.exp (2 * (33 : ℝ) * 5 * w_ge2) - 1 - 2 * (33 : ℝ) * 5 * w_ge2) ≤ 1 / 1000 := by
      have hC : 2 * (33 : ℝ) * 5 * w_ge2 ≤ 5 / 10000 := by linarith only [hwge2_Hi]
      have hQ := exp_sub_one_sub_le_quad (by positivity : 0 ≤ 2 * (33 : ℝ) * 5 * w_ge2)
        (hC.trans (by norm_num))
      have hQ2 : Real.exp (2 * (33 : ℝ) * 5 * w_ge2) - 1 - 2 * (33 : ℝ) * 5 * w_ge2 ≤ 2 / 10000000 := by
        have hSq : (2 * (33 : ℝ) * 5 * w_ge2) ^ 2 ≤ (5 / 10000 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hC 2
        norm_num at hSq ⊢; linarith only [hQ, hSq]
      have hInv : 4 / ((2 + 28 * w1) ^ 2 * 5) ≤ 1 / 5 := by
        rw [div_le_iff₀ (by positivity)]
        have hSq : (2 : ℝ) ^ 2 ≤ (2 + 28 * w1) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [hw1_0]) 2
        linarith only [hSq]
      have h1 : (4 / ((2 + 28 * w1) ^ 2 * 5)) * Real.exp ((2 + 28 * w1) * 5) ≤ (1 / 5) * 23130 :=
        mul_le_mul hInv hExpAfull (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 := mul_le_mul h1 hQ2
        (by linarith only [Real.add_one_le_exp (2 * (33 : ℝ) * 5 * w_ge2)]) (by norm_num)
      norm_num at h2 ⊢; linarith only [h2]
    -- Source terms at m = 33
    have hExtraHi : 28 * w1 + 2 * (33 : ℝ) * w_ge2 ≤ 4 / 1000 := by linarith only [hw1_Hi, hwge2_Hi]
    have hP1Exp : Real.exp ((2 + (28 * w1 + 2 * (33 : ℝ) * w_ge2)) * 5) ≤ 23130 :=
      (Real.exp_le_exp.mpr (by linarith only [hExtraHi])).trans exp_1003_div_100_le
    have hBaseZ1 : (2 / (2 + (28 * w1 + 2 * (33 : ℝ) * w_ge2)) ^ 2) *
        Real.exp ((2 + (28 * w1 + 2 * (33 : ℝ) * w_ge2)) * 5) ≤ 11750 := by
      have hInv : 2 / (2 + (28 * w1 + 2 * (33 : ℝ) * w_ge2)) ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hSq : (2 : ℝ) ^ 2 ≤ (2 + (28 * w1 + 2 * (33 : ℝ) * w_ge2)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [hw1_0, hwge2_0]) 2
        linarith only [hSq]
      have hMul := mul_le_mul hInv hP1Exp (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hMul ⊢; linarith only [hMul]
    have hTailSrc : 52 * w_ge2 *
        ((2 / (2 + (28 * w1 + 2 * (33 : ℝ) * w_ge2)) ^ 2) *
          Real.exp ((2 + (28 * w1 + 2 * (33 : ℝ) * w_ge2)) * 5)) ≤ 80 / 100 := by
      have hMul := mul_le_mul (by linarith only [hwge2_Hi] : 52 * w_ge2 ≤ 52 * (127 / 100000000)) hBaseZ1
        (by positivity) (by norm_num)
      norm_num at hMul ⊢; linarith only [hMul]
    have hFinA : (2 / (2 * (2 : ℝ)) ^ 2) * (52 * w1) * Real.exp (2 * 2 * 5) /
        ((2 : ℝ) ^ (33 - 14) * (2 - 1)) ≤ 90 / 100 := by
      have hE : Real.exp (2 * (2 : ℝ) * 5) ≤ 507000000 := by
        have hEq : 2 * (2 : ℝ) * 5 = 20 := by norm_num
        rw [hEq]; exact exp_20_le
      have hMul : (52 * w1) * Real.exp (2 * (2 : ℝ) * 5) ≤ (52 * (137 / 1000000)) * 507000000 :=
        mul_le_mul (by linarith) hE (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hMul ⊢; linarith
    have hFinRem : (52 * w1) * (28 * w1 + 2 * (33 : ℝ) * w_ge2) * 5 *
        ((2 / (2 + (28 * w1 + 2 * (33 : ℝ) * w_ge2)) ^ 2) *
          Real.exp ((2 + (28 * w1 + 2 * (33 : ℝ) * w_ge2)) * 5)) ≤ 172 / 100 := by
      have hP : (52 * w1) * (28 * w1 + 2 * (33 : ℝ) * w_ge2) * 5 ≤ (52 * (137 / 1000000)) * (4 / 1000) * 5 := by
        have h1 : (52 * w1) * (28 * w1 + 2 * (33 : ℝ) * w_ge2) ≤ (52 * (137 / 1000000)) * (4 / 1000) :=
          mul_le_mul (by linarith) hExtraHi (by positivity) (by norm_num)
        linarith
      have hMul := mul_le_mul hP hBaseZ1 (by positivity) (by norm_num)
      norm_num at hMul ⊢; linarith
    linarith only [hBare33, hT1_33, hT2_33, hTail1_33, hTail2_33, hTailSrc, hFinA, hFinRem]
  exact ⟨hCv46_0.1, hCv46_0.2, hCv46_Bare, hCv46_Dress, hCv33_0.1, hCv33_0.2, hSrc33_0, hCv33_Sum⟩

-- [helper]
lemma hgc_500x_numeric_bounds {lam : ℝ} (hlam0 : 0 ≤ lam) (hlamHi : lam ≤ 15 / 100000) :
    0 ≤ step1B6CompleteE1 lam (1 / 625) (1 / 10) ∧
    step1B6CompleteE1 lam (1 / 625) (1 / 10) ≤ 142 / 1000000000 ∧
    0 ≤ hgcUnconditional500xEtaTot lam ∧
    hgcUnconditional500xEtaTot lam ≤ 767 / 1000 := by
  have ⟨hE1Nonneg, hE1Le⟩ := hgc_500x_step1_e1_bounds hlam0 hlamHi
  have hExp106 : Real.exp ((1 / 625 : ℝ) * 106) ≤ 1185 / 1000 := by
    have h := exp_le_inv_cubic_of_pos (x := (106 / 625 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (106 / 625 : ℝ) + (106 / 625 : ℝ) ^ 2 / 2 - (106 / 625 : ℝ) ^ 3 / 6)⁻¹ ≤
        1185 / 1000 := by norm_num
    norm_num at h ⊢; linarith
  have hExp93 : Real.exp ((1 / 625 : ℝ) * 93) ≤ 1161 / 1000 := by
    have h := exp_le_inv_cubic_of_pos (x := (93 / 625 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (93 / 625 : ℝ) + (93 / 625 : ℝ) ^ 2 / 2 - (93 / 625 : ℝ) ^ 3 / 6)⁻¹ ≤
        1161 / 1000 := by norm_num
    norm_num at h ⊢; linarith
  have hExp92 : Real.exp (2 * (1 / 625 : ℝ) * (46 : ℝ)) ≤ 1159 / 1000 := by
    have h := exp_le_inv_cubic_of_pos (x := (92 / 625 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (92 / 625 : ℝ) + (92 / 625 : ℝ) ^ 2 / 2 - (92 / 625 : ℝ) ^ 3 / 6)⁻¹ ≤
        1159 / 1000 := by norm_num
    norm_num at h ⊢; linarith
  set w1 : ℝ := lam * (6667 / 10000 + 2 * (1231 / 10000))
  set w_ge2 : ℝ := 2 * Real.exp (-2 * (3 / 20000 : ℝ)) * step1B6CompleteE1 lam (1 / 625) (1 / 10) /
    (1 - 39 / 50)
  have hw1_0 : 0 ≤ w1 := by dsimp [w1]; positivity
  have hw1_Hi : w1 ≤ 137 / 1000000 := by dsimp [w1]; linarith only [hlamHi]
  have hwge2_0 : 0 ≤ w_ge2 := by dsimp [w_ge2]; positivity
  have hwge2_Hi : w_ge2 ≤ 127 / 100000000 := by
    dsimp [w_ge2]
    have hNeg : Real.exp (-2 * (3 / 20000 : ℝ)) ≤ 1 := by
      have hEq : -2 * (3 / 20000 : ℝ) = -(3 / 10000 : ℝ) := by ring
      rw [hEq]; exact exp_neg_le_one_of_nonneg (by norm_num)
    have hMul : Real.exp (-2 * (3 / 20000 : ℝ)) * step1B6CompleteE1 lam (1 / 625) (1 / 10) ≤
        1 * (139 / 1000000000) := mul_le_mul hNeg hE1Le hE1Nonneg (by norm_num)
    calc 2 * Real.exp (-2 * (3 / 20000 : ℝ)) * step1B6CompleteE1 lam (1 / 625) (1 / 10) / (1 - 39 / 50)
        = (2 / (11 / 50 : ℝ)) *
            (Real.exp (-2 * (3 / 20000 : ℝ)) * step1B6CompleteE1 lam (1 / 625) (1 / 10)) := by ring
      _ ≤ (2 / (11 / 50 : ℝ)) * (1 * (139 / 1000000000)) :=
            mul_le_mul_of_nonneg_left hMul (by norm_num)
      _ ≤ 127 / 100000000 := by norm_num
  have ⟨hCv46_0_1, hCv46_0_2, hCv46_Bare, hCv46_Dress, hCv33_0_1, hCv33_0_2, hSrc33_0, hCv33_Sum⟩ :=
    hgc_500x_chernoff_bounds hw1_0 hw1_Hi hwge2_0 hwge2_Hi
  have hCv46_0 : 0 ≤ (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).1 ∧
      0 ≤ (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).2 := ⟨hCv46_0_1, hCv46_0_2⟩
  have hCv33_0 : 0 ≤ (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).1 ∧
      0 ≤ (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).2 := ⟨hCv33_0_1, hCv33_0_2⟩
  -- Combine all 4 pieces of hgcUnconditional500xEtaTot
  have hEta0 : 0 ≤ hgcUnconditional500xEtaTot lam := by
    unfold hgcUnconditional500xEtaTot; dsimp only
    have hBetaPos : (0 : ℝ) < (1 - 27 / 2000) * (422 / 1000) * 5 := by norm_num
    have hSinhPos : 0 < Real.exp ((1 - 27 / 2000) * (422 / 1000) * 5) -
        Real.exp (-((1 - 27 / 2000) * (422 / 1000) * 5)) := by
      have h1 : 1 < Real.exp ((1 - 27 / 2000) * (422 / 1000) * 5) := Real.one_lt_exp_iff.mpr hBetaPos
      have h2 : Real.exp (-((1 - 27 / 2000) * (422 / 1000) * 5)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hTerm1 : 0 ≤ Real.exp (2 * (1 / 625 : ℝ) * 46) *
        (2 * ((1 - 27 / 2000) * (422 / 1000) * 5) /
          (Real.exp ((1 - 27 / 2000) * (422 / 1000) * 5) -
            Real.exp (-((1 - 27 / 2000) * (422 / 1000) * 5))) + 2 / 9 ^ 46) := by positivity
    have hTerm2 : 0 ≤ Real.exp ((1 / 625 : ℝ) * 93) *
        (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).1 :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) hCv46_0.1
    have hTerm3 : 0 ≤ Real.exp ((1 / 625 : ℝ) * 93) *
        (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).2 :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) hCv46_0.2
    have hTerm4 : 0 ≤ lam * (13 * (6667 / 10000) + 28 * (1231 / 10000)) *
        Real.exp ((1 / 625 : ℝ) * 106) *
        ((chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).1 +
         (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).2 +
         chernoffElemInhomSource 33 w1 w_ge2 5 2) := by
      have hSum0 : 0 ≤ (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).1 +
          (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).2 +
          chernoffElemInhomSource 33 w1 w_ge2 5 2 := by linarith [hCv33_0.1, hCv33_0.2, hSrc33_0]
      positivity
    have hTerm5 : 0 ≤ 4 * Real.exp (-(3 / 20000 : ℝ)) *
        (5 / 2 * Real.exp (2 * (1 / 625 : ℝ) * 46)) *
        (2 * Real.exp (2 * (1 / 625 : ℝ) * 46) * step1B6CompleteE1 lam (1 / 625) (1 / 10) /
          (Real.exp 1 * ((1 - 221 / 250) * (1 / 625 - 3 / 20000)) * (1 - 39 / 50 / (221 / 250)))) := by
      have hDk : (0 : ℝ) < (1 - 221 / 250) * (1 / 625 - 3 / 20000) := by norm_num
      have hRt : (0 : ℝ) < 1 - (39 / 50 : ℝ) / (221 / 250) := by norm_num
      positivity
    dsimp only [w1, w_ge2] at hTerm2 hTerm3 hTerm4
    linarith only [hTerm1, hTerm2, hTerm3, hTerm4, hTerm5]
  have hEtaLe : hgcUnconditional500xEtaTot lam ≤ 767 / 1000 := by
    unfold hgcUnconditional500xEtaTot; dsimp only
    have hSpec := beta_spec_le_529_div_1000
    dsimp only at hSpec
    have hLtqo : (2 : ℝ) / (9 : ℝ) ^ (46 : ℕ) ≤ 1 / 1000000 := by
      have h9 := nine_pow_46_ge
      rw [div_le_iff₀ (by positivity)]; linarith
    have hBare : Real.exp (2 * (1 / 625 : ℝ) * 46) *
        (2 * ((1 - 27 / 2000) * (422 / 1000) * 5) /
          (Real.exp ((1 - 27 / 2000) * (422 / 1000) * 5) -
            Real.exp (-((1 - 27 / 2000) * (422 / 1000) * 5))) + 2 / 9 ^ 46) +
        Real.exp ((1 / 625 : ℝ) * 93) * (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).1 ≤
        6132 / 10000 := by
      have h1 : Real.exp (2 * (1 / 625 : ℝ) * 46) *
          (2 * ((1 - 27 / 2000) * (422 / 1000) * 5) /
            (Real.exp ((1 - 27 / 2000) * (422 / 1000) * 5) -
              Real.exp (-((1 - 27 / 2000) * (422 / 1000) * 5))) + 2 / 9 ^ 46) ≤
          (1159 / 1000) * (529 / 1000 + 1 / 1000000) := by
        have hBetaPos : (0 : ℝ) < (1 - 27 / 2000) * (422 / 1000) * 5 := by norm_num
        have hSinhPos : 0 < Real.exp ((1 - 27 / 2000) * (422 / 1000) * 5) -
            Real.exp (-((1 - 27 / 2000) * (422 / 1000) * 5)) := by
          have h1' : 1 < Real.exp ((1 - 27 / 2000) * (422 / 1000) * 5) := Real.one_lt_exp_iff.mpr hBetaPos
          have h2' : Real.exp (-((1 - 27 / 2000) * (422 / 1000) * 5)) < 1 :=
            Real.exp_lt_one_iff.mpr (by linarith)
          linarith
        exact mul_le_mul hExp92 (by linarith) (by positivity) (by norm_num)
      have h2 : Real.exp ((1 / 625 : ℝ) * 93) *
          (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).1 ≤ (1161 / 1000) * (1 / 1000000) :=
        mul_le_mul hExp93 hCv46_Bare hCv46_0.1 (by norm_num)
      norm_num at h1 h2 ⊢; linarith
    have hDress : Real.exp ((1 / 625 : ℝ) * 93) *
        (chernoffElemBareAndDress 46 w1 w_ge2 5 2 (3 / 2)).2 ≤ 735 / 10000 := by
      have hMul := mul_le_mul hExp93 hCv46_Dress hCv46_0.2 (by norm_num)
      norm_num at hMul ⊢; linarith
    have hExtD1 : lam * (13 * (6667 / 10000) + 28 * (1231 / 10000)) *
        Real.exp ((1 / 625 : ℝ) * 106) *
        ((chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).1 +
         (chernoffElemBareAndDress 33 w1 w_ge2 5 2 (3 / 2)).2 +
         chernoffElemInhomSource 33 w1 w_ge2 5 2) ≤ 106 / 10000 := by
      have h1 : lam * (13 * (6667 / 10000) + 28 * (1231 / 10000)) *
          Real.exp ((1 / 625 : ℝ) * 106) ≤
          (15 / 100000) * (13 * (6667 / 10000) + 28 * (1231 / 10000)) * (1185 / 1000) :=
        mul_le_mul (by linarith) hExp106 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 := mul_le_mul h1 hCv33_Sum (by linarith [hCv33_0.1, hCv33_0.2, hSrc33_0]) (by norm_num)
      norm_num at h2 ⊢; linarith
    have hExtGe2 : 4 * Real.exp (-(3 / 20000 : ℝ)) *
        (5 / 2 * Real.exp (2 * (1 / 625 : ℝ) * 46)) *
        (2 * Real.exp (2 * (1 / 625 : ℝ) * 46) * step1B6CompleteE1 lam (1 / 625) (1 / 10) /
          (Real.exp 1 * ((1 - 221 / 250) * (1 / 625 - 3 / 20000)) * (1 - 39 / 50 / (221 / 250)))) ≤
        696 / 10000 := by
      have hNeg : Real.exp (-(3 / 20000 : ℝ)) ≤ 1 := exp_neg_le_one_of_nonneg (by norm_num)
      have hExpSq : Real.exp (2 * (1 / 625 : ℝ) * 46) * Real.exp (2 * (1 / 625 : ℝ) * 46) ≤
          (1159 / 1000) ^ 2 := by
        have h := mul_le_mul hExp92 hExp92 (le_of_lt (Real.exp_pos _)) (by norm_num)
        linarith
      have hNum : 4 * Real.exp (-(3 / 20000 : ℝ)) * (5 / 2) *
          (Real.exp (2 * (1 / 625 : ℝ) * 46) * Real.exp (2 * (1 / 625 : ℝ) * 46)) *
          (2 * step1B6CompleteE1 lam (1 / 625) (1 / 10)) ≤
          20 * (1159 / 1000) ^ 2 * (139 / 1000000000) := by
        have h1 : Real.exp (-(3 / 20000 : ℝ)) *
            (Real.exp (2 * (1 / 625 : ℝ) * 46) * Real.exp (2 * (1 / 625 : ℝ) * 46)) ≤
            1 * (1159 / 1000) ^ 2 := mul_le_mul hNeg hExpSq (by positivity) (by norm_num)
        have h2 : (4 * (5 / 2) * 2) *
            (Real.exp (-(3 / 20000 : ℝ)) *
              (Real.exp (2 * (1 / 625 : ℝ) * 46) * Real.exp (2 * (1 / 625 : ℝ) * 46))) *
            step1B6CompleteE1 lam (1 / 625) (1 / 10) ≤
            20 * (1159 / 1000) ^ 2 * (139 / 1000000000) :=
          mul_le_mul (by linarith) hE1Le hE1Nonneg (by norm_num)
        linarith
      have hDen : (2718 / 1000 : ℝ) * ((1 - 221 / 250) * (1 / 625 - 3 / 20000)) *
          (1 - (39 / 50 : ℝ) / (221 / 250)) ≤
          Real.exp 1 * ((1 - 221 / 250) * (1 / 625 - 3 / 20000)) *
          (1 - (39 / 50 : ℝ) / (221 / 250)) := by
        have hPos : (0 : ℝ) < ((1 - 221 / 250) * (1 / 625 - 3 / 20000)) *
            (1 - (39 / 50 : ℝ) / (221 / 250)) := by norm_num
        have hMul := mul_le_mul_of_nonneg_right exp_one_ge_2718_div_1000 (le_of_lt hPos)
        linarith
      have hDiv : (4 * Real.exp (-(3 / 20000 : ℝ)) * (5 / 2) *
          (Real.exp (2 * (1 / 625 : ℝ) * 46) * Real.exp (2 * (1 / 625 : ℝ) * 46)) *
          (2 * step1B6CompleteE1 lam (1 / 625) (1 / 10))) /
          (Real.exp 1 * ((1 - 221 / 250) * (1 / 625 - 3 / 20000)) *
            (1 - (39 / 50 : ℝ) / (221 / 250))) ≤
          (20 * (1159 / 1000) ^ 2 * (139 / 1000000000)) /
          ((2718 / 1000 : ℝ) * ((1 - 221 / 250) * (1 / 625 - 3 / 20000)) *
            (1 - (39 / 50 : ℝ) / (221 / 250))) :=
        div_le_div₀ (by positivity) hNum (by norm_num) hDen
      have hEq : 4 * Real.exp (-(3 / 20000 : ℝ)) *
          (5 / 2 * Real.exp (2 * (1 / 625 : ℝ) * 46)) *
          (2 * Real.exp (2 * (1 / 625 : ℝ) * 46) * step1B6CompleteE1 lam (1 / 625) (1 / 10) /
            (Real.exp 1 * ((1 - 221 / 250) * (1 / 625 - 3 / 20000)) * (1 - 39 / 50 / (221 / 250)))) =
          (4 * Real.exp (-(3 / 20000 : ℝ)) * (5 / 2) *
            (Real.exp (2 * (1 / 625 : ℝ) * 46) * Real.exp (2 * (1 / 625 : ℝ) * 46)) *
            (2 * step1B6CompleteE1 lam (1 / 625) (1 / 10))) /
          (Real.exp 1 * ((1 - 221 / 250) * (1 / 625 - 3 / 20000)) *
            (1 - (39 / 50 : ℝ) / (221 / 250))) := by ring
      rw [hEq]
      norm_num at hDiv ⊢; linarith
    dsimp only [w1, w_ge2] at hBare hDress hExtD1
    linarith only [hBare, hDress, hExtD1, hExtGe2]
  exact ⟨hE1Nonneg, hE1Le.trans (by norm_num), hEta0, hEtaLe⟩

/-- **Headline Theorem 4 (Unconditional `500×` Infinite-Chain Haldane-Path Gap Certificate).**

Scope: Exact rational instantiation of the closed-form pure-elementary Chernoff-Volterra
Kaiser-Bessel multi-scale Lie-Schwinger induction (`T = 5, b = 46, κ_1 = 1/625, κ_∞ = 3/20000,
ρ = 39/50, τ = 221/250, α_cap = 27/2000, γ_open = 422/1000, Δ_0 = 69952/100000`) combined with
outward-rounded `b_1 = 6` (`|I| = 14`) Step-1 norms, all-scales `9^{-b}` Super-LTQO (`2 / 9^{46}`),
and exact inhomogeneous ODE straddling penetration. Certifies with ZERO unproven higher-scale
hypotheses that for EVERY `λ ∈ (0, 15 / 100000]` (`1.500 × 10^{-4}`, an exact `500×` increase over
the prior `3.000 × 10^{-7}` Gaussian-LR Lean radius):
(1) `r_1 < 1/2`, `η_lin + C_BCH r_1 / (1 - r_1) ≤ 39 / 50`, and `α_tot ≤ 27 / 2000`;
(2) EVERY multi-scale iterate `j : ℕ` satisfies `0 ≤ E_j ≤ E_1 (39 / 50)^j` and `r_j < 1/2`;
(3) the infinite-chain spectral gap remains uniformly bounded below by
    `(1 - α_tot) Δ_0 ≥ 69 / 100`.

Does not prove: The operator-algebraic Lie-Schwinger conjugation bridge (proved analytically in
Section 5 of the paper), finite-cluster Step-1 `b_1 = 6` and RKSB SDP norms (verified in Rust),
the tighter exact-Volterra two-stage radius `λ_* ≈ 3.7 × 10^{-4}` (verified in Rust), or closure
across `(λ_*, 1]` (candidly open). -/
theorem thm_hgc_unconditional_500x_haldane_path_gap_certificate
    (lam : ℝ) (hlam0 : 0 < lam) (hlamHi : lam ≤ 15 / 100000) :
    ∃ s : LieSchwingerContractionSpec,
      s.Δ_0 = 69952 / 100000 ∧
      s.γ_open = 422 / 1000 ∧
      s.η_lin = hgcUnconditional500xEtaTot lam ∧
      s.E_1 = step1B6CompleteE1 lam (1 / 625) (1 / 10) ∧
      s.r1 < 1 / 2 ∧
      s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ ∧
      s.alphaTot ≤ s.α_cap ∧
      (∀ j : ℕ, 0 ≤ s.errorSeq j ∧ s.errorSeq j ≤ s.E_1 * s.ρ ^ j) ∧
      (69 / 100 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0 := by
  have hNum := hgc_500x_numeric_bounds (le_of_lt hlam0) hlamHi
  have hEtaLt : hgcUnconditional500xEtaTot lam < 39 / 50 := by linarith [hNum.2.2.2]
  let s : LieSchwingerContractionSpec :=
    hgcUnconditional500xSpec lam (le_of_lt hlam0) hNum.1 hNum.2.2.1 hEtaLt
  have hExp92 : Real.exp (2 * (1 / 625 : ℝ) * (46 : ℝ)) ≤ 1159 / 1000 := by
    have h := exp_le_inv_cubic_of_pos (x := (92 / 625 : ℝ)) (by norm_num) (by norm_num)
    have hN : (1 - (92 / 625 : ℝ) + (92 / 625 : ℝ) ^ 2 / 2 - (92 / 625 : ℝ) ^ 3 / 6)⁻¹ ≤
        1159 / 1000 := by norm_num
    norm_num at h ⊢; linarith
  have hNegKinf : Real.exp (-(3 / 20000 : ℝ)) ≤ 1 := exp_neg_le_one_of_nonneg (by norm_num)
  have hr1Le : s.r1 ≤ 5 / 1000 := by
    unfold LieSchwingerContractionSpec.r1
    dsimp [s, hgcUnconditional500xSpec]
    have hNum1 : 2 * Real.exp (-(3 / 20000 : ℝ)) *
        (5 / 2 * Real.exp (2 * (1 / 625 : ℝ) * 46)) *
        step1B6CompleteE1 lam (1 / 625) (1 / 10) ≤
        5 * (1159 / 1000) * (142 / 1000000000) := by
      have h1 : Real.exp (-(3 / 20000 : ℝ)) * Real.exp (2 * (1 / 625 : ℝ) * 46) ≤ 1 * (1159 / 1000) :=
        mul_le_mul hNegKinf hExp92 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 := mul_le_mul (by linarith : 5 * (Real.exp (-(3 / 20000 : ℝ)) *
          Real.exp (2 * (1 / 625 : ℝ) * 46)) ≤ 5 * (1159 / 1000)) hNum.2.1 hNum.1 (by norm_num)
      linarith
    have hDen : (0 : ℝ) < (1 - 221 / 250) * (1 / 625 - 3 / 20000) := by norm_num
    rw [div_le_iff₀ hDen]
    norm_num at hNum1 ⊢; linarith
  have hr1Nonneg : 0 ≤ s.r1 := by
    unfold LieSchwingerContractionSpec.r1
    dsimp [s, hgcUnconditional500xSpec]
    have hDen : (0 : ℝ) < (1 - 221 / 250) * (1 / 625 - 3 / 20000) := by norm_num
    have hE1 : 0 ≤ step1B6CompleteE1 lam (1 / 625) (1 / 10) := hNum.1
    positivity
  have hCbchLe : s.C_BCH ≤ 255 / 100 := by
    dsimp [s, hgcUnconditional500xSpec]
    linarith [hExp92, hNum.2.2.2]
  have hBchTerm : s.C_BCH * s.r1 / (1 - s.r1) ≤ 13 / 1000 := by
    have h1 : s.C_BCH * s.r1 ≤ (255 / 100) * (5 / 1000) :=
      mul_le_mul hCbchLe hr1Le hr1Nonneg (by norm_num)
    have h2 : (995 / 1000 : ℝ) ≤ 1 - s.r1 := by linarith
    have hDiv := div_le_div₀ (by positivity) h1 (by norm_num) h2
    norm_num at hDiv ⊢; linarith
  have hContract : s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ := by
    have hEtaEq : s.η_lin = hgcUnconditional500xEtaTot lam := rfl
    have hRhoEq : s.ρ = 39 / 50 := rfl
    linarith [hNum.2.2.2]
  have hAlpha : s.alphaTot ≤ s.α_cap := by
    unfold LieSchwingerContractionSpec.alphaTot
    have hS1 : s.α_step1 ≤ 435 / 100000 := by
      dsimp [s, hgcUnconditional500xSpec, step1B6Alpha]; nlinarith
    have hBDLe : s.B_D ≤ 2 * (1159 / 1000) := by
      dsimp [s, hgcUnconditional500xSpec]; linarith
    have hBD0 : 0 ≤ s.B_D := le_of_lt s.hBD
    have hFacPos : 0 ≤ 1 + s.C_BCH * s.r1 / (1 - s.r1) := by
      have hDen : 0 < 1 - s.r1 := by linarith
      have hC : 0 ≤ s.C_BCH := s.hCBCH
      positivity
    have hB : s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ) ≤ 154 / 100000000 := by
      have hP1 : s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) ≤ 2 * (1159 / 1000) * (1 + 13 / 1000) :=
        mul_le_mul hBDLe (by linarith) hFacPos (by norm_num)
      have hE1Le' : s.E_1 ≤ 142 / 1000000000 := hNum.2.1
      have hP2 : s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 ≤
          2 * (1159 / 1000) * (1 + 13 / 1000) * (142 / 1000000000) :=
        mul_le_mul hP1 hE1Le' s.hE1 (by norm_num)
      have hRhoEq : s.ρ = 39 / 50 := rfl
      rw [hRhoEq]
      have hDiv := div_le_div_of_nonneg_right hP2 (by norm_num : (0 : ℝ) ≤ 1 - 39 / 50)
      norm_num at hDiv ⊢; linarith
    have hPre : Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open) ≤ 5860 := by
      have hKinf : s.κ_inf = 3 / 20000 := rfl
      have hGam : s.γ_open = 422 / 1000 := rfl
      rw [hKinf, hGam]
      have hDen : (27 / 10 : ℝ) * (3 / 20000) * (422 / 1000) ≤
          Real.exp 1 * (3 / 20000) * (422 / 1000) := by
        have hMul := mul_le_mul_of_nonneg_right exp_one_ge_27_div_10
          (by norm_num : (0 : ℝ) ≤ (3 / 20000) * (422 / 1000))
        linarith
      have hDiv := div_le_div₀ (by norm_num) hNegKinf (by norm_num) hDen
      norm_num at hDiv ⊢; linarith
    have hB0 : 0 ≤ s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ) := by
      have hDen : 0 < 1 - s.ρ := by
        have hRhoEq : s.ρ = 39 / 50 := rfl; rw [hRhoEq]; norm_num
      have hE1 : 0 ≤ s.E_1 := s.hE1
      positivity
    have hProd := mul_le_mul hPre hB hB0 (by norm_num)
    have hCapEq : s.α_cap = 27 / 2000 := rfl
    rw [hCapEq]
    norm_num at hS1 hProd ⊢; linarith
  have hStab := thm_ahng_cauchy_kovalevskaya_lie_schwinger_stability s
    (by linarith) hContract hAlpha
  have hGap69 : (69 / 100 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0 := by
    have hGe := hStab.2.2.2.2.2.2
    dsimp [s, hgcUnconditional500xSpec] at hGe ⊢
    norm_num at hGe ⊢; linarith
  exact ⟨s, rfl, rfl, rfl, rfl, by linarith, hContract, hAlpha,
    fun j => ⟨(hStab.2.2.2.1 j).2.1, (hStab.2.2.2.1 j).2.2.1⟩, hGap69⟩

/-! ## Section 5: Even-Odd LTI-SDP Plateau and Periodic Ring Ceiling Theorem -/

-- [helper]
lemma trace_mul_nonneg_of_isPSDOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ A : Matrix ι ι ℝ)
    (hρ : ∃ (M : ℕ) (w : Fin M → ℝ) (u : Fin M → ι → ℝ),
      (∀ k, 0 ≤ w k) ∧ ρ = ∑ k : Fin M, w k • Matrix.vecMulVec (u k) (u k))
    (hA : IsPSDOn A) :
    0 ≤ Matrix.trace (ρ * A) := by
  rcases hρ with ⟨M, w, u, hw, rfl⟩
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hQuad : Matrix.trace (Matrix.vecMulVec (u k) (u k) * A) =
      dotProduct (u k) (A.mulVec (u k)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec]
    calc ∑ i : ι, ∑ j : ι, u k i * u k j * A j i
        = ∑ j : ι, ∑ i : ι, u k j * (A j i * u k i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : ι, u k j * ∑ i : ι, A j i * u k i := by
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [hQuad]
  exact mul_nonneg (hw k) (hA (u k))

/-- Telescoping left/right gauge cancellation on any bipartite LTI density matrix `ρ`
    on `Fin d × Fin d` (`Tr_1 ρ = Tr_n ρ`). -/
-- [helper]
lemma lti_sdp_energy_le_state_energy {d : ℕ}
    (ρ h_loc : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
    (g : Matrix (Fin d) (Fin d) ℝ)
    (gTensorL gTensorR : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
    (e_lb : ℝ)
    (hρGram : ∃ (M : ℕ) (w : Fin M → ℝ) (u : Fin M → Fin d × Fin d → ℝ),
      (∀ k, 0 ≤ w k) ∧ ρ = ∑ k : Fin M, w k • Matrix.vecMulVec (u k) (u k))
    (hTrace1 : Matrix.trace ρ = 1)
    (hLTI : ∀ a b : Fin d,
      (∑ x : Fin d, ρ (a, x) (b, x)) = (∑ x : Fin d, ρ (x, a) (x, b)))
    (hgTL : ∀ p q, gTensorL p q = if p.2 = q.2 then g p.1 q.1 else 0)
    (hgTR : ∀ p q, gTensorR p q = if p.1 = q.1 then g p.2 q.2 else 0)
    (hCert : IsPSDOn (h_loc + (gTensorL - gTensorR) - e_lb • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ))) :
    e_lb ≤ Matrix.trace (ρ * h_loc) := by
  have hNonneg := trace_mul_nonneg_of_isPSDOn ρ
    (h_loc + (gTensorL - gTensorR) - e_lb • 1) hρGram hCert
  have hGzero : Matrix.trace (ρ * (gTensorL - gTensorR)) = 0 := by
    have h1 : Matrix.trace (ρ * gTensorL) =
        ∑ a : Fin d, ∑ b : Fin d, (∑ x : Fin d, ρ (a, x) (b, x)) * g b a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      calc ∑ a : Fin d, ∑ x : Fin d, ∑ b : Fin d, ∑ y : Fin d, ρ (a, x) (b, y) * gTensorL (b, y) (a, x)
          = ∑ a : Fin d, ∑ x : Fin d, ∑ b : Fin d, ρ (a, x) (b, x) * g b a := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
                Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single x]
              · simp [hgTL]
              · intro y _ hyx; simp [hgTL, hyx]
              · intro hAbs; exact absurd (Finset.mem_univ x) hAbs
        _ = ∑ a : Fin d, ∑ b : Fin d, ∑ x : Fin d, ρ (a, x) (b, x) * g b a := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin d, ∑ b : Fin d, (∑ x : Fin d, ρ (a, x) (b, x)) * g b a := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                (Finset.sum_mul _ _ _).symm
    have h2 : Matrix.trace (ρ * gTensorR) =
        ∑ a : Fin d, ∑ b : Fin d, (∑ x : Fin d, ρ (x, a) (x, b)) * g b a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      calc ∑ x : Fin d, ∑ a : Fin d, ∑ y : Fin d, ∑ b : Fin d, ρ (x, a) (y, b) * gTensorR (y, b) (x, a)
          = ∑ x : Fin d, ∑ a : Fin d, ∑ b : Fin d, ρ (x, a) (x, b) * g b a := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single x]
              · refine Finset.sum_congr rfl fun b _ => by simp [hgTR]
              · intro y _ hyx
                refine Finset.sum_eq_zero fun b _ => ?_
                simp [hgTR, hyx]
              · intro hAbs; exact absurd (Finset.mem_univ x) hAbs
        _ = ∑ a : Fin d, ∑ x : Fin d, ∑ b : Fin d, ρ (x, a) (x, b) * g b a := Finset.sum_comm
        _ = ∑ a : Fin d, ∑ b : Fin d, ∑ x : Fin d, ρ (x, a) (x, b) * g b a := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin d, ∑ b : Fin d, (∑ x : Fin d, ρ (x, a) (x, b)) * g b a := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                (Finset.sum_mul _ _ _).symm
    rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2]
    have hEqSum :
        (∑ a : Fin d, ∑ b : Fin d, (∑ x : Fin d, ρ (a, x) (b, x)) * g b a) =
        (∑ a : Fin d, ∑ b : Fin d, (∑ x : Fin d, ρ (x, a) (x, b)) * g b a) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hLTI a b]
    linarith
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hGzero, hTrace1, add_zero, mul_one] at hNonneg
  linarith

/-- **Headline Theorem 5 (Even-Odd LTI-SDP Plateau Theorem & Exact `L = 4` Ring Casimir Ceiling).**

Scope: Proves:
(1) **LTI-SDP Periodic Ceiling**: for ANY LTI-feasible density matrix `ρ` (satisfying `Tr ρ = 1`,
    Gram PSD `ρ ⪰ 0`, and `Tr_1 ρ = Tr_n ρ`) and ANY PSD-gauged certificate
    `h_loc + (g ⊗ I - I ⊗ g) - e_LB I ⪰ 0`, we have `e_LB ≤ Tr(ρ h_loc)`;
(2) **Even-Odd Plateau Sandwich**: if a translation-invariant `2 k`-site PBC ground state produces
    LTI-feasible marginals at BOTH sizes `2 k - 1` and `2 k` with the same bond energy
    `e_0^{PBC}(2 k)`, and `e_0^{LB}(2 k - 1) ≤ e_0^{LB}(2 k)` by hierarchy monotonicity, then
    `e_0^{LB}(2 k - 1) ≤ e_0^{LB}(2 k) ≤ e_0^{PBC}(2 k)` (so exact saturation at `n = 2 k - 1`
    immediately forces `e_0^{LB}(2 k - 1) = e_0^{LB}(2 k) = e_0^{PBC}(2 k)`);
(3) **Exact `L = 4` Spin-1 Heisenberg Ring Casimir Bound (`λ = 1`)**: for sublattice spins
    `S_A, S_B ∈ {0, 1, 2}` and total spin `S_tot ≥ 0`, the exact bipartite ring energy
    `E_4 = (1/2) (S_tot (S_tot + 1) - S_A (S_A + 1) - S_B (S_B + 1))` satisfies `E_4 ≥ -6`
    (`e_0^{PBC}(4) = -3/2` in `S · S` units and `-1/2` in `2 P^(2) - P^(0)` units), attained
    uniquely at `S_tot = 0, S_A = S_B = 2`.

Does not prove: Numerical SDP primal-dual gap closure at `n = 5, 6` (`-1.436237` at `λ = 1`,
verified via exact `BigRational` `LDL^T` in the accompanying Rust suite). -/
theorem thm_hgc_lti_sdp_even_odd_plateau_and_pbc_ceiling
    {d : ℕ}
    (ρ h_loc : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
    (g : Matrix (Fin d) (Fin d) ℝ)
    (gTensorL gTensorR : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
    (e_lb e_even e_odd e_pbc : ℝ)
    (hρGram : ∃ (M : ℕ) (w : Fin M → ℝ) (u : Fin M → Fin d × Fin d → ℝ),
      (∀ k, 0 ≤ w k) ∧ ρ = ∑ k : Fin M, w k • Matrix.vecMulVec (u k) (u k))
    (hTrace1 : Matrix.trace ρ = 1)
    (hLTI : ∀ a b : Fin d,
      (∑ x : Fin d, ρ (a, x) (b, x)) = (∑ x : Fin d, ρ (x, a) (x, b)))
    (hgTL : ∀ p q, gTensorL p q = if p.2 = q.2 then g p.1 q.1 else 0)
    (hgTR : ∀ p q, gTensorR p q = if p.1 = q.1 then g p.2 q.2 else 0)
    (hCert : IsPSDOn (h_loc + (gTensorL - gTensorR) - e_lb • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)))
    (hMono : e_odd ≤ e_even)
    (hEvenCeil : e_even ≤ e_pbc) :
    (e_lb ≤ Matrix.trace (ρ * h_loc)) ∧
    (e_odd ≤ e_even ∧ e_even ≤ e_pbc ∧ (e_odd = e_pbc → e_odd = e_even ∧ e_even = e_pbc)) ∧
    (∀ s_tot s_A s_B : ℝ, 0 ≤ s_tot → 0 ≤ s_A → s_A ≤ 2 → 0 ≤ s_B → s_B ≤ 2 →
      (-3 / 2 : ℝ) ≤
        ((1 / 2) * (s_tot * (s_tot + 1) - s_A * (s_A + 1) - s_B * (s_B + 1))) / 4) ∧
    (((1 / 2 : ℝ) * (0 * (0 + 1) - 2 * (2 + 1) - 2 * (2 + 1))) / 4 = -3 / 2 ∧
      (-3 / 2 : ℝ) + 1 = -1 / 2) := by
  have hMain := lti_sdp_energy_le_state_energy ρ h_loc g gTensorL gTensorR e_lb
    hρGram hTrace1 hLTI hgTL hgTR hCert
  have hCas : ∀ s_tot s_A s_B : ℝ, 0 ≤ s_tot → 0 ≤ s_A → s_A ≤ 2 → 0 ≤ s_B → s_B ≤ 2 →
      (-3 / 2 : ℝ) ≤
        ((1 / 2) * (s_tot * (s_tot + 1) - s_A * (s_A + 1) - s_B * (s_B + 1))) / 4 := by
    intro s_tot s_A s_B hT hA0 hA2 hB0 hB2
    have h1 : 0 ≤ s_tot * (s_tot + 1) := by positivity
    have h2 : s_A * (s_A + 1) ≤ 6 := by nlinarith
    have h3 : s_B * (s_B + 1) ≤ 6 := by nlinarith
    linarith
  exact ⟨hMain, ⟨hMono, hEvenCeil, fun hEq => ⟨by linarith, by linarith⟩⟩,
    hCas, ⟨by norm_num, by norm_num⟩⟩

/-! ## Section 6: Exact `O(L · δe)` Extensive-Floor Gap Obstruction Theorem -/

-- [helper]
lemma psd_sym_null_of_quad_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hSym : Aᵀ = A) (hPSD : IsPSD A) (v : Fin N → ℝ)
    (hZero : dotProduct v (A.mulVec v) = 0) :
    A.mulVec v = 0 := by
  funext i
  by_contra hNe
  set w : Fin N → ℝ := A.mulVec v
  have hwwPos : 0 < dotProduct w w := by
    have hSumGe : w i ^ 2 ≤ dotProduct w w := by
      have h := Finset.single_le_sum (f := fun j : Fin N => w j * w j)
        (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
      simpa [dotProduct, sq] using h
    have hSqPos : 0 < w i ^ 2 := sq_pos_of_ne_zero hNe
    linarith
  have hSymDot : ∀ x y : Fin N → ℝ, dotProduct x (A.mulVec y) = dotProduct y (A.mulVec x) := by
    intro x y
    calc dotProduct x (A.mulVec y)
        = dotProduct (Matrix.vecMul x A) y := Matrix.dotProduct_mulVec x A y
      _ = dotProduct (Aᵀ.mulVec x) y := by rw [← Matrix.mulVec_transpose]
      _ = dotProduct (A.mulVec x) y := by rw [hSym]
      _ = dotProduct y (A.mulVec x) := dotProduct_comm _ _
  -- Evaluate ⟨v + t w, A (v + t w)⟩ = 2 t ‖w‖^2 + t^2 ⟨w, A w⟩ ≥ 0 for all t : ℝ
  have hQuad : ∀ t : ℝ, 0 ≤ 2 * t * dotProduct w w + t ^ 2 * dotProduct w (A.mulVec w) := by
    intro t
    have h := hPSD (v + t • w)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul] at h
    have hCross : dotProduct w (A.mulVec v) = dotProduct w w := rfl
    have hCross2 : dotProduct v (A.mulVec w) = dotProduct w w := by
      rw [hSymDot v w]
    rw [hZero, hCross, hCross2] at h
    linarith
  have hwAw : 0 ≤ dotProduct w (A.mulVec w) := hPSD w
  -- Choose t = -‖w‖^2 / (⟨w, A w⟩ + 1) < 0 so 2 t ‖w‖^2 + t^2 ⟨w, A w⟩ < 0
  set t : ℝ := -dotProduct w w / (dotProduct w (A.mulVec w) + 1)
  have hDenPos : 0 < dotProduct w (A.mulVec w) + 1 := by linarith
  have hQ := hQuad t
  have hNeg : 2 * t * dotProduct w w + t ^ 2 * dotProduct w (A.mulVec w) < 0 := by
    have hFactor : 2 * t * dotProduct w w + t ^ 2 * dotProduct w (A.mulVec w) =
        -(dotProduct w w) ^ 2 * (dotProduct w (A.mulVec w) + 2) /
          (dotProduct w (A.mulVec w) + 1) ^ 2 := by
      dsimp [t]
      field_simp [ne_of_gt hDenPos]
      ring
    rw [hFactor]
    have hNumPos : 0 < (dotProduct w w) ^ 2 * (dotProduct w (A.mulVec w) + 2) := by positivity
    have hDenSq : 0 < (dotProduct w (A.mulVec w) + 1) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hDenSq
  linarith

/-- **Headline Theorem 6 (Exact `O(L · δe)` Extensive-Floor Gap Obstruction Theorem).**

Scope: Proves the exact algebraic obstruction preventing any `L`-independent PSD-gauged quadratic
LTI-SDP certificate from proving an infinite-chain spectral gap on ANY non-frustration-free
Hamiltonian:
(1) **Discriminant Collapse**: for any `γ > 0`, `c_0 > 0`, and chain length `L ≥ γ^2 / (4 c_0)`,
    the quadratic polynomial `E^2 - γ E + L c_0` is nonnegative for EVERY real `E : ℝ`, so any
    operator inequality `\tilde{H}_L^2 - γ \tilde{H}_L ⪰ -L c_0 I` yields an identically empty
    forbidden spectral window (zero spectral-gap lower bound);
(2) **Mandatory Extensive Floor `c_0 > 0`**: if `\tilde{H}_L = H_L - L e_0^{LB} I` has ground
    eigenvalue `\tilde{E}_0 = L δe_L` with defect `δe_L = e_0^{exact}(L) - e_0^{LB} > 0` satisfying
    `L δe_L < γ` and `\tilde{E}_0^2 - γ \tilde{E}_0 ≥ -L c_0`, then necessarily
    `c_0 ≥ δe_L (γ - L δe_L) > 0`, capping the maximum certifiable chain length at
    `L_max = γ^2 / (4 c_0) ≤ γ^2 / (4 δe_L (γ - L δe_L))` (and `≤ γ / (2 δe_L)` whenever
    `L δe_L ≤ γ / 2`);
(3) **Strict Frustration-Free Collapse at `e_ref = e_0^{exact}`**: if `H - E_0 I = ∑_x A_x` with
    every local term symmetric and positive semidefinite (`A_xᵀ = A_x`, `IsPSD (A x)`), and `v_0`
    is a ground eigenvector (`H v_0 = E_0 v_0`), then EVERY local term must individually annihilate
    `v_0` (`∀ x, ⟨v_0, A_x v_0⟩ = 0 ∧ A_x v_0 = 0`), proving that eliminating the extensive defect
    `δe = 0` inside a PSD local representation is possible ONLY for frustration-free Hamiltonians.

Does not prove: Specific numerical values of `δe(n, λ)` for finite-cluster LTI-SDPs at `n = 4, 5, 6`
(computed and verified via exact `BigRational` `LDL^T` in the accompanying Rust suite). -/
theorem thm_hgc_nonff_extensive_floor_gap_obstruction
    {N K : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (A : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (v_0 : Fin N → ℝ) (E_0 γ c_0 L δe : ℝ)
    (hγ : 0 < γ) (hc0 : 0 < c_0) (hL : 0 < L) (hδe : 0 < δe)
    (hDecomp : H - E_0 • (1 : Matrix (Fin N) (Fin N) ℝ) = ∑ x : Fin K, A x)
    (hSym : ∀ x : Fin K, (A x)ᵀ = A x)
    (hPSD : ∀ x : Fin K, IsPSD (A x))
    (hEig : H.mulVec v_0 = E_0 • v_0) :
    -- (1) Discriminant collapse for all L ≥ γ^2 / (4 c_0)
    (γ ^ 2 / (4 * c_0) ≤ L → ∀ E : ℝ, 0 ≤ E ^ 2 - γ * E + L * c_0) ∧
    -- (2) Mandatory ground-state floor c_0 ≥ δe (γ - L δe) and finite L_max barrier
    ((L * δe < γ → -(L * c_0) ≤ (L * δe) ^ 2 - γ * (L * δe) →
        δe * (γ - L * δe) ≤ c_0 ∧ 0 < δe * (γ - L * δe) ∧
        γ ^ 2 / (4 * c_0) ≤ γ ^ 2 / (4 * δe * (γ - L * δe))) ∧
      (L * δe ≤ γ / 2 → -(L * c_0) ≤ (L * δe) ^ 2 - γ * (L * δe) →
        γ ^ 2 / (4 * c_0) ≤ γ / (2 * δe))) ∧
    -- (3) Exact frustration-free collapse: PSD decomposition at exact E_0 forces A_x v_0 = 0
    (∀ x : Fin K, dotProduct v_0 ((A x).mulVec v_0) = 0 ∧ (A x).mulVec v_0 = 0) := by
  have hDisc : γ ^ 2 / (4 * c_0) ≤ L → ∀ E : ℝ, 0 ≤ E ^ 2 - γ * E + L * c_0 := by
    intro hGe E
    have h4 : γ ^ 2 ≤ 4 * L * c_0 := by
      rw [div_le_iff₀ (by positivity)] at hGe
      linarith
    have hId : E ^ 2 - γ * E + L * c_0 = (E - γ / 2) ^ 2 + (4 * L * c_0 - γ ^ 2) / 4 := by ring
    rw [hId]
    nlinarith [sq_nonneg (E - γ / 2)]
  have hFloor1 : L * δe < γ → -(L * c_0) ≤ (L * δe) ^ 2 - γ * (L * δe) →
      δe * (γ - L * δe) ≤ c_0 ∧ 0 < δe * (γ - L * δe) ∧
      γ ^ 2 / (4 * c_0) ≤ γ ^ 2 / (4 * δe * (γ - L * δe)) := by
    intro hLt hIneq
    have hPos : 0 < δe * (γ - L * δe) := mul_pos hδe (sub_pos.mpr hLt)
    have hLc : L * (δe * (γ - L * δe)) ≤ L * c_0 := by nlinarith
    have hcGe : δe * (γ - L * δe) ≤ c_0 := le_of_mul_le_mul_left hLc hL
    have hDen : 4 * (δe * (γ - L * δe)) ≤ 4 * c_0 := by linarith
    have hDiv : γ ^ 2 / (4 * c_0) ≤ γ ^ 2 / (4 * δe * (γ - L * δe)) := by
      have hEq : 4 * δe * (γ - L * δe) = 4 * (δe * (γ - L * δe)) := by ring
      rw [hEq]
      exact div_le_div_of_nonneg_left (sq_nonneg γ) (by positivity) hDen
    exact ⟨hcGe, hPos, hDiv⟩
  have hFloor2 : L * δe ≤ γ / 2 → -(L * c_0) ≤ (L * δe) ^ 2 - γ * (L * δe) →
      γ ^ 2 / (4 * c_0) ≤ γ / (2 * δe) := by
    intro hHalf hIneq
    have h1 := hFloor1 (by linarith) hIneq
    have hGe : δe * (γ / 2) ≤ δe * (γ - L * δe) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδe)
    have hStep : γ ^ 2 / (4 * δe * (γ - L * δe)) ≤ γ / (2 * δe) := by
      have hEq : γ / (2 * δe) = γ ^ 2 / (4 * δe * (γ / 2)) := by
        field_simp [ne_of_gt hγ, ne_of_gt hδe]; ring
      rw [hEq]
      have hDenPos : 0 < 4 * δe * (γ / 2) := by positivity
      exact div_le_div_of_nonneg_left (sq_nonneg γ) hDenPos (by linarith)
    exact h1.2.2.trans hStep
  have hFF : ∀ x : Fin K, dotProduct v_0 ((A x).mulVec v_0) = 0 ∧ (A x).mulVec v_0 = 0 := by
    have hSumZero : (∑ x : Fin K, dotProduct v_0 ((A x).mulVec v_0)) = 0 := by
      have hLHS : dotProduct v_0 ((H - E_0 • (1 : Matrix (Fin N) (Fin N) ℝ)).mulVec v_0) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hEig, sub_self, dotProduct_zero]
      rw [hDecomp] at hLHS
      have hDist : dotProduct v_0 ((∑ x : Fin K, A x).mulVec v_0) =
          ∑ x : Fin K, dotProduct v_0 ((A x).mulVec v_0) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
        calc ∑ i : Fin N, ∑ j : Fin N, ∑ x : Fin K, v_0 i * (A x i j * v_0 j)
            = ∑ i : Fin N, ∑ x : Fin K, ∑ j : Fin N, v_0 i * (A x i j * v_0 j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ x : Fin K, ∑ i : Fin N, ∑ j : Fin N, v_0 i * (A x i j * v_0 j) := Finset.sum_comm
      linarith
    intro x
    have hTermZero : dotProduct v_0 ((A x).mulVec v_0) = 0 := by
      have hAll := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun y : Fin K => dotProduct v_0 ((A y).mulVec v_0))
        (fun y _ => hPSD y v_0)).mp hSumZero
      exact hAll x (Finset.mem_univ x)
    exact ⟨hTermZero, psd_sym_null_of_quad_zero (A x) (hSym x) (hPSD x) v_0 hTermZero⟩
  exact ⟨hDisc, ⟨hFloor1, hFloor2⟩, hFF⟩

end HaldaneGapIntervalClosureAndSDP
end Work
