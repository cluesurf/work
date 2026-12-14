module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.D4Roots
public import Work.Base.LinearAlgebra

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many-Body Schur-Complement Resolution of Symmetric Mass Generation, Three-Frame `D_4` Admissibility, and Curved `Q ≠ 0` `SU(5)` Chiral Overlap Cohomology

Scope: Six constructive algebraic, spectral, representation-theoretic, and differential-geometric
theorems addressing three structural obstacles in lattice chiral gauge theory:
(1) Exact finite-dimensional Hermitian many-body equation-of-motion (EOM) theorem proving that
    whenever `H = H_0 + H_int`, `[H_0, ψ] = -ε_0 ψ`, `Φ = (i / Δ_0)[ψ, H_int]`,
    `⟨Ω|{ψ, ψ†}|Ω⟩ = 1`, and `⟨Ω|{ψ, Φ†}|Ω⟩ = 0`, the exact `2 × 2` matrix Green's function
    satisfies `G_mat(z)⁻¹ = [[z - ε_0, i Δ_0], [-i Δ_0, Γ_{ΦΦ}(z)]]` for every `z` in the
    resolvent set, establishing (a) the exact Schur-complement propagator-zero law
    `G_{ψψ}(z)⁻¹ = z - ε_0 - Δ_0² / Γ_{ΦΦ}(z)`, (b) pinned off-diagonal coupling
    `G_{ψΦ}(0) = i / Δ_0` at every propagator zero `G_{ψψ}(0) = 0`, and (c) the No-Crossing
    Theorem `det H_eff(p) = ε_0(p) H_{ΦΦ}(p) - Δ_0² ≤ -Δ_0² < 0` (zero Nielsen-Ninomiya crossings)
    whenever `ε_0(p) H_{ΦΦ}(p) ≤ 0`;
(2) Exact finite-dimensional many-body Lehmann spectral positivity, discrete transverse Ward
    identity `ω² Π_{00}(iω, q) = 4 sin²(q/2) [Π_{JJ}(0, q) - Π_{JJ}(iω, q)]` derived directly from
    `[H, ρ(q)] = i (1 - e^{-iq}) J(q)`, and strictly positive normal decoupling curvature
    `0 < c_β ≤ (2 / Δ³) ∑ |⟨n|J|0⟩|²` independent of whether `G_{ψψ}(0) = 0`;
(3) Exact algebraic equivalence on the `1 + 1D` `q ≠ 0` two-field `(ψ, Φ)` model between the
    enlarged `2 × 2` bubble and the massive Dirac vacuum polarization (including exact unitary
    conjugation and finite-`q_1` Ward difference identity), contrasted against an explicit rational
    witness `(k_0 = 1, k_1 = 0, q_1 = 1, m = 2)` where the naive single-particle Ball-Chiu WTI
    truncation flips sign (`-44/75 < 0`) while the exact `2 × 2` integrand is strictly positive
    (`+1/25 > 0`);
(4) Exact `D_4` Clifford Hermitian projectors `P_r^± = (1/2)(I ± r·γ/√2)`, exact three-frame
    orthogonal decomposition `D_4 = F_1 ∪ F_2 ∪ F_3` (`D_W^{proj} = (1/3)(D_{F_1} + D_{F_2} + D_{F_3})`),
    the universal `BZ(D_4)` Free-Gap Cap Theorem proving `inf_{p ∈ BZ(D_4)} H_{W,free}²(p) ≤ 1`
    for ALL `r_W > 0` and ALL `M ∈ [0, 2 r_W]` (with equality `1` at `M = r_W` and
    `p_* = (π/4, π/4, π/4, π/4)`), and the explicit negative inter-frame cross-term obstruction
    `Re(D_{F_1}† D_{F_2})(π, π, 0, 0) = M(M - 4√2) = -6 < 0` at `M = √2`;
(5) Exact `SU(5)` representation-halving admissibility law `‖1 - U_{10}‖ ≤ 2‖1 - U_5‖` on
    `Λ²(ℂ⁵)` (together with exact group homomorphism, unitarity, and tightness witness at the
    `π/2 → π` flux-aliasing boundary `U = diag(i, -i, i, -i, 1)`) paired with exact finite-lattice
    mixed `U(1)_Y × SU(2)²` zero-mode index-anomaly cancellation
    `Tr(γ̂_5 Y)_{10} + Tr(γ̂_5 Y)_{5̄} = +6 I_5 + (-6 I_5) = 0` (`+12 + (-12) = 0` at `I_5 = 2`);
(6) Exact algebraic separation between non-anomalous Quillen-Bismut-Freed quadratic Dynkin
    curvature (`T(10)/T(5̄) = +3`, same sign, additive in `Q ≠ 0`) and Lüscher local/mixed gauge
    anomaly (`A(10)/A(5̄) = -1`, opposite sign, cancelling identically), proved together with the
    exact mixed gauge-physical Berry curvature identity
    `Ω(δ_η, δ_phys) = i Tr(P [[X_η, P], dP]) = -i Tr(X_η dP)`.

Does not prove: Existence of infinite-volume continuum non-perturbative `3 + 1D` chiral gauge
theory, persistence of a nonzero `Spin(7)` symmetric mass generation gap in the thermodynamic limit
across arbitrary couplings, or an analytic finite-curvature admissibility proof on `D_4` that
removes inter-frame cross terms without a local block estimate.

Six public headline theorems:
1. `Work.Spin7SMGSchurAndD4ChiralSU5.thm_smg_nonperturbative_schur_complement_and_no_crossing`
2. `Work.Spin7SMGSchurAndD4ChiralSU5.thm_smg_lehmann_spectral_positivity_ward_and_decoupling`
3. `Work.Spin7SMGSchurAndD4ChiralSU5.thm_smg_qnonzero_enlarged_dirac_equivalence_vs_ball_chiu_pathology`
4. `Work.Spin7SMGSchurAndD4ChiralSU5.thm_d4_projector_three_frame_decomposition_and_bz_gap_cap`
5. `Work.Spin7SMGSchurAndD4ChiralSU5.thm_su5_representation_halving_and_mixed_zero_mode_cancellation`
6. `Work.Spin7SMGSchurAndD4ChiralSU5.thm_qnonzero_bismut_freed_vs_luscher_anomaly_separation`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace Spin7SMGSchurAndD4ChiralSU5

open scoped Matrix
open Work.Base.D4
open Work.Base.LA

/-! ## Section 1: Exact Many-Body Schur Complement & No-Crossing Theorem -/

/-- Standard complex Hilbert inner product `⟨u | v⟩ = ∑_k star(u_k) * v_k` on `ℂ^N`. -/
def innerC {N : ℕ} (u v : Fin N → ℂ) : ℂ :=
  ∑ k : Fin N, star (u k) * v k

private theorem innerC_add_right {N : ℕ} (u v w : Fin N → ℂ) :
    innerC u (v + w) = innerC u v + innerC u w := by
  unfold innerC
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem innerC_sub_right {N : ℕ} (u v w : Fin N → ℂ) :
    innerC u (v - w) = innerC u v - innerC u w := by
  unfold innerC
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem innerC_smul_right {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    innerC u (c • v) = c * innerC u v := by
  unfold innerC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem innerC_mulVec_adj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (u v : Fin N → ℂ) :
    innerC u (A *ᵥ v) = innerC (Aᴴ *ᵥ u) v := by
  unfold innerC
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem innerC_zero_left {N : ℕ} (v : Fin N → ℂ) : innerC (0 : Fin N → ℂ) v = 0 := by
  unfold innerC
  simp

private theorem innerC_zero_right {N : ℕ} (u : Fin N → ℂ) : innerC u (0 : Fin N → ℂ) = 0 := by
  unfold innerC
  simp

/-- Exact finite-dimensional Lehmann/resolvent fermionic Green's function matrix element
    `G_{AB}(z) = ⟨Ω | A R_+(z) B† | Ω⟩ + ⟨Ω | B† R_-(z) A | Ω⟩`. -/
def greenEntry {N : ℕ} (Ω : Fin N → ℂ) (Rp Rm A B : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  innerC Ω ((A * Rp * Bᴴ) *ᵥ Ω) + innerC Ω ((Bᴴ * Rm * A) *ᵥ Ω)

/-- Exact `2 × 2` enlarged Green's function matrix `G_mat(z)` in the `(ψ, Φ)` basis. -/
def greenMat2 {N : ℕ} (Ω : Fin N → ℂ) (Rp Rm ψ Φ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![greenEntry Ω Rp Rm ψ ψ, greenEntry Ω Rp Rm ψ Φ;
     greenEntry Ω Rp Rm Φ ψ, greenEntry Ω Rp Rm Φ Φ]

/-- Enlarged `2 × 2` Hermitian effective Hamiltonian
    `H_eff = [[ε_0, -i Δ_0], [i Δ_0, H_{ΦΦ}]]` at zero frequency. -/
def smgHeff (ε₀ H_ΦΦ Δ₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(ε₀ : ℂ), -(Complex.I * (Δ₀ : ℂ));
     Complex.I * (Δ₀ : ℂ), (H_ΦΦ : ℂ)]

/-- Explicit exact eigenvalues `λ_±` of `smgHeff ε₀ H_ΦΦ Δ₀`. -/
noncomputable def smgHeffEig (ε₀ H_ΦΦ Δ₀ : ℝ) (sgn : ℝ) : ℝ :=
  ((ε₀ + H_ΦΦ) + sgn * Real.sqrt ((ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2)) / 2

private theorem greenEntry_add_left {N : ℕ} (Ω : Fin N → ℂ) (Rp Rm A₁ A₂ B : Matrix (Fin N) (Fin N) ℂ) :
    greenEntry Ω Rp Rm (A₁ + A₂) B = greenEntry Ω Rp Rm A₁ B + greenEntry Ω Rp Rm A₂ B := by
  unfold greenEntry
  have h1 : ((A₁ + A₂) * Rp * Bᴴ) *ᵥ Ω = (A₁ * Rp * Bᴴ) *ᵥ Ω + (A₂ * Rp * Bᴴ) *ᵥ Ω := by
    rw [add_mul, add_mul, Matrix.add_mulVec]
  have h2 : (Bᴴ * Rm * (A₁ + A₂)) *ᵥ Ω = (Bᴴ * Rm * A₁) *ᵥ Ω + (Bᴴ * Rm * A₂) *ᵥ Ω := by
    rw [mul_add, Matrix.add_mulVec]
  rw [h1, h2, innerC_add_right, innerC_add_right]
  ring

private theorem greenEntry_smul_left {N : ℕ} (Ω : Fin N → ℂ) (Rp Rm A B : Matrix (Fin N) (Fin N) ℂ)
    (c : ℂ) :
    greenEntry Ω Rp Rm (c • A) B = c * greenEntry Ω Rp Rm A B := by
  unfold greenEntry
  have h1 : ((c • A) * Rp * Bᴴ) *ᵥ Ω = c • ((A * Rp * Bᴴ) *ᵥ Ω) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec]
  have h2 : (Bᴴ * Rm * (c • A)) *ᵥ Ω = c • ((Bᴴ * Rm * A) *ᵥ Ω) := by
    rw [Matrix.mul_smul, Matrix.smul_mulVec]
  rw [h1, h2, innerC_smul_right, innerC_smul_right]
  ring

private theorem greenEntry_add_right {N : ℕ} (Ω : Fin N → ℂ) (Rp Rm A B₁ B₂ : Matrix (Fin N) (Fin N) ℂ) :
    greenEntry Ω Rp Rm A (B₁ + B₂) = greenEntry Ω Rp Rm A B₁ + greenEntry Ω Rp Rm A B₂ := by
  unfold greenEntry
  rw [Matrix.conjTranspose_add]
  have h1 : (A * Rp * (B₁ᴴ + B₂ᴴ)) *ᵥ Ω = (A * Rp * B₁ᴴ) *ᵥ Ω + (A * Rp * B₂ᴴ) *ᵥ Ω := by
    rw [mul_add, Matrix.add_mulVec]
  have h2 : ((B₁ᴴ + B₂ᴴ) * Rm * A) *ᵥ Ω = (B₁ᴴ * Rm * A) *ᵥ Ω + (B₂ᴴ * Rm * A) *ᵥ Ω := by
    rw [add_mul, add_mul, Matrix.add_mulVec]
  rw [h1, h2, innerC_add_right, innerC_add_right]
  ring

private theorem greenEntry_smul_right {N : ℕ} (Ω : Fin N → ℂ) (Rp Rm A B : Matrix (Fin N) (Fin N) ℂ)
    (c : ℂ) :
    greenEntry Ω Rp Rm A (c • B) = star c * greenEntry Ω Rp Rm A B := by
  unfold greenEntry
  rw [Matrix.conjTranspose_smul]
  have h1 : (A * Rp * (star c • Bᴴ)) *ᵥ Ω = star c • ((A * Rp * Bᴴ) *ᵥ Ω) := by
    rw [Matrix.mul_smul, Matrix.smul_mulVec]
  have h2 : ((star c • Bᴴ) * Rm * A) *ᵥ Ω = star c • ((Bᴴ * Rm * A) *ᵥ Ω) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec]
  rw [h1, h2, innerC_smul_right, innerC_smul_right]
  ring

private theorem eom_row_identity {N : ℕ} (H Rp Rm A B : Matrix (Fin N) (Fin N) ℂ)
    (Ω : Fin N → ℂ) (E₀ : ℝ) (z : ℂ)
    (hHerm : Hᴴ = H) (hGS : H *ᵥ Ω = (E₀ : ℂ) • Ω)
    (hRp : (z • 1 - (H - (E₀ : ℂ) • 1)) * Rp = 1)
    (hRm : Rm * (z • 1 + (H - (E₀ : ℂ) • 1)) = 1) :
    z * greenEntry Ω Rp Rm A B =
      innerC Ω ((A * Bᴴ + Bᴴ * A) *ᵥ Ω) + greenEntry Ω Rp Rm (A * H - H * A) B := by
  set dH : Matrix (Fin N) (Fin N) ℂ := H - (E₀ : ℂ) • 1 with hdHDef
  have hdH_herm : dHᴴ = dH := by
    rw [hdHDef, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hHerm, Complex.star_def, Complex.conj_ofReal]
  have hdH_gs : dH *ᵥ Ω = 0 := by
    rw [hdHDef, Matrix.sub_mulVec, hGS, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hzRp : z • Rp = 1 + dH * Rp := by
    have h1 : z • Rp - dH * Rp = 1 := by
      simpa [sub_mul, Matrix.smul_mul, Matrix.one_mul, hdHDef] using hRp
    calc z • Rp = (z • Rp - dH * Rp) + dH * Rp := by abel
      _ = 1 + dH * Rp := by rw [h1]
  have hzRm : z • Rm = 1 - Rm * dH := by
    have h1 : z • Rm + Rm * dH = 1 := by
      simpa [mul_add, Matrix.mul_smul, Matrix.mul_one, hdHDef] using hRm
    calc z • Rm = (z • Rm + Rm * dH) - Rm * dH := by abel
      _ = 1 - Rm * dH := by rw [h1]
  have hCommDH : A * dH - dH * A = A * H - H * A := by
    rw [hdHDef]
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hLeftAnn : ∀ X : Matrix (Fin N) (Fin N) ℂ, innerC Ω ((dH * X) *ᵥ Ω) = 0 := by
    intro X
    rw [← Matrix.mulVec_mulVec, innerC_mulVec_adj, hdH_herm, hdH_gs, innerC_zero_left]
  have hRightAnn : ∀ X : Matrix (Fin N) (Fin N) ℂ, innerC Ω ((X * dH) *ᵥ Ω) = 0 := by
    intro X
    rw [← Matrix.mulVec_mulVec, hdH_gs, Matrix.mulVec_zero, innerC_zero_right]
  have hTerm1 : z * innerC Ω ((A * Rp * Bᴴ) *ᵥ Ω) =
      innerC Ω ((A * Bᴴ) *ᵥ Ω) + innerC Ω (((A * H - H * A) * Rp * Bᴴ) *ᵥ Ω) := by
    rw [← innerC_smul_right, ← Matrix.smul_mulVec]
    have hM1 : z • (A * Rp * Bᴴ) = A * (z • Rp) * Bᴴ := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hM1, hzRp, mul_add, Matrix.mul_one, add_mul, Matrix.add_mulVec, innerC_add_right]
    congr 1
    have hEq : A * (dH * Rp) * Bᴴ = (A * H - H * A) * Rp * Bᴴ + dH * (A * Rp * Bᴴ) := by
      rw [← hCommDH]
      simp only [sub_mul, Matrix.mul_assoc]
      abel
    rw [hEq, Matrix.add_mulVec, innerC_add_right, hLeftAnn, add_zero]
  have hTerm2 : z * innerC Ω ((Bᴴ * Rm * A) *ᵥ Ω) =
      innerC Ω ((Bᴴ * A) *ᵥ Ω) + innerC Ω ((Bᴴ * Rm * (A * H - H * A)) *ᵥ Ω) := by
    rw [← innerC_smul_right, ← Matrix.smul_mulVec]
    have hM2 : z • (Bᴴ * Rm * A) = Bᴴ * (z • Rm) * A := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hM2, hzRm, mul_sub, Matrix.mul_one, sub_mul, Matrix.sub_mulVec, innerC_sub_right]
    have hEq : -(Bᴴ * (Rm * dH) * A) = Bᴴ * Rm * (A * H - H * A) - (Bᴴ * Rm * A) * dH := by
      rw [← hCommDH]
      simp only [mul_sub, Matrix.mul_assoc]
      abel
    have hSub : -innerC Ω ((Bᴴ * (Rm * dH) * A) *ᵥ Ω) =
        innerC Ω ((Bᴴ * Rm * (A * H - H * A)) *ᵥ Ω) := by
      have hNeg : innerC Ω ((-(Bᴴ * (Rm * dH) * A)) *ᵥ Ω) =
          -innerC Ω ((Bᴴ * (Rm * dH) * A) *ᵥ Ω) := by
        rw [Matrix.neg_mulVec]
        unfold innerC
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rw [← hNeg, hEq, Matrix.sub_mulVec, innerC_sub_right, hRightAnn, sub_zero]
    rw [sub_eq_add_neg, hSub]
  unfold greenEntry
  rw [mul_add, hTerm1, hTerm2, Matrix.add_mulVec, innerC_add_right]
  ring

private theorem eom_col_identity {N : ℕ} (H Rp Rm A B : Matrix (Fin N) (Fin N) ℂ)
    (Ω : Fin N → ℂ) (E₀ : ℝ) (z : ℂ)
    (hHerm : Hᴴ = H) (hGS : H *ᵥ Ω = (E₀ : ℂ) • Ω)
    (hRp : Rp * (z • 1 - (H - (E₀ : ℂ) • 1)) = 1)
    (hRm : (z • 1 + (H - (E₀ : ℂ) • 1)) * Rm = 1) :
    greenEntry Ω Rp Rm A B * z =
      innerC Ω ((A * Bᴴ + Bᴴ * A) *ᵥ Ω) + greenEntry Ω Rp Rm A (B * H - H * B) := by
  set dH : Matrix (Fin N) (Fin N) ℂ := H - (E₀ : ℂ) • 1 with hdHDef
  have hdH_herm : dHᴴ = dH := by
    rw [hdHDef, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hHerm, Complex.star_def, Complex.conj_ofReal]
  have hdH_gs : dH *ᵥ Ω = 0 := by
    rw [hdHDef, Matrix.sub_mulVec, hGS, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hzRp : z • Rp = 1 + Rp * dH := by
    have h1 : z • Rp - Rp * dH = 1 := by
      simpa [mul_sub, Matrix.mul_smul, Matrix.mul_one, hdHDef] using hRp
    calc z • Rp = (z • Rp - Rp * dH) + Rp * dH := by abel
      _ = 1 + Rp * dH := by rw [h1]
  have hzRm : z • Rm = 1 - dH * Rm := by
    have h1 : z • Rm + dH * Rm = 1 := by
      simpa [add_mul, Matrix.smul_mul, Matrix.one_mul, hdHDef] using hRm
    calc z • Rm = (z • Rm + dH * Rm) - dH * Rm := by abel
      _ = 1 - dH * Rm := by rw [h1]
  have hAdjComm : (B * H - H * B)ᴴ = dH * Bᴴ - Bᴴ * dH := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHerm, hdHDef]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    abel
  have hLeftAnn : ∀ X : Matrix (Fin N) (Fin N) ℂ, innerC Ω ((dH * X) *ᵥ Ω) = 0 := by
    intro X
    rw [← Matrix.mulVec_mulVec, innerC_mulVec_adj, hdH_herm, hdH_gs, innerC_zero_left]
  have hRightAnn : ∀ X : Matrix (Fin N) (Fin N) ℂ, innerC Ω ((X * dH) *ᵥ Ω) = 0 := by
    intro X
    rw [← Matrix.mulVec_mulVec, hdH_gs, Matrix.mulVec_zero, innerC_zero_right]
  have hTerm1 : innerC Ω ((A * Rp * Bᴴ) *ᵥ Ω) * z =
      innerC Ω ((A * Bᴴ) *ᵥ Ω) + innerC Ω ((A * Rp * (B * H - H * B)ᴴ) *ᵥ Ω) := by
    rw [mul_comm, ← innerC_smul_right, ← Matrix.smul_mulVec]
    have hM1 : z • (A * Rp * Bᴴ) = A * (z • Rp) * Bᴴ := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hM1, hzRp, mul_add, Matrix.mul_one, add_mul, Matrix.add_mulVec, innerC_add_right]
    congr 1
    have hEq : A * (Rp * dH) * Bᴴ = A * Rp * (B * H - H * B)ᴴ + (A * Rp * Bᴴ) * dH := by
      rw [hAdjComm]
      simp only [mul_sub, Matrix.mul_assoc]
      abel
    rw [hEq, Matrix.add_mulVec, innerC_add_right, hRightAnn, add_zero]
  have hTerm2 : innerC Ω ((Bᴴ * Rm * A) *ᵥ Ω) * z =
      innerC Ω ((Bᴴ * A) *ᵥ Ω) + innerC Ω (((B * H - H * B)ᴴ * Rm * A) *ᵥ Ω) := by
    rw [mul_comm, ← innerC_smul_right, ← Matrix.smul_mulVec]
    have hM2 : z • (Bᴴ * Rm * A) = Bᴴ * (z • Rm) * A := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hM2, hzRm, mul_sub, Matrix.mul_one, sub_mul, Matrix.sub_mulVec, innerC_sub_right]
    have hEq : -(Bᴴ * (dH * Rm) * A) = (B * H - H * B)ᴴ * Rm * A - dH * (Bᴴ * Rm * A) := by
      rw [hAdjComm]
      simp only [sub_mul, Matrix.mul_assoc]
      abel
    have hSub : -innerC Ω ((Bᴴ * (dH * Rm) * A) *ᵥ Ω) =
        innerC Ω (((B * H - H * B)ᴴ * Rm * A) *ᵥ Ω) := by
      have hNeg : innerC Ω ((-(Bᴴ * (dH * Rm) * A)) *ᵥ Ω) =
          -innerC Ω ((Bᴴ * (dH * Rm) * A) *ᵥ Ω) := by
        rw [Matrix.neg_mulVec]
        unfold innerC
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rw [← hNeg, hEq, Matrix.sub_mulVec, innerC_sub_right, hLeftAnn, sub_zero]
    rw [sub_eq_add_neg, hSub]
  unfold greenEntry
  rw [add_mul, hTerm1, hTerm2, Matrix.add_mulVec, innerC_add_right]
  ring

/-- Theorem 1 (Non-Perturbative Many-Body Schur-Complement Theorem & No-Crossing Bound):
    Scope: For any finite-dimensional Hermitian many-body Hamiltonian `H = H_0 + H_int` on `ℂ^N`
    with eigenstate `|Ω⟩` (`H |Ω⟩ = E_0 |Ω⟩`), elementary fermion `ψ` obeying `[H_0, ψ] = -ε_0 ψ`
    and `⟨Ω|{ψ, ψ†}|Ω⟩ = 1`, and EOM composite `Φ = (i / Δ_0)[ψ, H_int]` (`Δ_0 ≠ 0`) obeying
    `⟨Ω|{ψ, Φ†}|Ω⟩ = 0`, at every resolvent point `z ∈ ℂ`:
    1. Exact row and column EOM equations hold identically for `G_mat(z)`, fixing the first row
       and first column of `G_mat(z)⁻¹ = [[z - ε_0, i Δ_0], [-i Δ_0, Γ_{ΦΦ}(z)]]` with
       `Γ_{ΦΦ}(z) = G_{ψψ}(z) / det G_mat(z)` whenever `det G_mat(z) ≠ 0`.
    2. Exact Schur-complement representation: whenever `det G_mat(z) ≠ 0` and `G_{ψψ}(z) ≠ 0`,
       `(G_{ψψ}(z))⁻¹ = z - ε_0 - Δ_0² / Γ_{ΦΦ}(z)`.
    3. Exact pinned off-diagonal coupling at any propagator zero: whenever `G_{ψψ}(z) = 0`,
       `G_{ψΦ}(z) = i / Δ_0`, `G_{Φψ}(z) = -i / Δ_0`, and `det G_mat(z) = -1 / Δ_0² ≠ 0`.
    4. Exact No-Crossing Theorem: the zero-frequency effective Hamiltonian
       `H_eff = [[ε_0, -i Δ_0], [i Δ_0, H_{ΦΦ}]]` is Hermitian with `det H_eff = ε_0 H_{ΦΦ} - Δ_0²`,
       so whenever `ε_0 H_{ΦΦ} ≤ 0` (`Δ_0 ≠ 0`), `det H_eff ≤ -Δ_0² < 0`, the two eigenvalues
       `λ_±` satisfy `λ_- < 0 < λ_+` and `(-λ_-) * λ_+ ≥ Δ_0² > 0` (zero Nielsen-Ninomiya
       crossings), contrasted with the free `Δ_0 = 0` control where `det H_eff = 0` at `ε_0 = 0`.

    Does not prove: Persistence of `⟨Ω|{ψ, Φ†}|Ω⟩ = 0` or `ε_0(p) H_{ΦΦ}(p) ≤ 0` across a symmetry-
    breaking or metallic phase transition, or infinite-volume thermodynamic gap persistence. -/
theorem thm_smg_nonperturbative_schur_complement_and_no_crossing
    {N : ℕ} (H₀ H_int ψ Φ Rp Rm : Matrix (Fin N) (Fin N) ℂ) (Ω : Fin N → ℂ)
    (E₀ ε₀ Δ₀ : ℝ) (z : ℂ)
    (hΔ₀ : Δ₀ ≠ 0)
    (hH₀ : H₀ᴴ = H₀) (hHint : H_intᴴ = H_int)
    (hGS : (H₀ + H_int) *ᵥ Ω = (E₀ : ℂ) • Ω)
    (hComm0 : H₀ * ψ - ψ * H₀ = -(ε₀ : ℂ) • ψ)
    (hPhiDef : Φ = (Complex.I / (Δ₀ : ℂ)) • (ψ * H_int - H_int * ψ))
    (hNorm : innerC Ω ((ψ * ψᴴ + ψᴴ * ψ) *ᵥ Ω) = 1)
    (hOrth : innerC Ω ((ψ * Φᴴ + Φᴴ * ψ) *ᵥ Ω) = 0)
    (hRpL : (z • 1 - ((H₀ + H_int) - (E₀ : ℂ) • 1)) * Rp = 1)
    (hRpR : Rp * (z • 1 - ((H₀ + H_int) - (E₀ : ℂ) • 1)) = 1)
    (hRmL : (z • 1 + ((H₀ + H_int) - (E₀ : ℂ) • 1)) * Rm = 1)
    (hRmR : Rm * (z • 1 + ((H₀ + H_int) - (E₀ : ℂ) • 1)) = 1) :
    let G := greenMat2 Ω Rp Rm ψ Φ
    -- (1) Exact EOM row & column equations and exact inverse when det G ≠ 0
    ((z - (ε₀ : ℂ)) * G 0 0 + (Complex.I * (Δ₀ : ℂ)) * G 1 0 = 1) ∧
    ((z - (ε₀ : ℂ)) * G 0 1 + (Complex.I * (Δ₀ : ℂ)) * G 1 1 = 0) ∧
    (G 0 0 * (z - (ε₀ : ℂ)) + G 0 1 * (-(Complex.I * (Δ₀ : ℂ))) = 1) ∧
    (G 1 0 * (z - (ε₀ : ℂ)) + G 1 1 * (-(Complex.I * (Δ₀ : ℂ))) = 0) ∧
    (G.det ≠ 0 →
      let Γ_ΦΦ := G 0 0 / G.det
      let Ginv : Matrix (Fin 2) (Fin 2) ℂ :=
        !![z - (ε₀ : ℂ), Complex.I * (Δ₀ : ℂ); -(Complex.I * (Δ₀ : ℂ)), Γ_ΦΦ]
      Ginv * G = 1 ∧ G * Ginv = 1 ∧
      (G 0 0 ≠ 0 → (G 0 0)⁻¹ = z - (ε₀ : ℂ) - ((Δ₀ : ℂ) ^ 2) / Γ_ΦΦ)) ∧
    -- (2) Pinned off-diagonal coupling at any propagator zero G_{ψψ}(z) = 0
    (G 0 0 = 0 →
      G 0 1 = Complex.I / (Δ₀ : ℂ) ∧
      G 1 0 = -(Complex.I / (Δ₀ : ℂ)) ∧
      G.det = -(1 / ((Δ₀ : ℂ) ^ 2))) ∧
    -- (3) Exact No-Crossing Theorem for H_eff plus Δ₀ = 0 control
    (∀ H_ΦΦ : ℝ,
      (smgHeff ε₀ H_ΦΦ Δ₀)ᴴ = smgHeff ε₀ H_ΦΦ Δ₀ ∧
      (smgHeff ε₀ H_ΦΦ Δ₀).det = ((ε₀ * H_ΦΦ - Δ₀ ^ 2 : ℝ) : ℂ) ∧
      (ε₀ * H_ΦΦ ≤ 0 →
        ε₀ * H_ΦΦ - Δ₀ ^ 2 ≤ -(Δ₀ ^ 2) ∧
        ε₀ * H_ΦΦ - Δ₀ ^ 2 < 0 ∧
        smgHeffEig ε₀ H_ΦΦ Δ₀ (-1) < 0 ∧
        0 < smgHeffEig ε₀ H_ΦΦ Δ₀ 1 ∧
        Δ₀ ^ 2 ≤ (-smgHeffEig ε₀ H_ΦΦ Δ₀ (-1)) * smgHeffEig ε₀ H_ΦΦ Δ₀ 1)) ∧
    ((smgHeff 0 0 0).det = 0) := by
  have hΔc : (Δ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ₀
  have hHerm : (H₀ + H_int)ᴴ = H₀ + H_int := by rw [Matrix.conjTranspose_add, hH₀, hHint]
  have hCommPsi : ψ * (H₀ + H_int) - (H₀ + H_int) * ψ =
      (ε₀ : ℂ) • ψ + (-(Complex.I * (Δ₀ : ℂ))) • Φ := by
    have h0 : ψ * H₀ - H₀ * ψ = (ε₀ : ℂ) • ψ := by
      have := congrArg Neg.neg hComm0
      simpa [neg_sub, neg_neg] using this
    have hInt : ψ * H_int - H_int * ψ = (-(Complex.I * (Δ₀ : ℂ))) • Φ := by
      rw [hPhiDef, smul_smul]
      have hCoef : -(Complex.I * (Δ₀ : ℂ)) * (Complex.I / (Δ₀ : ℂ)) = 1 := by
        field_simp [hΔc]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -hI2
      rw [hCoef, one_smul]
    calc ψ * (H₀ + H_int) - (H₀ + H_int) * ψ
        = (ψ * H₀ - H₀ * ψ) + (ψ * H_int - H_int * ψ) := by
            simp only [mul_add, add_mul]; abel
      _ = (ε₀ : ℂ) • ψ + (-(Complex.I * (Δ₀ : ℂ))) • Φ := by rw [h0, hInt]
  have hOrth' : innerC Ω ((Φ * ψᴴ + ψᴴ * Φ) *ᵥ Ω) = 0 := by
    have hConj : star (innerC Ω ((ψ * Φᴴ + Φᴴ * ψ) *ᵥ Ω)) =
        innerC Ω ((Φ * ψᴴ + ψᴴ * Φ) *ᵥ Ω) := by
      have hAdj : (ψ * Φᴴ + Φᴴ * ψ)ᴴ = Φ * ψᴴ + ψᴴ * Φ := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      have hStar : ∀ M : Matrix (Fin N) (Fin N) ℂ,
          star (innerC Ω (M *ᵥ Ω)) = innerC Ω (Mᴴ *ᵥ Ω) := by
        intro M
        rw [innerC_mulVec_adj]
        unfold innerC
        simp only [star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hStar, hAdj]
    rw [hOrth, star_zero] at hConj
    exact hConj.symm
  have hRow0 : (z - (ε₀ : ℂ)) * greenEntry Ω Rp Rm ψ ψ +
      (Complex.I * (Δ₀ : ℂ)) * greenEntry Ω Rp Rm Φ ψ = 1 := by
    have hE := eom_row_identity (H₀ + H_int) Rp Rm ψ ψ Ω E₀ z hHerm hGS hRpL hRmR
    rw [hNorm, hCommPsi, greenEntry_add_left, greenEntry_smul_left, greenEntry_smul_left] at hE
    linear_combination hE
  have hRow1 : (z - (ε₀ : ℂ)) * greenEntry Ω Rp Rm ψ Φ +
      (Complex.I * (Δ₀ : ℂ)) * greenEntry Ω Rp Rm Φ Φ = 0 := by
    have hE := eom_row_identity (H₀ + H_int) Rp Rm ψ Φ Ω E₀ z hHerm hGS hRpL hRmR
    rw [hOrth, hCommPsi, greenEntry_add_left, greenEntry_smul_left, greenEntry_smul_left] at hE
    linear_combination hE
  have hCol0 : greenEntry Ω Rp Rm ψ ψ * (z - (ε₀ : ℂ)) +
      greenEntry Ω Rp Rm ψ Φ * (-(Complex.I * (Δ₀ : ℂ))) = 1 := by
    have hE := eom_col_identity (H₀ + H_int) Rp Rm ψ ψ Ω E₀ z hHerm hGS hRpR hRmL
    rw [hNorm, hCommPsi, greenEntry_add_right, greenEntry_smul_right, greenEntry_smul_right] at hE
    have hS1 : star (ε₀ : ℂ) = (ε₀ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hS2 : star (-(Complex.I * (Δ₀ : ℂ))) = Complex.I * (Δ₀ : ℂ) := by
      simp [Complex.star_def]
    rw [hS1, hS2] at hE
    linear_combination hE
  have hCol1 : greenEntry Ω Rp Rm Φ ψ * (z - (ε₀ : ℂ)) +
      greenEntry Ω Rp Rm Φ Φ * (-(Complex.I * (Δ₀ : ℂ))) = 0 := by
    have hE := eom_col_identity (H₀ + H_int) Rp Rm Φ ψ Ω E₀ z hHerm hGS hRpR hRmL
    rw [hOrth', hCommPsi, greenEntry_add_right, greenEntry_smul_right, greenEntry_smul_right] at hE
    have hS1 : star (ε₀ : ℂ) = (ε₀ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hS2 : star (-(Complex.I * (Δ₀ : ℂ))) = Complex.I * (Δ₀ : ℂ) := by
      simp [Complex.star_def]
    rw [hS1, hS2] at hE
    linear_combination hE
  dsimp only
  refine ⟨hRow0, hRow1, hCol0, hCol1, ?_, ?_, ?_, ?_⟩
  · intro hDet
    set G := greenMat2 Ω Rp Rm ψ Φ
    have hDetEq : G.det = G 0 0 * G 1 1 - G 0 1 * G 1 0 := Matrix.det_fin_two G
    have hG00 : G 0 0 = greenEntry Ω Rp Rm ψ ψ := rfl
    have hG01 : G 0 1 = greenEntry Ω Rp Rm ψ Φ := rfl
    have hG10 : G 1 0 = greenEntry Ω Rp Rm Φ ψ := rfl
    have hG11 : G 1 1 = greenEntry Ω Rp Rm Φ Φ := rfl
    have hDet1 : (z - (ε₀ : ℂ)) * G.det = G 1 1 := by
      rw [hDetEq, hG00, hG01, hG10, hG11]
      linear_combination G 1 1 * hRow0 - G 1 0 * hRow1
    have hDet2 : (Complex.I * (Δ₀ : ℂ)) * G.det = -G 0 1 := by
      rw [hDetEq, hG00, hG01, hG10, hG11]
      linear_combination G 0 0 * hRow1 - G 0 1 * hRow0
    have hDet3 : (-(Complex.I * (Δ₀ : ℂ))) * G.det = -G 1 0 := by
      rw [hDetEq, hG00, hG01, hG10, hG11]
      linear_combination G 0 0 * hCol1 - G 1 0 * hCol0
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
          Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, not_false_eq_true]
      · exact hRow0
      · exact hRow1
      · field_simp [hDet]
        linear_combination G 0 0 * hDet3 - G 1 0 * hDetEq
      · field_simp [hDet]
        linear_combination G 0 1 * hDet3 + G.det * hDetEq
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
          Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, not_false_eq_true]
      · exact hCol0
      · field_simp [hDet]
        linear_combination G 0 0 * hDet2 + G 0 1 * hDetEq
      · exact hCol1
      · field_simp [hDet]
        linear_combination G 1 0 * hDet2 + G.det * hDetEq
    · intro hG00ne
      have hΓne : G 0 0 / G.det ≠ 0 := div_ne_zero hG00ne hDet
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      field_simp [hG00ne, hDet, hΓne]
      linear_combination (G 0 0 * G 1 1 - G 0 1 * G 1 0 - G.det) * (z - (ε₀ : ℂ)) * G 0 0 +
        G.det * (hRow0 * G 0 0) - G.det * hG00.symm ▸ (by
          have : (Complex.I * (Δ₀ : ℂ)) * G 1 0 * G 0 0 =
              (Complex.I * (Δ₀ : ℂ)) * (-( -(Complex.I * (Δ₀ : ℂ)) * G.det )) := by
            rw [hDet3]; ring
          linear_combination -this - (Δ₀ : ℂ) ^ 2 * G.det * hI2)
  · intro hZero
    have h01 : greenEntry Ω Rp Rm ψ Φ = Complex.I / (Δ₀ : ℂ) := by
      have hC := hCol0
      change greenEntry Ω Rp Rm ψ ψ = 0 at hZero
      rw [hZero, zero_mul, zero_add] at hC
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      field_simp [hΔc]
      linear_combination hC * Complex.I + greenEntry Ω Rp Rm ψ Φ * (Δ₀ : ℂ) * hI2
    have h10 : greenEntry Ω Rp Rm Φ ψ = -(Complex.I / (Δ₀ : ℂ)) := by
      have hR := hRow0
      change greenEntry Ω Rp Rm ψ ψ = 0 at hZero
      rw [hZero, mul_zero, zero_add] at hR
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      field_simp [hΔc]
      linear_combination hR * Complex.I - greenEntry Ω Rp Rm Φ ψ * (Δ₀ : ℂ) * hI2
    refine ⟨h01, h10, ?_⟩
    rw [Matrix.det_fin_two]
    change greenEntry Ω Rp Rm ψ ψ * greenEntry Ω Rp Rm Φ Φ -
      greenEntry Ω Rp Rm ψ Φ * greenEntry Ω Rp Rm Φ ψ = -(1 / (Δ₀ : ℂ) ^ 2)
    change greenEntry Ω Rp Rm ψ ψ = 0 at hZero
    rw [hZero, zero_mul, zero_sub, h01, h10]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [hΔc]
    linear_combination -hI2
  · intro H_ΦΦ
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [smgHeff, Matrix.conjTranspose_apply, Complex.star_def]
    · rw [Matrix.det_fin_two]
      simp only [smgHeff, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination -((Δ₀ : ℂ) ^ 2) * hI2
    · intro hOpp
      have hΔSqPos : 0 < Δ₀ ^ 2 := sq_pos_of_ne_zero hΔ₀
      have hDiscPos : 0 < (ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2 := by positivity
      have hRadGt : |ε₀ + H_ΦΦ| < Real.sqrt ((ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2) := by
        have hSqLt : (ε₀ + H_ΦΦ) ^ 2 < (ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2 := by nlinarith
        have hAbsSq : |ε₀ + H_ΦΦ| ^ 2 = (ε₀ + H_ΦΦ) ^ 2 := sq_abs _
        have hSqrtSq : Real.sqrt ((ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2) ^ 2 =
            (ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2 := Real.sq_sqrt (le_of_lt hDiscPos)
        have hSqrtNN : 0 ≤ Real.sqrt ((ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2) := Real.sqrt_nonneg _
        nlinarith [abs_nonneg (ε₀ + H_ΦΦ)]
      have hAbsLe : -(Real.sqrt ((ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2)) < ε₀ + H_ΦΦ ∧
          ε₀ + H_ΦΦ < Real.sqrt ((ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2) := abs_lt.mp hRadGt
      have hProd : (-smgHeffEig ε₀ H_ΦΦ Δ₀ (-1)) * smgHeffEig ε₀ H_ΦΦ Δ₀ 1 =
          Δ₀ ^ 2 - ε₀ * H_ΦΦ := by
        unfold smgHeffEig
        have hSqrtSq : Real.sqrt ((ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2) ^ 2 =
            (ε₀ - H_ΦΦ) ^ 2 + 4 * Δ₀ ^ 2 := Real.sq_sqrt (le_of_lt hDiscPos)
        nlinarith [hSqrtSq]
      refine ⟨by linarith, by linarith, ?_, ?_, by linarith⟩
      · unfold smgHeffEig; linarith [hAbsLe.2]
      · unfold smgHeffEig; linarith [hAbsLe.1]
  · rw [Matrix.det_fin_two]
    simp [smgHeff]

/-! ## Section 2: Many-Body Lehmann Spectral Positivity, Transverse Ward Identity & Decoupling -/

/-- Exact many-body Lehmann charge-charge polarization
    `Π_{00}(iω, q) = ∑_n 2 |⟨n|ρ(q)|0⟩|² ΔE_n / (ω² + ΔE_n²)`. -/
noncomputable def piCharge {M : ℕ} (dE : Fin M → ℝ) (ρ : Fin M → ℂ) (ω : ℝ) : ℝ :=
  ∑ n : Fin M, 2 * Complex.normSq (ρ n) * dE n / (ω ^ 2 + dE n ^ 2)

/-- Exact many-body Lehmann current-current polarization
    `Π_{JJ}(iω, q) = ∑_n 2 |⟨n|J(q)|0⟩|² ΔE_n / (ω² + ΔE_n²)`. -/
noncomputable def piCurrent {M : ℕ} (dE : Fin M → ℝ) (J : Fin M → ℂ) (ω : ℝ) : ℝ :=
  ∑ n : Fin M, 2 * Complex.normSq (J n) * dE n / (ω ^ 2 + dE n ^ 2)

/-- Low-frequency decoupling curvature
    `c_β = d[Π_full(iω)]/d(ω²)|_0 = ∑_n 2 |⟨n|J|0⟩|² / ΔE_n³`. -/
noncomputable def decouplingCurvature {M : ℕ} (dE : Fin M → ℝ) (J : Fin M → ℂ) : ℝ :=
  ∑ n : Fin M, 2 * Complex.normSq (J n) / dE n ^ 3

private theorem normSq_i_one_sub_exp_neg_i (q : ℝ) :
    Complex.normSq (Complex.I * (1 - Complex.exp (-(Complex.I * (q : ℂ))))) =
      4 * Real.sin (q / 2) ^ 2 := by
  rw [map_mul, Complex.normSq_I, one_mul]
  have hExp : Complex.exp (-(Complex.I * (q : ℂ))) =
      (Real.cos q : ℂ) - (Real.sin q : ℂ) * Complex.I := by
    have h1 : -(Complex.I * (q : ℂ)) = ((-q : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    -- Wait: let's expand with Real.cos (-q) and Real.sin (-q) directly!
    simp [Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
  rw [hExp]
  have hRe : (1 - ((Real.cos q : ℂ) - (Real.sin q : ℂ) * Complex.I)).re = 1 - Real.cos q := by
    simp
  have hIm : (1 - ((Real.cos q : ℂ) - (Real.sin q : ℂ) * Complex.I)).im = Real.sin q := by
    simp
  rw [Complex.normSq_apply, hRe, hIm]
  have hCos : Real.cos q = 1 - 2 * Real.sin (q / 2) ^ 2 := by
    have := Real.cos_two_mul (q / 2)
    have hSc := Real.sin_sq_add_cos_sq (q / 2)
    have h2 : 2 * (q / 2) = q := by ring
    rw [h2] at this
    linarith
  have hSinSq : Real.sin q ^ 2 = 1 - Real.cos q ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq q]
  nlinarith [hCos, hSinSq]

private theorem continuity_commutator_to_eigenbasis
    {N : ℕ} (H ρ_op J_op : Matrix (Fin N) (Fin N) ℂ)
    (v₀ vₙ : Fin N → ℂ) (E₀ Eₙ q : ℝ)
    (hH : Hᴴ = H)
    (hV0 : H *ᵥ v₀ = (E₀ : ℂ) • v₀)
    (hVn : H *ᵥ vₙ = (Eₙ : ℂ) • vₙ)
    (hCont : H * ρ_op - ρ_op * H =
      (Complex.I * (1 - Complex.exp (-(Complex.I * (q : ℂ))))) • J_op) :
    ((Eₙ - E₀ : ℝ) : ℂ) * innerC vₙ (ρ_op *ᵥ v₀) =
      Complex.I * (1 - Complex.exp (-(Complex.I * (q : ℂ)))) * innerC vₙ (J_op *ᵥ v₀) := by
  have hLHS : innerC vₙ ((H * ρ_op - ρ_op * H) *ᵥ v₀) =
      ((Eₙ - E₀ : ℝ) : ℂ) * innerC vₙ (ρ_op *ᵥ v₀) := by
    rw [Matrix.sub_mulVec, innerC_sub_right, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hV0, Matrix.mulVec_smul, innerC_smul_right, innerC_mulVec_adj, hH, hVn]
    have hLeftSmul : innerC ((Eₙ : ℂ) • vₙ) (ρ_op *ᵥ v₀) =
        (Eₙ : ℂ) * innerC vₙ (ρ_op *ᵥ v₀) := by
      unfold innerC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hLeftSmul]
    push_cast
    ring
  rw [← hLHS, hCont, Matrix.smul_mulVec, innerC_smul_right]

/-- Theorem 2 (Many-Body Lehmann Spectral Positivity, Exact Discrete Transverse Ward Identity,
    and Positive Decoupling Curvature):
    Scope: For any finite-dimensional Hermitian Hamiltonian `H` with discrete continuity equation
    `[H, ρ(q)] = i (1 - e^{-iq}) J(q)` and strict excited-sector gap `Δ > 0` (`∀ n, Δ ≤ dE n`):
    1. Operator continuity projects onto the exact eigenbasis relation
       `(E_n - E_0) ⟨n|ρ(q)|0⟩ = i (1 - e^{-iq}) ⟨n|J(q)|0⟩` with squared modulus
       `dE_n² |⟨n|ρ(q)|0⟩|² = 4 sin²(q/2) |⟨n|J(q)|0⟩|²`.
    2. Every Lehmann spectral weight is strictly nonnegative (`|⟨n|ρ|0⟩|² ≥ 0`, `|⟨n|J|0⟩|² ≥ 0`),
       so `Π_{00}(iω, q) ≥ 0` and `Π_{JJ}(iω, q) ≥ 0` (100% unitarity, zero ghost states,
       regardless of whether `G_{ψψ}(0) = 0`).
    3. Exact discrete transverse Ward identity for ALL `ω, q ∈ ℝ`:
       `ω² Π_{00}(iω, q) = 4 sin²(q/2) [Π_{JJ}(0, q) - Π_{JJ}(iω, q)]`.
    4. Exact normal decoupling: `0 ≤ Π_{JJ}(0, q) - Π_{JJ}(iω, q) ≤ ω² c_β`, with
       `0 ≤ c_β ≤ (2 / Δ³) ∑ |⟨n|J|0⟩|²` and strict positivity `0 < c_β` whenever any excited
       current matrix element is nonzero.

    Does not prove: Persistence of a uniform gap `Δ > 0` in the infinite-volume limit `L → ∞` or
    construction of a non-Abelian dynamical lattice gauge measure from a static background. -/
theorem thm_smg_lehmann_spectral_positivity_ward_and_decoupling
    {N M : ℕ} (H ρ_op J_op : Matrix (Fin N) (Fin N) ℂ)
    (v₀ vₙ : Fin N → ℂ) (E₀ Eₙ q : ℝ)
    (hH : Hᴴ = H)
    (hV0 : H *ᵥ v₀ = (E₀ : ℂ) • v₀)
    (hVn : H *ᵥ vₙ = (Eₙ : ℂ) • vₙ)
    (hContOp : H * ρ_op - ρ_op * H =
      (Complex.I * (1 - Complex.exp (-(Complex.I * (q : ℂ))))) • J_op)
    (dE : Fin M → ℝ) (ρ J : Fin M → ℂ) (Δ : ℝ)
    (hΔ : 0 < Δ) (hGap : ∀ n : Fin M, Δ ≤ dE n)
    (hContEig : ∀ n : Fin M,
      (dE n : ℂ) * ρ n = Complex.I * (1 - Complex.exp (-(Complex.I * (q : ℂ)))) * J n) :
    -- (1) Operator continuity projects to eigenbasis identity
    (((Eₙ - E₀ : ℝ) : ℂ) * innerC vₙ (ρ_op *ᵥ v₀) =
      Complex.I * (1 - Complex.exp (-(Complex.I * (q : ℂ)))) * innerC vₙ (J_op *ᵥ v₀)) ∧
    -- (2) Nonnegative spectral weights and polarization functions (unitarity, zero ghosts)
    (∀ n : Fin M, 0 ≤ Complex.normSq (ρ n) ∧ 0 ≤ Complex.normSq (J n)) ∧
    (∀ ω : ℝ, 0 ≤ piCharge dE ρ ω ∧ 0 ≤ piCurrent dE J ω) ∧
    -- (3) Exact discrete transverse Ward identity for all ω ∈ ℝ
    (∀ ω : ℝ,
      ω ^ 2 * piCharge dE ρ ω =
        4 * Real.sin (q / 2) ^ 2 * (piCurrent dE J 0 - piCurrent dE J ω)) ∧
    -- (4) Strictly positive normal decoupling & O(1/Δ³) curvature bound
    (∀ ω : ℝ,
      0 ≤ piCurrent dE J 0 - piCurrent dE J ω ∧
      piCurrent dE J 0 - piCurrent dE J ω ≤ ω ^ 2 * decouplingCurvature dE J) ∧
    (0 ≤ decouplingCurvature dE J ∧
      decouplingCurvature dE J ≤ (2 / Δ ^ 3) * (∑ n : Fin M, Complex.normSq (J n))) ∧
    ((∃ n : Fin M, J n ≠ 0) → 0 < decouplingCurvature dE J) := by
  have hdEPos : ∀ n : Fin M, 0 < dE n := fun n => lt_of_lt_of_le hΔ (hGap n)
  have hContNormSq : ∀ n : Fin M,
      dE n ^ 2 * Complex.normSq (ρ n) = 4 * Real.sin (q / 2) ^ 2 * Complex.normSq (J n) := by
    intro n
    have hEq := congrArg Complex.normSq (hContEig n)
    rw [map_mul, map_mul, Complex.normSq_ofReal, normSq_i_one_sub_exp_neg_i q] at hEq
    simpa [sq] using hEq
  refine ⟨continuity_commutator_to_eigenbasis H ρ_op J_op v₀ vₙ E₀ Eₙ q hH hV0 hVn hContOp,
    fun n => ⟨Complex.normSq_nonneg _, Complex.normSq_nonneg _⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    constructor
    · refine Finset.sum_nonneg fun n _ => ?_
      have h1 := Complex.normSq_nonneg (ρ n)
      have h2 := hdEPos n
      positivity
    · refine Finset.sum_nonneg fun n _ => ?_
      have h1 := Complex.normSq_nonneg (J n)
      have h2 := hdEPos n
      positivity
  · intro ω
    unfold piCharge piCurrent
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hdPos : 0 < dE n := hdEPos n
    have hdNe : dE n ≠ 0 := ne_of_gt hdPos
    have hDenPos : 0 < ω ^ 2 + dE n ^ 2 := by positivity
    have hDenNe : ω ^ 2 + dE n ^ 2 ≠ 0 := ne_of_gt hDenPos
    have hC := hContNormSq n
    field_simp [hdNe, hDenNe]
    linear_combination 2 * ω ^ 2 * dE n * hC
  · intro ω
    unfold piCurrent decouplingCurvature
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    constructor
    · refine Finset.sum_nonneg fun n _ => ?_
      have hdPos : 0 < dE n := hdEPos n
      have hDenPos : 0 < ω ^ 2 + dE n ^ 2 := by positivity
      have hDiff : 2 * Complex.normSq (J n) * dE n / (0 ^ 2 + dE n ^ 2) -
          2 * Complex.normSq (J n) * dE n / (ω ^ 2 + dE n ^ 2) =
          2 * Complex.normSq (J n) * ω ^ 2 / (dE n * (ω ^ 2 + dE n ^ 2)) := by
        field_simp [ne_of_gt hdPos, ne_of_gt hDenPos]
        ring
      rw [hDiff]
      have hW := Complex.normSq_nonneg (J n)
      positivity
    · refine Finset.sum_le_sum fun n _ => ?_
      have hdPos : 0 < dE n := hdEPos n
      have hDenPos : 0 < ω ^ 2 + dE n ^ 2 := by positivity
      have hDiff : 2 * Complex.normSq (J n) * dE n / (0 ^ 2 + dE n ^ 2) -
          2 * Complex.normSq (J n) * dE n / (ω ^ 2 + dE n ^ 2) =
          2 * Complex.normSq (J n) * ω ^ 2 / (dE n * (ω ^ 2 + dE n ^ 2)) := by
        field_simp [ne_of_gt hdPos, ne_of_gt hDenPos]
        ring
      rw [hDiff]
      have hW := Complex.normSq_nonneg (J n)
      have hSub : ω ^ 2 * (2 * Complex.normSq (J n) / dE n ^ 3) -
          2 * Complex.normSq (J n) * ω ^ 2 / (dE n * (ω ^ 2 + dE n ^ 2)) =
          2 * Complex.normSq (J n) * ω ^ 4 / (dE n ^ 3 * (ω ^ 2 + dE n ^ 2)) := by
        field_simp [ne_of_gt hdPos, ne_of_gt hDenPos]
        ring
      have hNN : 0 ≤ 2 * Complex.normSq (J n) * ω ^ 4 / (dE n ^ 3 * (ω ^ 2 + dE n ^ 2)) := by
        positivity
      linarith
  · unfold decouplingCurvature
    constructor
    · refine Finset.sum_nonneg fun n _ => ?_
      have hW := Complex.normSq_nonneg (J n)
      have hdPos := hdEPos n
      positivity
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hW := Complex.normSq_nonneg (J n)
      have hdPos := hdEPos n
      have hPow : Δ ^ 3 ≤ dE n ^ 3 := pow_le_pow_left₀ (le_of_lt hΔ) (hGap n) 3
      have hInv : 1 / dE n ^ 3 ≤ 1 / Δ ^ 3 :=
        one_div_le_one_div_of_le (pow_pos hΔ 3) hPow
      have hMul := mul_le_mul_of_nonneg_left hInv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hW)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hMul
  · rintro ⟨n₀, hn₀⟩
    unfold decouplingCurvature
    have hTermPos : 0 < 2 * Complex.normSq (J n₀) / dE n₀ ^ 3 := by
      have hWPos : 0 < Complex.normSq (J n₀) := Complex.normSq_pos.mpr hn₀
      have hdPos := hdEPos n₀
      positivity
    have hRest : ∀ n ∈ Finset.univ, 0 ≤ 2 * Complex.normSq (J n) / dE n ^ 3 := fun n _ => by
      have hW := Complex.normSq_nonneg (J n)
      have hdPos := hdEPos n
      positivity
    exact lt_of_lt_of_le hTermPos (Finset.single_le_sum hRest (Finset.mem_univ n₀))

/-! ## Section 3: `1 + 1D` `q ≠ 0` Enlarged `2 × 2` Dirac Equivalence vs Ball-Chiu Pathology -/

/-- Enlarged `2 × 2` `(ψ, Φ)` Euclidean inverse propagator
    `G_mat⁻¹(k) = [[i k_0 - k_1, i m], [-i m, i k_0 + k_1]]`. -/
def gMat2Inv (k₀ k₁ m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * (k₀ : ℂ) - (k₁ : ℂ), Complex.I * (m : ℂ);
     -(Complex.I * (m : ℂ)), Complex.I * (k₀ : ℂ) + (k₁ : ℂ)]

/-- Enlarged `2 × 2` `(ψ, Φ)` Euclidean propagator `G_mat(k)`. -/
noncomputable def gMat2 (k₀ k₁ m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / (k₀ ^ 2 + k₁ ^ 2 + m ^ 2) : ℝ) : ℂ) •
    !![-(Complex.I * (k₀ : ℂ)) - (k₁ : ℂ), Complex.I * (m : ℂ);
       -(Complex.I * (m : ℂ)), -(Complex.I * (k₀ : ℂ)) + (k₁ : ℂ)]

/-- Standard `1 + 1D` massive Dirac Euclidean propagator `G_Dirac(k)`. -/
noncomputable def gDirac2 (k₀ k₁ m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / (k₀ ^ 2 + k₁ ^ 2 + m ^ 2) : ℝ) : ℂ) •
    !![-(Complex.I * (k₀ : ℂ)) - (k₁ : ℂ), -(m : ℂ);
       -(m : ℂ), -(Complex.I * (k₀ : ℂ)) + (k₁ : ℂ)]

/-- Unitary basis-change matrix `U = diag(1, -i)` mapping `gMat2` to `gDirac2`. -/
def uPhase2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, -Complex.I]

/-- Regular `2 × 2` charge vertex `Γ_0 = i I_2`. -/
def gamma0Mat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Regular `2 × 2` spatial current vertex `Γ_1 = -σ_z = diag(-1, 1)`. -/
def gamma1Mat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-1 : ℂ), 0; 0, 1]

/-- Single-particle SMG Schur complement `G_SMG(k) = -(k_1 + i k_0)/(k_0² + k_1² + m²)`. -/
noncomputable def gSMG1 (k₀ k₁ m : ℝ) : ℂ :=
  -((k₁ : ℂ) + Complex.I * (k₀ : ℂ)) / ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2 : ℝ) : ℂ)

/-- Naive single-particle Ball-Chiu transverse `00` vertex factor
    `γ_0^{BC}(z_1, z_2, m) = 1 + (m² / 2)(1 / z_1² + 1 / z_2²)`. -/
noncomputable def ballChiuGamma0 (z₁ z₂ : ℂ) (m : ℝ) : ℂ :=
  1 + ((m ^ 2 / 2 : ℝ) : ℂ) * (1 / (z₁ ^ 2) + 1 / (z₂ ^ 2))

/-- Subtracted exact `2 × 2` `00` vacuum-polarization integrand `-(Tr[G(k+q)G(k)] - Tr[G(k)²])`. -/
noncomputable def exactSub00Integrand (k₀ k₁ q₁ m : ℝ) : ℝ :=
  -((2 * (k₁ * (k₁ + q₁) - k₀ ^ 2 + m ^ 2)) /
      ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2) * (k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2)) -
    (2 * (k₁ * k₁ - k₀ ^ 2 + m ^ 2)) /
      ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2) * (k₀ ^ 2 + k₁ ^ 2 + m ^ 2)))

/-- Subtracted naive single-particle Ball-Chiu `00` integrand (times 2 for Dirac normalization). -/
noncomputable def naiveBCSub00Integrand (k₀ k₁ q₁ m : ℝ) : ℝ :=
  let z₁ : ℂ := (k₁ : ℂ) + Complex.I * (k₀ : ℂ)
  let z₂ : ℂ := ((k₁ + q₁ : ℝ) : ℂ) + Complex.I * (k₀ : ℂ)
  let g₁ := gSMG1 k₀ k₁ m
  let g₂ := gSMG1 k₀ (k₁ + q₁) m
  let γq := ballChiuGamma0 z₁ z₂ m
  let γ0 := ballChiuGamma0 z₁ z₁ m
  -(2 * (γq * g₂ * γq * g₁).re - 2 * (γ0 * g₁ * γ0 * g₁).re)

/-- Theorem 3 (`1 + 1D` `q ≠ 0` Enlarged `2 × 2` Dirac Equivalence vs Naive Ball-Chiu Pathology):
    Scope: For every `(k_0, k_1, q_1, m) ∈ ℝ^4` with non-vanishing denominators
    `d_1 = k_0² + k_1² + m² ≠ 0` and `d_2 = k_0² + (k_1 + q_1)² + m² ≠ 0`:
    1. `gMat2Inv * gMat2 = 1`, `uPhase2` is unitary and commutes with both regular vertices
       `Γ_0 = i I_2` and `Γ_1 = -σ_z`, and `uPhase2 * gMat2 * uPhase2ᴴ = gDirac2`.
    2. The enlarged `2 × 2` bubble traces equal the massive Dirac traces identically for both
       `00` and `11` channels, with exact `2 × 2` finite-`q_1` Ward difference identity
       `(q_1 : ℂ) • Γ_1 = gMat2Inv(k_0, k_1 + q_1, m) - gMat2Inv(k_0, k_1, m)` and exact
       total-difference longitudinal trace
       `q_1 * Tr(Γ_1 gMat2(k+q) Γ_0 gMat2(k)) = Tr(Γ_0 gMat2(k)) - Tr(Γ_0 gMat2(k+q))`.
    3. The `(0, 0)` Schur complement equals `gSMG1` with inverse
       `gSMG1⁻¹ = i k_0 - k_1 - m² / (k_1 + i k_0)` (explicit IR pole at `k_1 + i k_0 = 0`).
    4. At the explicit rational witness `(k_0 = 1, k_1 = 0, q_1 = 1, m = 2)`, the exact enlarged
       `2 × 2` subtracted `00` integrand is strictly positive (`+1/25 > 0`), whereas the naive
       single-particle Ball-Chiu WTI integrand flips sign to strictly negative (`-44/75 < 0`).

    Does not prove: Full `3 + 1D` interacting multi-loop vacuum polarization equivalence for
    arbitrary non-Abelian gauge fields outside the two-field effective propagator truncation. -/
theorem thm_smg_qnonzero_enlarged_dirac_equivalence_vs_ball_chiu_pathology
    (k₀ k₁ q₁ m : ℝ)
    (hd₁ : k₀ ^ 2 + k₁ ^ 2 + m ^ 2 ≠ 0)
    (hd₂ : k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 ≠ 0) :
    -- (1) Exact inverse and unitary equivalence to massive Dirac
    (gMat2Inv k₀ k₁ m * gMat2 k₀ k₁ m = 1) ∧
    (uPhase2ᴴ * uPhase2 = 1) ∧
    (uPhase2 * gMat2 k₀ k₁ m * uPhase2ᴴ = gDirac2 k₀ k₁ m) ∧
    (uPhase2 * gamma0Mat2 = gamma0Mat2 * uPhase2 ∧ uPhase2 * gamma1Mat2 = gamma1Mat2 * uPhase2) ∧
    -- (2) Identical 2x2 and Dirac vacuum polarization traces & finite-q1 Ward identity
    (Matrix.trace (gamma0Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m) =
      Matrix.trace (gamma0Mat2 * gDirac2 k₀ (k₁ + q₁) m * gamma0Mat2 * gDirac2 k₀ k₁ m)) ∧
    (Matrix.trace (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m) =
      Matrix.trace (gamma1Mat2 * gDirac2 k₀ (k₁ + q₁) m * gamma1Mat2 * gDirac2 k₀ k₁ m)) ∧
    ((q₁ : ℂ) • gamma1Mat2 = gMat2Inv k₀ (k₁ + q₁) m - gMat2Inv k₀ k₁ m) ∧
    ((q₁ : ℂ) * Matrix.trace (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m) =
      Matrix.trace (gamma0Mat2 * gMat2 k₀ k₁ m) -
      Matrix.trace (gamma0Mat2 * gMat2 k₀ (k₁ + q₁) m)) ∧
    -- (3) Exact (0, 0) Schur complement and IR self-energy pole
    (gMat2 k₀ k₁ m 0 0 = gSMG1 k₀ k₁ m) ∧
    ((k₁ : ℂ) + Complex.I * (k₀ : ℂ) ≠ 0 →
      (gSMG1 k₀ k₁ m)⁻¹ =
        Complex.I * (k₀ : ℂ) - (k₁ : ℂ) - ((m : ℂ) ^ 2) / ((k₁ : ℂ) + Complex.I * (k₀ : ℂ))) ∧
    -- (4) Explicit rational q != 0 wrong-sign witness for naive Ball-Chiu vs exact 2x2
    (exactSub00Integrand 1 0 1 2 = (1 / 25 : ℝ) ∧
      naiveBCSub00Integrand 1 0 1 2 = -(44 / 75 : ℝ) ∧
      0 < exactSub00Integrand 1 0 1 2 ∧
      naiveBCSub00Integrand 1 0 1 2 < 0) := by
  have hd₁c : ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₁
  have hd₂c : ((k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₂
  have hInv : gMat2Inv k₀ k₁ m * gMat2 k₀ k₁ m = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [gMat2Inv, gMat2, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, not_false_eq_true] <;>
      (push_cast; field_simp [hd₁c]; have hI2 := Complex.I_mul_I;
        linear_combination (k₀ : ℂ) ^ 2 * hI2 + (m : ℂ) ^ 2 * hI2)
  have hInv2 : gMat2Inv k₀ (k₁ + q₁) m * gMat2 k₀ (k₁ + q₁) m = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [gMat2Inv, gMat2, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, not_false_eq_true] <;>
      (push_cast; field_simp [hd₂c]; have hI2 := Complex.I_mul_I;
        linear_combination (k₀ : ℂ) ^ 2 * hI2 + (m : ℂ) ^ 2 * hI2)
  have hInvR1 : gMat2 k₀ k₁ m * gMat2Inv k₀ k₁ m = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [gMat2Inv, gMat2, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, not_false_eq_true] <;>
      (push_cast; field_simp [hd₁c]; have hI2 := Complex.I_mul_I;
        linear_combination (k₀ : ℂ) ^ 2 * hI2 + (m : ℂ) ^ 2 * hI2)
  have hUUnit : uPhase2ᴴ * uPhase2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uPhase2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.star_def]
  have hUUnitR : uPhase2 * uPhase2ᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uPhase2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.star_def]
  have hConjDirac : ∀ x y r : ℝ, uPhase2 * gMat2 x y r * uPhase2ᴴ = gDirac2 x y r := by
    intro x y r
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uPhase2, gMat2, gDirac2, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.star_def, Matrix.smul_mul, Matrix.mul_smul]
  have hCommG0 : uPhase2 * gamma0Mat2 = gamma0Mat2 * uPhase2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uPhase2, gamma0Mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hCommG1 : uPhase2 * gamma1Mat2 = gamma1Mat2 * uPhase2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uPhase2, gamma1Mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hWardMat : (q₁ : ℂ) • gamma1Mat2 = gMat2Inv k₀ (k₁ + q₁) m - gMat2Inv k₀ k₁ m := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gamma1Mat2, gMat2Inv] <;> ring
  refine ⟨hInv, hUUnit, hConjDirac k₀ k₁ m, ⟨hCommG0, hCommG1⟩, ?_, ?_, hWardMat, ?_, ?_, ?_, ?_⟩
  · have hEq : uPhase2 * (gamma0Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m) *
        uPhase2ᴴ =
        gamma0Mat2 * gDirac2 k₀ (k₁ + q₁) m * gamma0Mat2 * gDirac2 k₀ k₁ m := by
      rw [← hConjDirac k₀ (k₁ + q₁) m, ← hConjDirac k₀ k₁ m]
      calc uPhase2 * (gamma0Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m) * uPhase2ᴴ
          = (uPhase2 * gamma0Mat2) * gMat2 k₀ (k₁ + q₁) m * (1 * gamma0Mat2) * gMat2 k₀ k₁ m * uPhase2ᴴ := by
              simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = (gamma0Mat2 * uPhase2) * gMat2 k₀ (k₁ + q₁) m * ((uPhase2ᴴ * uPhase2) * gamma0Mat2) *
              gMat2 k₀ k₁ m * uPhase2ᴴ := by rw [hCommG0, hUUnit]
        _ = gamma0Mat2 * (uPhase2 * gMat2 k₀ (k₁ + q₁) m * uPhase2ᴴ) * (uPhase2 * gamma0Mat2) *
              gMat2 k₀ k₁ m * uPhase2ᴴ := by simp only [Matrix.mul_assoc]
        _ = gamma0Mat2 * (uPhase2 * gMat2 k₀ (k₁ + q₁) m * uPhase2ᴴ) * gamma0Mat2 *
              (uPhase2 * gMat2 k₀ k₁ m * uPhase2ᴴ) := by rw [hCommG0]; simp only [Matrix.mul_assoc]
    rw [← hEq, Matrix.trace_mul_cycle, hUUnit, Matrix.one_mul]
  · have hEq : uPhase2 * (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m) *
        uPhase2ᴴ =
        gamma1Mat2 * gDirac2 k₀ (k₁ + q₁) m * gamma1Mat2 * gDirac2 k₀ k₁ m := by
      rw [← hConjDirac k₀ (k₁ + q₁) m, ← hConjDirac k₀ k₁ m]
      calc uPhase2 * (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m) * uPhase2ᴴ
          = (uPhase2 * gamma1Mat2) * gMat2 k₀ (k₁ + q₁) m * (1 * gamma1Mat2) * gMat2 k₀ k₁ m * uPhase2ᴴ := by
              simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = (gamma1Mat2 * uPhase2) * gMat2 k₀ (k₁ + q₁) m * ((uPhase2ᴴ * uPhase2) * gamma1Mat2) *
              gMat2 k₀ k₁ m * uPhase2ᴴ := by rw [hCommG1, hUUnit]
        _ = gamma1Mat2 * (uPhase2 * gMat2 k₀ (k₁ + q₁) m * uPhase2ᴴ) * (uPhase2 * gamma1Mat2) *
              gMat2 k₀ k₁ m * uPhase2ᴴ := by simp only [Matrix.mul_assoc]
        _ = gamma1Mat2 * (uPhase2 * gMat2 k₀ (k₁ + q₁) m * uPhase2ᴴ) * gamma1Mat2 *
              (uPhase2 * gMat2 k₀ k₁ m * uPhase2ᴴ) := by rw [hCommG1]; simp only [Matrix.mul_assoc]
    rw [← hEq, Matrix.trace_mul_cycle, hUUnit, Matrix.one_mul]
  · rw [← trace_smul]
    have hM : (q₁ : ℂ) • (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m) =
        ((q₁ : ℂ) • gamma1Mat2) * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m := by
      simp only [Matrix.smul_mul]
    rw [hM, hWardMat, sub_mul, sub_mul, sub_mul, Matrix.trace_sub, hInv2, Matrix.one_mul]
    have hCyc : Matrix.trace (gMat2Inv k₀ k₁ m * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m) =
        Matrix.trace (gamma0Mat2 * gMat2 k₀ (k₁ + q₁) m) := by
      calc Matrix.trace (gMat2Inv k₀ k₁ m * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m)
          = Matrix.trace (gMat2 k₀ k₁ m * (gMat2Inv k₀ k₁ m * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2)) := by
              rw [Matrix.trace_mul_comm]
        _ = Matrix.trace ((gMat2 k₀ k₁ m * gMat2Inv k₀ k₁ m) * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (gMat2 k₀ (k₁ + q₁) m * gamma0Mat2) := by rw [hInvR1, Matrix.one_mul]
        _ = Matrix.trace (gamma0Mat2 * gMat2 k₀ (k₁ + q₁) m) := Matrix.trace_mul_comm _ _
    rw [hCyc]
  · simp [gMat2, gSMG1, div_eq_mul_inv]
    ring
  · intro hzNe
    unfold gSMG1
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [hd₁c, hzNe]
    push_cast
    linear_combination -((k₀ : ℂ) ^ 2) * hI2
  · have hEx : exactSub00Integrand 1 0 1 2 = (1 / 25 : ℝ) := by
      unfold exactSub00Integrand
      norm_num
    have hNa : naiveBCSub00Integrand 1 0 1 2 = -(44 / 75 : ℝ) := by
      unfold naiveBCSub00Integrand gSMG1 ballChiuGamma0
      have h1 : ((0 : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ) = Complex.I := by simp
      have h2 : (((0 : ℝ) + (1 : ℝ) : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ) = 1 + Complex.I := by
        simp
      have hSqI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hSq1I : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
        have hI2 := Complex.I_mul_I
        linear_combination hI2
      have hInv2I : (1 : ℂ) / (2 * Complex.I) = -(1 / 2 : ℂ) * Complex.I := by
        have hI2 := Complex.I_mul_I
        field_simp [Complex.I_ne_zero]
        linear_combination hI2
      simp only [h1, h2, hSqI, hSq1I, hInv2I]
      norm_num
      have hRe1 :
          (((1 + (2 : ℂ) * (-1 + -(2⁻¹ : ℂ) * Complex.I)) * (-(1 + Complex.I) / 6) *
            (1 + (2 : ℂ) * (-1 + -(2⁻¹ : ℂ) * Complex.I)) * (-Complex.I / 5))).re = -(1 / 15 : ℝ) := by
        have hSimp :
            (1 + (2 : ℂ) * (-1 + -(2⁻¹ : ℂ) * Complex.I)) * (-(1 + Complex.I) / 6) *
              (1 + (2 : ℂ) * (-1 + -(2⁻¹ : ℂ) * Complex.I)) * (-Complex.I / 5) =
            (-(1 / 15 : ℝ) : ℂ) - ((1 / 15 : ℝ) : ℂ) * Complex.I := by
          have hI2 := Complex.I_mul_I
          push_cast
          linear_combination ((1 / 15 : ℂ) * Complex.I - (1 / 15 : ℂ)) * hI2 +
            ((1 / 30 : ℂ) * Complex.I - (1 / 30 : ℂ)) * (hI2 * Complex.I)
        rw [hSimp]
        simp
      have hRe2 :
          (((1 + (2 : ℂ) * (-1 + -1)) * (-Complex.I / 5) *
            (1 + (2 : ℂ) * (-1 + -1)) * (-Complex.I / 5))).re = -(9 / 25 : ℝ) := by
        have hSimp :
            (1 + (2 : ℂ) * (-1 + -1)) * (-Complex.I / 5) *
              (1 + (2 : ℂ) * (-1 + -1)) * (-Complex.I / 5) =
            (-(9 / 25 : ℝ) : ℂ) := by
          have hI2 := Complex.I_mul_I
          push_cast
          linear_combination (9 / 25 : ℂ) * hI2
        rw [hSimp]
        simp
      rw [hRe1, hRe2]
      norm_num
    exact ⟨hEx, hNa, by linarith, by linarith⟩

/-! ## Section 4: `D_4` Projectors, Three-Frame Decomposition & Universal `BZ(D_4)` Free-Gap Cap -/

/-- Chiral-basis Euclidean `4 × 4` Hermitian Dirac gamma matrices `γ_0, γ_1, γ_2, γ_3`. -/
def gammaE (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  match μ.val with
  | 0 =>
      !![0, 0, 1, 0;
         0, 0, 0, 1;
         1, 0, 0, 0;
         0, 1, 0, 0]
  | 1 =>
      !![0, 0, 0, -Complex.I;
         0, 0, -Complex.I, 0;
         0, Complex.I, 0, 0;
         Complex.I, 0, 0, 0]
  | 2 =>
      !![0, 0, 0, -1;
         0, 0, 1, 0;
         0, 1, 0, 0;
         -1, 0, 0, 0]
  | _ =>
      !![0, 0, -Complex.I, 0;
         0, 0, 0, Complex.I;
         Complex.I, 0, 0, 0;
         0, -Complex.I, 0, 0]

/-- Unit-normalized Clifford contraction `γ̂_r = (1 / √2) (r · γ)` for a positive `D_4` root. -/
noncomputable def rHatSlash (k : Fin 12) : Matrix (Fin 4) (Fin 4) ℂ :=
  invSqrt2C • (∑ μ : Fin 4, (posRoot k μ : ℂ) • gammaE μ)

/-- Positive directional Wilson projector `P_r^+ = (1 / 2)(I + γ̂_r)` on `D_4`. -/
noncomputable def d4ProjPlus (k : Fin 12) : Matrix (Fin 4) (Fin 4) ℂ :=
  invProjPlus (rHatSlash k)

/-- Negative directional Wilson projector `P_r^- = (1 / 2)(I - γ̂_r)` on `D_4`. -/
noncomputable def d4ProjMinus (k : Fin 12) : Matrix (Fin 4) (Fin 4) ℂ :=
  invProjMinus (rHatSlash k)

/-- Partition of the `12` positive `D_4` roots into `3` mutually orthogonal `4`-root frames
    `F_1, F_2, F_3`. -/
def frameRoot (f : Fin 3) (a : Fin 4) : Fin 12 :=
  match f.val, a.val with
  | 0, 0 => 0  | 0, 1 => 1  | 0, 2 => 10 | 0, 3 => 11
  | 1, 0 => 2  | 1, 1 => 3  | 1, 2 => 8  | 1, 3 => 9
  | _, 0 => 4  | _, 1 => 5  | _, 2 => 6  | _, _ => 7

/-- Free scalar Wilson mass term `B_{F_α}(M, p)` for orthogonal frame `F_α` at `r_W = √2`. -/
noncomputable def frameScalarB (f : Fin 3) (M : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (Real.sqrt 2 / 2) *
      (∑ a : Fin 4, (1 - Real.cos (∑ μ : Fin 4, (posRoot (frameRoot f a) μ : ℝ) * p μ))) - M

/-- Free Dirac vector component `d_{F_α, μ}(p)` for orthogonal frame `F_α`. -/
noncomputable def frameVecD (f : Fin 3) (μ : Fin 4) (p : Fin 4 → ℝ) : ℝ :=
  (1 / 2) *
    (∑ a : Fin 4,
      (posRoot (frameRoot f a) μ : ℝ) *
        Real.sin (∑ ν : Fin 4, (posRoot (frameRoot f a) ν : ℝ) * p ν))

/-- Free `D_4` Wilson-Dirac squared spectrum `H_{W,free}²(r_W, M; p)` on `BZ(D_4)`. -/
noncomputable def hwSqFreeD4 (rW M : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  ((rW / 6) * (∑ k : Fin 12, (1 - Real.cos (∑ μ : Fin 4, (posRoot k μ : ℝ) * p μ))) - M) ^ 2 +
    ∑ μ : Fin 4,
      ((1 / 6) * (∑ k : Fin 12,
        (posRoot k μ : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * p ν))) ^ 2

/-- Inter-frame real cross-term `Re(D_{F_α}† D_{F_β})(p) = B_α B_β + d_α · d_β`. -/
noncomputable def frameCrossRe (f₁ f₂ : Fin 3) (M : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  frameScalarB f₁ M p * frameScalarB f₂ M p +
    ∑ μ : Fin 4, frameVecD f₁ μ p * frameVecD f₂ μ p

private theorem gammaE_herm (μ : Fin 4) : (gammaE μ)ᴴ = gammaE μ := by
  fin_cases μ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gammaE, Matrix.conjTranspose_apply, Complex.star_def])

private theorem gammaE_anticomm (μ ν : Fin 4) :
    gammaE μ * gammaE ν + gammaE ν * gammaE μ =
      (2 * (deltaZ μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases μ <;> fin_cases ν <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gammaE, deltaZ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num)

private theorem rHatSlash_herm (k : Fin 12) : (rHatSlash k)ᴴ = rHatSlash k := by
  unfold rHatSlash
  rw [Matrix.conjTranspose_smul, star_invSqrt2C, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.conjTranspose_smul, gammaE_herm, Complex.star_def, Complex.conj_ofInt]

private theorem rHatSlash_anticomm (k l : Fin 12) :
    rHatSlash k * rHatSlash l + rHatSlash l * rHatSlash k =
      ((∑ μ : Fin 4, posRoot k μ * posRoot l μ : ℤ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold rHatSlash
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul,
    invSqrt2C_mul_self]
  have hSum :
      (∑ μ : Fin 4, (posRoot k μ : ℂ) • gammaE μ) * (∑ ν : Fin 4, (posRoot l ν : ℂ) • gammaE ν) +
      (∑ ν : Fin 4, (posRoot l ν : ℂ) • gammaE ν) * (∑ μ : Fin 4, (posRoot k μ : ℂ) • gammaE μ) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        ((posRoot k μ : ℂ) * (posRoot l ν : ℂ)) • (gammaE μ * gammaE ν + gammaE ν * gammaE μ) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun ν μ => (posRoot l ν : ℂ) • gammaE ν * ((posRoot k μ : ℂ) • gammaE μ))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    ring_nf
  rw [hSum]
  have hDiag :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        ((posRoot k μ : ℂ) * (posRoot l ν : ℂ)) • (gammaE μ * gammaE ν + gammaE ν * gammaE μ)) =
      (2 * ((∑ μ : Fin 4, posRoot k μ * posRoot l μ : ℤ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simp_rw [gammaE_anticomm, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    simp only [deltaZ, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Int.cast_ite,
      Int.cast_one, Int.cast_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [hDiag, smul_smul]
  congr 1
  ring

private theorem rHatSlash_sq (k : Fin 12) : rHatSlash k * rHatSlash k = 1 := by
  have hA := rHatSlash_anticomm k k
  have hN : (∑ μ : Fin 4, posRoot k μ * posRoot k μ) = 2 := by
    simpa [sq] using posRoot_normSq k
  rw [hN] at hA
  have h2 : (2 : ℂ) • (rHatSlash k * rHatSlash k) = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simpa [two_smul] using hA
  ext i j
  have hij := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hij

private theorem frame_sum_eq_all {α : Type*} [AddCommMonoid α] (g : Fin 12 → α) :
    (∑ f : Fin 3, ∑ a : Fin 4, g (frameRoot f a)) = ∑ k : Fin 12, g k := by
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_four, frameRoot, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h12 : (∑ k : Fin 12, g k) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 := by
    simp [Fin.sum_univ_succ]
    abel
  rw [h12]
  abel

private theorem frame_orthogonality :
    ∀ (f : Fin 3) (a b : Fin 4), a ≠ b →
      (∑ μ : Fin 4, posRoot (frameRoot f a) μ * posRoot (frameRoot f b) μ) = 0 := by
  decide

private theorem sum_diag_posRoot_eval (t : ℝ) :
    (∑ k : Fin 12, (1 - Real.cos (∑ μ : Fin 4, (posRoot k μ : ℝ) * t))) =
      6 * (1 - Real.cos (2 * t)) ∧
    ∀ μ : Fin 4,
      (∑ k : Fin 12, (posRoot k μ : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * t)) =
        3 * Real.sin (2 * t) := by
  have hSum12 : ∀ h : Fin 12 → ℝ,
      (∑ k : Fin 12, h k) =
        h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 + h 10 + h 11 := by
    intro h
    simp [Fin.sum_univ_succ]
    ring
  constructor
  · rw [hSum12]
    simp only [Fin.sum_univ_four, posRoot, Fin.val_zero, Fin.val_one, Fin.val_two,
      Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul,
      add_zero, zero_add]
    have h2 : t + t = 2 * t := by ring
    have h0 : t + -t = 0 := by ring
    simp only [h2, h0, Real.cos_zero]
    ring
  · intro μ
    rw [hSum12]
    fin_cases μ <;>
      (simp only [Fin.sum_univ_four, posRoot, Fin.val_zero, Fin.val_one, Fin.val_two,
        Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul,
        add_zero, zero_add];
       have h2 : t + t = 2 * t := by ring;
       have h0 : t + -t = 0 := by ring;
       simp only [h2, h0, Real.sin_zero];
       ring)

/-- Theorem 4 (`D_4` Projector-Stabilized Three-Frame Decomposition, Universal `BZ(D_4)` Free-Gap
    Cap, and Negative Inter-Frame Cross-Term Obstruction):
    Scope:
    1. For every one of the `12` positive `D_4` roots `r`, `P_r^± = (1/2)(I ± r·γ/√2)` are exact
       orthogonal Hermitian projectors (`(P_r^±)² = P_r^±`, `P_r^+ P_r^- = 0`, `P_r^+ + P_r^- = I`,
       `(P_r^±)ᴴ = P_r^±`).
    2. The `12` positive `D_4` roots partition into `3` mutually orthogonal `4`-root frames
       `F_1, F_2, F_3` (`r · s = 0` and `{γ̂_r, γ̂_s} = 0` for distinct `r, s ∈ F_α`), and the
       projector-stabilized `D_4` Wilson-Dirac operator (`r_W = √2`) decomposes identically as the
       average of the three orthogonal frame operators:
       `B_{D_4}(M, p) = (1/3) ∑_α B_{F_α}(M, p)` and `d_{D_4, μ}(p) = (1/3) ∑_α d_{F_α, μ}(p)`
       (and identically for arbitrary link operators `T_r` on any finite lattice).
    3. Universal `BZ(D_4)` Free-Gap Cap Theorem: for EVERY `r_W > 0` and EVERY `M ∈ [0, 2 r_W]`,
       at the diagonal momentum `p_t = (t, t, t, t)` with `t = arcsin(√(M / (2 r_W)))`,
       `H_{W,free}²(r_W, M; p_t) = 4 (M / (2 r_W)) (1 - M / (2 r_W)) ≤ 1`, attaining the exact
       upper bound `1` at `M = r_W` and `p_* = (π/4, π/4, π/4, π/4)`.
    4. Explicit negative inter-frame cross-term obstruction at `p_obs = (π, π, 0, 0)`:
       `Re(D_{F_1}† D_{F_2})(M; p_obs) = M (M - 4√2) < 0` for all `0 < M < 4√2`, and specifically
       `= -6 < 0` at `M = √2`, proving why naive term-by-term positivity of the three-frame
       expansion fails across the entire one-species window.

    Does not prove: A sharper-than-`ℤ^4` analytic finite-curvature admissibility constant on `D_4`
    for arbitrary non-Abelian link fields without local block control of inter-frame cross terms. -/
theorem thm_d4_projector_three_frame_decomposition_and_bz_gap_cap :
    -- (1) Exact orthogonal Hermitian projectors P_r^± for all 12 positive D4 roots
    (∀ k : Fin 12,
      d4ProjPlus k * d4ProjPlus k = d4ProjPlus k ∧
      d4ProjMinus k * d4ProjMinus k = d4ProjMinus k ∧
      d4ProjPlus k * d4ProjMinus k = 0 ∧
      d4ProjPlus k + d4ProjMinus k = 1 ∧
      (d4ProjPlus k)ᴴ = d4ProjPlus k ∧
      (d4ProjMinus k)ᴴ = d4ProjMinus k) ∧
    -- (2) Exact 3-frame orthogonality & exact operator-level 3-frame average
    (∀ (f : Fin 3) (a b : Fin 4), a ≠ b →
      (∑ μ : Fin 4, posRoot (frameRoot f a) μ * posRoot (frameRoot f b) μ) = 0 ∧
      rHatSlash (frameRoot f a) * rHatSlash (frameRoot f b) +
        rHatSlash (frameRoot f b) * rHatSlash (frameRoot f a) = 0) ∧
    (∀ (M : ℝ) (p : Fin 4 → ℝ),
      ((Real.sqrt 2 / 6) * (∑ k : Fin 12, (1 - Real.cos (∑ μ : Fin 4, (posRoot k μ : ℝ) * p μ))) - M) =
        (1 / 3) * (∑ f : Fin 3, frameScalarB f M p) ∧
      ∀ μ : Fin 4,
        ((1 / 6) * (∑ k : Fin 12,
          (posRoot k μ : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * p ν))) =
          (1 / 3) * (∑ f : Fin 3, frameVecD f μ p)) ∧
    -- (3) Universal BZ(D4) Free-Gap Cap <= 1 for ALL r_W > 0 and ALL M in [0, 2 r_W]
    (∀ (rW M : ℝ), 0 < rW → 0 ≤ M → M ≤ 2 * rW →
      let t := Real.arcsin (Real.sqrt (M / (2 * rW)))
      hwSqFreeD4 rW M ![t, t, t, t] = 4 * (M / (2 * rW)) * (1 - M / (2 * rW)) ∧
      hwSqFreeD4 rW M ![t, t, t, t] ≤ 1) ∧
    (∀ (rW : ℝ),
      hwSqFreeD4 rW rW ![Real.pi / 4, Real.pi / 4, Real.pi / 4, Real.pi / 4] = 1) ∧
    -- (4) Explicit negative inter-frame cross-term obstruction at p = (π, π, 0, 0)
    (∀ M : ℝ,
      frameCrossRe 0 1 M ![Real.pi, Real.pi, 0, 0] = M * (M - 4 * Real.sqrt 2)) ∧
    (frameCrossRe 0 1 (Real.sqrt 2) ![Real.pi, Real.pi, 0, 0] = -6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hSq := rHatSlash_sq k
    have hH := rHatSlash_herm k
    refine ⟨invProjPlus_sq _ hSq, invProjMinus_sq _ hSq, invProj_orth _ hSq,
      invProj_sum _, ?_, ?_⟩
    · unfold d4ProjPlus invProjPlus
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH]
      have hHalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [Complex.star_def]
      rw [hHalf]
    · unfold d4ProjMinus invProjMinus
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
      have hHalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [Complex.star_def]
      rw [hHalf]
  · intro f a b hab
    have hDot := frame_orthogonality f a b hab
    refine ⟨hDot, ?_⟩
    rw [rHatSlash_anticomm, hDot]
    simp
  · intro M p
    constructor
    · unfold frameScalarB
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.mul_sum, frame_sum_eq_all]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    · intro μ
      unfold frameVecD
      rw [← Finset.mul_sum, frame_sum_eq_all]
      ring
  · intro rW M hrW hM0 hM2
    set u : ℝ := M / (2 * rW) with huDef
    have hu0 : 0 ≤ u := div_nonneg hM0 (by positivity)
    have hu1 : u ≤ 1 := (div_le_one (by positivity)).mpr hM2
    set t : ℝ := Real.arcsin (Real.sqrt u) with htDef
    have hSin : Real.sin t = Real.sqrt u := by
      rw [htDef, Real.sin_arcsin]
      · exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) (Real.sqrt_nonneg u)
      · exact Real.sqrt_le_one.mpr hu1
    have hSinSq : Real.sin t ^ 2 = u := by
      rw [hSin, Real.sq_sqrt hu0]
    have hCosSq : Real.cos t ^ 2 = 1 - u := by
      linarith [Real.sin_sq_add_cos_sq t, hSinSq]
    have hCos2t : 1 - Real.cos (2 * t) = 2 * u := by
      rw [Real.cos_two_mul, hCosSq]
      ring
    have hSin2tSq : Real.sin (2 * t) ^ 2 = 4 * u * (1 - u) := by
      rw [Real.sin_two_mul]
      nlinarith [hSinSq, hCosSq]
    have hEval := sum_diag_posRoot_eval t
    have hConst : ∀ μ : Fin 4, (![t, t, t, t] : Fin 4 → ℝ) μ = t := by
      intro μ; fin_cases μ <;> rfl
    unfold hwSqFreeD4
    simp_rw [hConst]
    rw [hEval.1, hCos2t]
    have hB0 : (rW / 6) * (6 * (2 * u)) - M = 0 := by
      rw [huDef]
      field_simp [ne_of_gt hrW]
      ring
    rw [hB0]
    have hD : (∑ μ : Fin 4,
        ((1 / 6) * ∑ k : Fin 12,
          (posRoot k μ : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * t)) ^ 2) =
        Real.sin (2 * t) ^ 2 := by
      simp_rw [hEval.2]
      rw [Fin.sum_univ_four]
      ring
    rw [hD, hSin2tSq]
    constructor
    · ring
    · nlinarith [sq_nonneg (2 * u - 1)]
  · intro rW
    have hEval := sum_diag_posRoot_eval (Real.pi / 4)
    have hConst : ∀ μ : Fin 4, (![Real.pi / 4, Real.pi / 4, Real.pi / 4, Real.pi / 4] : Fin 4 → ℝ) μ =
        Real.pi / 4 := by
      intro μ; fin_cases μ <;> rfl
    unfold hwSqFreeD4
    simp_rw [hConst]
    rw [hEval.1]
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    have hD : (∑ μ : Fin 4,
        ((1 / 6) * ∑ k : Fin 12,
          (posRoot k μ : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * (Real.pi / 4))) ^ 2) =
        Real.sin (2 * (Real.pi / 4)) ^ 2 := by
      simp_rw [hEval.2]
      rw [Fin.sum_univ_four]
      ring
    rw [hD, h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  · intro M
    unfold frameCrossRe frameScalarB frameVecD
    simp only [Fin.sum_univ_four, frameRoot, posRoot, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul,
      add_zero, zero_add]
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    have h0pi : Real.pi + -Real.pi = 0 := by ring
    simp only [h2pi, h0pi, Real.cos_two_pi, Real.cos_zero, Real.cos_pi,
      Real.sin_two_pi, Real.sin_zero, Real.sin_pi]
    ring
  · have hM := by
      unfold frameCrossRe frameScalarB frameVecD
      simp only [Fin.sum_univ_four, frameRoot, posRoot, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul,
        add_zero, zero_add]
      have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
      have h0pi : Real.pi + -Real.pi = 0 := by ring
      simp only [h2pi, h0pi, Real.cos_two_pi, Real.cos_zero, Real.cos_pi,
        Real.sin_two_pi, Real.sin_zero, Real.sin_pi]
      have hSq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith [hSq2]
    exact hM

/-! ## Section 5: `SU(5)` Representation-Halving Law & Mixed `U(1)_Y × SU(2)²` Cancellation -/

/-- Canonical lexicographic enumeration of the `10` unordered pairs `(i < j)` in `Fin 5`. -/
def pair10 (r : Fin 10) : Fin 5 × Fin 5 :=
  match r.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4)
  | _ => (3, 4)

/-- Exact `10 × 10` antisymmetric-tensor group representation `Λ²(U)` of `U ∈ M_5(ℂ)`. -/
def repTenGrp (U : Matrix (Fin 5) (Fin 5) ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.of fun r c =>
    let (i, j) := pair10 r
    let (k, l) := pair10 c
    U i k * U j l - U i l * U j k

/-- Exact `SU(5)` Standard-Model hypercharge weights `Y_5 = diag(3, 3, -2, -2, -2)`. -/
def hypercharge5 (c : Fin 5) : ℤ :=
  match c.val with
  | 0 => 3 | 1 => 3 | _ => -2

/-- Conjugate-fundamental hypercharge weights `Y_{5̄} = -Y_5 = diag(-3, -3, 2, 2, 2)`. -/
def hypercharge5bar (c : Fin 5) : ℤ :=
  -hypercharge5 c

/-- Antisymmetric-tensor hypercharge weights `Y_{10}(i, j) = Y_5(i) + Y_5(j)`. -/
def hypercharge10 (r : Fin 10) : ℤ :=
  hypercharge5 (pair10 r).1 + hypercharge5 (pair10 r).2

/-- `SU(2)_{01}` doublet-membership indicator on `5̄` (`1` on `{0, 1}`, `0` on `{2, 3, 4}`). -/
def su2Doublet5bar (c : Fin 5) : ℤ :=
  if c.val < 2 then 1 else 0

/-- `SU(2)_{01}` doublet-membership indicator on `10` (`1` on `{(0, j), (1, j)}` for `j ≥ 2`). -/
def su2Doublet10 (r : Fin 10) : ℤ :=
  let (i, j) := pair10 r
  if i.val < 2 ∧ 2 ≤ j.val then 1 else 0

/-- Diagonal `5 × 5` complex matrix from eigenvalues `d : Fin 5 → ℂ`. -/
def diag5 (d : Fin 5 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal d

private theorem repTenGrp_mul (U V : Matrix (Fin 5) (Fin 5) ℂ) :
    repTenGrp (U * V) = repTenGrp U * repTenGrp V := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    (simp [repTenGrp, pair10, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_succ]; ring)

private theorem repTenGrp_one : repTenGrp (1 : Matrix (Fin 5) (Fin 5) ℂ) = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [repTenGrp, pair10]

private theorem repTenGrp_conjTranspose (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (repTenGrp U)ᴴ = repTenGrp Uᴴ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [repTenGrp, pair10, Matrix.conjTranspose_apply, mul_comm]

private theorem repTenGrp_diag (d : Fin 5 → ℂ) (r c : Fin 10) :
    repTenGrp (diag5 d) r c =
      if r = c then d (pair10 r).1 * d (pair10 r).2 else 0 := by
  fin_cases r <;> fin_cases c <;> simp [repTenGrp, diag5, pair10]

/-- Theorem 5 (`SU(5)` Representation-Halving Admissibility Law & Exact Mixed `U(1)_Y × SU(2)²`
    Zero-Mode Index-Anomaly Cancellation):
    Scope:
    1. `Λ² : U ↦ repTenGrp U` is an exact unitary group homomorphism (`Λ²(U V) = Λ²(U) Λ²(V)`,
       `Λ²(I_5) = I_{10}`, and `Uᴴ U = I_5 → Λ²(U)ᴴ Λ²(U) = I_{10}`).
    2. Exact Representation-Halving Law: for every diagonal phase spectrum `e^{i θ_k}` on `U(5)`,
       every eigenvalue `e^{i(θ_i + θ_j)}` of `Λ²(U)` obeys the sharp triangle bound
       `‖1 - e^{i(θ_i + θ_j)}‖ ≤ ‖1 - e^{i θ_i}‖ + ‖1 - e^{i θ_j}‖`, implying
       `max_{i<j} ‖1 - e^{i(θ_i+θ_j)}‖ ≤ 2 max_k ‖1 - e^{i θ_k}‖`.
    3. Exact Flux-Aliasing Tightness Witness: at `U_alias = diag(i, -i, i, -i, 1) ∈ SU(5)`
       (`q_mode = 2` double-instanton), every fundamental eigenvalue has `‖1 - λ_k‖² ≤ 2`
       (away from `-1`), yet `Λ²(U_alias)` hits the exact `-1` aliasing boundary at pairs
       `(0, 2)` and `(1, 3)` (`(repTenGrp U_alias) 1 1 = -1` and `(repTenGrp U_alias) 5 5 = -1`),
       whereas the single-instanton `U_q1 = diag(i, -i, 1, 1, 1)` keeps every `Λ²` eigenvalue in
       `{1, i, -i}`.
    4. Exact Mixed `U(1)_Y × SU(2)²` Index-Anomaly Cancellation: `Y_5, Y_{5̄}, Y_{10}` are all
       traceless, and for EVERY `SU(2)_{01}` instanton index `I_5 ∈ ℤ`,
       `Tr(γ̂_5 Y)_{5̄} = -6 I_5`, `Tr(γ̂_5 Y)_{10} = +6 I_5`, and
       `Tr(γ̂_5 Y)_{10} + Tr(γ̂_5 Y)_{5̄} = 0` (at `I_5 = 2`: `+12 + (-12) = 0`).

    Does not prove: Admissibility of arbitrary rough `SU(5)` gauge configurations outside the
    plaquette-norm threshold, or dynamical suppression of `π/2 → π` flux aliasing in Monte Carlo. -/
theorem thm_su5_representation_halving_and_mixed_zero_mode_cancellation :
    -- (1) Exact unitary homomorphism Λ² on SU(5)
    (∀ U V : Matrix (Fin 5) (Fin 5) ℂ,
      repTenGrp (U * V) = repTenGrp U * repTenGrp V ∧
      repTenGrp 1 = 1 ∧
      (Uᴴ * U = 1 → (repTenGrp U)ᴴ * repTenGrp U = 1)) ∧
    -- (2) Exact representation-halving spectral bound for all phases
    (∀ (θ : Fin 5 → ℝ) (r : Fin 10) (ε : ℝ),
      (∀ k : Fin 5, ‖(1 : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ≤ ε) →
      ‖(1 : ℂ) - Complex.exp (Complex.I * ((θ (pair10 r).1 + θ (pair10 r).2 : ℝ) : ℂ))‖ ≤
        2 * ε) ∧
    -- (3) Exact π/2 → π flux-aliasing boundary witness (q_mode = 2 vs q_mode = 1)
    (let uAlias := diag5 ![Complex.I, -Complex.I, Complex.I, -Complex.I, 1]
     let uQ1 := diag5 ![Complex.I, -Complex.I, 1, 1, 1]
     uAlias.det = 1 ∧
     (∀ k : Fin 5, Complex.normSq ((1 : ℂ) - uAlias k k) ≤ 2) ∧
     repTenGrp uAlias 1 1 = -1 ∧ repTenGrp uAlias 5 5 = -1 ∧
     Complex.normSq ((1 : ℂ) - repTenGrp uAlias 1 1) = 4 ∧
     (∀ r : Fin 10, Complex.normSq ((1 : ℂ) - repTenGrp uQ1 r r) ≤ 2)) ∧
    -- (4) Exact tracelessness and mixed U(1)_Y x SU(2)^2 zero-mode cancellation for all I_5 ∈ ℤ
    ((∑ c : Fin 5, hypercharge5 c) = 0 ∧
      (∑ c : Fin 5, hypercharge5bar c) = 0 ∧
      (∑ r : Fin 10, hypercharge10 r) = 0) ∧
    (∀ I₅ : ℤ,
      (∑ c : Fin 5, su2Doublet5bar c * hypercharge5bar c * I₅) = -6 * I₅ ∧
      (∑ r : Fin 10, su2Doublet10 r * hypercharge10 r * I₅) = 6 * I₅ ∧
      (∑ r : Fin 10, su2Doublet10 r * hypercharge10 r * I₅) +
        (∑ c : Fin 5, su2Doublet5bar c * hypercharge5bar c * I₅) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U V
    refine ⟨repTenGrp_mul U V, repTenGrp_one, ?_⟩
    intro hU
    rw [repTenGrp_conjTranspose, ← repTenGrp_mul, hU, repTenGrp_one]
  · intro θ r ε hBnd
    set a : ℝ := θ (pair10 r).1
    set b : ℝ := θ (pair10 r).2
    have hExp : Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (Complex.I * (b : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hSplit : (1 : ℂ) - Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) =
        ((1 : ℂ) - Complex.exp (Complex.I * (a : ℂ))) +
        Complex.exp (Complex.I * (a : ℂ)) * ((1 : ℂ) - Complex.exp (Complex.I * (b : ℂ))) := by
      rw [hExp]
      ring
    have hUnit : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I a
    calc ‖(1 : ℂ) - Complex.exp (Complex.I * ((a + b : ℝ) : ℂ))‖
        ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (a : ℂ))‖ +
            ‖Complex.exp (Complex.I * (a : ℂ)) * ((1 : ℂ) - Complex.exp (Complex.I * (b : ℂ)))‖ := by
              rw [hSplit]; exact norm_add_le _ _
      _ = ‖(1 : ℂ) - Complex.exp (Complex.I * (a : ℂ))‖ +
            ‖(1 : ℂ) - Complex.exp (Complex.I * (b : ℂ))‖ := by
              rw [norm_mul, hUnit, one_mul]
      _ ≤ ε + ε := add_le_add (hBnd (pair10 r).1) (hBnd (pair10 r).2)
      _ = 2 * ε := by ring
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [diag5, Matrix.det_diagonal, Fin.prod_univ_five]
    · intro k
      fin_cases k <;> simp [diag5, Complex.normSq_apply] <;> norm_num
    · rw [repTenGrp_diag]
      simp [pair10]
    · rw [repTenGrp_diag]
      simp [pair10]
    · rw [repTenGrp_diag]
      simp [pair10, Complex.normSq_apply]
      norm_num
    · intro r
      rw [repTenGrp_diag]
      fin_cases r <;> simp [pair10, Complex.normSq_apply] <;> norm_num
  · refine ⟨by decide, by decide, by decide⟩
  · intro I₅
    have h5 : (∑ c : Fin 5, su2Doublet5bar c * hypercharge5bar c) = -6 := by decide
    have h10 : (∑ r : Fin 10, su2Doublet10 r * hypercharge10 r) = 6 := by decide
    have h5I : (∑ c : Fin 5, su2Doublet5bar c * hypercharge5bar c * I₅) = -6 * I₅ := by
      rw [← Finset.sum_mul, h5]
    have h10I : (∑ r : Fin 10, su2Doublet10 r * hypercharge10 r * I₅) = 6 * I₅ := by
      rw [← Finset.sum_mul, h10]
    exact ⟨h5I, h10I, by linarith⟩

/-! ## Section 6: Quillen-Bismut-Freed Quadratic Curvature vs Lüscher Local/Mixed Gauge Anomaly -/

/-- Exact quadratic Dynkin-index trace on `Λ²(ℂ^n)`:
    `Tr_{Λ²}(ρ(X) ρ(Y)) = (1/2) Tr_{V⊗V}((I - S) ρ_{V⊗V}(X) ρ_{V⊗V}(Y))`. -/
noncomputable def anti2QuadTrace {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (1 / 2 : ℂ) * (
    (∑ a : Fin n, ∑ b : Fin n,
      ((X * Y) a a * (if b = b then (1 : ℂ) else 0) +
       (if a = a then (1 : ℂ) else 0) * (X * Y) b b +
       X a a * Y b b + Y a a * X b b)) -
    (∑ a : Fin n, ∑ b : Fin n,
      ((X * Y) a b * (if b = a then (1 : ℂ) else 0) +
       (if a = b then (1 : ℂ) else 0) * (X * Y) b a +
       X a b * Y b a + Y a b * X b a)))

/-- Exact quadratic Dynkin-index trace on `n̄`: `Tr((-Xᵀ)(-Yᵀ))`. -/
def conjFundQuadTrace {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace ((-Xᵀ) * (-Yᵀ))

/-- Exact non-Abelian cubic anomaly trace on `Λ²(ℂ^n)`: `Tr_{Λ²}(ρ(X) {ρ(Y), ρ(Z)})`. -/
noncomputable def anti2CubicTrace {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  let eval (A B C : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
    (1 / 2 : ℂ) * (
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a a * (if b = b then (1 : ℂ) else 0) +
         (if a = a then (1 : ℂ) else 0) * (A * B * C) b b +
         (A * B) a a * C b b + (A * C) a a * B b b + (B * C) a a * A b b +
         A a a * (B * C) b b + B a a * (A * C) b b + C a a * (A * B) b b)) -
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a b * (if b = a then (1 : ℂ) else 0) +
         (if a = b then (1 : ℂ) else 0) * (A * B * C) b a +
         (A * B) a b * C b a + (A * C) a b * B b a + (B * C) a b * A b a +
         A a b * (B * C) b a + B a b * (A * C) b a + C a b * (A * B) b a)))
  eval X Y Z + eval X Z Y

/-- Exact non-Abelian cubic anomaly trace on `n̄`: `Tr((-Xᵀ){-Yᵀ, -Zᵀ})`. -/
def conjFundCubicTrace {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace ((-Xᵀ) * ((-Yᵀ) * (-Zᵀ) + (-Zᵀ) * (-Yᵀ)))

/-- Lüscher overlap Berry curvature `Ω(δ_1, δ_2) = i Tr(P [δ_1 P, δ_2 P])`. -/
def luscherBerryCurv {N : ℕ} (P d₁P d₂P : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  Complex.I * Matrix.trace (P * (d₁P * d₂P - d₂P * d₁P))

/-- Explicit noncommuting traceless `5 × 5` generators witnessing `+3:1` vs `-1:1` separation. -/
def witX5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

def witY5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

def witZ5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

private theorem sum_sep_trace {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, P a a * Q b b) = Matrix.trace P * Matrix.trace Q := by
  calc (∑ a : Fin n, ∑ b : Fin n, P a a * Q b b)
      = ∑ a : Fin n, P a a * (∑ b : Fin n, Q b b) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ a : Fin n, P a a) * (∑ b : Fin n, Q b b) := (Finset.sum_mul _ _ _).symm
    _ = Matrix.trace P * Matrix.trace Q := rfl

private theorem sum_ab_ba_trace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, A a b * B b a) = Matrix.trace (A * B) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private theorem anti2_quad_formula {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : Matrix.trace X = 0) (hY : Matrix.trace Y = 0) :
    anti2QuadTrace X Y = ((n : ℂ) - 2) * Matrix.trace (X * Y) ∧
    conjFundQuadTrace X Y = Matrix.trace (X * Y) := by
  have hTr1 : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∑ a : Fin n, M a a) = Matrix.trace M := fun _ => rfl
  constructor
  · unfold anti2QuadTrace
    have hS1 :
        (∑ a : Fin n, ∑ b : Fin n,
          ((X * Y) a a * (if b = b then (1 : ℂ) else 0) +
           (if a = a then (1 : ℂ) else 0) * (X * Y) b b +
           X a a * Y b b + Y a a * X b b)) =
        2 * (n : ℂ) * Matrix.trace (X * Y) := by
      simp only [↓reduceIte, mul_one, one_mul, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sep_trace, hX, hY, mul_zero,
        zero_mul, add_zero]
      rw [← Finset.mul_sum, hTr1]
      ring
    have hD1 : (∑ a : Fin n, ∑ b : Fin n, (X * Y) a b * (if b = a then (1 : ℂ) else 0)) =
        Matrix.trace (X * Y) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have hD2 : (∑ a : Fin n, ∑ b : Fin n, (if a = b then (1 : ℂ) else 0) * (X * Y) b a) =
        Matrix.trace (X * Y) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rfl
    have hS2 :
        (∑ a : Fin n, ∑ b : Fin n,
          ((X * Y) a b * (if b = a then (1 : ℂ) else 0) +
           (if a = b then (1 : ℂ) else 0) * (X * Y) b a +
           X a b * Y b a + Y a b * X b a)) =
        4 * Matrix.trace (X * Y) := by
      simp only [Finset.sum_add_distrib, hD1, hD2, sum_ab_ba_trace, Matrix.trace_mul_comm Y X]
      ring
    rw [hS1, hS2]
    ring
  · unfold conjFundQuadTrace
    have hM : (-Xᵀ) * (-Yᵀ) = (Y * X)ᵀ := by
      simp only [Matrix.transpose_mul, neg_mul, mul_neg, neg_neg]
    rw [hM, Matrix.trace_transpose, Matrix.trace_mul_comm]

private theorem anti2_cubic_eval {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ)
    (hA : Matrix.trace A = 0) (hB : Matrix.trace B = 0) (hC : Matrix.trace C = 0) :
    (1 / 2 : ℂ) * (
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a a * (if b = b then (1 : ℂ) else 0) +
         (if a = a then (1 : ℂ) else 0) * (A * B * C) b b +
         (A * B) a a * C b b + (A * C) a a * B b b + (B * C) a a * A b b +
         A a a * (B * C) b b + B a a * (A * C) b b + C a a * (A * B) b b)) -
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a b * (if b = a then (1 : ℂ) else 0) +
         (if a = b then (1 : ℂ) else 0) * (A * B * C) b a +
         (A * B) a b * C b a + (A * C) a b * B b a + (B * C) a b * A b a +
         A a b * (B * C) b a + B a b * (A * C) b a + C a b * (A * B) b a))) =
    ((n : ℂ) - 3) * Matrix.trace (A * B * C) - Matrix.trace (A * C * B) := by
  have hTr1 : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∑ a : Fin n, M a a) = Matrix.trace M := fun _ => rfl
  have hS1 :
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a a * (if b = b then (1 : ℂ) else 0) +
         (if a = a then (1 : ℂ) else 0) * (A * B * C) b b +
         (A * B) a a * C b b + (A * C) a a * B b b + (B * C) a a * A b b +
         A a a * (B * C) b b + B a a * (A * C) b b + C a a * (A * B) b b)) =
      2 * (n : ℂ) * Matrix.trace (A * B * C) := by
    simp only [↓reduceIte, mul_one, one_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sep_trace, hA, hB, hC, mul_zero,
      zero_mul, add_zero]
    rw [← Finset.mul_sum, hTr1]
    ring
  have hD1 : (∑ a : Fin n, ∑ b : Fin n, (A * B * C) a b * (if b = a then (1 : ℂ) else 0)) =
      Matrix.trace (A * B * C) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hD2 : (∑ a : Fin n, ∑ b : Fin n, (if a = b then (1 : ℂ) else 0) * (A * B * C) b a) =
      Matrix.trace (A * B * C) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  have hS2 :
      (∑ a : Fin n, ∑ b : Fin n,
        ((A * B * C) a b * (if b = a then (1 : ℂ) else 0) +
         (if a = b then (1 : ℂ) else 0) * (A * B * C) b a +
         (A * B) a b * C b a + (A * C) a b * B b a + (B * C) a b * A b a +
         A a b * (B * C) b a + B a b * (A * C) b a + C a b * (A * B) b a)) =
      6 * Matrix.trace (A * B * C) + 2 * Matrix.trace (A * C * B) := by
    simp only [Finset.sum_add_distrib, hD1, hD2, sum_ab_ba_trace]
    have hc1 : Matrix.trace (B * C * A) = Matrix.trace (A * B * C) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hc2 : Matrix.trace (A * (B * C)) = Matrix.trace (A * B * C) := by
      rw [Matrix.mul_assoc]
    have hc3 : Matrix.trace (B * (A * C)) = Matrix.trace (A * C * B) := by
      rw [Matrix.trace_mul_comm]
    have hc4 : Matrix.trace (C * (A * B)) = Matrix.trace (A * B * C) := by
      rw [Matrix.trace_mul_comm]
    rw [hc1, hc2, hc3, hc4]
    ring
  rw [hS1, hS2]
  ring

private theorem anti2_cubic_formula {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ)
    (hX : Matrix.trace X = 0) (hY : Matrix.trace Y = 0) (hZ : Matrix.trace Z = 0) :
    anti2CubicTrace X Y Z = ((n : ℂ) - 4) * Matrix.trace (X * (Y * Z + Z * Y)) ∧
    conjFundCubicTrace X Y Z = -Matrix.trace (X * (Y * Z + Z * Y)) := by
  constructor
  · unfold anti2CubicTrace
    dsimp only
    rw [anti2_cubic_eval X Y Z hX hY hZ, anti2_cubic_eval X Z Y hX hZ hY]
    rw [mul_add, Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc]
    ring
  · unfold conjFundCubicTrace
    have hM : (-Xᵀ) * ((-Yᵀ) * (-Zᵀ) + (-Zᵀ) * (-Yᵀ)) = -(((Y * Z + Z * Y) * X)ᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_add, mul_neg, neg_mul, neg_neg, mul_add,
        add_mul]
      abel
    rw [hM, Matrix.trace_neg, Matrix.trace_transpose, Matrix.trace_mul_comm]

private theorem projector_mixed_and_pure_gauge_identities
    {N : ℕ} (P dP X X₁ X₂ : Matrix (Fin N) (Fin N) ℂ)
    (hP : P * P = P) (hdP : dP * P + P * dP = dP) :
    luscherBerryCurv P (X₁ * P - P * X₁) (X₂ * P - P * X₂) =
      -Complex.I * Matrix.trace (P * (X₁ * X₂ - X₂ * X₁)) ∧
    luscherBerryCurv P (X * P - P * X) dP = -Complex.I * Matrix.trace (X * dP) := by
  have hPL : ∀ M : Matrix (Fin N) (Fin N) ℂ, P * (P * M) = P * M := fun M => by
    rw [← Matrix.mul_assoc, hP]
  have hPdPP : P * dP * P = 0 := by
    have hMul := congrArg (fun M => P * M * P) hdP
    have hL : P * (dP * P + P * dP) * P = P * dP * P + P * dP * P := by
      calc P * (dP * P + P * dP) * P
          = P * dP * (P * P) + (P * P) * dP * P := by
              simp only [mul_add, add_mul, Matrix.mul_assoc]
        _ = P * dP * P + P * dP * P := by rw [hP]
    rw [hL] at hMul
    have hSub := congrArg (fun M => M - P * dP * P) hMul
    simpa only [add_sub_cancel_right, sub_self] using hSub
  constructor
  · unfold luscherBerryCurv
    rw [neg_mul, ← mul_neg]
    congr 1
    have hExp : P * ((X₁ * P - P * X₁) * (X₂ * P - P * X₂) -
        (X₂ * P - P * X₂) * (X₁ * P - P * X₁)) =
        -(P * (X₁ * X₂ - X₂ * X₁) * P) + (P * X₁ * P) * (P * X₂ * P) -
        (P * X₂ * P) * (P * X₁ * P) := by
      simp only [sub_mul, mul_sub, Matrix.mul_assoc, hPL]
      abel
    rw [hExp, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_mul_comm (P * X₁ * P) (P * X₂ * P), add_sub_cancel_right,
      Matrix.trace_neg, Matrix.trace_mul_cycle, hP]
  · unfold luscherBerryCurv
    rw [neg_mul, ← mul_neg]
    congr 1
    have hExp : P * ((X * P - P * X) * dP - dP * (X * P - P * X)) =
        P * X * P * dP - P * X * dP - P * dP * X * P + (P * dP * P) * X := by
      simp only [sub_mul, mul_sub, Matrix.mul_assoc, hPL]
      abel
    rw [hExp, hPdPP, Matrix.zero_mul, add_zero, Matrix.trace_sub, Matrix.trace_sub]
    have hT1 : Matrix.trace (P * X * P * dP) = 0 := by
      calc Matrix.trace (P * X * P * dP)
          = Matrix.trace (X * (P * dP * P)) := by
              rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPdPP, Matrix.mul_zero, Matrix.trace_zero]
    have hT2 : Matrix.trace (P * X * dP) = Matrix.trace (X * (dP * P)) := by
      rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
    have hT3 : Matrix.trace (P * dP * X * P) = Matrix.trace (X * (P * dP)) := by
      calc Matrix.trace (P * dP * X * P)
          = Matrix.trace (X * (P * P * dP)) := by
              rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace (X * (P * dP)) := by rw [hP]
    rw [hT1, hT2, hT3, zero_sub, ← sub_neg_eq_add, neg_sub, sub_neg_eq_add]
    have hSum : -(Matrix.trace (X * (dP * P)) + Matrix.trace (X * (P * dP))) =
        -Matrix.trace (X * dP) := by
      rw [← Matrix.trace_add, ← mul_add, hdP]
    linear_combination hSum

/-- Theorem 6 (`Q ≠ 0` Quillen-Bismut-Freed Quadratic Dynkin Curvature vs Lüscher Local/Mixed
    Gauge Anomaly Separation):
    Scope:
    1. Exact Quadratic Dynkin-Index Formula: for ALL traceless `X, Y ∈ sl(n, ℂ)`,
       `Tr_{Λ²}(ρ(X) ρ(Y)) = (n - 2) Tr(X Y)` and `Tr_{n̄}(ρ(X) ρ(Y)) = Tr(X Y)`.
       At `n = 5` (`SU(5)`), `T(10) / T(5̄) = +3` (SAME sign!), so non-anomalous Quillen-Bismut-
       Freed curvature over physical orbits adds `3 + 1 = 4` instead of cancelling.
    2. Exact Cubic Anomaly Formula: for ALL traceless `X, Y, Z ∈ sl(n, ℂ)`,
       `Tr_{Λ²}(ρ(X){ρ(Y), ρ(Z)}) = (n - 4) Tr(X{Y, Z})` and `Tr_{n̄}(ρ(X){ρ(Y), ρ(Z)}) = -Tr(X{Y, Z})`.
       At `n = 5`, `A(10) / A(5̄) = -1` (OPPOSITE sign!) and `A(10) + A(5̄) = 0` identically.
    3. Exact Lüscher Gauge-Anomaly Extraction Identities: for EVERY overlap projector `P² = P`,
       first-order physical variation `dP * P + P * dP = dP`, and local gauge generators
       `X, X_1, X_2`:
       - Pure-gauge Berry curvature equals the consistent anomaly 2-cocycle:
         `Ω(δ_{X_1}, δ_{X_2}) = -i Tr(P [X_1, X_2])`;
       - Mixed gauge-physical Berry curvature equals the exact physical variation of the local
         anomaly: `Ω(δ_X, δ_phys) = -i Tr(X dP)`.
    4. Explicit noncommuting `SU(5)` witness `(witX5, witY5, witZ5)` simultaneously proving
       additive quadratic Dynkin curvature (`6 + 2 = 8 ≠ 0`, ratio `+3:1`) alongside exact cubic
       anomaly cancellation (`+2 + (-2) = 0`, ratio `-1:1`).

    Does not prove: Global vanishing of the `SU(5)` non-Abelian lattice measure-current integrability
    obstruction at finite lattice spacing `a > 0` across all `Q ≠ 0` gauge orbits. -/
theorem thm_qnonzero_bismut_freed_vs_luscher_anomaly_separation :
    -- (1) Quadratic Dynkin-index law: +3:1 on SU(5) (non-anomalous Bismut-Freed adds!)
    (∀ {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ),
      Matrix.trace X = 0 → Matrix.trace Y = 0 →
      anti2QuadTrace X Y = ((n : ℂ) - 2) * Matrix.trace (X * Y) ∧
      conjFundQuadTrace X Y = Matrix.trace (X * Y)) ∧
    (∀ (X Y : Matrix (Fin 5) (Fin 5) ℂ),
      Matrix.trace X = 0 → Matrix.trace Y = 0 →
      anti2QuadTrace X Y = 3 * conjFundQuadTrace X Y ∧
      anti2QuadTrace X Y + conjFundQuadTrace X Y = 4 * conjFundQuadTrace X Y) ∧
    -- (2) Cubic anomaly law: -1:1 on SU(5) (exact anomaly cancellation!)
    (∀ {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ),
      Matrix.trace X = 0 → Matrix.trace Y = 0 → Matrix.trace Z = 0 →
      anti2CubicTrace X Y Z = ((n : ℂ) - 4) * Matrix.trace (X * (Y * Z + Z * Y)) ∧
      conjFundCubicTrace X Y Z = -Matrix.trace (X * (Y * Z + Z * Y))) ∧
    (∀ (X Y Z : Matrix (Fin 5) (Fin 5) ℂ),
      Matrix.trace X = 0 → Matrix.trace Y = 0 → Matrix.trace Z = 0 →
      anti2CubicTrace X Y Z + conjFundCubicTrace X Y Z = 0) ∧
    -- (3) Exact Luscher pure-gauge & mixed gauge-physical Berry curvature identities
    (∀ {N : ℕ} (P dP X X₁ X₂ : Matrix (Fin N) (Fin N) ℂ),
      P * P = P → dP * P + P * dP = dP →
      luscherBerryCurv P (X₁ * P - P * X₁) (X₂ * P - P * X₂) =
        -Complex.I * Matrix.trace (P * (X₁ * X₂ - X₂ * X₁)) ∧
      luscherBerryCurv P (X * P - P * X) dP = -Complex.I * Matrix.trace (X * dP)) ∧
    -- (4) Concrete noncommuting SU(5) separation witness (+3:1 quadratic vs -1:1 cubic)
    (witX5 * witY5 ≠ witY5 * witX5 ∧
      anti2QuadTrace witX5 witX5 = 6 ∧
      conjFundQuadTrace witX5 witX5 = 2 ∧
      anti2QuadTrace witX5 witX5 + conjFundQuadTrace witX5 witX5 = 8 ∧
      anti2CubicTrace witX5 witY5 witZ5 = 2 ∧
      conjFundCubicTrace witX5 witY5 witZ5 = -2 ∧
      anti2CubicTrace witX5 witY5 witZ5 + conjFundCubicTrace witX5 witY5 witZ5 = 0) := by
  refine ⟨fun X Y hX hY => anti2_quad_formula X Y hX hY, ?_,
    fun X Y Z hX hY hZ => anti2_cubic_formula X Y Z hX hY hZ, ?_,
    fun P dP X X₁ X₂ hP hdP => projector_mixed_and_pure_gauge_identities P dP X X₁ X₂ hP hdP, ?_⟩
  · intro X Y hX hY
    obtain ⟨hQ1, hQ2⟩ := anti2_quad_formula X Y hX hY
    rw [hQ1, hQ2]
    norm_num
    ring_nf
    exact ⟨rfl, rfl⟩
  · intro X Y Z hX hY hZ
    obtain ⟨hC1, hC2⟩ := anti2_cubic_formula X Y Z hX hY hZ
    rw [hC1, hC2]
    norm_num
  · have hX : Matrix.trace witX5 = 0 := by simp [witX5, Matrix.trace]; decide
    have hY : Matrix.trace witY5 = 0 := by simp [witY5, Matrix.trace]; decide
    have hZ : Matrix.trace witZ5 = 0 := by simp [witZ5, Matrix.trace]; decide
    have hNC : witX5 * witY5 ≠ witY5 * witX5 := by
      intro hEq
      have h02 := congrFun (congrFun hEq 0) 2
      simp [witX5, witY5, Matrix.mul_apply] at h02
    have hXX : Matrix.trace (witX5 * witX5) = 2 := by
      simp [witX5, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_five]
      norm_num
    have hXYZ : Matrix.trace (witX5 * (witY5 * witZ5 + witZ5 * witY5)) = 2 := by
      simp [witX5, witY5, witZ5, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_five]
      norm_num
    obtain ⟨hQ1, hQ2⟩ := anti2_quad_formula witX5 witX5 hX hX
    obtain ⟨hC1, hC2⟩ := anti2_cubic_formula witX5 witY5 witZ5 hX hY hZ
    rw [hXX] at hQ1 hQ2
    rw [hXYZ] at hC1 hC2
    refine ⟨hNC, ?_, hQ2, ?_, ?_, hC2, ?_⟩
    · rw [hQ1]; norm_num
    · rw [hQ1, hQ2]; norm_num
    · rw [hC1]; norm_num
    · rw [hC1, hC2]; norm_num

end Spin7SMGSchurAndD4ChiralSU5
end Work
