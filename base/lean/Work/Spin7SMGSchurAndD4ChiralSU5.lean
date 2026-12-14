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
    conjugation, finite-`q_1` Ward difference identity, and exact Schur determinant factorization
    `det(G_{2×2}⁻¹) = D_+ G_{SMG}⁻¹`), contrasted against the transverse single-dressed
    Schwinger-Dyson Ball-Chiu truncation whose simple-pole defect `-Re[m² q_1² / (z_1 z_2 d_1 d_2)]`
    is witnessed at `(k_0 = 1, k_1 = 0, q_1 = 1, m = 2)` (`+8/75 = (8/3)(1/25)`, defect `+1/15`);
(4) Exact `D_4` Clifford Hermitian projectors `P_r^± = (1/2)(I ± r·γ/√2)`, exact three-frame
    orthogonal decomposition `D_4 = F_1 ∪ F_2 ∪ F_3` (`D_W^{proj} = (1/3)(D_{F_1} + D_{F_2} + D_{F_3})`),
    the universal `BZ(D_4)` Free-Gap Cap Theorem proving `min_{p ∈ BZ(D_4)} H_{W,free}²(p, r_W, r_W) = 1`
    for ALL `r_W ≥ 1` (attained at `p_* = (π/4, π/4, π/4, π/4)`) and `inf_p H_{W,free}²(p, r_W, M) ≤ 1`
    for ALL `M ∈ [0, 2 r_W]`, plus the explicit negative inter-frame cross-term obstruction
    `Re(D_{F_1}† D_{F_2})(π, π, 0, 0) = M(M - 4√2) = -6 < 0` at `M = √2`;
(5) Exact `SU(5)` representation-halving admissibility law `‖1 - U_{10}‖ ≤ 2‖1 - U_5‖` on
    `Λ²(ℂ⁵)` (together with exact group homomorphism, unitarity, and tightness witness at the
    `π/2 → π` flux-aliasing boundary `U = diag(i, -i, i, -i, 1)`) paired with exact finite-lattice
    mixed `U(1)_Y × SU(2)²` zero-mode index-anomaly cancellation
    `Tr(γ̂_5 Y)_{10} + Tr(γ̂_5 Y)_{5̄} = +6 Q + (-6 Q) = 0` (`+12 + (-12) = 0` at `Q = 2`);
(6) Exact algebraic separation between the quadratic Dynkin trace governing the `0`-form chiral
    index ratio via the `4`-form `ch_2` (`T(10)/T(5̄) = +3`, same sign) and the symmetrized cubic
    anomaly polynomial `d_abc` governing the continuum-limit `(4, 2)`-form `ch_3` local gauge
    anomaly (`d_abc(10) + d_abc(5̄) = 0`, opposite sign `-1:1`), proved together with the exact
    Lüscher mixed gauge-physical and pure-gauge Berry curvature identities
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
      (G 0 0 ≠ 0 → (G 0 0)⁻¹ = z - (ε₀ : ℂ) - ((Δ₀ : ℂ) ^ 2) / Γ_ΦΦ) ∧
      ((z = 0 ∧ Gᴴ = G) →
        Γ_ΦΦ.im = 0 ∧ -Ginv = smgHeff ε₀ (-Γ_ΦΦ.re) Δ₀)) ∧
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
      simp
    rw [hS1, hS2] at hE
    linear_combination hE
  have hCol1 : greenEntry Ω Rp Rm Φ ψ * (z - (ε₀ : ℂ)) +
      greenEntry Ω Rp Rm Φ Φ * (-(Complex.I * (Δ₀ : ℂ))) = 0 := by
    have hE := eom_col_identity (H₀ + H_int) Rp Rm Φ ψ Ω E₀ z hHerm hGS hRpR hRmL
    rw [hOrth', hCommPsi, greenEntry_add_right, greenEntry_smul_right, greenEntry_smul_right] at hE
    have hS1 : star (ε₀ : ℂ) = (ε₀ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hS2 : star (-(Complex.I * (Δ₀ : ℂ))) = Complex.I * (Δ₀ : ℂ) := by
      simp
    rw [hS1, hS2] at hE
    linear_combination hE
  dsimp only
  refine ⟨hRow0, hRow1, hCol0, hCol1, ?_, ?_, ?_, ?_⟩
  · intro hDet
    set G := greenMat2 Ω Rp Rm ψ Φ
    have hDetEq : G.det = G 0 0 * G 1 1 - G 0 1 * G 1 0 := Matrix.det_fin_two G
    have hR0 : (z - (ε₀ : ℂ)) * G 0 0 + (Complex.I * (Δ₀ : ℂ)) * G 1 0 = 1 := hRow0
    have hR1 : (z - (ε₀ : ℂ)) * G 0 1 + (Complex.I * (Δ₀ : ℂ)) * G 1 1 = 0 := hRow1
    have hC0 : G 0 0 * (z - (ε₀ : ℂ)) + G 0 1 * (-(Complex.I * (Δ₀ : ℂ))) = 1 := hCol0
    have hC1 : G 1 0 * (z - (ε₀ : ℂ)) + G 1 1 * (-(Complex.I * (Δ₀ : ℂ))) = 0 := hCol1
    have hDet2 : (Complex.I * (Δ₀ : ℂ)) * G.det = -G 0 1 := by
      rw [hDetEq]
      linear_combination G 0 0 * hR1 - G 0 1 * hR0
    have hDet3 : (-(Complex.I * (Δ₀ : ℂ))) * G.det = -G 1 0 := by
      rw [hDetEq]
      linear_combination G 0 0 * hC1 - G 1 0 * hC0
    have hLeftInv :
        (!![z - (ε₀ : ℂ), Complex.I * (Δ₀ : ℂ); -(Complex.I * (Δ₀ : ℂ)), G 0 0 / G.det] :
          Matrix (Fin 2) (Fin 2) ℂ) * G = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two]
      · change (z - (ε₀ : ℂ)) * G 0 0 + (Complex.I * (Δ₀ : ℂ)) * G 1 0 = 1
        exact hR0
      · change (z - (ε₀ : ℂ)) * G 0 1 + (Complex.I * (Δ₀ : ℂ)) * G 1 1 = 0
        exact hR1
      · change (-(Complex.I * (Δ₀ : ℂ))) * G 0 0 + (G 0 0 / G.det) * G 1 0 = 0
        field_simp [hDet]
        linear_combination G 0 0 * hDet3
      · change (-(Complex.I * (Δ₀ : ℂ))) * G 0 1 + (G 0 0 / G.det) * G 1 1 = 1
        field_simp [hDet]
        linear_combination G 0 1 * hDet3 - hDetEq
    have hRightInv :
        G * (!![z - (ε₀ : ℂ), Complex.I * (Δ₀ : ℂ); -(Complex.I * (Δ₀ : ℂ)), G 0 0 / G.det] :
          Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two]
      · change G 0 0 * (z - (ε₀ : ℂ)) + G 0 1 * (-(Complex.I * (Δ₀ : ℂ))) = 1
        exact hC0
      · change G 0 0 * (Complex.I * (Δ₀ : ℂ)) + G 0 1 * (G 0 0 / G.det) = 0
        field_simp [hDet]
        linear_combination G 0 0 * hDet2
      · change G 1 0 * (z - (ε₀ : ℂ)) + G 1 1 * (-(Complex.I * (Δ₀ : ℂ))) = 0
        exact hC1
      · change G 1 0 * (Complex.I * (Δ₀ : ℂ)) + G 1 1 * (G 0 0 / G.det) = 1
        field_simp [hDet]
        linear_combination G 1 0 * hDet2 - hDetEq
    refine ⟨hLeftInv, hRightInv, ?_, ?_⟩
    · intro hG00ne
      have hΓne : G 0 0 / G.det ≠ 0 := div_ne_zero hG00ne hDet
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      field_simp [hG00ne, hDet, hΓne]
      linear_combination -hR0 + (Complex.I * (Δ₀ : ℂ)) * hDet3 + (Δ₀ : ℂ) ^ 2 * G.det * hI2
    · rintro ⟨hz0, hGHerm⟩
      set Ginv : Matrix (Fin 2) (Fin 2) ℂ :=
        !![z - (ε₀ : ℂ), Complex.I * (Δ₀ : ℂ); -(Complex.I * (Δ₀ : ℂ)), G 0 0 / G.det]
      have hGinvHerm : Ginvᴴ = Ginv := by
        calc Ginvᴴ
            = Ginvᴴ * 1 := (Matrix.mul_one _).symm
          _ = Ginvᴴ * (G * Ginv) := by rw [hRightInv]
          _ = (Ginvᴴ * Gᴴ) * Ginv := by rw [hGHerm, Matrix.mul_assoc]
          _ = (G * Ginv)ᴴ * Ginv := by rw [← Matrix.conjTranspose_mul]
          _ = (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Ginv := by rw [hRightInv]
          _ = Ginv := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
      have h11 : star (Ginv 1 1) = Ginv 1 1 := by
        have h := congrFun (congrFun hGinvHerm 1) 1
        simpa [Matrix.conjTranspose_apply] using h
      have hIm0 : (G 0 0 / G.det).im = 0 := by
        have h11' : star (G 0 0 / G.det) = G 0 0 / G.det := by
          simpa [Ginv] using h11
        have hIm := congrArg Complex.im h11'
        simp only [Complex.star_def, Complex.conj_im] at hIm
        linarith
      refine ⟨hIm0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Ginv, smgHeff, hz0]
      · simp [Ginv, smgHeff]
      · simp [Ginv, smgHeff]
      · apply Complex.ext
        · simp [Ginv, smgHeff]
        · simp [Ginv, smgHeff, hIm0]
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
      linear_combination -hR * Complex.I + greenEntry Ω Rp Rm Φ ψ * (Δ₀ : ℂ) * hI2
    refine ⟨h01, h10, ?_⟩
    rw [Matrix.det_fin_two]
    change greenEntry Ω Rp Rm ψ ψ * greenEntry Ω Rp Rm Φ Φ -
      greenEntry Ω Rp Rm ψ Φ * greenEntry Ω Rp Rm Φ ψ = -(1 / (Δ₀ : ℂ) ^ 2)
    change greenEntry Ω Rp Rm ψ ψ = 0 at hZero
    rw [hZero, zero_mul, zero_sub, h01, h10]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [hΔc]
    linear_combination hI2
  · intro H_ΦΦ
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [smgHeff, Matrix.conjTranspose_apply]
    · rw [Matrix.det_fin_two]
      simp only [smgHeff, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination ((Δ₀ : ℂ) ^ 2) * hI2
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
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hExp]
  have hRe : (1 - ((Real.cos q : ℂ) - (Real.sin q : ℂ) * Complex.I)).re = 1 - Real.cos q := by
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hIm : (1 - ((Real.cos q : ℂ) - (Real.sin q : ℂ) * Complex.I)).im = Real.sin q := by
    simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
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
    (v₀ : Fin N → ℂ) (v : Fin M → (Fin N → ℂ))
    (E₀ : ℝ) (E : Fin M → ℝ) (q Δ : ℝ)
    (hH : Hᴴ = H)
    (hV0 : H *ᵥ v₀ = (E₀ : ℂ) • v₀)
    (hVn : ∀ n : Fin M, H *ᵥ v n = (E n : ℂ) • v n)
    (hContOp : H * ρ_op - ρ_op * H =
      (Complex.I * (1 - Complex.exp (-(Complex.I * (q : ℂ))))) • J_op)
    (hΔ : 0 < Δ) (hGap : ∀ n : Fin M, Δ ≤ E n - E₀) :
    let dE : Fin M → ℝ := fun n => E n - E₀
    let ρ : Fin M → ℂ := fun n => innerC (v n) (ρ_op *ᵥ v₀)
    let J : Fin M → ℂ := fun n => innerC (v n) (J_op *ᵥ v₀)
    -- (1) Operator continuity projects to eigenbasis identity for every eigenstate v n
    (∀ n : Fin M,
      (dE n : ℂ) * ρ n =
        Complex.I * (1 - Complex.exp (-(Complex.I * (q : ℂ)))) * J n) ∧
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
  let dE : Fin M → ℝ := fun n => E n - E₀
  let ρ : Fin M → ℂ := fun n => innerC (v n) (ρ_op *ᵥ v₀)
  let J : Fin M → ℂ := fun n => innerC (v n) (J_op *ᵥ v₀)
  have hContEig : ∀ n : Fin M,
      (dE n : ℂ) * ρ n = Complex.I * (1 - Complex.exp (-(Complex.I * (q : ℂ)))) * J n :=
    fun n => continuity_commutator_to_eigenbasis H ρ_op J_op v₀ (v n) E₀ (E n) q hH hV0 (hVn n) hContOp
  have hdEPos : ∀ n : Fin M, 0 < dE n := fun n => lt_of_lt_of_le hΔ (hGap n)
  have hContNormSq : ∀ n : Fin M,
      dE n ^ 2 * Complex.normSq (ρ n) = 4 * Real.sin (q / 2) ^ 2 * Complex.normSq (J n) := by
    intro n
    have hEq := congrArg Complex.normSq (hContEig n)
    rw [map_mul, map_mul, Complex.normSq_ofReal, normSq_i_one_sub_exp_neg_i q] at hEq
    simpa [sq] using hEq
  refine ⟨hContEig,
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
    have hDiff : 2 * Complex.normSq (J n) * dE n / (0 ^ 2 + dE n ^ 2) -
        2 * Complex.normSq (J n) * dE n / (ω ^ 2 + dE n ^ 2) =
        2 * Complex.normSq (J n) * ω ^ 2 / (dE n * (ω ^ 2 + dE n ^ 2)) := by
      field_simp [hdNe, hDenNe]
      ring
    rw [hDiff]
    have hC := hContNormSq n
    have hEq : ω ^ 2 * (2 * Complex.normSq (ρ n) * dE n / (ω ^ 2 + dE n ^ 2)) =
        4 * Real.sin (q / 2) ^ 2 * (2 * Complex.normSq (J n) * ω ^ 2 / (dE n * (ω ^ 2 + dE n ^ 2))) := by
      have hMul : (ω ^ 2 * (2 * Complex.normSq (ρ n) * dE n)) * dE n =
          4 * Real.sin (q / 2) ^ 2 * (2 * Complex.normSq (J n) * ω ^ 2) := by
        linear_combination 2 * ω ^ 2 * hC
      calc ω ^ 2 * (2 * Complex.normSq (ρ n) * dE n / (ω ^ 2 + dE n ^ 2))
          = (ω ^ 2 * (2 * Complex.normSq (ρ n) * dE n)) * dE n / (dE n * (ω ^ 2 + dE n ^ 2)) := by
              field_simp [hdNe, hDenNe]
        _ = (4 * Real.sin (q / 2) ^ 2 * (2 * Complex.normSq (J n) * ω ^ 2)) /
              (dE n * (ω ^ 2 + dE n ^ 2)) := by rw [hMul]
        _ = 4 * Real.sin (q / 2) ^ 2 *
              (2 * Complex.normSq (J n) * ω ^ 2 / (dE n * (ω ^ 2 + dE n ^ 2))) := by ring
    exact hEq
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

/-- Standard `1 + 1D` massive Dirac Euclidean inverse propagator
    `G_Dirac⁻¹(k) = i k_0 I_2 - k_1 σ_z + m σ_x = [[i k_0 - k_1, m], [m, i k_0 + k_1]]`. -/
def gDirac2Inv (k₀ k₁ m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * (k₀ : ℂ) - (k₁ : ℂ), (m : ℂ);
     (m : ℂ), Complex.I * (k₀ : ℂ) + (k₁ : ℂ)]

/-- Standard `1 + 1D` massive Dirac Euclidean propagator `G_Dirac(k)`. -/
noncomputable def gDirac2 (k₀ k₁ m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / (k₀ ^ 2 + k₁ ^ 2 + m ^ 2) : ℝ) : ℂ) •
    !![-(Complex.I * (k₀ : ℂ)) - (k₁ : ℂ), (m : ℂ);
       (m : ℂ), -(Complex.I * (k₀ : ℂ)) + (k₁ : ℂ)]

/-- Unitary basis-change matrix `U = diag(1, i)` mapping `gMat2Inv` to `gDirac2Inv` and
    `gMat2` to `gDirac2`. -/
def uPhase2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, Complex.I]

/-- Regular `2 × 2` charge vertex `Γ_0 = ∂_{k_0} G⁻¹ = i I_2`. -/
def gamma0Mat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Regular `2 × 2` spatial current vertex `Γ_1 = ∂_{k_1} G⁻¹ = -σ_z = diag(-1, 1)`. -/
def gamma1Mat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-1 : ℂ), 0; 0, 1]

/-- Single-particle SMG Schur complement `G_SMG(k) = -(k_1 + i k_0)/(k_0² + k_1² + m²)`. -/
noncomputable def gSMG1 (k₀ k₁ m : ℝ) : ℂ :=
  -((k₁ : ℂ) + Complex.I * (k₀ : ℂ)) / ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2 : ℝ) : ℂ)

/-- Single-particle Ball-Chiu temporal vertex scalar factor (`Γ_0^{BC} = i γ_0^{BC}`)
    `γ_0^{BC}(z_1, z_2, m) = 1 + (m² / 2)(1 / z_1² + 1 / z_2²)`. -/
noncomputable def ballChiuGamma0 (z₁ z₂ : ℂ) (m : ℝ) : ℂ :=
  1 + ((m ^ 2 / 2 : ℝ) : ℂ) * (1 / (z₁ ^ 2) + 1 / (z₂ ^ 2))

/-- Single-particle Ball-Chiu longitudinal spatial vertex
    `Γ_1^{BC}(z_1, z_2, m) = -1 + m² / (z_1 z_2)` solving the exact 1-particle WTI
    `q_1 Γ_1^{BC} = G_SMG⁻¹(k + q) - G_SMG⁻¹(k)`. -/
noncomputable def ballChiuGamma1 (z₁ z₂ : ℂ) (m : ℝ) : ℂ :=
  -1 + ((m ^ 2 : ℝ) : ℂ) / (z₁ * z₂)

/-- Exact unsubtracted `2 × 2` `00` vacuum-polarization integrand
    `Re Tr[Γ_0 G_mat(k + q) Γ_0 G_mat(k)]`. -/
noncomputable def exact00Term (k₀ k₁ q₁ m : ℝ) : ℝ :=
  (Matrix.trace (gamma0Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m)).re

/-- Subtracted exact `2 × 2` `00` vacuum-polarization integrand `exact00Term(q_1) - exact00Term(0)`. -/
noncomputable def exactSub00Integrand (k₀ k₁ q₁ m : ℝ) : ℝ :=
  exact00Term k₀ k₁ q₁ m - exact00Term k₀ k₁ 0 m

/-- Single-dressed Schwinger-Dyson Ball-Chiu unsubtracted `00` integrand
    `2 Re[γ_0 G_SMG(k + q) Γ_0^{BC}(z_1, z_2) G_SMG(k)]` with bare `γ_0 = i` and
    dressed `Γ_0^{BC} = i γ_0^{BC}`. -/
noncomputable def sdBC00Term (k₀ k₁ q₁ m : ℝ) : ℝ :=
  let z₁ : ℂ := (k₁ : ℂ) + Complex.I * (k₀ : ℂ)
  let z₂ : ℂ := ((k₁ + q₁ : ℝ) : ℂ) + Complex.I * (k₀ : ℂ)
  2 * (Complex.I * gSMG1 k₀ (k₁ + q₁) m * (Complex.I * ballChiuGamma0 z₁ z₂ m) * gSMG1 k₀ k₁ m).re

/-- Subtracted single-dressed Schwinger-Dyson Ball-Chiu `00` integrand
    `sdBC00Term(q_1) - sdBC00Term(0)`. -/
noncomputable def sdBCSub00Integrand (k₀ k₁ q₁ m : ℝ) : ℝ :=
  sdBC00Term k₀ k₁ q₁ m - sdBC00Term k₀ k₁ 0 m

private theorem exact00Term_formula (k₀ y₁ y₂ m : ℝ)
    (hdy₁ : k₀ ^ 2 + y₁ ^ 2 + m ^ 2 ≠ 0) (hdy₂ : k₀ ^ 2 + y₂ ^ 2 + m ^ 2 ≠ 0) :
    exact00Term k₀ y₁ (y₂ - y₁) m =
      -2 * ((((y₁ : ℂ) + Complex.I * (k₀ : ℂ)) * ((y₂ : ℂ) + Complex.I * (k₀ : ℂ)) +
        ((m : ℂ) ^ 2)) /
        (((k₀ ^ 2 + y₁ ^ 2 + m ^ 2 : ℝ) : ℂ) * ((k₀ ^ 2 + y₂ ^ 2 + m ^ 2 : ℝ) : ℂ))).re := by
  unfold exact00Term gamma0Mat2 gMat2
  have hY : y₁ + (y₂ - y₁) = y₂ := by ring
  rw [hY]
  have hNe01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have hNe10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, hNe01, hNe10, ↓reduceIte, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, sq,
    ← Complex.ofReal_mul]
  field_simp [hdy₁, hdy₂]
  ring

private theorem sdBC00_defect_formula (k₀ y₁ y₂ m : ℝ)
    (hdy₁ : k₀ ^ 2 + y₁ ^ 2 + m ^ 2 ≠ 0) (hdy₂ : k₀ ^ 2 + y₂ ^ 2 + m ^ 2 ≠ 0)
    (hzy₁ : ((y₁ : ℂ) + Complex.I * (k₀ : ℂ)) ≠ 0)
    (hzy₂ : ((y₂ : ℂ) + Complex.I * (k₀ : ℂ)) ≠ 0) :
    sdBC00Term k₀ y₁ (y₂ - y₁) m - exact00Term k₀ y₁ (y₂ - y₁) m =
      -(((m : ℂ) ^ 2 * ((y₂ - y₁ : ℝ) : ℂ) ^ 2) /
        (((y₁ : ℂ) + Complex.I * (k₀ : ℂ)) * ((y₂ : ℂ) + Complex.I * (k₀ : ℂ)) *
          ((k₀ ^ 2 + y₁ ^ 2 + m ^ 2 : ℝ) : ℂ) * ((k₀ ^ 2 + y₂ ^ 2 + m ^ 2 : ℝ) : ℂ))).re := by
  have hdy₁c : ((k₀ ^ 2 + y₁ ^ 2 + m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdy₁
  have hdy₂c : ((k₀ ^ 2 + y₂ ^ 2 + m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdy₂
  set w₁ : ℂ := (y₁ : ℂ) + Complex.I * (k₀ : ℂ)
  set w₂ : ℂ := (y₂ : ℂ) + Complex.I * (k₀ : ℂ)
  have hTermEq :
      ((2 : ℝ) : ℂ) * (Complex.I * gSMG1 k₀ y₂ m * (Complex.I * ballChiuGamma0 w₁ w₂ m) * gSMG1 k₀ y₁ m) -
      (((-2 : ℝ) : ℂ) * ((w₁ * w₂ + (m : ℂ) ^ 2) /
        (((k₀ ^ 2 + y₁ ^ 2 + m ^ 2 : ℝ) : ℂ) * ((k₀ ^ 2 + y₂ ^ 2 + m ^ 2 : ℝ) : ℂ)))) =
      -(((m : ℂ) ^ 2 * ((y₂ - y₁ : ℝ) : ℂ) ^ 2) /
        (w₁ * w₂ * ((k₀ ^ 2 + y₁ ^ 2 + m ^ 2 : ℝ) : ℂ) *
          ((k₀ ^ 2 + y₂ ^ 2 + m ^ 2 : ℝ) : ℂ))) := by
    have hDropI : Complex.I * gSMG1 k₀ y₂ m * (Complex.I * ballChiuGamma0 w₁ w₂ m) * gSMG1 k₀ y₁ m =
        -(gSMG1 k₀ y₂ m * ballChiuGamma0 w₁ w₂ m * gSMG1 k₀ y₁ m) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (gSMG1 k₀ y₂ m * ballChiuGamma0 w₁ w₂ m * gSMG1 k₀ y₁ m) * hI2
    rw [hDropI]
    unfold gSMG1 ballChiuGamma0
    change ((2 : ℝ) : ℂ) * -((-w₂ / ((k₀ ^ 2 + y₂ ^ 2 + m ^ 2 : ℝ) : ℂ)) *
        (1 + ((m ^ 2 / 2 : ℝ) : ℂ) * (1 / w₁ ^ 2 + 1 / w₂ ^ 2)) *
        (-w₁ / ((k₀ ^ 2 + y₁ ^ 2 + m ^ 2 : ℝ) : ℂ))) - _ = _
    have h2Ne : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [hdy₁c, hdy₂c, hzy₁, hzy₂, h2Ne]
    simp only [w₁, w₂]
    push_cast
    ring
  have hRe := congrArg Complex.re hTermEq
  have hY : y₁ + (y₂ - y₁) = y₂ := by ring
  rw [exact00Term_formula k₀ y₁ y₂ m hdy₁ hdy₂]
  unfold sdBC00Term
  rw [hY]
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.neg_re] at hRe
  exact hRe

private theorem sdBC_longitudinal_match (k₀ k₁ q₁ m : ℝ)
    (hd₁ : k₀ ^ 2 + k₁ ^ 2 + m ^ 2 ≠ 0) (hd₂ : k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 ≠ 0)
    (hz₁ : (k₁ : ℂ) + Complex.I * (k₀ : ℂ) ≠ 0)
    (hz₂ : ((k₁ + q₁ : ℝ) : ℂ) + Complex.I * (k₀ : ℂ) ≠ 0) :
    let z₁ : ℂ := (k₁ : ℂ) + Complex.I * (k₀ : ℂ)
    let z₂ : ℂ := ((k₁ + q₁ : ℝ) : ℂ) + Complex.I * (k₀ : ℂ)
    2 * ((-1 : ℂ) * gSMG1 k₀ (k₁ + q₁) m * ballChiuGamma1 z₁ z₂ m * gSMG1 k₀ k₁ m).re =
      (Matrix.trace (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m)).re := by
  have hd₁c : ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₁
  have hd₂c : ((k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₂
  dsimp only
  set z₁ : ℂ := (k₁ : ℂ) + Complex.I * (k₀ : ℂ)
  set z₂ : ℂ := ((k₁ + q₁ : ℝ) : ℂ) + Complex.I * (k₀ : ℂ)
  have hSimp : (-1 : ℂ) * gSMG1 k₀ (k₁ + q₁) m * ballChiuGamma1 z₁ z₂ m * gSMG1 k₀ k₁ m =
      (z₁ * z₂ - (m : ℂ) ^ 2) / ((((k₀ ^ 2 + k₁ ^ 2 + m ^ 2 : ℝ) : ℂ) *
        ((k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 : ℝ) : ℂ))) := by
    unfold gSMG1 ballChiuGamma1
    change (-1 : ℂ) * (-z₂ / ((k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 : ℝ) : ℂ)) *
        (-1 + ((m ^ 2 : ℝ) : ℂ) / (z₁ * z₂)) *
        (-z₁ / ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2 : ℝ) : ℂ)) = _
    field_simp [hd₁c, hd₂c, hz₁, hz₂]
    push_cast
    ring
  rw [hSimp]
  unfold gamma1Mat2 gMat2
  simp only [z₁, z₂, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.div_ofReal_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im, sq, ← Complex.ofReal_mul]
  field_simp [hd₁, hd₂]
  ring

private theorem sdBC_rational_witness :
    exactSub00Integrand 1 0 1 2 = (1 / 25 : ℝ) ∧
    sdBCSub00Integrand 1 0 1 2 = (8 / 75 : ℝ) ∧
    sdBCSub00Integrand 1 0 1 2 = (8 / 3 : ℝ) * exactSub00Integrand 1 0 1 2 := by
  have hEx : exactSub00Integrand 1 0 1 2 = (1 / 25 : ℝ) := by
    unfold exactSub00Integrand
    have h1 := exact00Term_formula 1 0 1 2 (by norm_num) (by norm_num)
    have h0 := exact00Term_formula 1 0 0 2 (by norm_num) (by norm_num)
    simp only [sub_zero, sub_self] at h1 h0
    rw [h1, h0]
    norm_num [Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re]
  have hSD : sdBCSub00Integrand 1 0 1 2 = (8 / 75 : ℝ) := by
    have hD := sdBC00_defect_formula 1 0 1 2 (by norm_num) (by norm_num) (by simp)
      (by intro h; have := congrArg Complex.re h; simp at this)
    have h0 := sdBC00_defect_formula 1 0 0 2 (by norm_num) (by norm_num) (by simp) (by simp)
    simp only [sub_zero, sub_self, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_ofNat] at hD h0
    have h0' : sdBC00Term 1 0 0 2 = exact00Term 1 0 0 2 := by
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div,
        Complex.zero_re, neg_zero] at h0
      linarith
    have hVal : -(((2 : ℂ) ^ 2 * (1 : ℂ) ^ 2) /
          (((0 : ℂ) + Complex.I * (1 : ℂ)) * ((1 : ℂ) + Complex.I * (1 : ℂ)) *
            ((1 ^ 2 + 0 ^ 2 + 2 ^ 2 : ℝ) : ℂ) * ((1 ^ 2 + 1 ^ 2 + 2 ^ 2 : ℝ) : ℂ))).re =
        (1 / 15 : ℝ) := by
      have hProd : (((0 : ℂ) + Complex.I * (1 : ℂ)) * ((1 : ℂ) + Complex.I * (1 : ℂ))) =
          -1 + Complex.I := by
        ring_nf; rw [Complex.I_sq]; ring
      have hNe1 : (-1 + Complex.I : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
      have hInv : (4 : ℂ) / ((-1 + Complex.I) * (30 : ℂ)) = -(1 / 15 : ℂ) - (1 / 15 : ℂ) * Complex.I := by
        have hNe30 : (30 : ℂ) ≠ 0 := by norm_num
        field_simp [hNe1, hNe30]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hEq : ((2 : ℂ) ^ 2 * (1 : ℂ) ^ 2) /
          (((0 : ℂ) + Complex.I * (1 : ℂ)) * ((1 : ℂ) + Complex.I * (1 : ℂ)) *
            ((1 ^ 2 + 0 ^ 2 + 2 ^ 2 : ℝ) : ℂ) * ((1 ^ 2 + 1 ^ 2 + 2 ^ 2 : ℝ) : ℂ)) =
          (4 : ℂ) / ((-1 + Complex.I) * (30 : ℂ)) := by
        rw [hProd]; norm_num; ring
      rw [hEq, hInv]
      simp [Complex.mul_re]
    unfold sdBCSub00Integrand
    unfold exactSub00Integrand at hEx
    linarith [hEx, hD, h0', hVal]
  exact ⟨hEx, hSD, by rw [hEx, hSD]; norm_num⟩

/-- Theorem 3 (`1 + 1D` `q ≠ 0` Enlarged `2 × 2` Dirac Equivalence, Schur-Complement Determinant
    Factorization, and Single-Dressed Schwinger-Dyson Ball-Chiu Defect):
    Scope: For every `(k_0, k_1, q_1, m) ∈ ℝ^4` with non-vanishing denominators
    `d_1 = k_0² + k_1² + m² ≠ 0` and `d_2 = k_0² + (k_1 + q_1)² + m² ≠ 0`:
    1. `gMat2Inv * gMat2 = 1`, `gDirac2Inv * gDirac2 = 1`, `uPhase2 = diag(1, i)` is unitary and
       commutes with both regular vertices `Γ_0 = i I_2` and `Γ_1 = -σ_z`, and
       `uPhase2 * gMat2Inv * uPhase2ᴴ = gDirac2Inv`, `uPhase2 * gMat2 * uPhase2ᴴ = gDirac2`.
    2. The enlarged `2 × 2` bubble traces equal the massive Dirac traces identically for both
       `00` and `11` channels, with exact `2 × 2` finite-`q_1` Ward difference identity
       `(q_1 : ℂ) • Γ_1 = gMat2Inv(k_0, k_1 + q_1, m) - gMat2Inv(k_0, k_1, m)` and exact
       total-difference longitudinal traces for both `10` and `11` channels.
    3. Exact Schur-complement representation and exact determinant factorization:
       `det [[a, b], [c, d]] = d (a - b c / d)` (`d ≠ 0`), specializing to
       `det(G_mat⁻¹(k)) = D_+(k) * (G_SMG(k))⁻¹` with `D_+(k) = k_1 + i k_0`, proving that
       gauging the `1 × 1` Schur complement `G_SMG⁻¹` in isolation drops the gauge-dependent
       composite Jacobian `det(D_+)` and introduces the Golterman-Shamir inverse factor `D_+⁻¹`.
    4. Exact single-dressed Schwinger-Dyson Ball-Chiu identities whenever `z_1 ≠ 0` and `z_2 ≠ 0`:
       - Exact longitudinal pointwise match and total-difference transversality:
         `q_1 (-1) G_SMG(k+q) Γ_1^{BC}(z_1, z_2) G_SMG(k) = G_SMG(k+q) - G_SMG(k)` and
         `2 Re[(-1) G_SMG(k+q) Γ_1^{BC} G_SMG(k)] = Re Tr[Γ_1 G_mat(k+q) Γ_1 G_mat(k)]`;
       - Exact transverse `00` simple-pole defect formula:
         `sdBC00Term(k, q_1) - exact00Term(k, q_1) = -Re[m² q_1² / (z_1 z_2 d_1 d_2)]`,
         vanishing identically at `q_1 = 0` so the subtracted defect equals
         `sdBCSub00Integrand - exactSub00Integrand = -Re[m² q_1² / (z_1 z_2 d_1 d_2)]`.
    5. Exact rational `q_1 ≠ 0` witness at `(k_0 = 1, k_1 = 0, q_1 = 1, m = 2)`:
       `exactSub00Integrand 1 0 1 2 = +1/25`, `sdBCSub00Integrand 1 0 1 2 = +8/75`, giving
       an exact `8/3` overshoot (`+1/15` pole defect) even under single-dressed Schwinger-Dyson
       transversality.

    Does not prove: Full `3 + 1D` interacting multi-loop vacuum polarization equivalence for
    arbitrary non-Abelian gauge fields outside the two-field effective propagator truncation. -/
theorem thm_smg_qnonzero_enlarged_dirac_equivalence_vs_ball_chiu_pathology
    (k₀ k₁ q₁ m : ℝ)
    (hd₁ : k₀ ^ 2 + k₁ ^ 2 + m ^ 2 ≠ 0)
    (hd₂ : k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 ≠ 0) :
    -- (1) Exact inverses and unitary equivalence to massive Dirac
    (gMat2Inv k₀ k₁ m * gMat2 k₀ k₁ m = 1) ∧
    (gDirac2Inv k₀ k₁ m * gDirac2 k₀ k₁ m = 1) ∧
    (uPhase2ᴴ * uPhase2 = 1) ∧
    (uPhase2 * gMat2Inv k₀ k₁ m * uPhase2ᴴ = gDirac2Inv k₀ k₁ m) ∧
    (uPhase2 * gMat2 k₀ k₁ m * uPhase2ᴴ = gDirac2 k₀ k₁ m) ∧
    (uPhase2 * gamma0Mat2 = gamma0Mat2 * uPhase2 ∧ uPhase2 * gamma1Mat2 = gamma1Mat2 * uPhase2) ∧
    -- (2) Identical 2x2 and Dirac vacuum polarization traces & finite-q1 Ward identities
    (Matrix.trace (gamma0Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m) =
      Matrix.trace (gamma0Mat2 * gDirac2 k₀ (k₁ + q₁) m * gamma0Mat2 * gDirac2 k₀ k₁ m)) ∧
    (Matrix.trace (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m) =
      Matrix.trace (gamma1Mat2 * gDirac2 k₀ (k₁ + q₁) m * gamma1Mat2 * gDirac2 k₀ k₁ m)) ∧
    ((q₁ : ℂ) • gamma1Mat2 = gMat2Inv k₀ (k₁ + q₁) m - gMat2Inv k₀ k₁ m) ∧
    ((q₁ : ℂ) * Matrix.trace (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma0Mat2 * gMat2 k₀ k₁ m) =
      Matrix.trace (gamma0Mat2 * gMat2 k₀ k₁ m) -
      Matrix.trace (gamma0Mat2 * gMat2 k₀ (k₁ + q₁) m)) ∧
    ((q₁ : ℂ) * Matrix.trace (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m) =
      Matrix.trace (gamma1Mat2 * gMat2 k₀ k₁ m) -
      Matrix.trace (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m)) ∧
    -- (3) Exact (0, 0) Schur complement, IR pole, and Schur-complement determinant factorization
    (gMat2 k₀ k₁ m 0 0 = gSMG1 k₀ k₁ m) ∧
    (∀ a b c d : ℂ, d ≠ 0 →
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).det = d * (a - b * c / d)) ∧
    ((k₁ : ℂ) + Complex.I * (k₀ : ℂ) ≠ 0 →
      (gSMG1 k₀ k₁ m)⁻¹ =
        Complex.I * (k₀ : ℂ) - (k₁ : ℂ) - ((m : ℂ) ^ 2) / ((k₁ : ℂ) + Complex.I * (k₀ : ℂ)) ∧
      (gMat2Inv k₀ k₁ m).det =
        ((k₁ : ℂ) + Complex.I * (k₀ : ℂ)) * (gSMG1 k₀ k₁ m)⁻¹) ∧
    -- (4) Exact single-dressed Schwinger-Dyson Ball-Chiu transversality & simple-pole defect
    (let z₁ : ℂ := (k₁ : ℂ) + Complex.I * (k₀ : ℂ)
     let z₂ : ℂ := ((k₁ + q₁ : ℝ) : ℂ) + Complex.I * (k₀ : ℂ)
     (z₁ ≠ 0 → z₂ ≠ 0 →
       ((q₁ : ℂ) * ((-1 : ℂ) * gSMG1 k₀ (k₁ + q₁) m * ballChiuGamma1 z₁ z₂ m * gSMG1 k₀ k₁ m) =
         gSMG1 k₀ (k₁ + q₁) m - gSMG1 k₀ k₁ m) ∧
       (2 * ((-1 : ℂ) * gSMG1 k₀ (k₁ + q₁) m * ballChiuGamma1 z₁ z₂ m * gSMG1 k₀ k₁ m).re =
         (Matrix.trace (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m)).re) ∧
       (sdBC00Term k₀ k₁ 0 m = exact00Term k₀ k₁ 0 m) ∧
       (sdBCSub00Integrand k₀ k₁ q₁ m - exactSub00Integrand k₀ k₁ q₁ m =
         -(((m : ℂ) ^ 2 * (q₁ : ℂ) ^ 2) /
           (z₁ * z₂ * ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2 : ℝ) : ℂ) *
             ((k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 : ℝ) : ℂ))).re))) ∧
    -- (5) Explicit rational q != 0 overshoot witness for single-dressed SD-BC vs exact 2x2
    (exactSub00Integrand 1 0 1 2 = (1 / 25 : ℝ) ∧
      sdBCSub00Integrand 1 0 1 2 = (8 / 75 : ℝ) ∧
      sdBCSub00Integrand 1 0 1 2 = (8 / 3 : ℝ) * exactSub00Integrand 1 0 1 2) := by
  have hd₁c : ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₁
  have hd₂c : ((k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₂
  have hInvGen : ∀ x y r : ℝ, x ^ 2 + y ^ 2 + r ^ 2 ≠ 0 →
      gMat2Inv x y r * gMat2 x y r = 1 ∧ gMat2 x y r * gMat2Inv x y r = 1 := by
    intro x y r hNe
    have hd : ((x ^ 2 + y ^ 2 + r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNe
    have hd' : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hNe
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [gMat2Inv, gMat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte,
          Matrix.smul_apply, smul_eq_mul];
         field_simp [hd]; push_cast; ring_nf;
         try (simp [Complex.I_sq]; rw [← add_mul, ← add_mul, mul_inv_cancel₀ hd']))
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [gMat2Inv, gMat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte,
          Matrix.smul_apply, smul_eq_mul];
         field_simp [hd]; push_cast; ring_nf;
         try (simp [Complex.I_sq]; rw [← add_mul, ← add_mul, mul_inv_cancel₀ hd']))
  have hInv : gMat2Inv k₀ k₁ m * gMat2 k₀ k₁ m = 1 := (hInvGen k₀ k₁ m hd₁).1
  have hInv2 : gMat2Inv k₀ (k₁ + q₁) m * gMat2 k₀ (k₁ + q₁) m = 1 :=
    (hInvGen k₀ (k₁ + q₁) m hd₂).1
  have hInvR1 : gMat2 k₀ k₁ m * gMat2Inv k₀ k₁ m = 1 := (hInvGen k₀ k₁ m hd₁).2
  have hUUnit : uPhase2ᴴ * uPhase2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uPhase2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hUUnitR : uPhase2 * uPhase2ᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uPhase2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hConjDiracInv : ∀ x y r : ℝ, uPhase2 * gMat2Inv x y r * uPhase2ᴴ = gDirac2Inv x y r := by
    intro x y r
    ext i j
    fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
        simp [uPhase2, gMat2Inv, gDirac2Inv, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two])
  have hConjDirac : ∀ x y r : ℝ, uPhase2 * gMat2 x y r * uPhase2ᴴ = gDirac2 x y r := by
    intro x y r
    ext i j
    fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
        simp [uPhase2, gMat2, gDirac2, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two])
  have hDiracInv : gDirac2Inv k₀ k₁ m * gDirac2 k₀ k₁ m = 1 := by
    rw [← hConjDiracInv k₀ k₁ m, ← hConjDirac k₀ k₁ m]
    calc (uPhase2 * gMat2Inv k₀ k₁ m * uPhase2ᴴ) * (uPhase2 * gMat2 k₀ k₁ m * uPhase2ᴴ)
        = uPhase2 * gMat2Inv k₀ k₁ m * (uPhase2ᴴ * uPhase2) * gMat2 k₀ k₁ m * uPhase2ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = uPhase2 * (gMat2Inv k₀ k₁ m * gMat2 k₀ k₁ m) * uPhase2ᴴ := by
            rw [hUUnit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = uPhase2 * uPhase2ᴴ := by rw [hInv, Matrix.mul_one]
      _ = 1 := hUUnitR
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
      simp [gamma1Mat2, gMat2Inv]
  refine ⟨hInv, hDiracInv, hUUnit, hConjDiracInv k₀ k₁ m, hConjDirac k₀ k₁ m,
    ⟨hCommG0, hCommG1⟩, ?_, ?_, hWardMat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [← hEq, Matrix.trace_mul_comm (uPhase2 * _) uPhase2ᴴ, ← Matrix.mul_assoc, hUUnit,
      Matrix.one_mul]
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
    rw [← hEq, Matrix.trace_mul_comm (uPhase2 * _) uPhase2ᴴ, ← Matrix.mul_assoc, hUUnit,
      Matrix.one_mul]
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
  · rw [← trace_smul]
    have hM : (q₁ : ℂ) • (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m) =
        ((q₁ : ℂ) • gamma1Mat2) * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m := by
      simp only [Matrix.smul_mul]
    rw [hM, hWardMat, sub_mul, sub_mul, sub_mul, Matrix.trace_sub, hInv2, Matrix.one_mul]
    have hCyc : Matrix.trace (gMat2Inv k₀ k₁ m * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m) =
        Matrix.trace (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m) := by
      calc Matrix.trace (gMat2Inv k₀ k₁ m * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2 * gMat2 k₀ k₁ m)
          = Matrix.trace (gMat2 k₀ k₁ m * (gMat2Inv k₀ k₁ m * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2)) := by
              rw [Matrix.trace_mul_comm]
        _ = Matrix.trace ((gMat2 k₀ k₁ m * gMat2Inv k₀ k₁ m) * gMat2 k₀ (k₁ + q₁) m * gamma1Mat2) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (gMat2 k₀ (k₁ + q₁) m * gamma1Mat2) := by rw [hInvR1, Matrix.one_mul]
        _ = Matrix.trace (gamma1Mat2 * gMat2 k₀ (k₁ + q₁) m) := Matrix.trace_mul_comm _ _
    rw [hCyc]
  · simp [gMat2, gSMG1, div_eq_mul_inv]
    ring
  · intro a b c d hd
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd]
  · intro hzNe
    have hGinv : (gSMG1 k₀ k₁ m)⁻¹ =
        Complex.I * (k₀ : ℂ) - (k₁ : ℂ) - ((m : ℂ) ^ 2) / ((k₁ : ℂ) + Complex.I * (k₀ : ℂ)) := by
      unfold gSMG1
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      field_simp [hd₁c, hzNe]
      push_cast
      linear_combination -((k₀ : ℂ) ^ 2) * hI2
    refine ⟨hGinv, ?_⟩
    rw [hGinv, Matrix.det_fin_two]
    simp only [gMat2Inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hzNe]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · dsimp only
    intro hz₁ hz₂
    set z₁ : ℂ := (k₁ : ℂ) + Complex.I * (k₀ : ℂ)
    set z₂ : ℂ := ((k₁ + q₁ : ℝ) : ℂ) + Complex.I * (k₀ : ℂ)
    have hLongWTI : (q₁ : ℂ) * ballChiuGamma1 z₁ z₂ m =
        (gSMG1 k₀ (k₁ + q₁) m)⁻¹ - (gSMG1 k₀ k₁ m)⁻¹ := by
      have hInv1 : (gSMG1 k₀ k₁ m)⁻¹ =
          Complex.I * (k₀ : ℂ) - (k₁ : ℂ) - ((m : ℂ) ^ 2) / z₁ := by
        unfold gSMG1
        change (-z₁ / ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2 : ℝ) : ℂ))⁻¹ = _
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        field_simp [hd₁c, hz₁]
        simp only [z₁]
        push_cast
        linear_combination -((k₀ : ℂ) ^ 2) * hI2
      have hInv2' : (gSMG1 k₀ (k₁ + q₁) m)⁻¹ =
          Complex.I * (k₀ : ℂ) - ((k₁ + q₁ : ℝ) : ℂ) - ((m : ℂ) ^ 2) / z₂ := by
        unfold gSMG1
        change (-z₂ / ((k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 : ℝ) : ℂ))⁻¹ = _
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        field_simp [hd₂c, hz₂]
        simp only [z₂]
        push_cast
        linear_combination -((k₀ : ℂ) ^ 2) * hI2
      rw [hInv1, hInv2']
      unfold ballChiuGamma1
      field_simp [hz₁, hz₂]
      simp only [z₁, z₂]
      push_cast
      ring
    have hG1Ne : gSMG1 k₀ k₁ m ≠ 0 := by
      unfold gSMG1
      exact div_ne_zero (neg_ne_zero.mpr hz₁) hd₁c
    have hG2Ne : gSMG1 k₀ (k₁ + q₁) m ≠ 0 := by
      unfold gSMG1
      exact div_ne_zero (neg_ne_zero.mpr hz₂) hd₂c
    have hLongTot : (q₁ : ℂ) * ((-1 : ℂ) * gSMG1 k₀ (k₁ + q₁) m * ballChiuGamma1 z₁ z₂ m *
        gSMG1 k₀ k₁ m) = gSMG1 k₀ (k₁ + q₁) m - gSMG1 k₀ k₁ m := by
      calc (q₁ : ℂ) * ((-1 : ℂ) * gSMG1 k₀ (k₁ + q₁) m * ballChiuGamma1 z₁ z₂ m * gSMG1 k₀ k₁ m)
          = (-1 : ℂ) * gSMG1 k₀ (k₁ + q₁) m * ((q₁ : ℂ) * ballChiuGamma1 z₁ z₂ m) * gSMG1 k₀ k₁ m := by
              ring
        _ = (-1 : ℂ) * gSMG1 k₀ (k₁ + q₁) m *
              ((gSMG1 k₀ (k₁ + q₁) m)⁻¹ - (gSMG1 k₀ k₁ m)⁻¹) * gSMG1 k₀ k₁ m := by
              rw [hLongWTI]
        _ = gSMG1 k₀ (k₁ + q₁) m - gSMG1 k₀ k₁ m := by
              field_simp [hG1Ne, hG2Ne]
              ring
    have hLongMatch := sdBC_longitudinal_match k₀ k₁ q₁ m hd₁ hd₂ hz₁ hz₂
    have hZeroEq : sdBC00Term k₀ k₁ 0 m = exact00Term k₀ k₁ 0 m := by
      have h0 := sdBC00_defect_formula k₀ k₁ k₁ m hd₁ hd₁ hz₁ hz₁
      simp only [sub_self, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        zero_div, Complex.zero_re, neg_zero] at h0
      linarith
    have hSubDefect : sdBCSub00Integrand k₀ k₁ q₁ m - exactSub00Integrand k₀ k₁ q₁ m =
        -(((m : ℂ) ^ 2 * (q₁ : ℂ) ^ 2) /
          (z₁ * z₂ * ((k₀ ^ 2 + k₁ ^ 2 + m ^ 2 : ℝ) : ℂ) *
            ((k₀ ^ 2 + (k₁ + q₁) ^ 2 + m ^ 2 : ℝ) : ℂ))).re := by
      unfold sdBCSub00Integrand exactSub00Integrand
      have hQ := sdBC00_defect_formula k₀ k₁ (k₁ + q₁) m hd₁ hd₂ hz₁ hz₂
      have hDiff : k₁ + q₁ - k₁ = q₁ := by ring
      rw [hDiff] at hQ
      linarith
    exact ⟨hLongTot, hLongMatch, hZeroEq, hSubDefect⟩
  · exact sdBC_rational_witness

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
      simp [gammaE, Matrix.conjTranspose_apply])

private theorem gammaE_anticomm_pair (μ ν : Fin 4) (hμ : μ.val ≤ ν.val) :
    gammaE μ * gammaE ν + gammaE ν * gammaE μ =
      (2 * (deltaZ μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases μ <;> fin_cases ν <;>
    first
    | (simp at hμ; done)
    | (ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [gammaE, deltaZ, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three];
         norm_num))

private theorem gammaE_anticomm (μ ν : Fin 4) :
    gammaE μ * gammaE ν + gammaE ν * gammaE μ =
      (2 * (deltaZ μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  by_cases h : μ.val ≤ ν.val
  · exact gammaE_anticomm_pair μ ν h
  · have h' : ν.val ≤ μ.val := by omega
    rw [add_comm, gammaE_anticomm_pair ν μ h']
    congr 2
    unfold deltaZ
    by_cases he : ν = μ
    · subst he; rfl
    · have he' : μ ≠ ν := fun hEq => he hEq.symm
      simp [he, he']

private theorem rHatSlash_herm (k : Fin 12) : (rHatSlash k)ᴴ = rHatSlash k := by
  unfold rHatSlash
  rw [Matrix.conjTranspose_smul, star_invSqrt2C, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.conjTranspose_smul, gammaE_herm]
  simp

private theorem rHatSlash_anticomm (k l : Fin 12) :
    rHatSlash k * rHatSlash l + rHatSlash l * rHatSlash k =
      ((∑ μ : Fin 4, posRoot k μ * posRoot l μ : ℤ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold rHatSlash
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, ← smul_add, invSqrt2C_mul_self]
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
    simp_rw [← Finset.sum_smul]
    congr 1
    simp only [deltaZ, mul_ite, mul_one, mul_zero, Int.cast_ite,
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
  have hv3 : ((3 : Fin 4).val) = 3 := rfl
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_four, frameRoot, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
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

private theorem posRoot_diag_dot (k : Fin 12) (t : ℝ) :
    (∑ μ : Fin 4, (posRoot k μ : ℝ) * t) = if k.val % 2 = 0 then 2 * t else 0 := by
  have hv3 : ((3 : Fin 4).val) = 3 := rfl
  fin_cases k <;>
    (simp only [Fin.sum_univ_four, posRoot, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
      Int.cast_zero, Int.cast_one, Int.cast_neg]; norm_num; try ring)

private theorem sum_diag_posRoot_eval (t : ℝ) :
    (∑ k : Fin 12, (1 - Real.cos (∑ μ : Fin 4, (posRoot k μ : ℝ) * t))) =
      6 * (1 - Real.cos (2 * t)) ∧
    ∀ μ : Fin 4,
      (∑ k : Fin 12, (posRoot k μ : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * t)) =
        3 * Real.sin (2 * t) := by
  simp_rw [posRoot_diag_dot]
  have hEven : (∑ k : Fin 12, (1 - Real.cos (if k.val % 2 = 0 then 2 * t else 0))) =
      6 * (1 - Real.cos (2 * t)) := by
    simp [Fin.sum_univ_succ]
    ring
  refine ⟨hEven, ?_⟩
  intro μ
  have hOddSin : ∀ k : Fin 12,
      Real.sin (if k.val % 2 = 0 then 2 * t else 0) =
        if k.val % 2 = 0 then Real.sin (2 * t) else 0 := by
    intro k
    split_ifs <;> simp
  simp_rw [hOddSin]
  have hCoef : ∀ μ : Fin 4,
      (∑ k : Fin 12, (if k.val % 2 = 0 then posRoot k μ else 0)) = 3 := by
    decide
  calc (∑ k : Fin 12, (posRoot k μ : ℝ) * (if k.val % 2 = 0 then Real.sin (2 * t) else 0))
      = ∑ k : Fin 12, ((if k.val % 2 = 0 then posRoot k μ else 0 : ℤ) : ℝ) * Real.sin (2 * t) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
    _ = ((∑ k : Fin 12, (if k.val % 2 = 0 then posRoot k μ else 0 : ℤ) : ℤ) : ℝ) * Real.sin (2 * t) := by
          rw [← Finset.sum_mul, Int.cast_sum]
    _ = 3 * Real.sin (2 * t) := by rw [hCoef μ]; norm_num

private theorem frame_pi_pi_0_0_dots :
    (∀ a : Fin 4,
      (∑ μ : Fin 4, (posRoot (frameRoot 0 a) μ : ℝ) * (![Real.pi, Real.pi, 0, 0] : Fin 4 → ℝ) μ) =
        if a.val = 0 then 2 * Real.pi else 0) ∧
    (∀ a : Fin 4,
      (∑ μ : Fin 4, (posRoot (frameRoot 1 a) μ : ℝ) * (![Real.pi, Real.pi, 0, 0] : Fin 4 → ℝ) μ) =
        Real.pi) := by
  have hv3 : ((3 : Fin 4).val) = 3 := rfl
  constructor <;> intro a <;> fin_cases a <;>
    (simp only [Fin.sum_univ_four, frameRoot, posRoot, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Int.cast_zero, Int.cast_one, Int.cast_neg]; norm_num; try ring)

private theorem sum_fin12_real (f : Fin 12 → ℝ) :
    (∑ k : Fin 12, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + f 11)))))))))) = _
  ring

private theorem hwSqFreeD4_trig_form (rW M : ℝ) (p : Fin 4 → ℝ) :
    let c₀ := Real.cos (p 0); let c₁ := Real.cos (p 1)
    let c₂ := Real.cos (p 2); let c₃ := Real.cos (p 3)
    hwSqFreeD4 rW M p =
      (rW * (2 - (c₀ * c₁ + c₀ * c₂ + c₀ * c₃ + c₁ * c₂ + c₁ * c₃ + c₂ * c₃) / 3) - M) ^ 2 +
      ((1 - c₀ ^ 2) * (c₁ + c₂ + c₃) ^ 2 + (1 - c₁ ^ 2) * (c₀ + c₂ + c₃) ^ 2 +
       (1 - c₂ ^ 2) * (c₀ + c₁ + c₃) ^ 2 + (1 - c₃ ^ 2) * (c₀ + c₁ + c₂) ^ 2) / 9 := by
  have hd0 : (∑ μ : Fin 4, (posRoot 0 μ : ℝ) * p μ) = p 0 + p 1 := by
    rw [Fin.sum_univ_four]; simp [posRoot]
  have hd1 : (∑ μ : Fin 4, (posRoot 1 μ : ℝ) * p μ) = p 0 - p 1 := by
    rw [Fin.sum_univ_four]; simp [posRoot]; ring
  have hd2 : (∑ μ : Fin 4, (posRoot 2 μ : ℝ) * p μ) = p 0 + p 2 := by
    rw [Fin.sum_univ_four]; simp [posRoot]
  have hd3 : (∑ μ : Fin 4, (posRoot 3 μ : ℝ) * p μ) = p 0 - p 2 := by
    rw [Fin.sum_univ_four]; simp [posRoot]; ring
  have hd4 : (∑ μ : Fin 4, (posRoot 4 μ : ℝ) * p μ) = p 0 + p 3 := by
    rw [Fin.sum_univ_four]; simp [posRoot]
  have hd5 : (∑ μ : Fin 4, (posRoot 5 μ : ℝ) * p μ) = p 0 - p 3 := by
    rw [Fin.sum_univ_four]; simp [posRoot]; ring
  have hd6 : (∑ μ : Fin 4, (posRoot 6 μ : ℝ) * p μ) = p 1 + p 2 := by
    rw [Fin.sum_univ_four]; simp [posRoot]
  have hd7 : (∑ μ : Fin 4, (posRoot 7 μ : ℝ) * p μ) = p 1 - p 2 := by
    rw [Fin.sum_univ_four]; simp [posRoot]; ring
  have hd8 : (∑ μ : Fin 4, (posRoot 8 μ : ℝ) * p μ) = p 1 + p 3 := by
    rw [Fin.sum_univ_four]; simp [posRoot]
  have hd9 : (∑ μ : Fin 4, (posRoot 9 μ : ℝ) * p μ) = p 1 - p 3 := by
    rw [Fin.sum_univ_four]; simp [posRoot]; ring
  have hd10 : (∑ μ : Fin 4, (posRoot 10 μ : ℝ) * p μ) = p 2 + p 3 := by
    rw [Fin.sum_univ_four]; simp [posRoot]
  have hd11 : (∑ μ : Fin 4, (posRoot 11 μ : ℝ) * p μ) = p 2 - p 3 := by
    rw [Fin.sum_univ_four]; simp [posRoot]; ring
  have hSumCos : (∑ k : Fin 12, (1 - Real.cos (∑ μ : Fin 4, (posRoot k μ : ℝ) * p μ))) =
      12 - 2 * (Real.cos (p 0) * Real.cos (p 1) + Real.cos (p 0) * Real.cos (p 2) +
        Real.cos (p 0) * Real.cos (p 3) + Real.cos (p 1) * Real.cos (p 2) +
        Real.cos (p 1) * Real.cos (p 3) + Real.cos (p 2) * Real.cos (p 3)) := by
    rw [sum_fin12_real, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11]
    simp only [Real.cos_add, Real.cos_sub]
    ring
  have hD0 : (1 / 6) * (∑ k : Fin 12,
      (posRoot k 0 : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * p ν)) =
      (1 / 3) * Real.sin (p 0) * (Real.cos (p 1) + Real.cos (p 2) + Real.cos (p 3)) := by
    rw [sum_fin12_real, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11]
    simp only [posRoot, Real.sin_add, Real.sin_sub]
    norm_num
    ring
  have hD1 : (1 / 6) * (∑ k : Fin 12,
      (posRoot k 1 : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * p ν)) =
      (1 / 3) * Real.sin (p 1) * (Real.cos (p 0) + Real.cos (p 2) + Real.cos (p 3)) := by
    rw [sum_fin12_real, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11]
    simp only [posRoot, Real.sin_add, Real.sin_sub]
    norm_num
    ring
  have hD2 : (1 / 6) * (∑ k : Fin 12,
      (posRoot k 2 : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * p ν)) =
      (1 / 3) * Real.sin (p 2) * (Real.cos (p 0) + Real.cos (p 1) + Real.cos (p 3)) := by
    rw [sum_fin12_real, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11]
    simp only [posRoot, Real.sin_add, Real.sin_sub]
    norm_num
    ring
  have hD3 : (1 / 6) * (∑ k : Fin 12,
      (posRoot k 3 : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * p ν)) =
      (1 / 3) * Real.sin (p 3) * (Real.cos (p 0) + Real.cos (p 1) + Real.cos (p 2)) := by
    rw [sum_fin12_real, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11]
    simp only [posRoot, Real.sin_add, Real.sin_sub]
    norm_num
    ring
  have hs0 : Real.sin (p 0) ^ 2 = 1 - Real.cos (p 0) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (p 0)]
  have hs1 : Real.sin (p 1) ^ 2 = 1 - Real.cos (p 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (p 1)]
  have hs2 : Real.sin (p 2) ^ 2 = 1 - Real.cos (p 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (p 2)]
  have hs3 : Real.sin (p 3) ^ 2 = 1 - Real.cos (p 3) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (p 3)]
  unfold hwSqFreeD4
  rw [hSumCos, Fin.sum_univ_four, hD0, hD1, hD2, hD3]
  dsimp only
  linear_combination
    (Real.cos (p 1) + Real.cos (p 2) + Real.cos (p 3)) ^ 2 / 9 * hs0 +
    (Real.cos (p 0) + Real.cos (p 2) + Real.cos (p 3)) ^ 2 / 9 * hs1 +
    (Real.cos (p 0) + Real.cos (p 1) + Real.cos (p 3)) ^ 2 / 9 * hs2 +
    (Real.cos (p 0) + Real.cos (p 1) + Real.cos (p 2)) ^ 2 / 9 * hs3

/-- Theorem 4 (`D_4` Projector-Stabilized Three-Frame Decomposition, Universal `BZ(D_4)` Free-Gap
    Cap & Global Minimum, and Negative Inter-Frame Cross-Term Obstruction):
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
    3. Universal `BZ(D_4)` Free-Gap Cap and Exact Global Minimum Theorem:
       - Upper cap: for EVERY `r_W > 0` and EVERY `M ∈ [0, 2 r_W]`, at the diagonal momentum
         `p_t = (t, t, t, t)` with `t = arcsin(√(M / (2 r_W)))`,
         `H_{W,free}²(r_W, M; p_t) = 4 (M / (2 r_W)) (1 - M / (2 r_W)) ≤ 1`.
       - Exact global lower bound and attainment: for EVERY `r_W ≥ 1` and EVERY `p ∈ ℝ^4`,
         `1 ≤ H_{W,free}²(r_W, r_W; p)` (proved algebraically via the exact sum-of-squares pairing
         identity `9(H_{W,free}² - 1) = (r_W² - 1)(3 - E_2)² + (1/4) ∑ (4 - (c_μ + c_ν)²)(c_ρ - c_σ)²`),
         attaining the exact global minimum `1` at `p_* = (π/4, π/4, π/4, π/4)` (so
         `min_{p ∈ BZ(D_4)} H_{W,free}²(r_W, r_W; p) = 1` for every `r_W ≥ 1`).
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
    -- (3) Universal BZ(D4) Free-Gap Cap <= 1 AND exact global minimum = 1 for all r_W >= 1
    (∀ (rW M : ℝ), 0 < rW → 0 ≤ M → M ≤ 2 * rW →
      let t := Real.arcsin (Real.sqrt (M / (2 * rW)))
      hwSqFreeD4 rW M ![t, t, t, t] = 4 * (M / (2 * rW)) * (1 - M / (2 * rW)) ∧
      hwSqFreeD4 rW M ![t, t, t, t] ≤ 1) ∧
    (∀ (rW : ℝ), 1 ≤ rW →
      (∀ p : Fin 4 → ℝ, 1 ≤ hwSqFreeD4 rW rW p) ∧
      hwSqFreeD4 rW rW ![Real.pi / 4, Real.pi / 4, Real.pi / 4, Real.pi / 4] = 1) ∧
    -- (4) Explicit negative inter-frame cross-term obstruction at p = (π, π, 0, 0)
    (∀ M : ℝ,
      frameCrossRe 0 1 M ![Real.pi, Real.pi, 0, 0] = M * (M - 4 * Real.sqrt 2)) ∧
    (frameCrossRe 0 1 (Real.sqrt 2) ![Real.pi, Real.pi, 0, 0] = -6) := by
  have hCrossObs : ∀ M : ℝ,
      frameCrossRe 0 1 M ![Real.pi, Real.pi, 0, 0] = M * (M - 4 * Real.sqrt 2) := by
    intro M
    unfold frameCrossRe frameScalarB frameVecD
    simp_rw [frame_pi_pi_0_0_dots.1, frame_pi_pi_0_0_dots.2]
    have hB0 : (∑ a : Fin 4, (1 - Real.cos (if a.val = 0 then 2 * Real.pi else 0))) = 0 := by
      rw [Fin.sum_univ_four]
      simp [Real.cos_two_pi, Real.cos_zero]
    have hB1 : (∑ _a : Fin 4, (1 - Real.cos Real.pi)) = 8 := by
      rw [Fin.sum_univ_four, Real.cos_pi]
      ring
    have hD1 : ∀ μ : Fin 4,
        (∑ a : Fin 4, (posRoot (frameRoot 1 a) μ : ℝ) * Real.sin Real.pi) = 0 := by
      intro μ
      simp [Real.sin_pi]
    rw [hB0, hB1]
    simp_rw [hD1]
    simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, hCrossObs, ?_⟩
  · intro k
    have hSq := rHatSlash_sq k
    have hH := rHatSlash_herm k
    refine ⟨invProjPlus_sq _ hSq, invProjMinus_sq _ hSq, invProj_orth _ hSq,
      invProj_sum _, ?_, ?_⟩
    · unfold d4ProjPlus invProjPlus
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH]
      have hHalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      rw [hHalf]
    · unfold d4ProjMinus invProjMinus
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
      have hHalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      rw [hHalf]
  · intro f a b hab
    have hDot := frame_orthogonality f a b hab
    refine ⟨hDot, ?_⟩
    rw [rHatSlash_anticomm, hDot]
    simp
  · intro M p
    constructor
    · unfold frameScalarB
      have hR : (∑ f : Fin 3,
          ((Real.sqrt 2 / 2) *
            (∑ a : Fin 4, (1 - Real.cos (∑ μ : Fin 4, (posRoot (frameRoot f a) μ : ℝ) * p μ))) - M)) =
          (Real.sqrt 2 / 2) * (∑ k : Fin 12, (1 - Real.cos (∑ μ : Fin 4, (posRoot k μ : ℝ) * p μ))) - 3 * M := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          frame_sum_eq_all (fun k => 1 - Real.cos (∑ μ : Fin 4, (posRoot k μ : ℝ) * p μ)),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
      rw [hR]
      ring
    · intro μ
      unfold frameVecD
      have hR : (∑ f : Fin 3,
          (1 / 2) * (∑ a : Fin 4,
            (posRoot (frameRoot f a) μ : ℝ) *
              Real.sin (∑ ν : Fin 4, (posRoot (frameRoot f a) ν : ℝ) * p ν))) =
          (1 / 2) * (∑ k : Fin 12,
            (posRoot k μ : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * p ν)) := by
        rw [← Finset.mul_sum,
          frame_sum_eq_all (fun k => (posRoot k μ : ℝ) * Real.sin (∑ ν : Fin 4, (posRoot k ν : ℝ) * p ν))]
      rw [hR]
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
  · intro rW hrW
    constructor
    · intro p
      set c₀ := Real.cos (p 0); set c₁ := Real.cos (p 1)
      set c₂ := Real.cos (p 2); set c₃ := Real.cos (p 3)
      have hId : 9 * (hwSqFreeD4 rW rW p - 1) =
          (rW ^ 2 - 1) * (3 - (c₀ * c₁ + c₀ * c₂ + c₀ * c₃ + c₁ * c₂ + c₁ * c₃ + c₂ * c₃)) ^ 2 +
          (1 / 4) * (
            (4 - (c₀ + c₁) ^ 2) * (c₂ - c₃) ^ 2 + (4 - (c₂ + c₃) ^ 2) * (c₀ - c₁) ^ 2 +
            (4 - (c₀ + c₂) ^ 2) * (c₁ - c₃) ^ 2 + (4 - (c₁ + c₃) ^ 2) * (c₀ - c₂) ^ 2 +
            (4 - (c₀ + c₃) ^ 2) * (c₁ - c₂) ^ 2 + (4 - (c₁ + c₂) ^ 2) * (c₀ - c₃) ^ 2) := by
        rw [hwSqFreeD4_trig_form]
        ring
      have h4 : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → 0 ≤ 4 - (x + y) ^ 2 := by
        intro x y hx1 hx2 hy1 hy2
        have hSum : -2 ≤ x + y ∧ x + y ≤ 2 := ⟨by linarith, by linarith⟩
        nlinarith
      have h01 := h4 c₀ c₁ (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.neg_one_le_cos _) (Real.cos_le_one _)
      have h23 := h4 c₂ c₃ (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.neg_one_le_cos _) (Real.cos_le_one _)
      have h02 := h4 c₀ c₂ (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.neg_one_le_cos _) (Real.cos_le_one _)
      have h13 := h4 c₁ c₃ (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.neg_one_le_cos _) (Real.cos_le_one _)
      have h03 := h4 c₀ c₃ (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.neg_one_le_cos _) (Real.cos_le_one _)
      have h12 := h4 c₁ c₂ (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.neg_one_le_cos _) (Real.cos_le_one _)
      have hrW2 : 0 ≤ rW ^ 2 - 1 := by
        have : 1 * 1 ≤ rW * rW := mul_le_mul hrW hrW (by norm_num) (by linarith)
        linarith [sq rW]
      have hNN : 0 ≤ 9 * (hwSqFreeD4 rW rW p - 1) := by
        rw [hId]
        have t0 := mul_nonneg hrW2 (sq_nonneg (3 - (c₀ * c₁ + c₀ * c₂ + c₀ * c₃ + c₁ * c₂ + c₁ * c₃ + c₂ * c₃)))
        have t1 := mul_nonneg h01 (sq_nonneg (c₂ - c₃))
        have t2 := mul_nonneg h23 (sq_nonneg (c₀ - c₁))
        have t3 := mul_nonneg h02 (sq_nonneg (c₁ - c₃))
        have t4 := mul_nonneg h13 (sq_nonneg (c₀ - c₂))
        have t5 := mul_nonneg h03 (sq_nonneg (c₁ - c₂))
        have t6 := mul_nonneg h12 (sq_nonneg (c₀ - c₃))
        linarith
      linarith
    · have hEval := sum_diag_posRoot_eval (Real.pi / 4)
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
  · rw [hCrossObs (Real.sqrt 2)]
    have hSq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith [hSq2]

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

private theorem pair10_lt : ∀ r : Fin 10, (pair10 r).1 < (pair10 r).2 := by decide

private theorem pair10_inj : ∀ r c : Fin 10, pair10 r = pair10 c → r = c := by decide

private theorem sum_pair10_double (f : Fin 5 → Fin 5 → ℂ)
    (hDiag : ∀ a : Fin 5, f a a = 0) (hSym : ∀ a b : Fin 5, f b a = f a b) :
    (∑ a : Fin 5, ∑ b : Fin 5, f a b) = 2 * (∑ m : Fin 10, f (pair10 m).1 (pair10 m).2) := by
  have hL : (∑ a : Fin 5, ∑ b : Fin 5, f a b) =
      (f 0 0 + f 0 1 + f 0 2 + f 0 3 + f 0 4) +
      (f 1 0 + f 1 1 + f 1 2 + f 1 3 + f 1 4) +
      (f 2 0 + f 2 1 + f 2 2 + f 2 3 + f 2 4) +
      (f 3 0 + f 3 1 + f 3 2 + f 3 3 + f 3 4) +
      (f 4 0 + f 4 1 + f 4 2 + f 4 3 + f 4 4) := by
    simp [Fin.sum_univ_five]
  have hR : (∑ m : Fin 10, f (pair10 m).1 (pair10 m).2) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 1 2 + f 1 3 + f 1 4 + f 2 3 + f 2 4 + f 3 4 := by
    simp [Fin.sum_univ_succ, pair10]
    ring
  rw [hL, hR, hDiag 0, hDiag 1, hDiag 2, hDiag 3, hDiag 4,
    hSym 0 1, hSym 0 2, hSym 0 3, hSym 0 4, hSym 1 2, hSym 1 3, hSym 1 4,
    hSym 2 3, hSym 2 4, hSym 3 4]
  ring

private theorem repTenGrp_mul (U V : Matrix (Fin 5) (Fin 5) ℂ) :
    repTenGrp (U * V) = repTenGrp U * repTenGrp V := by
  ext r c
  set i := (pair10 r).1
  set j := (pair10 r).2
  set k := (pair10 c).1
  set l := (pair10 c).2
  let f : Fin 5 → Fin 5 → ℂ := fun a b =>
    (U i a * U j b - U i b * U j a) * (V a k * V b l - V a l * V b k)
  have hDiag : ∀ a : Fin 5, f a a = 0 := fun a => by dsimp [f]; ring
  have hSym : ∀ a b : Fin 5, f b a = f a b := fun a b => by dsimp [f]; ring
  have hRHS : (repTenGrp U * repTenGrp V) r c = ∑ m : Fin 10, f (pair10 m).1 (pair10 m).2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [repTenGrp, f, i, j, k, l]
  have hExpand : (∑ a : Fin 5, ∑ b : Fin 5, f a b) =
      2 * (∑ a : Fin 5, ∑ b : Fin 5, (U i a * V a k) * (U j b * V b l)) -
      2 * (∑ a : Fin 5, ∑ b : Fin 5, (U i a * V a l) * (U j b * V b k)) := by
    have hSwap1 : (∑ a : Fin 5, ∑ b : Fin 5, (U i b * V b k) * (U j a * V a l)) =
        ∑ a : Fin 5, ∑ b : Fin 5, (U i a * V a k) * (U j b * V b l) := by
      rw [Finset.sum_comm]
    have hSwap2 : (∑ a : Fin 5, ∑ b : Fin 5, (U i b * V b l) * (U j a * V a k)) =
        ∑ a : Fin 5, ∑ b : Fin 5, (U i a * V a l) * (U j b * V b k) := by
      rw [Finset.sum_comm]
    have hSplit : ∀ a b : Fin 5,
        f a b = ((U i a * V a k) * (U j b * V b l) + (U i b * V b k) * (U j a * V a l)) -
                ((U i a * V a l) * (U j b * V b k) + (U i b * V b l) * (U j a * V a k)) := by
      intro a b; dsimp [f]; ring
    simp_rw [hSplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hSwap1, hSwap2]
    ring
  have hProd : ∀ p q : Fin 5,
      (∑ a : Fin 5, ∑ b : Fin 5, (U i a * V a p) * (U j b * V b q)) =
        (U * V) i p * (U * V) j q := by
    intro p q
    simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  have h2Eq : 2 * repTenGrp (U * V) r c = 2 * (repTenGrp U * repTenGrp V) r c := by
    rw [hRHS, ← sum_pair10_double f hDiag hSym, hExpand, hProd k l, hProd l k]
    simp [repTenGrp, i, j, k, l]
    ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2Eq

private theorem repTenGrp_one : repTenGrp (1 : Matrix (Fin 5) (Fin 5) ℂ) = 1 := by
  ext r c
  have hlt_r : (pair10 r).1 ≠ (pair10 r).2 := ne_of_lt (pair10_lt r)
  have hlt_c : (pair10 c).1 ≠ (pair10 c).2 := ne_of_lt (pair10_lt c)
  simp only [repTenGrp, Matrix.of_apply, Matrix.one_apply]
  by_cases hEq : r = c
  · subst hEq
    have hNe : (pair10 r).2 ≠ (pair10 r).1 := hlt_r.symm
    simp [hlt_r, hNe]
  · have hPne : pair10 r ≠ pair10 c := fun h => hEq (pair10_inj r c h)
    have hNe1 : ¬ ((pair10 r).1 = (pair10 c).1 ∧ (pair10 r).2 = (pair10 c).2) := by
      rintro ⟨h1, h2⟩
      exact hPne (Prod.ext h1 h2)
    have hNe2 : ¬ ((pair10 r).1 = (pair10 c).2 ∧ (pair10 r).2 = (pair10 c).1) := by
      rintro ⟨h1, h2⟩
      have hr := pair10_lt r
      have hc := pair10_lt c
      rw [h1, h2] at hr
      exact lt_asymm hr hc
    have hA : ((if (pair10 r).1 = (pair10 c).1 then (1 : ℂ) else 0) *
        if (pair10 r).2 = (pair10 c).2 then (1 : ℂ) else 0) = 0 := by
      by_cases h1 : (pair10 r).1 = (pair10 c).1
      · have h2 : (pair10 r).2 ≠ (pair10 c).2 := fun h => hNe1 ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    have hB : ((if (pair10 r).1 = (pair10 c).2 then (1 : ℂ) else 0) *
        if (pair10 r).2 = (pair10 c).1 then (1 : ℂ) else 0) = 0 := by
      by_cases h1 : (pair10 r).1 = (pair10 c).2
      · have h2 : (pair10 r).2 ≠ (pair10 c).1 := fun h => hNe2 ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    have _ := hlt_c
    simp only [hEq, ↓reduceIte, hA, hB, sub_self]

private theorem repTenGrp_conjTranspose (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (repTenGrp U)ᴴ = repTenGrp Uᴴ := by
  ext r c
  simp only [repTenGrp, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul']
  ring

private theorem repTenGrp_diag (d : Fin 5 → ℂ) (r c : Fin 10) :
    repTenGrp (diag5 d) r c =
      if r = c then d (pair10 r).1 * d (pair10 r).2 else 0 := by
  simp only [repTenGrp, diag5, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hEq : r = c
  · subst hEq
    have hNe : (pair10 r).1 ≠ (pair10 r).2 := ne_of_lt (pair10_lt r)
    simp [hNe]
  · have hPne : pair10 r ≠ pair10 c := fun h => hEq (pair10_inj r c h)
    have hNe1 : ¬ ((pair10 r).1 = (pair10 c).1 ∧ (pair10 r).2 = (pair10 c).2) := by
      rintro ⟨h1, h2⟩; exact hPne (Prod.ext h1 h2)
    have hNe2 : ¬ ((pair10 r).1 = (pair10 c).2 ∧ (pair10 r).2 = (pair10 c).1) := by
      rintro ⟨h1, h2⟩
      have hr := pair10_lt r; have hc := pair10_lt c
      rw [h1, h2] at hr; exact lt_asymm hr hc
    have hA : ((if (pair10 r).1 = (pair10 c).1 then d (pair10 r).1 else 0) *
        if (pair10 r).2 = (pair10 c).2 then d (pair10 r).2 else 0) = 0 := by
      by_cases h1 : (pair10 r).1 = (pair10 c).1
      · have h2 : (pair10 r).2 ≠ (pair10 c).2 := fun h => hNe1 ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    have hB : ((if (pair10 r).1 = (pair10 c).2 then d (pair10 r).1 else 0) *
        if (pair10 r).2 = (pair10 c).1 then d (pair10 r).2 else 0) = 0 := by
      by_cases h1 : (pair10 r).1 = (pair10 c).2
      · have h2 : (pair10 r).2 ≠ (pair10 c).1 := fun h => hNe2 ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    simp only [hEq, ↓reduceIte, hA, hB, sub_self]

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
    4. Exact Mixed `U(1)_Y × SU(2)²` Index-Anomaly Cancellation (C5 convention explicit):
       Under standard Dynkin normalization `T(5̄) = 1/2` (`2 T(5̄) = 1` `SU(2)_{01}` doublet of
       hypercharge `Y = -3`) and `T(10) = 3/2` (`2 T(10) = 3` `SU(2)_{01}` doublets of
       hypercharge `Y = +1`), in a background with `SU(2)_{01}` instanton charge `Q = Ind(5̄) = 2 q_mode`
       (`Q` zero modes per `SU(2)_{01}` doublet, so `Ind(5̄) = Q` and `Ind(10) = 3 Q`), the
       Ginsparg-Wilson trace identity `Tr(γ̂_5) = 2 Ind` yields
       `Tr(γ̂_5 Y)_{5̄} = 2 (-3) Ind(5̄) = -6 Q = -12 q_mode`,
       `Tr(γ̂_5 Y)_{10} = 2 (+1) Ind(10) = +6 Q = +12 q_mode`, and
       `Tr(γ̂_5 Y)_{10} + Tr(γ̂_5 Y)_{5̄} = 0` (at `q_mode = 1, Q = 2`: `+12 + (-12) = 0`), where
       the component-sum expressions `∑ su2Doublet * Y * Q` coincide with `2 (doublet count × Y) Q`
       because each `SU(2)` doublet spans `2` weak-isospin components.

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
    -- (4) Exact tracelessness and mixed U(1)_Y x SU(2)^2 zero-mode cancellation for all q_mode ∈ ℤ
    ((∑ c : Fin 5, hypercharge5 c) = 0 ∧
      (∑ c : Fin 5, hypercharge5bar c) = 0 ∧
      (∑ r : Fin 10, hypercharge10 r) = 0) ∧
    (∀ q_mode : ℤ,
      let Q : ℤ := 2 * q_mode
      let trGW5bar : ℤ := 2 * (-3) * Q
      let trGW10 : ℤ := 2 * (3 * 1) * Q
      trGW5bar = -6 * Q ∧ trGW5bar = -12 * q_mode ∧
      trGW10 = 6 * Q ∧ trGW10 = 12 * q_mode ∧
      (∑ c : Fin 5, su2Doublet5bar c * hypercharge5bar c * Q) = trGW5bar ∧
      (∑ r : Fin 10, su2Doublet10 r * hypercharge10 r * Q) = trGW10 ∧
      trGW10 + trGW5bar = 0) := by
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
  · intro q_mode
    dsimp only
    have h5 : (∑ c : Fin 5, su2Doublet5bar c * hypercharge5bar c) = -6 := by decide
    have h10 : (∑ r : Fin 10, su2Doublet10 r * hypercharge10 r) = 6 := by decide
    have h5I : (∑ c : Fin 5, su2Doublet5bar c * hypercharge5bar c * (2 * q_mode)) =
        -6 * (2 * q_mode) := by
      rw [← Finset.sum_mul, h5]
    have h10I : (∑ r : Fin 10, su2Doublet10 r * hypercharge10 r * (2 * q_mode)) =
        6 * (2 * q_mode) := by
      rw [← Finset.sum_mul, h10]
    refine ⟨by ring, by ring, by ring, by ring, ?_, ?_, by ring⟩
    · linarith
    · linarith

/-! ## Section 6: Quadratic Dynkin Trace vs Cubic Anomaly Polynomial and Lüscher Gauge-Anomaly Identities -/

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
        add_zero]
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
          = Matrix.trace (P * (X * P * dP)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((X * P * dP) * P) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (X * (P * dP * P)) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPdPP, Matrix.mul_zero, Matrix.trace_zero]
    have hT2 : Matrix.trace (P * X * dP) = Matrix.trace (X * (dP * P)) := by
      calc Matrix.trace (P * X * dP)
          = Matrix.trace (P * (X * dP)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((X * dP) * P) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (X * (dP * P)) := by simp only [Matrix.mul_assoc]
    have hT3 : Matrix.trace (P * dP * X * P) = Matrix.trace (X * (P * dP)) := by
      calc Matrix.trace (P * dP * X * P)
          = Matrix.trace ((P * dP) * (X * P)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((X * P) * (P * dP)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (X * ((P * P) * dP)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (X * (P * dP)) := by rw [hP]
    rw [hT1, hT2, hT3, zero_sub]
    have hSum : Matrix.trace (X * (dP * P)) + Matrix.trace (X * (P * dP)) =
        Matrix.trace (X * dP) := by
      rw [← Matrix.trace_add, ← mul_add, hdP]
    linear_combination -hSum

/-- Theorem 6 (`SU(5)` Quadratic Dynkin-Index Ratio vs Continuum Cubic Anomaly Polynomial and
    Lüscher Local/Mixed Gauge-Anomaly Extraction Identities):
    Scope:
    1. Exact Quadratic Dynkin-Index Formula: for ALL traceless `X, Y ∈ sl(n, ℂ)`,
       `Tr_{Λ²}(ρ(X) ρ(Y)) = (n - 2) Tr(X Y)` and `Tr_{n̄}(ρ(X) ρ(Y)) = Tr(X Y)`.
       At `n = 5` (`SU(5)`), `T(10) / T(5̄) = +3` (SAME sign, governing the 0-form chiral index
       ratio `Ind(10) / Ind(5̄) = +3` via the 4-form second Chern character `ch_2 ~ Tr_R(F²)`).
    2. Exact Cubic Anomaly Polynomial Formula: for ALL traceless `X, Y, Z ∈ sl(n, ℂ)`,
       `Tr_{Λ²}(ρ(X){ρ(Y), ρ(Z)}) = (n - 4) Tr(X{Y, Z})` and `Tr_{n̄}(ρ(X){ρ(Y), ρ(Z)}) = -Tr(X{Y, Z})`.
       At `n = 5`, `A(10) / A(5̄) = -1` (OPPOSITE sign!) and `A(10) + A(5̄) = 0` identically,
       governing the continuum-limit `(4, 2)`-form `ch_3 ~ Tr_R(F³)` local gauge anomaly.
    3. Exact Lüscher Gauge-Anomaly Extraction Identities: for EVERY overlap projector `P² = P`,
       first-order physical variation `dP * P + P * dP = dP`, and local gauge generators
       `X, X_1, X_2`:
       - Pure-gauge Berry curvature equals the consistent anomaly 2-cocycle:
         `Ω(δ_{X_1}, δ_{X_2}) = -i Tr(P [X_1, X_2])`;
       - Mixed gauge-physical Berry curvature equals the exact physical variation of the local
         anomaly: `Ω(δ_X, δ_phys) = -i Tr(X dP)`.
    4. Explicit noncommuting `SU(5)` witness `(witX5, witY5, witZ5)` simultaneously proving
       additive quadratic Dynkin trace (`6 + 2 = 8 ≠ 0`, ratio `+3:1`) alongside exact cubic
       anomaly polynomial cancellation (`+2 + (-2) = 0`, ratio `-1:1`).

    Does not prove: Identification of the 4-form `ch_2` with a 2-form curvature on gauge-field
    space (continuum Quillen-Bismut-Freed 2-form curvature derives from `ch_3`, while finite-spacing
    `Q ≠ 0` projector Berry curvature also receives non-anomalous zero-mode-bundle and exact 2-form
    contributions), exact cancellation of local gauge anomalies at finite lattice spacing `a > 0`,
    or global vanishing of the `SU(5)` non-Abelian lattice measure-current integrability obstruction
    across all `Q ≠ 0` gauge orbits. -/
theorem thm_qnonzero_bismut_freed_vs_luscher_anomaly_separation :
    -- (1) Quadratic Dynkin-index law: +3:1 on SU(5) (governs 0-form index ratio Ind(10)/Ind(5̄) = +3)
    (∀ {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ),
      Matrix.trace X = 0 → Matrix.trace Y = 0 →
      anti2QuadTrace X Y = ((n : ℂ) - 2) * Matrix.trace (X * Y) ∧
      conjFundQuadTrace X Y = Matrix.trace (X * Y)) ∧
    (∀ (X Y : Matrix (Fin 5) (Fin 5) ℂ),
      Matrix.trace X = 0 → Matrix.trace Y = 0 →
      anti2QuadTrace X Y = 3 * conjFundQuadTrace X Y ∧
      anti2QuadTrace X Y + conjFundQuadTrace X Y = 4 * conjFundQuadTrace X Y) ∧
    -- (2) Cubic anomaly polynomial law: -1:1 on SU(5) (governs continuum local gauge anomaly)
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
    constructor <;> ring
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
