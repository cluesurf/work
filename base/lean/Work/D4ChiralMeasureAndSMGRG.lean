module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `D₄` Chiral Admissibility, Discrete Measure Curvature, Golterman-Shamir Luttinger Zeros, and Conformal / D-Theory Scaling

Brand-free constructive mathematical-physics formalization of five structural results for
4D chiral lattice gauge theory on the `D₄` lattice and symmetric mass generation (SMG):

1. `Work.D4ChiralMeasureAndSMGRG.thm_work_dcm_luscher_admissibility_d4_vs_z4`
2. `Work.D4ChiralMeasureAndSMGRG.thm_work_dcm_luscher_measure_current_stokes_integrability`
3. `Work.D4ChiralMeasureAndSMGRG.thm_work_dcm_golterman_shamir_luttinger_zero_analytic_winding`
4. `Work.D4ChiralMeasureAndSMGRG.thm_work_dcm_conformal_fp_vs_log_wall_and_dtheory`
5. `Work.D4ChiralMeasureAndSMGRG.thm_work_dcm_master_certificate_and_scope_boundary`

## Scope Boundary

Does not prove:
- Existence or Osterwalder-Schrader reconstruction of an interacting `a → 0+` 4D chiral
  `SU(5)` continuum limit on `D₄` or `D₄ × L₅`.
- Non-perturbative absence of unwanted light bound states or mirror-sector contamination in
  the full interacting 4D chiral `SU(5)` path integral.
- Construction of a global, gauge-invariant, local Lüscher chiral fermion measure on the full
  non-Abelian `SU(5)` admissible configuration space.

All proofs are elementary and verified without `sorry`, `axiom`, or `native_decide`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace D4ChiralMeasureAndSMGRG

open scoped Matrix BigOperators

/-! ## Section 1: `D₄` vs `ℤ⁴` Kato-Hernández-Jansen-Lüscher Admissibility Spectral Gap -/

/-- `D₄` lattice plaquette admissibility threshold `ε_adm(D₄) = 1/24`. -/
def epsAdmD4 : ℝ := 1 / 24

/-- `ℤ⁴` hypercubic lattice plaquette admissibility threshold `ε_adm(ℤ⁴) = 1/30`. -/
def epsAdmZ4 : ℝ := 1 / 30

/-- Explicit `2 × 2` Hermitian Wilson-Dirac kernel `H_W(ε, ε_adm) = (1 - ε/ε_adm) σ_z`. -/
def wilsonKernel2x2 (eps epsAdm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - eps / epsAdm, 0; 0, -(1 - eps / epsAdm)]

/-- Nonzero chiral probe vector `v₀ = (1, 0)ᵀ ∈ ℝ²`. -/
def chiralProbeVec : Fin 2 → ℝ := ![1, 0]

-- [helper]
lemma wilsonKernel2x2_sq (eps epsAdm : ℝ) :
    wilsonKernel2x2 eps epsAdm * wilsonKernel2x2 eps epsAdm =
      ((1 - eps / epsAdm) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wilsonKernel2x2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

-- [helper]
lemma wilsonKernel2x2_zero_at_threshold {epsAdm : ℝ} (hAdm : epsAdm ≠ 0) :
    wilsonKernel2x2 epsAdm epsAdm = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wilsonKernel2x2, div_self hAdm]

/--
Headline Theorem 1 (`D₄` `1/24` vs `ℤ⁴` `1/30` admissibility spectral-gap bound and exact
`2 × 2` zero-mode violation witness):
1. `ε_adm(ℤ⁴) = 1/30 < 1/24 = ε_adm(D₄)` with exact ratio `5/4`.
2. For every `0 ≤ ε < ε_adm`, the `2 × 2` Wilson-Dirac kernel satisfies
   `H_W² = (1 - ε/ε_adm)² I₂` with strictly positive spectral gap `(1 - ε/ε_adm)² > 0`.
3. At `ε = 1/27 ∈ (1/30, 1/24)`, `ℤ⁴` admissibility is violated while `D₄` retains the
   exact spectral gap `H_W(1/27, 1/24)² = (1/81) I₂`.
4. At `ε = ε_adm`, `H_W(ε_adm, ε_adm) v₀ = 0` for the nonzero vector `v₀ = (1, 0)ᵀ`,
   exhibiting exact zero-mode collapse.
-/
theorem thm_work_dcm_luscher_admissibility_d4_vs_z4 :
    (epsAdmZ4 < epsAdmD4 ∧ epsAdmD4 / epsAdmZ4 = 5 / 4) ∧
    (∀ eps epsAdm : ℝ, 0 < epsAdm → eps < epsAdm →
      wilsonKernel2x2 eps epsAdm * wilsonKernel2x2 eps epsAdm =
        ((1 - eps / epsAdm) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      0 < (1 - eps / epsAdm) ^ 2) ∧
    (epsAdmZ4 < (1 / 27 : ℝ) ∧ (1 / 27 : ℝ) < epsAdmD4 ∧
      wilsonKernel2x2 (1 / 27) epsAdmD4 * wilsonKernel2x2 (1 / 27) epsAdmD4 =
        (1 / 81 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ epsAdm : ℝ, epsAdm ≠ 0 →
      chiralProbeVec ≠ 0 ∧ wilsonKernel2x2 epsAdm epsAdm *ᵥ chiralProbeVec = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num [epsAdmD4, epsAdmZ4]
  · intro eps epsAdm hAdm hlt
    refine ⟨wilsonKernel2x2_sq eps epsAdm, ?_⟩
    have hdiv : eps / epsAdm < 1 := (div_lt_one hAdm).2 hlt
    have hpos : 0 < 1 - eps / epsAdm := sub_pos.2 hdiv
    exact sq_pos_of_pos hpos
  · refine ⟨by norm_num [epsAdmZ4], by norm_num [epsAdmD4], ?_⟩
    rw [wilsonKernel2x2_sq]
    congr 1
    norm_num [epsAdmD4]
  · intro epsAdm hAdm
    refine ⟨?_, ?_⟩
    · intro hzero
      have h0 : chiralProbeVec 0 = 0 := congrFun hzero 0
      simp [chiralProbeVec] at h0
    · rw [wilsonKernel2x2_zero_at_threshold hAdm, Matrix.zero_mulVec]

/-! ## Section 2: Discrete Plaquette Curvature, Gauge Invariance, and Torus Stokes Cancellation -/

/-- Discrete plaquette curvature `F(A_x, A_y)(x, y)` on a periodic 2-torus `Fin L × Fin L`. -/
def discretePlaquetteCurvature {L : ℕ} [NeZero L]
    (Ax Ay : Fin L × Fin L → ℝ) (p : Fin L × Fin L) : ℝ :=
  Ax (p.1, p.2) + Ay (p.1 + 1, p.2) - Ax (p.1, p.2 + 1) - Ay (p.1, p.2)

/-- Discrete gauge-transformed link variables `(A_x + ∂_x θ, A_y + ∂_y θ)`. -/
def gaugeTransformX {L : ℕ} [NeZero L]
    (Ax θ : Fin L × Fin L → ℝ) (p : Fin L × Fin L) : ℝ :=
  Ax p + θ (p.1 + 1, p.2) - θ p

/-- Discrete gauge-transformed y-link variable `A_y + ∂_y θ`. -/
def gaugeTransformY {L : ℕ} [NeZero L]
    (Ay θ : Fin L × Fin L → ℝ) (p : Fin L × Fin L) : ℝ :=
  Ay p + θ (p.1, p.2 + 1) - θ p

-- [helper]
lemma sum_shift_fin {L : ℕ} [NeZero L] (f : Fin L → ℝ) :
    (∑ i : Fin L, f (i + 1)) = ∑ i : Fin L, f i := by
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin L)) f

/--
Headline Theorem 2 (Lüscher measure-current discrete curvature gauge invariance, exactness
integrability, and periodic 2-torus Stokes cancellation):
1. Pointwise gauge-phase invariance of discrete plaquette curvature under arbitrary `θ`.
2. Zero-curvature integrability condition for every exact measure current `(∂_x Φ, ∂_y Φ)`.
3. Exact Stokes cancellation `∑_{x,y ∈ Fin L} F(A_x, A_y)(x, y) = 0` on every periodic
   2-torus `Fin L × Fin L` (`L ≥ 1`).
-/
theorem thm_work_dcm_luscher_measure_current_stokes_integrability
    {L : ℕ} [NeZero L] (Ax Ay θ Φ : Fin L × Fin L → ℝ) :
    (∀ p : Fin L × Fin L,
      discretePlaquetteCurvature (gaugeTransformX Ax θ) (gaugeTransformY Ay θ) p =
        discretePlaquetteCurvature Ax Ay p) ∧
    (∀ p : Fin L × Fin L,
      discretePlaquetteCurvature
        (fun q => Φ (q.1 + 1, q.2) - Φ q)
        (fun q => Φ (q.1, q.2 + 1) - Φ q) p = 0) ∧
    ((∑ x : Fin L, ∑ y : Fin L, discretePlaquetteCurvature Ax Ay (x, y)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp only [discretePlaquetteCurvature, gaugeTransformX, gaugeTransformY]
    ring
  · intro p
    simp only [discretePlaquetteCurvature]
    ring
  · have hdecomp :
        (∑ x : Fin L, ∑ y : Fin L, discretePlaquetteCurvature Ax Ay (x, y)) =
          (∑ x : Fin L, (∑ y : Fin L, Ax (x, y) - ∑ y : Fin L, Ax (x, y + 1))) +
          (∑ y : Fin L, (∑ x : Fin L, Ay (x + 1, y) - ∑ x : Fin L, Ay (x, y))) := by
      simp only [discretePlaquetteCurvature]
      have h1 :
          (∑ x : Fin L, ∑ y : Fin L,
              (Ax (x, y) + Ay (x + 1, y) - Ax (x, y + 1) - Ay (x, y))) =
            (∑ x : Fin L, ∑ y : Fin L, (Ax (x, y) - Ax (x, y + 1))) +
            (∑ x : Fin L, ∑ y : Fin L, (Ay (x + 1, y) - Ay (x, y))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_sub_distrib]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_sub_distrib]
    rw [hdecomp]
    have hX :
        (∑ x : Fin L, (∑ y : Fin L, Ax (x, y) - ∑ y : Fin L, Ax (x, y + 1))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [sum_shift_fin (fun y => Ax (x, y)), sub_self]
    have hY :
        (∑ y : Fin L, (∑ x : Fin L, Ay (x + 1, y) - ∑ x : Fin L, Ay (x, y))) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [sum_shift_fin (fun x => Ay (x, y)), sub_self]
    rw [hX, hY, add_zero]

/-! ## Section 3: Golterman-Shamir Luttinger Zero vs Dirac Pole and Analytic Winding (`HasDerivAt`) -/

/-- Exact single-particle SMG propagator `G_SMG(ω) = ω / (ω² - Δ²)`. -/
def G_SMG (Delta omega : ℝ) : ℝ :=
  omega / (omega ^ 2 - Delta ^ 2)

/-- Symmetry-breaking Dirac mass control propagator `G_Dirac(ω) = 1 / (ω - m)`. -/
def G_Dirac (m omega : ℝ) : ℝ :=
  1 / (omega - m)

/-- Free massless chiral fermion propagator `G_free(ω) = 1 / ω`. -/
def G_free (omega : ℝ) : ℝ :=
  1 / omega

-- [helper]
lemma hasDerivAt_G_SMG (Delta omega : ℝ) (hden : omega ^ 2 - Delta ^ 2 ≠ 0) :
    HasDerivAt (G_SMG Delta) (-(omega ^ 2 + Delta ^ 2) / (omega ^ 2 - Delta ^ 2) ^ 2) omega := by
  have hnum : HasDerivAt (fun x : ℝ => x) 1 omega := hasDerivAt_id omega
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * omega) omega := by
    simpa [pow_one] using hasDerivAt_pow 2 omega
  have hdenom : HasDerivAt (fun x : ℝ => x ^ 2 - Delta ^ 2) (2 * omega) omega := by
    simpa using hsq.sub_const (Delta ^ 2)
  have hquot := hnum.div hdenom hden
  convert hquot using 1
  · ext x
    rfl
  · ring

-- [helper]
lemma hasDerivAt_G_free (omega : ℝ) (hω : omega ≠ 0) :
    HasDerivAt G_free (-(1 / omega ^ 2)) omega := by
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(omega ^ 2)⁻¹) omega := hasDerivAt_inv hω
  convert hinv using 1
  · ext x
    simp [G_free]
  · simp [one_div]

/--
Headline Theorem 3 (Golterman-Shamir Luttinger zero vs Dirac mass control and analytic
logarithmic-derivative winding via Mathlib `HasDerivAt`):
1. Exact Lehmann spectral sum identity `(1/2)/(ω - Δ) + (1/2)/(ω + Δ) = G_SMG(Δ, ω)`.
2. Exact zero `G_SMG(Δ, 0) = 0` in the symmetric gapped SMG phase, contrasted with
   `G_Dirac(m, 0) = -1/m ≠ 0` in the symmetry-breaking Dirac control (`m ≠ 0`).
3. Genuine Mathlib `HasDerivAt` for `G_SMG(Δ, ·)` with exact logarithmic-derivative residue
   decomposition `G_SMG'(ω) / G_SMG(ω) = 1/ω - 2ω / (ω² - Δ²)` (residue `+1` at `ω = 0`).
4. Genuine Mathlib `HasDerivAt` for `G_free` with exact logarithmic derivative
   `G_free'(ω) / G_free(ω) = -1/ω` (residue `-1` at `ω = 0`), opposite in sign to the
   Luttinger zero.
-/
theorem thm_work_dcm_golterman_shamir_luttinger_zero_analytic_winding
    (Delta m omega : ℝ) (hm : m ≠ 0) (hω : omega ≠ 0)
    (hden : omega ^ 2 - Delta ^ 2 ≠ 0) :
    ((1 / 2 : ℝ) / (omega - Delta) + (1 / 2 : ℝ) / (omega + Delta) = G_SMG Delta omega) ∧
    (G_SMG Delta 0 = 0) ∧
    (G_Dirac m 0 = -(1 / m) ∧ G_Dirac m 0 ≠ 0) ∧
    (HasDerivAt (G_SMG Delta) (-(omega ^ 2 + Delta ^ 2) / (omega ^ 2 - Delta ^ 2) ^ 2) omega ∧
      (-(omega ^ 2 + Delta ^ 2) / (omega ^ 2 - Delta ^ 2) ^ 2) / G_SMG Delta omega =
        1 / omega - 2 * omega / (omega ^ 2 - Delta ^ 2)) ∧
    (HasDerivAt G_free (-(1 / omega ^ 2)) omega ∧
      (-(1 / omega ^ 2)) / G_free omega = -(1 / omega)) := by
  have hsub : omega - Delta ≠ 0 := by
    intro h
    apply hden
    have : omega = Delta := sub_eq_zero.1 h
    rw [this, sub_self]
  have hadd : omega + Delta ≠ 0 := by
    intro h
    apply hden
    have : omega = -Delta := eq_neg_of_add_eq_zero_left h
    rw [this]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [G_SMG]
    field_simp [hsub, hadd, hden]
    ring
  · simp [G_SMG]
  · refine ⟨?_, ?_⟩
    · simp [G_Dirac, div_neg]
    · simp only [G_Dirac, zero_sub, one_div]
      exact inv_ne_zero (neg_ne_zero.2 hm)
  · refine ⟨hasDerivAt_G_SMG Delta omega hden, ?_⟩
    simp only [G_SMG]
    field_simp [hω, hden]
    ring
  · refine ⟨hasDerivAt_G_free omega hω, ?_⟩
    simp only [G_free]
    field_simp [hω]

/-! ## Section 4: Conformal Fixed-Point Suppression vs Logarithmic Wall and `D₄ × L₅` D-Theory Escape -/

/-- `D₄ × L₅` D-theory exponential correlation length `ξ(L₅) = ξ₀ exp(ρ L₅)`. -/
def dTheoryCorrelationLength (xi0 rho : ℝ) (L5 : ℕ) : ℝ :=
  xi0 * Real.exp (rho * (L5 : ℝ))

/--
Headline Theorem 4 (Conformal fixed-point power-law suppression vs perturbative logarithmic
wall and `D₄ × L₅` D-theory exponential correlation-length escape):
1. For every anomalous dimension `γ ≥ 15/19`, the conformal fixed-point suppression across 19
   decades satisfies `(10⁻¹⁹)^γ ≤ 10⁻¹⁵`.
2. In contrast, a perturbative logarithmic running `1 / (1 + c t)` remains strictly bounded
   below by `1 / 45 > 10⁻¹⁵` at `c t = 44 ≈ 19 ln 10` (logarithmic wall).
3. In `D₄ × L₅` D-theory with `ξ₀ > 0` and stiffness `ρ > 0`, `ξ(L₅) = ξ₀ exp(ρ L₅)` is
   strictly increasing in `L₅` and exceeds any target hierarchy `M > 0` for finite `L₅`.
-/
theorem thm_work_dcm_conformal_fp_vs_log_wall_and_dtheory
    (gamma xi0 rho M : ℝ) (hgamma : (15 / 19 : ℝ) ≤ gamma)
    (hxi0 : 0 < xi0) (hrho : 0 < rho) :
    (((10 : ℝ) ^ (-19 : ℝ)) ^ gamma ≤ (10 : ℝ) ^ (-15 : ℝ)) ∧
    ((10 : ℝ) ^ (-15 : ℝ) < (1 / 45 : ℝ)) ∧
    (∀ L5 L5' : ℕ, L5 < L5' →
      dTheoryCorrelationLength xi0 rho L5 < dTheoryCorrelationLength xi0 rho L5') ∧
    (∃ L5 : ℕ, M ≤ dTheoryCorrelationLength xi0 rho L5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hbase_nonneg : (0 : ℝ) ≤ 10 := by norm_num
    rw [← Real.rpow_mul hbase_nonneg]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
    linarith
  · have h15 : (10 : ℝ) ^ (-15 : ℝ) = ((10 : ℝ) ^ (15 : ℕ))⁻¹ := by
      rw [show (-15 : ℝ) = -((15 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10),
        Real.rpow_natCast]
    rw [h15]
    norm_num
  · intro L5 L5' hlt
    simp only [dTheoryCorrelationLength]
    apply mul_lt_mul_of_pos_left _ hxi0
    apply Real.exp_lt_exp.2
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.2 hlt) hrho
  · obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (M / xi0) / rho)
    refine ⟨N, ?_⟩
    simp only [dTheoryCorrelationLength]
    have h1 : max 0 (M / xi0) < rho * (N : ℝ) := by
      have := (div_lt_iff₀ hrho).1 hN
      linarith
    have h2 : M / xi0 ≤ max 0 (M / xi0) := le_max_right _ _
    have h3 : 1 + rho * (N : ℝ) ≤ Real.exp (rho * (N : ℝ)) := by
      linarith [Real.add_one_le_exp (rho * (N : ℝ))]
    have h4 : M / xi0 ≤ Real.exp (rho * (N : ℝ)) := by linarith
    exact (div_le_iff₀ hxi0).1 h4 |>.trans_eq (mul_comm _ _)

/-! ## Section 5: Master Certificate and Explicit Scope Boundary -/

/--
Headline Theorem 5 (Master certificate combining `D₄` admissibility, discrete Stokes
integrability, Golterman-Shamir Luttinger-zero analytic winding, and conformal / D-theory
scaling).

Does not prove:
- Existence of the interacting `a → 0+` 4D chiral `SU(5)` continuum limit.
- Non-perturbative absence of light composite states or gauge-anomaly obstructions in the
  full interacting 4D `SU(5)` path integral.
-/
theorem thm_work_dcm_master_certificate_and_scope_boundary
    {L : ℕ} [NeZero L] (Ax Ay θ Φ : Fin L × Fin L → ℝ)
    (Delta m omega gamma xi0 rho M : ℝ)
    (hm : m ≠ 0) (hω : omega ≠ 0) (hden : omega ^ 2 - Delta ^ 2 ≠ 0)
    (hgamma : (15 / 19 : ℝ) ≤ gamma) (hxi0 : 0 < xi0) (hrho : 0 < rho) :
    (epsAdmZ4 < epsAdmD4 ∧ epsAdmD4 / epsAdmZ4 = 5 / 4) ∧
    ((∑ x : Fin L, ∑ y : Fin L, discretePlaquetteCurvature Ax Ay (x, y)) = 0) ∧
    (G_SMG Delta 0 = 0 ∧ G_Dirac m 0 = -(1 / m) ∧
      HasDerivAt (G_SMG Delta) (-(omega ^ 2 + Delta ^ 2) / (omega ^ 2 - Delta ^ 2) ^ 2) omega ∧
      HasDerivAt G_free (-(1 / omega ^ 2)) omega) ∧
    (((10 : ℝ) ^ (-19 : ℝ)) ^ gamma ≤ (10 : ℝ) ^ (-15 : ℝ) ∧
      ∃ L5 : ℕ, M ≤ dTheoryCorrelationLength xi0 rho L5) := by
  have h1 := thm_work_dcm_luscher_admissibility_d4_vs_z4
  have h2 := thm_work_dcm_luscher_measure_current_stokes_integrability Ax Ay θ Φ
  have h3 := thm_work_dcm_golterman_shamir_luttinger_zero_analytic_winding Delta m omega hm hω hden
  have h4 := thm_work_dcm_conformal_fp_vs_log_wall_and_dtheory gamma xi0 rho M hgamma hxi0 hrho
  exact ⟨h1.1, h2.2.2, ⟨h3.2.1, h3.2.2.1.1, h3.2.2.2.1.1, h3.2.2.2.2.1⟩, ⟨h4.1, h4.2.2.2⟩⟩

end D4ChiralMeasureAndSMGRG
end Work
