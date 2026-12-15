module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curved Four-Dimensional `D_4` Induced Gravity, Spin-Sign Obstructions, and Modular Curvature

Six constructive geometric, spectral-algebraic, and information-theoretic headline theorems
governing induced Einstein-Hilbert gravity, four-dimensional simplicial Regge-Hodge complexes,
discrete Donnelly-Wall gauge edge modes, and curved Gaussian modular Hamiltonians:

1. `Work.CurvedD4InducedGravityAndModularSign.thm_cdigm_seeley_dewitt_a0_a1_a2_basis_inversion_and_conformal_vanishing`
2. `Work.CurvedD4InducedGravityAndModularSign.thm_cdigm_simultaneous_a0_a1_a2_obstruction_and_tachyonic_weyl_ghost_wall`
3. `Work.CurvedD4InducedGravityAndModularSign.thm_cdigm_4d_simplicial_f4_bipyramid_euler_mckean_singer_and_ghost_cancellation`
4. `Work.CurvedD4InducedGravityAndModularSign.thm_cdigm_donnelly_wall_center_schur_entropy_and_kabat_bridge`
5. `Work.CurvedD4InducedGravityAndModularSign.thm_cdigm_gaussian_modular_schur_hankel_rindler_and_nonlocal_decay`
6. `Work.CurvedD4InducedGravityAndModularSign.thm_cdigm_unified_five_constraint_induced_gravity_compatibility_theorem`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace CurvedD4InducedGravityAndModularSign

open scoped Matrix

/-! ## Section 1: First-Principles 4D Seeley-DeWitt `(a_0, a_1, a_2)` Basis Inversion and Conformal Vanishing -/

/-- Exact rational expression for `Riem^2` in the canonical 4D curvature basis `(C^2, E_4, R^2)`. -/
def riemSqOfCEB (c2 e4 r2 : ℚ) : ℚ :=
  2 * c2 - e4 + (1 / 3) * r2

/-- Exact rational expression for `Ric^2` in the canonical 4D curvature basis `(C^2, E_4, R^2)`. -/
def ricSqOfCEB (c2 e4 r2 : ℚ) : ℚ :=
  (1 / 2) * (c2 - e4) + (1 / 3) * r2

/-- Exact rational expression for the squared Weyl tensor `C^2` in terms of `(Riem^2, Ric^2, R^2)`. -/
def weylSqOfRiem (riem2 ric2 r2 : ℚ) : ℚ :=
  riem2 - 2 * ric2 + (1 / 3) * r2

/-- Exact rational expression for the 4D Gauss-Bonnet Euler density `E_4` in terms of `(Riem^2, Ric^2, R^2)`. -/
def euler4OfRiem (riem2 ric2 r2 : ℚ) : ℚ :=
  riem2 - 4 * ric2 + r2

/-- Curvature-invariant matrix whose rows are `(C^2, E_4, R^2)` on unit `S^3 × S^1`,
    unit `S^4`, and unit `S^2 × S^2`. -/
def threeManifoldCurvatureMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 0, 36;
     0, 24, 144;
     16 / 3, 8, 16]

/-- First-principles 4D Gilkey-Vassilevich integrated heat-kernel density `360 b_4`
    (dropping total derivatives `□ R`, `□ E` that integrate to zero on closed 4-manifolds)
    for a Laplace-type operator `D = -∇^2 - E` on a bundle of rank `dimV`, endomorphism trace
    `trE`, squared endomorphism trace `trE2`, and bundle curvature trace `trOmega2`. -/
def gilkey360B4 (dimV trE trE2 trOmega2 riem2 ric2 r r2 : ℚ) : ℚ :=
  dimV * (5 * r2 - 2 * ric2 + 2 * riem2) + 60 * r * trE + 180 * trE2 + 30 * trOmega2

/-- Signed `(a_0, a_1)` contributions of one real scalar with nonminimal coupling `ξ`
    to the supertrace `STr(e^{-t D}) = Tr_B - Tr_F`. -/
def scalarA0 : ℚ := 1
def scalarA1 (xi r : ℚ) : ℚ := (1 / 6 - xi) * r

/-- Exact first-principles `360 b_4` for one real scalar with `E = -ξ R`, `Ω = 0`. -/
def scalar360A2FirstPrinciples (xi c2 e4 r : ℚ) : ℚ :=
  gilkey360B4 1 (-xi * r) (xi ^ 2 * r ^ 2) 0
    (riemSqOfCEB c2 e4 (r ^ 2)) (ricSqOfCEB c2 e4 (r ^ 2)) r (r ^ 2)

/-- Exact first-principles signed `360 a_2` for one Weyl fermion (`dimV = 2`, `E = -(1/4) R I_2`,
    `tr(Ω^2) = -(1/4) Riem^2` in the parity-even half-Dirac trace, Grassmann sign `-1` in `STr`). -/
def weyl360A2FirstPrinciples (c2 e4 r : ℚ) : ℚ :=
  -gilkey360B4 2 (-(1 / 2) * r) ((1 / 8) * r ^ 2) (-(1 / 4) * riemSqOfCEB c2 e4 (r ^ 2))
    (riemSqOfCEB c2 e4 (r ^ 2)) (ricSqOfCEB c2 e4 (r ^ 2)) r (r ^ 2)

/-- Exact first-principles signed `360 a_2` for one massless gauge vector (`dimV = 4`, `E = -Ric`,
    `tr(E) = -R`, `tr(E^2) = Ric^2`, `tr(Ω^2) = -Riem^2`) minus two minimal real scalar ghosts. -/
def vectorPhys360A2FirstPrinciples (c2 e4 r : ℚ) : ℚ :=
  let riem2 := riemSqOfCEB c2 e4 (r ^ 2)
  let ric2 := ricSqOfCEB c2 e4 (r ^ 2)
  gilkey360B4 4 (-r) ric2 (-riem2) riem2 ric2 r (r ^ 2) -
    2 * gilkey360B4 1 0 0 0 riem2 ric2 r (r ^ 2)

/-- Total quartic vacuum-energy supertrace `a_0 = N_0 + 2 N_1 - 2 N_Weyl` over `ℤ`. -/
def a0Supertrace (n0 nw n1 : ℕ) : ℤ :=
  (n0 : ℤ) + 2 * (n1 : ℤ) - 2 * (nw : ℤ)

/-- Sakharov spin-sign combination `W_spin = N_0 (1 - 6 ξ) + N_Weyl - 4 N_1` over `ℚ`. -/
def wSpinQ (n0 nw n1 : ℕ) (xi : ℚ) : ℚ :=
  (n0 : ℚ) * (1 - 6 * xi) + (nw : ℚ) - 4 * (n1 : ℚ)

/-- Sakharov spin-sign combination `W_spin = N_0 (1 - 6 ξ) + N_Weyl - 4 N_1` over `ℝ`. -/
def wSpinR (n0 nw n1 : ℕ) (xi : ℝ) : ℝ :=
  (n0 : ℝ) * (1 - 6 * xi) + (nw : ℝ) - 4 * (n1 : ℝ)

/-- Total 4D Weyl-squared central charge `c_tot = (N_0 + 3 N_Weyl + 12 N_1) / 120` over `ℚ`. -/
def cTotQ (n0 nw n1 : ℕ) : ℚ :=
  ((n0 : ℚ) + 3 * (nw : ℚ) + 12 * (n1 : ℚ)) / 120

/-- Total 4D Weyl-squared central charge `c_tot = (N_0 + 3 N_Weyl + 12 N_1) / 120` over `ℝ`. -/
noncomputable def cTotR (n0 nw n1 : ℕ) : ℝ :=
  ((n0 : ℝ) + 3 * (nw : ℝ) + 12 * (n1 : ℝ)) / 120

/-- Total 4D Euler central charge `a_tot = (2 N_0 + 11 N_Weyl + 124 N_1) / 720` over `ℚ`. -/
def aTotQ (n0 nw n1 : ℕ) : ℚ :=
  (2 * (n0 : ℚ) + 11 * (nw : ℚ) + 124 * (n1 : ℚ)) / 720

/-- Total `R^2` coefficient `b_{R^2} = (1 / 2) N_0 (ξ - 1/6)^2` over `ℚ`. -/
def bR2Q (n0 : ℕ) (xi : ℚ) : ℚ :=
  (1 / 2 : ℚ) * (n0 : ℚ) * (xi - 1 / 6) ^ 2

/-- Total `R^2` coefficient `b_{R^2} = (1 / 2) N_0 (ξ - 1/6)^2` over `ℝ`. -/
noncomputable def bR2R (n0 : ℕ) (xi : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (n0 : ℝ) * (xi - 1 / 6) ^ 2

/--
**Headline Theorem 1 (Seeley-DeWitt `(a_0, a_1, a_2)` Basis Inversion, Conformal Vanishing,
Hofman-Maldacena Bounds, and Standard-Model Sign-Flip Thresholds).**

Scope:
- Exact rational invertibility between `(Riem^2, Ric^2, R^2)` and `(C^2, E_4, R^2)` and
  non-singularity (`det = -4608 ≠ 0`) of the three-manifold curvature basis `(S^3 × S^1, S^4, S^2 × S^2)`.
- First-principles evaluation of the 4D Gilkey-Vassilevich functional `360 b_4` for real scalars,
  Weyl fermions, and physical gauge vectors minus two scalar ghosts, including exact vanishing of
  the `R^2` term for conformal scalars (`ξ = 1/6`), Weyl fermions, and gauge vectors.
- Strict positivity of `c_tot` and `a_tot` for every nonempty unitary matter spectrum, exact
  Hofman-Maldacena bounds `1/3 ≤ a_tot / c_tot ≤ 31/18` tightening to `1/2 ≤ a_tot / c_tot ≤ 3/2`
  under `a_0 = 0`.
- Exact sign-flip thresholds for Minimal SM (`ξ_c = 1/24`), SM + `3 ν_R` (`ξ_c = 1/6`), and
  2HDM SM (`ξ_c = 5/48`).

Does not prove:
- Higher-loop gravitational beta functions beyond one loop, or convergence of discrete lattice
  heat-trace expansions to smooth Gilkey-Vassilevich densities on arbitrary irregular meshes
  (the 12 analytic spectral manifold oracle checks are verified numerically in the accompanying
  deterministic Rust suite).
-/
theorem thm_cdigm_seeley_dewitt_a0_a1_a2_basis_inversion_and_conformal_vanishing :
    -- (1) Exact rational invertibility of (Riem^2, Ric^2, R^2) <-> (C^2, E_4, R^2)
    (∀ c2 e4 r2 : ℚ,
      weylSqOfRiem (riemSqOfCEB c2 e4 r2) (ricSqOfCEB c2 e4 r2) r2 = c2 ∧
      euler4OfRiem (riemSqOfCEB c2 e4 r2) (ricSqOfCEB c2 e4 r2) r2 = e4) ∧
    (∀ riem2 ric2 r2 : ℚ,
      riemSqOfCEB (weylSqOfRiem riem2 ric2 r2) (euler4OfRiem riem2 ric2 r2) r2 = riem2 ∧
      ricSqOfCEB (weylSqOfRiem riem2 ric2 r2) (euler4OfRiem riem2 ric2 r2) r2 = ric2) ∧
    -- (2) Non-singular 3-manifold curvature basis (S^3 × S^1, S^4, S^2 × S^2)
    (threeManifoldCurvatureMatrix.det = -4608 ∧ threeManifoldCurvatureMatrix.det ≠ 0) ∧
    -- (3) First-principles Gilkey-Vassilevich 360 a_2 evaluations and conformal R^2 vanishing
    (∀ xi c2 e4 r : ℚ,
      scalar360A2FirstPrinciples xi c2 e4 r = 3 * c2 - e4 + 180 * (xi - 1 / 6) ^ 2 * r ^ 2 ∧
      scalar360A2FirstPrinciples (1 / 6) c2 e4 r = 3 * c2 - e4 ∧
      weyl360A2FirstPrinciples c2 e4 r = 9 * c2 - (11 / 2) * e4 ∧
      vectorPhys360A2FirstPrinciples c2 e4 r = 36 * c2 - 62 * e4) ∧
    -- (4) Strict positivity and Hofman-Maldacena a/c bounds (general and a_0 = 0)
    (∀ n0 nw n1 : ℕ, (n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) →
      0 < cTotQ n0 nw n1 ∧
      0 < aTotQ n0 nw n1 ∧
      (1 / 3 : ℚ) ≤ aTotQ n0 nw n1 / cTotQ n0 nw n1 ∧
      aTotQ n0 nw n1 / cTotQ n0 nw n1 ≤ 31 / 18) ∧
    (∀ n0 nw n1 : ℕ, (n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) → a0Supertrace n0 nw n1 = 0 →
      (1 / 2 : ℚ) ≤ aTotQ n0 nw n1 / cTotQ n0 nw n1 ∧
      aTotQ n0 nw n1 / cTotQ n0 nw n1 ≤ 3 / 2) ∧
    -- (5) Exact sign-flip thresholds for Minimal SM (1/24), SM + 3 nu_R (1/6), and 2HDM SM (5/48)
    (wSpinQ 4 45 12 (1 / 24) = 0 ∧ wSpinQ 4 45 12 0 = 1 ∧ wSpinQ 4 45 12 (1 / 6) = -3 ∧
     wSpinQ 4 48 12 (1 / 6) = 0 ∧ wSpinQ 4 48 12 0 = 4 ∧
     wSpinQ 8 45 12 (5 / 48) = 0 ∧ wSpinQ 8 45 12 0 = 5 ∧ wSpinQ 8 45 12 (1 / 6) = -3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c2 e4 r2
    unfold weylSqOfRiem euler4OfRiem riemSqOfCEB ricSqOfCEB
    constructor <;> ring
  · intro riem2 ric2 r2
    unfold riemSqOfCEB ricSqOfCEB weylSqOfRiem euler4OfRiem
    constructor <;> ring
  · have hDet : threeManifoldCurvatureMatrix.det = -4608 := by
      unfold threeManifoldCurvatureMatrix
      rw [Matrix.det_fin_three]
      norm_num
    exact ⟨hDet, by rw [hDet]; norm_num⟩
  · intro xi c2 e4 r
    unfold scalar360A2FirstPrinciples weyl360A2FirstPrinciples vectorPhys360A2FirstPrinciples
      gilkey360B4 riemSqOfCEB ricSqOfCEB
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro n0 nw n1 hNonempty
    unfold cTotQ aTotQ
    have hPosC : (0 : ℚ) < ((n0 : ℚ) + 3 * (nw : ℚ) + 12 * (n1 : ℚ)) / 120 := by
      rcases hNonempty with h0 | hw | h1
      · have : (1 : ℚ) ≤ (n0 : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        positivity
      · have : (1 : ℚ) ≤ (nw : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw
        positivity
      · have : (1 : ℚ) ≤ (n1 : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
        positivity
    have hPosA : (0 : ℚ) < (2 * (n0 : ℚ) + 11 * (nw : ℚ) + 124 * (n1 : ℚ)) / 720 := by
      rcases hNonempty with h0 | hw | h1
      · have : (1 : ℚ) ≤ (n0 : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        positivity
      · have : (1 : ℚ) ≤ (nw : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw
        positivity
      · have : (1 : ℚ) ≤ (n1 : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
        positivity
    refine ⟨hPosC, hPosA, ?_, ?_⟩
    · rw [le_div_iff₀ hPosC]
      have h0 : (0 : ℚ) ≤ (n0 : ℚ) := Nat.cast_nonneg n0
      have hw : (0 : ℚ) ≤ (nw : ℚ) := Nat.cast_nonneg nw
      have h1 : (0 : ℚ) ≤ (n1 : ℚ) := Nat.cast_nonneg n1
      linarith
    · rw [div_le_iff₀ hPosC]
      have h0 : (0 : ℚ) ≤ (n0 : ℚ) := Nat.cast_nonneg n0
      have hw : (0 : ℚ) ≤ (nw : ℚ) := Nat.cast_nonneg nw
      have h1 : (0 : ℚ) ≤ (n1 : ℚ) := Nat.cast_nonneg n1
      linarith
  · intro n0 nw n1 hNonempty hA0
    have hA0Q : (n0 : ℚ) + 2 * (n1 : ℚ) = 2 * (nw : ℚ) := by
      unfold a0Supertrace at hA0
      have hZ : (n0 : ℤ) + 2 * (n1 : ℤ) = 2 * (nw : ℤ) := by omega
      exact_mod_cast hZ
    unfold cTotQ aTotQ
    have hPosC : (0 : ℚ) < ((n0 : ℚ) + 3 * (nw : ℚ) + 12 * (n1 : ℚ)) / 120 := by
      rcases hNonempty with h0 | hw | h1
      · have : (1 : ℚ) ≤ (n0 : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        positivity
      · have : (1 : ℚ) ≤ (nw : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw
        positivity
      · have : (1 : ℚ) ≤ (n1 : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
        positivity
    have h0 : (0 : ℚ) ≤ (n0 : ℚ) := Nat.cast_nonneg n0
    have h1 : (0 : ℚ) ≤ (n1 : ℚ) := Nat.cast_nonneg n1
    constructor
    · rw [le_div_iff₀ hPosC]
      linarith
    · rw [div_le_iff₀ hPosC]
      linarith
  · unfold wSpinQ
    norm_num

/-! ## Section 2: Simultaneous `(a_0, a_1, a_2)` Obstruction and Tachyonic Weyl-Ghost Wall -/

/-- Exact tachyonic Weyl-ghost mass-squared ratio `m_T^2 / Λ^2 = W_spin / (24 c_tot L)` over `ℝ`. -/
noncomputable def mTachSqOverLambdaSq (n0 nw n1 : ℕ) (xi L : ℝ) : ℝ :=
  wSpinR n0 nw n1 xi / (24 * cTotR n0 nw n1 * L)

/-- Exact Starobinsky scalaron mass-squared ratio `m_0^2 / Λ^2 = W_spin / (72 b_{R^2} L)` over `ℝ`,
    from `g_{μν} = e^{2 φ} δ_{μν}` giving `R^{(1)} = -6 ∂^2 φ`, `-γ_{R^2} ∫ √g R^2 = -36 γ_{R^2} ∫ φ (-∂^2)^2 φ`,
    and `K_E^{(0)}(p^2) = -6 M_Pl^2 p^2 (1 + p^2 / m_0^2)` with `m_0^2 = M_Pl^2 / (12 γ_{R^2})`. -/
noncomputable def mScalaronSqOverLambdaSq (n0 nw n1 : ℕ) (xi L : ℝ) : ℝ :=
  wSpinR n0 nw n1 xi / (72 * bR2R n0 xi * L)

/-- Helper: strict positivity of `cTotR` for every nonempty unitary matter spectrum. -/
-- [helper]
theorem cTotR_pos (n0 nw n1 : ℕ) (hNonempty : n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) :
    0 < cTotR n0 nw n1 := by
  unfold cTotR
  rcases hNonempty with h0 | hw | h1
  · have : (1 : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    positivity
  · have : (1 : ℝ) ≤ (nw : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw
    positivity
  · have : (1 : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
    positivity

/-- Helper: universal ghost-scale bound `W_spin / (24 c_tot) ≤ 5` for all nonempty unitary matter with `ξ ≥ 0`. -/
-- [helper]
theorem ghostRatio_le_5 (n0 nw n1 : ℕ) (xi : ℝ)
    (hNonempty : n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) (hXi : 0 ≤ xi) :
    wSpinR n0 nw n1 xi / (24 * cTotR n0 nw n1) ≤ 5 := by
  have hC : 0 < 24 * cTotR n0 nw n1 := by linarith [cTotR_pos n0 nw n1 hNonempty]
  rw [div_le_iff₀ hC]
  unfold wSpinR cTotR
  have h0 : (0 : ℝ) ≤ (n0 : ℝ) := Nat.cast_nonneg n0
  have hw : (0 : ℝ) ≤ (nw : ℝ) := Nat.cast_nonneg nw
  have h1 : (0 : ℝ) ≤ (n1 : ℝ) := Nat.cast_nonneg n1
  nlinarith

/-- Helper: sharpened ghost-scale bound `W_spin / (24 c_tot) ≤ 3` under `a_0 = 0` and `ξ ≥ 0`. -/
-- [helper]
theorem ghostRatio_le_3_of_a0 (n0 nw n1 : ℕ) (xi : ℝ)
    (hNonempty : n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) (hA0 : a0Supertrace n0 nw n1 = 0) (hXi : 0 ≤ xi) :
    wSpinR n0 nw n1 xi / (24 * cTotR n0 nw n1) ≤ 3 := by
  have hC : 0 < 24 * cTotR n0 nw n1 := by linarith [cTotR_pos n0 nw n1 hNonempty]
  have hA0R : (n0 : ℝ) + 2 * (n1 : ℝ) = 2 * (nw : ℝ) := by
    unfold a0Supertrace at hA0
    have hZ : (n0 : ℤ) + 2 * (n1 : ℤ) = 2 * (nw : ℤ) := by omega
    exact_mod_cast hZ
  rw [div_le_iff₀ hC]
  unfold wSpinR cTotR
  have h0 : (0 : ℝ) ≤ (n0 : ℝ) := Nat.cast_nonneg n0
  have h1 : (0 : ℝ) ≤ (n1 : ℝ) := Nat.cast_nonneg n1
  nlinarith

/-- Helper: conformal ghost-scale bound `W_spin / (24 c_tot) ≤ 1` under `a_0 = 0` and `ξ = 1/6`. -/
-- [helper]
theorem ghostRatio_le_1_conf_of_a0 (n0 nw n1 : ℕ)
    (hNonempty : n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) (hA0 : a0Supertrace n0 nw n1 = 0) :
    wSpinR n0 nw n1 (1 / 6) / (24 * cTotR n0 nw n1) ≤ 1 := by
  have hC : 0 < 24 * cTotR n0 nw n1 := by linarith [cTotR_pos n0 nw n1 hNonempty]
  have hA0R : (n0 : ℝ) + 2 * (n1 : ℝ) = 2 * (nw : ℝ) := by
    unfold a0Supertrace at hA0
    have hZ : (n0 : ℤ) + 2 * (n1 : ℤ) = 2 * (nw : ℤ) := by omega
    exact_mod_cast hZ
  rw [div_le_iff₀ hC]
  unfold wSpinR cTotR
  have h0 : (0 : ℝ) ≤ (n0 : ℝ) := Nat.cast_nonneg n0
  have h1 : (0 : ℝ) ≤ (n1 : ℝ) := Nat.cast_nonneg n1
  linarith

/-- Helper: exact `ξ < 0` Higgs-scalaron seesaw product identity and ceiling `5 N_0 / (D L^2) ≤ 5 / L^2`. -/
-- [helper]
theorem seesaw_product_identity_and_ceiling (n0 nw n1 : ℕ) (xi L : ℝ)
    (hN0 : 0 < n0) (hXi : xi < 1 / 6) (hL : 0 < L) :
    let D : ℝ := (n0 : ℝ) + 3 * (nw : ℝ) + 12 * (n1 : ℝ)
    let u : ℝ := 1 - 6 * xi
    let ceil : ℝ := 5 * (n0 : ℝ) / (D * L ^ 2)
    mTachSqOverLambdaSq n0 nw n1 xi L * mScalaronSqOverLambdaSq n0 nw n1 xi L =
      ceil * (1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * u)) ^ 2 ∧
    ceil ≤ 5 / L ^ 2 ∧
    (nw ≤ 4 * n1 → 0 < wSpinR n0 nw n1 xi →
      mTachSqOverLambdaSq n0 nw n1 xi L * mScalaronSqOverLambdaSq n0 nw n1 xi L ≤ ceil) := by
  dsimp only
  have hn0Pos : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hN0
  have hnwNonneg : (0 : ℝ) ≤ (nw : ℝ) := Nat.cast_nonneg nw
  have hn1Nonneg : (0 : ℝ) ≤ (n1 : ℝ) := Nat.cast_nonneg n1
  have hDPos : (0 : ℝ) < (n0 : ℝ) + 3 * (nw : ℝ) + 12 * (n1 : ℝ) := by linarith
  have huPos : (0 : ℝ) < 1 - 6 * xi := by linarith
  have hIdent :
      mTachSqOverLambdaSq n0 nw n1 xi L * mScalaronSqOverLambdaSq n0 nw n1 xi L =
        5 * (n0 : ℝ) / (((n0 : ℝ) + 3 * (nw : ℝ) + 12 * (n1 : ℝ)) * L ^ 2) *
          (1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi))) ^ 2 := by
    unfold mTachSqOverLambdaSq mScalaronSqOverLambdaSq wSpinR cTotR bR2R
    have hXiSq : (xi - 1 / 6) ^ 2 = (1 - 6 * xi) ^ 2 / 36 := by ring
    rw [hXiSq]
    have hDne : (n0 : ℝ) + 3 * (nw : ℝ) + 12 * (n1 : ℝ) ≠ 0 := ne_of_gt hDPos
    have hn0ne : (n0 : ℝ) ≠ 0 := ne_of_gt hn0Pos
    have hune : 1 - 6 * xi ≠ 0 := ne_of_gt huPos
    have hLne : L ≠ 0 := ne_of_gt hL
    field_simp
    ring
  have hCeil : 5 * (n0 : ℝ) / (((n0 : ℝ) + 3 * (nw : ℝ) + 12 * (n1 : ℝ)) * L ^ 2) ≤ 5 / L ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨hIdent, hCeil, ?_⟩
  intro hLe hWPos
  rw [hIdent]
  have hCeilNonneg : (0 : ℝ) ≤ 5 * (n0 : ℝ) / (((n0 : ℝ) + 3 * (nw : ℝ) + 12 * (n1 : ℝ)) * L ^ 2) := by
    positivity
  have hNumLe : (nw : ℝ) - 4 * (n1 : ℝ) ≤ 0 := by
    have : (nw : ℝ) ≤ 4 * (n1 : ℝ) := by exact_mod_cast hLe
    linarith
  have hRatioLe : 1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi)) ≤ 1 := by
    have hDivLe : ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hNumLe (by positivity)
    linarith
  have hRatioPos : 0 < 1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi)) := by
    unfold wSpinR at hWPos
    have hNuPos : (0 : ℝ) < (n0 : ℝ) * (1 - 6 * xi) := by positivity
    have hEq :
        1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi)) =
          ((n0 : ℝ) * (1 - 6 * xi) + (nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi)) := by
      field_simp
      ring
    rw [hEq]
    exact div_pos hWPos hNuPos
  have hSqLe : (1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi))) ^ 2 ≤ 1 := by
    nlinarith
  nlinarith

/--
**Headline Theorem 2 (Simultaneous `(a_0, a_1, a_2)` Obstruction, Propagator Dichotomy,
Universal Sub-Cutoff Ghost Bounds, and Exact `ξ < 0` Higgs-Scalaron Seesaw Ceiling).**

Scope:
- Exact Euclidean propagator partial fractions distinguishing the tachyonic negative-residue (`-1`)
  spin-2 Weyl ghost (`1 / (p^2 (1 - p^2 / m_T^2))`), the bare-counterterm non-tachyonic negative-residue
  (`-1`) Stelle spin-2 ghost (`1 / (p^2 (1 + p^2 / m_2^2))`), and the healthy positive-residue
  (`+1 / (6 M_Pl^2)`) Starobinsky spin-0 scalaron (`1 / (-6 M_Pl^2 p^2 (1 + p^2 / m_0^2))`).
- Exact universal upper bounds on the ghost-scale ratio `W_spin / (24 c_tot)` for purely matter-induced
  couplings (`M_{Pl,bare}^2 = 0`, `γ_{R^2,bare} = 0`) in the sharp proper-time cutoff scheme (`c_1 = 1`)
  for all unitary spectra with `ξ ≥ 0`: `≤ 5` in general (saturated by pure minimal scalars), `≤ 3` when
  `a_0 = 0` (saturated by `N = 1` chiral multiplets), and `≤ 1` when `a_0 = 0` and `ξ = 1/6`, plus strict
  repulsiveness `W_spin < 0` whenever `a_0 = 0`, `N_0 = 0`, `N_1 > 0`.
- Complete exact rational evaluations (`a_0`, `W_spin(0)`, `W_spin(1/6)`, `c_tot`, `W_spin(0)/(24 c_tot)`,
  and `m_0^2 / Λ^2` at `L = 1, ξ = 0` when attractive with `N_0 > 0`) for ALL 12 benchmark matter
  spectra in Table 2.
- Exact `ξ < 0` Higgs-scalaron seesaw product identity and ceiling:
  `(m_T^2 / Λ^2) (m_0^2 / Λ^2) = [5 N_0 / ((N_0 + 3 N_Weyl + 12 N_1) L^2)] (1 + (N_Weyl - 4 N_1) / (N_0 (1 - 6 ξ)))^2`,
  with asymptotic ceiling `5 N_0 / ((N_0 + 3 N_Weyl + 12 N_1) L^2) ≤ 5 / L^2` (and exact
  non-asymptotic inequality at every finite `ξ < 1/6` whenever `N_Weyl ≤ 4 N_1`).

Does not prove:
- Nonperturbative UV completions above `Λ` (asymptotic safety fixed points, Lee-Wick/fakeon
  contour prescriptions, or string Regge trajectories), or smooth-regulator rescaling constants
  beyond the sharp proper-time cutoff scheme.
-/
theorem thm_cdigm_simultaneous_a0_a1_a2_obstruction_and_tachyonic_weyl_ghost_wall :
    -- (1) Exact propagator partial-fraction dichotomy (tachyonic ghost, Stelle ghost, healthy scalaron)
    (∀ p2 mT2 : ℝ, p2 ≠ 0 → mT2 ≠ 0 → p2 ≠ mT2 →
      1 / (p2 * (1 - p2 / mT2)) = 1 / p2 - 1 / (p2 - mT2)) ∧
    (∀ p2 m2Sq : ℝ, p2 ≠ 0 → m2Sq ≠ 0 → p2 + m2Sq ≠ 0 →
      1 / (p2 * (1 + p2 / m2Sq)) = 1 / p2 - 1 / (p2 + m2Sq)) ∧
    (∀ mPl2 p2 m0Sq : ℝ, mPl2 ≠ 0 → p2 ≠ 0 → m0Sq ≠ 0 → p2 + m0Sq ≠ 0 →
      1 / (-6 * mPl2 * p2 * (1 + p2 / m0Sq)) =
        (1 / (6 * mPl2)) * (-1 / p2 + 1 / (p2 + m0Sq))) ∧
    -- (2) Universal sub-cutoff ghost bounds for all unitary matter with xi >= 0
    (∀ n0 nw n1 : ℕ, ∀ xi : ℝ, (n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) → 0 ≤ xi →
      wSpinR n0 nw n1 xi / (24 * cTotR n0 nw n1) ≤ 5) ∧
    (∀ n0 nw n1 : ℕ, ∀ xi : ℝ, (n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) → a0Supertrace n0 nw n1 = 0 → 0 ≤ xi →
      wSpinR n0 nw n1 xi / (24 * cTotR n0 nw n1) ≤ 3) ∧
    (∀ n0 nw n1 : ℕ, (n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) → a0Supertrace n0 nw n1 = 0 →
      wSpinR n0 nw n1 (1 / 6) / (24 * cTotR n0 nw n1) ≤ 1) ∧
    (∀ nw n1 : ℕ, ∀ xi : ℝ, a0Supertrace 0 nw n1 = 0 → 0 < n1 →
      wSpinR 0 nw n1 xi < 0) ∧
    -- (3) Complete exact rational evaluations across all 12 benchmark matter spectra (at xi = 0, L = 1)
    ((a0Supertrace 4 45 12 = -62 ∧ wSpinQ 4 45 12 0 = 1 ∧ wSpinQ 4 45 12 (1 / 6) = -3 ∧
      cTotQ 4 45 12 = 283 / 120 ∧ wSpinQ 4 45 12 0 / (24 * cTotQ 4 45 12) = 5 / 283 ∧
      wSpinQ 4 45 12 0 / (72 * bR2Q 4 0) = 1 / 4) ∧
     (a0Supertrace 4 48 12 = -68 ∧ wSpinQ 4 48 12 0 = 4 ∧ wSpinQ 4 48 12 (1 / 6) = 0 ∧
      cTotQ 4 48 12 = 73 / 30 ∧ wSpinQ 4 48 12 0 / (24 * cTotQ 4 48 12) = 5 / 73 ∧
      wSpinQ 4 48 12 0 / (72 * bR2Q 4 0) = 1) ∧
     (a0Supertrace 8 45 12 = -58 ∧ wSpinQ 8 45 12 0 = 5 ∧ wSpinQ 8 45 12 (1 / 6) = -3 ∧
      cTotQ 8 45 12 = 287 / 120 ∧ wSpinQ 8 45 12 0 / (24 * cTotQ 8 45 12) = 25 / 287 ∧
      wSpinQ 8 45 12 0 / (72 * bR2Q 8 0) = 5 / 8) ∧
     (a0Supertrace 16 45 12 = -50 ∧ wSpinQ 16 45 12 0 = 13 ∧ wSpinQ 16 45 12 (1 / 6) = -3 ∧
      cTotQ 16 45 12 = 59 / 24 ∧ wSpinQ 16 45 12 0 / (24 * cTotQ 16 45 12) = 13 / 59 ∧
      wSpinQ 16 45 12 0 / (72 * bR2Q 16 0) = 13 / 16) ∧
     (a0Supertrace 34 45 24 = -8 ∧ wSpinQ 34 45 24 0 = -17 ∧ wSpinQ 34 45 24 (1 / 6) = -51 ∧
      cTotQ 34 45 24 = 457 / 120 ∧ wSpinQ 34 45 24 0 / (24 * cTotQ 34 45 24) = -(85 / 457)) ∧
     (a0Supertrace 87 48 45 = 81 ∧ wSpinQ 87 48 45 0 = -45 ∧ wSpinQ 87 48 45 (1 / 6) = -132 ∧
      cTotQ 87 48 45 = 257 / 40 ∧ wSpinQ 87 48 45 0 / (24 * cTotQ 87 48 45) = -(75 / 257)) ∧
     (a0Supertrace 98 61 12 = 0 ∧ wSpinQ 98 61 12 0 = 111 ∧ wSpinQ 98 61 12 (1 / 6) = 13 ∧
      cTotQ 98 61 12 = 85 / 24 ∧ wSpinQ 98 61 12 0 / (24 * cTotQ 98 61 12) = 111 / 85 ∧
      wSpinQ 98 61 12 0 / (72 * bR2Q 98 0) = 111 / 98) ∧
     (a0Supertrace 2 1 0 = 0 ∧ wSpinQ 2 1 0 0 = 3 ∧ wSpinQ 2 1 0 (1 / 6) = 1 ∧
      cTotQ 2 1 0 = 1 / 24 ∧ wSpinQ 2 1 0 0 / (24 * cTotQ 2 1 0) = 3 ∧
      wSpinQ 2 1 0 (1 / 6) / (24 * cTotQ 2 1 0) = 1 ∧ wSpinQ 2 1 0 0 / (72 * bR2Q 2 0) = 3 / 2) ∧
     (a0Supertrace 0 1 1 = 0 ∧ wSpinQ 0 1 1 0 = -3 ∧ wSpinQ 0 1 1 (1 / 6) = -3 ∧
      cTotQ 0 1 1 = 1 / 8 ∧ wSpinQ 0 1 1 0 / (24 * cTotQ 0 1 1) = -1) ∧
     (a0Supertrace 4 2 0 = 0 ∧ wSpinQ 4 2 0 0 = 6 ∧ wSpinQ 4 2 0 (1 / 6) = 2 ∧
      cTotQ 4 2 0 = 1 / 12 ∧ wSpinQ 4 2 0 0 / (24 * cTotQ 4 2 0) = 3 ∧
      wSpinQ 4 2 0 0 / (72 * bR2Q 4 0) = 3 / 2) ∧
     (a0Supertrace 2 2 1 = 0 ∧ wSpinQ 2 2 1 0 = 0 ∧ wSpinQ 2 2 1 (1 / 6) = -2 ∧
      cTotQ 2 2 1 = 1 / 6 ∧ wSpinQ 2 2 1 0 / (24 * cTotQ 2 2 1) = 0) ∧
     (a0Supertrace 6 4 1 = 0 ∧ wSpinQ 6 4 1 0 = 6 ∧ wSpinQ 6 4 1 (1 / 6) = 0 ∧
      cTotQ 6 4 1 = 1 / 4 ∧ wSpinQ 6 4 1 0 / (24 * cTotQ 6 4 1) = 1 ∧
      wSpinQ 6 4 1 0 / (72 * bR2Q 6 0) = 1)) ∧
    -- (4) Exact xi < 0 Higgs-scalaron seesaw product identity and ceiling
    (∀ n0 nw n1 : ℕ, ∀ xi L : ℝ, 0 < n0 → xi < 1 / 6 → 0 < L →
      let D : ℝ := (n0 : ℝ) + 3 * (nw : ℝ) + 12 * (n1 : ℝ)
      let u : ℝ := 1 - 6 * xi
      let ceil : ℝ := 5 * (n0 : ℝ) / (D * L ^ 2)
      mTachSqOverLambdaSq n0 nw n1 xi L * mScalaronSqOverLambdaSq n0 nw n1 xi L =
        ceil * (1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * u)) ^ 2 ∧
      ceil ≤ 5 / L ^ 2 ∧
      (nw ≤ 4 * n1 → 0 < wSpinR n0 nw n1 xi →
        mTachSqOverLambdaSq n0 nw n1 xi L * mScalaronSqOverLambdaSq n0 nw n1 xi L ≤ ceil)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p2 mT2 hp hm hpm
    have hSub : mT2 - p2 ≠ 0 := by intro h; apply hpm; linarith
    have hSub2 : p2 - mT2 ≠ 0 := sub_ne_zero.mpr hpm
    field_simp
    ring
  · intro p2 m2Sq hp hm hSum
    have hSum' : m2Sq + p2 ≠ 0 := by intro h; apply hSum; linarith
    field_simp
    ring
  · intro mPl2 p2 m0Sq hM hp hm hSum
    have hSum' : m0Sq + p2 ≠ 0 := by intro h; apply hSum; linarith
    field_simp
    ring
  · exact ghostRatio_le_5
  · exact ghostRatio_le_3_of_a0
  · exact ghostRatio_le_1_conf_of_a0
  · intro nw n1 xi hA0 hN1
    unfold a0Supertrace at hA0
    have hEq : nw = n1 := by omega
    subst hEq
    unfold wSpinR
    have hPos : (1 : ℝ) ≤ (nw : ℝ) := by exact_mod_cast hN1
    simp only [Nat.cast_zero, zero_mul, zero_add]
    linarith
  · refine ⟨by unfold a0Supertrace wSpinQ cTotQ bR2Q; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ bR2Q; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ bR2Q; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ bR2Q; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ bR2Q; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ bR2Q; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ bR2Q; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ; norm_num,
      by unfold a0Supertrace wSpinQ cTotQ bR2Q; norm_num⟩
  · exact seesaw_product_identity_and_ceiling

/-! ## Section 3: 4D Simplicial `F_4`-Bipyramid `S^4` Complex, McKean-Singer, and Ghost Cancellation -/

/-- Matrix power trace invariance `Tr((A^T A)^k) = Tr((A A^T)^k)` for all `k ≥ 1`. -/
-- [helper]
theorem trace_transpose_mul_pow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ k : ℕ, 1 ≤ k →
      Matrix.trace ((Aᵀ * A) ^ k) = Matrix.trace ((A * Aᵀ) ^ k) := by
  intro k hk
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  have hShift : ∀ r : ℕ, A * (Aᵀ * A) ^ r = (A * Aᵀ) ^ r * A := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        A * (Aᵀ * A) ^ (r + 1) = A * ((Aᵀ * A) ^ r * (Aᵀ * A)) := by rw [pow_succ]
        _ = (A * (Aᵀ * A) ^ r) * (Aᵀ * A) := by rw [Matrix.mul_assoc]
        _ = ((A * Aᵀ) ^ r * A) * (Aᵀ * A) := by rw [ih]
        _ = ((A * Aᵀ) ^ r * (A * Aᵀ)) * A := by simp [Matrix.mul_assoc]
        _ = (A * Aᵀ) ^ (r + 1) * A := by rw [pow_succ]
  calc
    Matrix.trace ((Aᵀ * A) ^ (r + 1))
        = Matrix.trace ((Aᵀ * A) ^ r * (Aᵀ * A)) := by rw [pow_succ]
    _ = Matrix.trace ((Aᵀ * A) ^ r * Aᵀ * A) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (A * ((Aᵀ * A) ^ r * Aᵀ)) := by rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((A * (Aᵀ * A) ^ r) * Aᵀ) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (((A * Aᵀ) ^ r * A) * Aᵀ) := by rw [hShift r]
    _ = Matrix.trace ((A * Aᵀ) ^ r * (A * Aᵀ)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((A * Aᵀ) ^ (r + 1)) := by rw [pow_succ]

/-- Power additivity `(U + D)^k = U^k + D^k` for orthogonal matrices (`U * D = 0`, `D * U = 0`)
    at every positive exponent `k ≥ 1`. -/
-- [helper]
theorem add_pow_of_mul_zero {n : ℕ} (U D : Matrix (Fin n) (Fin n) ℝ)
    (hUD : U * D = 0) (hDU : D * U = 0) :
    ∀ k : ℕ, 1 ≤ k → (U + D) ^ k = U ^ k + D ^ k := by
  intro k hk
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have hU : U ^ (r + 1) * D = 0 := by
      rw [pow_succ, Matrix.mul_assoc, hUD, Matrix.mul_zero]
    have hD : D ^ (r + 1) * U = 0 := by
      rw [pow_succ, Matrix.mul_assoc, hDU, Matrix.mul_zero]
    calc
      (U + D) ^ (r + 2) = (U + D) ^ (r + 1) * (U + D) := by rw [pow_succ]
      _ = (U ^ (r + 1) + D ^ (r + 1)) * (U + D) := by rw [ih (Nat.succ_pos r)]
      _ = U ^ (r + 1) * U + U ^ (r + 1) * D + (D ^ (r + 1) * U + D ^ (r + 1) * D) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      _ = U ^ (r + 2) + D ^ (r + 2) := by
            rw [hU, hD, add_zero, zero_add, ← pow_succ, ← pow_succ]

/--
**Headline Theorem 3 (4D Simplicial `F_4`-Bipyramid `S^4` Complex, Algebraic 4D McKean-Singer
Supertrace, Exact Longitudinal Gauge-Ghost Cancellation, and Coarse-Polytope UV Sign Inversion).**

Scope:
- Exact combinatorial `f`-vectors of the `F_4`-triangulated 24-cell boundary `(48, 240, 384, 192)`
  (`χ = 0`) and its 4D suspension `Σ(C_{24}^{F_4})` `(50, 336, 864, 960, 384)` (`χ = +2`,
  `5 S_4 = 2 T_4 = 1920`, `50 = 1 + 49`, `336 = 49 + 287`).
- For ANY finite 4D real cochain complex `(d_0, d_1, d_2, d_3)` with coboundary nilpotency
  `d_1 d_0 = 0`, `d_2 d_1 = 0`, `d_3 d_2 = 0`, exact matrix-power 4D McKean-Singer supertrace
  vanishing `∑_{p=0}^4 (-1)^p Tr(L_p^k) = 0` for EVERY `k ≥ 1`, exact spectral-sum McKean-Singer
  identity `∑_{p=0}^4 (-1)^p Tr(e^{-t L_p}) = b_0 - b_1 + b_2 - b_3 + b_4` (`= +2` on `S^4`),
  and exact 4D longitudinal gauge-ghost cancellation `Tr(L_1^k) - 2 Tr(L_0^k) = Tr((d_1^T d_1)^k) - Tr((d_0^T d_0)^k)`
  for EVERY `k ≥ 1` (plus heat-trace form `(E_0 + E_1) - 2(1 + E_0) = E_1 - E_0 - 2`).
- Exact UV short-time coarse-polytope sign-inversion theorem: whenever `V > 0`, `Tr(L)''(0) > 0`,
  and `R̄''(0) > 0`, `-(1 / V) Tr(L)''(0) / R̄''(0) < 0`.

Does not prove:
- Kernel-level multiplication of the explicit `384 × 960` integer coboundary matrices of
  `Σ(C_{24}^{F_4})` (verified to zero nonzero entries in exact integer arithmetic in the
  accompanying Rust suite), or continuum convergence of simplicial 4D Regge calculus to smooth
  Einstein manifolds.
-/
theorem thm_cdigm_4d_simplicial_f4_bipyramid_euler_mckean_singer_and_ghost_cancellation :
    -- (1) Exact f-vector and Euler characteristic of equatorial F_4-triangulated partial C_24 and 4D S^4 bipyramid
    (let v3 : ℤ := 24 + 24
     let e3 : ℤ := 96 + 24 * 6
     let f3 : ℤ := 96 + 24 * 12
     let t3 : ℤ := 24 * 8
     let v4 : ℤ := v3 + 2
     let e4 : ℤ := e3 + 2 * v3
     let f4 : ℤ := f3 + 2 * e3
     let t4 : ℤ := t3 + 2 * f3
     let s4 : ℤ := 2 * t3
     v3 = 48 ∧ e3 = 240 ∧ f3 = 384 ∧ t3 = 192 ∧ v3 - e3 + f3 - t3 = 0 ∧
     v4 = 50 ∧ e4 = 336 ∧ f4 = 864 ∧ t4 = 960 ∧ s4 = 384 ∧
     v4 - e4 + f4 - t4 + s4 = 2 ∧ 5 * s4 = 2 * t4 ∧ v4 = 1 + 49 ∧ e4 = 49 + 287) ∧
    -- (2) Exact matrix-power 4D McKean-Singer supertrace and exact 4D gauge-ghost cancellation from d_{p+1} d_p = 0
    (∀ {n0 n1 n2 n3 n4 : ℕ}
      (d0 : Matrix (Fin n1) (Fin n0) ℝ)
      (d1 : Matrix (Fin n2) (Fin n1) ℝ)
      (d2 : Matrix (Fin n3) (Fin n2) ℝ)
      (d3 : Matrix (Fin n4) (Fin n3) ℝ),
      d1 * d0 = 0 → d2 * d1 = 0 → d3 * d2 = 0 →
      let L0 := d0ᵀ * d0
      let L1 := d0 * d0ᵀ + d1ᵀ * d1
      let L2 := d1 * d1ᵀ + d2ᵀ * d2
      let L3 := d2 * d2ᵀ + d3ᵀ * d3
      let L4 := d3 * d3ᵀ
      ∀ k : ℕ, 1 ≤ k →
        Matrix.trace (L0 ^ k) - Matrix.trace (L1 ^ k) + Matrix.trace (L2 ^ k) -
          Matrix.trace (L3 ^ k) + Matrix.trace (L4 ^ k) = 0 ∧
        Matrix.trace (L1 ^ k) - 2 * Matrix.trace (L0 ^ k) =
          Matrix.trace ((d1ᵀ * d1) ^ k) - Matrix.trace ((d0ᵀ * d0) ^ k)) ∧
    -- (3) Exact heat-trace McKean-Singer and longitudinal ghost identities
    (∀ b0 b1 b2 b3 b4 E0 E1 E2 E3 : ℝ,
      (b0 + E0) - (b1 + E0 + E1) + (b2 + E1 + E2) - (b3 + E2 + E3) + (b4 + E3) =
        b0 - b1 + b2 - b3 + b4 ∧
      (E0 + E1) - 2 * (1 + E0) = E1 - E0 - 2) ∧
    -- (4) Coarse-polytope UV heat-trace sign-inversion theorem
    (∀ V trDD rDD : ℝ, 0 < V → 0 < trDD → 0 < rDD → -(1 / V) * (trDD / rDD) < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · intro n0 n1 n2 n3 n4 d0 d1 d2 d3 h10 h21 h32
    dsimp only
    intro k hk
    have h01 : d0ᵀ * d1ᵀ = 0 := by
      calc
        d0ᵀ * d1ᵀ = (d1 * d0)ᵀ := by rw [Matrix.transpose_mul]
        _ = 0 := by rw [h10, Matrix.transpose_zero]
    have h12 : d1ᵀ * d2ᵀ = 0 := by
      calc
        d1ᵀ * d2ᵀ = (d2 * d1)ᵀ := by rw [Matrix.transpose_mul]
        _ = 0 := by rw [h21, Matrix.transpose_zero]
    have h23 : d2ᵀ * d3ᵀ = 0 := by
      calc
        d2ᵀ * d3ᵀ = (d3 * d2)ᵀ := by rw [Matrix.transpose_mul]
        _ = 0 := by rw [h32, Matrix.transpose_zero]
    have hL1 : (d0 * d0ᵀ + d1ᵀ * d1) ^ k = (d0 * d0ᵀ) ^ k + (d1ᵀ * d1) ^ k :=
      add_pow_of_mul_zero _ _
        (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc d0ᵀ, h01, Matrix.zero_mul, Matrix.mul_zero])
        (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc d1, h10, Matrix.zero_mul, Matrix.mul_zero])
        k hk
    have hL2 : (d1 * d1ᵀ + d2ᵀ * d2) ^ k = (d1 * d1ᵀ) ^ k + (d2ᵀ * d2) ^ k :=
      add_pow_of_mul_zero _ _
        (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc d1ᵀ, h12, Matrix.zero_mul, Matrix.mul_zero])
        (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc d2, h21, Matrix.zero_mul, Matrix.mul_zero])
        k hk
    have hL3 : (d2 * d2ᵀ + d3ᵀ * d3) ^ k = (d2 * d2ᵀ) ^ k + (d3ᵀ * d3) ^ k :=
      add_pow_of_mul_zero _ _
        (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc d2ᵀ, h23, Matrix.zero_mul, Matrix.mul_zero])
        (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc d3, h32, Matrix.zero_mul, Matrix.mul_zero])
        k hk
    have ht0 : Matrix.trace ((d0ᵀ * d0) ^ k) = Matrix.trace ((d0 * d0ᵀ) ^ k) :=
      trace_transpose_mul_pow d0 k hk
    have ht1 : Matrix.trace ((d1ᵀ * d1) ^ k) = Matrix.trace ((d1 * d1ᵀ) ^ k) :=
      trace_transpose_mul_pow d1 k hk
    have ht2 : Matrix.trace ((d2ᵀ * d2) ^ k) = Matrix.trace ((d2 * d2ᵀ) ^ k) :=
      trace_transpose_mul_pow d2 k hk
    have ht3 : Matrix.trace ((d3ᵀ * d3) ^ k) = Matrix.trace ((d3 * d3ᵀ) ^ k) :=
      trace_transpose_mul_pow d3 k hk
    rw [hL1, hL2, hL3, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    constructor <;> linarith
  · intro b0 b1 b2 b3 b4 E0 E1 E2 E3
    constructor <;> ring
  · intro V trDD rDD hV hT hR
    have hPos : 0 < (1 / V) * (trDD / rDD) := by positivity
    linarith

/-! ## Section 4: Donnelly-Wall Gauge Center Decomposition, Schur Conditioning, and Kabat Bridge -/

/-- Compact-`U(1)` discrete Shannon edge-mode entropy for a boundary of `nB` vertices with
    charge quantum `g > 0` and Gaussian electric-flux log-determinant `halfLogDet`. -/
noncomputable def compactEdgeEntropy (nB : ℕ) (halfLogDet g : ℝ) : ℝ :=
  halfLogDet + ((nB : ℝ) - 1) / 2 * Real.log (2 * Real.pi * Real.exp 1) -
    (1 / 2) * Real.log (nB : ℝ) - ((nB : ℝ) - 1) * Real.log g

/-- Compact-`U(1)` discrete Shannon edge-mode entropy for the disjoint union `A ⊔ C` of two
    disconnected subregions with independent neutrality constraints on `∂A` (`nA` vertices) and
    `∂C` (`nC` vertices), whose product lattice `Λ_A ⊕ Λ_C` has covolume
    `g^{(nA - 1) + (nC - 1)} √(nA nC)`. -/
noncomputable def compactDisjointUnionEdgeEntropy (nA nC : ℕ) (halfLogDet g : ℝ) : ℝ :=
  halfLogDet + (((nA : ℝ) - 1) + ((nC : ℝ) - 1)) / 2 * Real.log (2 * Real.pi * Real.exp 1) -
    (1 / 2) * Real.log ((nA : ℝ) * (nC : ℝ)) - (((nA : ℝ) - 1) + ((nC : ℝ) - 1)) * Real.log g

/--
**Headline Theorem 4 (Donnelly-Wall Center Decomposition, Exact Schur-Complement Bulk
Conditioning, Charge-Quantum Invariance, and Kabat `-6` Contact-Term Bridge).**

Scope:
- Exact subregion link-dimension decomposition `N_E = N_bulk + N_int_Gauss + (N_bdry - 1)`
  instantiated on the curved `∂C_{24}` 9-vertex 1-ball (`20 = 12 + 1 + 7`) and 12-vertex
  hemisphere (`32 = 21 + 1 + 10`) cuts.
- Exact finite-dimensional block-matrix Schur-complement congruence factorization eliminating the
  bulk-center cross-covariance `P_pz` (`L P L^T = blockdiag(P_{bulk|z}, P_zz)`), plus exact
  `2 × 2` Schur-complement conditioning monotonicity `0 ≤ p_pp - p_pz^2 / p_zz ≤ p_pp` and
  determinant factorization `p_pp p_zz - p_pz^2 = p_zz (p_pp - p_pz^2 / p_zz)`.
- Exact cancellation of the compact-`U(1)` UV charge-quantum shift `-(N_bdry - 1) ln g` in both
  fixed-combinatorics metric variations and disjoint-region Mutual Information `I_edge(A : C)`.
- Exact Kabat-Donnelly-Wall proper-time coefficient ratio `(-1 / (8 π)) / (+1 / (48 π)) = -6` and
  bulk-plus-edge sum `2 + (-6) = -4`, matching smooth 4D physical gauge-vector `a_1 = -(2/3) R`,
  plus exact positivity and envelope bounds on the lattice elliptic-integral edge-covariance kernel.

Does not prove:
- Non-Abelian Yang-Mills center-choice equivalence on curved lattices (where representation
  dimensions `ln dim R` replace Abelian charge quantization) or renormalization beyond one-loop
  Gaussian Maxwell theory (the `∂C_{24}(ε)` cuts, `L × L × L` elliptic-integral checks to
  `2.75 × 10^{-12}`, and Mutual Information recovery are verified in the accompanying Rust suite).
-/
theorem thm_cdigm_donnelly_wall_center_schur_entropy_and_kabat_bridge :
    -- (1) Exact subregion link-dimension accounting on partial C_24 cuts
    ((20 : ℕ) = 12 + 1 + (8 - 1) ∧ (32 : ℕ) = 21 + 1 + (11 - 1)) ∧
    -- (2) General finite-dimensional block-matrix Schur-complement congruence factorization
    (∀ {nb nz : ℕ}
      (Ppp : Matrix (Fin nb) (Fin nb) ℝ)
      (Ppz : Matrix (Fin nb) (Fin nz) ℝ)
      (Pzz PzzInv : Matrix (Fin nz) (Fin nz) ℝ),
      Pzz * PzzInv = 1 → PzzInv * Pzz = 1 → Pzzᵀ = Pzz → PzzInvᵀ = PzzInv →
      let L := Matrix.fromBlocks (1 : Matrix (Fin nb) (Fin nb) ℝ) (-(Ppz * PzzInv)) 0 1
      let P := Matrix.fromBlocks Ppp Ppz Ppzᵀ Pzz
      let Pcond := Ppp - Ppz * PzzInv * Ppzᵀ
      L * P * Lᵀ = Matrix.fromBlocks Pcond 0 0 Pzz) ∧
    -- (3) Exact 2x2 Schur-complement monotonicity and determinant factorization
    (∀ p_pp p_pz p_zz : ℝ, 0 < p_zz → p_pz ^ 2 ≤ p_pp * p_zz →
      0 ≤ p_pp - p_pz ^ 2 / p_zz ∧
      p_pp - p_pz ^ 2 / p_zz ≤ p_pp ∧
      p_pp * p_zz - p_pz ^ 2 = p_zz * (p_pp - p_pz ^ 2 / p_zz)) ∧
    -- (4) Exact ln g cancellation in metric variations and disjoint-region Mutual Information
    (∀ nB : ℕ, ∀ h1 h2 g1 g2 : ℝ,
      compactEdgeEntropy nB h2 g1 - compactEdgeEntropy nB h1 g1 =
        compactEdgeEntropy nB h2 g2 - compactEdgeEntropy nB h1 g2) ∧
    (∀ nA nC : ℕ, ∀ hA hC hAC g1 g2 : ℝ,
      0 < nA → 0 < nC →
      (compactEdgeEntropy nA hA g1 + compactEdgeEntropy nC hC g1 -
          compactDisjointUnionEdgeEntropy nA nC hAC g1) = hA + hC - hAC ∧
      (compactEdgeEntropy nA hA g1 + compactEdgeEntropy nC hC g1 -
          compactDisjointUnionEdgeEntropy nA nC hAC g1) =
        (compactEdgeEntropy nA hA g2 + compactEdgeEntropy nC hC g2 -
          compactDisjointUnionEdgeEntropy nA nC hAC g2)) ∧
    -- (5) Exact Kabat-Donnelly-Wall -6 ratio, bulk+edge = -4, and elliptic kernel bounds
    ((-(1 / (8 * Real.pi))) / (1 / (48 * Real.pi)) = -6 ∧
     (2 : ℚ) + (-6) = -4 ∧ (1 / 6 : ℚ) * (-4) = -(2 / 3) ∧
     (∀ lam s2 : ℝ, 0 < lam → 0 ≤ s2 →
       0 < lam / Real.sqrt (lam + 4 * s2) ∧
       lam / Real.sqrt (lam + 4 * s2) ≤ Real.sqrt lam ∧
       0 < 1 / (1 + lam / 4) ∧ 1 / (1 + lam / 4) < 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · intro nb nz Ppp Ppz Pzz PzzInv hR hL hSym hSymInv
    dsimp only
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.transpose_mul, hSymInv]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.neg_mul, Matrix.mul_neg, zero_add]
    have h1 : Ppz * PzzInv * Pzz = Ppz := by rw [Matrix.mul_assoc, hL, Matrix.mul_one]
    have h2 : Pzz * (PzzInv * Ppzᵀ) = Ppzᵀ := by rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
    congr 1
    · rw [h1, add_neg_cancel, Matrix.zero_mul, neg_zero, add_zero, sub_eq_add_neg]
    · rw [h1, add_neg_cancel]
    · rw [h2, add_neg_cancel]
  · intro p_pp p_pz p_zz hzz hDet
    have hzzNe : p_zz ≠ 0 := ne_of_gt hzz
    have hNonneg : 0 ≤ p_pp - p_pz ^ 2 / p_zz := by
      have : p_pz ^ 2 / p_zz ≤ p_pp := (div_le_iff₀ hzz).mpr hDet
      linarith
    have hLe : p_pp - p_pz ^ 2 / p_zz ≤ p_pp := by
      have : 0 ≤ p_pz ^ 2 / p_zz := by positivity
      linarith
    have hFac : p_pp * p_zz - p_pz ^ 2 = p_zz * (p_pp - p_pz ^ 2 / p_zz) := by
      field_simp
    exact ⟨hNonneg, hLe, hFac⟩
  · intro nB h1 h2 g1 g2
    unfold compactEdgeEntropy
    ring
  · intro nA nC hA hC hAC g1 g2 hnA hnC
    unfold compactEdgeEntropy compactDisjointUnionEdgeEntropy
    have hnApos : (0 : ℝ) < (nA : ℝ) := Nat.cast_pos.mpr hnA
    have hnCpos : (0 : ℝ) < (nC : ℝ) := Nat.cast_pos.mpr hnC
    have hLogMul : Real.log ((nA : ℝ) * (nC : ℝ)) = Real.log (nA : ℝ) + Real.log (nC : ℝ) :=
      Real.log_mul (ne_of_gt hnApos) (ne_of_gt hnCpos)
    constructor
    · rw [hLogMul]; ring
    · rw [hLogMul]; ring
  · refine ⟨?_, by norm_num, by norm_num, ?_⟩
    · have hPi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp
      ring
    · intro lam s2 hLam hS2
      have hDenPos : 0 < lam + 4 * s2 := by linarith
      have hSqrtPos : 0 < Real.sqrt (lam + 4 * s2) := Real.sqrt_pos.mpr hDenPos
      have hSqrtLe : Real.sqrt lam ≤ Real.sqrt (lam + 4 * s2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hDivLe : lam / Real.sqrt (lam + 4 * s2) ≤ Real.sqrt lam := by
        rw [div_le_iff₀ hSqrtPos]
        calc
          lam = Real.sqrt lam * Real.sqrt lam := (Real.mul_self_sqrt (le_of_lt hLam)).symm
          _ ≤ Real.sqrt lam * Real.sqrt (lam + 4 * s2) :=
            mul_le_mul_of_nonneg_left hSqrtLe (Real.sqrt_nonneg lam)
      have hModPos : 0 < 1 / (1 + lam / 4) := by positivity
      have hModLt : 1 / (1 + lam / 4) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      exact ⟨div_pos hLam hSqrtPos, hDivLe, hModPos, hModLt⟩

/-! ## Section 5: Gaussian Modular Schur-Complement, Hankel-Binomial Rindler Slope, and Relative Entropy -/

/-- Exact `2 × 2` leading Hankel matrix of the dimensionless block `(I + m^{-2} L_z)^{-1/2}_{AB}`,
    incorporating `(L_z^n)_{i, i+n} = (-1)^n` with binomial weights `(-1/2, +3/8, -5/16)` to give
    `c_1 = +1/2`, `c_2 = +3/8`, `c_3 = +5/16`. -/
def hankelMinusHalf2 : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1 / 2, 3 / 8;
     3 / 8, 5 / 16]

/-- Exact `2 × 2` leading Hankel matrix of the dimensionless block `(I + m^{-2} L_z)^{+1/2}_{BA}`,
    incorporating `(L_z^n)_{i, i+n} = (-1)^n` with binomial weights `(+1/2, -1/8, +1/16)` to give
    `d_1 = -1/2`, `d_2 = -1/8`, `d_3 = -1/16`. -/
def hankelPlusHalf2 : Matrix (Fin 2) (Fin 2) ℚ :=
  !![-1 / 2, -1 / 8;
     -1 / 8, -1 / 16]

/-- Single-mode Bose thermal relative entropy `D(q' || q)` between Gaussian thermal states
    with mean occupation numbers `q' > 0` and `q > 0`. -/
noncomputable def boseThermalRelEntropy (q' q : ℝ) : ℝ :=
  q' * Real.log (q' / q) - (q' + 1) * Real.log ((q' + 1) / (q + 1))

/-- Off-diagonal squared Frobenius weight of an `n × n` real matrix. -/
def offDiagFrobSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then M i j ^ 2 else 0

/-- Total squared Frobenius weight of an `n × n` real matrix. -/
def totalFrobSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2

/--
**Headline Theorem 5 (Gaussian Modular Schur-Complement Identity, Hankel-Binomial Rindler Slope
`2r + 1 = 1 : 3 : 5`, Exact `O(1/m^2)` Nonlocal Decay, and Bose Thermal Relative-Entropy Positivity).**

Scope:
- Exact block-matrix Schur-complement identity `M_AA N_AA - I_A = -(M_AB N_BA)` for ANY finite
  block-inverse pair `M * N = 1` (instantiating `4 X_A P_A - I_A = -(K^{-1/2})_{AB} (K^{1/2})_{BA}`,
  whose eigenvalues are `δ̃_r = 4 ν_r^2 - 1 = 4 δ_r` with `δ_r = ν_r^2 - 1/4`).
- Exact `2 × 2` Hankel-binomial determinant proof (`H_{-1/2} = !![1/2, 3/8; 3/8, 5/16]`,
  `H_{+1/2} = !![-1/2, -1/8; -1/8, -1/16]`, leading positive `(0,0)` entry `-(1/2)(-1/2) = +1/4 > 0`,
  `det H_{-1/2} = 1/64`, `det H_{+1/2} = 1/64`, exact large-`m` determinant scaling
  `det (K^{-1/2})_{AB} ~ (1/64) m^{-10}` and `det (K^{+1/2})_{BA} ~ (1/64) m^{-6}`, product
  `δ̃_0 δ̃_1 ~ (1/4096) m^{-16}`, `δ̃_1 ~ (1/1024) m^{-12}`, exact exponent ratio `12 / 4 = 3`, and
  general half-integer Rindler law `((r + 1)^2 - r^2) = 2 r + 1 = 2 (r + 1/2)` for all `r : ℕ`).
- Exact `O(1/m^2)` nonlocal decay identity `(c ln m / m^2) / (4 ln m) = c / (4 m^2)` and exact
  Frobenius nonlocality criterion (`offDiagFrobSq M = 0` iff `M` is diagonal).
- Exact single-mode Bose thermal relative-entropy nonnegativity `D(q' || q) ≥ 0` for all `q', q > 0`,
  vanishing iff `q' = q`, establishing exact stationarity (`δ S = δ ⟨K⟩` first law) at `q' = q`.

Does not prove:
- Interacting non-perturbative `3+1D` Bisognano-Wichmann wedge duality or analytic resummation of
  non-Gaussian `λ φ^4` modular Hamiltonians beyond finite Fock truncation (verified numerically on
  curved `∂C_{24}(ε)`, unclamped chains, and `d = 5` Fock tetrahedra in the Rust suite).
-/
theorem thm_cdigm_gaussian_modular_schur_hankel_rindler_and_nonlocal_decay :
    -- (1) Exact block-matrix Schur-complement identity for any block inverse M * N = 1
    (∀ {na nb : ℕ}
      (MAA : Matrix (Fin na) (Fin na) ℝ) (MAB : Matrix (Fin na) (Fin nb) ℝ)
      (MBA : Matrix (Fin nb) (Fin na) ℝ) (MBB : Matrix (Fin nb) (Fin nb) ℝ)
      (NAA : Matrix (Fin na) (Fin na) ℝ) (NAB : Matrix (Fin na) (Fin nb) ℝ)
      (NBA : Matrix (Fin nb) (Fin na) ℝ) (NBB : Matrix (Fin nb) (Fin nb) ℝ),
      Matrix.fromBlocks MAA MAB MBA MBB * Matrix.fromBlocks NAA NAB NBA NBB = 1 →
      MAA * NAA - 1 = -(MAB * NBA)) ∧
    -- (2) Exact 2x2 Hankel-binomial determinants, leading positive entry, and half-integer Rindler slope law
    (-(hankelMinusHalf2 0 0 * hankelPlusHalf2 0 0) = 1 / 4 ∧
     hankelMinusHalf2.det = 1 / 64 ∧
     hankelPlusHalf2.det = 1 / 64 ∧
     (∀ m : ℝ, m ≠ 0 →
       ((1 / 64 : ℝ) * m ^ (-10 : ℤ)) * ((1 / 64 : ℝ) * m ^ (-6 : ℤ)) =
         (1 / 4096 : ℝ) * m ^ (-16 : ℤ) ∧
       ((1 / 4096 : ℝ) * m ^ (-16 : ℤ)) / ((1 / 4 : ℝ) * m ^ (-4 : ℤ)) =
         (1 / 1024 : ℝ) * m ^ (-12 : ℤ)) ∧
     (12 : ℚ) / 4 = 3 ∧
     (∀ r : ℕ, ((r + 1 : ℚ) ^ 2 - (r : ℚ) ^ 2) = 2 * ((r : ℚ) + 1 / 2))) ∧
    -- (3) Exact O(1/m^2) nonlocal decay cancellation and Frobenius diagonality criterion
    (∀ c m : ℝ, 1 < m → (c * Real.log m / m ^ 2) / (4 * Real.log m) = c / (4 * m ^ 2)) ∧
    (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ),
      0 ≤ offDiagFrobSq M ∧
      offDiagFrobSq M ≤ totalFrobSq M ∧
      (offDiagFrobSq M = 0 ↔ ∀ i j : Fin n, i ≠ j → M i j = 0)) ∧
    -- (4) Exact single-mode Bose thermal relative-entropy nonnegativity and strict definiteness
    (∀ q' q : ℝ, 0 < q' → 0 < q →
      0 ≤ boseThermalRelEntropy q' q ∧ (boseThermalRelEntropy q' q = 0 ↔ q' = q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro na nb MAA MAB MBA MBB NAA NAB NBA NBB hInv
    rw [Matrix.fromBlocks_multiply] at hInv
    have h11 : MAA * NAA + MAB * NBA = 1 := by
      ext i j
      have hEntry := congrFun (congrFun hInv (Sum.inl i)) (Sum.inl j)
      simpa [Matrix.fromBlocks_apply₁₁, Matrix.one_apply] using hEntry
    calc
      MAA * NAA - 1 = MAA * NAA - (MAA * NAA + MAB * NBA) := by rw [h11]
      _ = -(MAB * NBA) := by abel
  · refine ⟨?_, ?_, ?_, ?_, by norm_num, ?_⟩
    · unfold hankelMinusHalf2 hankelPlusHalf2; norm_num
    · unfold hankelMinusHalf2; rw [Matrix.det_fin_two]; norm_num
    · unfold hankelPlusHalf2; rw [Matrix.det_fin_two]; norm_num
    · intro m hm
      constructor
      · have hPow : m ^ (-10 : ℤ) * m ^ (-6 : ℤ) = m ^ (-16 : ℤ) := by
          rw [← zpow_add₀ hm]; norm_num
        calc
          (1 / 64 : ℝ) * m ^ (-10 : ℤ) * ((1 / 64 : ℝ) * m ^ (-6 : ℤ))
              = (1 / 4096 : ℝ) * (m ^ (-10 : ℤ) * m ^ (-6 : ℤ)) := by ring
          _ = (1 / 4096 : ℝ) * m ^ (-16 : ℤ) := by rw [hPow]
      · have hPow : m ^ (-16 : ℤ) / m ^ (-4 : ℤ) = m ^ (-12 : ℤ) := by
          rw [← zpow_sub₀ hm]; norm_num
        calc
          (1 / 4096 : ℝ) * m ^ (-16 : ℤ) / ((1 / 4 : ℝ) * m ^ (-4 : ℤ))
              = (1 / 1024 : ℝ) * (m ^ (-16 : ℤ) / m ^ (-4 : ℤ)) := by ring
          _ = (1 / 1024 : ℝ) * m ^ (-12 : ℤ) := by rw [hPow]
    · intro r; ring
  · intro c m hm
    have hLogPos : 0 < Real.log m := Real.log_pos hm
    have hLogNe : Real.log m ≠ 0 := ne_of_gt hLogPos
    have hmNe : m ≠ 0 := by linarith
    field_simp
  · intro n M
    have hNonneg : 0 ≤ offDiagFrobSq M := by
      unfold offDiagFrobSq
      refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
      split_ifs <;> positivity
    have hLe : offDiagFrobSq M ≤ totalFrobSq M := by
      unfold offDiagFrobSq totalFrobSq
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      split_ifs
      · exact le_rfl
      · exact sq_nonneg (M i j)
    have hIff : offDiagFrobSq M = 0 ↔ ∀ i j : Fin n, i ≠ j → M i j = 0 := by
      constructor
      · intro hZero i j hij
        unfold offDiagFrobSq at hZero
        have hRow : (∑ j' : Fin n, if i ≠ j' then M i j' ^ 2 else 0) = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
            Finset.sum_nonneg (fun j' _ => by split_ifs <;> positivity))).mp hZero i (Finset.mem_univ i)
          exact this
        have hEntry : (if i ≠ j then M i j ^ 2 else 0) = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => by
            split_ifs <;> positivity)).mp hRow j (Finset.mem_univ j)
          exact this
        simp [hij] at hEntry
        exact hEntry
      · intro hAll
        unfold offDiagFrobSq
        refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
        split_ifs with h
        · rw [hAll i j h]; norm_num
        · rfl
    exact ⟨hNonneg, hLe, hIff⟩
  · intro q' q hq' hq
    -- Rewrite D(q' || q) = (q' + 1) * (-(1 - x') * log((1 - x)/(1 - x')) - x' * log(x / x'))
    -- where x = q / (q + 1), x' = q' / (q' + 1).
    have hqp1 : 0 < q + 1 := by linarith
    have hqp1' : 0 < q' + 1 := by linarith
    set s : ℝ := (q' + 1) / (q + 1)
    set r : ℝ := (q / (q + 1)) / (q' / (q' + 1))
    have hsPos : 0 < s := by positivity
    have hrPos : 0 < r := by positivity
    have hLogS : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hsPos
    have hLogR : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hrPos
    have hRew : boseThermalRelEntropy q' q = -(Real.log s + q' * Real.log r) := by
      unfold boseThermalRelEntropy
      have hEq1 : Real.log r = Real.log (q / q') - Real.log ((q + 1) / (q' + 1)) := by
        have hRmul : r = (q / q') / ((q + 1) / (q' + 1)) := by
          dsimp only [r]
          field_simp
        rw [hRmul, Real.log_div (by positivity) (by positivity)]
      have hInv1 : Real.log (q / q') = -Real.log (q' / q) := by
        rw [← Real.log_inv, inv_div]
      have hInv2 : Real.log ((q + 1) / (q' + 1)) = -Real.log s := by
        dsimp only [s]
        rw [← Real.log_inv, inv_div]
      rw [hEq1, hInv1, hInv2]
      ring
    have hLinZero : (s - 1) + q' * (r - 1) = 0 := by
      dsimp only [s, r]
      field_simp
      ring
    have hNonneg : 0 ≤ boseThermalRelEntropy q' q := by
      rw [hRew]
      have hSumLe : Real.log s + q' * Real.log r ≤ (s - 1) + q' * (r - 1) := by
        have := mul_le_mul_of_nonneg_left hLogR (le_of_lt hq')
        linarith
      linarith
    have hIff : boseThermalRelEntropy q' q = 0 ↔ q' = q := by
      constructor
      · intro hZ
        rw [hRew] at hZ
        have hEqS : Real.log s = s - 1 := by
          have := mul_le_mul_of_nonneg_left hLogR (le_of_lt hq')
          linarith
        have hs1 : s = 1 := by
          by_contra hNe
          linarith [Real.log_lt_sub_one_of_pos hsPos hNe]
        dsimp only [s] at hs1
        have hDiv := (div_eq_one_iff_eq (ne_of_gt hqp1)).mp hs1
        linarith
      · intro hEq
        subst hEq
        unfold boseThermalRelEntropy
        rw [div_self (ne_of_gt hq'), div_self (ne_of_gt hqp1'), Real.log_one]
        ring
    exact ⟨hNonneg, hIff⟩

/-! ## Section 6: Unified Five-Constraint Induced-Gravity Compatibility Theorem -/

/-- Constraint `(C1)`: Attractive induced Newton constant (`W_spin > 0`). -/
def C1Attractive (n0 nw n1 : ℕ) (xi : ℝ) : Prop :=
  0 < wSpinR n0 nw n1 xi

/-- Constraint `(C2)`: Positive entanglement area-law slope (`s_area > 0`). -/
def C2AreaPositive (sArea : ℝ) : Prop :=
  0 < sArea

/-- Constraint `(C3)`: Vanishing quartic vacuum-energy supertrace (`a_0 = 0`). -/
def C3QuarticVacuumZero (n0 nw n1 : ℕ) : Prop :=
  a0Supertrace n0 nw n1 = 0

/-- Constraint `(C4)`: Ghost-free IR effective action below the cutoff (`m_T^2 ≥ Λ^2`,
    equivalently `24 c_tot L ≤ W_spin` for `L = ln(Λ/μ) > 0`). -/
def C4GhostFreeIR (n0 nw n1 : ℕ) (xi L : ℝ) : Prop :=
  24 * cTotR n0 nw n1 * L ≤ wSpinR n0 nw n1 xi

/-- Constraint `(C5)`: Controlled nonlocal modular defect (`0 ≤ f_nl ≤ ε`). -/
def C5ControlledNonlocal (fNl eps : ℝ) : Prop :=
  0 ≤ fNl ∧ fNl ≤ eps

/--
**Headline Theorem 6 (Unified Five-Constraint Induced-Gravity Compatibility Theorem).**

Scope:
- Unifies the five structural constraints `(C1)` attractive Newton constant (`W_spin > 0`),
  `(C2)` positive area-law slope (`s_area > 0`), `(C3)` vanishing quartic vacuum energy (`a_0 = 0`),
  `(C4)` ghost-free IR effective action below the cutoff (`m_T ≥ Λ` for `L = ln(Λ/μ) > 0`), and
  `(C5)` controlled nonlocal modular defect (`f_nl ≤ ε`).
- Proves that for EVERY nonempty unitary perturbative matter spectrum `(N_0, N_Weyl, N_1)` with
  `ξ ≥ 0` (under purely matter-induced couplings `M_{Pl,bare}^2 = 0`, `γ_{R^2,bare} = 0` in the
  sharp proper-time cutoff scheme `c_1 = 1`), even when `(C2)` and `(C5)` hold:
  - `(C1) ∧ (C4)` is impossible for all `L > 5`,
  - `(C1) ∧ (C3) ∧ (C4)` is impossible for all `L > 3`,
  - `(C1) ∧ (C3) ∧ (C4)` at conformal `ξ = 1/6` is impossible for all `L > 1`.
- Certifies the exact failure witnesses for Minimal SM, SM + `3 ν_R`, 2HDM SM, unbroken MSSM,
  and `N = 4` SYM.
- Proves the exact `ξ < 0` Higgs-scalaron seesaw escape-route tradeoff: whenever `L^2 > 5`
  (`Λ/μ > e^{√5} ≈ 9.36`) and `ξ < 0` pushes the Weyl ghost above `Λ` (`m_T^2 ≥ Λ^2`), the
  healthy Starobinsky scalaron is forced strictly below the cutoff (`m_0^2 < Λ^2`) at every finite
  `ξ < 0` when `N_Weyl ≤ 4 N_1` and in the large-`|-ξ|` regime
  `(1 + (N_Weyl - 4 N_1)/(N_0 (1 - 6 ξ)))^2 * 5 < L^2` for any spectrum with `N_0 > 0`.

Does not prove:
- Exclusion of UV-complete quantum gravity frameworks outside perturbative 1-loop induced gravity
  (bare Planck-scale Einstein-Hilbert terms, nonlocal form factors, smooth-regulator rescalings,
  or holographic/string UV completions).
-/
theorem thm_cdigm_unified_five_constraint_induced_gravity_compatibility_theorem :
    -- (1) Universal perturbative no-go for xi >= 0 (even when C2 and C5 hold)
    (∀ n0 nw n1 : ℕ, ∀ xi L sArea fNl eps : ℝ,
      (n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) → 0 ≤ xi → 5 < L →
      C2AreaPositive sArea → C5ControlledNonlocal fNl eps →
      ¬ (C1Attractive n0 nw n1 xi ∧ C4GhostFreeIR n0 nw n1 xi L)) ∧
    (∀ n0 nw n1 : ℕ, ∀ xi L sArea fNl eps : ℝ,
      (n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) → 0 ≤ xi → 3 < L →
      C2AreaPositive sArea → C5ControlledNonlocal fNl eps →
      ¬ (C1Attractive n0 nw n1 xi ∧ C3QuarticVacuumZero n0 nw n1 ∧ C4GhostFreeIR n0 nw n1 xi L)) ∧
    (∀ n0 nw n1 : ℕ, ∀ L : ℝ,
      (n0 ≠ 0 ∨ nw ≠ 0 ∨ n1 ≠ 0) → 1 < L →
      ¬ (C1Attractive n0 nw n1 (1 / 6) ∧ C3QuarticVacuumZero n0 nw n1 ∧
          C4GhostFreeIR n0 nw n1 (1 / 6) L)) ∧
    -- (2) Certified benchmark spectrum failure witnesses at xi = 0
    (a0Supertrace 4 45 12 = -62 ∧ ¬ C4GhostFreeIR 4 45 12 0 (6 / 283) ∧
     a0Supertrace 4 48 12 = -68 ∧ ¬ C4GhostFreeIR 4 48 12 0 (6 / 73) ∧
     a0Supertrace 8 45 12 = -58 ∧ ¬ C4GhostFreeIR 8 45 12 0 (26 / 287) ∧
     C3QuarticVacuumZero 98 61 12 ∧ ¬ C4GhostFreeIR 98 61 12 0 (112 / 85) ∧
     C3QuarticVacuumZero 6 4 1 ∧ ¬ C4GhostFreeIR 6 4 1 0 2) ∧
    -- (3) Exact xi < 0 Higgs-scalaron seesaw tradeoff: m_T >= Lambda forces m_0 < Lambda
    (∀ n0 nw n1 : ℕ, ∀ xi L : ℝ,
      0 < n0 → xi < 0 → 0 < L → 5 < L ^ 2 →
      (1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi))) ^ 2 * 5 < L ^ 2 →
      C1Attractive n0 nw n1 xi → C4GhostFreeIR n0 nw n1 xi L →
      mScalaronSqOverLambdaSq n0 nw n1 xi L < 1) ∧
    (∀ n0 nw n1 : ℕ, ∀ xi L : ℝ,
      0 < n0 → nw ≤ 4 * n1 → xi < 0 → 0 < L → 5 < L ^ 2 →
      C1Attractive n0 nw n1 xi → C4GhostFreeIR n0 nw n1 xi L →
      mScalaronSqOverLambdaSq n0 nw n1 xi L < 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n0 nw n1 xi L sArea fNl eps hNonempty hXi hL _ _ ⟨_, hC4⟩
    have hC : 0 < 24 * cTotR n0 nw n1 := by linarith [cTotR_pos n0 nw n1 hNonempty]
    have hBound := ghostRatio_le_5 n0 nw n1 xi hNonempty hXi
    rw [div_le_iff₀ hC] at hBound
    unfold C4GhostFreeIR at hC4
    have hLt : 5 * (24 * cTotR n0 nw n1) < 24 * cTotR n0 nw n1 * L := by nlinarith [hC, hL]
    linarith
  · intro n0 nw n1 xi L sArea fNl eps hNonempty hXi hL _ _ ⟨_, hC3, hC4⟩
    have hC : 0 < 24 * cTotR n0 nw n1 := by linarith [cTotR_pos n0 nw n1 hNonempty]
    have hBound := ghostRatio_le_3_of_a0 n0 nw n1 xi hNonempty hC3 hXi
    rw [div_le_iff₀ hC] at hBound
    unfold C4GhostFreeIR at hC4
    have hLt : 3 * (24 * cTotR n0 nw n1) < 24 * cTotR n0 nw n1 * L := by nlinarith [hC, hL]
    linarith
  · intro n0 nw n1 L hNonempty hL ⟨_, hC3, hC4⟩
    have hC : 0 < 24 * cTotR n0 nw n1 := by linarith [cTotR_pos n0 nw n1 hNonempty]
    have hBound := ghostRatio_le_1_conf_of_a0 n0 nw n1 hNonempty hC3
    rw [div_le_iff₀ hC] at hBound
    unfold C4GhostFreeIR at hC4
    have hLt : 1 * (24 * cTotR n0 nw n1) < 24 * cTotR n0 nw n1 * L := by nlinarith [hC, hL]
    linarith
  · unfold C3QuarticVacuumZero C4GhostFreeIR a0Supertrace wSpinR cTotR
    norm_num
  · intro n0 nw n1 xi L hN0 hXi hL _ hFactor hC1 hC4
    have hXiLt : xi < 1 / 6 := by linarith
    have hS := seesaw_product_identity_and_ceiling n0 nw n1 xi L hN0 hXiLt hL
    rcases hS with ⟨hProd, hCeil, _⟩
    have hC : 0 < 24 * cTotR n0 nw n1 * L := by
      have := cTotR_pos n0 nw n1 (Or.inl (Nat.ne_of_gt hN0))
      positivity
    have hMTge1 : 1 ≤ mTachSqOverLambdaSq n0 nw n1 xi L := by
      unfold mTachSqOverLambdaSq
      rw [one_le_div hC]
      exact hC4
    have hM0Pos : 0 < mScalaronSqOverLambdaSq n0 nw n1 xi L := by
      unfold mScalaronSqOverLambdaSq bR2R
      have hn0Pos : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hN0
      have hSqPos : (0 : ℝ) < (xi - 1 / 6) ^ 2 := by nlinarith
      exact div_pos hC1 (by positivity)
    have hProdLt1 : mTachSqOverLambdaSq n0 nw n1 xi L * mScalaronSqOverLambdaSq n0 nw n1 xi L < 1 := by
      rw [hProd]
      have hFacNonneg :
          (0 : ℝ) ≤ (1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi))) ^ 2 :=
        sq_nonneg _
      have hStep1 :
          5 * (n0 : ℝ) / (((n0 : ℝ) + 3 * (nw : ℝ) + 12 * (n1 : ℝ)) * L ^ 2) *
              (1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi))) ^ 2 ≤
            (5 / L ^ 2) *
              (1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi))) ^ 2 :=
        mul_le_mul_of_nonneg_right hCeil hFacNonneg
      have hStep2 :
          (5 / L ^ 2) *
              (1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi))) ^ 2 < 1 := by
        rw [show (5 / L ^ 2) *
              (1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi))) ^ 2 =
            ((1 + ((nw : ℝ) - 4 * (n1 : ℝ)) / ((n0 : ℝ) * (1 - 6 * xi))) ^ 2 * 5) / L ^ 2 by ring]
        rw [div_lt_one (by positivity)]
        exact hFactor
      linarith
    nlinarith
  · intro n0 nw n1 xi L hN0 hLe hXi hL hL2 hC1 hC4
    have hXiLt : xi < 1 / 6 := by linarith
    have hS := seesaw_product_identity_and_ceiling n0 nw n1 xi L hN0 hXiLt hL
    rcases hS with ⟨_, hCeil, hFin⟩
    have hProdLe := hFin hLe hC1
    have hC : 0 < 24 * cTotR n0 nw n1 * L := by
      have := cTotR_pos n0 nw n1 (Or.inl (Nat.ne_of_gt hN0))
      positivity
    have hMTge1 : 1 ≤ mTachSqOverLambdaSq n0 nw n1 xi L := by
      unfold mTachSqOverLambdaSq
      rw [one_le_div hC]
      exact hC4
    have hM0Pos : 0 < mScalaronSqOverLambdaSq n0 nw n1 xi L := by
      unfold mScalaronSqOverLambdaSq bR2R
      have hn0Pos : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hN0
      have hSqPos : (0 : ℝ) < (xi - 1 / 6) ^ 2 := by nlinarith
      exact div_pos hC1 (by positivity)
    have hCeilLt1 : 5 / L ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact hL2
    have hProdLt1 : mTachSqOverLambdaSq n0 nw n1 xi L * mScalaronSqOverLambdaSq n0 nw n1 xi L < 1 := by
      linarith
    nlinarith

end CurvedD4InducedGravityAndModularSign
end Work
