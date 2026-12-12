module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Work.Base.D4Roots
public import Work.Base.RealAnalysis
public import Work.Base.Spectral

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 4D `D_4` vs `Z^4` Dynamical-Link Soliton Localization and Emergent Lorentz Frame-Locking

Scope: Four constructive rational, algebraic, trigonometric, and finite-sum theorems governing
4D `D_4` vs `Z^4` lattice isotropy, fixed-clock boost obstructions, discrete soliton localization,
and the recoil-coupling scope boundary:
(1) Exact rational fourth-order moment identities on the `24` `D_4` roots
    (`∑ r_μ^4 = 12`, `∑ r_μ^2 r_ν^2 = 4` for `μ ≠ ν`, exact spherical 5-design ratio `3 : 1`, and
    exact `O(4)` isotropic quartic contraction `∑ (r · k)^4 = 12 (∑ k_μ^2)^2`) contrasted with
    `Z^4`'s `8` axial roots (`∑ e_μ^4 = 2`, `∑ e_μ^2 e_ν^2 = 0`, violating `3 : 1` with an explicit
    `4 : 1` directional splitting witness at `O(a^2)`);
(2) Exact spatial `W(B_4) ⊂ W(F_4)` signed-permutation invariance of the `D_4` quadratic-quartic
    dispersion symbol paired with a strict continuous Lorentz boost obstruction for fixed-clock
    stepping (`Δt = 1`), proved both non-perturbatively (`4 sin^2(ω/2) < ω^2` for all `ω > 0`) and
    algebraically at `O(Δt^2)` with an explicit finite-momentum boost-residual witness;
(3) Exact discrete `ℓ^2`-norm conservation under iterated norm-preserving updates (including
    exact local nonlinear phase rotations) paired with the sharp inverse participation ratio (IPR)
    separation between a self-bound localized core (`IPR ≥ c_0^2 > 0`) and uniform free-lattice
    spreading (`IPR = 1 / V → 0`);
(4) Candid scope boundary proving that exact recoil-coupled clock dilation `(γ m)(Δt / γ) = m Δt`
    removes leading `γ`-dependent clock drift while leaving a strictly positive finite-cutoff
    residual at every `Δt > 0`, together with a two-model separation proving that finite-volume
    `D_4` `O(a^4)` spatial isotropy does not imply foliation-free continuum `SO^+(4,1)` invariance
    (nor its `SO^+(3,1)` restriction on any 3D spatial slice);
(5) Exact symmetry separation between spatial frame averaging (norm-5 Hurwitz odometer rotation
    `R_{q5}^2 = (1/5) L_{-3+4i} ∈ SO(4, ℚ)` and 3-frame 24-cell Hadamard averaging canceling
    `Z^4`'s `O(a^2)` quartic anisotropy identically to `(1/2)|k|^4`) and the persistent
    global-clock boost obstruction: ANY non-empty finite ensemble of spatial orthogonal frames
    `{R_j} ⊂ O(4)` sharing a fixed clock tick `Δt > 0` leaves `ω^2 - |k|^2 - m^2 > 0` strictly
    positive for every `ω > 0`, proving that killing full `(4+1)D` boost LIV (and its `3+1D`
    restriction on any 3D spatial slice) strictly requires boost-covariant or local-recoil clock
    coupling.

Does not prove: Foliation-free continuum `SO^+(4,1)` (or 3D-slice `SO^+(3,1)`) Lorentz invariance
from a fixed-clock lattice or spatial-only frame averaging, or infinite-volume nonlinear soliton
stability in 4D gauge-matter theory.

Five public headline theorems:
1. `Work.D4DynamicalLorentzLocking.thm_ddll_d4_fourth_order_isotropy_vs_z4_anisotropy`
2. `Work.D4DynamicalLorentzLocking.thm_ddll_fixed_clock_boost_obstruction_vs_spatial_isotropy`
3. `Work.D4DynamicalLorentzLocking.thm_ddll_soliton_localization_vs_linear_dispersion_bound`
4. `Work.D4DynamicalLorentzLocking.thm_ddll_honest_scope_and_recoil_coupling_requirement`
5. `Work.D4DynamicalLorentzLocking.thm_ddll_foliation_averaging_spatial_cancellation_vs_boost_obstruction`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4DynamicalLorentzLocking

open Work.Base.D4
open Work.Base.RealAnalysis
open Work.Base.Spectral

/-! ## Section 1: Exact Rational Fourth-Order `D_4` Isotropy vs `Z^4` Anisotropy -/

/-- Rational cast of the `24` `D_4` root vectors `root24`. -/
def root24Q (r : Fin 24) (μ : Fin 4) : ℚ :=
  (root24 r μ : ℚ)

/-- Rational cast of the `8` hypercubic `Z^4` nearest-neighbor axial vectors `z4Neighbor`. -/
def z4NeighborQ (i : Fin 8) (μ : Fin 4) : ℚ :=
  (z4Neighbor i μ : ℚ)

/-- Canonical coordinate-axis rational wavevector `(2, 0, 0, 0)` of squared norm `4`. -/
def kAxisQ (μ : Fin 4) : ℚ :=
  if μ.val = 0 then 2 else 0

/-- Canonical body-diagonal rational wavevector `(1, 1, 1, 1)` of squared norm `4`. -/
def kDiagQ (_ : Fin 4) : ℚ :=
  1

private theorem fin4_val_three : (3 : Fin 4).val = 3 := rfl

private theorem root24Q_moment4_diag (μ : Fin 4) :
    (∑ r : Fin 24, root24Q r μ ^ 4) = 12 := by
  have hz := root24_moment4 μ μ μ μ
  have hd : deltaZ μ μ = 1 := by simp [deltaZ]
  rw [hd] at hz
  have hq := congrArg (Int.cast : ℤ → ℚ) hz
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one] at hq
  have hEq :
      (∑ r : Fin 24, root24Q r μ ^ 4) =
        ∑ r : Fin 24,
          (root24 r μ : ℚ) * (root24 r μ : ℚ) * (root24 r μ : ℚ) * (root24 r μ : ℚ) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold root24Q
    ring
  rw [hEq, hq]
  norm_num

private theorem root24Q_moment4_off (μ ν : Fin 4) (hne : μ ≠ ν) :
    (∑ r : Fin 24, root24Q r μ ^ 2 * root24Q r ν ^ 2) = 4 := by
  have hz := root24_moment4 μ μ ν ν
  have hdd1 : deltaZ μ μ = 1 := by simp [deltaZ]
  have hdd2 : deltaZ ν ν = 1 := by simp [deltaZ]
  have hdo : deltaZ μ ν = 0 := by simp [deltaZ, hne]
  rw [hdd1, hdd2, hdo] at hz
  have hq := congrArg (Int.cast : ℤ → ℚ) hz
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one,
    Int.cast_zero] at hq
  have hEq :
      (∑ r : Fin 24, root24Q r μ ^ 2 * root24Q r ν ^ 2) =
        ∑ r : Fin 24,
          (root24 r μ : ℚ) * (root24 r μ : ℚ) * (root24 r ν : ℚ) * (root24 r ν : ℚ) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold root24Q
    ring
  rw [hEq, hq]
  norm_num

private theorem z4NeighborQ_moment4_diag (μ : Fin 4) :
    (∑ i : Fin 8, z4NeighborQ i μ ^ 4) = 2 := by
  have hz := z4Neighbor_moment4 μ μ μ μ
  have hd : deltaZ μ μ = 1 := by simp [deltaZ]
  rw [hd] at hz
  have hq := congrArg (Int.cast : ℤ → ℚ) hz
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at hq
  have hEq :
      (∑ i : Fin 8, z4NeighborQ i μ ^ 4) =
        ∑ i : Fin 8,
          (z4Neighbor i μ : ℚ) * (z4Neighbor i μ : ℚ) *
          (z4Neighbor i μ : ℚ) * (z4Neighbor i μ : ℚ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold z4NeighborQ
    ring
  rw [hEq, hq]
  norm_num

private theorem z4NeighborQ_moment4_off (μ ν : Fin 4) (hne : μ ≠ ν) :
    (∑ i : Fin 8, z4NeighborQ i μ ^ 2 * z4NeighborQ i ν ^ 2) = 0 := by
  have hz := z4Neighbor_moment4 μ μ ν ν
  have hdd1 : deltaZ μ μ = 1 := by simp [deltaZ]
  have hdd2 : deltaZ ν ν = 1 := by simp [deltaZ]
  have hdo : deltaZ μ ν = 0 := by simp [deltaZ, hne]
  rw [hdd1, hdd2, hdo] at hz
  have hq := congrArg (Int.cast : ℤ → ℚ) hz
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_zero] at hq
  have hEq :
      (∑ i : Fin 8, z4NeighborQ i μ ^ 2 * z4NeighborQ i ν ^ 2) =
        ∑ i : Fin 8,
          (z4Neighbor i μ : ℚ) * (z4Neighbor i μ : ℚ) *
          (z4Neighbor i ν : ℚ) * (z4Neighbor i ν : ℚ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold z4NeighborQ
    ring
  rw [hEq, hq]
  norm_num

private theorem z4NeighborQ_sum_dot_pow4 (k : Fin 4 → ℚ) :
    (∑ i : Fin 8, (∑ μ : Fin 4, z4NeighborQ i μ * k μ) ^ 4) = 2 * ∑ μ : Fin 4, k μ ^ 4 := by
  rw [Fin.sum_univ_add (a := 4) (b := 4), Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, z4NeighborQ, z4Neighbor, Fin.val_castAdd, Fin.val_natAdd,
    Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
  norm_num
  ring

/-- Headline Theorem 1: Exact rational fourth-order spherical 5-design isotropy of the `24` `D_4`
    roots (`12 : 4 = 3 : 1` moment ratio and exact `O(4)` quartic contraction) versus `Z^4`'s `8`
    axial roots (`2 : 0`, violating `3 : 1` with an explicit `4 : 1` directional splitting witness
    between `(2,0,0,0)` and `(1,1,1,1)` at equal squared norm `4`). -/
theorem thm_ddll_d4_fourth_order_isotropy_vs_z4_anisotropy :
    (∀ μ : Fin 4, (∑ r : Fin 24, root24Q r μ ^ 4) = 12) ∧
    (∀ μ ν : Fin 4, μ ≠ ν → (∑ r : Fin 24, root24Q r μ ^ 2 * root24Q r ν ^ 2) = 4) ∧
    (∀ μ ν : Fin 4, μ ≠ ν →
      (∑ r : Fin 24, root24Q r μ ^ 4) / (∑ r : Fin 24, root24Q r μ ^ 2 * root24Q r ν ^ 2) = 3) ∧
    (∀ k : Fin 4 → ℚ,
      (∑ r : Fin 24, (∑ μ : Fin 4, root24Q r μ * k μ) ^ 4) =
        12 * (∑ μ : Fin 4, k μ ^ 2) ^ 2) ∧
    (∀ μ : Fin 4, (∑ i : Fin 8, z4NeighborQ i μ ^ 4) = 2) ∧
    (∀ μ ν : Fin 4, μ ≠ ν → (∑ i : Fin 8, z4NeighborQ i μ ^ 2 * z4NeighborQ i ν ^ 2) = 0) ∧
    (∀ μ ν : Fin 4, μ ≠ ν →
      (∑ i : Fin 8, z4NeighborQ i μ ^ 4) ≠
        3 * (∑ i : Fin 8, z4NeighborQ i μ ^ 2 * z4NeighborQ i ν ^ 2)) ∧
    ((∑ μ : Fin 4, kAxisQ μ ^ 2) = (∑ μ : Fin 4, kDiagQ μ ^ 2) ∧
     (∑ r : Fin 24, (∑ μ : Fin 4, root24Q r μ * kAxisQ μ) ^ 4) =
       (∑ r : Fin 24, (∑ μ : Fin 4, root24Q r μ * kDiagQ μ) ^ 4) ∧
     (∑ i : Fin 8, (∑ μ : Fin 4, z4NeighborQ i μ * kAxisQ μ) ^ 4) = 32 ∧
     (∑ i : Fin 8, (∑ μ : Fin 4, z4NeighborQ i μ * kDiagQ μ) ^ 4) = 8 ∧
     (∑ i : Fin 8, (∑ μ : Fin 4, z4NeighborQ i μ * kAxisQ μ) ^ 4) ≠
       (∑ i : Fin 8, (∑ μ : Fin 4, z4NeighborQ i μ * kDiagQ μ) ^ 4)) := by
  refine ⟨root24Q_moment4_diag, root24Q_moment4_off, ?_, ?_,
    z4NeighborQ_moment4_diag, z4NeighborQ_moment4_off, ?_, ?_⟩
  · intro μ ν hne
    rw [root24Q_moment4_diag μ, root24Q_moment4_off μ ν hne]
    norm_num
  · intro k
    simpa only [root24Q] using (root24_sum_dot_pow4 (R := ℚ) k)
  · intro μ ν hne
    rw [z4NeighborQ_moment4_diag μ, z4NeighborQ_moment4_off μ ν hne]
    norm_num
  · have hNormAxis : (∑ μ : Fin 4, kAxisQ μ ^ 2) = 4 := by
      rw [Fin.sum_univ_four]
      simp only [kAxisQ, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
      norm_num
    have hNormDiag : (∑ μ : Fin 4, kDiagQ μ ^ 2) = 4 := by
      rw [Fin.sum_univ_four]
      simp only [kDiagQ]
      norm_num
    have hD4Axis :
        (∑ r : Fin 24, (∑ μ : Fin 4, root24Q r μ * kAxisQ μ) ^ 4) =
          12 * (∑ μ : Fin 4, kAxisQ μ ^ 2) ^ 2 := by
      simpa only [root24Q] using (root24_sum_dot_pow4 (R := ℚ) kAxisQ)
    have hD4Diag :
        (∑ r : Fin 24, (∑ μ : Fin 4, root24Q r μ * kDiagQ μ) ^ 4) =
          12 * (∑ μ : Fin 4, kDiagQ μ ^ 2) ^ 2 := by
      simpa only [root24Q] using (root24_sum_dot_pow4 (R := ℚ) kDiagQ)
    have hZ4Axis : (∑ i : Fin 8, (∑ μ : Fin 4, z4NeighborQ i μ * kAxisQ μ) ^ 4) = 32 := by
      rw [z4NeighborQ_sum_dot_pow4, Fin.sum_univ_four]
      simp only [kAxisQ, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
      norm_num
    have hZ4Diag : (∑ i : Fin 8, (∑ μ : Fin 4, z4NeighborQ i μ * kDiagQ μ) ^ 4) = 8 := by
      rw [z4NeighborQ_sum_dot_pow4, Fin.sum_univ_four]
      simp only [kDiagQ]
      norm_num
    refine ⟨by rw [hNormAxis, hNormDiag], ?_, hZ4Axis, hZ4Diag, ?_⟩
    · rw [hD4Axis, hD4Diag, hNormAxis, hNormDiag]
    · rw [hZ4Axis, hZ4Diag]
      norm_num

/-! ## Section 2: Fixed-Clock (`Δt = 1`) Boost Obstruction vs `W(F_4)` Spatial Isotropy -/

/-- Euclidean squared norm of a 4D real spatial momentum vector `k`. -/
def normSq4 (k : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, k μ ^ 2

/-- Spatial `D_4` quadratic-plus-quartic dispersion symbol constructed directly from the `24` roots:
    `m^2 + (1/12) ∑_r (r · k)^2 - (1/144) ∑_r (r · k)^4`. -/
noncomputable def dispD4Symbol (m : ℝ) (k : Fin 4 → ℝ) : ℝ :=
  m ^ 2 +
    (1 / 12 : ℝ) * (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * k μ) ^ 2) -
    (1 / 144 : ℝ) * (∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * k μ) ^ 4)

/-- Non-perturbative fixed-clock (`Δt = 1`) leapfrog dispersion relation. -/
def fixedClockTrigEq (ω m : ℝ) (k : Fin 4 → ℝ) : Prop :=
  4 * (Real.sin (ω / 2)) ^ 2 = m ^ 2 + normSq4 k

/-- `O(Δt^2)` fixed-clock (`Δt = 1`) `D_4` dispersion relation. -/
def fixedClockD4PolyEq (ω m : ℝ) (k : Fin 4 → ℝ) : Prop :=
  ω ^ 2 - (1 / 12 : ℝ) * ω ^ 4 = dispD4Symbol m k

/-- Exact `O(4)` isotropic reduction of `dispD4Symbol` to a polynomial in `normSq4 k`. -/
private theorem dispD4Symbol_eq_isotropic (m : ℝ) (k : Fin 4 → ℝ) :
    dispD4Symbol m k = m ^ 2 + normSq4 k - (1 / 12 : ℝ) * normSq4 k ^ 2 := by
  unfold dispD4Symbol normSq4
  rw [root24_sum_dot_sq (R := ℝ) k, root24_sum_dot_pow4 (R := ℝ) k]
  ring

/-- Nonnegativity of `normSq4 k`. -/
private theorem normSq4_nonneg (k : Fin 4 → ℝ) : 0 ≤ normSq4 k :=
  Finset.sum_nonneg fun μ _ => sq_nonneg (k μ)

/-- Exact signed-permutation (`W(B_4) ⊂ W(F_4)`) invariance of `normSq4`. -/
private theorem normSq4_signed_perm (s : Fin 4 → ℝ) (hs : ∀ μ : Fin 4, s μ ^ 2 = 1)
    (π : Fin 4 ≃ Fin 4) (k : Fin 4 → ℝ) :
    normSq4 (fun μ => s μ * k (π μ)) = normSq4 k := by
  unfold normSq4
  have hSign :
      (∑ μ : Fin 4, (s μ * k (π μ)) ^ 2) = ∑ μ : Fin 4, k (π μ) ^ 2 := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hμ := hs μ
    calc
      (s μ * k (π μ)) ^ 2 = s μ ^ 2 * k (π μ) ^ 2 := by ring
      _ = 1 * k (π μ) ^ 2 := by rw [hμ]
      _ = k (π μ) ^ 2 := by ring
  rw [hSign]
  exact Fintype.sum_equiv π (fun μ => k (π μ) ^ 2) (fun μ => k μ ^ 2) (fun _ => rfl)

/-- Strict fixed-clock sine-square deficit: `4 sin^2(ω / 2) < ω^2` for every `ω > 0`. -/
private theorem four_sin_sq_half_lt_sq (ω : ℝ) (hω : 0 < ω) :
    4 * (Real.sin (ω / 2)) ^ 2 < ω ^ 2 := by
  rcases le_or_gt ω 2 with hLe | hGt
  · have hHalf := two_sin_sq_half ω
    have hTaylor := (one_sub_cos_taylor4_bounds ω).2
    have hPos4 : 0 < ω ^ 4 := by positivity
    have hMargin : 0 < 30 - ω ^ 2 := by nlinarith
    have hGap : 0 < ω ^ 4 / 12 - ω ^ 6 / 360 := by
      have hFac : ω ^ 4 / 12 - ω ^ 6 / 360 = ω ^ 4 * (30 - ω ^ 2) / 360 := by ring
      rw [hFac]
      positivity
    linarith
  · have hSc := Real.sin_sq_add_cos_sq (ω / 2)
    have hCosSq : 0 ≤ (Real.cos (ω / 2)) ^ 2 := sq_nonneg _
    have hSinLe1 : (Real.sin (ω / 2)) ^ 2 ≤ 1 := by linarith
    nlinarith

/-- Explicit non-zero finite-momentum witness `(1, 0, 0, 0)` on `ℝ^4`. -/
def kBoostWitness (μ : Fin 4) : ℝ :=
  if μ.val = 0 then 1 else 0

/-- Explicit finite-momentum witness `(1, 1, 1, 0)` of squared norm `3` on `ℝ^4`. -/
def kFiniteWitness (μ : Fin 4) : ℝ :=
  if μ.val = 3 then 0 else 1

/-- Headline Theorem 2: Fixed-clock (`Δt = 1`) stepping with `D_4` spatial symmetry preserves
    exact `W(B_4) ⊂ W(F_4)` signed-permutation invariance of the spatial dispersion symbol, yet
    strictly violates continuous `(4+1)D` `SO^+(4,1)` (and 3D-slice `SO^+(3,1)`) Lorentz boost
    invariance `ω^2 - |k|^2 = m^2` both non-perturbatively (`4 sin^2(ω/2) = m^2 + |k|^2` forces
    `ω^2 - |k|^2 > m^2` for all `ω > 0`) and at `O(Δt^2)` (`ω^2 - |k|^2 - m^2 = (1/12)(ω^4 - |k|^4)`,
    whose leading-order perturbative boost residual evaluated on the continuum shell
    `ω_0^2 = m^2 + |k|^2 = 2` equals `1/4` at `m = 1, k = (1,0,0,0)`). -/
theorem thm_ddll_fixed_clock_boost_obstruction_vs_spatial_isotropy :
    (∀ (m : ℝ) (s : Fin 4 → ℝ) (_ : ∀ μ : Fin 4, s μ ^ 2 = 1)
      (π : Fin 4 ≃ Fin 4) (k : Fin 4 → ℝ),
      dispD4Symbol m (fun μ => s μ * k (π μ)) = dispD4Symbol m k) ∧
    (∀ (ω m : ℝ) (k : Fin 4 → ℝ),
      0 < ω → fixedClockTrigEq ω m k → m ^ 2 < ω ^ 2 - normSq4 k) ∧
    (∀ (ω m : ℝ) (k : Fin 4 → ℝ),
      fixedClockD4PolyEq ω m k →
        ω ^ 2 - normSq4 k - m ^ 2 = (1 / 12 : ℝ) * (ω ^ 4 - normSq4 k ^ 2)) ∧
    (∀ (ω m : ℝ) (k : Fin 4 → ℝ),
      m ≠ 0 → fixedClockD4PolyEq ω m k → ω ^ 2 - normSq4 k ≠ m ^ 2) ∧
    (normSq4 kBoostWitness = 1 ∧
      (1 / 12 : ℝ) * ((1 + normSq4 kBoostWitness) ^ 2 - normSq4 kBoostWitness ^ 2) = 1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m s hs π k
    rw [dispD4Symbol_eq_isotropic, dispD4Symbol_eq_isotropic, normSq4_signed_perm s hs π k]
  · intro ω m k hω hEq
    unfold fixedClockTrigEq at hEq
    have hLt := four_sin_sq_half_lt_sq ω hω
    linarith
  · intro ω m k hEq
    unfold fixedClockD4PolyEq at hEq
    rw [dispD4Symbol_eq_isotropic] at hEq
    linarith
  · intro ω m k hm hEq hLor
    unfold fixedClockD4PolyEq at hEq
    rw [dispD4Symbol_eq_isotropic] at hEq
    have hωSq : ω ^ 2 = m ^ 2 + normSq4 k := by linarith
    have hω4 : ω ^ 4 = (m ^ 2 + normSq4 k) ^ 2 := by
      calc
        ω ^ 4 = (ω ^ 2) ^ 2 := by ring
        _ = (m ^ 2 + normSq4 k) ^ 2 := by rw [hωSq]
    have hRes : (1 / 12 : ℝ) * (m ^ 4 + 2 * m ^ 2 * normSq4 k) = 0 := by
      linear_combination hLor - hEq - (1 / 12 : ℝ) * hω4
    have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
    have hm4 : 0 < m ^ 4 := by
      have : m ^ 4 = (m ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_pos_of_pos hm2
    have hk : 0 ≤ normSq4 k := normSq4_nonneg k
    have hPos : 0 < (1 / 12 : ℝ) * (m ^ 4 + 2 * m ^ 2 * normSq4 k) := by nlinarith
    linarith
  · have hk : normSq4 kBoostWitness = 1 := by
      unfold normSq4
      rw [Fin.sum_univ_four]
      simp only [kBoostWitness, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
      norm_num
    refine ⟨hk, ?_⟩
    rw [hk]
    norm_num

/-! ## Section 3: Discrete `ℓ^2` Conservation and Soliton IPR Localization Separation -/

/-- Local density `|ψ_x|^2 = a_x^2 + b_x^2` of a complex-valued scalar amplitude stored as `ℝ × ℝ`. -/
def siteDensity {V : ℕ} (ψ : Fin V → ℝ × ℝ) (x : Fin V) : ℝ :=
  (ψ x).1 ^ 2 + (ψ x).2 ^ 2

/-- Total discrete `ℓ^2` norm squared `∑_x |ψ_x|^2`. -/
def totalL2NormSq {V : ℕ} (ψ : Fin V → ℝ × ℝ) : ℝ :=
  ∑ x : Fin V, siteDensity ψ x

/-- Local phase rotation `ψ_x ↦ exp(i θ_x) ψ_x` (exact nonlinear self-binding substep). -/
noncomputable def localPhaseStep {V : ℕ} (θ : Fin V → ℝ) (ψ : Fin V → ℝ × ℝ) : Fin V → ℝ × ℝ :=
  fun x =>
    (Real.cos (θ x) * (ψ x).1 - Real.sin (θ x) * (ψ x).2,
     Real.sin (θ x) * (ψ x).1 + Real.cos (θ x) * (ψ x).2)

/-- `n`-step discrete time iteration of a field update map on `Fin V → ℝ × ℝ`. -/
def iterField {V : ℕ} (step : (Fin V → ℝ × ℝ) → (Fin V → ℝ × ℝ)) :
    ℕ → (Fin V → ℝ × ℝ) → (Fin V → ℝ × ℝ)
  | 0, ψ => ψ
  | n + 1, ψ => step (iterField step n ψ)

/-- Inverse participation ratio `IPR(ρ) = (∑ ρ_x^2) / (∑ ρ_x)^2` on a `V`-site lattice. -/
noncomputable def ipr {V : ℕ} (ρ : Fin V → ℝ) : ℝ :=
  (∑ x : Fin V, ρ x ^ 2) / (∑ x : Fin V, ρ x) ^ 2

/-- Uniform free-lattice dispersed density profile `ρ_x = N / V`. -/
noncomputable def uniformProfile (V : ℕ) (N : ℝ) : Fin V → ℝ :=
  fun _ => N / (V : ℝ)

private theorem localPhaseStep_preserves_l2 {V : ℕ} (θ : Fin V → ℝ) (ψ : Fin V → ℝ × ℝ) :
    totalL2NormSq (localPhaseStep θ ψ) = totalL2NormSq ψ := by
  unfold totalL2NormSq
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold siteDensity localPhaseStep
  linear_combination ((ψ x).1 ^ 2 + (ψ x).2 ^ 2) * Real.sin_sq_add_cos_sq (θ x)

private theorem iterField_preserves_l2 {V : ℕ}
    (step : (Fin V → ℝ × ℝ) → (Fin V → ℝ × ℝ))
    (hUnit : ∀ ψ : Fin V → ℝ × ℝ, totalL2NormSq (step ψ) = totalL2NormSq ψ) :
    ∀ (n : ℕ) (ψ : Fin V → ℝ × ℝ), totalL2NormSq (iterField step n ψ) = totalL2NormSq ψ := by
  intro n
  induction n with
  | zero =>
    intro ψ
    rfl
  | succ k ih =>
    intro ψ
    simp only [iterField]
    rw [hUnit, ih]

private theorem ipr_uniform_eq {V : ℕ} (hV : 0 < V) {N : ℝ} (hN : 0 < N) :
    ipr (uniformProfile V N) = 1 / (V : ℝ) := by
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
  have hVne : (V : ℝ) ≠ 0 := ne_of_gt hVpos
  have hNne : N ≠ 0 := ne_of_gt hN
  have hN2ne : N ^ 2 ≠ 0 := pow_ne_zero 2 hNne
  have hSum1 : (∑ _x : Fin V, N / (V : ℝ)) = N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ N hVne]
  have hSum2 : (∑ _x : Fin V, (N / (V : ℝ)) ^ 2) = N ^ 2 / (V : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
    have hFac :
        (V : ℝ) * (N ^ 2 / (V : ℝ) ^ 2) = (N ^ 2 / (V : ℝ)) * ((V : ℝ) / (V : ℝ)) := by ring
    rw [hFac, div_self hVne, mul_one]
  unfold ipr uniformProfile
  rw [hSum1, hSum2]
  calc
    (N ^ 2 / (V : ℝ)) / N ^ 2 = (1 / (V : ℝ)) * (N ^ 2 / N ^ 2) := by ring
    _ = (1 / (V : ℝ)) * 1 := by rw [div_self hN2ne]
    _ = 1 / (V : ℝ) := by ring

private theorem ipr_ge_inv_vol {V : ℕ} (hV : 0 < V) (ρ : Fin V → ℝ)
    (hNonneg : ∀ x : Fin V, 0 ≤ ρ x) (hSumPos : 0 < ∑ x : Fin V, ρ x) :
    1 / (V : ℝ) ≤ ipr ρ := by
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
  have hCS := cauchy_schwarz_fin_sq ρ
  have hAbs : (∑ x : Fin V, |ρ x|) = ∑ x : Fin V, ρ x :=
    Finset.sum_congr rfl fun x _ => abs_of_nonneg (hNonneg x)
  rw [hAbs] at hCS
  unfold ipr
  rw [div_le_div_iff₀ hVpos (sq_pos_of_pos hSumPos)]
  linarith

private theorem ipr_ge_peak_fraction_sq {V : ℕ} (ρ : Fin V → ℝ) (x0 : Fin V) {c0 : ℝ}
    (hc0 : 0 ≤ c0) (hSumPos : 0 < ∑ x : Fin V, ρ x)
    (hPeak : c0 * (∑ x : Fin V, ρ x) ≤ ρ x0) :
    c0 ^ 2 ≤ ipr ρ := by
  have hSingle : ρ x0 ^ 2 ≤ ∑ x : Fin V, ρ x ^ 2 :=
    Finset.single_le_sum (fun x _ => sq_nonneg (ρ x)) (Finset.mem_univ x0)
  have hLhsNonneg : 0 ≤ c0 * (∑ x : Fin V, ρ x) := mul_nonneg hc0 (le_of_lt hSumPos)
  have hSq : (c0 * (∑ x : Fin V, ρ x)) ^ 2 ≤ ρ x0 ^ 2 := by nlinarith
  have hBound : c0 ^ 2 * (∑ x : Fin V, ρ x) ^ 2 ≤ ∑ x : Fin V, ρ x ^ 2 := by
    calc
      c0 ^ 2 * (∑ x : Fin V, ρ x) ^ 2 = (c0 * (∑ x : Fin V, ρ x)) ^ 2 := by ring
      _ ≤ ρ x0 ^ 2 := hSq
      _ ≤ ∑ x : Fin V, ρ x ^ 2 := hSingle
  unfold ipr
  exact (le_div_iff₀ (sq_pos_of_pos hSumPos)).mpr hBound

/-- Headline Theorem 3: Exact discrete `ℓ^2`-norm conservation under any iterated norm-preserving
    update (with local nonlinear phase rotations proved norm-preserving) paired with the exact
    inverse participation ratio separation between a localized soliton core (`IPR ≥ c_0^2 > 0`)
    and uniform free-lattice dispersion (`IPR = 1 / V`, strictly smaller than `c_0^2` for every
    volume `V > 1 / c_0^2`). -/
theorem thm_ddll_soliton_localization_vs_linear_dispersion_bound :
    (∀ {V : ℕ} (θ : Fin V → ℝ) (ψ : Fin V → ℝ × ℝ),
      totalL2NormSq (localPhaseStep θ ψ) = totalL2NormSq ψ) ∧
    (∀ {V : ℕ} (step : (Fin V → ℝ × ℝ) → (Fin V → ℝ × ℝ)),
      (∀ ψ : Fin V → ℝ × ℝ, totalL2NormSq (step ψ) = totalL2NormSq ψ) →
      ∀ (n : ℕ) (ψ : Fin V → ℝ × ℝ), totalL2NormSq (iterField step n ψ) = totalL2NormSq ψ) ∧
    (∀ {V : ℕ}, 0 < V → ∀ {N : ℝ}, 0 < N →
      ipr (uniformProfile V N) = 1 / (V : ℝ)) ∧
    (∀ {V : ℕ}, 0 < V → ∀ (ρ : Fin V → ℝ),
      (∀ x : Fin V, 0 ≤ ρ x) → 0 < (∑ x : Fin V, ρ x) → 1 / (V : ℝ) ≤ ipr ρ) ∧
    (∀ {V : ℕ}, 0 < V → ∀ (ρ : Fin V → ℝ) (x0 : Fin V) {c0 N : ℝ},
      0 < c0 → 0 < N → 0 < (∑ x : Fin V, ρ x) →
      c0 * (∑ x : Fin V, ρ x) ≤ ρ x0 →
      1 < c0 ^ 2 * (V : ℝ) →
      ipr (uniformProfile V N) < c0 ^ 2 ∧
      c0 ^ 2 ≤ ipr ρ ∧
      (c0 ^ 2 * (V : ℝ)) * ipr (uniformProfile V N) ≤ ipr ρ) := by
  refine ⟨fun θ ψ => localPhaseStep_preserves_l2 θ ψ,
    fun step hUnit => iterField_preserves_l2 step hUnit,
    fun {V} hV {N} hN => @ipr_uniform_eq V hV N hN,
    fun hV ρ hNonneg hPos => ipr_ge_inv_vol hV ρ hNonneg hPos, ?_⟩
  intro V hV ρ x0 c0 N hc0 hN hSumPos hPeak hVol
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
  have hVne : (V : ℝ) ≠ 0 := ne_of_gt hVpos
  have hUnif : ipr (uniformProfile V N) = 1 / (V : ℝ) := ipr_uniform_eq hV hN
  have hCore : c0 ^ 2 ≤ ipr ρ := ipr_ge_peak_fraction_sq ρ x0 (le_of_lt hc0) hSumPos hPeak
  have hLt : 1 / (V : ℝ) < c0 ^ 2 := by
    rw [div_lt_iff₀ hVpos]
    exact hVol
  have hRatioEq : (c0 ^ 2 * (V : ℝ)) * (1 / (V : ℝ)) = c0 ^ 2 := by
    calc
      (c0 ^ 2 * (V : ℝ)) * (1 / (V : ℝ)) = c0 ^ 2 * ((V : ℝ) * (1 / (V : ℝ))) := by ring
      _ = c0 ^ 2 * 1 := by rw [mul_div_cancel₀ 1 hVne]
      _ = c0 ^ 2 := by ring
  rw [hUnif]
  exact ⟨hLt, hCore, by rw [hRatioEq]; exact hCore⟩

/-! ## Section 4: Honest Scope Boundary and Recoil-Coupling Requirement -/

/-- Effective dilated clock step `dt / γ` for a boosted packet with Lorentz factor `γ`. -/
noncomputable def recoilClockStep (dt γ : ℝ) : ℝ :=
  dt / γ

/-- Finite-clock boost residual at arbitrary time step `dt > 0` for rest mass `m`:
    `m^2 - (4 / dt^2) sin^2(m dt / 2)`. -/
noncomputable def finiteCutoffClockResidual (m dt : ℝ) : ℝ :=
  m ^ 2 - (4 / dt ^ 2) * (Real.sin (m * dt / 2)) ^ 2

/-- Two-model separation record comparing continuous Lorentz dispersion against fixed-clock
    `D_4`-isotropic dispersion on the same `W(B_4)` spatial symmetry class. -/
structure ScopeModel where
  dispRel : ℝ → (Fin 4 → ℝ) → Prop
  spatialInv : ∀ (ω : ℝ) (s : Fin 4 → ℝ), (∀ μ : Fin 4, s μ ^ 2 = 1) →
    ∀ (π : Fin 4 ≃ Fin 4) (k : Fin 4 → ℝ),
      dispRel ω (fun μ => s μ * k (π μ)) ↔ dispRel ω k

/-- Continuous Lorentz-invariant dispersion model `ω^2 - |k|^2 = 1`. -/
def continuumLorentzModel : ScopeModel where
  dispRel ω k := ω ^ 2 - normSq4 k = 1
  spatialInv ω s hs π k := by
    rw [normSq4_signed_perm s hs π k]

/-- Fixed-clock (`Δt = 1`) discrete leapfrog dispersion model `4 sin^2(ω / 2) = 1 + |k|^2`. -/
def fixedClockD4Model : ScopeModel where
  dispRel ω k := fixedClockTrigEq ω 1 k
  spatialInv ω s hs π k := by
    unfold fixedClockTrigEq
    rw [normSq4_signed_perm s hs π k]

/-- Headline Theorem 4: Honest scope boundary and recoil-coupling requirement.
    (a) Exact recoil-coupled proper-time clock dilation `(γ m) * (dt / γ) = m dt` eliminates
        the leading `γ`-dependent clock drift for every `γ > 0`;
    (b) Yet at every finite cutoff `dt > 0` and mass `m > 0`, the discrete clock residual
        `m^2 - (4 / dt^2) sin^2(m dt / 2)` remains strictly positive (`> 0`);
    (c) Two-model separation: `continuumLorentzModel` and `fixedClockD4Model` both satisfy exact
        `W(B_4)` spatial symmetry, yet `continuumLorentzModel` obeys `ω^2 - |k|^2 = 1` on every
        solution whereas `fixedClockD4Model` violates `ω^2 - |k|^2 = 1` on every positive-frequency
        solution (`ω > 0`, witnessed explicitly at `ω = π`, `k = (1,1,1,0)` with `|k|^2 = 3`),
        proving that finite-volume `D_4` spatial isotropy alone does not imply foliation-free
        continuum `SO^+(4,1)` (or 3D-slice `SO^+(3,1)`) boost invariance. -/
theorem thm_ddll_honest_scope_and_recoil_coupling_requirement :
    (∀ (γ m dt : ℝ), 0 < γ → (γ * m) * recoilClockStep dt γ = m * dt) ∧
    (∀ (m dt : ℝ), 0 < m → 0 < dt → 0 < finiteCutoffClockResidual m dt) ∧
    (∀ (ω : ℝ) (k : Fin 4 → ℝ),
      continuumLorentzModel.dispRel ω k → ω ^ 2 - normSq4 k = 1) ∧
    (∀ (ω : ℝ) (k : Fin 4 → ℝ),
      0 < ω → fixedClockD4Model.dispRel ω k → ω ^ 2 - normSq4 k ≠ 1) ∧
    (∃ (ω : ℝ) (k : Fin 4 → ℝ),
      0 < ω ∧ normSq4 k = 3 ∧ fixedClockD4Model.dispRel ω k ∧ ω ^ 2 - normSq4 k ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro γ m dt hγ
    unfold recoilClockStep
    have hγne : γ ≠ 0 := ne_of_gt hγ
    calc
      (γ * m) * (dt / γ) = (γ * (dt / γ)) * m := by ring
      _ = dt * m := by rw [mul_div_cancel₀ dt hγne]
      _ = m * dt := by ring
  · intro m dt hm hdt
    unfold finiteCutoffClockResidual
    have hProd : 0 < m * dt := mul_pos hm hdt
    have hLt := four_sin_sq_half_lt_sq (m * dt) hProd
    have hdtSq : 0 < dt ^ 2 := sq_pos_of_pos hdt
    have hDiv : (4 / dt ^ 2) * (Real.sin (m * dt / 2)) ^ 2 < m ^ 2 := by
      have hRewrite : (4 / dt ^ 2) * (Real.sin (m * dt / 2)) ^ 2 =
          (4 * (Real.sin (m * dt / 2)) ^ 2) / dt ^ 2 := by ring
      rw [hRewrite, div_lt_iff₀ hdtSq]
      have hSq : m ^ 2 * dt ^ 2 = (m * dt) ^ 2 := by ring
      rw [hSq]
      exact hLt
    linarith
  · intro ω k h
    exact h
  · intro ω k hω h
    have hGt := thm_ddll_fixed_clock_boost_obstruction_vs_spatial_isotropy.2.1 ω 1 k hω h
    norm_num at hGt
    linarith
  · have hk3 : normSq4 kFiniteWitness = 3 := by
      unfold normSq4
      rw [Fin.sum_univ_four]
      simp only [kFiniteWitness, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
      norm_num
    have hEq : fixedClockD4Model.dispRel Real.pi kFiniteWitness := by
      dsimp only [fixedClockD4Model, fixedClockTrigEq]
      rw [hk3, Real.sin_pi_div_two]
      norm_num
    have hNe : Real.pi ^ 2 - normSq4 kFiniteWitness ≠ 1 := by
      have hGt :=
        thm_ddll_fixed_clock_boost_obstruction_vs_spatial_isotropy.2.1
          Real.pi 1 kFiniteWitness Real.pi_pos hEq
      norm_num at hGt
      linarith
    exact ⟨Real.pi, kFiniteWitness, Real.pi_pos, hk3, hEq, hNe⟩

/-! ## Section 5: Spatial Frame Averaging Cancellation vs Global-Clock Boost Obstruction -/

/-- Left multiplication by the norm-5 Hurwitz quaternion `q_5 = 1 + 2i` on `ℝ^4`. -/
def hurwitzQ5Mul (k : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  match μ.val with
  | 0 => k 0 - 2 * k 1
  | 1 => 2 * k 0 + k 1
  | 2 => k 2 - 2 * k 3
  | _ => 2 * k 2 + k 3

/-- Exact rational `SO(4, ℚ)` Hurwitz double-step rotation `R_{q5}^2 = (1/5) L_{-3 + 4i}` on `ℝ^4`,
    whose double-angle cosine `-3/5` avoids Niven's rational-angle set. -/
noncomputable def hurwitzRot5Sq (k : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  match μ.val with
  | 0 => (-(3 : ℝ) * k 0 - 4 * k 1) / 5
  | 1 => (4 * k 0 - 3 * k 1) / 5
  | 2 => (-(3 : ℝ) * k 2 - 4 * k 3) / 5
  | _ => (4 * k 2 - 3 * k 3) / 5

/-- Hypercubic `Z^4` quartic axial anisotropy functional `Q_{Z^4}(k) = ∑_μ k_μ^4`. -/
def quarticZ4Aniso (k : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, k μ ^ 4

/-- Even-parity 24-cell Hadamard orthogonal frame `H_4^+ ∈ O(4, ℚ)`. -/
noncomputable def hadamardFrameEven (k : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  match μ.val with
  | 0 => (k 0 + k 1 + k 2 + k 3) / 2
  | 1 => (k 0 - k 1 + k 2 - k 3) / 2
  | 2 => (k 0 + k 1 - k 2 - k 3) / 2
  | _ => (k 0 - k 1 - k 2 + k 3) / 2

/-- Odd-parity 24-cell Hadamard orthogonal frame `H_4^- ∈ O(4, ℚ)`. -/
noncomputable def hadamardFrameOdd (k : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  match μ.val with
  | 0 => (-k 0 + k 1 + k 2 + k 3) / 2
  | 1 => (k 0 - k 1 + k 2 + k 3) / 2
  | 2 => (k 0 + k 1 - k 2 + k 3) / 2
  | _ => (k 0 + k 1 + k 2 - k 3) / 2

/-- Uniform spatial frame-averaged dispersion equation over `N` spatial frames
    `R : Fin N → (Fin 4 → ℝ) → (Fin 4 → ℝ)` sharing a fixed global clock tick `dt > 0`. -/
noncomputable def frameAveragedClockEq {N : ℕ} (R : Fin N → (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (ω m dt : ℝ) (k : Fin 4 → ℝ) : Prop :=
  (4 / dt ^ 2) * (Real.sin (ω * dt / 2)) ^ 2 =
    (1 / (N : ℝ)) * ∑ j : Fin N, (m ^ 2 + normSq4 (R j k))

private theorem normSq4_hurwitzQ5Mul (k : Fin 4 → ℝ) :
    normSq4 (hurwitzQ5Mul k) = 5 * normSq4 k := by
  unfold normSq4
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [hurwitzQ5Mul, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
  ring

private theorem normSq4_hurwitzRot5Sq (k : Fin 4 → ℝ) :
    normSq4 (hurwitzRot5Sq k) = normSq4 k := by
  unfold normSq4
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [hurwitzRot5Sq, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
  ring

private theorem normSq4_hadamardFrameEven (k : Fin 4 → ℝ) :
    normSq4 (hadamardFrameEven k) = normSq4 k := by
  unfold normSq4
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [hadamardFrameEven, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
  ring

private theorem normSq4_hadamardFrameOdd (k : Fin 4 → ℝ) :
    normSq4 (hadamardFrameOdd k) = normSq4 k := by
  unfold normSq4
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [hadamardFrameOdd, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
  ring

private theorem quarticZ4Aniso_24cell_three_frame_average (k : Fin 4 → ℝ) :
    (quarticZ4Aniso k + quarticZ4Aniso (hadamardFrameEven k) +
      quarticZ4Aniso (hadamardFrameOdd k)) / 3 = (1 / 2 : ℝ) * normSq4 k ^ 2 := by
  unfold quarticZ4Aniso normSq4
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [hadamardFrameEven, hadamardFrameOdd, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin4_val_three]
  ring

private theorem dispD4Symbol_invariant_of_normSq4 (m : ℝ)
    (R : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (hR : ∀ k : Fin 4 → ℝ, normSq4 (R k) = normSq4 k)
    (k : Fin 4 → ℝ) :
    dispD4Symbol m (R k) = dispD4Symbol m k := by
  rw [dispD4Symbol_eq_isotropic, dispD4Symbol_eq_isotropic, hR k]

/-- Headline Theorem 5: Exact symmetry separation between spatial frame averaging and `(4+1)D`
    Lorentz boost restoration (whose restriction to any 3D spatial slice is `SO^+(3,1)`).
    (a) The norm-5 Hurwitz map `q_5 = 1 + 2i` scales Euclidean squared norm by exact factor `5`,
        its double step `R_{q5}^2 = (1/5) L_{-3 + 4i}` is an exact non-trivial `SO(4, ℚ)` rotation
        with first coordinate `(R_{q5}^2(1,0,0,0))_0 = -3/5 ≠ 1`, and the 24-cell three-frame
        orthogonal average `{I_4, H_4^+, H_4^-}` identically cancels `Z^4`'s `O(a^2)` quartic
        axial anisotropy `Q_{Z^4}(k) = ∑ k_μ^4` to the exact `O(4)` invariant `(1/2) |k|^4`;
    (b) On `D_4`, the quartic dispersion symbol `dispD4Symbol` is already invariant under every
        norm-preserving spatial rotation `R ∈ O(4)` (including `hurwitzRot5Sq`, `hadamardFrameEven`,
        and `hadamardFrameOdd`);
    (c) Persistent global-clock boost obstruction: for EVERY non-empty finite ensemble of spatial
        orthogonal frames `{R_j}_{j : Fin N}` (covering Hurwitz odometers, 24-cell averages, and
        spatial Poisson sprinklings) sharing a fixed clock tick `dt > 0`, the frame-averaged
        dispersion relation still forces `0 < ω^2 - |k|^2 - m^2` and `ω^2 - |k|^2 ≠ m^2` for every
        `ω > 0`, proving that canceling spatial directional LIV does not restore `SO^+(4,1)` (or
        3D-slice `SO^+(3,1)`) boost invariance without boost-covariant or local-recoil clock
        coupling `(γ m)(dt / γ) = m dt`. -/
theorem thm_ddll_foliation_averaging_spatial_cancellation_vs_boost_obstruction :
    (∀ k : Fin 4 → ℝ, normSq4 (hurwitzQ5Mul k) = 5 * normSq4 k) ∧
    (∀ k : Fin 4 → ℝ, normSq4 (hurwitzRot5Sq k) = normSq4 k) ∧
    (hurwitzRot5Sq kBoostWitness 0 = -(3 : ℝ) / 5 ∧
      hurwitzRot5Sq kBoostWitness 0 ≠ kBoostWitness 0) ∧
    (∀ k : Fin 4 → ℝ,
      normSq4 (hadamardFrameEven k) = normSq4 k ∧
      normSq4 (hadamardFrameOdd k) = normSq4 k ∧
      (quarticZ4Aniso k + quarticZ4Aniso (hadamardFrameEven k) +
        quarticZ4Aniso (hadamardFrameOdd k)) / 3 = (1 / 2 : ℝ) * normSq4 k ^ 2) ∧
    (∀ (m : ℝ) (R : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
      (∀ k : Fin 4 → ℝ, normSq4 (R k) = normSq4 k) →
      ∀ k : Fin 4 → ℝ, dispD4Symbol m (R k) = dispD4Symbol m k) ∧
    (∀ {N : ℕ}, 0 < N →
      ∀ (R : Fin N → (Fin 4 → ℝ) → (Fin 4 → ℝ)),
      (∀ (j : Fin N) (k : Fin 4 → ℝ), normSq4 (R j k) = normSq4 k) →
      ∀ (ω m dt : ℝ) (k : Fin 4 → ℝ),
      0 < ω → 0 < dt → frameAveragedClockEq R ω m dt k →
      0 < ω ^ 2 - normSq4 k - m ^ 2 ∧ ω ^ 2 - normSq4 k ≠ m ^ 2) ∧
    (∀ (γ m dt : ℝ), 0 < γ → (γ * m) * recoilClockStep dt γ = m * dt) := by
  refine ⟨normSq4_hurwitzQ5Mul, normSq4_hurwitzRot5Sq, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hurwitzRot5Sq, kBoostWitness, Fin.val_zero, Fin.val_one]
    constructor <;> norm_num
  · intro k
    exact ⟨normSq4_hadamardFrameEven k, normSq4_hadamardFrameOdd k,
      quarticZ4Aniso_24cell_three_frame_average k⟩
  · intro m R hR k
    exact dispD4Symbol_invariant_of_normSq4 m R hR k
  · intro N hN R hOrth ω m dt k hω hdt hEq
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hSumConst :
        (∑ j : Fin N, (m ^ 2 + normSq4 (R j k))) = (N : ℝ) * (m ^ 2 + normSq4 k) := by
      have hCon :
          (∑ j : Fin N, (m ^ 2 + normSq4 (R j k))) = ∑ _j : Fin N, (m ^ 2 + normSq4 k) :=
        Finset.sum_congr rfl fun j _ => by rw [hOrth j k]
      rw [hCon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hAvg :
        (1 / (N : ℝ)) * (∑ j : Fin N, (m ^ 2 + normSq4 (R j k))) = m ^ 2 + normSq4 k := by
      rw [hSumConst]
      calc
        (1 / (N : ℝ)) * ((N : ℝ) * (m ^ 2 + normSq4 k)) =
            ((N : ℝ) / (N : ℝ)) * (m ^ 2 + normSq4 k) := by ring
        _ = 1 * (m ^ 2 + normSq4 k) := by rw [div_self hNne]
        _ = m ^ 2 + normSq4 k := by ring
    unfold frameAveragedClockEq at hEq
    rw [hAvg] at hEq
    have hProd : 0 < ω * dt := mul_pos hω hdt
    have hLt := four_sin_sq_half_lt_sq (ω * dt) hProd
    have hdtSq : 0 < dt ^ 2 := sq_pos_of_pos hdt
    have hDiv : (4 / dt ^ 2) * (Real.sin (ω * dt / 2)) ^ 2 < ω ^ 2 := by
      have hRewrite :
          (4 / dt ^ 2) * (Real.sin (ω * dt / 2)) ^ 2 =
            (4 * (Real.sin (ω * dt / 2)) ^ 2) / dt ^ 2 := by ring
      rw [hRewrite, div_lt_iff₀ hdtSq]
      have hSq : ω ^ 2 * dt ^ 2 = (ω * dt) ^ 2 := by ring
      rw [hSq]
      exact hLt
    constructor
    · linarith
    · linarith
  · exact thm_ddll_honest_scope_and_recoil_coupling_requirement.1

end D4DynamicalLorentzLocking
end Work
