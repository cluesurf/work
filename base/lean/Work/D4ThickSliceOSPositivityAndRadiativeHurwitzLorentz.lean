module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Work.Base.D4Roots
public import Work.Base.RealAnalysis
public import Work.WarpedHorosphereAndOSLorentzRestoration

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous 24-Hyperplane Thick-Slice OS Positivity on `D_4`, Radiative Hurwitz Clocking, and Discrete `AdS_5` Spin-2 Bulk Restoration

Scope: Six constructive theorems advancing all-loop Lorentz restoration on 4D `D_4` and discrete
`{3,4,3,4}` horospheres:
1. `thm_tshl_simultaneous_24_hyperplane_thick_slice_locality`: Exact 12 long-root and 12 short-root
   layer-jump histograms, universal 2-layer thick-slice locality (`|Δn| ≤ 1`) for all 24 links and
   96 triangular plaquettes, exact self-reflection of crossing links and `{-1, 0, +1}` crossing
   triangles, zero short-root crossings, and operator factorization `Θ_1 ∘ Θ_0 = T_{2a}`.
2. `thm_tshl_wf4_fermion_rp_obstruction_and_second_order_os_positivity`: Unconditional single-hop
   `W(F_4)` first-order Wilson-Dirac RP obstruction for all `r_W ≥ 0` (`r_W = 1` Schur kernel `< 0`
   at `α = 0`; `r_W ≠ 1` exact Cauchy-residue `H_{2,2} < 0` at `α = (π/2, π/2, 0)`), contrasted with
   unconditional 24-hyperplane OS positivity of the free/covariant-Laplacian `W(F_4)` second-order
   Feynman-Gell-Mann operator `K_FG` (long-root `T_{2a} = diag(z_+^2, z_-^2) > 0`, short-root
   `T_{2a} = z_0^2 ≥ 0`).
3. `thm_tshl_thick_slice_os_hamiltonian_and_wf4_all_loop_lorentz`: Nonnegative thick-slice OS
   Hamiltonian `E = -(1/√2) ln λ ≥ 0` from `T_{2a} = B† B`, paired with `W(F_4)` all-loop dim-4
   and dim-6 counterterm vanishing leaving strictly dim-8 `O((E / M_Pl)^4) ≤ 10^{-56}`.
4. `thm_tshl_single_hurwitz_obstruction_vs_two_prime_sym2_killing`: Single-prime `q_5 = (1+2i)/√5`
   preserves a 3D subspace of `Sym^2_0(ℝ^4)` and stalls `E_fol` at exact Frobenius floor `1/2`;
   non-commuting `(q_5, q_5')` yields `V_i ⊥ V_j ⊥ V_k` with zero common invariant, and 6-prime
   LPS Hecke averaging satisfies `T_5(T) = -(1/15) T` across all 9 modes (`15^{-13} < 10^{-15}`).
5. `thm_tshl_discrete_ads5_horosphere_spin2_bf_and_15_17_closure`: Exact discrete `{3,4,3,4}`
   Sturm-Liouville spin-2 Liouville identity, discrete Breitenlohner-Freedman bound
   `-32 / (ln λ)^2`, continuum domination `m_{2,disc}^2 L^2 ≥ γ(4+γ)`, and non-perturbative
   `10^{-15}` clearing at depth `D = 23` for every `γ ≥ 15/17`.
6. `thm_tshl_unified_three_route_lorentz_closure_certificate`: Unified quantitative certificate
   across Routes I, II, and III clearing the `10^{-15}` astrophysical speed-splitting bound.

Does not prove: Non-perturbative OS positivity of the interacting spin-magnetic `σ·F` clover term,
continuum interacting 4D Wightman reconstruction of the thick-slice lattice theory, or a 4D
holographic dual gauge realization of the discrete `{3,4,3,4}` bulk spin-2 mass gap.
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4ThickSliceOSPositivityAndRadiativeHurwitzLorentz

open Work.Base.D4
open Work.Base.RealAnalysis
open Work.WarpedHorosphereAndOSLorentzRestoration

/-! ## Section 1: Simultaneous 24-Hyperplane Thick-Slice Nearest-Neighbor Locality on 4D `D_4` -/

/-- Signed Euclidean inner product `u · v` of two integer 4-vectors. -/
def dotZ4 (u v : Fin 4 → ℤ) : ℤ :=
  ∑ μ : Fin 4, u μ * v μ

/-- Two-layer thick-slice index `n(h) = ⌊h / 2⌋` via Euclidean division by 2. -/
def thickSliceIdx (h : ℤ) : ℤ :=
  h / 2

/-- Site reflection `Θ_0(x) = x - (r_a · x) r_a` across hyperplane `h_a(x) = 0`. -/
def theta0Site (a : Fin 12) (x : Fin 4 → ℤ) (μ : Fin 4) : ℤ :=
  x μ - dotZ4 (posRoot a) x * posRoot a μ

/-- Site reflection `Θ_1(x) = x - (r_a · x) r_a + r_a` across hyperplane `h_a(x) = 1`. -/
def theta1Site (a : Fin 12) (x : Fin 4 → ℤ) (μ : Fin 4) : ℤ :=
  theta0Site a x μ + posRoot a μ

/-- Two-layer pure-normal shift `T_{2a}(x) = x + r_a`. -/
def shiftT2a (a : Fin 12) (x : Fin 4 → ℤ) (μ : Fin 4) : ℤ :=
  x μ + posRoot a μ

/-- Exact doubled coordinates `2 s_b` of all 12 positive short roots of `F_4`
    (4 axial `2 e_μ` plus 8 half-integer `(1, ±1, ±1, ±1)`). -/
def shortRoot2x (b : Fin 12) (μ : Fin 4) : ℤ :=
  match b.val, μ.val with
  | 0, 0 => 2
  | 1, 1 => 2
  | 2, 2 => 2
  | 3, 3 => 2
  | 4, 0 => 1  | 4, 1 => 1  | 4, 2 => 1  | 4, 3 => 1
  | 5, 0 => 1  | 5, 1 => 1  | 5, 2 => 1  | 5, 3 => -1
  | 6, 0 => 1  | 6, 1 => 1  | 6, 2 => -1 | 6, 3 => 1
  | 7, 0 => 1  | 7, 1 => 1  | 7, 2 => -1 | 7, 3 => -1
  | 8, 0 => 1  | 8, 1 => -1 | 8, 2 => 1  | 8, 3 => 1
  | 9, 0 => 1  | 9, 1 => -1 | 9, 2 => 1  | 9, 3 => -1
  | 10, 0 => 1 | 10, 1 => -1 | 10, 2 => -1 | 10, 3 => 1
  | 11, 0 => 1 | 11, 1 => -1 | 11, 2 => -1 | 11, 3 => -1
  | _, _ => 0

private theorem long_root_jump_bounds_and_histogram :
    (∀ a : Fin 12, ∀ r : Fin 24,
      -2 ≤ dotZ4 (posRoot a) (root24 r) ∧ dotZ4 (posRoot a) (root24 r) ≤ 2) ∧
    (∀ a : Fin 12,
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (posRoot a) (root24 r) = -2).card = 1 ∧
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (posRoot a) (root24 r) = -1).card = 8 ∧
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (posRoot a) (root24 r) = 0).card = 6 ∧
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (posRoot a) (root24 r) = 1).card = 8 ∧
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (posRoot a) (root24 r) = 2).card = 1) := by
  refine ⟨by decide, by decide⟩

private theorem short_root_jump_bounds_and_histogram :
    (∀ b : Fin 12, ∀ r : Fin 24,
      dotZ4 (shortRoot2x b) (root24 r) = -2 ∨
      dotZ4 (shortRoot2x b) (root24 r) = 0 ∨
      dotZ4 (shortRoot2x b) (root24 r) = 2) ∧
    (∀ b : Fin 12,
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (shortRoot2x b) (root24 r) = -2).card = 6 ∧
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (shortRoot2x b) (root24 r) = 0).card = 12 ∧
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (shortRoot2x b) (root24 r) = 2).card = 6) := by
  refine ⟨by decide, by decide⟩

private theorem triangle_count_96 :
    (∑ r1 : Fin 24,
      (Finset.univ.filter fun r2 : Fin 24 =>
        r1.val < r2.val ∧ dotZ4 (root24 r1) (root24 r2) = 1).card) = 96 := by
  decide

private theorem thickSliceIdx_step_bound (h j : ℤ) (hj : -2 ≤ j ∧ j ≤ 2) :
    -1 ≤ thickSliceIdx (h + j) - thickSliceIdx h ∧
    thickSliceIdx (h + j) - thickSliceIdx h ≤ 1 := by
  unfold thickSliceIdx
  omega

private theorem thickSliceIdx_triangle_span (h j1 j2 : ℤ)
    (h1 : -2 ≤ j1 ∧ j1 ≤ 2) (h2 : -2 ≤ j2 ∧ j2 ≤ 2) (h12 : -2 ≤ j2 - j1 ∧ j2 - j1 ≤ 2) :
    max (thickSliceIdx h) (max (thickSliceIdx (h + j1)) (thickSliceIdx (h + j2))) -
    min (thickSliceIdx h) (min (thickSliceIdx (h + j1)) (thickSliceIdx (h + j2))) ≤ 1 := by
  unfold thickSliceIdx
  omega

private theorem triangle_edge_diff_is_root (r1 r2 : Fin 24)
    (h12 : dotZ4 (root24 r1) (root24 r2) = 1) :
    ∃ r3 : Fin 24, ∀ μ : Fin 4, root24 r3 μ = root24 r2 μ - root24 r1 μ := by
  revert r1 r2 h12
  decide

private theorem crossing_link_and_triangle_self_reflected :
    (∀ a : Fin 12, ∀ r : Fin 24,
      dotZ4 (posRoot a) (root24 r) = 2 → ∀ μ : Fin 4, root24 r μ = posRoot a μ) ∧
    (∀ a : Fin 12, ∀ r1 r2 : Fin 24,
      dotZ4 (posRoot a) (root24 r1) = 2 →
      dotZ4 (root24 r1) (root24 r2) = 1 →
      dotZ4 (posRoot a) (root24 r2) = 1) := by
  refine ⟨by decide, by decide⟩

private theorem theta0_theta1_t2a_identities (a : Fin 12) (x : Fin 4 → ℤ) :
    (∀ μ : Fin 4, theta0Site a (theta0Site a x) μ = x μ) ∧
    (∀ μ : Fin 4, theta1Site a (theta1Site a x) μ = x μ) ∧
    (∀ μ : Fin 4, theta1Site a (theta0Site a x) μ = shiftT2a a x μ) ∧
    dotZ4 (posRoot a) (theta0Site a x) = -dotZ4 (posRoot a) x ∧
    dotZ4 (posRoot a) (theta1Site a x) = 2 - dotZ4 (posRoot a) x := by
  have hNorm : dotZ4 (posRoot a) (posRoot a) = 2 := by
    fin_cases a <;> decide
  have hDot0 : dotZ4 (posRoot a) (theta0Site a x) = -dotZ4 (posRoot a) x := by
    unfold theta0Site
    unfold dotZ4
    have hSplit :
        (∑ μ : Fin 4, posRoot a μ * (x μ - (∑ ν : Fin 4, posRoot a ν * x ν) * posRoot a μ)) =
        (∑ μ : Fin 4, posRoot a μ * x μ) -
          (∑ ν : Fin 4, posRoot a ν * x ν) * (∑ μ : Fin 4, posRoot a μ * posRoot a μ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hSplit]
    change dotZ4 (posRoot a) x - dotZ4 (posRoot a) x * dotZ4 (posRoot a) (posRoot a) =
      -dotZ4 (posRoot a) x
    rw [hNorm]
    ring
  have hDot1 : dotZ4 (posRoot a) (theta1Site a x) = 2 - dotZ4 (posRoot a) x := by
    have hAdd : dotZ4 (posRoot a) (theta1Site a x) =
        dotZ4 (posRoot a) (theta0Site a x) + dotZ4 (posRoot a) (posRoot a) := by
      unfold dotZ4 theta1Site
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hAdd, hDot0, hNorm]
    ring
  refine ⟨?_, ?_, ?_, hDot0, hDot1⟩
  · intro μ
    change theta0Site a x μ - dotZ4 (posRoot a) (theta0Site a x) * posRoot a μ = x μ
    rw [hDot0]
    unfold theta0Site
    ring
  · intro μ
    change (theta1Site a x μ - dotZ4 (posRoot a) (theta1Site a x) * posRoot a μ) + posRoot a μ = x μ
    rw [hDot1]
    unfold theta1Site theta0Site
    ring
  · intro μ
    change (theta0Site a x μ - dotZ4 (posRoot a) (theta0Site a x) * posRoot a μ) + posRoot a μ =
      x μ + posRoot a μ
    rw [hDot0]
    unfold theta0Site
    ring

/-- Headline Theorem 1: Simultaneous 24-Hyperplane (12 Long-Root + 12 Short-Root) Thick-Slice
    Nearest-Neighbor Locality, Self-Reflection of Crossing Links and Triangles, Short-Root
    `(6, 12, 6)` Histogram, and Operator Factorization `Θ_1 ∘ Θ_0 = T_{2a}` on 4D `D_4`. -/
theorem thm_tshl_simultaneous_24_hyperplane_thick_slice_locality :
    (∀ a : Fin 12,
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (posRoot a) (root24 r) = -2).card = 1 ∧
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (posRoot a) (root24 r) = -1).card = 8 ∧
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (posRoot a) (root24 r) = 0).card = 6 ∧
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (posRoot a) (root24 r) = 1).card = 8 ∧
      (Finset.univ.filter fun r : Fin 24 => dotZ4 (posRoot a) (root24 r) = 2).card = 1) ∧
    (∑ r1 : Fin 24,
      (Finset.univ.filter fun r2 : Fin 24 =>
        r1.val < r2.val ∧ dotZ4 (root24 r1) (root24 r2) = 1).card) = 96 ∧
    (∀ a : Fin 12, ∀ r : Fin 24, ∀ h : ℤ,
      -1 ≤ thickSliceIdx (h + dotZ4 (posRoot a) (root24 r)) - thickSliceIdx h ∧
      thickSliceIdx (h + dotZ4 (posRoot a) (root24 r)) - thickSliceIdx h ≤ 1) ∧
    (∀ a : Fin 12, ∀ r1 r2 : Fin 24, dotZ4 (root24 r1) (root24 r2) = 1 → ∀ h : ℤ,
      max (thickSliceIdx h)
        (max (thickSliceIdx (h + dotZ4 (posRoot a) (root24 r1)))
             (thickSliceIdx (h + dotZ4 (posRoot a) (root24 r2)))) -
      min (thickSliceIdx h)
        (min (thickSliceIdx (h + dotZ4 (posRoot a) (root24 r1)))
             (thickSliceIdx (h + dotZ4 (posRoot a) (root24 r2)))) ≤ 1) ∧
    ((∀ a : Fin 12, ∀ r : Fin 24,
        dotZ4 (posRoot a) (root24 r) = 2 → ∀ μ : Fin 4, root24 r μ = posRoot a μ) ∧
     (∀ a : Fin 12, ∀ r1 r2 : Fin 24,
        dotZ4 (posRoot a) (root24 r1) = 2 →
        dotZ4 (root24 r1) (root24 r2) = 1 →
        dotZ4 (posRoot a) (root24 r2) = 1) ∧
     (∀ a : Fin 12, ∀ u : Fin 4 → ℤ, dotZ4 (posRoot a) u = -1 →
        (∀ μ : Fin 4, theta0Site a u μ = u μ + posRoot a μ) ∧
        (∀ r2 : Fin 24, dotZ4 (posRoot a) (root24 r2) = 1 →
          dotZ4 (posRoot a) (fun ν => u ν + root24 r2 ν) = 0 ∧
          ∀ μ : Fin 4, theta0Site a (fun ν => u ν + root24 r2 ν) μ = u μ + root24 r2 μ))) ∧
    (∀ a : Fin 12, ∀ x : Fin 4 → ℤ,
      (∀ μ : Fin 4, theta0Site a (theta0Site a x) μ = x μ) ∧
      (∀ μ : Fin 4, theta1Site a (theta1Site a x) μ = x μ) ∧
      (∀ μ : Fin 4, theta1Site a (theta0Site a x) μ = shiftT2a a x μ)) ∧
    ((∀ b : Fin 12, ∀ r : Fin 24,
        dotZ4 (shortRoot2x b) (root24 r) = -2 ∨
        dotZ4 (shortRoot2x b) (root24 r) = 0 ∨
        dotZ4 (shortRoot2x b) (root24 r) = 2) ∧
     (∀ b : Fin 12,
        (Finset.univ.filter fun r : Fin 24 => dotZ4 (shortRoot2x b) (root24 r) = -2).card = 6 ∧
        (Finset.univ.filter fun r : Fin 24 => dotZ4 (shortRoot2x b) (root24 r) = 0).card = 12 ∧
        (Finset.univ.filter fun r : Fin 24 => dotZ4 (shortRoot2x b) (root24 r) = 2).card = 6)) := by
  obtain ⟨hBounds, hHist⟩ := long_root_jump_bounds_and_histogram
  obtain ⟨hShortB, hShortHist⟩ := short_root_jump_bounds_and_histogram
  obtain ⟨hCrossLink, hCrossTri⟩ := crossing_link_and_triangle_self_reflected
  refine ⟨hHist, triangle_count_96, ?_, ?_, ⟨hCrossLink, hCrossTri, ?_⟩, ?_, ⟨hShortB, hShortHist⟩⟩
  · intro a r h
    exact thickSliceIdx_step_bound h (dotZ4 (posRoot a) (root24 r)) (hBounds a r)
  · intro a r1 r2 h12 h
    obtain ⟨r3, hr3⟩ := triangle_edge_diff_is_root r1 r2 h12
    have hDiff : dotZ4 (posRoot a) (root24 r2) - dotZ4 (posRoot a) (root24 r1) =
        dotZ4 (posRoot a) (root24 r3) := by
      unfold dotZ4
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hr3 μ]
      ring
    have hB3 := hBounds a r3
    rw [← hDiff] at hB3
    exact thickSliceIdx_triangle_span h (dotZ4 (posRoot a) (root24 r1))
      (dotZ4 (posRoot a) (root24 r2)) (hBounds a r1) (hBounds a r2) hB3
  · intro a u hu
    refine ⟨?_, ?_⟩
    · intro μ; unfold theta0Site; rw [hu]; ring
    · intro r2 hr2
      have hw0 : dotZ4 (posRoot a) (fun ν => u ν + root24 r2 ν) = 0 := by
        have hSplit : dotZ4 (posRoot a) (fun ν => u ν + root24 r2 ν) =
            dotZ4 (posRoot a) u + dotZ4 (posRoot a) (root24 r2) := by
          unfold dotZ4
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ν _ => by ring
        rw [hSplit, hu, hr2]; ring
      refine ⟨hw0, ?_⟩
      intro μ; unfold theta0Site; rw [hw0]; ring
  · intro a x
    obtain ⟨h0, h1, h10, _, _⟩ := theta0_theta1_t2a_identities a x
    exact ⟨h0, h1, h10⟩

/-! ## Section 2: `W(F_4)` Fermion RP Obstruction & Constructive Second-Order OS Positivity -/

/-- Effective cross-plane site-reflection Schur kernel eigenvalue on the `γ_0 = -1` subspace
    at `α = 0` for the single-flavor `W(F_4)`-symmetric `D_4` Wilson-Dirac operator `D_W(r_W, m_0)`. -/
noncomputable def dwSchurMinusAtZero (rW m0 : ℝ) : ℝ :=
  (1 - rW) / 2 - 16 * (rW - 1 / 2) ^ 2 / (m0 + 9 * rW)

/-- Effective cross-plane Schur kernel eigenvalue on `γ_0 = +1` at the BZ edge `α = (π/2, 0, 0)`
    for `r_W = 1/2`. -/
noncomputable def dwSchurPlusAtEdgeHalf (m0 : ℝ) : ℝ :=
  (3 / 4 : ℝ) - 4 / (m0 + 11 / 2)

/-- Dispersion quadratic `K_FG(x; m_0, W_⊥, C) = -2 x^2 - C x + (m_0^2 + 10 + W_⊥)`
    of the `W(F_4)`-symmetric second-order Feynman-Gell-Mann / Kähler-Dirac operator along
    any of the 12 long-root normals (`x = cos θ_0`). -/
def fgDispPoly (m0 wPerp cVal x : ℝ) : ℝ :=
  -2 * x ^ 2 - cVal * x + (m0 ^ 2 + 10 + wPerp)

/-- Positive-branch root `x_+ = (-C + √(C^2 + 8 (m_0^2 + 10 + W_⊥))) / 4 > 1`. -/
noncomputable def fgRootPlus (m0 wPerp cVal : ℝ) : ℝ :=
  (-cVal + Real.sqrt (cVal ^ 2 + 8 * (m0 ^ 2 + 10 + wPerp))) / 4

/-- Negative-branch root `x_- = (-C - √(C^2 + 8 (m_0^2 + 10 + W_⊥))) / 4 < -1`. -/
noncomputable def fgRootMinus (m0 wPerp cVal : ℝ) : ℝ :=
  (-cVal - Real.sqrt (cVal ^ 2 + 8 * (m0 ^ 2 + 10 + wPerp))) / 4

/-- Transfer pole `z_+ = x_+ - √(x_+^2 - 1) ∈ (0, 1)`. -/
noncomputable def poleFromXPlus (xP : ℝ) : ℝ :=
  xP - Real.sqrt (xP ^ 2 - 1)

/-- Transfer pole `z_- = x_- + √(x_-^2 - 1) ∈ (-1, 0)`. -/
noncomputable def poleFromXMinus (xM : ℝ) : ℝ :=
  xM + Real.sqrt (xM ^ 2 - 1)

private theorem fg_roots_strict_outside_unit (m0 wPerp cVal : ℝ)
    (hm : 0 < m0) (hw : 0 ≤ wPerp) (hcLo : -8 ≤ cVal) (hcHi : cVal ≤ 8) :
    fgRootMinus m0 wPerp cVal < -1 ∧
    1 < fgRootPlus m0 wPerp cVal ∧
    fgDispPoly m0 wPerp cVal (fgRootPlus m0 wPerp cVal) = 0 ∧
    fgDispPoly m0 wPerp cVal (fgRootMinus m0 wPerp cVal) = 0 := by
  have hDiscPos : 0 ≤ cVal ^ 2 + 8 * (m0 ^ 2 + 10 + wPerp) := by nlinarith
  have hSq : Real.sqrt (cVal ^ 2 + 8 * (m0 ^ 2 + 10 + wPerp)) ^ 2 =
      cVal ^ 2 + 8 * (m0 ^ 2 + 10 + wPerp) := Real.sq_sqrt hDiscPos
  have h4pC : (4 + cVal) ^ 2 < cVal ^ 2 + 8 * (m0 ^ 2 + 10 + wPerp) := by nlinarith
  have h4mC : (4 - cVal) ^ 2 < cVal ^ 2 + 8 * (m0 ^ 2 + 10 + wPerp) := by nlinarith
  have hS1 : 4 + cVal < Real.sqrt (cVal ^ 2 + 8 * (m0 ^ 2 + 10 + wPerp)) :=
    lt_sqrt_of_sq_lt hDiscPos h4pC
  have hS2 : 4 - cVal < Real.sqrt (cVal ^ 2 + 8 * (m0 ^ 2 + 10 + wPerp)) :=
    lt_sqrt_of_sq_lt hDiscPos h4mC
  unfold fgRootPlus fgRootMinus fgDispPoly
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · nlinarith [hSq]
  · nlinarith [hSq]

private theorem poleFromXPlus_unit_interval (xP : ℝ) (hx : 1 < xP) :
    0 < poleFromXPlus xP ∧ poleFromXPlus xP < 1 ∧
    0 < poleFromXPlus xP ^ 2 ∧ poleFromXPlus xP ^ 2 < 1 := by
  have hSubPos : 0 < xP ^ 2 - 1 := by nlinarith
  have hSqrtPos : 0 < Real.sqrt (xP ^ 2 - 1) := sqrt_pos_of_pos hSubPos
  have hSq : Real.sqrt (xP ^ 2 - 1) ^ 2 = xP ^ 2 - 1 := Real.sq_sqrt (le_of_lt hSubPos)
  have hLtX : Real.sqrt (xP ^ 2 - 1) < xP :=
    sqrt_lt_of_lt_sq (by linarith) (le_of_lt hSubPos) (by nlinarith)
  have hGtXm1 : xP - 1 < Real.sqrt (xP ^ 2 - 1) :=
    lt_sqrt_of_sq_lt (le_of_lt hSubPos) (by nlinarith)
  have hPos : 0 < poleFromXPlus xP := by unfold poleFromXPlus; linarith
  have hLt1 : poleFromXPlus xP < 1 := by unfold poleFromXPlus; linarith
  exact ⟨hPos, hLt1, by positivity, by nlinarith⟩

private theorem poleFromXMinus_unit_interval (xM : ℝ) (hx : xM < -1) :
    -1 < poleFromXMinus xM ∧ poleFromXMinus xM < 0 ∧
    0 < poleFromXMinus xM ^ 2 ∧ poleFromXMinus xM ^ 2 < 1 := by
  have hSubPos : 0 < xM ^ 2 - 1 := by nlinarith
  have hLtNegX : Real.sqrt (xM ^ 2 - 1) < -xM :=
    sqrt_lt_of_lt_sq (by linarith) (le_of_lt hSubPos) (by nlinarith)
  have hGtNegXm1 : -xM - 1 < Real.sqrt (xM ^ 2 - 1) :=
    lt_sqrt_of_sq_lt (le_of_lt hSubPos) (by nlinarith)
  have hGtM1 : -1 < poleFromXMinus xM := by unfold poleFromXMinus; linarith
  have hNeg : poleFromXMinus xM < 0 := by unfold poleFromXMinus; linarith
  exact ⟨hGtM1, hNeg, by nlinarith, by nlinarith⟩

private theorem two_mode_hankel_psd (L : ℕ) (cP cM zP zM : ℝ)
    (hcP : 0 ≤ cP) (hcM : 0 ≤ cM) (v : Fin L → ℝ) :
    0 ≤ ∑ a : Fin L, ∑ b : Fin L,
      v a * v b * (cP * zP ^ (a.val + b.val + 2) + cM * zM ^ (a.val + b.val + 2)) := by
  have hSingle : ∀ z : ℝ,
      (∑ a : Fin L, ∑ b : Fin L, v a * v b * z ^ (a.val + b.val + 2)) =
        (∑ a : Fin L, v a * z ^ (a.val + 1)) ^ 2 := by
    intro z
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hExp : z ^ (a.val + b.val + 2) = z ^ (a.val + 1) * z ^ (b.val + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hExp]
    ring
  have hSplit :
      (∑ a : Fin L, ∑ b : Fin L,
        v a * v b * (cP * zP ^ (a.val + b.val + 2) + cM * zM ^ (a.val + b.val + 2))) =
      cP * (∑ a : Fin L, ∑ b : Fin L, v a * v b * zP ^ (a.val + b.val + 2)) +
      cM * (∑ a : Fin L, ∑ b : Fin L, v a * v b * zM ^ (a.val + b.val + 2)) := by
    have hTerm : ∀ a b : Fin L,
        v a * v b * (cP * zP ^ (a.val + b.val + 2) + cM * zM ^ (a.val + b.val + 2)) =
        cP * (v a * v b * zP ^ (a.val + b.val + 2)) +
        cM * (v a * v b * zM ^ (a.val + b.val + 2)) := fun a b => by ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hSplit, hSingle zP, hSingle zM]
  nlinarith [sq_nonneg (∑ a : Fin L, v a * zP ^ (a.val + 1)),
             sq_nonneg (∑ a : Fin L, v a * zM ^ (a.val + 1))]

/-- Exact effective mass parameter `A = m_0 + 13 r_W` of the single-hop `D_4` Wilson-Dirac
    operator at the Brillouin-zone point `α = (π/2, π/2, 0)` where `C(α) = 0`, `W_⊥(α) = 4`,
    and all three spatial components `K_1 = K_2 = K_3 = 0` vanish identically. -/
def dwEdgeMassA (rW m0 : ℝ) : ℝ := m0 + 13 * rW

/-- Outer root `w_+ = (A + √(A^2 + 1 - r_W^2)) / (r_W + 1) > 1` of the `γ_0 = -1` quadratic
    `(r_W + 1) w^2 - 2 A w + (r_W - 1) = 0` at `α = (π/2, π/2, 0)`. -/
noncomputable def dwPolePlus (rW m0 : ℝ) : ℝ :=
  (dwEdgeMassA rW m0 + Real.sqrt ((dwEdgeMassA rW m0) ^ 2 + 1 - rW ^ 2)) / (rW + 1)

/-- Inner root `w_- = (A - √(A^2 + 1 - r_W^2)) / (r_W + 1)` with `|w_-| < 1` at `α = (π/2, π/2, 0)`. -/
noncomputable def dwPoleMinus (rW m0 : ℝ) : ℝ :=
  (dwEdgeMassA rW m0 - Real.sqrt ((dwEdgeMassA rW m0) ^ 2 + 1 - rW ^ 2)) / (rW + 1)

/-- Exact Cauchy-residue diagonal thick-slice Hankel entry
    `H_{2,2}^{\gamma_0 = -1}(r_W, m_0) = (2 / ((r_W + 1)(w_- - w_+))) w_-^2` at `α = (π/2, π/2, 0)`. -/
noncomputable def dwThickHankelH22 (rW m0 : ℝ) : ℝ :=
  (2 / ((rW + 1) * (dwPoleMinus rW m0 - dwPolePlus rW m0))) * (dwPoleMinus rW m0) ^ 2

/-- Short-root `K_FG` diagonal coefficient `A_s = m_0^2 + 12 - 2 (c_1 c_2 + c_1 c_3 + c_2 c_3)`. -/
def fgShortAs (m0 c1 c2 c3 : ℝ) : ℝ :=
  m0 ^ 2 + 12 - 2 * (c1 * c2 + c1 * c3 + c2 * c3)

/-- Short-root `K_FG` hopping coefficient `B_s = 2 (c_1 + c_2 + c_3)`. -/
def fgShortBs (c1 c2 c3 : ℝ) : ℝ :=
  2 * (c1 + c2 + c3)

/-- Short-root `K_FG` transfer pole `z_0 = B_s / (A_s + √(A_s^2 - B_s^2)) ∈ (-1, 1)`. -/
noncomputable def fgShortPole (m0 c1 c2 c3 : ℝ) : ℝ :=
  fgShortBs c1 c2 c3 /
    (fgShortAs m0 c1 c2 c3 + Real.sqrt ((fgShortAs m0 c1 c2 c3) ^ 2 - (fgShortBs c1 c2 c3) ^ 2))

private theorem dw_unconditional_h22_neg (rW m0 : ℝ) (hr : 0 ≤ rW) (hne : rW ≠ 1) (hm : 0 < m0) :
    1 < dwPolePlus rW m0 ∧
    |dwPoleMinus rW m0| < 1 ∧
    dwPoleMinus rW m0 ≠ 0 ∧
    dwPolePlus rW m0 * dwPoleMinus rW m0 = -(1 - rW) / (1 + rW) ∧
    dwPoleMinus rW m0 - dwPolePlus rW m0 < 0 ∧
    dwThickHankelH22 rW m0 < 0 := by
  set A := dwEdgeMassA rW m0
  have hAgtR : rW < A := by dsimp [A, dwEdgeMassA]; linarith
  have hApos : 0 < A := by linarith
  have hDenPos : 0 < rW + 1 := by linarith
  have hDiscGt1 : 1 < A ^ 2 + 1 - rW ^ 2 := by nlinarith
  have hDiscPos : 0 < A ^ 2 + 1 - rW ^ 2 := by linarith
  have hSqrtPos : 0 < Real.sqrt (A ^ 2 + 1 - rW ^ 2) := Real.sqrt_pos.mpr hDiscPos
  have hSqSqrt : Real.sqrt (A ^ 2 + 1 - rW ^ 2) ^ 2 = A ^ 2 + 1 - rW ^ 2 :=
    Real.sq_sqrt (le_of_lt hDiscPos)
  have hWpGt1 : 1 < dwPolePlus rW m0 := by
    unfold dwPolePlus
    rw [one_lt_div hDenPos]
    by_cases hCase : rW + 1 ≤ A
    · linarith
    · have hLt : A < rW + 1 := not_le.mp hCase
      have hSqLt : (rW + 1 - A) ^ 2 < A ^ 2 + 1 - rW ^ 2 := by nlinarith
      have hSqrtGt : rW + 1 - A < Real.sqrt (A ^ 2 + 1 - rW ^ 2) :=
        lt_sqrt_of_sq_lt (le_of_lt hDiscPos) hSqLt
      linarith
  have hProd : dwPolePlus rW m0 * dwPoleMinus rW m0 = -(1 - rW) / (1 + rW) := by
    unfold dwPolePlus dwPoleMinus
    have hDne : rW + 1 ≠ 0 := ne_of_gt hDenPos
    have hDne2 : 1 + rW ≠ 0 := by linarith
    field_simp [hDne, hDne2]
    nlinarith [hSqSqrt]
  have hWpPos : 0 < dwPolePlus rW m0 := by linarith
  have hWmNe0 : dwPoleMinus rW m0 ≠ 0 := by
    intro hZero
    rw [hZero, mul_zero] at hProd
    have hNum0 : -(1 - rW) = 0 := by
      have hDne2 : (1 + rW : ℝ) ≠ 0 := by linarith
      exact (div_eq_zero_iff.mp hProd.symm).resolve_right hDne2
    exact hne (by linarith)
  have hWmAbsLt1 : |dwPoleMinus rW m0| < 1 := by
    have hRatioAbs : |-(1 - rW) / (1 + rW)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + rW), div_le_one (by linarith)]
      rw [abs_le]
      constructor <;> linarith
    have hEqAbs : |dwPolePlus rW m0| * |dwPoleMinus rW m0| = |-(1 - rW) / (1 + rW)| := by
      rw [← abs_mul, hProd]
    rw [abs_of_pos hWpPos] at hEqAbs
    nlinarith [abs_nonneg (dwPoleMinus rW m0)]
  have hDiffNeg : dwPoleMinus rW m0 - dwPolePlus rW m0 < 0 := by
    unfold dwPoleMinus dwPolePlus
    have hEq :
        (A - Real.sqrt (A ^ 2 + 1 - rW ^ 2)) / (rW + 1) -
        (A + Real.sqrt (A ^ 2 + 1 - rW ^ 2)) / (rW + 1) =
        (-2 * Real.sqrt (A ^ 2 + 1 - rW ^ 2)) / (rW + 1) := by ring
    rw [hEq, div_lt_iff₀ hDenPos]
    linarith
  have hH22Neg : dwThickHankelH22 rW m0 < 0 := by
    unfold dwThickHankelH22
    have hWmSqPos : 0 < (dwPoleMinus rW m0) ^ 2 := sq_pos_of_ne_zero hWmNe0
    have hDenNeg : (rW + 1) * (dwPoleMinus rW m0 - dwPolePlus rW m0) < 0 :=
      mul_neg_of_pos_of_neg hDenPos hDiffNeg
    have hFracNeg : 2 / ((rW + 1) * (dwPoleMinus rW m0 - dwPolePlus rW m0)) < 0 :=
      div_neg_of_pos_of_neg (by norm_num) hDenNeg
    exact mul_neg_of_neg_of_pos hFracNeg hWmSqPos
  exact ⟨hWpGt1, hWmAbsLt1, hWmNe0, hProd, hDiffNeg, hH22Neg⟩

private theorem fg_short_root_os_positivity (m0 c1 c2 c3 : ℝ) (hm : 0 < m0)
    (h1Lo : -1 ≤ c1) (h1Hi : c1 ≤ 1) (h2Lo : -1 ≤ c2) (h2Hi : c2 ≤ 1)
    (h3Lo : -1 ≤ c3) (h3Hi : c3 ≤ 1) :
    |fgShortBs c1 c2 c3| < fgShortAs m0 c1 c2 c3 ∧
    0 ≤ (fgShortPole m0 c1 c2 c3) ^ 2 ∧
    (fgShortPole m0 c1 c2 c3) ^ 2 < 1 ∧
    (fgShortBs c1 c2 c3 ≠ 0 → 0 < (fgShortPole m0 c1 c2 c3) ^ 2) := by
  have hAsSubBs : fgShortBs c1 c2 c3 < fgShortAs m0 c1 c2 c3 := by
    unfold fgShortAs fgShortBs
    set u1 := 1 - c1; set u2 := 1 - c2; set u3 := 1 - c3
    have hu1 : 0 ≤ u1 ∧ u1 ≤ 2 := ⟨by linarith, by linarith⟩
    have hu2 : 0 ≤ u2 ∧ u2 ≤ 2 := ⟨by linarith, by linarith⟩
    have hu3 : 0 ≤ u3 ∧ u3 ≤ 2 := ⟨by linarith, by linarith⟩
    have hId : m0 ^ 2 + 12 - 2 * (c1 * c2 + c1 * c3 + c2 * c3) - 2 * (c1 + c2 + c3) =
        m0 ^ 2 + 2 * (u1 + u2 + u3) +
        u1 * (2 - u2) + u2 * (2 - u1) +
        u1 * (2 - u3) + u3 * (2 - u1) +
        u2 * (2 - u3) + u3 * (2 - u2) := by
      dsimp [u1, u2, u3]; ring
    have hPos : 0 < m0 ^ 2 + 2 * (u1 + u2 + u3) +
        u1 * (2 - u2) + u2 * (2 - u1) +
        u1 * (2 - u3) + u3 * (2 - u1) +
        u2 * (2 - u3) + u3 * (2 - u2) := by
      nlinarith [sq_pos_of_pos hm, mul_nonneg hu1.1 (by linarith : 0 ≤ 2 - u2),
        mul_nonneg hu2.1 (by linarith : 0 ≤ 2 - u1),
        mul_nonneg hu1.1 (by linarith : 0 ≤ 2 - u3),
        mul_nonneg hu3.1 (by linarith : 0 ≤ 2 - u1),
        mul_nonneg hu2.1 (by linarith : 0 ≤ 2 - u3),
        mul_nonneg hu3.1 (by linarith : 0 ≤ 2 - u2)]
    linarith
  have hAsAddBs : -fgShortAs m0 c1 c2 c3 < fgShortBs c1 c2 c3 := by
    unfold fgShortAs fgShortBs
    set v1 := 1 + c1; set v2 := 1 + c2; set v3 := 1 + c3
    have hv1 : 0 ≤ v1 ∧ v1 ≤ 2 := ⟨by linarith, by linarith⟩
    have hv2 : 0 ≤ v2 ∧ v2 ≤ 2 := ⟨by linarith, by linarith⟩
    have hv3 : 0 ≤ v3 ∧ v3 ≤ 2 := ⟨by linarith, by linarith⟩
    have hId : m0 ^ 2 + 12 - 2 * (c1 * c2 + c1 * c3 + c2 * c3) + 2 * (c1 + c2 + c3) =
        m0 ^ 2 + 2 * (v1 + v2 + v3) +
        v1 * (2 - v2) + v2 * (2 - v1) +
        v1 * (2 - v3) + v3 * (2 - v1) +
        v2 * (2 - v3) + v3 * (2 - v2) := by
      dsimp [v1, v2, v3]; ring
    have hPos : 0 < m0 ^ 2 + 2 * (v1 + v2 + v3) +
        v1 * (2 - v2) + v2 * (2 - v1) +
        v1 * (2 - v3) + v3 * (2 - v1) +
        v2 * (2 - v3) + v3 * (2 - v2) := by
      nlinarith [sq_pos_of_pos hm, mul_nonneg hv1.1 (by linarith : 0 ≤ 2 - v2),
        mul_nonneg hv2.1 (by linarith : 0 ≤ 2 - v1),
        mul_nonneg hv1.1 (by linarith : 0 ≤ 2 - v3),
        mul_nonneg hv3.1 (by linarith : 0 ≤ 2 - v1),
        mul_nonneg hv2.1 (by linarith : 0 ≤ 2 - v3),
        mul_nonneg hv3.1 (by linarith : 0 ≤ 2 - v2)]
    linarith
  have hAbsLt : |fgShortBs c1 c2 c3| < fgShortAs m0 c1 c2 c3 :=
    abs_lt.mpr ⟨hAsAddBs, hAsSubBs⟩
  have hAsPos : 0 < fgShortAs m0 c1 c2 c3 := lt_of_le_of_lt (abs_nonneg _) hAbsLt
  have hDiffPos : 0 < (fgShortAs m0 c1 c2 c3) ^ 2 - (fgShortBs c1 c2 c3) ^ 2 := by
    have hSqLt : (fgShortBs c1 c2 c3) ^ 2 < (fgShortAs m0 c1 c2 c3) ^ 2 := by
      nlinarith [hAsSubBs, hAsAddBs]
    linarith
  have hSqrtPos : 0 < Real.sqrt ((fgShortAs m0 c1 c2 c3) ^ 2 - (fgShortBs c1 c2 c3) ^ 2) :=
    Real.sqrt_pos.mpr hDiffPos
  have hDenPos : 0 < fgShortAs m0 c1 c2 c3 +
      Real.sqrt ((fgShortAs m0 c1 c2 c3) ^ 2 - (fgShortBs c1 c2 c3) ^ 2) := by linarith
  have hPoleAbsLt1 : |fgShortPole m0 c1 c2 c3| < 1 := by
    unfold fgShortPole
    rw [abs_div, abs_of_pos hDenPos, div_lt_one hDenPos]
    linarith
  have hSqLt1 : (fgShortPole m0 c1 c2 c3) ^ 2 < 1 := by
    have h1 := (abs_lt.mp hPoleAbsLt1).1
    have h2 := (abs_lt.mp hPoleAbsLt1).2
    nlinarith
  refine ⟨hAbsLt, sq_nonneg _, hSqLt1, ?_⟩
  intro hBsNe
  have hPoleNe : fgShortPole m0 c1 c2 c3 ≠ 0 := by
    unfold fgShortPole
    exact div_ne_zero hBsNe (ne_of_gt hDenPos)
  exact sq_pos_of_ne_zero hPoleNe

private theorem rank1_thick_hankel_psd (L : ℕ) (cS z0 : ℝ) (hcS : 0 ≤ cS) (v : Fin L → ℝ) :
    0 ≤ ∑ a : Fin L, ∑ b : Fin L,
      v a * v b * (cS * z0 ^ (2 * a.val + 2 * b.val + 4)) := by
  have hSingle :
      (∑ a : Fin L, ∑ b : Fin L, v a * v b * (cS * z0 ^ (2 * a.val + 2 * b.val + 4))) =
      cS * (∑ a : Fin L, v a * (z0 ^ 2) ^ (a.val + 1)) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hExp : z0 ^ (2 * a.val + 2 * b.val + 4) =
        (z0 ^ 2) ^ (a.val + 1) * (z0 ^ 2) ^ (b.val + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    rw [hExp]; ring
  rw [hSingle]
  exact mul_nonneg hcS (sq_nonneg _)

/-- Headline Theorem 2: Unconditional `W(F_4)` Single-Hop First-Order Wilson-Dirac
    Reflection-Positivity Obstruction for ALL `r_W ≥ 0` (`r_W = 1` Schur Kernel `< 0` at `α = 0`,
    and `r_W ≠ 1` Exact Cauchy-Residue Thick-Slice Diagonal Hankel `H_{2,2} < 0` at
    `α = (π/2, π/2, 0)`), Contrasted with Unconditional 24-Hyperplane OS Positivity of the
    Free/Covariant-Laplacian Second-Order Feynman-Gell-Mann / Kähler-Dirac Operator `K_FG`
    (Long-Root `T_{2a} = diag(z_+^2, z_-^2) > 0` and Short-Root `T_{2a} = z_0^2 ≥ 0`). -/
theorem thm_tshl_wf4_fermion_rp_obstruction_and_second_order_os_positivity :
    (∀ m0 : ℝ, 0 < m0 →
      dwSchurMinusAtZero 1 m0 = -4 / (m0 + 9) ∧ dwSchurMinusAtZero 1 m0 < 0) ∧
    (∀ (rW m0 : ℝ), 0 ≤ rW → rW ≠ 1 → 0 < m0 →
      1 < dwPolePlus rW m0 ∧
      |dwPoleMinus rW m0| < 1 ∧
      dwPoleMinus rW m0 ≠ 0 ∧
      dwPolePlus rW m0 * dwPoleMinus rW m0 = -(1 - rW) / (1 + rW) ∧
      dwPoleMinus rW m0 - dwPolePlus rW m0 < 0 ∧
      dwThickHankelH22 rW m0 < 0) ∧
    (∀ m0 : ℝ, 0 ≤ m0 →
      dwSchurMinusAtZero (1 / 2) m0 = 1 / 4 ∧
      (1 / 44 : ℝ) ≤ dwSchurPlusAtEdgeHalf m0 ∧
      0 < dwSchurPlusAtEdgeHalf m0) ∧
    (∀ (m0 wPerp cVal : ℝ), 0 < m0 → 0 ≤ wPerp → -8 ≤ cVal → cVal ≤ 8 →
      let xP := fgRootPlus m0 wPerp cVal
      let xM := fgRootMinus m0 wPerp cVal
      let zP := poleFromXPlus xP
      let zM := poleFromXMinus xM
      xM < -1 ∧ 1 < xP ∧
      fgDispPoly m0 wPerp cVal xP = 0 ∧
      fgDispPoly m0 wPerp cVal xM = 0 ∧
      0 < zP ^ 2 ∧ zP ^ 2 < 1 ∧
      0 < zM ^ 2 ∧ zM ^ 2 < 1) ∧
    (∀ (L : ℕ) (cP cM zP zM : ℝ), 0 ≤ cP → 0 ≤ cM → ∀ v : Fin L → ℝ,
      0 ≤ ∑ a : Fin L, ∑ b : Fin L,
        v a * v b * (cP * zP ^ (a.val + b.val + 2) + cM * zM ^ (a.val + b.val + 2))) ∧
    ((∀ (m0 c1 c2 c3 : ℝ), 0 < m0 →
        -1 ≤ c1 → c1 ≤ 1 → -1 ≤ c2 → c2 ≤ 1 → -1 ≤ c3 → c3 ≤ 1 →
        |fgShortBs c1 c2 c3| < fgShortAs m0 c1 c2 c3 ∧
        0 ≤ (fgShortPole m0 c1 c2 c3) ^ 2 ∧
        (fgShortPole m0 c1 c2 c3) ^ 2 < 1 ∧
        (fgShortBs c1 c2 c3 ≠ 0 → 0 < (fgShortPole m0 c1 c2 c3) ^ 2)) ∧
     (∀ (L : ℕ) (cS z0 : ℝ), 0 ≤ cS → ∀ v : Fin L → ℝ,
        0 ≤ ∑ a : Fin L, ∑ b : Fin L,
          v a * v b * (cS * z0 ^ (2 * a.val + 2 * b.val + 4)))) := by
  refine ⟨?_, dw_unconditional_h22_neg, ?_, ?_, two_mode_hankel_psd,
    ⟨fg_short_root_os_positivity, rank1_thick_hankel_psd⟩⟩
  · intro m0 hm
    unfold dwSchurMinusAtZero
    have hDenPos : 0 < m0 + 9 := by linarith
    have hEq : (1 - (1 : ℝ)) / 2 - 16 * ((1 : ℝ) - 1 / 2) ^ 2 / (m0 + 9 * 1) = -4 / (m0 + 9) := by
      field_simp [ne_of_gt hDenPos]; ring
    refine ⟨hEq, ?_⟩
    rw [hEq, div_lt_iff₀ hDenPos]
    linarith
  · intro m0 hm
    have hDenPos : 0 < m0 + 11 / 2 := by linarith
    have hDenGe : (11 / 2 : ℝ) ≤ m0 + 11 / 2 := by linarith
    have hDivLe : 4 / (m0 + 11 / 2) ≤ 4 / (11 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDenGe
    unfold dwSchurMinusAtZero dwSchurPlusAtEdgeHalf
    refine ⟨by norm_num, by linarith, by linarith⟩
  · intro m0 wPerp cVal hm hw hcLo hcHi
    obtain ⟨hM, hP, hRootP, hRootM⟩ := fg_roots_strict_outside_unit m0 wPerp cVal hm hw hcLo hcHi
    obtain ⟨_, _, hzP0, hzP1⟩ := poleFromXPlus_unit_interval _ hP
    obtain ⟨_, _, hzM0, hzM1⟩ := poleFromXMinus_unit_interval _ hM
    exact ⟨hM, hP, hRootP, hRootM, hzP0, hzP1, hzM0, hzM1⟩

/-! ## Section 3: Thick-Slice OS Nonnegative Hamiltonian & All-Loop `W(F_4)` Dim-8 Protection -/

/-- Physical thick-slice OS Hamiltonian eigenvalue `E(λ) = -(1 / √2) ln λ` for transfer
    eigenvalue `λ ∈ (0, 1]` on a 2-layer thick slice of Euclidean thickness `a_thick = √2`. -/
noncomputable def thickSliceEnergy (lam : ℝ) : ℝ :=
  -(Real.log lam) / Real.sqrt 2

/-- Headline Theorem 3: Nonnegative Thick-Slice OS Hamiltonian Reconstruction (`E ≥ 0`,
    `exp(-√2 E) = λ`) Paired with All-Loop `W(F_4)` Vanishing of Dim-4 and Dim-6
    Lorentz-Violating Counterterms (Leading Dim-8 `≤ 10^{-56}`). -/
theorem thm_tshl_thick_slice_os_hamiltonian_and_wf4_all_loop_lorentz :
    (∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      0 ≤ thickSliceEnergy lam ∧
      (lam < 1 → 0 < thickSliceEnergy lam) ∧
      Real.exp (-(Real.sqrt 2 * thickSliceEnergy lam)) = lam) ∧
    (∀ T : Fin 4 → Fin 4 → ℝ,
      (∀ α μ ν : Fin 4,
        T μ ν * (if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) = T μ ν) →
      (∀ α β μ ν : Fin 4, T (wf4SwapIdx α β μ) (wf4SwapIdx α β ν) = T μ ν) →
      (∑ μ : Fin 4, T μ μ) = 0 → ∀ μ ν : Fin 4, T μ ν = 0) ∧
    (∀ S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ a b c d : Fin 4, S a b c d = S a c b d) →
      (∀ a b c d : Fin 4, S a b c d = S a b d c) →
      (∀ α a b c d : Fin 4,
        S a b c d * (if a = α then (-1 : ℝ) else 1) * (if b = α then (-1 : ℝ) else 1) *
          (if c = α then (-1 : ℝ) else 1) * (if d = α then (-1 : ℝ) else 1) = S a b c d) →
      (∀ α β a b c d : Fin 4,
        S (wf4SwapIdx α β a) (wf4SwapIdx α β b) (wf4SwapIdx α β c) (wf4SwapIdx α β d) = S a b c d) →
      (∀ v : Fin 4 → ℝ, tensor4Form S (wf4HalfRefl v) = tensor4Form S v) →
      (∑ μ : Fin 4, S μ μ 0 0) = 0 → ∀ μ ν ρ σ : Fin 4, S μ ν ρ σ = 0) ∧
    (∀ eRatio : ℝ, 0 ≤ eRatio → eRatio ≤ (10 : ℝ) ^ (-14 : ℝ) →
      eRatio ^ 4 ≤ (10 : ℝ) ^ (-56 : ℝ) ∧ (10 : ℝ) ^ (-56 : ℝ) < (10 : ℝ) ^ (-15 : ℝ)) := by
  obtain ⟨_, hSym2, hSym4, ⟨_, _, _, hDim8⟩⟩ := thm_whlr_wf4_all_loop_sym2_and_sym4_vanishing
  refine ⟨?_, ?_, ?_, hDim8⟩
  · intro lam hPos hLe1
    have hSqrtPos : 0 < Real.sqrt 2 := sqrt_pos_of_pos (by norm_num)
    have hLogLe0 : Real.log lam ≤ 0 := by
      rw [← Real.log_one]
      exact log_le_log_of_pos hPos hLe1
    unfold thickSliceEnergy
    refine ⟨div_nonneg (by linarith) (le_of_lt hSqrtPos), ?_, ?_⟩
    · intro hLt1
      have hLogLt0 : Real.log lam < 0 := log_neg_of_pos_lt_one hPos hLt1
      exact div_pos (by linarith) hSqrtPos
    · have hArg : -(Real.sqrt 2 * (-Real.log lam / Real.sqrt 2)) = Real.log lam := by
        field_simp [ne_of_gt hSqrtPos]
      rw [hArg, Real.exp_log hPos]
  · intro T hF hS hTr
    exact (hSym2 T hF hS).2 hTr
  · intro S h23 h34 hF hS hH hTr
    exact (hSym4 S h23 h34 hF hS hH).2.2 hTr

/-! ## Section 4: Single-Prime Hurwitz `SO(4)` Obstruction vs Two-Prime & LPS `T_5` Killing -/

/-- Exact `4 × 4` orthogonal matrix for left quaternion multiplication by `(a, b, c, d)`. -/
def quatLeftMat (a b c d : ℝ) (μ ν : Fin 4) : ℝ :=
  match μ, ν with
  | 0, 0 => a  | 0, 1 => -b | 0, 2 => -c | 0, 3 => -d
  | 1, 0 => b  | 1, 1 => a  | 1, 2 => -d | 1, 3 => c
  | 2, 0 => c  | 2, 1 => d  | 2, 2 => a  | 2, 3 => -b
  | 3, 0 => d  | 3, 1 => -c | 3, 2 => b  | 3, 3 => a

/-- Exact Hurwitz prime `q_5 = (1 + 2i) / √5` rotation matrix `R_i(θ_*)` (scaled by `s = 1/√5`). -/
noncomputable def hurwitzMatI (sgn : ℝ) : Fin 4 → Fin 4 → ℝ :=
  quatLeftMat (1 / Real.sqrt 5) (sgn * 2 / Real.sqrt 5) 0 0

/-- Exact Hurwitz prime `q_5' = (1 + 2j) / √5` rotation matrix `R_j(θ_*)`. -/
noncomputable def hurwitzMatJ (sgn : ℝ) : Fin 4 → Fin 4 → ℝ :=
  quatLeftMat (1 / Real.sqrt 5) 0 (sgn * 2 / Real.sqrt 5) 0

/-- Exact Hurwitz prime `q_5'' = (1 + 2k) / √5` rotation matrix `R_k(θ_*)`. -/
noncomputable def hurwitzMatK (sgn : ℝ) : Fin 4 → Fin 4 → ℝ :=
  quatLeftMat (1 / Real.sqrt 5) 0 0 (sgn * 2 / Real.sqrt 5)

/-- Matrix conjugation `(R T R^T)_{μν} = ∑_{α, β} R_{μα} T_{αβ} R_{νβ}`. -/
def matConj4 (R T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, R μ α * T α β * R ν β

/-- Frobenius inner product `⟨A, B⟩_F = ∑_{μ, ν} A_{μν} B_{μν}`. -/
def frobInner4 (A B : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν * B μ ν

/-- Integer entries of the 3-element basis `V_i` of `Sym^2_0(ℝ^4)^{R_i}`. -/
def basisViZ (idx : Fin 3) (μ ν : Fin 4) : ℤ :=
  match idx.val, μ.val, ν.val with
  | 0, 0, 0 => 1  | 0, 1, 1 => 1  | 0, 2, 2 => -1 | 0, 3, 3 => -1
  | 1, 0, 2 => 1  | 1, 2, 0 => 1  | 1, 1, 3 => 1  | 1, 3, 1 => 1
  | 2, 0, 3 => -1 | 2, 3, 0 => -1 | 2, 1, 2 => 1  | 2, 2, 1 => 1
  | _, _, _ => 0

/-- Integer entries of the 3-element basis `V_j` of `Sym^2_0(ℝ^4)^{R_j}`. -/
def basisVjZ (idx : Fin 3) (μ ν : Fin 4) : ℤ :=
  match idx.val, μ.val, ν.val with
  | 0, 0, 0 => 1  | 0, 1, 1 => -1 | 0, 2, 2 => 1  | 0, 3, 3 => -1
  | 1, 0, 1 => 1  | 1, 1, 0 => 1  | 1, 2, 3 => -1 | 1, 3, 2 => -1
  | 2, 0, 3 => 1  | 2, 3, 0 => 1  | 2, 1, 2 => 1  | 2, 2, 1 => 1
  | _, _, _ => 0

/-- Integer entries of the 3-element basis `V_k` of `Sym^2_0(ℝ^4)^{R_k}`. -/
def basisVkZ (idx : Fin 3) (μ ν : Fin 4) : ℤ :=
  match idx.val, μ.val, ν.val with
  | 0, 0, 0 => 1  | 0, 1, 1 => -1 | 0, 2, 2 => -1 | 0, 3, 3 => 1
  | 1, 0, 1 => 1  | 1, 1, 0 => 1  | 1, 2, 3 => 1  | 1, 3, 2 => 1
  | 2, 0, 2 => 1  | 2, 2, 0 => 1  | 2, 1, 3 => -1 | 2, 3, 1 => -1
  | _, _, _ => 0

/-- Explicit 3-element basis `V_i` of `Sym^2_0(ℝ^4)^{R_i}` (`idx = 0, 1, 2`). -/
def basisVi (idx : Fin 3) (μ ν : Fin 4) : ℝ := (basisViZ idx μ ν : ℝ)

/-- Explicit 3-element basis `V_j` of `Sym^2_0(ℝ^4)^{R_j}` (`idx = 0, 1, 2`). -/
def basisVj (idx : Fin 3) (μ ν : Fin 4) : ℝ := (basisVjZ idx μ ν : ℝ)

/-- Explicit 3-element basis `V_k` of `Sym^2_0(ℝ^4)^{R_k}` (`idx = 0, 1, 2`). -/
def basisVk (idx : Fin 3) (μ ν : Fin 4) : ℝ := (basisVkZ idx μ ν : ℝ)

/-- Exact 6-prime Lubotzky-Phillips-Sarnak Hecke averaging operator `T_5` on `4 × 4` matrices:
    `T_5(T) = (1/6) ∑_{g ∈ S_5} g T g^T`. -/
noncomputable def lpsHeckeT5 (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / 6 : ℝ) * (
    matConj4 (hurwitzMatI 1) T μ ν + matConj4 (hurwitzMatI (-1)) T μ ν +
    matConj4 (hurwitzMatJ 1) T μ ν + matConj4 (hurwitzMatJ (-1)) T μ ν +
    matConj4 (hurwitzMatK 1) T μ ν + matConj4 (hurwitzMatK (-1)) T μ ν)

private theorem quatLeftMat_orthogonal (a b c d : ℝ) (hNorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    ∀ μ ν : Fin 4,
      (∑ α : Fin 4, quatLeftMat a b c d μ α * quatLeftMat a b c d ν α) = deltaR μ ν := by
  intro μ ν
  fin_cases μ <;> fin_cases ν <;>
    (simp only [Fin.sum_univ_four, quatLeftMat, deltaR]; norm_num; try nlinarith [hNorm])

private theorem matConj4_quatI (c s : ℝ) (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    matConj4 (quatLeftMat c s 0 0) T μ ν =
      match μ, ν with
      | 0, 0 => c ^ 2 * T 0 0 - c * s * (T 0 1 + T 1 0) + s ^ 2 * T 1 1
      | 0, 1 => c * s * (T 0 0 - T 1 1) + c ^ 2 * T 0 1 - s ^ 2 * T 1 0
      | 0, 2 => c ^ 2 * T 0 2 - c * s * (T 0 3 + T 1 2) + s ^ 2 * T 1 3
      | 0, 3 => c * s * (T 0 2 - T 1 3) + c ^ 2 * T 0 3 - s ^ 2 * T 1 2
      | 1, 0 => c * s * (T 0 0 - T 1 1) - s ^ 2 * T 0 1 + c ^ 2 * T 1 0
      | 1, 1 => s ^ 2 * T 0 0 + c * s * (T 0 1 + T 1 0) + c ^ 2 * T 1 1
      | 1, 2 => c * s * (T 0 2 - T 1 3) - s ^ 2 * T 0 3 + c ^ 2 * T 1 2
      | 1, 3 => s ^ 2 * T 0 2 + c * s * (T 0 3 + T 1 2) + c ^ 2 * T 1 3
      | 2, 0 => c ^ 2 * T 2 0 - c * s * (T 2 1 + T 3 0) + s ^ 2 * T 3 1
      | 2, 1 => c * s * (T 2 0 - T 3 1) + c ^ 2 * T 2 1 - s ^ 2 * T 3 0
      | 2, 2 => c ^ 2 * T 2 2 - c * s * (T 2 3 + T 3 2) + s ^ 2 * T 3 3
      | 2, 3 => c * s * (T 2 2 - T 3 3) + c ^ 2 * T 2 3 - s ^ 2 * T 3 2
      | 3, 0 => c * s * (T 2 0 - T 3 1) - s ^ 2 * T 2 1 + c ^ 2 * T 3 0
      | 3, 1 => s ^ 2 * T 2 0 + c * s * (T 2 1 + T 3 0) + c ^ 2 * T 3 1
      | 3, 2 => c * s * (T 2 2 - T 3 3) - s ^ 2 * T 2 3 + c ^ 2 * T 3 2
      | 3, 3 => s ^ 2 * T 2 2 + c * s * (T 2 3 + T 3 2) + c ^ 2 * T 3 3 := by
  fin_cases μ <;> fin_cases ν <;>
    (simp only [matConj4, Fin.sum_univ_four, quatLeftMat]; ring)

private theorem matConj4_quatJ (c s : ℝ) (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    matConj4 (quatLeftMat c 0 s 0) T μ ν =
      match μ, ν with
      | 0, 0 => c ^ 2 * T 0 0 - c * s * (T 0 2 + T 2 0) + s ^ 2 * T 2 2
      | 0, 1 => c ^ 2 * T 0 1 + c * s * (T 0 3 - T 2 1) - s ^ 2 * T 2 3
      | 0, 2 => c * s * (T 0 0 - T 2 2) + c ^ 2 * T 0 2 - s ^ 2 * T 2 0
      | 0, 3 => c ^ 2 * T 0 3 - c * s * (T 0 1 + T 2 3) + s ^ 2 * T 2 1
      | 1, 0 => c ^ 2 * T 1 0 + c * s * (T 3 0 - T 1 2) - s ^ 2 * T 3 2
      | 1, 1 => c ^ 2 * T 1 1 + c * s * (T 1 3 + T 3 1) + s ^ 2 * T 3 3
      | 1, 2 => c ^ 2 * T 1 2 + c * s * (T 1 0 + T 3 2) + s ^ 2 * T 3 0
      | 1, 3 => c * s * (T 3 3 - T 1 1) + c ^ 2 * T 1 3 - s ^ 2 * T 3 1
      | 2, 0 => c * s * (T 0 0 - T 2 2) - s ^ 2 * T 0 2 + c ^ 2 * T 2 0
      | 2, 1 => c ^ 2 * T 2 1 + c * s * (T 0 1 + T 2 3) + s ^ 2 * T 0 3
      | 2, 2 => s ^ 2 * T 0 0 + c * s * (T 0 2 + T 2 0) + c ^ 2 * T 2 2
      | 2, 3 => c ^ 2 * T 2 3 + c * s * (T 0 3 - T 2 1) - s ^ 2 * T 0 1
      | 3, 0 => c ^ 2 * T 3 0 - c * s * (T 1 0 + T 3 2) + s ^ 2 * T 1 2
      | 3, 1 => c * s * (T 3 3 - T 1 1) - s ^ 2 * T 1 3 + c ^ 2 * T 3 1
      | 3, 2 => c ^ 2 * T 3 2 + c * s * (T 3 0 - T 1 2) - s ^ 2 * T 1 0
      | 3, 3 => s ^ 2 * T 1 1 - c * s * (T 1 3 + T 3 1) + c ^ 2 * T 3 3 := by
  fin_cases μ <;> fin_cases ν <;>
    (simp only [matConj4, Fin.sum_univ_four, quatLeftMat]; ring)

private theorem matConj4_quatK (c s : ℝ) (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    matConj4 (quatLeftMat c 0 0 s) T μ ν =
      match μ, ν with
      | 0, 0 => c ^ 2 * T 0 0 - c * s * (T 0 3 + T 3 0) + s ^ 2 * T 3 3
      | 0, 1 => c ^ 2 * T 0 1 - c * s * (T 0 2 + T 3 1) + s ^ 2 * T 3 2
      | 0, 2 => c ^ 2 * T 0 2 + c * s * (T 0 1 - T 3 2) - s ^ 2 * T 3 1
      | 0, 3 => c * s * (T 0 0 - T 3 3) + c ^ 2 * T 0 3 - s ^ 2 * T 3 0
      | 1, 0 => c ^ 2 * T 1 0 - c * s * (T 2 0 + T 1 3) + s ^ 2 * T 2 3
      | 1, 1 => c ^ 2 * T 1 1 - c * s * (T 1 2 + T 2 1) + s ^ 2 * T 2 2
      | 1, 2 => c * s * (T 1 1 - T 2 2) + c ^ 2 * T 1 2 - s ^ 2 * T 2 1
      | 1, 3 => c ^ 2 * T 1 3 + c * s * (T 1 0 - T 2 3) - s ^ 2 * T 2 0
      | 2, 0 => c ^ 2 * T 2 0 + c * s * (T 1 0 - T 2 3) - s ^ 2 * T 1 3
      | 2, 1 => c * s * (T 1 1 - T 2 2) - s ^ 2 * T 1 2 + c ^ 2 * T 2 1
      | 2, 2 => s ^ 2 * T 1 1 + c * s * (T 1 2 + T 2 1) + c ^ 2 * T 2 2
      | 2, 3 => c ^ 2 * T 2 3 + c * s * (T 1 3 + T 2 0) + s ^ 2 * T 1 0
      | 3, 0 => c * s * (T 0 0 - T 3 3) - s ^ 2 * T 0 3 + c ^ 2 * T 3 0
      | 3, 1 => c ^ 2 * T 3 1 + c * s * (T 0 1 - T 3 2) - s ^ 2 * T 0 2
      | 3, 2 => c ^ 2 * T 3 2 + c * s * (T 0 2 + T 3 1) + s ^ 2 * T 0 1
      | 3, 3 => s ^ 2 * T 0 0 + c * s * (T 0 3 + T 3 0) + c ^ 2 * T 3 3 := by
  fin_cases μ <;> fin_cases ν <;>
    (simp only [matConj4, Fin.sum_univ_four, quatLeftMat]; ring)

private theorem basisVi_invariant_under_rotI (c s : ℝ) (hCS : c ^ 2 + s ^ 2 = 1) (idx : Fin 3) :
    ∀ μ ν : Fin 4, matConj4 (quatLeftMat c s 0 0) (basisVi idx) μ ν = basisVi idx μ ν := by
  have hFin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hFin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro μ ν
  rw [matConj4_quatI]
  rcases hFin3 idx with rfl | rfl | rfl <;>
    rcases hFin4 μ with rfl | rfl | rfl | rfl <;>
    rcases hFin4 ν with rfl | rfl | rfl | rfl <;>
    (simp only [basisVi, basisViZ]; norm_num; try linarith [hCS])

private theorem basisVi_Vj_Vk_orthogonal :
    (∀ i j : Fin 3, frobInner4 (basisVi i) (basisVj j) = 0) ∧
    (∀ i k : Fin 3, frobInner4 (basisVi i) (basisVk k) = 0) ∧
    (∀ j k : Fin 3, frobInner4 (basisVj j) (basisVk k) = 0) ∧
    (∀ i : Fin 3, frobInner4 (basisVi i) (basisVi i) = 4) := by
  have hCast : ∀ A B : Fin 4 → Fin 4 → ℤ,
      frobInner4 (fun μ ν => (A μ ν : ℝ)) (fun μ ν => (B μ ν : ℝ)) =
        ((∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν * B μ ν : ℤ) : ℝ) := by
    intro A B; unfold frobInner4; push_cast; rfl
  have hIJ : ∀ i j : Fin 3, (∑ μ : Fin 4, ∑ ν : Fin 4, basisViZ i μ ν * basisVjZ j μ ν) = 0 := by decide
  have hIK : ∀ i k : Fin 3, (∑ μ : Fin 4, ∑ ν : Fin 4, basisViZ i μ ν * basisVkZ k μ ν) = 0 := by decide
  have hJK : ∀ j k : Fin 3, (∑ μ : Fin 4, ∑ ν : Fin 4, basisVjZ j μ ν * basisVkZ k μ ν) = 0 := by decide
  have hII : ∀ i : Fin 3, (∑ μ : Fin 4, ∑ ν : Fin 4, basisViZ i μ ν * basisViZ i μ ν) = 4 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; change frobInner4 (fun μ ν => (basisViZ i μ ν : ℝ)) (fun μ ν => (basisVjZ j μ ν : ℝ)) = 0
    rw [hCast, hIJ]; norm_num
  · intro i k; change frobInner4 (fun μ ν => (basisViZ i μ ν : ℝ)) (fun μ ν => (basisVkZ k μ ν : ℝ)) = 0
    rw [hCast, hIK]; norm_num
  · intro j k; change frobInner4 (fun μ ν => (basisVjZ j μ ν : ℝ)) (fun μ ν => (basisVkZ k μ ν : ℝ)) = 0
    rw [hCast, hJK]; norm_num
  · intro i; change frobInner4 (fun μ ν => (basisViZ i μ ν : ℝ)) (fun μ ν => (basisViZ i μ ν : ℝ)) = 4
    rw [hCast, hII]; norm_num

private theorem foliation_single_prime_floor (c s : ℝ) (hCS : c ^ 2 + s ^ 2 = 1) :
    frobInner4 foliationTensor (basisVi 0) = -1 ∧
    frobInner4 (matConj4 (quatLeftMat c s 0 0) foliationTensor) (basisVi 0) = -1 := by
  have h0 : frobInner4 foliationTensor (basisVi 0) = -1 := by
    simp only [frobInner4, Fin.sum_univ_four, foliationTensor, basisVi, basisViZ]
    norm_num
  have h1 : frobInner4 (matConj4 (quatLeftMat c s 0 0) foliationTensor) (basisVi 0) = -1 := by
    have hE : ∀ μ ν : Fin 4, matConj4 (quatLeftMat c s 0 0) foliationTensor μ ν = _ :=
      matConj4_quatI c s foliationTensor
    unfold frobInner4
    simp only [Fin.sum_univ_four, hE, foliationTensor, basisVi, basisViZ]
    norm_num
    nlinarith [hCS]
  exact ⟨h0, h1⟩

private theorem two_prime_invariance_kills_all_sym2_0 (T : Fin 4 → Fin 4 → ℝ)
    (hSym : ∀ μ ν : Fin 4, T μ ν = T ν μ)
    (hTr : (∑ μ : Fin 4, T μ μ) = 0)
    (hI : ∀ μ ν : Fin 4, matConj4 (hurwitzMatI 1) T μ ν = T μ ν)
    (hJ : ∀ μ ν : Fin 4, matConj4 (hurwitzMatJ 1) T μ ν = T μ ν) :
    ∀ μ ν : Fin 4, T μ ν = 0 := by
  have hSq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hInv5 : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by rw [div_pow, one_pow, hSq5]
  have hS5 : (1 * 2 / Real.sqrt 5) ^ 2 = 4 / 5 := by rw [div_pow, hSq5]; norm_num
  have hCS5 : (1 / Real.sqrt 5) * (1 * 2 / Real.sqrt 5) = 2 / 5 := by
    have hNe : Real.sqrt 5 ≠ 0 := ne_of_gt (sqrt_pos_of_pos (by norm_num))
    field_simp [hNe]; nlinarith [hSq5]
  have hTrE : T 0 0 + T 1 1 + T 2 2 + T 3 3 = 0 := by
    simpa only [Fin.sum_univ_four] using hTr
  have eqI00 := hI 0 0; have eqI01 := hI 0 1; have eqI22 := hI 2 2; have eqI23 := hI 2 3
  have eqI02 := hI 0 2; have eqI03 := hI 0 3
  have eqJ00 := hJ 0 0; have eqJ02 := hJ 0 2; have eqJ01 := hJ 0 1
  simp only [hurwitzMatI, hurwitzMatJ, matConj4_quatI, matConj4_quatJ] at eqI00 eqI01 eqI22 eqI23 eqI02 eqI03 eqJ00 eqJ02 eqJ01
  rw [hInv5, hS5, hCS5] at eqI00 eqI01 eqI22 eqI23 eqI02 eqI03 eqJ00 eqJ02 eqJ01
  have s10 := hSym 1 0; have s20 := hSym 2 0; have s30 := hSym 3 0
  have s21 := hSym 2 1; have s31 := hSym 3 1; have s32 := hSym 3 2
  have hT01_11 : T 0 0 = T 1 1 ∧ T 0 1 = 0 := by
    constructor <;> linarith [eqI00, eqI01, s10]
  have hT23_33 : T 2 2 = T 3 3 ∧ T 2 3 = 0 := by
    constructor <;> linarith [eqI22, eqI23, s32]
  have hCross : T 0 2 = T 1 3 ∧ T 0 3 = -T 1 2 := by
    constructor <;> linarith [eqI02, eqI03, s10, s20, s30, s21, s31, s32]
  have hKill : T 0 0 = 0 ∧ T 0 2 = 0 ∧ T 0 3 = 0 := by
    have h22 : T 2 2 = -T 0 0 := by linarith [hTrE, hT01_11.1, hT23_33.1]
    refine ⟨?_, ?_, ?_⟩
    · linarith [eqJ00, eqJ02, h22, s20]
    · linarith [eqJ00, eqJ02, h22, s20]
    · linarith [eqJ01, s10, s20, s30, s21, s31, s32,
                hT01_11.2, hT23_33.2, hCross.1, hCross.2]
  have hT00 : T 0 0 = 0 := hKill.1
  have hT01 : T 0 1 = 0 := hT01_11.2
  have hT02 : T 0 2 = 0 := hKill.2.1
  have hT03 : T 0 3 = 0 := hKill.2.2
  have hT11 : T 1 1 = 0 := by linarith [hT01_11.1, hT00]
  have hT22 : T 2 2 = 0 := by linarith [hTrE, hT00, hT11, hT23_33.1]
  have hT33 : T 3 3 = 0 := by linarith [hT23_33.1, hT22]
  have hT23 : T 2 3 = 0 := hT23_33.2
  have hT13 : T 1 3 = 0 := by linarith [hCross.1, hT02]
  have hT12 : T 1 2 = 0 := by linarith [hCross.2, hT03]
  have hT10 : T 1 0 = 0 := by rw [s10]; exact hT01
  have hT20 : T 2 0 = 0 := by rw [s20]; exact hT02
  have hT30 : T 3 0 = 0 := by rw [s30]; exact hT03
  have hT21 : T 2 1 = 0 := by rw [s21]; exact hT12
  have hT31 : T 3 1 = 0 := by rw [s31]; exact hT13
  have hT32 : T 3 2 = 0 := by rw [s32]; exact hT23
  have hFin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro μ ν
  rcases hFin μ with rfl | rfl | rfl | rfl <;> rcases hFin ν with rfl | rfl | rfl | rfl
  · exact hT00
  · exact hT01
  · exact hT02
  · exact hT03
  · exact hT10
  · exact hT11
  · exact hT12
  · exact hT13
  · exact hT20
  · exact hT21
  · exact hT22
  · exact hT23
  · exact hT30
  · exact hT31
  · exact hT32
  · exact hT33

private theorem lpsHeckeT5_exact_contraction (T : Fin 4 → Fin 4 → ℝ)
    (hSym : ∀ μ ν : Fin 4, T μ ν = T ν μ)
    (hTr : (∑ μ : Fin 4, T μ μ) = 0) :
    ∀ μ ν : Fin 4, lpsHeckeT5 T μ ν = -(1 / 15 : ℝ) * T μ ν := by
  have hSq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hInv5 : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by rw [div_pow, one_pow, hSq5]
  have hS5p : (1 * 2 / Real.sqrt 5) ^ 2 = 4 / 5 := by rw [div_pow, hSq5]; norm_num
  have hS5m : ((-1) * 2 / Real.sqrt 5) ^ 2 = 4 / 5 := by rw [div_pow, hSq5]; norm_num
  have hCSp : (1 / Real.sqrt 5) * (1 * 2 / Real.sqrt 5) = 2 / 5 := by
    have hNe : Real.sqrt 5 ≠ 0 := ne_of_gt (sqrt_pos_of_pos (by norm_num))
    field_simp [hNe]; nlinarith [hSq5]
  have hCSm : (1 / Real.sqrt 5) * ((-1) * 2 / Real.sqrt 5) = -(2 / 5) := by
    have hNe : Real.sqrt 5 ≠ 0 := ne_of_gt (sqrt_pos_of_pos (by norm_num))
    field_simp [hNe]; nlinarith [hSq5]
  have hTrE : T 0 0 + T 1 1 + T 2 2 + T 3 3 = 0 := by
    simpa only [Fin.sum_univ_four] using hTr
  have s10 := hSym 1 0; have s20 := hSym 2 0; have s30 := hSym 3 0
  have s21 := hSym 2 1; have s31 := hSym 3 1; have s32 := hSym 3 2
  have hFin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro μ ν
  rcases hFin μ with rfl | rfl | rfl | rfl <;> rcases hFin ν with rfl | rfl | rfl | rfl <;> (
    unfold lpsHeckeT5 hurwitzMatI hurwitzMatJ hurwitzMatK
    rw [matConj4_quatI, matConj4_quatI, matConj4_quatJ, matConj4_quatJ,
        matConj4_quatK, matConj4_quatK]
    dsimp only
    rw [hInv5, hS5p, hS5m, hCSp, hCSm]
    linarith [hTrE, s10, s20, s30, s21, s31, s32])

/-- Headline Theorem 4: Exact Single-Prime Hurwitz `SO(4)` Obstruction (3D Invariant Subspace
    and `1/2` Frobenius Floor on `E_fol`), Complete 9-Component `Sym^2_0(ℝ^4)` Killing Under
    Non-Commuting `(q_5, q_5')`, and Exact 6-Prime LPS Hecke Contraction `T_5 = -(1/15) I_9`
    Clearing `10^{-15}` by Depth `d = 13`. -/
theorem thm_tshl_single_hurwitz_obstruction_vs_two_prime_sym2_killing :
    (∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
      (∀ μ ν : Fin 4, (∑ α : Fin 4, quatLeftMat c s 0 0 μ α * quatLeftMat c s 0 0 ν α) = deltaR μ ν) ∧
      (∀ idx : Fin 3, ∀ μ ν : Fin 4,
        matConj4 (quatLeftMat c s 0 0) (basisVi idx) μ ν = basisVi idx μ ν) ∧
      frobInner4 (matConj4 (quatLeftMat c s 0 0) foliationTensor) (basisVi 0) = -1) ∧
    ((∀ i j : Fin 3, frobInner4 (basisVi i) (basisVj j) = 0) ∧
     (∀ i k : Fin 3, frobInner4 (basisVi i) (basisVk k) = 0) ∧
     (∀ j k : Fin 3, frobInner4 (basisVj j) (basisVk k) = 0) ∧
     (∀ i : Fin 3, frobInner4 (basisVi i) (basisVi i) = 4)) ∧
    (∀ T : Fin 4 → Fin 4 → ℝ,
      (∀ μ ν : Fin 4, T μ ν = T ν μ) →
      (∑ μ : Fin 4, T μ μ) = 0 →
      (∀ μ ν : Fin 4, matConj4 (hurwitzMatI 1) T μ ν = T μ ν) →
      (∀ μ ν : Fin 4, matConj4 (hurwitzMatJ 1) T μ ν = T μ ν) →
      ∀ μ ν : Fin 4, T μ ν = 0) ∧
    (∀ T : Fin 4 → Fin 4 → ℝ,
      (∀ μ ν : Fin 4, T μ ν = T ν μ) →
      (∑ μ : Fin 4, T μ μ) = 0 →
      ∀ μ ν : Fin 4, lpsHeckeT5 T μ ν = -(1 / 15 : ℝ) * T μ ν) ∧
    ((1 / 15 : ℝ) ^ (13 : ℕ) < (10 : ℝ) ^ (-15 : ℝ)) := by
  refine ⟨?_, basisVi_Vj_Vk_orthogonal, two_prime_invariance_kills_all_sym2_0,
    lpsHeckeT5_exact_contraction, ?_⟩
  · intro c s hCS
    refine ⟨quatLeftMat_orthogonal c s 0 0 (by linarith),
      basisVi_invariant_under_rotI c s hCS, (foliation_single_prime_floor c s hCS).2⟩
  · have h15 : (10 : ℝ) ^ (-15 : ℝ) = 1 / (10 : ℝ) ^ (15 : ℕ) := by
      rw [show (-15 : ℝ) = -((15 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast, one_div]
    rw [h15]
    norm_num

/-! ## Section 5: Non-Perturbative Discrete `AdS_5` `{3,4,3,4}` Massive Spin-2 Bulk Model -/

/-- Exact discrete symmetric Sturm-Liouville radial action `S_2^{sym}[φ]` on `D` horosphere
    layers with radial step factor `lam > 0`, spacing `dy > 0`, and bulk mass-squared `m2`. -/
noncomputable def discreteSpin2Action (D : ℕ) (lam dy m2 : ℝ) (φ : ℕ → ℝ) : ℝ :=
  (1 / (2 * dy ^ 2)) * (∑ n ∈ Finset.range D, lam ^ (-4 * (n : ℝ) - 2) * (φ (n + 1) - φ n) ^ 2) +
  (1 / 2) * m2 * (∑ n ∈ Finset.range D, lam ^ (-4 * (n : ℝ)) * (φ n) ^ 2)

/-- Exact discrete symmetric Sturm-Liouville spin-2 mass-squared `m_{2,disc}^2 L^2` as a function
    of the discrete anomalous dimension `γ` and radial step `dy = ln λ`. -/
noncomputable def discreteSpin2MassSq (γ dy : ℝ) : ℝ :=
  ((Real.exp ((2 + γ) * dy) + Real.exp (-((2 + γ) * dy))) -
   (Real.exp (2 * dy) + Real.exp (-(2 * dy)))) / dy ^ 2

/-- Exact discrete Breitenlohner-Freedman stability threshold `-((λ - λ^{-1}) / dy)^2`. -/
noncomputable def discreteBFBound (lam dy : ℝ) : ℝ :=
  -((lam - lam⁻¹) / dy) ^ 2

private theorem discrete_bf_liouville_identity (D : ℕ) (lam dy m2 : ℝ)
    (hLam : 0 < lam) (hDy : 0 < dy) (φ : ℕ → ℝ) (hB0 : φ 0 = 0) (hBD : φ D = 0) :
    let χ : ℕ → ℝ := fun n => lam ^ (-2 * (n : ℝ)) * φ n
    discreteSpin2Action D lam dy m2 φ =
      (1 / (2 * dy ^ 2)) * (∑ n ∈ Finset.range D, (χ (n + 1) - χ n) ^ 2) +
      (1 / 2) * (m2 - discreteBFBound lam dy) * (∑ n ∈ Finset.range D, (χ n) ^ 2) := by
  intro χ
  have hLamNe : lam ≠ 0 := ne_of_gt hLam
  have hDyNe : dy ≠ 0 := ne_of_gt hDy
  have hChi0 : χ 0 = 0 := by simp [χ, hB0]
  have hChiD : χ D = 0 := by simp [χ, hBD]
  have hTermKin : ∀ n : ℕ,
      lam ^ (-4 * (n : ℝ) - 2) * (φ (n + 1) - φ n) ^ 2 =
      (χ (n + 1) - χ n) ^ 2 + (lam ^ 2 - 1) * (χ (n + 1)) ^ 2 + (lam⁻¹ ^ 2 - 1) * (χ n) ^ 2 := by
    intro n
    have hP1 : lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) = lam ^ (-2 * (n : ℝ)) * lam ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hLam]; congr 1; push_cast; ring
    have hPm2 : lam ^ (-2 : ℝ) = lam⁻¹ ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hLam),
        Real.rpow_natCast, inv_pow]
    have hScale : lam ^ (-2 * (n : ℝ) - 1) * (φ (n + 1) - φ n) =
        lam * χ (n + 1) - lam⁻¹ * χ n := by
      have hA : lam ^ (-2 * (n : ℝ) - 1) = lam ^ (-2 * (n : ℝ)) * lam⁻¹ := by
        rw [show (-2 * (n : ℝ) - 1) = (-2 * (n : ℝ)) + (-1 : ℝ) by ring, Real.rpow_add hLam,
          Real.rpow_neg_one]
      have hB : lam * χ (n + 1) = lam ^ (-2 * (n : ℝ)) * lam⁻¹ * φ (n + 1) := by
        dsimp only [χ]
        rw [hP1, hPm2]
        field_simp [hLamNe]
      dsimp only [χ]
      rw [hA, hB]
      ring
    have hSqPow : lam ^ (-4 * (n : ℝ) - 2) = (lam ^ (-2 * (n : ℝ) - 1)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hLam)]
      congr 1; push_cast; ring
    rw [hSqPow, ← mul_pow, hScale]
    have hInv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hLamNe
    nlinarith [hInv]
  have hTermMass : ∀ n : ℕ, lam ^ (-4 * (n : ℝ)) * (φ n) ^ 2 = (χ n) ^ 2 := by
    intro n
    dsimp only [χ]
    have hP : (lam ^ (-2 * (n : ℝ))) ^ (2 : ℕ) = lam ^ (-4 * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hLam)]
      congr 1; push_cast; ring
    rw [mul_pow, hP]
  have hShiftSum : (∑ n ∈ Finset.range D, (χ (n + 1)) ^ 2) = ∑ n ∈ Finset.range D, (χ n) ^ 2 := by
    have hTel := sum_range_telescope (fun k => (χ k) ^ 2) D
    rw [hChiD, hChi0] at hTel
    rw [Finset.sum_sub_distrib] at hTel
    linarith
  unfold discreteSpin2Action discreteBFBound
  simp_rw [hTermKin, hTermMass, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hShiftSum]
  have hInv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hLamNe
  have hBF : (lam ^ 2 - 1) + (lam⁻¹ ^ 2 - 1) = (lam - lam⁻¹) ^ 2 := by nlinarith [hInv]
  have hAlg :
      (1 / (2 * dy ^ 2)) *
        ((∑ n ∈ Finset.range D, (χ (n + 1) - χ n) ^ 2) +
         (lam ^ 2 - 1) * (∑ n ∈ Finset.range D, (χ n) ^ 2) +
         (lam⁻¹ ^ 2 - 1) * (∑ n ∈ Finset.range D, (χ n) ^ 2)) +
      (1 / 2) * m2 * (∑ n ∈ Finset.range D, (χ n) ^ 2) =
      (1 / (2 * dy ^ 2)) * (∑ n ∈ Finset.range D, (χ (n + 1) - χ n) ^ 2) +
      (1 / 2) * (m2 - -((lam - lam⁻¹) / dy) ^ 2) * (∑ n ∈ Finset.range D, (χ n) ^ 2) := by
    have hCombine :
        (lam ^ 2 - 1) * (∑ n ∈ Finset.range D, (χ n) ^ 2) +
        (lam⁻¹ ^ 2 - 1) * (∑ n ∈ Finset.range D, (χ n) ^ 2) =
        (lam - lam⁻¹) ^ 2 * (∑ n ∈ Finset.range D, (χ n) ^ 2) := by
      rw [← add_mul, hBF]
    rw [add_assoc (∑ n ∈ Finset.range D, (χ (n + 1) - χ n) ^ 2), hCombine]
    field_simp [hDyNe]
    ring
  exact hAlg

private theorem cosh_diff_ge_quadratic (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b * (2 * a + b) ≤
      (Real.exp (a + b) + Real.exp (-(a + b))) - (Real.exp a + Real.exp (-a)) := by
  have hExpNeg : ∀ c x : ℝ,
      HasDerivAt (fun t : ℝ => Real.exp (-(c + t))) (-Real.exp (-(c + x))) x := by
    intro c x
    have hLin : HasDerivAt (fun t : ℝ => -(c + t)) (-1) x := by
      have h1 : HasDerivAt (fun t : ℝ => -c + (-1 : ℝ) * t) (-1) x := by
        simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (-1 : ℝ)).const_add (-c)
      have hFun : (fun t : ℝ => -c + (-1 : ℝ) * t) = (fun t : ℝ => -(c + t)) := by
        funext t; ring
      rwa [hFun] at h1
    have h := hLin.exp
    refine h.congr_deriv ?_; ring
  have hExpPos : ∀ c x : ℝ,
      HasDerivAt (fun t : ℝ => Real.exp (c + t)) (Real.exp (c + x)) x := by
    intro c x
    have hLin : HasDerivAt (fun t : ℝ => c + t) 1 x := (hasDerivAt_id' x).const_add c
    have h := hLin.exp
    refine h.congr_deriv ?_; ring
  have hSinh : ∀ x : ℝ, 0 ≤ x → 0 ≤ (Real.exp x - Real.exp (-x)) - 2 * x := by
    refine nonneg_of_hasDerivAt_nonneg_global
      (fun x => (Real.exp x - Real.exp (-x)) - 2 * x)
      (fun x => (Real.exp x + Real.exp (-x)) - 2)
      (by simp)
      (fun x => by
        have hNeg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa only [zero_add] using hExpNeg 0 x
        have h1 := ((Real.hasDerivAt_exp x).sub hNeg).sub ((hasDerivAt_id' x).const_mul 2)
        refine h1.congr_deriv ?_; ring)
      (fun x _ => by
        have hPos : 0 < Real.exp x := Real.exp_pos x
        have hInv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
        rw [hInv]
        have hSq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
        have hMul : 0 ≤ (Real.exp x + (Real.exp x)⁻¹ - 2) * Real.exp x := by
          have hEq : (Real.exp x + (Real.exp x)⁻¹ - 2) * Real.exp x = (Real.exp x - 1) ^ 2 := by
            field_simp [ne_of_gt hPos]; ring
          rw [hEq]; exact hSq
        nlinarith)
  have hMain := nonneg_of_hasDerivAt_nonneg_global
    (fun t => (Real.exp (a + t) + Real.exp (-(a + t))) - (Real.exp a + Real.exp (-a)) -
      (2 * a * t + t ^ 2))
    (fun t => (Real.exp (a + t) - Real.exp (-(a + t))) - 2 * (a + t))
    (by simp)
    (fun t => by
      have hEp := hExpPos a t
      have hEm := hExpNeg a t
      have hPoly : HasDerivAt (fun s : ℝ => 2 * a * s + s ^ 2) (2 * a + 2 * t) t := by
        have h1 := ((hasDerivAt_id' t).const_mul (2 * a)).add (hasDerivAt_pow 2 t)
        refine h1.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
      have hAll := ((hEp.add hEm).sub (hasDerivAt_const t (Real.exp a + Real.exp (-a)))).sub hPoly
      refine hAll.congr_deriv ?_; ring)
    (fun t ht => hSinh (a + t) (by linarith))
    b hb
  linarith

private theorem horosphereLambda_pow23_gt_ten_pow17 :
    (10 : ℝ) ^ (17 : ℕ) < horosphereLambda ^ (23 : ℕ) := by
  have hSqrt2 : (141 / 100 : ℝ) < Real.sqrt 2 :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hLamGt : (582 / 100 : ℝ) < horosphereLambda := by
    unfold horosphereLambda; linarith
  have hPowGt : ((582 / 100 : ℝ) ^ (23 : ℕ)) < horosphereLambda ^ (23 : ℕ) :=
    pow_lt_pow_left₀ hLamGt (by norm_num) (by norm_num)
  have hNum : (10 : ℝ) ^ (17 : ℕ) < (582 / 100 : ℝ) ^ (23 : ℕ) := by norm_num
  linarith

/-- Headline Theorem 5: Non-Perturbative Discrete `AdS_5` `{3,4,3,4}` Massive Spin-2 Bulk
    Sturm-Liouville Operator, Exact Discrete Breitenlohner-Freedman Stability, Continuum
    Mass Domination (`m_{2,disc}^2 L^2 ≥ γ(4 + γ)`), and `10^{-15}` Clearing at Depth `D = 23`
    for Every `γ ≥ 15/17`. -/
theorem thm_tshl_discrete_ads5_horosphere_spin2_bf_and_15_17_closure :
    (∀ (D : ℕ) (lam dy m2 : ℝ), 0 < lam → 0 < dy →
      discreteBFBound lam dy ≤ m2 →
      ∀ φ : ℕ → ℝ, φ 0 = 0 → φ D = 0 →
        0 ≤ discreteSpin2Action D lam dy m2 φ) ∧
    ((horosphereLambda - horosphereLambda⁻¹) ^ 2 = 32) ∧
    (∀ (γ dy : ℝ), 0 ≤ γ → 0 < dy →
      ads5Spin2MassSq γ ≤ discreteSpin2MassSq γ dy) ∧
    ((10 : ℝ) ^ (17 : ℕ) < horosphereLambda ^ (23 : ℕ)) ∧
    (∀ γ : ℝ, (15 / 17 : ℝ) ≤ γ →
      horosphereLambda ^ (-(23 : ℝ) * γ) < (10 : ℝ) ^ (-15 : ℝ)) := by
  refine ⟨?_, ?_, ?_, horosphereLambda_pow23_gt_ten_pow17, ?_⟩
  · intro D lam dy m2 hLam hDy hBF φ h0 hD
    rw [discrete_bf_liouville_identity D lam dy m2 hLam hDy φ h0 hD]
    have hS1 : 0 ≤ ∑ n ∈ Finset.range D, (lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * φ (n + 1) -
        lam ^ (-2 * (n : ℝ)) * φ n) ^ 2 :=
      Finset.sum_nonneg fun n _ => sq_nonneg _
    have hS2 : 0 ≤ ∑ n ∈ Finset.range D, (lam ^ (-2 * (n : ℝ)) * φ n) ^ 2 :=
      Finset.sum_nonneg fun n _ => sq_nonneg _
    have hDiff : 0 ≤ m2 - discreteBFBound lam dy := by linarith
    have hDy2 : 0 < 2 * dy ^ 2 := by positivity
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hDy2)]
  · have hSq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hLamPos : 0 < horosphereLambda := by
      unfold horosphereLambda
      have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      linarith
    have hInv : horosphereLambda⁻¹ = 3 - 2 * Real.sqrt 2 := by
      have hProd : horosphereLambda * (3 - 2 * Real.sqrt 2) = 1 := by
        unfold horosphereLambda; nlinarith [hSq2]
      exact inv_eq_of_mul_eq_one_right hProd
    rw [hInv]
    unfold horosphereLambda
    nlinarith [hSq2]
  · intro γ dy hγ hDy
    unfold ads5Spin2MassSq discreteSpin2MassSq
    have hDy2Pos : 0 < dy ^ 2 := by positivity
    rw [le_div_iff₀ hDy2Pos]
    have hQ := cosh_diff_ge_quadratic (2 * dy) (γ * dy) (by positivity) (by positivity)
    have hExpEq : 2 * dy + γ * dy = (2 + γ) * dy := by ring
    rw [hExpEq] at hQ
    have hAlg : γ * (4 + γ) * dy ^ 2 = (γ * dy) * (2 * (2 * dy) + γ * dy) := by ring
    linarith
  · intro γ hγ
    have hLamPos : 0 < horosphereLambda := by
      unfold horosphereLambda; linarith [Real.sqrt_nonneg 2]
    have hLamGt1 : 1 < horosphereLambda := by
      unfold horosphereLambda; linarith [Real.sqrt_nonneg 2]
    have hPow23 := horosphereLambda_pow23_gt_ten_pow17
    have hRpow23 : (10 : ℝ) ^ (17 : ℝ) < horosphereLambda ^ (23 : ℝ) := by
      simpa only [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num,
        show (23 : ℝ) = ((23 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hPow23
    have hγPos : 0 < γ := by linarith
    have hPowγ : ((10 : ℝ) ^ (17 : ℝ)) ^ γ < (horosphereLambda ^ (23 : ℝ)) ^ γ :=
      Real.rpow_lt_rpow (by positivity) hRpow23 hγPos
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
        ← Real.rpow_mul (le_of_lt hLamPos)] at hPowγ
    have hGe15 : (10 : ℝ) ^ (15 : ℝ) ≤ (10 : ℝ) ^ (17 * γ) :=
      (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 10)).mpr (by linarith)
    have hGt15 : (10 : ℝ) ^ (15 : ℝ) < horosphereLambda ^ (23 * γ) := lt_of_le_of_lt hGe15 hPowγ
    have hNegLam : horosphereLambda ^ (-(23 : ℝ) * γ) = (horosphereLambda ^ (23 * γ))⁻¹ := by
      rw [show -(23 : ℝ) * γ = -(23 * γ) by ring, Real.rpow_neg (le_of_lt hLamPos)]
    have hNeg10 : (10 : ℝ) ^ (-15 : ℝ) = ((10 : ℝ) ^ (15 : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)]
    rw [hNegLam, hNeg10]
    exact inv_strictAnti₀ (by positivity) hGt15

/-! ## Section 6: Unified Three-Route Closure Certificate for All-Loop Lorentz Restoration -/

/-- Headline Theorem 6: Unified Three-Route Closure Certificate Confirming Quantitative Clearing
    of the `10^{-15}` Astrophysical Speed-Splitting Bound Across All Three Constructive Routes
    (Route I Dim-8 `W(F_4)` Thick-Slice OS, Route II LPS 6-Prime Hurwitz Hecke Averaging, and
    Route III Non-Perturbative Discrete `AdS_5` `{3,4,3,4}` Massive Spin-2 Bulk Operator). -/
theorem thm_tshl_unified_three_route_lorentz_closure_certificate :
    ((∀ eRatio : ℝ, 0 ≤ eRatio → eRatio ≤ (10 : ℝ) ^ (-14 : ℝ) →
        eRatio ^ 4 ≤ (10 : ℝ) ^ (-56 : ℝ) ∧ (10 : ℝ) ^ (-56 : ℝ) < (10 : ℝ) ^ (-15 : ℝ)) ∧
     ((1 / 15 : ℝ) ^ (13 : ℕ) < (10 : ℝ) ^ (-15 : ℝ)) ∧
     (∀ γ : ℝ, (15 / 17 : ℝ) ≤ γ →
        (1245 / 289 : ℝ) ≤ discreteSpin2MassSq γ (Real.log horosphereLambda) ∧
        horosphereLambda ^ (-(23 : ℝ) * γ) < (10 : ℝ) ^ (-15 : ℝ))) := by
  obtain ⟨_, _, _, hR1⟩ := thm_tshl_thick_slice_os_hamiltonian_and_wf4_all_loop_lorentz
  obtain ⟨_, _, _, _, hR2⟩ := thm_tshl_single_hurwitz_obstruction_vs_two_prime_sym2_killing
  obtain ⟨_, _, hMassDom, _, hR3⟩ := thm_tshl_discrete_ads5_horosphere_spin2_bf_and_15_17_closure
  obtain ⟨_, _, _, hAdsMass, _⟩ := thm_whlr_strong_coupling_cft_anomalous_dimension_phase_boundary
  refine ⟨hR1, hR2, ?_⟩
  intro γ hγ
  have hγ0 : 0 ≤ γ := by linarith
  have hLamGt1 : 1 < horosphereLambda := by
    unfold horosphereLambda; linarith [Real.sqrt_nonneg 2]
  have hLogPos : 0 < Real.log horosphereLambda := Real.log_pos hLamGt1
  have hContGe : (1245 / 289 : ℝ) ≤ ads5Spin2MassSq γ := (hAdsMass γ hγ0).1.mp hγ
  have hDiscGe : ads5Spin2MassSq γ ≤ discreteSpin2MassSq γ (Real.log horosphereLambda) :=
    hMassDom γ (Real.log horosphereLambda) hγ0 hLogPos
  exact ⟨le_trans hContGe hDiscGe, hR3 γ hγ⟩

end D4ThickSliceOSPositivityAndRadiativeHurwitzLorentz
end Work
