module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.D4Roots
public import Work.Base.Spin10
public import Work.ReggeDec24Cell

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Hurwitz `(1 + i)` Self-Dual Refinement, Simplicial Gauge Covariance, and `D_4` HJL Bounds

Scope: Six constructive algebraic, combinatorial, and spectral theorems for isotropic self-dual
refinement of the 4D `D_4` lattice and gauge-covariant simplicial interpolation:
(1) Exact Hurwitz prime `π_2 = 1 + i` left multiplication `M_{π_2}` on `D_4`: norm scaling
    `‖M_{π_2} v‖^2 = 2 ‖v‖^2`, exact self-dual sublattice characterization `M_{π_2} D_4 = 2 D_4^*`,
    index `[D_4 : π_2 D_4] = 4` via 4 explicit coset representatives bijecting onto `(ZMod 2)^2`,
    exact two-step doubling `M_{π_2}^2 D_4 = 2 D_4` with index `[D_4 : 2 D_4] = 16`, and exact
    `W(F_4)` rank-2 and rank-4 spherical 5-design isotropy preservation on `π_2 R_24`;
(2) Exact `100%` transverse cross-coupling obstruction on coordinate-axis slabs `x_0 = const` of
    `D_4` (all 12 slab-crossing roots shift a transverse coordinate by `±1`, vs `0/2` on `ℤ^4`)
    and exact rank-2 / rank-4 isotropy breakdown under single-axis rectangular scaling `s ≠ ±1`
    (trisection `s = 3` gives `108 ≠ 12` and `972 ≠ 12`);
(3) Exact 6-path octahedral 2-hop diamond decomposition for all 24 coarse roots `w ∈ π_2 R_24`
    (orthogonal legs splitting `2 + 2 + 2` across the 3 nontrivial cosets of `D_4 / π_2 D_4`),
    constructive combinatorial face counts `(8, 24, 32, 16)` (`χ = 0`) and coned 16-simplex
    subdivision `(9, 32, 56, 48, 16)` (`χ = 1`) verified across all 3 nontrivial cosets
    `cosetRep4 1..3`, exact 4-vertex shared coarse tetrahedron between adjacent 16-cell centers,
    and dual boundary/coboundary nilpotency `∂^2 = 0` and `δ^2 = 0` on `Δ^4`;
(4) Exact local unitary gauge covariance of 2-hop compositions, triangular plaquette traces and
    Frobenius defects, and the 16-cell chordal Frobenius Dirichlet energy over
    `Matrix (Fin n) (Fin n) ℂ`, paired with exact Banach submultiplicativity, reverse square-root
    contraction, complex unitary geodesic-midpoint halving, and the HJL plaquette-curvature
    contraction and rough-orbit breakdown bounds;
(5) Exact 4-simplex Abelian (or Cartan-projected) Alexander-Whitney cup-product Chern-Simons
    transgression `δ_3(A ⌣ δ_1 A) = (δ_1 A) ⌣ (δ_1 A)` over any commutative ring `R` (non-Abelian
    Chern-Simons cochains require additional commutator and cubic `A^3` terms not formalized here),
    interior-face cancellation, `Spin(10)` half-spinor ordered traces `Δ_1 = Δ_2 = Δ_3 = Δ_4 = 0`
    and `Δ_5 = 3840 ∏ h_a ≠ 0`, and `SU(5)` `10 ⊕ 5bar` cubic anomaly cancellation
    `Tr_{10⊕5bar}(H^3) = 0` vs anomalous controls, linked to all 5 local Standard Model anomaly
    cancellations and Witten `SU(2)_L` doublet parity in `Work.Base.Spin10`;
(6) Exact `D_4` vs `ℤ^4` free Hermitian Wilson-Dirac two-sided spectral bounds across three
    normalizations: coordinate-unit `r = 1, M = 1` (`H_{W,D4}^2(p) ∈ [1, 25/9]`, `9×` doubler-band
    compression, `ρ(25/9) = 1/4`), unit-edge `a_nn = 1, r_nn = 1, M̃ = 2` (`[2, 100/9]`, `κ = 50/9`,
    `4.5×` compression; sharing lower bound `2` with uniform `2 H_{W,D4}^2 ∈ [2, 50/9]`), and unit-edge matched bare
    mass `a_nn = 1, r_nn = 1, M̃ = 1` (`[1, 169/9]`, `ρ(169/9) = 5/8 < 3/4 = ρ(49)`), plus an
    explicit spectral-flow zero-crossing witness establishing the open rough-orbit boundary.

Does not prove: Eliminating finite-`ε` Lüscher admissibility completely on arbitrarily rough
non-perturbative `Q ≠ 0` gauge orbits, non-Abelian simplicial Chern-Simons cochains (with cubic
`A^3` terms), non-perturbative continuum chiral gauge theory existence, or exponential-volume
sign-problem elimination (all remain candidly open).

Six public headline theorems:
1. `Work.D4HurwitzSimplicialRefinement.thm_dhsr_hurwitz_pi2_self_dual_refinement_and_isotropy`
2. `Work.D4HurwitzSimplicialRefinement.thm_dhsr_slab_transverse_obstruction_and_anisotropy`
3. `Work.D4HurwitzSimplicialRefinement.thm_dhsr_simplicial_16cell_subdivision_and_diamond_paths`
4. `Work.D4HurwitzSimplicialRefinement.thm_dhsr_gauge_covariance_and_admissibility_contraction`
5. `Work.D4HurwitzSimplicialRefinement.thm_dhsr_chern_simons_transgression_and_anomaly_polynomials`
6. `Work.D4HurwitzSimplicialRefinement.thm_dhsr_d4_vs_z4_hjl_spectral_gap_and_open_scope`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4HurwitzSimplicialRefinement

open scoped Matrix
open Work.Base.D4
open Work.ReggeDec24Cell

/-! ## Section 1: Exact Hurwitz `(1 + i)` Self-Dual Refinement `2 D_4 ⊂ (1 + i) D_4 ⊂ D_4` -/

/-- Left multiplication matrix `M_{π_2}` for the Hurwitz prime `π_2 = 1 + i` (`N(π_2) = 2`). -/
def matPi2 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1  | 0, 1 => -1
    | 1, 0 => 1  | 1, 1 => 1
    | 2, 2 => 1  | 2, 3 => -1
    | 3, 2 => 1  | 3, 3 => 1
    | _, _ => 0

/-- Left multiplication matrix `M_i` for the quaternion unit `i` (`M_{π_2}^2 = 2 M_i`). -/
def matUnitI : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => -1
    | 1, 0 => 1
    | 2, 3 => -1
    | 3, 2 => 1
    | _, _ => 0

/-- Membership predicate for the 4D checkerboard lattice `D_4 ⊂ ℤ^4`. -/
def isD4Vec (x : Fin 4 → ℤ) : Prop :=
  (x 0 + x 1 + x 2 + x 3) % 2 = 0

/-- Membership predicate for `(1 + i) D_4 = 2 D_4^*`: all four coordinates share mod-2 parity. -/
def isPi2D4Vec (x : Fin 4 → ℤ) : Prop :=
  x 0 % 2 = x 1 % 2 ∧ x 1 % 2 = x 2 % 2 ∧ x 2 % 2 = x 3 % 2

/-- Membership predicate for `2 D_4`: all coordinates even and coordinate sum divisible by `4`. -/
def isTwoD4Vec (x : Fin 4 → ℤ) : Prop :=
  x 0 % 2 = 0 ∧ x 1 % 2 = 0 ∧ x 2 % 2 = 0 ∧ x 3 % 2 = 0 ∧
  (x 0 + x 1 + x 2 + x 3) % 4 = 0

/-- Linear quotient homomorphism `D_4 → (ZMod 2) × (ZMod 2)` with kernel `(1 + i) D_4`. -/
def pi2CosetMap (x : Fin 4 → ℤ) : ZMod 2 × ZMod 2 :=
  (((x 0 + x 1 : ℤ) : ZMod 2), ((x 1 + x 3 : ℤ) : ZMod 2))

/-- Explicit `4` coset representatives of `D_4 / (1 + i) D_4`. -/
def cosetRep4 (k : Fin 4) : Fin 4 → ℤ :=
  match k.val with
  | 0 => ![0, 0, 0, 0]
  | 1 => ![1, 0, 1, 0]
  | 2 => ![0, 1, 1, 0]
  | _ => ![1, 1, 0, 0]

/-- Linear quotient map `D_4 → (ZMod 2)^4` with kernel `2 D_4`. -/
def twoD4CosetMap (x : Fin 4 → ℤ) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  (((x 0 : ℤ) : ZMod 2), ((x 1 : ℤ) : ZMod 2), ((x 2 : ℤ) : ZMod 2),
    (((x 0 + x 1 + x 2 + x 3) / 2 : ℤ) : ZMod 2))

/-- Explicit `16` coset representatives of `D_4 / 2 D_4`. -/
def cosetRep16 (k : Fin 16) : Fin 4 → ℤ :=
  let b0 : ℤ := (k.val % 2 : ℕ)
  let b1 : ℤ := ((k.val / 2) % 2 : ℕ)
  let b2 : ℤ := ((k.val / 4) % 2 : ℕ)
  let b3 : ℤ := ((k.val / 8) % 2 : ℕ)
  let p3 : ℤ := (b0 + b1 + b2) % 2
  let half : ℤ := (b0 + b1 + b2 + p3) / 2
  if half % 2 = b3 then ![b0, b1, b2, p3] else ![b0 + 2, b1, b2, p3]

/-- The `24` minimal vectors `π_2 R_24` of `(1 + i) D_4 = 2 D_4^*` (dual 24-cell, norm^2 = 4). -/
def pi2Root24 (r : Fin 24) (μ : Fin 4) : ℤ :=
  matPi2.mulVec (root24 r) μ

private theorem matPi2_mulVec_eval (x : Fin 4 → ℤ) :
    matPi2.mulVec x 0 = x 0 - x 1 ∧
    matPi2.mulVec x 1 = x 0 + x 1 ∧
    matPi2.mulVec x 2 = x 2 - x 3 ∧
    matPi2.mulVec x 3 = x 2 + x 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [matPi2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem matPi2_transpose_mul_self :
    matPi2.transpose * matPi2 = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

private theorem matPi2_sq_eq_two_matUnitI :
    matPi2 * matPi2 = (2 : ℤ) • matUnitI := by
  decide

private theorem matPi2_det : matPi2.det = 4 := by
  decide

private theorem matUnitI_preserves_d4 (x : Fin 4 → ℤ) :
    isD4Vec x ↔ isD4Vec (matUnitI.mulVec x) := by
  have h0 : matUnitI.mulVec x 0 = -x 1 := by
    simp [matUnitI, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h1 : matUnitI.mulVec x 1 = x 0 := by
    simp [matUnitI, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h2 : matUnitI.mulVec x 2 = -x 3 := by
    simp [matUnitI, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h3 : matUnitI.mulVec x 3 = x 2 := by
    simp [matUnitI, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  unfold isD4Vec
  rw [h0, h1, h2, h3]
  omega

private theorem matUnitI_inv_mul :
    matUnitI.transpose * matUnitI = (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    matUnitI * matUnitI.transpose = (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

private theorem pi2CosetMap_eq_zero_iff (x : Fin 4 → ℤ) :
    pi2CosetMap x = (0, 0) ↔ (2 : ℤ) ∣ (x 0 + x 1) ∧ (2 : ℤ) ∣ (x 1 + x 3) := by
  unfold pi2CosetMap
  rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast

private theorem cosetRep4_isD4 : ∀ k : Fin 4, isD4Vec (cosetRep4 k) := by
  intro k
  unfold isD4Vec
  revert k
  decide

private theorem cosetRep4_bijective :
    Function.Bijective (fun k : Fin 4 => pi2CosetMap (cosetRep4 k)) := by
  constructor
  · intro i j hij
    revert i j hij
    decide
  · intro z
    revert z
    decide

private theorem cosetRep16_isD4 : ∀ k : Fin 16, isD4Vec (cosetRep16 k) := by
  intro k
  unfold isD4Vec
  revert k
  decide

private theorem cosetRep16_bijective :
    Function.Bijective (fun k : Fin 16 => twoD4CosetMap (cosetRep16 k)) := by
  constructor
  · intro i j hij
    revert i j hij
    decide
  · intro z
    revert z
    decide

private theorem pi2Root24_normSq : ∀ r : Fin 24, (∑ μ : Fin 4, pi2Root24 r μ ^ 2) = 4 := by
  decide

private theorem pi2Root24_dot_eq_transpose {R : Type*} [CommRing R] (r : Fin 24) (k : Fin 4 → R) :
    (∑ μ : Fin 4, (pi2Root24 r μ : R) * k μ) =
      ∑ ν : Fin 4, (root24 r ν : R) *
        (![k 0 + k 1, -k 0 + k 1, k 2 + k 3, -k 2 + k 3] ν) := by
  have h := matPi2_mulVec_eval (root24 r)
  simp only [Fin.sum_univ_four, pi2Root24, h.1, h.2.1, h.2.2.1, h.2.2.2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_sub, Int.cast_add]
  ring

private theorem pi2_transpose_normSq {R : Type*} [CommRing R] (k : Fin 4 → R) :
    (∑ ν : Fin 4, (![k 0 + k 1, -k 0 + k 1, k 2 + k 3, -k 2 + k 3] ν) ^ 2) =
      2 * ∑ μ : Fin 4, k μ ^ 2 := by
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem pi2Root24_moments {R : Type*} [CommRing R] (k : Fin 4 → R) :
    (∑ r : Fin 24, (∑ μ : Fin 4, (pi2Root24 r μ : R) * k μ) ^ 2) =
      24 * ∑ μ : Fin 4, k μ ^ 2 ∧
    (∑ r : Fin 24, (∑ μ : Fin 4, (pi2Root24 r μ : R) * k μ) ^ 4) =
      48 * (∑ μ : Fin 4, k μ ^ 2) ^ 2 := by
  let k' : Fin 4 → R := ![k 0 + k 1, -k 0 + k 1, k 2 + k 3, -k 2 + k 3]
  constructor
  · simp_rw [pi2Root24_dot_eq_transpose]
    rw [root24_sum_dot_sq k', pi2_transpose_normSq k]
    ring
  · simp_rw [pi2Root24_dot_eq_transpose]
    rw [root24_sum_dot_pow4 k', pi2_transpose_normSq k]
    ring

/-- Theorem 1 (Exact Hurwitz `π_2 = 1 + i` Isotropic Self-Dual Refinement `2 D_4 ⊂ (1+i) D_4 ⊂ D_4`):
    1. `M_{π_2}^T M_{π_2} = 2 I_4`, `det M_{π_2} = 4`, and `‖M_{π_2} v‖^2 = 2 ‖v‖^2` over any
       commutative ring `R`.
    2. Exact sublattice identity: for `x ∈ D_4`, `x ∈ M_{π_2} D_4 ↔ isPi2D4Vec x ↔ pi2CosetMap x = 0`,
       and `cosetRep4 : Fin 4 → D_4` bijects onto `(ZMod 2)^2`, giving `[D_4 : π_2 D_4] = 4` with
       unique coset decomposition `x = cosetRep4 r + M_{π_2} y` (`y ∈ D_4`).
    3. Exact two-step doubling: `M_{π_2}^2 = 2 M_i`, `M_{π_2}^2 D_4 = 2 D_4`, and
       `cosetRep16 : Fin 16 → D_4` bijects onto `(ZMod 2)^4`, giving `[D_4 : 2 D_4] = 16`.
    4. Exact `W(F_4)` spherical 5-design isotropy preservation on `π_2 R_24` over every
       `[CommRing R]` (`∑ (π_2 v · k)^2 = 24 |k|^2`, `∑ (π_2 v · k)^4 = 48 (|k|^2)^2`) and unit-norm
       invariant equality `∑ ((Q_{π_2} v) · k)^4 = 12 (|k|^2)^2 = ∑ (v · k)^4` over `ℝ`. -/
theorem thm_dhsr_hurwitz_pi2_self_dual_refinement_and_isotropy :
    -- 1. Gram matrix, determinant, and universal norm-2 scaling
    (matPi2.transpose * matPi2 = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
     matPi2.det = 4 ∧
     ∀ (R : Type*) [CommRing R] (v : Fin 4 → R),
       (v 0 - v 1) ^ 2 + (v 0 + v 1) ^ 2 + (v 2 - v 3) ^ 2 + (v 2 + v 3) ^ 2 =
         2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)) ∧
    -- 2. Exact sublattice characterization and index [D_4 : (1+i) D_4] = 4 with unique coset split
    ((∀ x : Fin 4 → ℤ, isD4Vec x →
       ((∃ y : Fin 4 → ℤ, isD4Vec y ∧ matPi2.mulVec y = x) ↔ isPi2D4Vec x) ∧
       (isPi2D4Vec x ↔ pi2CosetMap x = (0, 0))) ∧
     (∀ k : Fin 4, isD4Vec (cosetRep4 k)) ∧
     Function.Bijective (fun k : Fin 4 => pi2CosetMap (cosetRep4 k)) ∧
     (∀ x : Fin 4 → ℤ, isD4Vec x →
       ∃! k : Fin 4, ∃ y : Fin 4 → ℤ, isD4Vec y ∧
         ∀ μ : Fin 4, x μ = cosetRep4 k μ + matPi2.mulVec y μ)) ∧
    -- 3. Exact two-step doubling M_{pi2}^2 D_4 = 2 D_4 and index [D_4 : 2 D_4] = 16
    (matPi2 * matPi2 = (2 : ℤ) • matUnitI ∧
     (∀ x : Fin 4 → ℤ, isD4Vec x →
       ((∃ y : Fin 4 → ℤ, isD4Vec y ∧ (matPi2 * matPi2).mulVec y = x) ↔ isTwoD4Vec x) ∧
       (isTwoD4Vec x ↔ twoD4CosetMap x = (0, 0, 0, 0))) ∧
     (∀ k : Fin 16, isD4Vec (cosetRep16 k)) ∧
     Function.Bijective (fun k : Fin 16 => twoD4CosetMap (cosetRep16 k))) ∧
    -- 4. Exact W(F_4) rank-2 and rank-4 spherical 5-design preservation on pi_2 R_24
    ((∀ r : Fin 24, (∑ μ : Fin 4, pi2Root24 r μ ^ 2) = 4) ∧
     (∀ (R : Type*) [CommRing R] (k : Fin 4 → R),
       (∑ r : Fin 24, (∑ μ : Fin 4, (pi2Root24 r μ : R) * k μ) ^ 2) =
         24 * ∑ μ : Fin 4, k μ ^ 2 ∧
       (∑ r : Fin 24, (∑ μ : Fin 4, (pi2Root24 r μ : R) * k μ) ^ 4) =
         48 * (∑ μ : Fin 4, k μ ^ 2) ^ 2) ∧
     (∀ k : Fin 4 → ℝ,
       (∑ r : Fin 24,
         (∑ μ : Fin 4, ((1 / Real.sqrt 2 : ℝ) * (pi2Root24 r μ : ℝ)) * k μ) ^ 4) =
         12 * (∑ μ : Fin 4, k μ ^ 2) ^ 2)) := by
  have hPi2Char : ∀ x : Fin 4 → ℤ, isD4Vec x →
      ((∃ y : Fin 4 → ℤ, isD4Vec y ∧ matPi2.mulVec y = x) ↔ isPi2D4Vec x) ∧
      (isPi2D4Vec x ↔ pi2CosetMap x = (0, 0)) := by
    intro x hx
    unfold isD4Vec at hx
    have hKer : isPi2D4Vec x ↔ pi2CosetMap x = (0, 0) := by
      rw [pi2CosetMap_eq_zero_iff]
      unfold isPi2D4Vec
      constructor
      · intro ⟨h01, h12, h23⟩
        exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩
      · intro ⟨hd1, hd2⟩
        have hm1 : (x 0 + x 1) % 2 = 0 := Int.emod_eq_zero_of_dvd hd1
        have hm2 : (x 1 + x 3) % 2 = 0 := Int.emod_eq_zero_of_dvd hd2
        omega
    refine ⟨?_, hKer⟩
    constructor
    · rintro ⟨y, hy, rfl⟩
      have he := matPi2_mulVec_eval y
      unfold isD4Vec at hy
      unfold isPi2D4Vec
      rw [he.1, he.2.1, he.2.2.1, he.2.2.2]
      omega
    · intro hpi
      unfold isPi2D4Vec at hpi
      refine ⟨![(x 0 + x 1) / 2, (-x 0 + x 1) / 2, (x 2 + x 3) / 2, (-x 2 + x 3) / 2], ?_, ?_⟩
      · unfold isD4Vec
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
      · ext i
        have he := matPi2_mulVec_eval
          ![(x 0 + x 1) / 2, (-x 0 + x 1) / 2, (x 2 + x 3) / 2, (-x 2 + x 3) / 2]
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue]
          rw [he.1]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          omega
        · simp only [Fin.mk_one, Fin.isValue]
          rw [he.2.1]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          omega
        · simp only [Fin.reduceFinMk, Fin.isValue]
          rw [he.2.2.1]
          simp only [Matrix.cons_val]
          omega
        · simp only [Fin.reduceFinMk, Fin.isValue]
          rw [he.2.2.2]
          simp only [Matrix.cons_val]
          omega
  have hUniqueSplit : ∀ x : Fin 4 → ℤ, isD4Vec x →
      ∃! k : Fin 4, ∃ y : Fin 4 → ℤ, isD4Vec y ∧
        ∀ μ : Fin 4, x μ = cosetRep4 k μ + matPi2.mulVec y μ := by
    intro x hx
    obtain ⟨k, hk⟩ := cosetRep4_bijective.2 (pi2CosetMap x)
    refine ⟨k, ?_, ?_⟩
    · let d : Fin 4 → ℤ := fun μ => x μ - cosetRep4 k μ
      have hd4 : isD4Vec d := by
        have hck := cosetRep4_isD4 k
        unfold isD4Vec at hx hck ⊢
        simp only [d]
        omega
      have hdk : pi2CosetMap d = (0, 0) := by
        have hSub : pi2CosetMap d =
            ((pi2CosetMap x).1 - (pi2CosetMap (cosetRep4 k)).1,
             (pi2CosetMap x).2 - (pi2CosetMap (cosetRep4 k)).2) := by
          unfold pi2CosetMap
          simp only [d, Prod.mk.injEq, Int.cast_sub, Int.cast_add]
          constructor <;> ring
        dsimp only at hk
        rw [hSub, hk, sub_self, sub_self]
      have hpi : isPi2D4Vec d := (hPi2Char d hd4).2.mpr hdk
      obtain ⟨y, hy, hyEq⟩ := (hPi2Char d hd4).1.mpr hpi
      refine ⟨y, hy, fun μ => ?_⟩
      have hμ := congrFun hyEq μ
      simp only [d] at hμ
      linarith
    · intro k' ⟨y, hy, hEq⟩
      apply cosetRep4_bijective.1
      rw [hk]
      have hpy : pi2CosetMap (matPi2.mulVec y) = (0, 0) := by
        have h1 : isPi2D4Vec (matPi2.mulVec y) :=
          (hPi2Char (matPi2.mulVec y) (by
            have he := matPi2_mulVec_eval y
            unfold isD4Vec at hy ⊢
            rw [he.1, he.2.1, he.2.2.1, he.2.2.2]; omega)).1.mp ⟨y, hy, rfl⟩
        exact (hPi2Char (matPi2.mulVec y) (by
          have he := matPi2_mulVec_eval y
          unfold isD4Vec at hy ⊢
          rw [he.1, he.2.1, he.2.2.1, he.2.2.2]; omega)).2.mp h1
      have hAdd : pi2CosetMap x =
          ((pi2CosetMap (cosetRep4 k')).1 + (pi2CosetMap (matPi2.mulVec y)).1,
           (pi2CosetMap (cosetRep4 k')).2 + (pi2CosetMap (matPi2.mulVec y)).2) := by
        unfold pi2CosetMap
        simp only [hEq 0, hEq 1, hEq 3, Prod.mk.injEq, Int.cast_add]
        constructor <;> ring
      rw [hAdd, hpy]
      simp
  have hTwoChar : ∀ x : Fin 4 → ℤ, isD4Vec x →
      ((∃ y : Fin 4 → ℤ, isD4Vec y ∧ (matPi2 * matPi2).mulVec y = x) ↔ isTwoD4Vec x) ∧
      (isTwoD4Vec x ↔ twoD4CosetMap x = (0, 0, 0, 0)) := by
    intro x hx
    have hKer2 : isTwoD4Vec x ↔ twoD4CosetMap x = (0, 0, 0, 0) := by
      unfold isD4Vec at hx
      unfold isTwoD4Vec twoD4CosetMap
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq,
        ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
        ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_cast
      constructor
      · intro ⟨h0, h1, h2, _, hs⟩
        exact ⟨Int.dvd_of_emod_eq_zero h0, Int.dvd_of_emod_eq_zero h1,
          Int.dvd_of_emod_eq_zero h2, Int.dvd_of_emod_eq_zero (by omega)⟩
      · intro ⟨d0, d1, d2, ds⟩
        have h0 : x 0 % 2 = 0 := Int.emod_eq_zero_of_dvd d0
        have h1 : x 1 % 2 = 0 := Int.emod_eq_zero_of_dvd d1
        have h2 : x 2 % 2 = 0 := Int.emod_eq_zero_of_dvd d2
        have hs : ((x 0 + x 1 + x 2 + x 3) / 2) % 2 = 0 := Int.emod_eq_zero_of_dvd ds
        omega
    refine ⟨?_, hKer2⟩
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [matPi2_sq_eq_two_matUnitI]
      have hz := (matUnitI_preserves_d4 y).mp hy
      have hSc : ∀ μ : Fin 4, ((2 : ℤ) • matUnitI).mulVec y μ = 2 * matUnitI.mulVec y μ := by
        intro μ
        rw [Matrix.smul_mulVec]
        rfl
      unfold isD4Vec at hz
      unfold isTwoD4Vec
      rw [hSc 0, hSc 1, hSc 2, hSc 3]
      omega
    · intro h2
      rcases h2 with ⟨hx0, hx1, hx2, hx3, hxs⟩
      let z : Fin 4 → ℤ := fun μ => x μ / 2
      have hz : isD4Vec z := by
        unfold isD4Vec
        simp only [z]
        omega
      let y : Fin 4 → ℤ := matUnitI.transpose.mulVec z
      have hy : isD4Vec y := by
        have hI : matUnitI.mulVec y = z := by
          simp only [y, Matrix.mulVec_mulVec, matUnitI_inv_mul.2, Matrix.one_mulVec]
        exact (matUnitI_preserves_d4 y).mpr (hI ▸ hz)
      refine ⟨y, hy, ?_⟩
      rw [matPi2_sq_eq_two_matUnitI]
      ext μ
      have hI : matUnitI.mulVec y = z := by
        simp only [y, Matrix.mulVec_mulVec, matUnitI_inv_mul.2, Matrix.one_mulVec]
      have hSc : ((2 : ℤ) • matUnitI).mulVec y μ = 2 * z μ := by
        rw [Matrix.smul_mulVec, hI]
        rfl
      rw [hSc]
      simp only [z]
      fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega
  refine ⟨⟨matPi2_transpose_mul_self, matPi2_det, fun R _ v => by ring⟩,
    ⟨hPi2Char, cosetRep4_isD4, cosetRep4_bijective, hUniqueSplit⟩,
    ⟨matPi2_sq_eq_two_matUnitI, hTwoChar, cosetRep16_isD4, cosetRep16_bijective⟩,
    ⟨pi2Root24_normSq, fun R _ k => pi2Root24_moments k, ?_⟩⟩
  · intro k
    have h4 := (pi2Root24_moments k).2
    have hFac : ∀ r : Fin 24,
        (∑ μ : Fin 4, ((1 / Real.sqrt 2 : ℝ) * (pi2Root24 r μ : ℝ)) * k μ) ^ 4 =
          (1 / Real.sqrt 2 : ℝ) ^ 4 * (∑ μ : Fin 4, (pi2Root24 r μ : ℝ) * k μ) ^ 4 := by
      intro r
      have hIn : (∑ μ : Fin 4, ((1 / Real.sqrt 2 : ℝ) * (pi2Root24 r μ : ℝ)) * k μ) =
          (1 / Real.sqrt 2 : ℝ) * ∑ μ : Fin 4, (pi2Root24 r μ : ℝ) * k μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => by ring
      rw [hIn, mul_pow]
    simp_rw [hFac, ← Finset.mul_sum, h4]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hPow4 : (1 / Real.sqrt 2 : ℝ) ^ 4 = 1 / 4 := by
      have hsq : (1 / Real.sqrt 2 : ℝ) ^ 4 = ((1 / Real.sqrt 2 : ℝ) ^ 2) ^ 2 := by ring
      rw [hsq, div_pow, one_pow, hs2]
      norm_num
    rw [hPow4]
    ring

/-! ## Section 2: Coordinate-Axis Slab Transverse Cross-Coupling Obstruction & Anisotropy -/

/-- Number of `D_4` roots crossing the `x_0 = const` slab (`r_0 ≠ 0`). -/
def d4SlabCrossingCount : ℕ :=
  ((List.finRange 24).filter fun r => decide (root24 r 0 ≠ 0)).length

/-- Number of slab-crossing `D_4` roots that also shift a transverse coordinate (`r_1^2+r_2^2+r_3^2 > 0`). -/
def d4SlabTransverseCount : ℕ :=
  ((List.finRange 24).filter fun r =>
    decide (root24 r 0 ≠ 0 ∧ root24 r 1 ^ 2 + root24 r 2 ^ 2 + root24 r 3 ^ 2 > 0)).length

/-- Number of `ℤ^4` axial neighbors crossing `x_0 = const` (`v_0 ≠ 0`). -/
def z4SlabCrossingCount : ℕ :=
  ((List.finRange 8).filter fun i => decide (z4Neighbor i 0 ≠ 0)).length

/-- Number of slab-crossing `ℤ^4` neighbors with a nonzero transverse shift. -/
def z4SlabTransverseCount : ℕ :=
  ((List.finRange 8).filter fun i =>
    decide (z4Neighbor i 0 ≠ 0 ∧ z4Neighbor i 1 ^ 2 + z4Neighbor i 2 ^ 2 + z4Neighbor i 3 ^ 2 > 0)).length

/-- Single-axis rectangular scaling `diag(s, 1, 1, 1)` applied to a vector `v : Fin 4 → ℤ`. -/
def scaleAxis0 (s : ℤ) (v : Fin 4 → ℤ) (μ : Fin 4) : ℤ :=
  if μ = 0 then s * v 0 else v μ

/-- Theorem 2 (Exact `100%` Transverse Slab Cross-Coupling Obstruction on `D_4` vs `ℤ^4` and
    Rectangular Single-Axis Scaling Anisotropy):
    1. Exactly `12` of the `24` `D_4` roots cross `x_0 = const`, and all `12/12` (`100%`) shift a
       transverse coordinate by `±1`; universally, every `v ∈ D_4` with `‖v‖^2 = 2` and `v_0 ≠ 0`
       satisfies `|v_0| = 1` and `v_1^2 + v_2^2 + v_3^2 = 1` (zero purely axial `D_4` roots).
    2. On `ℤ^4`, both slab-crossing neighbors `±e_0` (`2/2`) have zero transverse shift.
    3. Rectangular single-axis scaling `diag(s, 1, 1, 1)` on `R_24` preserves rank-2 isotropy if
       and only if `s^2 = 1`; for trisection `s = 3`, `M_2(0,0) = 108 ≠ 12 = M_2(1,1)` and
       `M_4(0,0,0,0) = 972 ≠ 12 = M_4(1,1,1,1)`. -/
theorem thm_dhsr_slab_transverse_obstruction_and_anisotropy :
    (d4SlabCrossingCount = 12 ∧ d4SlabTransverseCount = 12 ∧
     z4SlabCrossingCount = 2 ∧ z4SlabTransverseCount = 0) ∧
    (∀ v : Fin 4 → ℤ, isD4Vec v → (∑ μ : Fin 4, v μ ^ 2) = 2 → v 0 ≠ 0 →
      (v 0 = 1 ∨ v 0 = -1) ∧ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1) ∧
    (∀ s : ℤ,
      (∑ r : Fin 24, scaleAxis0 s (root24 r) 0 ^ 2) = 12 * s ^ 2 ∧
      (∑ r : Fin 24, scaleAxis0 s (root24 r) 1 ^ 2) = 12 ∧
      ((∑ r : Fin 24, scaleAxis0 s (root24 r) 0 ^ 2) =
       (∑ r : Fin 24, scaleAxis0 s (root24 r) 1 ^ 2) ↔ s ^ 2 = 1)) ∧
    ((∑ r : Fin 24, scaleAxis0 3 (root24 r) 0 ^ 2) = 108 ∧
     (∑ r : Fin 24, scaleAxis0 3 (root24 r) 0 ^ 4) = 972 ∧
     (∑ r : Fin 24, scaleAxis0 3 (root24 r) 1 ^ 4) = 12) := by
  have hM2_0 : ∀ s : ℤ, (∑ r : Fin 24, scaleAxis0 s (root24 r) 0 ^ 2) = 12 * s ^ 2 := by
    intro s
    have hStep : ∀ r : Fin 24, scaleAxis0 s (root24 r) 0 ^ 2 = s ^ 2 * (root24 r 0 * root24 r 0) := by
      intro r
      unfold scaleAxis0
      simp only [↓reduceIte]
      ring
    simp_rw [hStep, ← Finset.mul_sum]
    have hm := root24_moment2 0 0
    unfold deltaZ at hm
    simp only [↓reduceIte, mul_one] at hm
    rw [hm]
    ring
  have hM2_1 : ∀ s : ℤ, (∑ r : Fin 24, scaleAxis0 s (root24 r) 1 ^ 2) = 12 := by
    intro s
    have hStep : ∀ r : Fin 24, scaleAxis0 s (root24 r) 1 ^ 2 = root24 r 1 * root24 r 1 := by
      intro r
      unfold scaleAxis0
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, sq]
    simp_rw [hStep]
    have hm := root24_moment2 1 1
    unfold deltaZ at hm
    simp only [↓reduceIte, mul_one] at hm
    exact hm
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro v _ hNorm h0
    simp only [Fin.sum_univ_four] at hNorm
    have h0sq_le : v 0 ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h0_pm : v 0 = 1 ∨ v 0 = -1 := by
      by_contra hne
      have hge2 : v 0 ≤ -2 ∨ 2 ≤ v 0 := by omega
      rcases hge2 with hle | hge <;> nlinarith
    have h0sq : v 0 ^ 2 = 1 := by rcases h0_pm with h | h <;> rw [h] <;> norm_num
    exact ⟨h0_pm, by linarith⟩
  · intro s
    refine ⟨hM2_0 s, hM2_1 s, ?_⟩
    rw [hM2_0 s, hM2_1 s]
    constructor <;> intro h <;> linarith

/-! ## Section 3: 6-Path `(1 + i)` Diamonds, 16-Cell 4-Simplex Subdivision, and `∂^2 = 0` -/

/-- All ordered fine `D_4` 2-hop paths `(r_1, r_2)` summing to coarse root `π_2 R_24[k]`. -/
def pi2TwoHopPairs (k : Fin 24) : List (Fin 24 × Fin 24) :=
  ((List.finRange 24).flatMap fun r1 =>
    (List.finRange 24).map fun r2 => (r1, r2)).filter fun p =>
      decide (∀ μ : Fin 4, root24 p.1 μ + root24 p.2 μ = pi2Root24 k μ)

/-- Integer dot product between two `D_4` roots. -/
def rootDot (r1 r2 : Fin 24) : ℤ :=
  ∑ μ : Fin 4, root24 r1 μ * root24 r2 μ

/-- Squared Euclidean distance between two integer 4-vectors. -/
def vecDistSq (x y : Fin 4 → ℤ) : ℤ :=
  ∑ μ : Fin 4, (x μ - y μ) ^ 2

/-- Explicit `8` coarse vertices surrounding fine center `c ∈ D_4 \ (1+i) D_4`. -/
def cell16CoarseVertsAt (c : Fin 4 → ℤ) : List (Fin 4 → ℤ) :=
  (List.finRange 24).filterMap fun r =>
    let x : Fin 4 → ℤ := fun μ => c μ + root24 r μ
    if decide (x 0 % 2 = x 1 % 2 ∧ x 1 % 2 = x 2 % 2 ∧ x 2 % 2 = x 3 % 2) then some x else none

/-- Adjacent fine 16-cell centers `c + r` (`r ∈ R_24`, `c + r ∉ (1+i) D_4`). -/
def adjacentCenterRootsAt (c : Fin 4 → ℤ) : List (Fin 24) :=
  (List.finRange 24).filter fun r =>
    let x : Fin 4 → ℤ := fun μ => c μ + root24 r μ
    !decide (x 0 % 2 = x 1 % 2 ∧ x 1 % 2 = x 2 % 2 ∧ x 2 % 2 = x 3 % 2)

/-- Shared coarse vertices between fine centers `c` and `c + root24 r`. -/
def sharedCoarseTetAt (c : Fin 4 → ℤ) (r : Fin 24) : List (Fin 4 → ℤ) :=
  (cell16CoarseVertsAt c).filter fun x =>
    decide (vecDistSq x (fun μ => c μ + root24 r μ) = 2)

/-- Constructive edge count (`‖x_a - x_b‖^2 = 4`, `a < b`) on the coarse 16-cell around `c`. -/
def cell16EdgeCountAt (c : Fin 4 → ℤ) : ℕ :=
  let vs := cell16CoarseVertsAt c
  let idx := List.range vs.length
  (idx.flatMap fun a =>
    (idx.filter fun b => a < b).filter fun b =>
      decide (vecDistSq (vs.getD a ![0,0,0,0]) (vs.getD b ![0,0,0,0]) = 4)).length

/-- Constructive triangle count (all 3 pairwise `‖x_i - x_j‖^2 = 4`, `a < b < d`) on `β_4(c)`. -/
def cell16TriCountAt (c : Fin 4 → ℤ) : ℕ :=
  let vs := cell16CoarseVertsAt c
  let idx := List.range vs.length
  let isEdge (i j : ℕ) : Bool :=
    decide (vecDistSq (vs.getD i ![0,0,0,0]) (vs.getD j ![0,0,0,0]) = 4)
  (idx.flatMap fun a =>
    (idx.filter fun b => a < b && isEdge a b).flatMap fun b =>
      idx.filter fun d => b < d && isEdge a d && isEdge b d).length

/-- Constructive tetrahedron count (all 6 pairwise `‖x_i - x_j‖^2 = 4`, `a < b < d < e`) on `β_4(c)`. -/
def cell16TetCountAt (c : Fin 4 → ℤ) : ℕ :=
  let vs := cell16CoarseVertsAt c
  let idx := List.range vs.length
  let isEdge (i j : ℕ) : Bool :=
    decide (vecDistSq (vs.getD i ![0,0,0,0]) (vs.getD j ![0,0,0,0]) = 4)
  (idx.flatMap fun a =>
    (idx.filter fun b => a < b && isEdge a b).flatMap fun b =>
      (idx.filter fun d => b < d && isEdge a d && isEdge b d).flatMap fun d =>
        idx.filter fun e => d < e && isEdge a e && isEdge b e && isEdge d e).length

/-- Canonical coset-3 fine 16-cell barycenter `c_3 = cosetRep4 3 = (1, 1, 0, 0)`. -/
def centerC3 : Fin 4 → ℤ := cosetRep4 3

private theorem pi2TwoHop_count_orth_cosets (k : Fin 24) :
    (pi2TwoHopPairs k).length = 6 ∧
    (pi2TwoHopPairs k).all (fun p => decide (rootDot p.1 p.2 = 0)) = true ∧
    ((pi2TwoHopPairs k).countP fun p => decide (pi2CosetMap (root24 p.1) = (0, 0))) = 0 ∧
    ((pi2TwoHopPairs k).countP fun p => decide (pi2CosetMap (root24 p.1) = (1, 0))) = 2 ∧
    ((pi2TwoHopPairs k).countP fun p => decide (pi2CosetMap (root24 p.1) = (1, 1))) = 2 ∧
    ((pi2TwoHopPairs k).countP fun p => decide (pi2CosetMap (root24 p.1) = (0, 1))) = 2 := by
  fin_cases k <;> decide

private theorem cell16_all_three_nontrivial_cosets (k : Fin 4) (hk : k ≠ 0) :
    (cell16CoarseVertsAt (cosetRep4 k)).length = 8 ∧
    cell16EdgeCountAt (cosetRep4 k) = 24 ∧
    cell16TriCountAt (cosetRep4 k) = 32 ∧
    cell16TetCountAt (cosetRep4 k) = 16 ∧
    (adjacentCenterRootsAt (cosetRep4 k)).length = 16 ∧
    (adjacentCenterRootsAt (cosetRep4 k)).all (fun r =>
      let tet := sharedCoarseTetAt (cosetRep4 k) r
      decide (tet.length = 4) &&
      tet.all (fun x => tet.all (fun y =>
        decide (x = y ∨ vecDistSq x y = 4)))) = true := by
  fin_cases k
  · contradiction
  · decide
  · decide
  · decide

/-- Theorem 3 (Exact 6-Path `(1 + i)` Octahedral Diamonds, Regular 16-Cell 4-Simplex Subdivision,
    Shared Coarse Tetrahedra, and Exact Dual `∂^2 = 0` / `δ^2 = 0` 4-Simplex Chain Complex):
    1. Every coarse root `w = π_2 R_24[k]` admits exact count `6` orthogonal 2-hop fine `D_4`
       paths splitting `2 + 2 + 2` across the `3` nontrivial cosets of `D_4 / (1+i) D_4` (and `0`
       in coset `0`), forming `3` orthogonal norm-2 diamonds.
    2. For ALL THREE nontrivial coset representatives `c_k = cosetRep4 k` (`k ∈ {1, 2, 3}`),
       the coarse Delaunay 16-cell `β_4(c_k)` has constructively counted boundary f-vector
       `(8, 24, 32, 16)` (`χ = 0`), coning from `c_k` yields closed f-vector
       `(9, 32, 56, 48, 16)` (`χ = 1`), and every one of its `16` adjacent fine centers shares
       an exact regular coarse tetrahedron of `4` coarse vertices at pairwise squared distance `4`.
    3. Both the oriented 4-simplex coboundary matrices (`δ_1 δ_0 = 0`, `δ_2 δ_1 = 0`, `δ_3 δ_2 = 0`)
       and their dual boundary matrices (`∂_0 ∂_1 = 0`, `∂_1 ∂_2 = 0`, `∂_2 ∂_3 = 0`) vanish
       identically over `ℤ`. -/
theorem thm_dhsr_simplicial_16cell_subdivision_and_diamond_paths :
    (∀ k : Fin 24,
      (pi2TwoHopPairs k).length = 6 ∧
      (pi2TwoHopPairs k).all (fun p => decide (rootDot p.1 p.2 = 0)) = true ∧
      ((pi2TwoHopPairs k).countP fun p => decide (pi2CosetMap (root24 p.1) = (0, 0))) = 0 ∧
      ((pi2TwoHopPairs k).countP fun p => decide (pi2CosetMap (root24 p.1) = (1, 0))) = 2 ∧
      ((pi2TwoHopPairs k).countP fun p => decide (pi2CosetMap (root24 p.1) = (1, 1))) = 2 ∧
      ((pi2TwoHopPairs k).countP fun p => decide (pi2CosetMap (root24 p.1) = (0, 1))) = 2) ∧
    (∀ k : Fin 4, k ≠ 0 →
      (cell16CoarseVertsAt (cosetRep4 k)).length = 8 ∧
      cell16EdgeCountAt (cosetRep4 k) = 24 ∧
      cell16TriCountAt (cosetRep4 k) = 32 ∧
      cell16TetCountAt (cosetRep4 k) = 16 ∧
      ((cell16CoarseVertsAt (cosetRep4 k)).length : ℤ) -
        (cell16EdgeCountAt (cosetRep4 k) : ℤ) +
        (cell16TriCountAt (cosetRep4 k) : ℤ) -
        (cell16TetCountAt (cosetRep4 k) : ℤ) = 0 ∧
      (((cell16CoarseVertsAt (cosetRep4 k)).length + 1 : ℤ) -
        (cell16EdgeCountAt (cosetRep4 k) + (cell16CoarseVertsAt (cosetRep4 k)).length : ℤ) +
        (cell16TriCountAt (cosetRep4 k) + cell16EdgeCountAt (cosetRep4 k) : ℤ) -
        (cell16TetCountAt (cosetRep4 k) + cell16TriCountAt (cosetRep4 k) : ℤ) +
        (cell16TetCountAt (cosetRep4 k) : ℤ) = 1) ∧
      (adjacentCenterRootsAt (cosetRep4 k)).length = 16 ∧
      (adjacentCenterRootsAt (cosetRep4 k)).all (fun r =>
        let tet := sharedCoarseTetAt (cosetRep4 k) r
        decide (tet.length = 4) &&
        tet.all (fun x => tet.all (fun y =>
          decide (x = y ∨ vecDistSq x y = 4)))) = true) ∧
    (simplex4D1 * simplex4D0 = 0 ∧
     simplex4D2 * simplex4D1 = 0 ∧
     simplex4D3 * simplex4D2 = 0 ∧
     simplex4D0.transpose * simplex4D1.transpose = 0 ∧
     simplex4D1.transpose * simplex4D2.transpose = 0 ∧
     simplex4D2.transpose * simplex4D3.transpose = 0) := by
  have hReg := thm_regge_simplex4_chain_complex_and_coboundary_nilpotency
  refine ⟨pi2TwoHop_count_orth_cosets, ?_, ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2, ?_, ?_, ?_⟩⟩
  · intro k hk
    obtain ⟨hv, he, htr, hte, hadj, hsh⟩ := cell16_all_three_nontrivial_cosets k hk
    refine ⟨hv, he, htr, hte, ?_, ?_, hadj, hsh⟩
    · rw [hv, he, htr, hte]; norm_num
    · rw [hv, he, htr, hte]; norm_num
  · rw [← Matrix.transpose_mul, hReg.2.2.1, Matrix.transpose_zero]
  · rw [← Matrix.transpose_mul, hReg.2.2.2.1, Matrix.transpose_zero]
  · rw [← Matrix.transpose_mul, hReg.2.2.2.2, Matrix.transpose_zero]

/-! ## Section 4: Gauge Covariance, Submultiplicativity, Midpoint Halving & Admissibility Contraction -/

private theorem unitary_conj_trace {n : ℕ} (g A : Matrix (Fin n) (Fin n) ℂ) (hg : gᴴ * g = 1) :
    Matrix.trace (g * A * gᴴ) = Matrix.trace A := by
  rw [Matrix.trace_mul_cycle, hg, Matrix.one_mul]

private theorem norm_mul_sub_one_le {R : Type*} [NormedRing R] (A B : R) :
    ‖A * B - 1‖ ≤ ‖A - 1‖ + ‖B - 1‖ + ‖A - 1‖ * ‖B - 1‖ := by
  have hId : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [hId]
  calc ‖(A - 1) + (B - 1) + (A - 1) * (B - 1)‖
      ≤ ‖(A - 1) + (B - 1)‖ + ‖(A - 1) * (B - 1)‖ := norm_add_le _ _
    _ ≤ (‖A - 1‖ + ‖B - 1‖) + ‖A - 1‖ * ‖B - 1‖ :=
        add_le_add (norm_add_le _ _) (norm_mul_le _ _)

private theorem norm_three_mul_sub_one_le {R : Type*} [NormedRing R] (U1 U2 U3 : R) :
    ‖U1 * U2 * U3 - 1‖ ≤
      (1 + ‖U1 - 1‖) * (1 + ‖U2 - 1‖) * (1 + ‖U3 - 1‖) - 1 := by
  have h12 := norm_mul_sub_one_le U1 U2
  have h123 := norm_mul_sub_one_le (U1 * U2) U3
  have hnn : 0 ≤ ‖U3 - 1‖ := norm_nonneg _
  nlinarith

-- Exact reverse square-root contraction in any `[NormedAlgebra ℝ R]` (e.g. ℝ, ℂ, Matrix n n ℂ).
private theorem sqrt_reverse_contraction_real {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (U V : R) (r : ℝ) (hSq : U = V * V) (hVr : ‖V - 1‖ ≤ r) (hr : r < 2) :
    (2 - r) * ‖V - 1‖ ≤ ‖U - 1‖ ∧ ‖V - 1‖ ≤ ‖U - 1‖ / (2 - r) := by
  have hId : U - 1 = (2 : ℝ) • (V - 1) + (V - 1) * (V - 1) := by
    rw [hSq, two_smul]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  have hRearr : (2 : ℝ) • (V - 1) = (U - 1) - (V - 1) * (V - 1) := by
    rw [hId]; abel
  have hLhs : ‖(2 : ℝ) • (V - 1)‖ = 2 * ‖V - 1‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hStep : 2 * ‖V - 1‖ ≤ ‖U - 1‖ + ‖V - 1‖ * ‖V - 1‖ := by
    calc 2 * ‖V - 1‖ = ‖(2 : ℝ) • (V - 1)‖ := hLhs.symm
      _ = ‖(U - 1) - (V - 1) * (V - 1)‖ := congrArg norm hRearr
      _ ≤ ‖U - 1‖ + ‖(V - 1) * (V - 1)‖ := norm_sub_le _ _
      _ ≤ ‖U - 1‖ + ‖V - 1‖ * ‖V - 1‖ := add_le_add le_rfl (norm_mul_le _ _)
  have hMain : (2 - r) * ‖V - 1‖ ≤ ‖U - 1‖ := by
    nlinarith [norm_nonneg (V - 1)]
  refine ⟨hMain, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem complex_phase_sub_one_normSq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  have hExp : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ⟨Real.cos θ - 1, Real.sin θ⟩ := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
      ring
  rw [hExp, Complex.sq_norm, Complex.normSq_mk]
  have hCos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hMul : 2 * (θ / 2) = θ := by ring
    rw [hMul] at h2
    have hSc := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have hSin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2)
    have hMul : 2 * (θ / 2) = θ := by ring
    rw [hMul] at h2
    exact h2
  have hSc := Real.sin_sq_add_cos_sq (θ / 2)
  rw [hCos, hSin]
  nlinarith

private theorem unitary_geodesic_midpoint_bounds (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 =
      ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - 1‖ ^ 2 *
        (4 - ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - 1‖ ^ 2) ∧
    (1 / 2 : ℝ) * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤
      ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - 1‖ ∧
    ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - 1‖ ≤
      (1 / Real.sqrt 2) * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
  set d := ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
  set s := ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - 1‖
  have hd_sq : d ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := complex_phase_sub_one_normSq θ
  have hs_sq : s ^ 2 = 4 * Real.sin (θ / 4) ^ 2 := by
    have h0 := complex_phase_sub_one_normSq (θ / 2)
    have hdiv : θ / 2 / 2 = θ / 4 := by ring
    rwa [hdiv] at h0
  have hSin2 : Real.sin (θ / 2) = 2 * Real.sin (θ / 4) * Real.cos (θ / 4) := by
    have h2 := Real.sin_two_mul (θ / 4)
    have hMul : 2 * (θ / 4) = θ / 2 := by ring
    rw [hMul] at h2
    exact h2
  have hSc := Real.sin_sq_add_cos_sq (θ / 4)
  have hExact : d ^ 2 = s ^ 2 * (4 - s ^ 2) := by
    rw [hd_sq, hs_sq, hSin2]
    nlinarith
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hs_nn : 0 ≤ s := norm_nonneg _
  have hAbs : -(Real.pi / 4) ≤ θ / 4 ∧ θ / 4 ≤ Real.pi / 4 := by
    have hab := abs_le.mp hθ
    constructor <;> linarith
  have hCos_ge : Real.sqrt 2 / 2 ≤ Real.cos (θ / 4) := by
    have hCosAbs : Real.cos (θ / 4) = Real.cos |θ / 4| := (Real.cos_abs _).symm
    rw [hCosAbs, ← Real.cos_pi_div_four]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_le]
    exact hAbs
  have hCosSq_ge : (1 / 2 : ℝ) ≤ Real.cos (θ / 4) ^ 2 := by
    have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hSinSq_le : Real.sin (θ / 4) ^ 2 ≤ 1 / 2 := by linarith
  have hs_sq_le2 : s ^ 2 ≤ 2 := by rw [hs_sq]; linarith
  have hLoSq : ((1 / 2 : ℝ) * d) ^ 2 ≤ s ^ 2 := by
    have : d ^ 2 ≤ 4 * s ^ 2 := by nlinarith [sq_nonneg s]
    nlinarith
  have hHiSq : s ^ 2 ≤ ((1 / Real.sqrt 2) * d) ^ 2 := by
    have hr2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have h2s : 2 * s ^ 2 ≤ d ^ 2 := by nlinarith [sq_nonneg s]
    rw [mul_pow, hr2]
    linarith
  have hLo : (1 / 2 : ℝ) * d ≤ s := by
    nlinarith [sq_nonneg (s - (1 / 2) * d)]
  have hHi : s ≤ (1 / Real.sqrt 2) * d := by
    have hrhs_nn : 0 ≤ (1 / Real.sqrt 2) * d := by positivity
    nlinarith [sq_nonneg ((1 / Real.sqrt 2) * d - s)]
  exact ⟨hExact, hLo, hHi⟩

/-- Theorem 4 (Exact Unitary Gauge Covariance, Banach Submultiplicativity, Geodesic Midpoint
    Halving, and Plaquette Curvature Contraction / HJL Admissibility Stability):
    1. Exact matrix gauge covariance over `Matrix (Fin n) (Fin n) ℂ` for 2-hop compositions,
       triangular plaquette traces and Frobenius defects, and the 16-cell harmonic Dirichlet energy.
    2. Exact Banach submultiplicativity for 2-link and 3-link loops, plus reverse square-root
       contraction `‖V - 1‖ ≤ ‖V^2 - 1‖ / (2 - r)` for `‖V - 1‖ ≤ r < 2`.
    3. Exact unitary geodesic-midpoint identity `|e^{iθ} - 1|^2 = s^2 (4 - s^2)` and sharp bounds
       `(1/2)|e^{iθ} - 1| ≤ |e^{iθ/2} - 1| ≤ (1/√2)|e^{iθ} - 1|` for all `|θ| ≤ π`.
    4. Exact HJL admissibility preservation under `ε_f ≤ (1/2) ε_c + C ε_c^2` when
       `0 < ε_c ≤ (1/2 - η)/C`, strictly raising the HJL gap floor `1 - κ ε_f > 1 - κ ε_c`,
       paired with an explicit rough-orbit breakdown witness when `C ε_c > 1/2`. -/
theorem thm_dhsr_gauge_covariance_and_admissibility_contraction :
    -- 1. Exact local unitary gauge covariance on 2-hop links, triangular plaquettes, and 16-cell energy
    (∀ (n : ℕ) (U1 U2 U3 S_a S_b U_ab g_x g_y g_z h_c : Matrix (Fin n) (Fin n) ℂ),
      g_xᴴ * g_x = 1 → g_x * g_xᴴ = 1 →
      g_yᴴ * g_y = 1 → g_y * g_yᴴ = 1 →
      g_zᴴ * g_z = 1 → g_z * g_zᴴ = 1 →
      h_cᴴ * h_c = 1 → h_c * h_cᴴ = 1 →
      (g_x * U1 * h_cᴴ) * (h_c * U2 * g_yᴴ) = g_x * (U1 * U2) * g_yᴴ ∧
      Matrix.trace ((g_x * U1 * g_yᴴ) * (g_y * U2 * g_zᴴ) * (g_z * U3 * g_xᴴ)) =
        Matrix.trace (U1 * U2 * U3) ∧
      Matrix.trace
        (((h_c * S_a * g_xᴴ)ᴴ * (h_c * S_b * g_yᴴ) - (g_x * U_ab * g_yᴴ))ᴴ *
         ((h_c * S_a * g_xᴴ)ᴴ * (h_c * S_b * g_yᴴ) - (g_x * U_ab * g_yᴴ))) =
        Matrix.trace ((S_aᴴ * S_b - U_ab)ᴴ * (S_aᴴ * S_b - U_ab))) ∧
    -- 2. Banach submultiplicativity and reverse square-root contraction
    (∀ (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] (A B U1 U2 U3 U V : R) (r : ℝ),
      ‖A * B - 1‖ ≤ ‖A - 1‖ + ‖B - 1‖ + ‖A - 1‖ * ‖B - 1‖ ∧
      ‖U1 * U2 * U3 - 1‖ ≤ (1 + ‖U1 - 1‖) * (1 + ‖U2 - 1‖) * (1 + ‖U3 - 1‖) - 1 ∧
      (U = V * V → ‖V - 1‖ ≤ r → r < 2 →
        (2 - r) * ‖V - 1‖ ≤ ‖U - 1‖ ∧ ‖V - 1‖ ≤ ‖U - 1‖ / (2 - r))) ∧
    -- 3. Unitary geodesic-midpoint halving on [-π, π]
    (∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 =
        ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - 1‖ ^ 2 *
          (4 - ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - 1‖ ^ 2) ∧
      (1 / 2 : ℝ) * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤
        ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - 1‖ ∧
      ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - 1‖ ≤
        (1 / Real.sqrt 2) * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖) ∧
    -- 4. Plaquette curvature contraction & HJL admissibility preservation vs rough-orbit breakdown
    ((∀ C η ε_c ε_f ε_HJL κ : ℝ,
      0 < C → 0 < η → η < 1 / 2 → 0 < ε_c → ε_c ≤ (1 / 2 - η) / C →
      ε_c < ε_HJL → 0 < κ →
      ε_f ≤ (1 / 2) * ε_c + C * ε_c ^ 2 →
      ε_f ≤ (1 - η) * ε_c ∧ ε_f < ε_c ∧ ε_f < ε_HJL ∧ 1 - κ * ε_c < 1 - κ * ε_f) ∧
     (∀ C ε_c : ℝ, 0 < ε_c → 1 / 2 < C * ε_c → ε_c < (1 / 2) * ε_c + C * ε_c ^ 2)) := by
  refine ⟨?_, ?_, unitary_geodesic_midpoint_bounds, ⟨?_, ?_⟩⟩
  · intro n U1 U2 U3 S_a S_b U_ab g_x g_y g_z h_c hgx1 hgx2 hgy1 hgy2 hgz1 _ hhc1 _
    have h2hop : (g_x * U1 * h_cᴴ) * (h_c * U2 * g_yᴴ) = g_x * (U1 * U2) * g_yᴴ := by
      calc (g_x * U1 * h_cᴴ) * (h_c * U2 * g_yᴴ)
          = g_x * U1 * (h_cᴴ * h_c) * U2 * g_yᴴ := by simp only [Matrix.mul_assoc]
        _ = g_x * (U1 * U2) * g_yᴴ := by rw [hhc1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hTri : (g_x * U1 * g_yᴴ) * (g_y * U2 * g_zᴴ) * (g_z * U3 * g_xᴴ) =
        g_x * (U1 * U2 * U3) * g_xᴴ := by
      calc (g_x * U1 * g_yᴴ) * (g_y * U2 * g_zᴴ) * (g_z * U3 * g_xᴴ)
          = g_x * U1 * (g_yᴴ * g_y) * U2 * (g_zᴴ * g_z) * U3 * g_xᴴ := by
              simp only [Matrix.mul_assoc]
        _ = g_x * (U1 * U2 * U3) * g_xᴴ := by
              rw [hgy1, hgz1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hDir :
        (h_c * S_a * g_xᴴ)ᴴ * (h_c * S_b * g_yᴴ) - g_x * U_ab * g_yᴴ =
          g_x * (S_aᴴ * S_b - U_ab) * g_yᴴ := by
      have hAdj : (h_c * S_a * g_xᴴ)ᴴ = g_x * S_aᴴ * h_cᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hAdj]
      have hProd : (g_x * S_aᴴ * h_cᴴ) * (h_c * S_b * g_yᴴ) = g_x * (S_aᴴ * S_b) * g_yᴴ := by
        calc (g_x * S_aᴴ * h_cᴴ) * (h_c * S_b * g_yᴴ)
            = g_x * S_aᴴ * (h_cᴴ * h_c) * S_b * g_yᴴ := by simp only [Matrix.mul_assoc]
          _ = g_x * (S_aᴴ * S_b) * g_yᴴ := by
                rw [hhc1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [hProd, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hNormSq :
        ((h_c * S_a * g_xᴴ)ᴴ * (h_c * S_b * g_yᴴ) - g_x * U_ab * g_yᴴ)ᴴ *
        ((h_c * S_a * g_xᴴ)ᴴ * (h_c * S_b * g_yᴴ) - g_x * U_ab * g_yᴴ) =
          g_y * ((S_aᴴ * S_b - U_ab)ᴴ * (S_aᴴ * S_b - U_ab)) * g_yᴴ := by
      rw [hDir]
      set D := S_aᴴ * S_b - U_ab
      have hAdjD : (g_x * D * g_yᴴ)ᴴ = g_y * Dᴴ * g_xᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hAdjD]
      calc (g_y * Dᴴ * g_xᴴ) * (g_x * D * g_yᴴ)
          = g_y * Dᴴ * (g_xᴴ * g_x) * D * g_yᴴ := by simp only [Matrix.mul_assoc]
        _ = g_y * (Dᴴ * D) * g_yᴴ := by rw [hgx1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    refine ⟨h2hop, ?_, ?_⟩
    · rw [hTri, unitary_conj_trace g_x (U1 * U2 * U3) hgx1]
    · rw [hNormSq, unitary_conj_trace g_y _ hgy1]
  · intro R _ _ A B U1 U2 U3 U V r
    exact ⟨norm_mul_sub_one_le A B, norm_three_mul_sub_one_le U1 U2 U3,
      fun hSq hVr hr => sqrt_reverse_contraction_real U V r hSq hVr hr⟩
  · intro C η ε_c ε_f ε_HJL κ hC hη _ hεc hBound hAdm hκ hDef
    have hCε : C * ε_c ≤ 1 / 2 - η := by
      have := (le_div_iff₀ hC).mp hBound
      linarith
    have hQuad : C * ε_c ^ 2 ≤ (1 / 2 - η) * ε_c := by nlinarith
    have h1 : ε_f ≤ (1 - η) * ε_c := by linarith
    have h2 : ε_f < ε_c := by nlinarith
    have h3 : ε_f < ε_HJL := lt_trans h2 hAdm
    have h4 : 1 - κ * ε_c < 1 - κ * ε_f := by nlinarith
    exact ⟨h1, h2, h3, h4⟩
  · intro C ε_c hε hBig
    nlinarith

/-! ## Section 5: 4-Simplex Chern-Simons Transgression & `Spin(10)` / `SU(5)` Anomaly Polynomials -/

/-- Discrete coboundary `δ_1 : C^1(Δ^4) → C^2(Δ^4)` over any `[CommRing R]`. -/
def simplex4Coboundary1 {R : Type*} [CommRing R] (A : Fin 10 → R) (f : Fin 10) : R :=
  ∑ e : Fin 10, (simplex4D1Entry f e : R) * A e

/-- Discrete coboundary `δ_2 : C^2(Δ^4) → C^3(Δ^4)` over any `[CommRing R]`. -/
def simplex4Coboundary2 {R : Type*} [CommRing R] (F : Fin 10 → R) (t : Fin 5) : R :=
  ∑ f : Fin 10, (simplex4D2Entry t f : R) * F f

/-- Discrete coboundary `δ_3 : C^3(Δ^4) → C^4(Δ^4)` over any `[CommRing R]`. -/
def simplex4Coboundary3 {R : Type*} [CommRing R] (ω : Fin 5 → R) : R :=
  ∑ t : Fin 5, (simplex4D3Entry 0 t : R) * ω t

/-- Alexander-Whitney cup product `(α ⌣ β)(0,1,2,3,4) = α(0,1,2) β(2,3,4)` on `Δ^4`. -/
def cup22 {R : Type*} [CommRing R] (α β : Fin 10 → R) : R :=
  α ⟨0, by decide⟩ * β ⟨9, by decide⟩

/-- Alexander-Whitney cup product `(A ⌣ F)` on the 5 boundary tetrahedra `(a,b,c,d)` of `Δ^4`. -/
def cup12 {R : Type*} [CommRing R] (A F : Fin 10 → R) (t : Fin 5) : R :=
  match t.val with
  | 0 => A ⟨0, by decide⟩ * F ⟨6, by decide⟩
  | 1 => A ⟨0, by decide⟩ * F ⟨7, by decide⟩
  | 2 => A ⟨0, by decide⟩ * F ⟨8, by decide⟩
  | 3 => A ⟨1, by decide⟩ * F ⟨9, by decide⟩
  | _ => A ⟨4, by decide⟩ * F ⟨9, by decide⟩

/-- Sign `±1` for bit `a ∈ Fin 5` of `mask ∈ Fin 32`. -/
def spin10Sign {R : Type*} [CommRing R] (mask : Fin 32) (a : Fin 5) : R :=
  if (mask.val / 2 ^ a.val) % 2 = 0 then 1 else -1

/-- Exact `Spin(10)` half-spinor chirality trace difference
    `Δ_k(h) = ∑_{ε ∈ {±1}^5} (∏ ε_a) (∑ ε_a h_a)^k` (`= 2^k (Tr_{16_+}(H^k) - Tr_{16_-}(H^k))`). -/
def spin10OrderedTrace {R : Type*} [CommRing R] (k : ℕ) (h : Fin 5 → R) : R :=
  ∑ mask : Fin 32,
    (∏ a : Fin 5, spin10Sign mask a) * (∑ a : Fin 5, spin10Sign mask a * h a) ^ k

/-- Canonical `10 = Λ^2(ℂ^5)` weight index pairs `a < b` in `Fin 5`. -/
def su5TenPair (i : Fin 10) : Fin 5 × Fin 5 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | _ => (3, 4)

/-- Exact Cartan trace `Tr_{10}(H^k)` for `H = diag(h_0, ..., h_4)` over any `[CommRing R]`. -/
def su5TenTrace {R : Type*} [CommRing R] (k : ℕ) (h : Fin 5 → R) : R :=
  ∑ i : Fin 10, (h (su5TenPair i).1 + h (su5TenPair i).2) ^ k

/-- Exact Cartan trace `Tr_{5bar}(H^k)` for `H = diag(h_0, ..., h_4)` over any `[CommRing R]`. -/
def su5FiveBarTrace {R : Type*} [CommRing R] (k : ℕ) (h : Fin 5 → R) : R :=
  ∑ a : Fin 5, (-h a) ^ k

private theorem fin10_sum {R : Type*} [AddCommMonoid R] (f : Fin 10 → R) :
    (∑ i : Fin 10, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

private theorem simplex4Coboundary3_exact {R : Type*} [CommRing R] (η : Fin 10 → R) :
    simplex4Coboundary3 (simplex4Coboundary2 η) = 0 := by
  unfold simplex4Coboundary3 simplex4Coboundary2
  simp only [Fin.sum_univ_five, fin10_sum, simplex4D3Entry, simplex4D2Entry,
    simplex4Tet, simplex4Tri]
  norm_num
  ring

private theorem simplex4_aw_transgression {R : Type*} [CommRing R] (A : Fin 10 → R) :
    simplex4Coboundary3 (cup12 A (simplex4Coboundary1 A)) =
      cup22 (simplex4Coboundary1 A) (simplex4Coboundary1 A) := by
  unfold simplex4Coboundary3 cup12 cup22 simplex4Coboundary1
  simp only [Fin.sum_univ_five, fin10_sum, simplex4D3Entry, simplex4D1Entry,
    simplex4Tri, simplex4Edge]
  norm_num
  ring

private theorem spin10_ordered_traces_1_to_5 {R : Type*} [CommRing R] (h : Fin 5 → R) :
    spin10OrderedTrace 1 h = 0 ∧
    spin10OrderedTrace 2 h = 0 ∧
    spin10OrderedTrace 3 h = 0 ∧
    spin10OrderedTrace 4 h = 0 ∧
    spin10OrderedTrace 5 h = 3840 * h 0 * h 1 * h 2 * h 3 * h 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold spin10OrderedTrace
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_five, spin10Sign]
    norm_num
    ring)

private theorem su5_ten_plus_fivebar_traces {R : Type*} [CommRing R] (h : Fin 5 → R)
    (hTr : h 0 + h 1 + h 2 + h 3 + h 4 = 0) :
    su5TenTrace 1 h + su5FiveBarTrace 1 h = 0 ∧
    su5TenTrace 2 h = 3 * ∑ a : Fin 5, h a ^ 2 ∧
    su5FiveBarTrace 2 h = ∑ a : Fin 5, h a ^ 2 ∧
    su5TenTrace 3 h = ∑ a : Fin 5, h a ^ 3 ∧
    su5FiveBarTrace 3 h = -(∑ a : Fin 5, h a ^ 3) ∧
    su5TenTrace 3 h + su5FiveBarTrace 3 h = 0 := by
  have h4 : h 4 = -(h 0 + h 1 + h 2 + h 3) := by
    have := congrArg (fun z => z - (h 0 + h 1 + h 2 + h 3)) hTr
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  unfold su5TenTrace su5FiveBarTrace
  simp only [fin10_sum, Fin.sum_univ_five, su5TenPair]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num; rw [h4]; ring
  · norm_num; rw [h4]; ring
  · norm_num
  · norm_num; rw [h4]; ring
  · norm_num; ring
  · norm_num; rw [h4]; ring

/-- Theorem 5 (Discrete 4-Simplex Abelian Alexander-Whitney Chern-Simons Transgression and Exact
    `Spin(10)` `16` / `SU(5)` `10 ⊕ 5bar` Ordered-Trace Anomaly Cancellation):
    1. Over any commutative ring `R`, `δ_3(δ_2 η) = 0`, `δ_3(ω + δ_2 η) = δ_3(ω)`, opposite-oriented
       shared tetrahedral faces cancel across glued 4-simplices, and the discrete Abelian (or
       Cartan-projected) Chern-Simons transgression `δ_3(A ⌣ δ_1 A) = (δ_1 A) ⌣ (δ_1 A)` holds
       identically on `Δ^4` (non-Abelian Chern-Simons cochains require additional commutator and
       cubic `A^3` terms not formalized here).
    2. For `Spin(10)` half-spinors `16_+` vs `16_-`, `Δ_1 = Δ_2 = Δ_3 = Δ_4 = 0` identically for
       every `h ∈ R^5`, while `Δ_5(h) = 3840 h_0 h_1 h_2 h_3 h_4` (`Δ_5(1,1,1,1,1) = 3840 ≠ 0`).
    3. For `SU(5)` `10 ⊕ 5bar` on every traceless Cartan element `∑ h_a = 0`: `Tr_{10⊕5bar}(H) = 0`,
       exact Dynkin index ratio `Tr_{10}(H^2) = 3 Tr_{5bar}(H^2)`, and `Tr_{10⊕5bar}(H^3) = 0`,
       contrasted with nonvanishing anomalous `10`-only (`-6`) and `5bar`-only (`+6`) controls,
       and linked to all 5 local Standard Model anomaly cancellations (`U(1)_Y^3`, `SU(2)_L^2 U(1)_Y`,
       `SU(3)_c^2 U(1)_Y`, `grav^2 U(1)_Y`, `SU(3)_c^3`) plus Witten `SU(2)_L` doublet count
       (`8` Weyl components = `4` doublets, even) in `Work.Base.Spin10`. -/
theorem thm_dhsr_chern_simons_transgression_and_anomaly_polynomials :
    -- 1. Discrete 4-simplex coboundary gauge invariance, gluing cancellation, & AW transgression
    (∀ (R : Type*) [CommRing R] (A η : Fin 10 → R) (ω : Fin 5 → R) (fShared : R),
      simplex4Coboundary3 (simplex4Coboundary2 η) = 0 ∧
      simplex4Coboundary3 (fun t => ω t + simplex4Coboundary2 η t) = simplex4Coboundary3 ω ∧
      simplex4Coboundary3 (cup12 A (simplex4Coboundary1 A)) =
        cup22 (simplex4Coboundary1 A) (simplex4Coboundary1 A) ∧
      (ω 0 + fShared) + (ω 1 - fShared) = ω 0 + ω 1) ∧
    -- 2. Spin(10) 16 ordered traces: Delta_1..4 = 0, Delta_5 = 3840 prod h_a != 0
    ((∀ (R : Type*) [CommRing R] (h : Fin 5 → R),
      spin10OrderedTrace 1 h = 0 ∧
      spin10OrderedTrace 2 h = 0 ∧
      spin10OrderedTrace 3 h = 0 ∧
      spin10OrderedTrace 4 h = 0 ∧
      spin10OrderedTrace 5 h = 3840 * h 0 * h 1 * h 2 * h 3 * h 4) ∧
     spin10OrderedTrace 5 (![(1 : ℤ), 1, 1, 1, 1]) = 3840 ∧
     spin10OrderedTrace 5 (![(1 : ℤ), 1, 1, 1, 1]) ≠ 0) ∧
    -- 3. SU(5) 10 (+) 5bar anomaly cancellation vs anomalous controls + all 5 SM anomalies + Witten
    ((∀ (R : Type*) [CommRing R] (h : Fin 5 → R),
      h 0 + h 1 + h 2 + h 3 + h 4 = 0 →
      su5TenTrace 1 h + su5FiveBarTrace 1 h = 0 ∧
      su5TenTrace 2 h = 3 * ∑ a : Fin 5, h a ^ 2 ∧
      su5FiveBarTrace 2 h = ∑ a : Fin 5, h a ^ 2 ∧
      su5TenTrace 3 h + su5FiveBarTrace 3 h = 0) ∧
     su5TenTrace 3 (![(1 : ℤ), 1, 1, -1, -2]) = -6 ∧
     su5FiveBarTrace 3 (![(1 : ℤ), 1, 1, -1, -2]) = 6 ∧
     (∑ f : Fin 16, Work.Base.Spin10.y6 f ^ 3) = 0 ∧
     (∑ f : Fin 16, Work.Base.Spin10.su2Weight f * Work.Base.Spin10.y6 f) = 0 ∧
     (∑ f : Fin 16, Work.Base.Spin10.su3Weight f * Work.Base.Spin10.y6 f) = 0 ∧
     (∑ f : Fin 16, Work.Base.Spin10.y6 f) = 0 ∧
     (∑ f : Fin 16, (Work.Base.Spin10.weyl16 f).colorSign) = 0 ∧
     (∑ f : Fin 16, Work.Base.Spin10.su2Weight f) = 8) := by
  refine ⟨?_, ⟨fun R _ h => spin10_ordered_traces_1_to_5 h, ?_, ?_⟩,
    ⟨fun R _ h hTr => ?_, ?_, ?_,
      Work.Base.Spin10.anomaly_u1_cubic,
      Work.Base.Spin10.anomaly_su2_u1,
      Work.Base.Spin10.anomaly_su3_u1,
      Work.Base.Spin10.anomaly_grav_u1,
      Work.Base.Spin10.anomaly_su3_cubic,
      Work.Base.Spin10.witten_su2_doublets⟩⟩
  · intro R _ A η ω fShared
    refine ⟨simplex4Coboundary3_exact η, ?_, simplex4_aw_transgression A, by ring⟩
    have hLin : simplex4Coboundary3 (fun t => ω t + simplex4Coboundary2 η t) =
        simplex4Coboundary3 ω + simplex4Coboundary3 (simplex4Coboundary2 η) := by
      unfold simplex4Coboundary3
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hLin, simplex4Coboundary3_exact η, add_zero]
  · have h5 := (spin10_ordered_traces_1_to_5 (![(1 : ℤ), 1, 1, 1, 1])).2.2.2.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h5
    linarith
  · have h5 := (spin10_ordered_traces_1_to_5 (![(1 : ℤ), 1, 1, 1, 1])).2.2.2.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h5
    omega
  · obtain ⟨h1, h2, h2b, _, _, h3⟩ := su5_ten_plus_fivebar_traces h hTr
    exact ⟨h1, h2, h2b, h3⟩
  · have h3 := (su5_ten_plus_fivebar_traces (![(1 : ℤ), 1, 1, -1, -2]) (by norm_num)).2.2.2.1
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
    linarith
  · have h3 := (su5_ten_plus_fivebar_traces (![(1 : ℤ), 1, 1, -1, -2]) (by norm_num)).2.2.2.2.1
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
    linarith

/-! ## Section 6: Exact `D_4` vs `ℤ^4` HJL Spectral Bounds, Locality Advantage & Open Scope -/

/-- Free `ℤ^4` Wilson mass term `W_{Z4}(p) = ∑ (1 - cos p_μ)`. -/
noncomputable def wilsonW_Z4 (p : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, (1 - Real.cos (p μ))

/-- Free `ℤ^4` Hermitian Wilson-Dirac squared spectrum `H_{W,Z4}^2(p)` at `M = 1`. -/
noncomputable def hwSqZ4_M1 (p : Fin 4 → ℝ) : ℝ :=
  (∑ μ : Fin 4, Real.sin (p μ) ^ 2) + (wilsonW_Z4 p - 1) ^ 2

/-- Free 24-neighbor `D_4` Wilson mass term `W_{D4}(p) = 2 - (1/3) ∑_{μ<ν} cos p_μ cos p_ν`. -/
noncomputable def wilsonW_D4 (p : Fin 4 → ℝ) : ℝ :=
  2 - (1 / 3 : ℝ) *
    (Real.cos (p 0) * Real.cos (p 1) + Real.cos (p 0) * Real.cos (p 2) +
     Real.cos (p 0) * Real.cos (p 3) + Real.cos (p 1) * Real.cos (p 2) +
     Real.cos (p 1) * Real.cos (p 3) + Real.cos (p 2) * Real.cos (p 3))

/-- Free 24-neighbor `D_4` kinetic vector `S_μ^{D4}(p) = (1/3) sin(p_μ) ∑_{ν ≠ μ} cos(p_ν)`. -/
noncomputable def sinVecD4 (p : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  (1 / 3 : ℝ) * Real.sin (p μ) * ((∑ ν : Fin 4, Real.cos (p ν)) - Real.cos (p μ))

/-- Free 24-neighbor `D_4` Hermitian Wilson-Dirac squared spectrum in coordinate units
    (`a_nn = √2`, `r = 1`, `M = 1`). -/
noncomputable def hwSqD4_M1 (p : Fin 4 → ℝ) : ℝ :=
  (∑ μ : Fin 4, sinVecD4 p μ ^ 2) + (wilsonW_D4 p - 1) ^ 2

/-- Unit-edge (`a_nn = 1`, `r_nn = 1`) 24-neighbor `D_4` squared spectrum at bare mass `M̃ = 2`
    (`S_nn = √2 S`, `W_nn = 2 W_{D4} ∈ [0, 16/3]`), giving `[2, 100/9]` and exact `κ = 50/9`. -/
noncomputable def hwSqD4_nn_M2 (p : Fin 4 → ℝ) : ℝ :=
  2 * (∑ μ : Fin 4, sinVecD4 p μ ^ 2) + (2 * wilsonW_D4 p - 2) ^ 2

/-- Unit-edge (`a_nn = 1`, `r_nn = 1`) 24-neighbor `D_4` squared spectrum at matched bare mass
    `M̃ = 1`, giving `[1, 169/9]` and exact `ρ(169/9) = 5/8 < 3/4 = ρ(49)`. -/
noncomputable def hwSqD4_nn_M1 (p : Fin 4 → ℝ) : ℝ :=
  2 * (∑ μ : Fin 4, sinVecD4 p μ ^ 2) + (2 * wilsonW_D4 p - 1) ^ 2

/-- Chebyshev overlap sign-function contraction parameter `ρ(κ) = (√κ - 1) / (√κ + 1)`. -/
noncomputable def chebyshevRho (κ : ℝ) : ℝ :=
  (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

/-- Spectral-spread parameter `u(κ) = (κ - 1) / (κ + 1)`. -/
noncomputable def spectralSpread (κ : ℝ) : ℝ :=
  (κ - 1) / (κ + 1)

/-- Explicit `2 × 2` 1-parameter Hermitian spectral-flow family `H(t) = diag(1 - 2t, 2t - 1)`
    whose gap collapses to `0` at `t = 1/2` (without finite-`ε` admissibility). -/
def spectralFlowWitness (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - 2 * t, 0; 0, 2 * t - 1]

private theorem hwSqZ4_M1_closed_form (p : Fin 4 → ℝ) :
    hwSqZ4_M1 p =
      1 + 2 * ((1 - Real.cos (p 0)) * (1 - Real.cos (p 1)) +
               (1 - Real.cos (p 0)) * (1 - Real.cos (p 2)) +
               (1 - Real.cos (p 0)) * (1 - Real.cos (p 3)) +
               (1 - Real.cos (p 1)) * (1 - Real.cos (p 2)) +
               (1 - Real.cos (p 1)) * (1 - Real.cos (p 3)) +
               (1 - Real.cos (p 2)) * (1 - Real.cos (p 3))) := by
  unfold hwSqZ4_M1 wilsonW_Z4
  simp only [Fin.sum_univ_four]
  have h0 := Real.sin_sq_add_cos_sq (p 0)
  have h1 := Real.sin_sq_add_cos_sq (p 1)
  have h2 := Real.sin_sq_add_cos_sq (p 2)
  have h3 := Real.sin_sq_add_cos_sq (p 3)
  nlinarith

private theorem hwSqZ4_M1_bounds (p : Fin 4 → ℝ) :
    1 ≤ hwSqZ4_M1 p ∧ hwSqZ4_M1 p ≤ 49 := by
  rw [hwSqZ4_M1_closed_form]
  have hlo : ∀ i : Fin 4, 0 ≤ 1 - Real.cos (p i) := fun i => by linarith [Real.cos_le_one (p i)]
  have hhi : ∀ i : Fin 4, 1 - Real.cos (p i) ≤ 2 := fun i => by linarith [Real.neg_one_le_cos (p i)]
  constructor
  · nlinarith [hlo 0, hlo 1, hlo 2, hlo 3]
  · nlinarith [hlo 0, hlo 1, hlo 2, hlo 3, hhi 0, hhi 1, hhi 2, hhi 3]

private theorem hwSqD4_alg_lower (c0 c1 c2 c3 : ℝ)
    (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) (h3 : c3 ^ 2 ≤ 1) :
    9 ≤
      ((1 - c0 ^ 2) * (c1 + c2 + c3) ^ 2 + (1 - c1 ^ 2) * (c0 + c2 + c3) ^ 2 +
       (1 - c2 ^ 2) * (c0 + c1 + c3) ^ 2 + (1 - c3 ^ 2) * (c0 + c1 + c2) ^ 2) +
      (3 - (c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3)) ^ 2 := by
  have hPair : ∀ x y : ℝ, x ^ 2 ≤ 1 → y ^ 2 ≤ 1 → 0 ≤ 1 - (x + y) ^ 2 / 4 := fun x y hx hy => by
    nlinarith [sq_nonneg (x - y)]
  have hLowId :
      ((1 - c0 ^ 2) * (c1 + c2 + c3) ^ 2 + (1 - c1 ^ 2) * (c0 + c2 + c3) ^ 2 +
       (1 - c2 ^ 2) * (c0 + c1 + c3) ^ 2 + (1 - c3 ^ 2) * (c0 + c1 + c2) ^ 2) +
      (3 - (c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3)) ^ 2 - 9 =
      (c0 - c1) ^ 2 * (1 - (c2 + c3) ^ 2 / 4) +
      (c0 - c2) ^ 2 * (1 - (c1 + c3) ^ 2 / 4) +
      (c0 - c3) ^ 2 * (1 - (c1 + c2) ^ 2 / 4) +
      (c1 - c2) ^ 2 * (1 - (c0 + c3) ^ 2 / 4) +
      (c1 - c3) ^ 2 * (1 - (c0 + c2) ^ 2 / 4) +
      (c2 - c3) ^ 2 * (1 - (c0 + c1) ^ 2 / 4) := by ring
  have h01 := mul_nonneg (sq_nonneg (c0 - c1)) (hPair c2 c3 h2 h3)
  have h02 := mul_nonneg (sq_nonneg (c0 - c2)) (hPair c1 c3 h1 h3)
  have h03 := mul_nonneg (sq_nonneg (c0 - c3)) (hPair c1 c2 h1 h2)
  have h12 := mul_nonneg (sq_nonneg (c1 - c2)) (hPair c0 c3 h0 h3)
  have h13 := mul_nonneg (sq_nonneg (c1 - c3)) (hPair c0 c2 h0 h2)
  have h23 := mul_nonneg (sq_nonneg (c2 - c3)) (hPair c0 c1 h0 h1)
  linarith only [hLowId, h01, h02, h03, h12, h13, h23]

private theorem hwSqD4_alg_upper_and_nn (c0 c1 c2 c3 : ℝ)
    (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) (h3 : c3 ^ 2 ≤ 1)
    (hLow : 9 ≤
      ((1 - c0 ^ 2) * (c1 + c2 + c3) ^ 2 + (1 - c1 ^ 2) * (c0 + c2 + c3) ^ 2 +
       (1 - c2 ^ 2) * (c0 + c1 + c3) ^ 2 + (1 - c3 ^ 2) * (c0 + c1 + c2) ^ 2) +
      (3 - (c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3)) ^ 2) :
    let e :=
      (1 - c0 ^ 2) * (c1 + c2 + c3) ^ 2 + (1 - c1 ^ 2) * (c0 + c2 + c3) ^ 2 +
      (1 - c2 ^ 2) * (c0 + c1 + c3) ^ 2 + (1 - c3 ^ 2) * (c0 + c1 + c2) ^ 2
    let σ2 := c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3
    e + (3 - σ2) ^ 2 ≤ 25 ∧
    18 ≤ 2 * e + 4 * (3 - σ2) ^ 2 ∧
    2 * e + 4 * (3 - σ2) ^ 2 ≤ 100 ∧
    9 ≤ 2 * e + (9 - 2 * σ2) ^ 2 ∧
    2 * e + (9 - 2 * σ2) ^ 2 ≤ 169 := by
  intro e σ2
  set σ1 := c0 + c1 + c2 + c3
  set q2 := c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2
  set a0 := c0 * (c1 + c2 + c3)
  set a1 := c1 * (c0 + c2 + c3)
  set a2 := c2 * (c0 + c1 + c3)
  set a3 := c3 * (c0 + c1 + c2)
  have hSumA : a0 + a1 + a2 + a3 = 2 * σ2 := by
    simp only [a0, a1, a2, a3, σ2]; ring
  have hCS : (a0 + a1 + a2 + a3) ^ 2 ≤ 4 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
    nlinarith only [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
      sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
  have hCS2 : σ2 ^ 2 ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
    rw [hSumA] at hCS; linarith only [hCS]
  have hId : e + (3 - σ2) ^ 2 =
      9 + 4 * q2 - σ1 ^ 2 + (σ2 ^ 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) := by
    simp only [e, a0, a1, a2, a3, σ1, σ2, q2]; ring
  have hq2_nn : 0 ≤ q2 := by simp only [q2]; positivity
  have hq2_le : q2 ≤ 4 := by
    have : q2 = c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := rfl
    linarith only [this, h0, h1, h2, h3]
  have hSig_nn : 0 ≤ σ1 ^ 2 := sq_nonneg σ1
  have hSig_le : σ1 ^ 2 ≤ 16 := by
    have hcs1 : σ1 ^ 2 ≤ 4 * q2 := by
      have h1' : σ1 = c0 + c1 + c2 + c3 := rfl
      have h2' : q2 = c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := rfl
      nlinarith only [h1', h2', sq_nonneg (c0 - c1), sq_nonneg (c0 - c2), sq_nonneg (c0 - c3),
        sq_nonneg (c1 - c2), sq_nonneg (c1 - c3), sq_nonneg (c2 - c3)]
    linarith only [hcs1, hq2_le]
  have hUp : e + (3 - σ2) ^ 2 ≤ 25 := by linarith only [hId, hq2_le, hSig_nn, hCS2]
  have h2s : 2 * σ2 = σ1 ^ 2 - q2 := by simp only [σ1, σ2, q2]; ring
  have hS2_lo : -2 ≤ σ2 := by linarith only [h2s, hSig_nn, hq2_le]
  have hS2_hi : σ2 ≤ 6 := by
    have hcs1 : σ1 ^ 2 ≤ 4 * q2 := by
      have h1' : σ1 = c0 + c1 + c2 + c3 := rfl
      have h2' : q2 = c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := rfl
      nlinarith only [h1', h2', sq_nonneg (c0 - c1), sq_nonneg (c0 - c2), sq_nonneg (c0 - c3),
        sq_nonneg (c1 - c2), sq_nonneg (c1 - c3), sq_nonneg (c2 - c3)]
    linarith only [h2s, hcs1, hq2_le]
  have hM2_low : 18 ≤ 2 * e + 4 * (3 - σ2) ^ 2 := by
    have hsq : 0 ≤ (3 - σ2) ^ 2 := sq_nonneg _
    linarith only [hLow, hsq]
  have hM2_up : 2 * e + 4 * (3 - σ2) ^ 2 ≤ 100 := by
    have hsq25 : (3 - σ2) ^ 2 ≤ 25 := by nlinarith only [hS2_lo, hS2_hi]
    linarith only [hUp, hsq25]
  have hM1_low : 9 ≤ 2 * e + (9 - 2 * σ2) ^ 2 := by
    have hDiff : (2 * e + (9 - 2 * σ2) ^ 2 - 9) - 2 * (e + (3 - σ2) ^ 2 - 9) =
        2 * (σ2 - 6) ^ 2 := by ring
    have hsq : 0 ≤ (σ2 - 6) ^ 2 := sq_nonneg _
    linarith only [hDiff, hLow, hsq]
  have hM1_up : 2 * e + (9 - 2 * σ2) ^ 2 ≤ 169 := by
    have hGap : 169 - (2 * e + (9 - 2 * σ2) ^ 2) =
        20 * (4 - q2) + (16 - q2 ^ 2) / 2 + σ1 ^ 2 * (28 - σ1 ^ 2) / 2 +
        q2 * σ1 ^ 2 + 2 * ((a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - σ2 ^ 2) := by
      simp only [e, a0, a1, a2, a3, σ1, σ2, q2]; ring
    have h16 : 0 ≤ 16 - q2 ^ 2 := by nlinarith only [hq2_nn, hq2_le]
    have h28 : 0 ≤ σ1 ^ 2 * (28 - σ1 ^ 2) := by nlinarith only [hSig_nn, hSig_le]
    have hqs : 0 ≤ q2 * σ1 ^ 2 := mul_nonneg hq2_nn hSig_nn
    linarith only [hGap, hq2_le, h16, h28, hqs, hCS2]
  exact ⟨hUp, hM2_low, hM2_up, hM1_low, hM1_up⟩

private theorem hwSqD4_all_bounds (p : Fin 4 → ℝ) :
    (1 ≤ hwSqD4_M1 p ∧ hwSqD4_M1 p ≤ 25 / 9 ∧ 2 * hwSqD4_M1 p ≤ 50 / 9) ∧
    (2 ≤ hwSqD4_nn_M2 p ∧ hwSqD4_nn_M2 p ≤ 100 / 9) ∧
    (1 ≤ hwSqD4_nn_M1 p ∧ hwSqD4_nn_M1 p ≤ 169 / 9) := by
  have hs0 : Real.sin (p 0) ^ 2 = 1 - Real.cos (p 0) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (p 0)]
  have hs1 : Real.sin (p 1) ^ 2 = 1 - Real.cos (p 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (p 1)]
  have hs2 : Real.sin (p 2) ^ 2 = 1 - Real.cos (p 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (p 2)]
  have hs3 : Real.sin (p 3) ^ 2 = 1 - Real.cos (p 3) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (p 3)]
  let c0 := Real.cos (p 0)
  let c1 := Real.cos (p 1)
  let c2 := Real.cos (p 2)
  let c3 := Real.cos (p 3)
  let e :=
    (1 - c0 ^ 2) * (c1 + c2 + c3) ^ 2 + (1 - c1 ^ 2) * (c0 + c2 + c3) ^ 2 +
    (1 - c2 ^ 2) * (c0 + c1 + c3) ^ 2 + (1 - c3 ^ 2) * (c0 + c1 + c2) ^ 2
  let σ2 := c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3
  have hMul : ∀ a b : ℝ, ((1 / 3 : ℝ) * a * b) ^ 2 = (1 / 9 : ℝ) * a ^ 2 * b ^ 2 := fun _ _ => by ring
  have h9M1 : 9 * hwSqD4_M1 p = e + (3 - σ2) ^ 2 := by
    unfold hwSqD4_M1 sinVecD4 wilsonW_D4
    simp only [Fin.sum_univ_four]
    rw [hMul, hMul, hMul, hMul, hs0, hs1, hs2, hs3]
    dsimp only [e, σ2, c0, c1, c2, c3]; ring
  have h9nn2 : 9 * hwSqD4_nn_M2 p = 2 * e + 4 * (3 - σ2) ^ 2 := by
    unfold hwSqD4_nn_M2 sinVecD4 wilsonW_D4
    simp only [Fin.sum_univ_four]
    rw [hMul, hMul, hMul, hMul, hs0, hs1, hs2, hs3]
    dsimp only [e, σ2, c0, c1, c2, c3]; ring
  have h9nn1 : 9 * hwSqD4_nn_M1 p = 2 * e + (9 - 2 * σ2) ^ 2 := by
    unfold hwSqD4_nn_M1 sinVecD4 wilsonW_D4
    simp only [Fin.sum_univ_four]
    rw [hMul, hMul, hMul, hMul, hs0, hs1, hs2, hs3]
    dsimp only [e, σ2, c0, c1, c2, c3]; ring
  have hle : ∀ i : Fin 4, Real.cos (p i) ^ 2 ≤ 1 := fun i => by
    nlinarith [Real.sin_sq_add_cos_sq (p i), sq_nonneg (Real.sin (p i))]
  have hLow := hwSqD4_alg_lower c0 c1 c2 c3 (hle 0) (hle 1) (hle 2) (hle 3)
  obtain ⟨h2, h3, h4, h5, h6⟩ :=
    hwSqD4_alg_upper_and_nn c0 c1 c2 c3 (hle 0) (hle 1) (hle 2) (hle 3) hLow
  exact ⟨⟨by linarith only [h9M1, hLow], by linarith only [h9M1, h2], by linarith only [h9M1, h2]⟩,
    ⟨by linarith only [h9nn2, h3], by linarith only [h9nn2, h4]⟩,
    ⟨by linarith only [h9nn1, h5], by linarith only [h9nn1, h6]⟩⟩

/-- Theorem 6 (Exact Two-Sided `D_4` vs `ℤ^4` HJL Spectral Bounds Across Lattice-Spacing
    Normalizations, Strict Chebyshev Overlap Locality Advantage, and Open Rough-Orbit Witness):
    1. On `ℤ^4` at `r = 1, M = 1`, `H_{W,Z4}^2(p) ∈ [1, 49]` globally, attaining `1` at `0` and
       `49` at `(π, π, π, π)`.
    2. On 24-neighbor `D_4` across all three spacing normalizations:
       (a) Coordinate-unit `r = 1, M = 1`: `1 ≤ H_{W,D4}^2(p) ≤ 25/9` globally (`κ = 25/9`,
           attaining `1` at `0` and `25/9` at `(π, π, 0, 0)`), `9×` doubler-band compression;
       (b) Unit-edge `a_nn = 1, r_nn = 1, M̃ = 2`: `2 ≤ H_{W,D4}^{nn,M̃=2}(p)^2 ≤ 100/9` globally
           (attaining `2` at `(π/2, 0, 0, 0)` and `100/9` at `(π, π, 0, 0)`), exact `κ = 50/9`
           (`4.5×` doubler-band compression), sharing lower bound `2` with uniform `2 H_{W,D4}^2(p) ∈ [2, 50/9]`;
       (c) Unit-edge matched bare mass `a_nn = 1, r_nn = 1, M̃ = 1`:
           `1 ≤ H_{W,D4}^{nn,M̃=1}(p)^2 ≤ 169/9 < 49` globally (attaining `1` at `0` and `169/9`
           at `(π, π, 0, 0)`), exact `ρ(169/9) = 5/8 < 3/4 = ρ(49)`.
    3. For any positive spectral gap `Δ > 0` and tighter upper ceiling `Δ ≤ Λ_1 < Λ_2`, both
       the spectral spread `u(κ)` and Chebyshev contraction ratio `ρ(κ)` are strictly smaller on
       `D_4`, specializing to `ρ(25/9) = 1/4 < ρ(50/9) < ρ(169/9) = 5/8 < 3/4 = ρ(49)`.
    4. Candid open-scope boundary witness: without finite-`ε` admissibility, a 1-parameter
       Hermitian flow `spectralFlowWitness t` connecting `t = 0` (`H^2 = I_2`) to `t = 1`
       (`H^2 = I_2`) passes through `spectralFlowWitness (1/2) = 0`, collapsing the spectral gap. -/
theorem thm_dhsr_d4_vs_z4_hjl_spectral_gap_and_open_scope :
    -- 1. Exact Z^4 spectral range [1, 49] at M = 1
    ((∀ p : Fin 4 → ℝ, 1 ≤ hwSqZ4_M1 p ∧ hwSqZ4_M1 p ≤ 49) ∧
     hwSqZ4_M1 ![0, 0, 0, 0] = 1 ∧
     hwSqZ4_M1 ![Real.pi, Real.pi, Real.pi, Real.pi] = 49) ∧
    -- 2. Exact two-sided D_4 bounds across coordinate-unit and unit-edge normalizations
    ((∀ p : Fin 4 → ℝ,
        (1 ≤ hwSqD4_M1 p ∧ hwSqD4_M1 p ≤ 25 / 9 ∧ 2 * hwSqD4_M1 p ≤ 50 / 9) ∧
        (2 ≤ hwSqD4_nn_M2 p ∧ hwSqD4_nn_M2 p ≤ 100 / 9) ∧
        (1 ≤ hwSqD4_nn_M1 p ∧ hwSqD4_nn_M1 p ≤ 169 / 9)) ∧
     hwSqD4_M1 ![0, 0, 0, 0] = 1 ∧
     hwSqD4_M1 ![Real.pi, Real.pi, 0, 0] = 25 / 9 ∧
     hwSqD4_nn_M2 ![Real.pi / 2, 0, 0, 0] = 2 ∧
     hwSqD4_nn_M2 ![Real.pi, Real.pi, 0, 0] = 100 / 9 ∧
     hwSqD4_nn_M1 ![0, 0, 0, 0] = 1 ∧
     hwSqD4_nn_M1 ![Real.pi, Real.pi, 0, 0] = 169 / 9 ∧
     ((8 : ℝ) - 2) / ((8 / 3 : ℝ) - 2) = 9 ∧
     ((8 : ℝ) - 2) / ((16 / 3 : ℝ) - 4) = 9 / 2) ∧
    -- 3. Monotone HJL overlap locality contraction advantage & exact free-field ratios
    ((∀ Δ Λ1 Λ2 : ℝ, 0 < Δ → Δ ≤ Λ1 → Λ1 < Λ2 →
        spectralSpread (Λ1 / Δ) < spectralSpread (Λ2 / Δ) ∧
        chebyshevRho (Λ1 / Δ) < chebyshevRho (Λ2 / Δ)) ∧
     chebyshevRho (25 / 9) = 1 / 4 ∧
     chebyshevRho (169 / 9) = 5 / 8 ∧
     chebyshevRho 49 = 3 / 4 ∧
     chebyshevRho (25 / 9) < chebyshevRho (50 / 9) ∧
     chebyshevRho (50 / 9) < chebyshevRho (169 / 9) ∧
     chebyshevRho (169 / 9) < chebyshevRho 49 ∧
     spectralSpread (25 / 9) = 8 / 17 ∧
     spectralSpread (50 / 9) = 41 / 59 ∧
     spectralSpread 49 = 24 / 25) ∧
    -- 4. Candid non-perturbative spectral-flow gap-collapse witness (open finite-eps boundary)
    (spectralFlowWitness 0 * spectralFlowWitness 0 = 1 ∧
     spectralFlowWitness 1 * spectralFlowWitness 1 = 1 ∧
     spectralFlowWitness (1 / 2) = 0 ∧
     (spectralFlowWitness (1 / 2) * spectralFlowWitness (1 / 2)) = 0) := by
  have hMono : ∀ Δ Λ1 Λ2 : ℝ, 0 < Δ → Δ ≤ Λ1 → Λ1 < Λ2 →
      spectralSpread (Λ1 / Δ) < spectralSpread (Λ2 / Δ) ∧
      chebyshevRho (Λ1 / Δ) < chebyshevRho (Λ2 / Δ) := by
    intro Δ Λ1 Λ2 hΔ h1 h12
    have hk1 : 1 ≤ Λ1 / Δ := (one_le_div hΔ).mpr h1
    have hk12 : Λ1 / Δ < Λ2 / Δ := div_lt_div_of_pos_right h12 hΔ
    have hk2 : 1 < Λ2 / Δ := lt_of_le_of_lt hk1 hk12
    constructor
    · unfold spectralSpread
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · unfold chebyshevRho
      have hs1 : 0 ≤ Real.sqrt (Λ1 / Δ) := Real.sqrt_nonneg _
      have hs2 : 0 ≤ Real.sqrt (Λ2 / Δ) := Real.sqrt_nonneg _
      have hs12 : Real.sqrt (Λ1 / Δ) < Real.sqrt (Λ2 / Δ) :=
        Real.sqrt_lt_sqrt (by linarith) hk12
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have hZ0 : hwSqZ4_M1 ![0, 0, 0, 0] = 1 := by
    rw [hwSqZ4_M1_closed_form]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_zero]
    norm_num
  have hZpi : hwSqZ4_M1 ![Real.pi, Real.pi, Real.pi, Real.pi] = 49 := by
    rw [hwSqZ4_M1_closed_form]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_pi]
    norm_num
  have hD0 : hwSqD4_M1 ![0, 0, 0, 0] = 1 := by
    unfold hwSqD4_M1 sinVecD4 wilsonW_D4
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_zero, Real.sin_zero]
    norm_num
  have hDpi : hwSqD4_M1 ![Real.pi, Real.pi, 0, 0] = 25 / 9 := by
    unfold hwSqD4_M1 sinVecD4 wilsonW_D4
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_zero, Real.cos_pi, Real.sin_zero, Real.sin_pi]
    norm_num
  have hDnn2_min : hwSqD4_nn_M2 ![Real.pi / 2, 0, 0, 0] = 2 := by
    unfold hwSqD4_nn_M2 sinVecD4 wilsonW_D4
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_zero, Real.cos_pi_div_two, Real.sin_zero, Real.sin_pi_div_two]
    norm_num
  have hDnn2_max : hwSqD4_nn_M2 ![Real.pi, Real.pi, 0, 0] = 100 / 9 := by
    unfold hwSqD4_nn_M2 sinVecD4 wilsonW_D4
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_zero, Real.cos_pi, Real.sin_zero, Real.sin_pi]
    norm_num
  have hDnn1_min : hwSqD4_nn_M1 ![0, 0, 0, 0] = 1 := by
    unfold hwSqD4_nn_M1 sinVecD4 wilsonW_D4
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_zero, Real.sin_zero]
    norm_num
  have hDnn1_max : hwSqD4_nn_M1 ![Real.pi, Real.pi, 0, 0] = 169 / 9 := by
    unfold hwSqD4_nn_M1 sinVecD4 wilsonW_D4
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_zero, Real.cos_pi, Real.sin_zero, Real.sin_pi]
    norm_num
  have hRho25 : chebyshevRho (25 / 9) = 1 / 4 := by
    unfold chebyshevRho
    have hsq : Real.sqrt (25 / 9 : ℝ) = 5 / 3 := by
      rw [show (25 / 9 : ℝ) = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hRho169 : chebyshevRho (169 / 9) = 5 / 8 := by
    unfold chebyshevRho
    have hsq : Real.sqrt (169 / 9 : ℝ) = 13 / 3 := by
      rw [show (169 / 9 : ℝ) = (13 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hRho49 : chebyshevRho 49 = 3 / 4 := by
    unfold chebyshevRho
    have hsq : Real.sqrt (49 : ℝ) = 7 := by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  refine ⟨⟨hwSqZ4_M1_bounds, hZ0, hZpi⟩,
    ⟨hwSqD4_all_bounds, hD0, hDpi, hDnn2_min, hDnn2_max, hDnn1_min, hDnn1_max,
      by norm_num, by norm_num⟩,
    ⟨hMono, hRho25, hRho169, hRho49, ?_, ?_, ?_,
      by unfold spectralSpread; norm_num,
      by unfold spectralSpread; norm_num,
      by unfold spectralSpread; norm_num⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · have hm := (hMono 1 (25 / 9) (50 / 9) (by norm_num) (by norm_num) (by norm_num)).2
    simpa only [div_one] using hm
  · have hm := (hMono 1 (50 / 9) (169 / 9) (by norm_num) (by norm_num) (by norm_num)).2
    simpa only [div_one] using hm
  · have hm := (hMono 1 (169 / 9) 49 (by norm_num) (by norm_num) (by norm_num)).2
    simpa only [div_one] using hm
  · ext i j; fin_cases i <;> fin_cases j <;> simp [spectralFlowWitness, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [spectralFlowWitness, Matrix.mul_apply] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [spectralFlowWitness]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [spectralFlowWitness, Matrix.mul_apply]

end D4HurwitzSimplicialRefinement
end Work
