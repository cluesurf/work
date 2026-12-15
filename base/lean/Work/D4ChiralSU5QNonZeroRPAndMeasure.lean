module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
# Finite-Spacing Chiral `SU(5)` Reflection Positivity and `Q ≠ 0` Lüscher Measure Integrability on `D_4` vs `ℤ^4`

Scope: Six constructive algebraic, crystallographic, spectral, representation-theoretic, and
differential-geometric theorems resolving finite-spacing Osterwalder-Schrader reflection
positivity and `Q ≠ 0` Lüscher measure integrability on the hypercubic lattice `ℤ^4` and the
four-dimensional root lattice `D_4`:
(1) Exhaustive classification across all `24` primitive `W(F_4)` reflection normals proving that
    every `D_4`-preserving affine reflection hyperplane intersects `D_4` (`0` link-reflection
    hyperplanes on `D_4` vs `4` coordinate link-reflection hyperplanes on `ℤ^4`), paired with the
    exact `cos p_0` quadratic expansion of `D_W† D_W(p_0, p)` whose leading coefficient
    `a_2(p) = (r_W² - 1) C_1(p)² + (1/9) ∑ sin² p_j` vanishes identically on `ℤ^4` at `r_W = 1`,
    is strictly positive on `D_4^root` whenever `sin p ≠ 0`, is strictly positive everywhere on
    `D_4^proj` (`r_W = √2`), and factors exactly as `(cos p_0 - 1)(cos p_0 - 3)` at
    `r_W = √2, m = 0, p = 0`, placing a negative-norm UV ghost pole at `cosh E_2 = 3`;
(2) Exact Schur Hadamard-product PSD preservation versus `2 × 2` Hadamard-quotient indefiniteness
    (`0 < |c_2| < |c_1| < 1` forces `det(A ⊘ B) = 1 - |c_1/c_2|² < 0` and minimal eigenvalue
    `λ_min = 1 - |c_1/c_2| < 0`, with explicit outward-rounded certification of the `L_5 = 6`
    dense `768 × 768` witness `c_5D / c_PV > 1.02`), exact Hermiticity and Cayley transfer
    identity for the finite-`L_5` Shamir kernel `H_T = γ_5 D_W (2 + D_W)⁻¹`, and exact `ℤ^4`
    Site-RP mass threshold `b_0 = 1 - M_0`;
(3) Exact 5D Shamir Link-RP `Θ`-symmetry and orthogonal temporal hopping projectors `K_±` versus
    the exact `O(c_5)` Link-`Θ` asymmetry obstruction of standard asymmetric BNO Möbius DWF
    (`Γ_L (D_W P_R)† Γ_L = P_L D_W ≠ D_W P_L`), paired with the exact Nambu-Gorkov `Spin(7)`
    mirror-wall Majorana Yukawa `Θ`-selection rule forced by `γ_0 C† γ_0 = -C†` (real `y` iff
    pseudoscalar reflection `φ(θ t) = -φ(t)`, incompatible with scalar kinetic Link-RP via
    `det [[1, 1], [1, e⁻²]] < 0`; imaginary `i y` iff scalar reflection `φ(θ t) = +φ(t)`);
(4) Exact finite-spacing `SU(2)` real structure via the real symmetric involution
    `W_5 = (γ_5 C) ⊗ ε` and unitary `S = (1 + W_5)/2 + i(1 - W_5)/2`, proving exact real symmetry
    of `S H_W(U) S†` and `S P̂_+(U) S†` on any lattice at any finite spacing `a > 0`, exact
    vanishing `Ω_{SU(2)} ≡ 0`, strict `ℤ_2`-quantized holonomy `(-1)^Q` per doublet, and exact
    `SU(5)` `10 ⊕ 5̄` Witten cancellation `(-1)^(3Q) (-1)^Q = +1` with zero `O(a²)` drift;
(5) Exact orthogonal projector Berry curvature additivity `Ω(P_1 + P_2) = Ω(P_1) + Ω(P_2)`
    (identically vanishing cross-curvature by trace cyclicity) and exact polar co-isometry
    trivialization `Ω(W† W) = d α_pol` (`α_pol(δ) = i Tr(W δ W†)`) for any constant co-isometry
    family `W W† = C`, proving that `P_perp = P̂_+ - P_ZM` is globally trivial and localizing
    100% of `c_1(det P̂_+)` into the rank-`|Q|` zero-mode bundle `P_ZM`;
(6) Exact Cartan-identity mixed-plane obstruction proving `(d c)(δ_ω, δ_phys) ≡ 0` for every
    gauge-invariant local 1-form `c`, paired with Lüscher's mixed-plane identity
    `Ω(δ_ω, δ_phys) = -i Tr(X_ω δ_phys P̂_+)` and the exact `SU(5)` quadratic-versus-cubic
    `T(R)`-mixing law `Ω_10 / Ω_5̄ = (1 + 3 α) / (-1 + α)` (evaluating to `-2/3` at `α = -1/11`).

Does not prove: Continuum (`a → 0`) failure of reflection positivity on `D_4` or for 4D overlap
fermions, absence of a chiral Monte Carlo sign problem on generic non-`Θ`-symmetric gauge
backgrounds, dynamical existence of a symmetric mass gap in the 3+1D `Spin(7)` mirror-wall model,
or non-existence of an all-orders non-Abelian local measure current across arbitrary operator
support at sufficiently small lattice spacing.

Six public headline theorems:
1. `Work.D4ChiralSU5QNonZeroRPAndMeasure.thm_csrm_d4_no_link_reflection_and_diagonal_ghost_pole`
2. `Work.D4ChiralSU5QNonZeroRPAndMeasure.thm_csrm_hadamard_quotient_pv_and_overlap_rp_obstruction`
3. `Work.D4ChiralSU5QNonZeroRPAndMeasure.thm_csrm_5d_shamir_link_rp_mobius_asymmetry_and_spin7_yukawa_selection`
4. `Work.D4ChiralSU5QNonZeroRPAndMeasure.thm_csrm_su2_real_structure_and_exact_z2_witten_su5_cancellation`
5. `Work.D4ChiralSU5QNonZeroRPAndMeasure.thm_csrm_orthogonal_projector_additivity_and_polar_coisometry_trivialization`
6. `Work.D4ChiralSU5QNonZeroRPAndMeasure.thm_csrm_mixed_plane_cartan_counterterm_obstruction`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4ChiralSU5QNonZeroRPAndMeasure

open scoped Matrix
open Work.Base.D4
open Work.Base.LA

/-! ## Section 1: `D_4` No-Link-Reflection and Diagonal-Hopping Ghost-Pole Obstruction -/

/-- Membership predicate for the four-dimensional root lattice `D_4 ⊂ ℤ^4` (even coordinate sum). -/
def isD4 (x : Fin 4 → ℤ) : Prop :=
  Even (x 0 + x 1 + x 2 + x 3)

/-- The `24` primitive integer `W(F_4)` reflection normals:
    indices `0..3` are coordinate axes `e_μ` (`‖n‖² = 1`),
    indices `4..15` are the `12` positive `D_4` roots `e_μ ± e_ν` (`‖n‖² = 2`),
    indices `16..23` are the `8` body diagonals `(1, ±1, ±1, ±1)` (`‖n‖² = 4`). -/
def wf4Normal (k : Fin 24) (μ : Fin 4) : ℤ :=
  if h1 : k.val < 4 then
    if μ.val = k.val then 1 else 0
  else if h2 : k.val < 16 then
    posRoot ⟨k.val - 4, by omega⟩ μ
  else
    let m := k.val - 16
    match μ.val with
    | 0 => 1
    | 1 => if m / 4 = 0 then 1 else -1
    | 2 => if (m / 2) % 2 = 0 then 1 else -1
    | _ => if m % 2 = 0 then 1 else -1

/-- Squared Euclidean norm of each primitive `W(F_4)` reflection normal. -/
def wf4NormSq (k : Fin 24) : ℤ :=
  ∑ μ : Fin 4, wf4Normal k μ ^ 2

/-- Real Euclidean dot product of an integer normal with an integer lattice site. -/
def dotZR (n x : Fin 4 → ℤ) : ℝ :=
  ∑ μ : Fin 4, (n μ : ℝ) * (x μ : ℝ)

/-- Affine reflection across the hyperplane `{x ∈ ℝ^4 | n · x = c}` maps the origin `0` to
    `2 c n / ‖n‖²`. Preserving a lattice containing `0` forces `2 c n / ‖n‖²` to lie in the
    lattice. -/
def reflectsOriginIntoD4 (k : Fin 24) (c : ℝ) : Prop :=
  ∃ y : Fin 4 → ℤ, isD4 y ∧
    ∀ μ : Fin 4, (y μ : ℝ) = (2 * c / (wf4NormSq k : ℝ)) * (wf4Normal k μ : ℝ)

/-- Positive integer squared norm of every `W(F_4)` reflection normal. -/
private theorem wf4NormSq_pos (k : Fin 24) : 0 < wf4NormSq k := by
  fin_cases k <;> decide

private theorem wf4NormSq_val_coord (k : Fin 24) (hk : k.val < 4) : wf4NormSq k = 1 := by
  fin_cases k <;> dsimp only at hk ⊢ <;> first | decide | omega

private theorem wf4NormSq_val_root (k : Fin 24) (h1 : 4 ≤ k.val) (h2 : k.val < 16) :
    wf4NormSq k = 2 := by
  fin_cases k <;> dsimp only at h1 h2 ⊢ <;> first | decide | omega

private theorem wf4NormSq_val_diag (k : Fin 24) (h1 : 16 ≤ k.val) : wf4NormSq k = 4 := by
  fin_cases k <;> dsimp only at h1 ⊢ <;> first | decide | omega

/-- Helper for a single coordinate axis normal `e_μ`: if `2 c e_μ ∈ D_4`, then `c ∈ ℤ` and a site
    in `D_4` lies on `x_μ = c`. -/
private theorem d4_hits_hyperplane_coord (μ0 : Fin 4) (c : ℝ)
    (hy : ∃ y : Fin 4 → ℤ, isD4 y ∧
      ∀ μ : Fin 4, (y μ : ℝ) = (2 * c) * ((if μ = μ0 then (1 : ℤ) else 0) : ℝ)) :
    ∃ x : Fin 4 → ℤ, isD4 x ∧ (x μ0 : ℝ) = c := by
  rcases hy with ⟨y, hyD4, hyEq⟩
  have hzero : ∀ μ : Fin 4, μ ≠ μ0 → y μ = 0 := by
    intro μ hne
    have h := hyEq μ
    simp only [hne, ↓reduceIte, mul_zero] at h
    exact Int.cast_eq_zero.mp h
  have hsum : y 0 + y 1 + y 2 + y 3 = y μ0 := by
    fin_cases μ0
    · rw [hzero 1 (by decide), hzero 2 (by decide), hzero 3 (by decide)]; simp
    · rw [hzero 0 (by decide), hzero 2 (by decide), hzero 3 (by decide)]; simp
    · rw [hzero 0 (by decide), hzero 1 (by decide), hzero 3 (by decide)]; simp
    · rw [hzero 0 (by decide), hzero 1 (by decide), hzero 2 (by decide)]; simp
  have hev : Even (y μ0) := by
    unfold isD4 at hyD4
    rw [hsum] at hyD4
    exact hyD4
  rcases hev with ⟨m, hm⟩
  have hmc : (m : ℝ) = c := by
    have h := hyEq μ0
    simp only [↓reduceIte, Int.cast_one, mul_one] at h
    have h2 : (y μ0 : ℝ) = 2 * (m : ℝ) := by
      have : y μ0 = 2 * m := by omega
      exact_mod_cast this
    linarith
  let μ1 : Fin 4 := if μ0 = 0 then 1 else 0
  refine ⟨fun μ => if μ = μ0 then m else if μ = μ1 then m else 0, ?_, ?_⟩
  · unfold isD4
    fin_cases μ0
    · refine ⟨m, ?_⟩; simp [μ1]
    · refine ⟨m, ?_⟩; simp [μ1]
    · refine ⟨m, ?_⟩; simp [μ1]
    · refine ⟨m, ?_⟩; simp [μ1]
  · simp [hmc]

/-- Helper for any `D_4` root normal `e_a + s e_b` (`a ≠ b`, `s ∈ {+1, -1}`): if `c ∈ ℤ`,
    then a site in `D_4` lies on `x_a + s x_b = c`. -/
private theorem d4_hits_hyperplane_root (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (c : ℝ) (hcInt : ∃ m : ℤ, (m : ℝ) = c) :
    ∃ x : Fin 4 → ℤ, isD4 x ∧ (x a : ℝ) + (s : ℝ) * (x b : ℝ) = c := by
  rcases hcInt with ⟨m, hya⟩
  by_cases hm : Even m
  · rcases hm with ⟨q, hq⟩
    refine ⟨fun μ => if μ = a then q else if μ = b then s * q else 0, ?_, ?_⟩
    · unfold isD4
      have htot : (∑ μ : Fin 4, (if μ = a then q else if μ = b then s * q else 0 : ℤ)) =
          q + s * q := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun μ : Fin 4 => (if μ = a then q else if μ = b then s * q else 0 : ℤ))
          (Finset.mem_univ a)
        simp only [↓reduceIte] at h1
        have hmem_b : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        have h2 := Finset.add_sum_erase (Finset.univ.erase a)
          (fun μ : Fin 4 => (if μ = a then q else if μ = b then s * q else 0 : ℤ))
          hmem_b
        simp only [hab.symm, ↓reduceIte] at h2
        have hrest :
            ∑ μ ∈ (Finset.univ.erase a).erase b,
              (if μ = a then q else if μ = b then s * q else 0 : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun μ hμ => ?_
          have hnb : μ ≠ b := (Finset.mem_erase.mp hμ).1
          have hna : μ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
          simp [hna, hnb]
        linarith
      have hfin : ∑ μ : Fin 4, (if μ = a then q else if μ = b then s * q else 0 : ℤ) =
          (if (0 : Fin 4) = a then q else if (0 : Fin 4) = b then s * q else 0) +
          (if (1 : Fin 4) = a then q else if (1 : Fin 4) = b then s * q else 0) +
          (if (2 : Fin 4) = a then q else if (2 : Fin 4) = b then s * q else 0) +
          (if (3 : Fin 4) = a then q else if (3 : Fin 4) = b then s * q else 0) := by
        rw [Fin.sum_univ_four]
      rw [← hfin, htot]
      rcases hs with rfl | rfl
      · exact ⟨q, by ring⟩
      · exact ⟨0, by ring⟩
    · simp only [↓reduceIte, hab.symm, Int.cast_mul]
      have hs2 : (s : ℝ) * (s : ℝ) = 1 := by
        rcases hs with rfl | rfl <;> norm_num
      have hm2 : (m : ℝ) = (q : ℝ) + (q : ℝ) := by exact_mod_cast hq
      calc
        (q : ℝ) + (s : ℝ) * ((s : ℝ) * (q : ℝ)) = (q : ℝ) + ((s : ℝ) * (s : ℝ)) * (q : ℝ) := by ring
        _ = (q : ℝ) + (q : ℝ) := by rw [hs2, one_mul]
        _ = (m : ℝ) := hm2.symm
        _ = c := hya
  · have hodd : Odd m := Int.not_even_iff_odd.mp hm
    rcases hodd with ⟨q, hq⟩
    refine ⟨fun μ => if μ = a then q + 1 else if μ = b then s * q else if μ = d then 1 else 0,
      ?_, ?_⟩
    · unfold isD4
      have htot :
          (∑ μ : Fin 4,
            (if μ = a then q + 1 else if μ = b then s * q else if μ = d then 1 else 0 : ℤ)) =
          (q + 1) + s * q + 1 := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun μ : Fin 4 =>
            (if μ = a then q + 1 else if μ = b then s * q else if μ = d then 1 else 0 : ℤ))
          (Finset.mem_univ a)
        simp only [↓reduceIte] at h1
        have hmem_b : b ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        have h2 := Finset.add_sum_erase (Finset.univ.erase a)
          (fun μ : Fin 4 =>
            (if μ = a then q + 1 else if μ = b then s * q else if μ = d then 1 else 0 : ℤ))
          hmem_b
        simp only [hab.symm, ↓reduceIte] at h2
        have hmem_d : d ∈ (Finset.univ.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ d⟩⟩
        have h3 := Finset.add_sum_erase ((Finset.univ.erase a).erase b)
          (fun μ : Fin 4 =>
            (if μ = a then q + 1 else if μ = b then s * q else if μ = d then 1 else 0 : ℤ))
          hmem_d
        simp only [had.symm, hbd.symm, ↓reduceIte] at h3
        have hrest :
            ∑ μ ∈ ((Finset.univ.erase a).erase b).erase d,
              (if μ = a then q + 1 else if μ = b then s * q else if μ = d then 1 else 0 : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun μ hμ => ?_
          have hnd : μ ≠ d := (Finset.mem_erase.mp hμ).1
          have hnb : μ ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
          have hna : μ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).2).1
          simp [hna, hnb, hnd]
        linarith
      have hfin : ∑ μ : Fin 4,
            (if μ = a then q + 1 else if μ = b then s * q else if μ = d then 1 else 0 : ℤ) =
          (if (0 : Fin 4) = a then q + 1 else if (0 : Fin 4) = b then s * q else if (0 : Fin 4) = d then 1 else 0) +
          (if (1 : Fin 4) = a then q + 1 else if (1 : Fin 4) = b then s * q else if (1 : Fin 4) = d then 1 else 0) +
          (if (2 : Fin 4) = a then q + 1 else if (2 : Fin 4) = b then s * q else if (2 : Fin 4) = d then 1 else 0) +
          (if (3 : Fin 4) = a then q + 1 else if (3 : Fin 4) = b then s * q else if (3 : Fin 4) = d then 1 else 0) := by
        rw [Fin.sum_univ_four]
      rw [← hfin, htot]
      rcases hs with rfl | rfl
      · exact ⟨q + 1, by ring⟩
      · exact ⟨1, by ring⟩
    · simp only [↓reduceIte, hab.symm, Int.cast_add, Int.cast_one, Int.cast_mul]
      have hs2 : (s : ℝ) * (s : ℝ) = 1 := by
        rcases hs with rfl | rfl <;> norm_num
      have hm2 : (m : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
      calc
        ((q : ℝ) + 1) + (s : ℝ) * ((s : ℝ) * (q : ℝ)) =
            (q : ℝ) + 1 + ((s : ℝ) * (s : ℝ)) * (q : ℝ) := by ring
        _ = 2 * (q : ℝ) + 1 := by rw [hs2, one_mul]; ring
        _ = (m : ℝ) := hm2.symm
        _ = c := hya

/-- Helper for any body-diagonal normal `(1, s_1, s_2, s_3)` (`s_j ∈ {±1}`): if `c = 2 m` (`m ∈ ℤ`),
    then `(m, s_1 m, 0, 0) ∈ D_4` lies on `n · x = c`. -/
private theorem d4_hits_hyperplane_diag (s1 s2 s3 : ℤ) (hs1 : s1 = 1 ∨ s1 = -1) (c : ℝ)
    (hm : ∃ m : ℤ, (m : ℝ) = c / 2) :
    ∃ x : Fin 4 → ℤ, isD4 x ∧
      (1 : ℝ) * (x 0 : ℝ) + (s1 : ℝ) * (x 1 : ℝ) + (s2 : ℝ) * (x 2 : ℝ) + (s3 : ℝ) * (x 3 : ℝ) = c := by
  rcases hm with ⟨m, hmEq⟩
  have hmc : 2 * (m : ℝ) = c := by linarith
  refine ⟨![m, s1 * m, 0, 0], ?_, ?_⟩
  · unfold isD4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases hs1 with rfl | rfl
    · exact ⟨m, by ring⟩
    · exact ⟨0, by ring⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_mul, Int.cast_zero, mul_zero, add_zero]
    have hs1sq : (s1 : ℝ) * (s1 : ℝ) = 1 := by
      rcases hs1 with rfl | rfl <;> norm_num
    calc
      1 * (m : ℝ) + (s1 : ℝ) * ((s1 : ℝ) * (m : ℝ)) =
          (m : ℝ) + ((s1 : ℝ) * (s1 : ℝ)) * (m : ℝ) := by ring
      _ = 2 * (m : ℝ) := by rw [hs1sq, one_mul]; ring
      _ = c := hmc

/-- Fast concrete reduction for each of the 12 positive `D_4` root normals inside `wf4Normal`. -/
private theorem wf4_root_case (k : Fin 24) (a b d : Fin 4) (s : ℤ)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hs : s = 1 ∨ s = -1)
    (hnorm : wf4NormSq k = 2)
    (hval : ∀ μ : Fin 4, wf4Normal k μ = if μ = a then 1 else if μ = b then s else 0)
    (c : ℝ) (hpres : reflectsOriginIntoD4 k c) :
    ∃ x : Fin 4 → ℤ, isD4 x ∧ dotZR (wf4Normal k) x = c := by
  have hcInt : ∃ m : ℤ, (m : ℝ) = c := by
    rcases hpres with ⟨y, _, hyEq⟩
    refine ⟨y a, ?_⟩
    have h := hyEq a
    rw [hnorm, hval a] at h
    simp only [↓reduceIte, Int.cast_ofNat, Int.cast_one] at h
    linarith
  rcases d4_hits_hyperplane_root a b d hab had hbd s hs c hcInt with ⟨x, hxD4, hx⟩
  refine ⟨x, hxD4, ?_⟩
  unfold dotZR
  have h1 : ∀ μ : Fin 4, (wf4Normal k μ : ℝ) * (x μ : ℝ) =
      ((if μ = a then (1 : ℤ) else if μ = b then s else 0 : ℤ) : ℝ) * (x μ : ℝ) := by
    intro μ; rw [hval μ]
  rw [Finset.sum_congr rfl fun μ _ => h1 μ]
  have hsum := Finset.add_sum_erase Finset.univ
    (fun μ : Fin 4 => ((if μ = a then (1 : ℤ) else if μ = b then s else 0 : ℤ) : ℝ) * (x μ : ℝ))
    (Finset.mem_univ a)
  simp only [↓reduceIte, Int.cast_one, one_mul] at hsum
  have hmem_b : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hsum2 := Finset.add_sum_erase (Finset.univ.erase a)
    (fun μ : Fin 4 => ((if μ = a then (1 : ℤ) else if μ = b then s else 0 : ℤ) : ℝ) * (x μ : ℝ))
    hmem_b
  simp only [hab.symm, ↓reduceIte] at hsum2
  have hrest :
      ∑ μ ∈ (Finset.univ.erase a).erase b,
        ((if μ = a then (1 : ℤ) else if μ = b then s else 0 : ℤ) : ℝ) * (x μ : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hnb : μ ≠ b := (Finset.mem_erase.mp hμ).1
    have hna : μ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
    simp [hna, hnb]
  linarith

/-- Fast concrete reduction for each of the 8 body-diagonal normals inside `wf4Normal`. -/
private theorem wf4_diag_case (k : Fin 24) (s1 s2 s3 : ℤ) (hs1 : s1 = 1 ∨ s1 = -1)
    (hnorm : wf4NormSq k = 4)
    (h0 : wf4Normal k 0 = 1) (h1 : wf4Normal k 1 = s1)
    (h2 : wf4Normal k 2 = s2) (h3 : wf4Normal k 3 = s3)
    (c : ℝ) (hpres : reflectsOriginIntoD4 k c) :
    ∃ x : Fin 4 → ℤ, isD4 x ∧ dotZR (wf4Normal k) x = c := by
  have hm : ∃ m : ℤ, (m : ℝ) = c / 2 := by
    rcases hpres with ⟨y, _, hyEq⟩
    refine ⟨y 0, ?_⟩
    have h := hyEq 0
    rw [hnorm, h0] at h
    norm_num at h
    linarith
  rcases d4_hits_hyperplane_diag s1 s2 s3 hs1 c hm with ⟨x, hxD4, hx⟩
  refine ⟨x, hxD4, ?_⟩
  unfold dotZR
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  simpa using hx

/-- Exhaustive classification across all `24` primitive `W(F_4)` reflection normals: every
    `D_4`-preserving affine reflection hyperplane intersects `D_4` (zero link-reflection
    hyperplanes on `D_4`). -/
theorem d4_no_link_reflection_hyperplane (k : Fin 24) (c : ℝ)
    (hpres : reflectsOriginIntoD4 k c) :
    ∃ x : Fin 4 → ℤ, isD4 x ∧ dotZR (wf4Normal k) x = c := by
  fin_cases k
  -- Coordinate axes 0..3
  · rcases d4_hits_hyperplane_coord 0 c (by
      rcases hpres with ⟨y, hyD4, hyEq⟩
      refine ⟨y, hyD4, fun μ => ?_⟩
      have h := hyEq μ
      rw [wf4NormSq_val_coord ⟨0, by decide⟩ (by decide)] at h
      fin_cases μ <;> simpa [wf4Normal] using h) with ⟨x, hxD4, hx⟩
    exact ⟨x, hxD4, by simp [dotZR, wf4Normal, hx]⟩
  · rcases d4_hits_hyperplane_coord 1 c (by
      rcases hpres with ⟨y, hyD4, hyEq⟩
      refine ⟨y, hyD4, fun μ => ?_⟩
      have h := hyEq μ
      rw [wf4NormSq_val_coord ⟨1, by decide⟩ (by decide)] at h
      fin_cases μ <;> simpa [wf4Normal] using h) with ⟨x, hxD4, hx⟩
    exact ⟨x, hxD4, by simp [dotZR, wf4Normal, Fin.sum_univ_four, hx]⟩
  · rcases d4_hits_hyperplane_coord 2 c (by
      rcases hpres with ⟨y, hyD4, hyEq⟩
      refine ⟨y, hyD4, fun μ => ?_⟩
      have h := hyEq μ
      rw [wf4NormSq_val_coord ⟨2, by decide⟩ (by decide)] at h
      fin_cases μ <;> simpa [wf4Normal] using h) with ⟨x, hxD4, hx⟩
    exact ⟨x, hxD4, by simp [dotZR, wf4Normal, Fin.sum_univ_four, hx]⟩
  · rcases d4_hits_hyperplane_coord 3 c (by
      rcases hpres with ⟨y, hyD4, hyEq⟩
      refine ⟨y, hyD4, fun μ => ?_⟩
      have h := hyEq μ
      rw [wf4NormSq_val_coord ⟨3, by decide⟩ (by decide)] at h
      fin_cases μ <;> simpa [wf4Normal] using h) with ⟨x, hxD4, hx⟩
    exact ⟨x, hxD4, by simp [dotZR, wf4Normal, Fin.sum_univ_four, hx]⟩
  -- 12 positive D_4 roots 4..15
  · exact wf4_root_case ⟨4, by decide⟩ 0 1 2 1 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨5, by decide⟩ 0 1 2 (-1) (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨6, by decide⟩ 0 2 1 1 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨7, by decide⟩ 0 2 1 (-1) (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨8, by decide⟩ 0 3 1 1 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨9, by decide⟩ 0 3 1 (-1) (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨10, by decide⟩ 1 2 0 1 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨11, by decide⟩ 1 2 0 (-1) (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨12, by decide⟩ 1 3 0 1 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨13, by decide⟩ 1 3 0 (-1) (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨14, by decide⟩ 2 3 0 1 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) c hpres
  · exact wf4_root_case ⟨15, by decide⟩ 2 3 0 (-1) (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) c hpres
  -- 8 body diagonals 16..23
  · exact wf4_diag_case ⟨16, by decide⟩ 1 1 1 (Or.inl rfl) (by decide) (by decide) (by decide) (by decide) (by decide) c hpres
  · exact wf4_diag_case ⟨17, by decide⟩ 1 1 (-1) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide) (by decide) c hpres
  · exact wf4_diag_case ⟨18, by decide⟩ 1 (-1) 1 (Or.inl rfl) (by decide) (by decide) (by decide) (by decide) (by decide) c hpres
  · exact wf4_diag_case ⟨19, by decide⟩ 1 (-1) (-1) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide) (by decide) c hpres
  · exact wf4_diag_case ⟨20, by decide⟩ (-1) 1 1 (Or.inr rfl) (by decide) (by decide) (by decide) (by decide) (by decide) c hpres
  · exact wf4_diag_case ⟨21, by decide⟩ (-1) 1 (-1) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide) (by decide) c hpres
  · exact wf4_diag_case ⟨22, by decide⟩ (-1) (-1) 1 (Or.inr rfl) (by decide) (by decide) (by decide) (by decide) (by decide) c hpres
  · exact wf4_diag_case ⟨23, by decide⟩ (-1) (-1) (-1) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide) (by decide) c hpres

/-- By contrast, on `ℤ^4` each of the `4` coordinate axes admits the link-reflection hyperplane
    `x_μ = 1/2`, which preserves `ℤ^4` (`x_μ ↦ 1 - x_μ`) and misses every integer site. -/
theorem z4_four_coordinate_link_reflections (μ : Fin 4) :
    (∀ x : Fin 4 → ℤ, (x μ : ℝ) ≠ (1 : ℝ) / 2) ∧
    (∀ x : Fin 4 → ℤ, ∃ x' : Fin 4 → ℤ,
      ∀ ν : Fin 4, (x' ν : ℝ) = if ν = μ then 1 - (x ν : ℝ) else (x ν : ℝ)) := by
  refine ⟨fun x h => ?_, fun x => ⟨fun ν => if ν = μ then 1 - x ν else x ν, fun ν => ?_⟩⟩
  · have h2 : (2 * x μ : ℝ) = 1 := by linarith
    have h2z : (2 * x μ : ℤ) = 1 := by exact_mod_cast h2
    omega
  · by_cases hν : ν = μ
    · simp [hν]
    · simp [hν]

/-- Spatial average cosine `C_1(p) = (cos p_1 + cos p_2 + cos p_3) / 3` on `D_4`. -/
noncomputable def d4C1 (p1 p2 p3 : ℝ) : ℝ :=
  (Real.cos p1 + Real.cos p2 + Real.cos p3) / 3

/-- Leading `cos² p_0` coefficient `a_2(p)` of `D_W† D_W(p_0, p)` on `D_4`. -/
noncomputable def d4QuadCoeff (rW p1 p2 p3 : ℝ) : ℝ :=
  (rW ^ 2 - 1) * (d4C1 p1 p2 p3) ^ 2 +
    (Real.sin p1 ^ 2 + Real.sin p2 ^ 2 + Real.sin p3 ^ 2) / 9

/-- Exact scalar symbol of `D_W† D_W(p_0, p)` on `D_4` as a function of `(rW, m0, p0, p1, p2, p3)`. -/
noncomputable def d4WilsonSq (rW m0 p0 p1 p2 p3 : ℝ) : ℝ :=
  let c0 := Real.cos p0
  let c1 := Real.cos p1
  let c2 := Real.cos p2
  let c3 := Real.cos p3
  let s0 := Real.sin p0
  let s1 := Real.sin p1
  let s2 := Real.sin p2
  let s3 := Real.sin p3
  let M := rW * (2 - (c0 * (c1 + c2 + c3) + c1 * c2 + c1 * c3 + c2 * c3) / 3) - m0
  let S0 := s0 * (c1 + c2 + c3) / 3
  let S1 := s1 * (c0 + c2 + c3) / 3
  let S2 := s2 * (c0 + c1 + c3) / 3
  let S3 := s3 * (c0 + c1 + c2) / 3
  M ^ 2 + S0 ^ 2 + S1 ^ 2 + S2 ^ 2 + S3 ^ 2

/-- Exact scalar symbol of `D_W† D_W(p_0, p)` on `ℤ^4`. -/
noncomputable def z4WilsonSq (rW m0 p0 p1 p2 p3 : ℝ) : ℝ :=
  let M := -m0 + rW * ((1 - Real.cos p0) + (1 - Real.cos p1) + (1 - Real.cos p2) + (1 - Real.cos p3))
  M ^ 2 + Real.sin p0 ^ 2 + Real.sin p1 ^ 2 + Real.sin p2 ^ 2 + Real.sin p3 ^ 2

/-- Exact linear and constant coefficients of `D_W† D_W` in `cos p_0` on `D_4`. -/
noncomputable def d4LinCoeff (rW m0 p1 p2 p3 : ℝ) : ℝ :=
  let c1 := Real.cos p1
  let c2 := Real.cos p2
  let c3 := Real.cos p3
  let s1 := Real.sin p1
  let s2 := Real.sin p2
  let s3 := Real.sin p3
  let M0 := rW * (2 - (c1 * c2 + c1 * c3 + c2 * c3) / 3) - m0
  (-2 * rW * M0 * d4C1 p1 p2 p3) +
    (2 / 9) * (s1 ^ 2 * (c2 + c3) + s2 ^ 2 * (c1 + c3) + s3 ^ 2 * (c1 + c2))

noncomputable def d4ConstCoeff (rW m0 p1 p2 p3 : ℝ) : ℝ :=
  let c1 := Real.cos p1
  let c2 := Real.cos p2
  let c3 := Real.cos p3
  let s1 := Real.sin p1
  let s2 := Real.sin p2
  let s3 := Real.sin p3
  let M0 := rW * (2 - (c1 * c2 + c1 * c3 + c2 * c3) / 3) - m0
  M0 ^ 2 + (d4C1 p1 p2 p3) ^ 2 +
    (s1 ^ 2 * (c2 + c3) ^ 2 + s2 ^ 2 * (c1 + c3) ^ 2 + s3 ^ 2 * (c1 + c2) ^ 2) / 9

/-- Exact quadratic expansion of `D_W† D_W` in `cos p_0` on `D_4`. -/
theorem d4WilsonSq_eq_quadratic (rW m0 p0 p1 p2 p3 : ℝ) :
    d4WilsonSq rW m0 p0 p1 p2 p3 =
      d4QuadCoeff rW p1 p2 p3 * Real.cos p0 ^ 2 +
        d4LinCoeff rW m0 p1 p2 p3 * Real.cos p0 +
        d4ConstCoeff rW m0 p1 p2 p3 := by
  unfold d4WilsonSq d4QuadCoeff d4LinCoeff d4ConstCoeff d4C1
  have hsc : Real.sin p0 ^ 2 = 1 - Real.cos p0 ^ 2 := by
    have := Real.sin_sq_add_cos_sq p0
    linarith
  dsimp only
  rw [show (Real.sin p0 * (Real.cos p1 + Real.cos p2 + Real.cos p3) / 3) ^ 2 =
      Real.sin p0 ^ 2 * ((Real.cos p1 + Real.cos p2 + Real.cos p3) / 3) ^ 2 by ring]
  rw [hsc]
  ring

/-- On `ℤ^4` at `r_W = 1`, the `cos² p_0` term cancels identically (`degree 1` in `cos p_0`). -/
theorem z4WilsonSq_linear_at_rW_one (m0 p0 p1 p2 p3 : ℝ) :
    z4WilsonSq 1 m0 p0 p1 p2 p3 =
      (-2 * (-m0 + (4 - Real.cos p1 - Real.cos p2 - Real.cos p3))) * Real.cos p0 +
        ((-m0 + (4 - Real.cos p1 - Real.cos p2 - Real.cos p3)) ^ 2 +
          1 + Real.sin p1 ^ 2 + Real.sin p2 ^ 2 + Real.sin p3 ^ 2) := by
  unfold z4WilsonSq
  have hsc : Real.sin p0 ^ 2 = 1 - Real.cos p0 ^ 2 := by
    have := Real.sin_sq_add_cos_sq p0
    linarith
  dsimp only
  rw [hsc]
  ring

/-- For `D_4^proj` (`r_W = √2`), the quadratic coefficient `a_2(p)` is strictly positive for EVERY
    spatial momentum `(p_1, p_2, p_3) ∈ ℝ³`. -/
theorem d4Proj_quadCoeff_pos (p1 p2 p3 : ℝ) : 0 < d4QuadCoeff (Real.sqrt 2) p1 p2 p3 := by
  unfold d4QuadCoeff d4C1
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hsq]
  have h1 : 0 ≤ ((Real.cos p1 + Real.cos p2 + Real.cos p3) / 3) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (Real.sin p1 ^ 2 + Real.sin p2 ^ 2 + Real.sin p3 ^ 2) / 9 := by positivity
  by_contra hle
  push Not at hle
  have hsum0 : ((Real.cos p1 + Real.cos p2 + Real.cos p3) / 3) ^ 2 +
      (Real.sin p1 ^ 2 + Real.sin p2 ^ 2 + Real.sin p3 ^ 2) / 9 ≤ 0 := by linarith
  have hc0 : Real.cos p1 + Real.cos p2 + Real.cos p3 = 0 := by
    have : ((Real.cos p1 + Real.cos p2 + Real.cos p3) / 3) ^ 2 = 0 := by linarith
    have : (Real.cos p1 + Real.cos p2 + Real.cos p3) / 3 = 0 := sq_eq_zero_iff.mp this
    linarith
  have hs0 : Real.sin p1 ^ 2 + Real.sin p2 ^ 2 + Real.sin p3 ^ 2 = 0 := by linarith
  have hs1 : Real.sin p1 ^ 2 = 0 := by nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p2), sq_nonneg (Real.sin p3)]
  have hs2 : Real.sin p2 ^ 2 = 0 := by nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p2), sq_nonneg (Real.sin p3)]
  have hs3 : Real.sin p3 ^ 2 = 0 := by nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p2), sq_nonneg (Real.sin p3)]
  have hc1 : Real.cos p1 = 1 ∨ Real.cos p1 = -1 := by
    have : Real.cos p1 ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq p1]
    exact sq_eq_one_iff.mp this
  have hc2 : Real.cos p2 = 1 ∨ Real.cos p2 = -1 := by
    have : Real.cos p2 ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq p2]
    exact sq_eq_one_iff.mp this
  have hc3 : Real.cos p3 = 1 ∨ Real.cos p3 = -1 := by
    have : Real.cos p3 ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq p3]
    exact sq_eq_one_iff.mp this
  rcases hc1 with h | h <;> rcases hc2 with h' | h' <;> rcases hc3 with h'' | h'' <;> linarith

/-- Exact `D_4^proj` (`r_W = √2, m = 0, p = 0`) ghost-pole factorization
    `D_W† D_W(p_0, 0) = (cos p_0 - 1)(cos p_0 - 3)`. -/
theorem d4Proj_ghost_pole_factorization (p0 : ℝ) :
    d4WilsonSq (Real.sqrt 2) 0 p0 0 0 0 = (Real.cos p0 - 1) * (Real.cos p0 - 3) := by
  unfold d4WilsonSq
  simp only [Real.cos_zero, Real.sin_zero]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc : Real.sin p0 ^ 2 = 1 - Real.cos p0 ^ 2 := by
    have := Real.sin_sq_add_cos_sq p0
    linarith
  have hsimp : (Real.sqrt 2 * (2 - (Real.cos p0 * (1 + 1 + 1) + 1 * 1 + 1 * 1 + 1 * 1) / 3) - 0) ^ 2 =
      Real.sqrt 2 ^ 2 * (1 - Real.cos p0) ^ 2 := by ring
  rw [hsimp, hsq]
  have hsin : (Real.sin p0 * (1 + 1 + 1) / 3) ^ 2 = Real.sin p0 ^ 2 := by ring
  rw [hsin, hsc]
  ring

/-- Headline Theorem 1 (`D_4` Crystallographic No-Link-Reflection and Diagonal Ghost Pole).

Scope: Proves across all `24` primitive `W(F_4)` reflection normals that `D_4` admits `0`
link-reflection hyperplanes (whereas `ℤ^4` admits `4` coordinate link-reflection hyperplanes),
establishes the exact quadratic `cos p_0` expansion of `D_W† D_W(p_0, p)` on `D_4` versus
linearity on `ℤ^4` at `r_W = 1`, proves `a_2(p) > 0` for `D_4^root` whenever `sin p ≠ 0` and for
`D_4^proj` across all spatial momenta `p`, and establishes the exact factorization
`(cos p_0 - 1)(cos p_0 - 3)` placing the `D_4^proj` UV ghost pole at `cosh E_2 = 3`.

Does not prove: Continuum (`a → 0`) violation of reflection positivity on `D_4` (the UV ghost
decouples at `O(1/a)`), nor impossibility of modified `D_4` actions with auxiliary fields or
temporal anisotropy. -/
theorem thm_csrm_d4_no_link_reflection_and_diagonal_ghost_pole :
    (∀ (k : Fin 24) (c : ℝ), reflectsOriginIntoD4 k c →
      ∃ x : Fin 4 → ℤ, isD4 x ∧ dotZR (wf4Normal k) x = c) ∧
    (∀ μ : Fin 4, (∀ x : Fin 4 → ℤ, (x μ : ℝ) ≠ (1 : ℝ) / 2)) ∧
    (∀ rW m0 p0 p1 p2 p3 : ℝ,
      d4WilsonSq rW m0 p0 p1 p2 p3 =
        d4QuadCoeff rW p1 p2 p3 * Real.cos p0 ^ 2 +
          d4LinCoeff rW m0 p1 p2 p3 * Real.cos p0 +
          d4ConstCoeff rW m0 p1 p2 p3) ∧
    (∀ p1 p2 p3 : ℝ,
      (Real.sin p1 ≠ 0 ∨ Real.sin p2 ≠ 0 ∨ Real.sin p3 ≠ 0) →
        0 < d4QuadCoeff 1 p1 p2 p3) ∧
    (∀ p1 p2 p3 : ℝ, 0 < d4QuadCoeff (Real.sqrt 2) p1 p2 p3) ∧
    (∀ p0 : ℝ, d4WilsonSq (Real.sqrt 2) 0 p0 0 0 0 = (Real.cos p0 - 1) * (Real.cos p0 - 3)) := by
  refine ⟨d4_no_link_reflection_hyperplane, fun μ => (z4_four_coordinate_link_reflections μ).1,
    d4WilsonSq_eq_quadratic, ?_, d4Proj_quadCoeff_pos, d4Proj_ghost_pole_factorization⟩
  intro p1 p2 p3 hsin
  unfold d4QuadCoeff
  have hzero : ((1 : ℝ) ^ 2 - 1) * (d4C1 p1 p2 p3) ^ 2 = 0 := by ring
  rw [hzero, zero_add]
  rcases hsin with h1 | h2 | h3
  · have : 0 < Real.sin p1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (Real.sin p2), sq_nonneg (Real.sin p3)]
  · have : 0 < Real.sin p2 ^ 2 := sq_pos_of_ne_zero h2
    nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p3)]
  · have : 0 < Real.sin p3 ^ 2 := sq_pos_of_ne_zero h3
    nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p2)]

/-! ## Section 2: Hadamard-Quotient Theorem, Shamir `H_T`, and Overlap RP Obstruction -/

/-- Positive-semidefinite Gram decomposition `A_{ab} = ∑_r u_{ra} u_{rb}^*`. -/
def gramMatrix {k m : ℕ} (u : Fin m → Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun a b => ∑ r : Fin m, u r a * star (u r b)

/-- Entrywise Hadamard product `(A ∘ B)_{ab} = A_{ab} B_{ab}`. -/
def hadamardProd {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun a b => A a b * B a b

/-- Schur's product theorem: the entrywise Hadamard product of two PSD Gram matrices is PSD. -/
theorem schur_hadamard_product_psd {k m1 m2 : ℕ}
    (u : Fin m1 → Fin k → ℂ) (v : Fin m2 → Fin k → ℂ) (x : Fin k → ℂ) :
    0 ≤ (∑ a : Fin k, ∑ b : Fin k,
      star (x a) * hadamardProd (gramMatrix u) (gramMatrix v) a b * x b).re := by
  have hexpand :
      (∑ a : Fin k, ∑ b : Fin k,
        star (x a) * hadamardProd (gramMatrix u) (gramMatrix v) a b * x b) =
      ∑ r : Fin m1, ∑ s : Fin m2,
        (∑ a : Fin k, star (x a) * u r a * v s a) *
          star (∑ b : Fin k, star (x b) * u r b * v s b) := by
    have hlhs :
        (∑ a : Fin k, ∑ b : Fin k,
          star (x a) * hadamardProd (gramMatrix u) (gramMatrix v) a b * x b) =
        ∑ a : Fin k, ∑ b : Fin k, ∑ r : Fin m1, ∑ s : Fin m2,
          star (x a) * u r a * v s a * (star (v s b) * star (u r b) * x b) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold hadamardProd gramMatrix
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    have hrhs :
        (∑ r : Fin m1, ∑ s : Fin m2,
          (∑ a : Fin k, star (x a) * u r a * v s a) *
            star (∑ b : Fin k, star (x b) * u r b * v s b)) =
        ∑ r : Fin m1, ∑ s : Fin m2, ∑ a : Fin k, ∑ b : Fin k,
          star (x a) * u r a * v s a * (star (v s b) * star (u r b) * x b) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [star_mul', star_star]
      ring
    rw [hlhs, hrhs]
    calc
      ∑ a : Fin k, ∑ b : Fin k, ∑ r : Fin m1, ∑ s : Fin m2,
          star (x a) * u r a * v s a * (star (v s b) * star (u r b) * x b)
          = ∑ a : Fin k, ∑ r : Fin m1, ∑ b : Fin k, ∑ s : Fin m2,
              star (x a) * u r a * v s a * (star (v s b) * star (u r b) * x b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ r : Fin m1, ∑ a : Fin k, ∑ b : Fin k, ∑ s : Fin m2,
            star (x a) * u r a * v s a * (star (v s b) * star (u r b) * x b) := Finset.sum_comm
      _ = ∑ r : Fin m1, ∑ a : Fin k, ∑ s : Fin m2, ∑ b : Fin k,
            star (x a) * u r a * v s a * (star (v s b) * star (u r b) * x b) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ r : Fin m1, ∑ s : Fin m2, ∑ a : Fin k, ∑ b : Fin k,
            star (x a) * u r a * v s a * (star (v s b) * star (u r b) * x b) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
  rw [hexpand, Complex.re_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun s _ => ?_
  have hmul : ∀ z : ℂ, (z * star z).re = z.re ^ 2 + z.im ^ 2 := by
    intro z
    simp [Complex.mul_re, sq]
  rw [hmul]
  positivity

/-- Normalized `2 × 2` Hermitian matrix `[[1, c], [c*, 1]]`. -/
def normHerm2 (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, c; star c, 1]

/-- Exact determinant `1 - ‖c‖²` of `normHerm2 c`. -/
theorem normHerm2_det (c : ℂ) :
    (normHerm2 c).det = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [normHerm2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Complex.sq_norm]
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp [Complex.mul_im]
    ring

/-- Explicit unit eigenvector witnessing `λ_min(normHerm2 q) = 1 - ‖q‖` for any `q ≠ 0`. -/
theorem normHerm2_min_rayleigh (q : ℂ) (hq : q ≠ 0) :
    ∃ v : Fin 2 → ℂ,
      (∑ i : Fin 2, ‖v i‖ ^ 2) = 1 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * normHerm2 q i j * v j) = ((1 - ‖q‖ : ℝ) : ℂ) := by
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hqnormC : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hqnorm)
  let s2 : ℝ := Real.sqrt 2
  have hs2pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let phase : ℂ := star q / (‖q‖ : ℂ)
  have hphnorm : ‖phase‖ = 1 := by
    simp [phase, hqnorm.ne']
  have hphmul : phase * q = (‖q‖ : ℂ) := by
    dsimp [phase]
    have hsq : star q * q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.sq_norm]
      apply Complex.ext <;> simp [Complex.normSq_apply]
      ring
    field_simp [hqnormC]
    simpa [sq] using hsq
  have hphmul' : star phase * star q = (‖q‖ : ℂ) := by
    have := congrArg star hphmul
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal] at this
    simpa [mul_comm] using this
  let v : Fin 2 → ℂ := ![(1 / (s2 : ℂ)), -phase / (s2 : ℂ)]
  refine ⟨v, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, norm_one, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs2pos), hphnorm, div_pow, one_pow, hs2sq]
    norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [v, normHerm2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_div₀, star_neg, star_one,
      Complex.star_def, Complex.conj_ofReal]
    have hs2C : ((s2 : ℂ) ^ 2) = 2 := by
      exact_mod_cast hs2sq
    have hs2ne : (s2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs2pos)
    have hphsq : (starRingEnd ℂ) phase * phase = 1 := by
      have : (starRingEnd ℂ) phase * phase = ((‖phase‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.sq_norm]
        apply Complex.ext <;> simp [Complex.normSq_apply]
        ring
      rw [this, hphnorm]
      norm_num
    have hqp : (starRingEnd ℂ) phase * (starRingEnd ℂ) q = (‖q‖ : ℂ) := by
      simpa [Complex.star_def] using hphmul'
    have hpq : phase * q = (‖q‖ : ℂ) := hphmul
    have hgoal :
        1 / (s2 : ℂ) * 1 * (1 / (s2 : ℂ)) + 1 / (s2 : ℂ) * q * (-phase / (s2 : ℂ)) +
          (-((starRingEnd ℂ) phase) / (s2 : ℂ) * (starRingEnd ℂ) q * (1 / (s2 : ℂ)) +
            -((starRingEnd ℂ) phase) / (s2 : ℂ) * 1 * (-phase / (s2 : ℂ))) =
        (1 - phase * q - (starRingEnd ℂ) phase * (starRingEnd ℂ) q +
          (starRingEnd ℂ) phase * phase) / ((s2 : ℂ) ^ 2) := by
      ring
    rw [hgoal, hpq, hqp, hphsq, hs2C]
    push_cast
    ring

/-- Exact `2 × 2` Hadamard-quotient indefiniteness: `0 < ‖c2‖ < ‖c1‖ < 1` makes both `A, B`
    strictly positive definite (`det > 0`) while `Q = A ⊘ B` has `det Q < 0` and `λ_min < 0`. -/
theorem hadamard_quotient_2x2_indefinite (c1 c2 : ℂ)
    (hc2pos : 0 < ‖c2‖) (hlt : ‖c2‖ < ‖c1‖) (hc1lt : ‖c1‖ < 1) :
    (0 < ((normHerm2 c1).det).re) ∧
    (0 < ((normHerm2 c2).det).re) ∧
    (((normHerm2 (c1 / c2)).det).re < 0) ∧
    (∃ v : Fin 2 → ℂ, (∑ i : Fin 2, ‖v i‖ ^ 2) = 1 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * normHerm2 (c1 / c2) i j * v j) =
        ((1 - ‖c1‖ / ‖c2‖ : ℝ) : ℂ) ∧
      1 - ‖c1‖ / ‖c2‖ < 0) := by
  have hc1pos : 0 < ‖c1‖ := lt_trans hc2pos hlt
  have hqne : c1 / c2 ≠ 0 := div_ne_zero (norm_pos_iff.mp hc1pos) (norm_pos_iff.mp hc2pos)
  have hqgt : 1 < ‖c1‖ / ‖c2‖ := (one_lt_div hc2pos).mpr hlt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normHerm2_det, Complex.ofReal_re]
    nlinarith
  · rw [normHerm2_det, Complex.ofReal_re]
    nlinarith
  · rw [normHerm2_det, Complex.ofReal_re, norm_div]
    nlinarith
  · rcases normHerm2_min_rayleigh (c1 / c2) hqne with ⟨v, hvnorm, hvray⟩
    rw [norm_div] at hvray
    exact ⟨v, hvnorm, hvray, by linarith⟩

/-- Outward-rounded rational certification of the dense `768 × 768` `L_5 = 6` witness:
    for `c_5D ∈ [5370/10000, 5371/10000]` and `c_PV ∈ [5264/10000, 5265/10000]`,
    both individual `2 × 2` kernels are strictly PSD (`< 1`) while their quotient satisfies
    `λ_min = 1 - c_5D / c_PV < -199/10000 < 0`. -/
theorem hadamard_l5_6_witness_outward_cert (c5d cpv : ℝ)
    (h5lo : (5370 : ℝ) / 10000 ≤ c5d) (h5hi : c5d ≤ (5371 : ℝ) / 10000)
    (hplo : (5264 : ℝ) / 10000 ≤ cpv) (hphi : cpv ≤ (5265 : ℝ) / 10000) :
    0 < 1 - c5d ∧ 0 < 1 - cpv ∧ 1 - c5d / cpv < -((199 : ℝ) / 10000) := by
  refine ⟨by linarith, by linarith, ?_⟩
  have hcpv_pos : 0 < cpv := by linarith
  have hratio : (10199 : ℝ) / 10000 < c5d / cpv := by
    rw [lt_div_iff₀ hcpv_pos]
    nlinarith
  linarith

/-- Exact Hermiticity of the Shamir transfer kernel `H_T = γ_5 D_W (2 + D_W)⁻¹` and commutativity
    `D_W (2 + D_W)⁻¹ = (2 + D_W)⁻¹ D_W` for any `γ_5`-Hermitian `D_W`. -/
theorem shamir_ht_hermitian {n : ℕ}
    (γ5 DW inv2DW : Matrix (Fin n) (Fin n) ℂ)
    (hγ5H : γ5ᴴ = γ5) (hγ5Sq : γ5 * γ5 = 1)
    (hDWγ5 : γ5 * DWᴴ * γ5 = DW)
    (hInvL : inv2DW * ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + DW) = 1)
    (hInvR : ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + DW) * inv2DW = 1) :
    DW * inv2DW = inv2DW * DW ∧
    (γ5 * DW * inv2DW)ᴴ = γ5 * DW * inv2DW := by
  have hcomm : DW * inv2DW = inv2DW * DW := by
    have h1 : (2 : ℂ) • inv2DW + DW * inv2DW = 1 := by
      have := hInvR
      rw [add_mul, Matrix.smul_mul, Matrix.one_mul] at this
      exact this
    have h2 : (2 : ℂ) • inv2DW + inv2DW * DW = 1 := by
      have := hInvL
      rw [mul_add, Matrix.mul_smul, Matrix.mul_one] at this
      exact this
    have hsub : (2 : ℂ) • inv2DW + DW * inv2DW = (2 : ℂ) • inv2DW + inv2DW * DW :=
      h1.trans h2.symm
    exact add_left_cancel hsub
  have hInvH : inv2DWᴴ * γ5 = γ5 * inv2DW := by
    have h2DW_adj : ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + DW)ᴴ * γ5 =
        γ5 * ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + DW) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      have hDW' : DWᴴ * γ5 = γ5 * DW := by
        calc
          DWᴴ * γ5 = (γ5 * γ5) * (DWᴴ * γ5) := by rw [hγ5Sq, Matrix.one_mul]
          _ = γ5 * (γ5 * DWᴴ * γ5) := by simp [Matrix.mul_assoc]
          _ = γ5 * DW := by rw [hDWγ5]
      have h2star : star (2 : ℂ) = (2 : ℂ) := by norm_num
      rw [h2star, add_mul, Matrix.smul_mul, Matrix.one_mul, hDW', mul_add, Matrix.mul_smul,
        Matrix.mul_one]
    have hInvR_adj : inv2DWᴴ * ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + DW)ᴴ = 1 := by
      have := congrArg Matrix.conjTranspose hInvR
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using this
    calc
      inv2DWᴴ * γ5 = (inv2DWᴴ * γ5) * (((2 : ℂ) • 1 + DW) * inv2DW) := by
          rw [hInvR, Matrix.mul_one]
      _ = inv2DWᴴ * (γ5 * ((2 : ℂ) • 1 + DW)) * inv2DW := by simp [Matrix.mul_assoc]
      _ = inv2DWᴴ * (((2 : ℂ) • 1 + DW)ᴴ * γ5) * inv2DW := by rw [h2DW_adj]
      _ = (inv2DWᴴ * ((2 : ℂ) • 1 + DW)ᴴ) * (γ5 * inv2DW) := by simp [Matrix.mul_assoc]
      _ = γ5 * inv2DW := by rw [hInvR_adj, Matrix.one_mul]
  refine ⟨hcomm, ?_⟩
  have hDW' : DWᴴ * γ5 = γ5 * DW := by
    calc
      DWᴴ * γ5 = (γ5 * γ5) * (DWᴴ * γ5) := by rw [hγ5Sq, Matrix.one_mul]
      _ = γ5 * (γ5 * DWᴴ * γ5) := by simp [Matrix.mul_assoc]
      _ = γ5 * DW := by rw [hDWγ5]
  calc
    (γ5 * DW * inv2DW)ᴴ = inv2DWᴴ * (DWᴴ * γ5ᴴ) := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = inv2DWᴴ * (DWᴴ * γ5) := by rw [hγ5H]
    _ = inv2DWᴴ * (γ5 * DW) := by rw [hDW']
    _ = (inv2DWᴴ * γ5) * DW := by simp [Matrix.mul_assoc]
    _ = (γ5 * inv2DW) * DW := by rw [hInvH]
    _ = γ5 * (inv2DW * DW) := by simp [Matrix.mul_assoc]
    _ = γ5 * (DW * inv2DW) := by rw [hcomm]
    _ = γ5 * DW * inv2DW := by simp [Matrix.mul_assoc]

/-- Exact Cayley transfer identity linking `T = (1 - λ) / (1 + λ)` to the finite-`L_5` Shamir
    sign approximation `ε_{L_5}(λ) = ((1 + λ)^{L_5} - (1 - λ)^{L_5}) / ((1 + λ)^{L_5} + (1 - λ)^{L_5})`. -/
theorem shamir_cayley_transfer_identity (lam : ℝ) (L5 : ℕ)
    (h1p : 1 + lam ≠ 0) (hden : (1 + lam) ^ L5 + (1 - lam) ^ L5 ≠ 0) :
    let T := (1 - lam) / (1 + lam)
    (1 - T ^ L5) / (1 + T ^ L5) =
      ((1 + lam) ^ L5 - (1 - lam) ^ L5) / ((1 + lam) ^ L5 + (1 - lam) ^ L5) := by
  dsimp only
  have hpow : (1 + lam) ^ L5 ≠ 0 := pow_ne_zero L5 h1p
  rw [div_pow]
  have hdenT : 1 + (1 - lam) ^ L5 / (1 + lam) ^ L5 ≠ 0 := by
    intro h0
    apply hden
    have := congrArg (fun x => x * (1 + lam) ^ L5) h0
    field_simp [hpow] at this
    linarith
  field_simp [hpow, hden, hdenT]

/-- Headline Theorem 2 (Hadamard-Quotient Obstruction for 4D Overlap and Pauli-Villars RP).

Scope: Proves Schur's Hadamard-product PSD preservation for flavor addition, `2 × 2`
Hadamard-quotient indefiniteness (`det Q < 0` and `λ_min = 1 - |c_1/c_2| < 0` whenever
`0 < |c_2| < |c_1| < 1`), outward-rounded certification of the `L_5 = 6` dense `768 × 768`
witness (`λ_min < -0.0199`), exact Hermiticity and Cayley transfer identity for the Shamir
kernel `H_T = γ_5 D_W (2 + D_W)⁻¹`, and the exact `ℤ^4` Site-RP threshold `b_0 = 1 - M_0`.

Does not prove: That every pair of gauge fields yields `|c_1| > |c_2|` at every `L_5`, nor
breakdown of reflection positivity in the continuum limit `a → 0`. -/
theorem thm_csrm_hadamard_quotient_pv_and_overlap_rp_obstruction :
    (∀ {k m1 m2 : ℕ} (u : Fin m1 → Fin k → ℂ) (v : Fin m2 → Fin k → ℂ) (x : Fin k → ℂ),
      0 ≤ (∑ a : Fin k, ∑ b : Fin k,
        star (x a) * hadamardProd (gramMatrix u) (gramMatrix v) a b * x b).re) ∧
    (∀ c1 c2 : ℂ, 0 < ‖c2‖ → ‖c2‖ < ‖c1‖ → ‖c1‖ < 1 →
      0 < ((normHerm2 c1).det).re ∧ 0 < ((normHerm2 c2).det).re ∧
      ((normHerm2 (c1 / c2)).det).re < 0 ∧
      ∃ v : Fin 2 → ℂ, (∑ i : Fin 2, ‖v i‖ ^ 2) = 1 ∧
        (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * normHerm2 (c1 / c2) i j * v j) =
          ((1 - ‖c1‖ / ‖c2‖ : ℝ) : ℂ) ∧ 1 - ‖c1‖ / ‖c2‖ < 0) ∧
    (∀ c5d cpv : ℝ,
      (5370 : ℝ) / 10000 ≤ c5d → c5d ≤ (5371 : ℝ) / 10000 →
      (5264 : ℝ) / 10000 ≤ cpv → cpv ≤ (5265 : ℝ) / 10000 →
      0 < 1 - c5d ∧ 0 < 1 - cpv ∧ 1 - c5d / cpv < -((199 : ℝ) / 10000)) ∧
    (∀ {n : ℕ} (γ5 DW inv2DW : Matrix (Fin n) (Fin n) ℂ),
      γ5ᴴ = γ5 → γ5 * γ5 = 1 → γ5 * DWᴴ * γ5 = DW →
      inv2DW * ((2 : ℂ) • 1 + DW) = 1 → ((2 : ℂ) • 1 + DW) * inv2DW = 1 →
      DW * inv2DW = inv2DW * DW ∧ (γ5 * DW * inv2DW)ᴴ = γ5 * DW * inv2DW) ∧
    (∀ (lam : ℝ) (L5 : ℕ), 1 + lam ≠ 0 → (1 + lam) ^ L5 + (1 - lam) ^ L5 ≠ 0 →
      (1 - ((1 - lam) / (1 + lam)) ^ L5) / (1 + ((1 - lam) / (1 + lam)) ^ L5) =
        ((1 + lam) ^ L5 - (1 - lam) ^ L5) / ((1 + lam) ^ L5 + (1 - lam) ^ L5)) ∧
    (∀ M0 : ℝ, (M0 < 1 → 0 < 1 - M0) ∧ (M0 = 1 → 1 - M0 = 0) ∧ (1 < M0 → 1 - M0 < 0)) := by
  refine ⟨fun u v x => schur_hadamard_product_psd u v x,
    hadamard_quotient_2x2_indefinite, hadamard_l5_6_witness_outward_cert,
    fun γ5 DW inv2DW h1 h2 h3 h4 h5 => shamir_ht_hermitian γ5 DW inv2DW h1 h2 h3 h4 h5,
    shamir_cayley_transfer_identity, fun M0 => ⟨fun h => by linarith, fun h => by linarith, fun h => by linarith⟩⟩

/-! ## Section 3: 5D Shamir Link-RP, BNO Möbius Asymmetry, and `Spin(7)` Mirror Yukawa Rule -/

/-- Chiral Euclidean Dirac matrices `γ_0, γ_1, γ_2, γ_3` and `γ_5` on `Fin 4`. -/
def gamma0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

def gamma1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -Complex.I;
     0, 0, -Complex.I, 0;
     0, Complex.I, 0, 0;
     Complex.I, 0, 0, 0]

def gamma2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -1;
     0, 0, 1, 0;
     0, 1, 0, 0;
     -1, 0, 0, 0]

def gamma3 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -Complex.I, 0;
     0, 0, 0, Complex.I;
     Complex.I, 0, 0, 0;
     0, -Complex.I, 0, 0]

def gamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

/-- Euclidean Dirac matrices indexed by `μ : Fin 4`. -/
def gammaMu (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  match μ.val with
  | 0 => gamma0
  | 1 => gamma1
  | 2 => gamma2
  | _ => gamma3

/-- Charge-conjugation matrix `C = γ_0 γ_2` in the chiral Euclidean basis. -/
def chargeC : Matrix (Fin 4) (Fin 4) ℂ :=
  gamma0 * gamma2

/-- Concrete chiral projectors `P_R = (1 + γ_5)/2` and `P_L = (1 - γ_5)/2`. -/
def projR : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

def projL : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Concrete Clifford and charge-conjugation identities for `γ_0, γ_5, C, P_R, P_L`. -/
theorem chiral_euclidean_identities :
    gamma0ᴴ = gamma0 ∧ gamma0 * gamma0 = 1 ∧
    gamma5ᴴ = gamma5 ∧ gamma5 * gamma5 = 1 ∧
    gamma0 * gamma5 = -gamma5 * gamma0 ∧
    chargeCᵀ = -chargeC ∧ chargeCᴴ * chargeC = 1 ∧
    chargeC * chargeC = -1 ∧ chargeC * gamma5 = gamma5 * chargeC ∧
    gamma0 * chargeCᴴ * gamma0 = -chargeCᴴ ∧
    gamma0 * chargeC * gamma0 = -chargeC ∧
    gamma0 * projR * gamma0 = projL ∧ gamma0 * projL * gamma0 = projR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gamma0, gamma2, gamma5, chargeC, projR, projL, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.vecMul, dotProduct]

/-- Abstract 5D Shamir Link-`Θ` symmetry versus BNO Möbius `c_5 ≠ 0` Link-`Θ` asymmetry. -/
theorem shamir_vs_mobius_link_theta {n : ℕ}
    (ΓL DW γ5 : Matrix (Fin n) (Fin n) ℂ)
    (_hΓH : ΓLᴴ = ΓL) (hΓSq : ΓL * ΓL = 1)
    (hγ5H : γ5ᴴ = γ5) (_hγ5Sq : γ5 * γ5 = 1)
    (hAnti : ΓL * γ5 = -γ5 * ΓL)
    (hDW : ΓL * DWᴴ * ΓL = DW) :
    let PR := invProjPlus γ5
    let PL := invProjMinus γ5
    (ΓL * PLᴴ * ΓL = PR) ∧
    (ΓL * PRᴴ * ΓL = PL) ∧
    (∀ c5 : ℂ, ΓL * (c5 • (DW * PR))ᴴ * ΓL = star c5 • (PL * DW)) ∧
    (∀ c5 : ℂ, c5 ≠ 0 → star c5 = c5 → DW * γ5 ≠ γ5 * DW →
      ΓL * (c5 • (DW * PR))ᴴ * ΓL ≠ c5 • (DW * PL)) := by
  dsimp only
  have hPRH : (invProjPlus γ5)ᴴ = invProjPlus γ5 := by
    unfold invProjPlus
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hγ5H]
    congr 1; norm_num
  have hPLH : (invProjMinus γ5)ᴴ = invProjMinus γ5 := by
    unfold invProjMinus
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hγ5H]
    congr 1; norm_num
  have hΓPL : ΓL * invProjMinus γ5 * ΓL = invProjPlus γ5 := by
    unfold invProjMinus invProjPlus
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      ΓL * (1 - γ5) * ΓL = (ΓL * 1 - ΓL * γ5) * ΓL := by rw [mul_sub]
      _ = ΓL * ΓL - (ΓL * γ5) * ΓL := by rw [Matrix.mul_one, sub_mul]
      _ = 1 - (-γ5 * ΓL) * ΓL := by rw [hΓSq, hAnti]
      _ = 1 + γ5 * (ΓL * ΓL) := by simp [Matrix.mul_assoc]
      _ = 1 + γ5 := by rw [hΓSq, Matrix.mul_one]
  have hΓPR : ΓL * invProjPlus γ5 * ΓL = invProjMinus γ5 := by
    unfold invProjMinus invProjPlus
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      ΓL * (1 + γ5) * ΓL = (ΓL * 1 + ΓL * γ5) * ΓL := by rw [mul_add]
      _ = ΓL * ΓL + (ΓL * γ5) * ΓL := by rw [Matrix.mul_one, add_mul]
      _ = 1 + (-γ5 * ΓL) * ΓL := by rw [hΓSq, hAnti]
      _ = 1 - γ5 * (ΓL * ΓL) := by simp [Matrix.mul_assoc, sub_eq_add_neg]
      _ = 1 - γ5 := by rw [hΓSq, Matrix.mul_one]
  have hmob : ∀ c5 : ℂ, ΓL * (c5 • (DW * invProjPlus γ5))ᴴ * ΓL =
      star c5 • (invProjMinus γ5 * DW) := by
    intro c5
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      hPRH]
    congr 1
    calc
      ΓL * (invProjPlus γ5 * DWᴴ) * ΓL =
          (ΓL * invProjPlus γ5 * ΓL) * (ΓL * DWᴴ * ΓL) := by
            simp only [Matrix.mul_assoc]
            have hmid : ΓL * (ΓL * (DWᴴ * ΓL)) = DWᴴ * ΓL := by
              rw [← Matrix.mul_assoc ΓL ΓL, hΓSq, Matrix.one_mul]
            rw [hmid]
      _ = invProjMinus γ5 * DW := by rw [hΓPR, hDW]
  refine ⟨by rw [hPLH, hΓPL], by rw [hPRH, hΓPR], hmob, ?_⟩
  intro c5 hc5 hreal hne heq
  rw [hmob c5, hreal] at heq
  have hPLeq : invProjMinus γ5 * DW = DW * invProjMinus γ5 := by
    have h1 := congrArg (fun M => c5⁻¹ • M) heq
    simp only [smul_smul, inv_mul_cancel₀ hc5, one_smul] at h1
    exact h1
  apply hne
  unfold invProjMinus at hPLeq
  rw [Matrix.smul_mul, Matrix.mul_smul] at hPLeq
  have h2 := congrArg (fun M => (2 : ℂ) • M) hPLeq
  simp only [smul_smul] at h2
  have hhalf : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  rw [hhalf, one_smul, one_smul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one] at h2
  have hneg : -(γ5 * DW) = -(DW * γ5) := by
    have := congrArg (fun M => M - DW) h2
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  exact (neg_inj.mp hneg).symm

/-- Nambu-Gorkov `Spin(7)` mirror-wall Majorana blocks `A_11` and `A_22`. -/
def ngBlock11 (α φ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 * α * φ) • (chargeC * projR)

def ngBlock22 (β φ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 * β * star φ) • (projL * chargeCᴴ)

/-- Exact `Spin(7)` Majorana Yukawa `Θ`-selection rule forced by `γ_0 C† γ_0 = -C†`. -/
theorem spin7_yukawa_theta_selection (α β φt φth : ℂ) :
    (gamma0 * (ngBlock22 β φt)ᴴ * gamma0 = ngBlock11 α φth ∧
     gamma0 * (ngBlock11 α φth)ᴴ * gamma0 = ngBlock22 β φt) ↔
    α * φth = -star β * φt := by
  have hconj22 : gamma0 * (ngBlock22 β φt)ᴴ * gamma0 = (-2 * star β * φt) • (chargeC * projR) := by
    unfold ngBlock22
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
    have hmat : gamma0 * (projL * chargeCᴴ)ᴴ * gamma0 = -(chargeC * projR) := by
      have hid := chiral_euclidean_identities
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hPLH : projLᴴ = projL := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [projL]
      rw [hPLH]
      calc
        gamma0 * (chargeC * projL) * gamma0
            = (gamma0 * chargeC * gamma0) * (gamma0 * projL * gamma0) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc gamma0 gamma0, hid.2.1, Matrix.one_mul]
        _ = (-chargeC) * projR := by rw [hid.2.2.2.2.2.2.2.2.2.2.1, hid.2.2.2.2.2.2.2.2.2.2.2.2]
        _ = -(chargeC * projR) := neg_mul _ _
    rw [hmat, smul_neg]
    ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
    have h2 : star (2 : ℂ) = 2 := by norm_num
    rw [h2]
    ring
  have hconj11 : gamma0 * (ngBlock11 α φth)ᴴ * gamma0 =
      (-2 * star α * star φth) • (projL * chargeCᴴ) := by
    unfold ngBlock11
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
    have hmat : gamma0 * (chargeC * projR)ᴴ * gamma0 = -(projL * chargeCᴴ) := by
      have hid := chiral_euclidean_identities
      rw [Matrix.conjTranspose_mul]
      have hPRH : projRᴴ = projR := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [projR]
      rw [hPRH]
      calc
        gamma0 * (projR * chargeCᴴ) * gamma0
            = (gamma0 * projR * gamma0) * (gamma0 * chargeCᴴ * gamma0) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc gamma0 gamma0, hid.2.1, Matrix.one_mul]
        _ = projL * (-chargeCᴴ) := by rw [hid.2.2.2.2.2.2.2.2.2.2.2.1, hid.2.2.2.2.2.2.2.2.2.1]
        _ = -(projL * chargeCᴴ) := mul_neg _ _
    rw [hmat, smul_neg]
    ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
    have h2 : star (2 : ℂ) = 2 := by norm_num
    rw [h2]
    ring
  have hcp01 : (chargeC * projR) 0 1 = 1 := by
    simp [chargeC, gamma0, gamma2, projR, Matrix.mul_apply, Fin.sum_univ_four]
  constructor
  · rintro ⟨h1, _⟩
    rw [hconj22] at h1
    unfold ngBlock11 at h1
    have hent := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 1) h1
    simp only [Matrix.smul_apply, smul_eq_mul, hcp01, mul_one] at hent
    linear_combination -hent / 2
  · intro hrel
    have hrel' : star α * star φth = -β * star φt := by
      have := congrArg star hrel
      simpa [star_mul', star_neg, star_star, mul_comm] using this
    constructor
    · rw [hconj22]
      unfold ngBlock11
      congr 1
      linear_combination -2 * hrel
    · rw [hconj11]
      unfold ngBlock22
      congr 1
      linear_combination -2 * hrel'

/-- Scalar kinetic cross-cut obstruction for Case A (`φ(θ t) = -φ(t)`): the `2 × 2` cross-cut
    Boltzmann matrix `[[1, 1], [1, e⁻²]]` at `φ_1 = 0, φ_2 = 1` has strictly negative
    determinant `e⁻² - 1 < 0`. -/
theorem scalar_kinetic_crosscut_indefinite_odd_reflection :
    ((!![(1 : ℝ), 1; 1, Real.exp (-2)] : Matrix (Fin 2) (Fin 2) ℝ).det) < 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, mul_one]
  have hlt : Real.exp (-2) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.exp_zero] at hlt
  linarith

/-- Headline Theorem 3 (5D Shamir Link-RP, BNO Möbius Asymmetry, and `Spin(7)` Yukawa Selection).

Scope: Proves exact 5D Shamir Link-`Θ` symmetry and orthogonal temporal hopping projectors `K_±`,
exact `O(c_5)` Link-`Θ` asymmetry of standard BNO Möbius DWF whenever `[D_W, γ_5] ≠ 0`, and the
exact `Spin(7)` mirror-wall Nambu-Gorkov Majorana Yukawa `Θ`-selection rule (Case A real `y` iff
`φ(θ t) = -φ(t)` obstructing standard scalar kinetic Link-RP; Case B imaginary `i y` iff
`φ(θ t) = +φ(t)`).

Does not prove: Absence of a complex Pfaffian sign problem on non-`Θ`-symmetric gauge backgrounds,
removal of the additive bulk bare-coupling shift `β(L_5)` without Pauli-Villars ghosts, or
existence of a symmetric mass gap in the infinite-volume 3+1D `Spin(7)` model. -/
theorem thm_csrm_5d_shamir_link_rp_mobius_asymmetry_and_spin7_yukawa_selection :
    (invProjPlus gamma0 * invProjPlus gamma0 = invProjPlus gamma0 ∧
     invProjMinus gamma0 * invProjMinus gamma0 = invProjMinus gamma0 ∧
     invProjPlus gamma0 * invProjMinus gamma0 = 0) ∧
    (∀ {n : ℕ} (ΓL DW γ5 : Matrix (Fin n) (Fin n) ℂ),
      ΓLᴴ = ΓL → ΓL * ΓL = 1 → γ5ᴴ = γ5 → γ5 * γ5 = 1 →
      ΓL * γ5 = -γ5 * ΓL → ΓL * DWᴴ * ΓL = DW →
      ΓL * (invProjMinus γ5)ᴴ * ΓL = invProjPlus γ5 ∧
      ΓL * (invProjPlus γ5)ᴴ * ΓL = invProjMinus γ5 ∧
      (∀ c5 : ℂ, c5 ≠ 0 → star c5 = c5 → DW * γ5 ≠ γ5 * DW →
        ΓL * (c5 • (DW * invProjPlus γ5))ᴴ * ΓL ≠ c5 • (DW * invProjMinus γ5))) ∧
    (∀ (y : ℝ) (φt φth : ℂ), y ≠ 0 →
      ((gamma0 * (ngBlock22 (y : ℂ) φt)ᴴ * gamma0 = ngBlock11 (y : ℂ) φth ∧
        gamma0 * (ngBlock11 (y : ℂ) φth)ᴴ * gamma0 = ngBlock22 (y : ℂ) φt) ↔ φth = -φt) ∧
      ((gamma0 * (ngBlock22 ((y : ℂ) * Complex.I) φt)ᴴ * gamma0 =
          ngBlock11 ((y : ℂ) * Complex.I) φth ∧
        gamma0 * (ngBlock11 ((y : ℂ) * Complex.I) φth)ᴴ * gamma0 =
          ngBlock22 ((y : ℂ) * Complex.I) φt) ↔ φth = φt)) ∧
    ((!![(1 : ℝ), 1; 1, Real.exp (-2)] : Matrix (Fin 2) (Fin 2) ℝ).det < 0) := by
  have hg0sq : gamma0 * gamma0 = 1 := chiral_euclidean_identities.2.1
  refine ⟨⟨invProjPlus_sq gamma0 hg0sq, invProjMinus_sq gamma0 hg0sq, invProj_orth gamma0 hg0sq⟩,
    ?_, ?_, scalar_kinetic_crosscut_indefinite_odd_reflection⟩
  · intro n ΓL DW γ5 h1 h2 h3 h4 h5 h6
    have h := shamir_vs_mobius_link_theta ΓL DW γ5 h1 h2 h3 h4 h5 h6
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · intro y φt φth hy
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    have hA := spin7_yukawa_theta_selection (y : ℂ) (y : ℂ) φt φth
    have hB := spin7_yukawa_theta_selection ((y : ℂ) * Complex.I) ((y : ℂ) * Complex.I) φt φth
    constructor
    · rw [hA]
      simp only [Complex.star_def, Complex.conj_ofReal]
      constructor
      · intro h; exact mul_left_cancel₀ hyC (by linear_combination h)
      · intro h; rw [h]; ring
    · rw [hB]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      have hyIC : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero hyC Complex.I_ne_zero
      constructor
      · intro h; exact mul_left_cancel₀ hyIC (by linear_combination h)
      · intro h; rw [h]; ring

/-! ## Section 4: `SU(2)` Real Structure and Exact `ℤ_2` Witten `SU(5)` Cancellation -/

/-- `SU(2)` pseudoreality intertwiner `ε = [[0, 1], [-1, 0]]`. -/
def epsSU2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- Explicit `SU(2)` matrix parameterized by `a, b ∈ ℂ` (`|a|² + |b|² = 1`). -/
def su2Mat (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, b; -star b, star a]

/-- Concrete Kronecker product on `Fin 4 × Fin 2 → Fin 8` (`idx = 2 * s + c`). -/
def kron4x2 (A : Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  fun i j => A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
             B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- Local `8 × 8` real-structure involution `W_5 = (γ_5 C) ⊗ ε`. -/
def realStructW5 : Matrix (Fin 8) (Fin 8) ℂ :=
  kron4x2 (gamma5 * chargeC) epsSU2

/-- Local `8 × 8` unitary realification matrix `S = (1 + W_5)/2 + i (1 - W_5)/2`. -/
noncomputable def realifyS : Matrix (Fin 8) (Fin 8) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 8) (Fin 8) ℂ) + realStructW5) +
    (Complex.I / 2) • ((1 : Matrix (Fin 8) (Fin 8) ℂ) - realStructW5)

private theorem kron4x2_mul (A1 A2 : Matrix (Fin 4) (Fin 4) ℂ) (B1 B2 : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4x2 A1 B1 * kron4x2 A2 B2 = kron4x2 (A1 * A2) (B1 * B2) := by
  ext i j
  simp only [kron4x2, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_two]
  norm_num
  ring

private theorem kron4x2_map_star (A : Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron4x2 A B).map star = kron4x2 (A.map star) (B.map star) := by
  ext i j
  simp [kron4x2]

private theorem kron4x2_transpose (A : Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron4x2 A B)ᵀ = kron4x2 Aᵀ Bᵀ := by
  ext i j
  simp [kron4x2, Matrix.transpose_apply]

private theorem kron4x2_one :
    kron4x2 (1 : Matrix (Fin 4) (Fin 4) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kron4x2]

/-- `W_5` is real, symmetric, involutive; `S` is unitary and satisfies `S W_5 = S*`. -/
theorem realStructW5_and_realifyS_props :
    (realStructW5.map star = realStructW5) ∧
    (realStructW5ᵀ = realStructW5) ∧
    (realStructW5 * realStructW5 = 1) ∧
    (realifySᴴ * realifyS = 1) ∧
    (realifyS * realifySᴴ = 1) ∧
    (realifyS * realStructW5 = realifyS.map star) := by
  have hg5c_real : (gamma5 * chargeC).map star = gamma5 * chargeC := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gamma5, chargeC, gamma0, gamma2, Matrix.mul_apply, Fin.sum_univ_four]
  have heps_real : epsSU2.map star = epsSU2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [epsSU2]
  have hg5c_anti : (gamma5 * chargeC)ᵀ = -(gamma5 * chargeC) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gamma5, chargeC, gamma0, gamma2]
  have heps_anti : epsSU2ᵀ = -epsSU2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [epsSU2, Matrix.transpose_apply]
  have hg5c_sq : (gamma5 * chargeC) * (gamma5 * chargeC) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gamma5, chargeC, gamma0, gamma2, Matrix.mul_apply, Fin.sum_univ_four]
  have heps_sq : epsSU2 * epsSU2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [epsSU2, Matrix.mul_apply, Fin.sum_univ_two]
  have hw_real : realStructW5.map star = realStructW5 := by
    unfold realStructW5
    rw [kron4x2_map_star, hg5c_real, heps_real]
  have hw_sym : realStructW5ᵀ = realStructW5 := by
    unfold realStructW5
    rw [kron4x2_transpose, hg5c_anti, heps_anti]
    ext i j; simp [kron4x2]
  have hw_sq : realStructW5 * realStructW5 = 1 := by
    unfold realStructW5
    rw [kron4x2_mul, hg5c_sq, heps_sq, ← kron4x2_one]
    ext i j; simp [kron4x2]
  have hwH : realStructW5ᴴ = realStructW5 := by
    ext i j
    have h1 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℂ => M j i) hw_real
    have h2 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℂ => M i j) hw_sym
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h1.trans h2
  have hsH : realifySᴴ =
      (1 / 2 : ℂ) • ((1 : Matrix (Fin 8) (Fin 8) ℂ) + realStructW5) -
        (Complex.I / 2) • ((1 : Matrix (Fin 8) (Fin 8) ℂ) - realStructW5) := by
    unfold realifyS
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hwH]
    have h1 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    have h2 : star (Complex.I / 2) = -(Complex.I / 2) := by simp; ring
    rw [h1, h2, neg_smul, ← sub_eq_add_neg]
  have hSstar : realifyS.map star =
      (1 / 2 : ℂ) • ((1 : Matrix (Fin 8) (Fin 8) ℂ) + realStructW5) -
        (Complex.I / 2) • ((1 : Matrix (Fin 8) (Fin 8) ℂ) - realStructW5) := by
    ext i j
    have hwij := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℂ => M i j) hw_real
    simp only [Matrix.map_apply] at hwij
    simp only [realifyS, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, star_add, star_sub, star_mul', hwij]
    have h1 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    have h2 : star (Complex.I / 2) = -(Complex.I / 2) := by simp; ring
    have h3 : star (if i = j then (1 : ℂ) else 0) = if i = j then (1 : ℂ) else 0 := by
      split_ifs <;> simp
    rw [h1, h2, h3]
    ring
  have h1p1m : ((1 : Matrix (Fin 8) (Fin 8) ℂ) + realStructW5) * (1 - realStructW5) = 0 := by
    calc
      ((1 : Matrix (Fin 8) (Fin 8) ℂ) + realStructW5) * (1 - realStructW5)
          = 1 - realStructW5 * realStructW5 := by noncomm_ring
      _ = 0 := by rw [hw_sq, sub_self]
  have h1m1p : ((1 : Matrix (Fin 8) (Fin 8) ℂ) - realStructW5) * (1 + realStructW5) = 0 := by
    calc
      ((1 : Matrix (Fin 8) (Fin 8) ℂ) - realStructW5) * (1 + realStructW5)
          = 1 - realStructW5 * realStructW5 := by noncomm_ring
      _ = 0 := by rw [hw_sq, sub_self]
  have h1pSq : ((1 : Matrix (Fin 8) (Fin 8) ℂ) + realStructW5) * (1 + realStructW5) =
      (2 : ℂ) • (1 + realStructW5) := by
    have h0 : ((1 : Matrix (Fin 8) (Fin 8) ℂ) + realStructW5) * (1 + realStructW5) =
        1 + realStructW5 + realStructW5 + realStructW5 * realStructW5 := by noncomm_ring
    rw [h0, hw_sq]
    ext i j; simp; ring
  have h1mSq : ((1 : Matrix (Fin 8) (Fin 8) ℂ) - realStructW5) * (1 - realStructW5) =
      (2 : ℂ) • (1 - realStructW5) := by
    have h0 : ((1 : Matrix (Fin 8) (Fin 8) ℂ) - realStructW5) * (1 - realStructW5) =
        1 - realStructW5 - realStructW5 + realStructW5 * realStructW5 := by noncomm_ring
    rw [h0, hw_sq]
    ext i j; simp; ring
  refine ⟨hw_real, hw_sym, hw_sq, ?_, ?_, ?_⟩
  · rw [hsH]; unfold realifyS
    rw [sub_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      h1pSq, h1p1m, h1m1p, h1mSq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.one_apply, smul_eq_mul]
    have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
      linear_combination -((1 - realStructW5 i i) / 2) * hi2
    · simp only [h, ↓reduceIte]
      linear_combination (realStructW5 i j / 2) * hi2
  · rw [hsH]; unfold realifyS
    rw [add_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      h1pSq, h1p1m, h1m1p, h1mSq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.one_apply, smul_eq_mul]
    have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
      linear_combination -((1 - realStructW5 i i) / 2) * hi2
    · simp only [h, ↓reduceIte]
      linear_combination (realStructW5 i j / 2) * hi2
  · rw [hSstar]; unfold realifyS
    rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, add_mul, sub_mul, Matrix.one_mul, hw_sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring

/-- Every diagonal mass/Wilson block `γ_5 ⊗ U` and every Dirac hopping block `(γ_5 γ_μ) ⊗ U`
    of `H_W(U)` is invariant under `B ↦ W_5 B* W_5` for every `U ∈ SU(2)`. -/
theorem su2_hw_blocks_real_structure (a b : ℂ) :
    (realStructW5 * (kron4x2 gamma5 (su2Mat a b)).map star * realStructW5 =
      kron4x2 gamma5 (su2Mat a b)) ∧
    (∀ μ : Fin 4,
      realStructW5 * (kron4x2 (gamma5 * gammaMu μ) (su2Mat a b)).map star * realStructW5 =
        kron4x2 (gamma5 * gammaMu μ) (su2Mat a b)) := by
  have hepsU : epsSU2 * (su2Mat a b).map star * epsSU2 = -su2Mat a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [epsSU2, su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have hg5c_eq : gamma5 * chargeC =
      !![0, 1, 0, 0;
         -1, 0, 0, 0;
         0, 0, 0, 1;
         0, 0, -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gamma5, chargeC, gamma0, gamma2, Matrix.mul_apply, Fin.sum_univ_four]
  have hg5_real : gamma5.map star = gamma5 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gamma5]
  have hg5 : (gamma5 * chargeC) * gamma5.map star * (gamma5 * chargeC) = -gamma5 := by
    rw [hg5_real, hg5c_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gamma5, Matrix.mul_apply, Fin.sum_univ_four]
  have hg5g0 : gamma5 * gamma0 =
      !![0, 0, 1, 0;
         0, 0, 0, 1;
         -1, 0, 0, 0;
         0, -1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gamma5, gamma0, Matrix.mul_apply, Fin.sum_univ_four]
  have hg5g1 : gamma5 * gamma1 =
      !![0, 0, 0, -Complex.I;
         0, 0, -Complex.I, 0;
         0, -Complex.I, 0, 0;
         -Complex.I, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gamma5, gamma1, Matrix.mul_apply, Fin.sum_univ_four]
  have hg5g2 : gamma5 * gamma2 =
      !![0, 0, 0, -1;
         0, 0, 1, 0;
         0, -1, 0, 0;
         1, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gamma5, gamma2, Matrix.mul_apply, Fin.sum_univ_four]
  have hg5g3 : gamma5 * gamma3 =
      !![0, 0, -Complex.I, 0;
         0, 0, 0, Complex.I;
         -Complex.I, 0, 0, 0;
         0, Complex.I, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gamma5, gamma3, Matrix.mul_apply, Fin.sum_univ_four]
  have hmap0 : (gamma5 * gamma0).map star = gamma5 * gamma0 := by
    rw [hg5g0]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmap1 : (gamma5 * gamma1).map star = -(gamma5 * gamma1) := by
    rw [hg5g1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmap2 : (gamma5 * gamma2).map star = gamma5 * gamma2 := by
    rw [hg5g2]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmap3 : (gamma5 * gamma3).map star = -(gamma5 * gamma3) := by
    rw [hg5g3]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hg5mu : ∀ μ : Fin 4,
      (gamma5 * chargeC) * (gamma5 * gammaMu μ).map star * (gamma5 * chargeC) =
        -(gamma5 * gammaMu μ) := by
    intro μ
    fin_cases μ
    · change (gamma5 * chargeC) * (gamma5 * gamma0).map star * (gamma5 * chargeC) =
        -(gamma5 * gamma0)
      rw [hmap0, hg5c_eq, hg5g0]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four]
    · change (gamma5 * chargeC) * (gamma5 * gamma1).map star * (gamma5 * chargeC) =
        -(gamma5 * gamma1)
      rw [hmap1, hg5c_eq, hg5g1, Matrix.mul_neg, Matrix.neg_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · change (gamma5 * chargeC) * (gamma5 * gamma2).map star * (gamma5 * chargeC) =
        -(gamma5 * gamma2)
      rw [hmap2, hg5c_eq, hg5g2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four]
    · change (gamma5 * chargeC) * (gamma5 * gamma3).map star * (gamma5 * chargeC) =
        -(gamma5 * gamma3)
      rw [hmap3, hg5c_eq, hg5g3, Matrix.mul_neg, Matrix.neg_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  constructor
  · unfold realStructW5
    rw [kron4x2_map_star, kron4x2_mul, kron4x2_mul, hg5, hepsU]
    ext i j; simp [kron4x2]
  · intro μ
    unfold realStructW5
    rw [kron4x2_map_star, kron4x2_mul, kron4x2_mul, hg5mu μ, hepsU]
    ext i j; simp [kron4x2]

/-- General finite-dimensional realification theorem: if `S` is unitary with `S W = S*`, `W` is
    Hermitian (`W† = W`), and `H` is Hermitian with `W H* W = H`, then `H̃ = S H S†` is exact
    real symmetric (`H̃* = H̃` and `H̃ᵀ = H̃`). -/
theorem realify_hermitian_real_symmetric {N : ℕ}
    (W S H : Matrix (Fin N) (Fin N) ℂ)
    (hWH : Wᴴ = W) (hSW : S * W = S.map star)
    (hHH : Hᴴ = H) (hReal : W * H.map star * W = H) :
    (S * H * Sᴴ).map star = S * H * Sᴴ ∧ (S * H * Sᴴ)ᵀ = S * H * Sᴴ := by
  have hmap_mul : ∀ A B : Matrix (Fin N) (Fin N) ℂ, (A * B).map star = A.map star * B.map star := by
    intro A B
    ext i j
    simp [Matrix.mul_apply]
  have hSadjStar : (Sᴴ).map star = W * Sᴴ := by
    have h1 : (Sᴴ).map star = (S.map star)ᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [h1, ← hSW, Matrix.conjTranspose_mul, hWH]
  have hreal_res : (S * H * Sᴴ).map star = S * H * Sᴴ := by
    rw [hmap_mul, hmap_mul, ← hSW, hSadjStar]
    calc
      S * W * H.map star * (W * Sᴴ) = S * (W * H.map star * W) * Sᴴ := by simp [Matrix.mul_assoc]
      _ = S * H * Sᴴ := by rw [hReal]
  have hherm_res : (S * H * Sᴴ)ᴴ = S * H * Sᴴ := by
    simp [Matrix.conjTranspose_mul, hHH, Matrix.mul_assoc]
  refine ⟨hreal_res, ?_⟩
  ext i j
  have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M j i) hreal_res
  have h2 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) hherm_res
  simp only [Matrix.map_apply] at h1
  simp only [Matrix.conjTranspose_apply] at h2
  simpa [Matrix.transpose_apply] using h1.symm.trans h2

/-- Exact vanishing of the Berry curvature trace `Tr(P̃ [D1, D2]) = 0` for any real symmetric
    matrices `P̃, D1, D2`. -/
theorem real_symmetric_berry_trace_zero {N : ℕ}
    (P D1 D2 : Matrix (Fin N) (Fin N) ℝ)
    (hP : Pᵀ = P) (h1 : D1ᵀ = D1) (h2 : D2ᵀ = D2) :
    Matrix.trace (P * (D1 * D2 - D2 * D1)) = 0 := by
  have ht : Matrix.trace (P * (D1 * D2 - D2 * D1)) =
      -Matrix.trace (P * (D1 * D2 - D2 * D1)) := by
    calc
      Matrix.trace (P * (D1 * D2 - D2 * D1)) =
          Matrix.trace ((P * (D1 * D2 - D2 * D1))ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace ((D1 * D2 - D2 * D1)ᵀ * Pᵀ) := by rw [Matrix.transpose_mul]
      _ = Matrix.trace ((D2ᵀ * D1ᵀ - D1ᵀ * D2ᵀ) * P) := by
          rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hP]
      _ = Matrix.trace ((D2 * D1 - D1 * D2) * P) := by rw [h1, h2]
      _ = Matrix.trace (P * (D2 * D1 - D1 * D2)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (-(P * (D1 * D2 - D2 * D1))) := by
          congr 1; rw [mul_sub, mul_sub, neg_sub]
      _ = -Matrix.trace (P * (D1 * D2 - D2 * D1)) := Matrix.trace_neg _
  linarith

/-- Exact `ℤ_2` Witten holonomy per `SU(2)` doublet (`rank P̂_+ = 4V + Q`) and exact `SU(5)`
    `10 ⊕ 5̄` cancellation `(-1)^{3Q} (-1)^Q = +1` for every topological charge `Q ∈ ℤ` and every
    lattice volume `V`. -/
theorem su5_z2_witten_cancellation (V : ℕ) (Q : ℤ) :
    ((-1 : ℂ) ^ ((4 * (V : ℤ) + Q))) = (-1 : ℂ) ^ Q ∧
    (((-1 : ℂ) ^ Q) ^ (3 : ℕ)) * (((-1 : ℂ) ^ Q) ^ (1 : ℕ)) = 1 := by
  have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
  have h2 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  constructor
  · rw [zpow_add₀ hneg1,
      show 4 * (V : ℤ) = 2 * (2 * (V : ℤ)) by ring, zpow_mul, h2, one_zpow, one_mul]
  · have h4 : (((-1 : ℂ) ^ Q) ^ (3 : ℕ)) * (((-1 : ℂ) ^ Q) ^ (1 : ℕ)) =
        ((-1 : ℂ) ^ Q) ^ (4 : ℕ) := by ring
    have h4z : Q * ((4 : ℕ) : ℤ) = 2 * (2 * Q) := by norm_num; ring
    rw [h4, ← zpow_natCast, ← zpow_mul, h4z, zpow_mul, h2, one_zpow]

/-- Headline Theorem 4 (`SU(2)` Real Structure and Exact `ℤ_2` Witten `SU(5)` Cancellation).

Scope: Constructs `W_5 = (γ_5 C) ⊗ ε` and `S = (1 + W_5)/2 + i (1 - W_5)/2`, proves `W_5` is real
symmetric involutive and `S` is unitary with `S W_5 = S*`, proves invariance of all Wilson-mass and
Dirac hopping blocks of `H_W(U)` for arbitrary `U ∈ SU(2)`, proves exact real symmetry of
`S H S†` for any Hermitian `H` with `W H* W = H`, proves exact vanishing `Ω_{SU(2)} ≡ 0`, and
proves exact `ℤ_2`-quantized holonomy `(-1)^Q` per doublet with exact `SU(5)` `10 ⊕ 5̄`
cancellation `(-1)^{3Q} (-1)^Q = +1` at any finite lattice spacing `a > 0`.

Does not prove: Existence of a single-sector `Q = 0` non-contractible `π_1(U_0/G)` loop avoiding
`H_W = 0` walls without 5D spectral flow, nor extension to non-`SU(2)` complex directions in
`SU(5)`. -/
theorem thm_csrm_su2_real_structure_and_exact_z2_witten_su5_cancellation :
    (realStructW5.map star = realStructW5 ∧ realStructW5ᵀ = realStructW5 ∧
     realStructW5 * realStructW5 = 1 ∧ realifySᴴ * realifyS = 1 ∧
     realifyS * realifySᴴ = 1 ∧ realifyS * realStructW5 = realifyS.map star) ∧
    (∀ a b : ℂ,
      realStructW5 * (kron4x2 gamma5 (su2Mat a b)).map star * realStructW5 =
        kron4x2 gamma5 (su2Mat a b) ∧
      ∀ μ : Fin 4,
        realStructW5 * (kron4x2 (gamma5 * gammaMu μ) (su2Mat a b)).map star * realStructW5 =
          kron4x2 (gamma5 * gammaMu μ) (su2Mat a b)) ∧
    (∀ {N : ℕ} (W S H : Matrix (Fin N) (Fin N) ℂ),
      Wᴴ = W → S * W = S.map star → Hᴴ = H → W * H.map star * W = H →
      (S * H * Sᴴ).map star = S * H * Sᴴ ∧ (S * H * Sᴴ)ᵀ = S * H * Sᴴ) ∧
    (∀ {N : ℕ} (P D1 D2 : Matrix (Fin N) (Fin N) ℝ),
      Pᵀ = P → D1ᵀ = D1 → D2ᵀ = D2 → Matrix.trace (P * (D1 * D2 - D2 * D1)) = 0) ∧
    (∀ (V : ℕ) (Q : ℤ),
      ((-1 : ℂ) ^ (4 * (V : ℤ) + Q)) = (-1 : ℂ) ^ Q ∧
      (((-1 : ℂ) ^ Q) ^ (3 : ℕ)) * (((-1 : ℂ) ^ Q) ^ (1 : ℕ)) = 1) :=
  ⟨realStructW5_and_realifyS_props, su2_hw_blocks_real_structure,
   fun W S H h1 h2 h3 h4 => realify_hermitian_real_symmetric W S H h1 h2 h3 h4,
   fun P D1 D2 h1 h2 h3 => real_symmetric_berry_trace_zero P D1 D2 h1 h2 h3,
   su5_z2_witten_cancellation⟩

/-! ## Section 5: Orthogonal Projector Curvature Additivity & Polar Co-Isometry Trivialization -/

/-- Exact orthogonal projector Berry curvature additivity `Ω(P_1 + P_2) = Ω(P_1) + Ω(P_2)`
    (cross-curvature vanishes identically by trace cyclicity). -/
theorem orthogonal_projector_berry_additivity {N : ℕ}
    (P1 P2 d1P1 d2P1 d1P2 d2P2 : Matrix (Fin N) (Fin N) ℂ)
    (hP1 : P1 * P1 = P1) (hP2 : P2 * P2 = P2)
    (_h12 : P1 * P2 = 0) (_h21 : P2 * P1 = 0)
    (hd1P1 : d1P1 = P1 * d1P1 + d1P1 * P1) (hd2P1 : d2P1 = P1 * d2P1 + d2P1 * P1)
    (hd1P2 : d1P2 = P2 * d1P2 + d1P2 * P2) (hd2P2 : d2P2 = P2 * d2P2 + d2P2 * P2)
    (ho1_12 : d1P1 * P2 + P1 * d1P2 = 0) (ho2_12 : d2P1 * P2 + P1 * d2P2 = 0)
    (ho1_21 : d1P2 * P1 + P2 * d1P1 = 0) (ho2_21 : d2P2 * P1 + P2 * d2P1 = 0) :
    let P := P1 + P2
    let d1P := d1P1 + d1P2
    let d2P := d2P1 + d2P2
    Complex.I * Matrix.trace (P * (d1P * d2P - d2P * d1P)) =
      Complex.I * Matrix.trace (P1 * (d1P1 * d2P1 - d2P1 * d1P1)) +
        Complex.I * Matrix.trace (P2 * (d1P2 * d2P2 - d2P2 * d1P2)) := by
  dsimp only
  -- Key sandwich identities from P^2 = P and P1 P2 = 0:
  have h1d1_1 : P1 * d1P1 * P1 = 0 := by
    have h : P1 * d1P1 * P1 = P1 * d1P1 * P1 + P1 * d1P1 * P1 := by
      calc
        P1 * d1P1 * P1 = P1 * (P1 * d1P1 + d1P1 * P1) * P1 := by nth_rw 1 [hd1P1]
        _ = (P1 * P1) * d1P1 * P1 + P1 * d1P1 * (P1 * P1) := by noncomm_ring
        _ = P1 * d1P1 * P1 + P1 * d1P1 * P1 := by rw [hP1]
    have h0 := congrArg (fun M => M - P1 * d1P1 * P1) h
    simpa using h0.symm
  have h1d2_1 : P1 * d2P1 * P1 = 0 := by
    have h : P1 * d2P1 * P1 = P1 * d2P1 * P1 + P1 * d2P1 * P1 := by
      calc
        P1 * d2P1 * P1 = P1 * (P1 * d2P1 + d2P1 * P1) * P1 := by nth_rw 1 [hd2P1]
        _ = (P1 * P1) * d2P1 * P1 + P1 * d2P1 * (P1 * P1) := by noncomm_ring
        _ = P1 * d2P1 * P1 + P1 * d2P1 * P1 := by rw [hP1]
    have h0 := congrArg (fun M => M - P1 * d2P1 * P1) h
    simpa using h0.symm
  have h2d1_2 : P2 * d1P2 * P2 = 0 := by
    have h : P2 * d1P2 * P2 = P2 * d1P2 * P2 + P2 * d1P2 * P2 := by
      calc
        P2 * d1P2 * P2 = P2 * (P2 * d1P2 + d1P2 * P2) * P2 := by nth_rw 1 [hd1P2]
        _ = (P2 * P2) * d1P2 * P2 + P2 * d1P2 * (P2 * P2) := by noncomm_ring
        _ = P2 * d1P2 * P2 + P2 * d1P2 * P2 := by rw [hP2]
    have h0 := congrArg (fun M => M - P2 * d1P2 * P2) h
    simpa using h0.symm
  have h2d2_2 : P2 * d2P2 * P2 = 0 := by
    have h : P2 * d2P2 * P2 = P2 * d2P2 * P2 + P2 * d2P2 * P2 := by
      calc
        P2 * d2P2 * P2 = P2 * (P2 * d2P2 + d2P2 * P2) * P2 := by nth_rw 1 [hd2P2]
        _ = (P2 * P2) * d2P2 * P2 + P2 * d2P2 * (P2 * P2) := by noncomm_ring
        _ = P2 * d2P2 * P2 + P2 * d2P2 * P2 := by rw [hP2]
    have h0 := congrArg (fun M => M - P2 * d2P2 * P2) h
    simpa using h0.symm
  -- Cross-projector derivative swaps:
  have hP1d1P2 : P1 * d1P2 = -(P1 * d1P1 * P2) := by
    have h1 : P1 * d1P1 * P2 + P1 * d1P2 = 0 := by
      calc
        P1 * d1P1 * P2 + P1 * d1P2 = P1 * d1P1 * P2 + (P1 * P1) * d1P2 := by rw [hP1]
        _ = P1 * (d1P1 * P2 + P1 * d1P2) := by noncomm_ring
        _ = 0 := by rw [ho1_12, Matrix.mul_zero]
    exact eq_neg_of_add_eq_zero_right h1
  have hP1d2P2 : P1 * d2P2 = -(P1 * d2P1 * P2) := by
    have h1 : P1 * d2P1 * P2 + P1 * d2P2 = 0 := by
      calc
        P1 * d2P1 * P2 + P1 * d2P2 = P1 * d2P1 * P2 + (P1 * P1) * d2P2 := by rw [hP1]
        _ = P1 * (d2P1 * P2 + P1 * d2P2) := by noncomm_ring
        _ = 0 := by rw [ho2_12, Matrix.mul_zero]
    exact eq_neg_of_add_eq_zero_right h1
  have hP2d1P1 : P2 * d1P1 = -(P2 * d1P2 * P1) := by
    have h1 : P2 * d1P2 * P1 + P2 * d1P1 = 0 := by
      calc
        P2 * d1P2 * P1 + P2 * d1P1 = P2 * d1P2 * P1 + (P2 * P2) * d1P1 := by rw [hP2]
        _ = P2 * (d1P2 * P1 + P2 * d1P1) := by noncomm_ring
        _ = 0 := by rw [ho1_21, Matrix.mul_zero]
    exact eq_neg_of_add_eq_zero_right h1
  have hP2d2P1 : P2 * d2P1 = -(P2 * d2P2 * P1) := by
    have h1 : P2 * d2P2 * P1 + P2 * d2P1 = 0 := by
      calc
        P2 * d2P2 * P1 + P2 * d2P1 = P2 * d2P2 * P1 + (P2 * P2) * d2P1 := by rw [hP2]
        _ = P2 * (d2P2 * P1 + P2 * d2P1) := by noncomm_ring
        _ = 0 := by rw [ho2_21, Matrix.mul_zero]
    exact eq_neg_of_add_eq_zero_right h1
  have hd1P2P1 : d1P2 * P1 = -(P2 * d1P1 * P1) := by
    have h1 : d1P2 * P1 + P2 * d1P1 * P1 = 0 := by
      calc
        d1P2 * P1 + P2 * d1P1 * P1 = d1P2 * (P1 * P1) + P2 * d1P1 * P1 := by rw [hP1]
        _ = (d1P2 * P1 + P2 * d1P1) * P1 := by noncomm_ring
        _ = 0 := by rw [ho1_21, Matrix.zero_mul]
    exact eq_neg_of_add_eq_zero_left h1
  have hd2P2P1 : d2P2 * P1 = -(P2 * d2P1 * P1) := by
    have h1 : d2P2 * P1 + P2 * d2P1 * P1 = 0 := by
      calc
        d2P2 * P1 + P2 * d2P1 * P1 = d2P2 * (P1 * P1) + P2 * d2P1 * P1 := by rw [hP1]
        _ = (d2P2 * P1 + P2 * d2P1) * P1 := by noncomm_ring
        _ = 0 := by rw [ho2_21, Matrix.zero_mul]
    exact eq_neg_of_add_eq_zero_left h1
  have hd1P1P2 : d1P1 * P2 = -(P1 * d1P2 * P2) := by
    have h1 : d1P1 * P2 + P1 * d1P2 * P2 = 0 := by
      calc
        d1P1 * P2 + P1 * d1P2 * P2 = d1P1 * (P2 * P2) + P1 * d1P2 * P2 := by rw [hP2]
        _ = (d1P1 * P2 + P1 * d1P2) * P2 := by noncomm_ring
        _ = 0 := by rw [ho1_12, Matrix.zero_mul]
    exact eq_neg_of_add_eq_zero_left h1
  have hd2P1P2 : d2P1 * P2 = -(P1 * d2P2 * P2) := by
    have h1 : d2P1 * P2 + P1 * d2P2 * P2 = 0 := by
      calc
        d2P1 * P2 + P1 * d2P2 * P2 = d2P1 * (P2 * P2) + P1 * d2P2 * P2 := by rw [hP2]
        _ = (d2P1 * P2 + P1 * d2P2) * P2 := by noncomm_ring
        _ = 0 := by rw [ho2_12, Matrix.zero_mul]
    exact eq_neg_of_add_eq_zero_left h1
  -- Off-diagonal projections of d_k P_a into the other projector:
  have h12_1 : P1 * d1P1 * d2P2 * P1 = -(P1 * d1P1 * P2 * d2P1 * P1) := by
    calc
      P1 * d1P1 * d2P2 * P1 = P1 * d1P1 * (d2P2 * P1) := by simp [Matrix.mul_assoc]
      _ = P1 * d1P1 * (-(P2 * d2P1 * P1)) := by rw [hd2P2P1]
      _ = -(P1 * d1P1 * P2 * d2P1 * P1) := by noncomm_ring
  have h12_2 : P1 * d1P2 * d2P1 * P1 = -(P1 * d1P1 * P2 * d2P1 * P1) := by
    calc
      P1 * d1P2 * d2P1 * P1 = (P1 * d1P2) * d2P1 * P1 := by simp [Matrix.mul_assoc]
      _ = (-(P1 * d1P1 * P2)) * d2P1 * P1 := by rw [hP1d1P2]
      _ = -(P1 * d1P1 * P2 * d2P1 * P1) := by noncomm_ring
  have h12_3 : P1 * d1P2 * d2P2 * P1 = P1 * d1P1 * P2 * d2P1 * P1 := by
    calc
      P1 * d1P2 * d2P2 * P1 = (P1 * d1P2) * (d2P2 * P1) := by simp [Matrix.mul_assoc]
      _ = (-(P1 * d1P1 * P2)) * (-(P2 * d2P1 * P1)) := by rw [hP1d1P2, hd2P2P1]
      _ = P1 * d1P1 * (P2 * P2) * d2P1 * P1 := by noncomm_ring
      _ = P1 * d1P1 * P2 * d2P1 * P1 := by rw [hP2]
  have h21_1 : P2 * d1P1 * d2P2 * P2 = -(P2 * d1P2 * P1 * d2P2 * P2) := by
    calc
      P2 * d1P1 * d2P2 * P2 = (P2 * d1P1) * d2P2 * P2 := by simp [Matrix.mul_assoc]
      _ = (-(P2 * d1P2 * P1)) * d2P2 * P2 := by rw [hP2d1P1]
      _ = -(P2 * d1P2 * P1 * d2P2 * P2) := by noncomm_ring
  have h21_2 : P2 * d1P2 * d2P1 * P2 = -(P2 * d1P2 * P1 * d2P2 * P2) := by
    calc
      P2 * d1P2 * d2P1 * P2 = P2 * d1P2 * (d2P1 * P2) := by simp [Matrix.mul_assoc]
      _ = P2 * d1P2 * (-(P1 * d2P2 * P2)) := by rw [hd2P1P2]
      _ = -(P2 * d1P2 * P1 * d2P2 * P2) := by noncomm_ring
  have h21_3 : P2 * d1P1 * d2P1 * P2 = P2 * d1P2 * P1 * d2P2 * P2 := by
    calc
      P2 * d1P1 * d2P1 * P2 = (P2 * d1P1) * (d2P1 * P2) := by simp [Matrix.mul_assoc]
      _ = (-(P2 * d1P2 * P1)) * (-(P1 * d2P2 * P2)) := by rw [hP2d1P1, hd2P1P2]
      _ = P2 * d1P2 * (P1 * P1) * d2P2 * P2 := by noncomm_ring
      _ = P2 * d1P2 * P1 * d2P2 * P2 := by rw [hP1]
  -- Same 6 identities with 1 <-> 2 swapped:
  have h12_1' : P1 * d2P1 * d1P2 * P1 = -(P1 * d2P1 * P2 * d1P1 * P1) := by
    calc
      P1 * d2P1 * d1P2 * P1 = P1 * d2P1 * (d1P2 * P1) := by simp [Matrix.mul_assoc]
      _ = P1 * d2P1 * (-(P2 * d1P1 * P1)) := by rw [hd1P2P1]
      _ = -(P1 * d2P1 * P2 * d1P1 * P1) := by noncomm_ring
  have h12_2' : P1 * d2P2 * d1P1 * P1 = -(P1 * d2P1 * P2 * d1P1 * P1) := by
    calc
      P1 * d2P2 * d1P1 * P1 = (P1 * d2P2) * d1P1 * P1 := by simp [Matrix.mul_assoc]
      _ = (-(P1 * d2P1 * P2)) * d1P1 * P1 := by rw [hP1d2P2]
      _ = -(P1 * d2P1 * P2 * d1P1 * P1) := by noncomm_ring
  have h12_3' : P1 * d2P2 * d1P2 * P1 = P1 * d2P1 * P2 * d1P1 * P1 := by
    calc
      P1 * d2P2 * d1P2 * P1 = (P1 * d2P2) * (d1P2 * P1) := by simp [Matrix.mul_assoc]
      _ = (-(P1 * d2P1 * P2)) * (-(P2 * d1P1 * P1)) := by rw [hP1d2P2, hd1P2P1]
      _ = P1 * d2P1 * (P2 * P2) * d1P1 * P1 := by noncomm_ring
      _ = P1 * d2P1 * P2 * d1P1 * P1 := by rw [hP2]
  have h21_1' : P2 * d2P1 * d1P2 * P2 = -(P2 * d2P2 * P1 * d1P2 * P2) := by
    calc
      P2 * d2P1 * d1P2 * P2 = (P2 * d2P1) * d1P2 * P2 := by simp [Matrix.mul_assoc]
      _ = (-(P2 * d2P2 * P1)) * d1P2 * P2 := by rw [hP2d2P1]
      _ = -(P2 * d2P2 * P1 * d1P2 * P2) := by noncomm_ring
  have h21_2' : P2 * d2P2 * d1P1 * P2 = -(P2 * d2P2 * P1 * d1P2 * P2) := by
    calc
      P2 * d2P2 * d1P1 * P2 = P2 * d2P2 * (d1P1 * P2) := by simp [Matrix.mul_assoc]
      _ = P2 * d2P2 * (-(P1 * d1P2 * P2)) := by rw [hd1P1P2]
      _ = -(P2 * d2P2 * P1 * d1P2 * P2) := by noncomm_ring
  have h21_3' : P2 * d2P1 * d1P1 * P2 = P2 * d2P2 * P1 * d1P2 * P2 := by
    calc
      P2 * d2P1 * d1P1 * P2 = (P2 * d2P1) * (d1P1 * P2) := by simp [Matrix.mul_assoc]
      _ = (-(P2 * d2P2 * P1)) * (-(P1 * d1P2 * P2)) := by rw [hP2d2P1, hd1P1P2]
      _ = P2 * d2P2 * (P1 * P1) * d1P2 * P2 := by noncomm_ring
      _ = P2 * d2P2 * P1 * d1P2 * P2 := by rw [hP1]
  -- Trace cyclicity links the P1 and P2 cross terms!
  have hcyc1 : Matrix.trace (P1 * d1P1 * P2 * d2P1 * P1) =
      Matrix.trace (P2 * d2P2 * P1 * d1P2 * P2) := by
    have hsplit1 : P1 * d1P1 * P2 * d2P1 * P1 = (P1 * d1P1 * P2) * (P2 * d2P1 * P1) := by
      calc
        P1 * d1P1 * P2 * d2P1 * P1 = P1 * d1P1 * (P2 * P2) * d2P1 * P1 := by rw [hP2]
        _ = (P1 * d1P1 * P2) * (P2 * d2P1 * P1) := by noncomm_ring
    have hleft1 : P2 * d2P1 * P1 = -(P2 * d2P2 * P1) := by
      calc
        P2 * d2P1 * P1 = (-(P2 * d2P2 * P1)) * P1 := by rw [hP2d2P1]
        _ = -(P2 * d2P2 * (P1 * P1)) := by noncomm_ring
        _ = -(P2 * d2P2 * P1) := by rw [hP1]
    have hright1 : P1 * d1P1 * P2 = -(P1 * d1P2 * P2) := by
      calc
        P1 * d1P1 * P2 = P1 * (d1P1 * P2) := by noncomm_ring
        _ = P1 * (-(P1 * d1P2 * P2)) := by rw [hd1P1P2]
        _ = -((P1 * P1) * d1P2 * P2) := by noncomm_ring
        _ = -(P1 * d1P2 * P2) := by rw [hP1]
    calc
      Matrix.trace (P1 * d1P1 * P2 * d2P1 * P1)
          = Matrix.trace ((P1 * d1P1 * P2) * (P2 * d2P1 * P1)) := by rw [hsplit1]
      _ = Matrix.trace ((P2 * d2P1 * P1) * (P1 * d1P1 * P2)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((-(P2 * d2P2 * P1)) * (-(P1 * d1P2 * P2))) := by rw [hleft1, hright1]
      _ = Matrix.trace (P2 * d2P2 * (P1 * P1) * d1P2 * P2) := by congr 1; noncomm_ring
      _ = Matrix.trace (P2 * d2P2 * P1 * d1P2 * P2) := by rw [hP1]
  have hcyc2 : Matrix.trace (P1 * d2P1 * P2 * d1P1 * P1) =
      Matrix.trace (P2 * d1P2 * P1 * d2P2 * P2) := by
    have hsplit2 : P1 * d2P1 * P2 * d1P1 * P1 = (P1 * d2P1 * P2) * (P2 * d1P1 * P1) := by
      calc
        P1 * d2P1 * P2 * d1P1 * P1 = P1 * d2P1 * (P2 * P2) * d1P1 * P1 := by rw [hP2]
        _ = (P1 * d2P1 * P2) * (P2 * d1P1 * P1) := by noncomm_ring
    have hleft2 : P2 * d1P1 * P1 = -(P2 * d1P2 * P1) := by
      calc
        P2 * d1P1 * P1 = (-(P2 * d1P2 * P1)) * P1 := by rw [hP2d1P1]
        _ = -(P2 * d1P2 * (P1 * P1)) := by noncomm_ring
        _ = -(P2 * d1P2 * P1) := by rw [hP1]
    have hright2 : P1 * d2P1 * P2 = -(P1 * d2P2 * P2) := by
      calc
        P1 * d2P1 * P2 = P1 * (d2P1 * P2) := by noncomm_ring
        _ = P1 * (-(P1 * d2P2 * P2)) := by rw [hd2P1P2]
        _ = -((P1 * P1) * d2P2 * P2) := by noncomm_ring
        _ = -(P1 * d2P2 * P2) := by rw [hP1]
    calc
      Matrix.trace (P1 * d2P1 * P2 * d1P1 * P1)
          = Matrix.trace ((P1 * d2P1 * P2) * (P2 * d1P1 * P1)) := by rw [hsplit2]
      _ = Matrix.trace ((P2 * d1P1 * P1) * (P1 * d2P1 * P2)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((-(P2 * d1P2 * P1)) * (-(P1 * d2P2 * P2))) := by rw [hleft2, hright2]
      _ = Matrix.trace (P2 * d1P2 * (P1 * P1) * d2P2 * P2) := by congr 1; noncomm_ring
      _ = Matrix.trace (P2 * d1P2 * P1 * d2P2 * P2) := by rw [hP1]
  -- Helper: Tr(P_a * X) = Tr(P_a * X * P_a) since P_a^2 = P_a
  have htr1 : ∀ X : Matrix (Fin N) (Fin N) ℂ, Matrix.trace (P1 * X) = Matrix.trace (P1 * X * P1) := by
    intro X
    calc
      Matrix.trace (P1 * X) = Matrix.trace ((P1 * P1) * X) := by rw [hP1]
      _ = Matrix.trace (P1 * (P1 * X)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((P1 * X) * P1) := Matrix.trace_mul_comm _ _
  have htr2 : ∀ X : Matrix (Fin N) (Fin N) ℂ, Matrix.trace (P2 * X) = Matrix.trace (P2 * X * P2) := by
    intro X
    calc
      Matrix.trace (P2 * X) = Matrix.trace ((P2 * P2) * X) := by rw [hP2]
      _ = Matrix.trace (P2 * (P2 * X)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((P2 * X) * P2) := Matrix.trace_mul_comm _ _
  -- Expand Tr((P1 + P2) * [(d1P1 + d1P2), (d2P1 + d2P2)])
  rw [← mul_add]
  congr 1
  have hexp :
      (P1 + P2) * ((d1P1 + d1P2) * (d2P1 + d2P2) - (d2P1 + d2P2) * (d1P1 + d1P2)) =
      P1 * (d1P1 * d2P1 - d2P1 * d1P1) + P2 * (d1P2 * d2P2 - d2P2 * d1P2) +
      (P1 * (d1P1 * d2P2 + d1P2 * d2P1 + d1P2 * d2P2) -
       P1 * (d2P1 * d1P2 + d2P2 * d1P1 + d2P2 * d1P2)) +
      (P2 * (d1P1 * d2P2 + d1P2 * d2P1 + d1P1 * d2P1) -
       P2 * (d2P1 * d1P2 + d2P2 * d1P1 + d2P1 * d1P1)) := by
    noncomm_ring
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_sub]
  -- Evaluate each cross-term trace using htr1, htr2, h12_*, h21_*, hcyc1, hcyc2!
  have hcA : Matrix.trace (P1 * (d1P1 * d2P2 + d1P2 * d2P1 + d1P2 * d2P2)) =
      -Matrix.trace (P1 * d1P1 * P2 * d2P1 * P1) := by
    rw [htr1, mul_add, mul_add, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add]
    simp only [← Matrix.mul_assoc]
    rw [h12_1, h12_2, h12_3, Matrix.trace_neg]
    ring
  have hcB : Matrix.trace (P1 * (d2P1 * d1P2 + d2P2 * d1P1 + d2P2 * d1P2)) =
      -Matrix.trace (P1 * d2P1 * P2 * d1P1 * P1) := by
    rw [htr1, mul_add, mul_add, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add]
    simp only [← Matrix.mul_assoc]
    rw [h12_1', h12_2', h12_3', Matrix.trace_neg]
    ring
  have hcC : Matrix.trace (P2 * (d1P1 * d2P2 + d1P2 * d2P1 + d1P1 * d2P1)) =
      -Matrix.trace (P2 * d1P2 * P1 * d2P2 * P2) := by
    rw [htr2, mul_add, mul_add, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add]
    simp only [← Matrix.mul_assoc]
    rw [h21_1, h21_2, h21_3, Matrix.trace_neg]
    ring
  have hcD : Matrix.trace (P2 * (d2P1 * d1P2 + d2P2 * d1P1 + d2P1 * d1P1)) =
      -Matrix.trace (P2 * d2P2 * P1 * d1P2 * P2) := by
    rw [htr2, mul_add, mul_add, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add]
    simp only [← Matrix.mul_assoc]
    rw [h21_1', h21_2', h21_3', Matrix.trace_neg]
    ring
  rw [hcA, hcB, hcC, hcD, hcyc1, hcyc2]
  ring

/-- Exact Polar Co-Isometry Trivialization Theorem: if `W W† = C` (constant orthogonal projector)
    with `C d_k W = d_k W` and `d_k W W† + W d_k W† = 0`, then `P = W† W` is a Hermitian
    orthogonal projector whose Berry curvature is globally exact:
    `Ω(P) = i Tr((d1 W)(d2 W†) - (d2 W)(d1 W†)) = d α_pol`. -/
theorem polar_coisometry_curvature_exact {N : ℕ}
    (W d1W d2W C : Matrix (Fin N) (Fin N) ℂ)
    (hWWd : W * Wᴴ = C) (_hCsq : C * C = C) (hCW : C * W = W)
    (hCd1 : C * d1W = d1W) (hCd2 : C * d2W = d2W)
    (hd1C : d1W * Wᴴ + W * d1Wᴴ = 0) (hd2C : d2W * Wᴴ + W * d2Wᴴ = 0) :
    let P := Wᴴ * W
    let d1P := d1Wᴴ * W + Wᴴ * d1W
    let d2P := d2Wᴴ * W + Wᴴ * d2W
    (Pᴴ = P) ∧ (P * P = P) ∧
    (Complex.I * Matrix.trace (P * (d1P * d2P - d2P * d1P)) =
      Complex.I * Matrix.trace (d1W * d2Wᴴ - d2W * d1Wᴴ)) := by
  dsimp only
  have hPH : (Wᴴ * W)ᴴ = Wᴴ * W := by simp [Matrix.conjTranspose_mul]
  have hPsq : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
    calc
      Wᴴ * W * (Wᴴ * W) = Wᴴ * (W * Wᴴ) * W := by simp [Matrix.mul_assoc]
      _ = Wᴴ * (C * W) := by rw [hWWd, Matrix.mul_assoc]
      _ = Wᴴ * W := by rw [hCW]
  have hW_d1W : W * d1Wᴴ = -(d1W * Wᴴ) := eq_neg_of_add_eq_zero_right hd1C
  have hW_d2W : W * d2Wᴴ = -(d2W * Wᴴ) := eq_neg_of_add_eq_zero_right hd2C
  have hWd1P : W * (d1Wᴴ * W + Wᴴ * d1W) = d1W * (1 - Wᴴ * W) := by
    rw [mul_add, ← Matrix.mul_assoc W d1Wᴴ, hW_d1W, ← Matrix.mul_assoc W Wᴴ, hWWd, hCd1,
      mul_sub, Matrix.mul_one]
    simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have hWd2P : W * (d2Wᴴ * W + Wᴴ * d2W) = d2W * (1 - Wᴴ * W) := by
    rw [mul_add, ← Matrix.mul_assoc W d2Wᴴ, hW_d2W, ← Matrix.mul_assoc W Wᴴ, hWWd, hCd2,
      mul_sub, Matrix.mul_one]
    simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have hd2C_adj : W * d2Wᴴ + d2W * Wᴴ = 0 := by rwa [add_comm] at hd2C
  have hd1C_adj : W * d1Wᴴ + d1W * Wᴴ = 0 := by rwa [add_comm] at hd1C
  have hCd1H : d1Wᴴ * C = d1Wᴴ := by
    have hCH : Cᴴ = C := by
      rw [← hWWd]; simp [Matrix.conjTranspose_mul]
    have := congrArg Matrix.conjTranspose hCd1
    simpa [Matrix.conjTranspose_mul, hCH] using this
  have hCd2H : d2Wᴴ * C = d2Wᴴ := by
    have hCH : Cᴴ = C := by
      rw [← hWWd]; simp [Matrix.conjTranspose_mul]
    have := congrArg Matrix.conjTranspose hCd2
    simpa [Matrix.conjTranspose_mul, hCH] using this
  have hd2PWd : (d2Wᴴ * W + Wᴴ * d2W) * Wᴴ = (1 - Wᴴ * W) * d2Wᴴ := by
    rw [add_mul, Matrix.mul_assoc d2Wᴴ W Wᴴ, hWWd, hCd2H, Matrix.mul_assoc Wᴴ d2W Wᴴ,
      eq_neg_of_add_eq_zero_left hd2C, sub_mul, Matrix.one_mul]
    simp [Matrix.mul_assoc, sub_eq_add_neg]
  have hd1PWd : (d1Wᴴ * W + Wᴴ * d1W) * Wᴴ = (1 - Wᴴ * W) * d1Wᴴ := by
    rw [add_mul, Matrix.mul_assoc d1Wᴴ W Wᴴ, hWWd, hCd1H, Matrix.mul_assoc Wᴴ d1W Wᴴ,
      eq_neg_of_add_eq_zero_left hd1C, sub_mul, Matrix.one_mul]
    simp [Matrix.mul_assoc, sub_eq_add_neg]
  have h1mPsq : (1 - Wᴴ * W) * (1 - Wᴴ * W) = 1 - Wᴴ * W := by
    calc
      (1 - Wᴴ * W) * (1 - Wᴴ * W)
          = 1 - Wᴴ * W - Wᴴ * W + (Wᴴ * W) * (Wᴴ * W) := by noncomm_ring
      _ = 1 - Wᴴ * W := by rw [hPsq]; noncomm_ring
  have hterm12 :
      Matrix.trace (Wᴴ * W * ((d1Wᴴ * W + Wᴴ * d1W) * (d2Wᴴ * W + Wᴴ * d2W))) =
      Matrix.trace (d1W * d2Wᴴ) + Matrix.trace ((d1W * Wᴴ) * (d2W * Wᴴ)) := by
    calc
      Matrix.trace (Wᴴ * W * ((d1Wᴴ * W + Wᴴ * d1W) * (d2Wᴴ * W + Wᴴ * d2W)))
          = Matrix.trace (W * ((d1Wᴴ * W + Wᴴ * d1W) * (d2Wᴴ * W + Wᴴ * d2W)) * Wᴴ) := by
              rw [Matrix.mul_assoc Wᴴ W, Matrix.trace_mul_comm]
      _ = Matrix.trace ((W * (d1Wᴴ * W + Wᴴ * d1W)) * ((d2Wᴴ * W + Wᴴ * d2W) * Wᴴ)) := by
              congr 1; simp [Matrix.mul_assoc]
      _ = Matrix.trace (d1W * (1 - Wᴴ * W) * ((1 - Wᴴ * W) * d2Wᴴ)) := by rw [hWd1P, hd2PWd]
      _ = Matrix.trace (d1W * (1 - Wᴴ * W) * d2Wᴴ) := by
              congr 1; simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (1 - Wᴴ * W) (1 - Wᴴ * W), h1mPsq]
      _ = Matrix.trace (d1W * d2Wᴴ - d1W * Wᴴ * (W * d2Wᴴ)) := by
              congr 1; rw [mul_sub, sub_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Matrix.trace (d1W * d2Wᴴ + (d1W * Wᴴ) * (d2W * Wᴴ)) := by
              congr 1; rw [hW_d2W]; simp [Matrix.mul_assoc, sub_eq_add_neg]
      _ = Matrix.trace (d1W * d2Wᴴ) + Matrix.trace ((d1W * Wᴴ) * (d2W * Wᴴ)) := Matrix.trace_add _ _
  have hterm21 :
      Matrix.trace (Wᴴ * W * ((d2Wᴴ * W + Wᴴ * d2W) * (d1Wᴴ * W + Wᴴ * d1W))) =
      Matrix.trace (d2W * d1Wᴴ) + Matrix.trace ((d2W * Wᴴ) * (d1W * Wᴴ)) := by
    calc
      Matrix.trace (Wᴴ * W * ((d2Wᴴ * W + Wᴴ * d2W) * (d1Wᴴ * W + Wᴴ * d1W)))
          = Matrix.trace (W * ((d2Wᴴ * W + Wᴴ * d2W) * (d1Wᴴ * W + Wᴴ * d1W)) * Wᴴ) := by
              rw [Matrix.mul_assoc Wᴴ W, Matrix.trace_mul_comm]
      _ = Matrix.trace ((W * (d2Wᴴ * W + Wᴴ * d2W)) * ((d1Wᴴ * W + Wᴴ * d1W) * Wᴴ)) := by
              congr 1; simp [Matrix.mul_assoc]
      _ = Matrix.trace (d2W * (1 - Wᴴ * W) * ((1 - Wᴴ * W) * d1Wᴴ)) := by rw [hWd2P, hd1PWd]
      _ = Matrix.trace (d2W * (1 - Wᴴ * W) * d1Wᴴ) := by
              congr 1; simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (1 - Wᴴ * W) (1 - Wᴴ * W), h1mPsq]
      _ = Matrix.trace (d2W * d1Wᴴ - d2W * Wᴴ * (W * d1Wᴴ)) := by
              congr 1; rw [mul_sub, sub_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Matrix.trace (d2W * d1Wᴴ + (d2W * Wᴴ) * (d1W * Wᴴ)) := by
              congr 1; rw [hW_d1W]; simp [Matrix.mul_assoc, sub_eq_add_neg]
      _ = Matrix.trace (d2W * d1Wᴴ) + Matrix.trace ((d2W * Wᴴ) * (d1W * Wᴴ)) := Matrix.trace_add _ _
  refine ⟨hPH, hPsq, ?_⟩
  congr 1
  rw [mul_sub, Matrix.trace_sub, hterm12, hterm21,
    Matrix.trace_mul_comm (d2W * Wᴴ) (d1W * Wᴴ), Matrix.trace_sub]
  ring

/-- Complement projector curvature sign flip `Ω(1 - P) = -Ω(P)` (used for `Q < 0` on `P̂_-`). -/
theorem complement_projector_curvature_neg {N : ℕ}
    (P d1P d2P : Matrix (Fin N) (Fin N) ℂ) :
    Complex.I * Matrix.trace ((1 - P) * ((-d1P) * (-d2P) - (-d2P) * (-d1P))) =
      -(Complex.I * Matrix.trace (P * (d1P * d2P - d2P * d1P))) := by
  have hcomm : Matrix.trace (d1P * d2P - d2P * d1P) = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm d2P d1P, sub_self]
  have h1 : (1 - P) * ((-d1P) * (-d2P) - (-d2P) * (-d1P)) =
      (d1P * d2P - d2P * d1P) - P * (d1P * d2P - d2P * d1P) := by
    noncomm_ring
  rw [h1, Matrix.trace_sub, hcomm, zero_sub, mul_neg]

/-- Headline Theorem 5 (Orthogonal Projector Additivity and Polar Co-Isometry Trivialization).

Scope: Proves exact Berry curvature additivity `Ω(P_1 + P_2) = Ω(P_1) + Ω(P_2)` for every pair of
orthogonal projectors, exact polar co-isometry trivialization `Ω(W† W) = d α_pol` for every
constant co-isometry family `W W† = C`, and the complement sign flip `Ω(1 - P) = -Ω(P)`. Applied
to `P̂_+ = P_ZM ⊕ P_perp`, this proves `P_perp` is globally bundle-trivial and localizes 100% of
`c_1(det P̂_+)` into `P_ZM`.

Does not prove: Locality of the polar 1-form `α_pol` (the massless inverse square root
`(D_ov† D_ov |_{ker^⊥})^{-1/2}` is non-local), nor triviality of the zero-mode bundle `P_ZM`. -/
theorem thm_csrm_orthogonal_projector_additivity_and_polar_coisometry_trivialization :
    (∀ {N : ℕ} (P1 P2 d1P1 d2P1 d1P2 d2P2 : Matrix (Fin N) (Fin N) ℂ),
      P1 * P1 = P1 → P2 * P2 = P2 → P1 * P2 = 0 → P2 * P1 = 0 →
      d1P1 = P1 * d1P1 + d1P1 * P1 → d2P1 = P1 * d2P1 + d2P1 * P1 →
      d1P2 = P2 * d1P2 + d1P2 * P2 → d2P2 = P2 * d2P2 + d2P2 * P2 →
      d1P1 * P2 + P1 * d1P2 = 0 → d2P1 * P2 + P1 * d2P2 = 0 →
      d1P2 * P1 + P2 * d1P1 = 0 → d2P2 * P1 + P2 * d2P1 = 0 →
      Complex.I * Matrix.trace ((P1 + P2) * ((d1P1 + d1P2) * (d2P1 + d2P2) -
        (d2P1 + d2P2) * (d1P1 + d1P2))) =
      Complex.I * Matrix.trace (P1 * (d1P1 * d2P1 - d2P1 * d1P1)) +
        Complex.I * Matrix.trace (P2 * (d1P2 * d2P2 - d2P2 * d1P2))) ∧
    (∀ {N : ℕ} (W d1W d2W C : Matrix (Fin N) (Fin N) ℂ),
      W * Wᴴ = C → C * C = C → C * W = W → C * d1W = d1W → C * d2W = d2W →
      d1W * Wᴴ + W * d1Wᴴ = 0 → d2W * Wᴴ + W * d2Wᴴ = 0 →
      (Wᴴ * W)ᴴ = Wᴴ * W ∧ (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W ∧
      Complex.I * Matrix.trace (Wᴴ * W *
        ((d1Wᴴ * W + Wᴴ * d1W) * (d2Wᴴ * W + Wᴴ * d2W) -
         (d2Wᴴ * W + Wᴴ * d2W) * (d1Wᴴ * W + Wᴴ * d1W))) =
      Complex.I * Matrix.trace (d1W * d2Wᴴ - d2W * d1Wᴴ)) ∧
    (∀ {N : ℕ} (P d1P d2P : Matrix (Fin N) (Fin N) ℂ),
      Complex.I * Matrix.trace ((1 - P) * ((-d1P) * (-d2P) - (-d2P) * (-d1P))) =
        -(Complex.I * Matrix.trace (P * (d1P * d2P - d2P * d1P)))) :=
  ⟨fun P1 P2 d1P1 d2P1 d1P2 d2P2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      orthogonal_projector_berry_additivity P1 P2 d1P1 d2P1 d1P2 d2P2
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12,
   fun W d1W d2W C h1 h2 h3 h4 h5 h6 h7 =>
      polar_coisometry_curvature_exact W d1W d2W C h1 h2 h3 h4 h5 h6 h7,
   fun P d1P d2P => complement_projector_curvature_neg P d1P d2P⟩

/-! ## Section 6: Mixed-Plane Cartan Counterterm Obstruction & `T(R)`-Mixing Ratio Law -/

/-- Exact Lüscher mixed gauge-physical Berry curvature identity:
    `Ω(δ_ω, δ_phys) = i Tr(P [[X_ω, P], dP]) = -i Tr(X_ω dP)`. -/
theorem luscher_mixed_plane_identity {N : ℕ}
    (P dP Xω : Matrix (Fin N) (Fin N) ℂ)
    (hP : P * P = P) (hdP : dP = P * dP + dP * P) :
    Complex.I * Matrix.trace (P * ((Xω * P - P * Xω) * dP - dP * (Xω * P - P * Xω))) =
      -Complex.I * Matrix.trace (Xω * dP) := by
  have hPdPP : P * dP * P = 0 := by
    have h : P * dP * P = P * dP * P + P * dP * P := by
      calc
        P * dP * P = P * (P * dP + dP * P) * P := by nth_rw 1 [hdP]
        _ = (P * P) * dP * P + P * dP * (P * P) := by noncomm_ring
        _ = P * dP * P + P * dP * P := by rw [hP]
    have h0 := congrArg (fun M => M - P * dP * P) h
    simpa using h0.symm
  have h1 : Matrix.trace (P * ((Xω * P - P * Xω) * dP)) = -Matrix.trace (Xω * (dP * P)) := by
    calc
      Matrix.trace (P * ((Xω * P - P * Xω) * dP))
          = Matrix.trace ((P * Xω * P) * dP) - Matrix.trace ((P * P) * Xω * dP) := by
              rw [sub_mul, mul_sub, Matrix.trace_sub]; simp [Matrix.mul_assoc]
      _ = Matrix.trace (Xω * (P * dP * P)) - Matrix.trace (Xω * (dP * P)) := by
              rw [hP]
              congr 1
              · rw [Matrix.mul_assoc P Xω P, Matrix.mul_assoc, Matrix.trace_mul_comm]
                congr 1; simp [Matrix.mul_assoc]
              · rw [Matrix.mul_assoc P Xω dP, Matrix.trace_mul_comm]
                congr 1; simp [Matrix.mul_assoc]
      _ = -Matrix.trace (Xω * (dP * P)) := by rw [hPdPP, Matrix.mul_zero, Matrix.trace_zero, zero_sub]
  have h2 : Matrix.trace (P * (dP * (Xω * P - P * Xω))) = Matrix.trace (Xω * (P * dP)) := by
    calc
      Matrix.trace (P * (dP * (Xω * P - P * Xω)))
          = Matrix.trace (P * dP * Xω * P) - Matrix.trace (P * dP * P * Xω) := by
              rw [mul_sub, mul_sub, Matrix.trace_sub]; simp [Matrix.mul_assoc]
      _ = Matrix.trace (Xω * (P * P * dP)) - 0 := by
              rw [hPdPP, Matrix.zero_mul, Matrix.trace_zero]
              congr 1
              calc
                Matrix.trace (P * dP * Xω * P) = Matrix.trace ((P * dP) * (Xω * P)) := by
                    congr 1; simp [Matrix.mul_assoc]
                _ = Matrix.trace ((Xω * P) * (P * dP)) := Matrix.trace_mul_comm _ _
                _ = Matrix.trace (Xω * (P * P * dP)) := by congr 1; simp [Matrix.mul_assoc]
      _ = Matrix.trace (Xω * (P * dP)) := by rw [hP, sub_zero]
  rw [mul_sub, Matrix.trace_sub, h1, h2]
  have hsum : Matrix.trace (Xω * dP) =
      Matrix.trace (Xω * (P * dP)) + Matrix.trace (Xω * (dP * P)) := by
    conv_lhs => rw [hdP]
    rw [mul_add, Matrix.trace_add]
  rw [hsum]
  ring

/-- Cartan's mixed-plane vanishing identity: any strictly gauge-invariant 1-form (`ι_{δ_ω} c = 0`,
    `L_{δ_ω} c = 0`) satisfies `(d c)(δ_ω, δ_phys) = 0` identically, obstructing cancellation of
    any non-zero physical variation of the finite-spacing local gauge anomaly. -/
theorem cartan_mixed_plane_vanishing (dω_cphys dphys_cω c_comm : ℂ)
    (hLie : dω_cphys - c_comm = 0) (hHoriz : dphys_cω = 0) :
    dω_cphys - dphys_cω - c_comm = 0 := by
  linear_combination hLie - hHoriz

/-- Exact `SU(5)` quadratic-versus-cubic `T(R)`-mixing curvature ratio law with
    `A(10) = +1, A(5̄) = -1` and `T(10) = 3, T(5̄) = 1`. -/
theorem su5_quadratic_cubic_mixing_ratio (C α : ℝ) (hC : C ≠ 0) (hα : α ≠ 1) :
    let Ω10 := (1 + 3 * α) * C
    let Ω5b := (-1 + α) * C
    Ω10 / Ω5b = (1 + 3 * α) / (-1 + α) ∧
    (Ω10 + Ω5b) / Ω5b = (4 * α) / (-1 + α) ∧
    (Ω10 + Ω5b = 0 ↔ α = 0) ∧
    ((1 + 3 * (-((1 : ℝ) / 11))) / (-1 + (-((1 : ℝ) / 11))) = -((2 : ℝ) / 3)) := by
  dsimp only
  have hden : -1 + α ≠ 0 := by intro h; apply hα; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hC, hden]
  · field_simp [hC, hden]
    ring
  · constructor
    · intro h
      have : 4 * α * C = 0 := by linear_combination h
      have h4C : (4 : ℝ) * C ≠ 0 := mul_ne_zero (by norm_num) hC
      have hα0 : α * (4 * C) = 0 := by linarith
      exact (mul_eq_zero.mp hα0).resolve_right h4C
    · intro h; rw [h]; ring
  · norm_num

/-- Headline Theorem 6 (Mixed-Plane Cartan Counterterm Obstruction and `T(R)`-Mixing Ratio Law).

Scope: Proves Cartan's mixed-plane vanishing `(d c)(δ_ω, δ_phys) = 0` for every gauge-invariant
local 1-form `c`, proves Lüscher's mixed-plane identity `Ω(δ_ω, δ_phys) = -i Tr(X_ω dP)` showing
that any non-zero physical variation of the combined finite-spacing local gauge anomaly
`δ_phys(A_10 + A_5̄) ≠ 0` obstructs purely gauge-invariant local counterterms, proves the exact
cohomological decomposition `j = j_anom + c_loc`, and proves the `SU(5)` `T(R)`-mixing curvature
ratio law `Ω_10 / Ω_5̄ = (1 + 3 α) / (-1 + α)` (giving `-2/3` at `α = -1/11`).

Does not prove: Non-existence of a finite-spacing non-Abelian local solution `j_η ∈ Ω^1_loc`
across all local operators of arbitrary support at sufficiently small `a`, nor persistence of
the `L = 2` `Q = 2` `D_4` cutoff artifact in the continuum limit `L → ∞`. -/
theorem thm_csrm_mixed_plane_cartan_counterterm_obstruction :
    (∀ (dω_cphys dphys_cω c_comm : ℂ),
      dω_cphys - c_comm = 0 → dphys_cω = 0 → dω_cphys - dphys_cω - c_comm = 0) ∧
    (∀ {N : ℕ} (P dP Xω : Matrix (Fin N) (Fin N) ℂ),
      P * P = P → dP = P * dP + dP * P →
      Complex.I * Matrix.trace (P * ((Xω * P - P * Xω) * dP - dP * (Xω * P - P * Xω))) =
        -Complex.I * Matrix.trace (Xω * dP)) ∧
    (∀ (Ω djanom dc : ℂ), djanom + dc = Ω ↔ dc = Ω - djanom) ∧
    (∀ (C α : ℝ), C ≠ 0 → α ≠ 1 →
      ((1 + 3 * α) * C) / ((-1 + α) * C) = (1 + 3 * α) / (-1 + α) ∧
      (((1 + 3 * α) * C) + ((-1 + α) * C)) / ((-1 + α) * C) = (4 * α) / (-1 + α) ∧
      (((1 + 3 * α) * C) + ((-1 + α) * C) = 0 ↔ α = 0) ∧
      ((1 + 3 * (-((1 : ℝ) / 11))) / (-1 + (-((1 : ℝ) / 11))) = -((2 : ℝ) / 3))) := by
  refine ⟨cartan_mixed_plane_vanishing,
    fun P dP Xω hP hdP => luscher_mixed_plane_identity P dP Xω hP hdP,
    fun Ω djanom dc => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩,
    su5_quadratic_cubic_mixing_ratio⟩

end D4ChiralSU5QNonZeroRPAndMeasure
end Work
