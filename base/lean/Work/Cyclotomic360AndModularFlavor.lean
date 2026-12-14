module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Work.Base.Cyclotomic9
public import Work.Base.RealAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Conductor-`360` Cyclotomic Ring `ℤ[ζ_{360}][1/30]` and `SL(2, ℤ)` / `A_4` Modular-Flavor Moduli Obstructions

Scope: Six constructive algebraic, number-theoretic, real-analytic, and representation-theoretic
theorems unifying exact conductor-`360` cyclotomic arithmetic with modular-flavor fixed-point
degeneracies and Kähler moduli-stabilization walls on `ℍ / SL(2, ℤ)`:
1. Sparse minimal cyclotomic polynomial `Φ_{360}(x) = x^{96} + x^{84} - x^{60} - x^{48} - x^{36} + x^{12} + 1`
   (`7` nonzero terms, degree `φ(360) = 96`), exact identity `Φ_{360} = Polynomial.cyclotomic 360 ℤ`
   with `ℚ`-irreducibility, exact divisibility `Φ_{360}(x) ∣ (x^{180} + 1) ∣ (x^{360} - 1)`,
   universal subring embedding theorem showing that in ANY commutative ring `R` containing a root
   `x` of `Φ_{360}(x) = 0` (including both `ℤ[x] / (Φ_{360}(x))` and `ℂ` at `ζ_{360} = e^{2πi/360}`),
   `ζ_9 = x^{40}`, `i = x^{90}`, `√2 = x^{45} + x^{315}`, `√3 = x^{30} + x^{330}`,
   `√5 = 1 + 2(x^{72} + x^{288})`, and the golden ratio `φ = 1 + x^{72} + x^{288}` obey their exact
   minimal equations, together with exact `O^+(4, 1; ℤ[√2, √5])` Minkowski invariance (`Mᵀ η M = η`).
2. Unconditional field-theoretic Conductor Minimality Theorem: for EVERY `n ≥ 1`, if the cyclotomic
   field `ℚ(ζ_n)` contains simultaneously a primitive 9th root of unity (`ζ_9`), `√2`, and `√5`,
   then `9 ∣ n`, `8 ∣ n`, and `5 ∣ n`, forcing `360 ∣ n` and `φ(n) ≥ φ(360) = 96` (proved via
   Dirichlet's theorem on primes in arithmetic progressions, quadratic reciprocity, and cyclic
   finite-field unit groups), paired with explicit prime obstruction witnesses ruling out `72`
   (`p = 73`), `180` (`p = 181`), and `120` (`p = 241`).
3. Exact `SL(2, ℤ)` elliptic fixed-point stationarity and Poincaré-disk Cayley linearization:
   for any real-differentiable `V : ℂ → ℝ` locally invariant under `S(τ) = -1/τ` at `τ = i`
   (resp. `(ST)(τ) = -1/(τ + 1)` at `τ = ω = e^{2πi/3}`), the real Fréchet derivative vanishes
   identically (`fderiv ℝ V = 0`, hence Wirtinger `∂_τ V = 0`), while the Cayley coordinate
   `u(τ) = (τ - ω) / (τ - conj(ω))` exactly linearizes `ST` to all orders: `u(ST(τ)) = ω² u(τ)`.
4. Exact `ℤ_3`-isotropic Hessian and degree-`4` Poincaré-disk normal form: any real degree-`≤ 4`
   polynomial `P(u)` invariant under `u ↦ ω u` has vanishing linear, anisotropic quadratic
   (`Re(α u²) = 0`), non-harmonic cubic, and anisotropic quartic terms, reducing uniquely to
   `P(u) = V_0 + m_u² |u|² + Re(c_3 u³) + c_4 |u|⁴` with polar radial lower envelope
   `W(r) = V_0 + m_u² r² - |c_3| r³ + c_4 r⁴`, and proving that `c_4 = 0, c_3 ≠ 0` is globally
   unbounded below along the three valley rays `cos(3 φ + α_3) = -1`.
5. Complete tachyonic bifurcation dichotomy and universal fine-tuning wall: if `m_u² > 0`, `u = 0`
   (`τ = ω`) is always a strict local minimum (and the unique global minimum whenever `|c_3|² < 4 m_u² c_4`);
   for ANY nonzero local minimum `r_* > 0` (`W'(r_*) = 0`, `W''(r_*) ≥ 0`), BOTH signs of `m_u²` obey
   the universal fine-tuning wall `|c_3| ≤ (8/3) c_4 r_*` and `|m_u²| ≤ 2 c_4 r_*²` (tightening to
   `|c_3| ≤ 2 c_4 r_*` and `-2 c_4 r_*² ≤ m_u² ≤ c_4 r_*²` when `W(r_*) ≤ V_0`); for tachyonic
   `m_u² = -μ² < 0`, the unique positive root `r_*(μ²) = (3 γ + √(9 γ² + 32 c_4 μ²)) / (8 c_4)` has
   strictly positive curvature `W''(r_*) = 4 μ² + 3 γ r_* > 0` and exact logarithmic sensitivity
   `(μ² / r_*) (dr_* / dμ²) = (4 c_4 r_* - 3 γ) / (8 c_4 r_* - 3 γ)`, equaling `1/2` when `γ = 0`
   (contrasted with sensitivity `1` for pure radial cubic stabilization).
6. Exact `Γ_3 ≃ A_4` (`2T / {±1}`) representation, weight-2 fixed-point eigenvector uniqueness
   `Y(ω) = Y_0 (1, ω, -ω²/2)` (obeying the syzygy `Y_2² + 2 Y_1 Y_3 = 0` and `Y^{(4)}_1(ω) = 0`),
   exact rank-`1` degeneracy of the weight-`(2, 4, 6)` charged-lepton mass matrix `M_e(ω)`
   (2D exact kernel `m_e = m_μ = 0` for arbitrary couplings), exact `2 : 1 : 1` singular-value
   degeneracy of the Feruglio Weinberg neutrino matrix `M_ν(ω)`, and exact `1 : 1 : 1` flat-coupling
   circulant unitarity `C(Y(ω))ᴴ C(Y(ω)) = (9/4) |Y_0|² I_3`.

Does not prove: Dynamical ultraviolet origin of a specific superpotential `H(τ)` or dilaton
uplift `A`, non-perturbative Kähler corrections beyond the classical `K = -3 log(-i(τ - τ̄))`
metric, or experimental determination of neutrino Majorana phases (all remain candidly OPEN).

Six public headline theorems:
1. `Work.Cyclotomic360AndModularFlavor.thm_c360_sparse_polynomial_and_universal_subring_embeddings`
2. `Work.Cyclotomic360AndModularFlavor.thm_c360_conductor_minimality_obstruction`
3. `Work.Cyclotomic360AndModularFlavor.thm_c360_elliptic_fixed_point_stationarity_and_cayley_linearization`
4. `Work.Cyclotomic360AndModularFlavor.thm_c360_z3_isotropic_hessian_and_normal_form`
5. `Work.Cyclotomic360AndModularFlavor.thm_c360_tachyonic_bifurcation_and_fine_tuning_wall`
6. `Work.Cyclotomic360AndModularFlavor.thm_c360_a4_fixed_point_yukawa_degeneracy_and_selection_rule`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace Cyclotomic360AndModularFlavor

open Polynomial
open scoped Matrix

/-! ## Section 1: Sparse Cyclotomic Polynomial `Φ_{360}(x)` and Universal Subring Embeddings -/

/-- Exact 7-term sparse monic polynomial
    `Φ_{360}(x) = Φ_{30}(x^{12}) = x^{96} + x^{84} - x^{60} - x^{48} - x^{36} + x^{12} + 1 ∈ ℤ[x]`. -/
noncomputable def phi360Poly : Polynomial ℤ :=
  X ^ 96 + X ^ 84 - X ^ 60 - X ^ 48 - X ^ 36 + X ^ 12 + 1

/-- Explicit cofactor `Q_{180}(x) = x^{84} - x^{72} + x^{60} + x^{24} - x^{12} + 1 ∈ ℤ[x]`
    witnessing `Φ_{360}(x) · Q_{180}(x) = x^{180} + 1`. -/
noncomputable def q180Poly : Polynomial ℤ :=
  X ^ 84 - X ^ 72 + X ^ 60 + X ^ 24 - X ^ 12 + 1

/-- Exact 7-term sparse polynomial `Φ_{30}(t) = t^8 + t^7 - t^5 - t^4 - t^3 + t + 1 ∈ ℤ[t]`. -/
noncomputable def phi30Poly : Polynomial ℤ :=
  X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

private theorem phi30_mul_cofactor {R : Type*} [CommRing R] (t : R) :
    (t ^ 8 + t ^ 7 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1) *
      (t ^ 7 - t ^ 6 + t ^ 5 + t ^ 2 - t + 1) = t ^ 15 + 1 := by
  ring

private theorem phi360_mul_q180 : phi360Poly * q180Poly = X ^ 180 + 1 := by
  unfold phi360Poly q180Poly
  have h := phi30_mul_cofactor (X ^ 12 : Polynomial ℤ)
  have h1 : ((X ^ 12 : Polynomial ℤ) ^ 8 + (X ^ 12) ^ 7 - (X ^ 12) ^ 5 - (X ^ 12) ^ 4 -
      (X ^ 12) ^ 3 + (X ^ 12) + 1) =
      X ^ 96 + X ^ 84 - X ^ 60 - X ^ 48 - X ^ 36 + X ^ 12 + 1 := by ring
  have h2 : ((X ^ 12 : Polynomial ℤ) ^ 7 - (X ^ 12) ^ 6 + (X ^ 12) ^ 5 + (X ^ 12) ^ 2 -
      (X ^ 12) + 1) =
      X ^ 84 - X ^ 72 + X ^ 60 + X ^ 24 - X ^ 12 + 1 := by ring
  have h3 : ((X ^ 12 : Polynomial ℤ) ^ 15 + 1) = X ^ 180 + 1 := by ring
  rw [← h1, ← h2, h, h3]

/-- Exact divisibility `Φ_{360}(x) ∣ (x^{180} + 1)` and `Φ_{360}(x) ∣ (x^{360} - 1)` in `ℤ[x]`. -/
theorem phi360_dvd_x180_and_x360 :
    phi360Poly ∣ (X ^ 180 + 1) ∧ phi360Poly ∣ (X ^ 360 - 1) := by
  have h180 : phi360Poly ∣ (X ^ 180 + 1) := ⟨q180Poly, phi360_mul_q180.symm⟩
  refine ⟨h180, ?_⟩
  have hfac : (X ^ 360 - 1 : Polynomial ℤ) = (X ^ 180 + 1) * (X ^ 180 - 1) := by ring
  rw [hfac]
  exact dvd_mul_of_dvd_left h180 _

/-- Complex primitive `n`-th root of unity `ζ_n = exp(2 π i / n)`. -/
noncomputable def zetaC (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

private theorem zetaC_pow (n k : ℕ) :
    zetaC n ^ k = Complex.exp (2 * Real.pi * Complex.I * k / (n : ℂ)) := by
  unfold zetaC
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private theorem zeta360C_is_root_phi360 :
    zetaC 360 ^ 96 + zetaC 360 ^ 84 - zetaC 360 ^ 60 - zetaC 360 ^ 48 -
      zetaC 360 ^ 36 + zetaC 360 ^ 12 + 1 = 0 := by
  set t : ℂ := zetaC 360 ^ 12
  have ht_exp : t = Complex.exp ((Real.pi / 15 : ℝ) * Complex.I) := by
    simp only [t, zetaC_pow]
    congr 1
    push_cast
    ring
  have ht15 : t ^ 15 = -1 := by
    rw [ht_exp, ← Complex.exp_nat_mul]
    have harg : ((15 : ℕ) : ℂ) * ((Real.pi / 15 : ℝ) * Complex.I) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hprod : (t ^ 8 + t ^ 7 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1) *
      ((t ^ 5 + 1) * (t ^ 2 - t + 1)) = 0 := by
    have hfac : (t ^ 8 + t ^ 7 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1) *
        ((t ^ 5 + 1) * (t ^ 2 - t + 1)) = t ^ 15 + 1 := by ring
    rw [hfac, ht15]; ring
  have ht5_ne : t ^ 5 + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have h5 : t ^ 5 = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
      rw [ht_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h5] at hre
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_pi_div_three] at hre
    norm_num at hre
  have ht2_ne : t ^ 2 - t + 1 ≠ 0 := by
    intro h0
    have ht3 : t ^ 3 = -1 := by
      have hfac : (t + 1) * (t ^ 2 - t + 1) = t ^ 3 + 1 := by ring
      rw [h0, mul_zero] at hfac
      linear_combination -hfac
    have hre := congrArg Complex.re ht3
    have h3 : t ^ 3 = Complex.exp ((Real.pi / 5 : ℝ) * Complex.I) := by
      rw [ht_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h3] at hre
    simp only [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at hre
    have hcos_pos : 0 < Real.cos (Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  have htPhi : t ^ 8 + t ^ 7 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero ht5_ne ht2_ne)
  have hEq : zetaC 360 ^ 96 + zetaC 360 ^ 84 - zetaC 360 ^ 60 - zetaC 360 ^ 48 -
      zetaC 360 ^ 36 + zetaC 360 ^ 12 + 1 =
      t ^ 8 + t ^ 7 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1 := by
    simp only [t]; ring
  rw [hEq, htPhi]

/-- Exact identification `Polynomial.cyclotomic 360 ℤ = Φ_{360}(x)` and `ℚ`-irreducibility. -/
theorem cyclotomic_360_eq_phi360_and_irreducible :
    Polynomial.cyclotomic 360 ℤ = phi360Poly ∧
    Irreducible (phi360Poly.map (Int.castRingHom ℚ)) := by
  have hprim : IsPrimitiveRoot (zetaC 360) 360 := by
    unfold zetaC
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      Complex.isPrimitiveRoot_exp 360 (by decide : (360 : ℕ) ≠ 0)
  have hirr : Irreducible (Polynomial.cyclotomic 360 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by decide)
  have : NeZero ((360 : ℕ) : ℚ) := ⟨by norm_num⟩
  have hmin : Polynomial.cyclotomic 360 ℚ = minpoly ℚ (zetaC 360) :=
    hprim.minpoly_eq_cyclotomic_of_irreducible hirr
  have hphi_eval : Polynomial.aeval (zetaC 360) (phi360Poly.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    unfold phi360Poly
    simpa [map_add, map_sub, map_pow, map_one, Polynomial.aeval_X] using zeta360C_is_root_phi360
  have hdvd : Polynomial.cyclotomic 360 ℚ ∣ phi360Poly.map (algebraMap ℤ ℚ) := by
    rw [hmin]
    exact minpoly.dvd ℚ (zetaC 360) hphi_eval
  have hmonic_cyc : (Polynomial.cyclotomic 360 ℚ).Monic := Polynomial.cyclotomic.monic 360 ℚ
  have hdeg_cyc : (Polynomial.cyclotomic 360 ℚ).natDegree = 96 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  have hphi_map_eq : phi360Poly.map (algebraMap ℤ ℚ) =
      (X ^ 96 : Polynomial ℚ) + (X ^ 84 - X ^ 60 - X ^ 48 - X ^ 36 + X ^ 12 + 1) := by
    unfold phi360Poly
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
    ring
  have hlt_tail : (X ^ 84 - X ^ 60 - X ^ 48 - X ^ 36 + X ^ 12 + 1 : Polynomial ℚ).natDegree < 96 := by
    have hle84 : (X ^ 84 : Polynomial ℚ).natDegree ≤ 84 := Polynomial.natDegree_X_pow_le 84
    have hle60 : (X ^ 60 : Polynomial ℚ).natDegree ≤ 84 :=
      le_trans (Polynomial.natDegree_X_pow_le 60) (by decide)
    have hle48 : (X ^ 48 : Polynomial ℚ).natDegree ≤ 84 :=
      le_trans (Polynomial.natDegree_X_pow_le 48) (by decide)
    have hle36 : (X ^ 36 : Polynomial ℚ).natDegree ≤ 84 :=
      le_trans (Polynomial.natDegree_X_pow_le 36) (by decide)
    have hle12 : (X ^ 12 : Polynomial ℚ).natDegree ≤ 84 :=
      le_trans (Polynomial.natDegree_X_pow_le 12) (by decide)
    have hle1 : (1 : Polynomial ℚ).natDegree ≤ 84 := by simp
    have hstep1 := Polynomial.natDegree_sub_le_of_le hle84 hle60
    have hstep2 := Polynomial.natDegree_sub_le_of_le hstep1 hle48
    have hstep3 := Polynomial.natDegree_sub_le_of_le hstep2 hle36
    have hstep4 : (X ^ 84 - X ^ 60 - X ^ 48 - X ^ 36 + X ^ 12 : Polynomial ℚ).natDegree ≤ 84 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hstep3 hle12)
    have hstep5 : (X ^ 84 - X ^ 60 - X ^ 48 - X ^ 36 + X ^ 12 + 1 : Polynomial ℚ).natDegree ≤ 84 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hstep4 hle1)
    omega
  have hdeg_lt : (X ^ 84 - X ^ 60 - X ^ 48 - X ^ 36 + X ^ 12 + 1 : Polynomial ℚ).degree <
      (X ^ 96 : Polynomial ℚ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt_tail)
  have hmonic_phi : (phi360Poly.map (algebraMap ℤ ℚ)).Monic := by
    rw [hphi_map_eq]
    exact (Polynomial.monic_X_pow 96).add_of_left hdeg_lt
  have hdeg_phi : (phi360Poly.map (algebraMap ℤ ℚ)).natDegree = 96 := by
    rw [hphi_map_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; exact hlt_tail), Polynomial.natDegree_X_pow]
  have hEqQ : Polynomial.cyclotomic 360 ℚ = phi360Poly.map (algebraMap ℤ ℚ) :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic_cyc hmonic_phi hdvd
      (by rw [hdeg_phi, hdeg_cyc])).symm
  have hEqZ : Polynomial.cyclotomic 360 ℤ = phi360Poly := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (by intro a b h; exact Int.cast_injective h)
    rw [Polynomial.map_cyclotomic, hEqQ]
  refine ⟨hEqZ, ?_⟩
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := rfl
  rw [hcast, ← hEqQ]
  exact hirr

/-- Universal Subring Embedding Lemma: in ANY commutative ring `R` containing an element `x`
    satisfying `Φ_{360}(x) = 0`, all six embedded generators (`ζ_9 = x^{40}`, `i = x^{90}`,
    `√2 = x^{45} + x^{315}`, `√3 = x^{30} + x^{330}`, `√5 = 1 + 2(x^{72} + x^{288})`, and
    `φ = 1 + x^{72} + x^{288}`) obey their exact defining algebraic identities. -/
theorem universal_ring_embeddings_of_phi360_root {R : Type*} [CommRing R] (x : R)
    (hPhi : x ^ 96 + x ^ 84 - x ^ 60 - x ^ 48 - x ^ 36 + x ^ 12 + 1 = 0) :
    x ^ 180 = -1 ∧
    x ^ 360 = 1 ∧
    (x ^ 40) ^ 6 + (x ^ 40) ^ 3 + 1 = 0 ∧
    (x ^ 40) ^ 9 = 1 ∧
    (x ^ 90) ^ 2 + 1 = 0 ∧
    (x ^ 45 + x ^ 315) ^ 2 = 2 ∧
    (x ^ 30 + x ^ 330) ^ 2 = 3 ∧
    (1 + 2 * (x ^ 72 + x ^ 288)) ^ 2 = 5 ∧
    (1 + x ^ 72 + x ^ 288) ^ 2 = (1 + x ^ 72 + x ^ 288) + 1 := by
  set t : R := x ^ 12
  have htPhi : t ^ 8 + t ^ 7 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1 = 0 := by
    have h1 : t ^ 8 + t ^ 7 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1 =
        x ^ 96 + x ^ 84 - x ^ 60 - x ^ 48 - x ^ 36 + x ^ 12 + 1 := by
      simp only [t]; ring
    rw [h1, hPhi]
  have ht15 : t ^ 15 + 1 = 0 := by
    rw [← phi30_mul_cofactor t, htPhi, zero_mul]
  have hx180 : x ^ 180 = -1 := by
    have h1 : x ^ 180 + 1 = t ^ 15 + 1 := by simp only [t]; ring
    linear_combination h1 + ht15
  have hx360 : x ^ 360 = 1 := by
    have h1 : x ^ 360 = (x ^ 180) ^ 2 := by ring
    rw [h1, hx180]; ring
  have ht10 : t ^ 10 - t ^ 5 + 1 = 0 := by
    have hfac : (t ^ 2 - t + 1) * (t ^ 8 + t ^ 7 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1) =
        t ^ 10 - t ^ 5 + 1 := by ring
    rw [← hfac, htPhi, mul_zero]
  have hZeta9 : (x ^ 40) ^ 6 + (x ^ 40) ^ 3 + 1 = 0 := by
    have h1 : (x ^ 40) ^ 6 + (x ^ 40) ^ 3 + 1 = (t ^ 10 - t ^ 5 + 1) + t ^ 5 * (t ^ 15 + 1) := by
      simp only [t]; ring
    rw [h1, ht10, ht15]; ring
  have hZeta9Pow : (x ^ 40) ^ 9 = 1 := by
    have h1 : (x ^ 40) ^ 9 = x ^ 360 := by ring
    rw [h1, hx360]
  have hImag : (x ^ 90) ^ 2 + 1 = 0 := by
    have h1 : (x ^ 90) ^ 2 + 1 = x ^ 180 + 1 := by ring
    rw [h1, hx180]; ring
  have hSqrt2 : (x ^ 45 + x ^ 315) ^ 2 = 2 := by
    have h1 : (x ^ 45 + x ^ 315) ^ 2 - 2 =
        x ^ 90 * (x ^ 180 + 1) + x ^ 270 * (x ^ 360 - 1) + 2 * (x ^ 360 - 1) := by ring
    have h180p : x ^ 180 + 1 = 0 := by linear_combination hx180
    have h360m : x ^ 360 - 1 = 0 := by linear_combination hx360
    linear_combination h1 + x ^ 90 * h180p + (x ^ 270 + 2) * h360m
  have hSqrt3 : (x ^ 30 + x ^ 330) ^ 2 = 3 := by
    have h1 : (x ^ 30 + x ^ 330) ^ 2 - 3 =
        -(t ^ 10 - t ^ 5 + 1) + (x ^ 300 + 2) * (x ^ 360 - 1) + t ^ 10 * (t ^ 15 + 1) := by
      simp only [t]; ring
    have h360m : x ^ 360 - 1 = 0 := by linear_combination hx360
    linear_combination h1 - ht10 + (x ^ 300 + 2) * h360m + t ^ 10 * ht15
  have ht12 : t ^ 12 - t ^ 9 + t ^ 6 - t ^ 3 + 1 = 0 := by
    have hfac : (t ^ 4 - t ^ 3 + t ^ 2 - t + 1) *
        (t ^ 8 + t ^ 7 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1) =
        t ^ 12 - t ^ 9 + t ^ 6 - t ^ 3 + 1 := by ring
    rw [← hfac, htPhi, mul_zero]
  have hPhi5 : 1 + x ^ 72 + x ^ 144 + x ^ 216 + x ^ 288 = 0 := by
    have h1 : 1 + x ^ 72 + x ^ 144 + x ^ 216 + x ^ 288 =
        (t ^ 12 - t ^ 9 + t ^ 6 - t ^ 3 + 1) + (t ^ 9 + t ^ 3) * (t ^ 15 + 1) := by
      simp only [t]; ring
    rw [h1, ht12, ht15]; ring
  have hSqrt5 : (1 + 2 * (x ^ 72 + x ^ 288)) ^ 2 = 5 := by
    have h1 : (1 + 2 * (x ^ 72 + x ^ 288)) ^ 2 - 5 =
        4 * (1 + x ^ 72 + x ^ 144 + x ^ 216 + x ^ 288) +
        (4 * x ^ 216 + 8) * (x ^ 360 - 1) := by ring
    have h360m : x ^ 360 - 1 = 0 := by linear_combination hx360
    linear_combination h1 + 4 * hPhi5 + (4 * x ^ 216 + 8) * h360m
  have hGolden : (1 + x ^ 72 + x ^ 288) ^ 2 = (1 + x ^ 72 + x ^ 288) + 1 := by
    have h1 : (1 + x ^ 72 + x ^ 288) ^ 2 - ((1 + x ^ 72 + x ^ 288) + 1) =
        (1 + x ^ 72 + x ^ 144 + x ^ 216 + x ^ 288) +
        (x ^ 216 + 2) * (x ^ 360 - 1) := by ring
    have h360m : x ^ 360 - 1 = 0 := by linear_combination hx360
    linear_combination h1 + hPhi5 + (x ^ 216 + 2) * h360m
  exact ⟨hx180, hx360, hZeta9, hZeta9Pow, hImag, hSqrt2, hSqrt3, hSqrt5, hGolden⟩

/-- Exact Minkowski metric `η = diag(-1, 1, 1, 1, 1)` over any commutative ring `R`. -/
def minkowskiEta (R : Type*) [CommRing R] : Matrix (Fin 5) (Fin 5) R :=
  Matrix.diagonal ![-1, 1, 1, 1, 1]

/-- Exact `{3, 4, 3, 4}` 24-cell facet hyperbolic reflection `R_{D4}(s2) ∈ O^+(4, 1; R)`
    defined over any commutative ring containing `s2` with `s2² = 2`. -/
def coxeterFacetReflection {R : Type*} [CommRing R] (s2 : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of ![
    ![3, -s2, -s2, -s2, -s2],
    ![s2, 0, -1, -1, -1],
    ![s2, -1, 0, -1, -1],
    ![s2, -1, -1, 0, -1],
    ![s2, -1, -1, -1, 0]
  ]

/-- Exact orthochronous Pell boost `B_x(s2) ∈ SO^+(4, 1; R)` (`3² - (2 s2)² = 1`). -/
def pellBoostSqrt2 {R : Type*} [CommRing R] (s2 : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of ![
    ![3, 2 * s2, 0, 0, 0],
    ![2 * s2, 3, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]
  ]

/-- Exact orthochronous Pell boost `B_z(s5) ∈ SO^+(4, 1; R)` (`9² - (4 s5)² = 1`). -/
def pellBoostSqrt5 {R : Type*} [CommRing R] (s5 : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of ![
    ![9, 0, 0, 4 * s5, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![4 * s5, 0, 0, 9, 0],
    ![0, 0, 0, 0, 1]
  ]

private theorem minkowski_generators_exact {R : Type*} [CommRing R] (s2 s5 : R)
    (hs2 : s2 ^ 2 = 2) (hs5 : s5 ^ 2 = 5) :
    (coxeterFacetReflection s2)ᵀ * minkowskiEta R * coxeterFacetReflection s2 = minkowskiEta R ∧
    (pellBoostSqrt2 s2)ᵀ * minkowskiEta R * pellBoostSqrt2 s2 = minkowskiEta R ∧
    (pellBoostSqrt5 s5)ᵀ * minkowskiEta R * pellBoostSqrt5 s5 = minkowskiEta R := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coxeterFacetReflection, minkowskiEta, Matrix.mul_apply, Fin.sum_univ_five] <;>
      try (ring_nf; try simp only [hs2]; ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pellBoostSqrt2, minkowskiEta, Matrix.mul_apply, Fin.sum_univ_five] <;>
      try (ring_nf; try simp only [hs2]; ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pellBoostSqrt5, minkowskiEta, Matrix.mul_apply, Fin.sum_univ_five] <;>
      try (ring_nf; try simp only [hs5]; ring)

/-- Headline Theorem 1: Sparse 7-term cyclotomic polynomial `Φ_{360}(x)`, exact `ℚ`-irreducibility,
    exact divisibility `Φ_{360}(x) ∣ (x^{180} + 1) ∣ (x^{360} - 1)`, universal subring embeddings
    of `ζ_9, i, √2, √3, √5, φ`, exact complex realization at `ζ_{360} = e^{2πi/360}`, and exact
    Minkowski preservation `Mᵀ η M = η` for `O^+(4, 1; ℤ[√2, √5])` hyperbolic generators.

    Scope: Purely algebraic ring identities valid in `ℤ[x]/(Φ_{360}(x))`, `ℂ`, and every ring
    carrying a root of `Φ_{360}`, together with exact `5 × 5` Minkowski orthogonality.
    Does not prove: Runtime floating-point error bounds (verified empirically in Rust). -/
theorem thm_c360_sparse_polynomial_and_universal_subring_embeddings :
    (Polynomial.cyclotomic 360 ℤ = phi360Poly ∧
      Irreducible (phi360Poly.map (Int.castRingHom ℚ)) ∧
      Nat.totient 360 = 96 ∧
      phi360Poly ∣ (X ^ 180 + 1) ∧
      phi360Poly ∣ (X ^ 360 - 1)) ∧
    (∀ {R : Type} [CommRing R] (x : R),
      x ^ 96 + x ^ 84 - x ^ 60 - x ^ 48 - x ^ 36 + x ^ 12 + 1 = 0 →
      x ^ 180 = -1 ∧ x ^ 360 = 1 ∧
      (x ^ 40) ^ 6 + (x ^ 40) ^ 3 + 1 = 0 ∧
      (x ^ 90) ^ 2 + 1 = 0 ∧
      (x ^ 45 + x ^ 315) ^ 2 = 2 ∧
      (x ^ 30 + x ^ 330) ^ 2 = 3 ∧
      (1 + 2 * (x ^ 72 + x ^ 288)) ^ 2 = 5 ∧
      (1 + x ^ 72 + x ^ 288) ^ 2 = (1 + x ^ 72 + x ^ 288) + 1 ∧
      (coxeterFacetReflection (x ^ 45 + x ^ 315))ᵀ * minkowskiEta R *
        coxeterFacetReflection (x ^ 45 + x ^ 315) = minkowskiEta R ∧
      (pellBoostSqrt2 (x ^ 45 + x ^ 315))ᵀ * minkowskiEta R *
        pellBoostSqrt2 (x ^ 45 + x ^ 315) = minkowskiEta R ∧
      (pellBoostSqrt5 (1 + 2 * (x ^ 72 + x ^ 288)))ᵀ * minkowskiEta R *
        pellBoostSqrt5 (1 + 2 * (x ^ 72 + x ^ 288)) = minkowskiEta R) ∧
    (zetaC 360 ^ 96 + zetaC 360 ^ 84 - zetaC 360 ^ 60 - zetaC 360 ^ 48 -
      zetaC 360 ^ 36 + zetaC 360 ^ 12 + 1 = 0) := by
  refine ⟨⟨cyclotomic_360_eq_phi360_and_irreducible.1,
    cyclotomic_360_eq_phi360_and_irreducible.2, by decide,
    phi360_dvd_x180_and_x360.1, phi360_dvd_x180_and_x360.2⟩, ?_, zeta360C_is_root_phi360⟩
  intro R _ x hPhi
  obtain ⟨h180, h360, hZ9, _, hI, hS2, hS3, hS5, hG⟩ :=
    universal_ring_embeddings_of_phi360_root x hPhi
  obtain ⟨hM1, hM2, hM3⟩ := minkowski_generators_exact _ _ hS2 hS5
  exact ⟨h180, h360, hZ9, hI, hS2, hS3, hS5, hG, hM1, hM2, hM3⟩

/-! ## Section 2: Unconditional Field-Theoretic Conductor Minimality Obstruction -/

/-- Membership in the `n`-th cyclotomic field `ℚ(ζ_n) = ℚ[ζ_n] ⊂ ℂ`. -/
def InCycField (n : ℕ) (α : ℂ) : Prop :=
  ∃ f : Polynomial ℚ, Polynomial.aeval (zetaC n) f = α

/-- Clearing denominators of any polynomial `f ∈ ℚ[X]` yields `d > 0` and `g ∈ ℤ[X]`
    with `C (d : ℚ) * f = g.map (algebraMap ℤ ℚ)`. -/
private lemma exists_clear_denom_poly (f : Polynomial ℚ) :
    ∃ (d : ℕ) (g : Polynomial ℤ), 0 < d ∧
      Polynomial.C (d : ℚ) * f = g.map (algebraMap ℤ ℚ) := by
  let d : ℕ := ∏ i ∈ f.support, (f.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (f.coeff i).pos
  have hd_dvd : ∀ i, (f.coeff i).den ∣ d := by
    intro i
    by_cases hi : i ∈ f.support
    · exact Finset.dvd_prod_of_mem _ hi
    · have h0 : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0]
      simp
  let g : Polynomial ℤ :=
    ∑ i ∈ f.support, Polynomial.monomial i ((f.coeff i).num * ((d / (f.coeff i).den : ℕ) : ℤ))
  refine ⟨d, g, hd_pos, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hk : k ∈ f.support
  · simp only [hk, ↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
    set q := f.coeff k
    have hdiv : (q.den : ℚ) * ((d / q.den : ℕ) : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' (hd_dvd k)
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    calc (d : ℚ) * q = (q.den : ℚ) * ((d / q.den : ℕ) : ℚ) * q := by rw [hdiv]
      _ = (q * (q.den : ℚ)) * ((d / q.den : ℕ) : ℚ) := by ring
      _ = (q.num : ℚ) * ((d / q.den : ℕ) : ℚ) := by rw [hmul]
  · have h0 : f.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    simp [hk, h0]

/-- Helper: `r ≡ a [MOD m]` and `Nat.Coprime a m` implies `Nat.Coprime r m`. -/
private lemma coprime_of_modEq {r a m : ℕ} (hmod : r ≡ a [MOD m]) (hcop : Nat.Coprime a m) :
    Nat.Coprime r m := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  calc r.gcd m = m.gcd r := Nat.gcd_comm r m
    _ = (r % m).gcd m := Nat.gcd_rec m r
    _ = (a % m).gcd m := by rw [hmod]
    _ = m.gcd a := (Nat.gcd_rec m a).symm
    _ = a.gcd m := Nat.gcd_comm m a
    _ = 1 := hcop

/-- Finite-field specialization lemma: if `Q ∈ ℤ[X]` vanishes at `ζ_n` (`n ≥ 1`), then there exists
    a positive integer `D > 0` such that for EVERY prime `p > D` with `n ∣ (p - 1)`, `Q` has a root
    in `ZMod p` (namely any primitive `n`-th root of unity in `(ZMod p)ˣ`). -/
private lemma exists_zmod_root_of_eval_zetaC_eq_zero {n : ℕ} (hn : 0 < n) (Q : Polynomial ℤ)
    (hQ : Polynomial.aeval (zetaC n) Q = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ (p : ℕ), Nat.Prime p → D < p → n ∣ (p - 1) →
      ∃ ξ : ZMod p, (Q.map (Int.castRingHom (ZMod p))).eval ξ = 0 := by
  have hprim : IsPrimitiveRoot (zetaC n) n := by
    unfold zetaC
    simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.isPrimitiveRoot_exp n (Nat.ne_of_gt hn)
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hn
  have : NeZero ((n : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)⟩
  have hmin : minpoly ℚ (zetaC n) = Polynomial.cyclotomic n ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hQa : Polynomial.aeval (zetaC n) (Q.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    exact hQ
  have hdvdQ : Polynomial.cyclotomic n ℚ ∣ Q.map (algebraMap ℤ ℚ) := by
    rw [← hmin]
    exact minpoly.dvd ℚ (zetaC n) hQa
  rcases hdvdQ with ⟨H, hH⟩
  obtain ⟨D, Hint, hD_pos, hD_eq⟩ := exists_clear_denom_poly H
  have hIntEq : Polynomial.C (D : ℤ) * Q = Polynomial.cyclotomic n ℤ * Hint := by
    have hmap : (Polynomial.C (D : ℤ) * Q).map (algebraMap ℤ ℚ) =
        (Polynomial.cyclotomic n ℤ * Hint).map (algebraMap ℤ ℚ) := by
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_cyclotomic,
        ← hD_eq, hH]
      have hC : algebraMap ℤ ℚ (D : ℤ) = (D : ℚ) := by simp
      rw [hC]
      ring
    exact Polynomial.map_injective (algebraMap ℤ ℚ) (fun _ _ h => Int.cast_injective h) hmap
  refine ⟨D, hD_pos, ?_⟩
  intro p hp hDp hndvd
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers fun y => by
      obtain ⟨k, hk⟩ := hg y
      exact ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩
  let u : (ZMod p)ˣ := g ^ ((p - 1) / n)
  have hu_ord : orderOf u = n := by
    dsimp only [u]
    rw [orderOf_pow, hg_ord]
    have hmul : (p - 1) / n * n = p - 1 := Nat.div_mul_cancel hndvd
    have hdvd_k : (p - 1) / n ∣ p - 1 := ⟨n, hmul.symm⟩
    rw [Nat.gcd_eq_right hdvd_k]
    have hk_pos : 0 < (p - 1) / n :=
      Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hndvd) hn
    exact Nat.div_eq_of_eq_mul_left hk_pos (hmul.symm.trans (Nat.mul_comm _ _))
  have hu_prim : IsPrimitiveRoot (u : ZMod p) n := by
    refine ⟨?_, ?_⟩
    · calc (u : ZMod p) ^ n = ((u ^ n : (ZMod p)ˣ) : ZMod p) := (Units.val_pow_eq_pow_val u n).symm
        _ = ((1 : (ZMod p)ˣ) : ZMod p) := by rw [← hu_ord, pow_orderOf_eq_one]
        _ = 1 := Units.val_one
    · intro l hl
      have hu_l : u ^ l = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, hl]
      rw [← hu_ord]
      exact orderOf_dvd_of_pow_eq_one hu_l
  have hcyc_zero : (Polynomial.cyclotomic n (ZMod p)).eval (u : ZMod p) = 0 :=
    hu_prim.isRoot_cyclotomic hn
  have hMapped := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hIntEq
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_cyclotomic] at hMapped
  have hEval := congrArg (Polynomial.eval (u : ZMod p)) hMapped
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hcyc_zero, zero_mul] at hEval
  have hDne : ((D : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hD_pos hDp
  rcases mul_eq_zero.mp hEval with h1 | h2
  · exact absurd h1 hDne
  · exact ⟨(u : ZMod p), h2⟩

/-- Base prime-reduction obstruction for quadratic square roots: if `α ∈ ℚ(ζ_n)` satisfies `α² = k`
    (`k : ℤ`), then there exists `B > 0` such that for EVERY prime `p > B` with `n ∣ (p - 1)`,
    `(k : ZMod p)` is a square in `ZMod p`. -/
private lemma isSquare_zmod_of_inCycField_sq {n : ℕ} (hn : 0 < n) {α : ℂ} {k : ℤ}
    (hIn : InCycField n α) (hSq : α ^ 2 = (k : ℂ)) :
    ∃ B : ℕ, ∀ p : ℕ, Nat.Prime p → B < p → n ∣ (p - 1) → IsSquare (k : ZMod p) := by
  rcases hIn with ⟨f, hf⟩
  obtain ⟨d, g, hd_pos, hd_eq⟩ := exists_clear_denom_poly f
  let Q : Polynomial ℤ := g ^ 2 - Polynomial.C (k * (d : ℤ) ^ 2)
  have hQ : Polynomial.aeval (zetaC n) Q = 0 := by
    have hg_eval : Polynomial.aeval (zetaC n) g = (d : ℂ) * α := by
      have h1 := congrArg (Polynomial.aeval (zetaC n)) hd_eq
      rw [Polynomial.aeval_map_algebraMap] at h1
      simp only [map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast, hf] at h1
      exact h1.symm
    have hC_eval : Polynomial.aeval (zetaC n) (Polynomial.C (k * (d : ℤ) ^ 2)) =
        (k : ℂ) * (d : ℂ) ^ 2 := by
      simp
    simp only [Q, map_sub, map_pow, hg_eval, hC_eval]
    rw [mul_pow, hSq]
    ring
  obtain ⟨D, _, hD⟩ := exists_zmod_root_of_eval_zetaC_eq_zero hn Q hQ
  refine ⟨max d D, ?_⟩
  intro p hp hBp hndvd
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨ξ, hξ⟩ := hD p hp (lt_of_le_of_lt (le_max_right _ _) hBp) hndvd
  have hdp : d < p := lt_of_le_of_lt (le_max_left _ _) hBp
  have hd_ne : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hd_pos hdp
  have hξ' : ((g.map (Int.castRingHom (ZMod p))).eval ξ) ^ 2 = (k : ZMod p) * (d : ZMod p) ^ 2 := by
    have h0 : ((g.map (Int.castRingHom (ZMod p))).eval ξ) ^ 2 - (k : ZMod p) * (d : ZMod p) ^ 2 = 0 := by
      simpa [Q] using hξ
    exact sub_eq_zero.mp h0
  have hsq_eq : ((g.map (Int.castRingHom (ZMod p))).eval ξ / (d : ZMod p)) ^ 2 = (k : ZMod p) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hd_ne)]
    exact hξ'
  exact ⟨(g.map (Int.castRingHom (ZMod p))).eval ξ / (d : ZMod p), by rw [← sq, hsq_eq]⟩

/-- Unconditional field-theoretic obstruction `√2 ∈ ℚ(ζ_n) → 8 ∣ n`. -/
theorem dvd_eight_of_sqrt2_inCycField {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hIn : InCycField n α) (hSq : α ^ 2 = 2) : 8 ∣ n := by
  obtain ⟨B, hB⟩ := isSquare_zmod_of_inCycField_sq hn hIn (k := 2) (by simpa using hSq)
  by_contra hNot
  let a := n.factorization 2
  let m := n / 2 ^ a
  have h2pow_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hm_odd : ¬ (2 ∣ m) := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hn)
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn h2pow_dvd) (by positivity)
  have ha_lt3 : a < 3 := by
    by_contra hge
    have h8 : 2 ^ 3 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
    exact hNot (dvd_trans h8 h2pow_dvd)
  have hn_dvd_4m : n ∣ 4 * m := by
    have h1 : n = 2 ^ a * m := (Nat.mul_div_cancel' h2pow_dvd).symm
    have h2 : 2 ^ a ∣ 4 := by
      have hcases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases hcases with ha | ha | ha <;> rw [ha] <;> decide
    rw [h1]
    exact Nat.mul_dvd_mul_right h2 m
  have hcop : Nat.Coprime 8 m := by
    have h2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_odd
    simpa [show (8 : ℕ) = 2 ^ 3 by decide] using h2m.pow_left 3
  let r := (Nat.chineseRemainder hcop 5 1).val
  have hr8 : r ≡ 5 [MOD 8] := (Nat.chineseRemainder hcop 5 1).property.1
  have hrm : r ≡ 1 [MOD m] := (Nat.chineseRemainder hcop 5 1).property.2
  have hr_cop : Nat.Coprime r (8 * m) :=
    Nat.Coprime.mul_right (coprime_of_modEq hr8 (by decide)) (coprime_of_modEq hrm (Nat.coprime_one_left m))
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 2) (by positivity : 8 * m ≠ 0) hr_cop
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp8 : p ≡ 5 [MOD 8] := (hp_mod.of_dvd (dvd_mul_right 8 m)).trans hr8
  have hpm : p ≡ 1 [MOD m] := (hp_mod.of_dvd (dvd_mul_left m 8)).trans hrm
  have hp4 : 4 ∣ (p - 1) := by
    have h1 : p % 8 = 5 := hp8
    omega
  have hpm_dvd : m ∣ (p - 1) := (Nat.modEq_iff_dvd' hp_prime.one_lt.le).mp hpm.symm
  have h4m_dvd : 4 * m ∣ (p - 1) := by
    have hcop4m : Nat.Coprime 4 m := by
      have h2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_odd
      simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2m.pow_left 2
    exact hcop4m.mul_dvd_of_dvd_of_dvd hp4 hpm_dvd
  have hsq2 : IsSquare (2 : ZMod p) := by
    simpa using hB p hp_prime (lt_of_le_of_lt (le_max_left _ _) hp_gt) (dvd_trans hn_dvd_4m h4m_dvd)
  have hp_ne2 : p ≠ 2 := Nat.ne_of_gt (lt_of_le_of_lt (le_max_right _ _) hp_gt)
  have hmod8 := (ZMod.exists_sq_eq_two_iff hp_ne2).mp hsq2
  have hp8_val : p % 8 = 5 := hp8
  omega

/-- Unconditional field-theoretic obstruction `√5 ∈ ℚ(ζ_n) → 5 ∣ n`. -/
theorem dvd_five_of_sqrt5_inCycField {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hIn : InCycField n α) (hSq : α ^ 2 = 5) : 5 ∣ n := by
  obtain ⟨B, hB⟩ := isSquare_zmod_of_inCycField_sq hn hIn (k := 5) (by simpa using hSq)
  by_contra hNot
  have hcop : Nat.Coprime 5 n := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hNot
  let r := (Nat.chineseRemainder hcop 2 1).val
  have hr5 : r ≡ 2 [MOD 5] := (Nat.chineseRemainder hcop 2 1).property.1
  have hrn : r ≡ 1 [MOD n] := (Nat.chineseRemainder hcop 2 1).property.2
  have hr_cop : Nat.Coprime r (5 * n) :=
    Nat.Coprime.mul_right (coprime_of_modEq hr5 (by decide)) (coprime_of_modEq hrn (Nat.coprime_one_left n))
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 5) (by positivity : 5 * n ≠ 0) hr_cop
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp5 : p ≡ 2 [MOD 5] := (hp_mod.of_dvd (dvd_mul_right 5 n)).trans hr5
  have hpn : p ≡ 1 [MOD n] := (hp_mod.of_dvd (dvd_mul_left n 5)).trans hrn
  have hndvd : n ∣ (p - 1) := (Nat.modEq_iff_dvd' hp_prime.one_lt.le).mp hpn.symm
  have hsq5 : IsSquare (5 : ZMod p) := by
    simpa using hB p hp_prime (lt_of_le_of_lt (le_max_left _ _) hp_gt) hndvd
  have hp_gt5 : 5 < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hp_ne2 : p ≠ 2 := by omega
  have hp_ne5 : p ≠ 5 := by omega
  have h5_ne0 : ((5 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp_gt5
  have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 5) hp_ne2 (by decide) hp_ne5
  have hpow : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
    have : p / 2 * (5 / 2) = 2 * (p / 2) := by omega
    rw [this, pow_mul]; norm_num
  rw [hpow] at hqr
  have hleg_p5 : legendreSym 5 (p : ℤ) = legendreSym 5 2 := by
    rw [legendreSym.mod 5 (p : ℤ)]
    have hmodZ : (p : ℤ) % ((5 : ℕ) : ℤ) = 2 := by
      have hp5' : p % 5 = 2 := hp5
      omega
    rw [hmodZ]
  have hleg_25 : legendreSym 5 2 = -1 := by
    rw [legendreSym.at_two (by decide)]
    norm_num
  have hleg_5p_eq1 : legendreSym p (5 : ℕ) = 1 := by
    rw [legendreSym.eq_one_iff p (by simpa using h5_ne0)]
    simpa using hsq5
  rw [hleg_p5, hleg_25, hleg_5p_eq1] at hqr
  norm_num at hqr

/-- Unconditional field-theoretic obstruction `ζ_9 ∈ ℚ(ζ_n) → 9 ∣ n`. -/
theorem dvd_nine_of_zeta9_inCycField {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hIn : InCycField n α) (hPhi9 : α ^ 6 + α ^ 3 + 1 = 0) : 9 ∣ n := by
  rcases hIn with ⟨f, hf⟩
  obtain ⟨d, g, hd_pos, hd_eq⟩ := exists_clear_denom_poly f
  let Q : Polynomial ℤ :=
    g ^ 6 + Polynomial.C ((d : ℤ) ^ 3) * g ^ 3 + Polynomial.C ((d : ℤ) ^ 6)
  have hQ : Polynomial.aeval (zetaC n) Q = 0 := by
    have hg_eval : Polynomial.aeval (zetaC n) g = (d : ℂ) * α := by
      have h1 := congrArg (Polynomial.aeval (zetaC n)) hd_eq
      rw [Polynomial.aeval_map_algebraMap] at h1
      simp only [map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast, hf] at h1
      exact h1.symm
    have hQ_eval : Polynomial.aeval (zetaC n) Q =
        ((d : ℂ) * α) ^ 6 + (d : ℂ) ^ 3 * ((d : ℂ) * α) ^ 3 + (d : ℂ) ^ 6 := by
      simp [Q, hg_eval]
    rw [hQ_eval]
    calc
      ((d : ℂ) * α) ^ 6 + (d : ℂ) ^ 3 * ((d : ℂ) * α) ^ 3 + (d : ℂ) ^ 6
          = (d : ℂ) ^ 6 * (α ^ 6 + α ^ 3 + 1) := by ring
      _ = 0 := by rw [hPhi9, mul_zero]
  obtain ⟨D, _, hD⟩ := exists_zmod_root_of_eval_zetaC_eq_zero hn Q hQ
  by_contra hNot
  let b := n.factorization 3
  let m := n / 3 ^ b
  have h3pow_dvd : 3 ^ b ∣ n := Nat.ordProj_dvd n 3
  have hm_not3 : ¬ (3 ∣ m) := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) (Nat.ne_of_gt hn)
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn h3pow_dvd) (by positivity)
  have hb_lt2 : b < 2 := by
    by_contra hge
    have h9 : 3 ^ 2 ∣ 3 ^ b := Nat.pow_dvd_pow 3 (by omega)
    exact hNot (dvd_trans h9 h3pow_dvd)
  have hn_dvd_3m : n ∣ 3 * m := by
    have h1 : n = 3 ^ b * m := (Nat.mul_div_cancel' h3pow_dvd).symm
    have h2 : 3 ^ b ∣ 3 := by
      have hcases : b = 0 ∨ b = 1 := by omega
      rcases hcases with hb | hb <;> rw [hb] <;> decide
    rw [h1]
    exact Nat.mul_dvd_mul_right h2 m
  have hcop : Nat.Coprime 9 m := by
    have h3m : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm_not3
    simpa [show (9 : ℕ) = 3 ^ 2 by decide] using h3m.pow_left 2
  let r := (Nat.chineseRemainder hcop 4 1).val
  have hr9 : r ≡ 4 [MOD 9] := (Nat.chineseRemainder hcop 4 1).property.1
  have hrm : r ≡ 1 [MOD m] := (Nat.chineseRemainder hcop 4 1).property.2
  have hr_cop : Nat.Coprime r (9 * m) :=
    Nat.Coprime.mul_right (coprime_of_modEq hr9 (by decide)) (coprime_of_modEq hrm (Nat.coprime_one_left m))
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max (max d D) 3) (by positivity : 9 * m ≠ 0) hr_cop
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp9 : p ≡ 4 [MOD 9] := (hp_mod.of_dvd (dvd_mul_right 9 m)).trans hr9
  have hpm : p ≡ 1 [MOD m] := (hp_mod.of_dvd (dvd_mul_left m 9)).trans hrm
  have hp3 : 3 ∣ (p - 1) := by
    have h1 : p % 9 = 4 := hp9
    omega
  have hpm_dvd : m ∣ (p - 1) := (Nat.modEq_iff_dvd' hp_prime.one_lt.le).mp hpm.symm
  have h3m_dvd : 3 * m ∣ (p - 1) := by
    have hcop3m : Nat.Coprime 3 m :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm_not3
    exact hcop3m.mul_dvd_of_dvd_of_dvd hp3 hpm_dvd
  have hDp : D < p := lt_of_le_of_lt (le_trans (le_max_right d D) (le_max_left _ _)) hp_gt
  have hdp : d < p := lt_of_le_of_lt (le_trans (le_max_left d D) (le_max_left _ _)) hp_gt
  have hp3gt : 3 < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  obtain ⟨ξ, hξ⟩ := hD p hp_prime hDp (dvd_trans hn_dvd_3m h3m_dvd)
  have hd_ne : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hd_pos hdp
  let β : ZMod p := (g.map (Int.castRingHom (ZMod p))).eval ξ / (d : ZMod p)
  have hβ_phi9 : β ^ 6 + β ^ 3 + 1 = 0 := by
    have hξ' : ((g.map (Int.castRingHom (ZMod p))).eval ξ) ^ 6 +
        (d : ZMod p) ^ 3 * ((g.map (Int.castRingHom (ZMod p))).eval ξ) ^ 3 +
        (d : ZMod p) ^ 6 = 0 := by
      simpa [Q] using hξ
    have hd6 : (d : ZMod p) ^ 6 ≠ 0 := pow_ne_zero 6 hd_ne
    have hmul : (d : ZMod p) ^ 6 * (β ^ 6 + β ^ 3 + 1) = 0 := by
      simp only [β]
      field_simp [hd_ne]
      linear_combination hξ'
    exact (mul_eq_zero.mp hmul).resolve_left hd6
  have hβ9 : β ^ 9 = 1 := by
    have h1 : β ^ 9 - 1 = (β ^ 3 - 1) * (β ^ 6 + β ^ 3 + 1) := by ring
    rw [hβ_phi9, mul_zero] at h1
    exact sub_eq_zero.mp h1
  have hβ3_ne1 : β ^ 3 ≠ 1 := by
    intro h3
    rw [show β ^ 6 = (β ^ 3) ^ 2 by ring, h3] at hβ_phi9
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hβ_phi9
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3gt ((ZMod.natCast_eq_zero_iff 3 p).mp h3z)
  have hβ_ne0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ9
    norm_num at hβ9
  have hord9 : orderOf β = 9 := by
    have hdvd : orderOf β ∣ 9 := orderOf_dvd_of_pow_eq_one hβ9
    have hne1 : orderOf β ≠ 1 := by
      intro h1
      have hβ1 : β = 1 := orderOf_eq_one_iff.mp h1
      exact hβ3_ne1 (by rw [hβ1]; norm_num)
    have hne3 : orderOf β ≠ 3 := by
      intro h3
      exact hβ3_ne1 (by rw [← h3]; exact pow_orderOf_eq_one β)
    have hcases : orderOf β = 1 ∨ orderOf β = 3 ∨ orderOf β = 9 := by
      have : orderOf β ∈ Nat.divisors 9 := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
      have hdiv9 : Nat.divisors 9 = {1, 3, 9} := by decide
      rw [hdiv9] at this
      simpa using this
    rcases hcases with h | h | h
    · exact absurd h hne1
    · exact absurd h hne3
    · exact h
  have hunit_ord : orderOf (Units.mk0 β hβ_ne0) = 9 := by
    rw [← orderOf_units, Units.val_mk0, hord9]
  have h9_dvd : 9 ∣ (p - 1) := by
    have h1 := orderOf_dvd_card (x := Units.mk0 β hβ_ne0)
    rw [hunit_ord, ZMod.card_units_eq_totient, Nat.totient_prime hp_prime] at h1
    exact h1
  have hp9_val : p % 9 = 4 := hp9
  omega

private lemma not_isSquare_three_zmod5 : ¬ IsSquare (3 : ZMod 5) := by decide

/-- Concrete prime witnesses ruling out the three maximal proper divisors `72`, `180`, `120` of `360`. -/
private theorem concrete_divisor_obstruction_witnesses :
    (Nat.Prime 73 ∧ 72 ∣ (73 - 1) ∧ ¬ IsSquare (5 : ZMod 73)) ∧
    (Nat.Prime 181 ∧ 180 ∣ (181 - 1) ∧ ¬ IsSquare (2 : ZMod 181)) ∧
    (Nat.Prime 241 ∧ 120 ∣ (241 - 1) ∧ ¬ (9 ∣ (241 - 1))) := by
  have hp73 : Nat.Prime 73 := by norm_num
  have hp181 : Nat.Prime 181 := by norm_num
  have hp241 : Nat.Prime 241 := by norm_num
  refine ⟨⟨hp73, by decide, ?_⟩, ⟨hp181, by decide, ?_⟩,
    ⟨hp241, by decide, by decide⟩⟩
  · have : Fact (Nat.Prime 73) := ⟨hp73⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    intro hsq
    have h5ne : (((5 : ℕ) : ℤ) : ZMod 73) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      norm_num
    have hleg : legendreSym 73 ((5 : ℕ) : ℤ) = 1 :=
      (legendreSym.eq_one_iff 73 h5ne).mpr (by simpa using hsq)
    have hqr := legendreSym.quadratic_reciprocity (p := 73) (q := 5) (by decide) (by decide) (by decide)
    have h5 : legendreSym 5 ((73 : ℕ) : ℤ) = legendreSym 5 3 := by
      rw [legendreSym.mod 5 ((73 : ℕ) : ℤ)]; norm_num
    have h35 : legendreSym 5 3 = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      exact not_isSquare_three_zmod5
    rw [h5, h35, hleg] at hqr
    norm_num at hqr
  · have : Fact (Nat.Prime 181) := ⟨hp181⟩
    rw [ZMod.exists_sq_eq_two_iff (by decide)]
    decide

/-- Headline Theorem 2: Unconditional Field-Theoretic Conductor Minimality Obstruction.
    For EVERY `n ≥ 1`, if `ℚ(ζ_n)` contains simultaneously a primitive 9th root of unity (`ζ_9`),
    `√2`, and `√5`, then `9 ∣ n`, `8 ∣ n`, and `5 ∣ n`, hence `360 ∣ n` and `φ(n) ≥ φ(360) = 96`.
    Also exhibits concrete finite-field prime witnesses ruling out `72`, `180`, and `120`.

    Scope: Unconditional over all positive integers `n ≥ 1` using Dirichlet's theorem on primes in
    arithmetic progressions, quadratic reciprocity, and finite-field cyclic unit groups.
    Does not prove: Non-abelian number-field embeddings outside cyclotomic extensions. -/
theorem thm_c360_conductor_minimality_obstruction :
    (∀ (n : ℕ), 0 < n →
      (∃ α9 : ℂ, InCycField n α9 ∧ α9 ^ 6 + α9 ^ 3 + 1 = 0) →
      (∃ α2 : ℂ, InCycField n α2 ∧ α2 ^ 2 = 2) →
      (∃ α5 : ℂ, InCycField n α5 ∧ α5 ^ 2 = 5) →
      9 ∣ n ∧ 8 ∣ n ∧ 5 ∣ n ∧ 360 ∣ n ∧ 96 ≤ Nat.totient n) ∧
    (Nat.Prime 73 ∧ 72 ∣ (73 - 1) ∧ ¬ IsSquare (5 : ZMod 73)) ∧
    (Nat.Prime 181 ∧ 180 ∣ (181 - 1) ∧ ¬ IsSquare (2 : ZMod 181)) ∧
    (Nat.Prime 241 ∧ 120 ∣ (241 - 1) ∧ ¬ (9 ∣ (241 - 1))) := by
  refine ⟨?_, concrete_divisor_obstruction_witnesses.1, concrete_divisor_obstruction_witnesses.2.1,
    concrete_divisor_obstruction_witnesses.2.2⟩
  intro n hn ⟨α9, hIn9, h9⟩ ⟨α2, hIn2, h2⟩ ⟨α5, hIn5, h5⟩
  have hd9 : 9 ∣ n := dvd_nine_of_zeta9_inCycField hn hIn9 h9
  have hd8 : 8 ∣ n := dvd_eight_of_sqrt2_inCycField hn hIn2 h2
  have hd5 : 5 ∣ n := dvd_five_of_sqrt5_inCycField hn hIn5 h5
  have hd72 : 72 ∣ n := (by decide : Nat.Coprime 9 8).mul_dvd_of_dvd_of_dvd hd9 hd8
  have hd360 : 360 ∣ n := (by decide : Nat.Coprime 72 5).mul_dvd_of_dvd_of_dvd hd72 hd5
  have hphi_dvd : Nat.totient 360 ∣ Nat.totient n := Nat.totient_dvd_of_dvd hd360
  have hphi_pos : 0 < Nat.totient n := Nat.totient_pos.mpr hn
  have hphi_ge : 96 ≤ Nat.totient n := by
    have h360 : Nat.totient 360 = 96 := by decide
    rw [← h360]
    exact Nat.le_of_dvd hphi_pos hphi_dvd
  exact ⟨hd9, hd8, hd5, hd360, hphi_ge⟩

/-! ## Section 3: `SL(2, ℤ)` Elliptic Fixed-Point Stationarity and Poincaré-Disk Cayley Linearization -/

/-- Exact complex cube root of unity `ω = -1/2 + i √3 / 2 ∈ ℂ`. -/
noncomputable def omegaC : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

/-- Exact conjugate cube root of unity `ω² = conj(ω) = -1/2 - i √3 / 2 ∈ ℂ`. -/
noncomputable def omegaSqC : ℂ :=
  ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩

private theorem sqrt3_sq_R : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

private theorem omegaC_sq : omegaC ^ 2 = omegaSqC := by
  apply Complex.ext <;> simp [omegaC, omegaSqC, sq] <;> nlinarith [sqrt3_sq_R]

private theorem omegaC_cube : omegaC ^ 3 = 1 := by
  rw [show omegaC ^ 3 = omegaC ^ 2 * omegaC by ring, omegaC_sq]
  apply Complex.ext <;> simp [omegaC, omegaSqC] <;> nlinarith [sqrt3_sq_R]

private theorem omegaC_sum : 1 + omegaC + omegaC ^ 2 = 0 := by
  rw [omegaC_sq]
  apply Complex.ext <;> (simp [omegaC, omegaSqC]; try ring)

private theorem omegaC_conj : star omegaC = omegaSqC := by
  apply Complex.ext <;> simp [omegaC, omegaSqC]

private theorem omegaC_add_one_ne_zero : omegaC + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [omegaC] at hre
  norm_num at hre

/-- `SL(2, ℤ)` elliptic generator `S(τ) = -1 / τ`. -/
noncomputable def mobiusS (τ : ℂ) : ℂ := -1 / τ

/-- `SL(2, ℤ)` order-3 elliptic generator `(ST)(τ) = -1 / (τ + 1)`. -/
noncomputable def mobiusST (τ : ℂ) : ℂ := -1 / (τ + 1)

/-- Exact Poincaré-disk Cayley coordinate `u(τ) = (τ - ω) / (τ - conj(ω))` centered at `τ = ω`. -/
noncomputable def poincareU (τ : ℂ) : ℂ := (τ - omegaC) / (τ - omegaSqC)

/-- Exact inverse Cayley map `τ(u) = (ω - conj(ω) · u) / (1 - u)`. -/
noncomputable def tauFromU (u : ℂ) : ℂ := (omegaC - omegaSqC * u) / (1 - u)

/-- Standard `SL(2, ℤ)` matrices `S`, `T`, and `ST`. -/
def sl2S : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![1, 0]]
def sl2T : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
def sl2ST : Matrix (Fin 2) (Fin 2) ℤ := sl2S * sl2T

private theorem sl2_elliptic_relations :
    sl2S * sl2S = -1 ∧ sl2ST * sl2ST * sl2ST = -1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2S, sl2T, sl2ST, Matrix.mul_apply, Fin.sum_univ_two])

private theorem mobiusS_fixed_and_deriv :
    mobiusS Complex.I = Complex.I ∧ HasDerivAt mobiusS (-1 : ℂ) Complex.I := by
  refine ⟨?_, ?_⟩
  · simp [mobiusS]
  · have hd := (hasDerivAt_const Complex.I (-1 : ℂ)).div (hasDerivAt_id Complex.I) Complex.I_ne_zero
    have hfun : mobiusS = (fun _ : ℂ => (-1 : ℂ)) / id := rfl
    rw [hfun]
    convert hd using 1
    simp [Complex.I_sq]

private theorem mobiusST_fixed_and_deriv :
    mobiusST omegaC = omegaC ∧ HasDerivAt mobiusST (omegaC ^ 2) omegaC := by
  have h1 : omegaC + 1 = -omegaC ^ 2 := by linear_combination omegaC_sum
  have hc : omegaC ^ 3 = 1 := omegaC_cube
  refine ⟨?_, ?_⟩
  · unfold mobiusST
    rw [div_eq_iff omegaC_add_one_ne_zero, h1]
    linear_combination hc
  · have hlin : HasDerivAt (fun τ : ℂ => τ + 1) (1 : ℂ) omegaC :=
      (hasDerivAt_id omegaC).add_const (1 : ℂ)
    have hd := (hasDerivAt_const omegaC (-1 : ℂ)).div hlin omegaC_add_one_ne_zero
    have hfun : mobiusST = (fun _ : ℂ => (-1 : ℂ)) / (fun τ : ℂ => τ + 1) := rfl
    rw [hfun]
    convert hd using 1
    have hsq : (omegaC + 1) ^ 2 = omegaC := by
      rw [h1]; linear_combination omegaC * hc
    rw [hsq]
    have hne : omegaC ≠ 0 := by
      intro h; rw [h] at hc; norm_num at hc
    field_simp [hne]
    linear_combination hc

/-- Exact elliptic fixed-point stationarity: if `V : ℂ → ℝ` is real-differentiable at `τ = i`
    with `V(S(τ)) = V(τ)` on a neighborhood of `i`, then its real Fréchet derivative vanishes. -/
theorem stationary_at_i_of_S_invariant {V : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    (hDiff : HasFDerivAt V L Complex.I)
    (hInv : ∀ᶠ τ in nhds Complex.I, V (mobiusS τ) = V τ) :
    L = 0 := by
  have hS_fderiv := mobiusS_fixed_and_deriv.2.hasFDerivAt.restrictScalars ℝ
  have hD' : HasFDerivAt V L (mobiusS Complex.I) := by
    rw [mobiusS_fixed_and_deriv.1]; exact hDiff
  have hComp := hD'.comp Complex.I hS_fderiv
  have hCompEq : HasFDerivAt (V ∘ mobiusS) L Complex.I := hDiff.congr_of_eventuallyEq hInv
  have hLEq := hComp.unique hCompEq
  ext v
  have hv : L (-v) = L v := by
    have h0 := congrArg (fun f : ℂ →L[ℝ] ℝ => f v) hLEq
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul] using h0
  rw [map_neg] at hv
  simp only [zero_apply]
  linarith

/-- Exact elliptic fixed-point stationarity: if `V : ℂ → ℝ` is real-differentiable at `τ = ω`
    with `V((ST)(τ)) = V(τ)` on a neighborhood of `ω`, then its real Fréchet derivative vanishes. -/
theorem stationary_at_omega_of_ST_invariant {V : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    (hDiff : HasFDerivAt V L omegaC)
    (hInv : ∀ᶠ τ in nhds omegaC, V (mobiusST τ) = V τ) :
    L = 0 := by
  have hST_fderiv := mobiusST_fixed_and_deriv.2.hasFDerivAt.restrictScalars ℝ
  have hD' : HasFDerivAt V L (mobiusST omegaC) := by
    rw [mobiusST_fixed_and_deriv.1]; exact hDiff
  have hComp := hD'.comp omegaC hST_fderiv
  have hCompEq : HasFDerivAt (V ∘ mobiusST) L omegaC := hDiff.congr_of_eventuallyEq hInv
  have hLEq := hComp.unique hCompEq
  have hStep : ∀ v : ℂ, L (omegaC ^ 2 * v) = L v := by
    intro v
    have hv := congrArg (fun f : ℂ →L[ℝ] ℝ => f v) hLEq
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm] using hv
  ext v
  have h1 : L (omegaC ^ 2 * v) = L v := hStep v
  have h2 : L (omegaC * v) = L v := by
    have hstep2 := hStep (omegaC ^ 2 * v)
    have hpow : omegaC ^ 2 * (omegaC ^ 2 * v) = omegaC * v := by
      linear_combination omegaC * v * omegaC_cube
    rw [hpow, h1] at hstep2
    exact hstep2
  have hsum : L v + L (omegaC * v) + L (omegaC ^ 2 * v) = 0 := by
    rw [← map_add, ← map_add]
    have hzero : v + omegaC * v + omegaC ^ 2 * v = 0 := by
      linear_combination v * omegaC_sum
    rw [hzero, map_zero]
  simp only [zero_apply]
  linarith

/-- Exact Poincaré-disk Cayley linearization `u((ST)(τ)) = ω² u(τ)` and inverse identity. -/
theorem poincareU_linearizes_ST (τ : ℂ) (hτ1 : τ + 1 ≠ 0) (hτw : τ - omegaSqC ≠ 0) :
    poincareU (mobiusST τ) = omegaC ^ 2 * poincareU τ := by
  have hST_ne : mobiusST τ - omegaSqC ≠ 0 := by
    intro h0
    unfold mobiusST at h0
    have hm : -1 = omegaSqC * (τ + 1) := by
      have := sub_eq_zero.mp h0
      exact (div_eq_iff hτ1).mp this
    have hω_sq_ne : omegaSqC ≠ 0 := by
      rw [← omegaC_sq]
      intro hz
      have h3 := congrArg (· * omegaC) hz
      rw [show omegaC ^ 2 * omegaC = omegaC ^ 3 by ring, omegaC_cube, zero_mul] at h3
      norm_num at h3
    have hτ_eq : τ = omegaSqC := by
      have h1 : omegaSqC * (τ - omegaSqC) = 0 := by
        have hws : omegaSqC ^ 2 = omegaC := by
          rw [← omegaC_sq]; linear_combination omegaC * omegaC_cube
        have hsum : 1 + omegaC + omegaSqC = 0 := by rw [← omegaC_sq]; exact omegaC_sum
        linear_combination -hm - hws - hsum
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hω_sq_ne)
    exact hτw (sub_eq_zero.mpr hτ_eq)
  unfold poincareU mobiusST
  have h1 : (-1 / (τ + 1) - omegaC) = (-omegaC * (τ - omegaC)) / (τ + 1) := by
    field_simp [hτ1]
    linear_combination -omegaC_sum
  have h2 : (-1 / (τ + 1) - omegaSqC) = (-omegaSqC * (τ - omegaSqC)) / (τ + 1) := by
    have hsum : 1 + omegaC + omegaSqC = 0 := by rw [← omegaC_sq]; exact omegaC_sum
    have hws : omegaSqC ^ 2 = omegaC := by
      rw [← omegaC_sq]; linear_combination omegaC * omegaC_cube
    field_simp [hτ1]
    linear_combination -hsum - hws
  rw [h1, h2]
  have hω_sq_ne : omegaSqC ≠ 0 := by
    rw [← omegaC_sq]
    intro hz
    have h3 := congrArg (· * omegaC) hz
    rw [show omegaC ^ 2 * omegaC = omegaC ^ 3 by ring, omegaC_cube, zero_mul] at h3
    norm_num at h3
  field_simp [hτ1, hτw, hω_sq_ne]
  rw [← omegaC_sq]
  linear_combination omegaC * (τ - omegaC) * omegaC_cube.symm

/-- Headline Theorem 3: `SL(2, ℤ)` elliptic generator orders, exact elliptic fixed-point stationarity
    at `τ = i` and `τ = ω`, and exact Poincaré-disk Cayley linearization `u(ST(τ)) = ω² u(τ)`.

    Scope: Holds for EVERY real-differentiable locally `S`- or `ST`-invariant potential `V : ℂ → ℝ`
    and every `τ ∈ ℂ \ {-1, conj(ω)}`.
    Does not prove: Global existence of a minimum in the fundamental domain without boundary growth. -/
theorem thm_c360_elliptic_fixed_point_stationarity_and_cayley_linearization :
    (sl2S * sl2S = -1 ∧ sl2ST * sl2ST * sl2ST = -1) ∧
    (mobiusS Complex.I = Complex.I ∧ mobiusST omegaC = omegaC) ∧
    (∀ (V : ℂ → ℝ) (L : ℂ →L[ℝ] ℝ),
      HasFDerivAt V L Complex.I → (∀ᶠ τ in nhds Complex.I, V (mobiusS τ) = V τ) → L = 0) ∧
    (∀ (V : ℂ → ℝ) (L : ℂ →L[ℝ] ℝ),
      HasFDerivAt V L omegaC → (∀ᶠ τ in nhds omegaC, V (mobiusST τ) = V τ) → L = 0) ∧
    (∀ τ : ℂ, τ + 1 ≠ 0 → τ - omegaSqC ≠ 0 → poincareU (mobiusST τ) = omegaC ^ 2 * poincareU τ) :=
  ⟨sl2_elliptic_relations, ⟨mobiusS_fixed_and_deriv.1, mobiusST_fixed_and_deriv.1⟩,
   fun _ _ hD hI => stationary_at_i_of_S_invariant hD hI,
   fun _ _ hD hI => stationary_at_omega_of_ST_invariant hD hI,
   poincareU_linearizes_ST⟩

/-! ## Section 4: Exact `ℤ_3`-Isotropic Hessian and Degree-`4` Poincaré-Disk Normal Form -/

/-- General real polynomial of degree `≤ 4` on `ℂ ≃ ℝ²` (`u = x + i y`), storing all 15 real
    Taylor coefficients `(c0, a1, b1, a20, a11, a02, a30, a21, a12, a03, a40, a31, a22, a13, a04)`. -/
structure RealPolyDeg4 where
  c0 : ℝ
  a1 : ℝ
  b1 : ℝ
  a20 : ℝ
  a11 : ℝ
  a02 : ℝ
  a30 : ℝ
  a21 : ℝ
  a12 : ℝ
  a03 : ℝ
  a40 : ℝ
  a31 : ℝ
  a22 : ℝ
  a13 : ℝ
  a04 : ℝ

/-- Evaluates a general real degree-`≤ 4` polynomial at `u = (x, y) ∈ ℝ²`. -/
def RealPolyDeg4.eval (P : RealPolyDeg4) (x y : ℝ) : ℝ :=
  P.c0 +
  P.a1 * x + P.b1 * y +
  P.a20 * x ^ 2 + P.a11 * x * y + P.a02 * y ^ 2 +
  P.a30 * x ^ 3 + P.a21 * x ^ 2 * y + P.a12 * x * y ^ 2 + P.a03 * y ^ 3 +
  P.a40 * x ^ 4 + P.a31 * x ^ 3 * y + P.a22 * x ^ 2 * y ^ 2 + P.a13 * x * y ^ 3 + P.a04 * y ^ 4

/-- Action of linear `ℤ_3` rotation `u ↦ ω u` on `(x, y) ∈ ℝ²`:
    `x' = -(1/2) x - (√3 / 2) y`, `y' = (√3 / 2) x - (1/2) y`. -/
noncomputable def z3RotX (x y : ℝ) : ℝ := -(1 / 2 : ℝ) * x - (Real.sqrt 3 / 2) * y
noncomputable def z3RotY (x y : ℝ) : ℝ := (Real.sqrt 3 / 2) * x - (1 / 2 : ℝ) * y

/-- Normal-form `ℤ_3`-invariant degree-`≤ 4` potential
    `V_0 + m_u² (x² + y²) + c3r (x³ - 3 x y²) + c3i (3 x² y - y³) + c4 (x² + y²)²`. -/
def z3NormalForm (V0 mSq c3r c3i c4 x y : ℝ) : ℝ :=
  V0 + mSq * (x ^ 2 + y ^ 2) + c3r * (x ^ 3 - 3 * x * y ^ 2) +
    c3i * (3 * x ^ 2 * y - y ^ 3) + c4 * (x ^ 2 + y ^ 2) ^ 2

private theorem z3NormalForm_invariant (V0 mSq c3r c3i c4 x y : ℝ) :
    z3NormalForm V0 mSq c3r c3i c4 (z3RotX x y) (z3RotY x y) =
      z3NormalForm V0 mSq c3r c3i c4 x y := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3, mul_comm]
  have hR2 : z3RotX x y ^ 2 + z3RotY x y ^ 2 = x ^ 2 + y ^ 2 := by
    unfold z3RotX z3RotY
    ring_nf; simp only [hs3]; ring
  have hRe3 : z3RotX x y ^ 3 - 3 * z3RotX x y * z3RotY x y ^ 2 = x ^ 3 - 3 * x * y ^ 2 := by
    unfold z3RotX z3RotY
    ring_nf; simp only [hs3_3, hs3]; ring
  have hIm3 : 3 * z3RotX x y ^ 2 * z3RotY x y - z3RotY x y ^ 3 = 3 * x ^ 2 * y - y ^ 3 := by
    unfold z3RotX z3RotY
    ring_nf; simp only [hs3_3, hs3]; ring
  unfold z3NormalForm
  rw [hR2, hRe3, hIm3]

private lemma z3_deg4_hom_coeffs (a40 a31 a22 a13 a04 : ℝ)
    (hInv4 : ∀ x y : ℝ,
      a40 * z3RotX x y ^ 4 + a31 * z3RotX x y ^ 3 * z3RotY x y +
        a22 * z3RotX x y ^ 2 * z3RotY x y ^ 2 + a13 * z3RotX x y * z3RotY x y ^ 3 +
        a04 * z3RotY x y ^ 4 =
      a40 * x ^ 4 + a31 * x ^ 3 * y + a22 * x ^ 2 * y ^ 2 + a13 * x * y ^ 3 + a04 * y ^ 4) :
    a40 = a04 ∧ a22 = 2 * a40 ∧ a31 = 0 ∧ a13 = 0 := by
  set s : ℝ := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd4_10 := hInv4 1 0
  have hd4_01 := hInv4 0 1
  have hd4_11 := hInv4 1 1
  have hd4_1m1 := hInv4 1 (-1)
  have hd4_21 := hInv4 2 1
  dsimp only [z3RotX, z3RotY] at hd4_10 hd4_01 hd4_11 hd4_1m1 hd4_21
  have h4_10 : -15 * a40 - s * a31 + 3 * a22 - 3 * s * a13 + 9 * a04 = 0 := by
    linear_combination 16 * hd4_10 - (a22 - s * a13 + (3 + s ^ 2) * a04) * hs2
  have h4_01 : 9 * a40 + 3 * s * a31 + 3 * a22 + s * a13 - 15 * a04 = 0 := by
    linear_combination 16 * hd4_01 - ((3 + s ^ 2) * a40 + s * a31 + a22) * hs2
  have h4_11 : (12 + 16 * s) * a40 + (-24 - 4 * s) * a31 - 12 * a22 +
      (-24 + 4 * s) * a13 + (12 - 16 * s) * a04 = 0 := by
    linear_combination 16 * hd4_11 -
      ((9 + 4 * s + s ^ 2) * a40 + (-3 - 2 * s - s ^ 2) * a31 + (1 + s ^ 2) * a22 +
        (-3 + 2 * s - s ^ 2) * a13 + (9 - 4 * s + s ^ 2) * a04) * hs2
  have h4_1m1 : (12 - 16 * s) * a40 + (24 - 4 * s) * a31 - 12 * a22 +
      (24 + 4 * s) * a13 + (12 + 16 * s) * a04 = 0 := by
    linear_combination 16 * hd4_1m1 -
      ((9 - 4 * s + s ^ 2) * a40 + (3 - 2 * s + s ^ 2) * a31 + (1 + s ^ 2) * a22 +
        (3 + 2 * s + s ^ 2) * a13 + (9 + 4 * s + s ^ 2) * a04) * hs2
  have h4_21 : (-159 + 56 * s) * a40 + (-192 - 37 * s) * a31 + (-21 + 24 * s) * a22 +
      (-48 - 23 * s) * a13 + (201 - 104 * s) * a04 = 0 := by
    linear_combination 16 * hd4_21 -
      ((27 + 8 * s + s ^ 2) * a40 + (-24 - 11 * s - 2 * s ^ 2) * a31 +
        (13 + 12 * s + 4 * s ^ 2) * a22 + (-6 - 4 * s - 8 * s ^ 2) * a13 +
        (72 - 32 * s + 16 * s ^ 2) * a04) * hs2
  have h4_diff1 : -24 * (a40 - a04) - 4 * s * (a31 + a13) = 0 := by linarith
  have h4_diff2 : 32 * s * (a40 - a04) - 48 * (a31 + a13) = 0 := by linarith
  have h31_add_13 : a31 + a13 = 0 := by
    have hcomb : -48 * (a31 + a13) = 0 := by
      linear_combination s * h4_diff1 + (3 / 4 : ℝ) * h4_diff2 + 4 * (a31 + a13) * hs2
    linarith
  have ha40 : a40 = a04 := by
    have hcomb : -24 * (a40 - a04) = 0 := by
      linear_combination h4_diff1 + 4 * s * h31_add_13
    linarith
  have h13_eq : a13 = -a31 := by linarith
  have hrel_22 : 3 * (a22 - 2 * a40) = -2 * s * a31 := by
    rw [ha40, h13_eq] at h4_10
    linarith
  have h21_red : (-21 + 24 * s) * (a22 - 2 * a40) + (-144 - 14 * s) * a31 = 0 := by
    rw [ha40, h13_eq] at h4_21
    linarith
  have ha31 : a31 = 0 := by
    have hcomb : -576 * a31 = 0 := by
      linear_combination 3 * h21_red - (-21 + 24 * s) * hrel_22 + 48 * a31 * hs2
    linarith
  have ha13 : a13 = 0 := by linarith
  have ha22 : a22 = 2 * a40 := by
    rw [ha31] at hrel_22
    linarith
  exact ⟨ha40, ha22, ha31, ha13⟩

/-- Exact uniqueness of the `ℤ_3`-invariant degree-`≤ 4` normal form: any real polynomial
    `P` of degree `≤ 4` obeying `P(ω u) = P(u)` for all `u = (x, y) ∈ ℝ²` MUST have
    `a1 = b1 = 0`, `a20 = a02` and `a11 = 0` (exact isotropic Hessian),
    `a12 = -3 a30` and `a21 = -3 a03` (pure third harmonic `Re(c_3 u³)`), and
    `a40 = a04`, `a22 = 2 a40`, `a31 = a13 = 0` (pure isotropic quartic `c_4 |u|⁴`). -/
theorem z3_invariant_poly_deg4_normal_form (P : RealPolyDeg4)
    (hInv : ∀ x y : ℝ, P.eval (z3RotX x y) (z3RotY x y) = P.eval x y) :
    P.a1 = 0 ∧ P.b1 = 0 ∧
    P.a20 = P.a02 ∧ P.a11 = 0 ∧
    P.a12 = -3 * P.a30 ∧ P.a21 = -3 * P.a03 ∧
    P.a40 = P.a04 ∧ P.a22 = 2 * P.a40 ∧ P.a31 = 0 ∧ P.a13 = 0 ∧
    ∀ x y : ℝ, P.eval x y = z3NormalForm P.c0 P.a20 P.a30 (-P.a03) P.a40 x y := by
  have hHom : ∀ x y : ℝ,
      let f1 (u v : ℝ) := P.a1 * u + P.b1 * v
      let f2 (u v : ℝ) := P.a20 * u ^ 2 + P.a11 * u * v + P.a02 * v ^ 2
      let f3 (u v : ℝ) := P.a30 * u ^ 3 + P.a21 * u ^ 2 * v + P.a12 * u * v ^ 2 + P.a03 * v ^ 3
      let f4 (u v : ℝ) := P.a40 * u ^ 4 + P.a31 * u ^ 3 * v + P.a22 * u ^ 2 * v ^ 2 +
        P.a13 * u * v ^ 3 + P.a04 * v ^ 4
      f1 (z3RotX x y) (z3RotY x y) = f1 x y ∧
      f2 (z3RotX x y) (z3RotY x y) = f2 x y ∧
      f3 (z3RotX x y) (z3RotY x y) = f3 x y ∧
      f4 (z3RotX x y) (z3RotY x y) = f4 x y := by
    intro x y f1 f2 f3 f4
    have hScale : ∀ t : ℝ,
        (f1 (z3RotX x y) (z3RotY x y) - f1 x y) * t +
        (f2 (z3RotX x y) (z3RotY x y) - f2 x y) * t ^ 2 +
        (f3 (z3RotX x y) (z3RotY x y) - f3 x y) * t ^ 3 +
        (f4 (z3RotX x y) (z3RotY x y) - f4 x y) * t ^ 4 = 0 := by
      intro t
      have ht := hInv (t * x) (t * y)
      have hx : z3RotX (t * x) (t * y) = t * z3RotX x y := by unfold z3RotX; ring
      have hy : z3RotY (t * x) (t * y) = t * z3RotY x y := by unfold z3RotY; ring
      rw [hx, hy] at ht
      dsimp only [RealPolyDeg4.eval] at ht
      dsimp only [f1, f2, f3, f4]
      linear_combination ht
    have hm1 := hScale (-1)
    have hp1 := hScale 1
    have hm2 := hScale (-2)
    have hp2 := hScale 2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  set s : ℝ := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- Degree 1: (1, 0) and (0, 1)
  have hd1_10 := (hHom 1 0).1
  have hd1_01 := (hHom 0 1).1
  dsimp only [z3RotX, z3RotY] at hd1_10 hd1_01
  change P.a1 * (-(1 / 2) * 1 - s / 2 * 0) + P.b1 * (s / 2 * 1 - 1 / 2 * 0) =
    P.a1 * 1 + P.b1 * 0 at hd1_10
  change P.a1 * (-(1 / 2) * 0 - s / 2 * 1) + P.b1 * (s / 2 * 0 - 1 / 2 * 1) =
    P.a1 * 0 + P.b1 * 1 at hd1_01
  have h1_10 : -3 * P.a1 + s * P.b1 = 0 := by linear_combination 2 * hd1_10
  have h1_01 : -s * P.a1 - 3 * P.b1 = 0 := by linear_combination 2 * hd1_01
  have ha1 : P.a1 = 0 := by
    have hcomb : -12 * P.a1 = 0 := by
      linear_combination 3 * h1_10 + s * h1_01 + P.a1 * hs2
    linarith
  have hb1 : P.b1 = 0 := by
    rw [ha1] at h1_01
    linarith
  -- Degree 2: (1, 0) and (1, 1)
  have hd2_10 := (hHom 1 0).2.1
  have hd2_11 := (hHom 1 1).2.1
  dsimp only [z3RotX, z3RotY] at hd2_10 hd2_11
  change P.a20 * (-(1 / 2) * 1 - s / 2 * 0) ^ 2 +
      P.a11 * (-(1 / 2) * 1 - s / 2 * 0) * (s / 2 * 1 - 1 / 2 * 0) +
      P.a02 * (s / 2 * 1 - 1 / 2 * 0) ^ 2 =
    P.a20 * 1 ^ 2 + P.a11 * 1 * 0 + P.a02 * 0 ^ 2 at hd2_10
  change P.a20 * (-(1 / 2) * 1 - s / 2 * 1) ^ 2 +
      P.a11 * (-(1 / 2) * 1 - s / 2 * 1) * (s / 2 * 1 - 1 / 2 * 1) +
      P.a02 * (s / 2 * 1 - 1 / 2 * 1) ^ 2 =
    P.a20 * 1 ^ 2 + P.a11 * 1 * 1 + P.a02 * 1 ^ 2 at hd2_11
  have h2_10 : -3 * P.a20 - s * P.a11 + 3 * P.a02 = 0 := by
    linear_combination 4 * hd2_10 - P.a02 * hs2
  have h2_11 : 2 * s * P.a20 - 6 * P.a11 - 2 * s * P.a02 = 0 := by
    linear_combination 4 * hd2_11 - (P.a20 - P.a11 + P.a02) * hs2
  have ha11 : P.a11 = 0 := by
    have hcomb : -24 * P.a11 = 0 := by
      linear_combination 2 * s * h2_10 + 3 * h2_11 + 2 * P.a11 * hs2
    linarith
  have ha20 : P.a20 = P.a02 := by
    rw [ha11] at h2_10
    linarith
  -- Degree 3: (1, 0) and (0, 1)
  have hd3_10 := (hHom 1 0).2.2.1
  have hd3_01 := (hHom 0 1).2.2.1
  dsimp only [z3RotX, z3RotY] at hd3_10 hd3_01
  have h3_10 : (-9 * P.a30 - 3 * P.a12) + s * (P.a21 + 3 * P.a03) = 0 := by
    have h0 : 8 * (P.a30 * (-(1 / 2) * 1 - s / 2 * 0) ^ 3 +
        P.a21 * (-(1 / 2) * 1 - s / 2 * 0) ^ 2 * (s / 2 * 1 - 1 / 2 * 0) +
        P.a12 * (-(1 / 2) * 1 - s / 2 * 0) * (s / 2 * 1 - 1 / 2 * 0) ^ 2 +
        P.a03 * (s / 2 * 1 - 1 / 2 * 0) ^ 3 -
        (P.a30 * 1 ^ 3 + P.a21 * 1 ^ 2 * 0 + P.a12 * 1 * 0 ^ 2 + P.a03 * 0 ^ 3)) = 0 := by
      linear_combination 8 * hd3_10
    linear_combination h0 + (P.a12 - P.a03 * s) * hs2
  have h3_01 : (-3 * P.a21 - 9 * P.a03) - s * (3 * P.a30 + P.a12) = 0 := by
    have h0 : 8 * (P.a30 * (-(1 / 2) * 0 - s / 2 * 1) ^ 3 +
        P.a21 * (-(1 / 2) * 0 - s / 2 * 1) ^ 2 * (s / 2 * 0 - 1 / 2 * 1) +
        P.a12 * (-(1 / 2) * 0 - s / 2 * 1) * (s / 2 * 0 - 1 / 2 * 1) ^ 2 +
        P.a03 * (s / 2 * 0 - 1 / 2 * 1) ^ 3 -
        (P.a30 * 0 ^ 3 + P.a21 * 0 ^ 2 * 1 + P.a12 * 0 * 1 ^ 2 + P.a03 * 1 ^ 3)) = 0 := by
      linear_combination 8 * hd3_01
    linear_combination h0 + (P.a21 + P.a30 * s) * hs2
  have ha12 : P.a12 = -3 * P.a30 := by
    have hcomb : -12 * (3 * P.a30 + P.a12) = 0 := by
      linear_combination 3 * h3_10 + s * h3_01 + (3 * P.a30 + P.a12) * hs2
    linarith
  have ha21 : P.a21 = -3 * P.a03 := by
    rw [ha12] at h3_01
    linarith
  -- Degree 4 via dedicated lemma
  obtain ⟨ha40, ha22, ha31, ha13⟩ :=
    z3_deg4_hom_coeffs P.a40 P.a31 P.a22 P.a13 P.a04 (fun x y => (hHom x y).2.2.2)
  refine ⟨ha1, hb1, ha20, ha11, ha12, ha21, ha40, ha22, ha31, ha13, ?_⟩
  intro x y
  unfold RealPolyDeg4.eval z3NormalForm
  rw [ha1, hb1, ha20, ha11, ha12, ha21, ha22, ha40, ha31, ha13]
  ring

/-- Polar lower envelope and pure-cubic instability lemma:
    for `P(r cos φ, r sin φ) = V_0 + m_u² r² + (c3r cos 3φ + c3i sin 3φ) r³ + c_4 r⁴`,
    every point obeys `P ≥ V_0 + m_u² r² - √(c3r² + c3i²) r³ + c_4 r⁴`, and when `c_4 = 0` and
    `c3r² + c3i² > 0`, `P` is unbounded below along the valley ray (proving `c_4 > 0` is mandatory). -/
private theorem z3NormalForm_polar_and_cubic_unbounded (V0 mSq c3r c3i c4 : ℝ) :
    (∀ r φ : ℝ, 0 ≤ r →
      V0 + mSq * r ^ 2 - Real.sqrt (c3r ^ 2 + c3i ^ 2) * r ^ 3 + c4 * r ^ 4 ≤
        z3NormalForm V0 mSq c3r c3i c4 (r * Real.cos φ) (r * Real.sin φ)) ∧
    (c4 = 0 → 0 < c3r ^ 2 + c3i ^ 2 →
      ∀ M : ℝ, ∃ x y : ℝ, z3NormalForm V0 mSq c3r c3i 0 x y < M) := by
  have htrig : ∀ r φ : ℝ,
      z3NormalForm V0 mSq c3r c3i c4 (r * Real.cos φ) (r * Real.sin φ) =
        V0 + mSq * r ^ 2 + (c3r * Real.cos (3 * φ) + c3i * Real.sin (3 * φ)) * r ^ 3 + c4 * r ^ 4 := by
    intro r φ
    have hsc := Real.sin_sq_add_cos_sq φ
    have hc3 : Real.cos (3 * φ) = Real.cos φ ^ 3 - 3 * Real.cos φ * Real.sin φ ^ 2 := by
      rw [show (3 : ℝ) * φ = 2 * φ + φ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (Real.cos φ) * hsc
    have hs3 : Real.sin (3 * φ) = 3 * Real.cos φ ^ 2 * Real.sin φ - Real.sin φ ^ 3 := by
      rw [show (3 : ℝ) * φ = 2 * φ + φ by ring, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (Real.sin φ) * hsc
    unfold z3NormalForm
    rw [hc3, hs3]
    have hR : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * hsc
    rw [hR]
    ring
  refine ⟨?_, ?_⟩
  · intro r φ hr
    rw [htrig r φ]
    have hcs : -(Real.sqrt (c3r ^ 2 + c3i ^ 2)) ≤ c3r * Real.cos (3 * φ) + c3i * Real.sin (3 * φ) := by
      have hsq : (c3r * Real.cos (3 * φ) + c3i * Real.sin (3 * φ)) ^ 2 ≤ c3r ^ 2 + c3i ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq (3 * φ)
        nlinarith [sq_nonneg (c3r * Real.sin (3 * φ) - c3i * Real.cos (3 * φ))]
      have hroot := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs] at hroot
      exact neg_le_of_abs_le hroot
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr 3
    nlinarith
  · intro hc4 hpos M
    subst hc4
    set γ : ℝ := Real.sqrt (c3r ^ 2 + c3i ^ 2)
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hpos
    have hγ_sq : γ ^ 2 = c3r ^ 2 + c3i ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    let z : ℂ := ⟨-c3r / γ, -c3i / γ⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have h1 : (-c3r / γ) * (-c3r / γ) + (-c3i / γ) * (-c3i / γ) = 1 := by
        field_simp [ne_of_gt hγ_pos]
        linear_combination hγ_sq.symm
      simp [z, h1]
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, norm_zero] at hz_norm
      norm_num at hz_norm
    let θ := Complex.arg z
    have hcos_θ : Real.cos θ = -c3r / γ := by
      have h := Complex.cos_arg hz_ne
      simpa [θ, hz_norm, z] using h
    have hsin_θ : Real.sin θ = -c3i / γ := by
      have h := Complex.sin_arg z
      simpa [θ, hz_norm, z] using h
    let φ := θ / 3
    have h3φ : 3 * φ = θ := by simp [φ]; ring
    have hval_r : ∀ r : ℝ, z3NormalForm V0 mSq c3r c3i 0 (r * Real.cos φ) (r * Real.sin φ) =
        V0 + mSq * r ^ 2 - γ * r ^ 3 := by
      intro r
      rw [htrig r φ, h3φ, hcos_θ, hsin_θ]
      have hcomb : c3r * (-c3r / γ) + c3i * (-c3i / γ) = -γ := by
        field_simp [ne_of_gt hγ_pos]
        linear_combination -hγ_sq.symm
      rw [hcomb]
      ring
    let r := max 1 ((|V0| + |mSq| + |M| + 1) / γ) + 1
    have hr1 : 1 < r := by
      have : 1 ≤ max 1 ((|V0| + |mSq| + |M| + 1) / γ) := le_max_left _ _
      linarith
    have hr_bound : (|V0| + |mSq| + |M| + 1) / γ < r := by
      have : (|V0| + |mSq| + |M| + 1) / γ ≤ max 1 ((|V0| + |mSq| + |M| + 1) / γ) := le_max_right _ _
      linarith
    refine ⟨r * Real.cos φ, r * Real.sin φ, ?_⟩
    rw [hval_r r]
    have hγr : |V0| + |mSq| + |M| + 1 < r * γ := (div_lt_iff₀ hγ_pos).mp hr_bound
    have hr2_ge1 : 1 ≤ r ^ 2 := by nlinarith
    have hr2_pos : 0 < r ^ 2 := by positivity
    have hdom : (|V0| + |mSq| + |M| + 1) * r ^ 2 < γ * r ^ 3 := by
      have := mul_lt_mul_of_pos_right hγr hr2_pos
      linarith
    have h1 : V0 ≤ |V0| * r ^ 2 := by nlinarith [le_abs_self V0, abs_nonneg V0]
    have h2 : mSq * r ^ 2 ≤ |mSq| * r ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self mSq) (le_of_lt hr2_pos)
    have h3 : -M ≤ |M| * r ^ 2 := by nlinarith [neg_abs_le M, abs_nonneg M]
    linarith

/-- Headline Theorem 4: Exact `ℤ_3`-isotropic Hessian (`Re(α u²) = 0`), unique degree-`4` normal form
    `V_0 + m_u² |u|² + Re(c_3 u³) + c_4 |u|⁴`, polar radial lower envelope, and pure-cubic
    unboundedness obstruction forcing quartic stabilization `c_4 > 0`.

    Scope: Exact algebraic characterization of all real degree-`≤ 4` `ℤ_3`-invariant potentials on
    the Poincaré disk `u = (τ - ω) / (τ - conj(ω))`.
    Does not prove: Global boundedness from below when higher-order degree-`≥ 6` terms turn negative. -/
theorem thm_c360_z3_isotropic_hessian_and_normal_form :
    (∀ P : RealPolyDeg4, (∀ x y : ℝ, P.eval (z3RotX x y) (z3RotY x y) = P.eval x y) →
      P.a1 = 0 ∧ P.b1 = 0 ∧ P.a20 = P.a02 ∧ P.a11 = 0 ∧
      P.a12 = -3 * P.a30 ∧ P.a21 = -3 * P.a03 ∧
      P.a40 = P.a04 ∧ P.a22 = 2 * P.a40 ∧ P.a31 = 0 ∧ P.a13 = 0 ∧
      ∀ x y : ℝ, P.eval x y = z3NormalForm P.c0 P.a20 P.a30 (-P.a03) P.a40 x y) ∧
    (∀ V0 mSq c3r c3i c4 : ℝ,
      (∀ x y : ℝ, z3NormalForm V0 mSq c3r c3i c4 (z3RotX x y) (z3RotY x y) =
        z3NormalForm V0 mSq c3r c3i c4 x y) ∧
      (∀ r φ : ℝ, 0 ≤ r →
        V0 + mSq * r ^ 2 - Real.sqrt (c3r ^ 2 + c3i ^ 2) * r ^ 3 + c4 * r ^ 4 ≤
          z3NormalForm V0 mSq c3r c3i c4 (r * Real.cos φ) (r * Real.sin φ)) ∧
      (c4 = 0 → 0 < c3r ^ 2 + c3i ^ 2 →
        ∀ M : ℝ, ∃ x y : ℝ, z3NormalForm V0 mSq c3r c3i 0 x y < M)) :=
  ⟨z3_invariant_poly_deg4_normal_form, fun V0 mSq c3r c3i c4 =>
    ⟨z3NormalForm_invariant V0 mSq c3r c3i c4,
     (z3NormalForm_polar_and_cubic_unbounded V0 mSq c3r c3i c4).1,
     (z3NormalForm_polar_and_cubic_unbounded V0 mSq c3r c3i c4).2⟩⟩

/-! ## Section 5: Tachyonic Bifurcation Dichotomy and Universal Fine-Tuning Wall -/

/-- Exact radial envelope `W(r) = V_0 + m_u² r² - γ r³ + c_4 r⁴` along the minimal-energy valley ray. -/
def radialEnvelope (V0 mSq γ c4 r : ℝ) : ℝ :=
  V0 + mSq * r ^ 2 - γ * r ^ 3 + c4 * r ^ 4

/-- First radial derivative `W'(r) = 2 m_u² r - 3 γ r² + 4 c_4 r³`. -/
def radialEnvelopeDeriv (mSq γ c4 r : ℝ) : ℝ :=
  2 * mSq * r - 3 * γ * r ^ 2 + 4 * c4 * r ^ 3

/-- Second radial derivative `W''(r) = 2 m_u² - 6 γ r + 12 c_4 r²`. -/
def radialEnvelopeDeriv2 (mSq γ c4 r : ℝ) : ℝ :=
  2 * mSq - 6 * γ * r + 12 * c4 * r ^ 2

/-- Closed-form tachyonic minimum `r_*(μ²) = (3 γ + √(9 γ² + 32 c_4 μ²)) / (8 c_4)` for `m_u² = -μ² < 0`. -/
noncomputable def tachyonicRadius (γ c4 μSq : ℝ) : ℝ :=
  (3 * γ + Real.sqrt (9 * γ ^ 2 + 32 * c4 * μSq)) / (8 * c4)

private theorem radialEnvelope_hasDerivAt (V0 mSq γ c4 r : ℝ) :
    HasDerivAt (radialEnvelope V0 mSq γ c4) (radialEnvelopeDeriv mSq γ c4 r) r := by
  unfold radialEnvelope radialEnvelopeDeriv
  have h1 := ((hasDerivAt_const r V0).add
    (((hasDerivAt_pow 2 r).const_mul mSq))).sub
    ((hasDerivAt_pow 3 r).const_mul γ)
  have h2 := h1.add ((hasDerivAt_pow 4 r).const_mul c4)
  convert h2 using 1
  ring

private theorem radialEnvelopeDeriv_hasDerivAt (mSq γ c4 r : ℝ) :
    HasDerivAt (radialEnvelopeDeriv mSq γ c4) (radialEnvelopeDeriv2 mSq γ c4 r) r := by
  have h1 := (((hasDerivAt_id r).const_mul (2 * mSq)).sub
    ((hasDerivAt_pow 2 r).const_mul (3 * γ))).add
    ((hasDerivAt_pow 3 r).const_mul (4 * c4))
  have hfun : radialEnvelopeDeriv mSq γ c4 =
      ((fun y => 2 * mSq * id y) - (fun y => 3 * γ * y ^ 2)) + (fun y => 4 * c4 * y ^ 3) := by
    ext x; unfold radialEnvelopeDeriv; simp [id]
  rw [hfun]
  convert h1 using 1
  unfold radialEnvelopeDeriv2
  ring

private theorem tachyonicRadius_hasDerivAt {γ c4 μSq : ℝ}
    (_hγ : 0 ≤ γ) (hc4 : 0 < c4) (hμ : 0 < μSq) :
    HasDerivAt (tachyonicRadius γ c4)
      (2 / Real.sqrt (9 * γ ^ 2 + 32 * c4 * μSq)) μSq := by
  have hD_pos : 0 < 9 * γ ^ 2 + 32 * c4 * μSq := by positivity
  have hlin : HasDerivAt (fun x : ℝ => 9 * γ ^ 2 + 32 * c4 * x) (32 * c4) μSq := by
    have h0 : HasDerivAt (fun x : ℝ => 9 * γ ^ 2 + 32 * c4 * x) (32 * c4 * 1) μSq :=
      ((hasDerivAt_id μSq).const_mul (32 * c4)).const_add (9 * γ ^ 2)
    rw [mul_one] at h0
    exact h0
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (9 * γ ^ 2 + 32 * c4 * x))
      (32 * c4 / (2 * Real.sqrt (9 * γ ^ 2 + 32 * c4 * μSq))) μSq := by
    have hfn : (fun x : ℝ => Real.sqrt (9 * γ ^ 2 + 32 * c4 * x)) =
        (fun x : ℝ => (9 * γ ^ 2 + 32 * c4 * x) ^ (1 / 2 : ℝ)) := by
      ext x; exact Real.sqrt_eq_rpow _
    rw [hfn]
    have hrp := hlin.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hD_pos))
    convert hrp using 1
    have hpow : (9 * γ ^ 2 + 32 * c4 * μSq) ^ ((1 / 2 : ℝ) - 1) =
        (Real.sqrt (9 * γ ^ 2 + 32 * c4 * μSq))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (le_of_lt hD_pos), ← Real.sqrt_eq_rpow]
    rw [hpow]
    ring
  have hnum := hsqrt.const_add (3 * γ)
  have hdiv := hnum.div_const (8 * c4)
  have hfun : tachyonicRadius γ c4 =
      fun x : ℝ => (3 * γ + Real.sqrt (9 * γ ^ 2 + 32 * c4 * x)) / (8 * c4) := rfl
  rw [hfun]
  convert hdiv using 1
  have hsqrt_ne : Real.sqrt (9 * γ ^ 2 + 32 * c4 * μSq) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hD_pos)
  field_simp [ne_of_gt hc4, hsqrt_ne]
  ring

/-- Headline Theorem 5: Complete Tachyonic Bifurcation Dichotomy and Universal Fine-Tuning Wall.
    1. Positive-curvature lock (`m_u² > 0`): `r = 0` is always a strict local minimum, and whenever
       `γ² < 4 m_u² c_4` (including `γ = 0`) it is the unique strict global minimum on `[0, ∞)`.
    2. Universal small-departure fine-tuning wall (valid for BOTH signs of `m_u²`): ANY nonzero
       local minimum `r_* > 0` (`W'(r_*) = 0`, `W''(r_*) ≥ 0`) MUST satisfy
       `γ ≤ (8/3) c_4 r_*` AND `|m_u²| ≤ 2 c_4 r_*²` (and if `W(r_*) ≤ V_0`, `γ ≤ 2 c_4 r_*`
       and `-2 c_4 r_*² ≤ m_u² ≤ c_4 r_*²`).
    3. Exact tachyonic branch (`m_u² = -μ² < 0`): unique positive root `r_*(μ²)`, strictly positive
       curvature `W''(r_*) = 4 μ² + 3 γ r_* > 0`, exact logarithmic sensitivity
       `(μ² / r_*) (dr_* / dμ²) = (4 c_4 r_* - 3 γ) / (8 c_4 r_* - 3 γ)`, equaling `1/2` when
       `γ = 0`, contrasted with sensitivity `1` for pure radial-cubic stabilization `r = 2 μ² / (3 γ')`.

    Scope: Exact real-analytic bifurcation and sensitivity theory for the degree-`4` `ℤ_3`-invariant
    radial envelope `W(r)`.
    Does not prove: Non-local competition with distant basins near `τ = i` or cusp `Im(τ) → ∞`. -/
theorem thm_c360_tachyonic_bifurcation_and_fine_tuning_wall :
    (∀ V0 mSq γ c4 : ℝ, 0 < mSq → 0 ≤ γ → 0 < c4 →
      (∀ r : ℝ, 0 < r → r < mSq / (γ + 1) → V0 < radialEnvelope V0 mSq γ c4 r) ∧
      (γ ^ 2 < 4 * mSq * c4 → ∀ r : ℝ, 0 < r → V0 < radialEnvelope V0 mSq γ c4 r)) ∧
    (∀ V0 mSq γ c4 rStar : ℝ, 0 ≤ γ → 0 < c4 → 0 < rStar →
      radialEnvelopeDeriv mSq γ c4 rStar = 0 →
      0 ≤ radialEnvelopeDeriv2 mSq γ c4 rStar →
      γ ≤ (8 / 3 : ℝ) * c4 * rStar ∧ |mSq| ≤ 2 * c4 * rStar ^ 2 ∧
      (radialEnvelope V0 mSq γ c4 rStar ≤ V0 →
        γ ≤ 2 * c4 * rStar ∧ -2 * c4 * rStar ^ 2 ≤ mSq ∧ mSq ≤ c4 * rStar ^ 2)) ∧
    (∀ γ c4 μSq : ℝ, 0 ≤ γ → 0 < c4 → 0 < μSq →
      let rStar := tachyonicRadius γ c4 μSq
      0 < rStar ∧
      radialEnvelopeDeriv (-μSq) γ c4 rStar = 0 ∧
      radialEnvelopeDeriv2 (-μSq) γ c4 rStar = 4 * μSq + 3 * γ * rStar ∧
      0 < radialEnvelopeDeriv2 (-μSq) γ c4 rStar ∧
      (∀ r : ℝ, 0 < r → radialEnvelopeDeriv (-μSq) γ c4 r = 0 → r = rStar) ∧
      HasDerivAt (tachyonicRadius γ c4) (2 / Real.sqrt (9 * γ ^ 2 + 32 * c4 * μSq)) μSq ∧
      (μSq / rStar) * (2 / Real.sqrt (9 * γ ^ 2 + 32 * c4 * μSq)) =
        (4 * c4 * rStar - 3 * γ) / (8 * c4 * rStar - 3 * γ) ∧
      (γ = 0 → rStar = Real.sqrt (μSq / (2 * c4)) ∧
        (μSq / rStar) * (2 / Real.sqrt (9 * γ ^ 2 + 32 * c4 * μSq)) = 1 / 2)) ∧
    (∀ γ' μSq : ℝ, 0 < γ' → 0 < μSq →
      let rCub (x : ℝ) := (2 * x) / (3 * γ')
      HasDerivAt rCub (2 / (3 * γ')) μSq ∧
      (μSq / rCub μSq) * (2 / (3 * γ')) = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Positive-curvature lock
    intro V0 mSq γ c4 hm hγ hc4
    refine ⟨?_, ?_⟩
    · intro r hr hlt
      unfold radialEnvelope
      have hγ1 : 0 < γ + 1 := by linarith
      have hmul : r * (γ + 1) < mSq := (lt_div_iff₀ hγ1).mp hlt
      have hinner : 0 < mSq - γ * r + c4 * r ^ 2 := by nlinarith
      have hfac : V0 + mSq * r ^ 2 - γ * r ^ 3 + c4 * r ^ 4 =
          V0 + r ^ 2 * (mSq - γ * r + c4 * r ^ 2) := by ring
      rw [hfac]
      nlinarith [sq_pos_of_pos hr]
    · intro hdisc r hr
      unfold radialEnvelope
      have hquad : 0 < 4 * c4 * (mSq - γ * r + c4 * r ^ 2) := by
        have hsq : 4 * c4 * (mSq - γ * r + c4 * r ^ 2) =
            (2 * c4 * r - γ) ^ 2 + (4 * mSq * c4 - γ ^ 2) := by ring
        rw [hsq]
        nlinarith [sq_nonneg (2 * c4 * r - γ)]
      have hinner : 0 < mSq - γ * r + c4 * r ^ 2 := by nlinarith
      have hfac : V0 + mSq * r ^ 2 - γ * r ^ 3 + c4 * r ^ 4 =
          V0 + r ^ 2 * (mSq - γ * r + c4 * r ^ 2) := by ring
      rw [hfac]
      nlinarith [sq_pos_of_pos hr]
  · -- Part 2: Universal fine-tuning wall (both signs of m_u^2)
    intro V0 mSq γ c4 rStar hγ hc4 hr hD1 hD2
    unfold radialEnvelopeDeriv at hD1
    unfold radialEnvelopeDeriv2 at hD2
    have hEq : 2 * mSq - 3 * γ * rStar + 4 * c4 * rStar ^ 2 = 0 := by
      have hfac : rStar * (2 * mSq - 3 * γ * rStar + 4 * c4 * rStar ^ 2) = 0 := by
        linear_combination hD1
      exact (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hr)
    have hCurv : 0 ≤ rStar * (8 * c4 * rStar - 3 * γ) := by
      nlinarith
    have h83 : 3 * γ ≤ 8 * c4 * rStar := by nlinarith
    have hγ_bd : γ ≤ (8 / 3 : ℝ) * c4 * rStar := by linarith
    have hm_lo : -2 * c4 * rStar ^ 2 ≤ mSq := by nlinarith
    have hm_hi : mSq ≤ 2 * c4 * rStar ^ 2 := by nlinarith
    have hm_abs : |mSq| ≤ 2 * c4 * rStar ^ 2 := abs_le.mpr ⟨by linarith, hm_hi⟩
    refine ⟨hγ_bd, hm_abs, ?_⟩
    intro hGlob
    unfold radialEnvelope at hGlob
    have hVal : rStar ^ 2 * (mSq - γ * rStar + c4 * rStar ^ 2) ≤ 0 := by linarith
    have hInner : mSq - γ * rStar + c4 * rStar ^ 2 ≤ 0 := by
      nlinarith [sq_pos_of_pos hr]
    have hγ2 : γ ≤ 2 * c4 * rStar := by nlinarith
    have hm_hi2 : mSq ≤ c4 * rStar ^ 2 := by nlinarith
    exact ⟨hγ2, hm_lo, hm_hi2⟩
  · -- Part 3: Exact tachyonic branch & logarithmic sensitivity
    intro γ c4 μSq hγ hc4 hμ
    set D : ℝ := Real.sqrt (9 * γ ^ 2 + 32 * c4 * μSq)
    have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
    have hD_sq : D ^ 2 = 9 * γ ^ 2 + 32 * c4 * μSq := Real.sq_sqrt (by positivity)
    have hr_pos : 0 < tachyonicRadius γ c4 μSq := by
      unfold tachyonicRadius
      exact div_pos (by linarith) (by positivity)
    have hr_eq : 8 * c4 * tachyonicRadius γ c4 μSq - 3 * γ = D := by
      unfold tachyonicRadius
      dsimp only [D]
      field_simp [ne_of_gt hc4]
      ring
    have hquad_root : 4 * c4 * tachyonicRadius γ c4 μSq ^ 2 -
        3 * γ * tachyonicRadius γ c4 μSq - 2 * μSq = 0 := by
      have h1 : (8 * c4 * tachyonicRadius γ c4 μSq - 3 * γ) ^ 2 = D ^ 2 := by rw [hr_eq]
      rw [hD_sq] at h1
      have h2 : 16 * c4 * (4 * c4 * tachyonicRadius γ c4 μSq ^ 2 -
          3 * γ * tachyonicRadius γ c4 μSq - 2 * μSq) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (by positivity)
    have hD1 : radialEnvelopeDeriv (-μSq) γ c4 (tachyonicRadius γ c4 μSq) = 0 := by
      unfold radialEnvelopeDeriv
      linear_combination tachyonicRadius γ c4 μSq * hquad_root
    have hD2 : radialEnvelopeDeriv2 (-μSq) γ c4 (tachyonicRadius γ c4 μSq) =
        4 * μSq + 3 * γ * tachyonicRadius γ c4 μSq := by
      unfold radialEnvelopeDeriv2
      linear_combination 3 * hquad_root
    have hD2_pos : 0 < radialEnvelopeDeriv2 (-μSq) γ c4 (tachyonicRadius γ c4 μSq) := by
      rw [hD2]; positivity
    have hUniq : ∀ r : ℝ, 0 < r → radialEnvelopeDeriv (-μSq) γ c4 r = 0 →
        r = tachyonicRadius γ c4 μSq := by
      intro r hr hZero
      unfold radialEnvelopeDeriv at hZero
      have hqr : 4 * c4 * r ^ 2 - 3 * γ * r - 2 * μSq = 0 := by
        have hfac : r * (4 * c4 * r ^ 2 - 3 * γ * r - 2 * μSq) = 0 := by linear_combination hZero
        exact (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hr)
      have hsq : (8 * c4 * r - 3 * γ) ^ 2 = D ^ 2 := by
        rw [hD_sq]; linear_combination 16 * c4 * hqr
      have hpos_lin : 0 < 8 * c4 * r - 3 * γ := by
        have hsum : 0 < 4 * c4 * r ^ 2 + 2 * μSq := by positivity
        nlinarith
      have heq_lin : 8 * c4 * r - 3 * γ = D := by nlinarith
      unfold tachyonicRadius
      rw [eq_div_iff (by positivity)]
      linarith
    have hSens : (μSq / tachyonicRadius γ c4 μSq) * (2 / D) =
        (4 * c4 * tachyonicRadius γ c4 μSq - 3 * γ) / (8 * c4 * tachyonicRadius γ c4 μSq - 3 * γ) := by
      rw [hr_eq]
      have hne_r : tachyonicRadius γ c4 μSq ≠ 0 := ne_of_gt hr_pos
      have hne_D : D ≠ 0 := ne_of_gt hD_pos
      field_simp [hne_r, hne_D]
      linear_combination -hquad_root
    refine ⟨hr_pos, hD1, hD2, hD2_pos, hUniq, tachyonicRadius_hasDerivAt hγ hc4 hμ, hSens, ?_⟩
    intro hγ0
    subst hγ0
    have hr_sq_val : tachyonicRadius 0 c4 μSq = Real.sqrt (μSq / (2 * c4)) := by
      have h1 : tachyonicRadius 0 c4 μSq ^ 2 = μSq / (2 * c4) := by
        field_simp [ne_of_gt hc4]
        linear_combination hquad_root / 2
      have hr0 : 0 ≤ tachyonicRadius 0 c4 μSq := le_of_lt hr_pos
      exact (Real.sqrt_eq_iff_eq_sq (by positivity) hr0).mpr h1.symm |>.symm
    refine ⟨hr_sq_val, ?_⟩
    rw [hSens]
    have hne_r : tachyonicRadius 0 c4 μSq ≠ 0 := ne_of_gt hr_pos
    field_simp [ne_of_gt hc4, hne_r]
    ring
  · -- Part 4: Pure radial-cubic sensitivity = 1
    intro γ' μSq hγ' hμ
    refine ⟨?_, ?_⟩
    · have h1 := ((hasDerivAt_id μSq).const_mul (2 : ℝ)).div_const (3 * γ')
      have hfun : (fun x : ℝ => (2 * x) / (3 * γ')) = (fun x : ℝ => 2 * id x / (3 * γ')) := rfl
      rw [hfun]
      convert h1 using 1
      ring
    · field_simp [ne_of_gt hγ', ne_of_gt hμ]

/-! ## Section 6: `Γ_3 ≃ A_4` Fixed-Point Eigenvector Uniqueness and Yukawa Rank Degeneracy -/

/-- Standard `T`-diagonal 3D irreducible `A_4` matrix `ρ_3(T) = diag(1, ω, ω²)`. -/
noncomputable def rhoA4T : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, omegaC, omegaSqC]

/-- Standard `T`-diagonal 3D irreducible `A_4` matrix `ρ_3(S) = (1/3) [[-1,2,2],[2,-1,2],[2,2,-1]]`. -/
noncomputable def rhoA4S : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![
    ![-(1 / 3 : ℂ), (2 / 3 : ℂ), (2 / 3 : ℂ)],
    ![(2 / 3 : ℂ), -(1 / 3 : ℂ), (2 / 3 : ℂ)],
    ![(2 / 3 : ℂ), (2 / 3 : ℂ), -(1 / 3 : ℂ)]
  ]

/-- Composite `A_4` order-3 matrix `ρ_3(ST) = ρ_3(S) ρ_3(T)`. -/
noncomputable def rhoA4ST : Matrix (Fin 3) (Fin 3) ℂ :=
  rhoA4S * rhoA4T

/-- Canonical `τ = ω` weight-2 `A_4` modular triplet `Y(ω) = Y_0 (1, ω, -ω²/2)`. -/
noncomputable def yOmegaVec (Y0 : ℂ) : Fin 3 → ℂ :=
  ![Y0, Y0 * omegaC, -(1 / 2 : ℂ) * Y0 * omegaSqC]

/-- Weight-`(2, 4, 6)` `Z_3^{ST}`-hierarchical `A_4` charged-lepton mass matrix `M_e(Y)`
    evaluated from a weight-2 triplet `Y = (Y_1, Y_2, Y_3)` and couplings `(g1, g2, g3, g3p)`. -/
noncomputable def chargedLeptonMatrixA4 (Y : Fin 3 → ℂ) (g1 g2 g3 g3p : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let y1 := Y 0
  let y2 := Y 1
  let y3 := Y 2
  let y4_1 := y1 ^ 2 + 2 * y2 * y3
  let y4_1p := y3 ^ 2 + 2 * y1 * y2
  let y4_30 := y1 ^ 2 - y2 * y3
  let y4_31 := y3 ^ 2 - y1 * y2
  let y4_32 := y2 ^ 2 - y1 * y3
  Matrix.of ![
    ![g1 * y2, g1 * y1, g1 * y3],
    ![g2 * y4_30, g2 * y4_32, g2 * y4_31],
    ![g3 * (y4_1p * y2) + g3p * (y4_1 * y3),
      g3 * (y4_1p * y1) + g3p * (y4_1 * y2),
      g3 * (y4_1p * y3) + g3p * (y4_1 * y1)]
  ]

/-- Minimal Feruglio weight-2 Weinberg-operator neutrino mass matrix `M_ν(Y)`. -/
noncomputable def neutrinoWeinbergA4 (Y : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![
    ![2 * Y 0, -Y 2, -Y 1],
    ![-Y 2, 2 * Y 1, -Y 0],
    ![-Y 1, -Y 0, 2 * Y 2]
  ]

/-- Minimal weight-2 circulant charged-lepton matrix `C(Y)` (flat couplings `α = β = γ = 1`). -/
noncomputable def circulantA4 (Y : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![
    ![Y 0, Y 2, Y 1],
    ![Y 1, Y 0, Y 2],
    ![Y 2, Y 1, Y 0]
  ]

private theorem rhoA4ST_explicit :
    rhoA4ST = Matrix.of ![
      ![-(1 / 3 : ℂ), (2 / 3 : ℂ) * omegaC, (2 / 3 : ℂ) * omegaSqC],
      ![(2 / 3 : ℂ), -(1 / 3 : ℂ) * omegaC, (2 / 3 : ℂ) * omegaSqC],
      ![(2 / 3 : ℂ), (2 / 3 : ℂ) * omegaC, -(1 / 3 : ℂ) * omegaSqC]
    ] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoA4ST, rhoA4S, rhoA4T, Matrix.mul_apply, Fin.sum_univ_three]

-- Clean helper proving (rhoA4ST)^3 = 1 via explicit cube identity modulo omegaC^2 + omegaC + 1 = 0
private theorem rhoA4ST_cube_eq_one : rhoA4ST * rhoA4ST * rhoA4ST = 1 := by
  have h1 : omegaSqC = omegaC ^ 2 := omegaC_sq.symm
  have hsum : omegaC ^ 2 = -1 - omegaC := by linear_combination omegaC_sum
  have h3 : omegaC ^ 3 = 1 := omegaC_cube
  have h4 : omegaC ^ 4 = omegaC := by linear_combination omegaC * h3
  have h5 : omegaC ^ 5 = -1 - omegaC := by linear_combination omegaC ^ 2 * h3 + hsum
  have h6 : omegaC ^ 6 = 1 := by linear_combination (omegaC ^ 3 + 1) * h3
  rw [rhoA4ST_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, h1] <;>
    (ring_nf; simp only [h6, h5, h4, h3, hsum]; ring)

/-- Exact `τ = ω` weight-2 eigenvector characterization:
    `ρ_3(ST) Y = ω² Y ↔ Y = Y_0 (1, ω, -ω²/2)` (with `Y_0 = Y 0`). -/
theorem a4_omega_fixed_point_eigenvector_iff (Y : Fin 3 → ℂ) :
    rhoA4ST.mulVec Y = omegaSqC • Y ↔ Y = yOmegaVec (Y 0) := by
  have h1 : omegaSqC = omegaC ^ 2 := omegaC_sq.symm
  have hsum : omegaC ^ 2 = -1 - omegaC := by linear_combination omegaC_sum
  have h3 : omegaC ^ 3 = 1 := omegaC_cube
  have h4 : omegaC ^ 4 = omegaC := by linear_combination omegaC * h3
  rw [rhoA4ST_explicit]
  constructor
  · intro hEig
    have h0 := congrFun hEig 0
    have h1r := congrFun hEig 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1] at h0 h1r
    have e0 : -(1 / 3 : ℂ) * Y 0 + (2 / 3 : ℂ) * omegaC * Y 1 + (2 / 3 : ℂ) * omegaC ^ 2 * Y 2 =
        omegaC ^ 2 * Y 0 := by linear_combination h0
    have e1 : (2 / 3 : ℂ) * Y 0 - (1 / 3 : ℂ) * omegaC * Y 1 + (2 / 3 : ℂ) * omegaC ^ 2 * Y 2 =
        omegaC ^ 2 * Y 1 := by linear_combination h1r
    have hY1 : Y 1 = Y 0 * omegaC := by
      have hdiff : (omegaC + omegaC ^ 2) * Y 1 = (1 + omegaC ^ 2) * Y 0 := by
        linear_combination e0 - e1
      linear_combination -hdiff + (Y 1 - Y 0) * omegaC_sum
    have hY2 : Y 2 = -(1 / 2 : ℂ) * Y 0 * omegaSqC := by
      rw [h1]
      have hsub := e0
      rw [hY1] at hsub
      have hmul : (2 / 3 : ℂ) * omegaC ^ 2 * Y 2 = (1 / 3 : ℂ) * (omegaC ^ 2 + 1) * Y 0 := by
        linear_combination hsub
      have hmul' : 2 * omegaC ^ 2 * Y 2 = -omegaC * Y 0 := by
        linear_combination 3 * hmul + Y 0 * omegaC_sum
      have hfin : 2 * Y 2 = -omegaC ^ 2 * Y 0 := by
        linear_combination omegaC * hmul' - 2 * Y 2 * h3
      linear_combination hfin / 2
    ext k
    fin_cases k
    · rfl
    · simpa [yOmegaVec] using hY1
    · simpa [yOmegaVec] using hY2
  · intro hEq
    rw [hEq]
    ext k
    fin_cases k <;>
      simp [yOmegaVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1] <;>
      (ring_nf; simp only [h4, h3, hsum]; ring)

/-- Exact rank-1 charged-lepton degeneracy, 2D massless kernel, `2 : 1 : 1` neutrino degeneracy,
    and flat-coupling circulant unitarity at `τ = ω`.

    Scope: Exact algebraic identities on the 3D irreducible `A_4` representation, the weight-2
    fixed-point triplet `Y(ω) = Y_0 (1, ω, -ω²/2)`, the hierarchical charged-lepton matrix
    `M_e(Y(ω))`, the Weinberg neutrino matrix `M_ν(Y(ω))`, and the flat circulant `C(Y(ω))`.
    Does not prove: Off-fixed-point mass ratios for `u ≠ 0` (computed deterministically in Rust). -/
theorem thm_c360_a4_fixed_point_yukawa_degeneracy_and_selection_rule :
    (rhoA4S * rhoA4S = 1 ∧ rhoA4T * rhoA4T * rhoA4T = 1 ∧
      rhoA4ST * rhoA4ST * rhoA4ST = 1 ∧ rhoA4Sᴴ * rhoA4S = 1 ∧ rhoA4Tᴴ * rhoA4T = 1) ∧
    (∀ Y : Fin 3 → ℂ, rhoA4ST.mulVec Y = omegaSqC • Y ↔ Y = yOmegaVec (Y 0)) ∧
    (∀ Y0 g1 g2 g3 g3p : ℂ,
      let Y := yOmegaVec Y0
      let M := chargedLeptonMatrixA4 Y g1 g2 g3 g3p
      Y 1 ^ 2 + 2 * Y 0 * Y 2 = 0 ∧
      Y 0 ^ 2 + 2 * Y 1 * Y 2 = 0 ∧
      M.det = 0 ∧
      M.mulVec ![1, -omegaC, 0] = 0 ∧
      M.mulVec ![1, 0, 2 * omegaSqC] = 0 ∧
      (let N := neutrinoWeinbergA4 Y
       (Nᴴ * N).mulVec ![2, 2 * omegaC, -omegaSqC] =
         (9 * (Y0 * star Y0)) • ![2, 2 * omegaC, -omegaSqC] ∧
       (Nᴴ * N).mulVec ![1, -omegaC, 0] =
         ((9 / 4 : ℂ) * (Y0 * star Y0)) • ![1, -omegaC, 0] ∧
       (Nᴴ * N).mulVec ![1, omegaC, 4 * omegaSqC] =
         ((9 / 4 : ℂ) * (Y0 * star Y0)) • ![1, omegaC, 4 * omegaSqC]) ∧
      (circulantA4 Y)ᴴ * circulantA4 Y = ((9 / 4 : ℂ) * (Y0 * star Y0)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  have h1 : omegaSqC = omegaC ^ 2 := omegaC_sq.symm
  have hsum : omegaC ^ 2 = -1 - omegaC := by linear_combination omegaC_sum
  have h3 : omegaC ^ 3 = 1 := omegaC_cube
  have h4 : omegaC ^ 4 = omegaC := by linear_combination omegaC * h3
  have h5 : omegaC ^ 5 = -1 - omegaC := by linear_combination omegaC ^ 2 * h3 + hsum
  have h6 : omegaC ^ 6 = 1 := by linear_combination (omegaC ^ 3 + 1) * h3
  have h7 : omegaC ^ 7 = omegaC := by linear_combination omegaC * h6
  have h8 : omegaC ^ 8 = -1 - omegaC := by linear_combination omegaC ^ 2 * h6 + hsum
  have h9 : omegaC ^ 9 = 1 := by linear_combination (omegaC ^ 6 + omegaC ^ 3 + 1) * h3
  have hconj1 : starRingEnd ℂ omegaC = omegaC ^ 2 := by rw [← h1]; exact omegaC_conj
  have hconj2 : starRingEnd ℂ omegaSqC = omegaC := by
    have : star (star omegaC) = omegaC := star_star omegaC
    rw [omegaC_conj] at this
    exact this
  refine ⟨?_, a4_omega_fixed_point_eigenvector_iff, ?_⟩
  · refine ⟨?_, ?_, rhoA4ST_cube_eq_one, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rhoA4S, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · rw [rhoA4T, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h1] <;>
        (ring_nf; first | exact h3 | exact h6)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rhoA4S, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          map_neg, map_div₀, map_ofNat] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rhoA4T, Matrix.mul_apply, Fin.sum_univ_three, hconj1, h1] <;>
        (ring_nf; try simp only [h6, h3])
  · intro Y0 g1 g2 g3 g3p
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [yOmegaVec, h1]; ring
    · simp [yOmegaVec, h1]; ring_nf; simp only [h3]; ring
    · simp [chargedLeptonMatrixA4, yOmegaVec, Matrix.det_fin_three, h1]
      ring_nf
      simp only [h9, h6, h3]
      ring
    · ext k; fin_cases k <;>
        simp [chargedLeptonMatrixA4, yOmegaVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1] <;>
        (ring_nf; try simp only [h5, h3, hsum]; ring)
    · ext k; fin_cases k <;>
        simp [chargedLeptonMatrixA4, yOmegaVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1] <;>
        (ring_nf; try simp only [h8, h6, h5, h4, h3, hsum]; ring)
    · ext k; fin_cases k <;>
        simp [neutrinoWeinbergA4, yOmegaVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_three, hconj1, h1, map_ofNat] <;>
        (ring_nf; try simp only [h8, h7, h6, h5, h4, h3, hsum]; ring)
    · ext k; fin_cases k <;>
        simp [neutrinoWeinbergA4, yOmegaVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_three, hconj1, h1, map_ofNat] <;>
        (ring_nf; try simp only [h7, h6, h5, h4, h3, hsum]; ring)
    · ext k; fin_cases k <;>
        simp [neutrinoWeinbergA4, yOmegaVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_three, hconj1, h1, map_ofNat] <;>
        (ring_nf; try simp only [h8, h7, h6, h5, h4, h3, hsum]; ring)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [circulantA4, yOmegaVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_three, hconj1, h1, map_ofNat] <;>
        (ring_nf; try simp only [h6, h5, h4, h3, hsum]; ring)

end Cyclotomic360AndModularFlavor
end Work
