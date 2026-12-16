module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Work.Base.Coxeter3434
public import Work.D4CurvedHodgeAndHorosphereGravity
public import Work.D4DynamicalQCAGaugeConfinement

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curved `{3,4,3,4}` Many-Body Dynamical Gauge-QCA and Nested-Horosphere Continuum Limit

Scope: Six constructive algebraic, quantum-information, spectral, and analytic theorems for
many-body dynamical gauge-matter quantum cellular automata on curved `{3,4,3,4}` simplicial
complexes and nested `D_3` horosphere continuum limits:
(1) Universal exact local Gauss-law commutation `[U_curved, G_w] = 0` and unitarity for
    matter-link hopping, magnetic triangular plaquette flips, and diagonal electric/mass steps
    on arbitrary finite oriented curved simplicial 2-complexes, together with exact sector
    enumeration on the 4-vertex, 6-link, 3-triangle hinge (`1,024` full states, `8` singlet,
    `14` charge-pair, and `8` `SU(2)` Eulerian spin-network singlets);
(2) Exact two-qubit Horodecki CHSH criterion (`S_Horodecki = 2 √(M_1 + M_2)`), Tsirelson bound,
    Garg-Mermin critical efficiency `2 / (1 + √2)`, two-axis dephasing-plus-bit-flip Bell
    survival vs string-breaking decoherence dichotomy, and exact `2m = σ_0 L` crossover;
(3) Exact curved `{3,4,3,4}` hyperbolic-fan (`L_outer = 2L + 1`) vs flat `D_4` strip
    (`L_outer = L + 2`) transverse gap monotonicity, two-channel gap/energy inequalities, and
    exact sector-dimension recurrences (`3, 8, 21, 55` vs `3, 11, 41, 153`);
(4) Constructive nested-horosphere (`λ = 3 + 2√2`, `a_D = a_0 λ^{-D}`) norm-resolvent continuum
    limit bounds `≤ (Λ^4 / (9 m^4)) a_D^2` for the `O(3)`-quartic-isotropic 18-neighbor `D_3`
    horosphere Laplacian and `≤ (2 Λ^6 / (81 m^4)) a_D^4` for its Symanzik-improved extension;
(5) Exact discrete radial Sturm-Liouville summation-by-parts identity on nested horospheres,
    exact `δ`-independent Breitenlohner-Freedman stability (`m^2 L^2 ≥ -9/4`), and exact
    holographic scaling dimension law `Δ(Δ - 3) = m^2 L^2` with exact discrete `Δ = 3` mode;
(6) Explicit finite-cluster exponential walls (`2^65536 > 10^19660`), string-breaking Bell
    length ceiling `L_c = 2m / σ_0`, and BF instability below `-9/4`.

Does not prove: Thermodynamic-limit (`L ≥ 16` in 4D) exact many-body curved gauge-matter QCA
diagonalization or a non-perturbative interacting curved-space 4D Yang-Mills continuum limit.

Six public headline theorems:
1. `Work.Curved3434ManyBodyQCAAndHorosphereContinuum.thm_cmhc_curved_simplicial_gauss_law_and_sector_counting`
2. `Work.Curved3434ManyBodyQCAAndHorosphereContinuum.thm_cmhc_horodecki_chsh_and_string_breaking_decoherence`
3. `Work.Curved3434ManyBodyQCAAndHorosphereContinuum.thm_cmhc_curved_vs_flat_string_tension_and_transverse_gap`
4. `Work.Curved3434ManyBodyQCAAndHorosphereContinuum.thm_cmhc_nested_horosphere_d3_norm_resolvent_continuum`
5. `Work.Curved3434ManyBodyQCAAndHorosphereContinuum.thm_cmhc_discrete_horosphere_ads_bf_bound_and_scaling_law`
6. `Work.Curved3434ManyBodyQCAAndHorosphereContinuum.thm_cmhc_scope_boundaries_and_finite_cluster_obstructions`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace Curved3434ManyBodyQCAAndHorosphereContinuum

open scoped Matrix
open Work.D4DynamicalQCAGaugeConfinement
open Work.D4CurvedHodgeAndHorosphereGravity
open Work.Base.Coxeter3434

/-! ## Section 1: Arbitrary Finite Curved Simplicial 2-Complexes, Exact Local Gauss Law, & Sector Counting -/

/-- Boolean indicator cast to `ℤ` (`false ↦ 0`, `true ↦ 1`). -/
def boolZ (b : Bool) : ℤ := if b then 1 else 0

/-- Finite oriented simplicial 2-complex with `V` vertices, `E` directed edges, and `P` oriented
    triangular plaquettes satisfying exact closed-cycle boundary cancellation at every vertex. -/
structure SimplicialComplex (V E P : ℕ) where
  src : Fin E → Fin V
  dst : Fin E → Fin V
  noLoop : ∀ e : Fin E, src e ≠ dst e
  triEdge : Fin P → Fin 3 → Fin E
  triSign : Fin P → Fin 3 → ℤ
  triSignPM : ∀ (p : Fin P) (k : Fin 3), triSign p k = 1 ∨ triSign p k = -1
  triDistinct : ∀ (p : Fin P) (k₁ k₂ : Fin 3), k₁ ≠ k₂ → triEdge p k₁ ≠ triEdge p k₂
  triClosed : ∀ (p : Fin P) (w : Fin V),
    (∑ k : Fin 3, triSign p k *
      ((if src (triEdge p k) = w then (1 : ℤ) else 0) -
       (if dst (triEdge p k) = w then (1 : ℤ) else 0))) = 0

/-- Computational basis state `(matter, links)` of a spin-1/2 `U(1)` gauge-matter system on `(V, E)`. -/
abbrev GaugeMatterState (V E : ℕ) := (Fin V → Bool) × (Fin E → Bool)

/-- Exact integer local Gauss-law generator
    `G_w(n, b) = ∑_{src e = w} b_e - ∑_{dst e = w} b_e - (n_w - s_w)` at vertex `w : Fin V`. -/
def gaussCharge {V E P : ℕ} (C : SimplicialComplex V E P) (stag : Fin V → ℤ)
    (s : GaugeMatterState V E) (w : Fin V) : ℤ :=
  (∑ e : Fin E,
    ((if C.src e = w then boolZ (s.2 e) else 0) -
     (if C.dst e = w then boolZ (s.2 e) else 0))) -
  (boolZ (s.1 w) - stag w)

/-- Complex-valued diagonal Gauss-law matrix `G_w` on a finite basis `α`. -/
noncomputable def diagChargeMat {α : Type*} [DecidableEq α] (q : α → ℤ) : Matrix α α ℂ :=
  Matrix.diagonal (fun x => (q x : ℂ))

/-- Exact unitary two-level rotation `exp(-i θ X_partner)` generated by an arbitrary involution
    `partner : α → α` (`partner (partner x) = x`): fixes fixed points `partner x = x` and
    applies `[[cos θ, -i sin θ], [-i sin θ, cos θ]]` on every nontrivial 2-cycle `{x, partner x}`. -/
noncomputable def involutionUnitary {α : Type*} [DecidableEq α] (partner : α → α) (θ : ℝ) :
    Matrix α α ℂ :=
  fun i j =>
    if partner i = i then (if i = j then 1 else 0)
    else if i = j then (Real.cos θ : ℂ)
    else if partner i = j then -Complex.I * (Real.sin θ : ℂ)
    else 0

/-- Gauge-covariant matter-link hopping involution on edge `e`:
    swaps `(n_u = true, n_v = false, b_e = true) ↔ (n_u = false, n_v = true, b_e = false)`
    where `u = C.src e`, `v = C.dst e`, leaving all other basis states fixed. -/
def hopPartner {V E P : ℕ} (C : SimplicialComplex V E P) (e : Fin E)
    (s : GaugeMatterState V E) : GaugeMatterState V E :=
  let u := C.src e
  let v := C.dst e
  if (s.1 u = true ∧ s.1 v = false ∧ s.2 e = true) ∨
     (s.1 u = false ∧ s.1 v = true ∧ s.2 e = false) then
    (fun w => if w = u ∨ w = v then !s.1 w else s.1 w,
     fun e' => if e' = e then !s.2 e' else s.2 e')
  else s

/-- Magnetic triangular plaquette flip involution on triangle `p`:
    toggles all three links `triEdge p k` simultaneously iff they align in the forward cyclic
    orientation (`s_k = +1 → true`, `s_k = -1 → false`) or its exact reverse. -/
def plaqPartner {V E P : ℕ} (C : SimplicialComplex V E P) (p : Fin P)
    (s : GaugeMatterState V E) : GaugeMatterState V E :=
  let fwd : Bool :=
    (s.2 (C.triEdge p 0) == decide (C.triSign p 0 = 1)) &&
    (s.2 (C.triEdge p 1) == decide (C.triSign p 1 = 1)) &&
    (s.2 (C.triEdge p 2) == decide (C.triSign p 2 = 1))
  let rev : Bool :=
    (s.2 (C.triEdge p 0) == decide (C.triSign p 0 = -1)) &&
    (s.2 (C.triEdge p 1) == decide (C.triSign p 1 = -1)) &&
    (s.2 (C.triEdge p 2) == decide (C.triSign p 2 = -1))
  if fwd || rev then
    (s.1, fun e' =>
      if e' = C.triEdge p 0 ∨ e' = C.triEdge p 1 ∨ e' = C.triEdge p 2 then !s.2 e' else s.2 e')
  else s

/-- Diagonal phase unitary `exp(-i φ(s))` (covering electric `U_elec` and mass `U_mass` steps). -/
noncomputable def diagPhaseUnitary {α : Type*} [DecidableEq α] (phase : α → ℝ) : Matrix α α ℂ :=
  Matrix.diagonal (fun x => Complex.exp (-Complex.I * (phase x : ℂ)))

private theorem involutionUnitary_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (partner : α → α) (hInvol : ∀ x, partner (partner x) = x) (θ : ℝ) :
    (involutionUnitary partner θ)ᴴ * involutionUnitary partner θ = 1 := by
  have htrig : ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) = 1 := by
    exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq θ] :
      Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)
  have hcos : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsin : star (-Complex.I * (Real.sin θ : ℂ)) = Complex.I * (Real.sin θ : ℂ) := by
    rw [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  have hdiag : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
      Complex.I * (Real.sin θ : ℂ) * (-Complex.I * (Real.sin θ : ℂ)) = 1 := by
    ring_nf; simp only [Complex.I_sq]; linear_combination htrig
  have hoff : (Real.cos θ : ℂ) * (-Complex.I * (Real.sin θ : ℂ)) +
      Complex.I * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) = 0 := by ring
  have hEqPartner : ∀ k i : α, partner k = i ↔ k = partner i := by
    intro k i
    constructor
    · intro h; rw [← h, hInvol]
    · intro h; rw [h, hInvol]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : partner i = i
  · have hcol : ∀ k : α, involutionUnitary partner θ k i = if k = i then 1 else 0 := by
      intro k
      unfold involutionUnitary
      by_cases hk : partner k = k
      · simp [hk]
      · by_cases hki : k = i
        · subst hki; exact absurd hi hk
        · have hpk : partner k ≠ i := by
            intro hp
            have : k = partner i := (hEqPartner k i).mp hp
            rw [hi] at this
            exact hki this
          simp [hk, hki, hpk]
    simp only [Matrix.conjTranspose_apply, hcol, apply_ite star, star_one, star_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold involutionUnitary
    simp [hi]
  · have hpi_ne : partner i ≠ i := hi
    have hppi : partner (partner i) = i := hInvol i
    have hpi_not_fix : partner (partner i) ≠ partner i := by
      rw [hppi]; exact Ne.symm hpi_ne
    have hterm : ∀ k : α,
        star (involutionUnitary partner θ k i) * involutionUnitary partner θ k j =
        (if k = i then (Real.cos θ : ℂ) * involutionUnitary partner θ i j else 0) +
        (if k = partner i then
          Complex.I * (Real.sin θ : ℂ) * involutionUnitary partner θ (partner i) j else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki
        have hk_ne_p : k ≠ partner k := Ne.symm hpi_ne
        simp only [hk_ne_p, ↓reduceIte, add_zero]
        have hu : involutionUnitary partner θ k k = (Real.cos θ : ℂ) := by
          unfold involutionUnitary; simp [hpi_ne]
        rw [hu, hcos]
      · by_cases hkp : k = partner i
        · subst hkp
          simp only [hpi_ne, ↓reduceIte, zero_add]
          have hu : involutionUnitary partner θ (partner i) i = -Complex.I * (Real.sin θ : ℂ) := by
            simp only [involutionUnitary, hpi_ne, Ne.symm hpi_ne, hppi, ↓reduceIte]
          rw [hu, hsin]
        · have hzero : involutionUnitary partner θ k i = 0 := by
            unfold involutionUnitary
            by_cases hk : partner k = k
            · simp [hk, hki]
            · have hpk : partner k ≠ i := by
                intro hp; exact hkp ((hEqPartner k i).mp hp)
              simp [hk, hki, hpk]
          simp [hki, hkp, hzero]
    simp only [Matrix.conjTranspose_apply, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      have hu1 : involutionUnitary partner θ i i = (Real.cos θ : ℂ) := by
        unfold involutionUnitary; simp [hpi_ne]
      have hu2 : involutionUnitary partner θ (partner i) i = -Complex.I * (Real.sin θ : ℂ) := by
        simp only [involutionUnitary, hpi_ne, Ne.symm hpi_ne, hppi, ↓reduceIte]
      rw [hu1, hu2]; simp only [↓reduceIte]; exact hdiag
    · by_cases hpj : partner i = j
      · subst hpj
        have hu1 : involutionUnitary partner θ i (partner i) = -Complex.I * (Real.sin θ : ℂ) := by
          unfold involutionUnitary; simp [hpi_ne, hij]
        have hu2 : involutionUnitary partner θ (partner i) (partner i) = (Real.cos θ : ℂ) := by
          unfold involutionUnitary; simp [hpi_not_fix]
        rw [hu1, hu2]; simp only [hij, ↓reduceIte]; exact hoff
      · have hu1 : involutionUnitary partner θ i j = 0 := by
          unfold involutionUnitary; simp [hpi_ne, hij, hpj]
        have hu2 : involutionUnitary partner θ (partner i) j = 0 := by
          simp only [involutionUnitary, hpj, hppi, hij, Ne.symm hpi_ne, ↓reduceIte]
        rw [hu1, hu2]; simp [hij]

private theorem involutionUnitary_comm_diag {α : Type*} [Fintype α] [DecidableEq α]
    (partner : α → α) (q : α → ℤ) (hPres : ∀ x, q (partner x) = q x) (θ : ℝ) :
    matComm (involutionUnitary partner θ) (diagChargeMat q) = 0 := by
  ext i j
  simp only [matComm, Matrix.sub_apply, Matrix.zero_apply, diagChargeMat,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold involutionUnitary
  by_cases hi : partner i = i
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hi, hij]
  · by_cases hij : i = j
    · subst hij; simp only [hi, ↓reduceIte]; ring
    · by_cases hpj : partner i = j
      · subst hpj
        simp only [hi, hij, ↓reduceIte]
        rw [hPres i]
        ring
      · simp [hi, hij, hpj]

private theorem diagPhaseUnitary_unitary_and_comm {α : Type*} [Fintype α] [DecidableEq α]
    (phase : α → ℝ) (q : α → ℤ) :
    (diagPhaseUnitary phase)ᴴ * diagPhaseUnitary phase = 1 ∧
    matComm (diagPhaseUnitary phase) (diagChargeMat q) = 0 := by
  constructor
  · ext i j
    unfold diagPhaseUnitary
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Pi.star_apply, star_exp_neg_I_mul]
    · simp [hij]
  · unfold diagPhaseUnitary diagChargeMat matComm
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
    congr 1
    funext i
    ring

private theorem unitary_mul_and_comm {α : Type*} [Fintype α] [DecidableEq α]
    (U V D : Matrix α α ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hcU : matComm U D = 0) (hcV : matComm V D = 0) :
    (U * V)ᴴ * (U * V) = 1 ∧ matComm (U * V) D = 0 := by
  have hUD : U * D = D * U := sub_eq_zero.mp hcU
  have hVD : V * D = D * V := sub_eq_zero.mp hcV
  constructor
  · calc
      (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [hU, Matrix.mul_one]
      _ = 1 := hV
  · unfold matComm
    rw [sub_eq_zero]
    calc
      (U * V) * D = U * (V * D) := by simp only [Matrix.mul_assoc]
      _ = U * (D * V) := by rw [hVD]
      _ = (U * D) * V := by simp only [Matrix.mul_assoc]
      _ = (D * U) * V := by rw [hUD]
      _ = D * (U * V) := by simp only [Matrix.mul_assoc]

private theorem hopPartner_invol {V E P : ℕ} (C : SimplicialComplex V E P) (e : Fin E)
    (s : GaugeMatterState V E) :
    hopPartner C e (hopPartner C e s) = s := by
  rcases s with ⟨m, l⟩
  by_cases h1 : (m (C.src e) = true ∧ m (C.dst e) = false ∧ l e = true) ∨
      (m (C.src e) = false ∧ m (C.dst e) = true ∧ l e = false)
  · have hstep : hopPartner C e (m, l) =
        (fun w => if w = C.src e ∨ w = C.dst e then !m w else m w,
         fun e' => if e' = e then !l e' else l e') := by
      simp [hopPartner, h1]
    rw [hstep]
    have h2 :
        (m (C.src e) = false ∧ m (C.dst e) = true ∧ l e = false) ∨
        (m (C.src e) = true ∧ m (C.dst e) = false ∧ l e = true) := h1.symm
    simp only [hopPartner, eq_self, true_or, or_true, ↓reduceIte, Bool.not_eq_true',
      Bool.not_eq_false', h2]
    apply Prod.ext
    · funext w; by_cases hw : w = C.src e ∨ w = C.dst e <;> simp [hw]
    · funext e'; by_cases he : e' = e <;> simp [he]
  · have hstep : hopPartner C e (m, l) = (m, l) := by
      simp [hopPartner, h1]
    rw [hstep, hstep]

private theorem hopPartner_preserves_gauss {V E P : ℕ} (C : SimplicialComplex V E P)
    (stag : Fin V → ℤ) (e : Fin E) (s : GaugeMatterState V E) (w : Fin V) :
    gaussCharge C stag (hopPartner C e s) w = gaussCharge C stag s w := by
  have hne : C.src e ≠ C.dst e := C.noLoop e
  unfold hopPartner
  dsimp only
  split_ifs with hcond
  · unfold gaussCharge
    have hsum :
        (∑ e' : Fin E,
          ((if C.src e' = w then boolZ (if e' = e then !s.2 e' else s.2 e') else 0) -
           (if C.dst e' = w then boolZ (if e' = e then !s.2 e' else s.2 e') else 0))) -
        (∑ e' : Fin E,
          ((if C.src e' = w then boolZ (s.2 e') else 0) -
           (if C.dst e' = w then boolZ (s.2 e') else 0))) =
        ((if C.src e = w then boolZ (!s.2 e) - boolZ (s.2 e) else 0) -
         (if C.dst e = w then boolZ (!s.2 e) - boolZ (s.2 e) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      have hpoint : ∀ e' : Fin E,
          ((if C.src e' = w then boolZ (if e' = e then !s.2 e' else s.2 e') else 0) -
           (if C.dst e' = w then boolZ (if e' = e then !s.2 e' else s.2 e') else 0)) -
          ((if C.src e' = w then boolZ (s.2 e') else 0) -
           (if C.dst e' = w then boolZ (s.2 e') else 0)) =
          if e' = e then
            (if C.src e = w then boolZ (!s.2 e) - boolZ (s.2 e) else 0) -
            (if C.dst e = w then boolZ (!s.2 e) - boolZ (s.2 e) else 0)
          else 0 := by
        intro e'
        by_cases he : e' = e
        · subst he; split_ifs <;> ring
        · simp [he]
      simp only [hpoint, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only
    by_cases hwu : w = C.src e
    · subst hwu
      have hdv : C.dst e ≠ C.src e := Ne.symm hne
      simp only [↓reduceIte, hdv, sub_zero, true_or] at hsum ⊢
      rcases hcond with ⟨hu, _, hl⟩ | ⟨hu, _, hl⟩ <;>
        (simp only [hu, hl, Bool.not_true, Bool.not_false, boolZ] at hsum ⊢; linarith)
    · by_cases hwv : w = C.dst e
      · subst hwv
        have hsu : C.src e ≠ C.dst e := hne
        simp only [hsu, ↓reduceIte, zero_sub, or_true] at hsum ⊢
        rcases hcond with ⟨_, hv, hl⟩ | ⟨_, hv, hl⟩ <;>
          (simp only [hv, hl, Bool.not_true, Bool.not_false, boolZ] at hsum ⊢; linarith)
      · have hsu : C.src e ≠ w := Ne.symm hwu
        have hdv : C.dst e ≠ w := Ne.symm hwv
        simp only [hsu, hdv, ↓reduceIte, sub_self, hwu, hwv, or_self] at hsum ⊢
        linarith
  · rfl

private theorem boolZ_not_sub (b : Bool) (sgn : ℤ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    (b = decide (sgn = 1) → boolZ (!b) - boolZ b = -sgn) ∧
    (b = decide (sgn = -1) → boolZ (!b) - boolZ b = sgn) := by
  rcases hsgn with rfl | rfl <;> cases b <;> simp [boolZ]

private theorem plaqPartner_invol {V E P : ℕ} (C : SimplicialComplex V E P) (p : Fin P)
    (s : GaugeMatterState V E) :
    plaqPartner C p (plaqPartner C p s) = s := by
  rcases s with ⟨m, l⟩
  have hflip : ∀ (b : Bool) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
      (((!b) == decide (sgn = 1)) = (b == decide (sgn = -1))) ∧
      (((!b) == decide (sgn = -1)) = (b == decide (sgn = 1))) := by
    intro b sgn hs; rcases hs with rfl | rfl <;> cases b <;> decide
  have hf0 := hflip (l (C.triEdge p 0)) (C.triSign p 0) (C.triSignPM p 0)
  have hf1 := hflip (l (C.triEdge p 1)) (C.triSign p 1) (C.triSignPM p 1)
  have hf2 := hflip (l (C.triEdge p 2)) (C.triSign p 2) (C.triSignPM p 2)
  by_cases h1 :
      (((l (C.triEdge p 0) == decide (C.triSign p 0 = 1)) &&
        (l (C.triEdge p 1) == decide (C.triSign p 1 = 1)) &&
        (l (C.triEdge p 2) == decide (C.triSign p 2 = 1))) ||
       ((l (C.triEdge p 0) == decide (C.triSign p 0 = -1)) &&
        (l (C.triEdge p 1) == decide (C.triSign p 1 = -1)) &&
        (l (C.triEdge p 2) == decide (C.triSign p 2 = -1)))) = true
  · have hstep : plaqPartner C p (m, l) =
        (m, fun e' =>
          if e' = C.triEdge p 0 ∨ e' = C.triEdge p 1 ∨ e' = C.triEdge p 2 then !l e' else l e') := by
      simp [plaqPartner, h1]
    rw [hstep]
    simp only [plaqPartner, eq_self, true_or, or_true, ↓reduceIte,
      hf0.1, hf0.2, hf1.1, hf1.2, hf2.1, hf2.2]
    rw [Bool.or_comm]
    simp only [h1, ↓reduceIte]
    apply Prod.ext
    · rfl
    · funext e'
      by_cases he : e' = C.triEdge p 0 ∨ e' = C.triEdge p 1 ∨ e' = C.triEdge p 2 <;> simp [he]
  · have hstep : plaqPartner C p (m, l) = (m, l) := by
      simp [plaqPartner, h1]
    rw [hstep, hstep]

private theorem plaqPartner_preserves_gauss {V E P : ℕ} (C : SimplicialComplex V E P)
    (stag : Fin V → ℤ) (p : Fin P) (s : GaugeMatterState V E) (w : Fin V) :
    gaussCharge C stag (plaqPartner C p s) w = gaussCharge C stag s w := by
  have hd01 : C.triEdge p 0 ≠ C.triEdge p 1 := C.triDistinct p 0 1 (by decide)
  have hd02 : C.triEdge p 0 ≠ C.triEdge p 2 := C.triDistinct p 0 2 (by decide)
  have hd12 : C.triEdge p 1 ≠ C.triEdge p 2 := C.triDistinct p 1 2 (by decide)
  unfold plaqPartner
  dsimp only
  split_ifs with hcond
  · unfold gaussCharge
    dsimp only
    suffices hdiff :
        (∑ e' : Fin E,
          ((if C.src e' = w then boolZ (if e' = C.triEdge p 0 ∨ e' = C.triEdge p 1 ∨ e' = C.triEdge p 2
              then !s.2 e' else s.2 e') else 0) -
           (if C.dst e' = w then boolZ (if e' = C.triEdge p 0 ∨ e' = C.triEdge p 1 ∨ e' = C.triEdge p 2
              then !s.2 e' else s.2 e') else 0))) -
        (∑ e' : Fin E,
          ((if C.src e' = w then boolZ (s.2 e') else 0) -
           (if C.dst e' = w then boolZ (s.2 e') else 0))) = 0 by
      linarith
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ e' : Fin E,
        ((if C.src e' = w then boolZ (if e' = C.triEdge p 0 ∨ e' = C.triEdge p 1 ∨ e' = C.triEdge p 2
            then !s.2 e' else s.2 e') else 0) -
         (if C.dst e' = w then boolZ (if e' = C.triEdge p 0 ∨ e' = C.triEdge p 1 ∨ e' = C.triEdge p 2
            then !s.2 e' else s.2 e') else 0)) -
        ((if C.src e' = w then boolZ (s.2 e') else 0) -
         (if C.dst e' = w then boolZ (s.2 e') else 0)) =
        (if e' = C.triEdge p 0 then
          (boolZ (!s.2 (C.triEdge p 0)) - boolZ (s.2 (C.triEdge p 0))) *
            ((if C.src (C.triEdge p 0) = w then (1 : ℤ) else 0) -
             (if C.dst (C.triEdge p 0) = w then (1 : ℤ) else 0)) else 0) +
        (if e' = C.triEdge p 1 then
          (boolZ (!s.2 (C.triEdge p 1)) - boolZ (s.2 (C.triEdge p 1))) *
            ((if C.src (C.triEdge p 1) = w then (1 : ℤ) else 0) -
             (if C.dst (C.triEdge p 1) = w then (1 : ℤ) else 0)) else 0) +
        (if e' = C.triEdge p 2 then
          (boolZ (!s.2 (C.triEdge p 2)) - boolZ (s.2 (C.triEdge p 2))) *
            ((if C.src (C.triEdge p 2) = w then (1 : ℤ) else 0) -
             (if C.dst (C.triEdge p 2) = w then (1 : ℤ) else 0)) else 0) := by
      intro e'
      by_cases h0 : e' = C.triEdge p 0
      · subst h0
        simp only [↓reduceIte, true_or, hd01, hd02, add_zero]
        split_ifs <;> ring
      · by_cases h1 : e' = C.triEdge p 1
        · subst h1
          simp only [h0, ↓reduceIte, true_or, or_true, hd12, zero_add, add_zero]
          split_ifs <;> ring
        · by_cases h2 : e' = C.triEdge p 2
          · subst h2
            simp only [h0, h1, ↓reduceIte, or_true, zero_add]
            split_ifs <;> ring
          · simp [h0, h1, h2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hclosed := C.triClosed p w
    simp only [Fin.sum_univ_three] at hclosed
    rcases Bool.or_eq_true_iff.mp hcond with hfwd | hrev
    · simp only [Bool.and_eq_true, beq_iff_eq] at hfwd
      have hd0 := (boolZ_not_sub (s.2 (C.triEdge p 0)) (C.triSign p 0) (C.triSignPM p 0)).1 hfwd.1.1
      have hd1 := (boolZ_not_sub (s.2 (C.triEdge p 1)) (C.triSign p 1) (C.triSignPM p 1)).1 hfwd.1.2
      have hd2 := (boolZ_not_sub (s.2 (C.triEdge p 2)) (C.triSign p 2) (C.triSignPM p 2)).1 hfwd.2
      rw [hd0, hd1, hd2]
      linarith
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrev
      have hd0 := (boolZ_not_sub (s.2 (C.triEdge p 0)) (C.triSign p 0) (C.triSignPM p 0)).2 hrev.1.1
      have hd1 := (boolZ_not_sub (s.2 (C.triEdge p 1)) (C.triSign p 1) (C.triSignPM p 1)).2 hrev.1.2
      have hd2 := (boolZ_not_sub (s.2 (C.triEdge p 2)) (C.triSign p 2) (C.triSignPM p 2)).2 hrev.2
      rw [hd0, hd1, hd2]
      linarith
  · rfl

/-- Explicit curved 4-vertex, 6-link, 3-triangle hinge (`Cluster A`, `K_4` hinge) as a
    `SimplicialComplex 4 6 3` matching the Rust suite. -/
def clusterAComplex : SimplicialComplex 4 6 3 where
  src := ![0, 1, 0, 0, 1, 2]
  dst := ![1, 2, 2, 3, 3, 3]
  noLoop := by decide
  triEdge := ![![0, 1, 2], ![0, 4, 3], ![1, 5, 4]]
  triSign := ![![1, 1, -1], ![1, 1, -1], ![1, 1, -1]]
  triSignPM := by decide
  triDistinct := by decide
  triClosed := by decide

/-- Bitwise integer Gauss charge `G_w` for computational basis state `s : Fin 1024` on Cluster A
    (`n_v = bit v`, `b_e = bit (4 + e)`, staggered offsets `(0, 1, 0, 1)`). -/
def clusterABitGauss (s : Fin 1024) (w : Fin 4) : ℤ :=
  let bit : ℕ → ℤ := fun k => if (s.val / (2 ^ k)) % 2 = 1 then 1 else 0
  match w.val with
  | 0 => bit 4 + bit 6 + bit 7 - bit 0
  | 1 => bit 5 + bit 8 - bit 4 - (bit 1 - 1)
  | 2 => bit 9 - bit 5 - bit 6 - bit 2
  | _ => -bit 7 - bit 8 - bit 9 - (bit 3 - 1)

/-- Exact count of states in `Fin 16 × Fin 64` (`16 * 64 = 1,024`) belonging to Gauss sector
    `(q0, q1, q2, q3)` on Cluster A, factored for instant kernel decidability. -/
def clusterASectorCount (q0 q1 q2 q3 : ℤ) : ℕ :=
  ∑ m : Fin 16, ∑ l : Fin 64,
    let s : Fin 1024 := ⟨m.val + 16 * l.val, by omega⟩
    if clusterABitGauss s 0 = q0 ∧ clusterABitGauss s 1 = q1 ∧
       clusterABitGauss s 2 = q2 ∧ clusterABitGauss s 3 = q3 then 1 else 0

/-- Exact count of Eulerian (`SU(2)` singlet) edge subsets among all `2^6 = 64` subgraphs of `K_4`. -/
def su2K4EulerianSingletCount : ℕ :=
  ∑ m : Fin 64,
    let b : ℕ → ℕ := fun e => (m.val / (2 ^ e)) % 2
    if (b 0 + b 2 + b 3) % 2 = 0 ∧ (b 0 + b 1 + b 4) % 2 = 0 ∧
       (b 1 + b 2 + b 5) % 2 = 0 ∧ (b 3 + b 4 + b 5) % 2 = 0 then 1 else 0

private theorem clusterA_sector_counts :
    clusterASectorCount 0 0 0 0 = 8 ∧
    clusterASectorCount 1 0 0 (-1) = 14 ∧
    clusterASectorCount 1 1 (-1) (-1) = 24 ∧
    su2K4EulerianSingletCount = 8 := by
  decide

/-- **Headline Theorem 1 (`thm_cmhc_curved_simplicial_gauss_law_and_sector_counting`):**
    Proves on ANY finite oriented curved simplicial 2-complex `(V, E, P)`:
    (1) exact unitarity and exact local Gauss-law commutation `[U_hop(e, θ), G_w] = 0` at every
        vertex `w` for every matter-link hopping step;
    (2) exact unitarity and exact local Gauss-law commutation `[U_plaq(p, φ), G_w] = 0` at every
        vertex `w` for every triangular magnetic plaquette step;
    (3) exact unitarity and all-time Heisenberg invariance `(U_curvedᴴ)^t G_w U_curved^t = G_w`
        for composed QCA steps `U_curved = U_plaq · U_hop · U_diag`;
    (4) exact sector enumeration on the 4-vertex, 6-link, 3-triangle curved hinge Cluster A
        (`1,024` full states, `8` singlet, `14` static charge-pair, `24` largest sector, and `8`
        `SU(2)` Eulerian spin-network singlets on `K_4`). -/
theorem thm_cmhc_curved_simplicial_gauss_law_and_sector_counting :
    (∀ {V E P : ℕ} (C : SimplicialComplex V E P) (stag : Fin V → ℤ)
        (e : Fin E) (p : Fin P) (phase : GaugeMatterState V E → ℝ) (θ φ : ℝ),
        let uHop := involutionUnitary (hopPartner C e) θ
        let uPlaq := involutionUnitary (plaqPartner C p) φ
        let uDiag := diagPhaseUnitary phase
        let uCurved := uPlaq * (uHop * uDiag)
        (uHopᴴ * uHop = 1 ∧ uPlaqᴴ * uPlaq = 1 ∧ uDiagᴴ * uDiag = 1 ∧ uCurvedᴴ * uCurved = 1) ∧
        (∀ w : Fin V,
          let gw := diagChargeMat (fun s => gaussCharge C stag s w)
          matComm uHop gw = 0 ∧ matComm uPlaq gw = 0 ∧ matComm uDiag gw = 0 ∧
          matComm uCurved gw = 0 ∧ ∀ t : ℕ, (uCurvedᴴ) ^ t * gw * uCurved ^ t = gw)) ∧
    (clusterASectorCount 0 0 0 0 = 8 ∧
     clusterASectorCount 1 0 0 (-1) = 14 ∧
     clusterASectorCount 1 1 (-1) (-1) = 24 ∧
     su2K4EulerianSingletCount = 8) := by
  refine ⟨?_, clusterA_sector_counts⟩
  intro V E P C stag e p phase θ φ
  dsimp only
  have hHopU := involutionUnitary_unitary (hopPartner C e) (hopPartner_invol C e) θ
  have hPlaqU := involutionUnitary_unitary (plaqPartner C p) (plaqPartner_invol C p) φ
  have hDiag0 := diagPhaseUnitary_unitary_and_comm phase (fun _ => (0 : ℤ))
  have hDiagU : (diagPhaseUnitary phase)ᴴ * diagPhaseUnitary phase = 1 := hDiag0.1
  have hHD : (involutionUnitary (hopPartner C e) θ * diagPhaseUnitary phase)ᴴ *
      (involutionUnitary (hopPartner C e) θ * diagPhaseUnitary phase) = 1 := by
    calc
      (involutionUnitary (hopPartner C e) θ * diagPhaseUnitary phase)ᴴ *
          (involutionUnitary (hopPartner C e) θ * diagPhaseUnitary phase)
          = (diagPhaseUnitary phase)ᴴ *
            ((involutionUnitary (hopPartner C e) θ)ᴴ * involutionUnitary (hopPartner C e) θ) *
            diagPhaseUnitary phase := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hHopU, Matrix.mul_one, hDiagU]
  have hCurvedU :
      (involutionUnitary (plaqPartner C p) φ *
        (involutionUnitary (hopPartner C e) θ * diagPhaseUnitary phase))ᴴ *
      (involutionUnitary (plaqPartner C p) φ *
        (involutionUnitary (hopPartner C e) θ * diagPhaseUnitary phase)) = 1 := by
    calc
      (involutionUnitary (plaqPartner C p) φ *
        (involutionUnitary (hopPartner C e) θ * diagPhaseUnitary phase))ᴴ *
      (involutionUnitary (plaqPartner C p) φ *
        (involutionUnitary (hopPartner C e) θ * diagPhaseUnitary phase))
          = (involutionUnitary (hopPartner C e) θ * diagPhaseUnitary phase)ᴴ *
            ((involutionUnitary (plaqPartner C p) φ)ᴴ * involutionUnitary (plaqPartner C p) φ) *
            (involutionUnitary (hopPartner C e) θ * diagPhaseUnitary phase) := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPlaqU, Matrix.mul_one, hHD]
  refine ⟨⟨hHopU, hPlaqU, hDiagU, hCurvedU⟩, ?_⟩
  intro w
  let q : GaugeMatterState V E → ℤ := fun s => gaussCharge C stag s w
  have hcHop : matComm (involutionUnitary (hopPartner C e) θ) (diagChargeMat q) = 0 :=
    involutionUnitary_comm_diag (hopPartner C e) q (fun s => hopPartner_preserves_gauss C stag e s w) θ
  have hcPlaq : matComm (involutionUnitary (plaqPartner C p) φ) (diagChargeMat q) = 0 :=
    involutionUnitary_comm_diag (plaqPartner C p) q (fun s => plaqPartner_preserves_gauss C stag p s w) φ
  have hcDiag : matComm (diagPhaseUnitary phase) (diagChargeMat q) = 0 :=
    (diagPhaseUnitary_unitary_and_comm phase q).2
  have hStep1 := unitary_mul_and_comm _ _ (diagChargeMat q) hHopU hDiagU hcHop hcDiag
  have hStep2 := unitary_mul_and_comm _ _ (diagChargeMat q) hPlaqU hStep1.1 hcPlaq hStep1.2
  refine ⟨hcHop, hcPlaq, hcDiag, hStep2.2, ?_⟩
  intro t
  exact unitary_comm_heisenberg_invariant _ (diagChargeMat q) hStep2.1 (sub_eq_zero.mp hStep2.2) t

/-! ## Section 2: Horodecki Bell-CHSH Criterion, Garg-Mermin Threshold, & String-Breaking Decoherence -/

/-- Horodecki optimal two-qubit CHSH value `S_Horodecki = 2 √(M_1 + M_2)` from the two largest
    eigenvalues `M_1 ≥ M_2 ≥ 0` of `Tᵀ T`. -/
noncomputable def horodeckiCHSH (m1 m2 : ℝ) : ℝ :=
  2 * Real.sqrt (m1 + m2)

/-- Detection-inefficiency Garg-Mermin effective CHSH `S_GM(η) = η² S_Horodecki + 2 (1 - η)²`. -/
noncomputable def gargMerminCHSH (m1 m2 eta : ℝ) : ℝ :=
  eta ^ 2 * horodeckiCHSH m1 m2 + 2 * (1 - eta) ^ 2

/-- Two-axis dephasing (`p_z`) plus bit-flip (`p_x`) decohered Bell-diagonal eigenvalue sum
    `M_1 + M_2 = (1 - 2 p_x)² + (1 - 2 p_z)²` for an endpoint Bell pair coupled to a dynamical
    gauge-matter flux tube. -/
def twoAxisBellSum (px pz : ℝ) : ℝ :=
  (1 - 2 * px) ^ 2 + (1 - 2 * pz) ^ 2

/-- Bare electric string energy `E_string = (g² / 2) L` versus broken two-meson energy `2 m`. -/
noncomputable def stringEnergyDiff (gSq L mass : ℝ) : ℝ :=
  2 * mass - (gSq / 2) * L

/-- **Headline Theorem 2 (`thm_cmhc_horodecki_chsh_and_string_breaking_decoherence`):**
    Proves (1) exact Horodecki Bell-violation criterion `2 < S_Horodecki ↔ 1 < M_1 + M_2`,
    (2) Tsirelson ceiling `S_Horodecki ≤ 2 √2` saturated at `M_1 = M_2 = 1`,
    (3) exact Garg-Mermin critical detection efficiency `η_c = 2 / (1 + √2)` (`S_GM(1, 1, η_c) = 2`),
    (4) two-axis decoherence dichotomy (unbroken confined string `0 ≤ p_x, p_z ≤ 1/20` preserves
        `S_Horodecki > 25/10` and `S_GM(9/10) > 2`, while broken screened pair-creation window
        `1/4 ≤ p_x, p_z ≤ 3/4` forces `S_Horodecki ≤ 2`), and
    (5) exact string-breaking energetic threshold `2m = (g²/2) L` (`m_c = 3` at `g² = 4, L = 3`). -/
theorem thm_cmhc_horodecki_chsh_and_string_breaking_decoherence :
    (∀ m1 m2 : ℝ, 0 ≤ m1 → 0 ≤ m2 →
      (2 < horodeckiCHSH m1 m2 ↔ 1 < m1 + m2) ∧
      (horodeckiCHSH m1 m2 ≤ 2 ↔ m1 + m2 ≤ 1)) ∧
    (∀ m1 m2 : ℝ, m1 ≤ 1 → m2 ≤ 1 →
      horodeckiCHSH m1 m2 ≤ 2 * Real.sqrt 2 ∧ horodeckiCHSH 1 1 = 2 * Real.sqrt 2) ∧
    (gargMerminCHSH 1 1 (2 / (1 + Real.sqrt 2)) = 2) ∧
    (∀ px pz : ℝ, 0 ≤ px → px ≤ 1 / 20 → 0 ≤ pz → pz ≤ 1 / 20 →
      (25 / 10 : ℝ) < horodeckiCHSH ((1 - 2 * px) ^ 2) ((1 - 2 * pz) ^ 2) ∧
      2 < gargMerminCHSH ((1 - 2 * px) ^ 2) ((1 - 2 * pz) ^ 2) (9 / 10)) ∧
    (∀ px pz : ℝ, 1 / 4 ≤ px → px ≤ 3 / 4 → 1 / 4 ≤ pz → pz ≤ 3 / 4 →
      horodeckiCHSH ((1 - 2 * px) ^ 2) ((1 - 2 * pz) ^ 2) ≤ 2) ∧
    ((∀ gSq L mass : ℝ, stringEnergyDiff gSq L mass < 0 ↔ 2 * mass < (gSq / 2) * L) ∧
     stringEnergyDiff 4 3 3 = 0) := by
  have hSqrt2Pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hSqrt2Sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m1 m2 hm1 hm2
    have hnn : 0 ≤ m1 + m2 := by linarith
    constructor
    · unfold horodeckiCHSH
      constructor
      · intro h
        have h1 : 1 < Real.sqrt (m1 + m2) := by linarith
        have h2 := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1) h1
        rw [Real.mul_self_sqrt hnn] at h2
        linarith
      · intro h
        have h1 : Real.sqrt 1 < Real.sqrt (m1 + m2) := Real.sqrt_lt_sqrt (by norm_num) h
        rw [Real.sqrt_one] at h1
        linarith
    · unfold horodeckiCHSH
      constructor
      · intro h
        have h1 : Real.sqrt (m1 + m2) ≤ 1 := by linarith
        have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
        rw [Real.mul_self_sqrt hnn] at h2
        linarith
      · intro h
        have h1 : Real.sqrt (m1 + m2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
        rw [Real.sqrt_one] at h1
        linarith
  · intro m1 m2 hm1 hm2
    unfold horodeckiCHSH
    refine ⟨?_, by norm_num⟩
    have hle : Real.sqrt (m1 + m2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
    linarith
  · unfold gargMerminCHSH horodeckiCHSH
    have hden : (1 + Real.sqrt 2 : ℝ) ≠ 0 := by linarith
    have h1 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h1]
    field_simp [hden]
    nlinarith [hSqrt2Sq]
  · intro px pz hpx0 hpx1 hpz0 hpz1
    have hsum : (162 / 100 : ℝ) ≤ (1 - 2 * px) ^ 2 + (1 - 2 * pz) ^ 2 := by nlinarith
    have hgt : (625 / 400 : ℝ) < (1 - 2 * px) ^ 2 + (1 - 2 * pz) ^ 2 := by linarith
    have hsq : (25 / 20 : ℝ) < Real.sqrt ((1 - 2 * px) ^ 2 + (1 - 2 * pz) ^ 2) := by
      have h1 : Real.sqrt (625 / 400) < Real.sqrt ((1 - 2 * px) ^ 2 + (1 - 2 * pz) ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) hgt
      have h2 : Real.sqrt (625 / 400) = 25 / 20 := by
        rw [show (625 / 400 : ℝ) = (25 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hchsh : (25 / 10 : ℝ) < horodeckiCHSH ((1 - 2 * px) ^ 2) ((1 - 2 * pz) ^ 2) := by
      unfold horodeckiCHSH; linarith
    refine ⟨hchsh, ?_⟩
    unfold gargMerminCHSH
    linarith
  · intro px pz hpx0 hpx1 hpz0 hpz1
    unfold horodeckiCHSH
    have hle : (1 - 2 * px) ^ 2 + (1 - 2 * pz) ^ 2 ≤ 1 := by nlinarith
    have hs : Real.sqrt ((1 - 2 * px) ^ 2 + (1 - 2 * pz) ^ 2) ≤ Real.sqrt 1 :=
      Real.sqrt_le_sqrt hle
    rw [Real.sqrt_one] at hs
    linarith
  · constructor
    · intro gSq L mass; unfold stringEnergyDiff; constructor <;> intro h <;> linarith
    · unfold stringEnergyDiff; norm_num

/-! ## Section 3: Curved `{3,4,3,4}` Hyperbolic Fan vs Flat `D_4` Strip Transverse Mass Gap & Sector Growth -/

/-- Outer parallel detour length `L + 2` on the flat `D_4` triangular strip (`ΔL_flat = 2`). -/
def flatOuterLength (L : ℕ) : ℕ := L + 2

/-- Outer stretched hyperbolic-arc length `2 L + 1` on the curved `{3,4,3,4}` fan (`ΔL_curv = L + 1`). -/
def curvedOuterLength (L : ℕ) : ℕ := 2 * L + 1

/-- Two-channel transverse excitation gap `Δ_2(Δ, K) = √(Δ² + 4 K²)` for bare detuning `Δ` and
    plaquette coupling `K`. -/
noncomputable def twoChannelGap (Δ K : ℝ) : ℝ :=
  Real.sqrt (Δ ^ 2 + 4 * K ^ 2)

/-- Two-channel dressed ground-state energy `E_0(E_bare, Δ, K) = E_bare + (Δ - √(Δ² + 4 K²)) / 2`. -/
noncomputable def twoChannelGroundEnergy (eBare Δ K : ℝ) : ℝ :=
  eBare + (Δ - Real.sqrt (Δ ^ 2 + 4 * K ^ 2)) / 2

/-- Exact DAG `2 × 2` transfer matrix `M_flat = [[2, 1], [1, 1]]` counting directed unit-flux
    `0 → L` paths `(s_k, r_k)` reaching spine vertex `k` and rail vertex `w_k` on `FlatStrip(L)`:
    `r_{k+1} = s_k + r_k`, `s_{k+1} = s_k + r_{k+1} = 2 s_k + r_k`. -/
def flatTransferMat : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1]

/-- Exact DAG `2 × 2` transfer matrix `M_curv = [[3, 1], [2, 1]]` counting directed unit-flux
    `0 → L` paths `(s_k, w_k)` reaching spine vertex `k` and arc vertex `u_{2k-1}` on `CurvedFan(L)`:
    `w_{k+1} = 2 s_k + w_k`, `s_{k+1} = s_k + w_{k+1} = 3 s_k + w_k`. -/
def curvedTransferMat : Matrix (Fin 2) (Fin 2) ℤ := !![3, 1; 2, 1]

/-- Exact DAG path-count transfer state `(s_k, r_k)` on `FlatStrip(k)` starting from `(1, 1)`. -/
def flatTransferState : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
      let p := flatTransferState n
      (2 * p.1 + p.2, p.1 + p.2)

/-- Exact DAG path-count transfer state `(s_k, w_k)` on `CurvedFan(k)` starting from `(1, 0)`. -/
def curvedTransferState : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 =>
      let p := curvedTransferState n
      (3 * p.1 + p.2, 2 * p.1 + p.2)

/-- Exact pure-gauge connected flux-tube sector dimension recurrence on `FlatStrip(L)`:
    `a_flat(0) = 1, a_flat(1) = 3, a_flat(L + 2) = 3 a_flat(L + 1) - a_flat(L)` (`3, 8, 21, 55`). -/
def flatStripSectorDim : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => 3 * flatStripSectorDim (n + 1) - flatStripSectorDim n

/-- Exact pure-gauge connected flux-tube sector dimension recurrence on `CurvedFan(L)`:
    `a_curv(0) = 1, a_curv(1) = 3, a_curv(L + 2) = 4 a_curv(L + 1) - a_curv(L)` (`3, 11, 41, 153`). -/
def curvedFanSectorDim : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => 4 * curvedFanSectorDim (n + 1) - curvedFanSectorDim n

private theorem flatTransferMat_cayley_hamilton :
    flatTransferMat ^ 2 - (3 : ℤ) • flatTransferMat + 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem curvedTransferMat_cayley_hamilton :
    curvedTransferMat ^ 2 - (4 : ℤ) • curvedTransferMat + 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem flatTransferState_recurrence (n : ℕ) :
    (flatTransferState (n + 2)).1 + (flatTransferState n).1 =
    3 * (flatTransferState (n + 1)).1 := by
  simp only [flatTransferState]; omega

private theorem curvedTransferState_recurrence (n : ℕ) :
    (curvedTransferState (n + 2)).1 + (curvedTransferState n).1 =
    4 * (curvedTransferState (n + 1)).1 := by
  simp only [curvedTransferState]; omega

private theorem flatTransferState_eq_flatStripSectorDim : ∀ n : ℕ,
    (flatTransferState n).1 = flatStripSectorDim n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      have h0 := flatTransferState_eq_flatStripSectorDim k
      have h1 := flatTransferState_eq_flatStripSectorDim (k + 1)
      have hrec := flatTransferState_recurrence k
      have hdef : flatStripSectorDim (k + 2) =
          3 * flatStripSectorDim (k + 1) - flatStripSectorDim k := rfl
      omega

private theorem curvedTransferState_eq_curvedFanSectorDim : ∀ n : ℕ,
    (curvedTransferState n).1 = curvedFanSectorDim n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      have h0 := curvedTransferState_eq_curvedFanSectorDim k
      have h1 := curvedTransferState_eq_curvedFanSectorDim (k + 1)
      have hrec := curvedTransferState_recurrence k
      have hdef : curvedFanSectorDim (k + 2) =
          4 * curvedFanSectorDim (k + 1) - curvedFanSectorDim k := rfl
      omega

private theorem flatStripSectorDim_mono_step : ∀ n : ℕ,
    flatStripSectorDim n ≤ flatStripSectorDim (n + 1)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have ih1 : flatStripSectorDim (k + 1) ≤ flatStripSectorDim (k + 2) :=
        flatStripSectorDim_mono_step (k + 1)
      have hstep : flatStripSectorDim (k + 2 + 1) =
          3 * flatStripSectorDim (k + 2) - flatStripSectorDim (k + 1) := rfl
      omega

private theorem curvedFanSectorDim_mono_step : ∀ n : ℕ,
    curvedFanSectorDim n ≤ curvedFanSectorDim (n + 1)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have ih1 : curvedFanSectorDim (k + 1) ≤ curvedFanSectorDim (k + 2) :=
        curvedFanSectorDim_mono_step (k + 1)
      have hstep : curvedFanSectorDim (k + 2 + 1) =
          4 * curvedFanSectorDim (k + 2) - curvedFanSectorDim (k + 1) := rfl
      omega

private theorem flatStrip_lt_curvedFan_aux : ∀ n : ℕ,
    flatStripSectorDim n ≤ curvedFanSectorDim n ∧
    (2 ≤ n → flatStripSectorDim n < curvedFanSectorDim n) ∧
    (1 ≤ n → flatStripSectorDim (n + 1) - flatStripSectorDim n <
      curvedFanSectorDim (n + 1) - curvedFanSectorDim n)
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
      have ih := flatStrip_lt_curvedFan_aux (m + 1)
      have hfm1 := flatStripSectorDim_mono_step m
      have hfm2 := flatStripSectorDim_mono_step (m + 1)
      have hcm1 := curvedFanSectorDim_mono_step m
      have hcm2 := curvedFanSectorDim_mono_step (m + 1)
      have hStepF : flatStripSectorDim (m + 2) =
          3 * flatStripSectorDim (m + 1) - flatStripSectorDim m := rfl
      have hStepC : curvedFanSectorDim (m + 2) =
          4 * curvedFanSectorDim (m + 1) - curvedFanSectorDim m := rfl
      have hStepF3 : flatStripSectorDim (m + 2 + 1) =
          3 * flatStripSectorDim (m + 2) - flatStripSectorDim (m + 1) := rfl
      have hStepC3 : curvedFanSectorDim (m + 2 + 1) =
          4 * curvedFanSectorDim (m + 2) - curvedFanSectorDim (m + 1) := rfl
      have hlt : flatStripSectorDim (m + 2) < curvedFanSectorDim (m + 2) := by
        have hle := ih.1
        cases m with
        | zero => decide
        | succ r =>
          have hdiff := ih.2.2 (by omega)
          omega
      refine ⟨le_of_lt hlt, fun _ => hlt, fun _ => ?_⟩
      have hle := ih.1
      omega

/-- **Headline Theorem 3 (`thm_cmhc_curved_vs_flat_string_tension_and_transverse_gap`):**
    Proves (1) exact hyperbolic outer-arc stretching `L_outer_flat(L) = L + 2 < 2 L + 1 = L_outer_curv(L)`
    for all `L ≥ 2` (with equality `3 = 3` at `L = 1`),
    (2) strictly larger bare transverse flux-tube energy gap `(L + 1) σ_0 > 2 σ_0` for `L ≥ 2`,
    (3) strict monotonicity of both two-channel transverse gap `Δ_2(Δ, K)` and dressed ground-state
        energy `E_0(E_bare, Δ, K)` in the transverse detuning `Δ > 0` for every plaquette coupling
        `K > 0` (hyperbolic stretching strictly increases both transverse mass gap and effective
        two-channel string energy!), and
    (4) exact DAG `2 × 2` transfer-matrix Cayley-Hamilton identities
        (`M_flat² - 3 M_flat + I = 0`, `M_curv² - 4 M_curv + I = 0`) deriving the pure-gauge
        sector-dimension recurrences (`3, 8, 21, 55` on `FlatStrip` vs `3, 11, 41, 153` on
        `CurvedFan`, with `flatStripSectorDim L < curvedFanSectorDim L` for all `L ≥ 2`), linked
        to `Work.Base.Coxeter3434.shellFloor_gt_pow4` (`D^4 < 18^D`). -/
theorem thm_cmhc_curved_vs_flat_string_tension_and_transverse_gap :
    (flatOuterLength 1 = 3 ∧ curvedOuterLength 1 = 3 ∧
     ∀ L : ℕ, 2 ≤ L → flatOuterLength L < curvedOuterLength L) ∧
    (∀ (σ0 : ℝ) (L : ℕ), 0 < σ0 → 2 ≤ L →
      2 * σ0 < ((L + 1 : ℕ) : ℝ) * σ0) ∧
    (∀ eBare Δ1 Δ2 K : ℝ, 0 < Δ1 → Δ1 < Δ2 → 0 < K →
      twoChannelGap Δ1 K < twoChannelGap Δ2 K ∧
      twoChannelGroundEnergy eBare Δ1 K < twoChannelGroundEnergy eBare Δ2 K) ∧
    (flatTransferMat ^ 2 - (3 : ℤ) • flatTransferMat + 1 = 0 ∧
     curvedTransferMat ^ 2 - (4 : ℤ) • curvedTransferMat + 1 = 0 ∧
     (∀ L : ℕ, (flatTransferState L).1 = flatStripSectorDim L) ∧
     (∀ L : ℕ, (curvedTransferState L).1 = curvedFanSectorDim L) ∧
     flatStripSectorDim 1 = 3 ∧ flatStripSectorDim 2 = 8 ∧
     flatStripSectorDim 3 = 21 ∧ flatStripSectorDim 4 = 55 ∧
     curvedFanSectorDim 1 = 3 ∧ curvedFanSectorDim 2 = 11 ∧
     curvedFanSectorDim 3 = 41 ∧ curvedFanSectorDim 4 = 153 ∧
     (∀ L : ℕ, 2 ≤ L → flatStripSectorDim L < curvedFanSectorDim L) ∧
     (∀ D : ℕ, 1 ≤ D → D ^ 4 < shellFloor D)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_⟩
    intro L hL; unfold flatOuterLength curvedOuterLength; omega
  · intro σ0 L hσ hL
    have hL' : (2 : ℝ) < ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < L + 1)
    nlinarith
  · intro eBare Δ1 Δ2 K h1 h12 hK
    have hs1 : 0 < Δ1 ^ 2 + 4 * K ^ 2 := by positivity
    have hs2 : Δ1 ^ 2 + 4 * K ^ 2 < Δ2 ^ 2 + 4 * K ^ 2 := by nlinarith
    have hGap : twoChannelGap Δ1 K < twoChannelGap Δ2 K := by
      unfold twoChannelGap
      exact Real.sqrt_lt_sqrt (le_of_lt hs1) hs2
    refine ⟨hGap, ?_⟩
    unfold twoChannelGroundEnergy
    set r1 := Real.sqrt (Δ1 ^ 2 + 4 * K ^ 2)
    set r2 := Real.sqrt (Δ2 ^ 2 + 4 * K ^ 2)
    have hr1_sq : r1 ^ 2 = Δ1 ^ 2 + 4 * K ^ 2 := Real.sq_sqrt (le_of_lt hs1)
    have hr2_sq : r2 ^ 2 = Δ2 ^ 2 + 4 * K ^ 2 := Real.sq_sqrt (by linarith)
    have hr1_gt : Δ1 < r1 := by
      have : Real.sqrt (Δ1 ^ 2) < r1 := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      rwa [Real.sqrt_sq (le_of_lt h1)] at this
    have hr2_gt : Δ2 < r2 := by
      have h2pos : 0 < Δ2 := by linarith
      have : Real.sqrt (Δ2 ^ 2) < r2 := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      rwa [Real.sqrt_sq (le_of_lt h2pos)] at this
    have hsum1 : 0 < Δ1 + r1 := by linarith
    have hsum2 : 0 < Δ2 + r2 := by linarith
    have hr12 : r1 < r2 := by simpa [twoChannelGap] using hGap
    have hsum_lt : Δ1 + r1 < Δ2 + r2 := by linarith
    have hrat1 : (r1 - Δ1) * (r1 + Δ1) = 4 * K ^ 2 := by nlinarith [hr1_sq]
    have hrat2 : (r2 - Δ2) * (r2 + Δ2) = 4 * K ^ 2 := by nlinarith [hr2_sq]
    have hdiff_lt : r2 - Δ2 < r1 - Δ1 := by nlinarith [hsum1, hsum2, hsum_lt, hrat1, hrat2]
    linarith
  · refine ⟨flatTransferMat_cayley_hamilton, curvedTransferMat_cayley_hamilton,
      flatTransferState_eq_flatStripSectorDim, curvedTransferState_eq_curvedFanSectorDim,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun L hL => (flatStrip_lt_curvedFan_aux L).2.1 hL, shellFloor_gt_pow4⟩

/-! ## Section 4: Exact Nested-Horosphere `D_3` Continuum Limit (`a_D = a_0 λ^{-D}`) & Norm-Resolvent Bounds -/

/-- Exact `{3,4,3,4}` horosphere radial inflation factor `λ = 3 + 2 √2`. -/
noncomputable def horoLambda : ℝ :=
  3 + 2 * Real.sqrt 2

/-- Nested horosphere lattice spacing `a_D = a_0 λ^{-D}` at depth `D : ℕ`. -/
noncomputable def horoSpacing (a0 : ℝ) (D : ℕ) : ℝ :=
  a0 * (horoLambda ^ D)⁻¹

/-- Euclidean norm squared `|k|² = k_0² + k_1² + k_2²` on `ℝ³`. -/
def normSq3 (k : Fin 3 → ℝ) : ℝ :=
  k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2

/-- Exact 18-neighbor `(8, 1)` `O(3)`-quartic-isotropic `D_3` horosphere Laplacian symbol:
    `L_{D_3, 18}(k; a) = (1 / (36 a²)) [ 8 ∑_{NN} (1 - cos(a r·k)) + ∑_{NNN} (1 - cos(a w·k)) ]`. -/
noncomputable def lapD3_18 (k : Fin 3 → ℝ) (a : ℝ) : ℝ :=
  (8 * (∑ r : Fin 12, (1 - Real.cos (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ))) +
   ∑ w : Fin 6, (1 - Real.cos (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ))) /
  (36 * a ^ 2)

/-- Symanzik-improved 18-neighbor `D_3` horosphere operator `L_imp = L_18 + (a² / 9) L_18²`,
    cancelling the `O(a²)` isotropic quartic error to achieve `O(a⁴ |k|⁶)` convergence. -/
noncomputable def lapD3_imp (k : Fin 3 → ℝ) (a : ℝ) : ℝ :=
  lapD3_18 k a + (a ^ 2 / 9) * (lapD3_18 k a) ^ 2

/-- Exact `ℤ³` vs `D_3`-18 unit axis `(1, 0, 0)` and body-diagonal `(1/√3, 1/√3, 1/√3)` vectors. -/
def unitAxis3 : Fin 3 → ℝ := ![1, 0, 0]
noncomputable def unitDiag3 : Fin 3 → ℝ := ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]

private theorem horoLambda_properties :
    horoLambda ^ 2 - 6 * horoLambda + 1 = 0 ∧ 5 < horoLambda ∧ horoLambda < 6 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    have : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_one] at this
  have hlt : Real.sqrt 2 < 3 / 2 := by
    have : Real.sqrt 2 < Real.sqrt (9 / 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h32 : Real.sqrt (9 / 4) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  unfold horoLambda
  refine ⟨by nlinarith [hsq], by linarith, by linarith⟩

private theorem nonneg_of_hasDerivAt_nonneg (f f' : ℝ → ℝ)
    (hf0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [hf0]
  · obtain ⟨c, ⟨hc0, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => hd x)
    have hfc : 0 ≤ f' c := hpos c (le_of_lt hc0)
    have ht0 : 0 < t - 0 := by linarith
    have hmul := (eq_div_iff (ne_of_gt ht0)).mp hslope
    rw [hf0, sub_zero] at hmul
    nlinarith

private theorem one_sub_cos_taylor_nonneg (x : ℝ) (hx : 0 ≤ x) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x ∧
    1 - Real.cos x ≤ x ^ 2 / 2 ∧
    1 - Real.cos x ≤ x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 := by
  have hf1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg (fun u => u - Real.sin u) (fun u => 1 - Real.cos u)
      (by simp)
      (fun u => (hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
      (fun u _ => by linarith [Real.cos_le_one u])
  have hf2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 2 / 2 - (1 - Real.cos t) :=
    nonneg_of_hasDerivAt_nonneg (fun u => u ^ 2 / 2 - (1 - Real.cos u)) (fun u => u - Real.sin u)
      (by simp)
      (fun u => by
        have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) u u := by
          convert ((hasDerivAt_pow 2 u).div_const 2) using 1; ring
        have h2 : HasDerivAt (fun z : ℝ => 1 - Real.cos z) (Real.sin u) u := by
          convert (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u) using 1; ring
        exact h1.sub h2)
      hf1
  have hf3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg (fun u => Real.sin u - (u - u ^ 3 / 6))
      (fun u => u ^ 2 / 2 - (1 - Real.cos u))
      (by simp)
      (fun u => by
        have h1 := Real.hasDerivAt_sin u
        have hp3 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (u ^ 2 / 2) u := by
          have := (hasDerivAt_pow 3 u).div_const 6
          convert this using 1; norm_num; ring
        have h2 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - u ^ 2 / 2) u :=
          (hasDerivAt_id u).sub hp3
        convert h1.sub h2 using 1; ring)
      hf2
  have hf4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - Real.cos t) - (t ^ 2 / 2 - t ^ 4 / 24) :=
    nonneg_of_hasDerivAt_nonneg (fun u => (1 - Real.cos u) - (u ^ 2 / 2 - u ^ 4 / 24))
      (fun u => Real.sin u - (u - u ^ 3 / 6))
      (by simp)
      (fun u => by
        have h1 : HasDerivAt (fun z : ℝ => 1 - Real.cos z) (Real.sin u) u := by
          convert (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u) using 1; ring
        have hp2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) u u := by
          convert (hasDerivAt_pow 2 u).div_const 2 using 1; norm_num
        have hp4 : HasDerivAt (fun z : ℝ => z ^ 4 / 24) (u ^ 3 / 6) u := by
          convert (hasDerivAt_pow 4 u).div_const 24 using 1; norm_num; ring
        exact h1.sub (hp2.sub hp4))
      hf3
  have hf5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (fun u => (1 - Real.cos u) - (u ^ 2 / 2 - u ^ 4 / 24))
      (by simp)
      (fun u => by
        have hp3 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (u ^ 2 / 2) u := by
          convert (hasDerivAt_pow 3 u).div_const 6 using 1; norm_num; ring
        have hp5 : HasDerivAt (fun z : ℝ => z ^ 5 / 120) (u ^ 4 / 24) u := by
          convert (hasDerivAt_pow 5 u).div_const 120 using 1; norm_num; ring
        have h1 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6 + z ^ 5 / 120)
            (1 - u ^ 2 / 2 + u ^ 4 / 24) u := ((hasDerivAt_id u).sub hp3).add hp5
        convert h1.sub (Real.hasDerivAt_sin u) using 1; ring)
      hf4
  have hf6 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720) - (1 - Real.cos t) :=
    nonneg_of_hasDerivAt_nonneg (fun u => (u ^ 2 / 2 - u ^ 4 / 24 + u ^ 6 / 720) - (1 - Real.cos u))
      (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (by simp)
      (fun u => by
        have hp2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) u u := by
          convert (hasDerivAt_pow 2 u).div_const 2 using 1; norm_num
        have hp4 : HasDerivAt (fun z : ℝ => z ^ 4 / 24) (u ^ 3 / 6) u := by
          convert (hasDerivAt_pow 4 u).div_const 24 using 1; norm_num; ring
        have hp6 : HasDerivAt (fun z : ℝ => z ^ 6 / 720) (u ^ 5 / 120) u := by
          convert (hasDerivAt_pow 6 u).div_const 720 using 1; norm_num; ring
        have h2 : HasDerivAt (fun z : ℝ => 1 - Real.cos z) (Real.sin u) u := by
          convert (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u) using 1; ring
        exact ((hp2.sub hp4).add hp6).sub h2)
      hf5
  refine ⟨by linarith [hf4 x hx], by linarith [hf2 x hx], by linarith [hf6 x hx]⟩

private theorem one_sub_cos_taylor (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x ∧
    1 - Real.cos x ≤ x ^ 2 / 2 ∧
    1 - Real.cos x ≤ x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 := by
  rcases le_total 0 x with hx | hx
  · exact one_sub_cos_taylor_nonneg x hx
  · have h := one_sub_cos_taylor_nonneg (-x) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    rw [h2, h4, h6] at h
    exact h

private theorem d3_18_moment2_real (k : Fin 3 → ℝ) :
    8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2) +
    (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2) =
    72 * normSq3 k := by
  rw [Fin.sum_univ_add (a := 6) (b := 6)]
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, Fin.castAdd, Fin.natAdd,
    d3NearestNeighbor, d3NextNearestNeighbor, normSq3]
  norm_num
  ring

private theorem d3_18_moment4_real (k : Fin 3 → ℝ) :
    8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4) +
    (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4) =
    96 * (normSq3 k) ^ 2 := by
  rw [Fin.sum_univ_add (a := 6) (b := 6)]
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, Fin.castAdd, Fin.natAdd,
    d3NearestNeighbor, d3NextNearestNeighbor, normSq3]
  norm_num
  ring

private theorem d3_18_moment6_le_real (k : Fin 3 → ℝ) :
    8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 6) +
    (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 6) ≤
    192 * (normSq3 k) ^ 3 := by
  have hId :
      8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 6) +
      (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 6) =
      192 * (normSq3 k) ^ 3 -
      96 * (k 0 ^ 4 * k 1 ^ 2 + k 0 ^ 2 * k 1 ^ 4 + k 0 ^ 4 * k 2 ^ 2 +
            k 0 ^ 2 * k 2 ^ 4 + k 1 ^ 4 * k 2 ^ 2 + k 1 ^ 2 * k 2 ^ 4) -
      1152 * (k 0 ^ 2 * k 1 ^ 2 * k 2 ^ 2) := by
    rw [Fin.sum_univ_add (a := 6) (b := 6)]
    simp only [Fin.sum_univ_six, Fin.sum_univ_three, Fin.castAdd, Fin.natAdd,
      d3NearestNeighbor, d3NextNearestNeighbor, normSq3]
    norm_num
    ring
  rw [hId]
  have hnn1 : 0 ≤ k 0 ^ 4 * k 1 ^ 2 + k 0 ^ 2 * k 1 ^ 4 + k 0 ^ 4 * k 2 ^ 2 +
      k 0 ^ 2 * k 2 ^ 4 + k 1 ^ 4 * k 2 ^ 2 + k 1 ^ 2 * k 2 ^ 4 := by positivity
  have hnn2 : 0 ≤ k 0 ^ 2 * k 1 ^ 2 * k 2 ^ 2 := by positivity
  linarith

private theorem lapD3_18_bounds (k : Fin 3 → ℝ) (a : ℝ) (ha : 0 < a) :
    0 ≤ lapD3_18 k a ∧
    normSq3 k - (a ^ 2 / 9) * (normSq3 k) ^ 2 ≤ lapD3_18 k a ∧
    lapD3_18 k a ≤ normSq3 k ∧
    lapD3_18 k a ≤ normSq3 k - (a ^ 2 / 9) * (normSq3 k) ^ 2 + (a ^ 4 / 135) * (normSq3 k) ^ 3 := by
  have ha2 : 0 < 36 * a ^ 2 := by positivity
  have hNonneg : 0 ≤ lapD3_18 k a := by
    unfold lapD3_18
    apply div_nonneg _ (le_of_lt ha2)
    have h1 : 0 ≤ ∑ r : Fin 12,
        (1 - Real.cos (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ)) :=
      Finset.sum_nonneg fun r _ => by linarith [Real.cos_le_one (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ)]
    have h2 : 0 ≤ ∑ w : Fin 6,
        (1 - Real.cos (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ)) :=
      Finset.sum_nonneg fun w _ => by linarith [Real.cos_le_one (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ)]
    linarith
  -- Upper bound: 1 - cos(x) <= x^2 / 2
  have hUp : lapD3_18 k a ≤ normSq3 k := by
    unfold lapD3_18
    rw [div_le_iff₀ ha2]
    have h1 : (∑ r : Fin 12, (1 - Real.cos (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ))) ≤
        ∑ r : Fin 12, (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 / 2 :=
      Finset.sum_le_sum fun r _ => (one_sub_cos_taylor _).2.1
    have h2 : (∑ w : Fin 6, (1 - Real.cos (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ))) ≤
        ∑ w : Fin 6, (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 / 2 :=
      Finset.sum_le_sum fun w _ => (one_sub_cos_taylor _).2.1
    have hfac :
        8 * (∑ r : Fin 12, (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 / 2) +
        (∑ w : Fin 6, (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 / 2) =
        (a ^ 2 / 2) * (8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2) +
          (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2)) := by
      have s1 : ∀ r : Fin 12, (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 / 2 =
          (a ^ 2 / 2) * (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 := fun r => by ring
      have s2 : ∀ w : Fin 6, (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 / 2 =
          (a ^ 2 / 2) * (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 := fun w => by ring
      simp_rw [s1, s2, ← Finset.mul_sum]
      ring
    rw [d3_18_moment2_real k] at hfac
    linarith [h1, h2, hfac]
  -- Lower bound: 1 - cos(x) >= x^2/2 - x^4/24
  have hLo : normSq3 k - (a ^ 2 / 9) * (normSq3 k) ^ 2 ≤ lapD3_18 k a := by
    unfold lapD3_18
    rw [le_div_iff₀ ha2]
    have h1 : (∑ r : Fin 12,
          ((a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 / 2 -
           (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4 / 24)) ≤
        ∑ r : Fin 12, (1 - Real.cos (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ)) :=
      Finset.sum_le_sum fun r _ => (one_sub_cos_taylor _).1
    have h2 : (∑ w : Fin 6,
          ((a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 / 2 -
           (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4 / 24)) ≤
        ∑ w : Fin 6, (1 - Real.cos (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ)) :=
      Finset.sum_le_sum fun w _ => (one_sub_cos_taylor _).1
    have hfac :
        8 * (∑ r : Fin 12,
          ((a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 / 2 -
           (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4 / 24)) +
        (∑ w : Fin 6,
          ((a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 / 2 -
           (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4 / 24)) =
        (a ^ 2 / 2) * (8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2) +
          (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2)) -
        (a ^ 4 / 24) * (8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4) +
          (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4)) := by
      simp only [Finset.sum_sub_distrib]
      have s1 : ∀ r : Fin 12, (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 / 2 =
          (a ^ 2 / 2) * (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 := fun r => by ring
      have s2 : ∀ r : Fin 12, (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4 / 24 =
          (a ^ 4 / 24) * (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4 := fun r => by ring
      have s3 : ∀ w : Fin 6, (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 / 2 =
          (a ^ 2 / 2) * (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 := fun w => by ring
      have s4 : ∀ w : Fin 6, (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4 / 24 =
          (a ^ 4 / 24) * (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4 := fun w => by ring
      simp_rw [s1, s2, s3, s4, ← Finset.mul_sum]
      ring
    rw [d3_18_moment2_real k, d3_18_moment4_real k] at hfac
    linarith [h1, h2, hfac]
  -- Sharp degree-6 upper bound: 1 - cos(x) <= x^2/2 - x^4/24 + x^6/720
  have hUp6 : lapD3_18 k a ≤
      normSq3 k - (a ^ 2 / 9) * (normSq3 k) ^ 2 + (a ^ 4 / 135) * (normSq3 k) ^ 3 := by
    unfold lapD3_18
    rw [div_le_iff₀ ha2]
    have h1 : (∑ r : Fin 12, (1 - Real.cos (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ))) ≤
        ∑ r : Fin 12,
          ((a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 / 2 -
           (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4 / 24 +
           (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 6 / 720) :=
      Finset.sum_le_sum fun r _ => (one_sub_cos_taylor _).2.2
    have h2 : (∑ w : Fin 6, (1 - Real.cos (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ))) ≤
        ∑ w : Fin 6,
          ((a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 / 2 -
           (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4 / 24 +
           (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 6 / 720) :=
      Finset.sum_le_sum fun w _ => (one_sub_cos_taylor _).2.2
    have hfac :
        8 * (∑ r : Fin 12,
          ((a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 / 2 -
           (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4 / 24 +
           (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 6 / 720)) +
        (∑ w : Fin 6,
          ((a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 / 2 -
           (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4 / 24 +
           (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 6 / 720)) =
        (a ^ 2 / 2) * (8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2) +
          (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2)) -
        (a ^ 4 / 24) * (8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4) +
          (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4)) +
        (a ^ 6 / 720) * (8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 6) +
          (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 6)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∀ r : Fin 12, (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 / 2 =
          (a ^ 2 / 2) * (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 2 := fun r => by ring
      have s2 : ∀ r : Fin 12, (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4 / 24 =
          (a ^ 4 / 24) * (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 4 := fun r => by ring
      have s3 : ∀ r : Fin 12, (a * ∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 6 / 720 =
          (a ^ 6 / 720) * (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * k μ) ^ 6 := fun r => by ring
      have s4 : ∀ w : Fin 6, (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 / 2 =
          (a ^ 2 / 2) * (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 2 := fun w => by ring
      have s5 : ∀ w : Fin 6, (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4 / 24 =
          (a ^ 4 / 24) * (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 4 := fun w => by ring
      have s6 : ∀ w : Fin 6, (a * ∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 6 / 720 =
          (a ^ 6 / 720) * (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * k μ) ^ 6 := fun w => by ring
      simp_rw [s1, s2, s3, s4, s5, s6, ← Finset.mul_sum]
      ring
    rw [d3_18_moment2_real k, d3_18_moment4_real k] at hfac
    have hm6 := d3_18_moment6_le_real k
    have ha6 : 0 ≤ a ^ 6 / 720 := by positivity
    have hmul6 := mul_le_mul_of_nonneg_left hm6 ha6
    linarith [h1, h2, hfac, hmul6]
  exact ⟨hNonneg, hLo, hUp, hUp6⟩

private theorem resolvent_diff_bound (L K mSq : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K) (hm : 0 < mSq) :
    |(L + mSq)⁻¹ - (K + mSq)⁻¹| ≤ |L - K| / mSq ^ 2 := by
  have h1 : 0 < L + mSq := by linarith
  have h2 : 0 < K + mSq := by linarith
  have hId : (L + mSq)⁻¹ - (K + mSq)⁻¹ = -(L - K) / ((L + mSq) * (K + mSq)) := by
    field_simp [ne_of_gt h1, ne_of_gt h2]
    ring
  rw [hId, abs_div, abs_neg, abs_of_pos (mul_pos h1 h2)]
  have hden : mSq ^ 2 ≤ (L + mSq) * (K + mSq) := by nlinarith
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

/-- **Headline Theorem 4 (`thm_cmhc_nested_horosphere_d3_norm_resolvent_continuum`):**
    Establishes the exact nested-horosphere continuum limit as `D → ∞` (`a_D = a_0 λ^{-D}` with
    `λ = 3 + 2√2 > 5`, `λ² - 6 λ + 1 = 0`):
    (1) Geometric decay `0 < a_D ≤ a_0 · 5^{-D}` for all `D : ℕ`;
    (2) Exact `O(3)` quartic isotropy of the 18-neighbor `D_3` horosphere stencil vs `3 : 1`
        quartic anisotropy of `ℤ³` (`2` along `(1,0,0)` vs `2/3` along `(1,1,1)/√3`);
    (3) Constructive norm-resolvent convergence bound on every momentum ball `|k| ≤ Λ`:
        `|(L_{D_3,18}(k; a_D) + m²)⁻¹ - (|k|² + m²)⁻¹| ≤ (Λ⁴ / (9 m⁴)) a_D²`;
    (4) Constructive `O(a_D⁴)` Symanzik-improved norm-resolvent convergence bound whenever `a_D Λ ≤ 3`:
        `|(L_{D_3,imp}(k; a_D) + m²)⁻¹ - (|k|² + m²)⁻¹| ≤ (2 Λ⁶ / (81 m⁴)) a_D⁴`. -/
theorem thm_cmhc_nested_horosphere_d3_norm_resolvent_continuum :
    (horoLambda ^ 2 - 6 * horoLambda + 1 = 0 ∧ 5 < horoLambda ∧ horoLambda < 6 ∧
     ∀ (a0 : ℝ) (D : ℕ), 0 < a0 →
       0 < horoSpacing a0 D ∧ horoSpacing a0 D ≤ a0 * (1 / 5 : ℝ) ^ D) ∧
    (normSq3 unitAxis3 = 1 ∧ normSq3 unitDiag3 = 1 ∧
     (∑ r : Fin 6, (∑ μ : Fin 3, (z3NearestNeighbor r μ : ℝ) * unitAxis3 μ) ^ 4) = 2 ∧
     (∑ r : Fin 6, (∑ μ : Fin 3, (z3NearestNeighbor r μ : ℝ) * unitDiag3 μ) ^ 4) = 2 / 3 ∧
     8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * unitAxis3 μ) ^ 4) +
       (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * unitAxis3 μ) ^ 4) = 96 ∧
     8 * (∑ r : Fin 12, (∑ μ : Fin 3, (d3NearestNeighbor r μ : ℝ) * unitDiag3 μ) ^ 4) +
       (∑ w : Fin 6, (∑ μ : Fin 3, (d3NextNearestNeighbor w μ : ℝ) * unitDiag3 μ) ^ 4) = 96) ∧
    (∀ (a0 mSq Λ : ℝ) (D : ℕ) (k : Fin 3 → ℝ),
      0 < a0 → 0 < mSq → 0 ≤ Λ → normSq3 k ≤ Λ ^ 2 →
      |(lapD3_18 k (horoSpacing a0 D) + mSq)⁻¹ - (normSq3 k + mSq)⁻¹| ≤
        (Λ ^ 4 / (9 * mSq ^ 2)) * horoSpacing a0 D ^ 2) ∧
    (∀ (a0 mSq Λ : ℝ) (D : ℕ) (k : Fin 3 → ℝ),
      0 < a0 → 0 < mSq → 0 ≤ Λ → normSq3 k ≤ Λ ^ 2 → horoSpacing a0 D * Λ ≤ 3 →
      |(lapD3_imp k (horoSpacing a0 D) + mSq)⁻¹ - (normSq3 k + mSq)⁻¹| ≤
        (2 * Λ ^ 6 / (81 * mSq ^ 2)) * horoSpacing a0 D ^ 4) := by
  obtain ⟨hQuad, hGt5, hLt6⟩ := horoLambda_properties
  have hLamPos : 0 < horoLambda := by linarith
  have hSpacePos : ∀ (a0 : ℝ) (D : ℕ), 0 < a0 → 0 < horoSpacing a0 D := fun a0 D ha0 => by
    unfold horoSpacing; positivity
  refine ⟨⟨hQuad, hGt5, hLt6, ?_⟩, ?_, ?_, ?_⟩
  · intro a0 D ha0
    refine ⟨hSpacePos a0 D ha0, ?_⟩
    unfold horoSpacing
    have hpow : (5 : ℝ) ^ D ≤ horoLambda ^ D :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt hGt5) D
    have hinv : (horoLambda ^ D)⁻¹ ≤ ((5 : ℝ) ^ D)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    have hpow15 : ((5 : ℝ) ^ D)⁻¹ = (1 / 5 : ℝ) ^ D := by
      rw [one_div, inv_pow]
    rw [hpow15] at hinv
    exact mul_le_mul_of_nonneg_left hinv (le_of_lt ha0)
  · have hSq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hPow4 : (1 / Real.sqrt 3 : ℝ) ^ 4 = 1 / 9 := by
      have : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hSq3]
      calc (1 / Real.sqrt 3 : ℝ) ^ 4 = ((1 / Real.sqrt 3 : ℝ) ^ 2) ^ 2 := by ring
        _ = (1 / 3) ^ 2 := by rw [this]
        _ = 1 / 9 := by norm_num
    have hAxNorm : normSq3 unitAxis3 = 1 := by
      unfold normSq3 unitAxis3; norm_num
    have hDgNorm : normSq3 unitDiag3 = 1 := by
      unfold normSq3 unitDiag3
      have h13 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hSq3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, h13]
      norm_num
    refine ⟨hAxNorm, hDgNorm, ?_, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_six, Fin.sum_univ_three, z3NearestNeighbor, unitAxis3]
      norm_num
    · simp only [Fin.sum_univ_six, Fin.sum_univ_three, z3NearestNeighbor, unitDiag3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have h1 : (Real.sqrt 3 ^ 4)⁻¹ = (1 / 9 : ℝ) := by
        have h4 : Real.sqrt 3 ^ 4 = 9 := by
          calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
            _ = 3 ^ 2 := by rw [hSq3]
            _ = 9 := by norm_num
        rw [h4]; norm_num
      have h2 : (-(Real.sqrt 3)⁻¹) ^ 4 = (1 / 9 : ℝ) := by
        calc (-(Real.sqrt 3)⁻¹) ^ 4 = (Real.sqrt 3 ^ 4)⁻¹ := by ring
          _ = 1 / 9 := h1
      norm_num
      rw [h1, h2]
      norm_num
    · rw [d3_18_moment4_real unitAxis3, hAxNorm]; norm_num
    · rw [d3_18_moment4_real unitDiag3, hDgNorm]; norm_num
  · intro a0 mSq Λ D k ha0 hm hΛ hk
    set a := horoSpacing a0 D
    have ha : 0 < a := hSpacePos a0 D ha0
    obtain ⟨hLnn, hLo, hUp, _⟩ := lapD3_18_bounds k a ha
    have hKnn : 0 ≤ normSq3 k := by unfold normSq3; positivity
    have hRes := resolvent_diff_bound (lapD3_18 k a) (normSq3 k) mSq hLnn hKnn hm
    have hAbs : |lapD3_18 k a - normSq3 k| ≤ (a ^ 2 / 9) * (normSq3 k) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hK4 : (normSq3 k) ^ 2 ≤ Λ ^ 4 := by
      have := pow_le_pow_left₀ hKnn hk 2
      linarith [show (Λ ^ 2) ^ 2 = Λ ^ 4 by ring]
    have hNum : |lapD3_18 k a - normSq3 k| ≤ (a ^ 2 / 9) * Λ ^ 4 := by
      have ha29 : 0 ≤ a ^ 2 / 9 := by positivity
      linarith [mul_le_mul_of_nonneg_left hK4 ha29]
    have hDiv : |lapD3_18 k a - normSq3 k| / mSq ^ 2 ≤ ((a ^ 2 / 9) * Λ ^ 4) / mSq ^ 2 :=
      div_le_div_of_nonneg_right hNum (by positivity)
    calc |(lapD3_18 k a + mSq)⁻¹ - (normSq3 k + mSq)⁻¹|
        ≤ |lapD3_18 k a - normSq3 k| / mSq ^ 2 := hRes
      _ ≤ ((a ^ 2 / 9) * Λ ^ 4) / mSq ^ 2 := hDiv
      _ = (Λ ^ 4 / (9 * mSq ^ 2)) * a ^ 2 := by ring
  · intro a0 mSq Λ D k ha0 hm hΛ hk haΛ
    set a := horoSpacing a0 D
    have ha : 0 < a := hSpacePos a0 D ha0
    obtain ⟨hLnn, hLo, hUp, hUp6⟩ := lapD3_18_bounds k a ha
    have hKnn : 0 ≤ normSq3 k := by unfold normSq3; positivity
    have hImpNn : 0 ≤ lapD3_imp k a := by
      unfold lapD3_imp; positivity
    have hRes := resolvent_diff_bound (lapD3_imp k a) (normSq3 k) mSq hImpNn hKnn hm
    set δ := normSq3 k - lapD3_18 k a
    have hδ0 : 0 ≤ δ := by linarith
    have hδU : δ ≤ (a ^ 2 / 9) * (normSq3 k) ^ 2 := by linarith
    have hδL : (a ^ 2 / 9) * (normSq3 k) ^ 2 - (a ^ 4 / 135) * (normSq3 k) ^ 3 ≤ δ := by linarith
    have ha2k2 : a ^ 2 * normSq3 k ≤ 9 := by
      have h1 : a ^ 2 * Λ ^ 2 ≤ 9 := by nlinarith [mul_nonneg (le_of_lt ha) hΛ]
      have h2 : a ^ 2 * normSq3 k ≤ a ^ 2 * Λ ^ 2 := mul_le_mul_of_nonneg_left hk (by positivity)
      linarith
    have hδLeK : δ ≤ normSq3 k := by
      have : (a ^ 2 / 9) * (normSq3 k) ^ 2 = ((a ^ 2 * normSq3 k) / 9) * normSq3 k := by ring
      nlinarith
    have hId : lapD3_imp k a - normSq3 k =
        ((a ^ 2 / 9) * (normSq3 k) ^ 2 - δ) - (a ^ 2 / 9) * δ * (2 * normSq3 k - δ) := by
      unfold lapD3_imp
      have : lapD3_18 k a = normSq3 k - δ := by ring
      rw [this]; ring
    have hTerm1Nn : 0 ≤ (a ^ 2 / 9) * (normSq3 k) ^ 2 - δ := by linarith
    have hTerm1U : (a ^ 2 / 9) * (normSq3 k) ^ 2 - δ ≤ (a ^ 4 / 135) * (normSq3 k) ^ 3 := by linarith
    have hTerm2Nn : 0 ≤ (a ^ 2 / 9) * δ * (2 * normSq3 k - δ) := by
      have h1 : 0 ≤ 2 * normSq3 k - δ := by linarith
      positivity
    have hTerm2U : (a ^ 2 / 9) * δ * (2 * normSq3 k - δ) ≤ (2 / 81) * a ^ 4 * (normSq3 k) ^ 3 := by
      have h2k : 2 * normSq3 k - δ ≤ 2 * normSq3 k := by linarith
      have hprod1 : δ * (2 * normSq3 k - δ) ≤ ((a ^ 2 / 9) * (normSq3 k) ^ 2) * (2 * normSq3 k) :=
        mul_le_mul hδU h2k (by linarith) (by positivity)
      have hprod2 := mul_le_mul_of_nonneg_left hprod1 (by positivity : 0 ≤ a ^ 2 / 9)
      linarith
    have hAbs : |lapD3_imp k a - normSq3 k| ≤ (2 / 81) * a ^ 4 * (normSq3 k) ^ 3 := by
      rw [hId, abs_le]
      have hK3nn : 0 ≤ a ^ 4 * (normSq3 k) ^ 3 := by positivity
      constructor <;> linarith
    have hK6 : (normSq3 k) ^ 3 ≤ Λ ^ 6 := by
      have := pow_le_pow_left₀ hKnn hk 3
      linarith [show (Λ ^ 2) ^ 3 = Λ ^ 6 by ring]
    have hNum : |lapD3_imp k a - normSq3 k| ≤ (2 / 81) * a ^ 4 * Λ ^ 6 := by
      have hc : 0 ≤ (2 / 81 : ℝ) * a ^ 4 := by positivity
      linarith [mul_le_mul_of_nonneg_left hK6 hc]
    have hDiv : |lapD3_imp k a - normSq3 k| / mSq ^ 2 ≤ ((2 / 81) * a ^ 4 * Λ ^ 6) / mSq ^ 2 :=
      div_le_div_of_nonneg_right hNum (by positivity)
    calc |(lapD3_imp k a + mSq)⁻¹ - (normSq3 k + mSq)⁻¹|
        ≤ |lapD3_imp k a - normSq3 k| / mSq ^ 2 := hRes
      _ ≤ ((2 / 81) * a ^ 4 * Λ ^ 6) / mSq ^ 2 := hDiv
      _ = (2 * Λ ^ 6 / (81 * mSq ^ 2)) * a ^ 4 := by ring

/-! ## Section 5: Discrete Horosphere `ℍ⁴` (Static `AdS_5`) Radial Operator, BF Bound, & Scaling Dimension Law -/

/-- Canonical logarithmic radial step normalization `κ_δ = (4 / 3) sinh(3 δ / 4)`. -/
noncomputable def radialKappa (δ : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.sinh (3 * δ / 4)

/-- Discrete Sturm-Liouville radial kinetic-plus-shift quadratic form on `N` horosphere shells
    in the unitary Liouville basis `ψ : Fin N → ℝ` (with Dirichlet boundaries `ψ(-1) = ψ(N) = 0`),
    explicitly expressed via exact discrete summation by parts:
    `⟨ψ, L_rad ψ⟩ = (1 / (L² κ_δ²)) [ ψ_0² + ∑_{j=0}^{N-2} (ψ_{j+1} - ψ_j)² + ψ_{N-1}²
      + (e^{3δ/4} - e^{-3δ/4})² ∑_j ψ_j² ]`. -/
noncomputable def discreteRadialEnergy {N : ℕ} (δ L : ℝ) (ψ : Fin N → ℝ) : ℝ :=
  let dirichletGrad : ℝ :=
    ∑ j : Fin N,
      (if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩ - ψ j) ^ 2 else (ψ j) ^ 2) +
    (if h0 : 0 < N then (ψ ⟨0, h0⟩) ^ 2 else 0)
  (dirichletGrad + (Real.exp (3 * δ / 4) - Real.exp (-(3 * δ / 4))) ^ 2 * (∑ j : Fin N, (ψ j) ^ 2)) /
    (L ^ 2 * radialKappa δ ^ 2)

/-- Exact holographic scaling dimensions `Δ_± = 3 / 2 ± √(9 / 4 + m² L²)` for `m² L² ≥ -9 / 4`. -/
noncomputable def deltaPlus (mSqL2 : ℝ) : ℝ :=
  3 / 2 + Real.sqrt (9 / 4 + mSqL2)

noncomputable def deltaMinus (mSqL2 : ℝ) : ℝ :=
  3 / 2 - Real.sqrt (9 / 4 + mSqL2)

/-- Exact discrete radial eigenvalue ratio `(sinh((Δ - 3/2) δ / 2) / sinh(3 δ / 4))²`. -/
noncomputable def discreteRadialDispersion (Δ δ : ℝ) : ℝ :=
  (Real.sinh ((Δ - 3 / 2) * δ / 2) / Real.sinh (3 * δ / 4)) ^ 2

private theorem sinh_pos_of_pos (x : ℝ) (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private theorem radial_shift_exact_nine_fourths (δ : ℝ) (hδ : 0 < δ) :
    (Real.exp (3 * δ / 4) - Real.exp (-(3 * δ / 4))) ^ 2 / radialKappa δ ^ 2 = 9 / 4 := by
  have hsinh_pos : 0 < Real.sinh (3 * δ / 4) := sinh_pos_of_pos (3 * δ / 4) (by linarith)
  have hsinh_ne : Real.sinh (3 * δ / 4) ≠ 0 := ne_of_gt hsinh_pos
  have hexp : Real.exp (3 * δ / 4) - Real.exp (-(3 * δ / 4)) = 2 * Real.sinh (3 * δ / 4) := by
    rw [Real.sinh_eq]; ring
  unfold radialKappa
  rw [hexp]
  field_simp [hsinh_ne]
  ring

private theorem sum_by_parts_tridiagonal (N : ℕ) (hN : 0 < N) (c : ℝ) (ψ : Fin N → ℝ) :
    (∑ j : Fin N,
      ψ j * (-(if h : j.val + 1 < N then ψ ⟨j.val + 1, h⟩ else 0) +
             (2 + c) * ψ j -
             (if h : 0 < j.val then ψ ⟨j.val - 1, by omega⟩ else 0))) =
    ((∑ j : Fin N, if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩ - ψ j) ^ 2 else (ψ j) ^ 2) +
     (ψ ⟨0, hN⟩) ^ 2) + c * (∑ j : Fin N, (ψ j) ^ 2) := by
  have hShift :
      (∑ j : Fin N, ψ j * (if h : 0 < j.val then ψ ⟨j.val - 1, by omega⟩ else 0)) =
      (∑ j : Fin N, ψ j * (if h : j.val + 1 < N then ψ ⟨j.val + 1, h⟩ else 0)) := by
    have h1 :
        (∑ j : Fin N, ψ j * (if h : 0 < j.val then ψ ⟨j.val - 1, by omega⟩ else 0)) =
        ∑ k ∈ Finset.range (N - 1),
          if hk : k + 1 < N then ψ ⟨k + 1, hk⟩ * ψ ⟨k, by omega⟩ else 0 := by
      let f : ℕ → ℝ := fun i =>
        if hi : i < N then ψ ⟨i, hi⟩ * (if h : 0 < i then ψ ⟨i - 1, by omega⟩ else 0) else 0
      have hwrap :
          (∑ j : Fin N, ψ j * (if h : 0 < j.val then ψ ⟨j.val - 1, by omega⟩ else 0)) =
          ∑ j : Fin N, f j.val :=
        Finset.sum_congr rfl fun j _ => by simp [f, j.isLt]
      rw [hwrap, Fin.sum_univ_eq_sum_range f N]
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, Finset.sum_range_succ']
      simp only [f, hN, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < N - 1 := Finset.mem_range.mp hk
      have hlt : k + 1 < N := by omega
      have hpos : 0 < k + 1 := by omega
      simp only [hlt, hpos, ↓reduceDIte, Nat.add_sub_cancel]
    have h2 :
        (∑ j : Fin N, ψ j * (if h : j.val + 1 < N then ψ ⟨j.val + 1, h⟩ else 0)) =
        ∑ k ∈ Finset.range (N - 1),
          if hk : k + 1 < N then ψ ⟨k, by omega⟩ * ψ ⟨k + 1, hk⟩ else 0 := by
      let f : ℕ → ℝ := fun i =>
        if hi : i < N then ψ ⟨i, hi⟩ * (if h : i + 1 < N then ψ ⟨i + 1, h⟩ else 0) else 0
      have hwrap :
          (∑ j : Fin N, ψ j * (if h : j.val + 1 < N then ψ ⟨j.val + 1, h⟩ else 0)) =
          ∑ j : Fin N, f j.val :=
        Finset.sum_congr rfl fun j _ => by simp [f, j.isLt]
      rw [hwrap, Fin.sum_univ_eq_sum_range f N]
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, Finset.sum_range_succ]
      have hlast : ¬((N - 1) + 1 < N) := by omega
      simp only [f, hlast, ↓reduceDIte, mul_zero, add_zero, dite_eq_ite, ite_self]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < N - 1 := Finset.mem_range.mp hk
      have hlt1 : k < N := by omega
      have hlt2 : k + 1 < N := by omega
      simp only [hlt1, hlt2, ↓reduceDIte]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> [exact mul_comm _ _; rfl]
  have hSqShift :
      (∑ j : Fin N, if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩) ^ 2 else 0) + (ψ ⟨0, hN⟩) ^ 2 =
      ∑ j : Fin N, (ψ j) ^ 2 := by
    have hL :
        (∑ j : Fin N, if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩) ^ 2 else 0) =
        ∑ k ∈ Finset.range (N - 1), if hk : k + 1 < N then (ψ ⟨k + 1, hk⟩) ^ 2 else 0 := by
      let f : ℕ → ℝ := fun i =>
        if hi : i < N then (if h : i + 1 < N then (ψ ⟨i + 1, h⟩) ^ 2 else 0) else 0
      have hwrap :
          (∑ j : Fin N, if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩) ^ 2 else 0) =
          ∑ j : Fin N, f j.val :=
        Finset.sum_congr rfl fun j _ => by simp [f, j.isLt]
      rw [hwrap, Fin.sum_univ_eq_sum_range f N]
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, Finset.sum_range_succ]
      have hlast : ¬((N - 1) + 1 < N) := by omega
      simp only [f, hlast, ↓reduceDIte, add_zero, dite_eq_ite, ite_self]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < N - 1 := Finset.mem_range.mp hk
      have hlt1 : k < N := by omega
      have hlt2 : k + 1 < N := by omega
      simp only [hlt1, hlt2, ↓reduceDIte, ↓reduceIte]
    have hR : (∑ j : Fin N, (ψ j) ^ 2) =
        (∑ k ∈ Finset.range (N - 1), if hk : k + 1 < N then (ψ ⟨k + 1, hk⟩) ^ 2 else 0) +
        (ψ ⟨0, hN⟩) ^ 2 := by
      let f : ℕ → ℝ := fun i => if hi : i < N then (ψ ⟨i, hi⟩) ^ 2 else 0
      have hwrap : (∑ j : Fin N, (ψ j) ^ 2) = ∑ j : Fin N, f j.val :=
        Finset.sum_congr rfl fun j _ => by simp [f, j.isLt]
      rw [hwrap, Fin.sum_univ_eq_sum_range f N]
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, Finset.sum_range_succ']
      simp only [f, hN, ↓reduceDIte]
    rw [hL, hR]
  have hGradExpand :
      (∑ j : Fin N, if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩ - ψ j) ^ 2 else (ψ j) ^ 2) =
      (∑ j : Fin N, if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩) ^ 2 else 0) +
      (∑ j : Fin N, (ψ j) ^ 2) -
      2 * (∑ j : Fin N, ψ j * (if h : j.val + 1 < N then ψ ⟨j.val + 1, h⟩ else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hLhsExpand :
      (∑ j : Fin N,
        ψ j * (-(if h : j.val + 1 < N then ψ ⟨j.val + 1, h⟩ else 0) +
               (2 + c) * ψ j -
               (if h : 0 < j.val then ψ ⟨j.val - 1, by omega⟩ else 0))) =
      (2 + c) * (∑ j : Fin N, (ψ j) ^ 2) -
      (∑ j : Fin N, ψ j * (if h : j.val + 1 < N then ψ ⟨j.val + 1, h⟩ else 0)) -
      (∑ j : Fin N, ψ j * (if h : 0 < j.val then ψ ⟨j.val - 1, by omega⟩ else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hLhsExpand, hShift, hGradExpand]
  linarith [hSqShift]

/-- **Headline Theorem 5 (`thm_cmhc_discrete_horosphere_ads_bf_bound_and_scaling_law`):**
    Proves on nested `{3,4,3,4}` horosphere shells (`ℍ⁴` = Euclidean `AdS_4` / constant-time spatial
    slice of `AdS_5` with 3D `D_3` horospheres):
    (1) Exact discrete Sturm-Liouville tridiagonal summation-by-parts identity on `N` shells;
    (2) Exact `δ`-independent radial spectral bottom `(e^{3δ/4} - e^{-3δ/4})² / κ_δ² = 9 / 4`
        for every logarithmic shell spacing `δ > 0`;
    (3) Exact discrete Breitenlohner-Freedman stability: for every `δ > 0, L > 0, m² L² ≥ -9/4`,
        `0 ≤ ⟨ψ, (L_rad + m²) ψ⟩` for all finite shell profiles `ψ : Fin N → ℝ`;
    (4) Exact holographic scaling dimension law `Δ_±(Δ_± - 3) = m² L²`, `Δ_+ + Δ_- = 3`,
        `2 Δ_+ - 3 = 2 √(9/4 + m² L²) ≥ 0`, exact BF-saturation `Δ_+(-9/4) = 3/2`, massless
        `Δ_+(0) = 3`, massive `Δ_+(4) = 4`;
    (5) Exact discrete massless invariance: for EVERY `δ > 0` (including `{3,4,3,4}`'s
        `δ = ln(3 + 2√2)`), `discreteRadialDispersion 3 δ = 1` and `discreteRadialDispersion 0 δ = 1`,
        so `Δ = 3` and `Δ = 0` solve the discrete radial equation at `m² = 0` with zero step error. -/
theorem thm_cmhc_discrete_horosphere_ads_bf_bound_and_scaling_law :
    (∀ (N : ℕ) (hN : 0 < N) (c : ℝ) (ψ : Fin N → ℝ),
      (∑ j : Fin N,
        ψ j * (-(if h : j.val + 1 < N then ψ ⟨j.val + 1, h⟩ else 0) +
               (2 + c) * ψ j -
               (if h : 0 < j.val then ψ ⟨j.val - 1, by omega⟩ else 0))) =
      ((∑ j : Fin N, if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩ - ψ j) ^ 2 else (ψ j) ^ 2) +
       (ψ ⟨0, hN⟩) ^ 2) + c * (∑ j : Fin N, (ψ j) ^ 2)) ∧
    (∀ δ : ℝ, 0 < δ →
      (Real.exp (3 * δ / 4) - Real.exp (-(3 * δ / 4))) ^ 2 / radialKappa δ ^ 2 = 9 / 4) ∧
    (∀ {N : ℕ} (δ L mSq : ℝ) (ψ : Fin N → ℝ),
      0 < δ → 0 < L → -(9 / 4 : ℝ) ≤ mSq * L ^ 2 →
      0 ≤ discreteRadialEnergy δ L ψ + mSq * (∑ j : Fin N, (ψ j) ^ 2)) ∧
    (∀ mSqL2 : ℝ, -(9 / 4 : ℝ) ≤ mSqL2 →
      deltaPlus mSqL2 * (deltaPlus mSqL2 - 3) = mSqL2 ∧
      deltaMinus mSqL2 * (deltaMinus mSqL2 - 3) = mSqL2 ∧
      deltaPlus mSqL2 + deltaMinus mSqL2 = 3 ∧
      2 * deltaPlus mSqL2 - 3 = 2 * Real.sqrt (9 / 4 + mSqL2) ∧
      0 ≤ 2 * deltaPlus mSqL2 - 3) ∧
    (deltaPlus (-(9 / 4 : ℝ)) = 3 / 2 ∧ deltaPlus 0 = 3 ∧ deltaPlus 4 = 4) ∧
    (∀ δ : ℝ, 0 < δ →
      discreteRadialDispersion 3 δ = 1 ∧ discreteRadialDispersion 0 δ = 1) := by
  refine ⟨sum_by_parts_tridiagonal, radial_shift_exact_nine_fourths, ?_, ?_, ?_, ?_⟩
  · intro N δ L mSq ψ hδ hL hBF
    have hsinh_pos : 0 < Real.sinh (3 * δ / 4) := sinh_pos_of_pos (3 * δ / 4) (by linarith)
    have hkap_pos : 0 < radialKappa δ := by unfold radialKappa; positivity
    have hden_pos : 0 < L ^ 2 * radialKappa δ ^ 2 := by positivity
    have hShift := radial_shift_exact_nine_fourths δ hδ
    have hGradNn :
        0 ≤ (∑ j : Fin N,
          if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩ - ψ j) ^ 2 else (ψ j) ^ 2) +
          (if h0 : 0 < N then (ψ ⟨0, h0⟩) ^ 2 else 0) := by
      have h1 : 0 ≤ ∑ j : Fin N,
          if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩ - ψ j) ^ 2 else (ψ j) ^ 2 :=
        Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
      have h2 : 0 ≤ if h0 : 0 < N then (ψ ⟨0, h0⟩) ^ 2 else 0 := by split_ifs <;> positivity
      linarith
    have hNormNn : 0 ≤ ∑ j : Fin N, (ψ j) ^ 2 := Finset.sum_nonneg fun j _ => by positivity
    have hDecomp :
        discreteRadialEnergy δ L ψ =
        ((∑ j : Fin N,
            if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩ - ψ j) ^ 2 else (ψ j) ^ 2) +
         (if h0 : 0 < N then (ψ ⟨0, h0⟩) ^ 2 else 0)) / (L ^ 2 * radialKappa δ ^ 2) +
        (9 / (4 * L ^ 2)) * (∑ j : Fin N, (ψ j) ^ 2) := by
      unfold discreteRadialEnergy
      rw [add_div]
      congr 1
      have hL2 : L ^ 2 ≠ 0 := by positivity
      have hK2 : radialKappa δ ^ 2 ≠ 0 := by positivity
      have : (Real.exp (3 * δ / 4) - Real.exp (-(3 * δ / 4))) ^ 2 / (L ^ 2 * radialKappa δ ^ 2) =
          ((Real.exp (3 * δ / 4) - Real.exp (-(3 * δ / 4))) ^ 2 / radialKappa δ ^ 2) / L ^ 2 := by
        field_simp [hL2, hK2]
      calc (Real.exp (3 * δ / 4) - Real.exp (-(3 * δ / 4))) ^ 2 * (∑ j : Fin N, (ψ j) ^ 2) /
            (L ^ 2 * radialKappa δ ^ 2)
          = ((Real.exp (3 * δ / 4) - Real.exp (-(3 * δ / 4))) ^ 2 / (L ^ 2 * radialKappa δ ^ 2)) *
            (∑ j : Fin N, (ψ j) ^ 2) := by ring
        _ = (9 / 4 / L ^ 2) * (∑ j : Fin N, (ψ j) ^ 2) := by rw [this, hShift]
        _ = (9 / (4 * L ^ 2)) * (∑ j : Fin N, (ψ j) ^ 2) := by ring
    rw [hDecomp]
    have hCoeff : 0 ≤ 9 / (4 * L ^ 2) + mSq := by
      have hL2pos : 0 < L ^ 2 := by positivity
      have h1 : 0 ≤ (9 / 4 + mSq * L ^ 2) / L ^ 2 := div_nonneg (by linarith) (le_of_lt hL2pos)
      have h2 : (9 / 4 + mSq * L ^ 2) / L ^ 2 = 9 / (4 * L ^ 2) + mSq := by
        field_simp [ne_of_gt hL2pos]
      linarith
    have hGDiv : 0 ≤ ((∑ j : Fin N,
        if h : j.val + 1 < N then (ψ ⟨j.val + 1, h⟩ - ψ j) ^ 2 else (ψ j) ^ 2) +
      (if h0 : 0 < N then (ψ ⟨0, h0⟩) ^ 2 else 0)) / (L ^ 2 * radialKappa δ ^ 2) :=
      div_nonneg hGradNn (le_of_lt hden_pos)
    have hMassTerm : 0 ≤ (9 / (4 * L ^ 2) + mSq) * (∑ j : Fin N, (ψ j) ^ 2) :=
      mul_nonneg hCoeff hNormNn
    linarith
  · intro mSqL2 hBF
    have hnn : 0 ≤ 9 / 4 + mSqL2 := by linarith
    have hsq : Real.sqrt (9 / 4 + mSqL2) ^ 2 = 9 / 4 + mSqL2 := Real.sq_sqrt hnn
    unfold deltaPlus deltaMinus
    refine ⟨by nlinarith [hsq], by nlinarith [hsq], by ring, by ring,
      by linarith [Real.sqrt_nonneg (9 / 4 + mSqL2)]⟩
  · unfold deltaPlus
    refine ⟨?_, ?_, ?_⟩
    · have : (9 / 4 + -(9 / 4 : ℝ)) = 0 := by ring
      rw [this, Real.sqrt_zero]; ring
    · have : (9 / 4 + (0 : ℝ)) = (3 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]; ring
    · have : (9 / 4 + (4 : ℝ)) = (5 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]; ring
  · intro δ hδ
    have hsinh_ne : Real.sinh (3 * δ / 4) ≠ 0 := ne_of_gt (sinh_pos_of_pos (3 * δ / 4) (by linarith))
    unfold discreteRadialDispersion
    constructor
    · have harg : (3 - 3 / 2) * δ / 2 = 3 * δ / 4 := by ring
      rw [harg, div_self hsinh_ne]; norm_num
    · have harg : (0 - 3 / 2) * δ / 2 = -(3 * δ / 4) := by ring
      rw [harg, Real.sinh_neg, neg_div, div_self hsinh_ne]; norm_num

/-! ## Section 6: Explicit Finite-Cluster Scope Boundaries & Obstruction Witnesses -/

private theorem pow_ten_lt_pow_two (k : ℕ) (hk : k ≠ 0) :
    10 ^ (3 * k + 1) < 2 ^ (10 * k + 6) := by
  have h10 : 10 ^ 3 < 2 ^ 10 := by decide
  have hpow : (10 ^ 3) ^ k < (2 ^ 10) ^ k := Nat.pow_lt_pow_left h10 hk
  rw [← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have h6 : 10 < 2 ^ 6 := by decide
  have hmul : 10 ^ (3 * k) * 10 < 2 ^ (10 * k) * 2 ^ 6 := Nat.mul_lt_mul_of_lt_of_lt hpow h6
  rw [← Nat.pow_succ, ← Nat.pow_add] at hmul
  exact hmul

/-- **Headline Theorem 6 (`thm_cmhc_scope_boundaries_and_finite_cluster_obstructions`):**
    Certifies three explicit, quantitative scope boundaries separating what is proven from what
    remains open:
    (1) Exact finite-cluster Hilbert dimensions (`2^10 = 1,024`, `2^15 = 32,768`, `5^6 = 15,625`)
        versus the thermodynamic 4D `16^4 = 65,536`-vertex exponential wall `10^19660 < 2^65536`;
    (2) Exact string-breaking length ceiling `L_c = 2 m / σ_0`: for every `m > 0, σ_0 > 0`,
        `L > 2 m / σ_0 ↔ σ_0 L > 2 m` (beyond `L_c`, dynamical pair creation breaks the string);
    (3) Exact Breitenlohner-Freedman instability obstruction: for every `m² L² < -9 / 4`, no real
        scaling dimension `Δ ∈ ℝ` satisfies `Δ (Δ - 3) = m² L²`. -/
theorem thm_cmhc_scope_boundaries_and_finite_cluster_obstructions :
    (2 ^ (4 + 6) = 1024 ∧ 2 ^ (6 + 9) = 32768 ∧ 5 ^ 6 = 15625 ∧ 16 ^ 4 = 65536 ∧
     10 ^ 19660 < 2 ^ 65536) ∧
    (∀ m σ0 L : ℝ, 0 < m → 0 < σ0 → (2 * m / σ0 < L ↔ 2 * m < σ0 * L)) ∧
    (∀ mSqL2 : ℝ, mSqL2 < -(9 / 4 : ℝ) → ∀ Δ : ℝ, Δ * (Δ - 3) ≠ mSqL2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    have h := pow_ten_lt_pow_two 6553 (by omega)
    have hL : 3 * 6553 + 1 = 19660 := by decide
    have hR : 10 * 6553 + 6 = 65536 := by decide
    rw [hL, hR] at h
    exact h
  · intro m σ0 L hm hσ
    have hne : σ0 ≠ 0 := ne_of_gt hσ
    constructor
    · intro h
      have := mul_lt_mul_of_pos_left h hσ
      rwa [mul_div_cancel₀ _ hne] at this
    · intro h
      exact (div_lt_iff₀ hσ).mpr (by linarith)
  · intro mSqL2 hlt Δ hEq
    have hsq : 0 ≤ (Δ - 3 / 2) ^ 2 := sq_nonneg _
    nlinarith

end Curved3434ManyBodyQCAAndHorosphereContinuum
end Work

