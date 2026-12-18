module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Work.ConnesOrderOneUnrestrictedAndLorentzBoostGroup
public import Work.FiniteDimStoneConverseAndNonAmenableKMSModular
public import Work.QuantumOperatorFoundationsAndSimplicialSchlafli

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Non-Euclidean Spherical and Hyperbolic Schläfli Calculus, Quantum Data Processing with Petz Sufficiency, Two-Loop Standard Model and Pati-Salam RGE Unification, and Non-Replicated `96`-Dimensional Connes Order-One Rigidity

Scope: Four constructive pure-mathematics theorems proved from first principles:
1. `thm_non_euclidean_spherical_and_hyperbolic_schlafli_identity`:
   - 2D non-Euclidean Gauss-Bonnet/Schläfli area variation `dA_κ/dt = κ (α' + β' + γ')`, primal and
     dual spherical (`S²`, `κ = +1`) and hyperbolic (`H²`, `κ = -1`) laws of cosines derived from
     unit sphere / hyperboloid vertex embeddings, and strict area positivity (`α + β + γ > π` on
     `S²`, `α + β + γ < π` on `H²`);
   - 3D non-Euclidean (`S³`, `κ = +1`, and `H³`, `κ = -1`) Gram-matrix differential calculus:
     exact `2 × 2` Jacobi complementary-minor identity on `4 × 4` Gram matrices, closed-form
     partial derivatives `∂ℓ_{ij}/∂θ_{kl}` proving exact mixed-partial symmetry
     `∂ℓ_{e₁}/∂θ_{e₂} = ∂ℓ_{e₂}/∂θ_{e₁}` (integrability `dω_κ = 0` of the Schläfli 1-form), exact
     Poincaré radial potential `V_κ` satisfying `HasDerivAt (V_κ ∘ γ) ((κ/2) ∑ ℓ_e θ'_e)` with
     path-independence and vanishing loop integrals on star-shaped non-degenerate domains, plus
     explicit `S³` and `H³` simplex witnesses.
2. `thm_quantum_data_processing_strong_subadditivity_and_petz_sufficiency`:
   - Full finite-dimensional non-commuting Quantum Data Processing Inequality
     `D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)` for every CPTP Kraus channel `Φ`, proved directly via the
     relative modular resolvent integral representation and exact sum-of-squares Kadison-Schwarz;
   - Unitary invariance, tensor-ancilla invariance, and Strong Subadditivity of von Neumann entropy
     `S(ρ_{ABC}) + S(ρ_B) ≤ S(ρ_{AB}) + S(ρ_{BC})`;
   - Full biconditional Petz recovery sufficiency theorem
     `D(Φ(ρ) ‖ Φ(σ)) = D(ρ ‖ σ) ↔ petzChannel K σ hσ hΦσ (Φ(ρ)) = ρ` paired with CPTP verification
     and reference recovery from `Work.FiniteDimStoneConverseAndNonAmenableKMSModular`.
3. `thm_two_loop_sm_pati_salam_rge_unification_and_spectral_action_a4`:
   - Exact rational Standard Model 1-loop (`b = (41/10, -19/6, -7)`) and 2-loop Machacek-Vaughn
     gauge beta coefficients `B_{ij}` with exact Casimir symmetry `d_i B_{ij} = d_j B_{ji}`;
   - Universal 1-loop minimal `SU(5)` non-unification obstruction (`B_SM = 115 / 218 < 7 / 10`);
   - Exact Pati-Salam (`G_422 = SU(4)_C × SU(2)_L × SU(2)_R`) two-scale unification linear system
     `G_321 → G_422 → Spin(10)` with exact closed-form `(t_PS, t_GUT, α_GUT⁻¹)` and iff positivity
     cone `115/218 < B_exp < 35/16` (plus explicit PDG witness);
   - Exact 1-loop electromagnetic running and Connes-Chamseddine spectral-action `a₄` boundary
     relations (`sin² θ_W(M_GUT) = 3/8` and exact UV-to-IR running shifts).
4. `thm_non_replicated_m96_connes_order_one_and_generation_mixing`:
   - Full `96`-dimensional (`Bool × Fin 3 × Fin 4 × Fin 4`) non-replicated three-generation
     Pati-Salam representation `M_3(ℍ_R) ⊕ M_3(ℍ_L) ⊕ M_3(M_4(ℂ))` with explicit CKM/PMNS-mixed
     Yukawa and invertible Majorana Dirac operator `D_F = D_Yuk + D_Maj`;
   - Proof that Connes' order-one condition `[[D_F, π(a)], π(b)°] = 0` alone kills all off-diagonal
     generation mixing in `M_3(ℍ_R)` and `M_3(M_4(ℂ))` and locks them to generation-uniform
     `I_3 ⊗ (ℂ ⊕ M_3(ℂ))`;
   - Explicit constructive proof of the sharp left-handed weak decoupling obstruction (`M_3(ℍ_L)`
     satisfies order-zero and full order-one identically because `D_F` carries no `L ↔ L̄` Majorana
     term);
   - Exact closure under CKM Yukawa covariance (`[Q_L, Y_u Y_uᴴ] = [Q_L, Y_d Y_dᴴ] = 0`), killing
     all off-diagonal generation mixing in `M_3(ℍ_L)` and uniquely forcing generation-replicated
     `I_3 ⊗ (ℂ ⊕ ℍ_L ⊕ M_3(ℂ))`.

Does not prove:
- Equality of the integrated 3D Schläfli potential `V_κ` with the Riemannian Lebesgue volume
  measure on `S³` or `H³` via Lobachevsky orthoscheme integration;
- Infinite-dimensional von Neumann algebra DPI / Petz recovery or approximate rotated Petz bounds;
- Numerical integration of the coupled nonlinear 2-loop RGE ODEs or non-perturbative threshold
  matching;
- Derivation of the CKM/PMNS numerical entries or dynamical Higgs-potential stabilization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace NonEuclideanSchlafliDataProcessingAndTwoLoopRGE

open Filter Set Topology Matrix MeasureTheory
open scoped BigOperators Matrix ComplexOrder Interval

/-! ## Section 1: Non-Euclidean 2D Gauss-Bonnet and 3D Spherical/Hyperbolic Schläfli Calculus -/

/-- Inverse hyperbolic cosine `arccosh(u) = log(u + √(u² - 1))` for `u ≥ 1`. -/
def realArccosh (u : ℝ) : ℝ :=
  Real.log (u + Real.sqrt (u ^ 2 - 1))

/-- Non-Euclidean 2D triangle area `A_κ(α, β, γ) = κ * (α + β + γ - π)` (`κ = +1` on `S²`,
    `κ = -1` on `H²`). -/
def nonEucTriArea (κ α β γ : ℝ) : ℝ :=
  κ * (α + β + γ - Real.pi)

/-- Euclidean inner product on `ℝ³` (`Fin 3 → ℝ`). -/
def eucDot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Minkowski `(+, +, -)` inner product on `ℝ^{2,1}` (`Fin 3 → ℝ`). -/
def minkDot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 - u 2 * v 2

/-- `3 × 3` matrix whose rows are three vectors `u, v, w : Fin 3 → ℝ`. -/
def rowMat3 (u v w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![u, v, w]

/-- Geodesic edge length `arccos ⟨u, v⟩` between unit vectors on `S²`. -/
def sphEdgeLen (u v : Fin 3 → ℝ) : ℝ :=
  Real.arccos (eucDot3 u v)

/-- Interior spherical angle at vertex `w` of spherical triangle `(u, v, w)` on `S²`. -/
def sphAngle (u v w : Fin 3 → ℝ) : ℝ :=
  Real.arccos
    ((Real.cos (sphEdgeLen u v) - Real.cos (sphEdgeLen v w) * Real.cos (sphEdgeLen w u)) /
      (Real.sin (sphEdgeLen v w) * Real.sin (sphEdgeLen w u)))

/-- Geodesic edge length `arccosh(-⟨u, v⟩_L)` between points on the upper hyperboloid `H²`. -/
def hypEdgeLen (u v : Fin 3 → ℝ) : ℝ :=
  realArccosh (-minkDot3 u v)

/-- Interior hyperbolic angle at vertex `w` of hyperbolic triangle `(u, v, w)` on `H²`. -/
def hypAngle (u v w : Fin 3 → ℝ) : ℝ :=
  Real.arccos
    ((Real.cosh (hypEdgeLen v w) * Real.cosh (hypEdgeLen w u) - Real.cosh (hypEdgeLen u v)) /
      (Real.sinh (hypEdgeLen v w) * Real.sinh (hypEdgeLen w u)))

/-- The `6` unordered edge/ridge pairs `i < j` of a 3-simplex (`Fin 4`). -/
abbrev Edge4 := {e : Fin 4 × Fin 4 // e.1 < e.2}

/-- Complementary (opposite) edge pair `{k, l} = {0, 1, 2, 3} \ {i, j}` of a 3-simplex. -/
def oppEdge (e : Edge4) : Edge4 :=
  match e.1.1.val, e.1.2.val with
  | 0, 1 => ⟨(2, 3), by decide⟩
  | 0, 2 => ⟨(1, 3), by decide⟩
  | 0, 3 => ⟨(1, 2), by decide⟩
  | 1, 2 => ⟨(0, 3), by decide⟩
  | 1, 3 => ⟨(0, 2), by decide⟩
  | _, _ => ⟨(0, 1), by decide⟩

/-- Symmetric `4 × 4` facet-normal Gram matrix `G(θ)` with `G i i = 1` and
    `G i j = -cos θ_{ij}` for `i ≠ j`. -/
def gramMat4 (θ : Edge4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if hij : i < j then
      -Real.cos (θ ⟨(i, j), hij⟩)
    else if hji : j < i then
      -Real.cos (θ ⟨(j, i), hji⟩)
    else
      1

/-- Dual edge length `ℓ_κ(θ, e)` of ridge `e = F_i ∩ F_j` (connecting opposite vertices `oppEdge e`)
    for a spherical (`κ = +1`) or hyperbolic (`κ = -1`) 3-simplex Gram matrix `G(θ)`. -/
def nonEucEdgeLen (κ : ℝ) (θ : Edge4 → ℝ) (e : Edge4) : ℝ :=
  let H := (gramMat4 θ)⁻¹
  let k := (oppEdge e).1.1
  let l := (oppEdge e).1.2
  if κ = 1 then
    Real.arccos (H k l / Real.sqrt (H k k * H l l))
  else
    realArccosh (-H k l / Real.sqrt (H k k * H l l))

/-- Exact non-degeneracy domain for a spherical (`κ = +1`) or hyperbolic (`κ = -1`) 3-simplex
    Gram matrix `G(θ)`. -/
def IsValidNonEucGram (κ : ℝ) (θ : Edge4 → ℝ) : Prop :=
  (∀ e : Edge4, 0 < θ e ∧ θ e < Real.pi) ∧
  0 < κ * (gramMat4 θ).det ∧
  (∀ k : Fin 4, 0 < κ * (gramMat4 θ)⁻¹ k k) ∧
  (κ = -1 → ∀ e : Edge4, (gramMat4 θ)⁻¹ (oppEdge e).1.1 (oppEdge e).1.2 < 0)

/-- Algebraic cofactor bracket
    `B(H, k, l, p, q) = H_kk H_ll (H_kp H_lq + H_kq H_lp) - H_kl H_ll H_kp H_kq - H_kl H_kk H_lp H_lq`. -/
def gramCofactorBracket (H : Matrix (Fin 4) (Fin 4) ℝ) (k l p q : Fin 4) : ℝ :=
  H k k * H l l * (H k p * H l q + H k q * H l p) -
    H k l * H l l * H k p * H k q -
    H k l * H k k * H l p * H l q

/-- Exact closed-form partial derivative `∂ℓ_κ(θ, e₁) / ∂θ_{e₂}` of the dual edge length with
    respect to dihedral angle `θ_{e₂}`. -/
def partialNonEucEdgeLen (κ : ℝ) (θ : Edge4 → ℝ) (e₁ e₂ : Edge4) : ℝ :=
  let G := gramMat4 θ
  let H := G⁻¹
  let k := (oppEdge e₁).1.1
  let l := (oppEdge e₁).1.2
  Real.sqrt (κ * G.det) * (Real.sin (θ e₂) / Real.sin (θ e₁)) *
    (gramCofactorBracket H k l e₂.1.1 e₂.1.2 / (H k k * H l l))

/-- Star-shaped radial segment `θ₀ + s • (θ - θ₀)` in angle space `Edge4 → ℝ`. -/
def angleSegment (θ₀ θ : Edge4 → ℝ) (s : ℝ) : Edge4 → ℝ :=
  fun e => θ₀ e + s * (θ e - θ₀ e)

/-- Milnor-Schläfli radial volume potential
    `V_κ(θ) = V₀ + ∫₀¹ (κ/2) ∑_e ℓ_κ(θ₀ + s(θ - θ₀), e) (θ_e - θ₀_e) ds`. -/
def schlafliPotential (κ V₀ : ℝ) (θ₀ θ : Edge4 → ℝ) : ℝ :=
  V₀ + ∫ s in (0 : ℝ)..1,
    (κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (angleSegment θ₀ θ s) e * (θ e - θ₀ e)

/-- Right-angled spherical tetrahedron (`θ_e = π / 2` for all 6 edges, `G = I₄`). -/
def rightSphericalAngles : Edge4 → ℝ :=
  fun _ => Real.pi / 2

/-- Compact regular hyperbolic tetrahedron (`θ_e = arccos(2 / 5)` for all 6 edges, `cosh ℓ = 2`). -/
def compactHyperbolicAngles : Edge4 → ℝ :=
  fun _ => Real.arccos ((2 : ℝ) / 5)

section NonEuclideanSchlafliProofs

private lemma realArccosh_cosh_sinh {u : ℝ} (hu : 1 ≤ u) :
    Real.cosh (realArccosh u) = u ∧
    Real.sinh (realArccosh u) = Real.sqrt (u ^ 2 - 1) ∧
    (1 < u → 0 < realArccosh u) := by
  have hu2 : 0 ≤ u ^ 2 - 1 := by nlinarith
  have hpos : 0 < u + Real.sqrt (u ^ 2 - 1) := by
    have hs : 0 ≤ Real.sqrt (u ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have hinv : (u + Real.sqrt (u ^ 2 - 1))⁻¹ = u - Real.sqrt (u ^ 2 - 1) := by
    have hmul : (u + Real.sqrt (u ^ 2 - 1)) * (u - Real.sqrt (u ^ 2 - 1)) = 1 := by
      have hsq : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt hu2
      nlinarith
    exact inv_eq_of_mul_eq_one_right hmul
  have hexp : Real.exp (realArccosh u) = u + Real.sqrt (u ^ 2 - 1) := Real.exp_log hpos
  have hexpNeg : Real.exp (-realArccosh u) = u - Real.sqrt (u ^ 2 - 1) := by
    rw [Real.exp_neg, hexp, hinv]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cosh_eq, hexp, hexpNeg]
    ring
  · rw [Real.sinh_eq, hexp, hexpNeg]
    ring
  · intro hgt
    have hspos : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    exact Real.log_pos (by linarith)

private lemma realArccosh_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt realArccosh (1 / Real.sqrt (u ^ 2 - 1)) u := by
  have hu2 : 0 < u ^ 2 - 1 := by nlinarith
  have hspos : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr hu2
  have hsumPos : 0 < u + Real.sqrt (u ^ 2 - 1) := by linarith
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * u) u := by
    simpa using ((hasDerivAt_pow 2 u).sub_const 1)
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - 1)) (2 * u / (2 * Real.sqrt (u ^ 2 - 1))) u :=
    h1.sqrt (ne_of_gt hu2)
  have h3 : HasDerivAt (fun x : ℝ => x + Real.sqrt (x ^ 2 - 1))
      (1 + 2 * u / (2 * Real.sqrt (u ^ 2 - 1))) u :=
    (hasDerivAt_id u).add h2
  have h4 := h3.log (ne_of_gt hsumPos)
  refine h4.congr_deriv ?_
  have hsne : Real.sqrt (u ^ 2 - 1) ≠ 0 := ne_of_gt hspos
  have hsumne : u + Real.sqrt (u ^ 2 - 1) ≠ 0 := ne_of_gt hsumPos
  field_simp [hsne, hsumne]
  ring

private lemma nonEucTriArea_hasDerivAt {κ : ℝ} {α β γ : ℝ → ℝ} {α' β' γ' t₀ : ℝ}
    (hα : HasDerivAt α α' t₀) (hβ : HasDerivAt β β' t₀) (hγ : HasDerivAt γ γ' t₀) :
    HasDerivAt (fun t => nonEucTriArea κ (α t) (β t) (γ t)) (κ * (α' + β' + γ')) t₀ := by
  unfold nonEucTriArea
  simpa using (((hα.add hβ).add hγ).sub_const Real.pi).const_mul κ

private lemma eucDot3_symm (u v : Fin 3 → ℝ) : eucDot3 u v = eucDot3 v u := by
  unfold eucDot3
  ring

private lemma minkDot3_symm (u v : Fin 3 → ℝ) : minkDot3 u v = minkDot3 v u := by
  unfold minkDot3
  ring

private lemma rowMat3_det_sq_euc (u v w : Fin 3 → ℝ)
    (hu : eucDot3 u u = 1) (hv : eucDot3 v v = 1) (hw : eucDot3 w w = 1) :
    (rowMat3 u v w).det ^ 2 =
      1 - eucDot3 v w ^ 2 - eucDot3 w u ^ 2 - eucDot3 u v ^ 2 +
        2 * eucDot3 v w * eucDot3 w u * eucDot3 u v := by
  have hdetMul : ((rowMat3 u v w) * (rowMat3 u v w)ᵀ).det = (rowMat3 u v w).det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hM : (rowMat3 u v w) * (rowMat3 u v w)ᵀ =
      !![eucDot3 u u, eucDot3 u v, eucDot3 u w;
         eucDot3 v u, eucDot3 v v, eucDot3 v w;
         eucDot3 w u, eucDot3 w v, eucDot3 w w] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [rowMat3, eucDot3, Matrix.transpose_apply]
  rw [← hdetMul, hM, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
    Matrix.head_fin_const]
  rw [hu, hv, hw, eucDot3_symm v u, eucDot3_symm w v, eucDot3_symm u w]
  ring

private lemma rowMat3_det_sq_mink (u v w : Fin 3 → ℝ)
    (hu : minkDot3 u u = -1) (hv : minkDot3 v v = -1) (hw : minkDot3 w w = -1) :
    (rowMat3 u v w).det ^ 2 =
      1 - minkDot3 v w ^ 2 - minkDot3 w u ^ 2 - minkDot3 u v ^ 2 -
        2 * minkDot3 v w * minkDot3 w u * minkDot3 u v := by
  let η : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
  have hηDet : η.det = -1 := by
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  have hdetMul : ((rowMat3 u v w) * η * (rowMat3 u v w)ᵀ).det = -((rowMat3 u v w).det ^ 2) := by
    rw [Matrix.det_mul, Matrix.det_mul, hηDet, Matrix.det_transpose]
    ring
  have hM : (rowMat3 u v w) * η * (rowMat3 u v w)ᵀ =
      !![minkDot3 u u, minkDot3 u v, minkDot3 u w;
         minkDot3 v u, minkDot3 v v, minkDot3 v w;
         minkDot3 w u, minkDot3 w v, minkDot3 w w] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [rowMat3, η, minkDot3, Matrix.transpose_apply] <;> ring
  rw [hM, Matrix.det_fin_three] at hdetMul
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
    Matrix.head_fin_const] at hdetMul
  rw [hu, hv, hw, minkDot3_symm v u, minkDot3_symm w v, minkDot3_symm u w] at hdetMul
  linarith

private lemma sph_dot_lt_one_of_det_ne_zero {u v w : Fin 3 → ℝ}
    (hu : eucDot3 u u = 1) (hv : eucDot3 v v = 1) (hw : eucDot3 w w = 1)
    (hdet : (rowMat3 u v w).det ≠ 0) :
    |eucDot3 u v| < 1 := by
  have hsq : 0 < (rowMat3 u v w).det ^ 2 := sq_pos_of_ne_zero hdet
  have hId := rowMat3_det_sq_euc u v w hu hv hw
  have hnonneg : 0 ≤ (eucDot3 u v * eucDot3 v w - eucDot3 w u) ^ 2 := sq_nonneg _
  have h1 : (1 - eucDot3 u v ^ 2) * (1 - eucDot3 v w ^ 2) =
      (rowMat3 u v w).det ^ 2 + (eucDot3 u v * eucDot3 v w - eucDot3 w u) ^ 2 := by
    rw [hId]; ring
  have hposProd : 0 < (1 - eucDot3 u v ^ 2) * (1 - eucDot3 v w ^ 2) := by linarith
  have hcs : ∀ x y : Fin 3 → ℝ, eucDot3 x x = 1 → eucDot3 y y = 1 → eucDot3 x y ^ 2 ≤ 1 := by
    intro x y hx hy
    have hLag : (eucDot3 x x) * (eucDot3 y y) - eucDot3 x y ^ 2 =
        (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 +
          (x 2 * y 0 - x 0 * y 2) ^ 2 := by
      unfold eucDot3; ring
    rw [hx, hy] at hLag
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1),
      sq_nonneg (x 2 * y 0 - x 0 * y 2)]
  have hvw : 0 ≤ 1 - eucDot3 v w ^ 2 := by linarith [hcs v w hv hw]
  have huv : 0 < 1 - eucDot3 u v ^ 2 := by
    by_contra hle
    push Not at hle
    have : (1 - eucDot3 u v ^ 2) * (1 - eucDot3 v w ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hvw
    linarith
  have hsqLt : eucDot3 u v ^ 2 < 1 := by linarith
  exact sq_lt_one_iff_abs_lt_one.mp hsqLt

private lemma mink_neg_dot_gt_one_of_det_ne_zero {u v w : Fin 3 → ℝ}
    (hu : minkDot3 u u = -1) (hv : minkDot3 v v = -1)
    (hu2 : 0 < u 2) (hv2 : 0 < v 2) (hdet : (rowMat3 u v w).det ≠ 0) :
    1 < -minkDot3 u v := by
  have hne : u ≠ v := by
    intro heq
    subst heq
    apply hdet
    rw [Matrix.det_fin_three]
    simp [rowMat3]
    ring
  have hu2sq : u 2 ^ 2 = 1 + u 0 ^ 2 + u 1 ^ 2 := by unfold minkDot3 at hu; linarith
  have hv2sq : v 2 ^ 2 = 1 + v 0 ^ 2 + v 1 ^ 2 := by unfold minkDot3 at hv; linarith
  have hLag : (u 2 * v 2) ^ 2 - (1 + u 0 * v 0 + u 1 * v 1) ^ 2 =
      (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    have : (u 2 * v 2) ^ 2 = u 2 ^ 2 * v 2 ^ 2 := by ring
    rw [this, hu2sq, hv2sq]
    ring
  have hstrict : 0 < (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : u 0 = v 0 := by
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 0 * v 1 - u 1 * v 0)]
    have h1 : u 1 = v 1 := by
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 0 * v 1 - u 1 * v 0)]
    have h2sq : u 2 ^ 2 = v 2 ^ 2 := by rw [hu2sq, hv2sq, h0, h1]
    have h2 : u 2 = v 2 := by nlinarith
    apply hne
    ext i
    fin_cases i <;> assumption
  have hprodPos : 0 < u 2 * v 2 := mul_pos hu2 hv2
  unfold minkDot3
  by_cases hsign : 1 + u 0 * v 0 + u 1 * v 1 ≤ 0
  · linarith
  · push Not at hsign
    nlinarith

private lemma sph_triangle_laws_and_area_pos {u v w : Fin 3 → ℝ}
    (hu : eucDot3 u u = 1) (hv : eucDot3 v v = 1) (hw : eucDot3 w w = 1)
    (hdet : (rowMat3 u v w).det ≠ 0) :
    let a := sphEdgeLen v w
    let b := sphEdgeLen w u
    let c := sphEdgeLen u v
    let α := sphAngle v w u
    let β := sphAngle w u v
    let γ := sphAngle u v w
    Real.cos c = Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos γ ∧
    Real.cos γ = -Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos c ∧
    0 < nonEucTriArea 1 α β γ := by
  intro a b c α β γ
  have hdet2 : (rowMat3 v w u).det = (rowMat3 u v w).det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp [rowMat3]; ring
  have hdet3 : (rowMat3 w u v).det = (rowMat3 u v w).det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp [rowMat3]; ring
  have hdet_vwu : (rowMat3 v w u).det ≠ 0 := by rwa [hdet2]
  have hdet_wuv : (rowMat3 w u v).det ≠ 0 := by rwa [hdet3]
  have huv_abs := sph_dot_lt_one_of_det_ne_zero hu hv hw hdet
  have hvw_abs := sph_dot_lt_one_of_det_ne_zero hv hw hu hdet_vwu
  have hwu_abs := sph_dot_lt_one_of_det_ne_zero hw hu hv hdet_wuv
  have hca : Real.cos a = eucDot3 v w := Real.cos_arccos (abs_le.mp hvw_abs.le).1 (abs_le.mp hvw_abs.le).2
  have hcb : Real.cos b = eucDot3 w u := Real.cos_arccos (abs_le.mp hwu_abs.le).1 (abs_le.mp hwu_abs.le).2
  have hcc : Real.cos c = eucDot3 u v := Real.cos_arccos (abs_le.mp huv_abs.le).1 (abs_le.mp huv_abs.le).2
  have hsa : Real.sin a = Real.sqrt (1 - eucDot3 v w ^ 2) := Real.sin_arccos (eucDot3 v w)
  have hsb : Real.sin b = Real.sqrt (1 - eucDot3 w u ^ 2) := Real.sin_arccos (eucDot3 w u)
  have hsc : Real.sin c = Real.sqrt (1 - eucDot3 u v ^ 2) := Real.sin_arccos (eucDot3 u v)
  have hsa_pos : 0 < Real.sin a := by
    rw [hsa]; exact Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hvw_abs])
  have hsb_pos : 0 < Real.sin b := by
    rw [hsb]; exact Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hwu_abs])
  have hsc_pos : 0 < Real.sin c := by
    rw [hsc]; exact Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp huv_abs])
  have hsa_sq : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq a]
  have hsb_sq : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq b]
  have hsc_sq : Real.sin c ^ 2 = 1 - Real.cos c ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq c]
  have hD : (rowMat3 u v w).det ^ 2 =
      1 - Real.cos a ^ 2 - Real.cos b ^ 2 - Real.cos c ^ 2 +
        2 * Real.cos a * Real.cos b * Real.cos c := by
    rw [hca, hcb, hcc]; exact rowMat3_det_sq_euc u v w hu hv hw
  have hDpos : 0 < (rowMat3 u v w).det ^ 2 := sq_pos_of_ne_zero hdet
  have hDabs : 0 < |(rowMat3 u v w).det| := abs_pos.mpr hdet
  have hangle_props :
      ∀ (x y z : ℝ), 0 < Real.sin x → 0 < Real.sin y →
        Real.sin x ^ 2 * Real.sin y ^ 2 - (Real.cos z - Real.cos x * Real.cos y) ^ 2 =
          (rowMat3 u v w).det ^ 2 →
        let θ := Real.arccos ((Real.cos z - Real.cos x * Real.cos y) / (Real.sin x * Real.sin y))
        Real.cos θ = (Real.cos z - Real.cos x * Real.cos y) / (Real.sin x * Real.sin y) ∧
        Real.sin θ = |(rowMat3 u v w).det| / (Real.sin x * Real.sin y) ∧
        0 < θ ∧ θ < Real.pi := by
    intro x y z hsx hsy hdiff
    intro θ
    set r := (Real.cos z - Real.cos x * Real.cos y) / (Real.sin x * Real.sin y)
    have hden : 0 < Real.sin x * Real.sin y := mul_pos hsx hsy
    have hr1 : 1 - r ^ 2 = ((rowMat3 u v w).det / (Real.sin x * Real.sin y)) ^ 2 := by
      have hne : Real.sin x * Real.sin y ≠ 0 := ne_of_gt hden
      have : 1 - r ^ 2 =
          (Real.sin x ^ 2 * Real.sin y ^ 2 - (Real.cos z - Real.cos x * Real.cos y) ^ 2) /
            (Real.sin x * Real.sin y) ^ 2 := by
        simp only [r]; field_simp [hne]
      rw [this, hdiff, div_pow]
    have hr_lt : |r| < 1 := by
      have hr2 : r ^ 2 < 1 := by
        have hpos : 0 < ((rowMat3 u v w).det / (Real.sin x * Real.sin y)) ^ 2 :=
          sq_pos_of_ne_zero (div_ne_zero hdet (ne_of_gt hden))
        linarith
      exact sq_lt_one_iff_abs_lt_one.mp hr2
    have hr_bounds := abs_lt.mp hr_lt
    refine ⟨Real.cos_arccos hr_bounds.1.le hr_bounds.2.le, ?_,
      Real.arccos_pos.mpr hr_bounds.2, Real.arccos_lt_pi.mpr hr_bounds.1⟩
    rw [show θ = Real.arccos r from rfl, Real.sin_arccos, hr1, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos hden]
  have hγ_id : Real.sin a ^ 2 * Real.sin b ^ 2 - (Real.cos c - Real.cos a * Real.cos b) ^ 2 =
      (rowMat3 u v w).det ^ 2 := by
    rw [hsa_sq, hsb_sq, hD]; ring
  have hα_id : Real.sin b ^ 2 * Real.sin c ^ 2 - (Real.cos a - Real.cos b * Real.cos c) ^ 2 =
      (rowMat3 u v w).det ^ 2 := by
    rw [hsb_sq, hsc_sq, hD]; ring
  have hβ_id : Real.sin c ^ 2 * Real.sin a ^ 2 - (Real.cos b - Real.cos c * Real.cos a) ^ 2 =
      (rowMat3 u v w).det ^ 2 := by
    rw [hsc_sq, hsa_sq, hD]; ring
  have hγp := hangle_props a b c hsa_pos hsb_pos hγ_id
  have hαp :
      Real.cos α = (Real.cos a - Real.cos b * Real.cos c) / (Real.sin b * Real.sin c) ∧
      Real.sin α = |(rowMat3 u v w).det| / (Real.sin b * Real.sin c) ∧
      0 < α ∧ α < Real.pi := by
    have h := hangle_props b c a hsb_pos hsc_pos hα_id
    have hαeq : α = Real.arccos ((Real.cos a - Real.cos b * Real.cos c) / (Real.sin b * Real.sin c)) := by
      simp only [α, sphAngle, a, b, c, sphEdgeLen, eucDot3_symm u v, eucDot3_symm v w,
        eucDot3_symm w u]
      ring_nf
    simpa [← hαeq] using h
  have hβp :
      Real.cos β = (Real.cos b - Real.cos c * Real.cos a) / (Real.sin c * Real.sin a) ∧
      Real.sin β = |(rowMat3 u v w).det| / (Real.sin c * Real.sin a) ∧
      0 < β ∧ β < Real.pi := by
    have h := hangle_props c a b hsc_pos hsa_pos hβ_id
    have hβeq : β = Real.arccos ((Real.cos b - Real.cos c * Real.cos a) / (Real.sin c * Real.sin a)) := by
      simp only [β, sphAngle, a, b, c, sphEdgeLen, eucDot3_symm u v, eucDot3_symm v w,
        eucDot3_symm w u]
      ring_nf
    simpa [← hβeq] using h
  have hPrimal : Real.cos c = Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos γ := by
    have hγc : Real.cos γ = (Real.cos c - Real.cos a * Real.cos b) / (Real.sin a * Real.sin b) := hγp.1
    rw [hγc]
    have hne : Real.sin a * Real.sin b ≠ 0 := ne_of_gt (mul_pos hsa_pos hsb_pos)
    field_simp [hne]
    ring
  have hDual : Real.cos γ = -Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos c := by
    have hγc : Real.cos γ = (Real.cos c - Real.cos a * Real.cos b) / (Real.sin a * Real.sin b) := hγp.1
    rw [hγc, hαp.1, hβp.1, hαp.2.1, hβp.2.1]
    have hneA : Real.sin a ≠ 0 := ne_of_gt hsa_pos
    have hneB : Real.sin b ≠ 0 := ne_of_gt hsb_pos
    have hneC : Real.sin c ≠ 0 := ne_of_gt hsc_pos
    field_simp [hneA, hneB, hneC]
    have hsqAbs : |(rowMat3 u v w).det| ^ 2 = (rowMat3 u v w).det ^ 2 := sq_abs _
    have hD' : |(rowMat3 u v w).det| * |(rowMat3 u v w).det| =
        1 - Real.cos a ^ 2 - Real.cos b ^ 2 - Real.cos c ^ 2 +
          2 * Real.cos a * Real.cos b * Real.cos c := by
      rw [← sq, hsqAbs, hD]
    rw [hD', hsc_sq]
    ring
  refine ⟨hPrimal, hDual, ?_⟩
  unfold nonEucTriArea
  rw [one_mul]
  by_cases hsum : Real.pi ≤ α + β
  · linarith [hγp.2.2.1]
  · push Not at hsum
    have hsinα : 0 < Real.sin α := by
      rw [hαp.2.1]; exact div_pos hDabs (mul_pos hsb_pos hsc_pos)
    have hsinβ : 0 < Real.sin β := by
      rw [hβp.2.1]; exact div_pos hDabs (mul_pos hsc_pos hsa_pos)
    have hcc_lt : Real.cos c < 1 := by
      rw [hcc]; exact (abs_lt.mp huv_abs).2
    have hcos_lt : Real.cos γ < Real.cos (Real.pi - (α + β)) := by
      rw [hDual, Real.cos_pi_sub, Real.cos_add]
      have hprodPos : 0 < Real.sin α * Real.sin β := mul_pos hsinα hsinβ
      have hmulLt : Real.sin α * Real.sin β * Real.cos c < Real.sin α * Real.sin β * 1 :=
        mul_lt_mul_of_pos_left hcc_lt hprodPos
      linarith
    have hγ_gt : Real.pi - (α + β) < γ := by
      by_contra hle
      push Not at hle
      have hge := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hγp.2.2.1], hγp.2.2.2.le⟩
        ⟨by linarith, by linarith [hαp.2.2.1, hβp.2.2.1]⟩ hle
      linarith
    linarith

private lemma hyp_triangle_laws_and_area_pos {u v w : Fin 3 → ℝ}
    (hu : minkDot3 u u = -1) (hv : minkDot3 v v = -1) (hw : minkDot3 w w = -1)
    (hu2 : 0 < u 2) (hv2 : 0 < v 2) (hw2 : 0 < w 2)
    (hdet : (rowMat3 u v w).det ≠ 0) :
    let a := hypEdgeLen v w
    let b := hypEdgeLen w u
    let c := hypEdgeLen u v
    let α := hypAngle v w u
    let β := hypAngle w u v
    let γ := hypAngle u v w
    Real.cosh c = Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos γ ∧
    Real.cos γ = -Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cosh c ∧
    0 < nonEucTriArea (-1) α β γ := by
  intro a b c α β γ
  have hdet2 : (rowMat3 v w u).det = (rowMat3 u v w).det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [rowMat3]; ring
  have hdet3 : (rowMat3 w u v).det = (rowMat3 u v w).det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [rowMat3]; ring
  have hdet_vwu : (rowMat3 v w u).det ≠ 0 := by rwa [hdet2]
  have hdet_wuv : (rowMat3 w u v).det ≠ 0 := by rwa [hdet3]
  have huv_gt := mink_neg_dot_gt_one_of_det_ne_zero hu hv hu2 hv2 hdet
  have hvw_gt := mink_neg_dot_gt_one_of_det_ne_zero hv hw hv2 hw2 hdet_vwu
  have hwu_gt := mink_neg_dot_gt_one_of_det_ne_zero hw hu hw2 hu2 hdet_wuv
  have hpa := realArccosh_cosh_sinh hvw_gt.le
  have hpb := realArccosh_cosh_sinh hwu_gt.le
  have hpc := realArccosh_cosh_sinh huv_gt.le
  have hca : Real.cosh a = -minkDot3 v w := hpa.1
  have hcb : Real.cosh b = -minkDot3 w u := hpb.1
  have hcc : Real.cosh c = -minkDot3 u v := hpc.1
  have hsa : Real.sinh a = Real.sqrt ((-minkDot3 v w) ^ 2 - 1) := hpa.2.1
  have hsb : Real.sinh b = Real.sqrt ((-minkDot3 w u) ^ 2 - 1) := hpb.2.1
  have hsc : Real.sinh c = Real.sqrt ((-minkDot3 u v) ^ 2 - 1) := hpc.2.1
  have hsa_pos : 0 < Real.sinh a := by rw [hsa]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hsb_pos : 0 < Real.sinh b := by rw [hsb]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hsc_pos : 0 < Real.sinh c := by rw [hsc]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hsa_sq : Real.sinh a ^ 2 = Real.cosh a ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq a]
  have hsb_sq : Real.sinh b ^ 2 = Real.cosh b ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq b]
  have hsc_sq : Real.sinh c ^ 2 = Real.cosh c ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq c]
  have hD : (rowMat3 u v w).det ^ 2 =
      1 - Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 +
        2 * Real.cosh a * Real.cosh b * Real.cosh c := by
    rw [hca, hcb, hcc]
    have hM := rowMat3_det_sq_mink u v w hu hv hw
    linarith
  have hDabs : 0 < |(rowMat3 u v w).det| := abs_pos.mpr hdet
  have hangle_props :
      ∀ (x y z : ℝ), 0 < Real.sinh x → 0 < Real.sinh y →
        Real.sinh x ^ 2 * Real.sinh y ^ 2 - (Real.cosh x * Real.cosh y - Real.cosh z) ^ 2 =
          (rowMat3 u v w).det ^ 2 →
        let θ := Real.arccos ((Real.cosh x * Real.cosh y - Real.cosh z) / (Real.sinh x * Real.sinh y))
        Real.cos θ = (Real.cosh x * Real.cosh y - Real.cosh z) / (Real.sinh x * Real.sinh y) ∧
        Real.sin θ = |(rowMat3 u v w).det| / (Real.sinh x * Real.sinh y) ∧
        0 < θ ∧ θ < Real.pi := by
    intro x y z hsx hsy hdiff
    intro θ
    set r := (Real.cosh x * Real.cosh y - Real.cosh z) / (Real.sinh x * Real.sinh y)
    have hden : 0 < Real.sinh x * Real.sinh y := mul_pos hsx hsy
    have hr1 : 1 - r ^ 2 = ((rowMat3 u v w).det / (Real.sinh x * Real.sinh y)) ^ 2 := by
      have hne : Real.sinh x * Real.sinh y ≠ 0 := ne_of_gt hden
      have : 1 - r ^ 2 =
          (Real.sinh x ^ 2 * Real.sinh y ^ 2 - (Real.cosh x * Real.cosh y - Real.cosh z) ^ 2) /
            (Real.sinh x * Real.sinh y) ^ 2 := by
        simp only [r]; field_simp [hne]
      rw [this, hdiff, div_pow]
    have hr_lt : |r| < 1 := by
      have hr2 : r ^ 2 < 1 := by
        have hpos : 0 < ((rowMat3 u v w).det / (Real.sinh x * Real.sinh y)) ^ 2 :=
          sq_pos_of_ne_zero (div_ne_zero hdet (ne_of_gt hden))
        linarith
      exact sq_lt_one_iff_abs_lt_one.mp hr2
    have hr_bounds := abs_lt.mp hr_lt
    refine ⟨Real.cos_arccos hr_bounds.1.le hr_bounds.2.le, ?_,
      Real.arccos_pos.mpr hr_bounds.2, Real.arccos_lt_pi.mpr hr_bounds.1⟩
    rw [show θ = Real.arccos r from rfl, Real.sin_arccos, hr1, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos hden]
  have hγ_id : Real.sinh a ^ 2 * Real.sinh b ^ 2 - (Real.cosh a * Real.cosh b - Real.cosh c) ^ 2 =
      (rowMat3 u v w).det ^ 2 := by
    rw [hsa_sq, hsb_sq, hD]; ring
  have hα_id : Real.sinh b ^ 2 * Real.sinh c ^ 2 - (Real.cosh b * Real.cosh c - Real.cosh a) ^ 2 =
      (rowMat3 u v w).det ^ 2 := by
    rw [hsb_sq, hsc_sq, hD]; ring
  have hβ_id : Real.sinh c ^ 2 * Real.sinh a ^ 2 - (Real.cosh c * Real.cosh a - Real.cosh b) ^ 2 =
      (rowMat3 u v w).det ^ 2 := by
    rw [hsc_sq, hsa_sq, hD]; ring
  have hγp := hangle_props a b c hsa_pos hsb_pos hγ_id
  have hαp :
      Real.cos α = (Real.cosh b * Real.cosh c - Real.cosh a) / (Real.sinh b * Real.sinh c) ∧
      Real.sin α = |(rowMat3 u v w).det| / (Real.sinh b * Real.sinh c) ∧
      0 < α ∧ α < Real.pi := by
    have h := hangle_props b c a hsb_pos hsc_pos hα_id
    have hαeq : α = Real.arccos ((Real.cosh b * Real.cosh c - Real.cosh a) / (Real.sinh b * Real.sinh c)) := by
      simp only [α, hypAngle, a, b, c, hypEdgeLen, minkDot3_symm u v, minkDot3_symm v w,
        minkDot3_symm w u]
      ring_nf
    simpa [← hαeq] using h
  have hβp :
      Real.cos β = (Real.cosh c * Real.cosh a - Real.cosh b) / (Real.sinh c * Real.sinh a) ∧
      Real.sin β = |(rowMat3 u v w).det| / (Real.sinh c * Real.sinh a) ∧
      0 < β ∧ β < Real.pi := by
    have h := hangle_props c a b hsc_pos hsa_pos hβ_id
    have hβeq : β = Real.arccos ((Real.cosh c * Real.cosh a - Real.cosh b) / (Real.sinh c * Real.sinh a)) := by
      simp only [β, hypAngle, a, b, c, hypEdgeLen, minkDot3_symm u v, minkDot3_symm v w,
        minkDot3_symm w u]
      ring_nf
    simpa [← hβeq] using h
  have hPrimal : Real.cosh c = Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos γ := by
    have hγc : Real.cos γ = (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) := hγp.1
    rw [hγc]
    have hne : Real.sinh a * Real.sinh b ≠ 0 := ne_of_gt (mul_pos hsa_pos hsb_pos)
    field_simp [hne]
    ring
  have hDual_gen : ∀ (x y z p q r : ℝ),
      Real.cos r = (Real.cosh x * Real.cosh y - Real.cosh z) / (Real.sinh x * Real.sinh y) →
      Real.cos p = (Real.cosh y * Real.cosh z - Real.cosh x) / (Real.sinh y * Real.sinh z) →
      Real.cos q = (Real.cosh z * Real.cosh x - Real.cosh y) / (Real.sinh z * Real.sinh x) →
      Real.sin p = |(rowMat3 u v w).det| / (Real.sinh y * Real.sinh z) →
      Real.sin q = |(rowMat3 u v w).det| / (Real.sinh z * Real.sinh x) →
      0 < Real.sinh x → 0 < Real.sinh y → 0 < Real.sinh z →
      (rowMat3 u v w).det ^ 2 =
        1 - Real.cosh x ^ 2 - Real.cosh y ^ 2 - Real.cosh z ^ 2 +
          2 * Real.cosh x * Real.cosh y * Real.cosh z →
      Real.cos r = -Real.cos p * Real.cos q + Real.sin p * Real.sin q * Real.cosh z := by
    intro x y z p q r hcr hcp hcq hsp hsq hsx hsy hsz hDx
    rw [hcr, hcp, hcq, hsp, hsq]
    have hneX : Real.sinh x ≠ 0 := ne_of_gt hsx
    have hneY : Real.sinh y ≠ 0 := ne_of_gt hsy
    have hneZ : Real.sinh z ≠ 0 := ne_of_gt hsz
    field_simp [hneX, hneY, hneZ]
    have hsqAbs : |(rowMat3 u v w).det| * |(rowMat3 u v w).det| = (rowMat3 u v w).det ^ 2 := by
      rw [← sq, sq_abs]
    have hsz_sq : Real.sinh z ^ 2 = Real.cosh z ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq z]
    rw [hsqAbs, hDx, hsz_sq]
    ring
  have hDual_γ : Real.cos γ = -Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cosh c :=
    hDual_gen a b c α β γ hγp.1 hαp.1 hβp.1 hαp.2.1 hβp.2.1 hsa_pos hsb_pos hsc_pos hD
  have hDual_α : Real.cos α = -Real.cos β * Real.cos γ + Real.sin β * Real.sin γ * Real.cosh a := by
    apply hDual_gen b c a β γ α hαp.1 hβp.1 hγp.1 hβp.2.1 hγp.2.1 hsb_pos hsc_pos hsa_pos
    linarith [hD]
  have hDual_β : Real.cos β = -Real.cos γ * Real.cos α + Real.sin γ * Real.sin α * Real.cosh b := by
    apply hDual_gen c a b γ α β hβp.1 hγp.1 hαp.1 hγp.2.1 hαp.2.1 hsc_pos hsa_pos hsb_pos
    linarith [hD]
  refine ⟨hPrimal, hDual_γ, ?_⟩
  unfold nonEucTriArea
  have hsinα : 0 < Real.sin α := by rw [hαp.2.1]; exact div_pos hDabs (mul_pos hsb_pos hsc_pos)
  have hsinβ : 0 < Real.sin β := by rw [hβp.2.1]; exact div_pos hDabs (mul_pos hsc_pos hsa_pos)
  have hsinγ : 0 < Real.sin γ := by rw [hγp.2.1]; exact div_pos hDabs (mul_pos hsa_pos hsb_pos)
  have hSumPos_α : 0 < Real.cos α + Real.cos (β + γ) := by
    rw [hDual_α, Real.cos_add]
    have hca_gt : 1 < Real.cosh a := by rw [hca]; exact hvw_gt
    have hmulGt : Real.sin β * Real.sin γ * 1 < Real.sin β * Real.sin γ * Real.cosh a :=
      mul_lt_mul_of_pos_left hca_gt (mul_pos hsinβ hsinγ)
    linarith
  have hSumPos_β : 0 < Real.cos β + Real.cos (γ + α) := by
    rw [hDual_β, Real.cos_add]
    have hcb_gt : 1 < Real.cosh b := by rw [hcb]; exact hwu_gt
    have hmulGt : Real.sin γ * Real.sin α * 1 < Real.sin γ * Real.sin α * Real.cosh b :=
      mul_lt_mul_of_pos_left hcb_gt (mul_pos hsinγ hsinα)
    linarith
  have hlt_pi : α + β + γ < Real.pi := by
    by_contra hge
    push Not at hge
    set S := (α + β + γ) / 2
    have hS_lo : Real.pi / 2 ≤ S := by simp only [S]; linarith
    have hS_hi : S < 3 * Real.pi / 2 := by
      simp only [S]; linarith [hαp.2.2.2, hβp.2.2.2, hγp.2.2.2]
    have hcosS_le : Real.cos S ≤ 0 := by
      have hsub : -Real.pi / 2 ≤ S - Real.pi ∧ S - Real.pi ≤ Real.pi / 2 := by
        constructor <;> linarith
      have hpos : 0 ≤ Real.cos (S - Real.pi) := Real.cos_nonneg_of_mem_Icc hsub
      rw [Real.cos_sub_pi] at hpos
      linarith
    have hprod_α : Real.cos α + Real.cos (β + γ) =
        2 * Real.cos S * Real.cos ((α - β - γ) / 2) := by
      rw [Real.cos_add_cos]
      congr 2 <;> simp only [S] <;> ring
    have hprod_β : Real.cos β + Real.cos (γ + α) =
        2 * Real.cos S * Real.cos ((β - γ - α) / 2) := by
      rw [Real.cos_add_cos]
      congr 2 <;> simp only [S] <;> ring
    have hcosS_neg : Real.cos S < 0 := by
      rcases lt_or_eq_of_le hcosS_le with hlt | heq
      · exact hlt
      · rw [hprod_α, heq] at hSumPos_α; linarith
    have hcos1_neg : Real.cos ((α - β - γ) / 2) < 0 := by
      by_contra hnn
      push Not at hnn
      have hle0 : 2 * Real.cos S * Real.cos ((α - β - γ) / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn
      linarith
    have hcos2_neg : Real.cos ((β - γ - α) / 2) < 0 := by
      by_contra hnn
      push Not at hnn
      have hle0 : 2 * Real.cos S * Real.cos ((β - γ - α) / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn
      linarith
    have hbound1 : (α - β - γ) / 2 < -Real.pi / 2 := by
      by_contra h1
      push Not at h1
      have h1_hi : (α - β - γ) / 2 ≤ Real.pi / 2 := by
        linarith [hαp.2.2.2, hβp.2.2.1, hγp.2.2.1]
      have hnn := Real.cos_nonneg_of_mem_Icc ⟨h1, h1_hi⟩
      linarith
    have hbound2 : (β - γ - α) / 2 < -Real.pi / 2 := by
      by_contra h2
      push Not at h2
      have h2_hi : (β - γ - α) / 2 ≤ Real.pi / 2 := by
        linarith [hβp.2.2.2, hγp.2.2.1, hαp.2.2.1]
      have hnn := Real.cos_nonneg_of_mem_Icc ⟨h2, h2_hi⟩
      linarith
    have hγlt : γ < Real.pi := hγp.2.2.2
    linarith [hγlt]
  linarith

/-! ### Part B: 3D Spherical and Hyperbolic Gram-Matrix Schläfli Exactness -/

private lemma gramMat4_isSymm (θ : Edge4 → ℝ) : (gramMat4 θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gramMat4, Matrix.of_apply]
  by_cases hij : i < j
  · have hji : ¬ j < i := not_lt.mpr hij.le
    simp [hij, hji]
  · by_cases hji : j < i
    · simp [hij, hji]
    · simp [hij, hji]

private lemma gramMat4_inv_isSymm (θ : Edge4 → ℝ) : ((gramMat4 θ)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (gramMat4_isSymm θ).eq]

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue]
  norm_num [Fin.isValue]
  ring

private lemma adjugate_minor_identity_4 (G : Matrix (Fin 4) (Fin 4) ℝ) (hSym : G.IsSymm)
    (e : Edge4) :
    let k := (oppEdge e).1.1
    let l := (oppEdge e).1.2
    let i := e.1.1
    let j := e.1.2
    G.adjugate k k * G.adjugate l l - G.adjugate k l * G.adjugate k l =
      G.det * (G i i * G j j - G i j * G i j) := by
  have hs01 : G 1 0 = G 0 1 := congrFun (congrFun hSym.eq 0) 1
  have hs02 : G 2 0 = G 0 2 := congrFun (congrFun hSym.eq 0) 2
  have hs03 : G 3 0 = G 0 3 := congrFun (congrFun hSym.eq 0) 3
  have hs12 : G 2 1 = G 1 2 := congrFun (congrFun hSym.eq 1) 2
  have hs13 : G 3 1 = G 1 3 := congrFun (congrFun hSym.eq 1) 3
  have hs23 : G 3 2 = G 2 3 := congrFun (congrFun hSym.eq 2) 3
  rcases e with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | (exfalso; exact (by decide : ¬ _ < _) hij)
    | (simp only [oppEdge, Matrix.adjugate_apply, det_fin_four, Matrix.updateRow_apply,
        Pi.single_apply, Fin.isValue]
       norm_num [Fin.isValue]
       rw [hs01, hs02, hs03, hs12, hs13, hs23]
       ring)

private lemma inv_minor_identity_gramMat4 (θ : Edge4 → ℝ) (hdet : (gramMat4 θ).det ≠ 0) (e : Edge4) :
    let G := gramMat4 θ
    let H := G⁻¹
    let k := (oppEdge e).1.1
    let l := (oppEdge e).1.2
    H k k * H l l - H k l * H k l = G.det⁻¹ * Real.sin (θ e) ^ 2 := by
  intro G H k l
  have hHdef : ∀ a b : Fin 4, H a b = G.det⁻¹ * G.adjugate a b := by
    intro a b
    simp [H, Matrix.inv_def, Ring.inverse_eq_inv']
  have hAdj := adjugate_minor_identity_4 G (gramMat4_isSymm θ) e
  have hGii : G e.1.1 e.1.1 = 1 := by simp [G, gramMat4]
  have hGjj : G e.1.2 e.1.2 = 1 := by simp [G, gramMat4]
  have hGij : G e.1.1 e.1.2 = -Real.cos (θ e) := by
    simp [G, gramMat4, e.2]
  have hMinor : G e.1.1 e.1.1 * G e.1.2 e.1.2 - G e.1.1 e.1.2 * G e.1.1 e.1.2 =
      Real.sin (θ e) ^ 2 := by
    rw [hGii, hGjj, hGij]
    linarith [Real.sin_sq_add_cos_sq (θ e)]
  rw [hHdef k k, hHdef l l, hHdef k l]
  have hfact :
      (G.det⁻¹ * G.adjugate k k) * (G.det⁻¹ * G.adjugate l l) -
        (G.det⁻¹ * G.adjugate k l) * (G.det⁻¹ * G.adjugate k l) =
      G.det⁻¹ * G.det⁻¹ * (G.adjugate k k * G.adjugate l l - G.adjugate k l * G.adjugate k l) := by
    ring
  rw [hfact, hAdj, hMinor]
  have hdet' : G.det ≠ 0 := hdet
  field_simp [hdet']

private lemma gramMat4_entry_hasDerivAt {γ : ℝ → Edge4 → ℝ} {γ' : Edge4 → ℝ} {t₀ : ℝ}
    (hγ : ∀ e : Edge4, HasDerivAt (fun t => γ t e) (γ' e) t₀) (r s : Fin 4) :
    HasDerivAt (fun t => gramMat4 (γ t) r s)
      (if hrs : r < s then Real.sin (γ t₀ ⟨(r, s), hrs⟩) * γ' ⟨(r, s), hrs⟩
       else if hsr : s < r then Real.sin (γ t₀ ⟨(s, r), hsr⟩) * γ' ⟨(s, r), hsr⟩
       else 0) t₀ := by
  simp only [gramMat4, Matrix.of_apply]
  split_ifs with hrs hsr
  · exact ((hγ ⟨(r, s), hrs⟩).cos.neg).congr_deriv (by ring)
  · exact ((hγ ⟨(s, r), hsr⟩).cos.neg).congr_deriv (by ring)
  · exact hasDerivAt_const t₀ 1

private lemma matrix_inv_hasDerivAt_exact {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {A' : Matrix (Fin 4) (Fin 4) ℝ} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t₀)
    (hdet : (A t₀).det ≠ 0) (r s : Fin 4) :
    HasDerivAt (fun t => (A t)⁻¹ r s) (-((A t₀)⁻¹ * A' * (A t₀)⁻¹) r s) t₀ := by
  -- Use `A(t)⁻¹` existence of derivative from `adjugate / det`, then differentiate `A * A⁻¹ = 1`
  have hDet : HasDerivAt (fun t => (A t).det)
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ k : Fin 4, (∏ i ∈ Finset.univ.erase k, A t₀ (σ i) i) * A' (σ k) k) t₀ := by
    have hEq : (fun t => (A t).det) =
        fun t => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin 4, A t (σ i) i := by
      funext t; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    refine HasDerivAt.fun_sum fun σ _ => ?_
    exact (HasDerivAt.fun_finsetProd fun i _ => hA (σ i) i).const_mul _
  have hInvEx : ∀ a b : Fin 4, ∃ d : ℝ, HasDerivAt (fun t => (A t)⁻¹ a b) d t₀ := by
    intro a b
    have hAdjEx : ∃ da : ℝ, HasDerivAt (fun t => (A t).adjugate a b) da t₀ := by
      let B : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t => (A t).updateRow b (Pi.single a 1)
      let B' : Matrix (Fin 4) (Fin 4) ℝ := A'.updateRow b 0
      have hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) t₀ := by
        intro i j
        by_cases hib : i = b
        · subst hib; simp only [B, B', Matrix.updateRow_self, Pi.zero_apply]
          exact hasDerivAt_const t₀ _
        · simp only [B, B', Matrix.updateRow_ne hib]; exact hA i j
      have hBEq : (fun t => (A t).adjugate a b) = fun t => (B t).det := by
        funext t; rw [Matrix.adjugate_apply]
      have hBDet : (fun t => (B t).det) =
          fun t => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin 4, B t (σ i) i := by
        funext t; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hBEq, hBDet]
      refine ⟨_, HasDerivAt.fun_sum fun σ _ =>
        (HasDerivAt.fun_finsetProd fun i _ => hB (σ i) i).const_mul _⟩
    obtain ⟨da, hda⟩ := hAdjEx
    have hEq : (fun t => (A t)⁻¹ a b) = fun t => ((A t).det)⁻¹ * (A t).adjugate a b := by
      funext t; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hEq]
    exact ⟨_, (hDet.fun_inv hdet).fun_mul hda⟩
  choose D hD using hInvEx
  -- Near `t₀`, `det (A t) ≠ 0`, so `A t * (A t)⁻¹ = 1`.
  have hDetCont : ContinuousAt (fun t => (A t).det) t₀ := hDet.continuousAt
  have hDetEv : ∀ᶠ t in 𝓝 t₀, (A t).det ≠ 0 :=
    hDetCont.eventually_ne hdet
  have hProdEq : ∀ i j : Fin 4,
      (fun t => ∑ k : Fin 4, A t i k * (A t)⁻¹ k j) =ᶠ[𝓝 t₀] fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
    intro i j
    filter_upwards [hDetEv] with t ht
    have hMul : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv (A t) (isUnit_iff_ne_zero.mpr ht)
    simpa [Matrix.mul_apply] using congrFun (congrFun hMul i) j
  have hDerivZero : ∀ i j : Fin 4,
      ∑ k : Fin 4, (A' i k * (A t₀)⁻¹ k j + A t₀ i k * D k j) = 0 := by
    intro i j
    have hLHS : HasDerivAt (fun t => ∑ k : Fin 4, A t i k * (A t)⁻¹ k j)
        (∑ k : Fin 4, (A' i k * (A t₀)⁻¹ k j + A t₀ i k * D k j)) t₀ := by
      simpa [add_comm, mul_comm] using HasDerivAt.fun_sum fun k _ => (hA i k).fun_mul (hD k j)
    have hRHS : HasDerivAt (fun t => ∑ k : Fin 4, A t i k * (A t)⁻¹ k j) 0 t₀ :=
      (hasDerivAt_const t₀ ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j)).congr_of_eventuallyEq (hProdEq i j)
    exact hLHS.unique hRHS
  have hMatEq : A' * (A t₀)⁻¹ + A t₀ * Matrix.of D = 0 := by
    ext i j
    have h := hDerivZero i j
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using h
  have hDval : Matrix.of D = -((A t₀)⁻¹ * A' * (A t₀)⁻¹) := by
    have hL : (A t₀)⁻¹ * A t₀ = 1 := Matrix.nonsing_inv_mul (A t₀) (isUnit_iff_ne_zero.mpr hdet)
    have h1 : A t₀ * Matrix.of D = -(A' * (A t₀)⁻¹) := eq_neg_of_add_eq_zero_right hMatEq
    calc
      Matrix.of D = ((A t₀)⁻¹ * A t₀) * Matrix.of D := by rw [hL, Matrix.one_mul]
      _ = (A t₀)⁻¹ * (A t₀ * Matrix.of D) := by rw [Matrix.mul_assoc]
      _ = (A t₀)⁻¹ * (-(A' * (A t₀)⁻¹)) := by rw [h1]
      _ = -((A t₀)⁻¹ * A' * (A t₀)⁻¹) := by simp [Matrix.mul_neg, Matrix.mul_assoc]
  have hDrs : D r s = -((A t₀)⁻¹ * A' * (A t₀)⁻¹) r s := by
    simpa using congrFun (congrFun hDval r) s
  rw [← hDrs]
  exact hD r s

private lemma gramMat4_inv_deriv_sum {γ : ℝ → Edge4 → ℝ} {γ' : Edge4 → ℝ} {t₀ : ℝ}
    (hγ : ∀ e : Edge4, HasDerivAt (fun t => γ t e) (γ' e) t₀)
    (hdet : (gramMat4 (γ t₀)).det ≠ 0) (r s : Fin 4) :
    let H := (gramMat4 (γ t₀))⁻¹
    HasDerivAt (fun t => (gramMat4 (γ t))⁻¹ r s)
      (-(∑ e : Edge4, Real.sin (γ t₀ e) * γ' e * (H r e.1.1 * H e.1.2 s + H r e.1.2 * H e.1.1 s))) t₀ := by
  intro H
  let G' : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b =>
    if hab : a < b then Real.sin (γ t₀ ⟨(a, b), hab⟩) * γ' ⟨(a, b), hab⟩
    else if hba : b < a then Real.sin (γ t₀ ⟨(b, a), hba⟩) * γ' ⟨(b, a), hba⟩
    else 0
  have hDer := matrix_inv_hasDerivAt_exact (A := fun t => gramMat4 (γ t)) (A' := G')
    (fun a b => gramMat4_entry_hasDerivAt hγ a b) hdet r s
  refine hDer.congr_deriv ?_
  congr 1
  -- Expand `(H * G' * H) r s` explicitly over the 6 unordered pairs in `Edge4`
  have hSum6 :
      (∑ e : Edge4, Real.sin (γ t₀ e) * γ' e * (H r e.1.1 * H e.1.2 s + H r e.1.2 * H e.1.1 s)) =
      Real.sin (γ t₀ ⟨(0, 1), by decide⟩) * γ' ⟨(0, 1), by decide⟩ * (H r 0 * H 1 s + H r 1 * H 0 s) +
      Real.sin (γ t₀ ⟨(0, 2), by decide⟩) * γ' ⟨(0, 2), by decide⟩ * (H r 0 * H 2 s + H r 2 * H 0 s) +
      Real.sin (γ t₀ ⟨(0, 3), by decide⟩) * γ' ⟨(0, 3), by decide⟩ * (H r 0 * H 3 s + H r 3 * H 0 s) +
      Real.sin (γ t₀ ⟨(1, 2), by decide⟩) * γ' ⟨(1, 2), by decide⟩ * (H r 1 * H 2 s + H r 2 * H 1 s) +
      Real.sin (γ t₀ ⟨(1, 3), by decide⟩) * γ' ⟨(1, 3), by decide⟩ * (H r 1 * H 3 s + H r 3 * H 1 s) +
      Real.sin (γ t₀ ⟨(2, 3), by decide⟩) * γ' ⟨(2, 3), by decide⟩ * (H r 2 * H 3 s + H r 3 * H 2 s) := by
    have huniv : (Finset.univ : Finset Edge4) =
        {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
         ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by
      ext ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; exact (by decide : ¬ _ < _) hab) | simp
    rw [huniv]
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  rw [hSum6]
  simp only [H, G', Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four]
  norm_num [Fin.isValue]
  ring

private lemma nonEucEdgeLen_hasDerivAt {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    {γ : ℝ → Edge4 → ℝ} {γ' : Edge4 → ℝ} {t₀ : ℝ}
    (hγ : ∀ e : Edge4, HasDerivAt (fun t => γ t e) (γ' e) t₀)
    (hVal : IsValidNonEucGram κ (γ t₀)) (e₁ : Edge4) :
    HasDerivAt (fun t => nonEucEdgeLen κ (γ t) e₁)
      (∑ e₂ : Edge4, partialNonEucEdgeLen κ (γ t₀) e₁ e₂ * γ' e₂) t₀ := by
  let θ := γ t₀
  let G := gramMat4 θ
  let H := G⁻¹
  let k := (oppEdge e₁).1.1
  let l := (oppEdge e₁).1.2
  have hθ_e1 := hVal.1 e₁
  have hsin_e1 : 0 < Real.sin (θ e₁) := Real.sin_pos_of_pos_of_lt_pi hθ_e1.1 hθ_e1.2
  have hκD : 0 < κ * G.det := hVal.2.1
  have hdet_ne : G.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hκD; exact lt_irrefl 0 hκD
  have hHk_pos : 0 < κ * H k k := hVal.2.2.1 k
  have hHl_pos : 0 < κ * H l l := hVal.2.2.1 l
  have hκsq : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hPpos : 0 < H k k * H l l := by
    have : (κ * H k k) * (κ * H l l) = H k k * H l l := by linear_combination H k k * H l l * hκsq
    rw [← this]
    exact mul_pos hHk_pos hHl_pos
  have hMinor : H k k * H l l - H k l * H k l = G.det⁻¹ * Real.sin (θ e₁) ^ 2 :=
    inv_minor_identity_gramMat4 θ hdet_ne e₁
  have hdkk := gramMat4_inv_deriv_sum hγ hdet_ne k k
  have hdll := gramMat4_inv_deriv_sum hγ hdet_ne l l
  have hdkl := gramMat4_inv_deriv_sum hγ hdet_ne k l
  let dkk := -(∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * (H k e₂.1.1 * H e₂.1.2 k + H k e₂.1.2 * H e₂.1.1 k))
  let dll := -(∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * (H l e₂.1.1 * H e₂.1.2 l + H l e₂.1.2 * H e₂.1.1 l))
  let dkl := -(∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * (H k e₂.1.1 * H e₂.1.2 l + H k e₂.1.2 * H e₂.1.1 l))
  have hPderiv : HasDerivAt (fun t => (gramMat4 (γ t))⁻¹ k k * (gramMat4 (γ t))⁻¹ l l)
      (dkk * H l l + H k k * dll) t₀ := hdkk.mul hdll
  have hSqrtDeriv : HasDerivAt (fun t => Real.sqrt ((gramMat4 (γ t))⁻¹ k k * (gramMat4 (γ t))⁻¹ l l))
      ((dkk * H l l + H k k * dll) / (2 * Real.sqrt (H k k * H l l))) t₀ :=
    hPderiv.sqrt (ne_of_gt hPpos)
  have hSqrtPos : 0 < Real.sqrt (H k k * H l l) := Real.sqrt_pos.mpr hPpos
  have hUderiv : HasDerivAt
      (fun t => (gramMat4 (γ t))⁻¹ k l / Real.sqrt ((gramMat4 (γ t))⁻¹ k k * (gramMat4 (γ t))⁻¹ l l))
      ((dkl * Real.sqrt (H k k * H l l) -
          H k l * ((dkk * H l l + H k k * dll) / (2 * Real.sqrt (H k k * H l l)))) /
        (Real.sqrt (H k k * H l l)) ^ 2) t₀ :=
    hdkl.div hSqrtDeriv (ne_of_gt hSqrtPos)
  let u₀ := H k l / Real.sqrt (H k k * H l l)
  have hHsym : ∀ a b : Fin 4, H a b = H b a := fun a b => by
    have h := congrFun (congrFun (gramMat4_inv_isSymm θ).eq b) a
    simpa [H, G, Matrix.transpose_apply] using h
  have hUderiv_val :
      (dkl * Real.sqrt (H k k * H l l) -
          H k l * ((dkk * H l l + H k k * dll) / (2 * Real.sqrt (H k k * H l l)))) /
        (Real.sqrt (H k k * H l l)) ^ 2 =
      -(∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * gramCofactorBracket H k l e₂.1.1 e₂.1.2) /
        (H k k * H l l * Real.sqrt (H k k * H l l)) := by
    have hsq : Real.sqrt (H k k * H l l) ^ 2 = H k k * H l l := Real.sq_sqrt hPpos.le
    have hneS : Real.sqrt (H k k * H l l) ≠ 0 := ne_of_gt hSqrtPos
    have hNum :
        2 * (H k k * H l l) * dkl - H k l * (dkk * H l l + H k k * dll) =
        -(2 * ∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * gramCofactorBracket H k l e₂.1.1 e₂.1.2) := by
      have h1 : 2 * (H k k * H l l) * dkl =
          ∑ e₂ : Edge4, -(2 * (H k k * H l l) *
            (Real.sin (θ e₂) * γ' e₂ * (H k e₂.1.1 * H e₂.1.2 l + H k e₂.1.2 * H e₂.1.1 l))) := by
        simp only [dkl, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
      have h2 : -(H k l * (dkk * H l l)) =
          ∑ e₂ : Edge4, H k l * H l l *
            (Real.sin (θ e₂) * γ' e₂ * (H k e₂.1.1 * H e₂.1.2 k + H k e₂.1.2 * H e₂.1.1 k)) := by
        simp only [dkk, neg_mul, mul_neg, neg_neg, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ => by ring
      have h3 : -(H k l * (H k k * dll)) =
          ∑ e₂ : Edge4, H k l * H k k *
            (Real.sin (θ e₂) * γ' e₂ * (H l e₂.1.1 * H e₂.1.2 l + H l e₂.1.2 * H e₂.1.1 l)) := by
        simp only [dll, mul_neg, neg_neg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ => by ring
      have h4 : -(2 * ∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * gramCofactorBracket H k l e₂.1.1 e₂.1.2) =
          ∑ e₂ : Edge4, -(2 * (Real.sin (θ e₂) * γ' e₂ * gramCofactorBracket H k l e₂.1.1 e₂.1.2)) := by
        simp only [Finset.mul_sum, Finset.sum_neg_distrib]
      have hsplit : 2 * (H k k * H l l) * dkl - H k l * (dkk * H l l + H k k * dll) =
          2 * (H k k * H l l) * dkl + -(H k l * (dkk * H l l)) + -(H k l * (H k k * dll)) := by ring
      rw [hsplit, h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      unfold gramCofactorBracket
      rw [hHsym e₂.1.2 k, hHsym e₂.1.1 k, hHsym e₂.1.2 l, hHsym e₂.1.1 l]
      ring
    have hHkk_ne : H k k ≠ 0 := by intro h0; rw [h0, mul_zero] at hHk_pos; exact lt_irrefl 0 hHk_pos
    have hHll_ne : H l l ≠ 0 := by intro h0; rw [h0, mul_zero] at hHl_pos; exact lt_irrefl 0 hHl_pos
    have hLHS :
        (dkl * Real.sqrt (H k k * H l l) -
            H k l * ((dkk * H l l + H k k * dll) / (2 * Real.sqrt (H k k * H l l)))) /
          (Real.sqrt (H k k * H l l)) ^ 2 =
        (2 * (H k k * H l l) * dkl - H k l * (dkk * H l l + H k k * dll)) /
          (2 * (H k k * H l l) * Real.sqrt (H k k * H l l)) := by
      rw [hsq]
      field_simp [hneS, hHkk_ne, hHll_ne]
      rw [hsq]
      ring
    rw [hLHS, hNum]
    field_simp [hneS, hHkk_ne, hHll_ne]
  have hUderiv' : HasDerivAt
      (fun t => (gramMat4 (γ t))⁻¹ k l / Real.sqrt ((gramMat4 (γ t))⁻¹ k k * (gramMat4 (γ t))⁻¹ l l))
      (-(∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * gramCofactorBracket H k l e₂.1.1 e₂.1.2) /
        (H k k * H l l * Real.sqrt (H k k * H l l))) t₀ :=
    hUderiv.congr_deriv hUderiv_val
  have hSinRel : κ * (1 - u₀ ^ 2) =
      (Real.sin (θ e₁) / Real.sqrt (κ * G.det * (H k k * H l l))) ^ 2 := by
    have hHkk_ne : H k k ≠ 0 := by intro h0; rw [h0, mul_zero] at hHk_pos; exact lt_irrefl 0 hHk_pos
    have hHll_ne : H l l ≠ 0 := by intro h0; rw [h0, mul_zero] at hHl_pos; exact lt_irrefl 0 hHl_pos
    have hsq1 : Real.sqrt (H k k * H l l) ^ 2 = H k k * H l l := Real.sq_sqrt hPpos.le
    have hsq2 : Real.sqrt (κ * G.det * (H k k * H l l)) ^ 2 = κ * G.det * (H k k * H l l) :=
      Real.sq_sqrt (mul_pos hκD hPpos).le
    have h1 : 1 - u₀ ^ 2 = (H k k * H l l - H k l * H k l) / (H k k * H l l) := by
      change 1 - (H k l / Real.sqrt (H k k * H l l)) ^ 2 = _
      rw [div_pow, hsq1]
      field_simp [hHkk_ne, hHll_ne]
    rw [h1, hMinor, div_pow, hsq2]
    rcases hκ with rfl | rfl <;> field_simp [hHkk_ne, hHll_ne, hdet_ne]
  have hDenPos : 0 < Real.sqrt (κ * G.det * (H k k * H l l)) :=
    Real.sqrt_pos.mpr (mul_pos hκD hPpos)
  have hRad : Real.sqrt (κ * (1 - u₀ ^ 2)) =
      Real.sin (θ e₁) / Real.sqrt (κ * G.det * (H k k * H l l)) := by
    rw [hSinRel, Real.sqrt_sq (div_pos hsin_e1 hDenPos).le]
  have hSplitSqrt : Real.sqrt (κ * G.det * (H k k * H l l)) =
      Real.sqrt (κ * G.det) * Real.sqrt (H k k * H l l) :=
    Real.sqrt_mul hκD.le _
  rcases hκ with rfl | rfl
  · -- Spherical case `κ = 1`
    have hu_lt : u₀ ^ 2 < 1 := by
      have hpos : 0 < 1 - u₀ ^ 2 := by
        have h := show 0 < (1 : ℝ) * (1 - u₀ ^ 2) by
          rw [hSinRel]; exact sq_pos_of_pos (div_pos hsin_e1 hDenPos)
        linarith
      linarith
    have hu_ne1 : u₀ ≠ 1 := fun h => by rw [h] at hu_lt; norm_num at hu_lt
    have hu_ne_neg1 : u₀ ≠ -1 := fun h => by rw [h] at hu_lt; norm_num at hu_lt
    have hArc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - u₀ ^ 2))) u₀ :=
      Real.hasDerivAt_arccos hu_ne_neg1 hu_ne1
    have hComp := hArc.comp t₀ hUderiv'
    have hEqFn : (fun t => nonEucEdgeLen 1 (γ t) e₁) =
        fun t => Real.arccos ((gramMat4 (γ t))⁻¹ k l /
          Real.sqrt ((gramMat4 (γ t))⁻¹ k k * (gramMat4 (γ t))⁻¹ l l)) := by
      funext t; simp [nonEucEdgeLen, k, l]
    rw [hEqFn]
    refine hComp.congr_deriv ?_
    have hRad1 : Real.sqrt (1 - u₀ ^ 2) =
        Real.sin (θ e₁) / (Real.sqrt (1 * G.det) * Real.sqrt (H k k * H l l)) := by
      rw [← hSplitSqrt, ← hRad, one_mul]
    rw [hRad1]
    have hneS : Real.sin (θ e₁) ≠ 0 := ne_of_gt hsin_e1
    have hneP : H k k * H l l ≠ 0 := ne_of_gt hPpos
    have hneSqP : Real.sqrt (H k k * H l l) ≠ 0 := ne_of_gt hSqrtPos
    have hneSqD : Real.sqrt (1 * G.det) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hκD)
    have hRHS :
        (∑ e₂ : Edge4, partialNonEucEdgeLen 1 θ e₁ e₂ * γ' e₂) =
        (Real.sqrt (1 * G.det) / (Real.sin (θ e₁) * (H k k * H l l))) *
          ∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * gramCofactorBracket H k l e₂.1.1 e₂.1.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      change Real.sqrt (1 * G.det) * (Real.sin (θ e₂) / Real.sin (θ e₁)) *
          (gramCofactorBracket H k l e₂.1.1 e₂.1.2 / (H k k * H l l)) * γ' e₂ = _
      field_simp [hneS, hneP]
    change -(1 / (Real.sin (θ e₁) / (Real.sqrt (1 * G.det) * Real.sqrt (H k k * H l l)))) *
        (-(∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * gramCofactorBracket H k l e₂.1.1 e₂.1.2) /
          (H k k * H l l * Real.sqrt (H k k * H l l))) =
      ∑ e₂ : Edge4, partialNonEucEdgeLen 1 θ e₁ e₂ * γ' e₂
    rw [hRHS]
    field_simp [hneS, hneP, hneSqP, hneSqD]
  · -- Hyperbolic case `κ = -1`
    have hHkl_neg : H k l < 0 := hVal.2.2.2 rfl e₁
    have hu_neg : u₀ < 0 := div_neg_of_neg_of_pos hHkl_neg hSqrtPos
    have hu_gt : 1 < (-u₀) ^ 2 := by
      have hpos : 0 < u₀ ^ 2 - 1 := by
        have h := show 0 < (-1 : ℝ) * (1 - u₀ ^ 2) by
          rw [hSinRel]; exact sq_pos_of_pos (div_pos hsin_e1 hDenPos)
        linarith
      nlinarith
    have hneg_u_gt : 1 < -u₀ := by nlinarith
    have hArc : HasDerivAt realArccosh (1 / Real.sqrt ((-u₀) ^ 2 - 1)) (-u₀) :=
      realArccosh_hasDerivAt hneg_u_gt
    have hNegU : HasDerivAt
        (fun t => -((gramMat4 (γ t))⁻¹ k l /
          Real.sqrt ((gramMat4 (γ t))⁻¹ k k * (gramMat4 (γ t))⁻¹ l l)))
        (-(-(∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * gramCofactorBracket H k l e₂.1.1 e₂.1.2) /
          (H k k * H l l * Real.sqrt (H k k * H l l)))) t₀ := hUderiv'.neg
    have hComp := hArc.comp t₀ hNegU
    have hEqFn : (fun t => nonEucEdgeLen (-1) (γ t) e₁) =
        fun t => realArccosh (-((gramMat4 (γ t))⁻¹ k l /
          Real.sqrt ((gramMat4 (γ t))⁻¹ k k * (gramMat4 (γ t))⁻¹ l l))) := by
      funext t
      have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      simp [nonEucEdgeLen, hne1, k, l, neg_div]
    rw [hEqFn]
    refine hComp.congr_deriv ?_
    have hRadNeg : Real.sqrt ((-u₀) ^ 2 - 1) =
        Real.sin (θ e₁) / (Real.sqrt ((-1 : ℝ) * G.det) * Real.sqrt (H k k * H l l)) := by
      have hEq : (-u₀) ^ 2 - 1 = (-1 : ℝ) * (1 - u₀ ^ 2) := by ring
      rw [hEq, hRad, hSplitSqrt]
    rw [hRadNeg]
    have hneS : Real.sin (θ e₁) ≠ 0 := ne_of_gt hsin_e1
    have hneP : H k k * H l l ≠ 0 := ne_of_gt hPpos
    have hneSqP : Real.sqrt (H k k * H l l) ≠ 0 := ne_of_gt hSqrtPos
    have hneSqD : Real.sqrt ((-1 : ℝ) * G.det) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hκD)
    have hRHS :
        (∑ e₂ : Edge4, partialNonEucEdgeLen (-1) θ e₁ e₂ * γ' e₂) =
        (Real.sqrt ((-1 : ℝ) * G.det) / (Real.sin (θ e₁) * (H k k * H l l))) *
          ∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * gramCofactorBracket H k l e₂.1.1 e₂.1.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      change Real.sqrt ((-1 : ℝ) * G.det) * (Real.sin (θ e₂) / Real.sin (θ e₁)) *
          (gramCofactorBracket H k l e₂.1.1 e₂.1.2 / (H k k * H l l)) * γ' e₂ = _
      field_simp [hneS, hneP]
    change 1 / (Real.sin (θ e₁) / (Real.sqrt ((-1 : ℝ) * G.det) * Real.sqrt (H k k * H l l))) *
        -(-(∑ e₂ : Edge4, Real.sin (θ e₂) * γ' e₂ * gramCofactorBracket H k l e₂.1.1 e₂.1.2) /
          (H k k * H l l * Real.sqrt (H k k * H l l))) =
      ∑ e₂ : Edge4, partialNonEucEdgeLen (-1) θ e₁ e₂ * γ' e₂
    rw [hRHS]
    field_simp [hneS, hneP, hneSqP, hneSqD]

private lemma partialNonEucEdgeLen_symm {κ : ℝ}
    {θ : Edge4 → ℝ} (hVal : IsValidNonEucGram κ θ) (e₁ e₂ : Edge4) :
    partialNonEucEdgeLen κ θ e₁ e₂ = partialNonEucEdgeLen κ θ e₂ e₁ := by
  by_cases heq : e₁ = e₂
  · subst heq; rfl
  let G := gramMat4 θ
  let H := G⁻¹
  have hκD : 0 < κ * G.det := hVal.2.1
  have hdet_ne : G.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hκD; exact lt_irrefl 0 hκD
  have hsin : ∀ e : Edge4, Real.sin (θ e) ≠ 0 := fun e =>
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (hVal.1 e).1 (hVal.1 e).2)
  have hHkk_ne : ∀ r : Fin 4, H r r ≠ 0 := fun r => by
    intro h0; have := hVal.2.2.1 r
    change 0 < κ * H r r at this
    rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hHsym : ∀ a b : Fin 4, H a b = H b a := fun a b => by
    have h := congrFun (congrFun (gramMat4_inv_isSymm θ).eq b) a
    simpa [H, G, Matrix.transpose_apply] using h
  have hMin : ∀ e : Edge4,
      H (oppEdge e).1.1 (oppEdge e).1.1 * H (oppEdge e).1.2 (oppEdge e).1.2 -
        H (oppEdge e).1.1 (oppEdge e).1.2 * H (oppEdge e).1.1 (oppEdge e).1.2 =
      G.det⁻¹ * Real.sin (θ e) ^ 2 := fun e =>
    inv_minor_identity_gramMat4 θ hdet_ne e
  have hDisj : ∀ (f₁ f₂ : Edge4), oppEdge f₁ = f₂ →
      partialNonEucEdgeLen κ θ f₁ f₂ =
        Real.sqrt (κ * G.det) * Real.sin (θ f₁) * Real.sin (θ f₂) * G.det⁻¹ := by
    intro f₁ f₂ hopp
    have hM := hMin f₁
    rw [hopp] at hM
    let p := f₂.1.1
    let q := f₂.1.2
    have hsym_qp : H q p = H p q := hHsym q p
    have hbr : gramCofactorBracket H p q p q =
        H p p * H q q * (H p p * H q q - H p q * H p q) := by
      unfold gramCofactorBracket; rw [hsym_qp]; ring
    change Real.sqrt (κ * G.det) * (Real.sin (θ f₂) / Real.sin (θ f₁)) *
      (gramCofactorBracket H (oppEdge f₁).1.1 (oppEdge f₁).1.2 p q /
        (H (oppEdge f₁).1.1 (oppEdge f₁).1.1 * H (oppEdge f₁).1.2 (oppEdge f₁).1.2)) = _
    rw [hopp]
    change Real.sqrt (κ * G.det) * (Real.sin (θ f₂) / Real.sin (θ f₁)) *
      (gramCofactorBracket H p q p q / (H p p * H q q)) = _
    rw [hbr, hM]
    have hne1 : Real.sin (θ f₁) ≠ 0 := hsin f₁
    field_simp [hne1, hHkk_ne p, hHkk_ne q, hdet_ne]
  have hAdj : ∀ (f₁ f₂ : Edge4) (a c d : Fin 4),
      ((oppEdge f₁).1.1 = c ∧ (oppEdge f₁).1.2 = d ∨
       (oppEdge f₁).1.1 = d ∧ (oppEdge f₁).1.2 = c) →
      (f₂.1.1 = a ∧ f₂.1.2 = c ∨ f₂.1.1 = c ∧ f₂.1.2 = a) →
      partialNonEucEdgeLen κ θ f₁ f₂ =
        Real.sqrt (κ * G.det) * Real.sin (θ f₁) * Real.sin (θ f₂) * G.det⁻¹ * (H a d / H d d) := by
    intro f₁ f₂ a c d hcd hac
    have hM := hMin f₁
    have hMcd : H c c * H d d - H c d * H c d = G.det⁻¹ * Real.sin (θ f₁) ^ 2 := by
      rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hM; exact hM
      · rw [h1, h2, hHsym d c] at hM; linear_combination hM
    have hbr : gramCofactorBracket H (oppEdge f₁).1.1 (oppEdge f₁).1.2 f₂.1.1 f₂.1.2 /
        (H (oppEdge f₁).1.1 (oppEdge f₁).1.1 * H (oppEdge f₁).1.2 (oppEdge f₁).1.2) =
        G.det⁻¹ * Real.sin (θ f₁) ^ 2 * (H a d / H d d) := by
      have hneC : H c c ≠ 0 := hHkk_ne c
      have hneD : H d d ≠ 0 := hHkk_ne d
      rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hac with ⟨h3, h4⟩ | ⟨h3, h4⟩
      all_goals
        rw [h1, h2, h3, h4]
        unfold gramCofactorBracket
        have hs1 := hHsym c a
        have hs2 := hHsym d c
        have hs3 := hHsym d a
        rw [hs1, hs2, hs3]
        have hfac :
            H c c * H d d * (H a c * H c d + H c c * H a d) -
              H c d * H d d * H a c * H c c - H c d * H c c * H a d * H c d =
            H c c * H a d * (H c c * H d d - H c d * H c d) := by ring
        have hfac2 :
            H c c * H d d * (H c c * H a d + H a c * H c d) -
              H c d * H d d * H c c * H a c - H c d * H c c * H c d * H a d =
            H c c * H a d * (H c c * H d d - H c d * H c d) := by ring
        have hfac3 :
            H d d * H c c * (H a d * H c c + H c d * H a c) -
              H c d * H c c * H a d * H c d - H c d * H d d * H a c * H c c =
            H c c * H a d * (H c c * H d d - H c d * H c d) := by ring
        have hfac4 :
            H d d * H c c * (H c d * H a c + H a d * H c c) -
              H c d * H c c * H c d * H a d - H c d * H d d * H c c * H a c =
            H c c * H a d * (H c c * H d d - H c d * H c d) := by ring
        first | rw [hfac, hMcd] | rw [hfac2, hMcd] | rw [hfac3, hMcd] | rw [hfac4, hMcd]
        field_simp [hneC, hneD, hdet_ne]
    change Real.sqrt (κ * G.det) * (Real.sin (θ f₂) / Real.sin (θ f₁)) *
      (gramCofactorBracket H (oppEdge f₁).1.1 (oppEdge f₁).1.2 f₂.1.1 f₂.1.2 /
        (H (oppEdge f₁).1.1 (oppEdge f₁).1.1 * H (oppEdge f₁).1.2 (oppEdge f₁).1.2)) = _
    rw [hbr]
    have hne1 : Real.sin (θ f₁) ≠ 0 := hsin f₁
    have hneD : H d d ≠ 0 := hHkk_ne d
    field_simp [hne1, hneD, hdet_ne]
  have hPair : ∀ (f₁ f₂ : Edge4) (a b c d : Fin 4),
      ((oppEdge f₁).1.1 = c ∧ (oppEdge f₁).1.2 = d ∨
       (oppEdge f₁).1.1 = d ∧ (oppEdge f₁).1.2 = c) →
      (f₂.1.1 = a ∧ f₂.1.2 = c ∨ f₂.1.1 = c ∧ f₂.1.2 = a) →
      ((oppEdge f₂).1.1 = b ∧ (oppEdge f₂).1.2 = d ∨
       (oppEdge f₂).1.1 = d ∧ (oppEdge f₂).1.2 = b) →
      (f₁.1.1 = a ∧ f₁.1.2 = b ∨ f₁.1.1 = b ∧ f₁.1.2 = a) →
      partialNonEucEdgeLen κ θ f₁ f₂ = partialNonEucEdgeLen κ θ f₂ f₁ := by
    intro f₁ f₂ a b c d h1 h2 h3 h4
    rw [hAdj f₁ f₂ a c d h1 h2, hAdj f₂ f₁ a b d h3 h4]
    ring
  have hAdjExists : ∀ f₁ f₂ : Edge4, f₁ ≠ f₂ → oppEdge f₁ ≠ f₂ →
      ∃ a b c d : Fin 4,
        ((oppEdge f₁).1.1 = c ∧ (oppEdge f₁).1.2 = d ∨
         (oppEdge f₁).1.1 = d ∧ (oppEdge f₁).1.2 = c) ∧
        (f₂.1.1 = a ∧ f₂.1.2 = c ∨ f₂.1.1 = c ∧ f₂.1.2 = a) ∧
        ((oppEdge f₂).1.1 = b ∧ (oppEdge f₂).1.2 = d ∨
         (oppEdge f₂).1.1 = d ∧ (oppEdge f₂).1.2 = b) ∧
        (f₁.1.1 = a ∧ f₁.1.2 = b ∨ f₁.1.1 = b ∧ f₁.1.2 = a) := by
    decide
  by_cases hopp : oppEdge e₁ = e₂
  · have hopp2 : oppEdge e₂ = e₁ := by
      have hInv : ∀ e : Edge4, oppEdge (oppEdge e) = e := by decide
      rw [← hopp, hInv]
    rw [hDisj e₁ e₂ hopp, hDisj e₂ e₁ hopp2]
    ring
  · obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := hAdjExists e₁ e₂ heq hopp
    exact hPair e₁ e₂ a b c d h1 h2 h3 h4

private lemma continuousOn_gramMat4_inv_entry {X : Type*} [TopologicalSpace X] {S : Set X}
    {φ : X → Edge4 → ℝ} (hφ : ∀ e : Edge4, ContinuousOn (fun x => φ x e) S)
    (hdet : ∀ x ∈ S, (gramMat4 (φ x)).det ≠ 0) (r s : Fin 4) :
    ContinuousOn (fun x => (gramMat4 (φ x))⁻¹ r s) S := by
  have hG : ∀ a b : Fin 4, ContinuousOn (fun x => gramMat4 (φ x) a b) S := by
    intro a b
    simp only [gramMat4, Matrix.of_apply]
    split_ifs with hab hba
    · exact (Real.continuous_cos.comp_continuousOn (hφ ⟨(a, b), hab⟩)).neg
    · exact (Real.continuous_cos.comp_continuousOn (hφ ⟨(b, a), hba⟩)).neg
    · exact continuousOn_const
  have hDetCont : ContinuousOn (fun x => (gramMat4 (φ x)).det) S := by
    have hEq : (fun x => (gramMat4 (φ x)).det) =
        fun x => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin 4, gramMat4 (φ x) (σ i) i := by
      funext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hG (σ i) i)
  have hAdjCont : ContinuousOn (fun x => (gramMat4 (φ x)).adjugate r s) S := by
    have hEq : (fun x => (gramMat4 (φ x)).adjugate r s) =
        fun x => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin 4, ((gramMat4 (φ x)).updateRow s (Pi.single r 1)) (σ i) i := by
      funext x; simp [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    refine continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => ?_)
    by_cases his : σ i = s
    · simp only [his, Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne his]; exact hG (σ i) i
  have hInvEq : (fun x => (gramMat4 (φ x))⁻¹ r s) =
      fun x => ((gramMat4 (φ x)).det)⁻¹ * (gramMat4 (φ x)).adjugate r s := by
    funext x; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hInvEq]
  exact (hDetCont.inv₀ hdet).mul hAdjCont

private lemma continuousOn_nonEucEdgeLen {X : Type*} [TopologicalSpace X] {S : Set X}
    {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) {φ : X → Edge4 → ℝ}
    (hφ : ∀ e : Edge4, ContinuousOn (fun x => φ x e) S)
    (hVal : ∀ x ∈ S, IsValidNonEucGram κ (φ x)) (e : Edge4) :
    ContinuousOn (fun x => nonEucEdgeLen κ (φ x) e) S := by
  have hdet : ∀ x ∈ S, (gramMat4 (φ x)).det ≠ 0 := fun x hx => by
    intro h0; have := (hVal x hx).2.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hH : ∀ r s : Fin 4, ContinuousOn (fun x => (gramMat4 (φ x))⁻¹ r s) S :=
    continuousOn_gramMat4_inv_entry hφ hdet
  set k := (oppEdge e).1.1
  set l := (oppEdge e).1.2
  have hκsq : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hPpos : ∀ x ∈ S, 0 < (gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l := fun x hx => by
    have hk := (hVal x hx).2.2.1 k
    have hl := (hVal x hx).2.2.1 l
    have hmul : (κ * (gramMat4 (φ x))⁻¹ k k) * (κ * (gramMat4 (φ x))⁻¹ l l) =
        (gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l := by
      linear_combination (gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l * hκsq
    rw [← hmul]; exact mul_pos hk hl
  have hSqrt : ContinuousOn (fun x => Real.sqrt ((gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l)) S :=
    Real.continuous_sqrt.comp_continuousOn ((hH k k).mul (hH l l))
  have hU : ContinuousOn
      (fun x => (gramMat4 (φ x))⁻¹ k l / Real.sqrt ((gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l)) S :=
    (hH k l).div hSqrt fun x hx => ne_of_gt (Real.sqrt_pos.mpr (hPpos x hx))
  rcases hκ with rfl | rfl
  · have hEq : (fun x => nonEucEdgeLen 1 (φ x) e) =
        fun x => Real.arccos ((gramMat4 (φ x))⁻¹ k l /
          Real.sqrt ((gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l)) := by
      funext x; simp [nonEucEdgeLen, k, l]
    rw [hEq]
    exact Real.continuous_arccos.comp_continuousOn hU
  · have hEq : (fun x => nonEucEdgeLen (-1) (φ x) e) =
        fun x => Real.log (-((gramMat4 (φ x))⁻¹ k l /
          Real.sqrt ((gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l)) +
          Real.sqrt ((-((gramMat4 (φ x))⁻¹ k l /
            Real.sqrt ((gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l))) ^ 2 - 1)) := by
      funext x
      have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      simp [nonEucEdgeLen, realArccosh, hne1, k, l, neg_div]
    rw [hEq]
    refine ContinuousOn.log ?_ ?_
    · exact hU.neg.add (Real.continuous_sqrt.comp_continuousOn ((hU.neg.pow 2).sub continuousOn_const))
    · intro x hx
      have hkl : (gramMat4 (φ x))⁻¹ k l < 0 := (hVal x hx).2.2.2 rfl e
      have hsqPos : 0 < Real.sqrt ((gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l) :=
        Real.sqrt_pos.mpr (hPpos x hx)
      have hpos1 : 0 < -((gramMat4 (φ x))⁻¹ k l /
          Real.sqrt ((gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l)) :=
        neg_pos.mpr (div_neg_of_neg_of_pos hkl hsqPos)
      have hnn : 0 ≤ Real.sqrt ((-((gramMat4 (φ x))⁻¹ k l /
          Real.sqrt ((gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l))) ^ 2 - 1) :=
        Real.sqrt_nonneg _
      linarith

private lemma continuousOn_partialNonEucEdgeLen {X : Type*} [TopologicalSpace X] {S : Set X}
    {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) {φ : X → Edge4 → ℝ}
    (hφ : ∀ e : Edge4, ContinuousOn (fun x => φ x e) S)
    (hVal : ∀ x ∈ S, IsValidNonEucGram κ (φ x)) (e₁ e₂ : Edge4) :
    ContinuousOn (fun x => partialNonEucEdgeLen κ (φ x) e₁ e₂) S := by
  have hdet : ∀ x ∈ S, (gramMat4 (φ x)).det ≠ 0 := fun x hx => by
    intro h0; have := (hVal x hx).2.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hH : ∀ r s : Fin 4, ContinuousOn (fun x => (gramMat4 (φ x))⁻¹ r s) S :=
    continuousOn_gramMat4_inv_entry hφ hdet
  have hG : ∀ a b : Fin 4, ContinuousOn (fun x => gramMat4 (φ x) a b) S := by
    intro a b
    simp only [gramMat4, Matrix.of_apply]
    split_ifs with hab hba
    · exact (Real.continuous_cos.comp_continuousOn (hφ ⟨(a, b), hab⟩)).neg
    · exact (Real.continuous_cos.comp_continuousOn (hφ ⟨(b, a), hba⟩)).neg
    · exact continuousOn_const
  have hDetCont : ContinuousOn (fun x => (gramMat4 (φ x)).det) S := by
    have hEq : (fun x => (gramMat4 (φ x)).det) =
        fun x => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin 4, gramMat4 (φ x) (σ i) i := by
      funext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hG (σ i) i)
  have hκsq : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  set k := (oppEdge e₁).1.1
  set l := (oppEdge e₁).1.2
  have hPne : ∀ x ∈ S, (gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l ≠ 0 := fun x hx => by
    have hk := (hVal x hx).2.2.1 k
    have hl := (hVal x hx).2.2.1 l
    have hmul : (κ * (gramMat4 (φ x))⁻¹ k k) * (κ * (gramMat4 (φ x))⁻¹ l l) =
        (gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l := by
      linear_combination (gramMat4 (φ x))⁻¹ k k * (gramMat4 (φ x))⁻¹ l l * hκsq
    exact ne_of_gt (by rw [← hmul]; exact mul_pos hk hl)
  have hSne : ∀ x ∈ S, Real.sin (φ x e₁) ≠ 0 := fun x hx =>
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ((hVal x hx).1 e₁).1 ((hVal x hx).1 e₁).2)
  unfold partialNonEucEdgeLen gramCofactorBracket
  refine ((Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hDetCont)).mul
    ((Real.continuous_sin.comp_continuousOn (hφ e₂)).div
      (Real.continuous_sin.comp_continuousOn (hφ e₁)) hSne)).mul ?_
  refine ContinuousOn.div ?_ ((hH k k).mul (hH l l)) hPne
  exact (((((hH k k).mul (hH l l)).mul (((hH k e₂.1.1).mul (hH l e₂.1.2)).add
    ((hH k e₂.1.2).mul (hH l e₂.1.1)))).sub
    ((((hH k l).mul (hH l l)).mul (hH k e₂.1.1)).mul (hH k e₂.1.2))).sub
    ((((hH k l).mul (hH k k)).mul (hH l e₂.1.1)).mul (hH l e₂.1.2)))

private lemma schlafliPotential_hasDerivAt_and_path_indep {κ V₀ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    {θ₀ : Edge4 → ℝ} {γ γ' : ℝ → Edge4 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t : ℝ, ∀ e : Edge4, HasDerivAt (fun τ => γ τ e) (γ' t e) t)
    (hγ'Cont : ∀ e : Edge4, Continuous (fun t => γ' t e))
    (hStar : ∀ t ∈ Icc (a - 1) (b + 1), ∀ s ∈ Icc (0 : ℝ) 1,
      IsValidNonEucGram κ (angleSegment θ₀ (γ t) s)) :
    (∀ t ∈ Icc a b,
      HasDerivAt (fun τ => schlafliPotential κ V₀ θ₀ (γ τ))
        ((κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (γ t) e * γ' t e) t) ∧
    (∫ t in a..b, (κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (γ t) e * γ' t e) =
      schlafliPotential κ V₀ θ₀ (γ b) - schlafliPotential κ V₀ θ₀ (γ a) := by
  have hγCont : ∀ e : Edge4, Continuous (fun t => γ t e) := fun e =>
    continuous_iff_continuousAt.mpr fun t => (hγ t e).continuousAt
  let S : Set (ℝ × ℝ) := Icc (a - 1) (b + 1) ×ˢ Icc (0 : ℝ) 1
  let φ : ℝ × ℝ → Edge4 → ℝ := fun p => angleSegment θ₀ (γ p.1) p.2
  have hφCont : ∀ e : Edge4, ContinuousOn (fun p : ℝ × ℝ => φ p e) S := fun e =>
    (continuous_const.add (continuous_snd.mul ((hγCont e).comp continuous_fst |>.sub continuous_const))).continuousOn
  have hφVal : ∀ p ∈ S, IsValidNonEucGram κ (φ p) := fun p hp => hStar p.1 hp.1 p.2 hp.2
  -- Define integrand `F(t, s)` and its `t`-derivative `F'(t, s)`
  let F : ℝ → ℝ → ℝ := fun t s =>
    (κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (angleSegment θ₀ (γ t) s) e * (γ t e - θ₀ e)
  let F' : ℝ → ℝ → ℝ := fun t s =>
    (κ / 2) * ∑ e : Edge4,
      ((∑ e' : Edge4, partialNonEucEdgeLen κ (angleSegment θ₀ (γ t) s) e e' * (s * γ' t e')) *
          (γ t e - θ₀ e) +
        nonEucEdgeLen κ (angleSegment θ₀ (γ t) s) e * γ' t e)
  have hF'ContOnS : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) S := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun e _ => ContinuousOn.add ?_ ?_)
    · refine (continuousOn_finsetSum _ fun e' _ => ?_).mul
        (((hγCont e).comp continuous_fst).sub continuous_const).continuousOn
      exact (continuousOn_partialNonEucEdgeLen hκ hφCont hφVal e e').mul
        (continuous_snd.mul ((hγ'Cont e').comp continuous_fst)).continuousOn
    · exact (continuousOn_nonEucEdgeLen hκ hφCont hφVal e).mul
        ((hγ'Cont e).comp continuous_fst).continuousOn
  have hSCompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hCbound⟩ := hSCompact.exists_bound_of_continuousOn hF'ContOnS
  have hDerivAt : ∀ t₀ ∈ Icc a b,
      HasDerivAt (fun τ => schlafliPotential κ V₀ θ₀ (γ τ))
        ((κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (γ t₀) e * γ' t₀ e) t₀ := by
    intro t₀ ht₀
    have hs_nhds : Icc (a - 1) (b + 1) ∈ 𝓝 t₀ :=
      Icc_mem_nhds (by linarith [ht₀.1]) (by linarith [ht₀.2])
    have hFContAt : ∀ t ∈ Icc (a - 1) (b + 1), ContinuousOn (F t) (Icc (0 : ℝ) 1) := by
      intro t ht
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun e _ => ?_)
      have h1 : ContinuousOn (fun s => nonEucEdgeLen κ (angleSegment θ₀ (γ t) s) e) (Icc (0 : ℝ) 1) :=
        continuousOn_nonEucEdgeLen hκ
          (fun e' => (continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
          (fun s hs => hStar t ht s hs) e
      exact h1.mul continuousOn_const
    have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Ι (0 : ℝ) 1)) := by
      filter_upwards [hs_nhds] with t ht
      have huIoc : Ι (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Ioc_subset_Icc_self
      exact ((hFContAt t ht).mono huIoc).aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable (F t₀) volume 0 1 :=
      (hFContAt t₀ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩).intervalIntegrable_of_Icc (by norm_num)
    have hF'_cont : ContinuousOn (F' t₀) (Icc (0 : ℝ) 1) := by
      have ht₀S : t₀ ∈ Icc (a - 1) (b + 1) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
      have hsegCont : ∀ e : Edge4, ContinuousOn (fun s => angleSegment θ₀ (γ t₀) s e) (Icc (0 : ℝ) 1) :=
        fun e => (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
      have hsegVal : ∀ s ∈ Icc (0 : ℝ) 1, IsValidNonEucGram κ (angleSegment θ₀ (γ t₀) s) :=
        fun s hs => hStar t₀ ht₀S s hs
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun e _ => ContinuousOn.add ?_ ?_)
      · refine (continuousOn_finsetSum _ fun e' _ => ?_).mul continuousOn_const
        exact (continuousOn_partialNonEucEdgeLen hκ hsegCont hsegVal e e').mul
          (continuous_id.mul continuous_const).continuousOn
      · exact (continuousOn_nonEucEdgeLen hκ hsegCont hsegVal e).mul continuousOn_const
    have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Ι (0 : ℝ) 1)) := by
      have huIoc : Ι (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Ioc_subset_Icc_self
      exact (hF'_cont.mono huIoc).aestronglyMeasurable measurableSet_uIoc
    have h_bound : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 →
        ∀ t ∈ Icc (a - 1) (b + 1), ‖F' t s‖ ≤ C := by
      refine Eventually.of_forall fun s hs t ht => ?_
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      exact hCbound (t, s) ⟨ht, Ioc_subset_Icc_self hs⟩
    have h_diff : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 →
        ∀ t ∈ Icc (a - 1) (b + 1), HasDerivAt (fun τ => F τ s) (F' t s) t := by
      refine Eventually.of_forall fun s hs t ht => ?_
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hseg : ∀ e : Edge4, HasDerivAt (fun τ => angleSegment θ₀ (γ τ) s e) (s * γ' t e) t := by
        intro e
        simpa [angleSegment] using (((hγ t e).sub_const (θ₀ e)).const_mul s).const_add (θ₀ e)
      have hsum : HasDerivAt
          (fun τ => ∑ e : Edge4, nonEucEdgeLen κ (angleSegment θ₀ (γ τ) s) e * (γ τ e - θ₀ e))
          (∑ e : Edge4,
            ((∑ e' : Edge4, partialNonEucEdgeLen κ (angleSegment θ₀ (γ t) s) e e' * (s * γ' t e')) *
                (γ t e - θ₀ e) +
              nonEucEdgeLen κ (angleSegment θ₀ (γ t) s) e * γ' t e)) t := by
        refine HasDerivAt.fun_sum fun e _ => ?_
        have hL := nonEucEdgeLen_hasDerivAt hκ hseg (hStar t ht s (Ioc_subset_Icc_self hs)) e
        have hR : HasDerivAt (fun τ => γ τ e - θ₀ e) (γ' t e) t := (hγ t e).sub_const (θ₀ e)
        exact hL.mul hR
      exact hsum.const_mul (κ / 2)
    have hMain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
    -- Evaluate `∫_0^1 F' t₀ s ds` by FTC using `partialNonEucEdgeLen_symm`!
    let G : ℝ → ℝ := fun s => s * ((κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (angleSegment θ₀ (γ t₀) s) e * γ' t₀ e)
    have hGderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt G (F' t₀ s) s := by
      intro s hs
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hsegS : ∀ e : Edge4,
          HasDerivAt (fun σ => angleSegment θ₀ (γ t₀) σ e) (γ t₀ e - θ₀ e) s := by
        intro e
        simpa [angleSegment] using (((hasDerivAt_id s).mul_const (γ t₀ e - θ₀ e)).const_add (θ₀ e))
      have hValS : IsValidNonEucGram κ (angleSegment θ₀ (γ t₀) s) :=
        hStar t₀ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ s hs
      have hSumS : HasDerivAt
          (fun σ => ∑ e : Edge4, nonEucEdgeLen κ (angleSegment θ₀ (γ t₀) σ) e * γ' t₀ e)
          (∑ e : Edge4,
            (∑ e' : Edge4, partialNonEucEdgeLen κ (angleSegment θ₀ (γ t₀) s) e e' * (γ t₀ e' - θ₀ e')) *
              γ' t₀ e) s := by
        refine HasDerivAt.fun_sum fun e _ => ?_
        exact (nonEucEdgeLen_hasDerivAt hκ hsegS hValS e).mul_const (γ' t₀ e)
      have hProdS := (hasDerivAt_id s).mul (hSumS.const_mul (κ / 2))
      refine hProdS.congr_deriv ?_
      simp only [F', one_mul, id]
      rw [mul_left_comm s (κ / 2), ← mul_add]
      congr 1
      rw [Finset.sum_add_distrib]
      have hSwap :
          s * (∑ e : Edge4,
            (∑ e' : Edge4, partialNonEucEdgeLen κ (angleSegment θ₀ (γ t₀) s) e e' * (γ t₀ e' - θ₀ e')) *
              γ' t₀ e) =
          ∑ e : Edge4,
            (∑ e' : Edge4, partialNonEucEdgeLen κ (angleSegment θ₀ (γ t₀) s) e e' * (s * γ' t₀ e')) *
              (γ t₀ e - θ₀ e) := by
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
        rw [partialNonEucEdgeLen_symm hValS e' e]
        ring
      rw [add_comm, hSwap]
    have hEval : (∫ s in (0 : ℝ)..1, F' t₀ s) =
        (κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (γ t₀) e * γ' t₀ e := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv
        (hF'_cont.intervalIntegrable_of_Icc (by norm_num))
      rw [hFTC]
      have hSeg1 : angleSegment θ₀ (γ t₀) 1 = γ t₀ := by funext e; simp [angleSegment]
      simp [G, hSeg1]
    have hPotDeriv := hMain.const_add V₀
    rw [hEval] at hPotDeriv
    exact hPotDeriv
  refine ⟨hDerivAt, ?_⟩
  have hIntCont : ContinuousOn
      (fun t => (κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (γ t) e * γ' t e) (Icc a b) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun e _ => ?_)
    have hValT : ∀ t ∈ Icc a b, IsValidNonEucGram κ (γ t) := fun t ht => by
      have hSeg1 : angleSegment θ₀ (γ t) 1 = γ t := by funext e'; simp [angleSegment]
      rw [← hSeg1]
      exact hStar t ⟨by linarith [ht.1], by linarith [ht.2]⟩ 1 ⟨by norm_num, le_rfl⟩
    exact (continuousOn_nonEucEdgeLen hκ (fun e' => (hγCont e').continuousOn) hValT e).mul
      (hγ'Cont e).continuousOn
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hDerivAt t (by rwa [uIcc_of_le hab] at ht))
    (hIntCont.intervalIntegrable_of_Icc hab)

private lemma rightSphericalAngles_valid :
    IsValidNonEucGram 1 rightSphericalAngles ∧
    ∀ e : Edge4, nonEucEdgeLen 1 rightSphericalAngles e = Real.pi / 2 := by
  have hG : gramMat4 rightSphericalAngles = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gramMat4, rightSphericalAngles, Real.cos_pi_div_two]
  have hGinv : (gramMat4 rightSphericalAngles)⁻¹ = 1 := by rw [hG, inv_one]
  refine ⟨⟨fun _ => ⟨by unfold rightSphericalAngles; positivity,
      by unfold rightSphericalAngles; linarith [Real.pi_pos]⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [hG, Matrix.det_one]; norm_num
  · intro k; rw [hGinv]; simp
  · intro h; norm_num at h
  · intro e
    have hne : (oppEdge e).1.1 ≠ (oppEdge e).1.2 := ne_of_lt (oppEdge e).2
    simp [nonEucEdgeLen, hGinv, hne, Real.arccos_zero]

private lemma compactHyperbolicAngles_valid :
    IsValidNonEucGram (-1) compactHyperbolicAngles ∧
    ∀ e : Edge4, Real.cosh (nonEucEdgeLen (-1) compactHyperbolicAngles e) = 2 := by
  have hcos : Real.cos (Real.arccos ((2 : ℝ) / 5)) = 2 / 5 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hG : gramMat4 compactHyperbolicAngles =
      !![(1 : ℝ), -(2 / 5), -(2 / 5), -(2 / 5);
         -(2 / 5), 1, -(2 / 5), -(2 / 5);
         -(2 / 5), -(2 / 5), 1, -(2 / 5);
         -(2 / 5), -(2 / 5), -(2 / 5), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gramMat4, compactHyperbolicAngles, hcos]
  let Hexp : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-(5 / 7 : ℝ), -(10 / 7), -(10 / 7), -(10 / 7);
       -(10 / 7), -(5 / 7), -(10 / 7), -(10 / 7);
       -(10 / 7), -(10 / 7), -(5 / 7), -(10 / 7);
       -(10 / 7), -(10 / 7), -(10 / 7), -(5 / 7)]
  have hDet : (gramMat4 compactHyperbolicAngles).det = -(343 / 625) := by
    rw [hG, det_fin_four]
    norm_num [Fin.isValue]
  have hMul : gramMat4 compactHyperbolicAngles * Hexp = 1 := by
    rw [hG]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Hexp, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hGinv : (gramMat4 compactHyperbolicAngles)⁻¹ = Hexp :=
    Matrix.inv_eq_right_inv hMul
  refine ⟨⟨fun _ => ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi.mpr (by norm_num)⟩,
    ?_, ?_, ?_⟩, ?_⟩
  · rw [hDet]; norm_num
  · intro k; rw [hGinv]; fin_cases k <;> simp [Hexp]
  · intro _ e
    rw [hGinv]
    rcases e with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j
    all_goals first
      | (exfalso; exact (by decide : ¬ _ < _) hij)
      | simp [oppEdge, Hexp]
  · intro e
    have hValU : -(Hexp (oppEdge e).1.1 (oppEdge e).1.2) /
        Real.sqrt (Hexp (oppEdge e).1.1 (oppEdge e).1.1 * Hexp (oppEdge e).1.2 (oppEdge e).1.2) = 2 := by
      have hsq : Real.sqrt ((5 / 7 : ℝ) * (5 / 7)) = 5 / 7 := by
        rw [← sq, Real.sqrt_sq (by norm_num)]
      rcases e with ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j
      all_goals first
        | (exfalso; exact (by decide : ¬ _ < _) hij)
        | (simp [oppEdge, Hexp, hsq]; norm_num)
    have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    have hLen : nonEucEdgeLen (-1) compactHyperbolicAngles e = realArccosh 2 := by
      simp only [nonEucEdgeLen, hne1, ↓reduceIte, hGinv, hValU]
    rw [hLen]
    exact (realArccosh_cosh_sinh (by norm_num : (1 : ℝ) ≤ 2)).1

end NonEuclideanSchlafliProofs

/-- **Headline Theorem 1 (Non-Euclidean 2D Gauss-Bonnet/Cosine Laws and 3D Spherical & Hyperbolic
Schläfli Differential Calculus).**
1. 2D Gauss-Bonnet area variation: `HasDerivAt (fun t => nonEucTriArea κ (α t) (β t) (γ t)) (κ * (α' + β' + γ')) t₀`;
2. 2D Spherical (`S²`, `κ = +1`) & Hyperbolic (`H²`, `κ = -1`) primal and dual laws of cosines and
   strict area positivity (`α + β + γ > π` on `S²`, `α + β + γ < π` on `H²`) derived from unit
   sphere and hyperboloid embeddings;
3. 3D Spherical (`S³`, `κ = +1`) & Hyperbolic (`H³`, `κ = -1`) Gram-matrix exactness: exact
   `2 × 2` Jacobi complementary-minor identity `H_kk H_ll - H_kl² = (det G)⁻¹ sin² θ_e`, exact
   chain-rule derivative of dual edge lengths `nonEucEdgeLen`, exact mixed-partial symmetry
   `partialNonEucEdgeLen κ θ e₁ e₂ = partialNonEucEdgeLen κ θ e₂ e₁` (integrability `dω_κ = 0`),
   exact Milnor-Schläfli radial potential derivative
   `HasDerivAt (V_κ ∘ γ) ((κ/2) ∑ ℓ_e θ'_e)` with path-independence and vanishing closed-loop
   integrals on star-shaped non-degenerate domains, plus explicit non-vacuity witnesses in both
   `S³` (`rightSphericalAngles`) and `H³` (`compactHyperbolicAngles`). -/
theorem thm_non_euclidean_spherical_and_hyperbolic_schlafli_identity :
    (∀ (κ : ℝ) (α β γ : ℝ → ℝ) (α' β' γ' t₀ : ℝ),
      HasDerivAt α α' t₀ → HasDerivAt β β' t₀ → HasDerivAt γ γ' t₀ →
      HasDerivAt (fun t => nonEucTriArea κ (α t) (β t) (γ t)) (κ * (α' + β' + γ')) t₀) ∧
    (∀ u v w : Fin 3 → ℝ,
      eucDot3 u u = 1 → eucDot3 v v = 1 → eucDot3 w w = 1 → (rowMat3 u v w).det ≠ 0 →
      Real.cos (sphEdgeLen u v) =
        Real.cos (sphEdgeLen v w) * Real.cos (sphEdgeLen w u) +
          Real.sin (sphEdgeLen v w) * Real.sin (sphEdgeLen w u) * Real.cos (sphAngle u v w) ∧
      Real.cos (sphAngle u v w) =
        -Real.cos (sphAngle v w u) * Real.cos (sphAngle w u v) +
          Real.sin (sphAngle v w u) * Real.sin (sphAngle w u v) * Real.cos (sphEdgeLen u v) ∧
      0 < nonEucTriArea 1 (sphAngle v w u) (sphAngle w u v) (sphAngle u v w)) ∧
    (∀ u v w : Fin 3 → ℝ,
      minkDot3 u u = -1 → minkDot3 v v = -1 → minkDot3 w w = -1 →
      0 < u 2 → 0 < v 2 → 0 < w 2 → (rowMat3 u v w).det ≠ 0 →
      Real.cosh (hypEdgeLen u v) =
        Real.cosh (hypEdgeLen v w) * Real.cosh (hypEdgeLen w u) -
          Real.sinh (hypEdgeLen v w) * Real.sinh (hypEdgeLen w u) * Real.cos (hypAngle u v w) ∧
      Real.cos (hypAngle u v w) =
        -Real.cos (hypAngle v w u) * Real.cos (hypAngle w u v) +
          Real.sin (hypAngle v w u) * Real.sin (hypAngle w u v) * Real.cosh (hypEdgeLen u v) ∧
      0 < nonEucTriArea (-1) (hypAngle v w u) (hypAngle w u v) (hypAngle u v w)) ∧
    (∀ (κ : ℝ), (κ = 1 ∨ κ = -1) →
      (∀ (θ : Edge4 → ℝ), IsValidNonEucGram κ θ →
        (∀ e : Edge4,
          (gramMat4 θ)⁻¹ (oppEdge e).1.1 (oppEdge e).1.1 *
              (gramMat4 θ)⁻¹ (oppEdge e).1.2 (oppEdge e).1.2 -
            (gramMat4 θ)⁻¹ (oppEdge e).1.1 (oppEdge e).1.2 *
              (gramMat4 θ)⁻¹ (oppEdge e).1.1 (oppEdge e).1.2 =
          (gramMat4 θ).det⁻¹ * Real.sin (θ e) ^ 2) ∧
        (∀ e₁ e₂ : Edge4, partialNonEucEdgeLen κ θ e₁ e₂ = partialNonEucEdgeLen κ θ e₂ e₁)) ∧
      (∀ (V₀ : ℝ) (θ₀ : Edge4 → ℝ) (γ γ' : ℝ → Edge4 → ℝ) (a b : ℝ),
        a ≤ b →
        (∀ t : ℝ, ∀ e : Edge4, HasDerivAt (fun τ => γ τ e) (γ' t e) t) →
        (∀ e : Edge4, Continuous (fun t => γ' t e)) →
        (∀ t ∈ Icc (a - 1) (b + 1), ∀ s ∈ Icc (0 : ℝ) 1,
          IsValidNonEucGram κ (angleSegment θ₀ (γ t) s)) →
        (∀ t ∈ Icc a b,
          HasDerivAt (fun τ => schlafliPotential κ V₀ θ₀ (γ τ))
            ((κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (γ t) e * γ' t e) t) ∧
        (∫ t in a..b, (κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (γ t) e * γ' t e) =
          schlafliPotential κ V₀ θ₀ (γ b) - schlafliPotential κ V₀ θ₀ (γ a) ∧
        (γ b = γ a →
          (∫ t in a..b, (κ / 2) * ∑ e : Edge4, nonEucEdgeLen κ (γ t) e * γ' t e) = 0))) ∧
    (IsValidNonEucGram 1 rightSphericalAngles ∧
      (∀ e : Edge4, nonEucEdgeLen 1 rightSphericalAngles e = Real.pi / 2) ∧
      IsValidNonEucGram (-1) compactHyperbolicAngles ∧
      (∀ e : Edge4, Real.cosh (nonEucEdgeLen (-1) compactHyperbolicAngles e) = 2)) := by
  refine ⟨fun κ α β γ α' β' γ' t₀ hα hβ hγ => nonEucTriArea_hasDerivAt hα hβ hγ,
    fun u v w hu hv hw hdet => sph_triangle_laws_and_area_pos hu hv hw hdet,
    fun u v w hu hv hw hu2 hv2 hw2 hdet => hyp_triangle_laws_and_area_pos hu hv hw hu2 hv2 hw2 hdet,
    ?_, ⟨rightSphericalAngles_valid.1, rightSphericalAngles_valid.2,
         compactHyperbolicAngles_valid.1, compactHyperbolicAngles_valid.2⟩⟩
  intro κ hκ
  refine ⟨fun θ hVal => ⟨fun e => inv_minor_identity_gramMat4 θ (by
      intro h0; have := hVal.2.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this) e,
    fun e₁ e₂ => partialNonEucEdgeLen_symm hVal e₁ e₂⟩, ?_⟩
  intro V₀ θ₀ γ γ' a b hab hγ hγ'Cont hStar
  have hP := schlafliPotential_hasDerivAt_and_path_indep (V₀ := V₀) hκ hab hγ hγ'Cont hStar
  refine ⟨hP.1, hP.2, fun hloop => ?_⟩
  rw [hP.2, hloop, sub_self]

end NonEuclideanSchlafliDataProcessingAndTwoLoopRGE
end Work
