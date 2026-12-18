module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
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
     Pati-Salam representation `M_3(ℍ_R) ⊕ M_3(ℍ_L) ⊕ M_3(M_4(ℂ))` with explicit Hermitian,
     KO-dimension-6 real (`oppAction D = D`) CKM/PMNS-mixed Yukawa and invertible Majorana Dirac
     operator `D_F = D_Yuk + D_Maj`;
   - Proof that Connes' order-one condition `[[D_F, π(e_L)], π(a)°] = 0` alone kills all
     off-diagonal generation mixing and all leptoquark entries in `M_3(M_4(ℂ))`, locking `a.m4` to
     generation-uniform `I_3 ⊗ (ℂ ⊕ M_3(ℂ))`;
   - Proof that on the non-replicated generation-diagonal algebra `a : Fin 3 → PatiSalamElem`,
     Connes' order-one conditions alone force `∀ g, IsStandardModelElem (a g)` and exact
     generation uniformity of BOTH `qR` and `m4` (`(a 0).qR = (a 1).qR = (a 2).qR` and
     `(a 0).m4 = (a 1).m4 = (a 2).m4`);
   - Explicit constructive proof of the sharp left-handed weak decoupling obstruction (`M_3(ℍ_L)`
     with arbitrary off-diagonal generation mixing satisfies order-zero and full order-one
     identically because `D_F` carries no `L ↔ L̄` Majorana coupling);
   - Exact closure under CKM flavor-space covariance (`CommutesWithCKM`), killing all off-diagonal
     generation mixing and uniquely forcing generation-replicated `I_3 ⊗ (ℂ ⊕ ℍ_L ⊕ M_3(ℂ))`.

Does not prove:
- Equality of the integrated 3D Schläfli potential `V_κ` with the Riemannian Lebesgue volume
  measure on `S³` or `H³` via Lobachevsky orthoscheme integration;
- Infinite-dimensional von Neumann algebra DPI / Petz recovery or approximate rotated Petz bounds;
- Numerical integration of the coupled nonlinear 2-loop RGE ODEs or non-perturbative threshold
  matching;
- Generation uniformity of `M_3(ℍ_L)` or isotropic off-diagonal `M_3(ℍ_R)` from Connes order-one
  alone without CKM flavor covariance, nor derivation of the CKM/PMNS numerical entries or
  dynamical Higgs-potential stabilization.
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

private lemma abs_lt_one_of_sq_lt_one {x : ℝ} (h : x ^ 2 < 1) : |x| < 1 := by
  rw [abs_lt]
  constructor <;> nlinarith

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
  exact abs_lt_one_of_sq_lt_one hsqLt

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
    intro x y z hsx hsy hdiff θ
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
      exact abs_lt_one_of_sq_lt_one hr2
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
    simpa [← hαeq] using h
  have hβp :
      Real.cos β = (Real.cos b - Real.cos c * Real.cos a) / (Real.sin c * Real.sin a) ∧
      Real.sin β = |(rowMat3 u v w).det| / (Real.sin c * Real.sin a) ∧
      0 < β ∧ β < Real.pi := by
    have h := hangle_props c a b hsc_pos hsa_pos hβ_id
    have hβeq : β = Real.arccos ((Real.cos b - Real.cos c * Real.cos a) / (Real.sin c * Real.sin a)) := by
      simp only [β, sphAngle, a, b, c, sphEdgeLen, eucDot3_symm u v, eucDot3_symm v w,
        eucDot3_symm w u]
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
    rw [sq_abs, hD, hsc_sq]
    ring
  refine ⟨hPrimal, hDual, ?_⟩
  unfold nonEucTriArea
  rw [one_mul]
  have hγpos : 0 < γ := hγp.2.2.1
  have hγlt : γ < Real.pi := hγp.2.2.2
  by_cases hsum : Real.pi ≤ α + β
  · linarith [hγpos]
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
        ⟨by linarith [hγpos], hγlt.le⟩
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
    intro x y z hsx hsy hdiff θ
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
      exact abs_lt_one_of_sq_lt_one hr2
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
    simpa [← hαeq] using h
  have hβp :
      Real.cos β = (Real.cosh c * Real.cosh a - Real.cosh b) / (Real.sinh c * Real.sinh a) ∧
      Real.sin β = |(rowMat3 u v w).det| / (Real.sinh c * Real.sinh a) ∧
      0 < β ∧ β < Real.pi := by
    have h := hangle_props c a b hsc_pos hsa_pos hβ_id
    have hβeq : β = Real.arccos ((Real.cosh c * Real.cosh a - Real.cosh b) / (Real.sinh c * Real.sinh a)) := by
      simp only [β, hypAngle, a, b, c, hypEdgeLen, minkDot3_symm u v, minkDot3_symm v w,
        minkDot3_symm w u]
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
    have hsz_sq : Real.sinh z ^ 2 = Real.cosh z ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq z]
    rw [sq_abs, hDx, hsz_sq]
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
  have hγpos : 0 < γ := hγp.2.2.1
  have hγlt : γ < Real.pi := hγp.2.2.2
  have hsinα : 0 < Real.sin α := by rw [hαp.2.1]; exact div_pos hDabs (mul_pos hsb_pos hsc_pos)
  have hsinβ : 0 < Real.sin β := by rw [hβp.2.1]; exact div_pos hDabs (mul_pos hsc_pos hsa_pos)
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγpos hγlt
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
      simp only [S]; linarith [hαp.2.2.2, hβp.2.2.2, hγlt]
    have hcosS_le : Real.cos S ≤ 0 := by
      have hsub : S - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith
      have hpos : 0 ≤ Real.cos (S - Real.pi) := Real.cos_nonneg_of_mem_Icc hsub
      rw [Real.cos_sub_pi] at hpos
      linarith
    have hprod_α : Real.cos α + Real.cos (β + γ) =
        2 * Real.cos S * Real.cos ((α - β - γ) / 2) := by
      rw [Real.cos_add_cos]
      have h1 : (α + (β + γ)) / 2 = S := by simp only [S]; ring
      have h2 : (α - (β + γ)) / 2 = (α - β - γ) / 2 := by ring
      rw [h1, h2]
    have hprod_β : Real.cos β + Real.cos (γ + α) =
        2 * Real.cos S * Real.cos ((β - γ - α) / 2) := by
      rw [Real.cos_add_cos]
      have h1 : (β + (γ + α)) / 2 = S := by simp only [S]; ring
      have h2 : (β - (γ + α)) / 2 = (β - γ - α) / 2 := by ring
      rw [h1, h2]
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
    have hbound1 : (α - β - γ) / 2 < -(Real.pi / 2) := by
      by_contra h1
      push Not at h1
      have h1_hi : (α - β - γ) / 2 ≤ Real.pi / 2 := by
        linarith [hαp.2.2.2, hβp.2.2.1, hγpos]
      have hnn := Real.cos_nonneg_of_mem_Icc ⟨h1, h1_hi⟩
      linarith
    have hbound2 : (β - γ - α) / 2 < -(Real.pi / 2) := by
      by_contra h2
      push Not at h2
      have h2_hi : (β - γ - α) / 2 ≤ Real.pi / 2 := by
        linarith [hβp.2.2.2, hγpos, hαp.2.2.1]
      have hnn := Real.cos_nonneg_of_mem_Icc ⟨h2, h2_hi⟩
      linarith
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
      _ = -((A t₀)⁻¹ * A' * (A t₀)⁻¹) := by simp [Matrix.mul_assoc]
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

/-! ## Section 2: Quantum Data Processing Inequality, Strong Subadditivity, and Petz Sufficiency -/

open Work.QuantumOperatorFoundationsAndSimplicialSchlafli (matLog)
open Work.FiniteDimStoneConverseAndNonAmenableKMSModular
  (matPow krausChannel krausAdjoint petzKraus petzChannel amplifyMap)

/-- Quantum relative entropy `D(ρ ‖ σ) = Re Tr(ρ (log ρ - log σ))` for positive definite matrices. -/
def relEntropy {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  (ρ * (matLog ρ - matLog σ)).trace.re

/-- Von Neumann entropy `S(ρ) = -Re Tr(ρ log ρ)`. -/
def vnEntropy {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  -(ρ * matLog ρ).trace.re

/-- Partial trace over the first subsystem `A` of a bipartite matrix on `A × B`. -/
def partialTraceLeft {A B : Type*} [Fintype A] (ρ : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : A, ρ (a, b₁) (a, b₂)

/-- Partial trace over the second subsystem `B` of a bipartite matrix on `A × B`. -/
def partialTraceRight {A B : Type*} [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  Matrix.of fun a₁ a₂ => ∑ b : B, ρ (a₁, b) (a₂, b)

/-- Partial trace over the third subsystem `C` of a tripartite matrix on `A × B × C`. -/
def partialTraceThird {A B C : Type*} [Fintype C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun ab₁ ab₂ => ∑ c : C, ρ (ab₁.1, ab₁.2, c) (ab₂.1, ab₂.2, c)

section QuantumDataProcessingProofs

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U

private lemma conj_mul_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private lemma herm_eq_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Function.comp_def, star_eq_conjTranspose] using h

private lemma matLog_eq_of_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hEq : A = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) :
    matLog A =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (d i) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  let V := hA.isHermitian.eigenvectorUnitary
  let lam := hA.isHermitian.eigenvalues
  have hAV : A = (V : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (V : Matrix n n ℂ)ᴴ :=
    herm_eq_unitary_diag hA.isHermitian
  let W : Matrix n n ℂ := (V : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)
  have hVW : (V : Matrix n n ℂ) * W = (U : Matrix n n ℂ) := by
    simp only [W, ← Matrix.mul_assoc, unitary_mul_conj V, Matrix.one_mul]
  have hWUH : W * (U : Matrix n n ℂ)ᴴ = (V : Matrix n n ℂ)ᴴ := by
    simp only [W, Matrix.mul_assoc, unitary_mul_conj U, Matrix.mul_one]
  have hInter : Matrix.diagonal (fun i => (lam i : ℂ)) * W =
      W * Matrix.diagonal (fun j => (d j : ℂ)) := by
    have h1 : (V : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ) =
        Matrix.diagonal (fun i => (lam i : ℂ)) * W := by
      conv_lhs => rw [hAV]
      simp only [W, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (V : Matrix n n ℂ)ᴴ (V : Matrix n n ℂ), conj_mul_unitary V, Matrix.one_mul]
    have h2 : (V : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ) =
        W * Matrix.diagonal (fun j => (d j : ℂ)) := by
      conv_lhs => rw [hEq]
      simp only [W, Matrix.mul_assoc, conj_mul_unitary U, Matrix.mul_one]
    exact h1.symm.trans h2
  have hLogInter : Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * W =
      W * Matrix.diagonal (fun j => (Real.log (d j) : ℂ)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hW : W i j = 0
    · simp [hW]
    · have hij := congrFun (congrFun hInter i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have heqC : (lam i : ℂ) = (d j : ℂ) := by
        have hsub : ((lam i : ℂ) - (d j : ℂ)) * W i j = 0 := by linear_combination hij
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hW)
      have heqR : lam i = d j := Complex.ofReal_injective heqC
      rw [heqR]
      ring
  have hLogA : matLog A =
      (V : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * (V : Matrix n n ℂ)ᴴ :=
    dite_eq_left hA.isHermitian
  rw [hLogA]
  calc
    (V : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * (V : Matrix n n ℂ)ᴴ
      = (V : Matrix n n ℂ) * (Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * W) *
          (U : Matrix n n ℂ)ᴴ := by rw [← hWUH]; simp only [Matrix.mul_assoc]
    _ = (V : Matrix n n ℂ) * (W * Matrix.diagonal (fun j => (Real.log (d j) : ℂ))) *
          (U : Matrix n n ℂ)ᴴ := by rw [hLogInter]
    _ = ((V : Matrix n n ℂ) * W) * Matrix.diagonal (fun j => (Real.log (d j) : ℂ)) *
          (U : Matrix n n ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * Matrix.diagonal (fun j => (Real.log (d j) : ℂ)) *
          (U : Matrix n n ℂ)ᴴ := by rw [hVW]

private lemma matPow_add' {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (z w : ℂ) :
    matPow ρ hρ (z + w) = matPow ρ hρ z * matPow ρ hρ w := by
  unfold matPow
  set U := hρ.isHermitian.eigenvectorUnitary
  calc
    (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => Complex.exp ((z + w) * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
        (U : Matrix n n ℂ)ᴴ
      = (U : Matrix n n ℂ) *
          (Matrix.diagonal (fun i => Complex.exp (z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
            Matrix.diagonal (fun i => Complex.exp (w * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ)))) *
          (U : Matrix n n ℂ)ᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext i; rw [add_mul, Complex.exp_add]
    _ = (U : Matrix n n ℂ) *
          Matrix.diagonal (fun i => Complex.exp (z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => Complex.exp (w * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
          (U : Matrix n n ℂ)ᴴ := by
            rw [conj_mul_unitary U]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma matPow_zero' {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ 0 = 1 := by
  unfold matPow
  simp [Matrix.diagonal_one, unitary_mul_conj]

private lemma matPow_one' {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ 1 = ρ := by
  unfold matPow
  have hdiag : (fun i => Complex.exp (1 * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) =
      fun i => (hρ.isHermitian.eigenvalues i : ℂ) := by
    ext i
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (hρ.eigenvalues_pos i)]
  rw [hdiag]
  exact (herm_eq_unitary_diag hρ.isHermitian).symm

private lemma matPow_real_conjTranspose' {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (r : ℝ) :
    (matPow ρ hρ (r : ℂ))ᴴ = matPow ρ hρ (r : ℂ) := by
  unfold matPow
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal]
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma matPow_half_diag_entry {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (i : n) :
    Complex.exp (((1 / 2 : ℝ) : ℂ) * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ)) =
      (Real.sqrt (hρ.isHermitian.eigenvalues i) : ℂ) := by
  have hpos := hρ.eigenvalues_pos i
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  have hsq : Real.exp (1 / 2 * Real.log (hρ.isHermitian.eigenvalues i)) ^ 2 =
      hρ.isHermitian.eigenvalues i := by
    rw [sq, ← Real.exp_add]
    have : 1 / 2 * Real.log (hρ.isHermitian.eigenvalues i) +
        1 / 2 * Real.log (hρ.isHermitian.eigenvalues i) =
        Real.log (hρ.isHermitian.eigenvalues i) := by ring
    rw [this, Real.exp_log hpos]
  conv_rhs => rw [← hsq]
  rw [Real.sqrt_sq (Real.exp_pos _).le]

private lemma matPow_neg_half_diag_entry {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (i : n) :
    Complex.exp (((-(1 / 2) : ℝ) : ℂ) * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ)) =
      ((Real.sqrt (hρ.isHermitian.eigenvalues i) : ℂ))⁻¹ := by
  have hmul :
      Complex.exp (((-(1 / 2) : ℝ) : ℂ) * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ)) *
        (Real.sqrt (hρ.isHermitian.eigenvalues i) : ℂ) = 1 := by
    rw [← matPow_half_diag_entry ρ hρ i, ← Complex.exp_add]
    have : ((-(1 / 2) : ℝ) : ℂ) * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ) +
        ((1 / 2 : ℝ) : ℂ) * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero]
  exact (inv_eq_of_mul_eq_one_left hmul).symm

private lemma matPow_neg_one_diag_entry {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (i : n) :
    Complex.exp ((-1 : ℂ) * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ)) =
      ((hρ.isHermitian.eigenvalues i : ℂ))⁻¹ := by
  have hpos := hρ.eigenvalues_pos i
  rw [neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hpos]

/-- Hilbert-Schmidt inner product `⟨X, Y⟩_HS = Tr(Xᴴ Y)`. -/
private def hsInner {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) : ℂ :=
  (Xᴴ * Y).trace

private lemma hsInner_self_re_eq_sum {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    (hsInner X X).re = ∑ i : n, ∑ j : n, ‖X j i‖ ^ 2 := by
  simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma hsInner_self_re_nonneg {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    0 ≤ (hsInner X X).re := by
  rw [hsInner_self_re_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma hsInner_self_re_eq_zero_iff {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    (hsInner X X).re = 0 ↔ X = 0 := by
  rw [hsInner_self_re_eq_sum]
  constructor
  · intro h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (‖X j i‖)).mp h0
    ext j i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (‖X k i‖)).mp
      (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · intro h0; subst h0; simp

private lemma hsInner_re_symm {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) :
    (hsInner X Y).re = (hsInner Y X).re := by
  have h : (hsInner X Y) = star (hsInner Y X) := by
    simp only [hsInner]
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma hsInner_sub_self_re {n : Type*} [Fintype n] (s : ℝ) (X Y : Matrix n n ℂ) :
    (hsInner ((s : ℂ) • X - Y) ((s : ℂ) • X - Y)).re =
      s ^ 2 * (hsInner X X).re - 2 * s * (hsInner X Y).re + (hsInner Y Y).re := by
  have h1 : hsInner ((s : ℂ) • X - Y) ((s : ℂ) • X - Y) =
      ((s ^ 2 : ℝ) : ℂ) * hsInner X X - (s : ℂ) * hsInner X Y - (s : ℂ) * hsInner Y X + hsInner Y Y := by
    simp only [hsInner, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_pow]
    ring
  rw [h1]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hsInner_re_symm Y X]
  ring

private lemma hsInner_cauchy_schwarz {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) :
    (hsInner X Y).re ^ 2 ≤ (hsInner X X).re * (hsInner Y Y).re := by
  by_cases hX : (hsInner X X).re = 0
  · have hX0 : X = 0 := (hsInner_self_re_eq_zero_iff X).mp hX
    subst hX0
    simp [hsInner]
  · have hXpos : 0 < (hsInner X X).re := lt_of_le_of_ne (hsInner_self_re_nonneg X) (Ne.symm hX)
    let s := (hsInner X Y).re / (hsInner X X).re
    have hnn := hsInner_self_re_nonneg ((s : ℂ) • X - Y)
    rw [hsInner_sub_self_re] at hnn
    have hEq : s ^ 2 * (hsInner X X).re - 2 * s * (hsInner X Y).re + (hsInner Y Y).re =
        ((hsInner X X).re * (hsInner Y Y).re - (hsInner X Y).re ^ 2) / (hsInner X X).re := by
      simp only [s]; field_simp [hX]; ring
    rw [hEq] at hnn
    have hmul := mul_nonneg hnn hXpos.le
    rw [div_mul_cancel₀ _ hX] at hmul
    linarith

private lemma kadison_schwarz_sos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1) (Z : Matrix m m ℂ) :
    krausAdjoint K (Zᴴ * Z) - (krausAdjoint K Z)ᴴ * krausAdjoint K Z =
      ∑ a : Fin k, (Z * K a - K a * krausAdjoint K Z)ᴴ * (Z * K a - K a * krausAdjoint K Z) := by
  have hexp :
      (∑ a : Fin k, (Z * K a - K a * krausAdjoint K Z)ᴴ * (Z * K a - K a * krausAdjoint K Z)) =
      (∑ a : Fin k, (K a)ᴴ * (Zᴴ * Z) * K a) -
      (∑ a : Fin k, (K a)ᴴ * Zᴴ * K a) * krausAdjoint K Z -
      (krausAdjoint K Z)ᴴ * (∑ a : Fin k, (K a)ᴴ * Z * K a) +
      (krausAdjoint K Z)ᴴ * (∑ a : Fin k, (K a)ᴴ * K a) * krausAdjoint K Z := by
    have h4 : (krausAdjoint K Z)ᴴ * (∑ a : Fin k, (K a)ᴴ * K a) * krausAdjoint K Z =
        ∑ a : Fin k, (krausAdjoint K Z)ᴴ * ((K a)ᴴ * (K a * krausAdjoint K Z)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by simp only [Matrix.mul_assoc]
    rw [h4]
    simp_rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
    abel
  have hAdjH : (krausAdjoint K Z)ᴴ = ∑ a : Fin k, (K a)ᴴ * Zᴴ * K a := by
    simp only [krausAdjoint, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hexp, hTP, Matrix.mul_one, ← hAdjH]
  change _ = krausAdjoint K (Zᴴ * Z) - (krausAdjoint K Z)ᴴ * krausAdjoint K Z -
    (krausAdjoint K Z)ᴴ * krausAdjoint K Z + (krausAdjoint K Z)ᴴ * krausAdjoint K Z
  abel

private lemma posDef_trace_mul_sum_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {k : ℕ}
    {A : Matrix n n ℂ} (hA : A.PosDef) (M : Fin k → Matrix m n ℂ) :
    (A * ∑ a : Fin k, (M a)ᴴ * M a).trace.re =
      ∑ a : Fin k, ∑ i : n, ∑ j : m, ‖(M a * matPow A hA (1 / 2)) j i‖ ^ 2 := by
  have hAeq : A = matPow A hA (1 / 2) * matPow A hA (1 / 2) := by
    rw [← matPow_add' A hA (1 / 2) (1 / 2)]
    have h1 : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
    rw [h1, matPow_one']
  have hAh : (matPow A hA (1 / 2))ᴴ = matPow A hA (1 / 2) := by
    have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [← hcast]
    exact matPow_real_conjTranspose' A hA (1 / 2)
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcyc : (A * ((M a)ᴴ * M a)).trace =
      ((M a * matPow A hA (1 / 2))ᴴ * (M a * matPow A hA (1 / 2))).trace := by
    conv_lhs => rw [hAeq]
    calc
      (matPow A hA (1 / 2) * matPow A hA (1 / 2) * ((M a)ᴴ * M a)).trace
        = (matPow A hA (1 / 2) * (matPow A hA (1 / 2) * ((M a)ᴴ * M a))).trace := by
            rw [Matrix.mul_assoc]
      _ = ((matPow A hA (1 / 2) * ((M a)ᴴ * M a)) * matPow A hA (1 / 2)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((M a * matPow A hA (1 / 2))ᴴ * (M a * matPow A hA (1 / 2))).trace := by
            simp only [Matrix.conjTranspose_mul, hAh, Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma posDef_trace_mul_sum_sq_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {k : ℕ} {A : Matrix n n ℂ} (hA : A.PosDef) (M : Fin k → Matrix m n ℂ) :
    0 ≤ (A * ∑ a : Fin k, (M a)ᴴ * M a).trace.re := by
  rw [posDef_trace_mul_sum_sq hA M]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma posDef_trace_mul_sum_sq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {k : ℕ} {A : Matrix n n ℂ} (hA : A.PosDef) (M : Fin k → Matrix m n ℂ) :
    (A * ∑ a : Fin k, (M a)ᴴ * M a).trace.re = 0 ↔ ∀ a : Fin k, M a = 0 := by
  rw [posDef_trace_mul_sum_sq hA M]
  constructor
  · intro h0 a
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).mp h0 a (Finset.mem_univ a)
    have hMA : M a * matPow A hA (1 / 2) = 0 := by
      ext j i
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => sq_nonneg _).mp h1 i (Finset.mem_univ i)
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg _).mp h2 j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h3)
    have hInv : matPow A hA (1 / 2) * matPow A hA (-1 / 2) = 1 := by
      rw [← matPow_add' A hA (1 / 2) (-1 / 2)]
      have : (1 / 2 : ℂ) + (-1 / 2 : ℂ) = 0 := by ring
      rw [this, matPow_zero']
    calc
      M a = M a * (matPow A hA (1 / 2) * matPow A hA (-1 / 2)) := by rw [hInv, Matrix.mul_one]
      _ = (M a * matPow A hA (1 / 2)) * matPow A hA (-1 / 2) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hMA, Matrix.zero_mul]
  · intro h0
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [h0 a, Matrix.zero_mul]
    simp

/-- Relative modular operator `Δ_{σ, ρ}(X) = σ X ρ⁻¹`. -/
private def relMod {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  σ * X * matPow ρ hρ (-1)

/-- Spectral functional calculus `f(Δ_{σ, ρ})(X)` in the joint eigenbasis of `σ` and `ρ`. -/
private def relModFunc {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) (hσ : σ.PosDef) (hρ : ρ.PosDef)
    (f : ℝ → ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let W : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  let mu := hσ.isHermitian.eigenvalues
  W * (Matrix.of fun j i => (f (mu j / lam i) : ℂ) * (Wᴴ * X * U) j i) * Uᴴ

private lemma relModFunc_comp {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) (hσ : σ.PosDef) (hρ : ρ.PosDef) (f g : ℝ → ℝ) (X : Matrix n n ℂ) :
    relModFunc σ ρ hσ hρ f (relModFunc σ ρ hσ hρ g X) =
      relModFunc σ ρ hσ hρ (fun x => f x * g x) X := by
  unfold relModFunc
  dsimp only
  set U := hρ.isHermitian.eigenvectorUnitary
  set W := hσ.isHermitian.eigenvectorUnitary
  have hmid : (W : Matrix n n ℂ)ᴴ *
      ((W : Matrix n n ℂ) *
        Matrix.of (fun j' i' => (g (hσ.isHermitian.eigenvalues j' / hρ.isHermitian.eigenvalues i') : ℂ) *
          ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) j' i') *
        (U : Matrix n n ℂ)ᴴ) * (U : Matrix n n ℂ) =
      Matrix.of (fun j' i' => (g (hσ.isHermitian.eigenvalues j' / hρ.isHermitian.eigenvalues i') : ℂ) *
        ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) j' i') := by
    calc
      _ = ((W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)) *
            Matrix.of (fun j' i' => (g (hσ.isHermitian.eigenvalues j' / hρ.isHermitian.eigenvalues i') : ℂ) *
              ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) j' i') *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [conj_mul_unitary W, conj_mul_unitary U, Matrix.one_mul, Matrix.mul_one]
  rw [hmid]
  congr 2
  ext j i
  simp [Matrix.of_apply, mul_assoc]

private lemma relModFunc_one {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) (hσ : σ.PosDef) (hρ : ρ.PosDef) (X : Matrix n n ℂ) :
    relModFunc σ ρ hσ hρ (fun _ => 1) X = X := by
  unfold relModFunc
  dsimp only
  set U := hρ.isHermitian.eigenvectorUnitary
  set W := hσ.isHermitian.eigenvectorUnitary
  have h1 : Matrix.of (fun j i => ((1 : ℝ) : ℂ) * ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) j i) =
      (W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ) := by
    ext j i; simp
  rw [h1]
  calc
    (W : Matrix n n ℂ) * ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) * (U : Matrix n n ℂ)ᴴ
      = ((W : Matrix n n ℂ) * (W : Matrix n n ℂ)ᴴ) * X * ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = X := by rw [unitary_mul_conj W, unitary_mul_conj U, Matrix.one_mul, Matrix.mul_one]

private lemma relModFunc_add_const {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) (hσ : σ.PosDef) (hρ : ρ.PosDef) (t : ℝ) (X : Matrix n n ℂ) :
    relModFunc σ ρ hσ hρ (fun x => x + t) X = relMod σ ρ hρ X + (t : ℂ) • X := by
  unfold relModFunc relMod
  dsimp only
  set U := hρ.isHermitian.eigenvectorUnitary
  set W := hσ.isHermitian.eigenvectorUnitary
  set lam := hρ.isHermitian.eigenvalues
  set mu := hσ.isHermitian.eigenvalues
  have hσEq : σ = (W : Matrix n n ℂ) * Matrix.diagonal (fun j => (mu j : ℂ)) * (W : Matrix n n ℂ)ᴴ :=
    herm_eq_unitary_diag hσ.isHermitian
  have hρInv : matPow ρ hρ (-1) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((lam i : ℂ))⁻¹) * (U : Matrix n n ℂ)ᴴ := by
    unfold matPow
    congr 2; congr 1; funext i; exact matPow_neg_one_diag_entry ρ hρ i
  have hTerm1 : σ * X * matPow ρ hρ (-1) =
      (W : Matrix n n ℂ) *
        Matrix.of (fun j i => ((mu j / lam i : ℝ) : ℂ) * ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) j i) *
        (U : Matrix n n ℂ)ᴴ := by
    conv_lhs => rw [hσEq, hρInv]
    have hM : Matrix.diagonal (fun j => (mu j : ℂ)) * ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) *
        Matrix.diagonal (fun i => ((lam i : ℂ))⁻¹) =
        Matrix.of (fun j i => ((mu j / lam i : ℝ) : ℂ) * ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) j i) := by
      ext j i
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Complex.ofReal_div]
      ring
    calc
      (W : Matrix n n ℂ) * Matrix.diagonal (fun j => (mu j : ℂ)) * (W : Matrix n n ℂ)ᴴ * X *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((lam i : ℂ))⁻¹) * (U : Matrix n n ℂ)ᴴ)
        = (W : Matrix n n ℂ) *
            (Matrix.diagonal (fun j => (mu j : ℂ)) * ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) *
              Matrix.diagonal (fun i => ((lam i : ℂ))⁻¹)) *
            (U : Matrix n n ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hM]
  have hTerm2 : (t : ℂ) • X =
      (W : Matrix n n ℂ) *
        Matrix.of (fun j i => (t : ℂ) * ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) j i) *
        (U : Matrix n n ℂ)ᴴ := by
    have h1 : Matrix.of (fun j i => (t : ℂ) * ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) j i) =
        (t : ℂ) • ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) := by ext j i; simp
    rw [h1, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      X = ((W : Matrix n n ℂ) * (W : Matrix n n ℂ)ᴴ) * X * ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) := by
          rw [unitary_mul_conj W, unitary_mul_conj U, Matrix.one_mul, Matrix.mul_one]
      _ = (W : Matrix n n ℂ) * ((W : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
  rw [hTerm1, hTerm2, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext j i
  simp [Matrix.add_apply, add_mul]

private lemma trace_unitary_conj_inner {n : Type*} [Fintype n] [DecidableEq n]
    (U W : Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    (((W : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ)ᴴ *
      ((W : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᴴ)).trace = (Aᴴ * B).trace := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    ((U : Matrix n n ℂ) * (Aᴴ * (W : Matrix n n ℂ)ᴴ) * ((W : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᴴ)).trace
      = ((U : Matrix n n ℂ) * (Aᴴ * ((W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)) * B) * (U : Matrix n n ℂ)ᴴ).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((U : Matrix n n ℂ) * (Aᴴ * B) * (U : Matrix n n ℂ)ᴴ).trace := by
          rw [conj_mul_unitary W, Matrix.mul_one]
    _ = ((U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * (Aᴴ * B))).trace :=
          Matrix.trace_mul_comm _ _
    _ = (((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * (Aᴴ * B)).trace := by
          rw [Matrix.mul_assoc]
    _ = (Aᴴ * B).trace := by rw [conj_mul_unitary U, Matrix.one_mul]

private lemma hsInner_relModFunc {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) (hσ : σ.PosDef) (hρ : ρ.PosDef)
    (f g : ℝ → ℝ) (X Y : Matrix n n ℂ) :
    hsInner (relModFunc σ ρ hσ hρ f X) (relModFunc σ ρ hσ hρ g Y) =
      ∑ i : n, ∑ j : n,
        ((f (hσ.isHermitian.eigenvalues j / hρ.isHermitian.eigenvalues i) *
          g (hσ.isHermitian.eigenvalues j / hρ.isHermitian.eigenvalues i) : ℝ) : ℂ) *
        star (((hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X *
          (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) j i) *
        ((hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ * Y *
          (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) j i := by
  unfold hsInner relModFunc
  dsimp only
  rw [trace_unitary_conj_inner hρ.isHermitian.eigenvectorUnitary hσ.isHermitian.eigenvectorUnitary]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma hsInner_relModFunc_w {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) (hσ : σ.PosDef) (hρ : ρ.PosDef) (f : ℝ → ℝ) :
    let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
    let W : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
    let lam := hρ.isHermitian.eigenvalues
    let mu := hσ.isHermitian.eigenvalues
    (hsInner (matPow ρ hρ (1 / 2)) (relModFunc σ ρ hσ hρ f (matPow ρ hρ (1 / 2)))).re =
      ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i * f (mu j / lam i) := by
  intro U W lam mu
  have h1 := hsInner_relModFunc σ ρ hσ hρ (fun _ => 1) f (matPow ρ hρ (1 / 2)) (matPow ρ hρ (1 / 2))
  rw [relModFunc_one] at h1
  rw [h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hEntry : (Wᴴ * matPow ρ hρ (1 / 2) * U) j i =
      (Wᴴ * U) j i * (Real.sqrt (lam i) : ℂ) := by
    have hPow : matPow ρ hρ (1 / 2) =
        U * Matrix.diagonal (fun k => (Real.sqrt (lam k) : ℂ)) * Uᴴ := by
      unfold matPow
      congr 2; congr 1; funext k
      have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast]
      exact matPow_half_diag_entry ρ hρ k
    rw [hPow]
    have hsimp : Wᴴ * (U * Matrix.diagonal (fun k => (Real.sqrt (lam k) : ℂ)) * Uᴴ) * U =
        (Wᴴ * U) * Matrix.diagonal (fun k => (Real.sqrt (lam k) : ℂ)) := by
      calc
        Wᴴ * (U * Matrix.diagonal (fun k => (Real.sqrt (lam k) : ℂ)) * Uᴴ) * U
          = (Wᴴ * U) * Matrix.diagonal (fun k => (Real.sqrt (lam k) : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = (Wᴴ * U) * Matrix.diagonal (fun k => (Real.sqrt (lam k) : ℂ)) := by
              rw [conj_mul_unitary hρ.isHermitian.eigenvectorUnitary, Matrix.mul_one]
    rw [hsimp, Matrix.mul_diagonal]
  change (((1 * f (mu j / lam i) : ℝ) : ℂ) * star ((Wᴴ * matPow ρ hρ (1 / 2) * U) j i) *
      (Wᴴ * matPow ρ hρ (1 / 2) * U) j i).re = _
  rw [hEntry, one_mul]
  have hConj : (Wᴴ * U) j i = star ((Uᴴ * W) i j) := by
    have hH : (Uᴴ * W)ᴴ = Wᴴ * U := by
      simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hConj, star_mul', star_star]
  have hStarSq : star (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ) = (lam i : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hρ.eigenvalues_pos i).le]
  have hNormSq : (Uᴴ * W) i j * star ((Uᴴ * W) i j) = (Complex.normSq ((Uᴴ * W) i j) : ℂ) :=
    Complex.mul_conj _
  have hReord :
      (f (mu j / lam i) : ℂ) * ((Uᴴ * W) i j * star (Real.sqrt (lam i) : ℂ)) *
        (star ((Uᴴ * W) i j) * (Real.sqrt (lam i) : ℂ)) =
      ((Complex.normSq ((Uᴴ * W) i j) * lam i * f (mu j / lam i) : ℝ) : ℂ) := by
    calc
      _ = ((Uᴴ * W) i j * star ((Uᴴ * W) i j)) *
            (star (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ)) *
            (f (mu j / lam i) : ℂ) := by ring
      _ = (Complex.normSq ((Uᴴ * W) i j) : ℂ) * (lam i : ℂ) * (f (mu j / lam i) : ℂ) := by
            rw [hNormSq, hStarSq]
      _ = _ := by push_cast; ring
  rw [hReord, Complex.ofReal_re]

private lemma unitary_row_normSq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (U W : Matrix.unitaryGroup n ℂ) (i : n) :
    ∑ j : n, Complex.normSq (((U : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)) i j) = 1 := by
  set M : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)
  have hUnit : M * Mᴴ = 1 := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      (U : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ) * ((W : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ))
        = (U : Matrix n n ℂ)ᴴ * ((W : Matrix n n ℂ) * (W : Matrix n n ℂ)ᴴ) * (U : Matrix n n ℂ) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conj W, Matrix.mul_one, conj_mul_unitary U]
  have hRe := congrArg Complex.re (show (M * Mᴴ) i i = 1 by rw [hUnit]; simp)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hRe
  rw [← hRe]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private lemma relEntropy_eq_spectral_sum {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
    let W : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
    let lam := hρ.isHermitian.eigenvalues
    let mu := hσ.isHermitian.eigenvalues
    relEntropy ρ σ =
      ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i * (-Real.log (mu j / lam i)) := by
  intro U W lam mu
  have hUHU : Uᴴ * U = 1 := conj_mul_unitary hρ.isHermitian.eigenvectorUnitary
  have hRowSum : ∀ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) = 1 := fun i =>
    unitary_row_normSq_sum hρ.isHermitian.eigenvectorUnitary hσ.isHermitian.eigenvectorUnitary i
  have hρEq : ρ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := herm_eq_unitary_diag hρ.isHermitian
  have hLogρ : matLog ρ = U * Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * Uᴴ :=
    dite_eq_left hρ.isHermitian
  have hLogσ : matLog σ = W * Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Wᴴ :=
    dite_eq_left hσ.isHermitian
  have hTr1 : (ρ * matLog ρ).trace.re = ∑ i : n, lam i * Real.log (lam i) := by
    have hProd : ρ * matLog ρ =
        U * Matrix.diagonal (fun i => ((lam i * Real.log (lam i) : ℝ) : ℂ)) * Uᴴ := by
      rw [hLogρ]
      conv_lhs => rw [hρEq]
      calc
        U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (Real.log (lam i) : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((lam i * Real.log (lam i) : ℝ) : ℂ)) * Uᴴ := by
              rw [hUHU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; congr 1; funext i; simp
    rw [hProd, Matrix.trace_mul_cycle, hUHU, Matrix.one_mul, Matrix.trace_diagonal]
    simp
  have hTr2 : (ρ * matLog σ).trace.re =
      ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * (lam i * Real.log (mu j)) := by
    set M : Matrix n n ℂ := Uᴴ * W
    have hCyc : (ρ * matLog σ).trace =
        (Matrix.diagonal (fun i => (lam i : ℂ)) * M *
          Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Mᴴ).trace := by
      rw [hLogσ]
      conv_lhs => rw [hρEq]
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ *
            (W * Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Wᴴ)).trace
          = (U * (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * W) *
              Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Wᴴ)).trace := by
                simp only [Matrix.mul_assoc]
        _ = ((Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * W) *
              Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * Wᴴ) * U).trace :=
                Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hCyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hNorm : M i j * star (M i j) = (Complex.normSq (M i j) : ℂ) := Complex.mul_conj _
    have hRe : (lam i : ℂ) * M i j * (Real.log (mu j) : ℂ) * star (M i j) =
        ((Complex.normSq (M i j) * (lam i * Real.log (mu j)) : ℝ) : ℂ) := by
      calc
        _ = (M i j * star (M i j)) * ((lam i * Real.log (mu j) : ℝ) : ℂ) := by push_cast; ring
        _ = _ := by rw [hNorm]; push_cast; ring
    rw [hRe, Complex.ofReal_re]
  have hLin : relEntropy ρ σ = (ρ * matLog ρ).trace.re - (ρ * matLog σ).trace.re := by
    unfold relEntropy; rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [hLin, hTr1, hTr2]
  have hExp1 : (∑ i : n, lam i * Real.log (lam i)) =
      ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * (lam i * Real.log (lam i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hRowSum i, one_mul]
  rw [hExp1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_div (ne_of_gt (hσ.eigenvalues_pos j)) (ne_of_gt (hρ.eigenvalues_pos i))]
  ring

private lemma relModFunc_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) (hσ : σ.PosDef) (hρ : ρ.PosDef)
    (f : ℝ → ℝ) (X Y : Matrix n n ℂ) (p q : n) :
    let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
    let W : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
    let lam := hρ.isHermitian.eigenvalues
    let mu := hσ.isHermitian.eigenvalues
    (relModFunc σ ρ hσ hρ f X * Y) p q =
      ∑ j : n, ∑ i : n,
        (f (mu j / lam i) : ℂ) * (W p j * ((Wᴴ * X * U) j i * (Uᴴ * Y) i q)) := by
  intro U W lam mu
  set A : Matrix n n ℂ := Wᴴ * X * U
  set B : Matrix n n ℂ := Uᴴ * Y
  have hAssoc : relModFunc σ ρ hσ hρ f X * Y =
      (W * Matrix.of fun j i => (f (mu j / lam i) : ℂ) * A j i) * B := by
    unfold relModFunc
    dsimp only
    simp only [A, B, Matrix.mul_assoc]
    rfl
  rw [hAssoc]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma relModFunc_inv_sqrt_mul {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) (hσ : σ.PosDef) (hρ : ρ.PosDef) :
    relModFunc σ ρ hσ hρ (fun x => (Real.sqrt x)⁻¹) (matPow ρ hρ (1 / 2)) * matPow ρ hρ (-1 / 2) =
      matPow σ hσ (-1 / 2) * matPow ρ hρ (1 / 2) := by
  set U := hρ.isHermitian.eigenvectorUnitary
  set W := hσ.isHermitian.eigenvectorUnitary
  set lam := hρ.isHermitian.eigenvalues
  set mu := hσ.isHermitian.eigenvalues
  have hPowρHalf : matPow ρ hρ (1 / 2) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    unfold matPow; congr 2; congr 1; funext i
    have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]; exact matPow_half_diag_entry ρ hρ i
  have hPowρNegHalf : matPow ρ hρ (-1 / 2) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℂ))⁻¹) * (U : Matrix n n ℂ)ᴴ := by
    unfold matPow; congr 2; congr 1; funext i
    have hcast : (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]; exact matPow_neg_half_diag_entry ρ hρ i
  have hPowσNegHalf : matPow σ hσ (-1 / 2) =
      (W : Matrix n n ℂ) * Matrix.diagonal (fun j => ((Real.sqrt (mu j) : ℂ))⁻¹) * (W : Matrix n n ℂ)ᴴ := by
    unfold matPow; congr 2; congr 1; funext j
    have hcast : (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]; exact matPow_neg_half_diag_entry σ hσ j
  unfold relModFunc
  dsimp only
  have hMid : (W : Matrix n n ℂ)ᴴ * matPow ρ hρ (1 / 2) * (U : Matrix n n ℂ) =
      ((W : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ)) := by
    rw [hPowρHalf]
    calc
      (W : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ)) *
          (U : Matrix n n ℂ)ᴴ) * (U : Matrix n n ℂ)
        = ((W : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [conj_mul_unitary U, Matrix.mul_one]
  rw [hMid, hPowρNegHalf, hPowσNegHalf, hPowρHalf]
  have hLHS :
      (W : Matrix n n ℂ) *
          Matrix.of (fun j i => (((Real.sqrt (mu j / lam i))⁻¹ : ℝ) : ℂ) *
            (((W : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
              Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ))) j i) *
          (U : Matrix n n ℂ)ᴴ *
        ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℂ))⁻¹) * (U : Matrix n n ℂ)ᴴ) =
      (W : Matrix n n ℂ) *
        (Matrix.of (fun j i => (((Real.sqrt (mu j / lam i))⁻¹ : ℝ) : ℂ) *
            (((W : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
              Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ))) j i) *
          Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℂ))⁻¹)) *
        (U : Matrix n n ℂ)ᴴ := by
    calc
      _ = (W : Matrix n n ℂ) *
            Matrix.of (fun j i => (((Real.sqrt (mu j / lam i))⁻¹ : ℝ) : ℂ) *
              (((W : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
                Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ))) j i) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℂ))⁻¹) * (U : Matrix n n ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
      _ = _ := by rw [conj_mul_unitary U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hRHS :
      (W : Matrix n n ℂ) * Matrix.diagonal (fun j => ((Real.sqrt (mu j) : ℂ))⁻¹) * (W : Matrix n n ℂ)ᴴ *
        ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      (W : Matrix n n ℂ) *
        (Matrix.diagonal (fun j => ((Real.sqrt (mu j) : ℂ))⁻¹) *
          ((W : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ))) *
        (U : Matrix n n ℂ)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hLHS, hRHS]
  congr 2
  ext j i
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  have hLpos : 0 < lam i := hρ.eigenvalues_pos i
  have hMpos : 0 < mu j := hσ.eigenvalues_pos j
  have hSqDiv : (Real.sqrt (mu j / lam i))⁻¹ = (Real.sqrt (mu j))⁻¹ * Real.sqrt (lam i) := by
    rw [Real.sqrt_div hMpos.le, inv_div, div_eq_mul_inv, mul_comm]
  have hLne : (Real.sqrt (lam i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hLpos))
  rw [hSqDiv]
  push_cast
  have hInvMul : (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hLne
  calc
    (Real.sqrt (mu j) : ℂ)⁻¹ * (Real.sqrt (lam i) : ℂ) *
        (((W : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) j i * (Real.sqrt (lam i) : ℂ)) *
        (Real.sqrt (lam i) : ℂ)⁻¹
      = (Real.sqrt (mu j) : ℂ)⁻¹ * (((W : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) j i) *
          (Real.sqrt (lam i) : ℂ) * ((Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ)⁻¹) := by ring
    _ = _ := by rw [hInvMul, mul_one]

/-- Key resolvent contraction inequality for every `t > 0` and every CPTP Kraus channel `Φ`. -/
private lemma resolvent_contraction_ineq
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΦρ : (krausChannel K ρ).PosDef) (hΦσ : (krausChannel K σ).PosDef)
    {t : ℝ} (ht : 0 < t) :
    let w := matPow ρ hρ (1 / 2)
    let v := matPow (krausChannel K ρ) hΦρ (1 / 2)
    let AtInv := relModFunc σ ρ hσ hρ (fun x => (x + t)⁻¹) w
    let BtInv := relModFunc (krausChannel K σ) (krausChannel K ρ) hΦσ hΦρ (fun x => (x + t)⁻¹) v
    let Zt := BtInv * matPow (krausChannel K ρ) hΦρ (-1 / 2)
    (hsInner v BtInv).re ≤ (hsInner w AtInv).re ∧
    ((hsInner v BtInv).re = (hsInner w AtInv).re →
      0 < (hsInner v BtInv).re →
      krausAdjoint K Zt = AtInv * matPow ρ hρ (-1 / 2) ∧
      (∀ a : Fin k, Zt * K a = K a * krausAdjoint K Zt) ∧
      (∀ a : Fin k, Ztᴴ * K a = K a * (krausAdjoint K Zt)ᴴ)) := by
  intro w v AtInv BtInv Zt
  set Φρ := krausChannel K ρ
  set Φσ := krausChannel K σ
  let V : Matrix m m ℂ → Matrix n n ℂ :=
    fun Y => krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)) * w
  have hWh : wᴴ = w := by
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    change (matPow ρ hρ (1 / 2))ᴴ = matPow ρ hρ (1 / 2)
    rw [hc]; exact matPow_real_conjTranspose' ρ hρ (1 / 2)
  have hVh : vᴴ = v := by
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    change (matPow Φρ hΦρ (1 / 2))ᴴ = matPow Φρ hΦρ (1 / 2)
    rw [hc]; exact matPow_real_conjTranspose' Φρ hΦρ (1 / 2)
  have hVinvH : (matPow Φρ hΦρ (-1 / 2))ᴴ = matPow Φρ hΦρ (-1 / 2) := by
    have hc : (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hc]; exact matPow_real_conjTranspose' Φρ hΦρ (-(1 / 2))
  have hww : w * w = ρ := by
    change matPow ρ hρ (1 / 2) * matPow ρ hρ (1 / 2) = ρ
    rw [← matPow_add']; have : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
    rw [this, matPow_one']
  have hvv : v * v = Φρ := by
    change matPow Φρ hΦρ (1 / 2) * matPow Φρ hΦρ (1 / 2) = Φρ
    rw [← matPow_add']; have : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
    rw [this, matPow_one']
  have hΦρInv : matPow Φρ hΦρ (-1 / 2) * matPow Φρ hΦρ (-1 / 2) = matPow Φρ hΦρ (-1) := by
    rw [← matPow_add']; congr 1; ring
  have hΦρMul : Φρ * matPow Φρ hΦρ (-1 / 2) = v := by
    calc
      Φρ * matPow Φρ hΦρ (-1 / 2) = matPow Φρ hΦρ 1 * matPow Φρ hΦρ (-1 / 2) := by rw [matPow_one']
      _ = matPow Φρ hΦρ (1 + -1 / 2) := (matPow_add' Φρ hΦρ 1 (-1 / 2)).symm
      _ = v := by congr 1; ring
  have hρMulInv : w * matPow ρ hρ (-1) * w = 1 := by
    calc
      w * matPow ρ hρ (-1) * w = matPow ρ hρ (1 / 2 + -1) * matPow ρ hρ (1 / 2) := by
        rw [matPow_add']
      _ = matPow ρ hρ (1 / 2 + -1 + 1 / 2) := (matPow_add' ρ hρ _ _).symm
      _ = 1 := by
        have : (1 / 2 : ℂ) + -1 + 1 / 2 = 0 := by ring
        rw [this, matPow_zero']
  have hAdjTrace : ∀ (X : Matrix n n ℂ) (Y : Matrix m m ℂ),
      (X * krausAdjoint K Y).trace = (krausChannel K X * Y).trace := by
    intro X Y
    simp only [krausAdjoint, krausChannel, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      (X * ((K a)ᴴ * Y * K a)).trace = (((X * (K a)ᴴ) * Y) * K a).trace := by
        simp only [Matrix.mul_assoc]
      _ = (K a * ((X * (K a)ᴴ) * Y)).trace := Matrix.trace_mul_comm _ _
      _ = ((K a * X * (K a)ᴴ) * Y).trace := by simp only [Matrix.mul_assoc]
  -- (1) Adjoint identity `⟨V Y, w⟩_HS = ⟨Y, v⟩_HS`
  have hVadj : ∀ Y : Matrix m m ℂ, hsInner (V Y) w = hsInner Y v := by
    intro Y
    unfold hsInner V
    simp only [Matrix.conjTranspose_mul, hWh, Matrix.mul_assoc]
    have hAdjH : (krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))ᴴ =
        krausAdjoint K (matPow Φρ hΦρ (-1 / 2) * Yᴴ) := by
      simp only [krausAdjoint, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hVinvH, Matrix.mul_assoc]
    rw [hAdjH]
    calc
      (w * (krausAdjoint K (matPow Φρ hΦρ (-1 / 2) * Yᴴ) * w)).trace
        = ((w * krausAdjoint K (matPow Φρ hΦρ (-1 / 2) * Yᴴ)) * w).trace := by
            rw [Matrix.mul_assoc]
      _ = (w * (w * krausAdjoint K (matPow Φρ hΦρ (-1 / 2) * Yᴴ))).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((w * w) * krausAdjoint K (matPow Φρ hΦρ (-1 / 2) * Yᴴ)).trace := by
            rw [Matrix.mul_assoc]
      _ = (Φρ * (matPow Φρ hΦρ (-1 / 2) * Yᴴ)).trace := by rw [hww, hAdjTrace]
      _ = ((Φρ * matPow Φρ hΦρ (-1 / 2)) * Yᴴ).trace := by rw [Matrix.mul_assoc]
      _ = (Yᴴ * (Φρ * matPow Φρ hΦρ (-1 / 2))).trace := Matrix.trace_mul_comm _ _
      _ = (Yᴴ * v).trace := by rw [hΦρMul]
  -- (2) Contraction identity `⟨Y, Y⟩ - ⟨V Y, V Y⟩ = Tr(ρ * ∑ M_aᴴ M_a)`
  have hVnormDiff : ∀ Y : Matrix m m ℂ,
      let Z := Y * matPow Φρ hΦρ (-1 / 2)
      (hsInner Y Y).re - (hsInner (V Y) (V Y)).re =
        (ρ * ∑ a : Fin k, (Z * K a - K a * krausAdjoint K Z)ᴴ *
          (Z * K a - K a * krausAdjoint K Z)).trace.re := by
    intro Y Z
    rw [← kadison_schwarz_sos K hTP Z, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have h1 : (ρ * krausAdjoint K (Zᴴ * Z)).trace = hsInner Y Y := by
      rw [hAdjTrace]
      simp only [hsInner, Z, Matrix.conjTranspose_mul, hVinvH]
      have hInv2 : matPow Φρ hΦρ (-1 / 2) * Φρ * matPow Φρ hΦρ (-1 / 2) = 1 := by
        calc
          matPow Φρ hΦρ (-1 / 2) * Φρ * matPow Φρ hΦρ (-1 / 2)
            = matPow Φρ hΦρ (-1 / 2) * matPow Φρ hΦρ 1 * matPow Φρ hΦρ (-1 / 2) := by rw [matPow_one']
          _ = matPow Φρ hΦρ (-1 / 2 + 1 + -1 / 2) := by rw [← matPow_add', ← matPow_add']
          _ = 1 := by
            have h0 : (-1 / 2 : ℂ) + 1 + -1 / 2 = 0 := by ring
            rw [h0, matPow_zero']
      calc
        (Φρ * (matPow Φρ hΦρ (-1 / 2) * Yᴴ * (Y * matPow Φρ hΦρ (-1 / 2)))).trace
          = ((Φρ * matPow Φρ hΦρ (-1 / 2) * (Yᴴ * Y)) * matPow Φρ hΦρ (-1 / 2)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (matPow Φρ hΦρ (-1 / 2) * (Φρ * matPow Φρ hΦρ (-1 / 2) * (Yᴴ * Y))).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((matPow Φρ hΦρ (-1 / 2) * Φρ * matPow Φρ hΦρ (-1 / 2)) * (Yᴴ * Y)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Yᴴ * Y).trace := by rw [hInv2, Matrix.one_mul]
    have h2 : (ρ * ((krausAdjoint K Z)ᴴ * krausAdjoint K Z)).trace = hsInner (V Y) (V Y) := by
      simp only [hsInner, V, Z, Matrix.conjTranspose_mul, hWh]
      calc
        (ρ * ((krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))ᴴ *
            krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))).trace
          = (w * (w * ((krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))ᴴ *
              krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2))))).trace := by
                rw [← hww, Matrix.mul_assoc]
        _ = ((w * ((krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))ᴴ *
              krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))) * w).trace :=
                Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1, h2]
  -- (3) Relative modular contraction `⟨Y, Δ_Φ Y⟩ - ⟨V Y, Δ (V Y)⟩ = Tr(σ * ∑ N_aᴴ N_a)`
  have hVmodDiff : ∀ Y : Matrix m m ℂ,
      let Z := Y * matPow Φρ hΦρ (-1 / 2)
      (hsInner Y (relMod Φσ Φρ hΦρ Y)).re - (hsInner (V Y) (relMod σ ρ hρ (V Y))).re =
        (σ * ∑ a : Fin k, (Zᴴ * K a - K a * krausAdjoint K Zᴴ)ᴴ *
          (Zᴴ * K a - K a * krausAdjoint K Zᴴ)).trace.re := by
    intro Y Z
    rw [← kadison_schwarz_sos K hTP Zᴴ, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have h1 : (σ * krausAdjoint K (Z * Zᴴ)).trace = hsInner Y (relMod Φσ Φρ hΦρ Y) := by
      rw [hAdjTrace]
      simp only [hsInner, relMod, Z, Matrix.conjTranspose_mul, hVinvH]
      calc
        (Φσ * (Y * matPow Φρ hΦρ (-1 / 2) * (matPow Φρ hΦρ (-1 / 2) * Yᴴ))).trace
          = ((Φσ * Y * (matPow Φρ hΦρ (-1 / 2) * matPow Φρ hΦρ (-1 / 2))) * Yᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Yᴴ * (Φσ * Y * matPow Φρ hΦρ (-1))).trace := by
              rw [hΦρInv, Matrix.trace_mul_comm]
    have hAdjZH : (krausAdjoint K Zᴴ)ᴴ = krausAdjoint K Z := by
      simp only [krausAdjoint, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hAdjZ : krausAdjoint K Zᴴ = (krausAdjoint K Z)ᴴ := by
      rw [← hAdjZH, Matrix.conjTranspose_conjTranspose]
    have h2 : (σ * ((krausAdjoint K Zᴴ)ᴴ * krausAdjoint K Zᴴ)).trace =
        hsInner (V Y) (relMod σ ρ hρ (V Y)) := by
      rw [hAdjZH, hAdjZ]
      simp only [hsInner, relMod, V, Z, Matrix.conjTranspose_mul, hWh]
      calc
        (σ * (krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)) *
            (krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))ᴴ)).trace
          = ((σ * krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2))) *
              (krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))ᴴ).trace := by rw [Matrix.mul_assoc]
        _ = ((krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))ᴴ *
              (σ * krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))).trace :=
                Matrix.trace_mul_comm _ _
        _ = ((krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))ᴴ *
              (σ * krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2))) *
              (w * matPow ρ hρ (-1) * w)).trace := by rw [hρMulInv, Matrix.mul_one]
        _ = (((krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))ᴴ *
              (σ * krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2))) *
              (w * matPow ρ hρ (-1))) * w).trace := by simp only [Matrix.mul_assoc]
        _ = (w * ((krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2)))ᴴ *
              (σ * krausAdjoint K (Y * matPow Φρ hΦρ (-1 / 2))) *
              (w * matPow ρ hρ (-1)))).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1, h2]
  -- (4) Combine at `Y = BtInv`
  have hBtEq : relMod Φσ Φρ hΦρ BtInv + (t : ℂ) • BtInv = v := by
    rw [← relModFunc_add_const Φσ Φρ hΦσ hΦρ t BtInv]
    change relModFunc Φσ Φρ hΦσ hΦρ (fun x => x + t)
      (relModFunc Φσ Φρ hΦσ hΦρ (fun x => (x + t)⁻¹) v) = v
    rw [relModFunc_comp]
    have hCancel : relModFunc Φσ Φρ hΦσ hΦρ (fun x => (x + t) * (x + t)⁻¹) v =
        relModFunc Φσ Φρ hΦσ hΦρ (fun _ => 1) v := by
      unfold relModFunc
      dsimp only
      congr 2; ext j i
      simp only [Matrix.of_apply]
      have hpos : 0 < hΦσ.isHermitian.eigenvalues j / hΦρ.isHermitian.eigenvalues i + t :=
        add_pos (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) ht
      rw [mul_inv_cancel₀ (ne_of_gt hpos)]
    rw [hCancel, relModFunc_one]
  set c := (hsInner v BtInv).re
  set a := (hsInner (V BtInv) (relMod σ ρ hρ (V BtInv) + (t : ℂ) • V BtInv)).re
  set b := (hsInner w AtInv).re
  have hDiff1 : 0 ≤ (hsInner BtInv BtInv).re - (hsInner (V BtInv) (V BtInv)).re := by
    rw [hVnormDiff BtInv]; exact posDef_trace_mul_sum_sq_nonneg hρ _
  have hDiff2 : 0 ≤ (hsInner BtInv (relMod Φσ Φρ hΦρ BtInv)).re -
      (hsInner (V BtInv) (relMod σ ρ hρ (V BtInv))).re := by
    rw [hVmodDiff BtInv]; exact posDef_trace_mul_sum_sq_nonneg hσ _
  have ha_le_c : a ≤ c := by
    have hRHS : (hsInner BtInv (relMod Φσ Φρ hΦρ BtInv + (t : ℂ) • BtInv)).re = c := by
      rw [hBtEq, hsInner_re_symm]
    have hLin1 : a = (hsInner (V BtInv) (relMod σ ρ hρ (V BtInv))).re +
        t * (hsInner (V BtInv) (V BtInv)).re := by
      simp only [a, hsInner, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hLin2 : (hsInner BtInv (relMod Φσ Φρ hΦρ BtInv + (t : ℂ) • BtInv)).re =
        (hsInner BtInv (relMod Φσ Φρ hΦρ BtInv)).re + t * (hsInner BtInv BtInv).re := by
      simp only [hsInner, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hRHS] at hLin2
    nlinarith
  -- Express `a`, `b`, `c` via `P = A_t^{1/2}(V BtInv)` and `Q = A_t^{-1/2} w`
  let P := relModFunc σ ρ hσ hρ (fun x => Real.sqrt (x + t)) (V BtInv)
  let Q := relModFunc σ ρ hσ hρ (fun x => (Real.sqrt (x + t))⁻¹) w
  have hPP : (hsInner P P).re = a := by
    have h1 := hsInner_relModFunc σ ρ hσ hρ (fun x => Real.sqrt (x + t))
      (fun x => Real.sqrt (x + t)) (V BtInv) (V BtInv)
    have h2 := hsInner_relModFunc σ ρ hσ hρ (fun _ => 1) (fun x => x + t) (V BtInv) (V BtInv)
    rw [relModFunc_one, relModFunc_add_const] at h2
    have heq : hsInner P P = hsInner (V BtInv) (relMod σ ρ hρ (V BtInv) + (t : ℂ) • V BtInv) := by
      rw [h1, h2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hpos : 0 ≤ hσ.isHermitian.eigenvalues j / hρ.isHermitian.eigenvalues i + t :=
        (add_pos (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht).le
      rw [Real.mul_self_sqrt hpos, one_mul]
    exact congrArg Complex.re heq
  have hQQ : (hsInner Q Q).re = b := by
    have h1 := hsInner_relModFunc σ ρ hσ hρ (fun x => (Real.sqrt (x + t))⁻¹)
      (fun x => (Real.sqrt (x + t))⁻¹) w w
    have h2 := hsInner_relModFunc σ ρ hσ hρ (fun _ => 1) (fun x => (x + t)⁻¹) w w
    rw [relModFunc_one] at h2
    have heq : hsInner Q Q = hsInner w AtInv := by
      rw [h1, h2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hpos : 0 ≤ hσ.isHermitian.eigenvalues j / hρ.isHermitian.eigenvalues i + t :=
        (add_pos (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht).le
      rw [← mul_inv, Real.mul_self_sqrt hpos, one_mul]
    exact congrArg Complex.re heq
  have hPQ : (hsInner P Q).re = c := by
    have h1 := hsInner_relModFunc σ ρ hσ hρ (fun x => Real.sqrt (x + t))
      (fun x => (Real.sqrt (x + t))⁻¹) (V BtInv) w
    have h2 := hsInner_relModFunc σ ρ hσ hρ (fun _ => 1) (fun _ => 1) (V BtInv) w
    rw [relModFunc_one, relModFunc_one] at h2
    have heq : hsInner P Q = hsInner (V BtInv) w := by
      rw [h1, h2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hpos : 0 < hσ.isHermitian.eigenvalues j / hρ.isHermitian.eigenvalues i + t :=
        add_pos (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht
      rw [mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpos)), one_mul]
    rw [heq, hVadj BtInv, hsInner_re_symm]
  have hc_nonneg : 0 ≤ c := by
    rw [show c = (hsInner v BtInv).re from rfl, hsInner_relModFunc_w Φσ Φρ hΦσ hΦρ]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (hΦρ.eigenvalues_pos i).le)
        (inv_nonneg.mpr (add_pos (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) ht).le)
  have hb_nonneg : 0 ≤ b := by rw [← hQQ]; exact hsInner_self_re_nonneg Q
  have hCS : c ^ 2 ≤ a * b := by
    rw [← hPQ, ← hPP, ← hQQ]
    exact hsInner_cauchy_schwarz P Q
  have hc_le_b : c ≤ b := by
    by_cases hc0 : c = 0
    · rw [hc0]; exact hb_nonneg
    · have hcPos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
      nlinarith
  refine ⟨hc_le_b, fun hEq hcPos => ?_⟩
  have ha_eq_c : a = c := by nlinarith
  -- Equality forces `P = Q` and both Kadison-Schwarz traces to vanish
  have hPQeq : P = Q := by
    have h0 : (hsInner (((1 : ℝ) : ℂ) • P - Q) (((1 : ℝ) : ℂ) • P - Q)).re = 0 := by
      rw [hsInner_sub_self_re]
      simp only [hPP, hPQ, hQQ, ha_eq_c, hEq]
      ring
    have hsub := (hsInner_self_re_eq_zero_iff _).mp h0
    simp only [Complex.ofReal_one, one_smul, sub_eq_zero] at hsub
    exact hsub
  have hVeq : V BtInv = AtInv := by
    have hApp := congrArg (relModFunc σ ρ hσ hρ (fun x => (Real.sqrt (x + t))⁻¹)) hPQeq
    simp only [P, Q, relModFunc_comp] at hApp
    have hL : relModFunc σ ρ hσ hρ (fun x => (Real.sqrt (x + t))⁻¹ * Real.sqrt (x + t)) (V BtInv) =
        V BtInv := by
      have h1 : relModFunc σ ρ hσ hρ (fun x => (Real.sqrt (x + t))⁻¹ * Real.sqrt (x + t)) (V BtInv) =
          relModFunc σ ρ hσ hρ (fun _ => 1) (V BtInv) := by
        unfold relModFunc; dsimp only; congr 2; ext j i
        simp only [Matrix.of_apply]
        have hpos : 0 < hσ.isHermitian.eigenvalues j / hρ.isHermitian.eigenvalues i + t :=
          add_pos (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht
        rw [inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpos))]
      rw [h1, relModFunc_one]
    have hR : relModFunc σ ρ hσ hρ (fun x => (Real.sqrt (x + t))⁻¹ * (Real.sqrt (x + t))⁻¹) w = AtInv := by
      unfold relModFunc AtInv; dsimp only; congr 2; ext j i
      simp only [Matrix.of_apply]
      have hpos : 0 ≤ hσ.isHermitian.eigenvalues j / hρ.isHermitian.eigenvalues i + t :=
        (add_pos (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht).le
      rw [← mul_inv, Real.mul_self_sqrt hpos]
    rw [hL, hR] at hApp
    exact hApp
  have hAdjZt : krausAdjoint K Zt = AtInv * matPow ρ hρ (-1 / 2) := by
    have hInv : w * matPow ρ hρ (-1 / 2) = 1 := by
      change matPow ρ hρ (1 / 2) * matPow ρ hρ (-1 / 2) = 1
      rw [← matPow_add']
      have h0 : (1 / 2 : ℂ) + -1 / 2 = 0 := by ring
      rw [h0, matPow_zero']
    calc
      krausAdjoint K Zt = krausAdjoint K Zt * (w * matPow ρ hρ (-1 / 2)) := by rw [hInv, Matrix.mul_one]
      _ = V BtInv * matPow ρ hρ (-1 / 2) := by simp only [V, Zt, Φρ, Matrix.mul_assoc]
      _ = AtInv * matPow ρ hρ (-1 / 2) := by rw [hVeq]
  have hKS1 : (hsInner BtInv BtInv).re - (hsInner (V BtInv) (V BtInv)).re = 0 := by
    have hLin1 : a = (hsInner (V BtInv) (relMod σ ρ hρ (V BtInv))).re +
        t * (hsInner (V BtInv) (V BtInv)).re := by
      simp only [a, hsInner, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hLin2 : c = (hsInner BtInv (relMod Φσ Φρ hΦρ BtInv)).re + t * (hsInner BtInv BtInv).re := by
      have hRHS : (hsInner BtInv (relMod Φσ Φρ hΦρ BtInv + (t : ℂ) • BtInv)).re = c := by
        rw [hBtEq, hsInner_re_symm]
      rw [← hRHS]
      simp only [hsInner, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    nlinarith
  have hKS2 : (hsInner BtInv (relMod Φσ Φρ hΦρ BtInv)).re -
      (hsInner (V BtInv) (relMod σ ρ hρ (V BtInv))).re = 0 := by
    have hLin1 : a = (hsInner (V BtInv) (relMod σ ρ hρ (V BtInv))).re +
        t * (hsInner (V BtInv) (V BtInv)).re := by
      simp only [a, hsInner, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hLin2 : c = (hsInner BtInv (relMod Φσ Φρ hΦρ BtInv)).re + t * (hsInner BtInv BtInv).re := by
      have hRHS : (hsInner BtInv (relMod Φσ Φρ hΦρ BtInv + (t : ℂ) • BtInv)).re = c := by
        rw [hBtEq, hsInner_re_symm]
      rw [← hRHS]
      simp only [hsInner, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    nlinarith
  rw [hVnormDiff BtInv] at hKS1
  rw [hVmodDiff BtInv] at hKS2
  have hInt1 := (posDef_trace_mul_sum_sq_eq_zero_iff hρ _).mp hKS1
  have hInt2 := (posDef_trace_mul_sum_sq_eq_zero_iff hσ _).mp hKS2
  refine ⟨hAdjZt, fun a => sub_eq_zero.mp (hInt1 a), fun a => ?_⟩
  have hAdjZH : krausAdjoint K Ztᴴ = (krausAdjoint K Zt)ᴴ := by
    simp only [krausAdjoint, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← hAdjZH]
  exact sub_eq_zero.mp (hInt2 a)

private lemma scalar_log_integral {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, ((a + t)⁻¹ - (1 + t)⁻¹) = Real.log ((a + R) / (1 + R)) - Real.log a := by
  have hDeriv : ∀ t ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun x => Real.log (a + x) - Real.log (1 + x)) ((a + t)⁻¹ - (1 + t)⁻¹) t := by
    intro t ht
    rw [uIcc_of_le hR] at ht
    have ht0 : 0 ≤ t := ht.1
    have h1 : HasDerivAt (fun x => Real.log (a + x)) ((a + t)⁻¹) t := by
      have ha1 : HasDerivAt (fun x : ℝ => a + x) 1 t := (hasDerivAt_id t).const_add a
      simpa using ha1.log (ne_of_gt (by linarith))
    have h2 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + t)⁻¹) t := by
      have h11 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      simpa using h11.log (ne_of_gt (by linarith))
    exact h1.sub h2
  have hCont : ContinuousOn (fun t : ℝ => (a + t)⁻¹ - (1 + t)⁻¹) (Icc 0 R) :=
    ((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
        dsimp only [Pi.add_apply, id_eq]; exact ne_of_gt (by linarith [ht.1])).sub
      ((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
        dsimp only [Pi.add_apply, id_eq]; exact ne_of_gt (by linarith [ht.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable_of_Icc hR)]
  have hR1 : 0 < 1 + R := by linarith
  have hRa : 0 < a + R := by linarith
  rw [add_zero, add_zero, Real.log_one, sub_zero, Real.log_div (ne_of_gt hRa) (ne_of_gt hR1)]

private lemma tendsto_log_ratio_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => Real.log ((a + R) / (1 + R)) - Real.log a) atTop (𝓝 (-Real.log a)) := by
  have hInv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hRatio : Tendsto (fun R : ℝ => (a + R) / (1 + R)) atTop (𝓝 (1 : ℝ)) := by
    have hNum : Tendsto (fun R : ℝ => a * R⁻¹ + 1) atTop (𝓝 (1 : ℝ)) := by
      simpa using (hInv.const_mul a).add tendsto_const_nhds
    have hDen : Tendsto (fun R : ℝ => R⁻¹ + 1) atTop (𝓝 (1 : ℝ)) := by
      simpa using hInv.add tendsto_const_nhds
    have hDiv : Tendsto (fun R : ℝ => (a * R⁻¹ + 1) / (R⁻¹ + 1)) atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto ((fun R : ℝ => a * R⁻¹ + 1) / fun R : ℝ => R⁻¹ + 1) atTop (𝓝 ((1 : ℝ) / 1)) :=
        hNum.div hDen (by norm_num : (1 : ℝ) ≠ 0)
      rw [div_one] at h0
      exact h0.congr fun _ => rfl
    refine hDiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hRne : R ≠ 0 := ne_of_gt hR
    have h1ne : 1 + R ≠ 0 := ne_of_gt (by linarith)
    field_simp [hRne, h1ne]
  have hLog : Tendsto (fun R : ℝ => Real.log ((a + R) / (1 + R))) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hRatio
  rw [Real.log_one] at hLog
  simpa using hLog.sub_const (Real.log a)

private lemma scalar_inv_sqrt_integral {a ε R : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεR : ε ≤ R) :
    ∫ t in ε..R, (Real.sqrt t)⁻¹ * (a + t)⁻¹ =
      2 * (Real.sqrt a)⁻¹ * (Real.arctan (Real.sqrt (R / a)) - Real.arctan (Real.sqrt (ε / a))) := by
  have hDeriv : ∀ t ∈ uIcc ε R,
      HasDerivAt (fun x => 2 * (Real.sqrt a)⁻¹ * Real.arctan (Real.sqrt (x / a)))
        ((Real.sqrt t)⁻¹ * (a + t)⁻¹) t := by
    intro t ht
    rw [uIcc_of_le hεR] at ht
    have htpos : 0 < t := lt_of_lt_of_le hε ht.1
    have hta : 0 < t / a := div_pos htpos ha
    have h1 : HasDerivAt (fun x => x / a) (1 / a) t := (hasDerivAt_id t).div_const a
    have h2 : HasDerivAt (fun x => Real.sqrt (x / a))
        ((1 / a) / (2 * Real.sqrt (t / a))) t := h1.sqrt (ne_of_gt hta)
    have h3 : HasDerivAt (fun x => Real.arctan (Real.sqrt (x / a)))
        ((1 + (Real.sqrt (t / a)) ^ 2)⁻¹ * ((1 / a) / (2 * Real.sqrt (t / a)))) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (Real.sqrt (t / a))).comp t h2
    have h4 := h3.const_mul (2 * (Real.sqrt a)⁻¹)
    refine h4.congr_deriv ?_
    rw [Real.sq_sqrt hta.le, Real.sqrt_div htpos.le]
    have hane : a ≠ 0 := ne_of_gt ha
    have htne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr htpos)
    have hsane : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    have hatne : a + t ≠ 0 := ne_of_gt (by linarith)
    have h1ta : 1 + t / a = (a + t) / a := by field_simp [hane]
    rw [h1ta]
    field_simp [hane, htne, hsane, hatne]
  have hCont : ContinuousOn (fun t : ℝ => (Real.sqrt t)⁻¹ * (a + t)⁻¹) (Icc ε R) :=
    ((Real.continuous_sqrt.continuousOn).inv₀ fun t ht =>
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hε ht.1))).mul
      ((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
        dsimp only [Pi.add_apply, id_eq]; exact ne_of_gt (by linarith [ht.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable_of_Icc hεR)]
  ring

private lemma tendsto_inv_sqrt_integral_nat {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun N : ℕ =>
        2 * (Real.sqrt a)⁻¹ *
          (Real.arctan (Real.sqrt (((N : ℝ) + 1) / a)) -
            Real.arctan (Real.sqrt (((((N : ℝ) + 1)⁻¹)) / a))))
      atTop (𝓝 (Real.pi * (Real.sqrt a)⁻¹)) := by
  have hInvNat : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hSmall : Tendsto (fun N : ℕ => Real.arctan (Real.sqrt ((((N : ℝ) + 1)⁻¹) / a)))
      atTop (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto (fun N : ℕ => (((N : ℝ) + 1)⁻¹) / a) atTop (𝓝 (0 : ℝ)) := by
      simpa using hInvNat.div_const a
    have h1 := (Real.continuous_arctan.comp Real.continuous_sqrt).continuousAt.tendsto.comp h0
    simpa [Function.comp_def, Real.sqrt_zero, Real.arctan_zero] using h1
  have hLarge : Tendsto (fun N : ℕ => Real.arctan (Real.sqrt (((N : ℝ) + 1) / a)))
      atTop (𝓝 (Real.pi / 2)) := by
    have h0 : Tendsto (fun N : ℕ => a * ((N : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa using hInvNat.const_mul a
    have h1 := (Real.continuous_arctan.comp Real.continuous_sqrt).continuousAt.tendsto.comp h0
    have h2 : Tendsto (fun N : ℕ => Real.pi / 2 - Real.arctan (Real.sqrt (a * ((N : ℝ) + 1)⁻¹)))
        atTop (𝓝 (Real.pi / 2)) := by
      simpa [Function.comp_def, Real.sqrt_zero, Real.arctan_zero] using tendsto_const_nhds.sub h1
    refine h2.congr fun N => ?_
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hsqPos : 0 < Real.sqrt (a * ((N : ℝ) + 1)⁻¹) := Real.sqrt_pos.mpr (by positivity)
    rw [← Real.arctan_inv_of_pos hsqPos]
    congr 1
    rw [← Real.sqrt_inv, mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
  have hSub : Tendsto (fun N : ℕ =>
      Real.arctan (Real.sqrt (((N : ℝ) + 1) / a)) -
        Real.arctan (Real.sqrt ((((N : ℝ) + 1)⁻¹) / a)))
      atTop (𝓝 (Real.pi / 2)) := by
    simpa using hLarge.sub hSmall
  have hMul := hSub.const_mul (2 * (Real.sqrt a)⁻¹)
  convert hMul using 2
  ring

private lemma continuousOn_nonneg_of_pos {f : ℝ → ℝ}
    (hCont : ContinuousOn f (Icc 0 1)) (hPos : ∀ t : ℝ, 0 < t → 0 ≤ f t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  rcases lt_or_eq_of_le ht with hgt | rfl
  · exact hPos t hgt
  · by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp hCont 0 ⟨le_rfl, by norm_num⟩ (-f 0 / 2) (by linarith)
    let s₀ := min (δ / 2) (1 / 2)
    have hs₀pos : 0 < s₀ := lt_min (by linarith) (by norm_num)
    have hs₀Icc : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀pos.le, (min_le_right _ _).trans (by norm_num)⟩
    have hs₀dist : dist s₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs₀pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hclose := hδ s₀ hs₀Icc hs₀dist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith [hPos s₀ hs₀pos]

private lemma relModFunc_inv_sqrt_cont_and_tendsto
    {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) (hσ : σ.PosDef) (hρ : ρ.PosDef) (p q : n) :
    let X : ℝ → Matrix n n ℂ :=
      fun t => relModFunc σ ρ hσ hρ (fun x => (x + t)⁻¹) (matPow ρ hρ (1 / 2)) * matPow ρ hρ (-1 / 2)
    (∀ N : ℕ, ContinuousOn (fun t : ℝ => ((Real.sqrt t)⁻¹ : ℝ) • X t p q)
      (Icc (((N : ℝ) + 1)⁻¹) ((N : ℝ) + 1))) ∧
    Tendsto (fun N : ℕ => ∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1),
        ((Real.sqrt t)⁻¹ : ℝ) • X t p q)
      atTop (𝓝 ((Real.pi : ℂ) * (matPow σ hσ (-1 / 2) * matPow ρ hρ (1 / 2)) p q)) := by
  intro X
  set U : Matrix n n ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set W : Matrix n n ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set lam := hρ.isHermitian.eigenvalues
  set mu := hσ.isHermitian.eigenvalues
  set coeff : n → n → ℂ := fun j i =>
    W p j * ((Wᴴ * matPow ρ hρ (1 / 2) * U) j i * (Uᴴ * matPow ρ hρ (-1 / 2)) i q)
  have hEntry : ∀ t : ℝ, X t p q =
      ∑ j : n, ∑ i : n, (((mu j / lam i + t)⁻¹ : ℝ) : ℂ) * coeff j i := fun t =>
    relModFunc_mul_apply σ ρ hσ hρ (fun x => (x + t)⁻¹) (matPow ρ hρ (1 / 2)) (matPow ρ hρ (-1 / 2)) p q
  constructor
  · intro N
    have hε : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hEq : (fun t : ℝ => ((Real.sqrt t)⁻¹ : ℝ) • X t p q) =
        fun t => ((Real.sqrt t)⁻¹ : ℝ) • ∑ j : n, ∑ i : n,
          (((mu j / lam i + t)⁻¹ : ℝ) : ℂ) * coeff j i :=
      funext fun t => by rw [hEntry t]
    rw [hEq]
    refine ContinuousOn.smul
      ((Real.continuous_sqrt.continuousOn).inv₀ fun t ht =>
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hε ht.1)))
      (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun i _ =>
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
            dsimp only [Pi.add_apply, id_eq]
            exact ne_of_gt (add_pos (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i))
              (lt_of_lt_of_le hε ht.1)))).mul continuousOn_const)
  · have hMentry : (matPow σ hσ (-1 / 2) * matPow ρ hρ (1 / 2)) p q =
        ∑ j : n, ∑ i : n, (((Real.sqrt (mu j / lam i))⁻¹ : ℝ) : ℂ) * coeff j i := by
      rw [← relModFunc_inv_sqrt_mul σ ρ hσ hρ]
      exact relModFunc_mul_apply σ ρ hσ hρ (fun x => (Real.sqrt x)⁻¹)
        (matPow ρ hρ (1 / 2)) (matPow ρ hρ (-1 / 2)) p q
    rw [hMentry, Finset.mul_sum]
    have hEqInt : ∀ N : ℕ,
        (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • X t p q) =
        ∑ j : n, ∑ i : n,
          ((2 * (Real.sqrt (mu j / lam i))⁻¹ *
              (Real.arctan (Real.sqrt (((N : ℝ) + 1) / (mu j / lam i))) -
                Real.arctan (Real.sqrt ((((N : ℝ) + 1)⁻¹) / (mu j / lam i)))) : ℝ) : ℂ) *
            coeff j i := by
      intro N
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hε : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := inv_pos.mpr hNpos
      have hεR : ((N : ℝ) + 1)⁻¹ ≤ (N : ℝ) + 1 := by
        have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        exact (inv_le_one_of_one_le₀ hge1).trans hge1
      have hfn : (fun t : ℝ => ((Real.sqrt t)⁻¹ : ℝ) • X t p q) =
          fun t => ∑ j : n, ∑ i : n,
            (((Real.sqrt t)⁻¹ * (mu j / lam i + t)⁻¹ : ℝ) : ℂ) * coeff j i := by
        funext t
        rw [hEntry t, Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      have hIntTerm : ∀ j i : n, IntervalIntegrable
          (fun t : ℝ => (((Real.sqrt t)⁻¹ * (mu j / lam i + t)⁻¹ : ℝ) : ℂ) * coeff j i)
          volume (((N : ℝ) + 1)⁻¹) ((N : ℝ) + 1) := fun j i =>
        ((Complex.continuous_ofReal.comp_continuousOn
          (((Real.continuous_sqrt.continuousOn).inv₀ fun t ht =>
              ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hε ht.1))).mul
            ((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
              dsimp only [Pi.add_apply, id_eq]
              exact ne_of_gt (add_pos (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i))
                (lt_of_lt_of_le hε ht.1))))).mul continuousOn_const).intervalIntegrable_of_Icc hεR
      have hIntOuter : ∀ j : n, IntervalIntegrable
          (fun t : ℝ => ∑ i : n, (((Real.sqrt t)⁻¹ * (mu j / lam i + t)⁻¹ : ℝ) : ℂ) * coeff j i)
          volume (((N : ℝ) + 1)⁻¹) ((N : ℝ) + 1) := fun j => by
        have hEq : (fun t : ℝ => ∑ i : n, (((Real.sqrt t)⁻¹ * (mu j / lam i + t)⁻¹ : ℝ) : ℂ) * coeff j i) =
            ∑ i : n, fun t : ℝ => (((Real.sqrt t)⁻¹ * (mu j / lam i + t)⁻¹ : ℝ) : ℂ) * coeff j i := by
          funext t; simp [Finset.sum_apply]
        rw [hEq]
        exact IntervalIntegrable.sum Finset.univ fun i _ => hIntTerm j i
      rw [hfn, intervalIntegral.integral_finsetSum fun j _ => hIntOuter j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum fun i _ => hIntTerm j i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
        scalar_inv_sqrt_integral (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) hε hεR]
    simp_rw [hEqInt]
    refine tendsto_finsetSum _ fun j _ => ?_
    rw [Finset.mul_sum]
    refine tendsto_finsetSum _ fun i _ => ?_
    have hT := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_sqrt_integral_nat (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)))).mul_const
        (coeff j i)
    simpa only [Function.comp_apply, Complex.ofReal_mul, mul_assoc, lam, mu] using hT

private lemma data_processing_ineq_only
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΦρ : (krausChannel K ρ).PosDef) (hΦσ : (krausChannel K σ).PosDef) :
    relEntropy (krausChannel K ρ) (krausChannel K σ) ≤ relEntropy ρ σ := by
  set Φρ := krausChannel K ρ
  set Φσ := krausChannel K σ
  set U : Matrix n n ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set W : Matrix n n ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set lam := hρ.isHermitian.eigenvalues
  set mu := hσ.isHermitian.eigenvalues
  set U' : Matrix m m ℂ := (hΦρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  set W' : Matrix m m ℂ := (hΦσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  set lam' := hΦρ.isHermitian.eigenvalues
  set mu' := hΦσ.isHermitian.eigenvalues
  have hTraceEq : Φρ.trace.re = ρ.trace.re := by
    have hTr : Φρ.trace = ρ.trace := by
      simp only [Φρ, krausChannel, Matrix.trace_sum]
      calc
        ∑ j : Fin k, (K j * ρ * (K j)ᴴ).trace
          = ∑ j : Fin k, ((K j)ᴴ * (K j * ρ)).trace :=
              Finset.sum_congr rfl fun j _ => Matrix.trace_mul_comm _ _
        _ = ((∑ j : Fin k, (K j)ᴴ * K j) * ρ).trace := by
              simp only [Matrix.mul_assoc, Finset.sum_mul, Matrix.trace_sum]
        _ = ρ.trace := by rw [hTP, Matrix.one_mul]
    rw [hTr]
  have hRowSum : ∀ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) = 1 := fun i =>
    unitary_row_normSq_sum hρ.isHermitian.eigenvectorUnitary hσ.isHermitian.eigenvectorUnitary i
  have hRowSum' : ∀ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) = 1 := fun i =>
    unitary_row_normSq_sum hΦρ.isHermitian.eigenvectorUnitary hΦσ.isHermitian.eigenvectorUnitary i
  have hTrρ : ρ.trace.re = ∑ i : n, lam i := by
    conv_lhs => rw [herm_eq_unitary_diag hρ.isHermitian]
    rw [Matrix.trace_mul_cycle, conj_mul_unitary hρ.isHermitian.eigenvectorUnitary,
      Matrix.one_mul, Matrix.trace_diagonal]
    simp [lam]
  have hTrΦρ : Φρ.trace.re = ∑ i : m, lam' i := by
    conv_lhs => rw [herm_eq_unitary_diag hΦρ.isHermitian]
    rw [Matrix.trace_mul_cycle, conj_mul_unitary hΦρ.isHermitian.eigenvectorUnitary,
      Matrix.one_mul, Matrix.trace_diagonal]
    simp [lam']
  let g1 : ℝ → ℝ := fun t => ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i * (mu j / lam i + t)⁻¹
  let g2 : ℝ → ℝ := fun t => ∑ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) * lam' i * (mu' j / lam' i + t)⁻¹
  have hg1C : ∀ R : ℝ, 0 ≤ R → ContinuousOn g1 (Icc 0 R) := fun R _ =>
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
        dsimp only [Pi.add_apply, id_eq]
        exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht.1))
  have hg2C : ∀ R : ℝ, 0 ≤ R → ContinuousOn g2 (Icc 0 R) := fun R _ =>
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
        dsimp only [Pi.add_apply, id_eq]
        exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) ht.1))
  have hDiffNonneg0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g1 t - g2 t :=
    continuousOn_nonneg_of_pos ((hg1C 1 (by norm_num)).sub (hg2C 1 (by norm_num))) fun t ht => by
      have hIneq := (resolvent_contraction_ineq K hTP hρ hσ hΦρ hΦσ ht).1
      rw [hsInner_relModFunc_w σ ρ hσ hρ, hsInner_relModFunc_w Φσ Φρ hΦσ hΦρ] at hIneq
      exact sub_nonneg.mpr hIneq
  let DIn : ℝ → ℝ := fun R =>
    ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i *
      (Real.log ((mu j / lam i + R) / (1 + R)) - Real.log (mu j / lam i))
  let DOut : ℝ → ℝ := fun R =>
    ∑ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) * lam' i *
      (Real.log ((mu' j / lam' i + R) / (1 + R)) - Real.log (mu' j / lam' i))
  have hDiffGe : ∀ R : ℝ, 0 ≤ R → 0 ≤ DIn R - DOut R := by
    intro R hR
    have h1Cont : ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Icc 0 R) :=
      (continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
        dsimp only [Pi.add_apply, id_eq]; exact ne_of_gt (by linarith [ht.1])
    have hEqInt : ∫ t in (0 : ℝ)..R, (g1 t - g2 t) = DIn R - DOut R := by
      have hSub : (fun t => g1 t - g2 t) =
          fun t => (g1 t - ρ.trace.re * (1 + t)⁻¹) - (g2 t - Φρ.trace.re * (1 + t)⁻¹) := by
        funext t; rw [hTraceEq]; ring
      have hInt1 : ∫ t in (0 : ℝ)..R, (g1 t - ρ.trace.re * (1 + t)⁻¹) = DIn R := by
        have hSplit : (fun t : ℝ => g1 t - ρ.trace.re * (1 + t)⁻¹) =
            fun t => ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i *
              ((mu j / lam i + t)⁻¹ - (1 + t)⁻¹) := by
          funext t
          simp only [g1, hTrρ]
          have hExp : (∑ i : n, lam i) * (1 + t)⁻¹ =
              ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i * (1 + t)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul, hRowSum i, one_mul]
          rw [hExp, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hSplit, intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [intervalIntegral.integral_const_mul,
              scalar_log_integral (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) hR]
          · intro j _
            exact (continuousOn_const.mul
              (((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
                dsimp only [Pi.add_apply, id_eq]
                exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht.1)).sub
                h1Cont)).intervalIntegrable_of_Icc hR
        · intro i _
          exact (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
            (((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
              dsimp only [Pi.add_apply, id_eq]
              exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht.1)).sub
              h1Cont)).intervalIntegrable_of_Icc hR
      have hInt2 : ∫ t in (0 : ℝ)..R, (g2 t - Φρ.trace.re * (1 + t)⁻¹) = DOut R := by
        have hSplit : (fun t : ℝ => g2 t - Φρ.trace.re * (1 + t)⁻¹) =
            fun t => ∑ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) * lam' i *
              ((mu' j / lam' i + t)⁻¹ - (1 + t)⁻¹) := by
          funext t
          simp only [g2, hTrΦρ]
          have hExp : (∑ i : m, lam' i) * (1 + t)⁻¹ =
              ∑ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) * lam' i * (1 + t)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul, hRowSum' i, one_mul]
          rw [hExp, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hSplit, intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [intervalIntegral.integral_const_mul,
              scalar_log_integral (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) hR]
          · intro j _
            exact (continuousOn_const.mul
              (((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
                dsimp only [Pi.add_apply, id_eq]
                exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) ht.1)).sub
                h1Cont)).intervalIntegrable_of_Icc hR
        · intro i _
          exact (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
            (((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
              dsimp only [Pi.add_apply, id_eq]
              exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) ht.1)).sub
              h1Cont)).intervalIntegrable_of_Icc hR
      have hI1 : IntervalIntegrable (fun t : ℝ => g1 t - ρ.trace.re * (1 + t)⁻¹) volume 0 R :=
        ((hg1C R hR).sub (continuousOn_const.mul h1Cont)).intervalIntegrable_of_Icc hR
      have hI2 : IntervalIntegrable (fun t : ℝ => g2 t - Φρ.trace.re * (1 + t)⁻¹) volume 0 R :=
        ((hg2C R hR).sub (continuousOn_const.mul h1Cont)).intervalIntegrable_of_Icc hR
      rw [hSub, intervalIntegral.integral_sub hI1 hI2, hInt1, hInt2]
    rw [← hEqInt]
    exact intervalIntegral.integral_nonneg hR fun t ht => hDiffNonneg0 t ht.1
  have hL1 : Tendsto DIn atTop (𝓝 (relEntropy ρ σ)) := by
    rw [relEntropy_eq_spectral_sum hρ hσ]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_log_ratio_atTop (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i))).const_mul _
  have hL2 : Tendsto DOut atTop (𝓝 (relEntropy Φρ Φσ)) := by
    rw [relEntropy_eq_spectral_sum hΦρ hΦσ]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_log_ratio_atTop (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i))).const_mul _
  have hge0 : 0 ≤ relEntropy ρ σ - relEntropy Φρ Φσ :=
    ge_of_tendsto (hL1.sub hL2) (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR => hDiffGe R hR)
  linarith

private lemma data_processing_and_petz_iff
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΦρ : (krausChannel K ρ).PosDef) (hΦσ : (krausChannel K σ).PosDef) :
    relEntropy (krausChannel K ρ) (krausChannel K σ) ≤ relEntropy ρ σ ∧
    (relEntropy (krausChannel K ρ) (krausChannel K σ) = relEntropy ρ σ ↔
      petzChannel K σ hσ hΦσ (krausChannel K ρ) = ρ) := by
  set Φρ := krausChannel K ρ
  set Φσ := krausChannel K σ
  set w := matPow ρ hρ (1 / 2)
  set v := matPow Φρ hΦρ (1 / 2)
  set U : Matrix n n ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set W : Matrix n n ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set lam := hρ.isHermitian.eigenvalues
  set mu := hσ.isHermitian.eigenvalues
  set U' : Matrix m m ℂ := (hΦρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  set W' : Matrix m m ℂ := (hΦσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  set lam' := hΦρ.isHermitian.eigenvalues
  set mu' := hΦσ.isHermitian.eigenvalues
  have hTraceEq : Φρ.trace.re = ρ.trace.re := by
    have hTr : Φρ.trace = ρ.trace := by
      simp only [Φρ, krausChannel, Matrix.trace_sum]
      calc
        ∑ a : Fin k, (K a * ρ * (K a)ᴴ).trace
          = ∑ a : Fin k, ((K a)ᴴ * (K a * ρ)).trace :=
              Finset.sum_congr rfl fun a _ => Matrix.trace_mul_comm _ _
        _ = ((∑ a : Fin k, (K a)ᴴ * K a) * ρ).trace := by
              simp only [Matrix.mul_assoc, Finset.sum_mul, Matrix.trace_sum]
        _ = ρ.trace := by rw [hTP, Matrix.one_mul]
    rw [hTr]
  have hRowSum : ∀ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) = 1 := fun i =>
    unitary_row_normSq_sum hρ.isHermitian.eigenvectorUnitary hσ.isHermitian.eigenvectorUnitary i
  have hRowSum' : ∀ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) = 1 := fun i =>
    unitary_row_normSq_sum hΦρ.isHermitian.eigenvectorUnitary hΦσ.isHermitian.eigenvectorUnitary i
  have hTrρ : ρ.trace.re = ∑ i : n, lam i := by
    conv_lhs => rw [herm_eq_unitary_diag hρ.isHermitian]
    rw [Matrix.trace_mul_cycle, conj_mul_unitary hρ.isHermitian.eigenvectorUnitary,
      Matrix.one_mul, Matrix.trace_diagonal]
    simp [lam]
  have hTrΦρ : Φρ.trace.re = ∑ i : m, lam' i := by
    conv_lhs => rw [herm_eq_unitary_diag hΦρ.isHermitian]
    rw [Matrix.trace_mul_cycle, conj_mul_unitary hΦρ.isHermitian.eigenvectorUnitary,
      Matrix.one_mul, Matrix.trace_diagonal]
    simp [lam']
  let gIn : ℝ → ℝ := fun t => (hsInner w (relModFunc σ ρ hσ hρ (fun x => (x + t)⁻¹) w)).re
  let gOut : ℝ → ℝ := fun t => (hsInner v (relModFunc Φσ Φρ hΦσ hΦρ (fun x => (x + t)⁻¹) v)).re
  have hgInEq : ∀ t : ℝ, gIn t =
      ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i * (mu j / lam i + t)⁻¹ :=
    fun t => hsInner_relModFunc_w σ ρ hσ hρ (fun x => (x + t)⁻¹)
  have hgOutEq : ∀ t : ℝ, gOut t =
      ∑ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) * lam' i * (mu' j / lam' i + t)⁻¹ :=
    fun t => hsInner_relModFunc_w Φσ Φρ hΦσ hΦρ (fun x => (x + t)⁻¹)
  have hgInCont : ∀ R : ℝ, 0 ≤ R → ContinuousOn gIn (Icc 0 R) := fun R _ => by
    have hEq : gIn = fun t => ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i * (mu j / lam i + t)⁻¹ :=
      funext hgInEq
    rw [hEq]
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
        dsimp only [Pi.add_apply, id_eq]
        exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht.1))
  have hgOutCont : ∀ R : ℝ, 0 ≤ R → ContinuousOn gOut (Icc 0 R) := fun R _ => by
    have hEq : gOut = fun t => ∑ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) * lam' i * (mu' j / lam' i + t)⁻¹ :=
      funext hgOutEq
    rw [hEq]
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
        dsimp only [Pi.add_apply, id_eq]
        exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) ht.1))
  -- Exact closed-form integral of `gIn(t) - gOut(t)` on `[0, R]`
  let DIn : ℝ → ℝ := fun R =>
    ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i *
      (Real.log ((mu j / lam i + R) / (1 + R)) - Real.log (mu j / lam i))
  let DOut : ℝ → ℝ := fun R =>
    ∑ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) * lam' i *
      (Real.log ((mu' j / lam' i + R) / (1 + R)) - Real.log (mu' j / lam' i))
  have hIntDiff : ∀ R : ℝ, 0 ≤ R →
      ∫ t in (0 : ℝ)..R, (gIn t - gOut t) = DIn R - DOut R := by
    intro R hR
    have hSub : (fun t => gIn t - gOut t) =
        fun t => (gIn t - ρ.trace.re * (1 + t)⁻¹) - (gOut t - Φρ.trace.re * (1 + t)⁻¹) := by
      funext t; rw [hTraceEq]; ring
    have h1Cont : ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Icc 0 R) :=
      (continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
        dsimp only [Pi.add_apply, id_eq]; exact ne_of_gt (by linarith [ht.1])
    have hIntIn : ∫ t in (0 : ℝ)..R, (gIn t - ρ.trace.re * (1 + t)⁻¹) = DIn R := by
      have hSplit : (fun t : ℝ => gIn t - ρ.trace.re * (1 + t)⁻¹) =
          fun t => ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i *
            ((mu j / lam i + t)⁻¹ - (1 + t)⁻¹) := by
        funext t
        rw [hgInEq t, hTrρ]
        have hExp : (∑ i : n, lam i) * (1 + t)⁻¹ =
            ∑ i : n, ∑ j : n, Complex.normSq ((Uᴴ * W) i j) * lam i * (1 + t)⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul, hRowSum i, one_mul]
        rw [hExp, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hSplit, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_const_mul,
            scalar_log_integral (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) hR]
        · intro j _
          exact (continuousOn_const.mul
            (((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
              dsimp only [Pi.add_apply, id_eq]
              exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht.1)).sub
              h1Cont)).intervalIntegrable_of_Icc hR
      · intro i _
        exact (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
          (((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
            dsimp only [Pi.add_apply, id_eq]
            exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i)) ht.1)).sub
            h1Cont)).intervalIntegrable_of_Icc hR
    have hIntOut : ∫ t in (0 : ℝ)..R, (gOut t - Φρ.trace.re * (1 + t)⁻¹) = DOut R := by
      have hSplit : (fun t : ℝ => gOut t - Φρ.trace.re * (1 + t)⁻¹) =
          fun t => ∑ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) * lam' i *
            ((mu' j / lam' i + t)⁻¹ - (1 + t)⁻¹) := by
        funext t
        rw [hgOutEq t, hTrΦρ]
        have hExp : (∑ i : m, lam' i) * (1 + t)⁻¹ =
            ∑ i : m, ∑ j : m, Complex.normSq ((U'ᴴ * W') i j) * lam' i * (1 + t)⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul, hRowSum' i, one_mul]
        rw [hExp, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hSplit, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_const_mul,
            scalar_log_integral (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) hR]
        · intro j _
          exact (continuousOn_const.mul
            (((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
              dsimp only [Pi.add_apply, id_eq]
              exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) ht.1)).sub
              h1Cont)).intervalIntegrable_of_Icc hR
      · intro i _
        exact (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
          (((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
            dsimp only [Pi.add_apply, id_eq]
            exact ne_of_gt (add_pos_of_pos_of_nonneg (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) ht.1)).sub
            h1Cont)).intervalIntegrable_of_Icc hR
    have hI1 : IntervalIntegrable (fun t : ℝ => gIn t - ρ.trace.re * (1 + t)⁻¹) volume 0 R :=
      ((hgInCont R hR).sub (continuousOn_const.mul h1Cont)).intervalIntegrable_of_Icc hR
    have hI2 : IntervalIntegrable (fun t : ℝ => gOut t - Φρ.trace.re * (1 + t)⁻¹) volume 0 R :=
      ((hgOutCont R hR).sub (continuousOn_const.mul h1Cont)).intervalIntegrable_of_Icc hR
    rw [hSub, intervalIntegral.integral_sub hI1 hI2, hIntIn, hIntOut]
  have hDiffNonneg : ∀ t : ℝ, 0 < t → 0 ≤ gIn t - gOut t := fun t ht =>
    sub_nonneg.mpr (resolvent_contraction_ineq K hTP hρ hσ hΦρ hΦσ ht).1
  have hDiffNonneg0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ gIn t - gOut t :=
    continuousOn_nonneg_of_pos ((hgInCont 1 (by norm_num)).sub (hgOutCont 1 (by norm_num))) hDiffNonneg
  have hIntNonneg : ∀ R : ℝ, 0 ≤ R → 0 ≤ DIn R - DOut R := fun R hR => by
    rw [← hIntDiff R hR]
    exact intervalIntegral.integral_nonneg hR fun t ht => hDiffNonneg0 t ht.1
  have hLimIn : Tendsto DIn atTop (𝓝 (relEntropy ρ σ)) := by
    rw [relEntropy_eq_spectral_sum hρ hσ]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_log_ratio_atTop (div_pos (hσ.eigenvalues_pos j) (hρ.eigenvalues_pos i))).const_mul _
  have hLimOut : Tendsto DOut atTop (𝓝 (relEntropy Φρ Φσ)) := by
    rw [relEntropy_eq_spectral_sum hΦρ hΦσ]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_log_ratio_atTop (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i))).const_mul _
  have hLimDiff : Tendsto (fun R => DIn R - DOut R) atTop (𝓝 (relEntropy ρ σ - relEntropy Φρ Φσ)) :=
    hLimIn.sub hLimOut
  have hDPI : relEntropy Φρ Φσ ≤ relEntropy ρ σ := by
    have hge0 : 0 ≤ relEntropy ρ σ - relEntropy Φρ Φσ :=
      ge_of_tendsto hLimDiff (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR => hIntNonneg R hR)
    linarith
  refine ⟨hDPI, ?_⟩
  constructor
  · -- `D(Φ(ρ) ‖ Φ(σ)) = D(ρ ‖ σ) → ℛ(Φ(ρ)) = ρ`
    intro hEqD
    have hLim0 : Tendsto (fun R => DIn R - DOut R) atTop (𝓝 (0 : ℝ)) := by
      simpa [hEqD] using hLimDiff
    -- Monotonicity of `R ↦ ∫_0^R (gIn - gOut)` forces `DIn R - DOut R = 0` for every `R ≥ 0`
    have hIntZero : ∀ R : ℝ, 0 ≤ R → ∫ t in (0 : ℝ)..R, (gIn t - gOut t) = 0 := by
      intro R hR
      have hMono : ∀ R' : ℝ, R ≤ R' → DIn R - DOut R ≤ DIn R' - DOut R' := by
        intro R' hRR'
        have hR' : 0 ≤ R' := hR.trans hRR'
        rw [← hIntDiff R hR, ← hIntDiff R' hR']
        have hCont : ContinuousOn (fun t => gIn t - gOut t) (Icc 0 R') :=
          (hgInCont R' hR').sub (hgOutCont R' hR')
        have hSplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hCont.mono (Icc_subset_Icc le_rfl hRR') |>.intervalIntegrable_of_Icc hR)
          (hCont.mono (Icc_subset_Icc hR le_rfl) |>.intervalIntegrable_of_Icc hRR')
        have hTail : 0 ≤ ∫ t in R..R', (gIn t - gOut t) :=
          intervalIntegral.integral_nonneg hRR' fun t ht => hDiffNonneg0 t (hR.trans ht.1)
        linarith
      have hLe0 : DIn R - DOut R ≤ 0 :=
        ge_of_tendsto hLim0 (eventually_ge_atTop R |>.mono fun R' hRR' => hMono R' hRR')
      rw [hIntDiff R hR]
      exact le_antisymm hLe0 (hIntNonneg R hR)
    -- Continuity + nonnegativity + zero integral forces `gIn t = gOut t` for all `t > 0`
    have hgEq : ∀ t : ℝ, 0 < t → gOut t = gIn t := by
      intro t₀ ht₀
      by_contra hne
      have hpos : 0 < gIn t₀ - gOut t₀ := lt_of_le_of_ne (hDiffNonneg t₀ ht₀) (by
        intro h0; exact hne (by linarith))
      let R := t₀ + 1
      have hR : 0 ≤ R := by linarith
      have hCont : ContinuousOn (fun t => gIn t - gOut t) (Icc 0 R) :=
        (hgInCont R hR).sub (hgOutCont R hR)
      obtain ⟨δ, hδpos, hδ⟩ :=
        Metric.continuousOn_iff.mp hCont t₀ ⟨ht₀.le, by simp [R]⟩ ((gIn t₀ - gOut t₀) / 2) (by linarith)
      let η := min (δ / 2) (min (t₀ / 2) (1 / 2))
      have hηpos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
      have hlo : 0 ≤ t₀ - η := by
        have : η ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hhi : t₀ + η ≤ R := by
        have : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
        simp only [R]; linarith
      have hSubLe : t₀ - η ≤ t₀ + η := by linarith
      have hI1 : IntervalIntegrable (fun t => gIn t - gOut t) volume 0 (t₀ - η) :=
        (hCont.mono (Icc_subset_Icc le_rfl (hSubLe.trans hhi))).intervalIntegrable_of_Icc hlo
      have hI2 : IntervalIntegrable (fun t => gIn t - gOut t) volume (t₀ - η) (t₀ + η) :=
        (hCont.mono (Icc_subset_Icc hlo hhi)).intervalIntegrable_of_Icc hSubLe
      have hI3 : IntervalIntegrable (fun t => gIn t - gOut t) volume (t₀ + η) R :=
        (hCont.mono (Icc_subset_Icc (hlo.trans hSubLe) le_rfl)).intervalIntegrable_of_Icc hhi
      have hSplit1 := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
      have hSplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hCont.mono (Icc_subset_Icc le_rfl hhi) |>.intervalIntegrable_of_Icc (hlo.trans hSubLe)) hI3
      have hP1 : 0 ≤ ∫ t in (0 : ℝ)..(t₀ - η), (gIn t - gOut t) :=
        intervalIntegral.integral_nonneg hlo fun t ht => hDiffNonneg0 t ht.1
      have hP3 : 0 ≤ ∫ t in (t₀ + η)..R, (gIn t - gOut t) :=
        intervalIntegral.integral_nonneg hhi fun t ht => hDiffNonneg0 t ((hlo.trans hSubLe).trans ht.1)
      have hP2 : (2 * η) * ((gIn t₀ - gOut t₀) / 2) ≤ ∫ t in (t₀ - η)..(t₀ + η), (gIn t - gOut t) := by
        have hCst : ∫ _t in (t₀ - η)..(t₀ + η), ((gIn t₀ - gOut t₀) / 2) =
            (2 * η) * ((gIn t₀ - gOut t₀) / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hCst]
        refine intervalIntegral.integral_mono_on hSubLe intervalIntegrable_const hI2 fun t ht => ?_
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          have hηδ : η ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [ht.1, ht.2]
        have htIcc : t ∈ Icc (0 : ℝ) R := ⟨hlo.trans ht.1, ht.2.trans hhi⟩
        have hclose := hδ t htIcc hdist
        rw [Real.dist_eq, abs_lt] at hclose
        linarith
      have hTot := hIntZero R hR
      have hPos2 : 0 < (2 * η) * ((gIn t₀ - gOut t₀) / 2) := mul_pos (by linarith) (by linarith)
      linarith
    -- Handle empty output type `m` vs nonempty `m`
    by_cases hm : IsEmpty m
    · have hn : IsEmpty n := by
        refine ⟨fun i => ?_⟩
        have h1 : (1 : Matrix n n ℂ) i i = 1 := by simp
        rw [← hTP] at h1
        have h0 : (∑ a : Fin k, (K a)ᴴ * K a) i i = 0 := by
          simp only [Matrix.sum_apply, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => hm.elim j
        rw [h0] at h1
        exact zero_ne_one h1
      ext i j; exact hn.elim i
    · rw [not_isEmpty_iff] at hm
      obtain ⟨i₀⟩ := hm
      have hgOutPos : ∀ t : ℝ, 0 < t → 0 < gOut t := by
        intro t ht
        rw [hgOutEq t]
        have hSum1 : ∑ j : m, Complex.normSq ((U'ᴴ * W') i₀ j) = 1 := hRowSum' i₀
        have hEx : ∃ j₀ : m, 0 < Complex.normSq ((U'ᴴ * W') i₀ j₀) := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j : m, Complex.normSq ((U'ᴴ * W') i₀ j) = 0 :=
            Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (Complex.normSq_nonneg _)
          linarith
        obtain ⟨j₀, hj₀⟩ := hEx
        refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (hΦρ.eigenvalues_pos i).le)
            (inv_nonneg.mpr (add_pos (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i)) ht).le))
          ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ =>
            mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (hΦρ.eigenvalues_pos i₀).le)
              (inv_nonneg.mpr (add_pos (div_pos (hΦσ.eigenvalues_pos j) (hΦρ.eigenvalues_pos i₀)) ht).le))
            ⟨j₀, Finset.mem_univ j₀,
              mul_pos (mul_pos hj₀ (hΦρ.eigenvalues_pos i₀))
                (inv_pos.mpr (add_pos (div_pos (hΦσ.eigenvalues_pos j₀) (hΦρ.eigenvalues_pos i₀)) ht))⟩⟩
      -- For every `t > 0`, obtain exact intertwining for `Zt` and `Ztᴴ`
      let Xt : ℝ → Matrix n n ℂ :=
        fun t => relModFunc σ ρ hσ hρ (fun x => (x + t)⁻¹) (matPow ρ hρ (1 / 2)) * matPow ρ hρ (-1 / 2)
      let Yt : ℝ → Matrix m m ℂ :=
        fun t => relModFunc Φσ Φρ hΦσ hΦρ (fun x => (x + t)⁻¹) (matPow Φρ hΦρ (1 / 2)) * matPow Φρ hΦρ (-1 / 2)
      have hInterT : ∀ t : ℝ, 0 < t → ∀ a : Fin k,
          Yt t * K a = K a * Xt t ∧ (Yt t)ᴴ * K a = K a * (Xt t)ᴴ := by
        intro t ht a
        have hEq := (resolvent_contraction_ineq K hTP hρ hσ hΦρ hΦσ ht).2 (hgEq t ht) (hgOutPos t ht)
        have h1 : Yt t * K a = K a * krausAdjoint K (Yt t) := hEq.2.1 a
        have h2 : (Yt t)ᴴ * K a = K a * (krausAdjoint K (Yt t))ᴴ := hEq.2.2 a
        have h3 : krausAdjoint K (Yt t) = Xt t := hEq.1
        rw [h3] at h1 h2
        exact ⟨h1, h2⟩
      -- Integrate `t^{-1/2}` over `[1/(N+1), N+1]` entrywise and pass to `N → ∞`!
      let M_op : Matrix n n ℂ := matPow σ hσ (-1 / 2) * matPow ρ hρ (1 / 2)
      let N_op : Matrix m m ℂ := matPow Φσ hΦσ (-1 / 2) * matPow Φρ hΦρ (1 / 2)
      have hContX : ∀ (p q : n) (N : ℕ),
          ContinuousOn (fun t : ℝ => ((Real.sqrt t)⁻¹ : ℝ) • Xt t p q)
            (Icc (((N : ℝ) + 1)⁻¹) ((N : ℝ) + 1)) := fun p q N =>
        (relModFunc_inv_sqrt_cont_and_tendsto σ ρ hσ hρ p q).1 N
      have hLimX : ∀ (p q : n),
          Tendsto (fun N : ℕ => ∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1),
              ((Real.sqrt t)⁻¹ : ℝ) • Xt t p q)
            atTop (𝓝 ((Real.pi : ℂ) * M_op p q)) := fun p q =>
        (relModFunc_inv_sqrt_cont_and_tendsto σ ρ hσ hρ p q).2
      have hContY : ∀ (p q : m) (N : ℕ),
          ContinuousOn (fun t : ℝ => ((Real.sqrt t)⁻¹ : ℝ) • Yt t p q)
            (Icc (((N : ℝ) + 1)⁻¹) ((N : ℝ) + 1)) := fun p q N =>
        (relModFunc_inv_sqrt_cont_and_tendsto Φσ Φρ hΦσ hΦρ p q).1 N
      have hLimY : ∀ (p q : m),
          Tendsto (fun N : ℕ => ∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1),
              ((Real.sqrt t)⁻¹ : ℝ) • Yt t p q)
            atTop (𝓝 ((Real.pi : ℂ) * N_op p q)) := fun p q =>
        (relModFunc_inv_sqrt_cont_and_tendsto Φσ Φρ hΦσ hΦρ p q).2
      -- Intertwining in the limit: `N_op * K a = K a * M_op` and `N_opᴴ * K a = K a * M_opᴴ`
      have hPiNe : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      have hIntX_cont : ∀ (p q : n) (N : ℕ),
          IntervalIntegrable (fun t : ℝ => ((Real.sqrt t)⁻¹ : ℝ) • Xt t p q)
            volume (((N : ℝ) + 1)⁻¹) ((N : ℝ) + 1) := fun p q N => by
        have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        exact (hContX p q N).intervalIntegrable_of_Icc ((inv_le_one_of_one_le₀ hge1).trans hge1)
      have hIntY_cont : ∀ (p q : m) (N : ℕ),
          IntervalIntegrable (fun t : ℝ => ((Real.sqrt t)⁻¹ : ℝ) • Yt t p q)
            volume (((N : ℝ) + 1)⁻¹) ((N : ℝ) + 1) := fun p q N => by
        have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        exact (hContY p q N).intervalIntegrable_of_Icc ((inv_le_one_of_one_le₀ hge1).trans hge1)
      have hIntX_conj : ∀ (p q : n) (N : ℕ),
          IntervalIntegrable (fun t : ℝ => star (((Real.sqrt t)⁻¹ : ℝ) • Xt t p q))
            volume (((N : ℝ) + 1)⁻¹) ((N : ℝ) + 1) := fun p q N => by
        have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        exact (Complex.continuous_conj.comp_continuousOn (hContX p q N)).intervalIntegrable_of_Icc
          ((inv_le_one_of_one_le₀ hge1).trans hge1)
      have hIntY_conj : ∀ (p q : m) (N : ℕ),
          IntervalIntegrable (fun t : ℝ => star (((Real.sqrt t)⁻¹ : ℝ) • Yt t p q))
            volume (((N : ℝ) + 1)⁻¹) ((N : ℝ) + 1) := fun p q N => by
        have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        exact (Complex.continuous_conj.comp_continuousOn (hContY p q N)).intervalIntegrable_of_Icc
          ((inv_le_one_of_one_le₀ hge1).trans hge1)
      have hNM : ∀ a : Fin k, N_op * K a = K a * M_op := by
        intro a; ext r s
        have hSeqEq : ∀ N : ℕ,
            (∑ q : m, (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • Yt t r q) * K a q s) =
            (∑ p : n, K a r p * (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • Xt t p s)) := by
          intro N
          have hε : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          have hεR : ((N : ℝ) + 1)⁻¹ ≤ (N : ℝ) + 1 := by
            have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
            exact (inv_le_one_of_one_le₀ hge1).trans hge1
          simp_rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
          rw [← intervalIntegral.integral_finsetSum fun q _ => (hIntY_cont r q N).mul_const _,
              ← intervalIntegral.integral_finsetSum fun p _ => (hIntX_cont p s N).const_mul _]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hεR] at ht
          have htpos : 0 < t := lt_of_lt_of_le hε ht.1
          have hEqMat := congrFun (congrFun (hInterT t htpos a).1 r) s
          simp only [Matrix.mul_apply] at hEqMat
          have hL : (∑ q : m, ((Real.sqrt t)⁻¹ : ℝ) • Yt t r q * K a q s) =
              ((Real.sqrt t)⁻¹ : ℂ) * ∑ q : m, Yt t r q * K a q s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by rw [Complex.real_smul, Complex.ofReal_inv]; ring
          have hR : (∑ p : n, K a r p * ((Real.sqrt t)⁻¹ : ℝ) • Xt t p s) =
              ((Real.sqrt t)⁻¹ : ℂ) * ∑ p : n, K a r p * Xt t p s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by rw [Complex.real_smul, Complex.ofReal_inv]; ring
          rw [hL, hR, hEqMat]
        have hTL : Tendsto (fun N : ℕ =>
            ∑ q : m, (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • Yt t r q) * K a q s)
            atTop (𝓝 ((Real.pi : ℂ) * (N_op * K a) r s)) := by
          have h1 := tendsto_finsetSum Finset.univ fun q _ => (hLimY r q).mul_const (K a q s)
          convert h1 using 2
          simp only [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        have hTR : Tendsto (fun N : ℕ =>
            ∑ p : n, K a r p * (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • Xt t p s))
            atTop (𝓝 ((Real.pi : ℂ) * (K a * M_op) r s)) := by
          have h1 := tendsto_finsetSum Finset.univ fun p _ => (hLimX p s).const_mul (K a r p)
          convert h1 using 2
          simp only [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        have hEqLim := tendsto_nhds_unique hTL (hTR.congr (fun N => (hSeqEq N).symm))
        exact mul_left_cancel₀ hPiNe hEqLim
      have hNM_star : ∀ a : Fin k, N_opᴴ * K a = K a * M_opᴴ := by
        intro a; ext r s
        have hSeqEq : ∀ N : ℕ,
            (∑ q : m, star (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • Yt t q r) * K a q s) =
            (∑ p : n, K a r p * star (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • Xt t s p)) := by
          intro N
          have hε : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          have hεR : ((N : ℝ) + 1)⁻¹ ≤ (N : ℝ) + 1 := by
            have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
            exact (inv_le_one_of_one_le₀ hge1).trans hge1
          have hStarInt : ∀ (f : ℝ → ℂ),
              IntervalIntegrable f volume (((N : ℝ) + 1)⁻¹) ((N : ℝ) + 1) →
              star (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), f t) =
              ∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), star (f t) := fun f hf => by
            simpa [Complex.star_def] using
              (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf).symm
          have hLStar :
              (∑ q : m, star (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • Yt t q r) * K a q s) =
              ∑ q : m, (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), star (((Real.sqrt t)⁻¹ : ℝ) • Yt t q r)) * K a q s :=
            Finset.sum_congr rfl fun q _ => by rw [hStarInt _ (hIntY_cont q r N)]
          have hRStar :
              (∑ p : n, K a r p * star (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • Xt t s p)) =
              ∑ p : n, K a r p * (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), star (((Real.sqrt t)⁻¹ : ℝ) • Xt t s p)) :=
            Finset.sum_congr rfl fun p _ => by rw [hStarInt _ (hIntX_cont s p N)]
          rw [hLStar, hRStar]
          simp_rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
          rw [← intervalIntegral.integral_finsetSum fun q _ => (hIntY_conj q r N).mul_const _,
              ← intervalIntegral.integral_finsetSum fun p _ => (hIntX_conj s p N).const_mul _]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hεR] at ht
          have htpos : 0 < t := lt_of_lt_of_le hε ht.1
          have hEqMat := congrFun (congrFun (hInterT t htpos a).2 r) s
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hEqMat
          have hL : (∑ q : m, star (((Real.sqrt t)⁻¹ : ℝ) • Yt t q r) * K a q s) =
              ((Real.sqrt t)⁻¹ : ℂ) * ∑ q : m, star (Yt t q r) * K a q s := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]; ring
          have hR : (∑ p : n, K a r p * star (((Real.sqrt t)⁻¹ : ℝ) • Xt t s p)) =
              ((Real.sqrt t)⁻¹ : ℂ) * ∑ p : n, K a r p * star (Xt t s p) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]; ring
          rw [hL, hR, hEqMat]
        have hTL : Tendsto (fun N : ℕ =>
            ∑ q : m, star (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • Yt t q r) * K a q s)
            atTop (𝓝 ((Real.pi : ℂ) * (N_opᴴ * K a) r s)) := by
          have h1 := tendsto_finsetSum Finset.univ fun q _ =>
            (Complex.continuous_conj.continuousAt.tendsto.comp (hLimY q r)).mul_const (K a q s)
          have hLimEq : (∑ q : m, (starRingEnd ℂ) ((Real.pi : ℂ) * N_op q r) * K a q s) =
              (Real.pi : ℂ) * (N_opᴴ * K a) r s := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
              map_mul, Complex.conj_ofReal, Complex.star_def]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [← hLimEq]
          simpa only [Function.comp_apply, Complex.star_def] using h1
        have hTR : Tendsto (fun N : ℕ =>
            ∑ p : n, K a r p * star (∫ t in (((N : ℝ) + 1)⁻¹)..((N : ℝ) + 1), ((Real.sqrt t)⁻¹ : ℝ) • Xt t s p))
            atTop (𝓝 ((Real.pi : ℂ) * (K a * M_opᴴ) r s)) := by
          have h1 := tendsto_finsetSum Finset.univ fun p _ =>
            (Complex.continuous_conj.continuousAt.tendsto.comp (hLimX s p)).const_mul (K a r p)
          have hLimEq : (∑ p : n, K a r p * (starRingEnd ℂ) ((Real.pi : ℂ) * M_op s p)) =
              (Real.pi : ℂ) * (K a * M_opᴴ) r s := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
              map_mul, Complex.conj_ofReal, Complex.star_def]
            refine Finset.sum_congr rfl fun p _ => by ring
          rw [← hLimEq]
          simpa only [Function.comp_apply, Complex.star_def] using h1
        have hEqLim := tendsto_nhds_unique hTL (hTR.congr (fun N => (hSeqEq N).symm))
        exact mul_left_cancel₀ hPiNe hEqLim
      -- Combine `N_op * N_opᴴ * K a = K a * (M_op * M_opᴴ)` and invoke Petz theorem (9)!
      have hPetz :=
        Work.FiniteDimStoneConverseAndNonAmenableKMSModular.thm_kraus_cptp_petz_recovery_channel_and_sufficiency
          K hTP σ hσ hΦσ
      refine hPetz.2.2.2.2.2.2.2.2 ρ fun a => ?_
      have hMMH : M_op * M_opᴴ = matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2) := by
        have hσH : (matPow σ hσ (-1 / 2))ᴴ = matPow σ hσ (-1 / 2) := by
          have hc : (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
          rw [hc]; exact matPow_real_conjTranspose' σ hσ (-(1 / 2))
        have hρH : (matPow ρ hρ (1 / 2))ᴴ = matPow ρ hρ (1 / 2) := by
          have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hc]; exact matPow_real_conjTranspose' ρ hρ (1 / 2)
        have hww : matPow ρ hρ (1 / 2) * matPow ρ hρ (1 / 2) = ρ := by
          rw [← matPow_add']
          have hhalf : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
          rw [hhalf, matPow_one']
        simp only [M_op, Matrix.conjTranspose_mul, hσH, hρH]
        calc
          matPow σ hσ (-1 / 2) * matPow ρ hρ (1 / 2) * (matPow ρ hρ (1 / 2) * matPow σ hσ (-1 / 2))
            = matPow σ hσ (-1 / 2) * (matPow ρ hρ (1 / 2) * matPow ρ hρ (1 / 2)) * matPow σ hσ (-1 / 2) := by
                simp only [Matrix.mul_assoc]
          _ = matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2) := by rw [hww]
      have hNNH : N_op * N_opᴴ = matPow Φσ hΦσ (-1 / 2) * Φρ * matPow Φσ hΦσ (-1 / 2) := by
        have hΦσH : (matPow Φσ hΦσ (-1 / 2))ᴴ = matPow Φσ hΦσ (-1 / 2) := by
          have hc : (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
          rw [hc]; exact matPow_real_conjTranspose' Φσ hΦσ (-(1 / 2))
        have hΦρH : (matPow Φρ hΦρ (1 / 2))ᴴ = matPow Φρ hΦρ (1 / 2) := by
          have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hc]; exact matPow_real_conjTranspose' Φρ hΦρ (1 / 2)
        have hvv : matPow Φρ hΦρ (1 / 2) * matPow Φρ hΦρ (1 / 2) = Φρ := by
          rw [← matPow_add']
          have hhalf : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
          rw [hhalf, matPow_one']
        simp only [N_op, Matrix.conjTranspose_mul, hΦσH, hΦρH]
        calc
          matPow Φσ hΦσ (-1 / 2) * matPow Φρ hΦρ (1 / 2) * (matPow Φρ hΦρ (1 / 2) * matPow Φσ hΦσ (-1 / 2))
            = matPow Φσ hΦσ (-1 / 2) * (matPow Φρ hΦρ (1 / 2) * matPow Φρ hΦρ (1 / 2)) * matPow Φσ hΦσ (-1 / 2) := by
                simp only [Matrix.mul_assoc]
          _ = matPow Φσ hΦσ (-1 / 2) * Φρ * matPow Φσ hΦσ (-1 / 2) := by rw [hvv]
      rw [← hMMH, ← hNNH]
      calc
        K a * (M_op * M_opᴴ) = (K a * M_op) * M_opᴴ := by rw [← Matrix.mul_assoc]
        _ = (N_op * K a) * M_opᴴ := by rw [← hNM a]
        _ = N_op * (K a * M_opᴴ) := by rw [Matrix.mul_assoc]
        _ = N_op * (N_opᴴ * K a) := by rw [← hNM_star a]
        _ = (N_op * N_opᴴ) * K a := by rw [← Matrix.mul_assoc]
  · -- `ℛ(Φ(ρ)) = ρ → D(Φ(ρ) ‖ Φ(σ)) = D(ρ ‖ σ)` (2-line DPI in reverse!)
    intro hRec
    have hPetz :=
      Work.FiniteDimStoneConverseAndNonAmenableKMSModular.thm_kraus_cptp_petz_recovery_channel_and_sufficiency
        K hTP σ hσ hΦσ
    have hRρ : (krausChannel (petzKraus K σ hσ hΦσ) Φρ).PosDef := by
      change (petzChannel K σ hσ hΦσ Φρ).PosDef; rwa [hRec]
    have hRσ : (krausChannel (petzKraus K σ hσ hΦσ) Φσ).PosDef := by
      change (petzChannel K σ hσ hΦσ Φσ).PosDef; rwa [hPetz.2.2.2.1]
    have hRev := data_processing_ineq_only (petzKraus K σ hσ hΦσ) hPetz.1 hΦρ hΦσ hRρ hRσ
    change relEntropy (petzChannel K σ hσ hΦσ Φρ) (petzChannel K σ hσ hΦσ Φσ) ≤ relEntropy Φρ Φσ at hRev
    rw [hRec, hPetz.2.2.2.1] at hRev
    exact le_antisymm hDPI hRev

private lemma unitary_conj_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (U : Matrix.unitaryGroup n ℂ) :
    ((U : Matrix n n ℂ) * ρ * (U : Matrix n n ℂ)ᴴ).PosDef := by
  have hInj : Function.Injective (fun v : n → ℂ => v ᵥ* (U : Matrix n n ℂ)) := by
    intro x y hxy
    have h2 := congrArg (fun w : n → ℂ => w ᵥ* (U : Matrix n n ℂ)ᴴ) hxy
    simp only [Matrix.vecMul_vecMul, unitary_mul_conj U, Matrix.vecMul_one] at h2
    exact h2
  exact hρ.mul_mul_conjTranspose_same hInj

private lemma relEntropy_unitary_invariant {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) (U : Matrix.unitaryGroup n ℂ) :
    relEntropy ((U : Matrix n n ℂ) * ρ * (U : Matrix n n ℂ)ᴴ)
      ((U : Matrix n n ℂ) * σ * (U : Matrix n n ℂ)ᴴ) = relEntropy ρ σ := by
  have hLogU : ∀ {A : Matrix n n ℂ}, A.PosDef →
      matLog ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) =
        (U : Matrix n n ℂ) * matLog A * (U : Matrix n n ℂ)ᴴ := by
    intro A hA
    let V := hA.isHermitian.eigenvectorUnitary
    let UV : Matrix.unitaryGroup n ℂ := U * V
    have hUV : (UV : Matrix n n ℂ) = (U : Matrix n n ℂ) * (V : Matrix n n ℂ) := rfl
    have hUVH : (UV : Matrix n n ℂ)ᴴ = (V : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)ᴴ := by
      rw [hUV, Matrix.conjTranspose_mul]
    have hEq : (U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ =
        (UV : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
          (UV : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [herm_eq_unitary_diag hA.isHermitian]
      rw [hUVH, hUV]; simp only [Matrix.mul_assoc]; rfl
    rw [matLog_eq_of_unitary_diag (unitary_conj_posDef hA U) UV _ hEq, hUVH, hUV]
    have hLogA : matLog A = (V : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) * (V : Matrix n n ℂ)ᴴ :=
      dite_eq_left hA.isHermitian
    rw [hLogA]; simp only [Matrix.mul_assoc]
  unfold relEntropy
  rw [hLogU hρ, hLogU hσ, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hCyc : ((U : Matrix n n ℂ) * ρ * (U : Matrix n n ℂ)ᴴ *
      ((U : Matrix n n ℂ) * (matLog ρ - matLog σ) * (U : Matrix n n ℂ)ᴴ)).trace =
      (ρ * (matLog ρ - matLog σ)).trace := by
    calc
      ((U : Matrix n n ℂ) * ρ * (U : Matrix n n ℂ)ᴴ *
          ((U : Matrix n n ℂ) * (matLog ρ - matLog σ) * (U : Matrix n n ℂ)ᴴ)).trace
        = ((U : Matrix n n ℂ) * (ρ * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            (matLog ρ - matLog σ)) * (U : Matrix n n ℂ)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((U : Matrix n n ℂ) * (ρ * (matLog ρ - matLog σ)) * (U : Matrix n n ℂ)ᴴ).trace := by
            rw [conj_mul_unitary U, Matrix.mul_one]
      _ = ((U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * (ρ * (matLog ρ - matLog σ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * (ρ * (matLog ρ - matLog σ))).trace := by
            rw [Matrix.mul_assoc]
      _ = _ := by rw [conj_mul_unitary U, Matrix.one_mul]
  rw [hCyc]

private lemma kronecker_posDef {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix A A ℂ} {τ : Matrix B B ℂ} (hρ : ρ.PosDef) (hτ : τ.PosDef) :
    (Matrix.kronecker ρ τ).PosDef := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let V := hτ.isHermitian.eigenvectorUnitary
  let UV : Matrix (A × B) (A × B) ℂ := Matrix.kronecker (U : Matrix A A ℂ) (V : Matrix B B ℂ)
  have hUVH : UVᴴ = Matrix.kronecker (U : Matrix A A ℂ)ᴴ (V : Matrix B B ℂ)ᴴ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [UV, Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, star_mul']
  have hUV_mul : UV * UVᴴ = 1 := by
    rw [hUVH]
    dsimp only [UV, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, unitary_mul_conj U, unitary_mul_conj V,
      Matrix.one_kronecker_one]
  have hInj : Function.Injective (fun v : A × B → ℂ => v ᵥ* UV) := by
    intro x y hxy
    have h2 := congrArg (fun w : A × B → ℂ => w ᵥ* UVᴴ) hxy
    simp only [Matrix.vecMul_vecMul, hUV_mul, Matrix.vecMul_one] at h2
    exact h2
  have hDiag : (Matrix.diagonal fun p : A × B =>
      ((hρ.isHermitian.eigenvalues p.1 * hτ.isHermitian.eigenvalues p.2 : ℝ) : ℂ)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro p
    exact Complex.pos_iff.mpr ⟨mul_pos (hρ.eigenvalues_pos p.1) (hτ.eigenvalues_pos p.2), rfl⟩
  have hEq : Matrix.kronecker ρ τ =
      UV * Matrix.diagonal (fun p : A × B =>
        ((hρ.isHermitian.eigenvalues p.1 * hτ.isHermitian.eigenvalues p.2 : ℝ) : ℂ)) * UVᴴ := by
    have hDiagK : Matrix.kronecker
          (Matrix.diagonal fun a => (hρ.isHermitian.eigenvalues a : ℂ))
          (Matrix.diagonal fun b => (hτ.isHermitian.eigenvalues b : ℂ)) =
        Matrix.diagonal (fun p : A × B =>
          ((hρ.isHermitian.eigenvalues p.1 * hτ.isHermitian.eigenvalues p.2 : ℝ) : ℂ)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
        simp [Matrix.kronecker, Matrix.kroneckerMap_apply, h1, h2]
    rw [← hDiagK, hUVH]
    conv_lhs => rw [herm_eq_unitary_diag hρ.isHermitian, herm_eq_unitary_diag hτ.isHermitian]
    dsimp only [UV, Matrix.kronecker]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  rw [hEq]
  exact hDiag.mul_mul_conjTranspose_same hInj

private lemma matLog_kronecker {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix A A ℂ} {τ : Matrix B B ℂ} (hρ : ρ.PosDef) (hτ : τ.PosDef) :
    matLog (Matrix.kronecker ρ τ) =
      Matrix.kronecker (matLog ρ) (1 : Matrix B B ℂ) +
        Matrix.kronecker (1 : Matrix A A ℂ) (matLog τ) := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let V := hτ.isHermitian.eigenvectorUnitary
  have hUV_mem : Matrix.kronecker (U : Matrix A A ℂ) (V : Matrix B B ℂ) ∈
      Matrix.unitaryGroup (A × B) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hH : (Matrix.kronecker (U : Matrix A A ℂ) (V : Matrix B B ℂ))ᴴ =
        Matrix.kronecker (U : Matrix A A ℂ)ᴴ (V : Matrix B B ℂ)ᴴ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, star_mul']
    rw [star_eq_conjTranspose, hH]
    dsimp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, conj_mul_unitary U, conj_mul_unitary V,
      Matrix.one_kronecker_one]
  let UV : Matrix.unitaryGroup (A × B) ℂ := ⟨Matrix.kronecker (U : Matrix A A ℂ) (V : Matrix B B ℂ), hUV_mem⟩
  have hUVH : (UV : Matrix (A × B) (A × B) ℂ)ᴴ =
      Matrix.kronecker (U : Matrix A A ℂ)ᴴ (V : Matrix B B ℂ)ᴴ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [UV, Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, star_mul']
  have hEq : Matrix.kronecker ρ τ =
      (UV : Matrix (A × B) (A × B) ℂ) *
        Matrix.diagonal (fun p : A × B =>
          ((hρ.isHermitian.eigenvalues p.1 * hτ.isHermitian.eigenvalues p.2 : ℝ) : ℂ)) *
        (UV : Matrix (A × B) (A × B) ℂ)ᴴ := by
    have hDiagK : Matrix.kronecker
          (Matrix.diagonal fun a => (hρ.isHermitian.eigenvalues a : ℂ))
          (Matrix.diagonal fun b => (hτ.isHermitian.eigenvalues b : ℂ)) =
        Matrix.diagonal (fun p : A × B =>
          ((hρ.isHermitian.eigenvalues p.1 * hτ.isHermitian.eigenvalues p.2 : ℝ) : ℂ)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
        simp [Matrix.kronecker, Matrix.kroneckerMap_apply, h1, h2]
    rw [← hDiagK, hUVH]
    conv_lhs => rw [herm_eq_unitary_diag hρ.isHermitian, herm_eq_unitary_diag hτ.isHermitian]
    dsimp only [UV, Matrix.kronecker]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  rw [matLog_eq_of_unitary_diag (kronecker_posDef hρ hτ) UV _ hEq]
  have hLogρ : matLog ρ =
      (U : Matrix A A ℂ) * Matrix.diagonal (fun a => (Real.log (hρ.isHermitian.eigenvalues a) : ℂ)) *
        (U : Matrix A A ℂ)ᴴ := dite_eq_left hρ.isHermitian
  have hLogτ : matLog τ =
      (V : Matrix B B ℂ) * Matrix.diagonal (fun b => (Real.log (hτ.isHermitian.eigenvalues b) : ℂ)) *
        (V : Matrix B B ℂ)ᴴ := dite_eq_left hτ.isHermitian
  have h1A : (1 : Matrix A A ℂ) = (U : Matrix A A ℂ) * (1 : Matrix A A ℂ) * (U : Matrix A A ℂ)ᴴ := by
    rw [Matrix.mul_one, unitary_mul_conj U]
  have h1B : (1 : Matrix B B ℂ) = (V : Matrix B B ℂ) * (1 : Matrix B B ℂ) * (V : Matrix B B ℂ)ᴴ := by
    rw [Matrix.mul_one, unitary_mul_conj V]
  have hT1 : Matrix.kronecker (matLog ρ) (1 : Matrix B B ℂ) =
      (UV : Matrix (A × B) (A × B) ℂ) *
        Matrix.kronecker (Matrix.diagonal fun a => (Real.log (hρ.isHermitian.eigenvalues a) : ℂ))
          (1 : Matrix B B ℂ) * (UV : Matrix (A × B) (A × B) ℂ)ᴴ := by
    rw [hLogρ, hUVH]
    conv_lhs => rw [h1B]
    dsimp only [UV, Matrix.kronecker]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  have hT2 : Matrix.kronecker (1 : Matrix A A ℂ) (matLog τ) =
      (UV : Matrix (A × B) (A × B) ℂ) *
        Matrix.kronecker (1 : Matrix A A ℂ)
          (Matrix.diagonal fun b => (Real.log (hτ.isHermitian.eigenvalues b) : ℂ)) *
        (UV : Matrix (A × B) (A × B) ℂ)ᴴ := by
    rw [hLogτ, hUVH]
    conv_lhs => rw [h1A]
    dsimp only [UV, Matrix.kronecker]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  rw [hT1, hT2, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂
  · subst h1; subst h2
    simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, one_mul,
      Real.log_mul (ne_of_gt (hρ.eigenvalues_pos a₁)) (ne_of_gt (hτ.eigenvalues_pos b₁)),
      Complex.ofReal_add]
  · simp [Matrix.kronecker, Matrix.kroneckerMap_apply, h1, h2]
  · simp [Matrix.kronecker, Matrix.kroneckerMap_apply, h1, h2]
  · simp [Matrix.kronecker, Matrix.kroneckerMap_apply, h1, h2]

private lemma relEntropy_kronecker_ancilla
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ σ : Matrix A A ℂ} {τ : Matrix B B ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (hτ : τ.PosDef) (hTrτ : τ.trace = 1) :
    relEntropy (Matrix.kronecker ρ τ) (Matrix.kronecker σ τ) = relEntropy ρ σ := by
  unfold relEntropy
  rw [matLog_kronecker hρ hτ, matLog_kronecker hσ hτ]
  have hDiff :
      (Matrix.kronecker (matLog ρ) (1 : Matrix B B ℂ) +
          Matrix.kronecker (1 : Matrix A A ℂ) (matLog τ)) -
      (Matrix.kronecker (matLog σ) (1 : Matrix B B ℂ) +
          Matrix.kronecker (1 : Matrix A A ℂ) (matLog τ)) =
      Matrix.kronecker (matLog ρ - matLog σ) (1 : Matrix B B ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
    ring
  rw [hDiff]
  have hMul : Matrix.kronecker ρ τ * Matrix.kronecker (matLog ρ - matLog σ) (1 : Matrix B B ℂ) =
      Matrix.kronecker (ρ * (matLog ρ - matLog σ)) τ := by
    dsimp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hMul]
  dsimp only [Matrix.kronecker]
  rw [Matrix.trace_kronecker, hTrτ, mul_one]

private lemma partialTraceLeft_posDef {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosDef) :
    (partialTraceLeft ρ).PosDef := by
  have hHerm : (partialTraceLeft ρ).IsHermitian := by
    ext b₁ b₂
    simp only [Matrix.conjTranspose_apply, partialTraceLeft, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := congrFun (congrFun hρ.isHermitian.eq (a, b₁)) (a, b₂)
    simpa [Matrix.conjTranspose_apply] using h
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx => ?_
  have hQuad : star x ⬝ᵥ ((partialTraceLeft ρ) *ᵥ x) =
      ∑ a : A, star (fun p : A × B => if p.1 = a then x p.2 else 0) ⬝ᵥ
        (ρ *ᵥ (fun p : A × B => if p.1 = a then x p.2 else 0)) := by
    simp only [dotProduct, Matrix.mulVec, partialTraceLeft, Matrix.of_apply,
      Fintype.sum_prod_type, Pi.star_apply]
    have hLHS : (∑ b₁ : B, star (x b₁) * ∑ b₂ : B, (∑ a : A, ρ (a, b₁) (a, b₂)) * x b₂) =
        ∑ a : A, ∑ b₁ : B, ∑ b₂ : B, star (x b₁) * (ρ (a, b₁) (a, b₂) * x b₂) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext b₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hLHS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b₁ _ => ?_
      simp only [↓reduceIte]
      have hInner : (∑ a' : A, ∑ b₂ : B, ρ (a, b₁) (a', b₂) * if a' = a then x b₂ else 0) =
          ∑ b₂ : B, ρ (a, b₁) (a, b₂) * x b₂ := by
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun b₂ _ => by simp
        · intro a' _ ha'; refine Finset.sum_eq_zero fun b₂ _ => by simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hInner, Finset.mul_sum]
    · intro a' _ ha'; refine Finset.sum_eq_zero fun b₁ _ => by simp [ha']
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hQuad]
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hv_ne : ∀ a : A, (fun p : A × B => if p.1 = a then x p.2 else 0) ≠ 0 := by
    intro a h0
    apply hx
    ext b
    simpa using congrFun h0 (a, b)
  refine Finset.sum_pos' (fun a _ => (hρ.dotProduct_mulVec_pos (hv_ne a)).le)
    ⟨a₀, Finset.mem_univ a₀, hρ.dotProduct_mulVec_pos (hv_ne a₀)⟩

private lemma partialTraceThird_posDef {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Nonempty C]
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.PosDef) :
    (partialTraceThird ρ).PosDef := by
  have hHerm : (partialTraceThird ρ).IsHermitian := by
    ext ab₁ ab₂
    simp only [Matrix.conjTranspose_apply, partialTraceThird, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := congrFun (congrFun hρ.isHermitian.eq (ab₁.1, ab₁.2, c)) (ab₂.1, ab₂.2, c)
    simpa [Matrix.conjTranspose_apply] using h
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx => ?_
  have hQuad : star x ⬝ᵥ ((partialTraceThird ρ) *ᵥ x) =
      ∑ c : C, star (fun p : A × B × C => if p.2.2 = c then x (p.1, p.2.1) else 0) ⬝ᵥ
        (ρ *ᵥ (fun p : A × B × C => if p.2.2 = c then x (p.1, p.2.1) else 0)) := by
    simp only [dotProduct, Matrix.mulVec, partialTraceThird, Matrix.of_apply,
      Fintype.sum_prod_type, Pi.star_apply]
    have hLHS :
        (∑ a₁ : A, ∑ b₁ : B, star (x (a₁, b₁)) *
          ∑ a₂ : A, ∑ b₂ : B, (∑ c : C, ρ (a₁, b₁, c) (a₂, b₂, c)) * x (a₂, b₂)) =
        ∑ c : C, ∑ a₁ : A, ∑ b₁ : B, ∑ a₂ : A, ∑ b₂ : B,
          star (x (a₁, b₁)) * (ρ (a₁, b₁, c) (a₂, b₂, c) * x (a₂, b₂)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext a₁; arg 2; ext b₁; arg 2; ext a₂; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a₁; arg 2; ext b₁; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hLHS]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [hc']
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro c' _ hc'; simp [hc']
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [hQuad]
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have hv_ne : ∀ c : C, (fun p : A × B × C => if p.2.2 = c then x (p.1, p.2.1) else 0) ≠ 0 := by
    intro c h0
    apply hx
    ext ⟨a, b⟩
    simpa using congrFun h0 (a, b, c)
  refine Finset.sum_pos' (fun c _ => (hρ.dotProduct_mulVec_pos (hv_ne c)).le)
    ⟨c₀, Finset.mem_univ c₀, hρ.dotProduct_mulVec_pos (hv_ne c₀)⟩

private lemma trace_mul_kronecker_one
    {A Q : Type*} [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q]
    (X : Matrix (A × Q) (A × Q) ℂ) (Y : Matrix Q Q ℂ) :
    (X * Matrix.kronecker (1 : Matrix A A ℂ) Y).trace = (partialTraceLeft X * Y).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, partialTraceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun q₂ _ => by simp
  · intro a' _ ha'; refine Finset.sum_eq_zero fun q₂ _ => by simp [Matrix.one_apply_ne ha']
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma strong_subadditivity
    {A B C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C]
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.PosDef) :
    vnEntropy ρ + vnEntropy (partialTraceLeft (partialTraceThird ρ)) ≤
      vnEntropy (partialTraceThird ρ) + vnEntropy (partialTraceLeft ρ) := by
  let ρAB := partialTraceThird ρ
  let ρBC := partialTraceLeft ρ
  let ρB := partialTraceLeft ρAB
  have hρAB : ρAB.PosDef := partialTraceThird_posDef hρ
  have hρBC : ρBC.PosDef := partialTraceLeft_posDef hρ
  have hρB : ρB.PosDef := partialTraceLeft_posDef hρAB
  -- Express `partialTraceThird` as a CPTP Kraus channel indexed by `Fin (Fintype.card C)`
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let K : Fin (Fintype.card C) → Matrix (A × B) (A × B × C) ℂ :=
    fun r => Matrix.of fun ab p => if p.1 = ab.1 ∧ p.2.1 = ab.2 ∧ p.2.2 = eC.symm r then 1 else 0
  have hKTP : ∑ r : Fin (Fintype.card C), (K r)ᴴ * K r = 1 := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (eC c₁)]
    · rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · by_cases h : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂
          · rcases h with ⟨rfl, rfl, rfl⟩; simp
          · have hne : ¬ ((a₁, b₁, c₁) = (a₂, b₂, c₂)) := by
              intro heq; apply h; exact ⟨congrArg Prod.fst heq,
                congrArg (fun p => p.2.1) heq, congrArg (fun p => p.2.2) heq⟩
            simp only [Matrix.one_apply_ne hne, Equiv.symm_apply_apply, and_self, ↓reduceIte,
              star_one, one_mul]
            split_ifs with h2
            · exfalso; exact h ⟨h2.1.symm, h2.2.1.symm, h2.2.2.symm⟩
            · rfl
        · intro b' _ hb'; simp [hb'.symm]
        · intro hb; exact absurd (Finset.mem_univ b₁) hb
      · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => by simp [ha'.symm]
      · intro ha; exact absurd (Finset.mem_univ a₁) ha
    · intro r _ hr
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
      have hne : c₁ ≠ eC.symm r := fun hc => hr (by simp [hc] : r = eC c₁)
      simp [hne]
    · intro hr; exact absurd (Finset.mem_univ (eC c₁)) hr
  have hKeq : ∀ X : Matrix (A × B × C) (A × B × C) ℂ, krausChannel K X = partialTraceThird X := by
    intro X; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [krausChannel, partialTraceThird, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, K, Matrix.of_apply, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp eC]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single b₁]
            · rw [Finset.sum_eq_single c]
              · simp
              · intro c' _ hc'; simp [hc']
              · intro hc; exact absurd (Finset.mem_univ c) hc
            · intro b' _ hb'; refine Finset.sum_eq_zero fun c' _ => by simp [hb']
            · intro hb; exact absurd (Finset.mem_univ b₁) hb
          · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => by simp [ha']
          · intro ha; exact absurd (Finset.mem_univ a₁) ha
        · intro c' _ hc'; simp [hc']
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · intro b' _ hb'; refine Finset.sum_eq_zero fun c' _ => by simp [hb']
      · intro hb; exact absurd (Finset.mem_univ b₂) hb
    · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => by simp [ha']
    · intro ha; exact absurd (Finset.mem_univ a₂) ha
  let σ : Matrix (A × B × C) (A × B × C) ℂ := Matrix.kronecker (1 : Matrix A A ℂ) ρBC
  have hσ : σ.PosDef := kronecker_posDef Matrix.PosDef.one hρBC
  have hΦσ_eq : krausChannel K σ = Matrix.kronecker (1 : Matrix A A ℂ) ρB := by
    rw [hKeq]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTraceThird, σ, ρB, ρAB, ρBC, partialTraceLeft, Matrix.of_apply,
      Matrix.kronecker, Matrix.kroneckerMap_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [Matrix.one_apply_eq, one_mul]
      rw [Finset.sum_comm]
    · simp [Matrix.one_apply_ne ha]
  have hΦρ : (krausChannel K ρ).PosDef := by rw [hKeq]; exact hρAB
  have hΦσ : (krausChannel K σ).PosDef := by rw [hΦσ_eq]; exact kronecker_posDef Matrix.PosDef.one hρB
  have hDPI := (data_processing_and_petz_iff K hKTP hρ hσ hΦρ hΦσ).1
  -- Evaluate `relEntropy ρ (1 ⊗ ρBC) = -S(ρ) + S(ρBC)` and `relEntropy ρAB (1 ⊗ ρB) = -S(ρAB) + S(ρB)`
  have hLogOne : matLog (1 : Matrix A A ℂ) = 0 := by
    have hEq : (1 : Matrix A A ℂ) =
        ((1 : Matrix.unitaryGroup A ℂ) : Matrix A A ℂ) * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) *
          ((1 : Matrix.unitaryGroup A ℂ) : Matrix A A ℂ)ᴴ := by simp [Matrix.diagonal_one]
    rw [matLog_eq_of_unitary_diag Matrix.PosDef.one 1 _ hEq]
    simp [Real.log_one]
  have hZ1 : Matrix.kronecker (0 : Matrix A A ℂ) (1 : Matrix (B × C) (B × C) ℂ) = 0 := by
    dsimp only [Matrix.kronecker]; exact Matrix.zero_kronecker _
  have hZ2 : Matrix.kronecker (0 : Matrix A A ℂ) (1 : Matrix B B ℂ) = 0 := by
    dsimp only [Matrix.kronecker]; exact Matrix.zero_kronecker _
  have hD_in : relEntropy ρ σ = -vnEntropy ρ + vnEntropy ρBC := by
    unfold relEntropy vnEntropy
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re,
      matLog_kronecker Matrix.PosDef.one hρBC, hLogOne, hZ1,
      zero_add, trace_mul_kronecker_one ρ (matLog ρBC)]
    ring
  have hD_out : relEntropy (krausChannel K ρ) (krausChannel K σ) = -vnEntropy ρAB + vnEntropy ρB := by
    rw [hKeq, hΦσ_eq]
    unfold relEntropy vnEntropy
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re,
      matLog_kronecker Matrix.PosDef.one hρB, hLogOne, hZ2,
      zero_add, trace_mul_kronecker_one ρAB (matLog ρB)]
    ring
  rw [hD_in, hD_out] at hDPI
  linarith

end QuantumDataProcessingProofs

/-- **Headline Theorem 2 (Quantum Data Processing Inequality, Strong Subadditivity, Unitary &
Ancilla Invariance, and Full Biconditional Petz Recovery Sufficiency).**
For all finite dimensions and all strictly positive definite matrices `ρ, σ`:
1. Unitary invariance: `D(U ρ Uᴴ ‖ U σ Uᴴ) = D(ρ ‖ σ)` for every unitary `U`;
2. Tensor-ancilla invariance: `D(ρ ⊗ τ ‖ σ ⊗ τ) = D(ρ ‖ σ)` for every `τ.PosDef` with `τ.trace = 1`;
3. Quantum Data Processing Inequality: for every CPTP Kraus channel `Φ(X) = ∑_a K_a X K_aᴴ`
   (`∑_a K_aᴴ K_a = 1`) with `(Φ ρ).PosDef` and `(Φ σ).PosDef`, `D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)`;
4. Strong Subadditivity of von Neumann entropy: for every tripartite positive definite state
   `ρ_{ABC}` on `A × B × C`, `S(ρ_{ABC}) + S(ρ_B) ≤ S(ρ_{AB}) + S(ρ_{BC})`;
5. Petz recovery channel CPTP verification, reference recovery `ℛ_{σ, Φ}(Φ(σ)) = σ`, and the
   exact biconditional sufficiency theorem `D(Φ(ρ) ‖ Φ(σ)) = D(ρ ‖ σ) ↔ ℛ_{σ, Φ}(Φ(ρ)) = ρ`. -/
theorem thm_quantum_data_processing_strong_subadditivity_and_petz_sufficiency :
    (∀ {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
      ρ.PosDef → σ.PosDef → ∀ U : Matrix.unitaryGroup n ℂ,
      relEntropy ((U : Matrix n n ℂ) * ρ * (U : Matrix n n ℂ)ᴴ)
        ((U : Matrix n n ℂ) * σ * (U : Matrix n n ℂ)ᴴ) = relEntropy ρ σ) ∧
    (∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (ρ σ : Matrix A A ℂ) (τ : Matrix B B ℂ),
      ρ.PosDef → σ.PosDef → τ.PosDef → τ.trace = 1 →
      relEntropy (Matrix.kronecker ρ τ) (Matrix.kronecker σ τ) = relEntropy ρ σ) ∧
    (∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
      (K : Fin k → Matrix m n ℂ) (_hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1)
      (ρ σ : Matrix n n ℂ) (_hρ : ρ.PosDef) (hσ : σ.PosDef)
      (_hΦρ : (krausChannel K ρ).PosDef) (hΦσ : (krausChannel K σ).PosDef),
      relEntropy (krausChannel K ρ) (krausChannel K σ) ≤ relEntropy ρ σ ∧
      (∑ a : Fin k, (petzKraus K σ hσ hΦσ a)ᴴ * petzKraus K σ hσ hΦσ a = 1) ∧
      (∀ (r : Type) [Fintype r] [DecidableEq r] (Z : Matrix (r × m) (r × m) ℂ),
        Z.PosSemidef → (amplifyMap r (petzChannel K σ hσ hΦσ) Z).PosSemidef) ∧
      petzChannel K σ hσ hΦσ (krausChannel K σ) = σ ∧
      (relEntropy (krausChannel K ρ) (krausChannel K σ) = relEntropy ρ σ ↔
        petzChannel K σ hσ hΦσ (krausChannel K ρ) = ρ)) ∧
    (∀ {A B C : Type} [Fintype A] [DecidableEq A] [Nonempty A]
      [Fintype B] [DecidableEq B] [Nonempty B]
      [Fintype C] [DecidableEq C] [Nonempty C]
      (ρ : Matrix (A × B × C) (A × B × C) ℂ),
      ρ.PosDef →
      vnEntropy ρ + vnEntropy (partialTraceLeft (partialTraceThird ρ)) ≤
        vnEntropy (partialTraceThird ρ) + vnEntropy (partialTraceLeft ρ)) := by
  refine ⟨fun ρ σ hρ hσ U => relEntropy_unitary_invariant hρ hσ U,
    fun ρ σ τ hρ hσ hτ hTrτ => relEntropy_kronecker_ancilla hρ hσ hτ hTrτ,
    ?_, fun ρ hρ => strong_subadditivity hρ⟩
  intro m n _ _ _ _ k K hTP ρ σ hρ hσ hΦρ hΦσ
  have hDP := data_processing_and_petz_iff K hTP hρ hσ hΦρ hΦσ
  have hPetz :=
    Work.FiniteDimStoneConverseAndNonAmenableKMSModular.thm_kraus_cptp_petz_recovery_channel_and_sufficiency
      K hTP σ hσ hΦσ
  exact ⟨hDP.1, hPetz.1, hPetz.2.2.1, hPetz.2.2.2.1, hDP.2⟩

/-! ## Section 3: Two-Loop Standard Model & Pati-Salam RGE Unification and Spectral Action `a₄` -/

/-- Exact 1-loop Standard Model gauge beta coefficients `(b₁, b₂, b₃) = (41/10, -19/6, -7)`
    (`n_g = 3` fermion generations, `n_H = 1` complex Higgs doublet, GUT-normalized `g₁`). -/
def smBeta1 : Fin 3 → ℚ :=
  ![(41 : ℚ) / 10, -(19 / 6), -7]

/-- Exact 2-loop Machacek-Vaughn Standard Model gauge beta matrix `B_{ij}` (`n_g = 3, n_H = 1`). -/
def smBeta2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(199 : ℚ) / 50, 27 / 10, 44 / 5;
     9 / 10,         35 / 6,  12;
     11 / 10,        9 / 2,   -26]

/-- Gauge group adjoint dimensions `(dim U(1), dim SU(2), dim SU(3)) = (1, 3, 8)`. -/
def smGaugeDim : Fin 3 → ℚ :=
  ![1, 3, 8]

/-- Exact 1-loop Pati-Salam (`G_422 = SU(4)_C × SU(2)_L × SU(2)_R`) gauge beta coefficients
    `(b_{4C}, b_{2L}, b_{2R}) = (-23/3, -3, 11/3)` for 3 fermion generations plus complex
    `(1, 2, 2)` bidoublet and `(10̄, 1, 3)` right-handed Majorana Higgs multiplet. -/
def psBeta1 : Fin 3 → ℚ :=
  ![-(23 : ℚ) / 3, -3, 11 / 3]

/-- Exact 1-loop electromagnetic inverse coupling `α_em⁻¹ = (5/3) α₁⁻¹ + α₂⁻¹`. -/
def emInvCoupling (α₁ α₂ : ℝ) : ℝ :=
  (5 / 3 : ℝ) * α₁ + α₂

/-- Weak mixing angle `sin² θ_W = α₂⁻¹ / ((5/3) α₁⁻¹ + α₂⁻¹)`. -/
def sinSqWeinberg (α₁ α₂ : ℝ) : ℝ :=
  α₂ / emInvCoupling α₁ α₂

/-- Closed-form intermediate Pati-Salam scale log `t_PS = ln(M_PS / M_Z)` from the exact 1-loop
    `G_321 → G_422 → Spin(10)` two-scale unification system. -/
def psScaleLog (α₁ α₂ α₃ : ℝ) : ℝ :=
  2 * Real.pi * (35 * (α₁ - α₂) - 16 * (α₂ - α₃)) / 193

/-- Closed-form upper Pati-Salam-to-`Spin(10)` scale log `t_GUT = ln(M_GUT / M_PS)`. -/
def psUpperLog (α₁ α₂ α₃ : ℝ) : ℝ :=
  2 * Real.pi * (218 * (α₂ - α₃) - 115 * (α₁ - α₂)) / 772

/-- Closed-form unified `Spin(10)` inverse coupling `α_GUT⁻¹` in the two-scale Pati-Salam model. -/
def psUnifiedInvCoupling (α₁ α₂ α₃ : ℝ) : ℝ :=
  (295 * α₁ + 3375 * α₂ - 1354 * α₃) / 2316

/-- Two-stage 1-loop `G_321 → G_422 → Spin(10)` unification equations for `(tPS, tGUT, αGUT)`. -/
def SatisfiesPatiSalamUnification (α₁ α₂ α₃ tPS tGUT αGUT : ℝ) : Prop :=
  α₃ - (smBeta1 2 : ℝ) / (2 * Real.pi) * tPS - (psBeta1 0 : ℝ) / (2 * Real.pi) * tGUT = αGUT ∧
  α₂ - (smBeta1 1 : ℝ) / (2 * Real.pi) * tPS - (psBeta1 1 : ℝ) / (2 * Real.pi) * tGUT = αGUT ∧
  (5 / 3 : ℝ) * (α₁ - (smBeta1 0 : ℝ) / (2 * Real.pi) * tPS) -
      (2 / 3 : ℝ) * (α₃ - (smBeta1 2 : ℝ) / (2 * Real.pi) * tPS) -
      (psBeta1 2 : ℝ) / (2 * Real.pi) * tGUT = αGUT

section TwoLoopRGEProofs

private lemma sm_one_loop_b_ratio :
    (smBeta1 1 - smBeta1 2) / (smBeta1 0 - smBeta1 1) = (115 : ℚ) / 218 ∧
    (115 : ℚ) / 218 < 7 / 10 := by
  constructor <;> norm_num [smBeta1]

private lemma sm_two_loop_casimir_symm :
    (∀ i j : Fin 3, smGaugeDim i * smBeta2 i j = smGaugeDim j * smBeta2 j i) ∧
    smBeta2 2 2 < 0 ∧ 0 < smBeta2 0 0 ∧ 0 < smBeta2 1 1 := by
  refine ⟨fun i j => ?_, by norm_num [smBeta2], by norm_num [smBeta2], by norm_num [smBeta2]⟩
  fin_cases i <;> fin_cases j <;> norm_num [smGaugeDim, smBeta2]

private lemma sm_one_loop_unification_iff (α₁ α₂ α₃ : ℝ) (h12 : α₁ ≠ α₂) :
    (∃ t : ℝ,
      α₁ - (smBeta1 0 : ℝ) / (2 * Real.pi) * t = α₂ - (smBeta1 1 : ℝ) / (2 * Real.pi) * t ∧
      α₂ - (smBeta1 1 : ℝ) / (2 * Real.pi) * t = α₃ - (smBeta1 2 : ℝ) / (2 * Real.pi) * t) ↔
    (α₂ - α₃) / (α₁ - α₂) = 115 / 218 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hb0 : (smBeta1 0 : ℝ) = 41 / 10 := by norm_num [smBeta1]
  have hb1 : (smBeta1 1 : ℝ) = -(19 / 6) := by norm_num [smBeta1]
  have hb2 : (smBeta1 2 : ℝ) = -7 := by norm_num [smBeta1]
  rw [hb0, hb1, hb2]
  have hsub : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr h12
  constructor
  · rintro ⟨t, h1, h2⟩
    have h1' : α₁ - (41 / 10 : ℝ) * (t / (2 * Real.pi)) =
        α₂ - (-(19 / 6 : ℝ)) * (t / (2 * Real.pi)) := by linear_combination h1
    have h2' : α₂ - (-(19 / 6 : ℝ)) * (t / (2 * Real.pi)) =
        α₃ - (-7 : ℝ) * (t / (2 * Real.pi)) := by linear_combination h2
    have ht1 : t / (2 * Real.pi) = (15 / 109 : ℝ) * (α₁ - α₂) := by linarith
    have ht2 : (23 / 6 : ℝ) * (t / (2 * Real.pi)) = α₂ - α₃ := by linarith
    rw [ht1] at ht2
    field_simp [hsub]
    linarith
  · intro hratio
    refine ⟨2 * Real.pi * (15 / 109 : ℝ) * (α₁ - α₂), ?_, ?_⟩
    · field_simp [hpi]; ring
    · have hcross : 218 * (α₂ - α₃) = 115 * (α₁ - α₂) := by
        have h := congrArg (fun x => x * (218 * (α₁ - α₂))) hratio
        field_simp [hsub] at h
        linarith
      field_simp [hpi]
      linarith

private lemma pati_salam_unification_unique (α₁ α₂ α₃ : ℝ) :
    SatisfiesPatiSalamUnification α₁ α₂ α₃ (psScaleLog α₁ α₂ α₃) (psUpperLog α₁ α₂ α₃)
      (psUnifiedInvCoupling α₁ α₂ α₃) ∧
    (∀ tPS tGUT αGUT : ℝ, SatisfiesPatiSalamUnification α₁ α₂ α₃ tPS tGUT αGUT →
      tPS = psScaleLog α₁ α₂ α₃ ∧ tGUT = psUpperLog α₁ α₂ α₃ ∧
        αGUT = psUnifiedInvCoupling α₁ α₂ α₃) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hb0 : (smBeta1 0 : ℝ) = 41 / 10 := by norm_num [smBeta1]
  have hb1 : (smBeta1 1 : ℝ) = -(19 / 6) := by norm_num [smBeta1]
  have hb2 : (smBeta1 2 : ℝ) = -7 := by norm_num [smBeta1]
  have hp0 : (psBeta1 0 : ℝ) = -(23 / 3) := by norm_num [psBeta1]
  have hp1 : (psBeta1 1 : ℝ) = -3 := by norm_num [psBeta1]
  have hp2 : (psBeta1 2 : ℝ) = 11 / 3 := by norm_num [psBeta1]
  constructor
  · unfold SatisfiesPatiSalamUnification psScaleLog psUpperLog psUnifiedInvCoupling
    rw [hb0, hb1, hb2, hp0, hp1, hp2]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hpi] <;> ring
  · intro tPS tGUT αGUT ⟨h1, h2, h3⟩
    rw [hb2, hp0] at h1
    rw [hb1, hp1] at h2
    rw [hb0, hb2, hp2] at h3
    set s1 := tPS / (2 * Real.pi)
    set s2 := tGUT / (2 * Real.pi)
    have h1' : α₃ - (-7 : ℝ) * s1 - (-(23 / 3 : ℝ)) * s2 = αGUT := by
      simp only [s1, s2]; linear_combination h1
    have h2' : α₂ - (-(19 / 6 : ℝ)) * s1 - (-3 : ℝ) * s2 = αGUT := by
      simp only [s1, s2]; linear_combination h2
    have h3' : (5 / 3 : ℝ) * (α₁ - (41 / 10 : ℝ) * s1) -
        (2 / 3 : ℝ) * (α₃ - (-7 : ℝ) * s1) - (11 / 3 : ℝ) * s2 = αGUT := by
      simp only [s1, s2]; linear_combination h3
    have hs1 : s1 = (35 * (α₁ - α₂) - 16 * (α₂ - α₃)) / 193 := by linarith
    have hs2 : s2 = (218 * (α₂ - α₃) - 115 * (α₁ - α₂)) / 772 := by linarith
    have htPS : tPS = psScaleLog α₁ α₂ α₃ := by
      unfold psScaleLog
      have : tPS = (2 * Real.pi) * s1 := by simp only [s1]; field_simp [hpi]
      rw [this, hs1]; ring
    have htGUT : tGUT = psUpperLog α₁ α₂ α₃ := by
      unfold psUpperLog
      have : tGUT = (2 * Real.pi) * s2 := by simp only [s2]; field_simp [hpi]
      rw [this, hs2]; ring
    have hα : αGUT = psUnifiedInvCoupling α₁ α₂ α₃ := by
      unfold psUnifiedInvCoupling
      have h1'' : αGUT = α₃ + 7 * s1 + (23 / 3 : ℝ) * s2 := by linarith
      rw [h1'', hs1, hs2]; ring
    exact ⟨htPS, htGUT, hα⟩

private lemma pati_salam_positivity_cone_iff (α₁ α₂ α₃ : ℝ) (h12 : α₂ < α₁) :
    (0 < psScaleLog α₁ α₂ α₃ ∧ 0 < psUpperLog α₁ α₂ α₃) ↔
    (115 / 218 < (α₂ - α₃) / (α₁ - α₂) ∧ (α₂ - α₃) / (α₁ - α₂) < 35 / 16) := by
  have hΔ : 0 < α₁ - α₂ := sub_pos.mpr h12
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold psScaleLog psUpperLog
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 0 < 35 * (α₁ - α₂) - 16 * (α₂ - α₃) := by nlinarith
    have h2' : 0 < 218 * (α₂ - α₃) - 115 * (α₁ - α₂) := by nlinarith
    constructor
    · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 218) hΔ]; linarith
    · rw [div_lt_div_iff₀ hΔ (by norm_num : (0 : ℝ) < 16)]; linarith
  · rintro ⟨hlo, hhi⟩
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 218) hΔ] at hlo
    rw [div_lt_div_iff₀ hΔ (by norm_num : (0 : ℝ) < 16)] at hhi
    have h1' : 0 < 35 * (α₁ - α₂) - 16 * (α₂ - α₃) := by linarith
    have h2' : 0 < 218 * (α₂ - α₃) - 115 * (α₁ - α₂) := by linarith
    constructor <;> positivity

private lemma spectral_action_em_running :
    (∀ αGUT : ℝ, 0 < αGUT → sinSqWeinberg αGUT αGUT = 3 / 8) ∧
    (∀ αGUT t : ℝ,
      emInvCoupling (αGUT + (smBeta1 0 : ℝ) / (2 * Real.pi) * t)
        (αGUT + (smBeta1 1 : ℝ) / (2 * Real.pi) * t) =
        (8 / 3 : ℝ) * αGUT + (11 / 3 : ℝ) / (2 * Real.pi) * t) ∧
    (∀ α₁ α₂ α₃ : ℝ,
      emInvCoupling α₁ α₂ =
        (8 / 3 : ℝ) * psUnifiedInvCoupling α₁ α₂ α₃ +
          (11 / 3 : ℝ) / (2 * Real.pi) * psScaleLog α₁ α₂ α₃ -
          (40 / 9 : ℝ) / (2 * Real.pi) * psUpperLog α₁ α₂ α₃) ∧
    (∀ (a₁ a₂ : ℝ → ℝ) (α₁ α₂ α₃ t₀ : ℝ),
      HasDerivAt a₁ (-(smBeta1 0 : ℝ) / (2 * Real.pi) -
        ((smBeta2 0 0 : ℝ) * α₁ + (smBeta2 0 1 : ℝ) * α₂ + (smBeta2 0 2 : ℝ) * α₃) /
          (8 * Real.pi ^ 2)) t₀ →
      HasDerivAt a₂ (-(smBeta1 1 : ℝ) / (2 * Real.pi) -
        ((smBeta2 1 0 : ℝ) * α₁ + (smBeta2 1 1 : ℝ) * α₂ + (smBeta2 1 2 : ℝ) * α₃) /
          (8 * Real.pi ^ 2)) t₀ →
      HasDerivAt (fun t => emInvCoupling (a₁ t) (a₂ t))
        (-(11 / 3 : ℝ) / (2 * Real.pi) -
          ((113 / 15 : ℝ) * α₁ + (31 / 3 : ℝ) * α₂ + (80 / 3 : ℝ) * α₃) /
            (8 * Real.pi ^ 2)) t₀) := by
  have hb0 : (smBeta1 0 : ℝ) = 41 / 10 := by norm_num [smBeta1]
  have hb1 : (smBeta1 1 : ℝ) = -(19 / 6) := by norm_num [smBeta1]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro αGUT hpos
    unfold sinSqWeinberg emInvCoupling
    have hne : αGUT ≠ 0 := ne_of_gt hpos
    field_simp [hne]; ring
  · intro αGUT t
    unfold emInvCoupling
    rw [hb0, hb1]; ring
  · intro α₁ α₂ α₃
    unfold emInvCoupling psUnifiedInvCoupling psScaleLog psUpperLog
    field_simp [hpi]; ring
  · intro a₁ a₂ α₁ α₂ α₃ t₀ h1 h2
    unfold emInvCoupling
    have hDer := (h1.const_mul (5 / 3 : ℝ)).add h2
    refine hDer.congr_deriv ?_
    have hB00 : (smBeta2 0 0 : ℝ) = 199 / 50 := by norm_num [smBeta2]
    have hB01 : (smBeta2 0 1 : ℝ) = 27 / 10 := by norm_num [smBeta2]
    have hB02 : (smBeta2 0 2 : ℝ) = 44 / 5 := by norm_num [smBeta2]
    have hB10 : (smBeta2 1 0 : ℝ) = 9 / 10 := by norm_num [smBeta2]
    have hB11 : (smBeta2 1 1 : ℝ) = 35 / 6 := by norm_num [smBeta2]
    have hB12 : (smBeta2 1 2 : ℝ) = 12 := by norm_num [smBeta2]
    rw [hb0, hb1, hB00, hB01, hB02, hB10, hB11, hB12]
    ring

end TwoLoopRGEProofs

/-- **Headline Theorem 3 (Two-Loop Standard Model & Pati-Salam RGE Unification and Connes-Chamseddine
Spectral-Action `a₄` Running).**
1. Exact 1-loop Standard Model `B`-ratio `(b₂ - b₃) / (b₁ - b₂) = 115 / 218 < 7 / 10`, and exact
   minimal `SU(5)` non-unification obstruction (`1`-loop unification at any single scale holds iff
   `(α₂⁻¹ - α₃⁻¹) / (α₁⁻¹ - α₂⁻¹) = 115 / 218`, impossible whenever `B_exp > 7 / 10`);
2. Exact 2-loop Machacek-Vaughn Casimir symmetry `dim(G_i) * B_{ij} = dim(G_j) * B_{ji}` and
   asymptotic-freedom sign separation (`B_{33} = -26 < 0 < B_{11}, B_{22}`);
3. Exact Pati-Salam (`G_321 → G_422 → Spin(10)`) two-scale unification existence, uniqueness, closed
   forms `(psScaleLog, psUpperLog, psUnifiedInvCoupling)`, iff positivity cone
   `115 / 218 < (α₂⁻¹ - α₃⁻¹) / (α₁⁻¹ - α₂⁻¹) < 35 / 16`, and explicit PDG witness
   `(59.01, 29.57, 8.48)` giving `t_PS > 0`, `t_GUT > 0`, and `45 < α_GUT⁻¹ < 46`;
4. Exact 1-loop & 2-loop electromagnetic running and Connes-Chamseddine spectral-action `a₄`
   boundary (`sin² θ_W(M_GUT) = 3 / 8` and exact UV-to-IR single-step and two-step Pati-Salam
   electromagnetic shifts). -/
theorem thm_two_loop_sm_pati_salam_rge_unification_and_spectral_action_a4 :
    ((smBeta1 1 - smBeta1 2) / (smBeta1 0 - smBeta1 1) = (115 : ℚ) / 218 ∧
      (115 : ℚ) / 218 < 7 / 10) ∧
    (∀ α₁ α₂ α₃ : ℝ, α₁ ≠ α₂ →
      ((∃ t : ℝ,
        α₁ - (smBeta1 0 : ℝ) / (2 * Real.pi) * t = α₂ - (smBeta1 1 : ℝ) / (2 * Real.pi) * t ∧
        α₂ - (smBeta1 1 : ℝ) / (2 * Real.pi) * t = α₃ - (smBeta1 2 : ℝ) / (2 * Real.pi) * t) ↔
        (α₂ - α₃) / (α₁ - α₂) = 115 / 218) ∧
      (7 / 10 < (α₂ - α₃) / (α₁ - α₂) →
        ¬ ∃ t : ℝ,
          α₁ - (smBeta1 0 : ℝ) / (2 * Real.pi) * t = α₂ - (smBeta1 1 : ℝ) / (2 * Real.pi) * t ∧
          α₂ - (smBeta1 1 : ℝ) / (2 * Real.pi) * t = α₃ - (smBeta1 2 : ℝ) / (2 * Real.pi) * t)) ∧
    ((∀ i j : Fin 3, smGaugeDim i * smBeta2 i j = smGaugeDim j * smBeta2 j i) ∧
      smBeta2 2 2 < 0 ∧ 0 < smBeta2 0 0 ∧ 0 < smBeta2 1 1) ∧
    (∀ α₁ α₂ α₃ : ℝ,
      SatisfiesPatiSalamUnification α₁ α₂ α₃ (psScaleLog α₁ α₂ α₃) (psUpperLog α₁ α₂ α₃)
        (psUnifiedInvCoupling α₁ α₂ α₃) ∧
      (∀ tPS tGUT αGUT : ℝ, SatisfiesPatiSalamUnification α₁ α₂ α₃ tPS tGUT αGUT →
        tPS = psScaleLog α₁ α₂ α₃ ∧ tGUT = psUpperLog α₁ α₂ α₃ ∧
          αGUT = psUnifiedInvCoupling α₁ α₂ α₃) ∧
      (α₂ < α₁ →
        ((0 < psScaleLog α₁ α₂ α₃ ∧ 0 < psUpperLog α₁ α₂ α₃) ↔
          (115 / 218 < (α₂ - α₃) / (α₁ - α₂) ∧ (α₂ - α₃) / (α₁ - α₂) < 35 / 16)))) ∧
    (0 < psScaleLog (5901 / 100) (2957 / 100) (848 / 100) ∧
      0 < psUpperLog (5901 / 100) (2957 / 100) (848 / 100) ∧
      45 < psUnifiedInvCoupling (5901 / 100) (2957 / 100) (848 / 100) ∧
      psUnifiedInvCoupling (5901 / 100) (2957 / 100) (848 / 100) < 46) ∧
    ((∀ αGUT : ℝ, 0 < αGUT → sinSqWeinberg αGUT αGUT = 3 / 8) ∧
      (∀ αGUT t : ℝ,
        emInvCoupling (αGUT + (smBeta1 0 : ℝ) / (2 * Real.pi) * t)
          (αGUT + (smBeta1 1 : ℝ) / (2 * Real.pi) * t) =
          (8 / 3 : ℝ) * αGUT + (11 / 3 : ℝ) / (2 * Real.pi) * t) ∧
      (∀ α₁ α₂ α₃ : ℝ,
        emInvCoupling α₁ α₂ =
          (8 / 3 : ℝ) * psUnifiedInvCoupling α₁ α₂ α₃ +
            (11 / 3 : ℝ) / (2 * Real.pi) * psScaleLog α₁ α₂ α₃ -
            (40 / 9 : ℝ) / (2 * Real.pi) * psUpperLog α₁ α₂ α₃) ∧
      (∀ (a₁ a₂ : ℝ → ℝ) (α₁ α₂ α₃ t₀ : ℝ),
        HasDerivAt a₁ (-(smBeta1 0 : ℝ) / (2 * Real.pi) -
          ((smBeta2 0 0 : ℝ) * α₁ + (smBeta2 0 1 : ℝ) * α₂ + (smBeta2 0 2 : ℝ) * α₃) /
            (8 * Real.pi ^ 2)) t₀ →
        HasDerivAt a₂ (-(smBeta1 1 : ℝ) / (2 * Real.pi) -
          ((smBeta2 1 0 : ℝ) * α₁ + (smBeta2 1 1 : ℝ) * α₂ + (smBeta2 1 2 : ℝ) * α₃) /
            (8 * Real.pi ^ 2)) t₀ →
        HasDerivAt (fun t => emInvCoupling (a₁ t) (a₂ t))
          (-(11 / 3 : ℝ) / (2 * Real.pi) -
            ((113 / 15 : ℝ) * α₁ + (31 / 3 : ℝ) * α₂ + (80 / 3 : ℝ) * α₃) /
              (8 * Real.pi ^ 2)) t₀)) := by
  refine ⟨sm_one_loop_b_ratio, ?_, sm_two_loop_casimir_symm, ?_, ?_, spectral_action_em_running⟩
  · intro α₁ α₂ α₃ h12
    have hiff := sm_one_loop_unification_iff α₁ α₂ α₃ h12
    refine ⟨hiff, fun hgt hex => ?_⟩
    have heq := hiff.mp hex
    linarith
  · intro α₁ α₂ α₃
    have hu := pati_salam_unification_unique α₁ α₂ α₃
    exact ⟨hu.1, hu.2, fun h12 => pati_salam_positivity_cone_iff α₁ α₂ α₃ h12⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold psScaleLog; positivity
    · unfold psUpperLog; positivity
    · unfold psUnifiedInvCoupling; norm_num
    · unfold psUnifiedInvCoupling; norm_num

/-! ## Section 4: Non-Replicated `96`-Dimensional Connes Order-One & Generation Mixing -/

open Work.ConnesOrderOneUnrestrictedAndLorentzBoostGroup
  (HFIdx QuatElem PatiSalamElem IsStandardModelElem ewBlock piPSGen matComm oppAction
    HasConnectedSupport)

/-- Diagonal up-type quark Yukawa matrix `Y_u = diag(10, 20, 30)` with distinct eigenvalues
    spectrally separated from the lepton/down-quark mixing sector. -/
def yuMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(10 : ℂ), 20, 30]

/-- Diagonal charged-lepton Yukawa matrix `Y_e = diag(1, 2, 3)` with distinct eigenvalues. -/
def yeMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(1 : ℂ), 2, 3]

/-- Symmetric, invertible, tridiagonally connected CKM-mixed down-quark Yukawa matrix `Y_d`. -/
def ydMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(2 : ℂ), 1, 0;
     1,       3, 1;
     0,       1, 4]

/-- PMNS-mixed Dirac neutrino Yukawa matrix `Y_ν` with irreducible three-generation connectivity
    and spectrum disjoint from `Y_u`. -/
def yνMat : Matrix (Fin 3) (Fin 3) ℂ :=
  ydMat

/-- Symmetric invertible right-handed Majorana mass matrix `M_R` coupling all three generations. -/
def majMat : Matrix (Fin 3) (Fin 3) ℂ :=
  ydMat

/-- Particle-sector Yukawa Dirac operator block on `Fin 3 × Fin 4 × Fin 4` coupling right-handed
    `(w = 0, 1)` to left-handed `(w = 2, 3)` with cross-generation CKM/PMNS matrices. -/
def diracYukParticle96 (Yν Ye Yu Yd : Matrix (Fin 3) (Fin 3) ℂ)
    (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4) : ℂ :=
  if c₁ = c₂ then
    match w₁.val, w₂.val with
    | 0, 2 => if c₁ = 0 then Yν g₁ g₂ else Yu g₁ g₂
    | 2, 0 => if c₁ = 0 then star (Yν g₂ g₁) else star (Yu g₂ g₁)
    | 1, 3 => if c₁ = 0 then Ye g₁ g₂ else Yd g₁ g₂
    | 3, 1 => if c₁ = 0 then star (Ye g₂ g₁) else star (Yd g₂ g₁)
    | _, _ => 0
  else 0

/-- Full `96 × 96` Hermitian, KO-dimension-6 real (`J D_F J⁻¹ = D_F`) Dirac operator
    `D_F = D_Yuk(Y_ν, Y_e, Y_u, Y_d) + D_Maj(M_R)` on `HFIdx 3 = Bool × Fin 3 × Fin 4 × Fin 4`. -/
def diracFull96 (Yν Ye Yu Yd MR : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (HFIdx 3) (HFIdx 3) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | false, false =>
        diracYukParticle96 Yν Ye Yu Yd i.2.1 j.2.1 i.2.2.1 i.2.2.2 j.2.2.1 j.2.2.2
    | true, true =>
        star (diracYukParticle96 Yν Ye Yu Yd i.2.1 j.2.1 i.2.2.1 i.2.2.2 j.2.2.1 j.2.2.2)
    | false, true =>
        if i.2.2.1 = 0 ∧ i.2.2.2 = 0 ∧ j.2.2.1 = 0 ∧ j.2.2.2 = 0 then MR i.2.1 j.2.1 else 0
    | true, false =>
        if i.2.2.1 = 0 ∧ i.2.2.2 = 0 ∧ j.2.2.1 = 0 ∧ j.2.2.2 = 0 then star (MR j.2.1 i.2.1) else 0

/-- Explicit `96 × 96` Standard Model Dirac operator witness with CKM/PMNS and Majorana mixing. -/
def diracWitness96 : Matrix (HFIdx 3) (HFIdx 3) ℂ :=
  diracFull96 yνMat yeMat yuMat ydMat majMat

/-- Unrestricted non-replicated three-generation Pati-Salam element in
    `M_3(ℍ_R) ⊕ M_3(ℍ_L) ⊕ M_3(M_4(ℂ))` (allowing arbitrary off-diagonal generation mixing). -/
structure UnrestrictedPS3 where
  qR : Fin 3 → Fin 3 → QuatElem
  qL : Fin 3 → Fin 3 → QuatElem
  m4 : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℂ

/-- `96 × 96` representation of an unrestricted three-generation element on `HFIdx 3`. -/
def piPSUnrest3 (a : UnrestrictedPS3) : Matrix (HFIdx 3) (HFIdx 3) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | false, false =>
        if i.2.2.2 = j.2.2.2 then
          ewBlock (a.qR i.2.1 j.2.1) (a.qL i.2.1 j.2.1) i.2.2.1 j.2.2.1
        else 0
    | true, true =>
        if i.2.2.1 = j.2.2.1 then a.m4 i.2.1 j.2.1 i.2.2.2 j.2.2.2 else 0
    | _, _ => 0

/-- Embedding of a non-replicated generation-diagonal element `a : Fin 3 → PatiSalamElem` into
    `UnrestrictedPS3`. -/
def diagPS3 (a : Fin 3 → PatiSalamElem) : UnrestrictedPS3 :=
  { qR := fun g₁ g₂ => if g₁ = g₂ then (a g₁).qR else ⟨0, 0⟩
    qL := fun g₁ g₂ => if g₁ = g₂ then (a g₁).qL else ⟨0, 0⟩
    m4 := fun g₁ g₂ => if g₁ = g₂ then (a g₁).m4 else 0 }

/-- Block-diagonal `4 × 4` Standard Model color matrix `diag(lam, m3) ∈ ℂ ⊕ M_3(ℂ)`. -/
def smColorBlock (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun c₁ c₂ =>
    if c₁.val = 0 then
      if c₂.val = 0 then lam else 0
    else if c₂.val = 0 then
      0
    else
      m3 ⟨c₁.val - 1, by omega⟩ ⟨c₂.val - 1, by omega⟩

/-- Single-generation left-handed weak unit `e_L = (0, 1_ℍ, 0) ∈ A_SM`. -/
def leftProjElem : PatiSalamElem :=
  { qR := ⟨0, 0⟩, qL := ⟨1, 0⟩, m4 := 0 }

/-- Element of `I_3 ⊗ ℂ ⊕ M_3(ℍ_L) ⊕ I_3 ⊗ M_3(ℂ)` with generation-uniform right/color sectors
    and completely arbitrary off-diagonal generation-mixing weak sector `qL`. -/
def weakSectorUnrest (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ)
    (qL : Fin 3 → Fin 3 → QuatElem) : UnrestrictedPS3 :=
  { qR := fun g₁ g₂ => if g₁ = g₂ then ⟨lam, 0⟩ else ⟨0, 0⟩
    qL := qL
    m4 := fun g₁ g₂ => if g₁ = g₂ then smColorBlock lam m3 else 0 }

/-- Explicit off-diagonal generation-mixing weak-sector quaternion matrix (`qL 0 1 = ⟨1, 0⟩`). -/
def offDiagWeakMix : Fin 3 → Fin 3 → QuatElem :=
  fun g₁ g₂ => if g₁ = 0 ∧ g₂ = 1 then ⟨1, 0⟩ else ⟨0, 0⟩

/-- CKM flavor-space commutativity predicate for a `3 × 3` generation matrix of quaternions `Q`:
    both quaternion component matrices commute with `Y_uᴴ Y_u` and `Y_dᴴ Y_d`. -/
def CommutesWithCKM (Q : Fin 3 → Fin 3 → QuatElem) : Prop :=
  let Qa : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun g₁ g₂ => (Q g₁ g₂).a
  let Qb : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun g₁ g₂ => (Q g₁ g₂).b
  Qa * (yuMatᴴ * yuMat) = (yuMatᴴ * yuMat) * Qa ∧
  Qa * (ydMatᴴ * ydMat) = (ydMatᴴ * ydMat) * Qa ∧
  Qb * (yuMatᴴ * yuMat) = (yuMatᴴ * yuMat) * Qb ∧
  Qb * (ydMatᴴ * ydMat) = (ydMatᴴ * ydMat) * Qb

section NonReplicatedM96Proofs

private lemma quatElem_ext {q₁ q₂ : QuatElem} (ha : q₁.a = q₂.a) (hb : q₁.b = q₂.b) : q₁ = q₂ := by
  cases q₁; cases q₂; simp only [QuatElem.mk.injEq]; exact ⟨ha, hb⟩

private lemma patiSalamElem_ext {p₁ p₂ : PatiSalamElem}
    (hR : p₁.qR = p₂.qR) (hL : p₁.qL = p₂.qL) (hM : p₁.m4 = p₂.m4) : p₁ = p₂ := by
  cases p₁; cases p₂; simp only [PatiSalamElem.mk.injEq]; exact ⟨hR, hL, hM⟩

private lemma ewBlock_zero (w₁ w₂ : Fin 4) : ewBlock ⟨0, 0⟩ ⟨0, 0⟩ w₁ w₂ = 0 := by
  fin_cases w₁ <;> fin_cases w₂ <;> simp [ewBlock, QuatElem.toMat]

private lemma piPSUnrest3_diagPS3 (a : Fin 3 → PatiSalamElem) :
    piPSUnrest3 (diagPS3 a) = piPSGen a := by
  ext ⟨p, g₁, w₁, c₁⟩ ⟨q, g₂, w₂, c₂⟩
  cases p <;> cases q <;> by_cases hg : g₁ = g₂
  · subst hg; simp [piPSUnrest3, diagPS3, piPSGen]
  · simp [piPSUnrest3, diagPS3, piPSGen, hg, ewBlock_zero]
  · simp [piPSUnrest3, diagPS3, piPSGen]
  · simp [piPSUnrest3, diagPS3, piPSGen]
  · simp [piPSUnrest3, diagPS3, piPSGen]
  · simp [piPSUnrest3, diagPS3, piPSGen]
  · subst hg; simp [piPSUnrest3, diagPS3, piPSGen]
  · simp [piPSUnrest3, diagPS3, piPSGen, hg]

private lemma card_HFIdx_three : Fintype.card (HFIdx 3) = 96 := by
  simp [HFIdx]

private lemma ydMat_transpose : ydMatᵀ = ydMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ydMat]

private lemma yuMat_transpose : yuMatᵀ = yuMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [yuMat]

private lemma ydMat_det_ne_zero : ydMat.det ≠ 0 := by
  rw [Matrix.det_fin_three]
  norm_num [ydMat]

private lemma hasConnectedSupport_of_tridiag (Y : Matrix (Fin 3) (Fin 3) ℂ)
    (h01 : Y 0 1 ≠ 0) (h12 : Y 1 2 ≠ 0) : HasConnectedSupport Y := by
  have hstep01 : Relation.ReflTransGen (fun u v : Fin 3 => Y u v ≠ 0 ∨ Y v u ≠ 0) 0 1 :=
    Relation.ReflTransGen.single (Or.inl h01)
  have hstep10 : Relation.ReflTransGen (fun u v : Fin 3 => Y u v ≠ 0 ∨ Y v u ≠ 0) 1 0 :=
    Relation.ReflTransGen.single (Or.inr h01)
  have hstep12 : Relation.ReflTransGen (fun u v : Fin 3 => Y u v ≠ 0 ∨ Y v u ≠ 0) 1 2 :=
    Relation.ReflTransGen.single (Or.inl h12)
  have hstep21 : Relation.ReflTransGen (fun u v : Fin 3 => Y u v ≠ 0 ∨ Y v u ≠ 0) 2 1 :=
    Relation.ReflTransGen.single (Or.inr h12)
  intro i j
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact hstep01
  · exact hstep01.trans hstep12
  · exact hstep10
  · exact Relation.ReflTransGen.refl
  · exact hstep12
  · exact hstep21.trans hstep10
  · exact hstep21
  · exact Relation.ReflTransGen.refl

private lemma ydMat_connected : HasConnectedSupport ydMat :=
  hasConnectedSupport_of_tridiag ydMat (by norm_num [ydMat]) (by norm_num [ydMat])

private lemma ydMat_sq_connected : HasConnectedSupport (ydMatᴴ * ydMat) := by
  refine hasConnectedSupport_of_tridiag (ydMatᴴ * ydMat) ?_ ?_
  · simp [ydMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, map_ofNat]
    norm_num
  · simp [ydMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, map_ofNat]
    norm_num

private lemma ckm_noncommuting :
    (yuMatᴴ * yuMat) * (ydMatᴴ * ydMat) ≠ (ydMatᴴ * ydMat) * (yuMatᴴ * yuMat) := by
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [yuMat, ydMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, map_ofNat] at h01
  norm_num at h01

private lemma diracYukParticle96_conjSymm (Yν Ye Yu Yd : Matrix (Fin 3) (Fin 3) ℂ)
    (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4) :
    star (diracYukParticle96 Yν Ye Yu Yd g₂ g₁ w₂ c₂ w₁ c₁) =
      diracYukParticle96 Yν Ye Yu Yd g₁ g₂ w₁ c₁ w₂ c₂ := by
  by_cases hc : c₁ = c₂
  · subst hc
    fin_cases w₁ <;> fin_cases w₂ <;> by_cases hc0 : c₁ = 0 <;>
      simp [diracYukParticle96, hc0]
  · have hc' : c₂ ≠ c₁ := Ne.symm hc
    simp [diracYukParticle96, hc, hc']

private lemma diracFull96_hermitian (Yν Ye Yu Yd MR : Matrix (Fin 3) (Fin 3) ℂ) :
    (diracFull96 Yν Ye Yu Yd MR)ᴴ = diracFull96 Yν Ye Yu Yd MR := by
  ext ⟨p, g₁, w₁, c₁⟩ ⟨q, g₂, w₂, c₂⟩
  cases p <;> cases q
  · simp only [Matrix.conjTranspose_apply, diracFull96, Matrix.of_apply]
    exact diracYukParticle96_conjSymm Yν Ye Yu Yd g₁ g₂ w₁ c₁ w₂ c₂
  · simp only [Matrix.conjTranspose_apply, diracFull96, Matrix.of_apply]
    by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
    · have h' : ¬ (w₂ = 0 ∧ c₂ = 0 ∧ w₁ = 0 ∧ c₁ = 0) := by tauto
      simp [h, h']
  · simp only [Matrix.conjTranspose_apply, diracFull96, Matrix.of_apply]
    by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
    · have h' : ¬ (w₂ = 0 ∧ c₂ = 0 ∧ w₁ = 0 ∧ c₁ = 0) := by tauto
      simp [h, h']
  · simp only [Matrix.conjTranspose_apply, diracFull96, Matrix.of_apply, star_star]
    have h := congrArg star (diracYukParticle96_conjSymm Yν Ye Yu Yd g₁ g₂ w₁ c₁ w₂ c₂)
    simpa only [star_star] using h

private lemma diracFull96_oppAction (Yν Ye Yu Yd MR : Matrix (Fin 3) (Fin 3) ℂ) (hMR : MRᵀ = MR) :
    oppAction (diracFull96 Yν Ye Yu Yd MR) = diracFull96 Yν Ye Yu Yd MR := by
  ext ⟨p, g₁, w₁, c₁⟩ ⟨q, g₂, w₂, c₂⟩
  cases p <;> cases q
  · simp only [oppAction, diracFull96, Matrix.of_apply, Bool.not_false]
    exact diracYukParticle96_conjSymm Yν Ye Yu Yd g₁ g₂ w₁ c₁ w₂ c₂
  · simp only [oppAction, diracFull96, Matrix.of_apply, Bool.not_true, Bool.not_false]
    by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have := congrFun (congrFun hMR g₁) g₂
      simpa [Matrix.transpose_apply] using this
    · have h' : ¬ (w₂ = 0 ∧ c₂ = 0 ∧ w₁ = 0 ∧ c₁ = 0) := by tauto
      simp [h, h']
  · simp only [oppAction, diracFull96, Matrix.of_apply, Bool.not_true, Bool.not_false]
    by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have := congrFun (congrFun hMR g₁) g₂
      simp only [Matrix.transpose_apply] at this
      rw [this]
    · have h' : ¬ (w₂ = 0 ∧ c₂ = 0 ∧ w₁ = 0 ∧ c₁ = 0) := by tauto
      simp [h, h']
  · simp only [oppAction, diracFull96, Matrix.of_apply, Bool.not_true]
    have h := congrArg star (diracYukParticle96_conjSymm Yν Ye Yu Yd g₁ g₂ w₁ c₁ w₂ c₂)
    simpa only [star_star] using h

private lemma eq_zero_of_mulVec_zero_det_ne_zero {A : Matrix (Fin 3) (Fin 3) ℂ} (hdet : A.det ≠ 0)
    {v : Fin 3 → ℂ} (hv : A *ᵥ v = 0) : v = 0 := by
  have h1 : A⁻¹ *ᵥ (A *ᵥ v) = 0 := by rw [hv, Matrix.mulVec_zero]
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec] at h1

private lemma zero_of_yν_intertwine_yu {X : Matrix (Fin 3) (Fin 3) ℂ}
    (h : yνMat * X = X * yuMat) : X = 0 := by
  ext r k
  let v : Fin 3 → ℂ := fun i => X i k
  have hv : (yνMat - yuMat k k • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ v = 0 := by
    ext i
    have hik := congrFun (congrFun h i) k
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hL : (yνMat *ᵥ v) i = (yνMat * X) i k := rfl
    have hR : (X * yuMat) i k = yuMat k k * v i := by
      simp only [yuMat, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, v, mul_comm]
    rw [hL, hik, hR, sub_self]
  have hdet : (yνMat - yuMat k k • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det ≠ 0 := by
    fin_cases k <;> rw [Matrix.det_fin_three] <;> norm_num [yνMat, ydMat, yuMat]
  have hv0 := eq_zero_of_mulVec_zero_det_ne_zero hdet hv
  exact congrFun hv0 r

private lemma zero_of_yu_intertwine_yν {X : Matrix (Fin 3) (Fin 3) ℂ}
    (h : yuMat * X = X * yνMat) : X = 0 := by
  have hT : yνMat * Xᵀ = Xᵀ * yuMat := by
    have ht := congrArg Matrix.transpose h
    simp only [Matrix.transpose_mul, yνMat, ydMat_transpose, yuMat_transpose] at ht
    exact ht.symm
  have hX0 := zero_of_yν_intertwine_yu hT
  ext i j
  exact congrFun (congrFun hX0 j) i

private lemma diag_of_comm_diag3 {A : Matrix (Fin 3) (Fin 3) ℂ} {σ : Fin 3 → ℂ}
    (hinj : Function.Injective σ) (hcomm : A * Matrix.diagonal σ = Matrix.diagonal σ * A) :
    ∀ i j : Fin 3, i ≠ j → A i j = 0 := by
  intro i j hij
  have h := congrFun (congrFun hcomm i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hsub : A i j * (σ j - σ i) = 0 := by linear_combination h
  have hne : σ j - σ i ≠ 0 := sub_ne_zero.mpr fun heq => hij (hinj heq).symm
  exact (mul_eq_zero.mp hsub).resolve_right hne

private lemma scalar_of_diag_comm_tridiag {A Y : Matrix (Fin 3) (Fin 3) ℂ}
    (hdiag : ∀ i j : Fin 3, i ≠ j → A i j = 0)
    (hcomm : A * Y = Y * A) (h01 : Y 0 1 ≠ 0) (h12 : Y 1 2 ≠ 0) :
    ∃ lam : ℂ, A = lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hstep : ∀ u v : Fin 3, Y u v ≠ 0 → A u u = A v v := by
    intro u v huv
    have hc := congrFun (congrFun hcomm u) v
    have hL : (A * Y) u v = A u u * Y u v := by
      rw [Matrix.mul_apply, Finset.sum_eq_single u]
      · intro k _ hku; rw [hdiag u k (Ne.symm hku), zero_mul]
      · intro h; exact absurd (Finset.mem_univ u) h
    have hR : (Y * A) u v = Y u v * A v v := by
      rw [Matrix.mul_apply, Finset.sum_eq_single v]
      · intro k _ hkv; rw [hdiag k v hkv, mul_zero]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hL, hR] at hc
    have hsub : (A u u - A v v) * Y u v = 0 := by linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right huv)
  have h01' := hstep 0 1 h01
  have h12' := hstep 1 2 h12
  refine ⟨A 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [h01', h12']
  · simp [hdiag i j hij, Matrix.one_apply_ne hij]

private lemma diracWitness96_comm_leftProj_apply (p q : Bool) (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4) :
    matComm diracWitness96 (piPSGen (fun _ => leftProjElem)) (p, g₁, w₁, c₁) (q, g₂, w₂, c₂) =
      match p, q with
      | false, false =>
          if c₁ = c₂ then
            match w₁.val, w₂.val with
            | 0, 2 => if c₁ = 0 then yνMat g₁ g₂ else yuMat g₁ g₂
            | 2, 0 => -(if c₁ = 0 then star (yνMat g₂ g₁) else star (yuMat g₂ g₁))
            | 1, 3 => if c₁ = 0 then yeMat g₁ g₂ else ydMat g₁ g₂
            | 3, 1 => -(if c₁ = 0 then star (yeMat g₂ g₁) else star (ydMat g₂ g₁))
            | _, _ => 0
          else 0
      | _, _ => 0 := by
  have hpiL : ∀ (r s : Bool) (k₁ k₂ : Fin 3) (u₁ d₁ u₂ d₂ : Fin 4),
      piPSGen (fun _ => leftProjElem) (r, k₁, u₁, d₁) (s, k₂, u₂, d₂) =
        if r = false ∧ s = false ∧ k₁ = k₂ ∧ d₁ = d₂ ∧ u₁ = u₂ ∧ (u₁ = 2 ∨ u₁ = 3) then 1 else 0 := by
    intro r s k₁ k₂ u₁ d₁ u₂ d₂
    cases r <;> cases s <;> by_cases hk : k₁ = k₂ <;> by_cases hd : d₁ = d₂
    · subst hk; subst hd
      fin_cases u₁ <;> fin_cases u₂ <;> simp [piPSGen, leftProjElem, ewBlock, QuatElem.toMat]
    · simp [piPSGen, leftProjElem, hk, hd]
    · simp [piPSGen, leftProjElem, hk]
    · simp [piPSGen, leftProjElem, hk]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
    · simp [piPSGen, leftProjElem]
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [hpiL]
  have hRight :
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        diracWitness96 (p, g₁, w₁, c₁) (false, k, wk, ck) *
          if True ∧ q = false ∧ k = g₂ ∧ ck = c₂ ∧ wk = w₂ ∧ (wk = 2 ∨ wk = 3) then 1 else 0) =
      if q = false ∧ (w₂ = 2 ∨ w₂ = 3) then diracWitness96 (p, g₁, w₁, c₁) (false, g₂, w₂, c₂) else 0 := by
    rw [Finset.sum_eq_single g₂]
    · rw [Finset.sum_eq_single w₂]
      · rw [Finset.sum_eq_single c₂]
        · by_cases hq : q = false <;> by_cases hw : w₂ = 2 ∨ w₂ = 3 <;> simp [hq, hw]
        · intro ck _ hck; simp [hck]
        · intro h; exact absurd (Finset.mem_univ c₂) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [hwk]
      · intro h; exact absurd (Finset.mem_univ w₂) h
    · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by simp [hk]
    · intro h; exact absurd (Finset.mem_univ g₂) h
  have hLeft :
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        (if p = false ∧ True ∧ g₁ = k ∧ c₁ = ck ∧ w₁ = wk ∧ (w₁ = 2 ∨ w₁ = 3) then 1 else 0) *
          diracWitness96 (false, k, wk, ck) (q, g₂, w₂, c₂)) =
      if p = false ∧ (w₁ = 2 ∨ w₁ = 3) then diracWitness96 (false, g₁, w₁, c₁) (q, g₂, w₂, c₂) else 0 := by
    rw [Finset.sum_eq_single g₁]
    · rw [Finset.sum_eq_single w₁]
      · rw [Finset.sum_eq_single c₁]
        · by_cases hp : p = false <;> by_cases hw : w₁ = 2 ∨ w₁ = 3 <;> simp [hp, hw]
        · intro ck _ hck; simp [Ne.symm hck]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [Ne.symm hwk]
      · intro h; exact absurd (Finset.mem_univ w₁) h
    · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ g₁) h
  have hZero1 :
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        diracWitness96 (p, g₁, w₁, c₁) (true, k, wk, ck) *
          if true = false ∧ q = false ∧ k = g₂ ∧ ck = c₂ ∧ wk = w₂ ∧ (wk = 2 ∨ wk = 3) then 1 else 0) = 0 := by
    simp
  have hZero2 :
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        (if p = false ∧ true = false ∧ g₁ = k ∧ c₁ = ck ∧ w₁ = wk ∧ (w₁ = 2 ∨ w₁ = 3) then 1 else 0) *
          diracWitness96 (true, k, wk, ck) (q, g₂, w₂, c₂)) = 0 := by
    simp
  rw [hZero1, hZero2, zero_add, zero_add, hRight, hLeft]
  cases p <;> cases q
  · fin_cases w₁ <;> fin_cases w₂ <;> by_cases hc : c₁ = c₂ <;>
      simp [diracWitness96, diracFull96, diracYukParticle96, hc]
  · fin_cases w₁ <;> simp [diracWitness96, diracFull96]
  · fin_cases w₂ <;> simp [diracWitness96, diracFull96]
  · simp

/-- Connes order-one with the single-generation weak projector `e_L` kills all off-diagonal
    generation mixing and all leptoquark entries in `M_3(M_4(ℂ))`, locking `a.m4` to
    `I_3 ⊗ (ℂ ⊕ M_3(ℂ))`. -/
private lemma m4_locked_uniform_SM_of_orderOne_leftProj (a : UnrestrictedPS3)
    (hord : matComm (matComm diracWitness96 (piPSGen (fun _ => leftProjElem)))
      (oppAction (piPSUnrest3 a)) = 0) :
    ∃ (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ),
      ∀ g₁ g₂ : Fin 3, a.m4 g₁ g₂ = if g₁ = g₂ then smColorBlock lam m3 else 0 := by
  set C := matComm diracWitness96 (piPSGen (fun _ => leftProjElem))
  -- Extract the exact `(w₁=0, w₂=2)` and `(w₁=1, w₂=3)` matrix intertwining identities for every `(c₁, c₂)`
  let M : Fin 4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ := fun c₂ c₁ =>
    Matrix.of fun r s => a.m4 s r c₂ c₁
  have hOppF : ∀ (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4),
      oppAction (piPSUnrest3 a) (false, g₁, w₁, c₁) (false, g₂, w₂, c₂) =
        if w₁ = w₂ then a.m4 g₂ g₁ c₂ c₁ else 0 := by
    intro g₁ g₂ w₁ c₁ w₂ c₂
    by_cases hw : w₁ = w₂
    · subst hw; simp [oppAction, piPSUnrest3]
    · simp [oppAction, piPSUnrest3, hw, Ne.symm hw]
  have hInterUp : ∀ c₁ c₂ : Fin 4,
      (if c₁ = 0 then yνMat else yuMat) * M c₂ c₁ = M c₂ c₁ * (if c₂ = 0 then yνMat else yuMat) := by
    intro c₁ c₂
    ext g₁ g₂
    have h0 := congrFun (congrFun hord (false, g₁, 0, c₁)) (false, g₂, 2, c₂)
    simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.zero_apply] at h0
    have h1 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          C (false, g₁, 0, c₁) (false, k, wk, ck) *
            oppAction (piPSUnrest3 a) (false, k, wk, ck) (false, g₂, 2, c₂)) =
        ((if c₁ = 0 then yνMat else yuMat) * M c₂ c₁) g₁ g₂ := by
      simp_rw [hOppF]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (2 : Fin 4)]
      · rw [Finset.sum_eq_single c₁]
        · simp only [C, diracWitness96_comm_leftProj_apply, Fin.val_zero, Fin.val_two,
            ↓reduceIte, M, Matrix.of_apply]
          split_ifs <;> rfl
        · intro ck _ hck
          simp [C, diracWitness96_comm_leftProj_apply, Ne.symm hck]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [hwk]
      · intro h; exact absurd (Finset.mem_univ 2) h
    have h2 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          oppAction (piPSUnrest3 a) (false, g₁, 0, c₁) (false, k, wk, ck) *
            C (false, k, wk, ck) (false, g₂, 2, c₂)) =
        (M c₂ c₁ * (if c₂ = 0 then yνMat else yuMat)) g₁ g₂ := by
      simp_rw [hOppF]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · rw [Finset.sum_eq_single c₂]
        · simp only [C, diracWitness96_comm_leftProj_apply, Fin.val_zero, Fin.val_two,
            ↓reduceIte, M, Matrix.of_apply]
          split_ifs <;> rfl
        · intro ck _ hck
          simp [C, diracWitness96_comm_leftProj_apply, hck]
        · intro h; exact absurd (Finset.mem_univ c₂) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [Ne.symm hwk]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hz1 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          C (false, g₁, 0, c₁) (true, k, wk, ck) *
            oppAction (piPSUnrest3 a) (true, k, wk, ck) (false, g₂, 2, c₂)) = 0 := by
      simp [C, diracWitness96_comm_leftProj_apply]
    have hz2 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          oppAction (piPSUnrest3 a) (false, g₁, 0, c₁) (true, k, wk, ck) *
            C (true, k, wk, ck) (false, g₂, 2, c₂)) = 0 := by
      simp [C, diracWitness96_comm_leftProj_apply]
    rw [hz1, hz2, zero_add, zero_add, h1, h2] at h0
    exact sub_eq_zero.mp h0
  have hInterDn : ∀ c₁ c₂ : Fin 4,
      (if c₁ = 0 then yeMat else ydMat) * M c₂ c₁ = M c₂ c₁ * (if c₂ = 0 then yeMat else ydMat) := by
    intro c₁ c₂
    ext g₁ g₂
    have h0 := congrFun (congrFun hord (false, g₁, 1, c₁)) (false, g₂, 3, c₂)
    simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.zero_apply] at h0
    have h1 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          C (false, g₁, 1, c₁) (false, k, wk, ck) *
            oppAction (piPSUnrest3 a) (false, k, wk, ck) (false, g₂, 3, c₂)) =
        ((if c₁ = 0 then yeMat else ydMat) * M c₂ c₁) g₁ g₂ := by
      simp_rw [hOppF]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (3 : Fin 4)]
      · rw [Finset.sum_eq_single c₁]
        · simp only [C, diracWitness96_comm_leftProj_apply, Fin.val_one,
            show (3 : Fin 4).val = 3 from rfl, ↓reduceIte, M, Matrix.of_apply]
          split_ifs <;> rfl
        · intro ck _ hck
          simp [C, diracWitness96_comm_leftProj_apply, Ne.symm hck]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [hwk]
      · intro h; exact absurd (Finset.mem_univ 3) h
    have h2 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          oppAction (piPSUnrest3 a) (false, g₁, 1, c₁) (false, k, wk, ck) *
            C (false, k, wk, ck) (false, g₂, 3, c₂)) =
        (M c₂ c₁ * (if c₂ = 0 then yeMat else ydMat)) g₁ g₂ := by
      simp_rw [hOppF]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (1 : Fin 4)]
      · rw [Finset.sum_eq_single c₂]
        · simp only [C, diracWitness96_comm_leftProj_apply, Fin.val_one,
            show (3 : Fin 4).val = 3 from rfl, ↓reduceIte, M, Matrix.of_apply]
          split_ifs <;> rfl
        · intro ck _ hck
          simp [C, diracWitness96_comm_leftProj_apply, hck]
        · intro h; exact absurd (Finset.mem_univ c₂) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [Ne.symm hwk]
      · intro h; exact absurd (Finset.mem_univ 1) h
    have hz1 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          C (false, g₁, 1, c₁) (true, k, wk, ck) *
            oppAction (piPSUnrest3 a) (true, k, wk, ck) (false, g₂, 3, c₂)) = 0 := by
      simp [C, diracWitness96_comm_leftProj_apply]
    have hz2 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          oppAction (piPSUnrest3 a) (false, g₁, 1, c₁) (true, k, wk, ck) *
            C (true, k, wk, ck) (false, g₂, 3, c₂)) = 0 := by
      simp [C, diracWitness96_comm_leftProj_apply]
    rw [hz1, hz2, zero_add, zero_add, h1, h2] at h0
    exact sub_eq_zero.mp h0
  -- (1) Kill all leptoquark off-diagonals `c = 0 ↔ c.succ`
  have hLq1 : ∀ c : Fin 3, M c.succ 0 = 0 := fun c => by
    have h := hInterUp 0 c.succ
    simp only [↓reduceIte, Fin.succ_ne_zero] at h
    exact zero_of_yν_intertwine_yu h
  have hLq2 : ∀ c : Fin 3, M 0 c.succ = 0 := fun c => by
    have h := hInterUp c.succ 0
    simp only [↓reduceIte, Fin.succ_ne_zero] at h
    exact zero_of_yu_intertwine_yν h
  -- (2) Lock lepton entry `M 0 0 = lam • 1`
  have hYeInj : Function.Injective (![(1 : ℂ), 2, 3]) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> (try rfl) <;> norm_num at hij
  have hYuInj : Function.Injective (![(10 : ℂ), 20, 30]) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> (try rfl) <;> norm_num at hij
  have hM00_scalar : ∃ lam : ℂ, M 0 0 = lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hYe := hInterDn 0 0; simp only [↓reduceIte] at hYe
    have hYν := hInterUp 0 0; simp only [↓reduceIte] at hYν
    have hdiag := diag_of_comm_diag3 hYeInj hYe.symm
    exact scalar_of_diag_comm_tridiag hdiag hYν.symm (by norm_num [yνMat, ydMat])
      (by norm_num [yνMat, ydMat])
  obtain ⟨lam, hlam⟩ := hM00_scalar
  -- (3) Lock every quark color entry `M c₂.succ c₁.succ = m3 c₂ c₁ • 1`
  have hMqq_scalar : ∀ c₁ c₂ : Fin 3, ∃ z : ℂ, M c₂.succ c₁.succ = z • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    intro c₁ c₂
    have hYu := hInterUp c₁.succ c₂.succ; simp only [Fin.succ_ne_zero, ↓reduceIte] at hYu
    have hYd := hInterDn c₁.succ c₂.succ; simp only [Fin.succ_ne_zero, ↓reduceIte] at hYd
    have hdiag := diag_of_comm_diag3 hYuInj hYu.symm
    exact scalar_of_diag_comm_tridiag hdiag hYd.symm (by norm_num [ydMat]) (by norm_num [ydMat])
  let m3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun c₂ c₁ => M c₂.succ c₁.succ 0 0
  have hMqq_eq : ∀ c₁ c₂ : Fin 3, M c₂.succ c₁.succ = m3 c₂ c₁ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    intro c₁ c₂
    obtain ⟨z, hz⟩ := hMqq_scalar c₁ c₂
    have hz0 : m3 c₂ c₁ = z := by
      have := congrFun (congrFun hz 0) 0
      simpa [m3] using this
    rw [hz0]; exact hz
  refine ⟨lam, m3, fun g₁ g₂ => ?_⟩
  ext c₁ c₂
  have hEntry : a.m4 g₁ g₂ c₁ c₂ = M c₁ c₂ g₂ g₁ := rfl
  rw [hEntry]
  by_cases hc1 : c₁ = 0
  · subst hc1
    by_cases hc2 : c₂ = 0
    · subst hc2
      rw [hlam]
      by_cases hg : g₁ = g₂
      · subst hg; simp [smColorBlock]
      · simp [hg, Matrix.one_apply_ne (Ne.symm hg)]
    · rcases Fin.exists_succ_eq.mpr hc2 with ⟨c2', rfl⟩
      rw [hLq2 c2']
      by_cases hg : g₁ = g₂ <;> simp [smColorBlock, hg]
  · rcases Fin.exists_succ_eq.mpr hc1 with ⟨c1', rfl⟩
    by_cases hc2 : c₂ = 0
    · subst hc2
      rw [hLq1 c1']
      by_cases hg : g₁ = g₂ <;> simp [smColorBlock, hg]
    · rcases Fin.exists_succ_eq.mpr hc2 with ⟨c2', rfl⟩
      rw [hMqq_eq c2' c1']
      by_cases hg : g₁ = g₂
      · subst hg; simp [smColorBlock]
      · simp [hg, Matrix.one_apply_ne (Ne.symm hg)]

private lemma smColorBlock_isSM (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) (qL : QuatElem) :
    IsStandardModelElem ⟨⟨lam, 0⟩, qL, smColorBlock lam m3⟩ := by
  refine ⟨rfl, ?_, fun c => ⟨?_, ?_⟩⟩
  · simp [smColorBlock]
  · simp [smColorBlock]
  · simp [smColorBlock]

/-- On the non-replicated generation-diagonal algebra `a : Fin 3 → PatiSalamElem`, Connes order-one
    alone forces `IsStandardModelElem (a g)` and exact generation-uniformity of `qR` and `m4`. -/
private lemma diagPS3_qR_m4_uniform_SM_of_orderOne (a : Fin 3 → PatiSalamElem)
    (hself : matComm (matComm diracWitness96 (piPSGen a)) (oppAction (piPSGen a)) = 0)
    (hleft : matComm (matComm diracWitness96 (piPSGen (fun _ => leftProjElem)))
      (oppAction (piPSGen a)) = 0) :
    (∀ g : Fin 3, IsStandardModelElem (a g)) ∧
    ((a 0).qR = (a 1).qR ∧ (a 1).qR = (a 2).qR) ∧
    ((a 0).m4 = (a 1).m4 ∧ (a 1).m4 = (a 2).m4) := by
  have hleft' : matComm (matComm diracWitness96 (piPSGen (fun _ => leftProjElem)))
      (oppAction (piPSUnrest3 (diagPS3 a))) = 0 := by
    rwa [piPSUnrest3_diagPS3]
  obtain ⟨lam, m3, hm4⟩ := m4_locked_uniform_SM_of_orderOne_leftProj (diagPS3 a) hleft'
  have hm4_eq : ∀ g : Fin 3, (a g).m4 = smColorBlock lam m3 := fun g => by
    simpa [diagPS3] using hm4 g g
  -- Compute the `false → true` Majorana block of `C := [diracWitness96, piPSGen a]`
  set C := matComm diracWitness96 (piPSGen a)
  have hC_ft : ∀ (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4),
      C (false, g₁, w₁, c₁) (true, g₂, w₂, c₂) =
        (if w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 then majMat g₁ g₂ * (a g₂).m4 0 c₂ else 0) -
        (if w₂ = 0 ∧ c₂ = 0 ∧ c₁ = 0 then ewBlock (a g₁).qR (a g₁).qL w₁ 0 * majMat g₁ g₂ else 0) := by
    intro g₁ g₂ w₁ c₁ w₂ c₂
    simp only [C, matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    have hL :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          diracWitness96 (false, g₁, w₁, c₁) (true, k, wk, ck) *
            piPSGen a (true, k, wk, ck) (true, g₂, w₂, c₂)) =
        if w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 then majMat g₁ g₂ * (a g₂).m4 0 c₂ else 0 := by
      rw [Finset.sum_eq_single g₂]
      · rw [Finset.sum_eq_single (0 : Fin 4)]
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0
            · rcases h with ⟨rfl, rfl, rfl⟩; simp [diracWitness96, diracFull96, piPSGen]
            · simp only [h, ↓reduceIte, diracWitness96, diracFull96, piPSGen, Matrix.of_apply]
              by_cases hw1 : w₁ = 0 ∧ c₁ = 0
              · have hw2 : (0 : Fin 4) ≠ w₂ := fun hw => h ⟨hw1.1, hw1.2, hw.symm⟩
                simp [hw1.1, hw1.2, hw2]
              · simp [hw1]
          · intro ck _ hck; simp [diracWitness96, diracFull96, hck]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [diracWitness96, diracFull96, hwk]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
          simp [piPSGen, hk]
      · intro h; exact absurd (Finset.mem_univ g₂) h
    have hR :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          piPSGen a (false, g₁, w₁, c₁) (false, k, wk, ck) *
            diracWitness96 (false, k, wk, ck) (true, g₂, w₂, c₂)) =
        if w₂ = 0 ∧ c₂ = 0 ∧ c₁ = 0 then ewBlock (a g₁).qR (a g₁).qL w₁ 0 * majMat g₁ g₂ else 0 := by
      rw [Finset.sum_eq_single g₁]
      · rw [Finset.sum_eq_single (0 : Fin 4)]
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · by_cases h : w₂ = 0 ∧ c₂ = 0 ∧ c₁ = 0
            · rcases h with ⟨rfl, rfl, rfl⟩; simp [diracWitness96, diracFull96, piPSGen]
            · simp only [h, ↓reduceIte, diracWitness96, diracFull96, piPSGen, Matrix.of_apply]
              by_cases hc1 : c₁ = 0
              · have hw2 : ¬ (w₂ = 0 ∧ c₂ = 0) := fun hw => h ⟨hw.1, hw.2, hc1⟩
                simp [hc1, hw2]
              · simp [hc1]
          · intro ck _ hck; simp [diracWitness96, diracFull96, hck]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [diracWitness96, diracFull96, hwk]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
          simp [piPSGen, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ g₁) h
    have hz1 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          diracWitness96 (false, g₁, w₁, c₁) (false, k, wk, ck) *
            piPSGen a (false, k, wk, ck) (true, g₂, w₂, c₂)) = 0 := by simp [piPSGen]
    have hz2 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          piPSGen a (false, g₁, w₁, c₁) (true, k, wk, ck) *
            diracWitness96 (true, k, wk, ck) (true, g₂, w₂, c₂)) = 0 := by simp [piPSGen]
    rw [hL, hR, hz1, hz2, zero_add, add_zero]
  -- Extract `(a g).qR = ⟨lam, 0⟩` for every `g : Fin 3`
  have hmaj_ne : ∀ g : Fin 3, majMat g g ≠ 0 := by
    intro g; fin_cases g <;> norm_num [majMat, ydMat]
  have hqR_eq : ∀ g : Fin 3, (a g).qR = ⟨lam, 0⟩ := by
    intro g
    have hm40 : ∀ c : Fin 4, (a g).m4 0 c = if c = 0 then lam else 0 := fun c => by
      rw [hm4_eq g]
      fin_cases c <;> simp [smColorBlock]
    have hqRb : (a g).qR.b = 0 := by
      have h0 := congrFun (congrFun hself (false, g, 1, 0)) (true, g, 1, 0)
      simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, Matrix.zero_apply] at h0
      have h1 :
          (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
            C (false, g, 1, 0) (true, k, wk, ck) *
              oppAction (piPSGen a) (true, k, wk, ck) (true, g, 1, 0)) =
          -(star (a g).qR.b) ^ 2 * majMat g g := by
        rw [Finset.sum_eq_single g]
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · simp [hC_ft, oppAction, piPSGen, ewBlock, QuatElem.toMat]
              ring
            · intro ck _ hck; simp [hC_ft, hck]
            · intro h; exact absurd (Finset.mem_univ 0) h
          · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [hC_ft, hwk]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
            simp [oppAction, piPSGen, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ g) h
      have h2 :
          (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
            oppAction (piPSGen a) (false, g, 1, 0) (false, k, wk, ck) *
              C (false, k, wk, ck) (true, g, 1, 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun wk _ =>
          Finset.sum_eq_zero fun ck _ => by simp [hC_ft]
      have hz1 :
          (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
            C (false, g, 1, 0) (false, k, wk, ck) *
              oppAction (piPSGen a) (false, k, wk, ck) (true, g, 1, 0)) = 0 := by
        simp [oppAction, piPSGen]
      have hz2 :
          (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
            oppAction (piPSGen a) (false, g, 1, 0) (true, k, wk, ck) *
              C (true, k, wk, ck) (true, g, 1, 0)) = 0 := by
        simp [oppAction, piPSGen]
      rw [h1, h2, hz1, hz2, zero_add, add_zero, sub_zero] at h0
      have hsq : (star (a g).qR.b) ^ 2 * majMat g g = 0 := by linear_combination -h0
      have hsb := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right (hmaj_ne g))
      simpa using congrArg star hsb
    have hqRa : (a g).qR.a = lam := by
      have h0 := congrFun (congrFun hself (false, g, 0, 0)) (true, g, 0, 0)
      simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, Matrix.zero_apply] at h0
      have h1 :
          (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
            C (false, g, 0, 0) (true, k, wk, ck) *
              oppAction (piPSGen a) (true, k, wk, ck) (true, g, 0, 0)) =
          (majMat g g * lam - (a g).qR.a * majMat g g) * (a g).qR.a := by
        rw [Finset.sum_eq_single g]
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · simp [hC_ft, hm40, oppAction, piPSGen, ewBlock, QuatElem.toMat]
            · intro ck _ hck; simp [hC_ft, hm40, hck]
            · intro h; exact absurd (Finset.mem_univ 0) h
          · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [hC_ft, hwk]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
            simp [oppAction, piPSGen, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ g) h
      have h2 :
          (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
            oppAction (piPSGen a) (false, g, 0, 0) (false, k, wk, ck) *
              C (false, k, wk, ck) (true, g, 0, 0)) =
          lam * (majMat g g * lam - (a g).qR.a * majMat g g) := by
        rw [Finset.sum_eq_single g]
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · simp [hC_ft, hm40, oppAction, piPSGen, ewBlock, QuatElem.toMat]
            · intro ck _ hck; simp [hC_ft, hck]
            · intro h; exact absurd (Finset.mem_univ 0) h
          · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by
              simp [oppAction, piPSGen, hwk]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
            simp [oppAction, piPSGen, hk]
        · intro h; exact absurd (Finset.mem_univ g) h
      have hz1 :
          (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
            C (false, g, 0, 0) (false, k, wk, ck) *
              oppAction (piPSGen a) (false, k, wk, ck) (true, g, 0, 0)) = 0 := by
        simp [oppAction, piPSGen]
      have hz2 :
          (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
            oppAction (piPSGen a) (false, g, 0, 0) (true, k, wk, ck) *
              C (true, k, wk, ck) (true, g, 0, 0)) = 0 := by
        simp [oppAction, piPSGen]
      rw [h1, h2, hz1, hz2, zero_add, add_zero] at h0
      have hsq : ((a g).qR.a - lam) ^ 2 * majMat g g = 0 := by linear_combination -h0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right (hmaj_ne g)))
    exact quatElem_ext hqRa hqRb
  refine ⟨fun g => ?_, ⟨by rw [hqR_eq 0, hqR_eq 1], by rw [hqR_eq 1, hqR_eq 2]⟩,
    ⟨by rw [hm4_eq 0, hm4_eq 1], by rw [hm4_eq 1, hm4_eq 2]⟩⟩
  have hEq : a g = ⟨⟨lam, 0⟩, (a g).qL, smColorBlock lam m3⟩ :=
    patiSalamElem_ext (hqR_eq g) rfl (hm4_eq g)
  rw [hEq]
  exact smColorBlock_isSM lam m3 (a g).qL

private lemma weakSectorUnrest_opp_f
    (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) (qL : Fin 3 → Fin 3 → QuatElem)
    (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4) :
    oppAction (piPSUnrest3 (weakSectorUnrest lam m3 qL)) (false, g₁, w₁, c₁) (false, g₂, w₂, c₂) =
      if g₁ = g₂ ∧ w₁ = w₂ then smColorBlock lam m3 c₂ c₁ else 0 := by
  by_cases hg : g₁ = g₂ <;> by_cases hw : w₁ = w₂
  · subst hg; subst hw; simp [oppAction, piPSUnrest3, weakSectorUnrest]
  · simp [oppAction, piPSUnrest3, weakSectorUnrest, hg, hw, Ne.symm hw]
  · simp [oppAction, piPSUnrest3, weakSectorUnrest, hg, Ne.symm hg]
  · simp [oppAction, piPSUnrest3, weakSectorUnrest, hg, hw, Ne.symm hw]

private lemma weakSectorUnrest_opp_t
    (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) (qL : Fin 3 → Fin 3 → QuatElem)
    (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4) :
    oppAction (piPSUnrest3 (weakSectorUnrest lam m3 qL)) (true, g₁, w₁, c₁) (true, g₂, w₂, c₂) =
      if c₁ = c₂ then
        ewBlock (if g₂ = g₁ then ⟨lam, 0⟩ else ⟨0, 0⟩) (qL g₂ g₁) w₂ w₁
      else 0 := by
  by_cases hc : c₁ = c₂
  · subst hc; simp [oppAction, piPSUnrest3, weakSectorUnrest]
  · simp [oppAction, piPSUnrest3, weakSectorUnrest, hc, Ne.symm hc]

private lemma weakSectorUnrest_orderZero
    (lam₁ lam₂ : ℂ) (m3₁ m3₂ : Matrix (Fin 3) (Fin 3) ℂ)
    (qL₁ qL₂ : Fin 3 → Fin 3 → QuatElem) :
    matComm (piPSUnrest3 (weakSectorUnrest lam₁ m3₁ qL₁))
      (oppAction (piPSUnrest3 (weakSectorUnrest lam₂ m3₂ qL₂))) = 0 := by
  set a := weakSectorUnrest lam₁ m3₁ qL₁
  set b := weakSectorUnrest lam₂ m3₂ qL₂
  ext ⟨p, g₁, w₁, c₁⟩ ⟨q, g₂, w₂, c₂⟩
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.zero_apply]
  cases p <;> cases q
  · have hL :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          piPSUnrest3 a (false, g₁, w₁, c₁) (false, k, wk, ck) *
            oppAction (piPSUnrest3 b) (false, k, wk, ck) (false, g₂, w₂, c₂)) =
        ewBlock (a.qR g₁ g₂) (a.qL g₁ g₂) w₁ w₂ * smColorBlock lam₂ m3₂ c₂ c₁ := by
      simp_rw [b, weakSectorUnrest_opp_f]
      rw [Finset.sum_eq_single g₂]
      · rw [Finset.sum_eq_single w₂]
        · rw [Finset.sum_eq_single c₁]
          · simp [piPSUnrest3]
          · intro ck _ hck; simp [piPSUnrest3, Ne.symm hck]
          · intro h; exact absurd (Finset.mem_univ c₁) h
        · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [hwk]
        · intro h; exact absurd (Finset.mem_univ w₂) h
      · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by simp [hk]
      · intro h; exact absurd (Finset.mem_univ g₂) h
    have hR :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          oppAction (piPSUnrest3 b) (false, g₁, w₁, c₁) (false, k, wk, ck) *
            piPSUnrest3 a (false, k, wk, ck) (false, g₂, w₂, c₂)) =
        smColorBlock lam₂ m3₂ c₂ c₁ * ewBlock (a.qR g₁ g₂) (a.qL g₁ g₂) w₁ w₂ := by
      simp_rw [b, weakSectorUnrest_opp_f]
      rw [Finset.sum_eq_single g₁]
      · rw [Finset.sum_eq_single w₁]
        · rw [Finset.sum_eq_single c₂]
          · simp [piPSUnrest3]
          · intro ck _ hck; simp [piPSUnrest3, hck]
          · intro h; exact absurd (Finset.mem_univ c₂) h
        · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [Ne.symm hwk]
        · intro h; exact absurd (Finset.mem_univ w₁) h
      · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
          simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ g₁) h
    have hz1 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          piPSUnrest3 a (false, g₁, w₁, c₁) (true, k, wk, ck) *
            oppAction (piPSUnrest3 b) (true, k, wk, ck) (false, g₂, w₂, c₂)) = 0 := by
      simp [piPSUnrest3]
    have hz2 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          oppAction (piPSUnrest3 b) (false, g₁, w₁, c₁) (true, k, wk, ck) *
            piPSUnrest3 a (true, k, wk, ck) (false, g₂, w₂, c₂)) = 0 := by
      simp [piPSUnrest3]
    rw [hz1, hz2, zero_add, zero_add, hL, hR]; ring
  · simp [piPSUnrest3, oppAction]
  · simp [piPSUnrest3, oppAction]
  · have hL :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          piPSUnrest3 a (true, g₁, w₁, c₁) (true, k, wk, ck) *
            oppAction (piPSUnrest3 b) (true, k, wk, ck) (true, g₂, w₂, c₂)) =
        smColorBlock lam₁ m3₁ c₁ c₂ *
          ewBlock (if g₂ = g₁ then ⟨lam₂, 0⟩ else ⟨0, 0⟩) (qL₂ g₂ g₁) w₂ w₁ := by
      simp_rw [b, weakSectorUnrest_opp_t]
      rw [Finset.sum_eq_single g₁]
      · rw [Finset.sum_eq_single w₁]
        · rw [Finset.sum_eq_single c₂]
          · simp [piPSUnrest3, a, weakSectorUnrest]
          · intro ck _ hck; simp [hck]
          · intro h; exact absurd (Finset.mem_univ c₂) h
        · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [piPSUnrest3, Ne.symm hwk]
        · intro h; exact absurd (Finset.mem_univ w₁) h
      · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
          simp [piPSUnrest3, a, weakSectorUnrest, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ g₁) h
    have hR :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          oppAction (piPSUnrest3 b) (true, g₁, w₁, c₁) (true, k, wk, ck) *
            piPSUnrest3 a (true, k, wk, ck) (true, g₂, w₂, c₂)) =
        ewBlock (if g₂ = g₁ then ⟨lam₂, 0⟩ else ⟨0, 0⟩) (qL₂ g₂ g₁) w₂ w₁ *
          smColorBlock lam₁ m3₁ c₁ c₂ := by
      simp_rw [b, weakSectorUnrest_opp_t]
      rw [Finset.sum_eq_single g₂]
      · rw [Finset.sum_eq_single w₂]
        · rw [Finset.sum_eq_single c₁]
          · simp [piPSUnrest3, a, weakSectorUnrest]
          · intro ck _ hck; simp [Ne.symm hck]
          · intro h; exact absurd (Finset.mem_univ c₁) h
        · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [piPSUnrest3, hwk]
        · intro h; exact absurd (Finset.mem_univ w₂) h
      · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
          simp [piPSUnrest3, a, weakSectorUnrest, hk]
      · intro h; exact absurd (Finset.mem_univ g₂) h
    have hz1 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          piPSUnrest3 a (true, g₁, w₁, c₁) (false, k, wk, ck) *
            oppAction (piPSUnrest3 b) (false, k, wk, ck) (true, g₂, w₂, c₂)) = 0 := by
      simp [piPSUnrest3]
    have hz2 :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          oppAction (piPSUnrest3 b) (true, g₁, w₁, c₁) (false, k, wk, ck) *
            piPSUnrest3 a (false, k, wk, ck) (true, g₂, w₂, c₂)) = 0 := by
      simp [piPSUnrest3]
    rw [hz1, hz2, add_zero, add_zero, hL, hR]; ring

private lemma weakSectorUnrest_comm_tt
    (lam₁ : ℂ) (m3₁ : Matrix (Fin 3) (Fin 3) ℂ) (qL₁ : Fin 3 → Fin 3 → QuatElem)
    (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4) :
    matComm diracWitness96 (piPSUnrest3 (weakSectorUnrest lam₁ m3₁ qL₁))
      (true, g₁, w₁, c₁) (true, g₂, w₂, c₂) = 0 := by
  set a := weakSectorUnrest lam₁ m3₁ qL₁
  have hSm0 : ∀ c : Fin 4, smColorBlock lam₁ m3₁ 0 c = if c = 0 then lam₁ else 0 := fun c => by
    fin_cases c <;> simp [smColorBlock]
  have hSm0' : ∀ c : Fin 4, smColorBlock lam₁ m3₁ c 0 = if c = 0 then lam₁ else 0 := fun c => by
    fin_cases c <;> simp [smColorBlock]
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  have hz1 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
      diracWitness96 (true, g₁, w₁, c₁) (false, k, wk, ck) *
        piPSUnrest3 a (false, k, wk, ck) (true, g₂, w₂, c₂)) = 0 := by simp [piPSUnrest3]
  have hz2 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
      piPSUnrest3 a (true, g₁, w₁, c₁) (false, k, wk, ck) *
        diracWitness96 (false, k, wk, ck) (true, g₂, w₂, c₂)) = 0 := by simp [piPSUnrest3]
  have hL :
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        diracWitness96 (true, g₁, w₁, c₁) (true, k, wk, ck) *
          piPSUnrest3 a (true, k, wk, ck) (true, g₂, w₂, c₂)) =
      star (diracYukParticle96 yνMat yeMat yuMat ydMat g₁ g₂ w₁ c₁ w₂ c₁) *
        smColorBlock lam₁ m3₁ c₁ c₂ := by
    rw [Finset.sum_eq_single g₂]
    · rw [Finset.sum_eq_single w₂]
      · rw [Finset.sum_eq_single c₁]
        · simp [diracWitness96, diracFull96, piPSUnrest3, a, weakSectorUnrest]
        · intro ck _ hck; simp [diracWitness96, diracFull96, diracYukParticle96, Ne.symm hck]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [piPSUnrest3, hwk]
      · intro h; exact absurd (Finset.mem_univ w₂) h
    · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
        simp [piPSUnrest3, a, weakSectorUnrest, hk]
    · intro h; exact absurd (Finset.mem_univ g₂) h
  have hR :
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        piPSUnrest3 a (true, g₁, w₁, c₁) (true, k, wk, ck) *
          diracWitness96 (true, k, wk, ck) (true, g₂, w₂, c₂)) =
      smColorBlock lam₁ m3₁ c₁ c₂ *
        star (diracYukParticle96 yνMat yeMat yuMat ydMat g₁ g₂ w₁ c₂ w₂ c₂) := by
    rw [Finset.sum_eq_single g₁]
    · rw [Finset.sum_eq_single w₁]
      · rw [Finset.sum_eq_single c₂]
        · simp [diracWitness96, diracFull96, piPSUnrest3, a, weakSectorUnrest]
        · intro ck _ hck; simp [diracWitness96, diracFull96, diracYukParticle96, hck]
        · intro h; exact absurd (Finset.mem_univ c₂) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [piPSUnrest3, Ne.symm hwk]
      · intro h; exact absurd (Finset.mem_univ w₁) h
    · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
        simp [piPSUnrest3, a, weakSectorUnrest, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ g₁) h
  rw [hz1, hz2, add_zero, add_zero, hL, hR]
  by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0
  · subst h1; subst h2; ring
  · subst h1; rw [hSm0 c₂]; simp [h2]
  · subst h2; rw [hSm0' c₁]; simp [h1]
  · have hSame : diracYukParticle96 yνMat yeMat yuMat ydMat g₁ g₂ w₁ c₁ w₂ c₁ =
        diracYukParticle96 yνMat yeMat yuMat ydMat g₁ g₂ w₁ c₂ w₂ c₂ := by
      simp [diracYukParticle96, h1, h2]
    rw [hSame]; ring

private lemma weakSectorUnrest_comm_ft
    (lam₁ : ℂ) (m3₁ : Matrix (Fin 3) (Fin 3) ℂ) (qL₁ : Fin 3 → Fin 3 → QuatElem)
    (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4) :
    matComm diracWitness96 (piPSUnrest3 (weakSectorUnrest lam₁ m3₁ qL₁))
      (false, g₁, w₁, c₁) (true, g₂, w₂, c₂) = 0 := by
  set a := weakSectorUnrest lam₁ m3₁ qL₁
  have hSm0 : ∀ c : Fin 4, smColorBlock lam₁ m3₁ 0 c = if c = 0 then lam₁ else 0 := fun c => by
    fin_cases c <;> simp [smColorBlock]
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  have hz1 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
      diracWitness96 (false, g₁, w₁, c₁) (false, k, wk, ck) *
        piPSUnrest3 a (false, k, wk, ck) (true, g₂, w₂, c₂)) = 0 := by simp [piPSUnrest3]
  have hz2 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
      piPSUnrest3 a (false, g₁, w₁, c₁) (true, k, wk, ck) *
        diracWitness96 (true, k, wk, ck) (true, g₂, w₂, c₂)) = 0 := by simp [piPSUnrest3]
  have hL :
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        diracWitness96 (false, g₁, w₁, c₁) (true, k, wk, ck) *
          piPSUnrest3 a (true, k, wk, ck) (true, g₂, w₂, c₂)) =
      if w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0 then majMat g₁ g₂ * lam₁ else 0 := by
    rw [Finset.sum_eq_single g₂]
    · rw [Finset.sum_eq_single (0 : Fin 4)]
      · rw [Finset.sum_eq_single (0 : Fin 4)]
        · by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0
          · rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp [diracWitness96, diracFull96, piPSUnrest3, a, weakSectorUnrest, hSm0]
          · simp only [h, ↓reduceIte, diracWitness96, diracFull96, piPSUnrest3, a,
              weakSectorUnrest, Matrix.of_apply, hSm0]
            by_cases h1 : w₁ = 0 ∧ c₁ = 0
            · by_cases hw2 : w₂ = 0
              · subst hw2
                have hc2 : c₂ ≠ 0 := fun hc => h ⟨h1.1, h1.2, rfl, hc⟩
                simp [h1.1, h1.2, hc2]
              · simp [Ne.symm hw2]
            · simp [h1]
        · intro ck _ hck; simp [diracWitness96, diracFull96, hck]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [diracWitness96, diracFull96, hwk]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
        simp [piPSUnrest3, a, weakSectorUnrest, hk]
    · intro h; exact absurd (Finset.mem_univ g₂) h
  have hR :
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        piPSUnrest3 a (false, g₁, w₁, c₁) (false, k, wk, ck) *
          diracWitness96 (false, k, wk, ck) (true, g₂, w₂, c₂)) =
      if w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0 then lam₁ * majMat g₁ g₂ else 0 := by
    rw [Finset.sum_eq_single g₁]
    · rw [Finset.sum_eq_single (0 : Fin 4)]
      · rw [Finset.sum_eq_single (0 : Fin 4)]
        · by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0
          · rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp [diracWitness96, diracFull96, piPSUnrest3, a, weakSectorUnrest, ewBlock, QuatElem.toMat]
          · simp only [h, ↓reduceIte, diracWitness96, diracFull96, piPSUnrest3, a,
              weakSectorUnrest, Matrix.of_apply]
            by_cases hw1 : w₁ = 0
            · by_cases hc1 : c₁ = 0
              · have h2 : ¬ (w₂ = 0 ∧ c₂ = 0) := fun hx => h ⟨hw1, hc1, hx.1, hx.2⟩
                simp [hw1, hc1, h2]
              · simp [hc1]
            · have hew0 : ewBlock (⟨lam₁, 0⟩ : QuatElem) (qL₁ g₁ g₁) w₁ 0 = 0 := by
                fin_cases w₁
                · exact absurd rfl hw1
                · simp [ewBlock, QuatElem.toMat]
                · simp [ewBlock]
                · simp [ewBlock]
              simp [hew0]
        · intro ck _ hck; simp [diracWitness96, diracFull96, hck]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [diracWitness96, diracFull96, hwk]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro k _ hk
      refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => ?_
      by_cases hwk : wk = 0
      · subst hwk
        have hew : ewBlock (if g₁ = k then ⟨lam₁, 0⟩ else ⟨0, 0⟩) (qL₁ g₁ k) w₁ 0 = 0 := by
          simp only [Ne.symm hk, ↓reduceIte]
          fin_cases w₁ <;> simp [ewBlock, QuatElem.toMat]
        simp [piPSUnrest3, a, weakSectorUnrest, hew]
      · simp [diracWitness96, diracFull96, hwk]
    · intro h; exact absurd (Finset.mem_univ g₁) h
  rw [hz1, hz2, add_zero, zero_add, hL, hR]
  by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0 <;> simp [h, mul_comm]

private lemma weakSectorUnrest_comm_tf
    (lam₁ : ℂ) (m3₁ : Matrix (Fin 3) (Fin 3) ℂ) (qL₁ : Fin 3 → Fin 3 → QuatElem)
    (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4) :
    matComm diracWitness96 (piPSUnrest3 (weakSectorUnrest lam₁ m3₁ qL₁))
      (true, g₁, w₁, c₁) (false, g₂, w₂, c₂) = 0 := by
  set a := weakSectorUnrest lam₁ m3₁ qL₁
  have hSm0' : ∀ c : Fin 4, smColorBlock lam₁ m3₁ c 0 = if c = 0 then lam₁ else 0 := fun c => by
    fin_cases c <;> simp [smColorBlock]
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  have hz1 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
      diracWitness96 (true, g₁, w₁, c₁) (true, k, wk, ck) *
        piPSUnrest3 a (true, k, wk, ck) (false, g₂, w₂, c₂)) = 0 := by simp [piPSUnrest3]
  have hz2 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
      piPSUnrest3 a (true, g₁, w₁, c₁) (false, k, wk, ck) *
        diracWitness96 (false, k, wk, ck) (false, g₂, w₂, c₂)) = 0 := by simp [piPSUnrest3]
  have hL :
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        diracWitness96 (true, g₁, w₁, c₁) (false, k, wk, ck) *
          piPSUnrest3 a (false, k, wk, ck) (false, g₂, w₂, c₂)) =
      if w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0 then star (majMat g₂ g₁) * lam₁ else 0 := by
    rw [Finset.sum_eq_single g₂]
    · rw [Finset.sum_eq_single (0 : Fin 4)]
      · rw [Finset.sum_eq_single (0 : Fin 4)]
        · by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0
          · rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp [diracWitness96, diracFull96, piPSUnrest3, a, weakSectorUnrest, ewBlock, QuatElem.toMat]
          · simp only [h, ↓reduceIte, diracWitness96, diracFull96, piPSUnrest3, a,
              weakSectorUnrest, Matrix.of_apply]
            by_cases hw2 : w₂ = 0
            · by_cases hc2 : c₂ = 0
              · have h1 : ¬ (w₁ = 0 ∧ c₁ = 0) := fun hx => h ⟨hx.1, hx.2, hw2, hc2⟩
                simp [hw2, hc2, h1]
              · simp [Ne.symm hc2]
            · have hew0 : ewBlock (⟨lam₁, 0⟩ : QuatElem) (qL₁ g₂ g₂) 0 w₂ = 0 := by
                fin_cases w₂
                · exact absurd rfl hw2
                · simp [ewBlock, QuatElem.toMat]
                · simp [ewBlock]
                · simp [ewBlock]
              simp [hew0]
        · intro ck _ hck; simp [diracWitness96, diracFull96, hck]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [diracWitness96, diracFull96, hwk]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro k _ hk
      refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => ?_
      by_cases hwk : wk = 0
      · subst hwk
        have hew : ewBlock (if k = g₂ then ⟨lam₁, 0⟩ else ⟨0, 0⟩) (qL₁ k g₂) 0 w₂ = 0 := by
          simp only [hk, ↓reduceIte]
          fin_cases w₂ <;> simp [ewBlock, QuatElem.toMat]
        simp [piPSUnrest3, a, weakSectorUnrest, hew]
      · simp [diracWitness96, diracFull96, hwk]
    · intro h; exact absurd (Finset.mem_univ g₂) h
  have hR :
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        piPSUnrest3 a (true, g₁, w₁, c₁) (true, k, wk, ck) *
          diracWitness96 (true, k, wk, ck) (false, g₂, w₂, c₂)) =
      if w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0 then lam₁ * star (majMat g₂ g₁) else 0 := by
    rw [Finset.sum_eq_single g₁]
    · rw [Finset.sum_eq_single (0 : Fin 4)]
      · rw [Finset.sum_eq_single (0 : Fin 4)]
        · by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0
          · rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp [diracWitness96, diracFull96, piPSUnrest3, a, weakSectorUnrest, hSm0']
          · simp only [h, ↓reduceIte, diracWitness96, diracFull96, piPSUnrest3, a,
              weakSectorUnrest, Matrix.of_apply, hSm0']
            by_cases hw1 : w₁ = 0
            · by_cases hc1 : c₁ = 0
              · have h2 : ¬ (w₂ = 0 ∧ c₂ = 0) := fun hx => h ⟨hw1, hc1, hx.1, hx.2⟩
                simp [hw1, hc1, h2]
              · simp [hc1]
            · simp [hw1]
        · intro ck _ hck; simp [diracWitness96, diracFull96, hck]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [diracWitness96, diracFull96, hwk]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
        simp [piPSUnrest3, a, weakSectorUnrest, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ g₁) h
  rw [hz1, hz2, zero_add, add_zero, hL, hR]
  by_cases h : w₁ = 0 ∧ c₁ = 0 ∧ w₂ = 0 ∧ c₂ = 0 <;> simp [h, mul_comm]

private lemma weakSectorUnrest_comm_ff_diag
    (lam₁ : ℂ) (m3₁ : Matrix (Fin 3) (Fin 3) ℂ) (qL₁ : Fin 3 → Fin 3 → QuatElem)
    (g₁ g₂ : Fin 3) (w₁ c₁ w₂ c₂ : Fin 4) (hne : c₁ ≠ c₂) :
    matComm diracWitness96 (piPSUnrest3 (weakSectorUnrest lam₁ m3₁ qL₁))
      (false, g₁, w₁, c₁) (false, g₂, w₂, c₂) = 0 := by
  set a := weakSectorUnrest lam₁ m3₁ qL₁
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  have hz1 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
      diracWitness96 (false, g₁, w₁, c₁) (false, k, wk, ck) *
        piPSUnrest3 a (false, k, wk, ck) (false, g₂, w₂, c₂)) = 0 :=
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
      by_cases hc : c₁ = ck
      · subst hc; simp [piPSUnrest3, hne]
      · simp [diracWitness96, diracFull96, diracYukParticle96, hc]
  have hz2 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
      diracWitness96 (false, g₁, w₁, c₁) (true, k, wk, ck) *
        piPSUnrest3 a (true, k, wk, ck) (false, g₂, w₂, c₂)) = 0 := by simp [piPSUnrest3]
  have hz3 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
      piPSUnrest3 a (false, g₁, w₁, c₁) (false, k, wk, ck) *
        diracWitness96 (false, k, wk, ck) (false, g₂, w₂, c₂)) = 0 :=
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
      by_cases hc : c₁ = ck
      · subst hc; simp [diracWitness96, diracFull96, diracYukParticle96, hne]
      · simp [piPSUnrest3, hc]
  have hz4 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
      piPSUnrest3 a (false, g₁, w₁, c₁) (true, k, wk, ck) *
        diracWitness96 (true, k, wk, ck) (false, g₂, w₂, c₂)) = 0 := by simp [piPSUnrest3]
  rw [hz1, hz2, hz3, hz4]; ring

private lemma weakSectorUnrest_comm_ff_same_color
    (lam₁ : ℂ) (m3₁ : Matrix (Fin 3) (Fin 3) ℂ) (qL₁ : Fin 3 → Fin 3 → QuatElem)
    (g₁ g₂ : Fin 3) (w₁ w₂ c₁ c₂ : Fin 4) (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) :
    matComm diracWitness96 (piPSUnrest3 (weakSectorUnrest lam₁ m3₁ qL₁))
      (false, g₁, w₁, c₁) (false, g₂, w₂, c₁) =
    matComm diracWitness96 (piPSUnrest3 (weakSectorUnrest lam₁ m3₁ qL₁))
      (false, g₁, w₁, c₂) (false, g₂, w₂, c₂) := by
  set a := weakSectorUnrest lam₁ m3₁ qL₁
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  have hF1 : ∀ c : Fin 4, c ≠ 0 →
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        diracWitness96 (false, g₁, w₁, c) (false, k, wk, ck) *
          piPSUnrest3 a (false, k, wk, ck) (false, g₂, w₂, c)) =
      ∑ k : Fin 3, ∑ wk : Fin 4,
        diracYukParticle96 yνMat yeMat yuMat ydMat g₁ k w₁ 1 wk 1 *
          ewBlock (a.qR k g₂) (a.qL k g₂) wk w₂ := fun c hc => by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun wk _ => ?_
    rw [Finset.sum_eq_single c]
    · simp [diracWitness96, diracFull96, diracYukParticle96, piPSUnrest3, hc]
    · intro ck _ hck; simp [piPSUnrest3, hck]
    · intro h; exact absurd (Finset.mem_univ c) h
  have hF2 : ∀ c : Fin 4, c ≠ 0 →
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        piPSUnrest3 a (false, g₁, w₁, c) (false, k, wk, ck) *
          diracWitness96 (false, k, wk, ck) (false, g₂, w₂, c)) =
      ∑ k : Fin 3, ∑ wk : Fin 4,
        ewBlock (a.qR g₁ k) (a.qL g₁ k) w₁ wk *
          diracYukParticle96 yνMat yeMat yuMat ydMat k g₂ wk 1 w₂ 1 := fun c hc => by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun wk _ => ?_
    rw [Finset.sum_eq_single c]
    · simp [diracWitness96, diracFull96, diracYukParticle96, piPSUnrest3, hc]
    · intro ck _ hck; simp [piPSUnrest3, Ne.symm hck]
    · intro h; exact absurd (Finset.mem_univ c) h
  have hz : ∀ c : Fin 4,
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        diracWitness96 (false, g₁, w₁, c) (true, k, wk, ck) *
          piPSUnrest3 a (true, k, wk, ck) (false, g₂, w₂, c)) = 0 ∧
      (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        piPSUnrest3 a (false, g₁, w₁, c) (true, k, wk, ck) *
          diracWitness96 (true, k, wk, ck) (false, g₂, w₂, c)) = 0 := fun _ => by simp [piPSUnrest3]
  rw [hF1 c₁ hc1, hF1 c₂ hc2, hF2 c₁ hc1, hF2 c₂ hc2, (hz c₁).1, (hz c₁).2, (hz c₂).1, (hz c₂).2]

/-- Sharp weak-sector decoupling obstruction: `I_3 ⊗ ℂ ⊕ M_3(ℍ_L) ⊕ I_3 ⊗ M_3(ℂ)` with
    completely arbitrary off-diagonal generation-mixing `qL` satisfies BOTH order-zero and full
    Connes order-one identically against `diracWitness96`. -/
private lemma weakSectorUnrest_orderZero_and_orderOne
    (lam₁ lam₂ : ℂ) (m3₁ m3₂ : Matrix (Fin 3) (Fin 3) ℂ)
    (qL₁ qL₂ : Fin 3 → Fin 3 → QuatElem) :
    let a := weakSectorUnrest lam₁ m3₁ qL₁
    let b := weakSectorUnrest lam₂ m3₂ qL₂
    matComm (piPSUnrest3 a) (oppAction (piPSUnrest3 b)) = 0 ∧
    matComm (matComm diracWitness96 (piPSUnrest3 a)) (oppAction (piPSUnrest3 b)) = 0 := by
  refine ⟨weakSectorUnrest_orderZero lam₁ lam₂ m3₁ m3₂ qL₁ qL₂, ?_⟩
  set a := weakSectorUnrest lam₁ m3₁ qL₁
  set b := weakSectorUnrest lam₂ m3₂ qL₂
  set C := matComm diracWitness96 (piPSUnrest3 a)
  ext ⟨p, g₁, w₁, c₁⟩ ⟨q, g₂, w₂, c₂⟩
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.zero_apply]
  cases p <;> cases q
  · have hz1 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        C (false, g₁, w₁, c₁) (true, k, wk, ck) *
          oppAction (piPSUnrest3 b) (true, k, wk, ck) (false, g₂, w₂, c₂)) = 0 := by
      simp [C, a, weakSectorUnrest_comm_ft]
    have hz2 : (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
        oppAction (piPSUnrest3 b) (false, g₁, w₁, c₁) (true, k, wk, ck) *
          C (true, k, wk, ck) (false, g₂, w₂, c₂)) = 0 := by
      simp [C, a, weakSectorUnrest_comm_tf]
    have hL :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          C (false, g₁, w₁, c₁) (false, k, wk, ck) *
            oppAction (piPSUnrest3 b) (false, k, wk, ck) (false, g₂, w₂, c₂)) =
        C (false, g₁, w₁, c₁) (false, g₂, w₂, c₁) * smColorBlock lam₂ m3₂ c₂ c₁ := by
      simp_rw [b, weakSectorUnrest_opp_f]
      rw [Finset.sum_eq_single g₂]
      · rw [Finset.sum_eq_single w₂]
        · rw [Finset.sum_eq_single c₁]
          · simp
          · intro ck _ hck
            rw [show C (false, g₁, w₁, c₁) (false, g₂, w₂, ck) = 0 from
              weakSectorUnrest_comm_ff_diag lam₁ m3₁ qL₁ g₁ g₂ w₁ c₁ w₂ ck (Ne.symm hck), zero_mul]
          · intro h; exact absurd (Finset.mem_univ c₁) h
        · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [hwk]
        · intro h; exact absurd (Finset.mem_univ w₂) h
      · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by simp [hk]
      · intro h; exact absurd (Finset.mem_univ g₂) h
    have hR :
        (∑ k : Fin 3, ∑ wk : Fin 4, ∑ ck : Fin 4,
          oppAction (piPSUnrest3 b) (false, g₁, w₁, c₁) (false, k, wk, ck) *
            C (false, k, wk, ck) (false, g₂, w₂, c₂)) =
        smColorBlock lam₂ m3₂ c₂ c₁ * C (false, g₁, w₁, c₂) (false, g₂, w₂, c₂) := by
      simp_rw [b, weakSectorUnrest_opp_f]
      rw [Finset.sum_eq_single g₁]
      · rw [Finset.sum_eq_single w₁]
        · rw [Finset.sum_eq_single c₂]
          · simp
          · intro ck _ hck
            rw [show C (false, g₁, w₁, ck) (false, g₂, w₂, c₂) = 0 from
              weakSectorUnrest_comm_ff_diag lam₁ m3₁ qL₁ g₁ g₂ w₁ ck w₂ c₂ hck, mul_zero]
          · intro h; exact absurd (Finset.mem_univ c₂) h
        · intro wk _ hwk; refine Finset.sum_eq_zero fun ck _ => by simp [Ne.symm hwk]
        · intro h; exact absurd (Finset.mem_univ w₁) h
      · intro k _ hk; refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => by
          simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ g₁) h
    rw [hz1, hz2, zero_add, zero_add, hL, hR]
    by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0
    · subst h1; subst h2; ring
    · subst h1
      have h0 : smColorBlock lam₂ m3₂ c₂ 0 = 0 := by
        fin_cases c₂
        · exact absurd rfl h2
        · simp [smColorBlock]
        · simp [smColorBlock]
        · simp [smColorBlock]
      rw [h0]; ring
    · subst h2
      have h0 : smColorBlock lam₂ m3₂ 0 c₁ = 0 := by
        fin_cases c₁
        · exact absurd rfl h1
        · simp [smColorBlock]
        · simp [smColorBlock]
        · simp [smColorBlock]
      rw [h0]; ring
    · rw [show C (false, g₁, w₁, c₁) (false, g₂, w₂, c₁) = C (false, g₁, w₁, c₂) (false, g₂, w₂, c₂) from
        weakSectorUnrest_comm_ff_same_color lam₁ m3₁ qL₁ g₁ g₂ w₁ w₂ c₁ c₂ h1 h2]; ring
  · simp only [C, a, weakSectorUnrest_comm_ft, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
    simp [oppAction, piPSUnrest3]
  · simp only [C, a, weakSectorUnrest_comm_tf, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    simp [oppAction, piPSUnrest3]
  · simp [C, a, weakSectorUnrest_comm_tt, weakSectorUnrest_comm_ft, weakSectorUnrest_comm_tf]

/-- Exact characterization of CKM flavor-space commutativity: kills all off-diagonal generation
    mixing and locks the quaternion across all three generations while preserving all of `ℍ`. -/
private lemma commutesWithCKM_iff (Q : Fin 3 → Fin 3 → QuatElem) :
    CommutesWithCKM Q ↔
      ∃ q : QuatElem, ∀ g₁ g₂ : Fin 3, Q g₁ g₂ = if g₁ = g₂ then q else ⟨0, 0⟩ := by
  have hYuSq : yuMatᴴ * yuMat = Matrix.diagonal ![(100 : ℂ), 400, 900] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [yuMat, Matrix.mul_apply, Fin.sum_univ_three]; try norm_num)
  have hYuSqInj : Function.Injective ![(100 : ℂ), 400, 900] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> (try rfl) <;> norm_num at hij
  have hYdSq01 : (ydMatᴴ * ydMat) 0 1 ≠ 0 := by
    simp [ydMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, map_ofNat]; norm_num
  have hYdSq12 : (ydMatᴴ * ydMat) 1 2 ≠ 0 := by
    simp [ydMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, map_ofNat]; norm_num
  constructor
  · rintro ⟨haU, haD, hbU, hbD⟩
    rw [hYuSq] at haU hbU
    have haDiag := diag_of_comm_diag3 hYuSqInj haU
    have hbDiag := diag_of_comm_diag3 hYuSqInj hbU
    obtain ⟨qa, hqa⟩ := scalar_of_diag_comm_tridiag haDiag haD hYdSq01 hYdSq12
    obtain ⟨qb, hqb⟩ := scalar_of_diag_comm_tridiag hbDiag hbD hYdSq01 hYdSq12
    refine ⟨⟨qa, qb⟩, fun g₁ g₂ => ?_⟩
    have ha' := congrFun (congrFun hqa g₁) g₂
    have hb' := congrFun (congrFun hqb g₁) g₂
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at ha' hb'
    by_cases hg : g₁ = g₂
    · subst hg
      simp only [Matrix.one_apply_eq, mul_one] at ha' hb'
      simpa using quatElem_ext ha' hb'
    · simp only [Matrix.one_apply_ne hg, mul_zero] at ha' hb'
      simpa [hg] using quatElem_ext ha' hb'
  · rintro ⟨q, hq⟩
    have hQa : (Matrix.of fun g₁ g₂ => (Q g₁ g₂).a) = q.a • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext g₁ g₂
      by_cases hg : g₁ = g₂
      · subst hg; simp [hq g₁ g₁]
      · simp [hq g₁ g₂, hg]
    have hQb : (Matrix.of fun g₁ g₂ => (Q g₁ g₂).b) = q.b • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext g₁ g₂
      by_cases hg : g₁ = g₂
      · subst hg; simp [hq g₁ g₁]
      · simp [hq g₁ g₂, hg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hQa, hQb, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]

/-- Full closure of unrestricted `UnrestrictedPS3` under Connes order-one + CKM flavor covariance
    uniquely to generation-replicated `I_3 ⊗ (ℂ ⊕ ℍ_L ⊕ M_3(ℂ))`. -/
private lemma unrestPS3_closure_to_replicated_SM (a : UnrestrictedPS3)
    (hself : matComm (matComm diracWitness96 (piPSUnrest3 a)) (oppAction (piPSUnrest3 a)) = 0)
    (hleft : matComm (matComm diracWitness96 (piPSGen (fun _ => leftProjElem)))
      (oppAction (piPSUnrest3 a)) = 0)
    (hCKMR : CommutesWithCKM a.qR) (hCKML : CommutesWithCKM a.qL) :
    ∃ s : PatiSalamElem, IsStandardModelElem s ∧ piPSUnrest3 a = piPSGen (fun _ => s) := by
  obtain ⟨lam, m3, hm4⟩ := m4_locked_uniform_SM_of_orderOne_leftProj a hleft
  obtain ⟨qR₀, hqR⟩ := (commutesWithCKM_iff a.qR).mp hCKMR
  obtain ⟨qL₀, hqL⟩ := (commutesWithCKM_iff a.qL).mp hCKML
  let d : Fin 3 → PatiSalamElem := fun _ => ⟨qR₀, qL₀, smColorBlock lam m3⟩
  have ha_eq : a = diagPS3 d := by
    cases a
    simp only [diagPS3, d, UnrestrictedPS3.mk.injEq]
    refine ⟨funext fun g₁ => funext fun g₂ => hqR g₁ g₂,
      funext fun g₁ => funext fun g₂ => hqL g₁ g₂,
      funext fun g₁ => funext fun g₂ => hm4 g₁ g₂⟩
  rw [ha_eq, piPSUnrest3_diagPS3] at hself hleft ⊢
  have hSM := (diagPS3_qR_m4_uniform_SM_of_orderOne d hself hleft).1 0
  exact ⟨⟨qR₀, qL₀, smColorBlock lam m3⟩, hSM, rfl⟩

end NonReplicatedM96Proofs

/-- **Headline Theorem 4 (Non-Replicated `96`-Dimensional Connes Order-One Rigidity, Weak-Sector
Obstruction, and CKM Flavor-Mixing Closure).**
Working directly on the non-replicated three-generation `J`-doubled fermion Hilbert space
`HFIdx 3 = Bool × Fin 3 × Fin 4 × Fin 4` (`dim = 96`) with explicit Hermitian, KO-dimension-6 real
Dirac operator `diracWitness96 = D_Yuk(Y_ν, Y_e, Y_u, Y_d) + D_Maj(M_R)` carrying non-commuting
CKM quark mixing, PMNS neutrino mixing, and invertible connected Majorana coupling:
1. Operator & mixing verification: `Fintype.card (HFIdx 3) = 96`, `diracWitness96ᴴ = diracWitness96`,
   `oppAction diracWitness96 = diracWitness96`, `majMatᵀ = majMat ∧ majMat.det ≠ 0`, irreducible
   three-generation connectivity of `majMat`, `ydMat`, `yνMat`, and `ydMatᴴ * ydMat`, and genuine
   CKM non-commutativity `(yuMatᴴ * yuMat) * (ydMatᴴ * ydMat) ≠ (ydMatᴴ * ydMat) * (yuMatᴴ * yuMat)`;
2. Unrestricted `M_3(M_4(ℂ))` rigidity from Connes order-one alone: for ANY `a : UnrestrictedPS3`,
   `[[D_F, π(e_L)], π(a)°] = 0` kills all off-diagonal generation mixing and all leptoquark entries
   in `a.m4`, locking `a.m4` to generation-uniform `I_3 ⊗ (ℂ ⊕ M_3(ℂ))`;
3. Non-replicated generation-diagonal `a : Fin 3 → PatiSalamElem` rigidity from Connes order-one
   alone: `[[D_F, π(a)], π(a)°] = 0` and `[[D_F, π(e_L)], π(a)°] = 0` force
   `∀ g, IsStandardModelElem (a g)` and automatic generation uniformity of BOTH `qR` and `m4`;
4. Sharp left-handed weak decoupling obstruction: every element of `I_3 ⊗ ℂ ⊕ M_3(ℍ_L) ⊕ I_3 ⊗ M_3(ℂ)`
   with completely arbitrary off-diagonal generation-mixing `qL` (witnessed by `offDiagWeakMix 0 1 ≠ 0`)
   satisfies BOTH order-zero and full Connes order-one identically;
5. Exact CKM flavor-commutant closure: `CommutesWithCKM Q ↔ ∃ q, Q = q ⊗ I_3`, reducing the full
   unrestricted `96`-dimensional algebra (and its diagonal subalgebra `Fin 3 → PatiSalamElem`)
   uniquely to generation-replicated single-generation `I_3 ⊗ (ℂ ⊕ ℍ_L ⊕ M_3(ℂ))`. -/
theorem thm_non_replicated_m96_connes_order_one_and_generation_mixing :
    (Fintype.card (HFIdx 3) = 96 ∧
      diracWitness96ᴴ = diracWitness96 ∧
      oppAction diracWitness96 = diracWitness96 ∧
      IsStandardModelElem leftProjElem ∧
      majMatᵀ = majMat ∧ majMat.det ≠ 0 ∧ HasConnectedSupport majMat ∧
      HasConnectedSupport ydMat ∧ HasConnectedSupport yνMat ∧
      HasConnectedSupport (ydMatᴴ * ydMat) ∧
      (yuMatᴴ * yuMat) * (ydMatᴴ * ydMat) ≠ (ydMatᴴ * ydMat) * (yuMatᴴ * yuMat)) ∧
    (∀ a : UnrestrictedPS3,
      matComm (matComm diracWitness96 (piPSGen (fun _ => leftProjElem)))
        (oppAction (piPSUnrest3 a)) = 0 →
      ∃ (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ),
        ∀ g₁ g₂ : Fin 3, a.m4 g₁ g₂ = if g₁ = g₂ then smColorBlock lam m3 else 0) ∧
    (∀ a : Fin 3 → PatiSalamElem,
      matComm (matComm diracWitness96 (piPSGen a)) (oppAction (piPSGen a)) = 0 →
      matComm (matComm diracWitness96 (piPSGen (fun _ => leftProjElem)))
        (oppAction (piPSGen a)) = 0 →
      (∀ g : Fin 3, IsStandardModelElem (a g)) ∧
      ((a 0).qR = (a 1).qR ∧ (a 1).qR = (a 2).qR) ∧
      ((a 0).m4 = (a 1).m4 ∧ (a 1).m4 = (a 2).m4)) ∧
    ((∀ (lam₁ lam₂ : ℂ) (m3₁ m3₂ : Matrix (Fin 3) (Fin 3) ℂ)
        (qL₁ qL₂ : Fin 3 → Fin 3 → QuatElem),
      matComm (piPSUnrest3 (weakSectorUnrest lam₁ m3₁ qL₁))
        (oppAction (piPSUnrest3 (weakSectorUnrest lam₂ m3₂ qL₂))) = 0 ∧
      matComm (matComm diracWitness96 (piPSUnrest3 (weakSectorUnrest lam₁ m3₁ qL₁)))
        (oppAction (piPSUnrest3 (weakSectorUnrest lam₂ m3₂ qL₂))) = 0) ∧
      offDiagWeakMix 0 1 ≠ ⟨0, 0⟩) ∧
    ((∀ Q : Fin 3 → Fin 3 → QuatElem,
      CommutesWithCKM Q ↔
        ∃ q : QuatElem, ∀ g₁ g₂ : Fin 3, Q g₁ g₂ = if g₁ = g₂ then q else ⟨0, 0⟩) ∧
      (∀ a : UnrestrictedPS3,
        matComm (matComm diracWitness96 (piPSUnrest3 a)) (oppAction (piPSUnrest3 a)) = 0 →
        matComm (matComm diracWitness96 (piPSGen (fun _ => leftProjElem)))
          (oppAction (piPSUnrest3 a)) = 0 →
        CommutesWithCKM a.qR → CommutesWithCKM a.qL →
        ∃ s : PatiSalamElem, IsStandardModelElem s ∧ piPSUnrest3 a = piPSGen (fun _ => s)) ∧
      (∀ a : Fin 3 → PatiSalamElem,
        matComm (matComm diracWitness96 (piPSGen a)) (oppAction (piPSGen a)) = 0 →
        matComm (matComm diracWitness96 (piPSGen (fun _ => leftProjElem)))
          (oppAction (piPSGen a)) = 0 →
        CommutesWithCKM (diagPS3 a).qL →
        (∀ g : Fin 3, IsStandardModelElem (a g)) ∧ a 0 = a 1 ∧ a 1 = a 2)) := by
  refine ⟨?_, m4_locked_uniform_SM_of_orderOne_leftProj, diagPS3_qR_m4_uniform_SM_of_orderOne,
    ⟨weakSectorUnrest_orderZero_and_orderOne, ?_⟩,
    ⟨commutesWithCKM_iff, unrestPS3_closure_to_replicated_SM, ?_⟩⟩
  · refine ⟨card_HFIdx_three, diracFull96_hermitian _ _ _ _ _,
      diracFull96_oppAction _ _ _ _ _ ydMat_transpose, ?_,
      ydMat_transpose, ydMat_det_ne_zero, ydMat_connected,
      ydMat_connected, ydMat_connected, ydMat_sq_connected, ckm_noncommuting⟩
    exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · intro h
    have ha := congrArg QuatElem.a h
    simp [offDiagWeakMix] at ha
  · intro a hself hleft hCKML
    obtain ⟨hSM, ⟨hqR01, hqR12⟩, ⟨hm401, hm412⟩⟩ :=
      diagPS3_qR_m4_uniform_SM_of_orderOne a hself hleft
    obtain ⟨qL₀, hqL⟩ := (commutesWithCKM_iff (diagPS3 a).qL).mp hCKML
    have hqL_eq : ∀ g : Fin 3, (a g).qL = qL₀ := fun g => by
      simpa [diagPS3] using hqL g g
    refine ⟨hSM, patiSalamElem_ext hqR01 (by rw [hqL_eq 0, hqL_eq 1]) hm401,
      patiSalamElem_ext hqR12 (by rw [hqL_eq 1, hqL_eq 2]) hm412⟩

end NonEuclideanSchlafliDataProcessingAndTwoLoopRGE
end Work
