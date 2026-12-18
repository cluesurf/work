module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Matrix

/-!
# Finite-Dimensional Stone Converse, Modular KMS Uniqueness, Petz Recovery, and C*-Tsirelson Bound

Scope:
Proves four foundational operator-algebraic theorems from first principles:
1. `thm_finite_dim_stone_theorem_converse`: continuity-only converse to Stone's theorem in every
   finite dimension `n` via Gårding mollification, Neumann-series invertibility, and FTC-1.
2. `thm_modular_flow_kms_uniqueness_and_strip_analyticity`: complex-time modular powers `matPow`
   and flow `modularFlow`, group/automorphism laws, entire correlation analyticity (including the
   KMS strip), exact KMS boundary identity at `z = t - i`, and exact KMS state uniqueness.
3. `thm_kraus_cptp_petz_recovery_channel_and_sufficiency`: explicit Petz transpose recovery channel
   `petzChannel`, Kraus TP, complete positivity under arbitrary finite ancilla amplification, exact
   reference recovery, Petz inner-product duality, exact algebraic fixed-point characterization,
   and Radon-Nikodym intertwining.
4. `thm_cstar_algebra_tsirelson_bound`: over any unital `C*`-ring, Landau's identity, exact
   sum-of-squares certificate for `8 - S^2`, `‖S‖ ≤ 2√2`, and classical commutative bound `‖S‖ ≤ 2`.

Does not prove:
Infinite-dimensional unbounded Stone generators, Type III Tomita-Takesaki / infinite-volume KMS
phase transitions, Petz's relative-entropy equality sufficiency theorem
(`D(ρ ‖ σ) = D(Φ(ρ) ‖ Φ(σ)) ↔ ℛ(Φ(ρ)) = ρ`), approximate rotated Petz inequalities, or concrete
state Tsirelson tightness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace FiniteDimStoneConverseAndNonAmenableKMSModular

open Filter Set Topology Matrix MeasureTheory
open scoped BigOperators Matrix ComplexOrder Nat

/-! ## Section 1: Public Definitions -/

/-- Complex-time functional-calculus power `ρ^z = U * diag(exp(z * log λ_i)) * Uᴴ`
for a strictly positive definite complex matrix `ρ`. -/
def matPow {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (z : ℂ) : Matrix n n ℂ :=
  (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => Complex.exp (z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
    (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ

/-- Complex-time modular automorphism flow `σ_z^ρ(A) = ρ^{iz} A ρ^{-iz}`. -/
def modularFlow {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (z : ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  matPow ρ hρ (Complex.I * z) * A * matPow ρ hρ (-(Complex.I * z))

/-- Kraus completely positive linear map `Φ(X) = ∑ a, K_a X K_aᴴ`. -/
def krausChannel {m n : Type*} [Fintype n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (X : Matrix n n ℂ) : Matrix m m ℂ :=
  ∑ a : Fin k, K a * X * (K a)ᴴ

/-- Hilbert-Schmidt adjoint (Heisenberg picture) Kraus map `Φ†(Y) = ∑ a, K_aᴴ Y K_a`. -/
def krausAdjoint {m n : Type*} [Fintype m] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (Y : Matrix m m ℂ) : Matrix n n ℂ :=
  ∑ a : Fin k, (K a)ᴴ * Y * K a

/-- Explicit Kraus operators `R_a = σ^{1/2} K_aᴴ Φ(σ)^{-1/2}` of the Petz transpose recovery channel. -/
def petzKraus {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (a : Fin k) : Matrix n m ℂ :=
  matPow σ hσ (1 / 2) * (K a)ᴴ * matPow (krausChannel K σ) hΦσ (-1 / 2)

/-- Explicit Petz transpose recovery channel `ℛ_{σ, Φ}(Y) = ∑ a, R_a Y R_aᴴ`. -/
def petzChannel {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (Y : Matrix m m ℂ) : Matrix n n ℂ :=
  krausChannel (petzKraus K σ hσ hΦσ) Y

/-- Blockwise ancilla amplification `(id_r ⊗ Φ)(Z)` on `Matrix (r × m) (r × m) ℂ`. -/
def amplifyMap (r : Type*) {m n : Type*} (Φ : Matrix m m ℂ → Matrix n n ℂ)
    (Z : Matrix (r × m) (r × m) ℂ) : Matrix (r × n) (r × n) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun i j => Z (p.1, i) (q.1, j)) p.2 q.2

/-- Petz duality weighted Hilbert-Schmidt inner product `⟨A, B⟩_{τ⁻¹} = Tr(Aᴴ τ^{-1/2} B τ^{-1/2})`. -/
def petzInner {n : Type*} [Fintype n] [DecidableEq n]
    (τ : Matrix n n ℂ) (hτ : τ.PosDef) (A B : Matrix n n ℂ) : ℂ :=
  (Aᴴ * matPow τ hτ (-1 / 2) * B * matPow τ hτ (-1 / 2)).trace

/-- Ring commutator `[A, B] = A * B - B * A`. -/
def comm {𝓐 : Type*} [Ring 𝓐] (A B : 𝓐) : 𝓐 :=
  A * B - B * A

/-- Clauser-Horne-Shimony-Holt (CHSH) Bell operator `A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁`. -/
def chshOp {𝓐 : Type*} [Ring 𝓐] (A₀ A₁ B₀ B₁ : 𝓐) : 𝓐 :=
  A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁

/-! ## Section 2: Continuity-Only Finite-Dimensional Stone Theorem Converse -/

section StoneConverse

/-- Auxiliary copy of `Matrix n n ℂ` equipped with the `L∞` operator norm as its unique
topological/normed ring structure, avoiding any instance diamond with `Matrix.topologicalSpace`. -/
private def OpMat (n : Type*) := Matrix n n ℂ

private def toOpMat {n : Type*} (A : Matrix n n ℂ) : OpMat n := A

private def ofOpMat {n : Type*} (A : OpMat n) : Matrix n n ℂ := A

private local instance opMatNormedRing {n : Type*} [Fintype n] [DecidableEq n] :
    NormedRing (OpMat n) :=
  Matrix.linftyOpNormedRing (α := ℂ) (n := n)

private local instance opMatNormedAlgebraReal {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (OpMat n) :=
  Matrix.linftyOpNormedAlgebra (R := ℝ) (α := ℂ) (n := n)

private local instance opMatNormedAlgebraRat {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℚ (OpMat n) :=
  Matrix.linftyOpNormedAlgebra (R := ℚ) (α := ℂ) (n := n)

private local instance opMatNormSMulClassReal {n : Type*} [Fintype n] [DecidableEq n] :
    NormSMulClass ℝ (OpMat n) :=
  Matrix.linftyOpNormSMulClass (R := ℝ) (α := ℂ) (m := n) (n := n)

private local instance opMatCompleteSpace {n : Type*} [Fintype n] [DecidableEq n] :
    CompleteSpace (OpMat n) := by
  have : FiniteDimensional ℝ (OpMat n) :=
    Module.Finite.equiv (LinearEquiv.refl ℝ (n → n → ℂ))
  exact FiniteDimensional.complete ℝ (OpMat n)

private lemma opMat_norm_def {n : Type*} [Fintype n] [DecidableEq n] (A : OpMat n) :
    ‖A‖ = ((Finset.univ.sup fun i : n => ∑ j : n, ‖ofOpMat A i j‖₊ : NNReal) : ℝ) :=
  Matrix.linfty_opNorm_def (ofOpMat A)

private lemma opMat_entry_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : OpMat n) (i j : n) :
    ‖ofOpMat A i j‖ ≤ ‖A‖ := by
  rw [opMat_norm_def]
  have h1 : ‖ofOpMat A i j‖₊ ≤ ∑ k : n, ‖ofOpMat A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖ofOpMat A i k‖₊) (fun _ _ => by positivity)
      (Finset.mem_univ j)
  have h2 : ∑ k : n, ‖ofOpMat A i k‖₊ ≤
      Finset.univ.sup (fun r : n => ∑ k : n, ‖ofOpMat A r k‖₊) :=
    Finset.le_sup (f := fun r : n => ∑ k : n, ‖ofOpMat A r k‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

private lemma ofOpMat_sub {n : Type*} [Fintype n] [DecidableEq n] (A B : OpMat n) :
    ofOpMat (A - B) = ofOpMat A - ofOpMat B := rfl

private lemma continuous_ofOpMat {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (ofOpMat (n := n)) := by
  refine continuous_pi_iff.mpr fun i => continuous_pi_iff.mpr fun j => ?_
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun A B => ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h := opMat_entry_norm_le (A - B) i j
  rwa [ofOpMat_sub, Matrix.sub_apply] at h

private lemma continuous_toOpMat_comp {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {U : ℝ → Matrix n n ℂ} (hCont : Continuous U) :
    Continuous (fun t : ℝ => toOpMat (U t)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hEntry : ∀ i j : n, ContinuousAt (fun t : ℝ => U t i j) t₀ := fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp hCont)).continuousAt
  set N : ℝ := (Fintype.card n : ℝ) + 1
  have hNpos : 0 < N := by positivity
  have hεN : 0 < ε / N := div_pos hε hNpos
  have hδ_exists : ∀ p : n × n, ∃ δ > 0, ∀ t : ℝ, dist t t₀ < δ →
      dist (U t p.1 p.2) (U t₀ p.1 p.2) < ε / N := by
    intro p
    exact Metric.continuousAt_iff.mp (hEntry p.1 p.2) (ε / N) hεN
  choose δFun hδPos hδBound using hδ_exists
  have hUnivNE : (Finset.univ : Finset (n × n)).Nonempty := Finset.univ_nonempty
  set δ : ℝ := (Finset.univ : Finset (n × n)).inf' hUnivNE δFun
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hUnivNE).mpr fun p _ => hδPos p
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  rw [dist_eq_norm, opMat_norm_def]
  have hEntryLt : ∀ i j : n, ‖U t i j - U t₀ i j‖ < ε / N := by
    intro i j
    have hlt : dist t t₀ < δFun (i, j) :=
      lt_of_lt_of_le ht (Finset.inf'_le δFun (Finset.mem_univ (i, j)))
    simpa [dist_eq_norm] using hδBound (i, j) t hlt
  have hSupLe :
      ((Finset.univ.sup fun i : n => ∑ j : n, ‖ofOpMat (toOpMat (U t) - toOpMat (U t₀)) i j‖₊ :
          NNReal) : ℝ) ≤
        (Fintype.card n : ℝ) * (ε / N) := by
    have hnn : Finset.univ.sup
        (fun i : n => ∑ j : n, ‖ofOpMat (toOpMat (U t) - toOpMat (U t₀)) i j‖₊) ≤
        ⟨(Fintype.card n : ℝ) * (ε / N), by positivity⟩ := by
      refine Finset.sup_le fun i _ => ?_
      refine NNReal.coe_le_coe.mp ?_
      push_cast
      calc
        ∑ j : n, ‖U t i j - U t₀ i j‖ ≤ ∑ _j : n, (ε / N) :=
          Finset.sum_le_sum fun j _ => (hEntryLt i j).le
        _ = (Fintype.card n : ℝ) * (ε / N) := by simp
    exact_mod_cast hnn
  have hMulLt : (Fintype.card n : ℝ) * (ε / N) < ε := by
    have hlt : (Fintype.card n : ℝ) < N := by linarith
    calc
      (Fintype.card n : ℝ) * (ε / N) < N * (ε / N) :=
        mul_lt_mul_of_pos_right hlt hεN
      _ = ε := mul_div_cancel₀ ε hNpos.ne'
  exact lt_of_le_of_lt hSupLe hMulLt

private lemma ofOpMat_exp {n : Type*} [Fintype n] [DecidableEq n] (X : OpMat n) :
    ofOpMat (NormedSpace.exp X) = NormedSpace.exp (ofOpMat X) := by
  let fHom : OpMat n →+ Matrix n n ℂ :=
    { toFun := ofOpMat
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hs : HasSum (fun k : ℕ => (k !⁻¹ : ℝ) • X ^ k) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hs' : HasSum (fun k : ℕ => (k !⁻¹ : ℝ) • (ofOpMat X) ^ k)
      (ofOpMat (NormedSpace.exp X)) := by
    have hmap := hs.map fHom (continuous_ofOpMat (n := n))
    have hterm : ∀ k : ℕ, fHom ((k !⁻¹ : ℝ) • X ^ k) = (k !⁻¹ : ℝ) • (ofOpMat X) ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k _ => rfl
    have hres : fHom (NormedSpace.exp X) = ofOpMat (NormedSpace.exp X) := rfl
    rw [← hres]
    simpa only [Function.comp_def, hterm] using hmap
  rw [NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix n n ℂ)]
  exact hs'.tsum_eq.symm

private lemma stone_real_smul_eq_complex_smul {n : Type*} (t : ℝ) (A : Matrix n n ℂ) :
    (t : ℝ) • A = (t : ℂ) • A := by
  ext i j
  simp [Complex.real_smul]

private lemma stone_neg_I_mul_smul {n : Type*} (t : ℝ) (H : Matrix n n ℂ) :
    (-(Complex.I * (t : ℂ))) • H = (t : ℝ) • ((-Complex.I) • H) := by
  rw [stone_real_smul_eq_complex_smul, smul_smul]
  congr 1
  ring

private def opMatConjTranspose {n : Type*} (A : OpMat n) : OpMat n :=
  toOpMat (ofOpMat A)ᴴ

/-- Conjugate transpose as a continuous `ℝ`-linear map on `OpMat n`. -/
private def conjTransposeRCLM {n : Type*} [Fintype n] [DecidableEq n] :
    OpMat n →L[ℝ] OpMat n :=
  LinearMap.mkContinuous
    { toFun := opMatConjTranspose
      map_add' := fun A B => Matrix.conjTranspose_add (ofOpMat A) (ofOpMat B)
      map_smul' := fun r A => by
        change toOpMat ((r : ℝ) • ofOpMat A)ᴴ = (r : ℝ) • toOpMat (ofOpMat A)ᴴ
        rw [stone_real_smul_eq_complex_smul, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, ← stone_real_smul_eq_complex_smul]
        rfl }
    (Fintype.card n : ℝ)
    (fun A => by
      rw [opMat_norm_def, opMat_norm_def]
      norm_cast
      refine Finset.sup_le fun i _ => ?_
      calc
        ∑ j : n, ‖ofOpMat (opMatConjTranspose A) i j‖₊ = ∑ j : n, ‖ofOpMat A j i‖₊ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact nnnorm_star (ofOpMat A j i)
        _ ≤ ∑ j : n, (∑ k : n, ‖ofOpMat A j k‖₊) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Finset.single_le_sum (f := fun k => ‖ofOpMat A j k‖₊) (fun _ _ => by positivity)
            (Finset.mem_univ i)
        _ ≤ ∑ _j : n, Finset.univ.sup (fun r : n => ∑ k : n, ‖ofOpMat A r k‖₊) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Finset.le_sup (f := fun r : n => ∑ k : n, ‖ofOpMat A r k‖₊) (Finset.mem_univ j)
        _ = (Fintype.card n : NNReal) *
            Finset.univ.sup (fun r : n => ∑ k : n, ‖ofOpMat A r k‖₊) := by
          simp [Finset.sum_const, nsmul_eq_mul])

private lemma hasDerivAt_opMatConjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℝ → OpMat n} {f' : OpMat n} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => opMatConjTranspose (f s)) (opMatConjTranspose f') t :=
  (conjTransposeRCLM (n := n)).hasFDerivAt.comp_hasDerivAt t hf

private lemma stone_converse_nonempty
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : ℝ → Matrix n n ℂ)
    (hCont : Continuous U)
    (hZero : U 0 = 1)
    (hAdd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hUnitary : ∀ t : ℝ, (U t)ᴴ * U t = 1) :
    ∃! H : Matrix n n ℂ,
      H.IsHermitian ∧
        ∀ t : ℝ, U t = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
  -- Transport `U` to `V : ℝ → OpMat n`, which has a unique Banach algebra instance.
  let V : ℝ → OpMat n := fun t => toOpMat (U t)
  have hVCont : Continuous V := continuous_toOpMat_comp hCont
  have hVZero : V 0 = 1 := hZero
  have hVAdd : ∀ s t : ℝ, V (s + t) = V s * V t := hAdd
  have hVUnitary : ∀ t : ℝ, opMatConjTranspose (V t) * V t = 1 := hUnitary
  -- Step 1: Continuity at 0 gives `δ > 0` with `‖V s - 1‖ ≤ 1 / 2` on `[0, δ]`.
  obtain ⟨δ', hδ'pos, hδ'⟩ :=
    Metric.continuousAt_iff.mp (hVCont.continuousAt (x := (0 : ℝ))) (1 / 2) (by norm_num)
  set δ : ℝ := δ' / 2 with hδ_def
  have hδpos : 0 < δ := half_pos hδ'pos
  have hδne : δ ≠ 0 := ne_of_gt hδpos
  -- Step 2: Gårding mollifier `M = δ⁻¹ • ∫_0^δ V(s) ds` satisfies `‖1 - M‖ ≤ 1 / 2 < 1`.
  set M : OpMat n := δ⁻¹ • ∫ s in (0 : ℝ)..δ, V s with hM_def
  have hIntV : ∀ a b : ℝ, IntervalIntegrable V volume a b :=
    fun a b => hVCont.intervalIntegrable a b
  have hInt1 : IntervalIntegrable (fun _ : ℝ => (1 : OpMat n)) volume 0 δ :=
    continuous_const.intervalIntegrable 0 δ
  have hMsub : M - 1 = δ⁻¹ • ∫ s in (0 : ℝ)..δ, (V s - 1) := by
    have h1int : ∫ _s in (0 : ℝ)..δ, (1 : OpMat n) = δ • (1 : OpMat n) := by
      simp [intervalIntegral.integral_const]
    calc
      M - 1 = δ⁻¹ • (∫ s in (0 : ℝ)..δ, V s) - δ⁻¹ • (δ • (1 : OpMat n)) := by
        rw [hM_def, inv_smul_smul₀ hδne]
      _ = δ⁻¹ • ((∫ s in (0 : ℝ)..δ, V s) - ∫ _s in (0 : ℝ)..δ, (1 : OpMat n)) := by
        rw [h1int, ← smul_sub]
      _ = δ⁻¹ • ∫ s in (0 : ℝ)..δ, (V s - 1) := by
        rw [← intervalIntegral.integral_sub (hIntV 0 δ) hInt1]
  have hNormBound : ‖1 - M‖ < 1 := by
    rw [norm_sub_rev, hMsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδpos)]
    have hIntLe : ‖∫ s in (0 : ℝ)..δ, (V s - 1)‖ ≤ (1 / 2 : ℝ) * |δ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro s hs
      rw [Set.uIoc_of_le hδpos.le] at hs
      have hdist : dist s 0 < δ' := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        linarith [hs.2, hδ_def]
      have hVs := hδ' hdist
      rw [hVZero, dist_eq_norm] at hVs
      exact hVs.le
    rw [sub_zero, abs_of_pos hδpos] at hIntLe
    calc
      δ⁻¹ * ‖∫ s in (0 : ℝ)..δ, (V s - 1)‖ ≤ δ⁻¹ * (1 / 2 * δ) :=
        mul_le_mul_of_nonneg_left hIntLe (inv_nonneg.mpr hδpos.le)
      _ = 1 / 2 := by field_simp [hδne]
      _ < 1 := by norm_num
  -- Step 3: Neumann series gives invertibility of `M = 1 - (1 - M)`.
  let u : (OpMat n)ˣ := Units.oneSub (1 - M) hNormBound
  let M_inv : OpMat n := ↑(u⁻¹)
  have hu_val : (u : OpMat n) = M := by
    change 1 - (1 - M) = M
    abel
  have hM_mul_inv : M * M_inv = 1 := by
    rw [← hu_val]
    exact u.mul_inv
  -- Step 4: Group law turns `V t * M` into a translated interval integral.
  set F : ℝ → OpMat n := fun x => ∫ s in (0 : ℝ)..x, V s with hF_def
  have hVtM : ∀ t : ℝ, V t * M = δ⁻¹ • (F (t + δ) - F t) := by
    intro t
    have hmul_int : V t * ∫ s in (0 : ℝ)..δ, V s = ∫ s in (0 : ℝ)..δ, V t * V s := by
      let L : OpMat n →L[ℝ] OpMat n := ContinuousLinearMap.mul ℝ (OpMat n) (V t)
      simpa [L] using (L.intervalIntegral_comp_comm (hIntV 0 δ)).symm
    have hshift : ∫ s in (0 : ℝ)..δ, V (t + s) = ∫ s in t..(t + δ), V s := by
      have h := intervalIntegral.integral_comp_add_left (f := V) (a := (0 : ℝ)) (b := δ) t
      simp only [add_zero] at h
      exact h
    have hadj : ∫ s in t..(t + δ), V s = F (t + δ) - F t := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hIntV 0 t) (hIntV t (t + δ))
      exact eq_sub_of_add_eq' h
    calc
      V t * M = δ⁻¹ • (V t * ∫ s in (0 : ℝ)..δ, V s) := by
        rw [hM_def, mul_smul_comm]
      _ = δ⁻¹ • ∫ s in (0 : ℝ)..δ, V t * V s := by rw [hmul_int]
      _ = δ⁻¹ • ∫ s in (0 : ℝ)..δ, V (t + s) := by
        congr 1
        refine intervalIntegral.integral_congr fun s _ => (hVAdd t s).symm
      _ = δ⁻¹ • ∫ s in t..(t + δ), V s := by rw [hshift]
      _ = δ⁻¹ • (F (t + δ) - F t) := by rw [hadj]
  have hVt_eq : ∀ t : ℝ, V t = (δ⁻¹ • (F (t + δ) - F t)) * M_inv := by
    intro t
    calc
      V t = V t * (M * M_inv) := by rw [hM_mul_inv, mul_one]
      _ = (V t * M) * M_inv := by rw [mul_assoc]
      _ = (δ⁻¹ • (F (t + δ) - F t)) * M_inv := by rw [hVtM t]
  -- Step 5: Differentiate `F` via FTC-1 to get `HasDerivAt V A 0`.
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (V x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hIntV 0 x)
      (hVCont.stronglyMeasurableAtFilter volume (𝓝 x)) hVCont.continuousAt
  set A : OpMat n := (δ⁻¹ • (V δ - 1)) * M_inv with hA_def
  have hV_deriv0 : HasDerivAt V A 0 := by
    have hFδ : HasDerivAt (fun t : ℝ => F (t + δ)) (V δ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t + δ) (1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).add_const δ
      have h2 := (hF_deriv (0 + δ)).scomp (0 : ℝ) h1
      rw [zero_add, one_smul] at h2
      exact h2
    have hF0 : HasDerivAt F (1 : OpMat n) 0 := by
      simpa [hVZero] using hF_deriv 0
    have hsub : HasDerivAt (fun t : ℝ => F (t + δ) - F t) (V δ - 1) 0 := hFδ.sub hF0
    have hsmul : HasDerivAt (fun t : ℝ => δ⁻¹ • (F (t + δ) - F t)) (δ⁻¹ • (V δ - 1)) 0 :=
      hsub.const_smul δ⁻¹
    have hmul := hsmul.mul_const M_inv
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hVt_eq t)
  -- Step 6: Group law propagates differentiability everywhere: `V'(t) = A * V(t)`.
  have hV_deriv : ∀ t : ℝ, HasDerivAt V (A * V t) t := by
    intro t
    have hshift : HasDerivAt (fun s : ℝ => V (s - t)) A t := by
      have h1 : HasDerivAt (fun s : ℝ => s - t) (1 : ℝ) t := (hasDerivAt_id t).sub_const t
      have h2 := hV_deriv0.scomp_of_eq t h1 (by ring)
      rw [one_smul] at h2
      exact h2
    have hmul : HasDerivAt (fun s : ℝ => V (s - t) * V t) (A * V t) t :=
      hshift.mul_const (V t)
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change V s = V (s - t) * V t
    rw [← hVAdd (s - t) t, sub_add_cancel]
  -- Step 7: Zero-derivative argument shows `V t = exp (t • A)` for all `t : ℝ`.
  have hV_exp : ∀ t : ℝ, V t = NormedSpace.exp ((t : ℝ) • A) := by
    let g : ℝ → OpMat n := fun t => NormedSpace.exp ((-t : ℝ) • A) * V t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have hexp1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
          (NormedSpace.exp ((-t : ℝ) • A) * A) (-t) :=
        hasDerivAt_exp_smul_const A (-t)
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) t := (hasDerivAt_id t).neg
      have hexp : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s : ℝ) • A))
          (-(NormedSpace.exp ((-t : ℝ) • A) * A)) t := by
        have h2 := hexp1.scomp t hneg
        rw [neg_smul, one_smul] at h2
        exact h2
      have hprod := hexp.mul (hV_deriv t)
      have hzero : -(NormedSpace.exp ((-t : ℝ) • A) * A) * V t +
          NormedSpace.exp ((-t : ℝ) • A) * (A * V t) = 0 := by
        rw [neg_mul, mul_assoc, neg_add_cancel]
      rw [hzero] at hprod
      exact hprod
    have hg_const : ∀ t : ℝ, g t = g 0 := fun t =>
      is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
        (fun s => (hg_deriv s).deriv) t 0
    intro t
    have hgt : NormedSpace.exp ((-t : ℝ) • A) * V t = 1 := by
      have h0 : g 0 = 1 := by simp [g, hVZero]
      rw [← h0]
      exact hg_const t
    have hcomm : Commute ((t : ℝ) • A) ((-t : ℝ) • A) :=
      ((Commute.refl A).smul_left t).smul_right (-t)
    calc
      V t = 1 * V t := (one_mul _).symm
      _ = NormedSpace.exp (((t : ℝ) • A) + ((-t : ℝ) • A)) * V t := by
        rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
      _ = (NormedSpace.exp ((t : ℝ) • A) * NormedSpace.exp ((-t : ℝ) • A)) * V t := by
        rw [NormedSpace.exp_add_of_commute hcomm]
      _ = NormedSpace.exp ((t : ℝ) • A) * (NormedSpace.exp ((-t : ℝ) • A) * V t) := by
        rw [mul_assoc]
      _ = NormedSpace.exp ((t : ℝ) • A) := by rw [hgt, mul_one]
  -- Step 8: Differentiate `V(t)ᴴ * V(t) = 1` at `t = 0` to prove `Aᴴ = -A`, hence `H = I • A` is Hermitian.
  have hA_skew : opMatConjTranspose A + A = 0 := by
    have hprod : HasDerivAt (fun t : ℝ => opMatConjTranspose (V t) * V t)
        (opMatConjTranspose A * V 0 + opMatConjTranspose (V 0) * A) 0 :=
      (hasDerivAt_opMatConjTranspose hV_deriv0).mul hV_deriv0
    have hconst : HasDerivAt (fun t : ℝ => opMatConjTranspose (V t) * V t) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : OpMat n)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hVUnitary)
    have heq := hprod.unique hconst
    have h1ct : opMatConjTranspose (1 : OpMat n) = 1 := Matrix.conjTranspose_one
    rw [hVZero, mul_one, h1ct, one_mul] at heq
    exact heq
  set H : Matrix n n ℂ := Complex.I • ofOpMat A with hH_def
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, hH_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I]
    have hA_neg : (ofOpMat A)ᴴ = -(ofOpMat A) := eq_neg_of_add_eq_zero_left hA_skew
    rw [hA_neg, smul_neg, neg_smul, neg_neg]
  have hA_from_H : (-Complex.I) • H = ofOpMat A := by
    rw [hH_def, smul_smul]
    simp
  -- Step 9: Transport back to `Matrix n n ℂ` and establish uniqueness by differentiating at `t = 0`.
  refine ⟨H, ⟨hH_herm, fun t => ?_⟩, ?_⟩
  · rw [stone_neg_I_mul_smul, hA_from_H]
    have hVt := congr_arg ofOpMat (hV_exp t)
    rw [ofOpMat_exp] at hVt
    exact hVt
  · rintro H' ⟨_, hH'eq⟩
    let B' : OpMat n := toOpMat ((-Complex.I) • H')
    have hDerivH' : HasDerivAt V B' 0 := by
      have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B'))
          (NormedSpace.exp ((0 : ℝ) • B') * B') 0 :=
        hasDerivAt_exp_smul_const B' 0
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      have ht := hH'eq t
      rw [stone_neg_I_mul_smul] at ht
      change toOpMat (U t) = NormedSpace.exp (t • B')
      rw [ht]
      exact (ofOpMat_exp (t • B')).symm
    have hEqA : (-Complex.I) • H' = ofOpMat A := congr_arg ofOpMat (hDerivH'.unique hV_deriv0)
    calc
      H' = Complex.I • ((-Complex.I) • H') := by
        rw [smul_smul]
        simp
      _ = Complex.I • ofOpMat A := by rw [hEqA]
      _ = H := rfl

/-- **Headline Theorem 1 (Continuity-Only Finite-Dimensional Stone Theorem Converse).**
Every merely continuous one-parameter unitary group `U : ℝ → Matrix n n ℂ` (with no a priori
differentiability assumption) is generated by a unique Hermitian matrix `H : Matrix n n ℂ` such that
`U t = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)` for all `t : ℝ`. -/
theorem thm_finite_dim_stone_theorem_converse
    {n : Type*} [Fintype n] [DecidableEq n]
    (U : ℝ → Matrix n n ℂ)
    (hCont : Continuous U)
    (hZero : U 0 = 1)
    (hAdd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hUnitary : ∀ t : ℝ, (U t)ᴴ * U t = 1) :
    ∃! H : Matrix n n ℂ,
      H.IsHermitian ∧
        ∀ t : ℝ, U t = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
  cases isEmpty_or_nonempty n with
  | inl hEmpty =>
      refine ⟨0, ⟨Matrix.isHermitian_zero, fun t => Subsingleton.elim _ _⟩, ?_⟩
      intro H' _
      exact Subsingleton.elim _ _
  | inr hNonempty =>
      exact stone_converse_nonempty U hCont hZero hAdd hUnitary

end StoneConverse

/-! ## Section 3: Complex-Time Modular Powers, Strip Analyticity, and KMS Uniqueness -/

section ModularKMS

private lemma eigUnitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary

private lemma conjTranspose_mul_eigUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary

private lemma matPow_zero {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ 0 = 1 := by
  simp only [matPow, zero_mul, Complex.exp_zero, Matrix.diagonal_one, mul_one]
  exact eigUnitary_mul_conjTranspose hρ

private lemma matPow_one {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ 1 = ρ := by
  have hdiag : (fun i : n => Complex.exp ((1 : ℂ) * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) =
      fun i : n => (hρ.isHermitian.eigenvalues i : ℂ) := by
    funext i
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (hρ.eigenvalues_pos i)]
  have hspec := hρ.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simp only [Function.comp_def, Matrix.star_eq_conjTranspose] at hspec
  rw [matPow, hdiag]
  exact hspec.symm

private lemma matPow_add {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (z w : ℂ) :
    matPow ρ hρ (z + w) = matPow ρ hρ z * matPow ρ hρ w := by
  set U := (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hU'U : Uᴴ * U = 1 := conjTranspose_mul_eigUnitary hρ
  calc
    matPow ρ hρ (z + w)
        = U * Matrix.diagonal (fun i =>
            Complex.exp (z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ)) *
              Complex.exp (w * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) * Uᴴ := by
          simp only [matPow, add_mul, Complex.exp_add, U]
    _ = U * (Matrix.diagonal (fun i =>
            Complex.exp (z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) *
          Matrix.diagonal (fun i =>
            Complex.exp (w * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ)))) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
    _ = (U * Matrix.diagonal (fun i =>
            Complex.exp (z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) * (Uᴴ * U)) *
          Matrix.diagonal (fun i =>
            Complex.exp (w * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) * Uᴴ := by
          rw [hU'U, mul_one]
          simp only [Matrix.mul_assoc]
    _ = matPow ρ hρ z * matPow ρ hρ w := by
          simp only [matPow, U, Matrix.mul_assoc]

private lemma matPow_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (z : ℂ) :
    (matPow ρ hρ z)ᴴ = matPow ρ hρ (star z) := by
  have hdiag :
      star (fun i : n => Complex.exp (z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ))) =
        fun i : n => Complex.exp (star z * (Real.log (hρ.isHermitian.eigenvalues i) : ℂ)) := by
    funext i
    rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  simp only [matPow, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, hdiag, Matrix.mul_assoc]

private lemma matPow_real_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (r : ℝ) :
    (matPow ρ hρ (r : ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, matPow_conjTranspose, Complex.star_def, Complex.conj_ofReal]

private lemma matPow_neg_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (z : ℂ) :
    matPow ρ hρ (-z) * matPow ρ hρ z = 1 := by
  rw [← matPow_add, neg_add_cancel, matPow_zero]

private lemma matPow_self_mul_neg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (z : ℂ) :
    matPow ρ hρ z * matPow ρ hρ (-z) = 1 := by
  rw [← matPow_add, add_neg_cancel, matPow_zero]

private lemma matPow_entry_analytic {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (c : ℂ) (i j : n) :
    AnalyticOnNhd ℂ (fun z : ℂ => matPow ρ hρ (c * z) i j) Set.univ := by
  set U := (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hfun : (fun z : ℂ => matPow ρ hρ (c * z) i j) =
      fun z : ℂ => ∑ k : n, (U i k * Uᴴ k j) *
        Complex.exp (z * (c * (Real.log (hρ.isHermitian.eigenvalues k) : ℂ))) := by
    funext z
    rw [matPow, Matrix.mul_apply]
    simp only [U, Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show c * z * (Real.log (hρ.isHermitian.eigenvalues k) : ℂ) =
      z * (c * (Real.log (hρ.isHermitian.eigenvalues k) : ℂ)) by ring]
    ring
  rw [hfun]
  refine Finset.analyticOnNhd_fun_sum Finset.univ fun k _ => ?_
  refine AnalyticOnNhd.mul analyticOnNhd_const ?_
  exact (analyticOnNhd_id.mul analyticOnNhd_const).cexp

private lemma trace_eq_zero_of_mul_trace_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ}
    (h : ∀ A : Matrix n n ℂ, (M * A).trace = (N * A).trace) :
    M = N := by
  ext i j
  have hij := h (Matrix.single j i 1)
  have htr : ∀ X : Matrix n n ℂ, (X * Matrix.single j i (1 : ℂ)).trace = X i j := by
    intro X
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Ne.symm hkj]
      · intro hju
        exact absurd (Finset.mem_univ j) hju
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Ne.symm hki]
    · intro hiu
      exact absurd (Finset.mem_univ i) hiu
  rw [htr M, htr N] at hij
  exact hij

private lemma center_matrix_eq_scalar {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Z : Matrix n n ℂ} (hComm : ∀ B : Matrix n n ℂ, B * Z = Z * B) :
    ∃ c : ℂ, Z = c • (1 : Matrix n n ℂ) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨Z i₀ i₀, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have hB := congr_fun (congr_fun (hComm (Matrix.single i i₀ 1)) i) i₀
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, true_and, and_true] at hB ⊢
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i] at hB
    · simpa using hB.symm
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  · have hB := congr_fun (congr_fun (hComm (Matrix.single j j 1)) i) j
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
      smul_eq_mul, mul_zero, Ne.symm hij, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      and_true] at hB ⊢
    rw [Finset.sum_eq_single j] at hB
    · simpa using hB.symm
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- **Headline Theorem 2 (Modular Flow Strip Analyticity and KMS Uniqueness).**
For every strictly positive definite trace-1 density matrix `ρ : Matrix n n ℂ`, the complex-time
modular flow `modularFlow ρ hρ z A = ρ^{iz} A ρ^{-iz}` satisfies the complex group law, algebra
automorphism law, real-time `⋆`-automorphism law, entire analyticity of all modular correlation
functions `z ↦ Tr(ρ A σ_z(B))` (in particular analyticity on the KMS strip), the exact
Kubo-Martin-Schwinger boundary identity at `z = t - i`, and exact uniqueness of the KMS state `ρ`. -/
theorem thm_modular_flow_kms_uniqueness_and_strip_analyticity
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (hTrace : ρ.trace = 1) :
    (∀ A : Matrix n n ℂ, modularFlow ρ hρ 0 A = A) ∧
    (∀ z w : ℂ, ∀ A : Matrix n n ℂ,
      modularFlow ρ hρ (z + w) A = modularFlow ρ hρ z (modularFlow ρ hρ w A)) ∧
    (∀ z : ℂ, ∀ A B : Matrix n n ℂ,
      modularFlow ρ hρ z (A * B) = modularFlow ρ hρ z A * modularFlow ρ hρ z B) ∧
    (∀ t : ℝ, ∀ A : Matrix n n ℂ,
      (modularFlow ρ hρ (t : ℂ) A)ᴴ = modularFlow ρ hρ (t : ℂ) Aᴴ) ∧
    (∀ A B : Matrix n n ℂ,
      AnalyticOnNhd ℂ (fun z : ℂ => (ρ * A * modularFlow ρ hρ z B).trace) Set.univ) ∧
    (∀ t : ℝ, ∀ A B : Matrix n n ℂ,
      (ρ * A * modularFlow ρ hρ ((t : ℂ) - Complex.I) B).trace =
        (ρ * modularFlow ρ hρ (t : ℂ) B * A).trace) ∧
    (∀ ω : Matrix n n ℂ, ω.trace = 1 →
      (∀ A B : Matrix n n ℂ,
        (ω * A * modularFlow ρ hρ (-Complex.I) B).trace = (ω * B * A).trace) →
      ω = ρ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Identity at `z = 0`
    intro A
    simp [modularFlow, matPow_zero]
  · -- (2) Complex group law
    intro z w A
    simp only [modularFlow, mul_add, neg_add, matPow_add]
    have hcomm : matPow ρ hρ (-(Complex.I * z)) * matPow ρ hρ (-(Complex.I * w)) =
        matPow ρ hρ (-(Complex.I * w)) * matPow ρ hρ (-(Complex.I * z)) := by
      rw [← matPow_add, ← matPow_add, add_comm]
    rw [hcomm]
    simp only [Matrix.mul_assoc]
  · -- (3) Multiplicative algebra automorphism
    intro z A B
    simp only [modularFlow]
    calc
      matPow ρ hρ (Complex.I * z) * (A * B) * matPow ρ hρ (-(Complex.I * z))
          = matPow ρ hρ (Complex.I * z) * A * 1 * B * matPow ρ hρ (-(Complex.I * z)) := by
            simp only [Matrix.mul_assoc, mul_one]
      _ = matPow ρ hρ (Complex.I * z) * A *
            (matPow ρ hρ (-(Complex.I * z)) * matPow ρ hρ (Complex.I * z)) * B *
            matPow ρ hρ (-(Complex.I * z)) := by
            rw [matPow_neg_mul_self]
      _ = (matPow ρ hρ (Complex.I * z) * A * matPow ρ hρ (-(Complex.I * z))) *
            (matPow ρ hρ (Complex.I * z) * B * matPow ρ hρ (-(Complex.I * z))) := by
            simp only [Matrix.mul_assoc]
  · -- (4) Real-time `*`-automorphism
    intro t A
    simp only [modularFlow, Matrix.conjTranspose_mul, matPow_conjTranspose, Matrix.mul_assoc]
    have h1 : star (-(Complex.I * (t : ℂ))) = Complex.I * (t : ℂ) := by simp
    have h2 : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by simp
    rw [h1, h2]
  · -- (5) Entire analyticity (hence KMS strip analyticity) of `z ↦ Tr(ρ A σ_z(B))`
    intro A B
    set M : Matrix n n ℂ := ρ * A
    have hfun : (fun z : ℂ => (M * modularFlow ρ hρ z B).trace) =
        fun z : ℂ => ∑ i : n, ∑ j : n, ∑ l : n, ∑ k : n,
          (M i j * B k l) *
            (matPow ρ hρ (Complex.I * z) j k * matPow ρ hρ ((-Complex.I) * z) l i) := by
      funext z
      have hneg : -(Complex.I * z) = (-Complex.I) * z := by ring
      simp only [Matrix.trace, Matrix.diag_apply, modularFlow, hneg, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun k _ => by ring
    change AnalyticOnNhd ℂ (fun z : ℂ => (M * modularFlow ρ hρ z B).trace) Set.univ
    rw [hfun]
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun i _ =>
      Finset.analyticOnNhd_fun_sum Finset.univ fun j _ =>
        Finset.analyticOnNhd_fun_sum Finset.univ fun l _ =>
          Finset.analyticOnNhd_fun_sum Finset.univ fun k _ => ?_
    exact analyticOnNhd_const.mul
      ((matPow_entry_analytic ρ hρ Complex.I j k).mul
        (matPow_entry_analytic ρ hρ (-Complex.I) l i))
  · -- (6) Exact Kubo-Martin-Schwinger (KMS) analytic boundary condition at `z = t - i`
    intro t A B
    have h1 : Complex.I * ((t : ℂ) - Complex.I) = 1 + Complex.I * (t : ℂ) := by
      calc
        Complex.I * ((t : ℂ) - Complex.I) = Complex.I * (t : ℂ) - Complex.I * Complex.I := by
          ring
        _ = Complex.I * (t : ℂ) - (-1) := by rw [Complex.I_mul_I]
        _ = 1 + Complex.I * (t : ℂ) := by ring
    have h2 : -(1 + Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) + (-1) := by ring
    have hshift : modularFlow ρ hρ ((t : ℂ) - Complex.I) B =
        ρ * modularFlow ρ hρ (t : ℂ) B * matPow ρ hρ (-1) := by
      simp only [modularFlow, h1, h2, matPow_add, matPow_one, Matrix.mul_assoc]
    have hinv : matPow ρ hρ (-1) * ρ = 1 := by
      simpa [matPow_one] using matPow_neg_mul_self ρ hρ 1
    rw [hshift]
    calc
      (ρ * A * (ρ * modularFlow ρ hρ (t : ℂ) B * matPow ρ hρ (-1))).trace
          = ((ρ * A * (ρ * modularFlow ρ hρ (t : ℂ) B)) * matPow ρ hρ (-1)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (matPow ρ hρ (-1) * (ρ * A * (ρ * modularFlow ρ hρ (t : ℂ) B))).trace := by
            rw [Matrix.trace_mul_comm]
      _ = ((matPow ρ hρ (-1) * ρ) * (A * (ρ * modularFlow ρ hρ (t : ℂ) B))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (A * (ρ * modularFlow ρ hρ (t : ℂ) B)).trace := by
            rw [hinv, one_mul]
      _ = (ρ * modularFlow ρ hρ (t : ℂ) B * A).trace := by
            rw [Matrix.trace_mul_comm]
  · -- (7) Exact KMS state uniqueness
    intro ω hωTrace hKMS
    cases isEmpty_or_nonempty n with
    | inl hEmpty => exact Subsingleton.elim _ _
    | inr hNonempty =>
        have hmodI : ∀ B : Matrix n n ℂ,
            modularFlow ρ hρ (-Complex.I) B = ρ * B * matPow ρ hρ (-1) := by
          intro B
          have hI : Complex.I * (-Complex.I) = 1 := by simp
          simp [modularFlow, hI, matPow_one]
        have hEqB : ∀ B : Matrix n n ℂ, ρ * B * matPow ρ hρ (-1) * ω = ω * B := by
          intro B
          refine trace_eq_zero_of_mul_trace_eq fun A => ?_
          have hAB := hKMS A B
          rw [hmodI B] at hAB
          calc
            (ρ * B * matPow ρ hρ (-1) * ω * A).trace
                = ((ρ * B * matPow ρ hρ (-1)) * (ω * A)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = ((ω * A) * (ρ * B * matPow ρ hρ (-1))).trace := Matrix.trace_mul_comm _ _
            _ = (ω * A * (ρ * B * matPow ρ hρ (-1))).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (ω * B * A).trace := hAB
        set Z : Matrix n n ℂ := matPow ρ hρ (-1) * ω with hZ_def
        have hCommZ : ∀ B : Matrix n n ℂ, B * Z = Z * B := by
          intro B
          have h1 := congr_arg (fun M => matPow ρ hρ (-1) * M) (hEqB B)
          have hinv : matPow ρ hρ (-1) * ρ = 1 := by
            simpa [matPow_one] using matPow_neg_mul_self ρ hρ 1
          calc
            B * Z = 1 * B * (matPow ρ hρ (-1) * ω) := by simp [hZ_def]
            _ = matPow ρ hρ (-1) * (ρ * B * matPow ρ hρ (-1) * ω) := by
              rw [← hinv]
              simp only [Matrix.mul_assoc]
            _ = matPow ρ hρ (-1) * (ω * B) := h1
            _ = Z * B := by simp only [hZ_def, Matrix.mul_assoc]
        obtain ⟨c, hc⟩ := center_matrix_eq_scalar hCommZ
        have hω_eq : ω = c • ρ := by
          have hinv : ρ * matPow ρ hρ (-1) = 1 := by
            simpa [matPow_one] using matPow_self_mul_neg ρ hρ 1
          calc
            ω = 1 * ω := (one_mul _).symm
            _ = (ρ * matPow ρ hρ (-1)) * ω := by rw [hinv]
            _ = ρ * Z := by rw [Matrix.mul_assoc]
            _ = ρ * (c • (1 : Matrix n n ℂ)) := by rw [hc]
            _ = c • ρ := by rw [Matrix.mul_smul, mul_one]
        have hc1 : c = 1 := by
          have ht := congr_arg Matrix.trace hω_eq
          rw [hωTrace, Matrix.trace_smul, hTrace, smul_eq_mul, mul_one] at ht
          exact ht.symm
        rw [hω_eq, hc1, one_smul]

end ModularKMS

/-! ## Section 4: Kraus CPTP Petz Transpose Recovery Channel and Exact Sufficiency -/

section PetzRecovery

private lemma petzKraus_conjTranspose
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (a : Fin k) :
    (petzKraus K σ hσ hΦσ a)ᴴ =
      matPow (krausChannel K σ) hΦσ (-1 / 2) * K a * matPow σ hσ (1 / 2) := by
  have h1 : (matPow σ hσ (1 / 2))ᴴ = matPow σ hσ (1 / 2) := by
    have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [← hcast]
    exact (matPow_real_isHermitian σ hσ (1 / 2)).eq
  have h2 : (matPow (krausChannel K σ) hΦσ (-1 / 2))ᴴ =
      matPow (krausChannel K σ) hΦσ (-1 / 2) := by
    have hcast : ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by norm_num
    rw [← hcast]
    exact (matPow_real_isHermitian (krausChannel K σ) hΦσ (-1 / 2)).eq
  simp only [petzKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    h1, h2, Matrix.mul_assoc]

private lemma matPow_half_mul_half {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ (1 / 2) * matPow ρ hρ (1 / 2) = ρ := by
  rw [← matPow_add]
  have h : (1 / 2 : ℂ) + 1 / 2 = 1 := by ring
  rw [h, matPow_one]

private lemma matPow_neg_half_mul_self_mul_neg_half {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ (-1 / 2) * ρ * matPow ρ hρ (-1 / 2) = 1 := by
  calc
    matPow ρ hρ (-1 / 2) * ρ * matPow ρ hρ (-1 / 2)
        = matPow ρ hρ (-1 / 2) * matPow ρ hρ 1 * matPow ρ hρ (-1 / 2) := by rw [matPow_one]
    _ = matPow ρ hρ ((-1 / 2 : ℂ) + 1 + (-1 / 2 : ℂ)) := by rw [← matPow_add, ← matPow_add]
    _ = matPow ρ hρ 0 := by congr 1; ring
    _ = 1 := matPow_zero ρ hρ

private lemma matPow_neg_half_mul_half {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ (-1 / 2) * matPow ρ hρ (1 / 2) = 1 := by
  rw [← matPow_add]
  have h : (-1 / 2 : ℂ) + 1 / 2 = 0 := by ring
  rw [h, matPow_zero]

private lemma matPow_half_mul_neg_half {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    matPow ρ hρ (1 / 2) * matPow ρ hρ (-1 / 2) = 1 := by
  rw [← matPow_add]
  have h : (1 / 2 : ℂ) + (-1 / 2 : ℂ) = 0 := by ring
  rw [h, matPow_zero]

private lemma amplifyMap_krausChannel_eq_kronecker
    (r : Type*) [Fintype r] [DecidableEq r]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {k : ℕ} (R : Fin k → Matrix n m ℂ) (Z : Matrix (r × m) (r × m) ℂ) :
    amplifyMap r (krausChannel R) Z =
      ∑ a : Fin k,
        (Matrix.kronecker (1 : Matrix r r ℂ) (R a)) * Z *
          (Matrix.kronecker (1 : Matrix r r ℂ) (R a))ᴴ := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [amplifyMap, krausChannel, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hInner : ∀ s₁ : r, ∀ s₂ : m,
      (∑ t₁ : r, ∑ t₂ : m, (if p₁ = t₁ then (1 : ℂ) else 0) * R a p₂ t₂ * Z (t₁, t₂) (s₁, s₂)) =
        ∑ t₂ : m, R a p₂ t₂ * Z (p₁, t₂) (s₁, s₂) := by
    intro s₁ s₂
    rw [Finset.sum_eq_single p₁]
    · simp
    · intro t₁ _ ht₁
      refine Finset.sum_eq_zero fun t₂ _ => ?_
      simp [Ne.symm ht₁]
    · intro hmem
      exact absurd (Finset.mem_univ p₁) hmem
  simp_rw [hInner]
  rw [Finset.sum_eq_single q₁]
  · refine Finset.sum_congr rfl fun s₂ _ => ?_
    simp [Matrix.of_apply]
  · intro s₁ _ hs₁
    refine Finset.sum_eq_zero fun s₂ _ => ?_
    simp [Ne.symm hs₁]
  · intro hmem
    exact absurd (Finset.mem_univ q₁) hmem

private lemma petzInner_pos_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (τ : Matrix n n ℂ) (hτ : τ.PosDef) {A : Matrix n n ℂ} (hA : A ≠ 0) :
    0 < (petzInner τ hτ A A).re := by
  set S : Matrix n n ℂ := matPow τ hτ (-1 / 4) with hS_def
  have hS_herm : Sᴴ = S := by
    have hcast : ((-1 / 4 : ℝ) : ℂ) = (-1 / 4 : ℂ) := by norm_num
    rw [hS_def, ← hcast]
    exact (matPow_real_isHermitian τ hτ (-1 / 4)).eq
  have hSS : S * S = matPow τ hτ (-1 / 2) := by
    rw [hS_def, ← matPow_add]
    congr 1
    ring
  set B : Matrix n n ℂ := S * A * S with hB_def
  have hB_ne : B ≠ 0 := by
    intro hB0
    apply hA
    have hinvL : matPow τ hτ (1 / 4) * S = 1 := by
      rw [hS_def, ← matPow_add]
      have h : (1 / 4 : ℂ) + (-1 / 4 : ℂ) = 0 := by ring
      rw [h, matPow_zero]
    have hinvR : S * matPow τ hτ (1 / 4) = 1 := by
      rw [hS_def, ← matPow_add]
      have h : (-1 / 4 : ℂ) + (1 / 4 : ℂ) = 0 := by ring
      rw [h, matPow_zero]
    calc
      A = (matPow τ hτ (1 / 4) * S) * A * (S * matPow τ hτ (1 / 4)) := by
        rw [hinvL, hinvR, one_mul, mul_one]
      _ = matPow τ hτ (1 / 4) * B * matPow τ hτ (1 / 4) := by
        simp only [hB_def, Matrix.mul_assoc]
      _ = 0 := by rw [hB0, Matrix.mul_zero, Matrix.zero_mul]
  have hTrEq : petzInner τ hτ A A = (Bᴴ * B).trace := by
    calc
      petzInner τ hτ A A = (Aᴴ * (S * S) * A * (S * S)).trace := by
        rw [petzInner, hSS]
      _ = ((Aᴴ * S * S * A * S) * S).trace := by
        simp only [Matrix.mul_assoc]
      _ = (S * (Aᴴ * S * S * A * S)).trace := by
        rw [Matrix.trace_mul_comm]
      _ = ((S * Aᴴ * S) * (S * A * S)).trace := by
        simp only [Matrix.mul_assoc]
      _ = (Bᴴ * B).trace := by
        simp only [hB_def, Matrix.conjTranspose_mul, hS_herm, Matrix.mul_assoc]
  rw [hTrEq]
  have hRe : ((Bᴴ * B).trace).re = ∑ i : n, ∑ j : n, ‖B j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hRe]
  have hExists : ∃ i j : n, B j i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hB_ne
    ext j i
    exact hall i j
  obtain ⟨i₀, j₀, hij₀⟩ := hExists
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hij₀)⟩

private lemma petzChannel_eq_sandwich_adjoint
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (Y : Matrix m m ℂ) :
    petzChannel K σ hσ hΦσ Y =
      matPow σ hσ (1 / 2) *
        krausAdjoint K
          (matPow (krausChannel K σ) hΦσ (-1 / 2) * Y *
            matPow (krausChannel K σ) hΦσ (-1 / 2)) *
        matPow σ hσ (1 / 2) := by
  rw [petzChannel, krausChannel]
  simp_rw [petzKraus_conjTranspose]
  simp only [petzKraus, krausAdjoint, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

private lemma petz_kraus_tp
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) :
    ∑ a : Fin k, (petzKraus K σ hσ hΦσ a)ᴴ * petzKraus K σ hσ hΦσ a = 1 := by
  calc
    ∑ a : Fin k, (petzKraus K σ hσ hΦσ a)ᴴ * petzKraus K σ hσ hΦσ a
        = ∑ a : Fin k,
            matPow (krausChannel K σ) hΦσ (-1 / 2) *
              (K a * (matPow σ hσ (1 / 2) * matPow σ hσ (1 / 2)) * (K a)ᴴ) *
              matPow (krausChannel K σ) hΦσ (-1 / 2) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [petzKraus_conjTranspose, petzKraus]
          simp only [Matrix.mul_assoc]
    _ = matPow (krausChannel K σ) hΦσ (-1 / 2) *
          (∑ a : Fin k, K a * σ * (K a)ᴴ) *
          matPow (krausChannel K σ) hΦσ (-1 / 2) := by
          simp only [matPow_half_mul_half, Finset.mul_sum, Finset.sum_mul]
    _ = matPow (krausChannel K σ) hΦσ (-1 / 2) *
          krausChannel K σ *
          matPow (krausChannel K σ) hΦσ (-1 / 2) := rfl
    _ = 1 := matPow_neg_half_mul_self_mul_neg_half (krausChannel K σ) hΦσ

private lemma petz_fix_iff
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (ρ : Matrix n n ℂ) :
    petzChannel K σ hσ hΦσ (krausChannel K ρ) = ρ ↔
      krausAdjoint K
        (matPow (krausChannel K σ) hΦσ (-1 / 2) * krausChannel K ρ *
          matPow (krausChannel K σ) hΦσ (-1 / 2)) =
        matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2) := by
  set P := matPow σ hσ (1 / 2)
  set Pinv := matPow σ hσ (-1 / 2)
  set M := krausAdjoint K
    (matPow (krausChannel K σ) hΦσ (-1 / 2) * krausChannel K ρ *
      matPow (krausChannel K σ) hΦσ (-1 / 2))
  have hPL : Pinv * P = 1 := matPow_neg_half_mul_half σ hσ
  have hPR : P * Pinv = 1 := matPow_half_mul_neg_half σ hσ
  rw [petzChannel_eq_sandwich_adjoint]
  change P * M * P = ρ ↔ M = Pinv * ρ * Pinv
  constructor
  · intro h
    calc
      M = (Pinv * P) * M * (P * Pinv) := by rw [hPL, hPR, one_mul, mul_one]
      _ = Pinv * (P * M * P) * Pinv := by simp only [Matrix.mul_assoc]
      _ = Pinv * ρ * Pinv := by rw [h]
  · intro h
    rw [h]
    calc
      P * (Pinv * ρ * Pinv) * P = (P * Pinv) * ρ * (Pinv * P) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hPR, hPL, one_mul, mul_one]

private lemma petz_duality
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    (K : Fin k → Matrix m n ℂ) (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    petzInner (krausChannel K σ) hΦσ Y (krausChannel K X) =
      petzInner σ hσ (petzChannel K σ hσ hΦσ Y) X := by
  set P := matPow σ hσ (1 / 2)
  set Pinv := matPow σ hσ (-1 / 2)
  set Qinv := matPow (krausChannel K σ) hΦσ (-1 / 2)
  have hPL : Pinv * P = 1 := matPow_neg_half_mul_half σ hσ
  have hPR : P * Pinv = 1 := matPow_half_mul_neg_half σ hσ
  have hPetzAdj : (petzChannel K σ hσ hΦσ Y)ᴴ =
      ∑ a : Fin k, petzKraus K σ hσ hΦσ a * Yᴴ * (petzKraus K σ hσ hΦσ a)ᴴ := by
    simp only [petzChannel, krausChannel, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  calc
    petzInner (krausChannel K σ) hΦσ Y (krausChannel K X)
        = ∑ a : Fin k, (Yᴴ * Qinv * (K a * X * (K a)ᴴ) * Qinv).trace := by
          simp only [petzInner, Qinv, krausChannel, Finset.mul_sum, Finset.sum_mul,
            Matrix.trace_sum]
    _ = ∑ a : Fin k,
          (P * (K a)ᴴ * Qinv * Yᴴ * Qinv * K a * P * Pinv * X * Pinv).trace := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hstep1 :
              (P * (K a)ᴴ * Qinv * Yᴴ * Qinv * K a * P * Pinv * X * Pinv).trace =
                ((K a)ᴴ * Qinv * Yᴴ * Qinv * K a * X).trace := by
            calc
              (P * (K a)ᴴ * Qinv * Yᴴ * Qinv * K a * P * Pinv * X * Pinv).trace
                  = (Pinv * (P * ((K a)ᴴ * Qinv * Yᴴ * Qinv * K a * (P * Pinv) * X))).trace := by
                    rw [Matrix.trace_mul_comm]
                    simp only [Matrix.mul_assoc]
              _ = ((Pinv * P) * ((K a)ᴴ * Qinv * Yᴴ * Qinv * K a * (P * Pinv) * X)).trace := by
                    rw [← Matrix.mul_assoc]
              _ = ((K a)ᴴ * Qinv * Yᴴ * Qinv * K a * X).trace := by
                    rw [hPL, hPR, one_mul, mul_one]
          rw [hstep1]
          calc
            (Yᴴ * Qinv * (K a * X * (K a)ᴴ) * Qinv).trace
                = ((Yᴴ * Qinv * K a * X) * ((K a)ᴴ * Qinv)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (((K a)ᴴ * Qinv) * (Yᴴ * Qinv * K a * X)).trace := Matrix.trace_mul_comm _ _
            _ = ((K a)ᴴ * Qinv * Yᴴ * Qinv * K a * X).trace := by
                  simp only [Matrix.mul_assoc]
    _ = petzInner σ hσ (petzChannel K σ hσ hΦσ Y) X := by
          rw [petzInner, hPetzAdj]
          simp_rw [petzKraus_conjTranspose]
          simp only [petzKraus, P, Pinv, Qinv, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_assoc]

/-- **Headline Theorem 3 (Kraus CPTP Petz Recovery Channel, Duality, and Exact Sufficiency).**
For any completely positive trace-preserving Kraus channel `Φ(X) = ∑ a, K_a X K_aᴴ` and faithful
reference state `σ` (`σ.PosDef`, `(Φ σ).PosDef`), the explicit Petz transpose recovery channel
`petzChannel K σ hσ hΦσ` is:
1. trace-preserving via Kraus completeness `∑ a, R_aᴴ R_a = 1` and `Tr(ℛ(Y)) = Tr(Y)`;
2. completely positive under arbitrary finite ancilla amplification `id_r ⊗ ℛ`;
3. an exact recovery channel on the reference state `ℛ(Φ(σ)) = σ`;
4. the exact adjoint of `Φ` with respect to the strictly positive definite Petz inner product
   `petzInner`: `⟨Y, Φ(X)⟩_{Φ(σ)⁻¹} = ⟨ℛ(Y), X⟩_{σ⁻¹}`;
5. characterized on fixed points `ℛ(Φ(ρ)) = ρ` by the exact algebraic congruence fixed-point
   identity `Φ†(Φ(σ)^{-1/2} Φ(ρ) Φ(σ)^{-1/2}) = σ^{-1/2} ρ σ^{-1/2}`, in both `ρ`-form and
   `X = σ^{-1/2} ρ σ^{-1/2}`-form, and implied unconditionally by Radon-Nikodym intertwining
   `K_a (σ^{-1/2} ρ σ^{-1/2}) = (Φ(σ)^{-1/2} Φ(ρ) Φ(σ)^{-1/2}) K_a`. -/
theorem thm_kraus_cptp_petz_recovery_channel_and_sufficiency
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {k : ℕ} (K : Fin k → Matrix m n ℂ)
    (hTP : ∑ a : Fin k, (K a)ᴴ * K a = 1)
    (σ : Matrix n n ℂ) (hσ : σ.PosDef)
    (hΦσ : (krausChannel K σ).PosDef) :
    (∑ a : Fin k, (petzKraus K σ hσ hΦσ a)ᴴ * petzKraus K σ hσ hΦσ a = 1) ∧
    (∀ Y : Matrix m m ℂ, (petzChannel K σ hσ hΦσ Y).trace = Y.trace) ∧
    (∀ (r : Type) [Fintype r] [DecidableEq r] (Z : Matrix (r × m) (r × m) ℂ),
      Z.PosSemidef → (amplifyMap r (petzChannel K σ hσ hΦσ) Z).PosSemidef) ∧
    (petzChannel K σ hσ hΦσ (krausChannel K σ) = σ) ∧
    (∀ A : Matrix n n ℂ, A ≠ 0 → 0 < (petzInner σ hσ A A).re) ∧
    (∀ (X : Matrix n n ℂ) (Y : Matrix m m ℂ),
      petzInner (krausChannel K σ) hΦσ Y (krausChannel K X) =
        petzInner σ hσ (petzChannel K σ hσ hΦσ Y) X) ∧
    (∀ ρ : Matrix n n ℂ,
      petzChannel K σ hσ hΦσ (krausChannel K ρ) = ρ ↔
        krausAdjoint K
          (matPow (krausChannel K σ) hΦσ (-1 / 2) * krausChannel K ρ *
            matPow (krausChannel K σ) hΦσ (-1 / 2)) =
          matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2)) ∧
    (∀ X : Matrix n n ℂ,
      krausAdjoint K
        (matPow (krausChannel K σ) hΦσ (-1 / 2) *
          krausChannel K (matPow σ hσ (1 / 2) * X * matPow σ hσ (1 / 2)) *
          matPow (krausChannel K σ) hΦσ (-1 / 2)) = X →
      petzChannel K σ hσ hΦσ
        (krausChannel K (matPow σ hσ (1 / 2) * X * matPow σ hσ (1 / 2))) =
        matPow σ hσ (1 / 2) * X * matPow σ hσ (1 / 2)) ∧
    (∀ ρ : Matrix n n ℂ,
      (∀ a : Fin k,
        K a * (matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2)) =
          (matPow (krausChannel K σ) hΦσ (-1 / 2) * krausChannel K ρ *
            matPow (krausChannel K σ) hΦσ (-1 / 2)) * K a) →
      petzChannel K σ hσ hΦσ (krausChannel K ρ) = ρ) := by
  have hPetzTP := petz_kraus_tp K σ hσ hΦσ
  refine ⟨hPetzTP, ?_, ?_, ?_, ?_, petz_duality K σ hσ hΦσ, petz_fix_iff K σ hσ hΦσ, ?_, ?_⟩
  · -- (2) Trace preservation
    intro Y
    calc
      (petzChannel K σ hσ hΦσ Y).trace
          = ∑ a : Fin k, (petzKraus K σ hσ hΦσ a * Y * (petzKraus K σ hσ hΦσ a)ᴴ).trace := by
            rw [petzChannel, krausChannel, Matrix.trace_sum]
      _ = ∑ a : Fin k, ((petzKraus K σ hσ hΦσ a)ᴴ * petzKraus K σ hσ hΦσ a * Y).trace := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = ((∑ a : Fin k, (petzKraus K σ hσ hΦσ a)ᴴ * petzKraus K σ hσ hΦσ a) * Y).trace := by
            rw [Finset.sum_mul, Matrix.trace_sum]
      _ = Y.trace := by rw [hPetzTP, one_mul]
  · -- (3) Complete positivity under arbitrary finite ancilla amplification
    intro r _ _ Z hZ
    change (amplifyMap r (krausChannel (petzKraus K σ hσ hΦσ)) Z).PosSemidef
    rw [amplifyMap_krausChannel_eq_kronecker]
    exact Matrix.posSemidef_sum Finset.univ fun a _ =>
      hZ.mul_mul_conjTranspose_same (Matrix.kronecker (1 : Matrix r r ℂ) (petzKraus K σ hσ hΦσ a))
  · -- (4) Exact reference-state recovery `ℛ(Φ(σ)) = σ`
    rw [petzChannel_eq_sandwich_adjoint,
      matPow_neg_half_mul_self_mul_neg_half (krausChannel K σ) hΦσ]
    have hAdj1 : krausAdjoint K 1 = 1 := by
      simpa [krausAdjoint] using hTP
    rw [hAdj1, mul_one, matPow_half_mul_half]
  · -- (5) Strict positivity of the Petz weighted inner product
    intro A hA
    exact petzInner_pos_of_ne_zero σ hσ hA
  · -- (8) Exact sufficiency in `X = σ^{-1/2} ρ σ^{-1/2}` form
    intro X hX
    rw [petz_fix_iff]
    have hRHS : matPow σ hσ (-1 / 2) * (matPow σ hσ (1 / 2) * X * matPow σ hσ (1 / 2)) *
        matPow σ hσ (-1 / 2) = X := by
      calc
        matPow σ hσ (-1 / 2) * (matPow σ hσ (1 / 2) * X * matPow σ hσ (1 / 2)) *
            matPow σ hσ (-1 / 2)
            = (matPow σ hσ (-1 / 2) * matPow σ hσ (1 / 2)) * X *
                (matPow σ hσ (1 / 2) * matPow σ hσ (-1 / 2)) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [matPow_neg_half_mul_half, matPow_half_mul_neg_half, one_mul, mul_one]
    rw [hRHS]
    exact hX
  · -- (9) Radon-Nikodym intertwining implies exact Petz recovery
    intro ρ hIntertwine
    rw [petz_fix_iff]
    calc
      krausAdjoint K
          (matPow (krausChannel K σ) hΦσ (-1 / 2) * krausChannel K ρ *
            matPow (krausChannel K σ) hΦσ (-1 / 2))
          = ∑ a : Fin k,
              (K a)ᴴ *
                ((matPow (krausChannel K σ) hΦσ (-1 / 2) * krausChannel K ρ *
                  matPow (krausChannel K σ) hΦσ (-1 / 2)) * K a) := by
            simp only [krausAdjoint, Matrix.mul_assoc]
      _ = ∑ a : Fin k,
            (K a)ᴴ * (K a * (matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← hIntertwine a]
      _ = (∑ a : Fin k, (K a)ᴴ * K a) * (matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2)) := by
            simp only [Finset.sum_mul, Matrix.mul_assoc]
      _ = matPow σ hσ (-1 / 2) * ρ * matPow σ hσ (-1 / 2) := by
            rw [hTP, one_mul]

end PetzRecovery

/-! ## Section 5: C*-Algebraic Landau Identity, Sum-of-Squares Certificate, and Tsirelson Bound -/

section CStarTsirelson

private lemma chsh_landau_identity {𝓐 : Type*} [Ring 𝓐]
    (A₀ A₁ B₀ B₁ : 𝓐)
    (hA₀_sq : A₀ * A₀ = 1) (hA₁_sq : A₁ * A₁ = 1)
    (hB₀_sq : B₀ * B₀ = 1) (hB₁_sq : B₁ * B₁ = 1)
    (hC00 : A₀ * B₀ = B₀ * A₀) (hC01 : A₀ * B₁ = B₁ * A₀)
    (hC10 : A₁ * B₀ = B₀ * A₁) (hC11 : A₁ * B₁ = B₁ * A₁) :
    chshOp A₀ A₁ B₀ B₁ * chshOp A₀ A₁ B₀ B₁ = 4 - comm A₀ A₁ * comm B₀ B₁ := by
  have h1 : A₀ * B₀ * (A₀ * B₀) = 1 := by
    calc
      A₀ * B₀ * (A₀ * B₀) = A₀ * (B₀ * A₀) * B₀ := by simp only [mul_assoc]
      _ = A₀ * (A₀ * B₀) * B₀ := by rw [← hC00]
      _ = (A₀ * A₀) * (B₀ * B₀) := by simp only [mul_assoc]
      _ = 1 := by rw [hA₀_sq, hB₀_sq, mul_one]
  have h2 : A₀ * B₁ * (A₀ * B₁) = 1 := by
    calc
      A₀ * B₁ * (A₀ * B₁) = A₀ * (B₁ * A₀) * B₁ := by simp only [mul_assoc]
      _ = A₀ * (A₀ * B₁) * B₁ := by rw [← hC01]
      _ = (A₀ * A₀) * (B₁ * B₁) := by simp only [mul_assoc]
      _ = 1 := by rw [hA₀_sq, hB₁_sq, mul_one]
  have h3 : A₁ * B₀ * (A₁ * B₀) = 1 := by
    calc
      A₁ * B₀ * (A₁ * B₀) = A₁ * (B₀ * A₁) * B₀ := by simp only [mul_assoc]
      _ = A₁ * (A₁ * B₀) * B₀ := by rw [← hC10]
      _ = (A₁ * A₁) * (B₀ * B₀) := by simp only [mul_assoc]
      _ = 1 := by rw [hA₁_sq, hB₀_sq, mul_one]
  have h4 : A₁ * B₁ * (A₁ * B₁) = 1 := by
    calc
      A₁ * B₁ * (A₁ * B₁) = A₁ * (B₁ * A₁) * B₁ := by simp only [mul_assoc]
      _ = A₁ * (A₁ * B₁) * B₁ := by rw [← hC11]
      _ = (A₁ * A₁) * (B₁ * B₁) := by simp only [mul_assoc]
      _ = 1 := by rw [hA₁_sq, hB₁_sq, mul_one]
  have h5 : A₀ * B₀ * (A₀ * B₁) = B₀ * B₁ := by
    calc
      A₀ * B₀ * (A₀ * B₁) = A₀ * (B₀ * A₀) * B₁ := by simp only [mul_assoc]
      _ = (A₀ * A₀) * (B₀ * B₁) := by rw [← hC00]; simp only [mul_assoc]
      _ = B₀ * B₁ := by rw [hA₀_sq, one_mul]
  have h6 : A₀ * B₁ * (A₀ * B₀) = B₁ * B₀ := by
    calc
      A₀ * B₁ * (A₀ * B₀) = A₀ * (B₁ * A₀) * B₀ := by simp only [mul_assoc]
      _ = (A₀ * A₀) * (B₁ * B₀) := by rw [← hC01]; simp only [mul_assoc]
      _ = B₁ * B₀ := by rw [hA₀_sq, one_mul]
  have h7 : A₁ * B₀ * (A₁ * B₁) = B₀ * B₁ := by
    calc
      A₁ * B₀ * (A₁ * B₁) = A₁ * (B₀ * A₁) * B₁ := by simp only [mul_assoc]
      _ = (A₁ * A₁) * (B₀ * B₁) := by rw [← hC10]; simp only [mul_assoc]
      _ = B₀ * B₁ := by rw [hA₁_sq, one_mul]
  have h8 : A₁ * B₁ * (A₁ * B₀) = B₁ * B₀ := by
    calc
      A₁ * B₁ * (A₁ * B₀) = A₁ * (B₁ * A₁) * B₀ := by simp only [mul_assoc]
      _ = (A₁ * A₁) * (B₁ * B₀) := by rw [← hC11]; simp only [mul_assoc]
      _ = B₁ * B₀ := by rw [hA₁_sq, one_mul]
  have h9 : A₀ * B₀ * (A₁ * B₀) = A₀ * A₁ := by
    calc
      A₀ * B₀ * (A₁ * B₀) = A₀ * (B₀ * A₁) * B₀ := by simp only [mul_assoc]
      _ = A₀ * A₁ * (B₀ * B₀) := by rw [← hC10]; simp only [mul_assoc]
      _ = A₀ * A₁ := by rw [hB₀_sq, mul_one]
  have h10 : A₁ * B₀ * (A₀ * B₀) = A₁ * A₀ := by
    calc
      A₁ * B₀ * (A₀ * B₀) = A₁ * (B₀ * A₀) * B₀ := by simp only [mul_assoc]
      _ = A₁ * A₀ * (B₀ * B₀) := by rw [← hC00]; simp only [mul_assoc]
      _ = A₁ * A₀ := by rw [hB₀_sq, mul_one]
  have h11 : A₀ * B₁ * (A₁ * B₁) = A₀ * A₁ := by
    calc
      A₀ * B₁ * (A₁ * B₁) = A₀ * (B₁ * A₁) * B₁ := by simp only [mul_assoc]
      _ = A₀ * A₁ * (B₁ * B₁) := by rw [← hC11]; simp only [mul_assoc]
      _ = A₀ * A₁ := by rw [hB₁_sq, mul_one]
  have h12 : A₁ * B₁ * (A₀ * B₁) = A₁ * A₀ := by
    calc
      A₁ * B₁ * (A₀ * B₁) = A₁ * (B₁ * A₀) * B₁ := by simp only [mul_assoc]
      _ = A₁ * A₀ * (B₁ * B₁) := by rw [← hC01]; simp only [mul_assoc]
      _ = A₁ * A₀ := by rw [hB₁_sq, mul_one]
  have h13 : A₀ * B₀ * (A₁ * B₁) = A₀ * A₁ * B₀ * B₁ := by
    calc
      A₀ * B₀ * (A₁ * B₁) = A₀ * (B₀ * A₁) * B₁ := by simp only [mul_assoc]
      _ = A₀ * A₁ * B₀ * B₁ := by rw [← hC10]; simp only [mul_assoc]
  have h14 : A₁ * B₁ * (A₀ * B₀) = A₁ * A₀ * B₁ * B₀ := by
    calc
      A₁ * B₁ * (A₀ * B₀) = A₁ * (B₁ * A₀) * B₀ := by simp only [mul_assoc]
      _ = A₁ * A₀ * B₁ * B₀ := by rw [← hC01]; simp only [mul_assoc]
  have h15 : A₀ * B₁ * (A₁ * B₀) = A₀ * A₁ * B₁ * B₀ := by
    calc
      A₀ * B₁ * (A₁ * B₀) = A₀ * (B₁ * A₁) * B₀ := by simp only [mul_assoc]
      _ = A₀ * A₁ * B₁ * B₀ := by rw [← hC11]; simp only [mul_assoc]
  have h16 : A₁ * B₀ * (A₀ * B₁) = A₁ * A₀ * B₀ * B₁ := by
    calc
      A₁ * B₀ * (A₀ * B₁) = A₁ * (B₀ * A₀) * B₁ := by simp only [mul_assoc]
      _ = A₁ * A₀ * B₀ * B₁ := by rw [← hC00]; simp only [mul_assoc]
  have hfour : (4 : 𝓐) = 1 + 1 + 1 + 1 := by norm_num
  simp only [chshOp, comm, add_mul, mul_add, sub_mul, mul_sub]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfour]
  simp only [mul_assoc]
  abel

private lemma chsh_sos_certificate {𝓐 : Type*} [Ring 𝓐] [StarRing 𝓐]
    (A₀ A₁ B₀ B₁ : 𝓐)
    (hA₀_sa : star A₀ = A₀) (hA₁_sa : star A₁ = A₁)
    (hB₀_sa : star B₀ = B₀) (hB₁_sa : star B₁ = B₁)
    (hA₀_sq : A₀ * A₀ = 1) (hA₁_sq : A₁ * A₁ = 1)
    (hB₀_sq : B₀ * B₀ = 1) (hB₁_sq : B₁ * B₁ = 1)
    (hC00 : A₀ * B₀ = B₀ * A₀) (hC01 : A₀ * B₁ = B₁ * A₀)
    (hC10 : A₁ * B₀ = B₀ * A₁) (hC11 : A₁ * B₁ = B₁ * A₁) :
    (8 : 𝓐) - chshOp A₀ A₁ B₀ B₁ * chshOp A₀ A₁ B₀ B₁ =
      star (A₀ * A₁ - B₀ * B₁) * (A₀ * A₁ - B₀ * B₁) +
        star (A₀ * A₁ + B₁ * B₀) * (A₀ * A₁ + B₁ * B₀) := by
  rw [chsh_landau_identity A₀ A₁ B₀ B₁ hA₀_sq hA₁_sq hB₀_sq hB₁_sq hC00 hC01 hC10 hC11]
  have hU : A₁ * A₀ * (A₀ * A₁) = 1 := by
    calc
      A₁ * A₀ * (A₀ * A₁) = A₁ * (A₀ * A₀) * A₁ := by simp only [mul_assoc]
      _ = 1 := by rw [hA₀_sq, mul_one, hA₁_sq]
  have hV : B₁ * B₀ * (B₀ * B₁) = 1 := by
    calc
      B₁ * B₀ * (B₀ * B₁) = B₁ * (B₀ * B₀) * B₁ := by simp only [mul_assoc]
      _ = 1 := by rw [hB₀_sq, mul_one, hB₁_sq]
  have hV' : B₀ * B₁ * (B₁ * B₀) = 1 := by
    calc
      B₀ * B₁ * (B₁ * B₀) = B₀ * (B₁ * B₁) * B₀ := by simp only [mul_assoc]
      _ = 1 := by rw [hB₁_sq, mul_one, hB₀_sq]
  have hBA1 : B₁ * B₀ * (A₀ * A₁) = A₀ * A₁ * B₁ * B₀ := by
    calc
      B₁ * B₀ * (A₀ * A₁) = B₁ * (B₀ * A₀) * A₁ := by simp only [mul_assoc]
      _ = (B₁ * A₀) * (B₀ * A₁) := by rw [← hC00]; simp only [mul_assoc]
      _ = A₀ * (B₁ * A₁) * B₀ := by rw [← hC01, ← hC10]; simp only [mul_assoc]
      _ = A₀ * A₁ * B₁ * B₀ := by rw [← hC11]; simp only [mul_assoc]
  have hBA2 : B₀ * B₁ * (A₀ * A₁) = A₀ * A₁ * B₀ * B₁ := by
    calc
      B₀ * B₁ * (A₀ * A₁) = B₀ * (B₁ * A₀) * A₁ := by simp only [mul_assoc]
      _ = (B₀ * A₀) * (B₁ * A₁) := by rw [← hC01]; simp only [mul_assoc]
      _ = A₀ * (B₀ * A₁) * B₁ := by rw [← hC00, ← hC11]; simp only [mul_assoc]
      _ = A₀ * A₁ * B₀ * B₁ := by rw [← hC10]; simp only [mul_assoc]
  have h4 : (8 : 𝓐) = 4 + (1 + 1 + 1 + 1) := by norm_num
  simp only [star_sub, star_add, star_mul, hA₀_sa, hA₁_sa, hB₀_sa, hB₁_sa,
    comm, add_mul, mul_add, sub_mul, mul_sub]
  rw [hU, hV, hV', hBA1, hBA2, h4]
  simp only [mul_assoc]
  abel

private lemma norm_involution_le_one {𝓐 : Type*} [NormedRing 𝓐] [StarRing 𝓐] [CStarRing 𝓐]
    {X : 𝓐} (hsa : star X = X) (hsq : X * X = 1) :
    ‖X‖ ≤ 1 := by
  by_cases hnt : Nontrivial 𝓐
  · have h1 : ‖(1 : 𝓐)‖ = 1 := @CStarRing.norm_one 𝓐 _ _ _ hnt
    have hmul : ‖X‖ * ‖X‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, hsa, hsq, h1]
    nlinarith [norm_nonneg X]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hX0 : X = 0 := Subsingleton.elim X 0
    rw [hX0, norm_zero]
    norm_num

private lemma norm_four_le {𝓐 : Type*} [NormedRing 𝓐] [StarRing 𝓐] [CStarRing 𝓐] :
    ‖(4 : 𝓐)‖ ≤ 4 := by
  by_cases hnt : Nontrivial 𝓐
  · have h1 : ‖(1 : 𝓐)‖ = 1 := @CStarRing.norm_one 𝓐 _ _ _ hnt
    have h4 : (4 : 𝓐) = 1 + 1 + 1 + 1 := by norm_num
    rw [h4]
    calc
      ‖(1 : 𝓐) + 1 + 1 + 1‖ ≤ ‖(1 : 𝓐) + 1 + 1‖ + ‖(1 : 𝓐)‖ := norm_add_le _ _
      _ ≤ (‖(1 : 𝓐) + 1‖ + ‖(1 : 𝓐)‖) + ‖(1 : 𝓐)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖(1 : 𝓐)‖ + ‖(1 : 𝓐)‖) + ‖(1 : 𝓐)‖) + ‖(1 : 𝓐)‖ := by gcongr; exact norm_add_le _ _
      _ = 4 := by rw [h1]; norm_num
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : (4 : 𝓐) = 0 := Subsingleton.elim _ 0
    rw [h0, norm_zero]
    norm_num

/-- **Headline Theorem 4 (Unconditional C*-Algebra Tsirelson Bound).**
Over any unital `C*`-ring `𝓐`, for any four self-adjoint involutions `A₀, A₁, B₀, B₁` with
`[A_i, B_j] = 0`, the CHSH operator `S = A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁` is self-adjoint, obeys
Landau's identity `S^2 = 4 - [A₀, A₁][B₀, B₁]` and the exact integer-coefficient sum-of-squares
certificate `8 - S^2 = (A₀ A₁ - B₀ B₁)^*(A₀ A₁ - B₀ B₁) + (A₀ A₁ + B₁ B₀)^*(A₀ A₁ + B₁ B₀)`,
satisfies the unconditional Tsirelson norm bound `‖S‖ ≤ 2√2`, and collapses to the classical
Bell-CHSH bound `‖S‖ ≤ 2` whenever either subsystem commutes (`[A₀, A₁] = 0` or `[B₀, B₁] = 0`). -/
theorem thm_cstar_algebra_tsirelson_bound
    {𝓐 : Type*} [NormedRing 𝓐] [StarRing 𝓐] [CStarRing 𝓐]
    (A₀ A₁ B₀ B₁ : 𝓐)
    (hA₀_sa : star A₀ = A₀) (hA₁_sa : star A₁ = A₁)
    (hB₀_sa : star B₀ = B₀) (hB₁_sa : star B₁ = B₁)
    (hA₀_sq : A₀ * A₀ = 1) (hA₁_sq : A₁ * A₁ = 1)
    (hB₀_sq : B₀ * B₀ = 1) (hB₁_sq : B₁ * B₁ = 1)
    (hC00 : A₀ * B₀ = B₀ * A₀) (hC01 : A₀ * B₁ = B₁ * A₀)
    (hC10 : A₁ * B₀ = B₀ * A₁) (hC11 : A₁ * B₁ = B₁ * A₁) :
    let S := chshOp A₀ A₁ B₀ B₁
    star S = S ∧
    S * S = 4 - comm A₀ A₁ * comm B₀ B₁ ∧
    (8 : 𝓐) - S * S =
      star (A₀ * A₁ - B₀ * B₁) * (A₀ * A₁ - B₀ * B₁) +
        star (A₀ * A₁ + B₁ * B₀) * (A₀ * A₁ + B₁ * B₀) ∧
    ‖S‖ ≤ 2 * Real.sqrt 2 ∧
    ((comm A₀ A₁ = 0 ∨ comm B₀ B₁ = 0) → ‖S‖ ≤ 2) := by
  intro S
  have hS_sa : star S = S := by
    simp only [S, chshOp, star_sub, star_add, star_mul, hA₀_sa, hA₁_sa, hB₀_sa, hB₁_sa,
      ← hC00, ← hC01, ← hC10, ← hC11]
  have hLandau : S * S = 4 - comm A₀ A₁ * comm B₀ B₁ :=
    chsh_landau_identity A₀ A₁ B₀ B₁ hA₀_sq hA₁_sq hB₀_sq hB₁_sq hC00 hC01 hC10 hC11
  have hSOS := chsh_sos_certificate A₀ A₁ B₀ B₁ hA₀_sa hA₁_sa hB₀_sa hB₁_sa
    hA₀_sq hA₁_sq hB₀_sq hB₁_sq hC00 hC01 hC10 hC11
  have hA₀n : ‖A₀‖ ≤ 1 := norm_involution_le_one hA₀_sa hA₀_sq
  have hA₁n : ‖A₁‖ ≤ 1 := norm_involution_le_one hA₁_sa hA₁_sq
  have hB₀n : ‖B₀‖ ≤ 1 := norm_involution_le_one hB₀_sa hB₀_sq
  have hB₁n : ‖B₁‖ ≤ 1 := norm_involution_le_one hB₁_sa hB₁_sq
  have hCommA : ‖comm A₀ A₁‖ ≤ 2 := by
    calc
      ‖A₀ * A₁ - A₁ * A₀‖ ≤ ‖A₀ * A₁‖ + ‖A₁ * A₀‖ := norm_sub_le _ _
      _ ≤ ‖A₀‖ * ‖A₁‖ + ‖A₁‖ * ‖A₀‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * 1 + 1 * 1 := by
        gcongr
      _ = 2 := by norm_num
  have hCommB : ‖comm B₀ B₁‖ ≤ 2 := by
    calc
      ‖B₀ * B₁ - B₁ * B₀‖ ≤ ‖B₀ * B₁‖ + ‖B₁ * B₀‖ := norm_sub_le _ _
      _ ≤ ‖B₀‖ * ‖B₁‖ + ‖B₁‖ * ‖B₀‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * 1 + 1 * 1 := by
        gcongr
      _ = 2 := by norm_num
  have hSq : ‖S‖ * ‖S‖ = ‖S * S‖ := by
    rw [← CStarRing.norm_star_mul_self, hS_sa]
  have hTsirelson : ‖S‖ ≤ 2 * Real.sqrt 2 := by
    have hS2 : ‖S‖ * ‖S‖ ≤ 8 := by
      calc
        ‖S‖ * ‖S‖ = ‖4 - comm A₀ A₁ * comm B₀ B₁‖ := by rw [hSq, hLandau]
        _ ≤ ‖(4 : 𝓐)‖ + ‖comm A₀ A₁ * comm B₀ B₁‖ := norm_sub_le _ _
        _ ≤ 4 + ‖comm A₀ A₁‖ * ‖comm B₀ B₁‖ :=
          add_le_add (norm_four_le (𝓐 := 𝓐)) (norm_mul_le _ _)
        _ ≤ 4 + 2 * 2 := by
          gcongr
        _ = 8 := by norm_num
    have hRHS : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith [show (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 4 * (Real.sqrt 2 * Real.sqrt 2) by ring]
    have hnonneg : 0 ≤ 2 * Real.sqrt 2 := by positivity
    nlinarith [norm_nonneg S]
  have hClassical : (comm A₀ A₁ = 0 ∨ comm B₀ B₁ = 0) → ‖S‖ ≤ 2 := by
    intro hComm
    have hProd0 : comm A₀ A₁ * comm B₀ B₁ = 0 := by
      rcases hComm with hA | hB
      · rw [hA, zero_mul]
      · rw [hB, mul_zero]
    have hS2 : ‖S‖ * ‖S‖ ≤ 4 := by
      calc
        ‖S‖ * ‖S‖ = ‖4 - comm A₀ A₁ * comm B₀ B₁‖ := by rw [hSq, hLandau]
        _ = ‖(4 : 𝓐)‖ := by rw [hProd0, sub_zero]
        _ ≤ 4 := norm_four_le (𝓐 := 𝓐)
    nlinarith [norm_nonneg S]
  exact ⟨hS_sa, hLandau, hSOS, hTsirelson, hClassical⟩

end CStarTsirelson

end FiniteDimStoneConverseAndNonAmenableKMSModular
end Work
