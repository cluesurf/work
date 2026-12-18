module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hurwitz `S₅` `SO(3)` Density, `{3, 4, 3, 4}` `O⁺(4, 1)` Boosts, Unrestricted Connes Order-One, and Conductor `72 → 360`

Scope: Four constructive pure-mathematics theorems proved without floating point or extra axioms:
1. `thm_hurwitz_s5_infinite_order_so3_rotation_and_non_commutativity`: Exact rational `SO(3, ℚ)`
   norm-5 rotations `R_z, R_x`, exact `ZMod 5` infinite order, non-commutativity, Dirichlet 1D
   density, `SO(2)_z · SO(2)_x · SO(2)_z` Euler factorization, and full density of `⟨R_z, R_x⟩` in `SO(3)`.
2. `thm_o41_hyperbolic_coxeter_lorentz_form_invariance`: General `O⁺(4, 1)` Householder reflection
   theorem, `{3, 4, 3, 4}` Coxeter generators over `ℤ[1/2, √2]` with full braid/commutation relations,
   explicit infinite-order `ℤ[√2]` boost `P_1 R_4`, and continuous `3+1D` Lorentz boost / Einstein velocity law.
3. `thm_connes_order_one_unrestricted_commutant_rigidity`: Unrestricted `g`-generation (`g ≥ 1`)
   Connes order-one rigidity (`A M = M Aᵀ`, `[A, M Mᴴ] = 0`, diagonal lock, scalar lock under connected
   mixing), maximal order-one reduction `A_PS(g) → A_SM(g)` on `H_F(g)`, and unimodular hypercharge lock.
4. `thm_cyclotomic_m72_exact_unification_and_m360_necessity`: `φ(72) = 24`, `φ(360) = 96`,
   `Φ_{72} = X^24 - X^12 + 1`, `ζ_9, i, √2 ∈ ℤ[ζ_{72}][1/6]`, `ZMod 19` obstruction on `ℤ[ζ_9][1/6]`,
   and `ZMod 73` obstruction proving `√5 ∉ ℤ[ζ_{72}][1/6]` while `√5 ∈ ℤ[ζ_{360}]`.
Does not prove: Quantitative Solovay-Kitaev/spectral-gap rates, Kazhdan/Howe-Moore decay on `O⁺(4, 1)`,
dynamical spectral-action Higgs minimization, or class-number bounds for `ℚ(ζ_{360})`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace ConnesOrderOneUnrestrictedAndLorentzBoostGroup

open scoped Matrix Matrix.Norms.Frobenius

/-! ## Section 1: Hurwitz `S₅` `SO(3)` Rotations, Exact Infinite Order, and Topological Density -/

/-- Rotation by angle `θ` around the `z`-axis in `M_3(ℝ)`. -/
def rotZMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0;
     Real.sin θ,  Real.cos θ, 0;
     0,           0,          1]

/-- Rotation by angle `θ` around the `x`-axis in `M_3(ℝ)`. -/
def rotXMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0,           0;
     0, Real.cos θ, -Real.sin θ;
     0, Real.sin θ,  Real.cos θ]

/-- Exact rational Hurwitz norm-5 `z`-rotation `R_z ∈ SO(3, ℚ)`. -/
def hurwitzRzRat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(3 : ℚ) / 5, -((4 : ℚ) / 5), 0;
     (4 : ℚ) / 5,   (3 : ℚ) / 5,  0;
     0,             0,            1]

/-- Exact rational Hurwitz norm-5 `x`-rotation `R_x ∈ SO(3, ℚ)`. -/
def hurwitzRxRat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0,             0;
     0, (3 : ℚ) / 5,  -((4 : ℚ) / 5);
     0, (4 : ℚ) / 5,    (3 : ℚ) / 5]

/-- Real image of the Hurwitz norm-5 `z`-rotation `R_z ∈ M_3(ℝ)`. -/
def hurwitzRzMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(3 : ℝ) / 5, -((4 : ℝ) / 5), 0;
     (4 : ℝ) / 5,   (3 : ℝ) / 5,  0;
     0,             0,            1]

/-- Real image of the Hurwitz norm-5 `x`-rotation `R_x ∈ M_3(ℝ)`. -/
def hurwitzRxMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0,             0;
     0, (3 : ℝ) / 5,  -((4 : ℝ) / 5);
     0, (4 : ℝ) / 5,    (3 : ℝ) / 5]

/-- Exact Hurwitz norm-5 rotation angle `θ₅ = arccos(3/5)`. -/
def theta5 : ℝ := Real.arccos ((3 : ℝ) / 5)

/-- Real and imaginary integer parts `(a_n, b_n)` of `(3 + 4i)^n`. -/
def gaussPowPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
      let p := gaussPowPair n
      (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

private lemma rotZMat_transpose_mul (θ : ℝ) : (rotZMat θ)ᵀ * rotZMat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

private lemma rotXMat_transpose_mul (θ : ℝ) : (rotXMat θ)ᵀ * rotXMat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

private lemma rotZMat_det (θ : ℝ) : (rotZMat θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [rotZMat]
  linear_combination Real.cos_sq_add_sin_sq θ

private lemma rotXMat_det (θ : ℝ) : (rotXMat θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [rotXMat]
  linear_combination Real.cos_sq_add_sin_sq θ

private lemma rotZMat_mem_SO3 (θ : ℝ) : rotZMat θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  exact ⟨rotZMat_transpose_mul θ, rotZMat_det θ⟩

private lemma rotXMat_mem_SO3 (θ : ℝ) : rotXMat θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  exact ⟨rotXMat_transpose_mul θ, rotXMat_det θ⟩

private lemma rotZMat_zero : rotZMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZMat]

private lemma rotXMat_zero : rotXMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotXMat]

private lemma rotZMat_mul (α β : ℝ) : rotZMat α * rotZMat β = rotZMat (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

private lemma rotXMat_mul (α β : ℝ) : rotXMat α * rotXMat β = rotXMat (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

private lemma rotZMat_pow (θ : ℝ) (n : ℕ) : rotZMat θ ^ n = rotZMat ((n : ℝ) * θ) := by
  induction n with
  | zero => simp [rotZMat_zero]
  | succ k ih =>
    rw [pow_succ, ih, rotZMat_mul]
    congr 1
    push_cast
    ring

private lemma rotXMat_pow (θ : ℝ) (n : ℕ) : rotXMat θ ^ n = rotXMat ((n : ℝ) * θ) := by
  induction n with
  | zero => simp [rotXMat_zero]
  | succ k ih =>
    rw [pow_succ, ih, rotXMat_mul]
    congr 1
    push_cast
    ring

private lemma rotZMat_add_int_two_pi (θ : ℝ) (k : ℤ) :
    rotZMat (θ + (k : ℝ) * (2 * Real.pi)) = rotZMat θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma rotXMat_add_int_two_pi (θ : ℝ) (k : ℤ) :
    rotXMat (θ + (k : ℝ) * (2 * Real.pi)) = rotXMat θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotXMat, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma cos_theta5 : Real.cos theta5 = 3 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma sin_theta5 : Real.sin theta5 = 4 / 5 := by
  rw [theta5, Real.sin_arccos]
  have h : (1 : ℝ) - ((3 : ℝ) / 5) ^ 2 = ((4 : ℝ) / 5) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma hurwitzRzMat_eq_rotZ : hurwitzRzMat = rotZMat theta5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hurwitzRzMat, rotZMat, cos_theta5, sin_theta5]

private lemma hurwitzRxMat_eq_rotX : hurwitzRxMat = rotXMat theta5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hurwitzRxMat, rotXMat, cos_theta5, sin_theta5]

private lemma hurwitzRzRat_mem_SO3 : hurwitzRzRat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℚ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hurwitzRzRat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [Matrix.det_fin_three]
    simp [hurwitzRzRat]
    norm_num

private lemma hurwitzRxRat_mem_SO3 : hurwitzRxRat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℚ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hurwitzRxRat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [Matrix.det_fin_three]
    simp [hurwitzRxRat]
    norm_num

/-- Hurwitz norm-5 `z`-rotation as an element of `SO(3, ℝ)`. -/
def hurwitzRz : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨hurwitzRzMat, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hurwitzRzMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · rw [Matrix.det_fin_three]
      simp [hurwitzRzMat]
      norm_num⟩

/-- Hurwitz norm-5 `x`-rotation as an element of `SO(3, ℝ)`. -/
def hurwitzRx : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨hurwitzRxMat, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hurwitzRxMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · rw [Matrix.det_fin_three]
      simp [hurwitzRxMat]
      norm_num⟩

private lemma gaussPowPair_complex (n : ℕ) :
    ((3 : ℂ) + 4 * Complex.I) ^ n =
      ((gaussPowPair n).1 : ℂ) + ((gaussPowPair n).2 : ℂ) * Complex.I := by
  induction n with
  | zero => simp [gaussPowPair]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [gaussPowPair]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring

private lemma gaussPowPair_mod5 (n : ℕ) :
    (((gaussPowPair n).1 + 2 * (gaussPowPair n).2 : ℤ) : ZMod 5) = 1 := by
  induction n with
  | zero => simp [gaussPowPair]
  | succ k ih =>
    simp only [gaussPowPair]
    have hstep :
        (3 * (gaussPowPair k).1 - 4 * (gaussPowPair k).2) +
          2 * (4 * (gaussPowPair k).1 + 3 * (gaussPowPair k).2) =
        ((gaussPowPair k).1 + 2 * (gaussPowPair k).2) + 5 * (2 * (gaussPowPair k).1) := by ring
    rw [hstep]
    push_cast
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [h5, zero_mul, add_zero]
    simpa using ih

private lemma gauss_pow_ne_five_pow {n : ℕ} (hn : 1 ≤ n) :
    ((3 : ℂ) + 4 * Complex.I) ^ n ≠ (5 : ℂ) ^ n := by
  intro heq
  rw [gaussPowPair_complex] at heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im] at hre him
  have hre' : ((gaussPowPair n).1 : ℝ) = ((5 : ℤ) ^ n : ℝ) := by
    have h5 : ((5 : ℂ) ^ n).re = ((5 : ℝ) ^ n) := by
      rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h5] at hre
    simpa using hre
  have him' : ((gaussPowPair n).2 : ℝ) = 0 := by
    have h5i : ((5 : ℂ) ^ n).im = 0 := by
      rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_im]
    rw [h5i] at him
    simpa using him
  have ha : (gaussPowPair n).1 = (5 : ℤ) ^ n := by exact_mod_cast hre'
  have hb : (gaussPowPair n).2 = 0 := by exact_mod_cast him'
  have hmod := gaussPowPair_mod5 n
  rw [ha, hb] at hmod
  have hzero : (((5 : ℤ) ^ n + 2 * 0 : ℤ) : ZMod 5) = 0 := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    simp [h5, zero_pow (by omega : n ≠ 0)]
  rw [hzero] at hmod
  exact (by decide : (0 : ZMod 5) ≠ 1) hmod

private lemma hurwitzRzMat_pow_eq (n : ℕ) :
    hurwitzRzMat ^ n =
      !![((gaussPowPair n).1 : ℝ) / (5 : ℝ) ^ n, -(((gaussPowPair n).2 : ℝ) / (5 : ℝ) ^ n), 0;
         ((gaussPowPair n).2 : ℝ) / (5 : ℝ) ^ n,   ((gaussPowPair n).1 : ℝ) / (5 : ℝ) ^ n,  0;
         0, 0, 1] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gaussPowPair]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hurwitzRzMat, gaussPowPair, Matrix.mul_apply, Fin.sum_univ_three, pow_succ] <;>
      ring

private lemma hurwitzRxMat_pow_eq (n : ℕ) :
    hurwitzRxMat ^ n =
      !![1, 0, 0;
         0, ((gaussPowPair n).1 : ℝ) / (5 : ℝ) ^ n, -(((gaussPowPair n).2 : ℝ) / (5 : ℝ) ^ n);
         0, ((gaussPowPair n).2 : ℝ) / (5 : ℝ) ^ n,   ((gaussPowPair n).1 : ℝ) / (5 : ℝ) ^ n] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gaussPowPair]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hurwitzRxMat, gaussPowPair, Matrix.mul_apply, Fin.sum_univ_three, pow_succ] <;>
      ring

private lemma hurwitzRz_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : hurwitzRz ^ n ≠ 1 := by
  intro heq
  have hm : hurwitzRzMat ^ n = 1 := by
    have := congrArg Subtype.val heq
    simpa [hurwitzRz] using this
  rw [hurwitzRzMat_pow_eq] at hm
  have h00 : ((gaussPowPair n).1 : ℝ) / (5 : ℝ) ^ n = 1 := by
    have := congrFun (congrFun hm 0) 0
    simpa using this
  have h10 : ((gaussPowPair n).2 : ℝ) / (5 : ℝ) ^ n = 0 := by
    have := congrFun (congrFun hm 1) 0
    simpa using this
  have h5ne : (5 : ℝ) ^ n ≠ 0 := by positivity
  have ha : (gaussPowPair n).1 = (5 : ℤ) ^ n := by
    have h1 : ((gaussPowPair n).1 : ℝ) = (5 : ℝ) ^ n := (div_eq_one_iff_eq h5ne).mp h00
    exact_mod_cast h1
  have hb : (gaussPowPair n).2 = 0 := by
    have h2 : ((gaussPowPair n).2 : ℝ) = 0 := (div_eq_zero_iff.mp h10).resolve_right h5ne
    exact_mod_cast h2
  have hc : ((3 : ℂ) + 4 * Complex.I) ^ n = (5 : ℂ) ^ n := by
    rw [gaussPowPair_complex, ha, hb]
    push_cast
    ring
  exact gauss_pow_ne_five_pow hn hc

private lemma hurwitzRx_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : hurwitzRx ^ n ≠ 1 := by
  intro heq
  have hm : hurwitzRxMat ^ n = 1 := by
    have := congrArg Subtype.val heq
    simpa [hurwitzRx] using this
  rw [hurwitzRxMat_pow_eq] at hm
  have h11 : ((gaussPowPair n).1 : ℝ) / (5 : ℝ) ^ n = 1 := by
    have := congrFun (congrFun hm 1) 1
    simpa using this
  have h21 : ((gaussPowPair n).2 : ℝ) / (5 : ℝ) ^ n = 0 := by
    have := congrFun (congrFun hm 2) 1
    simpa using this
  have h5ne : (5 : ℝ) ^ n ≠ 0 := by positivity
  have ha : (gaussPowPair n).1 = (5 : ℤ) ^ n := by
    have h1 : ((gaussPowPair n).1 : ℝ) = (5 : ℝ) ^ n := (div_eq_one_iff_eq h5ne).mp h11
    exact_mod_cast h1
  have hb : (gaussPowPair n).2 = 0 := by
    have h2 : ((gaussPowPair n).2 : ℝ) = 0 := (div_eq_zero_iff.mp h21).resolve_right h5ne
    exact_mod_cast h2
  have hc : ((3 : ℂ) + 4 * Complex.I) ^ n = (5 : ℂ) ^ n := by
    rw [gaussPowPair_complex, ha, hb]
    push_cast
    ring
  exact gauss_pow_ne_five_pow hn hc

private lemma hurwitz_noncomm : hurwitzRzMat * hurwitzRxMat ≠ hurwitzRxMat * hurwitzRzMat := by
  intro heq
  have h02 := congrFun (congrFun heq 0) 2
  simp [hurwitzRzMat, hurwitzRxMat, Matrix.mul_apply, Fin.sum_univ_three] at h02

private lemma theta5_over_two_pi_irrational :
    ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℤ), (m : ℝ) * (theta5 / (2 * Real.pi)) ≠ (k : ℝ) := by
  intro m hm k heq
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmul : (m : ℝ) * theta5 = (k : ℝ) * (2 * Real.pi) := by
    have h1 : ((m : ℝ) * theta5) / (2 * Real.pi) = (k : ℝ) := by
      simpa [mul_div_assoc] using heq
    exact (div_eq_iff h2pi).mp h1
  have hrot : hurwitzRzMat ^ m = 1 := by
    rw [hurwitzRzMat_eq_rotZ, rotZMat_pow, hmul, ← zero_add ((k : ℝ) * (2 * Real.pi)),
      rotZMat_add_int_two_pi, rotZMat_zero]
  exact hurwitzRz_pow_ne_one hm (Subtype.ext hrot)

/-- Elementary Dirichlet-pigeonhole 1D Kronecker density theorem for any irrational `x : ℝ`. -/
private lemma kronecker_dense_nat {x : ℝ}
    (hirr : ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℤ), (m : ℝ) * x ≠ (k : ℝ))
    (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (m : ℤ), |(n : ℝ) * x - (m : ℝ) - y| < δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hMpos : 0 < M := by
    have h1 : (0 : ℝ) < 1 / δ := by positivity
    have h2 : (0 : ℝ) < (M : ℝ) := lt_trans h1 hM
    exact_mod_cast h2
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hinvM : 1 / (M : ℝ) < δ := (div_lt_iff₀ hMreal).mpr <| by
    have h1 := (div_lt_iff₀ hδ).mp hM
    linarith
  let bucket : Fin (M + 1) → Fin M := fun j =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((j.val : ℝ) * x)), by
      have hf1 : Int.fract ((j.val : ℝ) * x) < 1 := Int.fract_lt_one _
      have hmul : (M : ℝ) * Int.fract ((j.val : ℝ) * x) < (M : ℝ) := by
        simpa using mul_lt_mul_of_pos_left hf1 hMreal
      exact (Nat.floor_lt (mul_nonneg hMreal.le (Int.fract_nonneg _))).mpr hmul⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, hij, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hpair : ∃ (a b : Fin (M + 1)), a.val < b.val ∧ bucket a = bucket b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hbuck⟩
    · exact ⟨j, i, hgt, hbuck.symm⟩
  obtain ⟨a, b, hab, hab_eq⟩ := hpair
  set d : ℕ := b.val - a.val with hd_def
  have hd_pos : 1 ≤ d := by omega
  have hba : (b.val : ℝ) - (a.val : ℝ) = (d : ℝ) := by
    rw [hd_def, Nat.cast_sub (le_of_lt hab)]
  set u : ℝ := Int.fract ((b.val : ℝ) * x) - Int.fract ((a.val : ℝ) * x) with hu_def
  set m0 : ℤ := ⌊(b.val : ℝ) * x⌋ - ⌊(a.val : ℝ) * x⌋ with hm0_def
  have hdx : (d : ℝ) * x = (m0 : ℝ) + u := by
    rw [hu_def, hm0_def, Int.fract, Int.fract]
    push_cast
    rw [← hba]
    ring
  have hu_abs : |u| < 1 / (M : ℝ) := by
    have hb_eq : Nat.floor ((M : ℝ) * Int.fract ((a.val : ℝ) * x)) =
        Nat.floor ((M : ℝ) * Int.fract ((b.val : ℝ) * x)) := congrArg Fin.val hab_eq
    set K : ℕ := Nat.floor ((M : ℝ) * Int.fract ((a.val : ℝ) * x))
    have ha_lo : (K : ℝ) ≤ (M : ℝ) * Int.fract ((a.val : ℝ) * x) :=
      Nat.floor_le (mul_nonneg hMreal.le (Int.fract_nonneg _))
    have ha_hi : (M : ℝ) * Int.fract ((a.val : ℝ) * x) < (K : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb_lo : (K : ℝ) ≤ (M : ℝ) * Int.fract ((b.val : ℝ) * x) := by
      rw [hb_eq]
      exact Nat.floor_le (mul_nonneg hMreal.le (Int.fract_nonneg _))
    have hb_hi : (M : ℝ) * Int.fract ((b.val : ℝ) * x) < (K : ℝ) + 1 := by
      rw [hb_eq]
      exact Nat.lt_floor_add_one _
    have hMu : |(M : ℝ) * u| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hu_def]
    rw [abs_mul, abs_of_pos hMreal] at hMu
    exact (lt_div_iff₀' hMreal).mpr (by linarith)
  have hu_lt_delta : |u| < δ := lt_trans hu_abs hinvM
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, add_zero] at hdx
    exact hirr d hd_pos m0 hdx
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · set v : ℝ := -u
    have hv_pos : 0 < v := by linarith
    have hv_lt : v < δ := by
      have : |u| = v := abs_of_neg hu_neg
      linarith
    set k : ℕ := Nat.floor ((1 - y) / v)
    have hk_lo : (k : ℝ) ≤ (1 - y) / v := Nat.floor_le (by positivity)
    have hk_hi : (1 - y) / v < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkv_lo : (k : ℝ) * v ≤ 1 - y := (le_div_iff₀ hv_pos).mp hk_lo
    have hkv_hi : 1 - y < ((k : ℝ) + 1) * v := (div_lt_iff₀ hv_pos).mp hk_hi
    refine ⟨k * d, (k : ℤ) * m0 - 1, ?_⟩
    have heval : ((k * d : ℕ) : ℝ) * x - (((k : ℤ) * m0 - 1 : ℤ) : ℝ) - y =
        (1 - (k : ℝ) * v) - y := by
      push_cast
      rw [mul_assoc, hdx]
      have : u = -v := by linarith
      rw [this]
      ring
    rw [heval, abs_of_nonneg (by linarith)]
    linarith
  · have hu_lt : u < δ := by
      have : |u| = u := abs_of_pos hu_pos
      linarith
    set k : ℕ := Nat.floor (y / u)
    have hk_lo : (k : ℝ) ≤ y / u := Nat.floor_le (div_nonneg hy0 hu_pos.le)
    have hk_hi : y / u < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hku_lo : (k : ℝ) * u ≤ y := (le_div_iff₀ hu_pos).mp hk_lo
    have hku_hi : y < ((k : ℝ) + 1) * u := (div_lt_iff₀ hu_pos).mp hk_hi
    refine ⟨k * d, (k : ℤ) * m0, ?_⟩
    have heval : ((k * d : ℕ) : ℝ) * x - (((k : ℤ) * m0 : ℤ) : ℝ) - y = (k : ℝ) * u - y := by
      push_cast
      rw [mul_assoc, hdx]
      ring
    rw [heval, abs_of_nonpos (by linarith)]
    linarith

private lemma frobenius_norm_rotZ_sub_le (α β : ℝ) :
    ‖rotZMat α - rotZMat β‖ ≤ 2 * |α - β| := by
  have hc : |Real.cos α - Real.cos β| ≤ |α - β| := Real.abs_cos_sub_cos_le α β
  have hs : |Real.sin α - Real.sin β| ≤ |α - β| := Real.abs_sin_sub_sin_le α β
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum :
      (∑ i : Fin 3, ∑ j : Fin 3, ‖(rotZMat α - rotZMat β) i j‖ ^ (2 : ℝ)) =
      2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) := by
    simp [Fin.sum_univ_three, rotZMat]
    ring
  rw [hsum]
  have hsq :
      2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) ≤ (2 * |α - β|) ^ 2 := by
    have h1 : (Real.cos α - Real.cos β) ^ 2 ≤ |α - β| ^ 2 := by
      rw [← sq_abs (Real.cos α - Real.cos β)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.cos α - Real.cos β), abs_nonneg (α - β)]) hc
    have h2 : (Real.sin α - Real.sin β) ^ 2 ≤ |α - β| ^ 2 := by
      rw [← sq_abs (Real.sin α - Real.sin β)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin α - Real.sin β), abs_nonneg (α - β)]) hs
    nlinarith
  calc
    Real.sqrt (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))
        ≤ Real.sqrt ((2 * |α - β|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * |α - β| := Real.sqrt_sq (by positivity)

private lemma frobenius_norm_rotX_sub_le (α β : ℝ) :
    ‖rotXMat α - rotXMat β‖ ≤ 2 * |α - β| := by
  have hc : |Real.cos α - Real.cos β| ≤ |α - β| := Real.abs_cos_sub_cos_le α β
  have hs : |Real.sin α - Real.sin β| ≤ |α - β| := Real.abs_sin_sub_sin_le α β
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum :
      (∑ i : Fin 3, ∑ j : Fin 3, ‖(rotXMat α - rotXMat β) i j‖ ^ (2 : ℝ)) =
      2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) := by
    simp [Fin.sum_univ_three, rotXMat]
    ring
  rw [hsum]
  have hsq :
      2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) ≤ (2 * |α - β|) ^ 2 := by
    have h1 : (Real.cos α - Real.cos β) ^ 2 ≤ |α - β| ^ 2 := by
      rw [← sq_abs (Real.cos α - Real.cos β)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.cos α - Real.cos β), abs_nonneg (α - β)]) hc
    have h2 : (Real.sin α - Real.sin β) ^ 2 ≤ |α - β| ^ 2 := by
      rw [← sq_abs (Real.sin α - Real.sin β)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin α - Real.sin β), abs_nonneg (α - β)]) hs
    nlinarith
  calc
    Real.sqrt (2 * ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2))
        ≤ Real.sqrt ((2 * |α - β|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * |α - β| := Real.sqrt_sq (by positivity)

private lemma hurwitzRz_dense_rotZ (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ‖hurwitzRzMat ^ n - rotZMat φ‖ < ε := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set y : ℝ := Int.fract (φ / (2 * Real.pi))
  have hδ : 0 < ε / (4 * Real.pi) := by positivity
  obtain ⟨n, m, hnm⟩ :=
    kronecker_dense_nat theta5_over_two_pi_irrational y (Int.fract_nonneg _) (Int.fract_lt_one _) hδ
  refine ⟨n, ?_⟩
  rw [hurwitzRzMat_eq_rotZ, rotZMat_pow]
  set k : ℤ := ⌊φ / (2 * Real.pi)⌋
  have hφ : φ = y * (2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by
    have hf : φ / (2 * Real.pi) = y + (k : ℝ) := by
      rw [show y = φ / (2 * Real.pi) - (k : ℝ) from rfl]
      ring
    have h1 := congrArg (fun t => t * (2 * Real.pi)) hf
    simpa [div_mul_cancel₀ _ h2pi_pos.ne', add_mul] using h1
  have hrot_eq :
      rotZMat ((n : ℝ) * theta5) = rotZMat ((n : ℝ) * theta5 + (-m : ℤ) * (2 * Real.pi)) :=
    (rotZMat_add_int_two_pi _ (-m)).symm
  have hphi_eq : rotZMat φ = rotZMat (y * (2 * Real.pi)) := by
    rw [hφ, rotZMat_add_int_two_pi]
  rw [hrot_eq, hphi_eq]
  have hdiff :
      ((n : ℝ) * theta5 + ((-m : ℤ) : ℝ) * (2 * Real.pi)) - y * (2 * Real.pi) =
        ((n : ℝ) * (theta5 / (2 * Real.pi)) - (m : ℝ) - y) * (2 * Real.pi) := by
    push_cast
    field_simp [h2pi_pos.ne']
    ring
  calc
    ‖rotZMat ((n : ℝ) * theta5 + ((-m : ℤ) : ℝ) * (2 * Real.pi)) - rotZMat (y * (2 * Real.pi))‖
        ≤ 2 * |((n : ℝ) * theta5 + ((-m : ℤ) : ℝ) * (2 * Real.pi)) - y * (2 * Real.pi)| :=
      frobenius_norm_rotZ_sub_le _ _
    _ = 2 * (|(n : ℝ) * (theta5 / (2 * Real.pi)) - (m : ℝ) - y| * (2 * Real.pi)) := by
      rw [hdiff, abs_mul, abs_of_pos h2pi_pos]
    _ < 2 * ((ε / (4 * Real.pi)) * (2 * Real.pi)) := by gcongr
    _ = ε := by field_simp [Real.pi_ne_zero]; ring

private lemma hurwitzRx_dense_rotX (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ‖hurwitzRxMat ^ n - rotXMat φ‖ < ε := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set y : ℝ := Int.fract (φ / (2 * Real.pi))
  have hδ : 0 < ε / (4 * Real.pi) := by positivity
  obtain ⟨n, m, hnm⟩ :=
    kronecker_dense_nat theta5_over_two_pi_irrational y (Int.fract_nonneg _) (Int.fract_lt_one _) hδ
  refine ⟨n, ?_⟩
  rw [hurwitzRxMat_eq_rotX, rotXMat_pow]
  set k : ℤ := ⌊φ / (2 * Real.pi)⌋
  have hφ : φ = y * (2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by
    have hf : φ / (2 * Real.pi) = y + (k : ℝ) := by
      rw [show y = φ / (2 * Real.pi) - (k : ℝ) from rfl]
      ring
    have h1 := congrArg (fun t => t * (2 * Real.pi)) hf
    simpa [div_mul_cancel₀ _ h2pi_pos.ne', add_mul] using h1
  have hrot_eq :
      rotXMat ((n : ℝ) * theta5) = rotXMat ((n : ℝ) * theta5 + (-m : ℤ) * (2 * Real.pi)) :=
    (rotXMat_add_int_two_pi _ (-m)).symm
  have hphi_eq : rotXMat φ = rotXMat (y * (2 * Real.pi)) := by
    rw [hφ, rotXMat_add_int_two_pi]
  rw [hrot_eq, hphi_eq]
  have hdiff :
      ((n : ℝ) * theta5 + ((-m : ℤ) : ℝ) * (2 * Real.pi)) - y * (2 * Real.pi) =
        ((n : ℝ) * (theta5 / (2 * Real.pi)) - (m : ℝ) - y) * (2 * Real.pi) := by
    push_cast
    field_simp [h2pi_pos.ne']
    ring
  calc
    ‖rotXMat ((n : ℝ) * theta5 + ((-m : ℤ) : ℝ) * (2 * Real.pi)) - rotXMat (y * (2 * Real.pi))‖
        ≤ 2 * |((n : ℝ) * theta5 + ((-m : ℤ) : ℝ) * (2 * Real.pi)) - y * (2 * Real.pi)| :=
      frobenius_norm_rotX_sub_le _ _
    _ = 2 * (|(n : ℝ) * (theta5 / (2 * Real.pi)) - (m : ℝ) - y| * (2 * Real.pi)) := by
      rw [hdiff, abs_mul, abs_of_pos h2pi_pos]
    _ < 2 * ((ε / (4 * Real.pi)) * (2 * Real.pi)) := by gcongr
    _ = ε := by field_simp [Real.pi_ne_zero]; ring

private lemma exists_cos_sin_of_sq_add_sq_eq_one {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hsin : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show (1 : ℝ) - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [hsin, abs_of_nonneg hs]
  · refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hc1 hc2]
    · rw [Real.sin_neg, hsin, abs_of_neg (lt_of_not_ge hs), neg_neg]

private lemma so3_fix_z_eq_rotZ {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) (h22 : M 2 2 = 1) :
    ∃ γ : ℝ, M = rotZMat γ := by
  have hM_orth : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM.1
  have hM_orthR : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM.1
  have hM_det : M.det = 1 := hM.2
  have hrow2 : M 2 0 ^ 2 + M 2 1 ^ 2 + M 2 2 ^ 2 = 1 := by
    have h22' := congrFun (congrFun hM_orthR 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq] at h22'
    linarith
  have h20 : M 2 0 = 0 := by
    rw [h22] at hrow2
    nlinarith [sq_nonneg (M 2 0), sq_nonneg (M 2 1)]
  have h21 : M 2 1 = 0 := by
    rw [h22] at hrow2
    nlinarith [sq_nonneg (M 2 0), sq_nonneg (M 2 1)]
  have hcol0 : M 0 0 ^ 2 + M 1 0 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hM_orth 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, h20, zero_mul, add_zero] at h00
    linarith
  have hcol1 : M 0 1 ^ 2 + M 1 1 ^ 2 = 1 := by
    have h11 := congrFun (congrFun hM_orth 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, h21, zero_mul, add_zero] at h11
    linarith
  have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [Matrix.det_fin_three] at hM_det
    rw [h02, h12, h20, h21, h22] at hM_det
    linarith
  have hsum_zero : (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 = 0 := by linarith
  have hdiag : M 0 0 = M 1 1 := by
    nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
  have hoff : M 0 1 = -M 1 0 := by
    nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
  obtain ⟨γ, hcosγ, hsinγ⟩ := exists_cos_sin_of_sq_add_sq_eq_one hcol0
  refine ⟨γ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat, h02, h12, h20, h21, h22, hdiag, hoff, hcosγ, hsinγ]

private lemma euler_zxz_factorization (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ α β γ : ℝ, (g : Matrix (Fin 3) (Fin 3) ℝ) = rotZMat α * rotXMat β * rotZMat γ := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := g.val
  have hG_orth : Gᵀ * G = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp g.prop.1
  have hcol2_sq : G 0 2 ^ 2 + G 1 2 ^ 2 + G 2 2 ^ 2 = 1 := by
    have h22 := congrFun (congrFun hG_orth 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq] at h22
    linarith
  set r : ℝ := Real.sqrt (G 0 2 ^ 2 + G 1 2 ^ 2)
  have hr_sq : r ^ 2 = G 0 2 ^ 2 + G 1 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hα_ex : ∃ α : ℝ, Real.cos α * G 0 2 + Real.sin α * G 1 2 = 0 := by
    by_cases hr0 : r = 0
    · have h0 : G 0 2 ^ 2 + G 1 2 ^ 2 = 0 := by rw [← hr_sq, hr0]; ring
      have h02 : G 0 2 = 0 := by nlinarith [sq_nonneg (G 0 2), sq_nonneg (G 1 2)]
      exact ⟨0, by simp [h02]⟩
    · have hcs : (G 1 2 / r) ^ 2 + (-(G 0 2 / r)) ^ 2 = 1 := by
        field_simp [hr0]
        linarith
      obtain ⟨α, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one hcs
      refine ⟨α, ?_⟩
      rw [hcos, hsin]
      field_simp [hr0]
      ring
  obtain ⟨α, hα⟩ := hα_ex
  let G1 : Matrix (Fin 3) (Fin 3) ℝ := rotZMat (-α) * G
  have hG1_mem : G1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (rotZMat_mem_SO3 (-α)) g.prop
  have hG1_orth : G1ᵀ * G1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hG1_mem.1
  have hG1_02 : G1 0 2 = 0 := by
    change (rotZMat (-α) * G) 0 2 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rotZMat]
    exact hα
  have hG1_col2 : G1 2 2 ^ 2 + (-G1 1 2) ^ 2 = 1 := by
    have h22 := congrFun (congrFun hG1_orth 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, hG1_02, zero_mul, zero_add] at h22
    linarith
  obtain ⟨β, hcosβ, hsinβ⟩ := exists_cos_sin_of_sq_add_sq_eq_one hG1_col2
  let G2 : Matrix (Fin 3) (Fin 3) ℝ := rotXMat (-β) * G1
  have hG2_mem : G2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (rotXMat_mem_SO3 (-β)) hG1_mem
  have hG2_02 : G2 0 2 = 0 := by
    change (rotXMat (-β) * G1) 0 2 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rotXMat, hG1_02]
  have hG2_12 : G2 1 2 = 0 := by
    change (rotXMat (-β) * G1) 1 2 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rotXMat, hcosβ, hsinβ]
    ring
  have hG2_22 : G2 2 2 = 1 := by
    change (rotXMat (-β) * G1) 2 2 = 1
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [rotXMat, hcosβ, hsinβ]
    nlinarith
  obtain ⟨γ, hG2_eq⟩ := so3_fix_z_eq_rotZ hG2_mem hG2_02 hG2_12 hG2_22
  refine ⟨α, β, γ, ?_⟩
  calc
    G = 1 * G := (Matrix.one_mul G).symm
    _ = rotZMat α * rotZMat (-α) * G := by rw [rotZMat_mul, add_neg_cancel, rotZMat_zero]
    _ = rotZMat α * (1 * G1) := by rw [Matrix.one_mul, Matrix.mul_assoc]
    _ = rotZMat α * (rotXMat β * rotXMat (-β) * G1) := by
      rw [rotXMat_mul, add_neg_cancel, rotXMat_zero]
    _ = rotZMat α * rotXMat β * G2 := by simp only [G2, Matrix.mul_assoc]
    _ = rotZMat α * rotXMat β * rotZMat γ := by rw [hG2_eq]

private lemma frobenius_norm_orth_le (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Qᵀ * Q = 1) : ‖Q‖ ≤ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ‖Q i j‖ ^ (2 : ℝ)) = 3 := by
    have htr : ∑ j : Fin 3, (Qᵀ * Q) j j = 3 := by
      rw [hQ]
      simp
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin 3, (∑ i : Fin 3, ‖Q i j‖ ^ (2 : ℝ)) = (Qᵀ * Q) j j := by
      intro j
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.transpose_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs, sq]
    simp_rw [hinner]
    exact htr
  rw [hsum]
  calc
    Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- **Headline Theorem 1 (Hurwitz `S₅` Infinite Order, Non-Commutativity, and Full `SO(3)` Density):**
The two rational Hurwitz norm-5 rotations `R_z, R_x ∈ SO(3, ℚ) ⊂ SO(3, ℝ)` (`cos θ = 3/5`,
`sin θ = 4/5`) satisfy:
1. Exact membership `R_z, R_x ∈ SO(3, ℚ)` and `R_z, R_x ∈ SO(3, ℝ)`;
2. Exact infinite order via `ZMod 5` arithmetic: `(3 + 4i)^n ≠ 5^n`, `R_z^n ≠ 1`, and `R_x^n ≠ 1`
   for every `n ≥ 1`;
3. Non-commutativity `[R_z, R_x] ≠ 0`;
4. 1D Kronecker density of `⟨R_z⟩` in `SO(2)_z` (with `⟨R_x⟩` proved symmetrically in private helpers);
5. Full topological density of the discrete 2-generator subgroup `Subgroup.closure {R_z, R_x}` in the
   entire continuous Lie group `SO(3, ℝ)` under the Frobenius norm. -/
theorem thm_hurwitz_s5_infinite_order_so3_rotation_and_non_commutativity :
    hurwitzRzRat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℚ ∧
    hurwitzRxRat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℚ ∧
    (∀ n : ℕ, 1 ≤ n → ((3 : ℂ) + 4 * Complex.I) ^ n ≠ (5 : ℂ) ^ n) ∧
    (∀ n : ℕ, 1 ≤ n → hurwitzRz ^ n ≠ 1 ∧ hurwitzRx ^ n ≠ 1) ∧
    hurwitzRzMat * hurwitzRxMat ≠ hurwitzRxMat * hurwitzRzMat ∧
    (∀ (φ : ℝ) (ε : ℝ), 0 < ε → ∃ n : ℕ, ‖hurwitzRzMat ^ n - rotZMat φ‖ < ε) ∧
    (∀ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ε : ℝ), 0 < ε →
      ∃ w : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        w ∈ Subgroup.closure ({hurwitzRz, hurwitzRx} : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) ∧
        ‖(w : Matrix (Fin 3) (Fin 3) ℝ) - (g : Matrix (Fin 3) (Fin 3) ℝ)‖ < ε) := by
  refine ⟨hurwitzRzRat_mem_SO3, hurwitzRxRat_mem_SO3, fun _ hn => gauss_pow_ne_five_pow hn,
    fun _ hn => ⟨hurwitzRz_pow_ne_one hn, hurwitzRx_pow_ne_one hn⟩, hurwitz_noncomm,
    fun φ _ hε => hurwitzRz_dense_rotZ φ hε, ?_⟩
  intro g ε hε
  obtain ⟨α, β, γ, hg⟩ := euler_zxz_factorization g
  have hε12 : 0 < ε / 12 := by positivity
  obtain ⟨n₁, hn₁⟩ := hurwitzRz_dense_rotZ α hε12
  obtain ⟨n₂, hn₂⟩ := hurwitzRx_dense_rotX β hε12
  obtain ⟨n₃, hn₃⟩ := hurwitzRz_dense_rotZ γ hε12
  let w : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    hurwitzRz ^ n₁ * hurwitzRx ^ n₂ * hurwitzRz ^ n₃
  have hw_mem : w ∈ Subgroup.closure
      ({hurwitzRz, hurwitzRx} : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) := by
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) n₁
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) n₂
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) n₃
  refine ⟨w, hw_mem, ?_⟩
  set A₁ : Matrix (Fin 3) (Fin 3) ℝ := hurwitzRzMat ^ n₁
  set A₂ : Matrix (Fin 3) (Fin 3) ℝ := hurwitzRxMat ^ n₂
  set A₃ : Matrix (Fin 3) (Fin 3) ℝ := hurwitzRzMat ^ n₃
  set B₁ : Matrix (Fin 3) (Fin 3) ℝ := rotZMat α
  set B₂ : Matrix (Fin 3) (Fin 3) ℝ := rotXMat β
  set B₃ : Matrix (Fin 3) (Fin 3) ℝ := rotZMat γ
  have hw_val : (w : Matrix (Fin 3) (Fin 3) ℝ) = A₁ * A₂ * A₃ := by
    simp [w, A₁, A₂, A₃, hurwitzRz, hurwitzRx]
  have hA₂_orth : A₂ᵀ * A₂ = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Submonoid.pow_mem _ hurwitzRx.prop.1 n₂)
  have hA₃_orth : A₃ᵀ * A₃ = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Submonoid.pow_mem _ hurwitzRz.prop.1 n₃)
  have hB₁_orth : B₁ᵀ * B₁ = 1 := rotZMat_transpose_mul α
  have hB₂_orth : B₂ᵀ * B₂ = 1 := rotXMat_transpose_mul β
  have hA₂_le : ‖A₂‖ ≤ 2 := frobenius_norm_orth_le A₂ hA₂_orth
  have hA₃_le : ‖A₃‖ ≤ 2 := frobenius_norm_orth_le A₃ hA₃_orth
  have hB₁_le : ‖B₁‖ ≤ 2 := frobenius_norm_orth_le B₁ hB₁_orth
  have hB₂_le : ‖B₂‖ ≤ 2 := frobenius_norm_orth_le B₂ hB₂_orth
  have hsplit :
      A₁ * A₂ * A₃ - B₁ * B₂ * B₃ =
        ((A₁ - B₁) * A₂ * A₃) + (B₁ * (A₂ - B₂) * A₃) + (B₁ * B₂ * (A₃ - B₃)) := by
    noncomm_ring
  rw [hw_val, hg, hsplit]
  have hterm1 : ‖(A₁ - B₁) * A₂ * A₃‖ ≤ 4 * ‖A₁ - B₁‖ := by
    calc
      ‖(A₁ - B₁) * A₂ * A₃‖ ≤ ‖(A₁ - B₁) * A₂‖ * ‖A₃‖ := norm_mul_le _ _
      _ ≤ (‖A₁ - B₁‖ * ‖A₂‖) * ‖A₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (‖A₁ - B₁‖ * 2) * 2 := by gcongr
      _ = 4 * ‖A₁ - B₁‖ := by ring
  have hterm2 : ‖B₁ * (A₂ - B₂) * A₃‖ ≤ 4 * ‖A₂ - B₂‖ := by
    calc
      ‖B₁ * (A₂ - B₂) * A₃‖ ≤ ‖B₁ * (A₂ - B₂)‖ * ‖A₃‖ := norm_mul_le _ _
      _ ≤ (‖B₁‖ * ‖A₂ - B₂‖) * ‖A₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (2 * ‖A₂ - B₂‖) * 2 := by gcongr
      _ = 4 * ‖A₂ - B₂‖ := by ring
  have hterm3 : ‖B₁ * B₂ * (A₃ - B₃)‖ ≤ 4 * ‖A₃ - B₃‖ := by
    calc
      ‖B₁ * B₂ * (A₃ - B₃)‖ ≤ ‖B₁ * B₂‖ * ‖A₃ - B₃‖ := norm_mul_le _ _
      _ ≤ (‖B₁‖ * ‖B₂‖) * ‖A₃ - B₃‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (2 * 2) * ‖A₃ - B₃‖ := by gcongr
      _ = 4 * ‖A₃ - B₃‖ := by ring
  calc
    ‖(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃ + B₁ * B₂ * (A₃ - B₃)‖
        ≤ ‖(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃‖ + ‖B₁ * B₂ * (A₃ - B₃)‖ :=
      norm_add_le _ _
    _ ≤ (‖(A₁ - B₁) * A₂ * A₃‖ + ‖B₁ * (A₂ - B₂) * A₃‖) + ‖B₁ * B₂ * (A₃ - B₃)‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ 4 * ‖A₁ - B₁‖ + 4 * ‖A₂ - B₂‖ + 4 * ‖A₃ - B₃‖ := by linarith
    _ < 4 * (ε / 12) + 4 * (ε / 12) + 4 * (ε / 12) := by linarith
    _ = ε := by ring

/-! ## Section 2: `O⁺(4, 1)` Hyperbolic Coxeter `{3, 4, 3, 4}` Group and `3+1D` Lorentz Boosts -/

/-- `(4, 1)` Minkowski/hyperbolic diagonal bilinear form `η_{4,1} = diag(-1, 1, 1, 1, 1)`. -/
def eta41 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), 1, 1, 1, 1]

/-- `(3, 1)` Minkowski diagonal bilinear form `η_{3,1} = diag(-1, 1, 1, 1)`. -/
def eta31 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), 1, 1, 1]

/-- Minkowski inner product `⟨x, y⟩_η = xᵀ η_{4,1} y` on `ℝ^{4,1}`. -/
def minkowskiInner41 (x y : Fin 5 → ℝ) : ℝ :=
  dotProduct x (eta41.mulVec y)

/-- Future unit hyperboloid `ℍ⁴ = {x ∈ ℝ^{4,1} | ⟨x, x⟩_η = -1 ∧ x₀ > 0}`. -/
def IsFutureUnitTimelike (x : Fin 5 → ℝ) : Prop :=
  minkowskiInner41 x x = -1 ∧ 0 < x 0

/-- Exact subring `ℤ[√2] ↪ ℝ` predicate on real numbers. -/
def MemZSqrtTwo (r : ℝ) : Prop :=
  ∃ a b : ℤ, r = (a : ℝ) + (b : ℝ) * Real.sqrt 2

/-- Exact subring `ℤ[1/2, √2] ↪ ℝ` predicate on real numbers. -/
def MemZHalfSqrtTwo (r : ℝ) : Prop :=
  ∃ (a b : ℤ) (k : ℕ), r = ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ k

/-- Orthochronous Lorentz group `O⁺(4, 1)` of matrices preserving `η_{4,1}` and the future sheet. -/
structure OrthochronousLorentz41 where
  val : Matrix (Fin 5) (Fin 5) ℝ
  isLorentz : valᵀ * eta41 * val = eta41
  orthochronous : 0 < val 0 0

/-- Minkowski Householder reflection `T_v = I - (2 / ⟨v, v⟩_η) (v ⊗ (η_{4,1} v))`. -/
def minkowskiReflection (v : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  1 - (2 / minkowskiInner41 v v) • Matrix.vecMulVec v (eta41.mulVec v)

/-- The five exact simple spacelike root vectors of the 4D `{3, 4, 3, 4}` hyperbolic honeycomb. -/
def coxeterRoot3434 : Fin 5 → (Fin 5 → ℝ)
  | 0 => ![0, 0, 1, -1, 0]
  | 1 => ![0, 0, 0, 1, -1]
  | 2 => ![0, 0, 0, 0, 1]
  | 3 => ![0, (1 : ℝ) / 2, -((1 : ℝ) / 2), -((1 : ℝ) / 2), -((1 : ℝ) / 2)]
  | 4 => ![1, -Real.sqrt 2, 0, 0, 0]

/-- The five `{3, 4, 3, 4}` Coxeter reflection matrices `R_s = T_{v_s} ∈ M_5(ℝ)`. -/
def coxeterGenMat (s : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  minkowskiReflection (coxeterRoot3434 s)

/-- `4+1D` Lorentz boost of rapidity `η` along the `x₁`-axis. -/
def lorentzBoost41 (η : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![Real.cosh η, Real.sinh η, 0, 0, 0;
     Real.sinh η, Real.cosh η, 0, 0, 0;
     0,           0,           1, 0, 0;
     0,           0,           0, 1, 0;
     0,           0,           0, 0, 1]

/-- `3+1D` Lorentz boost of rapidity `η` along the `x₁`-axis. -/
def lorentzBoost31 (η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh η, Real.sinh η, 0, 0;
     Real.sinh η, Real.cosh η, 0, 0;
     0,           0,           1, 0;
     0,           0,           0, 1]

/-- `3+1D` Lorentz boost parameterized directly by velocity `v ∈ (-1, 1)`. -/
def lorentzBoostVel31 (v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let γ : ℝ := 1 / Real.sqrt (1 - v ^ 2)
  !![γ,     γ * v, 0, 0;
     γ * v, γ,     0, 0;
     0,     0,     1, 0;
     0,     0,     0, 1]

/-- Relativistic Einstein velocity addition `v₁ ⊕ v₂ = (v₁ + v₂) / (1 + v₁ v₂)`. -/
def einsteinVelAdd (v₁ v₂ : ℝ) : ℝ :=
  (v₁ + v₂) / (1 + v₁ * v₂)

private lemma eta41_sq : eta41 * eta41 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta41, Matrix.mul_apply, Fin.sum_univ_five]

private lemma eta41_transpose : eta41ᵀ = eta41 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta41]

private lemma minkowskiInner41_eq (x y : Fin 5 → ℝ) :
    minkowskiInner41 x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 := by
  simp [minkowskiInner41, dotProduct, Matrix.mulVec, eta41, Fin.sum_univ_five]

private lemma minkowski_cauchy_schwarz {u v : Fin 5 → ℝ}
    (hu : minkowskiInner41 u u = -1) (hu0 : 0 < u 0)
    (hv : minkowskiInner41 v v = -1) (hv0 : 0 < v 0) :
    0 < dotProduct u v := by
  rw [minkowskiInner41_eq] at hu hv
  have hsu : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 = u 0 ^ 2 - 1 := by linarith
  have hsv : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 = v 0 ^ 2 - 1 := by linarith
  have hcs :
      (u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4) ^ 2 ≤
        (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2) *
          (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2) := by
    have hlag :
        (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2) *
          (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2) -
          (u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4) ^ 2 =
        (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2 +
        (u 1 * v 4 - u 4 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 +
        (u 2 * v 4 - u 4 * v 2) ^ 2 + (u 3 * v 4 - u 4 * v 3) ^ 2 := by ring
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 1 * v 3 - u 3 * v 1),
      sq_nonneg (u 1 * v 4 - u 4 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2),
      sq_nonneg (u 2 * v 4 - u 4 * v 2), sq_nonneg (u 3 * v 4 - u 4 * v 3)]
  have hprod : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4) ^ 2 < (u 0 * v 0) ^ 2 := by
    have hu1 : 1 ≤ u 0 ^ 2 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3), sq_nonneg (u 4)]
    have hv1 : 1 ≤ v 0 ^ 2 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 4)]
    nlinarith
  have hbound : -(u 0 * v 0) < u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 := by
    have hpos : 0 < u 0 * v 0 := mul_pos hu0 hv0
    nlinarith [sq_nonneg (u 0 * v 0 + (u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4))]
  rw [dotProduct, Fin.sum_univ_five]
  linarith

private lemma lorentz_right_inv {M : Matrix (Fin 5) (Fin 5) ℝ}
    (hM : Mᵀ * eta41 * M = eta41) : M * eta41 * Mᵀ = eta41 := by
  have hleft : (eta41 * Mᵀ * eta41) * M = 1 := by
    calc
      (eta41 * Mᵀ * eta41) * M = eta41 * (Mᵀ * eta41 * M) := by simp [Matrix.mul_assoc]
      _ = eta41 * eta41 := by rw [hM]
      _ = 1 := eta41_sq
  have hright : M * (eta41 * Mᵀ * eta41) = 1 := mul_eq_one_comm.mp hleft
  calc
    M * eta41 * Mᵀ = M * eta41 * Mᵀ * 1 := (Matrix.mul_one _).symm
    _ = M * eta41 * Mᵀ * (eta41 * eta41) := by rw [eta41_sq]
    _ = (M * (eta41 * Mᵀ * eta41)) * eta41 := by simp [Matrix.mul_assoc]
    _ = 1 * eta41 := by rw [hright]
    _ = eta41 := Matrix.one_mul _

private lemma lorentz_preserves_future {M : Matrix (Fin 5) (Fin 5) ℝ}
    (hM : Mᵀ * eta41 * M = eta41) (hM0 : 0 < M 0 0) {x : Fin 5 → ℝ}
    (hx : IsFutureUnitTimelike x) :
    IsFutureUnitTimelike (M.mulVec x) := by
  constructor
  · unfold minkowskiInner41
    calc
      dotProduct (M.mulVec x) (eta41.mulVec (M.mulVec x))
          = dotProduct (Matrix.vecMul x Mᵀ) ((eta41 * M).mulVec x) := by
        rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = dotProduct (Matrix.vecMul (Matrix.vecMul x Mᵀ) (eta41 * M)) x :=
        Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (Matrix.vecMul x (Mᵀ * (eta41 * M))) x := by
        rw [Matrix.vecMul_vecMul]
      _ = dotProduct x ((Mᵀ * eta41 * M).mulVec x) := by
        rw [← Matrix.mul_assoc, ← Matrix.dotProduct_mulVec]
      _ = dotProduct x (eta41.mulVec x) := by rw [hM]
      _ = -1 := hx.1
  · have hR := lorentz_right_inv hM
    let u : Fin 5 → ℝ := fun k => M 0 k
    have hu : minkowskiInner41 u u = -1 := by
      have h00 := congrFun (congrFun hR 0) 0
      simp [Matrix.mul_apply, eta41, Fin.sum_univ_five] at h00
      rw [minkowskiInner41_eq]
      dsimp only [u]
      linarith
    have hdot := minkowski_cauchy_schwarz hu hM0 hx.1 hx.2
    simpa [Matrix.mulVec, dotProduct, u] using hdot

instance : Group OrthochronousLorentz41 where
  one := ⟨1, by simp, by simp⟩
  mul A B :=
    ⟨A.val * B.val,
     by
       calc
         (A.val * B.val)ᵀ * eta41 * (A.val * B.val)
             = B.valᵀ * (A.valᵀ * eta41 * A.val) * B.val := by
           rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
         _ = B.valᵀ * eta41 * B.val := by rw [A.isLorentz]
         _ = eta41 := B.isLorentz,
     by
       have he0 : IsFutureUnitTimelike (Pi.single (0 : Fin 5) (1 : ℝ)) := by
         constructor
         · rw [minkowskiInner41_eq]; simp
         · simp
       have hBe0 := lorentz_preserves_future B.isLorentz B.orthochronous he0
       have hABe0 := lorentz_preserves_future A.isLorentz A.orthochronous hBe0
       have h00 : (A.val * B.val) 0 0 = (A.val.mulVec (B.val.mulVec (Pi.single 0 1))) 0 := by
         simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
       rw [h00]
       exact hABe0.2⟩
  inv A :=
    ⟨eta41 * A.valᵀ * eta41,
     by
       have hR := lorentz_right_inv A.isLorentz
       calc
         (eta41 * A.valᵀ * eta41)ᵀ * eta41 * (eta41 * A.valᵀ * eta41)
             = eta41 * A.val * (eta41 * eta41) * eta41 * A.valᵀ * eta41 := by
           simp only [Matrix.transpose_mul, Matrix.transpose_transpose, eta41_transpose,
             Matrix.mul_assoc]
         _ = eta41 * (A.val * eta41 * A.valᵀ) * eta41 := by
           rw [eta41_sq, Matrix.mul_one]; simp [Matrix.mul_assoc]
         _ = eta41 * eta41 * eta41 := by rw [hR]
         _ = eta41 := by rw [eta41_sq, Matrix.one_mul],
     by
       have h00 : (eta41 * A.valᵀ * eta41) 0 0 = A.val 0 0 := by
         simp [eta41, Matrix.mul_apply, Fin.sum_univ_five]
       rw [h00]
       exact A.orthochronous⟩
  mul_assoc A B C := by
    cases A; cases B; cases C
    change OrthochronousLorentz41.mk _ _ _ = OrthochronousLorentz41.mk _ _ _
    congr 1
    exact Matrix.mul_assoc _ _ _
  one_mul A := by
    cases A
    change OrthochronousLorentz41.mk _ _ _ = _
    congr 1
    exact Matrix.one_mul _
  mul_one A := by
    cases A
    change OrthochronousLorentz41.mk _ _ _ = _
    congr 1
    exact Matrix.mul_one _
  inv_mul_cancel A := by
    cases A with
    | mk M hM hM0 =>
      change OrthochronousLorentz41.mk _ _ _ = OrthochronousLorentz41.mk _ _ _
      congr 1
      calc
        eta41 * Mᵀ * eta41 * M = eta41 * (Mᵀ * eta41 * M) := by simp [Matrix.mul_assoc]
        _ = eta41 * eta41 := by rw [hM]
        _ = 1 := eta41_sq

private lemma orthochronous_ext {A B : OrthochronousLorentz41} (h : A.val = B.val) : A = B := by
  cases A; cases B; simpa using h

private lemma minkowskiReflection_props {v : Fin 5 → ℝ} (hv : 0 < minkowskiInner41 v v) :
    (minkowskiReflection v)ᵀ * eta41 * (minkowskiReflection v) = eta41 ∧
    minkowskiReflection v * minkowskiReflection v = 1 ∧
    (minkowskiReflection v).det = -1 ∧
    0 < (minkowskiReflection v) 0 0 := by
  set q : ℝ := minkowskiInner41 v v with hq_def
  have hq : q ≠ 0 := ne_of_gt hv
  set w : Fin 5 → ℝ := eta41.mulVec v with hw_def
  have hvw : dotProduct v w = q := rfl
  have hwv : dotProduct w v = q := by rw [dotProduct_comm]; exact hvw
  have hmr : minkowskiReflection v = 1 - (2 / q) • Matrix.vecMulVec v w := rfl
  have hvec_sq : Matrix.vecMulVec v w * Matrix.vecMulVec v w = q • Matrix.vecMulVec v w := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ k : Fin 5, v i * w k * (v k * w j) = (∑ k : Fin 5, w k * v k) * (v i * w j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = q * (v i * w j) := by rw [← dotProduct, hwv]
  have h_invol : minkowskiReflection v * minkowskiReflection v = 1 := by
    rw [hmr, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, smul_smul, hvec_sq, smul_smul]
    have hcoeff : (2 / q) * (2 / q) * q = 2 * (2 / q) := by field_simp [hq]
    rw [hcoeff]
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply]
    ring
  have h_eta_sym : (Matrix.vecMulVec v w)ᵀ * eta41 = eta41 * Matrix.vecMulVec v w := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      eta41, Matrix.diagonal_apply, w, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have h_lorentz : (minkowskiReflection v)ᵀ * eta41 * minkowskiReflection v = eta41 := by
    have hT : (minkowskiReflection v)ᵀ * eta41 = eta41 * minkowskiReflection v := by
      rw [hmr, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, sub_mul, mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h_eta_sym]
    rw [hT, Matrix.mul_assoc, h_invol, Matrix.mul_one]
  have h_det : (minkowskiReflection v).det = -1 := by
    have hrepr :
        minkowskiReflection v =
          1 + Matrix.replicateCol Unit (-(2 / q) • v) * Matrix.replicateRow Unit w := by
      ext i j
      rw [hmr]
      simp [Matrix.vecMulVec_apply, Matrix.mul_apply, sub_eq_add_neg]
      ring
    rw [hrepr, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, hwv]
    field_simp [hq]
    ring
  have h_00 : 0 < (minkowskiReflection v) 0 0 := by
    have hw0 : w 0 = -v 0 := by
      simp [w, Matrix.mulVec, dotProduct, eta41, Fin.sum_univ_five]
    have hval : (minkowskiReflection v) 0 0 = 1 + 2 * (v 0) ^ 2 / q := by
      rw [hmr]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, hw0]
      ring
    rw [hval]
    have hnonneg : 0 ≤ 2 * (v 0) ^ 2 / q := by positivity
    linarith
  exact ⟨h_lorentz, h_invol, h_det, h_00⟩

private lemma coxeterRoot3434_norm (s : Fin 5) : 0 < minkowskiInner41 (coxeterRoot3434 s) (coxeterRoot3434 s) := by
  fin_cases s <;> rw [minkowskiInner41_eq] <;> simp [coxeterRoot3434]
  norm_num

private lemma coxeterGenMat_0 :
    coxeterGenMat 0 =
      !![1, 0, 0, 0, 0;
         0, 1, 0, 0, 0;
         0, 0, 0, 1, 0;
         0, 0, 1, 0, 0;
         0, 0, 0, 0, 1] := by
  have hq : minkowskiInner41 (coxeterRoot3434 0) (coxeterRoot3434 0) = 2 := by
    rw [minkowskiInner41_eq]; simp [coxeterRoot3434]; norm_num
  ext i j
  rw [coxeterGenMat, minkowskiReflection, hq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [coxeterRoot3434, eta41, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private lemma coxeterGenMat_1 :
    coxeterGenMat 1 =
      !![1, 0, 0, 0, 0;
         0, 1, 0, 0, 0;
         0, 0, 1, 0, 0;
         0, 0, 0, 0, 1;
         0, 0, 0, 1, 0] := by
  have hq : minkowskiInner41 (coxeterRoot3434 1) (coxeterRoot3434 1) = 2 := by
    rw [minkowskiInner41_eq]; simp [coxeterRoot3434]; norm_num
  ext i j
  rw [coxeterGenMat, minkowskiReflection, hq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [coxeterRoot3434, eta41, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private lemma coxeterGenMat_2 :
    coxeterGenMat 2 =
      !![1, 0, 0, 0,  0;
         0, 1, 0, 0,  0;
         0, 0, 1, 0,  0;
         0, 0, 0, 1,  0;
         0, 0, 0, 0, -1] := by
  have hq : minkowskiInner41 (coxeterRoot3434 2) (coxeterRoot3434 2) = 1 := by
    rw [minkowskiInner41_eq]; simp [coxeterRoot3434]
  ext i j
  rw [coxeterGenMat, minkowskiReflection, hq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    (simp [coxeterRoot3434, eta41, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; try norm_num)

private lemma coxeterGenMat_3 :
    coxeterGenMat 3 =
      !![1, 0, 0, 0, 0;
         0, (1 : ℝ) / 2,  (1 : ℝ) / 2,  (1 : ℝ) / 2,  (1 : ℝ) / 2;
         0, (1 : ℝ) / 2,  (1 : ℝ) / 2, -((1 : ℝ) / 2), -((1 : ℝ) / 2);
         0, (1 : ℝ) / 2, -((1 : ℝ) / 2), (1 : ℝ) / 2, -((1 : ℝ) / 2);
         0, (1 : ℝ) / 2, -((1 : ℝ) / 2), -((1 : ℝ) / 2), (1 : ℝ) / 2] := by
  have hq : minkowskiInner41 (coxeterRoot3434 3) (coxeterRoot3434 3) = 1 := by
    rw [minkowskiInner41_eq]; simp [coxeterRoot3434]; norm_num
  ext i j
  rw [coxeterGenMat, minkowskiReflection, hq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [coxeterRoot3434, eta41, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num

private lemma coxeterGenMat_4 :
    coxeterGenMat 4 =
      !![3,                 2 * Real.sqrt 2, 0, 0, 0;
         -(2 * Real.sqrt 2), -3,             0, 0, 0;
         0,                  0,              1, 0, 0;
         0,                  0,              0, 1, 0;
         0,                  0,              0, 0, 1] := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hq : minkowskiInner41 (coxeterRoot3434 4) (coxeterRoot3434 4) = 1 := by
    rw [minkowskiInner41_eq]; simp [coxeterRoot3434]; nlinarith
  ext i j
  rw [coxeterGenMat, minkowskiReflection, hq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [coxeterRoot3434, eta41, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> nlinarith

/-- The five `{3, 4, 3, 4}` Coxeter reflection generators inside `O⁺(4, 1)`. -/
def coxeterGen (s : Fin 5) : OrthochronousLorentz41 :=
  ⟨coxeterGenMat s,
    by exact (minkowskiReflection_props (coxeterRoot3434_norm s)).1,
    by exact (minkowskiReflection_props (coxeterRoot3434_norm s)).2.2.2⟩

private lemma coxeter_braid_01 : (coxeterGen 0 * coxeterGen 1) ^ 3 = 1 := by
  apply orthochronous_ext
  change (coxeterGenMat 0 * coxeterGenMat 1) ^ 3 = 1
  rw [coxeterGenMat_0, coxeterGenMat_1, pow_succ, pow_succ, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]

private lemma coxeter_braid_12 : (coxeterGen 1 * coxeterGen 2) ^ 4 = 1 := by
  apply orthochronous_ext
  change (coxeterGenMat 1 * coxeterGenMat 2) ^ 4 = 1
  rw [coxeterGenMat_1, coxeterGenMat_2]
  have hsq : ∀ A : Matrix (Fin 5) (Fin 5) ℝ, A ^ 4 = (A * A) * (A * A) := fun A => by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
  rw [hsq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]

private lemma coxeter_braid_23 : (coxeterGen 2 * coxeterGen 3) ^ 3 = 1 := by
  apply orthochronous_ext
  change (coxeterGenMat 2 * coxeterGenMat 3) ^ 3 = 1
  rw [coxeterGenMat_2, coxeterGenMat_3, pow_succ, pow_succ, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

private lemma coxeter_braid_34 : (coxeterGen 3 * coxeterGen 4) ^ 4 = 1 := by
  apply orthochronous_ext
  change (coxeterGenMat 3 * coxeterGenMat 4) ^ 4 = 1
  rw [coxeterGenMat_3, coxeterGenMat_4]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq : ∀ A : Matrix (Fin 5) (Fin 5) ℝ, A ^ 4 = (A * A) * (A * A) := fun A => by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
  rw [hsq]
  set M := !![1, 0, 0, 0, 0;
              0, (1 : ℝ) / 2,  (1 : ℝ) / 2,  (1 : ℝ) / 2,  (1 : ℝ) / 2;
              0, (1 : ℝ) / 2,  (1 : ℝ) / 2, -((1 : ℝ) / 2), -((1 : ℝ) / 2);
              0, (1 : ℝ) / 2, -((1 : ℝ) / 2), (1 : ℝ) / 2, -((1 : ℝ) / 2);
              0, (1 : ℝ) / 2, -((1 : ℝ) / 2), -((1 : ℝ) / 2), (1 : ℝ) / 2] *
           !![3,                 2 * Real.sqrt 2, 0, 0, 0;
              -(2 * Real.sqrt 2), -3,             0, 0, 0;
              0,                  0,              1, 0, 0;
              0,                  0,              0, 1, 0;
              0,                  0,              0, 0, 1]
  have hM2 : M * M =
      !![5,                  3 * Real.sqrt 2,  Real.sqrt 2,  Real.sqrt 2,  Real.sqrt 2;
         -(3 * Real.sqrt 2), -4,              -1,           -1,           -1;
         -Real.sqrt 2,       -1,               0,           -1,           -1;
         -Real.sqrt 2,       -1,              -1,            0,           -1;
         -Real.sqrt 2,       -1,              -1,           -1,            0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_five] <;> nlinarith
  rw [hM2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> nlinarith

private lemma coxeter_nonadj_comm :
    coxeterGen 0 * coxeterGen 2 = coxeterGen 2 * coxeterGen 0 ∧
    coxeterGen 0 * coxeterGen 3 = coxeterGen 3 * coxeterGen 0 ∧
    coxeterGen 0 * coxeterGen 4 = coxeterGen 4 * coxeterGen 0 ∧
    coxeterGen 1 * coxeterGen 3 = coxeterGen 3 * coxeterGen 1 ∧
    coxeterGen 1 * coxeterGen 4 = coxeterGen 4 * coxeterGen 1 ∧
    coxeterGen 2 * coxeterGen 4 = coxeterGen 4 * coxeterGen 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply orthochronous_ext
    change coxeterGenMat _ * coxeterGenMat _ = coxeterGenMat _ * coxeterGenMat _
    simp only [coxeterGenMat_0, coxeterGenMat_1, coxeterGenMat_2, coxeterGenMat_3, coxeterGenMat_4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]

private lemma coxeterGenMat_mem_ZHalfSqrtTwo (s : Fin 5) (i j : Fin 5) :
    MemZHalfSqrtTwo (coxeterGenMat s i j) := by
  have h0 : MemZHalfSqrtTwo 0 := ⟨0, 0, 0, by simp⟩
  have h1 : MemZHalfSqrtTwo 1 := ⟨1, 0, 0, by simp⟩
  have hm1 : MemZHalfSqrtTwo (-1) := ⟨-1, 0, 0, by simp⟩
  have hh : MemZHalfSqrtTwo (2 : ℝ)⁻¹ := ⟨1, 0, 1, by norm_num⟩
  have hmh : MemZHalfSqrtTwo (-((2 : ℝ)⁻¹)) := ⟨-1, 0, 1, by norm_num⟩
  have h3 : MemZHalfSqrtTwo 3 := ⟨3, 0, 0, by simp⟩
  have hm3 : MemZHalfSqrtTwo (-3) := ⟨-3, 0, 0, by simp⟩
  have h2s : MemZHalfSqrtTwo (2 * Real.sqrt 2) := ⟨0, 2, 0, by simp⟩
  have hm2s : MemZHalfSqrtTwo (-(2 * Real.sqrt 2)) := ⟨0, -2, 0, by simp⟩
  fin_cases s
  · change MemZHalfSqrtTwo (coxeterGenMat 0 i j); rw [coxeterGenMat_0]
    fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · change MemZHalfSqrtTwo (coxeterGenMat 1 i j); rw [coxeterGenMat_1]
    fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · change MemZHalfSqrtTwo (coxeterGenMat 2 i j); rw [coxeterGenMat_2]
    fin_cases i <;> fin_cases j <;> simp [h0, h1, hm1]
  · change MemZHalfSqrtTwo (coxeterGenMat 3 i j); rw [coxeterGenMat_3]
    fin_cases i <;> fin_cases j <;> simp [h0, h1, hh, hmh]
  · change MemZHalfSqrtTwo (coxeterGenMat 4 i j); rw [coxeterGenMat_4]
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h3, hm3, h2s, hm2s]

/-- Exact reflection negating `x₁` constructed as a word in `⟨R₀, R₁, R₂, R₃⟩`. -/
def coxeterNegX1 : OrthochronousLorentz41 :=
  let n4 := coxeterGen 2
  let n3 := coxeterGen 1 * coxeterGen 2 * coxeterGen 1
  let n2 := coxeterGen 0 * n3 * coxeterGen 0
  let q := n2 * n3 * n4
  coxeterGen 3 * q * coxeterGen 3 * q * coxeterGen 3

/-- Pure `x₁`-axis hyperbolic Lorentz boost inside the `{3, 4, 3, 4}` Coxeter subgroup. -/
def coxeterUnitBoost : OrthochronousLorentz41 :=
  coxeterNegX1 * coxeterGen 4

private lemma coxeterNegX1_val :
    coxeterNegX1.val = Matrix.diagonal ![(1 : ℝ), -1, 1, 1, 1] := by
  have hn3 : (coxeterGen 1 * coxeterGen 2 * coxeterGen 1).val =
      Matrix.diagonal ![(1 : ℝ), 1, 1, -1, 1] := by
    change coxeterGenMat 1 * coxeterGenMat 2 * coxeterGenMat 1 = _
    rw [coxeterGenMat_1, coxeterGenMat_2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]
  have hn2 : (coxeterGen 0 * (coxeterGen 1 * coxeterGen 2 * coxeterGen 1) * coxeterGen 0).val =
      Matrix.diagonal ![(1 : ℝ), 1, -1, 1, 1] := by
    change coxeterGenMat 0 * (coxeterGen 1 * coxeterGen 2 * coxeterGen 1).val * coxeterGenMat 0 = _
    rw [hn3, coxeterGenMat_0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_five]
  have hq : ((coxeterGen 0 * (coxeterGen 1 * coxeterGen 2 * coxeterGen 1) * coxeterGen 0) *
      (coxeterGen 1 * coxeterGen 2 * coxeterGen 1) * coxeterGen 2).val =
      Matrix.diagonal ![(1 : ℝ), 1, -1, -1, -1] := by
    change (coxeterGen 0 * (coxeterGen 1 * coxeterGen 2 * coxeterGen 1) * coxeterGen 0).val *
      (coxeterGen 1 * coxeterGen 2 * coxeterGen 1).val * coxeterGenMat 2 = _
    rw [hn2, hn3, coxeterGenMat_2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]
  have hbody : coxeterNegX1.val =
      coxeterGenMat 3 * Matrix.diagonal ![(1 : ℝ), 1, -1, -1, -1] * coxeterGenMat 3 *
        Matrix.diagonal ![(1 : ℝ), 1, -1, -1, -1] * coxeterGenMat 3 := by
    change (coxeterGen 3).val * _ * (coxeterGen 3).val * _ * (coxeterGen 3).val = _
    rw [hq]
    rfl
  have hR3sq : coxeterGenMat 3 * coxeterGenMat 3 = 1 :=
    (minkowskiReflection_props (coxeterRoot3434_norm 3)).2.1
  set D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![(1 : ℝ), 1, -1, -1, -1]
  set P1 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![(1 : ℝ), -1, 1, 1, 1]
  have h1 : coxeterGenMat 3 * D * coxeterGenMat 3 =
      !![1, 0, 0, 0, 0;
         0, -((1 : ℝ) / 2),  (1 : ℝ) / 2,  (1 : ℝ) / 2,  (1 : ℝ) / 2;
         0,  (1 : ℝ) / 2, -((1 : ℝ) / 2),  (1 : ℝ) / 2,  (1 : ℝ) / 2;
         0,  (1 : ℝ) / 2,  (1 : ℝ) / 2, -((1 : ℝ) / 2),  (1 : ℝ) / 2;
         0,  (1 : ℝ) / 2,  (1 : ℝ) / 2,  (1 : ℝ) / 2, -((1 : ℝ) / 2)] := by
    rw [coxeterGenMat_3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [D, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_five]; try norm_num)
  have h2 : coxeterGenMat 3 * D * coxeterGenMat 3 * D = P1 * coxeterGenMat 3 := by
    rw [h1, coxeterGenMat_3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, P1, Matrix.mul_apply, Fin.sum_univ_five]
  rw [hbody, h2, Matrix.mul_assoc, hR3sq, Matrix.mul_one]

private lemma coxeterUnitBoost_eq_lorentzBoost :
    coxeterUnitBoost.val = lorentzBoost41 (2 * Real.log (1 + Real.sqrt 2)) := by
  have hpos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hexp : Real.exp (2 * Real.log (1 + Real.sqrt 2)) = 3 + 2 * Real.sqrt 2 := by
    rw [show 2 * Real.log (1 + Real.sqrt 2) = Real.log (1 + Real.sqrt 2) + Real.log (1 + Real.sqrt 2) by ring,
      Real.exp_add, Real.exp_log hpos]
    nlinarith
  have hexp_neg : Real.exp (-(2 * Real.log (1 + Real.sqrt 2))) = 3 - 2 * Real.sqrt 2 := by
    rw [Real.exp_neg, hexp]
    have hprod : (3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) = 1 := by nlinarith
    have hne : 3 + 2 * Real.sqrt 2 ≠ 0 := by positivity
    exact inv_eq_of_mul_eq_one_right hprod
  have hcosh : Real.cosh (2 * Real.log (1 + Real.sqrt 2)) = 3 := by
    rw [Real.cosh_eq, hexp, hexp_neg]; ring
  have hsinh : Real.sinh (2 * Real.log (1 + Real.sqrt 2)) = 2 * Real.sqrt 2 := by
    rw [Real.sinh_eq, hexp, hexp_neg]; ring
  change coxeterNegX1.val * coxeterGenMat 4 = _
  rw [coxeterNegX1_val, coxeterGenMat_4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzBoost41, hcosh, hsinh, Matrix.mul_apply, Fin.sum_univ_five]

private lemma lorentzBoost41_mul (η₁ η₂ : ℝ) :
    lorentzBoost41 η₁ * lorentzBoost41 η₂ = lorentzBoost41 (η₁ + η₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzBoost41, Matrix.mul_apply, Fin.sum_univ_five, Real.cosh_add, Real.sinh_add] <;> ring

private lemma lorentzBoost31_mul (η₁ η₂ : ℝ) :
    lorentzBoost31 η₁ * lorentzBoost31 η₂ = lorentzBoost31 (η₁ + η₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzBoost31, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_add, Real.sinh_add] <;> ring

private lemma lorentzBoost41_props (η : ℝ) :
    (lorentzBoost41 η)ᵀ * eta41 * lorentzBoost41 η = eta41 ∧
    (lorentzBoost41 η).det = 1 ∧
    0 < lorentzBoost41 η 0 0 := by
  have hcs : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentzBoost41, eta41, Matrix.mul_apply, Fin.sum_univ_five]
    · nlinarith
    · ring
    · ring
    · nlinarith
  · rw [show lorentzBoost41 η =
        Matrix.reindex (finSumFinEquiv (m := 2) (n := 3)) (finSumFinEquiv (m := 2) (n := 3))
          (Matrix.fromBlocks
            !![Real.cosh η, Real.sinh η; Real.sinh η, Real.cosh η] 0 0
            (1 : Matrix (Fin 3) (Fin 3) ℝ)) by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [lorentzBoost41, finSumFinEquiv, Fin.addCases]]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
      Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · simp [lorentzBoost41, Real.cosh_pos]

private lemma tanh_add_eq_einstein (η₁ η₂ : ℝ) :
    Real.tanh (η₁ + η₂) = einsteinVelAdd (Real.tanh η₁) (Real.tanh η₂) := by
  unfold einsteinVelAdd
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add, Real.cosh_add]
  have hc1 : Real.cosh η₁ ≠ 0 := (Real.cosh_pos η₁).ne'
  have hc2 : Real.cosh η₂ ≠ 0 := (Real.cosh_pos η₂).ne'
  have hden : Real.cosh η₁ * Real.cosh η₂ + Real.sinh η₁ * Real.sinh η₂ ≠ 0 := by
    rw [← Real.cosh_add]
    exact (Real.cosh_pos (η₁ + η₂)).ne'
  field_simp [hc1, hc2, hden]

private lemma lorentzBoostVel31_mul {v₁ v₂ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    |einsteinVelAdd v₁ v₂| < 1 ∧
    lorentzBoostVel31 v₁ * lorentzBoostVel31 v₂ = lorentzBoostVel31 (einsteinVelAdd v₁ v₂) := by
  have h1 : 0 < 1 - v₁ ^ 2 := by nlinarith [abs_lt.mp hv₁]
  have h2 : 0 < 1 - v₂ ^ 2 := by nlinarith [abs_lt.mp hv₂]
  have hden : 0 < 1 + v₁ * v₂ := by nlinarith [abs_lt.mp hv₁, abs_lt.mp hv₂]
  have h12_sq :
      1 - (einsteinVelAdd v₁ v₂) ^ 2 = (1 - v₁ ^ 2) * (1 - v₂ ^ 2) / (1 + v₁ * v₂) ^ 2 := by
    unfold einsteinVelAdd
    field_simp [hden.ne']
    ring
  have h12_pos : 0 < 1 - (einsteinVelAdd v₁ v₂) ^ 2 := by
    rw [h12_sq]
    positivity
  have hv12 : |einsteinVelAdd v₁ v₂| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (einsteinVelAdd v₁ v₂ - 1),
      sq_nonneg (einsteinVelAdd v₁ v₂ + 1)]
  have hsqrt12 :
      Real.sqrt (1 - (einsteinVelAdd v₁ v₂) ^ 2) =
        Real.sqrt (1 - v₁ ^ 2) * Real.sqrt (1 - v₂ ^ 2) / (1 + v₁ * v₂) := by
    rw [h12_sq, Real.sqrt_div (by positivity), Real.sqrt_mul h1.le, Real.sqrt_sq hden.le]
  have hs1 : Real.sqrt (1 - v₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : Real.sqrt (1 - v₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  refine ⟨hv12, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzBoostVel31, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [hsqrt12]; field_simp [hs1, hs2, hden.ne']
  · rw [hsqrt12, einsteinVelAdd]; field_simp [hs1, hs2, hden.ne']; ring
  · rw [hsqrt12, einsteinVelAdd]; field_simp [hs1, hs2, hden.ne']
  · rw [hsqrt12]; field_simp [hs1, hs2, hden.ne']; ring

/-- **Headline Theorem 2 (`O⁺(4, 1)` `{3, 4, 3, 4}` Hyperbolic Coxeter Group & `3+1D` Lorentz Boost Law):**
1. General Minkowski Householder reflection theorem: every spacelike vector `v` (`⟨v, v⟩_η > 0`)
   yields `T_v ∈ O⁺(4, 1)` with `T_vᵀ η_{4,1} T_v = η_{4,1}`, `T_v² = 1`, `det T_v = -1`,
   `T_v 0 0 > 0`, and future hyperboloid preservation `T_v(ℍ⁴) ⊆ ℍ⁴`;
2. The five `{3, 4, 3, 4}` Coxeter reflection generators live in `O⁺(4, 1)` (with entries in
   `ℤ[1/2, √2]`) and obey the exact `[3, 4, 3, 4]` Coxeter defining relations
   `(R_0 R_1)^3 = (R_1 R_2)^4 = (R_2 R_3)^3 = (R_3 R_4)^4 = 1` plus all six
   non-adjacent commutations;
3. The explicit Coxeter word `coxeterUnitBoost = P_1 R_4 ∈ ⟨R_0, R_1, R_2, R_3, R_4⟩` equals the
   pure proper orthochronous `ℤ[√2]` Lorentz boost `lorentzBoost41 (2 log(1 + √2))` (`cosh = 3`,
   `sinh = 2√2`), which has infinite order inside the Coxeter subgroup;
4. Exact continuous `4+1D` and `3+1D` Lorentz boost group laws `B(η₁) B(η₂) = B(η₁ + η₂)`, exact
   hyperbolic tangent addition `tanh(η₁ + η₂) = (tanh η₁ + tanh η₂) / (1 + tanh η₁ tanh η₂)`, and
   exact relativistic velocity-parameterized composition `B_v(v₁) B_v(v₂) = B_v(v₁ ⊕ v₂)`. -/
theorem thm_o41_hyperbolic_coxeter_lorentz_form_invariance :
    (∀ v : Fin 5 → ℝ, 0 < minkowskiInner41 v v →
      (minkowskiReflection v)ᵀ * eta41 * minkowskiReflection v = eta41 ∧
      minkowskiReflection v * minkowskiReflection v = 1 ∧
      (minkowskiReflection v).det = -1 ∧
      0 < (minkowskiReflection v) 0 0 ∧
      ∀ x : Fin 5 → ℝ, IsFutureUnitTimelike x →
        IsFutureUnitTimelike ((minkowskiReflection v).mulVec x)) ∧
    (∀ s : Fin 5,
      (coxeterGenMat s)ᵀ * eta41 * coxeterGenMat s = eta41 ∧
      coxeterGenMat s * coxeterGenMat s = 1 ∧
      (coxeterGenMat s).det = -1 ∧
      0 < coxeterGenMat s 0 0 ∧
      ∀ i j : Fin 5, MemZHalfSqrtTwo (coxeterGenMat s i j)) ∧
    ((coxeterGen 0 * coxeterGen 1) ^ 3 = 1 ∧
     (coxeterGen 1 * coxeterGen 2) ^ 4 = 1 ∧
     (coxeterGen 2 * coxeterGen 3) ^ 3 = 1 ∧
     (coxeterGen 3 * coxeterGen 4) ^ 4 = 1 ∧
     coxeterGen 0 * coxeterGen 2 = coxeterGen 2 * coxeterGen 0 ∧
     coxeterGen 0 * coxeterGen 3 = coxeterGen 3 * coxeterGen 0 ∧
     coxeterGen 0 * coxeterGen 4 = coxeterGen 4 * coxeterGen 0 ∧
     coxeterGen 1 * coxeterGen 3 = coxeterGen 3 * coxeterGen 1 ∧
     coxeterGen 1 * coxeterGen 4 = coxeterGen 4 * coxeterGen 1 ∧
     coxeterGen 2 * coxeterGen 4 = coxeterGen 4 * coxeterGen 2) ∧
    (coxeterUnitBoost ∈ Subgroup.closure (Set.range coxeterGen) ∧
     coxeterUnitBoost.val = lorentzBoost41 (2 * Real.log (1 + Real.sqrt 2)) ∧
     (∀ i j : Fin 5, MemZSqrtTwo (coxeterUnitBoost.val i j)) ∧
     (∀ n : ℕ, 1 ≤ n → coxeterUnitBoost ^ n ≠ 1)) ∧
    (∀ η : ℝ,
      (lorentzBoost41 η)ᵀ * eta41 * lorentzBoost41 η = eta41 ∧
      (lorentzBoost41 η).det = 1 ∧
      0 < lorentzBoost41 η 0 0) ∧
    (∀ η₁ η₂ : ℝ,
      lorentzBoost41 η₁ * lorentzBoost41 η₂ = lorentzBoost41 (η₁ + η₂) ∧
      lorentzBoost31 η₁ * lorentzBoost31 η₂ = lorentzBoost31 (η₁ + η₂) ∧
      Real.tanh (η₁ + η₂) = einsteinVelAdd (Real.tanh η₁) (Real.tanh η₂)) ∧
    (∀ v₁ v₂ : ℝ, |v₁| < 1 → |v₂| < 1 →
      |einsteinVelAdd v₁ v₂| < 1 ∧
      lorentzBoostVel31 v₁ * lorentzBoostVel31 v₂ = lorentzBoostVel31 (einsteinVelAdd v₁ v₂)) := by
  refine ⟨?_, ?_, ⟨coxeter_braid_01, coxeter_braid_12, coxeter_braid_23, coxeter_braid_34,
    coxeter_nonadj_comm.1, coxeter_nonadj_comm.2.1, coxeter_nonadj_comm.2.2.1,
    coxeter_nonadj_comm.2.2.2.1, coxeter_nonadj_comm.2.2.2.2.1, coxeter_nonadj_comm.2.2.2.2.2⟩,
    ?_, fun η => lorentzBoost41_props η, fun η₁ η₂ => ⟨lorentzBoost41_mul η₁ η₂,
      lorentzBoost31_mul η₁ η₂, tanh_add_eq_einstein η₁ η₂⟩,
    fun v₁ v₂ hv₁ hv₂ => lorentzBoostVel31_mul hv₁ hv₂⟩
  · intro v hv
    obtain ⟨hL, hI, hD, h0⟩ := minkowskiReflection_props hv
    exact ⟨hL, hI, hD, h0, fun x hx => lorentz_preserves_future hL h0 hx⟩
  · intro s
    obtain ⟨hL, hI, hD, h0⟩ := minkowskiReflection_props (coxeterRoot3434_norm s)
    exact ⟨hL, hI, hD, h0, coxeterGenMat_mem_ZHalfSqrtTwo s⟩
  · have hmem_gen : ∀ s : Fin 5, coxeterGen s ∈ Subgroup.closure (Set.range coxeterGen) :=
      fun s => Subgroup.subset_closure ⟨s, rfl⟩
    have hmem_boost : coxeterUnitBoost ∈ Subgroup.closure (Set.range coxeterGen) := by
      unfold coxeterUnitBoost coxeterNegX1
      repeat first | apply Subgroup.mul_mem | exact hmem_gen _
    have hmem_Z2 : ∀ i j : Fin 5, MemZSqrtTwo (coxeterUnitBoost.val i j) := by
      have hval : coxeterUnitBoost.val =
          !![3,               2 * Real.sqrt 2, 0, 0, 0;
             2 * Real.sqrt 2, 3,               0, 0, 0;
             0,               0,               1, 0, 0;
             0,               0,               0, 1, 0;
             0,               0,               0, 0, 1] := by
        change coxeterNegX1.val * coxeterGenMat 4 = _
        rw [coxeterNegX1_val, coxeterGenMat_4]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]
      rw [hval]
      have h0 : MemZSqrtTwo 0 := ⟨0, 0, by simp⟩
      have h1 : MemZSqrtTwo 1 := ⟨1, 0, by simp⟩
      have h3 : MemZSqrtTwo 3 := ⟨3, 0, by simp⟩
      have h2s : MemZSqrtTwo (2 * Real.sqrt 2) := ⟨0, 2, by simp⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1, h3, h2s]
    have hinf : ∀ n : ℕ, 1 ≤ n → coxeterUnitBoost ^ n ≠ 1 := by
      intro n hn heq
      have hpow : ∀ k : ℕ, (coxeterUnitBoost ^ k).val =
          lorentzBoost41 ((k : ℝ) * (2 * Real.log (1 + Real.sqrt 2))) := by
        intro k
        induction k with
        | zero =>
          change (1 : Matrix (Fin 5) (Fin 5) ℝ) = _
          ext i j
          fin_cases i <;> fin_cases j <;> simp [lorentzBoost41]
        | succ m ih =>
          rw [pow_succ]
          change (coxeterUnitBoost ^ m).val * coxeterUnitBoost.val = _
          rw [ih, coxeterUnitBoost_eq_lorentzBoost, lorentzBoost41_mul]
          congr 1
          push_cast
          ring
      have h00 : Real.cosh ((n : ℝ) * (2 * Real.log (1 + Real.sqrt 2))) = 1 := by
        have hv : (coxeterUnitBoost ^ n).val = (1 : Matrix (Fin 5) (Fin 5) ℝ) :=
          congrArg OrthochronousLorentz41.val heq
        rw [hpow n] at hv
        have h := congrFun (congrFun hv 0) 0
        simpa [lorentzBoost41] using h
      have hlog_pos : 0 < 2 * Real.log (1 + Real.sqrt 2) := by
        have hgt : (1 : ℝ) < 1 + Real.sqrt 2 := by
          linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
        have := Real.log_pos hgt
        linarith
      have harg_pos : 0 < (n : ℝ) * (2 * Real.log (1 + Real.sqrt 2)) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hexp_gt : 1 < Real.exp ((n : ℝ) * (2 * Real.log (1 + Real.sqrt 2))) :=
        Real.one_lt_exp_iff.mpr harg_pos
      have hcosh_gt : 1 < Real.cosh ((n : ℝ) * (2 * Real.log (1 + Real.sqrt 2))) := by
        rw [Real.cosh_eq, Real.exp_neg]
        set E := Real.exp ((n : ℝ) * (2 * Real.log (1 + Real.sqrt 2)))
        have hEpos : 0 < E := Real.exp_pos _
        have hsq : 0 < (E - 1) ^ 2 := sq_pos_of_pos (by linarith)
        have h1 : 2 < E + E⁻¹ := by
          field_simp [hEpos.ne']
          nlinarith
        linarith
      linarith
    exact ⟨hmem_boost, coxeterUnitBoost_eq_lorentzBoost, hmem_Z2, hinf⟩

/-! ## Section 3: Unrestricted `g`-Generation Connes Order-One Rigidity & Hypercharge Lock -/

/-- Matrix commutator `[A, B] = A B - B A`. -/
def matComm {α : Type*} [Fintype α] [DecidableEq α] (A B : Matrix α α ℂ) : Matrix α α ℂ :=
  A * B - B * A

/-- KO-dimension 6 particle/antiparticle opposite action `b° = J b* J⁻¹` on `Bool × I`. -/
def oppAction {I : Type*} (B : Matrix (Bool × I) (Bool × I) ℂ) : Matrix (Bool × I) (Bool × I) ℂ :=
  Matrix.of fun i j => B (!j.1, j.2) (!i.1, i.2)

/-- Particle/charge-conjugate representation `π_Maj(A) = diag(A, Aᵀ)` on `H_{ν_R} ⊕ H_{ν̄_R}`. -/
def piMajorana {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) : Matrix (Bool × Fin g) (Bool × Fin g) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | false, false => A i.2 j.2
    | true,  true  => A j.2 i.2
    | _,     _     => 0

/-- Off-diagonal Majorana Dirac operator `D_R(M) = block(0, M; Mᴴ, 0)` on `H_{ν_R} ⊕ H_{ν̄_R}`. -/
def diracMajorana {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) : Matrix (Bool × Fin g) (Bool × Fin g) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | false, true  => M i.2 j.2
    | true,  false => star (M j.2 i.2)
    | _,     _     => 0

/-- Undirected support-graph connectivity of a `g × g` generation-mixing matrix `Y`. -/
def HasConnectedSupport {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∀ i j : Fin g, Relation.ReflTransGen (fun u v : Fin g => Y u v ≠ 0 ∨ Y v u ≠ 0) i j

/-- Explicit symmetric invertible Majorana matrix `M = diag(1, 2, ..., g)` with distinct singular values. -/
def witnessMajorana (g : ℕ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.diagonal fun i : Fin g => ((i.val + 1 : ℕ) : ℂ)

/-- Explicit tridiagonal nearest-neighbor mixing matrix coupling all `g` generations irreducibly. -/
def witnessConnectedMixing (g : ℕ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

private lemma oppAction_piMajorana {g : ℕ} (B : Matrix (Fin g) (Fin g) ℂ) :
    oppAction (piMajorana B) = piMajorana B := by
  ext ⟨p, i⟩ ⟨q, j⟩
  cases p <;> cases q <;> simp [oppAction, piMajorana]

private lemma trace_conjTranspose_mul_eq_zero_iff {g : ℕ} (X : Matrix (Fin g) (Fin g) ℂ) :
    Matrix.trace (Xᴴ * X) = 0 ↔ X = 0 := by
  constructor
  · intro htr
    have hre : (Matrix.trace (Xᴴ * X)).re = 0 := by rw [htr]; simp
    have hsum : (Matrix.trace (Xᴴ * X)).re = ∑ i : Fin g, ∑ j : Fin g, ‖X j i‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        neg_mul, sub_neg_eq_add]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hsum] at hre
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin g)), ∑ j : Fin g, ‖X j i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg _).mp hre
    ext j i
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (‖X k i‖)).mp
      (hzero i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)
  · intro h; rw [h, Matrix.mul_zero, Matrix.trace_zero]

private lemma orderOne_majorana_block {g : ℕ} (M A B : Matrix (Fin g) (Fin g) ℂ) :
    matComm (matComm (diracMajorana M) (piMajorana A)) (oppAction (piMajorana B)) = 0 →
    (M * Aᵀ - A * M) * Bᵀ = B * (M * Aᵀ - A * M) := by
  intro h
  ext i j
  set C : Matrix (Bool × Fin g) (Bool × Fin g) ℂ := matComm (diracMajorana M) (piMajorana A)
  have hij :
      (C * oppAction (piMajorana B)) (false, i) (true, j) -
      (oppAction (piMajorana B) * C) (false, i) (true, j) = 0 := by
    have h0 := congrFun (congrFun h (false, i)) (true, j)
    simpa [matComm, C] using h0
  have hcomm : ∀ r s : Fin g, C (false, r) (true, s) = (M * Aᵀ - A * M) r s := by
    intro r s
    simp [C, matComm, Matrix.mul_apply, Fintype.sum_prod_type, diracMajorana, piMajorana]
  have h1 :
      (C * oppAction (piMajorana B)) (false, i) (true, j) =
        ((M * Aᵀ - A * M) * Bᵀ) i j := by
    rw [oppAction_piMajorana]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, piMajorana,
      Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcomm i k]
  have h2 :
      (oppAction (piMajorana B) * C) (false, i) (true, j) =
        (B * (M * Aᵀ - A * M)) i j := by
    rw [oppAction_piMajorana]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, piMajorana,
      Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcomm k j]
  rw [h1, h2] at hij
  exact sub_eq_zero.mp hij

private lemma majorana_intertwine_of_selfAdjoint_or_skew {g : ℕ}
    {M A : Matrix (Fin g) (Fin g) ℂ} (hsign : Aᴴ = A ∨ Aᴴ = -A)
    (hord : (M * Aᵀ - A * M) * Aᵀ = A * (M * Aᵀ - A * M)) :
    A * M = M * Aᵀ := by
  set X : Matrix (Fin g) (Fin g) ℂ := M * Aᵀ - A * M
  have hX_comm : Aᵀ * Xᴴ = Xᴴ * A := by
    have hconj := congrArg Matrix.conjTranspose hord
    simp only [Matrix.conjTranspose_mul] at hconj
    have hAT_conj : (Aᵀ)ᴴ = (Aᴴ)ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hAT_conj] at hconj
    rcases hsign with hH | hS
    · rw [hH] at hconj; exact hconj
    · rw [hS, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg] at hconj
      exact neg_inj.mp hconj
  have htr : Matrix.trace (Xᴴ * X) = 0 := by
    calc
      Matrix.trace (Xᴴ * X) = Matrix.trace (Xᴴ * (M * Aᵀ - A * M)) := rfl
      _ = Matrix.trace (Xᴴ * M * Aᵀ) - Matrix.trace (Xᴴ * A * M) := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Matrix.trace (Aᵀ * (Xᴴ * M)) - Matrix.trace (Xᴴ * A * M) := by
        rw [Matrix.trace_mul_comm (Xᴴ * M) Aᵀ]
      _ = Matrix.trace ((Aᵀ * Xᴴ - Xᴴ * A) * M) := by
        rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 0 := by rw [hX_comm, sub_self, Matrix.zero_mul, Matrix.trace_zero]
  have hX0 : X = 0 := (trace_conjTranspose_mul_eq_zero_iff X).mp htr
  exact (sub_eq_zero.mp hX0).symm

private lemma majorana_unrestricted_commutant {g : ℕ}
    (𝒜 : StarSubalgebra ℝ (Matrix (Fin g) (Fin g) ℂ))
    (M : Matrix (Fin g) (Fin g) ℂ)
    (hord : ∀ A B : Matrix (Fin g) (Fin g) ℂ, A ∈ 𝒜 → B ∈ 𝒜 →
      matComm (matComm (diracMajorana M) (piMajorana A)) (oppAction (piMajorana B)) = 0) :
    ∀ A : Matrix (Fin g) (Fin g) ℂ, A ∈ 𝒜 →
      A * M = M * Aᵀ ∧ A * (M * Mᴴ) = (M * Mᴴ) * A := by
  have hinter : ∀ A : Matrix (Fin g) (Fin g) ℂ, A ∈ 𝒜 → A * M = M * Aᵀ := by
    intro A hA
    have hAs : Aᴴ ∈ 𝒜 := star_mem hA
    let Aplus : Matrix (Fin g) (Fin g) ℂ := ((1 / 2 : ℝ) • (A + Aᴴ))
    let Aminus : Matrix (Fin g) (Fin g) ℂ := ((1 / 2 : ℝ) • (A - Aᴴ))
    have hAp_mem : Aplus ∈ 𝒜 := 𝒜.smul_mem (𝒜.add_mem hA hAs) _
    have hAm_mem : Aminus ∈ 𝒜 := 𝒜.smul_mem (𝒜.sub_mem hA hAs) _
    have hAp_H : Aplusᴴ = Aplus := by
      ext i j
      simp [Aplus, Matrix.conjTranspose_apply, Complex.real_smul]
      ring
    have hAm_S : Aminusᴴ = -Aminus := by
      ext i j
      simp [Aminus, Matrix.conjTranspose_apply, Complex.real_smul]
      ring
    have hp := majorana_intertwine_of_selfAdjoint_or_skew (Or.inl hAp_H)
      (orderOne_majorana_block M Aplus Aplus (hord Aplus Aplus hAp_mem hAp_mem))
    have hm := majorana_intertwine_of_selfAdjoint_or_skew (Or.inr hAm_S)
      (orderOne_majorana_block M Aminus Aminus (hord Aminus Aminus hAm_mem hAm_mem))
    have hdecomp : A = Aplus + Aminus := by
      ext i j
      simp [Aplus, Aminus, Complex.real_smul]
      ring
    rw [hdecomp, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, hp, hm]
  intro A hA
  have h1 := hinter A hA
  have h2 := hinter Aᴴ (star_mem hA)
  have h2conj : Mᴴ * A = Aᵀ * Mᴴ := by
    have hc := congrArg Matrix.conjTranspose h2
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hc
    have hAT : ((Aᴴ)ᵀ)ᴴ = Aᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hAT] at hc
    exact hc
  refine ⟨h1, ?_⟩
  calc
    A * (M * Mᴴ) = (A * M) * Mᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (M * Aᵀ) * Mᴴ := by rw [h1]
    _ = M * (Aᵀ * Mᴴ) := Matrix.mul_assoc _ _ _
    _ = M * (Mᴴ * A) := by rw [h2conj]
    _ = (M * Mᴴ) * A := (Matrix.mul_assoc _ _ _).symm

private lemma diag_of_comm_distinct_diag {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ}
    {σ : Fin g → ℂ} (hinj : Function.Injective σ)
    (hcomm : A * Matrix.diagonal σ = Matrix.diagonal σ * A) :
    ∀ i j : Fin g, i ≠ j → A i j = 0 := by
  intro i j hij
  have h := congrFun (congrFun hcomm i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hsub : A i j * (σ j - σ i) = 0 := by linear_combination h
  have hne : σ j - σ i ≠ 0 := sub_ne_zero.mpr (fun heq => hij (hinj heq).symm)
  exact (mul_eq_zero.mp hsub).resolve_right hne

private lemma scalar_of_diag_comm_connected {g : ℕ} (hg : 1 ≤ g)
    {A Y : Matrix (Fin g) (Fin g) ℂ}
    (hdiag : ∀ i j : Fin g, i ≠ j → A i j = 0)
    (hcomm : A * Y = Y * A)
    (hconn : HasConnectedSupport Y) :
    ∃ lam : ℂ, A = lam • (1 : Matrix (Fin g) (Fin g) ℂ) := by
  have hstep : ∀ u v : Fin g, (Y u v ≠ 0 ∨ Y v u ≠ 0) → A u u = A v v := by
    intro u v huv
    have hmul_uv : ∀ a b : Fin g, (A * Y) a b = A a a * Y a b := by
      intro a b
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · intro k _ hka; rw [hdiag a k (Ne.symm hka), zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hmul_vu : ∀ a b : Fin g, (Y * A) a b = Y a b * A b b := by
      intro a b
      rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · intro k _ hkb; rw [hdiag k b hkb, mul_zero]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rcases huv with h1 | h2
    · have hc := congrFun (congrFun hcomm u) v
      rw [hmul_uv, hmul_vu] at hc
      have : (A u u - A v v) * Y u v = 0 := by linear_combination hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h1)
    · have hc := congrFun (congrFun hcomm v) u
      rw [hmul_uv, hmul_vu] at hc
      have : (A v v - A u u) * Y v u = 0 := by linear_combination hc
      exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h2)).symm
  let i0 : Fin g := ⟨0, by omega⟩
  refine ⟨A i0 i0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hreach := hconn i0 i
    induction hreach with
    | refl => rfl
    | @tail u v _ hxy ih => exact (hstep u v hxy).symm.trans ih
  · simp [hdiag i j hij, Matrix.one_apply_ne hij]

/-- Index type `Bool × Fin g × Fin 4 × Fin 4` for the `32g`-dimensional `g`-generation
    fermion Hilbert space `H_F(g)`. -/
abbrev HFIdx (g : ℕ) := Bool × Fin g × Fin 4 × Fin 4

/-- Quaternion element `q = a + b j ∈ ℍ` in `2 × 2` complex representation. -/
structure QuatElem where
  a : ℂ
  b : ℂ

/-- `2 × 2` complex representation of a quaternion `q ∈ ℍ`. -/
def QuatElem.toMat (q : QuatElem) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => q.a
    | 0, 1 => q.b
    | 1, 0 => -(star q.b)
    | _, _ => star q.a

/-- Single-generation Pati-Salam element `(q_R, q_L, m_4) ∈ ℍ_R ⊕ ℍ_L ⊕ M_4(ℂ)`. -/
structure PatiSalamElem where
  qR : QuatElem
  qL : QuatElem
  m4 : Matrix (Fin 4) (Fin 4) ℂ

/-- Exact Standard Model subalgebra predicate `A_SM = ℂ ⊕ ℍ_L ⊕ M_3(ℂ)` inside `A_PS`. -/
def IsStandardModelElem (a : PatiSalamElem) : Prop :=
  a.qR.b = 0 ∧
  a.m4 0 0 = a.qR.a ∧
  (∀ c : Fin 3, a.m4 c.succ 0 = 0 ∧ a.m4 0 c.succ = 0)

/-- Electroweak `4 × 4` block `diag(q_R, q_L)` on `(ν_R, e_R, ν_L, e_L)`. -/
def ewBlock (qR qL : QuatElem) (w1 w2 : Fin 4) : ℂ :=
  if h1 : w1.val < 2 then
    if h2 : w2.val < 2 then qR.toMat ⟨w1.val, h1⟩ ⟨w2.val, h2⟩ else 0
  else
    if h2 : w2.val < 2 then 0 else qL.toMat ⟨w1.val - 2, by omega⟩ ⟨w2.val - 2, by omega⟩

/-- Non-replicated `g`-generation Pati-Salam representation on `H_F(g)`. -/
def piPSGen {g : ℕ} (a : Fin g → PatiSalamElem) : Matrix (HFIdx g) (HFIdx g) ℂ :=
  Matrix.of fun i j =>
    if i.2.1 = j.2.1 then
      match i.1, j.1 with
      | false, false =>
          if i.2.2.2 = j.2.2.2 then ewBlock (a i.2.1).qR (a i.2.1).qL i.2.2.1 j.2.2.1 else 0
      | true, true =>
          if i.2.2.1 = j.2.2.1 then (a i.2.1).m4 i.2.2.2 j.2.2.2 else 0
      | _, _ => 0
    else 0

/-- `g`-generation diagonal Majorana Dirac operator `D_Maj(m)` on `H_F(g)` (`ν_R ↔ ν̄_R`). -/
def diracMajGen {g : ℕ} (m : Fin g → ℂ) : Matrix (HFIdx g) (HFIdx g) ℂ :=
  Matrix.of fun i j =>
    if i.2.1 = j.2.1 ∧ i.2.2.1 = 0 ∧ i.2.2.2 = 0 ∧ j.2.2.1 = 0 ∧ j.2.2.2 = 0 then
      match i.1, j.1 with
      | false, true  => m i.2.1
      | true,  false => star (m i.2.1)
      | _,     _     => 0
    else 0

/-- Single-generation Lie-algebra element `(i θ, X_L, i φ I_3 + X_3) ∈ u(1) ⊕ su(2) ⊕ u(3)`
    embedded into `A_SM ⊂ A_PS` with `X_L ∈ su(2)` and `X_3 ∈ su(3)`. -/
def smLieElem (θ φ : ℝ) (xL : QuatElem) (x3 : Matrix (Fin 3) (Fin 3) ℂ) : PatiSalamElem :=
  { qR := ⟨(θ : ℂ) * Complex.I, 0⟩
    qL := xL
    m4 := Matrix.of fun i j =>
      if i.val = 0 then
        if j.val = 0 then (θ : ℂ) * Complex.I else 0
      else if j.val = 0 then
        0
      else
        (if i = j then (φ : ℂ) * Complex.I else 0) +
          x3 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ }

private lemma piPSGen_orderOne_iff_SM {g : ℕ} (m : Fin g → ℂ) (hm : ∀ α, m α ≠ 0)
    (a : Fin g → PatiSalamElem) :
    matComm (matComm (diracMajGen m) (piPSGen a)) (oppAction (piPSGen a)) = 0 ↔
    ∀ α : Fin g, IsStandardModelElem (a α) := by
  have hcomm_apply :
      ∀ (x : Fin g → PatiSalamElem) (p q : Bool) (α β : Fin g) (w1 c1 w2 c2 : Fin 4),
        matComm (diracMajGen m) (piPSGen x) (p, α, w1, c1) (q, β, w2, c2) =
          if α = β then
            match p, q with
            | false, true =>
                (if w1 = 0 ∧ c1 = 0 ∧ w2 = 0 then m α * (x α).m4 0 c2 else 0) -
                (if w2 = 0 ∧ c2 = 0 ∧ c1 = 0 then ewBlock (x α).qR (x α).qL w1 0 * m α else 0)
            | true, false =>
                (if w1 = 0 ∧ c1 = 0 ∧ c2 = 0 then star (m α) * ewBlock (x α).qR (x α).qL 0 w2 else 0) -
                (if w2 = 0 ∧ c2 = 0 ∧ w1 = 0 then (x α).m4 c1 0 * star (m α) else 0)
            | _, _ => 0
          else 0 := by
    intro x p q α β w1 c1 w2 c2
    simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases p <;> cases q
    · simp [diracMajGen, piPSGen]
    · have hleft :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            diracMajGen m (false, α, w1, c1) (true, k, wk, ck) *
              piPSGen x (true, k, wk, ck) (true, β, w2, c2)) =
          if α = β ∧ w1 = 0 ∧ c1 = 0 ∧ w2 = 0 then m α * (x α).m4 0 c2 else 0 := by
        by_cases hcond : α = β ∧ w1 = 0 ∧ c1 = 0 ∧ w2 = 0
        · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
          rw [Finset.sum_eq_single α]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · rw [Finset.sum_eq_single (0 : Fin 4)]
              · simp [diracMajGen, piPSGen]
              · intro ck _ hck; simp [diracMajGen, hck]
              · intro h; exact absurd (Finset.mem_univ 0) h
            · intro wk _ hwk
              refine Finset.sum_eq_zero fun ck _ => ?_
              simp [diracMajGen, hwk]
            · intro h; exact absurd (Finset.mem_univ 0) h
          · intro k _ hk; simp [diracMajGen, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ α) h
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun wk _ =>
            Finset.sum_eq_zero fun ck _ => ?_
          by_cases h1 : α = k ∧ w1 = 0 ∧ c1 = 0 ∧ wk = 0 ∧ ck = 0
          · rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
            by_cases hαβ : α = β
            · subst hαβ
              have hw2 : (0 : Fin 4) ≠ w2 := fun hw => hcond ⟨rfl, rfl, rfl, hw.symm⟩
              simp [piPSGen, hw2]
            · simp [piPSGen, hαβ]
          · simp [diracMajGen, h1]
      have hright :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            piPSGen x (false, α, w1, c1) (false, k, wk, ck) *
              diracMajGen m (false, k, wk, ck) (true, β, w2, c2)) =
          if α = β ∧ w2 = 0 ∧ c2 = 0 ∧ c1 = 0 then ewBlock (x α).qR (x α).qL w1 0 * m α else 0 := by
        by_cases hcond : α = β ∧ w2 = 0 ∧ c2 = 0 ∧ c1 = 0
        · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
          rw [Finset.sum_eq_single α]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · rw [Finset.sum_eq_single (0 : Fin 4)]
              · simp [diracMajGen, piPSGen]
              · intro ck _ hck; simp [diracMajGen, hck]
              · intro h; exact absurd (Finset.mem_univ 0) h
            · intro wk _ hwk; simp [diracMajGen, hwk]
            · intro h; exact absurd (Finset.mem_univ 0) h
          · intro k _ hk; simp [diracMajGen, hk]
          · intro h; exact absurd (Finset.mem_univ α) h
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun wk _ =>
            Finset.sum_eq_zero fun ck _ => ?_
          by_cases h1 : k = β ∧ wk = 0 ∧ ck = 0 ∧ w2 = 0 ∧ c2 = 0
          · rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
            by_cases hαk : α = k
            · subst hαk
              have hc1 : c1 ≠ 0 := fun hc => hcond ⟨rfl, rfl, rfl, hc⟩
              simp [piPSGen, hc1]
            · simp [piPSGen, hαk]
          · simp [diracMajGen, h1]
      have hzero1 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            diracMajGen m (false, α, w1, c1) (false, k, wk, ck) *
              piPSGen x (false, k, wk, ck) (true, β, w2, c2)) = 0 := by
        simp [diracMajGen]
      have hzero2 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            piPSGen x (false, α, w1, c1) (true, k, wk, ck) *
              diracMajGen m (true, k, wk, ck) (true, β, w2, c2)) = 0 := by
        simp [diracMajGen]
      rw [hzero1, hzero2, hleft, hright]
      by_cases hαβ : α = β <;> simp [hαβ]
    · have hleft :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            diracMajGen m (true, α, w1, c1) (false, k, wk, ck) *
              piPSGen x (false, k, wk, ck) (false, β, w2, c2)) =
          if α = β ∧ w1 = 0 ∧ c1 = 0 ∧ c2 = 0 then star (m α) * ewBlock (x α).qR (x α).qL 0 w2 else 0 := by
        by_cases hcond : α = β ∧ w1 = 0 ∧ c1 = 0 ∧ c2 = 0
        · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
          rw [Finset.sum_eq_single α]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · rw [Finset.sum_eq_single (0 : Fin 4)]
              · simp [diracMajGen, piPSGen]
              · intro ck _ hck; simp [diracMajGen, hck]
              · intro h; exact absurd (Finset.mem_univ 0) h
            · intro wk _ hwk
              refine Finset.sum_eq_zero fun ck _ => ?_
              simp [diracMajGen, hwk]
            · intro h; exact absurd (Finset.mem_univ 0) h
          · intro k _ hk; simp [diracMajGen, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ α) h
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun wk _ =>
            Finset.sum_eq_zero fun ck _ => ?_
          by_cases h1 : α = k ∧ w1 = 0 ∧ c1 = 0 ∧ wk = 0 ∧ ck = 0
          · rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
            by_cases hαβ : α = β
            · subst hαβ
              have hc2 : (0 : Fin 4) ≠ c2 := fun hc => hcond ⟨rfl, rfl, rfl, hc.symm⟩
              simp [piPSGen, hc2]
            · simp [piPSGen, hαβ]
          · simp [diracMajGen, h1]
      have hright :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            piPSGen x (true, α, w1, c1) (true, k, wk, ck) *
              diracMajGen m (true, k, wk, ck) (false, β, w2, c2)) =
          if α = β ∧ w2 = 0 ∧ c2 = 0 ∧ w1 = 0 then (x α).m4 c1 0 * star (m α) else 0 := by
        by_cases hcond : α = β ∧ w2 = 0 ∧ c2 = 0 ∧ w1 = 0
        · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
          rw [Finset.sum_eq_single α]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · rw [Finset.sum_eq_single (0 : Fin 4)]
              · simp [diracMajGen, piPSGen]
              · intro ck _ hck; simp [diracMajGen, hck]
              · intro h; exact absurd (Finset.mem_univ 0) h
            · intro wk _ hwk; simp [diracMajGen, hwk]
            · intro h; exact absurd (Finset.mem_univ 0) h
          · intro k _ hk; simp [diracMajGen, hk]
          · intro h; exact absurd (Finset.mem_univ α) h
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun wk _ =>
            Finset.sum_eq_zero fun ck _ => ?_
          by_cases h1 : k = β ∧ wk = 0 ∧ ck = 0 ∧ w2 = 0 ∧ c2 = 0
          · rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
            by_cases hαk : α = k
            · subst hαk
              have hw1 : w1 ≠ 0 := fun hw => hcond ⟨rfl, rfl, rfl, hw⟩
              simp [piPSGen, hw1]
            · simp [piPSGen, hαk]
          · simp [diracMajGen, h1]
      have hzero1 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            diracMajGen m (true, α, w1, c1) (true, k, wk, ck) *
              piPSGen x (true, k, wk, ck) (false, β, w2, c2)) = 0 := by
        simp [diracMajGen]
      have hzero2 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            piPSGen x (true, α, w1, c1) (false, k, wk, ck) *
              diracMajGen m (false, k, wk, ck) (false, β, w2, c2)) = 0 := by
        simp [diracMajGen]
      rw [hzero1, hzero2, hleft, hright]
      by_cases hαβ : α = β <;> simp [hαβ]
    · simp [diracMajGen, piPSGen]
  constructor
  · intro hself α
    set C : Matrix (HFIdx g) (HFIdx g) ℂ := matComm (diracMajGen m) (piPSGen a)
    have hC_apply :
        ∀ (p q : Bool) (α' β' : Fin g) (w1 c1 w2 c2 : Fin 4),
          C (p, α', w1, c1) (q, β', w2, c2) =
            if α' = β' then
              match p, q with
              | false, true =>
                  (if w1 = 0 ∧ c1 = 0 ∧ w2 = 0 then m α' * (a α').m4 0 c2 else 0) -
                  (if w2 = 0 ∧ c2 = 0 ∧ c1 = 0 then ewBlock (a α').qR (a α').qL w1 0 * m α' else 0)
              | true, false =>
                  (if w1 = 0 ∧ c1 = 0 ∧ c2 = 0 then star (m α') * ewBlock (a α').qR (a α').qL 0 w2 else 0) -
                  (if w2 = 0 ∧ c2 = 0 ∧ w1 = 0 then (a α').m4 c1 0 * star (m α') else 0)
              | _, _ => 0
            else 0 :=
      fun p q α' β' w1 c1 w2 c2 => hcomm_apply a p q α' β' w1 c1 w2 c2
    have hself' : C * oppAction (piPSGen a) - oppAction (piPSGen a) * C = 0 := hself
    have hqRb : (a α).qR.b = 0 := by
      have h := congrFun (congrFun hself' (false, α, 1, 0)) (true, α, 1, 0)
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, Matrix.zero_apply] at h
      have h1 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            C (false, α, 1, 0) (true, k, wk, ck) *
              oppAction (piPSGen a) (true, k, wk, ck) (true, α, 1, 0)) =
          -(star (a α).qR.b) ^ 2 * m α := by
        simp_rw [hC_apply]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · simp [oppAction, piPSGen, ewBlock, QuatElem.toMat]
              ring
            · intro ck _ hck; simp [hck]
            · intro h'; exact absurd (Finset.mem_univ 0) h'
          · intro wk _ hwk
            refine Finset.sum_eq_zero fun ck _ => ?_
            simp [hwk]
          · intro h'; exact absurd (Finset.mem_univ 0) h'
        · intro k _ hk
          refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => ?_
          simp [Ne.symm hk]
        · intro h'; exact absurd (Finset.mem_univ α) h'
      have h2 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            oppAction (piPSGen a) (false, α, 1, 0) (false, k, wk, ck) *
              C (false, k, wk, ck) (true, α, 1, 0)) = 0 := by
        simp_rw [hC_apply]
        simp
      have hz1 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            C (false, α, 1, 0) (false, k, wk, ck) *
              oppAction (piPSGen a) (false, k, wk, ck) (true, α, 1, 0)) = 0 := by
        simp [hC_apply]
      have hz2 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            oppAction (piPSGen a) (false, α, 1, 0) (true, k, wk, ck) *
              C (true, k, wk, ck) (true, α, 1, 0)) = 0 := by
        simp [hC_apply]
      rw [hz1, hz2, h1, h2] at h
      have hsq : (star (a α).qR.b) ^ 2 * m α = 0 := by linear_combination -h
      have hstar : star (a α).qR.b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right (hm α))
      simpa using congrArg star hstar
    have hm4_off : ∀ c : Fin 3, (a α).m4 c.succ 0 = 0 ∧ (a α).m4 0 c.succ = 0 := by
      intro c
      have hc0 : c.succ ≠ 0 := Fin.succ_ne_zero c
      constructor
      · have h := congrFun (congrFun hself' (true, α, 0, c.succ)) (false, α, 0, c.succ)
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Fintype.sum_bool, Matrix.zero_apply] at h
        have h1 :
            (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
              C (true, α, 0, c.succ) (false, k, wk, ck) *
                oppAction (piPSGen a) (false, k, wk, ck) (false, α, 0, c.succ)) =
            -((a α).m4 c.succ 0) ^ 2 * star (m α) := by
          simp_rw [hC_apply]
          rw [Finset.sum_eq_single α]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · rw [Finset.sum_eq_single (0 : Fin 4)]
              · simp [oppAction, piPSGen, hc0]
                ring
              · intro ck _ hck; simp [hc0, hck]
              · intro h'; exact absurd (Finset.mem_univ 0) h'
            · intro wk _ hwk
              refine Finset.sum_eq_zero fun ck _ => ?_
              simp [hc0, hwk]
            · intro h'; exact absurd (Finset.mem_univ 0) h'
          · intro k _ hk
            refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => ?_
            simp [Ne.symm hk]
          · intro h'; exact absurd (Finset.mem_univ α) h'
        have h2 :
            (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
              oppAction (piPSGen a) (true, α, 0, c.succ) (true, k, wk, ck) *
                C (true, k, wk, ck) (false, α, 0, c.succ)) = 0 := by
          simp_rw [hC_apply]
          simp [hc0]
        have hz1 :
            (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
              C (true, α, 0, c.succ) (true, k, wk, ck) *
                oppAction (piPSGen a) (true, k, wk, ck) (false, α, 0, c.succ)) = 0 := by
          simp [hC_apply]
        have hz2 :
            (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
              oppAction (piPSGen a) (true, α, 0, c.succ) (false, k, wk, ck) *
                C (false, k, wk, ck) (false, α, 0, c.succ)) = 0 := by
          simp [hC_apply]
        rw [hz1, hz2, h1, h2] at h
        have hsq : ((a α).m4 c.succ 0) ^ 2 * star (m α) = 0 := by linear_combination -h
        have hsm : star (m α) ≠ 0 := by
          intro h0
          exact hm α (by simpa using congrArg star h0)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hsm)
      · have h := congrFun (congrFun hself' (false, α, 0, c.succ)) (true, α, 0, c.succ)
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Fintype.sum_bool, Matrix.zero_apply] at h
        have h1 :
            (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
              C (false, α, 0, c.succ) (true, k, wk, ck) *
                oppAction (piPSGen a) (true, k, wk, ck) (true, α, 0, c.succ)) = 0 := by
          simp_rw [hC_apply]
          simp [hc0]
        have h2 :
            (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
              oppAction (piPSGen a) (false, α, 0, c.succ) (false, k, wk, ck) *
                C (false, k, wk, ck) (true, α, 0, c.succ)) =
            ((a α).m4 0 c.succ) ^ 2 * m α := by
          simp_rw [hC_apply]
          rw [Finset.sum_eq_single α]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · rw [Finset.sum_eq_single (0 : Fin 4)]
              · simp [oppAction, piPSGen, hc0]
                ring
              · intro ck _ hck; simp [hc0, hck]
              · intro h'; exact absurd (Finset.mem_univ 0) h'
            · intro wk _ hwk
              refine Finset.sum_eq_zero fun ck _ => ?_
              simp [hc0, hwk]
            · intro h'; exact absurd (Finset.mem_univ 0) h'
          · intro k _ hk
            refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => ?_
            simp [hk]
          · intro h'; exact absurd (Finset.mem_univ α) h'
        have hz1 :
            (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
              C (false, α, 0, c.succ) (false, k, wk, ck) *
                oppAction (piPSGen a) (false, k, wk, ck) (true, α, 0, c.succ)) = 0 := by
          simp [hC_apply]
        have hz2 :
            (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
              oppAction (piPSGen a) (false, α, 0, c.succ) (true, k, wk, ck) *
                C (true, k, wk, ck) (true, α, 0, c.succ)) = 0 := by
          simp [hC_apply]
        rw [hz1, hz2, h1, h2] at h
        have hsq : ((a α).m4 0 c.succ) ^ 2 * m α = 0 := by linear_combination -h
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right (hm α))
    have hm4_00 : (a α).m4 0 0 = (a α).qR.a := by
      have h := congrFun (congrFun hself' (false, α, 0, 0)) (true, α, 0, 0)
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, Matrix.zero_apply] at h
      have h1 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            C (false, α, 0, 0) (true, k, wk, ck) *
              oppAction (piPSGen a) (true, k, wk, ck) (true, α, 0, 0)) =
          (m α * (a α).m4 0 0 - (a α).qR.a * m α) * (a α).qR.a := by
        simp_rw [hC_apply]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · simp [oppAction, piPSGen, ewBlock, QuatElem.toMat]
            · intro ck _ hck
              have h0ck : (a α).m4 0 ck = 0 := by
                rcases Fin.exists_succ_eq.mpr hck with ⟨c, rfl⟩
                exact (hm4_off c).2
              simp [hck, h0ck]
            · intro h'; exact absurd (Finset.mem_univ 0) h'
          · intro wk _ hwk
            refine Finset.sum_eq_zero fun ck _ => ?_
            simp [hwk]
          · intro h'; exact absurd (Finset.mem_univ 0) h'
        · intro k _ hk
          refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => ?_
          simp [Ne.symm hk]
        · intro h'; exact absurd (Finset.mem_univ α) h'
      have h2 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            oppAction (piPSGen a) (false, α, 0, 0) (false, k, wk, ck) *
              C (false, k, wk, ck) (true, α, 0, 0)) =
          (a α).m4 0 0 * (m α * (a α).m4 0 0 - (a α).qR.a * m α) := by
        simp_rw [hC_apply]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · rw [Finset.sum_eq_single (0 : Fin 4)]
            · simp [oppAction, piPSGen, ewBlock, QuatElem.toMat]
            · intro ck _ hck; simp [hck]
            · intro h'; exact absurd (Finset.mem_univ 0) h'
          · intro wk _ hwk
            refine Finset.sum_eq_zero fun ck _ => ?_
            simp [oppAction, piPSGen, hwk]
          · intro h'; exact absurd (Finset.mem_univ 0) h'
        · intro k _ hk
          refine Finset.sum_eq_zero fun wk _ => Finset.sum_eq_zero fun ck _ => ?_
          simp [hk]
        · intro h'; exact absurd (Finset.mem_univ α) h'
      have hz1 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            C (false, α, 0, 0) (false, k, wk, ck) *
              oppAction (piPSGen a) (false, k, wk, ck) (true, α, 0, 0)) = 0 := by
        simp [hC_apply]
      have hz2 :
          (∑ k : Fin g, ∑ wk : Fin 4, ∑ ck : Fin 4,
            oppAction (piPSGen a) (false, α, 0, 0) (true, k, wk, ck) *
              C (true, k, wk, ck) (true, α, 0, 0)) = 0 := by
        simp [hC_apply]
      rw [hz1, hz2, h1, h2] at h
      have hsq : ((a α).m4 0 0 - (a α).qR.a) ^ 2 * m α = 0 := by linear_combination -h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right (hm α)))
    exact ⟨hqRb, hm4_00, hm4_off⟩
  · intro hSM
    have hcomm0 : matComm (diracMajGen m) (piPSGen a) = 0 := by
      ext ⟨p, α, w1, c1⟩ ⟨q, β, w2, c2⟩
      rw [hcomm_apply]
      by_cases hαβ : α = β
      · subst hαβ
        rcases hSM α with ⟨hqRb, hm4_00, hm4_off⟩
        have h01 : (a α).m4 0 1 = 0 := (hm4_off 0).2
        have h02 : (a α).m4 0 2 = 0 := (hm4_off 1).2
        have h03 : (a α).m4 0 3 = 0 := (hm4_off 2).2
        have h10 : (a α).m4 1 0 = 0 := (hm4_off 0).1
        have h20 : (a α).m4 2 0 = 0 := (hm4_off 1).1
        have h30 : (a α).m4 3 0 = 0 := (hm4_off 2).1
        cases p <;> cases q <;> simp only [Matrix.zero_apply, ↓reduceIte]
        · fin_cases w1 <;> fin_cases c1 <;> fin_cases w2 <;> fin_cases c2 <;>
            simp [ewBlock, QuatElem.toMat, hqRb, hm4_00, h01, h02, h03]
          ring
        · fin_cases w1 <;> fin_cases c1 <;> fin_cases w2 <;> fin_cases c2 <;>
            simp [ewBlock, QuatElem.toMat, hqRb, hm4_00, h10, h20, h30]
          ring
      · simp [hαβ]
    rw [hcomm0]
    simp [matComm]

private lemma smLieElem_trace {g : ℕ} (θ φ : ℝ) (xL : QuatElem)
    (hxL : xL.a + star xL.a = 0) (x3 : Matrix (Fin 3) (Fin 3) ℂ) (hx3 : Matrix.trace x3 = 0) :
    Matrix.trace (piPSGen (fun _ : Fin g => smLieElem θ φ xL x3)) =
      4 * (g : ℂ) * Complex.I * ((θ : ℂ) + 3 * (φ : ℂ)) := by
  have hx3_sum : x3 0 0 + x3 1 1 + x3 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hx3
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hgen : ∀ α : Fin g,
      (∑ p : Bool, ∑ w : Fin 4, ∑ c : Fin 4,
        piPSGen (fun _ : Fin g => smLieElem θ φ xL x3) (p, α, w, c) (p, α, w, c)) =
      4 * Complex.I * ((θ : ℂ) + 3 * (φ : ℂ)) := by
    intro α
    simp [Fin.sum_univ_four, piPSGen, smLieElem, ewBlock, QuatElem.toMat]
    have hxL' : xL.a + (starRingEnd ℂ) xL.a = 0 := hxL
    linear_combination 4 * hxL' + 4 * hx3_sum
  simp_rw [hgen]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Physical `U(1)_Y` gauge generator `(π(a) - π(a)°)` on particle multiplet `(w, c)` at
    unimodularity `φ = -θ / 3`. -/
def smHyperchargeDiag {g : ℕ} (θ : ℝ) (α : Fin g) (w c : Fin 4) : ℂ :=
  let a : Fin g → PatiSalamElem := fun _ => smLieElem θ (-(θ / 3)) ⟨0, 0⟩ 0
  (piPSGen a - oppAction (piPSGen a)) (false, α, w, c) (false, α, w, c)

private lemma smHyperchargeDiag_values {g : ℕ} (θ : ℝ) (α : Fin g) :
    smHyperchargeDiag θ α 0 0 = 0 ∧
    smHyperchargeDiag θ α 1 0 = -2 * (θ : ℂ) * Complex.I ∧
    smHyperchargeDiag θ α 2 0 = -((θ : ℂ) * Complex.I) ∧
    smHyperchargeDiag θ α 3 0 = -((θ : ℂ) * Complex.I) ∧
    (∀ c : Fin 3, smHyperchargeDiag θ α 0 c.succ = (4 / 3 : ℂ) * (θ : ℂ) * Complex.I) ∧
    (∀ c : Fin 3, smHyperchargeDiag θ α 1 c.succ = -(2 / 3 : ℂ) * (θ : ℂ) * Complex.I) ∧
    (∀ c : Fin 3, smHyperchargeDiag θ α 2 c.succ = (1 / 3 : ℂ) * (θ : ℂ) * Complex.I) ∧
    (∀ c : Fin 3, smHyperchargeDiag θ α 3 c.succ = (1 / 3 : ℂ) * (θ : ℂ) * Complex.I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [smHyperchargeDiag, piPSGen, oppAction, smLieElem, ewBlock, QuatElem.toMat]
  · simp [smHyperchargeDiag, piPSGen, oppAction, smLieElem, ewBlock, QuatElem.toMat]
    ring
  · simp [smHyperchargeDiag, piPSGen, oppAction, smLieElem, ewBlock, QuatElem.toMat]
  · simp [smHyperchargeDiag, piPSGen, oppAction, smLieElem, ewBlock, QuatElem.toMat]
  · intro c; fin_cases c <;>
      simp [smHyperchargeDiag, piPSGen, oppAction, smLieElem, ewBlock, QuatElem.toMat] <;> ring
  · intro c; fin_cases c <;>
      simp [smHyperchargeDiag, piPSGen, oppAction, smLieElem, ewBlock, QuatElem.toMat] <;> ring
  · intro c; fin_cases c <;>
      simp [smHyperchargeDiag, piPSGen, oppAction, smLieElem, ewBlock, QuatElem.toMat] <;> ring
  · intro c; fin_cases c <;>
      simp [smHyperchargeDiag, piPSGen, oppAction, smLieElem, ewBlock, QuatElem.toMat] <;> ring

private lemma witnessMajorana_props (g : ℕ) :
    (witnessMajorana g)ᵀ = witnessMajorana g ∧
    (witnessMajorana g).det ≠ 0 ∧
    witnessMajorana g * (witnessMajorana g)ᴴ =
      Matrix.diagonal (fun i : Fin g => (((i.val + 1) ^ 2 : ℕ) : ℂ)) ∧
    Function.Injective (fun i : Fin g => (((i.val + 1) ^ 2 : ℕ) : ℂ)) ∧
    HasConnectedSupport (witnessConnectedMixing g) := by
  refine ⟨by simp [witnessMajorana], ?_, ?_, ?_, ?_⟩
  · rw [witnessMajorana, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)
  · ext i j
    simp only [witnessMajorana, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  · intro i j heq
    have hnat : (i.val + 1) ^ 2 = (j.val + 1) ^ 2 := Nat.cast_injective heq
    have hval : i.val + 1 = j.val + 1 := by nlinarith
    exact Fin.ext (by omega)
  · intro i j
    have hstep_up : ∀ n : ℕ, ∀ h : n < g,
        Relation.ReflTransGen
          (fun u v : Fin g => witnessConnectedMixing g u v ≠ 0 ∨ witnessConnectedMixing g v u ≠ 0)
          ⟨0, by omega⟩ ⟨n, h⟩ := by
      intro n
      induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        refine Relation.ReflTransGen.tail (ih (by omega)) (Or.inl ?_)
        simp [witnessConnectedMixing]
    have hsym : ∀ u v : Fin g,
        Relation.ReflTransGen
          (fun a b : Fin g => witnessConnectedMixing g a b ≠ 0 ∨ witnessConnectedMixing g b a ≠ 0)
          u v →
        Relation.ReflTransGen
          (fun a b : Fin g => witnessConnectedMixing g a b ≠ 0 ∨ witnessConnectedMixing g b a ≠ 0)
          v u := by
      intro u v huv
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head (hstep.symm) ih
    have hi := hstep_up i.val i.isLt
    have hj := hstep_up j.val j.isLt
    exact Relation.ReflTransGen.trans (hsym _ _ hi) hj

/-- Chirality sign `γ_5` on the electroweak multiplet index (`w ∈ {0, 1}` right-handed `+1`,
    `w ∈ {2, 3}` left-handed `-1`). -/
def smChiralitySign (w : Fin 4) : ℂ := if w.val < 2 then 1 else -1

/-- **Headline Theorem 3 (Unrestricted `g`-Generation Connes Order-One Rigidity & Hypercharge Lock):**
For ANY number of generations `g ≥ 1` (with ZERO generation-replication assumption):
1. For any real `*-subalgebra` `𝒜 : StarSubalgebra ℝ (Matrix (Fin g) (Fin g) ℂ)` and any Majorana
   matrix `M : Matrix (Fin g) (Fin g) ℂ`, Connes' order-one condition
   `[[D_R(M), π(A)], π(B)°] = 0` forces `A * M = M * Aᵀ` and `A * (M * Mᴴ) = (M * Mᴴ) * A` for
   every `A ∈ 𝒜`;
2. Whenever `M * Mᴴ = diag(σ)` has distinct singular values (`Function.Injective σ`), every
   `A ∈ 𝒜` is diagonal across generations; if in addition `A` commutes with any connected
   generation-mixing matrix `Y`, then `A = λ • 1` is forced to be generation-independent;
3. Non-vacuity witness: for every `g ≥ 1`, explicit symmetric invertible `M` (`det M ≠ 0`) with
   distinct singular values and connected tridiagonal mixing `Y` exist;
4. Full `32g`-dimensional Chamseddine-Connes maximal order-one classification: for any
   non-replicated `a : Fin g → PatiSalamElem` and nonvanishing `m : Fin g → ℂ`,
   `[[D_Maj(m), π(a)], π(a)°] = 0` holds iff `∀ α, IsStandardModelElem (a α)` (reducing
   `A_PS(g) → A_SM(g)`);
5. Generation-uniform unimodularity hypercharge lock: for every `g ≥ 1` and generation-uniform
   `fun _ => smLieElem θ φ xL x3 ∈ u(A_SM)`, `Tr_{H_F(g)}(π(a)) = 0 ↔ φ = -θ / 3`, locking all
   eight multiplet hypercharges (`ν_R: 0`, `e_R: -2`, `ν_L, e_L: -1`, `u_R: +4/3`, `d_R: -2/3`,
   `u_L, d_L: +1/3`) with exact chiral anomaly cancellation `∑ γ_5 Y = 0` and `∑ γ_5 Y³ = 0`. -/
theorem thm_connes_order_one_unrestricted_commutant_rigidity (g : ℕ) (hg : 1 ≤ g) :
    (∀ (𝒜 : StarSubalgebra ℝ (Matrix (Fin g) (Fin g) ℂ)) (M : Matrix (Fin g) (Fin g) ℂ),
      (∀ A B : Matrix (Fin g) (Fin g) ℂ, A ∈ 𝒜 → B ∈ 𝒜 →
        matComm (matComm (diracMajorana M) (piMajorana A)) (oppAction (piMajorana B)) = 0) →
      (∀ A : Matrix (Fin g) (Fin g) ℂ, A ∈ 𝒜 →
        A * M = M * Aᵀ ∧ A * (M * Mᴴ) = (M * Mᴴ) * A) ∧
      (∀ (σ : Fin g → ℂ), M * Mᴴ = Matrix.diagonal σ → Function.Injective σ →
        (∀ A : Matrix (Fin g) (Fin g) ℂ, A ∈ 𝒜 → ∀ i j : Fin g, i ≠ j → A i j = 0) ∧
        (∀ (Y : Matrix (Fin g) (Fin g) ℂ), HasConnectedSupport Y →
          ∀ A : Matrix (Fin g) (Fin g) ℂ, A ∈ 𝒜 → A * Y = Y * A →
            ∃ lam : ℂ, A = lam • (1 : Matrix (Fin g) (Fin g) ℂ)))) ∧
    ((witnessMajorana g)ᵀ = witnessMajorana g ∧
     (witnessMajorana g).det ≠ 0 ∧
     HasConnectedSupport (witnessConnectedMixing g)) ∧
    (∀ (m : Fin g → ℂ), (∀ α, m α ≠ 0) → ∀ a : Fin g → PatiSalamElem,
      (matComm (matComm (diracMajGen m) (piPSGen a)) (oppAction (piPSGen a)) = 0 ↔
        ∀ α : Fin g, IsStandardModelElem (a α))) ∧
    (∀ (θ φ : ℝ) (xL : QuatElem) (x3 : Matrix (Fin 3) (Fin 3) ℂ),
      xL.a + star xL.a = 0 → Matrix.trace x3 = 0 →
      (Matrix.trace (piPSGen (fun _ : Fin g => smLieElem θ φ xL x3)) = 0 ↔ φ = -(θ / 3))) ∧
    (∀ (θ : ℝ) (α : Fin g),
      smHyperchargeDiag θ α 0 0 = 0 ∧
      smHyperchargeDiag θ α 1 0 = -2 * (θ : ℂ) * Complex.I ∧
      smHyperchargeDiag θ α 2 0 = -((θ : ℂ) * Complex.I) ∧
      smHyperchargeDiag θ α 3 0 = -((θ : ℂ) * Complex.I) ∧
      (∀ c : Fin 3, smHyperchargeDiag θ α 0 c.succ = (4 / 3 : ℂ) * (θ : ℂ) * Complex.I) ∧
      (∀ c : Fin 3, smHyperchargeDiag θ α 1 c.succ = -(2 / 3 : ℂ) * (θ : ℂ) * Complex.I) ∧
      (∀ c : Fin 3, smHyperchargeDiag θ α 2 c.succ = (1 / 3 : ℂ) * (θ : ℂ) * Complex.I) ∧
      (∀ c : Fin 3, smHyperchargeDiag θ α 3 c.succ = (1 / 3 : ℂ) * (θ : ℂ) * Complex.I) ∧
      (∑ w : Fin 4, ∑ c : Fin 4, smChiralitySign w * smHyperchargeDiag θ α w c = 0) ∧
      (∑ w : Fin 4, ∑ c : Fin 4, smChiralitySign w * (smHyperchargeDiag θ α w c) ^ 3 = 0)) := by
  refine ⟨?_, ?_, fun m hm a => piPSGen_orderOne_iff_SM m hm a, ?_, ?_⟩
  · intro 𝒜 M hord
    have hcomm := majorana_unrestricted_commutant 𝒜 M hord
    refine ⟨hcomm, fun σ hMM hinj => ?_⟩
    have hdiag : ∀ A : Matrix (Fin g) (Fin g) ℂ, A ∈ 𝒜 → ∀ i j : Fin g, i ≠ j → A i j = 0 := by
      intro A hA
      have hA_MM := (hcomm A hA).2
      rw [hMM] at hA_MM
      exact diag_of_comm_distinct_diag hinj hA_MM
    exact ⟨hdiag, fun Y hconn A hA hAY =>
      scalar_of_diag_comm_connected hg (hdiag A hA) hAY hconn⟩
  · obtain ⟨hT, hdet, _, _, hconn⟩ := witnessMajorana_props g
    exact ⟨hT, hdet, hconn⟩
  · intro θ φ xL x3 hxL hx3
    rw [smLieElem_trace θ φ xL hxL x3 hx3]
    have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4gI : (4 : ℂ) * (g : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hg0) Complex.I_ne_zero
    constructor
    · intro h0
      have hsum : (θ : ℂ) + 3 * (φ : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_left h4gI
      have hre := congrArg Complex.re hsum
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
      linarith
    · intro hφ
      rw [hφ]
      push_cast
      ring
  · intro θ α
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := smHyperchargeDiag_values θ α
    have h40 : smHyperchargeDiag θ α 0 1 = (4 / 3 : ℂ) * (θ : ℂ) * Complex.I := h4 0
    have h41 : smHyperchargeDiag θ α 0 2 = (4 / 3 : ℂ) * (θ : ℂ) * Complex.I := h4 1
    have h42 : smHyperchargeDiag θ α 0 3 = (4 / 3 : ℂ) * (θ : ℂ) * Complex.I := h4 2
    have h50 : smHyperchargeDiag θ α 1 1 = -(2 / 3 : ℂ) * (θ : ℂ) * Complex.I := h5 0
    have h51 : smHyperchargeDiag θ α 1 2 = -(2 / 3 : ℂ) * (θ : ℂ) * Complex.I := h5 1
    have h52 : smHyperchargeDiag θ α 1 3 = -(2 / 3 : ℂ) * (θ : ℂ) * Complex.I := h5 2
    have h60 : smHyperchargeDiag θ α 2 1 = (1 / 3 : ℂ) * (θ : ℂ) * Complex.I := h6 0
    have h61 : smHyperchargeDiag θ α 2 2 = (1 / 3 : ℂ) * (θ : ℂ) * Complex.I := h6 1
    have h62 : smHyperchargeDiag θ α 2 3 = (1 / 3 : ℂ) * (θ : ℂ) * Complex.I := h6 2
    have h70 : smHyperchargeDiag θ α 3 1 = (1 / 3 : ℂ) * (θ : ℂ) * Complex.I := h7 0
    have h71 : smHyperchargeDiag θ α 3 2 = (1 / 3 : ℂ) * (θ : ℂ) * Complex.I := h7 1
    have h72 : smHyperchargeDiag θ α 3 3 = (1 / 3 : ℂ) * (θ : ℂ) * Complex.I := h7 2
    refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
    · simp only [Fin.sum_univ_four, smChiralitySign, Fin.val_zero, Fin.val_one, Fin.val_two,
        h0, h1, h2, h3, h40, h41, h42, h50, h51, h52, h60, h61, h62, h70, h71, h72]
      norm_num
      ring
    · simp only [Fin.sum_univ_four, smChiralitySign, Fin.val_zero, Fin.val_one, Fin.val_two,
        h0, h1, h2, h3, h40, h41, h42, h50, h51, h52, h60, h61, h62, h70, h71, h72]
      norm_num
      ring

/-! ## Section 4: Conductor `72` Exact Unification (`ζ_9`, `i`, `√2`) and Conductor `360` Necessity (`√5`) -/

/-- Primitive 72nd root of unity `ζ_{72} = e^{2πi / 72} ∈ ℂ`. -/
def zeta72 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 72)

/-- Primitive 9th root of unity `ζ_9 = e^{2πi / 9} ∈ ℂ`. -/
def zeta9 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 9)

/-- Primitive 360th root of unity `ζ_{360} = e^{2πi / 360} ∈ ℂ`. -/
def zeta360 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 360)

/-- The exact conductor-`72` ring `ℤ[ζ_{72}][1/6] ⊂ ℂ`. -/
def ringZ72Inv6 : Subring ℂ := Subring.closure ({zeta72, (6 : ℂ)⁻¹} : Set ℂ)

/-- The exact conductor-`9` ring `ℤ[ζ_9][1/6] ⊂ ℂ`. -/
def ringZ9Inv6 : Subring ℂ := Subring.closure ({zeta9, (6 : ℂ)⁻¹} : Set ℂ)

/-- The exact conductor-`360` ring `ℤ[ζ_{360}] ⊂ ℂ`. -/
def ringZ360 : Subring ℂ := Subring.closure ({zeta360} : Set ℂ)

private lemma totient_72_eq : Nat.totient 72 = 24 := by decide

private lemma totient_360_eq : Nat.totient 360 = 96 := by decide

private lemma cyclotomic_9_int :
    Polynomial.cyclotomic 9 ℤ = Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1 := by
  have h3 : Polynomial.cyclotomic 3 ℤ = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [Polynomial.cyclotomic_prime ℤ 3]
    simp [Finset.sum_range_succ]
    ring
  have h9 : Polynomial.cyclotomic 9 ℤ = Polynomial.expand ℤ 3 (Polynomial.cyclotomic 3 ℤ) := by
    rw [show (9 : ℕ) = 3 * 3 by rfl]
    exact (Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_three (dvd_refl 3) ℤ).symm
  rw [h9, h3]
  simp only [map_add, map_pow, map_one, Polynomial.expand_X]
  ring

private lemma cyclotomic_72_int :
    Polynomial.cyclotomic 72 ℤ = Polynomial.X ^ 24 - Polynomial.X ^ 12 + 1 := by
  have h6 : Polynomial.cyclotomic 6 ℤ = Polynomial.X ^ 2 - Polynomial.X + 1 :=
    Polynomial.cyclotomic_six ℤ
  have h12 : Polynomial.cyclotomic 12 ℤ = Polynomial.expand ℤ 2 (Polynomial.cyclotomic 6 ℤ) := by
    rw [show (12 : ℕ) = 6 * 2 by rfl]
    exact (Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide) ℤ).symm
  have h24 : Polynomial.cyclotomic 24 ℤ = Polynomial.expand ℤ 2 (Polynomial.cyclotomic 12 ℤ) := by
    rw [show (24 : ℕ) = 12 * 2 by rfl]
    exact (Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide) ℤ).symm
  have h72 : Polynomial.cyclotomic 72 ℤ = Polynomial.expand ℤ 3 (Polynomial.cyclotomic 24 ℤ) := by
    rw [show (72 : ℕ) = 24 * 3 by rfl]
    exact (Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_three (by decide) ℤ).symm
  rw [h72, h24, h12, h6]
  simp only [map_add, map_sub, map_pow, map_one, Polynomial.expand_X]
  ring

private lemma zeta72_pow_eight : zeta72 ^ 8 = zeta9 := by
  rw [zeta72, zeta9, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma zeta72_pow_eighteen : zeta72 ^ 18 = Complex.I := by
  rw [zeta72, ← Complex.exp_nat_mul]
  have harg : ((18 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 72) = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

private lemma zeta72_pow_nine_add_inv :
    zeta72 ^ 9 + (zeta72⁻¹) ^ 9 = (Real.sqrt 2 : ℂ) := by
  rw [zeta72, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : ((9 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 72) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : ((9 : ℕ) : ℂ) * -(2 * Real.pi * Complex.I / 72) =
      ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  rw [hcos]
  push_cast
  ring

private lemma zeta72_inv_pow9_eq_pow63 : (zeta72⁻¹) ^ 9 = zeta72 ^ 63 := by
  have hprim : IsPrimitiveRoot zeta72 72 := Complex.isPrimitiveRoot_exp 72 (by norm_num)
  have h72 : zeta72 ^ 72 = 1 := hprim.pow_eq_one
  rw [inv_pow]
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    zeta72 ^ 9 * zeta72 ^ 63 = zeta72 ^ 72 := by ring
    _ = 1 := h72

private lemma zeta360_sqrt5 :
    1 + 2 * (zeta360 ^ 72 + zeta360 ^ 288) = (Real.sqrt 5 : ℂ) := by
  set z5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have h72 : zeta360 ^ 72 = z5 := by
    rw [zeta360, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h288 : zeta360 ^ 288 = z5 ^ 4 := by
    rw [zeta360, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hprim5 : IsPrimitiveRoot z5 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hz5_pow : z5 ^ 5 = 1 := hprim5.pow_eq_one
  have hz5_ne1 : z5 ≠ 1 := hprim5.ne_one (by norm_num)
  have hcyc5 : z5 ^ 4 + z5 ^ 3 + z5 ^ 2 + z5 + 1 = 0 := by
    have hfac : (z5 - 1) * (z5 ^ 4 + z5 ^ 3 + z5 ^ 2 + z5 + 1) = z5 ^ 5 - 1 := by ring
    rw [hz5_pow, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz5_ne1)
  have hsq : (1 + 2 * (z5 + z5 ^ 4)) ^ 2 = 5 := by
    linear_combination 4 * (z5 ^ 3 + 2) * hz5_pow + 4 * hcyc5
  have hreal : z5 + z5 ^ 4 = ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
    have hz4 : z5 ^ 4 = Complex.exp ((-(2 * Real.pi / 5) : ℝ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      have harg : ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) =
          ((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hz1 : z5 = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z5]; congr 1; push_cast; ring
    rw [hz4, hz1, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [h72, h288]
  set s : ℂ := 1 + 2 * (z5 + z5 ^ 4)
  have hs_real : s = ((1 + 4 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
    dsimp only [s]; rw [hreal]; push_cast; ring
  have hcos_pos : 0 < Real.cos (2 * Real.pi / 5) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hs_pos : 0 ≤ 1 + 4 * Real.cos (2 * Real.pi / 5) := by linarith
  have hs_sq_real : (1 + 4 * Real.cos (2 * Real.pi / 5)) ^ 2 = 5 := by
    have hre := congrArg Complex.re hsq
    rw [hs_real] at hre
    have hcast : (((1 + 4 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) ^ 2).re =
        (1 + 4 * Real.cos (2 * Real.pi / 5)) ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hcast] at hre
    simpa using hre
  rw [hs_real]
  congr 1
  rw [← Real.sqrt_sq hs_pos, hs_sq_real]

private lemma mem_ringZ_inv6_repr (ζ : ℂ) {z : ℂ}
    (hz : z ∈ Subring.closure ({ζ, (6 : ℂ)⁻¹} : Set ℂ)) :
    ∃ (P : Polynomial ℤ) (k : ℕ), z = Polynomial.aeval ζ P / (6 : ℂ) ^ k := by
  refine Subring.closure_induction (p := fun w _ =>
      ∃ (P : Polynomial ℤ) (k : ℕ), w = Polynomial.aeval ζ P / (6 : ℂ) ^ k)
    ?_ ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    rcases hx with rfl | rfl
    · exact ⟨Polynomial.X, 0, by simp⟩
    · exact ⟨1, 1, by simp⟩
  · exact ⟨0, 0, by simp⟩
  · exact ⟨1, 0, by simp⟩
  · rintro x y _ _ ⟨P, k, rfl⟩ ⟨Q, l, rfl⟩
    refine ⟨Polynomial.C ((6 : ℤ) ^ l) * P + Polynomial.C ((6 : ℤ) ^ k) * Q, k + l, ?_⟩
    have h6k : (6 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h6l : (6 : ℂ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
    simp only [map_add, map_mul, map_pow, map_ofNat, pow_add]
    field_simp [h6k, h6l]
  · rintro x _ ⟨P, k, rfl⟩
    exact ⟨-P, k, by simp [neg_div]⟩
  · rintro x y _ _ ⟨P, k, rfl⟩ ⟨Q, l, rfl⟩
    refine ⟨P * Q, k + l, ?_⟩
    simp only [map_mul, pow_add]
    ring

private lemma not_sq_in_zmod73_five : ¬ ∃ y : ZMod 73, y ^ 2 = 5 := by
  have h05 : (0 : ZMod 73) ^ 2 ≠ 5 := by decide
  have h536_ne : (5 : ZMod 73) ^ 36 ≠ 1 := by decide
  have : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    exact h05 hy
  have hfermat : y ^ 72 = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have h536 : (5 : ZMod 73) ^ 36 = 1 := by
    rw [← hy, ← pow_mul]
    exact hfermat
  exact h536_ne h536

private lemma not_sq_in_zmod19_two : ¬ ∃ y : ZMod 19, y ^ 2 = 2 := by
  have h02 : (0 : ZMod 19) ^ 2 ≠ 2 := by decide
  have h29_ne : (2 : ZMod 19) ^ 9 ≠ 1 := by decide
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    exact h02 hy
  have hfermat : y ^ 18 = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have h29 : (2 : ZMod 19) ^ 9 = 1 := by
    rw [← hy, ← pow_mul]
    exact hfermat
  exact h29_ne h29

private lemma not_sq_in_zmod19_neg_one : ¬ ∃ y : ZMod 19, y ^ 2 = -1 := by
  have h0n : (0 : ZMod 19) ^ 2 ≠ -1 := by decide
  have hn9_ne : (-1 : ZMod 19) ^ 9 ≠ 1 := by decide
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    exact h0n hy
  have hfermat : y ^ 18 = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hn9 : (-1 : ZMod 19) ^ 9 = 1 := by
    rw [← hy, ← pow_mul]
    exact hfermat
  exact hn9_ne hn9

private lemma sqrt5_not_mem_ringZ72Inv6 : (Real.sqrt 5 : ℂ) ∉ ringZ72Inv6 := by
  intro hmem
  obtain ⟨P, k, hPk⟩ := mem_ringZ_inv6_repr zeta72 hmem
  have h6ne : (6 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hmul : (Real.sqrt 5 : ℂ) * (6 : ℂ) ^ k = Polynomial.aeval zeta72 P :=
    (eq_div_iff h6ne).mp hPk
  have hsq : (5 : ℂ) * (6 : ℂ) ^ (2 * k) = (Polynomial.aeval zeta72 P) ^ 2 := by
    have h1 := congrArg (fun z : ℂ => z ^ 2) hmul
    have hs5 : ((Real.sqrt 5 : ℂ)) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [mul_pow, hs5, ← pow_mul, mul_comm k 2] at h1
    exact h1
  have haeval0 :
      Polynomial.aeval zeta72 (P ^ 2 - Polynomial.C (5 * (6 : ℤ) ^ (2 * k))) = 0 := by
    simp only [map_sub, map_pow, map_mul, map_ofNat]
    exact sub_eq_zero.mpr hsq.symm
  have hprim72 : IsPrimitiveRoot zeta72 72 := Complex.isPrimitiveRoot_exp 72 (by norm_num)
  have hmin : minpoly ℤ zeta72 = Polynomial.cyclotomic 72 ℤ :=
    (Polynomial.cyclotomic_eq_minpoly hprim72 (by norm_num)).symm
  have hdvd : Polynomial.cyclotomic 72 ℤ ∣ P ^ 2 - Polynomial.C (5 * (6 : ℤ) ^ (2 * k)) := by
    rw [← hmin]
    exact minpoly.isIntegrallyClosed_dvd (hprim72.isIntegral (by norm_num)) haeval0
  obtain ⟨Q, hQ⟩ := hdvd
  let ev : Polynomial ℤ →+* ZMod 73 :=
    Polynomial.eval₂RingHom (Int.castRingHom (ZMod 73)) (5 : ZMod 73)
  have hcyc0 : ev (Polynomial.cyclotomic 72 ℤ) = 0 := by
    rw [cyclotomic_72_int]
    simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    decide
  have hev := congrArg ev hQ
  rw [map_mul ev (Polynomial.cyclotomic 72 ℤ) Q, hcyc0, zero_mul] at hev
  have hC : ev (Polynomial.C (5 * (6 : ℤ) ^ (2 * k))) = 5 * (6 : ZMod 73) ^ (2 * k) := by
    simp [ev]
  rw [map_sub, map_pow, hC] at hev
  have hP5 : (ev P) ^ 2 = 5 * (6 : ZMod 73) ^ (2 * k) := sub_eq_zero.mp hev
  have h61 : (6 : ZMod 73) * 61 = 1 := by decide
  refine not_sq_in_zmod73_five ⟨ev P * (61 : ZMod 73) ^ k, ?_⟩
  calc
    (ev P * (61 : ZMod 73) ^ k) ^ 2
        = (ev P) ^ 2 * ((61 : ZMod 73) ^ k) ^ 2 := mul_pow _ _ 2
    _ = 5 * (6 : ZMod 73) ^ (2 * k) * ((61 : ZMod 73) ^ k) ^ 2 := by rw [hP5]
    _ = 5 * ((6 : ZMod 73) ^ (2 * k) * (61 : ZMod 73) ^ (2 * k)) := by
          rw [← pow_mul, mul_comm k 2, mul_assoc]
    _ = 5 * ((6 : ZMod 73) * 61) ^ (2 * k) := by rw [← mul_pow]
    _ = 5 := by rw [h61, one_pow, mul_one]

private lemma zmod19_ringZ9_obstruction {z : ℂ} {d : ℤ}
    (hzsq : z ^ 2 = (d : ℂ)) (hnsq : ¬ ∃ y : ZMod 19, y ^ 2 = (d : ZMod 19)) :
    z ∉ ringZ9Inv6 := by
  intro hmem
  obtain ⟨P, k, hPk⟩ := mem_ringZ_inv6_repr zeta9 hmem
  have h6ne : (6 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hmul : z * (6 : ℂ) ^ k = Polynomial.aeval zeta9 P := (eq_div_iff h6ne).mp hPk
  have hsq : (d : ℂ) * (6 : ℂ) ^ (2 * k) = (Polynomial.aeval zeta9 P) ^ 2 := by
    have h1 := congrArg (fun w : ℂ => w ^ 2) hmul
    rw [mul_pow, hzsq, ← pow_mul, mul_comm k 2] at h1
    exact h1
  have haeval0 :
      Polynomial.aeval zeta9 (P ^ 2 - Polynomial.C (d * (6 : ℤ) ^ (2 * k))) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_C]
    push_cast
    exact sub_eq_zero.mpr hsq.symm
  have hprim9 : IsPrimitiveRoot zeta9 9 := Complex.isPrimitiveRoot_exp 9 (by norm_num)
  have hmin : minpoly ℤ zeta9 = Polynomial.cyclotomic 9 ℤ :=
    (Polynomial.cyclotomic_eq_minpoly hprim9 (by norm_num)).symm
  have hdvd : Polynomial.cyclotomic 9 ℤ ∣ P ^ 2 - Polynomial.C (d * (6 : ℤ) ^ (2 * k)) := by
    rw [← hmin]
    exact minpoly.isIntegrallyClosed_dvd (hprim9.isIntegral (by norm_num)) haeval0
  obtain ⟨Q, hQ⟩ := hdvd
  let ev : Polynomial ℤ →+* ZMod 19 :=
    Polynomial.eval₂RingHom (Int.castRingHom (ZMod 19)) (4 : ZMod 19)
  have hcyc0 : ev (Polynomial.cyclotomic 9 ℤ) = 0 := by
    rw [cyclotomic_9_int]
    simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one]
    decide
  have hev := congrArg ev hQ
  rw [map_mul ev (Polynomial.cyclotomic 9 ℤ) Q, hcyc0, zero_mul] at hev
  have hC : ev (Polynomial.C (d * (6 : ℤ) ^ (2 * k))) = (d : ZMod 19) * (6 : ZMod 19) ^ (2 * k) := by
    simp [ev]
  rw [map_sub, map_pow, hC] at hev
  have hP4 : (ev P) ^ 2 = (d : ZMod 19) * (6 : ZMod 19) ^ (2 * k) := sub_eq_zero.mp hev
  have h16 : (6 : ZMod 19) * 16 = 1 := by decide
  refine hnsq ⟨ev P * (16 : ZMod 19) ^ k, ?_⟩
  calc
    (ev P * (16 : ZMod 19) ^ k) ^ 2
        = (ev P) ^ 2 * ((16 : ZMod 19) ^ k) ^ 2 := mul_pow _ _ 2
    _ = (d : ZMod 19) * (6 : ZMod 19) ^ (2 * k) * ((16 : ZMod 19) ^ k) ^ 2 := by rw [hP4]
    _ = (d : ZMod 19) * ((6 : ZMod 19) ^ (2 * k) * (16 : ZMod 19) ^ (2 * k)) := by
          rw [← pow_mul, mul_comm k 2, mul_assoc]
    _ = (d : ZMod 19) * ((6 : ZMod 19) * 16) ^ (2 * k) := by rw [← mul_pow]
    _ = (d : ZMod 19) := by rw [h16, one_pow, mul_one]

/-- **Headline Theorem 4 (Cyclotomic Conductor `72` Exact Unification and Conductor `360` Necessity):**
1. Exact totient dimensions `Nat.totient 72 = 24 = |2T|`, `Nat.totient 360 = 96`, and
   `Nat.lcm 72 5 = 360`, with exact minimal polynomial `Φ_{72}(x) = x^{24} - x^{12} + 1`;
2. Exact unification inside `ringZ72Inv6 = ℤ[ζ_{72}][1/6]`:
   - `IsPrimitiveRoot (zeta72 ^ 8) 9` with `zeta72 ^ 8 = zeta9 ∈ ringZ72Inv6`,
   - `zeta72 ^ 18 = Complex.I ∈ ringZ72Inv6`,
   - `zeta72 ^ 9 + (zeta72⁻¹) ^ 9 = (Real.sqrt 2 : ℂ) ∈ ringZ72Inv6` (and `(zeta72⁻¹)^9 = zeta72^63`);
3. Constructive `ZMod 19` obstruction (`19 ≡ 1 (mod 9)`, `Φ_9(4) = 0`, `(-1)^9 = 2^9 = -1`):
   neither `Complex.I` nor `Real.sqrt 2` belongs to `ℤ[ζ_9][1/6]`;
4. Constructive `ZMod 73` obstruction (`73 ≡ 1 (mod 72)`, `Φ_{72}(5) = 0`, `5^{36} = -1`):
   `(Real.sqrt 5 : ℂ) ∉ ℤ[ζ_{72}][1/6]`, while `1 + 2(ζ_{360}^{72} + ζ_{360}^{288}) = √5 ∈ ℤ[ζ_{360}]`,
   showing conductor `72` cannot contain `√5` whereas `lcm(72, 5) = 360` does. -/
theorem thm_cyclotomic_m72_exact_unification_and_m360_necessity :
    Nat.totient 72 = 24 ∧
    Nat.totient 360 = 96 ∧
    Nat.lcm 72 5 = 360 ∧
    Polynomial.cyclotomic 72 ℤ = Polynomial.X ^ 24 - Polynomial.X ^ 12 + 1 ∧
    IsPrimitiveRoot (zeta72 ^ 8) 9 ∧
    zeta72 ^ 8 = zeta9 ∧
    zeta72 ^ 18 = Complex.I ∧
    zeta72 ^ 9 + (zeta72⁻¹) ^ 9 = (Real.sqrt 2 : ℂ) ∧
    (zeta9 ∈ ringZ72Inv6 ∧ Complex.I ∈ ringZ72Inv6 ∧ (Real.sqrt 2 : ℂ) ∈ ringZ72Inv6) ∧
    (Complex.I ∉ ringZ9Inv6 ∧ (Real.sqrt 2 : ℂ) ∉ ringZ9Inv6) ∧
    ((5 : ZMod 73) ^ 24 - (5 : ZMod 73) ^ 12 + 1 = 0 ∧ (5 : ZMod 73) ^ 36 = -1) ∧
    (Real.sqrt 5 : ℂ) ∉ ringZ72Inv6 ∧
    (1 + 2 * (zeta360 ^ 72 + zeta360 ^ 288) = (Real.sqrt 5 : ℂ) ∧
      (Real.sqrt 5 : ℂ) ∈ ringZ360) := by
  have hz72_mem : zeta72 ∈ ringZ72Inv6 := Subring.subset_closure (by simp)
  have hz360_mem : zeta360 ∈ ringZ360 := Subring.subset_closure (by simp)
  have hprim9 : IsPrimitiveRoot (zeta72 ^ 8) 9 := by
    rw [zeta72_pow_eight]
    exact Complex.isPrimitiveRoot_exp 9 (by norm_num)
  have hsqrt2_mem : (Real.sqrt 2 : ℂ) ∈ ringZ72Inv6 := by
    rw [← zeta72_pow_nine_add_inv, zeta72_inv_pow9_eq_pow63]
    exact Subring.add_mem _ (Subring.pow_mem _ hz72_mem 9) (Subring.pow_mem _ hz72_mem 63)
  have hsqrt5_mem : (Real.sqrt 5 : ℂ) ∈ ringZ360 := by
    rw [← zeta360_sqrt5]
    refine Subring.add_mem _ (Subring.one_mem _) ?_
    have h2mem : (2 : ℂ) ∈ ringZ360 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num]
      exact Subring.add_mem _ (Subring.one_mem _) (Subring.one_mem _)
    refine Subring.mul_mem _ h2mem ?_
    exact Subring.add_mem _ (Subring.pow_mem _ hz360_mem 72) (Subring.pow_mem _ hz360_mem 288)
  have hI_not9 : Complex.I ∉ ringZ9Inv6 :=
    zmod19_ringZ9_obstruction (d := -1) (by simp [Complex.I_sq]) (by simpa using not_sq_in_zmod19_neg_one)
  have hsqrt2_not9 : (Real.sqrt 2 : ℂ) ∉ ringZ9Inv6 :=
    zmod19_ringZ9_obstruction (d := 2)
      (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      (by simpa using not_sq_in_zmod19_two)
  refine ⟨totient_72_eq, totient_360_eq, by decide, cyclotomic_72_int, hprim9,
    zeta72_pow_eight, zeta72_pow_eighteen, zeta72_pow_nine_add_inv,
    ⟨zeta72_pow_eight ▸ Subring.pow_mem _ hz72_mem 8,
     zeta72_pow_eighteen ▸ Subring.pow_mem _ hz72_mem 18,
     hsqrt2_mem⟩,
    ⟨hI_not9, hsqrt2_not9⟩,
    ⟨by decide, by decide⟩,
    sqrt5_not_mem_ringZ72Inv6,
    ⟨zeta360_sqrt5, hsqrt5_mem⟩⟩

end ConnesOrderOneUnrestrictedAndLorentzBoostGroup
end Work
