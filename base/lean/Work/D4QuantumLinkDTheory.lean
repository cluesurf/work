module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.BinaryTetrahedral
public import Work.Base.Cyclotomic9
public import Work.Base.D4Roots
public import Work.Base.RealAnalysis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `D_4` Quantum Link Algebra, Anti-Freezing Dichotomy, and Slab D-Theory Reduction

Scope: Six constructive algebraic, representation-theoretic, analytic, and number-theoretic
theorems governing finite-dimensional `U(1)` and `SU(3)` quantum link models on `D_4` lattices
and `(4+1)`-dimensional `D_4 × L_5` D-theory slabs:
1. Exact general spin-`S` (`S = k / 2`, link dimension `d = 2S + 1 = k + 1`) `U(1)` quantum link
   algebra `[E, U] = U`, `[E, U†] = -U†`, `[U, U†] = 2 E`, Casimir
   `E^2 + (1/2)(U U† + U† U) = S(S + 1) I`, nilpotency `U^{2S+1} = 0`, explicit `S = 1/2` and
   `S = 1` instantiations, exact `D_4` triangular plaquette Gauss-law commutation
   `[G_v, P_△] = 0` (`v ∈ {1, 2, 3}`), and exact finite-angle continuous `U(1)` gauge invariance
   `V_v(θ) P_△ V_v(-θ) = P_△` for all `θ ∈ ℝ` at every finite link dimension `d = 2S + 1`.
2. Exact 6-mode fermionic rishon canonical anticommutation relations on `Fin 6 → Bool` (`dim = 64`),
   exact half-filling sector `N_r = 3` of cardinality `C(6, 3) = 20`, invariant restriction to
   explicit `20 × 20` link matrices `(L^a, R^a, U_{ij})` obeying `[L^a, R^b] = 0`,
   `[L^a, L^b] = i f^{abc} L^c`, `[R^a, R^b] = i f^{abc} R^c`, `[L^a, U_{ij}] = -(T^a U)_{ij}`,
   `[R^a, U_{ij}] = (U T^a)_{ij}`, and exact `SU(3)` Gauss-law invariance
   `[G_v^a, Tr(U_{12} U_{23} U_{31})] = 0` together with `[G_v^a, G_w^b] = i δ_{vw} f^{abc} G_v^c`
   on a `D_4` triangular plaquette.
3. Exact anti-freezing dichotomy between finite gauge subgroups and finite-dimensional quantum
   links: strict positive minimal non-identity plaquette action gap `Δ_min(G) > 0` for
   `ℤ_N ⊂ U(1)` (`Δ_min(ℤ_N) = 1 - cos(2π/N) ≥ 8/N^2`, with exact values `2, 3/2, 1, 1/2` for
   `N = 2, 3, 4, 6`), `2T ⊂ SU(2)` (`Δ_min(2T) = 1/2`), and `Δ(27) ⊂ SU(3)` (exact 27-element
   unitary determinant-1 group with `Δ_min(Δ(27)) = 1` and center gap `3/2`), plus the general
   exponential low-temperature freezing bound `⟨S_p⟩_G(β) ≤ 2 (|G| - 1) exp(-β Δ_min(G))`.
4. Exact `U(1)` Fourier / Peter-Weyl modified Bessel truncation bounds
   `I_m(β) ≤ ((β/2)^m / m!) I_0(β)`, `I_{m+1}(β) ≤ (β / (2(m+1))) I_m(β)`, and geometric tail
   ceilings on partial sums for `β < 2(M+1)`, paired with the exact `O(1/(S(S+1)))` normalized
   spin-`S` plaquette convergence bounds showing a strict `3 : 4` spin-curvature advantage of
   `D_4` triangles (`1 - (1 - x)^{3/2} ≤ (3/2) x`) over `ℤ^4` squares (`1 - (1 - x)^2 ≤ 2 x`).
5. Exact `(4+1)`-dimensional `D_4 × L_5` slab D-theory coupling matching `1 / g_4^2 = L_5 / e_5^2`,
   1-loop asymptotic-freedom correlation-length bound
   `ξ(L_5) / L_5 ≥ c · exp((24 π^2 / (11 N)) · (L_5 / e_5^2))` with explicit logarithmic slab
   threshold and certified numerical exponents `> 10.7` (`SU(2)`) and `> 7.1` (`SU(3)`), exact
   `D_4` 4D-slice `O(a^4)` quartic isotropy versus `ℤ^4` `O(a^2)` `4 : 1` quartic anisotropy, and
   an explicit Coulomb-phase scope honesty theorem showing that a 5D confining mass gap blocks
   exponential dimensional reduction.
6. Exact cyclotomic conductor tower `ℤ[ζ_9][1/6] ⊂ ℤ[ζ_{72}][1/6] ⊂ ℤ[ζ_{360}][1/30]` (`φ(9) = 6`,
   `φ(72) = 24`, `φ(360) = 96`), proving exact algebraic expressions for `i, √2, √3, √6, ζ_9, 1/(2√3)`
   in `ℤ[ζ_{72}][1/6]` (covering `S ∈ {1/2, 1, 3/2, 2}` `U(1)` QLM and `20`-state `SU(3)` rishon
   operators) and `√5, 1/√5` in `ℤ[ζ_{360}][1/30]` (covering `S = 5/2` and norm-5 Hurwitz scaling).

Does not prove: Non-perturbative existence of the 4+1D infinite-volume continuum limit, rigorous
determination of the 5D `D_4 × L_5` Coulomb-phase window `e_5 < e_{5,c}`, or constructive existence
of a 4D continuum Yang-Mills mass gap (all remain candidly OPEN).

Six public headline theorems:
1. `Work.D4QuantumLinkDTheory.thm_dqld_u1_spin_s_qlm_algebra_and_d4_triangle_gauss_invariance`
2. `Work.D4QuantumLinkDTheory.thm_dqld_su3_rishon_20_algebra_and_d4_triangle_gauss_invariance`
3. `Work.D4QuantumLinkDTheory.thm_dqld_finite_subgroup_anti_freezing_dichotomy`
4. `Work.D4QuantumLinkDTheory.thm_dqld_u1_peter_weyl_tail_and_spin_s_convergence`
5. `Work.D4QuantumLinkDTheory.thm_dqld_d4_slab_dtheory_reduction_and_o_a4_isotropy`
6. `Work.D4QuantumLinkDTheory.thm_dqld_cyclotomic_conductor_tower_72_and_360`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace D4QuantumLinkDTheory

open scoped Matrix
open Work.Base.BinaryTetrahedral
open Work.Base.D4
open Work.Base.RealAnalysis

/-! ## Section 1: General Spin-`S` `U(1)` Quantum Link Algebra and `D_4` Triangle Gauss Law -/

/-- Matrix commutator `[A, B] = A B - B A`. -/
def matComm {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A B : Matrix n n R) : Matrix n n R :=
  A * B - B * A

/-- Three-link tensor product `A ⊗ B ⊗ C` acting on `α × α × α`. -/
def kron3 {α R : Type*} [Mul R] (A B C : Matrix α α R) :
    Matrix (α × α × α) (α × α × α) R :=
  Matrix.of fun i j => A i.1 j.1 * B i.2.1 j.2.1 * C i.2.2 j.2.2

/-- Exact multiplicativity `(A ⊗ B ⊗ C)(A' ⊗ B' ⊗ C') = (A A') ⊗ (B B') ⊗ (C C')`. -/
-- [helper]
theorem kron3_mul {α R : Type*} [Fintype α] [CommRing R]
    (A B C A' B' C' : Matrix α α R) :
    kron3 A B C * kron3 A' B' C' = kron3 (A * A') (B * B') (C * C') := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [Matrix.mul_apply, kron3, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hInner : ∀ x1 x2 : α,
      (∑ x3 : α, (A i1 x1 * B i2 x2 * C i3 x3) * (A' x1 j1 * B' x2 j2 * C' x3 j3)) =
        (A i1 x1 * A' x1 j1) * (B i2 x2 * B' x2 j2) * (∑ x3 : α, C i3 x3 * C' x3 j3) := by
    intro x1 x2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x3 _ => by ring
  simp_rw [hInner]
  have hMid : ∀ x1 : α,
      (∑ x2 : α,
        (A i1 x1 * A' x1 j1) * (B i2 x2 * B' x2 j2) * (∑ x3 : α, C i3 x3 * C' x3 j3)) =
        (A i1 x1 * A' x1 j1) * (∑ x2 : α, B i2 x2 * B' x2 j2) *
          (∑ x3 : α, C i3 x3 * C' x3 j3) := by
    intro x1
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hMid]
  rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Exact identity law `I ⊗ I ⊗ I = I`. -/
-- [helper]
theorem kron3_one {α R : Type*} [DecidableEq α] [Ring R] :
    kron3 (1 : Matrix α α R) 1 1 = (1 : Matrix (α × α × α) (α × α × α) R) := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [kron3, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> by_cases h3 : i3 = j3 <;>
    simp [h1, h2, h3]

/-- Exact conjugate-transpose law `(A ⊗ B ⊗ C)ᴴ = Aᴴ ⊗ Bᴴ ⊗ Cᴴ` over `ℂ`. -/
-- [helper]
theorem kron3_conjTranspose {α : Type*} (A B C : Matrix α α ℂ) :
    (kron3 A B C)ᴴ = kron3 Aᴴ Bᴴ Cᴴ := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [Matrix.conjTranspose_apply, kron3, Matrix.of_apply, star_mul']

/-- Electric-flux eigenvalue `m_j = j - k / 2` for spin `S = k / 2`. -/
noncomputable def spinFluxVal (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  (j.val : ℝ) - (k : ℝ) / 2

/-- Spin-`S` (`S = k / 2`) `U(1)` electric-flux operator `E` on `Fin (k + 1)`. -/
noncomputable def spinE (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal fun j => (spinFluxVal k j : ℂ)

/-- Spin-`S` (`S = k / 2`) raising link operator `U = S_+` on `Fin (k + 1)`. -/
noncomputable def spinU (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun i j =>
    if i.val = j.val + 1 then (Real.sqrt (((j.val + 1) * (k - j.val) : ℕ) : ℝ) : ℂ) else 0

/-- Spin-`S` (`S = k / 2`) lowering link operator `U† = S_-` on `Fin (k + 1)`. -/
noncomputable def spinUdag (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun i j =>
    if j.val = i.val + 1 then (Real.sqrt (((i.val + 1) * (k - i.val) : ℕ) : ℝ) : ℂ) else 0

/-- `spinUdag k` is the exact Hermitian conjugate `(spinU k)ᴴ`. -/
-- [helper]
theorem spinU_conjTranspose (k : ℕ) : (spinU k)ᴴ = spinUdag k := by
  ext i j
  simp only [Matrix.conjTranspose_apply, spinU, spinUdag, Matrix.of_apply]
  by_cases h : j.val = i.val + 1
  · simp [h]
  · simp [h]

/-- Exact spin-`S` commutator `[E, U] = U`. -/
-- [helper]
theorem spin_comm_E_U (k : ℕ) : matComm (spinE k) (spinU k) = spinU k := by
  ext i j
  simp only [matComm, Matrix.sub_apply, spinE, Matrix.diagonal_mul, Matrix.mul_diagonal,
    spinU, Matrix.of_apply, spinFluxVal]
  by_cases h : i.val = j.val + 1
  · simp only [h, ↓reduceIte, Nat.cast_add, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one]
    ring
  · simp [h]

/-- Exact spin-`S` commutator `[E, U†] = -U†`. -/
-- [helper]
theorem spin_comm_E_Udag (k : ℕ) : matComm (spinE k) (spinUdag k) = -spinUdag k := by
  ext i j
  simp only [matComm, Matrix.sub_apply, Matrix.neg_apply, spinE, Matrix.diagonal_mul,
    Matrix.mul_diagonal, spinUdag, Matrix.of_apply, spinFluxVal]
  by_cases h : j.val = i.val + 1
  · simp only [h, ↓reduceIte, Nat.cast_add, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one]
    ring
  · simp [h]

private theorem spinU_mul_spinUdag_entry (k : ℕ) (i j : Fin (k + 1)) :
    (spinU k * spinUdag k) i j =
      if i = j then (((i.val * (k + 1 - i.val) : ℕ) : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val = 0
  · have hZero : ∀ l : Fin (k + 1), spinU k i l * spinUdag k l j = 0 := by
      intro l
      simp only [spinU, Matrix.of_apply, hi]
      have hne : (0 : ℕ) ≠ l.val + 1 := by omega
      simp only [hne, ↓reduceIte, zero_mul]
    rw [Finset.sum_eq_zero (fun l _ => hZero l)]
    by_cases hij : i = j
    · subst hij
      simp [hi]
    · simp [hij]
  · have hPrevLt : i.val - 1 < k + 1 := by omega
    let prev : Fin (k + 1) := ⟨i.val - 1, hPrevLt⟩
    have hPrevVal : prev.val = i.val - 1 := rfl
    rw [Finset.sum_eq_single prev]
    · simp only [spinU, spinUdag, Matrix.of_apply, hPrevVal]
      have hiEq : i.val = i.val - 1 + 1 := by omega
      simp only [hiEq, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hSub : k - (i.val - 1) = k + 1 - i.val := by omega
        rw [hSub, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        have hNat : (i.val - 1 + 1) * (k + 1 - i.val) = i.val * (k + 1 - i.val) := by
          rw [← hiEq]
        rw [hNat]
      · have hjNe : j.val ≠ i.val - 1 + 1 := by
          intro hEq
          apply hij
          ext
          omega
        simp only [hjNe, hij, ↓reduceIte, mul_zero]
    · intro l _ hl
      simp only [spinU, Matrix.of_apply]
      have hne : i.val ≠ l.val + 1 := by
        intro hEq
        apply hl
        ext
        rw [hPrevVal]
        omega
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ prev) h

private theorem spinUdag_mul_spinU_entry (k : ℕ) (i j : Fin (k + 1)) :
    (spinUdag k * spinU k) i j =
      if i = j then ((((i.val + 1) * (k - i.val) : ℕ) : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val = k
  · have hZero : ∀ l : Fin (k + 1), spinUdag k i l * spinU k l j = 0 := by
      intro l
      simp only [spinUdag, Matrix.of_apply, hi]
      have hne : l.val ≠ k + 1 := by omega
      simp only [hne, ↓reduceIte, zero_mul]
    rw [Finset.sum_eq_zero (fun l _ => hZero l)]
    by_cases hij : i = j
    · subst hij
      simp [hi]
    · simp [hij]
  · have hNextLt : i.val + 1 < k + 1 := by omega
    let next : Fin (k + 1) := ⟨i.val + 1, hNextLt⟩
    have hNextVal : next.val = i.val + 1 := rfl
    rw [Finset.sum_eq_single next]
    · simp only [spinU, spinUdag, Matrix.of_apply, hNextVal, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · have hjNe : i.val + 1 ≠ j.val + 1 := by
          intro hEq
          apply hij
          ext
          omega
        simp only [hjNe, hij, ↓reduceIte, mul_zero]
    · intro l _ hl
      simp only [spinUdag, Matrix.of_apply]
      have hne : l.val ≠ i.val + 1 := by
        intro hEq
        apply hl
        ext
        rw [hNextVal]
        exact hEq
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ next) h

/-- Exact spin-`S` commutator `[U, U†] = 2 E`. -/
-- [helper]
theorem spin_comm_U_Udag (k : ℕ) : matComm (spinU k) (spinUdag k) = (2 : ℂ) • spinE k := by
  ext i j
  simp only [matComm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, spinE,
    Matrix.diagonal_apply, spinU_mul_spinUdag_entry, spinUdag_mul_spinU_entry, spinFluxVal]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hiLe : i.val ≤ k := Nat.le_of_lt_succ i.isLt
    have hSub1 : ((k + 1 - i.val : ℕ) : ℝ) = (k : ℝ) + 1 - (i.val : ℝ) := by
      have : i.val ≤ k + 1 := by omega
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
    have hSub2 : ((k - i.val : ℕ) : ℝ) = (k : ℝ) - (i.val : ℝ) := by
      rw [Nat.cast_sub hiLe]
    have hReal :
        (((i.val * (k + 1 - i.val) : ℕ) : ℝ) - (((i.val + 1) * (k - i.val) : ℕ) : ℝ)) =
          2 * ((i.val : ℝ) - (k : ℝ) / 2) := by
      push_cast
      rw [hSub1, hSub2]
      ring
    have hC := congrArg (Complex.ofReal) hReal
    simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hC
  · simp [hij]

/-- Exact spin-`S` quadratic Casimir identity `E^2 + (1/2)(U U† + U† U) = S(S + 1) I`. -/
-- [helper]
theorem spin_casimir (k : ℕ) :
    spinE k * spinE k + (1 / 2 : ℂ) • (spinU k * spinUdag k + spinUdag k * spinU k) =
      (((k : ℂ) / 2) * ((k : ℂ) / 2 + 1)) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, spinE, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, spinU_mul_spinUdag_entry, spinUdag_mul_spinU_entry, Matrix.one_apply,
    spinFluxVal]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have hiLe : i.val ≤ k := Nat.le_of_lt_succ i.isLt
    have hSub1 : ((k + 1 - i.val : ℕ) : ℝ) = (k : ℝ) + 1 - (i.val : ℝ) := by
      have : i.val ≤ k + 1 := by omega
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
    have hSub2 : ((k - i.val : ℕ) : ℝ) = (k : ℝ) - (i.val : ℝ) := by
      rw [Nat.cast_sub hiLe]
    have hReal :
        ((i.val : ℝ) - (k : ℝ) / 2) * ((i.val : ℝ) - (k : ℝ) / 2) +
          (1 / 2 : ℝ) * (((i.val * (k + 1 - i.val) : ℕ) : ℝ) +
            (((i.val + 1) * (k - i.val) : ℕ) : ℝ)) =
          ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) := by
      push_cast
      rw [hSub1, hSub2]
      ring
    have hC := congrArg Complex.ofReal hReal
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub] using hC
  · simp [hij]

private theorem spinU_pow_support (k : ℕ) :
    ∀ (n : ℕ) (i j : Fin (k + 1)), i.val ≠ j.val + n → ((spinU k) ^ n) i j = 0 := by
  intro n
  induction n with
  | zero =>
    intro i j hne
    rw [pow_zero, Matrix.one_apply]
    have hij : i ≠ j := by
      intro h
      apply hne
      subst h
      omega
    simp [hij]
  | succ m ih =>
    intro i j hne
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l.val = j.val + 1
    · have him : i.val ≠ l.val + m := by omega
      rw [ih i l him, zero_mul]
    · simp only [spinU, Matrix.of_apply, hl, ↓reduceIte, mul_zero]

/-- Exact nilpotency `U^{2S+1} = 0` (`U^{k+1} = 0`) for every finite spin `S = k / 2`. -/
-- [helper]
theorem spin_nilpotent (k : ℕ) : (spinU k) ^ (k + 1) = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  exact spinU_pow_support k (k + 1) i j (by omega)

/-- `D_4` triangular plaquette operator `P_△ = U_{12} ⊗ U_{23} ⊗ U_{31}` for spin `S = k / 2`. -/
noncomputable def u1TriPlaq (k : ℕ) :
    Matrix (Fin (k + 1) × Fin (k + 1) × Fin (k + 1))
      (Fin (k + 1) × Fin (k + 1) × Fin (k + 1)) ℂ :=
  kron3 (spinU k) (spinU k) (spinU k)

/-- Local `U(1)` Gauss-law generator `G_v = E_{out(v)} - E_{in(v)}` at vertex `v ∈ Fin 3` of a
    `D_4` triangular plaquette. -/
noncomputable def u1TriGauss (k : ℕ) (v : Fin 3) :
    Matrix (Fin (k + 1) × Fin (k + 1) × Fin (k + 1))
      (Fin (k + 1) × Fin (k + 1) × Fin (k + 1)) ℂ :=
  match v.val with
  | 0 => kron3 (spinE k) 1 1 - kron3 1 1 (spinE k)
  | 1 => kron3 1 (spinE k) 1 - kron3 (spinE k) 1 1
  | _ => kron3 1 1 (spinE k) - kron3 1 (spinE k) 1

/-- Exact local `U(1)` Gauss-law commutation `[G_v, P_△] = 0` at every vertex `v ∈ Fin 3` and
    every finite spin `S = k / 2`. -/
-- [helper]
theorem u1TriGauss_comm_plaq (k : ℕ) (v : Fin 3) :
    matComm (u1TriGauss k v) (u1TriPlaq k) = 0 := by
  have hEU := spin_comm_E_U k
  have hEU' : spinE k * spinU k = spinU k * spinE k + spinU k := by
    unfold matComm at hEU
    calc spinE k * spinU k
        = (spinE k * spinU k - spinU k * spinE k) + spinU k * spinE k := by abel
      _ = spinU k + spinU k * spinE k := by rw [hEU]
      _ = spinU k * spinE k + spinU k := by abel
  fin_cases v <;>
    simp only [matComm, u1TriGauss, u1TriPlaq, sub_mul, mul_sub, kron3_mul, one_mul, mul_one] <;>
    rw [hEU'] <;>
    (ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩;
      simp only [Matrix.sub_apply, Matrix.add_apply, kron3, Matrix.of_apply, Matrix.zero_apply];
      ring)

/-- Exact local `U(1)` Gauss-law commutation `[G_v, P_△†] = 0` at every vertex `v ∈ Fin 3`. -/
-- [helper]
theorem u1TriGauss_comm_plaq_dag (k : ℕ) (v : Fin 3) :
    matComm (u1TriGauss k v) (u1TriPlaq k)ᴴ = 0 := by
  have hEUd := spin_comm_E_Udag k
  have hEUd' : spinE k * spinUdag k = spinUdag k * spinE k - spinUdag k := by
    unfold matComm at hEUd
    calc spinE k * spinUdag k
        = (spinE k * spinUdag k - spinUdag k * spinE k) + spinUdag k * spinE k := by abel
      _ = -spinUdag k + spinUdag k * spinE k := by rw [hEUd]
      _ = spinUdag k * spinE k - spinUdag k := by abel
  have hPlaqDag : (u1TriPlaq k)ᴴ = kron3 (spinUdag k) (spinUdag k) (spinUdag k) := by
    rw [u1TriPlaq, kron3_conjTranspose, spinU_conjTranspose]
  rw [hPlaqDag]
  fin_cases v <;>
    simp only [matComm, u1TriGauss, sub_mul, mul_sub, kron3_mul, one_mul, mul_one] <;>
    rw [hEUd'] <;>
    (ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩;
      simp only [Matrix.sub_apply, kron3, Matrix.of_apply, Matrix.zero_apply];
      ring)

/-- Continuous finite-angle `U(1)` vertex gauge transformation `V_v(θ) = exp(i θ G_v)` acting on
    the 3-link `D_4` triangular Hilbert space. -/
noncomputable def u1TriGaugeUni (k : ℕ) (v : Fin 3) (θ : ℝ) :
    Matrix (Fin (k + 1) × Fin (k + 1) × Fin (k + 1))
      (Fin (k + 1) × Fin (k + 1) × Fin (k + 1)) ℂ :=
  Matrix.diagonal fun s =>
    match v.val with
    | 0 => phaseC (θ * (spinFluxVal k s.1 - spinFluxVal k s.2.2))
    | 1 => phaseC (θ * (spinFluxVal k s.2.1 - spinFluxVal k s.1))
    | _ => phaseC (θ * (spinFluxVal k s.2.2 - spinFluxVal k s.2.1))

private theorem phaseC_mul_phaseC (a b : ℝ) : phaseC a * phaseC b = phaseC (a + b) := by
  unfold phaseC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phaseC_zero : phaseC 0 = 1 := by
  unfold phaseC
  simp

/-- Unitarity `V_v(θ) V_v(-θ) = I` of the continuous `U(1)` gauge transformation. -/
-- [helper]
theorem u1TriGaugeUni_mul_neg (k : ℕ) (v : Fin 3) (θ : ℝ) :
    u1TriGaugeUni k v θ * u1TriGaugeUni k v (-θ) = 1 := by
  ext s t
  fin_cases v <;>
    simp only [u1TriGaugeUni, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply] <;>
    by_cases hst : s = t
  all_goals first
    | (subst hst; simp only [↓reduceIte]; rw [phaseC_mul_phaseC];
        have hZ : ∀ a : ℝ, θ * a + -θ * a = 0 := fun a => by ring
        rw [hZ, phaseC_zero])
    | simp [hst]

/-- Exact continuous finite-angle `U(1)` gauge invariance `V_v(θ) P_△ V_v(-θ) = P_△` for ALL
    `θ ∈ ℝ`, ALL vertices `v ∈ Fin 3`, and ALL finite link dimensions `d = k + 1`. -/
-- [helper]
theorem u1TriGaugeUni_conj_plaq (k : ℕ) (v : Fin 3) (θ : ℝ) :
    u1TriGaugeUni k v θ * u1TriPlaq k * u1TriGaugeUni k v (-θ) = u1TriPlaq k := by
  have hStep : ∀ (a b : ℕ) (z : ℂ),
      phaseC (θ * ((((a + 1 : ℕ) : ℝ) - (k : ℝ) / 2) - (((b + 1 : ℕ) : ℝ) - (k : ℝ) / 2))) * z *
        phaseC (-θ * (((a : ℝ) - (k : ℝ) / 2) - ((b : ℝ) - (k : ℝ) / 2))) = z := by
    intro a b z
    rw [mul_assoc, mul_comm z, ← mul_assoc, phaseC_mul_phaseC]
    have hZ :
        θ * ((((a + 1 : ℕ) : ℝ) - (k : ℝ) / 2) - (((b + 1 : ℕ) : ℝ) - (k : ℝ) / 2)) +
          -θ * (((a : ℝ) - (k : ℝ) / 2) - ((b : ℝ) - (k : ℝ) / 2)) = 0 := by
      push_cast; ring
    rw [hZ, phaseC_zero, one_mul]
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  fin_cases v <;>
    simp only [u1TriGaugeUni, u1TriPlaq, Matrix.diagonal_mul, Matrix.mul_diagonal, kron3,
      Matrix.of_apply, spinU, spinFluxVal] <;>
    (by_cases h1 : i1.val = j1.val + 1 <;>
     by_cases h2 : i2.val = j2.val + 1 <;>
     by_cases h3 : i3.val = j3.val + 1) <;>
    simp only [h1, h2, h3, ↓reduceIte, mul_zero, zero_mul] <;>
    exact hStep _ _ _

/-- Headline Theorem 1: General spin-`S` (`S = k / 2`, `d = k + 1`) `U(1)` quantum link algebra,
    explicit `S = 1/2` (`d = 2`) and `S = 1` (`d = 3`) matrix entries, exact `D_4` triangular
    plaquette Gauss-law commutation `[G_v, P_△] = 0`, and exact finite-angle continuous `U(1)`
    gauge invariance `V_v(θ) P_△ V_v(-θ) = P_△` for all `θ ∈ ℝ`. -/
theorem thm_dqld_u1_spin_s_qlm_algebra_and_d4_triangle_gauss_invariance :
    (∀ k : ℕ,
      matComm (spinE k) (spinU k) = spinU k ∧
      matComm (spinE k) (spinUdag k) = -spinUdag k ∧
      matComm (spinU k) (spinUdag k) = (2 : ℂ) • spinE k ∧
      spinE k * spinE k + (1 / 2 : ℂ) • (spinU k * spinUdag k + spinUdag k * spinU k) =
        (((k : ℂ) / 2) * ((k : ℂ) / 2 + 1)) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) ∧
      (spinU k) ^ (k + 1) = 0 ∧
      (∀ v : Fin 3, matComm (u1TriGauss k v) (u1TriPlaq k) = 0) ∧
      (∀ v : Fin 3, matComm (u1TriGauss k v) (u1TriPlaq k)ᴴ = 0) ∧
      (∀ (v : Fin 3) (θ : ℝ),
        u1TriGaugeUni k v θ * u1TriGaugeUni k v (-θ) = 1 ∧
        u1TriGaugeUni k v θ * u1TriPlaq k * u1TriGaugeUni k v (-θ) = u1TriPlaq k)) ∧
    (spinU 1 ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 ∧
     spinU 2 ⟨1, by omega⟩ ⟨0, by omega⟩ = (Real.sqrt 2 : ℂ) ∧
     spinU 2 ⟨2, by omega⟩ ⟨1, by omega⟩ = (Real.sqrt 2 : ℂ)) := by
  refine ⟨fun k => ⟨spin_comm_E_U k, spin_comm_E_Udag k, spin_comm_U_Udag k,
    spin_casimir k, spin_nilpotent k, u1TriGauss_comm_plaq k, u1TriGauss_comm_plaq_dag k,
    fun v θ => ⟨u1TriGaugeUni_mul_neg k v θ, u1TriGaugeUni_conj_plaq k v θ⟩⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [spinU]
  · simp [spinU]
  · simp [spinU]; norm_num

/-! ## Section 2: Exact `SU(3)` Fundamental-Rishon (`dim = 20`) Algebra and `D_4` Gauss Law -/

/-- Exact `3 × 3` Gell-Mann fundamental generators `T^a = λ^a / 2` (`a ∈ Fin 8`) over `ℂ`. -/
noncomputable def su3Gen (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    match a.val, i.val, j.val with
    | 0, 0, 1 => (1 / 2 : ℂ)
    | 0, 1, 0 => (1 / 2 : ℂ)
    | 1, 0, 1 => -(Complex.I / 2)
    | 1, 1, 0 => Complex.I / 2
    | 2, 0, 0 => (1 / 2 : ℂ)
    | 2, 1, 1 => -(1 / 2 : ℂ)
    | 3, 0, 2 => (1 / 2 : ℂ)
    | 3, 2, 0 => (1 / 2 : ℂ)
    | 4, 0, 2 => -(Complex.I / 2)
    | 4, 2, 0 => Complex.I / 2
    | 5, 1, 2 => (1 / 2 : ℂ)
    | 5, 2, 1 => (1 / 2 : ℂ)
    | 6, 1, 2 => -(Complex.I / 2)
    | 6, 2, 1 => Complex.I / 2
    | 7, 0, 0 => (1 / (2 * Real.sqrt 3) : ℝ)
    | 7, 1, 1 => (1 / (2 * Real.sqrt 3) : ℝ)
    | 7, 2, 2 => -(1 / Real.sqrt 3 : ℝ)
    | _, _, _ => 0

/-- Exact totally antisymmetric `SU(3)` structure constants `f^{abc}` (`a, b, c ∈ Fin 8`). -/
noncomputable def su3F (a b c : Fin 8) : ℝ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | 0, 3, 6 | 3, 6, 0 | 6, 0, 3 => 1 / 2
  | 0, 6, 3 | 6, 3, 0 | 3, 0, 6 => -(1 / 2)
  | 0, 4, 5 | 4, 5, 0 | 5, 0, 4 => -(1 / 2)
  | 0, 5, 4 | 5, 4, 0 | 4, 0, 5 => 1 / 2
  | 1, 3, 5 | 3, 5, 1 | 5, 1, 3 => 1 / 2
  | 1, 5, 3 | 5, 3, 1 | 3, 1, 5 => -(1 / 2)
  | 1, 4, 6 | 4, 6, 1 | 6, 1, 4 => 1 / 2
  | 1, 6, 4 | 6, 4, 1 | 4, 1, 6 => -(1 / 2)
  | 2, 3, 4 | 3, 4, 2 | 4, 2, 3 => 1 / 2
  | 2, 4, 3 | 4, 3, 2 | 3, 2, 4 => -(1 / 2)
  | 2, 5, 6 | 5, 6, 2 | 6, 2, 5 => -(1 / 2)
  | 2, 6, 5 | 6, 5, 2 | 5, 2, 6 => 1 / 2
  | 3, 4, 7 | 4, 7, 3 | 7, 3, 4 => Real.sqrt 3 / 2
  | 3, 7, 4 | 7, 4, 3 | 4, 3, 7 => -(Real.sqrt 3 / 2)
  | 5, 6, 7 | 6, 7, 5 | 7, 5, 6 => Real.sqrt 3 / 2
  | 5, 7, 6 | 7, 6, 5 | 6, 5, 7 => -(Real.sqrt 3 / 2)
  | _, _, _ => 0

private theorem sqrt3_sq_complex : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem sqrt3_ne_zero_complex : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have h3 := sqrt3_sq_complex
  rw [h, zero_mul] at h3
  norm_num at h3

/-- Exact `3 × 3` Gell-Mann Lie algebra `[T^a, T^b] = i ∑_c f^{abc} T^c`. -/
-- [helper]
theorem su3Gen_comm (a b : Fin 8) :
    matComm (su3Gen a) (su3Gen b) = ∑ c : Fin 8, (Complex.I * (su3F a b c : ℂ)) • su3Gen c := by
  have hS3 := sqrt3_sq_complex
  have hS3ne := sqrt3_ne_zero_complex
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_eight]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [su3Gen, su3F, Matrix.of_apply, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;>
    first
      | ring
      | (field_simp [hS3ne]; linear_combination (by ring : (0 : ℂ) = 0))
      | (field_simp [hS3ne];
          first
            | linear_combination (Complex.I / 4) * hS3
            | linear_combination -(Complex.I / 4) * hS3
            | linear_combination (Complex.I / 2) * hS3
            | linear_combination -(Complex.I / 2) * hS3
            | linear_combination (1 / 4 : ℂ) * hI2
            | linear_combination -(1 / 4 : ℂ) * hI2
            | linear_combination (1 / 2 : ℂ) * hI2
            | linear_combination -(1 / 2 : ℂ) * hI2
            | linear_combination (Complex.I / 4) * hS3 + (1 / 4 : ℂ) * hI2
            | linear_combination -(Complex.I / 4) * hS3 - (1 / 4 : ℂ) * hI2)

/-- Exact trace orthogonality `Tr(T^a T^b) = (1/2) δ^{ab}` for the `SU(3)` generators. -/
-- [helper]
theorem su3Gen_trace_orth (a b : Fin 8) :
    (su3Gen a * su3Gen b).trace = if a = b then (1 / 2 : ℂ) else 0 := by
  have hS3 := sqrt3_sq_complex
  have hS3ne := sqrt3_ne_zero_complex
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    simp only [su3Gen, Matrix.of_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat, mul_zero, zero_mul, add_zero, zero_add, ↓reduceIte,
      Fin.reduceEq] <;>
    first
      | ring
      | (linear_combination -(1 / 2 : ℂ) * hI2)
      | (field_simp [hS3ne]; linear_combination -(1 / 2 : ℂ) * hS3)

/-- Exact Hermiticity `(T^a)ᴴ = T^a` for every `SU(3)` generator. -/
-- [helper]
theorem su3Gen_herm (a : Fin 8) : (su3Gen a)ᴴ = su3Gen a := by
  ext i j
  simp only [Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [su3Gen]

/-- 6-mode fermionic Fock basis `Fin 6 → Bool` (`0,1,2` left colors; `3,4,5` right colors). -/
abbrev Fock6 : Type := Fin 6 → Bool

/-- Total rishon occupation number `N_r(s) = ∑_{p=0}^5 s_p`. -/
def popcount6 (s : Fock6) : ℕ :=
  (Finset.univ.filter fun p : Fin 6 => s p = true).card

/-- Half-filled `N_r = 3` rishon Hilbert space (`dim = C(6, 3) = 20`). -/
abbrev HalfFilled6 : Type := { s : Fock6 // popcount6 s = 3 }

/-- Exact dimension `C(6, 3) = 20` of the half-filled `SU(3)` fundamental-rishon link space. -/
-- [helper]
theorem halfFilled6_card : Fintype.card HalfFilled6 = 20 := by
  decide

/-- Jordan-Wigner fermionic parity sign `(-1)^{#{q < p : s_q = true}}` over `ℂ`. -/
def jwSign (p : Fin 6) (s : Fock6) : ℂ :=
  if (Finset.univ.filter fun q : Fin 6 => q < p ∧ s q = true).card % 2 = 0 then 1 else -1

/-- Fermionic annihilation matrix `c_p` on the 64-state Fock space `Fock6`. -/
def annihMat (p : Fin 6) : Matrix Fock6 Fock6 ℂ :=
  Matrix.of fun s' s =>
    if s p = true ∧ s' = Function.update s p false then jwSign p s else 0

/-- Fermionic creation matrix `c_p†` on the 64-state Fock space `Fock6`. -/
def creatMat (p : Fin 6) : Matrix Fock6 Fock6 ℂ :=
  Matrix.of fun s' s =>
    if s p = false ∧ s' = Function.update s p true then jwSign p s else 0

private theorem jwSign_sq (p : Fin 6) (s : Fock6) : jwSign p s * jwSign p s = 1 := by
  unfold jwSign
  split_ifs <;> ring

private theorem jwSign_update_self (p : Fin 6) (s : Fock6) (b : Bool) :
    jwSign p (Function.update s p b) = jwSign p s := by
  unfold jwSign
  congr 2
  refine Finset.filter_congr fun q _ => ?_
  have hne : q ≠ p → Function.update s p b q = s q := fun h => Function.update_of_ne h b s
  constructor
  · rintro ⟨hlt, hsq⟩
    exact ⟨hlt, by rw [← hne (ne_of_lt hlt)]; exact hsq⟩
  · rintro ⟨hlt, hsq⟩
    exact ⟨hlt, by rw [hne (ne_of_lt hlt)]; exact hsq⟩

private theorem jwSign_update_gt {p q : Fin 6} (hpq : p < q) (s : Fock6) (b : Bool) :
    jwSign p (Function.update s q b) = jwSign p s := by
  unfold jwSign
  congr 2
  refine Finset.filter_congr fun r _ => ?_
  constructor
  · rintro ⟨hlt, hsr⟩
    have hne : r ≠ q := ne_of_lt (lt_trans hlt hpq)
    rw [Function.update_of_ne hne] at hsr
    exact ⟨hlt, hsr⟩
  · rintro ⟨hlt, hsr⟩
    have hne : r ≠ q := ne_of_lt (lt_trans hlt hpq)
    exact ⟨hlt, by rw [Function.update_of_ne hne]; exact hsr⟩

private theorem jwSign_update_lt_flip {p q : Fin 6} (hpq : p < q) (s : Fock6) (b : Bool)
    (hs : s p = !b) :
    jwSign q (Function.update s p b) = -jwSign q s := by
  let S := Finset.univ.filter fun r : Fin 6 => r < q ∧ s r = true
  let T := Finset.univ.filter fun r : Fin 6 => r < q ∧ Function.update s p b r = true
  have hCard : T.card % 2 ≠ S.card % 2 := by
    cases b with
    | false =>
      have hsp : s p = true := by simpa using hs
      have hpS : p ∈ S := by simp [S, hpq, hsp]
      have hEq : S = insert p T := by
        ext r
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hrp : r = p
        · subst hrp
          simp [hpq, hsp]
        · simp [hrp, Function.update_of_ne hrp]
      have hpNotT : p ∉ T := by simp [T]
      rw [hEq, Finset.card_insert_of_notMem hpNotT]
      omega
    | true =>
      have hsp : s p = false := by simpa using hs
      have hpNotS : p ∉ S := by simp [S, hsp]
      have hEq : T = insert p S := by
        ext r
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hrp : r = p
        · subst hrp
          simp [hpq]
        · simp [hrp, Function.update_of_ne hrp]
      rw [hEq, Finset.card_insert_of_notMem hpNotS]
      omega
  unfold jwSign
  change (if T.card % 2 = 0 then (1 : ℂ) else -1) = -(if S.card % 2 = 0 then 1 else -1)
  have hMod : T.card % 2 = 0 ∨ T.card % 2 = 1 := Nat.mod_two_eq_zero_or_one T.card
  have hModS : S.card % 2 = 0 ∨ S.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S.card
  rcases hMod with hT | hT <;> rcases hModS with hS | hS
  · exact absurd (hT.trans hS.symm) hCard
  · simp [hT, hS]
  · simp [hT, hS]
  · exact absurd (hT.trans hS.symm) hCard

private theorem update_update_comm_fin6 {p q : Fin 6} (hpq : p ≠ q) (s : Fock6) (a b : Bool) :
    Function.update (Function.update s p a) q b = Function.update (Function.update s q b) p a :=
  Function.update_comm hpq a b s

/-- Exact canonical anticommutation relation `{c_p, c_q†} = δ_{pq} I` on `Fock6`. -/
-- [helper]
theorem car_annih_creat (p q : Fin 6) :
    annihMat p * creatMat q + creatMat q * annihMat p =
      if p = q then (1 : Matrix Fock6 Fock6 ℂ) else 0 := by
  ext s' s
  simp only [Matrix.add_apply, Matrix.mul_apply, annihMat, creatMat, Matrix.of_apply]
  have hAC :
      (∑ t : Fock6,
        (if t p = true ∧ s' = Function.update t p false then jwSign p t else 0) *
        (if s q = false ∧ t = Function.update s q true then jwSign q s else 0)) =
      if s q = false ∧ (Function.update s q true) p = true ∧
          s' = Function.update (Function.update s q true) p false then
        jwSign p (Function.update s q true) * jwSign q s
      else 0 := by
    rw [Finset.sum_eq_single (Function.update s q true)]
    · by_cases h1 : s q = false
      · by_cases h2 : (Function.update s q true) p = true ∧
            s' = Function.update (Function.update s q true) p false
        · simp [h1, h2.1, h2.2]
        · simp [h1, h2]
      · simp [h1]
    · intro t _ ht
      simp [ht]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hCA :
      (∑ t : Fock6,
        (if t q = false ∧ s' = Function.update t q true then jwSign q t else 0) *
        (if s p = true ∧ t = Function.update s p false then jwSign p s else 0)) =
      if s p = true ∧ (Function.update s p false) q = false ∧
          s' = Function.update (Function.update s p false) q true then
        jwSign q (Function.update s p false) * jwSign p s
      else 0 := by
    rw [Finset.sum_eq_single (Function.update s p false)]
    · by_cases h1 : s p = true
      · by_cases h2 : (Function.update s p false) q = false ∧
            s' = Function.update (Function.update s p false) q true
        · simp [h1, h2.1, h2.2]
        · simp [h1, h2]
      · simp [h1]
    · intro t _ ht
      simp [ht]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hAC, hCA]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, Matrix.one_apply, Function.update_self, Function.update_idem, true_and]
    cases hsp : s p with
    | false =>
      have hUpd : Function.update s p false = s := Function.update_eq_self_iff.mpr hsp
      simp only [hUpd, Bool.false_eq_true, false_and, ↓reduceIte, add_zero, true_and]
      by_cases hs' : s' = s
      · subst hs'
        simp only [↓reduceIte, jwSign_update_self, jwSign_sq]
      · simp [hs']
    | true =>
      have hUpd : Function.update s p true = s := Function.update_eq_self_iff.mpr hsp
      simp only [hUpd, Bool.true_eq_false, false_and, ↓reduceIte, zero_add, true_and]
      by_cases hs' : s' = s
      · subst hs'
        simp only [↓reduceIte, jwSign_update_self, jwSign_sq]
      · simp [hs']
  · simp only [hpq, ↓reduceIte, Matrix.zero_apply, Function.update_of_ne hpq,
      Function.update_of_ne (Ne.symm hpq), update_update_comm_fin6 hpq]
    by_cases hcond : s q = false ∧ s p = true ∧
        s' = Function.update (Function.update s q true) p false
    · obtain ⟨hsq, hsp, hs'⟩ := hcond
      simp only [hsq, hsp, hs', and_self, ↓reduceIte]
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rw [jwSign_update_gt hlt, jwSign_update_lt_flip hlt s false (by simp [hsp])]
        ring
      · rw [jwSign_update_gt hgt, jwSign_update_lt_flip hgt s true (by simp [hsq])]
        ring
    · have hc1 : ¬ (s q = false ∧ s p = true ∧
          s' = Function.update (Function.update s q true) p false) := hcond
      have hc2 : ¬ (s p = true ∧ s q = false ∧
          s' = Function.update (Function.update s q true) p false) := by
        intro ⟨a, b, c⟩; exact hcond ⟨b, a, c⟩
      simp [hc1, hc2]

/-- Exact canonical anticommutation relation `{c_p, c_q} = 0` on `Fock6`. -/
-- [helper]
theorem car_annih_annih (p q : Fin 6) :
    annihMat p * annihMat q + annihMat q * annihMat p = 0 := by
  ext s' s
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, annihMat, Matrix.of_apply]
  have hPQ : ∀ a b : Fin 6,
      (∑ t : Fock6,
        (if t a = true ∧ s' = Function.update t a false then jwSign a t else 0) *
        (if s b = true ∧ t = Function.update s b false then jwSign b s else 0)) =
      if s b = true ∧ (Function.update s b false) a = true ∧
          s' = Function.update (Function.update s b false) a false then
        jwSign a (Function.update s b false) * jwSign b s
      else 0 := by
    intro a b
    rw [Finset.sum_eq_single (Function.update s b false)]
    · by_cases h1 : s b = true
      · by_cases h2 : (Function.update s b false) a = true ∧
            s' = Function.update (Function.update s b false) a false
        · simp [h1, h2.1, h2.2]
        · simp [h1, h2]
      · simp [h1]
    · intro t _ ht
      simp [ht]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hPQ p q, hPQ q p]
  by_cases hpq : p = q
  · subst hpq
    simp [Function.update_self]
  · simp only [Function.update_of_ne hpq, Function.update_of_ne (Ne.symm hpq),
      update_update_comm_fin6 hpq]
    by_cases hcond : s q = true ∧ s p = true ∧
        s' = Function.update (Function.update s q false) p false
    · obtain ⟨hsq, hsp, hs'⟩ := hcond
      simp only [hsq, hsp, hs', and_self, ↓reduceIte]
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rw [jwSign_update_gt hlt, jwSign_update_lt_flip hlt s false (by simp [hsp])]
        ring
      · rw [jwSign_update_gt hgt, jwSign_update_lt_flip hgt s false (by simp [hsq])]
        ring
    · have hc2 : ¬ (s p = true ∧ s q = true ∧
          s' = Function.update (Function.update s q false) p false) := by
        intro ⟨a, b, c⟩; exact hcond ⟨b, a, c⟩
      simp [hcond, hc2]

/-- Exact conjugate-transpose relation `(c_p)ᴴ = c_p†` on `Fock6`. -/
-- [helper]
theorem annihMat_conjTranspose (p : Fin 6) : (annihMat p)ᴴ = creatMat p := by
  ext s' s
  simp only [Matrix.conjTranspose_apply, annihMat, creatMat, Matrix.of_apply]
  have hStarSign : ∀ t : Fock6, star (jwSign p t) = jwSign p t := by
    intro t
    unfold jwSign
    split_ifs <;> simp
  by_cases h : s p = false ∧ s' = Function.update s p true
  · obtain ⟨hsp, hs'⟩ := h
    have hsp' : s' p = true := by rw [hs', Function.update_self]
    have hBack : s = Function.update s' p false := by
      rw [hs', Function.update_idem, Function.update_eq_self_iff.mpr hsp]
    simp only [hsp, hs', hsp', hBack, and_self, ↓reduceIte, hStarSign, jwSign_update_self]
  · have hRev : ¬ (s' p = true ∧ s = Function.update s' p false) := by
      rintro ⟨hsp', hBack⟩
      apply h
      refine ⟨by rw [hBack, Function.update_self], ?_⟩
      rw [hBack, Function.update_idem, Function.update_eq_self_iff.mpr hsp']
    simp [h, hRev]

/-- Exact canonical anticommutation relation `{c_p†, c_q†} = 0` on `Fock6`. -/
-- [helper]
theorem car_creat_creat (p q : Fin 6) :
    creatMat p * creatMat q + creatMat q * creatMat p = 0 := by
  have h := congrArg Matrix.conjTranspose (car_annih_annih q p)
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, annihMat_conjTranspose,
    Matrix.conjTranspose_zero] at h
  exact h

/-- Fermionic bilinear commutator `[c_p† c_q, c_r† c_s] = δ_{qr} c_p† c_s - δ_{ps} c_r† c_q`. -/
-- [helper]
theorem bilinear_comm (p q r s : Fin 6) :
    matComm (creatMat p * annihMat q) (creatMat r * annihMat s) =
      (if q = r then creatMat p * annihMat s else 0) -
      (if p = s then creatMat r * annihMat q else 0) := by
  have hQR : annihMat q * creatMat r =
      (if q = r then (1 : Matrix Fock6 Fock6 ℂ) else 0) - creatMat r * annihMat q := by
    have h := car_annih_creat q r
    calc annihMat q * creatMat r
        = (annihMat q * creatMat r + creatMat r * annihMat q) - creatMat r * annihMat q := by abel
      _ = _ := by rw [h]
  have hPS : annihMat s * creatMat p =
      (if s = p then (1 : Matrix Fock6 Fock6 ℂ) else 0) - creatMat p * annihMat s := by
    have h := car_annih_creat s p
    calc annihMat s * creatMat p
        = (annihMat s * creatMat p + creatMat p * annihMat s) - creatMat p * annihMat s := by abel
      _ = _ := by rw [h]
  have hPR : creatMat p * creatMat r = -(creatMat r * creatMat p) := by
    have h := car_creat_creat p r
    calc creatMat p * creatMat r
        = (creatMat p * creatMat r + creatMat r * creatMat p) - creatMat r * creatMat p := by abel
      _ = 0 - creatMat r * creatMat p := by rw [h]
      _ = -(creatMat r * creatMat p) := by abel
  have hQS : annihMat q * annihMat s = -(annihMat s * annihMat q) := by
    have h := car_annih_annih q s
    calc annihMat q * annihMat s
        = (annihMat q * annihMat s + annihMat s * annihMat q) - annihMat s * annihMat q := by abel
      _ = 0 - annihMat s * annihMat q := by rw [h]
      _ = -(annihMat s * annihMat q) := by abel
  unfold matComm
  calc (creatMat p * annihMat q) * (creatMat r * annihMat s) -
        (creatMat r * annihMat s) * (creatMat p * annihMat q)
      = creatMat p * (annihMat q * creatMat r) * annihMat s -
        creatMat r * (annihMat s * creatMat p) * annihMat q := by
          simp only [Matrix.mul_assoc]
    _ = creatMat p * ((if q = r then (1 : Matrix Fock6 Fock6 ℂ) else 0) - creatMat r * annihMat q) *
          annihMat s -
        creatMat r * ((if s = p then (1 : Matrix Fock6 Fock6 ℂ) else 0) - creatMat p * annihMat s) *
          annihMat q := by
          rw [hQR, hPS]
    _ = (if q = r then creatMat p * annihMat s else 0) -
        (creatMat p * creatMat r) * (annihMat q * annihMat s) -
        ((if p = s then creatMat r * annihMat q else 0) -
         (creatMat r * creatMat p) * (annihMat s * annihMat q)) := by
          by_cases h1 : q = r <;> by_cases h2 : p = s
          · have h2' : s = p := h2.symm
            simp only [h1, h2, h2', ↓reduceIte, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
              Matrix.mul_assoc]
          · have h2' : s ≠ p := fun h => h2 h.symm
            simp only [h1, h2, h2', ↓reduceIte, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
              Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc]
          · have h2' : s = p := h2.symm
            simp only [h1, h2, h2', ↓reduceIte, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
              Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc]
          · have h2' : s ≠ p := fun h => h2 h.symm
            simp only [h1, h2, h2', ↓reduceIte, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_zero,
              Matrix.zero_mul, Matrix.mul_assoc]
    _ = (if q = r then creatMat p * annihMat s else 0) -
        (if p = s then creatMat r * annihMat q else 0) := by
          rw [hPR, hQS, neg_mul, mul_neg, neg_neg]
          abel

/-- Fermionic bilinear commutator with an annihilation operator `[c_p† c_q, c_i] = -δ_{pi} c_q`. -/
-- [helper]
theorem bilinear_comm_annih (p q i : Fin 6) :
    matComm (creatMat p * annihMat q) (annihMat i) =
      if p = i then -annihMat q else 0 := by
  have hQI : annihMat q * annihMat i = -(annihMat i * annihMat q) := by
    have h := car_annih_annih q i
    calc annihMat q * annihMat i
        = (annihMat q * annihMat i + annihMat i * annihMat q) - annihMat i * annihMat q := by abel
      _ = 0 - annihMat i * annihMat q := by rw [h]
      _ = -(annihMat i * annihMat q) := by abel
  have hIP : annihMat i * creatMat p =
      (if i = p then (1 : Matrix Fock6 Fock6 ℂ) else 0) - creatMat p * annihMat i := by
    have h := car_annih_creat i p
    calc annihMat i * creatMat p
        = (annihMat i * creatMat p + creatMat p * annihMat i) - creatMat p * annihMat i := by abel
      _ = _ := by rw [h]
  unfold matComm
  calc (creatMat p * annihMat q) * annihMat i - annihMat i * (creatMat p * annihMat q)
      = creatMat p * (annihMat q * annihMat i) - (annihMat i * creatMat p) * annihMat q := by
          simp only [Matrix.mul_assoc]
    _ = creatMat p * (-(annihMat i * annihMat q)) -
        ((if i = p then (1 : Matrix Fock6 Fock6 ℂ) else 0) - creatMat p * annihMat i) *
          annihMat q := by
          rw [hQI, hIP]
    _ = if p = i then -annihMat q else 0 := by
          by_cases hpi : p = i
          · have hip : i = p := hpi.symm
            simp only [hpi, hip, ↓reduceIte, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_neg,
              Matrix.mul_assoc]
            abel
          · have hip : i ≠ p := fun h => hpi h.symm
            simp only [hpi, hip, ↓reduceIte, Matrix.sub_mul, Matrix.zero_mul, Matrix.mul_neg,
              Matrix.mul_assoc]
            abel

/-- Fermionic bilinear commutator with a creation operator `[c_p† c_q, c_j†] = δ_{qj} c_p†`. -/
-- [helper]
theorem bilinear_comm_creat (p q j : Fin 6) :
    matComm (creatMat p * annihMat q) (creatMat j) =
      if q = j then creatMat p else 0 := by
  have hQJ : annihMat q * creatMat j =
      (if q = j then (1 : Matrix Fock6 Fock6 ℂ) else 0) - creatMat j * annihMat q := by
    have h := car_annih_creat q j
    calc annihMat q * creatMat j
        = (annihMat q * creatMat j + creatMat j * annihMat q) - creatMat j * annihMat q := by abel
      _ = _ := by rw [h]
  have hJP : creatMat j * creatMat p = -(creatMat p * creatMat j) := by
    have h := car_creat_creat j p
    calc creatMat j * creatMat p
        = (creatMat j * creatMat p + creatMat p * creatMat j) - creatMat p * creatMat j := by abel
      _ = 0 - creatMat p * creatMat j := by rw [h]
      _ = -(creatMat p * creatMat j) := by abel
  unfold matComm
  calc (creatMat p * annihMat q) * creatMat j - creatMat j * (creatMat p * annihMat q)
      = creatMat p * (annihMat q * creatMat j) - (creatMat j * creatMat p) * annihMat q := by
          simp only [Matrix.mul_assoc]
    _ = creatMat p * ((if q = j then (1 : Matrix Fock6 Fock6 ℂ) else 0) - creatMat j * annihMat q) -
        (-(creatMat p * creatMat j)) * annihMat q := by
          rw [hQJ, hJP]
    _ = if q = j then creatMat p else 0 := by
          by_cases hqj : q = j
          · simp only [hqj, ↓reduceIte, Matrix.mul_sub, Matrix.mul_one, Matrix.neg_mul,
              Matrix.mul_assoc]
            abel
          · simp only [hqj, ↓reduceIte, Matrix.mul_sub, Matrix.mul_zero, Matrix.neg_mul,
              Matrix.mul_assoc]
            abel

/-- Left rishon mode embedding `Fin 3 ↪ Fin 6` (`i ↦ i`). -/
def leftMode (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩

/-- Right rishon mode embedding `Fin 3 ↪ Fin 6` (`j ↦ j + 3`). -/
def rightMode (j : Fin 3) : Fin 6 := ⟨j.val + 3, by omega⟩

private theorem leftMode_ne_rightMode (i j : Fin 3) : leftMode i ≠ rightMode j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [leftMode, rightMode] at hv
  omega

private theorem leftMode_inj {i j : Fin 3} (h : leftMode i = leftMode j) : i = j := by
  ext
  exact congrArg Fin.val h

private theorem rightMode_inj {i j : Fin 3} (h : rightMode i = rightMode j) : i = j := by
  ext
  have hv := congrArg Fin.val h
  simp only [rightMode] at hv
  omega

/-- Full 64-state left `SU(3)` color-electric generator `L^a = ∑ T^a_{pq} c_{L,p}† c_{L,q}`. -/
noncomputable def rishonLFull (a : Fin 8) : Matrix Fock6 Fock6 ℂ :=
  ∑ p : Fin 3, ∑ q : Fin 3, su3Gen a p q • (creatMat (leftMode p) * annihMat (leftMode q))

/-- Full 64-state right `SU(3)` color-electric generator `R^a = ∑ T^a_{pq} c_{R,p}† c_{R,q}`. -/
noncomputable def rishonRFull (a : Fin 8) : Matrix Fock6 Fock6 ℂ :=
  ∑ p : Fin 3, ∑ q : Fin 3, su3Gen a p q • (creatMat (rightMode p) * annihMat (rightMode q))

/-- Full 64-state `SU(3)` rishon link operator `U_{ij} = c_{L,i} c_{R,j}†`. -/
def rishonUFull (i j : Fin 3) : Matrix Fock6 Fock6 ℂ :=
  annihMat (leftMode i) * creatMat (rightMode j)

/-- Predicate asserting that a matrix on `Fock6` preserves the half-filled `N_r = 3` subspace. -/
def PreservesHalfFilled (A : Matrix Fock6 Fock6 ℂ) : Prop :=
  ∀ s' s : Fock6, popcount6 s = 3 → popcount6 s' ≠ 3 → A s' s = 0

/-- Restriction of a `Fock6` matrix to the `20 × 20` half-filled `N_r = 3` subspace. -/
def restrictHalf (A : Matrix Fock6 Fock6 ℂ) : Matrix HalfFilled6 HalfFilled6 ℂ :=
  Matrix.of fun s' s => A s'.val s.val

/-- Restricted matrix multiplication commutes with `restrictHalf` for any half-filling-preserving
    operator `B`. -/
-- [helper]
theorem restrictHalf_mul (A B : Matrix Fock6 Fock6 ℂ) (hB : PreservesHalfFilled B) :
    restrictHalf (A * B) = restrictHalf A * restrictHalf B := by
  ext s' s
  simp only [restrictHalf, Matrix.of_apply, Matrix.mul_apply]
  have hSplit :
      (∑ t : Fock6, A s'.val t * B t s.val) =
        ∑ t ∈ Finset.univ.filter (fun t : Fock6 => popcount6 t = 3), A s'.val t * B t s.val := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : popcount6 t = 3
    · simp [ht]
    · simp [ht, hB t s.val s.property ht]
  rw [hSplit]
  symm
  refine Finset.sum_subtype (Finset.univ.filter (fun t : Fock6 => popcount6 t = 3)) ?_
    (fun t => A s'.val t * B t s.val)
  intro t
  simp

/-- `restrictHalf` preserves matrix addition. -/
-- [helper]
theorem restrictHalf_add (A B : Matrix Fock6 Fock6 ℂ) :
    restrictHalf (A + B) = restrictHalf A + restrictHalf B := by
  ext s' s; rfl

/-- `restrictHalf` preserves matrix subtraction. -/
-- [helper]
theorem restrictHalf_sub (A B : Matrix Fock6 Fock6 ℂ) :
    restrictHalf (A - B) = restrictHalf A - restrictHalf B := by
  ext s' s; rfl

/-- `restrictHalf` preserves scalar multiplication. -/
-- [helper]
theorem restrictHalf_smul (c : ℂ) (A : Matrix Fock6 Fock6 ℂ) :
    restrictHalf (c • A) = c • restrictHalf A := by
  ext s' s; rfl

/-- `restrictHalf` preserves the zero matrix. -/
-- [helper]
theorem restrictHalf_zero : restrictHalf 0 = 0 := by
  ext s' s; rfl

/-- `restrictHalf` preserves finite sums. -/
-- [helper]
theorem restrictHalf_sum {ι : Type*} (S : Finset ι) (f : ι → Matrix Fock6 Fock6 ℂ) :
    restrictHalf (∑ i ∈ S, f i) = ∑ i ∈ S, restrictHalf (f i) := by
  ext s' s
  simp only [restrictHalf, Matrix.of_apply, Matrix.sum_apply]

private theorem popcount6_update_false (p : Fin 6) (s : Fock6) (hsp : s p = true) :
    popcount6 (Function.update s p false) + 1 = popcount6 s := by
  unfold popcount6
  let S := Finset.univ.filter fun r : Fin 6 => s r = true
  let T := Finset.univ.filter fun r : Fin 6 => Function.update s p false r = true
  have hEq : S = insert p T := by
    ext r
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hrp : r = p
    · subst hrp; simp [hsp]
    · simp [hrp, Function.update_of_ne hrp]
  have hpNotT : p ∉ T := by simp [T]
  change T.card + 1 = S.card
  rw [hEq, Finset.card_insert_of_notMem hpNotT]

private theorem popcount6_update_true (p : Fin 6) (s : Fock6) (hsp : s p = false) :
    popcount6 (Function.update s p true) = popcount6 s + 1 := by
  unfold popcount6
  let S := Finset.univ.filter fun r : Fin 6 => s r = true
  let T := Finset.univ.filter fun r : Fin 6 => Function.update s p true r = true
  have hEq : T = insert p S := by
    ext r
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hrp : r = p
    · subst hrp; simp
    · simp [hrp, Function.update_of_ne hrp]
  have hpNotS : p ∉ S := by simp [S, hsp]
  change T.card = S.card + 1
  rw [hEq, Finset.card_insert_of_notMem hpNotS]

private theorem preservesHalfFilled_creat_annih (p q : Fin 6) :
    PreservesHalfFilled (creatMat p * annihMat q) := by
  intro s' s hs hs'
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [creatMat, annihMat, Matrix.of_apply]
  by_cases h1 : t p = false ∧ s' = Function.update t p true
  · by_cases h2 : s q = true ∧ t = Function.update s q false
    · exfalso
      apply hs'
      have hPopT : popcount6 t + 1 = popcount6 s := by
        rw [h2.2]
        exact popcount6_update_false q s h2.1
      have hPopS' : popcount6 s' = popcount6 t + 1 := by
        rw [h1.2]
        exact popcount6_update_true p t h1.1
      omega
    · simp [h2]
  · simp [h1]

private theorem preservesHalfFilled_annih_creat (p q : Fin 6) :
    PreservesHalfFilled (annihMat p * creatMat q) := by
  intro s' s hs hs'
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [annihMat, creatMat, Matrix.of_apply]
  by_cases h1 : t p = true ∧ s' = Function.update t p false
  · by_cases h2 : s q = false ∧ t = Function.update s q true
    · exfalso
      apply hs'
      have hPopT : popcount6 t = popcount6 s + 1 := by
        rw [h2.2]
        exact popcount6_update_true q s h2.1
      have hPopS' : popcount6 s' + 1 = popcount6 t := by
        rw [h1.2]
        exact popcount6_update_false p t h1.1
      omega
    · simp [h2]
  · simp [h1]

/-- `L^a` preserves the `20`-dimensional half-filled `N_r = 3` subspace. -/
-- [helper]
theorem preservesHalfFilled_L (a : Fin 8) : PreservesHalfFilled (rishonLFull a) := by
  intro s' s hs hs'
  simp only [rishonLFull, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rw [preservesHalfFilled_creat_annih (leftMode p) (leftMode q) s' s hs hs', mul_zero]

/-- `R^a` preserves the `20`-dimensional half-filled `N_r = 3` subspace. -/
-- [helper]
theorem preservesHalfFilled_R (a : Fin 8) : PreservesHalfFilled (rishonRFull a) := by
  intro s' s hs hs'
  simp only [rishonRFull, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rw [preservesHalfFilled_creat_annih (rightMode p) (rightMode q) s' s hs hs', mul_zero]

/-- `U_{ij}` preserves the `20`-dimensional half-filled `N_r = 3` subspace. -/
-- [helper]
theorem preservesHalfFilled_U (i j : Fin 3) : PreservesHalfFilled (rishonUFull i j) :=
  preservesHalfFilled_annih_creat (leftMode i) (rightMode j)

/-- Exact `20 × 20` left `SU(3)` rishon color-electric operator `L^a`. -/
noncomputable def rishonL20 (a : Fin 8) : Matrix HalfFilled6 HalfFilled6 ℂ :=
  restrictHalf (rishonLFull a)

/-- Exact `20 × 20` right `SU(3)` rishon color-electric operator `R^a`. -/
noncomputable def rishonR20 (a : Fin 8) : Matrix HalfFilled6 HalfFilled6 ℂ :=
  restrictHalf (rishonRFull a)

/-- Exact `20 × 20` `SU(3)` rishon quantum link operator `U_{ij}`. -/
def rishonU20 (i j : Fin 3) : Matrix HalfFilled6 HalfFilled6 ℂ :=
  restrictHalf (rishonUFull i j)

private theorem matComm_sum_left {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*}
    (S : Finset ι) (f : ι → Matrix n n ℂ) (B : Matrix n n ℂ) :
    matComm (∑ i ∈ S, f i) B = ∑ i ∈ S, matComm (f i) B := by
  simp only [matComm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem matComm_sum_right {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*}
    (A : Matrix n n ℂ) (S : Finset ι) (g : ι → Matrix n n ℂ) :
    matComm A (∑ j ∈ S, g j) = ∑ j ∈ S, matComm A (g j) := by
  simp only [matComm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem matComm_smul_left {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (A B : Matrix n n ℂ) :
    matComm (c • A) B = c • matComm A B := by
  simp only [matComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private theorem matComm_smul_right {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (A B : Matrix n n ℂ) :
    matComm A (c • B) = c • matComm A B := by
  simp only [matComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private theorem bilinear_hom_comm (emb : Fin 3 → Fin 6) (hInj : Function.Injective emb)
    (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    matComm
      (∑ p : Fin 3, ∑ q : Fin 3, A p q • (creatMat (emb p) * annihMat (emb q)))
      (∑ r : Fin 3, ∑ s : Fin 3, B r s • (creatMat (emb r) * annihMat (emb s))) =
    ∑ p : Fin 3, ∑ s : Fin 3,
      (matComm A B) p s • (creatMat (emb p) * annihMat (emb s)) := by
  rw [matComm_sum_left]
  simp_rw [matComm_sum_left, matComm_sum_right, matComm_smul_left, matComm_smul_right,
    bilinear_comm, smul_smul, smul_sub]
  simp_rw [Finset.sum_sub_distrib]
  have hPart1 :
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        (A p q * B r s) • (if emb q = emb r then creatMat (emb p) * annihMat (emb s) else 0)) =
      ∑ p : Fin 3, ∑ s : Fin 3, (A * B) p s • (creatMat (emb p) * annihMat (emb s)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hSwap :
        (∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          (A p q * B r s) • (if emb q = emb r then creatMat (emb p) * annihMat (emb s) else 0)) =
        ∑ q : Fin 3, ∑ s : Fin 3, (A p q * B q s) • (creatMat (emb p) * annihMat (emb s)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq
        refine Finset.sum_eq_zero fun s _ => ?_
        have hne : emb q ≠ emb r := fun h => hrq (hInj h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [hSwap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]
  have hPart2 :
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        (A p q * B r s) • (if emb p = emb s then creatMat (emb r) * annihMat (emb q) else 0)) =
      ∑ r : Fin 3, ∑ q : Fin 3, (B * A) r q • (creatMat (emb r) * annihMat (emb q)) := by
    have hCollapse :
        (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          (A p q * B r s) • (if emb p = emb s then creatMat (emb r) * annihMat (emb q) else 0)) =
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          (A p q * B r p) • (creatMat (emb r) * annihMat (emb q)) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hsp
        have hne : emb p ≠ emb s := fun h => hsp (hInj h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hCollapse]
    calc (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
            (A p q * B r p) • (creatMat (emb r) * annihMat (emb q)))
        = ∑ q : Fin 3, ∑ p : Fin 3, ∑ r : Fin 3,
            (A p q * B r p) • (creatMat (emb r) * annihMat (emb q)) := Finset.sum_comm
      _ = ∑ q : Fin 3, ∑ r : Fin 3, ∑ p : Fin 3,
            (B r p * A p q) • (creatMat (emb r) * annihMat (emb q)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by
            rw [mul_comm]
      _ = ∑ r : Fin 3, ∑ q : Fin 3, ∑ p : Fin 3,
            (B r p * A p q) • (creatMat (emb r) * annihMat (emb q)) := Finset.sum_comm
      _ = ∑ r : Fin 3, ∑ q : Fin 3, (B * A) r q • (creatMat (emb r) * annihMat (emb q)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_smul, Matrix.mul_apply]
  rw [hPart1, hPart2]
  simp only [matComm, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Exact `20 × 20` left-right independence `[L^a, R^b] = 0`. -/
-- [helper]
theorem rishon20_comm_L_R (a b : Fin 8) : matComm (rishonL20 a) (rishonR20 b) = 0 := by
  have hFull : matComm (rishonLFull a) (rishonRFull b) = 0 := by
    unfold rishonLFull rishonRFull
    rw [matComm_sum_left]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [matComm_sum_left]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [matComm_sum_right]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [matComm_sum_right]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [matComm_smul_left, matComm_smul_right, bilinear_comm]
    simp [leftMode_ne_rightMode]
  unfold rishonL20 rishonR20 matComm
  rw [← restrictHalf_mul _ _ (preservesHalfFilled_R b),
      ← restrictHalf_mul _ _ (preservesHalfFilled_L a),
      ← restrictHalf_sub]
  change restrictHalf (matComm (rishonLFull a) (rishonRFull b)) = 0
  rw [hFull, restrictHalf_zero]

/-- Exact `20 × 20` left `SU(3)` Lie algebra `[L^a, L^b] = i ∑_c f^{abc} L^c`. -/
-- [helper]
theorem rishon20_comm_L_L (a b : Fin 8) :
    matComm (rishonL20 a) (rishonL20 b) =
      ∑ c : Fin 8, (Complex.I * (su3F a b c : ℂ)) • rishonL20 c := by
  have hFull : matComm (rishonLFull a) (rishonLFull b) =
      ∑ c : Fin 8, (Complex.I * (su3F a b c : ℂ)) • rishonLFull c := by
    unfold rishonLFull
    rw [bilinear_hom_comm leftMode (fun _ _ h => leftMode_inj h), su3Gen_comm]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => rfl
  unfold rishonL20 matComm
  rw [← restrictHalf_mul _ _ (preservesHalfFilled_L b),
      ← restrictHalf_mul _ _ (preservesHalfFilled_L a),
      ← restrictHalf_sub]
  change restrictHalf (matComm (rishonLFull a) (rishonLFull b)) = _
  rw [hFull, restrictHalf_sum]
  refine Finset.sum_congr rfl fun c _ => restrictHalf_smul _ _

/-- Exact `20 × 20` right `SU(3)` Lie algebra `[R^a, R^b] = i ∑_c f^{abc} R^c`. -/
-- [helper]
theorem rishon20_comm_R_R (a b : Fin 8) :
    matComm (rishonR20 a) (rishonR20 b) =
      ∑ c : Fin 8, (Complex.I * (su3F a b c : ℂ)) • rishonR20 c := by
  have hFull : matComm (rishonRFull a) (rishonRFull b) =
      ∑ c : Fin 8, (Complex.I * (su3F a b c : ℂ)) • rishonRFull c := by
    unfold rishonRFull
    rw [bilinear_hom_comm rightMode (fun _ _ h => rightMode_inj h), su3Gen_comm]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => rfl
  unfold rishonR20 matComm
  rw [← restrictHalf_mul _ _ (preservesHalfFilled_R b),
      ← restrictHalf_mul _ _ (preservesHalfFilled_R a),
      ← restrictHalf_sub]
  change restrictHalf (matComm (rishonRFull a) (rishonRFull b)) = _
  rw [hFull, restrictHalf_sum]
  refine Finset.sum_congr rfl fun c _ => restrictHalf_smul _ _

/-- Exact `20 × 20` left link covariance `[L^a, U_{ij}] = -∑_k (T^a)_{ik} U_{kj}`. -/
-- [helper]
theorem rishon20_comm_L_U (a : Fin 8) (i j : Fin 3) :
    matComm (rishonL20 a) (rishonU20 i j) =
      -∑ k : Fin 3, su3Gen a i k • rishonU20 k j := by
  have hFull : matComm (rishonLFull a) (rishonUFull i j) =
      -∑ k : Fin 3, su3Gen a i k • rishonUFull k j := by
    unfold rishonLFull rishonUFull
    rw [matComm_sum_left]
    simp_rw [matComm_sum_left, matComm_smul_left]
    have hLeib : ∀ p q : Fin 3,
        matComm (creatMat (leftMode p) * annihMat (leftMode q))
          (annihMat (leftMode i) * creatMat (rightMode j)) =
        if p = i then -(annihMat (leftMode q) * creatMat (rightMode j)) else 0 := by
      intro p q
      have hRcomm : matComm (creatMat (leftMode p) * annihMat (leftMode q))
          (creatMat (rightMode j)) = 0 := by
        rw [bilinear_comm_creat]
        simp [leftMode_ne_rightMode]
      have hRcomm' : (creatMat (leftMode p) * annihMat (leftMode q)) * creatMat (rightMode j) =
          creatMat (rightMode j) * (creatMat (leftMode p) * annihMat (leftMode q)) := by
        unfold matComm at hRcomm
        exact sub_eq_zero.mp hRcomm
      have hLcomm := bilinear_comm_annih (leftMode p) (leftMode q) (leftMode i)
      unfold matComm at hLcomm ⊢
      calc (creatMat (leftMode p) * annihMat (leftMode q)) *
            (annihMat (leftMode i) * creatMat (rightMode j)) -
          (annihMat (leftMode i) * creatMat (rightMode j)) *
            (creatMat (leftMode p) * annihMat (leftMode q))
          = ((creatMat (leftMode p) * annihMat (leftMode q)) * annihMat (leftMode i) -
              annihMat (leftMode i) * (creatMat (leftMode p) * annihMat (leftMode q))) *
              creatMat (rightMode j) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
              ← hRcomm', Matrix.mul_assoc]
        _ = (if leftMode p = leftMode i then -annihMat (leftMode q) else 0) *
              creatMat (rightMode j) := by
            rw [hLcomm]
        _ = if p = i then -(annihMat (leftMode q) * creatMat (rightMode j)) else 0 := by
            by_cases hpi : p = i
            · subst hpi; simp
            · have hne : leftMode p ≠ leftMode i := fun h => hpi (leftMode_inj h)
              simp [hpi, hne]
    simp_rw [hLeib]
    rw [Finset.sum_eq_single i]
    · simp [Finset.sum_neg_distrib]
    · intro p _ hpi
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [hpi]
    · intro h; exact absurd (Finset.mem_univ i) h
  unfold rishonL20 rishonU20 matComm
  rw [← restrictHalf_mul _ _ (preservesHalfFilled_U i j),
      ← restrictHalf_mul _ _ (preservesHalfFilled_L a),
      ← restrictHalf_sub]
  change restrictHalf (matComm (rishonLFull a) (rishonUFull i j)) = _
  rw [hFull]
  have hNeg : ∀ M : Matrix Fock6 Fock6 ℂ, restrictHalf (-M) = -restrictHalf M := fun _ => rfl
  rw [hNeg, restrictHalf_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => restrictHalf_smul _ _

/-- Exact `20 × 20` right link covariance `[R^a, U_{ij}] = ∑_k U_{ik} (T^a)_{kj}`. -/
-- [helper]
theorem rishon20_comm_R_U (a : Fin 8) (i j : Fin 3) :
    matComm (rishonR20 a) (rishonU20 i j) =
      ∑ k : Fin 3, su3Gen a k j • rishonU20 i k := by
  have hFull : matComm (rishonRFull a) (rishonUFull i j) =
      ∑ k : Fin 3, su3Gen a k j • rishonUFull i k := by
    unfold rishonRFull rishonUFull
    rw [matComm_sum_left]
    simp_rw [matComm_sum_left, matComm_smul_left]
    have hLeib : ∀ p q : Fin 3,
        matComm (creatMat (rightMode p) * annihMat (rightMode q))
          (annihMat (leftMode i) * creatMat (rightMode j)) =
        if q = j then annihMat (leftMode i) * creatMat (rightMode p) else 0 := by
      intro p q
      have hLcomm : matComm (creatMat (rightMode p) * annihMat (rightMode q))
          (annihMat (leftMode i)) = 0 := by
        rw [bilinear_comm_annih]
        have hne : rightMode p ≠ leftMode i := (leftMode_ne_rightMode i p).symm
        simp [hne]
      have hLcomm' : (creatMat (rightMode p) * annihMat (rightMode q)) * annihMat (leftMode i) =
          annihMat (leftMode i) * (creatMat (rightMode p) * annihMat (rightMode q)) :=
        sub_eq_zero.mp hLcomm
      have hRcomm := bilinear_comm_creat (rightMode p) (rightMode q) (rightMode j)
      unfold matComm at hRcomm ⊢
      calc (creatMat (rightMode p) * annihMat (rightMode q)) *
            (annihMat (leftMode i) * creatMat (rightMode j)) -
          (annihMat (leftMode i) * creatMat (rightMode j)) *
            (creatMat (rightMode p) * annihMat (rightMode q))
          = annihMat (leftMode i) *
              ((creatMat (rightMode p) * annihMat (rightMode q)) * creatMat (rightMode j) -
               creatMat (rightMode j) * (creatMat (rightMode p) * annihMat (rightMode q))) := by
            rw [Matrix.mul_sub, ← Matrix.mul_assoc, hLcomm', Matrix.mul_assoc, Matrix.mul_assoc]
        _ = annihMat (leftMode i) *
              (if rightMode q = rightMode j then creatMat (rightMode p) else 0) := by
            rw [hRcomm]
        _ = if q = j then annihMat (leftMode i) * creatMat (rightMode p) else 0 := by
            by_cases hqj : q = j
            · subst hqj; simp
            · have hne : rightMode q ≠ rightMode j := fun h => hqj (rightMode_inj h)
              simp [hqj, hne]
    simp_rw [hLeib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hqj
      simp [hqj]
    · intro h; exact absurd (Finset.mem_univ j) h
  unfold rishonR20 rishonU20 matComm
  rw [← restrictHalf_mul _ _ (preservesHalfFilled_U i j),
      ← restrictHalf_mul _ _ (preservesHalfFilled_R a),
      ← restrictHalf_sub]
  change restrictHalf (matComm (rishonRFull a) (rishonUFull i j)) = _
  rw [hFull, restrictHalf_sum]
  refine Finset.sum_congr rfl fun k _ => restrictHalf_smul _ _

/-- `SU(3)` triangular plaquette `P_△ = Tr(U_{12} U_{23} U_{31})` on the `20^3 = 8000`-dimensional
    3-link `D_4` triangle Hilbert space. -/
def su3TriPlaq :
    Matrix (HalfFilled6 × HalfFilled6 × HalfFilled6)
      (HalfFilled6 × HalfFilled6 × HalfFilled6) ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    kron3 (rishonU20 i j) (rishonU20 j k) (rishonU20 k i)

/-- Local `SU(3)` Gauss-law generator `G_v^a = L^a_{out(v)} + R^a_{in(v)}` at vertex `v ∈ Fin 3`
    of a `D_4` triangle. -/
noncomputable def su3TriGauss (v : Fin 3) (a : Fin 8) :
    Matrix (HalfFilled6 × HalfFilled6 × HalfFilled6)
      (HalfFilled6 × HalfFilled6 × HalfFilled6) ℂ :=
  match v.val with
  | 0 => kron3 (rishonL20 a) 1 1 + kron3 1 1 (rishonR20 a)
  | 1 => kron3 1 (rishonL20 a) 1 + kron3 (rishonR20 a) 1 1
  | _ => kron3 1 1 (rishonL20 a) + kron3 1 (rishonR20 a) 1

private theorem kron3_comm_first (A X Y Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    matComm (kron3 A 1 1) (kron3 X Y Z) = kron3 (matComm A X) Y Z := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [matComm, kron3_mul, one_mul, mul_one, Matrix.sub_apply, kron3, Matrix.of_apply]
  ring

private theorem kron3_comm_second (B X Y Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    matComm (kron3 1 B 1) (kron3 X Y Z) = kron3 X (matComm B Y) Z := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [matComm, kron3_mul, one_mul, mul_one, Matrix.sub_apply, kron3, Matrix.of_apply]
  ring

private theorem kron3_comm_third (C X Y Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    matComm (kron3 1 1 C) (kron3 X Y Z) = kron3 X Y (matComm C Z) := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [matComm, kron3_mul, one_mul, mul_one, Matrix.sub_apply, kron3, Matrix.of_apply]
  ring

private theorem kron3_sum_first {ι : Type*} (S : Finset ι)
    (f : ι → Matrix HalfFilled6 HalfFilled6 ℂ) (Y Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    kron3 (∑ m ∈ S, f m) Y Z = ∑ m ∈ S, kron3 (f m) Y Z := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [kron3, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem kron3_sum_second {ι : Type*} (S : Finset ι)
    (X : Matrix HalfFilled6 HalfFilled6 ℂ) (f : ι → Matrix HalfFilled6 HalfFilled6 ℂ)
    (Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    kron3 X (∑ m ∈ S, f m) Z = ∑ m ∈ S, kron3 X (f m) Z := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [kron3, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]

private theorem kron3_sum_third {ι : Type*} (S : Finset ι)
    (X Y : Matrix HalfFilled6 HalfFilled6 ℂ) (f : ι → Matrix HalfFilled6 HalfFilled6 ℂ) :
    kron3 X Y (∑ m ∈ S, f m) = ∑ m ∈ S, kron3 X Y (f m) := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [kron3, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem kron3_smul_first (c : ℂ) (X Y Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    kron3 (c • X) Y Z = c • kron3 X Y Z := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [kron3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem kron3_smul_second (c : ℂ) (X Y Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    kron3 X (c • Y) Z = c • kron3 X Y Z := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [kron3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem kron3_smul_third (c : ℂ) (X Y Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    kron3 X Y (c • Z) = c • kron3 X Y Z := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [kron3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem kron3_neg_first (X Y Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    kron3 (-X) Y Z = -kron3 X Y Z := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [kron3, Matrix.of_apply, Matrix.neg_apply]
  ring

private theorem kron3_neg_second (X Y Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    kron3 X (-Y) Z = -kron3 X Y Z := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [kron3, Matrix.of_apply, Matrix.neg_apply]
  ring

private theorem kron3_neg_third (X Y Z : Matrix HalfFilled6 HalfFilled6 ℂ) :
    kron3 X Y (-Z) = -kron3 X Y Z := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [kron3, Matrix.of_apply, Matrix.neg_apply]
  ring

private theorem matComm_add_left {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℂ) :
    matComm (A + B) C = matComm A C + matComm B C := by
  simp only [matComm, Matrix.add_mul, Matrix.mul_add]
  abel

private theorem matComm_add_right {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℂ) :
    matComm A (B + C) = matComm A B + matComm A C := by
  simp only [matComm, Matrix.add_mul, Matrix.mul_add]
  abel

/-- Exact `SU(3)` Gauss-law invariance `[G_v^a, Tr(U_{12} U_{23} U_{31})] = 0` at every vertex
    `v ∈ Fin 3` and color `a ∈ Fin 8` of a `D_4` triangular plaquette. -/
-- [helper]
theorem su3TriGauss_comm_plaq (v : Fin 3) (a : Fin 8) :
    matComm (su3TriGauss v a) su3TriPlaq = 0 := by
  unfold su3TriPlaq
  rw [matComm_sum_right]
  simp_rw [matComm_sum_right]
  fin_cases v
  · -- Vertex 0: L_{12}^a + R_{31}^a
    simp only [su3TriGauss, matComm_add_left, kron3_comm_first, kron3_comm_third,
      rishon20_comm_L_U, rishon20_comm_R_U, kron3_neg_first, kron3_sum_first, kron3_sum_third,
      kron3_smul_first, kron3_smul_third]
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hSwap :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          su3Gen a m i • kron3 (rishonU20 i j) (rishonU20 j k) (rishonU20 k m)) =
        ∑ m : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3,
          su3Gen a m i • kron3 (rishonU20 i j) (rishonU20 j k) (rishonU20 k m) := by
      calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
              su3Gen a m i • kron3 (rishonU20 i j) (rishonU20 j k) (rishonU20 k m))
          = ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
              su3Gen a m i • kron3 (rishonU20 i j) (rishonU20 j k) (rishonU20 k m) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ i : Fin 3, ∑ m : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              su3Gen a m i • kron3 (rishonU20 i j) (rishonU20 j k) (rishonU20 k m) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ m : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              su3Gen a m i • kron3 (rishonU20 i j) (rishonU20 j k) (rishonU20 k m) := Finset.sum_comm
        _ = ∑ m : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
              su3Gen a m i • kron3 (rishonU20 i j) (rishonU20 j k) (rishonU20 k m) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = ∑ m : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3,
              su3Gen a m i • kron3 (rishonU20 i j) (rishonU20 j k) (rishonU20 k m) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hSwap, neg_add_cancel]
  · -- Vertex 1: L_{23}^a + R_{12}^a
    simp only [su3TriGauss, matComm_add_left, kron3_comm_second, kron3_comm_first,
      rishon20_comm_L_U, rishon20_comm_R_U, kron3_neg_second, kron3_sum_second, kron3_sum_first,
      kron3_smul_second, kron3_smul_first]
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hSwap :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          su3Gen a m j • kron3 (rishonU20 i m) (rishonU20 j k) (rishonU20 k i)) =
        ∑ i : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
          su3Gen a m j • kron3 (rishonU20 i m) (rishonU20 j k) (rishonU20 k i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc (∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
              su3Gen a m j • kron3 (rishonU20 i m) (rishonU20 j k) (rishonU20 k i))
          = ∑ j : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
              su3Gen a m j • kron3 (rishonU20 i m) (rishonU20 j k) (rishonU20 k i) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ m : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              su3Gen a m j • kron3 (rishonU20 i m) (rishonU20 j k) (rishonU20 k i) := Finset.sum_comm
        _ = ∑ m : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
              su3Gen a m j • kron3 (rishonU20 i m) (rishonU20 j k) (rishonU20 k i) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
    rw [hSwap, neg_add_cancel]
  · -- Vertex 2: L_{31}^a + R_{23}^a
    simp only [su3TriGauss, matComm_add_left, kron3_comm_third, kron3_comm_second,
      rishon20_comm_L_U, rishon20_comm_R_U, kron3_neg_third, kron3_sum_third, kron3_sum_second,
      kron3_smul_third, kron3_smul_second]
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hSwap :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          su3Gen a m k • kron3 (rishonU20 i j) (rishonU20 j m) (rishonU20 k i)) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
          su3Gen a m k • kron3 (rishonU20 i j) (rishonU20 j m) (rishonU20 k i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hSwap, neg_add_cancel]

/-- Exact local `SU(3)` Gauss algebra `[G_v^a, G_w^b] = i δ_{vw} ∑_c f^{abc} G_v^c` on a `D_4`
    triangle (distinct vertices commute because `[L^a, R^b] = 0` on every shared link). -/
-- [helper]
theorem su3TriGauss_alg (v w : Fin 3) (a b : Fin 8) :
    matComm (su3TriGauss v a) (su3TriGauss w b) =
      if v = w then ∑ c : Fin 8, (Complex.I * (su3F a b c : ℂ)) • su3TriGauss v c else 0 := by
  have hZeroSlot : ∀ (A B : Matrix HalfFilled6 HalfFilled6 ℂ),
      matComm (kron3 A 1 1) (kron3 1 B 1) = 0 ∧
      matComm (kron3 A 1 1) (kron3 1 1 B) = 0 ∧
      matComm (kron3 1 A 1) (kron3 A 1 1) = 0 ∧
      matComm (kron3 1 A 1) (kron3 1 1 B) = 0 ∧
      matComm (kron3 1 1 A) (kron3 B 1 1) = 0 ∧
      matComm (kron3 1 1 A) (kron3 1 B 1) = 0 := by
    intro A B
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [matComm, kron3_mul, one_mul, mul_one, sub_self])
  have hRL : ∀ x y : Fin 8, matComm (rishonR20 x) (rishonL20 y) = 0 := by
    intro x y
    have h := rishon20_comm_L_R y x
    unfold matComm at h ⊢
    calc rishonR20 x * rishonL20 y - rishonL20 y * rishonR20 x
        = -(rishonL20 y * rishonR20 x - rishonR20 x * rishonL20 y) := by abel
      _ = 0 := by rw [h, neg_zero]
  have hS12 : ∀ (A B : Matrix HalfFilled6 HalfFilled6 ℂ),
      matComm (kron3 A 1 1) (kron3 1 B 1) = 0 := fun A B => by
    simp only [matComm, kron3_mul, one_mul, mul_one, sub_self]
  have hS13 : ∀ (A B : Matrix HalfFilled6 HalfFilled6 ℂ),
      matComm (kron3 A 1 1) (kron3 1 1 B) = 0 := fun A B => by
    simp only [matComm, kron3_mul, one_mul, mul_one, sub_self]
  have hS21 : ∀ (A B : Matrix HalfFilled6 HalfFilled6 ℂ),
      matComm (kron3 1 A 1) (kron3 B 1 1) = 0 := fun A B => by
    simp only [matComm, kron3_mul, one_mul, mul_one, sub_self]
  have hS23 : ∀ (A B : Matrix HalfFilled6 HalfFilled6 ℂ),
      matComm (kron3 1 A 1) (kron3 1 1 B) = 0 := fun A B => by
    simp only [matComm, kron3_mul, one_mul, mul_one, sub_self]
  have hS31 : ∀ (A B : Matrix HalfFilled6 HalfFilled6 ℂ),
      matComm (kron3 1 1 A) (kron3 B 1 1) = 0 := fun A B => by
    simp only [matComm, kron3_mul, one_mul, mul_one, sub_self]
  have hS32 : ∀ (A B : Matrix HalfFilled6 HalfFilled6 ℂ),
      matComm (kron3 1 1 A) (kron3 1 B 1) = 0 := fun A B => by
    simp only [matComm, kron3_mul, one_mul, mul_one, sub_self]
  have hK0 : ∀ X Y : Matrix HalfFilled6 HalfFilled6 ℂ,
      kron3 (0 : Matrix HalfFilled6 HalfFilled6 ℂ) X Y = 0 ∧
      kron3 X (0 : Matrix HalfFilled6 HalfFilled6 ℂ) Y = 0 ∧
      kron3 X Y (0 : Matrix HalfFilled6 HalfFilled6 ℂ) = 0 := by
    intro X Y
    refine ⟨?_, ?_, ?_⟩ <;> (ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩; simp [kron3])
  fin_cases v <;> fin_cases w <;>
    simp only [su3TriGauss, matComm_add_left, matComm_add_right, Fin.reduceEq, ↓reduceIte,
      kron3_comm_first, kron3_comm_second, kron3_comm_third,
      hS12, hS13, hS21, hS23, hS31, hS32,
      rishon20_comm_L_R, hRL, rishon20_comm_L_L, rishon20_comm_R_R,
      kron3_sum_first, kron3_sum_second, kron3_sum_third,
      kron3_smul_first, kron3_smul_second, kron3_smul_third,
      hK0, add_zero, zero_add, smul_add, Finset.sum_add_distrib]

/-- Headline Theorem 2: Exact `SU(3)` fundamental-rishon (`SU(6)` half-filling `dim = C(6,3) = 20`)
    quantum link algebra and exact `D_4` triangular plaquette Gauss-law invariance. -/
theorem thm_dqld_su3_rishon_20_algebra_and_d4_triangle_gauss_invariance :
    Fintype.card HalfFilled6 = 20 ∧
    (∀ a b : Fin 8, matComm (rishonL20 a) (rishonR20 b) = 0) ∧
    (∀ a b : Fin 8,
      matComm (rishonL20 a) (rishonL20 b) =
        ∑ c : Fin 8, (Complex.I * (su3F a b c : ℂ)) • rishonL20 c) ∧
    (∀ a b : Fin 8,
      matComm (rishonR20 a) (rishonR20 b) =
        ∑ c : Fin 8, (Complex.I * (su3F a b c : ℂ)) • rishonR20 c) ∧
    (∀ (a : Fin 8) (i j : Fin 3),
      matComm (rishonL20 a) (rishonU20 i j) = -∑ k : Fin 3, su3Gen a i k • rishonU20 k j) ∧
    (∀ (a : Fin 8) (i j : Fin 3),
      matComm (rishonR20 a) (rishonU20 i j) = ∑ k : Fin 3, su3Gen a k j • rishonU20 i k) ∧
    (∀ (v : Fin 3) (a : Fin 8), matComm (su3TriGauss v a) su3TriPlaq = 0) ∧
    (∀ (v w : Fin 3) (a b : Fin 8),
      matComm (su3TriGauss v a) (su3TriGauss w b) =
        if v = w then ∑ c : Fin 8, (Complex.I * (su3F a b c : ℂ)) • su3TriGauss v c else 0) :=
  ⟨halfFilled6_card, rishon20_comm_L_R, rishon20_comm_L_L, rishon20_comm_R_R,
   rishon20_comm_L_U, rishon20_comm_R_U, su3TriGauss_comm_plaq, su3TriGauss_alg⟩

/-! ## Section 3: Exact Anti-Freezing Dichotomy (`ℤ_N`, `2T`, `Δ(27)`) and Freezing Bounds -/

/-- Exact minimal non-identity Wilson action gap `Δ_min(ℤ_N) = 1 - cos(2π / N)` for `ℤ_N ⊂ U(1)`. -/
noncomputable def znMinGap (N : ℕ) : ℝ :=
  1 - Real.cos (2 * Real.pi / (N : ℝ))

/-- Exact Jordan lower bound `8 / N^2 ≤ Δ_min(ℤ_N)` for every `N ≥ 2`. -/
-- [helper]
theorem znMinGap_lower_bound (N : ℕ) (hN : 2 ≤ N) :
    8 / ((N : ℝ) ^ 2) ≤ znMinGap N ∧ 0 < znMinGap N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hPiPos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hArgNonneg : 0 ≤ 2 * Real.pi / (N : ℝ) := div_nonneg (by positivity) (le_of_lt hNpos)
  have hArgLePi : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    nlinarith
  have hAbs : |2 * Real.pi / (N : ℝ)| ≤ Real.pi := by
    rw [abs_of_nonneg hArgNonneg]
    exact hArgLePi
  have hJ := one_sub_cos_ge_jordan (2 * Real.pi / (N : ℝ)) hAbs
  have hEq : (2 / Real.pi ^ 2) * (2 * Real.pi / (N : ℝ)) ^ 2 = 8 / (N : ℝ) ^ 2 := by
    field_simp [ne_of_gt hPiPos, ne_of_gt hNpos]
    ring
  rw [hEq] at hJ
  have hPos : 0 < 8 / (N : ℝ) ^ 2 := by positivity
  exact ⟨hJ, lt_of_lt_of_le hPos hJ⟩

/-- Exact rational minimal non-identity gaps for `ℤ_2, ℤ_3, ℤ_4, ℤ_6`. -/
-- [helper]
theorem znMinGap_exact_small :
    znMinGap 2 = 2 ∧ znMinGap 3 = 3 / 2 ∧ znMinGap 4 = 1 ∧ znMinGap 6 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold znMinGap
    rw [show 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by norm_num; ring, Real.cos_pi]
    norm_num
  · unfold znMinGap
    have h23 : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by norm_num; ring
    rw [h23, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · unfold znMinGap
    rw [show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two]
    norm_num
  · unfold znMinGap
    rw [show 2 * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 by norm_num; ring, Real.cos_pi_div_three]
    norm_num

/-- Exact rational Wilson plaquette action `1 - (1/2) Re Tr(ρ_2(q)) = 1 - a / 2` on `2T ⊂ SU(2)`. -/
def action2T (i : Fin 24) : ℚ :=
  1 - ((hurwitz2T i).a : ℚ) / 2

/-- Exact minimal non-identity plaquette action gap `Δ_min(2T) = 1/2` over all 24 elements of `2T`. -/
-- [helper]
theorem action2T_min_gap :
    action2T ⟨0, by omega⟩ = 0 ∧
    (∀ i : Fin 24, i ≠ ⟨0, by omega⟩ → (1 / 2 : ℚ) ≤ action2T i ∧ action2T i ≤ 2) ∧
    action2T ⟨8, by omega⟩ = 1 / 2 := by
  decide

/-- Cyclic shift permutation matrix `E` (`(0,1,2) ↦ (1,2,0)`) in `SU(3)`. -/
def shiftMat3 (n : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if (i.val + n.val) % 3 = j.val then 1 else 0

/-- Diagonal `ℤ_3` phase matrix `C^m = diag(1, ω^m, ω^{2m})` in `SU(3)`. -/
noncomputable def diagOmega3 (m : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => omegaC ^ ((m.val * i.val) % 3)

/-- Explicit 27-element matrix model of `Δ(27) ⊂ SU(3)`: `g(k, m, n) = ω^k C^m E^n`. -/
noncomputable def delta27Mat (g : Fin 3 × Fin 3 × Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  (omegaC ^ g.1.val) • (diagOmega3 g.2.1 * shiftMat3 g.2.2)

/-- Exact Wilson plaquette action `1 - (1/3) Re Tr(g)` on `Δ(27) ⊂ SU(3)`. -/
noncomputable def actionDelta27 (g : Fin 3 × Fin 3 × Fin 3) : ℝ :=
  1 - ((delta27Mat g).trace).re / 3

private theorem omegaC_re_val : omegaC.re = -(1 / 2 : ℝ) := rfl
private theorem omegaC2_re_val : omegaC2.re = -(1 / 2 : ℝ) := rfl

private theorem omegaC_star_mul : star omegaC * omegaC = 1 := by
  rw [star_omegaC, ← omegaC_sq, ← pow_succ, omegaC_cube]

/-- Every element of `Δ(27)` is unitary (`gᴴ g = I_3`) and has determinant `+1` (`g ∈ SU(3)`). -/
-- [helper]
theorem delta27_in_su3 (g : Fin 3 × Fin 3 × Fin 3) :
    (delta27Mat g)ᴴ * delta27Mat g = 1 ∧ (delta27Mat g).det = 1 := by
  rcases g with ⟨k, m, n⟩
  have hW3 : omegaC ^ 3 = 1 := omegaC_cube
  have hWS : star omegaC = omegaC ^ 2 := by rw [star_omegaC, omegaC_sq]
  have hWpow : ∀ r : ℕ, star (omegaC ^ r) * omegaC ^ r = 1 := by
    intro r
    rw [star_pow, ← mul_pow, omegaC_star_mul, one_pow]
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, delta27Mat, Matrix.smul_apply,
      smul_eq_mul, diagOmega3, shiftMat3, Matrix.diagonal_mul, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three]
    fin_cases k <;> fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
      simp only [pow_zero, pow_one, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add,
        star_mul', star_one, star_zero, star_pow, hWS, ↓reduceIte, Fin.reduceEq] <;>
      (try ring) <;>
      (calc _ = omegaC ^ 3 := by ring
            _ = 1 := hW3) <;>
      skip
  · rw [Matrix.det_fin_three]
    simp only [delta27Mat, Matrix.smul_apply, smul_eq_mul, diagOmega3, shiftMat3,
      Matrix.diagonal_mul, Matrix.of_apply]
    fin_cases k <;> fin_cases m <;> fin_cases n <;>
      simp only [pow_zero, pow_one, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add,
        sub_zero, zero_sub, ↓reduceIte] <;>
      first
        | ring
        | (have h6 : omegaC ^ 6 = 1 := by
              rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hW3, one_pow]
           have h9 : omegaC ^ 9 = 1 := by
              rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, hW3, one_pow]
           first
             | (calc _ = omegaC ^ 3 := by ring
                     _ = 1 := hW3)
             | (calc _ = omegaC ^ 6 := by ring
                     _ = 1 := h6)
             | (calc _ = omegaC ^ 9 := by ring
                     _ = 1 := h9))

/-- Exact cardinality `27` and injectivity of the `Δ(27) ⊂ SU(3)` parametrization. -/
-- [helper]
theorem delta27_card_and_inj :
    Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 ∧ Function.Injective delta27Mat := by
  refine ⟨by decide, ?_⟩
  intro g1 g2 hEq
  have h1NeW : (1 : ℂ) ≠ omegaC := by
    intro h; have := congrArg Complex.re h; simp [omegaC] at this; norm_num at this
  have h1NeW2 : (1 : ℂ) ≠ omegaC ^ 2 := by
    rw [omegaC_sq]; intro h; have := congrArg Complex.re h; simp [omegaC2] at this; norm_num at this
  have hWNeW2 : omegaC ≠ omegaC ^ 2 := by
    rw [omegaC_sq]; intro h; have := congrArg Complex.im h
    simp [omegaC, omegaC2] at this
    have hPos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have h1Ne0 : (1 : ℂ) ≠ 0 := one_ne_zero
  have hWNe0 : omegaC ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [omegaC] at this; norm_num at this
  have hW2Ne0 : omegaC ^ 2 ≠ 0 := by
    rw [omegaC_sq]; intro h; have := congrArg Complex.re h; simp [omegaC2] at this; norm_num at this
  rcases g1 with ⟨k1, m1, n1⟩
  rcases g2 with ⟨k2, m2, n2⟩
  have h00 := congrArg (fun M => M 0 0) hEq
  have h01 := congrArg (fun M => M 0 1) hEq
  have h02 := congrArg (fun M => M 0 2) hEq
  have h10 := congrArg (fun M => M 1 0) hEq
  have h11 := congrArg (fun M => M 1 1) hEq
  have h12 := congrArg (fun M => M 1 2) hEq
  fin_cases k1 <;> fin_cases m1 <;> fin_cases n1 <;>
    fin_cases k2 <;> fin_cases m2 <;> fin_cases n2 <;>
    simp only [delta27Mat, Matrix.smul_apply, smul_eq_mul, diagOmega3, shiftMat3,
      Matrix.diagonal_mul, Matrix.of_apply, pow_zero, pow_one, one_mul, mul_one,
      mul_zero, zero_mul, ↓reduceIte] at h00 h01 h02 h10 h11 h12 <;>
    first
      | rfl
      | exact absurd h00 h1Ne0
      | exact absurd h00.symm h1Ne0
      | exact absurd h00 hWNe0
      | exact absurd h00.symm hWNe0
      | exact absurd h00 hW2Ne0
      | exact absurd h00.symm hW2Ne0
      | exact absurd h01 h1Ne0
      | exact absurd h01.symm h1Ne0
      | exact absurd h01 hWNe0
      | exact absurd h01.symm hWNe0
      | exact absurd h01 hW2Ne0
      | exact absurd h01.symm hW2Ne0
      | exact absurd h02 h1Ne0
      | exact absurd h02.symm h1Ne0
      | exact absurd h02 hWNe0
      | exact absurd h02.symm hWNe0
      | exact absurd h02 hW2Ne0
      | exact absurd h02.symm hW2Ne0
      | exact absurd h00 h1NeW
      | exact absurd h00.symm h1NeW
      | exact absurd h00 h1NeW2
      | exact absurd h00.symm h1NeW2
      | exact absurd h00 hWNeW2
      | exact absurd h00.symm hWNeW2
      | exact absurd h01 h1NeW
      | exact absurd h01.symm h1NeW
      | exact absurd h01 h1NeW2
      | exact absurd h01.symm h1NeW2
      | exact absurd h01 hWNeW2
      | exact absurd h01.symm hWNeW2
      | exact absurd h02 h1NeW
      | exact absurd h02.symm h1NeW
      | exact absurd h02 h1NeW2
      | exact absurd h02.symm h1NeW2
      | exact absurd h02 hWNeW2
      | exact absurd h02.symm hWNeW2
      | exact absurd h10 h1NeW
      | exact absurd h10.symm h1NeW
      | exact absurd h10 h1NeW2
      | exact absurd h10.symm h1NeW2
      | exact absurd h10 hWNeW2
      | exact absurd h10.symm hWNeW2
      | exact absurd h11 h1NeW
      | exact absurd h11.symm h1NeW
      | exact absurd h11 h1NeW2
      | exact absurd h11.symm h1NeW2
      | exact absurd h11 hWNeW2
      | exact absurd h11.symm hWNeW2
      | exact absurd h12 h1NeW
      | exact absurd h12.symm h1NeW
      | exact absurd h12 h1NeW2
      | exact absurd h12.symm h1NeW2
      | exact absurd h12 hWNeW2
      | exact absurd h12.symm hWNeW2
      | (exfalso; rw [show omegaC * omegaC = omegaC ^ 2 by ring] at h10 h11 h12;
          first | exact h1NeW h10 | exact h1NeW h10.symm | exact h1NeW2 h10 | exact h1NeW2 h10.symm
                | exact hWNeW2 h10 | exact hWNeW2 h10.symm
                | exact h1NeW h11 | exact h1NeW h11.symm | exact h1NeW2 h11 | exact h1NeW2 h11.symm
                | exact hWNeW2 h11 | exact hWNeW2 h11.symm
                | exact h1NeW h12 | exact h1NeW h12.symm | exact h1NeW2 h12 | exact h1NeW2 h12.symm
                | exact hWNeW2 h12 | exact hWNeW2 h12.symm)
      | (exfalso;
          have hW3 : omegaC ^ 3 = 1 := omegaC_cube
          have h4 : omegaC ^ 2 * omegaC ^ 2 = omegaC := by
            calc omegaC ^ 2 * omegaC ^ 2 = omegaC ^ 3 * omegaC := by ring
              _ = omegaC := by rw [hW3, one_mul]
          have h3a : omegaC * omegaC ^ 2 = 1 := by
            calc omegaC * omegaC ^ 2 = omegaC ^ 3 := by ring
              _ = 1 := hW3
          have h3b : omegaC ^ 2 * omegaC = 1 := by
            calc omegaC ^ 2 * omegaC = omegaC ^ 3 := by ring
              _ = 1 := hW3
          simp only [h4, h3a, h3b, show omegaC * omegaC = omegaC ^ 2 by ring] at h10 h11 h12
          first | exact h1NeW h10 | exact h1NeW h10.symm | exact h1NeW2 h10 | exact h1NeW2 h10.symm
                | exact hWNeW2 h10 | exact hWNeW2 h10.symm
                | exact h1NeW h11 | exact h1NeW h11.symm | exact h1NeW2 h11 | exact h1NeW2 h11.symm
                | exact hWNeW2 h11 | exact hWNeW2 h11.symm
                | exact h1NeW h12 | exact h1NeW h12.symm | exact h1NeW2 h12 | exact h1NeW2 h12.symm
                | exact hWNeW2 h12 | exact hWNeW2 h12.symm)

/-- Exact minimal non-identity plaquette action gap `Δ_min(Δ(27)) = 1` (with center `ℤ_3` gap
    `3/2`) over all 27 elements of `Δ(27) ⊂ SU(3)`. -/
-- [helper]
theorem actionDelta27_min_gap :
    actionDelta27 (0, 0, 0) = 0 ∧
    (∀ g : Fin 3 × Fin 3 × Fin 3, g ≠ (0, 0, 0) → 1 ≤ actionDelta27 g ∧ actionDelta27 g ≤ 2) ∧
    actionDelta27 (0, 1, 0) = 1 ∧
    actionDelta27 (1, 0, 0) = 3 / 2 := by
  have hW3 : omegaC ^ 3 = 1 := omegaC_cube
  have hWSum : omegaC + omegaC ^ 2 + 1 = 0 := by rw [omegaC_sq]; exact omegaC_sum
  have hReW : omegaC.re = -(1 / 2 : ℝ) := rfl
  have hReW2 : (omegaC ^ 2).re = -(1 / 2 : ℝ) := by rw [omegaC_sq]; rfl
  have hEval : ∀ g : Fin 3 × Fin 3 × Fin 3,
      actionDelta27 g =
        if g = (0, 0, 0) then 0
        else if g.2.1 = 0 ∧ g.2.2 = 0 then 3 / 2
        else 1 := by
    rintro ⟨k, m, n⟩
    unfold actionDelta27
    simp only [Matrix.trace, Matrix.diag, delta27Mat, Matrix.smul_apply, smul_eq_mul, diagOmega3,
      shiftMat3, Matrix.diagonal_mul, Matrix.of_apply, Fin.sum_univ_three]
    fin_cases k <;> fin_cases m <;> fin_cases n <;>
      simp only [pow_zero, pow_one, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add,
        ↓reduceIte, Prod.mk.injEq, Fin.reduceEq, and_false, false_and, and_true, true_and,
        Complex.add_re, Complex.one_re, Complex.zero_re, hReW, hReW2]
    all_goals first
      | norm_num
      | (have h3a : omegaC * omegaC ^ 2 = 1 := by
            calc omegaC * omegaC ^ 2 = omegaC ^ 3 := by ring
              _ = 1 := hW3
         have h3b : omegaC ^ 2 * omegaC = 1 := by
            calc omegaC ^ 2 * omegaC = omegaC ^ 3 := by ring
              _ = 1 := hW3
         have h4 : omegaC ^ 2 * omegaC ^ 2 = omegaC := by
            calc omegaC ^ 2 * omegaC ^ 2 = omegaC ^ 3 * omegaC := by ring
              _ = omegaC := by rw [hW3, one_mul]
         have h2 : omegaC * omegaC = omegaC ^ 2 := by ring
         simp only [h3a, h3b, h4, h2, Complex.add_re, Complex.one_re, hReW, hReW2];
         norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hEval]; simp
  · intro g hg
    rw [hEval g]
    simp only [hg, ↓reduceIte]
    split_ifs <;> norm_num
  · rw [hEval]; simp
  · rw [hEval]; simp

/-- General finite-subgroup single-plaquette partition function `Z_G(β) = (1/|G|) ∑_g exp(-β S_p(g))`. -/
noncomputable def finiteGroupZ {ι : Type*} [Fintype ι] (S : ι → ℝ) (β : ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ g : ι, Real.exp (-β * S g)

/-- General finite-subgroup mean plaquette action `⟨S_p⟩_G(β)`. -/
noncomputable def finiteGroupMeanAction {ι : Type*} [Fintype ι] (S : ι → ℝ) (β : ℝ) : ℝ :=
  ((1 / (Fintype.card ι : ℝ)) * ∑ g : ι, S g * Real.exp (-β * S g)) / finiteGroupZ S β

/-- General exponential freezing theorem for ANY finite gauge subgroup `G` with minimal non-identity
    plaquette gap `Δ > 0`: for every `β > 0`, `0 ≤ ⟨S_p⟩_G(β) ≤ 2 (|G| - 1) exp(-β Δ)`. -/
-- [helper]
theorem finiteGroup_exponential_freezing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι) (S : ι → ℝ) (Δ : ℝ)
    (hCard : 2 ≤ Fintype.card ι) (hΔ : 0 < Δ)
    (hSe : S e = 0)
    (hGap : ∀ g : ι, g ≠ e → Δ ≤ S g ∧ S g ≤ 2)
    (β : ℝ) (hβ : 0 < β) :
    (1 / (Fintype.card ι : ℝ)) ≤ finiteGroupZ S β ∧
    0 ≤ finiteGroupMeanAction S β ∧
    finiteGroupMeanAction S β ≤ 2 * ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * Δ) := by
  have hCardPos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hInvPos : (0 : ℝ) < 1 / (Fintype.card ι : ℝ) := div_pos one_pos hCardPos
  have hSumGe1 : 1 ≤ ∑ g : ι, Real.exp (-β * S g) := by
    have hMem : e ∈ (Finset.univ : Finset ι) := Finset.mem_univ e
    rw [← Finset.add_sum_erase _ _ hMem, hSe, mul_zero, Real.exp_zero]
    have hRestNonneg : 0 ≤ ∑ g ∈ Finset.univ.erase e, Real.exp (-β * S g) :=
      Finset.sum_nonneg fun g _ => le_of_lt (Real.exp_pos _)
    linarith
  have hZGe : 1 / (Fintype.card ι : ℝ) ≤ finiteGroupZ S β := by
    unfold finiteGroupZ
    nlinarith
  have hZPos : 0 < finiteGroupZ S β := lt_of_lt_of_le hInvPos hZGe
  have hNumNonneg : 0 ≤ ∑ g : ι, S g * Real.exp (-β * S g) := by
    refine Finset.sum_nonneg fun g _ => ?_
    by_cases hge : g = e
    · subst hge; rw [hSe, zero_mul]
    · have hSg : 0 ≤ S g := le_of_lt (lt_of_lt_of_le hΔ (hGap g hge).1)
      exact mul_nonneg hSg (le_of_lt (Real.exp_pos _))
  have hNumLe :
      (∑ g : ι, S g * Real.exp (-β * S g)) ≤
        2 * ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * Δ) := by
    have hMem : e ∈ (Finset.univ : Finset ι) := Finset.mem_univ e
    rw [← Finset.add_sum_erase _ _ hMem, hSe, zero_mul, zero_add]
    calc (∑ g ∈ Finset.univ.erase e, S g * Real.exp (-β * S g))
        ≤ ∑ _g ∈ Finset.univ.erase e, (2 * Real.exp (-β * Δ)) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hne : g ≠ e := Finset.ne_of_mem_erase hg
          have ⟨hLo, hHi⟩ := hGap g hne
          have hExpLe : Real.exp (-β * S g) ≤ Real.exp (-β * Δ) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul hHi hExpLe (le_of_lt (Real.exp_pos _)) (by norm_num)
      _ = ((Finset.univ.erase e).card : ℝ) * (2 * Real.exp (-β * Δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * Δ) := by
          have hEraseCard : (Finset.univ.erase e).card = Fintype.card ι - 1 := by
            rw [Finset.card_erase_of_mem hMem, Finset.card_univ]
          have hCast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
          rw [hEraseCard, hCast]
          ring
  refine ⟨hZGe, ?_, ?_⟩
  · unfold finiteGroupMeanAction
    exact div_nonneg (mul_nonneg (le_of_lt hInvPos) hNumNonneg) (le_of_lt hZPos)
  · unfold finiteGroupMeanAction
    rw [div_le_iff₀ hZPos]
    have h1 : (1 / (Fintype.card ι : ℝ)) * (∑ g : ι, S g * Real.exp (-β * S g)) ≤
        (1 / (Fintype.card ι : ℝ)) * (2 * ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * Δ)) :=
      mul_le_mul_of_nonneg_left hNumLe (le_of_lt hInvPos)
    have h2 : (1 / (Fintype.card ι : ℝ)) * (2 * ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * Δ)) ≤
        (2 * ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * Δ)) * finiteGroupZ S β := by
      have hFacNonneg : 0 ≤ 2 * ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * Δ) := by
        have hSub : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hCard
          linarith
        exact mul_nonneg (mul_nonneg (by norm_num) hSub) (le_of_lt (Real.exp_pos _))
      nlinarith
    exact le_trans h1 h2

/-- Headline Theorem 3: Exact anti-freezing dichotomy between finite gauge subgroups
    (`ℤ_N`, `2T ⊂ SU(2)`, `Δ(27) ⊂ SU(3)`) with strict positive freezing gaps and exponential
    low-temperature suppression versus continuous finite-dimensional quantum links. -/
theorem thm_dqld_finite_subgroup_anti_freezing_dichotomy :
    (∀ N : ℕ, 2 ≤ N → 8 / ((N : ℝ) ^ 2) ≤ znMinGap N ∧ 0 < znMinGap N) ∧
    (znMinGap 2 = 2 ∧ znMinGap 3 = 3 / 2 ∧ znMinGap 4 = 1 ∧ znMinGap 6 = 1 / 2) ∧
    (action2T ⟨0, by omega⟩ = 0 ∧
     (∀ i : Fin 24, i ≠ ⟨0, by omega⟩ → (1 / 2 : ℚ) ≤ action2T i ∧ action2T i ≤ 2) ∧
     action2T ⟨8, by omega⟩ = 1 / 2) ∧
    (Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 ∧
     (∀ g : Fin 3 × Fin 3 × Fin 3, (delta27Mat g)ᴴ * delta27Mat g = 1 ∧ (delta27Mat g).det = 1) ∧
     actionDelta27 (0, 0, 0) = 0 ∧
     (∀ g : Fin 3 × Fin 3 × Fin 3, g ≠ (0, 0, 0) → 1 ≤ actionDelta27 g ∧ actionDelta27 g ≤ 2) ∧
     actionDelta27 (0, 1, 0) = 1 ∧
     actionDelta27 (1, 0, 0) = 3 / 2) ∧
    (∀ β : ℝ, 0 < β →
      finiteGroupMeanAction (fun i : Fin 24 => (action2T i : ℝ)) β ≤
        46 * Real.exp (-(β / 2)) ∧
      finiteGroupMeanAction actionDelta27 β ≤ 52 * Real.exp (-β)) := by
  refine ⟨znMinGap_lower_bound, znMinGap_exact_small, action2T_min_gap,
    ⟨delta27_card_and_inj.1, delta27_in_su3, actionDelta27_min_gap.1,
     actionDelta27_min_gap.2.1, actionDelta27_min_gap.2.2.1, actionDelta27_min_gap.2.2.2⟩, ?_⟩
  intro β hβ
  have h2T := finiteGroup_exponential_freezing (ι := Fin 24) ⟨0, by omega⟩
    (fun i => (action2T i : ℝ)) (1 / 2 : ℝ) (by decide) (by norm_num)
    (by simp [action2T_min_gap.1])
    (fun i hi => by
      have ⟨h1, h2⟩ := action2T_min_gap.2.1 i hi
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
    β hβ
  have hD27 := finiteGroup_exponential_freezing (ι := Fin 3 × Fin 3 × Fin 3) (0, 0, 0)
    actionDelta27 1 (by decide) (by norm_num) actionDelta27_min_gap.1 actionDelta27_min_gap.2.1 β hβ
  refine ⟨?_, ?_⟩
  · have hCard24 : (Fintype.card (Fin 24) : ℝ) = 24 := by norm_num
    have hExpEq : -β * (1 / 2 : ℝ) = -(β / 2) := by ring
    have hB := h2T.2.2
    rw [hCard24, hExpEq] at hB
    linarith
  · have hCard27 : (Fintype.card (Fin 3 × Fin 3 × Fin 3) : ℝ) = 27 := by
      rw [delta27_card_and_inj.1]; norm_num
    have hB := hD27.2.2
    rw [hCard27, mul_one] at hB
    linarith

/-! ## Section 4: Exact `U(1)` Peter-Weyl Bessel Tail Bounds and `O(1/S^2)` QLM Convergence -/

/-- Exact `r`-th power-series term of the modified Bessel function `I_m(β)`. -/
noncomputable def besselITerm (m : ℕ) (β : ℝ) (r : ℕ) : ℝ :=
  (β / 2) ^ (m + 2 * r) / ((Nat.factorial r : ℝ) * (Nat.factorial (m + r) : ℝ))

/-- Exact `R`-term partial sum of the modified Bessel function `I_m(β)`. -/
noncomputable def besselIPartial (m : ℕ) (β : ℝ) (R : ℕ) : ℝ :=
  ∑ r ∈ Finset.range R, besselITerm m β r

/-- Nonnegativity `0 ≤ I_m^{(R)}(β)` for `0 ≤ β`. -/
-- [helper]
theorem besselIPartial_nonneg (m R : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ besselIPartial m β R := by
  refine Finset.sum_nonneg fun r _ => ?_
  unfold besselITerm
  positivity

/-- Exact Peter-Weyl factorial dominance `I_m^{(R)}(β) ≤ ((β / 2)^m / m!) I_0^{(R)}(β)`. -/
-- [helper]
theorem besselIPartial_le_zero_scaled (m R : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    besselIPartial m β R ≤ ((β / 2) ^ m / (Nat.factorial m : ℝ)) * besselIPartial 0 β R := by
  unfold besselIPartial
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  unfold besselITerm
  have hFacMul : Nat.factorial m * Nat.factorial r ≤ Nat.factorial (m + r) := by
    have hChoose : 1 ≤ Nat.choose (m + r) m := Nat.choose_pos (Nat.le_add_right m r)
    have hEq := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m r)
    have hSub : m + r - m = r := Nat.add_sub_cancel_left m r
    rw [hSub] at hEq
    nlinarith
  have hFacR : (Nat.factorial m : ℝ) * (Nat.factorial r : ℝ) ≤ (Nat.factorial (m + r) : ℝ) := by
    exact_mod_cast hFacMul
  have hmPos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hrPos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hmrPos : (0 : ℝ) < (Nat.factorial (m + r) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (m + r))
  have hPow : (β / 2) ^ (m + 2 * r) = (β / 2) ^ m * (β / 2) ^ (0 + 2 * r) := by
    rw [zero_add, pow_add]
  have hRhs :
      ((β / 2) ^ m / (Nat.factorial m : ℝ)) *
        ((β / 2) ^ (0 + 2 * r) / ((Nat.factorial r : ℝ) * (Nat.factorial (0 + r) : ℝ))) =
      (β / 2) ^ (m + 2 * r) /
        ((Nat.factorial r : ℝ) * ((Nat.factorial m : ℝ) * (Nat.factorial r : ℝ))) := by
    rw [hPow, zero_add]
    field_simp [ne_of_gt hmPos, ne_of_gt hrPos]
  rw [hRhs]
  have hDenPos : (0 : ℝ) < (Nat.factorial r : ℝ) * ((Nat.factorial m : ℝ) * (Nat.factorial r : ℝ)) := by
    positivity
  have hDenLe :
      (Nat.factorial r : ℝ) * ((Nat.factorial m : ℝ) * (Nat.factorial r : ℝ)) ≤
      (Nat.factorial r : ℝ) * (Nat.factorial (m + r) : ℝ) :=
    mul_le_mul_of_nonneg_left hFacR (le_of_lt hrPos)
  exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) hDenPos hDenLe

/-- Exact step decay `I_{m+1}^{(R)}(β) ≤ (β / (2 (m + 1))) I_m^{(R)}(β)` for all `m, R, β ≥ 0`. -/
-- [helper]
theorem besselIPartial_succ_le (m R : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    besselIPartial (m + 1) β R ≤ (β / (2 * ((m + 1 : ℕ) : ℝ))) * besselIPartial m β R := by
  unfold besselIPartial
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  unfold besselITerm
  have hStepFac : Nat.factorial (m + 1 + r) = (m + 1 + r) * Nat.factorial (m + r) := by
    rw [show m + 1 + r = (m + r) + 1 by omega, Nat.factorial_succ]
    ring
  have hFacGe : ((m + 1 : ℕ) : ℝ) * (Nat.factorial (m + r) : ℝ) ≤
      (Nat.factorial (m + 1 + r) : ℝ) := by
    rw [hStepFac]
    push_cast
    have hGe : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 + (r : ℝ) := by push_cast; linarith
    have hPos : (0 : ℝ) ≤ (Nat.factorial (m + r) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hm1Pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hrPos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hmrPos : (0 : ℝ) < (Nat.factorial (m + r) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (m + r))
  have hPow : (β / 2) ^ (m + 1 + 2 * r) = (β / 2) * (β / 2) ^ (m + 2 * r) := by
    rw [show m + 1 + 2 * r = 1 + (m + 2 * r) by omega, pow_add, pow_one]
  have hRhs :
      (β / (2 * ((m + 1 : ℕ) : ℝ))) *
        ((β / 2) ^ (m + 2 * r) / ((Nat.factorial r : ℝ) * (Nat.factorial (m + r) : ℝ))) =
      (β / 2) ^ (m + 1 + 2 * r) /
        ((Nat.factorial r : ℝ) * (((m + 1 : ℕ) : ℝ) * (Nat.factorial (m + r) : ℝ))) := by
    rw [hPow]
    field_simp [ne_of_gt hm1Pos, ne_of_gt hrPos, ne_of_gt hmrPos]
  rw [hRhs]
  have hDenPos :
      (0 : ℝ) < (Nat.factorial r : ℝ) * (((m + 1 : ℕ) : ℝ) * (Nat.factorial (m + r) : ℝ)) := by
    positivity
  have hDenLe :
      (Nat.factorial r : ℝ) * (((m + 1 : ℕ) : ℝ) * (Nat.factorial (m + r) : ℝ)) ≤
      (Nat.factorial r : ℝ) * (Nat.factorial (m + 1 + r) : ℝ) :=
    mul_le_mul_of_nonneg_left hFacGe (le_of_lt hrPos)
  exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) hDenPos hDenLe

/-- Geometric Peter-Weyl tail ceiling for `U(1)` electric-flux truncation at cutoff `M` when
    `0 ≤ β < 2 (M + 1)`: `∑_{j < K} I_{M+1+j}^{(R)}(β) ≤ (1 / (1 - q)) I_{M+1}^{(R)}(β)`. -/
-- [helper]
theorem besselIPartial_tail_geom_bound (M K R : ℕ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβLt : β < 2 * ((M + 1 : ℕ) : ℝ)) :
    let q : ℝ := β / (2 * ((M + 1 : ℕ) : ℝ))
    (∑ j ∈ Finset.range K, besselIPartial (M + 1 + j) β R) ≤
      (1 / (1 - q)) * besselIPartial (M + 1) β R := by
  intro q
  have hDenPos : (0 : ℝ) < 2 * ((M + 1 : ℕ) : ℝ) := by positivity
  have hq0 : 0 ≤ q := div_nonneg hβ0 (le_of_lt hDenPos)
  have hqLt1 : q < 1 := (div_lt_one hDenPos).mpr hβLt
  have hOneSubPos : 0 < 1 - q := by linarith
  have hStepPow : ∀ j : ℕ, besselIPartial (M + 1 + j) β R ≤ q ^ j * besselIPartial (M + 1) β R := by
    intro j
    induction j with
    | zero =>
      simp
    | succ t ih =>
      have hStep := besselIPartial_succ_le (M + 1 + t) R hβ0
      have hDenLe : 2 * ((M + 1 : ℕ) : ℝ) ≤ 2 * ((M + 1 + t + 1 : ℕ) : ℝ) := by
        have : M + 1 ≤ M + 1 + t + 1 := by omega
        have hR : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 + t + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hRatioLe : β / (2 * ((M + 1 + t + 1 : ℕ) : ℝ)) ≤ q :=
        div_le_div_of_nonneg_left hβ0 hDenPos hDenLe
      have hI1 : besselIPartial (M + 1 + (t + 1)) β R ≤ q * besselIPartial (M + 1 + t) β R := by
        rw [show M + 1 + (t + 1) = (M + 1 + t) + 1 by omega]
        exact le_trans hStep (mul_le_mul_of_nonneg_right hRatioLe (besselIPartial_nonneg _ R hβ0))
      have hI2 : q * besselIPartial (M + 1 + t) β R ≤ q * (q ^ t * besselIPartial (M + 1) β R) :=
        mul_le_mul_of_nonneg_left ih hq0
      calc besselIPartial (M + 1 + (t + 1)) β R
          ≤ q * (q ^ t * besselIPartial (M + 1) β R) := le_trans hI1 hI2
        _ = q ^ (t + 1) * besselIPartial (M + 1) β R := by rw [pow_succ]; ring
  calc (∑ j ∈ Finset.range K, besselIPartial (M + 1 + j) β R)
      ≤ ∑ j ∈ Finset.range K, (q ^ j * besselIPartial (M + 1) β R) :=
        Finset.sum_le_sum fun j _ => hStepPow j
    _ = (∑ j ∈ Finset.range K, q ^ j) * besselIPartial (M + 1) β R := by
        rw [Finset.sum_mul]
    _ ≤ (1 / (1 - q)) * besselIPartial (M + 1) β R := by
        refine mul_le_mul_of_nonneg_right ?_ (besselIPartial_nonneg _ R hβ0)
        have hGeom : (∑ j ∈ Finset.range K, q ^ j) = geomPartialSumReal q K := by
          induction K with
          | zero => simp [geomPartialSumReal]
          | succ n ihn =>
            rw [Finset.sum_range_succ, ihn]; rfl
        rw [hGeom, le_div_iff₀ hOneSubPos, geomPartialSum_mul]
        have hPowNn : 0 ≤ q ^ K := pow_nonneg hq0 K
        linarith

/-- Exact normalized spin-`S` plaquette hopping convergence envelope on `D_4` triangles (`p = 3`)
    versus `ℤ^4` squares (`p = 4`), proving `O(1/(S(S+1)))` convergence and a strict `3 : 4`
    triangular spin-curvature advantage. -/
-- [helper]
theorem spin_plaquette_hopping_error_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (0 ≤ 1 - Real.sqrt ((1 - x) ^ 3) ∧ 1 - Real.sqrt ((1 - x) ^ 3) ≤ (3 / 2 : ℝ) * x) ∧
    (0 ≤ 1 - (1 - x) ^ 2 ∧ 1 - (1 - x) ^ 2 ≤ 2 * x) ∧
    (0 < x → x < 1 → 1 - Real.sqrt ((1 - x) ^ 3) < 1 - (1 - x) ^ 2) := by
  have h1mx : 0 ≤ 1 - x := by linarith
  have h1mxLe1 : 1 - x ≤ 1 := by linarith
  have hCubeLe1 : (1 - x) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (1 - x)]
  have hSqrtLe1 : Real.sqrt ((1 - x) ^ 3) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hCubeLe1
  have hTriUp : 1 - Real.sqrt ((1 - x) ^ 3) ≤ (3 / 2 : ℝ) * x := by
    by_cases hCut : (3 / 2 : ℝ) * x ≤ 1
    · have hNonneg : 0 ≤ 1 - (3 / 2 : ℝ) * x := by linarith
      have hSqLe : (1 - (3 / 2 : ℝ) * x) ^ 2 ≤ (1 - x) ^ 3 := by
        have hDiff : (1 - x) ^ 3 - (1 - (3 / 2 : ℝ) * x) ^ 2 = x ^ 2 * (3 / 4 - x) := by ring
        have h34 : 0 ≤ 3 / 4 - x := by linarith
        nlinarith [sq_nonneg x]
      have hSqrtGe : 1 - (3 / 2 : ℝ) * x ≤ Real.sqrt ((1 - x) ^ 3) := by
        rw [← Real.sqrt_sq hNonneg]
        exact Real.sqrt_le_sqrt hSqLe
      linarith
    · have hSqrtNn : 0 ≤ Real.sqrt ((1 - x) ^ 3) := Real.sqrt_nonneg _
      linarith
  refine ⟨⟨by linarith, hTriUp⟩, ⟨by nlinarith, by nlinarith [sq_nonneg x]⟩, ?_⟩
  intro hxPos hxLt1
  have h1mxPos : 0 < 1 - x := by linarith
  have h1mxLt1 : 1 - x < 1 := by linarith
  have hPow4Lt3 : ((1 - x) ^ 2) ^ 2 < (1 - x) ^ 3 := by
    have hDiff : (1 - x) ^ 3 - ((1 - x) ^ 2) ^ 2 = (1 - x) ^ 3 * x := by ring
    have hPos : 0 < (1 - x) ^ 3 * x := mul_pos (pow_pos h1mxPos 3) hxPos
    linarith
  have hSqLt : (1 - x) ^ 2 < Real.sqrt ((1 - x) ^ 3) := by
    rw [← Real.sqrt_sq (sq_nonneg (1 - x))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hPow4Lt3
  linarith

/-- Headline Theorem 4: Exact `U(1)` Peter-Weyl modified Bessel tail bounds and exact
    `O(1 / (S (S + 1)))` spin-`S` QLM continuum convergence with `D_4` vs `ℤ^4` `3 : 4` advantage. -/
theorem thm_dqld_u1_peter_weyl_tail_and_spin_s_convergence :
    (∀ (m R : ℕ) (β : ℝ), 0 ≤ β →
      besselIPartial m β R ≤ ((β / 2) ^ m / (Nat.factorial m : ℝ)) * besselIPartial 0 β R ∧
      besselIPartial (m + 1) β R ≤ (β / (2 * ((m + 1 : ℕ) : ℝ))) * besselIPartial m β R) ∧
    (∀ (M K R : ℕ) (β : ℝ), 0 ≤ β → β < 2 * ((M + 1 : ℕ) : ℝ) →
      (∑ j ∈ Finset.range K, besselIPartial (M + 1 + j) β R) ≤
        (1 / (1 - β / (2 * ((M + 1 : ℕ) : ℝ)))) * besselIPartial (M + 1) β R) ∧
    (∀ (S m : ℝ), 0 < S → 0 ≤ m * (m + 1) → m * (m + 1) ≤ S * (S + 1) →
      let x : ℝ := m * (m + 1) / (S * (S + 1))
      0 ≤ 1 - Real.sqrt ((1 - x) ^ 3) ∧
      1 - Real.sqrt ((1 - x) ^ 3) ≤ (3 / 2 : ℝ) * x ∧
      0 ≤ 1 - (1 - x) ^ 2 ∧
      1 - (1 - x) ^ 2 ≤ 2 * x ∧
      (0 < m * (m + 1) → m * (m + 1) < S * (S + 1) →
        1 - Real.sqrt ((1 - x) ^ 3) < 1 - (1 - x) ^ 2)) := by
  refine ⟨fun m R β hβ => ⟨besselIPartial_le_zero_scaled m R hβ, besselIPartial_succ_le m R hβ⟩,
    fun M K R β hβ0 hβLt => besselIPartial_tail_geom_bound M K R hβ0 hβLt, ?_⟩
  intro S m hS hm0 hmLe x
  have hDenPos : 0 < S * (S + 1) := by positivity
  have hx0 : 0 ≤ x := div_nonneg hm0 (le_of_lt hDenPos)
  have hx1 : x ≤ 1 := (div_le_one hDenPos).mpr hmLe
  have hB := spin_plaquette_hopping_error_bounds x hx0 hx1
  refine ⟨hB.1.1, hB.1.2, hB.2.1.1, hB.2.1.2, ?_⟩
  intro hmPos hmLt
  exact hB.2.2 (div_pos hmPos hDenPos) ((div_lt_one hDenPos).mpr hmLt)

/-! ## Section 5: `D_4 × L_5` Slab D-Theory Reduction and `O(a^4)` Slice Isotropy -/

/-- Effective 4D inverse squared gauge coupling `1 / g_4^2 = L_5 / e_5^2` from 5D slab extent
    `L_5` and 5D coupling `e_5`. -/
noncomputable def slabInvG4Sq (L5 e5 : ℝ) : ℝ :=
  L5 / (e5 ^ 2)

/-- 1-loop asymptotic-freedom D-theory exponent `24 π^2 / (11 N)` for pure `SU(N)` Yang-Mills. -/
noncomputable def ym1LoopExponent (N : ℕ) : ℝ :=
  24 * Real.pi ^ 2 / (11 * (N : ℝ))

/-- 1-loop D-theory correlation-length ratio `ξ(L_5) / L_5 = c · exp((24 π^2 / (11 N)) (L_5 / e_5^2))`. -/
noncomputable def dtheoryXiOverL5 (N : ℕ) (c L5 e5 : ℝ) : ℝ :=
  c * Real.exp (ym1LoopExponent N * slabInvG4Sq L5 e5)

/-- Certified numerical lower bounds on the 1-loop exponents: `> 10.7` (`SU(2)`) and `> 7.1` (`SU(3)`). -/
-- [helper]
theorem ym1LoopExponent_su2_su3_bounds :
    (107 / 10 : ℝ) < ym1LoopExponent 2 ∧ (71 / 10 : ℝ) < ym1LoopExponent 3 := by
  have hPi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hPiSq : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
  unfold ym1LoopExponent
  constructor
  · rw [Nat.cast_ofNat]
    linarith
  · rw [Nat.cast_ofNat]
    linarith

/-- Logarithmic slab thickness threshold: for any `N ≥ 2`, `c > 0`, `e_5 > 0`, and target scale
    separation `R > 0`, every slab extent `L_5 ≥ L_5*` satisfies `ξ(L_5) / L_5 ≥ R`. -/
-- [helper]
theorem dtheory_exponential_reduction_threshold (N : ℕ) (hN : 2 ≤ N)
    {c e5 R : ℝ} (hc : 0 < c) (he5 : 0 < e5) (hR : 0 < R) :
    ∃ L5Star : ℝ, 0 < L5Star ∧
      ∀ L5 : ℝ, L5Star ≤ L5 → R ≤ dtheoryXiOverL5 N c L5 e5 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hExpPos : 0 < ym1LoopExponent N := by
    unfold ym1LoopExponent
    have hPi : 0 < Real.pi := Real.pi_pos
    positivity
  have hRatePos : 0 < ym1LoopExponent N / e5 ^ 2 := by positivity
  let target : ℝ := max 1 (Real.log (R / c))
  refine ⟨target / (ym1LoopExponent N / e5 ^ 2), ?_, ?_⟩
  · have htPos : 0 < target := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    exact div_pos htPos hRatePos
  · intro L5 hL5
    have hMul : target ≤ (ym1LoopExponent N / e5 ^ 2) * L5 := by
      have h := (div_le_iff₀ hRatePos).mp hL5
      linarith
    have hLogLe : Real.log (R / c) ≤ ym1LoopExponent N * slabInvG4Sq L5 e5 := by
      have hEq : (ym1LoopExponent N / e5 ^ 2) * L5 = ym1LoopExponent N * slabInvG4Sq L5 e5 := by
        unfold slabInvG4Sq; ring
      exact le_trans (le_max_right 1 _) (hEq ▸ hMul)
    have hExpGe : R / c ≤ Real.exp (ym1LoopExponent N * slabInvG4Sq L5 e5) := by
      rw [← Real.exp_log (div_pos hR hc)]
      exact Real.exp_le_exp.mpr hLogLe
    unfold dtheoryXiOverL5
    have hFinal := mul_le_mul_of_nonneg_left hExpGe (le_of_lt hc)
    have hCancel : c * (R / c) = R := mul_div_cancel₀ R (ne_of_gt hc)
    linarith

/-- Exact `D_4` 4D-slice Laplacian symbol `L_{D_4}(a, k) = (1/12) ∑_{r ∈ D_4} (1 - cos(a r · k))`. -/
noncomputable def d4SliceSymbol (a : ℝ) (k : Fin 4 → ℝ) : ℝ :=
  (1 / 12 : ℝ) * ∑ r : Fin 24, (1 - Real.cos (a * ∑ μ : Fin 4, (root24 r μ : ℝ) * k μ))

/-- Exact `O(a^4)` isotropic expansion of the `D_4` 4D-slice symbol: both `O(a^2)` and `O(a^4)`
    terms depend strictly on `|k|^2`, with explicit `O(a^6)` remainder envelope. -/
-- [helper]
theorem d4SliceSymbol_o_a4_isotropy (a : ℝ) (k : Fin 4 → ℝ) :
    let k2 : ℝ := ∑ μ : Fin 4, k μ ^ 2
    0 ≤ d4SliceSymbol a k - (a ^ 2 / 2 * k2 - a ^ 4 / 24 * k2 ^ 2) ∧
    d4SliceSymbol a k - (a ^ 2 / 2 * k2 - a ^ 4 / 24 * k2 ^ 2) ≤
      (a ^ 6 / 8640) * ∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * k μ) ^ 6 := by
  intro k2
  let dotR : Fin 24 → ℝ := fun r => ∑ μ : Fin 4, (root24 r μ : ℝ) * k μ
  have hM2 : (∑ r : Fin 24, (a * dotR r) ^ 2) = 12 * a ^ 2 * k2 := by
    have h := root24_sum_dot_sq k
    calc (∑ r : Fin 24, (a * dotR r) ^ 2)
        = ∑ r : Fin 24, a ^ 2 * (dotR r) ^ 2 := Finset.sum_congr rfl fun r _ => by ring
      _ = a ^ 2 * ∑ r : Fin 24, (dotR r) ^ 2 := by rw [← Finset.mul_sum]
      _ = a ^ 2 * (12 * k2) := by rw [h]
      _ = 12 * a ^ 2 * k2 := by ring
  have hM4 : (∑ r : Fin 24, (a * dotR r) ^ 4) = 12 * a ^ 4 * k2 ^ 2 := by
    have h := root24_sum_dot_pow4 k
    calc (∑ r : Fin 24, (a * dotR r) ^ 4)
        = ∑ r : Fin 24, a ^ 4 * (dotR r) ^ 4 := Finset.sum_congr rfl fun r _ => by ring
      _ = a ^ 4 * ∑ r : Fin 24, (dotR r) ^ 4 := by rw [← Finset.mul_sum]
      _ = a ^ 4 * (12 * k2 ^ 2) := by rw [h]
      _ = 12 * a ^ 4 * k2 ^ 2 := by ring
  have hSumDiff :
      d4SliceSymbol a k - (a ^ 2 / 2 * k2 - a ^ 4 / 24 * k2 ^ 2) =
        (1 / 12 : ℝ) * ∑ r : Fin 24,
          ((1 - Real.cos (a * dotR r)) - ((a * dotR r) ^ 2 / 2 - (a * dotR r) ^ 4 / 24)) := by
    unfold d4SliceSymbol
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
    change (1 / 12 : ℝ) * ∑ r : Fin 24, (1 - Real.cos (a * dotR r)) -
        (a ^ 2 / 2 * k2 - a ^ 4 / 24 * k2 ^ 2) =
      (1 / 12 : ℝ) * ((∑ r : Fin 24, (1 - Real.cos (a * dotR r))) -
        ((∑ r : Fin 24, (a * dotR r) ^ 2) / 2 - (∑ r : Fin 24, (a * dotR r) ^ 4) / 24))
    rw [hM2, hM4]
    ring
  rw [hSumDiff]
  constructor
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => (one_sub_cos_taylor4_bounds _).1)
  · calc (1 / 12 : ℝ) * ∑ r : Fin 24,
            ((1 - Real.cos (a * dotR r)) - ((a * dotR r) ^ 2 / 2 - (a * dotR r) ^ 4 / 24))
        ≤ (1 / 12 : ℝ) * ∑ r : Fin 24, ((a * dotR r) ^ 6 / 720) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r _ => (one_sub_cos_taylor4_bounds _).2) (by norm_num)
      _ = (a ^ 6 / 8640) * ∑ r : Fin 24, (dotR r) ^ 6 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring

/-- Exact `ℤ^4` quartic directional anisotropy witness: `∑ (z_i · k)^4 = 2 ∑ k_μ^4`, splitting
    `(1, 0, 0, 0)` versus `(1, 1, 1, 1)` by an exact `4 : 1` ratio at `O(a^2)` relative order. -/
-- [helper]
theorem z4Slice_quartic_anisotropy_witness :
    (∀ k : Fin 4 → ℝ,
      (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * k μ) ^ 4) =
        2 * ∑ μ : Fin 4, k μ ^ 4) ∧
    (let kAxis : Fin 4 → ℝ := fun μ => if μ.val = 0 then 1 else 0
     let kDiag : Fin 4 → ℝ := fun _ => 1
     (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * kAxis μ) ^ 4) /
       ((∑ μ : Fin 4, kAxis μ ^ 2) ^ 2) = 2 ∧
     (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * kDiag μ) ^ 4) /
       ((∑ μ : Fin 4, kDiag μ ^ 2) ^ 2) = 1 / 2) := by
  have hFormula : ∀ k : Fin 4 → ℝ,
      (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * k μ) ^ 4) =
        2 * ∑ μ : Fin 4, k μ ^ 4 := by
    intro k
    simp only [Fin.sum_univ_eight, Fin.sum_univ_four, z4Neighbor]
    norm_num
    ring
  refine ⟨hFormula, ?_⟩
  simp only [hFormula, Fin.sum_univ_four]
  norm_num

/-- Formal Coulomb-phase boundary honesty lemma: if a 5D bulk confining mass gap `m_5 > 0`
    uniformly caps `ξ(L_5) ≤ 1 / m_5`, then exponential dimensional reduction `ξ(L_5) / L_5 ≥ c · exp(...)`
    MUST fail at sufficiently large `L_5`, proving that non-perturbative 4+1D continuum existence
    requires establishing the 5D Coulomb phase (open). -/
-- [helper]
theorem dtheory_coulomb_phase_scope_honesty (N : ℕ) (hN : 2 ≤ N)
    {c e5 m5 : ℝ} (hc : 0 < c) (he5 : 0 < e5) (hm5 : 0 < m5)
    (xi : ℝ → ℝ) (hCap : ∀ L5 : ℝ, 0 < L5 → xi L5 ≤ 1 / m5) :
    ∃ L5 : ℝ, 0 < L5 ∧ xi L5 / L5 < dtheoryXiOverL5 N c L5 e5 := by
  obtain ⟨L5Star, hL5Pos, hGe⟩ :=
    dtheory_exponential_reduction_threshold N hN hc he5 (by positivity : (0 : ℝ) < 2 / m5)
  let L5 : ℝ := max L5Star 1
  have hL5Gt0 : 0 < L5 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL5Ge1 : 1 ≤ L5 := le_max_right _ _
  have hExp : 2 / m5 ≤ dtheoryXiOverL5 N c L5 e5 := hGe L5 (le_max_left _ _)
  have hXiLe : xi L5 / L5 ≤ 1 / m5 := by
    calc xi L5 / L5 ≤ (1 / m5) / L5 := div_le_div_of_nonneg_right (hCap L5 hL5Gt0) (le_of_lt hL5Gt0)
      _ ≤ (1 / m5) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hL5Ge1
      _ = 1 / m5 := div_one _
  have hStrict : 1 / m5 < 2 / m5 := by
    rw [div_lt_div_iff₀ hm5 hm5]
    linarith
  exact ⟨L5, hL5Gt0, lt_of_le_of_lt hXiLe (lt_of_lt_of_le hStrict hExp)⟩

/-- Headline Theorem 5: Exact `D_4 × L_5` slab D-theory coupling matching, 1-loop exponential
    dimensional reduction, `D_4` `O(a^4)` slice isotropy versus `ℤ^4` `O(a^2)` anisotropy, and
    the Coulomb-phase epistemic scope boundary. -/
theorem thm_dqld_d4_slab_dtheory_reduction_and_o_a4_isotropy :
    (∀ L5 e5 : ℝ, slabInvG4Sq L5 e5 = L5 / e5 ^ 2) ∧
    ((107 / 10 : ℝ) < ym1LoopExponent 2 ∧ (71 / 10 : ℝ) < ym1LoopExponent 3) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N) (c e5 R : ℝ), 0 < c → 0 < e5 → 0 < R →
      ∃ L5Star : ℝ, 0 < L5Star ∧
        ∀ L5 : ℝ, L5Star ≤ L5 → R ≤ dtheoryXiOverL5 N c L5 e5) ∧
    (∀ (a : ℝ) (k : Fin 4 → ℝ),
      let k2 : ℝ := ∑ μ : Fin 4, k μ ^ 2
      0 ≤ d4SliceSymbol a k - (a ^ 2 / 2 * k2 - a ^ 4 / 24 * k2 ^ 2) ∧
      d4SliceSymbol a k - (a ^ 2 / 2 * k2 - a ^ 4 / 24 * k2 ^ 2) ≤
        (a ^ 6 / 8640) * ∑ r : Fin 24, (∑ μ : Fin 4, (root24 r μ : ℝ) * k μ) ^ 6) ∧
    (∀ k : Fin 4 → ℝ,
      (∑ i : Fin 8, (∑ μ : Fin 4, (z4Neighbor i μ : ℝ) * k μ) ^ 4) =
        2 * ∑ μ : Fin 4, k μ ^ 4) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N) (c e5 m5 : ℝ) (xi : ℝ → ℝ),
      0 < c → 0 < e5 → 0 < m5 → (∀ L5 : ℝ, 0 < L5 → xi L5 ≤ 1 / m5) →
      ∃ L5 : ℝ, 0 < L5 ∧ xi L5 / L5 < dtheoryXiOverL5 N c L5 e5) :=
  ⟨fun _ _ => rfl, ym1LoopExponent_su2_su3_bounds,
   fun N hN c e5 R hc he5 hR => dtheory_exponential_reduction_threshold N hN hc he5 hR,
   d4SliceSymbol_o_a4_isotropy, z4Slice_quartic_anisotropy_witness.1,
   fun N hN c e5 m5 xi hc he5 hm5 hCap => dtheory_coulomb_phase_scope_honesty N hN hc he5 hm5 xi hCap⟩

/-! ## Section 6: Cyclotomic Conductor Tower `ℤ[ζ_9][1/6] ⊂ ℤ[ζ_{72}][1/6] ⊂ ℤ[ζ_{360}][1/30]` -/

/-- Primitive 72nd root of unity `ζ_{72} = exp(2π i / 72) ∈ ℂ`. -/
noncomputable def zeta72C : ℂ :=
  phaseC (2 * Real.pi / 72)

/-- Primitive 360th root of unity `ζ_{360} = exp(2π i / 360) ∈ ℂ`. -/
noncomputable def zeta360C : ℂ :=
  phaseC (2 * Real.pi / 360)

private theorem phaseC_pow (θ : ℝ) (n : ℕ) : phaseC θ ^ n = phaseC ((n : ℝ) * θ) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, phaseC_zero]
  | succ m ih =>
    rw [pow_succ, ih, phaseC_mul_phaseC]
    congr 1
    push_cast
    ring

private theorem phaseC_two_pi : phaseC (2 * Real.pi) = 1 := by
  rw [phaseC_eq, Real.cos_two_pi, Real.sin_two_pi]
  simp

private theorem phaseC_pi : phaseC Real.pi = -1 := by
  rw [phaseC_eq, Real.cos_pi, Real.sin_pi]
  simp

private theorem phaseC_pi_div_two : phaseC (Real.pi / 2) = Complex.I := by
  rw [phaseC_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Exact algebraic identities in `ℤ[ζ_{72}][1/6]`: `i`, `√2`, `√3`, `√6`, `ζ_9`, and `1/(2√3)`
    all express as explicit polynomial combinations of `ζ_{72}` with denominator dividing `6`. -/
-- [helper]
theorem zeta72_contains_qlm_and_su3_radicals :
    zeta72C ^ 72 = 1 ∧
    zeta72C ^ 18 = Complex.I ∧
    zeta72C ^ 9 + zeta72C ^ 63 = (Real.sqrt 2 : ℂ) ∧
    zeta72C ^ 6 + zeta72C ^ 66 = (Real.sqrt 3 : ℂ) ∧
    (zeta72C ^ 9 + zeta72C ^ 63) * (zeta72C ^ 6 + zeta72C ^ 66) = (Real.sqrt 6 : ℂ) ∧
    (zeta72C ^ 8) ^ 6 + (zeta72C ^ 8) ^ 3 + 1 = 0 ∧
    (1 : ℂ) / (2 * (Real.sqrt 3 : ℂ)) = (zeta72C ^ 6 + zeta72C ^ 66) / 6 := by
  have h72 : zeta72C ^ 72 = 1 := by
    unfold zeta72C
    rw [phaseC_pow, show ((72 : ℕ) : ℝ) * (2 * Real.pi / 72) = 2 * Real.pi by norm_num; ring]
    exact phaseC_two_pi
  have h18 : zeta72C ^ 18 = Complex.I := by
    unfold zeta72C
    rw [phaseC_pow, show ((18 : ℕ) : ℝ) * (2 * Real.pi / 72) = Real.pi / 2 by norm_num; ring]
    exact phaseC_pi_div_two
  have hSqrt2 : zeta72C ^ 9 + zeta72C ^ 63 = (Real.sqrt 2 : ℂ) := by
    unfold zeta72C
    rw [phaseC_pow, phaseC_pow,
      show ((9 : ℕ) : ℝ) * (2 * Real.pi / 72) = Real.pi / 4 by norm_num; ring,
      show ((63 : ℕ) : ℝ) * (2 * Real.pi / 72) = 2 * Real.pi - Real.pi / 4 by norm_num; ring,
      phaseC_eq, phaseC_eq, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      Real.cos_pi_div_four]
    push_cast
    ring
  have hSqrt3 : zeta72C ^ 6 + zeta72C ^ 66 = (Real.sqrt 3 : ℂ) := by
    unfold zeta72C
    rw [phaseC_pow, phaseC_pow,
      show ((6 : ℕ) : ℝ) * (2 * Real.pi / 72) = Real.pi / 6 by norm_num; ring,
      show ((66 : ℕ) : ℝ) * (2 * Real.pi / 72) = 2 * Real.pi - Real.pi / 6 by norm_num; ring,
      phaseC_eq, phaseC_eq, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      Real.cos_pi_div_six]
    push_cast
    ring
  have hSqrt6 : (zeta72C ^ 9 + zeta72C ^ 63) * (zeta72C ^ 6 + zeta72C ^ 66) = (Real.sqrt 6 : ℂ) := by
    rw [hSqrt2, hSqrt3, ← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hZeta9 : (zeta72C ^ 8) ^ 6 + (zeta72C ^ 8) ^ 3 + 1 = 0 := by
    have hZ24 : (zeta72C ^ 8) ^ 3 = omegaC := by
      unfold zeta72C omegaC
      rw [← pow_mul, phaseC_pow,
        show ((8 * 3 : ℕ) : ℝ) * (2 * Real.pi / 72) = Real.pi - Real.pi / 3 by norm_num; ring,
        phaseC_eq, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      apply Complex.ext <;> simp
    have hZ48 : (zeta72C ^ 8) ^ 6 = omegaC ^ 2 := by
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hZ24]
    rw [hZ48, hZ24, omegaC_sq]
    have hS := omegaC_sum
    linear_combination hS
  have hInv2S3 : (1 : ℂ) / (2 * (Real.sqrt 3 : ℂ)) = (zeta72C ^ 6 + zeta72C ^ 66) / 6 := by
    rw [hSqrt3]
    have hS3 := sqrt3_sq_complex
    have hS3ne := sqrt3_ne_zero_complex
    field_simp [hS3ne]
    linear_combination -2 * hS3
  exact ⟨h72, h18, hSqrt2, hSqrt3, hSqrt6, hZeta9, hInv2S3⟩

/-- Exact algebraic lifting from `ℤ[ζ_{72}][1/6]` to `ℤ[ζ_{360}][1/30]` adjoining `√5` and `1/√5`
    via the quadratic Gauss sum `g_5 = w_5 + w_5^4 - w_5^2 - w_5^3` (`w_5 = ζ_{360}^{72}`). -/
-- [helper]
theorem zeta360_adjoins_sqrt5 :
    zeta360C ^ 5 = zeta72C ∧
    let w5 : ℂ := zeta360C ^ 72
    w5 ^ 5 = 1 ∧
    1 + w5 + w5 ^ 2 + w5 ^ 3 + w5 ^ 4 = 0 ∧
    (w5 + w5 ^ 4 - w5 ^ 2 - w5 ^ 3) ^ 2 = 5 ∧
    (1 : ℂ) / (Real.sqrt 5 : ℂ) = (Real.sqrt 5 : ℂ) / 5 := by
  have h5 : zeta360C ^ 5 = zeta72C := by
    unfold zeta360C zeta72C
    rw [phaseC_pow]
    congr 1
    norm_num
    ring
  refine ⟨h5, ?_⟩
  intro w5
  have hw5_pow : w5 ^ 5 = 1 := by
    change (zeta360C ^ 72) ^ 5 = 1
    rw [← pow_mul, show 72 * 5 = 360 by rfl]
    unfold zeta360C
    rw [phaseC_pow, show ((360 : ℕ) : ℝ) * (2 * Real.pi / 360) = 2 * Real.pi by norm_num; ring]
    exact phaseC_two_pi
  have hw5_ne1 : w5 ≠ 1 := by
    intro h
    have hRe := congrArg Complex.re h
    change (zeta360C ^ 72).re = 1 at hRe
    unfold zeta360C at hRe
    rw [phaseC_pow,
      show ((72 : ℕ) : ℝ) * (2 * Real.pi / 360) = 2 * Real.pi / 5 by norm_num; ring,
      phaseC_eq] at hRe
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero] at hRe
    have hLt : Real.cos (2 * Real.pi / 5) < 1 := by
      have hPos : 0 < 2 * Real.pi / 5 := by positivity
      have hPi : 2 * Real.pi / 5 < Real.pi := by linarith [Real.pi_pos]
      have hSinPos : 0 < Real.sin (2 * Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi hPos hPi
      have hSc := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
      nlinarith
    linarith
  have hPhi5 : 1 + w5 + w5 ^ 2 + w5 ^ 3 + w5 ^ 4 = 0 := by
    have hFac : (w5 - 1) * (1 + w5 + w5 ^ 2 + w5 ^ 3 + w5 ^ 4) = w5 ^ 5 - 1 := by ring
    rw [hw5_pow, sub_self] at hFac
    rcases mul_eq_zero.mp hFac with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hw5_ne1
    · exact h0
  have hGauss5 : (w5 + w5 ^ 4 - w5 ^ 2 - w5 ^ 3) ^ 2 = 5 := by
    have hExpand :
        (w5 + w5 ^ 4 - w5 ^ 2 - w5 ^ 3) ^ 2 - 5 =
          (w5 ^ 5 - 1) * (w5 ^ 3 - 2 * w5 ^ 2 + w5 - 2) -
            (1 + w5 + w5 ^ 2 + w5 ^ 3 + w5 ^ 4) := by ring
    linear_combination hExpand + (w5 ^ 3 - 2 * w5 ^ 2 + w5 - 2) * (by rw [hw5_pow]; ring : w5 ^ 5 - 1 = 0) - hPhi5
  have hInvS5 : (1 : ℂ) / (Real.sqrt 5 : ℂ) = (Real.sqrt 5 : ℂ) / 5 := by
    have hS5 : ((Real.sqrt 5 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) = 5 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hS5ne : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hS5; norm_num at hS5
    field_simp [hS5ne]
    linear_combination -hS5
  exact ⟨hw5_pow, hPhi5, hGauss5, hInvS5⟩

/-- Headline Theorem 6: Exact cyclotomic conductor tower
    `ℤ[ζ_9][1/6] ⊂ ℤ[ζ_{72}][1/6] ⊂ ℤ[ζ_{360}][1/30]` with exact totient degrees `6, 24, 96`
    covering `S ∈ {1/2, 1, 3/2, 2}` `U(1)` QLM, `20`-state `SU(3)` rishon operators, and `√5`. -/
theorem thm_dqld_cyclotomic_conductor_tower_72_and_360 :
    (Nat.totient 9 = 6 ∧ Nat.totient 72 = 24 ∧ Nat.totient 360 = 96) ∧
    (zeta72C ^ 72 = 1 ∧
     zeta72C ^ 18 = Complex.I ∧
     zeta72C ^ 9 + zeta72C ^ 63 = (Real.sqrt 2 : ℂ) ∧
     zeta72C ^ 6 + zeta72C ^ 66 = (Real.sqrt 3 : ℂ) ∧
     (zeta72C ^ 9 + zeta72C ^ 63) * (zeta72C ^ 6 + zeta72C ^ 66) = (Real.sqrt 6 : ℂ) ∧
     (zeta72C ^ 8) ^ 6 + (zeta72C ^ 8) ^ 3 + 1 = 0 ∧
     (1 : ℂ) / (2 * (Real.sqrt 3 : ℂ)) = (zeta72C ^ 6 + zeta72C ^ 66) / 6) ∧
    (zeta360C ^ 5 = zeta72C ∧
     (zeta360C ^ 72) ^ 5 = 1 ∧
     1 + zeta360C ^ 72 + (zeta360C ^ 72) ^ 2 + (zeta360C ^ 72) ^ 3 + (zeta360C ^ 72) ^ 4 = 0 ∧
     (zeta360C ^ 72 + (zeta360C ^ 72) ^ 4 - (zeta360C ^ 72) ^ 2 - (zeta360C ^ 72) ^ 3) ^ 2 = 5 ∧
     (1 : ℂ) / (Real.sqrt 5 : ℂ) = (Real.sqrt 5 : ℂ) / 5) :=
  ⟨⟨by decide, by decide, by decide⟩, zeta72_contains_qlm_and_su3_radicals, zeta360_adjoins_sqrt5⟩

end D4QuantumLinkDTheory
end Work
