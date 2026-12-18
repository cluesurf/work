module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Work.Base.D4Roots

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator Knabe Gap Transfer, Discrete Coarea-Cheeger Inequality, `D_4` Fourier Isotropy, and Mourre Exclusion

Scope: Four self-contained theorems proved from first principles:
1. `thm_operator_knabe_frustration_free_spectral_gap_bootstrap`: Over `Matrix d d ℂ` on `ZMod L`
   (`L > n ≥ 2`), proves the exact Knabe (1988) operator identity, positive-semidefiniteness of
   commuting pairs, `H_L^2 ⪰ ((n / (n - 1)) * (γ - 1 / n)) • H_L`, and uniform eigenvalue gaps.
2. `thm_discrete_coarea_cheeger_kesten_spectral_gap`: On any finite symmetric graph (max degree
   `≤ Δ`), proves exact discrete coarea/layer-cake identities, Dodziuk / Alon-Milman Cheeger
   `λ_1 ≥ h_G^2 / (2 Δ)`, normalized adjacency bound `ρ ≤ 1 - h_G^2 / (2 Δ^2)`, and `Δ = 24`.
3. `thm_d4_exact_fourier_o4_isotropy_and_z4_anisotropy_obstruction`: Proves exact `D_4` 2nd/4th
   isotropic moments (`12 ‖k‖^2`, `12 ‖k‖^4`), 5th-moment vanishing, `O(a^4)` Fourier error
   `≤ (a^4 / 180) ‖k‖^6`, and exact `ℤ^4` anisotropy gap `(16 / a^2) sin^4(a / 4) > 0`.
4. `thm_positive_commutator_mourre_virial_exclusion`: Proves Virial and Mourre positive-commutator
   eigenvalue exclusion on general complex inner product spaces and `Matrix d d ℂ`, the
   finite-dimensional global no-go theorem, and a non-vacuous `2 × 2` local projection witness.

Does not prove: Open-boundary or non-frustration-free Knabe gaps, infinite-graph continuous
Cheeger-Kesten spectra, Mourre limiting absorption principles, or `O(a^6)` `D_4` anisotropy.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace SpectralMourreDispersiveAndKnabeGapTransfer

open scoped BigOperators Matrix ComplexOrder ComplexConjugate
open Matrix Work.Base.D4

/-! ## Section 1: Operator-Level Knabe (1988) Frustration-Free Spectral Gap Bootstrap -/

/-- Global periodic chain Hamiltonian `H_L = ∑_{i ∈ ZMod L} P_i`. -/
def knabeGlobalHamiltonian {d : Type*} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]
    (P : ZMod L → Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ i : ZMod L, P i

/-- Local `n`-bond subsystem Hamiltonian `h_{n,i} = ∑_{k=0}^{n-1} P_{i+k}` on `ZMod L`. -/
def knabeLocalHamiltonian {d : Type*} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]
    (P : ZMod L → Matrix d d ℂ) (n : ℕ) (i : ZMod L) : Matrix d d ℂ :=
  ∑ k ∈ Finset.range n, P (i + (k : ZMod L))

/-- Cyclic lag-`r` pair correlation sum `A(r) = ∑_{i ∈ ZMod L} P_i P_{i+r}`. -/
def knabeLagSum {d : Type*} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]
    (P : ZMod L → Matrix d d ℂ) (r : ℕ) : Matrix d d ℂ :=
  ∑ i : ZMod L, P i * P (i + (r : ZMod L))

/-- Exact commuting-pair remainder matrix
    `Q = ∑_{r=2}^{L-2} (n - 1 - ((n - r) + (n - (L - r)))) • A(r)` in Knabe's operator identity. -/
def knabeCommutingRemainder {d : Type*} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]
    (P : ZMod L → Matrix d d ℂ) (n : ℕ) : Matrix d d ℂ :=
  ∑ r ∈ Finset.Ico 2 (L - 1),
    (n - 1 - ((n - r) + (n - (L - r)))) • knabeLagSum P r

private lemma real_smul_eq_complex_smul {d : Type*} (r : ℝ) (A : Matrix d d ℂ) :
    (r : ℝ) • A = (r : ℂ) • A := by
  ext i j
  simp [Complex.real_smul]

private lemma isHermitian_real_smul {d : Type*} {A : Matrix d d ℂ}
    (hA : A.IsHermitian) (r : ℝ) : ((r : ℝ) • A).IsHermitian := by
  rw [real_smul_eq_complex_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
  simp

private lemma posSemidef_real_smul {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℝ) • A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_real_smul hA.isHermitian r) ?_
  intro x
  have hx := hA.dotProduct_mulVec_nonneg x
  rw [real_smul_eq_complex_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Complex.nonneg_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hr hx.1
  · simp [← hx.2]

private lemma posSemidef_nsmul {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) (k : ℕ) : (k • A).PosSemidef := by
  induction k with
  | zero =>
      simpa using (Matrix.PosSemidef.zero (n := d) (R := ℂ))
  | succ m ih =>
      rw [succ_nsmul]
      exact ih.add hA

private lemma posSemidef_commuting_proj_mul {d : Type*} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℂ}
    (hA_proj : A * A = A) (hB_proj : B * B = B)
    (hA_herm : A.IsHermitian) (hB_herm : B.IsHermitian)
    (hComm : A * B = B * A) : (A * B).PosSemidef := by
  have hEq : A * B = (A * B)ᴴ * (A * B) := by
    calc A * B
        = A * (B * B) := by rw [hB_proj]
      _ = (A * B) * B := by rw [Matrix.mul_assoc]
      _ = (B * A) * B := by rw [hComm]
      _ = B * (A * B) := by rw [Matrix.mul_assoc]
      _ = B * ((A * A) * B) := by rw [hA_proj]
      _ = (B * A) * (A * B) := by simp only [Matrix.mul_assoc]
      _ = (Bᴴ * Aᴴ) * (A * B) := by rw [hA_herm.eq, hB_herm.eq]
      _ = (A * B)ᴴ * (A * B) := by rw [Matrix.conjTranspose_mul]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self (A * B)

private lemma zmod_sum_shift {L : ℕ} [NeZero L] {M : Type*} [AddCommMonoid M]
    (f : ZMod L → M) (a : ZMod L) :
    (∑ i : ZMod L, f (i + a)) = ∑ i : ZMod L, f i := by
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ ?_
  intro i
  rfl

private lemma zmod_sum_range_eq_univ {L : ℕ} [NeZero L] {M : Type*} [AddCommMonoid M]
    (f : ZMod L → M) :
    (∑ r ∈ Finset.range L, f (r : ZMod L)) = ∑ j : ZMod L, f j := by
  have h1 : (∑ r ∈ Finset.range L, f (r : ZMod L)) = ∑ r : Fin L, f ((r.val : ℕ) : ZMod L) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => f (k : ZMod L)) L]
  rw [h1]
  refine Fintype.sum_equiv (ZMod.finEquiv L).toEquiv _ _ ?_
  intro r
  congr 1
  cases L with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
      apply Fin.ext
      exact ZMod.val_natCast_of_lt r.isLt

private lemma knabe_global_sq_sub_eq_lag_sum {d : Type*} [Fintype d] [DecidableEq d]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (P : ZMod L → Matrix d d ℂ) (hProj : ∀ i : ZMod L, P i * P i = P i) :
    knabeGlobalHamiltonian P * knabeGlobalHamiltonian P - knabeGlobalHamiltonian P =
      ∑ r ∈ Finset.Ico 1 L, knabeLagSum P r := by
  have hMul :
      knabeGlobalHamiltonian P * knabeGlobalHamiltonian P =
        ∑ r ∈ Finset.range L, knabeLagSum P r := by
    unfold knabeGlobalHamiltonian knabeLagSum
    rw [Finset.sum_mul]
    have hInner : ∀ i : ZMod L,
        P i * ∑ j : ZMod L, P j = ∑ r ∈ Finset.range L, P i * P (i + (r : ZMod L)) := by
      intro i
      rw [Finset.mul_sum, ← zmod_sum_shift (fun j => P i * P j) i]
      have hShift : (∑ j : ZMod L, P i * P (j + i)) = ∑ j : ZMod L, P i * P (i + j) := by
        refine Finset.sum_congr rfl fun j _ => by rw [add_comm]
      rw [hShift, ← zmod_sum_range_eq_univ (fun j => P i * P (i + j))]
    simp_rw [hInner]
    rw [Finset.sum_comm]
  have hSplit :
      (∑ r ∈ Finset.range L, knabeLagSum P r) =
        knabeLagSum P 0 + ∑ r ∈ Finset.Ico 1 L, knabeLagSum P r := by
    have h0 : (0 : ℕ) < L := by omega
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_eq_sum_Ico_succ_bot h0]
  have hLag0 : knabeLagSum P 0 = knabeGlobalHamiltonian P := by
    unfold knabeLagSum knabeGlobalHamiltonian
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hProj i]
  rw [hMul, hSplit, hLag0, add_sub_cancel_left]

private lemma knabe_sum_local_eq {d : Type*} [Fintype d] [DecidableEq d]
    {L : ℕ} [NeZero L] (P : ZMod L → Matrix d d ℂ) (n : ℕ) :
    (∑ i : ZMod L, knabeLocalHamiltonian P n i) = n • knabeGlobalHamiltonian P := by
  unfold knabeLocalHamiltonian knabeGlobalHamiltonian
  rw [Finset.sum_comm]
  have hEach : ∀ k ∈ Finset.range n, (∑ i : ZMod L, P (i + (k : ZMod L))) = ∑ i : ZMod L, P i := by
    intro k _
    exact zmod_sum_shift P (k : ZMod L)
  rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_range]

private lemma knabe_local_pair_count {L n r : ℕ} (hLn : n < L) (hr1 : 1 ≤ r) (hrL : r < L) :
    ((Finset.range n ×ˢ Finset.range n).filter
        fun p => p.1 ≠ p.2 ∧ ((p.2 : ZMod L) - (p.1 : ZMod L)) = (r : ZMod L)).card =
      (n - r) + (n - (L - r)) := by
  have : NeZero L := ⟨by omega⟩
  let S := (Finset.range n ×ˢ Finset.range n).filter
      fun p => p.1 ≠ p.2 ∧ ((p.2 : ZMod L) - (p.1 : ZMod L)) = (r : ZMod L)
  let S₁ := (Finset.range n ×ˢ Finset.range n).filter fun p => p.2 = p.1 + r
  let S₂ := (Finset.range n ×ˢ Finset.range n).filter fun p => p.1 = p.2 + (L - r)
  have hUnion : S = S₁ ∪ S₂ := by
    ext ⟨a, b⟩
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨ha, hb⟩, hne, hmod⟩
      by_cases hlt : a < b
      · left
        refine ⟨⟨ha, hb⟩, ?_⟩
        have hcast : (((b - a : ℕ) : ZMod L)) = (r : ZMod L) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
          exact hmod
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hrL] at hval
        omega
      · right
        refine ⟨⟨ha, hb⟩, ?_⟩
        have hgt : b < a := by omega
        have hcast : (((a - b : ℕ) : ZMod L)) = ((L - r : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (le_of_lt hgt), Nat.cast_sub (le_of_lt hrL), ZMod.natCast_self, zero_sub]
          have hneg := congrArg Neg.neg hmod
          simpa using hneg
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
        omega
    · rintro (⟨⟨ha, hb⟩, hEq⟩ | ⟨⟨ha, hb⟩, hEq⟩)
      · refine ⟨⟨ha, hb⟩, by omega, ?_⟩
        rw [hEq, Nat.cast_add, add_sub_cancel_left]
      · refine ⟨⟨ha, hb⟩, by omega, ?_⟩
        rw [hEq, Nat.cast_add, Nat.cast_sub (le_of_lt hrL), ZMod.natCast_self, zero_sub]
        ring
  have hDisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2
    omega
  have hCard₁ : S₁.card = n - r := by
    have hBij : S₁ = (Finset.range (n - r)).image (fun a => (a, a + r)) := by
      ext ⟨a, b⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hEq⟩
        exact ⟨a, by omega, by simp [hEq]⟩
      · rintro ⟨x, hx, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨⟨by omega, by omega⟩, rfl⟩
    rw [hBij, Finset.card_image_of_injective]
    · exact Finset.card_range (n - r)
    · intro x y hxy
      exact (Prod.mk.inj hxy).1
  have hCard₂ : S₂.card = n - (L - r) := by
    have hBij : S₂ = (Finset.range (n - (L - r))).image (fun b => (b + (L - r), b)) := by
      ext ⟨a, b⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hEq⟩
        exact ⟨b, by omega, by simp [hEq]⟩
      · rintro ⟨x, hx, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨⟨by omega, by omega⟩, rfl⟩
    rw [hBij, Finset.card_image_of_injective]
    · exact Finset.card_range (n - (L - r))
    · intro x y hxy
      exact (Prod.mk.inj hxy).2
  change S.card = (n - r) + (n - (L - r))
  rw [hUnion, Finset.card_union_of_disjoint hDisj, hCard₁, hCard₂]

private lemma knabe_local_sq_sub_sum_eq {d : Type*} [Fintype d] [DecidableEq d]
    {L n : ℕ} [NeZero L] (hLn : n < L)
    (P : ZMod L → Matrix d d ℂ) (hProj : ∀ i : ZMod L, P i * P i = P i) :
    (∑ i : ZMod L, (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
        knabeLocalHamiltonian P n i)) =
      ∑ r ∈ Finset.Ico 1 L, ((n - r) + (n - (L - r))) • knabeLagSum P r := by
  have hEach : ∀ i : ZMod L,
      knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i - knabeLocalHamiltonian P n i =
        ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 ≠ p.2),
          P (i + (p.1 : ZMod L)) * P (i + (p.2 : ZMod L)) := by
    intro i
    unfold knabeLocalHamiltonian
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hSplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.range n ×ˢ Finset.range n) (fun p => p.1 ≠ p.2)
      (fun p => P (i + (p.1 : ZMod L)) * P (i + (p.2 : ZMod L)))).symm
    have hDiag :
        (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => ¬ p.1 ≠ p.2),
            P (i + (p.1 : ZMod L)) * P (i + (p.2 : ZMod L))) =
          ∑ k ∈ Finset.range n, P (i + (k : ZMod L)) := by
      have hSet :
          (Finset.range n ×ˢ Finset.range n).filter (fun p => ¬ p.1 ≠ p.2) =
            (Finset.range n).image (fun k => (k, k)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_not,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩
          exact ⟨a, ha, rfl⟩
        · rintro ⟨k, hk, hpair⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨⟨hk, hk⟩, rfl⟩
      rw [hSet, Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ => hProj _
      · intro x _ y _ hxy
        exact (Prod.mk.inj hxy).1
    rw [hSplit, hDiag, add_sub_cancel_right]
  simp_rw [hEach]
  rw [Finset.sum_comm]
  have hPairShift : ∀ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 ≠ p.2),
      (∑ i : ZMod L, P (i + (p.1 : ZMod L)) * P (i + (p.2 : ZMod L))) =
        ∑ i : ZMod L, P i * P (i + ((p.2 : ZMod L) - (p.1 : ZMod L))) := by
    intro p _
    rw [← zmod_sum_shift (fun i => P i * P (i + ((p.2 : ZMod L) - (p.1 : ZMod L)))) (p.1 : ZMod L)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ring
  rw [Finset.sum_congr rfl hPairShift]
  let f : ℕ × ℕ → ℕ := fun p => ((p.2 : ZMod L) - (p.1 : ZMod L)).val
  have hMaps : ∀ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 ≠ p.2),
      f p ∈ Finset.Ico 1 L := by
    intro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨ha, hb⟩, hne⟩ := hp
    rw [Finset.mem_Ico]
    refine ⟨?_, ZMod.val_lt _⟩
    by_contra h0
    dsimp only [f] at h0
    have hz : ((b : ZMod L) - (a : ZMod L)).val = 0 := by omega
    have hSub0 : (b : ZMod L) - (a : ZMod L) = 0 := by
      rw [← ZMod.natCast_zmod_val ((b : ZMod L) - (a : ZMod L)), hz, Nat.cast_zero]
    have hEqMod : (b : ZMod L) = (a : ZMod L) := sub_eq_zero.mp hSub0
    have hValEq := congrArg ZMod.val hEqMod
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hValEq
    exact hne hValEq.symm
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Ico] at hr
  have hFiberEq :
      ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 ≠ p.2)).filter (fun p => f p = r) =
        (Finset.range n ×ˢ Finset.range n).filter
          (fun p => p.1 ≠ p.2 ∧ ((p.2 : ZMod L) - (p.1 : ZMod L)) = (r : ZMod L)) := by
    ext p
    simp only [Finset.mem_filter, f]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hfr⟩
      refine ⟨hp1, hp2, ?_⟩
      rw [← hfr, ZMod.natCast_zmod_val]
    · rintro ⟨hp1, hp2, hmod⟩
      refine ⟨⟨hp1, hp2⟩, ?_⟩
      rw [hmod, ZMod.val_natCast, Nat.mod_eq_of_lt hr.2]
  rw [hFiberEq]
  have hTermConst :
      ∀ p ∈ (Finset.range n ×ˢ Finset.range n).filter
          (fun p => p.1 ≠ p.2 ∧ ((p.2 : ZMod L) - (p.1 : ZMod L)) = (r : ZMod L)),
        (∑ i : ZMod L, P i * P (i + ((p.2 : ZMod L) - (p.1 : ZMod L)))) = knabeLagSum P r := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [hp.2.2]
    rfl
  rw [Finset.sum_congr rfl hTermConst, Finset.sum_const, knabe_local_pair_count hLn hr.1 hr.2]

private lemma knabe_exact_operator_identity {d : Type*} [Fintype d] [DecidableEq d]
    {L n : ℕ} [NeZero L] (hn : 2 ≤ n) (hLn : n < L)
    (P : ZMod L → Matrix d d ℂ) (hProj : ∀ i : ZMod L, P i * P i = P i) :
    (n - 1) • (knabeGlobalHamiltonian P * knabeGlobalHamiltonian P - knabeGlobalHamiltonian P) =
      (∑ i : ZMod L, (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
          knabeLocalHamiltonian P n i)) +
      knabeCommutingRemainder P n := by
  have hL2 : 2 ≤ L := by omega
  rw [knabe_global_sq_sub_eq_lag_sum hL2 P hProj,
    knabe_local_sq_sub_sum_eq hLn P hProj, Finset.smul_sum]
  unfold knabeCommutingRemainder
  have hIco1 :
      Finset.Ico 1 L = insert 1 (insert (L - 1) (Finset.Ico 2 (L - 1))) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have h1_not : 1 ∉ insert (L - 1) (Finset.Ico 2 (L - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hL1_not : L - 1 ∉ Finset.Ico 2 (L - 1) := by
    simp only [Finset.mem_Ico]
    omega
  rw [hIco1, Finset.sum_insert h1_not, Finset.sum_insert hL1_not,
    Finset.sum_insert h1_not, Finset.sum_insert hL1_not]
  have hc1 : (n - 1) + (n - (L - 1)) = n - 1 := by omega
  have hcL1 : (n - (L - 1)) + (n - (L - (L - 1))) = n - 1 := by omega
  rw [hc1, hcL1, add_assoc, add_assoc, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Ico] at hr
  rw [← add_nsmul]
  congr 1
  omega

private lemma knabe_remainder_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {L n : ℕ} [NeZero L] (hLn : n < L)
    (P : ZMod L → Matrix d d ℂ)
    (hProj : ∀ i : ZMod L, P i * P i = P i)
    (hHerm : ∀ i : ZMod L, (P i).IsHermitian)
    (hComm : ∀ i j : ZMod L, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → P i * P j = P j * P i) :
    (knabeCommutingRemainder P n).PosSemidef := by
  unfold knabeCommutingRemainder
  refine Matrix.posSemidef_sum _ fun r hr => ?_
  rw [Finset.mem_Ico] at hr
  refine posSemidef_nsmul ?_ _
  unfold knabeLagSum
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  refine posSemidef_commuting_proj_mul (hProj i) (hProj _) (hHerm i) (hHerm _) ?_
  refine hComm i (i + (r : ZMod L)) ?_ ?_ ?_
  · intro hEq
    have hEq' : ((r + 1 : ℕ) : ZMod L) = 0 := by
      have h1 : (r : ZMod L) = -1 := by
        have := congrArg (fun x => x - i) hEq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      rw [Nat.cast_add, Nat.cast_one, h1, neg_add_cancel]
    have hVal := congrArg ZMod.val hEq'
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hVal
    omega
  · intro hEq
    have hEq' : (r : ZMod L) = 0 := by
      have := congrArg (fun x => x - i) hEq
      simpa using this
    have hVal := congrArg ZMod.val hEq'
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hVal
    omega
  · intro hEq
    have hEq' : (r : ZMod L) = (1 : ℕ) := by
      have := congrArg (fun x => x - i) hEq
      simpa using this
    have hVal := congrArg ZMod.val hEq'
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hVal
    omega

private lemma real_nsmul_eq {d : Type*} (k : ℕ) (M : Matrix d d ℂ) :
    ((k : ℝ) • M) = k • M := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul, succ_nsmul, ih]

private lemma star_dotProduct_self_re_pos {d : Type*} [Fintype d]
    {ψ : d → ℂ} (hψ : ψ ≠ 0) : 0 < (star ψ ⬝ᵥ ψ).re := by
  have hRe : (star ψ ⬝ᵥ ψ).re = ∑ i : d, ((ψ i).re ^ 2 + (ψ i).im ^ 2) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, sq]
  rw [hRe]
  have hExists : ∃ i : d, ψ i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hψ (funext hall)
  obtain ⟨i₀, hi₀⟩ := hExists
  refine Finset.sum_pos' (fun i _ => by positivity) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  by_contra hle
  push Not at hle
  have hre0 : (ψ i₀).re = 0 := by nlinarith [sq_nonneg (ψ i₀).re, sq_nonneg (ψ i₀).im]
  have him0 : (ψ i₀).im = 0 := by nlinarith [sq_nonneg (ψ i₀).re, sq_nonneg (ψ i₀).im]
  exact hi₀ (Complex.ext hre0 him0)

/-- **Theorem 1 (Operator-Level Knabe Frustration-Free Spectral Gap Bootstrap).**
    For any periodic chain `ZMod L` (`L > n ≥ 2`) of nearest-neighbor-overlapping orthogonal
    projections `P : ZMod L → Matrix d d ℂ`, if every local `n`-bond Hamiltonian satisfies
    `h_{n,i}^2 ⪰ γ • h_{n,i}`, then:
    (1) the exact Knabe operator algebraic identity holds with integer remainder `Q`,
    (2) the commuting-pair remainder `Q` is positive semidefinite,
    (3) the global Hamiltonian satisfies `H_L^2 ⪰ ((n / (n - 1)) * (γ - 1 / n)) • H_L` in the
        Loewner order,
    (4) every positive eigenvalue `E > 0` of `H_L` satisfies `E ≥ (n / (n - 1)) * (γ - 1 / n)`,
        and whenever `γ > 1 / n` this lower bound is strictly positive and uniform in `L > n`. -/
theorem thm_operator_knabe_frustration_free_spectral_gap_bootstrap
    {d : Type*} [Fintype d] [DecidableEq d]
    {L n : ℕ} [NeZero L] (hn : 2 ≤ n) (hLn : n < L)
    (P : ZMod L → Matrix d d ℂ)
    (hProj : ∀ i : ZMod L, P i * P i = P i)
    (hHerm : ∀ i : ZMod L, (P i).IsHermitian)
    (hComm : ∀ i j : ZMod L, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → P i * P j = P j * P i)
    (γ : ℝ)
    (hLocal : ∀ i : ZMod L,
      (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
        γ • knabeLocalHamiltonian P n i).PosSemidef) :
    (((n - 1 : ℕ) : ℝ) •
        (knabeGlobalHamiltonian P * knabeGlobalHamiltonian P - knabeGlobalHamiltonian P) =
      (∑ i : ZMod L, (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
          knabeLocalHamiltonian P n i)) +
      knabeCommutingRemainder P n) ∧
    (knabeCommutingRemainder P n).PosSemidef ∧
    (knabeGlobalHamiltonian P * knabeGlobalHamiltonian P -
      (((n : ℝ) / ((n : ℝ) - 1)) * (γ - 1 / (n : ℝ))) • knabeGlobalHamiltonian P).PosSemidef ∧
    (∀ (E : ℝ) (ψ : d → ℂ), ψ ≠ 0 → 0 < E →
      knabeGlobalHamiltonian P *ᵥ ψ = (E : ℂ) • ψ →
      ((n : ℝ) / ((n : ℝ) - 1)) * (γ - 1 / (n : ℝ)) ≤ E) ∧
    (1 / (n : ℝ) < γ → 0 < ((n : ℝ) / ((n : ℝ) - 1)) * (γ - 1 / (n : ℝ))) := by
  let H := knabeGlobalHamiltonian P
  let δ : ℝ := ((n : ℝ) / ((n : ℝ) - 1)) * (γ - 1 / (n : ℝ))
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hIdNat := knabe_exact_operator_identity hn hLn P hProj
  have hIdReal :
      ((n - 1 : ℕ) : ℝ) • (H * H - H) =
        (∑ i : ZMod L, (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
            knabeLocalHamiltonian P n i)) +
        knabeCommutingRemainder P n := by
    rw [real_nsmul_eq]
    exact hIdNat
  have hQpsd : (knabeCommutingRemainder P n).PosSemidef :=
    knabe_remainder_posSemidef hLn P hProj hHerm hComm
  have hSumLocalPsd :
      (∑ i : ZMod L, (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
          γ • knabeLocalHamiltonian P n i)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => hLocal i
  have hScaleAlg :
      ((n : ℝ) - 1) • (H * H - δ • H) =
        (∑ i : ZMod L, (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
            γ • knabeLocalHamiltonian P n i)) +
        knabeCommutingRemainder P n := by
    have h1n : 1 ≤ n := by omega
    have hCastSub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub h1n, Nat.cast_one]
    have hSumH : (∑ i : ZMod L, knabeLocalHamiltonian P n i) = (n : ℝ) • H := by
      rw [knabe_sum_local_eq, ← real_nsmul_eq]
    have hCoef : ((n : ℝ) - 1) * δ = (n : ℝ) * γ - 1 := by
      dsimp only [δ]
      field_simp [ne_of_gt hn1_pos, ne_of_gt hn_pos]
    have hDiff :
        (∑ i : ZMod L, (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
            knabeLocalHamiltonian P n i)) -
        (∑ i : ZMod L, (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
            γ • knabeLocalHamiltonian P n i)) =
        ((n : ℝ) * γ - (n : ℝ)) • H := by
      rw [← Finset.sum_sub_distrib]
      have hTerm : ∀ i : ZMod L,
          (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
              knabeLocalHamiltonian P n i) -
          (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
              γ • knabeLocalHamiltonian P n i) =
          (γ - 1) • knabeLocalHamiltonian P n i := by
        intro i
        rw [sub_smul, one_smul]
        abel
      simp_rw [hTerm, ← Finset.smul_sum, hSumH, smul_smul]
      congr 1
      ring
    have hMain :
        ((n : ℝ) - 1) • (H * H - H) =
          (∑ i : ZMod L, (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
              γ • knabeLocalHamiltonian P n i)) +
          ((n : ℝ) * γ - (n : ℝ)) • H +
          knabeCommutingRemainder P n := by
      rw [← hCastSub, hIdReal, ← hDiff]
      abel
    calc ((n : ℝ) - 1) • (H * H - δ • H)
        = ((n : ℝ) - 1) • (H * H - H) + (((n : ℝ) - 1) - ((n : ℝ) - 1) * δ) • H := by
            rw [smul_sub, smul_sub, smul_smul, sub_smul ((n : ℝ) - 1) (((n : ℝ) - 1) * δ) H]
            abel
      _ = ((n : ℝ) - 1) • (H * H - H) - ((n : ℝ) * γ - (n : ℝ)) • H := by
            rw [hCoef]
            have hC : ((n : ℝ) - 1) - ((n : ℝ) * γ - 1) = -((n : ℝ) * γ - (n : ℝ)) := by ring
            rw [hC, neg_smul, ← sub_eq_add_neg]
      _ = (∑ i : ZMod L, (knabeLocalHamiltonian P n i * knabeLocalHamiltonian P n i -
              γ • knabeLocalHamiltonian P n i)) +
          knabeCommutingRemainder P n := by
            rw [hMain]
            abel
  have hGlobalPsd : (H * H - δ • H).PosSemidef := by
    have hEq : H * H - δ • H = ((n : ℝ) - 1)⁻¹ • (((n : ℝ) - 1) • (H * H - δ • H)) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hn1_pos), one_smul]
    rw [hEq, hScaleAlg]
    exact posSemidef_real_smul (hSumLocalPsd.add hQpsd) (inv_nonneg.mpr (le_of_lt hn1_pos))
  refine ⟨hIdReal, hQpsd, hGlobalPsd, ?_, ?_⟩
  · intro E ψ hψ hE hEig
    have hNonneg := hGlobalPsd.re_dotProduct_nonneg ψ
    have hMul2 : (H * H) *ᵥ ψ = ((E * E : ℝ) : ℂ) • ψ := by
      rw [← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul, hEig, smul_smul]
      simp [Complex.ofReal_mul]
    have hEval : (H * H - δ • H) *ᵥ ψ = ((E * E - δ * E : ℝ) : ℂ) • ψ := by
      rw [Matrix.sub_mulVec, hMul2, real_smul_eq_complex_smul, Matrix.smul_mulVec, hEig, smul_smul,
        ← sub_smul]
      congr 1
      push_cast
      ring
    rw [hEval, dotProduct_smul, smul_eq_mul] at hNonneg
    have hRe : (((E * E - δ * E : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ)).re =
        (E * E - δ * E) * (star ψ ⬝ᵥ ψ).re := by
      simp [Complex.mul_re]
    change 0 ≤ (((E * E - δ * E : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ)).re at hNonneg
    rw [hRe] at hNonneg
    have hNormPos := star_dotProduct_self_re_pos hψ
    have hProdNonneg : 0 ≤ E * (E - δ) := by
      have : 0 ≤ E * E - δ * E := nonneg_of_mul_nonneg_left hNonneg hNormPos
      linarith
    have : 0 ≤ E - δ := nonneg_of_mul_nonneg_right hProdNonneg hE
    linarith
  · intro hγ
    have hFracPos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos hn1_pos
    exact mul_pos hFracPos (sub_pos.mpr hγ)

/-! ## Section 2: Exact Discrete Coarea Formula & Cheeger-Kesten Graph Spectral Gap -/

/-- Combinatorial Dirichlet energy (Laplacian quadratic form)
    `ℰ(f) = (1/2) ∑_{u ~ v} (f u - f v)^2`. -/
def dirichletEnergy {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if adj u v then (f u - f v) ^ 2 else 0

/-- Combinatorial total variation `TV(g) = (1/2) ∑_{u ~ v} |g u - g v|`. -/
def totalVariation {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (g : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if adj u v then |g u - g v| else 0

/-- Directed edge boundary `∂S = {(u, v) : u ∈ S, v ∉ S, u ~ v}` of a vertex subset `S`. -/
def edgeBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2

/-- Superlevel vertex set `{v ∈ V : c ≤ g v}`. -/
def superlevel {V : Type*} [Fintype V] (g : V → ℝ) (c : ℝ) : Finset V :=
  Finset.univ.filter fun v => c ≤ g v

/-- Combinatorial graph Laplacian `(L_G f)(u) = ∑_{v ~ u} (f u - f v)`. -/
def graphLaplacian {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (f : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, if adj u v then f u - f v else 0

/-- Normalized adjacency operator `(A_Δ f)(u) = (1 / Δ) ∑_{v ~ u} f v`. -/
def normAdjacency {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (Δ : ℝ) (f : V → ℝ) (u : V) : ℝ :=
  (1 / Δ) * ∑ v : V, if adj u v then f v else 0

/-- Collection of nonempty subsets `S ⊆ V` with `2 |S| ≤ |V|`. -/
def halfSubsets (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.filter fun S => S.Nonempty ∧ 2 * S.card ≤ Fintype.card V

/-- Exact combinatorial Cheeger constant `h_G = min_{∅ ≠ S, 2|S| ≤ |V|} |∂S| / |S|`. -/
def cheegerConstant {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hV : 2 ≤ Fintype.card V) : ℝ :=
  (halfSubsets V).inf'
    (by
      have hPos : 0 < Fintype.card V := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hPos
      refine ⟨{v}, ?_⟩
      simp only [halfSubsets, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.singleton_nonempty, Finset.card_singleton]
      omega)
    (fun S => ((edgeBoundary adj S).card : ℝ) / (S.card : ℝ))

private lemma cheegerConstant_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hV : 2 ≤ Fintype.card V) :
    0 ≤ cheegerConstant adj hV := by
  unfold cheegerConstant
  refine Finset.le_inf' _ _ fun S _ => by positivity

private lemma cheegerConstant_mul_le_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hV : 2 ≤ Fintype.card V)
    {S : Finset V} (hHalf : 2 * S.card ≤ Fintype.card V) :
    cheegerConstant adj hV * (S.card : ℝ) ≤ ((edgeBoundary adj S).card : ℝ) := by
  by_cases hne : S.Nonempty
  · have hMem : S ∈ halfSubsets V := by
      simp only [halfSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hne, hHalf⟩
    have hLe : cheegerConstant adj hV ≤ ((edgeBoundary adj S).card : ℝ) / (S.card : ℝ) :=
      Finset.inf'_le (f := fun T => ((edgeBoundary adj T).card : ℝ) / (T.card : ℝ)) hMem
    have hCardPos : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hne
    exact (le_div_iff₀ hCardPos).mp hLe
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

private lemma telescope_fin_succ {m : ℕ} (t : Fin (m + 1) → ℝ) (a b : Fin (m + 1)) (hba : b ≤ a) :
    t a - t b =
      ∑ k : Fin m, if b.val ≤ k.val ∧ k.val < a.val then t k.succ - t k.castSucc else 0 := by
  let g : ℕ → ℝ := fun k =>
    if hk : k < m then
      (if b.val ≤ k ∧ k < a.val then t ⟨k + 1, by omega⟩ - t ⟨k, by omega⟩ else 0)
    else 0
  have hMatch :
      (∑ k : Fin m, if b.val ≤ k.val ∧ k.val < a.val then t k.succ - t k.castSucc else 0) =
        ∑ k : Fin m, g k.val := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [g, k.isLt, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  have hRange :
      (∑ k : Fin m, if b.val ≤ k.val ∧ k.val < a.val then t k.succ - t k.castSucc else 0) =
        ∑ k ∈ Finset.Ico b.val a.val,
          (if hk : k < m then t ⟨k + 1, by omega⟩ - t ⟨k, by omega⟩ else 0) := by
    rw [hMatch, Fin.sum_univ_eq_sum_range g m]
    have hSub : Finset.Ico b.val a.val ⊆ Finset.range m := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hSub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hkm : k < m := by omega
      simp [g, hkm, hk.1, hk.2]
    · intro k hk hnot
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Ico] at hnot
      simp [g, hk, hnot]
  rw [hRange]
  have hClean :
      (∑ k ∈ Finset.Ico b.val a.val,
          (if hk : k < m then t ⟨k + 1, by omega⟩ - t ⟨k, by omega⟩ else 0)) =
        ∑ k ∈ Finset.Ico b.val a.val,
          ((if h1 : k + 1 < m + 1 then t ⟨k + 1, h1⟩ else 0) -
           (if h0 : k < m + 1 then t ⟨k, h0⟩ else 0)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hkm : k < m := by omega
    have h1 : k + 1 < m + 1 := by omega
    have h0 : k < m + 1 := by omega
    simp [hkm, h1, h0]
  rw [hClean, Finset.sum_Ico_sub (fun k => if h : k < m + 1 then t ⟨k, h⟩ else 0)
    (Fin.le_iff_val_le_val.mp hba)]
  simp [a.isLt, b.isLt]

private lemma pos_diff_eq_sum_steps {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    (a b : Fin (m + 1)) :
    max (t a - t b) 0 =
      ∑ k : Fin m, if t k.succ ≤ t a ∧ t b < t k.succ then t k.succ - t k.castSucc else 0 := by
  by_cases hba : b ≤ a
  · have hNonneg : 0 ≤ t a - t b := sub_nonneg.mpr (ht.monotone hba)
    rw [max_eq_left hNonneg, telescope_fin_succ t a b hba]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hIff : (b.val ≤ k.val ∧ k.val < a.val) ↔ (t k.succ ≤ t a ∧ t b < t k.succ) := by
      rw [ht.le_iff_le, ht.lt_iff_lt, Fin.le_iff_val_le_val, Fin.lt_def]
      simp only [Fin.val_succ]
      omega
    simp [hIff]
  · have hlt : a < b := not_le.mp hba
    have hNeg : t a - t b ≤ 0 := sub_nonpos.mpr (le_of_lt (ht hlt))
    rw [max_eq_right hNeg]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hFalse : ¬ (t k.succ ≤ t a ∧ t b < t k.succ) := by
      rintro ⟨h1, h2⟩
      linarith [ht hlt]
    simp [hFalse]

private lemma discrete_coarea_and_layer_cake {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hSymm : ∀ u v, adj u v → adj v u)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
      t 0 = 0 ∧ StrictMono t ∧ (∀ v, ∃ j, g v = t j) ∧
      totalVariation adj g =
        ∑ k : Fin m, (t k.succ - t k.castSucc) *
          ((edgeBoundary adj (superlevel g (t k.succ))).card : ℝ) ∧
      (∑ v : V, g v) =
        ∑ k : Fin m, (t k.succ - t k.castSucc) * ((superlevel g (t k.succ)).card : ℝ) := by
  let S : Finset ℝ := insert 0 (Finset.univ.image g)
  have h0mem : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0mem⟩
  let m : ℕ := S.card - 1
  have hCard : S.card = m + 1 := by omega
  let e : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hCard
  let t : Fin (m + 1) → ℝ := e
  have htMono : StrictMono t := e.strictMono
  have ht0 : t 0 = 0 := by
    have hEq := Finset.orderEmbOfFin_zero hCard (Nat.succ_pos m)
    change S.orderEmbOfFin hCard ⟨0, Nat.succ_pos m⟩ = 0
    rw [hEq]
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le S 0 h0mem
    · refine Finset.le_min' S _ _ fun x hx => ?_
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨v, rfl⟩
      · exact le_rfl
      · exact hg v
  have hCover : ∀ v : V, ∃ j : Fin (m + 1), g v = t j := by
    intro v
    have hgv : g v ∈ (S : Set ℝ) := by
      simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_range]
      exact Or.inr ⟨v, rfl⟩
    rw [← Finset.range_orderEmbOfFin S hCard] at hgv
    obtain ⟨j, hj⟩ := hgv
    exact ⟨j, hj.symm⟩
  have hStepPair : ∀ u v : V,
      max (g u - g v) 0 =
        ∑ k : Fin m, if t k.succ ≤ g u ∧ g v < t k.succ then t k.succ - t k.castSucc else 0 := by
    intro u v
    obtain ⟨a, ha⟩ := hCover u
    obtain ⟨b, hb⟩ := hCover v
    rw [ha, hb]
    exact pos_diff_eq_sum_steps htMono a b
  have hCoarea :
      totalVariation adj g =
        ∑ k : Fin m, (t k.succ - t k.castSucc) *
          ((edgeBoundary adj (superlevel g (t k.succ))).card : ℝ) := by
    have hAbsSplit : ∀ x y : ℝ, |x - y| = max (x - y) 0 + max (y - x) 0 := by
      intro x y
      rcases le_total x y with hxy | hyx
      · rw [abs_of_nonpos (sub_nonpos.mpr hxy), max_eq_right (sub_nonpos.mpr hxy),
          max_eq_left (sub_nonneg.mpr hxy)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_left (sub_nonneg.mpr hyx),
          max_eq_right (sub_nonpos.mpr hyx)]
        ring
    have hSwap :
        (∑ u : V, ∑ v : V, if adj u v then max (g v - g u) 0 else 0) =
          ∑ u : V, ∑ v : V, if adj u v then max (g u - g v) 0 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hAdj : adj v u ↔ adj u v := ⟨hSymm v u, hSymm u v⟩
      simp [hAdj]
    have hTVPos :
        totalVariation adj g = ∑ u : V, ∑ v : V, if adj u v then max (g u - g v) 0 else 0 := by
      unfold totalVariation
      have hSumSplit :
          (∑ u : V, ∑ v : V, if adj u v then |g u - g v| else 0) =
            (∑ u : V, ∑ v : V, if adj u v then max (g u - g v) 0 else 0) +
            (∑ u : V, ∑ v : V, if adj u v then max (g v - g u) 0 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : adj u v <;> simp [h, hAbsSplit]
      rw [hSumSplit, hSwap]
      ring
    rw [hTVPos]
    have hExpand :
        (∑ u : V, ∑ v : V, if adj u v then max (g u - g v) 0 else 0) =
          ∑ p : V × V, ∑ k : Fin m,
            if p.1 ∈ superlevel g (t k.succ) ∧ p.2 ∉ superlevel g (t k.succ) ∧ adj p.1 p.2 then
              t k.succ - t k.castSucc
            else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : adj u v
      · simp only [huv, ↓reduceIte, hStepPair u v, superlevel, Finset.mem_filter,
          Finset.mem_univ, true_and, not_le, and_true]
      · simp [huv]
    rw [hExpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hLayer :
      (∑ v : V, g v) =
        ∑ k : Fin m, (t k.succ - t k.castSucc) * ((superlevel g (t k.succ)).card : ℝ) := by
    have hEach : ∀ v : V,
        g v = ∑ k : Fin m, if v ∈ superlevel g (t k.succ) then t k.succ - t k.castSucc else 0 := by
      intro v
      obtain ⟨a, ha⟩ := hCover v
      have h0le : (0 : Fin (m + 1)) ≤ a := Fin.zero_le a
      have h1 := telescope_fin_succ t a 0 h0le
      rw [ht0, sub_zero, ← ha] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hIff : (k.val < a.val) ↔ (v ∈ superlevel g (t k.succ)) := by
        simp only [superlevel, Finset.mem_filter, Finset.mem_univ, true_and,
          ha, htMono.le_iff_le, Fin.le_iff_val_le_val, Fin.val_succ]
        omega
      simp only [Fin.val_zero, Nat.zero_le, true_and, hIff]
    simp_rw [hEach]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    simp
  exact ⟨m, t, ht0, htMono, hCover, hCoarea, hLayer⟩

private lemma cheeger_nonneg_half_support {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hSymm : ∀ u v, adj u v → adj v u)
    (hV : 2 ≤ Fintype.card V)
    (Δ : ℝ) (hΔ : 0 < Δ) (hDeg : ∀ v : V, ((Finset.univ.filter (adj v)).card : ℝ) ≤ Δ)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (hSupp : 2 * (Finset.univ.filter fun v => 0 < f v).card ≤ Fintype.card V) :
    (cheegerConstant adj hV ^ 2 / (2 * Δ)) * (∑ v : V, (f v) ^ 2) ≤ dirichletEnergy adj f := by
  let hG := cheegerConstant adj hV
  have hhG : 0 ≤ hG := cheegerConstant_nonneg adj hV
  let g : V → ℝ := fun v => (f v) ^ 2
  have hg : ∀ v, 0 ≤ g v := fun v => sq_nonneg (f v)
  obtain ⟨m, t, ht0, htMono, _, hCoarea, hLayer⟩ := discrete_coarea_and_layer_cake adj hSymm g hg
  have hCoareaLower : hG * (∑ v : V, (f v) ^ 2) ≤ totalVariation adj g := by
    change hG * (∑ v : V, g v) ≤ totalVariation adj g
    rw [hLayer, hCoarea, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hStepNonneg : 0 ≤ t k.succ - t k.castSucc :=
      sub_nonneg.mpr (le_of_lt (htMono (Fin.castSucc_lt_succ (i := k))))
    have hLevelPos : 0 < t k.succ := by
      rw [← ht0]
      exact htMono (Fin.succ_pos k)
    have hSub : superlevel g (t k.succ) ⊆ Finset.univ.filter (fun v => 0 < f v) := by
      intro v hv
      simp only [superlevel, Finset.mem_filter, Finset.mem_univ, true_and, g] at hv ⊢
      have hSqPos : 0 < (f v) ^ 2 := lt_of_lt_of_le hLevelPos hv
      rcases lt_or_eq_of_le (hf v) with hpos | hzero
      · exact hpos
      · rw [← hzero] at hSqPos
        norm_num at hSqPos
    have hHalf : 2 * (superlevel g (t k.succ)).card ≤ Fintype.card V :=
      le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hSub)) hSupp
    have hCheeg := cheegerConstant_mul_le_boundary adj hV hHalf
    calc hG * ((t k.succ - t k.castSucc) * ((superlevel g (t k.succ)).card : ℝ))
        = (t k.succ - t k.castSucc) * (hG * ((superlevel g (t k.succ)).card : ℝ)) := by ring
      _ ≤ (t k.succ - t k.castSucc) * ((edgeBoundary adj (superlevel g (t k.succ))).card : ℝ) :=
          mul_le_mul_of_nonneg_left hCheeg hStepNonneg
  have hCS :
      (totalVariation adj g) ^ 2 ≤ 2 * Δ * dirichletEnergy adj f * (∑ v : V, (f v) ^ 2) := by
    let E : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p => adj p.1 p.2
    have hTV_E :
        2 * totalVariation adj g = ∑ p ∈ E, |f p.1 - f p.2| * (f p.1 + f p.2) := by
      unfold totalVariation
      have h1 :
          (∑ u : V, ∑ v : V, if adj u v then |g u - g v| else 0) =
            ∑ p ∈ E, |f p.1 - f p.2| * (f p.1 + f p.2) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : adj u v
        · simp only [huv, ↓reduceIte]
          have hFactor : g u - g v = (f u - f v) * (f u + f v) := by
            dsimp only [g]
            ring
          rw [hFactor, abs_mul, abs_of_nonneg (add_nonneg (hf u) (hf v))]
        · simp [huv]
      linarith
    have hDir_E : 2 * dirichletEnergy adj f = ∑ p ∈ E, (f p.1 - f p.2) ^ 2 := by
      unfold dirichletEnergy
      have h1 :
          (∑ u : V, ∑ v : V, if adj u v then (f u - f v) ^ 2 else 0) =
            ∑ p ∈ E, (f p.1 - f p.2) ^ 2 := by
        rw [Finset.sum_filter, Finset.sum_product]
      linarith
    have hSumPlus :
        (∑ p ∈ E, (f p.1 + f p.2) ^ 2) ≤ 4 * Δ * ∑ v : V, (f v) ^ 2 := by
      have hStep1 :
          (∑ p ∈ E, (f p.1 + f p.2) ^ 2) ≤ ∑ p ∈ E, (2 * (f p.1) ^ 2 + 2 * (f p.2) ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        nlinarith [sq_nonneg (f p.1 - f p.2)]
      have hStep2 :
          (∑ p ∈ E, (2 * (f p.1) ^ 2 + 2 * (f p.2) ^ 2)) =
            4 * ∑ u : V, ((Finset.univ.filter (adj u)).card : ℝ) * (f u) ^ 2 := by
        have hUnfilter :
            (∑ p ∈ E, (2 * (f p.1) ^ 2 + 2 * (f p.2) ^ 2)) =
              ∑ u : V, ∑ v : V, if adj u v then (2 * (f u) ^ 2 + 2 * (f v) ^ 2) else 0 := by
          rw [Finset.sum_filter, Finset.sum_product]
        rw [hUnfilter]
        have hSplit :
            (∑ u : V, ∑ v : V, if adj u v then (2 * (f u) ^ 2 + 2 * (f v) ^ 2) else 0) =
              (∑ u : V, ∑ v : V, if adj u v then 2 * (f u) ^ 2 else 0) +
              (∑ u : V, ∑ v : V, if adj u v then 2 * (f v) ^ 2 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h : adj u v <;> simp [h]
        have hSwap2 :
            (∑ u : V, ∑ v : V, if adj u v then 2 * (f v) ^ 2 else 0) =
              ∑ u : V, ∑ v : V, if adj u v then 2 * (f u) ^ 2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          have hAdj : adj v u ↔ adj u v := ⟨hSymm v u, hSymm u v⟩
          simp [hAdj]
        have hCount :
            (∑ u : V, ∑ v : V, if adj u v then 2 * (f u) ^ 2 else 0) =
              2 * ∑ u : V, ((Finset.univ.filter (adj u)).card : ℝ) * (f u) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hSplit, hSwap2, hCount]
        ring
      have hStep3 :
          4 * (∑ u : V, ((Finset.univ.filter (adj u)).card : ℝ) * (f u) ^ 2) ≤
            4 * Δ * ∑ u : V, (f u) ^ 2 := by
        calc 4 * (∑ u : V, ((Finset.univ.filter (adj u)).card : ℝ) * (f u) ^ 2)
            ≤ 4 * (∑ u : V, Δ * (f u) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact Finset.sum_le_sum fun u _ =>
                mul_le_mul_of_nonneg_right (hDeg u) (sq_nonneg (f u))
          _ = 4 * Δ * ∑ u : V, (f u) ^ 2 := by
              rw [← Finset.mul_sum, mul_assoc]
      linarith
    have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq E
      (fun p => |f p.1 - f p.2|) (fun p => f p.1 + f p.2)
    have hSqAbs : (∑ p ∈ E, |f p.1 - f p.2| ^ 2) = 2 * dirichletEnergy adj f := by
      rw [hDir_E]
      refine Finset.sum_congr rfl fun p _ => sq_abs _
    rw [← hTV_E, hSqAbs] at hCauchy
    have hDirNonneg : 0 ≤ 2 * dirichletEnergy adj f := by
      rw [hDir_E]
      exact Finset.sum_nonneg fun p _ => sq_nonneg _
    have hBound := le_trans hCauchy (mul_le_mul_of_nonneg_left hSumPlus hDirNonneg)
    nlinarith
  have hSqNonneg : 0 ≤ ∑ v : V, (f v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hSqLe : (hG * ∑ v : V, (f v) ^ 2) ^ 2 ≤ (totalVariation adj g) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hhG hSqNonneg) hCoareaLower 2
  have hChain : (hG * ∑ v : V, (f v) ^ 2) ^ 2 ≤ 2 * Δ * dirichletEnergy adj f * (∑ v : V, (f v) ^ 2) :=
    le_trans hSqLe hCS
  rcases eq_or_lt_of_le hSqNonneg with hZero | hPos
  · rw [← hZero, mul_zero]
    unfold dirichletEnergy
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => by split_ifs <;> positivity)
  · have hDiv : hG ^ 2 * (∑ v : V, (f v) ^ 2) ≤ 2 * Δ * dirichletEnergy adj f := by
      have h1 : (hG ^ 2 * (∑ v : V, (f v) ^ 2)) * (∑ v : V, (f v) ^ 2) ≤
          (2 * Δ * dirichletEnergy adj f) * (∑ v : V, (f v) ^ 2) := by
        linarith
      exact le_of_mul_le_mul_right h1 hPos
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

private lemma exists_median {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 0 < Fintype.card V) (f : V → ℝ) :
    ∃ m : ℝ,
      2 * (Finset.univ.filter fun v => m < f v).card ≤ Fintype.card V ∧
      2 * (Finset.univ.filter fun v => f v < m).card ≤ Fintype.card V := by
  let S : Finset ℝ := Finset.univ.image f
  have hSnonempty : S.Nonempty := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hV
    exact ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩
  let A : Finset ℝ := S.filter fun c => Fintype.card V < 2 * (Finset.univ.filter fun v => f v ≤ c).card
  have hAnonempty : A.Nonempty := by
    refine ⟨S.max' hSnonempty, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.max'_mem S hSnonempty, ?_⟩
    have hAll : (Finset.univ.filter fun v => f v ≤ S.max' hSnonempty) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' S (f v) (Finset.mem_image_of_mem f (Finset.mem_univ v))
    rw [hAll, Finset.card_univ]
    omega
  let m : ℝ := A.min' hAnonempty
  refine ⟨m, ?_, ?_⟩
  · have hmMem : m ∈ A := Finset.min'_mem A hAnonempty
    rw [Finset.mem_filter] at hmMem
    have hComp :
        (Finset.univ.filter fun v => m < f v).card +
        (Finset.univ.filter fun v => f v ≤ m).card = Fintype.card V := by
      have hDisj : Disjoint (Finset.univ.filter fun v => m < f v)
          (Finset.univ.filter fun v => f v ≤ m) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        rw [Finset.mem_filter] at h1 h2
        linarith
      have hUnion : (Finset.univ.filter fun v => m < f v) ∪
          (Finset.univ.filter fun v => f v ≤ m) = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge m (f v)
      rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_univ]
    omega
  · by_cases hLtEmpty : (Finset.univ.filter fun v => f v < m).Nonempty
    · let B : Finset ℝ := S.filter fun c => c < m
      have hBnonempty : B.Nonempty := by
        obtain ⟨v, hv⟩ := hLtEmpty
        rw [Finset.mem_filter] at hv
        exact ⟨f v, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ v), hv.2⟩⟩
      let prev : ℝ := B.max' hBnonempty
      have hPrevMem : prev ∈ B := Finset.max'_mem B hBnonempty
      rw [Finset.mem_filter] at hPrevMem
      have hNotA : prev ∉ A := by
        intro hInA
        have hLe := Finset.min'_le A prev hInA
        linarith [hPrevMem.2]
      have hLeHalf : 2 * (Finset.univ.filter fun v => f v ≤ prev).card ≤ Fintype.card V := by
        by_contra hGt
        push Not at hGt
        exact hNotA (Finset.mem_filter.mpr ⟨hPrevMem.1, hGt⟩)
      have hSub : (Finset.univ.filter fun v => f v < m) ⊆ Finset.univ.filter fun v => f v ≤ prev := by
        intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ v, ?_⟩
        exact Finset.le_max' B (f v)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ v), hv.2⟩)
      exact le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hSub)) hLeHalf
    · rw [Finset.not_nonempty_iff_eq_empty] at hLtEmpty
      rw [hLtEmpty, Finset.card_empty]
      omega

private lemma cheeger_zero_mean {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hSymm : ∀ u v, adj u v → adj v u)
    (hV : 2 ≤ Fintype.card V)
    (Δ : ℝ) (hΔ : 0 < Δ) (hDeg : ∀ v : V, ((Finset.univ.filter (adj v)).card : ℝ) ≤ Δ)
    (f : V → ℝ) (hMean : ∑ v : V, f v = 0) :
    (cheegerConstant adj hV ^ 2 / (2 * Δ)) * (∑ v : V, (f v) ^ 2) ≤ dirichletEnergy adj f := by
  obtain ⟨m, hmPos, hmNeg⟩ := exists_median (by omega : 0 < Fintype.card V) f
  let fPos : V → ℝ := fun v => max (f v - m) 0
  let fNeg : V → ℝ := fun v => max (m - f v) 0
  have hPosSupp : 2 * (Finset.univ.filter fun v => 0 < fPos v).card ≤ Fintype.card V := by
    have hEq : (Finset.univ.filter fun v => 0 < fPos v) = Finset.univ.filter fun v => m < f v := by
      ext v
      simp [fPos, sub_pos]
    rw [hEq]
    exact hmPos
  have hNegSupp : 2 * (Finset.univ.filter fun v => 0 < fNeg v).card ≤ Fintype.card V := by
    have hEq : (Finset.univ.filter fun v => 0 < fNeg v) = Finset.univ.filter fun v => f v < m := by
      ext v
      simp [fNeg, sub_pos]
    rw [hEq]
    exact hmNeg
  have h1 := cheeger_nonneg_half_support adj hSymm hV Δ hΔ hDeg fPos (fun v => le_max_right _ _) hPosSupp
  have h2 := cheeger_nonneg_half_support adj hSymm hV Δ hΔ hDeg fNeg (fun v => le_max_right _ _) hNegSupp
  have hSqShift : ∑ v : V, (f v) ^ 2 ≤ ∑ v : V, ((fPos v) ^ 2 + (fNeg v) ^ 2) := by
    have hPoint : ∀ v : V, (fPos v) ^ 2 + (fNeg v) ^ 2 = (f v - m) ^ 2 := by
      intro v
      rcases le_total m (f v) with hmv | hvm
      · simp [fPos, fNeg, max_eq_left (sub_nonneg.mpr hmv), max_eq_right (sub_nonpos.mpr hmv)]
      · simp only [fPos, fNeg, max_eq_right (sub_nonpos.mpr hvm), max_eq_left (sub_nonneg.mpr hvm)]
        ring
    simp_rw [hPoint]
    have hExpand :
        (∑ v : V, (f v - m) ^ 2) =
          (∑ v : V, (f v) ^ 2) - 2 * m * (∑ v : V, f v) + (Fintype.card V : ℝ) * m ^ 2 := by
      have h1 : ∀ v : V, (f v - m) ^ 2 = (f v) ^ 2 - 2 * m * f v + m ^ 2 := fun v => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hExpand, hMean]
    nlinarith [sq_nonneg m]
  have hDirSplit : dirichletEnergy adj fPos + dirichletEnergy adj fNeg ≤ dirichletEnergy adj f := by
    unfold dirichletEnergy
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : adj u v
    · simp only [huv, ↓reduceIte]
      have hPoint : (fPos u - fPos v) ^ 2 + (fNeg u - fNeg v) ^ 2 ≤ (f u - f v) ^ 2 := by
        rcases le_total m (f u) with hu | hu <;> rcases le_total m (f v) with hv | hv
        · simp only [fPos, fNeg, max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv),
            max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv)]
          nlinarith
        · simp only [fPos, fNeg, max_eq_left (sub_nonneg.mpr hu), max_eq_right (sub_nonpos.mpr hv),
            max_eq_right (sub_nonpos.mpr hu), max_eq_left (sub_nonneg.mpr hv)]
          nlinarith
        · simp only [fPos, fNeg, max_eq_right (sub_nonpos.mpr hu), max_eq_left (sub_nonneg.mpr hv),
            max_eq_left (sub_nonneg.mpr hu), max_eq_right (sub_nonpos.mpr hv)]
          nlinarith
        · simp only [fPos, fNeg, max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv),
            max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv)]
          nlinarith
      exact hPoint
    · simp [huv]
  have hCoefNonneg : 0 ≤ cheegerConstant adj hV ^ 2 / (2 * Δ) := by positivity
  calc (cheegerConstant adj hV ^ 2 / (2 * Δ)) * ∑ v : V, (f v) ^ 2
      ≤ (cheegerConstant adj hV ^ 2 / (2 * Δ)) * ∑ v : V, ((fPos v) ^ 2 + (fNeg v) ^ 2) :=
        mul_le_mul_of_nonneg_left hSqShift hCoefNonneg
    _ = (cheegerConstant adj hV ^ 2 / (2 * Δ)) * (∑ v : V, (fPos v) ^ 2) +
        (cheegerConstant adj hV ^ 2 / (2 * Δ)) * (∑ v : V, (fNeg v) ^ 2) := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ dirichletEnergy adj fPos + dirichletEnergy adj fNeg := add_le_add h1 h2
    _ ≤ dirichletEnergy adj f := hDirSplit

private lemma laplacian_quadratic_form {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (hSymm : ∀ u v, adj u v → adj v u)
    (f : V → ℝ) :
    (∑ u : V, f u * graphLaplacian adj f u) = dirichletEnergy adj f := by
  unfold graphLaplacian dirichletEnergy
  have h1 :
      (∑ u : V, f u * ∑ v : V, if adj u v then f u - f v else 0) =
        ∑ u : V, ∑ v : V, if adj u v then f u * (f u - f v) else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have h2 :
      (∑ u : V, ∑ v : V, if adj u v then f u * (f u - f v) else 0) =
        ∑ u : V, ∑ v : V, if adj u v then f v * (f v - f u) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hAdj : adj v u ↔ adj u v := ⟨hSymm v u, hSymm u v⟩
    simp [hAdj]
  have h3 :
      (∑ u : V, ∑ v : V, if adj u v then f u * (f u - f v) else 0) +
      (∑ u : V, ∑ v : V, if adj u v then f v * (f v - f u) else 0) =
        ∑ u : V, ∑ v : V, if adj u v then (f u - f v) ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : adj u v
    · simp only [huv, ↓reduceIte]
      ring
    · simp [huv]
  linarith

private lemma laplacian_sum_zero {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (hSymm : ∀ u v, adj u v → adj v u)
    (f : V → ℝ) :
    (∑ u : V, graphLaplacian adj f u) = 0 := by
  unfold graphLaplacian
  have hSwap :
      (∑ u : V, ∑ v : V, if adj u v then f u - f v else 0) =
        ∑ u : V, ∑ v : V, if adj u v then f v - f u else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hAdj : adj v u ↔ adj u v := ⟨hSymm v u, hSymm u v⟩
    simp [hAdj]
  have hSum :
      (∑ u : V, ∑ v : V, if adj u v then f u - f v else 0) +
      (∑ u : V, ∑ v : V, if adj u v then f v - f u else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases huv : adj u v <;> simp [huv]
  linarith

private lemma normAdjacency_quadratic_identity {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (hSymm : ∀ u v, adj u v → adj v u)
    (Δ : ℝ) (f : V → ℝ) :
    (∑ u : V, f u * normAdjacency adj Δ f u) =
      (1 / Δ) * ((∑ u : V, ((Finset.univ.filter (adj u)).card : ℝ) * (f u) ^ 2) -
        dirichletEnergy adj f) := by
  unfold normAdjacency
  rw [← laplacian_quadratic_form adj hSymm f]
  unfold graphLaplacian
  have hPull :
      (∑ u : V, f u * ((1 / Δ) * ∑ v : V, if adj u v then f v else 0)) =
        (1 / Δ) * ∑ u : V, f u * ∑ v : V, if adj u v then f v else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hPull]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hDegSum :
      ((Finset.univ.filter (adj u)).card : ℝ) * (f u) ^ 2 =
        ∑ v : V, if adj u v then f u * f u else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sq]
  rw [hDegSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

private lemma real_vec_sq_sum_pos {V : Type*} [Fintype V] {f : V → ℝ} (hf : f ≠ 0) :
    0 < ∑ v : V, (f v) ^ 2 := by
  have hExists : ∃ v : V, f v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (funext hall)
  obtain ⟨v₀, hv₀⟩ := hExists
  exact Finset.sum_pos' (fun v _ => sq_nonneg _) ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩

/-- **Theorem 2 (Discrete Coarea Formula & Cheeger-Kesten Spectral Gap).**
    On any finite symmetric graph `(V, adj)` with `|V| ≥ 2` and maximum degree `≤ Δ` (`Δ > 0`),
    with exact Cheeger constant `h_G = cheegerConstant adj hV`:
    (1) Exact discrete coarea and layer-cake formulas hold for every nonnegative `g : V → ℝ`;
    (2) Half-supported Cheeger inequality `(h_G^2 / (2 Δ)) ∑ (f v)^2 ≤ ℰ(f)` holds for every
        `f ≥ 0` supported on at most `|V| / 2` vertices;
    (3) Full discrete Cheeger inequality `(h_G^2 / (2 Δ)) ∑ (f v)^2 ≤ ℰ(f)` holds for every
        zero-mean function `∑ f = 0`;
    (4) Every nonzero Laplacian eigenvalue satisfies `λ ≥ h_G^2 / (2 Δ)`, and every zero-mean
        normalized adjacency Rayleigh quotient and eigenvalue satisfies `ρ ≤ 1 - h_G^2 / (2 Δ^2)`;
    (5) On any expander family with `Δ = 24` and `h_G ≥ c > 0` (such as finite balls in the
        24-regular `{3, 4, 3, 4}` honeycomb), `λ ≥ c^2 / 48 > 0` and `ρ ≤ 1 - c^2 / 1152 < 1`
        uniformly in `|V|`. -/
theorem thm_discrete_coarea_cheeger_kesten_spectral_gap
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hSymm : ∀ u v, adj u v → adj v u)
    (hV : 2 ≤ Fintype.card V)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (hDeg : ∀ v : V, ((Finset.univ.filter (adj v)).card : ℝ) ≤ Δ) :
    (∀ g : V → ℝ, (∀ v, 0 ≤ g v) →
      ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
        t 0 = 0 ∧ StrictMono t ∧ (∀ v, ∃ j, g v = t j) ∧
        totalVariation adj g =
          ∑ k : Fin m, (t k.succ - t k.castSucc) *
            ((edgeBoundary adj (superlevel g (t k.succ))).card : ℝ) ∧
        (∑ v : V, g v) =
          ∑ k : Fin m, (t k.succ - t k.castSucc) * ((superlevel g (t k.succ)).card : ℝ)) ∧
    (∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
      2 * (Finset.univ.filter fun v => 0 < f v).card ≤ Fintype.card V →
      (cheegerConstant adj hV ^ 2 / (2 * Δ)) * (∑ v : V, (f v) ^ 2) ≤ dirichletEnergy adj f) ∧
    (∀ f : V → ℝ, (∑ v : V, f v) = 0 →
      (cheegerConstant adj hV ^ 2 / (2 * Δ)) * (∑ v : V, (f v) ^ 2) ≤ dirichletEnergy adj f) ∧
    ((∀ (f : V → ℝ) (lam : ℝ), f ≠ 0 → lam ≠ 0 →
        graphLaplacian adj f = (fun u => lam * f u) →
        cheegerConstant adj hV ^ 2 / (2 * Δ) ≤ lam) ∧
     (∀ f : V → ℝ, (∑ v : V, f v) = 0 →
        (∑ u : V, f u * normAdjacency adj Δ f u) ≤
          (1 - cheegerConstant adj hV ^ 2 / (2 * Δ ^ 2)) * (∑ u : V, (f u) ^ 2)) ∧
     (∀ (f : V → ℝ) (ρ : ℝ), f ≠ 0 → (∑ v : V, f v) = 0 →
        normAdjacency adj Δ f = (fun u => ρ * f u) →
        ρ ≤ 1 - cheegerConstant adj hV ^ 2 / (2 * Δ ^ 2))) ∧
    (Δ = 24 → ∀ c : ℝ, 0 < c → c ≤ cheegerConstant adj hV →
      (0 < c ^ 2 / 48) ∧ (1 - c ^ 2 / 1152 < 1) ∧
      (∀ (f : V → ℝ) (lam : ℝ), f ≠ 0 → lam ≠ 0 →
        graphLaplacian adj f = (fun u => lam * f u) → c ^ 2 / 48 ≤ lam) ∧
      (∀ (f : V → ℝ) (ρ : ℝ), f ≠ 0 → (∑ v : V, f v) = 0 →
        normAdjacency adj Δ f = (fun u => ρ * f u) → ρ ≤ 1 - c ^ 2 / 1152)) := by
  have hCoareaAll := fun g hg => discrete_coarea_and_layer_cake adj hSymm g hg
  have hHalfAll := fun f hf hSupp => cheeger_nonneg_half_support adj hSymm hV Δ hΔ hDeg f hf hSupp
  have hZeroAll := fun f hMean => cheeger_zero_mean adj hSymm hV Δ hΔ hDeg f hMean
  have hLapEig : ∀ (f : V → ℝ) (lam : ℝ), f ≠ 0 → lam ≠ 0 →
      graphLaplacian adj f = (fun u => lam * f u) →
      cheegerConstant adj hV ^ 2 / (2 * Δ) ≤ lam := by
    intro f lam hf hlam hEig
    have hMean : ∑ v : V, f v = 0 := by
      have h0 := laplacian_sum_zero adj hSymm f
      rw [hEig, ← Finset.mul_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left hlam
    have hCheeg := hZeroAll f hMean
    have hQuad := laplacian_quadratic_form adj hSymm f
    rw [hEig] at hQuad
    have hQuad' : lam * (∑ u : V, (f u) ^ 2) = dirichletEnergy adj f := by
      rw [← hQuad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [← hQuad'] at hCheeg
    exact le_of_mul_le_mul_right hCheeg (real_vec_sq_sum_pos hf)
  have hAdjRayleigh : ∀ f : V → ℝ, (∑ v : V, f v) = 0 →
      (∑ u : V, f u * normAdjacency adj Δ f u) ≤
        (1 - cheegerConstant adj hV ^ 2 / (2 * Δ ^ 2)) * (∑ u : V, (f u) ^ 2) := by
    intro f hMean
    rw [normAdjacency_quadratic_identity adj hSymm Δ f]
    have hDegBound :
        (∑ u : V, ((Finset.univ.filter (adj u)).card : ℝ) * (f u) ^ 2) ≤
          Δ * ∑ u : V, (f u) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_right (hDeg u) (sq_nonneg (f u))
    have hCheeg := hZeroAll f hMean
    have hDiff :
        (∑ u : V, ((Finset.univ.filter (adj u)).card : ℝ) * (f u) ^ 2) - dirichletEnergy adj f ≤
          (Δ - cheegerConstant adj hV ^ 2 / (2 * Δ)) * ∑ u : V, (f u) ^ 2 := by
      linarith
    have hMul := mul_le_mul_of_nonneg_left hDiff (by positivity : 0 ≤ 1 / Δ)
    have hAlg :
        (1 / Δ) * ((Δ - cheegerConstant adj hV ^ 2 / (2 * Δ)) * ∑ u : V, (f u) ^ 2) =
          (1 - cheegerConstant adj hV ^ 2 / (2 * Δ ^ 2)) * ∑ u : V, (f u) ^ 2 := by
      field_simp [ne_of_gt hΔ]
    linarith
  have hAdjEig : ∀ (f : V → ℝ) (ρ : ℝ), f ≠ 0 → (∑ v : V, f v) = 0 →
      normAdjacency adj Δ f = (fun u => ρ * f u) →
      ρ ≤ 1 - cheegerConstant adj hV ^ 2 / (2 * Δ ^ 2) := by
    intro f ρ hf hMean hEig
    have hRay := hAdjRayleigh f hMean
    rw [hEig] at hRay
    have hLhs : (∑ u : V, f u * (ρ * f u)) = ρ * ∑ u : V, (f u) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hLhs] at hRay
    exact le_of_mul_le_mul_right hRay (real_vec_sq_sum_pos hf)
  refine ⟨hCoareaAll, hHalfAll, hZeroAll, ⟨hLapEig, hAdjRayleigh, hAdjEig⟩, ?_⟩
  intro hΔ24 c hc hch
  have hcSq : c ^ 2 ≤ cheegerConstant adj hV ^ 2 := by nlinarith
  refine ⟨by positivity, by nlinarith [sq_pos_of_pos hc], ?_, ?_⟩
  · intro f lam hf hlam hEig
    have h1 := hLapEig f lam hf hlam hEig
    rw [hΔ24] at h1
    linarith
  · intro f ρ hf hMean hEig
    have h1 := hAdjEig f ρ hf hMean hEig
    rw [hΔ24] at h1
    linarith

/-! ## Section 3: Exact `D_4` Spherical 5-Design `O(a^4)` Fourier Isotropy & `ℤ^4` Obstruction -/

/-- Squared Euclidean norm `‖k‖^2 = ∑_{μ=0}^3 k_μ^2` on `ℝ^4`. -/
def euclidNormSq (k : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, (k μ) ^ 2

/-- Inner product `k · r` with the `r`-th exact `D_4` root (`r : Fin 24`). -/
def d4Dot (k : Fin 4 → ℝ) (r : Fin 24) : ℝ :=
  ∑ μ : Fin 4, (Work.Base.D4.root24 r μ : ℝ) * k μ

/-- Inner product `k · e` with the `i`-th exact `ℤ^4` axial neighbor (`i : Fin 8`). -/
def z4Dot (k : Fin 4 → ℝ) (i : Fin 8) : ℝ :=
  ∑ μ : Fin 4, (Work.Base.D4.z4Neighbor i μ : ℝ) * k μ

/-- Exact `D_4` lattice Fourier dispersion
    `ω^2_{D_4}(k, a) = (1 / (6 a^2)) ∑_{r ∈ D_4} (1 - cos(a (k · r)))`. -/
def d4Dispersion (k : Fin 4 → ℝ) (a : ℝ) : ℝ :=
  (1 / (6 * a ^ 2)) * ∑ r : Fin 24, (1 - Real.cos (a * d4Dot k r))

/-- Exact `ℤ^4` hypercubic lattice Fourier dispersion
    `ω^2_{ℤ^4}(k, a) = (1 / a^2) ∑_{i ∈ ℤ^4} (1 - cos(a (k · e_i)))`. -/
def z4Dispersion (k : Fin 4 → ℝ) (a : ℝ) : ℝ :=
  (1 / a ^ 2) * ∑ i : Fin 8, (1 - Real.cos (a * z4Dot k i))

/-- Canonical unit axial wavevector `k_axis = (1, 0, 0, 0)`. -/
def kAxis : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Canonical unit diagonal wavevector `k_diag = (1/2, 1/2, 1/2, 1/2)`. -/
def kDiag : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

private lemma nonneg_of_deriv_nonneg_from_zero {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hDeriv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hNonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hPos
  · linarith
  · have hCont : ContinuousOn f (Set.Icc 0 x) :=
      (continuous_iff_continuousAt.mpr fun y => (hDeriv y).continuousAt).continuousOn
    obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope f f' hPos hCont (fun y _ => hDeriv y)
    have hfx : f x = x * f' c := by
      rw [hf0, sub_zero, sub_zero] at hSlope
      have hx0 : x ≠ 0 := ne_of_gt hPos
      field_simp [hx0] at hSlope
      linarith
    rw [hfx]
    exact mul_nonneg (le_of_lt hPos) (hNonneg c (le_of_lt hc.1))

private lemma cos_taylor6_remainder_nonneg_and_le (x : ℝ) :
    0 ≤ (1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24) ∧
    (1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24) ≤ x ^ 6 / 720 := by
  have hGe0 : ∀ y : ℝ, 0 ≤ y →
      0 ≤ (1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24) ∧
      (1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24) ≤ y ^ 6 / 720 := by
    have h0 : ∀ y : ℝ, 0 ≤ y → 0 ≤ 1 - Real.cos y := fun y _ =>
      sub_nonneg.mpr (Real.cos_le_one y)
    have hd_sin1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t - Real.sin t) (1 - Real.cos y) y := by
      intro y
      exact (hasDerivAt_id y).fun_sub (Real.hasDerivAt_sin y)
    have hd_cos1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin y) y := by
      intro y
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (Real.hasDerivAt_cos y)
    have hd_pow2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
      intro y
      convert (hasDerivAt_pow 2 y).div_const 2 using 1
      ring
    have hd_pow3 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 3 / 6) (y ^ 2 / 2) y := by
      intro y
      convert (hasDerivAt_pow 3 y).div_const 6 using 1
      ring
    have hd_pow4 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 4 / 24) (y ^ 3 / 6) y := by
      intro y
      convert (hasDerivAt_pow 4 y).div_const 24 using 1
      ring
    have hd_pow5 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 5 / 120) (y ^ 4 / 24) y := by
      intro y
      convert (hasDerivAt_pow 5 y).div_const 120 using 1
      ring
    have hd_pow6 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 6 / 720) (y ^ 5 / 120) y := by
      intro y
      convert (hasDerivAt_pow 6 y).div_const 720 using 1
      ring
    have h1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y - Real.sin y :=
      nonneg_of_deriv_nonneg_from_zero (by simp) hd_sin1 h0
    have h2 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 2 / 2 - (1 - Real.cos y) :=
      nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => (hd_pow2 y).fun_sub (hd_cos1 y)) h1
    have h3 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 3 / 6 - (y - Real.sin y) :=
      nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => (hd_pow3 y).fun_sub (hd_sin1 y)) h2
    have h4 : ∀ y : ℝ, 0 ≤ y → 0 ≤ (1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24) := by
      refine nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => ?_) h3
      convert (hd_cos1 y).fun_sub ((hd_pow2 y).fun_sub (hd_pow4 y)) using 1
      ring
    have h5 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 5 / 120 - (y ^ 3 / 6 - (y - Real.sin y)) := by
      refine nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => ?_) h4
      convert (hd_pow5 y).fun_sub ((hd_pow3 y).fun_sub (hd_sin1 y)) using 1
      ring
    have h6 : ∀ y : ℝ, 0 ≤ y →
        0 ≤ y ^ 6 / 720 - ((1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24)) := by
      refine nonneg_of_deriv_nonneg_from_zero (by simp) (fun y => ?_) h5
      convert (hd_pow6 y).fun_sub ((hd_cos1 y).fun_sub ((hd_pow2 y).fun_sub (hd_pow4 y))) using 1
      ring
    intro y hy
    exact ⟨h4 y hy, sub_nonneg.mp (h6 y hy)⟩
  rcases le_total 0 x with hx | hx
  · exact hGe0 x hx
  · have h := hGe0 (-x) (neg_nonneg.mpr hx)
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    simpa [Real.cos_neg, h2, h4, h6] using h

private lemma abs_cos_taylor6_remainder_le (x : ℝ) :
    |(1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24)| ≤ x ^ 6 / 720 := by
  obtain ⟨hLo, hHi⟩ := cos_taylor6_remainder_nonneg_and_le x
  rw [abs_of_nonneg hLo]
  exact hHi

private lemma root24_antipodal_equiv :
    ∃ σ : Fin 24 ≃ Fin 24, ∀ (r : Fin 24) (μ : Fin 4),
      Work.Base.D4.root24 (σ r) μ = -Work.Base.D4.root24 r μ := by
  let f : Fin 24 → Fin 24 := fun r => ⟨4 * (r.val / 4) + (3 - r.val % 4), by omega⟩
  have hInv : Function.Involutive f := by
    intro r
    ext
    dsimp only [f]
    omega
  refine ⟨hInv.toPerm, ?_⟩
  have hDec : ∀ (r : Fin 24) (μ : Fin 4),
      Work.Base.D4.root24 (f r) μ = -Work.Base.D4.root24 r μ := by
    decide
  intro r μ
  exact hDec r μ

private lemma d4_sum_dot_pow5_eq_zero (k : Fin 4 → ℝ) :
    (∑ r : Fin 24, (d4Dot k r) ^ 5) = 0 := by
  obtain ⟨σ, hσ⟩ := root24_antipodal_equiv
  have hNeg : ∀ r : Fin 24, d4Dot k (σ r) = -d4Dot k r := by
    intro r
    unfold d4Dot
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hσ r μ, Int.cast_neg]
    ring
  have hEq : (∑ r : Fin 24, (d4Dot k r) ^ 5) = -(∑ r : Fin 24, (d4Dot k r) ^ 5) := by
    calc (∑ r : Fin 24, (d4Dot k r) ^ 5)
        = ∑ r : Fin 24, (d4Dot k (σ r)) ^ 5 :=
          (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
      _ = ∑ r : Fin 24, -((d4Dot k r) ^ 5) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hNeg r]
          ring
      _ = -(∑ r : Fin 24, (d4Dot k r) ^ 5) := Finset.sum_neg_distrib (fun r => (d4Dot k r) ^ 5)
  linarith

private lemma d4_dot_sq_le (k : Fin 4 → ℝ) (r : Fin 24) :
    (d4Dot k r) ^ 2 ≤ 2 * euclidNormSq k := by
  unfold d4Dot euclidNormSq
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    (fun μ => (Work.Base.D4.root24 r μ : ℝ)) k
  have hNorm : (∑ μ : Fin 4, (Work.Base.D4.root24 r μ : ℝ) ^ 2) = 2 := by
    have hz := congrArg (Int.cast : ℤ → ℝ) (Work.Base.D4.root24_normSq r)
    simpa using hz
  rw [hNorm] at hCS
  exact hCS

private lemma z4_sum_dot_pow2 (k : Fin 4 → ℝ) :
    (∑ i : Fin 8, (z4Dot k i) ^ 2) = 2 * euclidNormSq k := by
  unfold z4Dot euclidNormSq
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, Work.Base.D4.z4Neighbor]
  norm_num
  ring

private lemma z4_sum_dot_pow4 (k : Fin 4 → ℝ) :
    (∑ i : Fin 8, (z4Dot k i) ^ 4) = 2 * ∑ μ : Fin 4, (k μ) ^ 4 := by
  unfold z4Dot
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, Work.Base.D4.z4Neighbor]
  norm_num
  ring

private lemma z4_sum_dot_pow6 (k : Fin 4 → ℝ) :
    (∑ i : Fin 8, (z4Dot k i) ^ 6) = 2 * ∑ μ : Fin 4, (k μ) ^ 6 := by
  unfold z4Dot
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, Work.Base.D4.z4Neighbor]
  norm_num
  ring

private lemma z4_dispersion_axis_diag_gap (a : ℝ) (ha : 0 < a) :
    z4Dispersion kDiag a - z4Dispersion kAxis a =
      (16 / a ^ 2) * (Real.sin (a / 4)) ^ 4 := by
  have hAxis : z4Dispersion kAxis a = (1 / a ^ 2) * (2 * (1 - Real.cos a)) := by
    unfold z4Dispersion
    congr 1
    unfold z4Dot kAxis
    simp only [Fin.sum_univ_eight, Fin.sum_univ_four, Work.Base.D4.z4Neighbor,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Real.cos_neg]
    ring
  have hDiag : z4Dispersion kDiag a = (1 / a ^ 2) * (8 * (1 - Real.cos (a / 2))) := by
    unfold z4Dispersion
    congr 1
    unfold z4Dot kDiag
    simp only [Fin.sum_univ_eight, Fin.sum_univ_four, Work.Base.D4.z4Neighbor,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hHalf : a * (1 / 2 : ℝ) = a / 2 := by ring
    have hNegHalf : a * -(1 / 2 : ℝ) = -(a / 2) := by ring
    norm_num [hHalf, hNegHalf, Real.cos_neg]
    ring
  rw [hDiag, hAxis]
  set θ : ℝ := a / 4
  have h2 : a / 2 = 2 * θ := by dsimp only [θ]; ring
  have h4 : a = 2 * (2 * θ) := by dsimp only [θ]; ring
  have hCos2 : Real.cos (2 * θ) = 1 - 2 * (Real.sin θ) ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hCos4 : Real.cos (2 * (2 * θ)) = 1 - 2 * (Real.sin (2 * θ)) ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
  have hSin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hTrig : 8 * (1 - Real.cos (a / 2)) - 2 * (1 - Real.cos a) = 16 * (Real.sin θ) ^ 4 := by
    rw [h2, h4, hCos2, hCos4, hSin2]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have ha0 : a ≠ 0 := ne_of_gt ha
  calc (1 / a ^ 2) * (8 * (1 - Real.cos (a / 2))) - (1 / a ^ 2) * (2 * (1 - Real.cos a))
      = (1 / a ^ 2) * (8 * (1 - Real.cos (a / 2)) - 2 * (1 - Real.cos a)) := by ring
    _ = (1 / a ^ 2) * (16 * (Real.sin θ) ^ 4) := by rw [hTrig]
    _ = (16 / a ^ 2) * (Real.sin θ) ^ 4 := by ring

/-- **Theorem 3 (Exact `D_4` Spherical 5-Design `O(a^4)` Fourier Isotropy & `ℤ^4` Anisotropy Obstruction).**
    For every continuous wavevector `k ∈ ℝ^4` and every lattice spacing `a > 0`:
    (1) Exact `D_4` 2nd-moment spherical 2-design identity: `∑_{r ∈ D_4} (k · r)^2 = 12 ‖k‖^2`;
    (2) Exact `D_4` 4th-moment spherical 4/5-design identity and odd 5th-moment vanishing:
        `∑_{r ∈ D_4} (k · r)^4 = 12 ‖k‖^4` (zero `∑ k_μ^4` anisotropy term) and
        `∑_{r ∈ D_4} (k · r)^5 = 0`;
    (3) Exact analytic `O(a^4)` Fourier dispersion error bound:
        `|ω^2_{D_4}(k, a) - (‖k‖^2 - (a^2 / 12) ‖k‖^4)| ≤ (a^4 / 4320) ∑ (k · r)^6 ≤ (a^4 / 180) ‖k‖^6`;
    (4) Equal-norm rotational isotropy: whenever `‖k₁‖^2 = ‖k₂‖^2`,
        `|ω^2_{D_4}(k₁, a) - ω^2_{D_4}(k₂, a)| ≤ (a^4 / 90) ‖k₁‖^6`;
    (5) Exact `ℤ^4` 2nd/4th moments and `O(a^2)` anisotropic dispersion expansion with `∑ k_μ^4`;
    (6) Explicit cubic obstruction on unit vectors `k_axis = (1,0,0,0)` and `k_diag = (1/2,1/2,1/2,1/2)`:
        `∑ (k_axis · e)^4 = 2 ≠ 1/2 = ∑ (k_diag · e)^4` and the exact non-perturbative gap
        `ω^2_{ℤ^4}(k_diag, a) - ω^2_{ℤ^4}(k_axis, a) = (16 / a^2) sin^4(a / 4) > 0` for all
        `0 < a < 4π`. -/
theorem thm_d4_exact_fourier_o4_isotropy_and_z4_anisotropy_obstruction :
    (∀ k : Fin 4 → ℝ, (∑ r : Fin 24, (d4Dot k r) ^ 2) = 12 * euclidNormSq k) ∧
    (∀ k : Fin 4 → ℝ,
      (∑ r : Fin 24, (d4Dot k r) ^ 4) = 12 * (euclidNormSq k) ^ 2 ∧
      (∑ r : Fin 24, (d4Dot k r) ^ 5) = 0) ∧
    (∀ (k : Fin 4 → ℝ) (a : ℝ), 0 < a →
      |d4Dispersion k a - (euclidNormSq k - (a ^ 2 / 12) * (euclidNormSq k) ^ 2)| ≤
        (a ^ 4 / 4320) * (∑ r : Fin 24, (d4Dot k r) ^ 6) ∧
      (a ^ 4 / 4320) * (∑ r : Fin 24, (d4Dot k r) ^ 6) ≤
        (a ^ 4 / 180) * (euclidNormSq k) ^ 3) ∧
    (∀ (k₁ k₂ : Fin 4 → ℝ) (a : ℝ), 0 < a → euclidNormSq k₁ = euclidNormSq k₂ →
      |d4Dispersion k₁ a - d4Dispersion k₂ a| ≤ (a ^ 4 / 90) * (euclidNormSq k₁) ^ 3) ∧
    ((∀ k : Fin 4 → ℝ,
        (∑ i : Fin 8, (z4Dot k i) ^ 2) = 2 * euclidNormSq k ∧
        (∑ i : Fin 8, (z4Dot k i) ^ 4) = 2 * ∑ μ : Fin 4, (k μ) ^ 4) ∧
     (∀ (k : Fin 4 → ℝ) (a : ℝ), 0 < a →
        |z4Dispersion k a - (euclidNormSq k - (a ^ 2 / 12) * ∑ μ : Fin 4, (k μ) ^ 4)| ≤
          (a ^ 4 / 360) * ∑ μ : Fin 4, (k μ) ^ 6)) ∧
    ((euclidNormSq kAxis = 1 ∧ euclidNormSq kDiag = 1) ∧
     ((∑ i : Fin 8, (z4Dot kAxis i) ^ 4) = 2 ∧ (∑ i : Fin 8, (z4Dot kDiag i) ^ 4) = 1 / 2) ∧
     (∀ a : ℝ, 0 < a →
        z4Dispersion kDiag a - z4Dispersion kAxis a = (16 / a ^ 2) * (Real.sin (a / 4)) ^ 4) ∧
     (∀ a : ℝ, 0 < a → a < 4 * Real.pi → z4Dispersion kAxis a < z4Dispersion kDiag a)) := by
  have hM2 : ∀ k : Fin 4 → ℝ, (∑ r : Fin 24, (d4Dot k r) ^ 2) = 12 * euclidNormSq k :=
    fun k => Work.Base.D4.root24_sum_dot_sq k
  have hM4 : ∀ k : Fin 4 → ℝ, (∑ r : Fin 24, (d4Dot k r) ^ 4) = 12 * (euclidNormSq k) ^ 2 :=
    fun k => Work.Base.D4.root24_sum_dot_pow4 k
  have hD4Err : ∀ (k : Fin 4 → ℝ) (a : ℝ), 0 < a →
      |d4Dispersion k a - (euclidNormSq k - (a ^ 2 / 12) * (euclidNormSq k) ^ 2)| ≤
        (a ^ 4 / 4320) * (∑ r : Fin 24, (d4Dot k r) ^ 6) ∧
      (a ^ 4 / 4320) * (∑ r : Fin 24, (d4Dot k r) ^ 6) ≤
        (a ^ 4 / 180) * (euclidNormSq k) ^ 3 := by
    intro k a ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hQuadPoly :
        euclidNormSq k - (a ^ 2 / 12) * (euclidNormSq k) ^ 2 =
          (1 / (6 * a ^ 2)) * ∑ r : Fin 24,
            ((a * d4Dot k r) ^ 2 / 2 - (a * d4Dot k r) ^ 4 / 24) := by
      have hExpand :
          (∑ r : Fin 24, ((a * d4Dot k r) ^ 2 / 2 - (a * d4Dot k r) ^ 4 / 24)) =
            (a ^ 2 / 2) * (∑ r : Fin 24, (d4Dot k r) ^ 2) -
            (a ^ 4 / 24) * (∑ r : Fin 24, (d4Dot k r) ^ 4) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun r _ => by ring
      rw [hExpand, hM2 k, hM4 k]
      field_simp [ha0]
      ring
    have hPart1 :
        |d4Dispersion k a - (euclidNormSq k - (a ^ 2 / 12) * (euclidNormSq k) ^ 2)| ≤
          (a ^ 4 / 4320) * (∑ r : Fin 24, (d4Dot k r) ^ 6) := by
      unfold d4Dispersion
      rw [hQuadPoly, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_pos (by positivity : 0 < 1 / (6 * a ^ 2))]
      have hTri := Finset.abs_sum_le_sum_abs
        (fun r : Fin 24 => (1 - Real.cos (a * d4Dot k r)) -
          ((a * d4Dot k r) ^ 2 / 2 - (a * d4Dot k r) ^ 4 / 24)) Finset.univ
      have hSumLe :
          (∑ r : Fin 24, |(1 - Real.cos (a * d4Dot k r)) -
              ((a * d4Dot k r) ^ 2 / 2 - (a * d4Dot k r) ^ 4 / 24)|) ≤
            ∑ r : Fin 24, (a * d4Dot k r) ^ 6 / 720 :=
        Finset.sum_le_sum fun r _ => abs_cos_taylor6_remainder_le (a * d4Dot k r)
      have hAlg :
          (1 / (6 * a ^ 2)) * (∑ r : Fin 24, (a * d4Dot k r) ^ 6 / 720) =
            (a ^ 4 / 4320) * (∑ r : Fin 24, (d4Dot k r) ^ 6) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        field_simp [ha0]
        ring
      calc (1 / (6 * a ^ 2)) *
              |∑ r : Fin 24, ((1 - Real.cos (a * d4Dot k r)) -
                ((a * d4Dot k r) ^ 2 / 2 - (a * d4Dot k r) ^ 4 / 24))|
          ≤ (1 / (6 * a ^ 2)) * (∑ r : Fin 24, (a * d4Dot k r) ^ 6 / 720) :=
            mul_le_mul_of_nonneg_left (le_trans hTri hSumLe) (by positivity)
        _ = (a ^ 4 / 4320) * (∑ r : Fin 24, (d4Dot k r) ^ 6) := hAlg
    have hPart2 :
        (a ^ 4 / 4320) * (∑ r : Fin 24, (d4Dot k r) ^ 6) ≤
          (a ^ 4 / 180) * (euclidNormSq k) ^ 3 := by
      have hSum6 :
          (∑ r : Fin 24, (d4Dot k r) ^ 6) ≤ 24 * (euclidNormSq k) ^ 3 := by
        have hEach : ∀ r : Fin 24, (d4Dot k r) ^ 6 ≤ (2 * euclidNormSq k) * (d4Dot k r) ^ 4 := by
          intro r
          have h1 := d4_dot_sq_le k r
          have h4 : 0 ≤ (d4Dot k r) ^ 4 := by positivity
          calc (d4Dot k r) ^ 6 = (d4Dot k r) ^ 2 * (d4Dot k r) ^ 4 := by ring
            _ ≤ (2 * euclidNormSq k) * (d4Dot k r) ^ 4 := mul_le_mul_of_nonneg_right h1 h4
        calc (∑ r : Fin 24, (d4Dot k r) ^ 6)
            ≤ ∑ r : Fin 24, (2 * euclidNormSq k) * (d4Dot k r) ^ 4 :=
              Finset.sum_le_sum fun r _ => hEach r
          _ = (2 * euclidNormSq k) * (∑ r : Fin 24, (d4Dot k r) ^ 4) := (Finset.mul_sum _ _ _).symm
          _ = (2 * euclidNormSq k) * (12 * (euclidNormSq k) ^ 2) := by rw [hM4 k]
          _ = 24 * (euclidNormSq k) ^ 3 := by ring
      have hMul := mul_le_mul_of_nonneg_left hSum6 (by positivity : 0 ≤ a ^ 4 / 4320)
      linarith
    exact ⟨hPart1, hPart2⟩
  have hIso : ∀ (k₁ k₂ : Fin 4 → ℝ) (a : ℝ), 0 < a → euclidNormSq k₁ = euclidNormSq k₂ →
      |d4Dispersion k₁ a - d4Dispersion k₂ a| ≤ (a ^ 4 / 90) * (euclidNormSq k₁) ^ 3 := by
    intro k₁ k₂ a ha hNorm
    obtain ⟨h1a, h1b⟩ := hD4Err k₁ a ha
    obtain ⟨h2a, h2b⟩ := hD4Err k₂ a ha
    let P : ℝ := euclidNormSq k₁ - (a ^ 2 / 12) * (euclidNormSq k₁) ^ 2
    have h1 : |d4Dispersion k₁ a - P| ≤ (a ^ 4 / 180) * (euclidNormSq k₁) ^ 3 := le_trans h1a h1b
    have h2 : |d4Dispersion k₂ a - P| ≤ (a ^ 4 / 180) * (euclidNormSq k₁) ^ 3 := by
      rw [← hNorm] at h2a h2b
      exact le_trans h2a h2b
    have hTri : |d4Dispersion k₁ a - d4Dispersion k₂ a| ≤
        |d4Dispersion k₁ a - P| + |d4Dispersion k₂ a - P| := by
      have hEq : d4Dispersion k₁ a - d4Dispersion k₂ a =
          (d4Dispersion k₁ a - P) - (d4Dispersion k₂ a - P) := by ring
      rw [hEq]
      exact abs_sub _ _
    linarith
  have hZ4Err : ∀ (k : Fin 4 → ℝ) (a : ℝ), 0 < a →
      |z4Dispersion k a - (euclidNormSq k - (a ^ 2 / 12) * ∑ μ : Fin 4, (k μ) ^ 4)| ≤
        (a ^ 4 / 360) * ∑ μ : Fin 4, (k μ) ^ 6 := by
    intro k a ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hQuadPoly :
        euclidNormSq k - (a ^ 2 / 12) * (∑ μ : Fin 4, (k μ) ^ 4) =
          (1 / a ^ 2) * ∑ i : Fin 8, ((a * z4Dot k i) ^ 2 / 2 - (a * z4Dot k i) ^ 4 / 24) := by
      have hExpand :
          (∑ i : Fin 8, ((a * z4Dot k i) ^ 2 / 2 - (a * z4Dot k i) ^ 4 / 24)) =
            (a ^ 2 / 2) * (∑ i : Fin 8, (z4Dot k i) ^ 2) -
            (a ^ 4 / 24) * (∑ i : Fin 8, (z4Dot k i) ^ 4) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
      rw [hExpand, z4_sum_dot_pow2 k, z4_sum_dot_pow4 k]
      field_simp [ha0]
      ring
    unfold z4Dispersion
    rw [hQuadPoly, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / a ^ 2)]
    have hTri := Finset.abs_sum_le_sum_abs
      (fun i : Fin 8 => (1 - Real.cos (a * z4Dot k i)) -
        ((a * z4Dot k i) ^ 2 / 2 - (a * z4Dot k i) ^ 4 / 24)) Finset.univ
    have hSumLe :
        (∑ i : Fin 8, |(1 - Real.cos (a * z4Dot k i)) -
            ((a * z4Dot k i) ^ 2 / 2 - (a * z4Dot k i) ^ 4 / 24)|) ≤
          ∑ i : Fin 8, (a * z4Dot k i) ^ 6 / 720 :=
      Finset.sum_le_sum fun i _ => abs_cos_taylor6_remainder_le (a * z4Dot k i)
    have hAlg :
        (1 / a ^ 2) * (∑ i : Fin 8, (a * z4Dot k i) ^ 6 / 720) =
          (a ^ 4 / 360) * ∑ μ : Fin 4, (k μ) ^ 6 := by
      have h1 :
          (∑ i : Fin 8, (a * z4Dot k i) ^ 6 / 720) =
            (a ^ 6 / 720) * (∑ i : Fin 8, (z4Dot k i) ^ 6) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, z4_sum_dot_pow6 k]
      field_simp [ha0]
      ring
    calc (1 / a ^ 2) *
            |∑ i : Fin 8, ((1 - Real.cos (a * z4Dot k i)) -
              ((a * z4Dot k i) ^ 2 / 2 - (a * z4Dot k i) ^ 4 / 24))|
        ≤ (1 / a ^ 2) * (∑ i : Fin 8, (a * z4Dot k i) ^ 6 / 720) :=
          mul_le_mul_of_nonneg_left (le_trans hTri hSumLe) (by positivity)
      _ = (a ^ 4 / 360) * ∑ μ : Fin 4, (k μ) ^ 6 := hAlg
  refine ⟨hM2, fun k => ⟨hM4 k, d4_sum_dot_pow5_eq_zero k⟩, hD4Err, hIso,
    ⟨fun k => ⟨z4_sum_dot_pow2 k, z4_sum_dot_pow4 k⟩, hZ4Err⟩, ?_⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, z4_dispersion_axis_diag_gap, ?_⟩
  · unfold euclidNormSq kAxis
    simp [Fin.sum_univ_four]
  · unfold euclidNormSq kDiag
    simp [Fin.sum_univ_four]
    norm_num
  · rw [z4_sum_dot_pow4]
    unfold kAxis
    simp [Fin.sum_univ_four]
  · rw [z4_sum_dot_pow4]
    unfold kDiag
    simp [Fin.sum_univ_four]
    norm_num
  · intro a ha haLt
    have hGap := z4_dispersion_axis_diag_gap a ha
    have hSinPos : 0 < Real.sin (a / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hPos : 0 < (16 / a ^ 2) * (Real.sin (a / 4)) ^ 4 := by positivity
    linarith

/-! ## Section 4: Abstract Mourre Virial Theorem & Positive-Commutator Eigenvalue Exclusion -/

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def matComm {d : Type*} [Fintype d] [DecidableEq d] (A B : Matrix d d ℂ) : Matrix d d ℂ :=
  A * B - B * A

/-- Standard conjugate-linear inner product `⟨x, y⟩ = xᴴ · y` on `d → ℂ`. -/
def vecInner {d : Type*} [Fintype d] (x y : d → ℂ) : ℂ :=
  star x ⬝ᵥ y

/-- Operator commutator `[A, B] = A ∘ B - B ∘ A` on linear endomorphisms of `ℋ`. -/
def linComm {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    (A B : ℋ →ₗ[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ :=
  A.comp B - B.comp A

private lemma vecInner_mulVec_adjoint {d : Type*} [Fintype d]
    (M : Matrix d d ℂ) (x y : d → ℂ) :
    vecInner x (M *ᵥ y) = vecInner (Mᴴ *ᵥ x) y := by
  unfold vecInner
  rw [Matrix.dotProduct_mulVec]
  congr 1
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

private lemma vecInner_smul_right {d : Type*} [Fintype d]
    (c : ℂ) (x y : d → ℂ) :
    vecInner x (c • y) = c * vecInner x y := by
  unfold vecInner
  rw [dotProduct_smul, smul_eq_mul]

private lemma vecInner_smul_left {d : Type*} [Fintype d]
    (c : ℂ) (x y : d → ℂ) :
    vecInner (c • x) y = conj c * vecInner x y := by
  unfold vecInner
  rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def]

private lemma vecInner_sub_right {d : Type*} [Fintype d]
    (x y z : d → ℂ) :
    vecInner x (y - z) = vecInner x y - vecInner x z := by
  unfold vecInner
  rw [dotProduct_sub]

private lemma hilbert_virial_and_exclusion
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (H A P_I : ℋ →ₗ[ℂ] ℋ) (hH : H.IsSymmetric) (hP : P_I.IsSymmetric) :
    (∀ (E : ℂ) (ψ : ℋ), H ψ = E • ψ → inner ℂ ψ (linComm H A ψ) = 0) ∧
    (∀ (α : ℝ), 0 < α →
      (∀ φ : ℋ, α * (inner ℂ φ (P_I φ)).re ≤
        (inner ℂ φ (P_I (Complex.I • linComm H A (P_I φ)))).re) →
      ∀ (E : ℂ) (ψ : ℋ), H ψ = E • ψ → P_I ψ = ψ → ψ = 0) := by
  have hVirial : ∀ (E : ℂ) (ψ : ℋ), H ψ = E • ψ → inner ℂ ψ (linComm H A ψ) = 0 := by
    intro E ψ hEig
    by_cases hψ : ψ = 0
    · simp [hψ]
    · have hReal : conj E = E := by
        have hSym := hH ψ ψ
        rw [hEig, inner_smul_left, inner_smul_right] at hSym
        have hNormNe : inner ℂ ψ ψ ≠ 0 := by
          intro h0
          exact hψ (inner_self_eq_zero.mp h0)
        exact mul_right_cancel₀ hNormNe hSym
      have hCalc : inner ℂ ψ (linComm H A ψ) = (conj E - E) * inner ℂ ψ (A ψ) := by
        simp only [linComm, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_right]
        rw [← hH ψ (A ψ), hEig, A.map_smul, inner_smul_left, inner_smul_right]
        ring
      rw [hCalc, hReal, sub_self, zero_mul]
  refine ⟨hVirial, ?_⟩
  intro α hα hMourre E ψ hEig hProj
  have hEst := hMourre ψ
  rw [hProj] at hEst
  have hLhs : (inner ℂ ψ (P_I (Complex.I • linComm H A ψ))).re = 0 := by
    rw [← hP ψ, hProj, inner_smul_right, hVirial E ψ hEig, mul_zero, Complex.zero_re]
  rw [hLhs] at hEst
  have hSelfRe : (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  rw [hSelfRe] at hEst
  have hNormSqLe : ‖ψ‖ ^ 2 ≤ 0 := by nlinarith
  have hNorm0 : ‖ψ‖ = 0 := by nlinarith [sq_nonneg ‖ψ‖, norm_nonneg ψ]
  exact norm_eq_zero.mp hNorm0

private lemma isHermitian_I_smul_matComm {d : Type*} [Fintype d] [DecidableEq d]
    {H A : Matrix d d ℂ} (hH : H.IsHermitian) (hA : A.IsHermitian) :
    (Complex.I • matComm H A).IsHermitian := by
  unfold matComm
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq, hA.eq,
    Complex.star_def, Complex.conj_I, neg_smul, smul_sub, smul_sub, neg_sub]

private lemma matrix_virial_identity {d : Type*} [Fintype d] [DecidableEq d]
    {H A : Matrix d d ℂ} (hH : H.IsHermitian)
    (E : ℂ) (ψ : d → ℂ) (hEig : H *ᵥ ψ = E • ψ) :
    vecInner ψ (matComm H A *ᵥ ψ) = 0 ∧
    vecInner ψ ((Complex.I • matComm H A) *ᵥ ψ) = 0 := by
  have h1 : vecInner ψ (matComm H A *ᵥ ψ) = 0 := by
    by_cases hψ : ψ = 0
    · simp [vecInner, hψ]
    · have hReal : conj E = E := by
        have hSym : vecInner (H *ᵥ ψ) ψ = vecInner ψ (H *ᵥ ψ) := by
          rw [vecInner_mulVec_adjoint, hH.eq]
        rw [hEig, vecInner_smul_left, vecInner_smul_right] at hSym
        have hInnerNe : vecInner ψ ψ ≠ 0 := by
          intro h0
          have hPos := star_dotProduct_self_re_pos hψ
          change (vecInner ψ ψ).re > 0 at hPos
          rw [h0, Complex.zero_re] at hPos
          linarith
        exact mul_right_cancel₀ hInnerNe hSym
      have hCalc : vecInner ψ (matComm H A *ᵥ ψ) = (conj E - E) * vecInner ψ (A *ᵥ ψ) := by
        unfold matComm
        rw [Matrix.sub_mulVec, vecInner_sub_right, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          vecInner_mulVec_adjoint H ψ (A *ᵥ ψ), hH.eq, hEig,
          vecInner_smul_left, Matrix.mulVec_smul, vecInner_smul_right]
        ring
      rw [hCalc, hReal, sub_self, zero_mul]
  refine ⟨h1, ?_⟩
  rw [Matrix.smul_mulVec, vecInner_smul_right, h1, mul_zero]

private lemma matrix_mourre_exclusion {d : Type*} [Fintype d] [DecidableEq d]
    {H A P_I : Matrix d d ℂ} (hH : H.IsHermitian) (hP : P_I.IsHermitian)
    {α : ℝ} (hα : 0 < α)
    (hMourre : (P_I * (Complex.I • matComm H A) * P_I - α • P_I).PosSemidef)
    (E : ℂ) (ψ : d → ℂ) (hEig : H *ᵥ ψ = E • ψ) (hProj : P_I *ᵥ ψ = ψ) :
    ψ = 0 := by
  by_contra hψ
  have hNonneg := hMourre.re_dotProduct_nonneg ψ
  have hTerm1 :
      vecInner ψ ((P_I * (Complex.I • matComm H A) * P_I) *ᵥ ψ) = 0 := by
    rw [← Matrix.mulVec_mulVec, hProj, ← Matrix.mulVec_mulVec,
      vecInner_mulVec_adjoint P_I ψ _, hP.eq, hProj]
    exact (matrix_virial_identity hH E ψ hEig).2
  have hTerm2 : vecInner ψ ((α • P_I) *ᵥ ψ) = (α : ℂ) * vecInner ψ ψ := by
    rw [real_smul_eq_complex_smul, Matrix.smul_mulVec, hProj, vecInner_smul_right]
  have hEval :
      star ψ ⬝ᵥ ((P_I * (Complex.I • matComm H A) * P_I - α • P_I) *ᵥ ψ) =
        -((α : ℂ) * vecInner ψ ψ) := by
    change vecInner ψ ((P_I * (Complex.I • matComm H A) * P_I - α • P_I) *ᵥ ψ) = _
    rw [Matrix.sub_mulVec, vecInner_sub_right, hTerm1, hTerm2, zero_sub]
  change 0 ≤ (star ψ ⬝ᵥ ((P_I * (Complex.I • matComm H A) * P_I - α • P_I) *ᵥ ψ)).re at hNonneg
  rw [hEval] at hNonneg
  have hRe : (-((α : ℂ) * vecInner ψ ψ)).re = -(α * (star ψ ⬝ᵥ ψ).re) := by
    simp [vecInner, Complex.mul_re]
  rw [hRe] at hNonneg
  have hPos := star_dotProduct_self_re_pos hψ
  nlinarith

private lemma matrix_mourre_local_witness :
    ∃ (H A P_I : Matrix (Fin 2) (Fin 2) ℂ),
      H.IsHermitian ∧ A.IsHermitian ∧ P_I.IsHermitian ∧
      P_I * P_I = P_I ∧ P_I ≠ 0 ∧
      (P_I * (Complex.I • matComm H A) * P_I - (2 : ℝ) • P_I).PosSemidef := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, -1]]
  let A : Matrix (Fin 2) (Fin 2) ℂ := ![![0, -Complex.I], ![Complex.I, 0]]
  let P_I : Matrix (Fin 2) (Fin 2) ℂ := ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
  refine ⟨H, A, P_I, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [H]
  · ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [P_I]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P_I] <;> norm_num
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [P_I] at h00
  · have hZero : P_I * (Complex.I • matComm H A) * P_I - (2 : ℝ) • P_I = 0 := by
      ext i j
      simp only [matComm, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.zero_apply, smul_eq_mul, Complex.real_smul]
      fin_cases i <;> fin_cases j <;>
        simp [H, A, P_I] <;>
        ring_nf <;>
        simp [Complex.I_sq]
    rw [hZero]
    exact Matrix.PosSemidef.zero

/-- **Theorem 4 (Abstract Mourre Virial Theorem & Positive-Commutator Eigenvalue Exclusion).**
    (1) On ANY complex inner product space `ℋ` (finite- or infinite-dimensional), for symmetric
        `H, P_I : ℋ →ₗ[ℂ] ℋ` and any `A : ℋ →ₗ[ℂ] ℋ`, the Virial identity `⟪ψ, [H, A] ψ⟫ = 0`
        holds on every eigenvector, and a strict Mourre estimate
        `Re ⟪φ, P_I (i [H, A]) P_I φ⟫ ≥ α Re ⟪φ, P_I φ⟫` (`α > 0`) excludes every nonzero
        eigenvector in `ran P_I`;
    (2) On `Matrix d d ℂ`, `i [H, A]` is Hermitian whenever `H, A` are Hermitian;
    (3) Every eigenvector `H *ᵥ ψ = E • ψ` of Hermitian `H` satisfies `⟨ψ, [H, A] ψ⟩ = 0` and
        `⟨ψ, i [H, A] ψ⟩ = 0`;
    (4) Whenever `(P_I * (i [H, A]) * P_I - α • P_I).PosSemidef` (`α > 0`), `H` has ZERO nonzero
        eigenvectors with `P_I *ᵥ ψ = ψ`;
    (5) Global strict Mourre estimates (`P_I = 1`) are impossible on any nonempty finite-dimensional
        space (confirming strict global continuous-band transport requires infinite dimension),
        while a non-commuting local orthogonal-projection Mourre witness exists already in `2 × 2`
        matrices. -/
theorem thm_positive_commutator_mourre_virial_exclusion
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {d : Type*} [Fintype d] [DecidableEq d] :
    (∀ (H A P_I : ℋ →ₗ[ℂ] ℋ), H.IsSymmetric → P_I.IsSymmetric →
      (∀ (E : ℂ) (ψ : ℋ), H ψ = E • ψ → inner ℂ ψ (linComm H A ψ) = 0) ∧
      (∀ (α : ℝ), 0 < α →
        (∀ φ : ℋ, α * (inner ℂ φ (P_I φ)).re ≤
          (inner ℂ φ (P_I (Complex.I • linComm H A (P_I φ)))).re) →
        ∀ (E : ℂ) (ψ : ℋ), H ψ = E • ψ → P_I ψ = ψ → ψ = 0)) ∧
    (∀ (H A : Matrix d d ℂ), H.IsHermitian → A.IsHermitian →
      (Complex.I • matComm H A).IsHermitian) ∧
    (∀ (H A : Matrix d d ℂ), H.IsHermitian →
      ∀ (E : ℂ) (ψ : d → ℂ), H *ᵥ ψ = E • ψ →
        vecInner ψ (matComm H A *ᵥ ψ) = 0 ∧
        vecInner ψ ((Complex.I • matComm H A) *ᵥ ψ) = 0) ∧
    (∀ (H A P_I : Matrix d d ℂ), H.IsHermitian → P_I.IsHermitian →
      ∀ (α : ℝ), 0 < α →
        (P_I * (Complex.I • matComm H A) * P_I - α • P_I).PosSemidef →
        ∀ (E : ℂ) (ψ : d → ℂ), H *ᵥ ψ = E • ψ → P_I *ᵥ ψ = ψ → ψ = 0) ∧
    ((Nonempty d → ∀ (H A : Matrix d d ℂ) (α : ℝ), H.IsHermitian → 0 < α →
        ¬ (Complex.I • matComm H A - α • (1 : Matrix d d ℂ)).PosSemidef) ∧
     (∃ (H A P_I : Matrix (Fin 2) (Fin 2) ℂ),
        H.IsHermitian ∧ A.IsHermitian ∧ P_I.IsHermitian ∧
        P_I * P_I = P_I ∧ P_I ≠ 0 ∧
        (P_I * (Complex.I • matComm H A) * P_I - (2 : ℝ) • P_I).PosSemidef)) := by
  refine ⟨fun H A P_I hH hP => hilbert_virial_and_exclusion H A P_I hH hP,
    fun H A hH hA => isHermitian_I_smul_matComm hH hA,
    fun H A hH E ψ hEig => matrix_virial_identity hH E ψ hEig,
    fun H A P_I hH hP α hα hM E ψ hEig hProj =>
      matrix_mourre_exclusion hH hP hα hM E ψ hEig hProj,
    ⟨?_, matrix_mourre_local_witness⟩⟩
  intro hNonempty H A α hH hα hGlobal
  obtain ⟨i₀⟩ := hNonempty
  have hM : ((1 : Matrix d d ℂ) * (Complex.I • matComm H A) * (1 : Matrix d d ℂ) -
      α • (1 : Matrix d d ℂ)).PosSemidef := by
    simpa using hGlobal
  let ψ : d → ℂ := (hH.eigenvectorBasis i₀).ofLp
  have hEig : H *ᵥ ψ = ((hH.eigenvalues i₀ : ℝ) : ℂ) • ψ :=
    hH.mulVec_eigenvectorBasis i₀
  have hZero : ψ = 0 :=
    matrix_mourre_exclusion hH Matrix.isHermitian_one hα hM _ ψ hEig (Matrix.one_mulVec ψ)
  have hUnit : ‖hH.eigenvectorBasis i₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
  have hEq0 : hH.eigenvectorBasis i₀ = 0 :=
    WithLp.ofLp_injective 2 (by simpa [ψ] using hZero)
  rw [hEq0, norm_zero] at hUnit
  norm_num at hUnit

end SpectralMourreDispersiveAndKnabeGapTransfer
end Work
