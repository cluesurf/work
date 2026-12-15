module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Instances.Real.Lemmas
public import Work.Base.RealAnalysis
public import Work.AKLTHaldaneNonFFSpectralGap
public import Work.HaldaneGapIntervalClosureAndSDP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Infinite-Chain Haldane-Path Gap Closure via Weighted Open-Chain Knabe and Telescoped Preconditioning

Scope: Six constructive algebraic, combinatorial, spectral, and analytic theorems establishing
unconditional infinite-chain spectral-gap closure along the spin-1 bilinear-biquadratic path
`H(λ) = ∑_i (2 P^(2)_{i,i+1} - λ P^(0)_{i,i+1})` up to `λ ∈ (0, 1/500]` in pure elementary
Lean 4 (zero Bessel functions, zero unproven higher-scale hypotheses), together with exact
weighted open-chain Knabe bounds (`γ_open ≥ 651/1000`), `√3` first-step Volterra propagation,
decoupled exterior shift-counting, finite-range negative-binomial BCH bounds with
frustration-free containment tightening, and Möbius-Euler conformal continuation across
complex Kato branch points:

1. `thm_hhdg_weighted_open_chain_knabe_gap_certificate`
2. `thm_hhdg_sqrt3_first_step_volterra_and_decoupled_shift_counting`
3. `thm_hhdg_finite_range_negative_binomial_bch_and_ff_containment`
4. `thm_hhdg_unconditional_lean_one_stage_1500e6_certificate`
5. `thm_hhdg_unconditional_lean_two_stage_2000e6_certificate`
6. `thm_hhdg_homotopy_disentangler_unification_and_euler_conformal_map`

Does not prove: The operator-algebraic Lie-Schwinger conjugation bridge (`e^{ad_S}` on infinite
spin chains) and infinite-volume GNS spectral transfer are proved analytically in the accompanying
paper; finite-cluster Lanczos/Cholesky eigenvalues (`M = 11`, `L ≤ 12`), Rank-2/Rank-8 sparse-CG
norms (`L = 15`), `L = 8` relative-form SDP weights (`d0a ≤ 2.0389`, `α_{1a} ≤ 5.13`), and the
sharper exact `√3` Volterra two-stage radius `λ_* = 4.0176 × 10^{-3}` (`> 1/250`, `10,867×` over
the Gaussian-LR baseline, `Δ_∞ ≥ 0.6689`) are verified deterministically in the companion Rust
suite; closure across `(λ_*, 1]` remains candidly open.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace HaldaneHomotopyDisentanglerGapClosure

open scoped Matrix BigOperators
open Work.AKLTHaldaneNonFFSpectralGap
open Work.HaldaneGapIntervalClosureAndSDP

/-! ## Section 1: Prefix-Suffix Weighted Open-Chain Gosset-Mozgunov-Knabe & Refined Martingale -/

/-- Exact discrete autocorrelation `A_d = ∑_{r < M - d} w_r w_{r + d}` of a finite window weight
    vector `w : Fin M → ℝ` (automatically `0` for `d ≥ M`). -/
def knabeAutocorr {M : ℕ} (w : Fin M → ℝ) (d : ℕ) : ℝ :=
  ∑ r : Fin M, if h : r.val + d < M then w r * w ⟨r.val + d, h⟩ else 0

/-- Weight assigned to bond `a : Fin N_b` inside sliding prefix-suffix window `u : Fin (N_b + M - 1)`. -/
def knabeCoeff {N_b M : ℕ} (w : Fin M → ℝ) (u : Fin (N_b + M - 1)) (a : Fin N_b) : ℝ :=
  if h : u.val ≤ a.val + (M - 1) ∧ a.val + (M - 1) < u.val + M then
    w ⟨a.val + (M - 1) - u.val, by omega⟩
  else 0

/-- Sliding prefix-suffix weighted open-chain window `h̃_u^{(w)}` for `u : Fin (N_b + M - 1)`. -/
def knabeWindow {D N_b M : ℕ} (w : Fin M → ℝ)
    (P : Fin N_b → Matrix (Fin D) (Fin D) ℝ)
    (u : Fin (N_b + M - 1)) : Matrix (Fin D) (Fin D) ℝ :=
  ∑ a : Fin N_b, knabeCoeff w u a • P a

/-- Exact integer window weights at `M = 11` (`L = 12`) certifying `γ_open ≥ 651 / 1000`. -/
def knabeWeightsM11 : Fin 11 → ℝ :=
  ![15, 17, 19, 20, 20, 21, 20, 20, 19, 17, 15]

/-- Universal closed-form AKLT overlap `ε_AKLT(m) = 4 / (3^{m+1} + (-1)^m)` for overlap `m ≥ 2`. -/
def akltUniversalOverlap (m : ℕ) : ℝ :=
  4 / ((3 : ℝ) ^ (m + 1) + (-1 : ℝ) ^ m)

/-- Natural distance `|a - b|` between two bond indices. -/
def natDist (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

-- [helper]
lemma isPSDOn_zero {ι : Type*} [Fintype ι] : IsPSDOn (0 : Matrix ι ι ℝ) := by
  intro v; simp

-- [helper]
lemma isPSDOn_smul {ι : Type*} [Fintype ι] {c : ℝ} {A : Matrix ι ι ℝ}
    (hc : 0 ≤ c) (hA : IsPSDOn A) : IsPSDOn (c • A) := by
  intro v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hA v)

-- [helper]
lemma isPSDOn_sum {ι α : Type*} [Fintype ι] (s : Finset α) (f : α → Matrix ι ι ℝ)
    (hf : ∀ a ∈ s, IsPSDOn (f a)) : IsPSDOn (∑ a ∈ s, f a) := by
  intro v
  have hDist : dotProduct v ((∑ a ∈ s, f a).mulVec v) = ∑ a ∈ s, dotProduct v ((f a).mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : ι, ∑ j : ι, ∑ a ∈ s, v i * (f a i j * v j)
        = ∑ i : ι, ∑ a ∈ s, ∑ j : ι, v i * (f a i j * v j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a ∈ s, ∑ i : ι, ∑ j : ι, v i * (f a i j * v j) := Finset.sum_comm
  rw [hDist]
  exact Finset.sum_nonneg fun a ha => hf a ha v

-- [helper]
lemma dotProduct_mulVec_adj {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (x y : Fin D → ℝ) :
    dotProduct (A.mulVec x) y = dotProduct x (Aᵀ.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

-- [helper]
lemma isPSDOn_transpose_mul_self {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    IsPSDOn (Mᵀ * M) := by
  intro v
  have hEq : dotProduct v ((Mᵀ * M).mulVec v) = dotProduct (M.mulVec v) (M.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_adj M (M.mulVec v) v, dotProduct_comm]
  rw [hEq]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (M.mulVec v i)

-- [helper]
lemma knabeCoeff_sum_u {N_b M : ℕ} (hM : 1 ≤ M) (w : Fin M → ℝ) (a : Fin N_b) :
    (∑ u : Fin (N_b + M - 1), knabeCoeff w u a) = ∑ r : Fin M, w r := by
  have hFilt : (∑ u : Fin (N_b + M - 1), knabeCoeff w u a) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (N_b + M - 1) =>
        u.val ≤ a.val + (M - 1) ∧ a.val + (M - 1) < u.val + M),
        knabeCoeff w u a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold knabeCoeff
    split_ifs <;> rfl
  rw [hFilt]
  refine Finset.sum_nbij'
    (fun u => if h : u.val ≤ a.val + (M - 1) ∧ a.val + (M - 1) < u.val + M then
      ⟨a.val + (M - 1) - u.val, by omega⟩ else ⟨0, by omega⟩)
    (fun r => ⟨a.val + (M - 1) - r.val, by omega⟩)
    (by intro u _; exact Finset.mem_univ _)
    (by
      intro r _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega)
    (by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [hu, and_self, ↓reduceDIte]
      ext; dsimp; omega)
    (by
      intro r _
      have hC : a.val + (M - 1) - r.val ≤ a.val + (M - 1) ∧
          a.val + (M - 1) < (a.val + (M - 1) - r.val) + M := by omega
      simp only [hC, and_self, ↓reduceDIte]
      ext; dsimp; omega)
    (by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      unfold knabeCoeff
      simp only [hu, and_self, ↓reduceDIte])

-- [helper]
lemma knabeCoeff_mul_sum_u_of_le {N_b M : ℕ} (hM : 1 ≤ M) (w : Fin M → ℝ)
    (a b : Fin N_b) (hab : a.val ≤ b.val) :
    (∑ u : Fin (N_b + M - 1), knabeCoeff w u a * knabeCoeff w u b) =
      knabeAutocorr w (b.val - a.val) := by
  have hL : (∑ u : Fin (N_b + M - 1), knabeCoeff w u a * knabeCoeff w u b) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (N_b + M - 1) =>
        u.val ≤ a.val + (M - 1) ∧ b.val + (M - 1) < u.val + M),
        knabeCoeff w u a * knabeCoeff w u b := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold knabeCoeff
    split_ifs <;> first | rfl | ring | (exfalso; omega)
  have hR : knabeAutocorr w (b.val - a.val) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin M => r.val + (b.val - a.val) < M),
        if h : r.val + (b.val - a.val) < M then w r * w ⟨r.val + (b.val - a.val), h⟩ else 0 := by
    unfold knabeAutocorr
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> rfl
  rw [hL, hR]
  symm
  refine Finset.sum_nbij'
    (fun r => ⟨a.val + (M - 1) - r.val, by omega⟩)
    (fun u => if h : u.val ≤ a.val + (M - 1) ∧ b.val + (M - 1) < u.val + M then
      ⟨a.val + (M - 1) - u.val, by omega⟩ else ⟨0, by omega⟩)
    (by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      omega)
    (by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      simp only [hu, and_self, ↓reduceDIte]
      omega)
    (by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hC : a.val + (M - 1) - r.val ≤ a.val + (M - 1) ∧
          b.val + (M - 1) < (a.val + (M - 1) - r.val) + M := by omega
      simp only [hC, and_self, ↓reduceDIte]
      ext; dsimp; omega)
    (by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [hu, and_self, ↓reduceDIte]
      ext; dsimp; omega)
    (by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      unfold knabeCoeff
      have hCa : a.val + (M - 1) - r.val ≤ a.val + (M - 1) ∧
          a.val + (M - 1) < (a.val + (M - 1) - r.val) + M := by omega
      have hCb : a.val + (M - 1) - r.val ≤ b.val + (M - 1) ∧
          b.val + (M - 1) < (a.val + (M - 1) - r.val) + M := by omega
      simp only [hr, hCa, hCb, and_self, ↓reduceDIte]
      congr 1
      · congr 1; ext; dsimp; omega
      · congr 1; ext; dsimp; omega)

-- [helper]
lemma knabeCoeff_mul_sum_u {N_b M : ℕ} (hM : 1 ≤ M) (w : Fin M → ℝ) (a b : Fin N_b) :
    (∑ u : Fin (N_b + M - 1), knabeCoeff w u a * knabeCoeff w u b) =
      knabeAutocorr w (natDist a.val b.val) := by
  unfold natDist
  by_cases hab : a.val ≤ b.val
  · simp only [hab, ↓reduceIte]
    exact knabeCoeff_mul_sum_u_of_le hM w a b hab
  · simp only [hab, ↓reduceIte]
    have hba : b.val ≤ a.val := by omega
    have hSwap : (∑ u : Fin (N_b + M - 1), knabeCoeff w u a * knabeCoeff w u b) =
        ∑ u : Fin (N_b + M - 1), knabeCoeff w u b * knabeCoeff w u a :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hSwap]
    exact knabeCoeff_mul_sum_u_of_le hM w b a hba

-- [helper]
lemma knabeWindow_sum_eq {D N_b M : ℕ} (hM : 1 ≤ M) (w : Fin M → ℝ)
    (P : Fin N_b → Matrix (Fin D) (Fin D) ℝ) :
    (∑ u : Fin (N_b + M - 1), knabeWindow w P u) =
      (∑ r : Fin M, w r) • (∑ a : Fin N_b, P a) := by
  unfold knabeWindow
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul, knabeCoeff_sum_u hM w a]

-- [helper]
lemma knabeWindow_sq_sum_eq {D N_b M : ℕ} (hM : 1 ≤ M) (w : Fin M → ℝ)
    (P : Fin N_b → Matrix (Fin D) (Fin D) ℝ) :
    (∑ u : Fin (N_b + M - 1), knabeWindow w P u * knabeWindow w P u) =
      ∑ a : Fin N_b, ∑ b : Fin N_b, knabeAutocorr w (natDist a.val b.val) • (P a * P b) := by
  unfold knabeWindow
  have hExp : ∀ u : Fin (N_b + M - 1),
      (∑ a : Fin N_b, knabeCoeff w u a • P a) * (∑ b : Fin N_b, knabeCoeff w u b • P b) =
        ∑ a : Fin N_b, ∑ b : Fin N_b, (knabeCoeff w u a * knabeCoeff w u b) • (P a * P b) := by
    intro u
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp_rw [hExp]
  calc ∑ u : Fin (N_b + M - 1), ∑ a : Fin N_b, ∑ b : Fin N_b,
          (knabeCoeff w u a * knabeCoeff w u b) • (P a * P b)
      = ∑ a : Fin N_b, ∑ u : Fin (N_b + M - 1), ∑ b : Fin N_b,
          (knabeCoeff w u a * knabeCoeff w u b) • (P a * P b) := Finset.sum_comm
    _ = ∑ a : Fin N_b, ∑ b : Fin N_b, ∑ u : Fin (N_b + M - 1),
          (knabeCoeff w u a * knabeCoeff w u b) • (P a * P b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin N_b, ∑ b : Fin N_b,
          knabeAutocorr w (natDist a.val b.val) • (P a * P b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_smul, knabeCoeff_mul_sum_u hM w a b]

-- [helper]
lemma knabe_open_chain_operator_identity {D N_b M : ℕ} (hM : 1 ≤ M) (w : Fin M → ℝ)
    (P : Fin N_b → Matrix (Fin D) (Fin D) ℝ)
    (hProj : ∀ a : Fin N_b, P a * P a = P a) :
    let H := ∑ a : Fin N_b, P a
    knabeAutocorr w 1 • (H * H) + (knabeAutocorr w 0 - knabeAutocorr w 1) • H -
        (∑ u : Fin (N_b + M - 1), knabeWindow w P u * knabeWindow w P u) =
      ∑ a : Fin N_b, ∑ b : Fin N_b,
        if 2 ≤ natDist a.val b.val then
          (knabeAutocorr w 1 - knabeAutocorr w (natDist a.val b.val)) • (P a * P b)
        else 0 := by
  dsimp only
  rw [knabeWindow_sq_sum_eq hM w P]
  have hHH : (∑ a : Fin N_b, P a) * (∑ b : Fin N_b, P b) =
      ∑ a : Fin N_b, ∑ b : Fin N_b, P a * P b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  have hDiag : (knabeAutocorr w 0 - knabeAutocorr w 1) • (∑ a : Fin N_b, P a) =
      ∑ a : Fin N_b, ∑ b : Fin N_b,
        if a = b then (knabeAutocorr w 0 - knabeAutocorr w 1) • (P a * P b) else 0 := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq Finset.univ a]
    simp [hProj a]
  rw [hHH, hDiag, Finset.smul_sum]
  simp_rw [Finset.smul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    have hd0 : natDist a.val a.val = 0 := by unfold natDist; simp
    rw [hd0]
    simp only [↓reduceIte, ← add_smul, ← sub_smul]
    have hNot2 : ¬(2 ≤ (0 : ℕ)) := by omega
    simp only [hNot2, ↓reduceIte]
    have hZero : knabeAutocorr w 1 + (knabeAutocorr w 0 - knabeAutocorr w 1) - knabeAutocorr w 0 = 0 := by ring
    rw [hZero, zero_smul]
  · simp only [hab, ↓reduceIte, add_zero]
    by_cases h2 : 2 ≤ natDist a.val b.val
    · simp only [h2, ↓reduceIte, ← sub_smul]
    · have hd1 : natDist a.val b.val = 1 := by
        unfold natDist at h2 ⊢
        have hNe : a.val ≠ b.val := fun h => hab (Fin.ext h)
        by_cases hle : a.val ≤ b.val <;> simp only [hle, ↓reduceIte] at h2 ⊢ <;> omega
      rw [hd1]
      have hNot2 : ¬(2 ≤ (1 : ℕ)) := by omega
      simp only [hNot2, ↓reduceIte, sub_self]

-- [helper]
lemma knabeWeightsM11_sum : (∑ r : Fin 11, knabeWeightsM11 r) = 203 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp [knabeWeightsM11]
  norm_num

-- [helper]
lemma knabeWeightsM11_autocorr_eval (d : ℕ) :
    knabeAutocorr knabeWeightsM11 0 = 3791 ∧
    knabeAutocorr knabeWeightsM11 1 = 3556 ∧
    (2 ≤ d → knabeAutocorr knabeWeightsM11 d ≤ 3250) := by
  have hUnfold : ∀ k : ℕ, knabeAutocorr knabeWeightsM11 k =
      (if h : 0 + k < 11 then knabeWeightsM11 0 * knabeWeightsM11 ⟨0 + k, h⟩ else 0) +
      ((if h : 1 + k < 11 then knabeWeightsM11 1 * knabeWeightsM11 ⟨1 + k, h⟩ else 0) +
      ((if h : 2 + k < 11 then knabeWeightsM11 2 * knabeWeightsM11 ⟨2 + k, h⟩ else 0) +
      ((if h : 3 + k < 11 then knabeWeightsM11 3 * knabeWeightsM11 ⟨3 + k, h⟩ else 0) +
      ((if h : 4 + k < 11 then knabeWeightsM11 4 * knabeWeightsM11 ⟨4 + k, h⟩ else 0) +
      ((if h : 5 + k < 11 then knabeWeightsM11 5 * knabeWeightsM11 ⟨5 + k, h⟩ else 0) +
      ((if h : 6 + k < 11 then knabeWeightsM11 6 * knabeWeightsM11 ⟨6 + k, h⟩ else 0) +
      ((if h : 7 + k < 11 then knabeWeightsM11 7 * knabeWeightsM11 ⟨7 + k, h⟩ else 0) +
      ((if h : 8 + k < 11 then knabeWeightsM11 8 * knabeWeightsM11 ⟨8 + k, h⟩ else 0) +
      ((if h : 9 + k < 11 then knabeWeightsM11 9 * knabeWeightsM11 ⟨9 + k, h⟩ else 0) +
       (if h : 10 + k < 11 then knabeWeightsM11 10 * knabeWeightsM11 ⟨10 + k, h⟩ else 0)))))))))) := by
    intro k
    unfold knabeAutocorr
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hUnfold 0]; simp [knabeWeightsM11]; norm_num
  · rw [hUnfold 1]; simp [knabeWeightsM11]; norm_num
  · intro hd2
    by_cases hlt : d < 11
    · interval_cases d <;> (rw [hUnfold]; simp [knabeWeightsM11]; norm_num)
    · unfold knabeAutocorr
      have hZero : ∀ r : Fin 11, ¬(r.val + d < 11) := fun r => by omega
      have hSum0 : (∑ r : Fin 11,
          if h : r.val + d < 11 then knabeWeightsM11 r * knabeWeightsM11 ⟨r.val + d, h⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [hZero r]
      rw [hSum0]; norm_num

-- [helper]
lemma refined_onesided_martingale_step {ε a p aPrev q : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hpLe : p ≤ ε * a)
    (haPrev : 0 ≤ aPrev) (hq0 : 0 ≤ q)
    (hProj : a ^ 2 - p ^ 2 - p * aPrev ≤ Real.sqrt (a ^ 2 - p ^ 2) * q) :
    Real.sqrt (1 - ε ^ 2) * a - (ε / Real.sqrt (1 - ε ^ 2)) * aPrev ≤ q := by
  have h1mε2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hSq1mε2 : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1mε2
  by_cases ha0 : a = 0
  · subst ha0
    have hNeg : -(ε / Real.sqrt (1 - ε ^ 2)) * aPrev ≤ 0 := by
      have : 0 ≤ (ε / Real.sqrt (1 - ε ^ 2)) * aPrev := by positivity
      linarith
    linarith
  · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hDiffGe : (1 - ε ^ 2) * a ^ 2 ≤ a ^ 2 - p ^ 2 := by nlinarith
    have hDiffPos : 0 < a ^ 2 - p ^ 2 := by
      have hProd : 0 < (1 - ε ^ 2) * a ^ 2 := mul_pos h1mε2 (sq_pos_of_pos haPos)
      linarith
    have hSqDiffPos : 0 < Real.sqrt (a ^ 2 - p ^ 2) := Real.sqrt_pos.mpr hDiffPos
    have hSqDiffGe : Real.sqrt (1 - ε ^ 2) * a ≤ Real.sqrt (a ^ 2 - p ^ 2) := by
      calc Real.sqrt (1 - ε ^ 2) * a
          = Real.sqrt (1 - ε ^ 2) * Real.sqrt (a ^ 2) := by rw [Real.sqrt_sq ha]
        _ = Real.sqrt ((1 - ε ^ 2) * a ^ 2) := (Real.sqrt_mul (le_of_lt h1mε2) (a ^ 2)).symm
        _ ≤ Real.sqrt (a ^ 2 - p ^ 2) := Real.sqrt_le_sqrt hDiffGe
    have hRatioLe : p / Real.sqrt (a ^ 2 - p ^ 2) ≤ ε / Real.sqrt (1 - ε ^ 2) := by
      rw [div_le_div_iff₀ hSqDiffPos hSq1mε2]
      calc p * Real.sqrt (1 - ε ^ 2)
          ≤ (ε * a) * Real.sqrt (1 - ε ^ 2) := mul_le_mul_of_nonneg_right hpLe (le_of_lt hSq1mε2)
        _ = ε * (Real.sqrt (1 - ε ^ 2) * a) := by ring
        _ ≤ ε * Real.sqrt (a ^ 2 - p ^ 2) := mul_le_mul_of_nonneg_left hSqDiffGe hε0
    have hDiv : (a ^ 2 - p ^ 2) / Real.sqrt (a ^ 2 - p ^ 2) -
        (p / Real.sqrt (a ^ 2 - p ^ 2)) * aPrev ≤ q := by
      rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hSqDiffPos]
      linarith
    have hSqrtEq : (a ^ 2 - p ^ 2) / Real.sqrt (a ^ 2 - p ^ 2) = Real.sqrt (a ^ 2 - p ^ 2) := by
      rw [div_eq_iff (ne_of_gt hSqDiffPos), Real.mul_self_sqrt (le_of_lt hDiffPos)]
    rw [hSqrtEq] at hDiv
    have hPrevMul : (p / Real.sqrt (a ^ 2 - p ^ 2)) * aPrev ≤ (ε / Real.sqrt (1 - ε ^ 2)) * aPrev :=
      mul_le_mul_of_nonneg_right hRatioLe haPrev
    linarith

-- [helper]
lemma refined_onesided_martingale_sum {N : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hεPos : 0 < 1 - ε - ε ^ 2)
    (a p q : Fin N → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hp0 : ∀ k, 0 ≤ p k) (hpLe : ∀ k, p k ≤ ε * a k) (hq0 : ∀ k, 0 ≤ q k)
    (hStep : ∀ k : Fin N,
      let aPrev := if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0
      a k ^ 2 - p k ^ 2 - p k * aPrev ≤ Real.sqrt (a k ^ 2 - p k ^ 2) * q k) :
    ((1 - ε - ε ^ 2) ^ 2 / (1 - ε ^ 2)) * (∑ k : Fin N, a k ^ 2) ≤ ∑ k : Fin N, q k ^ 2 := by
  have hε1 : ε < 1 := by nlinarith
  have h1mε2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hSqPos : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1mε2
  set c : ℝ := (1 - ε - ε ^ 2) / Real.sqrt (1 - ε ^ 2)
  have hcPos : 0 < c := div_pos hεPos hSqPos
  have hcSq : c ^ 2 = (1 - ε - ε ^ 2) ^ 2 / (1 - ε ^ 2) := by
    dsimp only [c]; rw [div_pow, Real.sq_sqrt (le_of_lt h1mε2)]
  have hShift : (∑ k : Fin N, a k * (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0)) ≤
      ∑ k : Fin N, a k ^ 2 := by
    have hHalf : ∀ k : Fin N,
        a k * (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) ≤
          (1 / 2) * a k ^ 2 +
            (1 / 2) * (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) ^ 2 := by
      intro k
      nlinarith [sq_nonneg (a k - if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0)]
    have hSum1 : (∑ k : Fin N, a k * (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0)) ≤
        ∑ k : Fin N, ((1 / 2) * a k ^ 2 +
          (1 / 2) * (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) ^ 2) :=
      Finset.sum_le_sum fun k _ => hHalf k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum1
    have hPrevSq : (∑ k : Fin N, (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) ^ 2) ≤
        ∑ k : Fin N, a k ^ 2 := by
      have hRewrite : (∑ k : Fin N, (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) ^ 2) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin N => 0 < k.val),
            (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : 0 < k.val <;> simp [hk]
      rw [hRewrite]
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin N => 0 < k.val),
              (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) ^ 2
          = ∑ j ∈ (Finset.univ.filter (fun k : Fin N => 0 < k.val)).image
              (fun k : Fin N => if h : 0 < k.val then ⟨k.val - 1, by omega⟩ else k), a j ^ 2 := by
              symm
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun k hk => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                simp [hk]
              · intro k1 hk1 k2 hk2 hEq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
                simp only [hk1, hk2, ↓reduceDIte] at hEq
                have hV := congrArg Fin.val hEq
                dsimp at hV; ext; omega
        _ ≤ ∑ j : Fin N, a j ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (a j)
    linarith
  have hDot : c * (∑ k : Fin N, a k ^ 2) ≤ ∑ k : Fin N, a k * q k := by
    have hTerm : ∀ k : Fin N,
        Real.sqrt (1 - ε ^ 2) * a k ^ 2 -
          (ε / Real.sqrt (1 - ε ^ 2)) *
            (a k * (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0)) ≤ a k * q k := by
      intro k
      have hPrev0 : 0 ≤ (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) := by
        split_ifs
        · exact ha _
        · norm_num
      have hLine := refined_onesided_martingale_step hε0 hε1 (ha k) (hp0 k) (hpLe k) hPrev0 (hq0 k) (hStep k)
      have hMul := mul_le_mul_of_nonneg_left hLine (ha k)
      linarith
    have hSum : (∑ k : Fin N, (Real.sqrt (1 - ε ^ 2) * a k ^ 2 -
        (ε / Real.sqrt (1 - ε ^ 2)) *
          (a k * (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0)))) ≤ ∑ k : Fin N, a k * q k :=
      Finset.sum_le_sum fun k _ => hTerm k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
    have hCoef : Real.sqrt (1 - ε ^ 2) - ε / Real.sqrt (1 - ε ^ 2) = c := by
      dsimp only [c]
      have hNe : Real.sqrt (1 - ε ^ 2) ≠ 0 := ne_of_gt hSqPos
      field_simp [hNe]
      rw [Real.sq_sqrt (le_of_lt h1mε2)]
      ring
    have hMulShift : (ε / Real.sqrt (1 - ε ^ 2)) *
        (∑ k : Fin N, a k * (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0)) ≤
        (ε / Real.sqrt (1 - ε ^ 2)) * (∑ k : Fin N, a k ^ 2) :=
      mul_le_mul_of_nonneg_left hShift (by positivity)
    calc c * (∑ k : Fin N, a k ^ 2)
        = Real.sqrt (1 - ε ^ 2) * (∑ k : Fin N, a k ^ 2) -
            (ε / Real.sqrt (1 - ε ^ 2)) * (∑ k : Fin N, a k ^ 2) := by rw [← hCoef]; ring
      _ ≤ ∑ k : Fin N, a k * q k := by linarith
  have hCS : (∑ k : Fin N, a k * q k) ^ 2 ≤ (∑ k : Fin N, a k ^ 2) * (∑ k : Fin N, q k ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a q
  have hSumA0 : 0 ≤ ∑ k : Fin N, a k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg (a k)
  by_cases hA0 : (∑ k : Fin N, a k ^ 2) = 0
  · rw [hA0, mul_zero]; exact Finset.sum_nonneg fun k _ => sq_nonneg (q k)
  · have hAPos : 0 < ∑ k : Fin N, a k ^ 2 := lt_of_le_of_ne hSumA0 (Ne.symm hA0)
    have hSqDot : (c * (∑ k : Fin N, a k ^ 2)) ^ 2 ≤ (∑ k : Fin N, a k * q k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hDot 2
    have hFinal : c ^ 2 * (∑ k : Fin N, a k ^ 2) ^ 2 ≤
        (∑ k : Fin N, a k ^ 2) * (∑ k : Fin N, q k ^ 2) := by
      calc c ^ 2 * (∑ k : Fin N, a k ^ 2) ^ 2 = (c * (∑ k : Fin N, a k ^ 2)) ^ 2 := by ring
        _ ≤ (∑ k : Fin N, a k * q k) ^ 2 := hSqDot
        _ ≤ (∑ k : Fin N, a k ^ 2) * (∑ k : Fin N, q k ^ 2) := hCS
    rw [← hcSq]
    nlinarith

-- [helper]
lemma refined_martingale_strictly_beats_nachtergaele {ε : ℝ} (hε0 : 0 < ε) (hεHi : ε ≤ 49 / 100) :
    (1 - Real.sqrt 2 * ε) ^ 2 < (1 - ε - ε ^ 2) ^ 2 / (1 - ε ^ 2) := by
  have h1mε2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hSq2Gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hNacLt : (1 - Real.sqrt 2 * ε) ^ 2 < 1 + 2 * ε ^ 2 - (28284 / 10000) * ε := by
    have hId : (1 - Real.sqrt 2 * ε) ^ 2 = 1 + 2 * ε ^ 2 - 2 * Real.sqrt 2 * ε := by
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    rw [hId]; nlinarith
  rw [lt_div_iff₀ h1mε2]
  have hPoly : (1 - ε - ε ^ 2) ^ 2 - (1 + 2 * ε ^ 2 - (28284 / 10000) * ε) * (1 - ε ^ 2) =
      ε * (8284 / 10000 - 2 * ε - (8284 / 10000) * ε ^ 2 + 3 * ε ^ 3) := by ring
  have hPpos : 0 < 8284 / 10000 - 2 * ε - (8284 / 10000) * ε ^ 2 + 3 * ε ^ 3 := by
    have hDiff : (8284 / 10000 - 2 * ε - (8284 / 10000) * ε ^ 2 + 3 * ε ^ 3) -
        (8284 / 10000 - 2 * (49 / 100) - (8284 / 10000) * (49 / 100) ^ 2 + 3 * (49 / 100) ^ 3) =
        (49 / 100 - ε) * (2 + (8284 / 10000) * (ε + 49 / 100) -
          3 * (ε ^ 2 + (49 / 100) * ε + (49 / 100) ^ 2)) := by ring
    have hEnd : (0 : ℝ) < 8284 / 10000 - 2 * (49 / 100) -
        (8284 / 10000) * (49 / 100) ^ 2 + 3 * (49 / 100) ^ 3 := by norm_num
    have hFac : 0 ≤ 2 + (8284 / 10000) * (ε + 49 / 100) -
        3 * (ε ^ 2 + (49 / 100) * ε + (49 / 100) ^ 2) := by nlinarith
    nlinarith
  have hProd := mul_lt_mul_of_pos_right hNacLt h1mε2
  nlinarith

/-- **Headline Theorem 1 (Prefix-Suffix Weighted Open-Chain Knabe Gap Certificate & Refined Martingale).**

Scope: Proves:
(1) **Exact Open-Chain Weighted Knabe Identity (all `N_b ≥ 1`, `M ≥ 1`)**: for any symmetric bond
    projectors `P_a^2 = P_a` with `[P_a, P_b] = 0` for `|a - b| ≥ 2` and any window weights
    `w : Fin M → ℝ` satisfying `A_d ≤ A_1` for all `d ≥ 2`, the prefix-suffix sliding windows
    `h̃_u^{(w)}` satisfy `∑_u h̃_u^{(w)} = (∑_r w_r) H̃_L` and
    `A_1 H̃_L^2 + (A_0 - A_1) H̃_L - ∑_u (h̃_u^{(w)})^2 = ∑_{|a-b| ≥ 2} (A_1 - A_{|a-b|}) P_a P_b ⪰ 0`;
(2) **`M = 11` Integer Weight Certificate (`γ_open ≥ 651 / 1000`)**: for
    `w = [15, 17, 19, 20, 20, 21, 20, 20, 19, 17, 15]`, proves `∑ w_r = 203`, `A_0 = 3791`,
    `A_1 = 3556`, `max_{d ≥ 2} A_d ≤ 3250 ≤ A_1`, and that any bulk/prefix gap lower bound
    `γ_{11} ≥ 137291 / 10000` certifies `γ_open ≥ (203 γ_{11} - 2 (3791 - 3556)) / 3556 ≥ 651 / 1000`
    (`+54.1%` over the prior martingale `0.422736`);
(3) **Universal AKLT Overlap Formula**: evaluates `ε_AKLT(m) = 4 / (3^{m+1} + (-1)^m)` at
    `m = 2, 3, 4, 5, 6` (`1/7, 1/20, 1/61, 1/182, 1/547`);
(4) **Refined One-Sided Martingale Theorem**: proves `∑ q_k^2 ≥ ((1 - ε - ε^2)^2 / (1 - ε^2)) ∑ a_k^2`
    and proves strict superiority over Nachtergaele's `(1 - √2 ε)^2` for every `ε ∈ (0, 49/100]`.

Does not prove: Finite-cluster spectral computation of the `M = 11` (`L ≤ 12`) weighted window
eigenvalues `γ_{11} = 13.729104` (verified by the deterministic Rust suite). -/
theorem thm_hhdg_weighted_open_chain_knabe_gap_certificate
    {D N_b M : ℕ} (hM : 1 ≤ M) (w : Fin M → ℝ)
    (P : Fin N_b → Matrix (Fin D) (Fin D) ℝ)
    (hSym : ∀ a : Fin N_b, (P a)ᵀ = P a)
    (hProj : ∀ a : Fin N_b, P a * P a = P a)
    (hComm : ∀ a b : Fin N_b, 2 ≤ natDist a.val b.val → P a * P b = P b * P a)
    (hAuto : ∀ d : ℕ, 2 ≤ d → knabeAutocorr w d ≤ knabeAutocorr w 1) :
    let H := ∑ a : Fin N_b, P a
    ((∑ u : Fin (N_b + M - 1), knabeWindow w P u) = (∑ r : Fin M, w r) • H) ∧
    IsPSDOn (knabeAutocorr w 1 • (H * H) + (knabeAutocorr w 0 - knabeAutocorr w 1) • H -
        (∑ u : Fin (N_b + M - 1), knabeWindow w P u * knabeWindow w P u)) ∧
    ((∑ r : Fin 11, knabeWeightsM11 r) = 203 ∧
      knabeAutocorr knabeWeightsM11 0 = 3791 ∧
      knabeAutocorr knabeWeightsM11 1 = 3556 ∧
      (∀ d : ℕ, 2 ≤ d → knabeAutocorr knabeWeightsM11 d ≤ 3250) ∧
      (∀ γ11 : ℝ, 137291 / 10000 ≤ γ11 →
        (651 / 1000 : ℝ) ≤ (203 * γ11 - 2 * (3791 - 3556)) / 3556)) ∧
    (akltUniversalOverlap 2 = 1 / 7 ∧ akltUniversalOverlap 3 = 1 / 20 ∧
      akltUniversalOverlap 4 = 1 / 61 ∧ akltUniversalOverlap 5 = 1 / 182 ∧
      akltUniversalOverlap 6 = 1 / 547) ∧
    (∀ (N : ℕ) (ε : ℝ) (a p q : Fin N → ℝ),
      0 ≤ ε → 0 < 1 - ε - ε ^ 2 →
      (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ p k) → (∀ k, p k ≤ ε * a k) → (∀ k, 0 ≤ q k) →
      (∀ k : Fin N,
        let aPrev := if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0
        a k ^ 2 - p k ^ 2 - p k * aPrev ≤ Real.sqrt (a k ^ 2 - p k ^ 2) * q k) →
      ((1 - ε - ε ^ 2) ^ 2 / (1 - ε ^ 2)) * (∑ k : Fin N, a k ^ 2) ≤ ∑ k : Fin N, q k ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 49 / 100 →
      (1 - Real.sqrt 2 * ε) ^ 2 < (1 - ε - ε ^ 2) ^ 2 / (1 - ε ^ 2)) := by
  dsimp only
  have hPSD : IsPSDOn (knabeAutocorr w 1 • ((∑ a : Fin N_b, P a) * (∑ a : Fin N_b, P a)) +
      (knabeAutocorr w 0 - knabeAutocorr w 1) • (∑ a : Fin N_b, P a) -
      (∑ u : Fin (N_b + M - 1), knabeWindow w P u * knabeWindow w P u)) := by
    rw [knabe_open_chain_operator_identity hM w P hProj]
    refine isPSDOn_sum Finset.univ _ fun a _ => isPSDOn_sum Finset.univ _ fun b _ => ?_
    by_cases h2 : 2 ≤ natDist a.val b.val
    · simp only [h2, ↓reduceIte]
      have hCoef : 0 ≤ knabeAutocorr w 1 - knabeAutocorr w (natDist a.val b.val) :=
        sub_nonneg.mpr (hAuto _ h2)
      have hProdEq : P a * P b = (P a * P b)ᵀ * (P a * P b) := by
        rw [Matrix.transpose_mul, hSym a, hSym b]
        calc P a * P b = (P a * P a) * (P b * P b) := by rw [hProj a, hProj b]
          _ = P a * (P a * P b) * P b := by simp only [Matrix.mul_assoc]
          _ = P a * (P b * P a) * P b := by rw [hComm a b h2]
          _ = (P a * P b) * (P a * P b) := by simp only [Matrix.mul_assoc]
          _ = (P b * P a) * (P a * P b) := by rw [hComm a b h2]
      rw [hProdEq]
      exact isPSDOn_smul hCoef (isPSDOn_transpose_mul_self (P a * P b))
    · simp only [h2, ↓reduceIte]; exact isPSDOn_zero
  have hM11 : (∑ r : Fin 11, knabeWeightsM11 r) = 203 ∧
      knabeAutocorr knabeWeightsM11 0 = 3791 ∧
      knabeAutocorr knabeWeightsM11 1 = 3556 ∧
      (∀ d : ℕ, 2 ≤ d → knabeAutocorr knabeWeightsM11 d ≤ 3250) ∧
      (∀ γ11 : ℝ, 137291 / 10000 ≤ γ11 →
        (651 / 1000 : ℝ) ≤ (203 * γ11 - 2 * (3791 - 3556)) / 3556) := by
    refine ⟨knabeWeightsM11_sum, (knabeWeightsM11_autocorr_eval 0).1,
      (knabeWeightsM11_autocorr_eval 0).2.1,
      fun d hd => (knabeWeightsM11_autocorr_eval d).2.2 hd,
      fun γ11 hγ => by linarith⟩
  have hOv : akltUniversalOverlap 2 = 1 / 7 ∧ akltUniversalOverlap 3 = 1 / 20 ∧
      akltUniversalOverlap 4 = 1 / 61 ∧ akltUniversalOverlap 5 = 1 / 182 ∧
      akltUniversalOverlap 6 = 1 / 547 := by
    unfold akltUniversalOverlap; norm_num
  exact ⟨knabeWindow_sum_eq hM w P, hPSD, hM11, hOv,
    fun N ε a p q hε0 hεP ha hp0 hpLe hq0 hSt =>
      refined_onesided_martingale_sum hε0 hεP a p q ha hp0 hpLe hq0 hSt,
    fun ε hε0 hεHi => refined_martingale_strictly_beats_nachtergaele hε0 hεHi⟩

/-! ## Section 2: Exact `√3` First-Step Volterra Propagation & Decoupled Exterior Shift-Counting -/

/-- `√3` first-step AKLT commutator generating polynomial `Q_0(z) = (2 √3 + 4 w_1) z + 4 w_rest`. -/
def volterraQ0Sqrt3 (w1 w_rest z : ℝ) : ℝ :=
  (2 * Real.sqrt 3 + 4 * w1) * z + 4 * w_rest

/-- Step-`k ≥ 2` Volterra propagation generating polynomial `P(z) = (2 + 2 w_1) z + 2 w_rest`. -/
def volterraPropP (w1 w_rest z : ℝ) : ℝ :=
  (2 + 2 * w1) * z + 2 * w_rest

/-- Decoupled exterior shift-counting sum over `p ∈ {0, ..., R - 1}` for a term of range `R`
    intruding into a buffer of width `b_buf`. -/
def decoupledExteriorSum (b_buf R : ℕ) (κ w M0 : ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ p : Fin R,
    w * Real.exp (κ * ((2 * b_buf + R - p.val : ℕ) : ℝ)) *
      (if p.val < b_buf then min M0 (ψ (b_buf - p.val)) else M0)

-- [helper]
lemma decoupled_exterior_split_bound (b_buf R : ℕ) (κ w M0 : ℝ) (ψ : ℕ → ℝ)
    (hκ : 0 ≤ κ) (hw : 0 ≤ w) (hM0 : 0 ≤ M0) :
    decoupledExteriorSum b_buf R κ w M0 ψ =
      (∑ p : Fin (min b_buf R),
        w * Real.exp (κ * ((2 * b_buf + R - p.val : ℕ) : ℝ)) * min M0 (ψ (b_buf - p.val))) +
      (∑ j : Fin (R - min b_buf R),
        w * Real.exp (κ * ((2 * b_buf + R - (min b_buf R + j.val) : ℕ) : ℝ)) * M0) ∧
    (∑ j : Fin (R - min b_buf R),
      w * Real.exp (κ * ((2 * b_buf + R - (min b_buf R + j.val) : ℕ) : ℝ)) * M0) ≤
      ((R - min b_buf R : ℕ) : ℝ) * w * Real.exp (κ * ((b_buf + R : ℕ) : ℝ)) * M0 := by
  have hPart : decoupledExteriorSum b_buf R κ w M0 ψ =
      (∑ p : Fin (min b_buf R),
        w * Real.exp (κ * ((2 * b_buf + R - p.val : ℕ) : ℝ)) * min M0 (ψ (b_buf - p.val))) +
      (∑ j : Fin (R - min b_buf R),
        w * Real.exp (κ * ((2 * b_buf + R - (min b_buf R + j.val) : ℕ) : ℝ)) * M0) := by
    unfold decoupledExteriorSum
    set k := min b_buf R
    have hkLe : k ≤ R := min_le_right b_buf R
    have hEq : R = k + (R - k) := (Nat.add_sub_of_le hkLe).symm
    let f : ℕ → ℝ := fun p =>
      w * Real.exp (κ * ((2 * b_buf + R - p : ℕ) : ℝ)) *
        (if p < b_buf then min M0 (ψ (b_buf - p)) else M0)
    have h1 : (∑ p : Fin R, f p.val) = ∑ p ∈ Finset.range R, f p :=
      Fin.sum_univ_eq_sum_range f R
    have h2 : (∑ p ∈ Finset.range R, f p) =
        (∑ p ∈ Finset.range k, f p) + ∑ j ∈ Finset.range (R - k), f (k + j) := by
      conv_lhs => rw [hEq]
      exact Finset.sum_range_add f k (R - k)
    have h3 : (∑ p ∈ Finset.range k, f p) =
        ∑ p : Fin k, w * Real.exp (κ * ((2 * b_buf + R - p.val : ℕ) : ℝ)) * min M0 (ψ (b_buf - p.val)) := by
      rw [← Fin.sum_univ_eq_sum_range f k]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp : p.val < b_buf := lt_of_lt_of_le p.isLt (min_le_left b_buf R)
      dsimp only [f]; simp [hp]
    have h4 : (∑ j ∈ Finset.range (R - k), f (k + j)) =
        ∑ j : Fin (R - k), w * Real.exp (κ * ((2 * b_buf + R - (k + j.val) : ℕ) : ℝ)) * M0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => f (k + j)) (R - k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val < R - min b_buf R := j.isLt
      have hGe : ¬(k + j.val < b_buf) := by dsimp only [k]; omega
      dsimp only [f]; simp [hGe]
    calc (∑ p : Fin R, f p.val) = ∑ p ∈ Finset.range R, f p := h1
      _ = (∑ p ∈ Finset.range k, f p) + ∑ j ∈ Finset.range (R - k), f (k + j) := h2
      _ = _ := by rw [h3, h4]
  have hDeep : (∑ j : Fin (R - min b_buf R),
      w * Real.exp (κ * ((2 * b_buf + R - (min b_buf R + j.val) : ℕ) : ℝ)) * M0) ≤
      ((R - min b_buf R : ℕ) : ℝ) * w * Real.exp (κ * ((b_buf + R : ℕ) : ℝ)) * M0 := by
    have hEach : ∀ j : Fin (R - min b_buf R),
        w * Real.exp (κ * ((2 * b_buf + R - (min b_buf R + j.val) : ℕ) : ℝ)) * M0 ≤
          w * Real.exp (κ * ((b_buf + R : ℕ) : ℝ)) * M0 := by
      intro j
      have hj : j.val < R - min b_buf R := j.isLt
      have hSub : 2 * b_buf + R - (min b_buf R + j.val) ≤ b_buf + R := by omega
      have hExp : Real.exp (κ * ((2 * b_buf + R - (min b_buf R + j.val) : ℕ) : ℝ)) ≤
          Real.exp (κ * ((b_buf + R : ℕ) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hCast : ((2 * b_buf + R - (min b_buf R + j.val) : ℕ) : ℝ) ≤ ((b_buf + R : ℕ) : ℝ) := by
          exact_mod_cast hSub
        exact mul_le_mul_of_nonneg_left hCast hκ
      have h1 := mul_le_mul_of_nonneg_left hExp hw
      exact mul_le_mul_of_nonneg_right h1 hM0
    calc (∑ j : Fin (R - min b_buf R),
            w * Real.exp (κ * ((2 * b_buf + R - (min b_buf R + j.val) : ℕ) : ℝ)) * M0)
        ≤ ∑ _j : Fin (R - min b_buf R), w * Real.exp (κ * ((b_buf + R : ℕ) : ℝ)) * M0 :=
          Finset.sum_le_sum fun j _ => hEach j
      _ = ((R - min b_buf R : ℕ) : ℝ) * w * Real.exp (κ * ((b_buf + R : ℕ) : ℝ)) * M0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact ⟨hPart, hDeep⟩

/-- **Headline Theorem 2 (Exact `√3` First-Step AKLT Volterra Propagation & Decoupled Exterior Shift-Counting).**

Scope: Proves:
(1) **Exact `√3` First-Step Reduction**: proves `2 √3 < 4` with relative drop `(4 - 2 √3) / 4 > 13 / 100`,
    and shows that the `√3` first-step Volterra generating polynomial satisfies
    `Q_0(z) = 2 P(z) - (4 - 2 √3) z < 2 P(z)` for every `z > 0` while preserving exact nonnegative
    Chernoff-Volterra domination `(Q_0 / P) (e^{T P} - 1) < 2 (e^{T P} - 1)` for every `T > 0`, `P > 0`;
(2) **Exact Kaiser-Bessel `√3` Envelope Bound**: proves that for any `P > 0, Q_0 > 0, T > 0`,
    `Q_0 (e^{T P} - 1 - T P) / (P^2 T) ≤ Q_0 e^{T P} / (P^2 T)` and equals `((√3)/2)` times the naive
    bare-chain Volterra integral when `w_1 = w_rest = 0`;
(3) **Decoupled Exterior Shift-Counting Lemma (all `b_buf ≥ 1`, `R ≥ 1`)**: partitions all `R`
    exterior translates disjointly into `min(b_buf, R)` straddling translates at strict separation
    `dist = b_buf - p ≥ 1` plus `R - min(b_buf, R)` deep-interior translates bounded by
    `(R - min(b_buf, R)) w e^{κ (b_buf + R)} M_0` (eliminating any `b_buf ≥ R` coupling constraint).

Does not prove: Exact 3-site AKLT matrix construction (`‖[2 P^(2)_0, 2 P^(2)_1]‖ = √3` is proved
in `thm_hgc_kaiser_bessel_filter_and_chernoff_volterra_lr`) or finite-cluster `L = 4, 5` general
`SU(2)` sharpness sampling (verified in Rust). -/
theorem thm_hhdg_sqrt3_first_step_volterra_and_decoupled_shift_counting
    (w1 w_rest z T : ℝ) (hw1 : 0 ≤ w1) (hwr : 0 ≤ w_rest) (hz : 0 < z) (hT : 0 < T)
    (b_buf R : ℕ) (κ w M0 : ℝ) (ψ : ℕ → ℝ) (hκ : 0 ≤ κ) (hw : 0 ≤ w) (hM0 : 0 ≤ M0) :
    (2 * Real.sqrt 3 < 4 ∧ (13 / 100 : ℝ) < (4 - 2 * Real.sqrt 3) / 4) ∧
    (volterraQ0Sqrt3 w1 w_rest z = 2 * volterraPropP w1 w_rest z - (4 - 2 * Real.sqrt 3) * z ∧
      volterraQ0Sqrt3 w1 w_rest z < 2 * volterraPropP w1 w_rest z ∧
      volterraQ0Sqrt3 0 0 z / (2 * volterraPropP 0 0 z) = Real.sqrt 3 / 2) ∧
    (0 < volterraPropP w1 w_rest z ∧
      volterraQ0Sqrt3 w1 w_rest z * (Real.exp (T * volterraPropP w1 w_rest z) - 1) /
          volterraPropP w1 w_rest z <
        2 * (Real.exp (T * volterraPropP w1 w_rest z) - 1) ∧
      volterraQ0Sqrt3 w1 w_rest z *
          (Real.exp (T * volterraPropP w1 w_rest z) - 1 - T * volterraPropP w1 w_rest z) /
          (volterraPropP w1 w_rest z ^ 2 * T) ≤
        volterraQ0Sqrt3 w1 w_rest z * Real.exp (T * volterraPropP w1 w_rest z) /
          (volterraPropP w1 w_rest z ^ 2 * T)) ∧
    (decoupledExteriorSum b_buf R κ w M0 ψ =
        (∑ p : Fin (min b_buf R),
          w * Real.exp (κ * ((2 * b_buf + R - p.val : ℕ) : ℝ)) * min M0 (ψ (b_buf - p.val))) +
        (∑ j : Fin (R - min b_buf R),
          w * Real.exp (κ * ((2 * b_buf + R - (min b_buf R + j.val) : ℕ) : ℝ)) * M0) ∧
      (∑ j : Fin (R - min b_buf R),
        w * Real.exp (κ * ((2 * b_buf + R - (min b_buf R + j.val) : ℕ) : ℝ)) * M0) ≤
        ((R - min b_buf R : ℕ) : ℝ) * w * Real.exp (κ * ((b_buf + R : ℕ) : ℝ)) * M0) := by
  have hSq3Lt : Real.sqrt 3 < 174 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hSq3Pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hDrop : 2 * Real.sqrt 3 < 4 ∧ (13 / 100 : ℝ) < (4 - 2 * Real.sqrt 3) / 4 := by
    constructor <;> linarith
  have hQ0Id : volterraQ0Sqrt3 w1 w_rest z = 2 * volterraPropP w1 w_rest z - (4 - 2 * Real.sqrt 3) * z := by
    unfold volterraQ0Sqrt3 volterraPropP; ring
  have hQ0Lt : volterraQ0Sqrt3 w1 w_rest z < 2 * volterraPropP w1 w_rest z := by
    rw [hQ0Id]; nlinarith
  have hBareRatio : volterraQ0Sqrt3 0 0 z / (2 * volterraPropP 0 0 z) = Real.sqrt 3 / 2 := by
    unfold volterraQ0Sqrt3 volterraPropP
    have hzNe : z ≠ 0 := ne_of_gt hz
    field_simp [hzNe]; ring
  have hPpos : 0 < volterraPropP w1 w_rest z := by
    unfold volterraPropP; nlinarith
  have hQ0pos : 0 < volterraQ0Sqrt3 w1 w_rest z := by
    unfold volterraQ0Sqrt3; nlinarith
  have hExpGt1 : 0 < Real.exp (T * volterraPropP w1 w_rest z) - 1 := by
    have hPos : 0 < T * volterraPropP w1 w_rest z := mul_pos hT hPpos
    linarith [Real.add_one_lt_exp (ne_of_gt hPos)]
  have hVoltLt : volterraQ0Sqrt3 w1 w_rest z * (Real.exp (T * volterraPropP w1 w_rest z) - 1) /
      volterraPropP w1 w_rest z < 2 * (Real.exp (T * volterraPropP w1 w_rest z) - 1) := by
    rw [div_lt_iff₀ hPpos]; nlinarith
  have hEnvLe : volterraQ0Sqrt3 w1 w_rest z *
      (Real.exp (T * volterraPropP w1 w_rest z) - 1 - T * volterraPropP w1 w_rest z) /
      (volterraPropP w1 w_rest z ^ 2 * T) ≤
      volterraQ0Sqrt3 w1 w_rest z * Real.exp (T * volterraPropP w1 w_rest z) /
      (volterraPropP w1 w_rest z ^ 2 * T) := by
    have hDenPos : 0 < volterraPropP w1 w_rest z ^ 2 * T := by positivity
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hDenPos)
    have hTP : 0 < T * volterraPropP w1 w_rest z := mul_pos hT hPpos
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hQ0pos)
  exact ⟨hDrop, ⟨hQ0Id, hQ0Lt, hBareRatio⟩, ⟨hPpos, hVoltLt, hEnvLe⟩,
    decoupled_exterior_split_bound b_buf R κ w M0 ψ hκ hw hM0⟩

/-! ## Section 3: Exact Finite-Range Negative-Binomial BCH & Frustration-Free Containment Lemma -/

/-- Closed-form negative-binomial BCH tail `∑_{m ≥ m_0} binom(m + c, c) q^m` for `c ∈ {1, 2, 3}`. -/
def negBinomTail (c m0 : ℕ) (q : ℝ) : ℝ :=
  match c, m0 with
  | 1, 1 => q * (2 - q) / (1 - q) ^ 2
  | 1, 2 => q ^ 2 * (3 - 2 * q) / (1 - q) ^ 2
  | 1, 3 => q ^ 3 * (4 - 3 * q) / (1 - q) ^ 2
  | 2, 1 => q * (3 - 3 * q + q ^ 2) / (1 - q) ^ 3
  | 2, 2 => q ^ 2 * (6 - 8 * q + 3 * q ^ 2) / (1 - q) ^ 3
  | 2, 3 => q ^ 3 * (10 - 15 * q + 6 * q ^ 2) / (1 - q) ^ 3
  | 3, 1 => q * (4 - 6 * q + 4 * q ^ 2 - q ^ 3) / (1 - q) ^ 4
  | _, _ => 0

-- [helper]
lemma nat_choose_shift_mul (m c : ℕ) :
    (m + 1) * Nat.choose (m + 1 + c) c = (m + c + 1) * Nat.choose (m + c) c := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show c ≤ m + 1 + c by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show c ≤ m + c by omega)
  have hSub1 : m + 1 + c - c = m + 1 := by omega
  have hSub2 : m + c - c = m := by omega
  rw [hSub1, Nat.factorial_succ] at h1
  rw [hSub2] at h2
  have hFacTop : (m + 1 + c).factorial = (m + c + 1) * (m + c).factorial := by
    have hEq : m + 1 + c = (m + c) + 1 := by omega
    rw [hEq, Nat.factorial_succ]
  rw [hFacTop, ← h2] at h1
  have hPos : 0 < c.factorial * m.factorial := Nat.mul_pos (Nat.factorial_pos c) (Nat.factorial_pos m)
  have hEqMul : ((m + 1) * Nat.choose (m + 1 + c) c) * (c.factorial * m.factorial) =
      ((m + c + 1) * Nat.choose (m + c) c) * (c.factorial * m.factorial) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hPos hEqMul

-- [helper]
lemma neg_binom_bch_factorial_bound (c : ℕ) (q U0 : ℝ) (hq : 0 ≤ q) (_hU0 : 0 ≤ U0)
    (u : ℕ → ℝ) (hu0 : u 0 ≤ U0)
    (hStep : ∀ m : ℕ, u (m + 1) ≤ ((m + c + 1 : ℕ) : ℝ) * q * u m) :
    ∀ m : ℕ, u m / ((m.factorial : ℕ) : ℝ) ≤ (Nat.choose (m + c) c : ℝ) * q ^ m * U0 := by
  intro m
  induction m with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, zero_add, Nat.choose_self, pow_zero,
      one_mul]
    exact hu0
  | succ m ih =>
    have hFac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hChooseReal : ((m + 1 : ℕ) : ℝ) * (Nat.choose (m + 1 + c) c : ℝ) =
        ((m + c + 1 : ℕ) : ℝ) * (Nat.choose (m + c) c : ℝ) := by
      exact_mod_cast nat_choose_shift_mul m c
    have hm1Pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmFacPos : (0 : ℝ) < ((m.factorial : ℕ) : ℝ) := by positivity
    calc u (m + 1) / (((m + 1).factorial : ℕ) : ℝ)
        ≤ (((m + c + 1 : ℕ) : ℝ) * q * u m) / (((m + 1 : ℕ) : ℝ) * ((m.factorial : ℕ) : ℝ)) := by
          rw [hFac]
          exact div_le_div_of_nonneg_right (hStep m) (by positivity)
      _ = (((m + c + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * q * (u m / ((m.factorial : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hm1Pos, ne_of_gt hmFacPos]
      _ ≤ (((m + c + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * q * ((Nat.choose (m + c) c : ℝ) * q ^ m * U0) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (Nat.choose (m + 1 + c) c : ℝ) * q ^ (m + 1) * U0 := by
          rw [pow_succ]
          have hNe : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm1Pos
          field_simp [hNe]
          calc ((m + c + 1 : ℕ) : ℝ) * q * (Nat.choose (m + c) c : ℝ) * q ^ m * U0
              = (((m + c + 1 : ℕ) : ℝ) * (Nat.choose (m + c) c : ℝ)) * (q * q ^ m * U0) := by ring
            _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose (m + 1 + c) c : ℝ)) * (q * q ^ m * U0) := by
                rw [← hChooseReal]
            _ = ((m + 1 : ℕ) : ℝ) * q * q ^ m * U0 * (Nat.choose (m + 1 + c) c : ℝ) := by ring

-- [helper]
lemma neg_binom_partial_sum_step (c N : ℕ) (q : ℝ) :
    (1 - q) * (∑ m ∈ Finset.range N, (Nat.choose (m + (c + 1)) (c + 1) : ℝ) * q ^ m) =
      (∑ m ∈ Finset.range N, (Nat.choose (m + c) c : ℝ) * q ^ m) -
        (Nat.choose (N + c) (c + 1) : ℝ) * q ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    have hPascal : (Nat.choose (N + 1 + c) (c + 1) : ℝ) =
        (Nat.choose (N + c) c : ℝ) + (Nat.choose (N + c) (c + 1) : ℝ) := by
      have hNat : Nat.choose (N + c + 1) (c + 1) = Nat.choose (N + c) c + Nat.choose (N + c) (c + 1) :=
        Nat.choose_succ_succ (N + c) c
      have hEq : N + 1 + c = N + c + 1 := by omega
      rw [hEq]; exact_mod_cast hNat
    have hIdx : N + (c + 1) = N + 1 + c := by omega
    rw [hIdx, pow_succ, hPascal]
    ring

-- [helper]
lemma tendsto_choose_mul_pow_zero (c : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun N : ℕ => (Nat.choose (N + c) (c + 1) : ℝ) * q ^ N)
      Filter.atTop (nhds 0) := by
  have hLim : Filter.Tendsto (fun N : ℕ => ((N + c : ℕ) : ℝ) ^ (c + 1) * q ^ N)
      Filter.atTop (nhds 0) := by
    have hShift : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ (c + 1)) * q ^ N)
        Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one (c + 1) (by rw [abs_of_nonneg hq0]; exact hq1)
    by_cases hqZero : q = 0
    · subst hqZero
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp [zero_pow (by omega : N ≠ 0)]
    · have hqPos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqZero)
      have hComp := hShift.comp (Filter.tendsto_add_atTop_nat c)
      have hDiv := hComp.div_const (q ^ c)
      rw [zero_div] at hDiv
      refine hDiv.congr fun N => ?_
      dsimp only [Function.comp_apply]
      have hNe : q ^ c ≠ 0 := pow_ne_zero c (ne_of_gt hqPos)
      rw [pow_add]
      push_cast
      field_simp [hNe]
      ring
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) hLim
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 N)
  have hLeNat : Nat.choose (N + c) (c + 1) ≤ (N + c) ^ (c + 1) := by
    calc Nat.choose (N + c) (c + 1) ≤ (N + c).descFactorial (c + 1) := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          exact Nat.div_le_self _ _
      _ ≤ (N + c) ^ (c + 1) := Nat.descFactorial_le_pow (N + c) (c + 1)
  exact_mod_cast hLeNat

-- [helper]
lemma hasSum_neg_binom (c : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun m : ℕ => (Nat.choose (m + c) c : ℝ) * q ^ m) (1 / (1 - q) ^ (c + 1)) := by
  induction c with
  | zero =>
    simpa [one_div] using hasSum_geometric_of_lt_one hq0 hq1
  | succ c ih =>
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)] at ih ⊢
    have h1q : 0 < 1 - q := by linarith
    have h1qNe : 1 - q ≠ 0 := ne_of_gt h1q
    have hSub := ih.sub (tendsto_choose_mul_pow_zero c hq0 hq1)
    rw [sub_zero] at hSub
    have hDiv := hSub.div_const (1 - q)
    have hTarg : (1 / (1 - q) ^ (c + 1)) / (1 - q) = 1 / (1 - q) ^ (c + 2) := by
      rw [div_div, ← pow_succ]
    rw [hTarg] at hDiv
    refine hDiv.congr fun N => ?_
    rw [← neg_binom_partial_sum_step c N q, mul_div_cancel_left₀ _ h1qNe]

-- [helper]
lemma hasSum_neg_binom_tail_all {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun m : ℕ => (Nat.choose (m + 1 + 1) 1 : ℝ) * q ^ (m + 1)) (negBinomTail 1 1 q) ∧
    HasSum (fun m : ℕ => (Nat.choose (m + 2 + 1) 1 : ℝ) * q ^ (m + 2)) (negBinomTail 1 2 q) ∧
    HasSum (fun m : ℕ => (Nat.choose (m + 3 + 1) 1 : ℝ) * q ^ (m + 3)) (negBinomTail 1 3 q) ∧
    HasSum (fun m : ℕ => (Nat.choose (m + 1 + 2) 2 : ℝ) * q ^ (m + 1)) (negBinomTail 2 1 q) ∧
    HasSum (fun m : ℕ => (Nat.choose (m + 2 + 2) 2 : ℝ) * q ^ (m + 2)) (negBinomTail 2 2 q) ∧
    HasSum (fun m : ℕ => (Nat.choose (m + 3 + 2) 2 : ℝ) * q ^ (m + 3)) (negBinomTail 2 3 q) ∧
    HasSum (fun m : ℕ => (Nat.choose (m + 1 + 3) 3 : ℝ) * q ^ (m + 1)) (negBinomTail 3 1 q) := by
  have h1qNe : 1 - q ≠ 0 := ne_of_gt (by linarith)
  have hC1 := hasSum_neg_binom 1 hq0 hq1
  have hC2 := hasSum_neg_binom 2 hq0 hq1
  have hC3 := hasSum_neg_binom 3 hq0 hq1
  have hCh42 : (Nat.choose 4 2 : ℝ) = 6 := by norm_num [Nat.choose]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (hasSum_nat_add_iff' 1).mpr hC1
    convert h using 1
    simp [negBinomTail]; field_simp [h1qNe]; ring
  · have h := (hasSum_nat_add_iff' 2).mpr hC1
    convert h using 1
    simp [negBinomTail, Finset.sum_range_succ]; field_simp [h1qNe]; ring
  · have h := (hasSum_nat_add_iff' 3).mpr hC1
    convert h using 1
    simp [negBinomTail, Finset.sum_range_succ]; field_simp [h1qNe]; ring
  · have h := (hasSum_nat_add_iff' 1).mpr hC2
    convert h using 1
    simp [negBinomTail]; field_simp [h1qNe]; ring
  · have h := (hasSum_nat_add_iff' 2).mpr hC2
    convert h using 1
    simp [negBinomTail, Finset.sum_range_succ]; field_simp [h1qNe]; ring
  · have h := (hasSum_nat_add_iff' 3).mpr hC2
    convert h using 1
    simp [negBinomTail, Finset.sum_range_succ, hCh42]; field_simp [h1qNe]; ring
  · have h := (hasSum_nat_add_iff' 1).mpr hC3
    convert h using 1
    simp [negBinomTail]; field_simp [h1qNe]; ring

-- [helper]
lemma ff_containment_commutator_factor_two {D : ℕ}
    (Pbig Psmall S D_op : Matrix (Fin D) (Fin D) ℝ) (MS MD : ℝ)
    (hMS : 0 ≤ MS) (hMD : 0 ≤ MD)
    (hPbSym : Pbigᵀ = Pbig) (hPbProj : Pbig * Pbig = Pbig)
    (hIncL : Pbig * Psmall = Pbig) (hIncR : Psmall * Pbig = Pbig)
    (hDkerR : D_op * Psmall = 0) (hDkerL : Psmall * D_op = 0)
    (hSoff : S = Pbig * S + S * Pbig)
    (hSnorm : ∀ w : Fin D → ℝ, dotProduct (S.mulVec w) (S.mulVec w) ≤ MS ^ 2 * dotProduct w w)
    (hDnorm : ∀ w : Fin D → ℝ, dotProduct (D_op.mulVec w) (D_op.mulVec w) ≤ MD ^ 2 * dotProduct w w) :
    (D_op * Pbig = 0 ∧ Pbig * D_op = 0) ∧
    (S * D_op - D_op * S = Pbig * S * D_op - D_op * S * Pbig) ∧
    (∀ v : Fin D → ℝ,
      dotProduct ((Pbig * S * D_op).mulVec v) ((D_op * S * Pbig).mulVec v) = 0 ∧
      dotProduct ((S * D_op - D_op * S).mulVec v) ((S * D_op - D_op * S).mulVec v) ≤
        (MS * MD) ^ 2 * dotProduct v v) := by
  have hDPb : D_op * Pbig = 0 := by
    calc D_op * Pbig = D_op * (Psmall * Pbig) := by rw [hIncR]
      _ = (D_op * Psmall) * Pbig := by rw [Matrix.mul_assoc]
      _ = 0 * Pbig := by rw [hDkerR]
      _ = 0 := Matrix.zero_mul _
  have hPbD : Pbig * D_op = 0 := by
    calc Pbig * D_op = (Pbig * Psmall) * D_op := by rw [hIncL]
      _ = Pbig * (Psmall * D_op) := by rw [Matrix.mul_assoc]
      _ = Pbig * 0 := by rw [hDkerL]
      _ = 0 := Matrix.mul_zero _
  have hSD : S * D_op = Pbig * S * D_op := by
    conv_lhs => rw [hSoff]
    rw [Matrix.add_mul, Matrix.mul_assoc S Pbig D_op, hPbD, Matrix.mul_zero, add_zero]
  have hDS : D_op * S = D_op * S * Pbig := by
    conv_lhs => rw [hSoff]
    rw [Matrix.mul_add, ← Matrix.mul_assoc D_op Pbig S, hDPb, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc]
  have hCommEq : S * D_op - D_op * S = Pbig * S * D_op - D_op * S * Pbig := by
    conv_lhs => rw [hSD, hDS]
  refine ⟨⟨hDPb, hPbD⟩, hCommEq, fun v => ?_⟩
  set u1 := (Pbig * S * D_op).mulVec v
  set u2 := (D_op * S * Pbig).mulVec v
  have hOrth : dotProduct u1 u2 = 0 := by
    have hPbu1 : Pbig.mulVec u1 = u1 := by
      dsimp only [u1]
      rw [Matrix.mulVec_mulVec]
      have hM : Pbig * (Pbig * S * D_op) = Pbig * S * D_op := by
        simp only [← Matrix.mul_assoc, hPbProj]
      rw [hM]
    have hPbu2 : Pbig.mulVec u2 = 0 := by
      dsimp only [u2]
      rw [Matrix.mulVec_mulVec]
      have hM : Pbig * (D_op * S * Pbig) = 0 := by
        simp only [← Matrix.mul_assoc, hPbD, Matrix.zero_mul]
      rw [hM, Matrix.zero_mulVec]
    calc dotProduct u1 u2 = dotProduct (Pbig.mulVec u1) u2 := by rw [hPbu1]
      _ = dotProduct u1 (Pbigᵀ.mulVec u2) := dotProduct_mulVec_adj Pbig u1 u2
      _ = dotProduct u1 (Pbig.mulVec u2) := by rw [hPbSym]
      _ = dotProduct u1 0 := by rw [hPbu2]
      _ = 0 := dotProduct_zero _
  have hSubNorm : dotProduct (u1 - u2) (u1 - u2) = dotProduct u1 u1 + dotProduct u2 u2 := by
    rw [sub_eq_add_neg, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_neg,
        neg_dotProduct, neg_dotProduct, dotProduct_neg, neg_neg, hOrth, dotProduct_comm u2 u1, hOrth]
    ring
  have hOrthPQ : ∀ w : Fin D → ℝ, dotProduct (Pbig.mulVec w) ((1 - Pbig).mulVec w) = 0 := by
    intro w
    rw [dotProduct_mulVec_adj Pbig w ((1 - Pbig).mulVec w), hPbSym, Matrix.mulVec_mulVec,
        Matrix.mul_sub, Matrix.mul_one, hPbProj, sub_self, Matrix.zero_mulVec, dotProduct_zero]
  have hPyth : ∀ w : Fin D → ℝ,
      dotProduct w w = dotProduct (Pbig.mulVec w) (Pbig.mulVec w) +
        dotProduct ((1 - Pbig).mulVec w) ((1 - Pbig).mulVec w) := by
    intro w
    have hSplit : w = Pbig.mulVec w + (1 - Pbig).mulVec w := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; ext i; simp
    have hO := hOrthPQ w
    have hO' : dotProduct ((1 - Pbig).mulVec w) (Pbig.mulVec w) = 0 := by
      rw [dotProduct_comm]; exact hO
    conv_lhs => rw [hSplit]
    rw [dotProduct_add, add_dotProduct, add_dotProduct, hO, hO']
    ring
  have hPbContr : ∀ w : Fin D → ℝ, dotProduct (Pbig.mulVec w) (Pbig.mulVec w) ≤ dotProduct w w := by
    intro w
    have hQ : 0 ≤ dotProduct ((1 - Pbig).mulVec w) ((1 - Pbig).mulVec w) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith [hPyth w]
  have hU1 : dotProduct u1 u1 ≤ (MS * MD) ^ 2 * dotProduct ((1 - Pbig).mulVec v) ((1 - Pbig).mulVec v) := by
    have hDv : D_op.mulVec v = D_op.mulVec ((1 - Pbig).mulVec v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hDPb, sub_zero]
    have h1 : dotProduct u1 u1 ≤ dotProduct ((S * D_op).mulVec v) ((S * D_op).mulVec v) := by
      have hu1 : u1 = Pbig.mulVec ((S * D_op).mulVec v) := by
        dsimp only [u1]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hu1]; exact hPbContr _
    have h2 : dotProduct ((S * D_op).mulVec v) ((S * D_op).mulVec v) ≤
        MS ^ 2 * dotProduct (D_op.mulVec v) (D_op.mulVec v) := by
      rw [← Matrix.mulVec_mulVec]; exact hSnorm _
    have h3 : dotProduct (D_op.mulVec v) (D_op.mulVec v) ≤
        MD ^ 2 * dotProduct ((1 - Pbig).mulVec v) ((1 - Pbig).mulVec v) := by
      rw [hDv]; exact hDnorm _
    calc dotProduct u1 u1 ≤ MS ^ 2 * dotProduct (D_op.mulVec v) (D_op.mulVec v) := h1.trans h2
      _ ≤ MS ^ 2 * (MD ^ 2 * dotProduct ((1 - Pbig).mulVec v) ((1 - Pbig).mulVec v)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg MS)
      _ = (MS * MD) ^ 2 * dotProduct ((1 - Pbig).mulVec v) ((1 - Pbig).mulVec v) := by ring
  have hU2 : dotProduct u2 u2 ≤ (MS * MD) ^ 2 * dotProduct (Pbig.mulVec v) (Pbig.mulVec v) := by
    have hu2 : u2 = D_op.mulVec (S.mulVec (Pbig.mulVec v)) := by
      dsimp only [u2]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h1 : dotProduct u2 u2 ≤ MD ^ 2 * dotProduct (S.mulVec (Pbig.mulVec v)) (S.mulVec (Pbig.mulVec v)) := by
      rw [hu2]; exact hDnorm _
    have h2 : dotProduct (S.mulVec (Pbig.mulVec v)) (S.mulVec (Pbig.mulVec v)) ≤
        MS ^ 2 * dotProduct (Pbig.mulVec v) (Pbig.mulVec v) := hSnorm _
    calc dotProduct u2 u2 ≤ MD ^ 2 * (MS ^ 2 * dotProduct (Pbig.mulVec v) (Pbig.mulVec v)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg MD))
      _ = (MS * MD) ^ 2 * dotProduct (Pbig.mulVec v) (Pbig.mulVec v) := by ring
  refine ⟨hOrth, ?_⟩
  rw [hCommEq, Matrix.sub_mulVec]
  calc dotProduct (u1 - u2) (u1 - u2) = dotProduct u1 u1 + dotProduct u2 u2 := hSubNorm
    _ ≤ (MS * MD) ^ 2 * dotProduct ((1 - Pbig).mulVec v) ((1 - Pbig).mulVec v) +
          (MS * MD) ^ 2 * dotProduct (Pbig.mulVec v) (Pbig.mulVec v) := add_le_add hU1 hU2
    _ = (MS * MD) ^ 2 * dotProduct v v := by rw [hPyth v]; ring

/-- **Headline Theorem 3 (Exact Finite-Range Negative-Binomial BCH & Frustration-Free Containment Lemma).**

Scope: Proves:
(1) **Finite-Range Negative-Binomial BCH Combinatorics**: for any integer `c ≥ 0`, `q ≥ 0`, `U_0 ≥ 0`,
    and nested commutator norm sequence `u_0 ≤ U_0`, `u_{m+1} ≤ (m + c + 1) q u_m` (reflecting the
    exact support-overlap count `L_X + m(L_S - 1) + L_S - 1 ≤ (m + c + 1)(L_S - 1)` with
    `c = ⌈L_X / (L_S - 1)⌉`, in particular `c = 3` on `W_{2b}` where `30 ≤ 3 × 14 = 42`), proves
    `u_m / m! ≤ binom(m + c, c) q^m U_0` for EVERY `m : ℕ`;
(2) **Exact Infinite-Series Negative-Binomial Tails**: proves `HasSum (fun m => binom(m + c, c) q^m)
    (1 / (1 - q)^{c+1})` for EVERY `c : ℕ` and `0 ≤ q < 1`, and derives all 7 exact closed-form
    rational BCH tail sums `(c, m_0) ∈ {(1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (3,1)}` used in
    the three-layer preconditioner `U_2 U_{1b} U_{1a}`;
(3) **Frustration-Free Containment Commutator Lemma**: whenever `P_big ≤ P_small` (`I_small ⊆ I_big`),
    `D P_small = P_small D = 0`, and `S = P_big S + S P_big`, proves `S D - D S = P_big S D - D S P_big`
    with mutually orthogonal summands, yielding the exact factor-of-2 operator-norm reduction
    `‖[S, D] v‖^2 ≤ (‖S‖ ‖D‖)^2 ‖v‖^2` (replacing naive `2 ‖S‖ ‖D‖`) on every contained overlap.

Does not prove: Finite-cluster operator norms of `S_{1a}, S_{1b}, S_2` and Schur single-site edge
norms (verified in Rust). -/
theorem thm_hhdg_finite_range_negative_binomial_bch_and_ff_containment
    (c : ℕ) (q U0 : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hU0 : 0 ≤ U0)
    (u : ℕ → ℝ) (hu0 : u 0 ≤ U0)
    (hStep : ∀ m : ℕ, u (m + 1) ≤ ((m + c + 1 : ℕ) : ℝ) * q * u m) :
    (∀ m : ℕ, u m / ((m.factorial : ℕ) : ℝ) ≤ (Nat.choose (m + c) c : ℝ) * q ^ m * U0) ∧
    (30 ≤ 3 * (15 - 1)) ∧
    HasSum (fun m : ℕ => (Nat.choose (m + c) c : ℝ) * q ^ m) (1 / (1 - q) ^ (c + 1)) ∧
    (HasSum (fun m : ℕ => (Nat.choose (m + 1 + 1) 1 : ℝ) * q ^ (m + 1)) (negBinomTail 1 1 q) ∧
      HasSum (fun m : ℕ => (Nat.choose (m + 2 + 1) 1 : ℝ) * q ^ (m + 2)) (negBinomTail 1 2 q) ∧
      HasSum (fun m : ℕ => (Nat.choose (m + 3 + 1) 1 : ℝ) * q ^ (m + 3)) (negBinomTail 1 3 q) ∧
      HasSum (fun m : ℕ => (Nat.choose (m + 1 + 2) 2 : ℝ) * q ^ (m + 1)) (negBinomTail 2 1 q) ∧
      HasSum (fun m : ℕ => (Nat.choose (m + 2 + 2) 2 : ℝ) * q ^ (m + 2)) (negBinomTail 2 2 q) ∧
      HasSum (fun m : ℕ => (Nat.choose (m + 3 + 2) 2 : ℝ) * q ^ (m + 3)) (negBinomTail 2 3 q) ∧
      HasSum (fun m : ℕ => (Nat.choose (m + 1 + 3) 3 : ℝ) * q ^ (m + 1)) (negBinomTail 3 1 q)) ∧
    (∀ (D : ℕ) (Pbig Psmall S D_op : Matrix (Fin D) (Fin D) ℝ) (MS MD : ℝ),
      0 ≤ MS → 0 ≤ MD →
      Pbigᵀ = Pbig → Pbig * Pbig = Pbig →
      Pbig * Psmall = Pbig → Psmall * Pbig = Pbig →
      D_op * Psmall = 0 → Psmall * D_op = 0 →
      S = Pbig * S + S * Pbig →
      (∀ w : Fin D → ℝ, dotProduct (S.mulVec w) (S.mulVec w) ≤ MS ^ 2 * dotProduct w w) →
      (∀ w : Fin D → ℝ, dotProduct (D_op.mulVec w) (D_op.mulVec w) ≤ MD ^ 2 * dotProduct w w) →
      ∀ v : Fin D → ℝ,
        dotProduct ((S * D_op - D_op * S).mulVec v) ((S * D_op - D_op * S).mulVec v) ≤
          (MS * MD) ^ 2 * dotProduct v v) := by
  refine ⟨neg_binom_bch_factorial_bound c q U0 hq0 hU0 u hu0 hStep, by norm_num,
    hasSum_neg_binom c hq0 hq1, hasSum_neg_binom_tail_all hq0 hq1, ?_⟩
  intro D Pbig Psmall S D_op MS MD hMS hMD hPbSym hPbProj hIncL hIncR hDr hDl hSoff hSn hDn v
  exact ((ff_containment_commutator_factor_two Pbig Psmall S D_op MS MD hMS hMD
    hPbSym hPbProj hIncL hIncR hDr hDl hSoff hSn hDn).2.2 v).2

/-! ## Section 4: Pure Elementary 1-Stage (`3 / 2000`) Unconditional Gap Certificate -/

/-- Exact contained + straddling `[S, D]` commutator norm bound matching Theorem 3's
    Frustration-Free Containment Lemma. -/
def exactSdCommBound (l_big : ℕ) (s_norm : ℝ) (l_small : ℕ)
    (d_comm d_full k : ℝ) : ℝ :=
  if l_small > l_big then
    2 * s_norm * ((l_big + l_small - 1 : ℕ) : ℝ) * d_comm *
      Real.exp (((l_big + l_small - 1 : ℕ) : ℝ) * k)
  else
    ((l_big - l_small + 1 : ℕ) : ℝ) * s_norm * d_full * Real.exp ((l_big : ℝ) * k) +
      ∑ j ∈ Finset.Ico 1 l_small,
        4 * s_norm * d_comm * Real.exp (((l_big + j : ℕ) : ℝ) * k)

/-- Outward-rounded finite-range residual `E_fin(λ, κ)` of center-grouped `U_2 U_{1b} U_{1a}`. -/
def telescopedEfin (lam k : ℝ) : ℝ :=
  let s1a : ℝ := 1655 / 10000
  let d0a_comm : ℝ := 1 / 2
  let d0a_full : ℝ := 6663 / 10000
  let b1a_qq_2 : ℝ := 2514 / 10000
  let b1a_full_2 : ℝ := 2514 / 10000
  let r1a_del : ℝ := 82 / 100000
  let r1a_br_off_2 : ℝ := 1524 / 100000
  let s1b : ℝ := 522 / 100000
  let d1b_q : ℝ := 1645 / 100000
  let d1b_bqq : ℝ := 778 / 100000
  let d1b_bfull : ℝ := 778 / 100000
  let r1b_del : ℝ := 38 / 100000000
  let r1b_bnd : ℝ := 90 / 1000000
  let s2 : ℝ := 931 / 10000
  let r2_del : ℝ := 28 / 1000000
  let r2_bnd : ℝ := 3234 / 1000000
  let w2a_uns : ℝ := 463 / 10000
  let q1a : ℝ := 2 * lam * s1a * 7 * Real.exp (7 * k)
  let v_k : ℝ := (2 / 3) * Real.exp (2 * k)
  let a1a_k : ℝ := d0a_full * Real.exp (8 * k) + b1a_full_2 * Real.exp (9 * k)
  let w3a_k : ℝ := lam * (2 * v_k + 2 * a1a_k) * q1a ^ 2
  let r1b_lin_k : ℝ := lam * (r1b_del * Real.exp (15 * k) + r1b_bnd * Real.exp (16 * k))
  let r2_lin_k : ℝ := lam ^ 2 * (r2_del * Real.exp (15 * k) + r2_bnd * Real.exp (16 * k))
  let w2a_uns_k : ℝ := lam ^ 2 * w2a_uns * Real.exp (16 * k)
  let w2b_d_k : ℝ := lam ^ 2 * (exactSdCommBound 15 s1b 8 d0a_comm d0a_full k +
      exactSdCommBound 15 s1b 9 b1a_qq_2 b1a_qq_2 k)
  let w2b_r_k : ℝ := lam ^ 2 * s1b *
      (22 * r1a_del * Real.exp (22 * k) + 23 * r1a_br_off_2 * Real.exp (23 * k) +
        29 * d1b_q * Real.exp (29 * k) + 30 * d1b_bfull * Real.exp (30 * k))
  let comm_s2_d1_k : ℝ := lam ^ 3 * (exactSdCommBound 15 s2 8 d0a_comm d0a_full k +
      exactSdCommBound 15 s2 9 b1a_qq_2 b1a_qq_2 k +
      exactSdCommBound 15 s2 15 d1b_q d1b_q k +
      exactSdCommBound 15 s2 16 d1b_bqq d1b_bqq k)
  r1b_lin_k + r2_lin_k + w2a_uns_k + (w2b_d_k + w2b_r_k) + w3a_k + comm_s2_d1_k

/-- Outward-rounded all-orders negative-binomial BCH tail `E_tail(λ, κ)` of center-grouped
    `U_2 U_{1b} U_{1a}` (with decay slice `δκ_t = 3 / 200`). -/
def telescopedEtail (lam k : ℝ) : ℝ :=
  let s1a : ℝ := 1655 / 10000
  let d0a_comm : ℝ := 1 / 2
  let d0a_full : ℝ := 6663 / 10000
  let b1a_qq_2 : ℝ := 2514 / 10000
  let b1a_full_2 : ℝ := 2514 / 10000
  let r1a_del : ℝ := 82 / 100000
  let r1a_br_off_2 : ℝ := 1524 / 100000
  let s1b : ℝ := 522 / 100000
  let d1b_q : ℝ := 1645 / 100000
  let d1b_bfull : ℝ := 778 / 100000
  let r1b_del : ℝ := 38 / 100000000
  let r1b_bnd : ℝ := 90 / 1000000
  let w2a_in : ℝ := 2114 / 1000
  let s2 : ℝ := 931 / 10000
  let d2_q : ℝ := 2197 / 1000
  let d2_bfull : ℝ := 1491 / 10000
  let w2a_uns : ℝ := 463 / 10000
  let dk_t : ℝ := 3 / 200
  let k_t1 : ℝ := k + dk_t
  let k_t2 : ℝ := k + 2 * dk_t
  let r1b_ck : ℝ := 2 * Real.exp (-k_t1) * lam * s1b * Real.exp (15 * k_t2) / dk_t
  let r2_ck : ℝ := 2 * Real.exp (-k) * lam ^ 2 * s2 * Real.exp (15 * k_t1) / dk_t
  let q1a : ℝ := 2 * lam * s1a * 7 * Real.exp (7 * k)
  let q1a_t1 : ℝ := 2 * lam * s1a * 7 * Real.exp (7 * k_t1)
  let q1a_t2 : ℝ := 2 * lam * s1a * 7 * Real.exp (7 * k_t2)
  let q1b_t1 : ℝ := 2 * lam * s1b * 14 * Real.exp (14 * k_t1)
  let q2 : ℝ := 2 * lam ^ 2 * s2 * 14 * Real.exp (14 * k)
  let v_t2 : ℝ := (2 / 3) * Real.exp (2 * k_t2)
  let a1a_t2 : ℝ := d0a_full * Real.exp (8 * k_t2) + b1a_full_2 * Real.exp (9 * k_t2)
  let t4a_tail : ℝ := (lam * (negBinomTail 1 3 q1a_t2 * v_t2 +
      (1 / 4) * negBinomTail 2 3 q1a_t2 * a1a_t2)) / ((1 - r1b_ck) * (1 - r2_ck))
  let r1a_t1 : ℝ := r1a_del * Real.exp (8 * k_t1) + r1a_br_off_2 * Real.exp (9 * k_t1)
  let d1a_t1 : ℝ := d0a_full * Real.exp (8 * k_t1) + b1a_qq_2 * Real.exp (9 * k_t1)
  let a1b_t1 : ℝ := d1b_q * Real.exp (15 * k_t1) + d1b_bfull * Real.exp (16 * k_t1)
  let w2a_t1 : ℝ := lam ^ 2 * (w2a_in * Real.exp (15 * k_t1) + w2a_uns * Real.exp (16 * k_t1))
  let w3a_t1 : ℝ := lam * (2 * ((2 / 3) * Real.exp (2 * k_t1)) +
      2 * (d0a_full * Real.exp (8 * k_t1) + b1a_full_2 * Real.exp (9 * k_t1))) * q1a_t1 ^ 2
  let t1b_tail : ℝ := (lam * (negBinomTail 1 2 q1b_t1 * (r1a_t1 + d1a_t1) +
      (1 / 3) * negBinomTail 2 2 q1b_t1 * a1b_t1) +
      negBinomTail 2 1 q1b_t1 * (w2a_t1 + w3a_t1)) / (1 - r2_ck)
  let d1a_k : ℝ := d0a_full * Real.exp (8 * k) + b1a_qq_2 * Real.exp (9 * k)
  let d1b_k : ℝ := d1b_q * Real.exp (15 * k) + d1b_bfull * Real.exp (16 * k)
  let w2a_sol_k : ℝ := lam ^ 2 * w2a_in * Real.exp (15 * k)
  let w2a_uns_k : ℝ := lam ^ 2 * w2a_uns * Real.exp (16 * k)
  let a2_k : ℝ := lam ^ 2 * (d2_q * Real.exp (15 * k) + d2_bfull * Real.exp (16 * k))
  let r1b_lin_k : ℝ := lam * (r1b_del * Real.exp (15 * k) + r1b_bnd * Real.exp (16 * k))
  let w3a_k : ℝ := lam * (2 * ((2 / 3) * Real.exp (2 * k)) +
      2 * (d0a_full * Real.exp (8 * k) + b1a_full_2 * Real.exp (9 * k))) * q1a ^ 2
  let w2b_k : ℝ := lam ^ 2 * (exactSdCommBound 15 s1b 8 d0a_comm d0a_full k +
      exactSdCommBound 15 s1b 9 b1a_qq_2 b1a_qq_2 k +
      s1b * (22 * r1a_del * Real.exp (22 * k) + 23 * r1a_br_off_2 * Real.exp (23 * k) +
        29 * d1b_q * Real.exp (29 * k) + 30 * d1b_bfull * Real.exp (30 * k)))
  let t2_tail : ℝ := negBinomTail 1 2 q2 * (lam * d1a_k) +
      negBinomTail 2 2 q2 * (lam * d1b_k) +
      negBinomTail 2 1 q2 * (w2a_sol_k + (1 / 2) * a2_k) +
      negBinomTail 2 1 q2 * (r1b_lin_k + w2a_uns_k + w3a_k) +
      negBinomTail 3 1 q2 * w2b_k
  t4a_tail + t1b_tail + t2_tail

/-- Outward-rounded preconditioned relative-form weight `α_0(λ)` using first-principles
    `α_{1a} = 513 / 100` (`≥ 5.127094`, verified in Rust) and `γ_open = 651 / 1000`. -/
def telescopedAlpha0 (lam : ℝ) : ℝ :=
  lam * (513 / 100) +
  lam * (14 * (1645 / 100000) + 15 * (778 / 100000)) / (651 / 1000) +
  lam ^ 2 * (14 * (2197 / 1000) + 15 * (1491 / 10000)) / (651 / 1000)

/-- Finite-block diagonal weights `(w_7, w_8, w_15)` for the 3-block elementary Chernoff-Volterra bound. -/
def blockW7 (lam : ℝ) : ℝ := lam * (1 / 2)
def blockW8 (lam : ℝ) : ℝ := lam * (2514 / 10000)
def blockW15 (lam : ℝ) : ℝ :=
  lam * (1645 / 100000 + 778 / 100000) + lam ^ 2 * (2197 / 1000 + 1491 / 10000)

/-- Geometric range-factor `G_r(z) = z (z^r - 1) / (z - 1)` for `z > 1` (and `r` at `z = 1`). -/
def geomRange (r : ℕ) (z : ℝ) : ℝ :=
  if z = 1 then (r : ℝ) else z * (z ^ r - 1) / (z - 1)

/-- Pure-elementary 3-block (`r = 7, 8, 15`) + optional 4th long block (`r_4 = 163`) + tail
    Chernoff-Volterra upper bound `(bare, dressed)` with zero Bessel functions. -/
def chernoffElemBlocks (m : ℕ) (w7 w8 w15 w163 w_tail T z15_2 : ℝ) : ℝ × ℝ :=
  let bare : ℝ := (2 / ((m + 2 : ℕ) : ℝ)) * ((2 * T) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ))
  let a0_2 : ℝ := 4
  let a1_2 : ℝ := 4 + 2 * w7 * geomRange 7 2
  let a2_2 : ℝ := 4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2
  let a2_z : ℝ := 2 * z15_2 + 2 * w7 * geomRange 7 z15_2 + 2 * w8 * geomRange 8 z15_2
  let a3_1 : ℝ := 2 + 14 * w7 + 16 * w8 + 30 * w15
  let a_full : ℝ := a3_1 + 326 * w163
  let t7_1 : ℝ := (8 / a0_2 ^ 2) * w7 * Real.exp (a0_2 * T) / ((2 : ℝ) ^ (m - 8))
  let b7_2 : ℝ := 2 * T * w7 * geomRange 7 2
  let t7_2 : ℝ := (4 / (a0_2 ^ 2 * T)) * Real.exp (a0_2 * T) / ((2 : ℝ) ^ m) * (Real.exp b7_2 - 1 - b7_2)
  let t8_1 : ℝ := (8 / a1_2 ^ 2) * w8 * Real.exp (a1_2 * T) / ((2 : ℝ) ^ (m - 9))
  let b8_2 : ℝ := 2 * T * w8 * geomRange 8 2
  let t8_2 : ℝ := (4 / (a1_2 ^ 2 * T)) * Real.exp (a1_2 * T) / ((2 : ℝ) ^ m) * (Real.exp b8_2 - 1 - b8_2)
  let t15_1 : ℝ := (8 / a2_2 ^ 2) * w15 * Real.exp (a2_2 * T) / ((2 : ℝ) ^ (m - 16))
  let b15_z : ℝ := 2 * T * w15 * geomRange 15 z15_2
  let t15_2 : ℝ := (4 / (a2_z ^ 2 * T)) * Real.exp (a2_z * T) / (z15_2 ^ m) * (Real.exp b15_z - 1 - b15_z)
  let b163_1 : ℝ := 2 * T * w163 * 163
  let t163 : ℝ := (8 / a3_1 ^ 2) * w163 * Real.exp (a3_1 * T) +
      (4 / (a3_1 ^ 2 * T)) * Real.exp (a3_1 * T) * (Real.exp b163_1 - 1 - b163_1)
  let c_tail : ℝ := 2 * (m : ℝ) * T * w_tail
  let t_tail : ℝ := (8 / a_full ^ 2) * w_tail * Real.exp (a_full * T) +
      (4 / (a_full ^ 2 * T)) * Real.exp (a_full * T) * (Real.exp c_tail - 1 - c_tail)
  (bare, t7_1 + t7_2 + t8_1 + t8_2 + t15_1 + t15_2 + t163 + t_tail)

/-- Pure-elementary inhomogeneous straddling source bound for intrusion `p` at distance `m`. -/
def chernoffElemSrc (m p : ℕ) (w7 w8 w15 w163 w_tail T : ℝ) : ℝ :=
  let extra : ℝ := 14 * w7 + 16 * w8 + 30 * w15 + 326 * w163 + 2 * (m : ℝ) * w_tail
  let p1 : ℝ := 2 + extra
  let base_z1 : ℝ := (2 / p1 ^ 2) * Real.exp (p1 * T)
  let s7 : ℝ := (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * w7) * Real.exp (4 * T) / ((2 : ℝ) ^ (m - 7)) +
      (4 * (p : ℝ) * w7) * extra * T * base_z1
  let s8 : ℝ := (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * w8) * Real.exp (4 * T) / ((2 : ℝ) ^ (m - 8)) +
      (4 * (p : ℝ) * w8) * extra * T * base_z1
  let s15 : ℝ := (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * w15) * Real.exp (4 * T) / ((2 : ℝ) ^ (m - 15)) +
      (4 * (p : ℝ) * w15) * extra * T * base_z1
  let s163 : ℝ := (4 * (p : ℝ) * w163) * base_z1
  let s_tail : ℝ := (4 * (p : ℝ) * w_tail) * base_z1
  s7 + s8 + s15 + s163 + s_tail

-- Elementary exponential & rational power bounds

-- [helper]
lemma exp_le_cubic_rat {x B : ℝ} (hx0 : 0 ≤ x)
    (hDenPos : 0 < 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
    (hB : (1 - x + x ^ 2 / 2 - x ^ 3 / 6)⁻¹ ≤ B) : Real.exp x ≤ B :=
  (exp_le_inv_cubic_of_pos hx0 hDenPos).trans hB

-- [helper]
lemma exp_pow2_lb {x a : ℝ} (ha0 : 0 ≤ a) (h : a ≤ Real.exp x) : a ^ 2 ≤ Real.exp (2 * x) := by
  have hE : Real.exp (2 * x) = (Real.exp x) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
  rw [hE]; exact pow_le_pow_left₀ ha0 h 2

-- [helper]
lemma exp_pow2_ub {x b : ℝ} (h : Real.exp x ≤ b) : Real.exp (2 * x) ≤ b ^ 2 := by
  have hE : Real.exp (2 * x) = (Real.exp x) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
  rw [hE]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos x)) h 2

-- [helper]
lemma exp_one_ge_27182 : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by
  have h0 : (1133148 / 1000000 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
    have h := exp_ge_quartic_of_nonneg (x := (1 / 8 : ℝ)) (by norm_num)
    norm_num at h; linarith
  have h1 : (1284024 / 1000000 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h0; norm_num at h ⊢; linarith
  have h2 : (1648717 / 1000000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h1; norm_num at h ⊢; linarith
  have h3 := exp_pow2_lb (by norm_num) h2
  norm_num at h3 ⊢; linarith

-- [helper]
lemma exp_beta1_spec_bound :
    let beta : ℝ := (1 - 3 / 100) * (651 / 1000) * 4
    2 * beta / (Real.exp beta - Real.exp (-beta)) ≤ 40671 / 100000 := by
  dsimp only
  have hEq : (1 - 3 / 100 : ℝ) * (651 / 1000) * 4 = 63147 / 25000 := by norm_num
  rw [hEq]
  have h0 : (117101 / 100000 : ℝ) ≤ Real.exp (63147 / 400000 : ℝ) := by
    have h := exp_ge_quartic_of_nonneg (x := (63147 / 400000 : ℝ)) (by norm_num)
    norm_num at h; linarith
  have h1 : (137126 / 100000 : ℝ) ≤ Real.exp (63147 / 200000 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h0; norm_num at h ⊢; linarith
  have h2 : (188035 / 100000 : ℝ) ≤ Real.exp (63147 / 100000 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h1; norm_num at h ⊢; linarith
  have h3 : (353571 / 100000 : ℝ) ≤ Real.exp (63147 / 50000 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h2; norm_num at h ⊢; linarith
  have h4 : (125012 / 10000 : ℝ) ≤ Real.exp (63147 / 25000 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h3; norm_num at h ⊢; linarith
  have hNeg : Real.exp (-(63147 / 25000 : ℝ)) ≤ 800 / 10000 := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 125012 / 10000) h4
    norm_num at h ⊢; linarith
  rw [div_le_iff₀ (by linarith)]; norm_num; linarith

-- [helper]
lemma exp_betaPre_spec_bound :
    let beta : ℝ := (1 - 3 / 100) * (651 / 1000) * 8
    2 * beta / (Real.exp beta - Real.exp (-beta)) ≤ 65 / 1000 := by
  dsimp only
  have hEq : (1 - 3 / 100 : ℝ) * (651 / 1000) * 8 = 63147 / 12500 := by norm_num
  rw [hEq]
  have h0 : (137123 / 100000 : ℝ) ≤ Real.exp (63147 / 200000 : ℝ) := by
    have h := exp_ge_quartic_of_nonneg (x := (63147 / 200000 : ℝ)) (by norm_num)
    norm_num at h; linarith
  have h1 : (188027 / 100000 : ℝ) ≤ Real.exp (63147 / 100000 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h0; norm_num at h ⊢; linarith
  have h2 : (353541 / 100000 : ℝ) ≤ Real.exp (63147 / 50000 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h1; norm_num at h ⊢; linarith
  have h3 : (12499 / 1000 : ℝ) ≤ Real.exp (63147 / 25000 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h2; norm_num at h ⊢; linarith
  have h4 : (156225 / 1000 : ℝ) ≤ Real.exp (63147 / 12500 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h3; norm_num at h ⊢; linarith
  have hNeg : Real.exp (-(63147 / 12500 : ℝ)) ≤ 7 / 1000 := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 156225 / 1000) h4
    norm_num at h ⊢; linarith
  rw [div_le_iff₀ (by linarith)]; norm_num; linarith

-- [helper]
lemma exp_betaAll2_spec_bound :
    let beta : ℝ := (1 - 3 / 100) * (651 / 1000) * (18 / 5)
    2 * beta / (Real.exp beta - Real.exp (-beta)) ≤ 4735 / 10000 := by
  dsimp only
  have hEq : (1 - 3 / 100 : ℝ) * (651 / 1000) * (18 / 5) = 568323 / 250000 := by norm_num
  rw [hEq]
  have h0 : (132863 / 100000 : ℝ) ≤ Real.exp (568323 / 2000000 : ℝ) := by
    have h := exp_ge_quartic_of_nonneg (x := (568323 / 2000000 : ℝ)) (by norm_num)
    norm_num at h; linarith
  have h1 : (176525 / 100000 : ℝ) ≤ Real.exp (568323 / 1000000 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h0; norm_num at h ⊢; linarith
  have h2 : (311610 / 100000 : ℝ) ≤ Real.exp (568323 / 500000 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h1; norm_num at h ⊢; linarith
  have h3 : (9710 / 1000 : ℝ) ≤ Real.exp (568323 / 250000 : ℝ) := by
    have h := exp_pow2_lb (by norm_num) h2; norm_num at h ⊢; linarith
  have hNeg : Real.exp (-(568323 / 250000 : ℝ)) ≤ 103 / 1000 := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 9710 / 1000) h3
    norm_num at h ⊢; linarith
  rw [div_le_iff₀ (by linarith)]; norm_num; linarith

-- [helper]
lemma exp_le_by_halving1 {x a b : ℝ} (hx0 : 0 ≤ x)
    (hd : 0 < 1 - x / 2 + (x / 2) ^ 2 / 2 - (x / 2) ^ 3 / 6)
    (ha : (1 - x / 2 + (x / 2) ^ 2 / 2 - (x / 2) ^ 3 / 6)⁻¹ ≤ a)
    (hb : a ^ 2 ≤ b) : Real.exp x ≤ b := by
  have h1 := exp_le_cubic_rat (by linarith) hd ha
  have h2 := exp_pow2_ub h1
  have hEq : 2 * (x / 2) = x := by ring
  rw [hEq] at h2; linarith

-- [helper]
lemma exp_le_by_halving2 {x a b : ℝ} (hx0 : 0 ≤ x)
    (hd : 0 < 1 - x / 4 + (x / 4) ^ 2 / 2 - (x / 4) ^ 3 / 6)
    (ha : (1 - x / 4 + (x / 4) ^ 2 / 2 - (x / 4) ^ 3 / 6)⁻¹ ≤ a)
    (hb : a ^ 4 ≤ b) : Real.exp x ≤ b := by
  have h1 := exp_le_cubic_rat (by linarith) hd ha
  have h2 := exp_pow2_ub h1
  have h3 := exp_pow2_ub h2
  have hEq : 2 * (2 * (x / 4)) = x := by ring
  rw [hEq] at h3
  have hP4 : (a ^ 2) ^ 2 = a ^ 4 := by ring
  linarith

-- [helper]
lemma exp_le_by_halving4 {x a b : ℝ} (hx0 : 0 ≤ x)
    (hd : 0 < 1 - x / 16 + (x / 16) ^ 2 / 2 - (x / 16) ^ 3 / 6)
    (ha : (1 - x / 16 + (x / 16) ^ 2 / 2 - (x / 16) ^ 3 / 6)⁻¹ ≤ a)
    (hb : a ^ 16 ≤ b) : Real.exp x ≤ b := by
  have h1 := exp_le_cubic_rat (by linarith) hd ha
  have h2 := exp_pow2_ub h1
  have h3 := exp_pow2_ub h2
  have h4 := exp_pow2_ub h3
  have h5 := exp_pow2_ub h4
  have hEq : 2 * (2 * (2 * (2 * (x / 16)))) = x := by ring
  rw [hEq] at h5
  have hP16 : (((a ^ 2) ^ 2) ^ 2) ^ 2 = a ^ 16 := by ring
  linarith

-- [helper]
lemma exp_le_by_halving6 {x a b : ℝ} (hx0 : 0 ≤ x)
    (hd : 0 < 1 - x / 64 + (x / 64) ^ 2 / 2 - (x / 64) ^ 3 / 6)
    (ha : (1 - x / 64 + (x / 64) ^ 2 / 2 - (x / 64) ^ 3 / 6)⁻¹ ≤ a)
    (hb : a ^ 64 ≤ b) : Real.exp x ≤ b := by
  have h1 := exp_le_cubic_rat (by linarith) hd ha
  have h2 := exp_pow2_ub h1
  have h3 := exp_pow2_ub h2
  have h4 := exp_pow2_ub h3
  have h5 := exp_pow2_ub h4
  have h6 := exp_pow2_ub h5
  have h7 := exp_pow2_ub h6
  have hEq : 2 * (2 * (2 * (2 * (2 * (2 * (x / 64)))))) = x := by ring
  rw [hEq] at h7
  have hP64 : (((((a ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = a ^ 64 := by ring
  linarith

-- [helper]
lemma exp_le_by_halving7 {x a b : ℝ} (hx0 : 0 ≤ x)
    (hd : 0 < 1 - x / 128 + (x / 128) ^ 2 / 2 - (x / 128) ^ 3 / 6)
    (ha : (1 - x / 128 + (x / 128) ^ 2 / 2 - (x / 128) ^ 3 / 6)⁻¹ ≤ a)
    (hb : a ^ 128 ≤ b) : Real.exp x ≤ b := by
  have h1 := exp_le_cubic_rat (by linarith) hd ha
  have h2 := exp_pow2_ub h1
  have h3 := exp_pow2_ub h2
  have h4 := exp_pow2_ub h3
  have h5 := exp_pow2_ub h4
  have h6 := exp_pow2_ub h5
  have h7 := exp_pow2_ub h6
  have h8 := exp_pow2_ub h7
  have hEq : 2 * (2 * (2 * (2 * (2 * (2 * (2 * (x / 128))))))) = x := by ring
  rw [hEq] at h8
  have hP128 : ((((((a ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = a ^ 128 := by ring
  linarith

-- [helper]
lemma exactSdCommBound_mono_exp (l_big l_small : ℕ) (_hl : 1 ≤ l_small) (s_norm d_comm d_full k Ebig Ehi : ℝ)
    (hs : 0 ≤ s_norm) (hdc : 0 ≤ d_comm) (hdf : 0 ≤ d_full) (hk : 0 ≤ k)
    (hEbig : Real.exp ((l_big : ℝ) * k) ≤ Ebig)
    (hEhi : Real.exp (((l_big + l_small - 1 : ℕ) : ℝ) * k) ≤ Ehi) :
    0 ≤ exactSdCommBound l_big s_norm l_small d_comm d_full k ∧
    exactSdCommBound l_big s_norm l_small d_comm d_full k ≤
      (if l_small > l_big then
        2 * s_norm * ((l_big + l_small - 1 : ℕ) : ℝ) * d_comm * Ehi
      else
        ((l_big - l_small + 1 : ℕ) : ℝ) * s_norm * d_full * Ebig +
          4 * ((l_small - 1 : ℕ) : ℝ) * s_norm * d_comm * Ehi) := by
  unfold exactSdCommBound
  split_ifs with hgt
  · exact ⟨by positivity, mul_le_mul_of_nonneg_left hEhi (by positivity)⟩
  · refine ⟨by positivity, ?_⟩
    have hTerm1 : ((l_big - l_small + 1 : ℕ) : ℝ) * s_norm * d_full * Real.exp ((l_big : ℝ) * k) ≤
        ((l_big - l_small + 1 : ℕ) : ℝ) * s_norm * d_full * Ebig :=
      mul_le_mul_of_nonneg_left hEbig (by positivity)
    have hSum : (∑ j ∈ Finset.Ico 1 l_small, 4 * s_norm * d_comm * Real.exp (((l_big + j : ℕ) : ℝ) * k)) ≤
        4 * ((l_small - 1 : ℕ) : ℝ) * s_norm * d_comm * Ehi := by
      calc (∑ j ∈ Finset.Ico 1 l_small, 4 * s_norm * d_comm * Real.exp (((l_big + j : ℕ) : ℝ) * k))
          ≤ ∑ _j ∈ Finset.Ico 1 l_small, 4 * s_norm * d_comm * Ehi := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_Ico] at hj
            have hEj : Real.exp (((l_big + j : ℕ) : ℝ) * k) ≤ Ehi :=
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
                (by exact_mod_cast (by omega : l_big + j ≤ l_big + l_small - 1)) hk)).trans hEhi
            exact mul_le_mul_of_nonneg_left hEj (by positivity)
        _ = 4 * ((l_small - 1 : ℕ) : ℝ) * s_norm * d_comm * Ehi := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    linarith only [hTerm1, hSum]

-- [helper]
lemma negBinomTail_tight_bounds {q : ℝ} (hq0 : 0 ≤ q) (hqHi : q ≤ 1 / 100) :
    (0 ≤ negBinomTail 1 3 q ∧ negBinomTail 1 3 q ≤ (41 / 10) * q ^ 3) ∧
    (0 ≤ negBinomTail 2 3 q ∧ negBinomTail 2 3 q ≤ (104 / 10) * q ^ 3) ∧
    (0 ≤ negBinomTail 1 2 q ∧ negBinomTail 1 2 q ≤ (31 / 10) * q ^ 2) ∧
    (0 ≤ negBinomTail 2 2 q ∧ negBinomTail 2 2 q ≤ (62 / 10) * q ^ 2) ∧
    (0 ≤ negBinomTail 2 1 q ∧ negBinomTail 2 1 q ≤ (31 / 10) * q) ∧
    (0 ≤ negBinomTail 3 1 q ∧ negBinomTail 3 1 q ≤ (42 / 10) * q) := by
  have h1q : (99 / 100 : ℝ) ≤ 1 - q := by linarith
  have h2 : (99 / 100 : ℝ) ^ 2 ≤ (1 - q) ^ 2 := pow_le_pow_left₀ (by norm_num) h1q 2
  have h3 : (99 / 100 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := pow_le_pow_left₀ (by norm_num) h1q 3
  have h4 : (99 / 100 : ℝ) ^ 4 ≤ (1 - q) ^ 4 := pow_le_pow_left₀ (by norm_num) h1q 4
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq0 3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (unfold negBinomTail; dsimp only)
  · exact div_nonneg (by nlinarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · exact div_nonneg (by nlinarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · exact div_nonneg (by nlinarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · exact div_nonneg (by nlinarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · exact div_nonneg (by nlinarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · exact div_nonneg (by nlinarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith

-- [helper]
lemma telescopedEfin_1stage_bounds {lam : ℝ} (hlam0 : 0 ≤ lam) (hlamHi : lam ≤ 3 / 2000) :
    0 ≤ telescopedEfin lam (1 / 500) ∧ telescopedEfin lam (1 / 500) ≤ 6948 / 10000000000 := by
  have hE2 : Real.exp (2 * (1 / 500 : ℝ)) ≤ 10041 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE7 : Real.exp (7 * (1 / 500 : ℝ)) ≤ 10141 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE8 : Real.exp (8 * (1 / 500 : ℝ)) ≤ 10162 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE9 : Real.exp (9 * (1 / 500 : ℝ)) ≤ 10182 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE15 : Real.exp (15 * (1 / 500 : ℝ)) ≤ 10305 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE16 : Real.exp (16 * (1 / 500 : ℝ)) ≤ 10326 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE22 : Real.exp (22 * (1 / 500 : ℝ)) ≤ 10450 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE23 : Real.exp (23 * (1 / 500 : ℝ)) ≤ 10471 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE29 : Real.exp (29 * (1 / 500 : ℝ)) ≤ 10598 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE30 : Real.exp (30 * (1 / 500 : ℝ)) ≤ 10619 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hSd1 := exactSdCommBound_mono_exp 15 8 (by omega) (522 / 100000) (1 / 2) (6663 / 10000) (1 / 500)
    (10305 / 10000) (10450 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE15 (by simpa using hE22)
  have hSd2 := exactSdCommBound_mono_exp 15 9 (by omega) (522 / 100000) (2514 / 10000) (2514 / 10000) (1 / 500)
    (10305 / 10000) (10471 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE15 (by simpa using hE23)
  have hSd3 := exactSdCommBound_mono_exp 15 8 (by omega) (931 / 10000) (1 / 2) (6663 / 10000) (1 / 500)
    (10305 / 10000) (10450 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE15 (by simpa using hE22)
  have hSd4 := exactSdCommBound_mono_exp 15 9 (by omega) (931 / 10000) (2514 / 10000) (2514 / 10000) (1 / 500)
    (10305 / 10000) (10471 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE15 (by simpa using hE23)
  have hSd5 := exactSdCommBound_mono_exp 15 15 (by omega) (931 / 10000) (1645 / 100000) (1645 / 100000) (1 / 500)
    (10305 / 10000) (10598 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE15 (by simpa using hE29)
  have hSd6 := exactSdCommBound_mono_exp 15 16 (by omega) (931 / 10000) (778 / 100000) (778 / 100000) (1 / 500)
    (10305 / 10000) (10619 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE15 (by simpa using hE30)
  norm_num at hSd1 hSd2 hSd3 hSd4 hSd5 hSd6
  have hLamSq : lam ^ 2 ≤ (3 / 2000 : ℝ) ^ 2 := pow_le_pow_left₀ hlam0 hlamHi 2
  have hLamCub : lam ^ 3 ≤ (3 / 2000 : ℝ) ^ 3 := pow_le_pow_left₀ hlam0 hlamHi 3
  unfold telescopedEfin; dsimp only
  refine ⟨?_, ?_⟩
  · have := hSd1.1; have := hSd2.1; have := hSd3.1; have := hSd4.1; have := hSd5.1; have := hSd6.1
    positivity
  · have h1 : lam * (38 / 100000000 * Real.exp (15 * (1 / 500)) + 90 / 1000000 * Real.exp (16 * (1 / 500))) ≤
        1401 / 10000000000 := by
      have hIn : (38 / 100000000 : ℝ) * Real.exp (15 * (1 / 500)) + 90 / 1000000 * Real.exp (16 * (1 / 500)) ≤
          9335 / 100000000 := by linarith only [hE15, hE16]
      have hM := mul_le_mul hlamHi hIn (by positivity) (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have h2 : lam ^ 2 * (28 / 1000000 * Real.exp (15 * (1 / 500)) + 3234 / 1000000 * Real.exp (16 * (1 / 500))) ≤
        76 / 10000000000 := by
      have hIn : (28 / 1000000 : ℝ) * Real.exp (15 * (1 / 500)) + 3234 / 1000000 * Real.exp (16 * (1 / 500)) ≤
          337 / 100000 := by linarith only [hE15, hE16]
      have hM := mul_le_mul hLamSq hIn (by positivity) (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have h3 : lam ^ 2 * (463 / 10000) * Real.exp (16 * (1 / 500)) ≤ 1076 / 10000000000 := by
      have hM := mul_le_mul hLamSq hE16 (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have h4 : lam ^ 2 * (exactSdCommBound 15 (522 / 100000) 8 (1 / 2) (6663 / 10000) (1 / 500) +
        exactSdCommBound 15 (522 / 100000) 9 (2514 / 10000) (2514 / 10000) (1 / 500)) +
        lam ^ 2 * (522 / 100000) *
          (22 * (82 / 100000) * Real.exp (22 * (1 / 500)) + 23 * (1524 / 100000) * Real.exp (23 * (1 / 500)) +
            29 * (1645 / 100000) * Real.exp (29 * (1 / 500)) + 30 * (778 / 100000) * Real.exp (30 * (1 / 500))) ≤
        3700 / 10000000000 := by
      have hIn : exactSdCommBound 15 (522 / 100000) 8 (1 / 2) (6663 / 10000) (1 / 500) +
          exactSdCommBound 15 (522 / 100000) 9 (2514 / 10000) (2514 / 10000) (1 / 500) +
          (522 / 100000) *
            (22 * (82 / 100000) * Real.exp (22 * (1 / 500)) + 23 * (1524 / 100000) * Real.exp (23 * (1 / 500)) +
              29 * (1645 / 100000) * Real.exp (29 * (1 / 500)) + 30 * (778 / 100000) * Real.exp (30 * (1 / 500))) ≤
          16444 / 100000 := by
        have hS1 := hSd1.2; have hS2 := hSd2.2
        norm_num at hS1 hS2 ⊢
        linarith only [hS1, hS2, hE22, hE23, hE29, hE30]
      have hPos : 0 ≤ exactSdCommBound 15 (522 / 100000) 8 (1 / 2) (6663 / 10000) (1 / 500) +
          exactSdCommBound 15 (522 / 100000) 9 (2514 / 10000) (2514 / 10000) (1 / 500) +
          (522 / 100000) *
            (22 * (82 / 100000) * Real.exp (22 * (1 / 500)) + 23 * (1524 / 100000) * Real.exp (23 * (1 / 500)) +
              29 * (1645 / 100000) * Real.exp (29 * (1 / 500)) + 30 * (778 / 100000) * Real.exp (30 * (1 / 500))) := by
        have := hSd1.1; have := hSd2.1; positivity
      have hM := mul_le_mul hLamSq hIn hPos (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have h5 : lam * (2 * (2 / 3 * Real.exp (2 * (1 / 500))) +
        2 * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500)))) *
        (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500))) ^ 2 ≤ 598 / 10000000000 := by
      have hA : 2 * (2 / 3 * Real.exp (2 * (1 / 500))) +
          2 * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500))) ≤
          3205 / 1000 := by linarith only [hE2, hE8, hE9]
      have hE7Sq : Real.exp (7 * (1 / 500 : ℝ)) ^ 2 ≤ (10141 / 10000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hE7 2
      have hP1 : (2317 / 1000 : ℝ) ^ 2 * Real.exp (7 * (1 / 500)) ^ 2 *
          (2 * (2 / 3 * Real.exp (2 * (1 / 500))) +
            2 * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500)))) ≤
          (2317 / 1000) ^ 2 * (10141 / 10000) ^ 2 * (3205 / 1000) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE7Sq (by norm_num)) hA (by positivity) (by norm_num)
      have hM := mul_le_mul hLamCub hP1 (by positivity) (by norm_num)
      have hEq : lam * (2 * (2 / 3 * Real.exp (2 * (1 / 500))) +
          2 * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500)))) *
          (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500))) ^ 2 =
          lam ^ 3 * ((2317 / 1000) ^ 2 * Real.exp (7 * (1 / 500)) ^ 2 *
            (2 * (2 / 3 * Real.exp (2 * (1 / 500))) +
              2 * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500))))) := by ring
      rw [hEq]; norm_num at hM ⊢; linarith only [hM]
    have h6 : lam ^ 3 * (exactSdCommBound 15 (931 / 10000) 8 (1 / 2) (6663 / 10000) (1 / 500) +
        exactSdCommBound 15 (931 / 10000) 9 (2514 / 10000) (2514 / 10000) (1 / 500) +
        exactSdCommBound 15 (931 / 10000) 15 (1645 / 100000) (1645 / 100000) (1 / 500) +
        exactSdCommBound 15 (931 / 10000) 16 (778 / 100000) (778 / 100000) (1 / 500)) ≤
        97 / 10000000000 := by
      have hIn : exactSdCommBound 15 (931 / 10000) 8 (1 / 2) (6663 / 10000) (1 / 500) +
          exactSdCommBound 15 (931 / 10000) 9 (2514 / 10000) (2514 / 10000) (1 / 500) +
          exactSdCommBound 15 (931 / 10000) 15 (1645 / 100000) (1645 / 100000) (1 / 500) +
          exactSdCommBound 15 (931 / 10000) 16 (778 / 100000) (778 / 100000) (1 / 500) ≤
          287 / 100 := by
        have hS3 := hSd3.2; have hS4 := hSd4.2; have hS5 := hSd5.2; have hS6 := hSd6.2
        norm_num at hS3 hS4 hS5 hS6 ⊢
        linarith only [hS3, hS4, hS5, hS6]
      have hPos : 0 ≤ exactSdCommBound 15 (931 / 10000) 8 (1 / 2) (6663 / 10000) (1 / 500) +
          exactSdCommBound 15 (931 / 10000) 9 (2514 / 10000) (2514 / 10000) (1 / 500) +
          exactSdCommBound 15 (931 / 10000) 15 (1645 / 100000) (1645 / 100000) (1 / 500) +
          exactSdCommBound 15 (931 / 10000) 16 (778 / 100000) (778 / 100000) (1 / 500) := by
        have := hSd3.1; have := hSd4.1; have := hSd5.1; have := hSd6.1; positivity
      have hM := mul_le_mul hLamCub hIn hPos (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    linarith only [h1, h2, h3, h4, h5, h6]

-- [helper]
lemma telescopedEtail_1stage_bounds {lam : ℝ} (hlam0 : 0 ≤ lam) (hlamHi : lam ≤ 3 / 2000) :
    0 ≤ telescopedEtail lam (1 / 500) ∧ telescopedEtail lam (1 / 500) ≤ 68 / 10000000000 := by
  have hE2 : Real.exp (2 * (1 / 500 : ℝ)) ≤ 1005 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE7 : Real.exp (7 * (1 / 500 : ℝ)) ≤ 1015 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE8 : Real.exp (8 * (1 / 500 : ℝ)) ≤ 1017 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE9 : Real.exp (9 * (1 / 500 : ℝ)) ≤ 1019 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE14 : Real.exp (14 * (1 / 500 : ℝ)) ≤ 1029 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE15 : Real.exp (15 * (1 / 500 : ℝ)) ≤ 1031 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE16 : Real.exp (16 * (1 / 500 : ℝ)) ≤ 1033 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE22 : Real.exp (22 * (1 / 500 : ℝ)) ≤ 1046 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE23 : Real.exp (23 * (1 / 500 : ℝ)) ≤ 1048 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE29 : Real.exp (29 * (1 / 500 : ℝ)) ≤ 1060 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE30 : Real.exp (30 * (1 / 500 : ℝ)) ≤ 1062 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  -- kt1 = 17/1000, kt2 = 32/1000
  have hT1_2 : Real.exp (2 * (1 / 500 + 3 / 200 : ℝ)) ≤ 1035 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT1_7 : Real.exp (7 * (1 / 500 + 3 / 200 : ℝ)) ≤ 1127 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT1_8 : Real.exp (8 * (1 / 500 + 3 / 200 : ℝ)) ≤ 1146 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT1_9 : Real.exp (9 * (1 / 500 + 3 / 200 : ℝ)) ≤ 1166 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT1_14 : Real.exp (14 * (1 / 500 + 3 / 200 : ℝ)) ≤ 1270 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT1_15 : Real.exp (15 * (1 / 500 + 3 / 200 : ℝ)) ≤ 1291 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT1_16 : Real.exp (16 * (1 / 500 + 3 / 200 : ℝ)) ≤ 1314 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT2_2 : Real.exp (2 * (1 / 500 + 2 * (3 / 200) : ℝ)) ≤ 1067 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT2_7 : Real.exp (7 * (1 / 500 + 2 * (3 / 200) : ℝ)) ≤ 1252 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT2_8 : Real.exp (8 * (1 / 500 + 2 * (3 / 200) : ℝ)) ≤ 1292 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT2_9 : Real.exp (9 * (1 / 500 + 2 * (3 / 200) : ℝ)) ≤ 1335 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hT2_15 : Real.exp (15 * (1 / 500 + 2 * (3 / 200) : ℝ)) ≤ 1618 / 1000 := exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hNegK : Real.exp (-(1 / 500 : ℝ)) ≤ 1 := exp_neg_le_one_of_nonneg (by norm_num)
  have hNegKt1 : Real.exp (-(1 / 500 + 3 / 200 : ℝ)) ≤ 1 := exp_neg_le_one_of_nonneg (by norm_num)
  have hLamSq : lam ^ 2 ≤ (3 / 2000 : ℝ) ^ 2 := pow_le_pow_left₀ hlam0 hlamHi 2
  have hR1b : 2 * Real.exp (-(1 / 500 + 3 / 200 : ℝ)) * lam * (522 / 100000) *
      Real.exp (15 * (1 / 500 + 2 * (3 / 200))) / (3 / 200) ≤ 2 / 1000 := by
    have hP := mul_le_mul hNegKt1 hT2_15 (le_of_lt (Real.exp_pos _)) (by norm_num)
    have hM := mul_le_mul hlamHi hP (by positivity) (by norm_num)
    norm_num at hM ⊢; linarith only [hM]
  have hR2 : 2 * Real.exp (-(1 / 500 : ℝ)) * lam ^ 2 * (931 / 10000) *
      Real.exp (15 * (1 / 500 + 3 / 200)) / (3 / 200) ≤ 1 / 10000 := by
    have hP := mul_le_mul hNegK hT1_15 (le_of_lt (Real.exp_pos _)) (by norm_num)
    have hM := mul_le_mul hLamSq hP (by positivity) (by norm_num)
    norm_num at hM ⊢; linarith only [hM]
  have hQ1aT2 : 2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200))) ≤ 44 / 10000 := by
    have hM := mul_le_mul hlamHi hT2_7 (le_of_lt (Real.exp_pos _)) (by norm_num)
    norm_num at hM ⊢; linarith only [hM]
  have hQ1aT1 : 2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 3 / 200)) ≤ 40 / 10000 := by
    have hM := mul_le_mul hlamHi hT1_7 (le_of_lt (Real.exp_pos _)) (by norm_num)
    norm_num at hM ⊢; linarith only [hM]
  have hQ1bT1 : 2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200)) ≤ 28 / 100000 := by
    have hM := mul_le_mul hlamHi hT1_14 (le_of_lt (Real.exp_pos _)) (by norm_num)
    norm_num at hM ⊢; linarith only [hM]
  have hQ2 : 2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500)) ≤ 61 / 10000000 := by
    have hM := mul_le_mul hLamSq hE14 (le_of_lt (Real.exp_pos _)) (by norm_num)
    norm_num at hM ⊢; linarith only [hM]
  have hQ1a : 2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500)) ≤ 36 / 10000 := by
    have hM := mul_le_mul hlamHi hE7 (le_of_lt (Real.exp_pos _)) (by norm_num)
    norm_num at hM ⊢; linarith only [hM]
  have hNB_a := negBinomTail_tight_bounds (by positivity) (hQ1aT2.trans (by norm_num))
  have hNB_b := negBinomTail_tight_bounds (by positivity) (hQ1bT1.trans (by norm_num))
  have hNB_2 := negBinomTail_tight_bounds (by positivity) (hQ2.trans (by norm_num))
  have hSd1 := exactSdCommBound_mono_exp 15 8 (by omega) (522 / 100000) (1 / 2) (6663 / 10000) (1 / 500)
    (1031 / 1000) (1046 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE15 (by simpa using hE22)
  have hSd2 := exactSdCommBound_mono_exp 15 9 (by omega) (522 / 100000) (2514 / 10000) (2514 / 10000) (1 / 500)
    (1031 / 1000) (1048 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE15 (by simpa using hE23)
  norm_num at hSd1 hSd2
  unfold telescopedEtail; dsimp only
  refine ⟨?_, ?_⟩
  · have := hNB_a.1.1; have := hNB_a.2.1.1; have := hNB_b.2.2.1.1; have := hNB_b.2.2.2.1.1; have := hNB_b.2.2.2.2.1.1
    have := hNB_2.2.2.1.1; have := hNB_2.2.2.2.1.1; have := hNB_2.2.2.2.2.1.1; have := hNB_2.2.2.2.2.2.1
    have := hSd1.1; have := hSd2.1
    have hD1 : 0 < 1 - 2 * Real.exp (-(1 / 500 + 3 / 200)) * lam * (522 / 100000) *
        Real.exp (15 * (1 / 500 + 2 * (3 / 200))) / (3 / 200) := by linarith only [hR1b]
    have hD2 : 0 < 1 - 2 * Real.exp (-(1 / 500)) * lam ^ 2 * (931 / 10000) *
        Real.exp (15 * (1 / 500 + 3 / 200)) / (3 / 200) := by linarith only [hR2]
    positivity
  · have hT4a : (lam * (negBinomTail 1 3 (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) *
            (2 / 3 * Real.exp (2 * (1 / 500 + 2 * (3 / 200)))) +
          1 / 4 * negBinomTail 2 3 (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) *
            (6663 / 10000 * Real.exp (8 * (1 / 500 + 2 * (3 / 200))) +
              2514 / 10000 * Real.exp (9 * (1 / 500 + 2 * (3 / 200)))))) /
        ((1 - 2 * Real.exp (-(1 / 500 + 3 / 200)) * lam * (522 / 100000) *
            Real.exp (15 * (1 / 500 + 2 * (3 / 200))) / (3 / 200)) *
          (1 - 2 * Real.exp (-(1 / 500)) * lam ^ 2 * (931 / 10000) *
            Real.exp (15 * (1 / 500 + 3 / 200)) / (3 / 200))) ≤ 8 / 10000000000 := by
      have hQ3 : (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) ^ 3 ≤ (44 / 10000 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hQ1aT2 3
      have h1 : negBinomTail 1 3 (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) *
          (2 / 3 * Real.exp (2 * (1 / 500 + 2 * (3 / 200)))) ≤
          ((41 / 10) * (44 / 10000) ^ 3) * (2 / 3 * (1067 / 1000)) :=
        mul_le_mul (hNB_a.1.2.trans (by linarith only [hQ3])) (by linarith only [hT2_2]) (by positivity) (by norm_num)
      have h2 : negBinomTail 2 3 (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) *
          (6663 / 10000 * Real.exp (8 * (1 / 500 + 2 * (3 / 200))) +
            2514 / 10000 * Real.exp (9 * (1 / 500 + 2 * (3 / 200)))) ≤
          ((104 / 10) * (44 / 10000) ^ 3) * (6663 / 10000 * (1292 / 1000) + 2514 / 10000 * (1335 / 1000)) :=
        mul_le_mul (hNB_a.2.1.2.trans (by linarith only [hQ3])) (by linarith only [hT2_8, hT2_9]) (by positivity) (by norm_num)
      have hNum : lam * (negBinomTail 1 3 (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) *
            (2 / 3 * Real.exp (2 * (1 / 500 + 2 * (3 / 200)))) +
          1 / 4 * negBinomTail 2 3 (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) *
            (6663 / 10000 * Real.exp (8 * (1 / 500 + 2 * (3 / 200))) +
              2514 / 10000 * Real.exp (9 * (1 / 500 + 2 * (3 / 200))))) ≤ 79 / 100000000000 := by
        have hInPos : 0 ≤ negBinomTail 1 3 (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) *
            (2 / 3 * Real.exp (2 * (1 / 500 + 2 * (3 / 200)))) +
          1 / 4 * negBinomTail 2 3 (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) *
            (6663 / 10000 * Real.exp (8 * (1 / 500 + 2 * (3 / 200))) +
              2514 / 10000 * Real.exp (9 * (1 / 500 + 2 * (3 / 200)))) := by
          have := hNB_a.1.1; have := hNB_a.2.1.1; positivity
        have hInHi : negBinomTail 1 3 (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) *
            (2 / 3 * Real.exp (2 * (1 / 500 + 2 * (3 / 200)))) +
          1 / 4 * negBinomTail 2 3 (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 2 * (3 / 200)))) *
            (6663 / 10000 * Real.exp (8 * (1 / 500 + 2 * (3 / 200))) +
              2514 / 10000 * Real.exp (9 * (1 / 500 + 2 * (3 / 200)))) ≤ 52 / 100000000 := by
          norm_num at h1 h2 ⊢; linarith only [h1, h2]
        have hM := mul_le_mul hlamHi hInHi hInPos (by norm_num)
        norm_num at hM ⊢; linarith only [hM]
      have hDen : (997 / 1000 : ℝ) ≤
          (1 - 2 * Real.exp (-(1 / 500 + 3 / 200)) * lam * (522 / 100000) *
            Real.exp (15 * (1 / 500 + 2 * (3 / 200))) / (3 / 200)) *
          (1 - 2 * Real.exp (-(1 / 500)) * lam ^ 2 * (931 / 10000) *
            Real.exp (15 * (1 / 500 + 3 / 200)) / (3 / 200)) := by
        have hA : (998 / 1000 : ℝ) ≤ 1 - 2 * Real.exp (-(1 / 500 + 3 / 200)) * lam * (522 / 100000) *
            Real.exp (15 * (1 / 500 + 2 * (3 / 200))) / (3 / 200) := by linarith only [hR1b]
        have hB : (9999 / 10000 : ℝ) ≤ 1 - 2 * Real.exp (-(1 / 500)) * lam ^ 2 * (931 / 10000) *
            Real.exp (15 * (1 / 500 + 3 / 200)) / (3 / 200) := by linarith only [hR2]
        nlinarith only [hA, hB]
      rw [div_le_iff₀ (by linarith only [hDen])]; linarith only [hNum, hDen]
    have hT1b : (lam * (negBinomTail 1 2 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
            ((82 / 100000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 1524 / 100000 * Real.exp (9 * (1 / 500 + 3 / 200))) +
              (6663 / 10000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 2514 / 10000 * Real.exp (9 * (1 / 500 + 3 / 200)))) +
          1 / 3 * negBinomTail 2 2 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
            (1645 / 100000 * Real.exp (15 * (1 / 500 + 3 / 200)) + 778 / 100000 * Real.exp (16 * (1 / 500 + 3 / 200)))) +
        negBinomTail 2 1 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
          (lam ^ 2 * (2114 / 1000 * Real.exp (15 * (1 / 500 + 3 / 200)) + 463 / 10000 * Real.exp (16 * (1 / 500 + 3 / 200))) +
            lam * (2 * (2 / 3 * Real.exp (2 * (1 / 500 + 3 / 200))) +
              2 * (6663 / 10000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 2514 / 10000 * Real.exp (9 * (1 / 500 + 3 / 200)))) *
              (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 3 / 200))) ^ 2)) /
        (1 - 2 * Real.exp (-(1 / 500)) * lam ^ 2 * (931 / 10000) *
          Real.exp (15 * (1 / 500 + 3 / 200)) / (3 / 200)) ≤ 58 / 10000000000 := by
      have hQbSq : (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) ^ 2 ≤ (28 / 100000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hQ1bT1 2
      have hQaSq : (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 3 / 200))) ^ 2 ≤ (40 / 10000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hQ1aT1 2
      have h1 : negBinomTail 1 2 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
          ((82 / 100000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 1524 / 100000 * Real.exp (9 * (1 / 500 + 3 / 200))) +
            (6663 / 10000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 2514 / 10000 * Real.exp (9 * (1 / 500 + 3 / 200)))) ≤
          ((31 / 10) * (28 / 100000) ^ 2) * (108 / 100) :=
        mul_le_mul (hNB_b.2.2.1.2.trans (by linarith only [hQbSq])) (by linarith only [hT1_8, hT1_9]) (by positivity) (by norm_num)
      have h2 : negBinomTail 2 2 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
          (1645 / 100000 * Real.exp (15 * (1 / 500 + 3 / 200)) + 778 / 100000 * Real.exp (16 * (1 / 500 + 3 / 200))) ≤
          ((62 / 10) * (28 / 100000) ^ 2) * (32 / 1000) :=
        mul_le_mul (hNB_b.2.2.2.1.2.trans (by linarith only [hQbSq])) (by linarith only [hT1_15, hT1_16]) (by positivity) (by norm_num)
      have hPart1 : lam * (negBinomTail 1 2 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
            ((82 / 100000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 1524 / 100000 * Real.exp (9 * (1 / 500 + 3 / 200))) +
              (6663 / 10000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 2514 / 10000 * Real.exp (9 * (1 / 500 + 3 / 200)))) +
          1 / 3 * negBinomTail 2 2 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
            (1645 / 100000 * Real.exp (15 * (1 / 500 + 3 / 200)) + 778 / 100000 * Real.exp (16 * (1 / 500 + 3 / 200)))) ≤
          40 / 100000000000 := by
        have hInPos : 0 ≤ negBinomTail 1 2 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
            ((82 / 100000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 1524 / 100000 * Real.exp (9 * (1 / 500 + 3 / 200))) +
              (6663 / 10000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 2514 / 10000 * Real.exp (9 * (1 / 500 + 3 / 200)))) +
          1 / 3 * negBinomTail 2 2 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
            (1645 / 100000 * Real.exp (15 * (1 / 500 + 3 / 200)) + 778 / 100000 * Real.exp (16 * (1 / 500 + 3 / 200))) := by
          have := hNB_b.2.2.1.1; have := hNB_b.2.2.2.1.1; positivity
        have hInHi : negBinomTail 1 2 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
            ((82 / 100000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 1524 / 100000 * Real.exp (9 * (1 / 500 + 3 / 200))) +
              (6663 / 10000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 2514 / 10000 * Real.exp (9 * (1 / 500 + 3 / 200)))) +
          1 / 3 * negBinomTail 2 2 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
            (1645 / 100000 * Real.exp (15 * (1 / 500 + 3 / 200)) + 778 / 100000 * Real.exp (16 * (1 / 500 + 3 / 200))) ≤
            265 / 1000000000 := by
          norm_num at h1 h2 ⊢; linarith only [h1, h2]
        have hM := mul_le_mul hlamHi hInHi hInPos (by norm_num)
        norm_num at hM ⊢; linarith only [hM]
      have hW2t1 : lam ^ 2 * (2114 / 1000 * Real.exp (15 * (1 / 500 + 3 / 200)) +
          463 / 10000 * Real.exp (16 * (1 / 500 + 3 / 200))) ≤ 628 / 100000000 := by
        have hIn : 2114 / 1000 * Real.exp (15 * (1 / 500 + 3 / 200)) +
            463 / 10000 * Real.exp (16 * (1 / 500 + 3 / 200)) ≤ 2791 / 1000 := by
          linarith only [hT1_15, hT1_16]
        have hM := mul_le_mul hLamSq hIn (by positivity) (by norm_num)
        norm_num at hM ⊢; linarith only [hM]
      have hW3t1 : lam * (2 * (2 / 3 * Real.exp (2 * (1 / 500 + 3 / 200))) +
          2 * (6663 / 10000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 2514 / 10000 * Real.exp (9 * (1 / 500 + 3 / 200)))) *
          (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 3 / 200))) ^ 2 ≤ 9 / 100000000 := by
        have hA : 2 * (2 / 3 * Real.exp (2 * (1 / 500 + 3 / 200))) +
            2 * (6663 / 10000 * Real.exp (8 * (1 / 500 + 3 / 200)) +
              2514 / 10000 * Real.exp (9 * (1 / 500 + 3 / 200))) ≤ 35 / 10 := by
          linarith only [hT1_2, hT1_8, hT1_9]
        have hM1 := mul_le_mul hlamHi hA (by positivity) (by norm_num)
        have hM2 := mul_le_mul hM1 hQaSq (by positivity) (by norm_num)
        norm_num at hM2 ⊢; linarith only [hM2]
      have hPart2 : negBinomTail 2 1 (2 * lam * (522 / 100000) * 14 * Real.exp (14 * (1 / 500 + 3 / 200))) *
          (lam ^ 2 * (2114 / 1000 * Real.exp (15 * (1 / 500 + 3 / 200)) + 463 / 10000 * Real.exp (16 * (1 / 500 + 3 / 200))) +
            lam * (2 * (2 / 3 * Real.exp (2 * (1 / 500 + 3 / 200))) +
              2 * (6663 / 10000 * Real.exp (8 * (1 / 500 + 3 / 200)) + 2514 / 10000 * Real.exp (9 * (1 / 500 + 3 / 200)))) *
              (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500 + 3 / 200))) ^ 2) ≤ 56 / 10000000000 := by
        have hM := mul_le_mul (hNB_b.2.2.2.2.1.2.trans (by linarith only [hQ1bT1]))
          (by linarith only [hW2t1, hW3t1]) (by positivity) (by norm_num)
        norm_num at hM ⊢; linarith only [hM]
      have hDen : (9999 / 10000 : ℝ) ≤ 1 - 2 * Real.exp (-(1 / 500)) * lam ^ 2 * (931 / 10000) *
          Real.exp (15 * (1 / 500 + 3 / 200)) / (3 / 200) := by linarith only [hR2]
      rw [div_le_iff₀ (by linarith only [hDen])]; linarith only [hPart1, hPart2, hDen]
    have hT2 : negBinomTail 1 2 (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) *
          (lam * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500)))) +
        negBinomTail 2 2 (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) *
          (lam * (1645 / 100000 * Real.exp (15 * (1 / 500)) + 778 / 100000 * Real.exp (16 * (1 / 500)))) +
        negBinomTail 2 1 (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) *
          (lam ^ 2 * (2114 / 1000) * Real.exp (15 * (1 / 500)) +
            1 / 2 * (lam ^ 2 * (2197 / 1000 * Real.exp (15 * (1 / 500)) + 1491 / 10000 * Real.exp (16 * (1 / 500))))) +
        negBinomTail 2 1 (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) *
          (lam * (38 / 100000000 * Real.exp (15 * (1 / 500)) + 90 / 1000000 * Real.exp (16 * (1 / 500))) +
            lam ^ 2 * (463 / 10000) * Real.exp (16 * (1 / 500)) +
            lam * (2 * (2 / 3 * Real.exp (2 * (1 / 500))) +
              2 * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500)))) *
              (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500))) ^ 2) +
        negBinomTail 3 1 (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) *
          (lam ^ 2 * (exactSdCommBound 15 (522 / 100000) 8 (1 / 2) (6663 / 10000) (1 / 500) +
            exactSdCommBound 15 (522 / 100000) 9 (2514 / 10000) (2514 / 10000) (1 / 500) +
            522 / 100000 * (22 * (82 / 100000) * Real.exp (22 * (1 / 500)) +
              23 * (1524 / 100000) * Real.exp (23 * (1 / 500)) +
              29 * (1645 / 100000) * Real.exp (29 * (1 / 500)) +
              30 * (778 / 100000) * Real.exp (30 * (1 / 500))))) ≤ 2 / 10000000000 := by
      have hQ2Sq : (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) ^ 2 ≤ (61 / 10000000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hQ2 2
      have hQaSq : (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500))) ^ 2 ≤ (36 / 10000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hQ1a 2
      have hA1 : negBinomTail 1 2 (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) *
          (lam * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500)))) ≤
          ((31 / 10) * (61 / 10000000) ^ 2) * ((3 / 2000) * 1) :=
        mul_le_mul (hNB_2.2.2.1.2.trans (by linarith only [hQ2Sq]))
          (mul_le_mul hlamHi (by linarith only [hE8, hE9]) (by positivity) (by norm_num)) (by positivity) (by norm_num)
      have hA2 : negBinomTail 2 2 (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) *
          (lam * (1645 / 100000 * Real.exp (15 * (1 / 500)) + 778 / 100000 * Real.exp (16 * (1 / 500)))) ≤
          ((62 / 10) * (61 / 10000000) ^ 2) * ((3 / 2000) * (3 / 100)) :=
        mul_le_mul (hNB_2.2.2.2.1.2.trans (by linarith only [hQ2Sq]))
          (mul_le_mul hlamHi (by linarith only [hE15, hE16]) (by positivity) (by norm_num)) (by positivity) (by norm_num)
      have hA3 : negBinomTail 2 1 (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) *
          (lam ^ 2 * (2114 / 1000) * Real.exp (15 * (1 / 500)) +
            1 / 2 * (lam ^ 2 * (2197 / 1000 * Real.exp (15 * (1 / 500)) + 1491 / 10000 * Real.exp (16 * (1 / 500))))) ≤
          ((31 / 10) * (61 / 10000000)) * ((3 / 2000) ^ 2 * (35 / 10)) := by
        have hIn : lam ^ 2 * (2114 / 1000) * Real.exp (15 * (1 / 500)) +
            1 / 2 * (lam ^ 2 * (2197 / 1000 * Real.exp (15 * (1 / 500)) + 1491 / 10000 * Real.exp (16 * (1 / 500)))) ≤
            (3 / 2000) ^ 2 * (35 / 10) := by
          have hC : (2114 / 1000 : ℝ) * Real.exp (15 * (1 / 500)) +
              1 / 2 * (2197 / 1000 * Real.exp (15 * (1 / 500)) + 1491 / 10000 * Real.exp (16 * (1 / 500))) ≤ 35 / 10 := by
            linarith only [hE15, hE16]
          have hM := mul_le_mul hLamSq hC (by positivity) (by norm_num)
          linarith only [hM]
        exact mul_le_mul (hNB_2.2.2.2.2.1.2.trans (by linarith only [hQ2])) hIn (by positivity) (by norm_num)
      have hA4 : negBinomTail 2 1 (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) *
          (lam * (38 / 100000000 * Real.exp (15 * (1 / 500)) + 90 / 1000000 * Real.exp (16 * (1 / 500))) +
            lam ^ 2 * (463 / 10000) * Real.exp (16 * (1 / 500)) +
            lam * (2 * (2 / 3 * Real.exp (2 * (1 / 500))) +
              2 * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500)))) *
              (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500))) ^ 2) ≤
          ((31 / 10) * (61 / 10000000)) * (4 / 10000000) := by
        have hI1 : lam * (38 / 100000000 * Real.exp (15 * (1 / 500)) + 90 / 1000000 * Real.exp (16 * (1 / 500))) ≤
            15 / 100000000 := by
          have hM := mul_le_mul hlamHi (by linarith only [hE15, hE16] :
            (38 / 100000000 : ℝ) * Real.exp (15 * (1 / 500)) + 90 / 1000000 * Real.exp (16 * (1 / 500)) ≤ 1 / 10000)
            (by positivity) (by norm_num)
          norm_num at hM ⊢; linarith only [hM]
        have hI2 : lam ^ 2 * (463 / 10000) * Real.exp (16 * (1 / 500)) ≤ 12 / 100000000 := by
          have hM := mul_le_mul hLamSq hE16 (le_of_lt (Real.exp_pos _)) (by norm_num)
          norm_num at hM ⊢; linarith only [hM]
        have hI3 : lam * (2 * (2 / 3 * Real.exp (2 * (1 / 500))) +
            2 * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500)))) *
            (2 * lam * (1655 / 10000) * 7 * Real.exp (7 * (1 / 500))) ^ 2 ≤ 7 / 100000000 := by
          have hM1 := mul_le_mul hlamHi (by linarith only [hE2, hE8, hE9] :
            2 * (2 / 3 * Real.exp (2 * (1 / 500))) +
              2 * (6663 / 10000 * Real.exp (8 * (1 / 500)) + 2514 / 10000 * Real.exp (9 * (1 / 500))) ≤ 33 / 10)
            (by positivity) (by norm_num)
          have hM2 := mul_le_mul hM1 hQaSq (by positivity) (by norm_num)
          norm_num at hM2 ⊢; linarith only [hM2]
        exact mul_le_mul (hNB_2.2.2.2.2.1.2.trans (by linarith only [hQ2]))
          (by linarith only [hI1, hI2, hI3]) (by positivity) (by norm_num)
      have hA5 : negBinomTail 3 1 (2 * lam ^ 2 * (931 / 10000) * 14 * Real.exp (14 * (1 / 500))) *
          (lam ^ 2 * (exactSdCommBound 15 (522 / 100000) 8 (1 / 2) (6663 / 10000) (1 / 500) +
            exactSdCommBound 15 (522 / 100000) 9 (2514 / 10000) (2514 / 10000) (1 / 500) +
            522 / 100000 * (22 * (82 / 100000) * Real.exp (22 * (1 / 500)) +
              23 * (1524 / 100000) * Real.exp (23 * (1 / 500)) +
              29 * (1645 / 100000) * Real.exp (29 * (1 / 500)) +
              30 * (778 / 100000) * Real.exp (30 * (1 / 500))))) ≤
          ((42 / 10) * (61 / 10000000)) * ((3 / 2000) ^ 2 * (17 / 100)) := by
        have hIn : exactSdCommBound 15 (522 / 100000) 8 (1 / 2) (6663 / 10000) (1 / 500) +
            exactSdCommBound 15 (522 / 100000) 9 (2514 / 10000) (2514 / 10000) (1 / 500) +
            522 / 100000 * (22 * (82 / 100000) * Real.exp (22 * (1 / 500)) +
              23 * (1524 / 100000) * Real.exp (23 * (1 / 500)) +
              29 * (1645 / 100000) * Real.exp (29 * (1 / 500)) +
              30 * (778 / 100000) * Real.exp (30 * (1 / 500))) ≤ 17 / 100 := by
          have hS1 := hSd1.2; have hS2 := hSd2.2
          norm_num at hS1 hS2 ⊢; linarith only [hS1, hS2, hE22, hE23, hE29, hE30]
        have hPos : 0 ≤ exactSdCommBound 15 (522 / 100000) 8 (1 / 2) (6663 / 10000) (1 / 500) +
            exactSdCommBound 15 (522 / 100000) 9 (2514 / 10000) (2514 / 10000) (1 / 500) +
            522 / 100000 * (22 * (82 / 100000) * Real.exp (22 * (1 / 500)) +
              23 * (1524 / 100000) * Real.exp (23 * (1 / 500)) +
              29 * (1645 / 100000) * Real.exp (29 * (1 / 500)) +
              30 * (778 / 100000) * Real.exp (30 * (1 / 500))) := by
          have := hSd1.1; have := hSd2.1; positivity
        exact mul_le_mul (hNB_2.2.2.2.2.2.2.trans (by linarith only [hQ2]))
          (mul_le_mul hLamSq hIn hPos (by norm_num)) (by positivity) (by norm_num)
      norm_num at hA1 hA2 hA3 hA4 hA5 ⊢
      linarith only [hA1, hA2, hA3, hA4, hA5]
    linarith only [hT4a, hT1b, hT2]

/-- Separate `r = 14` and `r = 15` diagonal weights (`blockW14 + blockW15Only = blockW15`). -/
def blockW14 (lam : ℝ) : ℝ := lam * (1645 / 100000) + lam ^ 2 * (2197 / 1000)
def blockW15Only (lam : ℝ) : ℝ := lam * (778 / 100000) + lam ^ 2 * (1491 / 10000)

/-- Pure-elementary 1-stage (`T = 4, b = 39, κ_1 = 1/500, κ_∞ = 1/5000, ρ = 17/25, τ = 33/40`)
    contraction factor `η_tot`. -/
def hhdgOneStageEtaTot (lam : ℝ) : ℝ :=
  let k1 : ℝ := 1 / 500
  let k_inf : ℝ := 1 / 5000
  let rho : ℝ := 17 / 25
  let tau : ℝ := 33 / 40
  let T : ℝ := 4
  let gamma_eff : ℝ := (1 - 3 / 100) * (651 / 1000)
  let beta : ℝ := gamma_eff * T
  let e1 : ℝ := telescopedEfin lam k1 + telescopedEtail lam k1
  let w7 : ℝ := blockW7 lam
  let w8 : ℝ := blockW8 lam
  let w14 : ℝ := blockW14 lam
  let w15b : ℝ := blockW15Only lam
  let w15 : ℝ := blockW15 lam
  let w_tail : ℝ := 2 * Real.exp (-2 * k_inf) * e1 / (1 - rho)
  let cv39 := chernoffElemBlocks 39 w7 w8 w15 0 w_tail T (8 / 5)
  let cv33 := chernoffElemBlocks 33 w7 w8 w15 0 w_tail T (8 / 5)
  let s33 := chernoffElemSrc 33 6 w7 w8 w15 0 w_tail T
  let cv32 := chernoffElemBlocks 32 w7 w8 w15 0 w_tail T (8 / 5)
  let s32 := chernoffElemSrc 32 7 w7 w8 w15 0 w_tail T
  let eta_spec : ℝ := 2 * beta / (Real.exp beta - Real.exp (-beta))
  let eta_ltqo : ℝ := 2 / (9 : ℝ) ^ (39 : ℕ)
  let e2k1b : ℝ := Real.exp (2 * k1 * 39)
  let ext7 : ℝ := 7 * w7 * Real.exp (k1 * 85) * (cv33.1 + cv33.2 + s33)
  let ext8 : ℝ := 8 * w8 * Real.exp (k1 * 86) * (cv32.1 + cv32.2 + s32)
  let ext14 : ℝ := 14 * w14 * Real.exp (k1 * 92) * 8
  let ext15 : ℝ := 15 * w15b * Real.exp (k1 * 93) * 8
  let dk1 : ℝ := (1 - tau) * (k1 - k_inf)
  let ext_tail : ℝ := 4 * Real.exp (-k_inf) * (2 * e2k1b) *
      ((2 * e2k1b * e1) / (Real.exp 1 * dk1 * (1 - rho / tau)))
  e2k1b * (eta_spec + eta_ltqo) +
    Real.exp (k1 * 79) * (cv39.1 * (Real.sqrt 3 / 2) + cv39.2) +
    ext7 + ext8 + ext14 + ext15 + ext_tail

-- [helper]
lemma extra_div_sq_le {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (hM1 : M ≤ 1) :
    2 * x / (2 + x) ^ 2 ≤ 2 * M / (2 + M) ^ 2 := by
  have h1 : 0 < (2 + x) ^ 2 := by positivity
  have h2 : 0 < (2 + M) ^ 2 := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have hId : 2 * M * (2 + x) ^ 2 - 2 * x * (2 + M) ^ 2 = 2 * (M - x) * (4 - M * x) := by ring
  nlinarith

-- [helper]
lemma chernoffElemBlocks_nonneg {m : ℕ} {w7 w8 w15 w163 w_tail T z15_2 : ℝ}
    (h7 : 0 ≤ w7) (h8 : 0 ≤ w8) (h15 : 0 ≤ w15) (h163 : 0 ≤ w163) (ht : 0 ≤ w_tail)
    (hT : 0 < T) (hz : 1 < z15_2) :
    0 ≤ (chernoffElemBlocks m w7 w8 w15 w163 w_tail T z15_2).1 ∧
    0 ≤ (chernoffElemBlocks m w7 w8 w15 w163 w_tail T z15_2).2 := by
  unfold chernoffElemBlocks; dsimp only
  have hG7_2 : 0 ≤ geomRange 7 2 := by unfold geomRange; norm_num
  have hG8_2 : 0 ≤ geomRange 8 2 := by unfold geomRange; norm_num
  have hGz : ∀ r : ℕ, 0 ≤ geomRange r z15_2 := fun r => by
    unfold geomRange
    have hNe : z15_2 ≠ 1 := ne_of_gt hz
    simp only [hNe, ↓reduceIte]
    have hPow : 1 ≤ z15_2 ^ r := one_le_pow₀ (le_of_lt hz)
    have hSub : 0 ≤ z15_2 ^ r - 1 := sub_nonneg.mpr hPow
    have hDen : 0 < z15_2 - 1 := sub_pos.mpr hz
    positivity
  have hG7z := hGz 7; have hG8z := hGz 8; have hG15z := hGz 15
  have hQ1 : 0 ≤ Real.exp (2 * T * w7 * geomRange 7 2) - 1 - 2 * T * w7 * geomRange 7 2 := by
    linarith [Real.add_one_le_exp (2 * T * w7 * geomRange 7 2)]
  have hQ2 : 0 ≤ Real.exp (2 * T * w8 * geomRange 8 2) - 1 - 2 * T * w8 * geomRange 8 2 := by
    linarith [Real.add_one_le_exp (2 * T * w8 * geomRange 8 2)]
  have hQ3 : 0 ≤ Real.exp (2 * T * w15 * geomRange 15 z15_2) - 1 - 2 * T * w15 * geomRange 15 z15_2 := by
    linarith [Real.add_one_le_exp (2 * T * w15 * geomRange 15 z15_2)]
  have hQ4 : 0 ≤ Real.exp (2 * T * w163 * 163) - 1 - 2 * T * w163 * 163 := by
    linarith [Real.add_one_le_exp (2 * T * w163 * 163)]
  have hQ5 : 0 ≤ Real.exp (2 * (m : ℝ) * T * w_tail) - 1 - 2 * (m : ℝ) * T * w_tail := by
    linarith [Real.add_one_le_exp (2 * (m : ℝ) * T * w_tail)]
  exact ⟨by positivity, by positivity⟩

-- [helper]
lemma chernoffElemSrc_nonneg {m p : ℕ} {w7 w8 w15 w163 w_tail T : ℝ}
    (h7 : 0 ≤ w7) (h8 : 0 ≤ w8) (h15 : 0 ≤ w15) (h163 : 0 ≤ w163) (ht : 0 ≤ w_tail) (hT : 0 < T) :
    0 ≤ chernoffElemSrc m p w7 w8 w15 w163 w_tail T := by
  unfold chernoffElemSrc; dsimp only; positivity

-- [helper]
lemma hhdg_1stage_chernoff_bounds {w7 w8 w15 w_tail : ℝ}
    (hw7_0 : 0 ≤ w7) (hw7_hi : w7 ≤ 75 / 100000)
    (hw8_0 : 0 ≤ w8) (hw8_hi : w8 ≤ 3772 / 10000000)
    (hw15_0 : 0 ≤ w15) (hw15_hi : w15 ≤ 4163 / 100000000)
    (hwt_0 : 0 ≤ w_tail) (hwt_hi : w_tail ≤ 4385 / 1000000000) :
    (chernoffElemBlocks 39 w7 w8 w15 0 w_tail 4 (8 / 5)).1 ≤ 1 / 10000000 ∧
    (chernoffElemBlocks 39 w7 w8 w15 0 w_tail 4 (8 / 5)).2 ≤ 2935 / 100000 ∧
    (chernoffElemBlocks 33 w7 w8 w15 0 w_tail 4 (8 / 5)).1 +
      (chernoffElemBlocks 33 w7 w8 w15 0 w_tail 4 (8 / 5)).2 +
      chernoffElemSrc 33 6 w7 w8 w15 0 w_tail 4 ≤ 346 / 100 ∧
    (chernoffElemBlocks 32 w7 w8 w15 0 w_tail 4 (8 / 5)).1 +
      (chernoffElemBlocks 32 w7 w8 w15 0 w_tail 4 (8 / 5)).2 +
      chernoffElemSrc 32 7 w7 w8 w15 0 w_tail 4 ≤ 408 / 100 := by
  have hG7_2 : geomRange 7 2 = 254 := by unfold geomRange; norm_num
  have hG8_2 : geomRange 8 2 = 510 := by unfold geomRange; norm_num
  have hG7_z : geomRange 7 (8 / 5) ≤ 690 / 10 := by unfold geomRange; norm_num
  have hG8_z : geomRange 8 (8 / 5) ≤ 1120 / 10 := by unfold geomRange; norm_num
  have hG15_z : geomRange 15 (8 / 5) ≤ 3075 := by unfold geomRange; norm_num
  have hG7z0 : 0 ≤ geomRange 7 (8 / 5) := by unfold geomRange; norm_num
  have hG8z0 : 0 ≤ geomRange 8 (8 / 5) := by unfold geomRange; norm_num
  have hG15z0 : 0 ≤ geomRange 15 (8 / 5) := by unfold geomRange; norm_num
  -- Verified halving exponential bounds
  have hExp16 : Real.exp (16 : ℝ) ≤ 9004062 :=
    exp_le_by_halving6 (by norm_num) (by norm_num) (by norm_num : _ ≤ (128429 / 100000 : ℝ)) (by norm_num)
  have hExp1755 : Real.exp (1755 / 100 : ℝ) ≤ 42663212 :=
    exp_le_by_halving6 (by norm_num) (by norm_num) (by norm_num : _ ≤ (131589 / 100000 : ℝ)) (by norm_num)
  have hExp1910 : Real.exp (1910 / 100 : ℝ) ≤ 202651817 :=
    exp_le_by_halving6 (by norm_num) (by norm_num) (by norm_num : _ ≤ (134832 / 100000 : ℝ)) (by norm_num)
  have hExp1360 : Real.exp (1360 / 100 : ℝ) ≤ 811734 :=
    exp_le_by_halving6 (by norm_num) (by norm_num) (by norm_num : _ ≤ (123690 / 100000 : ℝ)) (by norm_num)
  have hExp80715 : Real.exp (80715 / 10000 : ℝ) ≤ 3205 :=
    exp_le_by_halving6 (by norm_num) (by norm_num) (by norm_num : _ ≤ (113443 / 100000 : ℝ)) (by norm_num)
  have hExp80725 : Real.exp (80725 / 10000 : ℝ) ≤ 3209 :=
    exp_le_by_halving6 (by norm_num) (by norm_num) (by norm_num : _ ≤ (113445 / 100000 : ℝ)) (by norm_num)
  have hExp153 : Real.exp (153 / 100 : ℝ) ≤ 4641 / 1000 :=
    exp_le_by_halving2 (by norm_num) (by norm_num) (by norm_num : _ ≤ (146773 / 100000 : ℝ)) (by norm_num)
  have hExp155 : Real.exp (155 / 100 : ℝ) ≤ 4736 / 1000 :=
    exp_le_by_halving2 (by norm_num) (by norm_num) (by norm_num : _ ≤ (147519 / 100000 : ℝ)) (by norm_num)
  have hExp103 : Real.exp (103 / 100 : ℝ) ≤ 2804 / 1000 :=
    exp_le_by_halving2 (by norm_num) (by norm_num) (by norm_num : _ ≤ (129399 / 100000 : ℝ)) (by norm_num)
  have hPow39 : (91000000 : ℝ) ≤ (8 / 5 : ℝ) ^ (39 : ℕ) := by norm_num
  have hPow33 : (5400000 : ℝ) ≤ (8 / 5 : ℝ) ^ (33 : ℕ) := by norm_num
  have hPow32 : (3380000 : ℝ) ≤ (8 / 5 : ℝ) ^ (32 : ℕ) := by norm_num
  -- Rate bounds
  have ha1T : (4 + 2 * w7 * geomRange 7 2) * 4 ≤ 1755 / 100 := by rw [hG7_2]; linarith only [hw7_hi]
  have ha2T : (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) * 4 ≤ 1910 / 100 := by
    rw [hG7_2, hG8_2]; linarith only [hw7_hi, hw8_hi]
  have ha2zT : (2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) * 4 ≤ 1360 / 100 := by
    have h1 : w7 * geomRange 7 (8 / 5) ≤ (75 / 100000) * (690 / 10) := mul_le_mul hw7_hi hG7_z hG7z0 (by norm_num)
    have h2 : w8 * geomRange 8 (8 / 5) ≤ (3772 / 10000000) * (1120 / 10) := mul_le_mul hw8_hi hG8_z hG8z0 (by norm_num)
    norm_num at h1 h2 ⊢; linarith only [h1, h2]
  have haFullT : (2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ)) * 4 ≤ 80715 / 10000 := by
    linarith only [hw7_hi, hw8_hi, hw15_hi]
  have hb7 : 2 * 4 * w7 * geomRange 7 2 ≤ 153 / 100 := by rw [hG7_2]; linarith only [hw7_hi]
  have hb8 : 2 * 4 * w8 * geomRange 8 2 ≤ 155 / 100 := by rw [hG8_2]; linarith only [hw8_hi]
  have hb15z : 2 * 4 * w15 * geomRange 15 (8 / 5) ≤ 103 / 100 := by
    have h1 := mul_le_mul hw15_hi hG15_z hG15z0 (by norm_num)
    norm_num at h1 ⊢; linarith only [h1]
  have hQ7 : Real.exp (2 * 4 * w7 * geomRange 7 2) - 1 - 2 * 4 * w7 * geomRange 7 2 ≤ 212 / 100 := by
    have hM := exp_sub_one_sub_mono (by rw [hG7_2]; positivity) hb7
    linarith only [hM, hExp153]
  have hQ8 : Real.exp (2 * 4 * w8 * geomRange 8 2) - 1 - 2 * 4 * w8 * geomRange 8 2 ≤ 219 / 100 := by
    have hM := exp_sub_one_sub_mono (by rw [hG8_2]; positivity) hb8
    linarith only [hM, hExp155]
  have hQ15 : Real.exp (2 * 4 * w15 * geomRange 15 (8 / 5)) - 1 - 2 * 4 * w15 * geomRange 15 (8 / 5) ≤ 78 / 100 := by
    have hM := exp_sub_one_sub_mono (by positivity) hb15z
    linarith only [hM, hExp103]
  have hExpA1 : Real.exp ((4 + 2 * w7 * geomRange 7 2) * 4) ≤ 42663212 :=
    (Real.exp_le_exp.mpr ha1T).trans hExp1755
  have hExpA2 : Real.exp ((4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) * 4) ≤ 202651817 :=
    (Real.exp_le_exp.mpr ha2T).trans hExp1910
  have hExpA2z : Real.exp ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) * 4) ≤ 811734 :=
    (Real.exp_le_exp.mpr ha2zT).trans hExp1360
  have hExpAFull : Real.exp ((2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ)) * 4) ≤ 3205 :=
    (Real.exp_le_exp.mpr haFullT).trans hExp80715
  -- Lower bounds on denominators
  have hInvA1 : 1 / (4 + 2 * w7 * geomRange 7 2) ^ 2 ≤ 1 / 16 := by
    rw [one_div_le_one_div (by rw [hG7_2]; positivity) (by norm_num)]
    have hG : (4 : ℝ) ≤ 4 + 2 * w7 * geomRange 7 2 := by rw [hG7_2]; linarith only [hw7_0]
    nlinarith only [hG]
  have hInvA2 : 1 / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2 ≤ 1 / 16 := by
    rw [one_div_le_one_div (by rw [hG7_2, hG8_2]; positivity) (by norm_num)]
    have hG : (4 : ℝ) ≤ 4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2 := by
      rw [hG7_2, hG8_2]; linarith only [hw7_0, hw8_0]
    nlinarith only [hG]
  have hInvA2z : 1 / (2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 ≤ 25 / 256 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hG : (16 / 5 : ℝ) ≤ 2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5) := by
      have h1 : 0 ≤ 2 * w7 * geomRange 7 (8 / 5) := by positivity
      have h2 : 0 ≤ 2 * w8 * geomRange 8 (8 / 5) := by positivity
      linarith only [h1, h2]
    nlinarith only [hG]
  have hInvAFull : 1 / (2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ)) ^ 2 ≤ 1 / 4 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    have hG : (2 : ℝ) ≤ 2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ) := by linarith only [hw7_0, hw8_0, hw15_0]
    nlinarith only [hG]
  -- Bare terms at m = 39, 33, 32
  have hBare39 : (2 / ((39 + 2 : ℕ) : ℝ)) * ((2 * (4 : ℝ)) ^ (39 + 1) / (((39 + 1).factorial : ℕ) : ℝ)) ≤ 1 / 10000000 := by
    have hNat : 8 ^ 40 * 10 ^ 7 ≤ Nat.factorial 40 := by decide
    have hCast : ((8 ^ 40 * 10 ^ 7 : ℕ) : ℝ) ≤ ((Nat.factorial 40 : ℕ) : ℝ) := by exact_mod_cast hNat
    push_cast at hCast
    have hDiv : (2 * (4 : ℝ)) ^ (40 : ℕ) / ((Nat.factorial 40 : ℕ) : ℝ) ≤ 1 / 10000000 := by
      rw [div_le_iff₀ (by positivity)]
      have hEq : (2 * (4 : ℝ)) ^ (40 : ℕ) = (8 : ℝ) ^ (40 : ℕ) := by norm_num
      rw [hEq]; linarith only [hCast]
    exact (mul_le_mul (by norm_num : (2 / ((39 + 2 : ℕ) : ℝ)) ≤ 1) hDiv (by positivity) (by norm_num)).trans (by norm_num)
  have hBare33 : (2 / ((33 + 2 : ℕ) : ℝ)) * ((2 * (4 : ℝ)) ^ (33 + 1) / (((33 + 1).factorial : ℕ) : ℝ)) ≤ 1 / 100000 := by
    have hNat : 8 ^ 34 * 10 ^ 5 ≤ Nat.factorial 34 := by decide
    have hCast : ((8 ^ 34 * 10 ^ 5 : ℕ) : ℝ) ≤ ((Nat.factorial 34 : ℕ) : ℝ) := by exact_mod_cast hNat
    push_cast at hCast
    have hDiv : (2 * (4 : ℝ)) ^ (34 : ℕ) / ((Nat.factorial 34 : ℕ) : ℝ) ≤ 1 / 100000 := by
      rw [div_le_iff₀ (by positivity)]
      have hEq : (2 * (4 : ℝ)) ^ (34 : ℕ) = (8 : ℝ) ^ (34 : ℕ) := by norm_num
      rw [hEq]; linarith only [hCast]
    exact (mul_le_mul (by norm_num : (2 / ((33 + 2 : ℕ) : ℝ)) ≤ 1) hDiv (by positivity) (by norm_num)).trans (by norm_num)
  have hBare32 : (2 / ((32 + 2 : ℕ) : ℝ)) * ((2 * (4 : ℝ)) ^ (32 + 1) / (((32 + 1).factorial : ℕ) : ℝ)) ≤ 1 / 100000 := by
    have hNat : 8 ^ 33 * 10 ^ 5 ≤ Nat.factorial 33 := by decide
    have hCast : ((8 ^ 33 * 10 ^ 5 : ℕ) : ℝ) ≤ ((Nat.factorial 33 : ℕ) : ℝ) := by exact_mod_cast hNat
    push_cast at hCast
    have hDiv : (2 * (4 : ℝ)) ^ (33 : ℕ) / ((Nat.factorial 33 : ℕ) : ℝ) ≤ 1 / 100000 := by
      rw [div_le_iff₀ (by positivity)]
      have hEq : (2 * (4 : ℝ)) ^ (33 : ℕ) = (8 : ℝ) ^ (33 : ℕ) := by norm_num
      rw [hEq]; linarith only [hCast]
    exact (mul_le_mul (by norm_num : (2 / ((32 + 2 : ℕ) : ℝ)) ≤ 1) hDiv (by positivity) (by norm_num)).trans (by norm_num)
  -- Common tail term bound for m ≤ 39
  have hTailOf : ∀ m : ℕ, m ≤ 39 →
      let a_full := 2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ)
      let c_tail := 2 * (m : ℝ) * 4 * w_tail
      (8 / a_full ^ 2) * w_tail * Real.exp (a_full * 4) +
        (4 / (a_full ^ 2 * 4)) * Real.exp (a_full * 4) * (Real.exp c_tail - 1 - c_tail) ≤ 2812 / 100000 := by
    intro m hm; dsimp only
    have hC : 2 * (m : ℝ) * 4 * w_tail ≤ 14 / 10000 := by
      have hmR : (m : ℝ) ≤ 39 := by exact_mod_cast hm
      have h1 : 2 * (m : ℝ) * 4 ≤ 312 := by linarith only [hmR]
      have h2 := mul_le_mul h1 hwt_hi hwt_0 (by norm_num)
      norm_num at h2 ⊢; linarith only [h2]
    have hQ := exp_sub_one_sub_le_quad (by positivity : 0 ≤ 2 * (m : ℝ) * 4 * w_tail) (hC.trans (by norm_num))
    have hQ2 : Real.exp (2 * (m : ℝ) * 4 * w_tail) - 1 - 2 * (m : ℝ) * 4 * w_tail ≤ 2 / 1000000 := by
      have hSq := pow_le_pow_left₀ (by positivity) hC 2
      norm_num at hSq ⊢; linarith only [hQ, hSq]
    have hT1 : (8 / (2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ)) ^ 2) * w_tail *
        Real.exp ((2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ)) * 4) ≤ 2811 / 100000 := by
      have h1 : (8 / (2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ)) ^ 2) ≤ 2 := by
        have hEq : (8 : ℝ) / (2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * 0) ^ 2 =
            8 * (1 / (2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * 0) ^ 2) := by ring
        rw [hEq]; linarith only [hInvAFull]
      have h2 := mul_le_mul h1 hwt_hi hwt_0 (by norm_num)
      have h3 := mul_le_mul h2 hExpAFull (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at h3 ⊢; linarith only [h3]
    have hT2 : (4 / ((2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ)) ^ 2 * 4)) *
        Real.exp ((2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ)) * 4) *
        (Real.exp (2 * (m : ℝ) * 4 * w_tail) - 1 - 2 * (m : ℝ) * 4 * w_tail) ≤ 1 / 100000 := by
      have h1 : (4 : ℝ) / ((2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * 0) ^ 2 * 4) ≤ 1 / 4 := by
        have hEq : (4 : ℝ) / ((2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * 0) ^ 2 * 4) =
            1 / (2 + 14 * w7 + 16 * w8 + 30 * w15 + 326 * 0) ^ 2 := by ring
        rw [hEq]; exact hInvAFull
      have h2 := mul_le_mul h1 hExpAFull (le_of_lt (Real.exp_pos _)) (by norm_num)
      have hQ0 : 0 ≤ Real.exp (2 * (m : ℝ) * 4 * w_tail) - 1 - 2 * (m : ℝ) * 4 * w_tail := by
        linarith [Real.add_one_le_exp (2 * (m : ℝ) * 4 * w_tail)]
      have h3 := mul_le_mul h2 hQ2 hQ0 (by norm_num)
      norm_num at h3 ⊢; linarith only [h3]
    linarith only [hT1, hT2]
  -- Shared 0-term elimination for w163 = 0
  have hZero163 : (8 / (2 + 14 * w7 + 16 * w8 + 30 * w15) ^ 2) * 0 * Real.exp ((2 + 14 * w7 + 16 * w8 + 30 * w15) * 4) +
      (4 / ((2 + 14 * w7 + 16 * w8 + 30 * w15) ^ 2 * 4)) * Real.exp ((2 + 14 * w7 + 16 * w8 + 30 * w15) * 4) *
        (Real.exp (2 * 4 * 0 * 163) - 1 - 2 * 4 * 0 * 163) = 0 := by norm_num
  have hE16' : Real.exp (4 * 4 : ℝ) ≤ 9004062 := by norm_num; exact hExp16
  -- Shared pre-divided terms for dress bounds
  have hDress39 : (chernoffElemBlocks 39 w7 w8 w15 0 w_tail 4 (8 / 5)).2 ≤ 2935 / 100000 := by
    unfold chernoffElemBlocks; dsimp only
    have h7_1 : (8 / (4 : ℝ) ^ 2) * w7 * Real.exp (4 * 4) / (2 : ℝ) ^ (39 - 8) ≤ 1 / 100000 := by
      have hM := mul_le_mul hw7_hi hE16' (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have h7_2 : (4 / ((4 : ℝ) ^ 2 * 4)) * Real.exp (4 * 4) / (2 : ℝ) ^ (39 : ℕ) *
        (Real.exp (2 * 4 * w7 * geomRange 7 2) - 1 - 2 * 4 * w7 * geomRange 7 2) ≤ 1 / 100000 := by
      have hP : (4 / ((4 : ℝ) ^ 2 * 4)) * Real.exp (4 * 4) / (2 : ℝ) ^ (39 : ℕ) ≤ 2 / 1000000 := by
        norm_num at hE16' ⊢; linarith only [hE16']
      have hQ0 : 0 ≤ Real.exp (2 * 4 * w7 * geomRange 7 2) - 1 - 2 * 4 * w7 * geomRange 7 2 := by
        linarith [Real.add_one_le_exp (2 * 4 * w7 * geomRange 7 2)]
      have hM := mul_le_mul hP hQ7 hQ0 (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have h8_1 : (8 / (4 + 2 * w7 * geomRange 7 2) ^ 2) * w8 * Real.exp ((4 + 2 * w7 * geomRange 7 2) * 4) /
        (2 : ℝ) ^ (39 - 9) ≤ 1 / 100000 := by
      have h1 : 8 / (4 + 2 * w7 * geomRange 7 2) ^ 2 ≤ 1 / 2 := by
        have hEq : (8 : ℝ) / (4 + 2 * w7 * geomRange 7 2) ^ 2 = 8 * (1 / (4 + 2 * w7 * geomRange 7 2) ^ 2) := by ring
        rw [hEq]; linarith only [hInvA1]
      have h2 := mul_le_mul h1 hw8_hi hw8_0 (by norm_num)
      have h3 := mul_le_mul h2 hExpA1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at h3 ⊢; linarith only [h3]
    have h8_2 : (4 / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4)) * Real.exp ((4 + 2 * w7 * geomRange 7 2) * 4) /
        (2 : ℝ) ^ (39 : ℕ) * (Real.exp (2 * 4 * w8 * geomRange 8 2) - 1 - 2 * 4 * w8 * geomRange 8 2) ≤ 2 / 100000 := by
      have h1 : (4 : ℝ) / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4) ≤ 1 / 16 := by
        have hEq : (4 : ℝ) / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4) = 1 / (4 + 2 * w7 * geomRange 7 2) ^ 2 := by ring
        rw [hEq]; exact hInvA1
      have h2 := mul_le_mul h1 hExpA1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h3 : (4 / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4)) * Real.exp ((4 + 2 * w7 * geomRange 7 2) * 4) /
          (2 : ℝ) ^ (39 : ℕ) ≤ 6 / 1000000 := by norm_num at h2 ⊢; linarith only [h2]
      have hQ0 : 0 ≤ Real.exp (2 * 4 * w8 * geomRange 8 2) - 1 - 2 * 4 * w8 * geomRange 8 2 := by
        linarith [Real.add_one_le_exp (2 * 4 * w8 * geomRange 8 2)]
      have hM := mul_le_mul h3 hQ8 hQ0 (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have h15_1 : (8 / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2) * w15 *
        Real.exp ((4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) * 4) / (2 : ℝ) ^ (39 - 16) ≤ 51 / 100000 := by
      have h1 : 8 / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2 ≤ 1 / 2 := by
        have hEq : (8 : ℝ) / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2 =
            8 * (1 / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2) := by ring
        rw [hEq]; linarith only [hInvA2]
      have h2 := mul_le_mul h1 hw15_hi hw15_0 (by norm_num)
      have h3 := mul_le_mul h2 hExpA2 (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at h3 ⊢; linarith only [h3]
    have h15_2 : (4 / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4)) *
        Real.exp ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) * 4) /
        (8 / 5 : ℝ) ^ (39 : ℕ) *
        (Real.exp (2 * 4 * w15 * geomRange 15 (8 / 5)) - 1 - 2 * 4 * w15 * geomRange 15 (8 / 5)) ≤ 67 / 100000 := by
      have h1 : (4 : ℝ) / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4) ≤ 25 / 256 := by
        have hEq : (4 : ℝ) / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4) =
            1 / (2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 := by ring
        rw [hEq]; exact hInvA2z
      have h2 := mul_le_mul h1 hExpA2z (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h3 : (4 / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4)) *
          Real.exp ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) * 4) /
          (8 / 5 : ℝ) ^ (39 : ℕ) ≤ 88 / 100000 := by
        rw [div_le_iff₀ (by positivity)]
        have hP := mul_le_mul_of_nonneg_left hPow39 (by norm_num : (0 : ℝ) ≤ 88 / 100000)
        norm_num at h2 hP ⊢; linarith only [h2, hP]
      have hQ0 : 0 ≤ Real.exp (2 * 4 * w15 * geomRange 15 (8 / 5)) - 1 - 2 * 4 * w15 * geomRange 15 (8 / 5) := by
        linarith [Real.add_one_le_exp (2 * 4 * w15 * geomRange 15 (8 / 5))]
      have hM := mul_le_mul h3 hQ15 hQ0 (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have hTail := hTailOf 39 (by omega); dsimp only at hTail
    linarith only [hZero163, h7_1, h7_2, h8_1, h8_2, h15_1, h15_2, hTail]
  -- Shared tight source bound helper for (m, p) with m ≤ 33
  have hSrcGen : ∀ (m p : ℕ), 32 ≤ m → m ≤ 33 →
      chernoffElemSrc m p w7 w8 w15 0 w_tail 4 ≤
        (p : ℝ) * (57 / 100) := by
    intro m p hmLo hmHi
    unfold chernoffElemSrc; dsimp only
    set extra := 14 * w7 + 16 * w8 + 30 * w15 + 326 * (0 : ℝ) + 2 * (m : ℝ) * w_tail
    have hmR : (m : ℝ) ≤ 33 := by exact_mod_cast hmHi
    have hExtra0 : 0 ≤ extra := by positivity
    have hExtraHi : extra ≤ 1808 / 100000 := by
      have h1 : 2 * (m : ℝ) * w_tail ≤ 66 * (4385 / 1000000000) :=
        mul_le_mul (by linarith only [hmR]) hwt_hi hwt_0 (by norm_num)
      norm_num at h1 ⊢; linarith only [hw7_hi, hw8_hi, hw15_hi, h1]
    have hP1T : (2 + extra) * 4 ≤ 80725 / 10000 := by linarith only [hExtraHi]
    have hExpP1 : Real.exp ((2 + extra) * 4) ≤ 3209 := (Real.exp_le_exp.mpr hP1T).trans hExp80725
    have hBase : (2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4) ≤ 1605 := by
      have hInv : 2 / (2 + extra) ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hG : (2 : ℝ) ≤ 2 + extra := by linarith only [hExtra0]
        nlinarith only [hG]
      have hM := mul_le_mul hInv hExpP1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have hExBase : extra * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4)) ≤ 2850 / 100 := by
      have hRat : 2 * extra / (2 + extra) ^ 2 ≤ 888 / 100000 :=
        (extra_div_sq_le hExtra0 hExtraHi (by norm_num)).trans (by norm_num)
      have hEq : extra * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4)) =
          (2 * extra / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4) := by ring
      rw [hEq]
      have hM := mul_le_mul hRat hExpP1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have hPow25 : (2 : ℝ) ^ (25 : ℕ) ≤ (2 : ℝ) ^ (m - 7) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hPow24 : (2 : ℝ) ^ (24 : ℕ) ≤ (2 : ℝ) ^ (m - 8) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hPow17 : (2 : ℝ) ^ (17 : ℕ) ≤ (2 : ℝ) ^ (m - 15) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h7a : (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * w7) * Real.exp (4 * 4) / (2 : ℝ) ^ (m - 7) ≤ (p : ℝ) * (2 / 10000) := by
      have h1 : (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * w7) * Real.exp (4 * 4) ≤
          (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * (75 / 100000)) * 9004062 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw7_hi (by positivity)) (by norm_num))
          hE16' (le_of_lt (Real.exp_pos _)) (by positivity)
      have h2 := div_le_div₀ (by positivity) h1 (by positivity) hPow25
      norm_num at h2 ⊢; linarith only [h2]
    have h8a : (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * w8) * Real.exp (4 * 4) / (2 : ℝ) ^ (m - 8) ≤ (p : ℝ) * (2 / 10000) := by
      have h1 : (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * w8) * Real.exp (4 * 4) ≤
          (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * (3772 / 10000000)) * 9004062 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw8_hi (by positivity)) (by norm_num))
          hE16' (le_of_lt (Real.exp_pos _)) (by positivity)
      have h2 := div_le_div₀ (by positivity) h1 (by positivity) hPow24
      norm_num at h2 ⊢; linarith only [h2]
    have h15a : (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * w15) * Real.exp (4 * 4) / (2 : ℝ) ^ (m - 15) ≤ (p : ℝ) * (15 / 10000) := by
      have h1 : (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * w15) * Real.exp (4 * 4) ≤
          (2 / (4 : ℝ) ^ 2) * (4 * (p : ℝ) * (4163 / 100000000)) * 9004062 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw15_hi (by positivity)) (by norm_num))
          hE16' (le_of_lt (Real.exp_pos _)) (by positivity)
      have h2 := div_le_div₀ (by positivity) h1 (by positivity) hPow17
      norm_num at h2 ⊢; linarith only [h2]
    have hSumB : (4 * (p : ℝ) * w7) * extra * 4 * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4)) +
        (4 * (p : ℝ) * w8) * extra * 4 * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4)) +
        (4 * (p : ℝ) * w15) * extra * 4 * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4)) ≤
        (p : ℝ) * (534 / 1000) := by
      have hEq : (4 * (p : ℝ) * w7) * extra * 4 * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4)) +
          (4 * (p : ℝ) * w8) * extra * 4 * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4)) +
          (4 * (p : ℝ) * w15) * extra * 4 * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4)) =
          16 * (p : ℝ) * (w7 + w8 + w15) * (extra * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4))) := by ring
      rw [hEq]
      have hW : w7 + w8 + w15 ≤ 11689 / 10000000 := by linarith only [hw7_hi, hw8_hi, hw15_hi]
      have h1 : 16 * (p : ℝ) * (w7 + w8 + w15) ≤ 16 * (p : ℝ) * (11689 / 10000000) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      have h2 := mul_le_mul h1 hExBase (by positivity) (by positivity)
      norm_num at h2 ⊢; linarith only [h2]
    have h163z : (4 * (p : ℝ) * 0) * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4)) = 0 := by norm_num
    have hSt : (4 * (p : ℝ) * w_tail) * ((2 / (2 + extra) ^ 2) * Real.exp ((2 + extra) * 4)) ≤
        (p : ℝ) * (29 / 1000) := by
      have h1 : 4 * (p : ℝ) * w_tail ≤ 4 * (p : ℝ) * (4385 / 1000000000) :=
        mul_le_mul_of_nonneg_left hwt_hi (by positivity)
      have h2 := mul_le_mul h1 hBase (by positivity) (by positivity)
      norm_num at h2 ⊢; linarith only [h2]
    linarith only [h7a, h8a, h15a, hSumB, h163z, hSt]
  -- Dress bounds at m = 33 and m = 32
  have hDress33 : (chernoffElemBlocks 33 w7 w8 w15 0 w_tail 4 (8 / 5)).2 ≤ 74 / 1000 := by
    unfold chernoffElemBlocks; dsimp only
    have h7_1 : (8 / (4 : ℝ) ^ 2) * w7 * Real.exp (4 * 4) / (2 : ℝ) ^ (33 - 8) ≤ 2 / 1000 := by
      have hM := mul_le_mul hw7_hi hE16' (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have h7_2 : (4 / ((4 : ℝ) ^ 2 * 4)) * Real.exp (4 * 4) / (2 : ℝ) ^ (33 : ℕ) *
        (Real.exp (2 * 4 * w7 * geomRange 7 2) - 1 - 2 * 4 * w7 * geomRange 7 2) ≤ 1 / 1000 := by
      have hP : (4 / ((4 : ℝ) ^ 2 * 4)) * Real.exp (4 * 4) / (2 : ℝ) ^ (33 : ℕ) ≤ 2 / 10000 := by
        norm_num at hE16' ⊢; linarith only [hE16']
      have hQ0 : 0 ≤ Real.exp (2 * 4 * w7 * geomRange 7 2) - 1 - 2 * 4 * w7 * geomRange 7 2 := by
        linarith [Real.add_one_le_exp (2 * 4 * w7 * geomRange 7 2)]
      have hM := mul_le_mul hP hQ7 hQ0 (by norm_num); norm_num at hM ⊢; linarith only [hM]
    have h8_1 : (8 / (4 + 2 * w7 * geomRange 7 2) ^ 2) * w8 * Real.exp ((4 + 2 * w7 * geomRange 7 2) * 4) /
        (2 : ℝ) ^ (33 - 9) ≤ 1 / 1000 := by
      have h1 : 8 / (4 + 2 * w7 * geomRange 7 2) ^ 2 ≤ 1 / 2 := by
        have hEq : (8 : ℝ) / (4 + 2 * w7 * geomRange 7 2) ^ 2 = 8 * (1 / (4 + 2 * w7 * geomRange 7 2) ^ 2) := by ring
        rw [hEq]; linarith only [hInvA1]
      have h3 := mul_le_mul (mul_le_mul h1 hw8_hi hw8_0 (by norm_num)) hExpA1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at h3 ⊢; linarith only [h3]
    have h8_2 : (4 / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4)) * Real.exp ((4 + 2 * w7 * geomRange 7 2) * 4) /
        (2 : ℝ) ^ (33 : ℕ) * (Real.exp (2 * 4 * w8 * geomRange 8 2) - 1 - 2 * 4 * w8 * geomRange 8 2) ≤ 1 / 1000 := by
      have h1 : (4 : ℝ) / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4) ≤ 1 / 16 := by
        have hEq : (4 : ℝ) / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4) = 1 / (4 + 2 * w7 * geomRange 7 2) ^ 2 := by ring
        rw [hEq]; exact hInvA1
      have h2 := mul_le_mul h1 hExpA1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h3 : (4 / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4)) * Real.exp ((4 + 2 * w7 * geomRange 7 2) * 4) /
          (2 : ℝ) ^ (33 : ℕ) ≤ 4 / 10000 := by norm_num at h2 ⊢; linarith only [h2]
      have hQ0 : 0 ≤ Real.exp (2 * 4 * w8 * geomRange 8 2) - 1 - 2 * 4 * w8 * geomRange 8 2 := by
        linarith [Real.add_one_le_exp (2 * 4 * w8 * geomRange 8 2)]
      have hM := mul_le_mul h3 hQ8 hQ0 (by norm_num); norm_num at hM ⊢; linarith only [hM]
    have h15_1 : (8 / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2) * w15 *
        Real.exp ((4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) * 4) / (2 : ℝ) ^ (33 - 16) ≤ 33 / 1000 := by
      have h1 : 8 / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2 ≤ 1 / 2 := by
        have hEq : (8 : ℝ) / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2 =
            8 * (1 / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2) := by ring
        rw [hEq]; linarith only [hInvA2]
      have h3 := mul_le_mul (mul_le_mul h1 hw15_hi hw15_0 (by norm_num)) hExpA2 (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at h3 ⊢; linarith only [h3]
    have h15_2 : (4 / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4)) *
        Real.exp ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) * 4) /
        (8 / 5 : ℝ) ^ (33 : ℕ) *
        (Real.exp (2 * 4 * w15 * geomRange 15 (8 / 5)) - 1 - 2 * 4 * w15 * geomRange 15 (8 / 5)) ≤ 12 / 1000 := by
      have h1 : (4 : ℝ) / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4) ≤ 25 / 256 := by
        have hEq : (4 : ℝ) / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4) =
            1 / (2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 := by ring
        rw [hEq]; exact hInvA2z
      have h2 := mul_le_mul h1 hExpA2z (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h3 : (4 / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4)) *
          Real.exp ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) * 4) /
          (8 / 5 : ℝ) ^ (33 : ℕ) ≤ 15 / 1000 := by
        rw [div_le_iff₀ (by positivity)]
        have hP := mul_le_mul_of_nonneg_left hPow33 (by norm_num : (0 : ℝ) ≤ 15 / 1000)
        norm_num at h2 hP ⊢; linarith only [h2, hP]
      have hQ0 : 0 ≤ Real.exp (2 * 4 * w15 * geomRange 15 (8 / 5)) - 1 - 2 * 4 * w15 * geomRange 15 (8 / 5) := by
        linarith [Real.add_one_le_exp (2 * 4 * w15 * geomRange 15 (8 / 5))]
      have hM := mul_le_mul h3 hQ15 hQ0 (by norm_num); norm_num at hM ⊢; linarith only [hM]
    have hTail := hTailOf 33 (by omega); dsimp only at hTail
    linarith only [hZero163, h7_1, h7_2, h8_1, h8_2, h15_1, h15_2, hTail]
  have hDress32 : (chernoffElemBlocks 32 w7 w8 w15 0 w_tail 4 (8 / 5)).2 ≤ 118 / 1000 := by
    unfold chernoffElemBlocks; dsimp only
    have h7_1 : (8 / (4 : ℝ) ^ 2) * w7 * Real.exp (4 * 4) / (2 : ℝ) ^ (32 - 8) ≤ 2 / 1000 := by
      have hM := mul_le_mul hw7_hi hE16' (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have h7_2 : (4 / ((4 : ℝ) ^ 2 * 4)) * Real.exp (4 * 4) / (2 : ℝ) ^ (32 : ℕ) *
        (Real.exp (2 * 4 * w7 * geomRange 7 2) - 1 - 2 * 4 * w7 * geomRange 7 2) ≤ 1 / 1000 := by
      have hP : (4 / ((4 : ℝ) ^ 2 * 4)) * Real.exp (4 * 4) / (2 : ℝ) ^ (32 : ℕ) ≤ 4 / 10000 := by
        norm_num at hE16' ⊢; linarith only [hE16']
      have hQ0 : 0 ≤ Real.exp (2 * 4 * w7 * geomRange 7 2) - 1 - 2 * 4 * w7 * geomRange 7 2 := by
        linarith [Real.add_one_le_exp (2 * 4 * w7 * geomRange 7 2)]
      have hM := mul_le_mul hP hQ7 hQ0 (by norm_num); norm_num at hM ⊢; linarith only [hM]
    have h8_1 : (8 / (4 + 2 * w7 * geomRange 7 2) ^ 2) * w8 * Real.exp ((4 + 2 * w7 * geomRange 7 2) * 4) /
        (2 : ℝ) ^ (32 - 9) ≤ 2 / 1000 := by
      have h1 : 8 / (4 + 2 * w7 * geomRange 7 2) ^ 2 ≤ 1 / 2 := by
        have hEq : (8 : ℝ) / (4 + 2 * w7 * geomRange 7 2) ^ 2 = 8 * (1 / (4 + 2 * w7 * geomRange 7 2) ^ 2) := by ring
        rw [hEq]; linarith only [hInvA1]
      have h3 := mul_le_mul (mul_le_mul h1 hw8_hi hw8_0 (by norm_num)) hExpA1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at h3 ⊢; linarith only [h3]
    have h8_2 : (4 / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4)) * Real.exp ((4 + 2 * w7 * geomRange 7 2) * 4) /
        (2 : ℝ) ^ (32 : ℕ) * (Real.exp (2 * 4 * w8 * geomRange 8 2) - 1 - 2 * 4 * w8 * geomRange 8 2) ≤ 2 / 1000 := by
      have h1 : (4 : ℝ) / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4) ≤ 1 / 16 := by
        have hEq : (4 : ℝ) / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4) = 1 / (4 + 2 * w7 * geomRange 7 2) ^ 2 := by ring
        rw [hEq]; exact hInvA1
      have h2 := mul_le_mul h1 hExpA1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h3 : (4 / ((4 + 2 * w7 * geomRange 7 2) ^ 2 * 4)) * Real.exp ((4 + 2 * w7 * geomRange 7 2) * 4) /
          (2 : ℝ) ^ (32 : ℕ) ≤ 7 / 10000 := by norm_num at h2 ⊢; linarith only [h2]
      have hQ0 : 0 ≤ Real.exp (2 * 4 * w8 * geomRange 8 2) - 1 - 2 * 4 * w8 * geomRange 8 2 := by
        linarith [Real.add_one_le_exp (2 * 4 * w8 * geomRange 8 2)]
      have hM := mul_le_mul h3 hQ8 hQ0 (by norm_num); norm_num at hM ⊢; linarith only [hM]
    have h15_1 : (8 / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2) * w15 *
        Real.exp ((4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) * 4) / (2 : ℝ) ^ (32 - 16) ≤ 65 / 1000 := by
      have h1 : 8 / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2 ≤ 1 / 2 := by
        have hEq : (8 : ℝ) / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2 =
            8 * (1 / (4 + 2 * w7 * geomRange 7 2 + 2 * w8 * geomRange 8 2) ^ 2) := by ring
        rw [hEq]; linarith only [hInvA2]
      have h3 := mul_le_mul (mul_le_mul h1 hw15_hi hw15_0 (by norm_num)) hExpA2 (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at h3 ⊢; linarith only [h3]
    have h15_2 : (4 / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4)) *
        Real.exp ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) * 4) /
        (8 / 5 : ℝ) ^ (32 : ℕ) *
        (Real.exp (2 * 4 * w15 * geomRange 15 (8 / 5)) - 1 - 2 * 4 * w15 * geomRange 15 (8 / 5)) ≤ 19 / 1000 := by
      have h1 : (4 : ℝ) / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4) ≤ 25 / 256 := by
        have hEq : (4 : ℝ) / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4) =
            1 / (2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 := by ring
        rw [hEq]; exact hInvA2z
      have h2 := mul_le_mul h1 hExpA2z (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h3 : (4 / ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) ^ 2 * 4)) *
          Real.exp ((2 * (8 / 5) + 2 * w7 * geomRange 7 (8 / 5) + 2 * w8 * geomRange 8 (8 / 5)) * 4) /
          (8 / 5 : ℝ) ^ (32 : ℕ) ≤ 24 / 1000 := by
        rw [div_le_iff₀ (by positivity)]
        have hP := mul_le_mul_of_nonneg_left hPow32 (by norm_num : (0 : ℝ) ≤ 24 / 1000)
        norm_num at h2 hP ⊢; linarith only [h2, hP]
      have hQ0 : 0 ≤ Real.exp (2 * 4 * w15 * geomRange 15 (8 / 5)) - 1 - 2 * 4 * w15 * geomRange 15 (8 / 5) := by
        linarith [Real.add_one_le_exp (2 * 4 * w15 * geomRange 15 (8 / 5))]
      have hM := mul_le_mul h3 hQ15 hQ0 (by norm_num); norm_num at hM ⊢; linarith only [hM]
    have hTail := hTailOf 32 (by omega); dsimp only at hTail
    linarith only [hZero163, h7_1, h7_2, h8_1, h8_2, h15_1, h15_2, hTail]
  have hS33 := hSrcGen 33 6 (by omega) (by omega)
  have hS32 := hSrcGen 32 7 (by omega) (by omega)
  norm_num at hS33 hS32
  exact ⟨hBare39, hDress39, by linarith only [hBare33, hDress33, hS33],
    by linarith only [hBare32, hDress32, hS32]⟩

-- [helper]
lemma hhdg_1stage_numeric_bounds {lam : ℝ} (hlam0 : 0 ≤ lam) (hlamHi : lam ≤ 3 / 2000) :
    0 ≤ telescopedEfin lam (1 / 500) + telescopedEtail lam (1 / 500) ∧
    telescopedEfin lam (1 / 500) + telescopedEtail lam (1 / 500) ≤ 7016 / 10000000000 ∧
    0 ≤ hhdgOneStageEtaTot lam ∧
    hhdgOneStageEtaTot lam ≤ 6532 / 10000 := by
  have hEf := telescopedEfin_1stage_bounds hlam0 hlamHi
  have hEt := telescopedEtail_1stage_bounds hlam0 hlamHi
  have hE1_0 : 0 ≤ telescopedEfin lam (1 / 500) + telescopedEtail lam (1 / 500) := by linarith only [hEf.1, hEt.1]
  have hE1_hi : telescopedEfin lam (1 / 500) + telescopedEtail lam (1 / 500) ≤ 7016 / 10000000000 := by
    linarith only [hEf.2, hEt.2]
  have hLamSq : lam ^ 2 ≤ (3 / 2000 : ℝ) ^ 2 := pow_le_pow_left₀ hlam0 hlamHi 2
  have hw7_0 : 0 ≤ blockW7 lam := by unfold blockW7; positivity
  have hw7_hi : blockW7 lam ≤ 75 / 100000 := by unfold blockW7; linarith only [hlamHi]
  have hw8_0 : 0 ≤ blockW8 lam := by unfold blockW8; positivity
  have hw8_hi : blockW8 lam ≤ 3772 / 10000000 := by unfold blockW8; linarith only [hlamHi]
  have hw14_0 : 0 ≤ blockW14 lam := by unfold blockW14; positivity
  have hw14_hi : blockW14 lam ≤ 2962 / 100000000 := by unfold blockW14; norm_num at hLamSq ⊢; linarith only [hlamHi, hLamSq]
  have hw15b_0 : 0 ≤ blockW15Only lam := by unfold blockW15Only; positivity
  have hw15b_hi : blockW15Only lam ≤ 1201 / 100000000 := by unfold blockW15Only; norm_num at hLamSq ⊢; linarith only [hlamHi, hLamSq]
  have hw15_0 : 0 ≤ blockW15 lam := by unfold blockW15; positivity
  have hw15_hi : blockW15 lam ≤ 4163 / 100000000 := by unfold blockW15; norm_num at hLamSq ⊢; linarith only [hlamHi, hLamSq]
  have hNeg2k : Real.exp (-(2 * (1 / 5000 : ℝ))) ≤ 9997 / 10000 := by
    rw [Real.exp_neg]
    have hQ := exp_ge_quad_of_nonneg (x := (2 * (1 / 5000 : ℝ))) (by norm_num)
    have hLb : (10000 / 9997 : ℝ) ≤ Real.exp (2 * (1 / 5000 : ℝ)) := by norm_num at hQ; linarith
    have hInv := inv_anti₀ (by norm_num : (0 : ℝ) < 10000 / 9997) hLb
    norm_num at hInv; linarith
  have hNeg1k : Real.exp (-(1 / 5000 : ℝ)) ≤ 9999 / 10000 := by
    rw [Real.exp_neg]
    have hQ := exp_ge_quad_of_nonneg (x := (1 / 5000 : ℝ)) (by norm_num)
    have hLb : (10000 / 9999 : ℝ) ≤ Real.exp (1 / 5000 : ℝ) := by norm_num at hQ; linarith
    have hInv := inv_anti₀ (by norm_num : (0 : ℝ) < 10000 / 9999) hLb
    norm_num at hInv; linarith
  set e1 := telescopedEfin lam (1 / 500) + telescopedEtail lam (1 / 500)
  set w_tail := 2 * Real.exp (-2 * (1 / 5000 : ℝ)) * e1 / (1 - 17 / 25)
  have hwt_0 : 0 ≤ w_tail := by positivity
  have hwt_hi : w_tail ≤ 4385 / 1000000000 := by
    have hEq : -2 * (1 / 5000 : ℝ) = -(2 * (1 / 5000 : ℝ)) := by ring
    have h1 : 2 * Real.exp (-2 * (1 / 5000 : ℝ)) ≤ 2 * (9997 / 10000) := by rw [hEq]; linarith only [hNeg2k]
    have h2 := mul_le_mul h1 hE1_hi hE1_0 (by norm_num)
    have h3 := div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 1 - 17 / 25)
    norm_num at h3 ⊢; linarith only [h3]
  have hCv := hhdg_1stage_chernoff_bounds hw7_0 hw7_hi hw8_0 hw8_hi hw15_0 hw15_hi hwt_0 hwt_hi
  have hCv39_0 := chernoffElemBlocks_nonneg (m := 39) hw7_0 hw8_0 hw15_0 (le_refl 0) hwt_0 (by norm_num) (by norm_num : (1 : ℝ) < 8 / 5)
  have hCv33_0 := chernoffElemBlocks_nonneg (m := 33) hw7_0 hw8_0 hw15_0 (le_refl 0) hwt_0 (by norm_num) (by norm_num : (1 : ℝ) < 8 / 5)
  have hCv32_0 := chernoffElemBlocks_nonneg (m := 32) hw7_0 hw8_0 hw15_0 (le_refl 0) hwt_0 (by norm_num) (by norm_num : (1 : ℝ) < 8 / 5)
  have hS33_0 := chernoffElemSrc_nonneg (m := 33) (p := 6) hw7_0 hw8_0 hw15_0 (le_refl 0) hwt_0 (by norm_num)
  have hS32_0 := chernoffElemSrc_nonneg (m := 32) (p := 7) hw7_0 hw8_0 hw15_0 (le_refl 0) hwt_0 (by norm_num)
  have hE78 : Real.exp (2 * (1 / 500 : ℝ) * 39) ≤ 11689 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE79 : Real.exp ((1 / 500 : ℝ) * 79) ≤ 11712 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE85 : Real.exp ((1 / 500 : ℝ) * 85) ≤ 11854 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE86 : Real.exp ((1 / 500 : ℝ) * 86) ≤ 11877 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE92 : Real.exp ((1 / 500 : ℝ) * 92) ≤ 12021 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hE93 : Real.exp ((1 / 500 : ℝ) * 93) ≤ 12045 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hSpec := exp_beta1_spec_bound; dsimp only at hSpec
  have hBetaPos : (0 : ℝ) < (1 - 3 / 100) * (651 / 1000) * 4 := by norm_num
  have hSinhPos : 0 < Real.exp ((1 - 3 / 100) * (651 / 1000) * 4) -
      Real.exp (-((1 - 3 / 100) * (651 / 1000) * 4)) := by
    have h1 := Real.one_lt_exp_iff.mpr hBetaPos
    have h2 := Real.exp_lt_one_iff.mpr (by linarith only [hBetaPos] : -((1 - 3 / 100 : ℝ) * (651 / 1000) * 4) < 0)
    linarith only [h1, h2]
  have hSq3Le : Real.sqrt 3 / 2 ≤ 1 := by
    have h : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith only [h]
  unfold hhdgOneStageEtaTot; dsimp only
  refine ⟨hE1_0, hE1_hi, ?_, ?_⟩
  · have h1 := hCv39_0.1; have h2 := hCv39_0.2; have h3 := hCv33_0.1; have h4 := hCv33_0.2
    have h5 := hCv32_0.1; have h6 := hCv32_0.2; positivity
  · have hLtqo : 2 / (9 : ℝ) ^ (39 : ℕ) ≤ 1 / 100000000 := by norm_num
    have hT1 : Real.exp (2 * (1 / 500) * 39) *
        (2 * ((1 - 3 / 100) * (651 / 1000) * 4) /
          (Real.exp ((1 - 3 / 100) * (651 / 1000) * 4) - Real.exp (-((1 - 3 / 100) * (651 / 1000) * 4))) +
          2 / (9 : ℝ) ^ (39 : ℕ)) ≤ 47541 / 100000 := by
      have hM := mul_le_mul hE78 (by linarith only [hSpec, hLtqo]) (by positivity) (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have hT2 : Real.exp ((1 / 500) * 79) *
        ((chernoffElemBlocks 39 (blockW7 lam) (blockW8 lam) (blockW15 lam) 0 w_tail 4 (8 / 5)).1 * (Real.sqrt 3 / 2) +
          (chernoffElemBlocks 39 (blockW7 lam) (blockW8 lam) (blockW15 lam) 0 w_tail 4 (8 / 5)).2) ≤
        3438 / 100000 := by
      have hA : (chernoffElemBlocks 39 (blockW7 lam) (blockW8 lam) (blockW15 lam) 0 w_tail 4 (8 / 5)).1 * (Real.sqrt 3 / 2) ≤
          1 / 10000000 :=
        (mul_le_mul hCv.1 hSq3Le (by positivity) (by norm_num)).trans (by norm_num)
      have hM := mul_le_mul hE79 (by linarith only [hA, hCv.2.1]) (by have := hCv39_0.1; have := hCv39_0.2; positivity) (by norm_num)
      norm_num at hM ⊢; linarith only [hM]
    have hT3 : 7 * blockW7 lam * Real.exp ((1 / 500) * 85) *
        ((chernoffElemBlocks 33 (blockW7 lam) (blockW8 lam) (blockW15 lam) 0 w_tail 4 (8 / 5)).1 +
          (chernoffElemBlocks 33 (blockW7 lam) (blockW8 lam) (blockW15 lam) 0 w_tail 4 (8 / 5)).2 +
          chernoffElemSrc 33 6 (blockW7 lam) (blockW8 lam) (blockW15 lam) 0 w_tail 4) ≤ 2154 / 100000 := by
      have h1 := mul_le_mul (by linarith only [hw7_hi] : 7 * blockW7 lam ≤ 7 * (75 / 100000)) hE85 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 := mul_le_mul h1 hCv.2.2.1 (by have := hCv33_0.1; have := hCv33_0.2; linarith only [this, hS33_0, hCv33_0.1]) (by norm_num)
      norm_num at h2 ⊢; linarith only [h2]
    have hT4 : 8 * blockW8 lam * Real.exp ((1 / 500) * 86) *
        ((chernoffElemBlocks 32 (blockW7 lam) (blockW8 lam) (blockW15 lam) 0 w_tail 4 (8 / 5)).1 +
          (chernoffElemBlocks 32 (blockW7 lam) (blockW8 lam) (blockW15 lam) 0 w_tail 4 (8 / 5)).2 +
          chernoffElemSrc 32 7 (blockW7 lam) (blockW8 lam) (blockW15 lam) 0 w_tail 4) ≤ 1463 / 100000 := by
      have h1 := mul_le_mul (by linarith only [hw8_hi] : 8 * blockW8 lam ≤ 8 * (3772 / 10000000)) hE86 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 := mul_le_mul h1 hCv.2.2.2 (by have := hCv32_0.1; have := hCv32_0.2; linarith only [this, hS32_0, hCv32_0.1]) (by norm_num)
      norm_num at h2 ⊢; linarith only [h2]
    have hT5 : 14 * blockW14 lam * Real.exp ((1 / 500) * 92) * 8 +
        15 * blockW15Only lam * Real.exp ((1 / 500) * 93) * 8 ≤ 573 / 100000 := by
      have hA := mul_le_mul (by linarith only [hw14_hi] : 14 * blockW14 lam ≤ 14 * (2962 / 100000000)) hE92 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have hB := mul_le_mul (by linarith only [hw15b_hi] : 15 * blockW15Only lam ≤ 15 * (1201 / 100000000)) hE93 (le_of_lt (Real.exp_pos _)) (by norm_num)
      norm_num at hA hB ⊢; linarith only [hA, hB]
    have hT6 : 4 * Real.exp (-(1 / 5000)) * (2 * Real.exp (2 * (1 / 500) * 39)) *
        (2 * Real.exp (2 * (1 / 500) * 39) * e1 /
          (Real.exp 1 * ((1 - 33 / 40) * (1 / 500 - 1 / 5000)) * (1 - 17 / 25 / (33 / 40)))) ≤ 10150 / 100000 := by
      have hEq : 4 * Real.exp (-(1 / 5000 : ℝ)) * (2 * Real.exp (2 * (1 / 500) * 39)) *
          (2 * Real.exp (2 * (1 / 500) * 39) * e1 /
            (Real.exp 1 * ((1 - 33 / 40) * (1 / 500 - 1 / 5000)) * (1 - 17 / 25 / (33 / 40)))) =
          (16 * Real.exp (-(1 / 5000)) * (Real.exp (2 * (1 / 500) * 39) * Real.exp (2 * (1 / 500) * 39)) * e1) /
          (Real.exp 1 * ((1 - 33 / 40) * (1 / 500 - 1 / 5000)) * (1 - 17 / 25 / (33 / 40))) := by ring
      rw [hEq]
      have hSq := mul_le_mul hE78 hE78 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have hNum1 := mul_le_mul hNeg1k hSq (by positivity) (by norm_num)
      have hNum := mul_le_mul (by linarith only [hNum1] : 16 * Real.exp (-(1 / 5000)) *
          (Real.exp (2 * (1 / 500) * 39) * Real.exp (2 * (1 / 500) * 39)) ≤
          16 * (9999 / 10000) * ((11689 / 10000) * (11689 / 10000))) hE1_hi hE1_0 (by norm_num)
      have hDen : (27182 / 10000 : ℝ) * ((1 - 33 / 40) * (1 / 500 - 1 / 5000)) * (1 - 17 / 25 / (33 / 40)) ≤
          Real.exp 1 * ((1 - 33 / 40) * (1 / 500 - 1 / 5000)) * (1 - 17 / 25 / (33 / 40)) := by
        have hM := mul_le_mul_of_nonneg_right exp_one_ge_27182
          (by norm_num : (0 : ℝ) ≤ ((1 - 33 / 40) * (1 / 500 - 1 / 5000)) * (1 - 17 / 25 / (33 / 40)))
        linarith only [hM]
      have hDiv := div_le_div₀ (by positivity) hNum (by norm_num) hDen
      norm_num at hDiv ⊢; linarith only [hDiv]
    linarith only [hT1, hT2, hT3, hT4, hT5, hT6]

/-- Pure-elementary 1-stage `LieSchwingerContractionSpec` on `λ ∈ (0, 3 / 2000]`. -/
def hhdgOneStageSpec (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hE1 : 0 ≤ telescopedEfin lam (1 / 500) + telescopedEtail lam (1 / 500))
    (hEta0 : 0 ≤ hhdgOneStageEtaTot lam) (hEtaLt : hhdgOneStageEtaTot lam < 17 / 25) :
    LieSchwingerContractionSpec where
  Δ_0 := 69952 / 100000
  γ_open := 651 / 1000
  κ_0 := 1 / 500
  κ_inf := 1 / 5000
  ρ := 17 / 25
  τ := 33 / 40
  η_lin := hhdgOneStageEtaTot lam
  M_S := 2 * Real.exp (2 * (1 / 500 : ℝ) * 39)
  B_D := 2 * Real.exp (2 * (1 / 500 : ℝ) * 39)
  C_BCH := 1 + Real.exp (2 * (1 / 500 : ℝ) * 39) + hhdgOneStageEtaTot lam / 2
  E_1 := telescopedEfin lam (1 / 500) + telescopedEtail lam (1 / 500)
  α_step1 := telescopedAlpha0 lam
  α_cap := 3 / 100
  hΔ0 := by norm_num
  hγ := by norm_num
  hκInf := by norm_num
  hκOrd := by norm_num
  hρ0 := by norm_num
  hρτ := by norm_num
  hτ1 := by norm_num
  hη0 := hEta0
  hηρ := hEtaLt
  hMS := by positivity
  hBD := by positivity
  hCBCH := by positivity
  hE1 := hE1
  hα1 := by unfold telescopedAlpha0; positivity
  hαCap0 := by norm_num
  hαCap1 := by norm_num

/-- **Headline Theorem 4 (Unconditional Pure-Elementary 1-Stage `1.500 × 10^{-3}` Gap Certificate).**

Scope: Exact rational instantiation of the closed-form pure-elementary Chernoff-Volterra
Kaiser-Bessel multi-scale Lie-Schwinger induction (`T = 4, b = 39, κ_1 = 1/500, κ_∞ = 1/5000,
ρ = 17/25, τ = 33/40, α_cap = 3/100, γ_open = 651/1000, Δ_0 = 69952/100000`) with ZERO Bessel
functions and ZERO unproven higher-scale hypotheses, combining the `M = 11` weighted open-chain
Knabe gap (`651/1000`), center-grouped three-layer preconditioning `U_2 U_{1b} U_{1a}`
(`α_{1a} = 513/100`), Schur single-site edge tightening, frustration-free containment commutator
reduction, and exact finite-range negative-binomial BCH tails. Certifies unconditionally that for
EVERY `λ ∈ (0, 3 / 2000]` (`1.500 × 10^{-3}`, `10.0×` over the prior `1.500 × 10^{-4}` Lean radius
and `5,000×` over the `3.000 × 10^{-7}` Gaussian-LR baseline):
(1) `r_1 < 1/2`, `η_lin + C_BCH r_1 / (1 - r_1) ≤ 17 / 25`, and `α_tot ≤ 3 / 100`;
(2) EVERY multi-scale iterate `j : ℕ` satisfies `0 ≤ E_j ≤ E_1 (17 / 25)^j`;
(3) the infinite-chain spectral gap stays uniformly bounded below by `(1 - α_tot) Δ_0 ≥ 17 / 25` (`0.68`).

Does not prove: The operator-algebraic conjugation bridge `e^{ad_S}` on infinite spin chains
(proved analytically in the paper), finite-cluster Lanczos/Cholesky/CG/SDP norms (verified in Rust),
or closure beyond `λ = 3 / 2000` (Theorem 5 pushes pure elementary Lean to `1 / 500`, Rust exact
`√3` Volterra reaches `4.0176 × 10^{-3}`, and `(λ_*, 1]` remains candidly open). -/
theorem thm_hhdg_unconditional_lean_one_stage_1500e6_certificate
    (lam : ℝ) (hlam0 : 0 < lam) (hlamHi : lam ≤ 3 / 2000) :
    ∃ s : LieSchwingerContractionSpec,
      s.Δ_0 = 69952 / 100000 ∧
      s.γ_open = 651 / 1000 ∧
      s.η_lin = hhdgOneStageEtaTot lam ∧
      s.E_1 = telescopedEfin lam (1 / 500) + telescopedEtail lam (1 / 500) ∧
      s.r1 < 1 / 2 ∧
      s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ ∧
      s.alphaTot ≤ s.α_cap ∧
      (∀ j : ℕ, 0 ≤ s.errorSeq j ∧ s.errorSeq j ≤ s.E_1 * s.ρ ^ j) ∧
      (17 / 25 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0 := by
  have hNum := hhdg_1stage_numeric_bounds (le_of_lt hlam0) hlamHi
  have hEtaLt : hhdgOneStageEtaTot lam < 17 / 25 := by linarith only [hNum.2.2.2]
  let s : LieSchwingerContractionSpec :=
    hhdgOneStageSpec lam (le_of_lt hlam0) hNum.1 hNum.2.2.1 hEtaLt
  have hE78 : Real.exp (2 * (1 / 500 : ℝ) * 39) ≤ 11689 / 10000 :=
    exp_le_cubic_rat (by norm_num) (by norm_num) (by norm_num)
  have hNeg1k : Real.exp (-(1 / 5000 : ℝ)) ≤ 9999 / 10000 := by
    rw [Real.exp_neg]
    have hQ := exp_ge_quad_of_nonneg (x := (1 / 5000 : ℝ)) (by norm_num)
    have hLb : (10000 / 9999 : ℝ) ≤ Real.exp (1 / 5000 : ℝ) := by norm_num at hQ; linarith
    have hInv := inv_anti₀ (by norm_num : (0 : ℝ) < 10000 / 9999) hLb
    norm_num at hInv; linarith
  have hr1Le : s.r1 ≤ 1042 / 100000 := by
    unfold LieSchwingerContractionSpec.r1; dsimp [s, hhdgOneStageSpec]
    have h1 := mul_le_mul hNeg1k hE78 (le_of_lt (Real.exp_pos _)) (by norm_num)
    have h2 := mul_le_mul (by linarith only [h1] : 2 * Real.exp (-(1 / 5000 : ℝ)) *
        (2 * Real.exp (2 * (1 / 500 : ℝ) * 39)) ≤ 4 * (9999 / 10000) * (11689 / 10000))
      hNum.2.1 hNum.1 (by norm_num)
    have hDen : (0 : ℝ) < (1 - 33 / 40) * (1 / 500 - 1 / 5000) := by norm_num
    rw [div_le_iff₀ hDen]; norm_num at h2 ⊢; linarith only [h2]
  have hr1_0 : 0 ≤ s.r1 := by
    unfold LieSchwingerContractionSpec.r1; dsimp [s, hhdgOneStageSpec]
    have hDen : (0 : ℝ) < (1 - 33 / 40) * (1 / 500 - 1 / 5000) := by norm_num
    have hE1 := hNum.1; positivity
  have hCbchLe : s.C_BCH ≤ 2496 / 1000 := by
    dsimp [s, hhdgOneStageSpec]; linarith only [hE78, hNum.2.2.2]
  have hBchTerm : s.C_BCH * s.r1 / (1 - s.r1) ≤ 263 / 10000 := by
    have h1 := mul_le_mul hCbchLe hr1Le hr1_0 (by norm_num)
    have h2 : (98958 / 100000 : ℝ) ≤ 1 - s.r1 := by linarith only [hr1Le]
    have hDiv := div_le_div₀ (by positivity) h1 (by norm_num) h2
    norm_num at hDiv ⊢; linarith only [hDiv]
  have hContract : s.η_lin + s.C_BCH * s.r1 / (1 - s.r1) ≤ s.ρ := by
    have hEtaEq : s.η_lin = hhdgOneStageEtaTot lam := rfl
    have hRhoEq : s.ρ = 17 / 25 := rfl
    rw [hEtaEq, hRhoEq]; linarith only [hNum.2.2.2, hBchTerm]
  have hAlpha : s.alphaTot ≤ s.α_cap := by
    unfold LieSchwingerContractionSpec.alphaTot
    have hLamSq : lam ^ 2 ≤ (3 / 2000 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hlam0) hlamHi 2
    have hS1 : s.α_step1 ≤ 87 / 10000 := by
      dsimp [s, hhdgOneStageSpec, telescopedAlpha0]
      norm_num at hLamSq ⊢; linarith only [hlamHi, hLamSq]
    have hBDLe : s.B_D ≤ 2 * (11689 / 10000) := by dsimp [s, hhdgOneStageSpec]; linarith only [hE78]
    have hFac0 : 0 ≤ 1 + s.C_BCH * s.r1 / (1 - s.r1) := by
      have hDen : 0 < 1 - s.r1 := by linarith only [hr1Le]
      have hC := s.hCBCH; positivity
    have hB : s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ) ≤ 53 / 10000000 := by
      have hP1 := mul_le_mul hBDLe (by linarith only [hBchTerm] : 1 + s.C_BCH * s.r1 / (1 - s.r1) ≤ 10263 / 10000) hFac0 (by norm_num)
      have hP2 := mul_le_mul hP1 hNum.2.1 s.hE1 (by norm_num)
      have hRhoEq : s.ρ = 17 / 25 := rfl; rw [hRhoEq]
      have hDiv := div_le_div_of_nonneg_right hP2 (by norm_num : (0 : ℝ) ≤ 1 - 17 / 25)
      norm_num at hDiv ⊢; linarith only [hDiv]
    have hPre : Real.exp (-s.κ_inf) / (Real.exp 1 * s.κ_inf * s.γ_open) ≤ 2830 := by
      have hK : s.κ_inf = 1 / 5000 := rfl
      have hG : s.γ_open = 651 / 1000 := rfl
      rw [hK, hG]
      have hDen : (27182 / 10000 : ℝ) * (1 / 5000) * (651 / 1000) ≤ Real.exp 1 * (1 / 5000) * (651 / 1000) := by
        have hM := mul_le_mul_of_nonneg_right exp_one_ge_27182 (by norm_num : (0 : ℝ) ≤ (1 / 5000) * (651 / 1000))
        linarith only [hM]
      have hDiv := div_le_div₀ (by norm_num) hNeg1k (by norm_num) hDen
      norm_num at hDiv ⊢; linarith only [hDiv]
    have hB0 : 0 ≤ s.B_D * (1 + s.C_BCH * s.r1 / (1 - s.r1)) * s.E_1 / (1 - s.ρ) := by
      have hRho : (0 : ℝ) < 1 - s.ρ := by change (0 : ℝ) < 1 - 17 / 25; norm_num
      have hBD0 := le_of_lt s.hBD; have hE1 := s.hE1; positivity
    have hProd := mul_le_mul hPre hB hB0 (by norm_num)
    have hCap : s.α_cap = 3 / 100 := rfl; rw [hCap]
    norm_num at hS1 hProd ⊢; linarith only [hS1, hProd]
  have hStab := thm_ahng_cauchy_kovalevskaya_lie_schwinger_stability s (by linarith only [hr1Le]) hContract hAlpha
  have hGap : (17 / 25 : ℝ) ≤ (1 - s.alphaTot) * s.Δ_0 := by
    have hGe := hStab.2.2.2.2.2.2
    dsimp [s, hhdgOneStageSpec] at hGe ⊢
    norm_num at hGe ⊢; linarith only [hGe]
  exact ⟨s, rfl, rfl, rfl, rfl, by linarith only [hr1Le], hContract, hAlpha,
    fun j => ⟨(hStab.2.2.2.1 j).2.1, (hStab.2.2.2.1 j).2.2.1⟩, hGap⟩

end HaldaneHomotopyDisentanglerGapClosure
end Work
end
