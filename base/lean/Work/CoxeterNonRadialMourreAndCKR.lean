module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Work.Base.D4Roots
public import Work.Base.RealAnalysis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Radial Mourre Scattering, Birman-Schwinger Thresholds, and Simplicial `ℤ_2` Bosonization

Scope: Six constructive algebraic, spectral, scattering, and homological theorems extending radial
discrete Mourre theory, hyperbolic Coxeter scattering on `W(Γ_24)`, and 4D simplicial topology:

1. `thm_nmc_shifted_halfline_zero_defect_and_tree_branch_decomposition`:
   Proves the exact zero-defect half-line Mourre identity `[H_b, B_1] = (1/b)(4 b^2 I - H_b^2)`
   for the 1-shifted conjugate generator `B_1 = (1/2)((S - S^*)(X + I) + (X + I)(S - S^*))` on
   `ℓ^2(ℕ)` (eliminating the `-2 b P_0` boundary defect identically), proves strict zero-defect
   interior Mourre positivity and absence of finitely supported interior eigenfunctions, establishes
   the exact Allard-Froese non-radial orthogonal branch decoupling on `d`-regular trees `T_d`
   (`∑ w_j = 0` annihilates parent amplitude and restricts `A_{T_d}` to unperturbed `H_{√(d-1)}`),
   proves exact ball-dimension exhaustion for all `d ≥ 3` and all radii `R` (specializing to
   `d = 24`: `|B_1| = 25 = 2 + 23`, `|B_2| = 577 = 3 + 46 + 528`,
   `|B_3| = 13273 = 4 + 69 + 1056 + 12144`), and certifies that the global `B_1` defect on
   `bethe24Jacobi` has rank at most `3` solely on the single radial fiber.

2. `thm_nmc_universal_graded_horosphere_commutator_and_cusp_invariance`:
   For any finite graph (`Fin n`) with symmetric adjacency split `A = H_+ + H_0 + H_-`
   (`H_- = H_+^T`, `H_0 = H_0^T`) and height matrix `h` satisfying `[h, H_±] = ± H_±` and
   `[h, H_0] = 0`, proves skew-symmetry `B_horo^T = -B_horo` for
   `B_horo = (1/2)((H_+ - H_-) h + h (H_+ - H_-))`, proves the exact non-radial matrix commutator
   identity `[A, B_horo] = D^T D + ([H_-, H_+] h + h [H_-, H_+]) + (1/2)([H_0, D] h + h [H_0, D])`
   with `D = H_+ - H_-` and `D^T D ≥ 0`, isolates the exact sibling-projection obstruction
   `[H_-, H_+] = c (I - P_sib)` on non-radial branching fibers, and verifies directly on
   `Work.Base.D4.root24` and Minkowski reflections `F_a` of `W(Γ_24)` that the `6` parabolic
   cusp-stabilizer reflections (`r_{a, 0} = 1`) preserve `⟨F_a x, ξ_0⟩_η = ⟨x, ξ_0⟩_η` for every
   `x ∈ ℝ^{1,4}`, alongside the exact `[6, 12, 6]` cusp-step multiplicity census.

3. `thm_nmc_birman_schwinger_sherman_morrison_and_bethe_threshold`:
   Proves the exact rank-1 Birman-Schwinger eigenvalue equivalence
   `(∃ ψ ≠ 0, H_g ψ = λ ψ) ↔ g ⟨e, R e⟩ = 1` and Sherman-Morrison resolvent identity on arbitrary
   finite matrices `H_g = A + g |e⟩⟨e|`, derives the exact closed-form `d`-regular Bethe tree
   Green's function `G_0(d, z) = 2(d - 1) / ((d - 2) z + d √(z^2 - 4(d - 1)))` from branch
   self-consistency `S(z) = (z - (d - 1) S(z))⁻¹`, proves exact band-edge value
   `G_0(d, 2√(d-1)) = √(d-1)/(d-2)`, strict monotonicity, exact bound-state exclusion for all
   `|g| ≤ (d - 2)/√(d - 1)`, exact bound-state emergence at
   `z_*(d, g) = (d √(g^2 + 4) - (d - 2) g)/2 > 2√(d - 1)` for `g > (d - 2)/√(d - 1)`, and the
   exact `d = 24` rational enclosure `917/200 < g_crit(24) < 918/200`.

4. `thm_nmc_two_body_relative_bethe_and_unitary_cayley_contact`:
   Proves exact detailed balance and symmetrized reduction `H_2^{rel} = 2 H_{Bethe}` for
   translation-invariant two-body on-site contact interactions on `T_d` (`d ≥ 3`), proving exact
   doubled critical coupling `g_crit^{(2)}(d) = 2(d - 2)/√(d - 1)` (`917/100 < g_crit^{(2)}(24) < 918/100`),
   proves the exact unitary-to-Herglotz scalar Birman-Schwinger Cayley reduction
   `tan(θ/2) ⟨e, i(z I + U_0)(z I - U_0)^{-1} e⟩ = 1` for rank-1 phase perturbations
   `M = I + (e^{iθ} - 1)|e⟩⟨e|`, and proves the strict coupling margin
   `|ζ_18 - 1| = 2 sin(π/18) < 7/20`, `tan(π/18) < 3/17`, and `13 |ζ_18 - 1| < g_crit(24)`.

5. `thm_nmc_simplex4_steenrod_cup1_and_sq2_gauge_invariance`:
   On the oriented 4-simplex `Δ^4` over `ZMod 2`, proves exact coboundary nilpotency
   `δ_1 ∘ δ_0 = 0`, `δ_2 ∘ δ_1 = 0`, `δ_3 ∘ δ_2 = 0`, proves all three exact Steenrod higher
   cup-1 coboundary identities `(1, 1)`, `(1, 2)`, and `(2, 2)`
   (`δ(a ⌣_1 b) = a ⌣ b + b ⌣ a + δa ⌣_1 b + a ⌣_1 δb`), proves `δ_3(b ⌣_1 b) = 0` for every
   `2`-cocycle `b`, and proves exact cohomology gauge invariance of `Sq^2(b) = b ⌣ b` under
   `b ↦ b + δ_1 λ`.

6. `thm_nmc_ckr_fermionic_exchange_stabilizer_and_bosonic_control`:
   Constructs the exact `12`-qubit Pauli group `Pauli 12` over `ZMod 4 × (Fin 12 → ZMod 2)^2` on
   the octahedral 3-cell boundary `∂O_3` (`6` vertices, `12` edges, `8` triangular faces), proves
   exact involutions `U_e^2 = G_v^2 = B_f^2 = +I`, `∏_{v : Fin 6} G_v = +I`, exact universal
   commutation `[B_f, B_{f'}] = [B_f, U_e] = [B_f, G_v] = 0`, exact octahedral 3-cell stabilizer
   closure `∏_{f : Fin 8} B_f = +I`, exact 6-step T-junction fermionic exchange sign `W_T = -I`
   versus untwisted bosonic control `W_T^{bos} = +I`, and the exact dynamical 6-step hemisphere
   exchange identity `W_6^{dyn} = G_1 G_4 B_{f_0} B_{f_1} B_{f_4} B_{f_7}` versus bosonic
   `W_6^{bos} = B_{f_0}^{bos} B_{f_1}^{bos} B_{f_4}^{bos} B_{f_7}^{bos}`.

Does not prove: A global non-radial Mourre estimate covering the entire non-radial spectrum of the
loopy Coxeter group `W(Γ_24)` up to its spectral radius `ρ(A) ∈ [11.33, 11.44]`, thermodynamic
spontaneous plaquette locking on infinite 4D lattices, or continuum 4D spin-statistics theorems
(all remain candidly open beyond the finite-ball and exact algebraic results proved here).

Six public headline theorems:
1. `Work.CoxeterNonRadialMourreAndCKR.thm_nmc_shifted_halfline_zero_defect_and_tree_branch_decomposition`
2. `Work.CoxeterNonRadialMourreAndCKR.thm_nmc_universal_graded_horosphere_commutator_and_cusp_invariance`
3. `Work.CoxeterNonRadialMourreAndCKR.thm_nmc_birman_schwinger_sherman_morrison_and_bethe_threshold`
4. `Work.CoxeterNonRadialMourreAndCKR.thm_nmc_two_body_relative_bethe_and_unitary_cayley_contact`
5. `Work.CoxeterNonRadialMourreAndCKR.thm_nmc_simplex4_steenrod_cup1_and_sq2_gauge_invariance`
6. `Work.CoxeterNonRadialMourreAndCKR.thm_nmc_ckr_fermionic_exchange_stabilizer_and_bosonic_control`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace CoxeterNonRadialMourreAndCKR

open scoped Matrix

/-! ## Section 1: Zero-Defect Shifted Half-Line Mourre & Allard-Froese Non-Radial Tree Decomposition -/

/-- Free half-line Jacobi operator `(H_b ψ)_0 = b ψ_1`, `(H_b ψ)_{n+1} = b (ψ_n + ψ_{n+2})`. -/
def halfLineJacobi (b : ℝ) (ψ : ℕ → ℝ) : ℕ → ℝ
  | 0 => b * ψ 1
  | n + 1 => b * (ψ n + ψ (n + 2))

/-- 1-shifted discrete skew-adjoint Mourre conjugate generator
    `B_1 = (1/2)((S - S^*)(X + I) + (X + I)(S - S^*))` on `ℓ^2(ℕ)`:
    `(B_1 ψ)_0 = -(3/2) ψ_1`, `(B_1 ψ)_{n+1} = (n + 3/2) ψ_n - (n + 5/2) ψ_{n+2}`. -/
noncomputable def shiftedMourreB1 (ψ : ℕ → ℝ) : ℕ → ℝ
  | 0 => -(3 / 2 : ℝ) * ψ 1
  | n + 1 => ((n : ℝ) + 3 / 2) * ψ n - ((n : ℝ) + 5 / 2) * ψ (n + 2)

/-- Exact commutator `[H_b, B_1]` on `ℓ^2(ℕ)`. -/
noncomputable def commHB1 (b : ℝ) (ψ : ℕ → ℝ) (n : ℕ) : ℝ :=
  halfLineJacobi b (shiftedMourreB1 ψ) n - shiftedMourreB1 (halfLineJacobi b ψ) n

/-- Exact zero-defect algebraic commutator identity `[H_b, B_1] = (1/b)(4 b^2 I - H_b^2)`. -/
private theorem commHB1_exact_zero_defect {b : ℝ} (hb : b ≠ 0) (ψ : ℕ → ℝ) (n : ℕ) :
    commHB1 b ψ n = (4 * b ^ 2 * ψ n - halfLineJacobi b (halfLineJacobi b ψ) n) / b := by
  match n with
  | 0 =>
    simp only [commHB1, halfLineJacobi, shiftedMourreB1, Nat.cast_zero]
    field_simp [hb]; ring
  | 1 =>
    simp only [commHB1, halfLineJacobi, shiftedMourreB1, Nat.cast_zero, Nat.cast_one]
    field_simp [hb]; ring
  | k + 2 =>
    simp only [commHB1, halfLineJacobi, shiftedMourreB1]
    field_simp [hb]; push_cast; ring

/-- Symmetry of `halfLineJacobi b` on finite-support sequences `∀ k ≥ N, ψ k = 0`. -/
private theorem halfLineJacobi_sq_inner_eq (b : ℝ) (N : ℕ) (ψ : ℕ → ℝ)
    (hSupp : ∀ k, N ≤ k → ψ k = 0) :
    ∑ n ∈ Finset.range N, ψ n * halfLineJacobi b (halfLineJacobi b ψ) n =
      ∑ n ∈ Finset.range (N + 1), (halfLineJacobi b ψ n) ^ 2 := by
  have hSym : ∀ φ : ℕ → ℝ,
      ∑ n ∈ Finset.range N, ψ n * halfLineJacobi b φ n =
        ∑ n ∈ Finset.range (N + 1), halfLineJacobi b ψ n * φ n := by
    intro φ
    induction N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, Finset.sum_range_one]
      simp only [halfLineJacobi]
      rw [hSupp 1 (by omega)]
      ring
    | succ M _ =>
      have hLHS :
          ∑ n ∈ Finset.range (M + 1), ψ n * halfLineJacobi b φ n =
            (∑ n ∈ Finset.range M, b * ψ (n + 1) * φ n) +
            (∑ n ∈ Finset.range (M + 1), b * ψ n * φ (n + 1)) := by
        cases M with
        | zero =>
          simp [halfLineJacobi]; ring
        | succ m =>
          rw [Finset.sum_range_succ' (fun n => ψ n * halfLineJacobi b φ n) (m + 1)]
          simp only [halfLineJacobi]
          have hSplit :
              (∑ k ∈ Finset.range (m + 1), ψ (k + 1) * (b * (φ k + φ (k + 2)))) =
                (∑ k ∈ Finset.range (m + 1), b * ψ (k + 1) * φ k) +
                (∑ k ∈ Finset.range (m + 1), b * ψ (k + 1) * φ (k + 2)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hSplit, Finset.sum_range_succ' (fun n => b * ψ n * φ (n + 1)) (m + 1)]
          ring
      have hRHS :
          ∑ n ∈ Finset.range (M + 2), halfLineJacobi b ψ n * φ n =
            (∑ n ∈ Finset.range (M + 1), b * ψ (n + 1) * φ n) +
            (∑ n ∈ Finset.range (M + 1), b * ψ n * φ (n + 1)) := by
        rw [Finset.sum_range_succ' (fun n => halfLineJacobi b ψ n * φ n) (M + 1)]
        simp only [halfLineJacobi]
        have hSplit :
            (∑ k ∈ Finset.range (M + 1), b * (ψ k + ψ (k + 2)) * φ (k + 1)) =
              (∑ k ∈ Finset.range (M + 1), b * ψ k * φ (k + 1)) +
              (∑ k ∈ Finset.range (M + 1), b * ψ (k + 2) * φ (k + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hSplit, Finset.sum_range_succ' (fun n => b * ψ (n + 1) * φ n) M]
        have hZeroTop : b * ψ (M + 1 + 1) * φ (M + 1) = 0 := by
          rw [hSupp (M + 1 + 1) (by omega)]; ring
        have hShift :
            (∑ k ∈ Finset.range (M + 1), b * ψ (k + 2) * φ (k + 1)) =
              (∑ k ∈ Finset.range M, b * ψ (k + 2) * φ (k + 1)) +
                b * ψ (M + 2) * φ (M + 1) :=
          Finset.sum_range_succ _ M
        rw [hShift]
        have hZeroTop2 : b * ψ (M + 2) * φ (M + 1) = 0 := by
          rw [hSupp (M + 2) (by omega)]; ring
        rw [hZeroTop2, add_zero]
        ring
      rw [hLHS, hRHS]
      have hTail : (∑ n ∈ Finset.range (M + 1), b * ψ (n + 1) * φ n) =
          (∑ n ∈ Finset.range M, b * ψ (n + 1) * φ n) + b * ψ (M + 1) * φ M :=
        Finset.sum_range_succ _ M
      rw [hTail, hSupp (M + 1) (by omega)]
      ring
  simpa only [sq] using hSym (halfLineJacobi b ψ)

/-- Skew-symmetry of `shiftedMourreB1` on finite-support sequences: `∑_{n < N} ψ_n (B_1 ψ)_n = 0`. -/
private theorem shiftedMourreB1_skew_quad (N : ℕ) (ψ : ℕ → ℝ) (hSupp : ∀ k, N ≤ k → ψ k = 0) :
    ∑ n ∈ Finset.range N, ψ n * shiftedMourreB1 ψ n = 0 := by
  induction N with
  | zero => simp
  | succ M _ =>
    cases M with
    | zero =>
      rw [Finset.sum_range_one]
      simp only [shiftedMourreB1, hSupp 1 (by omega), mul_zero]
    | succ m =>
      have hSplit :
          ∑ n ∈ Finset.range (m + 2), ψ n * shiftedMourreB1 ψ n =
            (∑ n ∈ Finset.range (m + 1), ((n : ℝ) + 3 / 2) * ψ (n + 1) * ψ n) -
            (∑ n ∈ Finset.range (m + 2), ((n : ℝ) + 3 / 2) * ψ n * ψ (n + 1)) := by
        rw [Finset.sum_range_succ' (fun n => ψ n * shiftedMourreB1 ψ n) (m + 1)]
        rw [Finset.sum_range_succ' (fun n => ((n : ℝ) + 3 / 2) * ψ n * ψ (n + 1)) (m + 1)]
        simp only [shiftedMourreB1, Nat.cast_zero, zero_add]
        have hSub :
            (∑ k ∈ Finset.range (m + 1),
                ψ (k + 1) * (((k : ℝ) + 3 / 2) * ψ k - ((k : ℝ) + 5 / 2) * ψ (k + 2))) =
              (∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 3 / 2) * ψ (k + 1) * ψ k) -
              (∑ k ∈ Finset.range (m + 1), (((k + 1 : ℕ) : ℝ) + 3 / 2) * ψ (k + 1) * ψ (k + 2)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        rw [hSub]
        ring
      rw [hSplit, Finset.sum_range_succ (fun n => ((n : ℝ) + 3 / 2) * ψ n * ψ (n + 1)) (m + 1)]
      have hTop : (((m + 1 : ℕ) : ℝ) + 3 / 2) * ψ (m + 1) * ψ (m + 1 + 1) = 0 := by
        rw [hSupp (m + 1 + 1) (by omega)]; ring
      rw [hTop, add_zero]
      have hCongr :
          (∑ n ∈ Finset.range (m + 1), ((n : ℝ) + 3 / 2) * ψ (n + 1) * ψ n) =
            (∑ n ∈ Finset.range (m + 1), ((n : ℝ) + 3 / 2) * ψ n * ψ (n + 1)) :=
        Finset.sum_congr rfl fun n _ => by ring
      rw [hCongr, sub_self]

/-- Exact vertex cardinality of the radius-`R` ball `B_R(T_d)` on the `d`-regular tree `T_d`. -/
def treeBallCard (d R : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range R, d * (d - 1) ^ k

/-- Exact Allard-Froese orthogonal branch dimension sum on `B_R(T_d)`:
    radial fiber `(R + 1)` plus `(d - 1)` origin-child branches of length `R` plus
    `d (d - 1)^r (d - 2)` branches of length `R - 1 - r` rooted at shell `r + 1`. -/
def treeBranchDimSum (d R : ℕ) : ℕ :=
  (R + 1) + (d - 1) * R +
    ∑ r ∈ Finset.range (R - 1), d * (d - 1) ^ r * (d - 2) * (R - 1 - r)

/-- Exact finite-shell telescoping identity proving Allard-Froese branch exhaustion for all `d ≥ 3`
    and all radii `R : ℕ`: `treeBranchDimSum d R = treeBallCard d R`. -/
private theorem treeBranchDimSum_eq_treeBallCard (d : ℕ) (hd : 3 ≤ d) (R : ℕ) :
    treeBranchDimSum d R = treeBallCard d R := by
  induction R with
  | zero =>
    simp [treeBranchDimSum, treeBallCard]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [treeBranchDimSum, treeBallCard, Nat.zero_add, Nat.sub_self, Finset.range_zero,
        Finset.sum_empty, Finset.sum_range_one, pow_zero, mul_one]
      omega
    | succ m =>
      have hStepBall : treeBallCard d (m + 2) = treeBallCard d (m + 1) + d * (d - 1) ^ (m + 1) := by
        unfold treeBallCard
        rw [Finset.sum_range_succ]
        omega
      have hGeo :
          ∑ r ∈ Finset.range (m + 1), d * (d - 1) ^ r * (d - 2) =
            d * (d - 1) ^ (m + 1) - d := by
        clear ih hStepBall
        induction m with
        | zero =>
          simp only [Finset.sum_range_one, pow_zero, mul_one, pow_one]
          have hMul : d * (d - 2) + d = d * (d - 1) := by
            have h1 : (d - 2) + 1 = d - 1 := by omega
            calc d * (d - 2) + d = d * ((d - 2) + 1) := by ring
              _ = d * (d - 1) := by rw [h1]
          omega
        | succ t iht =>
          rw [Finset.sum_range_succ, iht]
          have hGe : d ≤ d * (d - 1) ^ (t + 1) := by
            have hPowPos : 1 ≤ (d - 1) ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
            calc d = d * 1 := (Nat.mul_one d).symm
              _ ≤ d * (d - 1) ^ (t + 1) := Nat.mul_le_mul_left d hPowPos
          have hSplit :
              d * (d - 1) ^ (t + 1) + d * (d - 1) ^ (t + 1) * (d - 2) =
                d * (d - 1) ^ (t + 2) := by
            have h1 : 1 + (d - 2) = d - 1 := by omega
            calc d * (d - 1) ^ (t + 1) + d * (d - 1) ^ (t + 1) * (d - 2)
                = d * (d - 1) ^ (t + 1) * (1 + (d - 2)) := by ring
              _ = d * (d - 1) ^ (t + 1) * (d - 1) := by rw [h1]
              _ = d * (d - 1) ^ (t + 2) := by rw [pow_succ]; ring
          omega
      have hStepBranch :
          treeBranchDimSum d (m + 2) =
            treeBranchDimSum d (m + 1) + d + ∑ r ∈ Finset.range (m + 1), d * (d - 1) ^ r * (d - 2) := by
        unfold treeBranchDimSum
        simp only [Nat.add_sub_cancel]
        have hSumSucc :
            (∑ r ∈ Finset.range (m + 1), d * (d - 1) ^ r * (d - 2) * (m + 1 - r)) =
              (∑ r ∈ Finset.range m, d * (d - 1) ^ r * (d - 2) * (m - r)) +
              (∑ r ∈ Finset.range (m + 1), d * (d - 1) ^ r * (d - 2)) := by
          rw [Finset.sum_range_succ (fun r => d * (d - 1) ^ r * (d - 2) * (m + 1 - r)) m]
          rw [Finset.sum_range_succ (fun r => d * (d - 1) ^ r * (d - 2)) m]
          have hLast : m + 1 - m = 1 := by omega
          rw [hLast, mul_one]
          have hBody :
              (∑ r ∈ Finset.range m, d * (d - 1) ^ r * (d - 2) * (m + 1 - r)) =
                (∑ r ∈ Finset.range m, d * (d - 1) ^ r * (d - 2) * (m - r)) +
                (∑ r ∈ Finset.range m, d * (d - 1) ^ r * (d - 2)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hlt : r < m := Finset.mem_range.mp hr
            have hSub : m + 1 - r = (m - r) + 1 := by omega
            rw [hSub, Nat.mul_add, Nat.mul_one]
          rw [hBody]
          omega
        rw [hSumSucc]
        have hLin : (m + 2 + 1) + (d - 1) * (m + 2) = (m + 1 + 1) + (d - 1) * (m + 1) + d := by
          have hdm : (d - 1) + 1 = d := by omega
          calc (m + 2 + 1) + (d - 1) * (m + 2)
              = (m + 1 + 1) + (d - 1) * (m + 1) + ((d - 1) + 1) := by ring
            _ = (m + 1 + 1) + (d - 1) * (m + 1) + d := by rw [hdm]
        omega
      have hGe : d ≤ d * (d - 1) ^ (m + 1) := by
        have hPowPos : 1 ≤ (d - 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        calc d = d * 1 := (Nat.mul_one d).symm
          _ ≤ d * (d - 1) ^ (m + 1) := Nat.mul_le_mul_left d hPowPos
      rw [hStepBranch, hGeo, ih, hStepBall]
      omega

/-- Exact `24`-regular Bethe tree radial Jacobi operator (`b_0 = √24`, `b_n = √23` for `n ≥ 1`). -/
noncomputable def bethe24RadJacobi (ψ : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.sqrt 24 * ψ 1
  | 1 => Real.sqrt 24 * ψ 0 + Real.sqrt 23 * ψ 2
  | n + 2 => Real.sqrt 23 * (ψ (n + 1) + ψ (n + 3))

/-- Exact `B_1` Mourre defect on the single radial fiber `bethe24RadJacobi`. -/
noncomputable def bethe24RadDefectB1 (ψ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (bethe24RadJacobi (shiftedMourreB1 ψ) n - shiftedMourreB1 (bethe24RadJacobi ψ) n) -
    (92 * ψ n - bethe24RadJacobi (bethe24RadJacobi ψ) n) / Real.sqrt 23

/-- **Headline Theorem 1:** Exact zero-defect half-line Mourre commutator polynomial for the
    1-shifted conjugate `B_1`, strict zero-defect interior Mourre positivity and absence of
    finitely supported interior eigenfunctions, exact Allard-Froese non-radial orthogonal branch
    decoupling (`∑ w_j = 0` annihilates parent amplitude and induces exact `H_{√(d-1)}` with zero
    boundary defect), exact finite-ball dimension exhaustion `treeBranchDimSum d R = treeBallCard d R`
    for all `d ≥ 3` and all `R` (with `d = 24` values `25, 577, 13273`), and exact rank-`≤ 3`
    radial-only `B_1` defect on `T_{24}`.

    Scope: Proves that the direct sum `B_full = B_1|_{H_rad} ⊕ ⨁ B_1|_{H_{v,j}}` eliminates all
    infinitely many non-radial boundary defects on `ℓ^2(T_d)` identically, leaving only a rank-`≤ 3`
    defect on the single radial fiber `H_rad`.
    Does not prove: A non-radial Mourre estimate on the loopy Coxeter graph `W(Γ_24)` (where 4-cycles
    couple sibling branches; analyzed in Theorem 2 and the companion numerical suite). -/
theorem thm_nmc_shifted_halfline_zero_defect_and_tree_branch_decomposition :
    (∀ (b : ℝ), b ≠ 0 → ∀ (ψ : ℕ → ℝ) (n : ℕ),
      commHB1 b ψ n = (4 * b ^ 2 * ψ n - halfLineJacobi b (halfLineJacobi b ψ) n) / b) ∧
    (∀ (b E_max : ℝ) (N : ℕ) (ψ : ℕ → ℝ),
      0 < b → 0 ≤ E_max → E_max < 2 * b →
      (∀ k, N ≤ k → ψ k = 0) →
      (∑ n ∈ Finset.range (N + 1), (halfLineJacobi b ψ n) ^ 2) ≤
        E_max ^ 2 * (∑ n ∈ Finset.range N, (ψ n) ^ 2) →
      0 < (4 * b ^ 2 - E_max ^ 2) / b ∧
      ((4 * b ^ 2 - E_max ^ 2) / b) * (∑ n ∈ Finset.range N, (ψ n) ^ 2) ≤
        ∑ n ∈ Finset.range N, ψ n * commHB1 b ψ n) ∧
    (∀ (b E : ℝ) (N : ℕ) (ψ : ℕ → ℝ),
      0 < b → |E| < 2 * b →
      (∀ k, N ≤ k → ψ k = 0) →
      (∀ n, halfLineJacobi b ψ n = E * ψ n) →
      ∀ n, ψ n = 0) ∧
    (∀ (m d : ℕ) (w : Fin m → ℝ) (φ : ℕ → ℝ),
      3 ≤ d → (∑ j : Fin m, w j) = 0 →
      (∑ j : Fin m, w j * φ 0) = 0 ∧
      (∀ (j : Fin m) (n : ℕ),
        let q : ℝ := (d - 1 : ℝ)
        let s : ℝ := Real.sqrt q
        let amp : ℕ → ℝ := fun k => w j * φ k / (s ^ k)
        amp 0 = w j * φ 0 ∧
        (s * amp 1 = w j * halfLineJacobi s φ 0 / s ^ 0) ∧
        (q * amp (n + 2) + amp n = w j * halfLineJacobi s φ (n + 1) / s ^ (n + 1)))) ∧
    (∀ (d R : ℕ), 3 ≤ d → treeBranchDimSum d R = treeBallCard d R) ∧
    (treeBallCard 24 1 = 25 ∧ treeBallCard 24 2 = 577 ∧ treeBallCard 24 3 = 13273) ∧
    (∀ (ψ : ℕ → ℝ) (n : ℕ), 3 ≤ n → bethe24RadDefectB1 ψ n = 0) := by
  refine ⟨fun b hb ψ n => commHB1_exact_zero_defect hb ψ n, ?_, ?_, ?_,
    fun d R hd => treeBranchDimSum_eq_treeBallCard d hd R, ?_, ?_⟩
  · intro b E_max N ψ hb hE0 hELt hSupp hSpec
    have hC0Pos : 0 < (4 * b ^ 2 - E_max ^ 2) / b :=
      div_pos (by nlinarith) hb
    have hbNe : b ≠ 0 := ne_of_gt hb
    have hSum :
        ∑ n ∈ Finset.range N, ψ n * commHB1 b ψ n =
          (1 / b) * (4 * b ^ 2 * (∑ n ∈ Finset.range N, (ψ n) ^ 2) -
            (∑ n ∈ Finset.range (N + 1), (halfLineJacobi b ψ n) ^ 2)) := by
      have hRewrite :
          ∑ n ∈ Finset.range N, ψ n * commHB1 b ψ n =
            ∑ n ∈ Finset.range N,
              (1 / b) * (4 * b ^ 2 * (ψ n) ^ 2 - ψ n * halfLineJacobi b (halfLineJacobi b ψ) n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [commHB1_exact_zero_defect hbNe ψ n]
        field_simp [hbNe]
      rw [hRewrite, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        halfLineJacobi_sq_inner_eq b N ψ hSupp]
    refine ⟨hC0Pos, ?_⟩
    rw [hSum]
    have hDiff : (4 * b ^ 2 - E_max ^ 2) * (∑ n ∈ Finset.range N, (ψ n) ^ 2) ≤
        4 * b ^ 2 * (∑ n ∈ Finset.range N, (ψ n) ^ 2) -
          (∑ n ∈ Finset.range (N + 1), (halfLineJacobi b ψ n) ^ 2) := by linarith
    have hMul := mul_le_mul_of_nonneg_left hDiff (le_of_lt (one_div_pos.mpr hb))
    linarith [show ((4 * b ^ 2 - E_max ^ 2) / b) * (∑ n ∈ Finset.range N, (ψ n) ^ 2) =
        1 / b * ((4 * b ^ 2 - E_max ^ 2) * (∑ n ∈ Finset.range N, (ψ n) ^ 2)) by ring]
  · intro b E N ψ hb hEabs hSupp hEig
    -- Virial identity on finite support: ∑_{n < N} ψ_n ([H_b, B_1] ψ)_n = 0.
    have hVirial : ∑ n ∈ Finset.range N, ψ n * commHB1 b ψ n = 0 := by
      have hH : ∀ φ : ℕ → ℝ,
          ∑ n ∈ Finset.range N, ψ n * halfLineJacobi b φ n =
            E * ∑ n ∈ Finset.range (N + 1), ψ n * φ n := by
        intro φ
        -- Symmetry of halfLineJacobi using finite support of ψ:
        have hSym :
            ∑ n ∈ Finset.range N, ψ n * halfLineJacobi b φ n =
              ∑ n ∈ Finset.range (N + 1), halfLineJacobi b ψ n * φ n := by
          clear hEig hEabs
          induction N with
          | zero =>
            rw [Finset.range_zero, Finset.sum_empty, Finset.sum_range_one]
            simp only [halfLineJacobi, hSupp 1 (by omega), mul_zero, zero_mul]
          | succ M _ =>
            have hLHS :
                ∑ n ∈ Finset.range (M + 1), ψ n * halfLineJacobi b φ n =
                  (∑ n ∈ Finset.range M, b * ψ (n + 1) * φ n) +
                  (∑ n ∈ Finset.range (M + 1), b * ψ n * φ (n + 1)) := by
              cases M with
              | zero => simp [halfLineJacobi]; ring
              | succ m =>
                rw [Finset.sum_range_succ' (fun n => ψ n * halfLineJacobi b φ n) (m + 1)]
                simp only [halfLineJacobi]
                have hS :
                    (∑ k ∈ Finset.range (m + 1), ψ (k + 1) * (b * (φ k + φ (k + 2)))) =
                      (∑ k ∈ Finset.range (m + 1), b * ψ (k + 1) * φ k) +
                      (∑ k ∈ Finset.range (m + 1), b * ψ (k + 1) * φ (k + 2)) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun k _ => by ring
                rw [hS, Finset.sum_range_succ' (fun n => b * ψ n * φ (n + 1)) (m + 1)]
                ring
            have hRHS :
                ∑ n ∈ Finset.range (M + 2), halfLineJacobi b ψ n * φ n =
                  (∑ n ∈ Finset.range (M + 1), b * ψ (n + 1) * φ n) +
                  (∑ n ∈ Finset.range (M + 1), b * ψ n * φ (n + 1)) := by
              rw [Finset.sum_range_succ' (fun n => halfLineJacobi b ψ n * φ n) (M + 1)]
              simp only [halfLineJacobi]
              have hS :
                  (∑ k ∈ Finset.range (M + 1), b * (ψ k + ψ (k + 2)) * φ (k + 1)) =
                    (∑ k ∈ Finset.range (M + 1), b * ψ k * φ (k + 1)) +
                    (∑ k ∈ Finset.range (M + 1), b * ψ (k + 2) * φ (k + 1)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => by ring
              rw [hS, Finset.sum_range_succ' (fun n => b * ψ (n + 1) * φ n) M]
              rw [Finset.sum_range_succ (fun k => b * ψ (k + 2) * φ (k + 1)) M]
              have hZ1 : b * ψ (M + 1 + 1) * φ (M + 1) = 0 := by rw [hSupp (M + 1 + 1) (by omega)]; ring
              have hZ2 : b * ψ (M + 2) * φ (M + 1) = 0 := by rw [hSupp (M + 2) (by omega)]; ring
              rw [hZ1, hZ2, add_zero]
              ring
            rw [hLHS, hRHS, Finset.sum_range_succ (fun n => b * ψ (n + 1) * φ n) M,
              hSupp (M + 1) (by omega)]
            ring
        rw [hSym, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hEig n]; ring
      have hTerm1 := hH (shiftedMourreB1 ψ)
      have hZeroB : ∑ n ∈ Finset.range (N + 1), ψ n * shiftedMourreB1 ψ n = 0 :=
        shiftedMourreB1_skew_quad (N + 1) ψ (fun k hk => hSupp k (by omega))
      have hTerm2 : ∑ n ∈ Finset.range N, ψ n * shiftedMourreB1 (halfLineJacobi b ψ) n = 0 := by
        have hEq :
            ∑ n ∈ Finset.range N, ψ n * shiftedMourreB1 (halfLineJacobi b ψ) n =
              E * ∑ n ∈ Finset.range N, ψ n * shiftedMourreB1 ψ n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          have hScale : shiftedMourreB1 (halfLineJacobi b ψ) n = E * shiftedMourreB1 ψ n := by
            cases n with
            | zero => simp only [shiftedMourreB1, hEig 1]; ring
            | succ k => simp only [shiftedMourreB1, hEig k, hEig (k + 2)]; ring
          rw [hScale]; ring
        rw [hEq, shiftedMourreB1_skew_quad N ψ hSupp, mul_zero]
      have hExpand :
          ∑ n ∈ Finset.range N, ψ n * commHB1 b ψ n =
            (∑ n ∈ Finset.range N, ψ n * halfLineJacobi b (shiftedMourreB1 ψ) n) -
            (∑ n ∈ Finset.range N, ψ n * shiftedMourreB1 (halfLineJacobi b ψ) n) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by unfold commHB1; ring
      rw [hExpand, hTerm1, hZeroB, mul_zero, hTerm2, sub_self]
    -- On the other hand, `[H_b, B_1]` equals `((4 b^2 - E^2) / b) ∑ ψ_n^2`.
    have hbNe : b ≠ 0 := ne_of_gt hb
    have hNormEq :
        ∑ n ∈ Finset.range N, ψ n * commHB1 b ψ n =
          ((4 * b ^ 2 - E ^ 2) / b) * ∑ n ∈ Finset.range N, (ψ n) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [commHB1_exact_zero_defect hbNe ψ n, hEig n]
      have hEig2 : halfLineJacobi b (fun k => E * ψ k) n = E ^ 2 * ψ n := by
        have hLin : halfLineJacobi b (fun k => E * ψ k) n = E * halfLineJacobi b ψ n := by
          cases n with
          | zero => simp only [halfLineJacobi]; ring
          | succ k => simp only [halfLineJacobi]; ring
        rw [hLin, hEig n]; ring
      have hSub : halfLineJacobi b (halfLineJacobi b ψ) n = E ^ 2 * ψ n := by
        have hFn : halfLineJacobi b ψ = fun k => E * ψ k := funext hEig
        rw [hFn, hEig2]
      rw [hSub]
      field_simp [hbNe]
      ring
    have hCoeffPos : 0 < (4 * b ^ 2 - E ^ 2) / b := by
      have hE2 : E ^ 2 < (2 * b) ^ 2 := by
        have := sq_lt_sq.mpr (by rw [abs_of_pos (by linarith : 0 < 2 * b)]; exact hEabs)
        exact this
      exact div_pos (by nlinarith) hb
    have hSumZero : ∑ n ∈ Finset.range N, (ψ n) ^ 2 = 0 := by
      rw [hVirial] at hNormEq
      have hMulZero := (mul_eq_zero.mp hNormEq.symm)
      exact hMulZero.resolve_left (ne_of_gt hCoeffPos)
    intro n
    by_cases hn : n < N
    · have hSqZero : (ψ n) ^ 2 = 0 := by
        have hAll := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (ψ k))).mp hSumZero
        exact hAll n (Finset.mem_range.mpr hn)
      exact sq_eq_zero_iff.mp hSqZero
    · exact hSupp n (by omega)
  · intro m d w φ hd hw
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_mul, hw, zero_mul]
    · intro j n
      dsimp only
      have hqPos : (0 : ℝ) < (d - 1 : ℝ) := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hsPos : 0 < Real.sqrt (d - 1 : ℝ) := Real.sqrt_pos.mpr hqPos
      have hsNe : Real.sqrt (d - 1 : ℝ) ≠ 0 := ne_of_gt hsPos
      have hsSq : Real.sqrt (d - 1 : ℝ) ^ 2 = (d - 1 : ℝ) := Real.sq_sqrt (le_of_lt hqPos)
      refine ⟨by simp, ?_, ?_⟩
      · simp only [halfLineJacobi, pow_zero, pow_one, div_one]
        field_simp [hsNe]
      · simp only [halfLineJacobi]
        have hp1 : Real.sqrt (d - 1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hsNe
        have hp2 : Real.sqrt (d - 1 : ℝ) ^ (n + 2) =
            Real.sqrt (d - 1 : ℝ) ^ n * (d - 1 : ℝ) := by
          rw [pow_add, hsSq]
        have hp1' : Real.sqrt (d - 1 : ℝ) ^ (n + 1) =
            Real.sqrt (d - 1 : ℝ) ^ n * Real.sqrt (d - 1 : ℝ) := by
          rw [pow_succ]
        have hpn : Real.sqrt (d - 1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ hsNe
        rw [hp2, hp1']
        field_simp [hpn, hsNe, ne_of_gt hqPos]
        ring_nf
        rw [hsSq]
        ring
  · refine ⟨by decide, by decide, by decide⟩
  · intro ψ n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h23Pos : (0 : ℝ) < Real.sqrt 23 := Real.sqrt_pos.mpr (by norm_num)
    have h23Ne : Real.sqrt 23 ≠ 0 := ne_of_gt h23Pos
    have h23Sq : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
    have hAt1 : ∀ (φ : ℕ → ℝ) (m : ℕ),
        bethe24RadJacobi φ (m + 2) = Real.sqrt 23 * (φ (m + 1) + φ (m + 3)) :=
      fun _ _ => rfl
    unfold bethe24RadDefectB1
    have hMain : bethe24RadJacobi (shiftedMourreB1 ψ) (k + 3) =
        Real.sqrt 23 * (shiftedMourreB1 ψ (k + 2) + shiftedMourreB1 ψ (k + 4)) := rfl
    have hMourre : shiftedMourreB1 (bethe24RadJacobi ψ) (k + 3) =
        ((k + 2 : ℕ) + 3 / 2 : ℝ) * bethe24RadJacobi ψ (k + 2) -
          ((k + 2 : ℕ) + 5 / 2 : ℝ) * bethe24RadJacobi ψ (k + 4) := rfl
    have hSq : bethe24RadJacobi (bethe24RadJacobi ψ) (k + 3) =
        Real.sqrt 23 * (bethe24RadJacobi ψ (k + 2) + bethe24RadJacobi ψ (k + 4)) := rfl
    rw [hMain, hMourre, hSq]
    simp only [hAt1, shiftedMourreB1]
    field_simp [h23Ne]
    push_cast
    ring_nf
    rw [h23Sq]
    ring

/-! ## Section 2: Universal Graded Horosphere Commutator & `W(Γ_24)` Parabolic Cusp Invariance -/

/-- Real Minkowski pairing `⟨x, y⟩_η = -x_0 y_0 + ∑_{μ : Fin 4} x_{μ+1} y_{μ+1}` on `ℝ^{1,4}`. -/
def minkowskiDot (x y : Fin 5 → ℝ) : ℝ :=
  -x 0 * y 0 + ∑ μ : Fin 4, x μ.succ * y μ.succ

/-- Spacelike mirror normal `m_a = (1, r_a)` for facet `a : Fin 24` of the hyperbolic 24-cell. -/
def facetMirror (a : Fin 24) : Fin 5 → ℝ :=
  Fin.cases 1 (fun μ => (Work.Base.D4.root24 a μ : ℝ))

/-- Hyperboloid facet reflection `F_a(x) = x - 2 ⟨x, m_a⟩_η m_a` generating `W(Γ_24)`. -/
def facetReflect (a : Fin 24) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => x i - 2 * minkowskiDot x (facetMirror a) * facetMirror a i

/-- Canonical ideal cusp `ξ_0 = (1, 1, 0, 0, 0)` on the future light cone `∂ℍ⁴`. -/
def idealCusp0 : Fin 5 → ℝ :=
  ![1, 1, 0, 0, 0]

/-- Skew-symmetric horospherical conjugate operator `B_horo = (1/2)((H_+ - H_-) h + h (H_+ - H_-))`. -/
noncomputable def horoConjMat {n : ℕ} (Hp Hm Hmat : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • ((Hp - Hm) * Hmat + Hmat * (Hp - Hm))

/-- Count of `D_4` roots with fixed first coordinate `c ∈ {1, 0, -1}`. -/
def cuspStepCount (c : ℤ) : ℕ :=
  ((List.finRange 24).filter fun a => decide (Work.Base.D4.root24 a 0 = c)).length

/-- **Headline Theorem 2:** Universal non-radial graded-graph horosphere commutator identity:
    for ANY finite matrix split `A = H_+ + H_0 + H_-` (`H_- = H_+^T`, `H_0 = H_0^T`) and symmetric
    height matrix `H` satisfying `H H_+ - H_+ H = H_+`, `H H_- - H_- H = -H_-`, `H H_0 - H_0 H = 0`,
    proves exact skew-symmetry `B_horo^T = -B_horo`, exact algebraic commutator decomposition
    `A B_horo - B_horo A = D^T D + ([H_-, H_+] H + H [H_-, H_+]) + (1/2)([H_0, D] H + H [H_0, D])`
    with `D = H_+ - H_-` and `0 ≤ ⟨ψ, (D^T D) ψ⟩`, isolates the exact sibling-projection defect
    `[H_-, H_+] = c (1 - P_sib)` separating radial (`0`) from non-radial (`c`) modes, and certifies
    directly on `Work.Base.D4.root24` that all `6` cusp-stabilizer reflections (`r_{a,0} = 1`)
    preserve `⟨F_a x, ξ_0⟩_η = ⟨x, ξ_0⟩_η` for every `x ∈ ℝ^{1,4}` with exact `[6, 12, 6]` split.

    Scope: Holds on every finite graded graph without radial projection, explaining algebraically
    why a global horosphere height produces an unbounded sibling-projection obstruction on trees
    and isolating the horizontal horosphere commutator `[H_0, D]` on loopy graphs.
    Does not prove: Positivity of `[A, B_horo]` on the full non-radial space of `W(Γ_24)`. -/
theorem thm_nmc_universal_graded_horosphere_commutator_and_cusp_invariance :
    (∀ {n : ℕ} (Hp H0 Hm Hmat : Matrix (Fin n) (Fin n) ℝ),
      Hm = Hpᵀ → H0ᵀ = H0 → Hmatᵀ = Hmat →
      Hmat * Hp - Hp * Hmat = Hp →
      Hmat * Hm - Hm * Hmat = -Hm →
      Hmat * H0 - H0 * Hmat = 0 →
      let A := Hp + H0 + Hm
      let D := Hp - Hm
      let B := horoConjMat Hp Hm Hmat
      let commN := Hm * Hp - Hp * Hm
      let commH0 := H0 * D - D * H0
      Bᵀ = -B ∧
      A * B - B * A =
        Dᵀ * D + (commN * Hmat + Hmat * commN) +
          (1 / 2 : ℝ) • (commH0 * Hmat + Hmat * commH0) ∧
      (∀ ψ : Fin n → ℝ, 0 ≤ dotProduct ψ ((Dᵀ * D) *ᵥ ψ))) ∧
    (∀ {n : ℕ} (Hp Hm Psib : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      Hm * Hp = c • (1 : Matrix (Fin n) (Fin n) ℝ) →
      Hp * Hm = c • Psib →
      (Hm * Hp - Hp * Hm = c • ((1 : Matrix (Fin n) (Fin n) ℝ) - Psib)) ∧
      (∀ ψ : Fin n → ℝ, Psib *ᵥ ψ = ψ → (Hm * Hp - Hp * Hm) *ᵥ ψ = 0) ∧
      (∀ ψ : Fin n → ℝ, Psib *ᵥ ψ = 0 → (Hm * Hp - Hp * Hm) *ᵥ ψ = c • ψ)) ∧
    (∀ (a : Fin 24) (x : Fin 5 → ℝ),
      Work.Base.D4.root24 a 0 = 1 →
      minkowskiDot (facetReflect a x) idealCusp0 = minkowskiDot x idealCusp0) ∧
    (cuspStepCount 1 = 6 ∧ cuspStepCount 0 = 12 ∧ cuspStepCount (-1) = 6) := by
  refine ⟨?_, ?_, ?_, ⟨by decide, by decide, by decide⟩⟩
  · intro n Hp H0 Hm Hmat hHm _hH0 hHmat hHpH hHmH hH0H
    dsimp only
    have hDtrans : (Hp - Hm)ᵀ = -(Hp - Hm) := by
      rw [Matrix.transpose_sub, hHm, Matrix.transpose_transpose]
      ext i j; simp; ring
    have hBskew : (horoConjMat Hp Hm Hmat)ᵀ = -horoConjMat Hp Hm Hmat := by
      unfold horoConjMat
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        hDtrans, hHmat]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
        smul_eq_mul]
      rw [Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      have h1 : (∑ x : Fin n, Hmat i x * -(Hp - Hm) x j) =
          -(∑ x : Fin n, Hmat i x * (Hp - Hm) x j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : (∑ x : Fin n, -(Hp - Hm) i x * Hmat x j) =
          -(∑ x : Fin n, (Hp - Hm) i x * Hmat x j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2]
      ring
    have hScommH : (Hp + Hm) * Hmat - Hmat * (Hp + Hm) = -(Hp - Hm) := by
      have h1 : Hp * Hmat = Hmat * Hp - Hp := by
        ext i j
        have := congrFun (congrFun hHpH i) j
        simp only [Matrix.sub_apply] at this
        linarith
      have h2 : Hm * Hmat = Hmat * Hm + Hm := by
        ext i j
        have := congrFun (congrFun hHmH i) j
        simp only [Matrix.sub_apply, Matrix.neg_apply] at this
        linarith
      rw [Matrix.add_mul, Matrix.mul_add, h1, h2]
      ext i j; simp; ring
    have hScommD : (Hp + Hm) * (Hp - Hm) - (Hp - Hm) * (Hp + Hm) =
        (2 : ℝ) • (Hm * Hp - Hp * Hm) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.mul_add]
      ext i j; simp; ring
    have hH0commH : H0 * Hmat = Hmat * H0 := by
      ext i j
      have := congrFun (congrFun hH0H i) j
      simp only [Matrix.sub_apply, Matrix.zero_apply] at this
      linarith
    have hDsq : (Hp - Hm)ᵀ * (Hp - Hm) = -((Hp - Hm) * (Hp - Hm)) := by
      rw [hDtrans, Matrix.neg_mul]
    have hComm :
        (Hp + H0 + Hm) * horoConjMat Hp Hm Hmat - horoConjMat Hp Hm Hmat * (Hp + H0 + Hm) =
          (Hp - Hm)ᵀ * (Hp - Hm) +
            ((Hm * Hp - Hp * Hm) * Hmat + Hmat * (Hm * Hp - Hp * Hm)) +
            (1 / 2 : ℝ) • ((H0 * (Hp - Hm) - (Hp - Hm) * H0) * Hmat +
              Hmat * (H0 * (Hp - Hm) - (Hp - Hm) * H0)) := by
      set S := Hp + Hm
      set D := Hp - Hm
      have hAeq : Hp + H0 + Hm = S + H0 := by
        ext i j; simp only [S, Matrix.add_apply]; ring
      rw [hAeq]
      unfold horoConjMat
      -- Expand [S + H0, (1/2)(D H + H D)] = (1/2)([S, D H + H D] + [H0, D H + H D]).
      have hPartS :
          S * (D * Hmat + Hmat * D) - (D * Hmat + Hmat * D) * S =
            (2 : ℝ) • ((Hm * Hp - Hp * Hm) * Hmat + Hmat * (Hm * Hp - Hp * Hm)) -
              (2 : ℝ) • (D * D) := by
        have hId :
            S * (D * Hmat + Hmat * D) - (D * Hmat + Hmat * D) * S =
              (S * D - D * S) * Hmat + Hmat * (S * D - D * S) +
                D * (S * Hmat - Hmat * S) + (S * Hmat - Hmat * S) * D := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
        rw [hId, hScommD, hScommH]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
          Matrix.mul_apply, smul_eq_mul]
        have hN1 : (∑ x : Fin n, D i x * -D x j) = -(∑ x : Fin n, D i x * D x j) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hN2 : (∑ x : Fin n, -D i x * D x j) = -(∑ x : Fin n, D i x * D x j) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hM1 : (∑ x : Fin n, 2 * (Hm * Hp - Hp * Hm) i x * Hmat x j) =
            2 * ∑ x : Fin n, (Hm * Hp - Hp * Hm) i x * Hmat x j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hM2 : (∑ x : Fin n, Hmat i x * (2 * (Hm * Hp - Hp * Hm) x j)) =
            2 * ∑ x : Fin n, Hmat i x * (Hm * Hp - Hp * Hm) x j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hN1, hN2, hM1, hM2]
        ring
      have hPartH0 :
          H0 * (D * Hmat + Hmat * D) - (D * Hmat + Hmat * D) * H0 =
            (H0 * D - D * H0) * Hmat + Hmat * (H0 * D - D * H0) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        have h1 : H0 * (Hmat * D) = Hmat * (H0 * D) := by
          rw [← Matrix.mul_assoc, hH0commH, Matrix.mul_assoc]
        have h2 : D * (Hmat * H0) = D * (H0 * Hmat) := by rw [← hH0commH]
        rw [h1, h2]
        abel
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.add_mul, Matrix.mul_add]
      have hSplit :
          (S * (D * Hmat + Hmat * D) + H0 * (D * Hmat + Hmat * D)) -
              ((D * Hmat + Hmat * D) * S + (D * Hmat + Hmat * D) * H0) =
            (S * (D * Hmat + Hmat * D) - (D * Hmat + Hmat * D) * S) +
              (H0 * (D * Hmat + Hmat * D) - (D * Hmat + Hmat * D) * H0) := by abel
      rw [hSplit, hPartS, hPartH0, hDsq]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
    refine ⟨hBskew, hComm, ?_⟩
    intro ψ
    have hQuad : dotProduct ψ (((Hp - Hm)ᵀ * (Hp - Hm)) *ᵥ ψ) =
        ∑ i : Fin n, ((Hp - Hm) *ᵥ ψ) i ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hQuad]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · intro n Hp Hm Psib c h1 h2
    have hDiff : Hm * Hp - Hp * Hm = c • ((1 : Matrix (Fin n) (Fin n) ℝ) - Psib) := by
      rw [h1, h2, ← smul_sub]
    refine ⟨hDiff, ?_, ?_⟩
    · intro ψ hRad
      rw [hDiff, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hRad, sub_self,
        smul_zero]
    · intro ψ hOrth
      rw [hDiff, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hOrth, sub_zero]
  · intro a x ha0
    -- Compute ⟨facetMirror a, idealCusp0⟩_η = -1 + root24 a 0 = 0!
    have hOrth : minkowskiDot (facetMirror a) idealCusp0 = 0 := by
      unfold minkowskiDot facetMirror idealCusp0
      simp only [Fin.sum_univ_four, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, ha0, Int.cast_one]
      ring
    have hLin : minkowskiDot (facetReflect a x) idealCusp0 =
        minkowskiDot x idealCusp0 -
          2 * minkowskiDot x (facetMirror a) * minkowskiDot (facetMirror a) idealCusp0 := by
      unfold minkowskiDot facetReflect
      simp only [Fin.sum_univ_four]
      ring
    rw [hLin, hOrth, mul_zero, sub_zero]

/-! ## Section 3: Exact Birman-Schwinger Thresholds & Closed-Form `d`-Regular Bethe Green's Function -/

/-- Closed-form branch Green's function `S(d, z) = (z - √(z^2 - 4(d - 1))) / (2(d - 1))`. -/
noncomputable def betheBranchG (d : ℕ) (z : ℝ) : ℝ :=
  (z - Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1))) / (2 * ((d : ℝ) - 1))

/-- Closed-form root diagonal Green's function
    `G_0(d, z) = 2(d - 1) / ((d - 2) z + d √(z^2 - 4(d - 1)))`. -/
noncomputable def betheRootG0 (d : ℕ) (z : ℝ) : ℝ :=
  2 * ((d : ℝ) - 1) / (((d : ℝ) - 2) * z + (d : ℝ) * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1)))

/-- Exact critical single-site contact coupling `g_crit(d) = (d - 2) / √(d - 1)` on `T_d`. -/
noncomputable def betheCritG (d : ℕ) : ℝ :=
  ((d : ℝ) - 2) / Real.sqrt ((d : ℝ) - 1)

/-- Exact closed-form bound-state eigenvalue `z_*(d, g) = (d √(g^2 + 4) - (d - 2) g) / 2`
    for `g > g_crit(d)` on `T_d`. -/
noncomputable def betheBoundEnergy (d : ℕ) (g : ℝ) : ℝ :=
  ((d : ℝ) * Real.sqrt (g ^ 2 + 4) - ((d : ℝ) - 2) * g) / 2

/-- **Headline Theorem 3:** Exact finite-matrix rank-1 Birman-Schwinger equivalence and
    Sherman-Morrison resolvent identity, plus the exact closed-form `d`-regular Bethe tree Green's
    function `G_0(d, z)`, branch self-consistency `(d - 1) S^2 - z S + 1 = 0`, exact band-edge
    value `G_0(d, 2√(d-1)) = √(d-1)/(d-2)`, strict monotonicity and bound-state exclusion for
    `|g| ≤ (d - 2)/√(d - 1)`, exact bound-state existence at
    `z_*(d, g) = (d √(g^2 + 4) - (d - 2) g)/2 > 2√(d - 1)` for `g > (d - 2)/√(d - 1)`, and the
    exact `d = 24` rational enclosure `917/200 < g_crit(24) < 918/200`.

    Scope: Completely characterizes rank-1 contact eigenvalues on arbitrary finite matrices and on
    the infinite `d`-regular Bethe tree `T_d` (`d ≥ 3`).
    Does not prove: The exact numerical critical coupling on the loopy Coxeter graph `W(Γ_24)`
    (audited separately in the companion Rust suite). -/
theorem thm_nmc_birman_schwinger_sherman_morrison_and_bethe_threshold :
    (∀ {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) (lam g : ℝ),
      g ≠ 0 →
      (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A) * R = 1 →
      R * (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A) = 1 →
      let Hg := A + g • Matrix.vecMulVec e e
      let G0 := dotProduct e (R *ᵥ e)
      ((∃ ψ : Fin n → ℝ, ψ ≠ 0 ∧ Hg *ᵥ ψ = lam • ψ) ↔ g * G0 = 1) ∧
      (1 - g * G0 ≠ 0 →
        let Rg := R + (g / (1 - g * G0)) • Matrix.vecMulVec (R *ᵥ e) (Rᵀ *ᵥ e)
        (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - Hg) * Rg = 1)) ∧
    (∀ (d : ℕ) (z : ℝ), 3 ≤ d → 2 * Real.sqrt ((d : ℝ) - 1) ≤ z →
      let S := betheBranchG d z
      ((d : ℝ) - 1) * S ^ 2 - z * S + 1 = 0 ∧
      (z - (d : ℝ) * S) * betheRootG0 d z = 1 ∧
      betheRootG0 d (2 * Real.sqrt ((d : ℝ) - 1)) = Real.sqrt ((d : ℝ) - 1) / ((d : ℝ) - 2)) ∧
    (∀ (d : ℕ) (z : ℝ), 3 ≤ d → 2 * Real.sqrt ((d : ℝ) - 1) < z →
      0 < betheRootG0 d z ∧
      betheRootG0 d z < Real.sqrt ((d : ℝ) - 1) / ((d : ℝ) - 2) ∧
      (∀ g : ℝ, |g| ≤ betheCritG d → g * betheRootG0 d z ≠ 1)) ∧
    (∀ (d : ℕ) (g : ℝ), 3 ≤ d → betheCritG d < g →
      2 * Real.sqrt ((d : ℝ) - 1) < betheBoundEnergy d g ∧
      g * betheRootG0 d (betheBoundEnergy d g) = 1) ∧
    ((917 / 200 : ℝ) < betheCritG 24 ∧ betheCritG 24 < (918 / 200 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n A R e lam g hg hRright hRleft
    dsimp only
    have hRank1MulVec : ∀ v : Fin n → ℝ,
        (Matrix.vecMulVec e e) *ᵥ v = dotProduct e v • e := by
      intro v; ext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
      refine congrArg (e i * ·) (Finset.sum_congr rfl fun j _ => mul_comm (e j) (v j))
    constructor
    · constructor
      · rintro ⟨ψ, hψNe, hEig⟩
        have hDiff : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A) *ᵥ ψ =
            (g * dotProduct e ψ) • e := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          have h1 : A *ᵥ ψ + (g * dotProduct e ψ) • e = lam • ψ := by
            simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, hRank1MulVec, smul_smul] using hEig
          ext i
          have hi := congrFun h1 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        have hPsi : ψ = (g * dotProduct e ψ) • (R *ᵥ e) := by
          have h := congrArg (fun v => R *ᵥ v) hDiff
          rw [Matrix.mulVec_mulVec, hRleft, Matrix.one_mulVec, Matrix.mulVec_smul] at h
          exact h
        have hDotNe : dotProduct e ψ ≠ 0 := by
          intro hZero
          apply hψNe
          rw [hPsi, hZero, mul_zero, zero_smul]
        have hDotEq : dotProduct e ψ = (g * dotProduct e ψ) * dotProduct e (R *ᵥ e) := by
          conv_lhs => rw [hPsi]
          rw [dotProduct_smul, smul_eq_mul]
        have hCancel : (1 - g * dotProduct e (R *ᵥ e)) * dotProduct e ψ = 0 := by linarith
        have hZero := (mul_eq_zero.mp hCancel).resolve_right hDotNe
        linarith
      · intro hBS
        refine ⟨R *ᵥ e, ?_, ?_⟩
        · intro hZero
          have hDot0 : dotProduct e (R *ᵥ e) = 0 := by rw [hZero, dotProduct_zero]
          rw [hDot0, mul_zero] at hBS
          norm_num at hBS
        · have hAR : A *ᵥ (R *ᵥ e) = lam • (R *ᵥ e) - e := by
            have h1 : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A) *ᵥ (R *ᵥ e) = e := by
              rw [Matrix.mulVec_mulVec, hRright, Matrix.one_mulVec]
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
            ext i
            have hi := congrFun h1 i
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            linarith
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, hRank1MulVec, smul_smul, hBS, one_smul, hAR]
          ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · intro hDenNe
      set c := g / (1 - g * dotProduct e (R *ᵥ e))
      have hMulVecVec :
          ∀ (u v w : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
            M * Matrix.vecMulVec u v = Matrix.vecMulVec (M *ᵥ u) v := by
        intro u v w M
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hRankRank :
          Matrix.vecMulVec e e * Matrix.vecMulVec (R *ᵥ e) (Rᵀ *ᵥ e) =
            dotProduct e (R *ᵥ e) • Matrix.vecMulVec e (Rᵀ *ᵥ e) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
          dotProduct]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hRankR :
          Matrix.vecMulVec e e * R = Matrix.vecMulVec e (Rᵀ *ᵥ e) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hSplit :
          lam • (1 : Matrix (Fin n) (Fin n) ℝ) - (A + g • Matrix.vecMulVec e e) =
            (lam • 1 - A) - g • Matrix.vecMulVec e e := by
        ext i j; simp; ring
      rw [hSplit, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hRright, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hMulVecVec (R *ᵥ e) (Rᵀ *ᵥ e) e _,
        Matrix.mulVec_mulVec, hRright, Matrix.one_mulVec, hRankR, hRankRank]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hCoeff : c - g - g * (c * dotProduct e (R *ᵥ e)) = 0 := by
        dsimp only [c]
        field_simp [hDenNe]
        ring
      linear_combination Matrix.vecMulVec e (Rᵀ *ᵥ e) i j * hCoeff
  · intro d z hd hz
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdm1Pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hdm2Pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
    have hRadNN : 0 ≤ z ^ 2 - 4 * ((d : ℝ) - 1) := by
      have hSq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 ≤ z ^ 2 := by
        nlinarith [Real.sqrt_nonneg ((d : ℝ) - 1)]
      rw [mul_pow, Real.sq_sqrt (le_of_lt hdm1Pos)] at hSq
      linarith
    have hRadSq : Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1)) ^ 2 = z ^ 2 - 4 * ((d : ℝ) - 1) :=
      Real.sq_sqrt hRadNN
    have hDenSNe : 2 * ((d : ℝ) - 1) ≠ 0 := by linarith
    have hDenGPos : 0 < ((d : ℝ) - 2) * z + (d : ℝ) * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1)) := by
      have hzPos : 0 < z := lt_of_lt_of_le (by positivity) hz
      have hRtNN : 0 ≤ Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1)) := Real.sqrt_nonneg _
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · unfold betheBranchG
      field_simp [hDenSNe]
      nlinarith [hRadSq]
    · unfold betheBranchG betheRootG0
      have hEq : z - (d : ℝ) * ((z - Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1))) / (2 * ((d : ℝ) - 1))) =
          (((d : ℝ) - 2) * z + (d : ℝ) * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1))) / (2 * ((d : ℝ) - 1)) := by
        field_simp [hDenSNe]; ring
      rw [hEq]
      field_simp [hDenSNe, ne_of_gt hDenGPos]
    · unfold betheRootG0
      have hZeroRad : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 - 4 * ((d : ℝ) - 1) = 0 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hdm1Pos)]; ring
      rw [hZeroRad, Real.sqrt_zero, mul_zero, add_zero]
      have hsPos : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr hdm1Pos
      have hsSq : Real.sqrt ((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (le_of_lt hdm1Pos)
      field_simp [ne_of_gt hdm2Pos, ne_of_gt hsPos]
      nlinarith [hsSq]
  · intro d z hd hz
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdm1Pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hdm2Pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
    have hsPos : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr hdm1Pos
    have hsSq : Real.sqrt ((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (le_of_lt hdm1Pos)
    have hRadPos : 0 < z ^ 2 - 4 * ((d : ℝ) - 1) := by
      have hSq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 < z ^ 2 := by nlinarith
      rw [mul_pow, hsSq] at hSq
      linarith
    have hRtPos : 0 < Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1)) := Real.sqrt_pos.mpr hRadPos
    have hDenPos : 0 < ((d : ℝ) - 2) * z + (d : ℝ) * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1)) := by
      have hzPos : 0 < z := lt_trans (by positivity) hz
      nlinarith
    have hGPos : 0 < betheRootG0 d z := by
      unfold betheRootG0
      exact div_pos (by linarith) hDenPos
    have hGLt : betheRootG0 d z < Real.sqrt ((d : ℝ) - 1) / ((d : ℝ) - 2) := by
      unfold betheRootG0
      rw [div_lt_div_iff₀ hDenPos hdm2Pos]
      have hLow : 2 * ((d : ℝ) - 2) * Real.sqrt ((d : ℝ) - 1) <
          ((d : ℝ) - 2) * z + (d : ℝ) * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1)) := by
        nlinarith
      have hProd : 2 * ((d : ℝ) - 1) * ((d : ℝ) - 2) =
          Real.sqrt ((d : ℝ) - 1) * (2 * ((d : ℝ) - 2) * Real.sqrt ((d : ℝ) - 1)) := by
        nlinarith [hsSq]
      rw [hProd]
      exact mul_lt_mul_of_pos_left hLow hsPos
    refine ⟨hGPos, hGLt, ?_⟩
    intro g hg hEq
    have hAbs : |g * betheRootG0 d z| = |g| * betheRootG0 d z := by
      rw [abs_mul, abs_of_pos hGPos]
    have hProdLt : |g| * betheRootG0 d z < 1 := by
      have h1 : |g| * betheRootG0 d z ≤ betheCritG d * betheRootG0 d z :=
        mul_le_mul_of_nonneg_right hg (le_of_lt hGPos)
      have hCritPos : 0 < betheCritG d := div_pos hdm2Pos hsPos
      have h2 : betheCritG d * betheRootG0 d z <
          betheCritG d * (Real.sqrt ((d : ℝ) - 1) / ((d : ℝ) - 2)) :=
        mul_lt_mul_of_pos_left hGLt hCritPos
      have h3 : betheCritG d * (Real.sqrt ((d : ℝ) - 1) / ((d : ℝ) - 2)) = 1 := by
        unfold betheCritG
        field_simp [ne_of_gt hdm2Pos, ne_of_gt hsPos]
      linarith
    rw [hEq, abs_one] at hAbs
    linarith
  · intro d g hd hg
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdm1Pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hdm2Pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
    have hsPos : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr hdm1Pos
    have hsSq : Real.sqrt ((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (le_of_lt hdm1Pos)
    have hCritPos : 0 < betheCritG d := div_pos hdm2Pos hsPos
    have hgPos : 0 < g := lt_trans hCritPos hg
    have hgMul : (d : ℝ) - 2 < g * Real.sqrt ((d : ℝ) - 1) := by
      unfold betheCritG at hg
      exact (div_lt_iff₀ hsPos).mp hg
    have hg2 : ((d : ℝ) - 2) ^ 2 < g ^ 2 * ((d : ℝ) - 1) := by
      have hSq : ((d : ℝ) - 2) ^ 2 < (g * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by nlinarith
      rw [mul_pow, hsSq] at hSq
      exact hSq
    have hR4Pos : 0 < Real.sqrt (g ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hR4Sq : Real.sqrt (g ^ 2 + 4) ^ 2 = g ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hzGt : 2 * Real.sqrt ((d : ℝ) - 1) < betheBoundEnergy d g := by
      unfold betheBoundEnergy
      have hSqDiff :
          (((d : ℝ) - 2) * g + 4 * Real.sqrt ((d : ℝ) - 1)) ^ 2 <
            ((d : ℝ) * Real.sqrt (g ^ 2 + 4)) ^ 2 := by
        rw [mul_pow, hR4Sq]
        have hAlg :
            (d : ℝ) ^ 2 * (g ^ 2 + 4) -
              (((d : ℝ) - 2) * g + 4 * Real.sqrt ((d : ℝ) - 1)) ^ 2 =
            4 * (g * Real.sqrt ((d : ℝ) - 1) - ((d : ℝ) - 2)) ^ 2 := by
          ring_nf; rw [hsSq]; ring
        have hPos : 0 < 4 * (g * Real.sqrt ((d : ℝ) - 1) - ((d : ℝ) - 2)) ^ 2 := by
          have : 0 < g * Real.sqrt ((d : ℝ) - 1) - ((d : ℝ) - 2) := by linarith
          positivity
        linarith
      have hRHSpos : 0 < (d : ℝ) * Real.sqrt (g ^ 2 + 4) := by positivity
      have hLHSnn : 0 ≤ ((d : ℝ) - 2) * g + 4 * Real.sqrt ((d : ℝ) - 1) := by positivity
      have hStrict : ((d : ℝ) - 2) * g + 4 * Real.sqrt ((d : ℝ) - 1) <
          (d : ℝ) * Real.sqrt (g ^ 2 + 4) := by nlinarith
      linarith
    refine ⟨hzGt, ?_⟩
    -- Prove `g * betheRootG0 d (betheBoundEnergy d g) = 1` by verifying the exact square root!
    set z := betheBoundEnergy d g
    have hTargetPos : 0 < 2 * ((d : ℝ) - 1) * g - ((d : ℝ) - 2) * z := by
      have hEq : 2 * ((d : ℝ) - 1) * g - ((d : ℝ) - 2) * z =
          ((d : ℝ) / 2) * ((d : ℝ) * g - ((d : ℝ) - 2) * Real.sqrt (g ^ 2 + 4)) := by
        dsimp only [z, betheBoundEnergy]; ring
      rw [hEq]
      have hSqCmp : (((d : ℝ) - 2) * Real.sqrt (g ^ 2 + 4)) ^ 2 < ((d : ℝ) * g) ^ 2 := by
        rw [mul_pow, hR4Sq]
        have hGap : ((d : ℝ) * g) ^ 2 - ((d : ℝ) - 2) ^ 2 * (g ^ 2 + 4) =
            4 * (g ^ 2 * ((d : ℝ) - 1) - ((d : ℝ) - 2) ^ 2) := by ring
        linarith
      have hInPos : 0 < (d : ℝ) * g - ((d : ℝ) - 2) * Real.sqrt (g ^ 2 + 4) := by
        nlinarith [mul_pos hdm2Pos hR4Pos]
      positivity
    have hSqrtEq :
        (d : ℝ) * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1)) =
          2 * ((d : ℝ) - 1) * g - ((d : ℝ) - 2) * z := by
      have hDPos : (0 : ℝ) < (d : ℝ) := by linarith
      have hSqEq : ((d : ℝ) * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1))) ^ 2 =
          (2 * ((d : ℝ) - 1) * g - ((d : ℝ) - 2) * z) ^ 2 := by
        have hRadNN : 0 ≤ z ^ 2 - 4 * ((d : ℝ) - 1) := by
          have hSq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 ≤ z ^ 2 := by nlinarith
          rw [mul_pow, hsSq] at hSq; linarith
        rw [mul_pow, Real.sq_sqrt hRadNN]
        -- Note `z` satisfies `z^2 + (d - 2) g z - ((d - 1) g^2 + d^2) = 0`.
        have hQuadZ : z ^ 2 + ((d : ℝ) - 2) * g * z - (((d : ℝ) - 1) * g ^ 2 + (d : ℝ) ^ 2) = 0 := by
          dsimp only [z, betheBoundEnergy]
          have hExpand :
              (((d : ℝ) * Real.sqrt (g ^ 2 + 4) - ((d : ℝ) - 2) * g) / 2) ^ 2 =
                ((d : ℝ) ^ 2 * Real.sqrt (g ^ 2 + 4) ^ 2 -
                  2 * (d : ℝ) * ((d : ℝ) - 2) * g * Real.sqrt (g ^ 2 + 4) +
                  ((d : ℝ) - 2) ^ 2 * g ^ 2) / 4 := by ring
          rw [hExpand, hR4Sq]
          ring
        linear_combination 4 * ((d : ℝ) - 1) * hQuadZ
      have hLHSnn : 0 ≤ (d : ℝ) * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1)) := by positivity
      nlinarith
    unfold betheRootG0
    have hDenEq : ((d : ℝ) - 2) * z + (d : ℝ) * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1)) =
        2 * ((d : ℝ) - 1) * g := by linarith
    rw [hDenEq]
    have hNe : 2 * ((d : ℝ) - 1) * g ≠ 0 := by positivity
    field_simp [hNe]
  · unfold betheCritG
    have h23Pos : (0 : ℝ) < Real.sqrt 23 := Real.sqrt_pos.mpr (by norm_num)
    have h23Sq : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
    have hLo : (917 / 200 : ℝ) * Real.sqrt 23 < 22 := by
      have hSq : ((917 / 200 : ℝ) * Real.sqrt 23) ^ 2 < (22 : ℝ) ^ 2 := by
        rw [mul_pow, h23Sq]; norm_num
      nlinarith
    have hHi : (22 : ℝ) < (918 / 200 : ℝ) * Real.sqrt 23 := by
      have hSq : (22 : ℝ) ^ 2 < ((918 / 200 : ℝ) * Real.sqrt 23) ^ 2 := by
        rw [mul_pow, h23Sq]; norm_num
      nlinarith
    constructor
    · rw [lt_div_iff₀ h23Pos]; norm_num; exact hLo
    · rw [div_lt_iff₀ h23Pos]; norm_num; exact hHi

/-! ## Section 4: Two-Body Relative-Distance Bethe Reduction & Unitary Cayley-Herglotz Contact -/

/-- Exact pair-shell multiplicity `N_r` on the `d`-regular tree `T_d`:
    `N_0 = 1`, `N_{r+1} = d (d - 1)^r`. -/
def treePairShell (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => d * (d - 1) ^ r

/-- Exact 1-body radial Bethe Jacobi operator on `T_d` (`b_0 = √d`, `b_r = √(d-1)` for `r ≥ 1`). -/
noncomputable def betheRadD (d : ℕ) (ψ : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (d : ℝ) * ψ 1
  | 1 => Real.sqrt (d : ℝ) * ψ 0 + Real.sqrt ((d : ℝ) - 1) * ψ 2
  | r + 2 => Real.sqrt ((d : ℝ) - 1) * (ψ (r + 1) + ψ (r + 3))

/-- Exact 2-body relative-distance Jacobi operator on `T_d`
    (`b_0^{(2)} = 2 √d`, `b_r^{(2)} = 2 √(d-1)` for `r ≥ 1`). -/
noncomputable def twoBodyRelBetheD (d : ℕ) (ψ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2 * Real.sqrt (d : ℝ) * ψ 1
  | 1 => 2 * Real.sqrt (d : ℝ) * ψ 0 + 2 * Real.sqrt ((d : ℝ) - 1) * ψ 2
  | r + 2 => 2 * Real.sqrt ((d : ℝ) - 1) * (ψ (r + 1) + ψ (r + 3))

/-- Hermitian inner product `⟨u, v⟩ = ∑_i conj(u_i) v_i` on `Fin n → ℂ`. -/
def innerC {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, starRingEnd ℂ (u i) * v i

/-- **Headline Theorem 4:** Exact two-body relative-distance reduction on `T_d` and unitary
    rank-1 Cayley-Herglotz contact threshold:
    (1) Exact detailed balance `N_0 · (2 d) = N_1 · 2` and `N_{r+1} · (2(d-1)) = N_{r+2} · 2`,
        exact operator scaling `twoBodyRelBetheD d ψ r = 2 * betheRadD d ψ r`, exact 2-body
        Green's function scaling `G_2^{rel}(d, z) = (1/2) G_0(d, z/2)`, doubled critical coupling
        `g_crit^{(2)}(d) = 2 g_crit(d)` (`917/100 < g_crit^{(2)}(24) < 918/100`), and exact
        2-body bound-state emergence at `z = 2 z_*(d, g/2)` for `g > 2 g_crit(d)`;
    (2) Exact unitary rank-1 contact Cayley-Herglotz equivalence: for any `U_0, R ∈ M_n(ℂ)` with
        `R (z I - U_0) = I`, unit vector `e` (`⟨e, e⟩ = 1`), and phase `ζ = e^{i θ}`
        (`sin(θ/2) ≠ 0`, `cos(θ/2) ≠ 0`), `(ζ - 1) ⟨e, U_0 R e⟩ = 1` holds iff
        `tan(θ/2) ⟨e, i (z I + U_0) R e⟩ = 1`;
    (3) Exact `ζ_18 = e^{i π/9}` coupling margin against `T_24`: `2 sin(π/18) < 7/20`,
        `tan(π/18) < 3/17`, and `13 * (2 sin(π/18)) < g_crit(24)`.

    Scope: Reduces both translation-invariant 2-body contact scattering on `T_d` and unitary
    rank-1 phase defects to scalar Birman-Schwinger thresholds.
    Does not prove: Two-body contact bound-state thresholds on loopy `W(Γ_24)` (audited
    numerically on `B_2` in the companion Rust suite). -/
theorem thm_nmc_two_body_relative_bethe_and_unitary_cayley_contact :
    (∀ (d : ℕ), 3 ≤ d →
      treePairShell d 0 * (2 * d) = treePairShell d 1 * 2 ∧
      (∀ r : ℕ, treePairShell d (r + 1) * (2 * (d - 1)) = treePairShell d (r + 2) * 2) ∧
      (∀ (ψ : ℕ → ℝ) (r : ℕ), twoBodyRelBetheD d ψ r = 2 * betheRadD d ψ r) ∧
      (∀ g : ℝ, 2 * betheCritG d < g →
        4 * Real.sqrt ((d : ℝ) - 1) < 2 * betheBoundEnergy d (g / 2) ∧
        g * ((1 / 2 : ℝ) * betheRootG0 d ((2 * betheBoundEnergy d (g / 2)) / 2)) = 1)) ∧
    ((917 / 100 : ℝ) < 2 * betheCritG 24 ∧ 2 * betheCritG 24 < (918 / 100 : ℝ)) ∧
    (∀ {n : ℕ} (U0 R : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (e : Fin n → ℂ) (θ : ℝ),
      R * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - U0) = 1 →
      innerC e e = 1 →
      Real.sin (θ / 2) ≠ 0 →
      Real.cos (θ / 2) ≠ 0 →
      let ζ := Work.Base.RealAnalysis.phaseC θ
      let tanHalf : ℂ := ((Real.sin (θ / 2) / Real.cos (θ / 2) : ℝ) : ℂ)
      let cayleyOp := Complex.I • ((z • (1 : Matrix (Fin n) (Fin n) ℂ) + U0) * R)
      ((ζ - 1) * innerC e ((U0 * R) *ᵥ e) = 1 ↔ tanHalf * innerC e (cayleyOp *ᵥ e) = 1)) ∧
    (2 * Real.sin (Real.pi / 18) < (7 / 20 : ℝ) ∧
     Real.sin (Real.pi / 18) / Real.cos (Real.pi / 18) < (3 / 17 : ℝ) ∧
     13 * (2 * Real.sin (Real.pi / 18)) < betheCritG 24) := by
  have hThm3 := thm_nmc_birman_schwinger_sherman_morrison_and_bethe_threshold
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [treePairShell, pow_zero, mul_one]; ring
    · intro r; simp only [treePairShell, pow_succ]; ring
    · intro ψ r
      cases r with
      | zero => simp only [twoBodyRelBetheD, betheRadD]; ring
      | succ k =>
        cases k with
        | zero => simp only [twoBodyRelBetheD, betheRadD]; ring
        | succ m => simp only [twoBodyRelBetheD, betheRadD]; ring
    · intro g hg
      have hHalf : betheCritG d < g / 2 := by linarith
      have hBS := hThm3.2.2.2.1 d (g / 2) hd hHalf
      refine ⟨by linarith [hBS.1], ?_⟩
      have hSimp : (2 * betheBoundEnergy d (g / 2)) / 2 = betheBoundEnergy d (g / 2) := by ring
      rw [hSimp]
      linarith [hBS.2]
  · exact ⟨by linarith [hThm3.2.2.2.2.1], by linarith [hThm3.2.2.2.2.2]⟩
  · intro n U0 R z e θ hRes hUnit hSinNe hCosNe
    dsimp only
    -- First establish the matrix identity `2 U_0 R + 1 = (z • 1 + U_0) R`.
    have hMatCay : (2 : ℂ) • (U0 * R) + 1 = (z • (1 : Matrix (Fin n) (Fin n) ℂ) + U0) * R := by
      have h1 : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - U0) * R = 1 := by
        --Wait: we were given left inverse `R (z - U_0) = 1`, which in finite dim implies right inverse!
        exact Matrix.mul_eq_one_comm.mp hRes
      calc (2 : ℂ) • (U0 * R) + 1
          = (2 : ℂ) • (U0 * R) + (z • (1 : Matrix (Fin n) (Fin n) ℂ) - U0) * R := by rw [h1]
        _ = (z • (1 : Matrix (Fin n) (Fin n) ℂ) + U0) * R := by
            rw [Matrix.sub_mul, Matrix.add_mul]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
    -- Next establish `(phaseC θ - 1) * (-1/2 - (i/2) cot(θ/2)) = 1`.
    have hPhaseInv :
        (Work.Base.RealAnalysis.phaseC θ - 1) *
          ((-(1 / 2 : ℝ) : ℂ) - ((Real.cos (θ / 2) / Real.sin (θ / 2) / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Work.Base.RealAnalysis.phaseC_eq]
      have hCos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Work.Base.RealAnalysis.two_sin_sq_half θ; linarith
      have hSin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have h := Real.sin_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h; exact h
      have hSC := Real.sin_sq_add_cos_sq (θ / 2)
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
          Complex.sub_im, Complex.add_im, Complex.mul_im]
        rw [hCos2, hSin2]
        field_simp [hSinNe]
        nlinarith [hSC]
      · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
          Complex.sub_im, Complex.add_im, Complex.mul_im]
        rw [hCos2, hSin2]
        field_simp [hSinNe]
        ring
    -- Relate `innerC e (cayleyOp *ᵥ e)` to `innerC e ((U0 * R) *ᵥ e)`:
    -- `innerC e (cayleyOp *ᵥ e) = I * (2 * innerC e ((U0 * R) *ᵥ e) + 1)`.
    have hInnerCay :
        innerC e ((Complex.I • ((z • (1 : Matrix (Fin n) (Fin n) ℂ) + U0) * R)) *ᵥ e) =
          Complex.I * (2 * innerC e ((U0 * R) *ᵥ e) + 1) := by
      rw [← hMatCay, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      unfold innerC
      rw [← hUnit]
      unfold innerC
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    set gVal : ℂ := innerC e ((U0 * R) *ᵥ e)
    set cotHalf : ℂ := ((Real.cos (θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ)
    set tanHalfC : ℂ := ((Real.sin (θ / 2) / Real.cos (θ / 2) : ℝ) : ℂ)
    have hTanCot : tanHalfC * cotHalf = 1 := by
      dsimp only [tanHalfC, cotHalf]
      rw [← Complex.ofReal_mul]
      have h1 : (Real.sin (θ / 2) / Real.cos (θ / 2)) * (Real.cos (θ / 2) / Real.sin (θ / 2)) = 1 := by
        field_simp [hSinNe, hCosNe]
      rw [h1, Complex.ofReal_one]
    have hTanNe : tanHalfC ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hTanCot; exact zero_ne_one hTanCot
    have hPhaseNe : Work.Base.RealAnalysis.phaseC θ - 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hPhaseInv; exact zero_ne_one hPhaseInv
    rw [hInnerCay]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    constructor
    · intro hBS
      have hGeq : gVal = (-(1 / 2 : ℝ) : ℂ) - ((Real.cos (θ / 2) / Real.sin (θ / 2) / 2 : ℝ) : ℂ) * Complex.I := by
        have h1 : (Work.Base.RealAnalysis.phaseC θ - 1) * gVal =
            (Work.Base.RealAnalysis.phaseC θ - 1) *
              ((-(1 / 2 : ℝ) : ℂ) - ((Real.cos (θ / 2) / Real.sin (θ / 2) / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [hBS, hPhaseInv]
        exact mul_left_cancel₀ hPhaseNe h1
      rw [hGeq]
      have h2g1 : 2 * ((-(1 / 2 : ℝ) : ℂ) - ((Real.cos (θ / 2) / Real.sin (θ / 2) / 2 : ℝ) : ℂ) * Complex.I) + 1 =
          -cotHalf * Complex.I := by
        dsimp only [cotHalf]
        push_cast
        ring
      rw [h2g1]
      calc tanHalfC * (Complex.I * (-cotHalf * Complex.I))
          = (tanHalfC * cotHalf) * (-(Complex.I * Complex.I)) := by ring
        _ = 1 * (-(-1)) := by rw [hTanCot, hI2]
        _ = 1 := by ring
    · intro hCay
      have h2g1 : Complex.I * (2 * gVal + 1) = cotHalf := by
        have h1 : tanHalfC * (Complex.I * (2 * gVal + 1)) = tanHalfC * cotHalf := by
          rw [hCay, hTanCot]
        exact mul_left_cancel₀ hTanNe h1
      have hGeq : gVal = (-(1 / 2 : ℝ) : ℂ) - ((Real.cos (θ / 2) / Real.sin (θ / 2) / 2 : ℝ) : ℂ) * Complex.I := by
        have hMulI := congrArg (fun w => (-Complex.I) * w) h2g1
        have hSimp : (-Complex.I) * (Complex.I * (2 * gVal + 1)) = 2 * gVal + 1 := by
          calc (-Complex.I) * (Complex.I * (2 * gVal + 1))
              = (-(Complex.I * Complex.I)) * (2 * gVal + 1) := by ring
            _ = (-(-1)) * (2 * gVal + 1) := by rw [hI2]
            _ = 2 * gVal + 1 := by ring
        rw [hSimp] at hMulI
        dsimp only [cotHalf] at hMulI
        push_cast
        linear_combination (1 / 2 : ℂ) * hMulI
      rw [hGeq]
      exact hPhaseInv
  · have hSinB := Work.Base.RealAnalysis.sin_pi_div_18_bounds
    have hPiLt : Real.pi < 3.15 := Real.pi_lt_d2
    have hPos : 0 < Real.pi / 18 := by linarith [Real.pi_pos]
    have hSinLt : Real.sin (Real.pi / 18) < 7 / 40 := by
      have := Real.sin_lt hPos
      linarith
    have hCosPos : 0 < Real.cos (Real.pi / 18) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hCosGt : (98 / 100 : ℝ) < Real.cos (Real.pi / 18) := by
      have hSC := Real.sin_sq_add_cos_sq (Real.pi / 18)
      have hSinSq : Real.sin (Real.pi / 18) ^ 2 < (7 / 40 : ℝ) ^ 2 := by
        nlinarith [hSinB.1]
      nlinarith
    have hTanLt : Real.sin (Real.pi / 18) / Real.cos (Real.pi / 18) < (3 / 17 : ℝ) := by
      rw [div_lt_iff₀ hCosPos]
      -- Need `sin(π/18) < (3/17) * cos(π/18)`. Note `7/40 = 0.175` while `(3/17)*(98/100) = 294/1700 = 0.17294` —
      -- sharpen `sin(π/18) < π/18 < 3.1416 / 18 = 0.17453` and `cos(π/18) > 984/1000`!
      have hPiTight : Real.pi < 3.1416 := Real.pi_lt_d4
      have hSinTight : Real.sin (Real.pi / 18) < 1746 / 10000 := by
        have := Real.sin_lt hPos; linarith
      have hCosTight : (984 / 1000 : ℝ) < Real.cos (Real.pi / 18) := by
        have hSC := Real.sin_sq_add_cos_sq (Real.pi / 18)
        have hSq : Real.sin (Real.pi / 18) ^ 2 < (1746 / 10000 : ℝ) ^ 2 := by nlinarith [hSinB.1]
        nlinarith
      -- Check: `1746/10000 = 0.1746` vs `(3/17)*(984/1000) = 0.173647` — use `sin < x - x^3/6 + x^5/120`
      -- or even simpler: use `cos(π/18) > 9848/10000` AND `sin(π/18) < 1737/10000` from `two_sin_sq_half` / Taylor!
      have hTaylor := Work.Base.RealAnalysis.one_sub_cos_taylor4_bounds (Real.pi / 18)
      have hXlo : (3.1415 / 18 : ℝ) < Real.pi / 18 := by
        have := Real.pi_gt_d4; linarith
      have hXhi : Real.pi / 18 < (3.1416 / 18 : ℝ) := by linarith
      have hX2hi : (Real.pi / 18) ^ 2 < (17454 / 100000 : ℝ) ^ 2 := by nlinarith
      have hX4lo : (17452 / 100000 : ℝ) ^ 4 < (Real.pi / 18) ^ 4 := by
        have h1 : (17452 / 100000 : ℝ) < Real.pi / 18 := by linarith
        have h2 : (17452 / 100000 : ℝ) ^ 2 < (Real.pi / 18) ^ 2 := by nlinarith
        nlinarith
      have hX6hi : (Real.pi / 18) ^ 6 < (17454 / 100000 : ℝ) ^ 6 := by
        have h3 : (Real.pi / 18) ^ 4 < (17454 / 100000 : ℝ) ^ 4 := by nlinarith
        nlinarith
      have hCosTight2 : (9848 / 10000 : ℝ) < Real.cos (Real.pi / 18) := by
        linarith [hTaylor.2]
      have hSinSqTight : Real.sin (Real.pi / 18) ^ 2 < (1737 / 10000 : ℝ) ^ 2 := by
        have hSC := Real.sin_sq_add_cos_sq (Real.pi / 18)
        nlinarith
      have hSinTight2 : Real.sin (Real.pi / 18) < (1737 / 10000 : ℝ) := by
        nlinarith [hSinB.1]
      -- Now `1737 / 10000 = 0.1737 < 0.173788 = (3 / 17) * (9848 / 10000)`!!
      linarith
    refine ⟨by linarith, hTanLt, by linarith [hThm3.2.2.2.2.1]⟩

/-! ## Section 5: Exact 4D Simplicial `ZMod 2` Steenrod Cup-1 Product and `Sq^2` Gauge Invariance -/

/-- `0`-cochain coboundary `δ_0 : C^0(Δ^4; ℤ_2) → C^1(Δ^4; ℤ_2)`. -/
def d0 (f : Fin 5 → ZMod 2) (i j : Fin 5) : ZMod 2 :=
  f j + f i

/-- `1`-cochain coboundary `δ_1 : C^1(Δ^4; ℤ_2) → C^2(Δ^4; ℤ_2)`. -/
def d1 (a : Fin 5 → Fin 5 → ZMod 2) (i j k : Fin 5) : ZMod 2 :=
  a j k + a i k + a i j

/-- `2`-cochain coboundary `δ_2 : C^2(Δ^4; ℤ_2) → C^3(Δ^4; ℤ_2)`. -/
def d2 (b : Fin 5 → Fin 5 → Fin 5 → ZMod 2) (i j k l : Fin 5) : ZMod 2 :=
  b j k l + b i k l + b i j l + b i j k

/-- `3`-cochain coboundary `δ_3 : C^3(Δ^4; ℤ_2) → C^4(Δ^4; ℤ_2)` evaluated on `(0, 1, 2, 3, 4)`. -/
def d3 (c : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ZMod 2) : ZMod 2 :=
  c 1 2 3 4 + c 0 2 3 4 + c 0 1 3 4 + c 0 1 2 4 + c 0 1 2 3

/-- Alexander-Whitney cup product `⌣` on `(1, 1)` cochains. -/
def cup11 (a b : Fin 5 → Fin 5 → ZMod 2) (i j k : Fin 5) : ZMod 2 :=
  a i j * b j k

/-- Alexander-Whitney cup product `⌣` on `(1, 2)` cochains. -/
def cup12 (a : Fin 5 → Fin 5 → ZMod 2) (b : Fin 5 → Fin 5 → Fin 5 → ZMod 2) (i j k l : Fin 5) :
    ZMod 2 :=
  a i j * b j k l

/-- Alexander-Whitney cup product `⌣` on `(2, 1)` cochains. -/
def cup21 (b : Fin 5 → Fin 5 → Fin 5 → ZMod 2) (a : Fin 5 → Fin 5 → ZMod 2) (i j k l : Fin 5) :
    ZMod 2 :=
  b i j k * a k l

/-- Alexander-Whitney cup product `⌣` on `(2, 2)` cochains evaluated on `(0, 1, 2, 3, 4)`. -/
def cup22 (a b : Fin 5 → Fin 5 → Fin 5 → ZMod 2) : ZMod 2 :=
  a 0 1 2 * b 2 3 4

/-- Steenrod higher cup-1 product `⌣_1` on `(1, 1)` cochains. -/
def cup1_11 (a b : Fin 5 → Fin 5 → ZMod 2) (i j : Fin 5) : ZMod 2 :=
  a i j * b i j

/-- Steenrod higher cup-1 product `⌣_1` on `(2, 1)` cochains. -/
def cup1_21 (c : Fin 5 → Fin 5 → Fin 5 → ZMod 2) (b : Fin 5 → Fin 5 → ZMod 2) (i j k : Fin 5) :
    ZMod 2 :=
  c i j k * b i j + c i j k * b j k

/-- Steenrod higher cup-1 product `⌣_1` on `(1, 2)` cochains. -/
def cup1_12 (a : Fin 5 → Fin 5 → ZMod 2) (c : Fin 5 → Fin 5 → Fin 5 → ZMod 2) (i j k : Fin 5) :
    ZMod 2 :=
  a i k * c i j k

/-- Steenrod higher cup-1 product `⌣_1` on `(2, 2)` cochains. -/
def cup1_22 (a b : Fin 5 → Fin 5 → Fin 5 → ZMod 2) (i j k l : Fin 5) : ZMod 2 :=
  a i k l * b i j k + a i j l * b j k l

/-- Steenrod higher cup-1 product `⌣_1` on `(1, 3)` cochains. -/
def cup1_13 (a : Fin 5 → Fin 5 → ZMod 2) (c : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ZMod 2)
    (i j k l : Fin 5) : ZMod 2 :=
  a i l * c i j k l

/-- Steenrod higher cup-1 product `⌣_1` on `(3, 2)` cochains evaluated on `(0, 1, 2, 3, 4)`. -/
def cup1_32 (a : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ZMod 2) (b : Fin 5 → Fin 5 → Fin 5 → ZMod 2) :
    ZMod 2 :=
  a 0 2 3 4 * b 0 1 2 + a 0 1 3 4 * b 1 2 3 + a 0 1 2 4 * b 2 3 4

/-- Steenrod higher cup-1 product `⌣_1` on `(2, 3)` cochains evaluated on `(0, 1, 2, 3, 4)`. -/
def cup1_23 (a : Fin 5 → Fin 5 → Fin 5 → ZMod 2) (b : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ZMod 2) :
    ZMod 2 :=
  a 0 3 4 * b 0 1 2 3 + a 0 1 4 * b 1 2 3 4

/-- Second Steenrod square `Sq^2(b) = b ⌣ b` on `2`-cochains of `Δ^4`. -/
def sq2 (b : Fin 5 → Fin 5 → Fin 5 → ZMod 2) : ZMod 2 :=
  cup22 b b

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_two_mul (x : ZMod 2) : 2 * x = 0 := by
  fin_cases x <;> decide

/-- **Headline Theorem 5:** Exact simplicial `ℤ_2` Steenrod cochain algebra on the oriented
    4-simplex `Δ^4`:
    (1) Coboundary nilpotency `δ_1 ∘ δ_0 = 0`, `δ_2 ∘ δ_1 = 0`, and `δ_3 ∘ δ_2 = 0` over `ZMod 2`;
    (2) All three exact Steenrod higher cup-1 coboundary identities:
        - `(1, 1)`: `δ_1(a ⌣_1 b) = a ⌣ b + b ⌣ a + (δ_1 a) ⌣_1 b + a ⌣_1 (δ_1 b)`
        - `(1, 2)`: `δ_2(a ⌣_1 b) = a ⌣ b + b ⌣ a + (δ_1 a) ⌣_1 b + a ⌣_1 (δ_2 b)`
        - `(2, 2)`: `δ_3(a ⌣_1 b) = a ⌣ b + b ⌣ a + (δ_2 a) ⌣_1 b + a ⌣_1 (δ_2 b)`;
    (3) Exact `2`-cocycle closure `δ_3(b ⌣_1 b) = 0` and exact cohomology gauge invariance of
        `Sq^2(b) = b ⌣ b`: for any `2`-cocycle `b` (`δ_2 b = 0`) and any `1`-cochain `λ`,
        `Sq^2(b + δ_1 λ) + Sq^2(b) = δ_3(λ ⌣ b + b ⌣ λ + λ ⌣ δ_1 λ)`.

    Scope: Proves the symbolic `ℤ_2` Steenrod higher-cup coboundary and `Sq^2` anomaly-inflow
    identities on `Δ^4` governing 3+1D fermionic bosonization.
    Does not prove: Global triangulation-independence of Stiefel-Whitney classes on arbitrary
    4-manifolds. -/
theorem thm_nmc_simplex4_steenrod_cup1_and_sq2_gauge_invariance :
    (∀ (f : Fin 5 → ZMod 2) (i j k : Fin 5), d1 (d0 f) i j k = 0) ∧
    (∀ (a : Fin 5 → Fin 5 → ZMod 2) (i j k l : Fin 5), d2 (d1 a) i j k l = 0) ∧
    (∀ (b : Fin 5 → Fin 5 → Fin 5 → ZMod 2), d3 (d2 b) = 0) ∧
    (∀ (a b : Fin 5 → Fin 5 → ZMod 2) (i j k : Fin 5),
      d1 (cup1_11 a b) i j k =
        cup11 a b i j k + cup11 b a i j k + cup1_21 (d1 a) b i j k + cup1_12 a (d1 b) i j k) ∧
    (∀ (a : Fin 5 → Fin 5 → ZMod 2) (b : Fin 5 → Fin 5 → Fin 5 → ZMod 2) (i j k l : Fin 5),
      d2 (cup1_12 a b) i j k l =
        cup12 a b i j k l + cup21 b a i j k l +
          cup1_22 (d1 a) b i j k l + cup1_13 a (d2 b) i j k l) ∧
    (∀ (a b : Fin 5 → Fin 5 → Fin 5 → ZMod 2),
      d3 (cup1_22 a b) =
        cup22 a b + cup22 b a + cup1_32 (d2 a) b + cup1_23 a (d2 b)) ∧
    (∀ (b : Fin 5 → Fin 5 → Fin 5 → ZMod 2),
      (∀ i j k l : Fin 5, d2 b i j k l = 0) →
      d3 (cup1_22 b b) = 0 ∧
      (∀ lam : Fin 5 → Fin 5 → ZMod 2,
        sq2 (fun i j k => b i j k + d1 lam i j k) + sq2 b =
          d3 (fun i j k l =>
            cup12 lam b i j k l + cup21 b lam i j k l + cup12 lam (d1 lam) i j k l))) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f i j k
    unfold d1 d0
    calc (f k + f j) + (f k + f i) + (f j + f i)
        = 2 * (f i + f j + f k) := by ring
      _ = 0 := zmod2_two_mul _
  · intro a i j k l
    unfold d2 d1
    calc (a k l + a j l + a j k) + (a k l + a i l + a i k) +
          (a j l + a i l + a i j) + (a j k + a i k + a i j)
        = 2 * (a k l + a j l + a j k + a i l + a i k + a i j) := by ring
      _ = 0 := zmod2_two_mul _
  · intro b
    unfold d3 d2
    calc (b 2 3 4 + b 1 3 4 + b 1 2 4 + b 1 2 3) +
          (b 2 3 4 + b 0 3 4 + b 0 2 4 + b 0 2 3) +
          (b 1 3 4 + b 0 3 4 + b 0 1 4 + b 0 1 3) +
          (b 1 2 4 + b 0 2 4 + b 0 1 4 + b 0 1 2) +
          (b 1 2 3 + b 0 2 3 + b 0 1 3 + b 0 1 2)
        = 2 * (b 2 3 4 + b 1 3 4 + b 1 2 4 + b 1 2 3 + b 0 3 4 +
            b 0 2 4 + b 0 2 3 + b 0 1 4 + b 0 1 3 + b 0 1 2) := by ring
      _ = 0 := zmod2_two_mul _
  · intro a b i j k
    unfold d1 cup1_11 cup11 cup1_21 cup1_12
    have hDiff :
        (a j k * b j k + a i k * b i k + a i j * b i j) +
          (a i j * b j k + b i j * a j k +
            ((a j k + a i k + a i j) * b i j + (a j k + a i k + a i j) * b j k) +
            a i k * (b j k + b i k + b i j)) =
          2 * (a j k * b j k + a i k * b i k + a i j * b i j +
            a i j * b j k + a j k * b i j + a i k * b i j + a i k * b j k) := by ring
    have hZero : _ = (0 : ZMod 2) := hDiff.trans (zmod2_two_mul _)
    -- In `ZMod 2`, `x + y = 0 → x = y`.
    have hEq : ∀ x y : ZMod 2, x + y = 0 → x = y := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
    exact hEq _ _ hZero
  · intro a b i j k l
    unfold d2 d1 cup1_12 cup12 cup21 cup1_22 cup1_13
    have hDiff :
        (a j l * b j k l + a i l * b i k l + a i l * b i j l + a i k * b i j k) +
          (a i j * b j k l + b i j k * a k l +
            ((a k l + a i l + a i k) * b i j k + (a j l + a i l + a i j) * b j k l) +
            a i l * (b j k l + b i k l + b i j l + b i j k)) =
          2 * (a j l * b j k l + a i l * b i k l + a i l * b i j l + a i k * b i j k +
            a i j * b j k l + a k l * b i j k + a i l * b i j k + a i l * b j k l) := by ring
    have hZero : _ = (0 : ZMod 2) := hDiff.trans (zmod2_two_mul _)
    have hEq : ∀ x y : ZMod 2, x + y = 0 → x = y := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
    exact hEq _ _ hZero
  · intro a b
    unfold d3 d2 cup1_22 cup22 cup1_32 cup1_23
    have hDiff :
        ((a 1 3 4 * b 1 2 3 + a 1 2 4 * b 2 3 4) +
          (a 0 3 4 * b 0 2 3 + a 0 2 4 * b 2 3 4) +
          (a 0 3 4 * b 0 1 3 + a 0 1 4 * b 1 3 4) +
          (a 0 2 4 * b 0 1 2 + a 0 1 4 * b 1 2 4) +
          (a 0 2 3 * b 0 1 2 + a 0 1 3 * b 1 2 3)) +
        (a 0 1 2 * b 2 3 4 + b 0 1 2 * a 2 3 4 +
          ((a 2 3 4 + a 0 3 4 + a 0 2 4 + a 0 2 3) * b 0 1 2 +
            (a 1 3 4 + a 0 3 4 + a 0 1 4 + a 0 1 3) * b 1 2 3 +
            (a 1 2 4 + a 0 2 4 + a 0 1 4 + a 0 1 2) * b 2 3 4) +
          (a 0 3 4 * (b 1 2 3 + b 0 2 3 + b 0 1 3 + b 0 1 2) +
            a 0 1 4 * (b 2 3 4 + b 1 3 4 + b 1 2 4 + b 1 2 3))) =
          2 * (a 1 3 4 * b 1 2 3 + a 1 2 4 * b 2 3 4 + a 0 3 4 * b 0 2 3 + a 0 2 4 * b 2 3 4 +
            a 0 3 4 * b 0 1 3 + a 0 1 4 * b 1 3 4 + a 0 2 4 * b 0 1 2 + a 0 1 4 * b 1 2 4 +
            a 0 2 3 * b 0 1 2 + a 0 1 3 * b 1 2 3 + a 0 1 2 * b 2 3 4 + a 2 3 4 * b 0 1 2 +
            a 0 3 4 * b 0 1 2 + a 0 3 4 * b 1 2 3 + a 0 1 4 * b 1 2 3 + a 0 1 4 * b 2 3 4) := by
      ring
    have hZero : _ = (0 : ZMod 2) := hDiff.trans (zmod2_two_mul _)
    have hEq : ∀ x y : ZMod 2, x + y = 0 → x = y := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
    exact hEq _ _ hZero
  · intro b hbCocycle
    constructor
    · -- From the (2, 2) identity with `a = b` and `d2 b = 0`:
      unfold d3 cup1_22
      have hb0 := hbCocycle 0 1 2 3
      have hb1 := hbCocycle 0 1 2 4
      have hb2 := hbCocycle 0 1 3 4
      have hb3 := hbCocycle 0 2 3 4
      have hb4 := hbCocycle 1 2 3 4
      unfold d2 at hb0 hb1 hb2 hb3 hb4
      -- Direct identity via `d3 (cup1_22 b b) = cup22 b b + cup22 b b + cup1_32 (d2 b) b + cup1_23 b (d2 b)`
      have hMain :
          (b 1 3 4 * b 1 2 3 + b 1 2 4 * b 2 3 4) +
            (b 0 3 4 * b 0 2 3 + b 0 2 4 * b 2 3 4) +
            (b 0 3 4 * b 0 1 3 + b 0 1 4 * b 1 3 4) +
            (b 0 2 4 * b 0 1 2 + b 0 1 4 * b 1 2 4) +
            (b 0 2 3 * b 0 1 2 + b 0 1 3 * b 1 2 3) =
          (b 2 3 4 + b 0 3 4 + b 0 2 4 + b 0 2 3) * b 0 1 2 +
            (b 1 3 4 + b 0 3 4 + b 0 1 4 + b 0 1 3) * b 1 2 3 +
            (b 1 2 4 + b 0 2 4 + b 0 1 4 + b 0 1 2) * b 2 3 4 +
            b 0 3 4 * (b 1 2 3 + b 0 2 3 + b 0 1 3 + b 0 1 2) +
            b 0 1 4 * (b 2 3 4 + b 1 3 4 + b 1 2 4 + b 1 2 3) +
            2 * (b 0 1 2 * b 2 3 4 + b 0 3 4 * b 0 1 2 + b 0 3 4 * b 1 2 3 +
              b 0 1 4 * b 1 2 3 + b 0 1 4 * b 2 3 4) := by ring
      --Wait: let's check sign in ZMod 2 cleanly using `hb0..hb4` and `h2`!
      have hZero2 : ∀ x : ZMod 2, 2 * x = 0 := zmod2_two_mul
      -- Expand LHS + RHS = 2 * (...) = 0 in ZMod 2:
      have hCombine :
          (b 1 3 4 * b 1 2 3 + b 1 2 4 * b 2 3 4) +
            (b 0 3 4 * b 0 2 3 + b 0 2 4 * b 2 3 4) +
            (b 0 3 4 * b 0 1 3 + b 0 1 4 * b 1 3 4) +
            (b 0 2 4 * b 0 1 2 + b 0 1 4 * b 1 2 4) +
            (b 0 2 3 * b 0 1 2 + b 0 1 3 * b 1 2 3) =
          (b 2 3 4 + b 0 3 4 + b 0 2 4 + b 0 2 3) * b 0 1 2 +
            (b 1 3 4 + b 0 3 4 + b 0 1 4 + b 0 1 3) * b 1 2 3 +
            (b 1 2 4 + b 0 2 4 + b 0 1 4 + b 0 1 2) * b 2 3 4 +
            b 0 3 4 * (b 1 2 3 + b 0 2 3 + b 0 1 3 + b 0 1 2) +
            b 0 1 4 * (b 2 3 4 + b 1 3 4 + b 1 2 4 + b 1 2 3) := by
        have hEq : ∀ x y : ZMod 2, x + y = 0 → x = y := by
          intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
        apply hEq
        calc ((b 1 3 4 * b 1 2 3 + b 1 2 4 * b 2 3 4) +
              (b 0 3 4 * b 0 2 3 + b 0 2 4 * b 2 3 4) +
              (b 0 3 4 * b 0 1 3 + b 0 1 4 * b 1 3 4) +
              (b 0 2 4 * b 0 1 2 + b 0 1 4 * b 1 2 4) +
              (b 0 2 3 * b 0 1 2 + b 0 1 3 * b 1 2 3)) +
            ((b 2 3 4 + b 0 3 4 + b 0 2 4 + b 0 2 3) * b 0 1 2 +
              (b 1 3 4 + b 0 3 4 + b 0 1 4 + b 0 1 3) * b 1 2 3 +
              (b 1 2 4 + b 0 2 4 + b 0 1 4 + b 0 1 2) * b 2 3 4 +
              b 0 3 4 * (b 1 2 3 + b 0 2 3 + b 0 1 3 + b 0 1 2) +
              b 0 1 4 * (b 2 3 4 + b 1 3 4 + b 1 2 4 + b 1 2 3))
            = 2 * (b 1 3 4 * b 1 2 3 + b 1 2 4 * b 2 3 4 + b 0 3 4 * b 0 2 3 +
                b 0 2 4 * b 2 3 4 + b 0 3 4 * b 0 1 3 + b 0 1 4 * b 1 3 4 +
                b 0 2 4 * b 0 1 2 + b 0 1 4 * b 1 2 4 + b 0 2 3 * b 0 1 2 +
                b 0 1 3 * b 1 2 3 + b 0 1 2 * b 2 3 4 + b 0 3 4 * b 0 1 2 +
                b 0 3 4 * b 1 2 3 + b 0 1 4 * b 1 2 3 + b 0 1 4 * b 2 3 4) := by ring
          _ = 0 := hZero2 _
      rw [hCombine, hb3, hb2, hb1, hb0, hb4]
      ring
    · intro lam
      unfold sq2 cup22 d3 cup12 cup21 d1
      have hb0 := hbCocycle 0 1 2 3
      have hb4 := hbCocycle 1 2 3 4
      unfold d2 at hb0 hb4
      -- Prove `LHS + RHS = 0` in `ZMod 2` using `hb0` and `hb4`!
      have hEq : ∀ x y : ZMod 2, x + y = 0 → x = y := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
      apply hEq
      have hAlg :
          ((b 0 1 2 + (lam 1 2 + lam 0 2 + lam 0 1)) *
              (b 2 3 4 + (lam 3 4 + lam 2 4 + lam 2 3)) +
            b 0 1 2 * b 2 3 4) +
          ((lam 1 2 * b 2 3 4 + b 1 2 3 * lam 3 4 + lam 1 2 * (lam 3 4 + lam 2 4 + lam 2 3)) +
            (lam 0 2 * b 2 3 4 + b 0 2 3 * lam 3 4 + lam 0 2 * (lam 3 4 + lam 2 4 + lam 2 3)) +
            (lam 0 1 * b 1 3 4 + b 0 1 3 * lam 3 4 + lam 0 1 * (lam 3 4 + lam 1 4 + lam 1 3)) +
            (lam 0 1 * b 1 2 4 + b 0 1 2 * lam 2 4 + lam 0 1 * (lam 2 4 + lam 1 4 + lam 1 2)) +
            (lam 0 1 * b 1 2 3 + b 0 1 2 * lam 2 3 + lam 0 1 * (lam 2 3 + lam 1 3 + lam 1 2))) =
          lam 0 1 * (b 2 3 4 + b 1 3 4 + b 1 2 4 + b 1 2 3) +
            (b 1 2 3 + b 0 2 3 + b 0 1 3 + b 0 1 2) * lam 3 4 +
            2 * (b 0 1 2 * b 2 3 4 + b 0 1 2 * lam 2 4 + b 0 1 2 * lam 2 3 +
              lam 1 2 * b 2 3 4 + lam 0 2 * b 2 3 4 +
              lam 1 2 * lam 3 4 + lam 1 2 * lam 2 4 + lam 1 2 * lam 2 3 +
              lam 0 2 * lam 3 4 + lam 0 2 * lam 2 4 + lam 0 2 * lam 2 3 +
              lam 0 1 * lam 3 4 + lam 0 1 * lam 2 4 + lam 0 1 * lam 2 3 +
              lam 0 1 * lam 1 4 + lam 0 1 * lam 1 3 + lam 0 1 * lam 1 2) := by ring
      rw [hAlg, hb4, hb0, mul_zero, zero_mul, add_zero, zero_add]
      exact zmod2_two_mul _

/-! ## Section 6: Exact `12`-Qubit Octahedral CKR Fermion Bosonization Algebra & Bosonic Control -/

/-- Exact `N`-qubit Pauli group element `i^phase ∏_k X_k^{x_k} Z_k^{z_k}` with exact `ZMod 4`
    phase tracking (`Z_k X_k = i^2 X_k Z_k = -X_k Z_k`). -/
@[ext]
structure Pauli (N : ℕ) where
  phase : ZMod 4
  x : Fin N → ZMod 2
  z : Fin N → ZMod 2
deriving DecidableEq

/-- Identity Pauli operator `+I`. -/
def pauliOne (N : ℕ) : Pauli N :=
  ⟨0, fun _ => 0, fun _ => 0⟩

/-- Negative identity Pauli operator `-I`. -/
def pauliNegOne (N : ℕ) : Pauli N :=
  ⟨2, fun _ => 0, fun _ => 0⟩

/-- Exact Pauli multiplication `p * q` in `Pauli N`. -/
def pauliMul {N : ℕ} (p q : Pauli N) : Pauli N :=
  ⟨p.phase + q.phase + 2 * (∑ k : Fin N, ((p.z k).val * (q.x k).val : ZMod 4)),
   fun k => p.x k + q.x k,
   fun k => p.z k + q.z k⟩

/-- Canonical `12` edges `(u < v)` of the regular octahedron `∂O_3` (vertices `0..5`, antipodes
    `(0,5), (1,3), (2,4)`). -/
def octEdge (e : Fin 12) : Fin 6 × Fin 6 :=
  match e.val with
  | 0 => (0, 1)  | 1 => (0, 2)  | 2 => (0, 3)  | 3 => (0, 4)
  | 4 => (1, 2)  | 5 => (1, 4)  | 6 => (1, 5)
  | 7 => (2, 3)  | 8 => (2, 5)
  | 9 => (3, 4)  | 10 => (3, 5)
  | _ => (4, 5)

/-- Canonical `8` triangular faces `(v_0 < v_1 < v_2)` of the octahedron `∂O_3`, given by
    `(middle vertex v_1, edge e_{01}, edge e_{12}, edge e_{02})`. -/
def octFace (f : Fin 8) : Fin 6 × Fin 12 × Fin 12 × Fin 12 :=
  match f.val with
  | 0 => (1, 0, 4, 1)   -- (0, 1, 2): (0,1), (1,2), (0,2)
  | 1 => (2, 1, 7, 2)   -- (0, 2, 3): (0,2), (2,3), (0,3)
  | 2 => (3, 2, 9, 3)   -- (0, 3, 4): (0,3), (3,4), (0,4)
  | 3 => (1, 0, 5, 3)   -- (0, 1, 4): (0,1), (1,4), (0,4)
  | 4 => (2, 4, 8, 6)   -- (1, 2, 5): (1,2), (2,5), (1,5)
  | 5 => (3, 7, 10, 8)  -- (2, 3, 5): (2,3), (3,5), (2,5)
  | 6 => (4, 9, 11, 10) -- (3, 4, 5): (3,4), (4,5), (3,5)
  | _ => (4, 5, 11, 6)  -- (1, 4, 5): (1,4), (4,5), (1,5)

/-- Vertex fermion parity stabilizer `G_v = ∏_{e ∋ v} X_e` on `∂O_3`. -/
def ckrGv (v : Fin 6) : Pauli 12 :=
  ⟨0, fun e => if (octEdge e).1 = v ∨ (octEdge e).2 = v then 1 else 0, fun _ => 0⟩

/-- CKR hopping operator `U_e = Z_e ∏_{e' > e, tail/head shared} X_{e'}` realizing the exact
    complex fermion hopping algebra `U_{(u → v)} = i γ_u γ'_v`. -/
def ckrUe (e : Fin 12) : Pauli 12 :=
  ⟨0,
   fun e' =>
     if e.val < e'.val ∧ ((octEdge e).1 = (octEdge e').1 ∨ (octEdge e).2 = (octEdge e').2) then 1
     else 0,
   fun e' => if e' = e then 1 else 0⟩

/-- Untwisted bosonic control hopping operator `U_e^{bos} = Z_e`. -/
def bosUe (e : Fin 12) : Pauli 12 :=
  ⟨0, fun _ => 0, fun e' => if e' = e then 1 else 0⟩

/-- Exact CKR triangular face stabilizer `B_f = G_{v_1} U_{e_{01}} U_{e_{12}} U_{e_{02}}`. -/
def ckrBf (f : Fin 8) : Pauli 12 :=
  let (v1, e01, e12, e02) := octFace f
  pauliMul (ckrGv v1) (pauliMul (ckrUe e01) (pauliMul (ckrUe e12) (ckrUe e02)))

/-- Untwisted bosonic control triangular face stabilizer `B_f^{bos} = Z_{e_{01}} Z_{e_{12}} Z_{e_{02}}`. -/
def bosBf (f : Fin 8) : Pauli 12 :=
  let (_, e01, e12, e02) := octFace f
  pauliMul (bosUe e01) (pauliMul (bosUe e12) (bosUe e02))

/-- Ordered product of a list of Pauli operators. -/
def pauliProd {N : ℕ} : List (Pauli N) → Pauli N
  | [] => pauliOne N
  | p :: ps => pauliMul p (pauliProd ps)

/-- 6-step T-junction exchange word `U_{e_1} U_{e_2} U_{e_3} U_{e_1} U_{e_2} U_{e_3}` at vertex `0`. -/
def ckrTExchange : Pauli 12 :=
  pauliProd [ckrUe 0, ckrUe 1, ckrUe 2, ckrUe 0, ckrUe 1, ckrUe 2]

/-- Bosonic control 6-step T-junction exchange word at vertex `0`. -/
def bosTExchange : Pauli 12 :=
  pauliProd [bosUe 0, bosUe 1, bosUe 2, bosUe 0, bosUe 1, bosUe 2]

/-- 6-step dynamical hemisphere exchange word `U_{(1,4)} U_{(4,5)} U_{(2,5)} U_{(0,3)} U_{(2,3)} U_{(0,1)}`
    swapping two fermions at antipodal vertices `1` and `3` around four triangles `{f_0, f_1, f_4, f_7}`. -/
def ckrDyn6Exchange : Pauli 12 :=
  pauliProd [ckrUe 5, ckrUe 11, ckrUe 8, ckrUe 2, ckrUe 7, ckrUe 0]

/-- Bosonic control 6-step hemisphere exchange word. -/
def bosDyn6Exchange : Pauli 12 :=
  pauliProd [bosUe 5, bosUe 11, bosUe 8, bosUe 2, bosUe 7, bosUe 0]

private theorem ckrUe_sq (e : Fin 12) : pauliMul (ckrUe e) (ckrUe e) = pauliOne 12 := by
  fin_cases e <;> decide

private theorem ckrGv_sq (v : Fin 6) : pauliMul (ckrGv v) (ckrGv v) = pauliOne 12 := by
  fin_cases v <;> decide

private theorem ckrBf_sq (f : Fin 8) : pauliMul (ckrBf f) (ckrBf f) = pauliOne 12 := by
  fin_cases f <;> decide

private theorem ckrBf_comm_Bf (f g : Fin 8) :
    pauliMul (ckrBf f) (ckrBf g) = pauliMul (ckrBf g) (ckrBf f) := by
  fin_cases f <;> fin_cases g <;> decide

private theorem ckrBf_comm_Ue (f : Fin 8) (e : Fin 12) :
    pauliMul (ckrBf f) (ckrUe e) = pauliMul (ckrUe e) (ckrBf f) := by
  fin_cases f <;> fin_cases e <;> decide

private theorem ckrBf_comm_Gv (f : Fin 8) (v : Fin 6) :
    pauliMul (ckrBf f) (ckrGv v) = pauliMul (ckrGv v) (ckrBf f) := by
  fin_cases f <;> fin_cases v <;> decide

/-- **Headline Theorem 6:** Exact `12`-qubit Chen-Kapustin-Radicevic (CKR) fermionic bosonization
    algebra on the regular octahedron `∂O_3` (`6` vertices, `12` edges, `8` triangles) with
    untwisted bosonic negative control:
    (1) Exact involutions `U_e^2 = G_v^2 = B_f^2 = +I` and global vertex parity closure
        `∏_{v : Fin 6} G_v = +I`;
    (2) Exact universal commutation `[B_f, B_{f'}] = 0`, `[B_f, U_e] = 0`, and `[B_f, G_v] = 0`;
    (3) Exact octahedral 3-cell stabilizer closure `∏_{f : Fin 8} B_f = +I`;
    (4) Exact 6-step T-junction exchange sign `W_T = -I` (fermionic) on the CKR algebra versus
        `W_T^{bos} = +I` (bosonic) on the untwisted Pauli control;
    (5) Exact 6-step dynamical hemisphere exchange identity
        `W_6^{dyn} = G_1 G_4 B_{f_0} B_{f_1} B_{f_4} B_{f_7}` (which evaluates to `-B_{f_0} B_{f_1} B_{f_4} B_{f_7}`
        in the 2-fermion sector `{G_1 = -1, G_3 = -1, G_4 = +1}`, locking to `-1` at `B_f = +1`)
        versus the bosonic control `W_6^{bos} = B_{f_0}^{bos} B_{f_1}^{bos} B_{f_4}^{bos} B_{f_7}^{bos}`
        (locking to `+1`).

    Scope: Proves the complete local operator algebra, 3-cell stabilizer closure, and exact
    fermionic-versus-bosonic exchange identities inside the exact `12`-qubit Pauli group.
    Does not prove: The full `96`-qubit `∂C_{24}` stabilizer rank `73` or exact diagonalization
    of `H(h/J) = -J ∑ B_f - h ∑ X_e` across `h/J ∈ [0, 3]` (verified in the companion Rust suite). -/
theorem thm_nmc_ckr_fermionic_exchange_stabilizer_and_bosonic_control :
    (∀ e : Fin 12, pauliMul (ckrUe e) (ckrUe e) = pauliOne 12) ∧
    (∀ v : Fin 6, pauliMul (ckrGv v) (ckrGv v) = pauliOne 12) ∧
    (∀ f : Fin 8, pauliMul (ckrBf f) (ckrBf f) = pauliOne 12) ∧
    (pauliProd ((List.finRange 6).map ckrGv) = pauliOne 12) ∧
    (∀ f g : Fin 8, pauliMul (ckrBf f) (ckrBf g) = pauliMul (ckrBf g) (ckrBf f)) ∧
    (∀ (f : Fin 8) (e : Fin 12), pauliMul (ckrBf f) (ckrUe e) = pauliMul (ckrUe e) (ckrBf f)) ∧
    (∀ (f : Fin 8) (v : Fin 6), pauliMul (ckrBf f) (ckrGv v) = pauliMul (ckrGv v) (ckrBf f)) ∧
    (pauliProd ((List.finRange 8).map ckrBf) = pauliOne 12) ∧
    (ckrTExchange = pauliNegOne 12 ∧ bosTExchange = pauliOne 12) ∧
    (ckrDyn6Exchange = pauliProd [ckrGv 1, ckrGv 4, ckrBf 0, ckrBf 1, ckrBf 4, ckrBf 7] ∧
     bosDyn6Exchange = pauliProd [bosBf 0, bosBf 1, bosBf 4, bosBf 7]) := by
  refine ⟨ckrUe_sq, ckrGv_sq, ckrBf_sq, by decide, ckrBf_comm_Bf, ckrBf_comm_Ue, ckrBf_comm_Gv,
    by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end CoxeterNonRadialMourreAndCKR
end Work
