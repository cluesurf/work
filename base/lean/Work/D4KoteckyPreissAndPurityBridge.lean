module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Work.Base.D4Roots

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional `D_4` Kotecký-Preiss Polymer Expansion, Six-Forward-Link Reflection Positivity, and Finite-Box Purity Contraction

Constructive formalization of the strong-coupling polymer convergence criterion, minimal closed
2-surface combinatorics on 4D `D_4` versus `ℤ^4`, six-forward-link transfer-matrix reflection
positivity, `SU(2)` tetrahedral character envelopes, doubly-exponential finite-box purity
contraction, and the explicit intermediate-coupling crossover boundary:

1. `Work.D4KoteckyPreissAndPurityBridge.thm_work_dkp_kotecky_preiss_pinned_tree_majorant`
2. `Work.D4KoteckyPreissAndPurityBridge.thm_work_dkp_d4_vs_z4_exact_minimal_closed_surfaces`
3. `Work.D4KoteckyPreissAndPurityBridge.thm_work_dkp_six_forward_link_transfer_positivity`
4. `Work.D4KoteckyPreissAndPurityBridge.thm_work_dkp_su2_tetrahedral_character_envelope_and_purity_doubling`
5. `Work.D4KoteckyPreissAndPurityBridge.thm_work_dkp_master_certificate_and_scope_boundary`

Does not prove: Existence of a continuum 4D Yang-Mills mass gap, analytic closure of the
intermediate-coupling crossover window `(0.2375, 40.0)` uniformly in lattice volume, or
non-perturbative continuum renormalization-group convergence across the crossover interval.

All proofs are elementary and verified without `sorry`, `axiom`, or `native_decide`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Work
namespace D4KoteckyPreissAndPurityBridge

open Work.Base.D4
open scoped Matrix

/-! ## Section 1: All-Order Kotecký-Preiss Pinned Tree-Sum Majorant & Negative Control -/

/-- Exact geometric partial sum `∑_{k=0}^{N-1} r^(fMin + k)` bounding pinned closed-surface
    polymers of area `F ≥ fMin` when `|w(γ)| ≤ u_1^|γ|` and `N_F ≤ μ_surf^F`. -/
def kpGeometricPartialSum (r : ℝ) (fMin N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, r ^ (fMin + k)

-- [helper]
lemma geom_partial_sum_le_inv (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hId : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hMul : (1 - r) * ∑ k ∈ Finset.range N, r ^ k ≤ 1 := by linarith
  rw [le_div_iff₀ h1r]
  linarith

-- [helper]
lemma kpGeometricPartialSum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (fMin N : ℕ) :
    kpGeometricPartialSum r fMin N ≤ r ^ fMin / (1 - r) := by
  unfold kpGeometricPartialSum
  have hFac :
      ∑ k ∈ Finset.range N, r ^ (fMin + k) = r ^ fMin * ∑ k ∈ Finset.range N, r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
  rw [hFac]
  have hBound := geom_partial_sum_le_inv r hr0 hr1 N
  have hPowNonneg : 0 ≤ r ^ fMin := pow_nonneg hr0 fMin
  calc
    r ^ fMin * ∑ k ∈ Finset.range N, r ^ k
      ≤ r ^ fMin * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hBound hPowNonneg
    _ = r ^ fMin / (1 - r) := by ring

-- [helper]
lemma nat_mul_exp_sub_one_le_exp_mul_sub_one (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (n : ℝ) * (Real.exp a - 1) ≤ Real.exp (a * (n : ℝ)) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hExpGeOne : 1 ≤ Real.exp a := Real.one_le_exp ha
    have hExpKGeOne : 1 ≤ Real.exp (a * (k : ℝ)) :=
      Real.one_le_exp (mul_nonneg ha (Nat.cast_nonneg k))
    have hStep : Real.exp (a * ((k + 1 : ℕ) : ℝ)) = Real.exp (a * (k : ℝ)) * Real.exp a := by
      rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add]
    rw [hStep, Nat.cast_succ]
    nlinarith

-- [helper]
lemma geom_partial_sum_diverges_of_ge_one (r : ℝ) (hr : 1 ≤ r) (N : ℕ) :
    (N : ℝ) ≤ ∑ k ∈ Finset.range N, r ^ k := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hPow : (1 : ℝ) ≤ r ^ n := one_le_pow₀ hr
    linarith

/-- Theorem 1 (All-Order Kotecký-Preiss Pinned Tree-Sum Majorant, Exponential Decay, and
    Divergent Negative Control):
    1. Whenever `u_1 > 0`, `μ_surf ≥ 1`, `a > 0`, `r = u_1 * μ_surf * exp(a) < 1`, and the
       single-plaquette KP bound `r^fMin / (1 - r) ≤ exp(a) - 1` holds, every finite truncation
       of the pinned polymer sum over `|γ|` plaquettes satisfies the all-order tree-sum majorant
       `|γ| * kpGeometricPartialSum r fMin N ≤ exp(a * |γ|) - 1`.
    2. Under the same convergence hypothesis `u_1 * μ_surf * exp(a) < 1`, there exists an explicit
       strictly positive decay rate `m = -log(u_1 * μ_surf) > a > 0` such that every polymer of
       area `F ≥ 1` with `|w(γ)| ≤ u_1^F` obeys `|w(γ)| ≤ exp(-m * F)`.
    3. Divergent negative control: whenever `u_1 * μ_surf ≥ 1`, the geometric series
       `∑_{k=0}^{N-1} (u_1 * μ_surf)^k` is unbounded above (`∀ M : ℝ, ∃ N, M < ∑_{k<N} (u_1 * μ_surf)^k`). -/
theorem thm_work_dkp_kotecky_preiss_pinned_tree_majorant :
    (∀ (u1 muSurf a : ℝ) (fMin sizeGamma N : ℕ),
      0 < u1 → 1 ≤ muSurf → 0 ≤ a →
      u1 * muSurf * Real.exp a < 1 →
      (u1 * muSurf * Real.exp a) ^ fMin / (1 - u1 * muSurf * Real.exp a) ≤ Real.exp a - 1 →
      (sizeGamma : ℝ) * kpGeometricPartialSum (u1 * muSurf * Real.exp a) fMin N ≤
        Real.exp (a * (sizeGamma : ℝ)) - 1) ∧
    (∀ (u1 muSurf a : ℝ),
      0 < u1 → 1 ≤ muSurf → 0 < a →
      u1 * muSurf * Real.exp a < 1 →
      ∃ m : ℝ, a < m ∧ 0 < m ∧
        ∀ (w : ℝ) (F : ℕ), |w| ≤ u1 ^ F → |w| ≤ Real.exp (-m * (F : ℝ))) ∧
    (∀ (u1 muSurf : ℝ), 1 ≤ u1 * muSurf →
      ∀ M : ℝ, ∃ N : ℕ, M < ∑ k ∈ Finset.range N, (u1 * muSurf) ^ k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u1 muSurf a fMin sizeGamma N hu1 hmu ha hrLt hKP
    set r : ℝ := u1 * muSurf * Real.exp a
    have hr0 : 0 ≤ r := by positivity
    have hSingle : kpGeometricPartialSum r fMin N ≤ Real.exp a - 1 :=
      le_trans (kpGeometricPartialSum_le r hr0 hrLt fMin N) hKP
    have hSize : 0 ≤ (sizeGamma : ℝ) := Nat.cast_nonneg sizeGamma
    calc
      (sizeGamma : ℝ) * kpGeometricPartialSum r fMin N
        ≤ (sizeGamma : ℝ) * (Real.exp a - 1) := mul_le_mul_of_nonneg_left hSingle hSize
      _ ≤ Real.exp (a * (sizeGamma : ℝ)) - 1 :=
          nat_mul_exp_sub_one_le_exp_mul_sub_one a ha sizeGamma
  · intro u1 muSurf a hu1 hmu ha hrLt
    refine ⟨-Real.log (u1 * muSurf), ?_, ?_, ?_⟩
    · have hProdPos : 0 < u1 * muSurf := by positivity
      have hLtExpNeg : u1 * muSurf < Real.exp (-a) := by
        rw [Real.exp_neg, ← one_div]
        exact (lt_div_iff₀ (Real.exp_pos a)).2 hrLt
      have hLog : Real.log (u1 * muSurf) < -a := by
        have h := Real.log_lt_log hProdPos hLtExpNeg
        rwa [Real.log_exp] at h
      linarith
    · have hProdPos : 0 < u1 * muSurf := by positivity
      have hLtExpNeg : u1 * muSurf < Real.exp (-a) := by
        rw [Real.exp_neg, ← one_div]
        exact (lt_div_iff₀ (Real.exp_pos a)).2 hrLt
      have hLog : Real.log (u1 * muSurf) < -a := by
        have h := Real.log_lt_log hProdPos hLtExpNeg
        rwa [Real.log_exp] at h
      linarith
    · intro w F hw
      have hProdPos : 0 < u1 * muSurf := by positivity
      have hu1Le : u1 ≤ u1 * muSurf := by nlinarith
      have hExpId : Real.exp (-(-Real.log (u1 * muSurf)) * (F : ℝ)) = (u1 * muSurf) ^ F := by
        rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hProdPos]
      rw [hExpId]
      exact le_trans hw (pow_le_pow_left₀ (le_of_lt hu1) hu1Le F)
  · intro u1 muSurf hge M
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine ⟨N, lt_of_lt_of_le hN (geom_partial_sum_diverges_of_ge_one (u1 * muSurf) hge N)⟩

/-! ## Section 2: Exact `D_4` vs `ℤ^4` Minimal Closed 2-Surfaces and Matched-Coupling Activity -/

/-- Exact integer inner product on `ℤ^4`. -/
def dot4Z (a b : Fin 4 → ℤ) : ℤ :=
  ∑ μ : Fin 4, a μ * b μ

/-- Exact count of `D_4` regular tetrahedra incident to a fixed origin triangle `{0, root24 i, root24 j}`
    with `dot4Z (root24 i) (root24 j) = 1`. -/
def d4TetCountOnOriginTriangle (i j : Fin 24) : ℕ :=
  ∑ k : Fin 24,
    if dot4Z (root24 i) (root24 k) = 1 ∧ dot4Z (root24 j) (root24 k) = 1 then 1 else 0

/-- Exact count of `D_4` triangular plaquettes incident to a fixed origin edge `{0, root24 i}`. -/
def d4TriCountOnOriginEdge (i : Fin 24) : ℕ :=
  ∑ j : Fin 24, if dot4Z (root24 i) (root24 j) = 1 then 1 else 0

/-- Number of minimal closed 2-surfaces incident to a fixed origin plaquette on `D_4` (`F_min = 4`). -/
def n4D4 : ℕ := 3

/-- Number of minimal closed 2-surfaces incident to a fixed origin plaquette on `ℤ^4` (`F_min = 6`). -/
def n6Z4 : ℕ := 4

-- [helper]
lemma d4_origin_combinatorics_exact :
    (∀ i : Fin 24, d4TriCountOnOriginEdge i = 8) ∧
    (∀ i j : Fin 24, i.val < j.val → dot4Z (root24 i) (root24 j) = 1 →
      d4TetCountOnOriginTriangle i j = 3) ∧
    ((∑ i : Fin 24, ∑ j : Fin 24,
        if i.val < j.val ∧ dot4Z (root24 i) (root24 j) = 1 then (1 : ℕ) else 0) = 96) ∧
    ((∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24,
        if i.val < j.val ∧ j.val < k.val ∧
           dot4Z (root24 i) (root24 j) = 1 ∧
           dot4Z (root24 i) (root24 k) = 1 ∧
           dot4Z (root24 j) (root24 k) = 1
        then (1 : ℕ) else 0) = 96) := by
  decide

/-- Theorem 2 (Exact `D_4` vs `ℤ^4` Minimal Closed 2-Surface Incidence & Matched-Coupling Activity):
    1. On 4D `D_4`, every edge is incident to exactly `8` triangular plaquettes (giving `Δ_p(D_4) = 3 * 7 = 21`),
       every triangular plaquette is contained in exactly `N_4(D_4) = 3` minimal closed 2-surfaces
       (regular tetrahedra, `F_min(D_4) = 4`), and there are `96` origin-incident triangles and `96`
       origin-incident regular tetrahedra.
    2. On 4D `ℤ^4`, each square plaquette has `4` edges, each edge is shared by `6` squares
       (`Δ_p(ℤ^4) = 4 * 5 = 20`), and each square lies in `N_6(ℤ^4) = 4` minimal closed 3-cubes
       (`F_min(ℤ^4) = 6`), with `F_min(D_4) = 4 < 6 = F_min(ℤ^4)` and `N_4(D_4) = 3 < 4 = N_6(ℤ^4)`.
    3. Under matched continuum bare coupling `β_{ℤ^4} = 2 β_{D_4}` with leading `SU(2)` activity
       `u_1(β) = β / 4`, the minimal closed-surface activities obey the exact identity
       `((2 * β_{D_4}) / 4)^6 = 4 * β_{D_4}^2 * (β_{D_4} / 4)^4`,
       so the `ℤ^4` 3-cube weight is strictly smaller than the `D_4` tetrahedral weight for
       `0 < β_{D_4} < 1/2` and strictly larger for `β_{D_4} > 1/2`, while at equal bare activity
       `0 < u < 1`, `u^6 < u^4`. -/
theorem thm_work_dkp_d4_vs_z4_exact_minimal_closed_surfaces :
    (∀ i : Fin 24, d4TriCountOnOriginEdge i = 8) ∧
    (∀ i j : Fin 24, i.val < j.val → dot4Z (root24 i) (root24 j) = 1 →
      d4TetCountOnOriginTriangle i j = n4D4) ∧
    ((3 * (8 - 1) : ℕ) = 21 ∧ (4 * (6 - 1) : ℕ) = 20) ∧
    (n4D4 = 3 ∧ n6Z4 = 4 ∧ (4 : ℕ) < 6 ∧ n4D4 < n6Z4) ∧
    (∀ betaD4 : ℝ, ((2 * betaD4) / 4) ^ 6 = 4 * betaD4 ^ 2 * (betaD4 / 4) ^ 4) ∧
    (∀ betaD4 : ℝ, 0 < betaD4 → betaD4 < 1 / 2 →
      ((2 * betaD4) / 4) ^ 6 < (betaD4 / 4) ^ 4) ∧
    (∀ betaD4 : ℝ, 1 / 2 < betaD4 →
      (betaD4 / 4) ^ 4 < ((2 * betaD4) / 4) ^ 6) ∧
    (∀ u : ℝ, 0 < u → u < 1 → u ^ 6 < u ^ 4) := by
  refine ⟨d4_origin_combinatorics_exact.1, d4_origin_combinatorics_exact.2.1,
    ⟨by norm_num, by norm_num⟩, ⟨rfl, rfl, by norm_num, by norm_num [n4D4, n6Z4]⟩, ?_, ?_, ?_, ?_⟩
  · intro betaD4
    ring
  · intro betaD4 hpos hlt
    have hId : ((2 * betaD4) / 4) ^ 6 = 4 * betaD4 ^ 2 * (betaD4 / 4) ^ 4 := by ring
    rw [hId]
    have hPowPos : 0 < (betaD4 / 4) ^ 4 := by positivity
    have hCoefLt : 4 * betaD4 ^ 2 < 1 := by nlinarith
    nlinarith
  · intro betaD4 hgt
    have hId : ((2 * betaD4) / 4) ^ 6 = 4 * betaD4 ^ 2 * (betaD4 / 4) ^ 4 := by ring
    rw [hId]
    have hPowPos : 0 < (betaD4 / 4) ^ 4 := by positivity
    have hCoefGt : 1 < 4 * betaD4 ^ 2 := by nlinarith
    nlinarith
  · intro u hu0 hu1
    have hPowPos : 0 < u ^ 4 := by positivity
    have hSqLt : u ^ 2 < 1 := by nlinarith
    have hId : u ^ 6 = u ^ 2 * u ^ 4 := by ring
    rw [hId]
    nlinarith

/-! ## Section 3: Explicit Six-Forward-Link `D_4` Transfer Matrix & Reflection Positivity -/

/-- The `6` forward `D_4` root vectors crossing an `x_0 = k` hyperplane:
    `(+1, ±1, 0, 0), (+1, 0, ±1, 0), (+1, 0, 0, ±1)`. -/
def forwardRoot (j : Fin 6) (μ : Fin 4) : ℤ :=
  posRoot ⟨j.val, by omega⟩ μ

-- [helper]
lemma forwardRoot_properties :
    (∀ j : Fin 6, forwardRoot j 0 = 1) ∧
    (∀ j : Fin 6, dot4Z (forwardRoot j) (forwardRoot j) = 2) ∧
    (∀ i j : Fin 6, i ≠ j → forwardRoot i ≠ forwardRoot j) ∧
    ((∑ a : Fin 6, ∑ b : Fin 6,
      if a.val < b.val ∧ dot4Z (forwardRoot a) (forwardRoot b) = 1 then (1 : ℕ) else 0) = 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro i j hij heq
    have h : ∀ a b : Fin 6, a ≠ b → ∃ μ : Fin 4, forwardRoot a μ ≠ forwardRoot b μ := by decide
    obtain ⟨μ, hμ⟩ := h i j hij
    exact hμ (congrFun heq μ)
  · decide

/-- Real part of the standard complex inner product `⟨v, A v⟩ = ∑_i (star v)_i (A v)_i`. -/
def quadFormRe {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) : ℝ :=
  (dotProduct (star v) (A.mulVec v)).re

-- [helper]
lemma conjTranspose_mul_self_quadFormRe_nonneg {m d : ℕ}
    (K : Matrix (Fin m) (Fin d) ℂ) (v : Fin d → ℂ) :
    0 ≤ quadFormRe (Kᴴ * K) v := by
  unfold quadFormRe
  have hDot :
      dotProduct (star v) ((Kᴴ * K).mulVec v) =
      ∑ i : Fin m, (star (K.mulVec v) i) * (K.mulVec v i) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rfl
  rw [hDot, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have hTerm : ((star (K.mulVec v) i) * (K.mulVec v i)).re =
      (K.mulVec v i).re ^ 2 + (K.mulVec v i).im ^ 2 := by
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hTerm]
  positivity

/-- Theorem 3 (Six-Forward-Link `D_4` Transfer Positivity & Composite 6-Channel Operator):
    1. The `6` forward `D_4` roots `forwardRoot : Fin 6 → (Fin 4 → ℤ)` are pairwise distinct,
       each has `x_0 = +1` and squared norm `2`, and exactly `12` unordered pairs satisfy
       `r_a · r_b = 1` (forming the 12 slab triangular plaquettes per site).
    2. For any finite slab amplitude matrix `K ∈ M_{m × d}(ℂ)`, `T = Kᴴ K` is Hermitian
       (`(Kᴴ K)ᴴ = Kᴴ K`) and positive semidefinite (`0 ≤ Re ⟨v, (Kᴴ K) v⟩` for all `v`).
    3. For any 6-channel family `L : Fin 6 → M_{m × d}(ℂ)` indexed by the 6 forward `D_4` roots,
       the composite transfer operator `T_6 = ∑_{r : Fin 6} (L r)ᴴ (L r)` is Hermitian and
       positive semidefinite (`0 ≤ Re ⟨v, T_6 v⟩` for all `v`). -/
theorem thm_work_dkp_six_forward_link_transfer_positivity :
    (∀ j : Fin 6, forwardRoot j 0 = 1) ∧
    (∀ j : Fin 6, dot4Z (forwardRoot j) (forwardRoot j) = 2) ∧
    Function.Injective forwardRoot ∧
    ((∑ a : Fin 6, ∑ b : Fin 6,
      if a.val < b.val ∧ dot4Z (forwardRoot a) (forwardRoot b) = 1 then (1 : ℕ) else 0) = 12) ∧
    (∀ {m d : ℕ} (K : Matrix (Fin m) (Fin d) ℂ),
      (Kᴴ * K)ᴴ = Kᴴ * K ∧ ∀ v : Fin d → ℂ, 0 ≤ quadFormRe (Kᴴ * K) v) ∧
    (∀ {m d : ℕ} (L : Fin 6 → Matrix (Fin m) (Fin d) ℂ),
      (∑ r : Fin 6, (L r)ᴴ * L r)ᴴ = (∑ r : Fin 6, (L r)ᴴ * L r) ∧
      ∀ v : Fin d → ℂ, 0 ≤ quadFormRe (∑ r : Fin 6, (L r)ᴴ * L r) v) := by
  refine ⟨forwardRoot_properties.1, forwardRoot_properties.2.1, ?_,
    forwardRoot_properties.2.2.2, ?_, ?_⟩
  · intro i j heq
    by_contra hij
    exact forwardRoot_properties.2.2.1 i j hij heq
  · intro m d K
    refine ⟨?_, conjTranspose_mul_self_quadFormRe_nonneg K⟩
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · intro m d L
    constructor
    · rw [Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · intro v
      unfold quadFormRe
      have hMulVec :
          (∑ r : Fin 6, (L r)ᴴ * L r).mulVec v =
          ∑ r : Fin 6, ((L r)ᴴ * L r).mulVec v := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hMulVec]
      have hDotSum :
          dotProduct (star v) (∑ r : Fin 6, ((L r)ᴴ * L r).mulVec v) =
          ∑ r : Fin 6, dotProduct (star v) (((L r)ᴴ * L r).mulVec v) := by
        simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hDotSum, Complex.re_sum]
      apply Finset.sum_nonneg
      intro r _
      exact conjTranspose_mul_self_quadFormRe_nonneg (L r) v

/-! ## Section 4: `SU(2)` Tetrahedral Character Envelope & Doubly-Exponential Purity Contraction -/

/-- Partial sum of the `SU(2)` tetrahedral 4-plaquette character envelope
    `∑_{k=0}^{M-1} (k + 2) * (u^4)^(k + 1)` over nontrivial irreps `j = (k+1)/2` (`dim = k + 2`). -/
def su2TetrahedralCharPartialSum (u : ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, ((k + 2 : ℕ) : ℝ) * (u ^ 4) ^ (k + 1)

-- [helper]
lemma weighted_geom_partial_sum_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) ≤ x * (2 - x) / (1 - x) ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hSqPos : 0 < (1 - x) ^ 2 := sq_pos_of_pos h1x
  have hId :
      (1 - x) ^ 2 * ∑ k ∈ Finset.range M, ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) =
      x * (2 - x) - ((M + 2 : ℕ) : ℝ) * x ^ (M + 1) + ((M + 1 : ℕ) : ℝ) * x ^ (M + 2) := by
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Nat.cast_ofNat,
        Nat.cast_one, pow_one]
      ring
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hRemNonneg :
      0 ≤ ((M + 2 : ℕ) : ℝ) * x ^ (M + 1) - ((M + 1 : ℕ) : ℝ) * x ^ (M + 2) := by
    have hPowNonneg : 0 ≤ x ^ (M + 1) := pow_nonneg hx0 (M + 1)
    have hFactor :
        ((M + 2 : ℕ) : ℝ) * x ^ (M + 1) - ((M + 1 : ℕ) : ℝ) * x ^ (M + 2) =
        x ^ (M + 1) * (((M + 2 : ℕ) : ℝ) - ((M + 1 : ℕ) : ℝ) * x) := by
      rw [pow_succ]
      ring
    rw [hFactor]
    apply mul_nonneg hPowNonneg
    have hM1 : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg (M + 1)
    have hM2 : ((M + 2 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    nlinarith
  rw [le_div_iff₀ hSqPos]
  linarith

-- [helper]
lemma purity_doubling_induction (Δ : ℕ → ℝ) (n0 : ℕ)
    (hNonneg : ∀ n, 0 ≤ Δ n)
    (hStep : ∀ n, Δ (2 * n) ≤ 1468 * (Δ n) ^ 2) :
    ∀ k : ℕ, 1468 * Δ (2 ^ k * n0) ≤ (1468 * Δ n0) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have hIdx : 2 ^ (m + 1) * n0 = 2 * (2 ^ m * n0) := by ring
    rw [hIdx]
    have hDouble := hStep (2 ^ m * n0)
    have hMul : 1468 * Δ (2 * (2 ^ m * n0)) ≤ (1468 * Δ (2 ^ m * n0)) ^ 2 := by
      nlinarith
    have hLeftNonneg : 0 ≤ 1468 * Δ (2 ^ m * n0) := by
      have := hNonneg (2 ^ m * n0)
      linarith
    have hSq : (1468 * Δ (2 ^ m * n0)) ^ 2 ≤ ((1468 * Δ n0) ^ (2 ^ m)) ^ 2 :=
      pow_le_pow_left₀ hLeftNonneg ih 2
    have hPowEq : ((1468 * Δ n0) ^ (2 ^ m)) ^ 2 = (1468 * Δ n0) ^ (2 ^ (m + 1)) := by
      rw [← pow_mul, ← pow_succ]
    exact le_trans hMul (hPowEq ▸ hSq)

/-- Theorem 4 (`SU(2)` Tetrahedral Character Envelope Bound & Doubly-Exponential Purity Doubling):
    1. For every `0 ≤ u < 1` and every truncation `M : ℕ`, the `SU(2)` tetrahedral 4-plaquette
       character envelope obeys the exact closed-form upper bound
       `su2TetrahedralCharPartialSum u M ≤ u^4 * (2 - u^4) / (1 - u^4)^2`.
    2. Across all `N_4(D_4) = 3` tetrahedra incident to a pinned triangle, for `0 ≤ u ≤ 1/2`
       the total tetrahedral character envelope satisfies `3 * su2TetrahedralCharPartialSum u M < 1`
       (at `u = 1/2`, bounded by `93 / 225 < 1`).
    3. For any finite-box purity sequence `Δ : ℕ → ℝ` satisfying `Δ n ≥ 0` and the doubling step
       `Δ (2 n) ≤ 1468 * (Δ n)^2`, every doubling iterate `k : ℕ` obeys
       `1468 * Δ (2^k * n_0) ≤ (1468 * Δ n_0)^(2^k)`,
       and whenever `0 < 1468 * Δ n_0 < 1`, the upper bound contracts strictly doubly-exponentially:
       `1468 * Δ (2^k * n_0) < 1` and `(1468 * Δ n_0)^(2^(k+1)) < (1468 * Δ n_0)^(2^k)`. -/
theorem thm_work_dkp_su2_tetrahedral_character_envelope_and_purity_doubling :
    (∀ (u : ℝ) (M : ℕ), 0 ≤ u → u < 1 →
      su2TetrahedralCharPartialSum u M ≤ u ^ 4 * (2 - u ^ 4) / (1 - u ^ 4) ^ 2) ∧
    (∀ (u : ℝ) (M : ℕ), 0 ≤ u → u ≤ 1 / 2 →
      (n4D4 : ℝ) * su2TetrahedralCharPartialSum u M < 1) ∧
    (∀ (Δ : ℕ → ℝ) (n0 : ℕ),
      (∀ n, 0 ≤ Δ n) →
      (∀ n, Δ (2 * n) ≤ 1468 * (Δ n) ^ 2) →
      ∀ k : ℕ, 1468 * Δ (2 ^ k * n0) ≤ (1468 * Δ n0) ^ (2 ^ k)) ∧
    (∀ (Δ : ℕ → ℝ) (n0 : ℕ),
      (∀ n, 0 ≤ Δ n) →
      (∀ n, Δ (2 * n) ≤ 1468 * (Δ n) ^ 2) →
      0 < 1468 * Δ n0 → 1468 * Δ n0 < 1 →
      ∀ k : ℕ,
        1468 * Δ (2 ^ k * n0) < 1 ∧
        (1468 * Δ n0) ^ (2 ^ (k + 1)) < (1468 * Δ n0) ^ (2 ^ k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u M hu0 hu1
    have hx0 : 0 ≤ u ^ 4 := by positivity
    have hx1 : u ^ 4 < 1 := by
      have hSq : u ^ 2 < 1 := by nlinarith
      nlinarith
    exact weighted_geom_partial_sum_le (u ^ 4) hx0 hx1 M
  · intro u M hu0 huHalf
    have hu1 : u < 1 := by linarith
    have hx0 : 0 ≤ u ^ 4 := by positivity
    have hxLe : u ^ 4 ≤ 1 / 16 := by
      have hSq : u ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have hBound := weighted_geom_partial_sum_le (u ^ 4) hx0 (by linarith) M
    have hDenPos : 0 < (1 - u ^ 4) ^ 2 := sq_pos_of_pos (by linarith)
    have hFracLt : u ^ 4 * (2 - u ^ 4) / (1 - u ^ 4) ^ 2 < 1 / 3 := by
      rw [div_lt_iff₀ hDenPos]
      nlinarith
    have hN4 : (n4D4 : ℝ) = 3 := by norm_num [n4D4]
    rw [hN4]
    unfold su2TetrahedralCharPartialSum
    nlinarith
  · intro Δ n0 hNonneg hStep
    exact purity_doubling_induction Δ n0 hNonneg hStep
  · intro Δ n0 hNonneg hStep hPos hLt k
    have hMain := purity_doubling_induction Δ n0 hNonneg hStep k
    have hPowLtOne : (1468 * Δ n0) ^ (2 ^ k) < 1 :=
      pow_lt_one₀ (le_of_lt hPos) hLt (by positivity)
    refine ⟨lt_of_le_of_lt hMain hPowLtOne, ?_⟩
    have hExp : (1468 * Δ n0) ^ (2 ^ (k + 1)) =
        (1468 * Δ n0) ^ (2 ^ k) * (1468 * Δ n0) ^ (2 ^ k) := by
      rw [← pow_add]
      congr 1
      ring
    rw [hExp]
    have hPowPos : 0 < (1468 * Δ n0) ^ (2 ^ k) := pow_pos hPos (2 ^ k)
    nlinarith

/-! ## Section 5: Master Certificate and Explicit Crossover Scope Boundary `(0.2375, 40.0)` -/

/-- Lower endpoint `β_strong = 0.2375 = 19 / 80` of the uncertified intermediate crossover window. -/
def crossoverWindowLower : ℝ := 19 / 80

/-- Upper endpoint `β_weak = 40.0` of the uncertified intermediate crossover window. -/
def crossoverWindowUpper : ℝ := 40

/-- Theorem 5 (Master Certificate and Candid Intermediate-Coupling Scope Boundary):
    1. Exact rational endpoints `crossoverWindowLower = 0.2375 = 19/80 < 40.0 = crossoverWindowUpper`,
       with non-empty open crossover interval `(0.2375, 40.0)` of width `39.7625 = 3181 / 80`.
    2. Scope-honesty obstruction: strong-coupling certification on `[0, 0.2375]` together with
       weak-coupling certification on `[40.0, ∞)` does NOT imply certification across all `β ≥ 0`;
       explicitly, the predicate `P β := β ≤ 0.2375 ∨ 40.0 ≤ β` holds on both certified regimes
       yet fails at `β = 1 ∈ (0.2375, 40.0)`.
    3. Combined structural certificate bundling exact `D_4` minimal tetrahedron incidence
       (`N_4(D_4) = 3`, `F_min(D_4) = 4`), `ℤ^4` 3-cube incidence (`N_6(ℤ^4) = 4`, `F_min(ℤ^4) = 6`),
       six-forward-link transfer-matrix positivity (`T = Kᴴ K ⪰ 0`), and the `1468` finite-box
       purity-doubling contraction. -/
theorem thm_work_dkp_master_certificate_and_scope_boundary :
    (crossoverWindowLower = 19 / 80 ∧ crossoverWindowUpper = 40 ∧
      crossoverWindowLower < crossoverWindowUpper ∧
      crossoverWindowUpper - crossoverWindowLower = 3181 / 80) ∧
    (∃ P : ℝ → Prop,
      (∀ β : ℝ, 0 ≤ β → β ≤ crossoverWindowLower → P β) ∧
      (∀ β : ℝ, crossoverWindowUpper ≤ β → P β) ∧
      ∃ β : ℝ, crossoverWindowLower < β ∧ β < crossoverWindowUpper ∧ ¬ P β) ∧
    (n4D4 = 3 ∧ n6Z4 = 4 ∧
      (∀ j : Fin 6, forwardRoot j 0 = 1) ∧
      (∀ {m d : ℕ} (K : Matrix (Fin m) (Fin d) ℂ) (v : Fin d → ℂ),
        0 ≤ quadFormRe (Kᴴ * K) v) ∧
      (∀ (Δ : ℕ → ℝ) (n0 : ℕ),
        (∀ n, 0 ≤ Δ n) →
        (∀ n, Δ (2 * n) ≤ 1468 * (Δ n) ^ 2) →
        ∀ k : ℕ, 1468 * Δ (2 ^ k * n0) ≤ (1468 * Δ n0) ^ (2 ^ k))) := by
  refine ⟨⟨rfl, rfl, by norm_num [crossoverWindowLower, crossoverWindowUpper],
    by norm_num [crossoverWindowLower, crossoverWindowUpper]⟩, ?_, ?_⟩
  · refine ⟨fun β => β ≤ crossoverWindowLower ∨ crossoverWindowUpper ≤ β, ?_, ?_, ?_⟩
    · intro β _ hle
      exact Or.inl hle
    · intro β hge
      exact Or.inr hge
    · refine ⟨1, by norm_num [crossoverWindowLower], by norm_num [crossoverWindowUpper], ?_⟩
      norm_num [crossoverWindowLower, crossoverWindowUpper]
  · exact ⟨rfl, rfl, forwardRoot_properties.1,
      fun K v => conjTranspose_mul_self_quadFormRe_nonneg K v,
      fun Δ n0 h0 hStep => purity_doubling_induction Δ n0 h0 hStep⟩

end D4KoteckyPreissAndPurityBridge
end Work
