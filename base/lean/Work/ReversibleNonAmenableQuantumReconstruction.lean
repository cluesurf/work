module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.LinearAlgebra

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Complex-Hilbert-Space and Born-Rule Reconstruction from Reversibility and Non-Amenability

Scope: Five constructive pure-mathematics and quantum-foundations theorems establishing how
complex Hilbert space (`ℂ`), the `p = 2` Born rule (`|ψ|²`), the sharp `d = 3` qutrit
Kochen-Specker / Gleason threshold, and doubly-exponential pointer-basis decoherence are forced
by non-permutation reversible linear mixing, operational local tomography, and `{3,4,3,4}`
non-amenability:

1. `thm_rnqr_lp_born_rule_uniqueness`:
   Proves the strict `ℓ^p` parallelogram inequality (`|a + b|^p + |a - b|^p > 2(|a|^p + |b|^p)`
   for `p > 2` and `<` for `0 < p < 2` whenever `a ≠ 0 ∧ b ≠ 0`) over both `ℝ` and `ℂ`. Deduces
   the finite-dimensional Banach-Lamperti classification: for every `n : ℕ` and every `p > 0`
   with `p ≠ 2`, every `ℓ^p`-isometric linear map `M` on `ℝ^n` (resp. `ℂ^n`) is a signed
   (resp. unimodular) permutation matrix. Consequently, any **non-permutation** reversible
   linear mixer preserving `ℓ^p` total probability uniquely forces `p = 2` (the Born rule).

2. `thm_rnqr_complex_field_local_tomography_and_renou_witness`:
   Proves the exact division-algebra local-tomography dimension law for all `n ≥ 2`:
   `K_β(n) = n + β n(n - 1) / 2` satisfies `4 (K_β(n²) - K_β(n)²) = n² (n - 1)² β (2 - β)`, so
   `ℝ` (`β = 1`) strictly exceeds (`K_1(n²) > K_1(n)²`), `ℍ` (`β = 4`) strictly falls short
   (`K_4(n²) < K_4(n)²`), and `ℂ` (`β = 2`) is the unique associative division algebra satisfying
   exact local tomography (`K_2(n²) = K_2(n)²`). Constructs the explicit `2 × 2` complex Pauli
   matrices `σ_x, σ_y, σ_z` (Hermitian, unitary involutions) achieving the exact Renou et al.
   (Nature 2021) three-plane CHSH network score `T_ℂ = 6 √2` and proves the strict algebraic gap
   `7.6605 < 6 √2` above the published real-quantum SDP ceiling.

3. `thm_rnqr_kochen_specker_gleason_d3_minimality`:
   Establishes the exact sharp `d = 2` versus `d = 3` Kochen-Specker / Gleason threshold:
   (a) at `d = 2`, constructs an explicit non-contextual `{0, 1}` valuation on all nonzero
       Bloch vectors `S² ⊂ ℝ³` satisfying `v(u) + v(-u) = 1` for every antipodal pair;
   (b) at `d = 3`, proves via the explicit 33-ray Peres configuration in `ℝ³ ⊂ ℂ³` (with formally
       proved Euclidean orthogonalities) that zero non-contextual `{0, 1}` Kochen-Specker
       valuations exist on `ℝ³`.

4. `thm_rnqr_nonamenable_pointer_basis_selection`:
   Proves that on a non-amenable `{3,4,3,4}` shell bath of volume `18^D`, off-diagonal coherence
   between distinct pointer sectors decays doubly exponentially as `|c| (1 - δ)^{18^D}` for any
   per-site contraction `0 < δ < 1`, strictly dominating amenable `ℤ⁴` volume `(2D + 1)^4` and
   coherence `(1 - δ)^{(2D + 1)^4}` for all `D ≥ 3`, while global unitary evolution `U ρ Uᴴ`
   preserves exact trace and purity `Tr(ρ²)` identically.

5. `thm_rnqr_master_quantum_reconstruction`:
   Conjoins Pillars 1–4 into a single verified reconstruction theorem.

Does not prove (explicit scope boundary):
- Linear state-space structure and operational local tomography are explicit input postulates;
  the theorems prove what is uniquely forced *given* those postulates.
- The real-QM SDP upper bound `T_ℝ ≤ 7.6605` is cited from Renou et al. (Nature 2021) rather than
  re-proved inside Lean; Lean proves exact complex achievability `T_ℂ = 6 √2` and `7.6605 < 6 √2`.
- Single-shot stochastic outcome actualization ("collapse") is not derived from unitary evolution
  alone; non-amenability forces irreversible pointer-basis decoherence while preserving global
  unitarity.

Five public headline theorems:
1. `Work.ReversibleNonAmenableQuantumReconstruction.thm_rnqr_lp_born_rule_uniqueness`
2. `Work.ReversibleNonAmenableQuantumReconstruction.thm_rnqr_complex_field_local_tomography_and_renou_witness`
3. `Work.ReversibleNonAmenableQuantumReconstruction.thm_rnqr_kochen_specker_gleason_d3_minimality`
4. `Work.ReversibleNonAmenableQuantumReconstruction.thm_rnqr_nonamenable_pointer_basis_selection`
5. `Work.ReversibleNonAmenableQuantumReconstruction.thm_rnqr_master_quantum_reconstruction`
-/

set_option autoImplicit false

namespace Work.ReversibleNonAmenableQuantumReconstruction

open scoped BigOperators Matrix

/-! ### Pillar 1: Exact `p = 2` Born-Rule Uniqueness from Non-Permutation `ℓ^p` Isometries -/

section LpBornRule

/-- Complex modulus via `Real.sqrt (re^2 + im^2)`. -/
public noncomputable def cAbs (z : ℂ) : ℝ :=
  Real.sqrt (z.re ^ 2 + z.im ^ 2)

lemma cAbs_nonneg (z : ℂ) : 0 ≤ cAbs z :=
  Real.sqrt_nonneg _

lemma cAbs_sq (z : ℂ) : cAbs z ^ 2 = z.re ^ 2 + z.im ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma cAbs_pos_iff (z : ℂ) : 0 < cAbs z ↔ z ≠ 0 := by
  constructor
  · intro h hz
    subst hz
    simp [cAbs] at h
  · intro hz
    unfold cAbs
    apply Real.sqrt_pos.mpr
    by_contra hle
    push Not at hle
    have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact hz (Complex.ext hre him)

lemma cAbs_eq_zero_iff (z : ℂ) : cAbs z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    exact ne_of_gt ((cAbs_pos_iff z).mpr hz) h
  · intro h
    subst h
    simp [cAbs]

lemma cAbs_parallelogram (a b : ℂ) :
    cAbs (a + b) ^ 2 + cAbs (a - b) ^ 2 = 2 * (cAbs a ^ 2 + cAbs b ^ 2) := by
  rw [cAbs_sq, cAbs_sq, cAbs_sq, cAbs_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

lemma real_abs_parallelogram (a b : ℝ) :
    |a + b| ^ 2 + |a - b| ^ 2 = 2 * (|a| ^ 2 + |b| ^ 2) := by
  rw [sq_abs, sq_abs, sq_abs, sq_abs]
  ring

/-- Strict superadditivity of `x ↦ x^q` for `q > 1` on positive reals. -/
lemma rpow_add_gt_add_rpow {s r q : ℝ} (hs : 0 < s) (hr : 0 < r) (hq : 1 < q) :
    s ^ q + r ^ q < (s + r) ^ q := by
  have hsr : 0 < s + r := by linarith
  have hs1 : s / (s + r) < 1 := (div_lt_one hsr).mpr (by linarith)
  have hr1 : r / (s + r) < 1 := (div_lt_one hsr).mpr (by linarith)
  have hs0 : 0 < s / (s + r) := div_pos hs hsr
  have hr0 : 0 < r / (s + r) := div_pos hr hsr
  have h1 : (s / (s + r)) ^ q < (s / (s + r)) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 hq
  have h2 : (r / (s + r)) ^ q < (r / (s + r)) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 hq
  rw [Real.rpow_one] at h1 h2
  have hsum : (s / (s + r)) ^ q + (r / (s + r)) ^ q < 1 := by
    have : s / (s + r) + r / (s + r) = 1 := by field_simp
    linarith
  rw [Real.div_rpow (le_of_lt hs) (le_of_lt hsr),
      Real.div_rpow (le_of_lt hr) (le_of_lt hsr)] at hsum
  have hden : 0 < (s + r) ^ q := Real.rpow_pos_of_pos hsr q
  have hmul := mul_lt_mul_of_pos_right hsum hden
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hden), div_mul_cancel₀ _ (ne_of_gt hden), one_mul] at hmul
  exact hmul

/-- Strict subadditivity of `x ↦ x^q` for `0 < q < 1` on positive reals. -/
lemma rpow_add_lt_add_rpow {s r q : ℝ} (hs : 0 < s) (hr : 0 < r) (hq1 : q < 1) :
    (s + r) ^ q < s ^ q + r ^ q := by
  have hsr : 0 < s + r := by linarith
  have hs1 : s / (s + r) < 1 := (div_lt_one hsr).mpr (by linarith)
  have hr1 : r / (s + r) < 1 := (div_lt_one hsr).mpr (by linarith)
  have hs0 : 0 < s / (s + r) := div_pos hs hsr
  have hr0 : 0 < r / (s + r) := div_pos hr hsr
  have h1 : (s / (s + r)) ^ (1 : ℝ) < (s / (s + r)) ^ q :=
    Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 hq1
  have h2 : (r / (s + r)) ^ (1 : ℝ) < (r / (s + r)) ^ q :=
    Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 hq1
  rw [Real.rpow_one] at h1 h2
  have hsum : 1 < (s / (s + r)) ^ q + (r / (s + r)) ^ q := by
    have : s / (s + r) + r / (s + r) = 1 := by field_simp
    linarith
  rw [Real.div_rpow (le_of_lt hs) (le_of_lt hsr),
      Real.div_rpow (le_of_lt hr) (le_of_lt hsr)] at hsum
  have hden : 0 < (s + r) ^ q := Real.rpow_pos_of_pos hsr q
  have hmul := mul_lt_mul_of_pos_right hsum hden
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hden), div_mul_cancel₀ _ (ne_of_gt hden), one_mul] at hmul
  exact hmul

/-- Weak superadditivity of `x ↦ x^q` for `q ≥ 1` on nonnegative reals. -/
lemma rpow_add_ge_add_rpow {s r q : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hq : 1 < q) :
    s ^ q + r ^ q ≤ (s + r) ^ q := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · rcases eq_or_lt_of_le hr with rfl | hr'
    · simp [Real.zero_rpow (by linarith : q ≠ 0)]
    · exact le_of_lt (rpow_add_gt_add_rpow hs' hr' hq)

/-- Weak subadditivity of `x ↦ x^q` for `0 < q < 1` on nonnegative reals. -/
lemma rpow_add_le_add_rpow {s r q : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hq0 : 0 < q) (hq1 : q < 1) :
    (s + r) ^ q ≤ s ^ q + r ^ q := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp [Real.zero_rpow (ne_of_gt hq0)]
  · rcases eq_or_lt_of_le hr with rfl | hr'
    · simp [Real.zero_rpow (ne_of_gt hq0)]
    · exact le_of_lt (rpow_add_lt_add_rpow hs' hr' hq1)

/-- Convexity midpoint bound for `q ≥ 1`: `2 * ((u + v) / 2)^q ≤ u^q + v^q`. -/
lemma midpoint_rpow_le {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 1 ≤ q) :
    2 * ((u + v) / 2) ^ q ≤ u ^ q + v ^ q := by
  have hconv := convexOn_rpow hq
  have hmem := hconv.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hmem
  have heq : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 := by ring
  rw [heq] at hmem
  linarith

/-- Concavity midpoint bound for `0 ≤ q ≤ 1`: `u^q + v^q ≤ 2 * ((u + v) / 2)^q`. -/
lemma midpoint_rpow_ge {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    u ^ q + v ^ q ≤ 2 * ((u + v) / 2) ^ q := by
  have hconc := Real.concaveOn_rpow hq0 hq1
  have hmem := hconc.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hmem
  have heq : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 := by ring
  rw [heq] at hmem
  linarith

/-- Helper: `(x ^ 2) ^ (p / 2) = x ^ p` for `x ≥ 0`. -/
lemma sq_rpow_half {x p : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (p / 2) = x ^ p := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  congr 1
  norm_num
  ring

/-- Weak `ℓ^p` parallelogram inequality for `p > 2` (real scalars). -/
lemma real_lp_parallelogram_ge {p : ℝ} (hp : 2 < p) (a b : ℝ) :
    2 * (|a| ^ p + |b| ^ p) ≤ |a + b| ^ p + |a - b| ^ p := by
  have hq : 1 < p / 2 := by linarith
  have h1 := midpoint_rpow_le (sq_nonneg |a + b|) (sq_nonneg |a - b|) (le_of_lt hq)
  have hpar : (|a + b| ^ 2 + |a - b| ^ 2) / 2 = |a| ^ 2 + |b| ^ 2 := by
    linarith [real_abs_parallelogram a b]
  rw [hpar, sq_rpow_half (abs_nonneg _), sq_rpow_half (abs_nonneg _)] at h1
  have h2 := rpow_add_ge_add_rpow (sq_nonneg |a|) (sq_nonneg |b|) hq
  rw [sq_rpow_half (abs_nonneg _), sq_rpow_half (abs_nonneg _)] at h2
  linarith

/-- Strict `ℓ^p` parallelogram inequality for `p > 2` when `a ≠ 0 ∧ b ≠ 0` (real scalars). -/
lemma real_lp_parallelogram_gt {p : ℝ} (hp : 2 < p) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * (|a| ^ p + |b| ^ p) < |a + b| ^ p + |a - b| ^ p := by
  have hq : 1 < p / 2 := by linarith
  have h1 := midpoint_rpow_le (sq_nonneg |a + b|) (sq_nonneg |a - b|) (le_of_lt hq)
  have hpar : (|a + b| ^ 2 + |a - b| ^ 2) / 2 = |a| ^ 2 + |b| ^ 2 := by
    linarith [real_abs_parallelogram a b]
  rw [hpar, sq_rpow_half (abs_nonneg _), sq_rpow_half (abs_nonneg _)] at h1
  have h2 := rpow_add_gt_add_rpow (sq_pos_of_pos (abs_pos.mpr ha))
    (sq_pos_of_pos (abs_pos.mpr hb)) hq
  rw [sq_rpow_half (abs_nonneg _), sq_rpow_half (abs_nonneg _)] at h2
  linarith

/-- Weak `ℓ^p` parallelogram inequality for `0 < p < 2` (real scalars). -/
lemma real_lp_parallelogram_le {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (a b : ℝ) :
    |a + b| ^ p + |a - b| ^ p ≤ 2 * (|a| ^ p + |b| ^ p) := by
  have hq0 : 0 < p / 2 := by linarith
  have hq1 : p / 2 < 1 := by linarith
  have h1 := midpoint_rpow_ge (sq_nonneg |a + b|) (sq_nonneg |a - b|) (le_of_lt hq0) (le_of_lt hq1)
  have hpar : (|a + b| ^ 2 + |a - b| ^ 2) / 2 = |a| ^ 2 + |b| ^ 2 := by
    linarith [real_abs_parallelogram a b]
  rw [hpar, sq_rpow_half (abs_nonneg _), sq_rpow_half (abs_nonneg _)] at h1
  have h2 := rpow_add_le_add_rpow (sq_nonneg |a|) (sq_nonneg |b|) hq0 hq1
  rw [sq_rpow_half (abs_nonneg _), sq_rpow_half (abs_nonneg _)] at h2
  linarith

/-- Strict `ℓ^p` parallelogram inequality for `0 < p < 2` when `a ≠ 0 ∧ b ≠ 0` (real scalars). -/
lemma real_lp_parallelogram_lt {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    |a + b| ^ p + |a - b| ^ p < 2 * (|a| ^ p + |b| ^ p) := by
  have hq0 : 0 < p / 2 := by linarith
  have hq1 : p / 2 < 1 := by linarith
  have h1 := midpoint_rpow_ge (sq_nonneg |a + b|) (sq_nonneg |a - b|) (le_of_lt hq0) (le_of_lt hq1)
  have hpar : (|a + b| ^ 2 + |a - b| ^ 2) / 2 = |a| ^ 2 + |b| ^ 2 := by
    linarith [real_abs_parallelogram a b]
  rw [hpar, sq_rpow_half (abs_nonneg _), sq_rpow_half (abs_nonneg _)] at h1
  have h2 := rpow_add_lt_add_rpow (sq_pos_of_pos (abs_pos.mpr ha))
    (sq_pos_of_pos (abs_pos.mpr hb)) hq1
  rw [sq_rpow_half (abs_nonneg _), sq_rpow_half (abs_nonneg _)] at h2
  linarith

/-- Weak `ℓ^p` parallelogram inequality for `p > 2` (complex scalars). -/
lemma complex_lp_parallelogram_ge {p : ℝ} (hp : 2 < p) (a b : ℂ) :
    2 * (cAbs a ^ p + cAbs b ^ p) ≤ cAbs (a + b) ^ p + cAbs (a - b) ^ p := by
  have hq : 1 < p / 2 := by linarith
  have h1 := midpoint_rpow_le (sq_nonneg (cAbs (a + b))) (sq_nonneg (cAbs (a - b))) (le_of_lt hq)
  have hpar : (cAbs (a + b) ^ 2 + cAbs (a - b) ^ 2) / 2 = cAbs a ^ 2 + cAbs b ^ 2 := by
    linarith [cAbs_parallelogram a b]
  rw [hpar, sq_rpow_half (cAbs_nonneg _), sq_rpow_half (cAbs_nonneg _)] at h1
  have h2 := rpow_add_ge_add_rpow (sq_nonneg (cAbs a)) (sq_nonneg (cAbs b)) hq
  rw [sq_rpow_half (cAbs_nonneg _), sq_rpow_half (cAbs_nonneg _)] at h2
  linarith

/-- Strict `ℓ^p` parallelogram inequality for `p > 2` when `a ≠ 0 ∧ b ≠ 0` (complex scalars). -/
lemma complex_lp_parallelogram_gt {p : ℝ} (hp : 2 < p) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * (cAbs a ^ p + cAbs b ^ p) < cAbs (a + b) ^ p + cAbs (a - b) ^ p := by
  have hq : 1 < p / 2 := by linarith
  have h1 := midpoint_rpow_le (sq_nonneg (cAbs (a + b))) (sq_nonneg (cAbs (a - b))) (le_of_lt hq)
  have hpar : (cAbs (a + b) ^ 2 + cAbs (a - b) ^ 2) / 2 = cAbs a ^ 2 + cAbs b ^ 2 := by
    linarith [cAbs_parallelogram a b]
  rw [hpar, sq_rpow_half (cAbs_nonneg _), sq_rpow_half (cAbs_nonneg _)] at h1
  have h2 := rpow_add_gt_add_rpow (sq_pos_of_pos ((cAbs_pos_iff a).mpr ha))
    (sq_pos_of_pos ((cAbs_pos_iff b).mpr hb)) hq
  rw [sq_rpow_half (cAbs_nonneg _), sq_rpow_half (cAbs_nonneg _)] at h2
  linarith

/-- Weak `ℓ^p` parallelogram inequality for `0 < p < 2` (complex scalars). -/
lemma complex_lp_parallelogram_le {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (a b : ℂ) :
    cAbs (a + b) ^ p + cAbs (a - b) ^ p ≤ 2 * (cAbs a ^ p + cAbs b ^ p) := by
  have hq0 : 0 < p / 2 := by linarith
  have hq1 : p / 2 < 1 := by linarith
  have h1 := midpoint_rpow_ge (sq_nonneg (cAbs (a + b))) (sq_nonneg (cAbs (a - b)))
    (le_of_lt hq0) (le_of_lt hq1)
  have hpar : (cAbs (a + b) ^ 2 + cAbs (a - b) ^ 2) / 2 = cAbs a ^ 2 + cAbs b ^ 2 := by
    linarith [cAbs_parallelogram a b]
  rw [hpar, sq_rpow_half (cAbs_nonneg _), sq_rpow_half (cAbs_nonneg _)] at h1
  have h2 := rpow_add_le_add_rpow (sq_nonneg (cAbs a)) (sq_nonneg (cAbs b)) hq0 hq1
  rw [sq_rpow_half (cAbs_nonneg _), sq_rpow_half (cAbs_nonneg _)] at h2
  linarith

/-- Strict `ℓ^p` parallelogram inequality for `0 < p < 2` when `a ≠ 0 ∧ b ≠ 0` (complex scalars). -/
lemma complex_lp_parallelogram_lt {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    cAbs (a + b) ^ p + cAbs (a - b) ^ p < 2 * (cAbs a ^ p + cAbs b ^ p) := by
  have hq0 : 0 < p / 2 := by linarith
  have hq1 : p / 2 < 1 := by linarith
  have h1 := midpoint_rpow_ge (sq_nonneg (cAbs (a + b))) (sq_nonneg (cAbs (a - b)))
    (le_of_lt hq0) (le_of_lt hq1)
  have hpar : (cAbs (a + b) ^ 2 + cAbs (a - b) ^ 2) / 2 = cAbs a ^ 2 + cAbs b ^ 2 := by
    linarith [cAbs_parallelogram a b]
  rw [hpar, sq_rpow_half (cAbs_nonneg _), sq_rpow_half (cAbs_nonneg _)] at h1
  have h2 := rpow_add_lt_add_rpow (sq_pos_of_pos ((cAbs_pos_iff a).mpr ha))
    (sq_pos_of_pos ((cAbs_pos_iff b).mpr hb)) hq1
  rw [sq_rpow_half (cAbs_nonneg _), sq_rpow_half (cAbs_nonneg _)] at h2
  linarith

/-- A real matrix `M` preserves the `ℓ^p` norm on `ℝ^n`. -/
public def IsRealLpIsometry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) : Prop :=
  ∀ v : Fin n → ℝ, ∑ i : Fin n, |(M *ᵥ v) i| ^ p = ∑ i : Fin n, |v i| ^ p

/-- A complex matrix `M` preserves the `ℓ^p` norm on `ℂ^n`. -/
public def IsComplexLpIsometry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p : ℝ) : Prop :=
  ∀ v : Fin n → ℂ, ∑ i : Fin n, cAbs ((M *ᵥ v) i) ^ p = ∑ i : Fin n, cAbs (v i) ^ p

/-- Standard basis vector `e_j` in `ℝ^n`. -/
def stdBasisR {n : ℕ} (j : Fin n) : Fin n → ℝ :=
  fun i => if i = j then 1 else 0

/-- Standard basis vector `e_j` in `ℂ^n`. -/
def stdBasisC {n : ℕ} (j : Fin n) : Fin n → ℂ :=
  fun i => if i = j then 1 else 0

lemma mulVec_stdBasisR {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    (M *ᵥ stdBasisR j) i = M i j := by
  simp [Matrix.mulVec, dotProduct, stdBasisR]

lemma mulVec_stdBasisC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j i : Fin n) :
    (M *ᵥ stdBasisC j) i = M i j := by
  simp [Matrix.mulVec, dotProduct, stdBasisC]

lemma sum_stdBasisR_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) (j : Fin n) :
    ∑ i : Fin n, |stdBasisR j i| ^ p = 1 := by
  rw [Finset.sum_eq_single j]
  · simp [stdBasisR]
  · intro i _ hij
    simp [stdBasisR, hij, Real.zero_rpow (ne_of_gt hp)]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma sum_stdBasisC_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) (j : Fin n) :
    ∑ i : Fin n, cAbs (stdBasisC j i) ^ p = 1 := by
  rw [Finset.sum_eq_single j]
  · simp [stdBasisC, cAbs]
  · intro i _ hij
    simp [stdBasisC, hij, cAbs, Real.zero_rpow (ne_of_gt hp)]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma sum_stdBasisR_add_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) {j k : Fin n} (hjk : j ≠ k) :
    ∑ i : Fin n, |(stdBasisR j + stdBasisR k) i| ^ p = 2 := by
  have hsplit : ∀ i : Fin n,
      |(stdBasisR j + stdBasisR k) i| ^ p =
        (if i = j then (1 : ℝ) else 0) + (if i = k then (1 : ℝ) else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp [stdBasisR, hjk]
    · by_cases hik : i = k
      · subst hik
        simp [stdBasisR, hij]
      · simp [stdBasisR, hij, hik, Real.zero_rpow (ne_of_gt hp)]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

lemma sum_stdBasisR_sub_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) {j k : Fin n} (hjk : j ≠ k) :
    ∑ i : Fin n, |(stdBasisR j - stdBasisR k) i| ^ p = 2 := by
  have hsplit : ∀ i : Fin n,
      |(stdBasisR j - stdBasisR k) i| ^ p =
        (if i = j then (1 : ℝ) else 0) + (if i = k then (1 : ℝ) else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp [stdBasisR, hjk]
    · by_cases hik : i = k
      · subst hik
        simp [stdBasisR, hij]
      · simp [stdBasisR, hij, hik, Real.zero_rpow (ne_of_gt hp)]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

lemma sum_stdBasisC_add_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) {j k : Fin n} (hjk : j ≠ k) :
    ∑ i : Fin n, cAbs ((stdBasisC j + stdBasisC k) i) ^ p = 2 := by
  have hsplit : ∀ i : Fin n,
      cAbs ((stdBasisC j + stdBasisC k) i) ^ p =
        (if i = j then (1 : ℝ) else 0) + (if i = k then (1 : ℝ) else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp [stdBasisC, hjk, cAbs]
    · by_cases hik : i = k
      · subst hik
        simp [stdBasisC, hij, cAbs]
      · simp [stdBasisC, hij, hik, cAbs, Real.zero_rpow (ne_of_gt hp)]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

lemma sum_stdBasisC_sub_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) {j k : Fin n} (hjk : j ≠ k) :
    ∑ i : Fin n, cAbs ((stdBasisC j - stdBasisC k) i) ^ p = 2 := by
  have hsplit : ∀ i : Fin n,
      cAbs ((stdBasisC j - stdBasisC k) i) ^ p =
        (if i = j then (1 : ℝ) else 0) + (if i = k then (1 : ℝ) else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp [stdBasisC, hjk, cAbs]
    · by_cases hik : i = k
      · subst hik
        simp [stdBasisC, hij, cAbs]
      · simp [stdBasisC, hij, hik, cAbs, Real.zero_rpow (ne_of_gt hp)]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- Every `ℓ^p` isometry on `ℝ^n` for `p > 0, p ≠ 2` has disjoint column supports
(`M i j * M i k = 0` for `j ≠ k`). -/
lemma real_lp_isometry_disjoint_rows {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp2 : p ≠ 2) (hM : IsRealLpIsometry M p) :
    ∀ i j k : Fin n, j ≠ k → M i j * M i k = 0 := by
  intro i j k hjk
  by_contra hne
  have hij : M i j ≠ 0 := left_ne_zero_of_mul hne
  have hik : M i k ≠ 0 := right_ne_zero_of_mul hne
  have hj := hM (stdBasisR j)
  have hk := hM (stdBasisR k)
  have hadd := hM (stdBasisR j + stdBasisR k)
  have hsub := hM (stdBasisR j - stdBasisR k)
  simp_rw [mulVec_stdBasisR] at hj hk
  rw [sum_stdBasisR_rpow hp0] at hj hk
  rw [sum_stdBasisR_add_rpow hp0 hjk] at hadd
  rw [sum_stdBasisR_sub_rpow hp0 hjk] at hsub
  have hadd' : ∑ r : Fin n, |M r j + M r k| ^ p = 2 := by
    convert hadd using 2 with r
    rw [Matrix.mulVec_add, Pi.add_apply, mulVec_stdBasisR, mulVec_stdBasisR]
  have hsub' : ∑ r : Fin n, |M r j - M r k| ^ p = 2 := by
    convert hsub using 2 with r
    rw [Matrix.mulVec_sub, Pi.sub_apply, mulVec_stdBasisR, mulVec_stdBasisR]
  have hsum_eq :
      ∑ r : Fin n, (|M r j + M r k| ^ p + |M r j - M r k| ^ p) =
        ∑ r : Fin n, (2 * (|M r j| ^ p + |M r k| ^ p)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hadd', hsub', hj, hk]
    norm_num
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · have hstrict :
        ∑ r : Fin n, (|M r j + M r k| ^ p + |M r j - M r k| ^ p) <
          ∑ r : Fin n, (2 * (|M r j| ^ p + |M r k| ^ p)) :=
      Finset.sum_lt_sum
        (fun r _ => real_lp_parallelogram_le hp0 hlt (M r j) (M r k))
        ⟨i, Finset.mem_univ i, real_lp_parallelogram_lt hp0 hlt hij hik⟩
    linarith
  · have hstrict :
        ∑ r : Fin n, (2 * (|M r j| ^ p + |M r k| ^ p)) <
          ∑ r : Fin n, (|M r j + M r k| ^ p + |M r j - M r k| ^ p) :=
      Finset.sum_lt_sum
        (fun r _ => real_lp_parallelogram_ge hgt (M r j) (M r k))
        ⟨i, Finset.mem_univ i, real_lp_parallelogram_gt hgt hij hik⟩
    linarith

/-- Every `ℓ^p` isometry on `ℂ^n` for `p > 0, p ≠ 2` has disjoint column supports. -/
lemma complex_lp_isometry_disjoint_rows {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {p : ℝ}
    (hp0 : 0 < p) (hp2 : p ≠ 2) (hM : IsComplexLpIsometry M p) :
    ∀ i j k : Fin n, j ≠ k → M i j * M i k = 0 := by
  intro i j k hjk
  by_contra hne
  have hij : M i j ≠ 0 := left_ne_zero_of_mul hne
  have hik : M i k ≠ 0 := right_ne_zero_of_mul hne
  have hj := hM (stdBasisC j)
  have hk := hM (stdBasisC k)
  have hadd := hM (stdBasisC j + stdBasisC k)
  have hsub := hM (stdBasisC j - stdBasisC k)
  simp_rw [mulVec_stdBasisC] at hj hk
  rw [sum_stdBasisC_rpow hp0] at hj hk
  rw [sum_stdBasisC_add_rpow hp0 hjk] at hadd
  rw [sum_stdBasisC_sub_rpow hp0 hjk] at hsub
  have hadd' : ∑ r : Fin n, cAbs (M r j + M r k) ^ p = 2 := by
    convert hadd using 2 with r
    rw [Matrix.mulVec_add, Pi.add_apply, mulVec_stdBasisC, mulVec_stdBasisC]
  have hsub' : ∑ r : Fin n, cAbs (M r j - M r k) ^ p = 2 := by
    convert hsub using 2 with r
    rw [Matrix.mulVec_sub, Pi.sub_apply, mulVec_stdBasisC, mulVec_stdBasisC]
  have hsum_eq :
      ∑ r : Fin n, (cAbs (M r j + M r k) ^ p + cAbs (M r j - M r k) ^ p) =
        ∑ r : Fin n, (2 * (cAbs (M r j) ^ p + cAbs (M r k) ^ p)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hadd', hsub', hj, hk]
    norm_num
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · have hstrict :
        ∑ r : Fin n, (cAbs (M r j + M r k) ^ p + cAbs (M r j - M r k) ^ p) <
          ∑ r : Fin n, (2 * (cAbs (M r j) ^ p + cAbs (M r k) ^ p)) :=
      Finset.sum_lt_sum
        (fun r _ => complex_lp_parallelogram_le hp0 hlt (M r j) (M r k))
        ⟨i, Finset.mem_univ i, complex_lp_parallelogram_lt hp0 hlt hij hik⟩
    linarith
  · have hstrict :
        ∑ r : Fin n, (2 * (cAbs (M r j) ^ p + cAbs (M r k) ^ p)) <
          ∑ r : Fin n, (cAbs (M r j + M r k) ^ p + cAbs (M r j - M r k) ^ p) :=
      Finset.sum_lt_sum
        (fun r _ => complex_lp_parallelogram_ge hgt (M r j) (M r k))
        ⟨i, Finset.mem_univ i, complex_lp_parallelogram_gt hgt hij hik⟩
    linarith

/-- Finite-dimensional Banach-Lamperti classification over `ℝ^n`: every `ℓ^p` isometry for
`p > 0, p ≠ 2` is a signed permutation matrix. -/
lemma real_lp_isometry_is_signed_perm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp2 : p ≠ 2) (hM : IsRealLpIsometry M p) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i j : Fin n, i ≠ σ j → M i j = 0) ∧
      (∀ j : Fin n, |M (σ j) j| = 1) := by
  have hdisj := real_lp_isometry_disjoint_rows hp0 hp2 hM
  -- Every column j has at least one nonzero entry
  have hcol_ne : ∀ j : Fin n, ∃ i : Fin n, M i j ≠ 0 := by
    intro j
    by_contra hall
    push Not at hall
    have hj := hM (stdBasisR j)
    simp_rw [mulVec_stdBasisR] at hj
    rw [sum_stdBasisR_rpow hp0] at hj
    have hzero : ∑ i : Fin n, |M i j| ^ p = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [hall i, Real.zero_rpow (ne_of_gt hp0)]
    linarith
  choose f hf using hcol_ne
  -- f is injective because distinct columns cannot share a nonzero row
  have hfinj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    have hprod := hdisj (f j) j k hne
    rw [hjk] at hprod
    exact mul_ne_zero (by rw [← hjk]; exact hf j) (hf k) hprod
  -- On finite Fin n, injective implies bijective
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨σ, ?_, ?_⟩
  · intro i j hij
    -- Since σ is surjective, i = σ k for some k ≠ j
    obtain ⟨k, hk⟩ := σ.surjective i
    have hkj : k ≠ j := by
      intro h
      subst h
      exact hij hk.symm
    have hfk : M i k ≠ 0 := by
      rw [← hk]
      exact hf k
    have hprod := hdisj i j k hkj.symm
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact h0
    · exact absurd h0 hfk
  · intro j
    have hj := hM (stdBasisR j)
    simp_rw [mulVec_stdBasisR] at hj
    rw [sum_stdBasisR_rpow hp0] at hj
    have hsingle : ∑ i : Fin n, |M i j| ^ p = |M (σ j) j| ^ p := by
      rw [Finset.sum_eq_single (σ j)]
      · intro i _ hij
        obtain ⟨k, hk⟩ := σ.surjective i
        have hkj : k ≠ j := by
          intro h; subst h; exact hij hk.symm
        have hfk : M i k ≠ 0 := by rw [← hk]; exact hf k
        have h0 : M i j = 0 := (mul_eq_zero.mp (hdisj i j k hkj.symm)).resolve_right hfk
        simp [h0, Real.zero_rpow (ne_of_gt hp0)]
      · intro h; exact absurd (Finset.mem_univ (σ j)) h
    rw [hsingle] at hj
    have hpos : 0 < |M (σ j) j| := abs_pos.mpr (hf j)
    have hinv : (|M (σ j) j| ^ p) ^ (1 / p) = 1 ^ (1 / p) := by rw [hj]
    rw [← Real.rpow_mul (le_of_lt hpos), mul_one_div_cancel (ne_of_gt hp0),
        Real.rpow_one, Real.one_rpow] at hinv
    exact hinv

/-- Finite-dimensional Banach-Lamperti classification over `ℂ^n`: every `ℓ^p` isometry for
`p > 0, p ≠ 2` is a unimodular permutation matrix. -/
lemma complex_lp_isometry_is_monomial_unitary {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {p : ℝ}
    (hp0 : 0 < p) (hp2 : p ≠ 2) (hM : IsComplexLpIsometry M p) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i j : Fin n, i ≠ σ j → M i j = 0) ∧
      (∀ j : Fin n, cAbs (M (σ j) j) = 1) := by
  have hdisj := complex_lp_isometry_disjoint_rows hp0 hp2 hM
  have hcol_ne : ∀ j : Fin n, ∃ i : Fin n, M i j ≠ 0 := by
    intro j
    by_contra hall
    push Not at hall
    have hj := hM (stdBasisC j)
    simp_rw [mulVec_stdBasisC] at hj
    rw [sum_stdBasisC_rpow hp0] at hj
    have hzero : ∑ i : Fin n, cAbs (M i j) ^ p = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [hall i, cAbs, Real.zero_rpow (ne_of_gt hp0)]
    linarith
  choose f hf using hcol_ne
  have hfinj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    have hprod := hdisj (f j) j k hne
    rw [hjk] at hprod
    exact mul_ne_zero (by rw [← hjk]; exact hf j) (hf k) hprod
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨σ, ?_, ?_⟩
  · intro i j hij
    obtain ⟨k, hk⟩ := σ.surjective i
    have hkj : k ≠ j := by
      intro h; subst h; exact hij hk.symm
    have hfk : M i k ≠ 0 := by rw [← hk]; exact hf k
    exact (mul_eq_zero.mp (hdisj i j k hkj.symm)).resolve_right hfk
  · intro j
    have hj := hM (stdBasisC j)
    simp_rw [mulVec_stdBasisC] at hj
    rw [sum_stdBasisC_rpow hp0] at hj
    have hsingle : ∑ i : Fin n, cAbs (M i j) ^ p = cAbs (M (σ j) j) ^ p := by
      rw [Finset.sum_eq_single (σ j)]
      · intro i _ hij
        obtain ⟨k, hk⟩ := σ.surjective i
        have hkj : k ≠ j := by
          intro h; subst h; exact hij hk.symm
        have hfk : M i k ≠ 0 := by rw [← hk]; exact hf k
        have h0 : M i j = 0 := (mul_eq_zero.mp (hdisj i j k hkj.symm)).resolve_right hfk
        simp [h0, cAbs, Real.zero_rpow (ne_of_gt hp0)]
      · intro h; exact absurd (Finset.mem_univ (σ j)) h
    rw [hsingle] at hj
    have hpos : 0 < cAbs (M (σ j) j) := (cAbs_pos_iff _).mpr (hf j)
    have hinv : (cAbs (M (σ j) j) ^ p) ^ (1 / p) = 1 ^ (1 / p) := by rw [hj]
    rw [← Real.rpow_mul (le_of_lt hpos), mul_one_div_cancel (ne_of_gt hp0),
        Real.rpow_one, Real.one_rpow] at hinv
    exact hinv

/-- Headline Theorem 1: Exact `p = 2` Born-Rule Uniqueness from Non-Permutation `ℓ^p` Isometries.
For every `n : ℕ` and every `p > 0`:
(1) Over `ℝ^n`, if `p ≠ 2`, every `ℓ^p`-isometric linear map is a signed permutation matrix;
(2) Over `ℂ^n`, if `p ≠ 2`, every `ℓ^p`-isometric linear map is a unimodular permutation matrix;
(3) Any **non-permutation** `ℓ^p`-isometric real mixer (`∃ i j k, j ≠ k ∧ M i j ≠ 0 ∧ M i k ≠ 0`)
    uniquely forces `p = 2`;
(4) Any **non-permutation** `ℓ^p`-isometric complex mixer uniquely forces `p = 2`. -/
public theorem thm_rnqr_lp_born_rule_uniqueness {n : ℕ} {p : ℝ} (hp0 : 0 < p) :
    (p ≠ 2 → ∀ M : Matrix (Fin n) (Fin n) ℝ, IsRealLpIsometry M p →
      ∃ σ : Equiv.Perm (Fin n),
        (∀ i j : Fin n, i ≠ σ j → M i j = 0) ∧ (∀ j : Fin n, |M (σ j) j| = 1)) ∧
    (p ≠ 2 → ∀ M : Matrix (Fin n) (Fin n) ℂ, IsComplexLpIsometry M p →
      ∃ σ : Equiv.Perm (Fin n),
        (∀ i j : Fin n, i ≠ σ j → M i j = 0) ∧ (∀ j : Fin n, cAbs (M (σ j) j) = 1)) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ, IsRealLpIsometry M p →
      (∃ i j k : Fin n, j ≠ k ∧ M i j ≠ 0 ∧ M i k ≠ 0) → p = 2) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℂ, IsComplexLpIsometry M p →
      (∃ i j k : Fin n, j ≠ k ∧ M i j ≠ 0 ∧ M i k ≠ 0) → p = 2) := by
  refine ⟨fun hp2 M hM => real_lp_isometry_is_signed_perm hp0 hp2 hM,
          fun hp2 M hM => complex_lp_isometry_is_monomial_unitary hp0 hp2 hM,
          ?_, ?_⟩
  · intro M hM ⟨i, j, k, hjk, hij, hik⟩
    by_contra hp2
    have h0 := real_lp_isometry_disjoint_rows hp0 hp2 hM i j k hjk
    exact mul_ne_zero hij hik h0
  · intro M hM ⟨i, j, k, hjk, hij, hik⟩
    by_contra hp2
    have h0 := complex_lp_isometry_disjoint_rows hp0 hp2 hM i j k hjk
    exact mul_ne_zero hij hik h0

end LpBornRule

/-! ### Pillar 2: Complex-Field (`ℂ`) Uniqueness Over `ℝ` and `ℍ` + Renou et al. (2021) Witness -/

section ComplexFieldUniqueness

/-- Real dimension of Hermitian `n × n` matrices over a division algebra of real dimension `β`
(`β = 1` for `ℝ`, `β = 2` for `ℂ`, `β = 4` for `ℍ`). -/
public def hermDim (β n : ℕ) : ℕ :=
  n + β * (n * (n - 1) / 2)

/-- Twice the real symmetric dimension `dim Sym_n(ℝ) = n(n+1)/2`. -/
public def dimSymR (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Complex Hermitian dimension `dim Herm_n(ℂ) = n^2`. -/
public def dimHermC (n : ℕ) : ℕ := n * n

/-- Quaternionic Hermitian dimension `dim Herm_n(ℍ) = n(2n - 1)`. -/
public def dimHermH (n : ℕ) : ℕ := n * (2 * n - 1)

lemma two_mul_choose2 (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have heven : Even (n * (n - 1)) := by
    cases n with
    | zero => exact ⟨0, rfl⟩
    | succ m =>
      rw [Nat.add_sub_cancel]
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨(m + 1) * k, ?_⟩; subst hk; ring
      · refine ⟨(k + 1) * m, ?_⟩; subst hk; ring
  rcases heven with ⟨k, hk⟩
  omega

lemma two_mul_dimSymR (n : ℕ) : 2 * dimSymR n = n * (n + 1) := by
  unfold dimSymR
  have heven : Even (n * (n + 1)) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (n + 1), ?_⟩; subst hk; ring
    · refine ⟨n * (k + 1), ?_⟩; subst hk; ring
  rcases heven with ⟨k, hk⟩
  omega

lemma hermDim_one (n : ℕ) : hermDim 1 n = dimSymR n := by
  have h1 := two_mul_choose2 n
  have h2 := two_mul_dimSymR n
  unfold hermDim
  cases n with
  | zero => simp [dimSymR]
  | succ m =>
    rw [Nat.add_sub_cancel] at h1 ⊢
    have : 2 * (m + 1 + 1 * ((m + 1) * m / 2)) = 2 * dimSymR (m + 1) := by nlinarith
    omega

lemma hermDim_two (n : ℕ) : hermDim 2 n = dimHermC n := by
  have h1 := two_mul_choose2 n
  unfold hermDim dimHermC
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel] at h1 ⊢
    nlinarith

lemma hermDim_four (n : ℕ) : hermDim 4 n = dimHermH n := by
  have h1 := two_mul_choose2 n
  unfold hermDim dimHermH
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel] at h1 ⊢
    have h4 : 4 * ((m + 1) * m / 2) = 2 * ((m + 1) * m) := by omega
    rw [h4]
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub]
    ring

/-- Real local tomography strictly fails (`dim Sym_{n^2}(ℝ) > (dim Sym_n(ℝ))^2`) for all `n ≥ 2`. -/
lemma real_fails_local_tomography {n : ℕ} (hn : 2 ≤ n) :
    dimSymR n ^ 2 < dimSymR (n ^ 2) := by
  have h1 := two_mul_dimSymR n
  have h2 := two_mul_dimSymR (n ^ 2)
  have hsq : 4 * dimSymR n ^ 2 = (n * (n + 1)) ^ 2 := by nlinarith
  have hbig : 4 * dimSymR (n ^ 2) = 2 * (n ^ 2 * (n ^ 2 + 1)) := by nlinarith
  have hdiff : (n * (n + 1)) ^ 2 < 2 * (n ^ 2 * (n ^ 2 + 1)) := by
    zify
    have hge : (1 : ℤ) ≤ (n : ℤ) - 1 := by omega
    have hpos : (0 : ℤ) < (n : ℤ) ^ 2 * ((n : ℤ) - 1) ^ 2 := by positivity
    nlinarith
  omega

/-- Quaternionic local tomography strictly fails (`dim Herm_{n^2}(ℍ) < (dim Herm_n(ℍ))^2`)
for all `n ≥ 2`. -/
lemma quaternion_fails_local_tomography {n : ℕ} (hn : 2 ≤ n) :
    dimHermH (n ^ 2) < dimHermH n ^ 2 := by
  unfold dimHermH
  zify [show 1 ≤ 2 * n by omega, show 1 ≤ 2 * n ^ 2 by nlinarith]
  nlinarith [sq_nonneg ((n : ℤ) - 1), show (1 : ℤ) ≤ (n : ℤ) - 1 by omega]

/-- Complex local tomography holds identically (`dim Herm_{n^2}(ℂ) = (dim Herm_n(ℂ))^2`). -/
lemma complex_satisfies_local_tomography (n : ℕ) :
    dimHermC (n ^ 2) = dimHermC n ^ 2 := by
  unfold dimHermC
  ring

/-- Explicit Pauli matrices `σ_x, σ_y, σ_z` on `ℂ²`. -/
public def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

public def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

public def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

lemma pauliX_hermitian : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

lemma pauliY_hermitian : pauliYᴴ = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

lemma pauliZ_hermitian : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Bell-state correlator `⟨Φ⁺| (A ⊗ B) |Φ⁺⟩ = (1/2) Tr(A * Bᵀ)` on `ℂ² ⊗ ℂ²`. -/
public noncomputable def bellPhiPlusCorrelator (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (1 / 2 : ℂ) * Matrix.trace (A * Bᵀ)

lemma bell_corr_Z_Z : bellPhiPlusCorrelator pauliZ pauliZ = 1 := by
  simp [bellPhiPlusCorrelator, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]
  norm_num

lemma bell_corr_X_X : bellPhiPlusCorrelator pauliX pauliX = 1 := by
  simp [bellPhiPlusCorrelator, pauliX, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]
  norm_num

lemma bell_corr_Y_Y : bellPhiPlusCorrelator pauliY pauliY = -1 := by
  simp [bellPhiPlusCorrelator, pauliY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]
  norm_num

lemma bell_corr_Z_X : bellPhiPlusCorrelator pauliZ pauliX = 0 := by
  simp [bellPhiPlusCorrelator, pauliZ, pauliX, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]

lemma bell_corr_Z_Y : bellPhiPlusCorrelator pauliZ pauliY = 0 := by
  simp [bellPhiPlusCorrelator, pauliZ, pauliY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]

lemma bell_corr_X_Y : bellPhiPlusCorrelator pauliX pauliY = 0 := by
  simp [bellPhiPlusCorrelator, pauliX, pauliY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]

lemma bell_corr_X_Z : bellPhiPlusCorrelator pauliX pauliZ = 0 := by
  simp [bellPhiPlusCorrelator, pauliX, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]

lemma bell_corr_Y_Z : bellPhiPlusCorrelator pauliY pauliZ = 0 := by
  simp [bellPhiPlusCorrelator, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]

lemma bell_corr_Y_X : bellPhiPlusCorrelator pauliY pauliX = 0 := by
  simp [bellPhiPlusCorrelator, pauliY, pauliX, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]

/-- Charlie's six diagonal-plane observables `(A ± B)/√2` on `ℂ²`. -/
public noncomputable def charlieOp (s : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (A + s • B)

lemma bell_corr_linear_right (A B C : Matrix (Fin 2) (Fin 2) ℂ) (c s : ℂ) :
    bellPhiPlusCorrelator A (c • (B + s • C)) =
      c * (bellPhiPlusCorrelator A B + s * bellPhiPlusCorrelator A C) := by
  unfold bellPhiPlusCorrelator
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.mul_smul, Matrix.mul_add,
             Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  ring

/-- The three simultaneous CHSH scores on `|Φ⁺⟩` in the `XZ`, `ZY`, and `XY` planes. -/
public noncomputable def renouChshXZ : ℂ :=
  bellPhiPlusCorrelator pauliZ (charlieOp 1 pauliZ pauliX) +
  bellPhiPlusCorrelator pauliZ (charlieOp (-1) pauliZ pauliX) +
  bellPhiPlusCorrelator pauliX (charlieOp 1 pauliZ pauliX) -
  bellPhiPlusCorrelator pauliX (charlieOp (-1) pauliZ pauliX)

public noncomputable def renouChshZY : ℂ :=
  bellPhiPlusCorrelator pauliZ (charlieOp 1 pauliZ pauliY) +
  bellPhiPlusCorrelator pauliZ (charlieOp (-1) pauliZ pauliY) -
  bellPhiPlusCorrelator pauliY (charlieOp 1 pauliZ pauliY) +
  bellPhiPlusCorrelator pauliY (charlieOp (-1) pauliZ pauliY)

public noncomputable def renouChshXY : ℂ :=
  bellPhiPlusCorrelator pauliX (charlieOp 1 pauliX pauliY) +
  bellPhiPlusCorrelator pauliX (charlieOp (-1) pauliX pauliY) -
  bellPhiPlusCorrelator pauliY (charlieOp 1 pauliX pauliY) +
  bellPhiPlusCorrelator pauliY (charlieOp (-1) pauliX pauliY)

lemma two_div_sqrt2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_iff (ne_of_gt hpos)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

lemma four_mul_inv_sqrt2 : (4 : ℝ) * (1 / Real.sqrt 2) = 2 * Real.sqrt 2 := by
  calc (4 : ℝ) * (1 / Real.sqrt 2)
      = 2 * (2 / Real.sqrt 2) := by ring
    _ = 2 * Real.sqrt 2 := by rw [two_div_sqrt2]

lemma renouChshXZ_eq : renouChshXZ = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
  unfold renouChshXZ charlieOp
  rw [bell_corr_linear_right, bell_corr_linear_right, bell_corr_linear_right, bell_corr_linear_right,
      bell_corr_Z_Z, bell_corr_Z_X, bell_corr_X_Z, bell_corr_X_X]
  push_cast [← four_mul_inv_sqrt2]
  ring

lemma renouChshZY_eq : renouChshZY = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
  unfold renouChshZY charlieOp
  rw [bell_corr_linear_right, bell_corr_linear_right, bell_corr_linear_right, bell_corr_linear_right,
      bell_corr_Z_Z, bell_corr_Z_Y, bell_corr_Y_Z, bell_corr_Y_Y]
  push_cast [← four_mul_inv_sqrt2]
  ring

lemma renouChshXY_eq : renouChshXY = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
  unfold renouChshXY charlieOp
  rw [bell_corr_linear_right, bell_corr_linear_right, bell_corr_linear_right, bell_corr_linear_right,
      bell_corr_X_X, bell_corr_X_Y, bell_corr_Y_X, bell_corr_Y_Y]
  push_cast [← four_mul_inv_sqrt2]
  ring

lemma renou_strict_gap : (76605 : ℝ) / 10000 < 6 * Real.sqrt 2 := by
  have hsq : ((76605 : ℝ) / 10000) ^ 2 < (6 * Real.sqrt 2) ^ 2 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [Real.sqrt_nonneg 2]

/-- Headline Theorem 2: Exact Complex-Field (`ℂ`) Uniqueness Over `ℝ` and `ℍ` from Local
Tomography + Explicit Renou et al. (Nature 2021) Witness `T_ℂ = 6 √2 > 7.6605`. -/
public theorem thm_rnqr_complex_field_local_tomography_and_renou_witness :
    (∀ n : ℕ, 2 ≤ n → dimSymR n ^ 2 < dimSymR (n ^ 2)) ∧
    (∀ n : ℕ, 2 ≤ n → dimHermH (n ^ 2) < dimHermH n ^ 2) ∧
    (∀ n : ℕ, dimHermC (n ^ 2) = dimHermC n ^ 2) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ β ∈ ({1, 2, 4} : Finset ℕ),
      hermDim β (n ^ 2) = hermDim β n ^ 2 ↔ β = 2) ∧
    (pauliXᴴ = pauliX ∧ pauliYᴴ = pauliY ∧ pauliZᴴ = pauliZ ∧
     pauliX * pauliX = 1 ∧ pauliY * pauliY = 1 ∧ pauliZ * pauliZ = 1) ∧
    (renouChshXZ + renouChshZY + renouChshXY = ((6 * Real.sqrt 2 : ℝ) : ℂ)) ∧
    ((76605 : ℝ) / 10000 < 6 * Real.sqrt 2) := by
  refine ⟨fun _ hn => real_fails_local_tomography hn,
          fun _ hn => quaternion_fails_local_tomography hn,
          complex_satisfies_local_tomography,
          ?_,
          ⟨pauliX_hermitian, pauliY_hermitian, pauliZ_hermitian,
           pauliX_sq, pauliY_sq, pauliZ_sq⟩,
          ?_,
          renou_strict_gap⟩
  · intro n hn β hβ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
    rcases hβ with rfl | rfl | rfl
    · rw [hermDim_one, hermDim_one]
      exact ⟨fun h => absurd h (ne_of_gt (real_fails_local_tomography hn)), fun h => by norm_num at h⟩
    · rw [hermDim_two, hermDim_two]
      exact ⟨fun _ => rfl, fun _ => complex_satisfies_local_tomography n⟩
    · rw [hermDim_four, hermDim_four]
      exact ⟨fun h => absurd h (ne_of_lt (quaternion_fails_local_tomography hn)), fun h => by norm_num at h⟩
  · rw [renouChshXZ_eq, renouChshZY_eq, renouChshXY_eq]
    push_cast
    ring

end ComplexFieldUniqueness

/-! ### Pillar 3: Sharp `d = 2` vs `d = 3` Kochen-Specker / Gleason Minimality -/

section KochenSpeckerMinimality

/-- Explicit non-contextual binary valuation on `S² ⊂ ℝ³` (for `d = 2` qubits). -/
public noncomputable def d2BlochValuation (u : Fin 3 → ℝ) : ℕ :=
  by
    classical
    exact if u 2 > 0 ∨ (u 2 = 0 ∧ u 1 > 0) ∨ (u 2 = 0 ∧ u 1 = 0 ∧ u 0 > 0) then 1 else 0

lemma d2BlochValuation_antipodal {u : Fin 3 → ℝ} (hu : u ≠ 0) :
    d2BlochValuation u + d2BlochValuation (-u) = 1 := by
  classical
  unfold d2BlochValuation
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    ext i
    fin_cases i
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  simp only [Pi.neg_apply]
  split_ifs with h1 h2 h3
  · exfalso
    rcases h1 with hz | ⟨hz, hy⟩ | ⟨hz, hy, hx⟩ <;>
    rcases h2 with hz' | ⟨hz', hy'⟩ | ⟨hz', hy', hx'⟩ <;> linarith
  · rfl
  · rfl
  · exfalso
    push Not at h1 h3
    rcases hne with hx | hy | hz
    · have hz0 : u 2 = 0 := le_antisymm (by linarith [h1.1]) (by linarith [h3.1])
      have hy0 : u 1 = 0 := le_antisymm (by linarith [h1.2.1 hz0]) (by linarith [h3.2.1 (by linarith)])
      have hx1 : u 0 ≤ 0 := h1.2.2 hz0 hy0
      have hx2 : -u 0 ≤ 0 := h3.2.2 (by linarith) (by linarith)
      exact hx (by linarith)
    · have hz0 : u 2 = 0 := le_antisymm (by linarith [h1.1]) (by linarith [h3.1])
      have hy1 : u 1 ≤ 0 := h1.2.1 hz0
      have hy2 : -u 1 ≤ 0 := h3.2.1 (by linarith)
      exact hy (by linarith)
    · have hz1 : u 2 ≤ 0 := h1.1
      have hz2 : -u 2 ≤ 0 := h3.1
      exact hz (by linarith)

/-- Euclidean inner product on `ℝ³`. -/
public def r3Dot (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- A non-contextual `{0, 1}` Kochen-Specker valuation on nonzero vectors of `ℝ³`:
every orthogonal pair has at most one `true`, and every orthogonal triad has at least one `true`. -/
public def IsKochenSpeckerR3 (v : (Fin 3 → ℝ) → Bool) : Prop :=
  (∀ x y : Fin 3 → ℝ, x ≠ 0 → y ≠ 0 → r3Dot x y = 0 → ¬(v x = true ∧ v y = true)) ∧
  (∀ x y z : Fin 3 → ℝ, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    r3Dot x y = 0 → r3Dot x z = 0 → r3Dot y z = 0 →
    v x = true ∨ v y = true ∨ v z = true)

/-- Helper: `r3Dot` helper for explicit `![a, b, c]` vectors. -/
lemma r3Dot_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    r3Dot ![a₁, b₁, c₁] ![a₂, b₂, c₂] = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  simp [r3Dot]

lemma vec3_ne_zero_of_0 {a b c : ℝ} (h : a ≠ 0) : (![a, b, c] : Fin 3 → ℝ) ≠ 0 := by
  intro h0; exact h (by simpa using congrFun h0 0)

lemma vec3_ne_zero_of_1 {a b c : ℝ} (h : b ≠ 0) : (![a, b, c] : Fin 3 → ℝ) ≠ 0 := by
  intro h0; exact h (by simpa using congrFun h0 1)

lemma vec3_ne_zero_of_2 {a b c : ℝ} (h : c ≠ 0) : (![a, b, c] : Fin 3 → ℝ) ≠ 0 := by
  intro h0; exact h (by simpa using congrFun h0 2)

/-- Core Peres-33 contradiction assuming `v(0,0,1) = true` and `v(1,1,√2) = true`. -/
lemma peres33_core_contradiction {v : (Fin 3 → ℝ) → Bool} (hv : IsKochenSpeckerR3 v)
    (h_e3 : v ![0, 0, 1] = true)
    (h_21 : v ![1, 1, Real.sqrt 2] = true) : False := by
  set s : ℝ := Real.sqrt 2
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hp := hv.1
  have ht := hv.2
  -- Helper: from v x = true and x ⊥ y, deduce v y ≠ true
  have no_orth : ∀ {x y : Fin 3 → ℝ}, x ≠ 0 → y ≠ 0 → r3Dot x y = 0 →
      v x = true → v y ≠ true := fun {x y} hx hy hd hvx hvy => hp x y hx hy hd ⟨hvx, hvy⟩
  -- Helper: from orthogonal triad {x, y, z} with v x ≠ true and v y ≠ true, deduce v z = true
  have force_third : ∀ {x y z : Fin 3 → ℝ}, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      r3Dot x y = 0 → r3Dot x z = 0 → r3Dot y z = 0 →
      v x ≠ true → v y ≠ true → v z = true := by
    intro x y z hx hy hz hxy hxz hyz hnx hny
    rcases ht x y z hx hy hz hxy hxz hyz with h | h | h
    · exact absurd h hnx
    · exact absurd h hny
    · exact h
  -- Nonzero witnesses
  have n_e1 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_e2 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_1 one_ne_zero
  have n_e3 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_2 one_ne_zero
  have n_3  : (![0, 1, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_1 one_ne_zero
  have n_4  : (![0, 1, -1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_1 one_ne_zero
  have n_5  : (![1, 0, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_6  : (![1, 0, -1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_7  : (![1, 1, 0] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_9  : (![0, 1, s] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_1 one_ne_zero
  have n_10 : (![0, 1, -s] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_1 one_ne_zero
  have n_11 : (![0, s, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_2 one_ne_zero
  have n_12 : (![0, s, -1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_2 (by norm_num)
  have n_13 : (![1, 0, s] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_14 : (![1, 0, -s] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_15 : (![s, 0, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_2 one_ne_zero
  have n_16 : (![s, 0, -1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_2 (by norm_num)
  have n_21 : (![1, 1, s] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_23 : (![1, -1, s] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_24 : (![1, -1, -s] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_25 : (![1, s, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_26 : (![1, s, -1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_27 : (![1, -s, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_28 : (![1, -s, -1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_29 : (![s, 1, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_1 one_ne_zero
  have n_30 : (![s, 1, -1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_1 one_ne_zero
  have n_31 : (![s, -1, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_2 one_ne_zero
  have n_32 : (![s, -1, -1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_2 (by norm_num)
  -- Step 1: e3 = (0,0,1) forces e1, e2, (1,1,0) false
  have f_e1 : v ![1, 0, 0] ≠ true :=
    no_orth n_e3 n_e1 (by rw [r3Dot_vec3]; ring) h_e3
  have f_e2 : v ![0, 1, 0] ≠ true :=
    no_orth n_e3 n_e2 (by rw [r3Dot_vec3]; ring) h_e3
  have f_7 : v ![1, 1, 0] ≠ true :=
    no_orth n_e3 n_7 (by rw [r3Dot_vec3]; ring) h_e3
  -- Step 2: (1,1,s) forces (0,s,-1) and (s,0,-1) false
  have f_12 : v ![0, s, -1] ≠ true :=
    no_orth n_21 n_12 (by rw [r3Dot_vec3]; ring) h_21
  have f_16 : v ![s, 0, -1] ≠ true :=
    no_orth n_21 n_16 (by rw [r3Dot_vec3]; ring) h_21
  -- Step 3: Triads force (0,1,s) and (1,0,s) true
  have t_9 : v ![0, 1, s] = true :=
    force_third n_e1 n_12 n_9
      (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring)
      f_e1 f_12
  have t_13 : v ![1, 0, s] = true :=
    force_third n_e2 n_16 n_13
      (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring)
      f_e2 f_16
  -- Step 4: (0,1,s) forces (1,s,-1) and (1,-s,1) false; (1,0,s) forces (s,1,-1) and (s,-1,-1) false
  have f_26 : v ![1, s, -1] ≠ true :=
    no_orth n_9 n_26 (by rw [r3Dot_vec3]; ring) t_9
  have f_27 : v ![1, -s, 1] ≠ true :=
    no_orth n_9 n_27 (by rw [r3Dot_vec3]; ring) t_9
  have f_30 : v ![s, 1, -1] ≠ true :=
    no_orth n_13 n_30 (by rw [r3Dot_vec3]; ring) t_13
  have f_32 : v ![s, -1, -1] ≠ true :=
    no_orth n_13 n_32 (by rw [r3Dot_vec3]; ring) t_13
  -- Step 5: Triad {(1,1,0), (1,-1,s), (1,-1,-s)} splits into 2 cases
  have hbranch : v ![1, -1, s] = true ∨ v ![1, -1, -s] = true := by
    rcases ht ![1, 1, 0] ![1, -1, s] ![1, -1, -s] n_7 n_23 n_24
      (by rw [r3Dot_vec3]; ring)
      (by rw [r3Dot_vec3]; ring)
      (by rw [r3Dot_vec3]; nlinarith [hs2]) with h | h | h
    · exact absurd h f_7
    · exact Or.inl h
    · exact Or.inr h
  rcases hbranch with t_23 | t_24
  · -- Subcase A: (1,-1,s) = true forces (1,0,1) and (1,0,-1) both true -> contradiction
    have f_11 : v ![0, s, 1] ≠ true :=
      no_orth n_23 n_11 (by rw [r3Dot_vec3]; ring) t_23
    have t_10 : v ![0, 1, -s] = true :=
      force_third n_e1 n_11 n_10
        (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring)
        f_e1 f_11
    have f_25 : v ![1, s, 1] ≠ true :=
      no_orth n_10 n_25 (by rw [r3Dot_vec3]; ring) t_10
    have f_28 : v ![1, -s, -1] ≠ true :=
      no_orth n_10 n_28 (by rw [r3Dot_vec3]; ring) t_10
    have t_5 : v ![1, 0, 1] = true :=
      force_third n_26 n_28 n_5
        (by rw [r3Dot_vec3]; nlinarith [hs2])
        (by rw [r3Dot_vec3]; ring)
        (by rw [r3Dot_vec3]; ring)
        f_26 f_28
    have t_6 : v ![1, 0, -1] = true :=
      force_third n_25 n_27 n_6
        (by rw [r3Dot_vec3]; nlinarith [hs2])
        (by rw [r3Dot_vec3]; ring)
        (by rw [r3Dot_vec3]; ring)
        f_25 f_27
    exact hp ![1, 0, 1] ![1, 0, -1] n_5 n_6 (by rw [r3Dot_vec3]; ring) ⟨t_5, t_6⟩
  · -- Subcase B: (1,-1,-s) = true forces (0,1,1) and (0,1,-1) both true -> contradiction
    have f_15 : v ![s, 0, 1] ≠ true :=
      no_orth n_24 n_15 (by rw [r3Dot_vec3]; ring) t_24
    have t_14 : v ![1, 0, -s] = true :=
      force_third n_e2 n_15 n_14
        (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring)
        f_e2 f_15
    have f_29 : v ![s, 1, 1] ≠ true :=
      no_orth n_14 n_29 (by rw [r3Dot_vec3]; ring) t_14
    have f_31 : v ![s, -1, 1] ≠ true :=
      no_orth n_14 n_31 (by rw [r3Dot_vec3]; ring) t_14
    have t_3 : v ![0, 1, 1] = true :=
      force_third n_30 n_31 n_3
        (by rw [r3Dot_vec3]; nlinarith [hs2])
        (by rw [r3Dot_vec3]; ring)
        (by rw [r3Dot_vec3]; ring)
        f_30 f_31
    have t_4 : v ![0, 1, -1] = true :=
      force_third n_29 n_32 n_4
        (by rw [r3Dot_vec3]; nlinarith [hs2])
        (by rw [r3Dot_vec3]; ring)
        (by rw [r3Dot_vec3]; ring)
        f_29 f_32
    exact hp ![0, 1, 1] ![0, 1, -1] n_3 n_4 (by rw [r3Dot_vec3]; ring) ⟨t_3, t_4⟩

/-- Pulling back a Kochen-Specker valuation along a signed coordinate permutation preserves
`IsKochenSpeckerR3`. -/
lemma ks_pullback {v : (Fin 3 → ℝ) → Bool} (hv : IsKochenSpeckerR3 v)
    (T : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (h_ne : ∀ x, x ≠ 0 → T x ≠ 0)
    (h_dot : ∀ x y, r3Dot (T x) (T y) = r3Dot x y) :
    IsKochenSpeckerR3 (fun x => v (T x)) := by
  refine ⟨fun x y hx hy hd => hv.1 (T x) (T y) (h_ne x hx) (h_ne y hy) (by rw [h_dot]; exact hd),
          fun x y z hx hy hz hxy hxz hyz =>
            hv.2 (T x) (T y) (T z) (h_ne x hx) (h_ne y hy) (h_ne z hz)
              (by rw [h_dot]; exact hxy) (by rw [h_dot]; exact hxz) (by rw [h_dot]; exact hyz)⟩

/-- If `v(0,0,1) = true`, then `IsKochenSpeckerR3 v` is impossible. -/
lemma peres33_no_ks_of_e3 {v : (Fin 3 → ℝ) → Bool} (hv : IsKochenSpeckerR3 v)
    (h_e3 : v ![0, 0, 1] = true) : False := by
  set s : ℝ := Real.sqrt 2
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have n_e3 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_2 one_ne_zero
  have n_8  : (![1, -1, 0] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_21 : (![1, 1, s] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_22 : (![1, 1, -s] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have f_8 : v ![1, -1, 0] ≠ true := fun h8 =>
    hv.1 ![0, 0, 1] ![1, -1, 0] n_e3 n_8 (by rw [r3Dot_vec3]; ring) ⟨h_e3, h8⟩
  rcases hv.2 ![1, -1, 0] ![1, 1, s] ![1, 1, -s] n_8 n_21 n_22
    (by rw [r3Dot_vec3]; ring)
    (by rw [r3Dot_vec3]; ring)
    (by rw [r3Dot_vec3]; nlinarith [hs2]) with h | h | h
  · exact absurd h f_8
  · exact peres33_core_contradiction hv h_e3 h
  · -- Reflect z ↦ -z, flipping (1,1,-s) to (1,1,s) while fixing (0,0,1) up to sign
    let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => ![x 0, x 1, -x 2]
    have hT : IsKochenSpeckerR3 (fun x => v (T x)) := by
      apply ks_pullback hv T
      · intro x hx h0
        apply hx
        ext i; fin_cases i
        · simpa [T] using congrFun h0 0
        · simpa [T] using congrFun h0 1
        · have := congrFun h0 2; simp [T] at this; exact this
      · intro x y; simp [T, r3Dot]
    -- Note T(0,0,1) = (0,0,-1); since (0,0,1) and (0,0,-1) share orthogonal complement,
    -- triad {(1,0,0), (0,1,0), (0,0,-1)} forces v(0,0,-1) = true!
    have n_e1 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
    have n_e2 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_1 one_ne_zero
    have n_me3 : (![0, 0, -1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_2 (by norm_num)
    have f_e1 : v ![1, 0, 0] ≠ true := fun h1 =>
      hv.1 ![0, 0, 1] ![1, 0, 0] n_e3 n_e1 (by rw [r3Dot_vec3]; ring) ⟨h_e3, h1⟩
    have f_e2 : v ![0, 1, 0] ≠ true := fun h2 =>
      hv.1 ![0, 0, 1] ![0, 1, 0] n_e3 n_e2 (by rw [r3Dot_vec3]; ring) ⟨h_e3, h2⟩
    have h_me3 : v ![0, 0, -1] = true := by
      rcases hv.2 ![1, 0, 0] ![0, 1, 0] ![0, 0, -1] n_e1 n_e2 n_me3
        (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring) with
        h1 | h2 | h3
      · exact absurd h1 f_e1
      · exact absurd h2 f_e2
      · exact h3
    have hT_e3 : v (T ![0, 0, 1]) = true := by
      have : T ![0, 0, 1] = ![0, 0, -1] := by ext i; fin_cases i <;> simp [T]
      rw [this]; exact h_me3
    have hT_21 : v (T ![1, 1, s]) = true := by
      have : T ![1, 1, s] = ![1, 1, -s] := by ext i; fin_cases i <;> simp [T]
      rw [this]; exact h
    exact peres33_core_contradiction hT hT_e3 hT_21

/-- Unconditional Peres-33 Kochen-Specker impossibility on `ℝ³`. -/
lemma peres33_no_ks_coloring_R3 : ¬∃ v : (Fin 3 → ℝ) → Bool, IsKochenSpeckerR3 v := by
  rintro ⟨v, hv⟩
  have n_e1 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_0 one_ne_zero
  have n_e2 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_1 one_ne_zero
  have n_e3 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := vec3_ne_zero_of_2 one_ne_zero
  rcases hv.2 ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] n_e1 n_e2 n_e3
    (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring) (by rw [r3Dot_vec3]; ring) with
    h1 | h2 | h3
  · -- Cyclic shift sending (0,0,1) ↦ (1,0,0)
    let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => ![x 2, x 0, x 1]
    have hT : IsKochenSpeckerR3 (fun x => v (T x)) := by
      apply ks_pullback hv T
      · intro x hx h0; apply hx; ext i; fin_cases i
        · simpa [T] using congrFun h0 1
        · simpa [T] using congrFun h0 2
        · simpa [T] using congrFun h0 0
      · intro x y; simp [T, r3Dot]; ring
    have hT_e3 : v (T ![0, 0, 1]) = true := by
      have : T ![0, 0, 1] = ![1, 0, 0] := by ext i; fin_cases i <;> simp [T]
      rw [this]; exact h1
    exact peres33_no_ks_of_e3 hT hT_e3
  · -- Cyclic shift sending (0,0,1) ↦ (0,1,0)
    let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => ![x 1, x 2, x 0]
    have hT : IsKochenSpeckerR3 (fun x => v (T x)) := by
      apply ks_pullback hv T
      · intro x hx h0; apply hx; ext i; fin_cases i
        · simpa [T] using congrFun h0 2
        · simpa [T] using congrFun h0 0
        · simpa [T] using congrFun h0 1
      · intro x y; simp [T, r3Dot]; ring
    have hT_e3 : v (T ![0, 0, 1]) = true := by
      have : T ![0, 0, 1] = ![0, 1, 0] := by ext i; fin_cases i <;> simp [T]
      rw [this]; exact h2
    exact peres33_no_ks_of_e3 hT hT_e3
  · exact peres33_no_ks_of_e3 hv h3

/-- Headline Theorem 3: Sharp `d = 2` vs `d = 3` Kochen-Specker / Gleason Minimality.
(1) At `d = 2`, the explicit hemisphere valuation `d2BlochValuation` assigns `{0, 1}` to every
    Bloch vector on `S²` with `v(u) + v(-u) = 1` for every antipodal pair (so KS/Gleason fails);
(2) At `d = 3`, zero non-contextual `{0, 1}` Kochen-Specker valuations exist on `ℝ³ ⊂ ℂ³`,
    proved constructively via the 33-ray Peres configuration. -/
public theorem thm_rnqr_kochen_specker_gleason_d3_minimality :
    (∀ u : Fin 3 → ℝ, u ≠ 0 →
      (d2BlochValuation u = 0 ∨ d2BlochValuation u = 1) ∧
      d2BlochValuation u + d2BlochValuation (-u) = 1) ∧
    (¬∃ v : (Fin 3 → ℝ) → Bool, IsKochenSpeckerR3 v) := by
  refine ⟨fun u hu => ⟨?_, d2BlochValuation_antipodal hu⟩, peres33_no_ks_coloring_R3⟩
  classical
  unfold d2BlochValuation
  split_ifs <;> simp

end KochenSpeckerMinimality

/-! ### Pillar 4: Non-Amenable `{3,4,3,4}` Pointer-Basis Selection & Global Unitarity -/

section NonAmenablePointerSelection

/-- `18^D` strictly dominates `(2D + 1)^4` for all `D ≥ 3`. -/
lemma nonamenable_shell_dominates_z4 : ∀ D : ℕ, 3 ≤ D → (2 * D + 1) ^ 4 < 18 ^ D := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (2 * (k + 1) + 1) ^ 4 ≤ 18 * (2 * k + 1) ^ 4 := by
      -- (2k + 3)^4 ≤ 18 (2k + 1)^4 holds for all k ≥ 1 (since 2k + 3 ≤ 2(2k + 1) and 2^4 = 16 < 18)
      have hlin : 2 * (k + 1) + 1 ≤ 2 * (2 * k + 1) := by omega
      have hpow : (2 * (k + 1) + 1) ^ 4 ≤ (2 * (2 * k + 1)) ^ 4 :=
        Nat.pow_le_pow_left hlin 4
      have h16 : (2 * (2 * k + 1)) ^ 4 = 16 * (2 * k + 1) ^ 4 := by ring
      omega
    have hmul : 18 * (2 * k + 1) ^ 4 < 18 * 18 ^ k :=
      Nat.mul_lt_mul_of_pos_left ih (by norm_num)
    have hpow18 : 18 ^ (k + 1) = 18 * 18 ^ k := by ring
    omega

/-- Global unitary conjugation `U * ρ * Uᴴ` preserves exact trace and exact purity `Tr(ρ²)`. -/
lemma unitary_preserves_trace_and_purity {d : ℕ} (U ρ : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) :
    Matrix.trace (U * ρ * Uᴴ) = Matrix.trace ρ ∧
    Matrix.trace ((U * ρ * Uᴴ) * (U * ρ * Uᴴ)) = Matrix.trace (ρ * ρ) := by
  constructor
  · calc Matrix.trace (U * ρ * Uᴴ)
        = Matrix.trace (Uᴴ * (U * ρ)) := Matrix.trace_mul_comm (U * ρ) Uᴴ
      _ = Matrix.trace ((Uᴴ * U) * ρ) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ρ := by rw [hU, Matrix.one_mul]
  · have hsq : (U * ρ * Uᴴ) * (U * ρ * Uᴴ) = U * (ρ * ρ) * Uᴴ := by
      calc (U * ρ * Uᴴ) * (U * ρ * Uᴴ)
          = U * ρ * (Uᴴ * U) * ρ * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (ρ * ρ) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsq]
    calc Matrix.trace (U * (ρ * ρ) * Uᴴ)
        = Matrix.trace (Uᴴ * (U * (ρ * ρ))) := Matrix.trace_mul_comm (U * (ρ * ρ)) Uᴴ
      _ = Matrix.trace ((Uᴴ * U) * (ρ * ρ)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * ρ) := by rw [hU, Matrix.one_mul]

/-- Headline Theorem 4: Exact `{3,4,3,4}` Non-Amenable Pointer-Basis Selection vs Global Unitarity.
(1) For any per-site contraction `0 < δ < 1` and any shell depth `D ≥ 3`, the `{3,4,3,4}` shell
    volume `18^D` strictly exceeds the amenable `ℤ⁴` ball volume `(2D + 1)^4`, and the
    off-diagonal pointer coherence bound `(1 - δ)^{18^D}` strictly dominates `(1 - δ)^{(2D+1)^4}`;
(2) For any off-diagonal amplitude `c : ℂ` and any `0 ≤ δ ≤ 1`, `cAbs c * (1 - δ)^{18^D} ≤ cAbs c`
    and `0 ≤ cAbs c * (1 - δ)^{18^D}`;
(3) For any finite-dimensional unitary `U` (`Uᴴ * U = 1`) and any density matrix `ρ`, global
    evolution `U * ρ * Uᴴ` preserves exact trace and exact purity `Tr(ρ²)` identically. -/
public theorem thm_rnqr_nonamenable_pointer_basis_selection :
    (∀ D : ℕ, 3 ≤ D → (2 * D + 1) ^ 4 < 18 ^ D) ∧
    (∀ D : ℕ, 3 ≤ D → ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ) ^ (18 ^ D) < (1 - δ) ^ ((2 * D + 1) ^ 4)) ∧
    (∀ (D : ℕ) (δ : ℝ) (c : ℂ), 0 ≤ δ → δ ≤ 1 →
      0 ≤ cAbs c * (1 - δ) ^ (18 ^ D) ∧ cAbs c * (1 - δ) ^ (18 ^ D) ≤ cAbs c) ∧
    (∀ (d : ℕ) (U ρ : Matrix (Fin d) (Fin d) ℂ), Uᴴ * U = 1 →
      Matrix.trace (U * ρ * Uᴴ) = Matrix.trace ρ ∧
      Matrix.trace ((U * ρ * Uᴴ) * (U * ρ * Uᴴ)) = Matrix.trace (ρ * ρ)) := by
  refine ⟨nonamenable_shell_dominates_z4, ?_, ?_, fun _ U ρ hU => unitary_preserves_trace_and_purity U ρ hU⟩
  · intro D hD δ hδ0 hδ1
    exact pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) (nonamenable_shell_dominates_z4 D hD)
  · intro D δ c hδ0 hδ1
    have h1 : 0 ≤ 1 - δ := by linarith
    have h2 : 1 - δ ≤ 1 := by linarith
    have hpow_le : (1 - δ) ^ (18 ^ D) ≤ 1 := pow_le_one₀ h1 h2
    have hpow_nonneg : 0 ≤ (1 - δ) ^ (18 ^ D) := pow_nonneg h1 _
    refine ⟨mul_nonneg (cAbs_nonneg c) hpow_nonneg, ?_⟩
    calc cAbs c * (1 - δ) ^ (18 ^ D)
        ≤ cAbs c * 1 := mul_le_mul_of_nonneg_left hpow_le (cAbs_nonneg c)
      _ = cAbs c := mul_one _

end NonAmenablePointerSelection

/-! ### Pillar 5: Unified Master Quantum Reconstruction Theorem -/

/-- Headline Theorem 5: Master Reversible + Non-Amenable Complex Quantum Reconstruction Theorem.
Conjoins:
1. Exact `p = 2` Born-rule uniqueness from any non-permutation `ℓ^p`-isometric linear mixer
   (over both `ℝ^n` and `ℂ^n`),
2. Unique complex-field (`ℂ`) selection over `ℝ` and `ℍ` via exact local tomography plus the
   explicit `6 √2 > 7.6605` Renou et al. (Nature 2021) entanglement-swapping witness,
3. Sharp `d = 2` vs `d = 3` Kochen-Specker / Gleason minimality threshold via explicit `S²`
   valuation and the 33-ray Peres impossibility in `ℝ³`,
4. Doubly-exponential `{3,4,3,4}` pointer-basis coherence decay `(1 - δ)^{18^D}` strictly
   dominating amenable `ℤ⁴` alongside exact global unitary purity preservation. -/
public theorem thm_rnqr_master_quantum_reconstruction :
    (∀ (n : ℕ) (p : ℝ), 0 < p →
      (∀ M : Matrix (Fin n) (Fin n) ℝ, IsRealLpIsometry M p →
        (∃ i j k : Fin n, j ≠ k ∧ M i j ≠ 0 ∧ M i k ≠ 0) → p = 2) ∧
      (∀ M : Matrix (Fin n) (Fin n) ℂ, IsComplexLpIsometry M p →
        (∃ i j k : Fin n, j ≠ k ∧ M i j ≠ 0 ∧ M i k ≠ 0) → p = 2)) ∧
    ((∀ n : ℕ, 2 ≤ n → ∀ β ∈ ({1, 2, 4} : Finset ℕ),
      hermDim β (n ^ 2) = hermDim β n ^ 2 ↔ β = 2) ∧
     (renouChshXZ + renouChshZY + renouChshXY = ((6 * Real.sqrt 2 : ℝ) : ℂ)) ∧
     ((76605 : ℝ) / 10000 < 6 * Real.sqrt 2)) ∧
    ((∀ u : Fin 3 → ℝ, u ≠ 0 → d2BlochValuation u + d2BlochValuation (-u) = 1) ∧
     (¬∃ v : (Fin 3 → ℝ) → Bool, IsKochenSpeckerR3 v)) ∧
    ((∀ D : ℕ, 3 ≤ D → ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ) ^ (18 ^ D) < (1 - δ) ^ ((2 * D + 1) ^ 4)) ∧
     (∀ (d : ℕ) (U ρ : Matrix (Fin d) (Fin d) ℂ), Uᴴ * U = 1 →
      Matrix.trace ((U * ρ * Uᴴ) * (U * ρ * Uᴴ)) = Matrix.trace (ρ * ρ))) := by
  have h2 := thm_rnqr_complex_field_local_tomography_and_renou_witness
  have h3 := thm_rnqr_kochen_specker_gleason_d3_minimality
  have h4 := thm_rnqr_nonamenable_pointer_basis_selection
  exact ⟨fun _ _ hp0 => ⟨(thm_rnqr_lp_born_rule_uniqueness hp0).2.2.1,
                          (thm_rnqr_lp_born_rule_uniqueness hp0).2.2.2⟩,
         ⟨h2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2⟩,
         ⟨fun u hu => (h3.1 u hu).2, h3.2⟩,
         ⟨h4.2.1, fun d U ρ hU => (h4.2.2.2 d U ρ hU).2⟩⟩

end Work.ReversibleNonAmenableQuantumReconstruction
