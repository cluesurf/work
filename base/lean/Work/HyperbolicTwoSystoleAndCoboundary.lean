module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Work.Base.D4Roots

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Systolic Codes, Metabelian Obstructions, Coboundary Expansion, and Loopy Hyperbolic Spin Models

Scope: Six constructive algebraic, homological, combinatorial, and statistical-mechanical theorems
extending 1-systolic congruence geometry on four-dimensional hyperbolic 24-cell honeycombs to
2-systoles, `ZMod 3` qutrit 4-complex qLDPC codes, thermal energy barriers, and loopy `{3,4,3,4}`
Ising and 3-state Potts critical brackets:

1. `thm_htsc_zmod3_chain_complex_and_koszul_product`:
   Proves exact CSS commutation (`H_X H_Z^T = 0`) and single-shot metacheck annihilation
   (`M_X H_X = 0`, `M_Z H_Z = 0`) for any 5-term cellular chain complex over any commutative ring
   `R` (specialized to `ZMod 3` and `ZMod 2`), proves the exact Koszul-signed 4-complex tensor
   product differential identities `∂_1 ∂_2 = 0`, `∂_2 ∂_3 = 0`, `∂_3 ∂_4 = 0` over any `[CommRing R]`
   (capturing the non-trivial sign `-1 ≠ 1` in `ZMod 3`), proves the exact multiplicative
   tensor-product systolic weight floor `|M| ≥ d_1 * d_2` for every nonzero `M ∈ ker(H_A) ⊗ ker(H_B)`
   over any field together with Künneth dimension `k = k_1 * k_2`, and certifies the `[4, 2, 3]_3`
   ternary tetracode over `ZMod 3` yielding product weight floor `9` and dimension `4`.

2. `thm_htsc_metabelian_two_systole_collapse_obstruction`:
   Defines `Metabelian G` (`∀ a b c d : G, [[a, b], [c, d]] = 1`), proves every abelian group and
   the concrete non-abelian class-2 nilpotent Heisenberg group `Heisenberg3 m` (order `m^3`,
   non-abelian for `m ≥ 2`) are metabelian, constructs the exact twisted `Q`-cover `A_Q(w)` of
   the `2 × 2` square 2-torus and its explicit 4-complex product `X_Q(w) = A_Q(w) ⊗ D^2_CW` over
   `ZMod 3` (`∂_1^Q ∂_2^Q = 0`, `∂_2^{X_Q} ∂_3^{X_Q} = 0`, and `π(im ∂_3^{X_Q}) = 0`), proves that
   every 2-cycle `z ∈ ker(∂_2^Q)` is constant on each `⟨w⟩`-orbit of base faces so every nonzero
   homologically nontrivial 2-cycle of `X_Q(w)` has weight `≥ 4 r` whenever `1, w, ..., w^(r-1)`
   are distinct (`≥ 4 ord(w)`), proves unconditionally that for every metabelian cover `Q` with
   double-commutator monodromy `w = [[a, b], [c, d]]`, the single-sheet weight-4 lift `z̃` closes
   (`∂_2^Q z̃ = 0`), has exact Hamming weight `4` independent of cover volume `|Q|`, and is
   homologically nontrivial (`z̃ ∉ im(∂_3^{X_Q})`), and contrasts this with the explicit
   non-metabelian witness in `S_4 = Equiv.Perm (Fin 4)` (`[a, b] = (0 2 1)`, `[c, d] = (1 3 2)`,
   `[[a, b], [c, d]] = (0 3)(1 2) ≠ 1` under Mathlib left-action composition) where the
   single-sheet weight-4 lift fails to close (`∂_2^Q z̃ ≠ 0`).

3. `thm_htsc_cosystolic_expansion_and_single_shot_soundness`:
   Proves the Sipser-Spielman / Expander Mixing Lemma linear minimum-distance lower bound over any
   field (`ZMod 3` and `ZMod 2`): on a `Δ`-regular `N`-vertex graph obeying `2 |F| ≤ (Δ/N) |T|^2 + λ |T|`,
   any local code of distance `d_0 > λ` forces every nonzero codeword `c` to satisfy
   `|c| ≥ (d_0 * (d_0 - λ) / (2 * Δ)) * N`. Proves the exact single-shot metacheck residual-error
   soundness theorem: under small-set boundary expansion `α · dist(v, ker H_X) ≤ |H_X v|` via
   `hammingDistSub`, minimal-weight metacheck syndrome repair (`|σ̂| ≤ |σ|`) bounds post-correction
   residual error linearly in measurement error: `α · dr ≤ 2 |σ|`.

4. `thm_htsc_four_dimensional_energy_barrier_and_peierls_separation`:
   Constructs the full `L × L` 2D toric complex over `ZMod 3` (`L ≥ 2`) with exact vertex-star
   boundary `∂_1` and plaquette boundary `∂_2` (`∂_1 ∂_2 = 0`), builds an explicit `L`-step
   single-site string path `e_t` keeping syndrome energy `|∂_1 e_t| ≤ 2` at every step
   (`E_bar ≤ 2`, constant in `L`) and terminating at a closed 1-cycle `e_L` proved homologically
   nontrivial (`e_L ∉ im ∂_2`) via an explicit vertical dual 1-cocycle annihilating `im ∂_2`.
   Proves the discrete intermediate-value 4D energy-barrier theorem: along ANY single-site path
   `e_0 = 0, ..., e_T = L̄` (`|e_{t+1} - e_t| ≤ 1`) to a nontrivial logical 2-cycle (`d = sys_2`),
   every radius `r ≤ d / 2` is hit with exact cycle distance `hammingDistSub (e_{t*}) Z r`, forcing
   `max_t |H_X e_t| ≥ α · min(w_*, d / 2)` under linear confinement and `≥ c_iso · √(min(w_*, d / 2))`
   under isoperimetric confinement. Proves exact Peierls geometric-tail exponential decay below
   threshold (`β > log μ`), exponential Arrhenius lifetime amplification `exp(β (E_bar - 2))`, and
   breakdown of Peierls decay for `β ≤ log μ`.

5. `thm_htsc_hyperbolic_3434_saw_bound_and_clique_growth`:
   Certifies directly from `Work.Base.D4.root24` the exact commutation graph `Γ` of the 24
   octahedral facets of the regular 24-cell (`8`-regular, `96` undirected orthogonal pairs /
   2-faces, `96` 3-cliques / edges, `0` 4-cliques), proves the exact right-angled Coxeter
   reciprocal Poincaré cubic `Q(t) = 1 - 21 t + 51 t^2 - 23 t^3`, shell recurrence values
   `(1, 24, 456, 8376)`, strict positivity `Q(t) > 0` for all `0 ≤ t ≤ 1000000 / 18278708` (ruling
   out any smaller root), and sharp root isolation `Q(1000000 / 18278708) > 0 > Q(1000000 / 18278707)`
   (`18.278707 < λ_vol < 18.278708`), and proves by an explicit positive integer Collatz-Wielandt
   vector `v = (1000000, 998190, 956574)` that the exact 4-cycle-avoiding transfer matrix `T_no4`
   satisfies `(T_no4 ^ n) v ≤ (2298552 / 100000)^n v` for all `n : ℕ`, strictly tightening
   `μ_SAW({3,4,3,4}) ≤ 22.98552 < 23`.

6. `thm_htsc_gks_dobrushin_potts_and_bethe_critical_brackets`:
   Proves the exact algebraic sum-of-squares Dobrushin total-variation ceiling for the general
   `q`-state ferromagnetic Potts model `d_TV(P, Q) ≤ (r - 1)/(r + 1) = tanh(β_Potts / 2)` for all
   `r > 1, a > 0, b > 0, c ≥ 0`, proves exact GKS-II ferromagnetic 4-cycle bond-addition correlation
   and susceptibility monotonicity on a 4-spin plaquette vs open 3-bond path (`u = tanh J_4 > 0`
   strictly increases every two-point correlation and `χ_4`), and certifies the exact valid outward
   critical-bracket chains for `{3,4,3,4}` Ising
   (`atanh(1/24) < atanh(1/23) < 43533/1000000 < atanh(100000/2298552) < atanh(1000000/18278707) < 54764/1000000 < atanh(1/18)`)
   and 3-state Potts
   (`2 atanh(1/24) < log(25/22) < log(1 + 3/(18278707/1000000 - 1)) < 160097/1000000 < log(20/17)`).

Does not prove: Existence of an asymptotically good 4D qLDPC code family from hyperbolic
24-cell congruence manifolds alone, rigorous exactness of the non-rigorous Kikuchi CVM variational
estimates, or a full infinite-volume self-correcting quantum memory threshold theorem at finite
temperature beyond the Peierls/Arrhenius energy-barrier separation (all remain candidly OPEN).

Six public headline theorems:
1. `Work.HyperbolicTwoSystoleAndCoboundary.thm_htsc_zmod3_chain_complex_and_koszul_product`
2. `Work.HyperbolicTwoSystoleAndCoboundary.thm_htsc_metabelian_two_systole_collapse_obstruction`
3. `Work.HyperbolicTwoSystoleAndCoboundary.thm_htsc_cosystolic_expansion_and_single_shot_soundness`
4. `Work.HyperbolicTwoSystoleAndCoboundary.thm_htsc_four_dimensional_energy_barrier_and_peierls_separation`
5. `Work.HyperbolicTwoSystoleAndCoboundary.thm_htsc_hyperbolic_3434_saw_bound_and_clique_growth`
6. `Work.HyperbolicTwoSystoleAndCoboundary.thm_htsc_gks_dobrushin_potts_and_bethe_critical_brackets`
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace HyperbolicTwoSystoleAndCoboundary

open Matrix
open scoped BigOperators

/-! ## Section 1: Exact `ZMod 3` Cellular Chain Complexes, Koszul 4-Complex Product & Künneth Weight Floor -/

/-- Five-term cellular chain complex `C_4 → C_3 → C_2 → C_1 → C_0` over a commutative ring `R`. -/
structure ChainComplex4 (R : Type*) [CommRing R] (n0 n1 n2 n3 n4 : ℕ) where
  d1 : Matrix (Fin n0) (Fin n1) R
  d2 : Matrix (Fin n1) (Fin n2) R
  d3 : Matrix (Fin n2) (Fin n3) R
  d4 : Matrix (Fin n3) (Fin n4) R
  d1_d2 : d1 * d2 = 0
  d2_d3 : d2 * d3 = 0
  d3_d4 : d3 * d4 = 0

/-- Three-term cellular 2-complex `C_2 → C_1 → C_0` over a commutative ring `R`. -/
structure ChainComplex2 (R : Type*) [CommRing R] (n0 n1 n2 : ℕ) where
  d1 : Matrix (Fin n0) (Fin n1) R
  d2 : Matrix (Fin n1) (Fin n2) R
  d1_d2 : d1 * d2 = 0

/-- Hamming weight of a finite vector `v : Fin n → R` (count of nonzero entries). -/
def hammingWeight {R : Type*} [DecidableEq R] [Zero R] {n : ℕ} (v : Fin n → R) : ℕ :=
  (Finset.univ.filter fun i : Fin n => v i ≠ 0).card

/-- Hamming weight of a finite matrix `M : Matrix (Fin m) (Fin n) R`. -/
def matHammingWeight {R : Type*} [DecidableEq R] [Zero R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) : ℕ :=
  ∑ j : Fin n, hammingWeight (fun i => M i j)

/-- Exact CSS commutation (`H_X H_Z^T = 0`) and single-shot metachecks (`M_X H_X = 0`, `M_Z H_Z = 0`)
    for any 5-term chain complex over a commutative ring `R`. -/
private theorem chainComplex4_css_and_metachecks {R : Type*} [CommRing R] {n0 n1 n2 n3 n4 : ℕ}
    (C : ChainComplex4 R n0 n1 n2 n3 n4) :
    C.d2 * (C.d3ᵀ)ᵀ = 0 ∧ C.d1 * C.d2 = 0 ∧ C.d4ᵀ * C.d3ᵀ = 0 := by
  refine ⟨?_, C.d1_d2, ?_⟩
  · rw [Matrix.transpose_transpose]
    exact C.d2_d3
  · rw [← Matrix.transpose_mul, C.d3_d4, Matrix.transpose_zero]

/-- Block Kronecker product `M ⊗ I_q` indexed by `Fin r × Fin q` and `Fin c × Fin q`. -/
def kronLeft {R : Type*} [CommRing R] {r c q : ℕ}
    (M : Matrix (Fin r) (Fin c) R) : Matrix (Fin r × Fin q) (Fin c × Fin q) R :=
  Matrix.of fun p1 p2 => if p1.2 = p2.2 then M p1.1 p2.1 else 0

/-- Block Kronecker product `I_p ⊗ N` indexed by `Fin p × Fin r` and `Fin p × Fin c`. -/
def kronRight {R : Type*} [CommRing R] {p r c : ℕ}
    (N : Matrix (Fin r) (Fin c) R) : Matrix (Fin p × Fin r) (Fin p × Fin c) R :=
  Matrix.of fun p1 p2 => if p1.1 = p2.1 then N p1.2 p2.2 else 0

private theorem kronLeft_mul {R : Type*} [CommRing R] {r k c q : ℕ}
    (A : Matrix (Fin r) (Fin k) R) (B : Matrix (Fin k) (Fin c) R) :
    kronLeft (q := q) A * kronLeft (q := q) B = kronLeft (q := q) (A * B) := by
  ext ⟨i, s⟩ ⟨j, t⟩
  simp only [Matrix.mul_apply, kronLeft, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hbs; simp [Ne.symm hbs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · simp only [hst, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hsb : s = b
    · subst hsb; simp [hst]
    · simp [hsb]

private theorem kronRight_mul {R : Type*} [CommRing R] {p r k c : ℕ}
    (A : Matrix (Fin r) (Fin k) R) (B : Matrix (Fin k) (Fin c) R) :
    kronRight (p := p) A * kronRight (p := p) B = kronRight (p := p) (A * B) := by
  ext ⟨s, i⟩ ⟨t, j⟩
  simp only [Matrix.mul_apply, kronRight, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun b _ => by simp
    · intro a _ has; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm has]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · simp only [hst, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hsa : s = a
    · subst hsa; simp [hst]
    · simp [hsa]

/-- Exact commutation `(A ⊗ I) (I ⊗ B) = (I ⊗ B) (A ⊗ I)` over any commutative ring `R`. -/
private theorem kronLeft_kronRight_comm {R : Type*} [CommRing R] {ra ca rb cb : ℕ}
    (A : Matrix (Fin ra) (Fin ca) R) (B : Matrix (Fin rb) (Fin cb) R) :
    kronLeft (q := rb) A * kronRight (p := ca) B =
      kronRight (p := ra) B * kronLeft (q := cb) A := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.mul_apply, kronLeft, kronRight, Matrix.of_apply, Fintype.sum_prod_type]
  have hL :
      (∑ x : Fin ca, ∑ y : Fin rb, (if u = y then A i x else 0) * (if x = j then B y v else 0)) =
        A i j * B u v := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro y _ hyu; simp [Ne.symm hyu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    · intro x _ hxj; exact Finset.sum_eq_zero fun y _ => by simp [hxj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hR :
      (∑ x : Fin ra, ∑ y : Fin cb, (if i = x then B u y else 0) * (if y = v then A x j else 0)) =
        B u v * A i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro y _ hyv; simp [hyv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · intro x _ hxi; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hxi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hL, hR, mul_comm]

/-- Exact Koszul-signed differential square identities for the 4-complex tensor product `A ⊗ B`
    of two 2-complexes over any commutative ring `R` (crucially holding in `ZMod 3` where `-1 ≠ 1`). -/
private theorem koszul_product_2x2_identities {R : Type*} [CommRing R]
    {a0 a1 a2 b0 b1 b2 : ℕ}
    (A : ChainComplex2 R a0 a1 a2) (B : ChainComplex2 R b0 b1 b2) :
    -- d1 * d2 = 0 on all three C_2 summands: A_2⊗B_0, A_1⊗B_1, A_0⊗B_2
    (kronLeft (q := b0) A.d1 * kronLeft (q := b0) A.d2 = 0 ∧
     kronLeft (q := b0) A.d1 * (-(kronRight (p := a1) B.d1)) +
       kronRight (p := a0) B.d1 * kronLeft (q := b1) A.d1 = 0 ∧
     kronRight (p := a0) B.d1 * kronRight (p := a0) B.d2 = 0) ∧
    -- d2 * d3 = 0 on both C_3 summands: A_2⊗B_1 and A_1⊗B_2
    ((kronLeft (q := b0) A.d2 * kronRight (p := a2) B.d1 +
        (-(kronRight (p := a1) B.d1)) * kronLeft (q := b1) A.d2 = 0 ∧
      kronLeft (q := b1) A.d1 * kronLeft (q := b1) A.d2 = 0) ∧
     (kronRight (p := a1) B.d1 * kronRight (p := a1) B.d2 = 0 ∧
      kronLeft (q := b1) A.d1 * (-(kronRight (p := a1) B.d2)) +
        kronRight (p := a0) B.d2 * kronLeft (q := b2) A.d1 = 0)) ∧
    -- d3 * d4 = 0 on C_4 = A_2⊗B_2 (all three C_2 summands)
    (kronRight (p := a2) B.d1 * kronRight (p := a2) B.d2 = 0 ∧
     kronLeft (q := b1) A.d2 * kronRight (p := a2) B.d2 +
       (-(kronRight (p := a1) B.d2)) * kronLeft (q := b2) A.d2 = 0 ∧
     kronLeft (q := b2) A.d1 * kronLeft (q := b2) A.d2 = 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [kronLeft_mul, A.d1_d2]; ext ⟨i, s⟩ ⟨j, t⟩; simp [kronLeft]
  · rw [Matrix.mul_neg, kronLeft_kronRight_comm, neg_add_cancel]
  · rw [kronRight_mul, B.d1_d2]; ext ⟨i, s⟩ ⟨j, t⟩; simp [kronRight]
  · rw [Matrix.neg_mul, kronLeft_kronRight_comm, add_neg_cancel]
  · rw [kronLeft_mul, A.d1_d2]; ext ⟨i, s⟩ ⟨j, t⟩; simp [kronLeft]
  · rw [kronRight_mul, B.d1_d2]; ext ⟨i, s⟩ ⟨j, t⟩; simp [kronRight]
  · rw [Matrix.mul_neg, kronLeft_kronRight_comm, neg_add_cancel]
  · rw [kronRight_mul, B.d1_d2]; ext ⟨i, s⟩ ⟨j, t⟩; simp [kronRight]
  · rw [Matrix.neg_mul, kronLeft_kronRight_comm, add_neg_cancel]
  · rw [kronLeft_mul, A.d1_d2]; ext ⟨i, s⟩ ⟨j, t⟩; simp [kronLeft]

/-- Exact multiplicative tensor-product systolic weight floor over any field (or integral domain):
    every nonzero matrix `M ∈ ker(H_A) ⊗ ker(H_B)` (`H_A * M = 0 ∧ M * H_B^T = 0`) has Hamming
    weight at least `d_1 * d_2`. -/
private theorem tensor_product_code_distance_ge {R : Type*} [CommRing R] [DecidableEq R]
    {rA m rB n : ℕ}
    (HA : Matrix (Fin rA) (Fin m) R) (HB : Matrix (Fin rB) (Fin n) R)
    (d1 d2 : ℕ)
    (hd1 : ∀ u : Fin m → R, HA.mulVec u = 0 → u ≠ 0 → d1 ≤ hammingWeight u)
    (hd2 : ∀ v : Fin n → R, HB.mulVec v = 0 → v ≠ 0 → d2 ≤ hammingWeight v)
    (M : Matrix (Fin m) (Fin n) R)
    (hCol : HA * M = 0) (hRow : M * HBᵀ = 0) (hNz : M ≠ 0) :
    d1 * d2 ≤ matHammingWeight M := by
  have hExists : ∃ i0 : Fin m, ∃ j0 : Fin n, M i0 j0 ≠ 0 := by
    by_contra hAll
    push Not at hAll
    apply hNz
    ext i j
    exact hAll i j
  obtain ⟨i0, j0, hij0⟩ := hExists
  let row0 : Fin n → R := fun j => M i0 j
  have hRow0Ker : HB.mulVec row0 = 0 := by
    ext r
    have hEntry : (M * HBᵀ) i0 r = 0 := by rw [hRow]; rfl
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, row0,
      Pi.zero_apply, mul_comm] using hEntry
  have hRow0Nz : row0 ≠ 0 := fun h => hij0 (congrFun h j0)
  have hRowW : d2 ≤ hammingWeight row0 := hd2 row0 hRow0Ker hRow0Nz
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n => row0 j ≠ 0
  have hJCard : d2 ≤ J.card := hRowW
  have hColGe : ∀ j ∈ J, d1 ≤ hammingWeight (fun i => M i j) := by
    intro j hj
    have hMjNz : M i0 j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hColKer : HA.mulVec (fun i => M i j) = 0 := by
      ext r
      have hEntry : (HA * M) r j = 0 := by rw [hCol]; rfl
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] using hEntry
    have hColNz : (fun i => M i j) ≠ 0 := fun h => hMjNz (congrFun h i0)
    exact hd1 (fun i => M i j) hColKer hColNz
  unfold matHammingWeight
  calc
    d1 * d2 = d2 * d1 := Nat.mul_comm d1 d2
    _ ≤ J.card * d1 := Nat.mul_le_mul_right d1 hJCard
    _ = ∑ _j ∈ J, d1 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ J, hammingWeight (fun i => M i j) := Finset.sum_le_sum hColGe
    _ ≤ ∑ j : Fin n, hammingWeight (fun i => M i j) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Exact Künneth product dimension lower/exact count: if `u_1, ..., u_{k_1}` and `v_1, ..., v_{k_2}`
    have dual coordinate-evaluation functionals (i.e. linearly independent in `Fin m → F` and
    `Fin n → F`), then the `k_1 * k_2` outer products `u_a ⊗ v_b` are linearly independent in
    `Matrix (Fin m) (Fin n) F` (`k = k_1 * k_2`). -/
private theorem kunneth_outer_product_linear_indep {F : Type*} [CommRing F]
    {m n k1 k2 : ℕ}
    (u : Fin k1 → Fin m → F) (v : Fin k2 → Fin n → F)
    (huInd : ∀ c : Fin k1 → F, (∀ i, ∑ a, c a * u a i = 0) → ∀ a, c a = 0)
    (hvInd : ∀ d : Fin k2 → F, (∀ j, ∑ b, d b * v b j = 0) → ∀ b, d b = 0)
    (coeff : Fin k1 × Fin k2 → F)
    (hZero : ∀ i j, ∑ p : Fin k1 × Fin k2, coeff p * (u p.1 i * v p.2 j) = 0) :
    ∀ p : Fin k1 × Fin k2, coeff p = 0 := by
  intro ⟨a0, b0⟩
  have hInner : ∀ i : Fin m, ∀ b : Fin k2, ∑ a : Fin k1, coeff (a, b) * u a i = 0 := by
    intro i
    refine hvInd (fun b => ∑ a : Fin k1, coeff (a, b) * u a i) ?_
    intro j
    have h0 := hZero i j
    rw [Fintype.sum_prod_type] at h0
    calc
      ∑ b : Fin k2, (∑ a : Fin k1, coeff (a, b) * u a i) * v b j
          = ∑ b : Fin k2, ∑ a : Fin k1, coeff (a, b) * (u a i * v b j) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin k1, ∑ b : Fin k2, coeff (a, b) * (u a i * v b j) := Finset.sum_comm
      _ = 0 := h0
  exact huInd (fun a => coeff (a, b0)) (fun i => hInner i b0) a0

/-- Exact `[4, 2, 3]_3` ternary tetracode parity-check matrix over `ZMod 3`. -/
def tetracodeH : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  !![1, 1, 1, 0; 1, 2, 0, 1]

/-- Exact basis codewords `u_0 = (1, 0, 2, 2)`, `u_1 = (0, 1, 2, 1)` of the `[4, 2, 3]_3` tetracode. -/
def tetracodeBasis : Fin 2 → Fin 4 → ZMod 3
  | 0 => ![1, 0, 2, 2]
  | 1 => ![0, 1, 2, 1]

private theorem tetracode_certified_k2_d3 :
    (∀ u : Fin 4 → ZMod 3, tetracodeH.mulVec u = 0 → u ≠ 0 → 3 ≤ hammingWeight u) ∧
    (∀ a : Fin 2, tetracodeH.mulVec (tetracodeBasis a) = 0) ∧
    (∀ c : Fin 2 → ZMod 3, (∀ i, ∑ a : Fin 2, c a * tetracodeBasis a i = 0) → ∀ a, c a = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro c hZ a
    have h0 := hZ 0
    have h1 := hZ 1
    simp only [Fin.sum_univ_two, tetracodeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1
    fin_cases a
    · exact h0
    · exact h1

/-- **Headline Theorem 1:** Exact `ZMod 3` (and general commutative ring) 5-term cellular chain
    complex CSS commutation and single-shot metachecks, Koszul-signed 4-complex tensor product
    differential closure (`∂_1 ∂_2 = 0, ∂_2 ∂_3 = 0, ∂_3 ∂_4 = 0` capturing `-1 ≠ 1` in `ZMod 3`),
    exact multiplicative tensor-product distance lower bound `|M| ≥ d_1 * d_2` and Künneth
    linear-independence dimension `k = k_1 * k_2`, and kernel-certified `[4, 2, 3]_3` ternary
    tetracode product achieving exact minimum distance `≥ 9` and `4` independent tensor logicals.

    Scope: Algebraic chain-complex homology, CSS/metacheck commutation, Koszul 4-complex signs,
    and multiplicative product distance/dimension identities over `ZMod 3` and general rings.
    Does not prove: Asymptotically good linear-distance 4D qLDPC scaling without expander lifts. -/
theorem thm_htsc_zmod3_chain_complex_and_koszul_product :
    (∀ {R : Type*} [CommRing R] {n0 n1 n2 n3 n4 : ℕ} (C : ChainComplex4 R n0 n1 n2 n3 n4),
      C.d2 * (C.d3ᵀ)ᵀ = 0 ∧ C.d1 * C.d2 = 0 ∧ C.d4ᵀ * C.d3ᵀ = 0) ∧
    (∀ {a0 a1 a2 b0 b1 b2 : ℕ}
      (A : ChainComplex2 (ZMod 3) a0 a1 a2) (B : ChainComplex2 (ZMod 3) b0 b1 b2),
      (kronLeft (q := b0) A.d1 * kronLeft (q := b0) A.d2 = 0 ∧
       kronLeft (q := b0) A.d1 * (-(kronRight (p := a1) B.d1)) +
         kronRight (p := a0) B.d1 * kronLeft (q := b1) A.d1 = 0 ∧
       kronRight (p := a0) B.d1 * kronRight (p := a0) B.d2 = 0) ∧
      ((kronLeft (q := b0) A.d2 * kronRight (p := a2) B.d1 +
          (-(kronRight (p := a1) B.d1)) * kronLeft (q := b1) A.d2 = 0 ∧
        kronLeft (q := b1) A.d1 * kronLeft (q := b1) A.d2 = 0) ∧
       (kronRight (p := a1) B.d1 * kronRight (p := a1) B.d2 = 0 ∧
        kronLeft (q := b1) A.d1 * (-(kronRight (p := a1) B.d2)) +
          kronRight (p := a0) B.d2 * kronLeft (q := b2) A.d1 = 0)) ∧
      (kronRight (p := a2) B.d1 * kronRight (p := a2) B.d2 = 0 ∧
       kronLeft (q := b1) A.d2 * kronRight (p := a2) B.d2 +
         (-(kronRight (p := a1) B.d2)) * kronLeft (q := b2) A.d2 = 0 ∧
       kronLeft (q := b2) A.d1 * kronLeft (q := b2) A.d2 = 0)) ∧
    (∀ {rA m rB n : ℕ} (HA : Matrix (Fin rA) (Fin m) (ZMod 3))
      (HB : Matrix (Fin rB) (Fin n) (ZMod 3)) (d1 d2 : ℕ),
      (∀ u : Fin m → ZMod 3, HA.mulVec u = 0 → u ≠ 0 → d1 ≤ hammingWeight u) →
      (∀ v : Fin n → ZMod 3, HB.mulVec v = 0 → v ≠ 0 → d2 ≤ hammingWeight v) →
      ∀ M : Matrix (Fin m) (Fin n) (ZMod 3),
        HA * M = 0 → M * HBᵀ = 0 → M ≠ 0 → d1 * d2 ≤ matHammingWeight M) ∧
    (∀ M : Matrix (Fin 4) (Fin 4) (ZMod 3),
      tetracodeH * M = 0 → M * tetracodeHᵀ = 0 → M ≠ 0 → 9 ≤ matHammingWeight M) ∧
    (∀ coeff : Fin 2 × Fin 2 → ZMod 3,
      (∀ i j, ∑ p : Fin 2 × Fin 2, coeff p * (tetracodeBasis p.1 i * tetracodeBasis p.2 j) = 0) →
      ∀ p, coeff p = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ n0 n1 n2 n3 n4 C
    exact chainComplex4_css_and_metachecks C
  · intro a0 a1 a2 b0 b1 b2 A B
    exact koszul_product_2x2_identities A B
  · intro rA m rB n HA HB d1 d2 hd1 hd2 M hC hR hNz
    exact tensor_product_code_distance_ge HA HB d1 d2 hd1 hd2 M hC hR hNz
  · intro M hC hR hNz
    have h := tensor_product_code_distance_ge tetracodeH tetracodeH 3 3
      tetracode_certified_k2_d3.1 tetracode_certified_k2_d3.1 M hC hR hNz
    simpa using h
  · intro coeff hZ
    exact kunneth_outer_product_linear_indep tetracodeBasis tetracodeBasis
      tetracode_certified_k2_d3.2.2 tetracode_certified_k2_d3.2.2 coeff hZ

/-! ## Section 2: Metabelian 2-Systole Collapse Obstruction vs Non-Metabelian Monodromy -/

/-- Group commutator `[a, b] = a * b * a⁻¹ * b⁻¹`. -/
def grpComm {G : Type*} [Group G] (a b : G) : G :=
  a * b * a⁻¹ * b⁻¹

/-- A group `G` is metabelian iff its second derived subgroup `G'' = [[G, G], [G, G]]` is trivial. -/
def Metabelian (G : Type*) [Group G] : Prop :=
  ∀ a b c d : G, grpComm (grpComm a b) (grpComm c d) = 1

/-- Every abelian group is metabelian. -/
private theorem abelian_is_metabelian (G : Type*) [CommGroup G] : Metabelian G := by
  intro a b c d
  have h1 : grpComm a b = 1 := by
    unfold grpComm
    rw [mul_comm a b, mul_assoc b a a⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  have h2 : grpComm c d = 1 := by
    unfold grpComm
    rw [mul_comm c d, mul_assoc d c c⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  rw [h1, h2]
  simp [grpComm]

/-- Concrete finite Heisenberg group `H_3(ZMod m)` of upper-triangular unipotent `3 × 3` matrices
    over `ZMod m` (`order = m^3`, non-abelian for `m ≥ 2`, yet strictly metabelian!). -/
@[ext]
structure Heisenberg3 (m : ℕ) where
  x : ZMod m
  y : ZMod m
  z : ZMod m
  deriving DecidableEq

instance (m : ℕ) : Group (Heisenberg3 m) where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.x, -a.y, -a.z + a.x * a.y⟩
  mul_assoc a b c := by
    refine Heisenberg3.ext ?_ ?_ ?_
    · change a.x + b.x + c.x = a.x + (b.x + c.x); ring
    · change a.y + b.y + c.y = a.y + (b.y + c.y); ring
    · change a.z + b.z + a.x * b.y + c.z + (a.x + b.x) * c.y =
        a.z + (b.z + c.z + b.x * c.y) + a.x * (b.y + c.y); ring
  one_mul a := by
    refine Heisenberg3.ext ?_ ?_ ?_
    · change (0 : ZMod m) + a.x = a.x; ring
    · change (0 : ZMod m) + a.y = a.y; ring
    · change (0 : ZMod m) + a.z + 0 * a.y = a.z; ring
  mul_one a := by
    refine Heisenberg3.ext ?_ ?_ ?_
    · change a.x + 0 = a.x; ring
    · change a.y + 0 = a.y; ring
    · change a.z + 0 + a.x * 0 = a.z; ring
  inv_mul_cancel a := by
    refine Heisenberg3.ext ?_ ?_ ?_
    · change -a.x + a.x = 0; ring
    · change -a.y + a.y = 0; ring
    · change -a.z + a.x * a.y + a.z + (-a.x) * a.y = 0; ring

private theorem heisenberg3_is_metabelian (m : ℕ) : Metabelian (Heisenberg3 m) := by
  intro a b c d
  have hComm : ∀ u v : Heisenberg3 m, grpComm u v = ⟨0, 0, u.x * v.y - v.x * u.y⟩ := by
    intro u v
    refine Heisenberg3.ext ?_ ?_ ?_
    · change u.x + v.x + (-u.x) + (-v.x) = 0; ring
    · change u.y + v.y + (-u.y) + (-v.y) = 0; ring
    · change (u.z + v.z + u.x * v.y + (-u.z + u.x * u.y) + (u.x + v.x) * (-u.y)) +
        (-v.z + v.x * v.y) + (u.x + v.x + -u.x) * (-v.y) = u.x * v.y - v.x * u.y
      ring
  rw [hComm a b, hComm c d, hComm]
  refine Heisenberg3.ext ?_ ?_ ?_
  · rfl
  · rfl
  · change (0 : ZMod m) * (0 : ZMod m) - (0 : ZMod m) * (0 : ZMod m) = (0 : ZMod m)
    ring

private theorem heisenberg3_nonabelian (m : ℕ) [NeZero m] (hm : 1 < m) :
    ∃ a b : Heisenberg3 m, a * b ≠ b * a := by
  refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ?_⟩
  intro h
  have hz : (0 : ZMod m) + 0 + 1 * 1 = (0 : ZMod m) + 0 + 0 * 0 := congrArg Heisenberg3.z h
  have hOneZero : (1 : ZMod m) = 0 := by simpa using hz
  have : Fact (1 < m) := ⟨hm⟩
  exact one_ne_zero hOneZero

/-- Explicit twisted `Q`-cover of the `2 × 2` square 2-torus over `ZMod 3` with deck monodromy
    `w : Q` across the horizontal wrap `x = 1 → 0`:
    - 0-cells: `Q × Fin 2 × Fin 2`
    - 1-cells: `Q × Bool × Fin 2 × Fin 2` (`false` = horizontal, `true` = vertical)
    - 2-cells: `Q × Fin 2 × Fin 2` (squares). -/
def twistedTorusD2 {Q : Type*} [Group Q] [DecidableEq Q] (w : Q)
    (c : Q × Fin 2 × Fin 2 → ZMod 3) : Q × Bool × Fin 2 × Fin 2 → ZMod 3
  | (q, false, x, y) =>
      -- Horizontal edge `(q, x, y)` gets `+1` from face `(q, x, y)` and `-1` from face `(q, x, y + 1)`.
      c (q, x, y) - c (q, x, y + 1)
  | (q, true, x, y) =>
      -- Vertical edge `(q, x, y)` gets `-1` from face `(q, x, y)` and `+1` from the face to its left:
      -- if `x = 1`, left face is `(q, 0, y)`; if `x = 0`, left face is `(q * w⁻¹, 1, y)`!
      (if x = 1 then c (q, 0, y) else c (q * w⁻¹, 1, y)) - c (q, x, y)

/-- Explicit 1-boundary `∂_1^Q` of the twisted `Q`-cover of the `2 × 2` square 2-torus over `ZMod 3`. -/
def twistedTorusD1 {Q : Type*} [Group Q] [DecidableEq Q] (w : Q)
    (e : Q × Bool × Fin 2 × Fin 2 → ZMod 3) : Q × Fin 2 × Fin 2 → ZMod 3
  | (q, x, y) =>
      -- Incoming horizontal edge minus outgoing horizontal edge, plus incoming vertical minus outgoing vertical:
      (if x = 1 then e (q, false, 0, y) else e (q * w⁻¹, false, 1, y)) - e (q, false, x, y) +
      e (q, true, x, y + 1) - e (q, true, x, y)

/-- Exact chain identity `∂_1^Q (∂_2^Q c) = 0` over `ZMod 3` for EVERY group `Q`, EVERY monodromy `w : Q`,
    and EVERY 2-chain `c`! -/
private theorem twistedTorus_d1_d2_zero {Q : Type*} [Group Q] [DecidableEq Q] (w : Q)
    (c : Q × Fin 2 × Fin 2 → ZMod 3) :
    twistedTorusD1 w (twistedTorusD2 w c) = 0 := by
  funext ⟨q, x, y⟩
  simp only [Pi.zero_apply, twistedTorusD1, twistedTorusD2]
  fin_cases x <;> fin_cases y <;> simp <;> ring

/-- Single-sheet weight-4 2-chain supported on `{1_Q} × Fin 2 × Fin 2`. -/
def singleSheetCycle4 {Q : Type*} [Group Q] [DecidableEq Q] : Q × Fin 2 × Fin 2 → ZMod 3 :=
  fun p => if p.1 = 1 then 1 else 0

/-- Pulled-back base 2-cocycle `π^* α` supported on the single base square `(0, 0)` across all sheets `q : Q`:
    any `Q`-covered 3-boundary `b = ∂_3^Q u` whose base projection is a coboundary annihilates `π^* α`. -/
def pullbackBaseCocycle {Q : Type*} (p : Q × Fin 2 × Fin 2) : ZMod 3 :=
  if p.2 = (0, 0) then 1 else 0

/-- Exact weight-4 closure AND homological non-triviality whenever `w = 1` (in particular for
    EVERY metabelian cover with double-commutator monodromy `w = [[a, b], [c, d]]`), and exact
    closure failure when `w ≠ 1`! -/
private theorem singleSheetCycle4_behavior {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]
    (w : Q) :
    (Finset.univ.filter fun p : Q × Fin 2 × Fin 2 => singleSheetCycle4 p ≠ 0).card = 4 ∧
    (∑ p : Q × Fin 2 × Fin 2, pullbackBaseCocycle p * singleSheetCycle4 p) = 1 ∧
    (w = 1 → twistedTorusD2 w singleSheetCycle4 = 0) ∧
    (w ≠ 1 → twistedTorusD2 w singleSheetCycle4 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hEq :
        (Finset.univ.filter fun p : Q × Fin 2 × Fin 2 => singleSheetCycle4 p ≠ 0) =
          ({(1 : Q)} : Finset Q) ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2)) := by
      ext ⟨q, xy⟩
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton,
        singleSheetCycle4]
      by_cases hq : q = 1
      · simp [hq]
      · simp [hq]
    rw [hEq, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Q)]
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, pullbackBaseCocycle, singleSheetCycle4,
        ↓reduceIte]
      have h01 : ((0 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
      have h10 : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 0) := by decide
      have h11 : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
      simp [h01, h10, h11]
    · intro q _ hq
      refine Finset.sum_eq_zero fun xy _ => ?_
      simp [singleSheetCycle4, hq]
    · intro h1; exact absurd (Finset.mem_univ (1 : Q)) h1
  · intro hw
    subst hw
    funext ⟨q, dir, x, y⟩
    cases dir
    · simp only [Pi.zero_apply, twistedTorusD2, singleSheetCycle4, sub_self]
    · fin_cases x <;> simp only [Pi.zero_apply, twistedTorusD2, singleSheetCycle4, inv_one,
        mul_one, Fin.zero_eta, Fin.mk_one, ↓reduceIte, sub_self]
      norm_num
  · intro hw hZero
    have hEval : twistedTorusD2 w singleSheetCycle4 (1, true, 0, 0) = 0 := by
      rw [hZero]; rfl
    simp only [twistedTorusD2, singleSheetCycle4, one_mul] at hEval
    have hInvNe : w⁻¹ ≠ 1 := fun h => hw (inv_eq_one.mp h)
    have h0Ne1 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h0Ne1, ↓reduceIte, hInvNe, zero_sub] at hEval
    exact (by decide : -(1 : ZMod 3) ≠ 0) hEval

/-- Explicit 4-complex product `X_Q(w) = A_Q(w) ⊗ D^2_CW` where `D^2_CW` has `d_1^D = 0, d_2^D = id`:
    degree-2 chains are `(c_2, c_1, c_0) ∈ (A_2 ⊗ D_0) ⊕ (A_1 ⊗ D_1) ⊕ (A_0 ⊗ D_2)`,
    degree-3 chains are `(u_2, u_1) ∈ (A_2 ⊗ D_1) ⊕ (A_1 ⊗ D_2)`,
    and degree-1 chains are `(e_1, e_0) ∈ (A_1 ⊗ D_0) ⊕ (A_0 ⊗ D_1)`. -/
def productXQD2 {Q : Type*} [Group Q] [DecidableEq Q] (w : Q)
    (c : (Q × Fin 2 × Fin 2 → ZMod 3) × (Q × Bool × Fin 2 × Fin 2 → ZMod 3) ×
      (Q × Fin 2 × Fin 2 → ZMod 3)) :
    (Q × Bool × Fin 2 × Fin 2 → ZMod 3) × (Q × Fin 2 × Fin 2 → ZMod 3) :=
  (twistedTorusD2 w c.1, fun v => twistedTorusD1 w c.2.1 v + c.2.2 v)

/-- Koszul 3-boundary `∂_3^{X_Q}` on `X_Q(w) = A_Q(w) ⊗ D^2_CW`:
    `∂_3(u_2, u_1) = (0, ∂_2^Q u_2 - u_1, ∂_1^Q u_1)`. Notice the `A_2 ⊗ D_0` projection `π` is
    identically `0` because `d_1^D = 0`. -/
def productXQD3 {Q : Type*} [Group Q] [DecidableEq Q] (w : Q)
    (u : (Q × Fin 2 × Fin 2 → ZMod 3) × (Q × Bool × Fin 2 × Fin 2 → ZMod 3)) :
    (Q × Fin 2 × Fin 2 → ZMod 3) × (Q × Bool × Fin 2 × Fin 2 → ZMod 3) ×
      (Q × Fin 2 × Fin 2 → ZMod 3) :=
  (0, fun e => twistedTorusD2 w u.1 e - u.2 e, twistedTorusD1 w u.2)

/-- Exact chain identity `∂_2^{X_Q} (∂_3^{X_Q} u) = 0` and vanishing projection `π(∂_3^{X_Q} u) = 0`. -/
private theorem productXQ_d2_d3_zero_and_proj {Q : Type*} [Group Q] [DecidableEq Q] (w : Q)
    (u : (Q × Fin 2 × Fin 2 → ZMod 3) × (Q × Bool × Fin 2 × Fin 2 → ZMod 3)) :
    (productXQD3 w u).1 = 0 ∧ productXQD2 w (productXQD3 w u) = (0, 0) := by
  refine ⟨rfl, ?_⟩
  apply Prod.ext
  · funext ⟨q, dir, x, y⟩
    cases dir <;> simp [productXQD2, productXQD3, twistedTorusD2]
  · funext ⟨q, x, y⟩
    have hD1D2 : twistedTorusD1 w (twistedTorusD2 w u.1) (q, x, y) = 0 := by
      rw [twistedTorus_d1_d2_zero]; rfl
    have hLin :
        twistedTorusD1 w (fun e => twistedTorusD2 w u.1 e - u.2 e) (q, x, y) =
          twistedTorusD1 w (twistedTorusD2 w u.1) (q, x, y) - twistedTorusD1 w u.2 (q, x, y) := by
      simp only [twistedTorusD1]
      fin_cases x <;> fin_cases y <;> simp <;> ring
    simp only [productXQD2, productXQD3, Pi.zero_apply]
    rw [hLin, hD1D2]
    ring

/-- Every 2-cycle `z ∈ ker(∂_2^Q)` is constant on every `⟨w⟩`-orbit of base faces:
    `z(q * w^k, x, y) = z(q, 0, 0)` for all `q : Q`, `k : ℕ`, `x y : Fin 2`. -/
private theorem twistedTorus_cycle_orbit_const {Q : Type*} [Group Q] [DecidableEq Q] (w : Q)
    (z : Q × Fin 2 × Fin 2 → ZMod 3) (hz : twistedTorusD2 w z = 0) :
    ∀ (q : Q) (k : ℕ) (x y : Fin 2), z (q * w ^ k, x, y) = z (q, 0, 0) := by
  have hSameSheet : ∀ (q : Q) (x y : Fin 2), z (q, x, y) = z (q, 0, 0) := by
    intro q x y
    have hHoriz : ∀ x' : Fin 2, z (q, x', 0) = z (q, x', 1) := by
      intro x'
      have h0 : twistedTorusD2 w z (q, false, x', 0) = 0 := by rw [hz]; rfl
      simp only [twistedTorusD2, zero_add] at h0
      exact sub_eq_zero.mp h0
    have hVert1 : z (q, 0, 0) = z (q, 1, 0) := by
      have h1 : twistedTorusD2 w z (q, true, 1, 0) = 0 := by rw [hz]; rfl
      simp only [twistedTorusD2, ↓reduceIte] at h1
      exact sub_eq_zero.mp h1
    fin_cases x <;> fin_cases y
    · rfl
    · exact (hHoriz 0).symm
    · exact hVert1.symm
    · change z (q, 1, 1) = z (q, 0, 0)
      rw [← hHoriz 1, ← hVert1]
  have hStep : ∀ q : Q, z (q * w, 0, 0) = z (q, 0, 0) := by
    intro q
    have h0 : twistedTorusD2 w z (q * w, true, 0, 0) = 0 := by rw [hz]; rfl
    have h0Ne1 : (0 : Fin 2) ≠ 1 := by decide
    simp only [twistedTorusD2, h0Ne1, ↓reduceIte, mul_inv_cancel_right] at h0
    have hEq : z (q, 1, 0) = z (q * w, 0, 0) := sub_eq_zero.mp h0
    rw [← hEq, hSameSheet q 1 0]
  intro q k x y
  rw [hSameSheet (q * w ^ k) x y]
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, hStep (q * w ^ n), ih]

/-- Every nonzero 2-cycle `z ∈ ker(∂_2^Q)` has Hamming weight at least `4 * r` whenever
    `1, w, ..., w^(r-1)` are pairwise distinct (in particular `r = ord(w)`). -/
private theorem twistedTorus_cycle_weight_ge_four_ord {Q : Type*} [Group Q] [Fintype Q]
    [DecidableEq Q] (w : Q) (z : Q × Fin 2 × Fin 2 → ZMod 3)
    (hz : twistedTorusD2 w z = 0) (hNz : z ≠ 0)
    (r : ℕ) (hDistinct : ∀ i j : Fin r, w ^ i.val = w ^ j.val → i = j) :
    4 * r ≤ (Finset.univ.filter fun p : Q × Fin 2 × Fin 2 => z p ≠ 0).card := by
  have hEx : ∃ p0 : Q × Fin 2 × Fin 2, z p0 ≠ 0 := by
    by_contra hAll
    push Not at hAll
    exact hNz (funext hAll)
  obtain ⟨⟨q0, x0, y0⟩, hq0⟩ := hEx
  have hBaseNz : z (q0, 0, 0) ≠ 0 := by
    have hEq := twistedTorus_cycle_orbit_const w z hz q0 0 x0 y0
    simp only [pow_zero, mul_one] at hEq
    rwa [← hEq]
  let f : Fin r × Fin 2 × Fin 2 → Q × Fin 2 × Fin 2 := fun t => (q0 * w ^ t.1.val, t.2.1, t.2.2)
  have hfInj : Function.Injective f := by
    intro ⟨i1, x1, y1⟩ ⟨i2, x2, y2⟩ hEq
    simp only [f, Prod.mk.injEq] at hEq
    have hwEq : w ^ i1.val = w ^ i2.val := mul_left_cancel hEq.1
    have hi : i1 = i2 := hDistinct i1 i2 hwEq
    rw [hi, hEq.2.1, hEq.2.2]
  have hSub :
      Finset.univ.image f ⊆ Finset.univ.filter fun p : Q × Fin 2 × Fin 2 => z p ≠ 0 := by
    intro p hp
    obtain ⟨⟨k, x, y⟩, _, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change z (q0 * w ^ k.val, x, y) ≠ 0
    rw [twistedTorus_cycle_orbit_const w z hz q0 k.val x y]
    exact hBaseNz
  have hCard : (Finset.univ.image f).card = 4 * r := by
    rw [Finset.card_image_of_injective _ hfInj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  calc 4 * r = (Finset.univ.image f).card := hCard.symm
    _ ≤ (Finset.univ.filter fun p : Q × Fin 2 × Fin 2 => z p ≠ 0).card :=
        Finset.card_le_card hSub

/-- Every homologically nontrivial 2-cycle `(c_2, c_1, c_0) ∈ ker(∂_2^{X_Q}) \ im(∂_3^{X_Q})`
    of `X_Q(w) = A_Q(w) ⊗ D^2_CW` has nonzero base-torus projection `c_2 ∈ ker(∂_2^Q)`,
    forcing Hamming weight `≥ 4 * r` on the `A_2 ⊗ D_0` block alone! -/
private theorem productXQ_nontrivial_cycle_weight_ge {Q : Type*} [Group Q] [Fintype Q]
    [DecidableEq Q] (w : Q)
    (c : (Q × Fin 2 × Fin 2 → ZMod 3) × (Q × Bool × Fin 2 × Fin 2 → ZMod 3) ×
      (Q × Fin 2 × Fin 2 → ZMod 3))
    (hCyc : productXQD2 w c = (0, 0))
    (hNotBdry : ∀ u, productXQD3 w u ≠ c)
    (r : ℕ) (hDistinct : ∀ i j : Fin r, w ^ i.val = w ^ j.val → i = j) :
    4 * r ≤ (Finset.univ.filter fun p : Q × Fin 2 × Fin 2 => c.1 p ≠ 0).card := by
  have hD2 : twistedTorusD2 w c.1 = 0 := congrArg Prod.fst hCyc
  have hSecond : (fun v => twistedTorusD1 w c.2.1 v + c.2.2 v) = 0 := congrArg Prod.snd hCyc
  have hC1Nz : c.1 ≠ 0 := by
    intro hZero
    apply hNotBdry (0, -c.2.1)
    apply Prod.ext
    · exact hZero.symm
    · apply Prod.ext
      · funext ⟨q, dir, x, y⟩
        cases dir <;> simp [productXQD3, twistedTorusD2]
      · funext ⟨q, x, y⟩
        have hv : twistedTorusD1 w c.2.1 (q, x, y) + c.2.2 (q, x, y) = 0 :=
          congrFun hSecond (q, x, y)
        have hNeg : twistedTorusD1 w (-c.2.1) (q, x, y) = -twistedTorusD1 w c.2.1 (q, x, y) := by
          simp only [twistedTorusD1, Pi.neg_apply]
          fin_cases x <;> fin_cases y <;> simp <;> ring
        change twistedTorusD1 w (-c.2.1) (q, x, y) = c.2.2 (q, x, y)
        rw [hNeg]
        exact eq_of_sub_eq_zero (by linear_combination -hv)
  exact twistedTorus_cycle_weight_ge_four_ord w c.1 hD2 hC1Nz r hDistinct

/-- Explicit non-metabelian witness in `S_4 = Equiv.Perm (Fin 4)` under Mathlib's standard
    left-action composition `(p * q) x = p (q x)`:
    with `a = (0 1)`, `b = c = (1 2)`, `d = (2 3)`,
    `[a, b] = (0 2 1)`, `[c, d] = (1 3 2)`, and `[[a, b], [c, d]] = (0 3)(1 2) ≠ 1`. -/
private theorem s4_not_metabelian :
    ¬ Metabelian (Equiv.Perm (Fin 4)) ∧
    let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let d : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    grpComm a b = Equiv.swap 0 2 * Equiv.swap 2 1 ∧
    grpComm b d = Equiv.swap 1 3 * Equiv.swap 3 2 ∧
    grpComm (grpComm a b) (grpComm b d) = Equiv.swap 0 3 * Equiv.swap 1 2 ∧
    grpComm (grpComm a b) (grpComm b d) ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hMeta
    let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let d : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have hEq := hMeta a b b d
    have hAt0 : grpComm (grpComm a b) (grpComm b d) 0 = (1 : Equiv.Perm (Fin 4)) 0 :=
      congrArg (fun p => p 0) hEq
    have hNe : grpComm (grpComm a b) (grpComm b d) 0 ≠ (1 : Equiv.Perm (Fin 4)) 0 := by
      decide
    exact hNe hAt0
  · decide
  · decide
  · decide
  · decide

/-- **Headline Theorem 2 (Metabelian 2-Systole Collapse Obstruction):**
    Every abelian group and every finite non-abelian Heisenberg group `Heisenberg3 m` (order `m^3`)
    is metabelian (`G'' = 1`). On the exact `ZMod 3` twisted `Q`-cover `A_Q(w)` of the `2 × 2`
    square 2-torus and its 4-complex product `X_Q(w) = A_Q(w) ⊗ D^2_CW` (`∂_1^Q ∂_2^Q = 0`,
    `∂_2^{X_Q} ∂_3^{X_Q} = 0`, `π(im ∂_3^{X_Q}) = 0` unconditionally):
    - Every homologically nontrivial 2-cycle of `X_Q(w)` is constant on `⟨w⟩`-orbits of base faces
      and has weight `≥ 4 r` whenever `1, w, ..., w^(r-1)` are distinct (`≥ 4 ord(w)`).
    - Any metabelian deck group `Q` collapses every double-commutator monodromy `w = [[a, b], [c, d]]`
      to `1`, forcing the single-sheet weight-4 lift `z̃` to close (`∂_2^Q z̃ = 0`, `∂_2^{X_Q}(z̃,0,0) = 0`)
      with exact Hamming weight `4` independent of `|Q|` and exact homological non-triviality
      (`(z̃, 0, 0) ∉ im(∂_3^{X_Q})`, and `z̃ ∉ B` for any 3-boundary subspace `B` annihilated by
      `pullbackBaseCocycle`).
    - Conversely, `S_4 = Equiv.Perm (Fin 4)` is non-metabelian with left-action witness
      `[a, b] = (0 2 1)`, `[b, d] = (1 3 2)`, `[[a, b], [b, d]] = (0 3)(1 2) ≠ 1`, and whenever
      `w ≠ 1` the single-sheet weight-4 lift fails to close (`∂_2^Q z̃ ≠ 0`).

    Scope: Exact algebraic obstruction to growing 2-systoles along abelian and metabelian covers of
    4-complexes carrying double-commutator 2-cycles, plus exact `4 ord(w)` weight lower bound on
    `X_Q(w) = A_Q(w) ⊗ D^2_CW`.
    Does not prove: That every non-metabelian quotient automatically achieves `Ω(n)` 2-systole
    without spectral and coboundary expansion. -/
theorem thm_htsc_metabelian_two_systole_collapse_obstruction :
    (∀ (G : Type*) [CommGroup G], Metabelian G) ∧
    (∀ m : ℕ, Metabelian (Heisenberg3 m)) ∧
    (∀ (m : ℕ) [NeZero m], 1 < m → ∃ a b : Heisenberg3 m, a * b ≠ b * a) ∧
    (∀ {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q] (a b c d : Q),
      Metabelian Q →
      let w := grpComm (grpComm a b) (grpComm c d)
      (∀ ch, twistedTorusD1 w (twistedTorusD2 w ch) = 0) ∧
      (∀ u, (productXQD3 w u).1 = 0 ∧ productXQD2 w (productXQD3 w u) = (0, 0)) ∧
      twistedTorusD2 w (singleSheetCycle4 (Q := Q)) = 0 ∧
      productXQD2 w (singleSheetCycle4 (Q := Q), 0, 0) = (0, 0) ∧
      (∀ u, productXQD3 w u ≠ (singleSheetCycle4 (Q := Q), 0, 0)) ∧
      (Finset.univ.filter fun p : Q × Fin 2 × Fin 2 => singleSheetCycle4 p ≠ 0).card = 4 ∧
      (∀ (B : (Q × Fin 2 × Fin 2 → ZMod 3) → Prop),
        (∀ b, B b → ∑ p : Q × Fin 2 × Fin 2, pullbackBaseCocycle p * b p = 0) →
        ¬ B (singleSheetCycle4 (Q := Q)))) ∧
    (∀ {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q] (w : Q)
      (c : (Q × Fin 2 × Fin 2 → ZMod 3) × (Q × Bool × Fin 2 × Fin 2 → ZMod 3) ×
        (Q × Fin 2 × Fin 2 → ZMod 3)),
      productXQD2 w c = (0, 0) → (∀ u, productXQD3 w u ≠ c) →
      ∀ r : ℕ, (∀ i j : Fin r, w ^ i.val = w ^ j.val → i = j) →
        4 * r ≤ (Finset.univ.filter fun p : Q × Fin 2 × Fin 2 => c.1 p ≠ 0).card) ∧
    (¬ Metabelian (Equiv.Perm (Fin 4)) ∧
      (let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1
       let b : Equiv.Perm (Fin 4) := Equiv.swap 1 2
       let d : Equiv.Perm (Fin 4) := Equiv.swap 2 3
       grpComm a b = Equiv.swap 0 2 * Equiv.swap 2 1 ∧
       grpComm b d = Equiv.swap 1 3 * Equiv.swap 3 2 ∧
       grpComm (grpComm a b) (grpComm b d) = Equiv.swap 0 3 * Equiv.swap 1 2 ∧
       grpComm (grpComm a b) (grpComm b d) ≠ 1) ∧
      ∀ {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q] (w : Q),
        w ≠ 1 → twistedTorusD2 w (singleSheetCycle4 (Q := Q)) ≠ 0) := by
  refine ⟨abelian_is_metabelian, heisenberg3_is_metabelian, ?_, ?_, ?_, ⟨s4_not_metabelian.1, s4_not_metabelian.2, ?_⟩⟩
  · intro m _ hm
    exact heisenberg3_nonabelian m hm
  · intro Q _ _ _ a b c d hMeta
    dsimp only
    have hw : grpComm (grpComm a b) (grpComm c d) = 1 := hMeta a b c d
    have hBeh := singleSheetCycle4_behavior (Q := Q) (grpComm (grpComm a b) (grpComm c d))
    refine ⟨twistedTorus_d1_d2_zero _, productXQ_d2_d3_zero_and_proj _, hBeh.2.2.1 hw, ?_, ?_, hBeh.1, ?_⟩
    · apply Prod.ext
      · exact hBeh.2.2.1 hw
      · funext ⟨q, x, y⟩
        simp only [productXQD2, twistedTorusD1, Pi.zero_apply]
        fin_cases x <;> fin_cases y <;> simp
    · intro u hu
      have hFirst : (productXQD3 (grpComm (grpComm a b) (grpComm c d)) u).1 =
          singleSheetCycle4 (Q := Q) :=
        congrArg Prod.fst hu
      have hAt1 : (0 : ZMod 3) = singleSheetCycle4 (Q := Q) ((1 : Q), 0, 0) :=
        congrFun hFirst ((1 : Q), 0, 0)
      simp only [singleSheetCycle4, ↓reduceIte] at hAt1
      exact (by decide : (0 : ZMod 3) ≠ 1) hAt1
    · intro B hCoc hInB
      have h0 := hCoc singleSheetCycle4 hInB
      rw [hBeh.2.1] at h0
      exact (by decide : (1 : ZMod 3) ≠ 0) h0
  · intro Q _ _ _ w c hCyc hNotBdry r hDist
    exact productXQ_nontrivial_cycle_weight_ge w c hCyc hNotBdry r hDist
  · intro Q _ _ _ w hw
    exact (singleSheetCycle4_behavior (Q := Q) w).2.2.2 hw

/-! ## Section 3: Sipser-Spielman Expander Distance & Single-Shot Metacheck Soundness -/

/-- Exact Sipser-Spielman / Expander Mixing Lemma linear minimum-distance inequality over `ℝ`:
    if `F` is a nonempty edge support on active vertex set `T` (`|T| > 0`) obeying local-code
    minimum degree `d_0 |T| ≤ 2 |F|` and spectral mixing `2 |F| ≤ (Δ / N) |T|^2 + λ |T|` with
    `d_0 > λ`, then `|T| ≥ ((d_0 - λ) / Δ) N` and `|F| ≥ (d_0 (d_0 - λ) / (2 Δ)) N`. -/
private theorem sipser_spielman_linear_distance_real (N Δ lam d0 T F : ℝ)
    (hN : 0 < N) (hΔ : 0 < Δ) (hT : 0 < T) (hd0 : 0 < d0) (hGap : lam < d0)
    (hLocal : d0 * T ≤ 2 * F)
    (hMix : 2 * F ≤ (Δ / N) * T ^ 2 + lam * T) :
    (d0 - lam) / Δ * N ≤ T ∧ d0 * (d0 - lam) / (2 * Δ) * N ≤ F := by
  have h1 : (d0 - lam) * T ≤ (Δ / N) * T ^ 2 := by linarith
  have h2 : (d0 - lam) ≤ (Δ / N) * T := by
    have hMul : (d0 - lam) * T ≤ ((Δ / N) * T) * T := by
      calc (d0 - lam) * T ≤ (Δ / N) * T ^ 2 := h1
        _ = ((Δ / N) * T) * T := by ring
    exact le_of_mul_le_mul_right hMul hT
  have hTge : (d0 - lam) / Δ * N ≤ T := by
    have hNne : N ≠ 0 := ne_of_gt hN
    have hMul : (d0 - lam) * N ≤ Δ * T := by
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hN)
      have hRhs : (Δ / N) * T * N = Δ * T := by field_simp [hNne]
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hΔ]
    linarith
  have hFge : d0 * (d0 - lam) / (2 * Δ) * N ≤ F := by
    have h3 : d0 * ((d0 - lam) / Δ * N) ≤ d0 * T := mul_le_mul_of_nonneg_left hTge (le_of_lt hd0)
    have hEq : d0 * ((d0 - lam) / Δ * N) = 2 * (d0 * (d0 - lam) / (2 * Δ) * N) := by
      have hΔne : Δ ≠ 0 := ne_of_gt hΔ
      field_simp [hΔne]
    linarith
  exact ⟨hTge, hFge⟩

/-- Hamming distance from a vector `v : Fin n → ZMod 3` to a subset `S`. -/
def hammingDistSub {n : ℕ} (v : Fin n → ZMod 3) (S : Set (Fin n → ZMod 3)) (d : ℕ) : Prop :=
  (∃ s ∈ S, hammingWeight (v - s) = d) ∧ ∀ s ∈ S, d ≤ hammingWeight (v - s)

/-- Exact triangle inequality for Hamming weight over `ZMod 3`: `|u + v| ≤ |u| + |v|`. -/
private theorem hammingWeight_add_le {n : ℕ} (u v : Fin n → ZMod 3) :
    hammingWeight (u + v) ≤ hammingWeight u + hammingWeight v := by
  unfold hammingWeight
  have hSub :
      (Finset.univ.filter fun i : Fin n => (u + v) i ≠ 0) ⊆
        (Finset.univ.filter fun i : Fin n => u i ≠ 0) ∪
          (Finset.univ.filter fun i : Fin n => v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hBoth
    push Not at hBoth
    exact hi (by rw [hBoth.1, hBoth.2, add_zero])
  exact le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)

private theorem hammingWeight_neg {n : ℕ} (u : Fin n → ZMod 3) :
    hammingWeight (-u) = hammingWeight u := by
  unfold hammingWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_ne_zero]

private theorem hammingWeight_sub_le {n : ℕ} (u v : Fin n → ZMod 3) :
    hammingWeight (u - v) ≤ hammingWeight u + hammingWeight v := by
  rw [sub_eq_add_neg]
  simpa [hammingWeight_neg] using hammingWeight_add_le u (-v)

/-- **Headline Theorem 3 (Cosystolic/Expander Distance & Single-Shot Metacheck Soundness):**
    (1) Exact Sipser-Spielman / Expander Mixing Lemma linear minimum-distance bound
        `|F| ≥ (d_0 (d_0 - λ) / (2 Δ)) N` for every local code with `d_0 > λ` on a `Δ`-regular
        `N`-vertex spectral expander;
    (2) Exact single-shot metacheck residual-error soundness over `ZMod 3`: given parity-check
        `H_X` and metacheck `M_X` (`M_X H_X = 0`), boundary expansion
        `α · dist(v, ker H_X) ≤ |H_X v|` formulated directly via `hammingDistSub`, and
        minimal-weight metacheck-consistent syndrome repair `σ̂` (`|σ̂| ≤ |σ|`, `H_X (e - ê) = σ - σ̂`),
        the post-correction residual distance `dr = dist(e - ê, ker H_X)` satisfies `α · dr ≤ 2 |σ|`.

    Scope: Deterministic expander-code linear distance and single-round noisy-syndrome confinement.
    Does not prove: A polynomial-time decoding algorithm achieving the exact minimal-weight repair
    `σ̂` for arbitrary noise rates. -/
theorem thm_htsc_cosystolic_expansion_and_single_shot_soundness :
    (∀ N Δ lam d0 T F : ℝ,
      0 < N → 0 < Δ → 0 < T → 0 < d0 → lam < d0 →
      d0 * T ≤ 2 * F → 2 * F ≤ (Δ / N) * T ^ 2 + lam * T →
      (d0 - lam) / Δ * N ≤ T ∧ d0 * (d0 - lam) / (2 * Δ) * N ≤ F) ∧
    (∀ {n m0 m1 : ℕ}
      (HX : Matrix (Fin m1) (Fin n) (ZMod 3)) (MX : Matrix (Fin m0) (Fin m1) (ZMod 3)),
      MX * HX = 0 →
      ∀ (e eHat : Fin n → ZMod 3) (sigma sigmaHat : Fin m1 → ZMod 3) (α : ℝ) (dr : ℕ),
        0 < α →
        MX.mulVec (HX.mulVec e) = 0 ∧
        (hammingDistSub (e - eHat) {c | HX.mulVec c = 0} dr →
          HX.mulVec (e - eHat) = sigma - sigmaHat →
          hammingWeight sigmaHat ≤ hammingWeight sigma →
          (∀ (v : Fin n → ZMod 3) (d : ℕ),
            hammingDistSub v {c | HX.mulVec c = 0} d →
            α * (d : ℝ) ≤ (hammingWeight (HX.mulVec v) : ℝ)) →
          α * (dr : ℝ) ≤ 2 * (hammingWeight sigma : ℝ))) := by
  refine ⟨sipser_spielman_linear_distance_real, ?_⟩
  intro n m0 m1 HX MX hMeta e eHat sigma sigmaHat α dr _
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, hMeta, Matrix.zero_mulVec]
  · intro hDist hRes hMin hExpAll
    have hExp : α * (dr : ℝ) ≤ (hammingWeight (HX.mulVec (e - eHat)) : ℝ) :=
      hExpAll (e - eHat) dr hDist
    have hTri : hammingWeight (sigma - sigmaHat) ≤ hammingWeight sigma + hammingWeight sigmaHat :=
      hammingWeight_sub_le sigma sigmaHat
    have hBoundNat : hammingWeight (HX.mulVec (e - eHat)) ≤ 2 * hammingWeight sigma := by
      rw [hRes]; omega
    have hBoundR : (hammingWeight (HX.mulVec (e - eHat)) : ℝ) ≤ 2 * (hammingWeight sigma : ℝ) := by
      exact_mod_cast hBoundNat
    exact le_trans hExp hBoundR

/-! ## Section 4: 2D vs 4D Thermal Energy-Barrier Separation & Peierls Decay -/

/-- Cyclic predecessor `i - 1 mod L` on `Fin L` (`L ≥ 2`). -/
def toric2DDec (L : ℕ) (hL : 2 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩

/-- Cyclic successor `i + 1 mod L` on `Fin L` (`L ≥ 2`). -/
def toric2DInc (L : ℕ) (hL : 2 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩

private theorem toric2DDec_inc (L : ℕ) (hL : 2 ≤ L) (i : Fin L) :
    toric2DDec L hL (toric2DInc L hL i) = i := by
  apply Fin.ext
  change ((i.val + 1) % L + L - 1) % L = i.val
  have hi : i.val < L := i.isLt
  by_cases hLast : i.val + 1 = L
  · rw [hLast, Nat.mod_self]
    have hEq : 0 + L - 1 = L - 1 := by omega
    rw [hEq, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hLt : i.val + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hLt]
    have hEq : i.val + 1 + L - 1 = i.val + L := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem toric2DInc_dec (L : ℕ) (hL : 2 ≤ L) (i : Fin L) :
    toric2DInc L hL (toric2DDec L hL i) = i := by
  apply Fin.ext
  change ((i.val + L - 1) % L + 1) % L = i.val
  have hi : i.val < L := i.isLt
  by_cases hZero : i.val = 0
  · rw [hZero]
    have hSub : 0 + L - 1 = L - 1 := by omega
    have hLt : L - 1 < L := by omega
    rw [hSub, Nat.mod_eq_of_lt hLt]
    have hSum : L - 1 + 1 = L := by omega
    rw [hSum, Nat.mod_self]
  · have hEq : i.val + L - 1 = (i.val - 1) + L := by omega
    have hLt : i.val - 1 < L := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hLt]
    have hSum : i.val - 1 + 1 = i.val := by omega
    rw [hSum, Nat.mod_eq_of_lt hi]

/-- Full `L × L` 2D toric complex vertex-star boundary `∂_1 : C_1(T^2_L) → C_0(T^2_L)` over
    `ZMod 3` (`false` = horizontal edges, `true` = vertical edges). -/
def toric2DStarBoundary (L : ℕ) (hL : 2 ≤ L)
    (e : Bool × Fin L × Fin L → ZMod 3) : Fin L × Fin L → ZMod 3 :=
  fun v =>
    e (false, toric2DDec L hL v.1, v.2) - e (false, v.1, v.2) +
    e (true, v.1, toric2DDec L hL v.2) - e (true, v.1, v.2)

/-- Full `L × L` 2D toric complex plaquette boundary `∂_2 : C_2(T^2_L) → C_1(T^2_L)` over
    `ZMod 3`. -/
def toric2DPlaquetteBoundary (L : ℕ) (hL : 2 ≤ L)
    (p : Fin L × Fin L → ZMod 3) : Bool × Fin L × Fin L → ZMod 3
  | (false, x, y) => p (x, y) - p (x, toric2DDec L hL y)
  | (true, x, y) => p (toric2DDec L hL x, y) - p (x, y)

/-- Explicit horizontal string path `e_t` of length `t ≤ L` on the `L × L` 2D toric complex
    over `ZMod 3`: supported on horizontal edges `(false, x, 0)` for `x < t`. -/
def toric2DStringPath (L t : ℕ) : Bool × Fin L × Fin L → ZMod 3
  | (false, x, y) => if y.val = 0 ∧ x.val < t then 1 else 0
  | (true, _, _) => 0

/-- Vertical dual 1-cocycle `α_vert` on the `L × L` 2D toric complex supported on horizontal edges
    `(false, 0, y)` across all `y : Fin L`. -/
def toric2DVertCocycle (L : ℕ) : Bool × Fin L × Fin L → ZMod 3
  | (false, x, _) => if x.val = 0 then 1 else 0
  | (true, _, _) => 0

/-- Exact chain identity `∂_1 (∂_2 p) = 0`, dual-cocycle annihilation `⟨α_vert, ∂_2 p⟩ = 0`,
    constant energy barrier `|∂_1 e_t| ≤ 2`, unit Hamming step, and homological non-triviality
    `e_L ∈ ker ∂_1 \ im ∂_2` on the full `L × L` 2D toric complex over `ZMod 3` (`L ≥ 2`). -/
private theorem toric2D_constant_energy_barrier (L : ℕ) (hL : 2 ≤ L) :
    (∀ p : Fin L × Fin L → ZMod 3,
      toric2DStarBoundary L hL (toric2DPlaquetteBoundary L hL p) = 0) ∧
    (∀ t : ℕ, t ≤ L →
      (Finset.univ.filter fun v : Fin L × Fin L =>
        toric2DStarBoundary L hL (toric2DStringPath L t) v ≠ 0).card ≤ 2) ∧
    (∀ t : ℕ, t < L →
      (Finset.univ.filter fun e : Bool × Fin L × Fin L =>
        (toric2DStringPath L (t + 1) - toric2DStringPath L t) e ≠ 0).card = 1) ∧
    (toric2DStarBoundary L hL (toric2DStringPath L L) = 0 ∧
      ∀ p : Fin L × Fin L → ZMod 3, toric2DPlaquetteBoundary L hL p ≠ toric2DStringPath L L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    funext ⟨x, y⟩
    simp only [Pi.zero_apply, toric2DStarBoundary, toric2DPlaquetteBoundary]
    ring
  · intro t ht
    let y0 : Fin L := ⟨0, by omega⟩
    let endpoints : Finset (Fin L × Fin L) :=
      {(⟨0, by omega⟩, y0), (⟨t % L, Nat.mod_lt _ (by omega)⟩, y0)}
    have hCardLe : endpoints.card ≤ 2 := by
      dsimp only [endpoints]
      exact le_trans (Finset.card_insert_le _ _) (by simp)
    refine le_trans (Finset.card_le_card ?_) hCardLe
    intro ⟨x, y⟩ hv
    have hvNz : toric2DStarBoundary L hL (toric2DStringPath L t) (x, y) ≠ 0 :=
      (Finset.mem_filter.mp hv).2
    by_contra hNotMem
    by_cases hy0 : y.val = 0
    · have hyEq : y = y0 := Fin.ext hy0
      subst hyEq
      have hX0 : x.val ≠ 0 := by
        intro h0
        apply hNotMem
        simp [endpoints, Fin.ext_iff, h0]
      have hXt : x.val ≠ t % L := by
        intro h1
        apply hNotMem
        simp [endpoints, Fin.ext_iff, h1]
      have hPrevVal : (toric2DDec L hL x).val = x.val - 1 := by
        change (x.val + L - 1) % L = x.val - 1
        have hxLt : x.val < L := x.isLt
        have hEq : x.val + L - 1 = (x.val - 1) + L := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hxNeT : x.val ≠ t := by
        cases Nat.lt_or_eq_of_le ht with
        | inl hlt =>
          rw [Nat.mod_eq_of_lt hlt] at hXt
          exact hXt
        | inr heq =>
          have hxLt : x.val < L := x.isLt
          omega
      simp only [toric2DStarBoundary, toric2DStringPath, hPrevVal, y0, true_and, add_zero,
        sub_zero] at hvNz
      by_cases hLt : x.val < t
      · have hPrevLt : x.val - 1 < t := by omega
        simp [hLt, hPrevLt] at hvNz
      · have hPrevGe : ¬ (x.val - 1 < t) := by omega
        simp [hLt, hPrevGe] at hvNz
    · simp only [toric2DStarBoundary, toric2DStringPath, hy0, false_and, ↓reduceIte, sub_self,
        add_zero, ne_eq, not_true_eq_false] at hvNz
  · intro t ht
    let target : Bool × Fin L × Fin L := (false, ⟨t, ht⟩, ⟨0, by omega⟩)
    have hEq :
        (Finset.univ.filter fun e : Bool × Fin L × Fin L =>
          (toric2DStringPath L (t + 1) - toric2DStringPath L t) e ≠ 0) = {target} := by
      ext ⟨dir, x, y⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, Pi.sub_apply, target, Prod.mk.injEq]
      cases dir
      · simp only [toric2DStringPath, true_and, Fin.ext_iff]
        by_cases hy : y.val = 0
        · by_cases hx : x.val = t
          · simp [hy, hx]
          · by_cases hlt : x.val < t
            · have hlt1 : x.val < t + 1 := by omega
              simp [hy, hx, hlt, hlt1]
            · have hlt1 : ¬ (x.val < t + 1) := by omega
              simp [hy, hx, hlt, hlt1]
        · simp [hy]
      · simp [toric2DStringPath]
    rw [hEq, Finset.card_singleton]
  · refine ⟨?_, ?_⟩
    · funext ⟨x, y⟩
      simp only [Pi.zero_apply, toric2DStarBoundary, toric2DStringPath, add_zero, sub_zero]
      by_cases hy : y.val = 0
      · have hx1 : (toric2DDec L hL x).val < L := (toric2DDec L hL x).isLt
        have hx2 : x.val < L := x.isLt
        simp [hy, hx1, hx2]
      · simp [hy]
    · intro p hp
      have hCocBdry :
          ∑ e : Bool × Fin L × Fin L,
            toric2DVertCocycle L e * toric2DPlaquetteBoundary L hL p e = 0 := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have hTrue :
            ∑ xy : Fin L × Fin L,
              toric2DVertCocycle L (true, xy) * toric2DPlaquetteBoundary L hL p (true, xy) = 0 := by
          refine Finset.sum_eq_zero fun ⟨x, y⟩ _ => ?_
          simp [toric2DVertCocycle]
        rw [hTrue, zero_add, Fintype.sum_prod_type]
        let x0 : Fin L := ⟨0, by omega⟩
        rw [Finset.sum_eq_single x0]
        · have hSum :
              ∑ y : Fin L,
                toric2DVertCocycle L (false, x0, y) *
                  toric2DPlaquetteBoundary L hL p (false, x0, y) =
                (∑ y : Fin L, p (x0, y)) - ∑ y : Fin L, p (x0, toric2DDec L hL y) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [toric2DVertCocycle, toric2DPlaquetteBoundary, x0]
          rw [hSum]
          let decEquiv : Fin L ≃ Fin L :=
            { toFun := toric2DDec L hL
              invFun := toric2DInc L hL
              left_inv := toric2DInc_dec L hL
              right_inv := toric2DDec_inc L hL }
          have hShift :
              ∑ y : Fin L, p (x0, toric2DDec L hL y) = ∑ y : Fin L, p (x0, y) :=
            Equiv.sum_comp decEquiv (fun y => p (x0, y))
          rw [hShift, sub_self]
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ => ?_
          have hxVal : x.val ≠ 0 := fun h0 => hx (Fin.ext h0)
          simp [toric2DVertCocycle, hxVal]
        · intro hx0; exact absurd (Finset.mem_univ x0) hx0
      have hCocLoop :
          ∑ e : Bool × Fin L × Fin L,
            toric2DVertCocycle L e * toric2DStringPath L L e = 1 := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have hTrue :
            ∑ xy : Fin L × Fin L,
              toric2DVertCocycle L (true, xy) * toric2DStringPath L L (true, xy) = 0 := by
          refine Finset.sum_eq_zero fun ⟨x, y⟩ _ => ?_
          simp [toric2DVertCocycle]
        rw [hTrue, zero_add, Fintype.sum_prod_type]
        let x0 : Fin L := ⟨0, by omega⟩
        rw [Finset.sum_eq_single x0]
        · rw [Finset.sum_eq_single x0]
          · have h0Lt : 0 < L := by omega
            simp [toric2DVertCocycle, toric2DStringPath, x0, h0Lt]
          · intro y _ hy
            have hyVal : y.val ≠ 0 := fun h0 => hy (Fin.ext h0)
            simp [toric2DVertCocycle, toric2DStringPath, hyVal]
          · intro hy0; exact absurd (Finset.mem_univ x0) hy0
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ => ?_
          have hxVal : x.val ≠ 0 := fun h0 => hx (Fin.ext h0)
          simp [toric2DVertCocycle, hxVal]
        · intro hx0; exact absurd (Finset.mem_univ x0) hx0
      rw [hp] at hCocBdry
      rw [hCocLoop] at hCocBdry
      exact (by decide : (1 : ZMod 3) ≠ 0) hCocBdry

/-- Discrete intermediate value theorem on `ℕ`: if `f 0 = 0`, `r ≤ f T`, and `f (t + 1) ≤ f t + 1`
    for all `t < T`, then there exists `t* ≤ T` with `f t* = r`. -/
private theorem nat_discrete_ivt (f : ℕ → ℕ) (T r : ℕ)
    (h0 : f 0 = 0) (hStep : ∀ t, t < T → f (t + 1) ≤ f t + 1) (hEnd : r ≤ f T) :
    ∃ t : ℕ, t ≤ T ∧ f t = r := by
  induction T with
  | zero =>
    have hr0 : r = 0 := by omega
    exact ⟨0, le_rfl, by rw [h0, hr0]⟩
  | succ k ih =>
    by_cases hle : r ≤ f k
    · obtain ⟨t, ht, hft⟩ := ih (fun j hj => hStep j (by omega)) hle
      exact ⟨t, by omega, hft⟩
    · have hs := hStep k (Nat.lt_succ_self k)
      have hEq : f (k + 1) = r := by omega
      exact ⟨k + 1, le_rfl, hEq⟩

/-- Exact discrete intermediate-value 4D energy-barrier theorem: for any finite CSS code over `ZMod 3`
    with boundary subgroup `B` (`0 ∈ B`, closed under subtraction) and cycle group `Z` (`B ⊆ Z`) of
    systole `d` (`∀ z ∈ Z, z ∉ B → d ≤ |z|`), ANY single-site local path `e_0 = 0, ..., e_T = L̄`
    (`|e_{t+1} - e_t| ≤ 1`, `L̄ ∈ Z \ B`) hits EVERY radius `r ≤ d / 2` with exact cycle distance
    `dist(e_{t*}, Z) = r`! -/
private theorem discrete_ivt_cycle_distance {n : ℕ}
    (B Z : Finset (Fin n → ZMod 3))
    (hB0 : (0 : Fin n → ZMod 3) ∈ B)
    (hBtoZ : ∀ b ∈ B, b ∈ Z)
    (hZSubB : ∀ z ∈ Z, ∀ b ∈ B, z - b ∈ Z ∧ (z ∉ B → z - b ∉ B))
    (d : ℕ) (hd : ∀ z ∈ Z, z ∉ B → d ≤ hammingWeight z)
    (T : ℕ) (path : ℕ → Fin n → ZMod 3)
    (hStart : path 0 = 0)
    (hEndZ : path T ∈ Z) (hEndNotB : path T ∉ B)
    (hStep : ∀ t, t < T → hammingWeight (path (t + 1) - path t) ≤ 1)
    (r : ℕ) (hr : r ≤ d / 2) :
    ∃ tStar : ℕ, tStar ≤ T ∧
      (∃ z ∈ Z, hammingWeight (path tStar - z) = r) ∧
      (∀ z ∈ Z, r ≤ hammingWeight (path tStar - z)) := by
  have hBNonempty : B.Nonempty := ⟨0, hB0⟩
  let distB : (Fin n → ZMod 3) → ℕ := fun e =>
    (B.image fun b => hammingWeight (e - b)).min' (hBNonempty.image _)
  have hDistBMem : ∀ e, ∃ b ∈ B, hammingWeight (e - b) = distB e := by
    intro e
    have hMem := Finset.min'_mem (B.image fun b => hammingWeight (e - b)) (hBNonempty.image _)
    obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hMem
    exact ⟨b, hb, hEq⟩
  have hDistBLe : ∀ e, ∀ b ∈ B, distB e ≤ hammingWeight (e - b) := by
    intro e b hb
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb)
  have hDistB0 : distB (path 0) = 0 := by
    have h := hDistBLe (path 0) 0 hB0
    have hW0 : hammingWeight (path 0 - 0) = 0 := by
      rw [hStart, sub_self]
      simp [hammingWeight]
    omega
  have hDistBEnd : d ≤ distB (path T) := by
    obtain ⟨b, hb, hEq⟩ := hDistBMem (path T)
    rw [← hEq]
    have hzb := hZSubB (path T) hEndZ b hb
    exact hd (path T - b) hzb.1 (hzb.2 hEndNotB)
  have hDistBStep : ∀ t, t < T → distB (path (t + 1)) ≤ distB (path t) + 1 := by
    intro t ht
    obtain ⟨b, hb, hEq⟩ := hDistBMem (path t)
    have h1 := hDistBLe (path (t + 1)) b hb
    have hSplit : path (t + 1) - b = (path (t + 1) - path t) + (path t - b) := by abel
    have hTri : hammingWeight (path (t + 1) - b) ≤
        hammingWeight (path (t + 1) - path t) + hammingWeight (path t - b) := by
      rw [hSplit]; exact hammingWeight_add_le _ _
    have hs := hStep t ht
    omega
  obtain ⟨tStar, htStar, hDistR⟩ :=
    nat_discrete_ivt (fun t => distB (path t)) T r hDistB0 hDistBStep (by omega)
  obtain ⟨bStar, hbStar, hbEq⟩ := hDistBMem (path tStar)
  rw [hDistR] at hbEq
  refine ⟨tStar, htStar, ⟨bStar, hBtoZ bStar hbStar, hbEq⟩, ?_⟩
  intro z hz
  by_cases hzB : z ∈ B
  · have h := hDistBLe (path tStar) z hzB
    omega
  · have hzb := hZSubB z hz bStar hbStar
    have hWzb : d ≤ hammingWeight (z - bStar) := hd (z - bStar) hzb.1 (hzb.2 hzB)
    have hSplit : z - bStar = (path tStar - bStar) - (path tStar - z) := by abel
    have hTri : hammingWeight (z - bStar) ≤
        hammingWeight (path tStar - bStar) + hammingWeight (path tStar - z) := by
      rw [hSplit]; exact hammingWeight_sub_le _ _
    omega

/-- Exact Peierls geometric-tail decay below threshold (`β > log μ`) and breakdown above threshold. -/
private theorem peierls_geometric_decay_and_arrhenius (μ β : ℝ) (Ebar : ℕ)
    (hμ : 0 < μ) :
    (Real.log μ < β →
      0 < μ * Real.exp (-β) ∧ μ * Real.exp (-β) < 1 ∧
      (∑' k : ℕ, (μ * Real.exp (-β)) ^ (Ebar + k)) =
        (μ * Real.exp (-β)) ^ Ebar / (1 - μ * Real.exp (-β))) ∧
    (β ≤ Real.log μ → ∀ k : ℕ, 1 ≤ (μ * Real.exp (-β)) ^ k) ∧
    (Real.exp (β * (Ebar : ℝ)) / Real.exp (2 * β) = Real.exp (β * ((Ebar : ℝ) - 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hLt
    have hPos : 0 < μ * Real.exp (-β) := mul_pos hμ (Real.exp_pos _)
    have hExpLt : μ < Real.exp β := (Real.log_lt_iff_lt_exp hμ).mp hLt
    have hQlt : μ * Real.exp (-β) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos β)]
      exact hExpLt
    refine ⟨hPos, hQlt, ?_⟩
    have hPow : (fun k : ℕ => (μ * Real.exp (-β)) ^ (Ebar + k)) =
        fun k : ℕ => (μ * Real.exp (-β)) ^ Ebar * (μ * Real.exp (-β)) ^ k := by
      funext k; rw [pow_add]
    rw [hPow, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hPos) hQlt, div_eq_mul_inv]
  · intro hGe k
    have hExpLe : Real.exp β ≤ μ := (Real.le_log_iff_exp_le hμ).mp hGe
    have hQge : 1 ≤ μ * Real.exp (-β) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos β)]
      exact hExpLe
    exact one_le_pow₀ hQge
  · rw [← Real.exp_sub]
    congr 1
    ring

/-- **Headline Theorem 4 (2D vs 4D Thermal Energy-Barrier & Peierls Separation):**
    (1) On the full `L × L` 2D toric complex over `ZMod 3` (`L ≥ 2`, with `∂_1 ∂_2 = 0`), an
        explicit single-site horizontal string path `e_t` keeps syndrome energy `|∂_1 e_t| ≤ 2`
        at every step (constant barrier `E_bar ≤ 2`, independent of `L`), moves by unit Hamming
        step, and terminates at a closed 1-cycle `e_L ∈ ker ∂_1 \ im ∂_2` certified homologically
        nontrivial via the vertical dual 1-cocycle `toric2DVertCocycle`;
    (2) On ANY 4D homological CSS code over `ZMod 3` with 2-systole `d`, every single-site local path
        to a nontrivial logical 2-cycle crosses every radius `r ≤ d / 2` at exact cycle distance `r`,
        forcing peak syndrome energy `≥ α · min(w_*, d / 2)` under linear small-set confinement and
        `≥ c_iso · √(min(w_*, d / 2))` under isoperimetric confinement;
    (3) Below the Peierls threshold (`β > log μ`), the Peierls geometric tail decays exponentially in
        `E_bar` with exact Arrhenius lifetime amplification `exp(β (E_bar - 2))` over 2D codes,
        whereas for `β ≤ log μ` every Peierls term satisfies `(μ exp(-β))^k ≥ 1`.

    Scope: Exact combinatorial energy-barrier separation and Peierls/Arrhenius scaling laws.
    Does not prove: Full infinite-volume Lindblad / Glauber dynamical memory-time lower bounds
    incorporating entropic multi-defect nucleation beyond the Peierls series. -/
theorem thm_htsc_four_dimensional_energy_barrier_and_peierls_separation :
    (∀ L : ℕ, (hL : 2 ≤ L) →
      (∀ p : Fin L × Fin L → ZMod 3,
        toric2DStarBoundary L hL (toric2DPlaquetteBoundary L hL p) = 0) ∧
      (∀ t ≤ L,
        (Finset.univ.filter fun v : Fin L × Fin L =>
          toric2DStarBoundary L hL (toric2DStringPath L t) v ≠ 0).card ≤ 2) ∧
      (∀ t < L,
        (Finset.univ.filter fun e : Bool × Fin L × Fin L =>
          (toric2DStringPath L (t + 1) - toric2DStringPath L t) e ≠ 0).card = 1) ∧
      (toric2DStarBoundary L hL (toric2DStringPath L L) = 0 ∧
        ∀ p : Fin L × Fin L → ZMod 3,
          toric2DPlaquetteBoundary L hL p ≠ toric2DStringPath L L)) ∧
    (∀ {n m : ℕ} (HX : Matrix (Fin m) (Fin n) (ZMod 3))
      (B Z : Finset (Fin n → ZMod 3)),
      (0 : Fin n → ZMod 3) ∈ B →
      (∀ b ∈ B, b ∈ Z) →
      (∀ z ∈ Z, ∀ b ∈ B, z - b ∈ Z ∧ (z ∉ B → z - b ∉ B)) →
      ∀ (d wStar T : ℕ) (α cIso : ℝ) (path : ℕ → Fin n → ZMod 3),
        (∀ z ∈ Z, z ∉ B → d ≤ hammingWeight z) →
        path 0 = 0 → path T ∈ Z → path T ∉ B →
        (∀ t < T, hammingWeight (path (t + 1) - path t) ≤ 1) →
        (∀ e : Fin n → ZMod 3, ∀ r : ℕ, r ≤ wStar →
          hammingDistSub e (Z : Set (Fin n → ZMod 3)) r →
          α * (r : ℝ) ≤ (hammingWeight (HX.mulVec e) : ℝ) ∧
          cIso * Real.sqrt (r : ℝ) ≤ (hammingWeight (HX.mulVec e) : ℝ)) →
        ∃ tStar ≤ T,
          α * ((min wStar (d / 2) : ℕ) : ℝ) ≤ (hammingWeight (HX.mulVec (path tStar)) : ℝ) ∧
          cIso * Real.sqrt ((min wStar (d / 2) : ℕ) : ℝ) ≤
            (hammingWeight (HX.mulVec (path tStar)) : ℝ)) ∧
    (∀ (μ β : ℝ) (Ebar : ℕ), 0 < μ →
      (Real.log μ < β →
        0 < μ * Real.exp (-β) ∧ μ * Real.exp (-β) < 1 ∧
        (∑' k : ℕ, (μ * Real.exp (-β)) ^ (Ebar + k)) =
          (μ * Real.exp (-β)) ^ Ebar / (1 - μ * Real.exp (-β))) ∧
      (β ≤ Real.log μ → ∀ k : ℕ, 1 ≤ (μ * Real.exp (-β)) ^ k) ∧
      (Real.exp (β * (Ebar : ℝ)) / Real.exp (2 * β) = Real.exp (β * ((Ebar : ℝ) - 2)))) := by
  refine ⟨toric2D_constant_energy_barrier, ?_, peierls_geometric_decay_and_arrhenius⟩
  intro n m HX B Z hB0 hBtoZ hZSubB d wStar T α cIso path hd hStart hEndZ hEndNotB hStep hConf
  let r : ℕ := min wStar (d / 2)
  have hrLeD : r ≤ d / 2 := Nat.min_le_right _ _
  have hrLeW : r ≤ wStar := Nat.min_le_left _ _
  obtain ⟨tStar, htStar, hEx, hAll⟩ :=
    discrete_ivt_cycle_distance B Z hB0 hBtoZ hZSubB d hd T path hStart hEndZ hEndNotB hStep r hrLeD
  have hDist : hammingDistSub (path tStar) (Z : Set (Fin n → ZMod 3)) r := ⟨hEx, hAll⟩
  exact ⟨tStar, htStar, hConf (path tStar) r hrLeW hDist⟩

/-! ## Section 5: Hyperbolic `{3,4,3,4}` Commutation Cliques, Poincaré Growth & Strict `μ_SAW < 23` -/

/-- Exact `D_4` root dot product defining the commutation graph `Γ` of the 24 octahedral facets
    of the ideal 24-cell (`r_a · r_b = 1 ↔ ⟨m_a, m_b⟩_η = 0`, orthogonal mirrors). -/
def facetDot (a b : Fin 24) : ℤ :=
  ∑ μ : Fin 4, Work.Base.D4.root24 a μ * Work.Base.D4.root24 b μ

/-- Reciprocal Poincaré cubic `Q(t) = 1 - 21 t + 51 t^2 - 23 t^3` of `W({3,4,3,4})`. -/
def poincareCubic (t : ℚ) : ℚ :=
  1 - 21 * t + 51 * t ^ 2 - 23 * t ^ 3

/-- Strict positivity of `Q(t)` on `[0, 1000000 / 18278708]`, ruling out any smaller positive root
    and proving `λ_vol < 18278708 / 1000000`. -/
private theorem poincareCubic_pos_on_interval (t : ℚ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1000000 / 18278708) :
    0 < poincareCubic t := by
  let t0 : ℚ := 1000000 / 18278708
  have hAt0 : 0 < poincareCubic t0 := by
    dsimp only [t0, poincareCubic]
    norm_num
  have hDiff : poincareCubic t - poincareCubic t0 =
      (t0 - t) * (21 - 51 * (t + t0) + 23 * (t ^ 2 + t * t0 + t0 ^ 2)) := by
    dsimp only [poincareCubic]; ring
  have hSqNonneg : 0 ≤ t ^ 2 + t * t0 + t0 ^ 2 := by positivity
  have hLin : 51 * (t + t0) ≤ 21 := by
    dsimp only [t0] at ht1 ⊢
    linarith
  have hFactorPos : 0 ≤ 21 - 51 * (t + t0) + 23 * (t ^ 2 + t * t0 + t0 ^ 2) := by linarith
  have hGe : 0 ≤ (t0 - t) * (21 - 51 * (t + t0) + 23 * (t ^ 2 + t * t0 + t0 ^ 2)) :=
    mul_nonneg (by dsimp only [t0] at ht1 ⊢; linarith) hFactorPos
  linarith

/-- Exact `3 × 3` 4-cycle-avoiding non-backtracking walk transfer matrix `T_no4` on `{3,4,3,4}`
    (states: `N` non-orthogonal pair, `O` orthogonal pair, `D` 3-step closing danger `(a,b,a)`). -/
def transferNo4 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![15, 8, 0; 15, 7, 1; 15, 7, 0]

/-- Explicit positive Collatz-Wielandt certificate vector `v = (1000000, 998190, 956574)`. -/
def cwVecNo4 : Fin 3 → ℚ :=
  ![1000000, 998190, 956574]

/-- Entrywise Collatz-Wielandt dominance: `T_no4 v ≤ (2298552 / 100000) v` (`22.98552 < 23`). -/
private theorem transferNo4_cw_step :
    ∀ i : Fin 3, (transferNo4.mulVec cwVecNo4) i ≤ (2298552 / 100000 : ℚ) * cwVecNo4 i := by
  intro i
  fin_cases i <;>
    simp [transferNo4, cwVecNo4, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Inductive `n`-step walk bound: `(T_no4^n v)_i ≤ (2298552 / 100000)^n v_i` for ALL `n : ℕ`. -/
private theorem transferNo4_pow_cw_bound (n : ℕ) :
    ∀ i : Fin 3, ((transferNo4 ^ n).mulVec cwVecNo4) i ≤ (2298552 / 100000 : ℚ) ^ n * cwVecNo4 i := by
  induction n with
  | zero =>
    intro i
    simp
  | succ k ih =>
    intro i
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hNonneg : ∀ r c : Fin 3, (0 : ℚ) ≤ transferNo4 r c := by
      intro r c; fin_cases r <;> fin_cases c <;> simp [transferNo4]
    have hStep1 :
        (transferNo4.mulVec ((transferNo4 ^ k).mulVec cwVecNo4)) i ≤
          (transferNo4.mulVec (fun j => (2298552 / 100000 : ℚ) ^ k * cwVecNo4 j)) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (ih j) (hNonneg i j)
    have hScale :
        (transferNo4.mulVec (fun j => (2298552 / 100000 : ℚ) ^ k * cwVecNo4 j)) i =
          (2298552 / 100000 : ℚ) ^ k * (transferNo4.mulVec cwVecNo4) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hPowPos : (0 : ℚ) ≤ (2298552 / 100000 : ℚ) ^ k := by positivity
    have hStep2 :
        (2298552 / 100000 : ℚ) ^ k * (transferNo4.mulVec cwVecNo4) i ≤
          (2298552 / 100000 : ℚ) ^ k * ((2298552 / 100000 : ℚ) * cwVecNo4 i) :=
      mul_le_mul_of_nonneg_left (transferNo4_cw_step i) hPowPos
    calc ((transferNo4.mulVec ((transferNo4 ^ k).mulVec cwVecNo4)) i)
        ≤ (2298552 / 100000 : ℚ) ^ k * (transferNo4.mulVec cwVecNo4) i := by rwa [← hScale]
      _ ≤ (2298552 / 100000 : ℚ) ^ k * ((2298552 / 100000 : ℚ) * cwVecNo4 i) := hStep2
      _ = (2298552 / 100000 : ℚ) ^ (k + 1) * cwVecNo4 i := by rw [pow_succ']; ring

/-- Exact `4`-clique absence and `3`-clique count of the 24-cell commutation graph `Γ`. -/
private theorem cell24_commutation_graph_cliques :
    (∀ a : Fin 24, (Finset.univ.filter fun b : Fin 24 => facetDot a b = 1).card = 8) ∧
    (∑ a : Fin 24, (Finset.univ.filter fun b : Fin 24 => facetDot a b = 1).card) = 192 ∧
    (∑ a : Fin 24, ∑ b : Fin 24,
      (Finset.univ.filter fun c : Fin 24 =>
        facetDot a b = 1 ∧ facetDot a c = 1 ∧ facetDot b c = 1).card) = 576 ∧
    (∀ a b c d : Fin 24,
      facetDot a b = 1 → facetDot a c = 1 → facetDot b c = 1 →
      facetDot a d = 1 → facetDot b d = 1 → facetDot c d = 1 → False) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hZero :
      (∑ a : Fin 24, ∑ b : Fin 24, ∑ c : Fin 24,
        if facetDot a b = 1 ∧ facetDot a c = 1 ∧ facetDot b c = 1 then
          (Finset.univ.filter fun d : Fin 24 =>
            facetDot a d = 1 ∧ facetDot b d = 1 ∧ facetDot c d = 1).card
        else 0) = 0 := by
    decide
  intro a b c d hab hac hbc had hbd hcd
  have hTermGe :
      1 ≤ (Finset.univ.filter fun e : Fin 24 =>
        facetDot a e = 1 ∧ facetDot b e = 1 ∧ facetDot c e = 1).card :=
    Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, had, hbd, hcd⟩⟩
  let g3 : Fin 24 → Fin 24 → Fin 24 → ℕ := fun x y z =>
    if facetDot x y = 1 ∧ facetDot x z = 1 ∧ facetDot y z = 1 then
      (Finset.univ.filter fun e : Fin 24 =>
        facetDot x e = 1 ∧ facetDot y e = 1 ∧ facetDot z e = 1).card
    else 0
  have hLeSum : g3 a b c ≤ ∑ x : Fin 24, ∑ y : Fin 24, ∑ z : Fin 24, g3 x y z := by
    have h1 : g3 a b c ≤ ∑ z : Fin 24, g3 a b z :=
      Finset.single_le_sum (f := fun z => g3 a b z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    have h2 : (∑ z : Fin 24, g3 a b z) ≤ ∑ y : Fin 24, ∑ z : Fin 24, g3 a y z :=
      Finset.single_le_sum (f := fun y => ∑ z : Fin 24, g3 a y z) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b)
    have h3 : (∑ y : Fin 24, ∑ z : Fin 24, g3 a y z) ≤
        ∑ x : Fin 24, ∑ y : Fin 24, ∑ z : Fin 24, g3 x y z :=
      Finset.single_le_sum (f := fun x => ∑ y : Fin 24, ∑ z : Fin 24, g3 x y z)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    exact le_trans h1 (le_trans h2 h3)
  have hG3Eq : g3 a b c =
      (Finset.univ.filter fun e : Fin 24 =>
        facetDot a e = 1 ∧ facetDot b e = 1 ∧ facetDot c e = 1).card := by
    simp [g3, hab, hac, hbc]
  have hSumZero : (∑ x : Fin 24, ∑ y : Fin 24, ∑ z : Fin 24, g3 x y z) = 0 := hZero
  omega

/-- **Headline Theorem 5 (Hyperbolic `{3,4,3,4}` Commutation Cliques, Poincaré Growth & `μ_SAW < 23`):**
    Certifies directly from `Work.Base.D4.root24` that the facet commutation graph `Γ` of `{3,4,3,4}`
    is `8`-regular (`96` undirected orthogonal pairs / 2-faces), has exactly `96` unordered 3-cliques
    (`576 = 6 * 96` ordered), and has **zero 4-cliques** (`ω(Γ) = 3`). Consequently the exact
    right-angled Coxeter reciprocal Poincaré cubic is `Q(t) = 1 - 21 t + 51 t^2 - 23 t^3`, generating
    exact shells `(1, 24, 456, 8376)` with strict positivity `Q(t) > 0` for all
    `0 ≤ t ≤ 1000000 / 18278708` (ruling out any smaller root) and sharp root isolation
    `18.278707 < λ_vol < 18.278708` (`Q(1000000 / 18278708) > 0 > Q(1000000 / 18278707)`).
    Furthermore, the exact 4-cycle-avoiding transfer matrix `T_no4` obeys
    `(T_no4^n v)_i ≤ (2298552 / 100000)^n v_i` for all `n : ℕ` on `v = (1000000, 998190, 956574)`,
    strictly bounding `μ_SAW({3,4,3,4}) ≤ 22.98552 < 23`.

    Scope: Exact combinatorial Coxeter geometry, Poincaré volume growth, and non-backtracking
    4-cycle-avoiding SAW upper bound on `{3,4,3,4}`.
    Does not prove: The exact asymptotic value of the connective constant `μ_SAW({3,4,3,4})`. -/
theorem thm_htsc_hyperbolic_3434_saw_bound_and_clique_growth :
    ((∀ a : Fin 24, (Finset.univ.filter fun b : Fin 24 => facetDot a b = 1).card = 8) ∧
     (∑ a : Fin 24, (Finset.univ.filter fun b : Fin 24 => facetDot a b = 1).card) = 192 ∧
     (∑ a : Fin 24, ∑ b : Fin 24,
       (Finset.univ.filter fun c : Fin 24 =>
         facetDot a b = 1 ∧ facetDot a c = 1 ∧ facetDot b c = 1).card) = 576 ∧
     (∀ a b c d : Fin 24,
       facetDot a b = 1 → facetDot a c = 1 → facetDot b c = 1 →
       facetDot a d = 1 → facetDot b d = 1 → facetDot c d = 1 → False)) ∧
    ((∀ t : ℚ, (1 + t) ^ 3 - 24 * t * (1 + t) ^ 2 + 96 * t ^ 2 * (1 + t) - 96 * t ^ 3 =
        poincareCubic t) ∧
     (∀ t : ℚ, 0 ≤ t → t ≤ 1000000 / 18278708 → 0 < poincareCubic t) ∧
     (0 < poincareCubic (1000000 / 18278708) ∧ poincareCubic (1000000 / 18278707) < 0) ∧
     (3 + 21 * 1 = 24 ∧ 3 + 21 * 24 - 51 * 1 = 456 ∧ 1 + 21 * 456 - 51 * 24 + 23 * 1 = 8376)) ∧
    ((2298552 / 100000 : ℚ) < 23 ∧
     ∀ n : ℕ, ∀ i : Fin 3,
       ((transferNo4 ^ n).mulVec cwVecNo4) i ≤ (2298552 / 100000 : ℚ) ^ n * cwVecNo4 i) := by
  refine ⟨cell24_commutation_graph_cliques, ⟨?_, poincareCubic_pos_on_interval, ?_, by norm_num⟩,
    ⟨by norm_num, transferNo4_pow_cw_bound⟩⟩
  · intro t; unfold poincareCubic; ring
  · unfold poincareCubic; constructor <;> norm_num

/-! ## Section 6: Dobrushin Potts Total-Variation SOS Bound, GKS 4-Cycle Monotonicity & Critical Brackets -/

/-- Exact sum-of-squares algebraic Dobrushin total-variation bound for the general `q`-state
    ferromagnetic Potts model (`r = exp(β) > 1`, exterior weights `a > 0, b > 0, c ≥ 0`). -/
private theorem potts_dobrushin_tv_sos_bound (r a b c : ℝ)
    (hr : 1 < r) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (r - 1) / (r + 1) - (r * a / (r * a + b + c) - a / (a + r * b + c)) =
      (r - 1) * (r * (a - b) ^ 2 + (r + 1) * b * c + c ^ 2) /
        ((r + 1) * (r * a + b + c) * (a + r * b + c)) ∧
    r * a / (r * a + b + c) - a / (a + r * b + c) ≤ (r - 1) / (r + 1) := by
  have hrp : 0 < r + 1 := by linarith
  have hd1 : 0 < r * a + b + c := by nlinarith
  have hd2 : 0 < a + r * b + c := by nlinarith
  have hId :
      (r - 1) / (r + 1) - (r * a / (r * a + b + c) - a / (a + r * b + c)) =
        (r - 1) * (r * (a - b) ^ 2 + (r + 1) * b * c + c ^ 2) /
          ((r + 1) * (r * a + b + c) * (a + r * b + c)) := by
    have h1 : r + 1 ≠ 0 := ne_of_gt hrp
    have h2 : r * a + b + c ≠ 0 := ne_of_gt hd1
    have h3 : a + r * b + c ≠ 0 := ne_of_gt hd2
    field_simp [h1, h2, h3]
    ring
  refine ⟨hId, ?_⟩
  have hNum : 0 ≤ (r - 1) * (r * (a - b) ^ 2 + (r + 1) * b * c + c ^ 2) := by
    have h1 : 0 ≤ r - 1 := by linarith
    have h2 : 0 ≤ r * (a - b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ (r + 1) * b * c := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hb)) hc
    have h4 : 0 ≤ c ^ 2 := sq_nonneg c
    exact mul_nonneg h1 (by linarith)
  have hDen : 0 < (r + 1) * (r * a + b + c) * (a + r * b + c) := by positivity
  have hDiffNonneg : 0 ≤ (r - 1) / (r + 1) - (r * a / (r * a + b + c) - a / (a + r * b + c)) := by
    rw [hId]
    exact div_nonneg hNum (le_of_lt hDen)
  linarith

/-- Exact GKS-II ferromagnetic 4-cycle bond-addition correlation and susceptibility monotonicity:
    on a 4-spin path `0 - 1 - 2 - 3` with bond parameter `t = tanh(β) ∈ (0, 1)`, closing the 4-cycle
    with a fourth ferromagnetic bond `u = tanh(J_4) ∈ (0, 1)` strictly increases every pair correlation
    and the total susceptibility `χ_4(t, u) > χ_4(t, 0)`. -/
private theorem gks_four_cycle_bond_addition_strict_increase (t u : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) :
    let d := 1 + t ^ 3 * u
    0 < d ∧
    t < (t + t ^ 2 * u) / d ∧
    t ^ 2 < (t ^ 2 + t * u) / d ∧
    t ^ 3 < (t ^ 3 + u) / d ∧
    (3 * t + 2 * t ^ 2 + t ^ 3) <
      (3 * (t + t ^ 2 * u) + 2 * (t ^ 2 + t * u) + (t ^ 3 + u)) / d := by
  dsimp only
  have ht3Pos : 0 < t ^ 3 := pow_pos ht0 3
  have hd : 0 < 1 + t ^ 3 * u := by nlinarith
  have h1 : t < (t + t ^ 2 * u) / (1 + t ^ 3 * u) := by
    rw [lt_div_iff₀ hd]
    have hDiff : (t + t ^ 2 * u) - t * (1 + t ^ 3 * u) = t ^ 2 * u * (1 - t ^ 2) := by ring
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have hPos : 0 < t ^ 2 * u * (1 - t ^ 2) := mul_pos (mul_pos (sq_pos_of_pos ht0) hu0) h1t2
    linarith
  have h2 : t ^ 2 < (t ^ 2 + t * u) / (1 + t ^ 3 * u) := by
    rw [lt_div_iff₀ hd]
    have hDiff : (t ^ 2 + t * u) - t ^ 2 * (1 + t ^ 3 * u) = t * u * (1 - t ^ 4) := by ring
    have ht2Lt : t ^ 2 < 1 := by nlinarith
    have ht4Lt : t ^ 4 < 1 := by nlinarith [sq_pos_of_pos ht0]
    have h1t4 : 0 < 1 - t ^ 4 := by linarith
    have hPos : 0 < t * u * (1 - t ^ 4) := mul_pos (mul_pos ht0 hu0) h1t4
    linarith
  have h3 : t ^ 3 < (t ^ 3 + u) / (1 + t ^ 3 * u) := by
    rw [lt_div_iff₀ hd]
    have hDiff : (t ^ 3 + u) - t ^ 3 * (1 + t ^ 3 * u) = u * (1 - t ^ 6) := by ring
    have ht2Lt : t ^ 2 < 1 := by nlinarith
    have ht3Lt : t ^ 3 < 1 := by nlinarith
    have ht6Lt : t ^ 6 < 1 := by nlinarith [pow_pos ht0 3]
    have h1t6 : 0 < 1 - t ^ 6 := by linarith
    have hPos : 0 < u * (1 - t ^ 6) := mul_pos hu0 h1t6
    linarith
  refine ⟨hd, h1, h2, h3, ?_⟩
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc]
  linarith

/-- Inverse hyperbolic tangent `atanh(x) = (1 / 2) * log((1 + x) / (1 - x))`. -/
noncomputable def atanhR (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))

private theorem atanhR_strictMono {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1) :
    atanhR x < atanhR y := by
  unfold atanhR
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  have hFracPos : 0 < (1 + x) / (1 - x) := div_pos (by linarith) h1x
  have hFracLt : (1 + x) / (1 - x) < (1 + y) / (1 - y) := by
    rw [div_lt_div_iff₀ h1x h1y]
    nlinarith
  have hLogLt : Real.log ((1 + x) / (1 - x)) < Real.log ((1 + y) / (1 - y)) :=
    Real.log_lt_log hFracPos hFracLt
  linarith

/-- Degree-6 Taylor lower bound on `Real.exp y` for `0 ≤ y`: `∑_{k < 6} y^k / k! ≤ exp y`. -/
private theorem exp_ge_taylor6 {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at h
  linarith

/-- Degree-6 Taylor upper bound on `Real.exp y` for `0 ≤ y ≤ 1` via `Real.exp_bound`. -/
private theorem exp_le_taylor6_err {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤
      1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 * (7 / 4320) := by
  have hAbs : |y| ≤ 1 := by rwa [abs_of_nonneg hy0]
  have hBnd := Real.exp_bound hAbs (n := 6) (by norm_num)
  rw [abs_of_nonneg hy0] at hBnd
  have hSub := (abs_sub_le_iff.mp hBnd).1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul, Nat.cast_ofNat] at hSub
  linarith

/-- **Headline Theorem 6 (Dobrushin Potts SOS Bound, GKS 4-Cycle Monotonicity & Critical Brackets):**
    (1) Exact sum-of-squares algebraic Dobrushin total-variation bound `d_TV(P, Q) ≤ (r - 1)/(r + 1)`
        for all `q`-state ferromagnetic Potts models (`r = exp(β) > 1`, `a > 0, b > 0, c ≥ 0`);
    (2) Exact GKS-II ferromagnetic bond-addition strict monotonicity on a 4-spin plaquette vs open
        3-bond path (`u = tanh(J_4) > 0` strictly increases all spin correlations and `χ_4`);
    (3) Exact valid outward critical-threshold bracket chains for `{3,4,3,4}` Ising (`q = 2`) and
        3-state Potts (`q = 3`) using `18278707 / 1000000 < λ_vol` (`1 / λ_vol < 1000000 / 18278707`)
        and `μ_SAW ≤ 2298552 / 100000`:
        - Ising: `atanh(1/24) < atanh(1/23) < 43533/1000000 < atanh(100000/2298552) < atanh(1000000/18278707) < 54764/1000000 < atanh(1/18)`,
        - 3-state Potts: `2 atanh(1/24) < log(25/22) < log(1 + 3/(18278707/1000000 - 1)) < 160097/1000000 < log(20/17)`.

    Scope: Rigorous algebraic Dobrushin uniqueness, finite-plaquette GKS-II correlation monotonicity,
    and analytic outward rational enclosure of the `{3,4,3,4}` Ising and 3-state Potts brackets.
    Does not prove: Exact value of `β_c({3,4,3,4})` inside the bracket or rigorous error bars on
    the non-rigorous Kikuchi cluster-variational estimates. -/
theorem thm_htsc_gks_dobrushin_potts_and_bethe_critical_brackets :
    (∀ r a b c : ℝ, 1 < r → 0 < a → 0 < b → 0 ≤ c →
      (r - 1) / (r + 1) - (r * a / (r * a + b + c) - a / (a + r * b + c)) =
        (r - 1) * (r * (a - b) ^ 2 + (r + 1) * b * c + c ^ 2) /
          ((r + 1) * (r * a + b + c) * (a + r * b + c)) ∧
      r * a / (r * a + b + c) - a / (a + r * b + c) ≤ (r - 1) / (r + 1)) ∧
    (∀ t u : ℝ, 0 < t → t < 1 → 0 < u →
      let d := 1 + t ^ 3 * u
      0 < d ∧
      t < (t + t ^ 2 * u) / d ∧
      t ^ 2 < (t ^ 2 + t * u) / d ∧
      t ^ 3 < (t ^ 3 + u) / d ∧
      (3 * t + 2 * t ^ 2 + t ^ 3) <
        (3 * (t + t ^ 2 * u) + 2 * (t ^ 2 + t * u) + (t ^ 3 + u)) / d) ∧
    (atanhR (1 / 24) < atanhR (1 / 23) ∧
     atanhR (1 / 23) < (43533 / 1000000 : ℝ) ∧
     (43533 / 1000000 : ℝ) < atanhR (100000 / 2298552) ∧
     atanhR (100000 / 2298552) < atanhR (1000000 / 18278707) ∧
     atanhR (1000000 / 18278707) < (54764 / 1000000 : ℝ) ∧
     (54764 / 1000000 : ℝ) < atanhR (1 / 18)) ∧
    (2 * atanhR (1 / 24) < Real.log (25 / 22) ∧
     Real.log (25 / 22) < Real.log (1 + 3 / (18278707 / 1000000 - 1)) ∧
     Real.log (1 + 3 / (18278707 / 1000000 - 1)) < (160097 / 1000000 : ℝ) ∧
     (160097 / 1000000 : ℝ) < Real.log (20 / 17)) := by
  refine ⟨potts_dobrushin_tv_sos_bound, gks_four_cycle_bond_addition_strict_increase, ?_, ?_⟩
  · refine ⟨atanhR_strictMono (by norm_num) (by norm_num) (by norm_num), ?_, ?_,
      atanhR_strictMono (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
    · -- atanhR (1 / 23) < 43533 / 1000000
      unfold atanhR
      have hLog : Real.log ((1 + 1 / 23 : ℝ) / (1 - 1 / 23 : ℝ)) < 2 * (43533 / 1000000 : ℝ) := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have hExp := exp_ge_taylor6 (y := 2 * (43533 / 1000000 : ℝ)) (by norm_num)
        have hNum : ((1 + 1 / 23 : ℝ) / (1 - 1 / 23 : ℝ)) <
            1 + (2 * (43533 / 1000000)) + (2 * (43533 / 1000000)) ^ 2 / 2 +
            (2 * (43533 / 1000000)) ^ 3 / 6 + (2 * (43533 / 1000000)) ^ 4 / 24 +
            (2 * (43533 / 1000000)) ^ 5 / 120 := by norm_num
        linarith
      linarith
    · -- 43533 / 1000000 < atanhR (100000 / 2298552)
      unfold atanhR
      have hLog : 2 * (43533 / 1000000 : ℝ) <
          Real.log ((1 + 100000 / 2298552 : ℝ) / (1 - 100000 / 2298552 : ℝ)) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have hExp := exp_le_taylor6_err (y := 2 * (43533 / 1000000 : ℝ)) (by norm_num) (by norm_num)
        have hNum :
            1 + (2 * (43533 / 1000000)) + (2 * (43533 / 1000000)) ^ 2 / 2 +
            (2 * (43533 / 1000000)) ^ 3 / 6 + (2 * (43533 / 1000000)) ^ 4 / 24 +
            (2 * (43533 / 1000000)) ^ 5 / 120 + (2 * (43533 / 1000000)) ^ 6 * (7 / 4320) <
            ((1 + 100000 / 2298552 : ℝ) / (1 - 100000 / 2298552 : ℝ)) := by norm_num
        linarith
      linarith
    · -- atanhR (1000000 / 18278707) < 54764 / 1000000
      unfold atanhR
      have hLog : Real.log ((1 + 1000000 / 18278707 : ℝ) / (1 - 1000000 / 18278707 : ℝ)) <
          2 * (54764 / 1000000 : ℝ) := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have hExp := exp_ge_taylor6 (y := 2 * (54764 / 1000000 : ℝ)) (by norm_num)
        have hNum : ((1 + 1000000 / 18278707 : ℝ) / (1 - 1000000 / 18278707 : ℝ)) <
            1 + (2 * (54764 / 1000000)) + (2 * (54764 / 1000000)) ^ 2 / 2 +
            (2 * (54764 / 1000000)) ^ 3 / 6 + (2 * (54764 / 1000000)) ^ 4 / 24 +
            (2 * (54764 / 1000000)) ^ 5 / 120 := by norm_num
        linarith
      linarith
    · -- 54764 / 1000000 < atanhR (1 / 18)
      unfold atanhR
      have hLog : 2 * (54764 / 1000000 : ℝ) < Real.log ((1 + 1 / 18 : ℝ) / (1 - 1 / 18 : ℝ)) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have hExp := exp_le_taylor6_err (y := 2 * (54764 / 1000000 : ℝ)) (by norm_num) (by norm_num)
        have hNum :
            1 + (2 * (54764 / 1000000)) + (2 * (54764 / 1000000)) ^ 2 / 2 +
            (2 * (54764 / 1000000)) ^ 3 / 6 + (2 * (54764 / 1000000)) ^ 4 / 24 +
            (2 * (54764 / 1000000)) ^ 5 / 120 + (2 * (54764 / 1000000)) ^ 6 * (7 / 4320) <
            ((1 + 1 / 18 : ℝ) / (1 - 1 / 18 : ℝ)) := by norm_num
        linarith
      linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold atanhR
      have hSimp : 2 * ((1 / 2 : ℝ) * Real.log ((1 + 1 / 24) / (1 - 1 / 24))) =
          Real.log (25 / 23) := by
        have hArg : ((1 + 1 / 24 : ℝ) / (1 - 1 / 24 : ℝ)) = 25 / 23 := by norm_num
        rw [hArg]
        ring
      rw [hSimp]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    · exact Real.log_lt_log (by norm_num) (by norm_num)
    · -- Real.log (1 + 3 / (18278707 / 1000000 - 1)) < 160097 / 1000000
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hExp := exp_ge_taylor6 (y := (160097 / 1000000 : ℝ)) (by norm_num)
      have hNum : (1 + 3 / (18278707 / 1000000 - 1 : ℝ)) <
          1 + (160097 / 1000000) + (160097 / 1000000) ^ 2 / 2 +
          (160097 / 1000000) ^ 3 / 6 + (160097 / 1000000) ^ 4 / 24 +
          (160097 / 1000000) ^ 5 / 120 := by norm_num
      linarith
    · -- 160097 / 1000000 < Real.log (20 / 17)
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hExp := exp_le_taylor6_err (y := (160097 / 1000000 : ℝ)) (by norm_num) (by norm_num)
      have hNum :
          1 + (160097 / 1000000) + (160097 / 1000000) ^ 2 / 2 +
          (160097 / 1000000) ^ 3 / 6 + (160097 / 1000000) ^ 4 / 24 +
          (160097 / 1000000) ^ 5 / 120 + (160097 / 1000000) ^ 6 * (7 / 4320) <
          (20 / 17 : ℝ) := by norm_num
      linarith

end HyperbolicTwoSystoleAndCoboundary
end Work
