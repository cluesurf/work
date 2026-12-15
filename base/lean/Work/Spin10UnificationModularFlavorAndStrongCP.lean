module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Work.Base.RealAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Supersymmetric `Spin(10)` Threshold Unification, Off-Cusp `A_4` Modular Flavor,
  Radiative Strong-CP Sequestration, and `Z_3 × 2T` Inelastic Dark Matter

Six constructive algebraic, representation-theoretic, real-analytic, and kinematic theorems
spanning four coupled sectors of non-supersymmetric `Spin(10)` grand unification:

1. `Work.Spin10UnificationModularFlavorAndStrongCP.thm_spin10_unification_determinant_and_chain_obstructions`:
   First-principles rational Machacek-Vaughn 1-loop gauge slopes for the Standard Model and
   all ten non-supersymmetric `Spin(10)` two-step breaking chains, exact single-step slope
   ratio `B_SM = 115 / 218` and PDG mismatch `Δ_3(t_12) < -5.45`, exact two-step determinant
   criterion `Δt > 0 ↔ D(b̃) > 0`, negative-determinant no-go for `G_3211` (`-23 / 15`) and
   minimal Flipped `SU(5) × U(1)_X` (`-989 / 15`), and exact `d = 6` gauge proton-decay
   Super-Kamiokande exclusion bound (`τ_p < 2.4 × 10^{34}` yr for `M_U ≤ 3.6 × 10^{15}` GeV,
   `α_U⁻¹ ≤ 46`, `A_SL, A_SR ≥ 2.2`).
2. `Work.Spin10UnificationModularFlavorAndStrongCP.thm_a4_syzygy_cayley_lock_and_gcp_jarlskog_vanishing`:
   Exact orthonormal `ρ(ST)`-eigenbasis `U_ST` around `τ = ω`, exact weight-2 syzygy
   invariance `Y_2^2 + 2 Y_1 Y_3 = 0 ↔ Ỹ_1^2 + 2 Ỹ_0 Ỹ_2 = 0`, formal Cayley expansion locks
   `c_2 = -c_1^2 / (2 c_0)`, `c_{2,5} = -c_1 c_{1,4} / c_0 + c_1^2 c_{0,3} / (2 c_0^2)`,
   `c_{2,5} = 0 ↔ 2 c_0 c_{1,4} = c_1 c_{0,3}`, exact weight-4 ratio identity `|κ_4| = 2 |c_1 / c_0|`,
   exact leading-order generalized-CP CKM phase cancellation (`J_CP = 0` for real superpotential
   couplings), and exact single-modulus linear-weight tension (`|ξ| / |ξ_lep| > 13.1`).
3. `Work.Spin10UnificationModularFlavorAndStrongCP.thm_a4_self_dual_neutrino_spectrum_and_seesaw_dichotomy`:
   Universal determinant identity `det M_ν(Y) = -2 Y_1^(6)(Y)` over any commutative ring,
   exact self-dual `τ = i` syzygy, tracelessness, null vector `(1, 1 + √3, -(2 + √3))`, and
   characteristic polynomial `λ (λ - 3(√3 - 1)) (λ + 3(√3 - 1))`, plus the exact
   Weinberg-versus-Type-I-seesaw ordering inversion dichotomy (`r_NO^W > 3 / 5` vs
   `r_NO^ss < 9 / 250`).
4. `Work.Spin10UnificationModularFlavorAndStrongCP.thm_nelson_barr_yukawa_cancellation_and_radiative_ceiling`:
   Arbitrary-dimension block-triangular determinant factorization (`Im det M_d = 0`), exact
   block inverse, first-order radiative trace identity with exact `m_d⁻¹ m_d = I` Yukawa
   cancellation, analytic bounds `1 / (2 + x) ≤ I_1(x) < 1` on the Passarino-Veltman 1-loop
   function `I_1(x) = (1 - x + x ln x) / (1 - x)^2` for all `x > 0`, and the resulting
   universal 1-loop portal ceiling (`|λ_{HΣ}| < 8 × 10^{-8}` at benchmark vs `> 10^4×`
   violation at `|λ_{HΣ}| ≥ 10^{-3}`).
5. `Work.Spin10UnificationModularFlavorAndStrongCP.thm_higgs_threshold_matching_and_scalar_sequestration_no_go`:
   Exact completing-the-square Higgs-portal threshold matching `Δλ_H = λ_{HS}^2 / (4 λ_S) ≥ 0`
   and vacuum boundedness, coupled with the cross-pillar scalar-sequestration incompatibility
   no-go proving no single scalar field can satisfy both the Nelson-Barr nEDM ceiling and
   the 2-loop electroweak vacuum stabilization threshold (`> 10^{11}×` gap at `λ_Σ ≥ 10^{-2}`).
6. `Work.Spin10UnificationModularFlavorAndStrongCP.thm_2t_spinor_stability_majorana_inelastic_cutoff`:
   Exact all-orders stability of `2T`-spinor states under central involution parity
   `z = -1 ∈ Z(2T)`, exact Majorana vector-current vanishing and off-diagonal inelastic
   `Z`-coupling form plus equal-mixture doublet axial cancellation, and the exact
   non-relativistic Xenon-131 inelastic kinematic threshold (`δm_kin < 377` keV for
   `m_χ ≤ 1150` GeV and `v_max = 782` km/s, so `δm ≥ 400` keV eliminates tree-level
   `Z`-exchange across the entire Galactic halo).

Does not prove: Zero-input algebraic derivations of `α_em(M_Z)`, `sin^2 θ_W`, `α_s(M_Z)`, or
`v = 246.22` GeV; dynamical modulus stabilization of `τ`; UV-completion mechanisms generating
tiny `|λ_{HΣ}|`; non-degenerate heavy GUT threshold splittings; or floating-point 2-loop RK4
and Boltzmann freeze-out integrals (which are verified deterministically by the companion
Rust suite).
-/

set_option autoImplicit false

@[expose] public section

namespace Work
namespace Spin10UnificationModularFlavorAndStrongCP

open scoped Matrix
open Work.Base.RealAnalysis

/-! ## Section 1: Non-SUSY `Spin(10)` 1-Loop Determinants and Chain Obstructions -/

/-- Exact rational `SU(N)` representation invariants `(dim, T(R))` for standard irreps. -/
inductive SuRep where
  | singlet
  | fund
  | afund
  | adj
  | sym2
  | asym2
  deriving DecidableEq

/-- Exact dimension `dim(R)` of an `SU(N)` representation over `ℚ`. -/
def suDim (n : ℕ) : SuRep → ℚ
  | .singlet => 1
  | .fund    => n
  | .afund   => n
  | .adj     => (n : ℚ) * n - 1
  | .sym2    => (n : ℚ) * (n + 1) / 2
  | .asym2   => (n : ℚ) * (n - 1) / 2

/-- Exact Dynkin index `T(R)` of an `SU(N)` representation over `ℚ`. -/
def suIndex (n : ℕ) : SuRep → ℚ
  | .singlet => 0
  | .fund    => 1 / 2
  | .afund   => 1 / 2
  | .adj     => n
  | .sym2    => ((n : ℚ) + 2) / 2
  | .asym2   => ((n : ℚ) - 2) / 2

/-- Gauge factor specification: either `SU(N)` or `U(1)` with exact squared normalization `s^2`. -/
inductive GaugeFactor where
  | su (n : ℕ)
  | u1 (scaleSq : ℚ)

/-- Representation label for a single gauge factor. -/
inductive FactorRep where
  | su (r : SuRep)
  | u1 (q : ℚ)

/-- Exact dimension and Dynkin index for one gauge factor. -/
def factorDimIndex : GaugeFactor → FactorRep → ℚ × ℚ
  | .su n, .su r       => (suDim n r, suIndex n r)
  | .u1 s2, .u1 q      => (1, s2 * q * q)
  | _, _               => (1, 0)

/-- Quadratic Casimir `C_2(G_a)` of a gauge factor (`N` for `SU(N)`, `0` for `U(1)`). -/
def factorC2 : GaugeFactor → ℚ
  | .su n => n
  | .u1 _ => 0

/-- Structural list indexing with default fallback (kernel-reducible). -/
def listAt {α : Type*} : List α → ℕ → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listAt xs n d

/-- Product of dimensions of all factors except index `skip` (kernel-reducible). -/
def prodOtherDimsAux : List ℚ → ℕ → ℕ → ℚ
  | [], _, _ => 1
  | x :: xs, idx, skip =>
      (if idx = skip then 1 else x) * prodOtherDimsAux xs (idx + 1) skip

def prodOtherDims (dims : List ℚ) (skip : ℕ) : ℚ :=
  prodOtherDimsAux dims 0 skip

/-- First-principles Machacek-Vaughn 1-loop gauge beta coefficient `b_a` for factor `a`
    given gauge factors, Weyl fermions `(mult, reps)`, complex scalars, and real scalars. -/
def mvBeta1At (groups : List GaugeFactor)
    (weyls complexScalars realScalars : List (ℕ × List FactorRep)) (a : ℕ) : ℚ :=
  let c2g : ℚ := factorC2 (listAt groups a (.u1 0))
  let contrib (coeff : ℚ) (species : List (ℕ × List FactorRep)) : ℚ :=
    species.foldl (fun acc item =>
      let pairs := List.zipWith factorDimIndex groups item.2
      let dims := pairs.map Prod.fst
      let tA : ℚ := (listAt pairs a (1, 0)).2
      acc + coeff * (item.1 : ℚ) * tA * prodOtherDims dims a) 0
  (-(11 / 3 : ℚ) * c2g)
    + contrib (2 / 3) weyls
    + contrib (1 / 3) complexScalars
    + contrib (1 / 6) realScalars

/-- Exact rational 1-loop beta vector `[b_0, ..., b_{k-1}]`. -/
def mvBeta1 (groups : List GaugeFactor)
    (weyls complexScalars realScalars : List (ℕ × List FactorRep)) : List ℚ :=
  (List.range groups.length).map (mvBeta1At groups weyls complexScalars realScalars)

/-- Standard Model gauge group `U(1)_Y (3/5) × SU(2)_L × SU(3)_C` and matter content. -/
def smGroups : List GaugeFactor := [.u1 (3 / 5), .su 2, .su 3]

def smWeyls : List (ℕ × List FactorRep) :=
  [ (3, [.u1 (1 / 6),  .su .fund,    .su .fund]),
    (3, [.u1 (-2 / 3), .su .singlet, .su .afund]),
    (3, [.u1 (1 / 3),  .su .singlet, .su .afund]),
    (3, [.u1 (-1 / 2), .su .fund,    .su .singlet]),
    (3, [.u1 1,        .su .singlet, .su .singlet]) ]

def smScalars : List (ℕ × List FactorRep) :=
  [ (1, [.u1 (1 / 2), .su .fund, .su .singlet]) ]

/-- Exact SM 1-loop slopes derived from first principles. -/
def bSM : List ℚ := mvBeta1 smGroups smWeyls smScalars []

/-- Exact Pati-Salam `G_422 = SU(4)_C × SU(2)_L × SU(2)_R` gauge group and 3-generation `16_F`. -/
def g422Groups : List GaugeFactor := [.su 4, .su 2, .su 2]

def g422Weyls : List (ℕ × List FactorRep) :=
  [ (3, [.su .fund,  .su .fund,    .su .singlet]),
    (3, [.su .afund, .su .singlet, .su .fund]) ]

/-- Exact Left-Right `G_3221 = U(1)_{B-L} (3/8) × SU(2)_L × SU(2)_R × SU(3)_C` and `16_F`. -/
def g3221Groups : List GaugeFactor := [.u1 (3 / 8), .su 2, .su 2, .su 3]

def g3221Weyls : List (ℕ × List FactorRep) :=
  [ (3, [.u1 (1 / 3),  .su .fund,    .su .singlet, .su .fund]),
    (3, [.u1 (-1 / 3), .su .singlet, .su .fund,    .su .afund]),
    (3, [.u1 (-1),     .su .fund,    .su .singlet, .su .singlet]),
    (3, [.u1 1,        .su .singlet, .su .fund,    .su .singlet]) ]

/-- Exact `G_3211 = U(1)_{B-L} (3/8) × U(1)_R (1) × SU(2)_L × SU(3)_C` and `16_F`. -/
def g3211Groups : List GaugeFactor := [.u1 (3 / 8), .u1 1, .su 2, .su 3]

def g3211Weyls : List (ℕ × List FactorRep) :=
  [ (3, [.u1 (1 / 3),  .u1 0,        .su .fund,    .su .fund]),
    (3, [.u1 (-1 / 3), .u1 (1 / 2),  .su .singlet, .su .afund]),
    (3, [.u1 (-1 / 3), .u1 (-1 / 2), .su .singlet, .su .afund]),
    (3, [.u1 (-1),     .u1 0,        .su .fund,    .su .singlet]),
    (3, [.u1 1,        .u1 (1 / 2),  .su .singlet, .su .singlet]),
    (3, [.u1 1,        .u1 (-1 / 2), .su .singlet, .su .singlet]) ]

/-- Exact Flipped `SU(5) × U(1)_X (1/40)` and 3-generation `16_F = 10_1 + 5bar_{-3} + 1_5`. -/
def fsu5Groups : List GaugeFactor := [.u1 (1 / 40), .su 5]

def fsu5Weyls : List (ℕ × List FactorRep) :=
  [ (3, [.u1 1,    .su .asym2]),
    (3, [.u1 (-3), .su .afund]),
    (3, [.u1 5,    .su .singlet]) ]

/-- Exact 1-loop beta vectors for all nine non-SUSY `Spin(10)` intermediate chains. -/
def bG422Real10 : List ℚ :=
  mvBeta1 g422Groups g422Weyls
    [(1, [.su .sym2, .su .singlet, .su .adj])]
    [(1, [.su .singlet, .su .fund, .su .fund])]

def bG422Cplx10 : List ℚ :=
  mvBeta1 g422Groups g422Weyls
    [(1, [.su .singlet, .su .fund, .su .fund]), (1, [.su .sym2, .su .singlet, .su .adj])] []

def bG422Doublet : List ℚ :=
  mvBeta1 g422Groups g422Weyls
    [(1, [.su .fund, .su .singlet, .su .fund])]
    [(1, [.su .singlet, .su .fund, .su .fund])]

def bG422DReal10 : List ℚ :=
  mvBeta1 g422Groups g422Weyls
    [(1, [.su .sym2, .su .adj, .su .singlet]), (1, [.su .sym2, .su .singlet, .su .adj])]
    [(1, [.su .singlet, .su .fund, .su .fund])]

def bG422DCplx10 : List ℚ :=
  mvBeta1 g422Groups g422Weyls
    [(1, [.su .singlet, .su .fund, .su .fund]),
     (1, [.su .sym2, .su .adj, .su .singlet]),
     (1, [.su .sym2, .su .singlet, .su .adj])] []

def bG3221Real10 : List ℚ :=
  mvBeta1 g3221Groups g3221Weyls
    [(1, [.u1 2, .su .singlet, .su .adj, .su .singlet])]
    [(1, [.u1 0, .su .fund, .su .fund, .su .singlet])]

def bG3221Cplx10 : List ℚ :=
  mvBeta1 g3221Groups g3221Weyls
    [(1, [.u1 0, .su .fund, .su .fund, .su .singlet]),
     (1, [.u1 2, .su .singlet, .su .adj, .su .singlet])] []

def bG3221DReal10 : List ℚ :=
  mvBeta1 g3221Groups g3221Weyls
    [(1, [.u1 2, .su .adj, .su .singlet, .su .singlet]),
     (1, [.u1 2, .su .singlet, .su .adj, .su .singlet])]
    [(1, [.u1 0, .su .fund, .su .fund, .su .singlet])]

def bG3211 : List ℚ :=
  mvBeta1 g3211Groups g3211Weyls
    [(1, [.u1 0,    .u1 (1 / 2), .su .fund,    .su .singlet]),
     (1, [.u1 (-2), .u1 1,       .su .singlet, .su .singlet])] []

def bFlippedSU5 : List ℚ :=
  mvBeta1 fsu5Groups fsu5Weyls
    [(1, [.u1 (-2), .su .fund]), (1, [.u1 1, .su .asym2])] []

/-- Project an intermediate 1-loop beta vector onto the three SM couplings via matching matrix `C`. -/
def projectBeta (C : List (List ℚ)) (b : List ℚ) : ℚ × ℚ × ℚ :=
  let dot (row : List ℚ) : ℚ := (List.zipWith (· * ·) row b).foldl (· + ·) 0
  (dot (listAt C 0 []), dot (listAt C 1 []), dot (listAt C 2 []))

def matC422 : List (List ℚ) := [[2 / 5, 0, 3 / 5], [0, 1, 0], [1, 0, 0]]
def matC3221 : List (List ℚ) := [[2 / 5, 0, 3 / 5, 0], [0, 1, 0, 0], [0, 0, 0, 1]]
def matC3211 : List (List ℚ) := [[2 / 5, 3 / 5, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
def matCFsu5 : List (List ℚ) := [[24 / 25, 1 / 25], [0, 1], [0, 1]]

/-- Exact 1-loop two-step unification determinant `D(b̃) = (b₁ - b₂)(b̃₂ - b̃₃) - (b₂ - b₃)(b̃₁ - b̃₂)`
    over `ℚ` for SM slopes `(b₁, b₂, b₃) = (41/10, -19/6, -7)`. -/
def twoStepDetQ (bt : ℚ × ℚ × ℚ) : ℚ :=
  let b1 : ℚ := 41 / 10
  let b2 : ℚ := -19 / 6
  let b3 : ℚ := -7
  (b1 - b2) * (bt.2.1 - bt.2.2) - (b2 - b3) * (bt.1 - bt.2.1)

/-- Exact 1-loop two-step unification determinant over `ℝ`. -/
noncomputable def twoStepDetR (bt1 bt2 bt3 : ℝ) : ℝ :=
  let b1 : ℝ := 41 / 10
  let b2 : ℝ := -19 / 6
  let b3 : ℝ := -7
  (b1 - b2) * (bt2 - bt3) - (b2 - b3) * (bt1 - bt2)

/-- Exact `d = 6` `Spin(10)` gauge proton decay width `Γ(p → e^+ π^0)` in GeV
    with PDG/lattice inputs `m_p = 0.938272`, `m_π = 0.134977`, `V_ud = 0.97373`,
    `A_L = 1.247`, `|W_0| = 0.131 GeV^2`. -/
noncomputable def spin10ProtonWidth (mU aUInv aSL aSR : ℝ) : ℝ :=
  let mp : ℝ := 938272 / 1000000
  let mpi : ℝ := 134977 / 1000000
  let vud : ℝ := 97373 / 100000
  let aL : ℝ := 1247 / 1000
  let w0 : ℝ := 131 / 1000
  let kin : ℝ := (mp / (32 * Real.pi)) * (1 - (mpi / mp) ^ 2) ^ 2
  let ampSq : ℝ := (2 * Real.pi / (aUInv * mU ^ 2)) ^ 2
  let had : ℝ := (aL * w0) ^ 2
  let ang : ℝ := (aSR ^ 2 + aSL ^ 2) * (1 + vud ^ 2) ^ 2
  kin * ampSq * had * ang

/-- Exact `ℏ` in `GeV · yr` (`6.582119569e-25 / 3.15576e7 < 2.0858e-32`). -/
noncomputable def hbarGeVYrUpper : ℝ := 20858 / 10 ^ 36

/-- **Headline Theorem 1 (`Spin(10)` Unification Determinant and Chain Obstructions).**
    Certifies first-principles Machacek-Vaughn 1-loop slopes, the exact SM mismatch
    `B_SM = 115 / 218` and `Δ_3(t_12) < -5.45`, the exact two-step determinant sign
    criterion `Δt > 0 ↔ D(b̃) > 0`, exact rational determinants for all ten chains
    (including negative-determinant no-go for `G_3211` and Flipped `SU(5)`), and the
    Super-Kamiokande `d = 6` proton-decay exclusion bound. -/
theorem thm_spin10_unification_determinant_and_chain_obstructions :
    -- (1) Exact first-principles Machacek-Vaughn SM 1-loop slopes and exact B_SM = 115/218
    bSM = [41 / 10, -19 / 6, -7] ∧
    ((( -19 / 6 : ℚ) - (-7)) / ((41 / 10) - (-19 / 6)) = 115 / 218) ∧
    -- (2) Exact single-step unification residual identity and unconditional PDG failure
    (∀ a1 a2 a3 : ℝ,
      let b1 : ℝ := 41 / 10
      let b2 : ℝ := -19 / 6
      let b3 : ℝ := -7
      let t12 : ℝ := 2 * Real.pi * (a1 - a2) / (b1 - b2)
      let a1_t12 := a1 - b1 / (2 * Real.pi) * t12
      let a2_t12 := a2 - b2 / (2 * Real.pi) * t12
      let a3_t12 := a3 - b3 / (2 * Real.pi) * t12
      a1_t12 = a2_t12 ∧
      a3_t12 - a1_t12 = (a3 - a2) + (115 / 218 : ℝ) * (a1 - a2)) ∧
    (∀ a1 a2 a3 : ℝ,
      5901 / 100 ≤ a1 → a1 ≤ 5903 / 100 →
      2958 / 100 ≤ a2 → a2 ≤ 2959 / 100 →
      840 / 100 ≤ a3 → a3 ≤ 855 / 100 →
      (a3 - a2) + (115 / 218 : ℝ) * (a1 - a2) < -(545 / 100 : ℝ)) ∧
    -- (3) Exact 2x2 two-step linear system solution & physical hierarchy criterion Δt > 0 ↔ D > 0
    (∀ a1 a2 a3 bt1 bt2 bt3 : ℝ,
      let D := twoStepDetR bt1 bt2 bt3
      D ≠ 0 →
      let b1 : ℝ := 41 / 10
      let b2 : ℝ := -19 / 6
      let b3 : ℝ := -7
      let tI := 2 * Real.pi / D * ((bt2 - bt3) * (a1 - a2) - (bt1 - bt2) * (a2 - a3))
      let dt := 2 * Real.pi / D * ((b1 - b2) * (a2 - a3) - (b2 - b3) * (a1 - a2))
      ((b1 - b2) * tI + (bt1 - bt2) * dt = 2 * Real.pi * (a1 - a2)) ∧
      ((b2 - b3) * tI + (bt2 - bt3) * dt = 2 * Real.pi * (a2 - a3)) ∧
      ((5901 / 100 ≤ a1 ∧ a1 ≤ 5903 / 100 ∧
        2958 / 100 ≤ a2 ∧ a2 ≤ 2959 / 100 ∧
        840 / 100 ≤ a3 ∧ a3 ≤ 855 / 100) → (0 < dt ↔ 0 < D))) ∧
    -- (4) Exact rational determinants across all ten Spin(10) chains (positive vs negative no-go)
    (twoStepDetQ (projectBeta matC422 bG422Real10) = 364 / 15 ∧
     twoStepDetQ (projectBeta matC422 bG422Cplx10) = 386 / 15 ∧
     twoStepDetQ (projectBeta matC422 bG422Doublet) = 923 / 15 ∧
     twoStepDetQ (projectBeta matC422 bG422DReal10) = 1078 / 15 ∧
     twoStepDetQ (projectBeta matC422 bG422DCplx10) = 220 / 3 ∧
     twoStepDetQ (projectBeta matC3221 bG3221Real10) = 391 / 30 ∧
     twoStepDetQ (projectBeta matC3221 bG3221Cplx10) = 29 / 2 ∧
     twoStepDetQ (projectBeta matC3221 bG3221DReal10) = 272 / 15 ∧
     twoStepDetQ (projectBeta matC3211 bG3211) = -(23 / 15) ∧
     twoStepDetQ (projectBeta matCFsu5 bFlippedSU5) = -(989 / 15)) ∧
    -- (5) Super-Kamiokande d = 6 proton-decay exclusion for M_U ≤ 3.6 × 10^{15} GeV, α_U⁻¹ ≤ 46
    (∀ mU aUInv aSL aSR : ℝ,
      0 < mU → mU ≤ 36 * 10 ^ 14 →
      0 < aUInv → aUInv ≤ 46 →
      22 / 10 ≤ aSL → 22 / 10 ≤ aSR →
      hbarGeVYrUpper / spin10ProtonWidth mU aUInv aSL aSR < 24 * 10 ^ 33) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bSM, mvBeta1, mvBeta1At, smGroups, smWeyls, smScalars, factorC2, factorDimIndex,
      suDim, suIndex, prodOtherDims, prodOtherDimsAux, listAt, List.range_succ]
    norm_num
  · norm_num
  · intro a1 a2 a3
    have hPi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    constructor
    · field_simp [hPi]; ring
    · field_simp [hPi]; ring
  · intro a1 a2 a3 ha1lo ha1hi ha2lo ha2hi ha3lo ha3hi
    linarith
  · intro a1 a2 a3 bt1 bt2 bt3 D hD b1 b2 b3 tI dt
    refine ⟨?_, ?_, ?_⟩
    · have hDdef : D = (b1 - b2) * (bt2 - bt3) - (b2 - b3) * (bt1 - bt2) := rfl
      dsimp only [tI, dt]
      field_simp [hD]
      rw [hDdef]
      ring
    · have hDdef : D = (b1 - b2) * (bt2 - bt3) - (b2 - b3) * (bt1 - bt2) := rfl
      dsimp only [tI, dt]
      field_simp [hD]
      rw [hDdef]
      ring
    · rintro ⟨ha1lo, ha1hi, ha2lo, ha2hi, ha3lo, ha3hi⟩
      have hNum : (0 : ℝ) < (b1 - b2) * (a2 - a3) - (b2 - b3) * (a1 - a2) := by
        dsimp only [b1, b2, b3]; linarith
      have hPi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
      have hProd : (0 : ℝ) < 2 * Real.pi * ((b1 - b2) * (a2 - a3) - (b2 - b3) * (a1 - a2)) :=
        mul_pos hPi hNum
      have hEq : dt = (2 * Real.pi * ((b1 - b2) * (a2 - a3) - (b2 - b3) * (a1 - a2))) / D := by
        dsimp only [dt]; ring
      rw [hEq, div_pos_iff_of_pos_left hProd]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [twoStepDetQ, projectBeta, matC422, matC3221, matC3211, matCFsu5,
        bG422Real10, bG422Cplx10, bG422Doublet, bG422DReal10, bG422DCplx10,
        bG3221Real10, bG3221Cplx10, bG3221DReal10, bG3211, bFlippedSU5,
        g422Groups, g422Weyls, g3221Groups, g3221Weyls, g3211Groups, g3211Weyls,
        fsu5Groups, fsu5Weyls, mvBeta1, mvBeta1At, factorC2, factorDimIndex,
        suDim, suIndex, prodOtherDims, prodOtherDimsAux, listAt, List.range_succ]
      norm_num
  · intro mU aUInv aSL aSR hmUpos hmUle haUpos haUle haSL haSR
    have hPiLo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hPiPos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hPiNe : Real.pi ≠ 0 := ne_of_gt hPiPos
    have hMNe : mU ≠ 0 := ne_of_gt hmUpos
    have hANe : aUInv ≠ 0 := ne_of_gt haUpos
    have hAng : (367 / 10 : ℝ) < (aSR ^ 2 + aSL ^ 2) * (1 + (97373 / 100000 : ℝ) ^ 2) ^ 2 := by
      have hSq : (968 / 100 : ℝ) ≤ aSR ^ 2 + aSL ^ 2 := by nlinarith
      nlinarith
    have hKin : (895 / 100000 : ℝ) * (31415 / 10000) <
        ((938272 / 1000000 : ℝ) / 32) * (1 - ((134977 / 1000000 : ℝ) / (938272 / 1000000)) ^ 2) ^ 2 * 4 * Real.pi := by
      nlinarith
    have hWsimp :
        spin10ProtonWidth mU aUInv aSL aSR =
          (((938272 / 1000000 : ℝ) / 32) * (1 - ((134977 / 1000000 : ℝ) / (938272 / 1000000)) ^ 2) ^ 2 *
            4 * Real.pi * ((1247 / 1000 : ℝ) * (131 / 1000)) ^ 2 *
            ((aSR ^ 2 + aSL ^ 2) * (1 + (97373 / 100000 : ℝ) ^ 2) ^ 2)) /
          (aUInv ^ 2 * mU ^ 4) := by
      unfold spin10ProtonWidth
      field_simp [hPiNe, hMNe, hANe]
      ring
    have hNumLo : (345 / 1000 : ℝ) <
        ((938272 / 1000000 : ℝ) / 32) * (1 - ((134977 / 1000000 : ℝ) / (938272 / 1000000)) ^ 2) ^ 2 *
        4 * Real.pi * ((1247 / 1000 : ℝ) * (131 / 1000)) ^ 2 *
        ((aSR ^ 2 + aSL ^ 2) * (1 + (97373 / 100000 : ℝ) ^ 2) ^ 2) := by
      have hHad : (2668 / 100000 : ℝ) < ((1247 / 1000 : ℝ) * (131 / 1000)) ^ 2 := by norm_num
      have hP1 : (895 / 100000 : ℝ) * (31415 / 10000) * (2668 / 100000) <
          ((938272 / 1000000 : ℝ) / 32) * (1 - ((134977 / 1000000 : ℝ) / (938272 / 1000000)) ^ 2) ^ 2 *
          4 * Real.pi * ((1247 / 1000 : ℝ) * (131 / 1000)) ^ 2 := by
        nlinarith
      nlinarith
    have hDenPos : (0 : ℝ) < aUInv ^ 2 * mU ^ 4 := by positivity
    have hDenLe : aUInv ^ 2 * mU ^ 4 ≤ (46 : ℝ) ^ 2 * (36 * 10 ^ 14) ^ 4 := by
      have hA2 : aUInv ^ 2 ≤ 46 ^ 2 := by nlinarith
      have hM4 : mU ^ 4 ≤ (36 * 10 ^ 14 : ℝ) ^ 4 := pow4_le_pow4 (le_of_lt hmUpos) hmUle
      exact mul_le_mul hA2 hM4 (by positivity) (by positivity)
    have hWPos : (0 : ℝ) < spin10ProtonWidth mU aUInv aSL aSR := by
      rw [hWsimp]
      exact div_pos (by linarith) hDenPos
    rw [div_lt_iff₀ hWPos]
    have hWGe : (345 / 1000 : ℝ) / ((46 : ℝ) ^ 2 * (36 * 10 ^ 14) ^ 4) <
        spin10ProtonWidth mU aUInv aSL aSR := by
      rw [hWsimp]
      have h1 : (345 / 1000 : ℝ) / ((46 : ℝ) ^ 2 * (36 * 10 ^ 14) ^ 4) ≤
          (345 / 1000 : ℝ) / (aUInv ^ 2 * mU ^ 4) :=
        div_le_div_of_nonneg_left (by norm_num) hDenPos hDenLe
      have h2 : (345 / 1000 : ℝ) / (aUInv ^ 2 * mU ^ 4) <
          (((938272 / 1000000 : ℝ) / 32) * (1 - ((134977 / 1000000 : ℝ) / (938272 / 1000000)) ^ 2) ^ 2 *
            4 * Real.pi * ((1247 / 1000 : ℝ) * (131 / 1000)) ^ 2 *
            ((aSR ^ 2 + aSL ^ 2) * (1 + (97373 / 100000 : ℝ) ^ 2) ^ 2)) / (aUInv ^ 2 * mU ^ 4) :=
        div_lt_div_of_pos_right hNumLo hDenPos
      linarith
    have hTarget : hbarGeVYrUpper <
        24 * 10 ^ 33 * ((345 / 1000 : ℝ) / ((46 : ℝ) ^ 2 * (36 * 10 ^ 14) ^ 4)) := by
      unfold hbarGeVYrUpper
      norm_num
    nlinarith

/-! ## Section 2: Syzygy-Locked Off-Cusp `A_4` Cayley Expansion and Generalized-CP Cancellation -/

/-- Primitive cube root of unity `ω = -1/2 + i √3 / 2 ∈ ℂ`. -/
noncomputable def omegaC : ℂ :=
  ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

private theorem omegaC_sq : omegaC ^ 2 = ((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  unfold omegaC
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [pow_two, Complex.mul_im, Complex.add_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_re]
    ring

private theorem omegaC_poly : omegaC ^ 2 + omegaC + 1 = 0 := by
  rw [omegaC_sq]; unfold omegaC; push_cast; ring

private theorem omegaC_cube : omegaC ^ 3 = 1 := by
  have h : omegaC ^ 3 - 1 = (omegaC - 1) * (omegaC ^ 2 + omegaC + 1) := by ring
  rw [omegaC_poly, mul_zero] at h
  exact sub_eq_zero.mp h

private theorem omegaC_conj : starRingEnd ℂ omegaC = omegaC ^ 2 := by
  rw [omegaC_sq]; unfold omegaC
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem omegaC_sq_conj : starRingEnd ℂ (omegaC ^ 2) = omegaC := by
  rw [map_pow, omegaC_conj]
  calc (omegaC ^ 2) ^ 2 = omegaC ^ 3 * omegaC := by ring
    _ = omegaC := by rw [omegaC_cube, one_mul]

private theorem norm_omegaC : ‖omegaC‖ = 1 := by
  have hPow : ‖omegaC‖ ^ 3 = 1 := by
    rw [← norm_pow, omegaC_cube, norm_one]
  have hNonneg : 0 ≤ ‖omegaC‖ := norm_nonneg omegaC
  nlinarith [sq_nonneg (‖omegaC‖ - 1)]

/-- Standard Altarelli-Feruglio `A_4` triplet generators `S`, `T`, and `ST`. -/
noncomputable def a4MatS : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-1 / 3 : ℂ), (2 / 3 : ℂ), (2 / 3 : ℂ);
     (2 / 3 : ℂ), (-1 / 3 : ℂ), (2 / 3 : ℂ);
     (2 / 3 : ℂ), (2 / 3 : ℂ), (-1 / 3 : ℂ)]

noncomputable def a4MatT : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0;
     0, omegaC, 0;
     0, 0, omegaC ^ 2]

noncomputable def a4MatST : Matrix (Fin 3) (Fin 3) ℂ := a4MatS * a4MatT

/-- Explicit unitary `ρ(ST)`-eigenbasis matrix `U_ST` with columns `(v_{ω^2}, v_ω, v_1)`. -/
noncomputable def a4MatUST : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(2 / 3 : ℂ),           (2 / 3 : ℂ),            (-1 / 3 : ℂ);
     (2 / 3 : ℂ) * omegaC,  (-1 / 3 : ℂ) * omegaC,  (2 / 3 : ℂ) * omegaC;
     (-1 / 3 : ℂ) * omegaC ^ 2, (2 / 3 : ℂ) * omegaC ^ 2, (2 / 3 : ℂ) * omegaC ^ 2]

/-- Weight-2 `A_4` quadratic syzygy `Y_2^2 + 2 Y_1 Y_3` (0-indexed: `y 1 ^ 2 + 2 * y 0 * y 2`). -/
def a4Syzygy (y : Fin 3 → ℂ) : ℂ := y 1 ^ 2 + 2 * y 0 * y 2

/-- Weight-4 `A_4` singlet `Y_1^{(4)} = Y_1^2 + 2 Y_2 Y_3`. -/
def a4Weight4Singlet1 (y : Fin 3 → ℂ) : ℂ := y 0 ^ 2 + 2 * y 1 * y 2

/-- Weight-4 `A_4` singlet `Y_{1'}^{(4)} = Y_3^2 + 2 Y_1 Y_2`. -/
def a4Weight4Singlet1p (y : Fin 3 → ℂ) : ℂ := y 2 ^ 2 + 2 * y 0 * y 1

/-- Diagonal phase matrix `P(θ) = diag(e^{2 i θ}, e^{i θ}, 1)`. -/
noncomputable def gcpPhaseMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![phaseC (2 * θ), phaseC θ, 1]

/-- Diagonal real hierarchy matrix `D_r = diag(r^2, r, 1)` over `ℝ`. -/
def gcpRealDiag (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![r ^ 2, r, 1]

/-- Diagonal complex hierarchy matrix `D(ξ) = diag(ξ^2, ξ, 1)` over `ℂ`. -/
def gcpComplexDiag (ξ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![ξ ^ 2, ξ, 1]

/-- Jarlskog rephasing invariant `J_CP(V) = Im(V_{01} V_{12} V_{02}^* V_{11}^*)`. -/
def jarlskogCP (V : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (V 0 1 * V 1 2 * starRingEnd ℂ (V 0 2) * starRingEnd ℂ (V 1 1)).im

/-- **Headline Theorem 2 (Syzygy-Locked Off-Cusp `A_4` Cayley Expansion and Generalized-CP Cancellation).** -/
theorem thm_a4_syzygy_cayley_lock_and_gcp_jarlskog_vanishing :
    -- (1) Exact unitarity, diagonalization of ρ(ST), and exact syzygy invariance under U_ST
    (a4MatUSTᴴ * a4MatUST = 1 ∧
     a4MatUSTᴴ * a4MatST * a4MatUST = Matrix.diagonal ![omegaC ^ 2, omegaC, 1] ∧
     (∀ yt : Fin 3 → ℂ,
       a4Syzygy (a4MatUST.mulVec yt) = omegaC ^ 2 * a4Syzygy yt ∧
       (a4Syzygy (a4MatUST.mulVec yt) = 0 ↔ a4Syzygy yt = 0)) ∧
     -- Exact weight-4 singlet formulas in the ρ(ST)-eigenbasis:
     -- Y_1^(4) = ỹ_0^2 + 2 ỹ_1 ỹ_2  Wait: exact linear expansion in u!
     (∀ yt : Fin 3 → ℂ,
       a4Weight4Singlet1 (a4MatUST.mulVec yt) = yt 2 ^ 2 + 2 * yt 0 * yt 1 ∧
       a4Weight4Singlet1p (a4MatUST.mulVec yt) = omegaC * (yt 0 ^ 2 + 2 * yt 1 * yt 2))) ∧
    -- (2) Formal Cayley truncation syzygy locks over any field of char ≠ 2
    --     plus exact leading weight-4 ratio magnitude |κ_4| = 2 |c_1 / c_0|
    ((∀ {K : Type*} [Field K], (2 : K) ≠ 0 →
      ∀ c0 c1 c2 c03 c14 c25 : K, c0 ≠ 0 → c1 ≠ 0 →
        c1 ^ 2 + 2 * c0 * c2 = 0 →
        2 * c1 * c14 + 2 * c0 * c25 + 2 * c03 * c2 = 0 →
        c2 = -(c1 ^ 2) / (2 * c0) ∧
        c25 = -(c1 * c14) / c0 + c1 ^ 2 * c03 / (2 * c0 ^ 2) ∧
        (c25 = 0 ↔ 2 * c0 * c14 = c1 * c03)) ∧
     (∀ c0 c1 : ℂ, c0 ≠ 0 →
       ‖(2 * c0 * c1) / (omegaC * c0 ^ 2)‖ = 2 * ‖c1 / c0‖)) ∧
    -- (3) Exact leading-order generalized-CP phase factorization and Jarlskog vanishing J_CP = 0
    (∀ (r θ : ℝ) (Gu Gd Ou Od : Matrix (Fin 3) (Fin 3) ℝ),
      let ξ : ℂ := (r : ℂ) * phaseC θ
      let Mu : Matrix (Fin 3) (Fin 3) ℂ := gcpComplexDiag ξ * Gu.map Complex.ofReal
      let Md : Matrix (Fin 3) (Fin 3) ℂ := gcpComplexDiag ξ * Gd.map Complex.ofReal
      let P := gcpPhaseMat θ
      let Uu := P * Ou.map Complex.ofReal
      let Ud := P * Od.map Complex.ofReal
      Mu * Muᴴ = P * ((gcpRealDiag r * Gu * Guᵀ * gcpRealDiag r).map Complex.ofReal) * Pᴴ ∧
      Md * Mdᴴ = P * ((gcpRealDiag r * Gd * Gdᵀ * gcpRealDiag r).map Complex.ofReal) * Pᴴ ∧
      Uuᴴ * Ud = (Ouᵀ * Od).map Complex.ofReal ∧
      jarlskogCP (Uuᴴ * Ud) = 0) ∧
    -- (4) Exact single-modulus linear-weight tension > 13.1
    (∀ xi xiLep : ℝ,
      224 / 1000 ≤ xi → xi ≤ 226 / 1000 →
      0 < xiLep →
      287 / 1000000 ≤ xiLep ^ 2 → xiLep ^ 2 ≤ 289 / 1000000 →
      131 / 10 < xi / xiLep) := by
  have hW3 : omegaC ^ 3 = 1 := omegaC_cube
  have hW2 : omegaC ^ 2 + omegaC + 1 = 0 := omegaC_poly
  have hWc : starRingEnd ℂ omegaC = omegaC ^ 2 := omegaC_conj
  have hW2c : starRingEnd ℂ (omegaC ^ 2) = omegaC := omegaC_sq_conj
  have hW2Ne : omegaC ^ 2 ≠ 0 := by
    intro h
    have h1 : omegaC ^ 3 = 0 := by rw [show omegaC ^ 3 = omegaC ^ 2 * omegaC by ring, h, zero_mul]
    rw [hW3] at h1
    exact one_ne_zero h1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, a4MatUST,
        hWc, hW2c, map_ofNat]
      have hW3e : omegaC ^ 3 = 1 := hW3
      ring_nf
      simp only [hW3e]
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, a4MatUST,
        a4MatST, a4MatS, a4MatT, hWc, hW2c, map_ofNat]
      have hW2e : omegaC ^ 2 = -omegaC - 1 := by linear_combination hW2
      have hW3e : omegaC ^ 3 = 1 := hW3
      have hW4e : omegaC ^ 4 = omegaC := by calc omegaC ^ 4 = omegaC ^ 3 * omegaC := by ring
                                             _ = omegaC := by rw [hW3e, one_mul]
      have hW5e : omegaC ^ 5 = -omegaC - 1 := by calc omegaC ^ 5 = omegaC ^ 3 * omegaC ^ 2 := by ring
                                                   _ = -omegaC - 1 := by rw [hW3e, one_mul, hW2e]
      have hW6e : omegaC ^ 6 = 1 := by calc omegaC ^ 6 = (omegaC ^ 3) ^ 2 := by ring
                                         _ = 1 := by rw [hW3e]; ring
      ring_nf
      try simp only [hW6e]
      try simp only [hW5e]
      try simp only [hW4e]
      try simp only [hW3e]
      try simp only [hW2e]
      ring
  · intro yt
    have hEq : a4Syzygy (a4MatUST.mulVec yt) = omegaC ^ 2 * a4Syzygy yt := by
      unfold a4Syzygy
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, a4MatUST]
      ring
    exact ⟨hEq, by rw [hEq]; exact mul_eq_zero_iff_left hW2Ne⟩
  · intro yt
    have hW3e : omegaC ^ 3 = 1 := hW3
    have hW4e : omegaC ^ 4 = omegaC := by calc omegaC ^ 4 = omegaC ^ 3 * omegaC := by ring
                                           _ = omegaC := by rw [hW3e, one_mul]
    constructor
    · unfold a4Weight4Singlet1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, a4MatUST]
      ring_nf
      simp only [hW3e]
      ring
    · unfold a4Weight4Singlet1p
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, a4MatUST]
      ring_nf
      simp only [hW4e]
      ring
  · constructor
    · intro K _ h2 c0 c1 c2 c03 c14 c25 hc0 hc1 hEq2 hEq5
      have hC2 : c2 = -(c1 ^ 2) / (2 * c0) := by
        field_simp [h2, hc0]
        linear_combination hEq2
      have hC25 : c25 = -(c1 * c14) / c0 + c1 ^ 2 * c03 / (2 * c0 ^ 2) := by
        rw [hC2] at hEq5
        field_simp [h2, hc0] at hEq5 ⊢
        linear_combination hEq5
      refine ⟨hC2, hC25, ?_⟩
      rw [hC25]
      constructor
      · intro hz
        have hz' : (-(c1 * c14) / c0 + c1 ^ 2 * c03 / (2 * c0 ^ 2)) * (2 * c0 ^ 2) = 0 := by
          rw [hz, zero_mul]
        field_simp [h2, hc0] at hz'
        have hFact : c1 * (c1 * c03 - 2 * c0 * c14) = 0 := by linear_combination hz'
        have hZero := (mul_eq_zero.mp hFact).resolve_left hc1
        linear_combination -hZero
      · intro hRel
        field_simp [h2, hc0]
        linear_combination -c1 * hRel
    · intro c0 c1 hc0
      have hWNe : omegaC ≠ 0 := by
        intro h
        have h1 : omegaC ^ 3 = 0 := by rw [h]; ring
        rw [omegaC_cube] at h1
        exact one_ne_zero h1
      have hEq : (2 * c0 * c1) / (omegaC * c0 ^ 2) = ((2 : ℂ) / omegaC) * (c1 / c0) := by
        field_simp [hWNe, hc0]
      rw [hEq, norm_mul, norm_div, norm_omegaC, div_one]
      have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [hTwo]
  · intro r θ Gu Gd Ou Od ξ Mu Md P Uu Ud
    have hDiagFactor : gcpComplexDiag ξ = P * (gcpRealDiag r).map Complex.ofReal := by
      ext i j
      fin_cases i <;> fin_cases j <;>
      · simp [gcpComplexDiag, gcpPhaseMat, gcpRealDiag, P, ξ, Matrix.mul_apply,
          Fin.sum_univ_three, mul_pow, phaseC_pow]
        try ring
    have hPUnit : Pᴴ * P = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
      · simp [P, gcpPhaseMat, Matrix.mul_apply, Fin.sum_univ_three, phaseC_conj_mul]
    have hMatFact : ∀ G : Matrix (Fin 3) (Fin 3) ℝ,
        (gcpComplexDiag ξ * G.map Complex.ofReal) * (gcpComplexDiag ξ * G.map Complex.ofReal)ᴴ =
        P * ((gcpRealDiag r * G * Gᵀ * gcpRealDiag r).map Complex.ofReal) * Pᴴ := by
      intro G
      have hGdag : (G.map Complex.ofReal)ᴴ = Gᵀ.map Complex.ofReal := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      have hDdag : ((gcpRealDiag r).map Complex.ofReal)ᴴ = (gcpRealDiag r).map Complex.ofReal := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [gcpRealDiag, Matrix.conjTranspose_apply]
      have hMapMul : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
          (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
        intro A B
        ext i j
        simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hDiagFactor, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hGdag, hDdag]
      rw [hMapMul, hMapMul, hMapMul]
      simp only [Matrix.mul_assoc]
    have hCKM : Uuᴴ * Ud = (Ouᵀ * Od).map Complex.ofReal := by
      have hOudag : (Ou.map Complex.ofReal)ᴴ = Ouᵀ.map Complex.ofReal := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      have hMapMul : (Ouᵀ * Od).map Complex.ofReal =
          Ouᵀ.map Complex.ofReal * Od.map Complex.ofReal := by
        ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      calc Uuᴴ * Ud
          = (Ou.map Complex.ofReal)ᴴ * Pᴴ * (P * Od.map Complex.ofReal) := by
              simp only [Uu, Ud, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (Ou.map Complex.ofReal)ᴴ * (Pᴴ * P) * Od.map Complex.ofReal := by
              simp only [Matrix.mul_assoc]
        _ = Ouᵀ.map Complex.ofReal * Od.map Complex.ofReal := by
              rw [hPUnit, Matrix.mul_one, hOudag]
        _ = (Ouᵀ * Od).map Complex.ofReal := hMapMul.symm
    refine ⟨hMatFact Gu, hMatFact Gd, hCKM, ?_⟩
    rw [hCKM]
    unfold jarlskogCP
    simp only [Matrix.map_apply, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]
  · intro xi xiLep hxiLo _ hLepPos _ hLepSqHi
    have hLepLt : xiLep < 1701 / 100000 := by
      by_contra hNot
      have hGe : (1701 / 100000 : ℝ) ≤ xiLep := not_lt.mp hNot
      nlinarith
    rw [lt_div_iff₀ hLepPos]
    nlinarith

/-! ## Section 3: Self-Dual `τ = i` Neutrino Spectrum and Weinberg-vs-Seesaw Dichotomy -/

/-- Feruglio symmetric `A_4` triplet neutrino mass matrix over any commutative ring `R`. -/
def feruglioNeutrinoMatrix {R : Type*} [CommRing R] (y1 y2 y3 : R) : Matrix (Fin 3) (Fin 3) R :=
  !![2 * y1, -y3,    -y2;
     -y3,    2 * y2, -y1;
     -y2,    -y1,    2 * y3]

/-- Weight-6 `A_4` invariant `Y_1^{(6)} = Y_1^3 + Y_2^3 + Y_3^3 - 3 Y_1 Y_2 Y_3`. -/
def a4Weight6Singlet {R : Type*} [CommRing R] (y1 y2 y3 : R) : R :=
  y1 ^ 3 + y2 ^ 3 + y3 ^ 3 - 3 * y1 * y2 * y3

/-- **Headline Theorem 3 (Self-Dual `τ = i` Neutrino Spectrum and Seesaw Ordering Dichotomy).** -/
theorem thm_a4_self_dual_neutrino_spectrum_and_seesaw_dichotomy :
    -- (1) Universal determinant identity over any commutative ring
    (∀ {R : Type*} [CommRing R] (y1 y2 y3 : R),
      (feruglioNeutrinoMatrix y1 y2 y3).det = -2 * a4Weight6Singlet y1 y2 y3) ∧
    -- (2) Exact τ = i syzygy, tracelessness, null vector, determinant, and characteristic polynomial
    (let y1 : ℝ := 1
     let y2 : ℝ := 1 - Real.sqrt 3
     let y3 : ℝ := -2 + Real.sqrt 3
     let M := feruglioNeutrinoMatrix y1 y2 y3
     let v0 : Fin 3 → ℝ := ![1, 1 + Real.sqrt 3, -(2 + Real.sqrt 3)]
     y2 ^ 2 + 2 * y1 * y3 = 0 ∧
     y1 + y2 + y3 = 0 ∧
     Matrix.trace M = 0 ∧
     v0 ≠ 0 ∧
     M.mulVec v0 = 0 ∧
     M.det = 0 ∧
     ∀ lam : ℝ,
       (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det =
         lam * (lam - 3 * (Real.sqrt 3 - 1)) * (lam + 3 * (Real.sqrt 3 - 1))) ∧
    -- (3) Exact Weinberg-vs-Type-I-seesaw ordering inversion dichotomy near τ = i
    (∀ s0 s1 s2 : ℝ,
      0 < s0 → s0 < s1 → s1 ≤ s2 →
      s0 ≤ s1 / 4 → s2 ≤ 5 * s1 / 4 →
      -- Direct Weinberg forces IO (r_IO^W < 3/5) and rules out NO (r_NO^W > 3/5 >> 0.0295)
      (s2 ^ 2 - s1 ^ 2) / (s2 ^ 2 - s0 ^ 2) < 3 / 5 ∧
      3 / 5 < (s1 ^ 2 - s0 ^ 2) / (s2 ^ 2 - s0 ^ 2) ∧
      -- Type-I seesaw inversion flips to NO (r_NO^ss < 9/250 = 0.036) and rules out IO (> 15/16)
      (s1⁻¹ ^ 2 - s2⁻¹ ^ 2) / (s0⁻¹ ^ 2 - s2⁻¹ ^ 2) < 9 / 250 ∧
      15 / 16 < (s0⁻¹ ^ 2 - s1⁻¹ ^ 2) / (s0⁻¹ ^ 2 - s2⁻¹ ^ 2)) := by
  have hSq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro R _ y1 y2 y3
    unfold feruglioNeutrinoMatrix a4Weight6Singlet
    rw [Matrix.det_fin_three]
    simp
    ring
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [hSq3]
    · ring
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, feruglioNeutrinoMatrix]
      ring
    · intro h
      have h0 : (![1, 1 + Real.sqrt 3, -(2 + Real.sqrt 3)] : Fin 3 → ℝ) 0 = 0 := congrFun h 0
      norm_num at h0
    · ext i
      fin_cases i <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, feruglioNeutrinoMatrix]
        nlinarith [hSq3]
    · unfold feruglioNeutrinoMatrix
      rw [Matrix.det_fin_three]
      simp
      ring
    · intro lam
      unfold feruglioNeutrinoMatrix
      rw [Matrix.det_fin_three]
      simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      rw [hSq3]
      ring
  · intro s0 s1 s2 hs0 hs01 hs12 hs0le hs2le
    have hs1 : 0 < s1 := lt_trans hs0 hs01
    have hs2 : 0 < s2 := lt_of_lt_of_le hs1 hs12
    have hDenW : 0 < s2 ^ 2 - s0 ^ 2 := by nlinarith
    have hDenSS : 0 < s0⁻¹ ^ 2 - s2⁻¹ ^ 2 := by
      have hInv : s2⁻¹ < s0⁻¹ := inv_strictAnti₀ hs0 (lt_of_lt_of_le hs01 hs12)
      have hS2Inv : 0 < s2⁻¹ := inv_pos.mpr hs2
      nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hDenW]
      nlinarith
    · rw [lt_div_iff₀ hDenW]
      nlinarith
    · rw [div_lt_iff₀ hDenSS]
      have hs0ne : s0 ≠ 0 := ne_of_gt hs0
      have hs1ne : s1 ≠ 0 := ne_of_gt hs1
      have hs2ne : s2 ≠ 0 := ne_of_gt hs2
      have hMul : 0 < s0 ^ 2 * s1 ^ 2 * s2 ^ 2 := by positivity
      have hKey : 250 * (s0 ^ 2 * (s2 ^ 2 - s1 ^ 2)) < 9 * (s1 ^ 2 * (s2 ^ 2 - s0 ^ 2)) := by
        have h1 : s0 ^ 2 ≤ s1 ^ 2 / 16 := by nlinarith
        have h2 : s2 ^ 2 ≤ 25 * s1 ^ 2 / 16 := by nlinarith
        have h3 : s2 ^ 2 - s1 ^ 2 ≤ 9 * s1 ^ 2 / 16 := by linarith
        have h4 : 0 ≤ s2 ^ 2 - s1 ^ 2 := by nlinarith
        have h5 : s0 ^ 2 * (s2 ^ 2 - s1 ^ 2) ≤ (s1 ^ 2 / 16) * (9 * s1 ^ 2 / 16) :=
          mul_le_mul h1 h3 h4 (by positivity)
        have h6 : 15 * s1 ^ 2 / 16 ≤ s2 ^ 2 - s0 ^ 2 := by nlinarith
        have h7 : 9 * (s1 ^ 2 * (15 * s1 ^ 2 / 16)) ≤ 9 * (s1 ^ 2 * (s2 ^ 2 - s0 ^ 2)) := by
          nlinarith
        have hs1p4 : 0 < s1 ^ 4 := by positivity
        nlinarith
      have hEqL : s1⁻¹ ^ 2 - s2⁻¹ ^ 2 = (s0 ^ 2 * (s2 ^ 2 - s1 ^ 2)) / (s0 ^ 2 * s1 ^ 2 * s2 ^ 2) := by
        field_simp [hs0ne, hs1ne, hs2ne]
      have hEqR : s0⁻¹ ^ 2 - s2⁻¹ ^ 2 = (s1 ^ 2 * (s2 ^ 2 - s0 ^ 2)) / (s0 ^ 2 * s1 ^ 2 * s2 ^ 2) := by
        field_simp [hs0ne, hs1ne, hs2ne]
      rw [hEqL, hEqR]
      have hDiv : (s0 ^ 2 * (s2 ^ 2 - s1 ^ 2)) / (s0 ^ 2 * s1 ^ 2 * s2 ^ 2) <
          (9 / 250) * ((s1 ^ 2 * (s2 ^ 2 - s0 ^ 2)) / (s0 ^ 2 * s1 ^ 2 * s2 ^ 2)) := by
        have hRewrite : (9 / 250 : ℝ) * ((s1 ^ 2 * (s2 ^ 2 - s0 ^ 2)) / (s0 ^ 2 * s1 ^ 2 * s2 ^ 2)) =
            ((9 / 250 : ℝ) * (s1 ^ 2 * (s2 ^ 2 - s0 ^ 2))) / (s0 ^ 2 * s1 ^ 2 * s2 ^ 2) := by ring
        rw [hRewrite]
        exact div_lt_div_of_pos_right (by linarith) hMul
      exact hDiv
    · rw [lt_div_iff₀ hDenSS]
      have hs0ne : s0 ≠ 0 := ne_of_gt hs0
      have hs1ne : s1 ≠ 0 := ne_of_gt hs1
      have hs2ne : s2 ≠ 0 := ne_of_gt hs2
      have hMul : 0 < s0 ^ 2 * s1 ^ 2 * s2 ^ 2 := by positivity
      have hKey : 15 * (s1 ^ 2 * (s2 ^ 2 - s0 ^ 2)) < 16 * (s2 ^ 2 * (s1 ^ 2 - s0 ^ 2)) := by
        have h1 : s0 ^ 2 ≤ s1 ^ 2 / 16 := by nlinarith
        have h2 : s1 ^ 2 ≤ s2 ^ 2 := by nlinarith
        have hs1p4 : 0 < s1 ^ 4 := by positivity
        nlinarith
      have hEqL : s0⁻¹ ^ 2 - s2⁻¹ ^ 2 = (s1 ^ 2 * (s2 ^ 2 - s0 ^ 2)) / (s0 ^ 2 * s1 ^ 2 * s2 ^ 2) := by
        field_simp [hs0ne, hs1ne, hs2ne]
      have hEqR : s0⁻¹ ^ 2 - s1⁻¹ ^ 2 = (s2 ^ 2 * (s1 ^ 2 - s0 ^ 2)) / (s0 ^ 2 * s1 ^ 2 * s2 ^ 2) := by
        field_simp [hs0ne, hs1ne, hs2ne]
      rw [hEqL, hEqR]
      have hRewrite : (15 / 16 : ℝ) * ((s1 ^ 2 * (s2 ^ 2 - s0 ^ 2)) / (s0 ^ 2 * s1 ^ 2 * s2 ^ 2)) =
          ((15 / 16 : ℝ) * (s1 ^ 2 * (s2 ^ 2 - s0 ^ 2))) / (s0 ^ 2 * s1 ^ 2 * s2 ^ 2) := by ring
      rw [hRewrite]
      exact div_lt_div_of_pos_right (by linarith) hMul

/-! ## Section 4: Nelson-Barr Block-Inverse Yukawa Cancellation and Radiative Ceiling -/

/-- Exact Passarino-Veltman 1-loop function `I_1(x) = (1 - x + x ln x) / (1 - x)^2`
    extended continuously by `I_1(1) = 1 / 2`. -/
noncomputable def pvI1 (x : ℝ) : ℝ :=
  if x = 1 then 1 / 2 else (1 - x + x * Real.log x) / (1 - x) ^ 2

private theorem log_lower_for_pvI1 (x : ℝ) (hx : 0 < x) :
    (1 - x) ^ 2 ≤ (2 + x) * (1 - x + x * Real.log x) := by
  -- Define h(t) = (2 + t)(1 - t + t ln t) - (1 - t)^2
  --             = 1 + t - 2 t^2 + (2 t + t^2) ln t.
  -- h(1) = 0, h'(t) = 3 - 3 t + (2 + 2 t) ln t, h'(1) = 0,
  -- h''(t) = -1 + 2/t + 2 ln t ≥ 1 > 0 for all t > 0 (since 2/t + 2 ln t ≥ 2)!
  have h2Pos : ∀ t : ℝ, 0 < t → (0 : ℝ) < -1 + 2 / t + 2 * Real.log t := by
    intro t ht
    have hInvPos : 0 < t⁻¹ := inv_pos.mpr ht
    have hLogInv : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos hInvPos
    rw [Real.log_inv] at hLogInv
    have hDiv : 2 / t = 2 * t⁻¹ := by ring
    linarith
  have hDeriv1 : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => 3 - 3 * s + (2 + 2 * s) * Real.log s)
        (-1 + 2 / t + 2 * Real.log t) t := by
    intro t ht
    have htNe : t ≠ 0 := ne_of_gt ht
    have hA : HasDerivAt (fun s => 3 - 3 * s) (-3) t := by
      have h := (hasDerivAt_const t (3 : ℝ)).sub ((hasDerivAt_id t).const_mul 3)
      refine h.congr_deriv ?_; ring
    have hB : HasDerivAt (fun s => 2 + 2 * s) 2 t := by
      have h := (hasDerivAt_const t (2 : ℝ)).add ((hasDerivAt_id t).const_mul 2)
      refine h.congr_deriv ?_; ring
    have hProd := hB.mul (Real.hasDerivAt_log htNe)
    refine (hA.add hProd).congr_deriv ?_
    field_simp [htNe]; ring
  have hDeriv0 : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => 1 + s - 2 * s ^ 2 + (2 * s + s ^ 2) * Real.log s)
        (3 - 3 * t + (2 + 2 * t) * Real.log t) t := by
    intro t ht
    have htNe : t ≠ 0 := ne_of_gt ht
    have hA : HasDerivAt (fun s => 1 + s - 2 * s ^ 2) (1 - 4 * t) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).sub
        ((hasDerivAt_pow 2 t).const_mul 2)
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hB : HasDerivAt (fun s => 2 * s + s ^ 2) (2 + 2 * t) t := by
      have h := ((hasDerivAt_id t).const_mul 2).add (hasDerivAt_pow 2 t)
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hProd := hB.mul (Real.hasDerivAt_log htNe)
    refine (hA.add hProd).congr_deriv ?_
    field_simp [htNe]; ring
  let f : ℝ → ℝ := fun s => 1 + s - 2 * s ^ 2 + (2 * s + s ^ 2) * Real.log s
  let f' : ℝ → ℝ := fun s => 3 - 3 * s + (2 + 2 * s) * Real.log s
  have hf1 : f 1 = 0 := by norm_num [f]
  have hf'1 : f' 1 = 0 := by norm_num [f']
  have hGoalEq : (2 + x) * (1 - x + x * Real.log x) - (1 - x) ^ 2 = f x := by
    dsimp only [f]; ring
  suffices hF : 0 ≤ f x by linarith
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · -- x ∈ (0, 1): f' is strictly increasing on [x, 1] with f'(1) = 0, so f' ≤ 0 on [x, 1],
    -- hence f is decreasing on [x, 1], so f(x) ≥ f(1) = 0.
    have hf'Le : ∀ t ∈ Set.Icc x 1, f' t ≤ 0 := by
      intro t ht
      have hMono : f' t ≤ f' 1 := by
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · exact le_rfl
        · have hStep := image_le_of_deriv_right_le_deriv_boundary
            (f := fun _ : ℝ => (0 : ℝ)) (f' := fun _ : ℝ => (0 : ℝ))
            (B := fun s => f' s - f' t) (B' := fun s => -1 + 2 / s + 2 * Real.log s)
            (a := t) (b := 1)
            (fun s _ => (hasDerivAt_const s (0 : ℝ)).continuousAt.continuousWithinAt)
            (fun s _ => (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
            (by simp)
            (fun s hs => ((hDeriv1 s (lt_of_lt_of_le hx (le_trans ht.1 hs.1))).sub
              (hasDerivAt_const s (f' t))).continuousAt.continuousWithinAt)
            (fun s hs => (((hDeriv1 s (lt_of_lt_of_le hx (le_trans ht.1 hs.1))).sub
              (hasDerivAt_const s (f' t))).congr_deriv (by ring)).hasDerivWithinAt)
            (fun s hs => le_of_lt (h2Pos s (lt_of_lt_of_le hx (le_trans ht.1 hs.1))))
            ⟨le_of_lt ht1, le_rfl⟩
          linarith
      linarith [hf'1]
    have hDec := image_le_of_deriv_right_le_deriv_boundary
      (f := fun _ : ℝ => (0 : ℝ)) (f' := fun _ : ℝ => (0 : ℝ))
      (B := fun s => f x - f s) (B' := fun s => -(f' s))
      (a := x) (b := 1)
      (fun s _ => (hasDerivAt_const s (0 : ℝ)).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
      (by simp)
      (fun s hs => ((hasDerivAt_const s (f x)).sub
        (hDeriv0 s (lt_of_lt_of_le hx hs.1))).continuousAt.continuousWithinAt)
      (fun s hs => (((hasDerivAt_const s (f x)).sub
        (hDeriv0 s (lt_of_lt_of_le hx hs.1))).congr_deriv (by ring)).hasDerivWithinAt)
      (fun s hs => by
        have := hf'Le s ⟨hs.1, le_of_lt hs.2⟩
        linarith)
      ⟨le_of_lt hlt, le_rfl⟩
    linarith [hf1]
  · linarith [hf1]
  · -- x > 1: f' is increasing on [1, x] with f'(1) = 0, so f' ≥ 0 on [1, x], hence f(x) ≥ f(1) = 0.
    have hf'Ge : ∀ t ∈ Set.Icc 1 x, 0 ≤ f' t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | h1t
      · linarith [hf'1]
      · have hStep := image_le_of_deriv_right_le_deriv_boundary
          (f := fun _ : ℝ => (0 : ℝ)) (f' := fun _ : ℝ => (0 : ℝ))
          (B := f') (B' := fun s => -1 + 2 / s + 2 * Real.log s)
          (a := 1) (b := t)
          (fun s _ => (hasDerivAt_const s (0 : ℝ)).continuousAt.continuousWithinAt)
          (fun s _ => (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
          (by linarith [hf'1])
          (fun s hs => (hDeriv1 s (by linarith [hs.1])).continuousAt.continuousWithinAt)
          (fun s hs => (hDeriv1 s (by linarith [hs.1])).hasDerivWithinAt)
          (fun s hs => le_of_lt (h2Pos s (by linarith [hs.1])))
          ⟨le_of_lt h1t, le_rfl⟩
        exact hStep
    have hInc := image_le_of_deriv_right_le_deriv_boundary
      (f := fun _ : ℝ => (0 : ℝ)) (f' := fun _ : ℝ => (0 : ℝ))
      (B := f) (B' := f')
      (a := 1) (b := x)
      (fun s _ => (hasDerivAt_const s (0 : ℝ)).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
      (by linarith [hf1])
      (fun s hs => (hDeriv0 s (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs => (hDeriv0 s (by linarith [hs.1])).hasDerivWithinAt)
      (fun s hs => hf'Ge s ⟨hs.1, le_of_lt hs.2⟩)
      ⟨le_of_lt hgt, le_rfl⟩
    exact hInc

/-- **Headline Theorem 4 (Nelson-Barr Block-Triangular Protection, Yukawa Cancellation, and Radiative Ceiling).** -/
theorem thm_nelson_barr_yukawa_cancellation_and_radiative_ceiling :
    -- (1) Exact arbitrary-dimension block-triangular determinant, inverse, trace, and Yukawa cancellation
    (∀ {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
      (mdR : Matrix m m ℝ) (mDR : Matrix k k ℝ)
      (mdInv : Matrix m m ℂ) (mDInv : Matrix k k ℂ)
      (B : Matrix k m ℂ)
      (dmd : Matrix m m ℂ) (dmqD : Matrix m k ℂ) (dB : Matrix k m ℂ) (dmD : Matrix k k ℂ)
      (K : Matrix m k ℂ),
      let md := mdR.map Complex.ofReal
      let mD := mDR.map Complex.ofReal
      let M := Matrix.fromBlocks md 0 B mD
      let Minv := Matrix.fromBlocks mdInv 0 (-(mDInv * B * mdInv)) mDInv
      let dM := Matrix.fromBlocks dmd dmqD dB dmD
      md * mdInv = 1 → mdInv * md = 1 →
      mD * mDInv = 1 → mDInv * mD = 1 →
      M.det = md.det * mD.det ∧
      M.det.im = 0 ∧
      M * Minv = 1 ∧
      Minv * M = 1 ∧
      Matrix.trace (Minv * dM) =
        Matrix.trace (mdInv * dmd) + Matrix.trace (mDInv * dmD) -
        Matrix.trace (mDInv * B * mdInv * dmqD) ∧
      Matrix.trace (mDInv * B * mdInv * (md * K)) = Matrix.trace (mDInv * B * K)) ∧
    -- (2) Exact Passarino-Veltman bounds: 1 / (2 + x) ≤ I_1(x) < 1 and 0 < I_1(x) for all x > 0
    (∀ x : ℝ, 0 < x → 1 / (2 + x) ≤ pvI1 x ∧ 0 < pvI1 x ∧ pvI1 x < 1) ∧
    -- (3) Universal 1-loop portal ceiling & benchmark exclusion of unsequestered portals
    (∀ lamHS cCP x thetaMax : ℝ,
      0 < cCP → 0 < x → 0 < thetaMax →
      |lamHS| * cCP * pvI1 x / (16 * Real.pi ^ 2) ≤ thetaMax →
      |lamHS| ≤ 16 * Real.pi ^ 2 * thetaMax / (cCP * pvI1 x) ∧
      |lamHS| ≤ 16 * Real.pi ^ 2 * (2 + x) * thetaMax / cCP) ∧
    (∀ lamHS cCP : ℝ,
      2 / 5 ≤ cCP →
      |lamHS| * cCP * pvI1 1 / (16 * Real.pi ^ 2) ≤ (1 : ℝ) / 10 ^ 10 →
      |lamHS| < 8 / 10 ^ 8) ∧
    (∀ lamHS cCP : ℝ,
      2 / 5 ≤ cCP → 1 / 1000 ≤ |lamHS| →
      10 ^ 4 * ((1 : ℝ) / 10 ^ 10) < |lamHS| * cCP * pvI1 1 / (16 * Real.pi ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m k _ _ _ _ mdR mDR mdInv mDInv B dmd dmqD dB dmD K md mD M Minv dM
      hmdR hmdL hmDR hmDL
    have hDet : M.det = md.det * mD.det := Matrix.det_fromBlocks_zero₁₂ md B mD
    have hDetIm : M.det.im = 0 := by
      rw [hDet]
      have h1 : md.det = (mdR.det : ℂ) := by
        dsimp only [md]
        exact (RingHom.map_det Complex.ofRealHom mdR).symm
      have h2 : mD.det = (mDR.det : ℂ) := by
        dsimp only [mD]
        exact (RingHom.map_det Complex.ofRealHom mDR).symm
      rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hMulR : M * Minv = 1 := by
      dsimp only [M, Minv]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add, Matrix.mul_neg,
        Matrix.mul_assoc]
      rw [hmdR, hmDR]
      have hLL : B * mdInv + -(mD * (mDInv * (B * mdInv))) = 0 := by
        rw [← Matrix.mul_assoc mD mDInv, hmDR, Matrix.one_mul, add_neg_cancel]
      rw [hLL, ← Matrix.fromBlocks_one]
    have hMulL : Minv * M = 1 := by
      dsimp only [M, Minv]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
        Matrix.mul_assoc]
      rw [hmdL, hmDL, Matrix.mul_one, neg_add_cancel, ← Matrix.fromBlocks_one]
    have hTr : Matrix.trace (Minv * dM) =
        Matrix.trace (mdInv * dmd) + Matrix.trace (mDInv * dmD) -
        Matrix.trace (mDInv * B * mdInv * dmqD) := by
      dsimp only [Minv, dM]
      rw [Matrix.fromBlocks_multiply]
      have hTrFromBlocks : ∀ (A : Matrix m m ℂ) (B1 : Matrix m k ℂ) (C : Matrix k m ℂ)
          (D1 : Matrix k k ℂ),
          Matrix.trace (Matrix.fromBlocks A B1 C D1) = Matrix.trace A + Matrix.trace D1 := by
        intro A B1 C D1
        simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
      rw [hTrFromBlocks]
      simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg]
      ring
    have hCancel : Matrix.trace (mDInv * B * mdInv * (md * K)) = Matrix.trace (mDInv * B * K) := by
      have hAssoc : mDInv * B * mdInv * (md * K) = mDInv * B * (mdInv * md) * K := by
        simp only [Matrix.mul_assoc]
      rw [hAssoc, hmdL, Matrix.mul_one]
    exact ⟨hDet, hDetIm, hMulR, hMulL, hTr, hCancel⟩
  · intro x hx
    by_cases hx1 : x = 1
    · subst hx1
      unfold pvI1
      simp only [↓reduceIte]
      norm_num
    · unfold pvI1
      simp only [hx1, ↓reduceIte]
      have h1mxNe : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      have hSqPos : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero h1mxNe
      have h2xPos : 0 < 2 + x := by linarith
      have hLo : 1 / (2 + x) ≤ (1 - x + x * Real.log x) / (1 - x) ^ 2 := by
        rw [div_le_div_iff₀ h2xPos hSqPos]
        linarith [log_lower_for_pvI1 x hx]
      have hPos : 0 < (1 - x + x * Real.log x) / (1 - x) ^ 2 :=
        lt_of_lt_of_le (div_pos one_pos h2xPos) hLo
      have hHi : (1 - x + x * Real.log x) / (1 - x) ^ 2 < 1 := by
        rw [div_lt_one hSqPos]
        have hLogLt : Real.log x < x - 1 := Real.log_lt_sub_one_of_pos hx hx1
        nlinarith
      exact ⟨hLo, hPos, hHi⟩
  · intro lamHS cCP x thetaMax hcCP hx hTh hBound
    have hI1 : 1 / (2 + x) ≤ pvI1 x := by
      by_cases hx1 : x = 1
      · subst hx1; unfold pvI1; simp only [↓reduceIte]; norm_num
      · unfold pvI1; simp only [hx1, ↓reduceIte]
        rw [div_le_div_iff₀ (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx1)))]
        linarith [log_lower_for_pvI1 x hx]
    have h2xPos : 0 < 2 + x := by linarith
    have hI1Pos : 0 < pvI1 x := lt_of_lt_of_le (div_pos one_pos h2xPos) hI1
    have hDen1 : 0 < 16 * Real.pi ^ 2 := by positivity
    have hDen2 : 0 < cCP * pvI1 x := mul_pos hcCP hI1Pos
    have hStep1 : |lamHS| * (cCP * pvI1 x) ≤ 16 * Real.pi ^ 2 * thetaMax := by
      have h := (div_le_iff₀ hDen1).mp hBound
      linarith
    have hExact : |lamHS| ≤ 16 * Real.pi ^ 2 * thetaMax / (cCP * pvI1 x) :=
      (le_div_iff₀ hDen2).mpr hStep1
    have hCompare : 16 * Real.pi ^ 2 * thetaMax / (cCP * pvI1 x) ≤
        16 * Real.pi ^ 2 * (2 + x) * thetaMax / cCP := by
      have hNumPos : 0 ≤ 16 * Real.pi ^ 2 * thetaMax := by positivity
      have hRewrite : 16 * Real.pi ^ 2 * (2 + x) * thetaMax / cCP =
          16 * Real.pi ^ 2 * thetaMax / (cCP * (1 / (2 + x))) := by
        field_simp [ne_of_gt hcCP, ne_of_gt h2xPos]
      rw [hRewrite]
      exact div_le_div_of_nonneg_left hNumPos (mul_pos hcCP (div_pos one_pos h2xPos))
        (mul_le_mul_of_nonneg_left hI1 (le_of_lt hcCP))
    exact ⟨hExact, le_trans hExact hCompare⟩
  · intro lamHS cCP hcCP hBound
    have hI1 : pvI1 1 = 1 / 2 := by unfold pvI1; simp
    rw [hI1] at hBound
    have hPiHi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hPiSqHi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by
      nlinarith [Real.pi_pos]
    have hDen : 0 < 16 * Real.pi ^ 2 := by positivity
    have hMul := (div_le_iff₀ hDen).mp hBound
    have hLamGe : (0 : ℝ) ≤ |lamHS| := abs_nonneg lamHS
    have hStep : |lamHS| * (1 / 5 : ℝ) ≤ 16 * Real.pi ^ 2 * ((1 : ℝ) / 10 ^ 10) := by
      nlinarith
    nlinarith
  · intro lamHS cCP hcCP hLam
    have hI1 : pvI1 1 = 1 / 2 := by unfold pvI1; simp
    rw [hI1]
    have hPiHi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hPiSqHi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by
      nlinarith [Real.pi_pos]
    have hDen : 0 < 16 * Real.pi ^ 2 := by positivity
    rw [lt_div_iff₀ hDen]
    nlinarith

/-! ## Section 5: Electroweak Threshold Matching and Cross-Pillar Scalar-Sequestration No-Go -/

/-- Two-field Higgs-portal scalar potential `V(h, s)`. -/
noncomputable def higgsPortalPotential (lamHUV lamS lamHS vS h s : ℝ) : ℝ :=
  lamHUV * h ^ 4 + lamS * (s ^ 2 - vS ^ 2 / 2) ^ 2 + lamHS * h ^ 2 * (s ^ 2 - vS ^ 2 / 2)

/-- **Headline Theorem 5 (Electroweak Threshold Matching and Cross-Pillar Scalar-Sequestration No-Go).** -/
theorem thm_higgs_threshold_matching_and_scalar_sequestration_no_go :
    -- (1) Exact completing-the-square threshold matching Δλ_H = λ_{HS}^2 / (4 λ_S) ≥ 0 & boundedness
    (∀ lamHUV lamS lamHS vS h s : ℝ,
      0 < lamS →
      let deltaLam := lamHS ^ 2 / (4 * lamS)
      let lamHIR := lamHUV - deltaLam
      higgsPortalPotential lamHUV lamS lamHS vS h s =
        lamHIR * h ^ 4 + lamS * (s ^ 2 - vS ^ 2 / 2 + lamHS / (2 * lamS) * h ^ 2) ^ 2 ∧
      0 ≤ deltaLam ∧
      lamHIR * h ^ 4 ≤ higgsPortalPotential lamHUV lamS lamHS vS h s ∧
      (0 ≤ lamHIR → 0 ≤ higgsPortalPotential lamHUV lamS lamHS vS h s)) ∧
    -- (2) Cross-pillar scalar-sequestration no-go: single scalar S = Σ cannot satisfy both walls
    (∀ lamHSig lamSig : ℝ,
      |lamHSig| ≤ (1 : ℝ) / 10 ^ 7 →
      (1 : ℝ) / 10 ^ 4 ≤ lamSig →
      lamHSig ^ 2 / (4 * lamSig) ≥ (1 : ℝ) / 100 →
      False) ∧
    -- (3) Exact > 10^{11}× incompatibility gap at G_3221 thresholds (Δλ_H ≥ 0.0136, λ_Σ ≥ 0.01)
    (∀ lamHSig lamSig deltaReq : ℝ,
      |lamHSig| ≤ 737 / 10 ^ 10 →
      (1 : ℝ) / 100 ≤ lamSig →
      136 / 10000 ≤ deltaReq →
      lamHSig ^ 2 / (4 * lamSig) ≤ 136 / 10 ^ 15 ∧
      10 ^ 11 * (lamHSig ^ 2 / (4 * lamSig)) < deltaReq) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lamHUV lamS lamHS vS h s hS deltaLam lamHIR
    have hSNe : lamS ≠ 0 := ne_of_gt hS
    have hId : higgsPortalPotential lamHUV lamS lamHS vS h s =
        lamHIR * h ^ 4 + lamS * (s ^ 2 - vS ^ 2 / 2 + lamHS / (2 * lamS) * h ^ 2) ^ 2 := by
      unfold higgsPortalPotential
      dsimp only [lamHIR, deltaLam]
      field_simp [hSNe]
      ring
    have hDNonneg : 0 ≤ deltaLam := by dsimp only [deltaLam]; positivity
    have hSqTerm : 0 ≤ lamS * (s ^ 2 - vS ^ 2 / 2 + lamHS / (2 * lamS) * h ^ 2) ^ 2 := by
      positivity
    refine ⟨hId, hDNonneg, by linarith, ?_⟩
    intro hIR
    have hH4 : 0 ≤ lamHIR * h ^ 4 := by positivity
    linarith
  · intro lamHSig lamSig hPortal hPert hStab
    have hSigPos : 0 < lamSig := by linarith
    have hSqUp : lamHSig ^ 2 ≤ ((1 : ℝ) / 10 ^ 7) ^ 2 := by
      rw [← sq_abs lamHSig]
      nlinarith [abs_nonneg lamHSig]
    have hSqLo : (1 : ℝ) / 100 * (4 * lamSig) ≤ lamHSig ^ 2 :=
      (le_div_iff₀ (by linarith)).mp hStab
    nlinarith
  · intro lamHSig lamSig deltaReq hPortal hPert hReq
    have hSigPos : 0 < lamSig := by linarith
    have hSqUp : lamHSig ^ 2 ≤ (737 / 10 ^ 10 : ℝ) ^ 2 := by
      rw [← sq_abs lamHSig]
      nlinarith [abs_nonneg lamHSig]
    have hBoundTight : lamHSig ^ 2 / (4 * lamSig) ≤ 1358 / 10 ^ 16 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hBound : lamHSig ^ 2 / (4 * lamSig) ≤ 136 / 10 ^ 15 := by linarith
    exact ⟨hBound, by linarith⟩

/-! ## Section 6: `Z_3 × 2T` Spinor-Parity Stability, Majorana Currents, and Inelastic Cutoff -/

/-- **Headline Theorem 6 (`Z_3 × 2T` Spinor-Parity Stability, Majorana Current Vanishing, and Inelastic Cutoff).** -/
theorem thm_2t_spinor_stability_majorana_inelastic_cutoff :
    -- (1) Exact all-orders 2T spinor-parity stability under central involution z = -1
    (∀ {G : Type*} [Group G] (z : G), z * z = 1 →
      ∀ {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        (actV : G → V → V) (actW : G → W → W)
        (T : V →ₗ[ℂ] W),
        (∀ v, actV z v = -v) →
        (∀ w, actW z w = w) →
        (∀ g v, T (actV g v) = actW g (T v)) →
        ∀ v, T v = 0) ∧
    -- (2) Exact Majorana vector-current vanishing, off-diagonal inelastic Z-coupling,
    --     and equal-mixture Majorana doublet axial cancellation
    (∀ {V : Type*} [AddCommGroup V] [Module ℂ V]
      (B : V → V → ℂ),
      (∀ c x y, B (c • x) y = starRingEnd ℂ c * B x y) →
      (∀ x y z, B (x + y) z = B x z + B y z) →
      (∀ c x y, B x (c • y) = c * B x y) →
      (∀ x y z, B x (y + z) = B x y + B x z) →
      (∀ x y, B x y = -(B y x)) →
      ∀ χ₁ χ₂ : V,
        B χ₁ χ₁ = 0 ∧
        B χ₂ χ₂ = 0 ∧
        let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
        let χ : V := s • (χ₁ + Complex.I • χ₂)
        B χ χ = Complex.I * B χ₁ χ₂) ∧
    (∀ n1 n2 : ℂ, Complex.normSq n1 = Complex.normSq n2 →
      Complex.normSq n1 - Complex.normSq n2 = 0) ∧
    -- (3) Exact non-relativistic inelastic kinematic cutoff & Xenon-131 halo elimination
    (∀ mu v vMax eFinal dm : ℝ,
      0 < mu → 0 ≤ v → v ≤ vMax → 0 ≤ eFinal →
      (1 / 2) * mu * vMax ^ 2 < dm →
      (1 / 2) * mu * v ^ 2 = eFinal + dm →
      False) ∧
    (∀ mChi dm : ℝ,
      0 < mChi → mChi ≤ 1150 →
      400 / 1000000 ≤ dm →
      let mXe : ℝ := 1223 / 10
      let vMax : ℝ := 782 / (299792458 / 1000)
      let mu : ℝ := mChi * mXe / (mChi + mXe)
      (1 / 2) * mu * vMax ^ 2 < 377 / 1000000 ∧
      (1 / 2) * mu * vMax ^ 2 < dm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ z _ V W _ _ _ _ actV actW T hSpin hSM hEquiv v
    have hEq : T v = -(T v) := by
      calc T v = actW z (T v) := (hSM (T v)).symm
        _ = T (actV z v) := (hEquiv z v).symm
        _ = T (-v) := by rw [hSpin v]
        _ = -(T v) := map_neg T v
    have h2 : (2 : ℂ) • T v = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hEq
    have h2Ne : (2 : ℂ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp h2).resolve_left h2Ne
  · intro V _ _ B hLsmul hLadd hRsmul hRadd hAnti χ₁ χ₂
    have hSelf : ∀ x : V, B x x = 0 := by
      intro x
      have h := hAnti x x
      have h2 : (2 : ℂ) * B x x = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    refine ⟨hSelf χ₁, hSelf χ₂, ?_⟩
    dsimp only
    rw [hLsmul, hRsmul, hLadd, hRadd, hRadd, hLsmul, hRsmul, hRsmul, hLsmul]
    rw [hSelf χ₁, hSelf χ₂, hAnti χ₂ χ₁]
    simp only [Complex.conj_ofReal, Complex.conj_I, mul_zero, add_zero, zero_add]
    have hS2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have hR : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      rw [hR]
      push_cast
      ring
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.I * B χ₁ χ₂ + -Complex.I * -B χ₁ χ₂))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (2 * Complex.I * B χ₁ χ₂) := by ring
      _ = (1 / 2 : ℂ) * (2 * Complex.I * B χ₁ χ₂) := by rw [hS2]
      _ = Complex.I * B χ₁ χ₂ := by ring
  · intro n1 n2 h; linarith
  · intro mu v vMax eFinal dm hMu hv0 hvLe heFinal hDm hCons
    have hV2 : v ^ 2 ≤ vMax ^ 2 := by nlinarith
    have hKin : (1 / 2) * mu * v ^ 2 ≤ (1 / 2) * mu * vMax ^ 2 := by nlinarith
    linarith
  · intro mChi dm hmPos hmLe hDm mXe vMax mu
    have hDenPos : 0 < mChi + mXe := by dsimp only [mXe]; linarith
    have hMuLe : mu ≤ 1150 * mXe / (1150 + mXe) := by
      dsimp only [mu, mXe] at hDenPos ⊢
      rw [div_le_div_iff₀ hDenPos (by norm_num)]
      nlinarith
    have hV2 : vMax ^ 2 < 681 / 10 ^ 8 := by
      dsimp only [vMax]; norm_num
    have hStep : (1 / 2) * mu * vMax ^ 2 < 377 / 1000000 := by
      have hMuNonneg : 0 ≤ mu := by dsimp only [mu, mXe]; positivity
      have h1 : (1 / 2) * mu * vMax ^ 2 ≤ (1 / 2) * (1150 * mXe / (1150 + mXe)) * vMax ^ 2 := by
        have hV2nn : 0 ≤ vMax ^ 2 := sq_nonneg vMax
        nlinarith
      have h2 : (1 / 2) * (1150 * mXe / (1150 + mXe)) * vMax ^ 2 <
          (1 / 2) * (1150 * mXe / (1150 + mXe)) * (681 / 10 ^ 8) := by
        dsimp only [mXe]
        nlinarith
      have h3 : (1 / 2) * (1150 * mXe / (1150 + mXe)) * (681 / 10 ^ 8) < 377 / 1000000 := by
        dsimp only [mXe]; norm_num
      linarith
    exact ⟨hStep, by linarith⟩

end Spin10UnificationModularFlavorAndStrongCP
end Work
