# Master Checklist of Physics Requirements for Any Candidate Fundamental Theory

This document is a theory-agnostic audit of the major empirical, mathematical, and explanatory obligations on a proposed fundamental theory of physics: the Standard Model, Quantum Field Theory, Quantum Mechanics, Special and General Relativity, Grand Unification, Cosmology, Atomic/Nuclear/Plasma/Condensed Matter Physics, Precision Experimental Bounds, Mathematical Consistency Gates, and the known Unsolved Problems of Standard Physics itself.

Every section separates what nature and experiment already force on any candidate theory from what standard physics itself has not yet derived. A candidate theory does not need to solve every open frontier on day one, but it must never contradict established measurements, must not smuggle in hidden assumptions without labeling them, and must be explicit about which level of closure it achieves on each item.

## Scope and How to Read This Checklist

A **Grand Unified Theory (GUT)** is a narrower claim than a complete fundamental theory: it unifies the strong, weak, and electromagnetic gauge interactions above a scale `M_GUT` and does not by itself have to unify gravity. This checklist covers both a complete fundamental theory (Sections 1 to 19 and 21 to 24) and the model-specific obligations of a GUT (Section 20).

No finite checklist can literally be closed forever because physics is open-ended and new experiments add new constraints. The practical bar is clear: reproduce established observations in every claimed domain, declare all assumptions and domain boundaries, and make falsifiable predictions. A theory need not derive every emergent macroscopic phenomenon directly from microscopic axioms if it demonstrates a controlled, quantitative bridge to the validated effective laws.

**Evidence labels matter.** `Measured`, `Bounded`, `Inferred within a model`, `Theoretical result`, `Conjecture`, and `Open problem` are distinct epistemic categories. Numerical limits depend on datasets, confidence levels, nuisance assumptions, and publication date. Treat quoted figures below as orientation snapshots (anchored to the [2025 Particle Data Group reviews](https://pdg.lbl.gov/2025/) and collaboration analyses) and update against current datasets before running a formal statistical fit.

## Grading Standard for Auditing Any Theory

When scoring any framework (Standard Model + GR, String Theory, Loop Quantum Gravity, Causal Sets, Vibe Theory, or any other proposal) against this list, assign each item one of six mutually exclusive states:

1. **Derived:** Follows mathematically from the bare axioms or update rule with zero added structures or fitted parameters.
2. **Constructed:** Explicitly built using named algebraic, geometric, or dynamical extensions on top of the bare substrate.
3. **Emergent:** Recovered in a controlled infrared, macroscopic, low-energy, or continuum limit with quantified error scaling.
4. **Compatible:** Consistent with the framework at the effective field theory (EFT) level, without a microscopic derivation.
5. **Unresolved:** Not yet accounted for (explicitly tagging whether standard physics also lacks a derivation).
6. **Incompatible:** Contradicted by an experimental bound, an internal inconsistency, or a proved no-go theorem.

---

## 1. Spacetime, Kinematics, and Special Relativity

Any theory must reproduce 3+1-dimensional relativistic spacetime kinematics to extreme precision across 40+ orders of magnitude in energy and distance.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 1.1 | Macroscopic 3+1 dimensions | Why macroscopic spacetime has `3` spatial dimensions and `1` timelike dimension (and why orbits and atoms are stable only in `3+1`D). |
| 1.2 | Minkowski metric signature | Flat-space line element `ds² = −c²dt² + dx² + dy² + dz²` (or opposite sign convention) emerging in the weak-gravity limit. |
| 1.3 | Poincaré invariance `ISO(3,1)` | Exact or emergent invariance under 3 spatial translations, 1 time translation, 3 rotations `SO(3)`, and 3 Lorentz boosts `SO(3,1)`. |
| 1.4 | Universal invariant speed `c` | One universal causal speed limit `c` shared identically by photons, gluons, gravitons, and all massless modes (no species-dependent speed splitting). |
| 1.5 | Relativistic dispersion relation | `E² = p²c² + m²c⁴` for all free particles across energy scales from meV to `10²⁰ eV` ultra-high-energy cosmic rays. |
| 1.6 | Time dilation | Moving clocks tick slower by `Δt = γ Δτ` (`γ = (1 − v²/c²)⁻¹/²`), verified in muon lifetimes, atomic clocks, and particle accelerators. |
| 1.7 | Length contraction | Moving rods contract along their velocity vector by `L = L₀ / γ` with invariant spacetime area. |
| 1.8 | Relativity of simultaneity and foliation independence | Physical observables cannot depend on an arbitrary choice of spacelike slicing (no measurable preferred rest frame). |
| 1.9 | Relativistic velocity addition and aberration | Non-additive boost composition and stellar aberration angles. |
| 1.10 | Relativistic Doppler shift | Longitudinal and transverse Doppler frequency shifts verified in atomic spectroscopy and astrophysics. |
| 1.11 | Thomas precession | Non-commutativity of non-collinear Lorentz boosts producing pure spatial Wigner rotation and the factor-of-`1/2` spin-orbit correction in atoms. |
| 1.12 | Light-cone causality | Zero causal influence outside the forward light cone (strict spacelike commutation of observables). |
| 1.13 | Lorentz invariance violation (LIV) bounds | Vacuum dispersion, vacuum birefringence, and radiative species speed-splitting `|Δc/c|` bounded below `10⁻¹⁵` to `10⁻²⁰` (Crab Nebula synchrotron, GRB photon arrival times, Standard Model Extension bounds). |
| 1.14 | Mass-energy equivalence | Rest energy `E = mc²` governing nuclear binding energy, annihilation, and pair creation. |

---

## 2. Quantum Mechanics Foundations and Quantum Information

Any theory must recover the complete operational structure of quantum mechanics, including every counterintuitive correlation experiment, without introducing superluminal signaling or violating no-go theorems.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 2.1 | Complex Hilbert space and superposition | Linear state space over `ℂ` (or a representation empirically indistinguishable from `ℂ`), consistent with Bell-network experiments that distinguish standard complex quantum theory from real-Hilbert-space quantum theory under stated network and dimensional assumptions. |
| 2.2 | Projective ray invariance | Global phase multiplication `|ψ⟩ → e^{iθ}|ψ⟩` leaves every physical observable invariant. |
| 2.3 | Unitary time evolution | Norm-preserving, reversible dynamics `U†U = I` (Schrödinger / Heisenberg / interaction pictures) for closed systems. |
| 2.4 | Born rule | Measurement outcome probabilities `P(k) = |⟨k|ψ⟩|²` (or `Tr(ρ E_k)` for POVMs) across arbitrary bases and dimensions. |
| 2.5 | Composite tensor product structure | Independent subsystems combine via tensor products `ℋ_A ⊗ ℋ_B` (strict associativity of multi-party composition), generating exponential state-space growth `d^N`. |
| 2.6 | Non-commuting observables and canonical commutation | `[x̂, p̂] = iℏ` and `[J_i, J_j] = iℏ ε_{ijk} J_k`. |
| 2.7 | Heisenberg and Robertson-Schrödinger uncertainty | `Δx Δp ≥ ℏ/2` as an intrinsic property of states (Fourier duality), not merely clumsy measurement disturbance. |
| 2.8 | Quantum interference and double-slit diffraction | Single-particle build-up of interference fringes, phase cancellation, and exact visibility-distinguishability tradeoff `V² + D² ≤ 1`. |
| 2.9 | Quantum tunneling and evanescent waves | Exponential barrier penetration, Gamow alpha-decay law, Josephson tunneling, and scanning tunneling microscopy. |
| 2.10 | Quantum Zeno and anti-Zeno effects | Frequent projective checks suppress short-time quadratic decay `1 − (ΔE t / ℏ)²` (and accelerate decay in specific spectral windows). |
| 2.11 | Quantum entanglement | Non-separable multi-party states whose reduced subsystems are mixed even when the global state is pure. |
| 2.12 | Bell inequality violations (CHSH, CGLMP, GHZ, Hardy) | Loophole-free violation of local hidden-variable bounds up to the Tsirelson ceiling `S = 2√2` (qubits) and `CGLMP_d` (qudits), plus all-versus-nothing GHZ contradictions. |
| 2.13 | Operational no-signaling | Reduced density matrix `ρ_A = Tr_B(ρ_{AB})` is strictly independent of any local unitary or measurement choice performed at spacelike-separated `B`. |
| 2.14 | Kochen-Specker contextuality | Observables cannot possess pre-assigned, context-independent values in dimension `d ≥ 3` (Peres-Mermin square, Cabello 18-ray proof, KCBS 5-cycle). |
| 2.15 | Delayed-choice and quantum eraser experiments | Conditional coincidence fringes appear only upon classical correlation with eraser records, with zero retrocausal change to marginal detections. |
| 2.16 | No-cloning and no-deleting theorems | Impossibility of copying or erasing an unknown quantum state unitarily. |
| 2.17 | Quantum teleportation and entanglement swapping | Exact state transfer via Bell measurement plus classical communication, and entangling two particles that never directly interacted. |
| 2.18 | Identical particles and exchange symmetry | Complete indistinguishability of identical particles, forcing symmetric (boson) or antisymmetric (fermion) multi-particle states (and anyonic braiding in 2+1D). |
| 2.19 | Density matrices, POVMs, and CPTP channels | Open-system evolution via Kraus operators, Stinespring dilation, and Gorini-Kossakowski-Sudarshan-Lindblad master equations. |
| 2.20 | Decoherence, einselection, and quantum Darwinism | Rapid suppression of off-diagonal coherences in pointer bases and redundant environmental broadcasting of classical records. |
| 2.21 | Lüders update and repeatable measurements | Sequential compatible measurements agree and obey projector update rules. |
| 2.22 | Quantum error correction and fault tolerance | Stabilizer and qLDPC codes, Knill-Laflamme recovery conditions, threshold theorem, transversal gate limits (Eastin-Knill theorem), and magic-state distillation. |
| 2.23 | Quantum thermodynamics and information bounds | Landauer's principle `ΔQ ≥ k_B T ln 2`, Crooks fluctuation theorem, Jarzynski equality, KMS thermal states, and Holevo / Bekenstein information bounds. |
| 2.24 | Quantum speed limits | Mandelstam-Tamm and Margolus-Levitin bounds on minimum orthogonalization time. |
| 2.25 | Measurement and single-outcome actualization | Operational Born probabilities, reproducible records, decoherence, and no-signaling are empirical requirements. Single-outcome actualization is an interpretation-dependent foundational question, so any theory must state its measurement postulate and Frauchiger-Renner / Wigner's friend trade-offs clearly without presenting an unsettled interpretation as consensus fact. |

---

## 3. Relativistic Quantum Field Theory Machinery

Combining quantum mechanics with special relativity forces variable particle numbers, antiparticles, fields, and strict analytic and unitarity structures.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 3.1 | Fock space and particle creation/annihilation | Multi-particle Hilbert space with creation and annihilation operators `a†_p, a_p` obeying canonical commutation (CCR) or anticommutation (CAR) relations. |
| 3.2 | Wigner classification of particles | All elementary particles correspond to unitary irreducible representations of the Poincaré group `ISO(3,1)` labeled by mass `m ≥ 0` and spin `s` (or helicity `±h` for `m = 0`). |
| 3.3 | Microcausality vs operational no-signaling | Local bosonic fields commute `[φ(x), φ(y)] = 0` and fermionic fields anticommute `{ψ(x), ψ̄(y)} = 0` at spacelike separation `(x − y)² < 0` in standard relativistic QFT. Distinguish this structural QFT condition from the empirical requirement of observable no-signaling (without conflating it with a metaphysical ban on nonlocal ontologies). |
| 3.4 | Spin-statistics theorem | Integer-spin fields obey Bose-Einstein statistics and half-integer-spin fields obey Fermi-Dirac statistics (Pauli exclusion), forced by Lorentz invariance, locality, and vacuum stability. |
| 3.5 | CPT theorem | Exact invariance of any local, Lorentz-invariant, unitary QFT under the combined action of Charge conjugation (`C`), Parity (`P`), and Time reversal (`T`), forcing identical particle-antiparticle masses and lifetimes. |
| 3.6 | Antimatter and charge conjugation | Every charged particle has an antiparticle of equal mass, equal spin, and opposite internal charges, with pair creation and annihilation. |
| 3.7 | Relativistic free field equations | Klein-Gordon (spin 0), Weyl / Dirac / Majorana (spin 1/2), Maxwell / Proca / Yang-Mills (spin 1), and linearized Fierz-Pauli (spin 2). |
| 3.8 | Cluster decomposition | Distant experiments decouple exponentially (for gapped theories) or as inverse powers (for massless theories), ensuring local physics does not depend on distant events. |
| 3.9 | Path integral and sum over histories | Transition amplitudes as functional integrals `∫ 𝒟φ e^{iS[φ]/ℏ}`, Schwinger-Dyson equations, and stationary-phase recovery of classical Euler-Lagrange equations. |
| 3.10 | Wick rotation and Euclidean-Lorentzian equivalence | Analytic continuation between Minkowski and Euclidean signatures governed by the Osterwalder-Schrader axioms (especially reflection positivity). |
| 3.11 | S-matrix, LSZ reduction, and cross sections | Extracting physical scattering amplitudes, decay widths, and resonances from time-ordered correlation functions. |
| 3.12 | S-matrix unitarity and optical theorem | `S†S = I` forcing `2 Im ℳ(i → i) = ∑_f |ℳ(i → f)|²` and Froissart high-energy cross-section bounds. |
| 3.13 | Crossing symmetry and analyticity | Particle-antiparticle crossing relations, Mandelstam dispersion relations, and causality positivity bounds on EFT Wilson coefficients. |
| 3.14 | Källén-Lehmann spectral representation | Positive spectral density `ρ(s) ≥ 0` decomposing exact two-point functions into isolated 1-particle poles plus multi-particle branch cuts. |
| 3.15 | Perturbation theory and radiative loops | Systematic loop expansion (tree, 1-loop, multi-loop), virtual off-shell propagators, and radiative corrections matching precision experiments. |
| 3.16 | Symmetries and Noether's theorems | Continuous global symmetries yield conserved currents `∂_μ J^μ = 0` and charges (Noether I), while local gauge symmetries yield constraints and Bianchi identities (Noether II). |
| 3.17 | Gauge fixing, Faddeev-Popov ghosts, and BRST symmetry | Removing redundant gauge degrees of freedom while preserving unitarity (`Q_B² = 0`, physical subspace `ker Q_B / im Q_B`, Kugo-Ojima quartet mechanism, Gribov horizon awareness). |
| 3.18 | Ward-Takahashi and Slavnov-Taylor identities | Exact all-orders relations between Green's functions protecting gauge invariance and longitudinal decoupling. |
| 3.19 | Bound states and Bethe-Salpeter / Lüscher spectroscopy | Non-perturbative poles below threshold (positronium, hydrogen, quarkonia, hadrons) and finite-volume energy-shift extraction of scattering phase shifts. |
| 3.20 | Algebraic QFT and modular structure | Haag-Kastler net of local algebras, Reeh-Schlieder theorem, Tomita-Takesaki modular operators, and Bisognano-Wichmann thermal Rindler wedges. |
| 3.21 | Spontaneous symmetry breaking and Goldstone's theorem | Degenerate vacua breaking continuous global symmetry produce massless Nambu-Goldstone bosons (`#` governed by Type-A / Type-B counting), while local breaking triggers the Anderson-Higgs mechanism. |
| 3.22 | Thermal and finite-density QFT | Matsubara imaginary-time formalism, Schwinger-Keldysh real-time closed-time-path formalism, Debye screening, and plasma collective modes. |

---

## 4. Renormalization, Effective Field Theory, and Scale

Physics looks radically different at `10⁻¹⁹ m` than at `1 m`, yet connects smoothly across scales. Any fundamental theory must reproduce the renormalization group structure of nature.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 4.1 | UV finiteness or controlled regularization | Clear handling of short-distance (UV) behavior, whether via a fundamental cutoff/lattice, string scale, or asymptotic safety, without breaking low-energy symmetries. |
| 4.2 | Wilsonian coarse-graining | Integrating out high-energy modes generates a local effective action at lower energies with running couplings. |
| 4.3 | Callan-Symanzik equation and beta functions | Scale dependence `μ d g_i / dμ = β_i(g)` accurately reproducing the measured running of `α_EM(Q²)`, `α_s(Q²)`, and `sin²θ_W(Q²)`. |
| 4.4 | Asymptotic freedom | Negative beta function for non-Abelian gauge theories (`SU(3)_c` with `N_f ≤ 16`) making quarks nearly free at high energy. |
| 4.5 | Dimensional transmutation | Generation of a physical mass scale (`Λ_QCD ≈ 200–340 MeV`) from a dimensionless coupling in a classically scale-invariant theory. |
| 4.6 | Anomalous dimensions and operator mixing | Quantum scaling shifts of composite operators under RG flow. |
| 4.7 | Decoupling theorem (Appelquist-Carazzone) | Heavy particles of mass `M ≫ E` decouple from low-energy physics except through renormalizations and `1/M^n`-suppressed higher-dimension operators (noting chiral/Higgs non-decoupling exceptions). |
| 4.8 | Standard Model Effective Field Theory (SMEFT) | Suppression of unobserved dimension-5 (Weinberg neutrino mass) and dimension-6 (proton decay, FCNC, dipole) operators consistent with current collider and precision bounds. |
| 4.9 | Operator Product Expansion (OPE) | Short-distance product of local operators expands into local composite operators with calculable Wilson coefficients. |
| 4.10 | IR finiteness (Bloch-Nordsieck and KLN theorems) | Exact cancellation of soft and collinear infrared divergences between virtual loops and real massless emission in inclusive observables. |
| 4.11 | Landau poles and triviality | Addressing the UV behavior of `U(1)_Y` hypercharge and `φ⁴` scalar self-coupling (avoiding inconsistency below the Planck or UV completion scale). |
| 4.12 | Fixed points and universality | IR/UV fixed points explaining why microscopic lattice or short-distance details vanish in universal critical exponents. |

---

## 5. Standard Model Gauge Group, Matter Content, and Anomalies

Every known elementary particle and non-gravitational force fits into one tight, chiral gauge structure with remarkably rigid consistency constraints.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 5.1 | Exact Standard Model gauge group | `G_SM = (SU(3)_c × SU(2)_L × U(1)_Y) / ℤ₆` (or one of the empirically allowed discrete center quotients `ℤ_1, ℤ_2, ℤ_3, ℤ_6`, matching observed representations). |
| 5.2 | Gauge boson spectrum | Exactly `12` spin-1 gauge mediators: `8` massless gluons (`SU(3)_c`), `3` massive weak bosons (`W⁺, W⁻, Z⁰`), and `1` massless photon (`γ`). |
| 5.3 | Fermion representation per generation | Exactly `15` chiral Weyl fermions per generation (`Q_L (3,2,+1/6)`, `u_R (3,1,+2/3)`, `d_R (3,1,−1/3)`, `L_L (1,2,−1/2)`, `e_R (1,1,−1)`), plus optional gauge-singlet right-handed neutrino `ν_R (1,1,0)`. |
| 5.4 | Three fermion generations | Three observed light families (`(e, ν_e, u, d)`, `(μ, ν_μ, c, s)`, `(τ, ν_τ, t, b)`) with `N_ν = 2.984 ± 0.008` from LEP `Z`-boson invisible width and strong constraints against a perturbative 4th generation. |
| 5.5 | Exact chirality of the weak interaction | Only left-handed fermions (and right-handed antifermions) couple to `SU(2)_L` charged currents (`V − A` maximal parity violation in weak decays). |
| 5.6 | Electric charge quantization | `Q = T₃ + Y` yielding fractional quark charges `+2/3, −1/3`, integer lepton charges `−1, 0`, and proton-electron neutrality bounded by `|q_p + q_e| < 10⁻²¹`. |
| 5.7 | Scalar Higgs doublet | One complex `SU(2)_L` doublet `H (1, 2, +1/2)` producing one physical CP-even spin-0 Higgs boson `h` near `125.25 GeV`. |
| 5.8 | Perturbative gauge anomaly cancellation | Exact cancellation of `[SU(3)_c]² U(1)_Y`, `[SU(2)_L]² U(1)_Y`, `[U(1)_Y]³`, and `[SU(3)_c]³` within every generation independently. |
| 5.9 | Mixed gauge-gravitational anomaly cancellation | Exact vanishing of `Tr(Y) = 0` (`[grav]² U(1)_Y`) per generation. |
| 5.10 | Global Witten `SU(2)_L` anomaly cancellation | Even number (`4` per generation: `3` quark colors + `1` lepton) of `SU(2)_L` Weyl doublets so `π₄(SU(2)) = ℤ₂` does not make the path integral vanish identically. |
| 5.11 | Proton stability bound | Baryon-number conservation as an accidental symmetry at dimension 4, satisfying `τ(p → e⁺π⁰) > 2.4 × 10³⁴ yr` (Super-Kamiokande), which rules out minimal non-SUSY `SU(5)`. |

---

## 6. Quantum Electrodynamics (QED) and Electromagnetism

QED is the most precisely tested theory in human history. Any candidate framework must reproduce both classical electromagnetism and multi-loop QED precision.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 6.1 | Maxwell's equations | Recovery of Gauss's law, absence of observed free magnetic monopoles (`∇ · B = 0`, or ultra-heavy monopoles bounded by Parker/IceCube limits), Faraday induction, and Ampère-Maxwell displacement current. |
| 6.2 | Two transverse massless photon polarizations | Photon mass bound `m_γ < 10⁻¹⁸ eV` and absence of longitudinal polarization in vacuum. |
| 6.3 | Coulomb's law and Lorentz force | Inverse-square `1/r²` electrostatic force (deviation `|δ| < 10⁻¹⁶`) and `F = q(E + v × B)`. |
| 6.4 | Aharonov-Bohm effect and Berry phase | Measurable gauge-invariant holonomy `exp(i q/ℏ ∮ A · dx)` around field-free flux tubes and adiabatic geometric phase. |
| 6.5 | Anomalous magnetic moment `(g − 2)` | Electron `a_e = (g − 2)/2` agreeing with experiment to `~12` significant figures (5-loop QED + hadronic/EW corrections), and muon `a_μ` matching precision hadronic/lattice evaluations. |
| 6.6 | Lamb shift | `2S_{1/2} − 2P_{1/2}` hydrogen splitting (`~1057 MHz`) from vacuum fluctuations and electron self-energy. |
| 6.7 | Vacuum polarization and running `α(Q²)` | Screening of bare electric charge from `α⁻¹(0) ≈ 137.036` to `α⁻¹(M_Z) ≈ 127.95`. |
| 6.8 | Casimir effect | Measurable attractive force between conducting plates from boundary-modified vacuum modes. |
| 6.9 | Nonlinear QED effects | Euler-Heisenberg light-by-light scattering (observed in Pb-Pb ultra-peripheral collisions at LHC), Delbrück scattering, and Schwinger pair production at `E_crit = m_e²c³/(eℏ)`. |
| 6.10 | Compton, Bhabha, Møller, and pair-production cross sections | Accurate tree and radiative scattering rates across energy scales. |
| 6.11 | Landau levels and quantum Hall quantization | Magnetic translation algebra, quantized Landau degeneracy, and integer/fractional Hall conductance `σ_{xy} = ν e²/h` to `10⁻⁹` precision. |

---

## 7. Electroweak Theory, Higgs Mechanism, and Flavor Physics

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 7.1 | Electroweak symmetry breaking (EWSB) | Spontaneous breaking `SU(2)_L × U(1)_Y → U(1)_EM` at vacuum expectation value `v ≈ 246.22 GeV`. |
| 7.2 | `W±` and `Z⁰` masses and Weinberg mixing | Photon-`Z` mixing angle `sin²θ_W(M_Z) ≈ 0.2312`, `M_W ≈ 80.37 GeV`, `M_Z ≈ 91.19 GeV`, and massless photon. |
| 7.3 | Custodial symmetry and `ρ` parameter | Tree-level `ρ = M_W²/(M_Z² cos²θ_W) = 1` with calculable radiative corrections sensitive to `m_t²` and `ln(m_H)`. |
| 7.4 | Electroweak precision observables (EWPO) | Agreement with LEP/SLD/LHC `Z`-pole asymmetries, partial widths, `W` width, and Peskin-Takeuchi `S, T, U` oblique parameters. |
| 7.5 | Neutral weak currents | Flavor-conserving `Z⁰` exchange observed in neutrino scattering and atomic parity violation. |
| 7.6 | Higgs boson properties | Spin-0, CP-even Higgs mass `m_H ≈ 125.25 GeV`, linear mass-proportional couplings to `t, b, τ, μ, W, Z`, loop-induced `gg → H` and `H → γγ` rates, and bounded self-coupling `λ_H`. |
| 7.7 | Longitudinal `W_L W_L` scattering unitarity | Exact Higgs cancellation of high-energy `E²/v²` unitarity violation (Goldstone boson equivalence theorem). |
| 7.8 | Electroweak vacuum metastability | Running of `λ_H(μ)` turning slightly negative near `10¹⁰–10¹¹ GeV` for central `m_t, m_H`, giving a lifetime vastly exceeding the age of the universe (or new physics stabilizing it). |
| 7.9 | Weak decays and Fermi theory | Low-energy 4-fermion effective coupling `G_F / √2 = g² / (8 M_W²)` governing muon decay, neutron beta decay (`τ_n ≈ 878 s`), and pion helicity suppression (`Γ(π → eν) / Γ(π → μν) ≈ 1.23 × 10⁻⁴`). |
| 7.10 | Charged fermion mass hierarchy | Nine quark and charged-lepton masses spanning ~`6` orders of magnitude from `m_e ≈ 0.511 MeV` to `m_t ≈ 172.7 GeV`. |
| 7.11 | CKM quark mixing matrix | Unitary `3 × 3` flavor mixing between weak and mass eigenstates (`3` angles + `1` CP-violating phase, hierarchical Wolfenstein structure). |
| 7.12 | CP violation in quark sector | Nonzero Jarlskog invariant `J ≈ 3.1 × 10⁻⁵` explaining indirect (`ε_K`) and direct (`ε'_K`) CP violation in kaons and `B`-meson mixing/decays. |
| 7.13 | GIM mechanism and FCNC suppression | Absence of tree-level flavor-changing neutral currents and strong loop suppression of `K_L → μ⁺μ⁻`, `b → sγ`, and `K⁰–K̄⁰`, `B⁰–B̄⁰`, `B_s⁰–B̄_s⁰`, `D⁰–D̄⁰` mixing. |
| 7.14 | Charged lepton flavor conservation bounds | Extreme suppression of `μ → eγ` (`< 4.2 × 10⁻¹³`), `μ → 3e`, and `μ → e` conversion. |
| 7.15 | Electric dipole moment (EDM) bounds | Electron EDM `|d_e| < 4.1 × 10⁻³⁰ e·cm` and mercury/neutron EDM bounds severely constraining new CP-violating phases. |

---

## 8. Neutrino Physics

Neutrino oscillations are the cleanest laboratory proof of physics beyond the minimal massless-neutrino Standard Model.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 8.1 | Nonzero neutrino masses | At least two neutrino mass eigenstates are strictly massive (`m_ν ≪ m_e`, at least `6` orders of magnitude below the electron). |
| 8.2 | Mass-squared splittings | Solar `Δm²₂₁ ≈ 7.4 × 10⁻⁵ eV²` and atmospheric `|Δm²₃₂| ≈ 2.5 × 10⁻³ eV²`. |
| 8.3 | PMNS mixing matrix | Three large mixing angles (`θ₁₂ ≈ 33°`, `θ₂₃ ≈ 45°`, `θ₁₃ ≈ 8.6°`), sharply contrasting with small CKM quark angles. |
| 8.4 | Vacuum oscillations and MSW matter effect | Flavor oscillation probabilities over baseline `L/E` and resonant matter enhancement explaining the solar neutrino flux (SNO, Super-K, KamLAND, Daya Bay, T2K, NOvA). |
| 8.5 | Absolute mass scale and cosmological sum | Direct kinematic limit `m_β < 0.45 eV` (KATRIN) and model-dependent cosmological bounds on `∑ m_ν`. |
| 8.6 | Mass ordering and leptonic CP phase | Accounting for normal vs inverted ordering and the Dirac CP phase `δ_CP` (still unsettled experimentally, targeted by DUNE and Hyper-K). |
| 8.7 | Dirac vs Majorana nature | Unsettled experimentally. Any proposed neutrino-mass mechanism (Type-I/II/III seesaw, radiative, or tiny Dirac Yukawa) must stay consistent with neutrinoless double-beta decay (`0νββ`) half-life limits (`> 10²⁶ yr`). |

---

## 9. Quantum Chromodynamics (QCD) and Strong Interactions

QCD is the prime testing ground for non-perturbative dynamics, strong coupling, confinement, and emergent mass.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 9.1 | `SU(3)_c` non-Abelian color gauge theory | Self-interacting gluons carrying color-anticolor charge with exact triple- and quartic-gluon vertices. |
| 9.2 | Asymptotic freedom and running `α_s(Q²)` | Measured decrease of `α_s` from `~0.3` at `m_τ` to `0.1180` at `M_Z` and `< 0.09` at TeV scales. |
| 9.3 | Color confinement and Wilson area law | Absence of isolated free quarks or gluons, linear static `qq̄` potential `V(r) ≈ −4α_s/(3r) + σ r` with string tension `√σ ≈ 440 MeV`, and string breaking with dynamical quarks. |
| 9.4 | Yang-Mills mass gap and glueballs | Strictly positive mass gap `Δ > 0` in pure `SU(3)` gauge theory with lightest scalar glueball `0⁺⁺` near `~1.6–1.7 GeV`. |
| 9.5 | Spontaneous chiral symmetry breaking | Vacuum quark condensate `⟨q̄q⟩ ≠ 0` breaking `SU(2)_L × SU(2)_R → SU(2)_V` (and approximate `SU(3)_V`). |
| 9.6 | Light pions and GMOR relation | Pions, kaons, and `η` as pseudo-Nambu-Goldstone bosons obeying `m_π² f_π² = −(m_u + m_d)⟨q̄q⟩` and chiral perturbation theory (`χPT`). |
| 9.7 | `U(1)_A` axial anomaly and `η'` mass | Why the `η'` meson (`958 MeV`) is far heavier than the pion via QCD topological susceptibility (Witten-Veneziano formula). |
| 9.8 | Origin of ordinary nucleon mass | ~99% of proton and neutron mass (`~938 MeV`) arising dynamically from gluon kinetic energy and the QCD trace anomaly `T^μ_μ = (β(g)/(2g)) F² + (1 + γ_m) ∑ m_f q̄_f q_f`, not from Higgs quark masses. |
| 9.9 | Full hadron spectrum | Accurate reproduction of ground and excited baryons (`p, n, Δ, Λ, Σ, Ξ, Ω`), light mesons (`π, K, ρ, ω, φ`), heavy quarkonia (`J/ψ, Υ`), and exotic multiquark states (`X, Y, Z`, tetraquarks, pentaquarks). |
| 9.10 | Deep inelastic scattering and parton structure | Bjorken scaling, quark/gluon parton distribution functions (PDFs), DGLAP evolution, proton spin decomposition (Ji / Jaffe-Manohar sum rules), and `R = σ(e⁺e⁻ → hadrons)/σ(e⁺e⁻ → μ⁺μ⁻)` proving `N_c = 3`. |
| 9.11 | Jets and hadronization | Collimated multi-hadron jets from high-energy quarks/gluons (3-jet discovery of the gluon). |
| 9.12 | Quark-gluon plasma (QGP) | Smooth deconfinement and chiral-restoration crossover at `T_c ≈ 156 MeV` (`μ_B = 0`), nearly ideal fluid viscosity `η/s` close to `1/(4π)`, jet quenching, and `J/ψ` suppression (RHIC / LHC). |
| 9.13 | Finite-density QCD and neutron stars | Cold dense nuclear matter equation of state supporting `≥ 2.1 M_⊙` neutron stars (and addressing the lattice sign problem at `μ_B > 0`). |
| 9.14 | Strong CP constraint | Explaining why the QCD topological angle satisfies `|θ̄| < 10⁻¹⁰` from neutron EDM measurements (`|d_n| < 1.8 × 10⁻²⁶ e·cm`) despite `O(1)` CKM CP violation. |

---

## 10. Topology, Nonperturbative Physics, and Generalized Symmetries

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 10.1 | Instantons and `θ`-vacua | Finite-action Euclidean tunneling solutions (`π₃(SU(N)) = ℤ`) shifting Chern-Simons number by `ΔN_CS = ±1`. |
| 10.2 | Electroweak sphalerons | Finite-temperature over-the-barrier transitions violating `B + L` while conserving `B − L`, active above the electroweak crossover. |
| 10.3 | Lattice chiral fermions | Overcoming the Nielsen-Ninomiya doubling theorem (via Ginsparg-Wilson / Neuberger overlap / domain-wall fermions or symmetric mass generation) without destroying reflection positivity or anomaly structure. |
| 10.4 | `'t Hooft` anomaly matching and inflow | RG invariance of global `'t Hooft` anomalies constraining IR phases (confinement vs chiral breaking vs gapless modes) and bulk-boundary anomaly inflow. |
| 10.5 | Solitons, monopoles, vortices, and Skyrmions | Topologically stabilized field configurations (Dirac quantization `eg = 2πn`, 't Hooft-Polyakov monopoles, Abrikosov-Nielsen-Olesen vortices, Skyrmion baryons). |
| 10.6 | Higher-form and center symmetries | 1-form `ℤ_N` center symmetry of pure `SU(N)` Yang-Mills, Polyakov-loop confinement order parameter, and non-invertible symmetries in QFT. |
| 10.7 | Dualities and exact non-perturbative relations | Kramers-Wannier duality, electric-magnetic duality, bosonization (1+1D exact, 2+1D / 3+1D flux-attachment bosonization), and resurgent trans-series behavior of divergent perturbation series. |

---

## 11. Classical General Relativity and Gravitation

Any fundamental theory must recover Einstein's nonlinear gravitational dynamics across solar-system, binary-pulsar, black-hole, and gravitational-wave regimes.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 11.1 | Equivalence principle (WEP, EEP, SEP) | Universal free fall independent of composition or binding energy (MICROSCOPE test to `~10⁻¹⁵`), local Lorentz invariance, and local position invariance. |
| 11.2 | Diffeomorphism invariance / general covariance | Physical predictions depend only on intrinsic geometry and relational observables, not coordinate labels. |
| 11.3 | Einstein field equations | Nonlinear dynamical curvature `G_μν + Λg_μν = (8πG/c⁴) T_μν` with conserved stress-energy `∇^μ T_μν = 0` (Bianchi identity). |
| 11.4 | Newtonian and post-Newtonian (PPN) limits | Inverse-square `1/r²` gravity (tested down to `~50 μm`), PPN parameters `|γ − 1| < 2.3 × 10⁻⁵` (Cassini Shapiro delay) and `|β − 1| < 8 × 10⁻⁵`. |
| 11.5 | Classical solar-system tests | Gravitational redshift (Pound-Rebka, GPS satellites), solar light deflection (`1.75"`), Mercury perihelion precession (`43"`/century), and Gravity Probe B geodetic + Lense-Thirring frame dragging. |
| 11.6 | Black hole geometries (Schwarzschild and Kerr) | Exterior metrics, event horizons, ergospheres, photon spheres (`3GM`), ISCO (`6GM`), Buchdahl compactness limit (`8/9`), and Event Horizon Telescope shadow geometry. |
| 11.7 | Gravitational waves | Two massless tensor polarizations (`+` and `×`, zero scalar/vector breathing modes in GR), propagation speed `|c_g/c − 1| < 10⁻¹⁵` (GW170817), dispersion bounds, Peters-Mathews quadrupole energy loss (Hulse-Taylor binary pulsar), and nonlinear merger/ringdown waveforms (LIGO/Virgo/KAGRA). |
| 11.8 | Gravitational lensing | Strong lensing arcs, Einstein rings, microlensing, and weak-lensing cosmic shear. |
| 11.9 | Asymptotic symmetries and gravitational memory | ADM / Bondi energy positivity, BMS supertranslations at null infinity `ℐ⁺`, and nonlinear Christodoulou gravitational-wave memory. |

---

## 12. Semiclassical and Quantum Gravity

Where quantum mechanics and curved spacetime overlap, sharp theoretical consistency targets and conjectural diagnostics narrow every candidate UV completion. Note that items `12.3` through `12.12` are theoretical targets or conjectural diagnostics rather than laboratory-measured benchmarks on the same footing as atomic spectra.

| # | Requirement | Status | What Must Be Accounted For |
| :---: | :--- | :---: | :--- |
| 12.1 | Massless spin-2 graviton and Weinberg soft theorem | Theoretical | Universal gravitational coupling of a massless spin-2 particle automatically forces the equivalence principle and diffeomorphism invariance at low energy. |
| 12.2 | Quantum EFT corrections to gravity | Theoretical | Perturbative Einstein-Hilbert gravity is a valid low-energy EFT below `M_P ≈ 1.22 × 10¹⁹ GeV` with calculable 1-loop universal quantum corrections to Newton's potential (`~Gℏ/(r³c³)`), while requiring UV completion above `M_P`. |
| 12.3 | Unruh effect | Theoretical | Uniformly accelerated observers detect a thermal bath at `T_U = ℏa/(2πck_B)` in the inertial Minkowski vacuum. |
| 12.4 | Hawking radiation | Theoretical | Black holes radiate thermally at `T_H = ℏc³/(8πGMk_B)` (with greybody factors) and lose mass over time. |
| 12.5 | Bekenstein-Hawking black hole entropy | Theoretical target | Microstate counting reproducing `S_BH = k_B c³ A / (4 G ℏ)`, capturing both area scaling and the `1/4` coefficient plus universal logarithmic corrections (still an open target in 3+1D realistic quantum gravity). |
| 12.6 | Black hole information preservation and Page curve | Open target | Unitary evaporation reconciling Hawking radiation with quantum unitarity (Page curve turning over at Page time, avoiding remnants/firewalls or explaining horizon structure cleanly). |
| 12.7 | Holographic and covariant entropy bounds | Theoretical / Conjectural | Bekenstein bound and Bousso covariant entropy bound limiting the entropy of a region by its boundary area in Planck units. |
| 12.8 | Quantum superposition of spacetime and backreaction | Open target | Consistent evolution when a massive body is placed in a spatial quantum superposition (`|x_1⟩ + |x_2⟩`), avoiding classical-quantum signaling paradoxes (e.g., gravitating-entanglement witness tests). |
| 12.9 | Singularity resolution | Open target | Non-singular microscopic description replacing the classical `r = 0` black hole singularity and `t = 0` Big Bang singularity. |
| 12.10 | Background independence and dynamical geometry | Open target | Geometry must respond dynamically to quantum matter rather than sitting on a rigid, unbackreacting stage. |
| 12.11 | UV scattering unitarity and causality positivity | Theoretical | High-energy (`√s ≥ M_P`) gravitational scattering must stay unitary without ghosts, tachyons, acausal time advances (Camanho-Edelstein-Maldacena-Zhiboedov bound), or violation of dispersion positivity. |
| 12.12 | Global-symmetry and swampland diagnostics | Conjectural diagnostic | Influential quantum-gravity conjectures (absence of exact global symmetries, completeness of the charge spectrum, weak gravity conjecture) used as consistency diagnostics rather than proved universal theorems. |

---

## 13. Cosmology and Astrophysics

A fundamental theory must explain the observed universe from its earliest seconds to large-scale cosmic structure. Note that the standard roles of inflation, dark matter, and dark energy are well supported by converging data, while their underlying microscopic identities remain open.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 13.1 | Expanding FLRW spacetime | Friedmann equations, Hubble-Lemaître expansion, cosmological redshift, and cosmic age (`~13.8 Gyr`). |
| 13.2 | Cosmic Microwave Background (CMB) | Near-perfect `2.7255 K` blackbody spectrum, acoustic peak locations and heights in `TT`, `TE`, `EE` polarization spectra, and damping tail (COBE, WMAP, Planck, ACT, SPT). |
| 13.3 | Primordial perturbations | Nearly scale-invariant adiabatic Gaussian fluctuations (`A_s ≈ 2.1 × 10⁻⁹`, spectral tilt `n_s ≈ 0.965`, non-Gaussianity `|f_NL| ≲ 5`, tensor-to-scalar bound `r < 0.036`). |
| 13.4 | Big Bang Nucleosynthesis (BBN) | Primordial abundances of `D`, `³He`, `⁴He`, and `⁷Li` matching baryon density `Ω_b h² ≈ 0.0224` and `N_eff ≈ 3.0`, keeping the lithium discrepancy distinct from the tight deuterium/helium match. |
| 13.5 | Large-scale structure and BAO | Gravitational instability forming the cosmic web, baryon acoustic oscillation ruler (`~147 Mpc`), galaxy clustering, and Lyman-alpha forest. |
| 13.6 | Dark matter (`Ω_dm ≈ 0.265`) | Accounting for flat galaxy rotation curves, cluster dynamics, Bullet Cluster weak-lensing offset, CMB odd/even peak ratios, and structure formation (via particle dark matter, primordial black holes, or any alternative passing the full CMB + lensing + structure data). |
| 13.7 | Dark energy / cosmic acceleration (`Ω_Λ ≈ 0.685`) | Late-time accelerated expansion (`w ≈ −1`) observed in Type Ia supernovae, BAO, and CMB lensing, plus confronting the `~10¹²⁰` vacuum-energy discrepancy. |
| 13.8 | Baryon asymmetry of the universe | Explaining `η_B = (n_B − n_B̄)/n_γ ≈ 6.1 × 10⁻¹⁰` via the three Sakharov conditions (baryon-number violation, `C` and `CP` violation, departure from thermal equilibrium) beyond the insufficient Standard Model EW crossover. |
| 13.9 | Horizon, flatness, and relic problems | Explaining large-scale thermal uniformity, spatial flatness `|Ω_k| < 0.005`, and absence of overabundant magnetic monopoles (inflation or an observationally viable alternative). |
| 13.10 | Low-entropy initial state and arrow of time | Why the early universe began with extraordinarily low gravitational (Weyl curvature) entropy despite thermal matter equilibrium. |
| 13.11 | Relativistic astrophysics | Stellar fusion chains, white-dwarf Chandrasekhar limit (`~1.4 M_⊙`), neutron-star mass-radius relation (`M_max > 2.1 M_⊙`), core-collapse supernovae, compact-object kilonovae (`r`-process heavy elements), and cosmic-ray GZK cutoff (`~5 × 10¹⁹ eV`). |
| 13.12 | Active cosmological tensions | Honest tracking of the Hubble tension (`H₀` local vs CMB), `S₈` growth tension, and DESI DR2 hints of evolving dark energy without treating hints as established discoveries or overfitting systematics. |

---

## 14. Atomic, Molecular, Optical, and Nuclear Physics

The macroscopic world of chemistry, light, and nuclei is an immediate quantitative test of low-energy QED, QCD, and quantum statistics.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 14.1 | Stability of matter | Why atoms do not collapse and bulk matter has extensive energy `E ≥ −C N` (Dyson-Lenard / Lieb-Thirring theorem, requiring Pauli exclusion for electrons plus Coulomb interactions). |
| 14.2 | Atomic spectra and Dirac-Coulomb precision | Rydberg levels, fine structure (`α⁴ m c²`), hyperfine `21 cm` hydrogen line, Zeeman and Stark effects, and selection rules. |
| 14.3 | Periodic table and chemical bonding | Shell filling, Pauli exclusion, Hund's rules, covalent/ionic/metallic/hydrogen/van der Waals bonds, molecular orbitals, and 3D molecular geometry. |
| 14.4 | Quantum optics and light-matter interaction | Spontaneous and stimulated emission (Einstein `A, B` coefficients), coherent and squeezed states, Hong-Ou-Mandel two-photon interference, Rabi oscillations, and cavity QED. |
| 14.5 | Nuclear binding and shell structure | Residual strong nuclear force (`π, ρ, ω` exchange + 3-body forces), binding-energy curve peaking at `⁵⁶Fe`, nuclear magic numbers (`2, 8, 20, 28, 50, 82, 126`), and drip lines. |
| 14.6 | Radioactive decay and nuclear reactions | Exponential decay laws (plus short-time/long-time non-exponential regimes), alpha tunneling, beta weak decay, gamma transitions, fission, and fusion. |

---

## 15. Statistical Mechanics, Thermodynamics, and Condensed Matter

Many-body emergent phenomena test whether microscopic dynamics produce genuine macroscopic irreversibility, phases, and collective quasiparticles.

| # | Requirement | What Must Be Accounted For |
| :---: | :--- | :--- |
| 15.1 | Four laws of thermodynamics | Thermal equilibrium, energy conservation, macroscopic entropy increase `dS ≥ 0` from reversible microdynamics, and Nernst unattainability of `T = 0`. |
| 15.2 | Statistical ensembles and Planck radiation | Microcanonical, canonical, and grand canonical ensembles, Boltzmann entropy `S = k_B ln Ω`, and exact blackbody spectrum avoiding the ultraviolet catastrophe. |
| 15.3 | Quantum statistics and degeneracy pressure | Bose-Einstein condensation (BEC) and Fermi-Dirac electron/neutron degeneracy pressure (solidity of matter and stability of white dwarfs/neutron stars). |
| 15.4 | Superfluidity and superconductivity | Frictionless `⁴He` / `³He` superfluid flow, quantized vortices, Cooper pairing, BCS energy gap, Meissner flux expulsion, fluxoid quantization `h/(2e)`, and Josephson junctions. |
| 15.5 | Magnetism and collective spin order | Pauli exchange origin of ferromagnetism and antiferromagnetism, Heisenberg/Ising models, domains, magnons, and frustration/spin liquids. |
| 15.6 | Band theory and solid-state transport | Bloch's theorem, metals vs insulators vs semiconductors, Hall effect, phonons, specific heat (`T³` Debye law), and thermal/electrical conductivity. |
| 15.7 | Phase transitions and universality | First- and second-order transitions, symmetry breaking, critical exponents, scaling laws, Mermin-Wagner theorem (no continuous symmetry breaking in `d ≤ 2`), and Berezinskii-Kosterlitz-Thouless (BKT) vortex transitions. |
| 15.8 | Topological phases and emergent quasiparticles | Chern numbers, topological insulators, protected chiral edge states, Majorana zero modes, fractionalized quasiparticles (`e/3` Laughlin excitations), and Abelian/non-Abelian anyons. |
| 15.9 | Hydrodynamics and transport | Emergence of Euler, Navier-Stokes, and relativistic viscous hydrodynamics from microscopic conservation laws. |
| 15.10 | Thermalization, chaos, and non-equilibrium physics | Eigenstate Thermalization Hypothesis (ETH), Onsager reciprocity, fluctuation-dissipation theorem, many-body localization, and the Maldacena-Shenker-Stanford quantum chaos bound `λ_L ≤ 2π k_B T / ℏ`. |

---

## 16. Measured Fundamental Constants and Free Parameters

There is no single invariant parameter count across all of physics: the tally depends on whether neutrinos are Dirac or Majorana, whether `θ̄_QCD` is included, which cosmological model is fitted, and whether dimensional constants define units or encode physical scale ratios. Do not sum sector counts blindly, since some quantities are derived, degenerate, or convention-dependent. Any theory claiming fewer free parameters must predict the eliminated parameters quantitatively within experimental error bars.

### Unit Conventions and Gravitational Scale
- `c` and `ℏ` define unit conversions in standard conventions, while `G` supplies a physical gravitational mass scale (`M_P = √(ℏc/G)`) when gravity is included. Counting dimensional constants depends on the unit system and is not directly comparable to counting dimensionless couplings.

### Minimal Renormalizable Standard Model (19 Parameters, Massless Neutrinos)
The conventional tally under a chosen renormalization scheme (noting that dimensionless couplings run with energy) is:
- **3 gauge couplings:** `g₁` (`U(1)_Y`), `g₂` (`SU(2)_L`), `g₃` (`SU(3)_c`) (equivalently `α_EM`, `sin²θ_W`, `α_s` at `M_Z`).
- **2 Higgs-potential parameters:** commonly represented by vacuum expectation value `v` and quartic coupling `λ` (or equivalently `v` and `m_H`).
- **6 quark masses:** `m_u, m_d, m_s, m_c, m_b, m_t`.
- **3 charged-lepton masses:** `m_e, m_μ, m_τ`.
- **4 CKM parameters:** three quark mixing angles and one CP-violating phase `δ_CKM`.
- **1 strong-CP angle:** `θ̄_QCD` (bounded `< 10⁻¹⁰`).

### Neutrino Sector (7 Dirac or 9 Majorana Parameters, Three-Neutrino Framework)
- **3 neutrino masses** (equivalently two measured mass-squared splittings `Δm²₂₁, |Δm²₃₂|` plus one unknown absolute mass scale).
- **4 PMNS parameters:** three mixing angles `θ₁₂, θ₂₃, θ₁₃` and one Dirac CP phase `δ_CP`.
- **2 Majorana phases** (`α₁, α₂`) if neutrinos are Majorana particles.

Oscillation experiments determine the two splittings and three angles but do not determine the absolute mass scale, pin down `δ_CP` precisely yet, or settle whether neutrinos are Dirac or Majorana.

### Base Flat `ΛCDM` Cosmology (6 Conventional Fit Parameters)
The standard six-parameter flat `ΛCDM` fit uses:
1. Physical baryon density `Ω_b h²`
2. Physical cold-dark-matter density `Ω_c h²`
3. Angular acoustic scale (commonly sampled as `100 θ_MC`)
4. Reionization optical depth `τ`
5. Primordial scalar amplitude `A_s` (commonly `ln(10¹⁰ A_s)`)
6. Primordial scalar spectral tilt `n_s`

In this parameterization, **`H₀`, `Ω_Λ`, cosmic age, and `σ₈` are derived quantities**, not extra independent inputs. The parameter set changes under extensions (spatial curvature `Ω_k`, tensor-to-scalar ratio `r`, spectral running, extra radiation `N_eff`, massive neutrinos `∑ m_ν`, or evolving dark energy `w₀, w_a`). Reference: [PDG Cosmological Parameters (2025)](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-cosmological-parameters.pdf) and [Planck 2018](https://arxiv.org/abs/1807.06209).

---

## 17. Mathematical Consistency and Structural No-Go Gates

Every candidate theory must survive strict internal logic and mathematical no-go theorems.

| # | Gate | What It Prohibits or Enforces |
| :---: | :--- | :--- |
| 17.1 | Zero ghosts and zero tachyons | No negative-norm propagating states and no imaginary-mass instabilities around the physical vacuum. |
| 17.2 | Vacuum stability / Hamiltonian boundedness | Energy spectrum bounded from below so empty space does not decay instantaneously into infinite positive/negative-energy pairs. |
| 17.3 | Exact unitarity (all orders) | Probabilities sum to `1` at every energy scale (`S†S = I`), preventing high-energy amplitude blowup. |
| 17.4 | Anomaly freedom (all gauge + gravitational) | Zero local or global gauge anomalies, since any uncanceled gauge anomaly destroys gauge decoupling and unitarity. |
| 17.5 | Weinberg-Witten theorem | Forbids composite massless particles with spin `j > 1/2` carrying a Lorentz-covariant conserved current, and spin `j > 1` carrying a Lorentz-covariant stress-energy tensor (forcing emergent gravitons/gauge bosons to use gauge redundancy or emergent spacetime). |
| 17.6 | Coleman-Mandula theorem | In 3+1D interacting gapped QFT, spacetime Poincaré symmetries and internal Lie symmetries can only combine as a direct product (unless extended to graded supersymmetry per Haag-Łopuszański-Sohnius). |
| 17.7 | Nielsen-Ninomiya theorem | Any local, Hermitian, chirally symmetric, translation-invariant lattice fermion action produces equal numbers of left- and right-handed modes (requiring Ginsparg-Wilson / overlap / domain-wall or non-perturbative symmetric mass generation). |
| 17.8 | Bell / Kochen-Specker / PBR no-go theorems | Eliminates local non-contextual hidden variables and naive psi-epistemic models. Any single-world theory must declare clearly which assumption it relaxes (locality, statistical independence, unitary linearity, or single-world uniqueness). |
| 17.9 | Eastin-Knill theorem | No quantum error-correcting code admits a universal set of transversal gates. |
| 17.10 | Haag's theorem and interacting QFT rigor | Free and interacting Fock spaces are unitarily inequivalent in infinite volume, requiring careful non-perturbative continuum limits (not naive formal perturbation expansions). |
| 17.11 | Non-circularity and negative controls | Every claimed derivation must declare all external inputs and include negative controls proving the mechanism fails when key symmetries or assumptions are broken. |

---

## 18. Explicitly Unsolved Problems in Standard Physics Itself

To judge any candidate theory fairly, we must separate **established physics** from **open problems that standard physics has NOT solved either**:

1. **UV-complete 4D quantum gravity:** Reconciling dynamical nonlinear General Relativity with exact quantum unitarity at and above the Planck scale (`M_P`).
2. **Cosmological constant problem:** Explaining why observed `ρ_Λ ≈ (2.3 meV)⁴` is ~`10¹²⁰` times smaller than naive Planck-scale zero-point expectations (and ~`10⁵⁵` times smaller than the electroweak scale).
3. **Electroweak hierarchy / naturalness problem:** Explaining why `v ≈ 246 GeV` sits `17` orders of magnitude below `M_P` without extreme quadratic fine-tuning.
4. **Origin of the gauge group and three generations:** Why `(SU(3)_c × SU(2)_L × U(1)_Y)/ℤ₆` and why exactly three families of fermions.
5. **Flavor and mass hierarchy puzzle:** Why fermion Yukawa couplings span 6+ orders of magnitude, why CKM angles are tiny while PMNS angles are large, and why `α ≈ 1/137.036`.
6. **Nature of dark matter:** Identifying the microscopic particle, field, or gravitational mechanism behind `Ω_dm ≈ 0.265`.
7. **Nature of dark energy:** Determining whether cosmic acceleration is an exact cosmological constant `Λ`, dynamical field, or quantum-gravity/IR effect.
8. **Baryogenesis:** Identifying the exact physical mechanism generating `η_B ≈ 6.1 × 10⁻¹⁰` (leptogenesis, electroweak baryogenesis, etc.).
9. **Strong CP problem:** Explaining why `|θ̄_QCD| < 10⁻¹⁰` (Peccei-Quinn axion, spontaneous CP breaking, or UV constraint).
10. **Neutrino mass mechanism and Majorana vs Dirac:** Explaining `m_ν ≲ 0.1 eV`, mass ordering, and leptonic CP violation.
11. **Black hole information and interior singularity:** Exact microscopic accounting of the Page curve, horizon interior, and singularity resolution in 3+1D asymptotically flat/dS spacetime.
12. **Quantum measurement and single-outcome actualization:** Explaining how definite single experimental outcomes arise (or resolving the ontology/probability problem in unitary-only frameworks).
13. **Clay Yang-Mills existence and mass gap:** Rigorous mathematical construction of continuum 4D non-Abelian Yang-Mills QFT satisfying Osterwalder-Schrader axioms with a strictly positive mass gap.
14. **Non-perturbative 3+1D chiral lattice gauge theory:** Rigorous, unquenched, reflection-positive lattice definition of chiral gauge theories like the Standard Model.
15. **Cosmological initial conditions and arrow of time:** Why the Big Bang started in an extraordinarily low-entropy state, and what preceded or replaced the classical singularity.
16. **Consciousness / subjective experience (if claimed within scope):** Consciousness is not an empirical requirement of a GUT or of standard physics. Any theory that includes experience as fundamental must keep its psychophysical postulate strictly separated from testable third-person physics equations and define any claimed bridge to observables clearly.

---

## 19. Falsifiability and Discriminating Predictions

Even if a candidate theory reproduces Sections 1 to 17, science ultimately asks two final questions:

1. **Can it be killed by experiment?** Every candidate theory must list concrete, quantitative observables where a null or contrary measurement rules out the theory (or a specific branch of it) without arbitrary post-hoc retuning, such as proton decay lifetimes, EDM bounds, `0νββ` rates, Lorentz-violation dispersion bounds, primordial tensor-to-scalar ratio `r`, CMB spectral modulations, fifth-force / equivalence-principle tests, or non-associative/collapse laboratory witnesses.
2. **Does it compress nature or predict something new?** A true advance either (a) derives previously free parameters or relations among them, (b) resolves an internal mathematical wall (such as chiral lattice gauge theory, the Yang-Mills gap, or quantum gravity backreaction), or (c) makes a sharp, falsifiable prediction distinguishing it from standard EFT.

---

## 20. Grand-Unification-Specific Obligations (GUT Audit)

A Grand Unified Theory embeds the Standard Model gauge interactions into a larger unified group (or equivalent structure) above a scale `M_GUT`. Any GUT claim must pass these twelve checks rather than treating unification as a visual coincidence.

| # | GUT Requirement | What Must Be Demonstrated |
| :---: | :--- | :--- |
| 20.1 | Precise gauge-coupling unification | Run all three measured gauge couplings with higher-loop RG, threshold corrections, scheme dependence, and stated particle content, showing whether they meet at a common scale and quantifying uncertainty (supersymmetric and non-supersymmetric spectra behave differently). |
| 20.2 | Group embedding and representations | Specify the unified gauge group, breaking chain, Higgs representations, fermion representations, hypercharge normalization, and exact embedding of every observed generation, verifying the global center quotient and not just the Lie algebra. |
| 20.3 | Anomaly freedom across every breaking stage | Check perturbative and global gauge anomalies for the unified group and every residual subgroup, including anomaly matching across thresholds and any spectator matter. |
| 20.4 | Symmetry breaking and threshold spectrum | Derive the symmetry-breaking vacuum, masses of heavy gauge/scalar/fermion states, intermediate scales, and threshold corrections, plus vacuum stability or lifetime. |
| 20.5 | Charge quantization and fractional-relic absence | Derive observed electric charges and explain why fractionally charged stable relics are absent, confined, sufficiently heavy, or consistent with cosmological and laboratory searches. |
| 20.6 | Proton and neutron decay | Compute channel-specific branching fractions and lifetimes (gauge-boson and scalar mediated) with hadronic matrix elements and uncertainty, comparing against Super-Kamiokande and Hyper-K limits without claiming proton stability unless derived. |
| 20.7 | Magnetic monopoles and topological relics | Determine whether the breaking pattern creates monopoles, cosmic strings, or domain walls, calculate their masses and abundances, and specify the dilution mechanism (such as inflation, with its own obligations). |
| 20.8 | Fermion masses and flavor running from `M_GUT` | Derive or constrain quark and lepton mass relations, CKM/PMNS mixing, and CP phases after RG running and higher-dimension operators, stating candidly where minimal relations (such as `m_b = m_τ` or `m_s = m_μ`) fail. |
| 20.9 | Neutrino mass mechanism | Identify seesaw or radiative states and scales, showing consistency with oscillations, absolute-mass bounds, lepton-flavor violation, leptogenesis, and cosmology. |
| 20.10 | Doublet-triplet splitting and hierarchy | In models with colored Higgs partners, explain why electroweak doublets stay light while colored triplets stay heavy enough to avoid rapid proton decay, quantifying any fine-tuning. |
| 20.11 | Cosmology of the unification epoch | Check reheating temperature, thermal relic production and dilution, baryogenesis/leptogenesis viability, and compatibility with early-universe history. |
| 20.12 | Distinctive linked predictions | State falsifiable linked predictions (proton decay channels, coupling relations, rare processes, extra-particle spectra, monopoles, or neutrino correlations) with parameter ranges and clear null-result consequences. |

---

## 21. Cross-Cutting Macroscopic and Applied Physics Domains

These are not separate fundamental forces, but any theory claiming to account for all of physics must connect its microphysics to these tested regimes via controlled, quantitative bridges.

### 21A. Classical Fields, Waves, and Continuum Limits
- Recover the classical limit for wave packets, coherent states, and large quantum numbers, including regimes where classical trajectories break down (caustics, chaos, tunneling, interference).
- Recover Maxwell waves, polarization, diffraction, dispersion, refraction, reflection, scattering, waveguides, antennas, and radiation reaction where applicable.
- Recover elasticity, stress and strain, fracture, granular matter, contact forces, and rigid-body rotation from microscopic dynamics or validated effective models.
- Recover fluid statics and dynamics: continuity, Euler and Navier-Stokes equations, viscosity, turbulence cascades, shocks, acoustics, surface tension, capillarity, and boundary layers, identifying where continuum approximations fail.
- Explain the emergence and domain limits of classical fields, collective modes, solitons, defects, and topological textures.

### 21B. Plasma and High-Energy-Density Physics
- Account for Debye screening, plasma oscillations, Landau damping, magnetohydrodynamics (MHD), magnetic reconnection, collisionless shocks, and plasma instabilities.
- Match fusion and stellar-plasma reaction rates, radiation transport, opacity, equation of state, and energy balance in relevant regimes.
- Recover laboratory plasmas, solar wind and magnetospheres, accretion flows, and relativistic jets with explicit scale separation and approximation error.

### 21C. Nuclear and Particle Phenomenology Breadth
- Reproduce electroweak baryon/lepton number violation, sphaleron selection rules, and measured weak, electromagnetic, and strong decay rates and branching fractions.
- Account for nuclear effective field theory, few-body forces, light-nucleus spectra, nuclear saturation, nuclear equation of state, fission barriers, nucleosynthesis reaction networks, and isotopic abundances.
- Explain cosmic-ray composition and spectra, atmospheric air showers, neutrino production and propagation, gamma-ray backgrounds, and high-energy attenuation.
- Track rare processes and precision null results: FCNCs, charged-lepton flavor violation, EDMs, invisible decays, exotic long-lived particles, and missing-energy searches.
- Treat unstable particles properly as resonances with decay widths, interference, and detector-level observables rather than exact stationary states.

### 21D. Atomic, Molecular, Chemical, and Optical Breadth
- Recover isotope shifts, molecular spectra and reaction rates, chemical thermodynamics, catalysis, surface chemistry, and the periodic table across ordinary conditions.
- Explain radiative transfer, lasers, nonlinear optics, quantum sensors, precision optical clocks, and light-matter interactions in realistic open systems.
- Match isotope-dependent nuclear effects, hyperfine structure, molecular chirality, and relativistic corrections in heavy atoms where claimed precision requires them.

### 21E. Earth, Planetary, and Astrophysical Systems
- Recover planetary formation and orbital dynamics, tides, rings, atmospheres, magnetic dynamos, and energy transport as emergent applications of the same laws.
- Account for stellar structure and evolution across mass and metallicity, nucleosynthesis, supernovae, compact objects, accretion, and galactic feedback.
- Reproduce gravitational lensing, pulsar timing arrays, binary inspirals, black-hole populations, cosmic rays, neutrino astronomy, and multi-messenger observations.
- Keep astrophysical modeling assumptions (dust, feedback, bias, selection functions, instrument calibration) strictly distinct from fundamental-law claims.

### 21F. Quantum Foundations Operational Completeness
- State the system boundary, preparation and measurement procedures, outcome algebra, and whether probabilities are fundamental, typicality-based, epistemic, or emergent.
- Account for Bell correlations while preserving operational no-signaling, stating explicitly which ontological assumption (locality, measurement independence, single outcomes, unitary linearity) is relaxed.
- Address Wigner's friend and Frauchiger-Renner consistency questions candidly without presenting one interpretation as experimentally settled.
- Distinguish decoherence (suppression of interference in reduced density matrices) from the separate question of why one definite outcome is recorded.
- Recover classical records, stable memories, thermodynamic cost of measurement, and inter-observer agreement of records in ordinary experiments.

---

## 22. Expanded Cosmology and Early-Universe Thermal History

Beyond Section 13, a fundamental theory claiming cosmological completeness must give a coherent history from its initial state to the present universe, keeping direct observations distinct from high-energy extrapolations.

- **Background expansion history:** Spatial curvature, radiation/matter/dark-energy eras, recombination, reionization, cosmic age, distance ladder, `H(z)`, and joint consistency across CMB, BAO, supernovae, lensing, and structure growth.
- **Inflation or viable alternative:** Specify mechanism, initial conditions, duration, exit, graceful reheating, energy scale, perturbation spectra, non-Gaussianity, tensor modes, and relic dilution (noting inflation is a leading framework, not an experimentally confirmed unique mechanism).
- **Reheating and thermal history:** Maximum and reheating temperatures, entropy production, thermalization, baryogenesis/leptogenesis, neutrino decoupling, QCD and electroweak crossovers, BBN, recombination, and reionization.
- **Primordial perturbations:** Scalar and tensor spectra, adiabatic vs isocurvature modes, running, non-Gaussianity, primordial features, statistical isotropy, polarization, and consistency relations.
- **Structure formation:** Transfer functions, dark-matter free streaming and self-interactions, halo abundance and profiles, galaxy formation, feedback, weak lensing, redshift-space distortions, cosmic voids, and the Lyman-alpha forest.
- **Relic and radiation census:** Cosmic neutrino background, effective relativistic species `N_eff`, primordial black holes (if proposed), monopoles, cosmic strings, axions, dark radiation, and CMB spectral distortions (`μ` and `y`).
- **Matter-antimatter and light elements:** Baryon asymmetry, BBN predictions with nuclear-rate uncertainties, and the lithium discrepancy kept distinct from the successful deuterium and helium predictions.
- **Cosmic initial conditions:** Explain or bracket homogeneity, isotropy, flatness, low initial entropy, arrow of time, and measure/selection assumptions without treating a classical singularity as a complete physical initial condition.
- **Dark sectors:** Identify candidate degrees of freedom or modified-gravity dynamics, production mechanism, stability, interaction rates, structure signatures, and bounds from direct/indirect searches, colliders, stars, CMB, and large-scale structure.
- **Tensions and anomalies:** Track Hubble (`H₀`) and growth (`S₈`) tensions, CMB large-angle anomalies, lithium abundance, and evolving-dark-energy hints ([DESI DR2 papers](https://data.desi.lbl.gov/doc/papers/)) with dataset dependence, look-elsewhere effects, systematics, and independent replication without treating hints as settled discoveries.

---

## 23. Experimental and Scientific-Method Requirements

A theory is not fully assessed by matching a checklist of phenomena. Its comparison with evidence must itself be transparent and reproducible.

1. **Define observables:** Map mathematical quantities cleanly to instrument readouts, preparation procedures, calibration standards, and data-reduction pipelines.
2. **Propagate uncertainty:** Include statistical, systematic, theoretical, truncation, and numerical errors with explicit confidence or credible intervals and covariance.
3. **Use common benchmarks:** Recompute established benchmark observables (cross sections, spectra, lifetimes, cosmological likelihoods) from declared inputs and open code.
4. **Prevent circular fits:** Separate calibration data, fitted inputs, validation data, and genuinely out-of-sample predictions, disclosing every tuned parameter and prior.
5. **Compare fairly:** Use identical datasets, nuisance models, and uncertainty treatments when comparing against the Standard Model, GR, or `ΛCDM`, accounting for parameter count and selection effects.
6. **Specify failure conditions:** Commit upfront to a finite set of measurements that would rule out the model or a named parameter branch with zero post-hoc escape hatches.
7. **Check numerical stability:** Demonstrate convergence with grid resolution, finite volume, floating-point precision, random seeds, and independent implementations, distinguishing numerical evidence from mathematical proof.
8. **Make derivations auditable:** Publish definitions, assumptions, intermediate derivations, source code, and formal proofs (where feasible) alongside independent replication targets.
9. **Respect domain boundaries:** Declare the scales, environments, and approximations where the theory applies, flagging singular, strongly coupled, or out-of-equilibrium regimes it cannot yet compute.
10. **Separate explanation from relabeling:** A new formalism earns support by reproducing data and adding explanatory, unifying, or predictive power, not by renaming established equations.

---

## 24. Standard Audit Record Template

When formally auditing any candidate theory against this master list, turn each requirement into a structured record with the following nine fields:

| Field | Required Content |
| :--- | :--- |
| Observable / theorem | Exact statement of what is being tested or derived. |
| Evidence status | `Measured`, `Bounded`, `Inferred`, `Theoretical result`, `Conjecture`, or `Open problem`. |
| Domain | Energy, distance, time, curvature, temperature, density, and environment. |
| Theory result | Equation, numerical value, probability distribution, or formal proof. |
| Inputs | Axioms, measured constants, fitted parameters, and initial/boundary conditions. |
| Comparison | Dataset, likelihood, uncertainty, competing explanations, and residuals. |
| Derivation class | `Derived`, `Constructed`, `Emergent`, `Compatible`, `Unresolved`, or `Incompatible`. |
| Falsifier | Concrete observation or computation that would contradict this claim. |
| Reproducibility | Data, code, formal proof artifacts, and independent replication status. |
