# ClueSurf Work

<!--[![Verification](https://github.com/cluesurf/work/actions/workflows/verify.yml/badge.svg?branch=make)](https://github.com/cluesurf/work/actions/workflows/verify.yml)-->

Open mathematical proofs, independent audits of public research, standalone engineering benchmarks, interactive simulations, preprints, and cross-domain reference notes.

Every package under [`base/`](base/) is self-contained and organized by toolchain ([`base/rust/`](base/rust/), [`base/lean/`](base/lean/), and [`base/typescript/`](base/typescript/)). Preprints live under [`text/`](text/) with matching slugs, interactive browser simulations live under [`view/`](view/), and general reference notes live under [`note/`](note/).

## Index

| Slug | Tags | Summary | Artifacts |
| :--- | :--- | :--- | :--- |
| `lattice-base` | `math`, `rust`, `d4`, `e8`, `quaternions` | Shared pure-Rust `D₄` and `E₈` root lattices, Hurwitz quaternions, exact cyclotomics, deterministic RNG, and JSON utilities | [Code](base/rust/lattice-base/) |
| `hurwitz-d4-orbits` | `math`, `physics`, `number-theory`, `rust`, `lean4` | Hurwitz prime-orbit decomposition, `25`-coloring unification, irrational `SO(4)` prime blocking, and `D₄` isotropy | [Rust](base/rust/hurwitz-d4-orbits/) · [Lean](base/lean/Work/HurwitzPrimeOrbitDecomposition.lean) · [Preprint](https://zenodo.org/records/25114597) · [LaTeX](text/hurwitz-d4-orbits/) |
| `chiral-su5-d4-audit` | `physics`, `math`, `hep-lat`, `rust`, `lean4` | Independent formal and numerical audit of chiral `SU(5)` lattice overlap fermions on `D₄` versus `ℤ⁴` | [Rust](base/rust/chiral-su5-d4-audit/) · [Lean](base/lean/Work/ChiralSU5D4AuditAndObstructions.lean) · [Preprint](https://zenodo.org/records/25111713) · [LaTeX](text/chiral-su5-d4-audit/) |
| `chiral-su5-d4-hmc` | `physics`, `math`, `hep-lat`, `rust`, `lean4` | Unquenched chiral `SU(5)` overlap and Luscher-barrier HMC, mirror decoupling, 4D link-derivative locality, and dynamical Lu-Shao UV-RP on `D₄` versus `ℤ⁴` | [Rust](base/rust/chiral-su5-d4-hmc/) · [Lean](base/lean/Work/ChiralSU5D4DynamicalAudit.lean) · [Preprint](https://zenodo.org/records/25127361) · [LaTeX](text/chiral-su5-d4-hmc/) |
| `d4-dynamical-lorentz` | `physics`, `math`, `lorentz`, `rust`, `lean4` | Zero-waveguide 4D `SU(2)` dynamical gauge-matter solitons, head-on scattering, directional dispersion isotropy, and boost frame-locking on `D₄` versus `ℤ⁴` | [Rust](base/rust/d4-dynamical-lorentz/) · [Lean](base/lean/Work/D4DynamicalLorentzLocking.lean) · [Preprint](https://zenodo.org/records/25127369) · [LaTeX](text/d4-dynamical-lorentz/) |
| `d4-curved-overlap-gravity` | `physics`, `math`, `gravity`, `rust`, `lean4` | Curved 4D `D₄` overlap Lichnerowicz heat-kernel `a₁` sign map, Sakharov-Kabat SM spin sums, and local versus nonlocal 3-body modular weight | [Rust](base/rust/d4-curved-overlap-gravity/) · [Lean](base/lean/Work/CurvedD4InducedGravitySign.lean) · [Preprint](https://zenodo.org/records/25127373) · [LaTeX](text/d4-curved-overlap-gravity/) |
| `d4-ym-crossover-bridge` | `physics`, `math`, `hep-lat`, `rust`, `lean4` | Hurwitz norm-5 `SU(2)` and `SU(3)` gauge blocking and intermediate-coupling crossover window audit on `D₄` versus `ℤ⁴` | [Rust](base/rust/d4-ym-crossover-bridge/) · [Lean](base/lean/Work/D4YangMillsCrossoverBridge.lean) · [Preprint](https://zenodo.org/records/25127365) · [LaTeX](text/d4-ym-crossover-bridge/) |
| `hyperbolic-typicality-boundary` | `quantum`, `math`, `lean4`, `rust` | Finite-rate Born typicality concentration, Zurek envariance fine-graining uniqueness, `{3,4,3,4}` shell redundancy, and deterministic single-shot no-go theorem | [Rust](base/rust/hyperbolic-typicality-boundary/) · [Lean](base/lean/Work/HyperbolicTypicalityBoundary.lean) · [Preprint](https://zenodo.org/records/25127375) · [LaTeX](text/hyperbolic-typicality-boundary/) |
| `so4-discrepancy-lorentz-cones` | `math`, `physics`, `lorentz`, `rust`, `lean4` | Degree-6 `W(F₄)` harmonic floor, single-generator `Sym²₀(ℝ⁴)` obstruction, exact Hurwitz Hecke `T_p` contraction (`p = 5..17`), and multi-species Lorentz cone boost locking | [Rust](base/rust/so4-discrepancy-lorentz-cones/) · [Lean](base/lean/Work/SO4DiscrepancyAndLorentzCones.lean) · [PDF](text/so4-discrepancy-lorentz-cones/paper.pdf) · [LaTeX](text/so4-discrepancy-lorentz-cones/) |
| `modular-locality-and-gap-bootstrap` | `quantum`, `math`, `physics`, `rust`, `lean4` | Parabolic `O(1/n²)` frustration-free gap bootstraps, coarse-grained martingale overlaps, Lieb-Robinson and Hastings spectral filtering, non-commuting modular first law, and tripartite CMI defect bounds | [Rust](base/rust/modular-locality-and-gap-bootstrap/) · [Lean](base/lean/Work/ModularLocalityAndGapBootstrap.lean) · [PDF](text/modular-locality-and-gap-bootstrap/paper.pdf) · [LaTeX](text/modular-locality-and-gap-bootstrap/) |
| `coxeter-3434-spectral-analysis` | `math`, `geometry`, `hyperbolic`, `rust`, `lean4` | Hyperbolic `{3,4,3,4}` Busemann-Poisson cocycle, discrete Radon-Helgason duality, continuum `ℍ⁴` spherical reflection gap, `S₁..S₅` spectral-radius bracket, and non-radial half-gap Herglotz optical exclusion | [Rust](base/rust/coxeter-3434-spectral-analysis/) · [Lean](base/lean/Work/Coxeter3434SpectralAnalysis.lean) · [PDF](text/coxeter-3434-spectral-analysis/paper.pdf) · [LaTeX](text/coxeter-3434-spectral-analysis/) |
| `d4-quantum-link-dtheory` | `physics`, `math`, `hep-lat`, `rust`, `lean4` | Spin-`S` `U(1)` and `20`-state `SU(3)` rishon quantum link algebras on `D₄` triangles, finite-subgroup freezing bounds, modified Bessel truncation tails, and `D₄ × L₅` D-theory slab reduction | [Rust](base/rust/d4-quantum-link-dtheory/) · [Lean](base/lean/Work/D4QuantumLinkDTheory.lean) · [PDF](text/d4-quantum-link-dtheory/paper.pdf) · [LaTeX](text/d4-quantum-link-dtheory/) |
| `d4-hurwitz-simplicial-refinement` | `physics`, `math`, `hep-lat`, `rust`, `lean4` | Self-dual Hurwitz `(1 + i)` `D₄` refinement, gauge-covariant `16`-cell Karcher-mean interpolation, simplicial transgression and `SU(5)` anomalies, and `D₄` versus `ℤ⁴` overlap HJL locality | [Rust](base/rust/d4-hurwitz-simplicial-refinement/) · [Lean](base/lean/Work/D4HurwitzSimplicialRefinement.lean) · [PDF](text/d4-hurwitz-simplicial-refinement/paper.pdf) · [LaTeX](text/d4-hurwitz-simplicial-refinement/) |
| `spectral-triple-m96-triality` | `math`, `physics`, `ncg`, `rust`, `lean4` | Non-replicated KO-dimension `6` subalgebras inside `M₉₆(ℂ)`, left-handed weak obstruction (`56`/`32`), Route (a) CKM and Route (b) `A₄` generation locks, and degree-`6` `S₃` triality flavor threshold | [Rust](base/rust/spectral-triple-m96-triality/) · [Lean](base/lean/Work/SpectralTripleM96AndTriality.lean) · [PDF](text/spectral-triple-m96-triality/paper.pdf) · [LaTeX](text/spectral-triple-m96-triality/) |
| `d4-curved-hodge-horosphere-gravity` | `math`, `physics`, `geometry`, `rust`, `lean4` | Regular `24`-cell Bose-Mesner spectrum, discrete Hodge-de Rham complex and curved Regge heat traces, exact rational two-loop Green's function on `∂C₂₄`, and horosphere Gauss-Codazzi CMC Jacobi stability | [Rust](base/rust/d4-curved-hodge-horosphere-gravity/) · [Lean](base/lean/Work/D4CurvedHodgeAndHorosphereGravity.lean) · [PDF](text/d4-curved-hodge-horosphere-gravity/paper.pdf) · [LaTeX](text/d4-curved-hodge-horosphere-gravity/) |
| `d4-bootstrap-haar-systolic-mourre` | `math`, `physics`, `spectral`, `rust`, `lean4` | Exact `W(F₄)` Wilson-loop orbits and rational `LDLᵀ` `SU(2)` bootstraps, native `SU(2)` Haar/Bessel bounds, `D₄` Ehrhart Knabe collapse, hyperbolic `4`-manifold congruence systoles, and discrete Mourre commutators | [Rust](base/rust/d4-bootstrap-haar-systolic-mourre/) · [Lean](base/lean/Work/D4BootstrapHaarSystolicMourre.lean) · [PDF](text/d4-bootstrap-haar-systolic-mourre/paper.pdf) · [LaTeX](text/d4-bootstrap-haar-systolic-mourre/) |
| `nonamenable-sbs-pointer-selection` | `quantum`, `math`, `physics`, `rust`, `lean4` | Horodecki-Korbicz Spectrum Broadcast Structure, general non-unital Kraus multiplicative-domain pointer selection, three-regime collision trichotomy, and `18ᴰ` non-amenable versus amenable cavity dynamics | [Rust](base/rust/nonamenable-sbs-pointer-selection/) · [Lean](base/lean/Work/NonAmenableSBSPointerSelection.lean) · [PDF](text/nonamenable-sbs-pointer-selection/paper.pdf) · [LaTeX](text/nonamenable-sbs-pointer-selection/) |
| `d4-reversible-fdtd` | `physics`, `compute`, `fdtd`, `rust` | Zero-snapshot exact-integer lifting-Verlet 3D/4D `D₄` wave propagation and reverse-time migration adjoint benchmark versus cubic FDTD | [Code](base/rust/d4-reversible-fdtd/) · [Plot](base/rust/d4-reversible-fdtd/rtm-comparison.svg) · [Demo](view/d4-reversible-fdtd-lab.html) |
| `d4-rollback-wave` | `physics`, `compute`, `netcode`, `rust` | Zero-snapshot exact-arithmetic `D₄` `O(a⁴)` isotropic reversible wave engine and multiplayer rollback netcode benchmark | [Code](base/rust/d4-rollback-wave/) · [Demo](view/d4-rollback-wave-playground.html) |
| `d4-perfect-action` | `physics`, `math`, `hep-lat`, `rust` | Interval-certified `W(F₄)` blocking kernel optimization, Hasenfratz-Niedermayer perfect action, and non-Abelian saddle isotropy on `D₄` | [Code](base/rust/d4-perfect-action/) |
| `d4-loop-bootstrap-sdp` | `physics`, `math`, `hep-lat`, `rust` | Exact `D₄` Wilson-loop orbit enumeration, Schwinger-Dyson bootstrap SDP bounds, and sparse rational positivity certificates | [Code](base/rust/d4-loop-bootstrap-sdp/) |
| `d4-tomboulis-vortex` | `physics`, `math`, `hep-lat`, `rust` | Exact `D₄` self-duality, cellular cohomology on 4-tori, and Tomboulis center-vortex free-energy bounds | [Code](base/rust/d4-tomboulis-vortex/) |
| `d4-balaban-blocking` | `physics`, `math`, `hep-lat`, `rust` | Super-logarithmic Balaban blocking schedules, `SU(2)` and `SU(3)` character bounds, and tree-gauge torus analysis on `D₄` | [Code](base/rust/d4-balaban-blocking/) |
| `d4-chiral-su5-pfaffian` | `physics`, `math`, `hep-lat`, `rust`, `lean4` | Chiral `SU(5)` overlap Pfaffian phase checks, doubler spectra, and anomaly cancellation diagnostics on `D₄` | [Rust](base/rust/d4-chiral-su5-pfaffian/) · [Lean](base/lean/Work/D4ChiralSU5PfaffianAndGrassmannBlocking.lean) |
| `d4-hurwitz-o4-wave` | `physics`, `math`, `lorentz`, `rust` | Hurwitz `O(4)` wave isotropy, discrete Lorentz dispersion, and collinear Ward identity diagnostics on `D₄` | [Code](base/rust/d4-hurwitz-o4-wave/) |
| `d4-purity-qutrit-bootstrap` | `physics`, `math`, `quantum`, `rust` | Four-dimensional hypercube purity contraction, 1D qutrit reflection-positive gap certificates, and 3D heat-trace controls | [Code](base/rust/d4-purity-qutrit-bootstrap/) |
| `spectral-triple-24cell` | `math`, `physics`, `ncg`, `rust` | Discrete noncommutative spectral triple, Dirac operator spectrum, and finite-geometry checks on the `24`-cell | [Code](base/rust/spectral-triple-24cell/) |
| `e8-voronoi-llm` | `ml`, `metal`, `e8`, `rust` | `E₈` Voronoi and 455 KB `K=5` LUT Metal 3 2-bit/3-bit/4-bit LLM quantization, sharded safetensors perplexity, and `llama.cpp` benchmark suite | [Code](base/rust/e8-voronoi-llm/) · [Bench](base/rust/e8-voronoi-llm/comparison.md) |
| `e8-metal-neon-llm` | `ml`, `metal`, `neon`, `e8`, `rust` | Apple Silicon Metal GPU and ARM64 NEON `E₈` Voronoi LLM quantization and inference benchmark with Metal shaders | [Code](base/rust/e8-metal-neon-llm/) |
| `e8-llm-lwe` | `ml`, `crypto`, `e8`, `rust` | `E₈` Voronoi causal transformer quantization benchmark paired with a lattice LWE security estimator suite | [Code](base/rust/e8-llm-lwe/) |
| `hyperbolic-qldpc` | `quantum`, `qec`, `geometry`, `rust` | Compact 4D hyperbolic `120`-cell qutrit qLDPC Monte Carlo BP+OSD-2 threshold curve and spacetime overhead benchmark versus 2D surface codes | [Code](base/rust/hyperbolic-qldpc/) · [Plot](base/rust/hyperbolic-qldpc/threshold-curve.svg) |
| `coxeter-crdt-dht` | `distributed`, `crdt`, `geometry`, `rust` | Hyperbolic `{3,4,3,4}` tree CRDT and zero-table hyperbolic overlay mesh benchmarked against Kademlia, Chord, and 3D Torus | [Code](base/rust/coxeter-crdt-dht/) · [Demo](view/coxeter-crdt-playground.html) |
| `reversible-bijective-db` | `database`, `datalog`, `reversible`, `rust` | Multi-view associative Datalog, congruence closure, bijective time-travel database, and reversible workflow sagas | [Code](base/rust/reversible-bijective-db/) |
| `hyperbolic-vector-index` | `search`, `geometry`, `e8`, `rust` | Hyperbolic `{3,4,3,4}` vector index, tri-bank membership filter, and `E₈` quantization benchmark | [Code](base/rust/hyperbolic-vector-index/) |
| `cyclotomic9` | `math`, `number-theory`, `rust`, `lean4`, `typescript` | Exact arithmetic in `ℤ[ω]`, `ℤ[ζ₉]`, and `ℤ[ζ₉][1/6]` with exact unitary mixer verification | [Rust](base/rust/cyclotomic9/) · [Lean](base/lean/Work/Base/Cyclotomic9.lean) · [TypeScript](base/typescript/cyclotomic9.ts) |
| `coxeter-3434` | `math`, `geometry`, `hyperbolic`, `rust`, `lean4` | Hyperbolic `{3,4,3,4}` Coxeter group, exact `ℤ[√2]` Tits representation, Lorentzian Gram form, and deterministic `24`-cell word-metric shell geometry | [Rust](base/rust/coxeter-3434/) · [Lean](base/lean/Work/Base/Coxeter3434.lean) |
| `regge-dec-24cell` | `physics`, `math`, `gravity`, `rust`, `lean4` | Discrete Regge 4-simplex calculus, `24`-cell cellular complex, exact coboundaries, Hodge stars, and Gauss-Codazzi junction algebra | [Rust](base/rust/regge-dec-24cell/) · [Lean](base/lean/Work/ReggeDec24Cell.lean) |
| `qutrit-zx-spinor2t` | `quantum`, `math`, `rust`, `lean4` | Exact binary tetrahedral group `2T` in `SU(2)`, double cover onto `A₄` in `SO(3)`, and qutrit Weyl-Heisenberg, Clifford, and ZX-calculus algebra | [Rust](base/rust/qutrit-zx-spinor2t/) · [Lean](base/lean/Work/QutritZxAndSpinor2T.lean) |
| `work-typescript` | `math`, `quantum`, `typescript` | Zero-dependency TypeScript exact `ℤ[ζ₉][1/6]` cyclotomic arithmetic, dense complex matrices, Hermitian Jacobi eigensolver, von Neumann entropy, and canonical SHA-256 verification harnesses | [TypeScript](base/typescript/) · [Tests](base/typescript/test.ts) |
| `work-lean` | `math`, `lean4`, `d4`, `quaternions` | Shared Lean `4.35.0` foundation modules (`Work.Base.*`: `D4Roots`, `Q8`, `BinaryTetrahedral`, `Fin24`, `Cyclotomic9`, `Coxeter3434`, `LinearAlgebra`, `RealAnalysis`, `Spectral`, `Spin10`, `MathlibBridges`) | [Lean](base/lean/) |
| `physics-requirements` | `physics`, `audit`, `checklist` | Theory-agnostic 24-section audit checklist covering the Standard Model, QFT, GR, GUTs, cosmology, condensed matter, and open frontiers | [Checklist](note/physics-requirements.md) |

## Interactive Playgrounds

Open any file in [`view/`](view/) directly in a browser with no build step:

- [`d4-reversible-fdtd-lab.html`](view/d4-reversible-fdtd-lab.html) - 3D `D₄` zero-snapshot reversible FDTD lab.
- [`d4-rollback-wave-playground.html`](view/d4-rollback-wave-playground.html) - Zero-snapshot `D₄` isotropic rollback wave playground.
- [`coxeter-crdt-playground.html`](view/coxeter-crdt-playground.html) - Split-screen offline multiplayer `{3,4,3,4}` tree CRDT sync.
- [`qutrit-zx-holographic-playground.html`](view/qutrit-zx-holographic-playground.html) - Qutrit ZX optimizer and `24`-cell holographic erasure sandbox.
- [`reversible-pulse-sim.html`](view/reversible-pulse-sim.html) - Reversible fluidic and `24`-port `D₄` honeycomb pulse computer.

## Quick Start

```sh
git clone https://github.com/cluesurf/work.git
cd work
cargo test --workspace
node --experimental-strip-types --test base/typescript/test.ts
lake exe cache get && lake build
```

## Importing Into Another Repository

Pin an exact commit SHA from this repository (never relative `../work` paths, which break CI, Docker, and git worktrees):

- **Rust (`Cargo.toml`):** `base = { git = "https://github.com/cluesurf/work.git", rev = "<sha>" }` (optionally override locally during co-development via `[patch."https://github.com/cluesurf/work.git"]` in an untracked `.cargo/config.toml`).
- **Lean 4 (`lakefile.toml`):** `[[require]]` with `name = "work"`, `git = "https://github.com/cluesurf/work.git"`, and `rev = "<sha>"` (exposes `Work.Base.*` and standalone `Work.*` modules from `base/lean/`).
- **TypeScript (`package.json`):** `"@cluesurf/work": "github:cluesurf/work#<sha>"` (subpath exports into `base/typescript/`).

## License

Code is licensed under the MIT License (see [LICENSE](LICENSE)). Preprints, figures, and written notes are shared under CC-BY-4.0.
