# ClueSurf Work

[![Verification](https://github.com/cluesurf/work/actions/workflows/verify.yml/badge.svg?branch=make)](https://github.com/cluesurf/work/actions/workflows/verify.yml)

Open mathematical proofs, independent audits of public research, standalone engineering benchmarks, interactive simulations, preprints, and cross-domain reference notes.

Every package under [`base/`](base/) is self-contained and organized by toolchain ([`base/rust/`](base/rust/), [`base/lean/`](base/lean/), and future `base/typescript/`). Preprints live under [`text/`](text/) with matching slugs, interactive browser simulations live under [`view/`](view/), and general reference notes live under [`note/`](note/).

## Index

| Slug | Tags | Summary | Verify / Artifacts |
| :--- | :--- | :--- | :--- |
| `lattice-base` | `math`, `rust`, `d4`, `e8`, `quaternions` | Shared pure-Rust `D₄` and `E₈` root lattices, Hurwitz quaternions, exact cyclotomics, deterministic RNG, and JSON utilities | `cargo test -p base` · [Code](base/rust/lattice-base/) |
| `hurwitz-d4-orbits` | `math`, `physics`, `number-theory`, `rust` | Hurwitz prime-orbit decomposition, `25`-coloring unification, irrational `SO(4)` prime blocking, and `D₄` isotropy | `cargo test -p hurwitz-d4-orbits` · [Code](base/rust/hurwitz-d4-orbits/) · [Preprint](https://zenodo.org/records/25114597) · [LaTeX](text/hurwitz-d4-orbits/) |
| `chiral-su5-d4-audit` | `physics`, `math`, `hep-lat`, `rust` | Independent formal and numerical audit of chiral `SU(5)` lattice overlap fermions on `D₄` versus `ℤ⁴` | `cargo test -p chiral-su5-d4-audit` · [Code](base/rust/chiral-su5-d4-audit/) · [Preprint](https://zenodo.org/records/25111713) · [LaTeX](text/chiral-su5-d4-audit/) |
| `d4-reversible-fdtd` | `physics`, `compute`, `fdtd`, `rust` | Zero-snapshot exact-integer lifting-Verlet `D₄` wave propagation and reverse-time migration benchmark versus cubic FDTD | `cargo test -p d4-reversible-fdtd` · [Code](base/rust/d4-reversible-fdtd/) · [Demo](view/d4-reversible-fdtd-lab.html) |
| `d4-rollback-wave` | `physics`, `compute`, `netcode`, `rust` | Zero-snapshot exact-arithmetic `D₄` `O(a⁴)` isotropic reversible wave engine and multiplayer rollback netcode benchmark | `cargo test -p d4-rollback-wave` · [Code](base/rust/d4-rollback-wave/) · [Demo](view/d4-rollback-wave-playground.html) |
| `d4-perfect-action` | `physics`, `math`, `hep-lat`, `rust` | Interval-certified `W(F₄)` blocking kernel optimization, Hasenfratz-Niedermayer perfect action, and non-Abelian saddle isotropy on `D₄` | `cargo test -p d4-perfect-action` · [Code](base/rust/d4-perfect-action/) |
| `d4-loop-bootstrap-sdp` | `physics`, `math`, `hep-lat`, `rust` | Exact `D₄` Wilson-loop orbit enumeration, Schwinger-Dyson bootstrap SDP bounds, and sparse rational positivity certificates | `cargo test -p d4-loop-bootstrap-sdp` · [Code](base/rust/d4-loop-bootstrap-sdp/) |
| `d4-tomboulis-vortex` | `physics`, `math`, `hep-lat`, `rust` | Exact `D₄` self-duality, cellular cohomology on 4-tori, and Tomboulis center-vortex free-energy bounds | `cargo test -p d4-tomboulis-vortex` · [Code](base/rust/d4-tomboulis-vortex/) |
| `d4-balaban-blocking` | `physics`, `math`, `hep-lat`, `rust` | Super-logarithmic Balaban blocking schedules, `SU(2)` and `SU(3)` character bounds, and tree-gauge torus analysis on `D₄` | `cargo test -p d4-balaban-blocking` · [Code](base/rust/d4-balaban-blocking/) |
| `d4-chiral-su5-pfaffian` | `physics`, `math`, `hep-lat`, `rust` | Chiral `SU(5)` overlap Pfaffian phase checks, doubler spectra, and anomaly cancellation diagnostics on `D₄` | `cargo test -p d4-chiral-su5-pfaffian` · [Code](base/rust/d4-chiral-su5-pfaffian/) |
| `d4-hurwitz-o4-wave` | `physics`, `math`, `lorentz`, `rust` | Hurwitz `O(4)` wave isotropy, discrete Lorentz dispersion, and collinear Ward identity diagnostics on `D₄` | `cargo test -p d4-hurwitz-o4-wave` · [Code](base/rust/d4-hurwitz-o4-wave/) |
| `d4-purity-qutrit-bootstrap` | `physics`, `math`, `quantum`, `rust` | Four-dimensional hypercube purity contraction, 1D qutrit reflection-positive gap certificates, and 3D heat-trace controls | `cargo test -p d4-purity-qutrit-bootstrap` · [Code](base/rust/d4-purity-qutrit-bootstrap/) |
| `spectral-triple-24cell` | `math`, `physics`, `ncg`, `rust` | Discrete noncommutative spectral triple, Dirac operator spectrum, and finite-geometry checks on the `24`-cell | `cargo test -p spectral-triple-24cell` · [Code](base/rust/spectral-triple-24cell/) |
| `e8-voronoi-llm` | `ml`, `math`, `e8`, `rust` | `E₈` Voronoi and Walsh-Hadamard 2-bit weight quantization benchmark and rate-distortion analysis | `cargo test -p e8-voronoi-llm` · [Code](base/rust/e8-voronoi-llm/) |
| `e8-metal-neon-llm` | `ml`, `metal`, `neon`, `e8`, `rust` | Apple Silicon Metal GPU and ARM64 NEON `E₈` Voronoi LLM quantization and inference benchmark with Metal shaders | `cargo test -p e8-metal-neon-llm` · [Code](base/rust/e8-metal-neon-llm/) |
| `e8-llm-lwe` | `ml`, `crypto`, `e8`, `rust` | `E₈` Voronoi causal transformer quantization benchmark paired with a lattice LWE security estimator suite | `cargo test -p e8-llm-lwe` · [Code](base/rust/e8-llm-lwe/) |
| `hyperbolic-qldpc` | `quantum`, `qec`, `geometry`, `rust` | Compact 4D hyperbolic `120`-cell qutrit qLDPC threshold and spacetime overhead benchmark versus 2D surface codes | `cargo test -p hyperbolic-qldpc` · [Code](base/rust/hyperbolic-qldpc/) |
| `coxeter-crdt-dht` | `distributed`, `crdt`, `geometry`, `rust` | Hyperbolic `{3,4,3,4}` tree CRDT and zero-table hyperbolic overlay mesh benchmarked against Kademlia, Chord, and 3D Torus | `cargo test -p coxeter-crdt-dht` · [Code](base/rust/coxeter-crdt-dht/) · [Demo](view/coxeter-crdt-playground.html) |
| `reversible-bijective-db` | `database`, `datalog`, `reversible`, `rust` | Multi-view associative Datalog, congruence closure, bijective time-travel database, and reversible workflow sagas | `cargo test -p reversible-bijective-db` · [Code](base/rust/reversible-bijective-db/) |
| `hyperbolic-vector-index` | `search`, `geometry`, `e8`, `rust` | Hyperbolic `{3,4,3,4}` vector index, tri-bank membership filter, and `E₈` quantization benchmark | `cargo test -p hyperbolic-vector-index` · [Code](base/rust/hyperbolic-vector-index/) |
| `work-lean` | `math`, `lean4`, `d4`, `quaternions` | Shared Lean `4.35.0` foundation modules (`Work.Base.*`: `D4Roots`, `Q8`, `BinaryTetrahedral`, `Fin24`, `LinearAlgebra`, `RealAnalysis`, `Spectral`, `Spin10`, `MathlibBridges`) | `lake build` · [Code](base/lean/) |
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
```

## Importing Into Another Repository

Pin an exact commit SHA from this repository (never relative `../work` paths, which break CI, Docker, and git worktrees):

- **Rust (`Cargo.toml`):** `base = { git = "https://github.com/cluesurf/work.git", rev = "<sha>" }` (optionally override locally during co-development via `[patch."https://github.com/cluesurf/work.git"]` in an untracked `.cargo/config.toml`).
- **Lean 4 (`lakefile.toml`):** `[[require]]` with `name = "work"`, `git = "https://github.com/cluesurf/work.git"`, and `rev = "<sha>"` (exposes `Work.Base.*` and standalone `Work.*` modules from `base/lean/`).
- **TypeScript (`package.json`):** `"@cluesurf/work": "github:cluesurf/work#<sha>"` (subpath exports into `base/typescript/`).

## License

Code is licensed under the MIT License (see [LICENSE](LICENSE)). Preprints, figures, and written notes are shared under CC-BY-4.0.
