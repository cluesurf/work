# ClueSurf Work

[![Verification](https://github.com/cluesurf/work/actions/workflows/verify.yml/badge.svg?branch=make)](https://github.com/cluesurf/work/actions/workflows/verify.yml)

Open mathematical proofs, independent audits of public research, standalone engineering benchmarks, preprints, and cross-domain reference notes.

Every package under [`base/`](base/) is self-contained and verifies independently with a single command. Preprints live under [`text/`](text/) with matching slugs, and general reference notes live under [`note/`](note/).

## Index

| Slug | Tags | Summary | Verify / Artifacts |
| :--- | :--- | :--- | :--- |
| `lattice-base` | `math`, `rust`, `d4`, `e8`, `quaternions` | Shared pure-Rust `D₄` / `E₈` root lattices, Hurwitz quaternions, exact cyclotomics, deterministic RNG, and JSON utilities | `cargo test -p base` · [Code](base/lattice-base/) |
| `hurwitz-d4-orbits` | `math`, `physics`, `number-theory`, `rust` | Hurwitz prime-orbit decomposition, `25`-coloring unification, irrational `SO(4)` prime blocking, and `D₄` isotropy | `cargo test -p hurwitz-d4-orbits` · [Code](base/hurwitz-d4-orbits/) · [Preprint](https://zenodo.org/records/25114597) · [LaTeX](text/hurwitz-d4-orbits/) |
| `chiral-su5-d4-audit` | `physics`, `math`, `hep-lat`, `rust` | Independent formal and numerical audit of chiral `SU(5)` lattice overlap fermions on `D₄` versus `ℤ⁴` | `cargo test -p chiral-su5-d4-audit` · [Code](base/chiral-su5-d4-audit/) · [Preprint](https://zenodo.org/records/25111713) · [LaTeX](text/chiral-su5-d4-audit/) |
| `d4-reversible-fdtd` | `physics`, `compute`, `fdtd`, `rust` | Zero-snapshot exact-integer lifting-Verlet `D₄` wave propagation and reverse-time migration benchmark versus cubic FDTD | `cargo test -p d4-reversible-fdtd` · [Code](base/d4-reversible-fdtd/) |
| `e8-voronoi-llm` | `ml`, `math`, `e8`, `rust` | `E₈` Voronoi + Walsh-Hadamard 2-bit weight quantization benchmark and rate-distortion analysis | `cargo test -p e8-voronoi-llm` · [Code](base/e8-voronoi-llm/) |
| `hyperbolic-qldpc` | `quantum`, `qec`, `geometry`, `rust` | Compact 4D hyperbolic `120`-cell qutrit qLDPC threshold and spacetime overhead benchmark versus 2D surface codes | `cargo test -p hyperbolic-qldpc` · [Code](base/hyperbolic-qldpc/) |
| `physics-requirements` | `physics`, `audit`, `checklist` | Theory-agnostic 24-section audit checklist covering the Standard Model, QFT, GR, GUTs, cosmology, condensed matter, and open frontiers | [Checklist](note/physics-requirements.md) |

## Quick Start

```sh
git clone https://github.com/cluesurf/work.git && cd work
cargo test --workspace
```

## Importing Into Another Repository

Pin an exact commit SHA from this repository (never relative `../work` paths, which break CI, Docker, and git worktrees):

- **Rust (`Cargo.toml`):** `base = { git = "https://github.com/cluesurf/work.git", rev = "<sha>" }` (optionally override locally during co-development via `[patch."https://github.com/cluesurf/work.git"]` in an untracked `.cargo/config.toml`).
- **Lean 4 (`lakefile.toml`):** `[[require]]` with `git = "https://github.com/cluesurf/work.git"`, `rev = "<sha>"`, and `subDir = "base/<slug>"`.
- **TypeScript (`package.json`):** `github:cluesurf/work#path:base/<slug>&<sha>`.

## License

Code is licensed under the MIT License (see [LICENSE](LICENSE)). Preprints, figures, and written notes are shared under CC-BY-4.0.
