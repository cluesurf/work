# ClueSurf Work

Open mathematical proofs, independent audits of public research, standalone engineering benchmarks, preprints, and cross-domain reference notes.

Every package under [`base/`](base/) is self-contained and verifies independently with a single command. Preprints live under [`text/`](text/) with matching slugs, and general reference notes live under [`note/`](note/).

## Index

| Slug | Tags | Summary | Artifacts |
| :--- | :--- | :--- | :--- |
| `chiral-su5-d4-audit` | `physics`, `math`, `hep-lat`, `lean4`, `rust` | Independent formal and numerical audit of chiral `SU(5)` lattice overlap fermions on `D₄` versus `ℤ⁴` | [Preprint (Zenodo)](https://zenodo.org/records/25111713) · [Source](text/chiral-su5-d4-audit/) |
| `hurwitz-d4-orbits` | `math`, `physics`, `number-theory`, `lean4`, `rust` | Hurwitz prime-orbit decomposition, `25`-coloring unification, irrational `SO(4)` prime blocking, and `D₄` isotropy | [Preprint (Zenodo)](https://zenodo.org/records/25114597) · [Source](text/hurwitz-d4-orbits/) |
| `physics-requirements` | `physics`, `audit`, `checklist` | Theory-agnostic 24-section audit checklist covering the Standard Model, QFT, GR, GUTs, cosmology, condensed matter, and open frontiers | [Checklist](note/physics-requirements.md) |

## Repository Structure

- [`base/`](base/): Flat, self-contained code, formal proof, and benchmark packages (one timeless kebab-case folder per topic, zero overlapping category trees).
- [`text/`](text/): Standalone LaTeX manuscripts and compiled PDFs using matching slugs.
- [`note/`](note/): General cross-domain technical notes, audit checklists, and research references.

## License

Code is licensed under the MIT License (see [LICENSE](LICENSE)). Preprints, figures, and written notes are shared under CC-BY-4.0.
