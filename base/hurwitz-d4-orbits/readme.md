# hurwitz-d4-orbits

Exact algebraic and numerical verification of Hurwitz prime-orbit blocking on the four-dimensional `D₄` root lattice:

- Exact kernel unification `ker(h) = L_{q₅} D₄` equating the optimal distance-2 `25`-coloring with norm-5 Hurwitz blocking (`3,281` sites in `[-4, 4]⁴`).
- Exact `23`-element Hurwitz unit difference-norm census `{1: 8, 2: 6, 3: 8, 4: 1}` and strictly free right `2T`-orbit decompositions across primes `p ∈ {5, 7, 11, 13, 17, 19, 23}` and composites `m ∈ {25, 35}` alongside non-free negative controls at `p = 2, 3`.
- Multiscale Voronoi block construction and symmetry-aligned `D₄` vs `ℤ⁴` coarse-Laplacian isotropy (`719.3×`, `179.3×`, `44.3×`) and Brillouin-zone aliasing suppression.
- Distance-2 conflict-free parallel schedules (`p ≥ 5` zero collisions vs `168`/`48` at `p = 2, 3`) and `2T`-equivariant constant-distance (`d = 2`) CSS testbed codes.

Companion preprint: [Zenodo `10.5281/zenodo.25114597`](https://zenodo.org/records/25114597) · [LaTeX source](../../text/hurwitz-d4-orbits/).

## Verify

```sh
cargo test -p hurwitz-d4-orbits
```
