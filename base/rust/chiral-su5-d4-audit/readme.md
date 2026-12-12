# chiral-su5-d4-audit

Independent numerical stress tests comparing chiral `SU(5)` (`10 ⊕ 5̄`) lattice overlap fermions on the four-dimensional `D₄` root lattice versus hypercubic `ℤ⁴`:

- Free Wilson doubler-band compression (`[2, 8/3]` on `D₄` vs `[2, 8]` on `ℤ⁴`, `8.82×` lower overlap kernel condition number).
- Coarsened-link `1/15,360` hard-mask exclusion across finite-`β` Wilson Monte Carlo ensembles.
- Exact zero-determinant `stage(P, C)` singularities on instanton sectors and finite-time heat-kernel donor mirror-mode leakage.
- Finite-cutoff reflection-positivity checks and temporal-hopping controls.

Companion preprint: [Zenodo `10.5281/zenodo.25111713`](https://zenodo.org/records/25111713) · [LaTeX source](../../text/chiral-su5-d4-audit/).

## Verify

```sh
cargo test -p chiral-su5-d4-audit
```
