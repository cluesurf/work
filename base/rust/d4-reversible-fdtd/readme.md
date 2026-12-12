# d4-reversible-fdtd

Zero-snapshot, exact-integer lifting-Verlet wave propagation and reverse-time migration (RTM) benchmark on 3D/4D `D₄` lattices compared against standard cubic FDTD:

- Exact integer bijection across arbitrary step counts with `0` saved wavefield checkpoints and exact adjoint RTM recovery.
- Fourth-order `O(a⁴)` rotational isotropy eliminating `O(a²)` cubic grid dispersion distortion.
- Explicit dissipative boundary (CPML) scope boundary separating lossless reversible interiors from absorbing boundaries.

## Verify

```sh
cargo test -p d4-reversible-fdtd
```
