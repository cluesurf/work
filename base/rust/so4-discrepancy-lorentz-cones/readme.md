# so4-discrepancy-lorentz-cones

Exact rational `SO(4)` Hurwitz Hecke spectral engine, `S³` spherical-harmonic discrepancy benchmark, and multi-species generalized Lorentz-cone auditor:

- Exact `Ratio<i128>` Hecke spectral engine for odd primes `p ∈ {5, 7, 11, 13, 17}` acting on `SO(3)` spherical harmonics `V_j` (`j = 1..6`), certifying exact octahedral-isotypic rational eigenvalues and multiplicity-2 quadratic blocks strictly inside the Lubotzky-Phillips-Sarnak Ramanujan ceiling `2√p / (p + 1)`, exact degree-6 harmonic `P_6` contraction (`c_6(T_5) = -7/25`), and the 3D fixed subspace (`λ = 1`) in `Sym²_0(ℝ⁴)` for every single-generator cyclic orbit `{R_{q_p}^k}`.
- `SO(4)` and `S³` spherical-harmonic `L²` discrepancy benchmark (`l = 2, 4, 6, 8, 10, 12`) comparing finite `2T` (`24`) and `W(F_4)` (`1152`) floors (exact `0` at `l = 2, 4, 10` and `O(1)` floor at `l = 6, 8, 12`), single-axis cyclic orbits `{R_{q_5}^t}` stuck at `≥ 1/√3` at `l = 2`, non-Abelian `S_5` Hurwitz Hecke walks and non-backtracking LPS spheres decaying exponentially at exact spectral rates, and deterministic ChaCha20 Monte Carlo (`O(N^{-1/2})`).
- General `K`-species 3D and 4D SPD Lorentz-cone auditor certifying `GL(d, ℝ) × ℝ_{>0}` generalized-spectrum invariance, orthogonal Frobenius decomposition `‖R - I_d‖_F² = d(r - 1)² + ‖M_0‖_F²`, `(K - 1)`-parameter `A_4` and `2T` speed-ratio persistence, single-boost `r = 1` locking, and coupled 2-species wave-equation hybridization across derivative mixing, non-degenerate mass mixing, degenerate mass mixing, and boost-locked regimes.

## Verify

```sh
cargo test -p so4-discrepancy-lorentz-cones --release
cargo run --release -p so4-discrepancy-lorentz-cones -- --out base/rust/so4-discrepancy-lorentz-cones/results.json
```
