# d4-curved-overlap-gravity

Curved-space four-dimensional `D₄` Regge heat-kernel, overlap/Wilson-Dirac Lichnerowicz sign map, exact Sakharov-Kabat Standard Model spin-sum table, and local vs nonlocal 3-body modular-Hamiltonian weight audit:

- **Curved 4D `D₄` scalar Laplace-Beltrami + `ξ R` heat-kernel `a₁` extraction:** Conformal volume-preserving 4D `D₄` complex (`32,768` sites in smoke, `80,000` in full) with local-metric flat subtraction, cross-checked against the exact `S⁴` spherical-harmonic spectrum (`a₁ / R = 1/6 - ξ`, zero crossing at conformal `ξ = 1/6`) and a `49`-site `24`-regular `D₄ / M_{q₇} D₄` signed Regge deficit scan (`ε_R ∈ [-0.10, +0.10]`, exact zero shift at `R = 0`).
- **Discrete curved `D₄` overlap & Wilson-Dirac Lichnerowicz kernel (`D_ov^† D_ov` and `H_W²`):** Maps `m₀ ∈ [0.4, 1.8]` and curvature coupling `α_R`, showing explicitly where the bare canonical overlap kernel (`m₀ = 1.0, α_R = 0`) yields a repulsive sign (`N_eff < 0`) and where curvature coupling (`α_R > 0`), lower Wilson mass, or minimal scalar matter content flips `N_eff` strictly attractive (`N_eff > 0`).
- **Exact Sakharov-Kabat Standard Model spin-sum audit:** Exact rational `W_spin = N_s (1 - 6 ξ) + 2 N_f - 4 N_v` vs bulk-only sums omitting the Kabat contact term `-6 N_v`, for Standard Model field content (`N_s = 4, N_v = 12`) without (`N_f = 45/2`) and with `3 ν_R` (`N_f = 24`), paired with the Chamseddine-Connes fermionic spectral trace `2 N_D > 0`.
- **Local vs nonlocal `≥ 3`-body modular-weight audit:** Exact orthogonal Pauli-string Frobenius decomposition (`w_1 + w_2 + w_{≥3} = ‖K̃‖_F²`, `‖e^{-K} - ρ_A‖_F < 1e-11`) on interacting qubit clusters (`N = 4, 6, 8`), contrasting strictly 2-local Gibbs controls (`w_{≥3} = 0`) against global thermal reduced states and dynamically quenched states where genuine `≥ 3`-body nonlocal weight grows to an `O(1)` fraction.

Companion Lean module: `Work.CurvedD4InducedGravitySign` (`base/lean/Work/CurvedD4InducedGravitySign.lean`).

## Verify

```sh
cargo test -p d4-curved-overlap-gravity
cargo run --release -p d4-curved-overlap-gravity -- --mode smoke --out base/rust/d4-curved-overlap-gravity/results-smoke.json
```
