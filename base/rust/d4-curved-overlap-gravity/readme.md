# d4-curved-overlap-gravity

Curved-space four-dimensional `D₄` Regge heat-kernel, unified overlap/Wilson-Dirac Lichnerowicz spectral phase diagram, exact Sakharov-Kabat Standard Model spin-sum table, and explicit `w₀/w₁/w₂/w₃/w₄` modular-Hamiltonian weight comparison on 1D rings versus `D₄` clusters:

- **Curved 4D `D₄` scalar Laplace-Beltrami + `ξ R` heat-kernel `a₁` extraction:** Conformal volume-preserving 4D `D₄` complex (`32,768` sites in smoke, `80,000` in full) with local-metric flat subtraction, cross-checked against the exact `S⁴` spherical-harmonic spectrum (`a₁ / R = 1/6 - ξ`, zero crossing at conformal `ξ = 1/6`) and a `49`-site `24`-regular `D₄ / M_{q₇} D₄` signed Regge deficit scan (`ε_R ∈ [-0.10, +0.10]`, exact zero shift at `R = 0`).
- **Discrete curved `D₄` overlap & Wilson-Dirac Lichnerowicz kernel (`D_ov^† D_ov` and `H_W²`):** Maps `m₀ ∈ [0.4, 1.8]` and curvature coupling `α_R`, verifying proper-time stability across `t_ov ∈ {0.85, 1.25, 1.80}` and extracting the unified attractive/repulsive phase-boundary curve `ξ_H^{crit}(m₀, α_R, N_f, N_g, N_s)` across five benchmark matter spectra (minimal SM, SM + `3 ν_R`, minimal `SU(5)`, minimal `SO(10)`, and scalar-augmented SM) both with and without the Kabat gauge contact term (`-6 N_g`).
- **Exact Sakharov-Kabat Standard Model spin-sum audit:** Exact rational `W_spin = N_s (1 - 6 ξ) + 2 N_f - 4 N_v` vs bulk-only sums omitting the Kabat contact term `-6 N_v`, for Standard Model field content (`N_s = 4, N_v = 12`) without (`N_f = 45/2`) and with `3 ν_R` (`N_f = 24`), paired with the Chamseddine-Connes fermionic spectral trace `2 N_D > 0`.
- **Explicit `w₀/w₁/w₂/w₃/w₄` modular-weight audit (1D rings vs `D₄` clusters):** Exact orthogonal Pauli-string Frobenius decomposition (`w₀ + w₁ + w₂ + w₃ + w₄ = ‖K‖_F²`, `‖e^{-K} - ρ_A‖_F < 1e-11`) separating exact 3-body (`w₃`) and `≥ 4`-body (`w₄`) weights across 1D rings (`N = 4, 6, 8`) and exact `D₄` nearest-neighbor clusters (`K₄` tetrahedron, 6-site `24`-cell octahedral facet `O₆`, and 8-site octahedral bipyramid `O₈`), contrasting strictly 2-local Gibbs controls (`w₃ = w₄ = 0`) against global thermal reduced states and dynamically quenched states.

Companion Lean module: `Work.CurvedD4InducedGravitySign` (`base/lean/Work/CurvedD4InducedGravitySign.lean`).

## Verify

```sh
cargo test -p d4-curved-overlap-gravity --release
cargo run --release -p d4-curved-overlap-gravity -- --mode smoke --out base/rust/d4-curved-overlap-gravity/results-smoke.json
```
