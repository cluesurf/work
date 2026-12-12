# d4-ym-crossover-bridge

Exact algebraic, gauge-covariance, two-step RG, and head-to-head `SU(2)` / `SU(3)` Monte Carlo study of the four-dimensional `D₄` Yang-Mills crossover window under irrational Hurwitz prime blocking versus standard `ℤ⁴` factor-2 blocking.

## What Is Verified

- **Hurwitz norm-5 gauge blocking (`q₅ = 1 + 2i`):** Exact `M_{q₅}^T M_{q₅} = 5 I₄`, `det(M_{q₅}) = 25 = 1 + 24`, scale step `√5 ≈ 2.2361`, irrational `SO(4)` rotation angle `atan(2) ≈ 63.435°`, exact 25-site Voronoi partition of the 625-site fine torus `D₄ / M_{q₅}² D₄`, and exact single-boundary-crossing property for all `15` shortest 3-step paths per coarse link.
- **Exact `SU(2)` and `SU(3)` gauge covariance:** Verified across all `300` coarse links under random local gauge transformations to `2.01 × 10⁻¹⁵` (`SU(2)`), `9.50 × 10⁻¹⁶` (`SU(3)`, unitarity error `6.77 × 10⁻¹⁶`, `det = 1` error `5.55 × 10⁻¹⁶`), and `6.62 × 10⁻¹⁵` across two iterated blocking steps on `T_{15625} -> T_{625} -> T_{25}`.
- **Analytic strong- vs weak-coupling crossover window:** Exact `D₄` bivector continuum isotropy (`2.66 × 10⁻¹⁵` error) yields matched bare coupling `2N/g₀² = 2 β_{D₄} = β_{ℤ⁴}`. Using exact `SU(2)` Bessel character ratios `u₁(β) = I₂(β) / I₁(β)` and character excess `Φ(β)`, Kotecký-Preiss strong-coupling convergence extends `1.91×` further in `4/g₀²` on `D₄` (`0.03324` vs `0.01740`), while against the heuristic single-plaquette Peierls small-field threshold `4 ln(1 + Δ_p)` (`4/g₀² = 24.728` on `D₄`, `12.178` on `ℤ⁴`), the unit-consistent scale-invariant window ratio `β_weak / β_strong` is `744.0` on `D₄` vs `699.7` on `ℤ⁴` (`6.3%` wider on `D₄`). The intermediate analytic gap remains candidly open.
- **Matched `SU(2)` and `SU(3)` Monte Carlo (`D₄` `625 -> 25` vs `ℤ⁴` `1296 -> 81`):** Smooth, monotone, hysteresis-free crossover on both lattices with leave-one-block-out jackknife error bars on every observable. Perimeter- and corner-cancelled 4-radius Cornell static-potential isotropy (`r/a ∈ {1, √2, √3, 2}`) evaluated on identical matched continuum couplings gives `δ_iso = 4.44%` (`T_{625}`) and `2.51%` (`T_{15625}`) vs `7.16%` (`ℤ⁴` `L=6`) for `SU(2)` (`1.61×` / `2.86×` tighter) and `4.45%` vs `7.21%` for `SU(3)` (`1.62×` tighter), eliminating `ℤ⁴`'s systematic `2%--23%` `O(a²)` off-axis inversion `V₁(√3) > V₁(2)` (restoring strict monotonicity `V₁(√3) < V₁(2)` at five of six jointly resolved `T_{625}` couplings, with a `0.03%` statistical near-tie inside jackknife noise at `4/g₀² = 3.6`).
- **Two-step Hurwitz RG (`T_{15625} -> T_{625} -> T_{25}`) & two-volume finite-size `C_V` scaling:** Tracks `β_eff^{(0)} -> β_eff^{(1)} -> β_eff^{(2)}` with jackknife error bars and perimeter-cancelled isotropy across steps `0` (`2.32%`) and `1` (`4.26%`, step 2 omitted as `r/a = 2` wraps the 25-site torus). Strictly bracketed interior specific-heat peaks across `25×` volume on `D₄` (`C_V/N_P` peak ratio `0.915 ± 0.313`, `β ∈ [1.15, 1.85]`) and `16×` volume on `ℤ⁴` (`1.564 ± 0.489`) confirm smooth crossover without first-order volume divergence.

## Verify

```sh
cargo test -p d4-ym-crossover-bridge --release
cargo run --release -p d4-ym-crossover-bridge -- --mode smoke --out base/rust/d4-ym-crossover-bridge/results-smoke.json
```

Companion Lean 4 formalization: `base/lean/Work/D4YangMillsCrossoverBridge.lean` (`6` headline theorems, zero `sorry`).
