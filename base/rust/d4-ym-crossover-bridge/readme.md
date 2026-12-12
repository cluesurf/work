# d4-ym-crossover-bridge

Exact algebraic, gauge-covariance, two-step RG, and head-to-head `SU(2)` / `SU(3)` Monte Carlo study of the four-dimensional `D₄` Yang-Mills crossover window under irrational Hurwitz prime blocking versus standard `ℤ⁴` factor-2 blocking.

## What Is Verified

- **Hurwitz norm-5 gauge blocking (`q₅ = 1 + 2i`):** Exact `M_{q₅}^T M_{q₅} = 5 I₄`, `det(M_{q₅}) = 25 = 1 + 24`, scale step `√5 ≈ 2.2361`, irrational `SO(4)` rotation angle `atan(2) ≈ 63.435°`, exact 25-site Voronoi partition of the 625-site fine torus `D₄ / M_{q₅}² D₄`, and exact single-boundary-crossing property for all `15` shortest 3-step paths per coarse link.
- **Exact `SU(2)` and `SU(3)` gauge covariance:** Verified across all `300` coarse links under random local gauge transformations to `2.01 × 10⁻¹⁵` (`SU(2)`), `9.50 × 10⁻¹⁶` (`SU(3)`, unitarity error `6.77 × 10⁻¹⁶`, `det = 1` error `5.55 × 10⁻¹⁶`), and `6.62 × 10⁻¹⁵` across two iterated blocking steps on `T_{15625} -> T_{625} -> T_{25}`.
- **Analytic strong- vs weak-coupling crossover window:** Exact `D₄` bivector continuum isotropy (`2.66 × 10⁻¹⁵` error) yields matched bare coupling `2N/g₀² = 2 β_{D₄} = β_{ℤ⁴}`. Using exact `SU(2)` Bessel character ratios `u₁(β) = I₂(β) / I₁(β)` and character excess `Φ(β)`, Kotecký-Preiss strong-coupling convergence extends `1.91×` further in `4/g₀²` on `D₄` (`0.03324` vs `0.01740`), while the intermediate analytic gap `[β_strong, β_weak]` (`[0.01662, 12.364]` on `D₄`, `[0.01740, 12.178]` on `ℤ⁴`) remains candidly open.
- **Matched `SU(2)` and `SU(3)` Monte Carlo (`D₄` `625 -> 25` vs `ℤ⁴` `1296 -> 81`):** Smooth, monotone, hysteresis-free crossover on both lattices (`hot-vs-cold` peak plaquette difference `< 0.005`), RG-blocked effective couplings `β_eff(β)`, and `17.9×` (`SU(2)`) / `17.8×` (`SU(3)`) tighter equal-area Wilson-loop rotational isotropy on `D₄` (`1.72%` / `1.71%` vs `30.8%` / `30.5%` on `ℤ⁴`).
- **Two-step Hurwitz RG (`T_{15625} -> T_{625} -> T_{25}`) & two-volume finite-size `C_V` scaling:** Tracks `β_eff^{(0)} -> β_eff^{(1)} -> β_eff^{(2)}` and rotational isotropy across steps `0, 1, 2` (`0.19% -> 2.34% -> 6.29%`), and confirms smooth crossover without first-order volume divergence (`C_V` peak ratio `0.961` across `25×` volume on `D₄`, `1.822` across `16×` volume on `ℤ⁴`).

## Verify

```sh
cargo test -p d4-ym-crossover-bridge --release
cargo run --release -p d4-ym-crossover-bridge -- --mode smoke --out base/rust/d4-ym-crossover-bridge/results-smoke.json
```

Companion Lean 4 formalization: `base/lean/Work/D4YangMillsCrossoverBridge.lean` (`6` headline theorems, zero `sorry`).
