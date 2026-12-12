# d4-ym-crossover-bridge

Exact algebraic, gauge-covariance, and head-to-head `SU(2)` Monte Carlo study of the four-dimensional `D₄` Yang-Mills crossover window under Hurwitz norm-5 blocking versus standard `ℤ⁴` factor-2 blocking.

## What Is Verified

- **Hurwitz norm-5 gauge blocking (`q₅ = 1 + 2i`):** Exact `M_{q₅}^T M_{q₅} = 5 I₄`, `det(M_{q₅}) = 25 = 1 + 24`, scale step `√5 ≈ 2.2361`, irrational `SO(4)` rotation angle `atan(2) ≈ 63.435°`, exact 25-site Voronoi partition of the 625-site fine torus `D₄ / M_{q₅}² D₄`, and exact single-boundary-crossing property for all `15` shortest 3-step paths per coarse link.
- **Exact `SU(2)` and `SU(3)` gauge covariance:** Verified across all `300` coarse links under random local gauge transformations to `2.01 × 10⁻¹⁵` (`SU(2)`) and `9.50 × 10⁻¹⁶` (`SU(3)`, with unitarity error `6.77 × 10⁻¹⁶` and `det = 1` error `5.55 × 10⁻¹⁶`).
- **Analytic strong- vs weak-coupling crossover window:** Exact `D₄` bivector continuum isotropy (`2.66 × 10⁻¹⁵` error) yields matched bare coupling `4/g₀² = 2 β_{D₄} = β_{ℤ⁴}`. Using exact `SU(2)` Bessel character ratios `u₁(β) = I₂(β) / I₁(β)` and character excess `Φ(β)`, Kotecký-Preiss strong-coupling convergence extends `1.91×` further in `4/g₀²` on `D₄` (`0.03324` vs `0.01740`), while the intermediate analytic gap `[β_strong, β_weak]` (`[0.01662, 12.364]` on `D₄`, `[0.01740, 12.178]` on `ℤ⁴`) remains candidly open.
- **Matched `SU(2)` heat-bath Monte Carlo (`D₄` `625 -> 25` vs `ℤ⁴` `1296 -> 81`):** Smooth, monotone, hysteresis-free crossover on both lattices (`hot-vs-cold` peak plaquette difference `< 0.005`), RG-blocked effective couplings `β_eff(β)`, Creutz string-tension proxies, thin-vortex density, and `17.9×` tighter equal-area Wilson-loop rotational isotropy across the crossover on `D₄` (`1.72%` statistical noise vs `30.8%` hypercubic breaking on `ℤ⁴`).

## Verify

```sh
cargo test -p d4-ym-crossover-bridge
cargo run --release -p d4-ym-crossover-bridge -- --mode smoke --out base/rust/d4-ym-crossover-bridge/results-smoke.json
```

Companion Lean 4 formalization: `base/lean/Work/D4YangMillsCrossoverBridge.lean` (`4` headline theorems, zero `sorry`).
