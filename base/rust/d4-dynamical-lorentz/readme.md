# d4-dynamical-lorentz

4D `D₄` versus `ℤ⁴` dynamical-link gauge-matter soliton engine and emergent Lorentz frame-locking audit:

- Coupled 4D `SU(2)` dynamical link-matter Hamiltonian (`U_{x,r} ∈ SU(2)`, electric momenta `E_{x,r} ∈ ℝ³`, fundamental complex doublet `ψ_x ∈ ℂ²`, cubic-quintic saturating self-binding bag) integrated with exact `SU(2)`-gauge-covariant, `ℓ²`-norm-preserving symplectic Strang splitting and zero external waveguide or confining potential.
- Directional dispersion and live 4D soliton propagation across canonical symmetry axes `(1,0,0,0)`, `(1,1,0,0)/√2`, and `(1,1,1,1)/2`, quantifying `D₄`'s `O(a⁴)` spatial isotropy advantage over `ℤ⁴`'s `O(a²)` cubic anisotropy.
- Two-soliton counter-propagating collision and boost-covariance audit contrasting fixed-clock stepping (which breaks continuous `(4+1)D` `SO^+(4,1)` and 3D-slice `SO^+(3,1)` boost symmetry at finite momentum) against adaptive recoil-coupled frame mixing, with explicit finite-volume and non-foliation scope boundaries.
- Four-clock Lorentz-invariance violation (LIV) head-to-head audit comparing fixed synchronous clocks, live asynchronous event-driven causal-queue local unitaries, deterministic seeded Poisson-sprinkled causal-set frames (`O(N^{-1/2})` shot-noise scaling), and zero-PRNG norm-5 Hurwitz-odometer rotations (single-generator `R_{q5}^t` and full-`S^3` Lubotzky-Phillips-Sarnak shells) on `D₄` versus `ℤ⁴`.

## Verify

```sh
cargo test -p d4-dynamical-lorentz
cargo run --release -p d4-dynamical-lorentz -- --mode smoke --out base/rust/d4-dynamical-lorentz/results-smoke.json
```
