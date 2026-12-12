# chiral-su5-d4-hmc

Unquenched dynamical Hybrid Monte Carlo (HMC) audit of chiral `SU(5)` (`10 ⊕ 5̄`) overlap fermions on the four-dimensional `D₄` root lattice versus hypercubic `ℤ⁴`:

- **Test 1 (Exact Analytic Overlap + Lüscher-Barrier HMC):** Symplectic geodesic leapfrog HMC for quenched Lüscher-barrier gauge actions, phase-quenched unquenched overlap determinants (`S_b[U] - 1/2 log det(D_ov(μ)^† D_ov(μ))`) via exact Daleckii-Krein / Loewner divided-difference forces, unmodified Wilson controls, Madras-Sokal `τ_int`, blocked jackknife errors, Creutz `⟨e^{-ΔH}⟩` checks, and determinant-reweighting cross-checks on `SU(5)` (`D₄ [2,2,2,2]` vs `ℤ⁴ [2,2,2,2]`) and `SU(2) ⊂ SU(5)` (`D₄ [4,4,2,2]` vs `ℤ⁴ [4,2,2,2]`).
- **Test 2 (Dynamical Mirror-Fermion Decoupling Spectrum):** Ensemble mean and worst-case mirror leakage `w(τ, -|λ|)` across `τ ∈ {0.5, 1, 2, 5, 10}`, physical-vs-doubler spectral gaps, unquenched determinant repulsion, and unbarriered rough-coupling negative controls.
- **Test 3 (Genuine 4D Dynamical Link-Derivative Exponential Locality):** Exact Loewner Fréchet derivatives `∂D_ov/∂U_ℓ` and `|∂_ℓ Im(spark)|` on live 4D HMC ensembles (`D₄ [8,2,2,2]` vs `ℤ⁴ [8,2,2,2]`) over distances `r = 0..=4`.
- **Test 4 (Dynamical Pfaffian Phase, `stage` Stability & Gauge-Averaged Lu-Shao UV-RP):** Compressed Pfaffian phase reweighting `⟨e^{iθ}⟩_pq`, `stage(P(U), C(u))` stability, exact local `SU(5)` gauge invariance vs anomalous `10`-only negative control, and ensemble-averaged overlap Weyl Gram matrices vs strictly time-local (`r_time = 1`) and naive isotropic (`r_time = √2`) 5D Shamir donors.

## Verify

```sh
cargo test -p chiral-su5-d4-hmc
cargo run --release -p chiral-su5-d4-hmc -- --mode smoke --out base/rust/chiral-su5-d4-hmc/results-smoke.json
```
