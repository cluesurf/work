# coxeter-3434-spectral-analysis

Exact deterministic verification of horospherical Radon and Helgason-Fourier harmonic analysis, `W(F_4)`-quotiented suffix-automaton spectral-radius certification, and non-radial `M_pair(ζ_18)` Herglotz-Cayley resolvent contraction on the 4D hyperbolic `{3,4,3,4}` right-angled Coxeter group `W(Γ_24)`:

- **Exact Horospherical Radon and Helgason-Fourier Analysis:** Exact `O^+(4,1)` Poisson kernel `P(x, ξ)` over `B_0..B_3` (`1, 24, 456, 8376` cells), certifying zero cocycle error (`44,285` exact checks), zero parabolic cusp-stabilizer error (`35,428` checks), the exact `[6, 12, 6]` horosphere-step census `{1, 1/3, 1/5}`, Mellin factorization and Fourier-Poisson adjointness (`< 3e-14`), exact `ℍ⁴` continuum Harish-Chandra symmetry `φ_s(arccosh 3) = φ_{3-s}(arccosh 3)` (`< 2e-15`, principal-series minimum `24 φ_{3/2} = 10.877927`), spherical 5-design isotropy, and the exact degree-6 Chevalley `3 : 2` splitting (`12` at ideal cusps versus `18` at facet normals).
- **Suffix-Automaton Spectral-Radius Certification and Return Moments:** Builds the exact `W(F_4)`-quotiented suffix-cone hierarchy `S_1..S_5` (`4, 19, 169, 2197, 34523` states and `3, 23, 220, 2801, 43312` pointed-cone edge orbits), solves the exact Gabber-Galil / Collatz-Wielandt geometric program via dual Perron-Frobenius KKT + Gauss-Seidel Reciprocal-Schur projection, certifies monotone convergence into `[11.331541, 11.443771]` (`S_1` exact `ℚ` bound `41565599 / 3485000 = 11.927001`, `S_2` exact `ℚ` bound `46166277 / 4015000 = 11.498450`), computes exact even return-walk moments `a_0..a_{12}` (`1, 24, 1320, 96816, 8236104, 766437264, 75716034000`), and verifies algebraic candidate exclusions (`2 √23 < 11 < 11.3315`, `11.4438 < 12 < 24`, with `1 + √109 ≈ 11.4403` inside the bracket).
- **Non-Radial `M_pair(ζ_18)` Herglotz-Cayley Resolvent Audit:** Verifies the exact minimal cubics `g^3 - 6 g^2 + 9 g - 1 = 0` inside `ℤ[ζ_9]` and `v^3 - 33 v^2 + 27 v - 3 = 0` (`cot(π/18) = 5.671282 > 17/3`), and separates rigorous infinite-graph Schur / spectral-radius-sharpened Herglotz contraction (`max ‖P_s Im G_0 P_s‖ ≤ 0.7227 < 2.8356 = (1/2) cot(π/18)` across `100%` of the `16.88%` Bethe-supported arc) from unlumped finite-ball `B_1 (25)`, `B_2 (481)`, and `B_3 (8857)` non-radial sparse Hermitian Lanczos diagnostics (`max ‖P_s Im G_0 P_s‖ = 0.4967`, `σ_min(I - K_BS) ∈ [0.9503, 1.0615]`).

Companion Lean 4 module: [`Work.Coxeter3434SpectralAnalysis`](../../lean/Work/Coxeter3434SpectralAnalysis.lean).

## Verify

```sh
cargo test -p coxeter-3434-spectral-analysis --release
cargo run -p coxeter-3434-spectral-analysis --release -- --full --out base/rust/coxeter-3434-spectral-analysis/results.json
```
