# modular-locality-and-gap-bootstrap

Exact deterministic verification of finite-size spectral-gap bootstrap bounds, real-time Lieb-Robinson and Hastings spectral-filter localization, non-commuting modular thermodynamics, joint body-weight and boundary-distance modular decompositions, and tripartite conditional mutual information across quantum spin chains and `D_4` lattice clusters.

- **Weighted Parabolic `O(1/n^2)` Gap Bootstrap, Martingale Overlaps, and Frustration Defect:** Verifies exact rational parabolic autocorrelation identities (`30 W_d`, `W_0 - W_1 = S_1`, strict dominance `W_d < W_1` for `2 <= d <= n - 1`), compares uniform Knabe against parabolic `O(1/n^2)` lower bounds on open spin-1 AKLT chains (`n = 2..6`) and a deformed anisotropic frustration-free spin-1 parent-Hamiltonian family (`a in {1.8, 2.0, 2.2}`) where uniform Knabe fails while the parabolic criterion certifies `Delta_inf > 0`. Also computes exact Nachtergaele martingale overlaps `epsilon_ell < 1 / sqrt(2)` on AKLT (`ell = 2..4`) and Majumdar-Ghosh (`ell = 2..6`), periodic `D = 0` spin-1 Heisenberg frustration defects `delta_frust(n) = E_0(H_L)/L - E_0(n)/n` (`L = 4, 6, 8`), and Weyl perturbation stability bounds.
- **Real-Time Lieb-Robinson Light Cones and Hastings Spectral Filters:** Evaluates exact operator-norm commutators `||[Z_0(t), Y_v]||_op` on an `L = 8` spin chain and `D_4` clusters (`K_4`, `O_6`), verifying sharp suppression outside the light cone, and tests Hastings Gaussian-filtered operators `O_gamma` on gapped `L = 8` transverse-field Ising chains (`g = 2.0, 3.5`), certifying monotonic spatial decay with truncation radius `r`, sharper localization at larger gap `gamma`, and adherence to the analytical Gaussian excited-state leakage ceiling.
- **Non-Commuting Modular First Law, Joint `(k, r)` Locality, Qutrit Scrambling Wall, and Tripartite CMI:** Verifies the non-commuting Klein/Umegaki first law `Tr((rho - sigma) K_sigma) - (S(rho) - S(sigma)) = D(rho || sigma)` (`err < 1e-13`), the Frobenius overlap identity, and the global quadratic ceiling `D(rho || sigma) <= (1 / lambda_min(sigma)) ||rho - sigma||_F^2` for genuinely non-commuting density matrices (`||[rho, sigma]||_F > 0.05`). Decomposes `K_A = -ln(rho_A)` and `Delta K_A = K_A - beta H_A` jointly by Pauli body weight `k` and graph distance `r` from the cut boundary across 1D chains (`L = 6, 8`) and `D_4` clusters (`K_4`, `O_6`), verifies the 6-qutrit scrambled circuit 3-body wall (`70.72%` squared weight vs exact `512 / 728 = 70.33%` combinatorial ceiling), and checks `|Tr(rho_{ABC} Delta_M) - I(A:C|B)| < 1e-13` and `||Delta_M||_op >= I(A:C|B)` across buffer widths `|B| = 1, 2, 3` on thermal, gapped, critical, and scrambled `L = 8` chains.

Companion Lean 4 module: [`Work.ModularLocalityAndGapBootstrap`](../../lean/Work/ModularLocalityAndGapBootstrap.lean).

## Verify

```sh
cargo test -p modular-locality-and-gap-bootstrap --release
cargo run -p modular-locality-and-gap-bootstrap --release -- --mode full --out base/rust/modular-locality-and-gap-bootstrap/results.json
```
