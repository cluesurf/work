# hyperbolic-typicality-boundary

Exact deterministic verification of finite-shell typicality concentration, hyperbolic `{3,4,3,4}` outward record redundancy, reduced-state decoherence suppression, and finite-state reversible bijection periodicity boundaries:

- **Finite-Shell Typicality Concentration Sweep:** Exact `u128` rational binomial (`N ∈ {4, 8, 12, 16, 20}` in smoke mode, up to `N = 28` in full mode) and trinomial (`N ∈ {4, 8, 12, 16}`) ensembles, plus overflow-free log-space binomial and trinomial sweeps across `N ∈ {32, 64, 128, 256, 512}` at `ε ∈ {1/8, 1/16}`, comparing Born-squared typicality weight `W_typical(N, ε)` against unweighted branch counting `C_typical(N, ε)`, paired with exact Hoeffding and Chernoff-KL upper-bound verification.
- **Hyperbolic Shell Record Redundancy and Decoherence Suppression:** Exact `{3,4,3,4}` outward shell counts (`1, 24, 432, ...`) and proven `18^D` shell floor for `D = 1..=8`, with exact bipartite reduced-density-matrix off-diagonal decay `|⟨e_0|e_1⟩|^{N_copies}` alongside exact unitarity preservation (`Tr(ρ) = 1`).
- **Finite-State Deterministic Orbit Periodicity and Envariance Parity Audit:** Exhaustive cycle-decomposition audits on `D₄` 24-root and qutrit reversible bijections (`∑ L_c = |State|`, zero single-shot branching from fixed initial states), exact `(p + q)`-counter rational envariance parity, and explicit two-model separation of unique single-shot actualization from reversible dynamics plus envariance weights.

Companion Lean 4 module: [`Work.HyperbolicTypicalityBoundary`](../../lean/Work/HyperbolicTypicalityBoundary.lean).

## Verify

```sh
cargo test -p hyperbolic-typicality-boundary
```
