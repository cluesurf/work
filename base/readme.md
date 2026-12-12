# Base Packages

Each directory inside `base/<slug>/` is a self-contained research artifact, formal proof bundle, or engineering benchmark that builds and verifies independently from inside its own folder.

## Package Contract

1. **Flat timeless slug:** Match the corresponding `text/<slug>/` preprint slug when paired with a paper.
2. **Self-contained:** Include a local `readme.md` stating scope, exact verification command, and known boundaries or negative controls.
3. **Fast check:** Keep the default verification command (`cargo test`, `lake build`, or script check) fast and reproducible with zero hidden dependencies outside the package folder.
