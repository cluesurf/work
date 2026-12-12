# e8-metal-neon-llm

Apple Silicon Metal GPU and ARM64 NEON `E₈` Voronoi LLM quantization and inference benchmark (`2`-bit, `3`-bit, and `4`-bit vs `Q2_K`, `Q3_K`, `Q4_K_M`, and `NF4`), including Metal compute shaders (`shaders/e8_matvec.metal`), Swift Metal harness (`metal-bench.swift`), and deterministic evaluation corpus (`eval-corpus.json`).

## Verify

```sh
cargo test -p e8-metal-neon-llm
```
