# e8-voronoi-llm

`E₈` Voronoi lattice and `K = 5` spherical-shell LUT quantization paired with Walsh-Hadamard (`WHT64`) spike flattening for 2/3/4-bit LLM weight packing, real sharded safetensors perplexity evaluation, and Apple Silicon Metal 3 benchmarking against `llama.cpp` (`F16`, `Q4_K_M`, `Q3_K_M`, `Q2_K`, `IQ2_XXS`).

## Capabilities

- Exact `E₈` Conway-Sloane nearest-point Voronoi encoder/decoder (`E₈ / 2ᵇ E₈`, `b = 2, 3, 4`) and 56,881-entry `K = 5` spherical-shell LUT codec (`2.2505 bpw`).
- Analytical and empirical shaping gain (`G(ℤ⁸) / G(E₈) = 1080 / 929 > 0.65 dB`) plus exact VRAM footprints for `SmolLM3-3B`, `Qwen-2.5-7B`, and `Llama-3-8B`.
- Real sharded/single-file HuggingFace BF16/F16/F32 safetensors loader and layer-by-layer quantized transformer forward evaluator (`--model-dir`, `--tokens-json`, `--max-layers`, `--seq-len`, `--methods`), supporting `no_rope_layers` (`SmolLM3`), QKV biases (`Qwen2.5`), and tied/untied `lm_head`.
- Apple Silicon Metal 3 compute shaders (`shaders/e8_frontier_7b.metal`) and Swift benchmark harness (`metal-bench-7b.swift`) covering `M = 1` matvec (`bf16`, `q4_k_m`, `q2_k`, `e8_2bit_lut`, `e8_{2,3,4}bit_voronoi`) and register-resident batched `M = 4` / `M = 16` GEMM (`int2_q2k_gemm`, `e8_2bit_lut_gemm`, `e8_2bit_voronoi_wht_gemm`) with strict GPU-vs-CPU parity checks (`< 1e-3`).
- Head-to-head comparison runner (`bench-vs-llamacpp.sh`) producing unified JSON and Markdown reports.

## Verify

```sh
cargo test -p e8-voronoi-llm
```

## Real-Model Evaluation

```sh
cargo run --release -p e8-voronoi-llm -- \
  --full \
  --model-dir /path/to/checkpoint \
  --tokens-json /path/to/wikitext-tokens.json \
  --out /path/to/results.json
```

## Head-to-Head vs `llama.cpp`

```sh
sh bench-vs-llamacpp.sh \
  --model-dir /path/to/checkpoint \
  --gguf-dir /path/to/ggufs \
  --wikitext /path/to/wiki.test.raw \
  --out-dir ./bench-out
```
