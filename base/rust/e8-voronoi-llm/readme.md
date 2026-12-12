# e8-voronoi-llm

`E₈` Voronoi lattice and `K = 5` spherical-shell LUT quantization paired with Walsh-Hadamard (`WHT64`) spike flattening for 2/3/4-bit LLM weight packing, real sharded safetensors quantization evaluation, and Apple Silicon Metal 3 benchmarking against `llama.cpp` (`F16`, `Q4_K_M`, `Q3_K_M`, `Q2_K`, `IQ2_XXS`).

## Capabilities

- Exact `E₈` Conway-Sloane nearest-point Voronoi encoder/decoder (`E₈ / 2ᵇ E₈`, `b = 2, 3, 4`) and 56,881-entry `K = 5` spherical-shell LUT codec (`2.2505 bpw`).
- Analytical and empirical shaping gain (`G(ℤ⁸) / G(E₈) = 1080 / 929`, `+0.6541 dB` analytical / `+0.6566 dB` empirical) plus exact VRAM footprints for `SmolLM3-3B` (`0.87 GB` at 2.25 bpw), `Qwen-2.5-7B` (`2.14 GB`), and `Llama-3-8B` (`2.26 GB`).
- Real sharded/single-file HuggingFace BF16/F16/F32 safetensors loader and layer-by-layer quantized transformer forward evaluator (`--model-dir`, `--tokens-json`, `--max-layers`, `--seq-len`, `--methods`), supporting `no_rope_layers` (`SmolLM3`), QKV biases (`Qwen2.5`), batched `lm_head` projection, and tied/untied `lm_head`.
- Apple Silicon Metal 3 compute shaders (`shaders/e8_frontier_7b.metal`) and Swift benchmark harness (`metal-bench-7b.swift`) covering `M = 1` matvec (`bf16`, `q4_k_m`, `q2_k`, `e8_2bit_lut`, `e8_{2,3,4}bit_voronoi`) and register-resident batched `M = 4` / `M = 16` GEMM (`int2_q2k_gemm`, `e8_2bit_lut_gemm`, `e8_2bit_voronoi_wht_gemm`) with strict GPU-vs-CPU parity checks (`< 1e-3`).
- Head-to-head comparison runner (`bench-vs-llamacpp.sh`) producing unified JSON and Markdown reports.

## Live Measured Summary

Full tables, hardware regimes, and scope boundaries are documented in [comparison.md](comparison.md) and backed by committed JSON artifacts (`metal-bench-7b.json`, `results-smollm3-3b.json`, `results-smoke.json`, `eval-tokens-smollm3.json`):

- **Apple Silicon Metal 3 (`Apple M5 Pro`, `0` parity failures, max GPU-vs-CPU error `<= 1.62e-05`, WHT64 error `0.00e+00`)**:
  - Single-token decode (`M = 1`, `qwen25_7b_gate_proj` `18944 x 3584`): `bf16_matvec` `612.26 us` (`16.99 tok/s`), `int2_q2k_matvec` `99.90 us` (`104.16 tok/s`), `e8_2bit_lut_matvec` `267.24 us` (`38.93 tok/s`, `2.29x` faster than BF16, `2.07x` faster than zero-LUT `e8_2bit_voronoi_wht_matvec` at `551.95 us`, still ALU-bound vs `Q2_K`).
  - Batched speculative decode / prefill (`M = 16`, `qwen25_7b_gate_proj`): `e8_2bit_lut_gemm_m16` hits `81.95 us/tok` (`1657.0 GFLOP/s`, `126.97 tok/s`) and zero-LUT `e8_2bit_voronoi_wht_gemm_m16` hits `84.62 us/tok` (`1604.8 GFLOP/s`, `122.97 tok/s`), both beating `int2_q2k_gemm_m16` (`86.07 us/tok`, `1577.8 GFLOP/s`, `120.90 tok/s`) at `14.3%` lower weight memory.
- **Real-weight `SmolLM3-3B` BF16 safetensors (`2/36` full layers = `156.2M` weights/method, `460` tokens / `456` predictions)**:
  - Weight SQNR: `e8_2bit_lut_wht` (`10.17 dB`, `2.251 bpw`) beats `q2_k` (`9.58 dB`, `2.625 bpw`) by `+0.59 dB` and `iq2_xxs_proxy` (`9.02 dB`, `2.0625 bpw`) by `+1.15 dB`; `e8_4bit_voronoi_wht` (`21.26 dB`, `4.25 bpw`) beats `q4_k` (`20.68 dB`, `4.50 bpw`) by `+0.58 dB`.
  - Truncated-depth logit fidelity (data-free RTN, 2/36 layers): `e8_2bit_lut_wht` lowers KL vs BF16 by `4.33x` vs `iq2_xxs_proxy` (`8.77` vs `38.00`), while `q2_k` (`+0.375 bpw` higher bitrate with per-16 asymmetric sub-mins) retains lower data-free RTN KL (`0.57`). Full-depth 36-layer perplexity and `llama.cpp` GGUF sweeps on 7B/8B checkpoints require running `bench-vs-llamacpp.sh` with local GGUFs and `wiki.test.raw`.

## Verify

```sh
cargo test -p e8-voronoi-llm --release
```

## Real-Model Evaluation

```sh
cargo run --release -p e8-voronoi-llm -- \
  --full \
  --model-dir /path/to/checkpoint \
  --tokens-json ./eval-tokens-smollm3.json \
  --metal-json ./metal-bench-7b.json \
  --max-layers 2 \
  --out ./results-smollm3-3b.json
```

## Head-to-Head vs `llama.cpp`

```sh
sh bench-vs-llamacpp.sh \
  --model-dir /path/to/checkpoint \
  --gguf-dir /path/to/ggufs \
  --wikitext /path/to/wiki.test.raw \
  --out-dir ./bench-out
```
