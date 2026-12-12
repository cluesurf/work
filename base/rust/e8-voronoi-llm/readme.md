# e8-voronoi-llm

`E₈` Voronoi lattice and `K = 5` spherical-shell LUT quantization paired with Walsh-Hadamard (`WHT64`) spike flattening for 2/3/4-bit LLM weight packing, real sharded safetensors quantization evaluation, and Apple Silicon Metal 3 benchmarking against `llama.cpp` (`F16`, `Q4_K_M`, `Q3_K_M`, `Q2_K`, `IQ2_XXS`).

## Capabilities

- Exact `E₈` Conway-Sloane nearest-point Voronoi encoder/decoder (`E₈ / 2ᵇ E₈`, `b = 2, 3, 4`) and 56,881-entry `K = 5` spherical-shell LUT codec (`2.2505 bpw`).
- Analytical and empirical shaping gain (`G(ℤ⁸) / G(E₈) = 1080 / 929`, `+0.6541 dB` analytical / `+0.6566 dB` empirical) plus exact VRAM footprints for `SmolLM3-3B` (`0.87 GB` at 2.25 bpw), `Qwen-2.5-7B` (`2.14 GB`), and `Llama-3-8B` (`2.26 GB`).
- Real sharded/single-file HuggingFace BF16/F16/F32 safetensors loader and layer-by-layer quantized transformer forward evaluator (`--model-dir`, `--tokens-json`, `--max-layers`, `--seq-len`, `--methods`), supporting `no_rope_layers` (`SmolLM3`), QKV biases (`Qwen2.5`), batched `lm_head` projection, and tied/untied `lm_head`.
- Apple Silicon Metal 3 compute shaders (`shaders/e8_frontier_7b.metal`) and Swift benchmark harness (`metal-bench-7b.swift`) covering `M = 1` matvec (`bf16`, `q4_k_m`, `q2_k`, `e8_2bit_lut`, `e8_{2,3,4}bit_voronoi`) and register-resident batched `M = 4` / `M = 16` GEMM (`int2_q2k_gemm`, `e8_2bit_lut_gemm`, `e8_2bit_voronoi_wht_gemm`) with strict GPU-vs-CPU parity checks (`< 1e-3`).
- Head-to-head comparison runner (`bench-vs-llamacpp.sh`) producing unified JSON and Markdown reports.

## Live Measured Summary

Full tables, hardware regimes, and explicit scope boundaries are documented in [comparison.md](comparison.md) and backed by committed JSON artifacts (`comparison-qwen25-7b.json`, `results-qwen25-7b.json`, `metal-bench-7b.json`, `results-smollm3-3b.json`, `results-smoke.json`):

- **Full-depth `Qwen/Qwen2.5-7B` WikiText-2 head-to-head (`28/28` layers, `6.53B` linear weights, `8` chunks = `4,096` tokens, `2,048` exact matched predictions at `--eval-start-offset 256`, `Apple M5 Pro`)**:
  - Baseline parity: `e8-voronoi-llm BF16` (`5.5977` PPL) matches `llama.cpp F16` (`5.5750 +/- 0.2922` PPL, `15.232 GB`, `pp512 = 1,061.67 tok/s`, `tg128 = 19.59 tok/s`) within `0.0227` (`0.4%`).
  - Data-free uniform linear RTN (evaluated with `BF16` embeddings and `lm_head`): `e8_2bit_lut_wht` (`2.2506 bpw` linear, `4.016 GB` resident / `2.143 GB` projected fully quantized) hits **`12.6547` PPL** (`10.31 dB` SQNR, `62.84%` Top-1), beating internal unclipped-RTN `q2_k` (`2.625 bpw` linear, `14.1094` PPL) and `q2_k_wht` (`13.6210` PPL) at `14.3%` fewer linear bits. `e8_3bit_voronoi_wht` (`3.250 bpw` linear, `4.832 GB` resident / `3.094 GB` projected) hits **`7.0394` PPL** (`78.37%` Top-1), and `e8_4bit_voronoi_wht` (`4.250 bpw` linear, `5.647 GB` resident / `4.046 GB` projected) hits **`6.0019` PPL** (`87.26%` Top-1) vs internal `q4_k` proxy (`4.500 bpw` linear, `6.2046` PPL).
  - Live `llama.cpp` mixed-precision GGUF baselines (`b7eeced`): `Q4_K_M` (`4.677 GB`, `4.913 bpw`, `5.8159` PPL, `tg128 = 55.63 tok/s`), `Q3_K_M` (`3.802 GB`, `3.994 bpw`, `6.5211` PPL, `tg128 = 52.95 tok/s`), `Q2_K` (`3.010 GB`, `3.162 bpw`, `9.0276` PPL, `tg128 = 66.77 tok/s`), and `IQ2_XXS` (`imatrix` required by `llama-quantize`, `2.267 GB`, `2.382 bpw`, `10.8711` PPL, `tg128 = 65.82 tok/s`).
- **Apple Silicon Metal 3 linear kernels (`Apple M5 Pro`, `0` parity failures, max GPU-vs-CPU error `<= 1.62e-05`, WHT64 error `0.00e+00`)**:
  - Single-token decode (`M = 1`, `qwen25_7b_gate_proj` `18944 x 3584`): `bf16_matvec` `612.26 us` (`16.99 tok/s`), `int2_q2k_matvec` `99.90 us` (`104.16 tok/s`), `e8_2bit_lut_matvec` `267.24 us` (`38.93 tok/s`, `2.29x` faster than BF16, `2.07x` faster than zero-LUT `e8_2bit_voronoi_wht_matvec` at `551.95 us`, still ALU-bound vs `Q2_K`).
  - Batched speculative decode / prefill (`M = 16`, `qwen25_7b_gate_proj`): `e8_2bit_lut_gemm_m16` hits `81.95 us/tok` (`1657.0 GFLOP/s`, `126.97 tok/s`) and zero-LUT `e8_2bit_voronoi_wht_gemm_m16` hits `84.62 us/tok` (`1604.8 GFLOP/s`, `122.97 tok/s`), both beating `int2_q2k_gemm_m16` (`86.07 us/tok`, `1577.8 GFLOP/s`, `120.90 tok/s`) at `14.3%` lower weight memory.
- **Secondary real-weight checkpoint (`SmolLM3-3B`, `2/36` layers = `156.2M` weights/method)**: weight SQNR `10.17 dB` for `e8_2bit_lut_wht` vs `9.58 dB` for `q2_k` and `9.02 dB` for `iq2_xxs_proxy`, and `21.26 dB` for `e8_4bit_voronoi_wht` vs `20.68 dB` for `q4_k`.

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
