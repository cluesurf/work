# E8 Voronoi and Spherical-Shell LUT vs Scalar Baselines

Live Apple Silicon Metal 3 kernel benchmarks (`Apple M5 Pro`) and real-weight `SmolLM3-3B` safetensors quantization measurements for `e8-voronoi-llm`.

## Measurement Scope and Boundaries

Measured live and committed as deterministic JSON artifacts in this crate:

- **Apple Silicon Metal 3 compute benchmarks** (`metal-bench-7b.json`): live GPU execution on `Apple M5 Pro` (unified memory, 68 MB SLC-flushing ring buffer pool, median of 7 timed batches, `0` parity failures, WHT64 GPU-vs-CPU max abs error `0.00e+00`, every kernel GPU-vs-CPU max abs error `<= 1.62e-05`). Covers all 5 `Qwen-2.5-7B` and `Llama-3-8B` projection shapes across `M = 1` matvec and `M = 4` / `M = 16` batched GEMM.
- **Real-weight `SmolLM3-3B` evaluation** (`results-smollm3-3b.json`): live BF16 safetensors evaluation of `HuggingFaceTB/SmolLM3-3B` (`SmolLM3ForCausalLM`, `config.json` SHA-256 `c72b1031...`, `model.safetensors.index.json` SHA-256 `e3a7254c...`). Evaluates all 9 quantization methods across 100% of all 7 projections in layers 0 and 1 (`2/36` layers, `156,237,824` real weights per method) on 4 encyclopedic passages (`460` tokens, `456` next-token predictions from `eval-tokens-smollm3.json`, exact `SmolLM3-3B` ByteLevel BPE round-trip verified), plus a streamed first-and-last layer audit across layers 0 and 35 (`14` tensors, `256` rows per tensor, `11,927,552` real weights). Peak RSS `891.2 MB`, wall time `129.1 s`.
- **Algebraic audit and VRAM models** (`results-smoke.json`): exact `E₈` Conway-Sloane Voronoi verification (`240` roots, `D₄ ⊕ D₄` orthogonal embedding `0` defects, `2/3/4`-bit Voronoi round-trip `0` defects, analytical shaping gain `G(ℤ⁸) / G(E₈) = 1080 / 929 = 1.16254`, `+0.6541 dB` analytical and `+0.6566 dB` empirical) plus exact parameter-level VRAM budgets for `SmolLM3-3B`, `Qwen-2.5-7B`, and `Llama-3-8B`.

Not measured in this snapshot (explicit boundaries):

- **Full-depth 36-layer perplexity on `SmolLM3-3B`**: the real-weight forward pass in `results-smollm3-3b.json` is truncated at `--max-layers 2` to keep laptop runtime near 2 minutes. Passing layer-2 hidden states directly into the final layer-36 `RMSNorm` and tied `lm_head` produces uncalibrated logit magnitudes (`55.15 nats` cross-entropy even for exact `BF16`). Accordingly, the 2-layer run reports exact full-layer weight SQNR/MSE/cosine and truncated-depth logit fidelity (`KL vs BF16`, `Top-1`, `Top-5`), not full-depth language-modeling perplexity.
- **End-to-end `llama.cpp` GGUF comparison**: no `Qwen-2.5-7B` or `Llama-3-8B` GGUF files (`F16`, `Q4_K_M`, `Q3_K_M`, `Q2_K`, `IQ2_XXS`) or `wiki.test.raw` are bundled in the repository. Run `bench-vs-llamacpp.sh` against local checkpoints and GGUFs to measure full-depth `llama-perplexity` and `llama-bench -p 512 -n 128` side by side.
- **Linear-only GPU projections**: standalone Metal kernel timings measure matrix-vector and batched matrix-matrix linear layers on matching 7B/8B shapes and exclude attention KV-cache reads, softmax, RMSNorm, and RoPE.

## 1. Exact Model VRAM Footprints

Full-model weight footprints (`results-smoke.json`, `frontier_vram_models`) assuming all linear projections and embeddings quantized at the stated effective bits per weight (with norms in FP16/BF16):

| Model | Params (Total / Linear) | BF16 (GB) | Q4_K (4.50 bpw) | E8 4-bit / NF4 (4.25 bpw) | E8 3-bit (3.25 bpw) | Q2_K (2.625 bpw) | E8 2-bit (2.25 bpw) | IQ2_XXS (2.0625 bpw) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `SmolLM3-3B` | 3.08B / 2.81B | 6.15 | 1.73 | 1.63 | 1.25 | 1.01 | 0.87 | 0.79 |
| `Qwen-2.5-7B` | 7.62B / 6.53B | 15.23 | 4.28 | 4.05 | 3.09 | 2.50 | 2.14 | 1.96 |
| `Llama-3-8B` | 8.03B / 6.98B | 16.06 | 4.52 | 4.27 | 3.26 | 2.64 | 2.26 | 2.07 |

At `2.25 bpw`, `E₈` Voronoi and `K = 5` spherical-shell LUT (`2.2505 bpw` including the amortized 455 KB codebook) compress `Qwen-2.5-7B` to `2.14 GB` and `Llama-3-8B` to `2.26 GB`, saving `14.3%` weight memory relative to `Q2_K` (`2.625 bpw`) and `50.0%` relative to `Q4_K` (`4.50 bpw`).

## 2. Live Apple Silicon Metal 3 Linear-Layer Benchmarks

Measured on `Apple M5 Pro` (`metal-bench-7b.json`, `68 MB` SLC-flushing ring buffer pool, median of 7 batches, `0` parity failures, WHT64 GPU-vs-CPU error `0.00e+00`):

### Qwen-2.5-7B `gate_proj` (`18944 x 3584`)

| Kernel | Batch M | Eff. bpw | us / batch | us / tok | Eff. GB/s | GFLOP/s | Proj. Linear tok/s | Regime | Max Err vs CPU |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| `bf16_matvec` | 1 | 16.0000 | 612.26 | 612.26 | 221.78 | 221.8 | 16.99 | `bandwidth_bound_reference` | `9.54e-06` |
| `int4_q4km_matvec` | 1 | 4.5000 | 156.29 | 156.29 | 244.36 | 868.8 | 66.57 | `bandwidth_bound` | `7.75e-07` |
| `int2_q2k_matvec` | 1 | 2.6250 | 99.90 | 99.90 | 223.01 | 1359.3 | 104.16 | `bandwidth_bound` | `1.67e-06` |
| `e8_2bit_lut_matvec` | 1 | 2.2505 | 267.24 | 267.24 | 71.47 | 508.1 | 38.93 | `alu_bound` | `3.58e-07` |
| `e8_2bit_voronoi_wht_matvec` | 1 | 2.2500 | 551.95 | 551.95 | 34.60 | 246.0 | 18.85 | `alu_bound` | `3.28e-07` |
| `e8_3bit_voronoi_wht_matvec` | 1 | 3.2500 | 562.70 | 562.70 | 49.02 | 241.3 | 18.49 | `alu_bound` | `4.77e-07` |
| `e8_4bit_voronoi_wht_matvec` | 1 | 4.2500 | 562.93 | 562.93 | 64.07 | 241.2 | 18.48 | `alu_bound` | `5.51e-07` |
| `int2_q2k_gemm_m4` | 4 | 2.6250 | 278.79 | 69.70 | 79.91 | 1948.3 | 149.29 | `compute_bound_gemm` | `1.73e-06` |
| `e8_2bit_lut_gemm_m4` | 4 | 2.2505 | 379.96 | 94.99 | 50.27 | 1429.5 | 109.54 | `compute_bound_gemm` | `9.54e-07` |
| `e8_2bit_voronoi_wht_gemm_m4` | 4 | 2.2500 | 652.43 | 163.11 | 29.27 | 832.5 | 63.79 | `compute_bound_gemm` | `5.96e-07` |
| `int2_q2k_gemm_m16` | 16 | 2.6250 | 1377.04 | 86.07 | 16.18 | 1577.8 | 120.90 | `compute_bound_gemm` | `2.38e-06` |
| `e8_2bit_lut_gemm_m16` | 16 | 2.2505 | 1311.21 | 81.95 | 14.57 | 1657.0 | 126.97 | `compute_bound_gemm` | `9.54e-07` |
| `e8_2bit_voronoi_wht_gemm_m16` | 16 | 2.2500 | 1353.85 | 84.62 | 14.10 | 1604.8 | 122.97 | `compute_bound_gemm` | `5.96e-07` |

### Qwen-2.5-7B `q_proj` (`3584 x 3584`)

| Kernel | Batch M | Eff. bpw | us / batch | us / tok | Eff. GB/s | GFLOP/s | Proj. Linear tok/s | Regime | Max Err vs CPU |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| `bf16_matvec` | 1 | 16.0000 | 116.86 | 116.86 | 219.83 | 219.8 | 16.84 | `bandwidth_bound_reference` | `1.29e-05` |
| `int4_q4km_matvec` | 1 | 4.5000 | 34.33 | 34.33 | 210.45 | 748.3 | 57.34 | `bandwidth_bound` | `7.75e-07` |
| `int2_q2k_matvec` | 1 | 2.6250 | 21.67 | 21.67 | 194.53 | 1185.7 | 90.85 | `bandwidth_bound` | `1.30e-06` |
| `e8_2bit_lut_matvec` | 1 | 2.2505 | 56.14 | 56.14 | 64.37 | 457.6 | 35.07 | `alu_bound` | `3.58e-07` |
| `e8_2bit_voronoi_wht_matvec` | 1 | 2.2500 | 111.89 | 111.89 | 32.29 | 229.6 | 17.59 | `alu_bound` | `3.28e-07` |
| `e8_3bit_voronoi_wht_matvec` | 1 | 3.2500 | 113.80 | 113.80 | 45.86 | 225.8 | 17.30 | `alu_bound` | `4.77e-07` |
| `e8_4bit_voronoi_wht_matvec` | 1 | 4.2500 | 112.21 | 112.21 | 60.81 | 228.9 | 17.54 | `alu_bound` | `5.51e-07` |
| `int2_q2k_gemm_m4` | 4 | 2.6250 | 58.21 | 14.55 | 72.41 | 1765.4 | 135.27 | `compute_bound_gemm` | `1.43e-06` |
| `e8_2bit_lut_gemm_m4` | 4 | 2.2505 | 73.59 | 18.40 | 49.10 | 1396.4 | 107.00 | `compute_bound_gemm` | `5.36e-07` |
| `e8_2bit_voronoi_wht_gemm_m4` | 4 | 2.2500 | 129.22 | 32.30 | 27.96 | 795.3 | 60.94 | `compute_bound_gemm` | `4.77e-07` |
| `int2_q2k_gemm_m16` | 16 | 2.6250 | 227.46 | 14.22 | 18.53 | 1807.1 | 138.47 | `compute_bound_gemm` | `2.38e-06` |
| `e8_2bit_lut_gemm_m16` | 16 | 2.2505 | 263.78 | 16.49 | 13.70 | 1558.2 | 119.40 | `compute_bound_gemm` | `5.96e-07` |
| `e8_2bit_voronoi_wht_gemm_m16` | 16 | 2.2500 | 218.69 | 13.67 | 16.52 | 1879.5 | 144.02 | `compute_bound_gemm` | `8.34e-07` |

### Llama-3-8B `gate_proj` (`14336 x 4096`)

| Kernel | Batch M | Eff. bpw | us / batch | us / tok | Eff. GB/s | GFLOP/s | Proj. Linear tok/s | Regime | Max Err vs CPU |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| `bf16_matvec` | 1 | 16.0000 | 535.29 | 535.29 | 219.40 | 219.4 | 15.72 | `bandwidth_bound_reference` | `9.06e-06` |
| `int4_q4km_matvec` | 1 | 4.5000 | 160.63 | 160.63 | 205.64 | 731.1 | 52.38 | `bandwidth_bound` | `7.15e-07` |
| `int2_q2k_matvec` | 1 | 2.6250 | 98.33 | 98.33 | 195.94 | 1194.3 | 85.56 | `bandwidth_bound` | `1.91e-06` |
| `e8_2bit_lut_matvec` | 1 | 2.2505 | 243.84 | 243.84 | 67.74 | 481.6 | 34.50 | `alu_bound` | `3.58e-07` |
| `e8_2bit_voronoi_wht_matvec` | 1 | 2.2500 | 486.43 | 486.43 | 33.95 | 241.4 | 17.30 | `alu_bound` | `4.17e-07` |
| `e8_3bit_voronoi_wht_matvec` | 1 | 3.2500 | 494.36 | 494.36 | 48.25 | 237.6 | 17.02 | `alu_bound` | `5.36e-07` |
| `e8_4bit_voronoi_wht_matvec` | 1 | 4.2500 | 495.98 | 495.98 | 62.90 | 236.8 | 16.96 | `alu_bound` | `4.17e-07` |
| `int2_q2k_gemm_m4` | 4 | 2.6250 | 242.04 | 60.51 | 79.60 | 1940.8 | 139.04 | `compute_bound_gemm` | `3.58e-06` |
| `e8_2bit_lut_gemm_m4` | 4 | 2.2505 | 342.90 | 85.73 | 48.17 | 1370.0 | 98.14 | `compute_bound_gemm` | `5.96e-07` |
| `e8_2bit_voronoi_wht_gemm_m4` | 4 | 2.2500 | 561.26 | 140.32 | 29.42 | 837.0 | 59.96 | `compute_bound_gemm` | `4.77e-07` |
| `int2_q2k_gemm_m16` | 16 | 2.6250 | 1181.96 | 73.87 | 16.30 | 1589.8 | 113.89 | `compute_bound_gemm` | `3.58e-06` |
| `e8_2bit_lut_gemm_m16` | 16 | 2.2505 | 1199.79 | 74.99 | 13.77 | 1566.1 | 112.20 | `compute_bound_gemm` | `5.96e-07` |
| `e8_2bit_voronoi_wht_gemm_m16` | 16 | 2.2500 | 1204.83 | 75.30 | 13.71 | 1559.6 | 111.73 | `compute_bound_gemm` | `6.56e-07` |

### Llama-3-8B `q_proj` (`4096 x 4096`) and `kv_attn` (`1024 x 1024`)

| Shape | Kernel | Batch M | Eff. bpw | us / batch | us / tok | Eff. GB/s | GFLOP/s | Proj. Linear tok/s | Regime | Max Err vs CPU |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| `llama3_8b_q_proj` | `bf16_matvec` | 1 | 16.0000 | 153.61 | 153.61 | 218.44 | 218.4 | 15.65 | `bandwidth_bound_reference` | `1.62e-05` |
| `llama3_8b_q_proj` | `int4_q4km_matvec` | 1 | 4.5000 | 51.37 | 51.37 | 183.70 | 653.2 | 46.79 | `bandwidth_bound` | `7.15e-07` |
| `llama3_8b_q_proj` | `int2_q2k_matvec` | 1 | 2.6250 | 29.44 | 29.44 | 186.99 | 1139.7 | 81.65 | `bandwidth_bound` | `2.62e-06` |
| `llama3_8b_q_proj` | `e8_2bit_lut_matvec` | 1 | 2.2505 | 101.47 | 101.47 | 46.51 | 330.7 | 23.69 | `alu_bound` | `4.77e-07` |
| `llama3_8b_q_proj` | `e8_2bit_voronoi_wht_matvec` | 1 | 2.2500 | 197.70 | 197.70 | 23.87 | 169.7 | 12.16 | `alu_bound` | `3.58e-07` |
| `llama3_8b_q_proj` | `e8_3bit_voronoi_wht_matvec` | 1 | 3.2500 | 173.21 | 173.21 | 39.35 | 193.7 | 13.88 | `alu_bound` | `5.96e-07` |
| `llama3_8b_q_proj` | `e8_4bit_voronoi_wht_matvec` | 1 | 4.2500 | 267.34 | 267.34 | 33.34 | 125.5 | 8.99 | `alu_bound` | `2.38e-07` |
| `llama3_8b_q_proj` | `int2_q2k_gemm_m4` | 4 | 2.6250 | 84.17 | 21.04 | 65.41 | 1594.7 | 114.24 | `compute_bound_gemm` | `1.67e-06` |
| `llama3_8b_q_proj` | `e8_2bit_lut_gemm_m4` | 4 | 2.2505 | 151.10 | 37.78 | 31.23 | 888.2 | 63.63 | `compute_bound_gemm` | `5.96e-07` |
| `llama3_8b_q_proj` | `e8_2bit_voronoi_wht_gemm_m4` | 4 | 2.2500 | 204.31 | 51.08 | 23.10 | 656.9 | 47.06 | `compute_bound_gemm` | `4.77e-07` |
| `llama3_8b_q_proj` | `int2_q2k_gemm_m16` | 16 | 2.6250 | 351.94 | 22.00 | 15.64 | 1525.5 | 109.29 | `compute_bound_gemm` | `2.62e-06` |
| `llama3_8b_q_proj` | `e8_2bit_lut_gemm_m16` | 16 | 2.2505 | 525.68 | 32.86 | 8.98 | 1021.3 | 73.17 | `compute_bound_gemm` | `5.96e-07` |
| `llama3_8b_q_proj` | `e8_2bit_voronoi_wht_gemm_m16` | 16 | 2.2500 | 364.48 | 22.78 | 12.95 | 1473.0 | 105.52 | `compute_bound_gemm` | `8.34e-07` |
| `llama3_8b_kv_attn` | `bf16_matvec` | 1 | 16.0000 | 11.14 | 11.14 | 188.33 | 188.3 | 13.49 | `bandwidth_bound_reference` | `2.15e-06` |
| `llama3_8b_kv_attn` | `int4_q4km_matvec` | 1 | 4.5000 | 5.32 | 5.32 | 110.84 | 394.1 | 28.23 | `alu_bound` | `1.19e-07` |
| `llama3_8b_kv_attn` | `int2_q2k_matvec` | 1 | 2.6250 | 4.32 | 4.32 | 79.72 | 485.9 | 34.81 | `alu_bound` | `5.96e-07` |
| `llama3_8b_kv_attn` | `e8_2bit_lut_matvec` | 1 | 2.2505 | 10.06 | 10.06 | 29.33 | 208.5 | 14.94 | `alu_bound` | `2.46e-07` |
| `llama3_8b_kv_attn` | `e8_2bit_voronoi_wht_matvec` | 1 | 2.2500 | 15.36 | 15.36 | 19.20 | 136.5 | 9.78 | `alu_bound` | `2.38e-07` |
| `llama3_8b_kv_attn` | `e8_3bit_voronoi_wht_matvec` | 1 | 3.2500 | 16.69 | 16.69 | 25.53 | 125.7 | 9.00 | `alu_bound` | `2.09e-07` |
| `llama3_8b_kv_attn` | `e8_4bit_voronoi_wht_matvec` | 1 | 4.2500 | 16.49 | 16.49 | 33.77 | 127.1 | 9.11 | `alu_bound` | `1.79e-07` |

### Hardware Regime Takeaways

- **Single-token decode (`M = 1`)**: online zero-LUT Conway-Sloane Voronoi decoding (`e8_2bit_voronoi_wht_matvec`) is ALU-bound (`552.0 us` on `qwen25_7b_gate_proj`, `1.11x` faster than `bf16_matvec` at `612.3 us` and `5.53x` slower than `int2_q2k_matvec` at `99.9 us`). Switching to the 455 KB `K = 5` spherical-shell LUT (`e8_2bit_lut_matvec`) speeds up `M = 1` by `2.07x` (`267.2 us`, `2.29x` faster than `bf16_matvec`), though scattered `u16` LUT gathers remain `2.68x` slower than `int2_q2k_matvec` on `M = 1`.
- **Batched speculative decode and prefill (`M = 16`)**: amortizing E8 decode or LUT lookup across 16 tokens eliminates the `M = 1` ALU bottleneck. On `qwen25_7b_gate_proj` at `M = 16`, `e8_2bit_lut_gemm_m16` (`81.95 us/tok`, `1657.0 GFLOP/s`, `126.97 tok/s`) and zero-LUT `e8_2bit_voronoi_wht_gemm_m16` (`84.62 us/tok`, `1604.8 GFLOP/s`, `122.97 tok/s`) both outperform `int2_q2k_gemm_m16` (`86.07 us/tok`, `1577.8 GFLOP/s`, `120.90 tok/s`). On `qwen25_7b_q_proj` at `M = 16`, zero-LUT `e8_2bit_voronoi_wht_gemm_m16` reaches `1879.5 GFLOP/s` (`144.02 tok/s`) vs `int2_q2k_gemm_m16` (`138.47 tok/s`). On `llama3_8b_gate_proj` at `M = 16`, both E8 kernels match `int2_q2k_gemm_m16` within `1.9%` (`112.20` and `111.73 tok/s` vs `113.89 tok/s`).

## 3. Live Real-Weight `SmolLM3-3B` Quantization Results

Evaluated directly on `HuggingFaceTB/SmolLM3-3B` BF16 safetensors (`results-smollm3-3b.json`, `eval-tokens-smollm3.json`, `4` passages, `460` tokens, `456` next-token predictions).

### A. Full-Layer Real-Weight Distortion and Truncated-Depth Logit Fidelity (Layers 0 and 1, `156,237,824` weights per method)

| Method | Family | Eff. bpw | Weight GB (BF16 Emb) | Quantized Model GB | Weight SQNR (dB) | Weight Cosine | Weight Rel-L2 | Truncated-Depth KL vs BF16 | Top-1 vs BF16 | Top-5 vs BF16 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `bf16` | `bf16_reference` | 16.0000 | 6.150 | 6.150 | ref | 1.0000 | 0.0000 | 0.0000 | 1.0000 | 1.0000 |
| `iq2_xxs_proxy` | `2bit_scalar` | 2.0625 | 1.251 | 0.793 | 9.02 | 0.9353 | 0.3538 | 37.9961 | 0.6513 | 0.6776 |
| `e8_2bit_voronoi_wht` | `2bit_e8_voronoi` | 2.2500 | 1.317 | 0.865 | 9.99 | 0.9485 | 0.3167 | 10.9081 | 0.7741 | 0.8136 |
| `e8_2bit_lut_wht` | `2bit_e8_lut` | 2.2513 | 1.317 | 0.866 | 10.17 | 0.9507 | 0.3100 | 8.7654 | 0.7895 | 0.8333 |
| `q2_k` | `2bit_scalar` | 2.6250 | 1.448 | 1.009 | 9.58 | 0.9504 | 0.3319 | 0.5716 | 0.8618 | 0.9561 |
| `q2_k_wht` | `2bit_scalar_wht` | 2.6250 | 1.448 | 1.009 | 9.68 | 0.9515 | 0.3281 | 0.4067 | 0.8838 | 0.9693 |
| `e8_3bit_voronoi_wht` | `3bit_e8_voronoi` | 3.2500 | 1.668 | 1.249 | 15.79 | 0.9867 | 0.1624 | 0.6452 | 0.8816 | 0.9539 |
| `e8_4bit_voronoi_wht` | `4bit_e8_voronoi` | 4.2500 | 2.020 | 1.634 | 21.26 | 0.9963 | 0.0865 | 0.0923 | 0.9539 | 0.9934 |
| `q4_k` | `4bit_scalar` | 4.5000 | 2.108 | 1.730 | 20.68 | 0.9958 | 0.0924 | 0.0466 | 0.9561 | 1.0000 |

### B. Streamed First-and-Final Layer Audit (Layers 0 and 35, `14` tensors, `256` rows/tensor, `11,927,552` real weights)

WHT64 reduces mean excess weight kurtosis across the 14 real tensors from `1.518` to `0.715` (`peak RSS 102.8 MB`):

| Method | Eff. bpw | Weight SQNR (dB) | Weight Cosine | Weight Rel-L2 | Weight MSE |
| --- | ---: | ---: | ---: | ---: | ---: |
| `iq2_xxs_proxy` | 2.0625 | 8.86 | 0.9327 | 0.3607 | `5.63e-05` |
| `q2_k_proxy` | 2.6250 | 9.52 | 0.9498 | 0.3341 | `4.83e-05` |
| `q2_k_wht_proxy` | 2.6250 | 9.68 | 0.9515 | 0.3282 | `4.66e-05` |
| `e8_2bit_voronoi_wht` | 2.2500 | 9.99 | 0.9485 | 0.3166 | `4.34e-05` |
| `e8_2bit_lut_wht` | 2.2505 | 10.17 | 0.9507 | 0.3101 | `4.16e-05` |
| `e8_3bit_voronoi_wht` | 3.2500 | 15.79 | 0.9867 | 0.1624 | `1.14e-05` |
| `nf4_wht_clip_g64` | 4.2500 | 20.32 | 0.9953 | 0.0964 | `4.02e-06` |
| `nf4_g64` | 4.2500 | 20.50 | 0.9955 | 0.0944 | `3.86e-06` |
| `q4_k_proxy` | 4.5000 | 20.51 | 0.9956 | 0.0942 | `3.84e-06` |
| `e8_4bit_voronoi_wht` | 4.2500 | 21.26 | 0.9963 | 0.0865 | `3.24e-06` |

### Honest Quantization Takeaways

- **Weight-space distortion (`SQNR`)**: data-free RTN `E₈` beats every matched scalar baseline on real `SmolLM3-3B` weights. At 2 bits, `e8_2bit_lut_wht` (`10.17 dB`) beats `q2_k` (`9.58 dB`) by `+0.59 dB` at `14.3%` fewer bits and beats `iq2_xxs_proxy` (`9.02 dB`) by `+1.15 dB`. At 4 bits, `e8_4bit_voronoi_wht` (`21.26 dB`, `4.25 bpw`) beats `nf4_g64` (`20.50 dB`, `4.25 bpw`) by `+0.76 dB` and `q4_k` (`20.68 dB`, `4.50 bpw`) by `+0.58 dB`.
- **Logit fidelity in data-free RTN vs asymmetric sub-blocks**: in the 2-layer truncated forward pass, `e8_2bit_lut_wht` cuts logit KL by `4.33x` relative to `iq2_xxs_proxy` (`8.77` vs `38.00`) and raises Top-1 agreement from `65.1%` to `78.9%`. However, `q2_k` (`2.625 bpw`, `+0.375 bpw` higher bitrate) achieves lower truncated-depth KL (`0.57` vs `8.77`) despite lower weight SQNR (`9.58 dB` vs `10.17 dB`) because `Q2_K` stores per-16-weight asymmetric scale+min offsets that preserve DC row bias and local activation-coupled outlier channels in data-free RTN. Closing that 2-bit activation-KL gap at `2.25 bpw` requires calibration-aware Hessian weighting (GPTQ/LDLQ) or per-group asymmetric offset calibration rather than pure data-free RTN. At 4 bits, `e8_4bit_voronoi_wht` (`4.25 bpw`) already matches `q4_k` (`4.50 bpw`) on Top-1 (`95.4%` vs `95.6%`) and Top-5 (`99.3%` vs `100.0%`) while saving `5.6%` memory.

## 4. Reproducing Full Head-to-Head vs `llama.cpp`

To run full-depth `Qwen-2.5-7B` or `Llama-3-8B` WikiText-2 perplexity and `llama-bench -p 512 -n 128` comparisons once HuggingFace BF16 safetensors, GGUF quants (`F16`, `Q4_K_M`, `Q3_K_M`, `Q2_K`, `IQ2_XXS`), and `wiki.test.raw` are present locally:

```sh
sh bench-vs-llamacpp.sh \
  --model-dir /path/to/hf-checkpoint \
  --gguf-dir /path/to/ggufs \
  --wikitext /path/to/wiki.test.raw \
  --out-dir ./bench-out
```
