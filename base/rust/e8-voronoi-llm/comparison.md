# E8 Voronoi and Spherical-Shell LUT vs `llama.cpp` and Scalar Baselines

Full-depth `Qwen/Qwen2.5-7B` (`28/28` layers, `6.53B` linear weights, WikiText-2 `wiki.test.raw`) head-to-head perplexity and throughput benchmarks against `llama.cpp` (`F16`, `Q4_K_M`, `Q3_K_M`, `Q2_K`, `IQ2_XXS` with `imatrix`), live Apple Silicon Metal 3 compute benchmarks (`Apple M5 Pro`), and `SmolLM3-3B` real-weight quantization measurements for `e8-voronoi-llm`.

## Measurement Scope and Explicit Boundaries

Measured live and committed as deterministic JSON artifacts in this crate:

- **Full-depth `Qwen/Qwen2.5-7B` WikiText-2 benchmark (`results-qwen25-7b.json`, `comparison-qwen25-7b.json`)**: evaluates all `28/28` transformer layers (`6,525,288,448` real linear weights across all 7 projections per layer, `7,615,616,512` total parameters, `Qwen2ForCausalLM` with QKV biases, GQA `28/4`, NeoX RoPE `theta = 1e6`, untied `lm_head`, `config.json` SHA-256 `267ce685...`, `model.safetensors.index.json` SHA-256 `624bf7c4...`) on the first `8` chunks (`4,096` tokens, `ctx = 512`) of `wikitext-2-raw-v1` (`wiki.test.raw`) tokenized with `llama-tokenize` from `Qwen2.5-7B`. Both `e8-voronoi-llm` (`--eval-start-offset 256`) and `llama-perplexity` (`-c 512 --chunks 8`) score the exact same `2,048` second-half next-token predictions (`BF16` PPL `5.5977` vs `llama.cpp F16` PPL `5.5750 +/- 0.2922`, a `0.0227` / `0.4%` FP16-vs-BF16 baseline gap). Executed on `Apple M5 Pro` (`64 GB` unified memory, evaluator wall time `832.8 s`, total binary wall time `834.1 s`, post-layer-drop sampled RSS `5,548.4 MiB`, OS high-water `ru_maxrss` `7,090.9 MiB` / `7.44 GB` decimal while live `f32` layer and `f64` WHT cache buffers are resident).
- **Live `llama.cpp` GGUF reference (`comparison-qwen25-7b.json`)**: `llama-perplexity -c 512 --chunks 8` and `llama-bench -p 512 -n 128` on `Apple M5 Pro` (Metal + Accelerate, commit `b7eeced`) across `Qwen2.5-7B` `F16` (`Qwen2.5-7B.f16.gguf`), `Q4_K_M`, `Q3_K_M`, and `Q2_K` (each quantized locally from `Qwen2.5-7B.f16.gguf` via `llama-quantize`), plus `IQ2_XXS` with importance matrix (`Qwen2.5-7B.i1-IQ2_XXS.gguf`). Data-free `IQ2_XXS` is omitted because `llama-quantize` refuses to quantize `IQ2_XXS` without an importance matrix.
- **Apple Silicon Metal 3 compute benchmarks (`metal-bench-7b.json`)**: live GPU execution on `Apple M5 Pro` (`68 MB` SLC-flushing ring buffer pool, median of 7 timed batches, `0` parity failures, WHT64 GPU-vs-CPU max abs error `0.00e+00`, every kernel GPU-vs-CPU max abs error `<= 1.62e-05`) across all 5 `Qwen-2.5-7B` and `Llama-3-8B` projection shapes for `M = 1`, `M = 4`, and `M = 16`.
- **Real-weight `SmolLM3-3B` evaluation (`results-smollm3-3b.json`)**: live BF16 safetensors evaluation of `HuggingFaceTB/SmolLM3-3B` (`2/36` full layers = `156,237,824` weights plus streamed layers `0` and `35`).
- **Algebraic audit and VRAM models (`results-smoke.json`)**: exact `E₈` Conway-Sloane Voronoi verification (`240` roots, `D₄ ⊕ D₄` orthogonal embedding `0` defects, analytical shaping gain `G(ℤ⁸) / G(E₈) = 1080 / 929 = 1.16254`, `+0.6541 dB` analytical and `+0.6566 dB` empirical).

Important scope boundaries to keep front and center:

- **Uniform data-free RTN vs mixed-precision `llama.cpp` recipes**: `e8-voronoi-llm` quantizes every linear projection uniformly with pure data-free Round-To-Nearest (`RTN`, zero calibration data, zero `imatrix`, zero GPTQ/Hessian weighting) while keeping `token_embd` and untied `lm_head` (`1.09B` parameters on `Qwen2.5-7B`'s `152,064`-token vocabulary = `2.18 GB` in `BF16`) unquantized during the forward pass. Real `llama.cpp` GGUFs apply mixed-precision recipes that upcast sensitive tensors (`attn_v`, `ffn_down`, `token_embd`, `output`) to higher bitwidths, raising true file bitrate above the nominal tag (`Q2_K` is `3.162 bpw` / `3.010 GB`, `Q3_K_M` is `3.994 bpw` / `3.802 GB`, `Q4_K_M` is `4.913 bpw` / `4.677 GB`, and `IQ2_XXS_IMATRIX` is `2.382 bpw` / `2.267 GB`). Both uniform-linear and full-file footprints are reported explicitly below.
- **8-chunk vs full-corpus WikiText-2**: both engines evaluate the exact same first `8` chunks (`4,096` tokens, `2,048` scored predictions, `ctx = 512`) so direct PPL deltas are strictly apples-to-apples, with `llama-perplexity` chunk standard error (`+/- 0.29` to `+/- 0.64`) reported verbatim.
- **Standalone Metal linear kernels vs end-to-end `llama-bench`**: `metal-bench-7b.json` measures standalone linear projection kernels (`M = 1`, `M = 4`, `M = 16`) without attention KV-cache, softmax, RMSNorm, or RoPE, whereas `llama-bench` measures end-to-end transformer prefill (`pp512`) and decode (`tg128`).

## 1. Full-Depth `Qwen/Qwen2.5-7B` WikiText-2 Head-to-Head (`28/28` Layers)

Evaluated on `wikitext-2-raw-v1` (`wiki.test.raw`, `ctx = 512`, `8` chunks, `4,096` tokens, `2,048` scored second-half predictions, `Apple M5 Pro`).

### A. Uniform All-Linear Data-Free RTN (`e8-voronoi-llm`, Zero Calibration)

Every method below applies uniform data-free quantization to all `6.53B` linear weights across all `28` layers (`token_embd` and untied `lm_head` stay in `BF16`, `2.18 GB` total). Table 1A reports both the evaluated `Linear + BF16 Emb/Head` resident footprint (and its full-model resident bitrate) and an unmeasured `Projected Fully Quant. GB` figure assuming embeddings and `lm_head` are quantized at `min(bpw, 4.5)`.

Methodological note on internal Table 1A scalar baselines: `q2_k`, `q2_k_wht`, `q4_k` (internal `q4_k_proxy`, per-64 asymmetric), and `iq2_xxs_proxy` (per-256 single-scale 4-level scalar Lloyd-Max) in Table 1A are pure unclipped min/max or scalar RTN proxies without `llama.cpp`'s iterative MSE `make_qkx2_quants` search or `IQ2_XXS` 8D vector codebook, and Table 1A does not include a `q4_k_wht` variant. All `e8_*_wht` methods use WHT64 + 2-to-3-point MSE scale grid search + L2-optimal FP16 scale refit (still 100% data-free with zero calibration samples). For full iterative MSE + mixed-precision `llama.cpp` codecs, see Table 1B immediately below.

| Method | Family | Linear bpw | Resident Full bpw | Linear + BF16 Emb/Head GB | Projected Fully Quant. GB | Weight SQNR (dB) | Weight Cosine | WikiText-2 PPL | Delta PPL vs BF16 | KL vs BF16 | Top-1 vs BF16 | Top-5 vs BF16 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `bf16` | `bf16_reference` | 16.0000 | 16.0000 | 15.231 | 15.231 | ref | 1.0000 | **5.5977** | +0.0000 | 0.0000 | 1.0000 | 1.0000 |
| `iq2_xxs_proxy` | `2bit_scalar` | 2.0625 | 4.0579 | 3.863 | 1.964 | 8.97 | 0.9345 | 852271.7 | +852266.1 | 12.0412 | 0.0015 | 0.0044 |
| `e8_2bit_voronoi_wht` | `2bit_e8_voronoi` | 2.2500 | 4.2186 | 4.016 | 2.142 | 10.01 | 0.9488 | 15.0699 | +9.4722 | 0.9874 | 0.5884 | 0.8677 |
| **`e8_2bit_lut_wht`** | **`2bit_e8_lut`** | **2.2506** | **4.2191** | **4.016** | **2.143** | **10.31** | **0.9523** | **12.6547** | **+7.0570** | **0.8693** | **0.6284** | **0.8911** |
| `q2_k` | `2bit_scalar` | 2.6250 | 4.5399 | 4.322 | 2.499 | 9.56 | 0.9502 | 14.1094 | +8.5117 | 0.9775 | 0.5806 | 0.8467 |
| `q2_k_wht` | `2bit_scalar_wht` | 2.6250 | 4.5399 | 4.322 | 2.499 | 9.68 | 0.9516 | 13.6210 | +8.0233 | 0.9460 | 0.5820 | 0.8540 |
| **`e8_3bit_voronoi_wht`** | **`3bit_e8_voronoi`** | **3.2500** | **5.0754** | **4.832** | **3.094** | **15.81** | **0.9868** | **7.0394** | **+1.4417** | **0.2581** | **0.7837** | **0.9692** |
| **`e8_4bit_voronoi_wht`** | **`4bit_e8_voronoi`** | **4.2500** | **5.9322** | **5.647** | **4.046** | **21.27** | **0.9963** | **6.0019** | **+0.4042** | **0.0851** | **0.8726** | **0.9932** |
| `q4_k` | `4bit_scalar` | 4.5000 | 6.1465 | 5.851 | 4.284 | 20.66 | 0.9957 | 6.2046 | +0.6069 | 0.1042 | 0.8628 | 0.9912 |

### B. `llama.cpp` Mixed-Precision GGUF Reference (`Apple M5 Pro` Metal)

Measured on the exact same `Qwen2.5-7B` checkpoint and `8` WikiText-2 chunks (`2,048` scored predictions, `llama.cpp` `b7eeced`):

| GGUF Quant | Calibration | GGUF Size (GB) | True File bpw | WikiText-2 PPL (+/- SE) | Delta PPL vs F16 | Prefill `pp512` (tok/s) | Decode `tg128` (tok/s) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `F16` | none | 15.232 | 16.001 | **5.5750 +/- 0.2922** | +0.0000 | 1061.67 | 19.59 |
| `Q4_K_M` | data-free (mixed) | 4.677 | 4.913 | 5.8159 +/- 0.3056 | +0.2409 | 1073.83 | 55.63 |
| `Q3_K_M` | data-free (mixed) | 3.802 | 3.994 | 6.5211 +/- 0.3490 | +0.9461 | 1013.71 | 52.95 |
| `Q2_K` | data-free (mixed) | 3.010 | 3.162 | 9.0276 +/- 0.4994 | +3.4526 | 1114.57 | 66.77 |
| `IQ2_XXS` | **imatrix required** | 2.267 | 2.382 | 10.8711 +/- 0.6448 | +5.2961 | 1189.55 | 65.82 |

### C. Key Findings on Full-Depth `Qwen/Qwen2.5-7B`

1. **Exact baseline parity**: `e8-voronoi-llm BF16` (`5.5977` PPL) matches `llama.cpp F16` (`5.5750 +/- 0.2922` PPL) within `0.0227` (`0.4%`), verifying end-to-end forward-pass, QKV-bias, RoPE, tokenization, and scoring-window parity across all 28 layers.
2. **Data-free uniform quantization (`E₈` vs internal RTN scalar proxies in Table 1A)**:
   - At 2 bits, `e8_2bit_lut_wht` (`2.2506 bpw` linear, `K = 5` spherical-shell LUT + WHT64 + 3-point scale search) achieves **`12.6547` PPL** (`10.31 dB` SQNR, `62.84%` Top-1), beating uniform unclipped-RTN `q2_k` (`2.625 bpw` linear, `14.1094` PPL, `58.06%` Top-1) by `-1.45` PPL and `q2_k_wht` (`13.6210` PPL) by `-0.97` PPL while using `14.3%` fewer linear bits. Scalar 2-bit `iq2_xxs_proxy` (`2.0625 bpw` linear) completely collapses (`852,271` PPL) at full 28-layer depth.
   - At 4 bits, `e8_4bit_voronoi_wht` (`4.2500 bpw` linear) achieves **`6.0019` PPL** (`21.27 dB` SQNR, `87.26%` Top-1), cutting perplexity degradation vs `BF16` by `33.4%` relative to the internal per-64 unclipped-RTN `q4_k` proxy (`4.5000 bpw` linear, no WHT, `6.2046` PPL) while saving `5.6%` linear memory.
3. **Comparison against mixed-precision and calibrated `llama.cpp` GGUFs (Table 1B)**:
   - Direct file-size comparisons must account for `Qwen2.5-7B`'s `1.09B` untied `token_embd` + `lm_head` parameters: in `e8-voronoi-llm` those tensors stay in `BF16` (`2.18 GB`), making evaluated resident footprints larger (`4.016 GB` / `4.219 bpw` at 2-bit E8, `4.832 GB` / `5.075 bpw` at 3-bit E8, `5.647 GB` / `5.932 bpw` at 4-bit E8) than full-file `llama.cpp` GGUFs where embeddings and `lm_head` are quantized.
   - `llama.cpp` `Q2_K` occupies `3.010 GB` (`3.162 bpw` full file, with `attn_v`, `ffn_down`, `token_embd`, and `output` upcast above 2 bits) and reaches `PPL = 9.0276`. Uniform data-free `e8_3bit_voronoi_wht` (`3.250 bpw` linear, `4.832 GB` / `5.075 bpw` evaluated with `BF16` emb/head, projected `3.546 GB` / `3.725 bpw` if emb/head used `Q6_K` at `6.5625 bpw`, or `3.094 GB` if uniformly 3.25-bit) reaches **`7.0394` PPL** (`-1.99` PPL better than `llama.cpp Q2_K`, cutting ΔPPL from `+3.45` to `+1.44`).
   - Uniform data-free `e8_4bit_voronoi_wht` (`4.250 bpw` linear, `5.647 GB` / `5.932 bpw` evaluated with `BF16` emb/head, projected `4.361 GB` / `4.581 bpw` with `Q6_K` emb/head) reaches **`6.0019` PPL**, beating `llama.cpp Q3_K_M` (`3.802 GB` / `3.994 bpw` full file, `PPL = 6.5211`) and trailing `llama.cpp Q4_K_M` (`4.677 GB` / `4.913 bpw` full file, `PPL = 5.8159`) by `+0.186` PPL.
   - In the ~2.25 to 2.38 bpw range, `llama.cpp` refuses to build `IQ2_XXS` without an importance matrix (`imatrix`). With `imatrix` calibration and mixed-precision linear upcasting (`attn_v`/`ffn_down`), `IQ2_XXS_IMATRIX` reaches **`10.8711` PPL** at **`2.267 GB` (`2.382 bpw` full file)** *even while quantizing embeddings and output*, ahead of pure zero-calibration `e8_2bit_lut_wht` (`2.2506 bpw` linear, `4.016 GB` / `4.219 bpw` evaluated with `BF16` emb/head, **`12.6547` PPL**) by `1.78` PPL. Closing that remaining 2-bit gap and shrinking total file footprint requires adding `imatrix`/Hessian weighting (GPTQ/LDLQ), mixed-precision `attn_v`/`ffn_down` upcasting, and quantized `token_embd`/`lm_head` to `E₈`.

## 2. Exact Model VRAM Footprints

Full-model weight footprints (`results-smoke.json`, `frontier_vram_models`) assuming all linear projections and embeddings quantized at the stated effective bits per weight (with norms in FP16/BF16):

| Model | Params (Total / Linear) | BF16 (GB) | Q4_K (4.50 bpw) | E8 4-bit / NF4 (4.25 bpw) | E8 3-bit (3.25 bpw) | Q2_K (2.625 bpw) | E8 2-bit (2.25 bpw) | IQ2_XXS (2.0625 bpw) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `SmolLM3-3B` | 3.08B / 2.81B | 6.15 | 1.73 | 1.63 | 1.25 | 1.01 | 0.87 | 0.79 |
| `Qwen-2.5-7B` | 7.62B / 6.53B | 15.23 | 4.28 | 4.05 | 3.09 | 2.50 | 2.14 | 1.96 |
| `Llama-3-8B` | 8.03B / 6.98B | 16.06 | 4.52 | 4.27 | 3.26 | 2.64 | 2.26 | 2.07 |

## 3. Live Apple Silicon Metal 3 Linear-Layer Benchmarks

Measured on `Apple M5 Pro` (`metal-bench-7b.json`, `68 MB` SLC-flushing ring buffer pool, median of 7 batches, `0` parity failures, WHT64 GPU-vs-CPU error `0.00e+00`, standalone linear layers without KV-cache attention):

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
- **Batched speculative decode and prefill (`M = 16`)**: amortizing `E₈` decode or LUT lookup across 16 tokens eliminates the `M = 1` ALU bottleneck. On `qwen25_7b_gate_proj` at `M = 16`, `e8_2bit_lut_gemm_m16` (`81.95 us/tok`, `1657.0 GFLOP/s`, `126.97 tok/s`) and zero-LUT `e8_2bit_voronoi_wht_gemm_m16` (`84.62 us/tok`, `1604.8 GFLOP/s`, `122.97 tok/s`) both outperform `int2_q2k_gemm_m16` (`86.07 us/tok`, `1577.8 GFLOP/s`, `120.90 tok/s`). On `qwen25_7b_q_proj` at `M = 16`, zero-LUT `e8_2bit_voronoi_wht_gemm_m16` reaches `1879.5 GFLOP/s` (`144.02 tok/s`) vs `int2_q2k_gemm_m16` (`138.47 tok/s`). On `llama3_8b_gate_proj` at `M = 16`, both `E₈` kernels match `int2_q2k_gemm_m16` within `1.9%` (`112.20` and `111.73 tok/s` vs `113.89 tok/s`).

## 4. Secondary Real-Weight Checkpoint (`SmolLM3-3B`, Truncated 2-Layer Audit)

Evaluated on `HuggingFaceTB/SmolLM3-3B` BF16 safetensors (`results-smollm3-3b.json`, `eval-tokens-smollm3.json`, `4` passages, `460` tokens, `456` next-token predictions, layers 0 and 1 = `156,237,824` weights per method, plus streamed layers 0 and 35 = `11,927,552` weights where WHT64 lowers mean excess kurtosis from `1.518` to `0.715`):

| Method | Family | Eff. bpw | Weight SQNR (dB) | Weight Cosine | Weight Rel-L2 | Truncated-Depth KL vs BF16 | Top-1 vs BF16 | Top-5 vs BF16 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `bf16` | `bf16_reference` | 16.0000 | ref | 1.0000 | 0.0000 | 0.0000 | 1.0000 | 1.0000 |
| `iq2_xxs_proxy` | `2bit_scalar` | 2.0625 | 9.02 | 0.9353 | 0.3538 | 37.9961 | 0.6513 | 0.6776 |
| `e8_2bit_voronoi_wht` | `2bit_e8_voronoi` | 2.2500 | 9.99 | 0.9485 | 0.3167 | 10.9081 | 0.7741 | 0.8136 |
| `e8_2bit_lut_wht` | `2bit_e8_lut` | 2.2513 | 10.17 | 0.9507 | 0.3100 | 8.7654 | 0.7895 | 0.8333 |
| `q2_k` | `2bit_scalar` | 2.6250 | 9.58 | 0.9504 | 0.3319 | 0.5716 | 0.8618 | 0.9561 |
| `q2_k_wht` | `2bit_scalar_wht` | 2.6250 | 9.68 | 0.9515 | 0.3281 | 0.4067 | 0.8838 | 0.9693 |
| `e8_3bit_voronoi_wht` | `3bit_e8_voronoi` | 3.2500 | 15.79 | 0.9867 | 0.1624 | 0.6452 | 0.8816 | 0.9539 |
| `e8_4bit_voronoi_wht` | `4bit_e8_voronoi` | 4.2500 | 21.26 | 0.9963 | 0.0865 | 0.0923 | 0.9539 | 0.9934 |
| `q4_k` | `4bit_scalar` | 4.5000 | 20.68 | 0.9958 | 0.0924 | 0.0466 | 0.9561 | 1.0000 |

## 5. Reproducing Head-to-Head vs `llama.cpp`

```sh
sh bench-vs-llamacpp.sh \
  --model-dir /path/to/Qwen2.5-7B \
  --gguf-dir /path/to/Qwen2.5-7B-ggufs \
  --wikitext /path/to/wiki.test.raw \
  --ctx-size 512 \
  --chunks 8 \
  --out-dir ./bench-out
```
