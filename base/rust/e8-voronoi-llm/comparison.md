# E8 Voronoi and Spherical-Shell LUT vs `llama.cpp` and Scalar Baselines

Full-depth `Qwen/Qwen2.5-7B` (`28/28` layers, `6.53B` linear weights, `7.62B` total parameters, WikiText-2 `wiki.test.raw`) head-to-head perplexity and throughput benchmarks comparing calibrated full-model and data-free `e8-voronoi-llm` against `llama.cpp` (`F16`, `Q4_K_M`, `Q3_K_M`, `Q2_K`, `IQ2_XXS`, including exact same-corpus `wiki.train.raw` `llama-imatrix` controls `IQ2_XXS_WIKITRAIN16` and `Q2_K_WIKITRAIN16`), live Apple Silicon Metal 3 compute benchmarks (`Apple M5 Pro`), and `SmolLM3-3B` real-weight quantization measurements.

## Measurement Scope and Explicit Boundaries

Measured live and committed as deterministic JSON artifacts in this crate:

- **Full-depth `Qwen/Qwen2.5-7B` calibrated and data-free WikiText-2 benchmarks (`comparison-qwen25-7b.json`, `results-qwen25-7b-imatrix.json`, `results-qwen25-7b.json`)**: evaluates all `28/28` transformer layers (`6,525,288,448` real linear weights across all 7 projections per layer, `7,615,616,512` total parameters, `Qwen2ForCausalLM` with QKV biases, GQA `28/4`, NeoX RoPE `theta = 1e6`, untied `lm_head`, `config.json` SHA-256 `267ce685...`, `model.safetensors.index.json` SHA-256 `624bf7c4...`) on the first `8` chunks (`4,096` tokens, `ctx = 512`) of `wikitext-2-raw-v1` (`wiki.test.raw`) tokenized with `llama-tokenize` from `Qwen2.5-7B`. Both `e8-voronoi-llm` (`--eval-start-offset 256`) and `llama-perplexity` (`-c 512 --chunks 8`) score the exact same `2,048` second-half next-token predictions (`BF16` PPL `5.5977` vs `llama.cpp F16` PPL `5.5750 +/- 0.2922`, a `0.0227` / `0.4%` FP16-vs-BF16 baseline gap).
  - **Calibrated `imatrix` run (`results-qwen25-7b-imatrix.json`)**: calibrated on the first `16 × 512 = 8,192` tokens of `wikitext-2-raw-v1` (`wiki.train.raw`, strictly disjoint from `wiki.test.raw`), executed on `Apple M5 Pro` (`64 GB` unified memory, evaluator wall time `842.48 s`, total binary wall time `844.87 s`, post-layer-drop sampled RSS `4,630.06 MiB`, OS high-water `ru_maxrss` `5,077.4 MiB` / `5.32 GB` decimal).
  - **Data-free RTN run (`results-qwen25-7b.json`)**: zero calibration data, executed on `Apple M5 Pro` (evaluator wall time `832.8 s`, total binary wall time `834.13 s`, post-layer-drop sampled RSS `5,548.39 MiB`, OS high-water `ru_maxrss` `7,090.9 MiB` / `7.44 GB` decimal while live `f32` layer and `f64` WHT cache buffers are resident).
- **Live `llama.cpp` GGUF reference (`comparison-qwen25-7b.json`)**: `llama-perplexity -c 512 --chunks 8` and `llama-bench -p 512 -n 128` on `Apple M5 Pro` (Metal + Accelerate, commit `b7eeced`) across `Qwen2.5-7B` `F16` (`Qwen2.5-7B.f16.gguf`), data-free `Q4_K_M`, `Q3_K_M`, and `Q2_K`, general multi-domain imatrix `IQ2_XXS_IMATRIX` (`Qwen2.5-7B.i1-IQ2_XXS.gguf`), plus exact same-corpus `wiki.train.raw` (`8,192` tokens) `llama-imatrix` controls `IQ2_XXS_WIKITRAIN16` and `Q2_K_WIKITRAIN16` quantized locally via `llama-imatrix` + `llama-quantize`. Data-free `IQ2_XXS` is omitted because `llama-quantize` refuses to quantize `IQ2_XXS` without an importance matrix.
- **Apple Silicon Metal 3 compute benchmarks (`metal-bench-7b.json`)**: live GPU execution on `Apple M5 Pro` (`68 MiB` SLC-flushing ring buffer pool, median of 7 timed batches, `0` parity failures, WHT64 GPU-vs-CPU max abs error `0.00e+00`, every kernel GPU-vs-CPU max abs error `<= 1.62e-05`) across all 5 `Qwen-2.5-7B` and `Llama-3-8B` projection shapes for `M = 1`, `M = 4`, and `M = 16`.
- **Real-weight `SmolLM3-3B` evaluation (`results-smollm3-3b.json`)**: live BF16 safetensors evaluation of `HuggingFaceTB/SmolLM3-3B` (`2/36` full layers = `156,237,824` weights plus streamed layers `0` and `35`).
- **Algebraic audit and VRAM models (`results-smoke.json`)**: exact `E₈` Conway-Sloane Voronoi verification (`240` roots, `D₄ ⊕ D₄` orthogonal embedding `0` defects, analytical shaping gain `G(ℤ⁸) / G(E₈) = 1080 / 929 = 1.16254`, `+0.6541 dB` analytical and `+0.6566 dB` empirical).

Important scope boundaries to keep front and center:

- **Exact payload-to-payload byte accounting and runtime deployment subtleties**: for `e8-voronoi-llm`, `Weight Payload (GB)` (`resident_weight_memory_gb`) sums all quantized linear weights, live quantized (or `BF16`) `token_embd` and `lm_head`, `BF16` RMSNorm weights and QKV biases, the shared unpadded `455 KB` (`56,881 × 8 B`) `K = 5` spherical-shell LUT once whenever any tensor uses `e8_2bit_lut_wht`, and explicit FP16 diagonal-Hessian `s_j` vectors (`1.27 MB` total across `o_proj`, `down_proj`, and quantized `lm_head`, while `attn_in` and `mlp_in` scales fold into `input_layernorm` and `post_attention_layernorm` at zero extra bytes). For `llama.cpp`, `Weight Payload (GB)` reports `llama-bench` `model_size` weight bytes so both sides compare pure weight payloads apples-to-apples, while exact on-disk GGUF container sizes (`gguf_file_bytes`, adding `5.95 MB` of tokenizer and metadata header, e.g. `2.273 GB` on disk vs `2.267 GB` weight payload for `IQ2_XXS_WIKITRAIN16` and `3.016 GB` on disk vs `3.010 GB` weight payload for `Q2_K_WIKITRAIN16`) are recorded separately in `comparison-qwen25-7b.json`. Three runtime deployment details also matter: (a) the Rust evaluator (`src/model.rs`) applies column unscaling `w_q / s_j` in `f64` rounded to `f32` rather than folding `1 / s_j` into `BF16` `input_layernorm` and `post_attention_layernorm` (folding is exact when RMSNorm weights stay `FP16`/`FP32` as in `llama.cpp`, and introduces minor `BF16` rounding if norms stay `BF16`), (b) the branchless GPU/CPU runtime LUT table pads the `56,881`-entry (`455 KB`) codebook to `65,536 × 8 B = 512 KiB` (`+69 KB` decimal) so every `u16` index is unconditionally in bounds, and (c) `metal-bench-7b.json` times `WHT64 + E₈` without `x / s_j` activation scaling, which fuses into the existing `WHT64` sign-vector load with zero extra memory pass.
- **8-chunk vs full-corpus WikiText-2 and same-domain calibration**: both engines evaluate the exact same first `8` chunks (`4,096` tokens, `2,048` scored predictions, `ctx = 512`) so direct PPL deltas are strictly apples-to-apples, with `llama-perplexity` chunk standard error (`+/- 0.29` to `+/- 0.64`) reported verbatim. Both calibrated `E₈` (`e8_*_imatrix*`) and `llama.cpp` `*_WIKITRAIN16` controls calibrate on the exact same `8,192` tokens of `wiki.train.raw` (strictly disjoint from `wiki.test.raw`) and evaluate on `wiki.test.raw`, and general multi-domain `IQ2_XXS_IMATRIX` (`10.8711` PPL) is reported beside `IQ2_XXS_WIKITRAIN16` (`10.4573` PPL) so the same-domain calibration shift (`-0.41` PPL on `IQ2_XXS`) stays transparent. General multi-domain calibration and out-of-domain or downstream task evaluation for calibrated `E₈` remain open.
- **Full-model calibrated recipes (Table 1A) vs uniform data-free RTN (Table 1B)**: Table 1A compares live full-model quantized `E₈` recipes (with quantized `token_embd` and `lm_head` executed in the forward pass) directly beside `llama.cpp` GGUFs. Table 1B isolates pure data-free uniform-linear RTN where `Qwen2.5-7B`'s `1.09B` untied `token_embd` + `lm_head` parameters (`2.18 GB` in `BF16`) stay unquantized, reporting both evaluated resident footprint and projected fully quantized size.
- **Standalone Metal linear kernels vs end-to-end `llama-bench`**: `metal-bench-7b.json` measures standalone linear projection kernels (`M = 1`, `M = 4`, `M = 16`, reported as `proj. linear tok/s`) without attention KV-cache, softmax, RMSNorm, or RoPE, whereas `llama-bench` measures end-to-end transformer prefill (`pp512`) and decode (`tg128`). On standalone Metal 3 kernels, both `E₈` codecs remain ALU-bound at `M = 1` and still trail `int2_q2k_gemm_m4` at `M = 4` across all 4 tested shapes (`20.9%` to `44.3%` slower for LUT, `55.0%` to `58.8%` slower for zero-LUT Voronoi). At `M = 16`, zero-LUT `e8_2bit_voronoi_wht_gemm_m16` beats `int2_q2k_gemm_m16` on both Qwen-2.5-7B shapes (`+1.7%` `gate_proj`, `+4.0%` `q_proj`) and stays within `1.9%` to `3.4%` on Llama-3-8B, whereas `e8_2bit_lut_gemm_m16` beats `Q2_K` on `qwen25_7b_gate_proj` (`+5.0%`) and stays within `1.5%` on `llama3_8b_gate_proj` while trailing on square `q_proj` (`-13.8%` on Qwen, `-33.0%` on Llama-3) due to shared-LUT contention (Section 3). End-to-end `E₈` Metal generation is not yet wired into a full autoregressive runtime and is left blank (`-`) in Table 1A.

## 1. Full-Depth `Qwen/Qwen2.5-7B` WikiText-2 Head-to-Head (`28/28` Layers)

Evaluated on `wikitext-2-raw-v1` (`wiki.test.raw`, `ctx = 512`, `8` chunks = `4,096` tokens, `2,048` scored second-half predictions at `--eval-start-offset 256`, `Apple M5 Pro`).

### Table 1A. Same-Corpus Calibrated Full-Model Head-to-Head

Calibrated `e8-voronoi-llm` recipes and `llama.cpp` `*_WIKITRAIN16` controls use the exact same `16 × 512 = 8,192` `wiki.train.raw` calibration tokens (`--calib-tokens-json` vs `llama-imatrix`). Calibrated `E₈` combines Cauchy-Schwarz `p = 0.25` diagonal-Hessian scaling with a 5-point calibrated `K = 5` LUT multiplier grid (vs 3-point data-free) and a 4-point calibrated 3-bit/4-bit Voronoi multiplier grid (vs 2-point data-free). All three full-model calibrated `E₈` rows (`e8_2bit_imatrix_s`, `e8_2bit_imatrix_m`, `e8_3bit_imatrix_full`) run with live quantized `token_embd` and `lm_head` in the forward pass. The pure `imatrix` ablation row (`e8_2bit_lut_imatrix`) keeps `BF16` embeddings and `lm_head` at the bottom of the table to isolate diagonal-Hessian scaling plus the 5-point calibrated LUT multiplier grid against data-free `e8_2bit_lut_wht` in Table 1B.

| Engine | Method | Calibration | Emb / Head | Weight Payload (GB) | Full bpw | WikiText-2 PPL (+/- SE) | Delta PPL vs Ref | KL vs BF16 | Top-1 vs BF16 | `pp512` (tok/s) | `tg128` (tok/s) |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `llama.cpp` | `F16` | none | F16 / F16 | 15.232 | 16.001 | **5.5750 +/- 0.2922** | +0.0000 | - | - | 1061.67 | 19.59 |
| `e8-voronoi-llm` | `bf16` | none | BF16 / BF16 | 15.231 | 16.000 | **5.5977** | +0.0000 | 0.0000 | 1.0000 | - | - |
| `e8-voronoi-llm` | **`e8_2bit_imatrix_s`** | **`wiki.train.raw` (8,192, mixed)** | **2b LUT / 3b E8** | **2.242** | **2.355** | **9.5115** | **+3.9138** | **0.5503** | **0.6973** | - | - |
| `llama.cpp` | `IQ2_XXS_WIKITRAIN16` | `wiki.train.raw` (8,192, mixed) | quantized | 2.267 | 2.382 | 10.4573 +/- 0.6145 | +4.8823 | - | - | 1223.29 | 64.67 |
| `llama.cpp` | `IQ2_XXS_IMATRIX` | general imatrix (mixed) | quantized | 2.267 | 2.382 | 10.8711 +/- 0.6448 | +5.2961 | - | - | 1189.55 | 65.82 |
| `e8-voronoi-llm` | **`e8_2bit_imatrix_m`** | **`wiki.train.raw` (8,192, mixed)** | **2b LUT / 4b E8** | **2.310** | **2.427** | **9.3443** | **+3.7467** | **0.5321** | **0.7056** | - | - |
| `llama.cpp` | `Q2_K` | data-free (mixed) | quantized | 3.010 | 3.162 | 9.0276 +/- 0.4994 | +3.4526 | - | - | 1114.57 | 66.77 |
| `llama.cpp` | `Q2_K_WIKITRAIN16` | `wiki.train.raw` (8,192, mixed) | quantized | 3.010 | 3.162 | 7.8699 +/- 0.4288 | +2.2949 | - | - | 1236.04 | 66.48 |
| `e8-voronoi-llm` | **`e8_3bit_imatrix_full`** | **`wiki.train.raw` (8,192)** | **2b LUT / 3b E8** | **3.028** | **3.181** | **6.8655** | **+1.2678** | **0.2200** | **0.7920** | - | - |
| `llama.cpp` | `Q3_K_M` | data-free (mixed) | quantized | 3.802 | 3.994 | 6.5211 +/- 0.3490 | +0.9461 | - | - | 1013.71 | 52.95 |
| `llama.cpp` | `Q4_K_M` | data-free (mixed) | quantized | 4.677 | 4.913 | 5.8159 +/- 0.3056 | +0.2409 | - | - | 1073.83 | 55.63 |
| `e8-voronoi-llm` | `e8_2bit_lut_imatrix` (ablation) | `wiki.train.raw` (8,192) | BF16 / BF16 | 4.018 | 4.220 | 9.7435 | +4.1458 | 0.5781 | 0.6934 | - | - |

Additional `e8-voronoi-llm` calibrated diagnostics from `comparison-qwen25-7b.json` (linear bitrate, unweighted weight SQNR, weight cosine, and Top-5 agreement vs `BF16`). Note that `Weight SQNR (dB)` and `Weight Cosine` measure the 28 transformer linear layers only (excluding `token_embd` and `lm_head`, which is why `e8_2bit_imatrix_s` and `e8_2bit_imatrix_m` share identical `9.74 dB` / `0.9455` values despite differing in 3-bit vs 4-bit `lm_head`), and `Top-5 vs BF16` measures the fraction of predictions where the quantized argmax token lies inside the `BF16` top-5 set:

| Calibrated `E₈` Method | Linear Layout | Linear bpw | Resident GB | Weight SQNR (dB) | Weight Cosine | Top-5 vs BF16 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `e8_2bit_lut_imatrix` | uniform 2b LUT, BF16 emb/head | 2.2521 | 4.018 | 9.58 | 0.9435 | 0.9307 |
| `e8_2bit_imatrix_s` | 2b LUT + 4b `v_proj` + 3b edge `down_proj`, 2b LUT emb, 3b head | 2.2887 | 2.242 | 9.74 | 0.9455 | 0.9351 |
| `e8_2bit_imatrix_m` | 2b LUT + 4b `v_proj` + 3b edge `down_proj`, 2b LUT emb, 4b head | 2.2887 | 2.310 | 9.74 | 0.9455 | 0.9282 |
| `e8_3bit_imatrix_full` | uniform 3b Voronoi, 2b LUT emb, 3b head | 3.2515 | 3.028 | 15.14 | 0.9846 | 0.9775 |

#### Why Cauchy-Schwarz `p = 0.25` Diagonal-Hessian Scaling Works (and Why `p = 0.50` Fails)

During calibration on `wiki.train.raw`, the evaluator records per-channel input activation energy `h_j = mean(x_j^2)` for each linear projection and `lm_head`. Before `WHT64 + E₈` quantization, weight column `j` is multiplied by an FP16-rounded scale `s_j`, and runtime activations are divided by `s_j` (folded into `input_layernorm` and `post_attention_layernorm` at zero extra bytes for `attn_in` and `mlp_in`, and stored as FP16 vectors for `o_proj`, `down_proj`, and quantized `lm_head`). Under a diagonal-Hessian approximation (ignoring off-diagonal input covariances) and isotropic post-`WHT64` quantization noise across each 64-element group, expected output MSE in group `g` with per-group adaptive scaling is proportional to:

```text
E_out(g) ~ (sum_{k in g} s_k^2 * w_k^2) * (sum_{j in g} h_j / s_j^2)
```

For equal-variance weight columns across the group, both unscaled quantization (`s_j = 1`, `p = 0`) and naive square-root Hessian pre-scaling (`s_j = h_j^{1/2}`, `p = 0.50`) yield the exact same product `64 * sum_{j in g} h_j`, and `p = 0.50` degrades output MSE in practice because steep activation-energy ratios inflate pre-WHT weight kurtosis and per-group RMS scale factors. By the Cauchy-Schwarz inequality, the global minimum `(sum_{j in g} sqrt(h_j))^2 <= 64 * sum_{j in g} h_j` occurs at exponent `p = 0.25`, uniquely determining `s_j ~ h_j^{1/4}` up to a positive global scalar per group (absorbed by the per-group RMS scale and anchored near `1` via mean normalization before clamping and FP16 rounding):

```text
s_j = round_f16(clamp((h_j / mean_h + 1e-3)^{1/4}, 0.25, 4.0))
```

This matches the AWQ / SmoothQuant `alpha = 0.5` exponent on `rms(x_j) = sqrt(h_j)`. In the pure ablation row (`e8_2bit_lut_imatrix` vs data-free `e8_2bit_lut_wht` in Table 1B, both uniform 2-bit linear with `BF16` emb/head, `4.018 GB` vs `4.016 GB`), adding Cauchy-Schwarz `p = 0.25` scaling with the calibrated 5-point scale-multiplier grid drops WikiText-2 PPL from `12.6547` to `9.7435` (`-2.91` PPL, cutting Delta PPL vs `BF16` by `41.3%`). Unweighted weight SQNR dips slightly from `10.31 dB` to `9.58 dB` precisely because bit budget shifts away from low-energy channels toward high-energy activation channels.

### Table 1B. Uniform All-Linear Data-Free RTN

Every method below applies uniform data-free quantization to all `6.53B` linear weights across all `28` layers (`token_embd` and untied `lm_head` stay in `BF16`, `2.18 GB` total). Table 1B reports both the evaluated `Linear + BF16 Emb/Head` resident footprint (and its full-model resident bitrate) and an unmeasured `Projected Fully Quant. GB` figure assuming embeddings and `lm_head` are quantized at `min(bpw, 4.5)`.

Methodological note on internal Table 1B scalar baselines: `q2_k`, `q2_k_wht`, `q4_k` (internal `q4_k_proxy`, per-64 asymmetric), and `iq2_xxs_proxy` (per-256 single-scale 4-level scalar Lloyd-Max) in Table 1B are pure unclipped min/max or scalar RTN proxies without `llama.cpp`'s iterative MSE `make_qkx2_quants` search or `IQ2_XXS` 8D vector codebook, and Table 1B does not include a `q4_k_wht` variant. All data-free `e8_*_wht` methods use WHT64 + 2-to-3-point MSE scale grid search + L2-optimal FP16 scale refit (still strictly data-free with zero calibration samples). For full iterative MSE, calibrated, and mixed-precision `llama.cpp` codecs, see Table 1A above.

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

### C. Key Findings on Full-Depth `Qwen/Qwen2.5-7B`

1. **Exact baseline parity**: `e8-voronoi-llm BF16` (`5.5977` PPL) matches `llama.cpp F16` (`5.5750 +/- 0.2922` PPL) within `0.0227` (`0.4%`), verifying end-to-end forward-pass, QKV-bias, RoPE, tokenization, and scoring-window parity across all 28 layers.
2. **Same-corpus calibrated 2-bit full-model head-to-head (`~2.24 to 2.31 GB`, Table 1A, both sides mixed-precision)**:
   - `e8_2bit_imatrix_s` (`2.242 GB` weight payload / `2.355 bpw`, mixed linear layout using 2-bit LUT + 4-bit `v_proj` + 3-bit `down_proj` on edge layers `0` and `27`, live 2-bit LUT `token_embd`, live 3-bit Voronoi `lm_head`) reaches **`9.5115` PPL** (`69.73%` Top-1, `93.51%` Top-5), beating same-corpus mixed-precision `llama.cpp IQ2_XXS_WIKITRAIN16` (`2.267 GB` weight payload / `2.273 GB` GGUF, `2.382 bpw`, `IQ2_XXS` linear + `Q4_K attn_v` + `Q2_K` early `ffn_down` and `token_embd` + `Q5_K output.weight`, `10.4573 +/- 0.6145` PPL) by **`-0.95` PPL** (`-0.9458`, cutting Delta PPL from `+4.88` to `+3.91`) while using `25 MB` (`1.1%`) less weight memory, and beating general-imatrix `IQ2_XXS_IMATRIX` (`10.8711 +/- 0.6448` PPL) by **`-1.36` PPL**.
   - Upcasting live `lm_head` to 4-bit in `e8_2bit_imatrix_m` (`2.310 GB` / `2.427 bpw`, same mixed linear + 2-bit LUT `token_embd` layout, `+43 MB` / `+1.9%` vs `IQ2_XXS_WIKITRAIN16`) improves perplexity further to **`9.3443` PPL** (`-1.11` PPL vs `IQ2_XXS_WIKITRAIN16`, `-1.53` PPL vs `IQ2_XXS_IMATRIX`, `70.56%` Top-1).
3. **Same-corpus calibrated 3-bit / `Q2_K` full-model head-to-head (`~3.01 to 3.03 GB`, Table 1A)**:
   - `e8_3bit_imatrix_full` (`3.028 GB` weight payload / `3.181 bpw`, uniform 3-bit Voronoi linear + live 2-bit LUT `token_embd` + live 3-bit Voronoi `lm_head`) reaches **`6.8655` PPL** (`79.20%` Top-1, `97.75%` Top-5), beating same-corpus mixed-precision `llama.cpp Q2_K_WIKITRAIN16` (`3.010 GB` / `3.016 GB` GGUF, `3.162 bpw`, `7.8699 +/- 0.4288` PPL) by **`-1.00` PPL** (`-1.0044`, cutting Delta PPL from `+2.29` to `+1.27`, a `44.8%` reduction in perplexity degradation) at `+18 MB` (`+0.6%`) weight size, and beating data-free mixed `llama.cpp Q2_K` (`9.0276 +/- 0.4994` PPL) by **`-2.16` PPL**.
   - Compared against data-free `e8_3bit_voronoi_wht` (`7.0394` PPL at `4.832 GB` resident with `BF16` emb/head), `e8_3bit_imatrix_full` cuts PPL by `-0.17` while shrinking total resident weight memory by `1.804 GB` (`37.3%` smaller). Both `e8_*_imatrix*` and `*_WIKITRAIN16` calibrate on `wiki.train.raw` and evaluate on `wiki.test.raw`, and general multi-domain calibration and out-of-domain or downstream task evaluation for calibrated `E₈` remain open.
4. **Pure `imatrix` ablation and data-free uniform quantization (Table 1B)**:
   - On identical uniform 2-bit linear layouts with `BF16` emb/head, Cauchy-Schwarz `p = 0.25` diagonal-Hessian scaling plus the 5-point multiplier grid (`e8_2bit_lut_imatrix`, `9.7435` PPL) cuts perplexity by **`-2.91` PPL** relative to data-free `e8_2bit_lut_wht` (`12.6547` PPL).
   - Data-free `e8_2bit_lut_wht` (`2.2506 bpw` linear, `12.6547` PPL, `10.31 dB` SQNR, `62.84%` Top-1) beats uniform unclipped-RTN `q2_k` (`2.625 bpw` linear, `14.1094` PPL, `58.06%` Top-1) by `-1.45` PPL and `q2_k_wht` (`13.6210` PPL) by `-0.97` PPL while using `14.3%` fewer linear bits. Scalar 2-bit `iq2_xxs_proxy` (`2.0625 bpw` linear) collapses (`852,271.7` PPL) at full 28-layer depth.
   - Data-free `e8_4bit_voronoi_wht` (`4.2500 bpw` linear, `5.647 GB` evaluated with `BF16` emb/head, `6.0019` PPL, `21.27 dB` SQNR, `87.26%` Top-1) cuts perplexity degradation vs `BF16` by `33.4%` relative to the internal per-64 unclipped-RTN `q4_k` proxy (`4.5000 bpw` linear, no WHT, `6.2046` PPL), beats `llama.cpp Q3_K_M` (`3.802 GB` / `3.994 bpw`, `6.5211` PPL), and trails `llama.cpp Q4_K_M` (`4.677 GB` / `4.913 bpw`, `5.8159` PPL) by `+0.186` PPL.

## 2. Exact Model VRAM Footprints

Full-model weight footprints (`results-smoke.json`, `frontier_vram_models`) assuming all linear projections and embeddings quantized at the stated effective bits per weight (with norms in FP16/BF16):

| Model | Params (Total / Linear) | BF16 (GB) | Q4_K (4.50 bpw) | E8 4-bit / NF4 (4.25 bpw) | E8 3-bit (3.25 bpw) | Q2_K (2.625 bpw) | E8 2-bit (2.25 bpw) | IQ2_XXS (2.0625 bpw) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `SmolLM3-3B` | 3.08B / 2.81B | 6.15 | 1.73 | 1.63 | 1.25 | 1.01 | 0.87 | 0.79 |
| `Qwen-2.5-7B` | 7.62B / 6.53B | 15.23 | 4.28 | 4.05 | 3.09 | 2.50 | 2.14 | 1.96 |
| `Llama-3-8B` | 8.03B / 6.98B | 16.06 | 4.52 | 4.27 | 3.26 | 2.64 | 2.26 | 2.07 |

## 3. Live Apple Silicon Metal 3 Linear-Layer Benchmarks

Measured on `Apple M5 Pro` (`metal-bench-7b.json`, `68 MiB` SLC-flushing ring buffer pool, median of 7 batches, `0` parity failures, WHT64 GPU-vs-CPU error `0.00e+00`, standalone linear layers without KV-cache attention):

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

- **Single-token decode (`M = 1`)**: both `E₈` kernels are ALU-bound relative to `int2_q2k_matvec` (`99.90 us`, `104.16` proj. linear tok/s on `qwen25_7b_gate_proj`). Zero-LUT online Conway-Sloane Voronoi decoding (`e8_2bit_voronoi_wht_matvec`) takes `551.95 us` (`18.85` proj. linear tok/s, `1.11x` faster than `bf16_matvec` at `612.26 us` and `5.53x` slower than `int2_q2k_matvec`). Switching to the `K = 5` spherical-shell LUT (`e8_2bit_lut_matvec`, `455 KB` codebook padded to `512 KiB` in GPU memory) speeds up `M = 1` by `2.07x` (`267.24 us`, `38.93` proj. linear tok/s, `2.29x` faster than `bf16_matvec`), though scattered `u16` LUT gathers remain `2.68x` slower than `int2_q2k_matvec` at `M = 1`.
- **Intermediate batch (`M = 4`)**: both `E₈` kernels still trail `int2_q2k_gemm_m4` on all 4 tested shapes. `e8_2bit_lut_gemm_m4` trails by `20.9%` to `44.3%` in proj. linear tok/s (`109.54` vs `149.29` on `qwen25_7b_gate_proj`, `107.00` vs `135.27` on `qwen25_7b_q_proj`, `98.14` vs `139.04` on `llama3_8b_gate_proj`, `63.63` vs `114.24` on `llama3_8b_q_proj`), and zero-LUT `e8_2bit_voronoi_wht_gemm_m4` trails by `55.0%` to `58.8%` (`63.79` vs `149.29`, `60.94` vs `135.27`, `59.96` vs `139.04`, `47.06` vs `114.24`).
- **Batched speculative decode and prefill (`M = 16`)**: amortizing decode across 16 tokens closes the gap for zero-LUT Voronoi across all 4 tested shapes, while shared-LUT contention splits `e8_2bit_lut_gemm_m16` between wide FFN and square attention projections. Zero-LUT `e8_2bit_voronoi_wht_gemm_m16` beats `int2_q2k_gemm_m16` on both Qwen-2.5-7B shapes (`+1.7%` on `gate_proj`: `122.97` vs `120.90` proj. linear tok/s, `1604.8` vs `1577.8 GFLOP/s`, and `+4.0%` on `q_proj`: `144.02` vs `138.47` proj. linear tok/s, `1879.5` vs `1807.1 GFLOP/s`) and stays within `1.9%` to `3.4%` on Llama-3-8B (`111.73` vs `113.89` proj. linear tok/s on `gate_proj`, `105.52` vs `109.29` proj. linear tok/s on `q_proj`). `e8_2bit_lut_gemm_m16` beats `int2_q2k_gemm_m16` on `qwen25_7b_gate_proj` (`+5.0%`, `126.97` vs `120.90` proj. linear tok/s, `1657.0 GFLOP/s`) and stays within `1.5%` on `llama3_8b_gate_proj` (`112.20` vs `113.89` proj. linear tok/s), while trailing on square `q_proj` (`-13.8%` on `qwen25_7b_q_proj` at `119.40` vs `138.47` proj. linear tok/s and `-33.0%` on `llama3_8b_q_proj` at `73.17` vs `109.29` proj. linear tok/s) due to shared-LUT contention.

## 4. Secondary Real-Weight Checkpoint (`SmolLM3-3B` Truncated 2-Layer Audit)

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

Run the calibrated `e8-voronoi-llm` evaluator with disjoint `wiki.train.raw` (`--calib-tokens-json`) and `wiki.test.raw` (`--tokens-json`) token streams:

```sh
cargo run --release -p e8-voronoi-llm -- \
  --full \
  --model-dir /path/to/Qwen2.5-7B \
  --tokens-json /path/to/wikitext-test-tokens.json \
  --calib-tokens-json /path/to/wikitext-train-calib-tokens.json \
  --metal-json ./metal-bench-7b.json \
  --seq-len 512 \
  --eval-start-offset 256 \
  --methods bf16,e8_2bit_lut_imatrix,e8_2bit_imatrix_s,e8_2bit_imatrix_m,e8_3bit_imatrix_full \
  --out ./results-qwen25-7b-imatrix.json
```

Build and evaluate the exact same-corpus `llama.cpp` `IQ2_XXS_WIKITRAIN16` and `Q2_K_WIKITRAIN16` controls (`16 × 512 = 8,192` `wiki.train.raw` tokens, strictly disjoint from `wiki.test.raw`):

```sh
llama-imatrix \
  -m /path/to/Qwen2.5-7B-F16.gguf \
  -f /path/to/wiki.train.raw \
  -c 512 \
  --chunks 16 \
  -o ./qwen25-7b-wikitrain16.imatrix

llama-quantize --imatrix ./qwen25-7b-wikitrain16.imatrix \
  /path/to/Qwen2.5-7B-F16.gguf ./Qwen2.5-7B-IQ2_XXS_WIKITRAIN16.gguf IQ2_XXS
llama-quantize --imatrix ./qwen25-7b-wikitrain16.imatrix \
  /path/to/Qwen2.5-7B-F16.gguf ./Qwen2.5-7B-Q2_K_WIKITRAIN16.gguf Q2_K

llama-perplexity -m ./Qwen2.5-7B-IQ2_XXS_WIKITRAIN16.gguf -f /path/to/wiki.test.raw -c 512 --chunks 8
llama-bench -m ./Qwen2.5-7B-IQ2_XXS_WIKITRAIN16.gguf -p 512 -n 128 -o json
llama-perplexity -m ./Qwen2.5-7B-Q2_K_WIKITRAIN16.gguf -f /path/to/wiki.test.raw -c 512 --chunks 8
llama-bench -m ./Qwen2.5-7B-Q2_K_WIKITRAIN16.gguf -p 512 -n 128 -o json
```

Or run the full head-to-head sweep (including same-corpus calibration and both engines) via `bench-vs-llamacpp.sh`:

```sh
bash bench-vs-llamacpp.sh \
  --model-dir /path/to/Qwen2.5-7B \
  --gguf-dir /path/to/Qwen2.5-7B-ggufs \
  --wikitext /path/to/wiki.test.raw \
  --wiki-train /path/to/wiki.train.raw \
  --calib-chunks 16 \
  --methods bf16,e8_2bit_lut_imatrix,e8_2bit_imatrix_s,e8_2bit_imatrix_m,e8_3bit_imatrix_full \
  --ctx-size 512 \
  --chunks 8 \
  --out-dir ./bench-out
```
