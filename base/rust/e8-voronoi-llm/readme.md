# e8-voronoi-llm

`E₈` Voronoi lattice and `K = 5` spherical-shell LUT quantization paired with Walsh-Hadamard (`WHT64`) spike flattening and Cauchy-Schwarz `p = 0.25` diagonal-Hessian (`imatrix`) pre-scaling for 2/3/4-bit LLM weight packing, real sharded safetensors quantization evaluation (including live quantized embeddings and `lm_head`), and Apple Silicon Metal 3 benchmarking against `llama.cpp` (`F16`, `Q4_K_M`, `Q3_K_M`, `Q2_K`, `IQ2_XXS`).

## Capabilities

- Exact `E₈` Conway-Sloane nearest-point Voronoi encoder/decoder (`E₈ / 2ᵇ E₈`, `b = 2, 3, 4`) and 56,881-entry `K = 5` spherical-shell LUT codec (`2.2505 bpw`).
- Analytical and empirical shaping gain (`G(ℤ⁸) / G(E₈) = 1080 / 929`, `+0.6541 dB` analytical / `+0.6566 dB` empirical) plus exact VRAM footprints for `SmolLM3-3B` (`0.87 GB` at 2.25 bpw), `Qwen-2.5-7B` (`2.14 GB`), and `Llama-3-8B` (`2.26 GB`).
- Real sharded/single-file HuggingFace BF16/F16/F32 safetensors loader and layer-by-layer quantized transformer forward evaluator (`--model-dir`, `--tokens-json`, `--calib-tokens-json`, `--max-layers`, `--seq-len`, `--eval-start-offset`, `--methods`), supporting `no_rope_layers` (`SmolLM3`), QKV biases (`Qwen2.5`), disjoint diagonal-Hessian calibration (`s_j = (h_j / mean_h + 1e-3)^{1/4}`), live quantized `token_embd` and `lm_head`, and tied/untied `lm_head`.
- Apple Silicon Metal 3 compute shaders (`shaders/e8_frontier_7b.metal`) and Swift benchmark harness (`metal-bench-7b.swift`) covering `M = 1` matvec (`bf16`, `q4_k_m`, `q2_k`, `e8_2bit_lut`, `e8_{2,3,4}bit_voronoi`) and register-resident batched `M = 4` / `M = 16` GEMM (`int2_q2k_gemm`, `e8_2bit_lut_gemm`, `e8_2bit_voronoi_wht_gemm`) with strict GPU-vs-CPU parity checks (`< 1e-3`).
- Head-to-head comparison runner (`bench-vs-llamacpp.sh`) producing unified JSON and Markdown reports.

## Live Measured Summary

Full tables, byte accounting, hardware regimes, and explicit scope boundaries are documented in [comparison.md](comparison.md) and backed by committed JSON artifacts (`comparison-qwen25-7b.json`, `results-qwen25-7b-imatrix.json`, `results-qwen25-7b.json`, `metal-bench-7b.json`, `results-smollm3-3b.json`, `results-smoke.json`):

- **Full-depth `Qwen/Qwen2.5-7B` same-corpus calibrated head-to-head (`28/28` layers, `6.53B` linear weights / `7.62B` total params, `16 × 512 = 8,192` `wiki.train.raw` calibration tokens -> `8 × 512 = 4,096` `wiki.test.raw` tokens, `2,048` matched predictions at `--eval-start-offset 256`, `Apple M5 Pro`, payload-to-payload weight bytes vs `llama-bench` `model_size`)**:
  - Baseline parity: `e8-voronoi-llm BF16` (`5.5977` PPL, `15.231 GB`) matches `llama.cpp F16` (`5.5750 +/- 0.2922` PPL, `15.232 GB` weight payload / `15.238 GB` GGUF, `pp512 = 1061.67 tok/s`, `tg128 = 19.59 tok/s`) within `0.0227` (`0.4%`).
  - Calibrated 2-bit band (both sides mixed-precision): `e8_2bit_imatrix_s` (`2.242 GB` / `2.355 bpw`, mixed: `2b LUT` linear + `4b v_proj` + `3b` edge `down_proj`, live `2b LUT token_embd`, live `3b` Voronoi `lm_head`, **`9.5115` PPL**, `69.73%` Top-1) beats same-corpus `llama.cpp IQ2_XXS_WIKITRAIN16` (`2.267 GB` weight payload / `2.273 GB` GGUF, `2.382 bpw`, mixed: `IQ2_XXS` linear + `Q4_K attn_v` + `Q2_K` early `ffn_down` and `token_embd` + `Q5_K output.weight`, `10.4573 +/- 0.6145` PPL, `pp512 = 1223.29`, `tg128 = 64.67`) by **`-0.95` PPL** while using `25 MB` less weight memory, and beats general-imatrix `IQ2_XXS_IMATRIX` (`10.8711 +/- 0.6448` PPL, `pp512 = 1189.55`, `tg128 = 65.82`) by **`-1.36` PPL**. `e8_2bit_imatrix_m` (`2.310 GB` / `2.427 bpw`, same mixed linear + `2b LUT token_embd` with live `4b` Voronoi `lm_head`) reaches **`9.3443` PPL** (`70.56%` Top-1, `-1.11` PPL vs `IQ2_XXS_WIKITRAIN16`).
  - Calibrated 3-bit / `Q2_K` band (live quantized `token_embd` + `lm_head`): `e8_3bit_imatrix_full` (`3.028 GB` / `3.181 bpw`, uniform `3b` Voronoi linear + live `2b LUT token_embd` + live `3b` Voronoi `lm_head`, **`6.8655` PPL**, `79.20%` Top-1) beats same-corpus mixed-precision `llama.cpp Q2_K_WIKITRAIN16` (`3.010 GB` weight payload / `3.016 GB` GGUF, `3.162 bpw`, `7.8699 +/- 0.4288` PPL, `pp512 = 1236.04`, `tg128 = 66.48`) by **`-1.00` PPL** (`-44.8%` Delta PPL) and data-free mixed `Q2_K` (`9.0276 +/- 0.4994` PPL) by **`-2.16` PPL**. Higher-bit `llama.cpp` data-free baselines: `Q3_K_M` (`3.802 GB` / `3.994 bpw`, `6.5211 +/- 0.3490` PPL, `tg128 = 52.95`) and `Q4_K_M` (`4.677 GB` / `4.913 bpw`, `5.8159 +/- 0.3056` PPL, `tg128 = 55.63`). Both `e8_*_imatrix*` and `*_WIKITRAIN16` calibrate on `wiki.train.raw` and evaluate on `wiki.test.raw`, so general multi-domain calibration and out-of-domain or downstream task evaluation for calibrated `E₈` remain open.
  - Pure `imatrix` ablation and data-free uniform RTN (`BF16` emb/head): adding Cauchy-Schwarz `p = 0.25` diagonal-Hessian scaling plus the 5-point calibrated LUT multiplier grid (vs 3-point data-free, and 4-point calibrated 3-bit/4-bit Voronoi grid vs 2-point data-free) in `e8_2bit_lut_imatrix` (`4.018 GB` resident, **`9.7435` PPL**) cuts data-free `e8_2bit_lut_wht` (`4.016 GB` resident, `2.2506 bpw` linear, `12.6547` PPL) by **`-2.91` PPL**. Data-free `e8_2bit_lut_wht` beats internal unclipped-RTN `q2_k` (`2.625 bpw` linear, `14.1094` PPL) and `q2_k_wht` (`13.6210` PPL) at `14.3%` fewer linear bits, `e8_3bit_voronoi_wht` hits `7.0394` PPL, and `e8_4bit_voronoi_wht` (`4.250 bpw` linear) hits `6.0019` PPL vs internal `q4_k` proxy (`4.500 bpw` linear, `6.2046` PPL).
- **Apple Silicon Metal 3 linear kernels (`Apple M5 Pro`, `0` parity failures, max GPU-vs-CPU error `<= 1.62e-05`, WHT64 error `0.00e+00`, standalone linear layers without KV-cache attention)**:
  - Single-token decode (`M = 1`, `qwen25_7b_gate_proj` `18944 x 3584`): `bf16_matvec` `612.26 us` (`16.99` proj. linear tok/s), `int2_q2k_matvec` `99.90 us` (`104.16` proj. linear tok/s), `e8_2bit_lut_matvec` `267.24 us` (`38.93` proj. linear tok/s, `2.29x` faster than BF16, `2.07x` faster than zero-LUT `e8_2bit_voronoi_wht_matvec` at `551.95 us`, both ALU-bound vs `Q2_K`).
  - Intermediate batch (`M = 4`, all 4 tested shapes): both `E₈` kernels still trail `int2_q2k_gemm_m4` (`e8_2bit_lut_gemm_m4` is `20.9%` to `44.3%` slower in proj. linear tok/s, `e8_2bit_voronoi_wht_gemm_m4` is `55.0%` to `58.8%` slower).
  - Batched speculative decode / prefill (`M = 16`, all 4 tested shapes): zero-LUT `e8_2bit_voronoi_wht_gemm_m16` beats `int2_q2k_gemm_m16` on both Qwen-2.5-7B shapes (`+1.7%` on `gate_proj` at `122.97` vs `120.90` proj. linear tok/s, `+4.0%` on `q_proj` at `144.02` vs `138.47` proj. linear tok/s) and stays within `1.9%` to `3.4%` on Llama-3-8B (`111.73` vs `113.89` `gate_proj`, `105.52` vs `109.29` `q_proj`). `e8_2bit_lut_gemm_m16` wins on `qwen25_7b_gate_proj` (`+5.0%`, `126.97` vs `120.90` proj. linear tok/s) and stays within `1.5%` on `llama3_8b_gate_proj` (`112.20` vs `113.89` proj. linear tok/s), while trailing on square `q_proj` (`-13.8%` on Qwen at `119.40` vs `138.47`, `-33.0%` on Llama-3 at `73.17` vs `109.29`) due to shared-LUT contention.
- **Secondary real-weight checkpoint (`SmolLM3-3B`, truncated `2/36` layers = `156.2M` weights/method)**: weight SQNR `10.17 dB` for `e8_2bit_lut_wht` vs `9.58 dB` for `q2_k` and `9.02 dB` for `iq2_xxs_proxy`, and `21.26 dB` for `e8_4bit_voronoi_wht` vs `20.68 dB` for `q4_k`.

## Verify

```sh
cargo test -p e8-voronoi-llm --release
```

## Real-Model Evaluation

Data-free or calibrated (`--calib-tokens-json`) full-model evaluation on a sharded HuggingFace checkpoint:

```sh
cargo run --release -p e8-voronoi-llm -- \
  --full \
  --model-dir /path/to/checkpoint \
  --tokens-json /path/to/wikitext-test-tokens.json \
  --calib-tokens-json /path/to/wikitext-train-calib-tokens.json \
  --metal-json ./metal-bench-7b.json \
  --seq-len 512 \
  --eval-start-offset 256 \
  --methods bf16,e8_2bit_lut_imatrix,e8_2bit_imatrix_s,e8_2bit_imatrix_m,e8_3bit_imatrix_full \
  --out ./results-qwen25-7b-imatrix.json
```

Omit `--calib-tokens-json` (and optionally pass `--max-layers 2` for a quick audit) to run data-free RTN baselines only.

## Head-to-Head vs `llama.cpp`

```sh
bash bench-vs-llamacpp.sh \
  --model-dir /path/to/checkpoint \
  --gguf-dir /path/to/ggufs \
  --wikitext /path/to/wiki.test.raw \
  --wiki-train /path/to/wiki.train.raw \
  --methods bf16,e8_2bit_lut_imatrix,e8_2bit_imatrix_s,e8_2bit_imatrix_m,e8_3bit_imatrix_full \
  --out-dir ./bench-out
```

Or generate and evaluate the exact same-corpus `llama.cpp` `IQ2_XXS_WIKITRAIN16` and `Q2_K_WIKITRAIN16` controls (`16 x 512 = 8,192` `wiki.train.raw` tokens) directly:

```sh
llama-imatrix -m /path/to/Qwen2.5-7B-F16.gguf -f /path/to/wiki.train.raw -c 512 --chunks 16 -o ./qwen25-7b-wikitrain16.imatrix
llama-quantize --imatrix ./qwen25-7b-wikitrain16.imatrix /path/to/Qwen2.5-7B-F16.gguf ./Qwen2.5-7B-IQ2_XXS_WIKITRAIN16.gguf IQ2_XXS
llama-quantize --imatrix ./qwen25-7b-wikitrain16.imatrix /path/to/Qwen2.5-7B-F16.gguf ./Qwen2.5-7B-Q2_K_WIKITRAIN16.gguf Q2_K
llama-perplexity -m ./Qwen2.5-7B-IQ2_XXS_WIKITRAIN16.gguf -f /path/to/wiki.test.raw -c 512 --chunks 8
llama-bench -m ./Qwen2.5-7B-IQ2_XXS_WIKITRAIN16.gguf -p 512 -n 128 -o json
llama-perplexity -m ./Qwen2.5-7B-Q2_K_WIKITRAIN16.gguf -f /path/to/wiki.test.raw -c 512 --chunks 8
llama-bench -m ./Qwen2.5-7B-Q2_K_WIKITRAIN16.gguf -p 512 -n 128 -o json
```
