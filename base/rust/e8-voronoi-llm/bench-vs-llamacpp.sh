#!/usr/bin/env bash
# ==================================================================================================
# Reproducible Head-to-Head Benchmark Runner: E8 Voronoi/LUT + WHT64 vs llama.cpp
# ==================================================================================================
# Runs apples-to-apples perplexity and throughput comparisons across:
#   - llama.cpp (`llama-perplexity` + `llama-bench -p 512 -n 128`) on data-free
#     F16, Q4_K_M, Q3_K_M, Q2_K, IQ2_XXS (plus optional IQ2_XXS_IMATRIX if present)
#   - e8-voronoi-llm (real sharded safetensors layer-by-layer evaluator + Metal 3 GPU benchmark,
#     scoring the exact second-half window `--eval-start-offset $((CTX_SIZE / 2))` matching llama-perplexity)
#
# Usage:
#   sh bench-vs-llamacpp.sh \
#     --model-dir /path/to/hf-checkpoint \
#     --gguf-dir /path/to/ggufs \
#     --wikitext /path/to/wiki.test.raw \
#     --out-dir ./bench-out \
#     [--tokens-json /path/to/tokens.json] \
#     [--llama-bin-dir /path/to/llama.cpp/build/bin] \
#     [--ctx-size 512] [--chunks 8] [--eval-start-offset N] [--max-layers N] [--smoke]

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
WORKSPACE_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"

MODEL_DIR=""
GGUF_DIR=""
WIKITEXT=""
OUT_DIR=""
TOKENS_JSON=""
LLAMA_BIN_DIR=""
CTX_SIZE=512
CHUNKS=8
EVAL_START_OFFSET=""
MAX_LAYERS=""
SMOKE=0

while [ $# -gt 0 ]; do
  case "$1" in
    --model-dir)         MODEL_DIR="$2"; shift 2 ;;
    --gguf-dir)          GGUF_DIR="$2"; shift 2 ;;
    --wikitext)          WIKITEXT="$2"; shift 2 ;;
    --out-dir)           OUT_DIR="$2"; shift 2 ;;
    --tokens-json)       TOKENS_JSON="$2"; shift 2 ;;
    --llama-bin-dir)     LLAMA_BIN_DIR="$2"; shift 2 ;;
    --ctx-size)          CTX_SIZE="$2"; shift 2 ;;
    --chunks)            CHUNKS="$2"; shift 2 ;;
    --eval-start-offset) EVAL_START_OFFSET="$2"; shift 2 ;;
    --max-layers)        MAX_LAYERS="$2"; shift 2 ;;
    --smoke)             SMOKE=1; shift 1 ;;
    -h|--help)
      sed -n '2,22p' "$0"
      exit 0
      ;;
    *)
      echo "ERROR: Unknown argument: $1" >&2
      exit 1
      ;;
  esac
done

if [ -z "$MODEL_DIR" ] || [ -z "$GGUF_DIR" ] || [ -z "$WIKITEXT" ] || [ -z "$OUT_DIR" ]; then
  echo "ERROR: Required arguments: --model-dir, --gguf-dir, --wikitext, --out-dir" >&2
  exit 1
fi

if [ "$SMOKE" -eq 1 ]; then
  CHUNKS=2
fi

if [ -z "$EVAL_START_OFFSET" ]; then
  EVAL_START_OFFSET=$((CTX_SIZE / 2))
fi

mkdir -p "$OUT_DIR/llamacpp"

resolve_bin() {
  local name="$1"
  if [ -n "$LLAMA_BIN_DIR" ] && [ -x "$LLAMA_BIN_DIR/$name" ]; then
    echo "$LLAMA_BIN_DIR/$name"
  elif command -v "$name" >/dev/null 2>&1; then
    command -v "$name"
  else
    echo ""
  fi
}

LLAMA_PPL="$(resolve_bin llama-perplexity)"
LLAMA_BENCH="$(resolve_bin llama-bench)"
LLAMA_TOKENIZE="$(resolve_bin llama-tokenize)"

if [ -z "$LLAMA_PPL" ] || [ -z "$LLAMA_BENCH" ]; then
  echo "WARN: llama-perplexity or llama-bench not found in PATH / --llama-bin-dir; llama.cpp rows will be marked skipped." >&2
fi

find_gguf_for_quant() {
  local quant="$1"
  local q_lower
  q_lower="$(printf '%s' "$quant" | tr '[:upper:]' '[:lower:]')"
  local match=""
  for f in "$GGUF_DIR"/*.gguf; do
    [ -e "$f" ] || continue
    local base
    base="$(basename "$f" | tr '[:upper:]' '[:lower:]')"
    if [ "$q_lower" = "iq2_xxs_imatrix" ]; then
      case "$base" in
        *iq2_xxs*imatrix*.gguf|*imatrix*iq2_xxs*.gguf|*.i1-*iq2_xxs*.gguf|*-i1-*iq2_xxs*.gguf|*_i1_*iq2_xxs*.gguf)
          match="$f"
          break
          ;;
      esac
    else
      case "$base" in
        *imatrix*|*.i1-*|*-i1-*|*_i1_*)
          continue
          ;;
      esac
      case "$base" in
        *"-${q_lower}.gguf"|*"_${q_lower}.gguf"|*".${q_lower}.gguf"|*"-${q_lower}-"*|*"_${q_lower}_"*|*"-${q_lower}_"*|*"_${q_lower}-"*|"${q_lower}.gguf")
          match="$f"
          break
          ;;
      esac
    fi
  done
  printf '%s' "$match"
}

find_any_gguf() {
  local first=""
  for f in "$GGUF_DIR"/*.gguf; do
    [ -e "$f" ] || continue
    first="$f"
    break
  done
  printf '%s' "$first"
}

# 1. Prepare exact token-ID JSON matching the model tokenizer
if [ -z "$TOKENS_JSON" ]; then
  TOKENS_JSON="$OUT_DIR/wikitext-tokens.json"
  MAX_TOKENS=$((CTX_SIZE * CHUNKS))
  TOK_GGUF="$(find_gguf_for_quant F16)"
  if [ -z "$TOK_GGUF" ]; then
    TOK_GGUF="$(find_any_gguf)"
  fi
  echo "[1/4] Tokenizing $WIKITEXT (up to $MAX_TOKENS tokens, ctx=$CTX_SIZE)..."
  TOKENIZED=0
  if [ -n "$LLAMA_TOKENIZE" ] && [ -n "$TOK_GGUF" ]; then
    if "$LLAMA_TOKENIZE" -m "$TOK_GGUF" -f "$WIKITEXT" --ids > "$OUT_DIR/raw-token-ids.txt" 2> "$OUT_DIR/raw-token-ids.err"; then
      if python3 - "$OUT_DIR/raw-token-ids.txt" "$TOKENS_JSON" "$CTX_SIZE" "$MAX_TOKENS" "$(basename "$WIKITEXT")" <<'PYEOF'
import json, re, sys

raw_path, out_path, ctx, max_toks, corpus_name = (
    sys.argv[1],
    sys.argv[2],
    int(sys.argv[3]),
    int(sys.argv[4]),
    sys.argv[5],
)
raw = open(raw_path, "r", encoding="utf-8", errors="ignore").read().strip()

ids = None
# 1. Direct JSON array parse (standard `llama-tokenize --ids` output: "[1, 2, 3]")
try:
    parsed = json.loads(raw)
    if isinstance(parsed, list) and all(isinstance(x, int) for x in parsed):
        ids = parsed
except Exception:
    pass

# 2. Clean fallback: locate the last JSON integer list "[...]" if banner text preceded stdout
if ids is None:
    lbr = raw.rfind("[")
    rbr = raw.rfind("]")
    if lbr != -1 and rbr > lbr:
        try:
            parsed = json.loads(raw[lbr : rbr + 1])
            if isinstance(parsed, list) and all(isinstance(x, int) for x in parsed):
                ids = parsed
        except Exception:
            pass

# 3. Clean line-oriented fallback ("<id> -> ..." or plain integer-only lines)
if ids is None:
    parsed_lines = []
    for line in raw.splitlines():
        s = line.strip()
        if not s:
            continue
        m = re.match(r"^(\d+)\s*->", s)
        if m:
            parsed_lines.append(int(m.group(1)))
        elif re.fullmatch(r"[\d,\s]+", s):
            parsed_lines.extend(int(x) for x in re.findall(r"\d+", s))
    if parsed_lines:
        ids = parsed_lines

if not ids:
    raise SystemExit(f"ERROR: failed to parse token IDs from {raw_path}")

ids = ids[:max_toks]
seqs = [ids[i : i + ctx] for i in range(0, len(ids), ctx) if len(ids[i : i + ctx]) >= 2]
with open(out_path, "w", encoding="utf-8") as f:
    json.dump({"corpus_name": corpus_name, "tokenizer_source": "llama-tokenize", "passages": seqs}, f)
print(f"Wrote {len(seqs)} sequences ({sum(len(s) for s in seqs)} tokens) via llama-tokenize to {out_path}")
PYEOF
      then
        TOKENIZED=1
      fi
    fi
  fi

  if [ "$TOKENIZED" -eq 0 ] && [ -f "$MODEL_DIR/tokenizer.json" ]; then
    python3 - "$MODEL_DIR/tokenizer.json" "$WIKITEXT" "$TOKENS_JSON" "$CTX_SIZE" "$MAX_TOKENS" <<'PYEOF'
import json, os, sys

tok_path, wt_path, out_path, ctx, max_toks = (
    sys.argv[1],
    sys.argv[2],
    sys.argv[3],
    int(sys.argv[4]),
    int(sys.argv[5]),
)
text = open(wt_path, "r", encoding="utf-8", errors="ignore").read()
ids = None
src = None
try:
    from tokenizers import Tokenizer
    tok = Tokenizer.from_file(tok_path)
    ids = tok.encode(text).ids[:max_toks]
    src = "hf_tokenizers"
except Exception:
    try:
        from transformers import AutoTokenizer
        tok = AutoTokenizer.from_pretrained(os.path.dirname(tok_path), use_fast=True)
        ids = tok.encode(text, add_special_tokens=True)[:max_toks]
        src = "hf_transformers"
    except Exception as exc:
        raise SystemExit(
            f"ERROR: tokenizer.json found at {tok_path}, but neither `tokenizers` nor `transformers` is available: {exc}"
        )
seqs = [ids[i : i + ctx] for i in range(0, len(ids), ctx) if len(ids[i : i + ctx]) >= 2]
with open(out_path, "w", encoding="utf-8") as f:
    json.dump({"corpus_name": os.path.basename(wt_path), "tokenizer_source": src, "passages": seqs}, f)
print(f"Wrote {len(seqs)} sequences ({sum(len(s) for s in seqs)} tokens) via {src} to {out_path}")
PYEOF
    TOKENIZED=1
  fi

  if [ "$TOKENIZED" -eq 0 ]; then
    echo "ERROR: Cannot tokenize --wikitext (neither llama-tokenize+GGUF nor tokenizer.json succeeded). Pass --tokens-json." >&2
    exit 1
  fi
fi

# 2. Run llama.cpp perplexity + llama-bench across data-free quants + optional IQ2_XXS_IMATRIX
echo "[2/4] Running llama.cpp perplexity and llama-bench sweeps..."
for QUANT in F16 Q4_K_M Q3_K_M Q2_K IQ2_XXS IQ2_XXS_IMATRIX; do
  GGUF_PATH="$(find_gguf_for_quant "$QUANT")"
  if [ -z "$GGUF_PATH" ]; then
    if [ "$QUANT" = "IQ2_XXS_IMATRIX" ]; then
      echo "  - $QUANT: optional imatrix GGUF not found in $GGUF_DIR (skipping)"
    else
      echo "  - $QUANT: GGUF not found in $GGUF_DIR (skipping)"
    fi
    continue
  fi
  echo "  - $QUANT: $GGUF_PATH"
  if [ -n "$LLAMA_PPL" ]; then
    "$LLAMA_PPL" -m "$GGUF_PATH" -f "$WIKITEXT" -c "$CTX_SIZE" --chunks "$CHUNKS" \
      > "$OUT_DIR/llamacpp/ppl-${QUANT}.log" 2>&1 || true
  fi
  if [ -n "$LLAMA_BENCH" ]; then
    "$LLAMA_BENCH" -m "$GGUF_PATH" -p 512 -n 128 -o json \
      > "$OUT_DIR/llamacpp/bench-${QUANT}.json" 2> "$OUT_DIR/llamacpp/bench-${QUANT}.err" || true
  fi
done

# 3. Run Apple Silicon Metal 3 GPU benchmark (if on macOS with swiftc)
METAL_JSON="$OUT_DIR/metal-bench.json"
METAL_ARG=""
if [ "$(uname -s)" = "Darwin" ] && command -v swiftc >/dev/null 2>&1; then
  echo "[3/4] Compiling and running Apple Silicon Metal 3 GPU benchmark..."
  METAL_BIN="$OUT_DIR/metal-bench-7b"
  swiftc -O "$SCRIPT_DIR/metal-bench-7b.swift" -o "$METAL_BIN"
  if [ "$SMOKE" -eq 1 ]; then
    "$METAL_BIN" --shader "$SCRIPT_DIR/shaders/e8_frontier_7b.metal" --out "$METAL_JSON" --smoke
  else
    "$METAL_BIN" --shader "$SCRIPT_DIR/shaders/e8_frontier_7b.metal" --out "$METAL_JSON"
  fi
  METAL_ARG="--metal-json $METAL_JSON"
else
  echo "[3/4] Skipping Metal GPU benchmark (non-macOS or swiftc unavailable)."
fi

# 4. Run e8-voronoi-llm Rust real-model perplexity & quantization evaluator
echo "[4/4] Running e8-voronoi-llm real-model evaluator (eval_start_offset=$EVAL_START_OFFSET)..."
E8_JSON="$OUT_DIR/e8-voronoi-results.json"
RUST_ARGS=(
  --model-dir "$MODEL_DIR"
  --tokens-json "$TOKENS_JSON"
  --seq-len "$CTX_SIZE"
  --eval-start-offset "$EVAL_START_OFFSET"
  --out "$E8_JSON"
)
if [ "$SMOKE" -eq 1 ]; then
  RUST_ARGS+=(--smoke)
else
  RUST_ARGS+=(--full)
fi
if [ -n "$MAX_LAYERS" ]; then
  RUST_ARGS+=(--max-layers "$MAX_LAYERS")
fi
if [ -n "$METAL_ARG" ]; then
  RUST_ARGS+=(--metal-json "$METAL_JSON")
fi

cargo run --release --manifest-path "$WORKSPACE_ROOT/Cargo.toml" -p e8-voronoi-llm -- "${RUST_ARGS[@]}"

# 5. Aggregate apples-to-apples comparison JSON + Markdown table
python3 - "$OUT_DIR" "$GGUF_DIR" "$E8_JSON" "$METAL_JSON" <<'PYEOF'
import json, os, pathlib, re, sys

out_dir = pathlib.Path(sys.argv[1])
gguf_dir = pathlib.Path(sys.argv[2])
e8_json_path = pathlib.Path(sys.argv[3])
metal_json_path = pathlib.Path(sys.argv[4])

e8_data = json.loads(e8_json_path.read_text(encoding="utf-8"))
metal_data = json.loads(metal_json_path.read_text(encoding="utf-8")) if metal_json_path.exists() else None
ppl_report = e8_data.get("real_model_perplexity") or {}
total_params = ppl_report.get("total_params", 0) or 1

def match_gguf(gguf_dir_path, quant):
    ql = quant.lower()
    for f in sorted(gguf_dir_path.glob("*.gguf")):
        bn = f.name.lower()
        is_imatrix = ("imatrix" in bn) or any(tag in bn for tag in (".i1-", "-i1-", "_i1_"))
        if ql == "iq2_xxs_imatrix":
            if "iq2_xxs" in bn and is_imatrix:
                return f
        else:
            if is_imatrix:
                continue
            if (
                any(pat in bn for pat in (f"-{ql}.gguf", f"_{ql}.gguf", f".{ql}.gguf", f"-{ql}-", f"_{ql}_", f"-{ql}_", f"_{ql}-"))
                or bn == f"{ql}.gguf"
            ):
                return f
    return None

quants = ["F16", "Q4_K_M", "Q3_K_M", "Q2_K", "IQ2_XXS"]
if (
    match_gguf(gguf_dir, "IQ2_XXS_IMATRIX") is not None
    or (out_dir / "llamacpp" / "ppl-IQ2_XXS_IMATRIX.log").exists()
    or (out_dir / "llamacpp" / "bench-IQ2_XXS_IMATRIX.json").exists()
):
    quants.append("IQ2_XXS_IMATRIX")

llama_rows = []
llamacpp_commit = None
for q in quants:
    gguf_file = match_gguf(gguf_dir, q)
    size_gb = (gguf_file.stat().st_size / 1e9) if gguf_file else None
    bpw_est = (gguf_file.stat().st_size * 8.0 / total_params) if gguf_file else None

    ppl_val = None
    ppl_se = None
    ppl_log = out_dir / "llamacpp" / f"ppl-{q}.log"
    if ppl_log.exists():
        txt = ppl_log.read_text(encoding="utf-8", errors="ignore")
        m = re.search(r"Final estimate:\s*PPL\s*=\s*([0-9.]+)(?:\s*\+/-\s*([0-9.]+))?", txt)
        if not m:
            matches = re.findall(r"\[(\d+)\]([0-9.]+)", txt)
            if matches:
                ppl_val = float(matches[-1][1])
        else:
            ppl_val = float(m.group(1))
            if m.group(2):
                ppl_se = float(m.group(2))

    pp512_ts = None
    tg128_ts = None
    bench_file = out_dir / "llamacpp" / f"bench-{q}.json"
    if bench_file.exists():
        try:
            bdata = json.loads(bench_file.read_text(encoding="utf-8"))
            if bdata and not llamacpp_commit:
                llamacpp_commit = bdata[0].get("build_commit")
            for row in bdata:
                if row.get("n_prompt", 0) == 512 and row.get("n_gen", 0) == 0:
                    pp512_ts = row.get("avg_ts")
                elif row.get("n_prompt", 0) == 0 and row.get("n_gen", 0) == 128:
                    tg128_ts = row.get("avg_ts")
        except Exception:
            pass

    llama_rows.append({
        "engine": "llama.cpp",
        "method": q,
        "uses_imatrix": q.endswith("_IMATRIX"),
        "gguf_file": gguf_file.name if gguf_file else None,
        "model_size_gb": round(size_gb, 4) if size_gb is not None else None,
        "effective_bpw_est": round(bpw_est, 4) if bpw_est is not None else None,
        "perplexity": ppl_val,
        "perplexity_se": ppl_se,
        "pp512_tok_s": pp512_ts,
        "tg128_tok_s": tg128_ts,
    })

e8_rows = []
for m in ppl_report.get("methods", []):
    e8_rows.append({
        "engine": "e8-voronoi-llm",
        "method": m["method"],
        "family": m["family"],
        "bpw_effective": m["bpw_effective"],
        "resident_weight_memory_gb": m["resident_weight_memory_gb"],
        "fully_quantized_model_gb": m["fully_quantized_model_gb"],
        "weight_sqnr_db": m["weight_sqnr_db"],
        "perplexity": m["perplexity"],
        "delta_perplexity_vs_bf16": m["delta_perplexity_vs_bf16"],
        "logit_kl_vs_bf16": m["logit_kl_vs_bf16"],
        "top1_agreement_vs_bf16": m["top1_agreement_vs_bf16"],
    })

comparison = {
    "schema": "work.e8_vs_llamacpp_comparison.v1",
    "model_id": ppl_report.get("model_id"),
    "architecture": ppl_report.get("architecture"),
    "layers_evaluated": ppl_report.get("num_hidden_layers_evaluated"),
    "layers_total": ppl_report.get("num_hidden_layers_total"),
    "corpus_name": ppl_report.get("corpus_name"),
    "total_tokens": ppl_report.get("total_tokens"),
    "eval_start_offset": ppl_report.get("eval_start_offset"),
    "total_predictions": ppl_report.get("total_predictions"),
    "llamacpp_commit": llamacpp_commit,
    "llamacpp": llama_rows,
    "e8_voronoi_llm": e8_rows,
    "metal_gpu_kernels": metal_data.get("kernels", []) if metal_data else [],
}

(out_dir / "comparison.json").write_text(json.dumps(comparison, indent=2) + "\n", encoding="utf-8")

def fmt(v, prec=4):
    if v is None:
        return "—"
    if isinstance(v, float):
        return f"{v:.{prec}f}"
    return str(v)

lines = [
    f"# E8 Voronoi / LUT vs llama.cpp Comparison ({comparison['model_id'] or 'unknown-model'})",
    "",
    f"- **Corpus**: `{comparison['corpus_name']}` ({comparison['total_tokens']} tokens, eval_start_offset={comparison['eval_start_offset']}, {comparison['total_predictions']} predictions)",
    f"- **Layers Evaluated**: {comparison['layers_evaluated']} / {comparison['layers_total']}",
    "",
    "## 1. Perplexity & Weight Footprint (Real Checkpoint Weights)",
    "",
    "| Engine | Method | Eff. bpw | Weight GB (Linear+BF16 Emb) | Quantized Model GB | Weight SQNR (dB) | Perplexity | KL vs BF16 | Top-1 vs BF16 |",
    "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
]
for r in e8_rows:
    lines.append(
        f"| e8-voronoi-llm | `{r['method']}` | {fmt(r['bpw_effective'], 4)} | {fmt(r['resident_weight_memory_gb'], 3)} | {fmt(r['fully_quantized_model_gb'], 3)} | {fmt(r['weight_sqnr_db'], 2)} | {fmt(r['perplexity'], 4)} | {fmt(r['logit_kl_vs_bf16'], 5)} | {fmt(r['top1_agreement_vs_bf16'], 4)} |"
    )
lines += [
    "",
    "### llama.cpp GGUF Reference (`llama-perplexity` & `llama-bench`)",
    "",
    "| Engine | GGUF Quant | GGUF Size (GB) | Est. bpw | Perplexity | Prefill `pp512` (tok/s) | Decode `tg128` (tok/s) |",
    "| --- | --- | ---: | ---: | ---: | ---: | ---: |",
]
for r in llama_rows:
    lines.append(
        f"| llama.cpp | `{r['method']}` | {fmt(r['model_size_gb'], 3)} | {fmt(r['effective_bpw_est'], 3)} | {fmt(r['perplexity'], 4)} | {fmt(r['pp512_tok_s'], 2)} | {fmt(r['tg128_tok_s'], 2)} |"
    )

if metal_data and metal_data.get("kernels"):
    lines += [
        "",
        f"## 2. Apple Silicon Metal 3 Linear-Layer Kernel Benchmarks ({metal_data.get('gpu_device_name', 'Metal GPU')})",
        "",
        "_Note: standalone linear-layer matrix timings (`M=1` decode and `M=4`/`M=16` batched GEMM); does not include attention KV-cache overhead._",
        "",
        "| Shape | Batch M | Kernel | bpw | us / batch | us / tok | Eff. GB/s | GFLOP/s | Proj. Linear tok/s | Max Err vs CPU |",
        "| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for k in metal_data["kernels"]:
        lines.append(
            f"| `{k['shape_id']}` ({k['rows']}x{k['cols']}) | {k.get('batch_m', 1)} | `{k['kernel']}` | {fmt(k['bpw_effective'], 4)} | {fmt(k['gpu_us_per_matvec'], 2)} | {fmt(k.get('gpu_us_per_token', k['gpu_us_per_matvec']), 2)} | {fmt(k['gpu_effective_gb_s'], 2)} | {fmt(k['gpu_gflop_s'], 1)} | {fmt(k['projected_linear_only_tok_s'], 2)} | {k['max_abs_err_vs_cpu']:.2e} |"
        )

(out_dir / "comparison.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
print(f"Wrote {out_dir / 'comparison.json'} and {out_dir / 'comparison.md'}")
PYEOF
