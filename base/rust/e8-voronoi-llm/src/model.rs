//! Real sharded BF16/F16/F32 HuggingFace safetensors transformer loader and layer-by-layer
//! quantized perplexity evaluator (`SmolLM3-3B`, `Qwen2.5-7B`, `Llama-3-8B`, and synthetic tests).
//!
//! Streams one transformer layer from safetensors at a time, quantizes all 7 linear projections
//! across matched bit-width baselines (`bf16`, `q2_k`, `q2_k_wht`, `iq2_xxs_proxy`,
//! `e8_2bit_voronoi_wht`, `e8_2bit_lut_wht`, `e8_3bit_voronoi_wht`, `q4_k`, `e8_4bit_voronoi_wht`),
//! propagates hidden states through exact causal GQA attention (with optional QKV biases and
//! per-layer `no_rope_layers` support) and SwiGLU MLP, and computes exact next-token cross-entropy,
//! perplexity, KL divergence vs BF16, top-1/top-5 agreement, and layer-by-layer weight SQNR/MSE/cosine.

use crate::{
    current_rss_mb, deterministic_gaussian, deterministic_rademacher, fwht_in_place_f64,
    quantize_group_e8_shell_k5, quantize_group_e8_voronoi, quantize_group_iq2_xxs,
    quantize_group_q4_k, quantize_superblock_q2_k, sha256_hex, ErrorAccumulator, E8_K5_LUT_BITS,
};
use faer::linalg::matmul::matmul as faer_matmul;
use faer::Parallelism;
use half::{bf16, f16};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufReader, Cursor, Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::time::Instant;

// =================================================================================================
// 1. CONFIG & QUANTIZATION METHOD DEFINITIONS
// =================================================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransformerConfig {
    pub architectures: Vec<String>,
    pub model_type: Option<String>,
    pub hidden_size: usize,
    pub intermediate_size: usize,
    pub num_hidden_layers: usize,
    pub num_attention_heads: usize,
    pub num_key_value_heads: usize,
    pub head_dim: usize,
    pub vocab_size: usize,
    pub rms_norm_eps: f64,
    pub rope_theta: f64,
    pub tie_word_embeddings: bool,
    /// HuggingFace SmolLM3 convention: `1` = apply RoPE on layer `l`, `0` = NoPE (skip RoPE).
    pub no_rope_layers: Option<Vec<u8>>,
    /// Optional fallback interval when `no_rope_layers` is absent (`(l + 1) % interval == 0` -> NoPE).
    pub no_rope_layer_interval: Option<usize>,
}

impl TransformerConfig {
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, String> {
        let root: serde_json::Value =
            serde_json::from_slice(bytes).map_err(|e| format!("parse config.json: {e}"))?;
        let text = root.get("text_config").unwrap_or(&root);

        let get_usize = |key: &str| -> Option<usize> {
            root.get(key)
                .or_else(|| text.get(key))
                .and_then(|v| v.as_u64())
                .map(|v| v as usize)
        };
        let get_f64 = |key: &str| -> Option<f64> {
            root.get(key)
                .or_else(|| text.get(key))
                .and_then(|v| v.as_f64())
        };
        let get_bool = |key: &str| -> Option<bool> {
            root.get(key)
                .or_else(|| text.get(key))
                .and_then(|v| v.as_bool())
        };

        let architectures: Vec<String> = root
            .get("architectures")
            .and_then(|v| v.as_array())
            .map(|arr| {
                arr.iter()
                    .filter_map(|x| x.as_str().map(|s| s.to_string()))
                    .collect()
            })
            .unwrap_or_default();
        let model_type = root
            .get("model_type")
            .and_then(|v| v.as_str())
            .map(|s| s.to_string());

        let hidden_size = get_usize("hidden_size")
            .ok_or_else(|| "config.json missing hidden_size".to_string())?;
        let intermediate_size = get_usize("intermediate_size")
            .ok_or_else(|| "config.json missing intermediate_size".to_string())?;
        let num_hidden_layers = get_usize("num_hidden_layers")
            .ok_or_else(|| "config.json missing num_hidden_layers".to_string())?;
        let num_attention_heads = get_usize("num_attention_heads")
            .ok_or_else(|| "config.json missing num_attention_heads".to_string())?;
        let num_key_value_heads = get_usize("num_key_value_heads").unwrap_or(num_attention_heads);
        let head_dim = get_usize("head_dim").unwrap_or(hidden_size / num_attention_heads.max(1));
        let vocab_size =
            get_usize("vocab_size").ok_or_else(|| "config.json missing vocab_size".to_string())?;
        let rms_norm_eps = get_f64("rms_norm_eps").unwrap_or(1e-5);
        let rope_theta = get_f64("rope_theta")
            .or_else(|| {
                root.get("rope_parameters")
                    .or_else(|| text.get("rope_parameters"))
                    .and_then(|rp| rp.get("rope_theta"))
                    .and_then(|v| v.as_f64())
            })
            .unwrap_or(10_000.0);
        let tie_word_embeddings = get_bool("tie_word_embeddings").unwrap_or(false);

        let no_rope_layers = root
            .get("no_rope_layers")
            .or_else(|| text.get("no_rope_layers"))
            .and_then(|v| v.as_array())
            .map(|arr| {
                arr.iter()
                    .map(|x| x.as_u64().unwrap_or(1) as u8)
                    .collect::<Vec<u8>>()
            });
        let no_rope_layer_interval = get_usize("no_rope_layer_interval");

        Ok(Self {
            architectures,
            model_type,
            hidden_size,
            intermediate_size,
            num_hidden_layers,
            num_attention_heads,
            num_key_value_heads,
            head_dim,
            vocab_size,
            rms_norm_eps,
            rope_theta,
            tie_word_embeddings,
            no_rope_layers,
            no_rope_layer_interval,
        })
    }

    pub fn q_dim(&self) -> usize {
        self.num_attention_heads * self.head_dim
    }

    pub fn kv_dim(&self) -> usize {
        self.num_key_value_heads * self.head_dim
    }

    /// Returns `true` if layer `layer_idx` applies rotary positional embeddings.
    pub fn layer_uses_rope(&self, layer_idx: usize) -> bool {
        if let Some(ref mask) = self.no_rope_layers {
            if let Some(&flag) = mask.get(layer_idx) {
                return flag != 0;
            }
        }
        if let Some(interval) = self.no_rope_layer_interval {
            if interval > 0 {
                return (layer_idx + 1) % interval != 0;
            }
        }
        true
    }

    pub fn no_rope_layer_count(&self, layers_evaluated: usize) -> usize {
        (0..layers_evaluated)
            .filter(|&l| !self.layer_uses_rope(l))
            .count()
    }

    pub fn linear_weights_total(&self) -> u64 {
        let d = self.hidden_size as u64;
        let q = self.q_dim() as u64;
        let kv = self.kv_dim() as u64;
        let i = self.intermediate_size as u64;
        let attn = q * d + kv * d + kv * d + d * q;
        let mlp = 3 * i * d;
        (self.num_hidden_layers as u64) * (attn + mlp)
    }

    pub fn embed_params_total(&self) -> u64 {
        let one = (self.vocab_size as u64) * (self.hidden_size as u64);
        if self.tie_word_embeddings {
            one
        } else {
            2 * one
        }
    }

    pub fn norm_and_bias_params_total(&self, has_qkv_bias: bool) -> u64 {
        let d = self.hidden_size as u64;
        let norms = (self.num_hidden_layers as u64) * 2 * d + d;
        let biases = if has_qkv_bias {
            (self.num_hidden_layers as u64) * ((self.q_dim() + 2 * self.kv_dim()) as u64)
        } else {
            0
        };
        norms + biases
    }

    pub fn total_params(&self, has_qkv_bias: bool) -> u64 {
        self.linear_weights_total()
            + self.embed_params_total()
            + self.norm_and_bias_params_total(has_qkv_bias)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum EvalQuantMethod {
    Bf16,
    Q2K,
    Q2KWht,
    Iq2XxsProxy,
    E8_2BitVoronoiWht,
    E8_2BitLutWht,
    E8_3BitVoronoiWht,
    Q4K,
    E8_4BitVoronoiWht,
}

impl EvalQuantMethod {
    pub fn all() -> Vec<Self> {
        vec![
            Self::Bf16,
            Self::Q2K,
            Self::Q2KWht,
            Self::Iq2XxsProxy,
            Self::E8_2BitVoronoiWht,
            Self::E8_2BitLutWht,
            Self::E8_3BitVoronoiWht,
            Self::Q4K,
            Self::E8_4BitVoronoiWht,
        ]
    }

    pub fn from_name(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "bf16" => Ok(Self::Bf16),
            "q2_k" | "q2_k_proxy" => Ok(Self::Q2K),
            "q2_k_wht" | "q2_k_wht_proxy" => Ok(Self::Q2KWht),
            "iq2_xxs_proxy" | "iq2_xxs" => Ok(Self::Iq2XxsProxy),
            "e8_2bit_voronoi_wht" => Ok(Self::E8_2BitVoronoiWht),
            "e8_2bit_lut_wht" => Ok(Self::E8_2BitLutWht),
            "e8_3bit_voronoi_wht" => Ok(Self::E8_3BitVoronoiWht),
            "q4_k" | "q4_k_m" | "q4_k_proxy" => Ok(Self::Q4K),
            "e8_4bit_voronoi_wht" => Ok(Self::E8_4BitVoronoiWht),
            other => Err(format!("unknown quantization method: {other}")),
        }
    }

    pub fn id(self) -> &'static str {
        match self {
            Self::Bf16 => "bf16",
            Self::Q2K => "q2_k",
            Self::Q2KWht => "q2_k_wht",
            Self::Iq2XxsProxy => "iq2_xxs_proxy",
            Self::E8_2BitVoronoiWht => "e8_2bit_voronoi_wht",
            Self::E8_2BitLutWht => "e8_2bit_lut_wht",
            Self::E8_3BitVoronoiWht => "e8_3bit_voronoi_wht",
            Self::Q4K => "q4_k",
            Self::E8_4BitVoronoiWht => "e8_4bit_voronoi_wht",
        }
    }

    pub fn family(self) -> &'static str {
        match self {
            Self::Bf16 => "bf16_reference",
            Self::Q2K => "2bit_scalar",
            Self::Q2KWht => "2bit_scalar_wht",
            Self::Iq2XxsProxy => "2bit_scalar",
            Self::E8_2BitVoronoiWht => "2bit_e8_voronoi",
            Self::E8_2BitLutWht => "2bit_e8_lut",
            Self::E8_3BitVoronoiWht => "3bit_e8_voronoi",
            Self::Q4K => "4bit_scalar",
            Self::E8_4BitVoronoiWht => "4bit_e8_voronoi",
        }
    }

    pub fn uses_wht(self) -> bool {
        matches!(
            self,
            Self::Q2KWht
                | Self::E8_2BitVoronoiWht
                | Self::E8_2BitLutWht
                | Self::E8_3BitVoronoiWht
                | Self::E8_4BitVoronoiWht
        )
    }

    pub fn zero_lut(self) -> bool {
        !matches!(self, Self::E8_2BitLutWht)
    }

    /// Exact effective bits per linear weight, including amortized K=5 LUT overhead for `e8_2bit_lut_wht`.
    pub fn bpw_effective(self, total_linear_weights: u64) -> f64 {
        match self {
            Self::Bf16 => 16.0,
            Self::Q2K | Self::Q2KWht => 2.625,
            Self::Iq2XxsProxy => 2.0625,
            Self::E8_2BitVoronoiWht => 2.25,
            Self::E8_2BitLutWht => {
                2.25 + E8_K5_LUT_BITS / (total_linear_weights.max(1) as f64)
            }
            Self::E8_3BitVoronoiWht => 3.25,
            Self::Q4K => 4.5,
            Self::E8_4BitVoronoiWht => 4.25,
        }
    }

    /// Resident full-model weight memory (GB) when linear layers use `bpw` and embeddings/norms stay BF16.
    pub fn resident_weight_memory_gb(
        self,
        cfg: &TransformerConfig,
        has_qkv_bias: bool,
    ) -> f64 {
        let lin_w = cfg.linear_weights_total();
        let bpw = self.bpw_effective(lin_w);
        let lin_bytes = (lin_w as f64) * bpw / 8.0;
        let emb_bytes = (cfg.embed_params_total() as f64) * 2.0;
        let norm_bytes = (cfg.norm_and_bias_params_total(has_qkv_bias) as f64) * 2.0;
        (lin_bytes + emb_bytes + norm_bytes) / 1e9
    }

    /// Projected full-model weight memory (GB) if embeddings/lm_head are also quantized at `min(bpw, 4.5)`.
    pub fn fully_quantized_model_gb(
        self,
        cfg: &TransformerConfig,
        has_qkv_bias: bool,
    ) -> f64 {
        let lin_w = cfg.linear_weights_total();
        let bpw = self.bpw_effective(lin_w);
        let emb_bpw = if self == Self::Bf16 {
            16.0
        } else {
            bpw.min(4.5)
        };
        let lin_bytes = (lin_w as f64) * bpw / 8.0;
        let emb_bytes = (cfg.embed_params_total() as f64) * emb_bpw / 8.0;
        let norm_bytes = (cfg.norm_and_bias_params_total(has_qkv_bias) as f64) * 2.0;
        (lin_bytes + emb_bytes + norm_bytes) / 1e9
    }
}

// =================================================================================================
// 2. SHARDED & SINGLE-FILE SAFETENSORS LOADER (ZERO UNSAFE, LAZY SHARD READS)
// =================================================================================================

#[derive(Debug, Clone, Deserialize)]
struct ShardIndexJson {
    weight_map: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Deserialize)]
struct TensorHeaderMeta {
    dtype: String,
    shape: Vec<usize>,
    data_offsets: [u64; 2],
}

#[derive(Debug, Clone)]
struct ParsedShardHeader {
    data_base: u64,
    tensors: BTreeMap<String, TensorHeaderMeta>,
}

enum ShardBacking {
    Directory(PathBuf),
    InMemory(BTreeMap<String, Vec<u8>>),
}

/// Compact 2D weight matrix keeping BF16/F16 tensors at 2 bytes/param for lean LM-head memory.
#[derive(Debug, Clone)]
pub enum CompactWeightMatrix {
    Bf16 {
        rows: usize,
        cols: usize,
        data: Vec<u16>,
    },
    F16 {
        rows: usize,
        cols: usize,
        data: Vec<u16>,
    },
    F32 {
        rows: usize,
        cols: usize,
        data: Vec<f32>,
    },
}

impl CompactWeightMatrix {
    pub fn rows(&self) -> usize {
        match self {
            Self::Bf16 { rows, .. } | Self::F16 { rows, .. } | Self::F32 { rows, .. } => *rows,
        }
    }

    pub fn cols(&self) -> usize {
        match self {
            Self::Bf16 { cols, .. } | Self::F16 { cols, .. } | Self::F32 { cols, .. } => *cols,
        }
    }

    pub fn matvec_f32(&self, x: &[f32]) -> Vec<f32> {
        let rows = self.rows();
        let cols = self.cols();
        debug_assert_eq!(x.len(), cols);
        match self {
            Self::Bf16 { data, .. } => {
                let compute_row = |r: usize| -> f32 {
                    let row = &data[r * cols..(r + 1) * cols];
                    let chunks = cols / 8;
                    let mut s0 = 0.0_f32;
                    let mut s1 = 0.0_f32;
                    let mut s2 = 0.0_f32;
                    let mut s3 = 0.0_f32;
                    let mut s4 = 0.0_f32;
                    let mut s5 = 0.0_f32;
                    let mut s6 = 0.0_f32;
                    let mut s7 = 0.0_f32;
                    for k in 0..chunks {
                        let i = k * 8;
                        s0 += f32::from_bits((row[i] as u32) << 16) * x[i];
                        s1 += f32::from_bits((row[i + 1] as u32) << 16) * x[i + 1];
                        s2 += f32::from_bits((row[i + 2] as u32) << 16) * x[i + 2];
                        s3 += f32::from_bits((row[i + 3] as u32) << 16) * x[i + 3];
                        s4 += f32::from_bits((row[i + 4] as u32) << 16) * x[i + 4];
                        s5 += f32::from_bits((row[i + 5] as u32) << 16) * x[i + 5];
                        s6 += f32::from_bits((row[i + 6] as u32) << 16) * x[i + 6];
                        s7 += f32::from_bits((row[i + 7] as u32) << 16) * x[i + 7];
                    }
                    let mut acc = (s0 + s1) + (s2 + s3) + (s4 + s5) + (s6 + s7);
                    for c in (chunks * 8)..cols {
                        acc += f32::from_bits((row[c] as u32) << 16) * x[c];
                    }
                    acc
                };
                if rows * cols >= 65_536 {
                    (0..rows).into_par_iter().map(compute_row).collect()
                } else {
                    (0..rows).map(compute_row).collect()
                }
            }
            Self::F16 { data, .. } => {
                let compute_row = |r: usize| -> f32 {
                    let row = &data[r * cols..(r + 1) * cols];
                    let chunks = cols / 8;
                    let mut s0 = 0.0_f32;
                    let mut s1 = 0.0_f32;
                    let mut s2 = 0.0_f32;
                    let mut s3 = 0.0_f32;
                    let mut s4 = 0.0_f32;
                    let mut s5 = 0.0_f32;
                    let mut s6 = 0.0_f32;
                    let mut s7 = 0.0_f32;
                    for k in 0..chunks {
                        let i = k * 8;
                        s0 += f16::from_bits(row[i]).to_f32() * x[i];
                        s1 += f16::from_bits(row[i + 1]).to_f32() * x[i + 1];
                        s2 += f16::from_bits(row[i + 2]).to_f32() * x[i + 2];
                        s3 += f16::from_bits(row[i + 3]).to_f32() * x[i + 3];
                        s4 += f16::from_bits(row[i + 4]).to_f32() * x[i + 4];
                        s5 += f16::from_bits(row[i + 5]).to_f32() * x[i + 5];
                        s6 += f16::from_bits(row[i + 6]).to_f32() * x[i + 6];
                        s7 += f16::from_bits(row[i + 7]).to_f32() * x[i + 7];
                    }
                    let mut acc = (s0 + s1) + (s2 + s3) + (s4 + s5) + (s6 + s7);
                    for c in (chunks * 8)..cols {
                        acc += f16::from_bits(row[c]).to_f32() * x[c];
                    }
                    acc
                };
                if rows * cols >= 65_536 {
                    (0..rows).into_par_iter().map(compute_row).collect()
                } else {
                    (0..rows).map(compute_row).collect()
                }
            }
            Self::F32 { data, .. } => {
                let compute_row = |r: usize| -> f32 {
                    dot_f32(&data[r * cols..(r + 1) * cols], x)
                };
                if rows * cols >= 65_536 {
                    (0..rows).into_par_iter().map(compute_row).collect()
                } else {
                    (0..rows).map(compute_row).collect()
                }
            }
        }
    }

    /// Batched matvec over `n_vec` contiguous input vectors (`x_flat` of length `n_vec * cols`),
    /// decoding BF16/F16 vocab strips (`2048` rows) into a single reusable `f32` buffer and
    /// multiplying via tiled `faer` GEMM directly into flat `[n_vec, rows]` output.
    pub fn matvec_batch_flat_f32(&self, x_flat: &[f32], n_vec: usize) -> Vec<f32> {
        let rows = self.rows();
        let cols = self.cols();
        assert_eq!(x_flat.len(), n_vec * cols);
        if n_vec == 0 || rows == 0 {
            return vec![0.0_f32; n_vec * rows];
        }
        let mut out_flat = vec![0.0_f32; n_vec * rows];
        let x_mat = faer::mat::from_column_major_slice(x_flat, cols, n_vec);
        let mut y_full = faer::mat::from_column_major_slice_mut(&mut out_flat, rows, n_vec);
        let par = if rows.saturating_mul(cols).saturating_mul(n_vec) >= 65_536 {
            Parallelism::Rayon(0)
        } else {
            Parallelism::None
        };

        const STRIP_ROWS: usize = 2048;
        match self {
            Self::Bf16 { data, .. } => {
                let mut strip_w = vec![0.0_f32; STRIP_ROWS.min(rows) * cols];
                let mut r0 = 0usize;
                while r0 < rows {
                    let sr = (rows - r0).min(STRIP_ROWS);
                    let src_slice = &data[r0 * cols..(r0 + sr) * cols];
                    let dst_slice = &mut strip_w[..sr * cols];
                    if sr * cols >= 65_536 {
                        dst_slice
                            .par_chunks_exact_mut(cols)
                            .zip(src_slice.par_chunks_exact(cols))
                            .for_each(|(dst_row, src_row)| {
                                for c in 0..cols {
                                    dst_row[c] = f32::from_bits((src_row[c] as u32) << 16);
                                }
                            });
                    } else {
                        for i in 0..(sr * cols) {
                            dst_slice[i] = f32::from_bits((src_slice[i] as u32) << 16);
                        }
                    }
                    let w_strip = faer::mat::from_row_major_slice(dst_slice, sr, cols);
                    faer_matmul(
                        y_full.as_mut().subrows_mut(r0, sr),
                        w_strip,
                        x_mat,
                        None,
                        1.0_f32,
                        par,
                    );
                    r0 += sr;
                }
            }
            Self::F16 { data, .. } => {
                let mut strip_w = vec![0.0_f32; STRIP_ROWS.min(rows) * cols];
                let mut r0 = 0usize;
                while r0 < rows {
                    let sr = (rows - r0).min(STRIP_ROWS);
                    let src_slice = &data[r0 * cols..(r0 + sr) * cols];
                    let dst_slice = &mut strip_w[..sr * cols];
                    if sr * cols >= 65_536 {
                        dst_slice
                            .par_chunks_exact_mut(cols)
                            .zip(src_slice.par_chunks_exact(cols))
                            .for_each(|(dst_row, src_row)| {
                                for c in 0..cols {
                                    dst_row[c] = f16::from_bits(src_row[c]).to_f32();
                                }
                            });
                    } else {
                        for i in 0..(sr * cols) {
                            dst_slice[i] = f16::from_bits(src_slice[i]).to_f32();
                        }
                    }
                    let w_strip = faer::mat::from_row_major_slice(dst_slice, sr, cols);
                    faer_matmul(
                        y_full.as_mut().subrows_mut(r0, sr),
                        w_strip,
                        x_mat,
                        None,
                        1.0_f32,
                        par,
                    );
                    r0 += sr;
                }
            }
            Self::F32 { data, .. } => {
                let w_mat = faer::mat::from_row_major_slice(data, rows, cols);
                faer_matmul(y_full.as_mut(), w_mat, x_mat, None, 1.0_f32, par);
            }
        }
        out_flat
    }

    /// Batched matvec over `xs`, using tiled `faer` GEMM strips with a reusable decode buffer.
    pub fn matvec_batch_f32(&self, xs: &[Vec<f32>]) -> Vec<Vec<f32>> {
        let rows = self.rows();
        let cols = self.cols();
        let n_vec = xs.len();
        if n_vec == 0 {
            return Vec::new();
        }
        let mut x_flat = Vec::with_capacity(n_vec * cols);
        for x in xs {
            assert_eq!(x.len(), cols);
            x_flat.extend_from_slice(x);
        }
        let out_flat = self.matvec_batch_flat_f32(&x_flat, n_vec);
        out_flat.chunks_exact(rows).map(|ch| ch.to_vec()).collect()
    }
}

#[derive(Debug, Clone)]
pub struct TransformerLayerWeights {
    pub in_norm: Vec<f32>,
    pub post_norm: Vec<f32>,
    pub q_proj: Vec<f32>,
    pub q_bias: Option<Vec<f32>>,
    pub k_proj: Vec<f32>,
    pub k_bias: Option<Vec<f32>>,
    pub v_proj: Vec<f32>,
    pub v_bias: Option<Vec<f32>>,
    pub o_proj: Vec<f32>,
    pub o_bias: Option<Vec<f32>>,
    pub gate_proj: Vec<f32>,
    pub up_proj: Vec<f32>,
    pub down_proj: Vec<f32>,
}

pub trait LayerWeightSource {
    fn model_id(&self) -> &str;
    fn source_kind(&self) -> &str;
    fn config(&self) -> &TransformerConfig;
    fn config_sha256(&self) -> Option<String>;
    fn index_sha256(&self) -> Option<String>;
    fn has_qkv_bias(&self) -> bool;
    fn load_embedding_rows(&mut self, unique_ids: &[usize]) -> Result<BTreeMap<usize, Vec<f32>>, String>;
    fn load_layer(&mut self, layer_idx: usize) -> Result<TransformerLayerWeights, String>;
    fn load_final_norm(&mut self) -> Result<Vec<f32>, String>;
    fn load_lm_head(&mut self) -> Result<CompactWeightMatrix, String>;
}

pub struct SafetensorsStore {
    model_id: String,
    source_kind: String,
    backing: ShardBacking,
    config: TransformerConfig,
    config_sha256: String,
    index_sha256: String,
    weight_map: BTreeMap<String, String>,
    header_cache: BTreeMap<String, ParsedShardHeader>,
    prefix: String,
    has_qkv_bias: bool,
}

fn sanitize_model_dir_name(model_dir: &Path) -> String {
    let comps: Vec<String> = model_dir
        .components()
        .filter_map(|c| c.as_os_str().to_str().map(|s| s.to_string()))
        .collect();
    if comps.len() >= 2 {
        format!("{}/{}", comps[comps.len() - 2], comps[comps.len() - 1])
    } else if let Some(last) = comps.last() {
        last.clone()
    } else {
        "local-checkpoint".to_string()
    }
}

fn parse_safetensors_header<R: Read + Seek>(reader: &mut R) -> Result<(ParsedShardHeader, Vec<u8>), String> {
    reader.seek(SeekFrom::Start(0)).map_err(|e| e.to_string())?;
    let mut len_buf = [0u8; 8];
    reader.read_exact(&mut len_buf).map_err(|e| e.to_string())?;
    let header_len = u64::from_le_bytes(len_buf);
    if header_len > 128 * 1024 * 1024 {
        return Err(format!("safetensors header exceeds 128 MB: {header_len}"));
    }
    let mut header_bytes = vec![0u8; header_len as usize];
    reader
        .read_exact(&mut header_bytes)
        .map_err(|e| e.to_string())?;
    let val: serde_json::Value =
        serde_json::from_slice(&header_bytes).map_err(|e| format!("parse safetensors header: {e}"))?;
    let obj = val
        .as_object()
        .ok_or_else(|| "safetensors header root is not an object".to_string())?;
    let mut tensors = BTreeMap::new();
    for (k, v) in obj {
        if k == "__metadata__" {
            continue;
        }
        let meta: TensorHeaderMeta = serde_json::from_value(v.clone())
            .map_err(|e| format!("parse tensor meta {k}: {e}"))?;
        tensors.insert(k.clone(), meta);
    }
    Ok((
        ParsedShardHeader {
            data_base: 8 + header_len,
            tensors,
        },
        header_bytes,
    ))
}

fn decode_bytes_to_f32(raw: &[u8], dtype: &str) -> Result<Vec<f32>, String> {
    match dtype {
        "BF16" => {
            let mut out = Vec::with_capacity(raw.len() / 2);
            for ch in raw.chunks_exact(2) {
                let bits = u16::from_le_bytes([ch[0], ch[1]]);
                out.push(bf16::from_bits(bits).to_f32());
            }
            Ok(out)
        }
        "F16" => {
            let mut out = Vec::with_capacity(raw.len() / 2);
            for ch in raw.chunks_exact(2) {
                let bits = u16::from_le_bytes([ch[0], ch[1]]);
                out.push(f16::from_bits(bits).to_f32());
            }
            Ok(out)
        }
        "F32" => {
            let mut out = Vec::with_capacity(raw.len() / 4);
            for ch in raw.chunks_exact(4) {
                let bits = u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]);
                out.push(f32::from_bits(bits));
            }
            Ok(out)
        }
        other => Err(format!("unsupported safetensors dtype {other}")),
    }
}

fn dtype_elem_bytes(dtype: &str) -> Result<usize, String> {
    match dtype {
        "BF16" | "F16" => Ok(2),
        "F32" => Ok(4),
        other => Err(format!("unsupported safetensors dtype {other}")),
    }
}

impl SafetensorsStore {
    pub fn open_dir(model_dir: &Path) -> Result<Self, String> {
        let cfg_bytes = std::fs::read(model_dir.join("config.json"))
            .map_err(|e| format!("read config.json: {e}"))?;
        let config_sha256 = sha256_hex(&cfg_bytes);
        let config = TransformerConfig::from_json_bytes(&cfg_bytes)?;

        let index_path = model_dir.join("model.safetensors.index.json");
        let mut header_cache = BTreeMap::new();
        let (index_sha256, weight_map) = if index_path.exists() {
            let idx_bytes = std::fs::read(&index_path)
                .map_err(|e| format!("read model.safetensors.index.json: {e}"))?;
            let sha = sha256_hex(&idx_bytes);
            let parsed: ShardIndexJson = serde_json::from_slice(&idx_bytes)
                .map_err(|e| format!("parse model.safetensors.index.json: {e}"))?;
            (sha, parsed.weight_map)
        } else {
            let single = model_dir.join("model.safetensors");
            if !single.exists() {
                return Err(
                    "neither model.safetensors.index.json nor model.safetensors found".into(),
                );
            }
            let mut f = BufReader::new(File::open(&single).map_err(|e| e.to_string())?);
            let (parsed_hdr, hbytes) = parse_safetensors_header(&mut f)?;
            let sha = sha256_hex(&hbytes);
            let mut map = BTreeMap::new();
            for name in parsed_hdr.tensors.keys() {
                map.insert(name.clone(), "model.safetensors".to_string());
            }
            header_cache.insert("model.safetensors".to_string(), parsed_hdr);
            (sha, map)
        };

        let prefix = Self::detect_prefix(&weight_map);
        let has_qkv_bias = weight_map.contains_key(&format!("{prefix}layers.0.self_attn.q_proj.bias"));

        Ok(Self {
            model_id: sanitize_model_dir_name(model_dir),
            source_kind: "real_safetensors_checkpoint".to_string(),
            backing: ShardBacking::Directory(model_dir.to_path_buf()),
            config,
            config_sha256,
            index_sha256,
            weight_map,
            header_cache,
            prefix,
            has_qkv_bias,
        })
    }

    /// Construct a virtual sharded/single safetensors checkpoint strictly in memory (for unit tests).
    pub fn from_in_memory(
        model_id: &str,
        config_bytes: &[u8],
        index_bytes: Option<&[u8]>,
        shards: BTreeMap<String, Vec<u8>>,
    ) -> Result<Self, String> {
        let config_sha256 = sha256_hex(config_bytes);
        let config = TransformerConfig::from_json_bytes(config_bytes)?;
        let mut header_cache = BTreeMap::new();

        let (index_sha256, weight_map) = if let Some(idx_b) = index_bytes {
            let sha = sha256_hex(idx_b);
            let parsed: ShardIndexJson =
                serde_json::from_slice(idx_b).map_err(|e| format!("parse index: {e}"))?;
            (sha, parsed.weight_map)
        } else {
            let single = shards
                .get("model.safetensors")
                .ok_or_else(|| "missing in-memory model.safetensors".to_string())?;
            let mut cursor = Cursor::new(single.as_slice());
            let (parsed_hdr, hbytes) = parse_safetensors_header(&mut cursor)?;
            let sha = sha256_hex(&hbytes);
            let mut map = BTreeMap::new();
            for name in parsed_hdr.tensors.keys() {
                map.insert(name.clone(), "model.safetensors".to_string());
            }
            header_cache.insert("model.safetensors".to_string(), parsed_hdr);
            (sha, map)
        };

        let prefix = Self::detect_prefix(&weight_map);
        let has_qkv_bias = weight_map.contains_key(&format!("{prefix}layers.0.self_attn.q_proj.bias"));

        Ok(Self {
            model_id: model_id.to_string(),
            source_kind: "in_memory_safetensors_test".to_string(),
            backing: ShardBacking::InMemory(shards),
            config,
            config_sha256,
            index_sha256,
            weight_map,
            header_cache,
            prefix,
            has_qkv_bias,
        })
    }

    fn detect_prefix(weight_map: &BTreeMap<String, String>) -> String {
        if weight_map.contains_key("model.language_model.layers.0.self_attn.q_proj.weight") {
            "model.language_model.".to_string()
        } else {
            "model.".to_string()
        }
    }

    pub fn has_tensor(&self, name: &str) -> bool {
        self.weight_map.contains_key(name)
    }

    fn ensure_shard_header(&mut self, shard_file: &str) -> Result<ParsedShardHeader, String> {
        if let Some(hdr) = self.header_cache.get(shard_file) {
            return Ok(hdr.clone());
        }
        let hdr = match &self.backing {
            ShardBacking::Directory(dir) => {
                let path = dir.join(shard_file);
                let mut f = BufReader::new(
                    File::open(&path).map_err(|e| format!("open shard {shard_file}: {e}"))?,
                );
                parse_safetensors_header(&mut f)?.0
            }
            ShardBacking::InMemory(map) => {
                let bytes = map
                    .get(shard_file)
                    .ok_or_else(|| format!("missing in-memory shard {shard_file}"))?;
                let mut cursor = Cursor::new(bytes.as_slice());
                parse_safetensors_header(&mut cursor)?.0
            }
        };
        self.header_cache.insert(shard_file.to_string(), hdr.clone());
        Ok(hdr)
    }

    fn read_raw_slice(&self, shard_file: &str, offset: u64, len: usize) -> Result<Vec<u8>, String> {
        let mut buf = vec![0u8; len];
        match &self.backing {
            ShardBacking::Directory(dir) => {
                let path = dir.join(shard_file);
                let mut f = BufReader::new(
                    File::open(&path).map_err(|e| format!("open shard {shard_file}: {e}"))?,
                );
                f.seek(SeekFrom::Start(offset)).map_err(|e| e.to_string())?;
                f.read_exact(&mut buf).map_err(|e| e.to_string())?;
            }
            ShardBacking::InMemory(map) => {
                let bytes = map
                    .get(shard_file)
                    .ok_or_else(|| format!("missing in-memory shard {shard_file}"))?;
                let start = offset as usize;
                let end = start + len;
                if end > bytes.len() {
                    return Err(format!("slice out of bounds in shard {shard_file}"));
                }
                buf.copy_from_slice(&bytes[start..end]);
            }
        }
        Ok(buf)
    }

    pub fn read_tensor_f32(&mut self, name: &str) -> Result<Vec<f32>, String> {
        let shard_file = self
            .weight_map
            .get(name)
            .ok_or_else(|| format!("tensor {name} not in weight_map"))?
            .clone();
        let hdr = self.ensure_shard_header(&shard_file)?;
        let meta = hdr
            .tensors
            .get(name)
            .ok_or_else(|| format!("tensor {name} missing from shard {shard_file} header"))?;
        let byte_len = (meta.data_offsets[1] - meta.data_offsets[0]) as usize;
        let offset = hdr.data_base + meta.data_offsets[0];
        let raw = self.read_raw_slice(&shard_file, offset, byte_len)?;
        decode_bytes_to_f32(&raw, &meta.dtype)
    }

    fn read_optional_tensor_f32(&mut self, name: &str) -> Result<Option<Vec<f32>>, String> {
        if self.has_tensor(name) {
            Ok(Some(self.read_tensor_f32(name)?))
        } else {
            Ok(None)
        }
    }

    fn read_compact_2d(&mut self, name: &str) -> Result<CompactWeightMatrix, String> {
        let shard_file = self
            .weight_map
            .get(name)
            .ok_or_else(|| format!("tensor {name} not in weight_map"))?
            .clone();
        let hdr = self.ensure_shard_header(&shard_file)?;
        let meta = hdr
            .tensors
            .get(name)
            .ok_or_else(|| format!("tensor {name} missing from shard {shard_file} header"))?
            .clone();
        if meta.shape.len() != 2 {
            return Err(format!("expected 2D matrix for {name}, got {:?}", meta.shape));
        }
        let rows = meta.shape[0];
        let cols = meta.shape[1];
        let byte_len = (meta.data_offsets[1] - meta.data_offsets[0]) as usize;
        let offset = hdr.data_base + meta.data_offsets[0];
        let raw = self.read_raw_slice(&shard_file, offset, byte_len)?;
        match meta.dtype.as_str() {
            "BF16" => {
                let mut data = Vec::with_capacity(rows * cols);
                for ch in raw.chunks_exact(2) {
                    data.push(u16::from_le_bytes([ch[0], ch[1]]));
                }
                Ok(CompactWeightMatrix::Bf16 { rows, cols, data })
            }
            "F16" => {
                let mut data = Vec::with_capacity(rows * cols);
                for ch in raw.chunks_exact(2) {
                    data.push(u16::from_le_bytes([ch[0], ch[1]]));
                }
                Ok(CompactWeightMatrix::F16 { rows, cols, data })
            }
            "F32" => {
                let mut data = Vec::with_capacity(rows * cols);
                for ch in raw.chunks_exact(4) {
                    data.push(f32::from_bits(u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]])));
                }
                Ok(CompactWeightMatrix::F32 { rows, cols, data })
            }
            other => Err(format!("unsupported dtype {other} for {name}")),
        }
    }
}

impl LayerWeightSource for SafetensorsStore {
    fn model_id(&self) -> &str {
        &self.model_id
    }

    fn source_kind(&self) -> &str {
        &self.source_kind
    }

    fn config(&self) -> &TransformerConfig {
        &self.config
    }

    fn config_sha256(&self) -> Option<String> {
        Some(self.config_sha256.clone())
    }

    fn index_sha256(&self) -> Option<String> {
        Some(self.index_sha256.clone())
    }

    fn has_qkv_bias(&self) -> bool {
        self.has_qkv_bias
    }

    fn load_embedding_rows(&mut self, unique_ids: &[usize]) -> Result<BTreeMap<usize, Vec<f32>>, String> {
        let name = format!("{}embed_tokens.weight", self.prefix);
        let shard_file = self
            .weight_map
            .get(&name)
            .ok_or_else(|| format!("tensor {name} not in weight_map"))?
            .clone();
        let hdr = self.ensure_shard_header(&shard_file)?;
        let meta = hdr
            .tensors
            .get(&name)
            .ok_or_else(|| format!("tensor {name} missing in shard header"))?
            .clone();
        if meta.shape.len() != 2 {
            return Err(format!("expected 2D embed_tokens, got {:?}", meta.shape));
        }
        let vocab = meta.shape[0];
        let hidden = meta.shape[1];
        let elem_bytes = dtype_elem_bytes(&meta.dtype)?;
        let row_bytes = hidden * elem_bytes;
        let base_off = hdr.data_base + meta.data_offsets[0];

        let mut rows_map = BTreeMap::new();
        match &self.backing {
            ShardBacking::Directory(dir) => {
                let path = dir.join(&shard_file);
                let mut f = BufReader::new(
                    File::open(&path).map_err(|e| format!("open shard {shard_file}: {e}"))?,
                );
                let mut raw = vec![0u8; row_bytes];
                for &tid in unique_ids {
                    if tid >= vocab {
                        return Err(format!("token id {tid} out of range (vocab_size={vocab})"));
                    }
                    let off = base_off + (tid as u64) * (row_bytes as u64);
                    f.seek(SeekFrom::Start(off)).map_err(|e| e.to_string())?;
                    f.read_exact(&mut raw).map_err(|e| e.to_string())?;
                    rows_map.insert(tid, decode_bytes_to_f32(&raw, &meta.dtype)?);
                }
            }
            ShardBacking::InMemory(map) => {
                let bytes = map
                    .get(&shard_file)
                    .ok_or_else(|| format!("missing in-memory shard {shard_file}"))?;
                for &tid in unique_ids {
                    if tid >= vocab {
                        return Err(format!("token id {tid} out of range (vocab_size={vocab})"));
                    }
                    let start = (base_off + (tid as u64) * (row_bytes as u64)) as usize;
                    let raw = &bytes[start..start + row_bytes];
                    rows_map.insert(tid, decode_bytes_to_f32(raw, &meta.dtype)?);
                }
            }
        }
        Ok(rows_map)
    }

    fn load_layer(&mut self, l: usize) -> Result<TransformerLayerWeights, String> {
        let p = format!("{}layers.{l}.", self.prefix);
        Ok(TransformerLayerWeights {
            in_norm: self.read_tensor_f32(&format!("{p}input_layernorm.weight"))?,
            post_norm: self.read_tensor_f32(&format!("{p}post_attention_layernorm.weight"))?,
            q_proj: self.read_tensor_f32(&format!("{p}self_attn.q_proj.weight"))?,
            q_bias: self.read_optional_tensor_f32(&format!("{p}self_attn.q_proj.bias"))?,
            k_proj: self.read_tensor_f32(&format!("{p}self_attn.k_proj.weight"))?,
            k_bias: self.read_optional_tensor_f32(&format!("{p}self_attn.k_proj.bias"))?,
            v_proj: self.read_tensor_f32(&format!("{p}self_attn.v_proj.weight"))?,
            v_bias: self.read_optional_tensor_f32(&format!("{p}self_attn.v_proj.bias"))?,
            o_proj: self.read_tensor_f32(&format!("{p}self_attn.o_proj.weight"))?,
            o_bias: self.read_optional_tensor_f32(&format!("{p}self_attn.o_proj.bias"))?,
            gate_proj: self.read_tensor_f32(&format!("{p}mlp.gate_proj.weight"))?,
            up_proj: self.read_tensor_f32(&format!("{p}mlp.up_proj.weight"))?,
            down_proj: self.read_tensor_f32(&format!("{p}mlp.down_proj.weight"))?,
        })
    }

    fn load_final_norm(&mut self) -> Result<Vec<f32>, String> {
        self.read_tensor_f32(&format!("{}norm.weight", self.prefix))
    }

    fn load_lm_head(&mut self) -> Result<CompactWeightMatrix, String> {
        if !self.config.tie_word_embeddings {
            if self.has_tensor("lm_head.weight") {
                return self.read_compact_2d("lm_head.weight");
            }
            let prefixed = format!("{}lm_head.weight", self.prefix);
            if self.has_tensor(&prefixed) {
                return self.read_compact_2d(&prefixed);
            }
        }
        self.read_compact_2d(&format!("{}embed_tokens.weight", self.prefix))
    }
}

// =================================================================================================
// 3. DETERMINISTIC SYNTHETIC TRANSFORMER (UNIT TESTS & --smoke)
// =================================================================================================

pub struct SyntheticTransformer {
    pub model_id: String,
    pub config: TransformerConfig,
    pub embed: Vec<f32>,
    pub lm_head: Option<Vec<f32>>,
    pub final_norm: Vec<f32>,
    pub layers: Vec<TransformerLayerWeights>,
    pub has_qkv_bias: bool,
}

pub fn build_synthetic_transformer(
    num_layers: usize,
    hidden_size: usize,
    intermediate_size: usize,
    num_heads: usize,
    num_kv_heads: usize,
    vocab_size: usize,
    with_qkv_bias: bool,
    tie_word_embeddings: bool,
    no_rope_layers: Option<Vec<u8>>,
) -> SyntheticTransformer {
    let head_dim = hidden_size / num_heads;
    let q_dim = num_heads * head_dim;
    let kv_dim = num_kv_heads * head_dim;
    let cfg = TransformerConfig {
        architectures: vec!["SyntheticLlamaForCausalLM".to_string()],
        model_type: Some("synthetic".to_string()),
        hidden_size,
        intermediate_size,
        num_hidden_layers: num_layers,
        num_attention_heads: num_heads,
        num_key_value_heads: num_kv_heads,
        head_dim,
        vocab_size,
        rms_norm_eps: 1e-5,
        rope_theta: 100_000.0,
        tie_word_embeddings,
        no_rope_layers,
        no_rope_layer_interval: None,
    };

    let make_mat = |len: usize, seed: usize, scale: f64| -> Vec<f32> {
        deterministic_gaussian(len, seed)
            .into_iter()
            .map(|v| bf16::from_f32((v * scale) as f32).to_f32())
            .collect()
    };

    let embed = make_mat(vocab_size * hidden_size, 11, 0.08);
    let lm_head = if tie_word_embeddings {
        None
    } else {
        Some(make_mat(vocab_size * hidden_size, 29, 0.08))
    };
    let final_norm = vec![1.0_f32; hidden_size];
    let mut layers = Vec::with_capacity(num_layers);
    for l in 0..num_layers {
        let base = 100 + l * 37;
        layers.push(TransformerLayerWeights {
            in_norm: vec![1.0_f32; hidden_size],
            post_norm: vec![1.0_f32; hidden_size],
            q_proj: make_mat(q_dim * hidden_size, base + 1, 0.06),
            q_bias: if with_qkv_bias {
                Some(make_mat(q_dim, base + 2, 0.02))
            } else {
                None
            },
            k_proj: make_mat(kv_dim * hidden_size, base + 3, 0.06),
            k_bias: if with_qkv_bias {
                Some(make_mat(kv_dim, base + 4, 0.02))
            } else {
                None
            },
            v_proj: make_mat(kv_dim * hidden_size, base + 5, 0.06),
            v_bias: if with_qkv_bias {
                Some(make_mat(kv_dim, base + 6, 0.02))
            } else {
                None
            },
            o_proj: make_mat(hidden_size * q_dim, base + 7, 0.06),
            o_bias: None,
            gate_proj: make_mat(intermediate_size * hidden_size, base + 8, 0.05),
            up_proj: make_mat(intermediate_size * hidden_size, base + 9, 0.05),
            down_proj: make_mat(hidden_size * intermediate_size, base + 10, 0.05),
        });
    }

    SyntheticTransformer {
        model_id: format!("synthetic-{num_layers}L-d{hidden_size}-i{intermediate_size}"),
        config: cfg,
        embed,
        lm_head,
        final_norm,
        layers,
        has_qkv_bias: with_qkv_bias,
    }
}

impl LayerWeightSource for SyntheticTransformer {
    fn model_id(&self) -> &str {
        &self.model_id
    }

    fn source_kind(&self) -> &str {
        "synthetic_smoke_model"
    }

    fn config(&self) -> &TransformerConfig {
        &self.config
    }

    fn config_sha256(&self) -> Option<String> {
        None
    }

    fn index_sha256(&self) -> Option<String> {
        None
    }

    fn has_qkv_bias(&self) -> bool {
        self.has_qkv_bias
    }

    fn load_embedding_rows(&mut self, unique_ids: &[usize]) -> Result<BTreeMap<usize, Vec<f32>>, String> {
        let d = self.config.hidden_size;
        let mut out = BTreeMap::new();
        for &tid in unique_ids {
            if tid >= self.config.vocab_size {
                return Err(format!("token id {tid} out of range"));
            }
            out.insert(tid, self.embed[tid * d..(tid + 1) * d].to_vec());
        }
        Ok(out)
    }

    fn load_layer(&mut self, layer_idx: usize) -> Result<TransformerLayerWeights, String> {
        self.layers
            .get(layer_idx)
            .cloned()
            .ok_or_else(|| format!("synthetic layer {layer_idx} missing"))
    }

    fn load_final_norm(&mut self) -> Result<Vec<f32>, String> {
        Ok(self.final_norm.clone())
    }

    fn load_lm_head(&mut self) -> Result<CompactWeightMatrix, String> {
        let data = self
            .lm_head
            .as_ref()
            .unwrap_or(&self.embed)
            .clone();
        Ok(CompactWeightMatrix::F32 {
            rows: self.config.vocab_size,
            cols: self.config.hidden_size,
            data,
        })
    }
}

// =================================================================================================
// 4. SAFE VECTORIZED MATH, QUANTIZATION OF LINEAR MATRICES & TRANSFORMER FORWARD PASS
// =================================================================================================

#[inline(always)]
fn dot_f32(a: &[f32], b: &[f32]) -> f32 {
    let n = a.len();
    let chunks = n / 8;
    let mut s0 = 0.0_f32;
    let mut s1 = 0.0_f32;
    let mut s2 = 0.0_f32;
    let mut s3 = 0.0_f32;
    let mut s4 = 0.0_f32;
    let mut s5 = 0.0_f32;
    let mut s6 = 0.0_f32;
    let mut s7 = 0.0_f32;
    for k in 0..chunks {
        let i = k * 8;
        s0 += a[i] * b[i];
        s1 += a[i + 1] * b[i + 1];
        s2 += a[i + 2] * b[i + 2];
        s3 += a[i + 3] * b[i + 3];
        s4 += a[i + 4] * b[i + 4];
        s5 += a[i + 5] * b[i + 5];
        s6 += a[i + 6] * b[i + 6];
        s7 += a[i + 7] * b[i + 7];
    }
    let mut sum = (s0 + s1) + (s2 + s3) + (s4 + s5) + (s6 + s7);
    for i in (chunks * 8)..n {
        sum += a[i] * b[i];
    }
    sum
}

#[inline]
fn rms_norm_into(x: &[f32], w: &[f32], eps: f32, dst: &mut [f32]) {
    let n = x.len();
    let ms = dot_f32(x, x) / (n as f32);
    let inv = 1.0_f32 / (ms + eps).sqrt();
    for i in 0..n {
        dst[i] = x[i] * inv * w[i];
    }
}

/// Contiguous batched linear projection (`Y = X W^T + bias`, stored as flat `[n_tokens, out_dim]`)
/// powered by multi-threaded `faer` SIMD GEMM (`Y_col = W * X_col`).
pub fn linear_batch_flat_f32(
    w: &[f32],
    bias: Option<&[f32]>,
    out_dim: usize,
    in_dim: usize,
    x_flat: &[f32],
    n_tokens: usize,
) -> Vec<f32> {
    assert_eq!(w.len(), out_dim * in_dim);
    assert_eq!(x_flat.len(), n_tokens * in_dim);
    if n_tokens == 0 || out_dim == 0 {
        return vec![0.0_f32; n_tokens * out_dim];
    }
    let mut y_flat = vec![0.0_f32; n_tokens * out_dim];
    let w_mat = faer::mat::from_row_major_slice(w, out_dim, in_dim);
    let x_mat = faer::mat::from_column_major_slice(x_flat, in_dim, n_tokens);
    let y_mat = faer::mat::from_column_major_slice_mut(&mut y_flat, out_dim, n_tokens);
    let par = if out_dim.saturating_mul(in_dim).saturating_mul(n_tokens) >= 65_536 {
        Parallelism::Rayon(0)
    } else {
        Parallelism::None
    };
    faer_matmul(y_mat, w_mat, x_mat, None, 1.0_f32, par);
    if let Some(b) = bias {
        assert_eq!(b.len(), out_dim);
        if n_tokens * out_dim >= 32_768 {
            y_flat.par_chunks_exact_mut(out_dim).for_each(|row| {
                for o in 0..out_dim {
                    row[o] += b[o];
                }
            });
        } else {
            for row in y_flat.chunks_exact_mut(out_dim) {
                for o in 0..out_dim {
                    row[o] += b[o];
                }
            }
        }
    }
    y_flat
}

/// Batched linear projection across a sequence of token vectors using `faer` GEMM.
pub fn linear_batch_f32(
    w: &[f32],
    bias: Option<&[f32]>,
    out_dim: usize,
    in_dim: usize,
    xs: &[Vec<f32>],
) -> Vec<Vec<f32>> {
    let seq_len = xs.len();
    if seq_len == 0 {
        return Vec::new();
    }
    let mut x_flat = Vec::with_capacity(seq_len * in_dim);
    for x in xs {
        assert_eq!(x.len(), in_dim);
        x_flat.extend_from_slice(x);
    }
    let y_flat = linear_batch_flat_f32(w, bias, out_dim, in_dim, &x_flat, seq_len);
    y_flat.chunks_exact(out_dim).map(|ch| ch.to_vec()).collect()
}

/// Precomputed RoPE cos/sin table shared across all sequences, layers, heads, and methods.
struct RopeCache {
    half: usize,
    cos: Vec<f32>,
    sin: Vec<f32>,
}

impl RopeCache {
    fn new(max_seq_len: usize, head_dim: usize, theta: f64) -> Self {
        let half = head_dim / 2;
        let inv_freqs: Vec<f64> = (0..half)
            .map(|j| theta.powf(-(2.0 * (j as f64)) / (head_dim as f64)))
            .collect();
        let mut cos = vec![0.0_f32; max_seq_len * half];
        let mut sin = vec![0.0_f32; max_seq_len * half];
        for pos in 0..max_seq_len {
            let p = pos as f64;
            let off = pos * half;
            for j in 0..half {
                let (s, c) = (p * inv_freqs[j]).sin_cos();
                sin[off + j] = s as f32;
                cos[off + j] = c as f32;
            }
        }
        Self { half, cos, sin }
    }

    #[inline]
    fn apply(&self, v: &mut [f32], n_heads: usize, head_dim: usize, pos: usize) {
        let half = self.half;
        let off = pos * half;
        let cos_row = &self.cos[off..off + half];
        let sin_row = &self.sin[off..off + half];
        for h in 0..n_heads {
            let base = h * head_dim;
            for j in 0..half {
                let c = cos_row[j];
                let s = sin_row[j];
                let x0 = v[base + j];
                let x1 = v[base + j + half];
                v[base + j] = x0 * c - x1 * s;
                v[base + j + half] = x1 * c + x0 * s;
            }
        }
    }
}

/// Apply half-split RoPE with `theta.powf` and `sin_cos` hoisted outside the head loop.
pub fn apply_rope_halfsplit(v: &mut [f32], n_heads: usize, head_dim: usize, pos: usize, theta: f64) {
    let half = head_dim / 2;
    let p = pos as f64;
    let mut cos_buf = vec![0.0_f32; half];
    let mut sin_buf = vec![0.0_f32; half];
    for j in 0..half {
        let inv_freq = theta.powf(-(2.0 * (j as f64)) / (head_dim as f64));
        let (s, c) = (p * inv_freq).sin_cos();
        sin_buf[j] = s as f32;
        cos_buf[j] = c as f32;
    }
    for h in 0..n_heads {
        let base = h * head_dim;
        for j in 0..half {
            let c = cos_buf[j];
            let s = sin_buf[j];
            let x0 = v[base + j];
            let x1 = v[base + j + half];
            v[base + j] = x0 * c - x1 * s;
            v[base + j + half] = x1 * c + x0 * s;
        }
    }
}

fn precompute_wht64_matrix_f64(w: &[f32], rows: usize, cols: usize, signs: &[f64]) -> Vec<f64> {
    assert_eq!(w.len(), rows * cols);
    assert_eq!(signs.len(), cols);
    let mut w_rot = vec![0.0_f64; rows * cols];
    let transform_row = |(r, dst_row): (usize, &mut [f64])| {
        let src_row = &w[r * cols..(r + 1) * cols];
        for c in 0..cols {
            dst_row[c] = (src_row[c] as f64) * signs[c];
        }
        for b in 0..(cols / 64) {
            fwht_in_place_f64(&mut dst_row[b * 64..(b + 1) * 64]);
        }
    };
    if rows * cols >= 16_384 {
        w_rot
            .par_chunks_exact_mut(cols)
            .enumerate()
            .for_each(transform_row);
    } else {
        w_rot
            .chunks_exact_mut(cols)
            .enumerate()
            .for_each(transform_row);
    }
    w_rot
}

struct WhtLayerCache {
    q_proj: Vec<f64>,
    k_proj: Vec<f64>,
    v_proj: Vec<f64>,
    o_proj: Vec<f64>,
    gate_proj: Vec<f64>,
    up_proj: Vec<f64>,
    down_proj: Vec<f64>,
}

impl WhtLayerCache {
    fn from_layer(src: &TransformerLayerWeights, cfg: &TransformerConfig) -> Self {
        let d = cfg.hidden_size;
        let q_dim = cfg.q_dim();
        let kv_dim = cfg.kv_dim();
        let i_dim = cfg.intermediate_size;
        let signs_d = deterministic_rademacher(d, 4242);
        let signs_q = if q_dim == d {
            signs_d.clone()
        } else {
            deterministic_rademacher(q_dim, 4242)
        };
        let signs_i = if i_dim == d {
            signs_d.clone()
        } else {
            deterministic_rademacher(i_dim, 4242)
        };
        Self {
            q_proj: precompute_wht64_matrix_f64(&src.q_proj, q_dim, d, &signs_d),
            k_proj: precompute_wht64_matrix_f64(&src.k_proj, kv_dim, d, &signs_d),
            v_proj: precompute_wht64_matrix_f64(&src.v_proj, kv_dim, d, &signs_d),
            o_proj: precompute_wht64_matrix_f64(&src.o_proj, d, q_dim, &signs_q),
            gate_proj: precompute_wht64_matrix_f64(&src.gate_proj, i_dim, d, &signs_d),
            up_proj: precompute_wht64_matrix_f64(&src.up_proj, i_dim, d, &signs_d),
            down_proj: precompute_wht64_matrix_f64(&src.down_proj, d, i_dim, &signs_i),
        }
    }
}

fn quantize_row_f64(work: &[f64], q_work: &mut [f64], method: EvalQuantMethod) {
    let cols = work.len();
    match method {
        EvalQuantMethod::Bf16 => unreachable!(),
        EvalQuantMethod::Iq2XxsProxy => {
            if cols >= 256 && cols % 256 == 0 {
                for sb in 0..(cols / 256) {
                    let off = sb * 256;
                    quantize_group_iq2_xxs(&work[off..off + 256], &mut q_work[off..off + 256]);
                }
            } else {
                quantize_group_iq2_xxs(work, q_work);
            }
        }
        EvalQuantMethod::Q2K | EvalQuantMethod::Q2KWht => {
            if cols >= 256 && cols % 256 == 0 {
                for sb in 0..(cols / 256) {
                    let off = sb * 256;
                    quantize_superblock_q2_k(&work[off..off + 256], &mut q_work[off..off + 256]);
                }
            } else {
                // Pad trailing/small test row to 256-weight superblock boundary
                let n_sb = (cols + 255) / 256;
                for sb in 0..n_sb {
                    let off = sb * 256;
                    let take = (cols - off).min(256);
                    let mut tmp_in = [0.0_f64; 256];
                    let mut tmp_out = [0.0_f64; 256];
                    tmp_in[..take].copy_from_slice(&work[off..off + take]);
                    quantize_superblock_q2_k(&tmp_in, &mut tmp_out);
                    q_work[off..off + take].copy_from_slice(&tmp_out[..take]);
                }
            }
        }
        EvalQuantMethod::E8_2BitVoronoiWht => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_voronoi(&work[off..off + 64], 2, &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        EvalQuantMethod::E8_2BitLutWht => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_shell_k5(&work[off..off + 64], &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        EvalQuantMethod::E8_3BitVoronoiWht => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_voronoi(&work[off..off + 64], 3, &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        EvalQuantMethod::Q4K => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_q4_k(&work[off..off + 64], None, &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        EvalQuantMethod::E8_4BitVoronoiWht => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_voronoi(&work[off..off + 64], 4, &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
    }
}

fn accumulate_slice_energy(w: &[f32]) -> ErrorAccumulator {
    let mut acc = ErrorAccumulator::default();
    acc.count = w.len();
    for &v in w {
        let vf = v as f64;
        let v2 = vf * vf;
        acc.sig_sq += v2;
        acc.hat_sq += v2;
        acc.dot += v2;
    }
    acc
}

fn accumulate_bf16_layer_stats(src: &TransformerLayerWeights) -> ErrorAccumulator {
    let slices: [&[f32]; 7] = [
        &src.q_proj,
        &src.k_proj,
        &src.v_proj,
        &src.o_proj,
        &src.gate_proj,
        &src.up_proj,
        &src.down_proj,
    ];
    let per_mat: Vec<ErrorAccumulator> = slices
        .par_iter()
        .map(|s| accumulate_slice_energy(s))
        .collect();
    let mut total = ErrorAccumulator::default();
    for a in &per_mat {
        total.merge(a);
    }
    total
}

fn quantize_linear_matrix_with_wht_f32(
    w: &[f32],
    precomputed_wht: Option<&[f64]>,
    rows: usize,
    cols: usize,
    method: EvalQuantMethod,
) -> (Vec<f32>, ErrorAccumulator) {
    assert_eq!(w.len(), rows * cols);
    if method == EvalQuantMethod::Bf16 {
        return (w.to_vec(), accumulate_slice_energy(w));
    }

    let uses_wht = method.uses_wht();
    let signs = if uses_wht {
        deterministic_rademacher(cols, 4242)
    } else {
        Vec::new()
    };

    let mut out = vec![0.0_f32; rows * cols];
    let row_accs: Vec<ErrorAccumulator> = if let (true, Some(w_rot)) = (uses_wht, precomputed_wht) {
        assert_eq!(w_rot.len(), rows * cols);
        let run_row = |q_work: &mut Vec<f64>, (r, out_row): (usize, &mut [f32])| {
            let rot_row = &w_rot[r * cols..(r + 1) * cols];
            quantize_row_f64(rot_row, q_work, method);
            // WHT64 + Rademacher signs is orthogonal, so MSE / SQNR / cosine in WHT domain
            // matches original domain up to Parseval (~1e-15).
            let mut acc = ErrorAccumulator::default();
            acc.add(rot_row, q_work);
            for b in 0..(cols / 64) {
                fwht_in_place_f64(&mut q_work[b * 64..(b + 1) * 64]);
            }
            for c in 0..cols {
                out_row[c] = (q_work[c] * signs[c]) as f32;
            }
            acc
        };
        if rows * cols >= 16_384 {
            out.par_chunks_exact_mut(cols)
                .enumerate()
                .map_init(|| vec![0.0_f64; cols], run_row)
                .collect()
        } else {
            let mut q_work = vec![0.0_f64; cols];
            out.chunks_exact_mut(cols)
                .enumerate()
                .map(|pair| run_row(&mut q_work, pair))
                .collect()
        }
    } else {
        let run_row =
            |(work, q_work): &mut (Vec<f64>, Vec<f64>), (r, out_row): (usize, &mut [f32])| {
                let src_row = &w[r * cols..(r + 1) * cols];
                if uses_wht {
                    for c in 0..cols {
                        work[c] = (src_row[c] as f64) * signs[c];
                    }
                    for b in 0..(cols / 64) {
                        fwht_in_place_f64(&mut work[b * 64..(b + 1) * 64]);
                    }
                } else {
                    for c in 0..cols {
                        work[c] = src_row[c] as f64;
                    }
                }
                quantize_row_f64(work, q_work, method);
                let mut acc = ErrorAccumulator::default();
                acc.add(work, q_work);
                if uses_wht {
                    for b in 0..(cols / 64) {
                        fwht_in_place_f64(&mut q_work[b * 64..(b + 1) * 64]);
                    }
                    for c in 0..cols {
                        out_row[c] = (q_work[c] * signs[c]) as f32;
                    }
                } else {
                    for c in 0..cols {
                        out_row[c] = q_work[c] as f32;
                    }
                }
                acc
            };
        if rows * cols >= 16_384 {
            out.par_chunks_exact_mut(cols)
                .enumerate()
                .map_init(|| (vec![0.0_f64; cols], vec![0.0_f64; cols]), run_row)
                .collect()
        } else {
            let mut scratch = (vec![0.0_f64; cols], vec![0.0_f64; cols]);
            out.chunks_exact_mut(cols)
                .enumerate()
                .map(|pair| run_row(&mut scratch, pair))
                .collect()
        }
    };

    let mut total_acc = ErrorAccumulator::default();
    for acc in &row_accs {
        total_acc.merge(acc);
    }
    (out, total_acc)
}

/// Quantize a `[rows, cols]` weight matrix under `method`, returning the reconstructed `f32` matrix
/// in the original basis plus its exact `ErrorAccumulator` (MSE / SQNR / cosine / rel-L2).
pub fn quantize_linear_matrix_f32(
    w: &[f32],
    rows: usize,
    cols: usize,
    method: EvalQuantMethod,
) -> (Vec<f32>, ErrorAccumulator) {
    quantize_linear_matrix_with_wht_f32(w, None, rows, cols, method)
}

fn quantize_layer_with_wht(
    src: &TransformerLayerWeights,
    wht_cache: Option<&WhtLayerCache>,
    cfg: &TransformerConfig,
    method: EvalQuantMethod,
) -> (TransformerLayerWeights, ErrorAccumulator) {
    let d = cfg.hidden_size;
    let q_dim = cfg.q_dim();
    let kv_dim = cfg.kv_dim();
    let i_dim = cfg.intermediate_size;

    let (q_proj, a_q) = quantize_linear_matrix_with_wht_f32(
        &src.q_proj,
        wht_cache.map(|c| c.q_proj.as_slice()),
        q_dim,
        d,
        method,
    );
    let (k_proj, a_k) = quantize_linear_matrix_with_wht_f32(
        &src.k_proj,
        wht_cache.map(|c| c.k_proj.as_slice()),
        kv_dim,
        d,
        method,
    );
    let (v_proj, a_v) = quantize_linear_matrix_with_wht_f32(
        &src.v_proj,
        wht_cache.map(|c| c.v_proj.as_slice()),
        kv_dim,
        d,
        method,
    );
    let (o_proj, a_o) = quantize_linear_matrix_with_wht_f32(
        &src.o_proj,
        wht_cache.map(|c| c.o_proj.as_slice()),
        d,
        q_dim,
        method,
    );
    let (gate_proj, a_g) = quantize_linear_matrix_with_wht_f32(
        &src.gate_proj,
        wht_cache.map(|c| c.gate_proj.as_slice()),
        i_dim,
        d,
        method,
    );
    let (up_proj, a_u) = quantize_linear_matrix_with_wht_f32(
        &src.up_proj,
        wht_cache.map(|c| c.up_proj.as_slice()),
        i_dim,
        d,
        method,
    );
    let (down_proj, a_d) = quantize_linear_matrix_with_wht_f32(
        &src.down_proj,
        wht_cache.map(|c| c.down_proj.as_slice()),
        d,
        i_dim,
        method,
    );

    let mut acc = ErrorAccumulator::default();
    for a in [&a_q, &a_k, &a_v, &a_o, &a_g, &a_u, &a_d] {
        acc.merge(a);
    }
    (
        TransformerLayerWeights {
            in_norm: src.in_norm.clone(),
            post_norm: src.post_norm.clone(),
            q_proj,
            q_bias: src.q_bias.clone(),
            k_proj,
            k_bias: src.k_bias.clone(),
            v_proj,
            v_bias: src.v_bias.clone(),
            o_proj,
            o_bias: src.o_bias.clone(),
            gate_proj,
            up_proj,
            down_proj,
        },
        acc,
    )
}

fn apply_transformer_layer(
    hidden_seqs: &mut [Vec<Vec<f32>>],
    layer: &TransformerLayerWeights,
    cfg: &TransformerConfig,
    layer_idx: usize,
    rope_cache: &RopeCache,
) {
    let d = cfg.hidden_size;
    let q_dim = cfg.q_dim();
    let kv_dim = cfg.kv_dim();
    let i_dim = cfg.intermediate_size;
    let nq = cfg.num_attention_heads;
    let nkv = cfg.num_key_value_heads;
    let hd = cfg.head_dim;
    let eps = cfg.rms_norm_eps as f32;
    let use_rope = cfg.layer_uses_rope(layer_idx);
    let attn_scale = 1.0_f32 / (hd as f32).sqrt();
    let heads_per_kv = (nq / nkv).max(1);

    // Flatten sequences into contiguous GEMM super-batches (up to 4096 tokens each) so all
    // chunks execute in ONE batched faer GEMM per linear projection while bounding MLP RAM.
    // Attention and RoPE remain strictly per-sequence with exact causal masking.
    const MAX_GEMM_TOKENS: usize = 4096;
    let n_seqs = hidden_seqs.len();
    let mut s_start = 0usize;
    while s_start < n_seqs {
        let mut s_end = s_start;
        let mut total_tokens = 0usize;
        while s_end < n_seqs {
            let len = hidden_seqs[s_end].len();
            if s_end > s_start && total_tokens + len > MAX_GEMM_TOKENS {
                break;
            }
            total_tokens += len;
            s_end += 1;
        }
        let batch_seqs = &mut hidden_seqs[s_start..s_end];

        let mut token_meta: Vec<(usize, usize)> = Vec::with_capacity(total_tokens);
        let mut normed1_flat = vec![0.0_f32; total_tokens * d];
        let mut offset = 0usize;
        for seq_h in batch_seqs.iter() {
            let seq_off = offset;
            for (t, h) in seq_h.iter().enumerate() {
                rms_norm_into(h, &layer.in_norm, eps, &mut normed1_flat[offset * d..(offset + 1) * d]);
                token_meta.push((seq_off, t));
                offset += 1;
            }
        }

        let mut q_flat = linear_batch_flat_f32(
            &layer.q_proj,
            layer.q_bias.as_deref(),
            q_dim,
            d,
            &normed1_flat,
            total_tokens,
        );
        let mut k_flat = linear_batch_flat_f32(
            &layer.k_proj,
            layer.k_bias.as_deref(),
            kv_dim,
            d,
            &normed1_flat,
            total_tokens,
        );
        let v_flat = linear_batch_flat_f32(
            &layer.v_proj,
            layer.v_bias.as_deref(),
            kv_dim,
            d,
            &normed1_flat,
            total_tokens,
        );
        drop(normed1_flat);

        if use_rope {
            q_flat
                .par_chunks_exact_mut(q_dim)
                .zip(k_flat.par_chunks_exact_mut(kv_dim))
                .enumerate()
                .for_each(|(flat_idx, (q_tok, k_tok))| {
                    let (_, t) = token_meta[flat_idx];
                    rope_cache.apply(q_tok, nq, hd, t);
                    rope_cache.apply(k_tok, nkv, hd, t);
                });
        }

        let mut attn_out_flat = vec![0.0_f32; total_tokens * q_dim];
        attn_out_flat
            .par_chunks_exact_mut(q_dim)
            .enumerate()
            .for_each(|(flat_idx, attn_out)| {
                let (seq_off, t) = token_meta[flat_idx];
                let q_tok = &q_flat[flat_idx * q_dim..(flat_idx + 1) * q_dim];
                let mut scores = vec![0.0_f32; t + 1];
                for head in 0..nq {
                    let kvh = head / heads_per_kv;
                    let qh = &q_tok[head * hd..(head + 1) * hd];
                    let mut max_s = f32::NEG_INFINITY;
                    for s in 0..=t {
                        let k_base = (seq_off + s) * kv_dim + kvh * hd;
                        let sc = dot_f32(qh, &k_flat[k_base..k_base + hd]) * attn_scale;
                        scores[s] = sc;
                        if sc > max_s {
                            max_s = sc;
                        }
                    }
                    let mut sum_e = 0.0_f32;
                    for s in 0..=t {
                        scores[s] = (scores[s] - max_s).exp();
                        sum_e += scores[s];
                    }
                    let inv_e = 1.0_f32 / sum_e.max(1e-30);
                    let dst = &mut attn_out[head * hd..(head + 1) * hd];
                    for s in 0..=t {
                        let p = scores[s] * inv_e;
                        let v_base = (seq_off + s) * kv_dim + kvh * hd;
                        let vh = &v_flat[v_base..v_base + hd];
                        for j in 0..hd {
                            dst[j] += p * vh[j];
                        }
                    }
                }
            });
        drop(q_flat);
        drop(k_flat);
        drop(v_flat);

        let o_flat = linear_batch_flat_f32(
            &layer.o_proj,
            layer.o_bias.as_deref(),
            d,
            q_dim,
            &attn_out_flat,
            total_tokens,
        );
        drop(attn_out_flat);

        let mut normed2_flat = vec![0.0_f32; total_tokens * d];
        let mut flat_idx = 0usize;
        for seq_h in batch_seqs.iter_mut() {
            for h in seq_h.iter_mut() {
                let o_row = &o_flat[flat_idx * d..(flat_idx + 1) * d];
                for j in 0..d {
                    h[j] += o_row[j];
                }
                rms_norm_into(h, &layer.post_norm, eps, &mut normed2_flat[flat_idx * d..(flat_idx + 1) * d]);
                flat_idx += 1;
            }
        }
        drop(o_flat);

        let mut act_flat = linear_batch_flat_f32(
            &layer.gate_proj,
            None,
            i_dim,
            d,
            &normed2_flat,
            total_tokens,
        );
        let up_flat = linear_batch_flat_f32(
            &layer.up_proj,
            None,
            i_dim,
            d,
            &normed2_flat,
            total_tokens,
        );
        drop(normed2_flat);

        if total_tokens * i_dim >= 32_768 {
            act_flat
                .par_iter_mut()
                .zip(up_flat.par_iter())
                .for_each(|(g, &u)| {
                    let gv = *g;
                    *g = (gv / (1.0_f32 + (-gv).exp())) * u;
                });
        } else {
            for i in 0..(total_tokens * i_dim) {
                let gv = act_flat[i];
                act_flat[i] = (gv / (1.0_f32 + (-gv).exp())) * up_flat[i];
            }
        }
        drop(up_flat);

        let down_flat = linear_batch_flat_f32(
            &layer.down_proj,
            None,
            d,
            i_dim,
            &act_flat,
            total_tokens,
        );
        drop(act_flat);

        let mut flat_idx = 0usize;
        for seq_h in batch_seqs.iter_mut() {
            for h in seq_h.iter_mut() {
                let d_row = &down_flat[flat_idx * d..(flat_idx + 1) * d];
                for j in 0..d {
                    h[j] += d_row[j];
                }
                flat_idx += 1;
            }
        }

        s_start = s_end;
    }
}

/// Compute reference `(log_softmax, probs, top1_id, top5_ids)` in one `exp` pass so KL divergence
/// across all quantized methods reuses `probs` without redundant `exp()` evaluations.
fn log_softmax_f64_with_probs_and_topk(logits: &[f32]) -> (Vec<f64>, Vec<f64>, usize, [usize; 5]) {
    let n = logits.len();
    let mut max_v = f64::NEG_INFINITY;
    let mut top5 = [(f32::NEG_INFINITY, 0usize); 5];
    for (v, &lv) in logits.iter().enumerate() {
        let vf = lv as f64;
        if vf > max_v {
            max_v = vf;
        }
        if lv > top5[4].0 {
            top5[4] = (lv, v);
            let mut k = 4;
            while k > 0 && top5[k].0 > top5[k - 1].0 {
                top5.swap(k, k - 1);
                k -= 1;
            }
        }
    }
    let mut probs = Vec::with_capacity(n);
    let mut sum_e = 0.0_f64;
    for &lv in logits {
        let e = ((lv as f64) - max_v).exp();
        sum_e += e;
        probs.push(e);
    }
    let inv_sum = 1.0_f64 / sum_e;
    for p in &mut probs {
        *p *= inv_sum;
    }
    let lse = max_v + sum_e.ln();
    let lsm: Vec<f64> = logits.iter().map(|&lv| (lv as f64) - lse).collect();
    let top5_ids = [top5[0].1, top5[1].1, top5[2].1, top5[3].1, top5[4].1];
    (lsm, probs, top5_ids[0], top5_ids)
}

/// Allocation-free `(log_sum_exp, top1_id)` for quantized method logits.
fn log_sum_exp_f64_with_top1(logits: &[f32]) -> (f64, usize) {
    let mut max_v = f64::NEG_INFINITY;
    let mut top1_val = f32::NEG_INFINITY;
    let mut top1_id = 0usize;
    for (v, &lv) in logits.iter().enumerate() {
        let vf = lv as f64;
        if vf > max_v {
            max_v = vf;
        }
        if lv > top1_val {
            top1_val = lv;
            top1_id = v;
        }
    }
    let mut sum_e = 0.0_f64;
    for &lv in logits {
        sum_e += ((lv as f64) - max_v).exp();
    }
    (max_v + sum_e.ln(), top1_id)
}

// =================================================================================================
// 5. TOKEN CORPUS LOADER & END-TO-END PERPLEXITY EVALUATOR
// =================================================================================================

#[derive(Debug, Clone)]
pub struct TokenCorpus {
    pub corpus_name: String,
    pub sequences: Vec<Vec<usize>>,
}

/// Load token IDs from JSON in any standard shape:
/// - `{ "passages": [[...], ...], "corpus_name": "..." }`
/// - `{ "sequences": [[...], ...] }`
/// - `{ "token_ids": [...] }` or `{ "tokens": [...] }` (chunked by `seq_len`)
/// - `[[...], ...]` or `[...]`
pub fn parse_tokens_json(raw: &str, default_name: &str, seq_len: usize) -> Result<TokenCorpus, String> {
    let val: serde_json::Value =
        serde_json::from_str(raw).map_err(|e| format!("parse tokens JSON: {e}"))?;

    let chunk_flat = |ids: Vec<usize>| -> Vec<Vec<usize>> {
        let win = seq_len.max(2);
        ids.chunks(win)
            .filter(|c| c.len() >= 2)
            .map(|c| c.to_vec())
            .collect()
    };

    let parse_u_array = |arr: &[serde_json::Value]| -> Result<Vec<usize>, String> {
        arr.iter()
            .map(|v| {
                v.as_u64()
                    .map(|x| x as usize)
                    .ok_or_else(|| format!("expected integer token id, got {v}"))
            })
            .collect()
    };

    let parse_nested = |arr: &[serde_json::Value]| -> Result<Vec<Vec<usize>>, String> {
        let mut seqs = Vec::new();
        for item in arr {
            let inner = item
                .as_array()
                .ok_or_else(|| "expected array of token arrays".to_string())?;
            let ids = parse_u_array(inner)?;
            if ids.len() >= 2 {
                seqs.push(ids);
            }
        }
        Ok(seqs)
    };

    if let Some(arr) = val.as_array() {
        if arr.is_empty() {
            return Err("tokens JSON array is empty".into());
        }
        if arr[0].is_array() {
            return Ok(TokenCorpus {
                corpus_name: default_name.to_string(),
                sequences: parse_nested(arr)?,
            });
        }
        let ids = parse_u_array(arr)?;
        return Ok(TokenCorpus {
            corpus_name: default_name.to_string(),
            sequences: chunk_flat(ids),
        });
    }

    if let Some(obj) = val.as_object() {
        let corpus_name = obj
            .get("corpus_name")
            .or_else(|| obj.get("name"))
            .and_then(|v| v.as_str())
            .unwrap_or(default_name)
            .to_string();

        if let Some(p) = obj.get("passages").or_else(|| obj.get("sequences")) {
            if let Some(arr) = p.as_array() {
                if !arr.is_empty() && arr[0].is_object() {
                    let mut seqs = Vec::new();
                    for item in arr {
                        if let Some(ids_v) = item.get("ids").or_else(|| item.get("token_ids")).and_then(|x| x.as_array()) {
                            let ids = parse_u_array(ids_v)?;
                            if ids.len() >= 2 {
                                seqs.push(ids);
                            }
                        }
                    }
                    return Ok(TokenCorpus { corpus_name, sequences: seqs });
                }
                return Ok(TokenCorpus {
                    corpus_name,
                    sequences: parse_nested(arr)?,
                });
            }
        }
        if let Some(flat) = obj.get("token_ids").or_else(|| obj.get("tokens")) {
            if let Some(arr) = flat.as_array() {
                let ids = parse_u_array(arr)?;
                return Ok(TokenCorpus {
                    corpus_name,
                    sequences: chunk_flat(ids),
                });
            }
        }
    }

    Err("unrecognized tokens JSON format (expected passages/sequences/token_ids/tokens or array)".into())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LayerQuantStats {
    pub layer_index: usize,
    pub uses_rope: bool,
    pub mse: f64,
    pub sqnr_db: f64,
    pub cosine_similarity: f64,
    pub rel_l2_err: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModelMethodPerplexityRow {
    pub method: String,
    pub family: String,
    pub uses_wht: bool,
    pub zero_lut: bool,
    pub bpw_effective: f64,
    pub resident_weight_memory_gb: f64,
    pub fully_quantized_model_gb: f64,
    pub weight_mse: f64,
    pub weight_sqnr_db: f64,
    pub weight_cosine_similarity: f64,
    pub weight_rel_l2_err: f64,
    pub cross_entropy_nats: f64,
    pub perplexity: f64,
    pub delta_perplexity_vs_bf16: f64,
    pub logit_kl_vs_bf16: f64,
    pub top1_agreement_vs_bf16: f64,
    pub top5_agreement_vs_bf16: f64,
    pub layer_metrics: Vec<LayerQuantStats>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RealModelPerplexityReport {
    pub evaluated: bool,
    pub source_kind: String,
    pub model_id: String,
    pub architecture: Option<String>,
    pub config_json_sha256: Option<String>,
    pub index_json_sha256: Option<String>,
    pub num_hidden_layers_total: usize,
    pub num_hidden_layers_evaluated: usize,
    pub hidden_size: usize,
    pub intermediate_size: usize,
    pub num_attention_heads: usize,
    pub num_key_value_heads: usize,
    pub head_dim: usize,
    pub vocab_size: usize,
    pub tie_word_embeddings: bool,
    pub uses_qkv_bias: bool,
    pub no_rope_layer_count: usize,
    pub total_linear_weights: u64,
    pub total_params: u64,
    pub corpus_name: String,
    pub num_sequences: usize,
    pub total_tokens: usize,
    pub eval_start_offset: usize,
    pub total_predictions: usize,
    pub peak_rss_mb: f64,
    pub wall_seconds: f64,
    pub methods: Vec<ModelMethodPerplexityRow>,
}

/// Evaluate exact layer-by-layer quantized transformer perplexity, KL divergence vs BF16,
/// top-1/top-5 agreement, resident weight memory, and layer-by-layer weight SQNR/MSE/cosine
/// scoring all next-token positions (`eval_start_offset = 0`).
pub fn eval_perplexity_tokens<S: LayerWeightSource>(
    source: &mut S,
    corpus: &TokenCorpus,
    requested_methods: &[EvalQuantMethod],
    max_layers: Option<usize>,
) -> Result<RealModelPerplexityReport, String> {
    eval_perplexity_tokens_with_offset(source, corpus, requested_methods, max_layers, 0)
}

/// Evaluate exact layer-by-layer quantized transformer perplexity with an optional
/// `eval_start_offset` (e.g. `256` for `ctx = 512`, matching `llama-perplexity -c 512`'s
/// second-half target scoring window while still running full causal attention from position `0`).
pub fn eval_perplexity_tokens_with_offset<S: LayerWeightSource>(
    source: &mut S,
    corpus: &TokenCorpus,
    requested_methods: &[EvalQuantMethod],
    max_layers: Option<usize>,
    eval_start_offset: usize,
) -> Result<RealModelPerplexityReport, String> {
    let t0 = Instant::now();
    if corpus.sequences.is_empty() {
        return Err("evaluation corpus has zero valid sequences (need length >= 2)".into());
    }
    let cfg = source.config().clone();
    let has_qkv_bias = source.has_qkv_bias();
    let layers_evaluated = max_layers
        .map(|m| m.min(cfg.num_hidden_layers).max(1))
        .unwrap_or(cfg.num_hidden_layers);

    // Ensure BF16 reference is always at index 0
    let mut methods: Vec<EvalQuantMethod> = Vec::with_capacity(requested_methods.len() + 1);
    methods.push(EvalQuantMethod::Bf16);
    for &m in requested_methods {
        if !methods.contains(&m) {
            methods.push(m);
        }
    }

    let t_start = eval_start_offset.saturating_sub(1);
    let mut unique_ids = BTreeSet::new();
    let mut total_tokens = 0usize;
    let mut max_seq_len = 0usize;
    let mut positions: Vec<(usize, usize, usize)> = Vec::new();
    for (s_idx, seq) in corpus.sequences.iter().enumerate() {
        if seq.len() < 2 {
            return Err("sequence length must be >= 2".into());
        }
        total_tokens += seq.len();
        max_seq_len = max_seq_len.max(seq.len());
        if t_start < seq.len() - 1 {
            for t in t_start..(seq.len() - 1) {
                positions.push((s_idx, t, seq[t + 1]));
            }
        }
        for &tid in seq {
            if tid >= cfg.vocab_size {
                return Err(format!(
                    "token id {tid} exceeds vocab_size {}",
                    cfg.vocab_size
                ));
            }
            unique_ids.insert(tid);
        }
    }
    let total_predictions = positions.len();
    if total_predictions == 0 {
        return Err(format!(
            "eval_start_offset {eval_start_offset} leaves zero scored predictions across {} sequences",
            corpus.sequences.len()
        ));
    }

    let unique_vec: Vec<usize> = unique_ids.into_iter().collect();
    let embed_map = source.load_embedding_rows(&unique_vec)?;

    // Build initial hidden states per method: [method_idx][seq_idx][t][hidden_size]
    let init_seqs: Vec<Vec<Vec<f32>>> = corpus
        .sequences
        .iter()
        .map(|seq| {
            seq.iter()
                .map(|tid| embed_map.get(tid).expect("loaded embedding").clone())
                .collect()
        })
        .collect();
    let mut method_hiddens: Vec<Vec<Vec<Vec<f32>>>> =
        (0..methods.len()).map(|_| init_seqs.clone()).collect();
    let mut method_total_accs: Vec<ErrorAccumulator> =
        vec![ErrorAccumulator::default(); methods.len()];
    let mut method_layer_stats: Vec<Vec<LayerQuantStats>> =
        (0..methods.len()).map(|_| Vec::with_capacity(layers_evaluated)).collect();

    let rope_cache = RopeCache::new(max_seq_len, cfg.head_dim, cfg.rope_theta);
    let wht_method_count = methods.iter().filter(|m| m.uses_wht()).count();
    let mut peak_rss = current_rss_mb();

    // Stream layer-by-layer so at most one BF16 layer + one quantized layer live in RAM at a time
    for layer_idx in 0..layers_evaluated {
        let bf16_layer = source.load_layer(layer_idx)?;
        let uses_rope = cfg.layer_uses_rope(layer_idx);
        let wht_cache = if wht_method_count > 1 {
            Some(WhtLayerCache::from_layer(&bf16_layer, &cfg))
        } else {
            None
        };
        for (m_idx, &method) in methods.iter().enumerate() {
            if method == EvalQuantMethod::Bf16 {
                let acc = accumulate_bf16_layer_stats(&bf16_layer);
                method_total_accs[m_idx].merge(&acc);
                method_layer_stats[m_idx].push(LayerQuantStats {
                    layer_index: layer_idx,
                    uses_rope,
                    mse: 0.0,
                    sqnr_db: f64::INFINITY,
                    cosine_similarity: 1.0,
                    rel_l2_err: 0.0,
                });
                apply_transformer_layer(
                    &mut method_hiddens[m_idx],
                    &bf16_layer,
                    &cfg,
                    layer_idx,
                    &rope_cache,
                );
            } else {
                let (q_layer, acc) =
                    quantize_layer_with_wht(&bf16_layer, wht_cache.as_ref(), &cfg, method);
                let mse = acc.err_sq / (acc.count.max(1) as f64);
                let sqnr_db = 10.0 * (acc.sig_sq / acc.err_sq.max(1e-30)).log10();
                let cosine = acc.dot / (acc.sig_sq.sqrt() * acc.hat_sq.sqrt()).max(1e-30);
                let rel_l2 = (acc.err_sq / acc.sig_sq.max(1e-30)).sqrt();
                method_total_accs[m_idx].merge(&acc);
                method_layer_stats[m_idx].push(LayerQuantStats {
                    layer_index: layer_idx,
                    uses_rope,
                    mse,
                    sqnr_db,
                    cosine_similarity: cosine,
                    rel_l2_err: rel_l2,
                });
                apply_transformer_layer(
                    &mut method_hiddens[m_idx],
                    &q_layer,
                    &cfg,
                    layer_idx,
                    &rope_cache,
                );
                drop(q_layer);
            }
        }
        drop(wht_cache);
        drop(bf16_layer);
        peak_rss = peak_rss.max(current_rss_mb());
    }

    // Final norm + LM head projection in compact token chunks so lm_head is streamed once per chunk
    let final_norm = source.load_final_norm()?;
    let lm_head = source.load_lm_head()?;
    let eps = cfg.rms_norm_eps as f32;
    let d = cfg.hidden_size;
    let vocab = lm_head.rows();

    let mut nll_sum = vec![0.0_f64; methods.len()];
    let mut kl_sum = vec![0.0_f64; methods.len()];
    let mut top1_matches = vec![0usize; methods.len()];
    let mut top5_matches = vec![0usize; methods.len()];

    let n_methods = methods.len();
    // Bound chunk logits buffer to ~256 MB while keeping GEMM batches large (~440-512 vectors)
    let max_batch_vecs = (256 * 1024 * 1024 / (vocab.max(1) * 4)).clamp(n_methods.max(1), 512);
    let chunk_positions = (max_batch_vecs / n_methods.max(1)).max(1);
    for pos_chunk in positions.chunks(chunk_positions) {
        let n_batch = pos_chunk.len() * n_methods;
        let mut batch_h_flat = vec![0.0_f32; n_batch * d];
        let mut vec_idx = 0usize;
        for &(s_idx, t, _) in pos_chunk {
            for m_idx in 0..n_methods {
                rms_norm_into(
                    &method_hiddens[m_idx][s_idx][t],
                    &final_norm,
                    eps,
                    &mut batch_h_flat[vec_idx * d..(vec_idx + 1) * d],
                );
                vec_idx += 1;
            }
        }
        let batch_logits_flat = lm_head.matvec_batch_flat_f32(&batch_h_flat, n_batch);
        drop(batch_h_flat);

        // Parallelize log_softmax + KL + Top-1/Top-5 over positions, then reduce deterministically.
        let pos_stats: Vec<(Vec<f64>, Vec<f64>, Vec<usize>, Vec<usize>)> = pos_chunk
            .par_iter()
            .enumerate()
            .map(|(c_idx, &(_, _, target))| {
                let mut p_nll = vec![0.0_f64; n_methods];
                let mut p_kl = vec![0.0_f64; n_methods];
                let mut p_top1 = vec![0usize; n_methods];
                let mut p_top5 = vec![0usize; n_methods];

                let ref_off = (c_idx * n_methods) * vocab;
                let ref_logits = &batch_logits_flat[ref_off..ref_off + vocab];
                let (ref_lsm, ref_probs, ref_top1, ref_top5) =
                    log_softmax_f64_with_probs_and_topk(ref_logits);
                p_nll[0] = -ref_lsm[target];
                p_top1[0] = 1;
                p_top5[0] = 1;

                for m_idx in 1..n_methods {
                    let m_off = (c_idx * n_methods + m_idx) * vocab;
                    let m_logits = &batch_logits_flat[m_off..m_off + vocab];
                    let (m_lse, m_top1) = log_sum_exp_f64_with_top1(m_logits);
                    p_nll[m_idx] = -((m_logits[target] as f64) - m_lse);

                    let mut kl = 0.0_f64;
                    for v in 0..vocab {
                        let m_lsm_v = (m_logits[v] as f64) - m_lse;
                        kl += ref_probs[v] * (ref_lsm[v] - m_lsm_v);
                    }
                    p_kl[m_idx] = kl.max(0.0);
                    if m_top1 == ref_top1 {
                        p_top1[m_idx] = 1;
                    }
                    if ref_top5.contains(&m_top1) {
                        p_top5[m_idx] = 1;
                    }
                }
                (p_nll, p_kl, p_top1, p_top5)
            })
            .collect();

        for (p_nll, p_kl, p_top1, p_top5) in pos_stats {
            for m_idx in 0..n_methods {
                nll_sum[m_idx] += p_nll[m_idx];
                kl_sum[m_idx] += p_kl[m_idx];
                top1_matches[m_idx] += p_top1[m_idx];
                top5_matches[m_idx] += p_top5[m_idx];
            }
        }
    }

    peak_rss = peak_rss.max(current_rss_mb());

    let preds_f64 = total_predictions as f64;
    let ref_ce = nll_sum[0] / preds_f64;
    let ref_ppl = ref_ce.exp();
    let total_lin_w = cfg.linear_weights_total();

    let mut method_rows = Vec::with_capacity(methods.len());
    for (m_idx, &method) in methods.iter().enumerate() {
        let acc = &method_total_accs[m_idx];
        let (mse, sqnr_db, cos, rel_l2) = if method == EvalQuantMethod::Bf16 {
            (0.0, 999.0, 1.0, 0.0)
        } else {
            let mse = acc.err_sq / (acc.count.max(1) as f64);
            let sqnr = 10.0 * (acc.sig_sq / acc.err_sq.max(1e-30)).log10();
            let cos = acc.dot / (acc.sig_sq.sqrt() * acc.hat_sq.sqrt()).max(1e-30);
            let rel_l2 = (acc.err_sq / acc.sig_sq.max(1e-30)).sqrt();
            (mse, sqnr, cos, rel_l2)
        };
        let ce = nll_sum[m_idx] / preds_f64;
        let ppl = ce.exp();
        // Sanitize INFINITY in layer_metrics for strict RFC-8259 JSON serialization
        let layer_metrics = method_layer_stats[m_idx]
            .iter()
            .map(|ls| LayerQuantStats {
                layer_index: ls.layer_index,
                uses_rope: ls.uses_rope,
                mse: ls.mse,
                sqnr_db: if ls.sqnr_db.is_finite() { ls.sqnr_db } else { 999.0 },
                cosine_similarity: ls.cosine_similarity,
                rel_l2_err: ls.rel_l2_err,
            })
            .collect();

        method_rows.push(ModelMethodPerplexityRow {
            method: method.id().to_string(),
            family: method.family().to_string(),
            uses_wht: method.uses_wht(),
            zero_lut: method.zero_lut(),
            bpw_effective: method.bpw_effective(total_lin_w),
            resident_weight_memory_gb: method.resident_weight_memory_gb(&cfg, has_qkv_bias),
            fully_quantized_model_gb: method.fully_quantized_model_gb(&cfg, has_qkv_bias),
            weight_mse: mse,
            weight_sqnr_db: sqnr_db,
            weight_cosine_similarity: cos,
            weight_rel_l2_err: rel_l2,
            cross_entropy_nats: ce,
            perplexity: ppl,
            delta_perplexity_vs_bf16: ppl - ref_ppl,
            logit_kl_vs_bf16: kl_sum[m_idx] / preds_f64,
            top1_agreement_vs_bf16: (top1_matches[m_idx] as f64) / preds_f64,
            top5_agreement_vs_bf16: (top5_matches[m_idx] as f64) / preds_f64,
            layer_metrics,
        });
    }

    Ok(RealModelPerplexityReport {
        evaluated: true,
        source_kind: source.source_kind().to_string(),
        model_id: source.model_id().to_string(),
        architecture: cfg.architectures.first().cloned(),
        config_json_sha256: source.config_sha256(),
        index_json_sha256: source.index_sha256(),
        num_hidden_layers_total: cfg.num_hidden_layers,
        num_hidden_layers_evaluated: layers_evaluated,
        hidden_size: cfg.hidden_size,
        intermediate_size: cfg.intermediate_size,
        num_attention_heads: cfg.num_attention_heads,
        num_key_value_heads: cfg.num_key_value_heads,
        head_dim: cfg.head_dim,
        vocab_size: cfg.vocab_size,
        tie_word_embeddings: cfg.tie_word_embeddings,
        uses_qkv_bias: has_qkv_bias,
        no_rope_layer_count: cfg.no_rope_layer_count(layers_evaluated),
        total_linear_weights: total_lin_w,
        total_params: cfg.total_params(has_qkv_bias),
        corpus_name: corpus.corpus_name.clone(),
        num_sequences: corpus.sequences.len(),
        total_tokens,
        eval_start_offset,
        total_predictions,
        peak_rss_mb: peak_rss,
        wall_seconds: t0.elapsed().as_secs_f64(),
        methods: method_rows,
    })
}

/// Convenience helper for `--smoke` synthetic 2-layer transformer evaluation.
pub fn run_synthetic_smoke_perplexity() -> RealModelPerplexityReport {
    let mut model = build_synthetic_transformer(
        2,
        64,
        128,
        4,
        2,
        128,
        true,
        false,
        Some(vec![1, 0]),
    );
    let corpus = TokenCorpus {
        corpus_name: "synthetic_deterministic_smoke_tokens".to_string(),
        sequences: vec![
            vec![1, 7, 13, 21, 34, 55, 89, 12, 42, 77, 101, 5],
            vec![3, 19, 27, 45, 61, 88, 92, 14, 33, 64, 99, 2],
        ],
    };
    eval_perplexity_tokens(&mut model, &corpus, &EvalQuantMethod::all(), None)
        .expect("synthetic smoke perplexity evaluation must succeed")
}

// =================================================================================================
// 6. UNIT TESTS (IN-MEMORY SHARDED SAFETENSORS, QKV BIAS, NO-ROPE, TIED/UNTIED, PERPLEXITY, K=5 LUT)
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        pack_group_e8_lut_k5, unpack_group_e8_lut_k5, E8ShellCodec, E8_K5_LUT_ENTRIES,
    };

    fn encode_safetensors_shard(tensors: &[(&str, &str, Vec<usize>, Vec<u8>)]) -> Vec<u8> {
        let mut header_map = serde_json::Map::new();
        let mut offset = 0usize;
        let mut payload = Vec::new();
        for (name, dtype, shape, bytes) in tensors {
            let start = offset;
            let end = start + bytes.len();
            offset = end;
            payload.extend_from_slice(bytes);
            header_map.insert(
                (*name).to_string(),
                serde_json::json!({
                    "dtype": dtype,
                    "shape": shape,
                    "data_offsets": [start, end],
                }),
            );
        }
        let header_bytes = serde_json::to_vec(&serde_json::Value::Object(header_map)).unwrap();
        let mut out = Vec::with_capacity(8 + header_bytes.len() + payload.len());
        out.extend_from_slice(&(header_bytes.len() as u64).to_le_bytes());
        out.extend_from_slice(&header_bytes);
        out.extend_from_slice(&payload);
        out
    }

    fn bf16_bytes(vals: &[f32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(vals.len() * 2);
        for &v in vals {
            out.extend_from_slice(&bf16::from_f32(v).to_bits().to_le_bytes());
        }
        out
    }

    #[test]
    fn sharded_safetensors_loader_qkv_bias_no_rope_and_untied_lm_head() {
        let synth = build_synthetic_transformer(
            2,
            64,
            128,
            4,
            2,
            96,
            true,
            false,
            Some(vec![1, 0]),
        );
        let cfg_bytes = serde_json::to_vec(&synth.config).unwrap();

        // Split tensors across 2 safetensors shards + index.json
        let l0 = &synth.layers[0];
        let l1 = &synth.layers[1];
        let shard1 = encode_safetensors_shard(&[
            ("model.embed_tokens.weight", "BF16", vec![96, 64], bf16_bytes(&synth.embed)),
            ("model.layers.0.input_layernorm.weight", "BF16", vec![64], bf16_bytes(&l0.in_norm)),
            ("model.layers.0.post_attention_layernorm.weight", "BF16", vec![64], bf16_bytes(&l0.post_norm)),
            ("model.layers.0.self_attn.q_proj.weight", "BF16", vec![64, 64], bf16_bytes(&l0.q_proj)),
            ("model.layers.0.self_attn.q_proj.bias", "BF16", vec![64], bf16_bytes(l0.q_bias.as_ref().unwrap())),
            ("model.layers.0.self_attn.k_proj.weight", "BF16", vec![32, 64], bf16_bytes(&l0.k_proj)),
            ("model.layers.0.self_attn.k_proj.bias", "BF16", vec![32], bf16_bytes(l0.k_bias.as_ref().unwrap())),
            ("model.layers.0.self_attn.v_proj.weight", "BF16", vec![32, 64], bf16_bytes(&l0.v_proj)),
            ("model.layers.0.self_attn.v_proj.bias", "BF16", vec![32], bf16_bytes(l0.v_bias.as_ref().unwrap())),
            ("model.layers.0.self_attn.o_proj.weight", "BF16", vec![64, 64], bf16_bytes(&l0.o_proj)),
            ("model.layers.0.mlp.gate_proj.weight", "BF16", vec![128, 64], bf16_bytes(&l0.gate_proj)),
            ("model.layers.0.mlp.up_proj.weight", "BF16", vec![128, 64], bf16_bytes(&l0.up_proj)),
            ("model.layers.0.mlp.down_proj.weight", "BF16", vec![64, 128], bf16_bytes(&l0.down_proj)),
        ]);
        let shard2 = encode_safetensors_shard(&[
            ("model.layers.1.input_layernorm.weight", "BF16", vec![64], bf16_bytes(&l1.in_norm)),
            ("model.layers.1.post_attention_layernorm.weight", "BF16", vec![64], bf16_bytes(&l1.post_norm)),
            ("model.layers.1.self_attn.q_proj.weight", "BF16", vec![64, 64], bf16_bytes(&l1.q_proj)),
            ("model.layers.1.self_attn.q_proj.bias", "BF16", vec![64], bf16_bytes(l1.q_bias.as_ref().unwrap())),
            ("model.layers.1.self_attn.k_proj.weight", "BF16", vec![32, 64], bf16_bytes(&l1.k_proj)),
            ("model.layers.1.self_attn.k_proj.bias", "BF16", vec![32], bf16_bytes(l1.k_bias.as_ref().unwrap())),
            ("model.layers.1.self_attn.v_proj.weight", "BF16", vec![32, 64], bf16_bytes(&l1.v_proj)),
            ("model.layers.1.self_attn.v_proj.bias", "BF16", vec![32], bf16_bytes(l1.v_bias.as_ref().unwrap())),
            ("model.layers.1.self_attn.o_proj.weight", "BF16", vec![64, 64], bf16_bytes(&l1.o_proj)),
            ("model.layers.1.mlp.gate_proj.weight", "BF16", vec![128, 64], bf16_bytes(&l1.gate_proj)),
            ("model.layers.1.mlp.up_proj.weight", "BF16", vec![128, 64], bf16_bytes(&l1.up_proj)),
            ("model.layers.1.mlp.down_proj.weight", "BF16", vec![64, 128], bf16_bytes(&l1.down_proj)),
            ("model.norm.weight", "BF16", vec![64], bf16_bytes(&synth.final_norm)),
            ("lm_head.weight", "BF16", vec![96, 64], bf16_bytes(synth.lm_head.as_ref().unwrap())),
        ]);

        let mut weight_map = BTreeMap::new();
        for name in [
            "model.embed_tokens.weight",
            "model.layers.0.input_layernorm.weight",
            "model.layers.0.post_attention_layernorm.weight",
            "model.layers.0.self_attn.q_proj.weight",
            "model.layers.0.self_attn.q_proj.bias",
            "model.layers.0.self_attn.k_proj.weight",
            "model.layers.0.self_attn.k_proj.bias",
            "model.layers.0.self_attn.v_proj.weight",
            "model.layers.0.self_attn.v_proj.bias",
            "model.layers.0.self_attn.o_proj.weight",
            "model.layers.0.mlp.gate_proj.weight",
            "model.layers.0.mlp.up_proj.weight",
            "model.layers.0.mlp.down_proj.weight",
        ] {
            weight_map.insert(name.to_string(), "model-00001-of-00002.safetensors".to_string());
        }
        for name in [
            "model.layers.1.input_layernorm.weight",
            "model.layers.1.post_attention_layernorm.weight",
            "model.layers.1.self_attn.q_proj.weight",
            "model.layers.1.self_attn.q_proj.bias",
            "model.layers.1.self_attn.k_proj.weight",
            "model.layers.1.self_attn.k_proj.bias",
            "model.layers.1.self_attn.v_proj.weight",
            "model.layers.1.self_attn.v_proj.bias",
            "model.layers.1.self_attn.o_proj.weight",
            "model.layers.1.mlp.gate_proj.weight",
            "model.layers.1.mlp.up_proj.weight",
            "model.layers.1.mlp.down_proj.weight",
            "model.norm.weight",
            "lm_head.weight",
        ] {
            weight_map.insert(name.to_string(), "model-00002-of-00002.safetensors".to_string());
        }
        let idx_bytes = serde_json::to_vec(&serde_json::json!({ "weight_map": weight_map })).unwrap();
        let mut shards = BTreeMap::new();
        shards.insert("model-00001-of-00002.safetensors".to_string(), shard1);
        shards.insert("model-00002-of-00002.safetensors".to_string(), shard2);

        let mut store = SafetensorsStore::from_in_memory(
            "test-sharded-qwen-smollm3",
            &cfg_bytes,
            Some(&idx_bytes),
            shards,
        )
        .expect("open in-memory sharded store");

        assert!(store.has_qkv_bias());
        assert!(store.config().layer_uses_rope(0));
        assert!(!store.config().layer_uses_rope(1));
        assert!(!store.config().tie_word_embeddings);

        let corpus = TokenCorpus {
            corpus_name: "unit_test_corpus".to_string(),
            sequences: vec![vec![2, 5, 11, 17, 23, 31, 41, 53]],
        };
        let methods = EvalQuantMethod::all();
        let report_sharded = eval_perplexity_tokens(&mut store, &corpus, &methods, None)
            .expect("sharded eval ok");

        let mut synth_mut = synth;
        let report_direct = eval_perplexity_tokens(&mut synth_mut, &corpus, &methods, None)
            .expect("direct eval ok");

        assert_eq!(report_sharded.num_hidden_layers_evaluated, 2);
        assert_eq!(report_sharded.no_rope_layer_count, 1);
        assert!(report_sharded.uses_qkv_bias);
        assert_eq!(report_sharded.methods.len(), 9);
        assert_eq!(report_sharded.methods[0].method, "bf16");
        assert!(report_sharded.methods[0].logit_kl_vs_bf16.abs() < 1e-12);
        assert!((report_sharded.methods[0].top1_agreement_vs_bf16 - 1.0).abs() < 1e-12);

        // Sharded BF16 safetensors loader must produce bit-identical perplexity to direct in-memory model
        for (a, b) in report_sharded.methods.iter().zip(report_direct.methods.iter()) {
            assert_eq!(a.method, b.method);
            assert!(
                (a.perplexity - b.perplexity).abs() < 1e-6,
                "sharded vs direct mismatch for {}: {} vs {}",
                a.method,
                a.perplexity,
                b.perplexity
            );
            assert!(a.logit_kl_vs_bf16 >= 0.0);
            assert!(a.perplexity.is_finite() && a.perplexity > 1.0);
        }
    }

    #[test]
    fn tied_embeddings_and_4bit_beats_2bit_on_synthetic_model() {
        let mut model = build_synthetic_transformer(
            2,
            256,
            256,
            4,
            2,
            64,
            false,
            true,
            None,
        );
        let corpus = TokenCorpus {
            corpus_name: "tied_256_test".to_string(),
            sequences: vec![vec![0, 3, 9, 15, 22, 31, 44, 51, 60]],
        };
        let rep = eval_perplexity_tokens(&mut model, &corpus, &EvalQuantMethod::all(), None)
            .expect("tied eval ok");
        assert!(rep.tie_word_embeddings);
        assert!(!rep.uses_qkv_bias);
        assert_eq!(rep.no_rope_layer_count, 0);

        let by = |name: &str| rep.methods.iter().find(|m| m.method == name).unwrap();
        assert!(by("e8_4bit_voronoi_wht").weight_sqnr_db > by("e8_2bit_voronoi_wht").weight_sqnr_db);
        assert!(by("e8_4bit_voronoi_wht").weight_sqnr_db > by("q4_k").weight_sqnr_db);
        assert!(by("e8_2bit_lut_wht").weight_sqnr_db > by("iq2_xxs_proxy").weight_sqnr_db);
        assert!(by("e8_4bit_voronoi_wht").logit_kl_vs_bf16 < by("iq2_xxs_proxy").logit_kl_vs_bf16);
    }

    #[test]
    fn e8_k5_lut_codebook_packing_roundtrip_exact() {
        let codec = E8ShellCodec::new(5);
        assert_eq!(codec.count_for_k(5) as usize, E8_K5_LUT_ENTRIES);
        let lut = codec.build_2bit_padded_lut();
        assert_eq!(lut.len(), 65_536);

        // Verify rank(unrank(i)) == i across stride-sampled entries covering even & odd cosets
        for step in 0..2048usize {
            let idx = (step * 27) % E8_K5_LUT_ENTRIES;
            let u = codec.unrank(idx as u64, 5);
            assert_eq!(codec.rank(&u, 5) as usize, idx);
            for j in 0..8 {
                assert_eq!(lut[idx][j] as i32, u[j]);
            }
        }

        // Verify pack_group_e8_lut_k5 -> unpack_group_e8_lut_k5 matches quantize_group_e8_shell_k5
        let gauss = deterministic_gaussian(64, 404);
        let mut src = [0.0_f64; 64];
        for i in 0..64 {
            src[i] = gauss[i] * 0.05;
        }
        let (codes, scale_bits) = pack_group_e8_lut_k5(&src, &codec);
        for &c in &codes {
            assert!((c as usize) < E8_K5_LUT_ENTRIES);
        }
        let unpacked = unpack_group_e8_lut_k5(&codes, scale_bits, &lut);
        let mut ref_q = [0.0_f64; 64];
        quantize_group_e8_shell_k5(&src, &mut ref_q);
        for i in 0..64 {
            assert!(
                (unpacked[i] - ref_q[i]).abs() < 1e-4,
                "K=5 LUT pack/unpack mismatch at {i}: {} vs {}",
                unpacked[i],
                ref_q[i]
            );
        }
    }

    #[test]
    fn tokens_json_parser_accepts_all_standard_formats() {
        let c1 = parse_tokens_json("[1, 2, 3, 4, 5, 6]", "flat", 3).unwrap();
        assert_eq!(c1.sequences, vec![vec![1, 2, 3], vec![4, 5, 6]]);

        let c2 = parse_tokens_json("{\"corpus_name\":\"wt2\",\"passages\":[[10,20,30],[40,50]]}", "d", 512).unwrap();
        assert_eq!(c2.corpus_name, "wt2");
        assert_eq!(c2.sequences, vec![vec![10, 20, 30], vec![40, 50]]);

        let c3 = parse_tokens_json("{\"token_ids\":[7,8,9,10]}", "d", 4).unwrap();
        assert_eq!(c3.sequences, vec![vec![7, 8, 9, 10]]);
    }

    #[test]
    fn faer_gemm_matches_scalar_reference_linear_and_compact_strips() {
        // 1. linear_batch_f32 (triggering Parallelism::Rayon(0)) vs scalar dot_f32 reference
        let out_dim = 192usize;
        let in_dim = 128usize;
        let n_tokens = 12usize;
        let w: Vec<f32> = deterministic_gaussian(out_dim * in_dim, 701)
            .into_iter()
            .map(|v| (v * 0.05) as f32)
            .collect();
        let bias: Vec<f32> = deterministic_gaussian(out_dim, 709)
            .into_iter()
            .map(|v| (v * 0.02) as f32)
            .collect();
        let xs: Vec<Vec<f32>> = (0..n_tokens)
            .map(|t| {
                deterministic_gaussian(in_dim, 800 + t * 17)
                    .into_iter()
                    .map(|v| (v * 0.3) as f32)
                    .collect()
            })
            .collect();

        for b_opt in [None, Some(bias.as_slice())] {
            let ys = linear_batch_f32(&w, b_opt, out_dim, in_dim, &xs);
            assert_eq!(ys.len(), n_tokens);
            let mut max_err = 0.0_f32;
            for t in 0..n_tokens {
                for o in 0..out_dim {
                    let ref_v = dot_f32(&w[o * in_dim..(o + 1) * in_dim], &xs[t])
                        + b_opt.map_or(0.0_f32, |bs| bs[o]);
                    max_err = max_err.max((ys[t][o] - ref_v).abs());
                }
            }
            assert!(
                max_err <= 1e-4,
                "faer linear_batch_f32 drift vs scalar reference: {max_err}"
            );
        }

        // 2. CompactWeightMatrix tiled strip GEMM crossing STRIP_ROWS = 2048 across BF16/F16/F32
        let rows = 2500usize;
        let cols = 64usize;
        let raw_f32: Vec<f32> = deterministic_gaussian(rows * cols, 911)
            .into_iter()
            .map(|v| (v * 0.04) as f32)
            .collect();
        let xs_lm: Vec<Vec<f32>> = (0..6)
            .map(|t| {
                deterministic_gaussian(cols, 950 + t * 13)
                    .into_iter()
                    .map(|v| (v * 0.25) as f32)
                    .collect()
            })
            .collect();

        let mats = [
            CompactWeightMatrix::Bf16 {
                rows,
                cols,
                data: raw_f32
                    .iter()
                    .map(|&v| bf16::from_f32(v).to_bits())
                    .collect(),
            },
            CompactWeightMatrix::F16 {
                rows,
                cols,
                data: raw_f32
                    .iter()
                    .map(|&v| f16::from_f32(v).to_bits())
                    .collect(),
            },
            CompactWeightMatrix::F32 {
                rows,
                cols,
                data: raw_f32,
            },
        ];

        for mat in &mats {
            let batched = mat.matvec_batch_f32(&xs_lm);
            assert_eq!(batched.len(), xs_lm.len());
            let mut max_err = 0.0_f32;
            for (t, x) in xs_lm.iter().enumerate() {
                let ref_out = mat.matvec_f32(x);
                assert_eq!(batched[t].len(), rows);
                for r in 0..rows {
                    max_err = max_err.max((batched[t][r] - ref_out[r]).abs());
                }
            }
            assert!(
                max_err <= 1e-4,
                "CompactWeightMatrix tiled faer GEMM drift vs matvec_f32: {max_err}"
            );
        }
    }

    #[test]
    fn precomputed_wht_cache_and_hoisted_rope_exact_parity() {
        let rows = 32usize;
        let cols = 256usize;
        let w: Vec<f32> = deterministic_gaussian(rows * cols, 1201)
            .into_iter()
            .map(|v| bf16::from_f32((v * 0.05) as f32).to_f32())
            .collect();
        let signs = deterministic_rademacher(cols, 4242);
        let w_rot = precompute_wht64_matrix_f64(&w, rows, cols, &signs);

        for method in [
            EvalQuantMethod::Q2KWht,
            EvalQuantMethod::E8_2BitVoronoiWht,
            EvalQuantMethod::E8_2BitLutWht,
            EvalQuantMethod::E8_3BitVoronoiWht,
            EvalQuantMethod::E8_4BitVoronoiWht,
        ] {
            let (q_direct, acc_direct) = quantize_linear_matrix_f32(&w, rows, cols, method);
            let (q_cached, acc_cached) =
                quantize_linear_matrix_with_wht_f32(&w, Some(&w_rot), rows, cols, method);
            assert_eq!(q_direct, q_cached, "WHT cache weight mismatch for {method:?}");
            assert!(
                (acc_direct.err_sq - acc_cached.err_sq).abs() < 1e-12,
                "WHT cache err_sq mismatch for {method:?}"
            );
        }

        // Verify RopeCache matches apply_rope_halfsplit bit-for-bit
        let head_dim = 64usize;
        let n_heads = 4usize;
        let theta = 1_000_000.0_f64;
        let cache = RopeCache::new(16, head_dim, theta);
        for pos in [0usize, 1, 7, 15] {
            let mut v_cached: Vec<f32> = deterministic_gaussian(n_heads * head_dim, 300 + pos)
                .into_iter()
                .map(|x| x as f32)
                .collect();
            let mut v_direct = v_cached.clone();
            cache.apply(&mut v_cached, n_heads, head_dim, pos);
            apply_rope_halfsplit(&mut v_direct, n_heads, head_dim, pos, theta);
            assert_eq!(v_cached, v_direct, "RoPE cache mismatch at pos {pos}");
        }
    }

    #[test]
    fn eval_start_offset_exact_prediction_count_and_full_causal_context() {
        let mut model = build_synthetic_transformer(2, 64, 128, 4, 2, 128, true, false, Some(vec![1, 0]));
        let seq_a = vec![1, 7, 13, 21, 34, 55, 89, 12, 42, 77, 101, 5];
        let seq_b = vec![3, 19, 27, 45, 61, 88, 92, 14, 33, 64, 99, 2];
        let corpus = TokenCorpus {
            corpus_name: "offset_test".to_string(),
            sequences: vec![seq_a.clone(), seq_b.clone()],
        };
        let methods = [EvalQuantMethod::Bf16, EvalQuantMethod::E8_2BitLutWht];

        // Default offset = 0 -> seq_len - 1 per sequence (11 * 2 = 22)
        let rep0 = eval_perplexity_tokens_with_offset(&mut model, &corpus, &methods, None, 0)
            .expect("offset 0 ok");
        assert_eq!(rep0.eval_start_offset, 0);
        assert_eq!(rep0.total_predictions, (seq_a.len() - 1) + (seq_b.len() - 1));

        // Offset = 1 -> identical scoring window to offset = 0 (predicting pos 1..seq_len-1)
        let rep1 = eval_perplexity_tokens_with_offset(&mut model, &corpus, &methods, None, 1)
            .expect("offset 1 ok");
        assert_eq!(rep1.eval_start_offset, 1);
        assert_eq!(rep1.total_predictions, (seq_a.len() - 1) + (seq_b.len() - 1));
        assert!((rep0.methods[0].perplexity - rep1.methods[0].perplexity).abs() < 1e-12);

        // Offset = 6 (second-half scoring window like llama-perplexity -c 512 with offset 256)
        // -> seq_len - eval_start_offset per sequence (6 * 2 = 12)
        let rep6 = eval_perplexity_tokens_with_offset(&mut model, &corpus, &methods, None, 6)
            .expect("offset 6 ok");
        assert_eq!(rep6.eval_start_offset, 6);
        assert_eq!(rep6.total_predictions, (seq_a.len() - 6) + (seq_b.len() - 6));

        // Modifying prefix token at pos 0 (< eval_start_offset) must alter scored perplexity
        // because causal attention still attends over the full prefix from position 0.
        let mut seq_a_mod = seq_a.clone();
        seq_a_mod[0] = 63;
        let corpus_mod = TokenCorpus {
            corpus_name: "offset_test_mod_prefix".to_string(),
            sequences: vec![seq_a_mod, seq_b],
        };
        let rep6_mod =
            eval_perplexity_tokens_with_offset(&mut model, &corpus_mod, &methods, None, 6)
                .expect("offset 6 modified prefix ok");
        assert_eq!(rep6_mod.total_predictions, rep6.total_predictions);
        assert!(
            (rep6.methods[0].perplexity - rep6_mod.methods[0].perplexity).abs() > 1e-6,
            "modifying prefix token before eval_start_offset must affect scored second-half logits"
        );

        // Out-of-range offset leaving zero predictions must return Err cleanly
        let err = eval_perplexity_tokens_with_offset(&mut model, &corpus, &methods, None, 12);
        assert!(err.is_err());
    }
}
