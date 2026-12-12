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

    /// Batched matvec over `xs`, decoding each BF16/F16 weight row ONCE across all vectors.
    pub fn matvec_batch_f32(&self, xs: &[Vec<f32>]) -> Vec<Vec<f32>> {
        let rows = self.rows();
        let cols = self.cols();
        let n_vec = xs.len();
        if n_vec == 0 {
            return Vec::new();
        }
        let by_row: Vec<Vec<f32>> = match self {
            Self::Bf16 { data, .. } => {
                let compute_row = |r: usize| -> Vec<f32> {
                    let row = &data[r * cols..(r + 1) * cols];
                    let row_f32: Vec<f32> = row
                        .iter()
                        .map(|&bits| f32::from_bits((bits as u32) << 16))
                        .collect();
                    xs.iter().map(|x| dot_f32(&row_f32, x)).collect()
                };
                if rows * cols >= 65_536 {
                    (0..rows).into_par_iter().map(compute_row).collect()
                } else {
                    (0..rows).map(compute_row).collect()
                }
            }
            Self::F16 { data, .. } => {
                let compute_row = |r: usize| -> Vec<f32> {
                    let row = &data[r * cols..(r + 1) * cols];
                    let row_f32: Vec<f32> = row
                        .iter()
                        .map(|&bits| f16::from_bits(bits).to_f32())
                        .collect();
                    xs.iter().map(|x| dot_f32(&row_f32, x)).collect()
                };
                if rows * cols >= 65_536 {
                    (0..rows).into_par_iter().map(compute_row).collect()
                } else {
                    (0..rows).map(compute_row).collect()
                }
            }
            Self::F32 { data, .. } => {
                let compute_row = |r: usize| -> Vec<f32> {
                    let row = &data[r * cols..(r + 1) * cols];
                    xs.iter().map(|x| dot_f32(row, x)).collect()
                };
                if rows * cols >= 65_536 {
                    (0..rows).into_par_iter().map(compute_row).collect()
                } else {
                    (0..rows).map(compute_row).collect()
                }
            }
        };

        let mut outs = vec![vec![0.0_f32; rows]; n_vec];
        for (r, vals) in by_row.iter().enumerate() {
            for b in 0..n_vec {
                outs[b][r] = vals[b];
            }
        }
        outs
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

fn rms_norm_vec(x: &[f32], w: &[f32], eps: f32) -> Vec<f32> {
    let n = x.len();
    let ms = dot_f32(x, x) / (n as f32);
    let inv = 1.0_f32 / (ms + eps).sqrt();
    let mut out = vec![0.0_f32; n];
    for i in 0..n {
        out[i] = x[i] * inv * w[i];
    }
    out
}

/// Batched linear projection across a sequence of token vectors, loading each weight row ONCE.
fn linear_batch_f32(
    w: &[f32],
    bias: Option<&[f32]>,
    out_dim: usize,
    in_dim: usize,
    xs: &[Vec<f32>],
) -> Vec<Vec<f32>> {
    let seq_len = xs.len();
    let compute_out_row = |o: usize| -> Vec<f32> {
        let w_row = &w[o * in_dim..(o + 1) * in_dim];
        let b_val = bias.map_or(0.0_f32, |bs| bs[o]);
        let mut col = Vec::with_capacity(seq_len);
        for x in xs {
            col.push(dot_f32(w_row, x) + b_val);
        }
        col
    };
    let by_out: Vec<Vec<f32>> = if out_dim * in_dim >= 32_768 {
        (0..out_dim).into_par_iter().map(compute_out_row).collect()
    } else {
        (0..out_dim).map(compute_out_row).collect()
    };

    let mut ys = vec![vec![0.0_f32; out_dim]; seq_len];
    for (o, col) in by_out.iter().enumerate() {
        for t in 0..seq_len {
            ys[t][o] = col[t];
        }
    }
    ys
}

fn apply_rope_halfsplit(v: &mut [f32], n_heads: usize, head_dim: usize, pos: usize, theta: f64) {
    let half = head_dim / 2;
    for h in 0..n_heads {
        let base = h * head_dim;
        for j in 0..half {
            let inv_freq = theta.powf(-(2.0 * (j as f64)) / (head_dim as f64));
            let ang = (pos as f64) * inv_freq;
            let (s, c) = ang.sin_cos();
            let s = s as f32;
            let c = c as f32;
            let x0 = v[base + j];
            let x1 = v[base + j + half];
            v[base + j] = x0 * c - x1 * s;
            v[base + j + half] = x1 * c + x0 * s;
        }
    }
}

/// Quantize a `[rows, cols]` weight matrix under `method`, returning the reconstructed `f32` matrix
/// in the original basis plus its exact `ErrorAccumulator` (MSE / SQNR / cosine / rel-L2).
pub fn quantize_linear_matrix_f32(
    w: &[f32],
    rows: usize,
    cols: usize,
    method: EvalQuantMethod,
) -> (Vec<f32>, ErrorAccumulator) {
    assert_eq!(w.len(), rows * cols);
    if method == EvalQuantMethod::Bf16 {
        let mut acc = ErrorAccumulator::default();
        acc.count = w.len();
        for &v in w {
            let vf = v as f64;
            acc.sig_sq += vf * vf;
            acc.hat_sq += vf * vf;
            acc.dot += vf * vf;
        }
        return (w.to_vec(), acc);
    }

    let signs = deterministic_rademacher(cols, 4242);
    let uses_wht = method.uses_wht();

    let process_row = |r: usize| -> (Vec<f32>, ErrorAccumulator) {
        let base = r * cols;
        let orig_f64: Vec<f64> = w[base..base + cols].iter().map(|&v| v as f64).collect();
        let mut work = orig_f64.clone();
        if uses_wht {
            for c in 0..cols {
                work[c] *= signs[c];
            }
            for b in 0..(cols / 64) {
                fwht_in_place_f64(&mut work[b * 64..(b + 1) * 64]);
            }
        }

        let mut q_work = vec![0.0_f64; cols];
        match method {
            EvalQuantMethod::Bf16 => unreachable!(),
            EvalQuantMethod::Iq2XxsProxy => {
                if cols >= 256 && cols % 256 == 0 {
                    for sb in 0..(cols / 256) {
                        let off = sb * 256;
                        quantize_group_iq2_xxs(&work[off..off + 256], &mut q_work[off..off + 256]);
                    }
                } else {
                    quantize_group_iq2_xxs(&work, &mut q_work);
                }
            }
            EvalQuantMethod::Q2K | EvalQuantMethod::Q2KWht => {
                if cols >= 256 && cols % 256 == 0 {
                    for sb in 0..(cols / 256) {
                        let off = sb * 256;
                        quantize_superblock_q2_k(
                            &work[off..off + 256],
                            &mut q_work[off..off + 256],
                        );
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

        if uses_wht {
            for b in 0..(cols / 64) {
                fwht_in_place_f64(&mut q_work[b * 64..(b + 1) * 64]);
            }
            for c in 0..cols {
                q_work[c] *= signs[c];
            }
        }

        let mut acc = ErrorAccumulator::default();
        acc.add(&orig_f64, &q_work);
        let row_f32: Vec<f32> = q_work.into_iter().map(|v| v as f32).collect();
        (row_f32, acc)
    };

    let row_results: Vec<(Vec<f32>, ErrorAccumulator)> = if rows * cols >= 16_384 {
        (0..rows).into_par_iter().map(process_row).collect()
    } else {
        (0..rows).map(process_row).collect()
    };

    let mut out = Vec::with_capacity(rows * cols);
    let mut total_acc = ErrorAccumulator::default();
    for (row_v, acc) in row_results {
        out.extend_from_slice(&row_v);
        total_acc.merge(&acc);
    }
    (out, total_acc)
}

fn quantize_layer(
    src: &TransformerLayerWeights,
    cfg: &TransformerConfig,
    method: EvalQuantMethod,
) -> (TransformerLayerWeights, ErrorAccumulator) {
    let d = cfg.hidden_size;
    let q_dim = cfg.q_dim();
    let kv_dim = cfg.kv_dim();
    let i_dim = cfg.intermediate_size;

    let (q_proj, a_q) = quantize_linear_matrix_f32(&src.q_proj, q_dim, d, method);
    let (k_proj, a_k) = quantize_linear_matrix_f32(&src.k_proj, kv_dim, d, method);
    let (v_proj, a_v) = quantize_linear_matrix_f32(&src.v_proj, kv_dim, d, method);
    let (o_proj, a_o) = quantize_linear_matrix_f32(&src.o_proj, d, q_dim, method);
    let (gate_proj, a_g) = quantize_linear_matrix_f32(&src.gate_proj, i_dim, d, method);
    let (up_proj, a_u) = quantize_linear_matrix_f32(&src.up_proj, i_dim, d, method);
    let (down_proj, a_d) = quantize_linear_matrix_f32(&src.down_proj, d, i_dim, method);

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
) {
    let d = cfg.hidden_size;
    let q_dim = cfg.q_dim();
    let kv_dim = cfg.kv_dim();
    let i_dim = cfg.intermediate_size;
    let nq = cfg.num_attention_heads;
    let nkv = cfg.num_key_value_heads;
    let hd = cfg.head_dim;
    let eps = cfg.rms_norm_eps as f32;
    let theta = cfg.rope_theta;
    let use_rope = cfg.layer_uses_rope(layer_idx);
    let attn_scale = 1.0_f32 / (hd as f32).sqrt();
    let heads_per_kv = (nq / nkv).max(1);

    for seq_h in hidden_seqs.iter_mut() {
        let seq_len = seq_h.len();
        let normed1: Vec<Vec<f32>> = seq_h
            .iter()
            .map(|h| rms_norm_vec(h, &layer.in_norm, eps))
            .collect();

        let mut qs = linear_batch_f32(&layer.q_proj, layer.q_bias.as_deref(), q_dim, d, &normed1);
        let mut ks = linear_batch_f32(&layer.k_proj, layer.k_bias.as_deref(), kv_dim, d, &normed1);
        let vs = linear_batch_f32(&layer.v_proj, layer.v_bias.as_deref(), kv_dim, d, &normed1);

        if use_rope {
            for t in 0..seq_len {
                apply_rope_halfsplit(&mut qs[t], nq, hd, t, theta);
                apply_rope_halfsplit(&mut ks[t], nkv, hd, t, theta);
            }
        }

        let attn_outs: Vec<Vec<f32>> = (0..seq_len)
            .into_par_iter()
            .map(|t| {
                let mut attn_out = vec![0.0_f32; q_dim];
                let mut scores = vec![0.0_f32; t + 1];
                for head in 0..nq {
                    let kvh = head / heads_per_kv;
                    let qh = &qs[t][head * hd..(head + 1) * hd];
                    let mut max_s = f32::NEG_INFINITY;
                    for s in 0..=t {
                        let sc = dot_f32(qh, &ks[s][kvh * hd..(kvh + 1) * hd]) * attn_scale;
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
                        let vh = &vs[s][kvh * hd..(kvh + 1) * hd];
                        for j in 0..hd {
                            dst[j] += p * vh[j];
                        }
                    }
                }
                attn_out
            })
            .collect();

        let os = linear_batch_f32(&layer.o_proj, layer.o_bias.as_deref(), d, q_dim, &attn_outs);
        for t in 0..seq_len {
            for j in 0..d {
                seq_h[t][j] += os[t][j];
            }
        }

        let normed2: Vec<Vec<f32>> = seq_h
            .iter()
            .map(|h| rms_norm_vec(h, &layer.post_norm, eps))
            .collect();
        let gates = linear_batch_f32(&layer.gate_proj, None, i_dim, d, &normed2);
        let ups = linear_batch_f32(&layer.up_proj, None, i_dim, d, &normed2);

        let acts: Vec<Vec<f32>> = (0..seq_len)
            .map(|t| {
                let mut act = vec![0.0_f32; i_dim];
                for j in 0..i_dim {
                    let g = gates[t][j];
                    act[j] = (g / (1.0_f32 + (-g).exp())) * ups[t][j];
                }
                act
            })
            .collect();

        let downs = linear_batch_f32(&layer.down_proj, None, d, i_dim, &acts);
        for t in 0..seq_len {
            for j in 0..d {
                seq_h[t][j] += downs[t][j];
            }
        }
    }
}

fn log_softmax_f64_with_topk(logits: &[f32]) -> (Vec<f64>, usize, [usize; 5]) {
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
    let mut sum_e = 0.0_f64;
    for &lv in logits {
        sum_e += ((lv as f64) - max_v).exp();
    }
    let lse = max_v + sum_e.ln();
    let lsm: Vec<f64> = logits.iter().map(|&lv| (lv as f64) - lse).collect();
    let top5_ids = [top5[0].1, top5[1].1, top5[2].1, top5[3].1, top5[4].1];
    (lsm, top5_ids[0], top5_ids)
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
    pub total_predictions: usize,
    pub peak_rss_mb: f64,
    pub wall_seconds: f64,
    pub methods: Vec<ModelMethodPerplexityRow>,
}

/// Evaluate exact layer-by-layer quantized transformer perplexity, KL divergence vs BF16,
/// top-1/top-5 agreement, resident weight memory, and layer-by-layer weight SQNR/MSE/cosine.
pub fn eval_perplexity_tokens<S: LayerWeightSource>(
    source: &mut S,
    corpus: &TokenCorpus,
    requested_methods: &[EvalQuantMethod],
    max_layers: Option<usize>,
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

    let mut unique_ids = BTreeSet::new();
    let mut total_tokens = 0usize;
    let mut total_predictions = 0usize;
    for seq in &corpus.sequences {
        if seq.len() < 2 {
            return Err("sequence length must be >= 2".into());
        }
        total_tokens += seq.len();
        total_predictions += seq.len() - 1;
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

    let mut peak_rss = current_rss_mb();

    // Stream layer-by-layer so at most one BF16 layer + one quantized layer live in RAM at a time
    for layer_idx in 0..layers_evaluated {
        let bf16_layer = source.load_layer(layer_idx)?;
        let uses_rope = cfg.layer_uses_rope(layer_idx);
        for (m_idx, &method) in methods.iter().enumerate() {
            if method == EvalQuantMethod::Bf16 {
                let (_, acc) = quantize_layer(&bf16_layer, &cfg, EvalQuantMethod::Bf16);
                method_total_accs[m_idx].merge(&acc);
                method_layer_stats[m_idx].push(LayerQuantStats {
                    layer_index: layer_idx,
                    uses_rope,
                    mse: 0.0,
                    sqnr_db: f64::INFINITY,
                    cosine_similarity: 1.0,
                    rel_l2_err: 0.0,
                });
                apply_transformer_layer(&mut method_hiddens[m_idx], &bf16_layer, &cfg, layer_idx);
            } else {
                let (q_layer, acc) = quantize_layer(&bf16_layer, &cfg, method);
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
                apply_transformer_layer(&mut method_hiddens[m_idx], &q_layer, &cfg, layer_idx);
                drop(q_layer);
            }
        }
        drop(bf16_layer);
        peak_rss = peak_rss.max(current_rss_mb());
    }

    // Final norm + LM head projection in compact token chunks so lm_head is streamed once per chunk
    let final_norm = source.load_final_norm()?;
    let lm_head = source.load_lm_head()?;
    let eps = cfg.rms_norm_eps as f32;

    let mut nll_sum = vec![0.0_f64; methods.len()];
    let mut kl_sum = vec![0.0_f64; methods.len()];
    let mut top1_matches = vec![0usize; methods.len()];
    let mut top5_matches = vec![0usize; methods.len()];

    let mut positions: Vec<(usize, usize, usize)> = Vec::with_capacity(total_predictions);
    for (s_idx, seq) in corpus.sequences.iter().enumerate() {
        for t in 0..(seq.len() - 1) {
            positions.push((s_idx, t, seq[t + 1]));
        }
    }

    let n_methods = methods.len();
    let chunk_positions = (128 / n_methods.max(1)).max(1);
    for pos_chunk in positions.chunks(chunk_positions) {
        let mut batch_h: Vec<Vec<f32>> = Vec::with_capacity(pos_chunk.len() * n_methods);
        for &(s_idx, t, _) in pos_chunk {
            for m_idx in 0..n_methods {
                batch_h.push(rms_norm_vec(&method_hiddens[m_idx][s_idx][t], &final_norm, eps));
            }
        }
        let batch_logits = lm_head.matvec_batch_f32(&batch_h);

        for (c_idx, &(_, _, target)) in pos_chunk.iter().enumerate() {
            let base = c_idx * n_methods;
            let (ref_lsm, ref_top1, ref_top5) = log_softmax_f64_with_topk(&batch_logits[base]);
            nll_sum[0] -= ref_lsm[target];
            top1_matches[0] += 1;
            top5_matches[0] += 1;

            for m_idx in 1..n_methods {
                let (m_lsm, m_top1, _) = log_softmax_f64_with_topk(&batch_logits[base + m_idx]);
                nll_sum[m_idx] -= m_lsm[target];

                let mut kl = 0.0_f64;
                for v in 0..ref_lsm.len() {
                    let p = ref_lsm[v].exp();
                    kl += p * (ref_lsm[v] - m_lsm[v]);
                }
                kl_sum[m_idx] += kl.max(0.0);
                if m_top1 == ref_top1 {
                    top1_matches[m_idx] += 1;
                }
                if ref_top5.contains(&m_top1) {
                    top5_matches[m_idx] += 1;
                }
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
}
