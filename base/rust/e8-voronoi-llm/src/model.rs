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
    compute_hessian_channel_scales_f16, current_rss_mb, deterministic_gaussian,
    deterministic_rademacher, fwht_in_place_f64, quantize_group_e8_shell_k5,
    quantize_group_e8_shell_k5_calib, quantize_group_e8_voronoi, quantize_group_e8_voronoi_calib,
    quantize_group_iq2_xxs, quantize_group_q4_k, quantize_superblock_q2_k, sha256_hex,
    ErrorAccumulator, E8_K5_LUT_BITS,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum LinearQuantKind {
    Bf16,
    Q2K,
    Q2KWht,
    Iq2XxsProxy,
    E8_2BitVoronoiWht,
    E8_2BitLutWht,
    E8_3BitVoronoiWht,
    Q4K,
    E8_4BitVoronoiWht,
    E8_2BitVoronoiWhtCalib,
    E8_2BitLutWhtCalib,
    E8_3BitVoronoiWhtCalib,
    E8_4BitVoronoiWhtCalib,
}

impl LinearQuantKind {
    pub fn id(self) -> &'static str {
        match self {
            Self::Bf16 => "bf16",
            Self::Q2K => "q2_k",
            Self::Q2KWht => "q2_k_wht",
            Self::Iq2XxsProxy => "iq2_xxs_proxy",
            Self::E8_2BitVoronoiWht | Self::E8_2BitVoronoiWhtCalib => "e8_2bit_voronoi_wht",
            Self::E8_2BitLutWht | Self::E8_2BitLutWhtCalib => "e8_2bit_lut_wht",
            Self::E8_3BitVoronoiWht | Self::E8_3BitVoronoiWhtCalib => "e8_3bit_voronoi_wht",
            Self::Q4K => "q4_k",
            Self::E8_4BitVoronoiWht | Self::E8_4BitVoronoiWhtCalib => "e8_4bit_voronoi_wht",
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
                | Self::E8_2BitVoronoiWhtCalib
                | Self::E8_2BitLutWhtCalib
                | Self::E8_3BitVoronoiWhtCalib
                | Self::E8_4BitVoronoiWhtCalib
        )
    }

    pub fn uses_k5_lut(self) -> bool {
        matches!(self, Self::E8_2BitLutWht | Self::E8_2BitLutWhtCalib)
    }

    pub fn payload_bpw(self) -> f64 {
        match self {
            Self::Bf16 => 16.0,
            Self::Q2K | Self::Q2KWht => 2.625,
            Self::Iq2XxsProxy => 2.0625,
            Self::E8_2BitVoronoiWht
            | Self::E8_2BitVoronoiWhtCalib
            | Self::E8_2BitLutWht
            | Self::E8_2BitLutWhtCalib => 2.25,
            Self::E8_3BitVoronoiWht | Self::E8_3BitVoronoiWhtCalib => 3.25,
            Self::Q4K => 4.5,
            Self::E8_4BitVoronoiWht | Self::E8_4BitVoronoiWhtCalib => 4.25,
        }
    }

    pub fn upgrade_for_calibrated(self) -> Self {
        match self {
            Self::E8_2BitVoronoiWht => Self::E8_2BitVoronoiWhtCalib,
            Self::E8_2BitLutWht => Self::E8_2BitLutWhtCalib,
            Self::E8_3BitVoronoiWht => Self::E8_3BitVoronoiWhtCalib,
            Self::E8_4BitVoronoiWht => Self::E8_4BitVoronoiWhtCalib,
            other => other,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LayerProj {
    Q,
    K,
    V,
    O,
    Gate,
    Up,
    Down,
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
    E8_2BitLutImatrix,
    E8_2BitImatrixS,
    E8_2BitImatrixM,
    E8_3BitImatrixFull,
}

impl EvalQuantMethod {
    /// Original 9 data-free uniform methods (preserved for full backwards compatibility).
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

    /// The 4 calibrated diagonal-Hessian (`imatrix`) `E_8` recipes.
    pub fn imatrix_methods() -> Vec<Self> {
        vec![
            Self::E8_2BitLutImatrix,
            Self::E8_2BitImatrixS,
            Self::E8_2BitImatrixM,
            Self::E8_3BitImatrixFull,
        ]
    }

    /// All 13 methods (9 data-free baselines + 4 calibrated `imatrix` `E_8` recipes).
    pub fn all_with_imatrix() -> Vec<Self> {
        let mut out = Self::all();
        out.extend(Self::imatrix_methods());
        out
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
            "e8_2bit_lut_imatrix" | "e8_2bit_lut_wht_imatrix" => Ok(Self::E8_2BitLutImatrix),
            "e8_2bit_imatrix_s" => Ok(Self::E8_2BitImatrixS),
            "e8_2bit_imatrix_m" => Ok(Self::E8_2BitImatrixM),
            "e8_3bit_imatrix_full" => Ok(Self::E8_3BitImatrixFull),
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
            Self::E8_2BitLutImatrix => "e8_2bit_lut_imatrix",
            Self::E8_2BitImatrixS => "e8_2bit_imatrix_s",
            Self::E8_2BitImatrixM => "e8_2bit_imatrix_m",
            Self::E8_3BitImatrixFull => "e8_3bit_imatrix_full",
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
            Self::E8_2BitLutImatrix => "2bit_e8_lut_imatrix",
            Self::E8_2BitImatrixS | Self::E8_2BitImatrixM => "2bit_e8_mixed_imatrix",
            Self::E8_3BitImatrixFull => "3bit_e8_voronoi_imatrix",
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
                | Self::E8_2BitLutImatrix
                | Self::E8_2BitImatrixS
                | Self::E8_2BitImatrixM
                | Self::E8_3BitImatrixFull
        )
    }

    pub fn uses_imatrix(self) -> bool {
        matches!(
            self,
            Self::E8_2BitLutImatrix
                | Self::E8_2BitImatrixS
                | Self::E8_2BitImatrixM
                | Self::E8_3BitImatrixFull
        )
    }

    pub fn zero_lut(self) -> bool {
        !matches!(
            self,
            Self::E8_2BitLutWht
                | Self::E8_2BitLutImatrix
                | Self::E8_2BitImatrixS
                | Self::E8_2BitImatrixM
                | Self::E8_3BitImatrixFull
        )
    }

    pub fn proj_kind(self, proj: LayerProj, layer_idx: usize, num_layers: usize) -> LinearQuantKind {
        match self {
            Self::Bf16 => LinearQuantKind::Bf16,
            Self::Q2K => LinearQuantKind::Q2K,
            Self::Q2KWht => LinearQuantKind::Q2KWht,
            Self::Iq2XxsProxy => LinearQuantKind::Iq2XxsProxy,
            Self::E8_2BitVoronoiWht => LinearQuantKind::E8_2BitVoronoiWht,
            Self::E8_2BitLutWht => LinearQuantKind::E8_2BitLutWht,
            Self::E8_3BitVoronoiWht => LinearQuantKind::E8_3BitVoronoiWht,
            Self::Q4K => LinearQuantKind::Q4K,
            Self::E8_4BitVoronoiWht => LinearQuantKind::E8_4BitVoronoiWht,
            Self::E8_2BitLutImatrix => LinearQuantKind::E8_2BitLutWhtCalib,
            Self::E8_2BitImatrixS | Self::E8_2BitImatrixM => match proj {
                LayerProj::V => LinearQuantKind::E8_4BitVoronoiWhtCalib,
                LayerProj::Down if layer_idx == 0 || layer_idx + 1 >= num_layers => {
                    LinearQuantKind::E8_3BitVoronoiWhtCalib
                }
                _ => LinearQuantKind::E8_2BitLutWhtCalib,
            },
            Self::E8_3BitImatrixFull => LinearQuantKind::E8_3BitVoronoiWhtCalib,
        }
    }

    pub fn token_embd_kind(self, tie_word_embeddings: bool) -> LinearQuantKind {
        if tie_word_embeddings {
            return self.lm_head_kind();
        }
        match self {
            Self::E8_2BitImatrixS | Self::E8_2BitImatrixM | Self::E8_3BitImatrixFull => {
                LinearQuantKind::E8_2BitLutWhtCalib
            }
            _ => LinearQuantKind::Bf16,
        }
    }

    pub fn lm_head_kind(self) -> LinearQuantKind {
        match self {
            Self::E8_2BitImatrixS | Self::E8_3BitImatrixFull => {
                LinearQuantKind::E8_3BitVoronoiWhtCalib
            }
            Self::E8_2BitImatrixM => LinearQuantKind::E8_4BitVoronoiWhtCalib,
            _ => LinearQuantKind::Bf16,
        }
    }

    fn linear_payload_bytes(self, cfg: &TransformerConfig) -> f64 {
        let d = cfg.hidden_size as f64;
        let q = cfg.q_dim() as f64;
        let kv = cfg.kv_dim() as f64;
        let i = cfg.intermediate_size as f64;
        let n_layers = cfg.num_hidden_layers;
        let mut total = 0.0_f64;
        for l in 0..n_layers {
            total += q * d * self.proj_kind(LayerProj::Q, l, n_layers).payload_bpw() / 8.0;
            total += kv * d * self.proj_kind(LayerProj::K, l, n_layers).payload_bpw() / 8.0;
            total += kv * d * self.proj_kind(LayerProj::V, l, n_layers).payload_bpw() / 8.0;
            total += d * q * self.proj_kind(LayerProj::O, l, n_layers).payload_bpw() / 8.0;
            total += i * d * self.proj_kind(LayerProj::Gate, l, n_layers).payload_bpw() / 8.0;
            total += i * d * self.proj_kind(LayerProj::Up, l, n_layers).payload_bpw() / 8.0;
            total += d * i * self.proj_kind(LayerProj::Down, l, n_layers).payload_bpw() / 8.0;
        }
        total
    }

    fn linear_uses_k5_lut(self, cfg: &TransformerConfig) -> bool {
        let n_layers = cfg.num_hidden_layers;
        let projs = [
            LayerProj::Q,
            LayerProj::K,
            LayerProj::V,
            LayerProj::O,
            LayerProj::Gate,
            LayerProj::Up,
            LayerProj::Down,
        ];
        (0..n_layers).any(|l| {
            projs
                .iter()
                .any(|&p| self.proj_kind(p, l, n_layers).uses_k5_lut())
        })
    }

    pub fn uses_k5_lut(self, cfg: &TransformerConfig) -> bool {
        self.linear_uses_k5_lut(cfg)
            || self.token_embd_kind(cfg.tie_word_embeddings).uses_k5_lut()
            || self.lm_head_kind().uses_k5_lut()
    }

    /// Exact effective bits per linear weight, including amortized `K = 5` LUT overhead
    /// for uniform linear evaluation.
    pub fn bpw_effective(self, total_linear_weights: u64) -> f64 {
        match self {
            Self::Bf16 => 16.0,
            Self::Q2K | Self::Q2KWht => 2.625,
            Self::Iq2XxsProxy => 2.0625,
            Self::E8_2BitVoronoiWht => 2.25,
            Self::E8_2BitLutWht | Self::E8_2BitLutImatrix => {
                2.25 + E8_K5_LUT_BITS / (total_linear_weights.max(1) as f64)
            }
            Self::E8_2BitImatrixS | Self::E8_2BitImatrixM => {
                2.25 + E8_K5_LUT_BITS / (total_linear_weights.max(1) as f64)
            }
            Self::E8_3BitVoronoiWht | Self::E8_3BitImatrixFull => 3.25,
            Self::Q4K => 4.5,
            Self::E8_4BitVoronoiWht => 4.25,
        }
    }

    /// Exact config-aware effective bits per linear weight (accounts for mixed-precision `v_proj` /
    /// edge `down_proj`, shared `K = 5` LUT if used by linear layers, and FP16 `s_j` vectors for
    /// `o_proj` and `down_proj` when `uses_imatrix()`).
    pub fn linear_bpw_effective(self, cfg: &TransformerConfig) -> f64 {
        if !self.uses_imatrix() {
            return self.bpw_effective(cfg.linear_weights_total());
        }
        let lin_bytes = self.linear_payload_bytes(cfg);
        let lut_bytes = if self.linear_uses_k5_lut(cfg) {
            E8_K5_LUT_BITS / 8.0
        } else {
            0.0
        };
        let hessian_linear_bytes =
            (cfg.num_hidden_layers as f64) * ((cfg.q_dim() + cfg.intermediate_size) as f64) * 2.0;
        (lin_bytes + lut_bytes + hessian_linear_bytes) * 8.0
            / (cfg.linear_weights_total().max(1) as f64)
    }

    /// Exact evaluated full-model resident weight bytes (includes per-projection bitwidths,
    /// live quantized or BF16 `token_embd`/`lm_head`, BF16 norms/QKV biases, deployable FP16
    /// `s_j` Hessian vectors for `o_proj`/`down_proj`/`lm_head`, and shared 455 KB `K = 5` LUT
    /// once if used by any tensor).
    pub fn resident_weight_memory_bytes(
        self,
        cfg: &TransformerConfig,
        has_qkv_bias: bool,
    ) -> f64 {
        if !self.uses_imatrix() {
            let lin_w = cfg.linear_weights_total();
            let bpw = self.bpw_effective(lin_w);
            let lin_bytes = (lin_w as f64) * bpw / 8.0;
            let emb_bytes = (cfg.embed_params_total() as f64) * 2.0;
            let norm_bytes = (cfg.norm_and_bias_params_total(has_qkv_bias) as f64) * 2.0;
            return lin_bytes + emb_bytes + norm_bytes;
        }

        let lin_bytes = self.linear_payload_bytes(cfg);
        let one_emb = (cfg.vocab_size as f64) * (cfg.hidden_size as f64);
        let emb_bytes = if cfg.tie_word_embeddings {
            one_emb * self.lm_head_kind().payload_bpw() / 8.0
        } else {
            one_emb * self.token_embd_kind(false).payload_bpw() / 8.0
                + one_emb * self.lm_head_kind().payload_bpw() / 8.0
        };
        let norm_bytes = (cfg.norm_and_bias_params_total(has_qkv_bias) as f64) * 2.0;
        let lut_bytes = if self.uses_k5_lut(cfg) {
            E8_K5_LUT_BITS / 8.0
        } else {
            0.0
        };
        // `attn_in` and `mlp_in` scales fold into `input_layernorm` and `post_attention_layernorm`
        // at zero extra bytes; `o_proj`, `down_proj`, and quantized `lm_head` store explicit FP16 `s_j`.
        let mut hessian_bytes =
            (cfg.num_hidden_layers as f64) * ((cfg.q_dim() + cfg.intermediate_size) as f64) * 2.0;
        if self.lm_head_kind() != LinearQuantKind::Bf16 {
            hessian_bytes += (cfg.hidden_size as f64) * 2.0;
        }
        lin_bytes + emb_bytes + norm_bytes + lut_bytes + hessian_bytes
    }

    /// Resident full-model weight memory (decimal GB = bytes / 1e9) matching the exact evaluated tensors.
    pub fn resident_weight_memory_gb(
        self,
        cfg: &TransformerConfig,
        has_qkv_bias: bool,
    ) -> f64 {
        self.resident_weight_memory_bytes(cfg, has_qkv_bias) / 1e9
    }

    /// Exact full-model resident bitrate (`resident_weight_memory_bytes * 8 / total_params`).
    pub fn resident_full_model_bpw(
        self,
        cfg: &TransformerConfig,
        has_qkv_bias: bool,
    ) -> f64 {
        let bytes = self.resident_weight_memory_bytes(cfg, has_qkv_bias);
        bytes * 8.0 / (cfg.total_params(has_qkv_bias).max(1) as f64)
    }

    /// Projected full-model weight memory (GB) when embeddings/lm_head are quantized.
    /// For full-model quantized recipes (`e8_2bit_imatrix_s`, `e8_2bit_imatrix_m`,
    /// `e8_3bit_imatrix_full`), this equals `resident_weight_memory_gb` exactly.
    pub fn fully_quantized_model_gb(
        self,
        cfg: &TransformerConfig,
        has_qkv_bias: bool,
    ) -> f64 {
        if self.lm_head_kind() != LinearQuantKind::Bf16 {
            return self.resident_weight_memory_gb(cfg, has_qkv_bias);
        }
        if self == Self::E8_2BitLutImatrix {
            let lin_bytes = self.linear_payload_bytes(cfg);
            let emb_bytes = (cfg.embed_params_total() as f64) * 2.25 / 8.0;
            let norm_bytes = (cfg.norm_and_bias_params_total(has_qkv_bias) as f64) * 2.0;
            let lut_bytes = E8_K5_LUT_BITS / 8.0;
            let hessian_bytes = ((cfg.num_hidden_layers as f64)
                * ((cfg.q_dim() + cfg.intermediate_size) as f64)
                + (cfg.hidden_size as f64))
                * 2.0;
            return (lin_bytes + emb_bytes + norm_bytes + lut_bytes + hessian_bytes) / 1e9;
        }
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

    /// Decode `sr` contiguous rows starting at `r0` into row-major `dst[..sr * cols]`.
    pub fn decode_strip_f32(&self, r0: usize, sr: usize, dst: &mut [f32]) {
        let cols = self.cols();
        assert_eq!(dst.len(), sr * cols);
        match self {
            Self::Bf16 { data, .. } => {
                let src_slice = &data[r0 * cols..(r0 + sr) * cols];
                if sr * cols >= 65_536 {
                    dst.par_chunks_exact_mut(cols)
                        .zip(src_slice.par_chunks_exact(cols))
                        .for_each(|(dst_row, src_row)| {
                            for c in 0..cols {
                                dst_row[c] = f32::from_bits((src_row[c] as u32) << 16);
                            }
                        });
                } else {
                    for i in 0..(sr * cols) {
                        dst[i] = f32::from_bits((src_slice[i] as u32) << 16);
                    }
                }
            }
            Self::F16 { data, .. } => {
                let src_slice = &data[r0 * cols..(r0 + sr) * cols];
                if sr * cols >= 65_536 {
                    dst.par_chunks_exact_mut(cols)
                        .zip(src_slice.par_chunks_exact(cols))
                        .for_each(|(dst_row, src_row)| {
                            for c in 0..cols {
                                dst_row[c] = f16::from_bits(src_row[c]).to_f32();
                            }
                        });
                } else {
                    for i in 0..(sr * cols) {
                        dst[i] = f16::from_bits(src_slice[i]).to_f32();
                    }
                }
            }
            Self::F32 { data, .. } => {
                dst.copy_from_slice(&data[r0 * cols..(r0 + sr) * cols]);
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
            Self::Bf16 { .. } | Self::F16 { .. } => {
                let mut strip_w = vec![0.0_f32; STRIP_ROWS.min(rows) * cols];
                let mut r0 = 0usize;
                while r0 < rows {
                    let sr = (rows - r0).min(STRIP_ROWS);
                    let dst_slice = &mut strip_w[..sr * cols];
                    self.decode_strip_f32(r0, sr, dst_slice);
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

fn precompute_wht64_matrix_f64(
    w: &[f32],
    rows: usize,
    cols: usize,
    signs: &[f64],
    scales: Option<&[f64]>,
) -> Vec<f64> {
    assert_eq!(w.len(), rows * cols);
    assert_eq!(signs.len(), cols);
    if let Some(s) = scales {
        assert_eq!(s.len(), cols);
    }
    let mut w_rot = vec![0.0_f64; rows * cols];
    let transform_row = |(r, dst_row): (usize, &mut [f64])| {
        let src_row = &w[r * cols..(r + 1) * cols];
        if let Some(s) = scales {
            for c in 0..cols {
                dst_row[c] = (src_row[c] as f64) * s[c] * signs[c];
            }
        } else {
            for c in 0..cols {
                dst_row[c] = (src_row[c] as f64) * signs[c];
            }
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

/// Per-layer diagonal input activation energy `h_j = (1 / N_tok) * sum_t x_{t,j}^2`
/// collected from a single BF16 forward pass over a disjoint calibration corpus.
#[derive(Debug, Clone)]
pub struct LayerActivationEnergy {
    pub attn_in: Vec<f64>,
    pub o_in: Vec<f64>,
    pub mlp_in: Vec<f64>,
    pub down_in: Vec<f64>,
}

impl LayerActivationEnergy {
    fn zeros(cfg: &TransformerConfig) -> Self {
        Self {
            attn_in: vec![0.0_f64; cfg.hidden_size],
            o_in: vec![0.0_f64; cfg.q_dim()],
            mlp_in: vec![0.0_f64; cfg.hidden_size],
            down_in: vec![0.0_f64; cfg.intermediate_size],
        }
    }

    fn normalize(&mut self, n_tokens: usize) {
        let inv = 1.0_f64 / (n_tokens.max(1) as f64);
        for v in &mut self.attn_in {
            *v *= inv;
        }
        for v in &mut self.o_in {
            *v *= inv;
        }
        for v in &mut self.mlp_in {
            *v *= inv;
        }
        for v in &mut self.down_in {
            *v *= inv;
        }
    }
}

/// Full-model calibration diagonal-Hessian statistics across all layers plus `lm_head`.
#[derive(Debug, Clone)]
pub struct CalibrationStats {
    pub corpus_name: String,
    pub calib_tokens: usize,
    pub layers: Vec<LayerActivationEnergy>,
    pub lm_head_in: Vec<f64>,
}

struct LayerHessianScales {
    attn_in: Vec<f64>,
    o_in: Vec<f64>,
    mlp_in: Vec<f64>,
    down_in: Vec<f64>,
}

impl LayerHessianScales {
    fn from_energy(energy: &LayerActivationEnergy) -> Self {
        Self {
            attn_in: compute_hessian_channel_scales_f16(&energy.attn_in),
            o_in: compute_hessian_channel_scales_f16(&energy.o_in),
            mlp_in: compute_hessian_channel_scales_f16(&energy.mlp_in),
            down_in: compute_hessian_channel_scales_f16(&energy.down_in),
        }
    }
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
    fn from_layer(
        src: &TransformerLayerWeights,
        cfg: &TransformerConfig,
        scales: Option<&LayerHessianScales>,
    ) -> Self {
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
            q_proj: precompute_wht64_matrix_f64(
                &src.q_proj,
                q_dim,
                d,
                &signs_d,
                scales.map(|s| s.attn_in.as_slice()),
            ),
            k_proj: precompute_wht64_matrix_f64(
                &src.k_proj,
                kv_dim,
                d,
                &signs_d,
                scales.map(|s| s.attn_in.as_slice()),
            ),
            v_proj: precompute_wht64_matrix_f64(
                &src.v_proj,
                kv_dim,
                d,
                &signs_d,
                scales.map(|s| s.attn_in.as_slice()),
            ),
            o_proj: precompute_wht64_matrix_f64(
                &src.o_proj,
                d,
                q_dim,
                &signs_q,
                scales.map(|s| s.o_in.as_slice()),
            ),
            gate_proj: precompute_wht64_matrix_f64(
                &src.gate_proj,
                i_dim,
                d,
                &signs_d,
                scales.map(|s| s.mlp_in.as_slice()),
            ),
            up_proj: precompute_wht64_matrix_f64(
                &src.up_proj,
                i_dim,
                d,
                &signs_d,
                scales.map(|s| s.mlp_in.as_slice()),
            ),
            down_proj: precompute_wht64_matrix_f64(
                &src.down_proj,
                d,
                i_dim,
                &signs_i,
                scales.map(|s| s.down_in.as_slice()),
            ),
        }
    }
}

fn quantize_row_kind_f64(work: &[f64], q_work: &mut [f64], kind: LinearQuantKind) {
    let cols = work.len();
    match kind {
        LinearQuantKind::Bf16 => unreachable!(),
        LinearQuantKind::Iq2XxsProxy => {
            if cols >= 256 && cols % 256 == 0 {
                for sb in 0..(cols / 256) {
                    let off = sb * 256;
                    quantize_group_iq2_xxs(&work[off..off + 256], &mut q_work[off..off + 256]);
                }
            } else {
                quantize_group_iq2_xxs(work, q_work);
            }
        }
        LinearQuantKind::Q2K | LinearQuantKind::Q2KWht => {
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
        LinearQuantKind::E8_2BitVoronoiWht => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_voronoi(&work[off..off + 64], 2, &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        LinearQuantKind::E8_2BitVoronoiWhtCalib => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_voronoi_calib(
                    &work[off..off + 64],
                    2,
                    &mut q_work[off..off + 64],
                );
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        LinearQuantKind::E8_2BitLutWht => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_shell_k5(&work[off..off + 64], &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        LinearQuantKind::E8_2BitLutWhtCalib => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_shell_k5_calib(&work[off..off + 64], &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        LinearQuantKind::E8_3BitVoronoiWht => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_voronoi(&work[off..off + 64], 3, &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        LinearQuantKind::E8_3BitVoronoiWhtCalib => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_voronoi_calib(
                    &work[off..off + 64],
                    3,
                    &mut q_work[off..off + 64],
                );
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        LinearQuantKind::Q4K => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_q4_k(&work[off..off + 64], None, &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        LinearQuantKind::E8_4BitVoronoiWht => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_voronoi(&work[off..off + 64], 4, &mut q_work[off..off + 64]);
            }
            let rem = (cols / 64) * 64;
            if rem < cols {
                q_work[rem..cols].copy_from_slice(&work[rem..cols]);
            }
        }
        LinearQuantKind::E8_4BitVoronoiWhtCalib => {
            for g in 0..(cols / 64) {
                let off = g * 64;
                quantize_group_e8_voronoi_calib(
                    &work[off..off + 64],
                    4,
                    &mut q_work[off..off + 64],
                );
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

/// Core row-parallel linear matrix quantizer supporting optional precomputed WHT64 cache and
/// optional FP16-rounded diagonal-Hessian column scales `s_vec` (`W_scaled[i, j] = W[i, j] * s_j`
/// before WHT64 + `E_8`, and `W_hat[i, j] = W_scaled_hat[i, j] / s_j` after inverse WHT64).
pub(crate) fn quantize_linear_matrix_kind_f32(
    w: &[f32],
    precomputed_wht: Option<&[f64]>,
    rows: usize,
    cols: usize,
    kind: LinearQuantKind,
    s_vec: Option<&[f64]>,
) -> (Vec<f32>, ErrorAccumulator) {
    assert_eq!(w.len(), rows * cols);
    if let Some(s) = s_vec {
        assert_eq!(s.len(), cols);
    }
    if kind == LinearQuantKind::Bf16 {
        return (w.to_vec(), accumulate_slice_energy(w));
    }

    let uses_wht = kind.uses_wht();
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
            quantize_row_kind_f64(rot_row, q_work, kind);
            let mut acc = ErrorAccumulator::default();
            if s_vec.is_none() {
                // WHT64 + Rademacher signs is orthogonal, so MSE / SQNR / cosine in WHT domain
                // matches original domain up to Parseval (~1e-15).
                acc.add(rot_row, q_work);
            }
            for b in 0..(cols / 64) {
                fwht_in_place_f64(&mut q_work[b * 64..(b + 1) * 64]);
            }
            if let Some(s) = s_vec {
                let src_row = &w[r * cols..(r + 1) * cols];
                acc.count = cols;
                for c in 0..cols {
                    let orig = src_row[c] as f64;
                    let rec = (q_work[c] * signs[c]) / s[c];
                    out_row[c] = rec as f32;
                    let d = orig - rec;
                    acc.err_sq += d * d;
                    acc.sig_sq += orig * orig;
                    acc.hat_sq += rec * rec;
                    acc.dot += orig * rec;
                }
            } else {
                for c in 0..cols {
                    out_row[c] = (q_work[c] * signs[c]) as f32;
                }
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
                    if let Some(s) = s_vec {
                        for c in 0..cols {
                            work[c] = (src_row[c] as f64) * s[c] * signs[c];
                        }
                    } else {
                        for c in 0..cols {
                            work[c] = (src_row[c] as f64) * signs[c];
                        }
                    }
                    for b in 0..(cols / 64) {
                        fwht_in_place_f64(&mut work[b * 64..(b + 1) * 64]);
                    }
                } else if let Some(s) = s_vec {
                    for c in 0..cols {
                        work[c] = (src_row[c] as f64) * s[c];
                    }
                } else {
                    for c in 0..cols {
                        work[c] = src_row[c] as f64;
                    }
                }
                quantize_row_kind_f64(work, q_work, kind);
                let mut acc = ErrorAccumulator::default();
                if s_vec.is_none() {
                    acc.add(work, q_work);
                }
                if uses_wht {
                    for b in 0..(cols / 64) {
                        fwht_in_place_f64(&mut q_work[b * 64..(b + 1) * 64]);
                    }
                    if let Some(s) = s_vec {
                        acc.count = cols;
                        for c in 0..cols {
                            let orig = src_row[c] as f64;
                            let rec = (q_work[c] * signs[c]) / s[c];
                            out_row[c] = rec as f32;
                            let d = orig - rec;
                            acc.err_sq += d * d;
                            acc.sig_sq += orig * orig;
                            acc.hat_sq += rec * rec;
                            acc.dot += orig * rec;
                        }
                    } else {
                        for c in 0..cols {
                            out_row[c] = (q_work[c] * signs[c]) as f32;
                        }
                    }
                } else if let Some(s) = s_vec {
                    acc.count = cols;
                    for c in 0..cols {
                        let orig = src_row[c] as f64;
                        let rec = q_work[c] / s[c];
                        out_row[c] = rec as f32;
                        let d = orig - rec;
                        acc.err_sq += d * d;
                        acc.sig_sq += orig * orig;
                        acc.hat_sq += rec * rec;
                        acc.dot += orig * rec;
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

/// Quantize a `[rows, cols]` weight matrix under `method` with optional diagonal-Hessian input
/// activation energy vector `h_vec` (`[cols]`). When `h_vec` is `None` for any data-free method,
/// behavior is identical to data-free RTN. When `h_vec` is `Some(h)`, columns are pre-scaled
/// by FP16-rounded `s_j = round_f16(clamp((h_j / mean_h + 1e-3)^{1/4}, 0.25, 4.0))` before
/// WHT64 + `E_8` quantization (with calibrated multiplier grids) and unscaled by `1 / s_j` after
/// inverse WHT64.
pub fn quantize_linear_matrix_f32(
    w: &[f32],
    rows: usize,
    cols: usize,
    method: EvalQuantMethod,
    h_vec: Option<&[f64]>,
) -> (Vec<f32>, ErrorAccumulator) {
    let base_kind = method.proj_kind(LayerProj::Q, 0, 1);
    let kind = if h_vec.is_some() {
        base_kind.upgrade_for_calibrated()
    } else {
        base_kind
    };
    let s_vec = h_vec.map(compute_hessian_channel_scales_f16);
    quantize_linear_matrix_kind_f32(w, None, rows, cols, kind, s_vec.as_deref())
}

/// Quantize a subset of embedding rows (`token_id -> Vec<f32>`).
/// Because `WHT64 + E_8` (with optional column-only `s_j`) operates independently on each
/// `hidden_size`-length row, quantizing the unique token rows appearing in a corpus produces
/// bit-for-bit identical vectors to quantizing the full `[vocab_size, hidden_size]` table.
pub fn quantize_embedding_rows_map(
    embed_map: &BTreeMap<usize, Vec<f32>>,
    hidden_size: usize,
    kind: LinearQuantKind,
    h_vec: Option<&[f64]>,
) -> (BTreeMap<usize, Vec<f32>>, ErrorAccumulator) {
    if kind == LinearQuantKind::Bf16 || embed_map.is_empty() {
        let mut acc = ErrorAccumulator::default();
        for row in embed_map.values() {
            acc.merge(&accumulate_slice_energy(row));
        }
        return (embed_map.clone(), acc);
    }
    let keys: Vec<usize> = embed_map.keys().copied().collect();
    let n_rows = keys.len();
    let mut flat = Vec::with_capacity(n_rows * hidden_size);
    for &tid in &keys {
        let row = &embed_map[&tid];
        assert_eq!(row.len(), hidden_size);
        flat.extend_from_slice(row);
    }
    let s_vec = h_vec.map(compute_hessian_channel_scales_f16);
    let (q_flat, acc) =
        quantize_linear_matrix_kind_f32(&flat, None, n_rows, hidden_size, kind, s_vec.as_deref());
    let mut out = BTreeMap::new();
    for (idx, &tid) in keys.iter().enumerate() {
        out.insert(tid, q_flat[idx * hidden_size..(idx + 1) * hidden_size].to_vec());
    }
    (out, acc)
}

struct QuantizedLayerCache {
    q_proj: (LinearQuantKind, Vec<f32>, ErrorAccumulator),
    k_proj: (LinearQuantKind, Vec<f32>, ErrorAccumulator),
    v_proj: (LinearQuantKind, Vec<f32>, ErrorAccumulator),
    o_proj: (LinearQuantKind, Vec<f32>, ErrorAccumulator),
    gate_proj: (LinearQuantKind, Vec<f32>, ErrorAccumulator),
    up_proj: (LinearQuantKind, Vec<f32>, ErrorAccumulator),
    down_proj: (LinearQuantKind, Vec<f32>, ErrorAccumulator),
}

fn quantize_layer_with_reuse(
    src: &TransformerLayerWeights,
    wht_cache: Option<&WhtLayerCache>,
    scales: Option<&LayerHessianScales>,
    prev_cache: Option<QuantizedLayerCache>,
    cfg: &TransformerConfig,
    layer_idx: usize,
    method: EvalQuantMethod,
) -> (TransformerLayerWeights, ErrorAccumulator, [LinearQuantKind; 7], [ErrorAccumulator; 7]) {
    let d = cfg.hidden_size;
    let q_dim = cfg.q_dim();
    let kv_dim = cfg.kv_dim();
    let i_dim = cfg.intermediate_size;
    let n_layers = cfg.num_hidden_layers;

    let k_q = method.proj_kind(LayerProj::Q, layer_idx, n_layers);
    let k_k = method.proj_kind(LayerProj::K, layer_idx, n_layers);
    let k_v = method.proj_kind(LayerProj::V, layer_idx, n_layers);
    let k_o = method.proj_kind(LayerProj::O, layer_idx, n_layers);
    let k_g = method.proj_kind(LayerProj::Gate, layer_idx, n_layers);
    let k_u = method.proj_kind(LayerProj::Up, layer_idx, n_layers);
    let k_d = method.proj_kind(LayerProj::Down, layer_idx, n_layers);

    let (p_q, p_k, p_v, p_o, p_g, p_u, p_d) = match prev_cache {
        Some(c) => (
            Some(c.q_proj),
            Some(c.k_proj),
            Some(c.v_proj),
            Some(c.o_proj),
            Some(c.gate_proj),
            Some(c.up_proj),
            Some(c.down_proj),
        ),
        None => (None, None, None, None, None, None, None),
    };

    let take_or_quant = |prev: Option<(LinearQuantKind, Vec<f32>, ErrorAccumulator)>,
                         raw: &[f32],
                         wht: Option<&[f64]>,
                         rows: usize,
                         cols: usize,
                         want: LinearQuantKind,
                         s_opt: Option<&[f64]>|
     -> (Vec<f32>, ErrorAccumulator) {
        if let Some((pk, vec, acc)) = prev {
            if pk == want {
                return (vec, acc);
            }
            drop(vec);
        }
        quantize_linear_matrix_kind_f32(raw, wht, rows, cols, want, s_opt)
    };

    let (q_proj, a_q) = take_or_quant(
        p_q,
        &src.q_proj,
        wht_cache.map(|c| c.q_proj.as_slice()),
        q_dim,
        d,
        k_q,
        scales.map(|s| s.attn_in.as_slice()),
    );
    let (k_proj, a_k) = take_or_quant(
        p_k,
        &src.k_proj,
        wht_cache.map(|c| c.k_proj.as_slice()),
        kv_dim,
        d,
        k_k,
        scales.map(|s| s.attn_in.as_slice()),
    );
    let (v_proj, a_v) = take_or_quant(
        p_v,
        &src.v_proj,
        wht_cache.map(|c| c.v_proj.as_slice()),
        kv_dim,
        d,
        k_v,
        scales.map(|s| s.attn_in.as_slice()),
    );
    let (o_proj, a_o) = take_or_quant(
        p_o,
        &src.o_proj,
        wht_cache.map(|c| c.o_proj.as_slice()),
        d,
        q_dim,
        k_o,
        scales.map(|s| s.o_in.as_slice()),
    );
    let (gate_proj, a_g) = take_or_quant(
        p_g,
        &src.gate_proj,
        wht_cache.map(|c| c.gate_proj.as_slice()),
        i_dim,
        d,
        k_g,
        scales.map(|s| s.mlp_in.as_slice()),
    );
    let (up_proj, a_u) = take_or_quant(
        p_u,
        &src.up_proj,
        wht_cache.map(|c| c.up_proj.as_slice()),
        i_dim,
        d,
        k_u,
        scales.map(|s| s.mlp_in.as_slice()),
    );
    let (down_proj, a_d) = take_or_quant(
        p_d,
        &src.down_proj,
        wht_cache.map(|c| c.down_proj.as_slice()),
        d,
        i_dim,
        k_d,
        scales.map(|s| s.down_in.as_slice()),
    );

    let mut acc = ErrorAccumulator::default();
    for a in [&a_q, &a_k, &a_v, &a_o, &a_g, &a_u, &a_d] {
        acc.merge(a);
    }
    let layer = TransformerLayerWeights {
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
    };
    (
        layer,
        acc,
        [k_q, k_k, k_v, k_o, k_g, k_u, k_d],
        [a_q, a_k, a_v, a_o, a_g, a_u, a_d],
    )
}

fn accumulate_channel_sq_f32(flat: &[f32], n_tokens: usize, dim: usize, dst: &mut [f64]) {
    assert_eq!(flat.len(), n_tokens * dim);
    assert_eq!(dst.len(), dim);
    if n_tokens == 0 || dim == 0 {
        return;
    }
    if n_tokens * dim >= 65_536 && n_tokens >= 64 {
        let chunk_toks = (n_tokens / rayon::current_num_threads().max(1)).clamp(32, 256);
        let partials: Vec<Vec<f64>> = flat
            .par_chunks(chunk_toks * dim)
            .map(|chunk| {
                let mut local = vec![0.0_f64; dim];
                for row in chunk.chunks_exact(dim) {
                    for j in 0..dim {
                        let v = row[j] as f64;
                        local[j] += v * v;
                    }
                }
                local
            })
            .collect();
        for local in &partials {
            for j in 0..dim {
                dst[j] += local[j];
            }
        }
    } else {
        for row in flat.chunks_exact(dim) {
            for j in 0..dim {
                let v = row[j] as f64;
                dst[j] += v * v;
            }
        }
    }
}

fn apply_transformer_layer_with_stats(
    hidden_seqs: &mut [Vec<Vec<f32>>],
    layer: &TransformerLayerWeights,
    cfg: &TransformerConfig,
    layer_idx: usize,
    rope_cache: &RopeCache,
    mut energy: Option<&mut LayerActivationEnergy>,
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
        if let Some(ref mut e) = energy {
            accumulate_channel_sq_f32(&normed1_flat, total_tokens, d, &mut e.attn_in);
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
        if let Some(ref mut e) = energy {
            accumulate_channel_sq_f32(&attn_out_flat, total_tokens, q_dim, &mut e.o_in);
        }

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
        if let Some(ref mut e) = energy {
            accumulate_channel_sq_f32(&normed2_flat, total_tokens, d, &mut e.mlp_in);
        }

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
        if let Some(ref mut e) = energy {
            accumulate_channel_sq_f32(&act_flat, total_tokens, i_dim, &mut e.down_in);
        }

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

fn apply_transformer_layer(
    hidden_seqs: &mut [Vec<Vec<f32>>],
    layer: &TransformerLayerWeights,
    cfg: &TransformerConfig,
    layer_idx: usize,
    rope_cache: &RopeCache,
) {
    apply_transformer_layer_with_stats(hidden_seqs, layer, cfg, layer_idx, rope_cache, None);
}

/// Run ONE BF16 forward pass over a disjoint calibration token corpus and accumulate exact
/// per-input-channel activation energy `h_j = (1 / N_tok) * sum_t x_{t,j}^2` for all 4 input
/// streams per layer (`attn_in`, `o_in`, `mlp_in`, `down_in`) plus `lm_head_in`.
pub fn collect_calibration_stats<S: LayerWeightSource>(
    source: &mut S,
    calib_corpus: &TokenCorpus,
    max_layers: Option<usize>,
) -> Result<CalibrationStats, String> {
    if calib_corpus.sequences.is_empty() {
        return Err("calibration corpus has zero sequences".into());
    }
    let cfg = source.config().clone();
    let layers_evaluated = max_layers
        .map(|m| m.min(cfg.num_hidden_layers).max(1))
        .unwrap_or(cfg.num_hidden_layers);

    let mut unique_ids = BTreeSet::new();
    let mut calib_tokens = 0usize;
    let mut max_seq_len = 0usize;
    for seq in &calib_corpus.sequences {
        if seq.is_empty() {
            continue;
        }
        calib_tokens += seq.len();
        max_seq_len = max_seq_len.max(seq.len());
        for &tid in seq {
            if tid >= cfg.vocab_size {
                return Err(format!(
                    "calibration token id {tid} exceeds vocab_size {}",
                    cfg.vocab_size
                ));
            }
            unique_ids.insert(tid);
        }
    }
    if calib_tokens == 0 {
        return Err("calibration corpus has zero tokens".into());
    }

    let unique_vec: Vec<usize> = unique_ids.into_iter().collect();
    let embed_map = source.load_embedding_rows(&unique_vec)?;
    let mut calib_hiddens: Vec<Vec<Vec<f32>>> = calib_corpus
        .sequences
        .iter()
        .filter(|s| !s.is_empty())
        .map(|seq| {
            seq.iter()
                .map(|tid| embed_map.get(tid).expect("loaded calib embedding").clone())
                .collect()
        })
        .collect();
    drop(embed_map);

    let rope_cache = RopeCache::new(max_seq_len, cfg.head_dim, cfg.rope_theta);
    let mut layers = Vec::with_capacity(layers_evaluated);
    for layer_idx in 0..layers_evaluated {
        let bf16_layer = source.load_layer(layer_idx)?;
        let mut layer_energy = LayerActivationEnergy::zeros(&cfg);
        apply_transformer_layer_with_stats(
            &mut calib_hiddens,
            &bf16_layer,
            &cfg,
            layer_idx,
            &rope_cache,
            Some(&mut layer_energy),
        );
        layer_energy.normalize(calib_tokens);
        layers.push(layer_energy);
        drop(bf16_layer);
    }

    let final_norm = source.load_final_norm()?;
    let eps = cfg.rms_norm_eps as f32;
    let d = cfg.hidden_size;
    let mut lm_head_in = vec![0.0_f64; d];
    let mut normed_tmp = vec![0.0_f32; d];
    for seq in &calib_hiddens {
        for h in seq {
            rms_norm_into(h, &final_norm, eps, &mut normed_tmp);
            for j in 0..d {
                let v = normed_tmp[j] as f64;
                lm_head_in[j] += v * v;
            }
        }
    }
    let inv_tok = 1.0_f64 / (calib_tokens as f64);
    for v in &mut lm_head_in {
        *v *= inv_tok;
    }

    Ok(CalibrationStats {
        corpus_name: calib_corpus.corpus_name.clone(),
        calib_tokens,
        layers,
        lm_head_in,
    })
}

/// Compute reference `(log_softmax, probs, top1_id, top5_ids)` in one `exp` pass (used as brute-force
/// reference oracle in unit tests verifying exact parity of the tiled streaming LM-head evaluator).
#[cfg(test)]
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

/// Allocation-free `(log_sum_exp, top1_id)` reference helper (used in unit tests).
#[cfg(test)]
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
    pub uses_imatrix: bool,
    pub zero_lut: bool,
    pub token_embd_quant: String,
    pub lm_head_quant: String,
    pub bpw_effective: f64,
    pub resident_full_model_bpw: f64,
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
    pub calib_corpus_name: Option<String>,
    pub calib_tokens: usize,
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
    eval_perplexity_tokens_with_calib(source, corpus, requested_methods, max_layers, 0, None)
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
    eval_perplexity_tokens_with_calib(
        source,
        corpus,
        requested_methods,
        max_layers,
        eval_start_offset,
        None,
    )
}

fn has_same_transformer_body(
    a: EvalQuantMethod,
    b: EvalQuantMethod,
    cfg: &TransformerConfig,
    layers_evaluated: usize,
) -> bool {
    if a.token_embd_kind(cfg.tie_word_embeddings) != b.token_embd_kind(cfg.tie_word_embeddings) {
        return false;
    }
    if a.uses_imatrix() != b.uses_imatrix() {
        return false;
    }
    let projs = [
        LayerProj::Q,
        LayerProj::K,
        LayerProj::V,
        LayerProj::O,
        LayerProj::Gate,
        LayerProj::Up,
        LayerProj::Down,
    ];
    for l in 0..layers_evaluated {
        for p in projs {
            if a.proj_kind(p, l, cfg.num_hidden_layers)
                != b.proj_kind(p, l, cfg.num_hidden_layers)
            {
                return false;
            }
        }
    }
    true
}

/// Evaluate exact layer-by-layer quantized transformer perplexity with optional `eval_start_offset`
/// and optional disjoint calibration token corpus (`calib_corpus`) for diagonal-Hessian (`imatrix`)
/// channel pre-scaling plus live quantized `token_embd` and tiled `2048`-row streaming `lm_head`.
pub fn eval_perplexity_tokens_with_calib<S: LayerWeightSource>(
    source: &mut S,
    corpus: &TokenCorpus,
    requested_methods: &[EvalQuantMethod],
    max_layers: Option<usize>,
    eval_start_offset: usize,
    calib_corpus: Option<&TokenCorpus>,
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

    let mut peak_rss = current_rss_mb();

    // Run ONE BF16 calibration forward pass when `--calib-tokens-json` is provided and at least one
    // `*_imatrix*` method is selected.
    let any_imatrix = methods.iter().any(|m| m.uses_imatrix());
    let calib_stats: Option<CalibrationStats> = if any_imatrix {
        if let Some(calib) = calib_corpus {
            let stats = collect_calibration_stats(source, calib, max_layers)?;
            peak_rss = peak_rss.max(current_rss_mb());
            Some(stats)
        } else {
            eprintln!(
                "WARN: imatrix method(s) selected without --calib-tokens-json; falling back to unit Hessian scales (s_j = 1.0)"
            );
            None
        }
    } else {
        None
    };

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

    // Deduplicate methods that share an identical `(token_embd, transformer layers)` body
    // (e.g. `e8_2bit_imatrix_s` and `e8_2bit_imatrix_m` differ only in `lm_head`).
    let n_methods = methods.len();
    let mut body_source: Vec<usize> = (0..n_methods).collect();
    for m_idx in 0..n_methods {
        for prev in 0..m_idx {
            if has_same_transformer_body(methods[prev], methods[m_idx], &cfg, layers_evaluated) {
                body_source[m_idx] = prev;
                break;
            }
        }
    }

    // Load unique token_embd rows and quantize once per unique `(embd_kind, uses_tied_lm_head_h)`.
    let unique_vec: Vec<usize> = unique_ids.into_iter().collect();
    let embed_map = source.load_embedding_rows(&unique_vec)?;
    let mut quant_embed_cache: BTreeMap<(LinearQuantKind, bool), BTreeMap<usize, Vec<f32>>> =
        BTreeMap::new();
    let mut method_hiddens: Vec<Option<Vec<Vec<Vec<f32>>>>> = vec![None; n_methods];
    for m_idx in 0..n_methods {
        if body_source[m_idx] != m_idx {
            continue;
        }
        let method = methods[m_idx];
        let emb_kind = method.token_embd_kind(cfg.tie_word_embeddings);
        let use_tied_h =
            cfg.tie_word_embeddings && method.uses_imatrix() && calib_stats.is_some();
        let active_map: &BTreeMap<usize, Vec<f32>> = if emb_kind == LinearQuantKind::Bf16 {
            &embed_map
        } else {
            let key = (emb_kind, use_tied_h);
            if !quant_embed_cache.contains_key(&key) {
                let h_opt = if use_tied_h {
                    calib_stats.as_ref().map(|s| s.lm_head_in.as_slice())
                } else {
                    None
                };
                let (q_map, _) =
                    quantize_embedding_rows_map(&embed_map, cfg.hidden_size, emb_kind, h_opt);
                quant_embed_cache.insert(key, q_map);
            }
            quant_embed_cache.get(&key).expect("cached quantized embed")
        };
        let init_seqs: Vec<Vec<Vec<f32>>> = corpus
            .sequences
            .iter()
            .map(|seq| {
                seq.iter()
                    .map(|tid| active_map.get(tid).expect("loaded embedding").clone())
                    .collect()
            })
            .collect();
        method_hiddens[m_idx] = Some(init_seqs);
    }
    drop(quant_embed_cache);
    drop(embed_map);

    let mut method_total_accs: Vec<ErrorAccumulator> =
        vec![ErrorAccumulator::default(); n_methods];
    let mut method_layer_stats: Vec<Vec<LayerQuantStats>> = (0..n_methods)
        .map(|_| Vec::with_capacity(layers_evaluated))
        .collect();

    let rope_cache = RopeCache::new(max_seq_len, cfg.head_dim, cfg.rope_theta);

    // Split unique-body methods into data-free vs imatrix phases so at most ONE WhtLayerCache
    // (unscaled OR Hessian-scaled) is ever resident in RAM at a time.
    let non_imatrix_unique: Vec<usize> = (0..n_methods)
        .filter(|&m_idx| body_source[m_idx] == m_idx && !methods[m_idx].uses_imatrix())
        .collect();
    let mut imatrix_unique: Vec<usize> = (0..n_methods)
        .filter(|&m_idx| body_source[m_idx] == m_idx && methods[m_idx].uses_imatrix())
        .collect();
    // Order imatrix unique bodies to maximize consecutive projection reuse:
    // `e8_2bit_lut_imatrix` -> `e8_2bit_imatrix_s`/`_m` -> `e8_3bit_imatrix_full`.
    imatrix_unique.sort_by_key(|&m_idx| match methods[m_idx] {
        EvalQuantMethod::E8_2BitLutImatrix => 0u8,
        EvalQuantMethod::E8_2BitImatrixS => 1u8,
        EvalQuantMethod::E8_2BitImatrixM => 2u8,
        EvalQuantMethod::E8_3BitImatrixFull => 3u8,
        _ => 4u8,
    });
    let non_imatrix_wht_count = non_imatrix_unique
        .iter()
        .filter(|&&m_idx| methods[m_idx].uses_wht())
        .count();

    // Stream layer-by-layer so at most one BF16 layer + one quantized layer live in RAM at a time
    for layer_idx in 0..layers_evaluated {
        let bf16_layer = source.load_layer(layer_idx)?;
        let uses_rope = cfg.layer_uses_rope(layer_idx);

        // Phase A: Data-free methods (including BF16 reference)
        if !non_imatrix_unique.is_empty() {
            let wht_cache = if non_imatrix_wht_count > 1 {
                Some(WhtLayerCache::from_layer(&bf16_layer, &cfg, None))
            } else {
                None
            };
            for &m_idx in &non_imatrix_unique {
                let method = methods[m_idx];
                let hiddens = method_hiddens[m_idx]
                    .as_mut()
                    .expect("unique body hidden states");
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
                    apply_transformer_layer(hiddens, &bf16_layer, &cfg, layer_idx, &rope_cache);
                } else {
                    let (q_layer, acc, _, _) = quantize_layer_with_reuse(
                        &bf16_layer,
                        wht_cache.as_ref(),
                        None,
                        None,
                        &cfg,
                        layer_idx,
                        method,
                    );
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
                    apply_transformer_layer(hiddens, &q_layer, &cfg, layer_idx, &rope_cache);
                    drop(q_layer);
                }
            }
            drop(wht_cache);
        }

        // Phase B: Calibrated diagonal-Hessian (`imatrix`) methods with zero-copy projection reuse
        if !imatrix_unique.is_empty() {
            let layer_scales = calib_stats
                .as_ref()
                .map(|s| LayerHessianScales::from_energy(&s.layers[layer_idx]));
            let wht_scaled_cache = if imatrix_unique.len() > 1 {
                Some(WhtLayerCache::from_layer(
                    &bf16_layer,
                    &cfg,
                    layer_scales.as_ref(),
                ))
            } else {
                None
            };
            let mut prev_cache: Option<QuantizedLayerCache> = None;
            let n_im = imatrix_unique.len();
            for (pos_i, &m_idx) in imatrix_unique.iter().enumerate() {
                let method = methods[m_idx];
                let hiddens = method_hiddens[m_idx]
                    .as_mut()
                    .expect("unique imatrix body hidden states");
                let (q_layer, acc, kinds, proj_accs) = quantize_layer_with_reuse(
                    &bf16_layer,
                    wht_scaled_cache.as_ref(),
                    layer_scales.as_ref(),
                    prev_cache.take(),
                    &cfg,
                    layer_idx,
                    method,
                );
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
                apply_transformer_layer(hiddens, &q_layer, &cfg, layer_idx, &rope_cache);
                if pos_i + 1 < n_im {
                    let [a_q, a_k, a_v, a_o, a_g, a_u, a_d] = proj_accs;
                    prev_cache = Some(QuantizedLayerCache {
                        q_proj: (kinds[0], q_layer.q_proj, a_q),
                        k_proj: (kinds[1], q_layer.k_proj, a_k),
                        v_proj: (kinds[2], q_layer.v_proj, a_v),
                        o_proj: (kinds[3], q_layer.o_proj, a_o),
                        gate_proj: (kinds[4], q_layer.gate_proj, a_g),
                        up_proj: (kinds[5], q_layer.up_proj, a_u),
                        down_proj: (kinds[6], q_layer.down_proj, a_d),
                    });
                } else {
                    drop(q_layer);
                }
            }
            drop(prev_cache);
            drop(wht_scaled_cache);
        }

        // Propagate layer weight metrics to aliased methods sharing identical transformer bodies
        for m_idx in 0..n_methods {
            let src_idx = body_source[m_idx];
            if src_idx != m_idx {
                let last_stat = method_layer_stats[src_idx]
                    .last()
                    .expect("source layer stat")
                    .clone();
                method_layer_stats[m_idx].push(last_stat);
            }
        }

        drop(bf16_layer);
        peak_rss = peak_rss.max(current_rss_mb());
    }

    for m_idx in 0..n_methods {
        let src_idx = body_source[m_idx];
        if src_idx != m_idx {
            method_total_accs[m_idx] = method_total_accs[src_idx].clone();
        }
    }

    // Final norm + tiled 2048-row streaming LM-head evaluation supporting BOTH BF16 and live
    // quantized `lm_head` (with optional `lm_head_in` diagonal-Hessian scaling) with ZERO 2 GB
    // full-matrix `f32` copy and exact online log-softmax + KL + Top-1/Top-5.
    let final_norm = source.load_final_norm()?;
    let lm_head = source.load_lm_head()?;
    let eps = cfg.rms_norm_eps as f32;
    let d = cfg.hidden_size;
    let vocab = lm_head.rows();
    let lm_head_s: Option<Vec<f64>> = calib_stats
        .as_ref()
        .map(|s| compute_hessian_channel_scales_f16(&s.lm_head_in));

    // Group non-reference methods by `(lm_head_kind, use_imatrix_head)` so each unique quantized
    // `lm_head` strip is quantized strictly ONCE per strip across all methods that use it.
    let mut bf16_head_others: Vec<usize> = Vec::new();
    let mut quant_head_groups: BTreeMap<(LinearQuantKind, bool), Vec<usize>> = BTreeMap::new();
    for m_idx in 1..n_methods {
        let method = methods[m_idx];
        let head_kind = method.lm_head_kind();
        if head_kind == LinearQuantKind::Bf16 {
            bf16_head_others.push(m_idx);
        } else {
            let use_h = method.uses_imatrix() && lm_head_s.is_some();
            quant_head_groups
                .entry((head_kind, use_h))
                .or_default()
                .push(m_idx);
        }
    }

    let mut nll_sum = vec![0.0_f64; n_methods];
    let mut kl_sum = vec![0.0_f64; n_methods];
    let mut top1_matches = vec![0usize; n_methods];
    let mut top5_matches = vec![0usize; n_methods];

    const STRIP_ROWS: usize = 2048;
    const MAX_LM_POS: usize = 2048;

    let strip_cap = STRIP_ROWS.min(vocab);
    let mut strip_bf16 = vec![0.0_f32; strip_cap * d];
    let max_chunk = total_predictions.min(MAX_LM_POS);
    let mut ref_strip_logits = vec![0.0_f32; max_chunk * strip_cap];
    let mut ref_strip_exp = vec![0.0_f64; max_chunk * strip_cap];
    let mut m_strip_logits = vec![0.0_f32; max_chunk * strip_cap];

    for pos_chunk in positions.chunks(MAX_LM_POS) {
        let chunk_len = pos_chunk.len();
        let mut normed_by_body: Vec<Option<Vec<f32>>> = vec![None; n_methods];
        for b_idx in 0..n_methods {
            if body_source[b_idx] != b_idx {
                continue;
            }
            let hiddens = method_hiddens[b_idx]
                .as_ref()
                .expect("unique body hiddens");
            let mut flat = vec![0.0_f32; chunk_len * d];
            for (p, &(s_idx, t, _)) in pos_chunk.iter().enumerate() {
                rms_norm_into(
                    &hiddens[s_idx][t],
                    &final_norm,
                    eps,
                    &mut flat[p * d..(p + 1) * d],
                );
            }
            normed_by_body[b_idx] = Some(flat);
        }

        // Per-position online streaming accumulators for reference (`m_idx = 0`)
        let mut ref_max = vec![f64::NEG_INFINITY; chunk_len];
        let mut ref_sum_e = vec![0.0_f64; chunk_len];
        let mut ref_target_logit = vec![0.0_f64; chunk_len];
        let mut ref_top5 = vec![[(f32::NEG_INFINITY, 0usize); 5]; chunk_len];
        let mut ref_scale_old = vec![0.0_f64; chunk_len];

        // Per-method online streaming accumulators for methods `1..n_methods`
        let mut m_max = vec![vec![f64::NEG_INFINITY; chunk_len]; n_methods];
        let mut m_sum_e = vec![vec![0.0_f64; chunk_len]; n_methods];
        let mut m_target_logit = vec![vec![0.0_f64; chunk_len]; n_methods];
        let mut m_top1 = vec![vec![(f32::NEG_INFINITY, 0usize); chunk_len]; n_methods];
        let mut m_kl_num = vec![vec![0.0_f64; chunk_len]; n_methods];

        let mut r0 = 0usize;
        while r0 < vocab {
            let sr = (vocab - r0).min(STRIP_ROWS);
            let bf16_slice = &mut strip_bf16[..sr * d];
            lm_head.decode_strip_f32(r0, sr, bf16_slice);

            let par = if sr.saturating_mul(d).saturating_mul(chunk_len) >= 65_536 {
                Parallelism::Rayon(0)
            } else {
                Parallelism::None
            };
            let w_bf16_mat = faer::mat::from_row_major_slice(bf16_slice, sr, d);

            // 1. Reference BF16 strip logits + online softmax / top-5 update
            let ref_x = faer::mat::from_column_major_slice(
                normed_by_body[0].as_deref().expect("bf16 normed hiddens"),
                d,
                chunk_len,
            );
            let ref_y = faer::mat::from_column_major_slice_mut(
                &mut ref_strip_logits[..chunk_len * sr],
                sr,
                chunk_len,
            );
            faer_matmul(ref_y, w_bf16_mat, ref_x, None, 1.0_f32, par);

            let ref_logits_active = &ref_strip_logits[..chunk_len * sr];
            let ref_exp_active = &mut ref_strip_exp[..chunk_len * sr];
            ref_exp_active
                .par_chunks_exact_mut(sr)
                .zip(ref_max.par_iter_mut())
                .zip(ref_sum_e.par_iter_mut())
                .zip(ref_target_logit.par_iter_mut())
                .zip(ref_top5.par_iter_mut())
                .zip(ref_scale_old.par_iter_mut())
                .enumerate()
                .for_each(|(p, (((((exp_row, rmax), rsum), rtgt), rtop5), rscale))| {
                    let (_, _, target) = pos_chunk[p];
                    let row = &ref_logits_active[p * sr..(p + 1) * sr];
                    let mut strip_max = f64::NEG_INFINITY;
                    for r in 0..sr {
                        let lv = row[r];
                        let vf = lv as f64;
                        if vf > strip_max {
                            strip_max = vf;
                        }
                        let v_id = r0 + r;
                        if lv > rtop5[4].0 {
                            rtop5[4] = (lv, v_id);
                            let mut k = 4;
                            while k > 0 && rtop5[k].0 > rtop5[k - 1].0 {
                                rtop5.swap(k, k - 1);
                                k -= 1;
                            }
                        }
                    }
                    if target >= r0 && target < r0 + sr {
                        *rtgt = row[target - r0] as f64;
                    }
                    let old_m = *rmax;
                    let new_m = old_m.max(strip_max);
                    let scale_old = if old_m.is_finite() {
                        (old_m - new_m).exp()
                    } else {
                        0.0
                    };
                    let mut strip_sum = 0.0_f64;
                    for r in 0..sr {
                        let e = ((row[r] as f64) - new_m).exp();
                        exp_row[r] = e;
                        strip_sum += e;
                    }
                    *rsum = (*rsum) * scale_old + strip_sum;
                    *rmax = new_m;
                    *rscale = scale_old;
                });

            let ref_exp_ro = &ref_strip_exp[..chunk_len * sr];

            // Helper closure updating streaming stats for one non-reference method `m_idx`
            // after multiplying `w_mat` (`[sr, d]`) with `normed_by_body[body_source[m_idx]]`.
            let update_method_strip =
                |m_idx: usize,
                 w_mat: faer::MatRef<'_, f32>,
                 m_logits_buf: &mut [f32],
                 mm_max: &mut [f64],
                 mm_sum: &mut [f64],
                 mm_tgt: &mut [f64],
                 mm_top1: &mut [(f32, usize)],
                 mm_kl: &mut [f64]| {
                    let b_idx = body_source[m_idx];
                    let x_mat = faer::mat::from_column_major_slice(
                        normed_by_body[b_idx]
                            .as_deref()
                            .expect("method normed hiddens"),
                        d,
                        chunk_len,
                    );
                    let y_mat = faer::mat::from_column_major_slice_mut(
                        &mut m_logits_buf[..chunk_len * sr],
                        sr,
                        chunk_len,
                    );
                    faer_matmul(y_mat, w_mat, x_mat, None, 1.0_f32, par);

                    let m_logits_active = &m_logits_buf[..chunk_len * sr];
                    mm_max
                        .par_iter_mut()
                        .zip(mm_sum.par_iter_mut())
                        .zip(mm_tgt.par_iter_mut())
                        .zip(mm_top1.par_iter_mut())
                        .zip(mm_kl.par_iter_mut())
                        .enumerate()
                        .for_each(|(p, ((((cur_max, cur_sum), cur_tgt), cur_top1), cur_kl))| {
                            let (_, _, target) = pos_chunk[p];
                            let m_row = &m_logits_active[p * sr..(p + 1) * sr];
                            let r_row = &ref_logits_active[p * sr..(p + 1) * sr];
                            let e_row = &ref_exp_ro[p * sr..(p + 1) * sr];
                            let mut strip_max = f64::NEG_INFINITY;
                            for r in 0..sr {
                                let lv = m_row[r];
                                let vf = lv as f64;
                                if vf > strip_max {
                                    strip_max = vf;
                                }
                                if lv > cur_top1.0 {
                                    *cur_top1 = (lv, r0 + r);
                                }
                            }
                            if target >= r0 && target < r0 + sr {
                                *cur_tgt = m_row[target - r0] as f64;
                            }
                            let old_m = *cur_max;
                            let new_m = old_m.max(strip_max);
                            let m_scale = if old_m.is_finite() {
                                (old_m - new_m).exp()
                            } else {
                                0.0
                            };
                            let mut strip_sum = 0.0_f64;
                            let mut strip_kl = 0.0_f64;
                            for r in 0..sr {
                                let zm = m_row[r] as f64;
                                strip_sum += (zm - new_m).exp();
                                strip_kl += e_row[r] * ((r_row[r] as f64) - zm);
                            }
                            *cur_sum = (*cur_sum) * m_scale + strip_sum;
                            *cur_max = new_m;
                            *cur_kl = (*cur_kl) * ref_scale_old[p] + strip_kl;
                        });
                };

            // 2. Other BF16-lm_head methods
            for &m_idx in &bf16_head_others {
                update_method_strip(
                    m_idx,
                    w_bf16_mat,
                    &mut m_strip_logits,
                    &mut m_max[m_idx],
                    &mut m_sum_e[m_idx],
                    &mut m_target_logit[m_idx],
                    &mut m_top1[m_idx],
                    &mut m_kl_num[m_idx],
                );
            }

            // 3. Live quantized `lm_head` groups (each 2048-row strip quantized ONCE per unique
            //    `(head_kind, use_imatrix_head)` policy via rayon, then multiplied via faer GEMM)
            for (&(q_kind, use_h), group_methods) in &quant_head_groups {
                let s_opt = if use_h { lm_head_s.as_deref() } else { None };
                let (strip_q, _) =
                    quantize_linear_matrix_kind_f32(bf16_slice, None, sr, d, q_kind, s_opt);
                let w_q_mat = faer::mat::from_row_major_slice(&strip_q, sr, d);
                for &m_idx in group_methods {
                    update_method_strip(
                        m_idx,
                        w_q_mat,
                        &mut m_strip_logits,
                        &mut m_max[m_idx],
                        &mut m_sum_e[m_idx],
                        &mut m_target_logit[m_idx],
                        &mut m_top1[m_idx],
                        &mut m_kl_num[m_idx],
                    );
                }
            }

            r0 += sr;
        }

        // Deterministic reduction over `p = 0..chunk_len`
        for p in 0..chunk_len {
            let ref_lse = ref_max[p] + ref_sum_e[p].ln();
            nll_sum[0] += -(ref_target_logit[p] - ref_lse);
            top1_matches[0] += 1;
            top5_matches[0] += 1;
            let ref_top1_id = ref_top5[p][0].1;
            let ref_top5_ids = [
                ref_top5[p][0].1,
                ref_top5[p][1].1,
                ref_top5[p][2].1,
                ref_top5[p][3].1,
                ref_top5[p][4].1,
            ];
            for m_idx in 1..n_methods {
                let m_lse = m_max[m_idx][p] + m_sum_e[m_idx][p].ln();
                nll_sum[m_idx] += -(m_target_logit[m_idx][p] - m_lse);
                let kl = ((m_lse - ref_lse) + (m_kl_num[m_idx][p] / ref_sum_e[p])).max(0.0);
                kl_sum[m_idx] += kl;
                let pred_id = m_top1[m_idx][p].1;
                if pred_id == ref_top1_id {
                    top1_matches[m_idx] += 1;
                }
                if ref_top5_ids.contains(&pred_id) {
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

        let resident_gb = method.resident_weight_memory_gb(&cfg, has_qkv_bias);
        let resident_bpw = method.resident_full_model_bpw(&cfg, has_qkv_bias);
        method_rows.push(ModelMethodPerplexityRow {
            method: method.id().to_string(),
            family: method.family().to_string(),
            uses_wht: method.uses_wht(),
            uses_imatrix: method.uses_imatrix() && calib_stats.is_some(),
            zero_lut: !method.uses_k5_lut(&cfg),
            token_embd_quant: method
                .token_embd_kind(cfg.tie_word_embeddings)
                .id()
                .to_string(),
            lm_head_quant: method.lm_head_kind().id().to_string(),
            bpw_effective: method.linear_bpw_effective(&cfg),
            resident_full_model_bpw: resident_bpw,
            resident_weight_memory_gb: resident_gb,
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
        calib_corpus_name: calib_stats.as_ref().map(|s| s.corpus_name.clone()),
        calib_tokens: calib_stats.as_ref().map_or(0, |s| s.calib_tokens),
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
        let w_rot = precompute_wht64_matrix_f64(&w, rows, cols, &signs, None);

        for method in [
            EvalQuantMethod::Q2KWht,
            EvalQuantMethod::E8_2BitVoronoiWht,
            EvalQuantMethod::E8_2BitLutWht,
            EvalQuantMethod::E8_3BitVoronoiWht,
            EvalQuantMethod::E8_4BitVoronoiWht,
        ] {
            let (q_direct, acc_direct) = quantize_linear_matrix_f32(&w, rows, cols, method, None);
            let kind = method.proj_kind(LayerProj::Q, 0, 1);
            let (q_cached, acc_cached) =
                quantize_linear_matrix_kind_f32(&w, Some(&w_rot), rows, cols, kind, None);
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

    #[test]
    fn diagonal_hessian_prescaling_strictly_reduces_weighted_output_error() {
        let rows = 64usize;
        let cols = 256usize;
        let n_samples = 64usize;

        let w: Vec<f32> = deterministic_gaussian(rows * cols, 1511)
            .into_iter()
            .map(|v| bf16::from_f32((v * 0.04) as f32).to_f32())
            .collect();

        // Build uncorrelated activations X with 16 channels carrying 10x outlier magnitude
        // (independent Rademacher sign per `(t, j)` ensures `X^T X` is genuinely near-diagonal).
        let x_raw = deterministic_gaussian(n_samples * cols, 1777);
        let mut xs: Vec<Vec<f32>> = Vec::with_capacity(n_samples);
        let mut h = vec![0.0_f64; cols];
        for t in 0..n_samples {
            let t_signs = deterministic_rademacher(cols, 9001 + (t as u64) * 7919);
            let mut row = vec![0.0_f32; cols];
            for j in 0..cols {
                let mult = if j % 16 == 3 { 10.0 } else { 1.0 };
                let v = (x_raw[t * cols + j] * t_signs[j] * 0.25 * mult) as f32;
                row[j] = v;
                h[j] += (v as f64) * (v as f64);
            }
            xs.push(row);
        }
        for v in &mut h {
            *v /= n_samples as f64;
        }

        let output_err_l2 = |w_hat: &[f32]| -> f64 {
            let mut err2 = 0.0_f64;
            for x in &xs {
                for r in 0..rows {
                    let y_ref = dot_f32(&w[r * cols..(r + 1) * cols], x) as f64;
                    let y_hat = dot_f32(&w_hat[r * cols..(r + 1) * cols], x) as f64;
                    let d = y_ref - y_hat;
                    err2 += d * d;
                }
            }
            err2.sqrt()
        };

        // Verify Cauchy-Schwarz / AWQ-optimal exponent p = 0.25 strictly beats naive p = 0.50
        let mean_h = (h.iter().sum::<f64>() / (cols as f64)).max(1e-12);
        let s_sqrt: Vec<f64> = h
            .iter()
            .map(|&hj| crate::round_to_f16_f64(((hj / mean_h) + 1e-3).sqrt().clamp(0.25, 4.0)))
            .collect();
        let (q_sqrt_2bit, _) = quantize_linear_matrix_kind_f32(
            &w,
            None,
            rows,
            cols,
            LinearQuantKind::E8_2BitLutWhtCalib,
            Some(&s_sqrt),
        );
        let err_sqrt_2bit = output_err_l2(&q_sqrt_2bit);

        for method in [
            EvalQuantMethod::E8_2BitLutWht,
            EvalQuantMethod::E8_2BitVoronoiWht,
            EvalQuantMethod::E8_3BitVoronoiWht,
            EvalQuantMethod::E8_4BitVoronoiWht,
        ] {
            let (q_unweighted, acc_unw) = quantize_linear_matrix_f32(&w, rows, cols, method, None);
            let (q_hessian, acc_h) = quantize_linear_matrix_f32(&w, rows, cols, method, Some(&h));
            let err_unw = output_err_l2(&q_unweighted);
            let err_hes = output_err_l2(&q_hessian);
            assert!(
                err_hes < err_unw * 0.75,
                "Hessian pre-scaling must strictly cut weighted output error for {method:?}: unweighted={err_unw:.6} vs hessian={err_hes:.6}"
            );
            if method == EvalQuantMethod::E8_2BitLutWht {
                assert!(
                    err_hes < err_sqrt_2bit * 0.75,
                    "Cauchy-Schwarz p=0.25 ({err_hes:.6}) must strictly beat naive p=0.50 ({err_sqrt_2bit:.6})"
                );
            }

            // Calibrated multiplier grid with unit scales must match or beat original RTN MSE
            let kind_cal = method.proj_kind(LayerProj::Q, 0, 1).upgrade_for_calibrated();
            let (_, acc_cal_unit) =
                quantize_linear_matrix_kind_f32(&w, None, rows, cols, kind_cal, None);
            assert!(
                acc_cal_unit.err_sq <= acc_unw.err_sq * 1.001,
                "calibrated multiplier grid regressed unweighted MSE for {method:?}: cal={} vs old={}",
                acc_cal_unit.err_sq,
                acc_unw.err_sq
            );

            // Also verify precomputed scaled WHT cache matches direct Hessian quantization bit-for-bit
            let signs = deterministic_rademacher(cols, 4242);
            let s = compute_hessian_channel_scales_f16(&h);
            let w_rot_scaled = precompute_wht64_matrix_f64(&w, rows, cols, &signs, Some(&s));
            let (q_cached, acc_cached) = quantize_linear_matrix_kind_f32(
                &w,
                Some(&w_rot_scaled),
                rows,
                cols,
                kind_cal,
                Some(&s),
            );
            assert_eq!(q_hessian, q_cached, "scaled WHT cache mismatch for {method:?}");
            assert!(
                (acc_h.err_sq - acc_cached.err_sq).abs() < 1e-12,
                "scaled WHT cache err_sq mismatch for {method:?}"
            );
        }
    }

    #[test]
    fn row_subset_token_embd_and_tiled_quantized_lm_head_exact_parity() {
        // Vocab = 2304 (> STRIP_ROWS = 2048) exercises multi-strip online streaming + quantized lm_head
        let vocab = 2304usize;
        let d = 64usize;
        let mut model = build_synthetic_transformer(2, d, 128, 4, 2, vocab, true, false, Some(vec![1, 0]));

        // 1. Verify row-subset token_embd quantization matches full-table quantization bit-for-bit
        let subset_ids = vec![3usize, 17, 128, 1024, 2047, 2048, 2303];
        let subset_map = model.load_embedding_rows(&subset_ids).unwrap();
        let (q_subset, _) =
            quantize_embedding_rows_map(&subset_map, d, LinearQuantKind::E8_2BitLutWhtCalib, None);
        let (q_full_flat, _) = quantize_linear_matrix_kind_f32(
            &model.embed,
            None,
            vocab,
            d,
            LinearQuantKind::E8_2BitLutWhtCalib,
            None,
        );
        for &tid in &subset_ids {
            assert_eq!(
                q_subset[&tid].as_slice(),
                &q_full_flat[tid * d..(tid + 1) * d],
                "row-subset token_embd quantization must match full-table quantization bit-for-bit at tid={tid}"
            );
        }

        // Also check with column-only Hessian scale `h`
        let h_dummy: Vec<f64> = (0..d).map(|j| 1.0 + ((j % 8) as f64) * 2.5).collect();
        let (q_subset_h, _) = quantize_embedding_rows_map(
            &subset_map,
            d,
            LinearQuantKind::E8_3BitVoronoiWhtCalib,
            Some(&h_dummy),
        );
        let s_dummy = compute_hessian_channel_scales_f16(&h_dummy);
        let (q_full_flat_h, _) = quantize_linear_matrix_kind_f32(
            &model.embed,
            None,
            vocab,
            d,
            LinearQuantKind::E8_3BitVoronoiWhtCalib,
            Some(&s_dummy),
        );
        for &tid in &subset_ids {
            assert_eq!(
                q_subset_h[&tid].as_slice(),
                &q_full_flat_h[tid * d..(tid + 1) * d],
                "Hessian-scaled row-subset embedding mismatch at tid={tid}"
            );
        }

        // 2. Run disjoint calibration + all 4 calibrated methods end-to-end on untied model
        let calib_corpus = TokenCorpus {
            corpus_name: "disjoint_calib_train".to_string(),
            sequences: vec![
                vec![10, 20, 30, 40, 50, 60, 70, 80, 90, 100],
                vec![500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400],
            ],
        };
        let eval_corpus = TokenCorpus {
            corpus_name: "eval_test_split".to_string(),
            sequences: vec![
                vec![3, 17, 128, 1024, 2047, 2048, 2303, 55],
                vec![7, 42, 333, 1500, 2049, 2200, 2299, 12],
            ],
        };
        let imatrix_all = [
            EvalQuantMethod::E8_2BitLutImatrix,
            EvalQuantMethod::E8_2BitImatrixS,
            EvalQuantMethod::E8_2BitImatrixM,
            EvalQuantMethod::E8_3BitImatrixFull,
        ];
        let rep = eval_perplexity_tokens_with_calib(
            &mut model,
            &eval_corpus,
            &imatrix_all,
            None,
            0,
            Some(&calib_corpus),
        )
        .expect("calibrated untied eval ok");

        assert_eq!(rep.calib_corpus_name.as_deref(), Some("disjoint_calib_train"));
        assert_eq!(rep.calib_tokens, 20);
        assert_eq!(rep.methods.len(), 5);

        let by = |name: &str| rep.methods.iter().find(|m| m.method == name).unwrap();
        assert!(!by("bf16").uses_imatrix);
        for name in [
            "e8_2bit_lut_imatrix",
            "e8_2bit_imatrix_s",
            "e8_2bit_imatrix_m",
            "e8_3bit_imatrix_full",
        ] {
            let row = by(name);
            assert!(row.uses_imatrix, "{name} must record uses_imatrix=true");
            assert!(row.perplexity.is_finite() && row.perplexity > 1.0);
            assert!(row.logit_kl_vs_bf16 >= 0.0 && row.logit_kl_vs_bf16.is_finite());
        }
        assert_eq!(by("e8_2bit_lut_imatrix").token_embd_quant, "bf16");
        assert_eq!(by("e8_2bit_lut_imatrix").lm_head_quant, "bf16");
        assert_eq!(by("e8_2bit_imatrix_s").token_embd_quant, "e8_2bit_lut_wht");
        assert_eq!(by("e8_2bit_imatrix_s").lm_head_quant, "e8_3bit_voronoi_wht");
        assert_eq!(by("e8_2bit_imatrix_m").lm_head_quant, "e8_4bit_voronoi_wht");
        assert_eq!(by("e8_3bit_imatrix_full").token_embd_quant, "e8_2bit_lut_wht");
        assert_eq!(by("e8_3bit_imatrix_full").lm_head_quant, "e8_3bit_voronoi_wht");

        // 3. Verify body sharing & projection reuse match isolated single-method runs bit-for-bit
        for &m in &imatrix_all {
            let solo = eval_perplexity_tokens_with_calib(
                &mut model,
                &eval_corpus,
                &[m],
                None,
                0,
                Some(&calib_corpus),
            )
            .expect("solo imatrix eval ok");
            let combined_row = by(m.id());
            let solo_row = solo.methods.iter().find(|r| r.method == m.id()).unwrap();
            assert!(
                (combined_row.perplexity - solo_row.perplexity).abs() < 1e-12,
                "reuse/body-share PPL drift for {}: {} vs {}",
                m.id(),
                combined_row.perplexity,
                solo_row.perplexity
            );
            assert!(
                (combined_row.logit_kl_vs_bf16 - solo_row.logit_kl_vs_bf16).abs() < 1e-12,
                "reuse/body-share KL drift for {}: {} vs {}",
                m.id(),
                combined_row.logit_kl_vs_bf16,
                solo_row.logit_kl_vs_bf16
            );
            assert!(
                (combined_row.weight_mse - solo_row.weight_mse).abs() < 1e-15,
                "reuse weight_mse drift for {}",
                m.id()
            );
        }

        // 4. Verify multi-strip (vocab 2304 > 2048) online streaming softmax + KL matches
        //    brute-force full-vocab `log_softmax_f64_with_probs_and_topk` on live quantized lm_head
        let calib_stats = collect_calibration_stats(&mut model, &calib_corpus, None).unwrap();
        let rope_cache = RopeCache::new(16, model.config.head_dim, model.config.rope_theta);
        let eps = model.config.rms_norm_eps as f32;
        let run_bf16_hidden = |m: &SyntheticTransformer, seqs: &[Vec<usize>]| -> Vec<Vec<Vec<f32>>> {
            let mut h: Vec<Vec<Vec<f32>>> = seqs
                .iter()
                .map(|s| s.iter().map(|&tid| m.embed[tid * d..(tid + 1) * d].to_vec()).collect())
                .collect();
            for l in 0..m.config.num_hidden_layers {
                apply_transformer_layer(&mut h, &m.layers[l], &m.config, l, &rope_cache);
            }
            h
        };
        let bf16_h = run_bf16_hidden(&model, &eval_corpus.sequences);
        let lm_raw = model.lm_head.as_ref().unwrap();
        let lm_s = compute_hessian_channel_scales_f16(&calib_stats.lm_head_in);
        let (lm_q3, _) = quantize_linear_matrix_kind_f32(
            lm_raw,
            None,
            vocab,
            d,
            LinearQuantKind::E8_3BitVoronoiWhtCalib,
            Some(&lm_s),
        );

        // Build exact quantized hidden states for `e8_3bit_imatrix_full`
        let (q_emb_all, _) = quantize_linear_matrix_kind_f32(
            &model.embed,
            None,
            vocab,
            d,
            LinearQuantKind::E8_2BitLutWhtCalib,
            None,
        );
        let mut q3_h: Vec<Vec<Vec<f32>>> = eval_corpus
            .sequences
            .iter()
            .map(|s| s.iter().map(|&tid| q_emb_all[tid * d..(tid + 1) * d].to_vec()).collect())
            .collect();
        for l in 0..model.config.num_hidden_layers {
            let sc = LayerHessianScales::from_energy(&calib_stats.layers[l]);
            let (ql, _, _, _) = quantize_layer_with_reuse(
                &model.layers[l],
                None,
                Some(&sc),
                None,
                &model.config,
                l,
                EvalQuantMethod::E8_3BitImatrixFull,
            );
            apply_transformer_layer(&mut q3_h, &ql, &model.config, l, &rope_cache);
        }

        let mut bf_nll = 0.0_f64;
        let mut q3_nll = 0.0_f64;
        let mut q3_kl = 0.0_f64;
        let mut q3_top1 = 0usize;
        let mut q3_top5 = 0usize;
        let mut preds = 0usize;
        let mut nh_ref = vec![0.0_f32; d];
        let mut nh_q3 = vec![0.0_f32; d];
        for (s_idx, seq) in eval_corpus.sequences.iter().enumerate() {
            for t in 0..(seq.len() - 1) {
                let target = seq[t + 1];
                rms_norm_into(&bf16_h[s_idx][t], &model.final_norm, eps, &mut nh_ref);
                rms_norm_into(&q3_h[s_idx][t], &model.final_norm, eps, &mut nh_q3);
                let ref_logits: Vec<f32> = (0..vocab)
                    .map(|v| dot_f32(&lm_raw[v * d..(v + 1) * d], &nh_ref))
                    .collect();
                let q3_logits: Vec<f32> = (0..vocab)
                    .map(|v| dot_f32(&lm_q3[v * d..(v + 1) * d], &nh_q3))
                    .collect();
                let (ref_lsm, ref_probs, ref_t1, ref_t5) =
                    log_softmax_f64_with_probs_and_topk(&ref_logits);
                let (m_lse, m_t1) = log_sum_exp_f64_with_top1(&q3_logits);
                bf_nll += -ref_lsm[target];
                q3_nll += -((q3_logits[target] as f64) - m_lse);
                let mut kl = 0.0_f64;
                for v in 0..vocab {
                    kl += ref_probs[v] * (ref_lsm[v] - ((q3_logits[v] as f64) - m_lse));
                }
                q3_kl += kl.max(0.0);
                if m_t1 == ref_t1 {
                    q3_top1 += 1;
                }
                if ref_t5.contains(&m_t1) {
                    q3_top5 += 1;
                }
                preds += 1;
            }
        }
        let bf_ppl_ref = (bf_nll / (preds as f64)).exp();
        let q3_ppl_ref = (q3_nll / (preds as f64)).exp();
        let q3_kl_ref = q3_kl / (preds as f64);

        let streamed_bf = by("bf16");
        let streamed_q3 = by("e8_3bit_imatrix_full");
        assert!(
            (streamed_bf.perplexity - bf_ppl_ref).abs() < 1e-4,
            "streaming BF16 PPL drift vs brute-force: {} vs {}",
            streamed_bf.perplexity,
            bf_ppl_ref
        );
        assert!(
            (streamed_q3.perplexity - q3_ppl_ref).abs() < 1e-4,
            "streaming quantized lm_head PPL drift vs brute-force: {} vs {}",
            streamed_q3.perplexity,
            q3_ppl_ref
        );
        assert!(
            (streamed_q3.logit_kl_vs_bf16 - q3_kl_ref).abs() < 1e-5,
            "streaming quantized lm_head KL drift vs brute-force: {} vs {}",
            streamed_q3.logit_kl_vs_bf16,
            q3_kl_ref
        );
        assert!(
            (streamed_q3.top1_agreement_vs_bf16 - (q3_top1 as f64) / (preds as f64)).abs() < 1e-12
        );
        assert!(
            (streamed_q3.top5_agreement_vs_bf16 - (q3_top5 as f64) / (preds as f64)).abs() < 1e-12
        );
    }

    #[test]
    fn qwen25_7b_exact_full_model_byte_budgets_and_bpw() {
        let qwen = TransformerConfig {
            architectures: vec!["Qwen2ForCausalLM".to_string()],
            model_type: Some("qwen2".to_string()),
            hidden_size: 3584,
            intermediate_size: 18944,
            num_hidden_layers: 28,
            num_attention_heads: 28,
            num_key_value_heads: 4,
            head_dim: 128,
            vocab_size: 152064,
            rms_norm_eps: 1e-6,
            rope_theta: 1_000_000.0,
            tie_word_embeddings: false,
            no_rope_layers: None,
            no_rope_layer_interval: None,
        };
        let has_qkv_bias = true;
        assert_eq!(qwen.linear_weights_total(), 6_525_288_448);
        assert_eq!(qwen.total_params(has_qkv_bias), 7_615_616_512);

        // e8_2bit_imatrix_s: strictly smaller than llama.cpp IQ2_XXS_IMATRIX (2.267 GB, 2.382 bpw)
        let s_gb = EvalQuantMethod::E8_2BitImatrixS.resident_weight_memory_gb(&qwen, has_qkv_bias);
        let s_bpw = EvalQuantMethod::E8_2BitImatrixS.resident_full_model_bpw(&qwen, has_qkv_bias);
        assert!(
            s_gb < 2.267 && (s_gb - 2.2421).abs() < 0.002,
            "e8_2bit_imatrix_s GB out of expected range: {s_gb:.6}"
        );
        assert!(
            s_bpw < 2.382 && (s_bpw - 2.3553).abs() < 0.002,
            "e8_2bit_imatrix_s bpw out of expected range: {s_bpw:.6}"
        );
        assert!(
            (EvalQuantMethod::E8_2BitImatrixS.fully_quantized_model_gb(&qwen, has_qkv_bias) - s_gb)
                .abs()
                < 1e-12
        );

        // e8_2bit_imatrix_m: ~2.310 GB, ~2.427 bpw
        let m_gb = EvalQuantMethod::E8_2BitImatrixM.resident_weight_memory_gb(&qwen, has_qkv_bias);
        let m_bpw = EvalQuantMethod::E8_2BitImatrixM.resident_full_model_bpw(&qwen, has_qkv_bias);
        assert!(
            (m_gb - 2.3103).abs() < 0.002,
            "e8_2bit_imatrix_m GB out of expected range: {m_gb:.6}"
        );
        assert!(
            (m_bpw - 2.4269).abs() < 0.002,
            "e8_2bit_imatrix_m bpw out of expected range: {m_bpw:.6}"
        );

        // e8_3bit_imatrix_full: ~3.028 GB, ~3.181 bpw (comparable to llama.cpp Q2_K 3.010 GB / 3.162 bpw)
        let f_gb =
            EvalQuantMethod::E8_3BitImatrixFull.resident_weight_memory_gb(&qwen, has_qkv_bias);
        let f_bpw =
            EvalQuantMethod::E8_3BitImatrixFull.resident_full_model_bpw(&qwen, has_qkv_bias);
        assert!(
            (f_gb - 3.0280).abs() < 0.002,
            "e8_3bit_imatrix_full GB out of expected range: {f_gb:.6}"
        );
        assert!(
            (f_bpw - 3.1808).abs() < 0.002,
            "e8_3bit_imatrix_full bpw out of expected range: {f_bpw:.6}"
        );

        // e8_2bit_lut_imatrix: uniform ablation with BF16 emb/head (~4.018 GB, ~4.220 bpw)
        let u_gb =
            EvalQuantMethod::E8_2BitLutImatrix.resident_weight_memory_gb(&qwen, has_qkv_bias);
        let u_bpw =
            EvalQuantMethod::E8_2BitLutImatrix.resident_full_model_bpw(&qwen, has_qkv_bias);
        assert!(
            (u_gb - 4.0176).abs() < 0.002,
            "e8_2bit_lut_imatrix GB out of expected range: {u_gb:.6}"
        );
        assert!(
            (u_bpw - 4.2204).abs() < 0.002,
            "e8_2bit_lut_imatrix bpw out of expected range: {u_bpw:.6}"
        );

        // CLI method parser roundtrip across all 13 methods
        let all13 = EvalQuantMethod::all_with_imatrix();
        assert_eq!(all13.len(), 13);
        for m in all13 {
            assert_eq!(EvalQuantMethod::from_name(m.id()).unwrap(), m);
        }
    }
}
