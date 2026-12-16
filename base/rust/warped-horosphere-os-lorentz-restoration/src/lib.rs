#![forbid(unsafe_code)]
#![deny(warnings)]

//! Warped `{3,4,3,4}` / `AdS_5` Horosphere Power-Law Lorentz Restoration, All-Loop `W(F_4)`
//! Euclidean Schur/5-Design Vanishing, Osterwalder-Schrader Reconstruction vs Fixed-Foliation
//! Breaking, Real-Time Clock Schedule 1-Loop Audits, and Strong-Coupling CFT Phase Diagrams.
//!
//! Strictly deterministic (zero `rand`, zero `HashMap`/`HashSet`), `#![forbid(unsafe_code)]`,
//! `#![deny(warnings)]`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::f64::consts::PI;
use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::d4::{d4_pos_roots_12, d4_roots_24};
use base::json::to_pretty_json_deterministic;
use base::quat::hurwitz_2t_24;
use clap::Parser;
use nalgebra::{Complex, Matrix2};
use serde::Serialize;
use sha2::{Digest, Sha256};

/// Low-energy QED fine-structure constant `alpha_EM`.
pub const ALPHA_EM: f64 = 1.0 / 137.035999;

/// Observational Crab Nebula / Fermi-LAT / LHAASO light-cone bound `|delta c| < 10^{-15}`.
pub const ASTRO_SPEED_BOUND: f64 = 1.0e-15;

/// Planck mass in GeV (`M_Pl = 1.22e19 GeV`).
pub const M_PLANCK_GEV: f64 = 1.22e19;

/// Exact `{3,4,3,4}` discrete horosphere radial warp eigenvalue `lambda = 3 + 2 sqrt(2)`.
pub fn horosphere_lambda() -> f64 {
    3.0 + 2.0 * 2.0_f64.sqrt()
}

/// Fits least-squares log-log slope `d(ln y) / d(ln x)` on positive pairs.
pub fn fit_log_log_slope(xs: &[f64], ys: &[f64]) -> f64 {
    assert_eq!(xs.len(), ys.len());
    let n = xs.len() as f64;
    let lx: Vec<f64> = xs.iter().map(|x| x.ln()).collect();
    let ly: Vec<f64> = ys.iter().map(|y| y.ln()).collect();
    let mx = lx.iter().sum::<f64>() / n;
    let my = ly.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..xs.len() {
        num += (lx[i] - mx) * (ly[i] - my);
        den += (lx[i] - mx) * (lx[i] - mx);
    }
    num / den
}

// ============================================================================
// Pillar 1: Warped Power-Law RG, Flat Logarithmic Wall, & Discrete Horosphere Bulk Overlaps
// ============================================================================

#[derive(Debug, Clone, Serialize)]
pub struct PowerLawRgRow {
    pub gamma_lv: f64,
    pub delta_ir_exact_17_decades: f64,
    pub delta_ir_rk4_17_decades: f64,
    pub rk4_relative_error: f64,
    pub clears_astro_bound: bool,
    pub ads5_bulk_spin2_mass_sq: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BulkProfileRow {
    pub bulk_mass_c: f64,
    pub regime: String,
    pub discrete_layer_ratio_r: f64,
    pub discrete_uv_weight_d22: f64,
    pub continuum_uv_overlap_exact: f64,
    pub continuum_uv_overlap_simpson: f64,
    pub simpson_relative_error: f64,
    pub induced_splitting_vs_flat_gauge: f64,
    pub induced_splitting_vs_ir_composite_gauge: f64,
    pub clears_bound_with_composite_gauge: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct DepthScalingRow {
    pub horosphere_depth_d: usize,
    pub z_ir_warp_factor: f64,
    pub uv_weight_ir_fermion_c0: f64,
    pub uv_weight_flat_gauge_c_half: f64,
    pub uv_weight_uv_fermion_c075: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar1WarpedHorosphereRg {
    pub horosphere_lambda: f64,
    pub horosphere_step_k_dy: f64,
    pub critical_gamma_17_decades: f64,
    pub flat_qed_matter_log_wall_ratio: f64,
    pub flat_qcd_log_wall_ratio: f64,
    pub warped_vs_qcd_suppression_gain_at_gamma_1: f64,
    pub power_law_rows: Vec<PowerLawRgRow>,
    pub bulk_profile_depth_d: usize,
    pub bulk_profile_z_ir: f64,
    pub bulk_profile_rows: Vec<BulkProfileRow>,
    pub depth_scaling_rows: Vec<DepthScalingRow>,
}

/// Integrates `d(delta)/dt = gamma * delta` from `t = 0` to `t_end` using classic 4th-order RK4.
pub fn rk4_power_law_rg(delta_uv: f64, gamma_lv: f64, t_end: f64, steps: usize) -> f64 {
    let dt = t_end / (steps as f64);
    let mut y = delta_uv;
    for _ in 0..steps {
        let k1 = gamma_lv * y;
        let k2 = gamma_lv * (y + 0.5 * dt * k1);
        let k3 = gamma_lv * (y + 0.5 * dt * k2);
        let k4 = gamma_lv * (y + dt * k3);
        y += (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4);
    }
    y
}

/// Composite Simpson integration of `int_0^{y_ir} exp((1 - 2c) y) dy` where `y = ln(z)`
/// (exact substitution `z = e^y`, `dz = e^y dy`, so `z^{-2c} dz = exp((1 - 2c) y) dy`).
pub fn simpson_bulk_norm(c: f64, y_ir: f64, panels: usize) -> f64 {
    let n = if panels.is_multiple_of(2) { panels } else { panels + 1 };
    let h = y_ir / (n as f64);
    let alpha = 1.0 - 2.0 * c;
    let f = |y: f64| (alpha * y).exp();
    let mut sum = f(0.0) + f(y_ir);
    for i in 1..n {
        let y = (i as f64) * h;
        let w = if i % 2 == 0 { 2.0 } else { 4.0 };
        sum += w * f(y);
    }
    sum * h / 3.0
}

/// Exact continuum AdS_5 UV-brane zero-mode overlap `f(c; z_IR)`.
pub fn continuum_uv_overlap(c: f64, z_ir: f64) -> f64 {
    let alpha = 1.0 - 2.0 * c;
    if alpha.abs() < 1e-12 {
        1.0 / z_ir.ln()
    } else {
        alpha / (z_ir.powf(alpha) - 1.0)
    }
}

/// Exact discrete `{3,4,3,4}` horosphere UV-brane weight `1 / sum_{n=0}^{D-1} r^n`
/// computed cleanly without overflow for large `r^D`.
pub fn discrete_uv_weight(c: f64, depth_d: usize) -> f64 {
    let lam = horosphere_lambda();
    let alpha = 1.0 - 2.0 * c;
    if alpha.abs() < 1e-12 {
        return 1.0 / (depth_d as f64);
    }
    let log_r = alpha * lam.ln();
    if log_r > 0.0 {
        // r > 1: w = (r - 1) / (r^D - 1) = (1 - r^{-1}) * r^{-(D-1)} / (1 - r^{-D})
        let r_inv = (-log_r).exp();
        let numer = (1.0 - r_inv) * (-((depth_d - 1) as f64) * log_r).exp();
        let denom = 1.0 - (-(depth_d as f64) * log_r).exp();
        numer / denom
    } else {
        // 0 < r < 1: w = (1 - r) / (1 - r^D)
        let r = log_r.exp();
        (1.0 - r) / (1.0 - ((depth_d as f64) * log_r).exp())
    }
}

pub fn run_pillar1_warped_horosphere_rg(smoke: bool) -> Pillar1WarpedHorosphereRg {
    let lam = horosphere_lambda();
    let k_dy = lam.ln();
    let critical_gamma = 15.0 / 17.0;
    let t_end = -17.0 * 10.0_f64.ln();
    let rk_steps = if smoke { 16000 } else { 40000 };
    let simpson_panels = if smoke { 400 } else { 2000 };

    let gammas = [0.25, 0.50, 0.75, 15.0 / 17.0, 1.0, 1.2, 1.5, 2.0];
    let mut power_law_rows = Vec::with_capacity(gammas.len());
    for &g in &gammas {
        let exact = 10.0_f64.powf(-17.0 * g);
        let rk4 = rk4_power_law_rg(1.0, g, t_end, rk_steps);
        let rel_err = (rk4 - exact).abs() / exact.max(1e-300);
        power_law_rows.push(PowerLawRgRow {
            gamma_lv: g,
            delta_ir_exact_17_decades: exact,
            delta_ir_rk4_17_decades: rk4,
            rk4_relative_error: rel_err,
            clears_astro_bound: exact <= ASTRO_SPEED_BOUND * (1.0 + 1e-12),
            ads5_bulk_spin2_mass_sq: g * (4.0 + g),
        });
    }

    let flat_qed_matter_log_wall_ratio = (1.0_f64 / 3.0_f64).powf(5.0 / 4.0);
    let flat_qcd_log_wall_ratio = (1.0_f64 / 30.0_f64).powf(68.0 / 63.0);
    let warped_vs_qcd_suppression_gain_at_gamma_1 = flat_qcd_log_wall_ratio / 1.0e-17;

    let depth_d = 22usize;
    let z_ir = lam.powi(depth_d as i32);
    let y_ir = (depth_d as f64) * k_dy;
    let w_flat_gauge = discrete_uv_weight(0.5, depth_d);
    let w_composite_gauge = discrete_uv_weight(0.0, depth_d);

    let cs: [f64; 8] = [-0.5, 0.0, 0.25, 0.40, 0.50, 0.60, 0.75, 1.0];
    let mut bulk_profile_rows = Vec::with_capacity(cs.len());
    for &c in &cs {
        let regime = if c < 0.5 - 1e-12 {
            "ir_localized_warped_suppression"
        } else if (c - 0.5).abs() <= 1e-12 {
            "conformal_flat_logarithmic_boundary"
        } else {
            "uv_localized_unsuppressed_floor"
        };
        let r = lam.powf(1.0 - 2.0 * c);
        let w_disc = discrete_uv_weight(c, depth_d);
        let f_exact = continuum_uv_overlap(c, z_ir);
        let norm_simpson = simpson_bulk_norm(c, y_ir, simpson_panels);
        let f_simpson = 1.0 / norm_simpson;
        let simpson_rel_err = (f_simpson - f_exact).abs() / f_exact.max(1e-300);
        let split_vs_flat = ALPHA_EM * (w_disc - w_flat_gauge).abs();
        let split_vs_comp = ALPHA_EM * (w_disc - w_composite_gauge).abs();
        bulk_profile_rows.push(BulkProfileRow {
            bulk_mass_c: c,
            regime: regime.to_string(),
            discrete_layer_ratio_r: r,
            discrete_uv_weight_d22: w_disc,
            continuum_uv_overlap_exact: f_exact,
            continuum_uv_overlap_simpson: f_simpson,
            simpson_relative_error: simpson_rel_err,
            induced_splitting_vs_flat_gauge: split_vs_flat,
            induced_splitting_vs_ir_composite_gauge: split_vs_comp,
            clears_bound_with_composite_gauge: split_vs_comp < ASTRO_SPEED_BOUND,
        });
    }

    let depths = [5usize, 10, 15, 20, 22, 25];
    let mut depth_scaling_rows = Vec::with_capacity(depths.len());
    for &d in &depths {
        depth_scaling_rows.push(DepthScalingRow {
            horosphere_depth_d: d,
            z_ir_warp_factor: lam.powi(d as i32),
            uv_weight_ir_fermion_c0: discrete_uv_weight(0.0, d),
            uv_weight_flat_gauge_c_half: discrete_uv_weight(0.5, d),
            uv_weight_uv_fermion_c075: discrete_uv_weight(0.75, d),
        });
    }

    Pillar1WarpedHorosphereRg {
        horosphere_lambda: lam,
        horosphere_step_k_dy: k_dy,
        critical_gamma_17_decades: critical_gamma,
        flat_qed_matter_log_wall_ratio,
        flat_qcd_log_wall_ratio,
        warped_vs_qcd_suppression_gain_at_gamma_1,
        power_law_rows,
        bulk_profile_depth_d: depth_d,
        bulk_profile_z_ir: z_ir,
        bulk_profile_rows,
        depth_scaling_rows,
    }
}

// ============================================================================
// Pillar 2: Exact 1,152-Element `W(F_4)` Group Generation & Rank-2 / Rank-4 / Rank-6 Projections
// ============================================================================

/// Exact integer-doubled `4 x 4` orthogonal matrix representing `2 M` for `M in W(F_4)`.
/// Every entry of `2 M` lies in `{-2, -1, 0, 1, 2}` and `(2 M) * (2 N) / 2` stays integer!
type Mat4x2 = [[i8; 4]; 4];

fn mat4x2_mul(a: &Mat4x2, b: &Mat4x2) -> Mat4x2 {
    let mut out = [[0i8; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            let mut sum = 0i32;
            for k in 0..4 {
                sum += (a[i][k] as i32) * (b[k][j] as i32);
            }
            assert_eq!(sum % 2, 0, "W(F_4) doubled matrix product must stay even");
            out[i][j] = (sum / 2) as i8;
        }
    }
    out
}

fn mat4x2_to_f64(m: &Mat4x2) -> [[f64; 4]; 4] {
    let mut out = [[0.0; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            out[i][j] = (m[i][j] as f64) * 0.5;
        }
    }
    out
}

/// Generates a finite subgroup of `W(F_4)` from exact doubled generators via deterministic BFS.
fn generate_group_from_generators(gens: &[Mat4x2]) -> Vec<Mat4x2> {
    let id: Mat4x2 = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]];
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    visited.insert(id);
    queue.push_back(id);
    while let Some(cur) = queue.pop_front() {
        for g in gens {
            let nxt = mat4x2_mul(&cur, g);
            if visited.insert(nxt) {
                queue.push_back(nxt);
            }
        }
    }
    visited.into_iter().collect()
}

/// Generates all 1,152 elements of `W(F_4)` directly from its Coxeter reflection generators.
pub fn generate_wf4_1152() -> Vec<Mat4x2> {
    // Generators: swap(0,1), swap(1,2), swap(2,3), flip(3), and half-reflection I - (1/2) J
    let s1: Mat4x2 = [[0, 2, 0, 0], [2, 0, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]];
    let s2: Mat4x2 = [[2, 0, 0, 0], [0, 0, 2, 0], [0, 2, 0, 0], [0, 0, 0, 2]];
    let s3: Mat4x2 = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 0, 2], [0, 0, 2, 0]];
    let s4: Mat4x2 = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, -2]];
    let s5: Mat4x2 = [[1, -1, -1, -1], [-1, 1, -1, -1], [-1, -1, 1, -1], [-1, -1, -1, 1]];
    let grp = generate_group_from_generators(&[s1, s2, s3, s4, s5]);
    assert_eq!(grp.len(), 1152, "W(F_4) has exact order 1152");
    grp
}

/// Generates all 384 elements of the 4D hypercubic Weyl group `B_4`.
pub fn generate_b4_384() -> Vec<Mat4x2> {
    let s1: Mat4x2 = [[0, 2, 0, 0], [2, 0, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]];
    let s2: Mat4x2 = [[2, 0, 0, 0], [0, 0, 2, 0], [0, 2, 0, 0], [0, 0, 0, 2]];
    let s3: Mat4x2 = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 0, 2], [0, 0, 2, 0]];
    let s4: Mat4x2 = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, -2]];
    let grp = generate_group_from_generators(&[s1, s2, s3, s4]);
    assert_eq!(grp.len(), 384, "B_4 has exact order 384");
    grp
}

/// Generates all 192 elements of `W(D_4)` directly from the 12 `D_4` root reflections.
pub fn generate_wd4_from_12_reflections() -> Vec<Mat4x2> {
    let pos_roots = d4_pos_roots_12();
    let mut gens = Vec::with_capacity(12);
    for r in &pos_roots {
        let mut m = [[0i8; 4]; 4];
        for i in 0..4 {
            for j in 0..4 {
                let delta = if i == j { 2 } else { 0 };
                m[i][j] = (delta - 2 * r[i] * r[j]) as i8;
            }
        }
        gens.push(m);
    }
    let grp = generate_group_from_generators(&gens);
    assert_eq!(grp.len(), 192, "W(D_4) has exact order 192");
    grp
}

/// Generates all 48 elements of the spatial octahedral group `O_h` fixing time index `0`.
pub fn generate_oh_48() -> Vec<Mat4x2> {
    let s1: Mat4x2 = [[2, 0, 0, 0], [0, 0, 2, 0], [0, 2, 0, 0], [0, 0, 0, 2]];
    let s2: Mat4x2 = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 0, 2], [0, 0, 2, 0]];
    let s3: Mat4x2 = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, -2]];
    let grp = generate_group_from_generators(&[s1, s2, s3]);
    assert_eq!(grp.len(), 48, "O_h has exact order 48");
    grp
}

/// Exact Reynolds projection norm of a symmetric rank-2 matrix `T` under finite group `G`.
fn reynolds_sym2_max_norm(group: &[Mat4x2], mat: &[[f64; 4]; 4]) -> ([[f64; 4]; 4], f64) {
    let mut avg = [[0.0; 4]; 4];
    let inv_n = 1.0 / (group.len() as f64);
    for gm in group {
        let g = mat4x2_to_f64(gm);
        for i in 0..4 {
            for j in 0..4 {
                let mut val = 0.0;
                for a in 0..4 {
                    for b in 0..4 {
                        val += g[a][i] * mat[a][b] * g[b][j];
                    }
                }
                avg[i][j] += val * inv_n;
            }
        }
    }
    let mut frob = 0.0;
    for row in &avg {
        for &v in row {
            frob += v * v;
        }
    }
    (avg, frob.sqrt())
}

/// Computes exact Reynolds character traces `dim Sym^2_0(R^4)^G` and `dim Sym^4_0(R^4)^G`
/// by summing the exact `O(4)` representation characters
/// `chi_{Sym^2_0}(g) = (t_1^2 + t_2)/2 - 1` and
/// `chi_{Sym^4_0}(g) = (t_1^4 + 6 t_1^2 t_2 + 3 t_2^2 + 8 t_1 t_3 + 6 t_4)/24 - (t_1^2 + t_2)/2`
/// over every group element `g` in `group`.
fn compute_exact_sym2_sym4_invariant_dims(group: &[Mat4x2]) -> (usize, usize) {
    let mat_mul = |a: &[[f64; 4]; 4], b: &[[f64; 4]; 4]| -> [[f64; 4]; 4] {
        let mut c = [[0.0; 4]; 4];
        for i in 0..4 {
            for j in 0..4 {
                let mut s = 0.0;
                for k in 0..4 {
                    s += a[i][k] * b[k][j];
                }
                c[i][j] = s;
            }
        }
        c
    };
    let trace = |m: &[[f64; 4]; 4]| m[0][0] + m[1][1] + m[2][2] + m[3][3];

    let mut sum_sym2_0 = 0.0;
    let mut sum_sym4_0 = 0.0;
    for gm in group {
        let g1 = mat4x2_to_f64(gm);
        let g2 = mat_mul(&g1, &g1);
        let g3 = mat_mul(&g2, &g1);
        let g4 = mat_mul(&g2, &g2);
        let t1 = trace(&g1);
        let t2 = trace(&g2);
        let t3 = trace(&g3);
        let t4 = trace(&g4);

        let chi_sym2 = 0.5 * (t1 * t1 + t2);
        let chi_sym2_0 = chi_sym2 - 1.0;
        let chi_sym4 = (t1.powi(4)
            + 6.0 * t1 * t1 * t2
            + 3.0 * t2 * t2
            + 8.0 * t1 * t3
            + 6.0 * t4)
            / 24.0;
        let chi_sym4_0 = chi_sym4 - chi_sym2;

        sum_sym2_0 += chi_sym2_0;
        sum_sym4_0 += chi_sym4_0;
    }
    let n = group.len() as f64;
    let d2 = (sum_sym2_0 / n).round() as usize;
    let d4 = (sum_sym4_0 / n).round() as usize;
    assert!(((sum_sym2_0 / n) - (d2 as f64)).abs() < 1e-11);
    assert!(((sum_sym4_0 / n) - (d4 as f64)).abs() < 1e-11);
    (d2, d4)
}

/// Evaluates Reynolds-averaged maximum amplitudes of the canonical hypercubic harmonic
/// `H_4(k) = sum_mu k_mu^4 - (1/2)|k|^4` and off-diagonal quartic harmonic
/// `k_0^3 k_1 - (1/2) k_0 k_1 |k|^2` across 5 unit-sphere test vectors.
fn compute_sym4_traceless_invariant_metrics(group: &[Mat4x2]) -> (f64, f64) {
    // Test the canonical hypercubic traceless quartic polynomial:
    // H_4(k) = sum_mu k_mu^4 - (1/2) |k|^4  (harmonic on S^3 since Delta H_4 = 0:
    // wait: Delta(sum k_mu^4) = 12 |k|^2, Delta(|k|^4) = 24 |k|^2, so Delta(sum k_mu^4 - 1/2 |k|^4) = 0!)
    // Also test a generic off-diagonal traceless quartic: k_0^3 k_1 - (3/6) k_0 k_1 |k|^2.
    let test_points: [[f64; 4]; 5] = [
        [1.0, 0.0, 0.0, 0.0],
        [std::f64::consts::FRAC_1_SQRT_2, std::f64::consts::FRAC_1_SQRT_2, 0.0, 0.0],
        [0.5, 0.5, 0.5, 0.5],
        [0.8, 0.6, 0.0, 0.0],
        [0.6, 0.5, 0.5, 0.37416573867739417],
    ];
    let inv_n = 1.0 / (group.len() as f64);
    let mut max_hypercubic = 0.0_f64;
    let mut max_mixed = 0.0_f64;

    for &k in &test_points {
        let mut avg_hyp = 0.0;
        let mut avg_mix = 0.0;
        for gm in group {
            let g = mat4x2_to_f64(gm);
            let mut gk = [0.0; 4];
            for i in 0..4 {
                for j in 0..4 {
                    gk[i] += g[i][j] * k[j];
                }
            }
            let r2: f64 = gk.iter().map(|x| x * x).sum();
            let p4: f64 = gk.iter().map(|x| x.powi(4)).sum();
            let hyp = p4 - 0.5 * r2 * r2;
            let mix = gk[0].powi(3) * gk[1] - 0.5 * gk[0] * gk[1] * r2;
            avg_hyp += hyp * inv_n;
            avg_mix += mix * inv_n;
        }
        max_hypercubic = max_hypercubic.max(avg_hyp.abs());
        max_mixed = max_mixed.max(avg_mix.abs());
    }
    (max_hypercubic, max_mixed)
}

/// Evaluates the explicit `W(F_4)`-invariant degree-6 anisotropy polynomial `Delta_6(k)`.
pub fn wf4_degree6_aniso(k: [f64; 4]) -> f64 {
    let roots = d4_roots_24();
    let mut sum6 = 0.0;
    for r in &roots {
        let dot: f64 = (0..4).map(|mu| (r[mu] as f64) * k[mu]).sum();
        sum6 += dot.powi(6);
    }
    let k2: f64 = k.iter().map(|x| x * x).sum();
    sum6 - 15.0 * k2.powi(3)
}

#[derive(Debug, Clone, Serialize)]
pub struct Dim8SuppressionRow {
    pub energy_gev: f64,
    pub energy_over_m_pl: f64,
    pub dim8_suppression_e4: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar2Wf4Invariants {
    pub wf4_order: usize,
    pub b4_order: usize,
    pub wd4_order: usize,
    pub oh_order: usize,
    pub wf4_dim_sym2_0_inv: usize,
    pub b4_dim_sym2_0_inv: usize,
    pub wd4_dim_sym2_0_inv: usize,
    pub oh_dim_sym2_0_inv: usize,
    pub wf4_dim_sym4_0_inv: usize,
    pub b4_dim_sym4_0_inv: usize,
    pub wd4_dim_sym4_0_inv: usize,
    pub oh_dim_sym4_0_inv: usize,
    pub wf4_sym2_max_residual: f64,
    pub b4_sym2_max_residual: f64,
    pub wd4_sym2_max_residual: f64,
    pub oh_foliation_invariant_norm: f64,
    pub oh_foliation_diag: [f64; 4],
    pub wf4_sym4_hypercubic_residual: f64,
    pub wf4_sym4_mixed_residual: f64,
    pub b4_sym4_hypercubic_residual: f64,
    pub wd4_sym4_hypercubic_residual: f64,
    pub oh_sym4_hypercubic_residual: f64,
    pub wf4_deg6_axial: f64,
    pub wf4_deg6_face_diag_unit: f64,
    pub wf4_deg6_body_diag_unit: f64,
    pub wf4_deg6_max_group_variation: f64,
    pub dim8_suppression_rows: Vec<Dim8SuppressionRow>,
}

pub fn run_pillar2_wf4_invariants() -> Pillar2Wf4Invariants {
    let wf4 = generate_wf4_1152();
    let b4 = generate_b4_384();
    let wd4 = generate_wd4_from_12_reflections();
    let oh = generate_oh_48();

    // Basis of Sym^2_0(R^4): 3 traceless diagonals + 6 off-diagonals
    let mut sym2_basis = Vec::new();
    sym2_basis.push([
        [-0.75, 0.0, 0.0, 0.0],
        [0.0, 0.25, 0.0, 0.0],
        [0.0, 0.0, 0.25, 0.0],
        [0.0, 0.0, 0.0, 0.25],
    ]);
    sym2_basis.push([
        [0.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, -1.0, 0.0],
        [0.0, 0.0, 0.0, 0.0],
    ]);
    sym2_basis.push([
        [0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, -1.0],
    ]);
    for i in 0..4 {
        for j in (i + 1)..4 {
            let mut m = [[0.0; 4]; 4];
            m[i][j] = 1.0;
            m[j][i] = 1.0;
            sym2_basis.push(m);
        }
    }

    let (wf4_dim_sym2_0_inv, wf4_dim_sym4_0_inv) = compute_exact_sym2_sym4_invariant_dims(&wf4);
    let (b4_dim_sym2_0_inv, b4_dim_sym4_0_inv) = compute_exact_sym2_sym4_invariant_dims(&b4);
    let (wd4_dim_sym2_0_inv, wd4_dim_sym4_0_inv) = compute_exact_sym2_sym4_invariant_dims(&wd4);
    let (oh_dim_sym2_0_inv, oh_dim_sym4_0_inv) = compute_exact_sym2_sym4_invariant_dims(&oh);

    let mut wf4_sym2_max_residual = 0.0_f64;
    let mut b4_sym2_max_residual = 0.0_f64;
    let mut wd4_sym2_max_residual = 0.0_f64;
    for basis_m in &sym2_basis {
        let (_, n_wf4) = reynolds_sym2_max_norm(&wf4, basis_m);
        let (_, n_b4) = reynolds_sym2_max_norm(&b4, basis_m);
        let (_, n_wd4) = reynolds_sym2_max_norm(&wd4, basis_m);
        wf4_sym2_max_residual = wf4_sym2_max_residual.max(n_wf4);
        b4_sym2_max_residual = b4_sym2_max_residual.max(n_b4);
        wd4_sym2_max_residual = wd4_sym2_max_residual.max(n_wd4);
    }

    let (oh_fol_mat, oh_fol_norm) = reynolds_sym2_max_norm(&oh, &sym2_basis[0]);
    let oh_foliation_diag = [
        oh_fol_mat[0][0],
        oh_fol_mat[1][1],
        oh_fol_mat[2][2],
        oh_fol_mat[3][3],
    ];

    let (wf4_sym4_hypercubic_residual, wf4_sym4_mixed_residual) =
        compute_sym4_traceless_invariant_metrics(&wf4);
    let (b4_sym4_hypercubic_residual, _) = compute_sym4_traceless_invariant_metrics(&b4);
    let (wd4_sym4_hypercubic_residual, _) = compute_sym4_traceless_invariant_metrics(&wd4);
    let (oh_sym4_hypercubic_residual, _) = compute_sym4_traceless_invariant_metrics(&oh);

    let k_ax = [1.0, 0.0, 0.0, 0.0];
    let s2 = 0.5_f64.sqrt();
    let k_face = [s2, s2, 0.0, 0.0];
    let k_body = [0.5, 0.5, 0.5, 0.5];
    let wf4_deg6_axial = wf4_degree6_aniso(k_ax);
    let wf4_deg6_face_diag_unit = wf4_degree6_aniso(k_face);
    let wf4_deg6_body_diag_unit = wf4_degree6_aniso(k_body);

    // Check W(F_4) invariance of Delta_6(k) over all 1,152 group elements at a generic vector
    let k_gen = [0.71, -0.43, 0.39, 0.27];
    let base_d6 = wf4_degree6_aniso(k_gen);
    let mut max_var = 0.0_f64;
    for gm in &wf4 {
        let g = mat4x2_to_f64(gm);
        let mut gk = [0.0; 4];
        for i in 0..4 {
            for j in 0..4 {
                gk[i] += g[i][j] * k_gen[j];
            }
        }
        max_var = max_var.max((wf4_degree6_aniso(gk) - base_d6).abs());
    }

    let energies = [1.0e0, 1.0e3, 1.0e5, 1.0e6, 1.0e8];
    let mut dim8_suppression_rows = Vec::with_capacity(energies.len());
    for &e in &energies {
        let r = e / M_PLANCK_GEV;
        dim8_suppression_rows.push(Dim8SuppressionRow {
            energy_gev: e,
            energy_over_m_pl: r,
            dim8_suppression_e4: r.powi(4),
        });
    }

    Pillar2Wf4Invariants {
        wf4_order: wf4.len(),
        b4_order: b4.len(),
        wd4_order: wd4.len(),
        oh_order: oh.len(),
        wf4_dim_sym2_0_inv,
        b4_dim_sym2_0_inv,
        wd4_dim_sym2_0_inv,
        oh_dim_sym2_0_inv,
        wf4_dim_sym4_0_inv,
        b4_dim_sym4_0_inv,
        wd4_dim_sym4_0_inv,
        oh_dim_sym4_0_inv,
        wf4_sym2_max_residual,
        b4_sym2_max_residual,
        wd4_sym2_max_residual,
        oh_foliation_invariant_norm: oh_fol_norm,
        oh_foliation_diag,
        wf4_sym4_hypercubic_residual,
        wf4_sym4_mixed_residual,
        b4_sym4_hypercubic_residual,
        wd4_sym4_hypercubic_residual,
        oh_sym4_hypercubic_residual,
        wf4_deg6_axial,
        wf4_deg6_face_diag_unit,
        wf4_deg6_body_diag_unit,
        wf4_deg6_max_group_variation: max_var,
        dim8_suppression_rows,
    }
}

// ============================================================================
// Pillar 3 & Pillar 4: Live 4D Brillouin-Zone 1-Loop Self-Energy & Vacuum Polarization,
// Osterwalder-Schrader vs Fixed-Foliation `O_h x Z_t`, Floquet Zone-Folding,
// Hurwitz-Irrational `atan(2)` Aperiodic Averaging, & Deterministic Poisson Sprinkling
// ============================================================================

/// Evaluates the 4D `D_4` Euclidean lattice Wilson-fermion kinetic vector `K_mu(q)` and
/// Wilson mass `M(q)` for aspect ratio `xi` (isotropic `W(F_4)` when `xi = 1.0`,
/// fixed-foliation `O_h x Z_t` when `xi != 1.0`).
/// Positive `D_4` roots split into 6 mixed temporal-spatial roots (`r_0 = 1`) and 6 spatial roots (`r_0 = 0`).
/// Matching tree-level speed `c_tree = 1` at arbitrary `xi` sets:
/// `w_mixed = 1 / (6 * xi^2)`? Wait: let's check exact moment matching!
/// For mixed roots (`a = 0..5`): `sum r_0^2 = 6`, `sum r_j^2 = 2` (for each `j=1,2,3`).
/// For spatial roots (`a = 6..11`): `sum r_0^2 = 0`, `sum r_j^2 = 4` (for each `j=1,2,3`).
/// With physical coords `r^phys = (xi r_0, r_1, r_2, r_3)`:
/// `M_{00} = 6 w_m xi^2 = 1 => w_m = 1 / (6 xi^2)`,
/// `M_{jj} = 2 w_m + 4 w_s = 1 => w_s = (1 - 1 / (3 xi^2)) / 4`.
/// At isotropic `xi = 1`: `w_m = 1/6`, `w_s = (2/3)/4 = 1/6` (exact `W(F_4)` symmetry!).
/// At anisotropic `xi = 0.70`: `w_m = 1/2.94 = 0.3401`, `w_s = (1 - 1/1.47)/4 = 0.0799` (exact tree `c=1`, broken `W(F_4) -> O_h`!).
/// At pure null-cone `xi = 1/sqrt(3)`: `w_m = 1/2`, `w_s = 0` (exact 12-root null-cone QCA!).
fn d4_aniso_weights(xi: f64) -> (f64, f64) {
    let w_mixed = 1.0 / (6.0 * xi * xi);
    let w_spatial = (1.0 - 1.0 / (3.0 * xi * xi)) / 4.0;
    (w_mixed, w_spatial)
}

/// Evaluates the 4D `D_4` Dirac-Wilson symbol `(K_mu(q), M(q))`, photon dispersion `P_2(q)`,
/// and exact first & second derivatives with respect to physical momentum `p_dir` (`dir in {0, 1}`).
fn d4_lattice_symbols_and_derivs(
    q: [f64; 4],
    xi: f64,
    mass: f64,
    r_wilson: f64,
    dir: usize,
) -> ([f64; 4], f64, f64, [f64; 4], f64, [f64; 4], f64) {
    let pos_roots = d4_pos_roots_12();
    let (w_m, w_s) = d4_aniso_weights(xi);
    let mut k_vec = [0.0; 4];
    let mut dk_vec = [0.0; 4];
    let mut d2k_vec = [0.0; 4];
    let mut m_q = mass;
    let mut dm_q = 0.0;
    let mut d2m_q = 0.0;
    let mut p2 = 0.0;
    let scale_dir = if dir == 0 { xi } else { 1.0 };

    for (idx, r) in pos_roots.iter().enumerate() {
        let is_mixed = idx < 6;
        let w = if is_mixed { w_m } else { w_s };
        let dot = (r[0] as f64) * q[0]
            + (r[1] as f64) * q[1]
            + (r[2] as f64) * q[2]
            + (r[3] as f64) * q[3];
        let s = dot.sin();
        let c = dot.cos();
        let omc = 1.0 - c;
        let r_dir = (r[dir] as f64) * scale_dir;
        let r_dir2 = r_dir * r_dir;

        let r_phys = [
            xi * (r[0] as f64),
            r[1] as f64,
            r[2] as f64,
            r[3] as f64,
        ];
        for mu in 0..4 {
            k_vec[mu] += w * r_phys[mu] * s;
            dk_vec[mu] += w * r_phys[mu] * r_dir * c;
            d2k_vec[mu] += -w * r_phys[mu] * r_dir2 * s;
        }
        m_q += r_wilson * w * omc;
        dm_q += r_wilson * w * r_dir * s;
        d2m_q += r_wilson * w * r_dir2 * c;
        p2 += 2.0 * w * omc;
    }
    (k_vec, m_q, p2, dk_vec, dm_q, d2k_vec, d2m_q)
}

/// Computes the exact analytic 1-loop lattice fermion self-energy kinetic renormalization
/// `(Z_0^psi, Z_1^psi)` and vacuum-polarization kinetic renormalization `(Z_0^gamma, Z_1^gamma)`
/// on a 4D `N^4` momentum grid (exact analytic derivatives, zero finite-difference cancellation).
pub fn compute_d4_one_loop_splittings(
    n_grid: usize,
    xi: f64,
    mass: f64,
    r_wilson: f64,
) -> (f64, f64, f64, f64) {
    let step = 2.0 * PI / (n_grid as f64);
    let vol_inv = 1.0 / ((n_grid as f64).powi(4));
    let m_ir_sq = 0.04;

    let mut z0_ferm_acc = 0.0;
    let mut z1_ferm_acc = 0.0;
    let mut z0_phot_acc = 0.0;
    let mut z1_phot_acc = 0.0;

    let coords: Vec<f64> = (0..n_grid)
        .map(|i| -PI + ((i as f64) + 0.5) * step)
        .collect();

    let dot4 = |a: [f64; 4], b: [f64; 4]| a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3];

    for &k0 in &coords {
        for &k1 in &coords {
            for &k2 in &coords {
                for &k3 in &coords {
                    let k = [k0, k1, k2, k3];
                    for dir in 0..2 {
                        let (kk, mk, p2k, dkk, dmk, d2kk, d2mk) =
                            d4_lattice_symbols_and_derivs(k, xi, mass, r_wilson, dir);
                        let df = dot4(kk, kk) + mk * mk;
                        let ddf = 2.0 * (dot4(kk, dkk) + mk * dmk);
                        let d2df = 2.0 * (dot4(dkk, dkk) + dot4(kk, d2kk) + dmk * dmk + mk * d2mk);
                        let db = p2k + m_ir_sq;

                        // Analytic d/dp_dir [2 K_dir(k+p) / (D_F(k+p) D_B(k))]|_{p=0}
                        let zf_term = 2.0 * (dkk[dir] * df - kk[dir] * ddf) / (df * df * db);

                        // Analytic (1/2) d^2/dp_dir^2 [4 (K(k+p).K(k) - 2 K_2(k+p) K_2(k) + M(k+p)M(k))
                        //   / (D_F(k+p) D_F(k))]|_{p=0} for transverse QED polarization mu = nu = 2
                        // Write N(p) = 4 (K(k+p).K(k) - 2 K_2(k+p) K_2(k) + M(k+p)M(k)), G(p) = N(p)/D_F(k+p)
                        // G'' = (N'' D_F^2 - 2 N' D_F' D_F - N D_F'' D_F + 2 N (D_F')^2) / D_F^3
                        let n0 = 4.0 * (dot4(kk, kk) - 2.0 * kk[2] * kk[2] + mk * mk);
                        let n1 = 4.0 * (dot4(dkk, kk) - 2.0 * dkk[2] * kk[2] + dmk * mk);
                        let n2 = 4.0 * (dot4(d2kk, kk) - 2.0 * d2kk[2] * kk[2] + d2mk * mk);
                        let g2 = (n2 * df * df - 2.0 * n1 * ddf * df - n0 * d2df * df
                            + 2.0 * n0 * ddf * ddf)
                            / (df * df * df);
                        let zp_term = 0.5 * g2 / df;

                        if dir == 0 {
                            z0_ferm_acc += zf_term;
                            z0_phot_acc += zp_term;
                        } else {
                            z1_ferm_acc += zf_term;
                            z1_phot_acc += zp_term;
                        }
                    }
                }
            }
        }
    }

    // Exact 4D D_4 Brillouin-zone measure factor 1 / (2 xi)
    let norm = (4.0 * PI * vol_inv) / (2.0 * xi);
    (
        norm * z0_ferm_acc,
        norm * z1_ferm_acc,
        norm * z0_phot_acc,
        norm * z1_phot_acc,
    )
}

#[derive(Debug, Clone, Serialize)]
pub struct OneLoopLatticeCase {
    pub label: String,
    pub xi_aspect_ratio: f64,
    pub z0_fermion_per_alpha: f64,
    pub z1_fermion_per_alpha: f64,
    pub delta_c_fermion_per_alpha: f64,
    pub z0_photon_per_alpha: f64,
    pub z1_photon_per_alpha: f64,
    pub delta_c_photon_per_alpha: f64,
    pub net_relative_splitting_per_alpha: f64,
    pub physical_splitting_at_alpha_em: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar3OsVsFoliation {
    pub grid_n: usize,
    pub twelve_reflections_closed_on_d4: bool,
    pub isotropic_wf4_case: OneLoopLatticeCase,
    pub anisotropic_oh_xi070_case: OneLoopLatticeCase,
    pub null_cone_oh_case: OneLoopLatticeCase,
    pub anisotropic_vs_astro_violation_factor: f64,
}

pub fn run_pillar3_os_vs_foliation(smoke: bool) -> Pillar3OsVsFoliation {
    let n_grid = if smoke { 8 } else { 12 };
    let mass = 0.55;
    let r_w = 1.0;

    // Verify all 12 D_4 root reflections close on Phi(D_4)
    let pos_roots = d4_pos_roots_12();
    let roots24 = d4_roots_24();
    let root_set: BTreeSet<[i32; 4]> = roots24.iter().copied().collect();
    let mut closed = true;
    for a in &pos_roots {
        for r in &roots24 {
            let dot: i32 = (0..4).map(|mu| a[mu] * r[mu]).sum();
            let img = [
                r[0] - dot * a[0],
                r[1] - dot * a[1],
                r[2] - dot * a[2],
                r[3] - dot * a[3],
            ];
            if !root_set.contains(&img) {
                closed = false;
            }
        }
    }

    let make_case = |label: &str, xi: f64| -> OneLoopLatticeCase {
        let (z0f, z1f, z0p, z1p) = compute_d4_one_loop_splittings(n_grid, xi, mass, r_w);
        // Linear-in-p Dirac kinetic term gives delta c_psi = Z_1^psi - Z_0^psi (no 1/2 factor).
        // Quadratic-in-p Maxwell kinetic term gives delta c_gamma = (1/2) (Z_1^gamma - Z_0^gamma).
        let dcf = z1f - z0f;
        let dcp = 0.5 * (z1p - z0p);
        let net = (dcf - dcp).abs();
        OneLoopLatticeCase {
            label: label.to_string(),
            xi_aspect_ratio: xi,
            z0_fermion_per_alpha: z0f,
            z1_fermion_per_alpha: z1f,
            delta_c_fermion_per_alpha: dcf,
            z0_photon_per_alpha: z0p,
            z1_photon_per_alpha: z1p,
            delta_c_photon_per_alpha: dcp,
            net_relative_splitting_per_alpha: net,
            physical_splitting_at_alpha_em: ALPHA_EM * net,
        }
    };

    let iso = make_case("euclidean_wf4_os_isotropic_xi_1", 1.0);
    let aniso = make_case("fixed_foliation_oh_xi_070", 0.70);
    let null_cone = make_case("fixed_foliation_oh_null_cone_xi_inv_sqrt3", 1.0 / 3.0_f64.sqrt());
    let violation = aniso.physical_splitting_at_alpha_em / ASTRO_SPEED_BOUND;

    Pillar3OsVsFoliation {
        grid_n: n_grid,
        twelve_reflections_closed_on_d4: closed,
        isotropic_wf4_case: iso,
        anisotropic_oh_xi070_case: aniso,
        null_cone_oh_case: null_cone,
        anisotropic_vs_astro_violation_factor: violation,
    }
}

// ============================================================================
// Pillar 4: Real-Time Clock Schedule Comparison
// (Fixed O_h x Z_t vs Periodic A_4/2T Floquet Folding vs Hurwitz-Irrational vs Poisson Sprinkling)
// ============================================================================

/// Exact `2 x 2` unitary matrix exponential `exp(-i (a sigma_z + b sigma_x))`.
fn exp_minus_i_pauli(a: f64, b: f64) -> Matrix2<Complex<f64>> {
    let norm = (a * a + b * b).sqrt();
    if norm < 1e-15 {
        return Matrix2::identity();
    }
    let c = norm.cos();
    let s = norm.sin() / norm;
    let iz = Complex::new(0.0, -s * a);
    let ix = Complex::new(0.0, -s * b);
    Matrix2::new(
        Complex::new(c, 0.0) + iz,
        ix,
        ix,
        Complex::new(c, 0.0) - iz,
    )
}

/// Computes the exact Floquet quasi-energy gap `Delta_F` at the zone-folding momentum
/// `k_fold = pi / (P * a)` for a periodic `P`-step anisotropic orientation clock with
/// radiative anisotropy amplitude `eps_aniso` and orientation modulation `cos(2 pi t / P)`.
pub fn floquet_zone_folding_gap(period_p: usize, eps_aniso: f64, k_val: f64) -> (f64, f64) {
    let mut u_mono = Matrix2::<Complex<f64>>::identity();
    for t in 0..period_p {
        let phase = 2.0 * PI * (t as f64) / (period_p as f64);
        // Propagator step: longitudinal momentum k + periodic transverse anisotropy coupling
        let a = k_val;
        let b = eps_aniso * phase.cos();
        let step = exp_minus_i_pauli(a, b);
        u_mono = step * u_mono;
    }
    // Eigenvalues of SU(2) monodromy U_F have Re(lambda) = Tr(U_F)/2 = cos(P * E_F)
    let half_tr = (0.5 * (u_mono[(0, 0)] + u_mono[(1, 1)]).re).clamp(-1.0, 1.0);
    let theta_f = half_tr.acos(); // in [0, pi]
    // Quasi-energy folded to [-pi/P, pi/P], distance from zone edge pi/P is (pi - theta_f) / P
    let edge_gap = 2.0 * (PI - theta_f) / (period_p as f64);
    let unitarity_err = (u_mono.adjoint() * u_mono - Matrix2::identity()).norm();
    (edge_gap, unitarity_err)
}

/// Deterministic SplitMix64 mixing function (zero `rand` crate; bit-exact across platforms).
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

/// Maps a 64-bit deterministic hash into `(0, 1)`.
fn u64_to_unit_open(x: u64) -> f64 {
    let mant = (x >> 11) as f64;
    (mant + 0.5) / ((1u64 << 53) as f64)
}

/// Generates a deterministic Haar-uniform unit quaternion on `S^3` (hence uniform `SO(3)` rotation)
/// using Box-Muller transform on 4 deterministic SplitMix64 streams (zero `rand`).
fn deterministic_so3_rotation(seed: u64) -> [[f64; 3]; 3] {
    let u1 = u64_to_unit_open(splitmix64(seed.wrapping_mul(4)));
    let u2 = u64_to_unit_open(splitmix64(seed.wrapping_mul(4).wrapping_add(1)));
    let u3 = u64_to_unit_open(splitmix64(seed.wrapping_mul(4).wrapping_add(2)));
    let u4 = u64_to_unit_open(splitmix64(seed.wrapping_mul(4).wrapping_add(3)));

    let r1 = (-2.0 * u1.ln()).sqrt();
    let r2 = (-2.0 * u3.ln()).sqrt();
    let g0 = r1 * (2.0 * PI * u2).cos();
    let g1 = r1 * (2.0 * PI * u2).sin();
    let g2 = r2 * (2.0 * PI * u4).cos();
    let g3 = r2 * (2.0 * PI * u4).sin();
    let norm = (g0 * g0 + g1 * g1 + g2 * g2 + g3 * g3).sqrt();
    let (w, x, y, z) = (g0 / norm, g1 / norm, g2 / norm, g3 / norm);

    [
        [
            1.0 - 2.0 * (y * y + z * z),
            2.0 * (x * y - z * w),
            2.0 * (x * z + y * w),
        ],
        [
            2.0 * (x * y + z * w),
            1.0 - 2.0 * (x * x + z * z),
            2.0 * (y * z - x * w),
        ],
        [
            2.0 * (x * z - y * w),
            2.0 * (y * z + x * w),
            1.0 - 2.0 * (x * x + y * y),
        ],
    ]
}

/// Returns the 12 exact `A_4` rotation matrices in `SO(3, Z)`.
fn a4_rotations_12() -> Vec<[[f64; 3]; 3]> {
    let q_mats: [[[f64; 3]; 3]; 4] = [
        [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
        [[1.0, 0.0, 0.0], [0.0, -1.0, 0.0], [0.0, 0.0, -1.0]],
        [[-1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, -1.0]],
        [[-1.0, 0.0, 0.0], [0.0, -1.0, 0.0], [0.0, 0.0, 1.0]],
    ];
    let t_mats: [[[f64; 3]; 3]; 3] = [
        [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
        [[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]],
        [[0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [1.0, 0.0, 0.0]],
    ];
    let mut out = Vec::with_capacity(12);
    for t in &t_mats {
        for q in &q_mats {
            let mut m = [[0.0; 3]; 3];
            for i in 0..3 {
                for j in 0..3 {
                    for k in 0..3 {
                        m[i][j] += q[i][k] * t[k][j];
                    }
                }
            }
            out.push(m);
        }
    }
    out
}

/// Evaluates a traceless degree-2 spatial anisotropy `M = diag(1, -1/2, -1/2)` rotated by `R`
/// along probe direction `k_hat = (1, 0, 0)` (value `(R^T M R)_{00} = (3/2) R_{00}^2 - 1/2`).
fn rotated_traceless_obs(r: &[[f64; 3]; 3]) -> f64 {
    1.5 * r[0][0] * r[0][0] - 0.5
}

#[derive(Debug, Clone, Serialize)]
pub struct ClockHorizonComparisonRow {
    pub steps_n: usize,
    pub fixed_oh_residual: f64,
    pub hurwitz_irrational_residual: f64,
    pub hurwitz_lean_ceiling: f64,
    pub poisson_sprinkled_rms: f64,
    pub poisson_sprinkled_mean_bias: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct FloquetFoldingRow {
    pub period_p: usize,
    pub k_fold_pi_over_p: f64,
    pub tree_sym2_average_residual: f64,
    pub floquet_folding_gap: f64,
    pub gap_over_aniso_ratio: f64,
    pub monodromy_unitarity_error: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar4RealTimeClockComparison {
    pub radiative_anisotropy_amplitude: f64,
    pub hurwitz_angle_atan2_rad: f64,
    pub floquet_rows: Vec<FloquetFoldingRow>,
    pub horizon_comparison_rows: Vec<ClockHorizonComparisonRow>,
    pub hurwitz_irrational_log_slope: f64,
    pub poisson_sprinkled_rms_log_slope: f64,
    pub t2_tree_sym2_average_residual: f64,
}

pub fn run_pillar4_real_time_clocks(
    fixed_splitting_physical: f64,
    smoke: bool,
) -> Pillar4RealTimeClockComparison {
    let eps_aniso = fixed_splitting_physical;

    // (1) Periodic A_4 (P = 12) and 2T (P = 24) tree Sym^2_0 cancellation + Floquet zone-folding gap
    let a4 = a4_rotations_12();
    let a4_tree_res = a4.iter().map(rotated_traceless_obs).sum::<f64>().abs() / 12.0;

    let t2_units = hurwitz_2t_24();
    let t2_tree_res = t2_units
        .iter()
        .map(|q| {
            // Left multiplication L_q applied to e_0 has (L_q e_0)_0 = q.w
            // Traceless 4D stress E_fol = diag(-3/4, 1/4, 1/4, 1/4) -> 1/4 - q.w^2
            0.25 - q.w * q.w
        })
        .sum::<f64>()
        .abs()
        / 24.0;

    let mut floquet_rows = Vec::new();
    for &(p, tree_res) in &[(12usize, a4_tree_res), (24usize, t2_tree_res)] {
        let k_fold = PI / (p as f64);
        let (gap, u_err) = floquet_zone_folding_gap(p, eps_aniso, k_fold);
        floquet_rows.push(FloquetFoldingRow {
            period_p: p,
            k_fold_pi_over_p: k_fold,
            tree_sym2_average_residual: tree_res,
            floquet_folding_gap: gap,
            gap_over_aniso_ratio: gap / eps_aniso.max(1e-30),
            monodromy_unitarity_error: u_err,
        });
    }

    // (2) Hurwitz-irrational angle theta_* = atan(2) Cesaro cancellation vs Poisson-sprinkled RMS
    let theta_star = 2.0_f64.atan();
    let horizons: &[usize] = if smoke {
        &[16, 64, 256, 1024, 4096]
    } else {
        &[16, 64, 256, 1024, 4096, 16384]
    };
    let ensembles = if smoke { 32usize } else { 64usize };

    let mut rows = Vec::with_capacity(horizons.len());
    let mut xs = Vec::with_capacity(horizons.len());
    let mut ys_hurwitz = Vec::with_capacity(horizons.len());
    let mut ys_poisson = Vec::with_capacity(horizons.len());

    for &n in horizons {
        // Hurwitz-irrational phase Cesaro average |(1/N) sum_{t=0}^{N-1} exp(i t atan(2))|
        // multiplied by fixed_splitting_physical
        let mut re = 0.0;
        let mut im = 0.0;
        for t in 0..n {
            let ang = (t as f64) * theta_star;
            re += ang.cos();
            im += ang.sin();
        }
        let hurwitz_factor = (re * re + im * im).sqrt() / (n as f64);
        let hurwitz_res = eps_aniso * hurwitz_factor;
        let hurwitz_ceil = eps_aniso * (2.0 / (n as f64)); // exact Lean bound sqrt(4 / N^2) = 2 / N

        // Deterministic Poisson-sprinkled ensemble over SO(3) (M independent deterministic runs)
        let mut mean_acc = 0.0;
        let mut sq_acc = 0.0;
        for e in 0..ensembles {
            let base_seed = 0x517C_C1B7_2722_0A95_u64
                .wrapping_add((n as u64).wrapping_mul(1_000_003))
                .wrapping_add((e as u64).wrapping_mul(100_003));
            let mut sum_obs = 0.0;
            for t in 0..n {
                let r = deterministic_so3_rotation(base_seed.wrapping_add(t as u64));
                sum_obs += rotated_traceless_obs(&r);
            }
            let sample = eps_aniso * (sum_obs / (n as f64));
            mean_acc += sample;
            sq_acc += sample * sample;
        }
        let mean_bias = mean_acc / (ensembles as f64);
        let rms = (sq_acc / (ensembles as f64)).sqrt();

        xs.push(n as f64);
        ys_hurwitz.push(hurwitz_ceil); // envelope slope = -1.0; also check actual values <= ceil
        ys_poisson.push(rms);

        rows.push(ClockHorizonComparisonRow {
            steps_n: n,
            fixed_oh_residual: eps_aniso,
            hurwitz_irrational_residual: hurwitz_res,
            hurwitz_lean_ceiling: hurwitz_ceil,
            poisson_sprinkled_rms: rms,
            poisson_sprinkled_mean_bias: mean_bias,
        });
    }

    // Fit Hurwitz log-log slope on the actual residuals directly (using peak envelope / raw)
    let raw_hurwitz: Vec<f64> = rows
        .iter()
        .map(|r| r.hurwitz_irrational_residual.max(1e-30))
        .collect();
    let hurwitz_irrational_log_slope = fit_log_log_slope(&xs, &raw_hurwitz);
    let poisson_sprinkled_rms_log_slope = fit_log_log_slope(&xs, &ys_poisson);

    Pillar4RealTimeClockComparison {
        radiative_anisotropy_amplitude: eps_aniso,
        hurwitz_angle_atan2_rad: theta_star,
        floquet_rows,
        horizon_comparison_rows: rows,
        hurwitz_irrational_log_slope,
        poisson_sprinkled_rms_log_slope,
        t2_tree_sym2_average_residual: t2_tree_res,
    }
}

// ============================================================================
// Pillar 5: Exact Large-`N` / Strong-Coupling CFT Spin-2 Anomalous Dimension Phase Diagram
// ============================================================================

#[derive(Debug, Clone, Serialize)]
pub struct BanksZaksRow {
    pub n_c: usize,
    pub n_f: usize,
    pub beta0: f64,
    pub beta1: f64,
    pub a_star_bz: f64,
    pub g_star_bz: f64,
    pub thooft_lambda_tilde: f64,
    pub gamma_lv_one_loop: f64,
    pub delta_ir_17_decades: f64,
    pub clears_astro_bound: bool,
    pub strong_coupling_flag: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct VenezianoCriticalRow {
    pub flavor_ratio_xf: f64,
    pub critical_thooft_lambda_tilde: f64,
    pub critical_g_star_at_nc3: f64,
    pub gamma_lv_at_critical: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar5CftPhaseDiagram {
    pub critical_gamma_lv: f64,
    pub critical_ads5_mass_sq: f64,
    pub su3_banks_zaks_window: Vec<BanksZaksRow>,
    pub veneziano_critical_curve: Vec<VenezianoCriticalRow>,
    pub critical_coupling_grid: BTreeMap<String, f64>,
}

pub fn run_pillar5_cft_phase_diagram() -> Pillar5CftPhaseDiagram {
    let gamma_crit = 15.0 / 17.0;
    let critical_ads5_mass_sq = gamma_crit * (4.0 + gamma_crit);

    let mut su3_rows = Vec::new();
    let nc = 3.0_f64;
    for nf_u in 9usize..=16usize {
        let nf = nf_u as f64;
        let b0 = (11.0 * nc - 2.0 * nf) / 3.0;
        let b1 = (34.0 / 3.0) * nc * nc - ((10.0 / 3.0) * nc + (nc * nc - 1.0) / nc) * nf;
        let a_star = -b0 / b1;
        let g_star = (16.0 * PI * PI * a_star).sqrt();
        let lam_tilde = a_star * nc;
        let gamma_lv = a_star * (8.0 * (nc * nc - 1.0) / (3.0 * nc) + 4.0 * nf / 3.0);
        let delta_ir = 10.0_f64.powf(-17.0 * gamma_lv);
        su3_rows.push(BanksZaksRow {
            n_c: 3,
            n_f: nf_u,
            beta0: b0,
            beta1: b1,
            a_star_bz: a_star,
            g_star_bz: g_star,
            thooft_lambda_tilde: lam_tilde,
            gamma_lv_one_loop: gamma_lv,
            delta_ir_17_decades: delta_ir,
            clears_astro_bound: delta_ir <= ASTRO_SPEED_BOUND,
            strong_coupling_flag: lam_tilde >= 0.10,
        });
    }

    let mut ven_rows = Vec::new();
    for &xf in &[0.0, 1.0, 2.0, 3.0, 4.0, 5.0] {
        let lam_crit = 45.0 / (68.0 * (2.0 + xf));
        let a_crit_nc3 = lam_crit / 3.0;
        let g_crit_nc3 = (16.0 * PI * PI * a_crit_nc3).sqrt();
        ven_rows.push(VenezianoCriticalRow {
            flavor_ratio_xf: xf,
            critical_thooft_lambda_tilde: lam_crit,
            critical_g_star_at_nc3: g_crit_nc3,
            gamma_lv_at_critical: (4.0 / 3.0) * lam_crit * (2.0 + xf),
        });
    }

    // Exact critical g_* across (N_c, N_f) grid stored in deterministic BTreeMap
    let mut grid = BTreeMap::new();
    for &nc_u in &[2usize, 3, 4, 5] {
        for &nf_u in &[4usize, 8, 12, 16] {
            let ncf = nc_u as f64;
            let nff = nf_u as f64;
            let a_crit = (45.0 * ncf) / (68.0 * (2.0 * (ncf * ncf - 1.0) + ncf * nff));
            let g_crit = (16.0 * PI * PI * a_crit).sqrt();
            grid.insert(format!("nc{nc_u}_nf{nf_u}_g_star_crit"), g_crit);
        }
    }

    Pillar5CftPhaseDiagram {
        critical_gamma_lv: gamma_crit,
        critical_ads5_mass_sq,
        su3_banks_zaks_window: su3_rows,
        veneziano_critical_curve: ven_rows,
        critical_coupling_grid: grid,
    }
}

// ============================================================================
// Top-Level Envelope, Open Boundaries, & CLI Entrypoint
// ============================================================================

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub pillar1_warped_horosphere_rg: Pillar1WarpedHorosphereRg,
    pub pillar2_wf4_invariants: Pillar2Wf4Invariants,
    pub pillar3_os_vs_foliation: Pillar3OsVsFoliation,
    pub pillar4_real_time_clocks: Pillar4RealTimeClockComparison,
    pub pillar5_cft_phase_diagram: Pillar5CftPhaseDiagram,
    pub open_boundaries: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let pillar1 = run_pillar1_warped_horosphere_rg(smoke);
    let pillar2 = run_pillar2_wf4_invariants();
    let pillar3 = run_pillar3_os_vs_foliation(smoke);
    let pillar4 = run_pillar4_real_time_clocks(
        pillar3.anisotropic_oh_xi070_case.physical_splitting_at_alpha_em,
        smoke,
    );
    let pillar5 = run_pillar5_cft_phase_diagram();

    let open_boundaries = vec![
        "Non-perturbative 4D strongly coupled CFT bootstrap proof of gamma_LV >= 1 in a specific UV-complete discrete gauge-matter model remains open (the SU(3) Banks-Zaks window reaches gamma_LV^(1) >= 15/17 only at N_f <= 13 where a_* N_c >= 0.11 requires non-perturbative confirmation).".to_string(),
        "Full non-perturbative Lorentzian Osterwalder-Schrader analytic continuation of an interacting 4D gauge-matter quantum cellular automaton with dynamical chiral fermions remains open beyond perturbative and reflection-positive Euclidean regimes.".to_string(),
        "Direct experimental observation of W(F_4)-allowed dimension-8 O(p^6 a^4) dispersion suppressed by (E / M_Pl)^4 <= 10^{-56} at 100 TeV lies far below current astrophysical sensitivity.".to_string(),
    ];

    let payload = AuditPayload {
        crate_name: "warped-horosphere-os-lorentz-restoration".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        pillar1_warped_horosphere_rg: pillar1,
        pillar2_wf4_invariants: pillar2,
        pillar3_os_vs_foliation: pillar3,
        pillar4_real_time_clocks: pillar4,
        pillar5_cft_phase_diagram: pillar5,
        open_boundaries,
    };

    let payload_json =
        to_pretty_json_deterministic(&payload).expect("payload serializes deterministically");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    AuditEnvelope {
        payload,
        payload_sha256,
    }
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let smoke = args.is_smoke(false);
    let envelope = run_full_audit(smoke);
    let json = to_pretty_json_deterministic(&envelope).expect("envelope serializes");
    if let Some(out_path) = args.out {
        if let Some(parent) = Path::new(&out_path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create parent directory");
            }
        }
        fs::write(&out_path, &json).expect("write results.json");
        eprintln!(
            "wrote {} (mode={}, payload_sha256={})",
            out_path, envelope.payload.mode, envelope.payload_sha256
        );
    } else {
        print!("{json}");
    }
}

// ============================================================================
// Verification & Negative-Control Test Suite
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pillar1_warped_rg_and_bulk_overlap_dichotomy() {
        let p1 = run_pillar1_warped_horosphere_rg(true);
        assert!((p1.horosphere_lambda * (3.0 - 2.0 * 2.0_f64.sqrt()) - 1.0).abs() < 1e-14);
        assert!(p1.flat_qed_matter_log_wall_ratio > 0.25);
        assert!(p1.flat_qcd_log_wall_ratio > 0.025);
        assert!(p1.warped_vs_qcd_suppression_gain_at_gamma_1 > 1.0e15);

        for row in &p1.power_law_rows {
            assert!(row.rk4_relative_error < 1e-9, "gamma={}", row.gamma_lv);
            if row.gamma_lv >= 15.0 / 17.0 - 1e-12 {
                assert!(row.clears_astro_bound);
            } else {
                assert!(!row.clears_astro_bound);
            }
        }

        // Honest UV vs IR dichotomy
        let ir_row = p1
            .bulk_profile_rows
            .iter()
            .find(|r| (r.bulk_mass_c - 0.0).abs() < 1e-12)
            .unwrap();
        let uv_row = p1
            .bulk_profile_rows
            .iter()
            .find(|r| (r.bulk_mass_c - 0.75).abs() < 1e-12)
            .unwrap();
        assert!(ir_row.discrete_uv_weight_d22 < 1e-16);
        assert!(uv_row.discrete_uv_weight_d22 > 0.5);
        assert!(!uv_row.clears_bound_with_composite_gauge);

        for row in &p1.bulk_profile_rows {
            assert!(
                row.simpson_relative_error < 1e-5,
                "c={} err={}",
                row.bulk_mass_c,
                row.simpson_relative_error
            );
        }
    }

    #[test]
    fn test_pillar2_exact_wf4_schur_and_5design_vanishing() {
        let p2 = run_pillar2_wf4_invariants();
        assert_eq!(p2.wf4_order, 1152);
        assert_eq!(p2.b4_order, 384);
        assert_eq!(p2.wd4_order, 192);
        assert_eq!(p2.oh_order, 48);

        assert_eq!(p2.wf4_dim_sym2_0_inv, 0);
        assert_eq!(p2.b4_dim_sym2_0_inv, 0);
        assert_eq!(p2.wd4_dim_sym2_0_inv, 0);
        assert_eq!(p2.oh_dim_sym2_0_inv, 1);

        // Exact character traces: W(F_4) kills all Sym^4_0 (0); B_4 leaves H_4 (1);
        // W(D_4) has only even sign flips so it preserves both H_4 and x_0 x_1 x_2 x_3 (2);
        // O_h preserves both the temporal x_0^4 harmonic and spatial cubic harmonic (2).
        assert_eq!(p2.wf4_dim_sym4_0_inv, 0);
        assert_eq!(p2.b4_dim_sym4_0_inv, 1);
        assert_eq!(p2.wd4_dim_sym4_0_inv, 2);
        assert_eq!(p2.oh_dim_sym4_0_inv, 2);

        assert!(p2.wf4_sym2_max_residual < 1e-14);
        assert!(p2.b4_sym2_max_residual < 1e-14);
        assert!(p2.wd4_sym2_max_residual < 1e-14);
        assert!((p2.oh_foliation_diag[0] + 0.75).abs() < 1e-14);
        assert!((p2.oh_foliation_diag[1] - 0.25).abs() < 1e-14);

        // Sym^4_0 vanishes under W(F_4) (5-design) while surviving under B_4, W(D_4), and O_h
        assert!(p2.wf4_sym4_hypercubic_residual < 1e-14);
        assert!(p2.wf4_sym4_mixed_residual < 1e-14);
        assert!(p2.b4_sym4_hypercubic_residual > 0.4);
        assert!(p2.wd4_sym4_hypercubic_residual > 0.4);
        assert!(p2.oh_sym4_hypercubic_residual > 0.4);

        // Leading allowed W(F_4) anisotropy is degree 6 (dim-8)
        assert!((p2.wf4_deg6_axial + 3.0).abs() < 1e-12);
        assert!((p2.wf4_deg6_face_diag_unit - 3.0).abs() < 1e-12);
        assert!(p2.wf4_deg6_max_group_variation < 1e-12);
    }

    #[test]
    fn test_pillar3_one_loop_os_zero_vs_fixed_foliation_splitting() {
        let p3 = run_pillar3_os_vs_foliation(true);
        assert!(p3.twelve_reflections_closed_on_d4);

        // Exact W(F_4) isotropic Euclidean OS zero control
        assert!(p3.isotropic_wf4_case.delta_c_fermion_per_alpha.abs() < 1e-13);
        assert!(p3.isotropic_wf4_case.delta_c_photon_per_alpha.abs() < 1e-13);
        assert!(p3.isotropic_wf4_case.net_relative_splitting_per_alpha < 1e-13);

        // Fixed foliation O_h x Z_t produces nonzero O(alpha) Collins-Perez speed splitting
        assert!(p3.anisotropic_oh_xi070_case.delta_c_fermion_per_alpha.abs() > 1e-3);
        assert!(p3.anisotropic_oh_xi070_case.delta_c_photon_per_alpha.abs() > 1e-3);
        assert!(p3.anisotropic_oh_xi070_case.net_relative_splitting_per_alpha > 1e-3);
        assert!(p3.anisotropic_vs_astro_violation_factor > 1e9);

        // Pure null-cone xi = 1/sqrt(3) also breaks W(F_4) -> O_h with nonzero 1-loop splitting
        assert!(p3.null_cone_oh_case.net_relative_splitting_per_alpha > 1e-3);
    }

    #[test]
    fn test_pillar4_floquet_folding_hurwitz_and_poisson_sprinkling() {
        let p3 = run_pillar3_os_vs_foliation(true);
        let p4 = run_pillar4_real_time_clocks(
            p3.anisotropic_oh_xi070_case.physical_splitting_at_alpha_em,
            true,
        );

        // Exact tree Sym^2_0 cancellation on A_4 and 2T, yet nonzero Floquet Bragg gap at k = pi/P
        assert!(p4.t2_tree_sym2_average_residual < 1e-14);
        for frow in &p4.floquet_rows {
            assert!(frow.tree_sym2_average_residual < 1e-14);
            assert!(frow.monodromy_unitarity_error < 1e-13);
            assert!(frow.floquet_folding_gap > 0.0);
            assert!((frow.gap_over_aniso_ratio - 1.0).abs() < 0.15);
        }

        // Hurwitz-irrational atan(2) obeys exact Lean 2/N ceiling and beats Poisson O(1/sqrt(N))
        for row in &p4.horizon_comparison_rows {
            assert!(row.hurwitz_irrational_residual <= row.hurwitz_lean_ceiling * (1.0 + 1e-12));
        }
        let last = p4.horizon_comparison_rows.last().unwrap();
        assert!(last.hurwitz_irrational_residual < last.poisson_sprinkled_rms);
        assert!((p4.poisson_sprinkled_rms_log_slope + 0.5).abs() < 0.12);
        assert!(p4.hurwitz_irrational_log_slope < -0.75);
    }

    #[test]
    fn test_pillar5_cft_phase_diagram_and_banks_zaks_window() {
        let p5 = run_pillar5_cft_phase_diagram();
        assert!((p5.critical_ads5_mass_sq - 1245.0 / 289.0).abs() < 1e-12);

        let nf16 = p5.su3_banks_zaks_window.iter().find(|r| r.n_f == 16).unwrap();
        let nf14 = p5.su3_banks_zaks_window.iter().find(|r| r.n_f == 14).unwrap();
        let nf13 = p5.su3_banks_zaks_window.iter().find(|r| r.n_f == 13).unwrap();
        let nf12 = p5.su3_banks_zaks_window.iter().find(|r| r.n_f == 12).unwrap();

        assert!(!nf16.clears_astro_bound);
        assert!(!nf14.clears_astro_bound);
        assert!(nf13.clears_astro_bound);
        assert!(nf12.clears_astro_bound);
        assert!(nf12.strong_coupling_flag);
        assert!((nf12.gamma_lv_one_loop - 104.0 / 75.0).abs() < 1e-12);

        for vrow in &p5.veneziano_critical_curve {
            assert!((vrow.gamma_lv_at_critical - 15.0 / 17.0).abs() < 1e-12);
        }
    }

    #[test]
    fn test_deterministic_json_bit_exact_and_brand_clean() {
        let env1 = run_full_audit(true);
        let env2 = run_full_audit(true);
        assert_eq!(env1.payload_sha256, env2.payload_sha256);
        let j1 = to_pretty_json_deterministic(&env1).unwrap();
        let j2 = to_pretty_json_deterministic(&env2).unwrap();
        assert_eq!(j1, j2);
        assert!(!j1.contains(": -0.0,") && !j1.contains(": -0.0\n"));
        assert!(!j1.contains(concat!("/", "Users", "/")));
        assert!(!j1.to_lowercase().contains(concat!("vibe", " ", "theory")));
    }
}
