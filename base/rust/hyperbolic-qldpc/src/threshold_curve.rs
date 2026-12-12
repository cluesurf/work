//! Reproducible code-capacity threshold curve sweep, crossing/slope analysis,
//! spacetime overhead comparison, and flat Tailwind SVG plot for 4D hyperbolic
//! 120-cell qutrit qLDPC codes vs distance-matched 2D rotated surface codes.

use base::json::to_pretty_json_deterministic;
use rayon::prelude::*;
use serde::Serialize;
use std::collections::{BTreeMap, VecDeque};
use std::fmt::Write as _;
use std::time::Instant;

use super::{
    blossom_max_weight_matching, build_davis_base, build_davis_cyclic_qutrit, build_polytope_120,
    decode_gf3_serial_bp_osd2, wilson_ci95, CircuitRng, Code4DSingleShot, GF3SpanScratch,
    RotatedSurfaceCode, SerialBpWorkspace,
};

// =================================================================================================
// 1. PUBLIC DATA STRUCTURES (SERIALIZED DETERMINISTICALLY WITH BTreeMap / VEC ONLY)
// =================================================================================================

#[derive(Clone, Debug, Serialize)]
pub struct ThresholdSweepPoint {
    pub p: f64,
    pub trials: usize,
    pub failures: usize,
    pub rate_block: f64,
    pub ci95_block: [f64; 2],
    pub rate_per_logical: f64,
    pub ci95_per_logical: [f64; 2],
    pub bp_converged_pct: Option<f64>,
    pub mwpm_exact_pct: Option<f64>,
}

#[derive(Clone, Debug, Serialize)]
pub struct SlopeFit {
    pub alpha: f64,
    pub intercept_ln: f64,
    pub p_scale: f64,
    pub r_squared: f64,
    pub points_used: usize,
    pub theoretical_distance_exponent: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct CodeCurveSummary {
    pub id: String,
    pub label: String,
    pub family: String,
    pub qudit_dim: usize,
    pub n_data: usize,
    pub n_total_with_ancillas: usize,
    pub k: usize,
    pub distance: usize,
    pub encoding_rate: f64,
    pub data_qudits_per_logical: f64,
    pub total_qudits_per_logical: f64,
    pub css_defects: usize,
    pub decoder: String,
    pub below_threshold_slope: Option<SlopeFit>,
    pub points: Vec<ThresholdSweepPoint>,
}

#[derive(Clone, Debug, Serialize)]
pub struct CrossingPointSummary {
    pub comparison: String,
    pub metric: String,
    pub bracket_p: [f64; 2],
    pub p_threshold_log_interp: f64,
    pub p_threshold_linear_interp: f64,
    pub rate_at_crossing: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct BreakEvenEntry {
    pub hyperbolic_code_id: String,
    pub hyperbolic_n_data: usize,
    pub hyperbolic_n_total: usize,
    pub hyperbolic_k: usize,
    pub surface_d: usize,
    pub surface_data_qubits_for_k: usize,
    pub surface_total_qubits_for_k: usize,
    pub data_qudit_overhead_reduction_factor: f64,
    pub total_qudit_overhead_reduction_factor: f64,
    pub two_qubit_encoding_total_reduction_factor: f64,
    pub spacetime_volume_reduction_single_shot_vs_d_rounds: f64,
    pub p_break_even_per_logical: Option<f64>,
    pub beats_surface_at_lowest_p: bool,
    pub beats_surface_p_window: Option<[f64; 2]>,
    pub hyperbolic_per_logical_at_lowest_p: f64,
    pub surface_per_logical_at_lowest_p: f64,
    pub hyperbolic_block_at_lowest_p: f64,
    pub surface_k_copies_block_at_lowest_p: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct ThresholdHonestyFlags {
    pub noise_model: String,
    pub is_code_capacity: bool,
    pub is_phenomenological: bool,
    pub is_circuit_level: bool,
    pub all_rates_from_live_monte_carlo_decoding: bool,
    pub analytic_approximation_used: bool,
    pub css_orthogonality_verified: bool,
    pub finite_size_family_only: bool,
    pub equal_physical_error_rate_axis_assumed: bool,
    pub circuit_level_threshold_lower_than_code_capacity: bool,
    pub notes: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct ThresholdCurveReport {
    pub suite: String,
    pub mode: String,
    pub wall_ms: f64,
    pub p_grid: Vec<f64>,
    pub hyperbolic_codes: Vec<CodeCurveSummary>,
    pub surface_codes: Vec<CodeCurveSummary>,
    pub crossings: BTreeMap<String, Option<CrossingPointSummary>>,
    pub break_even_table: Vec<BreakEvenEntry>,
    pub honesty_flags: ThresholdHonestyFlags,
}

// =================================================================================================
// 2. LOG-SPACED GRID & EXACT 2D ROTATED SURFACE CODE-CAPACITY MWPM DECODER
// =================================================================================================

/// Build a reproducible log-spaced grid spanning `[p_min, p_max]` with `count` points.
pub fn build_log_spaced_grid(p_min: f64, p_max: f64, count: usize) -> Vec<f64> {
    assert!(count >= 2 && p_min > 0.0 && p_max > p_min);
    let ratio = p_max / p_min;
    let denom = (count - 1) as f64;
    (0..count)
        .map(|i| {
            let raw = if i == 0 {
                p_min
            } else if i + 1 == count {
                p_max
            } else {
                p_min * ratio.powf((i as f64) / denom)
            };
            (raw * 1_000_000.0).round() / 1_000_000.0
        })
        .collect()
}

/// Precomputed exact 2D code-capacity shortest-path table for a rotated surface code `[[d^2, 1, d]]`.
struct Surface2DCodeCapacityMwpm {
    n_z: usize,
    /// `pair_dist[u][v]` = shortest graph distance between Z-checks `u` and `v`.
    pair_dist: Vec<Vec<i64>>,
    /// `pair_obs[u][v]` = observable flip parity along shortest path `u -> v` (0 or 1).
    pair_obs: Vec<Vec<u8>>,
    /// `bnd_dist[u]` = shortest graph distance from Z-check `u` to either rough boundary.
    bnd_dist: Vec<i64>,
    /// `bnd_obs[u]` = observable flip parity along shortest path from `u` to its nearest boundary.
    bnd_obs: Vec<u8>,
}

impl Surface2DCodeCapacityMwpm {
    fn build(code: &RotatedSurfaceCode) -> Self {
        let n_z = code.n_z;
        let bnd_node = n_z;

        let mut is_logical_z = vec![false; code.n_data];
        for &dq in &code.logical_z_data {
            is_logical_z[dq] = true;
        }

        let mut incident: Vec<Vec<usize>> = vec![Vec::new(); code.n_data];
        for (zi, chk) in code.z_checks.iter().enumerate() {
            for &dq in chk {
                incident[dq].push(zi);
            }
        }

        // Build adjacency list over 0..=n_z (node n_z is the boundary).
        // Each edge carries (neighbor, flips_obs).
        let mut adj: Vec<Vec<(usize, u8)>> = vec![Vec::new(); n_z + 1];
        for (dq, checks) in incident.iter().enumerate() {
            let flips = if is_logical_z[dq] { 1u8 } else { 0u8 };
            match checks.len() {
                1 => {
                    let u = checks[0];
                    adj[u].push((bnd_node, flips));
                    adj[bnd_node].push((u, flips));
                }
                2 => {
                    let u = checks[0];
                    let v = checks[1];
                    adj[u].push((v, flips));
                    adj[v].push((u, flips));
                }
                other => {
                    panic!("Rotated surface data qubit {dq} has unexpected Z-check degree {other}");
                }
            }
        }

        let mut pair_dist = vec![vec![i64::MAX / 8; n_z]; n_z];
        let mut pair_obs = vec![vec![0u8; n_z]; n_z];
        let mut bnd_dist = vec![i64::MAX / 8; n_z];
        let mut bnd_obs = vec![0u8; n_z];

        // Exact unweighted BFS from each Z-check u in 0..n_z.
        // Do NOT traverse through the boundary node (matching goes via interior paths,
        // or directly to the boundary).
        for src in 0..n_z {
            let mut dist = vec![i64::MAX / 8; n_z + 1];
            let mut obs = vec![0u8; n_z + 1];
            let mut q = VecDeque::new();
            dist[src] = 0;
            obs[src] = 0;
            q.push_back(src);

            while let Some(u) = q.pop_front() {
                if u == bnd_node {
                    continue;
                }
                let du = dist[u];
                let ou = obs[u];
                for &(v, fl) in &adj[u] {
                    let nd = du + 1;
                    if nd < dist[v] {
                        dist[v] = nd;
                        obs[v] = ou ^ fl;
                        if v != bnd_node {
                            q.push_back(v);
                        }
                    }
                }
            }

            for dst in 0..n_z {
                pair_dist[src][dst] = dist[dst];
                pair_obs[src][dst] = obs[dst];
            }
            bnd_dist[src] = dist[bnd_node];
            bnd_obs[src] = obs[bnd_node];
        }

        Self {
            n_z,
            pair_dist,
            pair_obs,
            bnd_dist,
            bnd_obs,
        }
    }

    /// Exact minimum-weight perfect matching on the active Z-syndrome defects via Edmonds Blossom.
    fn decode(&self, defects: &[usize]) -> (u8, bool) {
        let m = defects.len();
        if m == 0 {
            return (0, true);
        }
        if m == 1 {
            return (self.bnd_obs[defects[0]], true);
        }
        if m == 2 {
            let u = defects[0];
            let v = defects[1];
            let c_pair = self.pair_dist[u][v];
            let c_bnd = self.bnd_dist[u] + self.bnd_dist[v];
            if c_pair <= c_bnd {
                return (self.pair_obs[u][v], true);
            } else {
                return (self.bnd_obs[u] ^ self.bnd_obs[v], true);
            }
        }

        let mut max_c = 1i64;
        for &u in defects {
            max_c = max_c.max(self.bnd_dist[u]);
        }
        for i in 0..m {
            for j in (i + 1)..m {
                max_c = max_c.max(self.pair_dist[defects[i]][defects[j]]);
            }
        }

        let nb = 2 * m;
        let big_w = 2 * max_c + 1000;
        let mut w = vec![vec![0i64; nb + 1]; nb + 1];

        for i in 0..m {
            let u = defects[i];
            let wb = big_w - self.bnd_dist[u];
            // Connect defect i to its boundary twin m + i (and allow twin-twin zero-cost pairing)
            w[i + 1][m + i + 1] = wb;
            w[m + i + 1][i + 1] = wb;
            for j in (i + 1)..m {
                let v = defects[j];
                let wv = big_w - self.pair_dist[u][v];
                w[i + 1][j + 1] = wv;
                w[j + 1][i + 1] = wv;
                w[m + i + 1][m + j + 1] = big_w;
                w[m + j + 1][m + i + 1] = big_w;
            }
        }
        // Also allow cross-boundary matching to any twin so odd-size subsets match cleanly.
        for i in 0..m {
            let wb = big_w - self.bnd_dist[defects[i]];
            for j in 0..m {
                if i != j {
                    w[i + 1][m + j + 1] = wb;
                    w[m + j + 1][i + 1] = wb;
                }
            }
        }

        let matched = blossom_max_weight_matching(nb, &w);
        let mut pred_obs = 0u8;
        let mut all_matched = true;
        for i in 0..m {
            let partner = matched[i + 1];
            if partner == 0 {
                all_matched = false;
                continue;
            }
            if partner > m {
                pred_obs ^= self.bnd_obs[defects[i]];
            } else if i + 1 < partner {
                pred_obs ^= self.pair_obs[defects[i]][defects[partner - 1]];
            }
        }
        (pred_obs, all_matched)
    }
}

// =================================================================================================
// 3. LIVE MONTE CARLO CODE-CAPACITY EVALUATORS (4D GF(3) BP+OSD-2 AND 2D SURFACE MWPM)
// =================================================================================================

#[inline]
fn per_logical_from_block(rate_block: f64, k: usize) -> f64 {
    if k <= 1 {
        return rate_block.clamp(0.0, 1.0);
    }
    if rate_block <= 0.0 {
        0.0
    } else if rate_block >= 1.0 {
        1.0
    } else {
        1.0 - (1.0 - rate_block).powf(1.0 / (k as f64))
    }
}

fn eval_4d_code_capacity_point(
    code: &Code4DSingleShot,
    p: f64,
    trials: usize,
    bp_iters: usize,
    lambda_osd1: usize,
    lambda_osd2: usize,
    base_seed: u64,
) -> ThresholdSweepPoint {
    let n_chunks = rayon::current_num_threads().max(1);
    let chunk_size = (trials + n_chunks - 1) / n_chunks;
    let ranges: Vec<(usize, usize)> = (0..n_chunks)
        .filter_map(|ti| {
            let s = ti * chunk_size;
            if s < trials {
                Some((s, (s + chunk_size).min(trials)))
            } else {
                None
            }
        })
        .collect();

    let p_prior = p.clamp(1e-4, 0.45);
    let agg: Vec<(usize, usize)> = ranges
        .into_par_iter()
        .map(|(start, end)| {
            let mut ws = SerialBpWorkspace::new(&code.hx);
            let mut sc_hz = GF3SpanScratch::new(code.span_hz.n_words);
            let mut e_z = vec![0u8; code.n];
            let mut s_x = vec![0u8; code.hx.n_checks];
            let mut e_hat = vec![0u8; code.n];
            let mut s_res = vec![0u8; code.hx.n_checks];

            let mut failures = 0usize;
            let mut bp_conv = 0usize;

            for trial_idx in start..end {
                let mut rng = CircuitRng::from_stream(base_seed, trial_idx as u64);
                e_z.fill(0);
                if p > 0.0 {
                    for q in 0..code.n {
                        if rng.next_unit() < p {
                            e_z[q] = rng.sample_trit_nz();
                        }
                    }
                }

                code.hx.apply(&e_z, &mut s_x);
                if s_x.iter().all(|&v| v == 0) {
                    bp_conv += 1;
                    if !code.span_hz.dense_in_span_ro(&e_z, &mut sc_hz) {
                        failures += 1;
                    }
                    continue;
                }

                let bp_ok = super::run_gf3_serial_bp(
                    &code.hx,
                    &s_x,
                    p_prior,
                    0.0,
                    bp_iters,
                    0.55,
                    &mut ws,
                    &mut e_hat,
                );
                let solved = if bp_ok {
                    bp_conv += 1;
                    true
                } else {
                    decode_gf3_serial_bp_osd2(
                        &code.hx,
                        &s_x,
                        p_prior,
                        1,
                        0.55,
                        lambda_osd1,
                        lambda_osd2,
                        &mut ws,
                        &mut e_hat,
                    )
                };

                if !solved {
                    failures += 1;
                } else {
                    for q in 0..code.n {
                        e_z[q] = (e_z[q] + 2 * e_hat[q]) % 3;
                    }
                    code.hx.apply(&e_z, &mut s_res);
                    if s_res.iter().any(|&v| v != 0)
                        || !code.span_hz.dense_in_span_ro(&e_z, &mut sc_hz)
                    {
                        failures += 1;
                    }
                }
            }
            (failures, bp_conv)
        })
        .collect();

    let mut failures = 0usize;
    let mut bp_conv = 0usize;
    for (f, b) in agg {
        failures += f;
        bp_conv += b;
    }

    let rate_block = (failures as f64) / (trials as f64);
    let mut ci95_block = wilson_ci95(failures, trials);
    if failures == 0 {
        ci95_block[0] = 0.0;
    }
    let rate_per_logical = per_logical_from_block(rate_block, code.k);
    let ci95_per_logical = [
        per_logical_from_block(ci95_block[0], code.k),
        per_logical_from_block(ci95_block[1], code.k),
    ];

    ThresholdSweepPoint {
        p,
        trials,
        failures,
        rate_block,
        ci95_block,
        rate_per_logical,
        ci95_per_logical,
        bp_converged_pct: Some(100.0 * (bp_conv as f64) / (trials as f64)),
        mwpm_exact_pct: None,
    }
}

fn eval_surface_2d_code_capacity_point(
    code: &RotatedSurfaceCode,
    mwpm: &Surface2DCodeCapacityMwpm,
    p: f64,
    trials: usize,
    base_seed: u64,
) -> ThresholdSweepPoint {
    let n_chunks = rayon::current_num_threads().max(1);
    let chunk_size = (trials + n_chunks - 1) / n_chunks;
    let ranges: Vec<(usize, usize)> = (0..n_chunks)
        .filter_map(|ti| {
            let s = ti * chunk_size;
            if s < trials {
                Some((s, (s + chunk_size).min(trials)))
            } else {
                None
            }
        })
        .collect();

    let agg: Vec<(usize, usize)> = ranges
        .into_par_iter()
        .map(|(start, end)| {
            let mut err = vec![0u8; code.n_data];
            let mut defects = Vec::with_capacity(mwpm.n_z);
            let mut failures = 0usize;
            let mut exact_cnt = 0usize;

            for trial_idx in start..end {
                let mut rng = CircuitRng::from_stream(base_seed, trial_idx as u64);
                err.fill(0);
                if p > 0.0 {
                    for dq in 0..code.n_data {
                        if rng.next_unit() < p {
                            err[dq] = 1;
                        }
                    }
                }

                defects.clear();
                for (zi, chk) in code.z_checks.iter().enumerate() {
                    let mut parity = 0u8;
                    for &dq in chk {
                        parity ^= err[dq];
                    }
                    if parity != 0 {
                        defects.push(zi);
                    }
                }

                let mut actual_obs = 0u8;
                for &dq in &code.logical_z_data {
                    actual_obs ^= err[dq];
                }

                let (pred_obs, exact) = mwpm.decode(&defects);
                if exact {
                    exact_cnt += 1;
                }
                if pred_obs != actual_obs {
                    failures += 1;
                }
            }
            (failures, exact_cnt)
        })
        .collect();

    let mut failures = 0usize;
    let mut exact_cnt = 0usize;
    for (f, e) in agg {
        failures += f;
        exact_cnt += e;
    }

    let rate_block = (failures as f64) / (trials as f64);
    let mut ci95_block = wilson_ci95(failures, trials);
    if failures == 0 {
        ci95_block[0] = 0.0;
    }

    ThresholdSweepPoint {
        p,
        trials,
        failures,
        rate_block,
        ci95_block,
        rate_per_logical: rate_block,
        ci95_per_logical: ci95_block,
        bp_converged_pct: None,
        mwpm_exact_pct: Some(100.0 * (exact_cnt as f64) / (trials as f64)),
    }
}

// =================================================================================================
// 4. LOG-LOG SLOPE FITTING, CROSSING POINT ESTIMATION, AND BREAK-EVEN OVERHEAD TABLE
// =================================================================================================

fn fit_below_threshold_slope(points: &[ThresholdSweepPoint], distance: usize) -> Option<SlopeFit> {
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for pt in points {
        if pt.p > 0.0
            && pt.failures >= 2
            && pt.failures < pt.trials
            && pt.rate_per_logical > 0.0
            && pt.rate_per_logical < 0.15
        {
            xs.push(pt.p.ln());
            ys.push(pt.rate_per_logical.ln());
        }
    }
    if xs.len() < 2 {
        // Fallback: allow single-failure points if too few >=2 points are in the below-threshold regime
        xs.clear();
        ys.clear();
        for pt in points {
            if pt.p > 0.0
                && pt.failures > 0
                && pt.failures < pt.trials
                && pt.rate_per_logical > 0.0
                && pt.rate_per_logical < 0.20
            {
                xs.push(pt.p.ln());
                ys.push(pt.rate_per_logical.ln());
            }
        }
    }
    let n = xs.len();
    if n < 2 {
        return None;
    }

    let nf = n as f64;
    let mean_x = xs.iter().sum::<f64>() / nf;
    let mean_y = ys.iter().sum::<f64>() / nf;
    let mut sxx = 0.0;
    let mut sxy = 0.0;
    let mut syy = 0.0;
    for i in 0..n {
        let dx = xs[i] - mean_x;
        let dy = ys[i] - mean_y;
        sxx += dx * dx;
        sxy += dx * dy;
        syy += dy * dy;
    }
    if sxx <= 1e-18 {
        return None;
    }
    let alpha = sxy / sxx;
    let intercept_ln = mean_y - alpha * mean_x;
    let r_squared = if syy > 1e-18 {
        ((sxy * sxy) / (sxx * syy)).clamp(0.0, 1.0)
    } else {
        1.0
    };
    let p_scale = if alpha.abs() > 1e-9 {
        (-intercept_ln / alpha).exp()
    } else {
        0.0
    };

    Some(SlopeFit {
        alpha,
        intercept_ln,
        p_scale,
        r_squared,
        points_used: n,
        theoretical_distance_exponent: ((distance + 1) as f64) / 2.0,
    })
}

/// Detect the crossing where `high_rates` (larger code/distance) rises from strictly below
/// `low_rates` (smaller code/distance) to strictly above `low_rates`.
fn estimate_crossing(
    comparison: &str,
    metric: &str,
    p_grid: &[f64],
    low_rates: &[f64],
    high_rates: &[f64],
) -> Option<CrossingPointSummary> {
    let n = p_grid.len();
    if n < 2 || low_rates.len() != n || high_rates.len() != n {
        return None;
    }

    // Scan from left to right for the last genuine transition where (high - low) changes sign
    // from strictly negative to strictly positive above the ultra-low-p shot-noise floor.
    let mut best_pair: Option<(usize, usize)> = None;
    let mut last_neg: Option<usize> = None;
    for i in 0..n {
        if p_grid[i] < 0.015 {
            continue;
        }
        let diff = high_rates[i] - low_rates[i];
        if diff < -1e-12 && low_rates[i] > 1e-4 {
            last_neg = Some(i);
        } else if diff > 1e-12 && high_rates[i] > 5e-3 {
            if let Some(lo) = last_neg {
                best_pair = Some((lo, i));
                last_neg = None;
            }
        }
    }

    let (lo, hi) = best_pair?;
    let d0 = high_rates[lo] - low_rates[lo];
    let d1 = high_rates[hi] - low_rates[hi];
    let t = (-d0) / (d1 - d0);
    let p_linear = p_grid[lo] + t * (p_grid[hi] - p_grid[lo]);
    let p_log = (p_grid[lo].ln() + t * (p_grid[hi].ln() - p_grid[lo].ln())).exp();
    let rate_cross = low_rates[lo] + t * (low_rates[hi] - low_rates[lo]);

    Some(CrossingPointSummary {
        comparison: comparison.to_string(),
        metric: metric.to_string(),
        bracket_p: [p_grid[lo], p_grid[hi]],
        p_threshold_log_interp: p_log,
        p_threshold_linear_interp: p_linear,
        rate_at_crossing: rate_cross,
    })
}

fn build_break_even_entry(hyp: &CodeCurveSummary, surf: &CodeCurveSummary) -> BreakEvenEntry {
    let k = hyp.k;
    let surf_data_k = k * surf.n_data;
    let surf_tot_k = k * surf.n_total_with_ancillas;

    let mut p_break_even: Option<f64> = None;
    let mut win_lo: Option<f64> = None;
    let mut win_hi: Option<f64> = None;

    for i in 0..hyp.points.len() {
        let ph = hyp.points[i].rate_per_logical;
        let ps = surf.points[i].rate_per_logical;
        if ph < ps {
            if win_lo.is_none() {
                win_lo = Some(hyp.points[i].p);
            }
            win_hi = Some(hyp.points[i].p);
        }
        if i + 1 < hyp.points.len() && p_break_even.is_none() {
            let d0 = hyp.points[i].rate_per_logical - surf.points[i].rate_per_logical;
            let d1 = hyp.points[i + 1].rate_per_logical - surf.points[i + 1].rate_per_logical;
            if (d0 < 0.0 && d1 > 0.0) || (d0 > 0.0 && d1 < 0.0) {
                let t = (-d0) / (d1 - d0);
                let p0 = hyp.points[i].p;
                let p1 = hyp.points[i + 1].p;
                p_break_even = Some((p0.ln() + t * (p1.ln() - p0.ln())).exp());
            }
        }
    }

    let hyp_low = hyp.points.first().map(|pt| pt.rate_per_logical).unwrap_or(0.0);
    let hyp_blk_low = hyp.points.first().map(|pt| pt.rate_block).unwrap_or(0.0);
    let surf_low = surf.points.first().map(|pt| pt.rate_per_logical).unwrap_or(0.0);
    let surf_k_blk_low = if surf_low <= 0.0 {
        0.0
    } else if surf_low >= 1.0 {
        1.0
    } else {
        1.0 - (1.0 - surf_low).powi(k as i32)
    };

    BreakEvenEntry {
        hyperbolic_code_id: hyp.id.clone(),
        hyperbolic_n_data: hyp.n_data,
        hyperbolic_n_total: hyp.n_total_with_ancillas,
        hyperbolic_k: k,
        surface_d: surf.distance,
        surface_data_qubits_for_k: surf_data_k,
        surface_total_qubits_for_k: surf_tot_k,
        data_qudit_overhead_reduction_factor: (surf_data_k as f64) / (hyp.n_data as f64),
        total_qudit_overhead_reduction_factor: (surf_tot_k as f64)
            / (hyp.n_total_with_ancillas as f64),
        two_qubit_encoding_total_reduction_factor: (surf_tot_k as f64)
            / ((2 * hyp.n_total_with_ancillas) as f64),
        spacetime_volume_reduction_single_shot_vs_d_rounds: ((surf_tot_k * surf.distance) as f64)
            / (hyp.n_total_with_ancillas as f64),
        p_break_even_per_logical: p_break_even,
        beats_surface_at_lowest_p: hyp_low < surf_low,
        beats_surface_p_window: match (win_lo, win_hi) {
            (Some(a), Some(b)) => Some([a, b]),
            _ => None,
        },
        hyperbolic_per_logical_at_lowest_p: hyp_low,
        surface_per_logical_at_lowest_p: surf_low,
        hyperbolic_block_at_lowest_p: hyp_blk_low,
        surface_k_copies_block_at_lowest_p: surf_k_blk_low,
    }
}

// =================================================================================================
// 5. MAIN ENTRYPOINTS FOR SWEEP EXECUTION
// =================================================================================================

pub(crate) fn run_threshold_curve_with_codes(
    is_smoke: bool,
    davis_z3: &Code4DSingleShot,
    davis_z5: &Code4DSingleShot,
    surf3: &RotatedSurfaceCode,
    surf5: &RotatedSurfaceCode,
    surf7: &RotatedSurfaceCode,
) -> ThresholdCurveReport {
    let t0 = Instant::now();
    let p_grid = if is_smoke {
        build_log_spaced_grid(0.002, 0.12, 12)
    } else {
        build_log_spaced_grid(0.001, 0.12, 16)
    };

    let trials_z3 = if is_smoke { 200 } else { 1200 };
    let trials_z5 = if is_smoke { 160 } else { 1000 };
    let trials_surf = if is_smoke { 4000 } else { 10000 };
    let bp_iters = if is_smoke { 18 } else { 24 };
    let lambda1 = if is_smoke { 10 } else { 16 };
    let lambda2 = if is_smoke { 4 } else { 6 };

    run_threshold_curve_core(
        if is_smoke { "smoke" } else { "full" },
        &p_grid,
        trials_z3,
        trials_z5,
        trials_surf,
        bp_iters,
        lambda1,
        lambda2,
        davis_z3,
        davis_z5,
        surf3,
        surf5,
        surf7,
        t0,
    )
}

#[allow(clippy::too_many_arguments)]
fn run_threshold_curve_core(
    mode: &str,
    p_grid: &[f64],
    trials_z3: usize,
    trials_z5: usize,
    trials_surf: usize,
    bp_iters: usize,
    lambda1: usize,
    lambda2: usize,
    davis_z3: &Code4DSingleShot,
    davis_z5: &Code4DSingleShot,
    surf3: &RotatedSurfaceCode,
    surf5: &RotatedSurfaceCode,
    surf7: &RotatedSurfaceCode,
    t0: Instant,
) -> ThresholdCurveReport {
    assert_eq!(davis_z3.css_defects, 0);
    assert_eq!(davis_z5.css_defects, 0);

    let sweep_4d = |code: &Code4DSingleShot, label: &str, trials: usize, seed_base: u64| -> CodeCurveSummary {
        let mut points = Vec::with_capacity(p_grid.len());
        for (i, &p) in p_grid.iter().enumerate() {
            points.push(eval_4d_code_capacity_point(
                code,
                p,
                trials,
                bp_iters,
                lambda1,
                lambda2,
                seed_base + (i as u64) * 10_007,
            ));
        }
        let n_total = code.n + code.hx.n_checks + code.hz.n_checks;
        let slope = fit_below_threshold_slope(&points, code.distance_known);
        CodeCurveSummary {
            id: code.id.clone(),
            label: label.to_string(),
            family: code.family.clone(),
            qudit_dim: 3,
            n_data: code.n,
            n_total_with_ancillas: n_total,
            k: code.k,
            distance: code.distance_known,
            encoding_rate: (code.k as f64) / (code.n as f64),
            data_qudits_per_logical: (code.n as f64) / (code.k as f64),
            total_qudits_per_logical: (n_total as f64) / (code.k as f64),
            css_defects: code.css_defects,
            decoder: format!("GF(3) Serial BP ({bp_iters} iters) + OSD-2 (L1={lambda1}, L2={lambda2})"),
            below_threshold_slope: slope,
            points,
        }
    };

    let curve_z3 = sweep_4d(
        davis_z3,
        &format!("120-Cell Z_3 [[{}, {}, {}]]_3", davis_z3.n, davis_z3.k, davis_z3.distance_known),
        trials_z3,
        0x7C03_0001,
    );
    let curve_z5 = sweep_4d(
        davis_z5,
        &format!("120-Cell Z_5 [[{}, {}, {}]]_3", davis_z5.n, davis_z5.k, davis_z5.distance_known),
        trials_z5,
        0x7C05_0001,
    );

    let sweep_surf = |code: &RotatedSurfaceCode, seed_base: u64| -> CodeCurveSummary {
        let mwpm = Surface2DCodeCapacityMwpm::build(code);
        let mut points = Vec::with_capacity(p_grid.len());
        for (i, &p) in p_grid.iter().enumerate() {
            points.push(eval_surface_2d_code_capacity_point(
                code,
                &mwpm,
                p,
                trials_surf,
                seed_base + (i as u64) * 10_009,
            ));
        }
        let slope = fit_below_threshold_slope(&points, code.d);
        CodeCurveSummary {
            id: format!("surface_2d_d{}", code.d),
            label: format!("2D Surface d={} [[{}, 1, {}]]_2", code.d, code.n_data, code.d),
            family: "2D Rotated Surface Code".to_string(),
            qudit_dim: 2,
            n_data: code.n_data,
            n_total_with_ancillas: code.n_phys,
            k: 1,
            distance: code.d,
            encoding_rate: 1.0 / (code.n_data as f64),
            data_qudits_per_logical: code.n_data as f64,
            total_qudits_per_logical: code.n_phys as f64,
            css_defects: 0,
            decoder: "Exact 2D Edmonds Blossom MWPM".to_string(),
            below_threshold_slope: slope,
            points,
        }
    };

    let curve_s3 = sweep_surf(surf3, 0x5F03_0001);
    let curve_s5 = sweep_surf(surf5, 0x5F05_0001);
    let curve_s7 = sweep_surf(surf7, 0x5F07_0001);

    let z3_per_log: Vec<f64> = curve_z3.points.iter().map(|pt| pt.rate_per_logical).collect();
    let z5_per_log: Vec<f64> = curve_z5.points.iter().map(|pt| pt.rate_per_logical).collect();
    let z3_blk: Vec<f64> = curve_z3.points.iter().map(|pt| pt.rate_block).collect();
    let z5_blk: Vec<f64> = curve_z5.points.iter().map(|pt| pt.rate_block).collect();
    let s3_log: Vec<f64> = curve_s3.points.iter().map(|pt| pt.rate_per_logical).collect();
    let s5_log: Vec<f64> = curve_s5.points.iter().map(|pt| pt.rate_per_logical).collect();
    let s7_log: Vec<f64> = curve_s7.points.iter().map(|pt| pt.rate_per_logical).collect();

    let mut crossings = BTreeMap::new();
    crossings.insert(
        "hyperbolic_120cell_z3_vs_z5_per_logical".to_string(),
        estimate_crossing(
            "120-Cell Z_3 vs Z_5",
            "rate_per_logical",
            p_grid,
            &z3_per_log,
            &z5_per_log,
        ),
    );
    crossings.insert(
        "hyperbolic_120cell_z3_vs_z5_block".to_string(),
        estimate_crossing(
            "120-Cell Z_3 vs Z_5",
            "rate_block",
            p_grid,
            &z3_blk,
            &z5_blk,
        ),
    );
    crossings.insert(
        "surface_2d_d3_vs_d5".to_string(),
        estimate_crossing(
            "2D Surface d=3 vs d=5",
            "rate_per_logical",
            p_grid,
            &s3_log,
            &s5_log,
        ),
    );
    crossings.insert(
        "surface_2d_d5_vs_d7".to_string(),
        estimate_crossing(
            "2D Surface d=5 vs d=7",
            "rate_per_logical",
            p_grid,
            &s5_log,
            &s7_log,
        ),
    );

    let mut break_even_table = Vec::new();
    for hyp in [&curve_z3, &curve_z5] {
        for surf in [&curve_s3, &curve_s5, &curve_s7] {
            break_even_table.push(build_break_even_entry(hyp, surf));
        }
    }

    let honesty_flags = ThresholdHonestyFlags {
        noise_model: "code_capacity_independent_z_error".to_string(),
        is_code_capacity: true,
        is_phenomenological: false,
        is_circuit_level: false,
        all_rates_from_live_monte_carlo_decoding: true,
        analytic_approximation_used: false,
        css_orthogonality_verified: true,
        finite_size_family_only: true,
        equal_physical_error_rate_axis_assumed: true,
        circuit_level_threshold_lower_than_code_capacity: true,
        notes: vec![
            "Threshold curve sweep uses code-capacity independent single-sector Z-error noise (noiseless syndrome extraction) for direct apples-to-apples decoder comparison across p in [0.002, 0.12] (smoke) or [0.001, 0.12] (full).".to_string(),
            "Circuit-level SD6 fault-tolerant thresholds are substantially lower than code-capacity thresholds (especially for weight-12 120-cell schedules); see the companion circuit-level single-shot sweep in the parent benchmark payload.".to_string(),
            "Qutrit 4D hyperbolic codes and qubit 2D surface codes are plotted at equal per-qudit error probability p; hardware-native qutrit vs qubit physical error rates are not assumed equal.".to_string(),
            "Finite-size crossings between m=3 and m=5 cyclic 120-cell covers measure finite-size decoder crossings, not an analytic infinite-volume threshold proof.".to_string(),
        ],
    };

    ThresholdCurveReport {
        suite: "hyperbolic-120cell-qldpc-threshold-curve".to_string(),
        mode: mode.to_string(),
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
        p_grid: p_grid.to_vec(),
        hyperbolic_codes: vec![curve_z3, curve_z5],
        surface_codes: vec![curve_s3, curve_s5, curve_s7],
        crossings,
        break_even_table,
        honesty_flags,
    }
}

/// Standalone entrypoint building the 120-cell `Z_3`/`Z_5` codes and `d = 3, 5, 7`
/// rotated surface codes and running the full code-capacity threshold curve sweep.
pub fn run_threshold_curve_sweep(is_smoke: bool) -> ThresholdCurveReport {
    let p120 = build_polytope_120();
    let davis_base = build_davis_base(&p120);
    let davis_z3 = build_davis_cyclic_qutrit(&p120, &davis_base, 3, 4, 0xD003);
    let davis_z5 = build_davis_cyclic_qutrit(&p120, &davis_base, 5, 6, 0xD005);
    let surf3 = RotatedSurfaceCode::build(3);
    let surf5 = RotatedSurfaceCode::build(5);
    let surf7 = RotatedSurfaceCode::build(7);
    run_threshold_curve_with_codes(is_smoke, &davis_z3, &davis_z5, &surf3, &surf5, &surf7)
}

/// Deterministic JSON serialization helper for `ThresholdCurveReport`.
pub fn threshold_curve_to_json(report: &ThresholdCurveReport) -> String {
    to_pretty_json_deterministic(report).expect("ThresholdCurveReport JSON serialization failed")
}

// =================================================================================================
// 6. DETERMINISTIC FLAT TAILWIND LOG-LOG SVG PLOT (ZERO GRADIENTS, ZERO PROSE CLUTTER)
// =================================================================================================

/// Render a publication-grade flat Tailwind log-log threshold curve SVG (`threshold-curve.svg`).
/// Uses solid flat colors only (zero gradients, zero filters, zero blur).
pub fn render_threshold_curve_svg(report: &ThresholdCurveReport) -> String {
    let width = 1040.0_f64;
    let height = 640.0_f64;
    let margin_left = 96.0_f64;
    let margin_right = 44.0_f64;
    let margin_top = 74.0_f64;
    let margin_bottom = 96.0_f64;
    let plot_w = width - margin_left - margin_right;
    let plot_h = height - margin_top - margin_bottom;

    let p_min_data = report
        .p_grid
        .iter()
        .copied()
        .fold(f64::INFINITY, f64::min)
        .min(0.002);
    let p_max_data = report
        .p_grid
        .iter()
        .copied()
        .fold(0.0_f64, f64::max)
        .max(0.08);

    let x_min = (p_min_data * 0.85).max(0.0008);
    let x_max = (p_max_data * 1.15).min(0.16);
    let y_min = 1e-5_f64;
    let y_max = 1.0_f64;

    let lx_min = x_min.log10();
    let lx_max = x_max.log10();
    let ly_min = y_min.log10();
    let ly_max = y_max.log10();

    let map_x = |p: f64| -> f64 {
        let lp = p.clamp(x_min, x_max).log10();
        margin_left + ((lp - lx_min) / (lx_max - lx_min)) * plot_w
    };
    let map_y = |r: f64| -> f64 {
        let lr = r.clamp(y_min, y_max).log10();
        margin_top + (1.0 - (lr - ly_min) / (ly_max - ly_min)) * plot_h
    };

    let mut svg = String::with_capacity(24 * 1024);
    let _ = writeln!(
        svg,
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {:.0} {:.0}\" width=\"{:.0}\" height=\"{:.0}\" role=\"img\" aria-label=\"4D Hyperbolic 120-Cell Qutrit qLDPC vs 2D Rotated Surface Code Threshold Curves\">",
        width, height, width, height
    );

    // Pure flat solid background (Tailwind white + zinc-50 plot area)
    let _ = writeln!(
        svg,
        "  <rect x=\"0\" y=\"0\" width=\"{:.0}\" height=\"{:.0}\" fill=\"#ffffff\"/>",
        width, height
    );
    let _ = writeln!(
        svg,
        "  <rect x=\"{:.2}\" y=\"{:.2}\" width=\"{:.2}\" height=\"{:.2}\" fill=\"#fafafa\" stroke=\"#d4d4d8\" stroke-width=\"1.2\"/>",
        margin_left, margin_top, plot_w, plot_h
    );

    // Compact title & subtitle (zero prose paragraphs)
    let _ = writeln!(
        svg,
        "  <text x=\"{:.2}\" y=\"32\" font-family=\"ui-sans-serif, system-ui, -apple-system, sans-serif\" font-size=\"18\" font-weight=\"600\" fill=\"#18181b\">4D Hyperbolic 120-Cell Qutrit qLDPC vs 2D Surface Code</text>",
        margin_left
    );
    let _ = writeln!(
        svg,
        "  <text x=\"{:.2}\" y=\"53\" font-family=\"ui-sans-serif, system-ui, -apple-system, sans-serif\" font-size=\"12\" fill=\"#52525b\">Code-capacity independent Z-error channel | Per-logical error rate p_L with Wilson 95% CI ({})</text>",
        margin_left, report.mode
    );

    // Horizontal log gridlines (1e-5 .. 1)
    for exp in -5i32..=0i32 {
        let val = 10.0_f64.powi(exp);
        let y = map_y(val);
        let stroke = if exp == 0 { "#a1a1aa" } else { "#e4e4e7" };
        let _ = writeln!(
            svg,
            "  <line x1=\"{:.2}\" y1=\"{:.2}\" x2=\"{:.2}\" y2=\"{:.2}\" stroke=\"{}\" stroke-width=\"1\"/>",
            margin_left,
            y,
            margin_left + plot_w,
            y,
            stroke
        );
        let label = match exp {
            0 => "1".to_string(),
            -1 => "10⁻¹".to_string(),
            -2 => "10⁻²".to_string(),
            -3 => "10⁻³".to_string(),
            -4 => "10⁻⁴".to_string(),
            _ => "10⁻⁵".to_string(),
        };
        let _ = writeln!(
            svg,
            "  <text x=\"{:.2}\" y=\"{:.2}\" text-anchor=\"end\" font-family=\"ui-monospace, SFMono-Regular, monospace\" font-size=\"12\" fill=\"#3f3f46\">{}</text>",
            margin_left - 12.0,
            y + 4.0,
            label
        );
    }

    // Vertical log gridlines
    let x_ticks = [0.001, 0.002, 0.005, 0.01, 0.02, 0.05, 0.10];
    for &xt in &x_ticks {
        if xt < x_min * 0.99 || xt > x_max * 1.01 {
            continue;
        }
        let x = map_x(xt);
        let _ = writeln!(
            svg,
            "  <line x1=\"{:.2}\" y1=\"{:.2}\" x2=\"{:.2}\" y2=\"{:.2}\" stroke=\"#e4e4e7\" stroke-width=\"1\"/>",
            x,
            margin_top,
            x,
            margin_top + plot_h
        );
        let lbl = if xt < 0.01 {
            format!("{:.3}", xt)
        } else {
            format!("{:.2}", xt)
        };
        let _ = writeln!(
            svg,
            "  <text x=\"{:.2}\" y=\"{:.2}\" text-anchor=\"middle\" font-family=\"ui-monospace, SFMono-Regular, monospace\" font-size=\"12\" fill=\"#3f3f46\">{}</text>",
            x,
            margin_top + plot_h + 22.0,
            lbl
        );
    }

    // Break-even diagonal reference line p_L = p (dashed zinc-400)
    let diag_p0 = x_min.max(y_min);
    let diag_p1 = x_max.min(y_max);
    if diag_p1 > diag_p0 {
        let _ = writeln!(
            svg,
            "  <line x1=\"{:.2}\" y1=\"{:.2}\" x2=\"{:.2}\" y2=\"{:.2}\" stroke=\"#a1a1aa\" stroke-width=\"1.4\" stroke-dasharray=\"6 5\"/>",
            map_x(diag_p0),
            map_y(diag_p0),
            map_x(diag_p1),
            map_y(diag_p1)
        );
        let _ = writeln!(
            svg,
            "  <text x=\"{:.2}\" y=\"{:.2}\" font-family=\"ui-monospace, SFMono-Regular, monospace\" font-size=\"11\" fill=\"#71717a\">p_L = p</text>",
            map_x(diag_p0 * 1.15),
            map_y(diag_p0 * 1.15) - 6.0
        );
    }

    // Crossing markers (vertical flat dashed lines if crossing falls inside plot range)
    let crossing_styles = [
        (
            "hyperbolic_120cell_z3_vs_z5_per_logical",
            "#7c3aed",
            "120-cell p_th",
            0.0_f64,
        ),
        ("surface_2d_d5_vs_d7", "#e11d48", "Surface p_th", 18.0_f64),
    ];
    for (key, color, tag, y_off) in crossing_styles {
        if let Some(Some(cross)) = report.crossings.get(key) {
            let pc = cross.p_threshold_log_interp;
            if pc >= x_min && pc <= x_max {
                let x = map_x(pc);
                let _ = writeln!(
                    svg,
                    "  <line x1=\"{:.2}\" y1=\"{:.2}\" x2=\"{:.2}\" y2=\"{:.2}\" stroke=\"{}\" stroke-width=\"1.4\" stroke-dasharray=\"4 4\"/>",
                    x,
                    margin_top,
                    x,
                    margin_top + plot_h,
                    color
                );
                let _ = writeln!(
                    svg,
                    "  <text x=\"{:.2}\" y=\"{:.2}\" text-anchor=\"end\" font-family=\"ui-monospace, SFMono-Regular, monospace\" font-size=\"11\" font-weight=\"600\" fill=\"{}\">{} = {:.3}</text>",
                    x - 6.0,
                    margin_top + 18.0 + y_off,
                    color,
                    tag,
                    pc
                );
            }
        }
    }

    // Series specification: flat Tailwind colors only
    struct SeriesSpec<'a> {
        curve: &'a CodeCurveSummary,
        color: &'static str,
        stroke_width: f64,
        dash: Option<&'static str>,
        marker: &'static str,
    }

    let mut series: Vec<SeriesSpec<'_>> = Vec::new();
    for c in &report.surface_codes {
        let (color, marker, dash) = match c.distance {
            3 => ("#71717a", "triangle", Some("5 3")),
            5 => ("#2563eb", "diamond", None),
            _ => ("#e11d48", "ring", None),
        };
        series.push(SeriesSpec {
            curve: c,
            color,
            stroke_width: 2.2,
            dash,
            marker,
        });
    }
    for c in &report.hyperbolic_codes {
        let (color, marker, dash, sw) = if c.n_data <= 500 {
            ("#059669", "square", Some("7 3"), 2.6)
        } else {
            ("#7c3aed", "circle", None, 3.0)
        };
        series.push(SeriesSpec {
            curve: c,
            color,
            stroke_width: sw,
            dash,
            marker,
        });
    }

    // Draw curves, Wilson 95% CI bars, and markers
    for s in &series {
        // Connect consecutive positive-rate points
        let mut poly_pts = String::new();
        let mut pos_count = 0usize;
        for pt in &s.curve.points {
            if pt.failures > 0 && pt.rate_per_logical > 0.0 {
                let x = map_x(pt.p);
                let y = map_y(pt.rate_per_logical);
                if pos_count > 0 {
                    poly_pts.push(' ');
                }
                let _ = write!(poly_pts, "{:.2},{:.2}", x, y);
                pos_count += 1;
            }
        }
        if pos_count >= 2 {
            let dash_attr = match s.dash {
                Some(d) => format!(" stroke-dasharray=\"{d}\""),
                None => String::new(),
            };
            let _ = writeln!(
                svg,
                "  <polyline fill=\"none\" stroke=\"{}\" stroke-width=\"{:.1}\"{} points=\"{}\"/>",
                s.color, s.stroke_width, dash_attr, poly_pts
            );
        }

        // Wilson 95% CI error bars + markers (0-failure points drawn as upper-bound ticks)
        for pt in &s.curve.points {
            let x = map_x(pt.p);
            let y_hi = map_y(pt.ci95_per_logical[1].max(y_min));
            if pt.failures == 0 {
                let _ = writeln!(
                    svg,
                    "  <line x1=\"{:.2}\" y1=\"{:.2}\" x2=\"{:.2}\" y2=\"{:.2}\" stroke=\"{}\" stroke-width=\"1.4\"/>",
                    x - 4.0,
                    y_hi,
                    x + 4.0,
                    y_hi,
                    s.color
                );
                let y_tip = (y_hi + 10.0).min(margin_top + plot_h - 2.0);
                let _ = writeln!(
                    svg,
                    "  <line x1=\"{:.2}\" y1=\"{:.2}\" x2=\"{:.2}\" y2=\"{:.2}\" stroke=\"{}\" stroke-width=\"1.2\"/>",
                    x, y_hi, x, y_tip, s.color
                );
                continue;
            }
            let y_lo = map_y(pt.ci95_per_logical[0].max(y_min));
            let y = map_y(pt.rate_per_logical);
            let _ = writeln!(
                svg,
                "  <line x1=\"{:.2}\" y1=\"{:.2}\" x2=\"{:.2}\" y2=\"{:.2}\" stroke=\"{}\" stroke-width=\"1.2\"/>",
                x, y_lo, x, y_hi, s.color
            );
            let _ = writeln!(
                svg,
                "  <line x1=\"{:.2}\" y1=\"{:.2}\" x2=\"{:.2}\" y2=\"{:.2}\" stroke=\"{}\" stroke-width=\"1.2\"/>",
                x - 3.0,
                y_hi,
                x + 3.0,
                y_hi,
                s.color
            );
            let _ = writeln!(
                svg,
                "  <line x1=\"{:.2}\" y1=\"{:.2}\" x2=\"{:.2}\" y2=\"{:.2}\" stroke=\"{}\" stroke-width=\"1.2\"/>",
                x - 3.0,
                y_lo,
                x + 3.0,
                y_lo,
                s.color
            );

            match s.marker {
                "circle" => {
                    let _ = writeln!(
                        svg,
                        "  <circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"4.5\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1.2\"/>",
                        x, y, s.color
                    );
                }
                "square" => {
                    let _ = writeln!(
                        svg,
                        "  <rect x=\"{:.2}\" y=\"{:.2}\" width=\"7.6\" height=\"7.6\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1.1\"/>",
                        x - 3.8,
                        y - 3.8,
                        s.color
                    );
                }
                "diamond" => {
                    let _ = writeln!(
                        svg,
                        "  <polygon points=\"{:.2},{:.2} {:.2},{:.2} {:.2},{:.2} {:.2},{:.2}\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1.1\"/>",
                        x,
                        y - 5.0,
                        x + 5.0,
                        y,
                        x,
                        y + 5.0,
                        x - 5.0,
                        y,
                        s.color
                    );
                }
                "triangle" => {
                    let _ = writeln!(
                        svg,
                        "  <polygon points=\"{:.2},{:.2} {:.2},{:.2} {:.2},{:.2}\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1.0\"/>",
                        x,
                        y - 4.8,
                        x + 4.6,
                        y + 3.8,
                        x - 4.6,
                        y + 3.8,
                        s.color
                    );
                }
                _ => {
                    let _ = writeln!(
                        svg,
                        "  <circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"4.2\" fill=\"#ffffff\" stroke=\"{}\" stroke-width=\"2.2\"/>",
                        x, y, s.color
                    );
                }
            }
        }
    }

    // Axis titles
    let _ = writeln!(
        svg,
        "  <text x=\"{:.2}\" y=\"{:.2}\" text-anchor=\"middle\" font-family=\"ui-sans-serif, system-ui, -apple-system, sans-serif\" font-size=\"13\" font-weight=\"600\" fill=\"#18181b\">Physical Z-error probability p</text>",
        margin_left + plot_w * 0.5,
        margin_top + plot_h + 48.0
    );
    let _ = writeln!(
        svg,
        "  <text x=\"26\" y=\"{:.2}\" text-anchor=\"middle\" transform=\"rotate(-90 26 {:.2})\" font-family=\"ui-sans-serif, system-ui, -apple-system, sans-serif\" font-size=\"13\" font-weight=\"600\" fill=\"#18181b\">Per-logical error rate p_L</text>",
        margin_top + plot_h * 0.5,
        margin_top + plot_h * 0.5
    );

    // Compact legend box in top-left empty quadrant of plot (flat card, zero shadow/gradient)
    let leg_w = 336.0_f64;
    let leg_row_h = 22.0_f64;
    let leg_h = 18.0 + (series.len() as f64) * leg_row_h;
    let leg_x = margin_left + 16.0;
    let leg_y = margin_top + 14.0;
    let _ = writeln!(
        svg,
        "  <rect x=\"{:.2}\" y=\"{:.2}\" width=\"{:.2}\" height=\"{:.2}\" rx=\"4\" fill=\"#ffffff\" stroke=\"#d4d4d8\" stroke-width=\"1.2\"/>",
        leg_x, leg_y, leg_w, leg_h
    );
    for (idx, s) in series.iter().enumerate() {
        let ry = leg_y + 18.0 + (idx as f64) * leg_row_h;
        let dash_attr = match s.dash {
            Some(d) => format!(" stroke-dasharray=\"{d}\""),
            None => String::new(),
        };
        let _ = writeln!(
            svg,
            "  <line x1=\"{:.2}\" y1=\"{:.2}\" x2=\"{:.2}\" y2=\"{:.2}\" stroke=\"{}\" stroke-width=\"{:.1}\"{}/>",
            leg_x + 12.0,
            ry - 4.0,
            leg_x + 36.0,
            ry - 4.0,
            s.color,
            s.stroke_width,
            dash_attr
        );
        let _ = writeln!(
            svg,
            "  <text x=\"{:.2}\" y=\"{:.2}\" font-family=\"ui-monospace, SFMono-Regular, monospace\" font-size=\"11\" fill=\"#18181b\">{} (R={:.3})</text>",
            leg_x + 44.0,
            ry,
            s.curve.label,
            s.curve.encoding_rate
        );
    }

    // Bottom footer strip with overhead summary numbers (compact monospace)
    if let Some(be5) = report
        .break_even_table
        .iter()
        .find(|e| e.hyperbolic_code_id == "m_davis_z5" && e.surface_d == 5)
    {
        if let Some(be7) = report
            .break_even_table
            .iter()
            .find(|e| e.hyperbolic_code_id == "m_davis_z5" && e.surface_d == 7)
        {
            let _ = writeln!(
                svg,
                "  <text x=\"{:.2}\" y=\"{:.2}\" font-family=\"ui-monospace, SFMono-Regular, monospace\" font-size=\"11\" fill=\"#52525b\">Overhead for k={} logicals: 120-cell Z_5 uses {} data ({} total) vs Surface d=5 {} data ({:.2}x) | Surface d=7 {} data ({:.2}x)</text>",
                margin_left,
                height - 18.0,
                be5.hyperbolic_k,
                be5.hyperbolic_n_data,
                be5.hyperbolic_n_total,
                be5.surface_data_qubits_for_k,
                be5.data_qudit_overhead_reduction_factor,
                be7.surface_data_qubits_for_k,
                be7.data_qudit_overhead_reduction_factor
            );
        }
    }

    let _ = writeln!(svg, "</svg>");
    svg
}

// =================================================================================================
// 7. UNIT TESTS
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_threshold_curve_css_orthogonality_mod3() {
        let p120 = build_polytope_120();
        let db = build_davis_base(&p120);
        let z3 = build_davis_cyclic_qutrit(&p120, &db, 3, 4, 0xD003);
        let z5 = build_davis_cyclic_qutrit(&p120, &db, 5, 6, 0xD005);

        for code in [&z3, &z5] {
            assert_eq!(code.css_defects, 0, "{}: H_X H_Z^T != 0 mod 3", code.id);
            assert_eq!(code.mx_defects, 0, "{}: M_X H_X != 0 mod 3", code.id);
            assert_eq!(code.mz_defects, 0, "{}: M_Z H_Z != 0 mod 3", code.id);
            assert!(code.k > 0 && code.n > code.k);
        }
        assert_eq!(z3.n, 432);
        assert_eq!(z3.k, 124);
        assert_eq!(z5.n, 720);
        assert_eq!(z5.k, 176);
    }

    #[test]
    fn test_threshold_curve_zero_error_yields_strict_zero_logical_failure() {
        let p120 = build_polytope_120();
        let db = build_davis_base(&p120);
        let z3 = build_davis_cyclic_qutrit(&p120, &db, 3, 4, 0xD003);
        let z5 = build_davis_cyclic_qutrit(&p120, &db, 5, 6, 0xD005);

        let pt_z3 = eval_4d_code_capacity_point(&z3, 0.0, 24, 16, 8, 4, 0x101);
        let pt_z5 = eval_4d_code_capacity_point(&z5, 0.0, 24, 16, 8, 4, 0x102);
        assert_eq!(pt_z3.failures, 0);
        assert_eq!(pt_z3.rate_block, 0.0);
        assert_eq!(pt_z3.rate_per_logical, 0.0);
        assert_eq!(pt_z5.failures, 0);
        assert_eq!(pt_z5.rate_block, 0.0);
        assert_eq!(pt_z5.rate_per_logical, 0.0);

        for d in [3usize, 5, 7] {
            let surf = RotatedSurfaceCode::build(d);
            let mwpm = Surface2DCodeCapacityMwpm::build(&surf);
            let pt_s = eval_surface_2d_code_capacity_point(&surf, &mwpm, 0.0, 64, 0x200 + d as u64);
            assert_eq!(pt_s.failures, 0);
            assert_eq!(pt_s.rate_block, 0.0);
            assert_eq!(pt_s.rate_per_logical, 0.0);
        }
    }

    #[test]
    fn test_surface_2d_code_capacity_mwpm_corrects_all_sub_distance_errors() {
        for d in [3usize, 5, 7] {
            let surf = RotatedSurfaceCode::build(d);
            let mwpm = Surface2DCodeCapacityMwpm::build(&surf);
            // Every single weight-1 error must be corrected with 0 logical errors
            for dq in 0..surf.n_data {
                let mut defects = Vec::new();
                for (zi, chk) in surf.z_checks.iter().enumerate() {
                    if chk.contains(&dq) {
                        defects.push(zi);
                    }
                }
                let actual_obs = if surf.logical_z_data.contains(&dq) { 1u8 } else { 0u8 };
                let (pred_obs, exact) = mwpm.decode(&defects);
                assert!(exact);
                assert_eq!(
                    pred_obs, actual_obs,
                    "d={d} single-qubit error at dq={dq} was misdecoded"
                );
            }
        }

        // For d = 5, every weight-2 error (since floor((5-1)/2) = 2) must be corrected exactly
        let surf5 = RotatedSurfaceCode::build(5);
        let mwpm5 = Surface2DCodeCapacityMwpm::build(&surf5);
        for q1 in 0..surf5.n_data {
            for q2 in (q1 + 1)..surf5.n_data {
                let mut defects = Vec::new();
                for (zi, chk) in surf5.z_checks.iter().enumerate() {
                    let p1 = chk.contains(&q1) as u8;
                    let p2 = chk.contains(&q2) as u8;
                    if (p1 ^ p2) != 0 {
                        defects.push(zi);
                    }
                }
                let actual_obs = (surf5.logical_z_data.contains(&q1) as u8)
                    ^ (surf5.logical_z_data.contains(&q2) as u8);
                let (pred_obs, exact) = mwpm5.decode(&defects);
                assert!(exact);
                assert_eq!(
                    pred_obs, actual_obs,
                    "d=5 weight-2 error ({q1}, {q2}) was misdecoded"
                );
            }
        }

        // For d = 7, every weight-3 error (floor((7-1)/2) = 3) must be corrected exactly
        let surf7 = RotatedSurfaceCode::build(7);
        let mwpm7 = Surface2DCodeCapacityMwpm::build(&surf7);
        let mut w3_fails = 0usize;
        for q1 in 0..surf7.n_data {
            for q2 in (q1 + 1)..surf7.n_data {
                for q3 in (q2 + 1)..surf7.n_data {
                    let mut defects = Vec::new();
                    for (zi, chk) in surf7.z_checks.iter().enumerate() {
                        let p1 = chk.contains(&q1) as u8;
                        let p2 = chk.contains(&q2) as u8;
                        let p3 = chk.contains(&q3) as u8;
                        if (p1 ^ p2 ^ p3) != 0 {
                            defects.push(zi);
                        }
                    }
                    let actual_obs = (surf7.logical_z_data.contains(&q1) as u8)
                        ^ (surf7.logical_z_data.contains(&q2) as u8)
                        ^ (surf7.logical_z_data.contains(&q3) as u8);
                    let (pred_obs, exact) = mwpm7.decode(&defects);
                    assert!(exact);
                    if pred_obs != actual_obs {
                        if w3_fails < 5 {
                            eprintln!(
                                "d=7 w3 FAIL ({q1},{q2},{q3}) defects={:?} actual={actual_obs} pred={pred_obs}",
                                defects
                            );
                        }
                        w3_fails += 1;
                    }
                }
            }
        }
        assert_eq!(w3_fails, 0, "d=7 had {w3_fails} weight-3 misdecodings");
    }

    #[test]
    fn test_threshold_curve_monotonicity_low_vs_high_noise() {
        let p120 = build_polytope_120();
        let db = build_davis_base(&p120);
        let z3 = build_davis_cyclic_qutrit(&p120, &db, 3, 4, 0xD003);
        let z5 = build_davis_cyclic_qutrit(&p120, &db, 5, 6, 0xD005);

        for code in [&z3, &z5] {
            let lo = eval_4d_code_capacity_point(code, 0.002, 64, 16, 8, 4, 0x555);
            let hi = eval_4d_code_capacity_point(code, 0.08, 64, 16, 8, 4, 0x556);
            assert!(
                hi.rate_per_logical > lo.rate_per_logical,
                "{}: high-noise rate ({}) must exceed low-noise rate ({})",
                code.id,
                hi.rate_per_logical,
                lo.rate_per_logical
            );
        }

        for d in [3usize, 5, 7] {
            let surf = RotatedSurfaceCode::build(d);
            let mwpm = Surface2DCodeCapacityMwpm::build(&surf);
            let lo = eval_surface_2d_code_capacity_point(&surf, &mwpm, 0.002, 400, 0x660 + d as u64);
            let hi = eval_surface_2d_code_capacity_point(&surf, &mwpm, 0.08, 400, 0x670 + d as u64);
            assert!(
                hi.rate_per_logical > lo.rate_per_logical,
                "Surface d={d}: high-noise rate ({}) must exceed low-noise rate ({})",
                hi.rate_per_logical,
                lo.rate_per_logical
            );
        }
    }

    #[test]
    fn test_threshold_curve_deterministic_repeatability_json_and_svg() {
        let p120 = build_polytope_120();
        let db = build_davis_base(&p120);
        let z3 = build_davis_cyclic_qutrit(&p120, &db, 3, 4, 0xD003);
        let z5 = build_davis_cyclic_qutrit(&p120, &db, 5, 6, 0xD005);
        let surf3 = RotatedSurfaceCode::build(3);
        let surf5 = RotatedSurfaceCode::build(5);
        let surf7 = RotatedSurfaceCode::build(7);
        let p_grid = build_log_spaced_grid(0.002, 0.08, 5);

        let mut r1 = run_threshold_curve_core(
            "repeatability",
            &p_grid,
            24,
            24,
            120,
            12,
            8,
            3,
            &z3,
            &z5,
            &surf3,
            &surf5,
            &surf7,
            Instant::now(),
        );
        let mut r2 = run_threshold_curve_core(
            "repeatability",
            &p_grid,
            24,
            24,
            120,
            12,
            8,
            3,
            &z3,
            &z5,
            &surf3,
            &surf5,
            &surf7,
            Instant::now(),
        );
        // Zero wall_ms before byte-for-byte comparison
        r1.wall_ms = 0.0;
        r2.wall_ms = 0.0;

        let j1 = threshold_curve_to_json(&r1);
        let j2 = threshold_curve_to_json(&r2);
        assert_eq!(j1, j2, "Deterministic ChaCha20Rng JSON output must be byte-identical");

        let s1 = render_threshold_curve_svg(&r1);
        let s2 = render_threshold_curve_svg(&r2);
        assert_eq!(s1, s2, "Rendered flat SVG must be byte-identical across runs");
    }

    #[test]
    fn test_threshold_curve_smoke_svg_flat_and_fast() {
        let report = run_threshold_curve_sweep(true);
        assert!(
            report.wall_ms < 8000.0,
            "Smoke threshold curve took {:.1} ms (limit 8000 ms)",
            report.wall_ms
        );
        assert_eq!(report.p_grid.len(), 12);
        assert!((report.p_grid[0] - 0.002).abs() < 1e-6);
        assert!((report.p_grid[11] - 0.12).abs() < 1e-6);
        assert!(report.honesty_flags.is_code_capacity);
        assert!(!report.honesty_flags.is_circuit_level);
        assert!(report.honesty_flags.all_rates_from_live_monte_carlo_decoding);
        assert!(!report.honesty_flags.analytic_approximation_used);

        let json = threshold_curve_to_json(&report);
        assert!(json.contains("\"code_capacity_independent_z_error\""));

        let svg = render_threshold_curve_svg(&report);
        assert!(svg.starts_with("<svg "));
        assert!(svg.trim_end().ends_with("</svg>"));
        assert!(svg.contains("<polyline "));
        assert!(
            !svg.contains("Gradient") && !svg.contains("gradient") && !svg.contains("feGaussianBlur"),
            "Flat SVG must contain zero gradients or blur filters"
        );
    }
}
