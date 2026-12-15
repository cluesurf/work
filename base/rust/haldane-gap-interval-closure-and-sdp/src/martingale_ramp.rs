//! Exact Bell-basis AKLT overlap bounds (`m = 2 -> 1/7`, `m = 3 -> 1/20`, `m = 4 -> 1/61`)
//! and asymmetric-ramp weighted Nachtergaele Martingale uniform open-chain gap certificates.

use std::collections::BTreeMap;

use nalgebra::DMatrix;
use serde::Serialize;

use crate::fusion::{eigh_matrix, operator_norm, FusionBasis};

/// Exact analytical Bell-basis squared eigenvalues `(lam_j2, lam_j0, lam_j1_max)` of
/// `P_A P_B P_A - P_{AB}` for arbitrary boundary decay factors `(q_l, q_m, q_r)`.
pub fn exact_aklt_overlap_analytic_sq(q_l: f64, q_m: f64, q_r: f64) -> (f64, f64, f64) {
    let a_l = 1.0 + 3.0 * q_l;
    let b_l = 1.0 - q_l;
    let a_m = 1.0 + 3.0 * q_m;
    let b_m = 1.0 - q_m;
    let a_r = 1.0 + 3.0 * q_r;
    let b_r = 1.0 - q_r;
    let a_lm = 1.0 + 3.0 * q_l * q_m;
    let b_lm = 1.0 - q_l * q_m;
    let a_mr = 1.0 + 3.0 * q_m * q_r;
    let b_mr = 1.0 - q_m * q_r;

    let lam_j2 = q_m * q_m * b_l * b_r / (b_lm * b_mr);
    let lam_j0 = q_m * q_m * a_l * b_l * a_r * b_r / (a_lm * b_lm * a_mr * b_mr);
    let tr_m1 = (1.0 / 16.0)
        * ((a_l * a_m * a_m * b_r + 2.0 * b_l * b_m * b_m * b_r) / (a_lm * b_mr)
            + (b_l * b_m * b_m * b_r) / (a_lm * a_mr)
            + (a_l * b_m * b_m * a_r
                + 2.0 * b_l * b_m * b_m * a_r
                + 2.0 * a_l * b_m * b_m * b_r
                + 2.0 * b_l * (a_m * a_m + b_m * b_m) * b_r)
                / (b_lm * b_mr)
            + (b_l * a_m * a_m * a_r + 2.0 * b_l * b_m * b_m * b_r) / (b_lm * a_mr));
    let s1 = tr_m1 - 1.0 - lam_j2;
    let p1 = lam_j0 * lam_j2;
    let disc = (s1 * s1 - 4.0 * p1).max(0.0).sqrt();
    let lam_j1_max = 0.5 * (s1 + disc);
    (lam_j2, lam_j0, lam_j1_max)
}

/// Exact uniform overlap supremum `sup_{l,r >= 1} eps_AKLT(l, m, r)` for `m in {2, 3, 4}`.
pub fn exact_aklt_overlap_sup(m: usize) -> f64 {
    let q_m = (-1.0f64 / 3.0).powi(m as i32);
    let qs = [-1.0 / 3.0, 1.0 / 9.0, -1.0 / 27.0, 1.0 / 81.0, 0.0];
    let mut best = 0.0f64;
    for &ql in &qs {
        for &qr in &qs {
            let (l2, l0, l1) = exact_aklt_overlap_analytic_sq(ql, q_m, qr);
            best = best.max(l2.max(l0).max(l1).sqrt());
        }
    }
    best
}

/// Direct `FusionBasis` matrix verification of `||P_A P_B - P_{AB}||_op` on `l + m + r` sites.
pub fn exact_aklt_overlap_numeric(l: usize, m: usize, r: usize) -> f64 {
    let n = l + m + r;
    let fb = FusionBasis::build(n);
    let mut ha = BTreeMap::new();
    let mut hb = BTreeMap::new();
    let mut hab = BTreeMap::new();
    for (&j, plist) in &fb.paths {
        let d = plist.len();
        ha.insert(j, DMatrix::<f64>::zeros(d, d));
        hb.insert(j, DMatrix::<f64>::zeros(d, d));
        hab.insert(j, DMatrix::<f64>::zeros(d, d));
    }
    for b in 0..(n - 1) {
        let op = fb.bond_op(b, 0.0, 0.0, 1.0);
        for (&j, mat) in &op {
            *hab.get_mut(&j).unwrap() += mat;
            if b + 1 < l + m {
                *ha.get_mut(&j).unwrap() += mat;
            }
            if b >= l {
                *hb.get_mut(&j).unwrap() += mat;
            }
        }
    }
    let proj_ker = |h: &DMatrix<f64>| -> DMatrix<f64> {
        let (evs, vecs) = eigh_matrix(h);
        let d = h.nrows();
        let mut p = DMatrix::<f64>::zeros(d, d);
        for k in 0..d {
            if evs[k] < 1e-10 {
                let col = vecs.column(k);
                p += &col * col.transpose();
            }
        }
        p
    };
    let mut best = 0.0f64;
    for &j in fb.paths.keys() {
        let pa = proj_ker(&ha[&j]);
        let pb = proj_ker(&hb[&j]);
        let pab = proj_ker(&hab[&j]);
        let diff = &pa * &pb - &pab;
        best = best.max(operator_norm(&diff));
    }
    best
}

#[derive(Debug, Clone, Serialize)]
pub struct OverlapCrossCheckRow {
    pub overlap_m: usize,
    pub analytic_sup: f64,
    pub exact_rational_formula: String,
    pub exact_rational_value: f64,
    pub numeric_l1_r1: f64,
    pub max_abs_diff: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MartingaleRampRow {
    pub overlap_m: usize,
    pub step_s: usize,
    pub block_len: usize,
    pub overlap_ramp_left: Vec<f64>,
    pub interior_weights: Vec<f64>,
    pub eps_sup: f64,
    pub gamma_blk_interior: f64,
    pub gamma_blk_worst_all_blocks: f64,
    pub short_chain_min_gap: f64,
    pub gamma_open_certified: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MartingaleRampReport {
    pub overlap_cross_checks: Vec<OverlapCrossCheckRow>,
    pub ramp_rows: Vec<MartingaleRampRow>,
    pub best_gamma_open: f64,
    pub best_description: String,
}

/// Certifies exact overlap constants `m = 2, 3, 4` and optimizes asymmetric-ramp weighted
/// Nachtergaele Martingale uniform open-chain AKLT gap bounds (checking interior, left-edge,
/// right-edge, all terminal remainder blocks, and all short chains `L < block_len`).
pub fn certify_asymmetric_ramp_martingale(smoke: bool) -> MartingaleRampReport {
    let mut overlap_cross_checks = Vec::new();
    let rational_specs = [
        (2usize, "1/7", 1.0 / 7.0),
        (3usize, "1/20", 1.0 / 20.0),
        (4usize, "1/61", 1.0 / 61.0),
    ];
    for &(m, label, exact_val) in &rational_specs {
        let sup = exact_aklt_overlap_sup(m);
        let num_11 = exact_aklt_overlap_numeric(1, m, 1);
        let diff = (sup - exact_val).abs().max((num_11 - exact_val).abs());
        assert!(diff < 1e-11, "Overlap cross-check mismatch at m={m}: diff={diff:.3e}");
        overlap_cross_checks.push(OverlapCrossCheckRow {
            overlap_m: m,
            analytic_sup: sup,
            exact_rational_formula: label.to_string(),
            exact_rational_value: exact_val,
            numeric_l1_r1: num_11,
            max_abs_diff: diff,
        });
    }

    let max_len = if smoke { 7 } else { 9 };
    let mut bases: BTreeMap<usize, FusionBasis> = BTreeMap::new();
    let mut bond_p2: BTreeMap<usize, Vec<BTreeMap<usize, DMatrix<f64>>>> = BTreeMap::new();
    for len in 2..=max_len {
        let fb = FusionBasis::build(len);
        let mut ops = Vec::with_capacity(len - 1);
        for b in 0..(len - 1) {
            ops.push(fb.bond_op(b, 0.0, 0.0, 2.0));
        }
        bases.insert(len, fb);
        bond_p2.insert(len, ops);
    }

    let gap_w = |len: usize, weights: &[f64]| -> f64 {
        assert_eq!(weights.len(), len - 1);
        let fb = &bases[&len];
        let ops = &bond_p2[&len];
        let mut min_pos = f64::INFINITY;
        let mut zero_mult = 0usize;
        for (&j, plist) in &fb.paths {
            let d = plist.len();
            let mut h = DMatrix::<f64>::zeros(d, d);
            for (b, &w) in weights.iter().enumerate() {
                if w != 0.0 {
                    h += &ops[b][&j] * w;
                }
            }
            let (evs, _) = eigh_matrix(&h);
            for &ev in &evs {
                if ev > 1e-10 {
                    min_pos = min_pos.min(ev);
                } else {
                    zero_mult += 2 * j + 1;
                }
            }
        }
        assert_eq!(zero_mult, 4, "Weighted open AKLT block must preserve exact 4D kernel");
        min_pos
    };

    let mut ramp_rows = Vec::new();
    let mut best_gamma = 0.0f64;
    let mut best_desc = String::new();

    for &m in &[2usize, 3, 4] {
        if 2 * m > max_len {
            continue;
        }
        let eps = exact_aklt_overlap_sup(m);
        let factor = (1.0 - std::f64::consts::SQRT_2 * eps).powi(2);

        for block_len in (2 * m)..=max_len {
            let step_s = block_len - m;
            let n_ov = m - 1;
            let cands: Vec<Vec<f64>> = match n_ov {
                1 => vec![vec![0.5]],
                2 => vec![
                    vec![0.35, 0.65],
                    vec![0.40, 0.60],
                    vec![0.45, 0.55],
                    vec![0.50, 0.50],
                ],
                3 => vec![
                    vec![0.25, 0.50, 0.75],
                    vec![1.0 / 3.0, 0.50, 2.0 / 3.0],
                    vec![0.40, 0.50, 0.60],
                    vec![0.50, 0.50, 0.50],
                ],
                _ => vec![],
            };

            let mut short_min = f64::INFINITY;
            for l_short in 2..block_len {
                let w_full = vec![1.0; l_short - 1];
                short_min = short_min.min(gap_w(l_short, &w_full));
            }

            let mut best_row: Option<MartingaleRampRow> = None;
            for ov in cands {
                let nb = block_len - 1;
                let mut w_int = vec![1.0; nb];
                for k in 0..n_ov {
                    w_int[k] = ov[k];
                    w_int[nb - n_ov + k] = 1.0 - ov[k];
                }
                let g_int = gap_w(block_len, &w_int);

                let mut w_l = vec![1.0; nb];
                let mut w_r = vec![1.0; nb];
                for k in 0..n_ov {
                    w_l[nb - n_ov + k] = 1.0 - ov[k];
                    w_r[k] = ov[k];
                }
                let mut g_worst = g_int.min(gap_w(block_len, &w_l)).min(gap_w(block_len, &w_r));

                // All terminal remainder lengths rem in (m + 1) .. block_len
                for rem in (m + 1)..block_len {
                    let mut w_rem = vec![1.0; rem - 1];
                    for k in 0..n_ov {
                        w_rem[k] = ov[k];
                    }
                    g_worst = g_worst.min(gap_w(rem, &w_rem));
                }

                let gamma_open = (factor * g_worst).min(short_min);
                let row = MartingaleRampRow {
                    overlap_m: m,
                    step_s,
                    block_len,
                    overlap_ramp_left: ov,
                    interior_weights: w_int,
                    eps_sup: eps,
                    gamma_blk_interior: g_int,
                    gamma_blk_worst_all_blocks: g_worst,
                    short_chain_min_gap: short_min,
                    gamma_open_certified: gamma_open,
                };
                if best_row
                    .as_ref()
                    .map_or(true, |b| row.gamma_open_certified > b.gamma_open_certified)
                {
                    best_row = Some(row);
                }
            }

            if let Some(r) = best_row {
                if r.gamma_open_certified > best_gamma {
                    best_gamma = r.gamma_open_certified;
                    best_desc = format!(
                        "m={}, s={}, L={}, eps={:.8}, ramp={:?}",
                        r.overlap_m, r.step_s, r.block_len, r.eps_sup, r.overlap_ramp_left
                    );
                }
                ramp_rows.push(r);
            }
        }
    }

    MartingaleRampReport {
        overlap_cross_checks,
        ramp_rows,
        best_gamma_open: best_gamma,
        best_description: best_desc,
    }
}
