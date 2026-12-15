#![forbid(unsafe_code)]
#![deny(warnings)]

//! Prefix-Suffix Weighted Open-Chain Gosset-Mozgunov-Knabe spectral-gap certificates
//! with full-spectrum Cholesky positive-definiteness lower-bound checks, plus universal
//! AKLT overlap formulas and refined one-sided martingale cross-checks.

use std::collections::BTreeMap;

use nalgebra::{Cholesky, DMatrix};
use serde::Serialize;

use crate::fusion::{
    dot, eigh_matrix, ground_state_verified, operator_norm, BondRecoupleCache, FusionBasis,
    SparseFusion, SparseSectorOp,
};

#[derive(Debug, Clone, Serialize)]
pub struct WeightedOpenKnabeRow {
    pub label: String,
    pub window_bonds: usize,
    pub window_sites: usize,
    pub weights: Vec<i64>,
    pub a0: i64,
    pub a1: i64,
    pub max_ad_ge2: i64,
    pub prefix_and_bulk_gaps: Vec<f64>,
    pub min_bond_sum: f64,
    pub gamma_open_certified: f64,
    pub rational_floor_num: i64,
    pub rational_floor_den: i64,
    pub cholesky_full_spectrum_verified: bool,
    pub gain_vs_prior_martingale_pct: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct UniversalAkltOverlapRow {
    pub overlap_sites: usize,
    pub exact_formula_num: i64,
    pub exact_formula_den: i64,
    pub exact_formula_val: f64,
    pub analytic_sup_val: f64,
    pub max_abs_diff: f64,
    pub direct_numeric_1_m_1: Option<f64>,
    pub nachtergaele_factor: f64,
    pub refined_onesided_factor: f64,
    pub factor_gain_pct: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MartingaleStressRow {
    pub chain_sites: usize,
    pub overlap_sites: usize,
    pub stride: usize,
    pub eps_aklt: f64,
    pub actual_min_eig_sum_q: f64,
    pub refined_onesided_lb: f64,
    pub nachtergaele_lb: f64,
    pub passed: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct OpenKnabeReport {
    pub prior_martingale_gamma_open: f64,
    pub unweighted_short_chain_gaps: BTreeMap<usize, f64>,
    pub weighted_knabe_certificates: Vec<WeightedOpenKnabeRow>,
    pub headline_gamma_open: f64,
    pub headline_rational_floor: f64,
    pub universal_aklt_overlaps: Vec<UniversalAkltOverlapRow>,
    pub refined_martingale_stress_checks: Vec<MartingaleStressRow>,
}

const PRIOR_MARTINGALE_GAMMA: f64 = 0.422736;

/// Exact refined one-sided martingale factor `(1 - eps - eps^2)^2 / (1 - eps^2)`.
pub fn refined_onesided_martingale_factor(eps: f64) -> f64 {
    let num = 1.0 - eps - eps * eps;
    assert!(num > 0.0 && (0.0..1.0).contains(&eps));
    (num * num) / (1.0 - eps * eps)
}

/// Classical Nachtergaele martingale factor `(1 - sqrt(2) * eps)^2`.
pub fn nachtergaele_factor(eps: f64) -> f64 {
    let num = 1.0 - std::f64::consts::SQRT_2 * eps;
    num * num
}

/// Exact analytical Bell-basis squared eigenvalues `(lam_j2, lam_j0, lam_j1_max)` of
/// `P_A P_B P_A - P_{AB}` for boundary decay factors `(q_l, q_m, q_r)`.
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

/// Direct matrix norm `||P_A P_B - P_{AB}||_op` on `l + m + r` sites.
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
        for (k, &ev) in evs.iter().enumerate().take(d) {
            if ev < 1e-10 {
                let col = vecs.column(k);
                p += col * col.transpose();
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

fn build_weighted_sector(
    sf: &SparseFusion,
    j: usize,
    weights: &[i64],
    cache_h0: &BondRecoupleCache,
) -> SparseSectorOp {
    let d = sf.paths[&j].len();
    let mut acc: Vec<BTreeMap<usize, f64>> = vec![BTreeMap::new(); d];
    for (b, &w_i) in weights.iter().enumerate() {
        let w = w_i as f64;
        if w == 0.0 {
            continue;
        }
        let op = sf.bond_op_sparse(j, b, 0.0, 0.0, 2.0, cache_h0);
        for (acc_r, op_r) in acc.iter_mut().zip(op.rows.iter()) {
            for &(c, v) in op_r {
                *acc_r.entry(c).or_insert(0.0) += w * v;
            }
        }
    }
    let rows = acc
        .into_iter()
        .map(|m| m.into_iter().filter(|&(_, v)| v.abs() > 1e-15).collect())
        .collect();
    SparseSectorOp { n: d, rows }
}

/// Computes the lowest nonzero eigenvalue of a PSD sparse AKLT sector operator and
/// certifies via full-spectrum Cholesky PD factorization (no Lanczos blind spots)
/// that NO eigenvalue exists strictly below the returned certified lower bound.
fn lowest_pos_eig_cholesky_certified(op: &SparseSectorOp, has_ker: bool, do_cholesky: bool) -> (f64, bool) {
    let n = op.n;
    if n == 0 {
        return (f64::INFINITY, true);
    }
    if n <= 550 {
        let dense = op.to_dense();
        let (evs, _) = eigh_matrix(&dense);
        for &ev in &evs {
            if ev > 1e-10 {
                return (ev, true);
            }
        }
        return (f64::INFINITY, true);
    }

    // Reorthogonalized Lanczos estimate of the first nonzero eigenvalue
    let mut best_val = f64::INFINITY;
    let mut best_res = f64::INFINITY;
    for &(seed, steps) in &[(0.0f64, 160usize), (1.37, 220), (2.71, 240)] {
        let m = steps.min(n);
        let mut qs: Vec<Vec<f64>> = Vec::with_capacity(m);
        let phi_step = 0.5 * (1.0 + 5.0f64.sqrt());
        let mut v0: Vec<f64> = (0..n)
            .map(|i| {
                let x = (i as f64) + seed;
                (x * phi_step).sin() + 0.41 * ((x * 11.0 + 5.0).cos())
            })
            .collect();
        let n0 = dot(&v0, &v0).sqrt();
        for x in &mut v0 {
            *x /= n0;
        }
        qs.push(v0);
        let mut alphas = Vec::with_capacity(m);
        let mut betas = Vec::with_capacity(m);
        for j in 0..m {
            let mut w = op.matvec(&qs[j]);
            if j > 0 {
                let bp = betas[j - 1];
                for i in 0..n {
                    w[i] -= bp * qs[j - 1][i];
                }
            }
            let a = dot(&w, &qs[j]);
            alphas.push(a);
            for i in 0..n {
                w[i] -= a * qs[j][i];
            }
            for _ in 0..2 {
                for q in &qs {
                    let d = dot(&w, q);
                    for i in 0..n {
                        w[i] -= d * q[i];
                    }
                }
            }
            let b = dot(&w, &w).sqrt();
            if j + 1 < m {
                if b < 1e-13 {
                    break;
                }
                betas.push(b);
                for x in &mut w {
                    *x /= b;
                }
                qs.push(w);
            }
        }
        let k = alphas.len();
        let mut tm = DMatrix::<f64>::zeros(k, k);
        for i in 0..k {
            tm[(i, i)] = alphas[i];
            if i + 1 < k {
                tm[(i, i + 1)] = betas[i];
                tm[(i + 1, i)] = betas[i];
            }
        }
        let (evs, vecs) = eigh_matrix(&tm);
        let idx = if has_ker { 1 } else { 0 };
        let val = evs[idx];
        let mut psi = vec![0.0f64; n];
        for r in 0..k {
            let c = vecs[(r, idx)];
            for i in 0..n {
                psi[i] += c * qs[r][i];
            }
        }
        let pn = dot(&psi, &psi).sqrt();
        for x in &mut psi {
            *x /= pn;
        }
        let hv = op.matvec(&psi);
        let res = (0..n)
            .map(|i| (hv[i] - val * psi[i]).powi(2))
            .sum::<f64>()
            .sqrt();
        if res < best_res {
            best_res = res;
            best_val = val;
        }
        if best_res < 1e-8 {
            break;
        }
    }
    assert!(
        best_res < 1e-8,
        "Lanczos residual {best_res:.3e} exceeded 1e-8 (n={n}, has_ker={has_ker})"
    );
    let gap_est = (best_val - best_res - 1e-7).max(0.0);

    if !do_cholesky || n > 2200 {
        return (gap_est, false);
    }

    // Full-spectrum Cholesky PD certification: guarantees ZERO missed eigenvalues in (0, gap_est)
    let mut dense = op.to_dense();
    if has_ker {
        let psi0 = ground_state_verified(op);
        let hpsi0 = op.matvec(&psi0);
        let ker_res = dot(&hpsi0, &hpsi0).sqrt();
        assert!(ker_res < 1e-9, "AKLT kernel residual {ker_res:.3e}");
        let rank1_shift = gap_est + 1.0;
        for r in 0..n {
            let pr = psi0[r] * rank1_shift;
            for c in 0..n {
                dense[(r, c)] += pr * psi0[c];
            }
        }
    }
    for i in 0..n {
        dense[(i, i)] -= gap_est;
    }
    let chol_ok = Cholesky::new(dense).is_some();
    assert!(
        chol_ok,
        "Full-spectrum Cholesky PD check failed at gap_est={gap_est:.8} (n={n}, has_ker={has_ker})"
    );
    (gap_est, true)
}

fn gap_weighted_open(
    sf: &SparseFusion,
    weights: &[i64],
    cache_h0: &BondRecoupleCache,
    do_cholesky: bool,
) -> (f64, bool) {
    let mut best = f64::INFINITY;
    let mut all_chol = true;
    for &j in sf.paths.keys() {
        let sop = build_weighted_sector(sf, j, weights, cache_h0);
        let (g, chol) = lowest_pos_eig_cholesky_certified(&sop, j <= 1, do_cholesky);
        best = best.min(g);
        all_chol = all_chol && chol;
    }
    (best, all_chol)
}

fn eval_integer_knabe(
    label: &str,
    w: &[i64],
    sfs: &BTreeMap<usize, SparseFusion>,
    cache_h0: &BondRecoupleCache,
    unweighted_gaps: &BTreeMap<usize, f64>,
    do_cholesky: bool,
) -> WeightedOpenKnabeRow {
    let m = w.len();
    assert!(m >= 2);
    for r in 0..m {
        assert_eq!(w[r], w[m - 1 - r], "Weights must be symmetric");
        assert!(w[r] > 0, "Weights must be strictly positive");
    }
    let a0: i64 = w.iter().map(|&x| x * x).sum();
    let a1: i64 = (0..(m - 1)).map(|r| w[r] * w[r + 1]).sum();
    let mut max_ad = 0i64;
    for d in 2..m {
        let ad: i64 = (0..(m - d)).map(|r| w[r] * w[r + d]).sum();
        assert!(
            ad <= a1,
            "Autocorrelation condition A_{d}={ad} <= A_1={a1} violated for {label}"
        );
        max_ad = max_ad.max(ad);
    }

    let mut pref_gaps = vec![0.0f64; m + 1];
    let mut all_chol = true;
    pref_gaps[1] = 2.0 * (w[m - 1] as f64);
    for j in 2..m {
        let (gj, cj) = gap_weighted_open(&sfs[&(j + 1)], &w[(m - j)..m], cache_h0, do_cholesky);
        pref_gaps[j] = gj;
        all_chol = all_chol && cj;
    }
    let (bulk_gap, c_bulk) = gap_weighted_open(&sfs[&(m + 1)], w, cache_h0, do_cholesky);
    pref_gaps[m] = bulk_gap;
    all_chol = all_chol && c_bulk;

    let mut min_bond_sum = f64::INFINITY;
    for a in 1..=m {
        let mut s = 0.0f64;
        for (j, &pg_j) in pref_gaps.iter().enumerate().take(m).skip(a) {
            let r = m - 1 - j + a;
            s += pg_j * (w[r] as f64);
        }
        for &wr in w.iter().take(a) {
            s += bulk_gap * (wr as f64);
        }
        min_bond_sum = min_bond_sum.min(s);
    }
    for nb in m..=(2 * m - 2) {
        for a in 1..=nb {
            let mut s = 0.0f64;
            for (r, &wr) in w.iter().enumerate().take(m) {
                let u = (a as i32) - (r as i32);
                let v = u + (m as i32) - 1;
                let g_win = if u <= 0 && v < (nb as i32) {
                    pref_gaps[v as usize]
                } else if u >= 1 && v <= (nb as i32) {
                    bulk_gap
                } else {
                    pref_gaps[(nb as i32 - u + 1) as usize]
                };
                s += g_win * (wr as f64);
            }
            min_bond_sum = min_bond_sum.min(s);
        }
    }

    let gamma_knabe = (min_bond_sum - 2.0 * ((a0 - a1) as f64)) / (a1 as f64);
    let short_min = (2..=m)
        .map(|l| unweighted_gaps[&l])
        .fold(f64::INFINITY, f64::min);
    let gamma_open = gamma_knabe.min(short_min);
    let floor_num = ((gamma_open - 1e-4) * 1000.0).floor() as i64;

    WeightedOpenKnabeRow {
        label: label.to_string(),
        window_bonds: m,
        window_sites: m + 1,
        weights: w.to_vec(),
        a0,
        a1,
        max_ad_ge2: max_ad,
        prefix_and_bulk_gaps: pref_gaps[1..].to_vec(),
        min_bond_sum,
        gamma_open_certified: gamma_open,
        rational_floor_num: floor_num,
        rational_floor_den: 1000,
        cholesky_full_spectrum_verified: all_chol,
        gain_vs_prior_martingale_pct: 100.0 * (gamma_open / PRIOR_MARTINGALE_GAMMA - 1.0),
    }
}

/// Runs the complete Prefix-Suffix Weighted Open-Chain Knabe and Refined Martingale suite.
pub fn verify_weighted_open_knabe_suite(smoke: bool) -> OpenKnabeReport {
    let max_l = if smoke { 10usize } else { 12usize };
    let cache_h0 = SparseFusion::build_cache(max_l + 2, 0.0, 0.0, 2.0);
    let sfs: BTreeMap<usize, SparseFusion> = (2..=max_l)
        .map(|l| (l, SparseFusion::build_pruned(l, l)))
        .collect();

    let mut unweighted_gaps = BTreeMap::new();
    for l in 2..=max_l {
        let w = vec![1i64; l - 1];
        let (g, _) = gap_weighted_open(&sfs[&l], &w, &cache_h0, !smoke);
        unweighted_gaps.insert(l, g);
    }

    let mut candidates: Vec<(&str, Vec<i64>, bool)> = vec![
        ("unweighted_m4", vec![1, 1, 1, 1], true),
        ("quadratic_m7", vec![5, 7, 8, 9, 8, 7, 5], true),
        ("tuned_m9", vec![13, 16, 18, 20, 20, 20, 18, 16, 13], true),
    ];
    if !smoke {
        candidates.push((
            "raised_sine_m10",
            vec![7, 8, 9, 10, 10, 10, 10, 9, 8, 7],
            false,
        ));
        candidates.push((
            "raised_sine_m11",
            vec![8, 9, 9, 10, 10, 10, 10, 10, 9, 9, 8],
            false,
        ));
        candidates.push((
            "headline_tuned_m11",
            vec![15, 17, 19, 20, 20, 21, 20, 20, 19, 17, 15],
            true,
        ));
    }

    let mut weighted_knabe_certificates = Vec::new();
    for (name, w, do_chol) in &candidates {
        weighted_knabe_certificates.push(eval_integer_knabe(
            name,
            w,
            &sfs,
            &cache_h0,
            &unweighted_gaps,
            *do_chol && !smoke,
        ));
    }

    let best_row = weighted_knabe_certificates
        .iter()
        .max_by(|a, b| a.gamma_open_certified.total_cmp(&b.gamma_open_certified))
        .unwrap();
    let headline_gamma_open = best_row.gamma_open_certified;
    let headline_rational_floor =
        (best_row.rational_floor_num as f64) / (best_row.rational_floor_den as f64);

    // Universal AKLT overlap formula eps_AKLT(m) = 4 / (3^{m+1} + (-1)^m) for m = 2..6
    let qs_test = [
        -1.0 / 3.0,
        1.0 / 9.0,
        -1.0 / 27.0,
        1.0 / 81.0,
        -1.0 / 243.0,
        0.0,
    ];
    let mut universal_aklt_overlaps = Vec::new();
    for m in 2usize..=6 {
        let q_m = (-1.0f64 / 3.0).powi(m as i32);
        let sign: i64 = if m % 2 == 0 { 1 } else { -1 };
        let exact_den = 3i64.pow((m + 1) as u32) + sign;
        let formula = 4.0 / (exact_den as f64);
        let mut sup_all = 0.0f64;
        for &ql in &qs_test {
            for &qr in &qs_test {
                let (l2, l0, l1) = exact_aklt_overlap_analytic_sq(ql, q_m, qr);
                sup_all = sup_all.max(l2.max(l0).max(l1).sqrt());
            }
        }
        let diff = (sup_all - formula).abs();
        assert!(
            diff < 1e-13,
            "AKLT overlap formula mismatch at m={m}: diff={diff:.3e}"
        );
        let num_11 = if m <= 4 || (!smoke && m == 5) {
            let val = exact_aklt_overlap_numeric(1, m, 1);
            assert!((val - formula).abs() < 1e-11);
            Some(val)
        } else {
            None
        };
        let fnac = nachtergaele_factor(formula);
        let fref = refined_onesided_martingale_factor(formula);
        universal_aklt_overlaps.push(UniversalAkltOverlapRow {
            overlap_sites: m,
            exact_formula_num: 4,
            exact_formula_den: exact_den,
            exact_formula_val: formula,
            analytic_sup_val: sup_all,
            max_abs_diff: diff,
            direct_numeric_1_m_1: num_11,
            nachtergaele_factor: fnac,
            refined_onesided_factor: fref,
            factor_gain_pct: 100.0 * (fref / fnac - 1.0),
        });
    }

    // Direct AKLT multi-block projection stress checks for the refined one-sided martingale bound
    let stress_configs: &[(usize, usize, usize)] = if smoke {
        &[(6, 2, 2), (8, 2, 3)]
    } else {
        &[(6, 2, 2), (8, 2, 2), (8, 2, 3), (9, 3, 3)]
    };
    let mut refined_martingale_stress_checks = Vec::new();
    for &(n_sites, m, s) in stress_configs {
        let fb = FusionBasis::build(n_sites);
        let mut blocks = Vec::new();
        let mut start = 0usize;
        while start + s + m <= n_sites {
            blocks.push((start, start + s + m));
            start += s;
        }
        if start < n_sites && blocks.last().is_none_or(|b| b.1 < n_sites) {
            blocks.push((start, n_sites));
        }
        let sign = if m % 2 == 0 { 1.0 } else { -1.0 };
        let eps = 4.0 / (3.0f64.powi((m + 1) as i32) + sign);
        let mut min_eig_sum_q = f64::INFINITY;
        for (&j, plist) in &fb.paths {
            let d = plist.len();
            let mut sum_q = DMatrix::<f64>::zeros(d, d);
            for &(a, b) in &blocks {
                let mut hb = DMatrix::<f64>::zeros(d, d);
                for bond in a..(b - 1) {
                    hb += &fb.bond_op(bond, 0.0, 0.0, 2.0)[&j];
                }
                let (evs, vecs) = eigh_matrix(&hb);
                let mut qb = DMatrix::<f64>::zeros(d, d);
                for (k, &ev) in evs.iter().enumerate().take(d) {
                    if ev > 1e-10 {
                        let col = vecs.column(k);
                        qb += col * col.transpose();
                    }
                }
                sum_q += qb;
            }
            let (evs, _) = eigh_matrix(&sum_q);
            for &ev in &evs {
                if ev > 1e-10 {
                    min_eig_sum_q = min_eig_sum_q.min(ev);
                }
            }
        }
        let lb_ref = refined_onesided_martingale_factor(eps);
        let lb_nac = nachtergaele_factor(eps);
        let passed = min_eig_sum_q + 1e-12 >= lb_ref;
        assert!(
            passed,
            "Refined martingale stress check failed at L={n_sites}, m={m}, s={s}"
        );
        refined_martingale_stress_checks.push(MartingaleStressRow {
            chain_sites: n_sites,
            overlap_sites: m,
            stride: s,
            eps_aklt: eps,
            actual_min_eig_sum_q: min_eig_sum_q,
            refined_onesided_lb: lb_ref,
            nachtergaele_lb: lb_nac,
            passed,
        });
    }

    OpenKnabeReport {
        prior_martingale_gamma_open: PRIOR_MARTINGALE_GAMMA,
        unweighted_short_chain_gaps: unweighted_gaps,
        weighted_knabe_certificates,
        headline_gamma_open,
        headline_rational_floor,
        universal_aklt_overlaps,
        refined_martingale_stress_checks,
    }
}
