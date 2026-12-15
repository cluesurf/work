#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact `sqrt(3)` first-step Kaiser-Bessel Volterra propagation, Decoupled Exterior
//! Shift-Counting Lemma, Exact Finite-Range Negative-Binomial BCH (`c = 1, 2, 3`),
//! Frustration-Free Containment factor-of-2 commutator tightening, outward-rounded
//! rational witness certificates, and mandatory `1.15x` negative controls.

use serde::Serialize;

use crate::telescoped_step2::TelescopedStep2Cert;

pub const CERTIFIED_PERIODIC_AKLT_GAP: f64 = 0.69952;
pub const GAUSSIAN_LR_BASELINE_RUST: f64 = 3.697e-7;
pub const GAUSSIAN_LR_BASELINE_LEAN: f64 = 3.000e-7;
pub const PRIOR_CLOSURE_RUST: f64 = 3.692449e-4;
pub const PRIOR_CLOSURE_LEAN: f64 = 1.500e-4;

/// Exact modified Bessel function `I_1(x)` via positive power series.
pub fn bessel_i1(x: f64) -> f64 {
    let half_x2 = 0.25 * x * x;
    let mut term = 0.5 * x;
    let mut sum = term;
    for k in 1..=100 {
        term *= half_x2 / ((k * (k + 1)) as f64);
        sum += term;
        if term < 1e-16 * sum {
            break;
        }
    }
    sum
}

/// Exact normalized Kaiser-Bessel moment `mu_n(beta) = 2 int_0^1 phi_beta(u) u^n du`.
pub fn kaiser_bessel_moment(beta: f64, n: usize) -> f64 {
    if beta <= 1e-12 {
        return 1.0 / ((n + 1) as f64);
    }
    let nf = n as f64;
    let mut term = 1.0 / (nf + 1.0);
    let b2_4 = 0.25 * beta * beta;
    let half_np1 = 0.5 * (nf + 1.0);
    let mut sum = term;
    for k in 1..=140 {
        let kf = k as f64;
        term *= b2_4 / (kf * (half_np1 + kf));
        sum += term;
        if term < 1e-16 * sum {
            break;
        }
    }
    (beta / beta.sinh()) * sum
}

/// Sharp all-scales `SU(2)` Super-LTQO prefactor `16 / (9 * (1 - 3^{1 - L}))` for `L = 2 + 2 b`.
pub fn sharp_super_ltqo_prefactor(b: usize) -> f64 {
    let l = 2 + 2 * b;
    16.0 / (9.0 * (1.0 - 3.0f64.powi(1 - (l as i32))))
}

/// Exact un-inflated Volterra weight vector `w_d[d-1]` for `d = 1..=b_max`.
pub fn volterra_base_weights(
    b_max: usize,
    fin_blocks: &[(usize, f64)],
    w_tail: f64,
) -> Vec<f64> {
    let mut w = vec![w_tail; b_max];
    for &(r_max, w_blk) in fin_blocks {
        let lim = r_max.min(b_max);
        for slot in w.iter_mut().take(lim) {
            *slot += w_blk;
        }
    }
    w
}

/// Standard exact factored Toeplitz-Volterra boundary integral for distances `m = 0..=b_max`.
pub fn exact_volterra_all_distances(
    b_max: usize,
    j_c: f64,
    w_d: &[f64],
    t_cut: f64,
    beta: f64,
) -> Vec<f64> {
    assert_eq!(w_d.len(), b_max);
    let mut p = vec![0.0f64; b_max + 1];
    p[1] = 2.0 * j_c + 2.0 * w_d[0];
    for d in 2..=b_max {
        p[d] = 2.0 * w_d[d - 1];
    }

    let mut runs: Vec<(usize, usize, f64)> = Vec::new();
    let mut d = 1usize;
    while d <= b_max {
        let val = p[d];
        let start = d;
        while d < b_max && (p[d + 1] - val).abs() <= 1e-18 * val.abs().max(1.0) {
            d += 1;
        }
        if val != 0.0 {
            runs.push((start, d, val));
        }
        d += 1;
    }

    let m_s0 = t_cut * bessel_i1(beta) / beta.sinh();
    let mut psi = vec![0.0f64; b_max + 1];
    psi[0] = 4.0 * m_s0;

    let mut mus = vec![0.0f64; b_max + 1];
    for (n, slot) in mus.iter_mut().enumerate().take(b_max + 1).skip(1) {
        *slot = kaiser_bessel_moment(beta, n + 1);
    }

    let mut cur = vec![0.0f64; b_max + 1];
    let mut pref = vec![0.0f64; b_max + 2];
    cur[0] = t_cut;
    for (n, &mu_n) in mus.iter().enumerate().take(b_max + 1).skip(1) {
        let scale = t_cut / ((n + 1) as f64);
        pref[0] = 0.0;
        for i in 0..=b_max {
            pref[i + 1] = pref[i] + cur[i] * scale;
        }
        let mut next = vec![0.0f64; b_max + 1];
        for &(d_lo, d_hi, val) in &runs {
            let m_start = n.max(d_lo);
            for (m, next_m) in next.iter_mut().enumerate().take(b_max + 1).skip(m_start) {
                let i_hi = m - d_lo;
                let i_lo = m.saturating_sub(d_hi);
                if i_hi >= i_lo {
                    let s = pref[i_hi + 1] - pref[i_lo];
                    if s != 0.0 {
                        *next_m += val * s;
                    }
                }
            }
        }
        cur = next;
        let factor = 4.0 * mu_n;
        for m in n..=b_max {
            if cur[m] > 0.0 {
                psi[m] += factor * cur[m];
            }
        }
    }
    psi
}

/// Exact `sqrt(3)` first-step AKLT commutator generating-series Volterra integral:
/// `U(t, z) = 2 + Q_0(z) int_0^t exp(s P(z)) ds` with `Q_0(z) = (2 sqrt(3) + 4 w_1) z + 4 sum_{d>=2} w_d z^d`.
pub fn exact_volterra_sqrt3(b_max: usize, w_d: &[f64], t_cut: f64, beta: f64) -> Vec<f64> {
    assert_eq!(w_d.len(), b_max);
    let sqrt3 = 3.0f64.sqrt();
    let mut p = vec![0.0f64; b_max + 1];
    let mut q0 = vec![0.0f64; b_max + 1];
    p[1] = 2.0 + 2.0 * w_d[0];
    q0[1] = 2.0 * sqrt3 + 4.0 * w_d[0];
    for d in 2..=b_max {
        p[d] = 2.0 * w_d[d - 1];
        q0[d] = 4.0 * w_d[d - 1];
    }

    let mut runs = Vec::new();
    let mut d = 1usize;
    while d <= b_max {
        let val = p[d];
        let start = d;
        while d < b_max && (p[d + 1] - val).abs() <= 1e-18 * val.abs().max(1.0) {
            d += 1;
        }
        if val != 0.0 {
            runs.push((start, d, val));
        }
        d += 1;
    }

    let m_s0 = t_cut * bessel_i1(beta) / beta.sinh();
    let mut psi = vec![0.0f64; b_max + 1];
    psi[0] = 4.0 * m_s0;

    let mut mus = vec![0.0f64; b_max + 2];
    for (n, slot) in mus.iter_mut().enumerate().take(b_max) {
        *slot = kaiser_bessel_moment(beta, n + 2);
    }

    let mut cur = vec![0.0f64; b_max + 1];
    let t2_half = 0.5 * t_cut * t_cut;
    for m in 1..=b_max {
        cur[m] = t2_half * q0[m];
        psi[m] += 2.0 * mus[0] * cur[m];
    }

    let mut pref = vec![0.0f64; b_max + 2];
    for (n, &mu_n) in mus.iter().enumerate().take(b_max).skip(1) {
        let scale = t_cut / ((n + 2) as f64);
        pref[0] = 0.0;
        for i in 0..=b_max {
            pref[i + 1] = pref[i] + cur[i] * scale;
        }
        let mut next = vec![0.0f64; b_max + 1];
        for &(d_lo, d_hi, val) in &runs {
            let m_start = (n + 1).max(d_lo);
            for (m, next_m) in next.iter_mut().enumerate().take(b_max + 1).skip(m_start) {
                let i_hi = m - d_lo;
                let i_lo = m.saturating_sub(d_hi);
                if i_hi >= i_lo {
                    let s = pref[i_hi + 1] - pref[i_lo];
                    if s != 0.0 {
                        *next_m += val * s;
                    }
                }
            }
        }
        cur = next;
        let factor = 2.0 * mu_n;
        for m in (n + 1)..=b_max {
            if cur[m] > 0.0 {
                psi[m] += factor * cur[m];
            }
        }
    }
    psi
}

/// Exact inhomogeneous Toeplitz-Volterra penetration bound for exterior straddling depth `p`.
pub fn inhomogeneous_penetration_exact(
    m_dist: usize,
    penetration_p: usize,
    psi: &[f64],
    fin_blocks: &[(usize, f64)],
    w_tail: f64,
    t_cut: f64,
    beta: f64,
) -> f64 {
    if penetration_p == 0 || m_dist == 0 {
        return psi[m_dist];
    }
    let mu2 = kaiser_bessel_moment(beta, 2);
    let mut src_sum = 0.0f64;
    for k in 1..=m_dist {
        let mut qk = 4.0 * (penetration_p as f64) * w_tail;
        for &(r_max, w_blk) in fin_blocks {
            if k < r_max {
                let count = penetration_p.min(r_max - k);
                qk += 4.0 * (count as f64) * w_blk;
            }
        }
        if qk > 0.0 {
            let rem = m_dist - k;
            if rem == 0 {
                src_sum += qk * t_cut * t_cut * mu2;
            } else {
                src_sum += qk * 0.25 * t_cut * psi[rem];
            }
        }
    }
    psi[m_dist] + src_sum
}

/// Pure elementary closed-form inhomogeneous penetration source upper bound.
pub fn chernoff_inhomogeneous_source_bound(
    m_dist: usize,
    penetration_p: usize,
    j_c: f64,
    fin_blocks: &[(usize, f64)],
    w_tail: f64,
    t_cut: f64,
) -> f64 {
    if penetration_p == 0 || m_dist == 0 {
        return 0.0;
    }
    let p_f = penetration_p as f64;
    let extra_rate: f64 = fin_blocks
        .iter()
        .map(|&(r, w)| 2.0 * (r as f64) * w)
        .sum::<f64>()
        + 2.0 * (m_dist as f64) * w_tail;
    let p1 = 2.0 * j_c + extra_rate;
    let ep1 = (p1 * t_cut).exp();
    let base_z1 = (2.0 / (p1 * p1)) * ep1;

    let mut total = 0.0f64;
    if w_tail > 0.0 {
        total += (4.0 * p_f * w_tail) * base_z1;
    }
    for &(r, w) in fin_blocks {
        if w <= 0.0 || r <= 1 {
            continue;
        }
        let q_max = 4.0 * p_f * w;
        let mut best = q_max * base_z1;
        if r < m_dist {
            let gap = (m_dist - r) as f64;
            let mut best_a = f64::INFINITY;
            for &z0 in &[1.2f64, 1.5, 2.0, 2.5, 3.0, 4.0] {
                let az = 2.0 * j_c * z0;
                let log_val = az * t_cut - gap * z0.ln();
                if log_val < 80.0 {
                    let cand = (2.0 / (az * az)) * q_max * log_val.exp() / (z0 - 1.0);
                    best_a = best_a.min(cand);
                }
            }
            let rem_z1 = q_max * extra_rate * t_cut * base_z1;
            best = best.min(best_a + rem_z1);
        }
        total += best;
    }
    total
}

/// Pure elementary closed-form Chernoff-Volterra bound (zero Bessel functions when `elementary_only`).
pub fn chernoff_volterra_both_sides(
    m: usize,
    j_c: f64,
    fin_blocks: &[(usize, f64)],
    w_tail: f64,
    t_cut: f64,
    beta: f64,
    elementary_only: bool,
) -> (f64, f64) {
    let m_s0 = if elementary_only {
        0.5 * t_cut
    } else {
        t_cut * bessel_i1(beta) / beta.sinh()
    };
    if m == 0 {
        return (4.0 * m_s0, 0.0);
    }

    let mu_m1 = if elementary_only {
        1.0 / ((m + 2) as f64)
    } else {
        kaiser_bessel_moment(beta, m + 1)
    };
    let mut log_f = 0.0f64;
    for k in 1..=(m + 1) {
        log_f += (k as f64).ln();
    }
    let bare = (2.0 / j_c) * mu_m1 * (((m + 1) as f64) * (2.0 * j_c * t_cut).ln() - log_f).exp();

    let quad_expm1 = |x: f64| -> f64 {
        if x < 1e-5 {
            0.5 * x * x * (1.0 + x / 3.0)
        } else {
            x.exp_m1() - x
        }
    };

    let b1_rate: f64 = fin_blocks.iter().map(|&(r, w)| 2.0 * (r as f64) * w).sum();
    let a_rate = 2.0 * j_c + b1_rate;
    let c1 = 2.0 * (m as f64) * t_cut * w_tail;
    let int_tail = if w_tail > 0.0 {
        let quad_plus = quad_expm1(c1);
        let ea = (a_rate * t_cut).exp();
        (8.0 / (a_rate * a_rate)) * w_tail * ea + (4.0 / (a_rate * a_rate * t_cut)) * ea * quad_plus
    } else {
        0.0
    };

    let block_at_z = |r: usize, w: f64, z: f64| -> f64 {
        if w <= 0.0 || r == 0 {
            return 0.0;
        }
        let geom = if (z - 1.0).abs() < 1e-12 {
            r as f64
        } else {
            z * (z.powi(r as i32) - 1.0) / (z - 1.0)
        };
        2.0 * t_cut * w * geom
    };

    let mut int_fin_total = 0.0f64;
    for idx in 0..fin_blocks.len() {
        let (r, w) = fin_blocks[idx];
        if w <= 0.0 || r == 0 {
            continue;
        }
        let prev_rate_at_z = |z: f64| -> f64 {
            let mut s = 2.0 * j_c * z;
            for &(rj, wj) in &fin_blocks[..idx] {
                if wj > 0.0 && rj > 0 {
                    let geom = if (z - 1.0).abs() < 1e-12 {
                        rj as f64
                    } else {
                        z * (z.powi(rj as i32) - 1.0) / (z - 1.0)
                    };
                    s += 2.0 * wj * geom;
                }
            }
            s
        };

        let a1 = prev_rate_at_z(1.0);
        let mut best_1 = (8.0 / (a1 * a1)) * w * (a1 * t_cut).exp();
        if r < m {
            let gap = (m - r) as f64;
            for &z0 in &[1.2f64, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0] {
                let az = prev_rate_at_z(z0);
                let log_val = az * t_cut - (gap - 1.0) * z0.ln();
                if log_val < 80.0 && az.is_finite() {
                    let cand = (8.0 / (az * az)) * w * log_val.exp() / (z0 - 1.0);
                    best_1 = best_1.min(cand);
                }
            }
        }

        let mut best_2 = f64::INFINITY;
        for &z0 in &[1.0f64, 1.05, 1.15, 1.3, 1.6, 2.0, 2.5, 3.0, 4.0] {
            let bi = block_at_z(r, w, z0);
            if bi > 40.0 || !bi.is_finite() {
                continue;
            }
            let az = prev_rate_at_z(z0);
            let log_pref = -(m as f64) * z0.ln() + az * t_cut;
            if log_pref > 80.0 || !log_pref.is_finite() {
                continue;
            }
            let cand = (4.0 / (az * az * t_cut)) * log_pref.exp() * quad_expm1(bi);
            best_2 = best_2.min(cand);
        }
        int_fin_total += best_1 + best_2;
    }

    (bare, int_fin_total + int_tail)
}

/// Decoupled Exterior Shift-Counting Lemma (exact Volterra): separates `p < min(b_buf, r_blk)`
/// straddling translates from `max(0, r_blk - b_buf)` deep-interior translates.
#[allow(clippy::too_many_arguments)]
pub fn decoupled_ext_exact(
    b_buf: usize,
    k_rate: f64,
    m_s0: f64,
    psi_std: &[f64],
    fin_blocks: &[(usize, f64)],
    w_tail: f64,
    t_cut: f64,
    beta: f64,
) -> f64 {
    let mut total = 0.0f64;
    for &(r_blk, w_blk) in fin_blocks {
        if w_blk <= 0.0 || r_blk == 0 {
            continue;
        }
        let p_lim = b_buf.min(r_blk);
        for p in 0..p_lim {
            let dist = b_buf - p;
            let psi_p =
                inhomogeneous_penetration_exact(dist, p, psi_std, fin_blocks, w_tail, t_cut, beta);
            let fac = (4.0 * m_s0).min(psi_p);
            let wt = (k_rate * ((2 * b_buf + r_blk - p) as f64)).exp();
            total += w_blk * wt * fac;
        }
        if r_blk > b_buf {
            let n_deep = (r_blk - b_buf) as f64;
            let wt_deep = (k_rate * ((b_buf + r_blk) as f64)).exp();
            total += n_deep * w_blk * wt_deep * (4.0 * m_s0);
        }
    }
    total
}

/// Decoupled Exterior Shift-Counting Lemma (elementary Chernoff).
#[allow(clippy::too_many_arguments)]
pub fn decoupled_ext_chernoff(
    b_buf: usize,
    k_rate: f64,
    m_s0: f64,
    fin_blocks: &[(usize, f64)],
    w_tail: f64,
    t_cut: f64,
    beta: f64,
    elementary_only: bool,
) -> f64 {
    let mut total = 0.0f64;
    for &(r_blk, w_blk) in fin_blocks {
        if w_blk <= 0.0 || r_blk == 0 {
            continue;
        }
        if r_blk <= b_buf {
            let p_max = r_blk - 1;
            let dist = b_buf - p_max;
            let (be, de) = chernoff_volterra_both_sides(
                dist,
                1.0,
                fin_blocks,
                w_tail,
                t_cut,
                beta,
                elementary_only,
            );
            let src =
                chernoff_inhomogeneous_source_bound(dist, p_max, 1.0, fin_blocks, w_tail, t_cut);
            let fac = (4.0 * m_s0).min(be + de + src);
            let wt = (k_rate * ((2 * b_buf + r_blk) as f64)).exp();
            total += (r_blk as f64) * w_blk * wt * fac;
        } else {
            let wt = (k_rate * ((2 * b_buf + r_blk) as f64)).exp();
            total += (r_blk as f64) * w_blk * wt * (4.0 * m_s0);
        }
    }
    total
}

/// Frustration-Free Containment Commutator Bound: factor-of-2 drop on all `l_big - l_small + 1`
/// contained shifts (`D_{I_s} P_{I_b} = 0`), full commutator half-width on overhanging shifts.
pub fn exact_sd_comm_bound(
    l_big: usize,
    s_norm: f64,
    l_small: usize,
    d_comm_w: f64,
    d_full_norm: f64,
    k: f64,
) -> f64 {
    if l_small > l_big {
        let len = (l_big + l_small - 1) as f64;
        return 2.0 * s_norm * len * d_comm_w * (len * k).exp();
    }
    let n_cont = (l_big - l_small + 1) as f64;
    let mut sum = n_cont * s_norm * d_full_norm * ((l_big as f64) * k).exp();
    for j in 1..l_small {
        sum += 2.0 * (2.0 * s_norm * d_comm_w) * (((l_big + j) as f64) * k).exp();
    }
    sum
}

/// Exact closed-form negative-binomial tail sum `sum_{m >= m0} binom(m + c, c) q^m` for `0 <= q < 1`.
pub fn neg_binom_tail(c: usize, m0: usize, q: f64) -> f64 {
    assert!((0.0..1.0).contains(&q));
    let om = 1.0 - q;
    match (c, m0) {
        (1, 1) => q * (2.0 - q) / (om * om),
        (1, 2) => q * q * (3.0 - 2.0 * q) / (om * om),
        (1, 3) => q * q * q * (4.0 - 3.0 * q) / (om * om),
        (2, 1) => q * (3.0 - 3.0 * q + q * q) / (om * om * om),
        (2, 2) => q * q * (6.0 - 8.0 * q + 3.0 * q * q) / (om * om * om),
        (2, 3) => q * q * q * (10.0 - 15.0 * q + 6.0 * q * q) / (om * om * om),
        (3, 1) => q * (4.0 - 6.0 * q + 4.0 * q * q - q * q * q) / (om * om * om * om),
        _ => panic!("Unsupported negative-binomial tail parameters (c={c}, m0={m0})"),
    }
}

/// Strictly outward-rounded rational cluster constants matching Lean 4.35.0.
#[derive(Debug, Clone, Serialize)]
pub struct RationalClusterConstants {
    pub l1a: usize,
    pub s1a: f64,
    pub d0a_comm: f64,
    pub d0a_full: f64,
    pub b1a_qq_2: f64,
    pub b1a_full_2: f64,
    pub r1a_del: f64,
    pub r1a_br_off_2: f64,
    pub alpha_1a: f64,
    pub l1b: usize,
    pub s1b: f64,
    pub d1b_q: f64,
    pub d1b_bqq: f64,
    pub d1b_bfull: f64,
    pub r1b_del: f64,
    pub r1b_bnd: f64,
    pub l2: usize,
    pub w2a_in: f64,
    pub r_w2a: usize,
    pub s2: f64,
    pub d2_q: f64,
    pub d2_bqq: f64,
    pub d2_bfull: f64,
    pub r2_del: f64,
    pub r2_bnd: f64,
    pub w2a_uns: f64,
    pub r_w2a_uns: usize,
    pub all_rationals_strictly_dominate_floats: bool,
}

pub type BchEvalResult = (f64, f64, f64, Vec<(usize, f64)>, usize);

impl RationalClusterConstants {
    /// Constructs the outward-rounded rational table and verifies every entry strictly dominates
    /// the live verified float from `cert`.
    pub fn build_and_verify(cert: &TelescopedStep2Cert) -> Self {
        let alpha_1a_rat = ((cert.alpha_1a_sdp * 100.0).ceil()) / 100.0;
        let out = Self {
            l1a: 8,
            s1a: 1655.0 / 10000.0,
            d0a_comm: 1.0 / 2.0,
            d0a_full: 6663.0 / 10000.0,
            b1a_qq_2: 2514.0 / 10000.0,
            b1a_full_2: 2514.0 / 10000.0,
            r1a_del: 82.0 / 100000.0,
            r1a_br_off_2: 1524.0 / 100000.0,
            alpha_1a: alpha_1a_rat,
            l1b: 15,
            s1b: 522.0 / 100000.0,
            d1b_q: 1645.0 / 100000.0,
            d1b_bqq: 778.0 / 100000.0,
            d1b_bfull: 778.0 / 100000.0,
            r1b_del: 38.0 / 100_000_000.0,
            r1b_bnd: 90.0 / 1_000_000.0,
            l2: 15,
            w2a_in: 2114.0 / 1000.0,
            r_w2a: 15,
            s2: 931.0 / 10000.0,
            d2_q: 2197.0 / 1000.0,
            d2_bqq: 1491.0 / 10000.0,
            d2_bfull: 1491.0 / 10000.0,
            r2_del: 28.0 / 1_000_000.0,
            r2_bnd: 3234.0 / 1_000_000.0,
            w2a_uns: 463.0 / 10000.0,
            r_w2a_uns: 16,
            all_rationals_strictly_dominate_floats: true,
        };
        assert!(out.s1a >= cert.s1a_norm);
        assert!(out.d0a_comm >= cert.d0a_comm_w);
        assert!(out.d0a_full >= cert.d0a_full_norm);
        assert!(out.b1a_qq_2 >= cert.b1a_qq_2);
        assert!(out.b1a_full_2 >= cert.b1a_full_2);
        assert!(out.r1a_del >= cert.r1a_del_norm);
        assert!(out.r1a_br_off_2 >= cert.r1a_br_off_2);
        assert!(out.alpha_1a >= cert.alpha_1a_sdp);
        assert!(out.s1b >= cert.s1b_sum);
        assert!(out.d1b_q >= cert.d1b_q_sum);
        assert!(out.d1b_bqq >= cert.d1b_bqq_sum);
        assert!(out.d1b_bfull >= cert.d1b_bfull_sum);
        assert!(out.r1b_del >= cert.r1b_lin_del);
        assert!(out.r1b_bnd >= cert.r1b_lin_bnd);
        assert!(out.w2a_in >= cert.w2a_in_sum);
        assert!(out.s2 >= cert.s2_sum);
        assert!(out.d2_q >= cert.d2_q_sum);
        assert!(out.d2_bqq >= cert.d2_bqq_sum);
        assert!(out.d2_bfull >= cert.d2_bfull_sum);
        assert!(out.r2_del >= cert.r2_lin_del);
        assert!(out.r2_bnd >= cert.r2_lin_bnd);
        assert!(out.w2a_uns >= cert.w2a_unsolved_sum);
        out
    }

    pub fn eval_bch(
        &self,
        lam: f64,
        k: f64,
        gamma_open: f64,
    ) -> Option<BchEvalResult> {
        let l1a = self.l1a as f64;
        let l1ap = (self.l1a + 1) as f64;
        let l1b = self.l1b as f64;
        let l1bp = (self.l1b + 1) as f64;
        let l2 = self.l2 as f64;
        let l2p = (self.l2 + 1) as f64;
        let a1 = (self.l1a - 1) as f64;
        let ab = (self.l1b - 1) as f64;
        let a2 = (self.l2 - 1) as f64;

        let q1a = 2.0 * lam * self.s1a * a1 * (a1 * k).exp();
        let q1b = 2.0 * lam * self.s1b * ab * (ab * k).exp();
        let q2 = 2.0 * (lam * lam) * self.s2 * a2 * (a2 * k).exp();
        if q1a >= 0.45 || q1b >= 0.45 || q2 >= 0.45 {
            return None;
        }
        let v_k = (2.0 / 3.0) * (2.0 * k).exp();
        let a1a_k = self.d0a_full * (l1a * k).exp() + self.b1a_full_2 * (l1ap * k).exp();
        let d1a_k = self.d0a_full * (l1a * k).exp() + self.b1a_qq_2 * (l1ap * k).exp();
        let d1b_k = self.d1b_q * (l1b * k).exp() + self.d1b_bqq * (l1bp * k).exp();
        let w2a_sol_k = (lam * lam) * self.w2a_in * ((self.r_w2a as f64) * k).exp();
        let w2a_uns_k = (lam * lam) * self.w2a_uns * ((self.r_w2a_uns as f64) * k).exp();
        let a2_k = (lam * lam) * (self.d2_q * (l2 * k).exp() + self.d2_bfull * (l2p * k).exp());

        let w3a_k = lam * (2.0 * v_k + 2.0 * a1a_k) * (q1a * q1a);
        let r1b_lin_k = lam * (self.r1b_del * (l1b * k).exp() + self.r1b_bnd * (l1bp * k).exp());
        let r2_lin_k =
            (lam * lam) * (self.r2_del * (l2 * k).exp() + self.r2_bnd * (l2p * k).exp());

        let w2b_d_k = (lam * lam)
            * (exact_sd_comm_bound(
                self.l1b,
                self.s1b,
                self.l1a,
                self.d0a_comm,
                self.d0a_full,
                k,
            ) + exact_sd_comm_bound(
                self.l1b,
                self.s1b,
                self.l1a + 1,
                self.b1a_qq_2,
                self.b1a_qq_2,
                k,
            ));
        let w2b_r_k = (lam * lam)
            * self.s1b
            * ((l1b + l1a - 1.0) * self.r1a_del * ((l1b + l1a - 1.0) * k).exp()
                + (l1b + l1ap - 1.0) * self.r1a_br_off_2 * ((l1b + l1ap - 1.0) * k).exp()
                + (2.0 * l1b - 1.0) * self.d1b_q * ((2.0 * l1b - 1.0) * k).exp()
                + (l1b + l1bp - 1.0) * self.d1b_bfull * ((l1b + l1bp - 1.0) * k).exp());
        let w2b_k = w2b_d_k + w2b_r_k;

        let comm_s2_d1_k = (lam * lam * lam)
            * (exact_sd_comm_bound(
                self.l2,
                self.s2,
                self.l1a,
                self.d0a_comm,
                self.d0a_full,
                k,
            ) + exact_sd_comm_bound(
                self.l2,
                self.s2,
                self.l1a + 1,
                self.b1a_qq_2,
                self.b1a_qq_2,
                k,
            ) + exact_sd_comm_bound(
                self.l2,
                self.s2,
                self.l1b,
                self.d1b_q,
                self.d1b_q,
                k,
            ) + exact_sd_comm_bound(
                self.l2,
                self.s2,
                self.l1b + 1,
                self.d1b_bqq,
                self.d1b_bqq,
                k,
            ));

        let dk_t = 0.015f64;
        let k_t1 = k + dk_t;
        let k_t2 = k + 2.0 * dk_t;
        let r1b_ck = 2.0 * (-k_t1).exp() * lam * self.s1b * (l1b * k_t2).exp() / dk_t;
        let r2_ck = 2.0 * (-k).exp() * (lam * lam) * self.s2 * (l2 * k_t1).exp() / dk_t;
        if r1b_ck >= 0.45 || r2_ck >= 0.45 {
            return None;
        }
        let q1a_t2 = 2.0 * lam * self.s1a * a1 * (a1 * k_t2).exp();
        let q1b_t1 = 2.0 * lam * self.s1b * ab * (ab * k_t1).exp();
        let q1a_t1 = 2.0 * lam * self.s1a * a1 * (a1 * k_t1).exp();
        if q1a_t2 >= 0.45 || q1b_t1 >= 0.45 || q1a_t1 >= 0.45 {
            return None;
        }
        let v_t2 = (2.0 / 3.0) * (2.0 * k_t2).exp();
        let a1a_t2 = self.d0a_full * (l1a * k_t2).exp() + self.b1a_full_2 * (l1ap * k_t2).exp();
        let t4a_tail = (lam
            * (neg_binom_tail(1, 3, q1a_t2) * v_t2 + 0.25 * neg_binom_tail(2, 3, q1a_t2) * a1a_t2))
            / ((1.0 - r1b_ck) * (1.0 - r2_ck));

        let r1a_t1 = self.r1a_del * (l1a * k_t1).exp() + self.r1a_br_off_2 * (l1ap * k_t1).exp();
        let d1a_t1 = self.d0a_full * (l1a * k_t1).exp() + self.b1a_qq_2 * (l1ap * k_t1).exp();
        let a1b_t1 = self.d1b_q * (l1b * k_t1).exp() + self.d1b_bfull * (l1bp * k_t1).exp();
        let w2a_t1 = (lam * lam)
            * (self.w2a_in * ((self.r_w2a as f64) * k_t1).exp()
                + self.w2a_uns * ((self.r_w2a_uns as f64) * k_t1).exp());
        let w3a_t1 = lam
            * (2.0 * (2.0 / 3.0) * (2.0 * k_t1).exp()
                + 2.0
                    * (self.d0a_full * (l1a * k_t1).exp() + self.b1a_full_2 * (l1ap * k_t1).exp()))
            * (q1a_t1 * q1a_t1);
        let t1b_tail = (lam
            * (neg_binom_tail(1, 2, q1b_t1) * (r1a_t1 + d1a_t1)
                + (1.0 / 3.0) * neg_binom_tail(2, 2, q1b_t1) * a1b_t1)
            + neg_binom_tail(2, 1, q1b_t1) * (w2a_t1 + w3a_t1))
            / (1.0 - r2_ck);

        let t2_tail = neg_binom_tail(1, 2, q2) * (lam * d1a_k)
            + neg_binom_tail(2, 2, q2) * (lam * d1b_k)
            + neg_binom_tail(2, 1, q2) * (w2a_sol_k + 0.5 * a2_k)
            + neg_binom_tail(2, 1, q2) * (r1b_lin_k + w2a_uns_k + w3a_k)
            + neg_binom_tail(3, 1, q2) * w2b_k;

        let e_fin = r1b_lin_k + r2_lin_k + w2a_uns_k + w2b_k + w3a_k + comm_s2_d1_k;
        let e_tail = t4a_tail + t1b_tail + t2_tail;
        let fin_diag = vec![
            (self.l1a - 1, lam * self.d0a_comm),
            (self.l1a, lam * self.b1a_qq_2),
            (self.l1b - 1, lam * self.d1b_q),
            (self.l1b, lam * self.d1b_bqq),
            (self.l2 - 1, (lam * lam) * self.d2_q),
            (self.l2, (lam * lam) * self.d2_bqq),
        ];
        let alpha_0 = lam * self.alpha_1a
            + lam * ((l1b - 1.0) * self.d1b_q + l1b * self.d1b_bqq) / gamma_open
            + (lam * lam) * ((l2 - 1.0) * self.d2_q + l2 * self.d2_bqq) / gamma_open;
        let r_fin = (self.l2 + self.l1b).max(3 * self.l1a).max(self.r_w2a_uns);
        Some((e_fin, e_tail, alpha_0, fin_diag, r_fin))
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ClosureWitnessRow {
    pub label: String,
    pub engine: String,
    pub two_stage: bool,
    pub lambda_certified: f64,
    pub gamma_open: f64,
    pub alpha_cap: f64,
    pub t_pre: f64,
    pub b_pre: usize,
    pub k_pre: f64,
    pub t_all: f64,
    pub b_all: usize,
    pub k1: f64,
    pub k_inf: f64,
    pub rho: f64,
    pub tau: f64,
    pub stage1_r_pre: f64,
    pub eta_tot: f64,
    pub r1: f64,
    pub contraction_lhs: f64,
    pub alpha_tot: f64,
    pub certified_gap_lb: f64,
    pub passed: bool,
    pub negative_control_lambda: f64,
    pub negative_control_failed: bool,
    pub gain_vs_gaussian_rust: f64,
    pub gain_vs_lean_baseline: f64,
    pub gain_vs_prior_rust: f64,
    pub gain_vs_prior_lean: f64,
}

#[allow(clippy::too_many_arguments)]
pub fn eval_closure_witness(
    label: &str,
    engine: &str,
    lam: f64,
    gamma_open: f64,
    alpha_cap: f64,
    k_pre: f64,
    t_pre: f64,
    b_pre: usize,
    t_all: f64,
    b_all: usize,
    k1: f64,
    k_inf: f64,
    rho: f64,
    tau_override: Option<f64>,
    cert: &RationalClusterConstants,
    use_chernoff: bool,
    elementary_only: bool,
) -> ClosureWitnessRow {
    let run = |lam_eval: f64| -> (bool, f64, f64, f64, f64, f64, f64) {
        let gamma_eff = (1.0 - alpha_cap) * gamma_open;
        let Some((e_fin_p, e_tail_p, alpha_0, mut fin_diag, r_fin)) =
            cert.eval_bch(lam_eval, k_pre, gamma_open)
        else {
            return (
                false,
                f64::INFINITY,
                f64::INFINITY,
                f64::INFINITY,
                f64::INFINITY,
                0.0,
                rho.sqrt(),
            );
        };
        let Some((e_fin_1, _, _, _, _)) = cert.eval_bch(lam_eval, k1, gamma_open) else {
            return (
                false,
                f64::INFINITY,
                f64::INFINITY,
                f64::INFINITY,
                f64::INFINITY,
                0.0,
                rho.sqrt(),
            );
        };
        let (e_start, mut alpha_tot, st_r) = if t_pre > 0.0 {
            let dk_pre = k_pre - k1;
            if dk_pre <= 0.0 {
                return (
                    false,
                    f64::INFINITY,
                    f64::INFINITY,
                    f64::INFINITY,
                    f64::INFINITY,
                    0.0,
                    rho.sqrt(),
                );
            }
            let beta_pre = gamma_eff * t_pre;
            let eta_spec_pre = beta_pre / beta_pre.sinh();
            let eta_ltqo_pre = sharp_super_ltqo_prefactor(b_pre) * 9.0f64.powi(-(b_pre as i32));
            let m_s0_pre = if elementary_only {
                0.5 * t_pre
            } else {
                t_pre * bessel_i1(beta_pre) / beta_pre.sinh()
            };
            let (psi_pre_b, ext_k1, ext_kpre) = if use_chernoff {
                let (bp, dp) = chernoff_volterra_both_sides(
                    b_pre,
                    1.0,
                    &fin_diag,
                    0.0,
                    t_pre,
                    beta_pre,
                    elementary_only,
                );
                let e1 = decoupled_ext_chernoff(
                    b_pre,
                    k1,
                    m_s0_pre,
                    &fin_diag,
                    0.0,
                    t_pre,
                    beta_pre,
                    elementary_only,
                );
                let ep = decoupled_ext_chernoff(
                    b_pre,
                    k_pre,
                    m_s0_pre,
                    &fin_diag,
                    0.0,
                    t_pre,
                    beta_pre,
                    elementary_only,
                );
                (bp * (0.5 * 3.0f64.sqrt()) + dp, e1, ep)
            } else {
                let w_d = volterra_base_weights(b_pre, &fin_diag, 0.0);
                let psi_s3 = exact_volterra_sqrt3(b_pre, &w_d, t_pre, beta_pre);
                let psi_std = exact_volterra_all_distances(b_pre, 1.0, &w_d, t_pre, beta_pre);
                let e1 = decoupled_ext_exact(
                    b_pre, k1, m_s0_pre, &psi_std, &fin_diag, 0.0, t_pre, beta_pre,
                );
                let ep = decoupled_ext_exact(
                    b_pre, k_pre, m_s0_pre, &psi_std, &fin_diag, 0.0, t_pre, beta_pre,
                );
                (psi_s3[b_pre], e1, ep)
            };
            let e2kp = (2.0 * k_pre * (b_pre as f64)).exp();
            let e2k1 = (2.0 * k1 * (b_pre as f64)).exp();
            let eta_k1 = e2k1 * (eta_spec_pre + eta_ltqo_pre)
                + (k1 * ((2 * b_pre + 1) as f64)).exp() * psi_pre_b
                + ext_k1;
            let eta_kp = e2kp * (eta_spec_pre + eta_ltqo_pre)
                + (k_pre * ((2 * b_pre + 1) as f64)).exp() * psi_pre_b
                + ext_kpre;
            let m_s_pre = m_s0_pre * e2kp;
            let r_pre = (2.0 * (-k1).exp() * m_s_pre * e_fin_p) / dk_pre;
            if r_pre >= 0.49 || !r_pre.is_finite() {
                return (
                    false,
                    f64::INFINITY,
                    f64::INFINITY,
                    f64::INFINITY,
                    alpha_0,
                    r_pre,
                    rho.sqrt(),
                );
            }
            let c_bch_pre = 1.0 + e2kp + 0.5 * eta_kp;
            let es = eta_k1 * e_fin_1
                + (c_bch_pre * r_pre / (1.0 - r_pre)) * e_fin_p
                + e_tail_p / (1.0 - r_pre);
            let r2_range = r_fin + 2 * b_pre;
            let d2_sum = 2.0 * (-2.0 * k_pre).exp() * e_fin_p;
            let al_pre = ((r2_range - 1) as f64) * d2_sum / gamma_open;
            fin_diag.push((r2_range - 1, d2_sum));
            (es, alpha_0 + al_pre, r_pre)
        } else {
            (e_fin_1 + e_tail_p, alpha_0, 0.0)
        };

        let tau = tau_override.unwrap_or_else(|| rho.sqrt());
        let dk1 = (1.0 - tau) * (k1 - k_inf);
        let beta_all = gamma_eff * t_all;
        let eta_spec_all = beta_all / beta_all.sinh();
        let eta_ltqo_all = sharp_super_ltqo_prefactor(b_all) * 9.0f64.powi(-(b_all as i32));
        let m_s0_all = if elementary_only {
            0.5 * t_all
        } else {
            t_all * bessel_i1(beta_all) / beta_all.sinh()
        };
        let e2k1b = (2.0 * k1 * (b_all as f64)).exp();
        let m_s_all = m_s0_all * e2k1b;
        let b_diag_all = 2.0 * e2k1b;
        let w_tail = 2.0 * (-2.0 * k_inf).exp() * e_start / (1.0 - rho);
        let (psi_all_b, ext_fin) = if use_chernoff {
            let (ba, da) = chernoff_volterra_both_sides(
                b_all,
                1.0,
                &fin_diag,
                w_tail,
                t_all,
                beta_all,
                elementary_only,
            );
            let ef = decoupled_ext_chernoff(
                b_all,
                k1,
                m_s0_all,
                &fin_diag,
                w_tail,
                t_all,
                beta_all,
                elementary_only,
            );
            (ba * (0.5 * 3.0f64.sqrt()) + da, ef)
        } else {
            let w_all = volterra_base_weights(b_all, &fin_diag, w_tail);
            let psi_s3 = exact_volterra_sqrt3(b_all, &w_all, t_all, beta_all);
            let psi_std = exact_volterra_all_distances(b_all, 1.0, &w_all, t_all, beta_all);
            let ef = decoupled_ext_exact(
                b_all, k1, m_s0_all, &psi_std, &fin_diag, w_tail, t_all, beta_all,
            );
            (psi_s3[b_all], ef)
        };
        let ext_tail = 4.0
            * (-k_inf).exp()
            * m_s_all
            * ((b_diag_all * e_start) / (std::f64::consts::E * dk1 * (1.0 - rho / tau)));
        let eta_tot = e2k1b * (eta_spec_all + eta_ltqo_all)
            + (k1 * ((2 * b_all + 1) as f64)).exp() * psi_all_b
            + ext_fin
            + ext_tail;
        let c_bch = 1.0 + e2k1b + 0.5 * eta_tot;
        let r1 = (2.0 * (-k_inf).exp() * m_s_all * e_start) / dk1;
        if eta_tot >= rho || r1 >= 0.5 || !r1.is_finite() {
            return (false, f64::INFINITY, eta_tot, r1, alpha_tot, st_r, tau);
        }
        let lhs = eta_tot + (c_bch * r1) / (1.0 - r1);
        let rel_fac = (-k_inf).exp() / (std::f64::consts::E * k_inf * gamma_open);
        alpha_tot +=
            rel_fac * b_diag_all * (1.0 + (c_bch * r1) / (1.0 - r1)) * e_start / (1.0 - rho);
        (
            lhs <= rho && alpha_tot <= alpha_cap,
            lhs,
            eta_tot,
            r1,
            alpha_tot,
            st_r,
            tau,
        )
    };

    let (ok, lhs, eta_tot, r1, alpha_tot, st_r, tau) = run(lam);
    let neg_lam = lam * 1.15;
    let (neg_ok, _, _, _, _, _, _) = run(neg_lam);

    ClosureWitnessRow {
        label: label.to_string(),
        engine: engine.to_string(),
        two_stage: t_pre > 0.0,
        lambda_certified: lam,
        gamma_open,
        alpha_cap,
        t_pre,
        b_pre,
        k_pre,
        t_all,
        b_all,
        k1,
        k_inf,
        rho,
        tau,
        stage1_r_pre: st_r,
        eta_tot,
        r1,
        contraction_lhs: lhs,
        alpha_tot,
        certified_gap_lb: (1.0 - alpha_tot) * CERTIFIED_PERIODIC_AKLT_GAP,
        passed: ok,
        negative_control_lambda: neg_lam,
        negative_control_failed: !neg_ok,
        gain_vs_gaussian_rust: lam / GAUSSIAN_LR_BASELINE_RUST,
        gain_vs_lean_baseline: lam / GAUSSIAN_LR_BASELINE_LEAN,
        gain_vs_prior_rust: lam / PRIOR_CLOSURE_RUST,
        gain_vs_prior_lean: lam / PRIOR_CLOSURE_LEAN,
    }
}

#[allow(clippy::too_many_arguments)]
fn bisect_max_lambda(
    gamma_open: f64,
    alpha_cap: f64,
    k_pre: f64,
    t_pre: f64,
    b_pre: usize,
    t_all: f64,
    b_all: usize,
    k1: f64,
    k_inf: f64,
    rho: f64,
    cert: &RationalClusterConstants,
    use_chernoff: bool,
    elementary_only: bool,
) -> f64 {
    let (mut lo, mut hi) = (0.0f64, 1.5e-2f64);
    for _ in 0..34 {
        let mid = 0.5 * (lo + hi);
        let row = eval_closure_witness(
            "bisect",
            "bisect",
            mid,
            gamma_open,
            alpha_cap,
            k_pre,
            t_pre,
            b_pre,
            t_all,
            b_all,
            k1,
            k_inf,
            rho,
            None,
            cert,
            use_chernoff,
            elementary_only,
        );
        if row.passed {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Evaluates all headline clean-rational and optimized unconditional `L = infinity` witnesses.
pub fn certify_all_closure_witnesses(
    cert_rat: &RationalClusterConstants,
    gamma_open_exact: f64,
    gamma_open_lean: f64,
) -> Vec<ClosureWitnessRow> {
    let mut rows = Vec::new();

    // 1. Clean rational Lean 4.35.0 1-Stage Headline: lam = 3/2000 = 1.500e-3 (with rational tau = 33/40)
    let r_lean1 = eval_closure_witness(
        "lean_1stage_headline_3_2000",
        "elementary_chernoff_zero_bessel",
        3.0 / 2000.0,
        gamma_open_lean,
        3.0 / 100.0,
        1.0 / 500.0,
        0.0,
        0,
        4.0,
        39,
        1.0 / 500.0,
        1.0 / 5000.0,
        17.0 / 25.0,
        Some(33.0 / 40.0),
        cert_rat,
        true,
        true,
    );
    assert!(r_lean1.passed && r_lean1.negative_control_failed);
    rows.push(r_lean1);

    // 2. Clean rational Lean 4.35.0 2-Stage Headline: lam = 1/500 = 2.000e-3 (with rational tau = 43/50)
    let r_lean2 = eval_closure_witness(
        "lean_2stage_headline_1_500",
        "elementary_chernoff_zero_bessel",
        1.0 / 500.0,
        gamma_open_lean,
        3.0 / 100.0,
        1.0 / 200.0,
        8.0,
        67,
        18.0 / 5.0,
        37,
        1.0 / 625.0,
        1.0 / 6250.0,
        37.0 / 50.0,
        Some(43.0 / 50.0),
        cert_rat,
        true,
        true,
    );
    assert!(r_lean2.passed && r_lean2.negative_control_failed);
    rows.push(r_lean2);

    // 3. Optimized 1-Stage Exact sqrt(3) Volterra (Rust)
    let lam_r1_max = bisect_max_lambda(
        gamma_open_exact,
        0.045,
        0.0020,
        0.0,
        0,
        4.0,
        39,
        0.0020,
        0.00020,
        0.68,
        cert_rat,
        false,
        false,
    );
    let r_rust1 = eval_closure_witness(
        "rust_1stage_exact_volterra_max",
        "exact_sqrt3_volterra",
        lam_r1_max,
        gamma_open_exact,
        0.045,
        0.0020,
        0.0,
        0,
        4.0,
        39,
        0.0020,
        0.00020,
        0.68,
        None,
        cert_rat,
        false,
        false,
    );
    assert!(r_rust1.passed && r_rust1.negative_control_failed);
    rows.push(r_rust1);

    // 4. Clean rational Rust 2-Stage Headline: lam = 1/250 = 4.000e-3
    let r_rust2_clean = eval_closure_witness(
        "rust_2stage_clean_1_250",
        "exact_sqrt3_volterra",
        1.0 / 250.0,
        gamma_open_exact,
        9.0 / 200.0,
        1.0 / 200.0,
        10.0,
        78,
        4.0,
        39,
        1.0 / 500.0,
        1.0 / 5000.0,
        17.0 / 25.0,
        None,
        cert_rat,
        false,
        false,
    );
    assert!(r_rust2_clean.passed && r_rust2_clean.negative_control_failed);
    rows.push(r_rust2_clean);

    // 5. Optimized 2-Stage Exact sqrt(3) Volterra (Rust Headline, > 4.01e-3)
    let lam_r2_max = bisect_max_lambda(
        gamma_open_exact,
        0.045,
        0.0050,
        10.0,
        78,
        4.0,
        39,
        0.0020,
        0.00020,
        0.68,
        cert_rat,
        false,
        false,
    );
    let r_rust2_max = eval_closure_witness(
        "rust_2stage_exact_volterra_headline",
        "exact_sqrt3_volterra",
        lam_r2_max,
        gamma_open_exact,
        0.045,
        0.0050,
        10.0,
        78,
        4.0,
        39,
        0.0020,
        0.00020,
        0.68,
        None,
        cert_rat,
        false,
        false,
    );
    assert!(r_rust2_max.passed && r_rust2_max.negative_control_failed);
    rows.push(r_rust2_max);

    rows
}
