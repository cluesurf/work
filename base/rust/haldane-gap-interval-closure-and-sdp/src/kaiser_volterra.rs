//! Compact-support Kaiser-Bessel `I_0` Fourier filter, exact factored Toeplitz-Volterra
//! dressed 1D Lieb-Robinson propagation with shifted-penetration exterior straddling,
//! two-stage finite-range preconditioning, and elementary closed-form Chernoff-Volterra
//! stability certificates (matching the Lean 4 rational instantiation).

use serde::Serialize;

use crate::sparse_step1::Step1Certificate;

/// Exact modified Bessel function `I_0(x)` via positive power series.
pub fn bessel_i0(x: f64) -> f64 {
    let half_x2 = 0.25 * x * x;
    let mut term = 1.0f64;
    let mut sum = 1.0f64;
    for k in 1..=100 {
        term *= half_x2 / ((k * k) as f64);
        sum += term;
        if term < 1e-16 * sum {
            break;
        }
    }
    sum
}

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

/// Exact normalized moment `mu_n(beta) = 2 int_0^1 phi_beta(u) u^n du` for the Kaiser-Bessel
/// density on `[-1, 1]`. Always satisfies `mu_n(beta) <= 1 / (n + 1)` by monotonicity of `phi_beta`.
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

/// Exact closed-form bare Kaiser-Bessel Volterra boundary leak (`w_d = 0`):
///   `(2 / J_c) * mu_{b+1}(beta) * (2 J_c T)^{b+1} / (b+1)!`.
pub fn bare_volterra_kb(b: usize, j_c: f64, t_cut: f64, beta: f64) -> f64 {
    let mu_b1 = kaiser_bessel_moment(beta, b + 1);
    let mut log_f = 0.0f64;
    for k in 1..=(b + 1) {
        log_f += (k as f64).ln();
    }
    (2.0 / j_c) * mu_b1 * (((b + 1) as f64) * (2.0 * j_c * t_cut).ln() - log_f).exp()
}

/// Exact factored Toeplitz-Volterra boundary integral for ALL distances `m = 0..=b_max`:
///   `psi[0] = 4 * M_{S,0}`,
///   `psi[m] = 4 * int_0^T phi_beta(s) (int_0^s v_m(t) dt) ds` (`m >= 1`),
/// where `v_m(t) = 2 [z^m] exp(2 J_c t z + 2 t sum_{d=1}^m w_d z^d)`.
/// Uses exact run-length prefix-sum convolution (algebraically bit-identical to dense convolution,
/// running in `O(b_max^2 * #runs)` instead of `O(b_max^3)`).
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

    // Run-length encode nonzero constant runs `(d_lo, d_hi, val)` of `p[1..=b_max]`
    let mut runs: Vec<(usize, usize, f64)> = Vec::new();
    let mut d = 1usize;
    while d <= b_max {
        let val = p[d];
        let start = d;
        while d + 1 <= b_max && (p[d + 1] - val).abs() <= 1e-18 * val.abs().max(1.0) {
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
    for n in 1..=b_max {
        mus[n] = kaiser_bessel_moment(beta, n + 1);
    }

    let mut cur = vec![0.0f64; b_max + 1];
    let mut pref = vec![0.0f64; b_max + 2];
    cur[0] = t_cut;
    for n in 1..=b_max {
        let scale = t_cut / ((n + 1) as f64);
        pref[0] = 0.0;
        for i in 0..=b_max {
            pref[i + 1] = pref[i] + cur[i] * scale;
        }
        let mut next = vec![0.0f64; b_max + 1];
        for &(d_lo, d_hi, val) in &runs {
            let m_start = n.max(d_lo);
            for m in m_start..=b_max {
                let i_hi = m - d_lo;
                let i_lo = m.saturating_sub(d_hi);
                if i_hi >= i_lo {
                    let s = pref[i_hi + 1] - pref[i_lo];
                    if s != 0.0 {
                        next[m] += val * s;
                    }
                }
            }
        }
        cur = next;
        let factor = 4.0 * mus[n];
        for m in n..=b_max {
            if cur[m] > 0.0 {
                psi[m] += factor * cur[m];
            }
        }
    }
    psi
}

/// Exact un-inflated Volterra weight vector `w_d[d-1]` for `d = 1..=b_max` from finite-range
/// blocks `(r_i, w_i)` and flat tail `w_tail`.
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

/// Airtight inhomogeneous Toeplitz-Volterra ODE penetration bound for an exterior straddling
/// operator penetrating `p` sites into `I_b` (distance `m = b - p` from `V_I`):
///   `V(t, z) = 2 exp(t P(z)) + Q^(p)(z) * int_0^t exp(s P(z)) ds`,
/// where `q_k^(p) = 4 sum_{d = k+1}^{k+p} w_d` accounts for every interior diagonal term `D_{K'}`
/// starting in `[x_0, x_0 + p - 1]` and crossing cut `x_0 + p + k`.
/// Because `v_r(s)` starts at degree `>= 1` for `r >= 1`, `int_0^t v_r(s) ds <= (T / 2) v_r(t)`,
/// giving `2 int_0^T W_phi(t) (int_0^t v_r(s) ds) dt <= (T / 4) psi[r]` for `r >= 1`, while
/// `r = 0` gives the exact closed form `2 int_0^T W_phi(t) (2 t) dt = T^2 mu_2(beta)`.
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

/// Pure elementary closed-form upper bound on the inhomogeneous penetration source term
///   `2 int_0^T (1 - t/T) t [z^m](Q^(p)(z) exp(t P(z))) dt`
/// splitting `exp(t P) = exp(t A) + (exp(t P) - exp(t A))` so large finite ranges and tails
/// are evaluated at `z = 1` (zero `z_0^{R_2}` inside `exp`) while short-range `D^(1)` uses
/// `z_0 > 1` on `exp(t A)`.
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
    // Flat tail q_{tail, k} = 4 p w_tail evaluated at z = 1:
    if w_tail > 0.0 {
        total += (4.0 * p_f * w_tail) * base_z1;
    }
    // Finite-range blocks q_{i, k} <= 4 p w_i for 1 <= k <= r_i - 1:
    for &(r, w) in fin_blocks {
        if w <= 0.0 || r <= 1 {
            continue;
        }
        let q_max = 4.0 * p_f * w;
        // Option 1: direct z = 1 bound on exp(t P(z)): q_max * (2 / p1^2) exp(p1 T)
        let mut best = q_max * base_z1;
        // Option 2: split exp(t P) = exp(t A) + (exp(t P) - exp(t A)) when r < m_dist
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
            // Remainder exp(t P) - exp(t A) at z = 1: <= extra_rate * t * exp(p1 t)
            let rem_z1 = q_max * extra_rate * t_cut * base_z1;
            best = best.min(best_a + rem_z1);
        }
        total += best;
    }
    total
}

/// Elementary closed-form Chernoff-Volterra bound (zero polynomial loops, Lean-ready).
/// Uses `W_phi(t) <= (1/2)(1 - t/T)` and sequential block splitting `exp(A + sum B_i + C)`.
/// If `elementary_only` is true, replaces exact `mu_{m+1}(beta)` by `1 / (m + 2)` and
/// `M_{S,0}` by `T / 2` so that no Bessel function enters the bound.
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

/// Complete all-orders Step-1 BCH remainder bound (`p = 0, 1` exact finite-range + `p >= 2` CK tail).
pub fn step1_single_stage_bch(
    lam: f64,
    k0: f64,
    dk_s1: f64,
    gamma_open: f64,
    cert: &Step1Certificate,
) -> (f64, f64, f64) {
    let l1 = cert.interval_len as f64;
    let l1p = cert.extended_len as f64;
    let kpre = k0 + dk_s1;
    let e1_lin = lam
        * (cert.delta_ltqo_norm * (l1 * k0).exp()
            + 2.0 * cert.boundary_leak_offdiag_norm * (l1p * k0).exp());
    let n_ov_d0 = 2.0 * l1 - 1.0;
    let n_ov_b1 = 2.0 * (l1 + l1p - 1.0);
    let e1_quad = (lam * lam)
        * (0.5 * cert.overlap_v_comm_sum * (l1p * k0).exp()
            + n_ov_d0 * cert.s_op_norm * cert.d0_full_norm * (n_ov_d0 * k0).exp()
            + n_ov_b1
                * cert.s_op_norm
                * cert.boundary_comm_full_norm
                * ((l1 + l1p - 1.0) * k0).exp());
    let r_s1 = 2.0 * (-k0).exp() * lam * cert.s_op_norm * (l1 * kpre).exp() / dk_s1;
    if r_s1 >= 0.99 || !r_s1.is_finite() {
        return (f64::INFINITY, f64::INFINITY, r_s1);
    }
    let v_kpre = (2.0 / 3.0) * (2.0 * kpre).exp();
    let r1_kpre = cert.d0_full_norm * (l1 * kpre).exp()
        + 2.0 * cert.boundary_comm_full_norm * (l1p * kpre).exp();
    let e1_tail = lam * (v_kpre + r1_kpre / 3.0) * (r_s1 * r_s1) / (1.0 - r_s1);
    let alpha_step1 =
        lam * ((l1 - 1.0) * cert.d0_q_block_norm + 2.0 * l1 * cert.boundary_comm_qq_norm)
            / gamma_open;
    (e1_lin + e1_quad + e1_tail, alpha_step1, r_s1)
}

/// Splits the complete Step-1 BCH remainder into its strictly finite-range part `V^(1)_fin`
/// (`p = 0, 1, 2`, max support length `3 L_1 - 1`) and `O(lambda^4)` infinite-range tail `V^(1)_tail`.
pub fn step1_fin_and_tail_bch(
    lam: f64,
    k: f64,
    dk_s1: f64,
    gamma_open: f64,
    cert: &Step1Certificate,
) -> (f64, f64, f64, f64) {
    let l1 = cert.interval_len as f64;
    let l1p = cert.extended_len as f64;
    let kpre = k + dk_s1;
    let e1_lin = lam
        * (cert.delta_ltqo_norm * (l1 * k).exp()
            + 2.0 * cert.boundary_leak_offdiag_norm * (l1p * k).exp());
    let n_ov_d0 = 2.0 * l1 - 1.0;
    let n_ov_b1 = 2.0 * (l1 + l1p - 1.0);
    let e1_quad = (lam * lam)
        * (0.5 * cert.overlap_v_comm_sum * (l1p * k).exp()
            + n_ov_d0 * cert.s_op_norm * cert.d0_full_norm * (n_ov_d0 * k).exp()
            + n_ov_b1
                * cert.s_op_norm
                * cert.boundary_comm_full_norm
                * ((l1 + l1p - 1.0) * k).exp());
    let s2 = cert.s_op_norm * cert.s_op_norm;
    let e1_cubic = (lam * lam * lam)
        * ((4.0 / 3.0) * l1 * cert.s_op_norm * cert.overlap_v_comm_sum * (2.0 * l1 * k).exp()
            + (2.0 / 3.0)
                * (2.0 * l1 - 1.0)
                * (3.0 * l1 - 2.0)
                * s2
                * cert.d0_full_norm
                * ((3.0 * l1 - 2.0) * k).exp()
            + (4.0 / 3.0)
                * (2.0 * l1)
                * (3.0 * l1 - 1.0)
                * s2
                * cert.boundary_comm_full_norm
                * ((3.0 * l1 - 1.0) * k).exp());
    let e_fin = e1_lin + e1_quad + e1_cubic;

    let r_s1 = 2.0 * (-k).exp() * lam * cert.s_op_norm * (l1 * kpre).exp() / dk_s1;
    if r_s1 >= 0.99 || !r_s1.is_finite() {
        return (f64::INFINITY, f64::INFINITY, f64::INFINITY, r_s1);
    }
    let v_kpre = (2.0 / 3.0) * (2.0 * kpre).exp();
    let r1_kpre = cert.d0_full_norm * (l1 * kpre).exp()
        + 2.0 * cert.boundary_comm_full_norm * (l1p * kpre).exp();
    let e_tail = lam * (v_kpre + r1_kpre / 4.0) * (r_s1 * r_s1 * r_s1) / (1.0 - r_s1);
    let alpha_step1 =
        lam * ((l1 - 1.0) * cert.d0_q_block_norm + 2.0 * l1 * cert.boundary_comm_qq_norm)
            / gamma_open;
    (e_fin, e_tail, alpha_step1, r_s1)
}

#[derive(Debug, Clone, Serialize)]
pub struct SingleStageUnconditionalWitness {
    pub label: String,
    pub step1_b: usize,
    pub step1_len: usize,
    pub gamma_open: f64,
    pub alpha_cap: f64,
    pub gamma_eff: f64,
    pub b_buf: usize,
    pub t_cut: f64,
    pub beta: f64,
    pub kappa_1: f64,
    pub kappa_inf: f64,
    pub rho: f64,
    pub tau: f64,
    pub eta_spec: f64,
    pub eta_ltqo: f64,
    pub eta_lr_bare: f64,
    pub eta_dress_volterra: f64,
    pub eta_ext: f64,
    pub eta_tot: f64,
    pub m_s: f64,
    pub r_1: f64,
    pub alpha_tot: f64,
    pub lambda_star: f64,
    pub gain_vs_gaussian_baseline: f64,
    pub certified_gap_at_star: f64,
    pub neg_ctrl_lambda: f64,
    pub neg_ctrl_fails: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct TwoStageUnconditionalWitness {
    pub label: String,
    pub method: String,
    pub step1_b: usize,
    pub step1_len: usize,
    pub gamma_open: f64,
    pub alpha_cap: f64,
    pub t_pre: f64,
    pub b_pre: usize,
    pub r2_range: usize,
    pub k_pre: f64,
    pub eta_pre_at_k1: f64,
    pub eta_pre_at_kpre: f64,
    pub r_pre: f64,
    pub alpha_pre: f64,
    pub e_start_at_star: f64,
    pub t_all: f64,
    pub b_all: usize,
    pub k_1: f64,
    pub k_inf: f64,
    pub rho: f64,
    pub tau: f64,
    pub eta_bare_all: f64,
    pub eta_dress_all: f64,
    pub eta_ext_all: f64,
    pub eta_tot_all: f64,
    pub r_1_all: f64,
    pub alpha_tot: f64,
    pub lambda_star: f64,
    pub gain_vs_gaussian_baseline: f64,
    pub certified_gap_at_star: f64,
    pub neg_ctrl_lambda: f64,
    pub neg_ctrl_fails: bool,
}

const GAUSSIAN_BASELINE_LAMBDA: f64 = 3.697e-7;

/// Single-stage unconditional Kaiser-Bessel + exact Volterra optimizer with airtight
/// shifted-penetration exterior straddling for `D^(1)`.
pub fn optimize_single_stage_exact_volterra(
    label: &str,
    gamma_open: f64,
    delta_pbc: f64,
    step1: &Step1Certificate,
) -> SingleStageUnconditionalWitness {
    let mut best: Option<SingleStageUnconditionalWitness> = None;
    let l1 = step1.interval_len;

    for &alpha_cap in &[0.05f64, 0.12] {
        let gamma_eff = (1.0 - alpha_cap) * gamma_open;
        for &t_cut in &[4.5f64, 5.0, 5.5] {
            let beta = gamma_eff * t_cut;
            let eta_spec_raw = beta / beta.sinh();
            if eta_spec_raw >= 0.78 {
                continue;
            }
            let b_min = ((5.0 * t_cut).ceil() as usize).max(l1 + 6);
            let b_max = (b_min + 14).min(46);
            for b_buf in (b_min..=b_max).step_by(2) {
                let eta_ltqo_raw =
                    sharp_super_ltqo_prefactor(b_buf) * 9.0f64.powi(-(b_buf as i32));
                let bare_k0 = exact_volterra_all_distances(
                    b_buf,
                    1.0,
                    &vec![0.0; b_buf],
                    t_cut,
                    beta,
                )[b_buf];
                if eta_spec_raw + eta_ltqo_raw + bare_k0 >= 0.80 {
                    continue;
                }
                for &k1 in &[0.001f64, 0.002, 0.004] {
                    let e2k1b = (2.0 * k1 * (b_buf as f64)).exp();
                    let eta_bare = e2k1b * (eta_spec_raw + eta_ltqo_raw)
                        + (k1 * ((2 * b_buf + 1) as f64)).exp() * bare_k0;
                    if eta_bare >= 0.84 {
                        continue;
                    }
                    let kinf = 0.25 * k1;
                    for &rho_margin in &[0.10f64, 0.14] {
                        let rho = (eta_bare + rho_margin).min(0.92);
                        if rho <= eta_bare + 0.01 {
                            continue;
                        }
                        let tau = 0.5 * (rho + 1.0);
                        let dk1 = (1.0 - tau) * (k1 - kinf);
                        let m_s0 = t_cut * bessel_i1(beta) / beta.sinh();
                        let m_s = m_s0 * e2k1b;
                        let b_diag = 2.0 * e2k1b;

                        let eval_lam = |lam: f64| -> (bool, f64, f64, f64, f64, f64) {
                            let (e1, alpha_s1, _) =
                                step1_single_stage_bch(lam, k1, 0.12, gamma_open, step1);
                            if !e1.is_finite() {
                                return (false, f64::INFINITY, f64::INFINITY, 0.0, 0.0, 0.0);
                            }
                            let w_ge2 = 2.0 * (-2.0 * kinf).exp() * e1 / (1.0 - rho);
                            let fin_d1 = [
                                (l1 - 1, lam * step1.d0_q_block_norm),
                                (l1, lam * 2.0 * step1.boundary_comm_qq_norm),
                            ];
                            let w_d0 = volterra_base_weights(b_buf, &fin_d1, w_ge2);
                            let psi0 = exact_volterra_all_distances(b_buf, 1.0, &w_d0, t_cut, beta);
                            let dress_raw = (psi0[b_buf] - bare_k0).max(0.0);
                            let eta_dress = (k1 * ((2 * b_buf + 1) as f64)).exp() * dress_raw;

                            // Airtight inhomogeneous Toeplitz-Volterra ODE for D^(1) exterior straddling:
                            let mut eta_ext_d1 = 0.0f64;
                            for p in 0..=(l1 - 1) {
                                let dist = b_buf - p;
                                let psi_p = inhomogeneous_penetration_exact(
                                    dist, p, &psi0, &fin_d1, w_ge2, t_cut, beta,
                                );
                                let fac = (4.0 * m_s0).min(psi_p);
                                if p <= l1 - 2 {
                                    let wt = (k1 * ((2 * b_buf + l1 - 1 - p) as f64)).exp();
                                    eta_ext_d1 += lam * step1.d0_q_block_norm * wt * fac;
                                }
                                let wt_b = (k1 * ((2 * b_buf + l1 - p) as f64)).exp();
                                eta_ext_d1 += lam * (2.0 * step1.boundary_comm_qq_norm) * wt_b * fac;
                            }
                            let eta_ext_ge2 = 4.0
                                * (-kinf).exp()
                                * m_s
                                * ((b_diag * e1)
                                    / (std::f64::consts::E * dk1 * (1.0 - rho / tau)));
                            let eta_ext = eta_ext_d1 + eta_ext_ge2;
                            let eta_tot = eta_bare + eta_dress + eta_ext;
                            if eta_tot >= rho {
                                return (false, f64::INFINITY, f64::INFINITY, eta_dress, eta_ext, eta_tot);
                            }
                            let c_bch = 1.0 + e2k1b + 0.5 * eta_tot;
                            let r1 = (2.0 * (-kinf).exp() * m_s * e1) / dk1;
                            if r1 >= 0.5 || !r1.is_finite() {
                                return (false, r1, f64::INFINITY, eta_dress, eta_ext, eta_tot);
                            }
                            let lhs = eta_tot + (c_bch * r1) / (1.0 - r1);
                            let rel_fac =
                                (-kinf).exp() / (std::f64::consts::E * kinf * gamma_open);
                            let alpha_tot = alpha_s1
                                + rel_fac * b_diag * (1.0 + (c_bch * r1) / (1.0 - r1)) * e1
                                    / (1.0 - rho);
                            (lhs <= rho && alpha_tot <= alpha_cap, r1, alpha_tot, eta_dress, eta_ext, eta_tot)
                        };

                        let (mut lo, mut hi) = (0.0f64, 5e-3f64);
                        for _ in 0..38 {
                            let mid = 0.5 * (lo + hi);
                            if eval_lam(mid).0 {
                                lo = mid;
                            } else {
                                hi = mid;
                            }
                        }
                        let (ok_lo, r1_lo, alpha_lo, ed_lo, ee_lo, et_lo) = eval_lam(lo);
                        if ok_lo && best.as_ref().map_or(true, |b| lo > b.lambda_star) {
                            let neg_lam = lo * 1.15 + 1e-8;
                            let neg_ok = eval_lam(neg_lam).0;
                            best = Some(SingleStageUnconditionalWitness {
                                label: label.to_string(),
                                step1_b: step1.buffer_b,
                                step1_len: l1,
                                gamma_open,
                                alpha_cap,
                                gamma_eff,
                                b_buf,
                                t_cut,
                                beta,
                                kappa_1: k1,
                                kappa_inf: kinf,
                                rho,
                                tau,
                                eta_spec: e2k1b * eta_spec_raw,
                                eta_ltqo: e2k1b * eta_ltqo_raw,
                                eta_lr_bare: (k1 * ((2 * b_buf + 1) as f64)).exp() * bare_k0,
                                eta_dress_volterra: ed_lo,
                                eta_ext: ee_lo,
                                eta_tot: et_lo,
                                m_s,
                                r_1: r1_lo,
                                alpha_tot: alpha_lo,
                                lambda_star: lo,
                                gain_vs_gaussian_baseline: lo / GAUSSIAN_BASELINE_LAMBDA,
                                certified_gap_at_star: (1.0 - alpha_lo) * delta_pbc,
                                neg_ctrl_lambda: neg_lam,
                                neg_ctrl_fails: !neg_ok,
                            });
                        }
                    }
                }
            }
        }
    }
    best.expect("Single-stage exact Volterra optimization must succeed")
}

/// Evaluates a two-stage unconditional candidate with airtight shifted-penetration exterior
/// straddling and exact `eta_pre(k_pre)` inside `C_{BCH, pre}`.
#[allow(clippy::too_many_arguments)]
pub fn eval_two_stage_candidate(
    lam: f64,
    gamma_open: f64,
    alpha_cap: f64,
    t_pre: f64,
    b_pre: usize,
    k_pre: f64,
    t_all: f64,
    b_all: usize,
    k1: f64,
    kinf: f64,
    rho: f64,
    cert: &Step1Certificate,
    use_chernoff_closed_form: bool,
    elementary_only: bool,
) -> (bool, TwoStageEvalDetails) {
    let l1 = cert.interval_len;
    let r_fin = 3 * l1 - 1;
    let r2_range = r_fin + 2 * b_pre;
    let dk_s1 = 1.0 / (l1 as f64);
    let gamma_eff = (1.0 - alpha_cap) * gamma_open;
    let beta_pre = gamma_eff * t_pre;
    let beta_all = gamma_eff * t_all;
    let eta_spec_pre = beta_pre / beta_pre.sinh();
    let eta_spec_all = beta_all / beta_all.sinh();
    let eta_ltqo_pre = sharp_super_ltqo_prefactor(b_pre) * 9.0f64.powi(-(b_pre as i32));
    let eta_ltqo_all = sharp_super_ltqo_prefactor(b_all) * 9.0f64.powi(-(b_all as i32));
    let m_s0_pre = if elementary_only {
        0.5 * t_pre
    } else {
        t_pre * bessel_i1(beta_pre) / beta_pre.sinh()
    };
    let m_s0_all = if elementary_only {
        0.5 * t_all
    } else {
        t_all * bessel_i1(beta_all) / beta_all.sinh()
    };

    let (e_fin_kpre, e_tail_kpre, alpha_s1, _) =
        step1_fin_and_tail_bch(lam, k_pre, dk_s1, gamma_open, cert);
    let (e_fin_k1, _, _, _) = step1_fin_and_tail_bch(lam, k1, dk_s1, gamma_open, cert);
    if !e_fin_kpre.is_finite() || !e_tail_kpre.is_finite() {
        return (false, TwoStageEvalDetails::invalid());
    }

    let dk_pre = k_pre - k1;
    let e2kpre_bpre = (2.0 * k_pre * (b_pre as f64)).exp();
    let m_s_pre = m_s0_pre * e2kpre_bpre;
    let fin_d1 = [
        (l1 - 1, lam * cert.d0_q_block_norm),
        (l1, lam * 2.0 * cert.boundary_comm_qq_norm),
    ];

    // Stage 1 Volterra boundary + airtight inhomogeneous ODE exterior straddling:
    let d1_strad_sum = lam
        * (((l1 - 1) as f64) * cert.d0_q_block_norm
            + (2 * l1) as f64 * cert.boundary_comm_qq_norm);
    let (psi_pre_b, eta_ext_pre_k1, eta_ext_pre_kpre) = if use_chernoff_closed_form {
        let (bp, dp) = chernoff_volterra_both_sides(
            b_pre,
            1.0,
            &fin_d1,
            0.0,
            t_pre,
            beta_pre,
            elementary_only,
        );
        let dist_ext = b_pre - (l1 - 1);
        let (be, de) = chernoff_volterra_both_sides(
            dist_ext,
            1.0,
            &fin_d1,
            0.0,
            t_pre,
            beta_pre,
            elementary_only,
        );
        let src_e =
            chernoff_inhomogeneous_source_bound(dist_ext, l1 - 1, 1.0, &fin_d1, 0.0, t_pre);
        let fac_ext = (4.0 * m_s0_pre).min(be + de + src_e);
        (
            bp + dp,
            d1_strad_sum * (k1 * ((2 * b_pre + l1) as f64)).exp() * fac_ext,
            d1_strad_sum * (k_pre * ((2 * b_pre + l1) as f64)).exp() * fac_ext,
        )
    } else {
        let w_pre0 = volterra_base_weights(b_pre, &fin_d1, 0.0);
        let psi_pre = exact_volterra_all_distances(b_pre, 1.0, &w_pre0, t_pre, beta_pre);
        let mut ext_k1 = 0.0f64;
        let mut ext_kpre = 0.0f64;
        for p in 0..=(l1 - 1) {
            let dist = b_pre - p;
            let psi_p =
                inhomogeneous_penetration_exact(dist, p, &psi_pre, &fin_d1, 0.0, t_pre, beta_pre);
            let fac = (4.0 * m_s0_pre).min(psi_p);
            if p <= l1 - 2 {
                let wt1 = (k1 * ((2 * b_pre + l1 - 1 - p) as f64)).exp();
                let wtp = (k_pre * ((2 * b_pre + l1 - 1 - p) as f64)).exp();
                ext_k1 += lam * cert.d0_q_block_norm * wt1 * fac;
                ext_kpre += lam * cert.d0_q_block_norm * wtp * fac;
            }
            let wt1_b = (k1 * ((2 * b_pre + l1 - p) as f64)).exp();
            let wtp_b = (k_pre * ((2 * b_pre + l1 - p) as f64)).exp();
            ext_k1 += lam * (2.0 * cert.boundary_comm_qq_norm) * wt1_b * fac;
            ext_kpre += lam * (2.0 * cert.boundary_comm_qq_norm) * wtp_b * fac;
        }
        (psi_pre[b_pre], ext_k1, ext_kpre)
    };

    // Compute eta_pre BOTH at k1 (for p=0 linear remainder in ||.||_{k1})
    // AND at k_pre (for p>=1 BCH remainder inside C_{BCH,pre} in ||.||_{k_pre})!
    let eta_pre_k1 = (2.0 * k1 * (b_pre as f64)).exp() * (eta_spec_pre + eta_ltqo_pre)
        + (k1 * ((2 * b_pre + 1) as f64)).exp() * psi_pre_b
        + eta_ext_pre_k1;
    let eta_pre_kpre = e2kpre_bpre * (eta_spec_pre + eta_ltqo_pre)
        + (k_pre * ((2 * b_pre + 1) as f64)).exp() * psi_pre_b
        + eta_ext_pre_kpre;

    let r_pre = (2.0 * (-k1).exp() * m_s_pre * e_fin_kpre) / dk_pre;
    if r_pre >= 0.49 || !r_pre.is_finite() {
        return (false, TwoStageEvalDetails::invalid());
    }
    let c_bch_pre = 1.0 + e2kpre_bpre + 0.5 * eta_pre_kpre;
    let e_start = eta_pre_k1 * e_fin_k1
        + (c_bch_pre * r_pre / (1.0 - r_pre)) * e_fin_kpre
        + e_tail_kpre / (1.0 - r_pre);

    let d2_op_sum = 2.0 * (-2.0 * k_pre).exp() * e_fin_kpre;
    let alpha_pre = ((r2_range - 1) as f64) * d2_op_sum / gamma_open;

    // Stage 2 (All-Scales j >= 1) Volterra with D^(1) + D^(2) + D^(>=3)
    let tau = rho.sqrt();
    let dk1 = (1.0 - tau) * (k1 - kinf);
    let e2k1b = (2.0 * k1 * (b_all as f64)).exp();
    let m_s_all = m_s0_all * e2k1b;
    let b_diag_all = 2.0 * e2k1b;
    let w_ge3 = 2.0 * (-2.0 * kinf).exp() * e_start / (1.0 - rho);
    let fin_d12 = [
        (l1 - 1, lam * cert.d0_q_block_norm),
        (l1, lam * 2.0 * cert.boundary_comm_qq_norm),
        (r2_range - 1, d2_op_sum),
    ];

    let (bare_all_k0, dress_raw, eta_ext_d12) = if use_chernoff_closed_form {
        let (ba, da) = chernoff_volterra_both_sides(
            b_all,
            1.0,
            &fin_d12,
            w_ge3,
            t_all,
            beta_all,
            elementary_only,
        );
        let dist_ext = b_all - (l1 - 1);
        let (be1, de1) = chernoff_volterra_both_sides(
            dist_ext,
            1.0,
            &fin_d12,
            w_ge3,
            t_all,
            beta_all,
            elementary_only,
        );
        let src_e1 = chernoff_inhomogeneous_source_bound(
            dist_ext,
            l1 - 1,
            1.0,
            &fin_d12,
            w_ge3,
            t_all,
        );
        let fac_ext_d1 = (4.0 * m_s0_all).min(be1 + de1 + src_e1);
        let ext_d12 = d1_strad_sum * (k1 * ((2 * b_all + l1) as f64)).exp() * fac_ext_d1
            + ((r2_range - 1) as f64)
                * d2_op_sum
                * (k1 * ((2 * b_all + r2_range - 1) as f64)).exp()
                * (4.0 * m_s0_all);
        (ba, da, ext_d12)
    } else {
        let bare0 = bare_volterra_kb(b_all, 1.0, t_all, beta_all);
        let w_all0 = volterra_base_weights(b_all, &fin_d12, w_ge3);
        let psi_all = exact_volterra_all_distances(b_all, 1.0, &w_all0, t_all, beta_all);
        let mut ext_d12 = 0.0f64;
        for p in 0..=(l1 - 1) {
            let dist = b_all - p;
            let psi_p = inhomogeneous_penetration_exact(
                dist, p, &psi_all, &fin_d12, w_ge3, t_all, beta_all,
            );
            let fac = (4.0 * m_s0_all).min(psi_p);
            if p <= l1 - 2 {
                let wt = (k1 * ((2 * b_all + l1 - 1 - p) as f64)).exp();
                ext_d12 += lam * cert.d0_q_block_norm * wt * fac;
            }
            let wt_b = (k1 * ((2 * b_all + l1 - p) as f64)).exp();
            ext_d12 += lam * (2.0 * cert.boundary_comm_qq_norm) * wt_b * fac;
        }
        // D^(2) exterior straddling: exact inhomogeneous ODE bound capped at 4 M_{S,0}
        for p in 0..=(r2_range - 2) {
            let dist = b_all - p;
            let psi_p = inhomogeneous_penetration_exact(
                dist, p, &psi_all, &fin_d12, w_ge3, t_all, beta_all,
            );
            let fac = (4.0 * m_s0_all).min(psi_p);
            let wt = (k1 * ((2 * b_all + r2_range - 1 - p) as f64)).exp();
            ext_d12 += d2_op_sum * wt * fac;
        }
        (bare0, (psi_all[b_all] - bare0).max(0.0), ext_d12)
    };

    let eta_bare_all = e2k1b * (eta_spec_all + eta_ltqo_all)
        + (k1 * ((2 * b_all + 1) as f64)).exp() * bare_all_k0;
    let eta_dress_all = (k1 * ((2 * b_all + 1) as f64)).exp() * dress_raw;

    let eta_ext_ge3 = 4.0
        * (-kinf).exp()
        * m_s_all
        * ((b_diag_all * e_start) / (std::f64::consts::E * dk1 * (1.0 - rho / tau)));
    let eta_ext_all = eta_ext_d12 + eta_ext_ge3;
    let eta_tot_all = eta_bare_all + eta_dress_all + eta_ext_all;

    let c_bch_all = 1.0 + e2k1b + 0.5 * eta_tot_all;
    let r1_all = (2.0 * (-kinf).exp() * m_s_all * e_start) / dk1;
    if eta_tot_all >= rho || r1_all >= 0.5 || !r1_all.is_finite() {
        return (
            false,
            TwoStageEvalDetails {
                r2_range,
                eta_pre_k1,
                eta_pre_kpre,
                r_pre,
                alpha_pre,
                e_start,
                eta_bare_all,
                eta_dress_all,
                eta_ext_all,
                eta_tot_all,
                r1_all,
                alpha_tot: f64::INFINITY,
            },
        );
    }

    let lhs = eta_tot_all + (c_bch_all * r1_all) / (1.0 - r1_all);
    let rel_fac = (-kinf).exp() / (std::f64::consts::E * kinf * gamma_open);
    let alpha_tot = alpha_s1
        + alpha_pre
        + rel_fac * b_diag_all * (1.0 + (c_bch_all * r1_all) / (1.0 - r1_all)) * e_start
            / (1.0 - rho);
    let ok = lhs <= rho && alpha_tot <= alpha_cap;
    (
        ok,
        TwoStageEvalDetails {
            r2_range,
            eta_pre_k1,
            eta_pre_kpre,
            r_pre,
            alpha_pre,
            e_start,
            eta_bare_all,
            eta_dress_all,
            eta_ext_all,
            eta_tot_all,
            r1_all,
            alpha_tot,
        },
    )
}

#[derive(Debug, Clone)]
pub struct TwoStageEvalDetails {
    pub r2_range: usize,
    pub eta_pre_k1: f64,
    pub eta_pre_kpre: f64,
    pub r_pre: f64,
    pub alpha_pre: f64,
    pub e_start: f64,
    pub eta_bare_all: f64,
    pub eta_dress_all: f64,
    pub eta_ext_all: f64,
    pub eta_tot_all: f64,
    pub r1_all: f64,
    pub alpha_tot: f64,
}

impl TwoStageEvalDetails {
    fn invalid() -> Self {
        Self {
            r2_range: 0,
            eta_pre_k1: f64::INFINITY,
            eta_pre_kpre: f64::INFINITY,
            r_pre: f64::INFINITY,
            alpha_pre: f64::INFINITY,
            e_start: f64::INFINITY,
            eta_bare_all: f64::INFINITY,
            eta_dress_all: f64::INFINITY,
            eta_ext_all: f64::INFINITY,
            eta_tot_all: f64::INFINITY,
            r1_all: f64::INFINITY,
            alpha_tot: f64::INFINITY,
        }
    }
}

/// Optimizes two-stage unconditional stability radius using either exact Volterra or
/// closed-form Chernoff-Volterra.
pub fn optimize_two_stage_unconditional(
    label: &str,
    gamma_open: f64,
    delta_pbc: f64,
    cert: &Step1Certificate,
    use_chernoff_closed_form: bool,
    elementary_only: bool,
    smoke: bool,
) -> TwoStageUnconditionalWitness {
    let mut best: Option<TwoStageUnconditionalWitness> = None;
    let l1 = cert.interval_len;
    let r_fin = 3 * l1 - 1;

    let t_pre_grid: &[f64] = if smoke {
        &[16.0]
    } else if use_chernoff_closed_form {
        &[14.0, 16.0, 18.0, 20.0]
    } else {
        &[14.0, 16.0, 17.0, 18.0]
    };
    let t_all_grid: &[f64] = if smoke {
        &[5.5]
    } else if use_chernoff_closed_form {
        &[5.0, 5.5, 6.0]
    } else {
        &[5.5, 6.0, 6.5]
    };
    let k1_grid: &[f64] = if smoke {
        &[0.0003]
    } else {
        &[0.0002, 0.0003, 0.0004]
    };
    let kpre_grid: &[f64] = if smoke {
        &[0.002]
    } else {
        &[0.002, 0.004]
    };
    let rho_margins: &[f64] = if smoke { &[0.12] } else { &[0.12, 0.16] };
    let bisection_steps = if smoke { 22 } else { 32 };

    for &alpha_cap in &[0.05f64] {
        let gamma_eff = (1.0 - alpha_cap) * gamma_open;
        for &t_pre in t_pre_grid {
            let b_pre = ((5.7 * t_pre).ceil() as usize) + l1 + 2;
            let r2_range = r_fin + 2 * b_pre;
            for &t_all in t_all_grid {
                let beta_all = gamma_eff * t_all;
                let eta_spec_all = beta_all / beta_all.sinh();
                if eta_spec_all >= 0.78 {
                    continue;
                }
                let b_all = r2_range + ((5.6 * t_all).ceil() as usize);
                for &k1 in k1_grid {
                    let e2k1b = (2.0 * k1 * (b_all as f64)).exp();
                    let eta_bare_est = e2k1b * eta_spec_all;
                    if eta_bare_est >= 0.80 {
                        continue;
                    }
                    let kinf = 0.25 * k1;
                    for &rm in rho_margins {
                    let rho = (eta_bare_est + rm).min(0.90);
                    for &k_pre in kpre_grid {
                        if k_pre <= k1 * 1.5 || (2.0 * k_pre * (b_pre as f64)).exp() > 15.0 {
                            continue;
                        }
                        let (mut lo, mut hi) = (0.0f64, 5e-3f64);
                        for _ in 0..bisection_steps {
                            let mid = 0.5 * (lo + hi);
                            if eval_two_stage_candidate(
                                mid,
                                gamma_open,
                                alpha_cap,
                                t_pre,
                                b_pre,
                                k_pre,
                                t_all,
                                b_all,
                                k1,
                                kinf,
                                rho,
                                cert,
                                use_chernoff_closed_form,
                                elementary_only,
                            )
                            .0
                            {
                                lo = mid;
                            } else {
                                hi = mid;
                            }
                        }
                        let (ok, det) = eval_two_stage_candidate(
                            lo,
                            gamma_open,
                            alpha_cap,
                            t_pre,
                            b_pre,
                            k_pre,
                            t_all,
                            b_all,
                            k1,
                            kinf,
                            rho,
                            cert,
                            use_chernoff_closed_form,
                            elementary_only,
                        );
                        if ok && best.as_ref().map_or(true, |b| lo > b.lambda_star) {
                            let neg_lam = lo * 1.15 + 1e-8;
                            let neg_ok = eval_two_stage_candidate(
                                neg_lam,
                                gamma_open,
                                alpha_cap,
                                t_pre,
                                b_pre,
                                k_pre,
                                t_all,
                                b_all,
                                k1,
                                kinf,
                                rho,
                                cert,
                                use_chernoff_closed_form,
                                elementary_only,
                            )
                            .0;
                            let method = if !use_chernoff_closed_form {
                                "two_stage_exact_volterra"
                            } else if elementary_only {
                                "two_stage_elementary_chernoff_lean_match"
                            } else {
                                "two_stage_chernoff_volterra"
                            };
                            best = Some(TwoStageUnconditionalWitness {
                                label: label.to_string(),
                                method: method.to_string(),
                                step1_b: cert.buffer_b,
                                step1_len: l1,
                                gamma_open,
                                alpha_cap,
                                t_pre,
                                b_pre,
                                r2_range: det.r2_range,
                                k_pre,
                                eta_pre_at_k1: det.eta_pre_k1,
                                eta_pre_at_kpre: det.eta_pre_kpre,
                                r_pre: det.r_pre,
                                alpha_pre: det.alpha_pre,
                                e_start_at_star: det.e_start,
                                t_all,
                                b_all,
                                k_1: k1,
                                k_inf: kinf,
                                rho,
                                tau: rho.sqrt(),
                                eta_bare_all: det.eta_bare_all,
                                eta_dress_all: det.eta_dress_all,
                                eta_ext_all: det.eta_ext_all,
                                eta_tot_all: det.eta_tot_all,
                                r_1_all: det.r1_all,
                                alpha_tot: det.alpha_tot,
                                lambda_star: lo,
                                gain_vs_gaussian_baseline: lo / GAUSSIAN_BASELINE_LAMBDA,
                                certified_gap_at_star: (1.0 - det.alpha_tot) * delta_pbc,
                                neg_ctrl_lambda: neg_lam,
                                neg_ctrl_fails: !neg_ok,
                            });
                        }
                    }
                    }
                }
            }
        }
    }
    best.expect("Two-stage unconditional optimization must succeed")
}
