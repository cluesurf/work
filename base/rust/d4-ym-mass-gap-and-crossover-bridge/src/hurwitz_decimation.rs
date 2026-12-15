use std::f64::consts::PI;

use num_complex::Complex64;
use serde::Serialize;

use crate::d4_rp::clean_zero;

#[derive(Debug, Clone, Serialize)]
pub struct Su2DecimationRow {
    pub lattice: String,
    pub r_power: usize,
    pub n_decimation: usize,
    pub beta_zero: f64,
    pub analytic_asymptotic_delta_beta: f64,
    pub measured_hk_delta_beta: f64,
    pub hk_delta_beta_per_ln_b: f64,
    pub wilson_steps_to_u1_below_005: Option<usize>,
    pub wilson_steps_to_kp_basin: Option<usize>,
    pub min_character_along_flow: f64,
    pub tail_truncation_u_max: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Su3DecimationRow {
    pub lattice: String,
    pub r_power: usize,
    pub beta_zero: f64,
    pub analytic_asymptotic_delta_beta: f64,
    pub measured_hk_delta_beta: f64,
    pub hk_delta_beta_per_ln_b: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct U1ControlRow {
    pub beta_zero: f64,
    pub d4_delta_beta: f64,
    pub z4_delta_beta: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MixedFlowRow {
    pub lattice: String,
    pub beta_fundamental: f64,
    pub beta_adjoint: f64,
    pub steps_to_strong_coupling: Option<usize>,
    pub final_u_half: f64,
    pub final_u_one: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HurwitzDecimationAudit {
    pub su2_rows: Vec<Su2DecimationRow>,
    pub su3_rows: Vec<Su3DecimationRow>,
    pub u1_control_rows: Vec<U1ControlRow>,
    pub mixed_action_rows: Vec<MixedFlowRow>,
    pub all_integer_steps_nonnegative: bool,
}

/// Exact zero-cancellation `SU(2)` Clebsch-Gordan squaring of normalized character ratios `u_m`.
pub fn exact_cg_square(us: &[f64]) -> (Vec<f64>, f64) {
    let m_max = us.len() - 1;
    let mut out = vec![0.0_f64; m_max + 1];
    for m1 in 0..=m_max {
        let u1 = us[m1];
        if u1 == 0.0 {
            continue;
        }
        let w1 = ((m1 + 1) as f64) * u1;
        for m2 in 0..=m_max {
            let u2 = us[m2];
            if u2 == 0.0 {
                continue;
            }
            let prod = w1 * ((m2 + 1) as f64) * u2;
            let lo = m1.abs_diff(m2);
            let hi = m_max.min(m1 + m2);
            let mut m = lo;
            while m <= hi {
                out[m] += prod;
                m += 2;
            }
        }
    }
    let c0 = out[0];
    let normalized = (0..=m_max)
        .map(|m| out[m] / (((m + 1) as f64) * c0))
        .collect();
    (normalized, c0.ln())
}

pub fn su2_exact_cg_step(us: &[f64], r_power: usize, n_decimation: usize) -> (Vec<f64>, f64) {
    let (u_bm, log_bm) = match r_power {
        1 => (us.to_vec(), 0.0),
        2 => exact_cg_square(us),
        4 => {
            let (u_tmp, log1) = exact_cg_square(us);
            let (u_sq, log2) = exact_cg_square(&u_tmp);
            (u_sq, 2.0 * log1 + log2)
        }
        _ => panic!("r_power must be 1, 2, or 4"),
    };
    let u_dec = u_bm
        .into_iter()
        .map(|u| u.powi(n_decimation as i32))
        .collect();
    (u_dec, (n_decimation as f64) * log_bm)
}

/// Exact `SU(2)` Wilson character ratios `u_m(beta) = I_{m+1}(beta) / I_1(beta)` via Miller's
/// backward recurrence.
pub fn wilson_u_exact(beta: f64, m_max: usize) -> Vec<f64> {
    let k_top = (m_max + 80).max((beta * 3.0) as usize + 100);
    let mut vals = vec![0.0_f64; k_top + 2];
    vals[k_top] = 1e-200;
    for k in (1..=k_top).rev() {
        vals[k - 1] = (2.0 * (k as f64) / beta) * vals[k] + vals[k + 1];
        if vals[k - 1] > 1e200 {
            for slot in vals.iter_mut().take(k_top + 2).skip(k - 1) {
                *slot *= 1e-200;
            }
        }
    }
    let i1 = vals[1];
    (0..=m_max).map(|m| vals[m + 1] / i1).collect()
}

pub fn hk_u_exact(beta_hk: f64, m_max: usize) -> Vec<f64> {
    (0..=m_max)
        .map(|m| (-((m * (m + 2)) as f64) / (2.0 * beta_hk)).exp())
        .collect()
}

fn beta_hk_from_u1(u1: f64) -> f64 {
    if u1 <= 0.0 {
        0.0
    } else {
        -3.0 / (2.0 * u1.ln())
    }
}

fn u1_hk_step(beta0: f64, r_power: usize, n_decimation: usize, m_max: i32) -> f64 {
    let size = (2 * m_max + 1) as usize;
    let offset = m_max;
    let mut c = vec![0.0_f64; size];
    for m in -m_max..=m_max {
        c[(m + offset) as usize] = (-((m * m) as f64) / (2.0 * beta0)).exp();
    }
    let sq_u1 = |a: &[f64]| -> Vec<f64> {
        let mut out = vec![0.0_f64; size];
        for m in -m_max..=m_max {
            let mut s = 0.0_f64;
            for k in -m_max..=m_max {
                let d = m - k;
                if d >= -m_max && d <= m_max {
                    s += a[(k + offset) as usize] * a[(d + offset) as usize];
                }
            }
            out[(m + offset) as usize] = s;
        }
        let c0 = out[offset as usize];
        out.into_iter().map(|v| v / c0).collect()
    };
    let c_bm = if r_power == 2 {
        sq_u1(&c)
    } else {
        sq_u1(&sq_u1(&c))
    };
    let u1_new = c_bm[(1 + offset) as usize].powi(n_decimation as i32);
    let b1 = -1.0 / (2.0 * u1_new.ln());
    beta0 - b1
}

fn su3_chi_real(p: usize, q: usize, t1: f64, t2: f64) -> f64 {
    let t3 = -(t1 + t2);
    let ts = [t1, t2, t3];
    let det3 = |a1: f64, a2: f64, a3: f64| -> Complex64 {
        let row = |a: f64| -> [Complex64; 3] {
            [
                Complex64::new((a * ts[0]).cos(), (a * ts[0]).sin()),
                Complex64::new((a * ts[1]).cos(), (a * ts[1]).sin()),
                Complex64::new((a * ts[2]).cos(), (a * ts[2]).sin()),
            ]
        };
        let r0 = row(a1);
        let r1 = row(a2);
        let r2 = row(a3);
        r0[0] * (r1[1] * r2[2] - r1[2] * r2[1]) - r0[1] * (r1[0] * r2[2] - r1[2] * r2[0])
            + r0[2] * (r1[0] * r2[1] - r1[1] * r2[0])
    };
    let den = det3(2.0, 1.0, 0.0);
    if den.norm() < 1e-12 {
        return ((p + 1) * (q + 1) * (p + q + 2)) as f64 / 2.0;
    }
    let l1 = (p + q + 2) as f64;
    let l2 = (q + 1) as f64;
    (det3(l1, l2, 0.0) / den).re
}

fn project_su2_mixed(bf: f64, ba: f64, m_max: usize, quad_n: usize) -> Vec<f64> {
    let h = PI / (quad_n as f64);
    let mut thetas = Vec::with_capacity(quad_n);
    let mut sins = Vec::with_capacity(quad_n);
    let mut log_f = Vec::with_capacity(quad_n);
    let mut lmax = f64::NEG_INFINITY;
    for k in 0..quad_n {
        let th = (k as f64 + 0.5) * h;
        let c = th.cos();
        let lf = bf * c + ba * (4.0 * c * c - 1.0) / 3.0;
        lmax = lmax.max(lf);
        thetas.push(th);
        sins.push(th.sin());
        log_f.push(lf);
    }
    let f_sin: Vec<f64> = log_f
        .iter()
        .zip(sins.iter())
        .map(|(&lf, &s)| (lf - lmax).exp() * s)
        .collect();
    let c0 = (2.0 / PI)
        * h
        * f_sin
            .iter()
            .zip(sins.iter())
            .map(|(&fs, &s)| fs * s)
            .sum::<f64>();
    let mut us = Vec::with_capacity(m_max + 1);
    us.push(1.0);
    for m in 1..=m_max {
        let cm = (2.0 / PI)
            * h
            * f_sin
                .iter()
                .zip(thetas.iter())
                .map(|(&fs, &th)| fs * (((m + 1) as f64) * th).sin())
                .sum::<f64>()
            / ((m + 1) as f64);
        us.push(cm / c0);
    }
    us
}

pub fn run_hurwitz_decimation_audit(smoke: bool) -> HurwitzDecimationAudit {
    let mut su2_rows = Vec::new();
    let mut all_nonneg = true;
    let betas_su2: &[f64] = if smoke {
        &[1.0, 2.0, 4.0, 8.0, 16.0, 32.0]
    } else {
        &[1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0]
    };

    for &(lattice, r_pow, n_dec, b_scale) in &[
        ("D4", 2_usize, 2_usize, std::f64::consts::SQRT_2),
        ("Z4", 4_usize, 4_usize, 2.0_f64),
    ] {
        let analytic_limit = ((r_pow - 1) as f64) / (3.0 * (r_pow as f64));
        for &beta0 in betas_su2 {
            let m_max = (((80.0 * (r_pow as f64) * beta0).sqrt() as usize) + 10)
                .max(50)
                .min(140);
            let u_hk = hk_u_exact(beta0, m_max);
            let tail = *u_hk.last().unwrap_or(&0.0);
            let (u_next, _) = su2_exact_cg_step(&u_hk, r_pow, n_dec);
            let b1 = beta_hk_from_u1(u_next[1]);
            let db1 = beta0 - b1;

            let mut k_os = None;
            let mut k_kp = None;
            let mut min_u = 1.0_f64;
            if beta0 <= 32.0 {
                let mut u_w = wilson_u_exact(beta0, m_max);
                for k in 1..=350 {
                    let (u_step, _) = su2_exact_cg_step(&u_w, r_pow, n_dec);
                    u_w = u_step;
                    for &val in &u_w {
                        min_u = min_u.min(val);
                    }
                    if k_os.is_none() && u_w[1] < 0.05 {
                        k_os = Some(k);
                    }
                    if k_kp.is_none() && u_w[1] < 0.00233 {
                        k_kp = Some(k);
                        break;
                    }
                }
            }
            if min_u < 0.0 {
                all_nonneg = false;
            }
            su2_rows.push(Su2DecimationRow {
                lattice: lattice.to_string(),
                r_power: r_pow,
                n_decimation: n_dec,
                beta_zero: clean_zero(beta0),
                analytic_asymptotic_delta_beta: clean_zero(analytic_limit),
                measured_hk_delta_beta: clean_zero(db1),
                hk_delta_beta_per_ln_b: clean_zero(db1 / b_scale.ln()),
                wilson_steps_to_u1_below_005: k_os,
                wilson_steps_to_kp_basin: k_kp,
                min_character_along_flow: clean_zero(min_u),
                tail_truncation_u_max: clean_zero(tail),
            });
        }
    }

    // SU(3) 2D Weyl heat-kernel decimation check.
    let n3 = if smoke { 28 } else { 48 };
    let h3 = 2.0 * PI / (n3 as f64);
    let mut pts3 = Vec::new();
    let denom3 = (n3 * n3) as f64;
    for i in 0..n3 {
        let t1 = -PI + (i as f64 + 0.5) * h3;
        for j in 0..n3 {
            let t2 = -PI + (j as f64 + 0.5) * h3;
            let t3 = -(t1 + t2);
            let d12 = (0.5 * (t1 - t2)).sin();
            let d23 = (0.5 * (t2 - t3)).sin();
            let d31 = (0.5 * (t3 - t1)).sin();
            let w = (64.0 / 6.0) * (d12 * d12 * d23 * d23 * d31 * d31) / denom3;
            if w > 1e-15 {
                let retr = (t1.cos() + t2.cos() + t3.cos()) / 3.0;
                pts3.push((t1, t2, w, retr));
            }
        }
    }

    let betas_su3: &[f64] = if smoke {
        &[8.0, 12.0]
    } else {
        &[8.0, 12.0, 20.0]
    };
    let mut su3_rows = Vec::new();
    for &beta0 in betas_su3 {
        let p_max = if beta0 <= 12.0 { 14 } else { 18 };
        let mut f_vals = vec![0.0_f64; pts3.len()];
        for p in 0..=p_max {
            for q in 0..=(p_max - p) {
                let dim = ((p + 1) * (q + 1) * (p + q + 2) / 2) as f64;
                let c2_3 = (p * p + q * q + p * q + 3 * p + 3 * q) as f64;
                let wt = dim * (-c2_3 / beta0).exp();
                if wt < 1e-15 {
                    continue;
                }
                for (idx, &(t1, t2, _, _)) in pts3.iter().enumerate() {
                    f_vals[idx] += wt * su3_chi_real(p, q, t1, t2);
                }
            }
        }
        let fmax = f_vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        for &(lattice, r_pow, b_scale) in &[
            ("D4", 2_usize, std::f64::consts::SQRT_2),
            ("Z4", 4_usize, 2.0_f64),
        ] {
            let mut c0 = 0.0_f64;
            let mut c10_num = 0.0_f64;
            for (&fv, &(_, _, w, retr)) in f_vals.iter().zip(pts3.iter()) {
                let p_val = (fv / fmax).powi(r_pow as i32);
                c0 += w * p_val;
                c10_num += w * p_val * retr;
            }
            let c10 = c10_num / c0;
            let u10_new = c10.powi(r_pow as i32);
            let b1 = -4.0 / u10_new.ln();
            let analytic = 3.0 * ((r_pow - 1) as f64) / (4.0 * (r_pow as f64));
            let db = beta0 - b1;
            su3_rows.push(Su3DecimationRow {
                lattice: lattice.to_string(),
                r_power: r_pow,
                beta_zero: clean_zero(beta0),
                analytic_asymptotic_delta_beta: clean_zero(analytic),
                measured_hk_delta_beta: clean_zero(db),
                hk_delta_beta_per_ln_b: clean_zero(db / b_scale.ln()),
            });
        }
    }

    // Abelian U(1) negative control (flat S^1 -> Delta beta -> 0 exponentially).
    let u1_control_rows = [1.0_f64, 2.0, 4.0, 8.0]
        .iter()
        .map(|&beta0| U1ControlRow {
            beta_zero: clean_zero(beta0),
            d4_delta_beta: clean_zero(u1_hk_step(beta0, 2, 2, 40)),
            z4_delta_beta: clean_zero(u1_hk_step(beta0, 4, 4, 40)),
        })
        .collect();

    // Mixed (beta_F, beta_A) RG flow steps to strong coupling.
    let mut mixed_action_rows = Vec::new();
    let mix_quad = if smoke { 300 } else { 600 };
    for &(lattice, r_pow, n_dec) in &[("D4", 2_usize, 2_usize), ("Z4", 4_usize, 4_usize)] {
        for &(bf, ba) in &[
            (2.0_f64, 0.0_f64),
            (2.0, 1.0),
            (1.0, 2.0),
            (0.5, 3.0),
            (0.1, 4.0),
            (0.0, 4.0),
        ] {
            let mut u = project_su2_mixed(bf, ba, 70, mix_quad);
            let mut k_os = None;
            for k in 1..=120 {
                let (u_step, _) = su2_exact_cg_step(&u, r_pow, n_dec);
                u = u_step;
                if u[1].abs().max(u[2].abs()) < 0.05 {
                    k_os = Some(k);
                    break;
                }
            }
            mixed_action_rows.push(MixedFlowRow {
                lattice: lattice.to_string(),
                beta_fundamental: clean_zero(bf),
                beta_adjoint: clean_zero(ba),
                steps_to_strong_coupling: k_os,
                final_u_half: clean_zero(u[1]),
                final_u_one: clean_zero(u[2]),
            });
        }
    }

    HurwitzDecimationAudit {
        su2_rows,
        su3_rows,
        u1_control_rows,
        mixed_action_rows,
        all_integer_steps_nonnegative: all_nonneg,
    }
}
