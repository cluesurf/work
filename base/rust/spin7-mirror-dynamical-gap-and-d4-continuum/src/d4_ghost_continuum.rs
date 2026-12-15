//! Exact two-pole contour residue decomposition of the `D_4` Wilson propagator versus `T = 256`
//! antiperiodic Fourier transforms, continuum `a = 1/N -> 0` reflection-positivity recovery at
//! `t_min = 1` and fixed physical `tau_0 = 0.25` (Wilson with adaptive `T = max(8N, 128)` and
//! Neuberger overlap with adaptive `T = max(8N, 256)`), and exact `O(a^4)` / coordinate-axis
//! `O(a^6)` massless dispersion rotational isotropy versus `Z^4`.

use std::f64::consts::PI;

use serde::Serialize;

use crate::linalg::{euclidean_gammas, hermitian_eig_jacobi, C64};

fn d4_wilson_ms(p0: f64, q: [f64; 3], r_w: f64, mu: f64) -> (f64, [f64; 4]) {
    let c0 = p0.cos();
    let s0 = p0.sin();
    let c1 = q[0].cos();
    let c2 = q[1].cos();
    let c3 = q[2].cos();
    let s1 = q[0].sin();
    let s2 = q[1].sin();
    let s3 = q[2].sin();
    let c1_avg = (c1 + c2 + c3) / 3.0;
    let c2_avg = (c1 * c2 + c1 * c3 + c2 * c3) / 3.0;
    let m = r_w * (2.0 - c0 * c1_avg - c2_avg) + mu;
    let sv = [
        s0 * c1_avg,
        s1 * (c0 + c2 + c3) / 3.0,
        s2 * (c0 + c1 + c3) / 3.0,
        s3 * (c0 + c1 + c2) / 3.0,
    ];
    (m, sv)
}

fn d4_quad_coeffs(q: [f64; 3], r_w: f64, mu: f64) -> (f64, f64, f64) {
    let c1 = q[0].cos();
    let c2 = q[1].cos();
    let c3 = q[2].cos();
    let s1 = q[0].sin();
    let s2 = q[1].sin();
    let s3 = q[2].sin();
    let c1_avg = (c1 + c2 + c3) / 3.0;
    let c2_avg = (c1 * c2 + c1 * c3 + c2 * c3) / 3.0;
    let m0 = r_w * (2.0 - c2_avg) + mu;
    let a2 = (r_w * r_w - 1.0) * c1_avg * c1_avg + (s1 * s1 + s2 * s2 + s3 * s3) / 9.0;
    let a1 = -2.0 * r_w * m0 * c1_avg
        + (2.0 / 9.0) * (s1 * s1 * (c2 + c3) + s2 * s2 * (c1 + c3) + s3 * s3 * (c1 + c2));
    let a0 = m0 * m0
        + c1_avg * c1_avg
        + (s1 * s1 * (c2 + c3).powi(2)
            + s2 * s2 * (c1 + c3).powi(2)
            + s3 * s3 * (c1 + c2).powi(2))
            / 9.0;
    (a2, a1, a0)
}

fn d4_exact_two_poles(q: [f64; 3], r_w: f64, mu: f64) -> (f64, f64, [C64; 16], [C64; 16]) {
    let (g, _) = euclidean_gammas();
    let (a2, a1, a0) = d4_quad_coeffs(q, r_w, mu);
    let disc = (a1 * a1 - 4.0 * a2 * a0).sqrt();
    // Use the Citardauq form to prevent catastrophic subtractive cancellation when a2 = O(a^2) -> 0.
    let (r_lo, r_hi) = if a1 < 0.0 {
        let hi = (-a1 + disc) / (2.0 * a2);
        let lo = (2.0 * a0) / (-a1 + disc);
        (lo, hi)
    } else {
        let lo = (-a1 - disc) / (2.0 * a2);
        let hi = (2.0 * a0) / (-a1 - disc);
        (lo, hi)
    };
    let (c1_root, c2_root) = if r_lo < r_hi {
        (r_lo, r_hi)
    } else {
        (r_hi, r_lo)
    };
    let e1 = c1_root.acosh();
    let e2 = c2_root.acosh();

    let c1 = q[0].cos();
    let c2 = q[1].cos();
    let c3 = q[2].cos();
    let s1 = q[0].sin();
    let s2 = q[1].sin();
    let s3 = q[2].sin();
    let c1_avg = (c1 + c2 + c3) / 3.0;
    let c2_avg = (c1 * c2 + c1 * c3 + c2 * c3) / 3.0;

    let build_res = |ck: f64, ek: f64, other_c: f64| -> [C64; 16] {
        let mk = r_w * (2.0 - ck * c1_avg - c2_avg) + mu;
        let s0_neg_i = ek.sinh() * c1_avg;
        let sj = [
            s1 * (ck + c2 + c3) / 3.0,
            s2 * (ck + c1 + c3) / 3.0,
            s3 * (ck + c1 + c2) / 3.0,
        ];
        let denom = a2 * (-ek.sinh()) * (ck - other_c);
        let mut rmat = [C64::ZERO; 16];
        for r in 0..4 {
            for c in 0..4 {
                let mut v = g[0][r][c].scale(mk);
                if r == c {
                    v = v.add(C64::new(s0_neg_i, 0.0));
                }
                for j in 0..3 {
                    let mut gj0 = C64::ZERO;
                    for k in 0..4 {
                        gj0 = gj0.add(g[j + 1][r][k].mul(g[0][k][c]));
                    }
                    v = v.sub(gj0.mul(C64::new(0.0, sj[j])));
                }
                rmat[r * 4 + c] = v.scale(1.0 / denom);
            }
        }
        rmat
    };

    let r1 = build_res(c1_root, e1, c2_root);
    let r2 = build_res(c2_root, e2, c1_root);
    (e1, e2, r1, r2)
}

fn mat4_wilson_g0(m: f64, sv: [f64; 4]) -> [C64; 16] {
    let (g, _) = euclidean_gammas();
    let dsq = m * m + sv[0] * sv[0] + sv[1] * sv[1] + sv[2] * sv[2] + sv[3] * sv[3];
    let mut out = [C64::ZERO; 16];
    for r in 0..4 {
        for c in 0..4 {
            let mut v = g[0][r][c].scale(m);
            if r == c {
                v = v.add(C64::new(0.0, -sv[0]));
            }
            for j in 0..3 {
                let mut gj0 = C64::ZERO;
                for k in 0..4 {
                    gj0 = gj0.add(g[j + 1][r][k].mul(g[0][k][c]));
                }
                v = v.sub(gj0.mul(C64::new(0.0, sv[j + 1])));
            }
            out[r * 4 + c] = v.scale(1.0 / dsq);
        }
    }
    out
}

fn d4_overlap_prop_g0(p0: f64, q: [f64; 3], r_w: f64, m0_kernel: f64, mu_phys: f64) -> [C64; 16] {
    let (g, _) = euclidean_gammas();
    let (m, sv) = d4_wilson_ms(p0, q, r_w, -m0_kernel);
    let omega = (m * m + sv[0] * sv[0] + sv[1] * sv[1] + sv[2] * sv[2] + sv[3] * sv[3]).sqrt();
    let c0 = 1.0 + 0.5 * mu_phys;
    let c1 = 1.0 - 0.5 * mu_phys;
    let m_ov = c0 + c1 * m / omega;
    let sv_ov = [
        c1 * sv[0] / omega,
        c1 * sv[1] / omega,
        c1 * sv[2] / omega,
        c1 * sv[3] / omega,
    ];
    let dsq_ov = m_ov * m_ov
        + sv_ov[0] * sv_ov[0]
        + sv_ov[1] * sv_ov[1]
        + sv_ov[2] * sv_ov[2]
        + sv_ov[3] * sv_ov[3];
    let mut out = [C64::ZERO; 16];
    for r in 0..4 {
        for c in 0..4 {
            let mut v = g[0][r][c].scale(m_ov);
            if r == c {
                v = v.add(C64::new(0.0, -sv_ov[0]));
            }
            for j in 0..3 {
                let mut gj0 = C64::ZERO;
                for k in 0..4 {
                    gj0 = gj0.add(g[j + 1][r][k].mul(g[0][k][c]));
                }
                v = v.sub(gj0.mul(C64::new(0.0, sv_ov[j + 1])));
            }
            out[r * 4 + c] = v.scale(1.0 / dsq_ov);
        }
    }
    out
}

fn fourier_g_t<F>(t_fft: usize, max_dt: usize, eval_p0: F) -> Vec<[C64; 16]>
where
    F: Fn(f64) -> [C64; 16],
{
    let mut g_dt = vec![[C64::ZERO; 16]; max_dt + 1];
    let inv_t = 1.0 / (t_fft as f64);
    for m in 0..t_fft {
        let p0 = (2.0 * (m as f64) + 1.0) * PI / (t_fft as f64);
        let fp = eval_p0(p0);
        for dt in 0..=max_dt {
            let ph = C64::new(
                (p0 * (dt as f64)).cos() * inv_t,
                (p0 * (dt as f64)).sin() * inv_t,
            );
            for idx in 0..16 {
                g_dt[dt][idx] = g_dt[dt][idx].add(fp[idx].mul(ph));
            }
        }
    }
    g_dt
}

fn hankel_min_eig_from_tmin(g_dt: &[[C64; 16]], t_min: usize, depth: usize) -> f64 {
    let dim = depth * 4;
    let mut m = vec![C64::ZERO; dim * dim];
    for i in 0..depth {
        for j in 0..depth {
            let dt = 2 * t_min + i + j;
            let blk = &g_dt[dt];
            for r in 0..4 {
                for c in 0..4 {
                    m[(i * 4 + r) * dim + (j * 4 + c)] = blk[r * 4 + c];
                }
            }
        }
    }
    let (evs, _) = hermitian_eig_jacobi(dim, &m);
    evs[0]
}

fn z4_phys_energy(q: [f64; 3], mu: f64) -> f64 {
    let b = mu + (1.0 - q[0].cos()) + (1.0 - q[1].cos()) + (1.0 - q[2].cos());
    let a = b + 1.0;
    let s2 = q[0].sin().powi(2) + q[1].sin().powi(2) + q[2].sin().powi(2);
    let c1 = (a * a + 1.0 + s2) / (2.0 * a);
    c1.acosh()
}

#[derive(Debug, Clone, Serialize)]
pub struct TwoPoleResidueCheckRow {
    pub label: String,
    pub wilson_r: f64,
    pub bare_mass_mu: f64,
    pub spatial_momentum: [f64; 3],
    pub physical_energy_e1: f64,
    pub ghost_energy_e2: f64,
    pub r1_min_eig: f64,
    pub r1_max_eig: f64,
    pub r2_min_eig: f64,
    pub r2_max_eig: f64,
    pub max_fft_error_t1_to_12: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ContinuumRecoveryRow {
    pub inverse_spacing_n: usize,
    pub lattice_tmin: usize,
    pub d4_proj_e1_over_a: f64,
    pub d4_proj_ghost_e2_a: f64,
    pub d4_proj_min_eig_r2: f64,
    pub d4_proj_wilson_hankel_t1: f64,
    pub d4_proj_wilson_hankel_tau0: f64,
    pub d4_proj_analytic_bound_tau0: f64,
    pub d4_root_e1_over_a: f64,
    pub d4_root_ghost_e2_a: f64,
    pub d4_root_min_eig_r2: f64,
    pub d4_root_wilson_hankel_t1: f64,
    pub d4_root_wilson_hankel_tau0: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct OverlapRecoveryRow {
    pub inverse_spacing_n: usize,
    pub lattice_tmin: usize,
    pub d4_proj_overlap_hankel_t1: f64,
    pub d4_proj_overlap_hankel_tau0: f64,
    pub d4_root_overlap_hankel_t1: f64,
    pub d4_root_overlap_hankel_tau0: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DispersionIsotropyRow {
    pub spacing_a: f64,
    pub z4_anisotropy_over_e: f64,
    pub d4_root_anisotropy_over_e: f64,
    pub d4_proj_anisotropy_over_e: f64,
    pub z4_slope: f64,
    pub d4_root_slope: f64,
    pub d4_proj_slope: f64,
    pub z4_axis_rel_error: f64,
    pub d4_root_axis_rel_error: f64,
    pub d4_proj_axis_rel_error: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct D4GhostContinuumReport {
    pub continuum_energy_target: f64,
    pub physical_separation_tau0: f64,
    pub max_two_pole_fft_error: f64,
    pub two_pole_checks: Vec<TwoPoleResidueCheckRow>,
    pub wilson_recovery_rows: Vec<ContinuumRecoveryRow>,
    pub overlap_recovery_rows: Vec<OverlapRecoveryRow>,
    pub dispersion_isotropy_rows: Vec<DispersionIsotropyRow>,
}

pub fn run_d4_ghost_continuum_audit(smoke: bool) -> D4GhostContinuumReport {
    let mut two_pole_checks = Vec::new();
    let mut max_fft_err_all = 0.0f64;
    for &(label, r_w, mu, q) in &[
        ("D4_proj_q0_mu0.2", 2.0f64.sqrt(), 0.2, [0.0, 0.0, 0.0]),
        ("D4_proj_q_axis", 2.0f64.sqrt(), 0.1, [0.3, 0.0, 0.0]),
        ("D4_proj_q_diag", 2.0f64.sqrt(), 0.1, [0.2, 0.2, 0.2]),
        ("D4_root_q_axis", 1.0, 0.1, [0.3, 0.0, 0.0]),
        ("D4_root_q_diag", 1.0, 0.1, [0.2, 0.2, 0.2]),
    ] {
        let (e1, e2, r1, r2) = d4_exact_two_poles(q, r_w, mu);
        let (ev_r1, _) = hermitian_eig_jacobi(4, &r1);
        let (ev_r2, _) = hermitian_eig_jacobi(4, &r2);
        let g_fft = fourier_g_t(256, 16, |p0| {
            let (m, sv) = d4_wilson_ms(p0, q, r_w, mu);
            mat4_wilson_g0(m, sv)
        });
        let mut max_err = 0.0f64;
        for dt in 1..=12 {
            let f1 = (-e1 * (dt as f64)).exp() / (1.0 + (-e1 * 256.0).exp());
            let f2 = (-e2 * (dt as f64)).exp() / (1.0 + (-e2 * 256.0).exp());
            let mut err2 = 0.0;
            for idx in 0..16 {
                let pred = r1[idx].scale(f1).add(r2[idx].scale(f2));
                err2 += pred.sub(g_fft[dt][idx]).norm_sqr();
            }
            if err2.sqrt() > max_err {
                max_err = err2.sqrt();
            }
        }
        if max_err > max_fft_err_all {
            max_fft_err_all = max_err;
        }
        two_pole_checks.push(TwoPoleResidueCheckRow {
            label: label.to_string(),
            wilson_r: r_w,
            bare_mass_mu: mu,
            spatial_momentum: q,
            physical_energy_e1: e1,
            ghost_energy_e2: e2,
            r1_min_eig: ev_r1[0],
            r1_max_eig: ev_r1[3],
            r2_min_eig: ev_r2[0],
            r2_max_eig: ev_r2[3],
            max_fft_error_t1_to_12: max_err,
        });
    }

    let m_phys = 1.0f64;
    let p_phys = [1.5f64, 0.8, 0.5];
    let p_norm = (p_phys[0].powi(2) + p_phys[1].powi(2) + p_phys[2].powi(2)).sqrt();
    let e_cont = (m_phys * m_phys + p_norm * p_norm).sqrt();
    let tau0 = 0.25f64;

    let ns_wilson: &[usize] = if smoke {
        &[8, 16, 32, 64]
    } else {
        &[8, 16, 32, 64, 128]
    };
    let mut wilson_recovery_rows = Vec::with_capacity(ns_wilson.len());
    for &n in ns_wilson {
        let a = 1.0 / (n as f64);
        let mu = m_phys * a;
        let q = [p_phys[0] * a, p_phys[1] * a, p_phys[2] * a];
        let t_min = ((tau0 / a).round() as usize).max(1);
        let t_fft = (8 * n).max(128);
        let max_dt = 2 * t_min + 12;

        let (ep1, ep2, _, rp2) = d4_exact_two_poles(q, 2.0f64.sqrt(), mu);
        let (ev_rp2, _) = hermitian_eig_jacobi(4, &rp2);
        let gp_fft = fourier_g_t(t_fft, max_dt, |p0| {
            let (m, sv) = d4_wilson_ms(p0, q, 2.0f64.sqrt(), mu);
            mat4_wilson_g0(m, sv)
        });
        let hp_uv = hankel_min_eig_from_tmin(&gp_fft, 1, 6);
        let hp_ph = hankel_min_eig_from_tmin(&gp_fft, t_min, 6);
        let pred = ev_rp2[0] * (-2.0 * ep2 * (t_min as f64)).exp() / (1.0 - (-2.0 * ep2).exp());

        let (er1, er2, _, rr2) = d4_exact_two_poles(q, 1.0, mu);
        let (ev_rr2, _) = hermitian_eig_jacobi(4, &rr2);
        let gr_fft = fourier_g_t(t_fft, max_dt, |p0| {
            let (m, sv) = d4_wilson_ms(p0, q, 1.0, mu);
            mat4_wilson_g0(m, sv)
        });
        let hr_uv = hankel_min_eig_from_tmin(&gr_fft, 1, 6);
        let hr_ph = hankel_min_eig_from_tmin(&gr_fft, t_min, 6);

        wilson_recovery_rows.push(ContinuumRecoveryRow {
            inverse_spacing_n: n,
            lattice_tmin: t_min,
            d4_proj_e1_over_a: ep1 / a,
            d4_proj_ghost_e2_a: ep2,
            d4_proj_min_eig_r2: ev_rp2[0],
            d4_proj_wilson_hankel_t1: hp_uv,
            d4_proj_wilson_hankel_tau0: hp_ph,
            d4_proj_analytic_bound_tau0: pred,
            d4_root_e1_over_a: er1 / a,
            d4_root_ghost_e2_a: er2,
            d4_root_min_eig_r2: ev_rr2[0],
            d4_root_wilson_hankel_t1: hr_uv,
            d4_root_wilson_hankel_tau0: hr_ph,
        });
    }

    let ns_ov: &[usize] = if smoke {
        &[8, 16, 32]
    } else {
        &[8, 16, 32, 64]
    };
    let mut overlap_recovery_rows = Vec::with_capacity(ns_ov.len());
    for &n in ns_ov {
        let a = 1.0 / (n as f64);
        let mu = m_phys * a;
        let q = [p_phys[0] * a, p_phys[1] * a, p_phys[2] * a];
        let t_min = ((tau0 / a).round() as usize).max(1);
        let t_fft = (8 * n).max(256);
        let max_dt = 2 * t_min + 12;
        let gp = fourier_g_t(t_fft, max_dt, |p0| {
            d4_overlap_prop_g0(p0, q, 2.0f64.sqrt(), 1.0, mu)
        });
        let gr = fourier_g_t(t_fft, max_dt, |p0| d4_overlap_prop_g0(p0, q, 1.0, 1.0, mu));
        overlap_recovery_rows.push(OverlapRecoveryRow {
            inverse_spacing_n: n,
            lattice_tmin: t_min,
            d4_proj_overlap_hankel_t1: hankel_min_eig_from_tmin(&gp, 1, 6),
            d4_proj_overlap_hankel_tau0: hankel_min_eig_from_tmin(&gp, t_min, 6),
            d4_root_overlap_hankel_t1: hankel_min_eig_from_tmin(&gr, 1, 6),
            d4_root_overlap_hankel_tau0: hankel_min_eig_from_tmin(&gr, t_min, 6),
        });
    }

    let mut dispersion_isotropy_rows = Vec::new();
    let mut prev: Option<(f64, f64, f64, f64)> = None;
    for &a in &[0.4f64, 0.2, 0.1, 0.05, 0.025] {
        let q_ax = [a, 0.0, 0.0];
        let q_dg = [a / 3.0f64.sqrt(), a / 3.0f64.sqrt(), a / 3.0f64.sqrt()];
        let ez_ax = z4_phys_energy(q_ax, 0.0);
        let ez_dg = z4_phys_energy(q_dg, 0.0);
        let (er_ax, _, _, _) = d4_exact_two_poles(q_ax, 1.0, 0.0);
        let (er_dg, _, _, _) = d4_exact_two_poles(q_dg, 1.0, 0.0);
        let (ep_ax, _, _, _) = d4_exact_two_poles(q_ax, 2.0f64.sqrt(), 0.0);
        let (ep_dg, _, _, _) = d4_exact_two_poles(q_dg, 2.0f64.sqrt(), 0.0);
        let az = (ez_ax - ez_dg).abs() / a;
        let ar = (er_ax - er_dg).abs() / a;
        let ap = (ep_ax - ep_dg).abs() / a;
        let (sz, sr, sp) = if let Some((pa, paz, par, pap)) = prev {
            let lr = (pa / a).ln();
            ((paz / az).ln() / lr, (par / ar).ln() / lr, (pap / ap).ln() / lr)
        } else {
            (0.0, 0.0, 0.0)
        };
        dispersion_isotropy_rows.push(DispersionIsotropyRow {
            spacing_a: a,
            z4_anisotropy_over_e: az,
            d4_root_anisotropy_over_e: ar,
            d4_proj_anisotropy_over_e: ap,
            z4_slope: sz,
            d4_root_slope: sr,
            d4_proj_slope: sp,
            z4_axis_rel_error: ez_ax / a - 1.0,
            d4_root_axis_rel_error: er_ax / a - 1.0,
            d4_proj_axis_rel_error: ep_ax / a - 1.0,
        });
        prev = Some((a, az, ar, ap));
    }

    D4GhostContinuumReport {
        continuum_energy_target: e_cont,
        physical_separation_tau0: tau0,
        max_two_pole_fft_error: max_fft_err_all,
        two_pole_checks,
        wilson_recovery_rows,
        overlap_recovery_rows,
        dispersion_isotropy_rows,
    }
}
