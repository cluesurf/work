//! Exact Pauli-Villars-free 5D Shamir Bloch factorization cross-check, global uniform bulk mass
//! gap scan, Ward-subtracted 4D Brillouin-zone quadrature for `c_bulk(M_0)` and rank-6 `c_4^{bulk}`
//! anisotropy on `Z^4`, `D_4^root`, and `D_4^proj`, massive continuum `b_0 = 1/(12 pi^2)` negative
//! control, and certified 1-generation `SU(5)` simultaneous scaling window.

use std::f64::consts::PI;
use std::thread;

use serde::Serialize;

use crate::linalg::{euclidean_gammas, mat_inv_small, C64};

#[derive(Clone, Copy)]
struct Eval4D {
    b: f64,
    s: [f64; 4],
    bp: f64,
    sp: [f64; 4],
}

#[inline]
fn eval_z4(p: [f64; 4], r_w: f64) -> Eval4D {
    let c0 = p[0].cos();
    let s0 = p[0].sin();
    let c1 = p[1].cos();
    let s1 = p[1].sin();
    let c2 = p[2].cos();
    let s2 = p[2].sin();
    let c3 = p[3].cos();
    let s3 = p[3].sin();
    Eval4D {
        b: r_w * ((1.0 - c0) + (1.0 - c1) + (1.0 - c2) + (1.0 - c3)),
        s: [s0, s1, s2, s3],
        bp: r_w * s0,
        sp: [c0, 0.0, 0.0, 0.0],
    }
}

#[inline]
fn eval_d4(p: [f64; 4], r_w: f64) -> Eval4D {
    let c0 = p[0].cos();
    let s0 = p[0].sin();
    let c1 = p[1].cos();
    let s1 = p[1].sin();
    let c2 = p[2].cos();
    let s2 = p[2].sin();
    let c3 = p[3].cos();
    let s3 = p[3].sin();
    let c123 = c1 + c2 + c3;
    let pair = c0 * c123 + c1 * c2 + c1 * c3 + c2 * c3;
    Eval4D {
        b: r_w * (2.0 - pair / 3.0),
        bp: r_w * (s0 * c123 / 3.0),
        s: [
            s0 * c123 / 3.0,
            s1 * (c0 + c2 + c3) / 3.0,
            s2 * (c0 + c1 + c3) / 3.0,
            s3 * (c0 + c1 + c2) / 3.0,
        ],
        sp: [
            c0 * c123 / 3.0,
            -s1 * s0 / 3.0,
            -s2 * s0 / 3.0,
            -s3 * s0 / 3.0,
        ],
    }
}

#[inline]
fn bubble_single(e_plus: Eval4D, e_minus: Eval4D, e_mid: Eval4D, m_shift: f64, t5: f64) -> f64 {
    let m1 = e_plus.b + m_shift;
    let s1 = e_plus.s;
    let d1 = m1 * m1 + t5 * t5 + s1[0] * s1[0] + s1[1] * s1[1] + s1[2] * s1[2] + s1[3] * s1[3];

    let m2 = e_minus.b + m_shift;
    let s2 = e_minus.s;
    let d2 = m2 * m2 + t5 * t5 + s2[0] * s2[0] + s2[1] * s2[1] + s2[2] * s2[2] + s2[3] * s2[3];

    let bp = e_mid.bp;
    let sp = e_mid.sp;
    let dot1 = s1[0] * sp[0] + s1[1] * sp[1] + s1[2] * sp[2] + s1[3] * sp[3];
    let dot2 = s2[0] * sp[0] + s2[1] * sp[1] + s2[2] * sp[2] + s2[3] * sp[3];
    let x_i = m1 * bp + dot1;
    let y_i = m2 * bp + dot2;

    let t_i = x_i * y_i;
    let t_5 = -t5 * t5 * bp * bp;

    let mut t_v = 0.0;
    let mut sp2 = 0.0;
    for mu in 0..4 {
        let xv = m1 * sp[mu] - bp * s1[mu];
        let yv = m2 * sp[mu] - bp * s2[mu];
        t_v -= xv * yv;
        sp2 += sp[mu] * sp[mu];
    }
    let t_5v = -t5 * t5 * sp2;

    let mut t_2 = 0.0;
    for mu in 0..4 {
        for nu in (mu + 1)..4 {
            let x2 = s1[mu] * sp[nu] - s1[nu] * sp[mu];
            let y2 = s2[mu] * sp[nu] - s2[nu] * sp[mu];
            t_2 -= x2 * y2;
        }
    }
    4.0 * (t_i + t_5 + t_v + t_5v + t_2) / (d1 * d2)
}

#[inline]
fn ward_sub_integrand(e_plus: Eval4D, e_minus: Eval4D, e_mid: Eval4D, m_shift: f64, t5: f64) -> f64 {
    bubble_single(e_plus, e_minus, e_mid, m_shift, t5)
        - bubble_single(e_mid, e_mid, e_mid, m_shift, t5)
}

fn compute_ward_sub_multi(
    is_d4: bool,
    r_w: f64,
    q: [f64; 4],
    params: &[(f64, f64)],
    n_grid: usize,
) -> Vec<f64> {
    let h = 2.0 * PI / (n_grid as f64);
    let n_p = params.len();
    let n_threads = 8usize.min(n_grid).max(1);
    let chunk = n_grid.div_ceil(n_threads);
    let partials: Vec<Vec<f64>> = thread::scope(|scope| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let i0_start = t * chunk;
            let i0_end = ((t + 1) * chunk).min(n_grid);
            handles.push(scope.spawn(move || {
                let mut acc = vec![0.0f64; n_p];
                for i0 in i0_start..i0_end {
                    let p0 = (i0 as f64 + 0.5) * h;
                    for i1 in 0..n_grid {
                        let p1 = (i1 as f64 + 0.5) * h;
                        for i2 in 0..n_grid {
                            let p2 = (i2 as f64 + 0.5) * h;
                            for i3 in 0..n_grid {
                                let p3 = (i3 as f64 + 0.5) * h;
                                let pm = [p0, p1, p2, p3];
                                let pp = [
                                    p0 + 0.5 * q[0],
                                    p1 + 0.5 * q[1],
                                    p2 + 0.5 * q[2],
                                    p3 + 0.5 * q[3],
                                ];
                                let pn = [
                                    p0 - 0.5 * q[0],
                                    p1 - 0.5 * q[1],
                                    p2 - 0.5 * q[2],
                                    p3 - 0.5 * q[3],
                                ];
                                let (ep, en, em) = if is_d4 {
                                    (eval_d4(pp, r_w), eval_d4(pn, r_w), eval_d4(pm, r_w))
                                } else {
                                    (eval_z4(pp, r_w), eval_z4(pn, r_w), eval_z4(pm, r_w))
                                };
                                for (k, &(ms, t5)) in params.iter().enumerate() {
                                    acc[k] += ward_sub_integrand(ep, en, em, ms, t5);
                                }
                            }
                        }
                    }
                }
                acc
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut tot = vec![0.0f64; n_p];
    for part in partials {
        for k in 0..n_p {
            tot[k] += part[k];
        }
    }
    let vol = (n_grid as f64).powi(4) * (if is_d4 { 2.0 } else { 1.0 });
    tot.into_iter().map(|s| s / vol).collect()
}

fn compute_pv_l5_list(
    is_d4: bool,
    r_w: f64,
    m0: f64,
    q: [f64; 4],
    l5s: &[usize],
    n_grid: usize,
) -> Vec<f64> {
    let mut flat_params = Vec::new();
    let mut ranges = Vec::new();
    for &l5 in l5s {
        let start = flat_params.len();
        for k in 0..l5 {
            let p5 = (2.0 * (k as f64) + 1.0) * PI / (l5 as f64);
            flat_params.push((-m0 + 1.0 - p5.cos(), -p5.sin()));
        }
        ranges.push((start, flat_params.len()));
    }
    let vals = compute_ward_sub_multi(is_d4, r_w, q, &flat_params, n_grid);
    ranges.into_iter().map(|(s, e)| vals[s..e].iter().sum()).collect()
}

fn build_d5_mom(
    e: Eval4D,
    m0: f64,
    l5: usize,
    mf: f64,
    g: &[[[C64; 4]; 4]; 4],
) -> Vec<C64> {
    let dim = 4 * l5;
    let mut d = vec![C64::ZERO; dim * dim];
    let p_r = [1.0, 1.0, 0.0, 0.0];
    let p_l = [0.0, 0.0, 1.0, 1.0];
    let mut d4 = [C64::ZERO; 16];
    for a in 0..4 {
        d4[a * 4 + a] = C64::new(e.b - m0 + 1.0, 0.0);
        for b in 0..4 {
            let mut v = C64::ZERO;
            for mu in 0..4 {
                v = v.add(g[mu][a][b].mul(C64::new(0.0, e.s[mu])));
            }
            d4[a * 4 + b] = d4[a * 4 + b].add(v);
        }
    }
    for s in 0..l5 {
        for a in 0..4 {
            for b in 0..4 {
                let idx = (s * 4 + a) * dim + (s * 4 + b);
                d[idx] = d[idx].add(d4[a * 4 + b]);
            }
            if s + 1 < l5 {
                let idx = (s * 4 + a) * dim + ((s + 1) * 4 + a);
                d[idx] = d[idx].add(C64::new(-p_l[a], 0.0));
            } else {
                let idx = (s * 4 + a) * dim + a;
                d[idx] = d[idx].add(C64::new(mf * p_l[a], 0.0));
            }
            if s > 0 {
                let idx = (s * 4 + a) * dim + ((s - 1) * 4 + a);
                d[idx] = d[idx].add(C64::new(-p_r[a], 0.0));
            } else {
                let idx = a * dim + ((l5 - 1) * 4 + a);
                d[idx] = d[idx].add(C64::new(mf * p_r[a], 0.0));
            }
        }
    }
    d
}

fn build_v4(bs: f64, sv: [f64; 4], g: &[[[C64; 4]; 4]; 4]) -> [C64; 16] {
    let mut m = [C64::ZERO; 16];
    for a in 0..4 {
        m[a * 4 + a] = C64::new(bs, 0.0);
        for b in 0..4 {
            let mut v = C64::ZERO;
            for mu in 0..4 {
                v = v.add(g[mu][a][b].mul(C64::new(0.0, sv[mu])));
            }
            m[a * 4 + b] = m[a * 4 + b].add(v);
        }
    }
    m
}

fn bubble_5d(l5: usize, gp: &[C64], gn: &[C64], v4: &[C64; 16]) -> f64 {
    let dim = 4 * l5;
    let mut tr_b = 0.0;
    for s1 in 0..l5 {
        for s2 in 0..l5 {
            let mut a4 = [C64::ZERO; 16];
            let mut b4 = [C64::ZERO; 16];
            for r in 0..4 {
                for c in 0..4 {
                    let mut sa = C64::ZERO;
                    let mut sb = C64::ZERO;
                    for k in 0..4 {
                        sa = sa.add(gp[(s1 * 4 + r) * dim + (s2 * 4 + k)].mul(v4[k * 4 + c]));
                        sb = sb.add(gn[(s2 * 4 + r) * dim + (s1 * 4 + k)].mul(v4[k * 4 + c]));
                    }
                    a4[r * 4 + c] = sa;
                    b4[r * 4 + c] = sb;
                }
            }
            for r in 0..4 {
                for k in 0..4 {
                    tr_b += a4[r * 4 + k].mul(b4[k * 4 + r]).re;
                }
            }
        }
    }
    tr_b
}

fn compute_direct_5d_ward_sub(
    is_d4: bool,
    r_w: f64,
    m0: f64,
    l5: usize,
    mf: f64,
    q: [f64; 4],
    n_grid: usize,
) -> f64 {
    let (g, _) = euclidean_gammas();
    let dim = 4 * l5;
    let h = 2.0 * PI / (n_grid as f64);
    let n_threads = 8usize.min(n_grid).max(1);
    let chunk = n_grid.div_ceil(n_threads);
    let tot: f64 = thread::scope(|scope| {
        let mut hs = Vec::new();
        for t in 0..n_threads {
            let s0 = t * chunk;
            let e0 = ((t + 1) * chunk).min(n_grid);
            hs.push(scope.spawn(move || {
                let mut acc = 0.0;
                for i0 in s0..e0 {
                    let p0 = (i0 as f64 + 0.5) * h;
                    for i1 in 0..n_grid {
                        let p1 = (i1 as f64 + 0.5) * h;
                        for i2 in 0..n_grid {
                            let p2 = (i2 as f64 + 0.5) * h;
                            for i3 in 0..n_grid {
                                let p3 = (i3 as f64 + 0.5) * h;
                                let pm = [p0, p1, p2, p3];
                                let pp = [
                                    p0 + 0.5 * q[0],
                                    p1 + 0.5 * q[1],
                                    p2 + 0.5 * q[2],
                                    p3 + 0.5 * q[3],
                                ];
                                let pn = [
                                    p0 - 0.5 * q[0],
                                    p1 - 0.5 * q[1],
                                    p2 - 0.5 * q[2],
                                    p3 - 0.5 * q[3],
                                ];
                                let (ep, en, em) = if is_d4 {
                                    (eval_d4(pp, r_w), eval_d4(pn, r_w), eval_d4(pm, r_w))
                                } else {
                                    (eval_z4(pp, r_w), eval_z4(pn, r_w), eval_z4(pm, r_w))
                                };
                                let gp = mat_inv_small(dim, &build_d5_mom(ep, m0, l5, mf, &g));
                                let gn = mat_inv_small(dim, &build_d5_mom(en, m0, l5, mf, &g));
                                let gm = mat_inv_small(dim, &build_d5_mom(em, m0, l5, mf, &g));
                                let v4 = build_v4(em.bp, em.sp, &g);
                                acc += bubble_5d(l5, &gp, &gn, &v4) - bubble_5d(l5, &gm, &gm, &v4);
                            }
                        }
                    }
                }
                acc
            }));
        }
        hs.into_iter().map(|h| h.join().unwrap()).sum()
    });
    let vol = (n_grid as f64).powi(4) * (if is_d4 { 2.0 } else { 1.0 });
    tot / vol
}

#[derive(Debug, Clone, Serialize)]
pub struct BlochCrossCheckRow {
    pub label: String,
    pub l5: usize,
    pub bloch_value: f64,
    pub direct_5d_value: f64,
    pub abs_diff: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BulkMassGapScanRow {
    pub label: String,
    pub min_dk_dag_dk: f64,
    pub analytic_z4_lower_bound: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BulkKernelRow {
    pub label: String,
    pub is_d4: bool,
    pub wilson_r: f64,
    pub mass_m0: f64,
    pub c_bulk_extrapolated: f64,
    pub grid_convergence_diff: f64,
    pub q_extrapolation_diff: f64,
    pub l5_24_abs_deviation: f64,
    pub domain_wall_decay_rate_m_dw: Option<f64>,
    pub su5_window_lower_p4: f64,
    pub su5_window_upper: f64,
    pub c4_axis: Option<f64>,
    pub c4_diag: Option<f64>,
    pub c4_rank6_anisotropy: Option<f64>,
    pub c0_isotropy_error: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct MassiveBetaControlReport {
    pub exact_b0: f64,
    pub z4_b0: f64,
    pub z4_ratio: f64,
    pub d4_b0: f64,
    pub d4_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ShamirBulkDecouplingReport {
    pub bloch_cross_checks: Vec<BlochCrossCheckRow>,
    pub max_bloch_cross_check_diff: f64,
    pub bulk_mass_gap_scans: Vec<BulkMassGapScanRow>,
    pub massive_beta_control: MassiveBetaControlReport,
    pub bulk_kernel_rows: Vec<BulkKernelRow>,
}

pub fn run_shamir_bulk_decoupling_audit(smoke: bool) -> ShamirBulkDecouplingReport {
    // 1. Exact 5D vs Bloch D_PV cross-check.
    let q_t = [0.0, 0.25, 0.0, 0.0];
    let pv_f_z4 = compute_pv_l5_list(false, 1.0, 1.4, q_t, &[2, 4], 8);
    let pv_d_z4_2 = compute_direct_5d_ward_sub(false, 1.0, 1.4, 2, 1.0, q_t, 8);
    let pv_d_z4_4 = compute_direct_5d_ward_sub(false, 1.0, 1.4, 4, 1.0, q_t, 8);
    let pv_f_d4 = compute_pv_l5_list(true, 1.0, 1.0, q_t, &[2], 8);
    let pv_d_d4_2 = compute_direct_5d_ward_sub(true, 1.0, 1.0, 2, 1.0, q_t, 8);

    let bloch_cross_checks = vec![
        BlochCrossCheckRow {
            label: "Z4_M1.4_L5=2".to_string(),
            l5: 2,
            bloch_value: pv_f_z4[0],
            direct_5d_value: pv_d_z4_2,
            abs_diff: (pv_f_z4[0] - pv_d_z4_2).abs(),
        },
        BlochCrossCheckRow {
            label: "Z4_M1.4_L5=4".to_string(),
            l5: 4,
            bloch_value: pv_f_z4[1],
            direct_5d_value: pv_d_z4_4,
            abs_diff: (pv_f_z4[1] - pv_d_z4_4).abs(),
        },
        BlochCrossCheckRow {
            label: "D4_root_M1.0_L5=2".to_string(),
            l5: 2,
            bloch_value: pv_f_d4[0],
            direct_5d_value: pv_d_d4_2,
            abs_diff: (pv_f_d4[0] - pv_d_d4_2).abs(),
        },
    ];
    let max_bloch_diff = bloch_cross_checks
        .iter()
        .map(|r| r.abs_diff)
        .fold(0.0f64, f64::max);

    // 2. Global uniform bulk mass gap scan min_{p, p5} D_k^dag D_k.
    let mut bulk_mass_gap_scans = Vec::new();
    let n_scan = if smoke { 20usize } else { 32usize };
    for &(name, is_d4, r_w, m0) in &[
        ("Z4_r1_M0=0.5", false, 1.0, 0.5),
        ("Z4_r1_M0=1.0", false, 1.0, 1.0),
        ("Z4_r1_M0=1.4", false, 1.0, 1.4),
        ("Z4_r1_M0=1.8", false, 1.0, 1.8),
        ("D4_root_M0=0.5", true, 1.0, 0.5),
        ("D4_root_M0=0.8", true, 1.0, 0.8),
        ("D4_root_M0=1.0", true, 1.0, 1.0),
        ("D4_proj_M0=1.0", true, 2.0f64.sqrt(), 1.0),
        ("D4_proj_M0=1.4", true, 2.0f64.sqrt(), 1.4),
    ] {
        let mut gmin = f64::INFINITY;
        for i0 in 0..n_scan {
            let p0 = (i0 as f64) * PI / ((n_scan - 1) as f64);
            for i1 in 0..=i0 {
                let p1 = (i1 as f64) * PI / ((n_scan - 1) as f64);
                for i2 in 0..=i1 {
                    let p2 = (i2 as f64) * PI / ((n_scan - 1) as f64);
                    for i3 in 0..=i2 {
                        let p3 = (i3 as f64) * PI / ((n_scan - 1) as f64);
                        let (b, s2) = if !is_d4 {
                            let b = r_w
                                * ((1.0 - p0.cos())
                                    + (1.0 - p1.cos())
                                    + (1.0 - p2.cos())
                                    + (1.0 - p3.cos()));
                            let s2 = p0.sin().powi(2)
                                + p1.sin().powi(2)
                                + p2.sin().powi(2)
                                + p3.sin().powi(2);
                            (b, s2)
                        } else {
                            let c = [p0.cos(), p1.cos(), p2.cos(), p3.cos()];
                            let s = [p0.sin(), p1.sin(), p2.sin(), p3.sin()];
                            let sum_c = c[0] + c[1] + c[2] + c[3];
                            let pair = c[0] * c[1]
                                + c[0] * c[2]
                                + c[0] * c[3]
                                + c[1] * c[2]
                                + c[1] * c[3]
                                + c[2] * c[3];
                            let b = r_w * (2.0 - pair / 3.0);
                            let mut s2 = 0.0;
                            for mu in 0..4 {
                                let sv = s[mu] * (sum_c - c[mu]) / 3.0;
                                s2 += sv * sv;
                            }
                            (b, s2)
                        };
                        let x = b - m0 + 1.0;
                        let val = (x.abs() - 1.0).powi(2) + s2;
                        if val < gmin {
                            gmin = val;
                        }
                    }
                }
            }
        }
        bulk_mass_gap_scans.push(BulkMassGapScanRow {
            label: name.to_string(),
            min_dk_dag_dk: gmin,
            analytic_z4_lower_bound: if !is_d4 {
                Some(m0.min(2.0 - m0).powi(2))
            } else {
                None
            },
        });
    }

    // 3. Massive 4D Wilson negative control reproducing b_0 = 1/(12 pi^2).
    let b0_exact = 1.0 / (12.0 * PI * PI);
    let q_sm = [0.0, 0.01, 0.0, 0.0];
    let q2_sm = q_sm[1] * q_sm[1];
    let (m_lo, m_hi, n_b0) = if smoke {
        (0.15, 0.30, 24usize)
    } else {
        (0.06, 0.12, 48usize)
    };
    let z4_ms = compute_ward_sub_multi(false, 1.0, q_sm, &[(m_lo, 0.0), (m_hi, 0.0)], n_b0);
    let d4_ms = compute_ward_sub_multi(true, 1.0, q_sm, &[(m_lo, 0.0), (m_hi, 0.0)], n_b0);
    let b0_z4 = (z4_ms[0] - z4_ms[1]) / (q2_sm * 2.0 * (m_hi / m_lo).ln());
    let b0_d4 = (d4_ms[0] - d4_ms[1]) / (q2_sm * 2.0 * (m_hi / m_lo).ln());
    let massive_beta_control = MassiveBetaControlReport {
        exact_b0: b0_exact,
        z4_b0: b0_z4,
        z4_ratio: b0_z4 / b0_exact,
        d4_b0: b0_d4,
        d4_ratio: b0_d4 / b0_exact,
    };

    // 4. High-precision c_bulk(M_0), rank-6 c_4^{bulk} isotropy, and SU(5) positive-beta_0 window.
    let q_a = [0.0, 0.01, 0.0, 0.0];
    let q_b = [0.0, 0.02, 0.0, 0.0];
    let qa2 = q_a[1] * q_a[1];
    let qb2 = q_b[1] * q_b[1];
    let (n_lo, n_hi) = if smoke { (14usize, 18usize) } else { (20usize, 28usize) };
    let kernels: &[(&str, bool, f64, f64, bool)] = if smoke {
        &[
            ("Z4_r1_M0=1.4", false, 1.0, 1.4, true),
            ("D4_root_M0=0.8", true, 1.0, 0.8, true),
            ("D4_root_M0=1.0", true, 1.0, 1.0, true),
        ]
    } else {
        &[
            ("Z4_r1_M0=0.5", false, 1.0, 0.5, false),
            ("Z4_r1_M0=1.0", false, 1.0, 1.0, true),
            ("Z4_r1_M0=1.4", false, 1.0, 1.4, true),
            ("D4_root_M0=0.5", true, 1.0, 0.5, false),
            ("D4_root_M0=0.8", true, 1.0, 0.8, true),
            ("D4_root_M0=1.0", true, 1.0, 1.0, true),
            ("D4_proj_M0=1.0", true, 2.0f64.sqrt(), 1.0, true),
            ("D4_proj_M0=1.4", true, 2.0f64.sqrt(), 1.4, false),
        ]
    };
    let mut bulk_kernel_rows = Vec::with_capacity(kernels.len());
    let s3 = 3.0f64.sqrt();
    for &(name, is_d4, r_w, m0, do_c4) in kernels {
        let v_lo = compute_pv_l5_list(is_d4, r_w, m0, q_a, &[32], n_lo)[0] / (32.0 * qa2);
        let v_hi = compute_pv_l5_list(is_d4, r_w, m0, q_a, &[24, 32], n_hi);
        let v_hi_b = compute_pv_l5_list(is_d4, r_w, m0, q_b, &[32], n_hi)[0] / (32.0 * qb2);
        let c_24 = v_hi[0] / (24.0 * qa2);
        let c_32 = v_hi[1] / (32.0 * qa2);
        let c_ext = (qb2 * c_32 - qa2 * v_hi_b) / (qb2 - qa2);
        let grid_err = (c_32 - v_lo).abs();
        let q_err = (c_ext - c_32).abs();
        let dev_24 = (c_24 - c_32).abs();

        let decay_base = (1.0 - m0).abs();
        let (m_dw_opt, lower_p4) = if decay_base > 1e-12 {
            let m_dw = -decay_base.ln();
            (Some(m_dw), 4.0 / (4.0 * m_dw))
        } else {
            (None, 0.0)
        };
        let upper_su5 = 17.0 / (16.0 * PI * PI * c_ext);

        let (c4_ax, c4_dg, c4_aniso, c0_aniso) = if do_c4 {
            let q1 = 0.04f64;
            let q2 = 0.08f64;
            let ax1 = compute_pv_l5_list(is_d4, r_w, m0, [0.0, q1, 0.0, 0.0], &[16], n_hi)[0]
                / (16.0 * q1 * q1);
            let ax2 = compute_pv_l5_list(is_d4, r_w, m0, [0.0, q2, 0.0, 0.0], &[16], n_hi)[0]
                / (16.0 * q2 * q2);
            let dg1 = compute_pv_l5_list(
                is_d4,
                r_w,
                m0,
                [0.0, q1 / s3, q1 / s3, q1 / s3],
                &[16],
                n_hi,
            )[0] / (16.0 * q1 * q1);
            let dg2 = compute_pv_l5_list(
                is_d4,
                r_w,
                m0,
                [0.0, q2 / s3, q2 / s3, q2 / s3],
                &[16],
                n_hi,
            )[0] / (16.0 * q2 * q2);
            let c4a = (ax2 - ax1) / (q2 * q2 - q1 * q1);
            let c4d = (dg2 - dg1) / (q2 * q2 - q1 * q1);
            let c0a = (q2 * q2 * ax1 - q1 * q1 * ax2) / (q2 * q2 - q1 * q1);
            let c0d = (q2 * q2 * dg1 - q1 * q1 * dg2) / (q2 * q2 - q1 * q1);
            (
                Some(c4a),
                Some(c4d),
                Some((c4a - c4d).abs()),
                Some((c0a - c0d).abs()),
            )
        } else {
            (None, None, None, None)
        };

        bulk_kernel_rows.push(BulkKernelRow {
            label: name.to_string(),
            is_d4,
            wilson_r: r_w,
            mass_m0: m0,
            c_bulk_extrapolated: c_ext,
            grid_convergence_diff: grid_err,
            q_extrapolation_diff: q_err,
            l5_24_abs_deviation: dev_24,
            domain_wall_decay_rate_m_dw: m_dw_opt,
            su5_window_lower_p4: lower_p4,
            su5_window_upper: upper_su5,
            c4_axis: c4_ax,
            c4_diag: c4_dg,
            c4_rank6_anisotropy: c4_aniso,
            c0_isotropy_error: c0_aniso,
        });
    }

    ShamirBulkDecouplingReport {
        bloch_cross_checks,
        max_bloch_cross_check_diff: max_bloch_diff,
        bulk_mass_gap_scans,
        massive_beta_control,
        bulk_kernel_rows,
    }
}
