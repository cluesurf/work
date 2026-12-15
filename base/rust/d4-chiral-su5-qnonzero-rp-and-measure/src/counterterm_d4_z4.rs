#![forbid(unsafe_code)]
#![deny(warnings)]

//! Theorem 6 numerical verification:
//! - 4-basis local gauge-covariant plaquette/link Chern-Simons 1-form subtraction across 6
//!   linearly independent physical tangent planes on 4D `Z^4` (`L = 2`) in `Q = 0` and `Q = 2`
//! - Finite-spacing local gauge anomaly `A_10(omega)`, `A_5bar(omega)`, `A_10 + A_5bar` AND
//!   direct verification of the Lüscher mixed-plane identity `Omega(delta_omega, delta_phys) = delta_phys A(omega)`
//! - Exact `SU(5)` quadratic-versus-cubic `T(R)`-mixing ratio audit `(1 + 3 alpha)/(-1 + alpha)`

use serde::Serialize;

use crate::linalg::{
    build_hw, build_z4_torus, make_matched_link, mat_adj, mat_exp_small, mat_mul_par, mat_trace,
    overlap_projector_ns, su5_generators, su5_rep_fivebar_alg, su5_rep_fivebar_grp,
    su5_rep_ten_alg, su5_rep_ten_grp, C64,
};

#[derive(Debug, Clone, Serialize)]
pub struct LocalCountertermPlaneRow {
    pub plane_index: usize,
    pub omega_10: f64,
    pub omega_5bar: f64,
    pub omega_sum: f64,
    pub d_c_loc_fit: f64,
    pub residual: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LocalCountertermSectorReport {
    pub lattice: String,
    pub sector_q: i32,
    pub num_planes: usize,
    pub num_local_basis: usize,
    pub l2_relative_residual: f64,
    pub variance_explained_percent: f64,
    pub variance_residual_percent: f64,
    pub anomaly_10: f64,
    pub anomaly_5bar: f64,
    pub anomaly_sum: f64,
    pub mixed_plane_omega_sum: f64,
    pub mixed_plane_dphys_anomaly_sum: f64,
    pub mixed_plane_identity_abs_diff: f64,
    pub planes: Vec<LocalCountertermPlaneRow>,
}

#[derive(Debug, Clone, Serialize)]
pub struct TrMixingCheck {
    pub observed_d4_q2_ratio_lambda_0125: f64,
    pub inferred_alpha_d4: f64,
    pub exact_formula_at_minus_one_eleventh: f64,
    pub observed_z4_q2_ratio_lambda_0125: f64,
    pub inferred_alpha_z4: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CountertermD4Z4Report {
    pub sectors: Vec<LocalCountertermSectorReport>,
    pub tr_mixing_check: TrMixingCheck,
}

pub fn run_counterterm_d4_z4_audit(
    smoke: bool,
    d4_q2_ratio: f64,
    z4_q2_ratio: f64,
) -> CountertermD4Z4Report {
    let gens = su5_generators();
    let z4 = build_z4_torus(2);

    let eval_links =
        |q_mode: usize, lambda: f64, s1: f64, s2: f64, p_idx: usize| -> Vec<[Vec<C64>; 4]> {
            let mut links = Vec::with_capacity(16);
            for x in 0..16 {
                let mut arr = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
                for mu in 0..4 {
                    let (_, r, dc, dth) = z4.hops[x][mu];
                    let u_base =
                        make_matched_link(&z4, &gens, q_mode, lambda, 0.0, 0.0, x, r, dc, dth);
                    if s1 == 0.0 && s2 == 0.0 {
                        arr[mu] = u_base;
                    } else {
                        let th = z4.theta_coords[x];
                        let mut dx = vec![C64::ZERO; 25];
                        let g1 = (p_idx * 3) % 20;
                        let g2 = (p_idx * 3 + 5) % 20;
                        let g3 = 20 + (p_idx % 4);
                        let f1 = ((mu + p_idx) % 4) as f64 * 0.15
                            + 0.12 * (th[(mu + 1) % 4] + 0.3 * (p_idx as f64)).cos();
                        let f2 = ((mu + p_idx + 1) % 4) as f64 * 0.13
                            + 0.11 * (th[(mu + 2) % 4] + 0.5 * (p_idx as f64)).sin();
                        let f3 = 0.09 * (th[(mu + 3) % 4] + 0.2 * (p_idx as f64)).cos();
                        for k in 0..25 {
                            dx[k] = gens[g1][k]
                                .scale(s1 * f1)
                                .add(gens[g2][k].scale(s2 * f2))
                                .add(gens[g3][k].scale((s1 - 0.7 * s2) * f3));
                        }
                        arr[mu] = mat_mul_par(5, 5, 5, &u_base, &mat_exp_small(5, &dx));
                    }
                }
                links.push(arr);
            }
            links
        };

    let eval_local_1forms = |links: &[[Vec<C64>; 4]], eta: &[[Vec<C64>; 4]]| -> [f64; 4] {
        let mut f_fld = vec![vec![vec![vec![C64::ZERO; 25]; 4]; 4]; 16];
        for x in 0..16 {
            for mu in 0..4 {
                let x_p_mu = z4.hops[x][mu].0;
                for nu in 0..4 {
                    if mu == nu {
                        continue;
                    }
                    let x_p_nu = z4.hops[x][nu].0;
                    let p1 = mat_mul_par(5, 5, 5, &links[x][mu], &links[x_p_mu][nu]);
                    let p2 = mat_mul_par(5, 5, 5, &p1, &mat_adj(5, 5, &links[x_p_nu][mu]));
                    let plaq = mat_mul_par(5, 5, 5, &p2, &mat_adj(5, 5, &links[x][nu]));
                    let pa = mat_adj(5, 5, &plaq);
                    let mut f = vec![C64::ZERO; 25];
                    for k in 0..25 {
                        f[k] = plaq[k].sub(pa[k]).scale(0.5);
                    }
                    let tr = mat_trace(5, &f).scale(0.2);
                    for i in 0..5 {
                        f[i * 5 + i] = f[i * 5 + i].sub(tr);
                    }
                    f_fld[x][mu][nu] = f;
                }
            }
        }
        let mut div_f = vec![vec![vec![C64::ZERO; 25]; 4]; 16];
        for x in 0..16 {
            for nu in 0..4 {
                let mut acc = vec![C64::ZERO; 25];
                for a in 0..4 {
                    if a == nu {
                        continue;
                    }
                    let xpa = z4.hops[x][a].0;
                    let trans = mat_mul_par(
                        5,
                        5,
                        5,
                        &mat_mul_par(5, 5, 5, &links[x][a], &f_fld[xpa][a][nu]),
                        &mat_adj(5, 5, &links[x][a]),
                    );
                    for k in 0..25 {
                        acc[k] = acc[k].add(trans[k].sub(f_fld[x][a][nu][k]));
                    }
                }
                div_f[x][nu] = acc;
            }
        }
        let mut c_out = [0.0f64; 4];
        let eps4 = |a: usize, b: usize, c: usize, d: usize| -> f64 {
            let p = [a, b, c, d];
            let mut inv = 0;
            for i in 0..4 {
                for j in (i + 1)..4 {
                    if p[i] == p[j] {
                        return 0.0;
                    }
                    if p[i] > p[j] {
                        inv += 1;
                    }
                }
            }
            if inv % 2 == 0 {
                1.0
            } else {
                -1.0
            }
        };
        for x in 0..16 {
            for mu in 0..4 {
                let e_mu = &eta[x][mu];
                for nu in 0..4 {
                    if nu == mu {
                        continue;
                    }
                    let ab = mat_mul_par(5, 5, 5, &f_fld[x][mu][nu], &div_f[x][nu]);
                    let ba = mat_mul_par(5, 5, 5, &div_f[x][nu], &f_fld[x][mu][nu]);
                    let comm: Vec<C64> = (0..25).map(|k| ab[k].sub(ba[k])).collect();
                    c_out[3] += mat_trace(5, &mat_mul_par(5, 5, 5, e_mu, &comm)).re;
                }
                for nu in 0..4 {
                    for rho in 0..4 {
                        for sig in 0..4 {
                            let sgn = eps4(mu, nu, rho, sig);
                            if sgn == 0.0 {
                                continue;
                            }
                            let xps = z4.hops[x][sig].0;
                            let df_s = mat_mul_par(
                                5,
                                5,
                                5,
                                &mat_mul_par(5, 5, 5, &links[x][sig], &f_fld[xps][nu][rho]),
                                &mat_adj(5, 5, &links[x][sig]),
                            );
                            let bianchi: Vec<C64> = (0..25)
                                .map(|k| df_s[k].sub(f_fld[x][nu][rho][k]))
                                .collect();
                            c_out[0] +=
                                sgn * mat_trace(5, &mat_mul_par(5, 5, 5, e_mu, &bianchi)).im;

                            let ab = mat_mul_par(5, 5, 5, &f_fld[x][nu][rho], &div_f[x][sig]);
                            let ba = mat_mul_par(5, 5, 5, &div_f[x][sig], &f_fld[x][nu][rho]);
                            let comm: Vec<C64> = (0..25).map(|k| ab[k].sub(ba[k])).collect();
                            let anti: Vec<C64> = (0..25).map(|k| ab[k].add(ba[k])).collect();
                            c_out[1] += sgn * mat_trace(5, &mat_mul_par(5, 5, 5, e_mu, &comm)).re;
                            c_out[2] += sgn * mat_trace(5, &mat_mul_par(5, 5, 5, e_mu, &anti)).im;
                        }
                    }
                }
            }
        }
        c_out
    };

    let eval_anomaly_from_proj = |p10: &[C64], p5: &[C64]| -> (f64, f64) {
        let mut a5 = C64::ZERO;
        let mut a10 = C64::ZERO;
        for x in 0..16 {
            let th = z4.theta_coords[x];
            let coeff = 0.7 * (th[0] + 0.4).cos() + 0.5 * (th[1] + 0.2).sin();
            let x5: Vec<C64> = gens[23].iter().map(|z| z.scale(coeff)).collect();
            let xr5 = su5_rep_fivebar_alg(&x5);
            let xr10 = su5_rep_ten_alg(&x5);
            for s in 0..4 {
                for a in 0..5 {
                    let row = (x * 4 + s) * 5 + a;
                    for b in 0..5 {
                        let col = (x * 4 + s) * 5 + b;
                        a5 = a5.add(p5[row * 320 + col].mul(xr5[b * 5 + a]));
                    }
                }
                for a in 0..10 {
                    let row = (x * 4 + s) * 10 + a;
                    for b in 0..10 {
                        let col = (x * 4 + s) * 10 + b;
                        a10 = a10.add(p10[row * 640 + col].mul(xr10[b * 10 + a]));
                    }
                }
            }
        }
        let an5 = C64::new(0.0, -1.0).mul(a5).re;
        let an10 = C64::new(0.0, -1.0).mul(a10).re;
        (an10, an5)
    };

    let build_block_diag_x = |is_ten: bool| -> Vec<C64> {
        let nc = if is_ten { 10usize } else { 5usize };
        let dim = 16 * 4 * nc;
        let mut x_full = vec![C64::ZERO; dim * dim];
        for x in 0..16 {
            let th = z4.theta_coords[x];
            let coeff = 0.7 * (th[0] + 0.4).cos() + 0.5 * (th[1] + 0.2).sin();
            let x5: Vec<C64> = gens[23].iter().map(|z| z.scale(coeff)).collect();
            let xr = if is_ten {
                su5_rep_ten_alg(&x5)
            } else {
                su5_rep_fivebar_alg(&x5)
            };
            for s in 0..4 {
                for a in 0..nc {
                    let row = (x * 4 + s) * nc + a;
                    for b in 0..nc {
                        let col = (x * 4 + s) * nc + b;
                        x_full[row * dim + col] = xr[a * nc + b];
                    }
                }
            }
        }
        x_full
    };

    let x_full_10 = build_block_diag_x(true);
    let x_full_5 = build_block_diag_x(false);

    let h = 1e-3;
    let inv2h = 0.5 / h;
    let q_modes: &[usize] = if smoke { &[1] } else { &[0, 1] };
    let n_planes = 6usize;
    let mut sectors = Vec::with_capacity(q_modes.len());

    for &q_mode in q_modes {
        let sector_q = if q_mode == 0 { 0 } else { 2 };
        let l0_base = eval_links(q_mode, 0.4, 0.0, 0.0, 0);
        let build_p = |is_ten: bool, ls: &[[Vec<C64>; 4]]| -> Vec<C64> {
            let nc = if is_ten { 10 } else { 5 };
            let dim = 16 * 4 * nc;
            let hw = build_hw(&z4, nc, 1.0, 1.4, |x, _, h_idx, _, _, _| {
                if is_ten {
                    su5_rep_ten_grp(&ls[x][h_idx])
                } else {
                    su5_rep_fivebar_grp(&ls[x][h_idx])
                }
            });
            overlap_projector_ns(dim, &hw).0
        };
        let p10_0 = build_p(true, &l0_base);
        let p5_0 = build_p(false, &l0_base);
        let mut p10_p_plane0 = Vec::new();
        let mut p10_m_plane0 = Vec::new();
        let mut p5_p_plane0 = Vec::new();
        let mut p5_m_plane0 = Vec::new();

        let mut om_vec = Vec::with_capacity(n_planes);
        let mut dc_mat = Vec::with_capacity(n_planes);
        for p_idx in 0..n_planes {
            let l1p = eval_links(q_mode, 0.4, h, 0.0, p_idx);
            let l1m = eval_links(q_mode, 0.4, -h, 0.0, p_idx);
            let l2p = eval_links(q_mode, 0.4, 0.0, h, p_idx);
            let l2m = eval_links(q_mode, 0.4, 0.0, -h, p_idx);

            let get_eta = |lp: &[[Vec<C64>; 4]],
                           lm: &[[Vec<C64>; 4]],
                           lc: &[[Vec<C64>; 4]]|
             -> Vec<[Vec<C64>; 4]> {
                (0..16)
                    .map(|x| {
                        let mut arr = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
                        for mu in 0..4 {
                            let du: Vec<C64> = (0..25)
                                .map(|k| lp[x][mu][k].sub(lm[x][mu][k]).scale(inv2h))
                                .collect();
                            arr[mu] = mat_mul_par(5, 5, 5, &du, &mat_adj(5, 5, &lc[x][mu]));
                        }
                        arr
                    })
                    .collect()
            };

            let l1p2p = eval_links(q_mode, 0.4, h, h, p_idx);
            let l1p2m = eval_links(q_mode, 0.4, h, -h, p_idx);
            let l1m2p = eval_links(q_mode, 0.4, -h, h, p_idx);
            let l1m2m = eval_links(q_mode, 0.4, -h, -h, p_idx);

            let c2_at_1p = eval_local_1forms(&l1p, &get_eta(&l1p2p, &l1p2m, &l1p));
            let c2_at_1m = eval_local_1forms(&l1m, &get_eta(&l1m2p, &l1m2m, &l1m));
            let c1_at_2p = eval_local_1forms(&l2p, &get_eta(&l1p2p, &l1m2p, &l2p));
            let c1_at_2m = eval_local_1forms(&l2m, &get_eta(&l1p2m, &l1m2m, &l2m));
            let mut dc = [0.0f64; 4];
            for i in 0..4 {
                dc[i] =
                    (c2_at_1p[i] - c2_at_1m[i]) * inv2h - (c1_at_2p[i] - c1_at_2m[i]) * inv2h;
            }
            dc_mat.push(dc);

            let eval_om = |dim: usize,
                           p0: &[C64],
                           p1p: &[C64],
                           p1m: &[C64],
                           p2p: &[C64],
                           p2m: &[C64]|
             -> f64 {
                let d1: Vec<C64> = (0..(dim * dim))
                    .map(|i| p1p[i].sub(p1m[i]).scale(inv2h))
                    .collect();
                let d2: Vec<C64> = (0..(dim * dim))
                    .map(|i| p2p[i].sub(p2m[i]).scale(inv2h))
                    .collect();
                let m12 = mat_mul_par(dim, dim, dim, &d1, &d2);
                let m21 = mat_mul_par(dim, dim, dim, &d2, &d1);
                let comm: Vec<C64> = (0..(dim * dim)).map(|i| m12[i].sub(m21[i])).collect();
                C64::I
                    .mul(mat_trace(dim, &mat_mul_par(dim, dim, dim, p0, &comm)))
                    .re
            };
            let p10_1p = build_p(true, &l1p);
            let p10_1m = build_p(true, &l1m);
            let p10_2p = build_p(true, &l2p);
            let p10_2m = build_p(true, &l2m);
            let o10 = eval_om(640, &p10_0, &p10_1p, &p10_1m, &p10_2p, &p10_2m);

            let p5_1p = build_p(false, &l1p);
            let p5_1m = build_p(false, &l1m);
            let p5_2p = build_p(false, &l2p);
            let p5_2m = build_p(false, &l2m);
            let o5 = eval_om(320, &p5_0, &p5_1p, &p5_1m, &p5_2p, &p5_2m);

            if p_idx == 0 {
                p10_p_plane0 = p10_1p;
                p10_m_plane0 = p10_1m;
                p5_p_plane0 = p5_1p;
                p5_m_plane0 = p5_1m;
            }
            om_vec.push((o10, o5, o10 + o5));
        }

        let mut ata = [[0.0f64; 4]; 4];
        let mut aty = [0.0f64; 4];
        let mut y_norm2 = 0.0;
        for p in 0..n_planes {
            let y = om_vec[p].2;
            y_norm2 += y * y;
            for i in 0..4 {
                aty[i] += dc_mat[p][i] * y;
                for j in 0..4 {
                    ata[i][j] += dc_mat[p][i] * dc_mat[p][j];
                }
            }
        }
        let mut b = aty;
        let mut m = ata;
        for i in 0..4 {
            m[i][i] += 1e-18;
        }
        for k in 0..4 {
            let mut piv = k;
            for i in (k + 1)..4 {
                if m[i][k].abs() > m[piv][k].abs() {
                    piv = i;
                }
            }
            m.swap(k, piv);
            b.swap(k, piv);
            let d = m[k][k];
            for j in k..4 {
                m[k][j] /= d;
            }
            b[k] /= d;
            for i in 0..4 {
                if i == k {
                    continue;
                }
                let f = m[i][k];
                for j in k..4 {
                    m[i][j] -= f * m[k][j];
                }
                b[i] -= f * b[k];
            }
        }
        let mut res2 = 0.0;
        let mut planes = Vec::with_capacity(n_planes);
        for p in 0..n_planes {
            let pred: f64 = (0..4).map(|i| dc_mat[p][i] * b[i]).sum();
            let err = om_vec[p].2 - pred;
            res2 += err * err;
            planes.push(LocalCountertermPlaneRow {
                plane_index: p,
                omega_10: om_vec[p].0,
                omega_5bar: om_vec[p].1,
                omega_sum: om_vec[p].2,
                d_c_loc_fit: pred,
                residual: err,
            });
        }
        let rel_res = (res2 / y_norm2.max(1e-30)).sqrt();

        // Local gauge anomaly & direct mixed-plane identity Omega(delta_w, delta_phys) = d_phys A(w)
        let (an10, an5) = eval_anomaly_from_proj(&p10_0, &p5_0);
        let (an10_p, an5_p) = eval_anomaly_from_proj(&p10_p_plane0, &p5_p_plane0);
        let (an10_m, an5_m) = eval_anomaly_from_proj(&p10_m_plane0, &p5_m_plane0);
        let dphys_anom_sum = ((an10_p + an5_p) - (an10_m + an5_m)) * inv2h;

        let mixed_omega = |dim: usize, p0: &[C64], pp: &[C64], pm: &[C64], xf: &[C64]| -> f64 {
            let dp: Vec<C64> = (0..(dim * dim))
                .map(|i| pp[i].sub(pm[i]).scale(inv2h))
                .collect();
            let xp = mat_mul_par(dim, dim, dim, xf, p0);
            let px = mat_mul_par(dim, dim, dim, p0, xf);
            let dw_p: Vec<C64> = (0..(dim * dim)).map(|i| xp[i].sub(px[i])).collect();
            let c1 = mat_mul_par(dim, dim, dim, &dw_p, &dp);
            let c2 = mat_mul_par(dim, dim, dim, &dp, &dw_p);
            let comm: Vec<C64> = (0..(dim * dim)).map(|i| c1[i].sub(c2[i])).collect();
            C64::I
                .mul(mat_trace(dim, &mat_mul_par(dim, dim, dim, p0, &comm)))
                .re
        };
        let mixed_om_sum = mixed_omega(640, &p10_0, &p10_p_plane0, &p10_m_plane0, &x_full_10)
            + mixed_omega(320, &p5_0, &p5_p_plane0, &p5_m_plane0, &x_full_5);

        sectors.push(LocalCountertermSectorReport {
            lattice: "Z^4_L2".to_string(),
            sector_q,
            num_planes: n_planes,
            num_local_basis: 4,
            l2_relative_residual: rel_res,
            variance_explained_percent: 100.0 * (1.0 - rel_res * rel_res).max(0.0),
            variance_residual_percent: 100.0 * rel_res * rel_res,
            anomaly_10: an10,
            anomaly_5bar: an5,
            anomaly_sum: an10 + an5,
            mixed_plane_omega_sum: mixed_om_sum,
            mixed_plane_dphys_anomaly_sum: dphys_anom_sum,
            mixed_plane_identity_abs_diff: (mixed_om_sum - dphys_anom_sum).abs(),
            planes,
        });
    }

    // Invert r = (1 + 3 alpha)/(-1 + alpha) => alpha = -(1 + r)/(3 - r)
    let infer_alpha = |r: f64| -(1.0 + r) / (3.0 - r);
    let tr_mixing_check = TrMixingCheck {
        observed_d4_q2_ratio_lambda_0125: d4_q2_ratio,
        inferred_alpha_d4: infer_alpha(d4_q2_ratio),
        exact_formula_at_minus_one_eleventh: (1.0 + 3.0 * (-1.0 / 11.0)) / (-1.0 - 1.0 / 11.0),
        observed_z4_q2_ratio_lambda_0125: z4_q2_ratio,
        inferred_alpha_z4: infer_alpha(z4_q2_ratio),
    };

    CountertermD4Z4Report {
        sectors,
        tr_mixing_check,
    }
}
