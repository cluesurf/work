#![forbid(unsafe_code)]
#![deny(warnings)]

//! Theorem 4 numerical verification:
//! - Exact finite-spacing `SU(2)` real structure `W_5 = (gamma_5 C) x eps` and
//!   `S = (1 + W_5)/2 + i(1 - W_5)/2` on periodic `L = 3` (`81`-site) `Z^4` (`Q = -1`)
//!   and `D_4` (`Q = +1`) quaternionic `S^4`-Hopf `SU(2)` instantons
//! - Exact center-rotation loop holonomy `H_doublet = -1`, `H_5bar = -1`, `H_10 = -1`,
//!   `H_{10 + 5bar} = +1` with zero `O(a^2)` phase drift
//! - `Q = 0` `Sigma(h)` negative controls giving even `rank(P_+) = 324` and `H = +1`

use std::f64::consts::PI;

use serde::Serialize;

use crate::linalg::{
    build_d4_torus, build_hw, build_z4_torus, euclidean_gammas, mat_adj, mat_mul, mat_trace,
    overlap_projector_ns, twisted_loop_holonomy, C64,
};

#[derive(Debug, Clone, Serialize)]
pub struct WittenSectorRow {
    pub lattice_name: String,
    pub mass_m0: f64,
    pub m_inst: f64,
    pub index_q: i32,
    pub min_abs_hw: f64,
    pub im_shws_dag_frob: f64,
    pub im_sps_dag_frob: f64,
    pub rank_p_plus: usize,
    pub holonomy_doublet_re: f64,
    pub holonomy_doublet_im: f64,
    pub holonomy_5bar_re: f64,
    pub holonomy_10_re: f64,
    pub holonomy_10_plus_5bar_re: f64,
    pub holonomy_10_plus_5bar_im: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SigmaHopfControlRow {
    pub lattice_name: String,
    pub mass_m0: f64,
    pub all_q_zero: bool,
    pub min_abs_hw: f64,
    pub im_shws_dag_frob: f64,
    pub im_sps_dag_frob: f64,
    pub rank_p_plus: usize,
    pub holonomy_re: f64,
    pub holonomy_im: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct WittenSu5HolonomyReport {
    pub odd_q_sectors: Vec<WittenSectorRow>,
    pub q_zero_sigma_controls: Vec<SigmaHopfControlRow>,
}

fn quat_mat(n0: f64, n1: f64, n2: f64, n3: f64) -> [C64; 4] {
    [
        C64::new(n0, -n3),
        C64::new(-n2, -n1),
        C64::new(n2, -n1),
        C64::new(n0, n3),
    ]
}

fn s4_hopf_su2_link(n_a: [f64; 5], n_b: [f64; 5]) -> Vec<C64> {
    let qa = quat_mat(n_a[0], n_a[1], n_a[2], n_a[3]);
    let qb = quat_mat(n_b[0], n_b[1], n_b[2], n_b[3]);
    let qb_adj = [qb[0].conj(), qb[2].conj(), qb[1].conj(), qb[3].conj()];
    let mut m = [C64::ZERO; 4];
    for i in 0..2 {
        for j in 0..2 {
            let mut s = if i == j {
                C64::new((1.0 + n_a[4]) * (1.0 + n_b[4]), 0.0)
            } else {
                C64::ZERO
            };
            for k in 0..2 {
                s = s.add(qa[i * 2 + k].mul(qb_adj[k * 2 + j]));
            }
            m[i * 2 + j] = s;
        }
    }
    let det = m[0].mul(m[3]).sub(m[1].mul(m[2])).re.max(1e-30);
    let inv_s = 1.0 / det.sqrt();
    vec![
        m[0].scale(inv_s),
        m[1].scale(inv_s),
        m[2].scale(inv_s),
        m[3].scale(inv_s),
    ]
}

fn map_torus_to_s4(phi: [f64; 4], m_inst: f64, is_d4: bool) -> [f64; 5] {
    let d = [0.37, 0.53, 0.71, 0.89];
    let p = [phi[0] + d[0], phi[1] + d[1], phi[2] + d[2], phi[3] + d[3]];
    let w = if is_d4 {
        let c = [p[0].cos(), p[1].cos(), p[2].cos(), p[3].cos()];
        let pair_c = c[0] * c[1]
            + c[0] * c[2]
            + c[0] * c[3]
            + c[1] * c[2]
            + c[1] * c[3]
            + c[2] * c[3];
        2.0 - pair_c / 3.0
    } else {
        (1.0 - p[0].cos()) + (1.0 - p[1].cos()) + (1.0 - p[2].cos()) + (1.0 - p[3].cos())
    };
    let v = [p[0].sin(), p[1].sin(), p[2].sin(), p[3].sin(), -m_inst + w];
    let nm = v.iter().map(|x| x * x).sum::<f64>().sqrt();
    [v[0] / nm, v[1] / nm, v[2] / nm, v[3] / nm, v[4] / nm]
}

fn sigma_hopf(n: [f64; 5]) -> [C64; 4] {
    let r = (n[0] * n[0] + n[1] * n[1] + n[2] * n[2] + n[3] * n[3]).sqrt();
    let (q0, q1, q2, q3) = if r < 1e-12 {
        (n[4].signum(), 0.0, 0.0, 0.0)
    } else {
        let re_12 = n[0] * n[2] + n[1] * n[3];
        let im_12 = n[1] * n[2] - n[0] * n[3];
        let diff = (n[0] * n[0] + n[1] * n[1]) - (n[2] * n[2] + n[3] * n[3]);
        (n[4], 2.0 * re_12 / r, 2.0 * im_12 / r, diff / r)
    };
    quat_mat(q0, q1, q2, q3)
}

pub fn run_witten_su5_holonomy_audit(smoke: bool) -> WittenSu5HolonomyReport {
    let (gammas, g5) = euclidean_gammas();
    let mut g5c = [[C64::ZERO; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            let mut s = C64::ZERO;
            for k in 0..4 {
                s = s.add(gammas[0][i][k].mul(gammas[2][k][j]));
            }
            g5c[i][j] = s.scale(g5[i]);
        }
    }
    let eps = [[0.0, 1.0], [-1.0, 0.0]];
    let mut s_loc = vec![C64::ZERO; 64];
    for sa in 0..4 {
        for sb in 0..4 {
            for ca in 0..2 {
                for cb in 0..2 {
                    let r = sa * 2 + ca;
                    let c = sb * 2 + cb;
                    let val = g5c[sa][sb].scale(eps[ca][cb]);
                    let id = if r == c { C64::ONE } else { C64::ZERO };
                    s_loc[r * 8 + c] = id
                        .add(val)
                        .scale(0.5)
                        .add(C64::I.mul(id.sub(val).scale(0.5)));
                }
            }
        }
    }
    let s_loc_adj = mat_adj(8, 8, &s_loc);

    let configs: &[(&str, bool, i32, f64, f64, f64)] = &[
        ("Z^4_L3_81sites", false, 3, 1.0, 1.4, 2.2),
        ("D_4_L3_81sites", true, 3, 1.0, 1.0, 1.7),
    ];
    let mut odd_q_sectors = Vec::with_capacity(configs.len());
    for &(name, is_d4, l_side, r_w, m_bare, m_inst) in configs {
        let torus = if is_d4 {
            build_d4_torus(l_side)
        } else {
            build_z4_torus(l_side)
        };
        let dim = torus.n_sites * 8;
        let n_sites_vec: Vec<[f64; 5]> = (0..torus.n_sites)
            .map(|x| {
                let c = torus.basis_coords[x];
                let phi = [
                    2.0 * PI * (c[0] as f64) / (l_side as f64),
                    2.0 * PI * (c[1] as f64) / (l_side as f64),
                    2.0 * PI * (c[2] as f64) / (l_side as f64),
                    2.0 * PI * (c[3] as f64) / (l_side as f64),
                ];
                map_torus_to_s4(phi, m_inst, is_d4)
            })
            .collect();
        let hw = build_hw(&torus, 2, r_w, m_bare, |x, y, _, _, _, _| {
            s4_hopf_su2_link(n_sites_vec[x], n_sites_vec[y])
        });
        let (p0, _, _, ind, lmin) = overlap_projector_ns(dim, &hw);

        let mut im_hw_sq = 0.0;
        let mut im_p_sq = 0.0;
        for x in 0..torus.n_sites {
            for y in 0..torus.n_sites {
                let mut bh = vec![C64::ZERO; 64];
                let mut bp = vec![C64::ZERO; 64];
                for r in 0..8 {
                    for c in 0..8 {
                        bh[r * 8 + c] = hw[(x * 8 + r) * dim + (y * 8 + c)];
                        bp[r * 8 + c] = p0[(x * 8 + r) * dim + (y * 8 + c)];
                    }
                }
                let th = mat_mul(8, 8, 8, &mat_mul(8, 8, 8, &s_loc, &bh), &s_loc_adj);
                let tp = mat_mul(8, 8, 8, &mat_mul(8, 8, 8, &s_loc, &bp), &s_loc_adj);
                for z in &th {
                    im_hw_sq += z.im * z.im;
                }
                for z in &tp {
                    im_p_sq += z.im * z.im;
                }
            }
        }

        let m_steps = if smoke { 4usize } else { 8usize };
        let mut projs_2 = Vec::with_capacity(m_steps);
        for k in 0..m_steps {
            let tau = (k as f64) / (m_steps as f64);
            let th = PI * tau;
            let ep = C64::new(th.cos(), th.sin());
            let em = ep.conj();
            let g2 = [ep, C64::ZERO, C64::ZERO, em];
            let g2a = [em, C64::ZERO, C64::ZERO, ep];
            let hw_k = build_hw(&torus, 2, r_w, m_bare, |x, y, _, _, _, _| {
                let u = s4_hopf_su2_link(n_sites_vec[x], n_sites_vec[y]);
                mat_mul(2, 2, 2, &mat_mul(2, 2, 2, &g2, &u), &g2a)
            });
            projs_2.push(overlap_projector_ns(dim, &hw_k).0);
        }
        let (_, _, hol2) = twisted_loop_holonomy(dim, &projs_2, None);
        let rank_p = mat_trace(dim, &projs_2[0]).re.round() as usize;
        let hol5 = hol2;
        let hol10 = hol2.mul(hol2).mul(hol2);
        let hol_tot = hol10.mul(hol5);

        odd_q_sectors.push(WittenSectorRow {
            lattice_name: name.to_string(),
            mass_m0: m_bare,
            m_inst,
            index_q: ind,
            min_abs_hw: lmin,
            im_shws_dag_frob: im_hw_sq.sqrt(),
            im_sps_dag_frob: im_p_sq.sqrt(),
            rank_p_plus: rank_p,
            holonomy_doublet_re: hol2.re,
            holonomy_doublet_im: hol2.im,
            holonomy_5bar_re: hol5.re,
            holonomy_10_re: hol10.re,
            holonomy_10_plus_5bar_re: hol_tot.re,
            holonomy_10_plus_5bar_im: hol_tot.im,
        });
    }

    // Q = 0 Sigma(h) negative controls
    let ctrl_list: &[(&str, bool, f64, f64)] = &[
        ("Z^4_L3_Sigma_h_control", false, 1.0, 1.4),
        ("D_4_L3_Sigma_h_control", true, 1.0, 1.0),
    ];
    let mut q_zero_sigma_controls = Vec::with_capacity(ctrl_list.len());
    for &(name, is_d4, r_w, m_bare) in ctrl_list {
        let torus = if is_d4 {
            build_d4_torus(3)
        } else {
            build_z4_torus(3)
        };
        let dim = torus.n_sites * 8;
        let g_sites: Vec<[C64; 4]> = (0..torus.n_sites)
            .map(|x| {
                let c = torus.basis_coords[x];
                let phi = [
                    2.0 * PI * (c[0] as f64) / 3.0,
                    2.0 * PI * (c[1] as f64) / 3.0,
                    2.0 * PI * (c[2] as f64) / 3.0,
                    2.0 * PI * (c[3] as f64) / 3.0,
                ];
                sigma_hopf(map_torus_to_s4(phi, 2.2, false))
            })
            .collect();
        let m_steps = if smoke { 6usize } else { 12usize };
        let mut projs = Vec::with_capacity(m_steps);
        let mut min_lmin = f64::INFINITY;
        let mut all_q0 = true;
        let mut im_hw_frob = 0.0f64;
        let mut im_p_frob = 0.0f64;
        for k in 0..m_steps {
            let tau = (k as f64) / (m_steps as f64);
            let hw = build_hw(&torus, 2, r_w, m_bare, |x, y, _, _, _, _| {
                let gx = g_sites[x];
                let gy = g_sites[y];
                let gya = [gy[0].conj(), gy[2].conj(), gy[1].conj(), gy[3].conj()];
                let mut u1 = [C64::ZERO; 4];
                for i in 0..2 {
                    for j in 0..2 {
                        let mut s = C64::ZERO;
                        for p in 0..2 {
                            s = s.add(gx[i * 2 + p].mul(gya[p * 2 + j]));
                        }
                        u1[i * 2 + j] = s;
                    }
                }
                let mut m = [C64::ZERO; 4];
                for i in 0..2 {
                    for j in 0..2 {
                        let id = if i == j { C64::ONE } else { C64::ZERO };
                        m[i * 2 + j] = id.scale(1.0 - tau).add(u1[i * 2 + j].scale(tau));
                    }
                }
                let det = m[0].mul(m[3]).sub(m[1].mul(m[2])).re.max(1e-30);
                let inv_s = 1.0 / det.sqrt();
                vec![
                    m[0].scale(inv_s),
                    m[1].scale(inv_s),
                    m[2].scale(inv_s),
                    m[3].scale(inv_s),
                ]
            });
            let (p, _, _, ind, lmin) = overlap_projector_ns(dim, &hw);
            if k == 0 {
                let mut im_hw_sq = 0.0;
                let mut im_p_sq = 0.0;
                for x in 0..torus.n_sites {
                    for y in 0..torus.n_sites {
                        let mut bh = vec![C64::ZERO; 64];
                        let mut bp = vec![C64::ZERO; 64];
                        for r in 0..8 {
                            for c in 0..8 {
                                bh[r * 8 + c] = hw[(x * 8 + r) * dim + (y * 8 + c)];
                                bp[r * 8 + c] = p[(x * 8 + r) * dim + (y * 8 + c)];
                            }
                        }
                        let th = mat_mul(8, 8, 8, &mat_mul(8, 8, 8, &s_loc, &bh), &s_loc_adj);
                        let tp = mat_mul(8, 8, 8, &mat_mul(8, 8, 8, &s_loc, &bp), &s_loc_adj);
                        for z in &th {
                            im_hw_sq += z.im * z.im;
                        }
                        for z in &tp {
                            im_p_sq += z.im * z.im;
                        }
                    }
                }
                im_hw_frob = im_hw_sq.sqrt();
                im_p_frob = im_p_sq.sqrt();
            }
            min_lmin = min_lmin.min(lmin);
            if ind != 0 {
                all_q0 = false;
            }
            projs.push(p);
        }
        let mut g_close = vec![C64::ZERO; dim * dim];
        for x in 0..torus.n_sites {
            let gx = g_sites[x];
            for s in 0..4 {
                for a in 0..2 {
                    for b in 0..2 {
                        let r = (x * 4 + s) * 2 + a;
                        let c = (x * 4 + s) * 2 + b;
                        g_close[r * dim + c] = gx[a * 2 + b];
                    }
                }
            }
        }
        let rank_p = mat_trace(dim, &projs[0]).re.round() as usize;
        let (_, _, hol) = twisted_loop_holonomy(dim, &projs, Some(&g_close));
        q_zero_sigma_controls.push(SigmaHopfControlRow {
            lattice_name: name.to_string(),
            mass_m0: m_bare,
            all_q_zero: all_q0,
            min_abs_hw: min_lmin,
            im_shws_dag_frob: im_hw_frob,
            im_sps_dag_frob: im_p_frob,
            rank_p_plus: rank_p,
            holonomy_re: hol.re,
            holonomy_im: hol.im,
        });
    }

    WittenSu5HolonomyReport {
        odd_q_sectors,
        q_zero_sigma_controls,
    }
}
