#![forbid(unsafe_code)]
#![deny(warnings)]

//! Theorem 5 numerical verification:
//! - Exact 2D `4 x 4` `U(1)` `Q = +1` Polar Co-Isometry Trivialization verification
//!   (`W W^dag = P_5^-`, `W^dag W = P_perp`, `Omega(P_+) = Omega(P_ZM) + Omega(P_perp)`,
//!   `Omega(P_perp) = i Tr(d1 W d2 W^dag - d2 W d1 W^dag) = curl(alpha_pol)`)
//! - Matched 4D `L = 2` (`16`-site) `D_4` vs `Z^4` `SU(5)` `10` and `5bar` Lüscher curvature
//!   and orthogonal `P_ZM + P_perp` decomposition in `Q = 0` and `Q = 2` (capturing the 2.2M:1
//!   `O(1)` cancellation in `D_4` `Q = 2` `10` and honest `D_4` vs `Z^4` comparison)

use std::f64::consts::PI;

use serde::Serialize;

use crate::linalg::{
    build_d4_torus, build_hw, build_z4_torus, euclidean_gammas, hermitian_eig, make_matched_link,
    mat_adj, mat_mul, mat_mul_par, mat_trace, overlap_projector_ns, su5_generators,
    su5_rep_fivebar_grp, su5_rep_ten_grp, vaxpy, vdot, vnorm, LatticeTorus, C64,
};

#[derive(Debug, Clone, Serialize)]
pub struct PolarCoisometry2DCheck {
    pub index_q: i32,
    pub err_w_wdag_minus_p5m: f64,
    pub err_wdag_w_minus_pperp: f64,
    pub omega_total: f64,
    pub omega_zm: f64,
    pub omega_perp: f64,
    pub additivity_abs_error: f64,
    pub d_alpha_pol_trace: f64,
    pub d_alpha_pol_diff: f64,
    pub explicit_curl_alpha_pol: f64,
    pub explicit_curl_diff: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Matched4DRepCurvature {
    pub lambda: f64,
    pub lattice: String,
    pub sector_q: i32,
    pub ind_10: i32,
    pub ind_5bar: i32,
    pub omega_10_total: f64,
    pub omega_10_zm: f64,
    pub omega_10_perp: f64,
    pub split_err_10: f64,
    pub omega_5bar_total: f64,
    pub omega_5bar_zm: f64,
    pub omega_5bar_perp: f64,
    pub split_err_5bar: f64,
    pub omega_sum: f64,
    pub ratio_10_over_5bar: f64,
    pub cancellation_ratio_10_zm_over_tot: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MatchedD4VsZ4SummaryRow {
    pub sector_q: i32,
    pub lambda: f64,
    pub d4_sum: f64,
    pub z4_sum: f64,
    pub abs_z4_over_d4_sum: f64,
    pub d4_ratio_10_over_5bar: f64,
    pub z4_ratio_10_over_5bar: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct PolarCurvatureReport {
    pub polar_2d_check: PolarCoisometry2DCheck,
    pub matched_4d_rows: Vec<Matched4DRepCurvature>,
    pub d4_vs_z4_summary: Vec<MatchedD4VsZ4SummaryRow>,
}

pub fn run_polar_2d_check() -> PolarCoisometry2DCheck {
    let l = 4usize;
    let ns = l * l;
    let dim = 2 * ns;
    let g0 = [[C64::ZERO, C64::ONE], [C64::ONE, C64::ZERO]];
    let g1 = [[C64::ZERO, C64::new(0.0, -1.0)], [C64::I, C64::ZERO]];
    let g5 = [1.0f64, -1.0f64];

    let build_all = |s1: f64, s2: f64| -> (Vec<C64>, Vec<C64>, Vec<C64>, Vec<C64>, i32) {
        let phi0 = -2.0 * PI / (ns as f64);
        let mut dw = vec![C64::ZERO; dim * dim];
        let m0 = 1.0f64;
        for x in 0..l {
            for y in 0..l {
                let id = x * l + y;
                for s in 0..2 {
                    dw[(id * 2 + s) * dim + (id * 2 + s)] = C64::new(2.0 - m0, 0.0);
                }
                let ax = s1 * (2.0 * PI * (y as f64) / (l as f64)).sin()
                    + 0.3 * s2 * (2.0 * PI * (x as f64) / (l as f64)).cos()
                    + 0.25 * (2.0 * PI * ((x + y) as f64) / (l as f64)).sin();
                let ux_ang = (if x == l - 1 {
                    -(phi0 * (l as f64) * (y as f64))
                } else {
                    0.0
                }) + ax;
                let ux = C64::new(ux_ang.cos(), ux_ang.sin());
                let ay = s2 * (2.0 * PI * (x as f64) / (l as f64)).sin()
                    + 0.4 * s1 * (2.0 * PI * ((x + 2 * y) as f64) / (l as f64)).cos()
                    + 0.2 * (2.0 * PI * (x as f64) / (l as f64)).cos();
                let uy_ang = phi0 * (x as f64) + ay;
                let uy = C64::new(uy_ang.cos(), uy_ang.sin());
                let nx = ((x + 1) % l) * l + y;
                let ny = x * l + ((y + 1) % l);
                for sa in 0..2 {
                    for sb in 0..2 {
                        let id2 = if sa == sb { C64::ONE } else { C64::ZERO };
                        let fx = g0[sa][sb].sub(id2).scale(0.5).mul(ux);
                        let bx = g0[sa][sb].scale(-1.0).sub(id2).scale(0.5).mul(ux.conj());
                        dw[(id * 2 + sa) * dim + (nx * 2 + sb)] =
                            dw[(id * 2 + sa) * dim + (nx * 2 + sb)].add(fx);
                        dw[(nx * 2 + sa) * dim + (id * 2 + sb)] =
                            dw[(nx * 2 + sa) * dim + (id * 2 + sb)].add(bx);

                        let fy = g1[sa][sb].sub(id2).scale(0.5).mul(uy);
                        let by = g1[sa][sb].scale(-1.0).sub(id2).scale(0.5).mul(uy.conj());
                        dw[(id * 2 + sa) * dim + (ny * 2 + sb)] =
                            dw[(id * 2 + sa) * dim + (ny * 2 + sb)].add(fy);
                        dw[(ny * 2 + sa) * dim + (id * 2 + sb)] =
                            dw[(ny * 2 + sa) * dim + (id * 2 + sb)].add(by);
                    }
                }
            }
        }
        let mut hw = vec![C64::ZERO; dim * dim];
        for r in 0..dim {
            let sg = g5[r % 2];
            for c in 0..dim {
                hw[r * dim + c] = dw[r * dim + c].scale(sg);
            }
        }
        let (vals, vecs) = hermitian_eig(dim, &hw);
        let mut sgn = vec![C64::ZERO; dim * dim];
        let mut tr_s = 0.0;
        for (k, &lam) in vals.iter().enumerate() {
            let s = if lam >= 0.0 { 1.0 } else { -1.0 };
            tr_s += s;
            for i in 0..dim {
                let vi = vecs[k][i].scale(s);
                for j in 0..dim {
                    sgn[i * dim + j] = sgn[i * dim + j].add(vi.mul(vecs[k][j].conj()));
                }
            }
        }
        let ind = (-0.5 * tr_s).round() as i32;
        let mut p_plus = vec![C64::ZERO; dim * dim];
        let mut dov = vec![C64::ZERO; dim * dim];
        for r in 0..dim {
            let sg = g5[r % 2];
            for c in 0..dim {
                let mut pp = sgn[r * dim + c].scale(-0.5);
                let mut dv = sgn[r * dim + c].scale(sg);
                if r == c {
                    pp = pp.add(C64::new(0.5, 0.0));
                    dv = dv.add(C64::ONE);
                }
                p_plus[r * dim + c] = pp;
                dov[r * dim + c] = dv;
            }
        }
        let ddagd = mat_mul(dim, dim, dim, &mat_adj(dim, dim, &dov), &dov);
        let (dvals, dvecs) = hermitian_eig(dim, &ddagd);
        assert!(ind > 0, "expected ind > 0, got {ind}");
        let mut p_zm = vec![C64::ZERO; dim * dim];
        let mut inv_sqrt = vec![C64::ZERO; dim * dim];
        for (k, &lam) in dvals.iter().enumerate() {
            if lam < 1e-10 {
                for i in 0..dim {
                    for j in 0..dim {
                        p_zm[i * dim + j] = p_zm[i * dim + j].add(dvecs[k][i].mul(dvecs[k][j].conj()));
                    }
                }
            } else {
                let isq = 1.0 / lam.sqrt();
                for i in 0..dim {
                    let vi = dvecs[k][i].scale(isq);
                    for j in 0..dim {
                        inv_sqrt[i * dim + j] =
                            inv_sqrt[i * dim + j].add(vi.mul(dvecs[k][j].conj()));
                    }
                }
            }
        }
        let p_perp: Vec<C64> = (0..(dim * dim)).map(|i| p_plus[i].sub(p_zm[i])).collect();
        let u_pol = mat_mul(dim, dim, dim, &dov, &inv_sqrt);
        let mut w_coiso = vec![C64::ZERO; dim * dim];
        for r in 0..dim {
            if g5[r % 2] < 0.0 {
                for c in 0..dim {
                    w_coiso[r * dim + c] = u_pol[r * dim + c];
                }
            }
        }
        (p_plus, p_zm, p_perp, w_coiso, ind)
    };

    let h = 1e-5f64;
    let (p0, z0, q0, w0, ind) = build_all(0.0, 0.0);
    let wwd = mat_mul(dim, dim, dim, &w0, &mat_adj(dim, dim, &w0));
    let wdw = mat_mul(dim, dim, dim, &mat_adj(dim, dim, &w0), &w0);
    let mut err_wwd = 0.0f64;
    let mut err_wdw = 0.0f64;
    for r in 0..dim {
        for c in 0..dim {
            let p5m = if r == c && g5[r % 2] < 0.0 {
                C64::ONE
            } else {
                C64::ZERO
            };
            err_wwd += wwd[r * dim + c].sub(p5m).norm_sqr();
            err_wdw += wdw[r * dim + c].sub(q0[r * dim + c]).norm_sqr();
        }
    }

    let (p1p, z1p, q1p, w1p, _) = build_all(h, 0.0);
    let (p1m, z1m, q1m, w1m, _) = build_all(-h, 0.0);
    let (p2p, z2p, q2p, w2p, _) = build_all(0.0, h);
    let (p2m, z2m, q2m, w2m, _) = build_all(0.0, -h);

    let inv2h = 0.5 / h;
    let berry = |p: &[C64], ap: &[C64], am: &[C64], bp: &[C64], bm: &[C64]| -> f64 {
        let d1: Vec<C64> = (0..(dim * dim)).map(|i| ap[i].sub(am[i]).scale(inv2h)).collect();
        let d2: Vec<C64> = (0..(dim * dim)).map(|i| bp[i].sub(bm[i]).scale(inv2h)).collect();
        let m12 = mat_mul(dim, dim, dim, &d1, &d2);
        let m21 = mat_mul(dim, dim, dim, &d2, &d1);
        let comm: Vec<C64> = (0..(dim * dim)).map(|i| m12[i].sub(m21[i])).collect();
        C64::I.mul(mat_trace(dim, &mat_mul(dim, dim, dim, p, &comm))).re
    };

    let om_tot = berry(&p0, &p1p, &p1m, &p2p, &p2m);
    let om_zm = berry(&z0, &z1p, &z1m, &z2p, &z2m);
    let om_perp = berry(&q0, &q1p, &q1m, &q2p, &q2m);

    let d1w: Vec<C64> = (0..(dim * dim)).map(|i| w1p[i].sub(w1m[i]).scale(inv2h)).collect();
    let d2w: Vec<C64> = (0..(dim * dim)).map(|i| w2p[i].sub(w2m[i]).scale(inv2h)).collect();
    let t1 = mat_trace(dim, &mat_mul(dim, dim, dim, &d1w, &mat_adj(dim, dim, &d2w)));
    let t2 = mat_trace(dim, &mat_mul(dim, dim, dim, &d2w, &mat_adj(dim, dim, &d1w)));
    let d_alpha_pol = C64::I.mul(t1.sub(t2)).re;

    let alpha_at = |s1: f64, s2: f64, dir: usize| -> f64 {
        let (_, _, _, wc, _) = build_all(s1, s2);
        let eps = 1e-5;
        let (_, _, _, wp, _) = if dir == 1 {
            build_all(s1 + eps, s2)
        } else {
            build_all(s1, s2 + eps)
        };
        let (_, _, _, wm, _) = if dir == 1 {
            build_all(s1 - eps, s2)
        } else {
            build_all(s1, s2 - eps)
        };
        let dw_adj: Vec<C64> = (0..(dim * dim))
            .map(|i| wp[i].sub(wm[i]).scale(0.5 / eps))
            .collect();
        let dw_adj = mat_adj(dim, dim, &dw_adj);
        C64::I.mul(mat_trace(dim, &mat_mul(dim, dim, dim, &wc, &dw_adj))).re
    };
    let curl_alpha = (alpha_at(h, 0.0, 2) - alpha_at(-h, 0.0, 2)) * inv2h
        - (alpha_at(0.0, h, 1) - alpha_at(0.0, -h, 1)) * inv2h;

    PolarCoisometry2DCheck {
        index_q: ind,
        err_w_wdag_minus_p5m: err_wwd.sqrt(),
        err_wdag_w_minus_pperp: err_wdw.sqrt(),
        omega_total: om_tot,
        omega_zm: om_zm,
        omega_perp: om_perp,
        additivity_abs_error: (om_tot - (om_zm + om_perp)).abs(),
        d_alpha_pol_trace: d_alpha_pol,
        d_alpha_pol_diff: (om_perp - d_alpha_pol).abs(),
        explicit_curl_alpha_pol: curl_alpha,
        explicit_curl_diff: (om_perp - curl_alpha).abs(),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_omega_and_zm_split(
    torus: &LatticeTorus,
    gens: &[Vec<C64>],
    q_mode: usize,
    lambda: f64,
    is_ten: bool,
    r_w: f64,
    m_bare: f64,
    h: f64,
) -> (f64, f64, f64, i32, f64) {
    let nc = if is_ten { 10 } else { 5 };
    let dim = torus.n_sites * 4 * nc;
    let (_, g5) = euclidean_gammas();

    let get_projs = |s1: f64, s2: f64| -> (Vec<C64>, Vec<C64>, Vec<C64>, i32) {
        let hw = build_hw(torus, nc, r_w, m_bare, |x, _, _, r, dc, dth| {
            let u5 = make_matched_link(torus, gens, q_mode, lambda, s1, s2, x, r, dc, dth);
            if is_ten {
                su5_rep_ten_grp(&u5)
            } else {
                su5_rep_fivebar_grp(&u5)
            }
        });
        let (p_plus, _, _, ind, _) = overlap_projector_ns(dim, &hw);
        let n_zm = ind.unsigned_abs() as usize;
        let p_active: Vec<C64> = if ind >= 0 {
            p_plus.clone()
        } else {
            let mut pm = vec![C64::ZERO; dim * dim];
            for r in 0..dim {
                for c in 0..dim {
                    let mut v = p_plus[r * dim + c].scale(-1.0);
                    if r == c {
                        v = v.add(C64::ONE);
                    }
                    pm[r * dim + c] = v;
                }
            }
            pm
        };
        let mut p_zm = vec![C64::ZERO; dim * dim];
        if n_zm > 0 {
            let want_g5 = if ind > 0 { 1.0 } else { -1.0 };
            let half_idx: Vec<usize> = (0..dim)
                .filter(|&r| (g5[(r / nc) % 4] - want_g5).abs() < 0.5)
                .collect();
            let hdim = half_idx.len();
            let mut m = vec![C64::ZERO; hdim * hdim];
            let mut inv = vec![C64::ZERO; hdim * hdim];
            for a in 0..hdim {
                inv[a * hdim + a] = C64::ONE;
                let ra = half_idx[a];
                for b in 0..hdim {
                    let cb = half_idx[b];
                    let mut val = p_active[ra * dim + cb].scale(-1.0);
                    if a == b {
                        val = val.add(C64::new(1.0 + 1e-10, 0.0));
                    }
                    m[a * hdim + b] = val;
                }
            }
            for i in 0..hdim {
                let mut piv = i;
                let mut max_v = m[i * hdim + i].norm_sqr();
                for r in (i + 1)..hdim {
                    let v = m[r * hdim + i].norm_sqr();
                    if v > max_v {
                        max_v = v;
                        piv = r;
                    }
                }
                if piv != i {
                    for c in 0..hdim {
                        m.swap(i * hdim + c, piv * hdim + c);
                        inv.swap(i * hdim + c, piv * hdim + c);
                    }
                }
                let d = m[i * hdim + i];
                for c in 0..hdim {
                    m[i * hdim + c] = m[i * hdim + c].div(d);
                    inv[i * hdim + c] = inv[i * hdim + c].div(d);
                }
                for r in 0..hdim {
                    if r == i {
                        continue;
                    }
                    let f = m[r * hdim + i];
                    if f.norm_sqr() == 0.0 {
                        continue;
                    }
                    for c in 0..hdim {
                        let vm = m[i * hdim + c].mul(f);
                        let vi = inv[i * hdim + c].mul(f);
                        m[r * hdim + c] = m[r * hdim + c].sub(vm);
                        inv[r * hdim + c] = inv[r * hdim + c].sub(vi);
                    }
                }
            }
            let mut q_half: Vec<Vec<C64>> = (0..n_zm)
                .map(|m_idx| {
                    let mut v = vec![C64::ZERO; hdim];
                    for i in 0..hdim {
                        let x = ((i + 1) * (m_idx + 3)) as f64 * 0.6180339887498949;
                        v[i] = C64::new(
                            (2.0 * PI * x).cos(),
                            0.37 * (2.0 * PI * x * 1.414).sin(),
                        );
                    }
                    let nm = vnorm(&v);
                    for z in &mut v {
                        *z = z.scale(1.0 / nm);
                    }
                    v
                })
                .collect();
            for _it in 0..8 {
                let mut next_q: Vec<Vec<C64>> = Vec::with_capacity(n_zm);
                for v in &q_half {
                    let mut w = vec![C64::ZERO; hdim];
                    for r in 0..hdim {
                        let mut s = C64::ZERO;
                        let row = &inv[r * hdim..(r + 1) * hdim];
                        for c in 0..hdim {
                            s = s.add(row[c].mul(v[c]));
                        }
                        w[r] = s;
                    }
                    for _pass in 0..2 {
                        for b in &next_q {
                            let d = vdot(b, &w);
                            vaxpy(&mut w, d.scale(-1.0), b);
                        }
                    }
                    let nm = vnorm(&w);
                    for z in &mut w {
                        *z = z.scale(1.0 / nm);
                    }
                    next_q.push(w);
                }
                q_half = next_q;
            }
            for vh in &q_half {
                let mut v = vec![C64::ZERO; dim];
                for a in 0..hdim {
                    v[half_idx[a]] = vh[a];
                }
                let mut w = vec![C64::ZERO; dim];
                for r in 0..dim {
                    let mut s = C64::ZERO;
                    let row = &p_active[r * dim..(r + 1) * dim];
                    for c in 0..dim {
                        s = s.add(row[c].mul(v[c]));
                    }
                    w[r] = s;
                }
                let lam = vdot(&v, &w).re;
                assert!((lam - 1.0).abs() < 1e-9, "ZM eigenvalue not 1: {lam}");
                for r in 0..dim {
                    for c in 0..dim {
                        p_zm[r * dim + c] = p_zm[r * dim + c].add(v[r].mul(v[c].conj()));
                    }
                }
            }
        }
        let p_perp: Vec<C64> = (0..(dim * dim))
            .map(|i| p_active[i].sub(p_zm[i]))
            .collect();
        (p_plus, p_zm, p_perp, ind)
    };

    let (p0, z0, q0, ind0) = get_projs(0.0, 0.0);
    let (p1p, z1p, q1p, _) = get_projs(h, 0.0);
    let (p1m, z1m, q1m, _) = get_projs(-h, 0.0);
    let (p2p, z2p, q2p, _) = get_projs(0.0, h);
    let (p2m, z2m, q2m, _) = get_projs(0.0, -h);

    let inv2h = 0.5 / h;
    let berry = |p: &[C64], ap: &[C64], am: &[C64], bp: &[C64], bm: &[C64]| -> f64 {
        let d1: Vec<C64> = (0..(dim * dim))
            .map(|i| ap[i].sub(am[i]).scale(inv2h))
            .collect();
        let d2: Vec<C64> = (0..(dim * dim))
            .map(|i| bp[i].sub(bm[i]).scale(inv2h))
            .collect();
        let m12 = mat_mul_par(dim, dim, dim, &d1, &d2);
        let m21 = mat_mul_par(dim, dim, dim, &d2, &d1);
        let comm: Vec<C64> = (0..(dim * dim)).map(|i| m12[i].sub(m21[i])).collect();
        C64::I.mul(mat_trace(dim, &mat_mul_par(dim, dim, dim, p, &comm))).re
    };

    let sgn_active = if ind0 >= 0 { 1.0 } else { -1.0 };
    let om_tot = berry(&p0, &p1p, &p1m, &p2p, &p2m);
    let om_zm = if ind0 != 0 {
        sgn_active * berry(&z0, &z1p, &z1m, &z2p, &z2m)
    } else {
        0.0
    };
    let om_perp = sgn_active * berry(&q0, &q1p, &q1m, &q2p, &q2m);
    let split_err = (om_tot - (om_zm + om_perp)).abs();
    (om_tot, om_zm, om_perp, ind0, split_err)
}

pub fn run_polar_curvature_audit(smoke: bool) -> PolarCurvatureReport {
    let polar_2d_check = run_polar_2d_check();
    let gens = su5_generators();
    let d4 = build_d4_torus(2);
    let z4 = build_z4_torus(2);
    let h = 1e-3;

    let lambdas: &[f64] = if smoke { &[0.125] } else { &[0.5, 0.25, 0.125] };
    let q_modes: &[usize] = if smoke { &[1] } else { &[0, 1] };

    let mut matched_4d_rows = Vec::new();
    let mut d4_vs_z4_summary = Vec::new();
    for &q_mode in q_modes {
        let sector_q = if q_mode == 0 { 0 } else { 2 };
        for &lambda in lambdas {
            let (d4_10, d4_10_zm, d4_10_p, i10_d4, e10_d4) =
                eval_omega_and_zm_split(&d4, &gens, q_mode, lambda, true, 1.0, 1.0, h);
            let (d4_5, d4_5_zm, d4_5_p, i5_d4, e5_d4) =
                eval_omega_and_zm_split(&d4, &gens, q_mode, lambda, false, 1.0, 1.0, h);
            let (z4_10, z4_10_zm, z4_10_p, i10_z4, e10_z4) =
                eval_omega_and_zm_split(&z4, &gens, q_mode, lambda, true, 1.0, 1.4, h);
            let (z4_5, z4_5_zm, z4_5_p, i5_z4, e5_z4) =
                eval_omega_and_zm_split(&z4, &gens, q_mode, lambda, false, 1.0, 1.4, h);

            let d4_sum = d4_10 + d4_5;
            let z4_sum = z4_10 + z4_5;
            let d4_rat = d4_10 / d4_5;
            let z4_rat = z4_10 / z4_5;

            matched_4d_rows.push(Matched4DRepCurvature {
                lambda,
                lattice: "D_4".to_string(),
                sector_q,
                ind_10: i10_d4,
                ind_5bar: i5_d4,
                omega_10_total: d4_10,
                omega_10_zm: d4_10_zm,
                omega_10_perp: d4_10_p,
                split_err_10: e10_d4,
                omega_5bar_total: d4_5,
                omega_5bar_zm: d4_5_zm,
                omega_5bar_perp: d4_5_p,
                split_err_5bar: e5_d4,
                omega_sum: d4_sum,
                ratio_10_over_5bar: d4_rat,
                cancellation_ratio_10_zm_over_tot: if d4_10.abs() > 1e-30 {
                    d4_10_zm.abs() / d4_10.abs()
                } else {
                    0.0
                },
            });
            matched_4d_rows.push(Matched4DRepCurvature {
                lambda,
                lattice: "Z^4".to_string(),
                sector_q,
                ind_10: i10_z4,
                ind_5bar: i5_z4,
                omega_10_total: z4_10,
                omega_10_zm: z4_10_zm,
                omega_10_perp: z4_10_p,
                split_err_10: e10_z4,
                omega_5bar_total: z4_5,
                omega_5bar_zm: z4_5_zm,
                omega_5bar_perp: z4_5_p,
                split_err_5bar: e5_z4,
                omega_sum: z4_sum,
                ratio_10_over_5bar: z4_rat,
                cancellation_ratio_10_zm_over_tot: if z4_10.abs() > 1e-30 {
                    z4_10_zm.abs() / z4_10.abs()
                } else {
                    0.0
                },
            });
            d4_vs_z4_summary.push(MatchedD4VsZ4SummaryRow {
                sector_q,
                lambda,
                d4_sum,
                z4_sum,
                abs_z4_over_d4_sum: if d4_sum.abs() > 1e-30 {
                    z4_sum.abs() / d4_sum.abs()
                } else {
                    0.0
                },
                d4_ratio_10_over_5bar: d4_rat,
                z4_ratio_10_over_5bar: z4_rat,
            });
        }
    }

    PolarCurvatureReport {
        polar_2d_check,
        matched_4d_rows,
        d4_vs_z4_summary,
    }
}
