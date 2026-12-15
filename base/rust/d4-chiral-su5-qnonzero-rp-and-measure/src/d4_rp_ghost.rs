#![forbid(unsafe_code)]
#![deny(warnings)]

//! Theorem 1 numerical verification:
//! - Exhaustive crystallographic hyperplane classification across all 24 `W(F_4)` reflection normals
//! - Exact `T = 128` APBC Fourier Hankel Link-RP and Site-RP spectra for 4D `Z^4`, `D_4^root`,
//!   and `D_4^proj` Wilson and overlap operators
//! - Exact `D_4^proj` (`r_W = sqrt(2), m = 0, p = 0`) ghost-pole factorization check (`cosh E_2 = 3`)
//! - Curved 4D `Z^4` (`T = 4, L_s = 2`) fixed-`Theta`-symmetric `U(1)` background propagator control

use std::f64::consts::PI;

use serde::Serialize;

use crate::linalg::{
    euclidean_gammas, extract_sub, gamma_r_mat, hermitian_eig, hermitian_sign, mat_adj,
    mat_frob_diff, mat_inv, mat_mul, C64,
};

#[derive(Debug, Clone, Serialize)]
pub struct HyperplaneClassificationReport {
    pub total_wf4_normals: usize,
    pub d4_site_reflections: usize,
    pub d4_link_reflections: usize,
    pub z4_site_reflections: usize,
    pub z4_link_reflections: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct FourDRpSpectrumRow {
    pub mass_m0: f64,
    pub momentum_label: String,
    pub z4_wilson_link_min_eig: f64,
    pub z4_wilson_site_min_eig: f64,
    pub z4_overlap_link_min_eig: f64,
    pub z4_overlap_site_min_eig: f64,
    pub d4_root_wilson_site_min_eig: f64,
    pub d4_proj_wilson_site_min_eig: f64,
    pub d4_root_overlap_site_min_eig: f64,
    pub d4_proj_overlap_site_min_eig: f64,
    pub max_hermiticity_error: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct GhostPoleCheck {
    pub r_w_proj: f64,
    pub cosh_e2_exact: f64,
    pub max_factorization_error: f64,
    pub d4_root_a2_at_pi_over_4_cube: f64,
    pub d4_proj_a2_at_zero_momentum: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CurvedBackgroundControlRow {
    pub mass_m0: f64,
    pub min_abs_hw: f64,
    pub wilson_theta_error: f64,
    pub wilson_min_k_plus: f64,
    pub wilson_min_m_link: f64,
    pub overlap_theta_error: f64,
    pub overlap_min_k_plus: f64,
    pub overlap_min_m_link: f64,
    pub shamir_l5_2_min_m_link: f64,
    pub shamir_l5_4_min_m_link: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct D4RpGhostReport {
    pub hyperplanes: HyperplaneClassificationReport,
    pub fourier_t_fft: usize,
    pub hankel_depth: usize,
    pub spectrum_rows: Vec<FourDRpSpectrumRow>,
    pub ghost_pole: GhostPoleCheck,
    pub curved_z4_controls: Vec<CurvedBackgroundControlRow>,
}

pub fn dw_z4_mom(p0: f64, p_s: [f64; 3], r_w: f64, m0: f64) -> Vec<C64> {
    let (gammas, _) = euclidean_gammas();
    let b = -m0
        + r_w
            * ((1.0 - p0.cos())
                + (1.0 - p_s[0].cos())
                + (1.0 - p_s[1].cos())
                + (1.0 - p_s[2].cos()));
    let s = [p0.sin(), p_s[0].sin(), p_s[1].sin(), p_s[2].sin()];
    let mut d = vec![C64::ZERO; 16];
    for a in 0..4 {
        d[a * 4 + a] = C64::new(b, 0.0);
        for b_i in 0..4 {
            let mut v = C64::ZERO;
            for mu in 0..4 {
                v = v.add(gammas[mu][a][b_i].mul(C64::new(0.0, s[mu])));
            }
            d[a * 4 + b_i] = d[a * 4 + b_i].add(v);
        }
    }
    d
}

pub fn dw_d4_mom(p0: f64, p_s: [f64; 3], r_w: f64, m0: f64) -> Vec<C64> {
    let (gammas, _) = euclidean_gammas();
    let c = [p0.cos(), p_s[0].cos(), p_s[1].cos(), p_s[2].cos()];
    let s = [p0.sin(), p_s[0].sin(), p_s[1].sin(), p_s[2].sin()];
    let sum_c_all = c[0] + c[1] + c[2] + c[3];
    let pair_c = c[0] * c[1]
        + c[0] * c[2]
        + c[0] * c[3]
        + c[1] * c[2]
        + c[1] * c[3]
        + c[2] * c[3];
    let b = r_w * (2.0 - pair_c / 3.0) - m0;
    let mut d = vec![C64::ZERO; 16];
    for a in 0..4 {
        d[a * 4 + a] = C64::new(b, 0.0);
        for b_i in 0..4 {
            let mut v = C64::ZERO;
            for mu in 0..4 {
                let sv = s[mu] * (sum_c_all - c[mu]) / 3.0;
                v = v.add(gammas[mu][a][b_i].mul(C64::new(0.0, sv)));
            }
            d[a * 4 + b_i] = d[a * 4 + b_i].add(v);
        }
    }
    d
}

pub fn dov_from_dw_mom(dw: &[C64]) -> Vec<C64> {
    let mut b2_s2 = 0.0;
    for j in 0..4 {
        b2_s2 += dw[j].norm_sqr();
    }
    let omega = b2_s2.sqrt();
    let mut dov = vec![C64::ZERO; 16];
    for i in 0..4 {
        for j in 0..4 {
            let mut v = dw[i * 4 + j].scale(1.0 / omega);
            if i == j {
                v = v.add(C64::ONE);
            }
            dov[i * 4 + j] = v;
        }
    }
    dov
}

pub fn hankel_rp_from_mom<F>(
    block: usize,
    t_fft: usize,
    n_hankel: usize,
    eval_f: F,
) -> (f64, f64, f64)
where
    F: Fn(f64) -> Vec<C64>,
{
    let (gammas, _) = euclidean_gammas();
    let max_dt = 2 * n_hankel + 2;
    let mut f_dt = vec![vec![C64::ZERO; block * block]; max_dt + 1];
    let inv_t = 1.0 / (t_fft as f64);
    for m in 0..t_fft {
        let p0 = (2.0 * (m as f64) + 1.0) * PI / (t_fft as f64);
        let fp = eval_f(p0);
        for dt in 0..=max_dt {
            let phase = C64::new(
                (p0 * (dt as f64)).cos() * inv_t,
                (p0 * (dt as f64)).sin() * inv_t,
            );
            let dst = &mut f_dt[dt];
            for idx in 0..(block * block) {
                dst[idx] = dst[idx].add(fp[idx].mul(phase));
            }
        }
    }
    let n_int = block / 4;
    let mut fg0 = vec![vec![C64::ZERO; block * block]; max_dt + 1];
    for dt in 0..=max_dt {
        for r in 0..block {
            for k in 0..n_int {
                for sb in 0..4 {
                    let mut sum = C64::ZERO;
                    for sc in 0..4 {
                        let gv = gammas[0][sc][sb];
                        if gv.norm_sqr() > 0.0 {
                            sum = sum.add(f_dt[dt][r * block + (k * 4 + sc)].mul(gv));
                        }
                    }
                    fg0[dt][r * block + (k * 4 + sb)] = sum;
                }
            }
        }
    }
    let h_dim = n_hankel * block;
    let mut m_link = vec![C64::ZERO; h_dim * h_dim];
    let mut m_site = vec![C64::ZERO; h_dim * h_dim];
    for t1 in 0..n_hankel {
        for t2 in 0..n_hankel {
            let bl = &fg0[t1 + t2 + 1];
            let bs = &fg0[t1 + t2 + 2];
            for r in 0..block {
                for c in 0..block {
                    m_link[(t1 * block + r) * h_dim + (t2 * block + c)] = bl[r * block + c];
                    m_site[(t1 * block + r) * h_dim + (t2 * block + c)] = bs[r * block + c];
                }
            }
        }
    }
    let herm_err = mat_frob_diff(&m_link, &mat_adj(h_dim, h_dim, &m_link))
        .max(mat_frob_diff(&m_site, &mat_adj(h_dim, h_dim, &m_site)));
    let (ev_l, _) = hermitian_eig(h_dim, &m_link);
    let (ev_s, _) = hermitian_eig(h_dim, &m_site);
    (herm_err, ev_l[0], ev_s[0])
}

pub fn classify_wf4_hyperplanes() -> HyperplaneClassificationReport {
    let mut normals: Vec<[i32; 4]> = Vec::with_capacity(24);
    for mu in 0..4 {
        let mut n = [0; 4];
        n[mu] = 1;
        normals.push(n);
    }
    for mu in 0..4 {
        for nu in (mu + 1)..4 {
            let mut n1 = [0; 4];
            n1[mu] = 1;
            n1[nu] = 1;
            normals.push(n1);
            let mut n2 = [0; 4];
            n2[mu] = 1;
            n2[nu] = -1;
            normals.push(n2);
        }
    }
    for s1 in [-1, 1] {
        for s2 in [-1, 1] {
            for s3 in [-1, 1] {
                normals.push([1, s1, s2, s3]);
            }
        }
    }
    let mut d4_pts = Vec::new();
    let mut z4_pts = Vec::new();
    for x0 in -3..=3i32 {
        for x1 in -3..=3i32 {
            for x2 in -3..=3i32 {
                for x3 in -3..=3i32 {
                    z4_pts.push([x0, x1, x2, x3]);
                    if (x0 + x1 + x2 + x3).rem_euclid(2) == 0 {
                        d4_pts.push([x0, x1, x2, x3]);
                    }
                }
            }
        }
    }
    let mut d4_site = 0usize;
    let mut d4_link = 0usize;
    let mut z4_site = 0usize;
    let mut z4_link = 0usize;
    for &n in &normals {
        let n2: i32 = n.iter().map(|v| v * v).sum();
        for num in 0..(4 * n2) {
            let preserves = |pts: &[[i32; 4]], req_d4: bool| -> bool {
                for &x in pts {
                    let dot: i32 = (0..4).map(|i| n[i] * x[i]).sum();
                    let numer = 2 * (4 * dot - num);
                    let denom = 4 * n2;
                    let mut xp = [0i32; 4];
                    for i in 0..4 {
                        if (numer * n[i]) % denom != 0 {
                            return false;
                        }
                        xp[i] = x[i] - (numer * n[i]) / denom;
                    }
                    if req_d4 && (xp[0] + xp[1] + xp[2] + xp[3]).rem_euclid(2) != 0 {
                        return false;
                    }
                }
                true
            };
            let hits = |pts: &[[i32; 4]]| -> bool {
                pts.iter()
                    .any(|&x| 4 * (0..4).map(|i| n[i] * x[i]).sum::<i32>() == num)
            };
            if preserves(&d4_pts, true) {
                if hits(&d4_pts) {
                    d4_site += 1;
                } else {
                    d4_link += 1;
                }
            }
            if preserves(&z4_pts, false) {
                if hits(&z4_pts) {
                    z4_site += 1;
                } else {
                    z4_link += 1;
                }
            }
        }
    }
    HyperplaneClassificationReport {
        total_wf4_normals: normals.len(),
        d4_site_reflections: d4_site,
        d4_link_reflections: d4_link,
        z4_site_reflections: z4_site,
        z4_link_reflections: z4_link,
    }
}

fn audit_link_rp_apbc(t_len: usize, block: usize, d: &[C64]) -> (f64, f64, f64) {
    let dim = t_len * block;
    let gr = gamma_r_mat(t_len, block);
    let d_adj = mat_adj(dim, dim, d);
    let sym = mat_mul(dim, dim, dim, &mat_mul(dim, dim, dim, &gr, &d_adj), &gr);
    let theta_err = mat_frob_diff(&sym, d);
    let g = mat_inv(dim, d);
    let g_gr = mat_mul(dim, dim, dim, &g, &gr);
    let mut idx_plus = Vec::new();
    for t in (t_len / 2)..t_len {
        for k in 0..block {
            idx_plus.push(t * block + k);
        }
    }
    let m_sub = extract_sub(dim, &g_gr, &idx_plus);
    let (ev_m, _) = hermitian_eig(idx_plus.len(), &m_sub);
    let d_gr = mat_mul(dim, dim, dim, d, &gr);
    let mut k_plus = extract_sub(dim, &d_gr, &idx_plus);
    for z in &mut k_plus {
        *z = z.scale(-1.0);
    }
    let (ev_k, _) = hermitian_eig(idx_plus.len(), &k_plus);
    (theta_err, ev_m[0], ev_k[0])
}

fn run_curved_z4_controls(smoke: bool) -> Vec<CurvedBackgroundControlRow> {
    let t_len = 4usize;
    let ls = 2usize;
    let n_spatial = ls * ls * ls;
    let block4 = n_spatial * 4;
    let dim4 = t_len * block4;
    let (gammas, g5) = euclidean_gammas();
    let sidx = |x1: usize, x2: usize, x3: usize| -> usize { (x1 * ls + x2) * ls + x3 };

    let mut u_sp = [[[C64::ONE; 3]; 8]; 4];
    let mut u_t = [[C64::ONE; 8]; 4];
    for sx in 0..8 {
        u_t[3][sx] = C64::new(-1.0, 0.0);
    }
    for x1 in 0..ls {
        for x2 in 0..ls {
            for x3 in 0..ls {
                let sx = sidx(x1, x2, x3);
                let th_t0 = [
                    0.9 * (x2 as f64) - 0.6 * (x3 as f64),
                    1.1 * (x3 as f64) + 0.5 * (x1 as f64),
                    -0.8 * (x1 as f64) + 1.2 * (x2 as f64),
                ];
                let th_t1 = [
                    -0.7 * (x2 as f64) + 1.3 * (x3 as f64) + 0.4,
                    0.4 * (x3 as f64) - 1.0 * (x1 as f64) - 0.3,
                    1.0 * (x1 as f64) + 0.3 * (x2 as f64) + 0.6,
                ];
                for j in 0..3 {
                    let e0 = C64::new(th_t0[j].cos(), th_t0[j].sin());
                    let e1 = C64::new(th_t1[j].cos(), th_t1[j].sin());
                    u_sp[0][sx][j] = e0;
                    u_sp[3][sx][j] = e0;
                    u_sp[1][sx][j] = e1;
                    u_sp[2][sx][j] = e1;
                }
                let ph0 = 0.7 * (x1 as f64) - 0.5 * (x2 as f64) + 0.8 * (x3 as f64);
                u_t[0][sx] = C64::new(ph0.cos(), ph0.sin());
                u_t[2][sx] = C64::new(ph0.cos(), -ph0.sin());
            }
        }
    }

    let m0_list: &[f64] = if smoke { &[0.5] } else { &[0.5, 1.0, 1.4] };
    let mut rows = Vec::with_capacity(m0_list.len());
    for &m0 in m0_list {
        let mut dw4 = vec![C64::ZERO; dim4 * dim4];
        let b0 = 4.0 - m0;
        for t in 0..t_len {
            for x1 in 0..ls {
                for x2 in 0..ls {
                    for x3 in 0..ls {
                        let sx = sidx(x1, x2, x3);
                        for sa in 0..4 {
                            let row = (t * n_spatial + sx) * 4 + sa;
                            dw4[row * dim4 + row] = C64::new(b0, 0.0);
                        }
                        let coords = [x1, x2, x3];
                        for j in 0..3 {
                            let mut cn = coords;
                            cn[j] = (cn[j] + 1) % ls;
                            let sy = sidx(cn[0], cn[1], cn[2]);
                            let u = u_sp[t][sx][j];
                            let u_adj = u.conj();
                            for sa in 0..4 {
                                for sb in 0..4 {
                                    let id = if sa == sb { C64::ONE } else { C64::ZERO };
                                    let fwd = gammas[j + 1][sa][sb].sub(id).scale(0.5).mul(u);
                                    let bwd = gammas[j + 1][sa][sb]
                                        .scale(-1.0)
                                        .sub(id)
                                        .scale(0.5)
                                        .mul(u_adj);
                                    let rx = (t * n_spatial + sx) * 4 + sa;
                                    let cy = (t * n_spatial + sy) * 4 + sb;
                                    let ry = (t * n_spatial + sy) * 4 + sa;
                                    let cx = (t * n_spatial + sx) * 4 + sb;
                                    dw4[rx * dim4 + cy] = dw4[rx * dim4 + cy].add(fwd);
                                    dw4[ry * dim4 + cx] = dw4[ry * dim4 + cx].add(bwd);
                                }
                            }
                        }
                        let tp = (t + 1) % t_len;
                        let ut = u_t[t][sx];
                        let ut_adj = ut.conj();
                        for sa in 0..4 {
                            for sb in 0..4 {
                                let id = if sa == sb { C64::ONE } else { C64::ZERO };
                                let fwd = gammas[0][sa][sb].sub(id).scale(0.5).mul(ut);
                                let bwd = gammas[0][sa][sb]
                                    .scale(-1.0)
                                    .sub(id)
                                    .scale(0.5)
                                    .mul(ut_adj);
                                let rx = (t * n_spatial + sx) * 4 + sa;
                                let cy = (tp * n_spatial + sx) * 4 + sb;
                                let ry = (tp * n_spatial + sx) * 4 + sa;
                                let cx = (t * n_spatial + sx) * 4 + sb;
                                dw4[rx * dim4 + cy] = dw4[rx * dim4 + cy].add(fwd);
                                dw4[ry * dim4 + cx] = dw4[ry * dim4 + cx].add(bwd);
                            }
                        }
                    }
                }
            }
        }
        let (ew, min_mw, kpw) = audit_link_rp_apbc(t_len, block4, &dw4);
        let mut hw4 = vec![C64::ZERO; dim4 * dim4];
        for r in 0..dim4 {
            let sg = g5[r % 4];
            for c in 0..dim4 {
                hw4[r * dim4 + c] = dw4[r * dim4 + c].scale(sg);
            }
        }
        let (sgn4, min_hw) = hermitian_sign(dim4, &hw4);
        let mut dov4 = vec![C64::ZERO; dim4 * dim4];
        for r in 0..dim4 {
            let sg = g5[r % 4];
            for c in 0..dim4 {
                let mut v = sgn4[r * dim4 + c].scale(sg);
                if r == c {
                    v = v.add(C64::ONE);
                }
                dov4[r * dim4 + c] = v;
            }
        }
        let (eo, min_mo, kpo) = audit_link_rp_apbc(t_len, block4, &dov4);

        let mut shamir_mins = [0.0f64; 2];
        for (idx_l, &l5) in [2usize, 4].iter().enumerate() {
            let n5 = t_len * l5 * n_spatial * 4;
            let mut d5 = vec![C64::ZERO; n5 * n5];
            let p_r = [1.0, 1.0, 0.0, 0.0];
            let p_l = [0.0, 0.0, 1.0, 1.0];
            let mf = 1e-3;
            let idx5 = |t: usize, s5: usize, sx: usize, sp: usize| -> usize {
                ((t * l5 + s5) * n_spatial + sx) * 4 + sp
            };
            for s5 in 0..l5 {
                for t1 in 0..t_len {
                    for sx1 in 0..n_spatial {
                        for sa in 0..4 {
                            let r4 = (t1 * n_spatial + sx1) * 4 + sa;
                            let r5 = idx5(t1, s5, sx1, sa);
                            for t2 in 0..t_len {
                                for sx2 in 0..n_spatial {
                                    for sb in 0..4 {
                                        let c4 = (t2 * n_spatial + sx2) * 4 + sb;
                                        let v = dw4[r4 * dim4 + c4];
                                        if v.norm_sqr() > 0.0 {
                                            let c5 = idx5(t2, s5, sx2, sb);
                                            d5[r5 * n5 + c5] = d5[r5 * n5 + c5].add(v);
                                        }
                                    }
                                }
                            }
                            d5[r5 * n5 + r5] = d5[r5 * n5 + r5].add(C64::ONE);
                        }
                    }
                }
                for t in 0..t_len {
                    for sx in 0..n_spatial {
                        for sp in 0..4 {
                            let r = idx5(t, s5, sx, sp);
                            if s5 + 1 < l5 {
                                let c = idx5(t, s5 + 1, sx, sp);
                                d5[r * n5 + c] = d5[r * n5 + c].add(C64::new(-p_l[sp], 0.0));
                            } else {
                                let c = idx5(t, 0, sx, sp);
                                d5[r * n5 + c] = d5[r * n5 + c].add(C64::new(mf * p_l[sp], 0.0));
                            }
                            if s5 > 0 {
                                let c = idx5(t, s5 - 1, sx, sp);
                                d5[r * n5 + c] = d5[r * n5 + c].add(C64::new(-p_r[sp], 0.0));
                            } else {
                                let c = idx5(t, l5 - 1, sx, sp);
                                d5[r * n5 + c] = d5[r * n5 + c].add(C64::new(mf * p_r[sp], 0.0));
                            }
                        }
                    }
                }
            }
            let (_, min_m5, _) = audit_link_rp_apbc(t_len, l5 * block4, &d5);
            shamir_mins[idx_l] = min_m5;
        }

        rows.push(CurvedBackgroundControlRow {
            mass_m0: m0,
            min_abs_hw: min_hw,
            wilson_theta_error: ew,
            wilson_min_k_plus: kpw,
            wilson_min_m_link: min_mw,
            overlap_theta_error: eo,
            overlap_min_k_plus: kpo,
            overlap_min_m_link: min_mo,
            shamir_l5_2_min_m_link: shamir_mins[0],
            shamir_l5_4_min_m_link: shamir_mins[1],
        });
    }
    rows
}

pub fn run_d4_rp_ghost_audit(smoke: bool) -> D4RpGhostReport {
    let hyperplanes = classify_wf4_hyperplanes();
    let t_fft = if smoke { 64usize } else { 128usize };
    let n_h = if smoke { 6usize } else { 8usize };
    let momenta: &[(&str, [f64; 3])] = if smoke {
        &[
            ("(0,0,0)", [0.0, 0.0, 0.0]),
            ("(pi/4)^3", [PI / 4.0, PI / 4.0, PI / 4.0]),
        ]
    } else {
        &[
            ("(0,0,0)", [0.0, 0.0, 0.0]),
            ("(pi/4,0,0)", [PI / 4.0, 0.0, 0.0]),
            ("(pi/2,0,0)", [PI / 2.0, 0.0, 0.0]),
            ("(pi/4)^3", [PI / 4.0, PI / 4.0, PI / 4.0]),
            ("(pi,0,0)", [PI, 0.0, 0.0]),
            ("(pi,pi,pi)", [PI, PI, PI]),
        ]
    };
    let masses: &[f64] = if smoke {
        &[-0.20, 1.00, 1.40]
    } else {
        &[-0.20, 0.50, 1.00, 1.40, 1.50]
    };
    let mut spectrum_rows = Vec::new();
    for &m0 in masses {
        for &(label, p_s) in momenta {
            let (e1, z4w_l, z4w_s) =
                hankel_rp_from_mom(4, t_fft, n_h, |p0| mat_inv(4, &dw_z4_mom(p0, p_s, 1.0, m0)));
            let (e2, z4o_l, z4o_s) = hankel_rp_from_mom(4, t_fft, n_h, |p0| {
                mat_inv(4, &dov_from_dw_mom(&dw_z4_mom(p0, p_s, 1.0, m0)))
            });
            let (e3, _, d4rw_s) =
                hankel_rp_from_mom(4, t_fft, n_h, |p0| mat_inv(4, &dw_d4_mom(p0, p_s, 1.0, m0)));
            let (e4, _, d4pw_s) = hankel_rp_from_mom(4, t_fft, n_h, |p0| {
                mat_inv(4, &dw_d4_mom(p0, p_s, 2.0f64.sqrt(), m0))
            });
            let (e5, _, d4ro_s) = hankel_rp_from_mom(4, t_fft, n_h, |p0| {
                mat_inv(4, &dov_from_dw_mom(&dw_d4_mom(p0, p_s, 1.0, m0)))
            });
            let (e6, _, d4po_s) = hankel_rp_from_mom(4, t_fft, n_h, |p0| {
                mat_inv(4, &dov_from_dw_mom(&dw_d4_mom(p0, p_s, 2.0f64.sqrt(), m0)))
            });
            let max_h = e1.max(e2).max(e3).max(e4).max(e5).max(e6);
            spectrum_rows.push(FourDRpSpectrumRow {
                mass_m0: m0,
                momentum_label: label.to_string(),
                z4_wilson_link_min_eig: z4w_l,
                z4_wilson_site_min_eig: z4w_s,
                z4_overlap_link_min_eig: z4o_l,
                z4_overlap_site_min_eig: z4o_s,
                d4_root_wilson_site_min_eig: d4rw_s,
                d4_proj_wilson_site_min_eig: d4pw_s,
                d4_root_overlap_site_min_eig: d4ro_s,
                d4_proj_overlap_site_min_eig: d4po_s,
                max_hermiticity_error: max_h,
            });
        }
    }

    // Check exact D_4^proj (r_W = sqrt(2), m = 0, p = 0) ghost pole factorization
    let r_w_proj = 2.0f64.sqrt();
    let mut max_fac_err = 0.0f64;
    for k in 0..64 {
        let p0 = (k as f64) * 2.0 * PI / 64.0;
        let dw = dw_d4_mom(p0, [0.0, 0.0, 0.0], r_w_proj, 0.0);
        let ddagd = mat_mul(4, 4, 4, &mat_adj(4, 4, &dw), &dw);
        let expected = (p0.cos() - 1.0) * (p0.cos() - 3.0);
        max_fac_err = max_fac_err.max((ddagd[0].re - expected).abs());
    }
    let ghost_pole = GhostPoleCheck {
        r_w_proj,
        cosh_e2_exact: 3.0,
        max_factorization_error: max_fac_err,
        d4_root_a2_at_pi_over_4_cube: (3.0 * (PI / 4.0).sin().powi(2)) / 9.0,
        d4_proj_a2_at_zero_momentum: 1.0,
    };

    let curved_z4_controls = run_curved_z4_controls(smoke);

    D4RpGhostReport {
        hyperplanes,
        fourier_t_fft: t_fft,
        hankel_depth: n_h,
        spectrum_rows,
        ghost_pole,
        curved_z4_controls,
    }
}
