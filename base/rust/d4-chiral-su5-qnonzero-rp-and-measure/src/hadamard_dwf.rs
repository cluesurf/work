#![forbid(unsafe_code)]
#![deny(warnings)]

//! Theorem 2 numerical verification:
//! - 5D `T = 64` Fourier audit comparing Shamir DWF, asymmetric BNO Möbius DWF, `D_4` Shamir,
//!   and Pauli-Villars boundary subtraction (`bdy_noPV` vs `bdy_PVsub`)
//! - Bosonic Pauli-Villars `D_PV^dag D_PV` Link-RP violation (`T = 8`, `L_5 = 2`)
//! - Exact 5D-to-4D Shamir transfer kernel `H_T = gamma_5 D_W (2 + D_W)^{-1}` cross-check
//! - Finite-`L_5` Hadamard-quotient crossing sweep across four `(amp, M_0)` regimes (`k = 6`
//!   half-space 4D `U(1)` configs) plus Neuberger `H_W` overlap comparison
//! - Direct dense `768 x 768` (`L_5 = 6`) `2 x 2` Hadamard-quotient witness

use std::f64::consts::PI;

use serde::Serialize;

use crate::d4_rp_ghost::{dw_d4_mom, dw_z4_mom, hankel_rp_from_mom};
use crate::linalg::{
    euclidean_gammas, extract_sub, hermitian_eig, hermitian_sign, mat_adj, mat_frob_diff, mat_inv,
    mat_log_det, mat_mul, C64,
};

#[derive(Debug, Clone, Serialize)]
pub struct FiveDFourierRow {
    pub momentum_label: String,
    pub mass_m0: f64,
    pub l5: usize,
    pub shamir_herm_error: f64,
    pub shamir_link_min_eig: f64,
    pub shamir_site_min_eig: f64,
    pub mobius_herm_error: f64,
    pub mobius_k_plus_min_eig: f64,
    pub d4_shamir_site_min_eig: f64,
    pub boundary_no_pv_link_min_eig: f64,
    pub boundary_pv_herm_error: f64,
    pub boundary_pv_sub_link_min_eig: f64,
    pub cross_wall_tunneling_norm: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BosonicPvCheck {
    pub min_eig_k_bos: f64,
    pub max_eig_k_bos: f64,
    pub min_eig_m_bos_prop: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ShamirBridgeCrossCheckRow {
    pub l5: usize,
    pub log_det_5d_over_pv: f64,
    pub log_det_4d_ht: f64,
    pub log_det_abs_diff: f64,
    pub phase_abs_diff: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct L5CrossingPoint {
    pub l5: usize, // 0 encodes L_5 = infinity (exact Shamir overlap)
    pub herm_error: f64,
    pub min_eig_quotient: f64,
    pub max_offdiag_mag: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct L5CrossingRegimeReport {
    pub amplitude: f64,
    pub mass_m0: f64,
    pub num_configs: usize,
    pub min_abs_ht: f64,
    pub first_negative_l5: Option<usize>,
    pub min_eig_at_first_negative: Option<f64>,
    pub min_eig_l5_inf: f64,
    pub max_offdiag_l5_inf: f64,
    pub neuberger_overlap_min_eig: f64,
    pub neuberger_overlap_max_offdiag: f64,
    pub curve: Vec<L5CrossingPoint>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DirectDense768Witness {
    pub l5: usize,
    pub matrix_dim: usize,
    pub amplitude: f64,
    pub mass_m0: f64,
    pub pair_indices: [usize; 2],
    pub c_5d_mag: f64,
    pub lambda_min_5d: f64,
    pub arg_5d_14: f64,
    pub c_pv_mag: f64,
    pub lambda_min_pv: f64,
    pub arg_pv_14: f64,
    pub quotient_ratio: f64,
    pub lambda_min_quotient: f64,
    pub det_quotient: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HadamardDwfReport {
    pub five_d_fourier_rows: Vec<FiveDFourierRow>,
    pub bosonic_pv_check: BosonicPvCheck,
    pub ht_hermiticity_error: f64,
    pub shamir_bridge_checks: Vec<ShamirBridgeCrossCheckRow>,
    pub crossing_regimes: Vec<L5CrossingRegimeReport>,
    pub direct_768_witness: DirectDense768Witness,
}

#[derive(Clone)]
pub struct HalfGauge4D {
    pub u_sp: [[[C64; 3]; 8]; 2],
    pub u_t: [C64; 8],
}

pub fn make_half_gauge(seed: usize, amp: f64) -> HalfGauge4D {
    let mut h = HalfGauge4D {
        u_sp: [[[C64::ONE; 3]; 8]; 2],
        u_t: [C64::ONE; 8],
    };
    if seed == 0 {
        return h;
    }
    for dt in 0..2 {
        for sx in 0..8 {
            for j in 0..3 {
                let arg = amp * (((seed * 17 + dt * 7 + sx * 13 + j * 5) as f64) * 0.731).sin()
                    + amp * 0.5 * (((seed * 31 + sx * 3 + j * 11) as f64) * 1.19).cos();
                h.u_sp[dt][sx][j] = C64::new(arg.cos(), arg.sin());
            }
            if dt == 0 {
                let arg = amp * (((seed * 23 + sx * 19) as f64) * 0.91).sin();
                h.u_t[sx] = C64::new(arg.cos(), arg.sin());
            }
        }
    }
    h
}

pub fn build_dw_pair_4d(a: &HalfGauge4D, b: &HalfGauge4D, m0: f64) -> Vec<C64> {
    let t_len = 4usize;
    let ls = 2usize;
    let n_sp = 8usize;
    let dim4 = 128usize;
    let (gammas, _) = euclidean_gammas();
    let sidx = |x1: usize, x2: usize, x3: usize| -> usize { (x1 * ls + x2) * ls + x3 };
    let mut u_sp = [[[C64::ONE; 3]; 8]; 4];
    let mut u_t = [[C64::ONE; 8]; 4];
    for sx in 0..8 {
        for j in 0..3 {
            u_sp[2][sx][j] = a.u_sp[0][sx][j];
            u_sp[3][sx][j] = a.u_sp[1][sx][j];
            u_sp[1][sx][j] = b.u_sp[0][sx][j];
            u_sp[0][sx][j] = b.u_sp[1][sx][j];
        }
        u_t[2][sx] = a.u_t[sx];
        u_t[0][sx] = b.u_t[sx].conj();
        u_t[1][sx] = C64::ONE;
        u_t[3][sx] = C64::new(-1.0, 0.0);
    }
    let b0 = 4.0 - m0;
    let mut dw = vec![C64::ZERO; dim4 * dim4];
    for t in 0..t_len {
        for x1 in 0..ls {
            for x2 in 0..ls {
                for x3 in 0..ls {
                    let sx = sidx(x1, x2, x3);
                    for sa in 0..4 {
                        let row = (t * n_sp + sx) * 4 + sa;
                        dw[row * dim4 + row] = C64::new(b0, 0.0);
                    }
                    let coords = [x1, x2, x3];
                    for j in 0..3 {
                        let mut cn = coords;
                        cn[j] = (cn[j] + 1) % ls;
                        let sy = sidx(cn[0], cn[1], cn[2]);
                        let u = u_sp[t][sx][j];
                        let ua = u.conj();
                        for sa in 0..4 {
                            for sb in 0..4 {
                                let id = if sa == sb { C64::ONE } else { C64::ZERO };
                                let fwd = gammas[j + 1][sa][sb].sub(id).scale(0.5).mul(u);
                                let bwd = gammas[j + 1][sa][sb]
                                    .scale(-1.0)
                                    .sub(id)
                                    .scale(0.5)
                                    .mul(ua);
                                let rx = (t * n_sp + sx) * 4 + sa;
                                let cy = (t * n_sp + sy) * 4 + sb;
                                let ry = (t * n_sp + sy) * 4 + sa;
                                let cx = (t * n_sp + sx) * 4 + sb;
                                dw[rx * dim4 + cy] = dw[rx * dim4 + cy].add(fwd);
                                dw[ry * dim4 + cx] = dw[ry * dim4 + cx].add(bwd);
                            }
                        }
                    }
                    let tp = (t + 1) % t_len;
                    let ut = u_t[t][sx];
                    let uta = ut.conj();
                    for sa in 0..4 {
                        for sb in 0..4 {
                            let id = if sa == sb { C64::ONE } else { C64::ZERO };
                            let fwd = gammas[0][sa][sb].sub(id).scale(0.5).mul(ut);
                            let bwd = gammas[0][sa][sb]
                                .scale(-1.0)
                                .sub(id)
                                .scale(0.5)
                                .mul(uta);
                            let rx = (t * n_sp + sx) * 4 + sa;
                            let cy = (tp * n_sp + sx) * 4 + sb;
                            let ry = (tp * n_sp + sx) * 4 + sa;
                            let cx = (t * n_sp + sx) * 4 + sb;
                            dw[rx * dim4 + cy] = dw[rx * dim4 + cy].add(fwd);
                            dw[ry * dim4 + cx] = dw[ry * dim4 + cx].add(bwd);
                        }
                    }
                }
            }
        }
    }
    dw
}

pub fn build_5d_det(dw4: &[C64], l5: usize, mf: f64) -> (f64, f64) {
    let dim4 = 128usize;
    let n5 = dim4 * l5;
    let mut d5 = vec![C64::ZERO; n5 * n5];
    let p_r = [1.0, 1.0, 0.0, 0.0];
    let p_l = [0.0, 0.0, 1.0, 1.0];
    for s in 0..l5 {
        for r in 0..dim4 {
            for c in 0..dim4 {
                let mut v = dw4[r * dim4 + c];
                if r == c {
                    v = v.add(C64::ONE);
                }
                if v.norm_sqr() > 0.0 {
                    d5[(s * dim4 + r) * n5 + (s * dim4 + c)] = v;
                }
            }
            let sp = r % 4;
            if s + 1 < l5 {
                let idx = (s * dim4 + r) * n5 + ((s + 1) * dim4 + r);
                d5[idx] = d5[idx].add(C64::new(-p_l[sp], 0.0));
            } else {
                let idx = (s * dim4 + r) * n5 + r;
                d5[idx] = d5[idx].add(C64::new(mf * p_l[sp], 0.0));
            }
            if s > 0 {
                let idx = (s * dim4 + r) * n5 + ((s - 1) * dim4 + r);
                d5[idx] = d5[idx].add(C64::new(-p_r[sp], 0.0));
            } else {
                let idx = (s * dim4 + r) * n5 + ((l5 - 1) * dim4 + r);
                d5[idx] = d5[idx].add(C64::new(mf * p_r[sp], 0.0));
            }
        }
    }
    mat_log_det(n5, &d5)
}

fn shamir_ht_eig(dw4: &[C64]) -> (Vec<f64>, Vec<Vec<C64>>, f64) {
    let dim4 = 128usize;
    let (_, g5) = euclidean_gammas();
    let mut two_plus_dw = dw4.to_vec();
    for i in 0..dim4 {
        two_plus_dw[i * dim4 + i] = two_plus_dw[i * dim4 + i].add(C64::new(2.0, 0.0));
    }
    let inv = mat_inv(dim4, &two_plus_dw);
    let prod = mat_mul(dim4, dim4, dim4, dw4, &inv);
    let mut ht = vec![C64::ZERO; dim4 * dim4];
    for r in 0..dim4 {
        let sg = g5[r % 4];
        for c in 0..dim4 {
            ht[r * dim4 + c] = prod[r * dim4 + c].scale(sg);
        }
    }
    let herr = mat_frob_diff(&ht, &mat_adj(dim4, dim4, &ht));
    let (vals, vecs) = hermitian_eig(dim4, &ht);
    (vals, vecs, herr)
}

fn shamir_ratio_det(vals: &[f64], vecs: &[Vec<C64>], l5: usize, mf: f64) -> (f64, f64) {
    let dim4 = 128usize;
    let (_, g5) = euclidean_gammas();
    let mut eps = vec![C64::ZERO; dim4 * dim4];
    for (k, &lam) in vals.iter().enumerate() {
        let e = if l5 == 0 {
            if lam >= 0.0 {
                1.0
            } else {
                -1.0
            }
        } else {
            let p = (1.0 + lam).powi(l5 as i32);
            let m = (1.0 - lam).powi(l5 as i32);
            (p - m) / (p + m)
        };
        let vk = &vecs[k];
        for i in 0..dim4 {
            let vi = vk[i].scale(e);
            for j in 0..dim4 {
                eps[i * dim4 + j] = eps[i * dim4 + j].add(vi.mul(vk[j].conj()));
            }
        }
    }
    let c0 = 0.5 * (1.0 + mf);
    let c1 = 0.5 * (1.0 - mf);
    let mut dov = vec![C64::ZERO; dim4 * dim4];
    for r in 0..dim4 {
        let sg = g5[r % 4];
        for c in 0..dim4 {
            let mut v = eps[r * dim4 + c].scale(sg * c1);
            if r == c {
                v = v.add(C64::new(c0, 0.0));
            }
            dov[r * dim4 + c] = v;
        }
    }
    mat_log_det(dim4, &dov)
}

fn build_neuberger_ov_det(dw4: &[C64], m_ir: f64) -> (f64, f64) {
    let dim4 = 128usize;
    let (_, g5) = euclidean_gammas();
    let mut hw = vec![C64::ZERO; dim4 * dim4];
    for r in 0..dim4 {
        let sg = g5[r % 4];
        for c in 0..dim4 {
            hw[r * dim4 + c] = dw4[r * dim4 + c].scale(sg);
        }
    }
    let (sgn, _) = hermitian_sign(dim4, &hw);
    let mut dov = vec![C64::ZERO; dim4 * dim4];
    let c0 = 1.0 + 0.5 * m_ir;
    let c1 = 1.0 - 0.5 * m_ir;
    for r in 0..dim4 {
        let sg = g5[r % 4];
        for c in 0..dim4 {
            let mut v = sgn[r * dim4 + c].scale(sg * c1);
            if r == c {
                v = v.add(C64::new(c0, 0.0));
            }
            dov[r * dim4 + c] = v;
        }
    }
    mat_log_det(dim4, &dov)
}

pub fn build_dwf_5d_mom(l5: usize, d4_mom: &[C64], b5: f64, c5: f64, mf: f64) -> Vec<C64> {
    let dim = 4 * l5;
    let mut d5 = vec![C64::ZERO; dim * dim];
    let p_id = [1.0, 1.0, 1.0, 1.0];
    let p_r = [1.0, 1.0, 0.0, 0.0];
    let p_l = [0.0, 0.0, 1.0, 1.0];
    let mut add_blk = |sr: usize, sc: usize, cd4: f64, cid: f64, proj: [f64; 4]| {
        for sa in 0..4 {
            for sb in 0..4 {
                if proj[sb] == 0.0 {
                    continue;
                }
                let mut v = d4_mom[sa * 4 + sb].scale(cd4);
                if sa == sb {
                    v = v.add(C64::new(cid, 0.0));
                }
                v = v.scale(proj[sb]);
                d5[(sr * 4 + sa) * dim + (sc * 4 + sb)] =
                    d5[(sr * 4 + sa) * dim + (sc * 4 + sb)].add(v);
            }
        }
    };
    for s in 0..l5 {
        add_blk(s, s, b5, 1.0, p_id);
        if s + 1 < l5 {
            add_blk(s, s + 1, c5, -1.0, p_l);
        } else if mf != 0.0 {
            add_blk(s, 0, -mf * c5, mf, p_l);
        }
        if s > 0 {
            add_blk(s, s - 1, c5, -1.0, p_r);
        } else if mf != 0.0 {
            add_blk(0, l5 - 1, -mf * c5, mf, p_r);
        }
    }
    d5
}

fn build_z4_wilson_apbc(t_len: usize, p_s: [f64; 3], r_w: f64, m0: f64) -> Vec<C64> {
    let (gammas, _) = euclidean_gammas();
    let dim = 4 * t_len;
    let mut d = vec![C64::ZERO; dim * dim];
    let b_s = -m0
        + r_w
            * (1.0
                + (1.0 - p_s[0].cos())
                + (1.0 - p_s[1].cos())
                + (1.0 - p_s[2].cos()));
    let mut spatial_slash = [[C64::ZERO; 4]; 4];
    for j in 0..3 {
        let sj = p_s[j].sin();
        for sa in 0..4 {
            for sb in 0..4 {
                spatial_slash[sa][sb] = spatial_slash[sa][sb]
                    .add(gammas[j + 1][sa][sb].mul(C64::new(0.0, sj)));
            }
        }
    }
    for t in 0..t_len {
        for sa in 0..4 {
            for sb in 0..4 {
                let mut diag_v = spatial_slash[sa][sb];
                if sa == sb {
                    diag_v = diag_v.add(C64::new(b_s, 0.0));
                }
                d[(t * 4 + sa) * dim + (t * 4 + sb)] = diag_v;
                let id = if sa == sb { C64::ONE } else { C64::ZERO };
                let fwd = gammas[0][sa][sb].sub(id.scale(r_w)).scale(0.5);
                let bwd = gammas[0][sa][sb].scale(-1.0).sub(id.scale(r_w)).scale(0.5);
                if t + 1 < t_len {
                    d[(t * 4 + sa) * dim + ((t + 1) * 4 + sb)] =
                        d[(t * 4 + sa) * dim + ((t + 1) * 4 + sb)].add(fwd);
                } else {
                    d[(t * 4 + sa) * dim + sb] =
                        d[(t * 4 + sa) * dim + sb].add(fwd.scale(-1.0));
                }
                if t > 0 {
                    d[(t * 4 + sa) * dim + ((t - 1) * 4 + sb)] =
                        d[(t * 4 + sa) * dim + ((t - 1) * 4 + sb)].add(bwd);
                } else {
                    d[sa * dim + ((t_len - 1) * 4 + sb)] =
                        d[sa * dim + ((t_len - 1) * 4 + sb)].add(bwd.scale(-1.0));
                }
            }
        }
    }
    d
}

fn build_dwf_5d_real(t_len: usize, l5: usize, d4: &[C64], mf: f64) -> Vec<C64> {
    let d4_dim = 4 * t_len;
    let dim = t_len * l5 * 4;
    let mut d5 = vec![C64::ZERO; dim * dim];
    let p_r = [1.0, 1.0, 0.0, 0.0];
    let p_l = [0.0, 0.0, 1.0, 1.0];
    for s in 0..l5 {
        for t1 in 0..t_len {
            for t2 in 0..t_len {
                for sa in 0..4 {
                    for sb in 0..4 {
                        let mut v = d4[(t1 * 4 + sa) * d4_dim + (t2 * 4 + sb)];
                        if t1 == t2 && sa == sb {
                            v = v.add(C64::ONE);
                        }
                        let r = (t1 * l5 + s) * 4 + sa;
                        let c = (t2 * l5 + s) * 4 + sb;
                        d5[r * dim + c] = d5[r * dim + c].add(v);
                    }
                }
            }
            for sp in 0..4 {
                let r = (t1 * l5 + s) * 4 + sp;
                if s + 1 < l5 {
                    let c = (t1 * l5 + (s + 1)) * 4 + sp;
                    d5[r * dim + c] = d5[r * dim + c].add(C64::new(-p_l[sp], 0.0));
                } else if mf != 0.0 {
                    let c = (t1 * l5) * 4 + sp;
                    d5[r * dim + c] = d5[r * dim + c].add(C64::new(mf * p_l[sp], 0.0));
                }
                if s > 0 {
                    let c = (t1 * l5 + (s - 1)) * 4 + sp;
                    d5[r * dim + c] = d5[r * dim + c].add(C64::new(-p_r[sp], 0.0));
                } else if mf != 0.0 {
                    let c = (t1 * l5 + (l5 - 1)) * 4 + sp;
                    d5[r * dim + c] = d5[r * dim + c].add(C64::new(mf * p_r[sp], 0.0));
                }
            }
        }
    }
    d5
}

pub fn run_direct_768_witness() -> DirectDense768Witness {
    let c1 = make_half_gauge(1, 0.8);
    let c4 = make_half_gauge(4, 0.8);
    let pairs = [(&c1, &c1), (&c1, &c4), (&c4, &c1), (&c4, &c4)];
    let mut r5 = [(0.0, 0.0); 4];
    let mut rp = [(0.0, 0.0); 4];
    for i in 0..4 {
        let dw = build_dw_pair_4d(pairs[i].0, pairs[i].1, 0.5);
        r5[i] = build_5d_det(&dw, 6, 1e-3);
        rp[i] = build_5d_det(&dw, 6, 1.0);
    }
    let off5 = (r5[1].0 - 0.5 * (r5[0].0 + r5[3].0)).exp();
    let offp = (rp[1].0 - 0.5 * (rp[0].0 + rp[3].0)).exp();
    let offq = off5 / offp;
    DirectDense768Witness {
        l5: 6,
        matrix_dim: 768,
        amplitude: 0.8,
        mass_m0: 0.5,
        pair_indices: [1, 4],
        c_5d_mag: off5,
        lambda_min_5d: 1.0 - off5,
        arg_5d_14: r5[1].1,
        c_pv_mag: offp,
        lambda_min_pv: 1.0 - offp,
        arg_pv_14: rp[1].1,
        quotient_ratio: offq,
        lambda_min_quotient: 1.0 - offq,
        det_quotient: 1.0 - offq * offq,
    }
}

pub fn run_hadamard_dwf_audit(smoke: bool) -> HadamardDwfReport {
    // 1. 5D T = 64 Fourier audit
    let t_fft = 64usize;
    let n_h = 5usize;
    let mf = 1e-3f64;
    let momenta: &[(&str, [f64; 3])] = if smoke {
        &[("p=(0,0,0)", [0.0, 0.0, 0.0])]
    } else {
        &[
            ("p=(0,0,0)", [0.0, 0.0, 0.0]),
            ("p=(pi/4)^3", [PI / 4.0, PI / 4.0, PI / 4.0]),
        ]
    };
    let masses: &[f64] = if smoke { &[0.5] } else { &[0.5, 1.4] };
    let l5_fourier: &[usize] = if smoke { &[2, 4] } else { &[2, 4, 6, 8] };
    let mut five_d_fourier_rows = Vec::new();
    for &(label, p_s) in momenta {
        for &m0 in masses {
            for &l5 in l5_fourier {
                let (e_sh, sh_l, sh_s) = hankel_rp_from_mom(4 * l5, t_fft, n_h, |p0| {
                    mat_inv(
                        4 * l5,
                        &build_dwf_5d_mom(l5, &dw_z4_mom(p0, p_s, 1.0, m0), 1.0, 0.0, mf),
                    )
                });
                let (e_mob, _, _) = hankel_rp_from_mom(4 * l5, t_fft, n_h, |p0| {
                    mat_inv(
                        4 * l5,
                        &build_dwf_5d_mom(l5, &dw_z4_mom(p0, p_s, 1.0, m0), 1.5, 0.5, mf),
                    )
                });
                let (_, mob_kp, _) = hankel_rp_from_mom(4 * l5, t_fft, 2, |p0| {
                    let mut d = build_dwf_5d_mom(l5, &dw_z4_mom(p0, p_s, 1.0, m0), 1.5, 0.5, mf);
                    for z in &mut d {
                        *z = z.scale(-1.0);
                    }
                    d
                });
                let (_, _, d4_s) = hankel_rp_from_mom(4 * l5, t_fft, n_h, |p0| {
                    mat_inv(
                        4 * l5,
                        &build_dwf_5d_mom(l5, &dw_d4_mom(p0, p_s, 1.0, m0), 1.0, 0.0, mf),
                    )
                });
                let (_, bdy_no_pv_l, _) = hankel_rp_from_mom(4, t_fft, n_h, |p0| {
                    let g5 = mat_inv(
                        4 * l5,
                        &build_dwf_5d_mom(l5, &dw_z4_mom(p0, p_s, 1.0, m0), 1.0, 0.0, mf),
                    );
                    let mut sub = vec![C64::ZERO; 16];
                    for a in 0..4 {
                        for b in 0..4 {
                            sub[a * 4 + b] = g5[a * (4 * l5) + b];
                        }
                    }
                    sub
                });
                let (e_bdy_pv, bdy_pv_l, _) = hankel_rp_from_mom(4, t_fft, n_h, |p0| {
                    let g5 = mat_inv(
                        4 * l5,
                        &build_dwf_5d_mom(l5, &dw_z4_mom(p0, p_s, 1.0, m0), 1.0, 0.0, mf),
                    );
                    let gpv = mat_inv(
                        4 * l5,
                        &build_dwf_5d_mom(l5, &dw_z4_mom(p0, p_s, 1.0, m0), 1.0, 0.0, 1.0),
                    );
                    let mut sub = vec![C64::ZERO; 16];
                    for a in 0..4 {
                        for b in 0..4 {
                            sub[a * 4 + b] = g5[a * (4 * l5) + b].sub(gpv[a * (4 * l5) + b]);
                        }
                    }
                    sub
                });
                let g5_ir = mat_inv(
                    4 * l5,
                    &build_dwf_5d_mom(
                        l5,
                        &dw_z4_mom(PI / (t_fft as f64), p_s, 1.0, m0),
                        1.0,
                        0.0,
                        mf,
                    ),
                );
                let mut tun_sq = 0.0;
                for a in 0..4 {
                    for b in 0..4 {
                        tun_sq += g5_ir[a * (4 * l5) + ((l5 - 1) * 4 + b)].norm_sqr();
                    }
                }
                five_d_fourier_rows.push(FiveDFourierRow {
                    momentum_label: label.to_string(),
                    mass_m0: m0,
                    l5,
                    shamir_herm_error: e_sh,
                    shamir_link_min_eig: sh_l,
                    shamir_site_min_eig: sh_s,
                    mobius_herm_error: e_mob,
                    mobius_k_plus_min_eig: mob_kp,
                    d4_shamir_site_min_eig: d4_s,
                    boundary_no_pv_link_min_eig: bdy_no_pv_l,
                    boundary_pv_herm_error: e_bdy_pv,
                    boundary_pv_sub_link_min_eig: bdy_pv_l,
                    cross_wall_tunneling_norm: tun_sq.sqrt(),
                });
            }
        }
    }

    // 2. Bosonic PV D_PV^dag D_PV check
    let dw_z4 = build_z4_wilson_apbc(8, [0.0, 0.0, 0.0], 1.0, 1.4);
    let d5_pv = build_dwf_5d_real(8, 2, &dw_z4, 1.0);
    let dim_bos = 8 * 2 * 4;
    let pv2 = mat_mul(dim_bos, dim_bos, dim_bos, &mat_adj(dim_bos, dim_bos, &d5_pv), &d5_pv);
    let mut r_bos = vec![C64::ZERO; dim_bos * dim_bos];
    for t in 0..8 {
        let rt = 7 - t;
        for k in 0..8 {
            r_bos[(t * 8 + k) * dim_bos + (rt * 8 + k)] = C64::ONE;
        }
    }
    let g_bos = mat_inv(dim_bos, &pv2);
    let idx_p: Vec<usize> = ((4 * 8)..(8 * 8)).collect();
    let m_bos = extract_sub(dim_bos, &mat_mul(dim_bos, dim_bos, dim_bos, &g_bos, &r_bos), &idx_p);
    let (ev_bos, _) = hermitian_eig(idx_p.len(), &m_bos);
    let mut k_bos = extract_sub(dim_bos, &mat_mul(dim_bos, dim_bos, dim_bos, &pv2, &r_bos), &idx_p);
    for z in &mut k_bos {
        *z = z.scale(-1.0);
    }
    let (ev_kbos, _) = hermitian_eig(idx_p.len(), &k_bos);
    let bosonic_pv_check = BosonicPvCheck {
        min_eig_k_bos: ev_kbos[0],
        max_eig_k_bos: *ev_kbos.last().unwrap(),
        min_eig_m_bos_prop: ev_bos[0],
    };

    // 3. Exact 5D-to-4D Shamir H_T bridge cross-check
    let ha = make_half_gauge(1, 0.8);
    let hb = make_half_gauge(2, 0.8);
    let dw_chk = build_dw_pair_4d(&ha, &hb, 0.5);
    let (vals_chk, vecs_chk, ht_hermiticity_error) = shamir_ht_eig(&dw_chk);
    let mut shamir_bridge_checks = Vec::new();
    for &l5 in &[2usize, 4] {
        let d_phys = build_5d_det(&dw_chk, l5, mf);
        let d_pv = build_5d_det(&dw_chk, l5, 1.0);
        let mut d_arg = (d_phys.1 - d_pv.1 + PI).rem_euclid(2.0 * PI) - PI;
        if d_arg <= -PI {
            d_arg += 2.0 * PI;
        }
        let ratio_5d = (d_phys.0 - d_pv.0, d_arg);
        let ratio_4d = shamir_ratio_det(&vals_chk, &vecs_chk, l5, mf);
        shamir_bridge_checks.push(ShamirBridgeCrossCheckRow {
            l5,
            log_det_5d_over_pv: ratio_5d.0,
            log_det_4d_ht: ratio_4d.0,
            log_det_abs_diff: (ratio_5d.0 - ratio_4d.0).abs(),
            phase_abs_diff: (ratio_5d.1 - ratio_4d.1).abs(),
        });
    }

    // 4. Finite-L_5 Hadamard-quotient crossing sweep across 4 regimes
    let k_cfg = if smoke { 4usize } else { 6usize };
    let l5_list: &[usize] = if smoke {
        &[1, 2, 4, 6, 8, 0]
    } else {
        &[1, 2, 4, 6, 8, 10, 12, 16, 24, 48, 0]
    };
    let regimes: &[(f64, f64)] = if smoke {
        &[(0.8, 0.5)]
    } else {
        &[(0.4, 0.5), (0.8, 0.5), (1.3, 1.4), (1.8, 1.4)]
    };
    let mut crossing_regimes = Vec::with_capacity(regimes.len());
    for &(amp, m0) in regimes {
        let cfgs: Vec<HalfGauge4D> = (0..k_cfg).map(|s| make_half_gauge(s, amp)).collect();
        let mut ht_eigs = Vec::with_capacity(k_cfg * k_cfg);
        let mut raw_ov = vec![(0.0, 0.0); k_cfg * k_cfg];
        let mut min_ht = f64::INFINITY;
        for a in 0..k_cfg {
            for b in 0..k_cfg {
                let dw = build_dw_pair_4d(&cfgs[a], &cfgs[b], m0);
                let (vals, vecs, _) = shamir_ht_eig(&dw);
                for &v in &vals {
                    min_ht = min_ht.min(v.abs());
                }
                ht_eigs.push((vals, vecs));
                raw_ov[a * k_cfg + b] = build_neuberger_ov_det(&dw, mf);
            }
        }
        let norm_kernel = |raw: &[(f64, f64)]| -> (f64, f64, f64) {
            let mut w = vec![C64::ZERO; k_cfg * k_cfg];
            let mut max_off = 0.0f64;
            for a in 0..k_cfg {
                let da = raw[a * k_cfg + a].0;
                for b in 0..k_cfg {
                    let db = raw[b * k_cfg + b].0;
                    let (la, ag) = raw[a * k_cfg + b];
                    let mag = (la - 0.5 * (da + db)).exp();
                    w[a * k_cfg + b] = C64::new(mag * ag.cos(), mag * ag.sin());
                    if a < b && mag > max_off {
                        max_off = mag;
                    }
                }
            }
            let herr = mat_frob_diff(&w, &mat_adj(k_cfg, k_cfg, &w));
            let (ev, _) = hermitian_eig(k_cfg, &w);
            (herr, ev[0], max_off)
        };
        let (_, neub_min, neub_max_off) = norm_kernel(&raw_ov);

        let mut first_neg_l5: Option<usize> = None;
        let mut first_neg_min: Option<f64> = None;
        let mut min_inf = 0.0f64;
        let mut max_off_inf = 0.0f64;
        let mut curve = Vec::with_capacity(l5_list.len());
        for &l5 in l5_list {
            let mut raw = vec![(0.0, 0.0); k_cfg * k_cfg];
            for idx in 0..(k_cfg * k_cfg) {
                raw[idx] = shamir_ratio_det(&ht_eigs[idx].0, &ht_eigs[idx].1, l5, mf);
            }
            let (herr, min_eig, max_off) = norm_kernel(&raw);
            if l5 > 0 && min_eig < -1e-9 && first_neg_l5.is_none() {
                first_neg_l5 = Some(l5);
                first_neg_min = Some(min_eig);
            }
            if l5 == 0 {
                min_inf = min_eig;
                max_off_inf = max_off;
            }
            curve.push(L5CrossingPoint {
                l5,
                herm_error: herr,
                min_eig_quotient: min_eig,
                max_offdiag_mag: max_off,
            });
        }
        crossing_regimes.push(L5CrossingRegimeReport {
            amplitude: amp,
            mass_m0: m0,
            num_configs: k_cfg,
            min_abs_ht: min_ht,
            first_negative_l5: first_neg_l5,
            min_eig_at_first_negative: first_neg_min,
            min_eig_l5_inf: min_inf,
            max_offdiag_l5_inf: max_off_inf,
            neuberger_overlap_min_eig: neub_min,
            neuberger_overlap_max_offdiag: neub_max_off,
            curve,
        });
    }

    // 5. Direct dense 768x768 L_5 = 6 witness
    let direct_768_witness = run_direct_768_witness();

    HadamardDwfReport {
        five_d_fourier_rows,
        bosonic_pv_check,
        ht_hermiticity_error,
        shamir_bridge_checks,
        crossing_regimes,
        direct_768_witness,
    }
}
