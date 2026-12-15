#![forbid(unsafe_code)]
#![deny(warnings)]

//! Theorem 3 numerical verification:
//! - Exact 5D Shamir DWF + local `Spin(7)` mirror-wall Nambu-Gorkov Majorana Yukawa audit
//! - Case A (real `y = 1`, `phi(theta t) = -phi(t)`): exact `Theta`-symmetry, PSD `4 x 4`
//!   Pfaffian & determinant reflection kernels, incompatible with scalar kinetic cross-cut
//! - Case B (imag `iy = i`, `phi(theta t) = +phi(t)`): exact `Theta`-symmetry, PSD `4 x 4`
//!   Pfaffian & determinant reflection kernels, compatible with propagating scalar kinetic term
//! - Negative control: real `y = 1` with even/constant `phi = 1` violates `Theta`-symmetry
//! - Physical-wall massless vs mirror-wall gapped propagator norms & non-`Theta` complex phase

use serde::Serialize;

use crate::linalg::{
    euclidean_gammas, extract_sub, hermitian_eig, mat_adj, mat_frob_diff, mat_inv, mat_log_det,
    mat_mul, C64,
};

#[derive(Debug, Clone, Serialize)]
pub struct Spin7SingleBackgroundRow {
    pub case_name: String,
    pub theta_symmetry_error: f64,
    pub m_ng_hermiticity_error: f64,
    pub m_ng_min_eig: f64,
    pub m_ng_max_eig: f64,
    pub log_abs_det: f64,
    pub arg_det: f64,
    pub phys_wall_prop_norm: f64,
    pub mirror_wall_prop_norm: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Spin7KernelRow {
    pub case_name: String,
    pub num_configs: usize,
    pub det_kernel_herm_error: f64,
    pub det_kernel_min_eig: f64,
    pub pf_kernel_herm_error: f64,
    pub pf_kernel_min_eig: f64,
    pub max_offdiag_pf_phase_abs: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Spin7MirrorRpReport {
    pub t_len: usize,
    pub l5: usize,
    pub single_backgrounds: Vec<Spin7SingleBackgroundRow>,
    pub reflection_kernels: Vec<Spin7KernelRow>,
    pub non_theta_generic_pf_phase_abs: f64,
}

pub fn run_spin7_mirror_rp_audit() -> Spin7MirrorRpReport {
    let (gammas, _) = euclidean_gammas();
    let mut c_mat = [[C64::ZERO; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            let mut s = C64::ZERO;
            for k in 0..4 {
                s = s.add(gammas[0][i][k].mul(gammas[2][k][j]));
            }
            c_mat[i][j] = s;
        }
    }
    let t_len = 6usize;
    let l5 = 4usize;
    let n = t_len * l5 * 4;
    let ng_dim = 2 * n;

    // 4D Z^4 Wilson APBC at p_s = (0,0,0), M_0 = 1.4
    let mut d4 = vec![C64::ZERO; (4 * t_len) * (4 * t_len)];
    let b_s = -1.4 + 1.0;
    for t in 0..t_len {
        for sa in 0..4 {
            d4[(t * 4 + sa) * (4 * t_len) + (t * 4 + sa)] = C64::new(b_s, 0.0);
            for sb in 0..4 {
                let id = if sa == sb { C64::ONE } else { C64::ZERO };
                let fwd = gammas[0][sa][sb].sub(id).scale(0.5);
                let bwd = gammas[0][sa][sb].scale(-1.0).sub(id).scale(0.5);
                if t + 1 < t_len {
                    d4[(t * 4 + sa) * (4 * t_len) + ((t + 1) * 4 + sb)] = fwd;
                } else {
                    d4[(t * 4 + sa) * (4 * t_len) + sb] = fwd.scale(-1.0);
                }
                if t > 0 {
                    d4[(t * 4 + sa) * (4 * t_len) + ((t - 1) * 4 + sb)] = bwd;
                } else {
                    d4[sa * (4 * t_len) + ((t_len - 1) * 4 + sb)] = bwd.scale(-1.0);
                }
            }
        }
    }

    let mut d5 = vec![C64::ZERO; n * n];
    let p_r = [1.0, 1.0, 0.0, 0.0];
    let p_l = [0.0, 0.0, 1.0, 1.0];
    let mf = 1e-4;
    for s in 0..l5 {
        for t1 in 0..t_len {
            for t2 in 0..t_len {
                for sa in 0..4 {
                    for sb in 0..4 {
                        let mut v = d4[(t1 * 4 + sa) * (4 * t_len) + (t2 * 4 + sb)];
                        if t1 == t2 && sa == sb {
                            v = v.add(C64::ONE);
                        }
                        d5[((t1 * l5 + s) * 4 + sa) * n + ((t2 * l5 + s) * 4 + sb)] = v;
                    }
                }
            }
            for sp in 0..4 {
                let r = (t1 * l5 + s) * 4 + sp;
                if s + 1 < l5 {
                    d5[r * n + ((t1 * l5 + s + 1) * 4 + sp)] = C64::new(-p_l[sp], 0.0);
                } else {
                    d5[r * n + ((t1 * l5) * 4 + sp)] = C64::new(mf * p_l[sp], 0.0);
                }
                if s > 0 {
                    d5[r * n + ((t1 * l5 + s - 1) * 4 + sp)] = C64::new(-p_r[sp], 0.0);
                } else {
                    d5[r * n + ((t1 * l5 + l5 - 1) * 4 + sp)] = C64::new(mf * p_r[sp], 0.0);
                }
            }
        }
    }

    let mut gr = vec![C64::ZERO; n * n];
    for t in 0..t_len {
        let rt = t_len - 1 - t;
        for s in 0..l5 {
            for sa in 0..4 {
                for sb in 0..4 {
                    gr[((t * l5 + s) * 4 + sa) * n + ((rt * l5 + s) * 4 + sb)] = gammas[0][sa][sb];
                }
            }
        }
    }
    let mut g_ng = vec![C64::ZERO; ng_dim * ng_dim];
    for i in 0..n {
        for j in 0..n {
            g_ng[i * ng_dim + (n + j)] = gr[i * n + j];
            g_ng[(n + i) * ng_dim + j] = gr[i * n + j];
        }
    }

    let build_m_ng = |alpha: C64, beta: C64, phi: &[C64; 6]| -> Vec<C64> {
        let mut m_ng = vec![C64::ZERO; ng_dim * ng_dim];
        for i in 0..n {
            for j in 0..n {
                m_ng[(n + i) * ng_dim + j] = d5[i * n + j];
                m_ng[j * ng_dim + (n + i)] = d5[i * n + j].scale(-1.0);
            }
        }
        let s_mir = l5 - 1;
        for t in 0..t_len {
            for sa in 0..4 {
                for sb in 0..4 {
                    let a11 = c_mat[sa][sb].scale(2.0 * p_r[sb]).mul(alpha).mul(phi[t]);
                    let a22 = c_mat[sb][sa]
                        .conj()
                        .scale(2.0 * p_l[sa])
                        .mul(beta)
                        .mul(phi[t].conj());
                    let i = (t * l5 + s_mir) * 4 + sa;
                    let j = (t * l5 + s_mir) * 4 + sb;
                    m_ng[i * ng_dim + j] = m_ng[i * ng_dim + j].add(a11);
                    m_ng[(n + i) * ng_dim + (n + j)] =
                        m_ng[(n + i) * ng_dim + (n + j)].add(a22);
                }
            }
        }
        m_ng
    };

    let phi_even = [
        C64::new(0.8, 0.3),
        C64::new(0.5, -0.2),
        C64::new(1.1, 0.1),
        C64::new(1.1, 0.1),
        C64::new(0.5, -0.2),
        C64::new(0.8, 0.3),
    ];
    let phi_odd = [
        C64::new(0.8, 0.3),
        C64::new(0.5, -0.2),
        C64::new(1.1, 0.1),
        C64::new(-1.1, -0.1),
        C64::new(-0.5, 0.2),
        C64::new(-0.8, -0.3),
    ];
    let phi_const = [C64::ONE; 6];

    let half_n = (t_len / 2) * l5 * 4;
    let mut idx_plus = Vec::new();
    for i in half_n..n {
        idx_plus.push(i);
    }
    for i in half_n..n {
        idx_plus.push(n + i);
    }

    let cases = [
        ("case_a_real_y_odd_phi", C64::ONE, C64::ONE, phi_odd),
        ("case_b_imag_y_even_phi", C64::I, C64::I, phi_even),
        ("case_b_imag_y_const_phi", C64::I, C64::I, phi_const),
        ("control_real_y_const_phi_breaks", C64::ONE, C64::ONE, phi_const),
    ];
    let mut single_backgrounds = Vec::with_capacity(cases.len());
    for &(label, alpha, beta, ref phi) in &cases {
        let m_ng = build_m_ng(alpha, beta, phi);
        let m_adj = mat_adj(ng_dim, ng_dim, &m_ng);
        let sym = mat_mul(
            ng_dim,
            ng_dim,
            ng_dim,
            &mat_mul(ng_dim, ng_dim, ng_dim, &g_ng, &m_adj),
            &g_ng,
        );
        let theta_err = mat_frob_diff(&sym, &m_ng);
        let g_inv = mat_inv(ng_dim, &m_ng);
        let m_refl = mat_mul(ng_dim, ng_dim, ng_dim, &g_inv, &g_ng);
        let sub = extract_sub(ng_dim, &m_refl, &idx_plus);
        let herm_err = mat_frob_diff(&sub, &mat_adj(idx_plus.len(), idx_plus.len(), &sub));
        let (ev, _) = hermitian_eig(idx_plus.len(), &sub);
        let (ld, arg) = mat_log_det(ng_dim, &m_ng);

        let mut phys_norm_sq = 0.0;
        let mut mir_norm_sq = 0.0;
        let s_mir = l5 - 1;
        for sa in 0..4 {
            for sb in 0..4 {
                let i_p = (3 * l5) * 4 + sa;
                let j_p = sa * 0 + sb;
                let _ = j_p;
                let j_p0 = sb;
                phys_norm_sq += g_inv[i_p * ng_dim + (n + j_p0)].norm_sqr();
                let i_m = (3 * l5 + s_mir) * 4 + sa;
                let j_m0 = s_mir * 4 + sb;
                mir_norm_sq += g_inv[i_m * ng_dim + (n + j_m0)].norm_sqr();
            }
        }
        single_backgrounds.push(Spin7SingleBackgroundRow {
            case_name: label.to_string(),
            theta_symmetry_error: theta_err,
            m_ng_hermiticity_error: herm_err,
            m_ng_min_eig: ev[0],
            m_ng_max_eig: *ev.last().unwrap(),
            log_abs_det: ld,
            arg_det: arg,
            phys_wall_prop_norm: phys_norm_sq.sqrt(),
            mirror_wall_prop_norm: mir_norm_sq.sqrt(),
        });
    }

    // 4 x 4 Reflection kernels W_ab^det and W_ab^Pf for Case A and Case B
    let half_phis: [[C64; 3]; 4] = [
        [C64::ZERO, C64::ZERO, C64::ZERO],
        [C64::ONE, C64::ONE, C64::ONE],
        [C64::new(0.8, 0.5), C64::new(-0.4, 0.9), C64::new(1.2, -0.3)],
        [C64::new(-0.6, -0.7), C64::new(1.1, 0.4), C64::new(0.2, 1.3)],
    ];
    let mut reflection_kernels = Vec::with_capacity(2);
    for &(label, alpha, beta, sign_theta) in &[
        ("kernel_case_a_real_y_odd_phi", C64::ONE, C64::ONE, -1.0f64),
        ("kernel_case_b_imag_y_even_phi", C64::I, C64::I, 1.0f64),
    ] {
        let mut raw = vec![(0.0, 0.0); 16];
        let mut max_off_phase = 0.0f64;
        for a in 0..4 {
            for b in 0..4 {
                let mut phi = [C64::ZERO; 6];
                for dt in 0..3 {
                    phi[3 + dt] = half_phis[a][dt];
                    phi[2 - dt] = half_phis[b][dt].scale(sign_theta);
                }
                let m_ng = build_m_ng(alpha, beta, &phi);
                raw[a * 4 + b] = mat_log_det(ng_dim, &m_ng);
                if a != b {
                    max_off_phase = max_off_phase.max((0.5 * raw[a * 4 + b].1).abs());
                }
            }
        }
        let mut w_det = vec![C64::ZERO; 16];
        let mut w_pf = vec![C64::ZERO; 16];
        for a in 0..4 {
            let da = raw[a * 4 + a].0;
            for b in 0..4 {
                let db = raw[b * 4 + b].0;
                let (la, ag) = raw[a * 4 + b];
                let mag = (la - 0.5 * (da + db)).exp();
                w_det[a * 4 + b] = C64::new(mag * ag.cos(), mag * ag.sin());
                let pmag = (0.5 * (la - 0.5 * (da + db))).exp();
                w_pf[a * 4 + b] = C64::new(pmag * (0.5 * ag).cos(), pmag * (0.5 * ag).sin());
            }
        }
        let hd = mat_frob_diff(&w_det, &mat_adj(4, 4, &w_det));
        let (evd, _) = hermitian_eig(4, &w_det);
        let hp = mat_frob_diff(&w_pf, &mat_adj(4, 4, &w_pf));
        let (evp, _) = hermitian_eig(4, &w_pf);
        reflection_kernels.push(Spin7KernelRow {
            case_name: label.to_string(),
            num_configs: 4,
            det_kernel_herm_error: hd,
            det_kernel_min_eig: evd[0],
            pf_kernel_herm_error: hp,
            pf_kernel_min_eig: evp[0],
            max_offdiag_pf_phase_abs: max_off_phase,
        });
    }

    // Generic non-Theta-symmetric complex phase check (honesty witness)
    let phi_generic = [
        C64::new(0.8, 0.5),
        C64::new(-0.3, 0.9),
        C64::new(1.1, -0.4),
        C64::new(0.4, 0.8),
        C64::new(-0.9, -0.2),
        C64::new(0.6, 1.0),
    ];
    let (_, arg_gen) = mat_log_det(ng_dim, &build_m_ng(C64::I, C64::I, &phi_generic));
    let non_theta_generic_pf_phase_abs = (0.5 * arg_gen).abs();

    Spin7MirrorRpReport {
        t_len,
        l5,
        single_backgrounds,
        reflection_kernels,
        non_theta_generic_pf_phase_abs,
    }
}
