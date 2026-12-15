#![forbid(unsafe_code)]
#![deny(warnings)]

use num_complex::Complex64;
use serde::Serialize;

fn omega() -> Complex64 {
    Complex64::new(-0.5, 3.0_f64.sqrt() * 0.5)
}

fn omega2() -> Complex64 {
    let w = omega();
    w * w
}

pub fn eta_log_deriv(tau: Complex64, nmax: usize) -> Complex64 {
    let pi = std::f64::consts::PI;
    let q = (Complex64::new(0.0, 2.0 * pi) * tau).exp();
    let mut s = Complex64::new(0.0, 0.0);
    let mut qn = q;
    for n in 1..=nmax {
        s += Complex64::new(n as f64, 0.0) * qn / (Complex64::new(1.0, 0.0) - qn);
        qn *= q;
        if qn.norm() < 1e-18 {
            break;
        }
    }
    let e2 = Complex64::new(1.0, 0.0) - Complex64::new(24.0, 0.0) * s;
    Complex64::new(0.0, pi / 12.0) * e2
}

pub fn y_weight2(tau: Complex64) -> [Complex64; 3] {
    let pi = std::f64::consts::PI;
    let w = omega();
    let w2 = omega2();
    let e0 = eta_log_deriv(tau / 3.0, 80);
    let e1 = eta_log_deriv((tau + 1.0) / 3.0, 80);
    let e2 = eta_log_deriv((tau + 2.0) / 3.0, 80);
    let e3 = eta_log_deriv(tau * 3.0, 80);
    let y1 = Complex64::new(0.0, 1.0 / (2.0 * pi)) * (e0 + e1 + e2 - Complex64::new(27.0, 0.0) * e3);
    let y2 = Complex64::new(0.0, -1.0 / pi) * (e0 + w2 * e1 + w * e2);
    let y3 = Complex64::new(0.0, -1.0 / pi) * (e0 + w * e1 + w2 * e2);
    [y1, y2, y3]
}

pub fn y_weight4(y: [Complex64; 3]) -> (Complex64, Complex64, Complex64, [Complex64; 3]) {
    let [y1, y2, y3] = y;
    let y4_1 = y1 * y1 + 2.0 * y2 * y3;
    let y4_1p = y3 * y3 + 2.0 * y1 * y2;
    let y4_1pp = y2 * y2 + 2.0 * y1 * y3;
    let y4_3 = [y1 * y1 - y2 * y3, y3 * y3 - y1 * y2, y2 * y2 - y1 * y3];
    (y4_1, y4_1p, y4_1pp, y4_3)
}

pub fn y_weight6(y: [Complex64; 3]) -> (Complex64, [Complex64; 3], [Complex64; 3]) {
    let [y1, y2, y3] = y;
    let (y4_1, y4_1p, _, _) = y_weight4(y);
    let y6_1 = y1 * y1 * y1 + y2 * y2 * y2 + y3 * y3 * y3 - 3.0 * y1 * y2 * y3;
    let y6_3_1 = [y4_1 * y1, y4_1 * y2, y4_1 * y3];
    let y6_3_2 = [y4_1p * y3, y4_1p * y1, y4_1p * y2];
    (y6_1, y6_3_1, y6_3_2)
}

pub fn tau_from_u(u: Complex64) -> Complex64 {
    let w = omega();
    let w2 = omega2();
    (w - u * w2) / (Complex64::new(1.0, 0.0) - u)
}

type Mat3 = [[Complex64; 3]; 3];

fn mat_mul(a: &Mat3, b: &Mat3) -> Mat3 {
    let mut out = [[Complex64::new(0.0, 0.0); 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let mut s = Complex64::new(0.0, 0.0);
            for k in 0..3 {
                s += a[i][k] * b[k][j];
            }
            out[i][j] = s;
        }
    }
    out
}

fn mat_dag(a: &Mat3) -> Mat3 {
    let mut out = [[Complex64::new(0.0, 0.0); 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            out[i][j] = a[j][i].conj();
        }
    }
    out
}

fn mat_vec(a: &Mat3, v: [Complex64; 3]) -> [Complex64; 3] {
    let mut out = [Complex64::new(0.0, 0.0); 3];
    for i in 0..3 {
        out[i] = a[i][0] * v[0] + a[i][1] * v[1] + a[i][2] * v[2];
    }
    out
}

fn mat_det(m: &Mat3) -> Complex64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}

fn build_st_eigenbasis() -> (Mat3, Mat3) {
    let w = omega();
    let w2 = omega2();
    let c = |x: f64| Complex64::new(x, 0.0);
    let s: Mat3 = [
        [c(-1.0 / 3.0), c(2.0 / 3.0), c(2.0 / 3.0)],
        [c(2.0 / 3.0), c(-1.0 / 3.0), c(2.0 / 3.0)],
        [c(2.0 / 3.0), c(2.0 / 3.0), c(-1.0 / 3.0)],
    ];
    let t: Mat3 = [
        [c(1.0), c(0.0), c(0.0)],
        [c(0.0), w, c(0.0)],
        [c(0.0), c(0.0), w2],
    ];
    let st = mat_mul(&s, &t);
    let u: Mat3 = [
        [c(2.0 / 3.0), c(2.0 / 3.0), c(-1.0 / 3.0)],
        [c(2.0 / 3.0) * w, c(-1.0 / 3.0) * w, c(2.0 / 3.0) * w],
        [c(-1.0 / 3.0) * w2, c(2.0 / 3.0) * w2, c(2.0 / 3.0) * w2],
    ];
    (st, u)
}

fn hermitian_eigs_3x3(h: &Mat3) -> [f64; 3] {
    let tr = (h[0][0] + h[1][1] + h[2][2]).re;
    let m01 = (h[0][0] * h[1][1] - h[0][1] * h[1][0]).re;
    let m02 = (h[0][0] * h[2][2] - h[0][2] * h[2][0]).re;
    let m12 = (h[1][1] * h[2][2] - h[1][2] * h[2][1]).re;
    let p2 = m01 + m02 + m12;
    let det = mat_det(h).re;
    let a = tr / 3.0;
    let p = p2 - tr * tr / 3.0;
    let q = -(2.0 * tr * tr * tr / 27.0 - tr * p2 / 3.0 + det);
    if p >= -1e-18 {
        return [a, a, a];
    }
    let rad = (-p / 3.0).sqrt();
    let cos_arg = (-q / (2.0 * rad * rad * rad)).clamp(-1.0, 1.0);
    let phi = cos_arg.acos();
    let pi = std::f64::consts::PI;
    let mut eigs = [
        a + 2.0 * rad * (phi / 3.0).cos(),
        a + 2.0 * rad * ((phi + 2.0 * pi) / 3.0).cos(),
        a + 2.0 * rad * ((phi + 4.0 * pi) / 3.0).cos(),
    ];
    eigs.sort_by(|x, y| x.total_cmp(y));
    eigs
}

fn singular_values_3x3(m: &Mat3) -> [f64; 3] {
    let h = mat_mul(&mat_dag(m), m);
    let e = hermitian_eigs_3x3(&h);
    [e[0].max(0.0).sqrt(), e[1].max(0.0).sqrt(), e[2].max(0.0).sqrt()]
}

fn hermitian_eigvecs_3x3(h: &Mat3) -> ([f64; 3], Mat3) {
    let eigs = hermitian_eigs_3x3(h);
    let mut vecs = [[Complex64::new(0.0, 0.0); 3]; 3];
    for (idx, &lam) in eigs.iter().enumerate() {
        let mut a = *h;
        for (i, row) in a.iter_mut().enumerate() {
            row[i] -= Complex64::new(lam, 0.0);
        }
        let mut best_v = [Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0), Complex64::new(0.0, 0.0)];
        let mut best_n = -1.0_f64;
        for (r1, r2) in [(0, 1), (0, 2), (1, 2)] {
            let ra = a[r1];
            let rb = a[r2];
            let v = [
                ra[1] * rb[2] - ra[2] * rb[1],
                ra[2] * rb[0] - ra[0] * rb[2],
                ra[0] * rb[1] - ra[1] * rb[0],
            ];
            let nrm = (v[0].norm_sqr() + v[1].norm_sqr() + v[2].norm_sqr()).sqrt();
            if nrm > best_n {
                best_n = nrm;
                if nrm > 1e-15 {
                    best_v = [v[0] / nrm, v[1] / nrm, v[2] / nrm];
                }
            }
        }
        vecs[idx] = best_v;
    }
    let mut u_cols: Vec<[Complex64; 3]> = Vec::with_capacity(3);
    for v in vecs {
        let mut w = v;
        for u in &u_cols {
            let proj = u[0].conj() * w[0] + u[1].conj() * w[1] + u[2].conj() * w[2];
            for k in 0..3 {
                w[k] -= proj * u[k];
            }
        }
        let nrm = (w[0].norm_sqr() + w[1].norm_sqr() + w[2].norm_sqr()).sqrt();
        u_cols.push([w[0] / nrm, w[1] / nrm, w[2] / nrm]);
    }
    let mut u_mat = [[Complex64::new(0.0, 0.0); 3]; 3];
    for row in 0..3 {
        for col in 0..3 {
            u_mat[row][col] = u_cols[col][row];
        }
    }
    (eigs, u_mat)
}

pub fn feruglio_neutrino_matrix(y: [Complex64; 3]) -> Mat3 {
    let [y1, y2, y3] = y;
    [
        [2.0 * y1, -y3, -y2],
        [-y3, 2.0 * y2, -y1],
        [-y2, -y1, 2.0 * y3],
    ]
}

#[derive(Debug, Clone, Serialize)]
pub struct CayleyExpansionAudit {
    pub c0: f64,
    pub kappa: f64,
    pub c2_c0_over_c1_sq: f64,
    pub c03_c0_sq_over_c1_cu: f64,
    pub c14_c0_cu_over_c1_p4: f64,
    pub abs_c25: f64,
    pub abs_kappa4: f64,
    pub abs_kappa4_over_kappa: f64,
    pub max_syzygy_residual: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct GcpCkmRow {
    pub u_mag: f64,
    pub phi_over_pi: f64,
    pub abs_xi: f64,
    pub v_us: f64,
    pub v_cb: f64,
    pub v_ub: f64,
    pub j_cp: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SingleModulusTensionAudit {
    pub u_for_v_us: f64,
    pub u_for_me_mtau_linear: f64,
    pub linear_tension_ratio: f64,
    pub u_for_me_mtau_quartic: f64,
    pub quartic_tension_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct NeutrinoScanRow {
    pub mechanism: String,
    pub ordering: String,
    pub best_tau_re: f64,
    pub best_tau_im: f64,
    pub ratio_r: f64,
    pub masses_mev: [f64; 3],
    pub sum_m_nu_mev: f64,
    pub m_bb_min_mev: f64,
    pub m_bb_max_mev: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ModularFlavorAudit {
    pub st_eigenbasis_max_err: f64,
    pub cayley: CayleyExpansionAudit,
    pub gcp_ckm_rows: Vec<GcpCkmRow>,
    pub single_modulus_tension: SingleModulusTensionAudit,
    pub self_dual_eigs: [f64; 3],
    pub self_dual_exact_lambda: f64,
    pub max_det_identity_err: f64,
    pub neutrino_scans: Vec<NeutrinoScanRow>,
}

pub fn run_modular_flavor_audit() -> ModularFlavorAudit {
    let pi = std::f64::consts::PI;
    let w = omega();
    let w2 = omega2();
    let (st, u_ord) = build_st_eigenbasis();
    let u_ord_dag = mat_dag(&u_ord);

    // Check U^dag ST U = diag(w^2, w, 1)
    let diag_st = mat_mul(&u_ord_dag, &mat_mul(&st, &u_ord));
    let target_diag = [w2, w, Complex64::new(1.0, 0.0)];
    let mut st_max_err = 0.0_f64;
    for (i, row) in diag_st.iter().enumerate() {
        for (j, &entry) in row.iter().enumerate() {
            let tgt = if i == j { target_diag[i] } else { Complex64::new(0.0, 0.0) };
            st_max_err = st_max_err.max((entry - tgt).norm());
        }
    }

    // 1. Cauchy integral Taylor expansion in u around tau = omega
    let rad = 0.05;
    let n_pts = 64usize;
    let mut c_y2 = [[Complex64::new(0.0, 0.0); 8]; 3];
    let mut c_y4_1 = [Complex64::new(0.0, 0.0); 6];
    let mut c_y4_1p = [Complex64::new(0.0, 0.0); 6];
    let mut max_syzygy_residual = 0.0_f64;

    for m in 0..n_pts {
        let ang = 2.0 * pi * (m as f64) / (n_pts as f64);
        let u = Complex64::from_polar(rad, ang);
        let tau = tau_from_u(u);
        let y2 = y_weight2(tau);
        let (y4_1, y4_1p, y4_1pp, _) = y_weight4(y2);
        max_syzygy_residual = max_syzygy_residual.max(y4_1pp.norm());

        let one_minus_u = Complex64::new(1.0, 0.0) - u;
        let f2_raw = [
            y2[0] / one_minus_u.powi(2),
            y2[1] / one_minus_u.powi(2),
            y2[2] / one_minus_u.powi(2),
        ];
        let f2 = mat_vec(&u_ord_dag, f2_raw);
        let f4_1 = y4_1 / one_minus_u.powi(4);
        let f4_1p = y4_1p / one_minus_u.powi(4);
        let inv_n = Complex64::new(1.0 / (n_pts as f64), 0.0);
        for k in 0..8 {
            let u_neg_k = u.powi(-(k as i32));
            for (c_row, &f2c) in c_y2.iter_mut().zip(f2.iter()) {
                c_row[k] += f2c * u_neg_k * inv_n;
            }
        }
        for k in 0..6 {
            let u_neg_k = u.powi(-(k as i32));
            c_y4_1[k] += f4_1 * u_neg_k * inv_n;
            c_y4_1p[k] += f4_1p * u_neg_k * inv_n;
        }
    }

    let c0 = c_y2[0][0];
    let c1 = c_y2[1][1];
    let c2 = c_y2[2][2];
    let kappa = (c1 / c0).re;
    let kappa4 = c_y4_1[1] / c_y4_1p[0];

    let cayley = CayleyExpansionAudit {
        c0: c0.re,
        kappa,
        c2_c0_over_c1_sq: ((c2 * c0) / (c1 * c1)).re,
        c03_c0_sq_over_c1_cu: ((c_y2[0][3] * c0 * c0) / (c1 * c1 * c1)).re,
        c14_c0_cu_over_c1_p4: ((c_y2[1][4] * c0.powi(3)) / c1.powi(4)).re,
        abs_c25: c_y2[2][5].norm(),
        abs_kappa4: kappa4.norm(),
        abs_kappa4_over_kappa: kappa4.norm() / kappa,
        max_syzygy_residual,
    };

    // 2. Generalized-CP CKM & Jarlskog scan
    let au = [[1.2, 0.5, -0.4], [0.6, 1.1, 0.3], [-0.3, 0.4, 1.0]];
    let bu = [[0.3, -0.4, 0.2], [-0.5, 0.2, 0.6], [0.4, -0.3, 0.5]];
    let ad = [[0.9, -0.7, 0.5], [-0.8, 1.3, -0.5], [0.4, -0.6, 1.0]];
    let bd = [[-0.4, 0.6, -0.3], [0.7, -0.3, 0.8], [-0.2, 0.5, -0.4]];

    let mut gcp_ckm_rows = Vec::new();
    for (u_mag, phi_pi) in [
        (0.015, 0.25),
        (0.030, 0.25),
        (0.050, 0.25),
        (0.070, 0.25),
        (0.090, 0.25),
        (0.070, 0.0),
        (0.070, 1.0 / 3.0),
    ] {
        let u = Complex64::from_polar(u_mag, phi_pi * pi);
        let tau = tau_from_u(u);
        let y2 = y_weight2(tau);
        let (y4_1, y4_1p, _, _) = y_weight4(y2);
        let (y6_1, _, _) = y_weight6(y2);
        let xi = y4_1 / y4_1p;
        let zeta = (y6_1 * y6_1) / y4_1p.powi(3);
        let q_row = [2i32, 1, 0];
        let mut mu_m = [[Complex64::new(0.0, 0.0); 3]; 3];
        let mut md_m = [[Complex64::new(0.0, 0.0); 3]; 3];
        for i in 0..3 {
            let xiq = xi.powi(q_row[i]);
            for j in 0..3 {
                mu_m[i][j] = xiq * (Complex64::new(au[i][j], 0.0) + Complex64::new(bu[i][j], 0.0) * zeta);
                md_m[i][j] = xiq * (Complex64::new(ad[i][j], 0.0) + Complex64::new(bd[i][j], 0.0) * zeta);
            }
        }
        let (_, uu) = hermitian_eigvecs_3x3(&mat_mul(&mu_m, &mat_dag(&mu_m)));
        let (_, ud) = hermitian_eigvecs_3x3(&mat_mul(&md_m, &mat_dag(&md_m)));
        let v = mat_mul(&mat_dag(&uu), &ud);
        let j_cp = (v[0][1] * v[1][2] * v[0][2].conj() * v[1][1].conj()).im;
        gcp_ckm_rows.push(GcpCkmRow {
            u_mag,
            phi_over_pi: phi_pi,
            abs_xi: xi.norm(),
            v_us: v[0][1].norm(),
            v_cb: v[1][2].norm(),
            v_ub: v[0][2].norm(),
            j_cp,
        });
    }

    // 3. Single-modulus tension quantifier
    let abs_k4 = kappa4.norm();
    let me_over_mtau: f64 = 0.51099895 / 1776.86;
    let u_vus = 0.2250 / abs_k4;
    let u_etau_lin = me_over_mtau.sqrt() / abs_k4;
    let u_etau_q4 = me_over_mtau.powf(0.25) / abs_k4;
    let single_modulus_tension = SingleModulusTensionAudit {
        u_for_v_us: u_vus,
        u_for_me_mtau_linear: u_etau_lin,
        linear_tension_ratio: u_vus / u_etau_lin,
        u_for_me_mtau_quartic: u_etau_q4,
        quartic_tension_ratio: u_vus / u_etau_q4,
    };

    // 4. Self-dual tau = i spectrum and universal determinant identity
    let yi = y_weight2(Complex64::new(0.0, 1.0));
    let mi = feruglio_neutrino_matrix(yi);
    let y1i = yi[0].re;
    let mut mi_norm = [[Complex64::new(0.0, 0.0); 3]; 3];
    for a in 0..3 {
        for b in 0..3 {
            mi_norm[a][b] = mi[a][b] / y1i;
        }
    }
    let self_dual_eigs = hermitian_eigs_3x3(&mi_norm);
    let self_dual_exact_lambda = 3.0 * (3.0_f64.sqrt() - 1.0);

    let mut max_det_identity_err = 0.0_f64;
    for tau in [
        w,
        Complex64::new(0.0, 1.0),
        Complex64::new(-0.05, 1.08),
        Complex64::new(0.2, 1.3),
    ] {
        let y = y_weight2(tau);
        let mnu = feruglio_neutrino_matrix(y);
        let det_m = mat_det(&mnu);
        let (y6_1, _, _) = y_weight6(y);
        max_det_identity_err = max_det_identity_err.max((det_m - (-2.0 * y6_1)).norm());
    }

    // 5. Neutrino ordering scans near tau = i
    let dm21_sq = 7.41e-5;
    let dm31_sq_no = 2.511e-3;
    let dm32_sq_io = 2.498e-3;

    let mut best_no: Option<(f64, NeutrinoScanRow)> = None;
    let mut best_io: Option<(f64, NeutrinoScanRow)> = None;
    let mut best_ss: Option<(f64, NeutrinoScanRow)> = None;

    for ix in -40..=40 {
        for iy in 0..80 {
            let tau = Complex64::new((ix as f64) * 0.005, 0.98 + (iy as f64) * 0.005);
            if tau.norm() < 0.9999 {
                continue;
            }
            let mnu = feruglio_neutrino_matrix(y_weight2(tau));
            let [s0, s1, s2] = singular_values_3x3(&mnu);
            if s2 > s0 + 1e-9 {
                let r_no = (s1 * s1 - s0 * s0) / (s2 * s2 - s0 * s0);
                let err_no = (r_no - dm21_sq / dm31_sq_no).abs();
                if best_no.as_ref().is_none_or(|b| err_no < b.0) {
                    let sc = (dm31_sq_no / (s2 * s2 - s0 * s0)).sqrt();
                    let masses = [s0 * sc * 1e3, s1 * sc * 1e3, s2 * sc * 1e3];
                    let mee = mnu[0][0].norm() * sc * 1e3;
                    best_no = Some((
                        err_no,
                        NeutrinoScanRow {
                            mechanism: "Minimal Weinberg (A_4)".to_string(),
                            ordering: "NO".to_string(),
                            best_tau_re: tau.re,
                            best_tau_im: tau.im,
                            ratio_r: r_no,
                            masses_mev: masses,
                            sum_m_nu_mev: masses[0] + masses[1] + masses[2],
                            m_bb_min_mev: mee,
                            m_bb_max_mev: mee,
                        },
                    ));
                }
                let r_io = (s2 * s2 - s1 * s1) / (s2 * s2 - s0 * s0);
                let err_io = (r_io - dm21_sq / dm32_sq_io).abs();
                if best_io.as_ref().is_none_or(|b| err_io < b.0) {
                    let sc = (dm32_sq_io / (s2 * s2 - s0 * s0)).sqrt();
                    let masses = [s1 * sc * 1e3, s2 * sc * 1e3, s0 * sc * 1e3];
                    let mee = mnu[0][0].norm() * sc * 1e3;
                    best_io = Some((
                        err_io,
                        NeutrinoScanRow {
                            mechanism: "Minimal Weinberg (A_4)".to_string(),
                            ordering: "IO".to_string(),
                            best_tau_re: tau.re,
                            best_tau_im: tau.im,
                            ratio_r: r_io,
                            masses_mev: masses,
                            sum_m_nu_mev: masses[0] + masses[1] + masses[2],
                            m_bb_min_mev: mee,
                            m_bb_max_mev: mee,
                        },
                    ));
                }
            }
            if iy >= 1 && s0 >= 1e-6 {
                let inv0 = 1.0 / s2;
                let inv1 = 1.0 / s1;
                let inv2 = 1.0 / s0;
                let r_no = (inv1 * inv1 - inv0 * inv0) / (inv2 * inv2 - inv0 * inv0);
                let err = (r_no - dm21_sq / dm31_sq_no).abs();
                if best_ss.as_ref().is_none_or(|b| err < b.0) {
                    let sc = (dm31_sq_no / (inv2 * inv2 - inv0 * inv0)).sqrt();
                    let m1 = inv0 * sc;
                    let m2 = inv1 * sc;
                    let m3 = inv2 * sc;
                    let (s12_2, c12_2, s13_2, c13_2) = (0.307, 0.693, 0.0220, 0.9780);
                    let mbb_min = (c13_2 * (c12_2 * m1 - s12_2 * m2) - s13_2 * m3).max(0.0);
                    let mbb_max = c13_2 * (c12_2 * m1 + s12_2 * m2) + s13_2 * m3;
                    best_ss = Some((
                        err,
                        NeutrinoScanRow {
                            mechanism: "Spin(10) Type-I Seesaw".to_string(),
                            ordering: "NO".to_string(),
                            best_tau_re: tau.re,
                            best_tau_im: tau.im,
                            ratio_r: r_no,
                            masses_mev: [m1 * 1e3, m2 * 1e3, m3 * 1e3],
                            sum_m_nu_mev: (m1 + m2 + m3) * 1e3,
                            m_bb_min_mev: mbb_min * 1e3,
                            m_bb_max_mev: mbb_max * 1e3,
                        },
                    ));
                }
            }
        }
    }

    ModularFlavorAudit {
        st_eigenbasis_max_err: st_max_err,
        cayley,
        gcp_ckm_rows,
        single_modulus_tension,
        self_dual_eigs,
        self_dual_exact_lambda,
        max_det_identity_err,
        neutrino_scans: vec![
            best_no.expect("Weinberg NO scan").1,
            best_io.expect("Weinberg IO scan").1,
            best_ss.expect("Type-I seesaw NO scan").1,
        ],
    }
}
