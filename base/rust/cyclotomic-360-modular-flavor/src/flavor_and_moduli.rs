//! Exact `Gamma_3 ~= A_4` modular-flavor spectrum and `SL(2, Z)`-invariant Kahler supergravity
//! moduli-stabilization wall on `H / SL(2, Z)`.

use crate::modular_forms::{
    a4_weight4_forms, a4_weight6_triplets, dedekind_eta, eisenstein_e2_star, eisenstein_e4,
    eisenstein_e6, feruglio_y_weight2, mobius_s, mobius_st, mobius_t, omega_c64,
    poincare_u_from_tau, tau_from_poincare_u,
};
use nalgebra::Matrix3;
use num_complex::Complex64;
use serde::Serialize;
use std::f64::consts::PI;

/// Exact `Z_3^{ST}`-hierarchical `A_4` charged-lepton mass matrix `M_e(tau)` with
/// `L ~ 3` (weight 0) and `(tau^c, mu^c, e^c) ~ (1'', 1, 1')` of modular weights `(2, 4, 6)` in rows `(0, 1, 2)`:
/// - Row 0 (weight 2, `1'` contraction): `g1 * (Y^{(2)}_2, Y^{(2)}_1, Y^{(2)}_3)`
/// - Row 1 (weight 4, `1`  contraction): `g2 * (Y^{(4)}_1, Y^{(4)}_3, Y^{(4)}_2)`
/// - Row 2 (weight 6, `1''` contraction): `g3 * (Y^{(6)}_{3,2,3}, Y^{(6)}_{3,2,2}, Y^{(6)}_{3,2,1})
///                                       + g3p * (Y^{(6)}_{3,1,3}, Y^{(6)}_{3,1,2}, Y^{(6)}_{3,1,1})`
/// At `tau = omega` (`u = 0`), all three rows collapse onto `(omega, 1, -omega^2/2)`, forcing exact
/// rank 1 (`m_e = m_mu = 0`); for `0 < |u| << 1`, singular values scale as `1 : |u| : |u|^2`.
pub fn charged_lepton_mass_matrix(
    tau: Complex64,
    g1: f64,
    g2: f64,
    g3: f64,
    g3p: f64,
) -> Matrix3<Complex64> {
    let y2 = feruglio_y_weight2(tau);
    let (_, _, y4_3) = a4_weight4_forms(y2);
    let (y6_1, y6_2) = a4_weight6_triplets(y2);

    Matrix3::new(
        g1 * y2[1],
        g1 * y2[0],
        g1 * y2[2],
        g2 * y4_3[0],
        g2 * y4_3[2],
        g2 * y4_3[1],
        g3 * y6_2[2] + g3p * y6_1[2],
        g3 * y6_2[1] + g3p * y6_1[1],
        g3 * y6_2[0] + g3p * y6_1[0],
    )
}

/// Minimal Feruglio `A_4` weight-2 Weinberg-operator neutrino mass matrix `M_nu(tau)`.
pub fn neutrino_weinberg_matrix(tau: Complex64) -> Matrix3<Complex64> {
    let [y1, y2, y3] = feruglio_y_weight2(tau);
    Matrix3::new(
        2.0 * y1,
        -y3,
        -y2,
        -y3,
        2.0 * y2,
        -y1,
        -y2,
        -y1,
        2.0 * y3,
    )
}

/// Returns ascending singular values `s0 <= s1 <= s2` and corresponding right singular vectors `V`
/// (`M^dag M = V diag(s^2) V^dag`) computed via direct complex SVD for full `1e-16` precision on
/// rank-deficient fixed-point matrices.
fn sorted_svd_spectrum(m: &Matrix3<Complex64>) -> ([f64; 3], Matrix3<Complex64>) {
    let svd = m.svd(true, true);
    let v_t = svd.v_t.expect("SVD V^dag present");
    let v = v_t.adjoint();
    let mut order = [0usize, 1, 2];
    order.sort_by(|&a, &b| {
        svd.singular_values[a]
            .partial_cmp(&svd.singular_values[b])
            .expect("finite singular values")
    });
    let mut vals = [0.0f64; 3];
    let mut vecs = Matrix3::zeros();
    for (col_new, &col_old) in order.iter().enumerate() {
        vals[col_new] = svd.singular_values[col_old].max(0.0);
        for row in 0..3 {
            vecs[(row, col_new)] = v[(row, col_old)];
        }
    }
    (vals, vecs)
}

/// Extracts `(sin^2 theta_12, sin^2 theta_23, sin^2 theta_13)` from `U_PMNS = U_e^dag U_nu`.
fn pmns_angles_from_u(u: &Matrix3<Complex64>) -> (f64, f64, f64) {
    let s13_sq = u[(0, 2)].norm_sqr();
    let c13_sq = (1.0 - s13_sq).max(1e-15);
    let s12_sq = u[(0, 1)].norm_sqr() / c13_sq;
    let s23_sq = u[(1, 2)].norm_sqr() / c13_sq;
    (s12_sq, s23_sq, s13_sq)
}

/// Hyperbolic Poincare-disk distance `|u|` from `tau` to the `SL(2, Z)`-orbit of `omega`
/// (taking the minimum over adjacent `T`-translates `tau, tau - 1, tau + 1`).
pub fn u_dist_to_omega_orbit(tau: Complex64) -> f64 {
    let u0 = poincare_u_from_tau(tau).norm();
    let um1 = poincare_u_from_tau(tau - Complex64::new(1.0, 0.0)).norm();
    let up1 = poincare_u_from_tau(tau + Complex64::new(1.0, 0.0)).norm();
    u0.min(um1).min(up1)
}

#[derive(Debug, Clone, Serialize)]
pub struct FlavorRayPoint {
    pub u_abs: f64,
    pub u_arg_rad: f64,
    pub tau_re: f64,
    pub tau_im: f64,
    pub me_over_mtau: f64,
    pub mmu_over_mtau: f64,
    pub mnu1_over_mnu3: f64,
    pub mnu2_over_mnu3: f64,
    pub sin2_theta12: f64,
    pub sin2_theta23: f64,
    pub sin2_theta13: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct FlavorSpectrumReport {
    pub couplings_o1: [f64; 4],
    pub fixed_point_omega_me_over_mtau: f64,
    pub fixed_point_omega_mmu_over_mtau: f64,
    pub fixed_point_omega_mnu_ratios: [f64; 3],
    pub negative_control_i_me_over_mtau: f64,
    pub negative_control_i_mmu_over_mtau: f64,
    pub negative_control_i_mnu_ratios: [f64; 3],
    pub radial_scaling_slope_mu: f64,
    pub radial_scaling_slope_e: f64,
    pub radial_ray_phi0: Vec<FlavorRayPoint>,
    pub angular_ring_u003: Vec<FlavorRayPoint>,
}

pub fn run_flavor_spectrum_audit() -> FlavorSpectrumReport {
    let (g1, g2, g3, g3p) = (1.0, 1.0, 1.0, 0.5);

    let w = omega_c64();
    let (se_w, _) = sorted_svd_spectrum(&charged_lepton_mass_matrix(w, g1, g2, g3, g3p));
    let (snu_w, _) = sorted_svd_spectrum(&neutrino_weinberg_matrix(w));

    let i_pt = Complex64::new(0.0, 1.0);
    let (se_i, _) = sorted_svd_spectrum(&charged_lepton_mass_matrix(i_pt, g1, g2, g3, g3p));
    let (snu_i, _) = sorted_svd_spectrum(&neutrino_weinberg_matrix(i_pt));

    let radii = [0.0, 0.005, 0.01, 0.02, 0.03, 0.05, 0.08, 0.12, 0.18, 0.25];
    let mut radial_ray_phi0 = Vec::new();
    for &r in &radii {
        let u = Complex64::new(r, 0.0);
        let tau = tau_from_poincare_u(u);
        let (se, ue) = sorted_svd_spectrum(&charged_lepton_mass_matrix(tau, g1, g2, g3, g3p));
        let (snu, unu) = sorted_svd_spectrum(&neutrino_weinberg_matrix(tau));
        let upmns = ue.adjoint() * unu;
        let (s12, s23, s13) = pmns_angles_from_u(&upmns);
        radial_ray_phi0.push(FlavorRayPoint {
            u_abs: r,
            u_arg_rad: 0.0,
            tau_re: tau.re,
            tau_im: tau.im,
            me_over_mtau: se[0] / se[2],
            mmu_over_mtau: se[1] / se[2],
            mnu1_over_mnu3: snu[0] / snu[2],
            mnu2_over_mnu3: snu[1] / snu[2],
            sin2_theta12: s12,
            sin2_theta23: s23,
            sin2_theta13: s13,
        });
    }

    let p_lo = &radial_ray_phi0[1];
    let p_hi = &radial_ray_phi0[3];
    let dlog_r = (p_hi.u_abs / p_lo.u_abs).ln();
    let radial_scaling_slope_mu = (p_hi.mmu_over_mtau / p_lo.mmu_over_mtau).ln() / dlog_r;
    let radial_scaling_slope_e = (p_hi.me_over_mtau / p_lo.me_over_mtau).ln() / dlog_r;

    let mut angular_ring_u003 = Vec::new();
    let r_ring = 0.03;
    for k in 0..=6 {
        let phi = (k as f64) * PI / 9.0;
        let u = Complex64::from_polar(r_ring, phi);
        let tau = tau_from_poincare_u(u);
        let (se, ue) = sorted_svd_spectrum(&charged_lepton_mass_matrix(tau, g1, g2, g3, g3p));
        let (snu, unu) = sorted_svd_spectrum(&neutrino_weinberg_matrix(tau));
        let upmns = ue.adjoint() * unu;
        let (s12, s23, s13) = pmns_angles_from_u(&upmns);
        angular_ring_u003.push(FlavorRayPoint {
            u_abs: r_ring,
            u_arg_rad: phi,
            tau_re: tau.re,
            tau_im: tau.im,
            me_over_mtau: se[0] / se[2],
            mmu_over_mtau: se[1] / se[2],
            mnu1_over_mnu3: snu[0] / snu[2],
            mnu2_over_mnu3: snu[1] / snu[2],
            sin2_theta12: s12,
            sin2_theta23: s23,
            sin2_theta13: s13,
        });
    }

    FlavorSpectrumReport {
        couplings_o1: [g1, g2, g3, g3p],
        fixed_point_omega_me_over_mtau: se_w[0] / se_w[2],
        fixed_point_omega_mmu_over_mtau: se_w[1] / se_w[2],
        fixed_point_omega_mnu_ratios: [snu_w[0] / snu_w[2], snu_w[1] / snu_w[2], 1.0],
        negative_control_i_me_over_mtau: se_i[0] / se_i[2],
        negative_control_i_mmu_over_mtau: se_i[1] / se_i[2],
        negative_control_i_mnu_ratios: [snu_i[0] / snu_i[2], snu_i[1] / snu_i[2], 1.0],
        radial_scaling_slope_mu,
        radial_scaling_slope_e,
        radial_ray_phi0,
        angular_ring_u003,
    }
}

/// Evaluates `H(tau) = (E_6 / eta^12)^m * (E_4 / eta^8)^n * (1 + c * j(tau) / 1728)`
/// and its exact analytic derivative `H'(tau)` using Ramanujan's differential identities.
pub fn superpotential_h_and_deriv(
    tau: Complex64,
    m: u32,
    n: u32,
    c: f64,
) -> (Complex64, Complex64) {
    let e4 = eisenstein_e4(tau);
    let e6 = eisenstein_e6(tau);
    let eta = dedekind_eta(tau);
    let eta8 = eta.powu(8);
    let eta12 = eta.powu(12);
    let eta24 = eta12 * eta12;

    let a = e6 / eta12;
    let b = e4 / eta8;
    let j_val = b.powu(3);
    let p_val = Complex64::new(1.0, 0.0) + (c / 1728.0) * j_val;

    let two_pi_i = Complex64::new(0.0, 2.0 * PI);
    let a_prime = -0.5 * two_pi_i * (e4 * e4) / eta12;
    let b_prime = -(1.0 / 3.0) * two_pi_i * e6 / eta8;
    let p_prime = -(c / 1728.0) * two_pi_i * (e4 * e4 * e6) / eta24;

    let a_pow = a.powu(m);
    let b_pow = b.powu(n);
    let h_val = a_pow * b_pow * p_val;

    let mut h_prime = Complex64::new(0.0, 0.0);
    if m > 0 {
        h_prime += (m as f64) * a.powu(m - 1) * a_prime * b_pow * p_val;
    }
    if n > 0 {
        h_prime += a_pow * (n as f64) * b.powu(n - 1) * b_prime * p_val;
    }
    h_prime += a_pow * b_pow * p_prime;

    (h_val, h_prime)
}

/// Exact `SL(2, Z)`-invariant Kahler supergravity scalar potential `V_F(tau, conj(tau))`
/// for `K = -3 log(-i(tau - conj(tau)))`, `W = H(tau) / eta(tau)^6`, and uplift `uplift_a`.
pub fn sugra_vf(tau: Complex64, m: u32, n: u32, c: f64, uplift_a: f64) -> f64 {
    let two_im = 2.0 * tau.im;
    let eta = dedekind_eta(tau);
    let e2_star = eisenstein_e2_star(tau);
    let (h_val, h_prime) = superpotential_h_and_deriv(tau, m, n, c);

    let cov_h = h_prime - Complex64::new(0.0, 0.5 * PI) * e2_star * h_val;
    let phi = two_im * eta.norm_sqr().powi(2);
    let bracket = (two_im * two_im / 3.0) * cov_h.norm_sqr() + (uplift_a - 3.0) * h_val.norm_sqr();
    bracket / phi.powi(3)
}

/// Extracts the exact `Z_3`-invariant Poincare-disk Taylor coefficients around `u = 0` (`tau = omega`):
///   `V(u) = v0 + m_u_sq |u|^2 + c3_re Re(u^3) - c3_im Im(u^3) + c4 |u|^4 + O(|u|^5)`
/// returning `(v0, m_u_sq, c3_re, c3_im, c4, anisotropy_err)`.
pub fn extract_z3_normal_form_signed(
    m: u32,
    n: u32,
    c: f64,
    uplift_a: f64,
) -> (f64, f64, f64, f64, f64, f64) {
    let eval_polar = |r: f64, phi: f64| -> f64 {
        sugra_vf(tau_from_poincare_u(Complex64::from_polar(r, phi)), m, n, c, uplift_a)
    };
    let v0 = eval_polar(0.0, 0.0);

    let ring_avg = |r: f64| -> f64 {
        let mut acc = 0.0;
        for k in 0..12 {
            acc += eval_polar(r, 2.0 * PI * (k as f64) / 12.0);
        }
        acc / 12.0
    };
    let r1 = 1e-3;
    let r2 = 2e-3;
    let d1 = ring_avg(r1) - v0;
    let d2 = ring_avg(r2) - v0;
    let m_u_sq = (16.0 * d1 - d2) / (12.0 * r1 * r1);
    let c4 = (d2 - 4.0 * d1) / (12.0 * r1.powi(4));

    let r3 = 2e-3;
    let mut c3_re = 0.0;
    let mut c3_im = 0.0;
    for k in 0..12 {
        let phi = 2.0 * PI * (k as f64) / 12.0;
        let v = eval_polar(r3, phi) - v0;
        c3_re += v * (3.0 * phi).cos();
        c3_im -= v * (3.0 * phi).sin();
    }
    let c3_re_coeff = (c3_re / 6.0) / r3.powi(3);
    let c3_im_coeff = (c3_im / 6.0) / r3.powi(3);

    let h = 2e-3;
    let eval_xy = |x: f64, y: f64| sugra_vf(tau_from_poincare_u(Complex64::new(x, y)), m, n, c, uplift_a);
    let v_xx = (-eval_xy(2.0 * h, 0.0) + 16.0 * eval_xy(h, 0.0) - 30.0 * v0
        + 16.0 * eval_xy(-h, 0.0)
        - eval_xy(-2.0 * h, 0.0))
        / (12.0 * h * h);
    let v_yy = (-eval_xy(0.0, 2.0 * h) + 16.0 * eval_xy(0.0, h) - 30.0 * v0
        + 16.0 * eval_xy(0.0, -h)
        - eval_xy(0.0, -2.0 * h))
        / (12.0 * h * h);
    let v_xy = (eval_xy(h, h) - eval_xy(h, -h) - eval_xy(-h, h) + eval_xy(-h, -h)) / (4.0 * h * h);
    let anisotropy_err = ((v_xx - v_yy).abs() + v_xy.abs()) / (v_xx.abs() + v_yy.abs()).max(1.0);

    (v0, m_u_sq, c3_re_coeff, c3_im_coeff, c4, anisotropy_err)
}

pub fn extract_z3_normal_form_at_omega(
    m: u32,
    n: u32,
    c: f64,
    uplift_a: f64,
) -> (f64, f64, f64, f64, f64) {
    let (v0, m_u_sq, c3_re, c3_im, c4, aniso) = extract_z3_normal_form_signed(m, n, c, uplift_a);
    (v0, m_u_sq, c3_re.hypot(c3_im), c4, aniso)
}

/// Computes the 2x2 real Hessian of `V_F(tau(u))` at `u = 0` (`tau = omega`).
pub fn poincare_hessian_at_omega(m: u32, n: u32, c: f64, uplift_a: f64) -> (f64, f64, f64, f64, f64, f64) {
    let (v0, m_u_sq, c3_abs, c4, anisotropy_err) = extract_z3_normal_form_at_omega(m, n, c, uplift_a);
    (v0, 2.0 * m_u_sq, c3_abs, c4, m_u_sq, anisotropy_err)
}

/// Computes the 2x2 real Hessian of `V_F(i + x + i y)` at `tau = i`.
pub fn hessian_at_i(m: u32, n: u32, c: f64, uplift_a: f64) -> (f64, f64, f64, f64) {
    let h = 1e-4;
    let eval = |x: f64, y: f64| sugra_vf(Complex64::new(x, 1.0 + y), m, n, c, uplift_a);
    let v0 = eval(0.0, 0.0);
    let v_xx = (-eval(2.0 * h, 0.0) + 16.0 * eval(h, 0.0) - 30.0 * v0 + 16.0 * eval(-h, 0.0)
        - eval(-2.0 * h, 0.0))
        / (12.0 * h * h);
    let v_yy = (-eval(0.0, 2.0 * h) + 16.0 * eval(0.0, h) - 30.0 * v0 + 16.0 * eval(0.0, -h)
        - eval(0.0, -2.0 * h))
        / (12.0 * h * h);
    let v_xy = (eval(h, h) - eval(h, -h) - eval(-h, h) + eval(-h, -h)) / (4.0 * h * h);
    (v0, v_xx, v_yy, v_xy)
}

fn find_fundamental_domain_minimum(m: u32, n: u32, c: f64, uplift_a: f64) -> (Complex64, f64) {
    let mut best_tau = omega_c64();
    let mut best_v = sugra_vf(best_tau, m, n, c, uplift_a);

    let nx = 60usize;
    let ny = 80usize;
    for ix in 0..=nx {
        let re = -0.5 + (ix as f64) / (nx as f64);
        let y_min = (1.0 - re * re).max(0.0).sqrt();
        for iy in 0..=ny {
            let im = y_min + (2.6 - y_min) * (iy as f64) / (ny as f64);
            let tau = Complex64::new(re, im);
            let v = sugra_vf(tau, m, n, c, uplift_a);
            if v < best_v {
                best_v = v;
                best_tau = tau;
            }
        }
    }
    for k in 0..=240 {
        let theta = PI / 3.0 + (PI / 3.0) * (k as f64) / 240.0;
        let tau = Complex64::from_polar(1.0, theta);
        let v = sugra_vf(tau, m, n, c, uplift_a);
        if v < best_v {
            best_v = v;
            best_tau = tau;
        }
    }
    for ir in 1..=50 {
        let r = 0.001 * (ir as f64);
        for ip in 0..24 {
            let phi = 2.0 * PI * (ip as f64) / 24.0;
            let tau = tau_from_poincare_u(Complex64::from_polar(r, phi));
            if tau.im > 0.5 {
                let v = sugra_vf(tau, m, n, c, uplift_a);
                if v < best_v {
                    best_v = v;
                    best_tau = tau;
                }
            }
        }
    }

    let mut step = 0.02;
    let dirs = [
        (1.0, 0.0),
        (-1.0, 0.0),
        (0.0, 1.0),
        (0.0, -1.0),
        (0.7071067811865475, 0.7071067811865475),
        (-0.7071067811865475, 0.7071067811865475),
        (0.7071067811865475, -0.7071067811865475),
        (-0.7071067811865475, -0.7071067811865475),
    ];
    for _ in 0..55 {
        let mut improved = true;
        while improved {
            improved = false;
            for &(dx, dy) in &dirs {
                let cand = Complex64::new(best_tau.re + step * dx, best_tau.im + step * dy);
                if cand.im > 0.45 {
                    let v = sugra_vf(cand, m, n, c, uplift_a);
                    if v < best_v {
                        best_v = v;
                        best_tau = cand;
                        improved = true;
                    }
                }
            }
        }
        step *= 0.5;
    }

    // Fold back to standard fundamental domain F = { -0.5 <= Re <= 0.5, |tau| >= 1 }
    let mut tau_f = best_tau;
    for _ in 0..16 {
        let shift = tau_f.re.round();
        tau_f.re -= shift;
        if tau_f.norm_sqr() < 1.0 - 1e-12 {
            tau_f = mobius_s(tau_f);
        } else {
            break;
        }
    }
    if tau_f.re > 0.0 && (tau_f.re - 0.5).abs() < 1e-9 {
        tau_f.re = -0.5;
    }
    let v_f = sugra_vf(tau_f, m, n, c, uplift_a);
    (tau_f, v_f)
}

/// Finds the local minimum of `V_F(tau(u))` strictly inside the local basin `|u| <= r_max` around `tau = omega`.
fn find_local_minimum_near_omega(
    m: u32,
    n: u32,
    c: f64,
    uplift_a: f64,
    r_max: f64,
) -> (Complex64, f64) {
    let mut best_u = Complex64::new(0.0, 0.0);
    let mut best_v = sugra_vf(omega_c64(), m, n, c, uplift_a);

    let mut radii = Vec::with_capacity(100);
    for k in 0..=50 {
        let t = (k as f64) / 50.0;
        radii.push(1e-6 * (r_max / 1e-6).powf(t));
    }
    for k in 1..=40 {
        radii.push(r_max * (k as f64) / 40.0);
    }
    for &r in &radii {
        for ip in 0..36 {
            let phi = 2.0 * PI * (ip as f64) / 36.0;
            let u = Complex64::from_polar(r, phi);
            let v = sugra_vf(tau_from_poincare_u(u), m, n, c, uplift_a);
            if v < best_v {
                best_v = v;
                best_u = u;
            }
        }
    }

    let mut step = (best_u.norm() * 0.25).max(1e-5).min(0.01);
    let dirs = [
        (1.0, 0.0),
        (-1.0, 0.0),
        (0.0, 1.0),
        (0.0, -1.0),
        (0.7071067811865475, 0.7071067811865475),
        (-0.7071067811865475, 0.7071067811865475),
        (0.7071067811865475, -0.7071067811865475),
        (-0.7071067811865475, -0.7071067811865475),
    ];
    for _ in 0..65 {
        let mut improved = true;
        while improved {
            improved = false;
            for &(dx, dy) in &dirs {
                let cand = Complex64::new(best_u.re + step * dx, best_u.im + step * dy);
                if cand.norm() <= r_max {
                    let v = sugra_vf(tau_from_poincare_u(cand), m, n, c, uplift_a);
                    if v < best_v {
                        best_v = v;
                        best_u = cand;
                        improved = true;
                    }
                }
            }
        }
        step *= 0.5;
    }
    (best_u, best_v)
}

#[derive(Debug, Clone, Serialize)]
pub struct SuperpotentialBenchmarkRow {
    pub label: String,
    pub m: u32,
    pub n: u32,
    pub c: f64,
    pub uplift_a: f64,
    pub v_at_omega: f64,
    pub m_u_sq_at_omega: f64,
    pub c3_abs_at_omega: f64,
    pub c4_at_omega: f64,
    pub omega_hessian_anisotropy_err: f64,
    pub v_at_i: f64,
    pub i_hessian_vxx: f64,
    pub i_hessian_vyy: f64,
    pub global_min_tau_re: f64,
    pub global_min_tau_im: f64,
    pub global_min_u_dist_omega: f64,
    pub global_min_v: f64,
    pub omega_classification: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct BifurcationSweepPoint {
    pub param_value: f64,
    pub dist_from_crit: f64,
    pub m_u_sq_at_omega: f64,
    pub c3_abs_at_omega: f64,
    pub c4_at_omega: f64,
    pub u_star_abs: f64,
    pub tau_star_re: f64,
    pub tau_star_im: f64,
    pub v_at_u_star: f64,
    pub local_log_sensitivity: Option<f64>,
    pub tuning_bound_m_u_sq_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ModuliStabilizationReport {
    pub vf_modular_s_max_rel_err: f64,
    pub vf_modular_t_max_rel_err: f64,
    pub vf_modular_st_max_rel_err: f64,
    pub benchmarks: Vec<SuperpotentialBenchmarkRow>,
    pub uplift_a_crit_exact: f64,
    pub cubic_cancel_c_at_a2: f64,
    pub cubic_cancel_c3_residual_at_a2: f64,
    pub first_order_jump_c05_at_a1999: BifurcationSweepPoint,
    pub uplift_pitchfork_sweep_c_cancel: Vec<BifurcationSweepPoint>,
    pub uplift_asymptotic_log_sensitivity: f64,
    pub pure_sugra_m_sweep_a0: Vec<BifurcationSweepPoint>,
    pub pure_sugra_neg_c_sweep_m1_n0: Vec<BifurcationSweepPoint>,
    pub pure_sugra_neg_c_asymptotic_log_sensitivity: f64,
}

pub fn run_moduli_stabilization_audit(smoke: bool) -> ModuliStabilizationReport {
    // 1. Verify exact SL(2, Z) invariance of V_F across test points and parameters
    let check_taus = [
        Complex64::new(-0.32, 1.18),
        Complex64::new(0.19, 1.04),
        Complex64::new(-0.44, 0.94),
    ];
    let check_configs = [(0u32, 0u32, 0.0, 0.0), (1, 0, 0.5, 0.0), (1, 1, -0.3, 2.5)];
    let mut vf_s_err = 0.0f64;
    let mut vf_t_err = 0.0f64;
    let mut vf_st_err = 0.0f64;
    for &(m, n, c, a) in &check_configs {
        for &tau in &check_taus {
            let v0 = sugra_vf(tau, m, n, c, a);
            let vs = sugra_vf(mobius_s(tau), m, n, c, a);
            let vt = sugra_vf(mobius_t(tau), m, n, c, a);
            let vst = sugra_vf(mobius_st(tau), m, n, c, a);
            let scale = v0.abs().max(1.0);
            vf_s_err = vf_s_err.max((vs - v0).abs() / scale);
            vf_t_err = vf_t_err.max((vt - v0).abs() / scale);
            vf_st_err = vf_st_err.max((vst - v0).abs() / scale);
        }
    }

    // 2. Canonical benchmark superpotentials
    let benchmark_specs: Vec<(&str, u32, u32, f64, f64)> = vec![
        ("H=1 (A=0 pure SUGRA, Cvetic et al.)", 0, 0, 0.0, 0.0),
        ("H=1 (A=3 Minkowski F-flat lock)", 0, 0, 0.0, 3.0),
        ("H=(j-1728)^{1/2} (m=1, n=0, A=0)", 1, 0, 0.0, 0.0),
        ("H=(j-1728) (m=2, n=0, A=0)", 2, 0, 0.0, 0.0),
        ("H=(j-1728)^{3/2} (m=3, n=0, A=0)", 3, 0, 0.0, 0.0),
        ("H=j^{1/3} (m=0, n=1, A=0)", 0, 1, 0.0, 0.0),
        ("H=j^{2/3} (m=0, n=2, A=0)", 0, 2, 0.0, 0.0),
        ("H=(j-1728)^{1/2}(1+0.5 j/1728) (A=3 lock)", 1, 0, 0.5, 3.0),
    ];
    let mut benchmarks = Vec::new();
    for (label, m, n, c, uplift_a) in benchmark_specs {
        let (v0, m_u_sq, c3_abs, c4, aniso) = extract_z3_normal_form_at_omega(m, n, c, uplift_a);
        let (vi, i_vxx, i_vyy, _) = hessian_at_i(m, n, c, uplift_a);
        let (tau_min, v_min) = find_fundamental_domain_minimum(m, n, c, uplift_a);
        let u_min = u_dist_to_omega_orbit(tau_min);
        let omega_classification = if m_u_sq > 1e-6 {
            "strict_local_minimum".to_string()
        } else if m_u_sq < -1e-6 {
            "isotropic_local_maximum_tachyonic".to_string()
        } else {
            "degenerate_critical_boundary".to_string()
        };
        benchmarks.push(SuperpotentialBenchmarkRow {
            label: label.to_string(),
            m,
            n,
            c,
            uplift_a,
            v_at_omega: v0,
            m_u_sq_at_omega: m_u_sq,
            c3_abs_at_omega: c3_abs,
            c4_at_omega: c4,
            omega_hessian_anisotropy_err: aniso,
            v_at_i: vi,
            i_hessian_vxx: i_vxx,
            i_hessian_vyy: i_vyy,
            global_min_tau_re: tau_min.re,
            global_min_tau_im: tau_min.im,
            global_min_u_dist_omega: u_min,
            global_min_v: v_min,
            omega_classification,
        });
    }

    // 3. Solve exactly for the cubic-canceling coupling c_0 at A_crit = 2 for H = 1 + c * j / 1728
    //    (m = 0, n = 0), where c3(2, c_0) = 0 and c4 > 0 with zero (1-x)^{1/2} negative O(x^2) term:
    //    - At generic c = 0.5 (m = 1, n = 0), c3 != 0 triggers a discontinuous first-order jump
    //      to |u_*| ~ 0.0982 even at A = 1.999.
    //    - At cubic-canceled (m = 0, n = 0, c = c_0), crossing A = 2 yields a continuous
    //      supercritical pitchfork |u_*(A)| = sqrt(-m_u^2 / (2 c_4)) ~ (2 - A)^{1/2} with exact
    //      logarithmic sensitivity d log|u_*| / d log|A - 2| -> 0.5!
    let (_, _, c3_at_0, _, _, _) = extract_z3_normal_form_signed(0, 0, 0.0, 2.0);
    let (_, _, c3_at_1, _, _, _) = extract_z3_normal_form_signed(0, 0, 1.0, 2.0);
    let cubic_cancel_c_at_a2 = -c3_at_0 / (c3_at_1 - c3_at_0);
    let (_, _, c3_res_re, c3_res_im, _, _) =
        extract_z3_normal_form_signed(0, 0, cubic_cancel_c_at_a2, 2.0);
    let cubic_cancel_c3_residual_at_a2 = c3_res_re.hypot(c3_res_im);

    // First-order jump control at m = 1, n = 0, c = 0.5, A = 1.999
    let first_order_jump_c05_at_a1999 = {
        let a_val = 1.999;
        let (_, m_u_sq, c3_abs, c4, _) = extract_z3_normal_form_at_omega(1, 0, 0.5, a_val);
        let (u_star, v_star) = find_local_minimum_near_omega(1, 0, 0.5, a_val, 0.18);
        let tau_star = tau_from_poincare_u(u_star);
        let r_star = u_star.norm();
        BifurcationSweepPoint {
            param_value: a_val,
            dist_from_crit: 2.0 - a_val,
            m_u_sq_at_omega: m_u_sq,
            c3_abs_at_omega: c3_abs,
            c4_at_omega: c4,
            u_star_abs: r_star,
            tau_star_re: tau_star.re,
            tau_star_im: tau_star.im,
            v_at_u_star: v_star,
            local_log_sensitivity: None,
            tuning_bound_m_u_sq_ratio: m_u_sq.abs() / (2.0 * c4 * r_star * r_star),
        }
    };

    // Supercritical pitchfork sweep at cubic-canceled (m = 0, n = 0, c = c_0) crossing A_crit = 2:
    // At c = c_0, the O(u^2) term of D_tau W cancels identically, reducing V_F near u = 0 to
    //   V_F(u) = phi(omega)^{-3} [ -(1 + delta) - 3 delta |u|^2 + 3 |u|^4 + O(|u|^6) ]
    // with exact pitchfork branch |u_*(delta)| = sqrt(delta / 2) and log sensitivity 1/2!
    let deltas: &[f64] = if smoke {
        &[1e-6, 1e-5, 1e-4, 3e-4]
    } else {
        &[1e-6, 3e-6, 1e-5, 3e-5, 1e-4, 2e-4, 3e-4]
    };
    let mut uplift_pitchfork_sweep_c_cancel: Vec<BifurcationSweepPoint> = Vec::new();
    for &delta in deltas {
        let a_val = 2.0 - delta;
        // Re-solve exact c_0(A) at each A so c_3(A, c_0(A)) = 0 identically along the pitchfork curve
        let (_, _, c3_0, _, _, _) = extract_z3_normal_form_signed(0, 0, 0.0, a_val);
        let (_, _, c3_1, _, _, _) = extract_z3_normal_form_signed(0, 0, 1.0, a_val);
        let c_opt = -c3_0 / (c3_1 - c3_0);
        let (_, m_u_sq, c3_abs, c4, _) = extract_z3_normal_form_at_omega(0, 0, c_opt, a_val);
        let r_pred = if c4 > 0.0 && m_u_sq < 0.0 {
            (-m_u_sq / (2.0 * c4)).sqrt()
        } else {
            0.01
        };
        let r_cap = (1.8 * r_pred).min(0.03);
        let (u_star, v_star) = find_local_minimum_near_omega(0, 0, c_opt, a_val, r_cap);
        let tau_star = tau_from_poincare_u(u_star);
        let r_star = u_star.norm();
        assert!(
            r_star < 0.95 * r_cap,
            "pitchfork minimum hit cap r_cap={r_cap} at delta={delta} (r_star={r_star}, c4={c4}, m_u_sq={m_u_sq})"
        );
        let tuning_ratio = if c4 > 0.0 && r_star > 0.0 {
            m_u_sq.abs() / (2.0 * c4 * r_star * r_star)
        } else {
            0.0
        };
        uplift_pitchfork_sweep_c_cancel.push(BifurcationSweepPoint {
            param_value: a_val,
            dist_from_crit: delta,
            m_u_sq_at_omega: m_u_sq,
            c3_abs_at_omega: c3_abs,
            c4_at_omega: c4,
            u_star_abs: r_star,
            tau_star_re: tau_star.re,
            tau_star_im: tau_star.im,
            v_at_u_star: v_star,
            local_log_sensitivity: None,
            tuning_bound_m_u_sq_ratio: tuning_ratio,
        });
    }
    for i in 1..uplift_pitchfork_sweep_c_cancel.len() {
        let prev = &uplift_pitchfork_sweep_c_cancel[i - 1];
        let curr = &uplift_pitchfork_sweep_c_cancel[i];
        if prev.u_star_abs > 1e-10 && curr.u_star_abs > 1e-10 {
            let sens = (curr.u_star_abs / prev.u_star_abs).ln()
                / (curr.dist_from_crit / prev.dist_from_crit).ln();
            uplift_pitchfork_sweep_c_cancel[i].local_log_sensitivity = Some(sens);
        }
    }
    let uplift_asymptotic_log_sensitivity = uplift_pitchfork_sweep_c_cancel[1]
        .local_log_sensitivity
        .unwrap_or(0.0);

    // 4. Pure single-modulus (A = 0) discrete exponent sweep H = (j - 1728)^{m/2} for m = 1, 2, 3, 4, 6, 8
    let m_values: &[u32] = if smoke { &[1, 2, 4] } else { &[1, 2, 3, 4, 6, 8] };
    let mut pure_sugra_m_sweep_a0 = Vec::new();
    for &m_val in m_values {
        let (_, m_u_sq, c3_abs, c4, _) = extract_z3_normal_form_at_omega(m_val, 0, 0.0, 0.0);
        let (u_star, v_star) = find_local_minimum_near_omega(m_val, 0, 0.0, 0.0, 0.12);
        let tau_star = tau_from_poincare_u(u_star);
        let r_star = u_star.norm();
        let tuning_ratio = if c4 > 0.0 && r_star > 0.0 {
            m_u_sq.abs() / (2.0 * c4 * r_star * r_star)
        } else {
            0.0
        };
        pure_sugra_m_sweep_a0.push(BifurcationSweepPoint {
            param_value: m_val as f64,
            dist_from_crit: m_val as f64,
            m_u_sq_at_omega: m_u_sq,
            c3_abs_at_omega: c3_abs,
            c4_at_omega: c4,
            u_star_abs: r_star,
            tau_star_re: tau_star.re,
            tau_star_im: tau_star.im,
            v_at_u_star: v_star,
            local_log_sensitivity: None,
            tuning_bound_m_u_sq_ratio: tuning_ratio,
        });
    }
    for i in 1..pure_sugra_m_sweep_a0.len() {
        let prev = &pure_sugra_m_sweep_a0[i - 1];
        let curr = &pure_sugra_m_sweep_a0[i];
        let sens = (curr.u_star_abs / prev.u_star_abs).ln()
            / (curr.param_value / prev.param_value).ln();
        pure_sugra_m_sweep_a0[i].local_log_sensitivity = Some(sens);
    }

    // 5. Pure single-modulus (A = 0) continuous coupling sweep H = (j - 1728)^{1/2} (1 + c j / 1728)
    //    for negative c (same sign as -m/2 = -0.5, so effective parameter is lambda = 0.5 - c = 0.5 + |c|):
    //    tracks the local minimum near omega shrinking as |u_*| ~ 1 / (0.5 - c)!
    let neg_c_values: &[f64] = if smoke {
        &[0.0, -1.5, -4.5, -9.5]
    } else {
        &[0.0, -0.5, -1.5, -4.5, -9.5, -19.5, -49.5, -99.5]
    };
    let mut pure_sugra_neg_c_sweep_m1_n0 = Vec::new();
    for &c_val in neg_c_values {
        let eff_lambda = 0.5 - c_val;
        let (_, m_u_sq, c3_abs, c4, _) = extract_z3_normal_form_at_omega(1, 0, c_val, 0.0);
        let (u_star, v_star) = find_local_minimum_near_omega(1, 0, c_val, 0.0, 0.08);
        let tau_star = tau_from_poincare_u(u_star);
        let r_star = u_star.norm();
        let tuning_ratio = if c4 > 0.0 && r_star > 0.0 {
            m_u_sq.abs() / (2.0 * c4 * r_star * r_star)
        } else {
            0.0
        };
        pure_sugra_neg_c_sweep_m1_n0.push(BifurcationSweepPoint {
            param_value: c_val,
            dist_from_crit: eff_lambda,
            m_u_sq_at_omega: m_u_sq,
            c3_abs_at_omega: c3_abs,
            c4_at_omega: c4,
            u_star_abs: r_star,
            tau_star_re: tau_star.re,
            tau_star_im: tau_star.im,
            v_at_u_star: v_star,
            local_log_sensitivity: None,
            tuning_bound_m_u_sq_ratio: tuning_ratio,
        });
    }
    for i in 1..pure_sugra_neg_c_sweep_m1_n0.len() {
        let prev = &pure_sugra_neg_c_sweep_m1_n0[i - 1];
        let curr = &pure_sugra_neg_c_sweep_m1_n0[i];
        let sens = (curr.u_star_abs / prev.u_star_abs).ln()
            / (curr.dist_from_crit / prev.dist_from_crit).ln();
        pure_sugra_neg_c_sweep_m1_n0[i].local_log_sensitivity = Some(sens);
    }
    let pure_sugra_neg_c_asymptotic_log_sensitivity = pure_sugra_neg_c_sweep_m1_n0
        .last()
        .and_then(|p| p.local_log_sensitivity)
        .unwrap_or(0.0);

    ModuliStabilizationReport {
        vf_modular_s_max_rel_err: vf_s_err,
        vf_modular_t_max_rel_err: vf_t_err,
        vf_modular_st_max_rel_err: vf_st_err,
        benchmarks,
        uplift_a_crit_exact: 2.0,
        cubic_cancel_c_at_a2,
        cubic_cancel_c3_residual_at_a2,
        first_order_jump_c05_at_a1999,
        uplift_pitchfork_sweep_c_cancel,
        uplift_asymptotic_log_sensitivity,
        pure_sugra_m_sweep_a0,
        pure_sugra_neg_c_sweep_m1_n0,
        pure_sugra_neg_c_asymptotic_log_sensitivity,
    }
}
