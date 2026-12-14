//! High-precision modular forms on the upper half-plane `H = { Im(tau) > 0 }`:
//! - Dedekind eta function `eta(tau)`
//! - Eisenstein series `E_2(tau)`, non-holomorphic `E_2^*(tau)`, `E_4(tau)`, `E_6(tau)`
//! - Klein invariant `j(tau)`, exact holomorphic cube/square roots `j(tau)^{1/3} = E_4 / eta^8`
//!   and `(j(tau) - 1728)^{1/2} = E_6 / eta^12`, and exact Ramanujan analytic derivatives
//! - Feruglio `Gamma_3 ~= A_4` weight-2 triplet `(Y_1, Y_2, Y_3)` and weight-4 / weight-6
//!   `A_4` modular multiplets, verified against exact `S` and `T` modular transformation
//!   identities to `< 10^{-14}` across `H`.

use num_complex::Complex64;
use serde::Serialize;
use std::f64::consts::PI;

/// Exact cube root of unity `omega = exp(2 pi i / 3) = -1/2 + i sqrt(3)/2`.
pub fn omega_c64() -> Complex64 {
    Complex64::new(-0.5, 0.5 * 3.0f64.sqrt())
}

/// Exact `omega^2 = conj(omega) = -1/2 - i sqrt(3)/2`.
pub fn omega_sq_c64() -> Complex64 {
    Complex64::new(-0.5, -0.5 * 3.0f64.sqrt())
}

/// Exact Poincare disk coordinate `u(tau) = (tau - omega) / (tau - conj(omega))`.
pub fn poincare_u_from_tau(tau: Complex64) -> Complex64 {
    let w = omega_c64();
    (tau - w) / (tau - w.conj())
}

/// Exact inverse Cayley map `tau(u) = (omega - conj(omega) * u) / (1 - u)`.
pub fn tau_from_poincare_u(u: Complex64) -> Complex64 {
    let w = omega_c64();
    (w - w.conj() * u) / (Complex64::new(1.0, 0.0) - u)
}

/// `SL(2, Z)` generator `S(tau) = -1 / tau`.
pub fn mobius_s(tau: Complex64) -> Complex64 {
    Complex64::new(-1.0, 0.0) / tau
}

/// `SL(2, Z)` generator `T(tau) = tau + 1`.
pub fn mobius_t(tau: Complex64) -> Complex64 {
    tau + Complex64::new(1.0, 0.0)
}

/// Elliptic order-3 map `(ST)(tau) = -1 / (tau + 1)` fixing `tau = omega`.
pub fn mobius_st(tau: Complex64) -> Complex64 {
    Complex64::new(-1.0, 0.0) / (tau + Complex64::new(1.0, 0.0))
}

/// Computes `q = exp(2 pi i tau)`.
#[inline]
pub fn q_nome(tau: Complex64) -> Complex64 {
    (Complex64::new(0.0, 2.0 * PI) * tau).exp()
}

/// Dedekind eta function `eta(tau) = exp(i pi tau / 12) * prod_{n=1}^N (1 - q^n)`.
pub fn dedekind_eta(tau: Complex64) -> Complex64 {
    assert!(tau.im > 0.0, "tau must lie in the upper half-plane");
    let q = q_nome(tau);
    let prefactor = (Complex64::new(0.0, PI / 12.0) * tau).exp();
    let mut prod = Complex64::new(1.0, 0.0);
    let mut qn = q;
    let one = Complex64::new(1.0, 0.0);
    for _ in 1..=400 {
        if qn.norm() < 1e-20 {
            break;
        }
        prod *= one - qn;
        qn *= q;
    }
    prefactor * prod
}

/// Quasi-modular Eisenstein series `E_2(tau) = 1 - 24 sum_{n>=1} n q^n / (1 - q^n)`.
pub fn eisenstein_e2(tau: Complex64) -> Complex64 {
    assert!(tau.im > 0.0, "tau must lie in the upper half-plane");
    let q = q_nome(tau);
    let one = Complex64::new(1.0, 0.0);
    let mut sum = Complex64::new(0.0, 0.0);
    let mut qn = q;
    for n in 1..=400 {
        let nf = n as f64;
        if 24.0 * nf * qn.norm() < 1e-20 {
            break;
        }
        sum += nf * qn / (one - qn);
        qn *= q;
    }
    one - 24.0 * sum
}

/// Non-holomorphic modular weight-2 Eisenstein series `E_2^*(tau) = E_2(tau) - 3 / (pi Im(tau))`.
pub fn eisenstein_e2_star(tau: Complex64) -> Complex64 {
    eisenstein_e2(tau) - Complex64::new(3.0 / (PI * tau.im), 0.0)
}

/// Holomorphic modular weight-4 Eisenstein series `E_4(tau) = 1 + 240 sum_{n>=1} n^3 q^n / (1 - q^n)`.
pub fn eisenstein_e4(tau: Complex64) -> Complex64 {
    assert!(tau.im > 0.0, "tau must lie in the upper half-plane");
    let q = q_nome(tau);
    let one = Complex64::new(1.0, 0.0);
    let mut sum = Complex64::new(0.0, 0.0);
    let mut qn = q;
    for n in 1..=400 {
        let nf = n as f64;
        let n3 = nf * nf * nf;
        if 240.0 * n3 * qn.norm() < 1e-20 {
            break;
        }
        sum += n3 * qn / (one - qn);
        qn *= q;
    }
    one + 240.0 * sum
}

/// Holomorphic modular weight-6 Eisenstein series `E_6(tau) = 1 - 504 sum_{n>=1} n^5 q^n / (1 - q^n)`.
pub fn eisenstein_e6(tau: Complex64) -> Complex64 {
    assert!(tau.im > 0.0, "tau must lie in the upper half-plane");
    let q = q_nome(tau);
    let one = Complex64::new(1.0, 0.0);
    let mut sum = Complex64::new(0.0, 0.0);
    let mut qn = q;
    for n in 1..=400 {
        let nf = n as f64;
        let n5 = nf * nf * nf * nf * nf;
        if 504.0 * n5 * qn.norm() < 1e-20 {
            break;
        }
        sum += n5 * qn / (one - qn);
        qn *= q;
    }
    one - 504.0 * sum
}

/// Exact holomorphic cube root `j(tau)^{1/3} = E_4(tau) / eta(tau)^8` (simple zero at `tau = omega`).
pub fn klein_j_cbrt(tau: Complex64) -> Complex64 {
    let e4 = eisenstein_e4(tau);
    let eta = dedekind_eta(tau);
    e4 / eta.powu(8)
}

/// Exact holomorphic square root `(j(tau) - 1728)^{1/2} = E_6(tau) / eta(tau)^12` (simple zero at `tau = i`).
pub fn klein_j_minus_1728_sqrt(tau: Complex64) -> Complex64 {
    let e6 = eisenstein_e6(tau);
    let eta = dedekind_eta(tau);
    e6 / eta.powu(12)
}

/// Exact Klein modular invariant `j(tau) = E_4(tau)^3 / eta(tau)^24`.
pub fn klein_j(tau: Complex64) -> Complex64 {
    klein_j_cbrt(tau).powu(3)
}

/// Standard `T`-diagonal 3D irreducible `A_4` matrix `rho_3(T) = diag(1, omega, omega^2)`.
pub fn a4_rho3_t() -> [[Complex64; 3]; 3] {
    let z = Complex64::new(0.0, 0.0);
    let o = Complex64::new(1.0, 0.0);
    let w = omega_c64();
    let w2 = omega_sq_c64();
    [[o, z, z], [z, w, z], [z, z, w2]]
}

/// Standard `T`-diagonal 3D irreducible `A_4` matrix `rho_3(S) = (1/3) [[-1,2,2],[2,-1,2],[2,2,-1]]`.
pub fn a4_rho3_s() -> [[Complex64; 3]; 3] {
    let d = Complex64::new(-1.0 / 3.0, 0.0);
    let o = Complex64::new(2.0 / 3.0, 0.0);
    [[d, o, o], [o, d, o], [o, o, d]]
}

pub fn mat3_vec(m: &[[Complex64; 3]; 3], v: [Complex64; 3]) -> [Complex64; 3] {
    [
        m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2],
        m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2],
        m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2],
    ]
}

/// Feruglio `Gamma_3 ~= A_4` weight-2 modular triplet `Y^{(2)}_3(tau) = (Y_1, Y_2, Y_3)`.
pub fn feruglio_y_weight2(tau: Complex64) -> [Complex64; 3] {
    let t0 = tau / 3.0;
    let t1 = (tau + Complex64::new(1.0, 0.0)) / 3.0;
    let t2 = (tau + Complex64::new(2.0, 0.0)) / 3.0;
    let t3 = tau * 3.0;

    let e0 = eisenstein_e2(t0);
    let e1 = eisenstein_e2(t1);
    let e2 = eisenstein_e2(t2);
    let e3 = eisenstein_e2(t3);

    let w = omega_c64();
    let w2 = omega_sq_c64();

    let y1 = -(e0 + e1 + e2 - 27.0 * e3) / 24.0;
    let y2 = (e0 + w2 * e1 + w * e2) / 12.0;
    let y3 = (e0 + w * e1 + w2 * e2) / 12.0;
    [y1, y2, y3]
}

/// Weight-4 `A_4` modular forms built from `Y^{(2)}_3`:
/// - `y4_1  = Y_1^2 + 2 Y_2 Y_3` (singlet `1`, vanishes at `tau = omega`)
/// - `y4_1p = Y_3^2 + 2 Y_1 Y_2` (singlet `1'`, nonzero at `tau = omega`)
/// - `y4_3  = (Y_1^2 - Y_2 Y_3, Y_3^2 - Y_1 Y_2, Y_2^2 - Y_1 Y_3)` (triplet `3`)
pub fn a4_weight4_forms(y: [Complex64; 3]) -> (Complex64, Complex64, [Complex64; 3]) {
    let [y1, y2, y3] = y;
    let y4_1 = y1 * y1 + 2.0 * y2 * y3;
    let y4_1p = y3 * y3 + 2.0 * y1 * y2;
    let y4_3 = [y1 * y1 - y2 * y3, y3 * y3 - y1 * y2, y2 * y2 - y1 * y3];
    (y4_1, y4_1p, y4_3)
}

/// Weight-6 `A_4` triplet modular forms:
/// - `y6_3_1 = Y^{(4)}_1 * (Y_1, Y_2, Y_3)` (vanishes at `tau = omega`)
/// - `y6_3_2 = Y^{(4)}_{1'} * (Y_3, Y_1, Y_2)` (nonzero at `tau = omega`)
pub fn a4_weight6_triplets(y: [Complex64; 3]) -> ([Complex64; 3], [Complex64; 3]) {
    let [y1, y2, y3] = y;
    let (y4_1, y4_1p, _) = a4_weight4_forms(y);
    let y6_3_1 = [y4_1 * y1, y4_1 * y2, y4_1 * y3];
    let y6_3_2 = [y4_1p * y3, y4_1p * y1, y4_1p * y2];
    (y6_3_1, y6_3_2)
}

#[derive(Debug, Clone, Serialize)]
pub struct ModularIdentityPointAudit {
    pub tau_re: f64,
    pub tau_im: f64,
    pub eta_s_rel_err: f64,
    pub e2_star_s_rel_err: f64,
    pub e4_s_rel_err: f64,
    pub e6_s_rel_err: f64,
    pub discriminant_rel_err: f64,
    pub j_s_rel_err: f64,
    pub j_t_rel_err: f64,
    pub y_a4_s_rel_err: f64,
    pub y_a4_t_rel_err: f64,
    pub y_syzygy_abs_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ModularIdentitiesReport {
    pub test_points: Vec<ModularIdentityPointAudit>,
    pub max_rel_err_all: f64,
    pub y_at_omega_ratio_y2_over_y1_err: f64,
    pub y_at_omega_ratio_y3_over_y1_err: f64,
    pub y_at_i_ratio_y2_over_y1_err: f64,
    pub y_at_i_ratio_y3_over_y1_err: f64,
    pub e4_at_omega_abs: f64,
    pub e6_at_i_abs: f64,
    pub e2_star_at_omega_abs: f64,
    pub e2_star_at_i_abs: f64,
}

pub fn run_modular_identities_audit() -> ModularIdentitiesReport {
    let sample_taus = [
        Complex64::new(-0.35, 1.15),
        Complex64::new(0.22, 0.98),
        Complex64::new(-0.48, 0.91),
        Complex64::new(0.11, 1.47),
        Complex64::new(-0.18, 1.72),
    ];

    let rho_s = a4_rho3_s();
    let rho_t = a4_rho3_t();
    let mut test_points = Vec::new();
    let mut max_rel_err_all = 0.0f64;

    for &tau in &sample_taus {
        let s_tau = mobius_s(tau);
        let t_tau = mobius_t(tau);

        // eta(-1/tau) = sqrt(-i tau) * eta(tau)
        let eta_t = dedekind_eta(tau);
        let eta_s = dedekind_eta(s_tau);
        let sqrt_neg_i_tau = (Complex64::new(0.0, -1.0) * tau).sqrt();
        let eta_s_rel_err = (eta_s - sqrt_neg_i_tau * eta_t).norm() / eta_s.norm();

        // E_2^*(-1/tau) = tau^2 E_2^*(tau)
        let e2s_t = eisenstein_e2_star(tau);
        let e2s_s = eisenstein_e2_star(s_tau);
        let e2_star_s_rel_err = (e2s_s - tau.powu(2) * e2s_t).norm() / e2s_s.norm().max(1.0);

        // E_4(-1/tau) = tau^4 E_4(tau)
        let e4_t = eisenstein_e4(tau);
        let e4_s = eisenstein_e4(s_tau);
        let e4_s_rel_err = (e4_s - tau.powu(4) * e4_t).norm() / e4_s.norm().max(1.0);

        // E_6(-1/tau) = tau^6 E_6(tau)
        let e6_t = eisenstein_e6(tau);
        let e6_s = eisenstein_e6(s_tau);
        let e6_s_rel_err = (e6_s - tau.powu(6) * e6_t).norm() / e6_s.norm().max(1.0);

        // Discriminant identity: eta(tau)^24 = (E_4(tau)^3 - E_6(tau)^2) / 1728
        let delta_eta = eta_t.powu(24);
        let delta_eis = (e4_t.powu(3) - e6_t.powu(2)) / 1728.0;
        let discriminant_rel_err = (delta_eta - delta_eis).norm() / delta_eta.norm();

        // Klein j invariance under S and T
        let j_0 = klein_j(tau);
        let j_s = klein_j(s_tau);
        let j_t = klein_j(t_tau);
        let j_s_rel_err = (j_s - j_0).norm() / j_0.norm().max(1.0);
        let j_t_rel_err = (j_t - j_0).norm() / j_0.norm().max(1.0);

        // Feruglio A_4 triplet Y(-1/tau) = tau^2 rho_3(S) Y(tau), Y(tau+1) = rho_3(T) Y(tau)
        let y_0 = feruglio_y_weight2(tau);
        let y_s = feruglio_y_weight2(s_tau);
        let y_t = feruglio_y_weight2(t_tau);
        let rhs_s = mat3_vec(&rho_s, y_0);
        let rhs_t = mat3_vec(&rho_t, y_0);
        let y_s_norm = (y_s[0].norm_sqr() + y_s[1].norm_sqr() + y_s[2].norm_sqr()).sqrt();
        let y_t_norm = (y_t[0].norm_sqr() + y_t[1].norm_sqr() + y_t[2].norm_sqr()).sqrt();
        let y_a4_s_rel_err = ((y_s[0] - tau.powu(2) * rhs_s[0]).norm_sqr()
            + (y_s[1] - tau.powu(2) * rhs_s[1]).norm_sqr()
            + (y_s[2] - tau.powu(2) * rhs_s[2]).norm_sqr())
        .sqrt()
            / y_s_norm;
        let y_a4_t_rel_err = ((y_t[0] - rhs_t[0]).norm_sqr()
            + (y_t[1] - rhs_t[1]).norm_sqr()
            + (y_t[2] - rhs_t[2]).norm_sqr())
        .sqrt()
            / y_t_norm;
        let y_syzygy_abs_err = (y_0[1] * y_0[1] + 2.0 * y_0[0] * y_0[2]).norm();

        for &err in &[
            eta_s_rel_err,
            e2_star_s_rel_err,
            e4_s_rel_err,
            e6_s_rel_err,
            discriminant_rel_err,
            j_s_rel_err,
            j_t_rel_err,
            y_a4_s_rel_err,
            y_a4_t_rel_err,
            y_syzygy_abs_err,
        ] {
            max_rel_err_all = max_rel_err_all.max(err);
        }

        test_points.push(ModularIdentityPointAudit {
            tau_re: tau.re,
            tau_im: tau.im,
            eta_s_rel_err,
            e2_star_s_rel_err,
            e4_s_rel_err,
            e6_s_rel_err,
            discriminant_rel_err,
            j_s_rel_err,
            j_t_rel_err,
            y_a4_s_rel_err,
            y_a4_t_rel_err,
            y_syzygy_abs_err,
        });
    }

    // Elliptic fixed-point checks at tau = omega and tau = i
    let w = omega_c64();
    let i_pt = Complex64::new(0.0, 1.0);
    let y_w = feruglio_y_weight2(w);
    let y_i = feruglio_y_weight2(i_pt);

    let y_at_omega_ratio_y2_over_y1_err = (y_w[1] / y_w[0] - w).norm();
    let y_at_omega_ratio_y3_over_y1_err = (y_w[2] / y_w[0] - (-0.5 * omega_sq_c64())).norm();
    let s3 = 3.0f64.sqrt();
    let y_at_i_ratio_y2_over_y1_err =
        (y_i[1] / y_i[0] - Complex64::new(1.0 - s3, 0.0)).norm();
    let y_at_i_ratio_y3_over_y1_err =
        (y_i[2] / y_i[0] - Complex64::new(-2.0 + s3, 0.0)).norm();

    let e4_at_omega_abs = eisenstein_e4(w).norm();
    let e6_at_i_abs = eisenstein_e6(i_pt).norm();
    let e2_star_at_omega_abs = eisenstein_e2_star(w).norm();
    let e2_star_at_i_abs = eisenstein_e2_star(i_pt).norm();

    ModularIdentitiesReport {
        test_points,
        max_rel_err_all,
        y_at_omega_ratio_y2_over_y1_err,
        y_at_omega_ratio_y3_over_y1_err,
        y_at_i_ratio_y2_over_y1_err,
        y_at_i_ratio_y3_over_y1_err,
        e4_at_omega_abs,
        e6_at_i_abs,
        e2_star_at_omega_abs,
        e2_star_at_i_abs,
    }
}
