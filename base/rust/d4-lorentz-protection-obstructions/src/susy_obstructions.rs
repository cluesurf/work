//! Four-regime supersymmetric Lorentz-protection and lattice-obstruction audit on 4D `D_4`:
//! - Regime 2A: Exact continuum `N = 1` SUSY + dimension-6 anisotropic dispersion + soft scalar
//!   breaking `M_soft` (verifying exact Euler-divergence fermion vanishing `dc_psi = 0` and the
//!   Groot Nibbelink-Pospelov scalar law `dc_phi ~ [y^2 (kappa_0 - kappa_s)/(8 pi^2)] (M_soft a)^2 ln(1/(M_soft a))`).
//! - Regime 2B: Periodic-`K` Wess-Zumino on anisotropic `D_4` (Leibniz-rule obstruction).
//! - Regime 2C: Naive fermion-Wilson vs Golterman-Petcher superpotential-Wilson on `D_4`.
//! - Regime 2D: Exact local `Q^2 = 0` Nicolai-map lattice SUSY on anisotropic `D_4` (zero Leibniz
//!   violation, still splits `c_phi != c_psi` once `W(F_4)` is broken to `O_h x Z_t`).

use std::f64::consts::PI;

use base::d4::d4_pos_roots_12;
use serde::Serialize;

use crate::cellular_qed::{ALPHA_EM_LOW, CRAB_SPEED_BOUND, clean_zero};

/// Planck mass in GeV (`M_Pl = 1.22e19 GeV`).
pub const M_PLANCK_GEV: f64 = 1.22e19;

/// Evaluates Regime 2A exact 2D polar quadrature (`q_0 = r cos th`, `|q| = r sin th`) for
/// `f(q) = 1 + kappa_0 q_0^2 + kappa_s |q|^2` and soft scalar mass `m_soft = M_soft a`.
pub fn regime_2a_soft_susy(
    y2: f64,
    kappa_0: f64,
    kappa_s: f64,
    m_soft: f64,
    n_u: usize,
    n_th: usize,
) -> (f64, f64, f64) {
    let m2 = m_soft * m_soft;
    let m_scale = m_soft.max(1e-4);
    let u_max = (1.0e4 / m_scale).asinh();
    let du = u_max / (n_u as f64);
    let dth = PI / (n_th as f64);
    let pref = 1.0 / (4.0 * PI * PI * PI);

    let mut sig_diff_int = 0.0;
    let mut zphi_diff_int = 0.0;

    for iu in 0..n_u {
        let u = (iu as f64 + 0.5) * du;
        let r = m_scale * u.sinh();
        let dr = m_scale * u.cosh() * du;
        let r2 = r * r;
        let r3_dr = r2 * r * dr;

        for ith in 0..n_th {
            let th = (ith as f64 + 0.5) * dth;
            let cth = th.cos();
            let sth = th.sin();
            let w_vol = pref * r3_dr * sth * sth * dth;

            let q0_2 = r2 * cth * cth;
            let qs_2 = r2 * sth * sth;
            let q1_2 = qs_2 / 3.0;

            let f = 1.0 + kappa_0 * q0_2 + kappa_s * qs_2;
            let g = r2 * f;
            let gm = g + m2;

            let q0_d0g = 2.0 * q0_2 * (f + kappa_0 * r2);
            let q1_d1g = 2.0 * q1_2 * (f + kappa_s * r2);
            sig_diff_int += w_vol * (q1_d1g - q0_d0g) / (g * gm * gm);

            let df_dg_0 = 4.0 * kappa_0 * q0_2 * (f + kappa_0 * r2);
            let df_dg_1 = 4.0 * kappa_s * q1_2 * (f + kappa_s * r2);
            let denom_phi = f * f * g * g * gm * gm;
            zphi_diff_int += w_vol * (2.0 * g + m2) * (df_dg_1 - df_dg_0) / denom_phi;
        }
    }

    let dc_psi = clean_zero(2.0 * y2 * sig_diff_int);
    // Unified Euclidean convention G_phi^{-1}(p) = p^2 + Pi_phi(p) matching regime_2a_exact_susy_control
    // and Regimes 2B-2C: dc_phi = +(1/2)(Z_{phi,1} - Z_{phi,0}) = +(1/2) y^2 M_soft^2 * zphi_diff_int (< 0 for kappa_0 > kappa_s).
    let dc_phi = clean_zero(0.5 * y2 * m2 * zphi_diff_int);
    (dc_phi, dc_psi, clean_zero(dc_phi - dc_psi))
}

/// Direct 3D cylindrical quadrature control at `M_soft = 0`, massive supersymmetric `m > 0`.
pub fn regime_2a_exact_susy_control(
    y2: f64,
    kappa_0: f64,
    kappa_s: f64,
    m: f64,
    n_q0: usize,
    n_q1: usize,
    n_rho: usize,
) -> (f64, f64, f64) {
    let h = 1e-3;
    let eval_at_p = |p0: f64, p1: f64| -> (f64, f64, f64) {
        let u_max = 6.5_f64;
        let du0 = 2.0 * u_max / (n_q0 as f64);
        let du1 = 2.0 * u_max / (n_q1 as f64);
        let dur = u_max / (n_rho as f64);
        let scale = 0.25;
        let pref = 2.0 * PI / (2.0 * PI).powi(4);

        let mut pi_b = 0.0;
        let mut sig_0 = 0.0;
        let mut sig_1 = 0.0;
        for i0 in 0..n_q0 {
            let u0 = -u_max + (i0 as f64 + 0.5) * du0;
            let q0 = scale * u0.sinh();
            let dq0 = scale * u0.cosh() * du0;
            for i1 in 0..n_q1 {
                let u1 = -u_max + (i1 as f64 + 0.5) * du1;
                let q1 = scale * u1.sinh();
                let dq1 = scale * u1.cosh() * du1;
                for ir in 0..n_rho {
                    let ur = (ir as f64 + 0.5) * dur;
                    let rho = scale * ur.sinh();
                    let drho = scale * ur.cosh() * dur;
                    let w = pref * rho * dq0 * dq1 * drho;

                    let q_s2 = q1 * q1 + rho * rho;
                    let q_2 = q0 * q0 + q_s2;
                    let f1 = 1.0 + kappa_0 * q0 * q0 + kappa_s * q_s2;
                    let d1 = q_2 * f1 * f1 + m * m;

                    let qp0 = q0 + p0;
                    let qp1 = q1 + p1;
                    let qp_s2 = qp1 * qp1 + rho * rho;
                    let qp_2 = qp0 * qp0 + qp_s2;
                    let f2 = 1.0 + kappa_0 * qp0 * qp0 + kappa_s * qp_s2;
                    let d2 = qp_2 * f2 * f2 + m * m;

                    let q_dot_qp = q0 * qp0 + q1 * qp1 + rho * rho;
                    let num_b = 2.0 * (q_2 - q_dot_qp) * f1 * f2;
                    pi_b += w * y2 * num_b / (d1 * d2);

                    let pq0 = p0 - q0;
                    let pq1 = p1 - q1;
                    let pq_s2 = pq1 * pq1 + rho * rho;
                    let pq_2 = pq0 * pq0 + pq_s2;
                    let f3 = 1.0 + kappa_0 * pq0 * pq0 + kappa_s * pq_s2;
                    let d3 = pq_2 * f3 * f3 + m * m;
                    let fac = w * 2.0 * y2 * f1 * f3 / (d1 * d3);
                    sig_0 += fac * pq0;
                    sig_1 += fac * pq1;
                }
            }
        }
        (pi_b, sig_0, sig_1)
    };

    let (pb0, _, _) = eval_at_p(0.0, 0.0);
    let (pbt, st, _) = eval_at_p(h, 0.0);
    let (pbs, _, ss) = eval_at_p(0.0, h);
    let z_phi_0 = (pbt - pb0) / (h * h);
    let z_phi_1 = (pbs - pb0) / (h * h);
    let z_psi_0 = st / h;
    let z_psi_1 = ss / h;
    let dc_phi = clean_zero(0.5 * (z_phi_1 - z_phi_0));
    let dc_psi = clean_zero(z_psi_1 - z_psi_0);
    (dc_phi, dc_psi, clean_zero(dc_phi - dc_psi))
}

#[derive(Clone, Copy, Debug)]
pub enum LatticeSusyMode {
    PeriodicK,
    NaiveWilson,
    GoltermanPetcher,
    ExactNicolaiQ2,
}

struct D4FermionSpec {
    roots_int: Vec<[i32; 4]>,
    roots_phys: [[f64; 4]; 12],
    w_link: [f64; 12],
    rho_link: [f64; 12],
    m_bare: f64,
    xi: f64,
}

impl D4FermionSpec {
    fn new(xi: f64, m_bare: f64, r_w: f64, custom_wilson: Option<(f64, f64)>) -> Self {
        let roots_int = d4_pos_roots_12();
        let w_m = 1.0 / (6.0 * xi * xi);
        let w_s = 0.25 * (1.0 - 1.0 / (3.0 * xi * xi));
        let (rho_m, rho_s) = custom_wilson.unwrap_or((r_w * w_m, r_w * w_s));
        let mut roots_phys = [[0.0; 4]; 12];
        let mut w_link = [0.0; 12];
        let mut rho_link = [0.0; 12];
        for i in 0..12 {
            let r = roots_int[i];
            roots_phys[i] = [xi * r[0] as f64, r[1] as f64, r[2] as f64, r[3] as f64];
            if i < 6 {
                w_link[i] = w_m;
                rho_link[i] = rho_m;
            } else {
                w_link[i] = w_s;
                rho_link[i] = rho_s;
            }
        }
        Self {
            roots_int,
            roots_phys,
            w_link,
            rho_link,
            m_bare,
            xi,
        }
    }

    #[inline]
    fn k_and_m(&self, q: [f64; 4]) -> ([f64; 4], f64) {
        let mut k = [0.0; 4];
        let mut m = self.m_bare;
        for i in 0..12 {
            let r = self.roots_int[i];
            let th = q[0] * r[0] as f64
                + q[1] * r[1] as f64
                + q[2] * r[2] as f64
                + q[3] * r[3] as f64;
            let s = th.sin();
            let c = th.cos();
            let w = self.w_link[i];
            let rp = self.roots_phys[i];
            k[0] += w * rp[0] * s;
            k[1] += w * rp[1] * s;
            k[2] += w * rp[2] * s;
            k[3] += w * rp[3] * s;
            m += self.rho_link[i] * (1.0 - c);
        }
        (k, m)
    }

    fn measure(&self, mode: LatticeSusyMode, y2: f64, n_q: usize) -> (f64, f64, f64) {
        let step = 2.0 * PI / (n_q as f64);
        let w_bz = 1.0 / (2.0 * self.xi * (n_q as f64).powi(4));
        let h = 2.0e-3;
        let pts = [
            [0.0, 0.0, 0.0, 0.0],
            [self.xi * h, 0.0, 0.0, 0.0],
            [self.xi * 2.0 * h, 0.0, 0.0, 0.0],
            [0.0, h, 0.0, 0.0],
            [0.0, 2.0 * h, 0.0, 0.0],
        ];
        let mut pi_b = [0.0; 5];
        let mut sig_0 = [0.0; 5];
        let mut sig_1 = [0.0; 5];

        for i0 in 0..n_q {
            let q0 = -PI + (i0 as f64 + 0.5) * step;
            for i1 in 0..n_q {
                let q1 = -PI + (i1 as f64 + 0.5) * step;
                for i2 in 0..n_q {
                    let q2 = -PI + (i2 as f64 + 0.5) * step;
                    for i3 in 0..n_q {
                        let q3 = -PI + (i3 as f64 + 0.5) * step;
                        let q = [q0, q1, q2, q3];
                        let (kq, mq) = self.k_and_m(q);
                        let kq2 = kq[0] * kq[0] + kq[1] * kq[1] + kq[2] * kq[2] + kq[3] * kq[3];
                        let df_q = kq2 + mq * mq;
                        let db_q = match mode {
                            LatticeSusyMode::NaiveWilson => kq2 + self.m_bare * self.m_bare,
                            _ => df_q,
                        };

                        for (ip, &pq) in pts.iter().enumerate() {
                            let qp = [q0 + pq[0], q1 + pq[1], q2 + pq[2], q3 + pq[3]];
                            let (kqp, mqp) = self.k_and_m(qp);
                            let kqp2 = kqp[0] * kqp[0]
                                + kqp[1] * kqp[1]
                                + kqp[2] * kqp[2]
                                + kqp[3] * kqp[3];
                            let df_qp = kqp2 + mqp * mqp;
                            let db_qp = match mode {
                                LatticeSusyMode::NaiveWilson => kqp2 + self.m_bare * self.m_bare,
                                _ => df_qp,
                            };
                            let k_dot =
                                kq[0] * kqp[0] + kq[1] * kqp[1] + kq[2] * kqp[2] + kq[3] * kqp[3];

                            match mode {
                                LatticeSusyMode::PeriodicK => {
                                    let dk2 = kq2 + kqp2 - 2.0 * k_dot;
                                    pi_b[ip] +=
                                        y2 * (dk2 - self.m_bare * self.m_bare) / (df_q * df_qp);
                                    let fac = 2.0 * y2 / (df_q * df_qp);
                                    sig_0[ip] += fac * kqp[0];
                                    sig_1[ip] += fac * kqp[1];
                                }
                                LatticeSusyMode::NaiveWilson => {
                                    let bos = 2.0 * y2 / db_q
                                        - y2 * self.m_bare * self.m_bare / (db_q * db_qp);
                                    let ferm = 2.0 * y2 * (-k_dot - mq * mqp) / (df_q * df_qp);
                                    pi_b[ip] += bos + ferm;
                                    let fac = 2.0 * y2 / (db_q * df_qp);
                                    sig_0[ip] += fac * kqp[0];
                                    sig_1[ip] += fac * kqp[1];
                                }
                                LatticeSusyMode::GoltermanPetcher => {
                                    let (_, mp) = self.k_and_m(pq);
                                    let v_cub = mp + mqp - mq;
                                    let bos = 2.0 * y2 / df_q - y2 * v_cub * v_cub / (df_q * df_qp);
                                    let ferm = 2.0 * y2 * (-k_dot - mq * mqp) / (df_q * df_qp);
                                    pi_b[ip] += bos + ferm;
                                    let fac = 2.0 * y2 / (df_q * df_qp);
                                    sig_0[ip] += fac * kqp[0];
                                    sig_1[ip] += fac * kqp[1];
                                }
                                LatticeSusyMode::ExactNicolaiQ2 => {
                                    // Dimensionally exact [B(p)] = M^2 Nicolai boson-fermion kinetic residual
                                    // B(p) = 2 y^2 int [ (K(p) - (K(q+p) - K(q))) . (K(q+p) - K(q)) ] / (D_F(q) D_F(q+p)):
                                    // identically 0 in the continuum (K(q) = q), strictly even in p, vanishes at p = 0,
                                    // strictly IR-finite as m -> 0 (O(q^2 a^2 / q^4) = O(a^2 / q^2)), and vanishes under W(F_4),
                                    // while isolating the genuine O(y^2 a^0) UV Leibniz residual under O_h x Z_t.
                                    let (kp, _) = self.k_and_m(pq);
                                    let dk0 = kqp[0] - kq[0];
                                    let dk1 = kqp[1] - kq[1];
                                    let dk2 = kqp[2] - kq[2];
                                    let dk3 = kqp[3] - kq[3];
                                    let b_num = (kp[0] - dk0) * dk0
                                        + (kp[1] - dk1) * dk1
                                        + (kp[2] - dk2) * dk2
                                        + (kp[3] - dk3) * dk3;
                                    let fac = 2.0 * y2 / (df_q * df_qp);
                                    pi_b[ip] += fac * b_num;
                                    sig_0[ip] += fac * kqp[0];
                                    sig_1[ip] += fac * kqp[1];
                                }
                            }
                        }
                    }
                }
            }
        }

        for ip in 0..5 {
            pi_b[ip] *= w_bz;
            sig_0[ip] *= w_bz;
            sig_1[ip] *= w_bz;
        }

        let fd2 = |f0: f64, f1: f64, f2: f64| -> f64 { (-f2 + 16.0 * f1 - 15.0 * f0) / (12.0 * h * h) };
        let fd1 = |f1: f64, f2: f64| -> f64 { (8.0 * f1 - f2) / (6.0 * h) };
        let z_psi_0 = fd1(sig_0[1], sig_0[2]);
        let z_psi_1 = fd1(sig_1[3], sig_1[4]);
        let dc_psi = clean_zero(z_psi_1 - z_psi_0);

        match mode {
            LatticeSusyMode::ExactNicolaiQ2 => {
                let b_00 = fd2(pi_b[0], pi_b[1], pi_b[2]);
                let b_11 = fd2(pi_b[0], pi_b[3], pi_b[4]);
                let diff_from_b = clean_zero(-0.5 * (b_11 - b_00));
                (clean_zero(dc_psi + diff_from_b), dc_psi, diff_from_b)
            }
            _ => {
                let z_phi_0 = fd2(pi_b[0], pi_b[1], pi_b[2]);
                let z_phi_1 = fd2(pi_b[0], pi_b[3], pi_b[4]);
                let dc_phi = clean_zero(0.5 * (z_phi_1 - z_phi_0));
                (dc_phi, dc_psi, clean_zero(dc_phi - dc_psi))
            }
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct SoftSusyRow {
    pub m_soft_a: f64,
    pub dc_phi: f64,
    pub dc_psi: f64,
    pub abs_diff: f64,
    pub normalized_prefactor: f64,
    pub local_log_slope: Option<f64>,
    pub exact_analytic_slope: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LatticeSusyRow {
    pub regime: String,
    pub dc_phi: f64,
    pub dc_psi: f64,
    pub c_phi_minus_c_psi: f64,
    pub crab_violation_factor: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MassScalingRow {
    pub bare_mass: f64,
    pub periodic_k_diff: f64,
    pub golterman_petcher_diff: f64,
    pub exact_nicolai_diff: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar2SusyObstructions {
    pub y_squared: f64,
    pub kappa_0: f64,
    pub kappa_s: f64,
    pub exact_gnp_prefactor: f64,
    pub exact_susy_m0_control_diff: f64,
    pub soft_susy_max_abs_dc_psi: f64,
    pub soft_susy_rows: Vec<SoftSusyRow>,
    pub extrapolation_1tev_m_soft_a: f64,
    pub extrapolation_1tev_exact_law: f64,
    pub extrapolation_1tev_measured_pref: f64,
    pub lattice_n_q: usize,
    pub lattice_susy_rows: Vec<LatticeSusyRow>,
    pub mass_scaling_xi09: Vec<MassScalingRow>,
}

pub fn run_pillar2_susy_obstructions(smoke: bool) -> Pillar2SusyObstructions {
    let y2 = 4.0 * PI * ALPHA_EM_LOW;
    let kappa_0 = 1.0;
    let kappa_s = 0.2;
    let exact_gnp_prefactor = clean_zero(y2 * (kappa_0 - kappa_s) / (8.0 * PI * PI));

    let (n_q0, n_q1, n_rho) = if smoke { (24, 24, 20) } else { (60, 60, 48) };
    let (_, _, exact_m0_diff) =
        regime_2a_exact_susy_control(y2, kappa_0, kappa_s, 0.25, n_q0, n_q1, n_rho);

    let (n_u, n_th) = if smoke { (240, 96) } else { (600, 240) };
    let m_softs: &[f64] = if smoke {
        &[0.5, 0.1, 0.01, 0.001]
    } else {
        &[0.5, 0.2, 0.1, 0.05, 0.02, 0.01, 0.005, 0.002, 0.001]
    };

    let mut soft_susy_rows = Vec::with_capacity(m_softs.len());
    let mut max_dc_psi = 0.0_f64;
    let mut prev: Option<(f64, f64)> = None;
    for &ms in m_softs {
        let (dc_phi, dc_psi, diff) = regime_2a_soft_susy(y2, kappa_0, kappa_s, ms, n_u, n_th);
        max_dc_psi = max_dc_psi.max(dc_psi.abs());
        let adiff = diff.abs();
        let norm = adiff / (ms * ms * (1.0 / ms).ln());
        let local_log_slope = prev.map(|(pm, pd)| clean_zero((adiff / pd).ln() / (ms / pm).ln()));
        let exact_analytic_slope = clean_zero(2.0 - 1.0 / (1.0 / ms).ln());
        soft_susy_rows.push(SoftSusyRow {
            m_soft_a: ms,
            dc_phi,
            dc_psi,
            abs_diff: clean_zero(adiff),
            normalized_prefactor: clean_zero(norm),
            local_log_slope,
            exact_analytic_slope,
        });
        prev = Some((ms, adiff));
    }

    let last_soft = soft_susy_rows.last().expect("soft rows non-empty");
    let ms_tev = 1.0e3 / M_PLANCK_GEV;
    let extrapolation_1tev_exact_law =
        clean_zero(exact_gnp_prefactor * ms_tev * ms_tev * (1.0 / ms_tev).ln());
    let extrapolation_1tev_measured_pref =
        clean_zero(last_soft.normalized_prefactor * ms_tev * ms_tev * (1.0 / ms_tev).ln());

    let lattice_n_q = if smoke { 12 } else { 16 };
    let m_bare = 0.50;
    let specs = [
        (
            "D4-iso (xi=1.0, W(F4) control)",
            D4FermionSpec::new(1.0, m_bare, 0.0, None),
            LatticeSusyMode::PeriodicK,
        ),
        (
            "2B: Periodic-K WZ (xi=0.90, rW=0)",
            D4FermionSpec::new(0.90, m_bare, 0.0, None),
            LatticeSusyMode::PeriodicK,
        ),
        (
            "2B: Periodic-K WZ (xi=0.80, rW=0)",
            D4FermionSpec::new(0.80, m_bare, 0.0, None),
            LatticeSusyMode::PeriodicK,
        ),
        (
            "2C-i: Naive Wilson WZ (xi=1.0 iso)",
            D4FermionSpec::new(1.0, m_bare, 1.0, None),
            LatticeSusyMode::NaiveWilson,
        ),
        (
            "2C-i: Naive Wilson WZ (xi=0.90)",
            D4FermionSpec::new(0.90, m_bare, 1.0, None),
            LatticeSusyMode::NaiveWilson,
        ),
        (
            "2C-i: Naive Wilson WZ (D4-sync)",
            D4FermionSpec::new(1.0, m_bare, 1.0, Some((1.0 / 12.0, 5.0 / 24.0))),
            LatticeSusyMode::NaiveWilson,
        ),
        (
            "2C-ii: Golterman-Petcher WZ (xi=1.0)",
            D4FermionSpec::new(1.0, m_bare, 1.0, None),
            LatticeSusyMode::GoltermanPetcher,
        ),
        (
            "2C-ii: Golterman-Petcher WZ (xi=0.90)",
            D4FermionSpec::new(0.90, m_bare, 1.0, None),
            LatticeSusyMode::GoltermanPetcher,
        ),
        (
            "2C-ii: Golterman-Petcher WZ (D4-sync)",
            D4FermionSpec::new(1.0, m_bare, 1.0, Some((1.0 / 12.0, 5.0 / 24.0))),
            LatticeSusyMode::GoltermanPetcher,
        ),
        (
            "2D: Exact Q^2=0 Nicolai (xi=1.0 iso)",
            D4FermionSpec::new(1.0, m_bare, 1.0, None),
            LatticeSusyMode::ExactNicolaiQ2,
        ),
        (
            "2D: Exact Q^2=0 Nicolai (xi=0.90)",
            D4FermionSpec::new(0.90, m_bare, 1.0, None),
            LatticeSusyMode::ExactNicolaiQ2,
        ),
        (
            "2D: Exact Q^2=0 Nicolai (D4-sync)",
            D4FermionSpec::new(1.0, m_bare, 1.0, Some((1.0 / 12.0, 5.0 / 24.0))),
            LatticeSusyMode::ExactNicolaiQ2,
        ),
    ];

    let mut lattice_susy_rows = Vec::with_capacity(specs.len());
    for (label, spec, mode) in &specs {
        let (dc_phi, dc_psi, diff) = spec.measure(*mode, y2, lattice_n_q);
        lattice_susy_rows.push(LatticeSusyRow {
            regime: (*label).to_string(),
            dc_phi,
            dc_psi,
            c_phi_minus_c_psi: diff,
            crab_violation_factor: clean_zero(diff.abs() / CRAB_SPEED_BOUND),
        });
    }

    let masses_scale: &[f64] = if smoke {
        &[0.60, 0.40]
    } else {
        &[0.60, 0.40, 0.25]
    };
    let mut mass_scaling_xi09 = Vec::with_capacity(masses_scale.len());
    for &mb in masses_scale {
        let sk = D4FermionSpec::new(0.90, mb, 0.0, None);
        let sw = D4FermionSpec::new(0.90, mb, 1.0, None);
        let (_, _, d_k) = sk.measure(LatticeSusyMode::PeriodicK, y2, lattice_n_q);
        let (_, _, d_gp) = sw.measure(LatticeSusyMode::GoltermanPetcher, y2, lattice_n_q);
        let (_, _, d_nic) = sw.measure(LatticeSusyMode::ExactNicolaiQ2, y2, lattice_n_q);
        mass_scaling_xi09.push(MassScalingRow {
            bare_mass: mb,
            periodic_k_diff: d_k,
            golterman_petcher_diff: d_gp,
            exact_nicolai_diff: d_nic,
        });
    }

    Pillar2SusyObstructions {
        y_squared: clean_zero(y2),
        kappa_0,
        kappa_s,
        exact_gnp_prefactor,
        exact_susy_m0_control_diff: clean_zero(exact_m0_diff.abs()),
        soft_susy_max_abs_dc_psi: clean_zero(max_dc_psi),
        soft_susy_rows,
        extrapolation_1tev_m_soft_a: clean_zero(ms_tev),
        extrapolation_1tev_exact_law,
        extrapolation_1tev_measured_pref,
        lattice_n_q,
        lattice_susy_rows,
        mass_scaling_xi09,
    }
}
