use crate::d4_nonlocal_gravity::erf_deterministic;
use serde::Serialize;
use std::f64::consts::PI;

#[derive(Debug, Clone, Serialize)]
pub struct ReggeValenceDeficit {
    pub valence: usize,
    pub regular_deficit: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct RegularBlackHoleProfilePoint {
    pub radius: f64,
    pub k_schwarzschild: Option<f64>,
    pub k_hayward: f64,
    pub k_idg: f64,
    pub hayward_over_schwarzschild: f64,
    pub idg_over_schwarzschild: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BarotropicBounceAudit {
    pub fluid_name: String,
    pub equation_of_state_w: f64,
    pub max_friedmann_residual: f64,
    pub max_raychaudhuri_residual: f64,
    pub rk4_vs_exact_scale_factor_error: f64,
    pub max_abs_hubble_sampled: f64,
    pub exact_max_hubble: f64,
    pub exact_peak_kretschmann_at_zero: f64,
    pub max_kretschmann_sampled: f64,
    pub max_abs_ricci_sampled: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ReggeAndBounceAudit {
    pub regular_4simplex_volume: f64,
    pub regular_triangle_area: f64,
    pub regular_dihedral_rad: f64,
    pub valence_deficits: Vec<ReggeValenceDeficit>,
    pub universal_delta_bound: f64,
    pub universal_kappa_bound: f64,
    pub universal_kretschmann_bound: f64,
    pub black_hole_mass: f64,
    pub regularization_length: f64,
    pub hayward_center_kretschmann: f64,
    pub idg_center_kretschmann: f64,
    pub hayward_critical_mass: f64,
    pub hayward_extremal_radius: f64,
    pub hayward_extremal_f_residual: f64,
    pub black_hole_profiles: Vec<RegularBlackHoleProfilePoint>,
    pub flrw_bounces: Vec<BarotropicBounceAudit>,
}

fn hayward_k(r: f64, mass: f64, ell: f64) -> f64 {
    if r == 0.0 {
        return 24.0 / ell.powi(4);
    }
    let d = r.powi(3) + 2.0 * mass * ell * ell;
    let one_m_f = 2.0 * mass * r * r / d;
    let num1 = 4.0 * mass * ell * ell - r.powi(3);
    let fp = -2.0 * mass * r * num1 / (d * d);
    let fpp = -2.0 * mass * ((num1 - 3.0 * r.powi(3)) * d - 6.0 * r.powi(3) * num1) / d.powi(3);
    fpp * fpp + 4.0 * fp * fp / (r * r) + 4.0 * one_m_f * one_m_f / r.powi(4)
}

fn idg_k(r: f64, mass: f64, l0: f64) -> f64 {
    if r < 1e-6 {
        let c_idg = 8.0 * mass / (3.0 * PI.sqrt() * l0.powi(3));
        return 24.0 * c_idg * c_idg;
    }
    let u = r / l0;
    let erf_u = erf_deterministic(u);
    let e_u = (-u * u).exp();
    let m_eff = mass * (erf_u - (2.0 / PI.sqrt()) * u * e_u);
    let dm = mass * (4.0 / PI.sqrt()) * (u * u) * e_u / l0;
    let d2m = mass * (4.0 / PI.sqrt()) * (2.0 * u - 2.0 * u.powi(3)) * e_u / (l0 * l0);
    let one_m_f = 2.0 * m_eff / r;
    let fp = -2.0 * (dm * r - m_eff) / (r * r);
    let fpp = -2.0 * (d2m * r * r - 2.0 * dm * r + 2.0 * m_eff) / r.powi(3);
    fpp * fpp + 4.0 * fp * fp / (r * r) + 4.0 * one_m_f * one_m_f / r.powi(4)
}

pub fn run_regge_and_bounce_audit(smoke: bool) -> ReggeAndBounceAudit {
    // 1. 4D Regge simplex geometry and universal curvature bounds
    let regular_dihedral_rad = (0.25f64).acos();
    let regular_4simplex_volume = 5.0f64.sqrt() / 96.0;
    let regular_triangle_area = 3.0f64.sqrt() / 4.0;
    let valence_deficits: Vec<ReggeValenceDeficit> = [3usize, 4, 5, 6, 8]
        .iter()
        .map(|&k| ReggeValenceDeficit {
            valence: k,
            regular_deficit: 2.0 * PI - (k as f64) * regular_dihedral_rad,
        })
        .collect();

    let ell_min = 1.0f64;
    let k_max = 6usize;
    let c_star = 0.25f64;
    let n_hinge = 24usize;
    let universal_delta_bound = (2usize.max(k_max - 2) as f64) * PI;
    let universal_kappa_bound = universal_delta_bound / (c_star * ell_min * ell_min);
    let universal_kretschmann_bound = (n_hinge as f64) * universal_kappa_bound * universal_kappa_bound;

    // 2. Nonsingular Hayward & IDG black holes vs Schwarzschild negative control
    let black_hole_mass = 10.0f64;
    let regularization_length = 1.0f64;
    let hayward_center_kretschmann = 24.0 / regularization_length.powi(4);
    let c_idg = 8.0 * black_hole_mass / (3.0 * PI.sqrt() * regularization_length.powi(3));
    let idg_center_kretschmann = 24.0 * c_idg * c_idg;

    let mut black_hole_profiles = Vec::new();
    for radius in [0.0, 0.1, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0] {
        let kh = hayward_k(radius, black_hole_mass, regularization_length);
        let ki = idg_k(radius, black_hole_mass, regularization_length);
        if radius == 0.0 {
            black_hole_profiles.push(RegularBlackHoleProfilePoint {
                radius,
                k_schwarzschild: None,
                k_hayward: kh,
                k_idg: ki,
                hayward_over_schwarzschild: 0.0,
                idg_over_schwarzschild: 0.0,
            });
        } else {
            let ks = 48.0 * black_hole_mass * black_hole_mass / radius.powi(6);
            black_hole_profiles.push(RegularBlackHoleProfilePoint {
                radius,
                k_schwarzschild: Some(ks),
                k_hayward: kh,
                k_idg: ki,
                hayward_over_schwarzschild: kh / ks,
                idg_over_schwarzschild: ki / ks,
            });
        }
    }

    let hayward_critical_mass = 3.0 * 3.0f64.sqrt() / 4.0 * regularization_length;
    let hayward_extremal_radius = 4.0 * hayward_critical_mass / 3.0;
    let hayward_extremal_f_residual = (1.0
        - 2.0 * hayward_critical_mass * hayward_extremal_radius.powi(2)
            / (hayward_extremal_radius.powi(3)
                + 2.0 * hayward_critical_mass * regularization_length.powi(2)))
        .abs();

    // 3. Exact bounded-holonomy FLRW cosmological bounce
    let g_const = 1.0f64;
    let rho_c = 1.0f64;
    let a_min = 1.0f64;
    let exact_max_hubble = (2.0 * PI * g_const * rho_c / 3.0).sqrt();
    let n_pts = if smoke { 500usize } else { 2000usize };
    let rk4_steps = if smoke { 4000usize } else { 12000usize };

    let mut flrw_bounces = Vec::new();
    for (fluid_name, w) in [
        ("dust", 0.0f64),
        ("radiation", 1.0f64 / 3.0),
        ("stiff_scalar", 1.0f64),
    ] {
        let alpha = 6.0 * PI * g_const * (1.0 + w).powi(2) * rho_c;
        let a_exact = |t: f64| a_min * (1.0 + alpha * t * t).powf(1.0 / (3.0 * (1.0 + w)));
        let rho_exact = |t: f64| rho_c / (1.0 + alpha * t * t);
        let h_exact = |t: f64| (2.0 * alpha * t) / (3.0 * (1.0 + w) * (1.0 + alpha * t * t));
        let hdot_exact = |t: f64| {
            (2.0 * alpha / (3.0 * (1.0 + w))) * (1.0 - alpha * t * t)
                / (1.0 + alpha * t * t).powi(2)
        };

        let mut max_friedmann_residual = 0.0f64;
        let mut max_raychaudhuri_residual = 0.0f64;
        let mut max_abs_hubble_sampled = 0.0f64;
        let mut max_kretschmann_sampled = 0.0f64;
        let mut max_abs_ricci_sampled = 0.0f64;

        for i in 0..=n_pts {
            let t = -5.0 + 10.0 * (i as f64) / (n_pts as f64);
            let h = h_exact(t);
            let hd = hdot_exact(t);
            let rho = rho_exact(t);
            let fr = (h * h - (8.0 * PI * g_const / 3.0) * rho * (1.0 - rho / rho_c)).abs();
            let rr = (hd - (-4.0 * PI * g_const * (1.0 + w) * rho * (1.0 - 2.0 * rho / rho_c))).abs();
            max_friedmann_residual = max_friedmann_residual.max(fr);
            max_raychaudhuri_residual = max_raychaudhuri_residual.max(rr);
            max_abs_hubble_sampled = max_abs_hubble_sampled.max(h.abs());
            let ricci = 6.0 * (hd + 2.0 * h * h);
            let kretsch = 12.0 * ((hd + h * h).powi(2) + h.powi(4));
            max_abs_ricci_sampled = max_abs_ricci_sampled.max(ricci.abs());
            max_kretschmann_sampled = max_kretschmann_sampled.max(kretsch);
        }

        let exact_peak_kretschmann_at_zero =
            192.0 * PI * PI * g_const * g_const * (1.0 + w).powi(2) * rho_c * rho_c;

        // Deterministic RK4 cross-check from t = 0 to t = 2
        let accel = |a_cur: f64, adot_cur: f64| -> f64 {
            let rho_cur = rho_c * (a_min / a_cur).powf(3.0 * (1.0 + w));
            let h_cur = adot_cur / a_cur;
            let hd_cur = -4.0 * PI * g_const * (1.0 + w) * rho_cur * (1.0 - 2.0 * rho_cur / rho_c);
            a_cur * (hd_cur + h_cur * h_cur)
        };
        let dt = 2.0 / (rk4_steps as f64);
        let mut y0 = a_min;
        let mut y1 = 0.0;
        let mut rk4_err = 0.0f64;
        for step in 0..rk4_steps {
            let k1_0 = y1;
            let k1_1 = accel(y0, y1);
            let k2_0 = y1 + 0.5 * dt * k1_1;
            let k2_1 = accel(y0 + 0.5 * dt * k1_0, y1 + 0.5 * dt * k1_1);
            let k3_0 = y1 + 0.5 * dt * k2_1;
            let k3_1 = accel(y0 + 0.5 * dt * k2_0, y1 + 0.5 * dt * k2_1);
            let k4_0 = y1 + dt * k3_1;
            let k4_1 = accel(y0 + dt * k3_0, y1 + dt * k3_1);
            y0 += (dt / 6.0) * (k1_0 + 2.0 * k2_0 + 2.0 * k3_0 + k4_0);
            y1 += (dt / 6.0) * (k1_1 + 2.0 * k2_1 + 2.0 * k3_1 + k4_1);
            let t_next = ((step + 1) as f64) * dt;
            rk4_err = rk4_err.max((y0 - a_exact(t_next)).abs());
        }

        flrw_bounces.push(BarotropicBounceAudit {
            fluid_name: fluid_name.to_string(),
            equation_of_state_w: w,
            max_friedmann_residual,
            max_raychaudhuri_residual,
            rk4_vs_exact_scale_factor_error: rk4_err,
            max_abs_hubble_sampled,
            exact_max_hubble,
            exact_peak_kretschmann_at_zero,
            max_kretschmann_sampled,
            max_abs_ricci_sampled,
        });
    }

    ReggeAndBounceAudit {
        regular_4simplex_volume,
        regular_triangle_area,
        regular_dihedral_rad,
        valence_deficits,
        universal_delta_bound,
        universal_kappa_bound,
        universal_kretschmann_bound,
        black_hole_mass,
        regularization_length,
        hayward_center_kretschmann,
        idg_center_kretschmann,
        hayward_critical_mass,
        hayward_extremal_radius,
        hayward_extremal_f_residual,
        black_hole_profiles,
        flrw_bounces,
    }
}
