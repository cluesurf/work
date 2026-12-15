#![forbid(unsafe_code)]
#![deny(warnings)]

use serde::Serialize;

pub const M_PL: f64 = 1.22089e19;
pub const G_F: f64 = 1.1663788e-5;
pub const M_H: f64 = 125.20;
pub const V_EW: f64 = 246.22;
pub const SIN2_TW: f64 = 0.23122;
pub const COS2_TW: f64 = 1.0 - SIN2_TW;
pub const G2: f64 = 0.6517;
pub const M_N: f64 = 0.9389187;
pub const M_XE: f64 = 131.293 * 0.931494;
pub const HBARC2_CM2: f64 = 0.389379372e-27;
pub const F_N_HIGGS: f64 = 0.308;
pub const DELTA_U_N: f64 = -0.427;
pub const DELTA_D_N: f64 = 0.842;
pub const DELTA_S_N: f64 = -0.085;
pub const SPIN_SUM_N: f64 = 0.5 * DELTA_U_N - 0.5 * DELTA_D_N - 0.5 * DELTA_S_N;
pub const OMEGA_CDM_H2: f64 = 0.1200;
pub const RELIC_CONV: f64 = 2.7439e8;
pub const V_MAX_C: f64 = (544.0 + 238.0) / 299792.458;
pub const V_TYP_C: f64 = 550.0 / 299792.458;

const LZ2024_SI_TABLE: [(f64, f64); 9] = [
    (40.0, 2.2e-48),
    (50.0, 2.5e-48),
    (100.0, 4.5e-48),
    (200.0, 8.2e-48),
    (300.0, 1.15e-47),
    (500.0, 1.80e-47),
    (1000.0, 3.60e-47),
    (1100.0, 3.96e-47),
    (2000.0, 7.20e-47),
];

const LZ2024_SD_N_TABLE: [(f64, f64); 6] = [
    (40.0, 4.2e-43),
    (100.0, 1.0e-42),
    (300.0, 2.3e-42),
    (500.0, 3.6e-42),
    (1000.0, 6.8e-42),
    (1100.0, 7.5e-42),
];

const XLZD_SI_TABLE: [(f64, f64); 6] = [
    (40.0, 3.0e-49),
    (100.0, 5.5e-49),
    (300.0, 1.2e-48),
    (500.0, 1.9e-48),
    (1000.0, 3.8e-48),
    (1100.0, 4.2e-48),
];

pub fn interp_log(table: &[(f64, f64)], m: f64) -> f64 {
    if m <= table[0].0 {
        return table[0].1;
    }
    let last = table[table.len() - 1];
    if m >= last.0 {
        return last.1 * (m / last.0);
    }
    for win in table.windows(2) {
        let (m0, s0) = win[0];
        let (m1, s1) = win[1];
        if m0 <= m && m <= m1 {
            let t = (m.ln() - m0.ln()) / (m1.ln() - m0.ln());
            return (s0.ln() + t * (s1.ln() - s0.ln())).exp();
        }
    }
    last.1
}

pub fn bessel_k2(x: f64) -> f64 {
    let t_max = (45.0 / x + 1.0).acosh();
    let n = 160usize;
    let dt = t_max / (n as f64);
    let mut s = 0.5 * (-x).exp();
    for k in 1..n {
        let t = (k as f64) * dt;
        s += (2.0 * t).cosh() * (-x * t.cosh()).exp();
    }
    s * dt
}

pub fn g_star_sm(temp_gev: f64) -> f64 {
    if temp_gev >= 200.0 {
        106.75
    } else if temp_gev >= 80.0 {
        96.25 + 10.50 * (temp_gev - 80.0) / 120.0
    } else if temp_gev >= 20.0 {
        86.25 + 10.00 * (temp_gev - 20.0) / 60.0
    } else if temp_gev >= 5.0 {
        75.75 + 10.50 * (temp_gev - 5.0) / 15.0
    } else {
        75.75
    }
}

pub fn solve_boltzmann_relic<F, G>(
    m_chi: f64,
    sigma_v_eff_fn: F,
    g_eff_fn: G,
    x_start: f64,
    x_end: f64,
    steps: usize,
) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    let pi = std::f64::consts::PI;
    let xs: Vec<f64> = (0..=steps)
        .map(|k| x_start * (x_end / x_start).powf((k as f64) / (steps as f64)))
        .collect();
    let y_eq = |x: f64| -> f64 {
        let gs = g_star_sm(m_chi / x);
        (45.0 / (4.0 * pi.powi(4))) * (g_eff_fn(x) / gs) * (x * x) * bessel_k2(x)
    };
    let mut y = y_eq(xs[0]);
    for k in 0..steps {
        let x0 = xs[k];
        let x1 = xs[k + 1];
        let dx = x1 - x0;
        let xm = 0.5 * (x0 + x1);
        let gs = g_star_sm(m_chi / xm);
        let sv = sigma_v_eff_fn(xm);
        let lam_fac = (pi / 45.0).sqrt() * M_PL * m_chi * gs.sqrt() * sv;
        let c = dx * lam_fac / (x1 * x1);
        let yeq1 = y_eq(x1);
        if c > 1e-30 {
            let disc = 1.0 + 4.0 * c * (y + c * yeq1 * yeq1);
            y = (-1.0 + disc.sqrt()) / (2.0 * c);
        }
    }
    RELIC_CONV * m_chi * y
}

pub fn doublet_relic(m_chi: f64, delta_m_0: f64) -> f64 {
    let pi = std::f64::consts::PI;
    let tan2 = SIN2_TW / COS2_TW;
    let num = (21.0 + 3.0 * tan2 + 11.0 * tan2 * tan2) * G2.powi(4);
    let sv_unsplit = num / (512.0 * pi * m_chi * m_chi);
    let d0 = delta_m_0 / m_chi;
    let dch = 0.355 / m_chi;

    let g_eff = |x: f64| -> f64 {
        2.0 + 2.0 * (1.0 + d0).powf(1.5) * (-x * d0).exp()
            + 4.0 * (1.0 + dch).powf(1.5) * (-x * dch).exp()
    };
    let sv_eff = |x: f64| -> f64 {
        let w0 = (1.0 + d0).powf(1.5) * (-x * d0).exp();
        let wch = (1.0 + dch).powf(1.5) * (-x * dch).exp();
        let ge = 2.0 + 2.0 * w0 + 4.0 * wch;
        let frac = (4.0 * (1.0 + w0 * w0) * 0.60
            + 8.0 * w0 * 1.15
            + 16.0 * wch * (1.0 + w0) * 0.90
            + 16.0 * wch * wch * 1.325)
            / 64.0;
        sv_unsplit * (frac / (ge / 8.0).powi(2))
    };

    solve_boltzmann_relic(m_chi, sv_eff, g_eff, 12.0, 600.0, 1500)
}

pub fn direct_detection_cross_sections(m_chi: f64, c_v: f64, c_a: f64, y_higgs: f64) -> (f64, f64, f64, f64) {
    let pi = std::f64::consts::PI;
    let mu_n = (m_chi * M_N) / (m_chi + M_N);
    let z_fac = (54.0 * (1.0 - 4.0 * SIN2_TW) - 77.0) / 131.0;
    let sigma_si_z =
        (G_F * G_F * mu_n * mu_n / (2.0 * pi)) * (c_v * c_v) * (z_fac * z_fac) * HBARC2_CM2;
    let sigma_sd_n_z =
        (6.0 / pi) * (G_F * G_F) * (mu_n * mu_n) * (c_a * c_a) * (SPIN_SUM_N * SPIN_SUM_N) * HBARC2_CM2;
    let amp_h = y_higgs * F_N_HIGGS * M_N / (V_EW * M_H * M_H);
    let sigma_si_h = (mu_n * mu_n / pi) * (amp_h * amp_h) * HBARC2_CM2;
    let sigma_si_1loop = 1.0e-48;
    (sigma_si_z, sigma_sd_n_z, sigma_si_h, sigma_si_1loop)
}

pub fn kinematic_splitting_kev(m_chi: f64, v_c: f64) -> f64 {
    let mu_xe = (m_chi * M_XE) / (m_chi + M_XE);
    0.5 * mu_xe * v_c * v_c * 1.0e6
}

#[derive(Debug, Clone, Serialize)]
pub struct KinematicThresholdRow {
    pub m_chi_gev: f64,
    pub delta_m_typ_kev: f64,
    pub delta_m_max_kev: f64,
    pub lambda_max_gev: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DirectDetectionBenchmarkRow {
    pub label: String,
    pub is_negative_control: bool,
    pub m_chi_gev: f64,
    pub delta_m_kev: f64,
    pub channel: String,
    pub cross_section_cm2: f64,
    pub lz_limit_cm2: f64,
    pub ratio_to_lz: f64,
    pub passes_lz: bool,
    pub ratio_to_xlzd: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct CoannihilationWindowRow {
    pub m_chi_gev: f64,
    pub delta_m_over_m: f64,
    pub delta_m_gev: f64,
    pub y_eff_max_lz: f64,
    pub sigma_si_higgs_y0p005_cm2: f64,
    pub sigma_si_total_y0p005_cm2: f64,
    pub lz_margin_factor: f64,
    pub xlzd_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DarkMatterAudit {
    pub thermal_doublet_mass_gev: f64,
    pub thermal_doublet_omega_h2: f64,
    pub thermal_doublet_delta_m_kin_kev: f64,
    pub kinematic_thresholds: Vec<KinematicThresholdRow>,
    pub benchmarks: Vec<DirectDetectionBenchmarkRow>,
    pub coannihilation_window: Vec<CoannihilationWindowRow>,
}

pub fn run_dark_matter_audit() -> DarkMatterAudit {
    // 1. Bisect thermal mass for pure inelastic 2T-doublet (delta_m = 500 keV)
    let mut lo = 500.0;
    let mut hi = 1600.0;
    for _ in 0..35 {
        let mid = 0.5 * (lo + hi);
        let om = doublet_relic(mid, 5.0e-4);
        if om < OMEGA_CDM_H2 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let m_thermal = 0.5 * (lo + hi);
    let om_thermal = doublet_relic(m_thermal, 5.0e-4);
    let dm_kin_thermal = kinematic_splitting_kev(m_thermal, V_MAX_C);

    let mut kinematic_thresholds = Vec::new();
    for m in [100.0, 300.0, 500.0, 1000.0, m_thermal] {
        let dm_typ = kinematic_splitting_kev(m, V_TYP_C);
        let dm_max = kinematic_splitting_kev(m, V_MAX_C);
        let lambda_max = (V_EW * V_EW) / (dm_max * 1e-6);
        kinematic_thresholds.push(KinematicThresholdRow {
            m_chi_gev: m,
            delta_m_typ_kev: dm_typ,
            delta_m_max_kev: dm_max,
            lambda_max_gev: lambda_max,
        });
    }

    // 2. Negative controls and surviving inelastic benchmarks
    let lz_si_th = interp_log(&LZ2024_SI_TABLE, m_thermal);
    let lz_sd_th = interp_log(&LZ2024_SD_N_TABLE, m_thermal);
    let xlzd_si_th = interp_log(&XLZD_SI_TABLE, m_thermal);
    let (s_si_z, s_sd_z, _, s_1l_th) = direct_detection_cross_sections(m_thermal, 0.5, 1.0 / 3.0, 0.0);
    let y_ca_admix = (1.0 / 3.0) * (M_H / V_EW) * 0.12;
    let (_, _, s_h_ca, _) = direct_detection_cross_sections(m_thermal, 0.0, 0.0, y_ca_admix);
    let (_, _, s_h_1000, s_1l_1000) = direct_detection_cross_sections(1000.0, 0.0, 0.0, 0.015);
    let lz_si_1000 = interp_log(&LZ2024_SI_TABLE, 1000.0);
    let (_, _, s_h_500, s_1l_500) = direct_detection_cross_sections(500.0, 0.0, 0.0, 0.004);
    let lz_si_500 = interp_log(&LZ2024_SI_TABLE, 500.0);
    let xlzd_si_500 = interp_log(&XLZD_SI_TABLE, 500.0);
    let (_, _, s_h_750, s_1l_750) = direct_detection_cross_sections(750.0, 0.0, 0.0, 0.005);
    let lz_si_750 = interp_log(&LZ2024_SI_TABLE, 750.0);
    let xlzd_si_750 = interp_log(&XLZD_SI_TABLE, 750.0);
    let (_, _, s_h_th_sd, _) = direct_detection_cross_sections(m_thermal, 0.0, 0.0, 0.005);

    let benchmarks = vec![
        DirectDetectionBenchmarkRow {
            label: "Pure Dirac Y=1/2 doublet (c_V=1/2)".to_string(),
            is_negative_control: true,
            m_chi_gev: m_thermal,
            delta_m_kev: 0.0,
            channel: "SI_Z".to_string(),
            cross_section_cm2: s_si_z,
            lz_limit_cm2: lz_si_th,
            ratio_to_lz: s_si_z / lz_si_th,
            passes_lz: s_si_z < lz_si_th,
            ratio_to_xlzd: Some(s_si_z / xlzd_si_th),
        },
        DirectDetectionBenchmarkRow {
            label: "Pure Dirac axial Z-portal (c_A=1/3)".to_string(),
            is_negative_control: true,
            m_chi_gev: m_thermal,
            delta_m_kev: 0.0,
            channel: "SD_n".to_string(),
            cross_section_cm2: s_sd_z,
            lz_limit_cm2: lz_sd_th,
            ratio_to_lz: s_sd_z / lz_sd_th,
            passes_lz: s_sd_z < lz_sd_th,
            ratio_to_xlzd: None,
        },
        DirectDetectionBenchmarkRow {
            label: "Pure Dirac c_A=1/3 Higgs-admixed (sin theta=0.12)".to_string(),
            is_negative_control: true,
            m_chi_gev: m_thermal,
            delta_m_kev: 0.0,
            channel: "SI_h".to_string(),
            cross_section_cm2: s_h_ca + s_1l_th,
            lz_limit_cm2: lz_si_th,
            ratio_to_lz: (s_h_ca + s_1l_th) / lz_si_th,
            passes_lz: (s_h_ca + s_1l_th) < lz_si_th,
            ratio_to_xlzd: Some((s_h_ca + s_1l_th) / xlzd_si_th),
        },
        DirectDetectionBenchmarkRow {
            label: "Pure Dirac Higgs-portal (y_eff=0.015)".to_string(),
            is_negative_control: true,
            m_chi_gev: 1000.0,
            delta_m_kev: 0.0,
            channel: "SI_h".to_string(),
            cross_section_cm2: s_h_1000 + s_1l_1000,
            lz_limit_cm2: lz_si_1000,
            ratio_to_lz: (s_h_1000 + s_1l_1000) / lz_si_1000,
            passes_lz: (s_h_1000 + s_1l_1000) < lz_si_1000,
            ratio_to_xlzd: Some((s_h_1000 + s_1l_1000) / interp_log(&XLZD_SI_TABLE, 1000.0)),
        },
        DirectDetectionBenchmarkRow {
            label: "Inelastic Majorana 2T-doublet (pure 1-loop EW)".to_string(),
            is_negative_control: false,
            m_chi_gev: m_thermal,
            delta_m_kev: 500.0,
            channel: "SI_1loop".to_string(),
            cross_section_cm2: s_1l_th,
            lz_limit_cm2: lz_si_th,
            ratio_to_lz: s_1l_th / lz_si_th,
            passes_lz: s_1l_th < lz_si_th,
            ratio_to_xlzd: Some(s_1l_th / xlzd_si_th),
        },
        DirectDetectionBenchmarkRow {
            label: "Inelastic singlet-doublet coann. (m=500, y=0.004)".to_string(),
            is_negative_control: false,
            m_chi_gev: 500.0,
            delta_m_kev: 500.0,
            channel: "SI_h+1loop".to_string(),
            cross_section_cm2: s_h_500 + s_1l_500,
            lz_limit_cm2: lz_si_500,
            ratio_to_lz: (s_h_500 + s_1l_500) / lz_si_500,
            passes_lz: (s_h_500 + s_1l_500) < lz_si_500,
            ratio_to_xlzd: Some((s_h_500 + s_1l_500) / xlzd_si_500),
        },
        DirectDetectionBenchmarkRow {
            label: "Inelastic singlet-doublet coann. (m=750, y=0.005)".to_string(),
            is_negative_control: false,
            m_chi_gev: 750.0,
            delta_m_kev: 500.0,
            channel: "SI_h+1loop".to_string(),
            cross_section_cm2: s_h_750 + s_1l_750,
            lz_limit_cm2: lz_si_750,
            ratio_to_lz: (s_h_750 + s_1l_750) / lz_si_750,
            passes_lz: (s_h_750 + s_1l_750) < lz_si_750,
            ratio_to_xlzd: Some((s_h_750 + s_1l_750) / xlzd_si_750),
        },
        DirectDetectionBenchmarkRow {
            label: "Inelastic singlet-doublet (m=1104.3, y=0.005)".to_string(),
            is_negative_control: false,
            m_chi_gev: m_thermal,
            delta_m_kev: 500.0,
            channel: "SI_h+1loop".to_string(),
            cross_section_cm2: s_h_th_sd + s_1l_th,
            lz_limit_cm2: lz_si_th,
            ratio_to_lz: (s_h_th_sd + s_1l_th) / lz_si_th,
            passes_lz: (s_h_th_sd + s_1l_th) < lz_si_th,
            ratio_to_xlzd: Some((s_h_th_sd + s_1l_th) / xlzd_si_th),
        },
    ];

    // 3. Exact singlet-doublet coannihilation window
    let pi = std::f64::consts::PI;
    let tan2 = SIN2_TW / COS2_TW;
    let num = (21.0 + 3.0 * tan2 + 11.0 * tan2 * tan2) * G2.powi(4);
    let mut coannihilation_window = Vec::new();
    for m_s in [200.0, 350.0, 500.0, 750.0, 950.0] {
        let mut lo_d = 0.001;
        let mut hi_d = 0.35;
        for _ in 0..30 {
            let mid_d = 0.5 * (lo_d + hi_d);
            let m_d = m_s * (1.0 + mid_d);
            let sv_d = num / (512.0 * pi * m_d * m_d);
            let om = solve_boltzmann_relic(
                m_s,
                |x| {
                    let w = 8.0 * (1.0 + mid_d).powf(1.5) * (-x * mid_d).exp();
                    let ge = 2.0 + w;
                    sv_d * (w / ge).powi(2)
                },
                |x| 2.0 + 8.0 * (1.0 + mid_d).powf(1.5) * (-x * mid_d).exp(),
                12.0,
                600.0,
                1500,
            );
            if om < OMEGA_CDM_H2 {
                lo_d = mid_d;
            } else {
                hi_d = mid_d;
            }
        }
        let d_opt = 0.5 * (lo_d + hi_d);
        let lz_l = interp_log(&LZ2024_SI_TABLE, m_s);
        let xlzd_l = interp_log(&XLZD_SI_TABLE, m_s);
        let (_, _, s_unit, s_1l) = direct_detection_cross_sections(m_s, 0.0, 0.0, 1.0);
        let y_max = ((lz_l - s_1l).max(0.0) / s_unit).sqrt();
        let s_h = s_unit * (0.005 * 0.005);
        let s_tot = s_h + s_1l;
        coannihilation_window.push(CoannihilationWindowRow {
            m_chi_gev: m_s,
            delta_m_over_m: d_opt,
            delta_m_gev: m_s * d_opt,
            y_eff_max_lz: y_max,
            sigma_si_higgs_y0p005_cm2: s_h,
            sigma_si_total_y0p005_cm2: s_tot,
            lz_margin_factor: lz_l / s_tot,
            xlzd_ratio: s_tot / xlzd_l,
        });
    }

    DarkMatterAudit {
        thermal_doublet_mass_gev: m_thermal,
        thermal_doublet_omega_h2: om_thermal,
        thermal_doublet_delta_m_kin_kev: dm_kin_thermal,
        kinematic_thresholds,
        benchmarks,
        coannihilation_window,
    }
}
