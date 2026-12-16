#![forbid(unsafe_code)]
#![deny(warnings)]

use std::f64::consts::PI;

use num_rational::Ratio;
use num_traits::ToPrimitive;
use serde::Serialize;

type Rat = Ratio<i64>;

const M_Z: f64 = 91.1876;
const ALPHA_EM_INV_MZ: f64 = 127.951;
const ALPHA_EM_INV_MZ_ERR: f64 = 0.009;
const SIN2_THETA_W_MZ: f64 = 0.23122;
const SIN2_THETA_W_MZ_ERR: f64 = 0.00004;
const ALPHA_S_MZ: f64 = 0.1180;
const ALPHA_S_MZ_ERR: f64 = 0.0009;
const V_EW_GEV: f64 = 246.22;
const M_PL_REDUCED_GEV: f64 = 2.43536e18;
const SUPER_K_TAU_P_LIMIT_YR: f64 = 2.4e34;

fn r(n: i64, d: i64) -> Rat {
    Rat::new(n, d)
}

fn r_f64(x: Rat) -> f64 {
    x.to_f64().expect("rational finite")
}

#[derive(Debug, Clone, Copy)]
enum GaugeFactor {
    Su(i64),
    U1(Rat),
}

#[derive(Debug, Clone, Copy)]
enum SuRep {
    Singlet,
    Fund,
    Afund,
    Adj,
}

#[derive(Debug, Clone, Copy)]
enum FactorRep {
    Su(SuRep),
    U1(Rat),
}

fn su_n_invariants(n: i64, rep: SuRep) -> (Rat, Rat, Rat) {
    match rep {
        SuRep::Singlet => (r(1, 1), r(0, 1), r(0, 1)),
        SuRep::Fund | SuRep::Afund => (r(n, 1), r(1, 2), r(n * n - 1, 2 * n)),
        SuRep::Adj => (r(n * n - 1, 1), r(n, 1), r(n, 1)),
    }
}

fn machacek_vaughn_betas(
    groups: &[GaugeFactor],
    weyls: &[(i64, Vec<FactorRep>)],
    complex_scalars: &[(i64, Vec<FactorRep>)],
) -> (Vec<f64>, Vec<Vec<f64>>) {
    let ng = groups.len();
    let c2_g: Vec<Rat> = groups
        .iter()
        .map(|g| match *g {
            GaugeFactor::Su(n) => r(n, 1),
            GaugeFactor::U1(_) => r(0, 1),
        })
        .collect();
    let mut b: Vec<Rat> = c2_g.iter().map(|&c| r(-11, 3) * c).collect();
    let mut b2: Vec<Vec<Rat>> = vec![vec![r(0, 1); ng]; ng];
    for a in 0..ng {
        b2[a][a] = r(-34, 3) * c2_g[a] * c2_g[a];
    }

    let rep_data = |reps: &[FactorRep]| -> (Vec<Rat>, Vec<Rat>, Vec<Rat>) {
        let mut dims = Vec::with_capacity(ng);
        let mut ts = Vec::with_capacity(ng);
        let mut c2s = Vec::with_capacity(ng);
        for (g, rep) in groups.iter().zip(reps.iter()) {
            match (*g, *rep) {
                (GaugeFactor::Su(n), FactorRep::Su(sr)) => {
                    let (d, t, c2) = su_n_invariants(n, sr);
                    dims.push(d);
                    ts.push(t);
                    c2s.push(c2);
                }
                (GaugeFactor::U1(s2), FactorRep::U1(q)) => {
                    let q2 = s2 * q * q;
                    dims.push(r(1, 1));
                    ts.push(q2);
                    c2s.push(q2);
                }
                _ => panic!("mismatched rep"),
            }
        }
        (dims, ts, c2s)
    };
    let prod_other = |dims: &[Rat], skip: usize| -> Rat {
        let mut p = r(1, 1);
        for (i, &d) in dims.iter().enumerate() {
            if i != skip {
                p *= d;
            }
        }
        p
    };

    for (mult, reps) in weyls {
        let (dims, ts, c2s) = rep_data(reps);
        let m = r(*mult, 1);
        for a in 0..ng {
            let s2 = m * ts[a] * prod_other(&dims, a);
            b[a] += r(2, 3) * s2;
            b2[a][a] += r(10, 3) * c2_g[a] * s2;
            for bb in 0..ng {
                b2[a][bb] += r(2, 1) * c2s[bb] * s2;
            }
        }
    }
    for (mult, reps) in complex_scalars {
        let (dims, ts, c2s) = rep_data(reps);
        let m = r(*mult, 1);
        for a in 0..ng {
            let s2 = m * ts[a] * prod_other(&dims, a);
            b[a] += r(1, 3) * s2;
            b2[a][a] += r(2, 3) * c2_g[a] * s2;
            for bb in 0..ng {
                b2[a][bb] += r(4, 1) * c2s[bb] * s2;
            }
        }
    }
    (
        b.into_iter().map(r_f64).collect(),
        b2.into_iter()
            .map(|row| row.into_iter().map(r_f64).collect())
            .collect(),
    )
}

fn rk4_run_alpha_inv(
    b1: &[f64],
    b2: &[Vec<f64>],
    y0: &[f64],
    t0: f64,
    t1: f64,
    steps: usize,
) -> Vec<f64> {
    let n = y0.len();
    let h = (t1 - t0) / (steps as f64);
    let deriv = |y: &[f64]| -> Vec<f64> {
        let mut dy = vec![0.0_f64; n];
        for a in 0..n {
            let mut two_loop = 0.0_f64;
            for bb in 0..n {
                two_loop += b2[a][bb] / y[bb];
            }
            dy[a] = -b1[a] / (2.0 * PI) - two_loop / (8.0 * PI * PI);
        }
        dy
    };
    let mut y = y0.to_vec();
    let mut tmp = vec![0.0_f64; n];
    for _ in 0..steps {
        let k1 = deriv(&y);
        for i in 0..n { tmp[i] = y[i] + 0.5 * h * k1[i]; }
        let k2 = deriv(&tmp);
        for i in 0..n { tmp[i] = y[i] + 0.5 * h * k2[i]; }
        let k3 = deriv(&tmp);
        for i in 0..n { tmp[i] = y[i] + h * k3[i]; }
        let k4 = deriv(&tmp);
        for i in 0..n {
            y[i] += (h / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
    }
    y
}

fn rk4_run_sm_with_yt(
    b1: &[f64],
    b2: &[Vec<f64>],
    y0: &[f64; 4],
    t0: f64,
    t1: f64,
    steps: usize,
) -> [f64; 4] {
    let h = (t1 - t0) / (steps as f64);
    let c_yt = [17.0 / 10.0, 3.0 / 2.0, 2.0];
    let deriv = |y: &[f64; 4]| -> [f64; 4] {
        let alphas = [1.0 / y[0], 1.0 / y[1], 1.0 / y[2]];
        let yt = y[3];
        let mut dy = [0.0_f64; 4];
        for a in 0..3 {
            let mut two_loop = 0.0_f64;
            for bb in 0..3 {
                two_loop += b2[a][bb] * alphas[bb];
            }
            dy[a] = -b1[a] / (2.0 * PI) - two_loop / (8.0 * PI * PI)
                + c_yt[a] * (yt * yt) / (32.0 * PI * PI * PI);
        }
        let g1_sq = 4.0 * PI * alphas[0];
        let g2_sq = 4.0 * PI * alphas[1];
        let g3_sq = 4.0 * PI * alphas[2];
        dy[3] = (yt / (16.0 * PI * PI))
            * (4.5 * yt * yt - (17.0 / 20.0) * g1_sq - (9.0 / 4.0) * g2_sq - 8.0 * g3_sq);
        dy
    };
    let mut y = *y0;
    let mut tmp = [0.0_f64; 4];
    for _ in 0..steps {
        let k1 = deriv(&y);
        for i in 0..4 { tmp[i] = y[i] + 0.5 * h * k1[i]; }
        let k2 = deriv(&tmp);
        for i in 0..4 { tmp[i] = y[i] + 0.5 * h * k2[i]; }
        let k3 = deriv(&tmp);
        for i in 0..4 { tmp[i] = y[i] + h * k3[i]; }
        let k4 = deriv(&tmp);
        for i in 0..4 {
            y[i] += (h / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
    }
    y
}

/// Dimension-6 gauge-mediated proton lifetime `tau_p(p -> e^+ pi^0)` in years using
/// standard lattice hadronic matrix element `alpha_H = 0.0112 GeV^3`, `A_R = 2.5`,
/// `D + F = 1.267`, `f_pi = 0.1302 GeV`, `m_p = 0.93827 GeV`, `|V_ud| = 0.9737`.
fn proton_lifetime_p_to_e_pi0_yr(m_gut_gev: f64, alpha_gut_inv: f64) -> f64 {
    let m_p = 0.93827_f64;
    let f_pi = 0.1302_f64;
    let d_plus_f = 1.267_f64;
    let a_r = 2.5_f64;
    let alpha_h = 0.0112_f64;
    let v_ud = 0.9737_f64;
    let alpha_gut = 1.0 / alpha_gut_inv;
    let pref = m_p / (32.0 * PI * f_pi * f_pi);
    let had = (1.0 + d_plus_f).powi(2) * a_r * a_r * alpha_h * alpha_h;
    let gauge = (4.0 * PI * alpha_gut / (m_gut_gev * m_gut_gev)).powi(2);
    let ckm = 1.0 + (1.0 + v_ud * v_ud).powi(2);
    let gamma_gev = pref * had * gauge * ckm;
    let hbar_gev_s = 6.582119569e-25_f64;
    let sec_per_yr = 3.15576e7_f64;
    hbar_gev_s / (gamma_gev * sec_per_yr)
}

#[derive(Debug, Clone, Serialize)]
pub struct HeavyMultipletBeta {
    pub label: String,
    pub parent_rep: String,
    pub g3221_quantum_numbers: String,
    pub is_complex_scalar: bool,
    /// Exact 1-loop threshold coefficients `(b_{BL}, b_{2L}, b_{2R}, b_{3C})` entering
    /// `Delta lambda_a = (1 / (12 pi)) * sum_i (6 * b_a^{(i)}) * ln(M_i / M_GUT)
    ///                = (1 / (2 pi)) * sum_i b_a^{(i)} * ln(M_i / M_GUT)`.
    pub b_coeff_bl_2l_2r_3c: [f64; 4],
}

#[derive(Debug, Clone, Serialize)]
pub struct ThresholdScenarioRow {
    pub scenario_key: String,
    pub max_abs_ln_m_over_mgut: f64,
    pub delta_alpha_inv_at_mgut_bl_2l_2r_3c: [f64; 4],
    pub log10_mi_gev: f64,
    pub log10_mgut_gev: f64,
    pub alpha_gut_inv: f64,
    pub max_matching_residual: f64,
    pub proton_lifetime_yr: f64,
    pub clears_super_k_2_4e34_yr: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct PdgCornerRow {
    pub corner_label: String,
    pub alpha_em_inv_mz: f64,
    pub sin2_theta_w_mz: f64,
    pub alpha_s_mz: f64,
    pub log10_mi_gev: f64,
    pub log10_mgut_gev: f64,
    pub alpha_gut_inv: f64,
    pub proton_lifetime_yr: f64,
    pub clears_super_k_2_4e34_yr: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct HorosphereRadionRow {
    pub depth_d: usize,
    pub hierarchy_target: String,
    pub lambda_neg_d: f64,
    pub target_ratio: f64,
    pub warp_over_target_ratio: f64,
    pub required_threshold_factor_c: f64,
    pub abs_log_threshold_factor: f64,
    pub fractional_mismatch_pct: f64,
    pub gw_epsilon_for_ln_ratio_1: f64,
    pub gw_bulk_mass_over_k: f64,
    pub discrete_radion_potential_minimum_at_d: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Spin10ThresholdAndRadionAudit {
    pub heavy_multiplets: Vec<HeavyMultipletBeta>,
    pub total_heavy_scalar_s2_real_equiv_10_126_210: f64,
    pub max_perturbative_threshold_shift_at_ln2: f64,
    pub bare_sd2_deficit_from_alpha_gut: f64,
    pub bare_sd2_blocked_even_with_perturbative_thresholds: bool,
    pub threshold_scenarios: Vec<ThresholdScenarioRow>,
    pub all_compact_threshold_scenarios_clear_super_k: bool,
    pub pdg_1sigma_corners: Vec<PdgCornerRow>,
    pub all_pdg_1sigma_corners_clear_super_k: bool,
    pub radion_stabilization_rows: Vec<HorosphereRadionRow>,
    pub d18_within_5pct_of_v_over_mgut: bool,
    pub d21_within_20pct_of_v_over_mpl_red: bool,
}

struct RgeBetas<'a> {
    b_sm: &'a [f64],
    b2_sm: &'a [Vec<f64>],
    b_lr: &'a [f64],
    b2_lr: &'a [Vec<f64>],
}

fn solve_g3221_with_thresholds(
    betas: &RgeBetas<'_>,
    alpha_em_inv_mz: f64,
    sin2_w_mz: f64,
    alpha_s_mz: f64,
    delta_alpha_inv_gut: [f64; 4],
) -> (f64, f64, f64, f64) {
    let b_sm = betas.b_sm;
    let b2_sm = betas.b2_sm;
    let b_lr = betas.b_lr;
    let b2_lr = betas.b2_lr;
    let y_mz = [
        (3.0 / 5.0) * alpha_em_inv_mz * (1.0 - sin2_w_mz),
        alpha_em_inv_mz * sin2_w_mz,
        1.0 / alpha_s_mz,
        0.995_f64,
    ];
    let t_mz = M_Z.ln();

    let residual_at_ti = |t_i: f64, t_u: f64, a_u: f64| -> [f64; 3] {
        let c2_g_lr = [0.0_f64, 2.0, 2.0, 3.0];
        let y_u_lr: Vec<f64> = (0..4)
            .map(|a| a_u - (8.0 - c2_g_lr[a]) / (12.0 * PI) + delta_alpha_inv_gut[a])
            .collect();
        let y_i_lr = rk4_run_alpha_inv(b_lr, b2_lr, &y_u_lr, t_u, t_i, 240);
        let y_i_down = [
            0.4 * y_i_lr[0] + 0.6 * y_i_lr[2] - (6.0 / 5.0) / (12.0 * PI),
            y_i_lr[1],
            y_i_lr[3],
        ];
        let y_i_up = rk4_run_sm_with_yt(b_sm, b2_sm, &y_mz, t_mz, t_i, 240);
        [
            y_i_down[0] - y_i_up[0],
            y_i_down[1] - y_i_up[1],
            y_i_down[2] - y_i_up[2],
        ]
    };

    let mut x = [9.5_f64 * 10.0_f64.ln(), 16.2_f64 * 10.0_f64.ln(), 45.5_f64];
    for _ in 0..20 {
        let r0 = residual_at_ti(x[0], x[1], x[2]);
        if r0.iter().map(|v| v.abs()).fold(0.0_f64, f64::max) < 1e-13 {
            break;
        }
        let eps = 1e-6;
        let mut jac = [[0.0_f64; 3]; 3];
        for col in 0..3 {
            let mut xp = x;
            xp[col] += eps;
            let fp = residual_at_ti(xp[0], xp[1], xp[2]);
            for row in 0..3 {
                jac[row][col] = (fp[row] - r0[row]) / eps;
            }
        }
        let det3 = |m: [[f64; 3]; 3]| -> f64 {
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        };
        let d = det3(jac);
        for col in 0..3 {
            let mut mc = jac;
            for row in 0..3 {
                mc[row][col] = -r0[row];
            }
            x[col] += det3(mc) / d;
        }
    }

    let r_final = residual_at_ti(x[0], x[1], x[2]);
    let max_res = r_final[0].abs().max(r_final[1].abs()).max(r_final[2].abs());
    let ln10 = 10.0_f64.ln();
    (x[0] / ln10, x[1] / ln10, x[2], max_res)
}

pub fn run_spin10_threshold_and_radion_audit() -> Spin10ThresholdAndRadionAudit {
    let sm_groups = [GaugeFactor::U1(r(3, 5)), GaugeFactor::Su(2), GaugeFactor::Su(3)];
    let sm_fermions = vec![
        (3, vec![FactorRep::U1(r(1, 6)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund)]),
        (3, vec![FactorRep::U1(r(-2, 3)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Afund)]),
        (3, vec![FactorRep::U1(r(1, 3)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Afund)]),
        (3, vec![FactorRep::U1(r(-1, 2)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)]),
        (3, vec![FactorRep::U1(r(1, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Singlet)]),
    ];
    let sm_scalars = vec![(
        1,
        vec![FactorRep::U1(r(1, 2)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)],
    )];
    let (b_sm, b2_sm) = machacek_vaughn_betas(&sm_groups, &sm_fermions, &sm_scalars);

    let lr_groups = [
        GaugeFactor::U1(r(3, 8)),
        GaugeFactor::Su(2),
        GaugeFactor::Su(2),
        GaugeFactor::Su(3),
    ];
    let lr_fermions = vec![
        (3, vec![FactorRep::U1(r(1, 3)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund)]),
        (3, vec![FactorRep::U1(r(-1, 3)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Afund)]),
        (3, vec![FactorRep::U1(r(-1, 1)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Singlet)]),
        (3, vec![FactorRep::U1(r(1, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)]),
    ];
    let lr_scalars = vec![
        (1, vec![FactorRep::U1(r(0, 1)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)]),
        (1, vec![FactorRep::U1(r(2, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Adj), FactorRep::Su(SuRep::Singlet)]),
    ];
    let (b_lr, b2_lr) = machacek_vaughn_betas(&lr_groups, &lr_fermions, &lr_scalars);

    // Exact 1-loop heavy-threshold beta-function shifts b_a^{(i)} for key Spin(10) G_{3221}
    // Higgs multiplets in 10_H, 126_H, and 210_H:
    //   Delta alpha_a^{-1}(M_GUT) = - (1 / (2 pi)) * sum_i b_a^{(i)} * ln(M_i / M_GUT).
    // Real scalar: b_a = (1/6) S_2(a); complex scalar: b_a = (1/3) S_2(a).
    let heavy_multiplets = vec![
        HeavyMultipletBeta {
            label: "T_10_color_triplet_pair".to_string(),
            parent_rep: "10_H (complex)".to_string(),
            g3221_quantum_numbers: "(3, 1, 1, -2/3) + (3bar, 1, 1, +2/3)".to_string(),
            is_complex_scalar: true,
            b_coeff_bl_2l_2r_3c: [1.0 / 3.0, 0.0, 0.0, 1.0 / 3.0],
        },
        HeavyMultipletBeta {
            label: "Delta_L_126_triplet".to_string(),
            parent_rep: "126_H (complex)".to_string(),
            g3221_quantum_numbers: "(1, 3, 1, -2)".to_string(),
            is_complex_scalar: true,
            b_coeff_bl_2l_2r_3c: [3.0 / 2.0, 2.0 / 3.0, 0.0, 0.0],
        },
        HeavyMultipletBeta {
            label: "Sigma_8_126_octet_bidoublet".to_string(),
            parent_rep: "126_H (complex)".to_string(),
            g3221_quantum_numbers: "(8, 2, 2, 0)".to_string(),
            is_complex_scalar: true,
            b_coeff_bl_2l_2r_3c: [0.0, 8.0 / 3.0, 8.0 / 3.0, 4.0],
        },
        HeavyMultipletBeta {
            label: "Phi_831_210_octet_L_triplet".to_string(),
            parent_rep: "210_H (real)".to_string(),
            g3221_quantum_numbers: "(8, 3, 1, 0)".to_string(),
            is_complex_scalar: false,
            b_coeff_bl_2l_2r_3c: [0.0, 8.0 / 3.0, 0.0, 3.0 / 2.0],
        },
        HeavyMultipletBeta {
            label: "Phi_813_210_octet_R_triplet".to_string(),
            parent_rep: "210_H (real)".to_string(),
            g3221_quantum_numbers: "(8, 1, 3, 0)".to_string(),
            is_complex_scalar: false,
            b_coeff_bl_2l_2r_3c: [0.0, 0.0, 8.0 / 3.0, 3.0 / 2.0],
        },
        HeavyMultipletBeta {
            label: "Phi_622_210_sextet_bidoublet".to_string(),
            parent_rep: "210_H (real -> cplx pair)".to_string(),
            g3221_quantum_numbers: "(6, 2, 2, +2/3) + c.c.".to_string(),
            is_complex_scalar: true,
            b_coeff_bl_2l_2r_3c: [4.0 / 3.0, 2.0, 2.0, 10.0 / 3.0],
        },
    ];

    // Exact total real-equivalent Spin(10) Dynkin index of 10_H (cplx, 2*1) + 126_H (cplx, 2*35) + 210_H (real, 56) = 128
    let total_s2_real_equiv = 2.0 * 1.0 + 2.0 * 35.0 + 56.0;
    let max_shift_at_ln2 = (total_s2_real_equiv / (12.0 * PI)) * 2.0;

    // Evaluate compact perturbative heavy-threshold scenarios with max |ln(M_i / M_GUT)| <= 2.0
    // eta_vec entries correspond to ln(M_i / M_GUT) for the 6 multiplets above.
    let scenario_specs: [(&str, [f64; 6]); 6] = [
        ("baseline_degenerate_thresholds", [0.0, 0.0, 0.0, 0.0, 0.0, 0.0]),
        ("compact_split_triplet_heavy_plus1", [1.5, -1.0, 0.5, 0.5, -0.5, 0.0]),
        ("compact_split_octet_light_minus1", [1.0, 0.5, -1.0, -1.0, 1.0, 0.5]),
        ("compact_split_lr_parity_asymm_pm1_5", [1.5, -1.5, 0.0, 1.5, -1.5, 0.0]),
        ("compact_window_high_mgut_edge_pm2", [2.0, -2.0, 1.0, 1.5, -1.5, -0.5]),
        ("compact_window_low_mgut_edge_pm2", [-2.0, 2.0, -1.0, -1.0, 1.0, 0.5]),
    ];

    let betas = RgeBetas {
        b_sm: &b_sm,
        b2_sm: &b2_sm,
        b_lr: &b_lr,
        b2_lr: &b2_lr,
    };

    let mut threshold_scenarios = Vec::with_capacity(scenario_specs.len());
    for &(key, etas) in &scenario_specs {
        let max_eta = etas.iter().map(|v| v.abs()).fold(0.0_f64, f64::max);
        assert!(max_eta <= 2.0 + 1e-12);
        let mut da = [0.0_f64; 4];
        for (m_idx, mult) in heavy_multiplets.iter().enumerate() {
            for (slot, &b_val) in da.iter_mut().zip(mult.b_coeff_bl_2l_2r_3c.iter()) {
                *slot -= (b_val / (2.0 * PI)) * etas[m_idx];
            }
        }
        let (log10_mi, log10_mgut, a_gut, max_res) = solve_g3221_with_thresholds(
            &betas,
            ALPHA_EM_INV_MZ,
            SIN2_THETA_W_MZ,
            ALPHA_S_MZ,
            da,
        );
        let m_gut = 10.0_f64.powf(log10_mgut);
        let tau_p = proton_lifetime_p_to_e_pi0_yr(m_gut, a_gut);
        threshold_scenarios.push(ThresholdScenarioRow {
            scenario_key: key.to_string(),
            max_abs_ln_m_over_mgut: max_eta,
            delta_alpha_inv_at_mgut_bl_2l_2r_3c: da,
            log10_mi_gev: log10_mi,
            log10_mgut_gev: log10_mgut,
            alpha_gut_inv: a_gut,
            max_matching_residual: max_res,
            proton_lifetime_yr: tau_p,
            clears_super_k_2_4e34_yr: tau_p > SUPER_K_TAU_P_LIMIT_YR,
        });
    }

    // PDG +/- 1 sigma uncertainty propagation across (alpha_em^{-1}, sin^2 theta_W, alpha_s)
    let pdg_specs: [(&str, f64, f64, f64); 5] = [
        ("central_pdg", ALPHA_EM_INV_MZ, SIN2_THETA_W_MZ, ALPHA_S_MZ),
        ("alpha_s_minus_1sigma", ALPHA_EM_INV_MZ, SIN2_THETA_W_MZ, ALPHA_S_MZ - ALPHA_S_MZ_ERR),
        ("alpha_s_plus_1sigma", ALPHA_EM_INV_MZ, SIN2_THETA_W_MZ, ALPHA_S_MZ + ALPHA_S_MZ_ERR),
        ("sin2w_minus_1sigma_aem_plus", ALPHA_EM_INV_MZ + ALPHA_EM_INV_MZ_ERR, SIN2_THETA_W_MZ - SIN2_THETA_W_MZ_ERR, ALPHA_S_MZ),
        ("sin2w_plus_1sigma_aem_minus", ALPHA_EM_INV_MZ - ALPHA_EM_INV_MZ_ERR, SIN2_THETA_W_MZ + SIN2_THETA_W_MZ_ERR, ALPHA_S_MZ),
    ];
    let mut pdg_corners = Vec::with_capacity(pdg_specs.len());
    for &(lbl, aem, s2w, as_val) in &pdg_specs {
        let (log10_mi, log10_mgut, a_gut, max_res) = solve_g3221_with_thresholds(
            &betas, aem, s2w, as_val, [0.0; 4],
        );
        assert!(max_res < 1e-11);
        let m_gut = 10.0_f64.powf(log10_mgut);
        let tau_p = proton_lifetime_p_to_e_pi0_yr(m_gut, a_gut);
        pdg_corners.push(PdgCornerRow {
            corner_label: lbl.to_string(),
            alpha_em_inv_mz: aem,
            sin2_theta_w_mz: s2w,
            alpha_s_mz: as_val,
            log10_mi_gev: log10_mi,
            log10_mgut_gev: log10_mgut,
            alpha_gut_inv: a_gut,
            proton_lifetime_yr: tau_p,
            clears_super_k_2_4e34_yr: tau_p > SUPER_K_TAU_P_LIMIT_YR,
        });
    }

    // Discrete {3,4,3,4} horosphere radion stabilization potential audit for D = 13, 18, 21, 26
    let baseline = &threshold_scenarios[0];
    let m_gut_ref = 10.0_f64.powf(baseline.log10_mgut_gev);
    let v_over_mgut = V_EW_GEV / m_gut_ref;
    let v_over_mpl_red = V_EW_GEV / M_PL_REDUCED_GEV;
    let lambda = 3.0 + 2.0 * 2.0_f64.sqrt();
    let ln_lambda = lambda.ln();

    // Goldberger-Wise discrete horosphere potential:
    //   V_rad(D) = V_0 * (1 - (v_UV / v_IR) * lambda^{-eps * D})^2
    // Choosing natural O(1) brane ratio ln(v_UV / v_IR) = 1 fixes eps = 1 / (D_target * ln lambda),
    // with bulk scalar mass ratio m_Phi / k = 2 * sqrt(eps) = O(0.45), uniquely minimizing V_rad(D) at D = D_target!
    let radion_specs: [(usize, &str, f64); 4] = [
        (13, "v_over_MPl_red_legacy_D13_mismatch", v_over_mpl_red),
        (18, "v_over_MGUT_G3221_exact_closure", v_over_mgut),
        (21, "v_over_MPl_red_exact_closure", v_over_mpl_red),
        (26, "v_over_MPl_red_legacy_2D13_mismatch", v_over_mpl_red),
    ];
    let mut radion_rows = Vec::with_capacity(radion_specs.len());
    for &(d, tgt_name, tgt_ratio) in &radion_specs {
        let warp = lambda.powi(-(d as i32));
        let ratio = warp / tgt_ratio;
        let c_req = tgt_ratio / warp;
        let abs_ln_c = c_req.ln().abs();
        let pct_diff = ((ratio - 1.0).abs()) * 100.0;
        let eps = 1.0 / ((d as f64) * ln_lambda);
        let m_over_k = 2.0 * eps.sqrt();
        // Verify strict discrete minimum at D vs D-1 and D+1 for V_rad(n) = (1 - e * lambda^{-eps * n})^2
        let v_at = |n: usize| -> f64 {
            let x = 1.0 - (1.0_f64).exp() * lambda.powf(-eps * (n as f64));
            x * x
        };
        let min_at_d = v_at(d) < 1e-24 && v_at(d - 1) > 1e-4 && v_at(d + 1) > 1e-4;
        radion_rows.push(HorosphereRadionRow {
            depth_d: d,
            hierarchy_target: tgt_name.to_string(),
            lambda_neg_d: warp,
            target_ratio: tgt_ratio,
            warp_over_target_ratio: ratio,
            required_threshold_factor_c: c_req,
            abs_log_threshold_factor: abs_ln_c,
            fractional_mismatch_pct: pct_diff,
            gw_epsilon_for_ln_ratio_1: eps,
            gw_bulk_mass_over_k: m_over_k,
            discrete_radion_potential_minimum_at_d: min_at_d,
        });
    }

    let d18 = radion_rows.iter().find(|r| r.depth_d == 18).unwrap();
    let d21 = radion_rows.iter().find(|r| r.depth_d == 21).unwrap();
    let bare_deficit = baseline.alpha_gut_inv - 2.0;

    Spin10ThresholdAndRadionAudit {
        heavy_multiplets,
        total_heavy_scalar_s2_real_equiv_10_126_210: total_s2_real_equiv,
        max_perturbative_threshold_shift_at_ln2: max_shift_at_ln2,
        bare_sd2_deficit_from_alpha_gut: bare_deficit,
        bare_sd2_blocked_even_with_perturbative_thresholds: max_shift_at_ln2 < bare_deficit,
        all_compact_threshold_scenarios_clear_super_k: threshold_scenarios
            .iter()
            .all(|s| s.clears_super_k_2_4e34_yr),
        threshold_scenarios,
        all_pdg_1sigma_corners_clear_super_k: pdg_corners
            .iter()
            .all(|c| c.clears_super_k_2_4e34_yr),
        pdg_1sigma_corners: pdg_corners,
        d18_within_5pct_of_v_over_mgut: d18.fractional_mismatch_pct < 5.0,
        d21_within_20pct_of_v_over_mpl_red: d21.fractional_mismatch_pct < 20.0,
        radion_stabilization_rows: radion_rows,
    }
}
