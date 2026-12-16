#![forbid(unsafe_code)]
#![deny(warnings)]

use std::f64::consts::PI;

use num_rational::Ratio;
use num_traits::ToPrimitive;
use serde::Serialize;

type Rat = Ratio<i64>;

const M_Z: f64 = 91.1876;
const ALPHA_EM_INV_MZ: f64 = 127.951;
const SIN2_THETA_W_MZ: f64 = 0.23122;
const ALPHA_S_MZ: f64 = 0.1180;
const V_EW_GEV: f64 = 246.22;
const M_PL_REDUCED_GEV: f64 = 2.43536e18;
const M_PL_FULL_GEV: f64 = 1.22089e19;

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
    real_scalars: &[(i64, Vec<FactorRep>)],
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
    for (mult, reps) in real_scalars {
        let (dims, ts, c2s) = rep_data(reps);
        let m = r(*mult, 1);
        for a in 0..ng {
            let s2 = m * ts[a] * prod_other(&dims, a);
            b[a] += r(1, 6) * s2;
            b2[a][a] += r(1, 3) * c2_g[a] * s2;
            for bb in 0..ng {
                b2[a][bb] += r(2, 1) * c2s[bb] * s2;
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
        // d(alpha_a^{-1})/dt = -b_a / (2 pi) - sum_b b2_{ab} / (8 pi^2 * alpha_b^{-1})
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
        for i in 0..n {
            tmp[i] = y[i] + 0.5 * h * k1[i];
        }
        let k2 = deriv(&tmp);
        for i in 0..n {
            tmp[i] = y[i] + 0.5 * h * k2[i];
        }
        let k3 = deriv(&tmp);
        for i in 0..n {
            tmp[i] = y[i] + h * k3[i];
        }
        let k4 = deriv(&tmp);
        for i in 0..n {
            y[i] += (h / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
    }
    y
}

#[derive(Debug, Clone, Serialize)]
pub struct TrajectoryPoint {
    pub log10_mu_gev: f64,
    pub alpha1_inv: f64,
    pub alpha2_inv: f64,
    pub alpha3_inv: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TwoLoopUnificationFit {
    pub chain_key: String,
    pub log10_mi_gev: f64,
    pub log10_mgut_gev: f64,
    pub alpha_gut_inv: f64,
    pub max_matching_residual: f64,
    pub required_delta_alpha_gut_inv_from_sd2: f64,
    pub required_uv_screening_slope_b_uv: f64,
    pub bare_sd2_predicted_alpha_em_inv_1loop: f64,
    pub bare_sd2_predicted_alpha_s_inv_1loop: f64,
    pub bare_sd2_qcd_landau_log10_gev: f64,
    pub rk4_trajectory_points: Vec<TrajectoryPoint>,
}

#[derive(Debug, Clone, Serialize)]
pub struct RadionDepthAuditRow {
    pub depth_d: usize,
    pub label: String,
    pub lambda_neg_d: f64,
    pub ratio_to_v_over_mpl_reduced: f64,
    pub ratio_to_v_over_mpl_full: f64,
    pub implied_scale_from_mpl_reduced_gev: f64,
    pub ratio_to_v_over_mgut_g3221: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct UvCouplingHierarchyAudit {
    pub exp_alpha_em_inv_mz: f64,
    pub exp_sin2_theta_w_mz: f64,
    pub exp_alpha_s_mz: f64,
    pub exp_v_over_mpl_reduced: f64,
    pub exp_v_over_mpl_full: f64,
    pub d4_villain_self_dual_alpha_inv: f64,
    pub coxeter_3434_step_multiplier_lambda: f64,
    pub exact_continuous_depth_for_v_over_mpl_reduced: f64,
    pub exact_continuous_depth_for_v_over_mpl_full: f64,
    pub exact_continuous_depth_for_v_over_mgut: f64,
    pub exact_continuous_depth_for_mi_over_mpl_reduced: f64,
    pub unification_fits: Vec<TwoLoopUnificationFit>,
    pub radion_depth_rows: Vec<RadionDepthAuditRow>,
    pub zero_free_knob_bare_sd2_matches_mz: bool,
    pub zero_free_knob_d13_or_2d13_matches_v_over_mpl: bool,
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
        for i in 0..4 {
            tmp[i] = y[i] + 0.5 * h * k1[i];
        }
        let k2 = deriv(&tmp);
        for i in 0..4 {
            tmp[i] = y[i] + 0.5 * h * k2[i];
        }
        let k3 = deriv(&tmp);
        for i in 0..4 {
            tmp[i] = y[i] + h * k3[i];
        }
        let k4 = deriv(&tmp);
        for i in 0..4 {
            y[i] += (h / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
    }
    y
}

fn solve_g3221_two_loop(cplx_10: bool) -> TwoLoopUnificationFit {
    // Standard Model 2-loop betas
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
    let (b_sm, b2_sm) = machacek_vaughn_betas(&sm_groups, &sm_fermions, &sm_scalars, &[]);

    // G_3221 broken D-parity: U(1)_{B-L}(3/8) x SU(2)_L x SU(2)_R x SU(3)_C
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
    let (b_lr, b2_lr) = if cplx_10 {
        machacek_vaughn_betas(
            &lr_groups,
            &lr_fermions,
            &[
                (1, vec![FactorRep::U1(r(0, 1)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)]),
                (1, vec![FactorRep::U1(r(2, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Adj), FactorRep::Su(SuRep::Singlet)]),
            ],
            &[],
        )
    } else {
        machacek_vaughn_betas(
            &lr_groups,
            &lr_fermions,
            &[(1, vec![FactorRep::U1(r(2, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Adj), FactorRep::Su(SuRep::Singlet)])],
            &[(1, vec![FactorRep::U1(r(0, 1)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)])],
        )
    };

    let y_mz = [
        (3.0 / 5.0) * ALPHA_EM_INV_MZ * (1.0 - SIN2_THETA_W_MZ),
        ALPHA_EM_INV_MZ * SIN2_THETA_W_MZ,
        1.0 / ALPHA_S_MZ,
        0.995_f64,
    ];
    let t_mz = M_Z.ln();

    // Exact 2-loop bidirectional shooting residual at t_I:
    // Shoot UP from M_Z with SM 2-loop (including top Yukawa y_t(M_Z) = 0.995) to t_I,
    // and shoot DOWN from (t_U, alpha_U^{-1}) with Weinberg-Hall MSbar matching - (C2_GUT - C2_a)/(12 pi)
    // across G_3221 to t_I, matching into SM!
    let residual_at_ti = |t_i: f64, t_u: f64, a_u: f64| -> [f64; 3] {
        let c2_g_lr = [0.0_f64, 2.0, 2.0, 3.0];
        let y_u_lr: Vec<f64> = c2_g_lr
            .iter()
            .map(|&c2| a_u - (8.0 - c2) / (12.0 * PI))
            .collect();
        let y_i_lr = rk4_run_alpha_inv(&b_lr, &b2_lr, &y_u_lr, t_u, t_i, 240);
        let y_i_down = [
            0.4 * y_i_lr[0] + 0.6 * y_i_lr[2] - (6.0 / 5.0) / (12.0 * PI),
            y_i_lr[1],
            y_i_lr[3],
        ];
        let y_i_up = rk4_run_sm_with_yt(&b_sm, &b2_sm, &y_mz, t_mz, t_i, 240);
        [
            y_i_down[0] - y_i_up[0],
            y_i_down[1] - y_i_up[1],
            y_i_down[2] - y_i_up[2],
        ]
    };

    // 3D Newton-Raphson on x = (t_I, t_U, a_U)
    let mut x = [9.5_f64 * 10.0_f64.ln(), 16.2_f64 * 10.0_f64.ln(), 45.5_f64];
    for _ in 0..18 {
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

    let log10_mi = x[0] / 10.0_f64.ln();
    let log10_mu = x[1] / 10.0_f64.ln();
    let a_gut = x[2];

    // Zero-free-knob bare D_4 Villain self-dual audit (alpha_sd^{-1} = 2.0):
    let delta_a = a_gut - 2.0;
    let t_mpl = M_PL_REDUCED_GEV.ln();
    let b_uv_req = 2.0 * PI * delta_a / (t_mpl - x[1]);

    // 1-loop exact linear shift from setting alpha_GUT^{-1} = 2.0 instead of a_gut:
    // alpha_em^{-1}(M_Z) shifts by -(8/3) * delta_a; alpha_s^{-1}(M_Z) shifts by -delta_a
    let pred_a_em_1loop = ALPHA_EM_INV_MZ - (8.0 / 3.0) * delta_a;
    let pred_a_s_inv_1loop = (1.0 / ALPHA_S_MZ) - delta_a;
    // Scale where 1-loop alpha_3^{-1}(mu) hits zero starting from 2.0 at M_GUT (b_3 = -7 in G_3221 and SM):
    // 0 = 2.0 - (-7)/(2 pi) * (t_U - t_Landau) => t_U - t_Landau = 4 pi / 7
    let t_landau = x[1] - (4.0 * PI / 7.0);
    let log10_landau = t_landau / 10.0_f64.ln();

    // Export exact 2-loop RK4 trajectory from log10(M_Z) = 1.960 through M_I to M_GUT
    let ln10 = 10.0_f64.ln();
    let mut rk4_trajectory_points = Vec::new();
    let sm_log10_grid = [M_Z.log10(), 4.0, 6.0, 8.0, log10_mi];
    for &lm in &sm_log10_grid {
        let t = lm * ln10;
        let y = if (t - t_mz).abs() < 1e-12 {
            y_mz
        } else {
            rk4_run_sm_with_yt(&b_sm, &b2_sm, &y_mz, t_mz, t, 240)
        };
        rk4_trajectory_points.push(TrajectoryPoint {
            log10_mu_gev: lm,
            alpha1_inv: y[0],
            alpha2_inv: y[1],
            alpha3_inv: y[2],
        });
    }
    let c2_g_lr = [0.0_f64, 2.0, 2.0, 3.0];
    let y_u_lr: Vec<f64> = c2_g_lr
        .iter()
        .map(|&c2| a_gut - (8.0 - c2) / (12.0 * PI))
        .collect();
    let lr_log10_grid = [11.5, 13.5, 15.0, log10_mu];
    for &lm in &lr_log10_grid {
        let t = lm * ln10;
        let y_lr = if (t - x[1]).abs() < 1e-12 {
            y_u_lr.clone()
        } else {
            rk4_run_alpha_inv(&b_lr, &b2_lr, &y_u_lr, x[1], t, 240)
        };
        rk4_trajectory_points.push(TrajectoryPoint {
            log10_mu_gev: lm,
            alpha1_inv: 0.4 * y_lr[0] + 0.6 * y_lr[2],
            alpha2_inv: y_lr[1],
            alpha3_inv: y_lr[3],
        });
    }

    TwoLoopUnificationFit {
        chain_key: if cplx_10 {
            "G_3221_126_cplx10".to_string()
        } else {
            "G_3221_126_real10".to_string()
        },
        log10_mi_gev: log10_mi,
        log10_mgut_gev: log10_mu,
        alpha_gut_inv: a_gut,
        max_matching_residual: max_res,
        required_delta_alpha_gut_inv_from_sd2: delta_a,
        required_uv_screening_slope_b_uv: b_uv_req,
        bare_sd2_predicted_alpha_em_inv_1loop: pred_a_em_1loop,
        bare_sd2_predicted_alpha_s_inv_1loop: pred_a_s_inv_1loop,
        bare_sd2_qcd_landau_log10_gev: log10_landau,
        rk4_trajectory_points,
    }
}

pub fn run_uv_coupling_hierarchy_audit() -> UvCouplingHierarchyAudit {
    let fit_cplx = solve_g3221_two_loop(true);
    let fit_real = solve_g3221_two_loop(false);

    let lambda = 3.0 + 2.0 * 2.0_f64.sqrt(); // (1 + sqrt(2))^2 = e^{2 arsinh(1)}
    let v_over_mpl_red = V_EW_GEV / M_PL_REDUCED_GEV;
    let v_over_mpl_full = V_EW_GEV / M_PL_FULL_GEV;
    let m_gut_ref = 10.0_f64.powf(fit_cplx.log10_mgut_gev);
    let m_i_ref = 10.0_f64.powf(fit_cplx.log10_mi_gev);
    let v_over_mgut = V_EW_GEV / m_gut_ref;

    let d_v_red = -v_over_mpl_red.ln() / lambda.ln();
    let d_v_full = -v_over_mpl_full.ln() / lambda.ln();
    let d_v_gut = -v_over_mgut.ln() / lambda.ln();
    let d_mi_red = -(m_i_ref / M_PL_REDUCED_GEV).ln() / lambda.ln();

    let depths: [(usize, &str); 5] = [
        (13, "radion_D_star_13"),
        (18, "nearest_integer_to_v_over_MGUT"),
        (20, "bracket_below_v_over_MPl_red"),
        (21, "nearest_integer_to_v_over_MPl_red"),
        (26, "warped_2_D_star_26"),
    ];
    let radion_depth_rows: Vec<RadionDepthAuditRow> = depths
        .iter()
        .map(|&(d, lbl)| {
            let val = lambda.powi(-(d as i32));
            RadionDepthAuditRow {
                depth_d: d,
                label: lbl.to_string(),
                lambda_neg_d: val,
                ratio_to_v_over_mpl_reduced: val / v_over_mpl_red,
                ratio_to_v_over_mpl_full: val / v_over_mpl_full,
                implied_scale_from_mpl_reduced_gev: M_PL_REDUCED_GEV * val,
                ratio_to_v_over_mgut_g3221: val / v_over_mgut,
            }
        })
        .collect();

    UvCouplingHierarchyAudit {
        exp_alpha_em_inv_mz: ALPHA_EM_INV_MZ,
        exp_sin2_theta_w_mz: SIN2_THETA_W_MZ,
        exp_alpha_s_mz: ALPHA_S_MZ,
        exp_v_over_mpl_reduced: v_over_mpl_red,
        exp_v_over_mpl_full: v_over_mpl_full,
        d4_villain_self_dual_alpha_inv: 2.0,
        coxeter_3434_step_multiplier_lambda: lambda,
        exact_continuous_depth_for_v_over_mpl_reduced: d_v_red,
        exact_continuous_depth_for_v_over_mpl_full: d_v_full,
        exact_continuous_depth_for_v_over_mgut: d_v_gut,
        exact_continuous_depth_for_mi_over_mpl_reduced: d_mi_red,
        unification_fits: vec![fit_cplx, fit_real],
        radion_depth_rows,
        zero_free_knob_bare_sd2_matches_mz: false,
        zero_free_knob_d13_or_2d13_matches_v_over_mpl: false,
    }
}
