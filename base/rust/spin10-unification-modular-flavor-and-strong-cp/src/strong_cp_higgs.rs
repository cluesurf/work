#![forbid(unsafe_code)]
#![deny(warnings)]

use num_complex::Complex64;
use serde::Serialize;

pub const NEDM_THETA_LIMIT: f64 = 1.0e-10;

pub fn pv_loop_i1(x: f64) -> f64 {
    if (x - 1.0).abs() < 1e-7 {
        let d = x - 1.0;
        0.5 - d / 6.0 + (d * d) / 12.0 - (d * d * d) / 20.0
    } else {
        (1.0 - x + x * x.ln()) / ((1.0 - x) * (1.0 - x))
    }
}

fn mat_mul_dyn(a: &[Vec<Complex64>], b: &[Vec<Complex64>]) -> Vec<Vec<Complex64>> {
    let m = a.len();
    let k = b.len();
    let n = b[0].len();
    let mut out = vec![vec![Complex64::new(0.0, 0.0); n]; m];
    for i in 0..m {
        for j in 0..n {
            let mut s = Complex64::new(0.0, 0.0);
            for p in 0..k {
                s += a[i][p] * b[p][j];
            }
            out[i][j] = s;
        }
    }
    out
}

fn mat_dag_dyn(a: &[Vec<Complex64>]) -> Vec<Vec<Complex64>> {
    let m = a.len();
    let n = a[0].len();
    let mut out = vec![vec![Complex64::new(0.0, 0.0); m]; n];
    for i in 0..m {
        for j in 0..n {
            out[j][i] = a[i][j].conj();
        }
    }
    out
}

fn det_nxn(m: &[Vec<Complex64>]) -> Complex64 {
    let n = m.len();
    let mut a = m.to_vec();
    let mut det = Complex64::new(1.0, 0.0);
    for col in 0..n {
        let mut piv = col;
        for row in (col + 1)..n {
            if a[row][col].norm() > a[piv][col].norm() {
                piv = row;
            }
        }
        if a[piv][col].norm() < 1e-30 {
            return Complex64::new(0.0, 0.0);
        }
        if piv != col {
            a.swap(col, piv);
            det = -det;
        }
        det *= a[col][col];
        for row in (col + 1)..n {
            let fac = a[row][col] / a[col][col];
            let piv_row = a[col].clone();
            for (cell, &val) in a[row].iter_mut().zip(piv_row.iter()).skip(col) {
                *cell -= fac * val;
            }
        }
    }
    det
}

fn inv_nxn(m: &[Vec<Complex64>]) -> Vec<Vec<Complex64>> {
    let n = m.len();
    let mut a = vec![vec![Complex64::new(0.0, 0.0); 2 * n]; n];
    for i in 0..n {
        for j in 0..n {
            a[i][j] = m[i][j];
        }
        a[i][n + i] = Complex64::new(1.0, 0.0);
    }
    for col in 0..n {
        let mut piv = col;
        for row in (col + 1)..n {
            if a[row][col].norm() > a[piv][col].norm() {
                piv = row;
            }
        }
        a.swap(col, piv);
        let div = a[col][col];
        for cell in &mut a[col] {
            *cell /= div;
        }
        let piv_row = a[col].clone();
        for (row, r_vec) in a.iter_mut().enumerate() {
            if row != col {
                let fac = r_vec[col];
                for (cell, &val) in r_vec.iter_mut().zip(piv_row.iter()) {
                    *cell -= fac * val;
                }
            }
        }
    }
    let mut out = vec![vec![Complex64::new(0.0, 0.0); n]; n];
    for i in 0..n {
        for j in 0..n {
            out[i][j] = a[i][n + j];
        }
    }
    out
}

pub fn buttazzo_inputs_at_mt(mt_pole: f64, mh_pole: f64, alpha_s_mz: f64) -> [f64; 6] {
    let dmt = mt_pole - 173.10;
    let dmh = mh_pole - 125.09;
    let das = (alpha_s_mz - 0.1184) / 0.0007;
    let g_p = 0.35830 + 0.00011 * dmt;
    let g_2 = 0.64779 + 0.00004 * dmt;
    let g_3 = 1.1666 + 0.00314 * das - 0.00046 * dmt;
    let y_t = 0.93690 + 0.00556 * dmt - 0.00042 * das;
    let lam = 0.12604 + 0.00206 * dmh - 0.00004 * dmt;
    let y_b = 0.0165;
    [g_p, g_2, g_3, y_t, y_b, lam]
}

fn sm_higgs_2loop_deriv(y: &[f64; 6]) -> [f64; 6] {
    let [g1, g2, g3, yt, yb, lam] = *y;
    let (g1_2, g2_2, g3_2) = (g1 * g1, g2 * g2, g3 * g3);
    let (g1_4, g2_4, g3_4) = (g1_2 * g1_2, g2_2 * g2_2, g3_2 * g3_2);
    let (g1_6, g2_6) = (g1_4 * g1_2, g2_4 * g2_2);
    let (yt2, yt4, yt6) = (yt * yt, yt.powi(4), yt.powi(6));
    let (yb2, yb4) = (yb * yb, yb.powi(4));
    let (lam2, lam3) = (lam * lam, lam.powi(3));
    let pi = std::f64::consts::PI;
    let k1 = 1.0 / (16.0 * pi * pi);
    let k2 = k1 * k1;

    let dg1 = k1 * (41.0 / 6.0) * g1.powi(3)
        + k2 * g1.powi(3)
            * ((199.0 / 18.0) * g1_2
                + (9.0 / 2.0) * g2_2
                + (44.0 / 3.0) * g3_2
                - (17.0 / 6.0) * yt2
                - (5.0 / 6.0) * yb2);
    let dg2 = k1 * (-19.0 / 6.0) * g2.powi(3)
        + k2 * g2.powi(3)
            * ((3.0 / 2.0) * g1_2
                + (35.0 / 6.0) * g2_2
                + 12.0 * g3_2
                - (3.0 / 2.0) * yt2
                - (3.0 / 2.0) * yb2);
    let dg3 = k1 * (-7.0) * g3.powi(3)
        + k2 * g3.powi(3)
            * ((11.0 / 6.0) * g1_2
                + (9.0 / 2.0) * g2_2
                - 26.0 * g3_2
                - 2.0 * yt2
                - 2.0 * yb2);

    let dyt_1 =
        yt * (4.5 * yt2 + 1.5 * yb2 - (17.0 / 12.0) * g1_2 - (9.0 / 4.0) * g2_2 - 8.0 * g3_2);
    let dyt_2 = yt
        * (-12.0 * yt4
            + 6.0 * lam2
            - 12.0 * lam * yt2
            + yt2 * ((131.0 / 16.0) * g1_2 + (225.0 / 16.0) * g2_2 + 36.0 * g3_2)
            + (1187.0 / 216.0) * g1_4
            - (3.0 / 4.0) * g1_2 * g2_2
            + (19.0 / 9.0) * g1_2 * g3_2
            - (23.0 / 4.0) * g2_4
            + 9.0 * g2_2 * g3_2
            - 108.0 * g3_4);
    let dyt = k1 * dyt_1 + k2 * dyt_2;

    let dyb = k1
        * yb
        * (4.5 * yb2 + 1.5 * yt2 - (5.0 / 12.0) * g1_2 - (9.0 / 4.0) * g2_2 - 8.0 * g3_2);

    let dlam_1 = 24.0 * lam2 - 6.0 * yt4 - 6.0 * yb4
        + (3.0 / 8.0) * (2.0 * g2_4 + (g2_2 + g1_2).powi(2))
        + lam * (-9.0 * g2_2 - 3.0 * g1_2 + 12.0 * yt2 + 12.0 * yb2);
    let dlam_2 = -312.0 * lam3 + 36.0 * lam2 * (g1_2 + 3.0 * g2_2)
        - lam * ((629.0 / 24.0) * g1_4 - (39.0 / 4.0) * g1_2 * g2_2 + (73.0 / 8.0) * g2_4)
        + (305.0 / 16.0) * g2_6
        - (289.0 / 48.0) * g2_4 * g1_2
        - (559.0 / 48.0) * g2_2 * g1_4
        - (379.0 / 48.0) * g1_6
        - 32.0 * g3_2 * yt4
        - (8.0 / 3.0) * g1_2 * yt4
        - (9.0 / 4.0) * g2_4 * yt2
        + lam * yt2 * ((85.0 / 6.0) * g1_2 + (45.0 / 2.0) * g2_2 + 80.0 * g3_2)
        + yt2 * (-(19.0 / 4.0) * g1_4 + (21.0 / 2.0) * g1_2 * g2_2)
        - 144.0 * lam2 * yt2
        - 3.0 * lam * yt4
        + 30.0 * yt6;
    let dlam = k1 * dlam_1 + k2 * dlam_2;

    [dg1, dg2, dg3, dyt, dyb, dlam]
}

#[derive(Debug, Clone, Serialize)]
pub struct HiggsRunResult {
    pub label: String,
    pub mt_pole: f64,
    pub mh_pole: f64,
    pub alpha_s_mz: f64,
    pub log10_inst: Option<f64>,
    pub lam_min: f64,
    pub log10_t_min: f64,
    pub lam_mpl: f64,
    pub yb_1e10: f64,
    pub stable: bool,
}

pub fn run_higgs_2loop(
    label: &str,
    mt_pole: f64,
    mh_pole: f64,
    alpha_s_mz: f64,
    log10_mi: Option<f64>,
    delta_lam: f64,
) -> HiggsRunResult {
    let mut y = buttazzo_inputs_at_mt(mt_pole, mh_pole, alpha_s_mz);
    let t_max = (1.22e19 / mt_pole).ln();
    let t_jump = log10_mi.map(|l| (10.0_f64.powf(l) / mt_pole).ln());
    let steps = 2000usize;
    let h = t_max / (steps as f64);
    let mut t = 0.0;
    let mut jumped = false;

    let mut lam_min = y[5];
    let mut t_min = 0.0;
    let mut log10_inst = None;
    let mut yb_at_1e10 = None;

    for _ in 0..steps {
        if let Some(tj) = t_jump {
            if !jumped && t >= tj {
                y[5] += delta_lam;
                jumped = true;
            }
        }
        let prev_lam = y[5];
        let prev_t = t;
        let k1 = sm_higgs_2loop_deriv(&y);
        let mut y2 = [0.0; 6];
        for i in 0..6 {
            y2[i] = y[i] + 0.5 * h * k1[i];
        }
        let k2 = sm_higgs_2loop_deriv(&y2);
        let mut y3 = [0.0; 6];
        for i in 0..6 {
            y3[i] = y[i] + 0.5 * h * k2[i];
        }
        let k3 = sm_higgs_2loop_deriv(&y3);
        let mut y4 = [0.0; 6];
        for i in 0..6 {
            y4[i] = y[i] + h * k3[i];
        }
        let k4 = sm_higgs_2loop_deriv(&y4);
        for i in 0..6 {
            y[i] += (h / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
        t += h;

        if prev_lam > 0.0 && y[5] <= 0.0 && log10_inst.is_none() {
            let frac = prev_lam / (prev_lam - y[5]);
            let t_cross = prev_t + frac * h;
            log10_inst = Some(mt_pole.log10() + t_cross / 10.0_f64.ln());
        }
        if y[5] < lam_min {
            lam_min = y[5];
            t_min = t;
        }
        let mu_log10 = mt_pole.log10() + t / 10.0_f64.ln();
        if yb_at_1e10.is_none() && mu_log10 >= 10.0 {
            yb_at_1e10 = Some(y[4]);
        }
    }

    HiggsRunResult {
        label: label.to_string(),
        mt_pole,
        mh_pole,
        alpha_s_mz,
        log10_inst,
        lam_min,
        log10_t_min: mt_pole.log10() + t_min / 10.0_f64.ln(),
        lam_mpl: y[5],
        yb_1e10: yb_at_1e10.expect("crossed 10^10 GeV"),
        stable: lam_min > 0.0,
    }
}

pub fn min_delta_lambda(log10_mi: f64, mt_pole: f64, mh_pole: f64, alpha_s_mz: f64) -> Option<f64> {
    let res0 = run_higgs_2loop("probe", mt_pole, mh_pole, alpha_s_mz, None, 0.0);
    if let Some(l_inst) = res0.log10_inst {
        if log10_mi >= l_inst {
            return None;
        }
    }
    let mut lo = 0.0;
    let mut hi = 0.15;
    for _ in 0..40 {
        let mid = 0.5 * (lo + hi);
        if run_higgs_2loop("bisect", mt_pole, mh_pole, alpha_s_mz, Some(log10_mi), mid).stable {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    Some(hi)
}

#[derive(Debug, Clone, Serialize)]
pub struct NelsonBarrPortalRow {
    pub lambda_h_sigma: f64,
    pub delta_theta_1loop: f64,
    pub ratio_to_nedm: f64,
    pub passes_nedm: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct ThresholdStabilizationRow {
    pub label: String,
    pub log10_mi: f64,
    pub mt_pole: f64,
    pub delta_lam_min: Option<f64>,
    pub portal_ratio_min: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct StrongCpHiggsAudit {
    pub tree_level_theta_bar: f64,
    pub block_inverse_rel_err: f64,
    pub light_quark_sin_cp_phase: f64,
    pub c_cp_benchmark: f64,
    pub pv_i1_at_1: f64,
    pub universal_product_ceiling: f64,
    pub benchmark_portal_ceiling: f64,
    pub portal_rows: Vec<NelsonBarrPortalRow>,
    pub yb_exact_1e10: f64,
    pub two_loop_delta_theta_at_g1: f64,
    pub two_loop_g_max: f64,
    pub higgs_sensitivity_rows: Vec<HiggsRunResult>,
    pub threshold_rows: Vec<ThresholdStabilizationRow>,
    pub g3221_required_delta_lam: f64,
    pub nb_max_delta_lam_at_lam_sig_0p01: f64,
    pub sequestration_incompatibility_gap: f64,
}

pub fn run_strong_cp_higgs_audit() -> StrongCpHiggsAudit {
    let c = |re: f64, im: f64| Complex64::new(re, im);
    let m_d = vec![
        vec![c(0.0020, 0.0), c(0.0085, 0.0), c(0.0030, 0.0)],
        vec![c(0.0085, 0.0), c(0.0450, 0.0), c(0.0700, 0.0)],
        vec![c(0.0030, 0.0), c(0.0700, 0.0), c(1.4000, 0.0)],
    ];
    let m_d_val = 1.0e10;
    let alpha = 1.15;
    let g1 = [0.42, -0.31, 0.55];
    let g2 = [0.27, 0.48, -0.19];
    let v_sig = 1.0e10;
    let b_row: Vec<Complex64> = (0..3)
        .map(|j| {
            (Complex64::from_polar(g1[j], alpha) + Complex64::from_polar(g2[j], -alpha)) * v_sig
        })
        .collect();

    let mut m4 = vec![vec![c(0.0, 0.0); 4]; 4];
    for i in 0..3 {
        for j in 0..3 {
            m4[i][j] = m_d[i][j];
        }
        m4[3][i] = b_row[i];
    }
    m4[3][3] = c(m_d_val, 0.0);

    let d4 = det_nxn(&m4);
    let tree_level_theta_bar = d4.arg();

    let m4_inv = inv_nxn(&m4);
    let md_inv = inv_nxn(&m_d);
    let mut ll_analytic = [c(0.0, 0.0); 3];
    for j in 0..3 {
        let mut s = c(0.0, 0.0);
        for k in 0..3 {
            s += b_row[k] * md_inv[k][j];
        }
        ll_analytic[j] = -s / m_d_val;
    }
    let err_ll = (0..3)
        .map(|j| (m4_inv[3][j] - ll_analytic[j]).norm())
        .fold(0.0_f64, f64::max);
    let norm_ll = (0..3)
        .map(|j| ll_analytic[j].norm())
        .fold(0.0_f64, f64::max);
    let block_inverse_rel_err = err_ll / norm_ll;

    // Effective down-quark CP invariant
    let mut g_mat = vec![vec![c(0.0, 0.0); 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let id = if i == j { 1.0 } else { 0.0 };
            g_mat[i][j] = c(id, 0.0) + b_row[i].conj() * b_row[j] / (m_d_val * m_d_val);
        }
    }
    let h_eff = mat_mul_dyn(&mat_mul_dyn(&m_d, &inv_nxn(&g_mat)), &mat_dag_dyn(&m_d));
    let tri = h_eff[0][1] * h_eff[1][2] * h_eff[2][0];
    let light_quark_sin_cp_phase = tri.im / tri.norm();

    let mut c_cp_sum = c(0.0, 0.0);
    for j in 0..3 {
        c_cp_sum += (Complex64::from_polar(g1[j], alpha) + Complex64::from_polar(g2[j], -alpha))
            * Complex64::from_polar(g1[j], alpha);
    }
    let c_cp_benchmark = c_cp_sum.im.abs();
    let pi = std::f64::consts::PI;
    let pv_i1_at_1 = pv_loop_i1(1.0);
    let universal_product_ceiling = 16.0 * pi * pi * NEDM_THETA_LIMIT;
    let benchmark_portal_ceiling = universal_product_ceiling / (c_cp_benchmark * pv_i1_at_1);

    let mut portal_rows = Vec::new();
    for lam_hs in [1.0e-1, 1.0e-3, 1.0e-5, 1.0e-7, 5.0e-8, 1.0e-8] {
        let dth1 = (lam_hs / (16.0 * pi * pi)) * c_cp_benchmark * pv_i1_at_1;
        portal_rows.push(NelsonBarrPortalRow {
            lambda_h_sigma: lam_hs,
            delta_theta_1loop: dth1,
            ratio_to_nedm: dth1 / NEDM_THETA_LIMIT,
            passes_nedm: dth1 < NEDM_THETA_LIMIT,
        });
    }

    // 2-loop Higgs sensitivity
    let higgs_cases = [
        ("PDG 2024 central", 172.57, 125.20, 0.1180),
        ("m_t + 1sigma", 172.86, 125.20, 0.1180),
        ("m_t - 1sigma", 172.28, 125.20, 0.1180),
        ("m_t - 2sigma", 171.99, 125.20, 0.1180),
        ("alpha_s + 1sigma", 172.57, 125.20, 0.1189),
        ("alpha_s - 1sigma", 172.57, 125.20, 0.1171),
    ];
    let higgs_sensitivity_rows: Vec<HiggsRunResult> = higgs_cases
        .iter()
        .map(|(lbl, mt, mh, als)| run_higgs_2loop(lbl, *mt, *mh, *als, None, 0.0))
        .collect();

    // Self-consistent 2-loop Nelson-Barr ceiling at exact 2-loop y_b(10^10 GeV)
    let yb_exact_1e10 = higgs_sensitivity_rows[0].yb_1e10;
    let log_l = 10.0;
    let two_loop_delta_theta_at_g1 =
        (3.0 / (16.0 * pi * pi).powi(2)) * (yb_exact_1e10 * yb_exact_1e10) * log_l;
    let two_loop_g_max = (NEDM_THETA_LIMIT * (16.0 * pi * pi).powi(2)
        / (3.0 * yb_exact_1e10 * yb_exact_1e10 * log_l))
        .powf(0.25);

    let threshold_specs = [
        ("M_I = 10^8.0 GeV (central)", 8.000, 172.57),
        ("Left-Right G_3221 real 10_H", 8.992, 172.57),
        ("Left-Right G_3221 cplx 10_H", 9.485, 172.57),
        ("M_I = 10^10.0 GeV (central)", 10.000, 172.57),
        ("Pati-Salam G_422 real 10_H (central)", 10.986, 172.57),
        ("Pati-Salam G_422 real 10_H (m_t - 2sigma)", 10.986, 171.99),
    ];
    let mut threshold_rows = Vec::new();
    for (lbl, l_mi, mt) in threshold_specs {
        let dl = min_delta_lambda(l_mi, mt, 125.20, 0.1180);
        threshold_rows.push(ThresholdStabilizationRow {
            label: lbl.to_string(),
            log10_mi: l_mi,
            mt_pole: mt,
            delta_lam_min: dl,
            portal_ratio_min: dl.map(|v| 2.0 * v.sqrt()),
        });
    }

    let g3221_required_delta_lam = threshold_rows[2]
        .delta_lam_min
        .expect("G_3221 cplx10 stabilizes Higgs");
    let nb_max_delta_lam_at_lam_sig_0p01 =
        (benchmark_portal_ceiling * benchmark_portal_ceiling) / (4.0 * 0.01);
    let sequestration_incompatibility_gap =
        g3221_required_delta_lam / nb_max_delta_lam_at_lam_sig_0p01;

    StrongCpHiggsAudit {
        tree_level_theta_bar,
        block_inverse_rel_err,
        light_quark_sin_cp_phase,
        c_cp_benchmark,
        pv_i1_at_1,
        universal_product_ceiling,
        benchmark_portal_ceiling,
        portal_rows,
        yb_exact_1e10,
        two_loop_delta_theta_at_g1,
        two_loop_g_max,
        higgs_sensitivity_rows,
        threshold_rows,
        g3221_required_delta_lam,
        nb_max_delta_lam_at_lam_sig_0p01,
        sequestration_incompatibility_gap,
    }
}
