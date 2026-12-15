use num_rational::Ratio;
use serde::Serialize;

type Q = Ratio<i64>;

fn q(n: i64, d: i64) -> Q {
    Ratio::new(n, d)
}

#[derive(Debug, Clone, Serialize)]
pub struct ManifoldSpectralCheck {
    pub manifold: String,
    pub spin_field: String,
    pub t_probe: f64,
    pub c2_inv: f64,
    pub e4_inv: f64,
    pub r2_inv: f64,
    pub exact_a0: f64,
    pub numeric_a0: f64,
    pub exact_a1: f64,
    pub numeric_a1: f64,
    pub exact_a2: f64,
    pub numeric_a2: f64,
    pub a2_abs_error: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MatterSpectrumObstructionRow {
    pub label: String,
    pub n0: i64,
    pub n_weyl: i64,
    pub n1: i64,
    pub a0_supertrace: i64,
    pub w_spin_xi0: String,
    pub w_spin_xiconf: String,
    pub xi_crit: String,
    pub c_tot: String,
    pub c_tot_f64: f64,
    pub a_tot: String,
    pub a_tot_f64: f64,
    pub a_over_c_ratio: f64,
    pub b_r2_xi0: String,
    pub m_tach_sq_over_lambda_sq_ln1_xi0: f64,
    pub m_tach_over_lambda_ln1_xi0: Option<f64>,
    pub m_tach_over_lambda_ln20_xi0: Option<f64>,
    pub m_scalaron_sq_over_lambda_sq_ln1_xi0: Option<f64>,
    pub log_cutoff_where_tachyon_subcutoff_xi0: Option<f64>,
    pub simultaneous_a0_zero_a1_pos: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct SeesawCurveRow {
    pub label: String,
    pub xi: f64,
    pub log_cutoff: f64,
    pub m_tach_over_lambda: f64,
    pub m_scalaron_over_lambda: f64,
    pub product_sq: f64,
    pub asymptotic_product_ceiling: f64,
    pub ratio_to_ceiling: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SeeleyDeWittAudit {
    pub manifold_checks: Vec<ManifoldSpectralCheck>,
    pub max_a2_error: f64,
    pub spectrum_obstructions: Vec<MatterSpectrumObstructionRow>,
    pub seesaw_negative_xi_curve: Vec<SeesawCurveRow>,
    pub universal_ratio_bound_general_xi_ge_0: f64,
    pub universal_ratio_bound_a0_zero_xi_ge_0: f64,
    pub universal_ratio_bound_a0_zero_xiconf: f64,
}

/// Extract `(a0, a1, a2)` from `F(t) = (4 pi t)^2 / Vol * Tr(e^{-t D}) = a0 + a1 t + a2 t^2 + O(t^3)`
/// via 4-point cubic Newton-Lagrange extrapolation at `(t0, 2 t0, 3 t0, 4 t0)`.
fn extract_a0_a1_a2<F: Fn(f64) -> f64>(f_norm: F, t0: f64) -> (f64, f64, f64) {
    let ts = [t0, 2.0 * t0, 3.0 * t0, 4.0 * t0];
    let ys: [f64; 4] = [f_norm(ts[0]), f_norm(ts[1]), f_norm(ts[2]), f_norm(ts[3])];
    let d1 = ys[1] - ys[0];
    let d2 = ys[2] - 2.0 * ys[1] + ys[0];
    let d3 = ys[3] - 3.0 * ys[2] + 3.0 * ys[1] - ys[0];
    let a0 = ys[0] - d1 + d2 - d3;
    let a1 = (d1 - 1.5 * d2 + (11.0 / 6.0) * d3) / t0;
    let a2 = (0.5 * d2 - d3) / (t0 * t0);
    (a0, a1, a2)
}

fn s2_scalar_trace(t: f64) -> f64 {
    let mut acc = 0.0;
    for l in 0..4000usize {
        let lf = l as f64;
        let term = (2.0 * lf + 1.0) * (-t * lf * (lf + 1.0)).exp();
        acc += term;
        if l > 20 && term < 1e-18 * acc {
            break;
        }
    }
    acc
}

fn s2_dirac_trace(t: f64) -> f64 {
    let mut acc = 0.0;
    for n in 1..4000usize {
        let nf = n as f64;
        let term = 4.0 * nf * (-t * nf * nf).exp();
        acc += term;
        if n > 20 && term < 1e-18 * acc {
            break;
        }
    }
    acc
}

fn s3_scalar_trace(t: f64) -> f64 {
    let mut acc = 0.0;
    for l in 0..4000usize {
        let lf = l as f64;
        let term = (lf + 1.0).powi(2) * (-t * lf * (lf + 2.0)).exp();
        acc += term;
        if l > 20 && term < 1e-18 * acc {
            break;
        }
    }
    acc
}

fn s3_weyl_trace(t: f64) -> f64 {
    let mut acc = 0.0;
    for l in 0..4000usize {
        let lf = l as f64;
        let eig = (lf + 1.5).powi(2);
        let term = 2.0 * (lf + 1.0) * (lf + 2.0) * (-t * eig).exp();
        acc += term;
        if l > 20 && term < 1e-18 * acc {
            break;
        }
    }
    acc
}

fn s3_coexact_1form_trace(t: f64) -> f64 {
    let mut acc = 0.0;
    for l in 1..4000usize {
        let lf = l as f64;
        let eig = (lf + 1.0).powi(2);
        let term = 2.0 * lf * (lf + 2.0) * (-t * eig).exp();
        acc += term;
        if l > 20 && term < 1e-18 * acc {
            break;
        }
    }
    acc
}

fn s4_scalar_trace(t: f64, xi: f64) -> f64 {
    let r = 12.0;
    let mut acc = 0.0;
    for l in 0..4000usize {
        let lf = l as f64;
        let deg = (lf + 1.0) * (lf + 2.0) * (2.0 * lf + 3.0) / 6.0;
        let eig = lf * (lf + 3.0) + xi * r;
        let term = deg * (-t * eig).exp();
        acc += term;
        if l > 20 && term < 1e-18 * acc {
            break;
        }
    }
    acc
}

fn s4_weyl_trace(t: f64) -> f64 {
    let mut acc = 0.0;
    for l in 0..4000usize {
        let lf = l as f64;
        let deg = (2.0 / 3.0) * (lf + 1.0) * (lf + 2.0) * (lf + 3.0);
        let eig = (lf + 2.0).powi(2);
        let term = deg * (-t * eig).exp();
        acc += term;
        if l > 20 && term < 1e-18 * acc {
            break;
        }
    }
    acc
}

fn s4_vector_phys_trace(t: f64) -> f64 {
    let mut coex = 0.0;
    for l in 1..4000usize {
        let lf = l as f64;
        let deg = 0.5 * lf * (lf + 3.0) * (2.0 * lf + 3.0);
        let eig = (lf + 1.0) * (lf + 2.0);
        let term = deg * (-t * eig).exp();
        coex += term;
        if l > 20 && term < 1e-18 * coex {
            break;
        }
    }
    let s0_nz = s4_scalar_trace(t, 0.0) - 1.0;
    coex - s0_nz - 2.0
}

pub fn run_seeley_dewitt_audit() -> SeeleyDeWittAudit {
    let t0 = 5e-4_f64;
    let mut checks = Vec::new();
    let mut max_err = 0.0_f64;

    let mut record = |manifold: &str,
                      spin: &str,
                      c2: f64,
                      e4: f64,
                      r: f64,
                      ex0: f64,
                      ex1: f64,
                      ex2: f64,
                      num: (f64, f64, f64)| {
        let err = (num.2 - ex2).abs();
        if err > max_err {
            max_err = err;
        }
        checks.push(ManifoldSpectralCheck {
            manifold: manifold.to_string(),
            spin_field: spin.to_string(),
            t_probe: t0,
            c2_inv: c2,
            e4_inv: e4,
            r2_inv: r * r,
            exact_a0: ex0,
            numeric_a0: num.0,
            exact_a1: ex1,
            numeric_a1: num.1,
            exact_a2: ex2,
            numeric_a2: num.2,
            a2_abs_error: err,
        });
    };

    // 1. Unit S^3 x S^1: R = 6, C^2 = 0, E_4 = 0, R^2 = 36
    let s3_norm = |t: f64| 4.0 * (t.powi(3) / std::f64::consts::PI).sqrt();
    record(
        "S^3 x S^1",
        "scalar_xi0",
        0.0,
        0.0,
        6.0,
        1.0,
        1.0,
        0.5,
        extract_a0_a1_a2(|t| s3_norm(t) * s3_scalar_trace(t), t0),
    );
    record(
        "S^3 x S^1",
        "scalar_xi1/6",
        0.0,
        0.0,
        6.0,
        1.0,
        0.0,
        0.0,
        extract_a0_a1_a2(|t| s3_norm(t) * (-t).exp() * s3_scalar_trace(t), t0),
    );
    record(
        "S^3 x S^1",
        "weyl_signed",
        0.0,
        0.0,
        6.0,
        -2.0,
        1.0,
        0.0,
        extract_a0_a1_a2(|t| -s3_norm(t) * s3_weyl_trace(t), t0),
    );
    record(
        "S^3 x S^1",
        "vector_phys",
        0.0,
        0.0,
        6.0,
        2.0,
        -4.0,
        0.0,
        extract_a0_a1_a2(|t| s3_norm(t) * (s3_coexact_1form_trace(t) - 1.0), t0),
    );

    // 2. Round S^4(1): R = 12, C^2 = 0, E_4 = 24, R^2 = 144
    let s4_norm = |t: f64| 6.0 * t * t;
    record(
        "S^4",
        "scalar_xi0",
        0.0,
        24.0,
        12.0,
        1.0,
        2.0,
        (-24.0 + 5.0 * 144.0) / 360.0,
        extract_a0_a1_a2(|t| s4_norm(t) * s4_scalar_trace(t, 0.0), t0),
    );
    record(
        "S^4",
        "scalar_xi1/6",
        0.0,
        24.0,
        12.0,
        1.0,
        0.0,
        -24.0 / 360.0,
        extract_a0_a1_a2(|t| s4_norm(t) * s4_scalar_trace(t, 1.0 / 6.0), t0),
    );
    record(
        "S^4",
        "weyl_signed",
        0.0,
        24.0,
        12.0,
        -2.0,
        2.0,
        (-5.5 * 24.0) / 360.0,
        extract_a0_a1_a2(|t| -s4_norm(t) * s4_weyl_trace(t), t0),
    );
    record(
        "S^4",
        "vector_phys",
        0.0,
        24.0,
        12.0,
        2.0,
        -8.0,
        (-62.0 * 24.0) / 360.0,
        extract_a0_a1_a2(|t| s4_norm(t) * s4_vector_phys_trace(t), t0),
    );

    // 3. S^2(1) x S^2(1): R = 4, C^2 = 16/3, E_4 = 8, R^2 = 16
    let s22_norm = |t: f64| t * t;
    record(
        "S^2 x S^2",
        "scalar_xi0",
        16.0 / 3.0,
        8.0,
        4.0,
        1.0,
        2.0 / 3.0,
        (3.0 * (16.0 / 3.0) - 8.0 + 5.0 * 16.0) / 360.0,
        extract_a0_a1_a2(|t| s22_norm(t) * s2_scalar_trace(t).powi(2), t0),
    );
    record(
        "S^2 x S^2",
        "scalar_xi1/6",
        16.0 / 3.0,
        8.0,
        4.0,
        1.0,
        0.0,
        (3.0 * (16.0 / 3.0) - 8.0) / 360.0,
        extract_a0_a1_a2(
            |t| s22_norm(t) * (-t * (4.0 / 6.0)).exp() * s2_scalar_trace(t).powi(2),
            t0,
        ),
    );
    record(
        "S^2 x S^2",
        "weyl_signed",
        16.0 / 3.0,
        8.0,
        4.0,
        -2.0,
        2.0 / 3.0,
        (9.0 * (16.0 / 3.0) - 5.5 * 8.0) / 360.0,
        extract_a0_a1_a2(|t| -s22_norm(t) * 0.5 * s2_dirac_trace(t).powi(2), t0),
    );
    record(
        "S^2 x S^2",
        "vector_phys",
        16.0 / 3.0,
        8.0,
        4.0,
        2.0,
        -8.0 / 3.0,
        (36.0 * (16.0 / 3.0) - 62.0 * 8.0) / 360.0,
        extract_a0_a1_a2(
            |t| {
                let k0 = s2_scalar_trace(t);
                s22_norm(t) * (2.0 * k0 * k0 - 4.0 * k0)
            },
            t0,
        ),
    );

    // Exact rational simultaneous (a0, a1, a2) obstruction table across 12 matter spectra
    let specs: [(&str, i64, i64, i64); 12] = [
        ("sm_minimal", 4, 45, 12),
        ("sm_3nuR", 4, 48, 12),
        ("two_higgs_doublet_sm", 8, 45, 12),
        ("scalar_augmented_sm_16", 16, 45, 12),
        ("su5_minimal", 34, 45, 24),
        ("so10_minimal", 87, 48, 45),
        ("mssm_unbroken", 98, 61, 12),
        ("n1_chiral_multiplet", 2, 1, 0),
        ("n1_vector_multiplet", 0, 1, 1),
        ("n2_hypermultiplet", 4, 2, 0),
        ("n2_vector_multiplet", 2, 2, 1),
        ("n4_super_yang_mills", 6, 4, 1),
    ];

    let mut obstructions = Vec::new();
    for &(label, n0, nw, n1) in &specs {
        let a0 = (n0 + 2 * n1) - 2 * nw;
        let w_xi0 = q(n0 + nw - 4 * n1, 1);
        let w_xiconf = q(nw - 4 * n1, 1);
        let xi_crit_str = if n0 > 0 {
            format!("{}", q(n0 + nw - 4 * n1, 6 * n0))
        } else {
            "none (N0=0)".to_string()
        };
        let c_tot = q(n0 + 3 * nw + 12 * n1, 120);
        let a_tot = q(2 * n0 + 11 * nw + 124 * n1, 720);
        let b_r2_xi0 = q(n0, 72);

        let c_f = (*c_tot.numer() as f64) / (*c_tot.denom() as f64);
        let a_f = (*a_tot.numer() as f64) / (*a_tot.denom() as f64);
        let w0_f = (*w_xi0.numer() as f64) / (*w_xi0.denom() as f64);
        let b_f = (*b_r2_xi0.numer() as f64) / (*b_r2_xi0.denom() as f64);

        let ratio_tach = w0_f / (24.0 * c_f);
        let m_tach_ln1 = if ratio_tach > 0.0 {
            Some(ratio_tach.sqrt())
        } else {
            None
        };
        let m_tach_ln20 = if ratio_tach > 0.0 {
            Some((ratio_tach / 20.0).sqrt())
        } else {
            None
        };
        let m_scalaron = if n0 > 0 && w0_f > 0.0 {
            Some(w0_f / (72.0 * b_f))
        } else {
            None
        };
        let log_sub = if ratio_tach > 0.0 {
            Some(ratio_tach)
        } else {
            None
        };

        obstructions.push(MatterSpectrumObstructionRow {
            label: label.to_string(),
            n0,
            n_weyl: nw,
            n1,
            a0_supertrace: a0,
            w_spin_xi0: format!("{w_xi0}"),
            w_spin_xiconf: format!("{w_xiconf}"),
            xi_crit: xi_crit_str,
            c_tot: format!("{c_tot}"),
            c_tot_f64: c_f,
            a_tot: format!("{a_tot}"),
            a_tot_f64: a_f,
            a_over_c_ratio: a_f / c_f,
            b_r2_xi0: format!("{b_r2_xi0}"),
            m_tach_sq_over_lambda_sq_ln1_xi0: ratio_tach,
            m_tach_over_lambda_ln1_xi0: m_tach_ln1,
            m_tach_over_lambda_ln20_xi0: m_tach_ln20,
            m_scalaron_sq_over_lambda_sq_ln1_xi0: m_scalaron,
            log_cutoff_where_tachyon_subcutoff_xi0: log_sub,
            simultaneous_a0_zero_a1_pos: a0 == 0 && w0_f > 0.0,
        });
    }

    // Exact xi < 0 Higgs-scalaron seesaw sweep at L = ln(Lambda/mu) = 20 for Minimal SM & MSSM
    let log_cutoff = 20.0_f64;
    let mut seesaw_rows = Vec::new();
    for &(label, n0, nw, n1) in &[("sm_minimal", 4_i64, 45_i64, 12_i64), ("mssm_unbroken", 98, 61, 12)] {
        let d_tot = (n0 + 3 * nw + 12 * n1) as f64;
        let c_f = d_tot / 120.0;
        let ceil = 5.0 * (n0 as f64) / (d_tot * log_cutoff * log_cutoff);
        for &xi in &[0.0_f64, -1.0, -5.0, -20.0, -100.0, -500.0, -1000.0] {
            let w_spin = (n0 as f64) * (1.0 - 6.0 * xi) + (nw as f64) - 4.0 * (n1 as f64);
            let b_r2 = 0.5 * (n0 as f64) * (xi - 1.0 / 6.0).powi(2);
            let m_t_sq = w_spin / (24.0 * c_f * log_cutoff);
            let m_0_sq = w_spin / (72.0 * b_r2 * log_cutoff);
            let prod_sq = m_t_sq * m_0_sq;
            seesaw_rows.push(SeesawCurveRow {
                label: label.to_string(),
                xi,
                log_cutoff,
                m_tach_over_lambda: m_t_sq.sqrt(),
                m_scalaron_over_lambda: m_0_sq.sqrt(),
                product_sq: prod_sq,
                asymptotic_product_ceiling: ceil,
                ratio_to_ceiling: prod_sq / ceil,
            });
        }
    }

    SeeleyDeWittAudit {
        manifold_checks: checks,
        max_a2_error: max_err,
        spectrum_obstructions: obstructions,
        seesaw_negative_xi_curve: seesaw_rows,
        universal_ratio_bound_general_xi_ge_0: 5.0,
        universal_ratio_bound_a0_zero_xi_ge_0: 3.0,
        universal_ratio_bound_a0_zero_xiconf: 1.0,
    }
}
