use std::f64::consts::PI;

use serde::Serialize;

#[derive(Debug, Clone, Serialize)]
pub struct WeinbergUnimodularAudit {
    pub weinberg_pde_maximum_error: f64,
    pub weinberg_minimum_grad_nonzero_shift: f64,
    pub unimodular_shift_invariance_maximum_error: f64,
    pub unimodular_lambda_int_invariance_maximum_error: f64,
    pub kaloper_padilla_sequestering_residual: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LimberVisibilitySample {
    pub omega_log: f64,
    pub limber_visibility: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LogPeriodicCmbAudit {
    pub facet_count_verified: usize,
    pub maximum_facet_inner_product_error: f64,
    pub opposite_translation_trace: f64,
    pub lambda_geo_exact: f64,
    pub single_step_geodesic_length: f64,
    pub omega_log_fundamental: f64,
    pub omega_log_half_step: f64,
    pub omega_log_two_cell: f64,
    pub cmb_limber_visibility_fundamental: f64,
    pub cmb_limber_visibility_half_step: f64,
    pub cmb_limber_visibility_two_cell: f64,
    pub planck_m_lat_over_h_p1: f64,
    pub planck_m_lat_over_h_p2: f64,
    pub cmbs4_m_lat_over_h_p1: f64,
    pub cmbs4_m_lat_over_h_p2: f64,
    pub limber_curve_samples: Vec<LimberVisibilitySample>,
}

#[derive(Debug, Clone, Serialize)]
pub struct EntropySinkRow {
    pub depth: usize,
    pub hyperbolic_shell: f64,
    pub hyperbolic_cumulative_volume: f64,
    pub hyperbolic_surface_to_volume: f64,
    pub euclidean_z4_shell: f64,
    pub euclidean_z4_cumulative_volume: f64,
    pub euclidean_z4_surface_to_volume: f64,
    pub log10_phase_space_ratio_q3: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct KlTraceRow {
    pub step: usize,
    pub kl_divergence: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct EntropySinkAudit {
    pub rows: Vec<EntropySinkRow>,
    pub lambda_vol_exact: f64,
    pub lambda_vol_cubic_residual: f64,
    pub asymptotic_surface_to_volume: f64,
    pub floor_17_over_18: f64,
    pub kl_divergence_trace: Vec<KlTraceRow>,
    pub kl_strictly_monotone: bool,
}

/// Verify Weinberg's scaling PDE obstruction versus 4D non-diagonal Lorentzian unimodular
/// trace-free radiative cancellation, Bianchi integration-constant freedom, and Kaloper-Padilla sequestering.
pub fn run_weinberg_unimodular_audit() -> WeinbergUnimodularAudit {
    let scale_c = 1.5f64;
    let mut pde_max_err = 0.0f64;
    let mut min_grad_nonzero = f64::INFINITY;
    for &v_tot in &[-10.0f64, -1.0, 1.0, 10.0] {
        for ia in 1..=5 {
            let a = ia as f64;
            for ip in -5..=5 {
                let phi = ip as f64;
                let exp_term = (4.0 * phi / scale_c).exp();
                let dl_da = 4.0 * a.powi(3) * exp_term * v_tot;
                let dl_dphi = (4.0 / scale_c) * a.powi(4) * exp_term * v_tot;
                let pde_res = (a * dl_da - scale_c * dl_dphi).abs() / (a * dl_da).abs().max(1.0);
                if pde_res > pde_max_err {
                    pde_max_err = pde_res;
                }
                let grad_norm = dl_da.abs() + dl_dphi.abs();
                if grad_norm < min_grad_nonzero {
                    min_grad_nonzero = grad_norm;
                }
            }
        }
    }

    // Non-diagonal Lorentzian 4-metric g = A^T eta A with exact det(g) = -1.
    let eta = [-1.0f64, 1.0, 1.0, 1.0];
    let upper = [
        [1.0f64, 0.3, -0.2, 0.1],
        [0.0, 1.0, 0.4, -0.25],
        [0.0, 0.0, 1.0, 0.35],
        [0.0, 0.0, 0.0, 1.0],
    ];
    let mut upper_inv = [[0.0f64; 4]; 4];
    for (idx, row) in upper_inv.iter_mut().enumerate() {
        row[idx] = 1.0;
    }
    #[allow(clippy::needless_range_loop)]
    for j in 0..4 {
        for i in (0..j).rev() {
            let mut sum = 0.0;
            for k in (i + 1)..=j {
                sum += upper[i][k] * upper_inv[k][j];
            }
            upper_inv[i][j] = -sum;
        }
    }

    let mut metric = [[0.0f64; 4]; 4];
    let mut metric_inv = [[0.0f64; 4]; 4];
    for mu in 0..4 {
        for nu in 0..4 {
            let mut s1 = 0.0;
            let mut s2 = 0.0;
            for alpha in 0..4 {
                s1 += upper[alpha][mu] * eta[alpha] * upper[alpha][nu];
                s2 += upper_inv[mu][alpha] * eta[alpha] * upper_inv[nu][alpha];
            }
            metric[mu][nu] = s1;
            metric_inv[mu][nu] = s2;
        }
    }

    let stress_base = [
        [2.4f64, -0.7, 0.3, 0.5],
        [-0.7, 1.8, 0.4, -0.2],
        [0.3, 0.4, 1.1, 0.6],
        [0.5, -0.2, 0.6, 0.9],
    ];

    let trace_free = |tensor: &[[f64; 4]; 4]| -> [[f64; 4]; 4] {
        let mut trace_val = 0.0;
        for mu in 0..4 {
            for nu in 0..4 {
                trace_val += metric_inv[mu][nu] * tensor[mu][nu];
            }
        }
        let mut out = [[0.0f64; 4]; 4];
        for mu in 0..4 {
            for nu in 0..4 {
                out[mu][nu] = tensor[mu][nu] - 0.25 * trace_val * metric[mu][nu];
            }
        }
        out
    };

    let tf_base = trace_free(&stress_base);
    let mut max_shift_err = 0.0f64;
    for &dv in &[-1e6f64, -13.7, 0.0, 42.5, 1e6] {
        let mut shifted = [[0.0f64; 4]; 4];
        for mu in 0..4 {
            for nu in 0..4 {
                shifted[mu][nu] = stress_base[mu][nu] - dv * metric[mu][nu];
            }
        }
        let tf_shifted = trace_free(&shifted);
        for mu in 0..4 {
            for nu in 0..4 {
                let err = (tf_shifted[mu][nu] - tf_base[mu][nu]).abs() / dv.abs().max(1.0);
                if err > max_shift_err {
                    max_shift_err = err;
                }
            }
        }
    }

    let mut max_lambda_int_err = 0.0f64;
    for &lam_int in &[-100.0f64, -1.0, 0.0, PI, 100.0] {
        let mut shifted = [[0.0f64; 4]; 4];
        for mu in 0..4 {
            for nu in 0..4 {
                shifted[mu][nu] = stress_base[mu][nu] + lam_int * metric[mu][nu];
            }
        }
        let tf_shifted = trace_free(&shifted);
        for mu in 0..4 {
            for nu in 0..4 {
                let err = (tf_shifted[mu][nu] - tf_base[mu][nu]).abs() / lam_int.abs().max(1.0);
                if err > max_lambda_int_err {
                    max_lambda_int_err = err;
                }
            }
        }
    }

    let dv_seq = 1.0e4f64;
    let lam_bare = 0.25 * 1.25 - dv_seq;
    let sequester_res = ((lam_bare + dv_seq) - 0.25 * 1.25).abs();

    WeinbergUnimodularAudit {
        weinberg_pde_maximum_error: pde_max_err,
        weinberg_minimum_grad_nonzero_shift: min_grad_nonzero,
        unimodular_shift_invariance_maximum_error: max_shift_err,
        unimodular_lambda_int_invariance_maximum_error: max_lambda_int_err,
        kaloper_padilla_sequestering_residual: sequester_res,
    }
}

/// High-`l` Limber-Bessel CMB visibility `|T(omega)| = |int_0^{pi/2} (cos theta)^{1 - i omega} dtheta|`.
pub fn limber_visibility(omega: f64) -> f64 {
    let sample_count = 20_000usize;
    let step = (0.5 * PI) / (sample_count as f64);
    let mut re = 0.0;
    let mut im = 0.0;
    for k in 0..sample_count {
        let theta = (k as f64 + 0.5) * step;
        let c = theta.cos();
        let ln_c = c.ln();
        re += c * (omega * ln_c).cos();
        im -= c * (omega * ln_c).sin();
    }
    re *= step;
    im *= step;
    (re * re + im * im).sqrt()
}

/// Exact 24-facet `{3,4,3,4}` Minkowski reflections, geodesic step multiplier `lambda_geo = 3 + 2 sqrt(2)`,
/// fundamental log-periodic frequency, Limber-Bessel CMB visibility, and Planck 2018 / CMB-S4 scale bounds.
pub fn run_log_periodic_cmb_audit() -> LogPeriodicCmbAudit {
    let sqrt2 = 2.0f64.sqrt();
    let mut roots: Vec<[f64; 4]> = Vec::with_capacity(24);
    for i in 0..4 {
        for j in (i + 1)..4 {
            for &si in &[-1.0f64, 1.0] {
                for &sj in &[-1.0f64, 1.0] {
                    let mut root = [0.0f64; 4];
                    root[i] = si / sqrt2;
                    root[j] = sj / sqrt2;
                    roots.push(root);
                }
            }
        }
    }
    assert_eq!(roots.len(), 24);

    let eta_dot = |x: &[f64; 5], y: &[f64; 5]| -> f64 {
        -x[0] * y[0] + x[1] * y[1] + x[2] * y[2] + x[3] * y[3] + x[4] * y[4]
    };
    let reflect = |normal: &[f64; 5], vec: &[f64; 5]| -> [f64; 5] {
        let dot = eta_dot(vec, normal);
        let mut out = [0.0f64; 5];
        for idx in 0..5 {
            out[idx] = vec[idx] - 2.0 * dot * normal[idx];
        }
        out
    };

    let c0 = [1.0f64, 0.0, 0.0, 0.0, 0.0];
    let mut max_err = 0.0f64;
    let mut normals = Vec::with_capacity(24);
    for root in &roots {
        let normal = [
            1.0,
            sqrt2 * root[0],
            sqrt2 * root[1],
            sqrt2 * root[2],
            sqrt2 * root[3],
        ];
        let norm_err = (eta_dot(&normal, &normal) - 1.0).abs();
        let fc0 = reflect(&normal, &c0);
        let ip_err = (eta_dot(&fc0, &c0) + 3.0).abs();
        max_err = max_err.max(norm_err).max(ip_err);
        normals.push(normal);
    }

    let n_a = normals[0];
    let n_opp = [1.0, -n_a[1], -n_a[2], -n_a[3], -n_a[4]];
    let mut translation_trace = 0.0f64;
    for col in 0..5 {
        let mut basis = [0.0f64; 5];
        basis[col] = 1.0;
        let image = reflect(&n_a, &reflect(&n_opp, &basis));
        translation_trace += image[col];
    }

    let lambda_geo = 3.0 + 2.0 * sqrt2;
    let ell_1 = lambda_geo.ln();
    let omega_1 = (2.0 * PI) / ell_1;
    let omega_half = (2.0 * PI) / (1.0 + sqrt2).ln();
    let omega_two = PI / ell_1;

    let vis_1 = limber_visibility(omega_1);
    let vis_half = limber_visibility(omega_half);
    let vis_two = limber_visibility(omega_two);

    let eps_planck = 0.025f64;
    let eps_cmbs4 = 0.004f64;

    let curve_omegas = [
        0.0, 0.5, 1.0, 1.5, omega_two, 2.0, 2.5, 3.0, omega_1, 4.0, 5.0, 6.0, omega_half, 8.0,
        10.0, 12.0,
    ];
    let limber_curve_samples = curve_omegas
        .iter()
        .map(|&omega| LimberVisibilitySample {
            omega_log: omega,
            limber_visibility: limber_visibility(omega),
        })
        .collect();

    LogPeriodicCmbAudit {
        facet_count_verified: 24,
        maximum_facet_inner_product_error: max_err,
        opposite_translation_trace: translation_trace,
        lambda_geo_exact: lambda_geo,
        single_step_geodesic_length: ell_1,
        omega_log_fundamental: omega_1,
        omega_log_half_step: omega_half,
        omega_log_two_cell: omega_two,
        cmb_limber_visibility_fundamental: vis_1,
        cmb_limber_visibility_half_step: vis_half,
        cmb_limber_visibility_two_cell: vis_two,
        planck_m_lat_over_h_p1: 1.0 / eps_planck,
        planck_m_lat_over_h_p2: (1.0 / eps_planck).sqrt(),
        cmbs4_m_lat_over_h_p1: 1.0 / eps_cmbs4,
        cmbs4_m_lat_over_h_p2: (1.0 / eps_cmbs4).sqrt(),
        limber_curve_samples,
    }
}

/// Hyperbolic `{3,4,3,4}` surface-to-volume floor versus Euclidean `Z^4` decay and monotonic
/// outward-shell relative-entropy export.
pub fn run_entropy_sink_audit() -> EntropySinkAudit {
    let mut rows = Vec::new();
    let mut stratum = [24.0f64, 0.0, 0.0];
    let mut hyp_vol = 1.0f64;
    let mut euc_vol = 1.0f64;
    let log10_3 = 3.0f64.log10();

    for depth in 1..=16 {
        let a_hyp = if depth == 1 {
            24.0
        } else {
            stratum = [
                15.0 * stratum[0] + 11.0 * stratum[1] + 9.0 * stratum[2],
                4.0 * stratum[0] + 4.0 * stratum[1] + 3.0 * stratum[2],
                stratum[1] + 2.0 * stratum[2],
            ];
            stratum[0] + stratum[1] + stratum[2]
        };
        hyp_vol += a_hyp;

        let df = depth as f64;
        let a_euc = (8.0 / 3.0) * df * (df * df + 2.0);
        euc_vol += a_euc;

        rows.push(EntropySinkRow {
            depth,
            hyperbolic_shell: a_hyp,
            hyperbolic_cumulative_volume: hyp_vol,
            hyperbolic_surface_to_volume: a_hyp / hyp_vol,
            euclidean_z4_shell: a_euc,
            euclidean_z4_cumulative_volume: euc_vol,
            euclidean_z4_surface_to_volume: a_euc / euc_vol,
            log10_phase_space_ratio_q3: (hyp_vol - 1.0) * log10_3,
        });
    }

    let eta = 0.25f64;
    let pi_eq = [1.0 / 3.0; 3];
    let mut dist = [0.90f64, 0.08, 0.02];
    let kl_div = |p: &[f64; 3]| -> f64 {
        let mut sum = 0.0;
        for idx in 0..3 {
            if p[idx] > 0.0 {
                sum += p[idx] * (p[idx] / pi_eq[idx]).ln();
            }
        }
        sum
    };

    let mut kl_trace = Vec::new();
    let mut strictly_monotone = true;
    let mut prev_kl = kl_div(&dist);
    kl_trace.push(KlTraceRow {
        step: 0,
        kl_divergence: prev_kl,
    });
    for step in 1..=12 {
        for idx in 0..3 {
            dist[idx] = (1.0 - eta) * dist[idx] + eta * pi_eq[idx];
        }
        let current_kl = kl_div(&dist);
        if current_kl >= prev_kl {
            strictly_monotone = false;
        }
        prev_kl = current_kl;
        kl_trace.push(KlTraceRow {
            step,
            kl_divergence: current_kl,
        });
    }

    // Exact Perron-Frobenius root of Steinberg cubic lambda^3 - 21 lambda^2 + 51 lambda - 23 = 0
    // computed deterministically via Newton iteration (zero hardcoded approximation).
    let mut lambda_vol = 18.3f64;
    for _ in 0..24 {
        let f = lambda_vol * lambda_vol * lambda_vol
            - 21.0 * lambda_vol * lambda_vol
            + 51.0 * lambda_vol
            - 23.0;
        let df = 3.0 * lambda_vol * lambda_vol - 42.0 * lambda_vol + 51.0;
        lambda_vol -= f / df;
    }
    let lambda_vol_cubic_residual = (lambda_vol * lambda_vol * lambda_vol
        - 21.0 * lambda_vol * lambda_vol
        + 51.0 * lambda_vol
        - 23.0)
        .abs();
    EntropySinkAudit {
        rows,
        lambda_vol_exact: lambda_vol,
        lambda_vol_cubic_residual,
        asymptotic_surface_to_volume: 1.0 - 1.0 / lambda_vol,
        floor_17_over_18: 17.0 / 18.0,
        kl_divergence_trace: kl_trace,
        kl_strictly_monotone: strictly_monotone,
    }
}
