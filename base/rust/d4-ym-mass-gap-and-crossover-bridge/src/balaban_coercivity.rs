use std::f64::consts::PI;

use num_bigint::BigInt;
use num_rational::BigRational;
use serde::Serialize;

use crate::d4_rp::clean_zero;

#[derive(Debug, Clone, Serialize)]
pub struct AliasCoercivityRow {
    pub lattice: String,
    pub alias_label: String,
    pub eigenvalue_at_origin: f64,
    pub min_eigenvalue_over_coarse_bz: f64,
    pub max_eigenvalue_over_coarse_bz: f64,
    pub minimizer_k_over_pi: [f64; 4],
}

#[derive(Debug, Clone, Serialize)]
pub struct NormalizationComparisonRow {
    pub normalization: String,
    pub d4_lambda_min: f64,
    pub z4_lambda_min: f64,
    pub ratio_d4_over_z4: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BalabanCoercivityAudit {
    pub d4_nonzero_alias_count: usize,
    pub z4_nonzero_alias_count: usize,
    pub d4_exact_lambda_min_rational: String,
    pub d4_exact_lambda_max_rational: String,
    pub d4_exact_kappa_rational: String,
    pub z4_exact_lambda_min_rational: String,
    pub z4_exact_lambda_max_rational: String,
    pub z4_exact_kappa_rational: String,
    pub exact_condition_compression_ratio: String,
    pub algebraic_identity_max_residual: f64,
    pub alias_rows: Vec<AliasCoercivityRow>,
    pub z4_all_15_aliases_min: f64,
    pub z4_all_15_aliases_max: f64,
    pub normalization_rows: Vec<NormalizationComparisonRow>,
}

pub fn laplacian_d4(k: [f64; 4]) -> f64 {
    let c = [k[0].cos(), k[1].cos(), k[2].cos(), k[3].cos()];
    let mut sum = 0.0_f64;
    for i in 0..4 {
        for j in (i + 1)..4 {
            sum += 1.0 - c[i] * c[j];
        }
    }
    (2.0 / 3.0) * sum
}

pub fn laplacian_z4(k: [f64; 4]) -> f64 {
    k.iter().map(|&x| 4.0 * (0.5 * x).sin().powi(2)).sum()
}

pub fn run_balaban_coercivity_audit(smoke: bool) -> BalabanCoercivityAudit {
    let d4_aliases: &[(&str, [f64; 4])] = &[
        ("s1=(pi,pi,0,0)", [PI, PI, 0.0, 0.0]),
        ("s2=(pi,0,pi,0)", [PI, 0.0, PI, 0.0]),
        ("s3=(pi,0,0,pi)", [PI, 0.0, 0.0, PI]),
    ];

    let n_grid: i32 = if smoke { 12 } else { 24 };
    let step = PI / f64::from(n_grid);
    let mut alias_rows = Vec::new();

    for &(label, shift) in d4_aliases {
        let at_origin = laplacian_d4(shift);
        let mut min_v = f64::INFINITY;
        let mut max_v = f64::NEG_INFINITY;
        let mut best_k = [0.0_f64; 4];

        for i0 in -n_grid..=n_grid {
            let k0 = f64::from(i0) * step;
            let a0 = k0.abs();
            for i1 in -n_grid..=n_grid {
                let k1 = f64::from(i1) * step;
                let a1 = k1.abs();
                if a0 + a1 > PI + 1e-12 {
                    continue;
                }
                let m01 = a0.max(a1);
                for i2 in -n_grid..=n_grid {
                    let k2 = f64::from(i2) * step;
                    let a2 = k2.abs();
                    if m01 + a2 > PI + 1e-12 {
                        continue;
                    }
                    let m012 = m01.max(a2);
                    for i3 in -n_grid..=n_grid {
                        let k3 = f64::from(i3) * step;
                        if m012 + k3.abs() > PI + 1e-12 {
                            continue;
                        }
                        let ks = [k0 + shift[0], k1 + shift[1], k2 + shift[2], k3 + shift[3]];
                        let v = laplacian_d4(ks);
                        if v < min_v {
                            min_v = v;
                            best_k = [k0 / PI, k1 / PI, k2 / PI, k3 / PI];
                        }
                        if v > max_v {
                            max_v = v;
                        }
                    }
                }
            }
        }
        alias_rows.push(AliasCoercivityRow {
            lattice: "D4".to_string(),
            alias_label: label.to_string(),
            eigenvalue_at_origin: clean_zero(at_origin),
            min_eigenvalue_over_coarse_bz: clean_zero(min_v),
            max_eigenvalue_over_coarse_bz: clean_zero(max_v),
            minimizer_k_over_pi: [
                clean_zero(best_k[0]),
                clean_zero(best_k[1]),
                clean_zero(best_k[2]),
                clean_zero(best_k[3]),
            ],
        });
    }

    // Z^4 factor-2: sweep all 15 nonzero aliases over [-pi/2, pi/2]^4.
    let nz: i32 = if smoke { 4 } else { 8 };
    let z_step = (0.5 * PI) / f64::from(nz);
    let mut z4_min_all = f64::INFINITY;
    let mut z4_max_all = f64::NEG_INFINITY;
    let mut z4_best_k = [0.0_f64; 4];
    for mask in 1_u32..16_u32 {
        let s = [
            if (mask & 1) != 0 { PI } else { 0.0 },
            if (mask & 2) != 0 { PI } else { 0.0 },
            if (mask & 4) != 0 { PI } else { 0.0 },
            if (mask & 8) != 0 { PI } else { 0.0 },
        ];
        for i0 in -nz..=nz {
            let k0 = f64::from(i0) * z_step;
            for i1 in -nz..=nz {
                let k1 = f64::from(i1) * z_step;
                for i2 in -nz..=nz {
                    let k2 = f64::from(i2) * z_step;
                    for i3 in -nz..=nz {
                        let k3 = f64::from(i3) * z_step;
                        let v = laplacian_z4([k0 + s[0], k1 + s[1], k2 + s[2], k3 + s[3]]);
                        if v < z4_min_all {
                            z4_min_all = v;
                            z4_best_k = [k0 / PI, k1 / PI, k2 / PI, k3 / PI];
                        }
                        if v > z4_max_all {
                            z4_max_all = v;
                        }
                    }
                }
            }
        }
    }
    alias_rows.push(AliasCoercivityRow {
        lattice: "Z4".to_string(),
        alias_label: "all_15_nonzero_aliases".to_string(),
        eigenvalue_at_origin: 4.0,
        min_eigenvalue_over_coarse_bz: clean_zero(z4_min_all),
        max_eigenvalue_over_coarse_bz: clean_zero(z4_max_all),
        minimizer_k_over_pi: [
            clean_zero(z4_best_k[0]),
            clean_zero(z4_best_k[1]),
            clean_zero(z4_best_k[2]),
            clean_zero(z4_best_k[3]),
        ],
    });

    // Deterministic verification of the 1-line sum-of-products algebraic identity on a rational grid.
    let mut id_max_res = 0.0_f64;
    let pts = [-1.0_f64, -0.5, -0.25, 0.0, 0.25, 0.5, 0.75, 1.0];
    for &a in &pts {
        for &b in &pts {
            for &c in &pts {
                for &d in &pts {
                    let lhs = 1.0 - a * b - c * d + (a + b) * (c + d);
                    let rhs =
                        (1.0 - a * b) * (1.0 - c * d) + a * c * (1.0 - b * d) + a * d + b * c
                            + b * d;
                    id_max_res = id_max_res.max((lhs - rhs).abs());
                }
            }
        }
    }

    // Exact BigRational condition-number arithmetic.
    let d4_min_q = BigRational::new(BigInt::from(10), BigInt::from(3));
    let d4_max_q = BigRational::new(BigInt::from(16), BigInt::from(3));
    let d4_kappa_q = &d4_max_q / &d4_min_q;
    let z4_min_q = BigRational::from_integer(BigInt::from(2));
    let z4_max_q = BigRational::from_integer(BigInt::from(16));
    let z4_kappa_q = &z4_max_q / &z4_min_q;
    let ratio_q = &z4_kappa_q / &d4_kappa_q;

    let sqrt2 = std::f64::consts::SQRT_2;
    let normalization_rows = vec![
        NormalizationComparisonRow {
            normalization: "integer_coords_vol_d4_eq_2".to_string(),
            d4_lambda_min: clean_zero(10.0 / 3.0),
            z4_lambda_min: 2.0,
            ratio_d4_over_z4: clean_zero((10.0 / 3.0) / 2.0),
        },
        NormalizationComparisonRow {
            normalization: "unit_4_volume_vol_eq_1".to_string(),
            d4_lambda_min: clean_zero((10.0 / 3.0) * sqrt2),
            z4_lambda_min: 2.0,
            ratio_d4_over_z4: clean_zero((10.0 / 3.0) * sqrt2 / 2.0),
        },
        NormalizationComparisonRow {
            normalization: "unit_nearest_neighbor_edge".to_string(),
            d4_lambda_min: clean_zero(20.0 / 3.0),
            z4_lambda_min: 2.0,
            ratio_d4_over_z4: clean_zero((20.0 / 3.0) / 2.0),
        },
    ];

    BalabanCoercivityAudit {
        d4_nonzero_alias_count: 3,
        z4_nonzero_alias_count: 15,
        d4_exact_lambda_min_rational: format!("{}/{}", d4_min_q.numer(), d4_min_q.denom()),
        d4_exact_lambda_max_rational: format!("{}/{}", d4_max_q.numer(), d4_max_q.denom()),
        d4_exact_kappa_rational: format!("{}/{}", d4_kappa_q.numer(), d4_kappa_q.denom()),
        z4_exact_lambda_min_rational: format!("{}", z4_min_q.numer()),
        z4_exact_lambda_max_rational: format!("{}", z4_max_q.numer()),
        z4_exact_kappa_rational: format!("{}", z4_kappa_q.numer()),
        exact_condition_compression_ratio: format!("{}", ratio_q.numer()),
        algebraic_identity_max_residual: clean_zero(id_max_res),
        alias_rows,
        z4_all_15_aliases_min: clean_zero(z4_min_all),
        z4_all_15_aliases_max: clean_zero(z4_max_all),
        normalization_rows,
    }
}
