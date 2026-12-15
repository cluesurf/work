use std::f64::consts::PI;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::Serialize;

use crate::d4_rp::clean_zero;
use crate::hurwitz_decimation::{hk_u_exact, wilson_u_exact};
use crate::kotecky_preiss::build_su3_weyl_grid;

#[derive(Debug, Clone, Serialize)]
pub struct SpinOneLogCoeffRow {
    pub n_decimation: usize,
    pub exact_rational: String,
    pub float_value: f64,
    pub strictly_negative: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct ExactRationalFractionalWitness {
    pub description: String,
    pub n_decimation: usize,
    pub r_rational: String,
    pub twice_spin_m: usize,
    pub exact_rational: String,
    pub float_value: f64,
    pub strictly_negative: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct FiniteBetaQuadratureRow {
    pub quad_points: usize,
    pub beta_zero: f64,
    pub r_power: f64,
    pub u_eleven_halves: f64,
    pub u_thirteen_halves: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HeatKernelFractionalRow {
    pub beta: f64,
    pub r_power: f64,
    pub min_character_ratio: f64,
    pub u_three_halves: f64,
    pub has_negative_character: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct OverlapGapRow {
    pub group: String,
    pub matched_continuum_coupling: f64,
    pub per_plaquette_d4: f64,
    pub per_plaquette_z4: f64,
    pub per_plaquette_ratio_d4_over_z4: f64,
    pub per_four_volume_d4: f64,
    pub per_four_volume_z4: f64,
    pub per_four_volume_ratio_d4_over_z4: f64,
    pub compression_factor_z4_over_d4: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TomboulisObstructionAudit {
    pub spin_one_log_coefficients: Vec<SpinOneLogCoeffRow>,
    pub exact_rational_witnesses: Vec<ExactRationalFractionalWitness>,
    pub integer_r2_all_positive_up_to_m10_d4: bool,
    pub integer_r2_all_positive_up_to_m10_z4: bool,
    pub finite_beta_quadrature_convergence: Vec<FiniteBetaQuadratureRow>,
    pub heat_kernel_fractional_rows: Vec<HeatKernelFractionalRow>,
    pub su2_overlap_gap_rows: Vec<OverlapGapRow>,
    pub su3_overlap_gap_rows: Vec<OverlapGapRow>,
}

fn big_factorial(n: usize) -> BigInt {
    let mut acc = BigInt::one();
    for k in 2..=n {
        acc *= BigInt::from(k);
    }
    acc
}

fn big_pow_u(base: &BigRational, exp: usize) -> BigRational {
    let mut acc = BigRational::one();
    for _ in 0..exp {
        acc *= base;
    }
    acc
}

/// Exact `BigRational` J.C.P. Miller series recurrence computing
/// `c_{m/2} = [z^m] (1 + sum_{k>=1} (k+1) (2^k / (k+1)!)^n z^k)^r / (m + 1)`.
pub fn exact_fractional_character_series(
    n_decimation: usize,
    r_val: &BigRational,
    m_max: usize,
) -> Vec<BigRational> {
    let mut b = Vec::with_capacity(m_max + 1);
    b.push(BigRational::one());
    for k in 1..=m_max {
        let num = BigInt::from(1_u64 << k);
        let den = big_factorial(k + 1);
        let u_k = big_pow_u(&BigRational::new(num, den), n_decimation);
        b.push(BigRational::from_integer(BigInt::from(k + 1)) * u_k);
    }

    let one = BigRational::one();
    let r_plus_one = r_val + &one;
    let mut g = Vec::with_capacity(m_max + 1);
    g.push(BigRational::one());
    for m in 1..=m_max {
        let mut acc = BigRational::zero();
        let m_rat = BigRational::from_integer(BigInt::from(m));
        for k in 1..=m {
            let k_rat = BigRational::from_integer(BigInt::from(k));
            let coeff = &k_rat * &r_plus_one - &m_rat;
            acc += coeff * &b[k] * &g[m - k];
        }
        g.push(acc / m_rat);
    }

    (0..=m_max)
        .map(|m| &g[m] / BigRational::from_integer(BigInt::from(m + 1)))
        .collect()
}

fn format_rational(q: &BigRational) -> String {
    if q.denom().is_one() {
        format!("{}", q.numer())
    } else {
        format!("{}/{}", q.numer(), q.denom())
    }
}

fn log_z1_su2(beta: f64, quad_n: usize) -> f64 {
    let h = PI / (quad_n as f64);
    let mut s_vals = Vec::with_capacity(quad_n);
    let mut sin2 = Vec::with_capacity(quad_n);
    let mut sm = f64::NEG_INFINITY;
    for k in 0..quad_n {
        let th = (k as f64 + 0.5) * h;
        let s = beta * th.cos();
        sm = sm.max(s);
        s_vals.push(s);
        sin2.push(th.sin().powi(2));
    }
    let z = (2.0 / PI)
        * h
        * s_vals
            .iter()
            .zip(sin2.iter())
            .map(|(&s, &s2)| (s - sm).exp() * s2)
            .sum::<f64>();
    z.ln() + sm
}

fn project_su2_from_log_grid(log_f: &[f64], m_max: usize) -> Vec<f64> {
    let quad_n = log_f.len();
    let h = PI / (quad_n as f64);
    let lmax = log_f.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let mut f_sin = Vec::with_capacity(quad_n);
    let mut thetas = Vec::with_capacity(quad_n);
    let mut sins = Vec::with_capacity(quad_n);
    for (k, &lf) in log_f.iter().enumerate() {
        let th = (k as f64 + 0.5) * h;
        let s = th.sin();
        thetas.push(th);
        sins.push(s);
        f_sin.push((lf - lmax).exp() * s);
    }
    let c0 = (2.0 / PI)
        * h
        * f_sin
            .iter()
            .zip(sins.iter())
            .map(|(&fs, &s)| fs * s)
            .sum::<f64>();
    let mut us = Vec::with_capacity(m_max + 1);
    us.push(1.0);
    for m in 1..=m_max {
        let cm = (2.0 / PI)
            * h
            * f_sin
                .iter()
                .zip(thetas.iter())
                .map(|(&fs, &th)| fs * (((m + 1) as f64) * th).sin())
                .sum::<f64>()
            / ((m + 1) as f64);
        us.push(cm / c0);
    }
    us
}

pub fn run_tomboulis_obstruction_audit(smoke: bool) -> TomboulisObstructionAudit {
    // 1. Exact spin-1 logarithm coefficient a_1 = 3*(2/3)^n - 2.
    let two_thirds = BigRational::new(BigInt::from(2), BigInt::from(3));
    let three = BigRational::from_integer(BigInt::from(3));
    let two = BigRational::from_integer(BigInt::from(2));
    let spin_one_log_coefficients = [1_usize, 2, 3, 4]
        .iter()
        .map(|&n| {
            let val = &three * big_pow_u(&two_thirds, n) - &two;
            SpinOneLogCoeffRow {
                n_decimation: n,
                exact_rational: format_rational(&val),
                float_value: clean_zero(val.to_f64().unwrap_or(0.0)),
                strictly_negative: val.is_negative(),
            }
        })
        .collect();

    // 2. Exact rational fractional-r negative-character witnesses.
    let witness_specs = [
        ("D4 (n=2), r=1/4, j=1", 2_usize, 1_i64, 4_i64, 2_usize),
        ("Z4 (n=4), r=1/2, j=1", 4, 1, 2, 2),
        ("Z4 (n=4), r=3/2, j=5/2", 4, 3, 2, 5),
        ("D4 (n=2), r=5/4, j=7/2", 2, 5, 4, 7),
        ("D4 (n=2), r=3/2, j=9/2", 2, 3, 2, 9),
    ];
    let exact_rational_witnesses = witness_specs
        .iter()
        .map(|&(desc, n_dec, rn, rd, m_t)| {
            let r_rat = BigRational::new(BigInt::from(rn), BigInt::from(rd));
            let series = exact_fractional_character_series(n_dec, &r_rat, m_t);
            let c = &series[m_t];
            ExactRationalFractionalWitness {
                description: desc.to_string(),
                n_decimation: n_dec,
                r_rational: format_rational(&r_rat),
                twice_spin_m: m_t,
                exact_rational: format_rational(c),
                float_value: clean_zero(c.to_f64().unwrap_or(0.0)),
                strictly_negative: c.is_negative(),
            }
        })
        .collect();

    // Positive controls: integer r = 2 preserves strict positivity up to m = 10.
    let r_two = BigRational::from_integer(BigInt::from(2));
    let integer_r2_all_positive_up_to_m10_d4 = exact_fractional_character_series(2, &r_two, 10)
        .iter()
        .all(|c| c.is_positive());
    let integer_r2_all_positive_up_to_m10_z4 = exact_fractional_character_series(4, &r_two, 10)
        .iter()
        .all(|c| c.is_positive());

    // 3. Finite-beta quadrature convergence at beta_0 = 2.0 (2*beta = 4.0), n = 2, r = 1.10.
    let u_w4 = wilson_u_exact(4.0, 60);
    let u1_dec: Vec<f64> = u_w4.iter().map(|&u| u * u).collect();
    let quad_sizes: &[usize] = if smoke {
        &[400, 800]
    } else {
        &[400, 800, 1600]
    };
    let mut finite_beta_quadrature_convergence = Vec::new();
    for &nq in quad_sizes {
        let h = PI / (nq as f64);
        let mut fr_sin = Vec::with_capacity(nq);
        let mut thetas = Vec::with_capacity(nq);
        let mut sins = Vec::with_capacity(nq);
        for k in 0..nq {
            let th = (k as f64 + 0.5) * h;
            let s = th.sin();
            let mut f1 = 0.0_f64;
            for (m, &um) in u1_dec.iter().enumerate() {
                f1 += ((m + 1) as f64) * um * (((m + 1) as f64) * th).sin();
            }
            f1 /= s;
            let fr = f1.powf(1.1);
            thetas.push(th);
            sins.push(s);
            fr_sin.push(fr * s);
        }
        let c0 = (2.0 / PI)
            * h
            * fr_sin
                .iter()
                .zip(sins.iter())
                .map(|(&v, &s)| v * s)
                .sum::<f64>();
        let c_11 = (2.0 / PI)
            * h
            * fr_sin
                .iter()
                .zip(thetas.iter())
                .map(|(&v, &th)| v * (12.0 * th).sin())
                .sum::<f64>()
            / (12.0 * c0);
        let c_13 = (2.0 / PI)
            * h
            * fr_sin
                .iter()
                .zip(thetas.iter())
                .map(|(&v, &th)| v * (14.0 * th).sin())
                .sum::<f64>()
            / (14.0 * c0);
        finite_beta_quadrature_convergence.push(FiniteBetaQuadratureRow {
            quad_points: nq,
            beta_zero: 2.0,
            r_power: 1.1,
            u_eleven_halves: clean_zero(c_11),
            u_thirteen_halves: clean_zero(c_13),
        });
    }

    // 4. Heat-kernel F_HK(U; beta)^r fractional-power breakdown vs r = 2 positive control.
    let hk_nq = if smoke { 400 } else { 600 };
    let hk_h = PI / (hk_nq as f64);
    let mut heat_kernel_fractional_rows = Vec::new();
    for &beta in &[0.5_f64, 1.0, 2.0] {
        let u_hk = hk_u_exact(beta, 59);
        let mut log_fhk = Vec::with_capacity(hk_nq);
        for k in 0..hk_nq {
            let th = (k as f64 + 0.5) * hk_h;
            let s = th.sin();
            let mut fv = 0.0_f64;
            for (m, &um) in u_hk.iter().enumerate() {
                fv += ((m + 1) as f64) * um * (((m + 1) as f64) * th).sin();
            }
            log_fhk.push((fv / s).ln());
        }
        for &rf in &[0.5_f64, 1.25, 1.5, 2.0] {
            let scaled: Vec<f64> = log_fhk.iter().map(|&lf| rf * lf).collect();
            let u_r = project_su2_from_log_grid(&scaled, 40);
            let min_u = u_r.iter().copied().fold(f64::INFINITY, f64::min);
            heat_kernel_fractional_rows.push(HeatKernelFractionalRow {
                beta: clean_zero(beta),
                r_power: clean_zero(rf),
                min_character_ratio: clean_zero(min_u),
                u_three_halves: clean_zero(u_r[3]),
                has_negative_character: min_u < -1e-12,
            });
        }
    }

    // 5. Exact SU(2) and SU(3) single-step Tomboulis overlap-convexity gap tables.
    let ov_nq = if smoke { 400 } else { 600 };
    let su2_overlap_gap_rows = [0.5_f64, 1.0, 2.0, 3.0, 4.0, 8.0]
        .iter()
        .map(|&g_inv4| {
            let b_z4 = g_inv4;
            let b_d4 = 0.5 * g_inv4;
            let gp_d4 = 0.5 * log_z1_su2(2.0 * b_d4, ov_nq) - log_z1_su2(b_d4, ov_nq);
            let gp_z4 = 0.25 * log_z1_su2(4.0 * b_z4, ov_nq) - log_z1_su2(b_z4, ov_nq);
            let gv_d4 = 16.0 * gp_d4;
            let gv_z4 = 6.0 * gp_z4;
            OverlapGapRow {
                group: "SU(2)".to_string(),
                matched_continuum_coupling: clean_zero(g_inv4),
                per_plaquette_d4: clean_zero(gp_d4),
                per_plaquette_z4: clean_zero(gp_z4),
                per_plaquette_ratio_d4_over_z4: clean_zero(gp_d4 / gp_z4),
                per_four_volume_d4: clean_zero(gv_d4),
                per_four_volume_z4: clean_zero(gv_z4),
                per_four_volume_ratio_d4_over_z4: clean_zero(gv_d4 / gv_z4),
                compression_factor_z4_over_d4: clean_zero(gv_z4 / gv_d4),
            }
        })
        .collect();

    let n3 = if smoke { 48 } else { 80 };
    let su3_grid = build_su3_weyl_grid(n3);
    let su3_overlap_gap_rows = [1.0_f64, 2.0, 4.0, 6.0]
        .iter()
        .map(|&g_inv6| {
            let b_z4 = g_inv6;
            let b_d4 = 0.5 * g_inv6;
            let gp_d4 = 0.5 * su3_grid.log_z1(2.0 * b_d4) - su3_grid.log_z1(b_d4);
            let gp_z4 = 0.25 * su3_grid.log_z1(4.0 * b_z4) - su3_grid.log_z1(b_z4);
            let gv_d4 = 16.0 * gp_d4;
            let gv_z4 = 6.0 * gp_z4;
            OverlapGapRow {
                group: "SU(3)".to_string(),
                matched_continuum_coupling: clean_zero(g_inv6),
                per_plaquette_d4: clean_zero(gp_d4),
                per_plaquette_z4: clean_zero(gp_z4),
                per_plaquette_ratio_d4_over_z4: clean_zero(gp_d4 / gp_z4),
                per_four_volume_d4: clean_zero(gv_d4),
                per_four_volume_z4: clean_zero(gv_z4),
                per_four_volume_ratio_d4_over_z4: clean_zero(gv_d4 / gv_z4),
                compression_factor_z4_over_d4: clean_zero(gv_z4 / gv_d4),
            }
        })
        .collect();

    TomboulisObstructionAudit {
        spin_one_log_coefficients,
        exact_rational_witnesses,
        integer_r2_all_positive_up_to_m10_d4,
        integer_r2_all_positive_up_to_m10_z4,
        finite_beta_quadrature_convergence,
        heat_kernel_fractional_rows,
        su2_overlap_gap_rows,
        su3_overlap_gap_rows,
    }
}
