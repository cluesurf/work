//! Native `SU(2)` Weyl class-function character orthogonality, Clebsch-Gordan character product,
//! and exact arbitrary-precision rational power-series enclosures for modified Bessel functions
//! `I_0(beta)`, `I_1(beta)`, `I_2(beta)` and the single-plaquette ratio `u_1(beta) = I_2(beta) / I_1(beta)`.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};
use serde::Serialize;
use std::f64::consts::PI;

fn big_rat_from_i128(n: i128, d: i128) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn big_rat_to_f64(r: &BigRational) -> f64 {
    r.to_f64().unwrap_or_else(|| {
        let b_num = r.numer().bits() as i32;
        let b_den = r.denom().bits() as i32;
        let shift = (b_num.max(b_den) - 900).max(0) as u32;
        let n = (r.numer() >> shift).to_f64().unwrap_or(0.0);
        let d = (r.denom() >> shift).to_f64().unwrap_or(1.0);
        n / d
    })
}

fn big_factorial(n: usize) -> BigInt {
    let mut acc = BigInt::one();
    for k in 2..=n {
        acc *= BigInt::from(k);
    }
    acc
}

fn pow_big_rat(base: &BigRational, exp: usize) -> BigRational {
    let mut acc = BigRational::one();
    let mut b = base.clone();
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            acc *= &b;
        }
        e >>= 1;
        if e > 0 {
            b = &b * &b;
        }
    }
    acc
}

/// Evaluates `SU(2)` character `chi_{n/2}(theta) = U_n(cos theta)` via the exact Chebyshev recurrence.
pub fn su2_character(n: usize, theta: f64) -> f64 {
    if n == 0 {
        return 1.0;
    }
    let c = 2.0 * theta.cos();
    if n == 1 {
        return c;
    }
    let mut u_prev = 1.0;
    let mut u_curr = c;
    for _ in 2..=n {
        let u_next = c * u_curr - u_prev;
        u_prev = u_curr;
        u_curr = u_next;
    }
    u_curr
}

/// Exact `k`-th term of the modified Bessel series
/// `I_n(beta) = sum_{k >= 0} (beta / 2)^(2k + n) / (k! (k + n)!)`.
pub fn bessel_term_rat(order: usize, k: usize, beta: &BigRational) -> BigRational {
    let half_beta = beta / BigRational::from_integer(BigInt::from(2));
    let num_pow = pow_big_rat(&half_beta, 2 * k + order);
    let denom = big_factorial(k) * big_factorial(k + order);
    num_pow / BigRational::from_integer(denom)
}

/// Rigorous rational enclosure `[lower, upper]` for `I_n(beta)` (`beta > 0`) using `k_terms`
/// partial sum terms plus exact geometric tail bound `term_K / (1 - q)` whenever
/// `q = (beta / 2)^2 / ((K + 1) (K + 1 + n)) < 1`.
pub fn bessel_enclosure_rat(order: usize, beta: &BigRational, k_terms: usize) -> (BigRational, BigRational) {
    let mut partial = BigRational::zero();
    for k in 0..k_terms {
        partial += bessel_term_rat(order, k, beta);
    }
    let half_beta = beta / BigRational::from_integer(BigInt::from(2));
    let ratio_q = (&half_beta * &half_beta)
        / BigRational::from_integer(BigInt::from((k_terms + 1) * (k_terms + 1 + order)));
    assert!(
        ratio_q < BigRational::one(),
        "geometric tail ratio q must be strictly below 1"
    );
    let tail_lead = bessel_term_rat(order, k_terms, beta);
    let tail_upper = tail_lead / (BigRational::one() - ratio_q);
    let upper = &partial + &tail_upper;
    (partial, upper)
}

/// Rigorous rational enclosure `[u_lo, u_hi]` for `u_1(beta) = I_2(beta) / I_1(beta)` (`beta > 0`).
pub fn plaquette_ratio_enclosure_rat(beta: &BigRational, k_terms: usize) -> (BigRational, BigRational) {
    let (i1_lo, i1_hi) = bessel_enclosure_rat(1, beta, k_terms);
    let (i2_lo, i2_hi) = bessel_enclosure_rat(2, beta, k_terms);
    assert!(i1_lo > BigRational::zero());
    let u_lo = &i2_lo / &i1_hi;
    let u_hi = &i2_hi / &i1_lo;
    (u_lo, u_hi)
}

/// Simplifies a rational enclosure `[lo, hi]` into a clean decimal-grid rational bracket
/// `[floor(lo * scale) / scale, ceil(hi * scale) / scale]` that strictly contains `[lo, hi]`.
fn bracket_on_decimal_grid(lo: &BigRational, hi: &BigRational, scale: i128) -> (BigRational, BigRational) {
    let s = BigRational::from_integer(BigInt::from(scale));
    let lo_scaled = (lo * &s).floor().to_integer();
    let hi_scaled = (hi * &s).ceil().to_integer();
    let out_lo = BigRational::new(lo_scaled, BigInt::from(scale));
    let out_hi = BigRational::new(hi_scaled, BigInt::from(scale));
    assert!(out_lo <= *lo && *hi <= out_hi);
    (out_lo, out_hi)
}

#[derive(Debug, Clone, Serialize)]
pub struct BesselPlaquetteRow {
    pub beta: f64,
    pub beta_rational: String,
    pub k_terms: usize,
    pub i0_mid: f64,
    pub i1_mid: f64,
    pub i2_mid: f64,
    pub recurrence_residual: f64,
    pub u1_lower: f64,
    pub u1_upper: f64,
    pub u1_width: f64,
    pub u1_grid_lower_rational: String,
    pub u1_grid_upper_rational: String,
    pub beta_over_four: f64,
    pub satisfies_zero_lt_u1_lt_min_one_beta_over_four: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct HaarBesselReport {
    pub quadrature_nodes: usize,
    pub max_spin_twice: usize,
    pub weyl_measure_integral: f64,
    pub weyl_measure_error: f64,
    pub max_orthogonality_error: f64,
    pub max_clebsch_gordan_error: f64,
    pub max_sine_chebyshev_identity_error: f64,
    pub plaquette_ratio_rows: Vec<BesselPlaquetteRow>,
}

fn format_big_rat(r: &BigRational) -> String {
    if r.denom().is_one() {
        format!("{}", r.numer())
    } else {
        format!("{}/{}", r.numer(), r.denom())
    }
}

/// Runs the complete `SU(2)` Haar character orthogonality and modified Bessel rational enclosure audit.
pub fn run_haar_bessel_audit() -> HaarBesselReport {
    // Gauss-Chebyshev type-II quadrature on [0, pi]:
    // (2/pi) int_0^pi f(theta) sin^2(theta) dtheta = (2/(M+1)) sum_{k=1}^M sin^2(k pi/(M+1)) f(k pi/(M+1))
    // exact for all trig polynomials up to degree 2M - 1.
    let m_nodes = 64usize;
    let max_n = 6usize; // spins j = 0, 1/2, 1, 3/2, 2, 5/2, 3

    let mut weyl_sum = 0.0;
    for k in 1..=m_nodes {
        let theta = (k as f64) * PI / ((m_nodes + 1) as f64);
        weyl_sum += theta.sin().powi(2);
    }
    let weyl_integral = (2.0 / ((m_nodes + 1) as f64)) * weyl_sum;
    let weyl_error = (weyl_integral - 1.0).abs();

    let mut max_orth_err = 0.0f64;
    for m in 0..=max_n {
        for n in 0..=max_n {
            let mut acc = 0.0;
            for k in 1..=m_nodes {
                let theta = (k as f64) * PI / ((m_nodes + 1) as f64);
                let s2 = theta.sin().powi(2);
                acc += s2 * su2_character(m, theta) * su2_character(n, theta);
            }
            let val = (2.0 / ((m_nodes + 1) as f64)) * acc;
            let expected = if m == n { 1.0 } else { 0.0 };
            max_orth_err = max_orth_err.max((val - expected).abs());
        }
    }

    let mut max_cg_err = 0.0f64;
    let mut max_sin_err = 0.0f64;
    for sample in 0..=200 {
        let theta = (sample as f64) * PI / 200.0;
        for n in 0..=max_n {
            let lhs = theta.sin() * su2_character(n, theta);
            let rhs = (((n + 1) as f64) * theta).sin();
            max_sin_err = max_sin_err.max((lhs - rhs).abs());
            if n >= 1 {
                let cg_lhs = su2_character(1, theta) * su2_character(n, theta);
                let cg_rhs = su2_character(n - 1, theta) + su2_character(n + 1, theta);
                max_cg_err = max_cg_err.max((cg_lhs - cg_rhs).abs());
            }
        }
    }

    let beta_specs: &[(i128, i128, usize)] = &[
        (2, 5, 10),   // 0.4
        (4, 5, 10),   // 0.8
        (1, 1, 10),   // 1.0
        (3, 2, 12),   // 1.5
        (2, 1, 12),   // 2.0
        (3, 1, 14),   // 3.0
        (4, 1, 16),   // 4.0
        (5, 1, 18),   // 5.0
        (6, 1, 20),   // 6.0
    ];

    let mut rows = Vec::with_capacity(beta_specs.len());
    for &(bn, bd, k_terms) in beta_specs {
        let beta = big_rat_from_i128(bn, bd);
        let (i0_lo, i0_hi) = bessel_enclosure_rat(0, &beta, k_terms);
        let (i1_lo, i1_hi) = bessel_enclosure_rat(1, &beta, k_terms);
        let (i2_lo, i2_hi) = bessel_enclosure_rat(2, &beta, k_terms);
        let (u_lo, u_hi) = plaquette_ratio_enclosure_rat(&beta, k_terms);
        let (grid_lo, grid_hi) = bracket_on_decimal_grid(&u_lo, &u_hi, 10_000);

        let i0_mid = 0.5 * (big_rat_to_f64(&i0_lo) + big_rat_to_f64(&i0_hi));
        let i1_mid = 0.5 * (big_rat_to_f64(&i1_lo) + big_rat_to_f64(&i1_hi));
        let i2_mid = 0.5 * (big_rat_to_f64(&i2_lo) + big_rat_to_f64(&i2_hi));
        let beta_f = big_rat_to_f64(&beta);
        let rec_res = ((i0_mid - i2_mid) - (2.0 / beta_f) * i1_mid).abs();
        let u_lo_f = big_rat_to_f64(&u_lo);
        let u_hi_f = big_rat_to_f64(&u_hi);
        let beta_over_four = beta_f / 4.0;
        let satisfies = u_lo > BigRational::zero()
            && u_hi < BigRational::one()
            && u_hi < (&beta / BigRational::from_integer(BigInt::from(4)));

        assert!(satisfies, "u_1(beta) must satisfy 0 < u_1(beta) < min(1, beta / 4)");

        rows.push(BesselPlaquetteRow {
            beta: beta_f,
            beta_rational: format_big_rat(&beta),
            k_terms,
            i0_mid,
            i1_mid,
            i2_mid,
            recurrence_residual: rec_res,
            u1_lower: u_lo_f,
            u1_upper: u_hi_f,
            u1_width: u_hi_f - u_lo_f,
            u1_grid_lower_rational: format_big_rat(&grid_lo),
            u1_grid_upper_rational: format_big_rat(&grid_hi),
            beta_over_four,
            satisfies_zero_lt_u1_lt_min_one_beta_over_four: satisfies,
        });
    }

    HaarBesselReport {
        quadrature_nodes: m_nodes,
        max_spin_twice: max_n,
        weyl_measure_integral: weyl_integral,
        weyl_measure_error: weyl_error,
        max_orthogonality_error: max_orth_err,
        max_clebsch_gordan_error: max_cg_err,
        max_sine_chebyshev_identity_error: max_sin_err,
        plaquette_ratio_rows: rows,
    }
}
