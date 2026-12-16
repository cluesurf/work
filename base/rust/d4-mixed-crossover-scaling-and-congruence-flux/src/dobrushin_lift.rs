#![forbid(unsafe_code)]
#![deny(warnings)]

use std::f64::consts::PI;

use num_bigint::BigInt;
use num_rational::Ratio;
use num_traits::{One, ToPrimitive, Zero};
use serde::Serialize;

type BigRat = Ratio<BigInt>;

#[derive(Debug, Clone, Copy, Serialize)]
pub struct Interval {
    pub lo: f64,
    pub hi: f64,
}

impl Interval {
    pub fn from_big_rat_bounds(lo_rat: &BigRat, hi_rat: &BigRat) -> Self {
        assert!(lo_rat <= hi_rat, "invalid exact rational interval");
        let lo = lo_rat.to_f64().expect("finite").next_down().next_down();
        let hi = hi_rat.to_f64().expect("finite").next_up().next_up();
        Self { lo, hi }
    }
}

/// Exact `BigRat` enclosure `[lo, hi]` for modified Bessel `I_n(x)` at rational `x > 0`.
pub fn bessel_i_exact_bounds(n: usize, x: &BigRat, min_terms: usize) -> (BigRat, BigRat) {
    let half = x / BigInt::from(2);
    let half_sq = &half * &half;

    let mut fact_n = BigInt::one();
    for j in 2..=n {
        fact_n *= BigInt::from(j);
    }
    let mut term = BigRat::one();
    for _ in 0..n {
        term *= &half;
    }
    term /= fact_n;

    let mut sum = BigRat::zero();
    let mut k = 0_usize;
    let half_rat = BigRat::new(BigInt::from(1), BigInt::from(2));
    loop {
        sum += &term;
        let next_k = k + 1;
        let denom_step = BigInt::from(next_k) * BigInt::from(n + next_k);
        let ratio = &half_sq / BigRat::from_integer(denom_step);
        let next_term = &term * &ratio;
        if k + 1 >= min_terms && ratio <= half_rat {
            let hi = &sum + &next_term * BigInt::from(2);
            return (sum, hi);
        }
        term = next_term;
        k = next_k;
    }
}

/// Exact `BigRat` enclosure `[lo, hi]` for `exp(x)` at rational `x >= 0`.
fn exp_exact_bounds(x: &BigRat, min_terms: usize) -> (BigRat, BigRat) {
    let mut sum = BigRat::zero();
    let mut term = BigRat::one();
    let mut k = 0_usize;
    let half_rat = BigRat::new(BigInt::from(1), BigInt::from(2));
    loop {
        sum += &term;
        let next_k = k + 1;
        let ratio = x / BigInt::from(next_k);
        let next_term = &term * &ratio;
        if k + 1 >= min_terms && ratio <= half_rat {
            let hi = &sum + &next_term * BigInt::from(2);
            return (sum, hi);
        }
        term = next_term;
        k = next_k;
    }
}

/// Exact rational enclosure for `SU(2)` polymer sup-norm `M(beta) = beta * exp(beta) / (2 I_1(beta)) - 1`.
fn certified_su2_sup_norm(beta: &BigRat) -> Interval {
    if beta.is_zero() {
        return Interval { lo: 0.0, hi: 0.0 };
    }
    let (e_lo, e_hi) = exp_exact_bounds(beta, 28);
    let (i1_lo, i1_hi) = bessel_i_exact_bounds(1, beta, 22);
    let two = BigInt::from(2);
    let lo = (beta * &e_lo) / (&i1_hi * &two) - BigRat::one();
    let hi = (beta * &e_hi) / (&i1_lo * &two) - BigRat::one();
    Interval::from_big_rat_bounds(&lo, &hi)
}

/// Exact rational enclosure for the transverse `S^3` vMF variance `Var_kappa(u_1) = I_2(kappa) / (kappa I_1(kappa))`.
fn certified_vmf_transverse_variance(kappa: &BigRat) -> Interval {
    if kappa.is_zero() {
        return Interval { lo: 0.25, hi: 0.25 };
    }
    let (i1_lo, i1_hi) = bessel_i_exact_bounds(1, kappa, 24);
    let (i2_lo, i2_hi) = bessel_i_exact_bounds(2, kappa, 24);
    let lo = &i2_lo / (kappa * &i1_hi);
    let hi = &i2_hi / (kappa * &i1_lo);
    Interval::from_big_rat_bounds(&lo, &hi)
}

/// Exact rational enclosure for the longitudinal `S^3` vMF variance
/// `Var_kappa(u_0) = 1 - (3/kappa)(I_2/I_1) - (I_2/I_1)^2`.
fn certified_vmf_longitudinal_variance(kappa: &BigRat) -> Interval {
    if kappa.is_zero() {
        return Interval { lo: 0.25, hi: 0.25 };
    }
    let (i1_lo, i1_hi) = bessel_i_exact_bounds(1, kappa, 24);
    let (i2_lo, i2_hi) = bessel_i_exact_bounds(2, kappa, 24);
    let u_lo = &i2_lo / &i1_hi;
    let u_hi = &i2_hi / &i1_lo;
    let three = BigInt::from(3);
    let lo = BigRat::one() - (&u_hi * &three) / kappa - &u_hi * &u_hi;
    let hi = BigRat::one() - (&u_lo * &three) / kappa - &u_lo * &u_lo;
    Interval::from_big_rat_bounds(&lo, &hi)
}

#[derive(Debug, Clone, Serialize)]
pub struct VmfVarianceRow {
    pub kappa: f64,
    pub var_u1_transverse: Interval,
    pub var_u0_longitudinal: Interval,
    pub longitudinal_w1_geodesic_quad: f64,
    pub barta_poincare_gap_floor: f64,
    pub w1_lipschitz_bound_1_over_2sqrt3: f64,
    pub satisfies_quarter_variance_ceiling: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct DobrushinLiftAudit {
    pub d4_axial_positive_directions_total: usize,
    pub d4_axial_fixed_directions: usize,
    pub d4_type_a_oblique_directions: usize,
    pub d4_type_b_orthogonal_directions: usize,
    pub d4_axial_matrix_2x2: [[usize; 2]; 2],
    pub d4_axial_perron_frobenius_radius: f64,
    pub d4_axial_perron_eigenvector_va_over_vb: f64,
    pub z4_axial_degree: usize,
    pub s3_barta_poincare_gap_floor_all_kappa: f64,
    pub s3_w1_dobrushin_lipschitz_const: f64,
    pub vmf_variance_rows: Vec<VmfVarianceRow>,
    pub baseline_kp_beta_d4_lo: f64,
    pub baseline_kp_beta_z4_hi: f64,
    pub dobrushin_axial_beta_d4_cert_lo: f64,
    pub dobrushin_axial_beta_d4_exact_float: f64,
    pub dobrushin_wedge_beta_d4_cert_lo: f64,
    pub dobrushin_wedge_beta_d4_exact_float: f64,
    pub dobrushin_axial_beta_z4_cert_hi: f64,
    pub dobrushin_axial_beta_z4_exact_float: f64,
    pub matched_continuum_d4_axial_cert_lo: f64,
    pub matched_continuum_d4_wedge_cert_lo: f64,
    pub matched_continuum_d4_over_z4_axial_ratio: f64,
    pub matched_continuum_d4_over_z4_exact_7_over_1_plus_sqrt7: f64,
    pub lift_factor_axial_over_1step_kp: f64,
    pub lift_factor_wedge_over_1step_kp: f64,
    pub old_uncertified_window_d4: [f64; 2],
    pub new_uncertified_window_d4_axial: [f64; 2],
    pub new_uncertified_window_d4_wedge: [f64; 2],
    pub new_uncertified_window_matched_continuum: [f64; 2],
}

/// Verify the exact `2 x 2` 1D-axial-gauge link-incidence matrix `[[8, 6], [16, 0]]` directly
/// from the 24 roots of `D_4` with axial direction `r_0 = (1, 1, 0, 0)`.
fn verify_d4_axial_incidence_matrix() -> (usize, usize, usize, [[usize; 2]; 2]) {
    let mut roots_24 = Vec::with_capacity(24);
    for mu in 0..4 {
        for nu in (mu + 1)..4 {
            for s1 in [-1_i32, 1] {
                for s2 in [-1_i32, 1] {
                    let mut r = [0_i32; 4];
                    r[mu] = s1;
                    r[nu] = s2;
                    roots_24.push(r);
                }
            }
        }
    }
    assert_eq!(roots_24.len(), 24);

    let r0 = [1_i32, 1, 0, 0];
    let dot = |a: [i32; 4], b: [i32; 4]| -> i32 {
        a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]
    };
    let kind = |r: [i32; 4]| -> usize {
        match dot(r, r0).abs() {
            2 => 0, // axial (fixed to I)
            1 => 1, // Type A (oblique)
            0 => 2, // Type B (orthogonal)
            _ => unreachable!("D4 root dot products lie in {{-2, -1, 0, 1, 2}}"),
        }
    };

    let mut pos_counts = [0_usize; 3];
    for &r in &roots_24 {
        // Pick canonical positive representative: first nonzero entry > 0
        let first_nz = r.iter().copied().find(|&x| x != 0).unwrap();
        if first_nz > 0 {
            pos_counts[kind(r)] += 1;
        }
    }
    assert_eq!(pos_counts, [1, 8, 3]);

    // Count neighbor types (A, B) for every Type A link and every Type B link.
    // Every triangle containing link `e` corresponds to a root `r` with `r . e = 1`;
    // its two other links have root vectors `r` and `e - r` (all 8 triangles are distinct).
    let mut row_a: Option<[usize; 2]> = None;
    let mut row_b: Option<[usize; 2]> = None;
    for &e in &roots_24 {
        let ke = kind(e);
        if ke == 0 {
            continue;
        }
        let mut cnt = [0_usize; 2];
        let mut tri_count = 0_usize;
        for &r in &roots_24 {
            if dot(r, e) == 1 {
                tri_count += 1;
                let e_minus_r = [e[0] - r[0], e[1] - r[1], e[2] - r[2], e[3] - r[3]];
                for edge in [r, e_minus_r] {
                    match kind(edge) {
                        0 => {} // fixed axial link contributes 0 interdependence
                        1 => cnt[0] += 1,
                        2 => cnt[1] += 1,
                        _ => unreachable!(),
                    }
                }
            }
        }
        assert_eq!(tri_count, 8);
        if ke == 1 {
            if let Some(prev) = row_a {
                assert_eq!(prev, cnt);
            } else {
                row_a = Some(cnt);
            }
        } else if let Some(prev) = row_b {
            assert_eq!(prev, cnt);
        } else {
            row_b = Some(cnt);
        }
    }
    let mat = [row_a.unwrap(), row_b.unwrap()];
    assert_eq!(mat, [[8, 6], [16, 0]]);
    (pos_counts[0], pos_counts[1], pos_counts[2], mat)
}

/// High-precision numerical quadrature of longitudinal geodesic Wasserstein-1 slope
/// `Cov_kappa(-theta, cos theta)` on `S^3` (for comparison against the analytic `1/(2 sqrt(3))` bound).
fn longitudinal_w1_geodesic_quad(kappa: f64) -> f64 {
    let n = 2048_usize;
    let h = PI / (n as f64);
    let mut z = 0.0_f64;
    let mut e_th = 0.0_f64;
    let mut e_c = 0.0_f64;
    let mut e_th_c = 0.0_f64;
    for k in 0..n {
        let th = (k as f64 + 0.5) * h;
        let c = th.cos();
        let s = th.sin();
        let w = (kappa * c).exp() * s * s * h;
        z += w;
        e_th += w * th;
        e_c += w * c;
        e_th_c += w * th * c;
    }
    e_th /= z;
    e_c /= z;
    e_th_c /= z;
    -(e_th_c - e_th * e_c)
}

/// Exact rational upper bound `sqrt(n) <= hi` via integer Newton certification:
/// returns `BigRat` `r` with `r^2 >= n` (if `upper = true`) or `r^2 <= n` (if `upper = false`)
/// at denominator `10^12`.
fn exact_sqrt_rat_bound(n: u64, upper: bool) -> BigRat {
    let scale = BigInt::from(1_000_000_000_000_u64);
    let target = BigInt::from(n) * &scale * &scale;
    // Integer square root floor via Newton's method
    let mut x = BigInt::from(((n as f64).sqrt() * 1e12) as u128);
    loop {
        let next = (&x + &target / &x) / BigInt::from(2);
        if next >= x {
            break;
        }
        x = next;
    }
    while (&x + BigInt::one()) * (&x + BigInt::one()) <= target {
        x += BigInt::one();
    }
    while &x * &x > target {
        x -= BigInt::one();
    }
    if upper {
        if &x * &x < target {
            x += BigInt::one();
        }
        assert!(&x * &x >= target);
    } else {
        assert!(&x * &x <= target);
    }
    BigRat::new(x, scale)
}

pub fn run_dobrushin_lift_audit() -> DobrushinLiftAudit {
    let (n_fixed, n_a, n_b, mat) = verify_d4_axial_incidence_matrix();

    // Baseline 1-step KP thresholds from Track 5D (re-certified with exact BigRat bisection)
    let d4_kp_m_lo = 936.0 / 100_000.0;
    let z4_kp_m_hi = 115.0 / 10_000.0;
    let certify_beta_kp = |m_target: f64, want_below: bool| -> f64 {
        let mut lo = 0_i64;
        let mut hi = 100_000_i64;
        let scale = 1_000_000_i64;
        while lo + 1 < hi {
            let mid = (lo + hi) / 2;
            let beta = BigRat::new(BigInt::from(mid), BigInt::from(scale));
            let m_iv = certified_su2_sup_norm(&beta);
            let ok = if want_below { m_iv.hi < m_target } else { m_iv.lo < m_target };
            if ok { lo = mid; } else { hi = mid; }
        }
        if want_below { (lo as f64) / (scale as f64) } else { (hi as f64) / (scale as f64) }
    };
    let baseline_kp_d4_lo = certify_beta_kp(d4_kp_m_lo, true);
    let baseline_kp_z4_hi = certify_beta_kp(z4_kp_m_hi, false);

    // Exact BigRat brackets on sqrt(3) and sqrt(7)
    let sqrt3_lo = exact_sqrt_rat_bound(3, false);
    let sqrt3_hi = exact_sqrt_rat_bound(3, true);
    let sqrt7_hi = exact_sqrt_rat_bound(7, true);

    // 1D axial Dobrushin-Wasserstein threshold on D_4:
    //   rho_{D4} * (beta / (2 sqrt(3))) < 1  <=>  beta < (2 sqrt(3)) / (4 + 4 sqrt(7))
    // Certified rational lower bound: (2 * sqrt3_lo) / (4 + 4 * sqrt7_hi)
    let four = BigRat::from_integer(BigInt::from(4));
    let two = BigRat::from_integer(BigInt::from(2));
    let rho_d4_hi = &four + &four * &sqrt7_hi;
    let beta_d4_axial_lo_rat = (&two * &sqrt3_lo) / &rho_d4_hi;
    let beta_d4_axial_cert_lo = beta_d4_axial_lo_rat.to_f64().unwrap().next_down().next_down();

    // Certified rational upper bound on Z^4: beta < (2 sqrt(3)) / 14 = sqrt(3) / 7
    let seven = BigRat::from_integer(BigInt::from(7));
    let beta_z4_axial_hi_rat = &sqrt3_hi / &seven;
    let beta_z4_axial_cert_hi = beta_z4_axial_hi_rat.to_f64().unwrap().next_up().next_up();

    // 2-link axial-wedge Dobrushin-Shlosman threshold on D_4:
    //   1 - 7 c - 103 c^2 - 96 c^3 > 0  with c = beta / (2 sqrt(3)) <= beta / (2 sqrt3_lo)
    // Exact BigRat bisection at 1e-6 resolution:
    let beta_d4_wedge_cert_lo = {
        let mut lo = 0_i64;
        let mut hi = 500_000_i64;
        let scale = 1_000_000_i64;
        let c7 = BigRat::from_integer(BigInt::from(7));
        let c103 = BigRat::from_integer(BigInt::from(103));
        let c96 = BigRat::from_integer(BigInt::from(96));
        while lo + 1 < hi {
            let mid = (lo + hi) / 2;
            let beta = BigRat::new(BigInt::from(mid), BigInt::from(scale));
            let c_hi = &beta / (&two * &sqrt3_lo);
            let poly = BigRat::one()
                - &c7 * &c_hi
                - &c103 * &c_hi * &c_hi
                - &c96 * &c_hi * &c_hi * &c_hi;
            if poly > BigRat::zero() {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        (lo as f64) / (scale as f64)
    };

    // High-precision float reference values
    let rho_d4 = 4.0 + 4.0 * 7.0_f64.sqrt();
    let va_over_vb = (1.0 + 7.0_f64.sqrt()) / 4.0;
    let w1_const = 1.0 / (2.0 * 3.0_f64.sqrt());
    let beta_d4_axial_exact = (2.0 * 3.0_f64.sqrt()) / rho_d4;
    let beta_z4_axial_exact = 3.0_f64.sqrt() / 7.0;

    // Solve 1 - 7c - 103c^2 - 96c^3 = 0 in f64
    let c_wedge_exact = {
        let mut lo = 0.0_f64;
        let mut hi = 0.1_f64;
        for _ in 0..80 {
            let mid = 0.5 * (lo + hi);
            let val = 1.0 - 7.0 * mid - 103.0 * mid * mid - 96.0 * mid * mid * mid;
            if val > 0.0 { lo = mid; } else { hi = mid; }
        }
        0.5 * (lo + hi)
    };
    let beta_d4_wedge_exact = c_wedge_exact * 2.0 * 3.0_f64.sqrt();

    // Verify S^3 vMF variance ceiling across kappa in [0, 8]
    let kappa_grid: [i64; 7] = [0, 1, 2, 4, 8, 12, 20]; // in quarters (0.0 .. 5.0)
    let mut vmf_rows = Vec::with_capacity(kappa_grid.len());
    for &kq in &kappa_grid {
        let k_rat = BigRat::new(BigInt::from(kq), BigInt::from(4));
        let k_f = (kq as f64) / 4.0;
        let v1 = certified_vmf_transverse_variance(&k_rat);
        let v0 = certified_vmf_longitudinal_variance(&k_rat);
        let w1_long = longitudinal_w1_geodesic_quad(k_f);
        let quarter_ok = v1.hi <= 0.25 + 1e-12 && v0.hi <= 0.25 + 1e-12;
        assert!(quarter_ok, "S^3 vMF variance must remain <= 1/4 for all kappa >= 0");
        assert!(
            w1_long < w1_const,
            "Longitudinal geodesic W1 slope must stay strictly below 1/(2 sqrt(3))"
        );
        vmf_rows.push(VmfVarianceRow {
            kappa: k_f,
            var_u1_transverse: v1,
            var_u0_longitudinal: v0,
            longitudinal_w1_geodesic_quad: w1_long,
            barta_poincare_gap_floor: 3.0,
            w1_lipschitz_bound_1_over_2sqrt3: w1_const,
            satisfies_quarter_variance_ceiling: quarter_ok,
        });
    }

    let matched_d4_axial = 2.0 * beta_d4_axial_cert_lo;
    let matched_d4_wedge = 2.0 * beta_d4_wedge_cert_lo;
    let ratio_d4_over_z4 = matched_d4_axial / beta_z4_axial_cert_hi;
    let exact_ratio = 7.0 / (1.0 + 7.0_f64.sqrt());
    let beta_weak_d4 = 40.0_f64;

    DobrushinLiftAudit {
        d4_axial_positive_directions_total: n_fixed + n_a + n_b,
        d4_axial_fixed_directions: n_fixed,
        d4_type_a_oblique_directions: n_a,
        d4_type_b_orthogonal_directions: n_b,
        d4_axial_matrix_2x2: mat,
        d4_axial_perron_frobenius_radius: rho_d4,
        d4_axial_perron_eigenvector_va_over_vb: va_over_vb,
        z4_axial_degree: 14,
        s3_barta_poincare_gap_floor_all_kappa: 3.0,
        s3_w1_dobrushin_lipschitz_const: w1_const,
        vmf_variance_rows: vmf_rows,
        baseline_kp_beta_d4_lo: baseline_kp_d4_lo,
        baseline_kp_beta_z4_hi: baseline_kp_z4_hi,
        dobrushin_axial_beta_d4_cert_lo: beta_d4_axial_cert_lo,
        dobrushin_axial_beta_d4_exact_float: beta_d4_axial_exact,
        dobrushin_wedge_beta_d4_cert_lo: beta_d4_wedge_cert_lo,
        dobrushin_wedge_beta_d4_exact_float: beta_d4_wedge_exact,
        dobrushin_axial_beta_z4_cert_hi: beta_z4_axial_cert_hi,
        dobrushin_axial_beta_z4_exact_float: beta_z4_axial_exact,
        matched_continuum_d4_axial_cert_lo: matched_d4_axial,
        matched_continuum_d4_wedge_cert_lo: matched_d4_wedge,
        matched_continuum_d4_over_z4_axial_ratio: ratio_d4_over_z4,
        matched_continuum_d4_over_z4_exact_7_over_1_plus_sqrt7: exact_ratio,
        lift_factor_axial_over_1step_kp: beta_d4_axial_cert_lo / baseline_kp_d4_lo,
        lift_factor_wedge_over_1step_kp: beta_d4_wedge_cert_lo / baseline_kp_d4_lo,
        old_uncertified_window_d4: [baseline_kp_d4_lo, beta_weak_d4],
        new_uncertified_window_d4_axial: [beta_d4_axial_cert_lo, beta_weak_d4],
        new_uncertified_window_d4_wedge: [beta_d4_wedge_cert_lo, beta_weak_d4],
        new_uncertified_window_matched_continuum: [matched_d4_wedge, 2.0 * beta_weak_d4],
    }
}
