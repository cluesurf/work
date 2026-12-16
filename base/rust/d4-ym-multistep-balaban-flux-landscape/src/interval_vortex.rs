#![forbid(unsafe_code)]
#![deny(warnings)]

use num_bigint::BigInt;
use num_rational::Ratio;
use num_traits::{One, ToPrimitive, Zero};
use serde::Serialize;

type BigRat = Ratio<BigInt>;

/// Directed-rounding / exact-enclosure interval `[lo, hi]` with `lo <= hi`.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct Interval {
    pub lo: f64,
    pub hi: f64,
}

impl Interval {
    #[inline]
    pub fn new(lo: f64, hi: f64) -> Self {
        assert!(lo <= hi, "invalid interval [{lo}, {hi}]");
        Self { lo, hi }
    }

    /// Convert an exact `BigRat` into a guaranteed outward-rounded `f64` enclosure.
    pub fn from_big_rat(r: &BigRat) -> Self {
        let approx = r.to_f64().expect("BigRat finite in f64");
        // Outward round by 2 ULPs (next_down / next_up twice) to guarantee exact containment.
        let lo = approx.next_down().next_down();
        let hi = approx.next_up().next_up();
        Self { lo, hi }
    }

    /// Outward enclosure of two exact `BigRat` bounds `[lo_rat, hi_rat]`.
    pub fn from_big_rat_bounds(lo_rat: &BigRat, hi_rat: &BigRat) -> Self {
        assert!(lo_rat <= hi_rat, "exact rational lower bound exceeds upper bound");
        let lo = lo_rat.to_f64().expect("finite").next_down().next_down();
        let hi = hi_rat.to_f64().expect("finite").next_up().next_up();
        Self { lo, hi }
    }

    pub fn add_iv(self, rhs: Self) -> Self {
        Self::new((self.lo + rhs.lo).next_down(), (self.hi + rhs.hi).next_up())
    }

    pub fn mul_nonneg(self, rhs: Self) -> Self {
        assert!(self.lo >= 0.0 && rhs.lo >= 0.0);
        Self::new((self.lo * rhs.lo).next_down().max(0.0), (self.hi * rhs.hi).next_up())
    }

    pub fn div_pos(self, rhs: Self) -> Self {
        assert!(self.lo >= 0.0 && rhs.lo > 0.0);
        Self::new((self.lo / rhs.hi).next_down().max(0.0), (self.hi / rhs.lo).next_up())
    }

    pub fn pow_nat(self, n: u32) -> Self {
        assert!(self.lo >= 0.0);
        let mut acc = Interval::new(1.0, 1.0);
        for _ in 0..n {
            acc = acc.mul_nonneg(self);
        }
        acc
    }

    pub fn width(self) -> f64 {
        self.hi - self.lo
    }
}

/// Exact `BigRat` enclosure `[lo, hi]` for the modified Bessel function `I_n(beta)`
/// at exact rational `beta = num / den > 0`, using positive-term Taylor series + certified
/// geometric tail bound `tail <= 2 * t_{K+1}` whenever `(beta/2)^2 / ((K+1)(n+K+1)) <= 1/2`.
pub fn bessel_i_exact_bounds(n: usize, beta: &BigRat, min_terms: usize) -> (BigRat, BigRat) {
    let half = beta / BigInt::from(2);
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
    loop {
        sum += &term;
        let next_k = k + 1;
        let denom_step = BigInt::from(next_k) * BigInt::from(n + next_k);
        let ratio = &half_sq / BigRat::from_integer(denom_step);
        let next_term = &term * &ratio;
        let half_rat = BigRat::new(BigInt::from(1), BigInt::from(2));
        if k + 1 >= min_terms && ratio <= half_rat {
            // Exact geometric upper bound: sum_{j >= 0} t_{K+1+j} <= 2 * t_{K+1}
            let hi = &sum + &next_term * BigInt::from(2);
            return (sum, hi);
        }
        term = next_term;
        k = next_k;
    }
}

/// Exact `BigRat` enclosure `[lo, hi]` for `exp(beta)` at rational `beta >= 0`.
fn exp_exact_bounds(beta: &BigRat, min_terms: usize) -> (BigRat, BigRat) {
    let mut sum = BigRat::zero();
    let mut term = BigRat::one();
    let mut k = 0_usize;
    let half_rat = BigRat::new(BigInt::from(1), BigInt::from(2));
    loop {
        sum += &term;
        let next_k = k + 1;
        let ratio = beta / BigInt::from(next_k);
        let next_term = &term * &ratio;
        if k + 1 >= min_terms && ratio <= half_rat {
            let hi = &sum + &next_term * BigInt::from(2);
            return (sum, hi);
        }
        term = next_term;
        k = next_k;
    }
}

/// Exact interval-certified `u_j(beta) = I_{2j+1}(beta) / I_1(beta)` for `two_j = 0..=max_two_j`.
fn certified_su2_character_ratios(beta: &BigRat, max_two_j: usize) -> Vec<Interval> {
    let (i1_lo, i1_hi) = bessel_i_exact_bounds(1, beta, 22);
    let mut out = Vec::with_capacity(max_two_j + 1);
    out.push(Interval::new(1.0, 1.0));
    for two_j in 1..=max_two_j {
        let (in_lo, in_hi) = bessel_i_exact_bounds(two_j + 1, beta, 22);
        let u_lo = &in_lo / &i1_hi;
        let u_hi = &in_hi / &i1_lo;
        out.push(Interval::from_big_rat_bounds(&u_lo, &u_hi));
    }
    out
}

/// Exact interval-certified SU(2) polymer sup-norm `M(beta) = beta * exp(beta) / (2 * I_1(beta)) - 1`.
fn certified_su2_sup_norm(beta: &BigRat) -> Interval {
    if beta.is_zero() {
        return Interval::new(0.0, 0.0);
    }
    let (e_lo, e_hi) = exp_exact_bounds(beta, 28);
    let (i1_lo, i1_hi) = bessel_i_exact_bounds(1, beta, 22);
    let two = BigInt::from(2);
    let lo = (beta * &e_lo) / (&i1_hi * &two) - BigRat::one();
    let hi = (beta * &e_hi) / (&i1_lo * &two) - BigRat::one();
    Interval::from_big_rat_bounds(&lo, &hi)
}

/// Interval-certified Clebsch-Gordan squaring `cgSquare` for SU(2) character ratios `u[0..=M]`.
fn interval_cg_square(u: &[Interval]) -> Vec<Interval> {
    let m_max = u.len() - 1;
    let mut raw = vec![Interval::new(0.0, 0.0); m_max + 1];
    for (m, raw_m) in raw.iter_mut().enumerate() {
        let mut acc = Interval::new(0.0, 0.0);
        for (m1, &u1) in u.iter().enumerate() {
            for (m2, &u2) in u.iter().enumerate() {
                if m1 <= m2 + m && m2 <= m1 + m && m <= m1 + m2 && (m1 + m2 + m) % 2 == 0 {
                    let d = ((m1 + 1) * (m2 + 1)) as f64;
                    let term = Interval::new(d, d).mul_nonneg(u1).mul_nonneg(u2);
                    acc = acc.add_iv(term);
                }
            }
        }
        *raw_m = acc;
    }
    let denom0 = raw[0];
    let mut out = Vec::with_capacity(m_max + 1);
    out.push(Interval::new(1.0, 1.0));
    for (m, &raw_m) in raw.iter().enumerate().skip(1) {
        let dm = (m + 1) as f64;
        let denom = Interval::new(dm, dm).mul_nonneg(denom0);
        out.push(raw_m.div_pos(denom));
    }
    out
}

/// One Hurwitz norm-2 (`r = 2, n = 2`) decimation step on `D_4` in outward-rounded interval arithmetic:
/// `u -> (cgSquare(u))^2`.
fn interval_hurwitz_d4_step(u: &[Interval]) -> Vec<Interval> {
    let sq = interval_cg_square(u);
    sq.into_iter().map(|v| v.pow_nat(2)).collect()
}

/// Plain `f64` Hurwitz norm-2 step used solely to measure pure spin-truncation residual
/// (`2j <= 40` vs `2j <= 30`) free of outward-rounding interval inflation.
fn f64_hurwitz_d4_step(u: &[f64]) -> Vec<f64> {
    let m_max = u.len() - 1;
    let mut raw = vec![0.0_f64; m_max + 1];
    for (m, raw_m) in raw.iter_mut().enumerate() {
        let mut acc = 0.0_f64;
        for (m1, &u1) in u.iter().enumerate() {
            for (m2, &u2) in u.iter().enumerate() {
                if m1 <= m2 + m && m2 <= m1 + m && m <= m1 + m2 && (m1 + m2 + m).is_multiple_of(2) {
                    acc += ((m1 + 1) * (m2 + 1)) as f64 * u1 * u2;
                }
            }
        }
        *raw_m = acc;
    }
    let denom0 = raw[0];
    let mut out = Vec::with_capacity(m_max + 1);
    out.push(1.0_f64);
    for (m, &raw_m) in raw.iter().enumerate().skip(1) {
        let r = raw_m / (((m + 1) as f64) * denom0);
        out.push(r * r);
    }
    out
}

#[derive(Debug, Clone, Serialize)]
pub struct CertifiedCouplingRow {
    pub beta_d4: f64,
    pub matched_beta_z4: f64,
    pub u_half: Interval,
    pub u_1: Interval,
    pub u_three_halves: Interval,
    pub u_2: Interval,
    pub sup_norm_m: Interval,
    pub inside_d4_kp_basin: bool,
    pub hurwitz_step1_u_half: Interval,
    pub hurwitz_step1_contracts: bool,
    pub steps_to_u_half_below_0_01: Option<usize>,
    pub vortex_free_energy_proxy_lo: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct IntervalVortexAudit {
    pub d4_kp_m_threshold_certified_lo: f64,
    pub z4_kp_m_threshold_certified_hi: f64,
    pub beta_strong_cert_d4_lo: f64,
    pub beta_strong_cert_d4_matched_continuum_lo: f64,
    pub beta_strong_cert_z4_hi: f64,
    pub certified_kp_continuum_ratio_lo: f64,
    pub beta_weak_perturbative_balaban_d4_benchmark: f64,
    pub beta_weak_perturbative_balaban_matched_continuum: f64,
    pub uncertified_crossover_window_d4: [f64; 2],
    pub uncertified_crossover_window_matched_continuum: [f64; 2],
    pub all_grid_intervals_max_width: f64,
    pub hurwitz_max_spin_two_j: usize,
    pub hurwitz_truncation_residual_40_vs_30_at_beta_3_2: f64,
    pub hurwitz_intervals_40_vs_30_overlap_all_steps: bool,
    pub step1_contraction_max_beta_d4: f64,
    pub all_grid_flows_enter_strong_coupling: bool,
    pub coupling_rows: Vec<CertifiedCouplingRow>,
}

pub fn run_interval_vortex_audit() -> IntervalVortexAudit {
    // Certified Kotecky-Preiss thresholds from Work.D4YMMassGapAndCrossoverBridge:
    //   M_KP(D_4) > 936 / 100000 = 0.00936
    //   M_KP(Z^4) < 115 / 10000 = 0.0115
    let d4_kp_m_lo = 936.0 / 100_000.0;
    let z4_kp_m_hi = 115.0 / 10_000.0;

    // Certify exact strong-coupling endpoints at 1e-6 resolution via exact BigRat bisection:
    // - want_below = true: returns strict lower bound `lo` where M(lo).hi < m_target
    // - want_below = false: returns strict upper bound `hi` where M(hi).lo >= m_target
    let certify_beta_kp = |m_target: f64, want_below: bool| -> f64 {
        let mut lo = 0_i64;
        let mut hi = 100_000_i64; // in units of 1/1_000_000 (up to beta = 0.1)
        let scale = 1_000_000_i64;
        while lo + 1 < hi {
            let mid = (lo + hi) / 2;
            let beta = BigRat::new(BigInt::from(mid), BigInt::from(scale));
            let m_iv = certified_su2_sup_norm(&beta);
            let ok = if want_below {
                m_iv.hi < m_target
            } else {
                m_iv.lo < m_target
            };
            if ok {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        if want_below {
            (lo as f64) / (scale as f64)
        } else {
            (hi as f64) / (scale as f64)
        }
    };

    let beta_strong_cert_d4_lo = certify_beta_kp(d4_kp_m_lo, true);
    let beta_strong_cert_z4_hi = certify_beta_kp(z4_kp_m_hi, false);
    let ratio_lo = (2.0 * beta_strong_cert_d4_lo) / beta_strong_cert_z4_hi;

    // Evaluate certified character ratios and truncated (2j <= 40, i.e. j <= 20) Hurwitz r=n=2
    // blocking contraction across beta_D4.
    let hurwitz_max_two_j = 40_usize;
    let grid_tenths: [i64; 12] = [1, 2, 4, 6, 8, 10, 12, 15, 18, 22, 26, 32];
    let mut coupling_rows = Vec::with_capacity(grid_tenths.len());
    let mut max_width = 0.0_f64;
    let mut step1_max_beta = 0.0_f64;
    let mut all_enter_strong = true;
    let mut trunc_residual_3_2 = 0.0_f64;
    let mut overlap_40_30 = true;

    for &bt in &grid_tenths {
        let beta_rat = BigRat::new(BigInt::from(bt), BigInt::from(10));
        let beta_f = (bt as f64) / 10.0;
        let u = certified_su2_character_ratios(&beta_rat, hurwitz_max_two_j);
        let sup_m = certified_su2_sup_norm(&beta_rat);
        for iv in &u[..5] {
            max_width = max_width.max(iv.width());
        }
        max_width = max_width.max(sup_m.width());

        let u_step1 = interval_hurwitz_d4_step(&u);
        let contracts = u_step1[1].hi < u[1].lo;
        if contracts {
            step1_max_beta = step1_max_beta.max(beta_f);
        }

        // Track iterated Hurwitz (r = 2, n = 2) flow into strong coupling (u_{1/2} < 0.01)
        let mut cur = u.clone();
        let mut steps_needed = None;
        for step in 0..=40_usize {
            if cur[1].hi < 0.01 {
                steps_needed = Some(step);
                break;
            }
            cur = interval_hurwitz_d4_step(&cur);
            if cur[1].hi >= 1.0 || cur[1].width() > 0.5 {
                break;
            }
        }
        if steps_needed.is_none() {
            all_enter_strong = false;
        }

        // Verify spin-truncation residual at highest tested coupling (beta_D4 = 3.2):
        // compare 2j <= 40 (j <= 20) vs 2j <= 30 (j <= 15) across all iterations,
        // checking both pure f64 truncation error and interval-enclosure overlap.
        if bt == 32 {
            let mut iv40 = u.clone();
            let mut iv30 = u[..=30].to_vec();
            let mut f40: Vec<f64> = u.iter().map(|iv| 0.5 * (iv.lo + iv.hi)).collect();
            let mut f30: Vec<f64> = f40[..=30].to_vec();
            for _ in 0..steps_needed.unwrap_or(17) {
                iv40 = interval_hurwitz_d4_step(&iv40);
                iv30 = interval_hurwitz_d4_step(&iv30);
                if iv40[1].lo > iv30[1].hi || iv30[1].lo > iv40[1].hi {
                    overlap_40_30 = false;
                }
                f40 = f64_hurwitz_d4_step(&f40);
                f30 = f64_hurwitz_d4_step(&f30);
                trunc_residual_3_2 = trunc_residual_3_2.max((f40[1] - f30[1]).abs());
            }
        }

        // Tomboulis-Yaffe center-vortex free-energy lower proxy per 2-cell:
        // apply .next_down() to guard the transcendental ln() rounding direction.
        let vortex_fe_lo = (-u[1].hi.ln()).next_down();

        coupling_rows.push(CertifiedCouplingRow {
            beta_d4: beta_f,
            matched_beta_z4: 2.0 * beta_f,
            u_half: u[1],
            u_1: u[2],
            u_three_halves: u[3],
            u_2: u[4],
            sup_norm_m: sup_m,
            inside_d4_kp_basin: sup_m.hi < d4_kp_m_lo,
            hurwitz_step1_u_half: u_step1[1],
            hurwitz_step1_contracts: contracts,
            steps_to_u_half_below_0_01: steps_needed,
            vortex_free_energy_proxy_lo: vortex_fe_lo,
        });
    }

    // Honest weak-coupling perturbative Balaban threshold benchmark:
    // On Z^4, Balaban's small-field perturbative stability requires g_0^2 <= g_*^2 ~ 1/100 (beta_Z4 ~ 400);
    // even with the 5x D_4 fluctuation condition-number compression, rigorous Balaban UV control
    // starts at beta_D4_weak ~ 40 (matched continuum beta_Z4 ~ 80), leaving the exact non-perturbative
    // crossover window [beta_strong_cert_d4_lo, 40.0] genuinely open and uncertified!
    let beta_weak_d4 = 40.0_f64;

    IntervalVortexAudit {
        d4_kp_m_threshold_certified_lo: d4_kp_m_lo,
        z4_kp_m_threshold_certified_hi: z4_kp_m_hi,
        beta_strong_cert_d4_lo,
        beta_strong_cert_d4_matched_continuum_lo: 2.0 * beta_strong_cert_d4_lo,
        beta_strong_cert_z4_hi,
        certified_kp_continuum_ratio_lo: ratio_lo,
        beta_weak_perturbative_balaban_d4_benchmark: beta_weak_d4,
        beta_weak_perturbative_balaban_matched_continuum: 2.0 * beta_weak_d4,
        uncertified_crossover_window_d4: [beta_strong_cert_d4_lo, beta_weak_d4],
        uncertified_crossover_window_matched_continuum: [
            2.0 * beta_strong_cert_d4_lo,
            2.0 * beta_weak_d4,
        ],
        all_grid_intervals_max_width: max_width,
        hurwitz_max_spin_two_j: hurwitz_max_two_j,
        hurwitz_truncation_residual_40_vs_30_at_beta_3_2: trunc_residual_3_2,
        hurwitz_intervals_40_vs_30_overlap_all_steps: overlap_40_30,
        step1_contraction_max_beta_d4: step1_max_beta,
        all_grid_flows_enter_strong_coupling: all_enter_strong,
        coupling_rows,
    }
}
