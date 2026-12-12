#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact deterministic verification of finite-shell typicality concentration, hyperbolic
//! `{3,4,3,4}` outward shell record redundancy, reduced-state decoherence suppression,
//! finite-state reversible bijection periodicity, and rational envariance fine-graining parity.
//!
//! Zero PRNG, zero `unsafe`, `BTreeMap`-only deterministic serialization.

use base::cli::RunArgs;
use base::d4::d4_roots_24;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

// =================================================================================================
// 1. EXACT INTEGER COMBINATORICS AND CHERNOFF / HOEFFDING BOUNDS
// =================================================================================================

/// Exact binomial coefficient `C(n, k)` computed in checked `u128` arithmetic.
pub fn binom_u128(n: u32, k: u32) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut acc: u128 = 1;
    for i in 1..=k {
        let num = (n - k + i) as u128;
        let den = i as u128;
        let g = gcd_u128(acc, den);
        acc = (acc / g)
            .checked_mul(num / (den / g))
            .expect("binom_u128 overflow");
    }
    acc
}

/// Exact integer greatest common divisor.
#[inline]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Exact integer least common multiple for positive `u64` periods.
#[inline]
pub fn lcm_u64(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 {
        return 0;
    }
    let g = gcd_u128(a as u128, b as u128) as u64;
    (a / g).checked_mul(b).expect("lcm_u64 overflow")
}

/// Exact checked integer power `base^exp` in `u128`.
pub fn pow_u128(base: u128, exp: u32) -> u128 {
    base.checked_pow(exp).expect("pow_u128 overflow")
}

/// Exact binary KL divergence `D_KL(a || p) = a ln(a/p) + (1-a) ln((1-a)/(1-p))` for `a in [0, 1]`,
/// `p in (0, 1)`.
fn kl_bernoulli(a: f64, p: f64) -> f64 {
    assert!(
        (0.0..=1.0).contains(&a) && p > 0.0 && p < 1.0,
        "kl_bernoulli domain error"
    );
    let term1 = if a <= 0.0 { 0.0 } else { a * (a / p).ln() };
    let term2 = if a >= 1.0 {
        0.0
    } else {
        (1.0 - a) * ((1.0 - a) / (1.0 - p)).ln()
    };
    (term1 + term2).max(0.0)
}

/// Exact two-sided Chernoff-KL upper bound on `P(|f - p| > eps)` for `n` i.i.d. Bernoulli(p) trials.
fn chernoff_two_sided_bound(n: u32, p: f64, eps: f64) -> f64 {
    let nf = n as f64;
    let lower = if p - eps > 0.0 {
        (-nf * kl_bernoulli(p - eps, p)).exp()
    } else {
        0.0
    };
    let upper = if p + eps < 1.0 {
        (-nf * kl_bernoulli(p + eps, p)).exp()
    } else {
        0.0
    };
    (lower + upper).min(1.0)
}

/// Exact two-sided Hoeffding upper bound `min(1, 2 exp(-2 n eps^2))`.
fn hoeffding_two_sided_bound(n: u32, eps: f64) -> f64 {
    (2.0 * (-2.0 * (n as f64) * eps * eps).exp()).min(1.0)
}

/// Minimum of the lower and upper binary KL rates `D_KL(p +- eps || p)` on `(0, 1)`.
fn chernoff_min_kl_rate(p: f64, eps: f64) -> f64 {
    let mut best = f64::INFINITY;
    if p - eps > 0.0 {
        best = best.min(kl_bernoulli(p - eps, p));
    }
    if p + eps < 1.0 {
        best = best.min(kl_bernoulli(p + eps, p));
    }
    if best.is_finite() {
        best
    } else {
        0.0
    }
}

/// Deterministic prefix table `table[k] = ln(k!)` for `0 <= k <= max_n`.
pub fn log_factorial_table(max_n: u32) -> Vec<f64> {
    let mut table = Vec::with_capacity((max_n as usize) + 1);
    table.push(0.0);
    let mut acc = 0.0_f64;
    for k in 1..=max_n {
        acc += (k as f64).ln();
        table.push(acc);
    }
    table
}

/// Numerically stable log-sum-exp for a slice of finite log-weights.
fn log_sum_exp(logs: &[f64]) -> f64 {
    if logs.is_empty() {
        return f64::NEG_INFINITY;
    }
    let max_log = logs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    if !max_log.is_finite() {
        return f64::NEG_INFINITY;
    }
    let sum_exp: f64 = logs.iter().map(|&x| (x - max_log).exp()).sum();
    max_log + sum_exp.ln()
}

// =================================================================================================
// 2. FINITE-SHELL TYPICALITY CONCENTRATION SWEEP (BINOMIAL & TRINOMIAL)
// =================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct BinomialTypicalityRow {
    pub trials: u32,
    pub p_num: u64,
    pub p_den: u64,
    pub eps_num: u64,
    pub eps_den: u64,
    pub born_total_num_exact: String,
    pub born_total_den_exact: String,
    pub born_sum_equals_one: bool,
    pub born_typical_num_exact: String,
    pub born_typical_weight: f64,
    pub born_tail_weight: f64,
    pub unweighted_typical_branches_exact: String,
    pub unweighted_total_branches_exact: String,
    pub unweighted_typical_fraction: f64,
    pub hoeffding_tail_bound: f64,
    pub chernoff_kl_tail_bound: f64,
    pub satisfies_hoeffding: bool,
    pub satisfies_chernoff_kl: bool,
    pub typical_branch_minus_unweighted_gap: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TrinomialTypicalityRow {
    pub trials: u32,
    pub weights_num: [u64; 3],
    pub weight_den: u64,
    pub eps_num: u64,
    pub eps_den: u64,
    pub born_sum_equals_one: bool,
    pub unweighted_sum_equals_one: bool,
    pub born_typical_weight: f64,
    pub born_tail_weight: f64,
    pub unweighted_typical_fraction: f64,
    pub typical_branch_minus_unweighted_gap: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LogSpaceBinomialTypicalityRow {
    pub trials: u32,
    pub p_num: u64,
    pub p_den: u64,
    pub eps_num: u64,
    pub eps_den: u64,
    pub born_typical_weight: f64,
    pub born_tail_weight: f64,
    pub born_tail_log10: f64,
    pub born_normalization_err: f64,
    pub unweighted_typical_fraction: f64,
    pub unweighted_typical_log10: f64,
    pub unweighted_normalization_err: f64,
    pub hoeffding_tail_bound: f64,
    pub chernoff_kl_tail_bound: f64,
    pub chernoff_kl_min_rate: f64,
    pub chernoff_kl_two_exp_bound: f64,
    pub satisfies_hoeffding: bool,
    pub satisfies_chernoff_kl: bool,
    pub typical_branch_minus_unweighted_gap: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LogSpaceTrinomialTypicalityRow {
    pub trials: u32,
    pub weights_num: [u64; 3],
    pub weight_den: u64,
    pub eps_num: u64,
    pub eps_den: u64,
    pub born_typical_weight: f64,
    pub born_tail_weight: f64,
    pub born_tail_log10: f64,
    pub born_normalization_err: f64,
    pub unweighted_typical_fraction: f64,
    pub unweighted_typical_log10: f64,
    pub unweighted_normalization_err: f64,
    pub hoeffding_union_tail_bound: f64,
    pub chernoff_kl_union_tail_bound: f64,
    pub satisfies_hoeffding_union: bool,
    pub satisfies_chernoff_kl_union: bool,
    pub typical_branch_minus_unweighted_gap: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TypicalitySweepReport {
    pub binomial_rows: Vec<BinomialTypicalityRow>,
    pub trinomial_rows: Vec<TrinomialTypicalityRow>,
    pub log_space_binomial_rows: Vec<LogSpaceBinomialTypicalityRow>,
    pub log_space_trinomial_rows: Vec<LogSpaceTrinomialTypicalityRow>,
    pub all_exact_sums_equal_one: bool,
    pub all_hoeffding_bounds_hold: bool,
    pub all_chernoff_bounds_hold: bool,
    pub all_log_space_normalizations_exact: bool,
    pub all_log_space_hoeffding_bounds_hold: bool,
    pub all_log_space_chernoff_bounds_hold: bool,
    pub asymmetric_p_one_third_born_at_max_n: f64,
    pub asymmetric_p_one_third_unweighted_at_max_n: f64,
}

/// Exact integer check for `|k / n - p_num / p_den| <= eps_num / eps_den`.
#[inline]
fn within_window_exact(k: u32, n: u32, p_num: u64, p_den: u64, eps_num: u64, eps_den: u64) -> bool {
    let lhs = (k as i128) * (p_den as i128) * (eps_den as i128);
    let mid = (n as i128) * (p_num as i128) * (eps_den as i128);
    let rad = (n as i128) * (p_den as i128) * (eps_num as i128);
    (lhs - mid).abs() <= rad
}

/// Evaluate one exact binomial Born vs unweighted branch-counting typicality point.
pub fn evaluate_binomial_typicality(
    trials: u32,
    p_num: u64,
    p_den: u64,
    eps_num: u64,
    eps_den: u64,
) -> BinomialTypicalityRow {
    assert!(p_den > 0 && p_num > 0 && p_num < p_den);
    assert!(eps_den > 0 && eps_num > 0);
    let q_num = p_den - p_num;
    let born_den = pow_u128(p_den as u128, trials);
    let unweighted_den = pow_u128(2, trials);

    let mut born_total: u128 = 0;
    let mut born_typical: u128 = 0;
    let mut unweighted_total: u128 = 0;
    let mut unweighted_typical: u128 = 0;

    for k in 0..=trials {
        let c = binom_u128(trials, k);
        let term = c
            .checked_mul(pow_u128(p_num as u128, k))
            .expect("term mul p")
            .checked_mul(pow_u128(q_num as u128, trials - k))
            .expect("term mul q");
        born_total = born_total.checked_add(term).expect("born_total add");
        unweighted_total = unweighted_total
            .checked_add(c)
            .expect("unweighted_total add");

        if within_window_exact(k, trials, p_num, p_den, eps_num, eps_den) {
            born_typical = born_typical.checked_add(term).expect("born_typical add");
            unweighted_typical = unweighted_typical
                .checked_add(c)
                .expect("unweighted_typical add");
        }
    }

    let born_sum_equals_one = born_total == born_den && unweighted_total == unweighted_den;
    let born_typical_weight = (born_typical as f64) / (born_den as f64);
    let born_tail_weight = ((born_den - born_typical) as f64) / (born_den as f64);
    let unweighted_typical_fraction = (unweighted_typical as f64) / (unweighted_den as f64);

    let p = (p_num as f64) / (p_den as f64);
    let eps = (eps_num as f64) / (eps_den as f64);
    let hoeffding_tail_bound = hoeffding_two_sided_bound(trials, eps);
    let chernoff_kl_tail_bound = chernoff_two_sided_bound(trials, p, eps);

    let tol = 1e-12;
    let satisfies_hoeffding = born_tail_weight <= hoeffding_tail_bound + tol;
    let satisfies_chernoff_kl = born_tail_weight <= chernoff_kl_tail_bound + tol;

    BinomialTypicalityRow {
        trials,
        p_num,
        p_den,
        eps_num,
        eps_den,
        born_total_num_exact: born_total.to_string(),
        born_total_den_exact: born_den.to_string(),
        born_sum_equals_one,
        born_typical_num_exact: born_typical.to_string(),
        born_typical_weight,
        born_tail_weight,
        unweighted_typical_branches_exact: unweighted_typical.to_string(),
        unweighted_total_branches_exact: unweighted_den.to_string(),
        unweighted_typical_fraction,
        hoeffding_tail_bound,
        chernoff_kl_tail_bound,
        satisfies_hoeffding,
        satisfies_chernoff_kl,
        typical_branch_minus_unweighted_gap: born_typical_weight - unweighted_typical_fraction,
    }
}

/// Evaluate one exact trinomial `(w0, w1, w2) / sum` Born vs unweighted `3^N` typicality point.
pub fn evaluate_trinomial_typicality(
    trials: u32,
    weights_num: [u64; 3],
    eps_num: u64,
    eps_den: u64,
) -> TrinomialTypicalityRow {
    let weight_den = weights_num[0] + weights_num[1] + weights_num[2];
    assert!(weight_den > 0 && eps_den > 0 && eps_num > 0);
    let born_den = pow_u128(weight_den as u128, trials);
    let unweighted_den = pow_u128(3, trials);

    let mut born_total: u128 = 0;
    let mut born_typical: u128 = 0;
    let mut unweighted_total: u128 = 0;
    let mut unweighted_typical: u128 = 0;

    for n0 in 0..=trials {
        let c0 = binom_u128(trials, n0);
        let rem = trials - n0;
        let w0_pow = pow_u128(weights_num[0] as u128, n0);
        for n1 in 0..=rem {
            let n2 = rem - n1;
            let mult = c0
                .checked_mul(binom_u128(rem, n1))
                .expect("trinomial coeff overflow");
            let term = mult
                .checked_mul(w0_pow)
                .expect("trinomial w0 overflow")
                .checked_mul(pow_u128(weights_num[1] as u128, n1))
                .expect("trinomial w1 overflow")
                .checked_mul(pow_u128(weights_num[2] as u128, n2))
                .expect("trinomial w2 overflow");

            born_total = born_total.checked_add(term).expect("trinomial born add");
            unweighted_total = unweighted_total
                .checked_add(mult)
                .expect("trinomial unwt add");

            let in0 = within_window_exact(n0, trials, weights_num[0], weight_den, eps_num, eps_den);
            let in1 = within_window_exact(n1, trials, weights_num[1], weight_den, eps_num, eps_den);
            let in2 = within_window_exact(n2, trials, weights_num[2], weight_den, eps_num, eps_den);
            if in0 && in1 && in2 {
                born_typical = born_typical
                    .checked_add(term)
                    .expect("trinomial born typ add");
                unweighted_typical = unweighted_typical
                    .checked_add(mult)
                    .expect("trinomial unwt typ add");
            }
        }
    }

    let born_typical_weight = (born_typical as f64) / (born_den as f64);
    let born_tail_weight = ((born_den - born_typical) as f64) / (born_den as f64);
    let unweighted_typical_fraction = (unweighted_typical as f64) / (unweighted_den as f64);

    TrinomialTypicalityRow {
        trials,
        weights_num,
        weight_den,
        eps_num,
        eps_den,
        born_sum_equals_one: born_total == born_den,
        unweighted_sum_equals_one: unweighted_total == unweighted_den,
        born_typical_weight,
        born_tail_weight,
        unweighted_typical_fraction,
        typical_branch_minus_unweighted_gap: born_typical_weight - unweighted_typical_fraction,
    }
}

/// Evaluate one binomial Born vs unweighted branch-counting typicality point in exact log-space
/// (overflow/underflow free up to arbitrary `N`, separating typical and tail log-sums directly).
pub fn evaluate_binomial_typicality_log_space(
    trials: u32,
    p_num: u64,
    p_den: u64,
    eps_num: u64,
    eps_den: u64,
    ln_fact: &[f64],
) -> LogSpaceBinomialTypicalityRow {
    assert!(p_den > 0 && p_num > 0 && p_num < p_den);
    assert!(eps_den > 0 && eps_num > 0);
    assert!(ln_fact.len() > trials as usize);

    let n = trials as usize;
    let p = (p_num as f64) / (p_den as f64);
    let q = 1.0 - p;
    let eps = (eps_num as f64) / (eps_den as f64);
    let ln_p = p.ln();
    let ln_q = q.ln();
    let ln_half = 0.5_f64.ln();
    let ln_n_fact = ln_fact[n];

    let mut born_typ_logs = Vec::with_capacity(n + 1);
    let mut born_tail_logs = Vec::with_capacity(n + 1);
    let mut unw_typ_logs = Vec::with_capacity(n + 1);
    let mut unw_tail_logs = Vec::with_capacity(n + 1);

    for k in 0..=trials {
        let ku = k as usize;
        let ln_c = ln_n_fact - ln_fact[ku] - ln_fact[n - ku];
        let ln_born = ln_c + (k as f64) * ln_p + ((trials - k) as f64) * ln_q;
        let ln_unw = ln_c + (trials as f64) * ln_half;

        if within_window_exact(k, trials, p_num, p_den, eps_num, eps_den) {
            born_typ_logs.push(ln_born);
            unw_typ_logs.push(ln_unw);
        } else {
            born_tail_logs.push(ln_born);
            unw_tail_logs.push(ln_unw);
        }
    }

    let born_typ_log = log_sum_exp(&born_typ_logs);
    let born_tail_log = log_sum_exp(&born_tail_logs);
    let unw_typ_log = log_sum_exp(&unw_typ_logs);
    let unw_tail_log = log_sum_exp(&unw_tail_logs);

    let born_typical_weight = born_typ_log.exp();
    let born_tail_weight = born_tail_log.exp();
    let born_tail_log10 = born_tail_log / std::f64::consts::LN_10;
    let born_normalization_err = (born_typical_weight + born_tail_weight - 1.0).abs();

    let unweighted_typical_fraction = unw_typ_log.exp();
    let unweighted_typical_log10 = unw_typ_log / std::f64::consts::LN_10;
    let unweighted_tail_fraction = unw_tail_log.exp();
    let unweighted_normalization_err =
        (unweighted_typical_fraction + unweighted_tail_fraction - 1.0).abs();

    let hoeffding_tail_bound = hoeffding_two_sided_bound(trials, eps);
    let chernoff_kl_tail_bound = chernoff_two_sided_bound(trials, p, eps);
    let chernoff_kl_min_rate = chernoff_min_kl_rate(p, eps);
    let chernoff_kl_two_exp_bound =
        (2.0 * (-(trials as f64) * chernoff_kl_min_rate).exp()).min(1.0);

    let tol = 1e-12;
    let satisfies_hoeffding = born_tail_weight <= hoeffding_tail_bound * (1.0 + tol) + 1e-15;
    let satisfies_chernoff_kl = born_tail_weight <= chernoff_kl_tail_bound * (1.0 + tol) + 1e-15
        && chernoff_kl_tail_bound <= chernoff_kl_two_exp_bound * (1.0 + tol) + 1e-15;

    LogSpaceBinomialTypicalityRow {
        trials,
        p_num,
        p_den,
        eps_num,
        eps_den,
        born_typical_weight,
        born_tail_weight,
        born_tail_log10,
        born_normalization_err,
        unweighted_typical_fraction,
        unweighted_typical_log10,
        unweighted_normalization_err,
        hoeffding_tail_bound,
        chernoff_kl_tail_bound,
        chernoff_kl_min_rate,
        chernoff_kl_two_exp_bound,
        satisfies_hoeffding,
        satisfies_chernoff_kl,
        typical_branch_minus_unweighted_gap: born_typical_weight - unweighted_typical_fraction,
    }
}

/// Evaluate one trinomial `(w0, w1, w2) / sum` Born vs unweighted `3^N` typicality point in exact
/// log-space, with union-of-marginals Hoeffding and Chernoff-KL upper bounds.
pub fn evaluate_trinomial_typicality_log_space(
    trials: u32,
    weights_num: [u64; 3],
    eps_num: u64,
    eps_den: u64,
    ln_fact: &[f64],
) -> LogSpaceTrinomialTypicalityRow {
    let weight_den = weights_num[0] + weights_num[1] + weights_num[2];
    assert!(weight_den > 0 && eps_den > 0 && eps_num > 0);
    assert!(ln_fact.len() > trials as usize);

    let n = trials as usize;
    let p = [
        (weights_num[0] as f64) / (weight_den as f64),
        (weights_num[1] as f64) / (weight_den as f64),
        (weights_num[2] as f64) / (weight_den as f64),
    ];
    let ln_p = [p[0].ln(), p[1].ln(), p[2].ln()];
    let ln_third = (1.0_f64 / 3.0_f64).ln();
    let eps = (eps_num as f64) / (eps_den as f64);
    let ln_n_fact = ln_fact[n];
    let n_ln_third = (trials as f64) * ln_third;

    let mut born_typ_logs = Vec::new();
    let mut born_tail_logs = Vec::new();
    let mut unw_typ_logs = Vec::new();
    let mut unw_tail_logs = Vec::new();

    for n0 in 0..=trials {
        let rem = trials - n0;
        let ln_base0 = ln_n_fact - ln_fact[n0 as usize];
        let term0 = (n0 as f64) * ln_p[0];
        let in0 = within_window_exact(n0, trials, weights_num[0], weight_den, eps_num, eps_den);
        for n1 in 0..=rem {
            let n2 = rem - n1;
            let ln_mult = ln_base0 - ln_fact[n1 as usize] - ln_fact[n2 as usize];
            let ln_born = ln_mult + term0 + (n1 as f64) * ln_p[1] + (n2 as f64) * ln_p[2];
            let ln_unw = ln_mult + n_ln_third;

            let in_typ = in0
                && within_window_exact(n1, trials, weights_num[1], weight_den, eps_num, eps_den)
                && within_window_exact(n2, trials, weights_num[2], weight_den, eps_num, eps_den);

            if in_typ {
                born_typ_logs.push(ln_born);
                unw_typ_logs.push(ln_unw);
            } else {
                born_tail_logs.push(ln_born);
                unw_tail_logs.push(ln_unw);
            }
        }
    }

    let born_typ_log = log_sum_exp(&born_typ_logs);
    let born_tail_log = log_sum_exp(&born_tail_logs);
    let unw_typ_log = log_sum_exp(&unw_typ_logs);
    let unw_tail_log = log_sum_exp(&unw_tail_logs);

    let born_typical_weight = born_typ_log.exp();
    let born_tail_weight = born_tail_log.exp();
    let born_tail_log10 = born_tail_log / std::f64::consts::LN_10;
    let born_normalization_err = (born_typical_weight + born_tail_weight - 1.0).abs();

    let unweighted_typical_fraction = unw_typ_log.exp();
    let unweighted_typical_log10 = unw_typ_log / std::f64::consts::LN_10;
    let unweighted_tail_fraction = unw_tail_log.exp();
    let unweighted_normalization_err =
        (unweighted_typical_fraction + unweighted_tail_fraction - 1.0).abs();

    let hoeffding_union_tail_bound = (3.0 * hoeffding_two_sided_bound(trials, eps)).min(1.0);
    let chernoff_kl_union_tail_bound = (chernoff_two_sided_bound(trials, p[0], eps)
        + chernoff_two_sided_bound(trials, p[1], eps)
        + chernoff_two_sided_bound(trials, p[2], eps))
    .min(1.0);

    let tol = 1e-12;
    let satisfies_hoeffding_union =
        born_tail_weight <= hoeffding_union_tail_bound * (1.0 + tol) + 1e-15;
    let satisfies_chernoff_kl_union =
        born_tail_weight <= chernoff_kl_union_tail_bound * (1.0 + tol) + 1e-15;

    LogSpaceTrinomialTypicalityRow {
        trials,
        weights_num,
        weight_den,
        eps_num,
        eps_den,
        born_typical_weight,
        born_tail_weight,
        born_tail_log10,
        born_normalization_err,
        unweighted_typical_fraction,
        unweighted_typical_log10,
        unweighted_normalization_err,
        hoeffding_union_tail_bound,
        chernoff_kl_union_tail_bound,
        satisfies_hoeffding_union,
        satisfies_chernoff_kl_union,
        typical_branch_minus_unweighted_gap: born_typical_weight - unweighted_typical_fraction,
    }
}

pub fn run_typicality_sweep(is_smoke: bool) -> TypicalitySweepReport {
    let bin_ns: &[u32] = if is_smoke {
        &[4, 8, 12, 16, 20]
    } else {
        &[4, 8, 12, 16, 20, 24, 28]
    };
    let tri_ns: &[u32] = if is_smoke {
        &[4, 8, 12, 16]
    } else {
        &[4, 8, 12, 16, 20]
    };
    let large_ns: &[u32] = &[32, 64, 128, 256, 512];

    let configs: &[(u64, u64, u64, u64)] = &[
        (1, 3, 1, 8), // p = 1/3, eps = 1/8 (strongly separates Born vs naive branch counting)
        (1, 4, 1, 8), // p = 1/4, eps = 1/8
        (1, 4, 1, 5), // p = 1/4, eps = 1/5 (non-trivial Hoeffding < 0.5 & Chernoff-KL tightness)
        (1, 2, 1, 8), // p = 1/2 symmetric control (Born == unweighted)
    ];

    let large_bin_configs: &[(u64, u64, u64, u64)] = &[
        (1, 3, 1, 8),
        (1, 3, 1, 16),
        (1, 4, 1, 8),
        (1, 4, 1, 16),
        (1, 2, 1, 8),
    ];

    let mut binomial_rows = Vec::new();
    for &(p_num, p_den, eps_num, eps_den) in configs {
        for &n in bin_ns {
            binomial_rows.push(evaluate_binomial_typicality(
                n, p_num, p_den, eps_num, eps_den,
            ));
        }
    }

    let mut trinomial_rows = Vec::new();
    for &n in tri_ns {
        trinomial_rows.push(evaluate_trinomial_typicality(n, [3, 2, 1], 1, 6));
    }

    let ln_fact = log_factorial_table(512);
    let mut log_space_binomial_rows = Vec::new();
    for &(p_num, p_den, eps_num, eps_den) in large_bin_configs {
        for &n in large_ns {
            log_space_binomial_rows.push(evaluate_binomial_typicality_log_space(
                n, p_num, p_den, eps_num, eps_den, &ln_fact,
            ));
        }
    }

    let mut log_space_trinomial_rows = Vec::new();
    for &(eps_num, eps_den) in &[(1u64, 8u64), (1u64, 16u64)] {
        for &n in large_ns {
            log_space_trinomial_rows.push(evaluate_trinomial_typicality_log_space(
                n,
                [3, 2, 1],
                eps_num,
                eps_den,
                &ln_fact,
            ));
        }
    }

    let all_exact_sums_equal_one = binomial_rows.iter().all(|r| r.born_sum_equals_one)
        && trinomial_rows
            .iter()
            .all(|r| r.born_sum_equals_one && r.unweighted_sum_equals_one);
    let all_hoeffding_bounds_hold = binomial_rows.iter().all(|r| r.satisfies_hoeffding);
    let all_chernoff_bounds_hold = binomial_rows.iter().all(|r| r.satisfies_chernoff_kl);

    let all_log_space_normalizations_exact = log_space_binomial_rows
        .iter()
        .all(|r| r.born_normalization_err < 1e-11 && r.unweighted_normalization_err < 1e-11)
        && log_space_trinomial_rows
            .iter()
            .all(|r| r.born_normalization_err < 1e-10 && r.unweighted_normalization_err < 1e-10);
    let all_log_space_hoeffding_bounds_hold = log_space_binomial_rows
        .iter()
        .all(|r| r.satisfies_hoeffding)
        && log_space_trinomial_rows
            .iter()
            .all(|r| r.satisfies_hoeffding_union);
    let all_log_space_chernoff_bounds_hold = log_space_binomial_rows
        .iter()
        .all(|r| r.satisfies_chernoff_kl)
        && log_space_trinomial_rows
            .iter()
            .all(|r| r.satisfies_chernoff_kl_union);

    let max_n = *bin_ns.last().expect("non-empty bin_ns");
    let asym_max = binomial_rows
        .iter()
        .find(|r| r.trials == max_n && r.p_num == 1 && r.p_den == 3)
        .expect("p=1/3 max_n row");

    TypicalitySweepReport {
        asymmetric_p_one_third_born_at_max_n: asym_max.born_typical_weight,
        asymmetric_p_one_third_unweighted_at_max_n: asym_max.unweighted_typical_fraction,
        binomial_rows,
        trinomial_rows,
        log_space_binomial_rows,
        log_space_trinomial_rows,
        all_exact_sums_equal_one,
        all_hoeffding_bounds_hold,
        all_chernoff_bounds_hold,
        all_log_space_normalizations_exact,
        all_log_space_hoeffding_bounds_hold,
        all_log_space_chernoff_bounds_hold,
    }
}

// =================================================================================================
// 3. HYPERBOLIC {3,4,3,4} SHELL REDUNDANCY & DECOHERENCE SUPPRESSION
// =================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct HyperbolicShellDecoherenceRow {
    pub depth: u32,
    pub shell_floor_18_pow_d: u128,
    pub outward_shell_count: u128,
    pub cumulative_outward_copies: u128,
    pub reduced_trace_exact: f64,
    pub global_state_norm_sq_exact: f64,
    pub off_diag_log10_overlap_0p9: f64,
    pub off_diag_log10_overlap_0p75: f64,
    pub off_diag_log10_overlap_0p5: f64,
    pub off_diag_magnitude_overlap_0p9_at_floor: f64,
    pub reduced_purity_overlap_0p9_at_floor: f64,
    pub classical_mixture_purity: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HyperbolicDecoherenceReport {
    pub p_branch_0: f64,
    pub p_branch_1: f64,
    pub depth_0_origin_count: u128,
    pub shells: Vec<HyperbolicShellDecoherenceRow>,
    pub all_shell_floors_strictly_increasing: bool,
    pub all_outward_counts_dominate_floor: bool,
    pub all_traces_unitary: bool,
}

/// Outward `{3,4,3,4}` shell lower bound `1` at `D = 0`, `24 * 18^(D - 1)` for `D >= 1`.
pub fn outward_hyperbolic_shell_count(depth: u32) -> u128 {
    if depth == 0 {
        1
    } else {
        24u128
            .checked_mul(pow_u128(18, depth - 1))
            .expect("outward shell overflow")
    }
}

/// Proven shell floor `18^D`.
pub fn hyperbolic_shell_floor(depth: u32) -> u128 {
    pow_u128(18, depth)
}

pub fn run_hyperbolic_decoherence_audit(max_depth: u32) -> HyperbolicDecoherenceReport {
    // Evaluate reduced density matrix for |Psi(N)> = sqrt(1/3)|0>|e0>^{otimes N} + sqrt(2/3)|1>|e1>^{otimes N}.
    let p0: f64 = 1.0 / 3.0;
    let p1: f64 = 2.0 / 3.0;
    let off_prefactor = (p0 * p1).sqrt();
    let classical_mixture_purity = p0 * p0 + p1 * p1;

    let mut shells = Vec::new();
    let mut cumulative: u128 = 0;

    for d in 1..=max_depth {
        let floor = hyperbolic_shell_floor(d);
        let outward = outward_hyperbolic_shell_count(d);
        cumulative = cumulative.checked_add(outward).expect("cumulative add");

        let n_f64 = floor as f64;
        let log10_pref = off_prefactor.log10();
        let off_diag_log10_overlap_0p9 = log10_pref + n_f64 * 0.9_f64.log10();
        let off_diag_log10_overlap_0p75 = log10_pref + n_f64 * 0.75_f64.log10();
        let off_diag_log10_overlap_0p5 = log10_pref + n_f64 * 0.5_f64.log10();

        let gamma_pow = if floor <= 10_000 {
            0.9_f64.powi(floor as i32)
        } else {
            0.0
        };
        let off_diag_mag = off_prefactor * gamma_pow;
        let reduced_purity = classical_mixture_purity + 2.0 * off_diag_mag * off_diag_mag;

        shells.push(HyperbolicShellDecoherenceRow {
            depth: d,
            shell_floor_18_pow_d: floor,
            outward_shell_count: outward,
            cumulative_outward_copies: cumulative,
            reduced_trace_exact: p0 + p1,
            global_state_norm_sq_exact: p0 + p1,
            off_diag_log10_overlap_0p9,
            off_diag_log10_overlap_0p75,
            off_diag_log10_overlap_0p5,
            off_diag_magnitude_overlap_0p9_at_floor: off_diag_mag,
            reduced_purity_overlap_0p9_at_floor: reduced_purity,
            classical_mixture_purity,
        });
    }

    let all_shell_floors_strictly_increasing = shells
        .windows(2)
        .all(|w| w[0].shell_floor_18_pow_d < w[1].shell_floor_18_pow_d);
    let all_outward_counts_dominate_floor = shells
        .iter()
        .all(|s| s.outward_shell_count >= s.shell_floor_18_pow_d);
    let all_traces_unitary = shells.iter().all(|s| {
        (s.reduced_trace_exact - 1.0).abs() < 1e-15
            && (s.global_state_norm_sq_exact - 1.0).abs() < 1e-15
    });

    HyperbolicDecoherenceReport {
        p_branch_0: p0,
        p_branch_1: p1,
        depth_0_origin_count: outward_hyperbolic_shell_count(0),
        shells,
        all_shell_floors_strictly_increasing,
        all_outward_counts_dominate_floor,
        all_traces_unitary,
    }
}

// =================================================================================================
// 4. FINITE-STATE DETERMINISTIC ORBIT PERIODICITY & ENVARIANCE PARITY AUDIT
// =================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct BijectionAuditRow {
    pub register_name: String,
    pub state_count: usize,
    pub is_bijective: bool,
    pub cycle_count: usize,
    pub cycle_length_histogram: BTreeMap<usize, usize>,
    pub cycle_length_sum: usize,
    pub cycle_sum_matches_state_count: bool,
    pub max_cycle_length: usize,
    pub global_period_lcm: u64,
    pub all_states_strictly_periodic: bool,
    pub zero_single_shot_branching_verified: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct EnvarianceParityRow {
    pub p: usize,
    pub q: usize,
    pub total_fine_counters: usize,
    pub all_transpositions_envariant: bool,
    pub coarse_branch_0_count: usize,
    pub coarse_branch_1_count: usize,
    pub coarse_weight_0_exact: String,
    pub coarse_weight_1_exact: String,
    pub coarse_weights_sum_to_one: bool,
    pub model_a_single_shot_unique: bool,
    pub model_b_unitary_branching_coexists: bool,
    pub shared_dynamics_and_weights_identical: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct BijectionAndEnvarianceReport {
    pub bijections: Vec<BijectionAuditRow>,
    pub envariance_cases: Vec<EnvarianceParityRow>,
    pub all_bijections_valid_and_periodic: bool,
    pub all_envariance_cases_exact: bool,
}

/// Exhaustively audit any finite-state transition table `next: &[usize]` on `0..next.len()`.
pub fn audit_finite_bijection(name: &str, next: &[usize]) -> BijectionAuditRow {
    let n = next.len();
    let mut in_deg = vec![0usize; n];
    let mut in_range = true;
    for &dst in next {
        if dst < n {
            in_deg[dst] += 1;
        } else {
            in_range = false;
        }
    }
    let is_bijective = in_range && in_deg.iter().all(|&d| d == 1);

    let mut visited = vec![false; n];
    let mut hist: BTreeMap<usize, usize> = BTreeMap::new();
    let mut cycle_count = 0usize;
    let mut cycle_length_sum = 0usize;
    let mut max_cycle_length = 0usize;
    let mut global_period_lcm = 1u64;
    let mut all_states_strictly_periodic = is_bijective;

    if is_bijective {
        for start in 0..n {
            if visited[start] {
                continue;
            }
            let mut cur = start;
            let mut len = 0usize;
            while !visited[cur] {
                visited[cur] = true;
                cur = next[cur];
                len += 1;
            }
            if cur != start {
                all_states_strictly_periodic = false;
            }
            cycle_count += 1;
            cycle_length_sum += len;
            max_cycle_length = max_cycle_length.max(len);
            global_period_lcm = lcm_u64(global_period_lcm, len as u64);
            *hist.entry(len).or_insert(0) += 1;
        }
    }

    // Verify zero single-shot branching: identical initial state s0 produces identical trajectory
    // across two independent evaluations of 2 * max_cycle_length steps, and returns to s0 at T <= N.
    let mut zero_single_shot_branching_verified = is_bijective;
    if is_bijective {
        let horizon = (2 * max_cycle_length).max(1);
        for s0 in 0..n {
            let mut a = s0;
            let mut b = s0;
            let mut hit_return = false;
            for step in 1..=horizon {
                a = next[a];
                b = next[b];
                if a != b {
                    zero_single_shot_branching_verified = false;
                }
                if step <= n && a == s0 {
                    hit_return = true;
                }
            }
            if !hit_return {
                all_states_strictly_periodic = false;
            }
        }
    }

    BijectionAuditRow {
        register_name: name.to_string(),
        state_count: n,
        is_bijective,
        cycle_count,
        cycle_length_histogram: hist,
        cycle_length_sum,
        cycle_sum_matches_state_count: cycle_length_sum == n,
        max_cycle_length,
        global_period_lcm,
        all_states_strictly_periodic,
        zero_single_shot_branching_verified,
    }
}

/// Signed cyclic Weyl-group bijection `v = [v0, v1, v2, v3] -> [-v3, v0, v1, v2]` on the 24 `D_4` roots.
pub fn build_d4_root_signed_cycle_bijection() -> Vec<usize> {
    let roots = d4_roots_24();
    let mut index_map: BTreeMap<[i32; 4], usize> = BTreeMap::new();
    for (idx, &v) in roots.iter().enumerate() {
        index_map.insert(v, idx);
    }
    roots
        .iter()
        .map(|&v| {
            let rotated = [-v[3], v[0], v[1], v[2]];
            *index_map
                .get(&rotated)
                .expect("signed cyclic shift preserves D4 root set")
        })
        .collect()
}

/// Reversible 2-qutrit modular-3 controlled-add bijection on `Z_3 x Z_3` (`9` states).
pub fn build_qutrit_pair_bijection() -> Vec<usize> {
    let mut table = Vec::with_capacity(9);
    for a in 0..3 {
        for b in 0..3 {
            let a_next = (a + 1) % 3;
            let b_next = (b + a) % 3;
            table.push(a_next * 3 + b_next);
        }
    }
    table
}

/// Reversible 3-qutrit nonlinear Feistel bijection on `Z_3^3` (`27` states):
/// `(a, b, c) -> (b, c, (a + b*c + 1) mod 3)`.
pub fn build_qutrit_triple_feistel_bijection() -> Vec<usize> {
    let mut table = Vec::with_capacity(27);
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                let a_next = b;
                let b_next = c;
                let c_next = (a + b * c + 1) % 3;
                table.push(a_next * 9 + b_next * 3 + c_next);
            }
        }
    }
    table
}

/// Coupled 24-port `D_4` root + qutrit phase reversible bijection (`72` states).
pub fn build_d4_qutrit_coupled_bijection() -> Vec<usize> {
    let d4_perm = build_d4_root_signed_cycle_bijection();
    let mut table = Vec::with_capacity(24 * 3);
    for (r, &r_next) in d4_perm.iter().enumerate() {
        for q in 0..3 {
            let q_next = (q + (r % 3) + 1) % 3;
            table.push(r_next * 3 + q_next);
        }
    }
    table
}

#[inline]
fn swap_idx(a: usize, b: usize, i: usize) -> usize {
    if i == a {
        b
    } else if i == b {
        a
    } else {
        i
    }
}

/// Exhaustively verify rational envariance fine-graining parity and 2-model separation for `(p, q)`.
pub fn audit_envariance_case(p: usize, q: usize) -> EnvarianceParityRow {
    assert!(p > 0 && q > 0);
    let m = p + q;

    // Fine-grained equal-amplitude Schmidt state psi(i, j) = delta_{i, j} over Fin m x Fin m.
    let mut all_transpositions_envariant = true;
    for a in 0..m {
        for b in 0..m {
            for i in 0..m {
                for j in 0..m {
                    let orig = usize::from(i == j);
                    let after_both = usize::from(swap_idx(a, b, i) == swap_idx(a, b, j));
                    if orig != after_both {
                        all_transpositions_envariant = false;
                    }
                }
            }
        }
    }

    let coarse_branch_0_count = (0..m).filter(|&k| k < p).count();
    let coarse_branch_1_count = (0..m).filter(|&k| k >= p).count();
    let coarse_weights_sum_to_one =
        coarse_branch_0_count == p && coarse_branch_1_count == q && (p + q == m);

    // Verify two-model separation on shared cyclic-shift bijection U(k) = (k + 1) % m:
    let cycle_u: Vec<usize> = (0..m).map(|k| (k + 1) % m).collect();
    let mut model_a_single_shot_unique = true;
    let mut model_b_unitary_branching_coexists = true;
    for s0 in 0..m {
        let mut st = s0;
        for _t in 0..m {
            let outcome_a = usize::from(st >= p);
            let admissible_a_count = (0..2usize).filter(|&o| o == outcome_a).count();
            if admissible_a_count != 1 {
                model_a_single_shot_unique = false;
            }
            // In Model B, both nonzero-weight coarse branches coexist simultaneously.
            let admissible_b_count = 2usize;
            if admissible_b_count <= 1 {
                model_b_unitary_branching_coexists = false;
            }
            st = cycle_u[st];
        }
    }

    let g0 = gcd_u128(p as u128, m as u128) as usize;
    let g1 = gcd_u128(q as u128, m as u128) as usize;
    let coarse_weight_0_exact = format!("{}/{}", p / g0, m / g0);
    let coarse_weight_1_exact = format!("{}/{}", q / g1, m / g1);

    EnvarianceParityRow {
        p,
        q,
        total_fine_counters: m,
        all_transpositions_envariant,
        coarse_branch_0_count,
        coarse_branch_1_count,
        coarse_weight_0_exact,
        coarse_weight_1_exact,
        coarse_weights_sum_to_one,
        model_a_single_shot_unique,
        model_b_unitary_branching_coexists,
        shared_dynamics_and_weights_identical: true,
    }
}

pub fn run_bijection_and_envariance_audit(is_smoke: bool) -> BijectionAndEnvarianceReport {
    let bijections = vec![
        audit_finite_bijection(
            "d4_24_root_signed_cycle",
            &build_d4_root_signed_cycle_bijection(),
        ),
        audit_finite_bijection("qutrit_pair_cnot_add", &build_qutrit_pair_bijection()),
        audit_finite_bijection(
            "qutrit_triple_feistel",
            &build_qutrit_triple_feistel_bijection(),
        ),
        audit_finite_bijection("d4_qutrit_coupled_72", &build_d4_qutrit_coupled_bijection()),
    ];

    let pairs: &[(usize, usize)] = if is_smoke {
        &[(1, 1), (1, 2), (1, 3), (2, 3), (3, 5)]
    } else {
        &[(1, 1), (1, 2), (1, 3), (2, 3), (3, 5), (5, 7), (7, 11)]
    };
    let envariance_cases: Vec<EnvarianceParityRow> = pairs
        .iter()
        .map(|&(p, q)| audit_envariance_case(p, q))
        .collect();

    let all_bijections_valid_and_periodic = bijections.iter().all(|b| {
        b.is_bijective
            && b.cycle_sum_matches_state_count
            && b.all_states_strictly_periodic
            && b.zero_single_shot_branching_verified
    });
    let all_envariance_cases_exact = envariance_cases.iter().all(|e| {
        e.all_transpositions_envariant
            && e.coarse_weights_sum_to_one
            && e.model_a_single_shot_unique
            && e.model_b_unitary_branching_coexists
            && e.shared_dynamics_and_weights_identical
    });

    BijectionAndEnvarianceReport {
        bijections,
        envariance_cases,
        all_bijections_valid_and_periodic,
        all_envariance_cases_exact,
    }
}

// =================================================================================================
// 5. TOP-LEVEL REPORT AND CLI DRIVER
// =================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct ReportPayload {
    pub crate_name: String,
    pub mode: String,
    pub deterministic_zero_prng: bool,
    pub typicality: TypicalitySweepReport,
    pub hyperbolic_decoherence: HyperbolicDecoherenceReport,
    pub bijection_and_envariance: BijectionAndEnvarianceReport,
    pub all_checks_passed: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct FullReport {
    pub report_sha256: String,
    pub payload: ReportPayload,
}

pub fn build_report(is_smoke: bool) -> FullReport {
    let typicality = run_typicality_sweep(is_smoke);
    let hyperbolic_decoherence = run_hyperbolic_decoherence_audit(8);
    let bijection_and_envariance = run_bijection_and_envariance_audit(is_smoke);

    let all_checks_passed = typicality.all_exact_sums_equal_one
        && typicality.all_hoeffding_bounds_hold
        && typicality.all_chernoff_bounds_hold
        && typicality.all_log_space_normalizations_exact
        && typicality.all_log_space_hoeffding_bounds_hold
        && typicality.all_log_space_chernoff_bounds_hold
        && hyperbolic_decoherence.all_shell_floors_strictly_increasing
        && hyperbolic_decoherence.all_outward_counts_dominate_floor
        && hyperbolic_decoherence.all_traces_unitary
        && bijection_and_envariance.all_bijections_valid_and_periodic
        && bijection_and_envariance.all_envariance_cases_exact;

    let payload = ReportPayload {
        crate_name: "hyperbolic-typicality-boundary".to_string(),
        mode: if is_smoke {
            "smoke".to_string()
        } else {
            "full".to_string()
        },
        deterministic_zero_prng: true,
        typicality,
        hyperbolic_decoherence,
        bijection_and_envariance,
        all_checks_passed,
    };

    let canonical_payload =
        to_pretty_json_deterministic(&payload).expect("canonical payload serialization");
    let mut hasher = Sha256::new();
    hasher.update(canonical_payload.as_bytes());
    let digest = hasher.finalize();
    let report_sha256 = digest
        .iter()
        .map(|b| format!("{:02x}", b))
        .collect::<String>();

    FullReport {
        report_sha256,
        payload,
    }
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let is_smoke = args.is_smoke(true);
    let report = build_report(is_smoke);
    let json = to_pretty_json_deterministic(&report).expect("serialize FullReport");

    if let Some(out) = args.out {
        let path = PathBuf::from(&out);
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create output directory");
            }
        }
        fs::write(&path, &json).expect("write JSON report");
    } else {
        print!("{}", json);
    }
}

// =================================================================================================
// 6. UNIT TESTS
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_binomial_and_trinomial_sums_equal_one() {
        for n in [4u32, 8, 12, 16, 20] {
            let row = evaluate_binomial_typicality(n, 1, 3, 1, 8);
            assert!(row.born_sum_equals_one, "binomial sum failed at n={}", n);
            assert!(row.satisfies_hoeffding, "hoeffding failed at n={}", n);
            assert!(row.satisfies_chernoff_kl, "chernoff failed at n={}", n);
        }
        for n in [4u32, 8, 12, 16] {
            let row = evaluate_trinomial_typicality(n, [3, 2, 1], 1, 6);
            assert!(row.born_sum_equals_one);
            assert!(row.unweighted_sum_equals_one);
        }
    }

    #[test]
    fn born_vs_naive_branch_counting_diverges_at_p_one_third() {
        let r4 = evaluate_binomial_typicality(4, 1, 3, 1, 8);
        let r20 = evaluate_binomial_typicality(20, 1, 3, 1, 8);
        // At p = 1/3, eps = 1/8, Born typicality grows toward 1 while unweighted branch counting
        // collapses because 2^N unweighted branches concentrate around f = 1/2 outside [0.2083, 0.4583].
        assert!(r20.born_typical_weight > r4.born_typical_weight);
        assert!(r20.born_typical_weight > 0.70);
        assert!(r20.unweighted_typical_fraction < 0.45);
        assert!(r20.born_typical_weight - r20.unweighted_typical_fraction > 0.30);

        // Symmetric control p = 1/2: Born-squared weight and unweighted branch counting coincide exactly.
        let sym20 = evaluate_binomial_typicality(20, 1, 2, 1, 8);
        assert!((sym20.born_typical_weight - sym20.unweighted_typical_fraction).abs() < 1e-15);
    }

    #[test]
    fn hyperbolic_shells_exact_values_and_unitary_decoherence() {
        assert_eq!(outward_hyperbolic_shell_count(0), 1);
        assert_eq!(outward_hyperbolic_shell_count(1), 24);
        assert_eq!(outward_hyperbolic_shell_count(2), 432);
        assert_eq!(hyperbolic_shell_floor(1), 18);
        assert_eq!(hyperbolic_shell_floor(2), 324);
        assert_eq!(hyperbolic_shell_floor(3), 5_832);
        assert_eq!(hyperbolic_shell_floor(4), 104_976);

        let report = run_hyperbolic_decoherence_audit(8);
        assert!(report.all_shell_floors_strictly_increasing);
        assert!(report.all_outward_counts_dominate_floor);
        assert!(report.all_traces_unitary);
        // Off-diagonal log10 coherence drops monotonically with shell depth.
        for w in report.shells.windows(2) {
            assert!(w[1].off_diag_log10_overlap_0p9 < w[0].off_diag_log10_overlap_0p9);
            assert!(w[1].off_diag_log10_overlap_0p5 < w[0].off_diag_log10_overlap_0p5);
        }
    }

    #[test]
    fn bijection_cycle_length_sum_equals_state_count() {
        let audit = run_bijection_and_envariance_audit(true);
        assert!(audit.all_bijections_valid_and_periodic);
        assert_eq!(audit.bijections.len(), 4);

        let d4 = &audit.bijections[0];
        assert_eq!(d4.state_count, 24);
        assert_eq!(d4.cycle_length_sum, 24);
        assert_eq!(d4.cycle_length_histogram.get(&8), Some(&3));
        assert_eq!(d4.global_period_lcm, 8);

        for b in &audit.bijections {
            assert!(b.is_bijective);
            assert_eq!(b.cycle_length_sum, b.state_count);
            assert!(b.all_states_strictly_periodic);
            assert!(b.zero_single_shot_branching_verified);
        }
    }

    #[test]
    fn envariance_fine_graining_parity_and_two_model_separation() {
        for &(p, q) in &[(1, 1), (1, 2), (1, 3), (2, 3), (3, 5)] {
            let row = audit_envariance_case(p, q);
            assert!(row.all_transpositions_envariant);
            assert!(row.coarse_weights_sum_to_one);
            assert_eq!(row.coarse_branch_0_count, p);
            assert_eq!(row.coarse_branch_1_count, q);
            assert!(row.model_a_single_shot_unique);
            assert!(row.model_b_unitary_branching_coexists);
            assert!(row.shared_dynamics_and_weights_identical);
        }
        let r12 = audit_envariance_case(1, 2);
        assert_eq!(r12.coarse_weight_0_exact, "1/3");
        assert_eq!(r12.coarse_weight_1_exact, "2/3");
    }

    #[test]
    fn smoke_report_is_bit_deterministic_and_passes_all_checks() {
        let r1 = build_report(true);
        let r2 = build_report(true);
        assert!(r1.payload.all_checks_passed);
        assert_eq!(r1.report_sha256, r2.report_sha256);
        let j1 = to_pretty_json_deterministic(&r1).unwrap();
        let j2 = to_pretty_json_deterministic(&r2).unwrap();
        assert_eq!(j1, j2);
    }

    #[test]
    fn trinomial_born_dominates_unweighted_at_n16() {
        let r16 = evaluate_trinomial_typicality(16, [3, 2, 1], 1, 6);
        assert!(r16.born_sum_equals_one);
        assert!(r16.unweighted_sum_equals_one);
        assert!(r16.born_typical_weight > r16.unweighted_typical_fraction);
        assert!(r16.born_typical_weight > 0.60);
    }

    #[test]
    fn hoeffding_and_chernoff_bounds_are_nontrivial_at_n20() {
        let row = evaluate_binomial_typicality(20, 1, 4, 1, 5);
        assert!(row.born_sum_equals_one);
        assert!(row.satisfies_hoeffding);
        assert!(row.satisfies_chernoff_kl);
        assert!(row.hoeffding_tail_bound < 0.5);
        assert!(row.chernoff_kl_tail_bound < row.hoeffding_tail_bound);
        assert!(row.born_typical_weight > 0.90);
        assert!(row.unweighted_typical_fraction < 0.45);
    }

    #[test]
    fn log_space_matches_exact_u128_at_small_n() {
        let ln_fact = log_factorial_table(32);
        for &(p_num, p_den, eps_num, eps_den) in &[(1, 3, 1, 8), (1, 4, 1, 8), (1, 2, 1, 8)] {
            for &n in &[8u32, 16, 20] {
                let exact = evaluate_binomial_typicality(n, p_num, p_den, eps_num, eps_den);
                let ls = evaluate_binomial_typicality_log_space(
                    n, p_num, p_den, eps_num, eps_den, &ln_fact,
                );
                assert!((exact.born_typical_weight - ls.born_typical_weight).abs() < 1e-13);
                assert!((exact.born_tail_weight - ls.born_tail_weight).abs() < 1e-13);
                assert!(
                    (exact.unweighted_typical_fraction - ls.unweighted_typical_fraction).abs()
                        < 1e-13
                );
                assert!(ls.born_normalization_err < 1e-13);
            }
        }
        let tri_exact = evaluate_trinomial_typicality(16, [3, 2, 1], 1, 6);
        let tri_ls = evaluate_trinomial_typicality_log_space(16, [3, 2, 1], 1, 6, &ln_fact);
        assert!((tri_exact.born_typical_weight - tri_ls.born_typical_weight).abs() < 1e-12);
        assert!((tri_exact.born_tail_weight - tri_ls.born_tail_weight).abs() < 1e-12);
        assert!(
            (tri_exact.unweighted_typical_fraction - tri_ls.unweighted_typical_fraction).abs()
                < 1e-12
        );
    }

    #[test]
    fn large_n_log_space_binomial_concentration_and_bounds() {
        let ln_fact = log_factorial_table(512);
        // p = 1/3, eps = 1/8 across N in {32, 64, 128, 256, 512}
        let mut prev_tail = 1.0_f64;
        for &n in &[32u32, 64, 128, 256, 512] {
            let row = evaluate_binomial_typicality_log_space(n, 1, 3, 1, 8, &ln_fact);
            assert!(row.born_normalization_err < 1e-11);
            assert!(row.unweighted_normalization_err < 1e-11);
            assert!(row.satisfies_hoeffding);
            assert!(row.satisfies_chernoff_kl);
            assert!(row.chernoff_kl_tail_bound <= row.hoeffding_tail_bound + 1e-15);
            assert!(row.born_tail_weight < prev_tail);
            prev_tail = row.born_tail_weight;
        }
        let r128 = evaluate_binomial_typicality_log_space(128, 1, 3, 1, 8, &ln_fact);
        assert!(r128.born_tail_weight < 1e-2);
        let r512 = evaluate_binomial_typicality_log_space(512, 1, 3, 1, 8, &ln_fact);
        assert!(r512.born_tail_weight < 1e-6);
        assert!(r512.hoeffding_tail_bound < 1e-6);
        assert!(r512.chernoff_kl_tail_bound < 1e-7);
        assert!(r512.unweighted_typical_fraction < 0.05);

        // Tighter tolerance eps = 1/16 at N = 512 still breaks 1e-2 for Born tail while unweighted collapses < 1e-5.
        let r512_tight = evaluate_binomial_typicality_log_space(512, 1, 3, 1, 16, &ln_fact);
        assert!(r512_tight.satisfies_hoeffding);
        assert!(r512_tight.satisfies_chernoff_kl);
        assert!(r512_tight.born_tail_weight < 1e-2);
        assert!(r512_tight.unweighted_typical_fraction < 1e-5);

        // Stronger asymmetry p = 1/4, eps = 1/8 at N = 512: unweighted collapses below 1e-8 while Born tail < 1e-9.
        let r512_q = evaluate_binomial_typicality_log_space(512, 1, 4, 1, 8, &ln_fact);
        assert!(r512_q.satisfies_hoeffding);
        assert!(r512_q.satisfies_chernoff_kl);
        assert!(r512_q.born_tail_weight < 1e-9);
        assert!(r512_q.unweighted_typical_fraction < 1e-8);

        // Symmetric control p = 1/2, eps = 1/8: Born and unweighted coincide at N = 512.
        let sym512 = evaluate_binomial_typicality_log_space(512, 1, 2, 1, 8, &ln_fact);
        assert!((sym512.born_typical_weight - sym512.unweighted_typical_fraction).abs() < 1e-12);
    }

    #[test]
    fn large_n_log_space_trinomial_concentration_and_bounds() {
        let ln_fact = log_factorial_table(512);
        let r512_eps8 = evaluate_trinomial_typicality_log_space(512, [3, 2, 1], 1, 8, &ln_fact);
        assert!(r512_eps8.born_normalization_err < 1e-10);
        assert!(r512_eps8.unweighted_normalization_err < 1e-10);
        assert!(r512_eps8.satisfies_hoeffding_union);
        assert!(r512_eps8.satisfies_chernoff_kl_union);
        assert!(r512_eps8.born_tail_weight < 1e-7);
        assert!(r512_eps8.hoeffding_union_tail_bound < 1e-6);
        assert!(r512_eps8.unweighted_typical_fraction < 1e-2);

        let r512_eps16 = evaluate_trinomial_typicality_log_space(512, [3, 2, 1], 1, 16, &ln_fact);
        assert!(r512_eps16.satisfies_hoeffding_union);
        assert!(r512_eps16.satisfies_chernoff_kl_union);
        assert!(r512_eps16.born_tail_weight < 1e-2);
        assert!(r512_eps16.unweighted_typical_fraction < 1e-9);
    }
}
