#![forbid(unsafe_code)]
#![deny(warnings)]

use std::f64::consts::PI;

use num_rational::Ratio;
use serde::Serialize;

type Rat = Ratio<i64>;

fn rat(n: i64, d: i64) -> Rat {
    Rat::new(n, d)
}

/// Exact parabolic subgroup order for any subset `mask in 0..32` of `{0,1,2,3,4}`
/// in the hyperbolic Coxeter group `W({3,4,3,4})`.
/// Returns `None` if infinite (`{1,2,3,4} = {4,3,4} = tilde{C}_3` affine Euclidean cusp,
/// or `{0,1,2,3,4}` full hyperbolic group).
pub fn parabolic_order_3434(mask: u8) -> Option<i64> {
    if mask == 0b11111 || mask == 0b11110 {
        return None;
    }
    let mut order = 1_i64;
    let mut i = 0_usize;
    while i < 5 {
        if (mask & (1 << i)) == 0 {
            i += 1;
            continue;
        }
        let start = i;
        while i < 5 && (mask & (1 << i)) != 0 {
            i += 1;
        }
        let end = i - 1;
        let comp_order = match (start, end) {
            (a, b) if a == b => 2,
            (0, 1) | (2, 3) => 6,
            (1, 2) | (3, 4) => 8,
            (0, 2) | (1, 3) | (2, 4) => 48,
            (0, 3) => 1152,
            _ => unreachable!("infinite component already filtered"),
        };
        order *= comp_order;
    }
    Some(order)
}

#[derive(Debug, Clone, Serialize)]
pub struct ParabolicLevelSummary {
    pub subset_size: usize,
    pub finite_subset_count: usize,
    pub infinite_subset_count: usize,
    pub signed_contribution_exact: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct BoussoPolchinskiRow {
    pub flux_quantum_geom_mean_q: f64,
    pub cusp_rank_j: usize,
    pub log10_vol_ball: f64,
    pub log10_distinct_spacing_delta_lambda: f64,
    pub meets_1e_minus_120: bool,
    pub min_24cells_rt_6_cusps_per_cell: usize,
    pub trivial_vertex_lower_bound_cells: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct FluxQuantumOptimumRow {
    pub flux_quantum_geom_mean_q: f64,
    pub j_min_for_1e_minus_120: Option<usize>,
    pub optimal_cusp_rank_j_star: usize,
    pub optimal_log10_distinct_spacing: f64,
    pub clears_1e_minus_120_at_r1: bool,
    pub rt_cells_at_j_min_or_star: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct DirectShellCheckRow {
    pub dimension_j: usize,
    pub radius_r: f64,
    pub shell_width_delta_lambda: f64,
    pub actual_distinct_orthant_points: usize,
    pub actual_strict_positive_orthant_points: usize,
    pub bp_orthant_asymptotic_expected: f64,
    pub ratio_nonneg_over_asymptotic: f64,
    pub ratio_pos_over_asymptotic: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct FluxLandscapeAudit {
    pub total_parabolic_subsets: usize,
    pub finite_parabolic_subsets: usize,
    pub infinite_parabolic_subsets: usize,
    pub vertex_figure_434_gram_det_exact: String,
    pub orbifold_euler_char_exact: String,
    pub f4_order: i64,
    pub ideal_24cell_euler_char_exact: String,
    pub coxeter_simplex_volume: f64,
    pub ideal_24cell_volume_4pi2_over_3: f64,
    pub level_summaries: Vec<ParabolicLevelSummary>,
    pub orthant_sign_degeneracy_included: bool,
    pub q_crit_for_1e_minus_120_at_r1: f64,
    pub j_min_for_q_0_02: Option<usize>,
    pub j_min_for_q_0_03: Option<usize>,
    pub j_min_for_q_0_04: Option<usize>,
    pub j_min_for_q_0_05: Option<usize>,
    pub j_min_for_q_0_10: Option<usize>,
    pub optimal_j_for_q_0_05: usize,
    pub optimal_log10_delta_lambda_q_0_05: f64,
    pub optimal_j_for_q_0_10: usize,
    pub optimal_log10_delta_lambda_q_0_10: f64,
    pub q_optimum_summaries: Vec<FluxQuantumOptimumRow>,
    pub bp_rows: Vec<BoussoPolchinskiRow>,
    pub direct_shell_checks: Vec<DirectShellCheckRow>,
}

fn log10_factorial(m: usize) -> f64 {
    let mut s = 0.0_f64;
    for k in 2..=m {
        s += (k as f64).log10();
    }
    s
}

/// Exact `log10(Delta Lambda_distinct)` between DISTINCT values of
/// `Lambda_eff(n) = -R^2 + sum_{i=1}^J q_i^2 n_i^2` for even cusp rank `J = 2m`
/// and incommensurate flux quanta with geometric mean `q = (prod_i q_i)^{1/J}` at `R = 1`:
///
/// Because `n_i -> -n_i` produces `2^J = 4^m` sign-degenerate copies at the exact same energy,
/// restricting to the distinct non-negative orthant `n_i >= 0` multiplies the shell spacing by `2^J`:
///   `Delta Lambda_distinct(2m, R, q) = 2^{2m} * ((m - 1)! / (pi^m R^{2m-2})) * q^{2m}`
///                                    = `((m - 1)! / (pi^m R^{2m-2})) * (2q)^{2m}`.
fn log10_bp_distinct_spacing(j_even: usize, q: f64) -> (f64, f64) {
    assert!(j_even >= 2 && j_even.is_multiple_of(2));
    let m = j_even / 2;
    let log10_vol_ball = (m as f64) * PI.log10() - log10_factorial(m);
    let log10_spacing =
        log10_factorial(m - 1) - (m as f64) * PI.log10() + (j_even as f64) * (2.0 * q).log10();
    (log10_vol_ball, log10_spacing)
}

fn optimal_even_j_and_log10(q: f64) -> (usize, f64) {
    let m_star = (PI / (4.0 * q * q)).floor().max(1.0) as usize;
    let j_star = 2 * m_star;
    let (_, best_l) = log10_bp_distinct_spacing(j_star, q);
    // Check adjacent even rank in case of exact boundary rounding
    let (_, next_l) = log10_bp_distinct_spacing(j_star + 2, q);
    if next_l < best_l {
        (j_star + 2, next_l)
    } else {
        (j_star, best_l)
    }
}

fn find_min_even_j_below_120(q: f64) -> Option<usize> {
    let (j_star, best_l) = optimal_even_j_and_log10(q);
    if best_l >= -120.0 {
        return None;
    }
    let m_max = j_star / 2 + 2;
    for m in 1..=m_max {
        let j = 2 * m;
        let (_, log10_dl) = log10_bp_distinct_spacing(j, q);
        if log10_dl < -120.0 {
            return Some(j);
        }
    }
    None
}

/// Find the sharp critical geometric-mean flux quantum `q_crit` at `R = 1` below which
/// `min_{J even} Delta Lambda_distinct(J, 1, q) < 10^{-120}`.
fn find_q_crit_at_r1() -> f64 {
    let mut lo = 0.01_f64;
    let mut hi = 0.10_f64;
    for _ in 0..60 {
        let mid = 0.5 * (lo + hi);
        let (_, opt_l) = optimal_even_j_and_log10(mid);
        if opt_l < -120.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Recursively count DISTINCT orthant integer vectors `n in Z_{>= min_n}^J`
/// (`min_n = 0` for non-negative orthant including boundary faces, `min_n = 1` for strict interior)
/// such that `r2_lo <= sum_i (q_i * n_i)^2 <= r2_hi`.
fn count_orthant_shell(
    qs: &[f64],
    min_n: usize,
    idx: usize,
    acc_r2: f64,
    r2_lo: f64,
    r2_hi: f64,
) -> usize {
    if acc_r2 > r2_hi {
        return 0;
    }
    if idx == qs.len() {
        return usize::from(acc_r2 >= r2_lo);
    }
    let rem = r2_hi - acc_r2;
    let max_n = (rem.sqrt() / qs[idx]).floor() as usize;
    let mut total = 0_usize;
    for n in min_n..=max_n {
        let term = (qs[idx] * (n as f64)).powi(2);
        total += count_orthant_shell(qs, min_n, idx + 1, acc_r2 + term, r2_lo, r2_hi);
    }
    total
}

pub fn run_flux_landscape_audit() -> FluxLandscapeAudit {
    // 1. Exhaustive 32-subset Serre orbifold Euler characteristic of W({3,4,3,4})
    let mut level_sums = [rat(0, 1); 6];
    let mut finite_counts = [0_usize; 6];
    let mut infinite_counts = [0_usize; 6];
    let mut total_finite = 0_usize;
    let mut total_infinite = 0_usize;
    let mut chi_orb = rat(0, 1);

    for mask in 0_u8..32 {
        let sz = mask.count_ones() as usize;
        if let Some(ord) = parabolic_order_3434(mask) {
            total_finite += 1;
            finite_counts[sz] += 1;
            let sign = if sz.is_multiple_of(2) { 1 } else { -1 };
            let contrib = rat(sign, ord);
            level_sums[sz] += contrib;
            chi_orb += contrib;
        } else {
            total_infinite += 1;
            infinite_counts[sz] += 1;
        }
    }
    assert_eq!(total_finite, 30);
    assert_eq!(total_infinite, 2);
    assert_eq!(chi_orb, rat(1, 1152));

    let d1 = rat(1, 1);
    let d2 = d1 - rat(1, 2);
    let d3 = d2 - rat(1, 4) * d1;
    let d4 = d3 - rat(1, 2) * d2;
    assert_eq!(d4, rat(0, 1));

    let f4_order = 1152_i64;
    let chi_24cell = chi_orb * rat(f4_order, 1);
    assert_eq!(chi_24cell, rat(1, 1));

    let vol_24cell = 4.0 * PI * PI / 3.0;
    let vol_simplex = vol_24cell / (f4_order as f64);

    let level_summaries: Vec<ParabolicLevelSummary> = (0..=5)
        .map(|sz| ParabolicLevelSummary {
            subset_size: sz,
            finite_subset_count: finite_counts[sz],
            infinite_subset_count: infinite_counts[sz],
            signed_contribution_exact: if *level_sums[sz].denom() == 1 {
                format!("{}", level_sums[sz].numer())
            } else {
                format!("{}/{}", level_sums[sz].numer(), level_sums[sz].denom())
            },
        })
        .collect();

    // 2. Orthant-corrected distinct Bousso-Polchinski grid spacing & phase boundary q_crit
    let q_crit = find_q_crit_at_r1();
    let j_min_002 = find_min_even_j_below_120(0.02);
    let j_min_003 = find_min_even_j_below_120(0.03);
    let j_min_004 = find_min_even_j_below_120(0.04);
    let j_min_005 = find_min_even_j_below_120(0.05);
    let j_min_010 = find_min_even_j_below_120(0.10);

    let (opt_j_005, opt_log10_005) = optimal_even_j_and_log10(0.05);
    let (opt_j_010, opt_log10_010) = optimal_even_j_and_log10(0.10);

    let q_scan = [0.02_f64, 0.03, 0.04, 0.05, 0.06, 0.10];
    let q_optimum_summaries: Vec<FluxQuantumOptimumRow> = q_scan
        .iter()
        .map(|&q| {
            let j_min = find_min_even_j_below_120(q);
            let (j_star, opt_l) = optimal_even_j_and_log10(q);
            let ref_j = j_min.unwrap_or(j_star);
            FluxQuantumOptimumRow {
                flux_quantum_geom_mean_q: q,
                j_min_for_1e_minus_120: j_min,
                optimal_cusp_rank_j_star: j_star,
                optimal_log10_distinct_spacing: opt_l,
                clears_1e_minus_120_at_r1: j_min.is_some(),
                rt_cells_at_j_min_or_star: ref_j.div_ceil(6),
            }
        })
        .collect();

    let bp_queries = [
        (0.02, j_min_002.unwrap()),
        (0.03, j_min_003.unwrap()),
        (0.04, j_min_004.unwrap()),
        (0.05, 144),
        (0.05, j_min_005.unwrap()),
        (0.05, opt_j_005),
        (0.06, optimal_even_j_and_log10(0.06).0),
        (0.10, opt_j_010),
    ];
    let mut bp_rows = Vec::with_capacity(bp_queries.len());
    for &(q, j) in &bp_queries {
        let (lvol, ldl) = log10_bp_distinct_spacing(j, q);
        bp_rows.push(BoussoPolchinskiRow {
            flux_quantum_geom_mean_q: q,
            cusp_rank_j: j,
            log10_vol_ball: lvol,
            log10_distinct_spacing_delta_lambda: ldl,
            meets_1e_minus_120: ldl < -120.0,
            min_24cells_rt_6_cusps_per_cell: j.div_ceil(6),
            trivial_vertex_lower_bound_cells: j.div_ceil(24),
        });
    }

    // 3. Direct exact distinct orthant (n_i >= 0 and strict interior n_i >= 1) lattice-point shell
    //    verification with incommensurate flux quanta q_i, bracketing 2^{-J} * Vol_shell / prod(q_i).
    let direct_configs: [(&[f64], f64, f64); 2] = [
        (&[0.17, 0.19, 0.23, 0.29], 3.5, 0.30),
        (&[0.23, 0.29, 0.31, 0.37, 0.41, 0.43], 3.6, 0.30),
    ];
    let mut direct_shell_checks = Vec::new();
    for &(qs, r, dl) in &direct_configs {
        let j = qs.len();
        let m = j / 2;
        let actual_nonneg = count_orthant_shell(qs, 0, 0, 0.0, r * r, r * r + dl);
        let actual_pos = count_orthant_shell(qs, 1, 0, 0.0, r * r, r * r + dl);
        let q_prod: f64 = qs.iter().product();
        let fact_m: f64 = (1..=m).map(|k| k as f64).product();
        let vol_shell = (PI.powi(m as i32) / fact_m)
            * ((r * r + dl).powi(m as i32) - (r * r).powi(m as i32));
        let orthant_expected = vol_shell / (2.0_f64.powi(j as i32) * q_prod);
        direct_shell_checks.push(DirectShellCheckRow {
            dimension_j: j,
            radius_r: r,
            shell_width_delta_lambda: dl,
            actual_distinct_orthant_points: actual_nonneg,
            actual_strict_positive_orthant_points: actual_pos,
            bp_orthant_asymptotic_expected: orthant_expected,
            ratio_nonneg_over_asymptotic: (actual_nonneg as f64) / orthant_expected,
            ratio_pos_over_asymptotic: (actual_pos as f64) / orthant_expected,
        });
    }

    FluxLandscapeAudit {
        total_parabolic_subsets: 32,
        finite_parabolic_subsets: total_finite,
        infinite_parabolic_subsets: total_infinite,
        vertex_figure_434_gram_det_exact: "0".to_string(),
        orbifold_euler_char_exact: format!("{}/{}", chi_orb.numer(), chi_orb.denom()),
        f4_order,
        ideal_24cell_euler_char_exact: format!("{}", chi_24cell.numer()),
        coxeter_simplex_volume: vol_simplex,
        ideal_24cell_volume_4pi2_over_3: vol_24cell,
        level_summaries,
        orthant_sign_degeneracy_included: true,
        q_crit_for_1e_minus_120_at_r1: q_crit,
        j_min_for_q_0_02: j_min_002,
        j_min_for_q_0_03: j_min_003,
        j_min_for_q_0_04: j_min_004,
        j_min_for_q_0_05: j_min_005,
        j_min_for_q_0_10: j_min_010,
        optimal_j_for_q_0_05: opt_j_005,
        optimal_log10_delta_lambda_q_0_05: opt_log10_005,
        optimal_j_for_q_0_10: opt_j_010,
        optimal_log10_delta_lambda_q_0_10: opt_log10_010,
        q_optimum_summaries,
        bp_rows,
        direct_shell_checks,
    }
}
