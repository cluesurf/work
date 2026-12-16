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
    // Decompose `mask` into connected components along the linear path 0 - 1 - 2 - 3 - 4.
    // Edge labels: (0,1)=3, (1,2)=4, (2,3)=3, (3,4)=4.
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
        let end = i - 1; // inclusive
        let comp_order = match (start, end) {
            (a, b) if a == b => 2,      // A_1
            (0, 1) | (2, 3) => 6,       // A_2 ({3})
            (1, 2) | (3, 4) => 8,       // B_2 ({4})
            (0, 2) | (1, 3) | (2, 4) => 48, // B_3 ({3,4} or {4,3})
            (0, 3) => 1152,             // F_4 ({3,4,3})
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
    pub flux_quantum_q: f64,
    pub cusp_rank_j: usize,
    pub log10_vol_ball: f64,
    pub log10_spacing_delta_lambda: f64,
    pub meets_1e_minus_120: bool,
    pub min_24cells_at_24_cusps_per_cell: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct DirectShellCheckRow {
    pub dimension_j: usize,
    pub radius_r: f64,
    pub shell_width_delta_lambda: f64,
    pub actual_lattice_points_in_shell: usize,
    pub bp_asymptotic_expected_points: f64,
    pub ratio_actual_over_asymptotic: f64,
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
    pub j_min_for_q_0_03: usize,
    pub j_min_for_q_0_05: usize,
    pub j_min_for_q_0_10: usize,
    pub optimal_j_for_q_0_10: usize,
    pub optimal_log10_delta_lambda_q_0_10: f64,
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

/// Exact `log10(Delta Lambda_BP)` for even cusp rank `J = 2m` at `R = 1` (`M_Pl = 1`):
/// `Delta Lambda_BP = (m - 1)! / pi^m * q^(2m)`.
fn log10_bp_spacing(j_even: usize, q: f64) -> (f64, f64) {
    assert!(j_even >= 2 && j_even.is_multiple_of(2));
    let m = j_even / 2;
    let log10_vol_ball = (m as f64) * PI.log10() - log10_factorial(m);
    let log10_spacing = log10_factorial(m - 1) - (m as f64) * PI.log10() + (j_even as f64) * q.log10();
    (log10_vol_ball, log10_spacing)
}

fn find_min_even_j_below_120(q: f64) -> usize {
    for m in 1..=2000 {
        let j = 2 * m;
        let (_, log10_dl) = log10_bp_spacing(j, q);
        if log10_dl < -120.0 {
            return j;
        }
    }
    0
}

/// Recursively count integer lattice points `n in Z^J` such that
/// `r2_lo <= sum_i (q_i * n_i)^2 <= r2_hi`.
fn count_lattice_shell(qs: &[f64], idx: usize, acc_r2: f64, r2_lo: f64, r2_hi: f64) -> usize {
    if acc_r2 > r2_hi {
        return 0;
    }
    if idx == qs.len() {
        return usize::from(acc_r2 >= r2_lo);
    }
    let rem = r2_hi - acc_r2;
    let max_n = (rem.sqrt() / qs[idx]).floor() as i64;
    let mut total = 0_usize;
    for n in -max_n..=max_n {
        let term = (qs[idx] * (n as f64)).powi(2);
        total += count_lattice_shell(qs, idx + 1, acc_r2 + term, r2_lo, r2_hi);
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

    // Verify exact Gram determinant of vertex figure {4,3,4} = tilde{C}_3:
    // d0=1, d1=1, d2=1 - 1/2 = 1/2, d3=1/2 - 1/4*1 = 1/4, d4=1/4 - 1/2*(1/2) = 0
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

    // 2. Bousso-Polchinski grid spacing & minimum cusp ranks
    let j_min_003 = find_min_even_j_below_120(0.03);
    let j_min_005 = find_min_even_j_below_120(0.05);
    let j_min_010 = find_min_even_j_below_120(0.10);

    // Optimal cusp rank for q = 0.10: m* = floor(pi / q^2) = 314 => J* = 628
    let opt_m_010 = (PI / (0.10 * 0.10)).floor() as usize;
    let opt_j_010 = 2 * opt_m_010;
    let (_, opt_log10_010) = log10_bp_spacing(opt_j_010, 0.10);

    let bp_queries = [
        (0.03, 80),
        (0.03, j_min_003),
        (0.05, 100),
        (0.05, j_min_005),
        (0.05, 200),
        (0.10, 100),
        (0.10, 200),
        (0.10, j_min_010),
        (0.10, opt_j_010),
    ];
    let mut bp_rows = Vec::with_capacity(bp_queries.len());
    for &(q, j) in &bp_queries {
        let (lvol, ldl) = log10_bp_spacing(j, q);
        bp_rows.push(BoussoPolchinskiRow {
            flux_quantum_q: q,
            cusp_rank_j: j,
            log10_vol_ball: lvol,
            log10_spacing_delta_lambda: ldl,
            meets_1e_minus_120: ldl < -120.0,
            min_24cells_at_24_cusps_per_cell: j.div_ceil(24),
        });
    }

    // 3. Direct exact lattice-point shell verification at J = 4, 6 with incommensurate q_i
    let direct_configs: [(&[f64], f64, f64); 2] = [
        (&[0.31, 0.37, 0.41, 0.43], 2.0, 0.40),
        (&[0.47, 0.51, 0.53, 0.57, 0.59, 0.61], 2.2, 0.50),
    ];
    let mut direct_shell_checks = Vec::new();
    for &(qs, r, dl) in &direct_configs {
        let j = qs.len();
        let m = j / 2;
        let actual = count_lattice_shell(qs, 0, 0.0, r * r, r * r + dl);
        let q_prod: f64 = qs.iter().product();
        let fact_m: f64 = (1..=m).map(|k| k as f64).product();
        let vol_shell = (PI.powi(m as i32) / fact_m)
            * ((r * r + dl).powi(m as i32) - (r * r).powi(m as i32));
        let expected = vol_shell / q_prod;
        direct_shell_checks.push(DirectShellCheckRow {
            dimension_j: j,
            radius_r: r,
            shell_width_delta_lambda: dl,
            actual_lattice_points_in_shell: actual,
            bp_asymptotic_expected_points: expected,
            ratio_actual_over_asymptotic: (actual as f64) / expected,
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
        j_min_for_q_0_03: j_min_003,
        j_min_for_q_0_05: j_min_005,
        j_min_for_q_0_10: j_min_010,
        optimal_j_for_q_0_10: opt_j_010,
        optimal_log10_delta_lambda_q_0_10: opt_log10_010,
        bp_rows,
        direct_shell_checks,
    }
}
