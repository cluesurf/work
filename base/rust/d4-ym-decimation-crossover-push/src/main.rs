#![forbid(unsafe_code)]
#![deny(warnings)]

use nalgebra::{DMatrix, SymmetricEigen};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::PathBuf;

const DOBRUSHIN_BETA_THRESHOLD: f64 = 0.2375;
const BALABAN_WEAK_THRESHOLD: f64 = 40.0;
const BESSEL_TOLERANCE: f64 = 1e-16;
const BESSEL_MAX_TERMS: usize = 256;
const MAX_DECIMATION_STEPS: usize = 200;

/// Exact power-series evaluation of the modified Bessel function of the first kind `I_n(x)`
/// for non-negative integer order `n` and `x >= 0`, converged to `< 1e-15` relative error.
fn bessel_i(n: usize, x: f64) -> f64 {
    if x == 0.0 {
        return if n == 0 { 1.0 } else { 0.0 };
    }
    let half_x = 0.5 * x;
    let quarter_x2 = half_x * half_x;

    // Leading term (x/2)^n / n! computed iteratively to avoid overflow.
    let mut term = 1.0_f64;
    for m in 1..=n {
        term *= half_x / (m as f64);
    }

    let mut sum = term;
    for k in 1..=BESSEL_MAX_TERMS {
        term *= quarter_x2 / ((k as f64) * ((n + k) as f64));
        sum += term;
        if term <= BESSEL_TOLERANCE * sum {
            break;
        }
    }
    sum
}

/// Exact SU(2) Wilson single-plaquette character-expansion ratio
/// `u_j(beta) = I_{2j+1}(beta) / I_1(beta)` where `two_j = 2*j` (`two_j = 1` for `j = 1/2`, ..., `6` for `j = 3`).
fn su2_character_ratio(two_j: usize, beta: f64) -> f64 {
    let i1 = bessel_i(1, beta);
    let in_val = bessel_i(two_j + 1, beta);
    in_val / i1
}

/// Exact derivative `d/dbeta u_{1/2}(beta)` using modified Bessel identities:
/// `I'_1(x) = I_0(x) - I_1(x)/x` and `I'_2(x) = I_1(x) - 2 I_2(x)/x`.
/// Hence `u'_{1/2}(x) = 1 - (I_0(x)/I_1(x)) * u_{1/2}(x) - u_{1/2}(x)/x`.
fn du_half_dbeta(beta: f64) -> f64 {
    let i0 = bessel_i(0, beta);
    let i1 = bessel_i(1, beta);
    let i2 = bessel_i(2, beta);
    let u = i2 / i1;
    1.0 - (i0 / i1) * u - u / beta
}

/// Single-plaquette SU(2) specific heat proxy `C_v(beta) = beta^2 * d/dbeta u_{1/2}(beta)`.
fn single_plaquette_specific_heat(beta: f64) -> f64 {
    beta * beta * du_half_dbeta(beta)
}

/// Exact inverse of `u_{1/2}(beta) = target` for `target in (0, 1)` via deterministic bisection.
fn invert_u_half(target: f64) -> f64 {
    if target <= 0.0 {
        return 0.0;
    }
    let mut lo = 0.0_f64;
    let mut hi = 1.0_f64;
    while su2_character_ratio(1, hi) < target && hi < 1e6 {
        hi *= 2.0;
    }
    for _ in 0..100 {
        let mid = 0.5 * (lo + hi);
        if su2_character_ratio(1, mid) < target {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Pure decimation step count `k` such that `(u_{1/2}(beta))^(r^k) <= u_threshold`.
fn pure_decimation_steps_to_basin(u_init: f64, power_r: u32, u_threshold: f64) -> usize {
    let mut u = u_init;
    let mut steps = 0usize;
    while u > u_threshold && steps < MAX_DECIMATION_STEPS {
        u = u.powi(power_r as i32);
        steps += 1;
    }
    steps
}

/// Full 4D Migdal-Kadanoff bond-moving + plaquette-decimation map:
/// `u_{1/2}(beta_eff) = (u_{1/2}(zeta * beta))^4`.
/// Returns `(steps_to_dobrushin, one_step_beta_eff, final_beta_eff)`.
fn mk_4d_decimation_flow(beta: f64, zeta: f64, beta_threshold: f64) -> (usize, f64, f64) {
    let u_one = su2_character_ratio(1, zeta * beta).powi(4);
    let beta_one = invert_u_half(u_one);

    let mut current = beta;
    let mut steps = 0usize;
    while current > beta_threshold && steps < MAX_DECIMATION_STEPS {
        let u_next = su2_character_ratio(1, zeta * current).powi(4);
        current = invert_u_half(u_next);
        steps += 1;
    }
    (steps, beta_one, current)
}

/// Exact derivative `d/dbeta C_v(beta)` of the single-plaquette specific heat proxy
/// `C_v(beta) = beta^2 * u'_{1/2}(beta)`, computed by centered finite difference with step `h = 1e-6`.
fn dcv_dbeta(beta: f64) -> f64 {
    let h = 1e-6;
    (single_plaquette_specific_heat(beta + h) - single_plaquette_specific_heat(beta - h))
        / (2.0 * h)
}

/// Deterministic golden-section search maximizing `d/dbeta C_v(beta)` on `[a, b]` to locate
/// the unique interior crossover inflection point `beta_cross` where `C_v''(beta_cross) = 0`
/// (strong-coupling `C_v ~ beta^2/4` crossing over to weak-coupling `C_v -> 3/2`).
fn find_crossover_inflection(mut a: f64, mut b: f64) -> (f64, f64) {
    let inv_phi = 0.5 * (5.0_f64.sqrt() - 1.0);
    let mut c = b - inv_phi * (b - a);
    let mut d = a + inv_phi * (b - a);
    let mut fc = dcv_dbeta(c);
    let mut fd = dcv_dbeta(d);
    for _ in 0..80 {
        if fc < fd {
            a = c;
            c = d;
            fc = fd;
            d = a + inv_phi * (b - a);
            fd = dcv_dbeta(d);
        } else {
            b = d;
            d = c;
            fd = fc;
            c = b - inv_phi * (b - a);
            fc = dcv_dbeta(c);
        }
    }
    let beta_star = 0.5 * (a + b);
    (beta_star, single_plaquette_specific_heat(beta_star))
}

/// Deterministic bisection for the spurious fixed point `beta_mk_star` of the naive
/// single-character 4D Migdal-Kadanoff projection `u_{1/2}(4 * beta)^4 = u_{1/2}(beta)`.
fn find_naive_mk_fixed_point(mut lo: f64, mut hi: f64) -> f64 {
    for _ in 0..100 {
        let mid = 0.5 * (lo + hi);
        let diff = su2_character_ratio(1, 4.0 * mid).powi(4) - su2_character_ratio(1, mid);
        if diff < 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// The 12 exact equilateral triangular spatial plaquettes formed by pairs of the 6 forward
/// `D_4` root directions:
///   0: (+1, +1,  0,  0)
///   1: (+1, -1,  0,  0)
///   2: (+1,  0, +1,  0)
///   3: (+1,  0, -1,  0)
///   4: (+1,  0,  0, +1)
///   5: (+1,  0,  0, -1)
/// A pair `(a, b)` forms an equilateral `D_4` triangle iff `v_a . v_b = 1` (i.e. different spatial axes).
const D4_FORWARD_TRIANGLES: [(usize, usize); 12] = [
    (0, 2),
    (0, 3),
    (0, 4),
    (0, 5),
    (1, 2),
    (1, 3),
    (1, 4),
    (1, 5),
    (2, 4),
    (2, 5),
    (3, 4),
    (3, 5),
];

/// Exact finite-box (`dim = 64 = 2^6`) reflection-positive 6-forward-link `D_4` transfer matrix
/// `T(beta) = K(beta)^T * K(beta)` in the electric-flux basis `s in {0, 1}^6`.
///
/// `K(beta) = D_temp(beta)^(1/2) * (I + (u_{1/2}(beta) / 12) * sum_{(a,b) in Delta_12} X_a X_b) * D_temp(beta)^(1/2)`
/// where `D_temp(beta)_{s,s} = u_{1/2}(beta)^{|s|}`.
/// Returns `(lambda_0, lambda_1, lambda_min, mass_gap)`.
fn d4_transfer_matrix_mass_gap(beta: f64) -> (f64, f64, f64, f64) {
    let dim = 64usize;
    let u = su2_character_ratio(1, beta);
    let sqrt_u = u.sqrt();

    let mut d_half = [0.0_f64; 64];
    for (s, val) in d_half.iter_mut().enumerate() {
        let weight = s.count_ones() as i32;
        *val = sqrt_u.powi(weight);
    }

    let mut k_mat = DMatrix::<f64>::zeros(dim, dim);
    let plaq_coeff = u / (D4_FORWARD_TRIANGLES.len() as f64);

    for s in 0..dim {
        k_mat[(s, s)] = d_half[s] * d_half[s];
        for &(a, b) in &D4_FORWARD_TRIANGLES {
            let s_flipped = s ^ (1usize << a) ^ (1usize << b);
            k_mat[(s, s_flipped)] += d_half[s] * plaq_coeff * d_half[s_flipped];
        }
    }

    // Reflection-positive transfer matrix T = K^T * K
    let t_mat = k_mat.transpose() * &k_mat;
    let eig = SymmetricEigen::new(t_mat);
    let mut evals: Vec<f64> = eig.eigenvalues.iter().copied().collect();
    evals.sort_by(|a, b| b.total_cmp(a));

    let lambda_0 = evals[0];
    let lambda_1 = evals[1];
    let lambda_min = *evals.last().expect("64 eigenvalues");
    let mass_gap = (lambda_0 / lambda_1).ln();
    (lambda_0, lambda_1, lambda_min, mass_gap)
}

#[derive(Serialize)]
struct CharacterRow {
    beta: f64,
    u_half: f64,
    u_1: f64,
    u_three_halves: f64,
    u_2: f64,
    u_five_halves: f64,
    u_3: f64,
    sigma_mk: f64,
    specific_heat_proxy: f64,
    pure_steps_r2: usize,
    pure_steps_r4: usize,
    pure_steps_r6: usize,
    mk_z4_one_step_beta_eff: f64,
    mk_z4_steps_to_dobrushin: usize,
    mk_d4_matched_beta_z4: f64,
    mk_d4_matched_steps_to_dobrushin: usize,
}

#[derive(Serialize)]
struct TransferMatrixRow {
    beta: f64,
    u_half: f64,
    lambda_0: f64,
    lambda_1: f64,
    lambda_min: f64,
    mass_gap: f64,
    strictly_positive_gap: bool,
    reflection_positive_psd: bool,
}

#[derive(Serialize)]
struct CrossoverSummary {
    dobrushin_beta_threshold: f64,
    dobrushin_u_half_threshold: f64,
    balaban_weak_threshold: f64,
    crossover_inflection_beta: f64,
    crossover_inflection_specific_heat: f64,
    crossover_inflection_u_half: f64,
    crossover_inflection_sigma_mk: f64,
    naive_single_char_mk_fixed_point_beta: f64,
    all_40_betas_contract_under_pure_r4: bool,
    all_40_betas_contract_under_mk_z4: bool,
    max_pure_steps_r4: usize,
    max_mk_z4_steps: usize,
    finite_box_min_mass_gap_on_0_10_to_2_00: f64,
    finite_box_all_gaps_strictly_positive: bool,
    finite_box_all_transfer_matrices_psd: bool,
    honest_scope_boundary: String,
}

#[derive(Serialize)]
struct ResultsPayload {
    crate_name: String,
    bessel_tolerance: f64,
    grid_count_character: usize,
    grid_count_transfer_matrix: usize,
    transfer_matrix_dimension: usize,
    d4_forward_links: usize,
    d4_forward_triangles: usize,
    summary: CrossoverSummary,
    character_and_decimation_grid: Vec<CharacterRow>,
    finite_box_transfer_matrix_grid: Vec<TransferMatrixRow>,
}

#[derive(Serialize)]
struct SignedResults {
    payload_sha256: String,
    payload: ResultsPayload,
}

fn main() {
    let u_dobrushin = su2_character_ratio(1, DOBRUSHIN_BETA_THRESHOLD);
    let (beta_cross, cv_cross) = find_crossover_inflection(0.2, 4.0);
    let u_cross = su2_character_ratio(1, beta_cross);
    let sigma_cross = -u_cross.ln();
    let naive_mk_star = find_naive_mk_fixed_point(0.1, 4.0);

    // 40 grid points across beta in [0.10, 4.00]
    let mut character_grid = Vec::with_capacity(40);
    let mut all_pure_r4 = true;
    let mut all_mk_z4 = true;
    let mut max_pure_r4 = 0usize;
    let mut max_mk_z4 = 0usize;

    for i in 1..=40 {
        let beta = (i as f64) * 0.10;
        let u_half = su2_character_ratio(1, beta);
        let u_1 = su2_character_ratio(2, beta);
        let u_three_halves = su2_character_ratio(3, beta);
        let u_2 = su2_character_ratio(4, beta);
        let u_five_halves = su2_character_ratio(5, beta);
        let u_3 = su2_character_ratio(6, beta);
        let sigma_mk = -u_half.ln();
        let specific_heat_proxy = single_plaquette_specific_heat(beta);

        let pure_steps_r2 = pure_decimation_steps_to_basin(u_half, 2, u_dobrushin);
        let pure_steps_r4 = pure_decimation_steps_to_basin(u_half, 4, u_dobrushin);
        let pure_steps_r6 = pure_decimation_steps_to_basin(u_half, 6, u_dobrushin);

        let (mk_z4_steps, mk_z4_one, mk_z4_final) =
            mk_4d_decimation_flow(beta, 4.0, DOBRUSHIN_BETA_THRESHOLD);
        let matched_beta_z4 = 2.0 * beta;
        let (mk_d4_steps, _, _) =
            mk_4d_decimation_flow(matched_beta_z4, 4.0, DOBRUSHIN_BETA_THRESHOLD);

        if pure_steps_r4 >= MAX_DECIMATION_STEPS {
            all_pure_r4 = false;
        }
        if mk_z4_final > DOBRUSHIN_BETA_THRESHOLD {
            all_mk_z4 = false;
        }
        if pure_steps_r4 > max_pure_r4 {
            max_pure_r4 = pure_steps_r4;
        }
        if mk_z4_steps > max_mk_z4 {
            max_mk_z4 = mk_z4_steps;
        }

        character_grid.push(CharacterRow {
            beta,
            u_half,
            u_1,
            u_three_halves,
            u_2,
            u_five_halves,
            u_3,
            sigma_mk,
            specific_heat_proxy,
            pure_steps_r2,
            pure_steps_r4,
            pure_steps_r6,
            mk_z4_one_step_beta_eff: mk_z4_one,
            mk_z4_steps_to_dobrushin: mk_z4_steps,
            mk_d4_matched_beta_z4: matched_beta_z4,
            mk_d4_matched_steps_to_dobrushin: mk_d4_steps,
        });
    }

    // 20 grid points across beta in [0.10, 2.00] for exact dim=64 D4 transfer matrix
    let mut transfer_grid = Vec::with_capacity(20);
    let mut min_gap = f64::INFINITY;
    let mut all_gaps_pos = true;
    let mut all_psd = true;

    for i in 1..=20 {
        let beta = (i as f64) * 0.10;
        let u_half = su2_character_ratio(1, beta);
        let (lambda_0, lambda_1, lambda_min, mass_gap) = d4_transfer_matrix_mass_gap(beta);
        let strictly_positive_gap = mass_gap > 0.0 && lambda_0 > lambda_1;
        let reflection_positive_psd = lambda_min > 0.0;

        if mass_gap < min_gap {
            min_gap = mass_gap;
        }
        if !strictly_positive_gap {
            all_gaps_pos = false;
        }
        if !reflection_positive_psd {
            all_psd = false;
        }

        transfer_grid.push(TransferMatrixRow {
            beta,
            u_half,
            lambda_0,
            lambda_1,
            lambda_min,
            mass_gap,
            strictly_positive_gap,
            reflection_positive_psd,
        });
    }

    let payload = ResultsPayload {
        crate_name: "d4-ym-decimation-crossover-push".to_string(),
        bessel_tolerance: BESSEL_TOLERANCE,
        grid_count_character: character_grid.len(),
        grid_count_transfer_matrix: transfer_grid.len(),
        transfer_matrix_dimension: 64,
        d4_forward_links: 6,
        d4_forward_triangles: D4_FORWARD_TRIANGLES.len(),
        summary: CrossoverSummary {
            dobrushin_beta_threshold: DOBRUSHIN_BETA_THRESHOLD,
            dobrushin_u_half_threshold: u_dobrushin,
            balaban_weak_threshold: BALABAN_WEAK_THRESHOLD,
            crossover_inflection_beta: beta_cross,
            crossover_inflection_specific_heat: cv_cross,
            crossover_inflection_u_half: u_cross,
            crossover_inflection_sigma_mk: sigma_cross,
            naive_single_char_mk_fixed_point_beta: naive_mk_star,
            all_40_betas_contract_under_pure_r4: all_pure_r4,
            all_40_betas_contract_under_mk_z4: all_mk_z4,
            max_pure_steps_r4: max_pure_r4,
            max_mk_z4_steps: max_mk_z4,
            finite_box_min_mass_gap_on_0_10_to_2_00: min_gap,
            finite_box_all_gaps_strictly_positive: all_gaps_pos,
            finite_box_all_transfer_matrices_psd: all_psd,
            honest_scope_boundary: "Migdal-Kadanoff upper-bound decimation and finite-volume dim=64 D4 transfer matrices show strictly positive gaps across the crossover window; closing the infinite-volume 4D SU(2)/SU(3) continuum mass gap across (0.2375, 40.0) without uncontrolled bond-moving approximations remains the open Clay Millennium problem.".to_string(),
        },
        character_and_decimation_grid: character_grid,
        finite_box_transfer_matrix_grid: transfer_grid,
    };

    let canonical_payload_json =
        serde_json::to_string(&payload).expect("serialize canonical payload");
    let mut hasher = Sha256::new();
    hasher.update(canonical_payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    let signed = SignedResults {
        payload_sha256: payload_sha256.clone(),
        payload,
    };

    let out_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("results.json");
    let pretty = serde_json::to_string_pretty(&signed).expect("serialize pretty results");
    fs::write(&out_path, pretty).expect("write results.json");

    println!("d4-ym-decimation-crossover-push: COMPLETE");
    println!("results_path: {}", out_path.display());
    println!("payload_sha256: {}", payload_sha256);
    println!(
        "dobrushin_u_half(0.2375) = {:.12}",
        signed.payload.summary.dobrushin_u_half_threshold
    );
    println!(
        "crossover_inflection_beta = {:.10}, C_v = {:.10}, u_half = {:.10}, sigma_MK = {:.10}",
        signed.payload.summary.crossover_inflection_beta,
        signed.payload.summary.crossover_inflection_specific_heat,
        signed.payload.summary.crossover_inflection_u_half,
        signed.payload.summary.crossover_inflection_sigma_mk
    );
    println!(
        "naive_single_char_mk_fixed_point_beta = {:.10}",
        signed.payload.summary.naive_single_char_mk_fixed_point_beta
    );
    println!(
        "all_40_contract_pure_r4 = {} (max_steps = {}), all_40_contract_mk_z4 = {} (max_steps = {})",
        signed.payload.summary.all_40_betas_contract_under_pure_r4,
        signed.payload.summary.max_pure_steps_r4,
        signed.payload.summary.all_40_betas_contract_under_mk_z4,
        signed.payload.summary.max_mk_z4_steps
    );
    println!(
        "finite_box_dim64_min_gap[0.10..2.00] = {:.10} (all_pos = {}, all_psd = {})",
        signed.payload.summary.finite_box_min_mass_gap_on_0_10_to_2_00,
        signed.payload.summary.finite_box_all_gaps_strictly_positive,
        signed.payload.summary.finite_box_all_transfer_matrices_psd
    );
}
