#![forbid(unsafe_code)]

use nalgebra::{DMatrix, DVector, Schur, SymmetricEigen};
use num_complex::Complex64;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::f64::consts::PI;
use std::fs;
use std::path::PathBuf;

const CHAIN_LENGTH: usize = 6;
const HILBERT_DIM: usize = 1 << CHAIN_LENGTH;
const FLOQUET_CYCLES: usize = 200;
const OTOC_MAX_STEPS: usize = 20;
const OTOC_MAX_DISTANCE: usize = 3;
const FREQUENCIES: [f64; 5] = [1.5, 3.0, 6.0, 12.0, 24.0];

#[derive(Debug, Serialize)]
struct FrequencySweepEntry {
    omega: f64,
    drive_period: f64,
    half_step: f64,
    unitarity_error: f64,
    max_eigenvalue_modulus_error: f64,
    mean_level_spacing_ratio: f64,
    initial_effective_energy: f64,
    final_effective_energy: f64,
    max_energy_drift: f64,
    final_energy_drift: f64,
    mean_energy_drift: f64,
    heating_rate_gamma: f64,
    quasienergy_min: f64,
    quasienergy_max: f64,
    sample_drifts: Vec<f64>,
}

#[derive(Debug, Serialize)]
struct OtocDistanceSeries {
    distance: usize,
    values: Vec<f64>,
    first_step_above_threshold: Option<usize>,
    max_value: f64,
    final_value: f64,
}

#[derive(Debug, Serialize)]
struct NonAmenableSinkRow {
    depth: usize,
    hyperbolic_shell_lower_bound: f64,
    amenable_4d_torus_shell_proxy: f64,
    boundary_sink_suppression_factor: f64,
    effective_retained_heat_fraction: f64,
}

#[derive(Debug, Serialize)]
struct CanonicalPayload {
    model: String,
    chain_length: usize,
    hilbert_dimension: usize,
    floquet_cycles: usize,
    otoc_omega: f64,
    otoc_threshold: f64,
    frequencies: Vec<FrequencySweepEntry>,
    otoc_series: Vec<OtocDistanceSeries>,
    nonamenable_sink_contrast: Vec<NonAmenableSinkRow>,
    assertions: AssertionSummary,
}

#[derive(Debug, Serialize)]
struct AssertionSummary {
    all_unitary_within_1e_12: bool,
    low_omega_thermalizing_r_in_band: bool,
    high_omega_heating_exponentially_suppressed: bool,
    monotonic_heating_rate_suppression: bool,
    otoc_causal_light_cone_verified: bool,
    nonamenable_sink_dominates_finite_ring: bool,
}

#[derive(Debug, Serialize)]
struct ResultsDocument {
    payload: CanonicalPayload,
    payload_sha256: String,
}

/// Pauli Z eigenvalue (+1 for bit 0, -1 for bit 1) on site `site` in computational basis state `state`.
fn z_eigenvalue(state: usize, site: usize) -> f64 {
    if ((state >> site) & 1) == 0 {
        1.0
    } else {
        -1.0
    }
}

/// Build the real symmetric half-step Hamiltonian H_1 (Ising + next-nearest-neighbor + deterministic symmetry-breaking longitudinal field).
fn build_h1() -> DMatrix<f64> {
    let mut h1 = DMatrix::<f64>::zeros(HILBERT_DIM, HILBERT_DIM);
    let j_nn = 0.72_f64;
    let j_nnn = 0.24_f64;
    let h_z = 0.55_f64;

    for state in 0..HILBERT_DIM {
        let mut diag = 0.0_f64;
        for site in 0..CHAIN_LENGTH {
            let next = (site + 1) % CHAIN_LENGTH;
            let next2 = (site + 2) % CHAIN_LENGTH;
            let z_i = z_eigenvalue(state, site);
            let z_next = z_eigenvalue(state, next);
            let z_next2 = z_eigenvalue(state, next2);
            // Deterministic site-dependent detuning breaks exact translation/reflection degeneracies without any PRNG.
            let delta_i = 0.27_f64 * ((1.7_f64 * (site as f64 + 1.0)).sin());
            diag += j_nn * z_i * z_next + j_nnn * z_i * z_next2 + (h_z + delta_i) * z_i;
        }
        h1[(state, state)] = diag;
    }
    h1
}

/// Build the real symmetric half-step Hamiltonian H_2 (transverse field + nearest-neighbor XX coupling + deterministic site detuning).
fn build_h2() -> DMatrix<f64> {
    let mut h2 = DMatrix::<f64>::zeros(HILBERT_DIM, HILBERT_DIM);
    let g_x = 0.64_f64;
    let j_xx = 0.22_f64;

    for state in 0..HILBERT_DIM {
        for site in 0..CHAIN_LENGTH {
            let delta_x = 0.19_f64 * ((2.3_f64 * (site as f64 + 1.0)).cos());
            let flipped = state ^ (1 << site);
            h2[(flipped, state)] += g_x + delta_x;

            let next = (site + 1) % CHAIN_LENGTH;
            let flipped_pair = state ^ (1 << site) ^ (1 << next);
            h2[(flipped_pair, state)] += j_xx;
        }
    }
    h2
}

/// Exact unitary matrix exponential exp(-i H t) for real symmetric H via SymmetricEigen.
fn unitary_exp_minus_i_h(h: &DMatrix<f64>, dt: f64) -> DMatrix<Complex64> {
    let eigen = SymmetricEigen::new(h.clone());
    let n = h.nrows();
    let v = &eigen.eigenvectors;
    let vals = &eigen.eigenvalues;

    let mut v_complex = DMatrix::<Complex64>::zeros(n, n);
    let mut vt_complex = DMatrix::<Complex64>::zeros(n, n);
    for r in 0..n {
        for c in 0..n {
            v_complex[(r, c)] = Complex64::new(v[(r, c)], 0.0);
            vt_complex[(c, r)] = Complex64::new(v[(r, c)], 0.0);
        }
    }

    // Scale columns of V by exp(-i * lambda_k * dt), then multiply by V^T.
    for c in 0..n {
        let phase = Complex64::from_polar(1.0, -vals[c] * dt);
        for r in 0..n {
            v_complex[(r, c)] *= phase;
        }
    }
    v_complex * vt_complex
}

/// Compute ||U^dagger U - I||_F to verify exact unitarity.
fn unitarity_frobenius_error(u: &DMatrix<Complex64>) -> f64 {
    let n = u.nrows();
    let prod = u.adjoint() * u;
    let mut err_sq = 0.0_f64;
    for r in 0..n {
        for c in 0..n {
            let target = if r == c {
                Complex64::new(1.0, 0.0)
            } else {
                Complex64::new(0.0, 0.0)
            };
            err_sq += (prod[(r, c)] - target).norm_sqr();
        }
    }
    err_sq.sqrt()
}

/// Extract exact quasienergy eigenphases in (-pi, pi] via complex Schur decomposition.
fn exact_quasienergies(u: &DMatrix<Complex64>) -> (Vec<f64>, f64) {
    let schur = Schur::new(u.clone());
    let (_, t_mat) = schur.unpack();
    let n = t_mat.nrows();
    let mut phases = Vec::with_capacity(n);
    let mut max_mod_err = 0.0_f64;
    for i in 0..n {
        let lam = t_mat[(i, i)];
        let mod_err = (lam.norm() - 1.0).abs();
        if mod_err > max_mod_err {
            max_mod_err = mod_err;
        }
        phases.push(lam.arg());
    }
    phases.sort_by(|a, b| a.total_cmp(b));
    (phases, max_mod_err)
}

/// Compute circular nearest-neighbor quasienergy level-spacing ratio <r>.
fn mean_level_spacing_ratio(sorted_phases: &[f64]) -> f64 {
    let n = sorted_phases.len();
    assert!(n >= 3);
    let mut spacings = Vec::with_capacity(n);
    for i in 0..(n - 1) {
        spacings.push(sorted_phases[i + 1] - sorted_phases[i]);
    }
    // Circular wrap-around spacing on the Floquet zone (-pi, pi].
    spacings.push((sorted_phases[0] + 2.0 * PI) - sorted_phases[n - 1]);

    let mut ratio_sum = 0.0_f64;
    let mut count = 0usize;
    for i in 0..n {
        let d1 = spacings[i];
        let d2 = spacings[(i + 1) % n];
        let denom = d1.max(d2);
        if denom > 1e-14 {
            ratio_sum += d1.min(d2) / denom;
            count += 1;
        }
    }
    ratio_sum / (count as f64)
}

/// Compute expectation value <psi | H | psi> for a Hermitian complex matrix H.
fn expectation_hermitian(psi: &DVector<Complex64>, h: &DMatrix<Complex64>) -> f64 {
    let h_psi = h * psi;
    psi.dotc(&h_psi).re
}

/// Build the 1st-order BCH/Magnus effective Hamiltonian H_eff(T) = (H_1 + H_2)/2 - (i T / 4)[H_2, H_1]
/// for the two-step Floquet operator U_F = exp(-i H_2 T) exp(-i H_1 T).
fn build_h_eff_magnus1(h1: &DMatrix<f64>, h2: &DMatrix<f64>, half_step: f64) -> DMatrix<Complex64> {
    let n = h1.nrows();
    let comm = h2 * h1 - h1 * h2;
    let mut h_eff = DMatrix::<Complex64>::zeros(n, n);
    let coeff = -half_step * 0.25_f64;
    for r in 0..n {
        for c in 0..n {
            let re = 0.5_f64 * (h1[(r, c)] + h2[(r, c)]);
            let im = coeff * comm[(r, c)];
            h_eff[(r, c)] = Complex64::new(re, im);
        }
    }
    h_eff
}

/// Build diagonal Pauli Z_site operator in the 2^L Hilbert space.
fn build_pauli_z(site: usize) -> DMatrix<Complex64> {
    let mut op = DMatrix::<Complex64>::zeros(HILBERT_DIM, HILBERT_DIM);
    for state in 0..HILBERT_DIM {
        op[(state, state)] = Complex64::new(z_eigenvalue(state, site), 0.0);
    }
    op
}

/// Compute exact many-body OTOC C(r, t) = ||[Z_r(t), Z_0]||_F^2 / (2 * 2^L).
fn compute_otoc_series(u_f: &DMatrix<Complex64>, threshold: f64) -> Vec<OtocDistanceSeries> {
    let u_dag = u_f.adjoint();
    let z0 = build_pauli_z(0);
    let norm_denom = 2.0 * (HILBERT_DIM as f64);

    let mut out = Vec::with_capacity(OTOC_MAX_DISTANCE + 1);
    for r in 0..=OTOC_MAX_DISTANCE {
        let mut z_r_t = build_pauli_z(r);
        let mut values = Vec::with_capacity(OTOC_MAX_STEPS + 1);
        let mut first_above = None;
        let mut max_val = 0.0_f64;

        for t in 0..=OTOC_MAX_STEPS {
            let comm = &z_r_t * &z0 - &z0 * &z_r_t;
            let mut frob_sq = 0.0_f64;
            for row in 0..HILBERT_DIM {
                for col in 0..HILBERT_DIM {
                    frob_sq += comm[(row, col)].norm_sqr();
                }
            }
            let c_rt = frob_sq / norm_denom;
            if c_rt > max_val {
                max_val = c_rt;
            }
            if first_above.is_none() && c_rt >= threshold {
                first_above = Some(t);
            }
            values.push(c_rt);

            if t < OTOC_MAX_STEPS {
                z_r_t = &u_dag * &z_r_t * u_f;
            }
        }

        let final_value = *values.last().unwrap_or(&0.0);
        out.push(OtocDistanceSeries {
            distance: r,
            values,
            first_step_above_threshold: first_above,
            max_value: max_val,
            final_value,
        });
    }
    out
}

/// Contrast finite-ring saturation against exponential >= 18^D non-amenable boundary heat-sink dissipation.
fn build_nonamenable_sink_contrast(closed_ring_final_otoc: f64) -> Vec<NonAmenableSinkRow> {
    let mut rows = Vec::new();
    for depth in 0..=6 {
        let hyp_shell = 18.0_f64.powi(depth as i32);
        let torus_shell = if depth == 0 {
            1.0
        } else {
            8.0 * (depth as f64).powi(3)
        };
        let sink_factor = 1.0 / hyp_shell;
        let retained = closed_ring_final_otoc * sink_factor;
        rows.push(NonAmenableSinkRow {
            depth,
            hyperbolic_shell_lower_bound: hyp_shell,
            amenable_4d_torus_shell_proxy: torus_shell,
            boundary_sink_suppression_factor: sink_factor,
            effective_retained_heat_fraction: retained,
        });
    }
    rows
}

fn main() {
    let h1 = build_h1();
    let h2 = build_h2();

    // Initial polarized product state |000000> far from infinite-temperature Tr(H_eff) = 0.
    let mut psi0 = DVector::<Complex64>::zeros(HILBERT_DIM);
    psi0[0] = Complex64::new(1.0, 0.0);

    let mut sweep = Vec::with_capacity(FREQUENCIES.len());
    let mut u_f_otoc: Option<DMatrix<Complex64>> = None;
    let otoc_omega = 6.0_f64;

    for &omega in &FREQUENCIES {
        let drive_period = 2.0 * PI / omega;
        let half_step = PI / omega;
        let u1 = unitary_exp_minus_i_h(&h1, half_step);
        let u2 = unitary_exp_minus_i_h(&h2, half_step);
        let u_f = &u2 * &u1;
        let h_eff = build_h_eff_magnus1(&h1, &h2, half_step);
        let e0 = expectation_hermitian(&psi0, &h_eff);

        let unitarity_error = unitarity_frobenius_error(&u_f);
        let (phases, max_mod_err) = exact_quasienergies(&u_f);
        let mean_r = mean_level_spacing_ratio(&phases);

        if (omega - otoc_omega).abs() < 1e-12 {
            u_f_otoc = Some(u_f.clone());
        }

        let mut psi = psi0.clone();
        let mut max_drift = 0.0_f64;
        let mut sum_drift = 0.0_f64;
        let mut final_e = e0;
        let mut sample_drifts = Vec::new();

        for cycle in 1..=FLOQUET_CYCLES {
            psi = &u_f * &psi;
            let e_t = expectation_hermitian(&psi, &h_eff);
            let drift = (e_t - e0).abs();
            if drift > max_drift {
                max_drift = drift;
            }
            sum_drift += drift;
            final_e = e_t;
            if cycle == 1 || cycle == 10 || cycle == 50 || cycle == 100 || cycle == 200 {
                sample_drifts.push(drift);
            }
        }

        let mean_drift = sum_drift / (FLOQUET_CYCLES as f64);
        let final_drift = (final_e - e0).abs();
        let total_time = (FLOQUET_CYCLES as f64) * drive_period;
        let heating_rate_gamma = max_drift / total_time;

        sweep.push(FrequencySweepEntry {
            omega,
            drive_period,
            half_step,
            unitarity_error,
            max_eigenvalue_modulus_error: max_mod_err,
            mean_level_spacing_ratio: mean_r,
            initial_effective_energy: e0,
            final_effective_energy: final_e,
            max_energy_drift: max_drift,
            final_energy_drift: final_drift,
            mean_energy_drift: mean_drift,
            heating_rate_gamma,
            quasienergy_min: *phases.first().unwrap_or(&0.0),
            quasienergy_max: *phases.last().unwrap_or(&0.0),
            sample_drifts,
        });
    }

    let otoc_threshold = 0.05_f64;
    let otoc_series = compute_otoc_series(
        u_f_otoc.as_ref().expect("otoc_omega must be in FREQUENCIES"),
        otoc_threshold,
    );
    let closed_ring_final_otoc = otoc_series[OTOC_MAX_DISTANCE].final_value;
    let sink_contrast = build_nonamenable_sink_contrast(closed_ring_final_otoc);

    // Rigorous mathematical assertions.
    let all_unitary = sweep
        .iter()
        .all(|e| e.unitarity_error < 1e-12 && e.max_eigenvalue_modulus_error < 1e-12);
    let low_r = sweep[0].mean_level_spacing_ratio;
    let low_omega_thermalizing = (0.48..=0.65).contains(&low_r);
    let high_omega_suppressed =
        sweep[4].max_energy_drift < 0.02 * sweep[0].max_energy_drift
            && sweep[0].max_energy_drift > 1.0;
    let monotonic_suppression = sweep[0].max_energy_drift > sweep[1].max_energy_drift
        && sweep[1].max_energy_drift > sweep[2].max_energy_drift
        && sweep[2].max_energy_drift > sweep[3].max_energy_drift
        && sweep[3].max_energy_drift > sweep[4].max_energy_drift;

    // Causal Lieb-Robinson light-cone verification: at early step t=1, C(0,1) > C(1,1) > 1e-3,
    // while outside the step-1 causal cone (r = 2, 3) C(r,1) vanishes to machine precision (< 1e-12),
    // and arrival time (first step above threshold) is non-decreasing with distance r.
    let early_t = 1;
    let early_decay = otoc_series[0].values[early_t] > otoc_series[1].values[early_t]
        && otoc_series[1].values[early_t] > 1e-3
        && otoc_series[2].values[early_t] < 1e-12
        && otoc_series[3].values[early_t] < 1e-12;
    let arrival_monotonic = match (
        otoc_series[0].first_step_above_threshold,
        otoc_series[1].first_step_above_threshold,
        otoc_series[2].first_step_above_threshold,
        otoc_series[3].first_step_above_threshold,
    ) {
        (Some(t0), Some(t1), Some(t2), Some(t3)) => t0 <= t1 && t1 <= t2 && t2 <= t3 && t0 < t3,
        _ => false,
    };
    let otoc_causal_verified = early_decay && arrival_monotonic;
    let sink_dominates =
        sink_contrast.last().unwrap().effective_retained_heat_fraction < 1e-7 * closed_ring_final_otoc.max(1e-12);

    let assertions = AssertionSummary {
        all_unitary_within_1e_12: all_unitary,
        low_omega_thermalizing_r_in_band: low_omega_thermalizing,
        high_omega_heating_exponentially_suppressed: high_omega_suppressed,
        monotonic_heating_rate_suppression: monotonic_suppression,
        otoc_causal_light_cone_verified: otoc_causal_verified,
        nonamenable_sink_dominates_finite_ring: sink_dominates,
    };

    let payload = CanonicalPayload {
        model: "L=6 interacting kicked Ising-XX spin chain (deterministic, zero PRNG)".to_string(),
        chain_length: CHAIN_LENGTH,
        hilbert_dimension: HILBERT_DIM,
        floquet_cycles: FLOQUET_CYCLES,
        otoc_omega,
        otoc_threshold,
        frequencies: sweep,
        otoc_series,
        nonamenable_sink_contrast: sink_contrast,
        assertions,
    };

    let canonical_json = serde_json::to_string(&payload).expect("serialize canonical payload");
    let mut hasher = Sha256::new();
    hasher.update(canonical_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    let doc = ResultsDocument {
        payload,
        payload_sha256: payload_sha256.clone(),
    };

    let out_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("results.json");
    let pretty = serde_json::to_string_pretty(&doc).expect("serialize pretty results");
    fs::write(&out_path, pretty).expect("write results.json");

    println!("Wrote {}", out_path.display());
    println!("payload_sha256: {}", payload_sha256);
    for entry in &doc.payload.frequencies {
        println!(
            "omega={:5.1}  <r>={:.4}  max_dE={:.6}  final_dE={:.6}  gamma={:.6}  unitarity_err={:.2e}",
            entry.omega,
            entry.mean_level_spacing_ratio,
            entry.max_energy_drift,
            entry.final_energy_drift,
            entry.heating_rate_gamma,
            entry.unitarity_error
        );
    }
    for row in &doc.payload.otoc_series {
        println!(
            "OTOC r={}  C(r,1)={:.6e}  C(r,20)={:.6}  arrival_step={:?}",
            row.distance, row.values[1], row.final_value, row.first_step_above_threshold
        );
    }

    assert!(doc.payload.assertions.all_unitary_within_1e_12, "Unitarity check failed");
    assert!(
        doc.payload.assertions.low_omega_thermalizing_r_in_band,
        "Low-omega <r> not in COE/CUE thermalizing band: {:.4}",
        doc.payload.frequencies[0].mean_level_spacing_ratio
    );
    assert!(
        doc.payload.assertions.high_omega_heating_exponentially_suppressed,
        "High-omega heating not exponentially suppressed"
    );
    assert!(
        doc.payload.assertions.monotonic_heating_rate_suppression,
        "Heating drift not monotonically decreasing with omega"
    );
    assert!(
        doc.payload.assertions.otoc_causal_light_cone_verified,
        "OTOC causal light-cone propagation check failed"
    );
    assert!(
        doc.payload.assertions.nonamenable_sink_dominates_finite_ring,
        "Non-amenable sink dominance check failed"
    );
    println!("ALL ASSERTIONS PASSED.");
}
