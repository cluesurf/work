#![forbid(unsafe_code)]

use nalgebra::{DMatrix, DVector, SymmetricEigen};
use num_complex::Complex64;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;

const NUM_MATTER_SITES: usize = 4;
const NUM_LINK_EDGES: usize = 3;
const TOTAL_QUBITS: usize = NUM_MATTER_SITES + NUM_LINK_EDGES;
const HILBERT_DIM: usize = 1 << TOTAL_QUBITS; // 2^7 = 128

const THETA_SHORT: f64 = 0.65;
const THETA_LONG: f64 = 0.25;

#[derive(Debug, Serialize)]
struct CouplingAudit {
    coupling_g: f64,
    unitarity_error_frobenius: f64,
    commutator_t1_frobenius: f64,
    commutator_t2_frobenius: f64,
    commutator_t3_frobenius: f64,
    microcausality_outside_cone_pass: bool,
    causal_signal_on_cone_pass: bool,
    link0_expectation_vacuum_t1: f64,
    link0_expectation_occupied_t1: f64,
    backreaction_delta_link0_t1: f64,
    backreaction_strictly_positive: bool,
}

#[derive(Debug, Serialize)]
struct Phi4CouplingAudit {
    coupling_g: f64,
    exact_ground_energy: f64,
    exact_first_excited_energy: f64,
    spectral_gap: f64,
    unitary_group_error_frobenius: f64,
    perturbative_partial_sum_order_12: f64,
    perturbative_abs_error_order_12: f64,
    bounded_below_and_unitary_pass: bool,
}

#[derive(Debug, Serialize)]
struct AuditPayload {
    model: String,
    matter_sites: usize,
    link_edges: usize,
    hilbert_dim: usize,
    theta_short: f64,
    theta_long: f64,
    dynamical_complex_audits: Vec<CouplingAudit>,
    phi4_fock_dim: usize,
    phi4_perturbative_coefficients: Vec<f64>,
    phi4_audits: Vec<Phi4CouplingAudit>,
    all_checks_passed: bool,
}

#[derive(Debug, Serialize)]
struct AuditReport {
    payload: AuditPayload,
    payload_sha256: String,
}

fn c(re: f64, im: f64) -> Complex64 {
    Complex64::new(re, im)
}

fn bit_at(state: usize, qubit: usize) -> usize {
    (state >> qubit) & 1
}

fn flip_bit(state: usize, qubit: usize) -> usize {
    state ^ (1 << qubit)
}

/// Geometry-conditioned XY hopping gate on (matter site k, link qubit 4+k, matter site k+1).
/// When link qubit = 0 (short edge), hopping angle is THETA_SHORT;
/// when link qubit = 1 (stretched edge), hopping angle is THETA_LONG.
fn build_edge_hopping_gate(edge_index: usize) -> DMatrix<Complex64> {
    let m_left = edge_index;
    let m_right = edge_index + 1;
    let link_qubit = NUM_MATTER_SITES + edge_index;

    let mut gate = DMatrix::<Complex64>::zeros(HILBERT_DIM, HILBERT_DIM);
    for col in 0..HILBERT_DIM {
        let bl = bit_at(col, m_left);
        let br = bit_at(col, m_right);
        let link = bit_at(col, link_qubit);
        let theta = if link == 0 { THETA_SHORT } else { THETA_LONG };

        if bl != br {
            let flipped = flip_bit(flip_bit(col, m_left), m_right);
            gate[(col, col)] = c(theta.cos(), 0.0);
            gate[(flipped, col)] = c(0.0, -theta.sin());
        } else {
            gate[(col, col)] = c(1.0, 0.0);
        }
    }
    gate
}

/// Local matter-to-geometry backreaction gate U_backreact(g) = V_0(g) ⊗ V_1(g) ⊗ V_2(g).
/// On each disjoint pair (m_k, link_k), when m_k = 1, rotates link_k by exp(-i g sigma_x).
fn build_backreaction_gate(coupling_g: f64) -> DMatrix<Complex64> {
    let mut total = DMatrix::<Complex64>::identity(HILBERT_DIM, HILBERT_DIM);
    let cos_g = coupling_g.cos();
    let sin_g = coupling_g.sin();

    for edge_index in 0..NUM_LINK_EDGES {
        let matter_qubit = edge_index;
        let link_qubit = NUM_MATTER_SITES + edge_index;
        let mut local = DMatrix::<Complex64>::zeros(HILBERT_DIM, HILBERT_DIM);

        for col in 0..HILBERT_DIM {
            if bit_at(col, matter_qubit) == 1 {
                let flipped = flip_bit(col, link_qubit);
                local[(col, col)] = c(cos_g, 0.0);
                local[(flipped, col)] = c(0.0, -sin_g);
            } else {
                local[(col, col)] = c(1.0, 0.0);
            }
        }
        total = local * total;
    }
    total
}

/// Build U_dyn(g) = U_backreact(g) * U_01 * U_12 * U_23.
/// Right-to-left edge ordering guarantees exact light-cone speed 1 edge/step from site 0 to site 3.
fn build_dynamical_evolution(coupling_g: f64) -> DMatrix<Complex64> {
    let u01 = build_edge_hopping_gate(0);
    let u12 = build_edge_hopping_gate(1);
    let u23 = build_edge_hopping_gate(2);
    let u_hop = u01 * u12 * u23;
    let u_backreact = build_backreaction_gate(coupling_g);
    u_backreact * u_hop
}

/// Single-qubit Pauli-Z observable on `qubit`.
fn build_pauli_z(qubit: usize) -> DMatrix<Complex64> {
    let mut op = DMatrix::<Complex64>::zeros(HILBERT_DIM, HILBERT_DIM);
    for idx in 0..HILBERT_DIM {
        let val = if bit_at(idx, qubit) == 0 { 1.0 } else { -1.0 };
        op[(idx, idx)] = c(val, 0.0);
    }
    op
}

fn frobenius_norm(mat: &DMatrix<Complex64>) -> f64 {
    mat.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

fn expectation_link_occupation(state: &DVector<Complex64>, edge_index: usize) -> f64 {
    let link_qubit = NUM_MATTER_SITES + edge_index;
    let mut acc = 0.0;
    for idx in 0..HILBERT_DIM {
        if bit_at(idx, link_qubit) == 1 {
            acc += state[idx].norm_sqr();
        }
    }
    acc
}

fn run_dynamical_complex_audit(coupling_g: f64) -> CouplingAudit {
    let u_dyn = build_dynamical_evolution(coupling_g);
    let u_dag = u_dyn.adjoint();
    let ident = DMatrix::<Complex64>::identity(HILBERT_DIM, HILBERT_DIM);
    let unitarity_error_frobenius = frobenius_norm(&(&u_dag * &u_dyn - &ident));

    let a0 = build_pauli_z(0);
    let b3 = build_pauli_z(3);

    // Heisenberg evolution: A_0(t) = U_dyn^t A_0 (U_dyn^t)^dagger
    let a0_t1 = &u_dyn * &a0 * &u_dag;
    let a0_t2 = &u_dyn * &a0_t1 * &u_dag;
    let a0_t3 = &u_dyn * &a0_t2 * &u_dag;

    let comm_t1 = &a0_t1 * &b3 - &b3 * &a0_t1;
    let comm_t2 = &a0_t2 * &b3 - &b3 * &a0_t2;
    let comm_t3 = &a0_t3 * &b3 - &b3 * &a0_t3;

    let commutator_t1_frobenius = frobenius_norm(&comm_t1);
    let commutator_t2_frobenius = frobenius_norm(&comm_t2);
    let commutator_t3_frobenius = frobenius_norm(&comm_t3);

    // Vacuum state |0000>_m |000>_l vs matter-occupied state |1000>_m |000>_l
    let mut psi_vac = DVector::<Complex64>::zeros(HILBERT_DIM);
    psi_vac[0] = c(1.0, 0.0);
    let mut psi_occ = DVector::<Complex64>::zeros(HILBERT_DIM);
    psi_occ[1 << 0] = c(1.0, 0.0);

    let psi_vac_t1 = &u_dyn * &psi_vac;
    let psi_occ_t1 = &u_dyn * &psi_occ;

    let link0_expectation_vacuum_t1 = expectation_link_occupation(&psi_vac_t1, 0);
    let link0_expectation_occupied_t1 = expectation_link_occupation(&psi_occ_t1, 0);
    let backreaction_delta_link0_t1 =
        link0_expectation_occupied_t1 - link0_expectation_vacuum_t1;

    let microcausality_outside_cone_pass =
        commutator_t1_frobenius < 1e-13 && commutator_t2_frobenius < 1e-13;
    let causal_signal_on_cone_pass = commutator_t3_frobenius > 1e-6;
    let backreaction_strictly_positive = backreaction_delta_link0_t1 > 1e-6;

    CouplingAudit {
        coupling_g,
        unitarity_error_frobenius,
        commutator_t1_frobenius,
        commutator_t2_frobenius,
        commutator_t3_frobenius,
        microcausality_outside_cone_pass,
        causal_signal_on_cone_pass,
        link0_expectation_vacuum_t1,
        link0_expectation_occupied_t1,
        backreaction_delta_link0_t1,
        backreaction_strictly_positive,
    }
}

/// Build position operator phi = (a + a^dagger) / sqrt(2) on an N-dimensional Fock basis.
fn build_fock_phi(dim: usize) -> DMatrix<f64> {
    let mut phi = DMatrix::<f64>::zeros(dim, dim);
    let inv_sqrt2 = 1.0_f64 / 2.0_f64.sqrt();
    for n in 0..(dim - 1) {
        let val = ((n + 1) as f64).sqrt() * inv_sqrt2;
        phi[(n, n + 1)] = val;
        phi[(n + 1, n)] = val;
    }
    phi
}

/// Exact Rayleigh-Schrodinger perturbation coefficients c_0..=c_max_order for H_0 + g phi^4.
/// Uses Fock dimension 60 >= 4 * max_order + 1 so there is zero truncation error up to order 12.
fn compute_phi4_rs_coefficients(max_order: usize) -> Vec<f64> {
    let dim = 4 * max_order + 12;
    let phi = build_fock_phi(dim);
    let phi2 = &phi * &phi;
    let v_mat = &phi2 * &phi2;

    let mut e_coeffs = vec![0.0_f64; max_order + 1];
    e_coeffs[0] = 0.5;

    let mut psi: Vec<DVector<f64>> = vec![DVector::<f64>::zeros(dim); max_order + 1];
    psi[0][0] = 1.0;

    for k in 1..=max_order {
        let v_prev = &v_mat * &psi[k - 1];
        e_coeffs[k] = v_prev[0];

        let mut next_vec = DVector::<f64>::zeros(dim);
        for n in 1..dim {
            let mut rhs = v_prev[n];
            for j in 1..k {
                rhs -= e_coeffs[j] * psi[k - j][n];
            }
            // E_0^(0) - E_n^(0) = -n
            next_vec[n] = rhs / (-(n as f64));
        }
        psi[k] = next_vec;
    }

    e_coeffs
}

fn run_phi4_audit(fock_dim: usize, coupling_g: f64, rs_coeffs: &[f64]) -> Phi4CouplingAudit {
    let phi = build_fock_phi(fock_dim);
    let phi2 = &phi * &phi;
    let phi4 = &phi2 * &phi2;

    let mut h_mat = DMatrix::<f64>::zeros(fock_dim, fock_dim);
    for n in 0..fock_dim {
        h_mat[(n, n)] = (n as f64) + 0.5;
    }
    h_mat += phi4 * coupling_g;

    let eig = SymmetricEigen::new(h_mat);
    let mut evals: Vec<f64> = eig.eigenvalues.iter().copied().collect();
    evals.sort_by(|a, b| a.total_cmp(b));

    let exact_ground_energy = evals[0];
    let exact_first_excited_energy = evals[1];
    let spectral_gap = exact_first_excited_energy - exact_ground_energy;

    // Construct exact unitary evolution U(t) = V diag(e^{-i t E_n}) V^T at t = 1.0
    let t = 1.0_f64;
    let mut v_complex = DMatrix::<Complex64>::zeros(fock_dim, fock_dim);
    let mut phase_diag = DMatrix::<Complex64>::zeros(fock_dim, fock_dim);
    for i in 0..fock_dim {
        let ev = eig.eigenvalues[i];
        phase_diag[(i, i)] = c((-t * ev).cos(), (-t * ev).sin());
        for j in 0..fock_dim {
            v_complex[(i, j)] = c(eig.eigenvectors[(i, j)], 0.0);
        }
    }
    let u_t = &v_complex * &phase_diag * v_complex.adjoint();
    let ident = DMatrix::<Complex64>::identity(fock_dim, fock_dim);
    let unitary_group_error_frobenius = frobenius_norm(&(&u_t * u_t.adjoint() - &ident));

    let mut perturbative_partial_sum_order_12 = 0.0_f64;
    let mut g_pow = 1.0_f64;
    for coeff in rs_coeffs {
        perturbative_partial_sum_order_12 += coeff * g_pow;
        g_pow *= coupling_g;
    }
    let perturbative_abs_error_order_12 =
        (perturbative_partial_sum_order_12 - exact_ground_energy).abs();

    let bounded_below_and_unitary_pass =
        exact_ground_energy > 0.0 && unitary_group_error_frobenius < 1e-13;

    Phi4CouplingAudit {
        coupling_g,
        exact_ground_energy,
        exact_first_excited_energy,
        spectral_gap,
        unitary_group_error_frobenius,
        perturbative_partial_sum_order_12,
        perturbative_abs_error_order_12,
        bounded_below_and_unitary_pass,
    }
}

fn main() {
    let couplings = [0.1_f64, 1.0, 5.0, 20.0];
    let dynamical_complex_audits: Vec<CouplingAudit> = couplings
        .iter()
        .map(|&g| run_dynamical_complex_audit(g))
        .collect();

    let phi4_fock_dim = 24usize;
    let phi4_perturbative_coefficients = compute_phi4_rs_coefficients(12);
    let phi4_couplings = [0.5_f64, 1.0, 5.0];
    let phi4_audits: Vec<Phi4CouplingAudit> = phi4_couplings
        .iter()
        .map(|&g| run_phi4_audit(phi4_fock_dim, g, &phi4_perturbative_coefficients))
        .collect();

    let all_dyn_pass = dynamical_complex_audits.iter().all(|a| {
        a.unitarity_error_frobenius < 1e-13
            && a.microcausality_outside_cone_pass
            && a.causal_signal_on_cone_pass
            && a.backreaction_strictly_positive
    });
    let all_phi4_pass = phi4_audits.iter().all(|a| a.bounded_below_and_unitary_pass);

    let payload = AuditPayload {
        model: "Non-Perturbative Coupled Matter+Geometry Dynamical Complex & Phi4 Spectrum Audit"
            .to_string(),
        matter_sites: NUM_MATTER_SITES,
        link_edges: NUM_LINK_EDGES,
        hilbert_dim: HILBERT_DIM,
        theta_short: THETA_SHORT,
        theta_long: THETA_LONG,
        dynamical_complex_audits,
        phi4_fock_dim,
        phi4_perturbative_coefficients,
        phi4_audits,
        all_checks_passed: all_dyn_pass && all_phi4_pass,
    };

    let canonical_payload_json =
        serde_json::to_string(&payload).expect("serialize canonical payload");
    let mut hasher = Sha256::new();
    hasher.update(canonical_payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    let report = AuditReport {
        payload,
        payload_sha256,
    };

    let pretty = serde_json::to_string_pretty(&report).expect("serialize report");
    let out_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("results.json");
    fs::write(&out_path, format!("{pretty}\n")).expect("write results.json");

    println!("{pretty}");
    assert!(
        report.payload.all_checks_passed,
        "Non-perturbative dynamical Lorentzian QFT audit failed!"
    );
}
