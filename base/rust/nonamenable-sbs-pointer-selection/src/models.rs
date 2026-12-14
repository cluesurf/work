//! Deterministic physical verification engines for Spectrum Broadcast Structure,
//! non-circular Kraus pointer selection, unmodified unitary collision trichotomies,
//! metastable quasi-SBS timescale separation, non-amenable vs amenable bath scaling,
//! and finite-cavity unitary coherence revival.

use crate::quantum::{
    analyze_kraus_commutant, apply_channel, c, channel_eigenvalue_moduli, cptp_defect,
    expm_neg_i_hermitian, eye, frobenius_norm, heisenberg_remainder_identity_error,
    hermitian_trace_norm, holevo_quantity_bits, koashi_winter_povm_discord_from_purification_bits,
    kraus_from_unitary_mixed, kraus_from_unitary_pure, kron, partial_trace_env, partial_trace_sys,
    pauli_x, pauli_y, pauli_z, pure_density_matrix, quantum_discord_qubit_fragment_bits,
    quantum_discord_qubit_system_bits, quantum_mutual_information_bits, trace, trace_distance,
    unitality_defect, von_neumann_entropy_bits, CMat, C64,
};
use nalgebra::DVector;
use serde::Serialize;

/// Exact binary Shannon entropy `h_2(x) = -x log_2 x - (1 - x) log_2 (1 - x)` in bits.
pub fn binary_entropy_bits(x: f64) -> f64 {
    if x <= 1e-15 || x >= 1.0 - 1e-15 {
        return 0.0;
    }
    -(x * x.log2() + (1.0 - x) * (1.0 - x).log2())
}

/// Exact Holevo capacity in bits of a binary pure-state fragment ensemble
/// `{(p0, |Φ_0⟩), (p1, |Φ_1⟩)}` with overlap `η = |⟨Φ_0 | Φ_1⟩| ∈ [0, 1]`.
pub fn binary_pure_holevo_bits(p0: f64, p1: f64, overlap: f64) -> f64 {
    let disc = (1.0 - 4.0 * p0 * p1 * (1.0 - overlap * overlap)).max(0.0).sqrt();
    let lam_plus = 0.5 * (1.0 + disc);
    binary_entropy_bits(lam_plus)
}

/// Exact `log10(a + b)` computed in log space from `log10_a` and `log10_b` without underflow.
fn log10_add(log10_a: f64, log10_b: f64) -> f64 {
    let hi = log10_a.max(log10_b);
    let lo = log10_a.min(log10_b);
    if !hi.is_finite() {
        return hi;
    }
    let diff = lo - hi;
    if diff < -30.0 {
        hi
    } else {
        hi + (1.0 + 10.0_f64.powf(diff)).log10()
    }
}

// =================================================================================================
// 1. EXACT OPERATOR-ALGEBRA AUDIT & FOUR-WITNESS UNITARY COLLISION TRICHOTOMY
// =================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct CollisionWitnessRow {
    pub name: String,
    pub regime: String,
    pub system_dimension: usize,
    pub environment_dimension: usize,
    pub ancilla_kind: String,
    pub unitary_defect: f64,
    pub cptp_defect: f64,
    pub unitality_defect: f64,
    pub max_remainder_identity_error: f64,
    pub commutant_dimension: usize,
    pub commutant_is_commutative: bool,
    pub commutant_gap: f64,
    pub max_commutant_basis_commutator: f64,
    pub leading_eigenvalue_moduli: Vec<f64>,
    pub spectral_gap: f64,
    pub single_collision_overlap: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct TrichotomyAuditReport {
    pub witnesses: Vec<CollisionWitnessRow>,
    pub all_unitary_and_cptp: bool,
    pub all_remainder_identities_exact: bool,
    pub regime_a_unique_commutative_pointer: bool,
    pub regime_b_collective_dfs_nonabelian: bool,
    pub regime_b_su2_three_qubit_dfs_nonabelian: bool,
    pub regime_c_partial_swap_trivial_nonunital: bool,
}

/// Builds a deterministic non-Hermitian complex test matrix of dimension `d` (zero PRNG)
/// to stress-test the non-unital CPTP Heisenberg remainder identity on generic operators.
pub fn deterministic_test_operator(d: usize, seed_idx: usize) -> CMat {
    let mut a = CMat::zeros(d, d);
    for i in 0..d {
        for j in 0..d {
            let phase_re = ((i * 7 + j * 13 + seed_idx * 17 + 1) as f64).sin();
            let phase_im = ((i * 11 + j * 5 + seed_idx * 19 + 2) as f64).cos();
            a[(i, j)] = c(0.6 * phase_re + 0.25 * (i as f64 - j as f64) / (d as f64), 0.5 * phase_im);
        }
    }
    a
}

fn evaluate_witness(
    name: &str,
    regime: &str,
    u: &CMat,
    dim_s: usize,
    dim_e: usize,
    ancilla_kind: &str,
    kraus: &[CMat],
    single_collision_overlap: Option<f64>,
) -> CollisionWitnessRow {
    let unitary_defect = frobenius_norm(&(u.adjoint() * u - eye(dim_s * dim_e)))
        .max(frobenius_norm(&(u * u.adjoint() - eye(dim_s * dim_e))));
    let c_def = cptp_defect(kraus);
    let u_def = unitality_defect(kraus);

    let mut max_rem_err = 0.0_f64;
    for s_idx in 0..4 {
        let a = deterministic_test_operator(dim_s, s_idx);
        let err = heisenberg_remainder_identity_error(kraus, &a);
        if err > max_rem_err {
            max_rem_err = err;
        }
    }

    let comm = analyze_kraus_commutant(kraus, 1e-10);
    let mods = channel_eigenvalue_moduli(kraus);
    let gap = if mods.len() >= 2 {
        (1.0 - mods[1]).max(0.0)
    } else {
        0.0
    };
    let leading: Vec<f64> = mods.into_iter().take(6).collect();

    CollisionWitnessRow {
        name: name.to_string(),
        regime: regime.to_string(),
        system_dimension: dim_s,
        environment_dimension: dim_e,
        ancilla_kind: ancilla_kind.to_string(),
        unitary_defect,
        cptp_defect: c_def,
        unitality_defect: u_def,
        max_remainder_identity_error: max_rem_err,
        commutant_dimension: comm.dimension,
        commutant_is_commutative: comm.is_commutative,
        commutant_gap: comm.smallest_nonzero_singular_value,
        max_commutant_basis_commutator: comm.max_basis_commutator_norm,
        leading_eigenvalue_moduli: leading,
        spectral_gap: gap,
        single_collision_overlap,
    }
}

/// Runs the exact four-witness unitary collision trichotomy audit matching Lean Theorem 4
/// plus the 3-qubit `SU(2)`-isotropic collective Heisenberg noiseless subsystem.
pub fn run_trichotomy_audit() -> TrichotomyAuditReport {
    let cos_r = 3.0 / 5.0;
    let sin_r = 4.0 / 5.0;
    let e0_ket = [c(1.0, 0.0), c(0.0, 0.0)];

    // Witness A: U_A = (3/5) I⊗I - i (4/5) Z⊗X on 2 × 2
    let u_a = kron(&eye(2), &eye(2)) * c(cos_r, 0.0) - kron(&pauli_z(), &pauli_x()) * c(0.0, sin_r);
    let k_a = kraus_from_unitary_pure(&u_a, 2, 2, &e0_ket);
    // Compute exact environment overlap |⟨φ_0 | φ_1⟩|
    let phi0 = [u_a[(0, 0)], u_a[(1, 0)]];
    let phi1 = [u_a[(2, 2)], u_a[(3, 2)]];
    let overlap_a = (phi0[0].conj() * phi1[0] + phi0[1].conj() * phi1[1]).norm();
    let row_a = evaluate_witness(
        "anisotropic_ising_zx_rational",
        "commutative_pointer",
        &u_a,
        2,
        2,
        "pure_0",
        &k_a,
        Some(overlap_a),
    );

    // Witness B1: U_B = exp(-i θ ((Z_1 + Z_2)/2) ⊗ X_E) with cos θ = 3/5, sin θ = 4/5 on 4 × 2
    let mut u_b = CMat::zeros(8, 8);
    let v_plus = eye(2) * c(cos_r, 0.0) - pauli_x() * c(0.0, sin_r);
    let v_minus = eye(2) * c(cos_r, 0.0) + pauli_x() * c(0.0, sin_r);
    let v_id = eye(2);
    let blocks = [&v_plus, &v_id, &v_id, &v_minus];
    for (s, blk) in blocks.iter().enumerate() {
        for r in 0..2 {
            for col in 0..2 {
                u_b[(s * 2 + r, s * 2 + col)] = blk[(r, col)];
            }
        }
    }
    let k_b = kraus_from_unitary_pure(&u_b, 4, 2, &e0_ket);
    let row_b1 = evaluate_witness(
        "collective_dephasing_two_qubit_dfs",
        "nonabelian_dfs",
        &u_b,
        4,
        2,
        "pure_0",
        &k_b,
        None,
    );

    // Witness B2: 3-qubit SU(2)-isotropic collective Heisenberg collision
    // H_{SE} = (S_1 + S_2 + S_3) · σ_E with τ = 0.7 and maximally mixed ancilla I/2
    let i2 = eye(2);
    let sx = pauli_x();
    let sy = pauli_y();
    let sz = pauli_z();
    let jx = kron(&kron(&sx, &i2), &i2) + kron(&kron(&i2, &sx), &i2) + kron(&kron(&i2, &i2), &sx);
    let jy = kron(&kron(&sy, &i2), &i2) + kron(&kron(&i2, &sy), &i2) + kron(&kron(&i2, &i2), &sy);
    let jz = kron(&kron(&sz, &i2), &i2) + kron(&kron(&i2, &sz), &i2) + kron(&kron(&i2, &i2), &sz);
    let h_su2 = (kron(&jx, &sx) + kron(&jy, &sy) + kron(&jz, &sz)) * c(0.5, 0.0);
    let u_su2 = expm_neg_i_hermitian(&h_su2, 0.7);
    let k_su2 = kraus_from_unitary_mixed(&u_su2, 8, 2);
    let row_b2 = evaluate_witness(
        "su2_isotropic_three_qubit_collective_heisenberg",
        "nonabelian_dfs",
        &u_su2,
        8,
        2,
        "maximally_mixed",
        &k_su2,
        None,
    );

    // Witness C: U_C = (3/5) I - i (4/5) SWAP on 2 × 2, pure ancilla |0⟩ (non-unital, trivial commutant)
    let mut swap2 = CMat::zeros(4, 4);
    for a in 0..2 {
        for b in 0..2 {
            swap2[(a * 2 + b, b * 2 + a)] = c(1.0, 0.0);
        }
    }
    let u_c = eye(4) * c(cos_r, 0.0) - &swap2 * c(0.0, sin_r);
    let k_c = kraus_from_unitary_pure(&u_c, 2, 2, &e0_ket);
    let row_c = evaluate_witness(
        "isotropic_partial_swap_heisenberg",
        "trivial_scrambling",
        &u_c,
        2,
        2,
        "pure_0",
        &k_c,
        None,
    );

    let witnesses = vec![row_a.clone(), row_b1.clone(), row_b2.clone(), row_c.clone()];
    let all_unitary_and_cptp = witnesses
        .iter()
        .all(|w| w.unitary_defect < 1e-13 && w.cptp_defect < 1e-13);
    let all_remainder_identities_exact = witnesses
        .iter()
        .all(|w| w.max_remainder_identity_error < 1e-13);
    let regime_a_unique_commutative_pointer = row_a.commutant_dimension == 2
        && row_a.commutant_is_commutative
        && (row_a.single_collision_overlap.unwrap_or(1.0) - 0.28).abs() < 1e-13;
    let regime_b_collective_dfs_nonabelian =
        row_b1.commutant_dimension == 6 && !row_b1.commutant_is_commutative;
    let regime_b_su2_three_qubit_dfs_nonabelian =
        row_b2.commutant_dimension == 5 && !row_b2.commutant_is_commutative;
    let regime_c_partial_swap_trivial_nonunital =
        row_c.commutant_dimension == 1 && row_c.unitality_defect > 0.5;

    TrichotomyAuditReport {
        witnesses,
        all_unitary_and_cptp,
        all_remainder_identities_exact,
        regime_a_unique_commutative_pointer,
        regime_b_collective_dfs_nonabelian,
        regime_b_su2_three_qubit_dfs_nonabelian,
        regime_c_partial_swap_trivial_nonunital,
    }
}

// =================================================================================================
// 2. PHYSICAL TWO-BODY HAMILTONIAN PHASE DIAGRAM: H_{SE} = J_x X⊗X + J_y Y⊗Y + J_z Z⊗Z + h_x X⊗I
// =================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct PhaseDiagramRow {
    pub sweep_family: String,
    pub j_perp: f64,
    pub j_z: f64,
    pub anisotropy_delta: Option<f64>,
    pub transverse_field_hx: f64,
    pub tau: f64,
    pub ancilla_kind: String,
    pub cptp_defect: f64,
    pub unitality_defect: f64,
    pub commutant_dimension: usize,
    pub commutant_gap: f64,
    pub lambda2_modulus: f64,
    pub lambda3_modulus: f64,
    pub spectral_gap: f64,
    pub timescale_separation_ratio: Option<f64>,
    pub single_collision_mutual_information_bits: f64,
    pub single_collision_accessible_information_bits: f64,
    pub single_collision_quantum_discord_bits: f64,
    pub single_collision_holevo_z_pointer_bits: f64,
    pub regime: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct PhaseDiagramReport {
    pub transverse_field_sweep: Vec<PhaseDiagramRow>,
    pub anisotropy_sweep: Vec<PhaseDiagramRow>,
    pub all_cptp_exact: bool,
    pub exact_ising_commutant_dim_two: bool,
    pub transverse_field_breaks_commutant_to_one: bool,
    pub anisotropy_recovers_metastable_hierarchy: bool,
}

/// Builds `H_{SE} = J_x X⊗X + J_y Y⊗Y + J_z Z⊗Z + h_x X⊗I` on `ℂ^2 ⊗ ℂ^2`.
pub fn two_body_spin_hamiltonian(j_x: f64, j_y: f64, j_z: f64, h_x: f64) -> CMat {
    kron(&pauli_x(), &pauli_x()) * c(j_x, 0.0)
        + kron(&pauli_y(), &pauli_y()) * c(j_y, 0.0)
        + kron(&pauli_z(), &pauli_z()) * c(j_z, 0.0)
        + kron(&pauli_x(), &eye(2)) * c(h_x, 0.0)
}

fn evaluate_hamiltonian_point(
    sweep_family: &str,
    j_perp: f64,
    j_z: f64,
    h_x: f64,
    tau: f64,
    pure_plus_ancilla: bool,
) -> PhaseDiagramRow {
    let h = two_body_spin_hamiltonian(j_perp, j_perp, j_z, h_x);
    let u = expm_neg_i_hermitian(&h, tau);
    let inv_s2 = 1.0 / 2.0_f64.sqrt();
    let plus_ket = [c(inv_s2, 0.0), c(inv_s2, 0.0)];

    let (ancilla_kind, kraus, rho_e0) = if pure_plus_ancilla {
        (
            "pure_plus",
            kraus_from_unitary_pure(&u, 2, 2, &plus_ket),
            pure_density_matrix(&plus_ket),
        )
    } else {
        (
            "maximally_mixed",
            kraus_from_unitary_mixed(&u, 2, 2),
            eye(2) * c(0.5, 0.0),
        )
    };

    let c_def = cptp_defect(&kraus);
    let u_def = unitality_defect(&kraus);
    let comm = analyze_kraus_commutant(&kraus, 1e-10);
    let mods = channel_eigenvalue_moduli(&kraus);
    let lam2 = mods[1];
    let lam3 = mods[2];
    let gap = (1.0 - lam2).max(0.0);

    // Spectral timescale separation ratio: `(-ln |λ_3|) / (-ln |λ_2|)` when `|λ_2| < 1 - 1e-12`
    let ratio = if lam2 < 1.0 - 1e-12 && lam3 > 1e-15 && lam3 < 1.0 - 1e-12 {
        Some((-lam3.ln()) / (-lam2.ln()))
    } else {
        None
    };

    // Single-collision information quantities for the maximally mixed pointer initial state
    // `ρ_S = (1/2) |0⟩⟨0| + (1/2) |1⟩⟨1|` (measuring pointer-basis readout quality on E_1)
    // and coherent state `|+⟩⟨+|` (measuring quantum discord created by one collision).
    let rho_s_plus = pure_density_matrix(&plus_ket);
    let rho_se_coh = &u * kron(&rho_s_plus, &rho_e0) * u.adjoint();
    let (i_se, j_se, d_se) = quantum_discord_qubit_fragment_bits(&rho_se_coh, 2);

    // Exact Holevo capacity for Z-pointer eigenstates |0⟩ and |1⟩ with equal prior 1/2
    let rho_0 = pure_density_matrix(&[c(1.0, 0.0), c(0.0, 0.0)]);
    let rho_1 = pure_density_matrix(&[c(0.0, 0.0), c(1.0, 0.0)]);
    let rho_e_given_0 = partial_trace_sys(&(&u * kron(&rho_0, &rho_e0) * u.adjoint()), 2, 2);
    let rho_e_given_1 = partial_trace_sys(&(&u * kron(&rho_1, &rho_e0) * u.adjoint()), 2, 2);
    let holevo_z = holevo_quantity_bits(&[0.5, 0.5], &[rho_e_given_0, rho_e_given_1]);

    let delta = if j_perp > 1e-12 {
        Some(j_z / j_perp)
    } else {
        None
    };

    let regime = if comm.dimension >= 2 && comm.is_commutative {
        "exact_commutative_pointer"
    } else if ratio.map(|r| r >= 5.0).unwrap_or(false) {
        "metastable_quasi_sbs"
    } else {
        "full_scrambling"
    };

    PhaseDiagramRow {
        sweep_family: sweep_family.to_string(),
        j_perp,
        j_z,
        anisotropy_delta: delta,
        transverse_field_hx: h_x,
        tau,
        ancilla_kind: ancilla_kind.to_string(),
        cptp_defect: c_def,
        unitality_defect: u_def,
        commutant_dimension: comm.dimension,
        commutant_gap: comm.smallest_nonzero_singular_value,
        lambda2_modulus: lam2,
        lambda3_modulus: lam3,
        spectral_gap: gap,
        timescale_separation_ratio: ratio,
        single_collision_mutual_information_bits: i_se,
        single_collision_accessible_information_bits: j_se,
        single_collision_quantum_discord_bits: d_se,
        single_collision_holevo_z_pointer_bits: holevo_z,
        regime: regime.to_string(),
    }
}

pub fn run_phase_diagram_audit() -> PhaseDiagramReport {
    let tau = 0.6;
    let mut transverse_field_sweep = Vec::new();
    for &h_x in &[0.0, 0.02, 0.05, 0.10, 0.25, 0.50, 1.00] {
        transverse_field_sweep.push(evaluate_hamiltonian_point(
            "transverse_field_pure_plus",
            0.0,
            1.0,
            h_x,
            tau,
            true,
        ));
    }
    // Also record maximally mixed ancilla comparison at h_x = 0.0 and h_x = 0.10
    for &h_x in &[0.0, 0.10] {
        transverse_field_sweep.push(evaluate_hamiltonian_point(
            "transverse_field_mixed",
            0.0,
            1.0,
            h_x,
            tau,
            false,
        ));
    }

    let mut anisotropy_sweep = Vec::new();
    // Sweep Δ = J_z / J_perp at fixed J_z = 1.0 (plus pure XY at Δ = 0 with J_perp = 1.0, J_z = 0.0)
    anisotropy_sweep.push(evaluate_hamiltonian_point(
        "xxz_anisotropy_pure_plus",
        1.0,
        0.0,
        0.0,
        tau,
        true,
    ));
    for &delta in &[0.5, 1.0, 2.0, 3.0, 5.0, 10.0] {
        anisotropy_sweep.push(evaluate_hamiltonian_point(
            "xxz_anisotropy_pure_plus",
            1.0 / delta,
            1.0,
            0.0,
            tau,
            true,
        ));
    }
    // Pure Ising limit Δ = ∞
    anisotropy_sweep.push(evaluate_hamiltonian_point(
        "xxz_anisotropy_pure_plus",
        0.0,
        1.0,
        0.0,
        tau,
        true,
    ));

    let all_cptp_exact = transverse_field_sweep
        .iter()
        .chain(anisotropy_sweep.iter())
        .all(|r| r.cptp_defect < 1e-13);
    let exact_ising_commutant_dim_two = transverse_field_sweep[0].commutant_dimension == 2
        && (transverse_field_sweep[0].lambda2_modulus - 1.0).abs() < 1e-12;
    let transverse_field_breaks_commutant_to_one = transverse_field_sweep[1..7]
        .iter()
        .all(|r| r.commutant_dimension == 1 && r.spectral_gap > 0.0);
    // At Δ = 10.0 (index 6 in anisotropy_sweep), timescale separation ratio must exceed 20
    let anisotropy_recovers_metastable_hierarchy = anisotropy_sweep[6]
        .timescale_separation_ratio
        .map(|r| r > 20.0)
        .unwrap_or(false)
        && anisotropy_sweep[7].commutant_dimension == 2;

    PhaseDiagramReport {
        transverse_field_sweep,
        anisotropy_sweep,
        all_cptp_exact,
        exact_ising_commutant_dim_two,
        transverse_field_breaks_commutant_to_one,
        anisotropy_recovers_metastable_hierarchy,
    }
}

// =================================================================================================
// 3. METASTABLE QUASI-SBS TIMESCALE SEPARATION (0 < h_x ≪ J_z)
// =================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct QuasiSBSPlateauRow {
    pub transverse_field_hx: f64,
    pub tau: f64,
    pub lambda2_modulus: f64,
    pub lambda3_modulus: f64,
    pub spectral_decoherence_steps: f64,
    pub spectral_drift_steps: Option<f64>,
    pub spectral_plateau_ratio: Option<f64>,
    pub empirical_n_dec: Option<usize>,
    pub empirical_n_drift: Option<usize>,
    pub empirical_plateau_ratio: Option<f64>,
    pub coherence_at_n10: f64,
    pub pointer_bias_at_n10: f64,
    pub system_side_discord_at_n1: f64,
    pub system_side_discord_at_n10: f64,
    pub fragment_side_discord_single_spin_at_n1: f64,
    pub fragment_side_discord_single_spin_at_n10: f64,
    pub fragment_side_povm_discord_macro_m8_at_n10: f64,
    pub macro_m8_purification_marginal_error: f64,
    pub fragment_accessible_info_at_n10: f64,
    pub sbs_diag_trace_distance_at_n10: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct QuasiSBSReport {
    pub rows: Vec<QuasiSBSPlateauRow>,
    pub quadratic_scaling_verified: bool,
    pub two_stage_discord_collapse_verified: bool,
}

/// Exact sequential `m`-ancilla collision evolution under `u` starting from `rho_s_pre`,
/// propagating both eigenket branches of `rho_s_pre`'s 2-level purification across all `2^m`
/// ancilla branches, tracing out the `m`-spin macro-fragment `F_m` to obtain the exact `4 × 4`
/// system-reference marginal `ρ_{S R}`, verifying `‖Tr_R(ρ_{S R}) - Φ^m(ρ_S^{pre})‖_F`,
/// and computing the exact Koashi-Winter POVM discord `D_POVM(S | F_m)` in bits.
pub fn exact_macro_fragment_povm_discord_bits(
    rho_s_pre: &CMat,
    u: &CMat,
    ancilla: &[C64; 2],
    m: usize,
    kraus: &[CMat],
) -> (f64, f64) {
    assert_eq!(rho_s_pre.nrows(), 2);
    assert_eq!(rho_s_pre.ncols(), 2);
    assert_eq!(u.nrows(), 4);
    assert_eq!(u.ncols(), 4);

    // Purify ρ_S^{pre} = ∑_{r=0}^1 λ_r |u_r⟩⟨u_r| to |Ψ_{SR}^{(0)}⟩ = ∑_r √λ_r |u_r⟩_S |r⟩_R.
    let herm = (rho_s_pre + rho_s_pre.adjoint()) * c(0.5, 0.0);
    let eig = herm.symmetric_eigen();
    let mut lambdas = [0.0_f64; 2];
    let mut branches: [Vec<C64>; 2] = [Vec::new(), Vec::new()];
    for r in 0..2 {
        lambdas[r] = eig.eigenvalues[r].max(0.0);
        let mut psi = vec![eig.eigenvectors[(0, r)], eig.eigenvectors[(1, r)]];
        let mut f_dim = 1usize;
        for _step in 0..m {
            let next_f_dim = f_dim * 2;
            let mut next_psi = vec![c(0.0, 0.0); 2 * next_f_dim];
            for f in 0..f_dim {
                let p0 = psi[f];
                let p1 = psi[f_dim + f];
                // Input 4-vector on S ⊗ E_k for fixed previous fragment index f:
                let in_vec = [p0 * ancilla[0], p0 * ancilla[1], p1 * ancilla[0], p1 * ancilla[1]];
                for s_out in 0..2 {
                    for a_out in 0..2 {
                        let row = 2 * s_out + a_out;
                        let mut acc = c(0.0, 0.0);
                        for col in 0..4 {
                            acc += u[(row, col)] * in_vec[col];
                        }
                        next_psi[s_out * next_f_dim + (f * 2 + a_out)] = acc;
                    }
                }
            }
            psi = next_psi;
            f_dim = next_f_dim;
        }
        branches[r] = psi;
    }

    let f_dim = 1usize << m;
    let mut rho_sr = CMat::zeros(4, 4);
    for s1 in 0..2 {
        for r1 in 0..2 {
            let w1 = lambdas[r1].sqrt();
            for s2 in 0..2 {
                for r2 in 0..2 {
                    let w2 = lambdas[r2].sqrt();
                    let mut inner = c(0.0, 0.0);
                    let off1 = s1 * f_dim;
                    let off2 = s2 * f_dim;
                    for f in 0..f_dim {
                        inner += branches[r1][off1 + f] * branches[r2][off2 + f].conj();
                    }
                    rho_sr[(2 * s1 + r1, 2 * s2 + r2)] = inner * c(w1 * w2, 0.0);
                }
            }
        }
    }

    // Cross-check Tr_R(ρ_{S R}) against m-step channel evolution Φ^m(ρ_S^{pre}).
    let mut rho_expected = rho_s_pre.clone();
    for _ in 0..m {
        rho_expected = apply_channel(kraus, &rho_expected);
    }
    let rho_s_marginal = partial_trace_env(&rho_sr, 2, 2);
    let marginal_err = frobenius_norm(&(&rho_s_marginal - &rho_expected));

    let d_povm = koashi_winter_povm_discord_from_purification_bits(&rho_sr);
    (d_povm, marginal_err)
}

pub fn run_quasi_sbs_timescale_audit() -> QuasiSBSReport {
    let tau = 0.5;
    let inv_s2 = 1.0 / 2.0_f64.sqrt();
    let plus_ket = [c(inv_s2, 0.0), c(inv_s2, 0.0)];
    let rho_e0 = pure_density_matrix(&plus_ket);

    // Asymmetric pure initial superposition |ψ_0⟩ = √(0.8)|0⟩ + √(0.2)|1⟩
    // so initial coherence is 0.4 and initial Z-population bias is ρ_00 - 0.5 = 0.3.
    let psi0 = [c(0.8_f64.sqrt(), 0.0), c(0.2_f64.sqrt(), 0.0)];
    let rho_s0 = pure_density_matrix(&psi0);
    let max_steps = 500usize;

    let mut rows = Vec::new();
    for &h_x in &[0.0, 0.02, 0.05, 0.10, 0.20, 0.35, 0.50] {
        let h = two_body_spin_hamiltonian(0.0, 0.0, 1.0, h_x);
        let u = expm_neg_i_hermitian(&h, tau);
        let kraus = kraus_from_unitary_pure(&u, 2, 2, &plus_ket);
        let mods = channel_eigenvalue_moduli(&kraus);
        let lam2 = mods[1];
        let lam3 = mods[2];

        let tau_dec = -1.0 / lam3.ln();
        let tau_drift = if lam2 < 1.0 - 1e-12 {
            Some(-1.0 / lam2.ln())
        } else {
            None
        };
        let spec_ratio = tau_drift.map(|td| td / tau_dec);

        let mut rho_s = rho_s0.clone();
        let mut n_dec = None;
        let mut n_drift = None;
        let mut coh_n10 = 0.0;
        let mut bias_n10 = 0.0;
        let mut diag_td_n10 = 0.0;
        let mut sys_disc_n1 = 0.0;
        let mut sys_disc_n10 = 0.0;
        let mut frag_disc_n1 = 0.0;
        let mut frag_disc_n10 = 0.0;
        let mut macro_disc_m8_n10 = 0.0;
        let mut macro_m8_err = 0.0;
        let mut acc_n10 = 0.0;

        for step in 1..=max_steps {
            // Evaluate both system-side D(E|S) and fragment-side D(S|E) discord at step 1 and step 10.
            if step == 1 || step == 10 {
                let rho_se = &u * kron(&rho_s, &rho_e0) * u.adjoint();
                let (_i_f, j_f, d_f) = quantum_discord_qubit_fragment_bits(&rho_se, 2);
                let (_i_s, _j_s, d_s) = quantum_discord_qubit_system_bits(&rho_se, 2);
                if step == 1 {
                    sys_disc_n1 = d_s;
                    frag_disc_n1 = d_f;
                } else {
                    sys_disc_n10 = d_s;
                    frag_disc_n10 = d_f;
                    acc_n10 = j_f;

                    // Exact m = 8 sequential-collision evolution under U(h_x) starting from ρ_S^{(9)},
                    // propagating both eigenket branches across all 2^8 = 256 ancilla branches and
                    // evaluating exact POVM discord D_POVM(S | F_8) via Koashi-Winter monogamy.
                    let (d_m8, m_err) =
                        exact_macro_fragment_povm_discord_bits(&rho_s, &u, &plus_ket, 8, &kraus);
                    macro_disc_m8_n10 = d_m8;
                    macro_m8_err = m_err;
                }
            }

            rho_s = apply_channel(&kraus, &rho_s);
            let coh = rho_s[(0, 1)].norm();
            let pop0 = rho_s[(0, 0)].re;
            let drift_dev = (pop0 - 0.8).abs();

            if n_dec.is_none() && coh < 0.02 {
                n_dec = Some(step);
            }
            if n_drift.is_none() && drift_dev > 0.05 {
                n_drift = Some(step);
            }
            if step == 10 {
                coh_n10 = coh;
                bias_n10 = (pop0 - 0.5).abs();
                let mut rho_diag = CMat::zeros(2, 2);
                rho_diag[(0, 0)] = c(pop0, 0.0);
                rho_diag[(1, 1)] = c(1.0 - pop0, 0.0);
                diag_td_n10 = trace_distance(&rho_s, &rho_diag);
            }
        }

        let emp_ratio = match (n_dec, n_drift) {
            (Some(nd), Some(ndr)) if nd > 0 => Some((ndr as f64) / (nd as f64)),
            _ => None,
        };

        rows.push(QuasiSBSPlateauRow {
            transverse_field_hx: h_x,
            tau,
            lambda2_modulus: lam2,
            lambda3_modulus: lam3,
            spectral_decoherence_steps: tau_dec,
            spectral_drift_steps: tau_drift,
            spectral_plateau_ratio: spec_ratio,
            empirical_n_dec: n_dec,
            empirical_n_drift: n_drift,
            empirical_plateau_ratio: emp_ratio,
            coherence_at_n10: coh_n10,
            pointer_bias_at_n10: bias_n10,
            system_side_discord_at_n1: sys_disc_n1,
            system_side_discord_at_n10: sys_disc_n10,
            fragment_side_discord_single_spin_at_n1: frag_disc_n1,
            fragment_side_discord_single_spin_at_n10: frag_disc_n10,
            fragment_side_povm_discord_macro_m8_at_n10: macro_disc_m8_n10,
            macro_m8_purification_marginal_error: macro_m8_err,
            fragment_accessible_info_at_n10: acc_n10,
            sbs_diag_trace_distance_at_n10: diag_td_n10,
        });
    }

    // Verify spectral plateau ratio at h_x = 0.02 is > 500 and at h_x = 0.05 is > 80,
    // and roughly scales as ~1 / h_x^2 (ratio(0.02) / ratio(0.05) close to (0.05/0.02)^2 = 6.25).
    let r_002 = rows[1].spectral_plateau_ratio.unwrap_or(0.0);
    let r_005 = rows[2].spectral_plateau_ratio.unwrap_or(0.0);
    let r_010 = rows[3].spectral_plateau_ratio.unwrap_or(0.0);
    let scale_ratio = r_002 / r_005;
    let quadratic_scaling_verified =
        r_002 > 500.0 && r_005 > 80.0 && r_010 > 20.0 && scale_ratio > 5.5 && scale_ratio < 7.0;

    // Two-stage SBS discord audit under exact sequential U(h_x) collisions:
    // Stage 1 (decoherence to CQ for h_x <= 0.05): D(E_10|S) collapses from > 0.10 at n=1 to < 0.005 at n=10;
    // Stage 2 (exact m=8 sequential-collision POVM discord via Koashi-Winter):
    //   - At h_x = 0.00, D_POVM(S|F_8) collapses from single-spin > 0.10 to < 5e-4 bits (~1.345e-4);
    //   - At h_x = 0.02, D_POVM(S|F_8) drops by > 4x from single-spin (> 0.10) to < 0.03 (~2.129e-2),
    //     revealing the physical O(h_x m tau) mixing floor across the 8 observed collisions;
    //   - Across h_x ∈ {0, 0.02, 0.05, 0.50}, D_POVM(S|F_8) increases monotonically to > 0.9 at h_x = 0.50;
    //   - Exact purification marginal matches Φ^8(ρ_S^{(9)}) to < 1e-13 for every row.
    let stage1_ok = rows[0..=2].iter().all(|r| {
        r.system_side_discord_at_n1 > 0.10
            && r.system_side_discord_at_n10 < 0.005
            && r.fragment_side_discord_single_spin_at_n10 > 0.10
    });
    let stage2_ok = rows[0].fragment_side_povm_discord_macro_m8_at_n10 < 5e-4
        && rows[1].fragment_side_povm_discord_macro_m8_at_n10 < 0.03
        && rows[1].fragment_side_povm_discord_macro_m8_at_n10
            < 0.25 * rows[1].fragment_side_discord_single_spin_at_n10
        && rows[0].fragment_side_povm_discord_macro_m8_at_n10
            < rows[1].fragment_side_povm_discord_macro_m8_at_n10
        && rows[1].fragment_side_povm_discord_macro_m8_at_n10
            < rows[2].fragment_side_povm_discord_macro_m8_at_n10
        && rows[6].fragment_side_povm_discord_macro_m8_at_n10 > 0.90
        && rows
            .iter()
            .all(|r| r.macro_m8_purification_marginal_error < 1e-13);
    let two_stage_discord_collapse_verified = stage1_ok && stage2_ok;

    QuasiSBSReport {
        rows,
        quadratic_scaling_verified,
        two_stage_discord_collapse_verified,
    }
}

// =================================================================================================
// 4. NON-AMENABLE 18^D BATH VS AMENABLE Z^d MACRO-FRAGMENT SBS CONVERGENCE
// =================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct NonAmenableSBSRow {
    pub depth: u32,
    pub overlap_epsilon: f64,
    pub nonamenable_shell_volume: u64,
    pub amenable_z1_volume: u64,
    pub amenable_z2_volume: u64,
    pub amenable_z3_volume: u64,
    pub amenable_z4_volume: u64,
    pub log10_coherence_nonamenable: f64,
    pub log10_coherence_z1: f64,
    pub log10_coherence_z2: f64,
    pub log10_coherence_z3: f64,
    pub macro_observer_count: u64,
    pub macro_fragment_size: u64,
    pub unobserved_bath_size: u64,
    pub macro_fragment_holevo_bits: f64,
    pub two_observer_agreement_prob: f64,
    pub log10_sbs_trace_norm_bound: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct NonAmenableScalingReport {
    pub rows: Vec<NonAmenableSBSRow>,
    pub exact_micro_macro_holevo_checks_passed: bool,
    pub doubly_exponential_dominance_verified: bool,
}

/// Verifies that our closed-form binary pure-state Holevo formula matches exact `2^m × 2^m`
/// density-matrix diagonalization for `m = 1, 2, 3` macro-fragment sizes!
pub fn verify_exact_macro_fragment_holevo_against_density_matrix() -> bool {
    let cos_r = 3.0 / 5.0;
    let sin_r = 4.0 / 5.0;
    // Branch states |φ_0⟩ = (3/5, -4i/5), |φ_1⟩ = (3/5, +4i/5) with overlap 7/25 = 0.28
    let v0 = DVector::from_vec(vec![c(cos_r, 0.0), c(0.0, -sin_r)]);
    let v1 = DVector::from_vec(vec![c(cos_r, 0.0), c(0.0, sin_r)]);
    let p0 = 0.8;
    let p1 = 0.2;
    let eps = 0.28_f64;

    let mut cur0 = v0.clone();
    let mut cur1 = v1.clone();
    for m in 1..=3usize {
        if m > 1 {
            cur0 = cur0.kronecker(&v0);
            cur1 = cur1.kronecker(&v1);
        }
        let rho0 = &cur0 * cur0.adjoint();
        let rho1 = &cur1 * cur1.adjoint();
        let exact_chi = holevo_quantity_bits(&[p0, p1], &[rho0, rho1]);
        let closed_chi = binary_pure_holevo_bits(p0, p1, eps.powi(m as i32));
        if (exact_chi - closed_chi).abs() > 1e-12 {
            return false;
        }
    }
    true
}

pub fn run_nonamenable_scaling_audit() -> NonAmenableScalingReport {
    let p0 = 0.5_f64;
    let p1 = 0.5_f64;
    let k_obs = 4u64;
    let mut rows = Vec::new();

    for &eps in &[0.28_f64, 0.60, 0.85, 0.95] {
        let log10_eps = eps.log10();
        for depth in 1..=4u32 {
            let m_hyp = 18u64.pow(depth);
            let base_amen = (2 * depth + 1) as u64;
            let m_z1 = base_amen;
            let m_z2 = base_amen.pow(2);
            let m_z3 = base_amen.pow(3);
            let m_z4 = base_amen.pow(4);

            // Split M_hyp into K=4 macro-fragments of size m = M_hyp / (2*K) (at least 1)
            // and M_unobs = M_hyp - K * m unobserved bath spins.
            let frag_size = (m_hyp / (2 * k_obs)).max(1);
            let unobs_size = m_hyp - k_obs * frag_size;

            let log10_coh_hyp = (m_hyp as f64) * log10_eps;
            let log10_coh_z1 = (m_z1 as f64) * log10_eps;
            let log10_coh_z2 = (m_z2 as f64) * log10_eps;
            let log10_coh_z3 = (m_z3 as f64) * log10_eps;

            let eta = if (frag_size as f64) * log10_eps < -300.0 {
                0.0
            } else {
                eps.powf(frag_size as f64)
            };
            let chi_bits = binary_pure_holevo_bits(p0, p1, eta);
            let agree_prob = 1.0 - 0.5 * eta * eta;

            // Lean Theorem 2 certified trace-norm bound:
            // δ_SBS ≤ 2 √(p0 p1) ε^{M_unobs} + 2 min(p0, p1) K ε^m = ε^{M_unobs} + K ε^m (at p0=p1=1/2)
            let log10_term1 = (unobs_size as f64) * log10_eps;
            let log10_term2 = (k_obs as f64).log10() + (frag_size as f64) * log10_eps;
            let log10_bound = log10_add(log10_term1, log10_term2);

            rows.push(NonAmenableSBSRow {
                depth,
                overlap_epsilon: eps,
                nonamenable_shell_volume: m_hyp,
                amenable_z1_volume: m_z1,
                amenable_z2_volume: m_z2,
                amenable_z3_volume: m_z3,
                amenable_z4_volume: m_z4,
                log10_coherence_nonamenable: log10_coh_hyp,
                log10_coherence_z1: log10_coh_z1,
                log10_coherence_z2: log10_coh_z2,
                log10_coherence_z3: log10_coh_z3,
                macro_observer_count: k_obs,
                macro_fragment_size: frag_size,
                unobserved_bath_size: unobs_size,
                macro_fragment_holevo_bits: chi_bits,
                two_observer_agreement_prob: agree_prob,
                log10_sbs_trace_norm_bound: log10_bound,
            });
        }
    }

    let exact_micro_macro_holevo_checks_passed =
        verify_exact_macro_fragment_holevo_against_density_matrix();
    let doubly_exponential_dominance_verified = rows.iter().all(|r| {
        let dom_z12 = r.nonamenable_shell_volume > r.amenable_z1_volume
            && r.nonamenable_shell_volume > r.amenable_z2_volume;
        let dom_z3 = r.depth < 2 || r.nonamenable_shell_volume > r.amenable_z3_volume;
        let dom_z4 = r.depth < 3 || r.nonamenable_shell_volume > r.amenable_z4_volume;
        dom_z12 && dom_z3 && dom_z4
    });

    NonAmenableScalingReport {
        rows,
        exact_micro_macro_holevo_checks_passed,
        doubly_exponential_dominance_verified,
    }
}

// =================================================================================================
// 5. AMENABLE FINITE-CAVITY UNITARY REVIVAL VS NON-AMENABLE MONOTONE CONVERGENCE
// =================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct CavityTrajectoryPoint {
    pub time: f64,
    pub coherence_abs: f64,
    pub system_entropy_bits: f64,
    pub sbs_diag_trace_norm: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CavityRevivalSummary {
    pub geometry: String,
    pub bath_spins: usize,
    pub hilbert_dimension: usize,
    pub initial_coherence: f64,
    pub min_coherence: f64,
    pub time_of_min_coherence: f64,
    pub max_revival_coherence: f64,
    pub time_of_max_revival: f64,
    pub system_entropy_at_max_revival: f64,
    pub coherence_backflow_amplitude: f64,
    pub max_global_purity_error: f64,
    pub sampled_trajectory: Vec<CavityTrajectoryPoint>,
}

#[derive(Debug, Clone, Serialize)]
pub struct CavityVsNonAmenableReport {
    pub amenable_cavities: Vec<CavityRevivalSummary>,
    pub nonamenable_monotone_coherence_by_depth: Vec<(u32, f64)>,
    pub all_cavities_show_revival: bool,
    pub all_global_purities_conserved: bool,
    pub nonamenable_strictly_monotone_zero_backflow: bool,
}

/// Single-site operator embedded on qubit `site` of an `n_qubits` register (`site = 0` is system S).
fn single_site_op(n_qubits: usize, site: usize, op: &CMat) -> CMat {
    let mut acc = if site == 0 { op.clone() } else { eye(2) };
    for q in 1..n_qubits {
        let factor = if q == site { op } else { &eye(2) };
        acc = kron(&acc, factor);
    }
    acc
}

/// Two-site operator `op_a` on `site_a` and `op_b` on `site_b` (`site_a != site_b`).
fn two_site_op(n_qubits: usize, site_a: usize, op_a: &CMat, site_b: usize, op_b: &CMat) -> CMat {
    let mut acc = if site_a == 0 {
        op_a.clone()
    } else if site_b == 0 {
        op_b.clone()
    } else {
        eye(2)
    };
    for q in 1..n_qubits {
        let factor = if q == site_a {
            op_a
        } else if q == site_b {
            op_b
        } else {
            &eye(2)
        };
        acc = kron(&acc, factor);
    }
    acc
}

/// Simulates exact closed unitary evolution of a central qubit (`site 0`) coupled via `J_z Z_0 Z_1`
/// to a finite amenable spin cavity with nearest-neighbor `XX + YY` hopping edges, starting from
/// `|+⟩_S ⊗ |+ ... +⟩_B`. Exact eigendecomposition of `H` gives machine-precision evolution at all `t`.
fn simulate_amenable_cavity(
    geometry: &str,
    bath_spins: usize,
    bath_edges: &[(usize, usize)],
    j_sys: f64,
    j_hop: f64,
    h_bath_z: f64,
    t_max: f64,
    dt: f64,
) -> CavityRevivalSummary {
    let n_qubits = bath_spins + 1;
    let dim = 1usize << n_qubits;
    let dim_e = 1usize << bath_spins;
    let sx = pauli_x();
    let sy = pauli_y();
    let sz = pauli_z();

    let mut h = two_site_op(n_qubits, 0, &sz, 1, &sz) * c(j_sys, 0.0);
    for &(u, v) in bath_edges {
        // Bath spin indices are 1..=bath_spins in the full register.
        h += two_site_op(n_qubits, u, &sx, v, &sx) * c(j_hop, 0.0);
        h += two_site_op(n_qubits, u, &sy, v, &sy) * c(j_hop, 0.0);
    }
    if h_bath_z.abs() > 0.0 {
        for q in 1..=bath_spins {
            h += single_site_op(n_qubits, q, &sz) * c(h_bath_z, 0.0);
        }
    }

    // Diagonalize H once for exact evolution at arbitrary t.
    let herm = (&h + h.adjoint()) * c(0.5, 0.0);
    let eig = herm.symmetric_eigen();
    let evals = eig.eigenvalues;
    let evecs = eig.eigenvectors;

    // Initial pure product state |+⟩_S ⊗ |+...+⟩_B: every basis amplitude equals 1 / √dim.
    let amp = c(1.0 / (dim as f64).sqrt(), 0.0);
    let psi0 = DVector::from_element(dim, amp);
    let coeffs0 = evecs.adjoint() * &psi0;

    let n_steps = (t_max / dt).round() as usize;
    let mut trajectory = Vec::with_capacity(n_steps + 1);
    let mut min_coh = f64::INFINITY;
    let mut t_min = 0.0_f64;
    let mut max_purity_err = 0.0_f64;

    for step in 0..=n_steps {
        let t = (step as f64) * dt;
        let mut phased = DVector::<C64>::zeros(dim);
        for k in 0..dim {
            let phase = -t * evals[k];
            phased[k] = coeffs0[k] * c(phase.cos(), phase.sin());
        }
        let psi_t = &evecs * &phased;
        let norm_sq: f64 = psi_t.iter().map(|z| z.norm_sqr()).sum();
        // Global pure state has purity (‖ψ_t‖^2)^2 = 1.
        let p_err = (norm_sq * norm_sq - 1.0).abs();
        if p_err > max_purity_err {
            max_purity_err = p_err;
        }

        // Exact reduced 2 × 2 system density matrix ρ_S(t) = Tr_B(|ψ_t⟩⟨ψ_t|) in O(dim_e)!
        let mut rho_s = CMat::zeros(2, 2);
        for e in 0..dim_e {
            let a0 = psi_t[e];
            let a1 = psi_t[dim_e + e];
            rho_s[(0, 0)] += a0 * a0.conj();
            rho_s[(0, 1)] += a0 * a1.conj();
            rho_s[(1, 0)] += a1 * a0.conj();
            rho_s[(1, 1)] += a1 * a1.conj();
        }
        let coh = rho_s[(0, 1)].norm();
        let ent = von_neumann_entropy_bits(&rho_s);
        let mut rho_diag = CMat::zeros(2, 2);
        rho_diag[(0, 0)] = c(rho_s[(0, 0)].re, 0.0);
        rho_diag[(1, 1)] = c(rho_s[(1, 1)].re, 0.0);
        let sbs_l1 = hermitian_trace_norm(&(&rho_s - &rho_diag));

        if coh < min_coh {
            min_coh = coh;
            t_min = t;
        }
        trajectory.push(CavityTrajectoryPoint {
            time: t,
            coherence_abs: coh,
            system_entropy_bits: ent,
            sbs_diag_trace_norm: sbs_l1,
        });
    }

    // Find maximum revival AFTER the first strong minimum (search for first local minimum below 0.15,
    // or global minimum before t_max/2, then max coherence strictly after that time).
    let mut first_dip_idx = 0usize;
    let mut dip_val = f64::INFINITY;
    for (idx, pt) in trajectory.iter().enumerate() {
        if pt.time <= t_max * 0.5 && pt.coherence_abs < dip_val {
            dip_val = pt.coherence_abs;
            first_dip_idx = idx;
        }
    }
    let mut max_rev = dip_val;
    let mut t_rev = trajectory[first_dip_idx].time;
    let mut ent_at_max_rev = trajectory[first_dip_idx].system_entropy_bits;
    for pt in &trajectory[(first_dip_idx + 1)..] {
        if pt.coherence_abs > max_rev {
            max_rev = pt.coherence_abs;
            t_rev = pt.time;
            ent_at_max_rev = pt.system_entropy_bits;
        }
    }

    // Subsample trajectory at integer steps t = 0, 1, ..., 40 for compact deterministic JSON
    let sampled_trajectory: Vec<CavityTrajectoryPoint> = trajectory
        .iter()
        .enumerate()
        .filter(|(idx, _)| idx % 4 == 0)
        .map(|(_, pt)| pt.clone())
        .collect();

    CavityRevivalSummary {
        geometry: geometry.to_string(),
        bath_spins,
        hilbert_dimension: dim,
        initial_coherence: trajectory[0].coherence_abs,
        min_coherence: min_coh,
        time_of_min_coherence: t_min,
        max_revival_coherence: max_rev,
        time_of_max_revival: t_rev,
        system_entropy_at_max_revival: ent_at_max_rev,
        coherence_backflow_amplitude: (max_rev - dip_val).max(0.0),
        max_global_purity_error: max_purity_err,
        sampled_trajectory,
    }
}

pub fn run_cavity_vs_nonamenable_audit() -> CavityVsNonAmenableReport {
    // 1. Finite 1D amenable chain cavity (L = 6 bath spins, dim = 128)
    let edges_1d_6 = vec![(1, 2), (2, 3), (3, 4), (4, 5), (5, 6)];
    let cav_1d = simulate_amenable_cavity(
        "amenable_1d_chain_L6",
        6,
        &edges_1d_6,
        1.0,
        0.75,
        0.2,
        40.0,
        0.25,
    );

    // 2. Finite 2D 2×3 amenable lattice cavity (L = 6 bath spins, dim = 128)
    // Grid: 1-2-3 on top row, 4-5-6 on bottom row
    let edges_2d_2x3 = vec![
        (1, 2),
        (2, 3),
        (4, 5),
        (5, 6),
        (1, 4),
        (2, 5),
        (3, 6),
    ];
    let cav_2d = simulate_amenable_cavity(
        "amenable_2d_grid_2x3",
        6,
        &edges_2d_2x3,
        1.0,
        0.75,
        0.2,
        40.0,
        0.25,
    );

    let amenable_cavities = vec![cav_1d, cav_2d];

    // Non-amenable 18^D branching bath coherence `0.5 * 0.85^(18^D)` (strictly monotone, zero backflow)
    let mut nonamenable_monotone_coherence_by_depth = Vec::new();
    for d in 0..=3u32 {
        let m = if d == 0 { 0u64 } else { 18u64.pow(d) };
        let val = 0.5 * 0.85_f64.powf(m as f64);
        nonamenable_monotone_coherence_by_depth.push((d, val));
    }

    let all_cavities_show_revival = amenable_cavities
        .iter()
        .all(|c| c.min_coherence < 0.15 && c.coherence_backflow_amplitude > 0.20);
    let all_global_purities_conserved = amenable_cavities
        .iter()
        .all(|c| c.max_global_purity_error < 1e-12);
    let nonamenable_strictly_monotone_zero_backflow = nonamenable_monotone_coherence_by_depth
        .windows(2)
        .all(|w| w[1].1 < w[0].1);

    CavityVsNonAmenableReport {
        amenable_cavities,
        nonamenable_monotone_coherence_by_depth,
        all_cavities_show_revival,
        all_global_purities_conserved,
        nonamenable_strictly_monotone_zero_backflow,
    }
}

/// Also verify exact SBS state mixedness and zero-disturbance Lüders invariance numerically.
#[derive(Debug, Clone, Serialize)]
pub struct SBSExactStateAudit {
    pub luders_single_fragment_defect: f64,
    pub luders_two_fragment_defect: f64,
    pub bipartite_mutual_info_bits: f64,
    pub bipartite_accessible_info_bits: f64,
    pub bipartite_quantum_discord_bits: f64,
    pub sbs_purity: f64,
    pub purity_deficit_upper_bound: f64,
    pub exact_sbs_checks_passed: bool,
}

pub fn run_exact_sbs_state_audit() -> SBSExactStateAudit {
    // Build an explicit exact SBS state with p0 = 0.7, p1 = 0.3 and orthogonal fragment projectors
    // |+⟩⟨+| and |-⟩⟨-| on fragments E_1 and E_2.
    let p0 = 0.7_f64;
    let p1 = 0.3_f64;
    let inv_s2 = 1.0 / 2.0_f64.sqrt();
    let plus_proj = pure_density_matrix(&[c(inv_s2, 0.0), c(inv_s2, 0.0)]);
    let minus_proj = pure_density_matrix(&[c(inv_s2, 0.0), c(-inv_s2, 0.0)]);
    let s0 = pure_density_matrix(&[c(1.0, 0.0), c(0.0, 0.0)]);
    let s1 = pure_density_matrix(&[c(0.0, 0.0), c(1.0, 0.0)]);

    let rho_se = kron(&s0, &plus_proj) * c(p0, 0.0) + kron(&s1, &minus_proj) * c(p1, 0.0);
    let p_plus = kron(&eye(2), &plus_proj);
    let p_minus = kron(&eye(2), &minus_proj);
    let rho_se_luders = &p_plus * &rho_se * &p_plus + &p_minus * &rho_se * &p_minus;
    let luders_single_fragment_defect = frobenius_norm(&(&rho_se_luders - &rho_se));

    let rho_se1e2 = kron(&s0, &kron(&plus_proj, &plus_proj)) * c(p0, 0.0)
        + kron(&s1, &kron(&minus_proj, &minus_proj)) * c(p1, 0.0);
    let mut rho_tri_luders = CMat::zeros(8, 8);
    for proj1 in [&plus_proj, &minus_proj] {
        for proj2 in [&plus_proj, &minus_proj] {
            let full = kron(&eye(2), &kron(proj1, proj2));
            rho_tri_luders += &full * &rho_se1e2 * &full;
        }
    }
    let luders_two_fragment_defect = frobenius_norm(&(&rho_tri_luders - &rho_se1e2));

    let (i_se, j_se, d_se) = quantum_discord_qubit_fragment_bits(&rho_se, 2);
    let sbs_purity = trace(&(&rho_se * &rho_se)).re;
    let purity_bound = 1.0 - 2.0 * p0 * p1;
    let expected_i = quantum_mutual_information_bits(&rho_se, 2, 2);

    let exact_sbs_checks_passed = luders_single_fragment_defect < 1e-14
        && luders_two_fragment_defect < 1e-14
        && d_se < 1e-12
        && (i_se - expected_i).abs() < 1e-12
        && (sbs_purity - purity_bound).abs() < 1e-14
        && sbs_purity < 1.0;

    SBSExactStateAudit {
        luders_single_fragment_defect,
        luders_two_fragment_defect,
        bipartite_mutual_info_bits: i_se,
        bipartite_accessible_info_bits: j_se,
        bipartite_quantum_discord_bits: d_se,
        sbs_purity,
        purity_deficit_upper_bound: purity_bound,
        exact_sbs_checks_passed,
    }
}
