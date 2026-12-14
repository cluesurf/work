#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact deterministic verifier for Spectrum Broadcast Structure, non-circular Kraus
//! multiplicative-domain pointer selection, unmodified local unitary collision trichotomies,
//! metastable quasi-SBS timescale separation, non-amenable `18^D` bath dominance, and
//! finite amenable cavity coherence revival.
//!
//! Zero PRNG, zero `unsafe`, deterministic JSON serialization with embedded `payload_sha256`.

pub mod models;
pub mod quantum;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use models::{
    run_cavity_vs_nonamenable_audit, run_exact_sbs_state_audit, run_nonamenable_scaling_audit,
    run_phase_diagram_audit, run_quasi_sbs_timescale_audit, run_trichotomy_audit,
    CavityVsNonAmenableReport, NonAmenableScalingReport, PhaseDiagramReport, QuasiSBSReport,
    SBSExactStateAudit, TrichotomyAuditReport,
};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::PathBuf;

/// Deterministic payload serialized and hashed under `payload_sha256`.
#[derive(Debug, Clone, Serialize)]
pub struct ReportPayload {
    pub crate_name: String,
    pub mode: String,
    pub deterministic_zero_prng: bool,
    pub exact_sbs_state_audit: SBSExactStateAudit,
    pub trichotomy_audit: TrichotomyAuditReport,
    pub phase_diagram: PhaseDiagramReport,
    pub quasi_sbs_timescales: QuasiSBSReport,
    pub nonamenable_scaling: NonAmenableScalingReport,
    pub cavity_vs_nonamenable: CavityVsNonAmenableReport,
    pub all_verifications_passed: bool,
}

/// Top-level verification artifact written to `results.json`.
#[derive(Debug, Clone, Serialize)]
pub struct FullVerificationReport {
    pub payload_sha256: String,
    pub payload: ReportPayload,
}

/// Executes all six deterministic verification engines and embeds canonical `payload_sha256`.
pub fn build_report(mode: &str) -> FullVerificationReport {
    let exact_sbs_state_audit = run_exact_sbs_state_audit();
    let trichotomy_audit = run_trichotomy_audit();
    let phase_diagram = run_phase_diagram_audit();
    let quasi_sbs_timescales = run_quasi_sbs_timescale_audit();
    let nonamenable_scaling = run_nonamenable_scaling_audit();
    let cavity_vs_nonamenable = run_cavity_vs_nonamenable_audit();

    let all_verifications_passed = exact_sbs_state_audit.exact_sbs_checks_passed
        && trichotomy_audit.all_unitary_and_cptp
        && trichotomy_audit.all_remainder_identities_exact
        && trichotomy_audit.regime_a_unique_commutative_pointer
        && trichotomy_audit.regime_b_collective_dfs_nonabelian
        && trichotomy_audit.regime_b_su2_three_qubit_dfs_nonabelian
        && trichotomy_audit.regime_c_partial_swap_trivial_nonunital
        && phase_diagram.all_cptp_exact
        && phase_diagram.exact_ising_commutant_dim_two
        && phase_diagram.transverse_field_breaks_commutant_to_one
        && phase_diagram.anisotropy_recovers_metastable_hierarchy
        && quasi_sbs_timescales.quadratic_scaling_verified
        && quasi_sbs_timescales.two_stage_discord_collapse_verified
        && nonamenable_scaling.exact_micro_macro_holevo_checks_passed
        && nonamenable_scaling.doubly_exponential_dominance_verified
        && cavity_vs_nonamenable.all_cavities_show_revival
        && cavity_vs_nonamenable.all_global_purities_conserved
        && cavity_vs_nonamenable.nonamenable_strictly_monotone_zero_backflow;

    let payload = ReportPayload {
        crate_name: "nonamenable-sbs-pointer-selection".to_string(),
        mode: mode.to_string(),
        deterministic_zero_prng: true,
        exact_sbs_state_audit,
        trichotomy_audit,
        phase_diagram,
        quasi_sbs_timescales,
        nonamenable_scaling,
        cavity_vs_nonamenable,
        all_verifications_passed,
    };

    let canonical = to_pretty_json_deterministic(&payload).expect("canonical JSON serialization");
    let mut hasher = Sha256::new();
    hasher.update(canonical.as_bytes());
    let digest = hasher.finalize();
    let payload_sha256 = digest
        .iter()
        .map(|b| format!("{:02x}", b))
        .collect::<String>();

    FullVerificationReport {
        payload_sha256,
        payload,
    }
}

/// CLI entry point supporting `--mode smoke|full`, `--smoke`, `--full`, and `--out <path>`.
pub fn run_cli() {
    let args = RunArgs::parse();
    let mode = if args.is_smoke(false) { "smoke" } else { "full" };
    let report = build_report(mode);
    let json = to_pretty_json_deterministic(&report).expect("serialize FullVerificationReport");

    if let Some(out) = args.out {
        let path = PathBuf::from(&out);
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create output directory");
            }
        }
        fs::write(&path, &json).expect("write results JSON");
    } else {
        print!("{}", json);
    }

    assert!(
        report.payload.all_verifications_passed,
        "one or more nonamenable-sbs-pointer-selection verification checks failed"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::models::{
        binary_pure_holevo_bits, deterministic_test_operator, two_body_spin_hamiltonian,
        verify_exact_macro_fragment_holevo_against_density_matrix,
    };
    use crate::quantum::{
        analyze_kraus_commutant, apply_heisenberg_dual, c, channel_eigenvalue_moduli, cptp_defect,
        expm_neg_i_hermitian, frobenius_norm, heisenberg_remainder_identity_error,
        kraus_from_unitary_mixed, kraus_from_unitary_pure, orthonormal_hermitian_basis, pauli_z,
        trace, unitality_defect,
    };

    #[test]
    fn orthonormal_hermitian_basis_satisfies_trace_orthonormality() {
        for d in [2usize, 3, 4] {
            let basis = orthonormal_hermitian_basis(d);
            assert_eq!(basis.len(), d * d);
            for (i, bi) in basis.iter().enumerate() {
                assert!(frobenius_norm(&(bi - bi.adjoint())) < 1e-14);
                for (j, bj) in basis.iter().enumerate() {
                    let expected = if i == j { 1.0 } else { 0.0 };
                    let inner = trace(&(bi * bj));
                    assert!((inner.re - expected).abs() < 1e-13);
                    assert!(inner.im.abs() < 1e-13);
                }
            }
        }
    }

    #[test]
    fn exact_nonunital_cptp_heisenberg_remainder_identity_holds_globally() {
        // Test on a genuinely non-unital amplitude-damping-like Hamiltonian collision
        let h = two_body_spin_hamiltonian(0.8, 0.8, 0.5, 0.35);
        let u = expm_neg_i_hermitian(&h, 0.75);
        let e0 = [c(1.0, 0.0), c(0.0, 0.0)];
        let kraus = kraus_from_unitary_pure(&u, 2, 2, &e0);
        assert!(cptp_defect(&kraus) < 1e-13);
        assert!(unitality_defect(&kraus) > 1e-3, "channel must be genuinely non-unital");
        for seed in 0..8 {
            let a = deterministic_test_operator(2, seed);
            let err = heisenberg_remainder_identity_error(&kraus, &a);
            assert!(err < 1e-13, "remainder identity error too large: {}", err);
        }
    }

    #[test]
    fn exact_sbs_luders_invariance_zero_discord_and_purity_deficit() {
        let audit = run_exact_sbs_state_audit();
        assert!(audit.exact_sbs_checks_passed);
        assert!(audit.luders_single_fragment_defect < 1e-14);
        assert!(audit.luders_two_fragment_defect < 1e-14);
        assert!(audit.bipartite_quantum_discord_bits < 1e-12);
        assert!((audit.sbs_purity - 0.58).abs() < 1e-14);
        assert!((audit.purity_deficit_upper_bound - 0.58).abs() < 1e-14);
    }

    #[test]
    fn three_regime_trichotomy_and_su2_three_qubit_dfs_verified() {
        let report = run_trichotomy_audit();
        assert!(report.all_unitary_and_cptp);
        assert!(report.all_remainder_identities_exact);
        assert!(report.regime_a_unique_commutative_pointer);
        assert!(report.regime_b_collective_dfs_nonabelian);
        assert!(report.regime_b_su2_three_qubit_dfs_nonabelian);
        assert!(report.regime_c_partial_swap_trivial_nonunital);

        // Verify exact fixed-point property for Z under Witness A
        let u_a = crate::quantum::kron(&crate::quantum::eye(2), &crate::quantum::eye(2))
            * c(0.6, 0.0)
            - crate::quantum::kron(&pauli_z(), &crate::quantum::pauli_x()) * c(0.0, 0.8);
        let k_a = kraus_from_unitary_pure(&u_a, 2, 2, &[c(1.0, 0.0), c(0.0, 0.0)]);
        let phi_z = apply_heisenberg_dual(&k_a, &pauli_z());
        assert!(frobenius_norm(&(&phi_z - &pauli_z())) < 1e-14);
    }

    #[test]
    fn two_body_hamiltonian_phase_diagram_and_metastable_timescales() {
        let pd = run_phase_diagram_audit();
        assert!(pd.all_cptp_exact);
        assert!(pd.exact_ising_commutant_dim_two);
        assert!(pd.transverse_field_breaks_commutant_to_one);
        assert!(pd.anisotropy_recovers_metastable_hierarchy);

        // Check mixed-ancilla Ising channel is unital and also selects dim 2 commutative pointer
        let h_ising = two_body_spin_hamiltonian(0.0, 0.0, 1.0, 0.0);
        let u_ising = expm_neg_i_hermitian(&h_ising, 0.6);
        let k_mixed = kraus_from_unitary_mixed(&u_ising, 2, 2);
        assert!(unitality_defect(&k_mixed) < 1e-13);
        let comm = analyze_kraus_commutant(&k_mixed, 1e-10);
        assert_eq!(comm.dimension, 2);
        assert!(comm.is_commutative);
        let mods = channel_eigenvalue_moduli(&k_mixed);
        assert!((mods[0] - 1.0).abs() < 1e-12);
        assert!((mods[1] - 1.0).abs() < 1e-12);
        assert!((mods[2] - (1.2_f64).cos().abs()).abs() < 1e-12);

        let qs = run_quasi_sbs_timescale_audit();
        assert!(qs.quadratic_scaling_verified);
        assert!(qs.two_stage_discord_collapse_verified);
    }

    #[test]
    fn macro_fragment_holevo_and_nonamenable_scaling_verified() {
        assert!(verify_exact_macro_fragment_holevo_against_density_matrix());
        assert!((binary_pure_holevo_bits(0.5, 0.5, 0.0) - 1.0).abs() < 1e-14);
        assert!(binary_pure_holevo_bits(0.5, 0.5, 1.0).abs() < 1e-14);

        let scaling = run_nonamenable_scaling_audit();
        assert!(scaling.exact_micro_macro_holevo_checks_passed);
        assert!(scaling.doubly_exponential_dominance_verified);
    }

    #[test]
    fn amenable_cavity_revival_contrasts_with_nonamenable_monotone_decay() {
        let report = run_cavity_vs_nonamenable_audit();
        assert!(report.all_cavities_show_revival);
        assert!(report.all_global_purities_conserved);
        assert!(report.nonamenable_strictly_monotone_zero_backflow);
        let cav_2d = report
            .amenable_cavities
            .iter()
            .find(|c| c.geometry == "amenable_2d_grid_2x3")
            .expect("2D 2x3 cavity summary");
        assert!((cav_2d.time_of_max_revival - 18.75).abs() < 1e-12);
        assert!((cav_2d.max_revival_coherence - 0.393625).abs() < 1e-5);
        assert!((cav_2d.system_entropy_at_max_revival - 0.488883).abs() < 1e-5);
    }

    #[test]
    fn exact_m8_sequential_collision_and_pole_free_discord_match_koashi_winter() {
        use crate::models::exact_macro_fragment_povm_discord_bits;
        use crate::quantum::{
            apply_channel, koashi_winter_povm_discord_from_purification_bits, kron,
            pure_density_matrix, quantum_discord_qubit_fragment_bits,
            quantum_discord_qubit_system_bits,
        };

        let qs = run_quasi_sbs_timescale_audit();
        assert!(qs.quadratic_scaling_verified);
        assert!(qs.two_stage_discord_collapse_verified);

        // C1 verification: exact m = 8 sequential collisions under U(h_x)
        let row_000 = &qs.rows[0];
        let row_002 = &qs.rows[1];
        let row_005 = &qs.rows[2];
        let row_010 = &qs.rows[3];
        let row_050 = &qs.rows[6];
        assert!((row_000.fragment_side_povm_discord_macro_m8_at_n10 - 1.345e-4).abs() < 5e-6);
        assert!((row_002.fragment_side_povm_discord_macro_m8_at_n10 - 2.129e-2).abs() < 2e-4);
        assert!((row_005.fragment_side_povm_discord_macro_m8_at_n10 - 9.955e-2).abs() < 5e-4);
        assert!((row_050.fragment_side_povm_discord_macro_m8_at_n10 - 0.9845).abs() < 2e-3);

        // C2 verification: pole-adjacent projective minima agree with exact Koashi-Winter on rank-2 states
        assert!((row_002.system_side_discord_at_n10 - 4.7727e-4).abs() < 2e-6);
        assert!((row_010.system_side_discord_at_n10 - 8.89e-3).abs() < 5e-5);

        // Direct cross-check on rank-2 single-collision bipartite state ρ_{S E_10} at h_x = 0.02:
        // exact m = 1 Koashi-Winter POVM discord D_POVM(S | E_10) must match projective D(S | E_10)!
        let tau = 0.5;
        let inv_s2 = 1.0 / 2.0_f64.sqrt();
        let plus_ket = [c(inv_s2, 0.0), c(inv_s2, 0.0)];
        let rho_e0 = pure_density_matrix(&plus_ket);
        let h = two_body_spin_hamiltonian(0.0, 0.0, 1.0, 0.02);
        let u = expm_neg_i_hermitian(&h, tau);
        let kraus = kraus_from_unitary_pure(&u, 2, 2, &plus_ket);
        let mut rho_s = pure_density_matrix(&[c(0.8_f64.sqrt(), 0.0), c(0.2_f64.sqrt(), 0.0)]);
        for _ in 0..9 {
            rho_s = apply_channel(&kraus, &rho_s);
        }
        let rho_se = &u * kron(&rho_s, &rho_e0) * u.adjoint();
        let (_, _, d_proj_f) = quantum_discord_qubit_fragment_bits(&rho_se, 2);
        let (d_kw_f, err_m1) = exact_macro_fragment_povm_discord_bits(&rho_s, &u, &plus_ket, 1, &kraus);
        assert!(err_m1 < 1e-13);
        assert!(
            (d_proj_f - d_kw_f).abs() < 1e-9,
            "single-spin projective discord ({}) vs exact Koashi-Winter ({}) mismatch",
            d_proj_f,
            d_kw_f
        );

        // Also cross-check system-side projective discord D(E_10 | S) against Koashi-Winter by tracing S
        // out of the rank-2 purification |Ψ_{S R E_10}⟩: D_POVM(E_10 | S) = S(ρ_{E R}) - S(ρ_R) + E_f(ρ_{E R}).
        let herm = (&rho_s + rho_s.adjoint()) * c(0.5, 0.0);
        let eig = herm.symmetric_eigen();
        let mut rho_er = crate::quantum::CMat::zeros(4, 4);
        let mut psi_branches = Vec::new();
        for r in 0..2 {
            let v = [eig.eigenvectors[(0, r)], eig.eigenvectors[(1, r)]];
            let in_vec = nalgebra::DVector::from_column_slice(&[
                v[0] * plus_ket[0],
                v[0] * plus_ket[1],
                v[1] * plus_ket[0],
                v[1] * plus_ket[1],
            ]);
            psi_branches.push(&u * in_vec);
        }
        for e1 in 0..2 {
            for r1 in 0..2 {
                let w1 = eig.eigenvalues[r1].max(0.0).sqrt();
                for e2 in 0..2 {
                    for r2 in 0..2 {
                        let w2 = eig.eigenvalues[r2].max(0.0).sqrt();
                        let mut acc = c(0.0, 0.0);
                        for s in 0..2 {
                            acc += psi_branches[r1][2 * s + e1] * psi_branches[r2][2 * s + e2].conj();
                        }
                        rho_er[(2 * e1 + r1, 2 * e2 + r2)] = acc * c(w1 * w2, 0.0);
                    }
                }
            }
        }
        let d_kw_s = koashi_winter_povm_discord_from_purification_bits(&rho_er);
        let (_, _, d_proj_s) = quantum_discord_qubit_system_bits(&rho_se, 2);
        assert!(
            (d_proj_s - d_kw_s).abs() < 1e-9,
            "pole-adjacent projective D(E_10|S) ({}) vs exact Koashi-Winter ({}) mismatch",
            d_proj_s,
            d_kw_s
        );
    }

    #[test]
    fn full_report_passes_and_payload_sha256_is_deterministic() {
        let r1 = build_report("full");
        let r2 = build_report("full");
        assert!(r1.payload.all_verifications_passed);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        assert_eq!(r1.payload_sha256.len(), 64);
    }
}
