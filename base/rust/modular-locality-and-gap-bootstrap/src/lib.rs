#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact numerical and rational verifier for weighted/parabolic `O(1 / n^2)` frustration-free gap
//! bootstrapping, Nachtergaele martingale spectral-gap overlaps, non-frustration-free frustration
//! obstructions, real-time Lieb-Robinson and Hastings spectral-filter localization, non-commuting
//! modular first law, joint `(body weight k, boundary distance r)` modular decomposition, and
//! tripartite conditional mutual information `I(A:C|B)` additivity bounds.

pub mod gap_bootstrap;
pub mod lieb_robinson;
pub mod modular_locality;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use gap_bootstrap::{run_gap_bootstrap_audit, GapBootstrapReport};
use lieb_robinson::{run_lieb_robinson_hastings_audit, LiebRobinsonHastingsReport};
use modular_locality::{run_modular_locality_audit, ModularLocalityReport};
use serde::Serialize;
use std::fs;

/// Top-level deterministic verification report serialized to `results.json`.
#[derive(Debug, Clone, Serialize)]
pub struct FullVerificationReport {
    pub crate_name: String,
    pub mode: String,
    pub gap_bootstrap: GapBootstrapReport,
    pub lieb_robinson_hastings: LiebRobinsonHastingsReport,
    pub modular_locality: ModularLocalityReport,
    pub all_verifications_passed: bool,
}

/// Runs the complete deterministic verification suite across all three engines.
pub fn run_full_verification(mode: &str) -> FullVerificationReport {
    let gap_bootstrap = run_gap_bootstrap_audit();
    let lieb_robinson_hastings = run_lieb_robinson_hastings_audit();
    let modular_locality = run_modular_locality_audit();

    let all_verifications_passed = gap_bootstrap.separation_witness_found
        && gap_bootstrap
            .parabolic_identities
            .iter()
            .all(|p| p.strict_autocorr_dominance)
        && gap_bootstrap
            .martingale_aklt
            .iter()
            .all(|m| m.commutator_norm_g1_g0 < 1e-12 && m.ground_proj_err_g1_g2 < 1e-12)
        && gap_bootstrap.martingale_aklt.iter().any(|m| m.certifies_gap)
        && gap_bootstrap
            .martingale_majumdar_ghosh
            .iter()
            .all(|m| m.commutator_norm_g1_g0 < 1e-12 && m.ground_proj_err_g1_g2 < 1e-12)
        && gap_bootstrap
            .martingale_majumdar_ghosh
            .iter()
            .any(|m| m.certifies_gap)
        && gap_bootstrap
            .heisenberg_frustration_defect
            .iter()
            .all(|f| f.anderson_holds && (f.ring_length < 6 || f.delta_frust > 0.01))
        && gap_bootstrap.weyl_stability.iter().all(|w| w.bound_holds)
        && lieb_robinson_hastings.chain_lightcone_decay_verified
        && lieb_robinson_hastings.d4_o6_distance_hierarchy_verified
        && lieb_robinson_hastings.hastings_decay_verified
        && lieb_robinson_hastings.hastings_gap_sharpening_verified
        && modular_locality.first_law_all_verified
        && modular_locality
            .modular_decompositions
            .iter()
            .all(|r| r.min_eigenvalue_rho_a > 1e-10)
        && modular_locality.qutrit_scrambling_wall.min_eigenvalue_rho_a > 1e-10
        && modular_locality.qutrit_scrambling_wall.exceeds_scrambling_floor
        && modular_locality
            .tripartite_cmi
            .iter()
            .all(|r| r.min_eig_all_marginals > 1e-10)
        && modular_locality.cmi_identities_all_verified
        && modular_locality.thermal_cmi_decay_verified
        && modular_locality.gapped_cmi_decay_verified
        && modular_locality.scrambled_cmi_wall_verified;

    FullVerificationReport {
        crate_name: "modular-locality-and-gap-bootstrap".to_string(),
        mode: mode.to_string(),
        gap_bootstrap,
        lieb_robinson_hastings,
        modular_locality,
        all_verifications_passed,
    }
}

/// CLI entry point supporting `--mode smoke|full`, `--smoke`, `--full`, and `--out <path>`.
pub fn run_cli() {
    let args = RunArgs::parse();
    let mode = if args.is_smoke(false) { "smoke" } else { "full" };
    let report = run_full_verification(mode);
    let json = to_pretty_json_deterministic(&report).expect("deterministic JSON serialization");
    if let Some(out_path) = args.out {
        fs::write(&out_path, &json).expect("failed to write results JSON");
    } else {
        print!("{}", json);
    }
    assert!(
        report.all_verifications_passed,
        "one or more verification checks failed"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gap_bootstrap::{
        audit_heisenberg_frustration_defect, audit_martingale_aklt,
        audit_martingale_majumdar_ghosh, audit_parabolic_weights_exact, audit_weyl_stability,
        evaluate_spin1_projector_bootstrap, majumdar_ghosh_projector,
        spin1_anisotropic_aklt_projector, spin1_heisenberg_bond_shifted,
    };
    use crate::lieb_robinson::{d4_k4_edges, d4_o6_edges, run_lieb_robinson_hastings_audit};
    use crate::modular_locality::{
        audit_modular_decompositions, audit_noncommuting_first_law, audit_qutrit_scrambling_wall,
        audit_tripartite_cmi,
    };

    #[test]
    fn parabolic_rational_identities_and_strict_dominance() {
        for n in 2..=12 {
            let a = audit_parabolic_weights_exact(n);
            assert!(a.strict_autocorr_dominance);
            assert!(a.peak_threshold < a.uniform_threshold);
            if n >= 3 {
                assert!(a.mean_threshold < a.uniform_threshold);
            } else {
                assert!((a.mean_threshold - a.uniform_threshold).abs() < 1e-15);
            }
        }
    }

    #[test]
    fn spin1_projectors_and_heisenberg_spectra_exact() {
        for &a in &[0.7, 1.0, 1.8, 2.2] {
            let h = spin1_anisotropic_aklt_projector(a);
            let eigs = base::linalg::symmetric_eigenvalues(9, &h);
            let zeros = eigs.iter().filter(|&&e| e.abs() < 1e-12).count();
            let ones = eigs.iter().filter(|&&e| (e - 1.0).abs() < 1e-12).count();
            assert_eq!(zeros, 4);
            assert_eq!(ones, 5);
        }
        let hb = spin1_heisenberg_bond_shifted();
        let eigs_hb = base::linalg::symmetric_eigenvalues(9, &hb);
        assert!((eigs_hb[0] - 0.0).abs() < 1e-12);
        assert!((eigs_hb[1] - 1.0).abs() < 1e-12);
        assert!((eigs_hb[4] - 3.0).abs() < 1e-12);

        let mg = majumdar_ghosh_projector();
        let eigs_mg = base::linalg::symmetric_eigenvalues(8, &mg);
        assert_eq!(eigs_mg.iter().filter(|&&e| e.abs() < 1e-12).count(), 4);
        assert_eq!(
            eigs_mg.iter().filter(|&&e| (e - 1.0).abs() < 1e-12).count(),
            4
        );
    }

    #[test]
    fn aklt_and_deformed_parabolic_vs_uniform_separation() {
        let p2 = evaluate_spin1_projector_bootstrap(1.0, 2);
        let p3 = evaluate_spin1_projector_bootstrap(1.0, 3);
        let p6 = evaluate_spin1_projector_bootstrap(1.0, 6);
        // At n = 2 isotropic AKLT, uniform Knabe gives 0 (tie), while n = 3..6 certify > 0.
        assert!(p2.uniform_gap > 0.45);
        assert!(p3.uniform_certifies_gap);
        assert!(p3.parabolic_peak_certifies_gap);
        assert!(p6.parabolic_peak_gap_lower_bound > 0.15);

        // Exhibit concrete deformed frustration-free witness where uniform Knabe fails while parabolic succeeds.
        let mut found = false;
        for &a in &[1.6, 1.8, 2.0, 2.2] {
            for n in [4usize, 5, 6] {
                let pt = evaluate_spin1_projector_bootstrap(a, n);
                if !pt.uniform_certifies_gap && pt.parabolic_peak_certifies_gap {
                    found = true;
                }
            }
        }
        assert!(
            found,
            "expected deformed frustration-free spin-1 chain separating parabolic from uniform Knabe"
        );
    }

    #[test]
    fn martingale_overlaps_aklt_and_majumdar_ghosh() {
        let aklt_rows: Vec<_> = [1usize, 2].into_iter().map(audit_martingale_aklt).collect();
        for row in &aklt_rows {
            assert_eq!(row.cover_multiplicity, 2);
            assert!(row.commutator_norm_g1_g0 < 1e-12);
            assert!(row.ground_proj_err_g1_g2 < 1e-12);
        }
        assert!(aklt_rows.last().unwrap().certifies_gap);
        assert!(aklt_rows.last().unwrap().epsilon < aklt_rows.first().unwrap().epsilon);

        let mg_rows: Vec<_> = [2usize, 3]
            .into_iter()
            .map(audit_martingale_majumdar_ghosh)
            .collect();
        for row in &mg_rows {
            assert_eq!(row.cover_multiplicity, 2);
            assert!(row.commutator_norm_g1_g0 < 1e-12);
            assert!(row.ground_proj_err_g1_g2 < 1e-12);
        }
        assert!(mg_rows.iter().any(|r| r.certifies_gap));
    }

    #[test]
    fn heisenberg_frustration_defect_and_weyl_window() {
        let f_rows = audit_heisenberg_frustration_defect();
        // L=4 embeds n in {1,2,3} (3 rows), and L=6,8 embed n in {1,2,3,4} (4 rows each), giving 11 rows total.
        assert_eq!(f_rows.len(), 11);
        for r in &f_rows {
            assert!(r.anderson_holds);
            if r.ring_length == 4 && r.block_bonds == 2 {
                // Exact bipartite K_{2,2} saturation: E_0(H_4)/4 = 0.5 = E_0(2)/2.
                assert!(r.delta_frust.abs() < 1e-12);
            } else {
                assert!(
                    r.delta_frust > 0.01,
                    "expected strictly positive frustration defect on L={} n={} (got {})",
                    r.ring_length,
                    r.block_bonds,
                    r.delta_frust
                );
                assert!(r.shifted_bound_crossover_l.is_some());
            }
        }
        let w_rows = audit_weyl_stability();
        assert!(w_rows.iter().all(|w| w.bound_holds));
        assert!(w_rows[0].weyl_lower_bound > 0.0);
    }

    #[test]
    fn d4_clusters_and_lieb_robinson_hastings() {
        let (n4, e4, _) = d4_k4_edges();
        let (n6, e6, _) = d4_o6_edges();
        assert_eq!((n4, e4.len()), (4, 6));
        assert_eq!((n6, e6.len()), (6, 12));

        let rep = run_lieb_robinson_hastings_audit();
        assert!(rep.chain_lightcone_decay_verified);
        assert!(rep.d4_o6_distance_hierarchy_verified);
        assert!(rep.hastings_decay_verified);
        assert!(rep.hastings_gap_sharpening_verified);
    }

    #[test]
    fn noncommuting_klein_umegaki_modular_first_law_exact() {
        let rows = audit_noncommuting_first_law();
        assert!(rows.iter().any(|r| r.commutator_frob_norm > 0.05));
        for r in &rows {
            assert!(
                r.first_law_abs_error < 1e-13,
                "first law err {} at dim={} eps={}",
                r.first_law_abs_error,
                r.dim,
                r.epsilon
            );
            assert!(
                r.frob_overlap_abs_error < 1e-13,
                "frob overlap err {}",
                r.frob_overlap_abs_error
            );
            assert!(r.quadratic_bound_holds);
        }
    }

    #[test]
    fn gibbs_boundary_concentration_and_qutrit_scrambling_wall() {
        let decomps = audit_modular_decompositions();
        assert!(decomps.iter().all(|r| r.min_eigenvalue_rho_a > 1e-10));
        // High-temperature Gibbs DeltaK_A on L=8 (beta=0.2) must be overwhelmingly boundary-concentrated (r=0).
        let l8_b02 = decomps
            .iter()
            .find(|r| {
                r.system == "chain_L8_A4" && r.regime == "gibbs_beta_0.2" && r.operator == "DeltaK_A"
            })
            .unwrap();
        assert!(
            l8_b02.boundary_r0_weight > 0.90,
            "expected high-T DeltaK_A concentrated at boundary r=0, got {}",
            l8_b02.boundary_r0_weight
        );
        // O_6 A=5 has both r=0 boundary and r=1 interior, and DeltaK_A at beta=0.2 must concentrate on r=0.
        let o6_b02 = decomps
            .iter()
            .find(|r| {
                r.system == "D4_O6_A5" && r.regime == "gibbs_beta_0.2" && r.operator == "DeltaK_A"
            })
            .unwrap();
        assert!(o6_b02.boundary_r0_weight > 0.90);

        let qutrit = audit_qutrit_scrambling_wall();
        assert_eq!(qutrit.dim_total, 729);
        assert_eq!(qutrit.dim_sub, 27);
        assert!((qutrit.haar_combinatorial_w3 - 512.0 / 728.0).abs() < 1e-15);
        assert!(qutrit.exceeds_scrambling_floor);
        assert!(
            (qutrit.w1_squared_fraction + qutrit.w2_squared_fraction + qutrit.w3_squared_fraction
                - 1.0)
                .abs()
                < 1e-10
        );
    }

    #[test]
    fn tripartite_cmi_identity_and_regime_separation() {
        let rows = audit_tripartite_cmi();
        assert_eq!(rows.len(), 12);
        for r in &rows {
            assert!(
                r.min_eig_all_marginals > 1e-10,
                "non-positive marginal on {} |B|={}: {:e}",
                r.regime,
                r.buffer_width,
                r.min_eig_all_marginals
            );
            assert!(
                r.identity_abs_error < 1e-13,
                "CMI identity err {} on {} |B|={}",
                r.identity_abs_error,
                r.regime,
                r.buffer_width
            );
            assert!(r.op_norm_bound_holds);
        }
        let get = |reg: &str, bw: usize| {
            rows.iter()
                .find(|r| r.regime == reg && r.buffer_width == bw)
                .unwrap()
                .cmi_i_acb
        };
        assert!(get("thermal_beta_0.5", 3) < 0.1 * get("thermal_beta_0.5", 1));
        assert!(get("gapped_g2.5_beta_0.6", 3) < 0.25 * get("gapped_g2.5_beta_0.6", 1));
        assert!(get("scrambled_circuit_L8", 3) > 0.5);
    }

    #[test]
    fn full_verification_pipeline_passes_and_serializes() {
        let report = run_full_verification("full");
        assert!(report.all_verifications_passed);
        let json = to_pretty_json_deterministic(&report).unwrap();
        assert!(!json.contains(": -0.0,") && !json.contains(": -0.0\n"));
        assert!(!json.contains(concat!("/", "Users", "/")));
    }
}
