#![forbid(unsafe_code)]
#![deny(warnings)]

//! Discrete-time dynamical Quantum-Link Quantum Cellular Automata (QL-QCAs) on the
//! four-dimensional `D_4` root lattice: zero-link freeze obstruction and minimal
//! spin-1/2 lifting, optimal 8-layer edge-disjoint `D_4` triangular-plaquette
//! partition, 5-state `SO(5)` `SU(2)` odd-plaquette Hermiticity and chromoelectric
//! backreaction, strict causal light cone, area-law confinement and string breaking,
//! self-confined flux-tube Bell channeling past Eberhard and CHSH thresholds, and
//! exact Floquet quasi-energy gaps with zone-folding collapse.
//!
//! Strictly deterministic (`zero PRNG`), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

pub mod algebra;
pub mod confinement;
pub mod d4_partition;
pub mod flux_tube_bell;
pub mod su2_so5;
pub mod zero_link;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::confinement::{run_confinement_audit, ConfinementAudit};
use crate::d4_partition::{run_d4_partition_audit, D4PartitionAudit};
use crate::flux_tube_bell::{run_flux_tube_bell_audit, FluxTubeBellAudit};
use crate::su2_so5::{run_su2_so5_audit, Su2So5Audit};
use crate::zero_link::{run_zero_link_audit, ZeroLinkAudit};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub zero_link: ZeroLinkAudit,
    pub d4_partition: D4PartitionAudit,
    pub su2_so5: Su2So5Audit,
    pub confinement: ConfinementAudit,
    pub flux_tube_bell: FluxTubeBellAudit,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let payload = AuditPayload {
        crate_name: "d4-dynamical-qca-gauge-confinement".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        zero_link: run_zero_link_audit(),
        d4_partition: run_d4_partition_audit(),
        su2_so5: run_su2_so5_audit(),
        confinement: run_confinement_audit(),
        flux_tube_bell: run_flux_tube_bell_audit(),
    };
    let payload_json =
        to_pretty_json_deterministic(&payload).expect("payload serializes deterministically");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    AuditEnvelope {
        payload,
        payload_sha256,
    }
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let smoke = args.is_smoke(false);
    let envelope = run_full_audit(smoke);
    let json = to_pretty_json_deterministic(&envelope).expect("envelope serializes");
    if let Some(out_path) = args.out {
        if let Some(parent) = Path::new(&out_path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create parent directory");
            }
        }
        fs::write(&out_path, &json).expect("write results.json");
        eprintln!(
            "wrote {} (mode={}, payload_sha256={})",
            out_path, envelope.payload.mode, envelope.payload_sha256
        );
    } else {
        print!("{json}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_zero_link_minimal_lifting_and_bare_hopping_negative_control() {
        let z = run_zero_link_audit();
        assert_eq!(z.hilbert_dim, 8);
        assert!(z.max_unitarity_err < 1e-14);
        assert!(z.max_gauss_comm_err < 1e-14);
        assert!(z.min_bare_hopping_violation > 0.5);
        for s in &z.samples {
            assert!(s.transfer_prob_abs_err < 1e-14);
            assert!((s.bare_hopping_g0_comm_frob - s.bare_hopping_g0_comm_analytic).abs() < 1e-13);
        }
    }

    #[test]
    fn test_d4_optimal_24_edge_and_8_layer_plaquette_partition() {
        let d = run_d4_partition_audit();
        assert_eq!(d.total_roots, 24);
        assert_eq!(d.positive_roots, 12);
        assert_eq!(d.triangles_touching_origin, 96);
        assert_eq!(d.canonical_triangles_per_site, 32);
        assert_eq!(d.positive_root_incidences, [8; 12]);
        assert_eq!(d.edge_chromatic_index, 24);
        assert_eq!(d.optimal_plaquette_layers, 8);
        assert_eq!(d.pure_gauge_qca_depth, 9);
        assert_eq!(d.gauge_plus_matter_qca_depth, 34);
        assert_eq!(d.torus_4x4x4x4_vertices, 128);
        assert_eq!(d.torus_4x4x4x4_edges, 1536);
        assert_eq!(d.torus_4x4x4x4_triangles, 4096);
        assert!(d.torus_edge_matching_valid);
        assert_eq!(d.torus_triangle_conflict_degree_min, 21);
        assert_eq!(d.torus_triangle_conflict_degree_max, 21);
        assert!(d.torus_8_layer_edge_disjoint_valid);
        assert_eq!(d.plaquette_layers.len(), 8);
        for layer in &d.plaquette_layers {
            assert!(layer.covers_all_12_positive_roots);
        }
    }

    #[test]
    fn test_su2_so5_link_algebra_odd_plaquette_dichotomy_and_floquet_gap() {
        let s = run_su2_so5_audit();
        assert_eq!(s.link_dim, 5);
        assert!(s.link_cov_err_left < 1e-14);
        assert!(s.link_cov_err_right < 1e-14);
        assert!(s.link_lie_algebra_err < 1e-14);
        assert!(s.link_lr_comm_err < 1e-14);
        assert!((s.link_casimir_eigenvalues[0] - 0.0).abs() < 1e-14);
        for &ev in &s.link_casimir_eigenvalues[1..] {
            assert!((ev - 0.75).abs() < 1e-14);
        }

        // Odd-plaquette Hermiticity dichotomy: real pairing vanishes on 3-link triangle, non-zero on 4-link square.
        assert!(s.unphased_real_tri_hermitian_sum_frob < 1e-14);
        assert!((s.unphased_real_tri_antihermitian_diff_frob - 16.0).abs() < 1e-13);
        assert!(s.unphased_real_square_hermitian_vac_norm > 5.0);
        // Canonical i-phasing makes P_tri strictly Hermitian.
        assert!(s.phased_tri_hermiticity_err_frob < 1e-14);
        assert!((s.phased_tri_hermitian_sum_frob - 16.0).abs() < 1e-13);

        assert_eq!(s.tri_hilbert_dim, 125);
        assert_eq!(s.tri_gauge_invariant_dim, 2);
        assert!((s.tri_plaquette_vac_norm - s.tri_plaquette_vac_norm_analytic).abs() < 1e-13);
        assert!((s.tri_loop_electric_casimir - 2.25).abs() < 1e-13);
        assert!((s.tri_hamiltonian_gap_g2_2_k_07 - s.tri_hamiltonian_gap_analytic).abs() < 1e-13);

        // Exact Gauss law & Floquet S^1 quasi-energy gap across all dt, plus zone-folding collapse at dt*.
        for row in &s.tri_floquet_steps {
            assert!(row.unitarity_frob_err < 5e-13);
            assert!(row.max_gauss_comm_frob < 3.0e-14);
            assert!(row.floquet_gap_abs_err < 1e-13);
        }
        assert!(s.tri_zone_folding_kappa0_gap < 1e-13);
        assert!(s.tri_glueball_peak_loop_prob > 0.75);
    }

    #[test]
    fn test_su2_diamond_and_dynamical_matter_backreaction() {
        let s = run_su2_so5_audit();
        assert_eq!(s.diamond_hilbert_dim, 3125);
        assert_eq!(s.diamond_gauge_invariant_dim, 4);
        assert!(s.diamond_max_gauss_residual < 1e-14);
        for row in &s.diamond_gaps {
            assert!(row.two_triangle_gap > row.bare_casimir_gap);
        }

        // 80-state dynamical matter + link backreaction vs bare-hopping negative control.
        assert_eq!(s.matter_hilbert_dim, 80);
        assert!(s.matter_unitarity_frob_err < 1e-13);
        assert!(s.matter_max_gauss_comm_frob < 1e-14);
        assert!(s.matter_bare_hopping_neg_control_frob > 0.85);
        assert!(s.matter_init_gauss_residual < 1e-14);
        assert!(s.matter_peak_link_casimir > 0.48);
        assert!(s.matter_peak_target_occupation > 1.75);
    }

    #[test]
    fn test_confinement_area_law_and_string_breaking_crossover() {
        let c = run_confinement_audit();
        assert_eq!(c.string_breaking_full_dim, 162);
        assert_eq!(c.string_breaking_gi_dim, 5);
        assert!(c.string_breaking_full_unitarity_err < 1e-13);
        assert!(c.string_breaking_full_max_gauss_comm_frob < 1e-14);

        let confined = c
            .wilson_regimes
            .iter()
            .find(|r| r.label == "confined_strong")
            .unwrap();
        let weak = c
            .wilson_regimes
            .iter()
            .find(|r| r.label == "weak_coupling_neg_control")
            .unwrap();
        assert!(confined.linear_slope_sigma_fit > 1.98);
        assert!(weak.linear_slope_sigma_fit < 0.25);

        let m_heavy = c
            .string_breaking_crossover
            .iter()
            .find(|r| (r.mass - 3.0).abs() < 1e-9)
            .unwrap();
        let m_broken = c
            .string_breaking_crossover
            .iter()
            .find(|r| (r.mass - 1.0).abs() < 1e-9)
            .unwrap();
        assert!(m_heavy.gs_e_mid > 0.99);
        assert!(m_broken.gs_e_mid < 0.20);
        assert!(m_broken.gs_n_pair > 1.0);
    }

    #[test]
    fn test_light_cone_and_self_confined_flux_tube_bell_vs_negative_controls() {
        let f = run_flux_tube_bell_audit();
        // Zero-leakage strict causal light cone outside cone.
        for row in &f.light_cone_steps {
            assert!(row.max_outside_cone_norm < 1e-13);
        }
        // Exact rational Eberhard identity matches direct quantum projectors to machine precision.
        for row in &f.eberhard_rational_checks {
            assert!(row.formula_abs_err < 1e-15);
            if row.eta > 2.0 / 3.0 + 1e-9 {
                assert!(row.ch_rational_formula > 0.0);
            }
        }
        // Bare 24-port D_4 negative control fails Bell violation.
        assert!(f.bare_d4_negative_control.eta_1_over_24 < f.bare_d4_negative_control.eta_1_over_16);
        assert!(f.bare_d4_negative_control.garg_mermin_s_at_1_over_24 < 2.0);
        assert_eq!(f.bare_d4_negative_control.eberhard_ch_at_1_over_24, 0.0);

        // 4D D_4 (z_perp = 22) deconfined fails, g^2/J = 35 beats Eberhard, g^2/J >= 50 beats CHSH!
        let d4_0 = f.lattice_4d_d4_rows.iter().find(|r| r.g2_over_j == 0.0).unwrap();
        let d4_35 = f.lattice_4d_d4_rows.iter().find(|r| (r.g2_over_j - 35.0).abs() < 1e-9).unwrap();
        let d4_50 = f.lattice_4d_d4_rows.iter().find(|r| (r.g2_over_j - 50.0).abs() < 1e-9).unwrap();
        let d4_120 = f.lattice_4d_d4_rows.iter().find(|r| (r.g2_over_j - 120.0).abs() < 1e-9).unwrap();
        assert!(!d4_0.beats_eberhard && !d4_0.beats_garg_mermin_chsh);
        assert!(d4_35.beats_eberhard && d4_35.exact_min_eta >= d4_35.analytic_star_bound - 1e-12);
        assert!(d4_50.beats_eberhard && d4_50.beats_garg_mermin_chsh && d4_50.garg_mermin_s > 2.20);
        assert!(d4_120.garg_mermin_s > 2.69);
    }

    #[test]
    fn test_deterministic_payload_sha256_repeatability() {
        let a = run_full_audit(false);
        let b = run_full_audit(false);
        assert_eq!(a.payload_sha256, b.payload_sha256);
        assert_eq!(a.payload_sha256.len(), 64);
    }
}
