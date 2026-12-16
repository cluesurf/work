#![forbid(unsafe_code)]
#![deny(warnings)]

//! Non-Abelian `SU(2)` Curved `{3,4,3,4}` Many-Body Bell Survival, Dynamical String Breaking,
//! and Interacting 1-Loop `φ⁴` Convergence on Nested Horospheres:
//! 1. True non-Abelian `SO(5)` `SU(2)` gauge-matter vertex algebra & exact local Gauss law (`G_v^a = 0`)
//!    on the `800,000`-state curved 2-triangle diamond hinge (`||U† U ψ - ψ|| < 1e-14`,
//!    `||(U G_v^a - G_v^a U) ψ|| < 1e-14`, `||[P_0, P_1] ψ|| > 0`);
//! 2. LIVE non-Abelian `SU(2)` many-body curved hinge Bell survival & dynamical meson/baryon
//!    string breaking across `2m / ((3/4) g^2 L) ∈ [0.15, 3.0]` (`3,200,000` bare color-gauge-matter
//!    states projected onto exact `SU(2)`-Gauss-invariant physical subspace);
//! 3. Curved `{3,4,3,4}` hyperbolic fan vs flat `D_4` strip non-Abelian `SU(2)` (`C_2 = 3/4`) vs
//!    Abelian `U(1)` (`1/2`) string tension and transverse excitation mass gap;
//! 4. Interacting 1-loop `φ⁴` self-energy (Pauli-Villars tadpole) and 4-point bubble convergence
//!    and `O(3)` rotational isotropy on nested `{3,4,3,4}` `D_3` horospheres (`D → ∞`), plus
//!    `d = 3` super-renormalizable coupling scaling `g_eff(D) = g_0 a_D`.
//!
//! Strictly deterministic (`zero rand / PRNG`), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

pub mod interacting_horosphere_rg;
pub mod nonabelian_curved_vs_flat;
pub mod nonabelian_gauge_matter;
pub mod nonabelian_many_body_bell;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::interacting_horosphere_rg::{
    run_interacting_horosphere_audit, InteractingHorosphereAudit,
};
use crate::nonabelian_curved_vs_flat::{
    run_nonabelian_curved_vs_flat_audit, NonAbelianCurvedVsFlatAudit,
};
use crate::nonabelian_gauge_matter::{
    run_nonabelian_vertex_and_hinge_audit, NonAbelianVertexAndHingeAudit,
};
use crate::nonabelian_many_body_bell::{
    run_nonabelian_many_body_bell_audit, NonAbelianManyBodyBellAudit,
};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub nonabelian_vertex_and_hinge: NonAbelianVertexAndHingeAudit,
    pub nonabelian_many_body_bell: NonAbelianManyBodyBellAudit,
    pub nonabelian_curved_vs_flat: NonAbelianCurvedVsFlatAudit,
    pub interacting_horosphere: InteractingHorosphereAudit,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let payload = AuditPayload {
        crate_name: "curved-3434-nonabelian-bell-and-interacting-horosphere".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        nonabelian_vertex_and_hinge: run_nonabelian_vertex_and_hinge_audit(),
        nonabelian_many_body_bell: run_nonabelian_many_body_bell_audit(),
        nonabelian_curved_vs_flat: run_nonabelian_curved_vs_flat_audit(),
        interacting_horosphere: run_interacting_horosphere_audit(),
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
    fn test_pillar1_nonabelian_su2_vertex_and_800k_curved_hinge_gauss_law() {
        let a = nonabelian_gauge_matter::run_nonabelian_vertex_and_hinge_audit();
        assert_eq!(a.num_vertices, 4);
        assert_eq!(a.num_edges, 5);
        assert_eq!(a.num_triangles, 2);
        assert_eq!(a.edge_space_dim, 80);
        assert_eq!(a.bare_hinge_hilbert_dim, 800_000);
        assert!(a.edge_hop_hermiticity_err < 1e-14);
        assert!(a.edge_hop_gauss_comm_err < 1e-14);
        assert!(a.edge_hop_unitarity_err < 1e-13);
        assert!(a.edge_hop_unitary_gauss_comm_err < 1e-13);
        assert!(a.plaquette_hermiticity_err < 1e-14);
        assert!(a.singlet_initial_gauss_residual < 1e-14);
        assert!(a.nonsinglet_initial_gauss_norm > 0.2);
        assert!(a.hinge_qca_unitarity_err_singlet < 1e-14);
        assert!(a.hinge_qca_unitarity_err_nonsinglet < 1e-14);
        assert!(a.hinge_qca_gauss_comm_err_singlet < 1e-14);
        assert!(a.hinge_qca_gauss_comm_err_nonsinglet < 1e-14);
        assert!(a.plaquette_noncommutator_norm_singlet > 0.05);
        assert!(a.plaquette_noncommutator_norm_nonsinglet > 0.05);
    }

    #[test]
    fn test_pillar2_nonabelian_su2_many_body_bell_and_string_breaking() {
        let b = nonabelian_many_body_bell::run_nonabelian_many_body_bell_audit();
        assert_eq!(b.bare_color_bulk_dim, 3_200_000);
        assert!(b.su2_gauss_invariant_bulk_dim >= 50 && b.su2_gauss_invariant_bulk_dim <= 1000);
        assert!(b.max_basis_gauss_residual < 1e-14);
        assert!(b.max_basis_orthonormality_err < 1e-14);
        assert!(b.max_operator_subspace_leakage < 1e-13);
        assert!(b.phys_plaquette_noncommutator_norm > 1.0);
        assert!(b.max_norm_drift < 1e-12);
        assert!(b.max_rho_trace_err < 1e-12);

        // Confined phase (2m / (sigma_SU2 L) = 3.0): Bell CHSH survives strongly above 2.5 and GM(0.90) > 2!
        assert!(
            b.confined_benchmark.avg_horodecki_chsh > 2.5,
            "expected confined SU(2) S_H > 2.5, got {}",
            b.confined_benchmark.avg_horodecki_chsh
        );
        assert!(
            b.confined_benchmark.avg_garg_mermin_eta_90 > 2.0,
            "expected confined SU(2) S_GM(0.90) > 2.0, got {}",
            b.confined_benchmark.avg_garg_mermin_eta_90
        );
        assert!(b.confined_benchmark.avg_concurrence > 0.9);

        // Broken/screened phase (2m / (sigma_SU2 L) = 0.15): dynamical SU(2) meson/baryon pairs break the tube & kill Bell violation!
        assert!(
            b.broken_benchmark.avg_horodecki_chsh < 2.0,
            "expected broken SU(2) S_H < 2.0, got {}",
            b.broken_benchmark.avg_horodecki_chsh
        );
        assert!(
            b.broken_benchmark.meson_pair_count_avg > b.confined_benchmark.meson_pair_count_avg + 0.5
        );
        assert!(
            b.broken_benchmark.baryon_site_avg > b.confined_benchmark.baryon_site_avg + 0.5
        );
        assert!(
            (b.broken_benchmark.meson_pair_count_avg + b.broken_benchmark.baryon_site_avg
                - b.broken_benchmark.total_pair_count_avg)
                .abs()
                < 1e-12
        );
    }

    #[test]
    fn test_pillar3_nonabelian_su2_curved_vs_flat_casimir_and_gap() {
        let st = nonabelian_curved_vs_flat::run_nonabelian_curved_vs_flat_audit();
        assert!(st.l1_exact_dense_cross_check_err < 1e-13);
        assert_eq!(st.length_scan_g2.len(), 3);
        // L = 1: curved and flat match identically
        assert!(st.length_scan_g2[0].su2_gap_diff_curved_minus_flat.abs() < 1e-12);
        // L = 2, 3: negative curvature stretches outer arc and opens a strictly larger SU(2) transverse gap!
        for row in &st.length_scan_g2[1..] {
            assert!(row.outer_detour_curved > row.outer_detour_flat);
            assert!(
                row.su2_gap_diff_curved_minus_flat > 0.2,
                "L={}: expected SU(2) curved gap > flat gap + 0.2, got {}",
                row.length_l,
                row.su2_gap_diff_curved_minus_flat
            );
            assert!(row.su2_over_u1_potential_ratio_curved > 1.35);
            assert!(row.su2_over_u1_potential_ratio_flat > 1.35);
        }
        // Vacuum-subtracted SU(2) string tension is positive at all couplings and approaches 3/2 Casimir ratio!
        for row in &st.coupling_scan {
            assert!(row.sigma_curved_su2_l1_to_l3 > 0.0);
            assert!(row.curved_su2_gap_l3 > row.flat_su2_gap_l3);
        }
        let strong = st.coupling_scan.last().expect("strong coupling row");
        assert!((strong.sigma_ratio_su2_over_u1_curved - 1.5).abs() < 0.05);
    }

    #[test]
    fn test_pillar4_interacting_phi4_horosphere_tadpole_and_bubble_convergence() {
        let h = interacting_horosphere_rg::run_interacting_horosphere_audit();
        assert!(h.ball_quadrature_check_err < 1e-11);
        assert!(
            h.full_bz_volume_check_err < 1e-13,
            "expected smooth BZ volume err < 1e-13, got {}",
            h.full_bz_volume_check_err
        );
        assert!(
            h.full_bz_quadrature_check_err < 1e-11,
            "expected smooth full-BZ quad err < 1e-11, got {}",
            h.full_bz_quadrature_check_err
        );
        assert!(
            h.full_bz_aniso_d1_refinement_rel_err < 0.01,
            "expected D=1 anisotropy refinement rel err < 1%, got {}",
            h.full_bz_aniso_d1_refinement_rel_err
        );
        assert!(
            h.full_bz_aniso_d2_refinement_rel_err < 0.01,
            "expected D=2 anisotropy refinement rel err < 1%, got {}",
            h.full_bz_aniso_d2_refinement_rel_err
        );
        assert!(h.all_ball_d3_18_within_lean_bound);
        assert!(h.all_ball_d3_18_imp_within_lean_bound);

        // On momentum ball |k| <= Λ, D3-18 achieves > 50x at D=0 and > 1000x at D=1,2 tighter interacting bubble isotropy than Z^3!
        assert!(h.ball_rows[0].isotropy_gain_d3_18_over_z3 > 50.0);
        assert!(
            h.ball_rows[1].isotropy_gain_d3_18_over_z3 > 1000.0,
            "expected >1000x ball bubble isotropy gain at D=1, got {}",
            h.ball_rows[1].isotropy_gain_d3_18_over_z3
        );
        // On full Brillouin zone, D3-18 converges to continuum tadpole and bubble and beats Z^3 isotropy by ~974x at D=1 and ~33,682x at D=2!
        let d0_bz = &h.full_bz_rows[0];
        let d5_bz = h.full_bz_rows.last().expect("D=5 full BZ row");
        assert!(d5_bz.tadpole_pv_err_d3_18 < 1e-5);
        assert!(d5_bz.bubble_err_d3_18 < 2e-6);
        assert!(d5_bz.tadpole_pv2_err_d3_18 < 1e-9);
        assert!(d0_bz.full_bz_isotropy_gain_d3_18_over_z3 > 25.0);
        assert!(
            h.full_bz_rows[1].full_bz_isotropy_gain_d3_18_over_z3 > 900.0,
            "expected >900x full-BZ bubble isotropy gain at D=1, got {}",
            h.full_bz_rows[1].full_bz_isotropy_gain_d3_18_over_z3
        );
        assert!(
            h.full_bz_rows[2].full_bz_isotropy_gain_d3_18_over_z3 > 30_000.0,
            "expected >30,000x full-BZ bubble isotropy gain at D=2, got {}",
            h.full_bz_rows[2].full_bz_isotropy_gain_d3_18_over_z3
        );
    }

    #[test]
    fn test_bit_exact_deterministic_repeatability() {
        let r1 = run_full_audit(false);
        let r2 = run_full_audit(false);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
    }
}
