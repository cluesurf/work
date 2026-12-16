#![forbid(unsafe_code)]
#![deny(warnings)]

//! Curved `{3,4,3,4}` Many-Body Dynamical Gauge-QCA and Nested-Horosphere Continuum Limit:
//! 1. Multi-plaquette curved `{3,4,3,4}` gauge-matter clusters (Abelian spin-1/2 `U(1)` Cluster A
//!    and non-Abelian `SO(5)` `SU(2)` 5-state Cluster C) with exact local Gauss law and unitarity;
//! 2. True many-body end-to-end Bell CHSH (`S_Horodecki`, `S_GM`), concurrence, and negativity
//!    with dynamical pair creation, transverse curved-hinge branching, and string breaking;
//! 3. Curved `{3,4,3,4}` hyperbolic-fan vs flat `D_4` strip dynamical string tension and
//!    transverse flux-tube mass gap;
//! 4. Exact nested-horosphere `D_3` continuum limit (`D = 0..16`, `λ = 3 + 2√2`, `a_D = a_0 λ^{-D}`)
//!    verifying constructive `O(a_D^2)` and Symanzik-improved `O(a_D^4)` norm-resolvent bounds;
//! 5. Discrete `ℍ^4` (static `AdS_5` spatial slice) horosphere bulk-to-boundary propagator,
//!    exact Breitenlohner-Freedman bound (`m^2 L^2 ≥ -9/4`), and holographic scaling dimension
//!    `Δ(Δ - 3) = m^2 L^2` (`G_bdy(k) ~ |k|^{2Δ - 3}`).
//!
//! Strictly deterministic (`zero rand / PRNG`), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

pub mod curved_cluster;
pub mod horosphere_continuum;
pub mod many_body_bell;
pub mod string_tension;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::curved_cluster::{run_curved_cluster_audit, CurvedClusterAudit};
use crate::horosphere_continuum::{
    run_ads_propagator_audit, run_horosphere_continuum_audit, AdsHorospherePropagatorAudit,
    HorosphereContinuumAudit,
};
use crate::many_body_bell::{run_many_body_bell_audit, ManyBodyBellAudit};
use crate::string_tension::{run_string_tension_audit, StringTensionAudit};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub curved_cluster: CurvedClusterAudit,
    pub many_body_bell: ManyBodyBellAudit,
    pub string_tension: StringTensionAudit,
    pub horosphere_continuum: HorosphereContinuumAudit,
    pub ads_propagator: AdsHorospherePropagatorAudit,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let payload = AuditPayload {
        crate_name: "curved-3434-many-body-qca-horosphere-continuum".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        curved_cluster: run_curved_cluster_audit(),
        many_body_bell: run_many_body_bell_audit(),
        string_tension: run_string_tension_audit(),
        horosphere_continuum: run_horosphere_continuum_audit(),
        ads_propagator: run_ads_propagator_audit(),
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
    fn test_pillar1_abelian_curved_hinge_unitarity_and_gauss_law() {
        let a = curved_cluster::run_abelian_cluster_a_audit();
        assert_eq!(a.num_vertices, 4);
        assert_eq!(a.num_edges, 6);
        assert_eq!(a.num_triangles, 3);
        assert_eq!(a.full_hilbert_dim, 1024);
        assert_eq!(a.num_gauss_sectors, 291);
        assert_eq!(a.singlet_sector_dim, 8);
        assert_eq!(a.charge_pair_03_sector_dim, 14);
        assert_eq!(a.largest_sector_dim, 24);
        assert!(a.max_unitarity_err < 1e-14);
        assert!(a.max_gauss_comm_err_singlet < 1e-14);
        assert!(a.max_gauss_comm_err_nonsinglet < 1e-14);
        assert!(a.max_multi_step_unitarity_err < 1e-13);
        assert!(a.max_multi_step_gauss_singlet_err < 1e-14);
        assert!(a.max_multi_step_gauss_nonsinglet_err < 1e-13);
        assert!(a.max_multi_step_gauss_err < 1e-13);
    }

    #[test]
    fn test_pillar1_nonabelian_su2_curved_hinge_unitarity_and_gauss_law() {
        let c = curved_cluster::run_nonabelian_cluster_c_audit();
        assert_eq!(c.num_vertices, 4);
        assert_eq!(c.num_edges, 6);
        assert_eq!(c.num_triangles, 3);
        assert_eq!(c.link_dim, 5);
        assert_eq!(c.full_hilbert_dim, 15_625);
        assert_eq!(c.singlet_sector_dim, 8);
        assert!(c.max_singlet_gauss_residual < 1e-14);
        assert!(c.plaquette_hermiticity_err < 1e-14);
        assert!(c.plaquette_gauss_comm_err < 1e-13);
        assert!(c.qca_unitarity_err < 1e-14);
        assert!(c.qca_gauss_comm_err_singlet < 1e-13);
        assert!(c.qca_gauss_comm_err_nonsinglet < 1e-13);
        assert!(c.singlet_first_gap > 0.5);
    }

    #[test]
    fn test_pillar2_many_body_bell_string_breaking_phase_transition() {
        let b = many_body_bell::run_many_body_bell_audit();
        assert_eq!(b.full_bulk_hilbert_dim, 32_768);
        assert_eq!(b.gauss_invariant_bulk_dim, 67);
        assert_eq!(b.bell_plus_bulk_sector_dim, 268);
        assert!(b.max_norm_drift < 1e-13);
        assert!(b.max_rho_trace_err < 1e-13);

        // Above string breaking (2m >> sigma_0 L): Horodecki CHSH > 2.2 AND Garg-Mermin > 2.0 survive dynamically!
        assert!(
            b.confined_benchmark.avg_horodecki_chsh > 2.2,
            "expected confined S_Horodecki > 2.2, got {}",
            b.confined_benchmark.avg_horodecki_chsh
        );
        assert!(
            b.confined_benchmark.avg_garg_mermin_eta_90 > 2.0,
            "expected confined S_GM(0.90) > 2.0, got {}",
            b.confined_benchmark.avg_garg_mermin_eta_90
        );
        assert!(b.confined_benchmark.avg_concurrence > 0.9);

        // Below string breaking (2m << sigma_0 L): dynamical pair creation kills endpoint Bell violation!
        assert!(
            b.broken_benchmark.avg_horodecki_chsh < 2.0,
            "expected broken-string S_Horodecki < 2.0, got {}",
            b.broken_benchmark.avg_horodecki_chsh
        );
        assert!(b.broken_benchmark.pair_creation_avg > b.confined_benchmark.pair_creation_avg + 1.0);
    }

    #[test]
    fn test_pillar3_curved_vs_flat_string_tension_and_transverse_gap() {
        let st = string_tension::run_string_tension_audit();
        assert_eq!(st.length_scan_g2.len(), 4);
        // At L = 1, flat and curved outer detours both have length 3 (curvature vanishes on a single link).
        assert!((st.length_scan_g2[0].energy_diff_curved_minus_flat).abs() < 1e-12);
        // For L >= 2, negative curvature stretches the outer arc (2L+1 > L+2), strictly increasing
        // the transverse flux-tube excitation mass gap relative to the flat D_4 strip!
        for row in &st.length_scan_g2[1..] {
            assert!(
                row.curved.outer_detour_length > row.flat.outer_detour_length,
                "L={}: expected curved outer arc > flat outer arc",
                row.length_l
            );
            assert!(
                row.gap_diff_curved_minus_flat > 0.2,
                "L={}: expected gap_curv > gap_flat + 0.2, got diff {}",
                row.length_l,
                row.gap_diff_curved_minus_flat
            );
        }
        // Across every coupling g^2, negative curvature opens a strictly larger transverse flux-tube mass gap!
        for row in &st.coupling_scan {
            assert!(row.transverse_gap_curved_l3 > row.transverse_gap_flat_l3);
        }
    }

    #[test]
    fn test_pillar4_nested_horosphere_d3_norm_resolvent_convergence() {
        let h = horosphere_continuum::run_horosphere_continuum_audit();
        assert_eq!(h.rows.len(), 17);
        assert!(h.all_d3_18_within_lean_bound);
        assert!(h.all_d3_18_imp_within_lean_bound);
        // At D = 0, 18-neighbor D_3 eliminates O(a^2) anisotropy by orders of magnitude vs Z^3.
        assert!(h.rows[0].anisotropy_d3_18_rel < 1e-2 * h.rows[0].anisotropy_z3_rel);
        // By D = 10, resolvent error is at machine precision.
        assert!(h.rows[10].err_d3_18_resolvent < 1e-14);
        assert!(h.rows[6].err_d3_18_imp_resolvent < 1e-14);
    }

    #[test]
    fn test_pillar5_ads_bf_bound_and_scaling_dimension_law() {
        let ads = horosphere_continuum::run_ads_propagator_audit();
        // BF bound check: m^2 L^2 < -2.25 gives negative (tachyonic) eigenvalue on refined shells,
        // while m^2 L^2 >= -2.25 stays strictly positive on both coarse and refined shells!
        for row in &ads.bf_stability_scan {
            if row.above_bf_bound {
                assert!(
                    row.min_eigenvalue_coarse_17 > 0.0 && row.min_eigenvalue_refined_260 > 0.0,
                    "expected positive spectrum above BF at m^2={}, got coarse={} refined={}",
                    row.mass_sq_l2,
                    row.min_eigenvalue_coarse_17,
                    row.min_eigenvalue_refined_260
                );
            } else {
                assert!(
                    row.min_eigenvalue_refined_260 < 0.0,
                    "expected tachyonic mode below BF at m^2={}, got {}",
                    row.mass_sq_l2,
                    row.min_eigenvalue_refined_260
                );
            }
        }
        // Massless mode m^2 = 0 has exact discrete scaling dimension Δ_disc = 3.0 even on coarse {3,4,3,4}!
        let massless = ads
            .scaling_dimension_scan
            .iter()
            .find(|r| (r.mass_sq_l2 - 0.0).abs() < 1e-12)
            .expect("massless row present");
        assert!((massless.delta_discrete_3434 - 3.0).abs() < 1e-12);

        // All scaling dimensions match Δ = 3/2 + sqrt(9/4 + m^2 L^2) within 2% and D_3-18 is vastly more isotropic than Z^3!
        for row in &ads.scaling_dimension_scan {
            assert!(
                row.delta_rel_err_refined < 0.02,
                "m^2={}: expected rel err < 2%, got {} (fit={}, exact={})",
                row.mass_sq_l2,
                row.delta_rel_err_refined,
                row.fitted_delta_refined,
                row.delta_continuum_exact
            );
            assert!(
                row.boundary_isotropy_rel_diff_d3_18 < 1e-2 * row.boundary_isotropy_rel_diff_z3 + 1e-12,
                "m^2={}: D3-18 isotropy {} not better than Z3 {}",
                row.mass_sq_l2,
                row.boundary_isotropy_rel_diff_d3_18,
                row.boundary_isotropy_rel_diff_z3
            );
        }
    }

    #[test]
    fn test_bit_exact_deterministic_repeatability() {
        let r1 = run_full_audit(false);
        let r2 = run_full_audit(false);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
    }
}
