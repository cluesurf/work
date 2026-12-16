#![forbid(unsafe_code)]
#![deny(warnings)]

//! Multi-volume finite-size scaling (`L = 3, 4, 6`) of the four-dimensional `D_4` mixed
//! fundamental-adjoint `SU(2)` crossover, lifted axial-gauge and 2-link wedge Dobrushin
//! strong-coupling mass-gap contraction via an all-coupling `S^3` von Mises-Fisher Barta-Poincaré
//! spectral gap (`lambda_1 >= 3`), explicit torsion-free principal congruence `{3,4,3,4}`
//! hyperbolic 4-manifolds clearing `J >= 342` cusps, and 1-loop `Spin(10)` heavy-threshold
//! matching with `D = 18 / 21` horosphere radion stabilization.

pub mod congruence_manifold;
pub mod dobrushin_lift;
pub mod fss_mc;
pub mod spin10_threshold_radion;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::congruence_manifold::{run_congruence_manifold_audit, CongruenceManifoldAudit};
use crate::dobrushin_lift::{run_dobrushin_lift_audit, DobrushinLiftAudit};
use crate::fss_mc::{run_multi_volume_fss_audit, MultiVolumeFssAudit};
use crate::spin10_threshold_radion::{
    run_spin10_threshold_and_radion_audit, Spin10ThresholdAndRadionAudit,
};

#[derive(Debug, Clone, Serialize)]
pub struct OpenBoundaryNote {
    pub id: String,
    pub status: String,
    pub boundary: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub multi_volume_fss: MultiVolumeFssAudit,
    pub dobrushin_lift: DobrushinLiftAudit,
    pub congruence_manifolds: CongruenceManifoldAudit,
    pub spin10_threshold_radion: Spin10ThresholdAndRadionAudit,
    pub open_boundaries: Vec<OpenBoundaryNote>,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let open_boundaries = vec![
        OpenBoundaryNote {
            id: "clay_4d_ym_intermediate_window".to_string(),
            status: "open".to_string(),
            boundary: "Although axial-gauge and 2-link wedge Dobrushin-Wasserstein contraction lifts the rigorous strong-coupling D_4 mass-gap bound by >25x (from 0.009327 to >=0.2382, matched continuum >=0.4764) and L = 3, 4, 6 finite-size scaling confirms an O(1) smooth crossover along beta_A <= 0, the non-perturbative intermediate window [beta_strong^Dob, beta_weak^Bal] = [0.2382, 40.0] remains open to unconditional analytic mass-gap proof.".to_string(),
        },
        OpenBoundaryNote {
            id: "flux_landscape_vacuum_selection".to_string(),
            status: "landscape_not_unique".to_string(),
            boundary: "Explicit torsion-free principal congruence {3,4,3,4} manifolds (level p >= 5) constructively realize J(M_p) >= 342 cusps and clear the orthant-corrected 10^{-120} Bousso-Polchinski bound, while dynamical or measure-theoretic selection of a single flux vacuum inside the landscape remains open.".to_string(),
        },
        OpenBoundaryNote {
            id: "uv_bare_coupling_input".to_string(),
            status: "uv_matching_required".to_string(),
            boundary: "Compact perturbative Spin(10) heavy thresholds (|ln(M_i/M_GUT)| <= 2) preserve exact 2-loop M_Z unification and clear Super-Kamiokande tau_p > 2.4e34 yr, and D = 18 / 21 horosphere radion stabilization closes v/M_GUT (3.9%) and v/M_Pl_red (17.1%) without fine-tuning, whereas bare D_4 Villain self-dual coupling alpha_sd^{-1} = 2 remains excluded even with perturbative heavy thresholds.".to_string(),
        },
    ];

    let payload = AuditPayload {
        crate_name: "d4-mixed-crossover-scaling-and-congruence-flux".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        multi_volume_fss: run_multi_volume_fss_audit(smoke),
        dobrushin_lift: run_dobrushin_lift_audit(),
        congruence_manifolds: run_congruence_manifold_audit(),
        spin10_threshold_radion: run_spin10_threshold_and_radion_audit(),
        open_boundaries,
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
    fn test_multi_volume_fss_smooth_crossover() {
        let fss = run_multi_volume_fss_audit(true);
        assert_eq!(fss.volumes.len(), 3);
        assert_eq!(fss.volumes[0].n_sites, 81);
        assert_eq!(fss.volumes[0].n_triangles, 2_592);
        assert_eq!(fss.volumes[1].n_sites, 256);
        assert_eq!(fss.volumes[1].n_triangles, 8_192);
        assert_eq!(fss.volumes[2].n_sites, 1_296);
        assert_eq!(fss.volumes[2].n_links, 15_552);
        assert_eq!(fss.volumes[2].n_triangles, 41_472);
        assert_eq!(fss.fss_summaries.len(), 3);
        for s in &fss.fss_summaries {
            assert!(s.ratio_l6_over_l4 < 2.0, "C_V(6)/C_V(4) must saturate far below 5.0625");
            assert!(s.binder_min_l6 > 0.66);
            assert!(s.smooth_o1_crossover_confirmed);
        }
        assert!(fss.all_slices_saturate_o1_below_first_order);
    }

    #[test]
    fn test_dobrushin_axial_and_wedge_lift_over_20x() {
        let dob = run_dobrushin_lift_audit();
        assert_eq!(dob.d4_axial_matrix_2x2, [[8, 6], [16, 0]]);
        assert!((dob.d4_axial_perron_frobenius_radius - (4.0 + 4.0 * 7.0_f64.sqrt())).abs() < 1e-12);
        assert_eq!(dob.z4_axial_degree, 14);
        assert!((dob.s3_barta_poincare_gap_floor_all_kappa - 3.0).abs() < 1e-12);
        assert!(dob.dobrushin_axial_beta_d4_cert_lo > 0.2375);
        assert!(dob.dobrushin_wedge_beta_d4_cert_lo > dob.dobrushin_axial_beta_d4_cert_lo);
        assert!(dob.lift_factor_axial_over_1step_kp > 25.0);
        assert!(dob.lift_factor_wedge_over_1step_kp > 25.5);
        assert!(dob.matched_continuum_d4_over_z4_axial_ratio > 1.919);
        assert!(dob.vmf_variance_rows.iter().all(|r| r.satisfies_quarter_variance_ceiling));
    }

    #[test]
    fn test_congruence_3434_manifolds_clear_j342_cusps() {
        let cm = run_congruence_manifold_audit();
        assert!(cm.coxeter_3434_integer_relations_verified);
        assert!(cm.cusp_null_vector_fixed_by_434);
        assert_eq!(cm.f4_parabolic_order_verified, 1152);
        assert!(cm.clears_bp_1e_minus_120_constructively);
        assert!(cm.minimal_prime_clearing_j342_cusps >= 342);
        let m3 = cm.manifolds.iter().find(|r| r.level_modulus == 3).unwrap();
        assert_eq!(m3.h_cusp_order_exact, 48 * 27);
        assert_eq!(m3.g_order_exact % 1152, 0);
        assert_eq!(m3.g_order_exact / m3.h_cusp_order_exact, m3.cusp_count_j_exact);
        let m5 = cm.manifolds.iter().find(|r| r.level_modulus == 5).unwrap();
        assert_eq!(m5.h_cusp_order_exact, 48 * 125);
        assert!(m5.cusp_count_j_exact >= 342);
        assert!(m5.clears_bp_j_ge_342_at_q_0_05);
    }

    #[test]
    fn test_spin10_heavy_thresholds_super_k_and_radion_closure() {
        let sr = run_spin10_threshold_and_radion_audit();
        assert!(sr.bare_sd2_blocked_even_with_perturbative_thresholds);
        assert!(sr.max_perturbative_threshold_shift_at_ln2 < 7.0);
        assert!(sr.all_compact_threshold_scenarios_clear_super_k);
        assert!(sr.all_pdg_1sigma_corners_clear_super_k);
        assert!(sr.d18_within_5pct_of_v_over_mgut);
        assert!(sr.d21_within_20pct_of_v_over_mpl_red);
        for row in &sr.radion_stabilization_rows {
            assert!(row.discrete_radion_potential_minimum_at_d);
        }
    }

    #[test]
    fn test_bit_exact_determinism() {
        let a = run_full_audit(true);
        let b = run_full_audit(true);
        assert_eq!(a.payload_sha256, b.payload_sha256);
    }
}
