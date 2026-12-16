#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic constructive verification engine for:
//! - Exact `B_4` / `W(F_4)`-symmetric orthogonal `D_4 / (2L Z)^4` torus quotients vs oblique
//!   primitive-basis tori `D_4 / (L B Z^4)` and hypercubic `Z^4 / (L Z)^4`,
//! - Gauge-covariant `W(F_4)`-isotropic 8-triangle `SU(5)` stout link smearing on `D_4` vs
//!   6-square stout smearing on `Z^4`,
//! - Live `Q = +/-1` smooth `S^4`-Hopf `SU(2) subset SU(5)` BPST instanton overlap indices,
//!   Hermitian Wilson spectral gaps, and `SU(5)` `10 + 5bar` Lüscher holonomy defects,
//! - Multi-volume (`L = 2, 4, 6`) thermodynamic finite-size scaling of sign-free 4D `D_4`
//!   `Spin(7)` Symmetric Mass Generation via exact detailed-balance Prokof'ev-Svistunov MDQ worm
//!   Monte Carlo with blocked jackknife uncertainties.

pub mod smg_scaling;
pub mod stout_bpst;
pub mod torus_geometry;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::smg_scaling::{run_smg_scaling_audit, SmgScalingReport};
use crate::stout_bpst::{run_stout_bpst_audit, StoutBpstReport};
use crate::torus_geometry::{run_torus_geometry_audit, TorusGeometryReport};

#[derive(Debug, Clone, Serialize)]
pub struct ScopeHonestyFlags {
    pub orth_torus_b4_and_wf4_invariance_verified: bool,
    pub stout_su5_gauge_covariance_and_unitarity_verified: bool,
    pub bpst_q_plus_minus_1_preserved_under_stout_smearing: bool,
    pub oblique_d4_bpst_gap_collapse_eliminated: bool,
    pub smg_three_volume_l2_l4_l6_sign_free_scaling_verified: bool,
    pub full_dynamical_chiral_su5_gauge_mc_solved: bool,
    pub all_spacings_q_nonzero_luscher_integrability_proved: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct SymmetricTorusBpstSmgReportData {
    pub crate_name: String,
    pub mode: String,
    pub pillar1_torus_geometry: TorusGeometryReport,
    pub pillars23_stout_bpst: StoutBpstReport,
    pub pillar4_smg_scaling: SmgScalingReport,
    pub scope_honesty: ScopeHonestyFlags,
}

#[derive(Debug, Clone, Serialize)]
pub struct SignedSymmetricTorusBpstSmgReport {
    pub payload_sha256: String,
    pub data: SymmetricTorusBpstSmgReportData,
}

pub fn run_full_audit(smoke: bool) -> SignedSymmetricTorusBpstSmgReport {
    let p1 = run_torus_geometry_audit();
    let p23 = run_stout_bpst_audit(smoke);
    let p4 = run_smg_scaling_audit(smoke);

    let stout_cov_ok = p23.covariance_audits.iter().all(|c| {
        c.max_unitarity_err < 1e-13
            && c.max_det_su5_err < 1e-13
            && c.max_gauge_covariance_err < 1e-13
            && c.max_reverse_adjoint_err < 1e-13
    });

    let scope_honesty = ScopeHonestyFlags {
        orth_torus_b4_and_wf4_invariance_verified: p1.b4_group_order == 384
            && p1.wf4_group_order == 1152
            && p1.orth_2lz4_b4_invariant_all_l1_to_4
            && p1.scaled_2ld4_wf4_invariant_all_l1_to_4,
        stout_su5_gauge_covariance_and_unitarity_verified: stout_cov_ok,
        bpst_q_plus_minus_1_preserved_under_stout_smearing: p23.all_q_plus_minus_1_preserved,
        oblique_d4_bpst_gap_collapse_eliminated: p23.oblique_gap_collapse_eliminated,
        smg_three_volume_l2_l4_l6_sign_free_scaling_verified: p4.all_sign_exact_plus_one
            && p4.max_density_conservation_err < 1e-14
            && p4.all_g_ge_4_chi_over_v_vanishes_monotonically
            && p4.all_g_ge_4_l6_mass_gap_positive,
        full_dynamical_chiral_su5_gauge_mc_solved: false,
        all_spacings_q_nonzero_luscher_integrability_proved: false,
    };

    let data = SymmetricTorusBpstSmgReportData {
        crate_name: "d4-symmetric-torus-bpst-and-smg-scaling".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        pillar1_torus_geometry: p1,
        pillars23_stout_bpst: p23,
        pillar4_smg_scaling: p4,
        scope_honesty,
    };

    let canonical =
        to_pretty_json_deterministic(&data).expect("deterministic JSON serialization of data");
    let mut hasher = Sha256::new();
    hasher.update(canonical.as_bytes());
    let digest = format!("{:x}", hasher.finalize());

    SignedSymmetricTorusBpstSmgReport {
        payload_sha256: digest,
        data,
    }
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let smoke = args.is_smoke(false);
    let report = run_full_audit(smoke);
    let json = to_pretty_json_deterministic(&report).expect("deterministic JSON serialization");
    if let Some(out_path) = args.out {
        let p = Path::new(&out_path);
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create output directory");
            }
        }
        fs::write(p, &json).expect("write JSON report");
    } else {
        print!("{json}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pillar1_orthogonal_torus_b4_wf4_and_gram_spectrum() {
        let r = run_torus_geometry_audit();
        assert_eq!(r.b4_group_order, 384);
        assert_eq!(r.wf4_group_order, 1152);
        assert!(r.orth_2lz4_b4_invariant_all_l1_to_4);
        assert!(r.scaled_2ld4_wf4_invariant_all_l1_to_4);
        assert_eq!(r.orth_site_counts_l1_to_4, vec![(1, 8), (2, 128), (3, 648), (4, 2048)]);
        assert_eq!(r.d4_triangles_per_directed_link, 8);
        let expected_cond = 7.0 + 4.0 * 3.0f64.sqrt();
        assert!((r.primitive_gram_condition_number - expected_cond).abs() < 1e-12);
        assert!((r.orthogonal_gram_condition_number - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_pillars23_stout_covariance_and_bpst_gap_lift() {
        let r = run_stout_bpst_audit(true);
        for c in &r.covariance_audits {
            assert!(c.max_unitarity_err < 1e-13);
            assert!(c.max_det_su5_err < 1e-13);
            assert!(c.max_gauge_covariance_err < 1e-13);
            assert!(c.max_reverse_adjoint_err < 1e-13);
        }
        assert!(r.all_q_plus_minus_1_preserved);
        assert!(r.orth_d4_raw_gap_over_oblique_d4_raw_gap > 10.0);
        assert!(r.orth_d4_smear2_gap_over_oblique_d4_raw_gap > 10.0);
        assert!(r.oblique_gap_collapse_eliminated);
        for row in &r.luscher_loop_rows {
            assert_eq!(row.index_q_5bar, 1);
            assert_eq!(row.index_q_10, 3);
        }
        // Verify strong-smear topology stress test: Z^4 L=3 falls to Q=0, orthogonal D_4 L=2 retains Q=+1
        assert_eq!(r.strong_smear_stress_rows.len(), 3);
        assert_eq!(r.strong_smear_stress_rows[0].ind_d_ov, 0);
        assert_eq!(r.strong_smear_stress_rows[2].ind_d_ov, 1);
    }

    #[test]
    fn test_pillar4_three_volume_smg_scaling_sign_free_and_conservation() {
        let r = run_smg_scaling_audit(true);
        assert!(r.all_sign_exact_plus_one);
        assert!(r.max_density_conservation_err < 1e-14);
        assert!(r.all_g_ge_4_chi_over_v_vanishes_monotonically);
        assert!(r.all_g_ge_4_l6_mass_gap_positive);
        assert_eq!(r.rows.len(), 12);
    }

    #[test]
    fn test_deterministic_repeatability_and_scope_honesty() {
        let a = run_full_audit(true);
        let b = run_full_audit(true);
        assert_eq!(a.payload_sha256, b.payload_sha256);
        assert_eq!(a.payload_sha256.len(), 64);
        assert!(a.data.scope_honesty.orth_torus_b4_and_wf4_invariance_verified);
        assert!(a.data.scope_honesty.stout_su5_gauge_covariance_and_unitarity_verified);
        assert!(a.data.scope_honesty.bpst_q_plus_minus_1_preserved_under_stout_smearing);
        assert!(a.data.scope_honesty.oblique_d4_bpst_gap_collapse_eliminated);
        assert!(a.data.scope_honesty.smg_three_volume_l2_l4_l6_sign_free_scaling_verified);
        assert!(!a.data.scope_honesty.full_dynamical_chiral_su5_gauge_mc_solved);
        assert!(!a.data.scope_honesty.all_spacings_q_nonzero_luscher_integrability_proved);
    }
}
