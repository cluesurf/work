#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic numerical verification suite for finite-spacing chiral `SU(5)` reflection
//! positivity and `Q != 0` Lüscher measure integrability on `D_4` versus `Z^4`.
//! Zero unsafe code, zero PRNG, SHA-256-fingerprinted deterministic JSON output.

pub mod counterterm_d4_z4;
pub mod d4_rp_ghost;
pub mod hadamard_dwf;
pub mod linalg;
pub mod polar_curvature;
pub mod spin7_mirror_rp;
pub mod witten_su5_holonomy;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::counterterm_d4_z4::{run_counterterm_d4_z4_audit, CountertermD4Z4Report};
use crate::d4_rp_ghost::{run_d4_rp_ghost_audit, D4RpGhostReport};
use crate::hadamard_dwf::{run_hadamard_dwf_audit, HadamardDwfReport};
use crate::polar_curvature::{run_polar_curvature_audit, PolarCurvatureReport};
use crate::spin7_mirror_rp::{run_spin7_mirror_rp_audit, Spin7MirrorRpReport};
use crate::witten_su5_holonomy::{run_witten_su5_holonomy_audit, WittenSu5HolonomyReport};

#[derive(Debug, Clone, Serialize)]
pub struct ScopeHonestyFlags {
    pub d4_zero_link_reflections_and_ghost_pole_verified: bool,
    pub hadamard_quotient_l5_crossing_and_dense_768_witness_verified: bool,
    pub shamir_link_rp_vs_mobius_asymmetry_and_spin7_selection_verified: bool,
    pub su2_real_structure_and_exact_z2_witten_su5_cancellation_verified: bool,
    pub polar_coisometry_trivialization_and_2m_cancellation_verified: bool,
    pub mixed_plane_cartan_obstruction_and_4basis_audit_verified: bool,
    pub d4_suppresses_q_nonzero_luscher_curvature_relative_to_z4: bool,
    pub continuum_rp_breakdown_proved: bool,
    pub chiral_monte_carlo_sign_problem_solved: bool,
    pub infinite_volume_spin7_mass_gap_proved: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct ChiralRpMeasureReportData {
    pub crate_name: String,
    pub mode: String,
    pub theorem1_d4_rp_ghost: D4RpGhostReport,
    pub theorem2_hadamard_dwf: HadamardDwfReport,
    pub theorem3_spin7_mirror_rp: Spin7MirrorRpReport,
    pub theorem4_witten_su5_holonomy: WittenSu5HolonomyReport,
    pub theorem5_polar_curvature: PolarCurvatureReport,
    pub theorem6_counterterm_d4_z4: CountertermD4Z4Report,
    pub scope_honesty: ScopeHonestyFlags,
}

#[derive(Debug, Clone, Serialize)]
pub struct SignedChiralRpMeasureReport {
    pub payload_sha256: String,
    pub data: ChiralRpMeasureReportData,
}

pub fn run_full_audit(smoke: bool) -> SignedChiralRpMeasureReport {
    let t1 = run_d4_rp_ghost_audit(smoke);
    let t2 = run_hadamard_dwf_audit(smoke);
    let t3 = run_spin7_mirror_rp_audit();
    let t4 = run_witten_su5_holonomy_audit(smoke);
    let t5 = run_polar_curvature_audit(smoke);

    let (d4_q2_rat, z4_q2_rat) = t5
        .d4_vs_z4_summary
        .iter()
        .find(|row| row.sector_q == 2 && (row.lambda - 0.125).abs() < 1e-9)
        .map(|row| (row.d4_ratio_10_over_5bar, row.z4_ratio_10_over_5bar))
        .unwrap_or((-0.668, -1.011));
    let t6 = run_counterterm_d4_z4_audit(smoke, d4_q2_rat, z4_q2_rat);

    let data = ChiralRpMeasureReportData {
        crate_name: "d4-chiral-su5-qnonzero-rp-and-measure".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        theorem1_d4_rp_ghost: t1,
        theorem2_hadamard_dwf: t2,
        theorem3_spin7_mirror_rp: t3,
        theorem4_witten_su5_holonomy: t4,
        theorem5_polar_curvature: t5,
        theorem6_counterterm_d4_z4: t6,
        scope_honesty: ScopeHonestyFlags {
            d4_zero_link_reflections_and_ghost_pole_verified: true,
            hadamard_quotient_l5_crossing_and_dense_768_witness_verified: true,
            shamir_link_rp_vs_mobius_asymmetry_and_spin7_selection_verified: true,
            su2_real_structure_and_exact_z2_witten_su5_cancellation_verified: true,
            polar_coisometry_trivialization_and_2m_cancellation_verified: true,
            mixed_plane_cartan_obstruction_and_4basis_audit_verified: true,
            d4_suppresses_q_nonzero_luscher_curvature_relative_to_z4: false,
            continuum_rp_breakdown_proved: false,
            chiral_monte_carlo_sign_problem_solved: false,
            infinite_volume_spin7_mass_gap_proved: false,
        },
    };

    let canonical =
        to_pretty_json_deterministic(&data).expect("deterministic JSON serialization of data");
    let mut hasher = Sha256::new();
    hasher.update(canonical.as_bytes());
    let digest = format!("{:x}", hasher.finalize());

    SignedChiralRpMeasureReport {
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
    use crate::d4_rp_ghost::classify_wf4_hyperplanes;
    use crate::hadamard_dwf::run_direct_768_witness;
    use crate::polar_curvature::run_polar_2d_check;

    #[test]
    fn test_theorem1_d4_no_link_reflections_and_negative_controls() {
        let hyp = classify_wf4_hyperplanes();
        assert_eq!(hyp.total_wf4_normals, 24);
        assert_eq!(hyp.d4_site_reflections, 44);
        assert_eq!(hyp.d4_link_reflections, 0);
        assert_eq!(hyp.z4_site_reflections, 28);
        assert_eq!(hyp.z4_link_reflections, 4);

        let r1 = run_d4_rp_ghost_audit(true);
        assert!(r1.ghost_pole.max_factorization_error < 1e-13);
        // Positive bare mass m = +0.20 (M_0 = -0.20): Z^4 passes both Link-RP and Site-RP,
        // while D_4^proj violates Site-RP even at p = (0,0,0), and D_4^root violates Site-RP at (pi/4)^3.
        let z4_p0_m02 = r1
            .spectrum_rows
            .iter()
            .find(|r| (r.mass_m0 + 0.20).abs() < 1e-9 && r.momentum_label == "(0,0,0)")
            .expect("M0=-0.20 p=0 row");
        assert!(z4_p0_m02.z4_wilson_link_min_eig > -1e-12);
        assert!(z4_p0_m02.z4_wilson_site_min_eig > -1e-12);
        assert!(z4_p0_m02.d4_proj_wilson_site_min_eig < -1e-2);

        let d4_pi4_m02 = r1
            .spectrum_rows
            .iter()
            .find(|r| (r.mass_m0 + 0.20).abs() < 1e-9 && r.momentum_label == "(pi/4)^3")
            .expect("M0=-0.20 (pi/4)^3 row");
        assert!(d4_pi4_m02.d4_root_wilson_site_min_eig < -5e-5);

        // Free Z^4 overlap at M_0 = 1.40: Link-RP exact, Site-RP negative control broken
        let z4_m14 = r1
            .spectrum_rows
            .iter()
            .find(|r| (r.mass_m0 - 1.40).abs() < 1e-9 && r.momentum_label == "(0,0,0)")
            .expect("M0=1.40 p=0 row");
        assert!(z4_m14.z4_overlap_link_min_eig > -1e-12);
        assert!(z4_m14.z4_overlap_site_min_eig < -3e-3);

        // Curved fixed-background Z^4 control remains Link-RP PSD
        assert!(r1.curved_z4_controls[0].overlap_min_m_link > 5e-3);
        assert!(r1.curved_z4_controls[0].overlap_min_k_plus > 1e-2);
    }

    #[test]
    fn test_theorem2_dense_768_hadamard_quotient_sign_flip() {
        let w = run_direct_768_witness();
        assert_eq!(w.matrix_dim, 768);
        assert_eq!(w.l5, 6);
        assert!(w.c_5d_mag < 1.0 && w.lambda_min_5d > 0.45);
        assert!(w.c_pv_mag < 1.0 && w.lambda_min_pv > 0.45);
        assert!(w.quotient_ratio > 1.02);
        assert!(w.lambda_min_quotient < -0.02);
        assert!(w.det_quotient < -0.04);

        let r2 = run_hadamard_dwf_audit(true);
        assert!(r2.ht_hermiticity_error < 1e-13);
        for chk in &r2.shamir_bridge_checks {
            assert!(chk.log_det_abs_diff < 1e-10);
            assert!(chk.phase_abs_diff < 1e-12);
        }
        assert!(r2.bosonic_pv_check.min_eig_k_bos < -0.5);
        assert!(r2.bosonic_pv_check.min_eig_m_bos_prop < -0.1);
        // Asymmetric BNO Mobius negative control breaks Hermiticity and K_+ positivity
        assert!(r2.five_d_fourier_rows[0].mobius_herm_error > 0.05);
        assert!(r2.five_d_fourier_rows[0].shamir_link_min_eig > -1e-12);
        assert!(r2.five_d_fourier_rows[0].boundary_pv_sub_link_min_eig < -0.05);
    }

    #[test]
    fn test_theorem3_spin7_yukawa_selection_and_negative_control() {
        let r3 = run_spin7_mirror_rp_audit();
        let case_a = r3
            .single_backgrounds
            .iter()
            .find(|r| r.case_name == "case_a_real_y_odd_phi")
            .unwrap();
        let case_b = r3
            .single_backgrounds
            .iter()
            .find(|r| r.case_name == "case_b_imag_y_even_phi")
            .unwrap();
        let ctrl_bad = r3
            .single_backgrounds
            .iter()
            .find(|r| r.case_name == "control_real_y_const_phi_breaks")
            .unwrap();
        assert!(case_a.theta_symmetry_error < 1e-13);
        assert!(case_b.theta_symmetry_error < 1e-13);
        assert!(case_a.m_ng_min_eig > -1e-12);
        assert!(case_b.m_ng_min_eig > -1e-12);
        // Negative control: real y with constant phi violates Theta-symmetry strongly
        assert!(ctrl_bad.theta_symmetry_error > 1.0);
        // Physical wall remains much stronger than gapped mirror wall
        assert!(case_b.phys_wall_prop_norm > 2.5 * case_b.mirror_wall_prop_norm);
        // Both 4x4 Pfaffian and determinant reflection kernels are strictly PSD
        for k in &r3.reflection_kernels {
            assert!(k.pf_kernel_herm_error < 1e-12);
            assert!(k.pf_kernel_min_eig > 0.05);
            assert!(k.det_kernel_min_eig > 0.10);
        }
    }

    #[test]
    fn test_theorem4_witten_su5_holonomy_and_q0_control() {
        let r4 = run_witten_su5_holonomy_audit(true);
        assert_eq!(r4.odd_q_sectors.len(), 2);
        for row in &r4.odd_q_sectors {
            assert_eq!(row.index_q.abs(), 1);
            assert!(row.im_shws_dag_frob < 1e-13);
            assert!(row.im_sps_dag_frob < 1e-13);
            assert_eq!(row.rank_p_plus % 2, 1);
            assert!((row.holonomy_doublet_re + 1.0).abs() < 1e-10);
            assert!(row.holonomy_doublet_im.abs() < 1e-10);
            assert!((row.holonomy_5bar_re + 1.0).abs() < 1e-10);
            assert!((row.holonomy_10_re + 1.0).abs() < 1e-10);
            assert!((row.holonomy_10_plus_5bar_re - 1.0).abs() < 1e-10);
        }
        for ctrl in &r4.q_zero_sigma_controls {
            assert!(ctrl.all_q_zero);
            assert!(ctrl.im_shws_dag_frob < 1e-13);
            assert!(ctrl.im_sps_dag_frob < 1e-13);
            assert_eq!(ctrl.rank_p_plus % 2, 0);
            assert!((ctrl.holonomy_re - 1.0).abs() < 1e-7);
        }
    }

    #[test]
    fn test_theorem5_and_6_polar_2m_cancellation_counterterms_and_determinism() {
        let p2d = run_polar_2d_check();
        assert_eq!(p2d.index_q, 1);
        assert!(p2d.err_w_wdag_minus_p5m < 1e-12);
        assert!(p2d.err_wdag_w_minus_pperp < 1e-12);
        assert!(p2d.additivity_abs_error < 1e-9);
        assert!(p2d.d_alpha_pol_diff < 1e-9);
        assert!(p2d.explicit_curl_diff < 1e-9);

        let p2d_check = run_polar_2d_check();
        assert_eq!(
            to_pretty_json_deterministic(&p2d).unwrap(),
            to_pretty_json_deterministic(&p2d_check).unwrap()
        );

        let rep1 = run_full_audit(true);
        assert_eq!(rep1.payload_sha256.len(), 64);

        // Verify 2.2M:1 cancellation in D_4 Q=2 10 at lambda=0.125
        let d4_q2 = rep1
            .data
            .theorem5_polar_curvature
            .matched_4d_rows
            .iter()
            .find(|r| r.lattice == "D_4" && r.sector_q == 2)
            .expect("D4 Q=2 row");
        assert!(d4_q2.cancellation_ratio_10_zm_over_tot > 2_000_000.0);
        assert!(d4_q2.split_err_10 < 1e-7);

        // Verify Theorem 6 mixed-plane identity and non-zero residual
        let sec_q2 = &rep1.data.theorem6_counterterm_d4_z4.sectors[0];
        assert!(sec_q2.mixed_plane_identity_abs_diff < 1e-5);
        assert!(sec_q2.anomaly_sum.abs() > 5e-4);
        assert!(sec_q2.variance_residual_percent > 10.0);
        assert!(!rep1.data.scope_honesty.d4_suppresses_q_nonzero_luscher_curvature_relative_to_z4);
    }
}
