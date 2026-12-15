#![forbid(unsafe_code)]
#![deny(warnings)]

//! Ghost-free nonlocal gravity on the four-dimensional `D_4` lattice, discrete `AdS_5` horosphere
//! Randall-Sundrum-II graviton localization, bounded-curvature four-dimensional Regge complexes
//! and exact cosmological bounces, deterministic discrete-time unitary black-hole evaporation,
//! Hayden-Preskill information mirroring, exact rotated-Petz reconstruction, extremal ternary
//! holographic codes, and non-isometric interior encodings.
//!
//! Strictly deterministic (`zero PRNG`), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

pub mod ads5_horosphere_rs2;
pub mod d4_nonlocal_gravity;
pub mod page_curve_and_petz;
pub mod regge_and_bounce;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::ads5_horosphere_rs2::{run_ads5_horosphere_rs2_audit, Ads5HorosphereRs2Audit};
use crate::d4_nonlocal_gravity::{run_d4_nonlocal_gravity_audit, D4NonlocalGravityAudit};
use crate::page_curve_and_petz::{run_page_curve_and_petz_audit, PageCurveAndPetzAudit};
use crate::regge_and_bounce::{run_regge_and_bounce_audit, ReggeAndBounceAudit};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub d4_nonlocal_gravity: D4NonlocalGravityAudit,
    pub ads5_horosphere_rs2: Ads5HorosphereRs2Audit,
    pub regge_and_bounce: ReggeAndBounceAudit,
    pub page_curve_and_petz: PageCurveAndPetzAudit,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let payload = AuditPayload {
        crate_name: "ghost-free-discrete-gravity-and-page-curve".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        d4_nonlocal_gravity: run_d4_nonlocal_gravity_audit(smoke),
        ads5_horosphere_rs2: run_ads5_horosphere_rs2_audit(smoke),
        regge_and_bounce: run_regge_and_bounce_audit(smoke),
        page_curve_and_petz: run_page_curve_and_petz_audit(smoke),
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
    fn test_d4_quartic_isotropy_and_bz_maximum() {
        let audit = run_d4_nonlocal_gravity_audit(false);
        assert!(audit.quadratic_moment_max_error < 1e-12);
        for check in &audit.direction_checks {
            assert!((check.quartic_root_moment - 6.0).abs() < 1e-12);
            assert!(check.d4_isotropic_deviation < 1e-10);
        }
        assert!(audit.anisotropy_suppression_ratio > 17_900.0);
        assert_eq!(audit.bz_zero_count, 2);
        assert!(audit.bz_min_nonzero > 0.0);
        assert!(audit.bz_exact_max_error < 1e-12);
    }

    #[test]
    fn test_stelle_ghost_control_vs_entire_nonlocal_propagators() {
        let audit = run_d4_nonlocal_gravity_audit(true);
        assert!((audit.stelle_residue_zero - 1.0).abs() < 1e-10);
        assert!((audit.stelle_residue_ghost - (-1.0)).abs() < 1e-10);
        assert!((audit.idg1_residue_zero - 1.0).abs() < 1e-10);
        assert!((audit.idg2_residue_zero - 1.0).abs() < 1e-10);
        for disk in &audit.argument_principle_disks {
            assert!((disk.stelle_zeros - 2.0).abs() < 1e-6);
            assert!((disk.idg1_zeros - 1.0).abs() < 1e-6);
            assert!((disk.idg2_zeros - 1.0).abs() < 1e-6);
        }
        // Negative control on IDG1 timelike blowup vs IDG2 symmetric decay
        assert!(audit.idg1_timelike_uv_minus10 > 1e4);
        assert!(audit.idg2_spacelike_uv_10 < 1e-40);
        assert!(audit.idg2_timelike_uv_minus10 < 1e-40);
    }

    #[test]
    fn test_nonsingular_3d_static_potential_continuum_and_lattice() {
        let audit = run_d4_nonlocal_gravity_audit(false);
        let at_zero = &audit.static_potential_samples[0];
        assert!(at_zero.newtonian.is_none());
        assert!((at_zero.idg1_analytic - (-1.0 / std::f64::consts::PI.sqrt())).abs() < 1e-12);
        assert!(at_zero.idg1_quadrature_error < 1e-12);
        assert!((at_zero.idg2_quadrature - audit.phi_idg2_center_exact).abs() < 1e-10);
        assert_eq!(audit.lattice_3d_zero_count, 1);
        assert!(audit.lattice_3d_phi_idg1_center_m1.is_finite());
        assert!(audit.lattice_3d_phi_idg2_center_m1.is_finite());
        assert!(audit.lattice_3d_phi_idg1_center_m1 < 0.0);
        assert!(audit.lattice_3d_phi_idg2_center_m1 < 0.0);
    }

    #[test]
    fn test_ads5_horosphere_rs2_hardy_gap_and_bessel_scaling() {
        let audit = run_ads5_horosphere_rs2_audit(false);
        assert_eq!(audit.depth_spectra.len(), 6);
        for row in &audit.depth_spectra {
            assert!(row.zero_mode_eigenvalue.abs() < 1e-10);
            assert!(row.first_kk_mass >= row.hardy_lower_bound - 1e-12);
            assert!(row.hardy_lower_bound >= row.algebraic_lower_bound - 1e-12);
            assert!(row.first_kk_mass <= row.upper_trial_bound + 1e-12);
        }
        let deep = audit.depth_spectra.last().unwrap();
        assert!((deep.bessel_ratio - 0.925).abs() < 0.01);
        for mode in audit.uv_brane_kk_modes.iter().take(4) {
            assert!(mode.normalized_slope > 0.40 && mode.normalized_slope < 0.50);
        }
    }

    #[test]
    fn test_regge_hayward_and_flrw_bounce_rk4_exactness() {
        let audit = run_regge_and_bounce_audit(false);
        assert!((audit.hayward_center_kretschmann - 24.0).abs() < 1e-12);
        assert!(audit.hayward_extremal_f_residual < 1e-14);
        assert!(audit.universal_kretschmann_bound.is_finite());
        let r50 = audit.black_hole_profiles.last().unwrap();
        assert!((r50.hayward_over_schwarzschild - 1.0).abs() < 2e-3);
        assert!((r50.idg_over_schwarzschild - 1.0).abs() < 1e-10);
        for bounce in &audit.flrw_bounces {
            assert!(bounce.max_friedmann_residual < 1e-13);
            assert!(bounce.max_raychaudhuri_residual < 1e-13);
            assert!(bounce.rk4_vs_exact_scale_factor_error < 5.5e-12);
            assert!(bounce.max_abs_hubble_sampled <= bounce.exact_max_hubble + 1e-12);
            assert!(bounce.max_kretschmann_sampled <= bounce.exact_peak_kretschmann_at_zero + 1e-9);
        }
    }

    #[test]
    fn test_unitary_page_curve_vs_hawking_control() {
        let audit = run_page_curve_and_petz_audit(true);
        assert_eq!(audit.qutrit_page_curve.direct_complementarity_steps, 5);
        assert!(audit.qutrit_page_curve.max_complementarity_error < 1e-12);
        assert!(audit.qutrit_page_curve.max_state_norm_error < 1e-12);
        let q_steps = &audit.qutrit_page_curve.steps;
        assert!(q_steps[0].s_vn_radiation.abs() < 1e-12);
        assert!(q_steps[0].complementarity_error.is_none());
        assert!(q_steps[6].s_vn_radiation.abs() < 1e-12);
        assert!(q_steps[6].complementarity_error.is_none());
        for st in &q_steps[1..=5] {
            assert!(st.complementarity_error.is_some());
            assert!(st.complementarity_error.unwrap() < 1e-12);
        }
        assert!(q_steps[3].s_vn_radiation > 2.7);
        // Hawking negative control violates unitarity after Page time
        assert!(q_steps[6].s_hawking > 6.5);
        for st in q_steps {
            assert!(st.s_vn_radiation <= st.s_qes + 1e-10);
        }
    }

    #[test]
    fn test_hayden_preskill_mirror_and_exact_petz_crosscheck() {
        let audit = run_page_curve_and_petz_audit(true);
        let qhp = &audit.qutrit_hayden_preskill;
        assert!(qhp.scrambler_unitarity_error < 1e-10);
        assert_eq!(qhp.direct_conservation_steps, 2);
        assert!(qhp.max_direct_conservation_error < 1e-12);
        assert!(qhp.max_direct_vs_frobenius_error < 1e-11);
        assert!(qhp.max_direct_rotated_petz_t05_error < 1e-11);
        assert!(qhp.steps[0].direct_radiation_petz_fidelity.is_some());
        assert!(qhp.steps[1].direct_radiation_petz_fidelity.is_some());
        assert!(qhp.steps[0].direct_radiation_rotated_petz_t05_fidelity.is_some());
        assert!(qhp.steps[1].direct_radiation_rotated_petz_t05_fidelity.is_some());
        // Blind-guess floor at s = 0
        assert!((qhp.steps[0].petz_fidelity - 1.0 / 9.0).abs() < 1e-12);
        // Exact full recovery at s = 4
        assert!((qhp.steps[4].petz_fidelity - 1.0).abs() < 1e-10);
        assert!((qhp.steps[4].rotated_petz_fidelity - 1.0).abs() < 1e-10);
        for st in &qhp.steps {
            if let Some(err) = st.conservation_error {
                assert!(err < 1e-12);
            }
            assert!(st.trace_distance_decoupling <= st.hp_exponential_bound + 1e-10);
        }
    }

    #[test]
    fn test_pless_sym24_five_qutrit_erasure_and_non_isometric_scaling() {
        let audit = run_page_curve_and_petz_audit(true);
        let tc = &audit.ternary_codes;
        assert!(tc.pless_self_orthogonal_mod3);
        assert_eq!(tc.pless_total_codewords, 531_441);
        assert_eq!(tc.pless_min_nonzero_weight, 9);
        assert_eq!(tc.css23_exact_symmetric_distance, 8);
        assert!(tc.css24_best_candidate_dz <= 6);
        assert!(tc.five_qutrit_stabilizers_commute);
        assert_eq!(tc.five_qutrit_two_erasure_patterns, 10);
        assert!(tc.five_qutrit_max_two_erasure_decoupling_error < 1e-13);
        assert!((tc.five_qutrit_two_erasure_min_petz_fidelity - 1.0).abs() < 1e-12);
        // Negative control: 3-qutrit erasure exceeds d - 1 = 2
        assert!(tc.five_qutrit_three_erasure_decoupling_error > 0.1);
        assert!((tc.five_qutrit_three_erasure_purity - 1.0 / 9.0).abs() < 1e-12);
        assert!((tc.five_qutrit_three_erasure_petz_fidelity - 1.0 / 9.0).abs() < 1e-12);

        for row in &audit.non_isometric_scaling {
            assert_eq!(row.kernel_dim_lower_bound, row.d_eff - row.d_bh);
            assert!((row.mean_diag_trace_ratio - 1.0).abs() < 1e-11);
            assert!((row.scaled_rms_sqrt_dbh - (0.75f64).sqrt()).abs() < 0.05);
        }
    }

    #[test]
    fn test_deterministic_payload_hash_reproducibility() {
        let a = run_full_audit(true);
        let b = run_full_audit(true);
        assert_eq!(a.payload_sha256, b.payload_sha256);
    }
}
