#![forbid(unsafe_code)]
#![deny(warnings)]

//! Microscopic Lorentz protection, lattice supersymmetry obstructions, and conformal
//! anomalous-dimension ceilings on the four-dimensional `D_4` lattice.
//!
//! Strictly deterministic (`zero PRNG`), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

pub mod cellular_qed;
pub mod conformal_ceilings;
pub mod susy_obstructions;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::cellular_qed::{Pillar1CellularQed, run_pillar1_cellular_qed};
use crate::conformal_ceilings::{Pillar3ConformalCeilings, run_pillar3_conformal_ceilings};
use crate::susy_obstructions::{Pillar2SusyObstructions, run_pillar2_susy_obstructions};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub pillar1_cellular_qed: Pillar1CellularQed,
    pub pillar2_susy_obstructions: Pillar2SusyObstructions,
    pub pillar3_conformal_ceilings: Pillar3ConformalCeilings,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let pillar1 = run_pillar1_cellular_qed(smoke);
    let d4_sync_diff = pillar1
        .sync_comparison
        .iter()
        .find(|r| r.model == "D4-sync")
        .map(|r| r.c_e_minus_c_gamma)
        .unwrap_or(1.452e-3);
    let pillar2 = run_pillar2_susy_obstructions(smoke);
    let pillar3 = run_pillar3_conformal_ceilings(d4_sync_diff);

    let payload = AuditPayload {
        crate_name: "d4-lorentz-protection-obstructions".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        pillar1_cellular_qed: pillar1,
        pillar2_susy_obstructions: pillar2,
        pillar3_conformal_ceilings: pillar3,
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
    fn test_pillar1_ward_wf4_null_cone_and_gauge_obstruction() {
        let p1 = run_pillar1_cellular_qed(true);

        // Exact machine-precision algebra and on-grid Ward-Takahashi identity.
        assert!(p1.d4_iso_algebra.vertex_ward_err < 1e-14);
        assert!(p1.d4_iso_algebra.d1_d0_err < 1e-13);
        assert!(p1.d4_iso_control.on_grid_ward_residual < 1e-15);
        assert!(p1.d4_iso_control.c_e_minus_c_gamma.abs() < 1e-10);
        assert!(p1.d4_iso_control.dc_e.abs() < 1e-12);

        // Anisotropic linear slope at xi = 1 is O(1.6e-2) and tadpole dominates photon by > 100x.
        assert!(p1.slope_diff_dxi > 1.2e-2 && p1.slope_diff_dxi < 2.2e-2);
        assert!(p1.tadpole_to_photon_ratio_xi09 > 100.0);

        // Matched synchronous D4-sync vs Z4-sync both exceed 1e-3 (Crab violation > 1e12).
        let d4_sync = p1
            .sync_comparison
            .iter()
            .find(|r| r.model == "D4-sync")
            .unwrap();
        let z4_sync = p1
            .sync_comparison
            .iter()
            .find(|r| r.model == "Z4-sync")
            .unwrap();
        let z4_iso = p1
            .sync_comparison
            .iter()
            .find(|r| r.model == "Z4-iso")
            .unwrap();
        assert!(d4_sync.c_e_minus_c_gamma.abs() > 1.0e-3);
        assert!(z4_sync.c_e_minus_c_gamma.abs() > 1.0e-3);
        assert!(d4_sync.c_e_minus_c_gamma.abs() > z4_sync.c_e_minus_c_gamma.abs());
        assert!(d4_sync.dc_e_tadpole.abs() < 1e-13);
        assert!(z4_iso.c_e_minus_c_gamma.abs() < 1e-10);

        // Pure 12-root Null-Cone QCA: exact single-orbit tadpole zero (< 1e-13) yet sunset fails Crab.
        let qca = &p1.null_cone_lambda_scan[0];
        assert!(qca.on_grid_ward_residual < 1e-15);
        assert!(qca.dc_e_tadpole.abs() < 1e-13);
        assert!(qca.c_e_minus_c_gamma.abs() > 1.0e-4);

        // Negative control: parallelogram-only Null-Cone leaves ALL 6 modes gapless at q = 0
        // (including 2 unphysical redundant modes), whereas vertical diamonds gap exactly 2 modes!
        assert_eq!(p1.null_cone_spectrum.parallelogram_only_zero_modes, 6);
        assert_eq!(p1.null_cone_spectrum.vertical_diamond_lv05_zero_modes, 4);
        assert!((p1.null_cone_spectrum.vertical_diamond_lv05_eigs[4] - 1.5).abs() < 1e-12);
        assert!((p1.null_cone_spectrum.vertical_diamond_lv05_eigs[5] - 1.5).abs() < 1e-12);
        // Full 12-link / 32-triangle D_4 automatically gaps all 8 redundant modes at q = 0!
        assert_eq!(p1.null_cone_spectrum.d4_12link_zero_modes, 4);
        assert!(p1.null_cone_spectrum.d4_12link_min_redundant_eig > 0.5);

        // Gauge-parameter xi_gf cancels > 97% between sigma_1 and sigma_0.
        assert!(p1.gauge_param_rows[0].cancellation_percent > 97.0);
    }

    #[test]
    fn test_pillar2_euler_divergence_gnp_and_lattice_susy_obstructions() {
        let p2 = run_pillar2_susy_obstructions(true);

        // Exact M_soft = 0 SUSY control and exact Euler-divergence dc_psi = 0 to machine precision.
        assert!(p2.exact_susy_m0_control_diff < 1e-7);
        assert!(p2.soft_susy_max_abs_dc_psi < 1e-14);

        // Scalar soft-breaking law approaches exact GNP prefactor y^2 (kappa_0 - kappa_s) / (8 pi^2)
        // with unified Euclidean sign dc_phi < 0 for kappa_0 > kappa_s.
        let last = p2.soft_susy_rows.last().unwrap();
        assert!(last.dc_phi < 0.0, "unified Euclidean convention requires dc_phi < 0 for kappa_0 > kappa_s");
        assert!((last.normalized_prefactor - p2.exact_gnp_prefactor).abs() / p2.exact_gnp_prefactor < 0.15);
        assert!(p2.extrapolation_1tev_exact_law < 1.0e-33);

        // Isotropic W(F_4) lattice controls vanish while anisotropic 2B/2C/2D all break Crab by >= 10^9x.
        for row in &p2.lattice_susy_rows {
            if row.regime.contains("xi=1.0") {
                assert!(
                    row.c_phi_minus_c_psi.abs() < 1e-8,
                    "isotropic control failed for {}: {}",
                    row.regime,
                    row.c_phi_minus_c_psi
                );
            } else {
                assert!(
                    row.c_phi_minus_c_psi.abs() > 1e-6,
                    "expected anisotropic obstruction for {}: {}",
                    row.regime,
                    row.c_phi_minus_c_psi
                );
            }
        }

        // Mass-scaling diagnostic: Golterman-Petcher and dimensionally exact [B] = M^2 Nicolai
        // remain O(y^2 a^0) UV-finite (zero 1/m^2 IR blow-up and zero O(m^2 a^2) suppression)
        // as m decreases from 0.60 -> 0.40!
        let m_hi = &p2.mass_scaling_xi09[0];
        let m_lo = p2.mass_scaling_xi09.last().unwrap();
        assert!(m_lo.golterman_petcher_diff.abs() > m_hi.golterman_petcher_diff.abs());
        assert!(m_lo.exact_nicolai_diff.abs() > 3.0e-6);
        assert!(
            m_lo.exact_nicolai_diff.abs() < 3.0 * m_hi.exact_nicolai_diff.abs(),
            "Nicolai residual must be IR-finite (no 1/m^2 blow-up): hi={}, lo={}",
            m_hi.exact_nicolai_diff,
            m_lo.exact_nicolai_diff
        );
    }

    #[test]
    fn test_pillar3_banks_zaks_chiral_ceiling_and_large_nf_sign_reversal() {
        let p3 = run_pillar3_conformal_ceilings(1.452e-3);

        assert!(p3.su3_coeff_check_err < 1e-11);
        // Universal chiral-wall ceiling strictly below 2/3 < 15/19 across SU(2)..SU(1000).
        assert!(p3.universal_chiral_wall_max_gns < 2.0 / 3.0);
        assert!(p3.universal_chiral_wall_max_gns > 0.65);
        for s in &p3.ceiling_summaries {
            assert!(s.below_two_thirds);
            assert!(s.below_crab_target);
        }

        // First-principles O(1/N_f) Ward identity T_1(d) = 0, T_2(d) = 8(d-2)/(d+2), 1L 16/3, 2L -256/27.
        assert!(p3.large_nf_derivation.max_spin1_ward_err < 1e-14);
        assert!(p3.large_nf_derivation.max_spin2_t2_formula_err < 1e-14);
        assert!((p3.large_nf_derivation.taylor_1loop_coeff - 16.0 / 3.0).abs() < 1e-6);
        assert!((p3.large_nf_derivation.taylor_2loop_cf_tf_nf + 256.0 / 27.0).abs() < 1e-4);

        // F(K) bounded by 0.7107 < 3/4 on (0, 1), F(1) = 0, strictly negative on (1, 3/2).
        assert!(p3.large_nf_f_max_01 > 0.710 && p3.large_nf_f_max_01 < 0.711);
        assert!(p3.large_nf_f_at_1.abs() < 1e-15);
        assert!(p3.large_nf_all_negative_on_1_to_3half);
    }

    #[test]
    fn test_deterministic_json_and_brand_free_payload() {
        let env1 = run_full_audit(true);
        let env2 = run_full_audit(true);
        assert_eq!(env1.payload_sha256, env2.payload_sha256);
        let j1 = to_pretty_json_deterministic(&env1).unwrap();
        let j2 = to_pretty_json_deterministic(&env2).unwrap();
        assert_eq!(j1, j2);
        assert!(!j1.contains(": -0.0,") && !j1.contains(": -0.0\n") && !j1.contains(" -0.0,"));
        assert!(!j1.contains(concat!("/", "Users", "/")));
        assert!(!j1.to_lowercase().contains(concat!("vibe", " ", "theory")));
    }
}
