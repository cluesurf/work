#![forbid(unsafe_code)]
#![deny(warnings)]

//! Non-supersymmetric `Spin(10)` two-loop threshold unification, off-cusp `A_4` modular
//! flavor and neutrino seesaw ordering, radiative Nelson-Barr strong-CP stability, two-loop
//! Higgs vacuum stability with cross-pillar scalar sequestration, and `Z_3 x 2T` inelastic
//! dark matter freeze-out and LZ 2024-2025 clearance.
//!
//! Strictly deterministic (`zero PRNG`), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

pub mod dark_matter;
pub mod machacek_vaughn;
pub mod modular_flavor;
pub mod strong_cp_higgs;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::dark_matter::{run_dark_matter_audit, DarkMatterAudit};
use crate::machacek_vaughn::{run_spin10_rge_audit, Spin10RgeAudit};
use crate::modular_flavor::{run_modular_flavor_audit, ModularFlavorAudit};
use crate::strong_cp_higgs::{run_strong_cp_higgs_audit, StrongCpHiggsAudit};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub spin10_rge: Spin10RgeAudit,
    pub modular_flavor: ModularFlavorAudit,
    pub strong_cp_higgs: StrongCpHiggsAudit,
    pub dark_matter: DarkMatterAudit,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let payload = AuditPayload {
        crate_name: "spin10-unification-modular-flavor-and-strong-cp".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        spin10_rge: run_spin10_rge_audit(),
        modular_flavor: run_modular_flavor_audit(),
        strong_cp_higgs: run_strong_cp_higgs_audit(),
        dark_matter: run_dark_matter_audit(),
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
    fn test_spin10_rge_determinants_and_super_k_classification() {
        let audit = run_spin10_rge_audit();
        assert!(audit.sm_big_b_verified);
        assert_eq!(audit.single_step.b_sm_exact, "115/218");
        assert!(audit.single_step.delta3_at_m12 < -5.5);
        assert!(audit.single_step.minimal_su5_tau_p_yr < 3.0e24);

        let uv16 = audit
            .pure_sm_uv_spread
            .iter()
            .find(|r| (r.log10_mu_gev - 16.0).abs() < 1e-9)
            .unwrap();
        assert!((uv16.relative_spread_percent - 18.44).abs() < 0.05);

        let by_key = |k: &str| audit.chains.iter().find(|c| c.key == k).unwrap();
        // Negative-determinant no-go chains
        assert_eq!(by_key("G_3211_126").det_exact, "-23/15");
        assert!(!by_key("G_3211_126").det_positive);
        assert!(!by_key("G_3211_126").physical_hierarchy);
        assert_eq!(by_key("Flipped_SU5").det_exact, "-989/15");
        assert!(!by_key("Flipped_SU5").det_positive);
        assert!(!by_key("Flipped_SU5").physical_hierarchy);

        // Excluded D-parity and 16_H chains
        for k in [
            "G_422D_126_real10",
            "G_422D_126_cplx10",
            "G_422_16_real10",
            "G_3221D_126_real10",
        ] {
            let row = by_key(k);
            assert!(row.physical_hierarchy, "{k} should be physical");
            assert!(!row.survives_super_k, "{k} must be excluded by Super-K");
            assert!(row.max_residual.unwrap() < 1e-12);
        }

        // Exactly four surviving minimal configurations (G_422 and G_3221 without D-parity)
        let survivors: Vec<&str> = audit
            .chains
            .iter()
            .filter(|c| c.survives_super_k)
            .map(|c| c.key.as_str())
            .collect();
        assert_eq!(
            survivors,
            vec![
                "G_422_126_real10",
                "G_422_126_cplx10",
                "G_3221_126_real10",
                "G_3221_126_cplx10"
            ]
        );
        assert!((by_key("G_3221_126_cplx10").two_loop_ms_log10_mi.unwrap() - 9.485).abs() < 0.005);
        assert!((by_key("G_3221_126_cplx10").two_loop_ms_log10_mu.unwrap() - 16.188).abs() < 0.005);
    }

    #[test]
    fn test_a4_syzygy_gcp_jarlskog_and_seesaw_flip() {
        let mf = run_modular_flavor_audit();
        assert!(mf.st_eigenbasis_max_err < 1e-14);
        assert!(mf.cayley.max_syzygy_residual < 1e-13);
        assert!((mf.cayley.kappa - 2.5810565398).abs() < 1e-8);
        assert!((mf.cayley.c2_c0_over_c1_sq + 0.5).abs() < 1e-10);
        assert!((mf.cayley.c03_c0_sq_over_c1_cu - (1.0 / 3.0)).abs() < 1e-9);
        assert!((mf.cayley.c14_c0_cu_over_c1_p4 - (1.0 / 6.0)).abs() < 1e-8);
        assert!(mf.cayley.abs_c25 < 1e-9);
        assert!((mf.cayley.abs_kappa4_over_kappa - 2.0).abs() < 1e-9);

        // Generalized CP exact vanishing on CP-conserving rays phi = 0, pi/3
        let cp_zero = mf
            .gcp_ckm_rows
            .iter()
            .find(|r| (r.phi_over_pi - 0.0).abs() < 1e-9)
            .unwrap();
        let cp_third = mf
            .gcp_ckm_rows
            .iter()
            .find(|r| (r.phi_over_pi - 1.0 / 3.0).abs() < 1e-9)
            .unwrap();
        assert!(cp_zero.j_cp.abs() < 1e-15);
        assert!(cp_third.j_cp.abs() < 1e-15);

        // Single-modulus linear-weight tension > 13x
        assert!(mf.single_modulus_tension.linear_tension_ratio > 13.1);
        assert!(mf.single_modulus_tension.quartic_tension_ratio < 1.8);

        // Self-dual tau = i spectrum and universal determinant identity
        assert!(mf.max_det_identity_err < 1e-12);
        assert!((mf.self_dual_eigs[0] + mf.self_dual_exact_lambda).abs() < 1e-12);
        assert!(mf.self_dual_eigs[1].abs() < 1e-12);
        assert!((mf.self_dual_eigs[2] - mf.self_dual_exact_lambda).abs() < 1e-12);

        // Weinberg NO fails (> 0.35), Weinberg IO gives ~100 meV, Type-I seesaw NO hits r = 0.0295
        assert!(mf.neutrino_scans[0].ratio_r > 0.35);
        assert!((mf.neutrino_scans[1].sum_m_nu_mev - 100.0).abs() < 1.0);
        assert!((mf.neutrino_scans[2].ratio_r - 0.02951).abs() < 0.0005);
        assert!((mf.neutrino_scans[2].sum_m_nu_mev - 76.2).abs() < 0.5);
    }

    #[test]
    fn test_nelson_barr_higgs_stability_and_sequestration_no_go() {
        let scp = run_strong_cp_higgs_audit();
        assert!(scp.tree_level_theta_bar.abs() < 1e-15);
        assert!(scp.block_inverse_rel_err < 1e-13);
        assert!(scp.light_quark_sin_cp_phase.abs() > 0.04);
        assert!((scp.pv_i1_at_1 - 0.5).abs() < 1e-12);
        assert!((scp.benchmark_portal_ceiling - 7.366e-8).abs() < 2.0e-10);
        assert!((scp.two_loop_g_max - 0.1848).abs() < 0.001);

        // Negative controls: lambda = 0.1 and 1e-3 fail nEDM by > 10^4x
        assert!(!scp.portal_rows[0].passes_nedm);
        assert!(scp.portal_rows[0].ratio_to_nedm > 1.0e6);
        assert!(!scp.portal_rows[1].passes_nedm);
        assert!(scp.portal_rows[1].ratio_to_nedm > 1.0e4);

        // 2-loop SM Higgs instability at PDG central
        let central = &scp.higgs_sensitivity_rows[0];
        assert!(!central.stable);
        assert!((central.log10_inst.unwrap() - 10.2177).abs() < 0.01);
        assert!((central.lam_min - (-0.012695)).abs() < 0.0005);

        // Pati-Salam central fails below M_I; G_3221 stabilizes; > 10^11x incompatibility gap
        assert!(scp.threshold_rows[4].delta_lam_min.is_none());
        assert!(scp.threshold_rows[5].delta_lam_min.is_some());
        assert!(scp.sequestration_incompatibility_gap > 1.0e11);
    }

    #[test]
    fn test_dark_matter_freezeout_and_lz2024_controls() {
        let dm = run_dark_matter_audit();
        assert!((dm.thermal_doublet_mass_gev - 1104.3).abs() < 1.0);
        assert!((dm.thermal_doublet_omega_h2 - 0.1200).abs() < 1e-4);
        assert!((dm.thermal_doublet_delta_m_kin_kev - 374.4).abs() < 1.0);

        // All 4 Dirac negative controls MUST fail LZ 2024-2025
        let neg_ctrls: Vec<_> = dm
            .benchmarks
            .iter()
            .filter(|b| b.is_negative_control)
            .collect();
        assert_eq!(neg_ctrls.len(), 4);
        for nc in neg_ctrls {
            assert!(!nc.passes_lz, "{} must fail LZ", nc.label);
            assert!(nc.ratio_to_lz > 3.5);
        }

        // All 4 inelastic Majorana benchmarks MUST pass LZ 2024-2025
        let pos_bench: Vec<_> = dm
            .benchmarks
            .iter()
            .filter(|b| !b.is_negative_control)
            .collect();
        assert_eq!(pos_bench.len(), 4);
        for pb in &pos_bench {
            assert!(pb.passes_lz, "{} must pass LZ", pb.label);
        }
        assert!(pos_bench[0].ratio_to_lz < 1.0 / 35.0);
        assert_eq!(dm.coannihilation_window.len(), 5);
    }

    #[test]
    fn test_exact_byte_determinism() {
        let a = run_full_audit(false);
        let b = run_full_audit(false);
        assert_eq!(a.payload_sha256, b.payload_sha256);
    }
}
