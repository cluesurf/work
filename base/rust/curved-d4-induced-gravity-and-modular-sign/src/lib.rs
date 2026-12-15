#![forbid(unsafe_code)]
#![deny(warnings)]

//! Curved four-dimensional induced Einstein-Hilbert gravity, simultaneous Seeley-DeWitt
//! `(a_0, a_1, a_2)` spin-sign and Weyl-ghost obstructions, four-dimensional simplicial
//! `F_4`-bipyramid Regge-Hodge spectral identities, discrete Donnelly-Wall gauge edge modes,
//! and curved Gaussian versus interacting `lambda phi^4` modular Hamiltonians.
//!
//! Strictly deterministic (`zero PRNG`), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

pub mod donnelly_wall;
pub mod modular_jacobson;
pub mod seeley_dewitt;
pub mod simplicial_4d_regge;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::donnelly_wall::{run_donnelly_wall_audit, DonnellyWallAudit};
use crate::modular_jacobson::{run_modular_jacobson_audit, ModularJacobsonAudit};
use crate::seeley_dewitt::{run_seeley_dewitt_audit, SeeleyDeWittAudit};
use crate::simplicial_4d_regge::{run_simplicial_4d_regge_audit, Simplicial4DReggeAudit};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub seeley_dewitt: SeeleyDeWittAudit,
    pub simplicial_4d_regge: Simplicial4DReggeAudit,
    pub donnelly_wall: DonnellyWallAudit,
    pub modular_jacobson: ModularJacobsonAudit,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let payload = AuditPayload {
        crate_name: "curved-d4-induced-gravity-and-modular-sign".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        seeley_dewitt: run_seeley_dewitt_audit(),
        simplicial_4d_regge: run_simplicial_4d_regge_audit(smoke),
        donnelly_wall: run_donnelly_wall_audit(smoke),
        modular_jacobson: run_modular_jacobson_audit(smoke),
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
    fn test_seeley_dewitt_12_manifold_spectral_oracle() {
        let sd = run_seeley_dewitt_audit();
        assert_eq!(sd.manifold_checks.len(), 12);
        assert!(sd.max_a2_error < 6.0e-6, "max_a2_error={}", sd.max_a2_error);
        for check in &sd.manifold_checks {
            assert!((check.numeric_a0 - check.exact_a0).abs() < 1e-6);
            assert!((check.numeric_a1 - check.exact_a1).abs() < 1e-6);
            assert!(check.a2_abs_error < 6.0e-6);
        }
    }

    #[test]
    fn test_conformal_r2_vanishing_negative_control() {
        let sd = run_seeley_dewitt_audit();
        // On S^3 x S^1 (C^2 = E_4 = 0, R^2 = 36): minimal scalar has a_2 = +1/2,
        // whereas conformal scalar (xi = 1/6), Weyl fermion, and gauge vector all vanish.
        let s3_min = sd
            .manifold_checks
            .iter()
            .find(|c| c.manifold == "S^3 x S^1" && c.spin_field == "scalar_xi0")
            .unwrap();
        assert!((s3_min.numeric_a2 - 0.5).abs() < 1e-6);
        let s3_conf: Vec<_> = sd
            .manifold_checks
            .iter()
            .filter(|c| c.manifold == "S^3 x S^1" && c.spin_field != "scalar_xi0")
            .collect();
        assert_eq!(s3_conf.len(), 3);
        for c in s3_conf {
            assert_eq!(c.exact_a2, 0.0);
            assert!(c.numeric_a2.abs() < 1e-7);
        }
    }

    #[test]
    fn test_hofman_maldacena_and_sm_sign_flip_thresholds() {
        let sd = run_seeley_dewitt_audit();
        assert_eq!(sd.spectrum_obstructions.len(), 12);
        for row in &sd.spectrum_obstructions {
            assert!(row.c_tot_f64 > 0.0);
            assert!(row.a_tot_f64 > 0.0);
            assert!(row.a_over_c_ratio >= 1.0 / 3.0 - 1e-12);
            assert!(row.a_over_c_ratio <= 31.0 / 18.0 + 1e-12);
            if row.a0_supertrace == 0 {
                assert!(row.a_over_c_ratio >= 0.5 - 1e-12);
                assert!(row.a_over_c_ratio <= 1.5 + 1e-12);
            }
        }
        let sm = sd
            .spectrum_obstructions
            .iter()
            .find(|r| r.label == "sm_minimal")
            .unwrap();
        assert_eq!(sm.xi_crit, "1/24");
        assert_eq!(sm.a0_supertrace, -62);
        let sm_nu = sd
            .spectrum_obstructions
            .iter()
            .find(|r| r.label == "sm_3nuR")
            .unwrap();
        assert_eq!(sm_nu.xi_crit, "1/6");
        let two_hdm = sd
            .spectrum_obstructions
            .iter()
            .find(|r| r.label == "two_higgs_doublet_sm")
            .unwrap();
        assert_eq!(two_hdm.xi_crit, "5/48");
    }

    #[test]
    fn test_universal_tachyonic_ghost_bounds_and_seesaw_ceiling() {
        let sd = run_seeley_dewitt_audit();
        for row in &sd.spectrum_obstructions {
            assert!(row.m_tach_sq_over_lambda_sq_ln1_xi0 <= 5.0 + 1e-12);
            if row.a0_supertrace == 0 {
                assert!(row.m_tach_sq_over_lambda_sq_ln1_xi0 <= 3.0 + 1e-12);
            }
        }
        // Negative control: SU(5), SO(10), and N=1 vector multiplet are repulsive (W_spin < 0)
        for label in &["su5_minimal", "so10_minimal", "n1_vector_multiplet"] {
            let row = sd
                .spectrum_obstructions
                .iter()
                .find(|r| r.label == *label)
                .unwrap();
            assert!(row.m_tach_sq_over_lambda_sq_ln1_xi0 < 0.0);
            assert!(row.m_tach_over_lambda_ln1_xi0.is_none());
        }
        // Exact xi < 0 Higgs-scalaron seesaw tradeoff
        for row in sd
            .seesaw_negative_xi_curve
            .iter()
            .filter(|r| r.label == "sm_minimal" && r.xi < 0.0)
        {
            assert!(row.product_sq <= row.asymptotic_product_ceiling + 1e-15);
            if row.m_tach_over_lambda >= 1.0 {
                assert!(row.m_scalaron_over_lambda < 1.0);
            }
        }
        let mssm_far = sd
            .seesaw_negative_xi_curve
            .iter()
            .find(|r| r.label == "mssm_unbroken" && (r.xi + 1000.0).abs() < 1e-9)
            .unwrap();
        assert!((mssm_far.ratio_to_ceiling - 1.0).abs() < 1e-3);
        assert!(mssm_far.m_tach_over_lambda > 1.0);
        assert!(mssm_far.m_scalaron_over_lambda < 1.0);
    }

    #[test]
    fn test_simplicial_4d_f4_bipyramid_f_vector_and_coboundary_nilpotency() {
        let c = simplicial_4d_regge::Simplicial4Complex::build_f4_bipyramid_s4();
        assert_eq!(c.base_coords.len(), 50);
        assert_eq!(c.edges.len(), 336);
        assert_eq!(c.faces.len(), 864);
        assert_eq!(c.tets.len(), 960);
        assert_eq!(c.simplices4.len(), 384);
        assert_eq!(5 * c.simplices4.len(), 2 * c.tets.len());
        assert_eq!(c.nilpotency_errors, [0, 0, 0]);
    }

    #[test]
    fn test_simplicial_4d_schlafli_mckean_singer_and_ghost_cancellation() {
        let r4 = run_simplicial_4d_regge_audit(true);
        assert_eq!(r4.euler_char_4d, 2);
        assert!(r4.schlafli_sum_a_deps_eps_err.abs() < 1e-8);
        assert!(r4.schlafli_sum_a_deps_h_err.abs() < 5e-8);
        let row0 = &r4.regge_rows[0];
        assert_eq!(row0.betti_4d, Some([1, 0, 0, 0, 1]));
        assert!(row0.mckean_singer_chi_err_t025.unwrap() < 1e-11);
        for row in &r4.regge_rows {
            assert!(row.exact_ghost_cancel_max_diff < 1e-12);
        }
    }

    #[test]
    fn test_simplicial_4d_coarse_polytope_uv_sign_inversion() {
        let r4 = run_simplicial_4d_regge_audit(true);
        let t005 = &r4.curvature_response_c1_eps[0];
        assert!((t005.t - 0.05).abs() < 1e-12);
        assert!(t005.c1_scalar_xi0 < -0.20);
        assert!(t005.c1_scalar_xi1_6 < t005.c1_scalar_xi0);
        assert!(t005.c1_scalar_xi1_2 < t005.c1_scalar_xi1_6);
        assert!(t005.xi_zero_crossing_4d < 0.0);
    }

    #[test]
    fn test_donnelly_wall_cell24_center_accounting_and_schur_positivity() {
        let dw = run_donnelly_wall_audit(true);
        for r in &dw.cell24_ball_cut {
            assert_eq!(r.n_edges_a, 20);
            assert_eq!(r.n_bulk_modes, 12);
            assert_eq!(r.n_interior_gauss_null, 1);
            assert_eq!(r.n_edge_center_modes, 7);
            assert!(r.min_symplectic_nu_bulk > 0.5);
            assert!(r.s_bulk_maxwell > 0.35);
            assert!(r.s_edge_compact_g01 > 0.0);
        }
        for r in &dw.cell24_hemisphere_cut {
            assert_eq!(r.n_edges_a, 32);
            assert_eq!(r.n_bulk_modes, 21);
            assert_eq!(r.n_interior_gauss_null, 1);
            assert_eq!(r.n_edge_center_modes, 10);
            assert!(r.min_symplectic_nu_bulk > 0.5);
        }
        assert!(dw.cell24_hemisphere_ds_bulk_darea > 0.0);
        assert!(dw.cell24_hemisphere_ds_edge_darea > 0.0);
        assert!(dw.cell24_hemisphere_ds_scalar_darea > 0.0);
        // Anisotropic ball cut negative response control
        assert!(dw.cell24_ball_ds_bulk_darea < 0.0);
        assert!(dw.cell24_ball_ds_edge_darea < 0.0);
    }

    #[test]
    fn test_donnelly_wall_elliptic_edge_law_and_kabat_bridge() {
        let dw = run_donnelly_wall_audit(true);
        let ell_best = dw
            .elliptic_edge_verification
            .iter()
            .find(|r| r.l_size == 64 && r.k_index == 4)
            .unwrap();
        assert!(ell_best.rel_err_vs_elliptic < 1e-11);
        for r in &dw.elliptic_edge_verification {
            assert!(r.rel_err_vs_elliptic < 1e-3);
            assert!(r.exact_lattice_sigma > 0.0);
        }
    }

    #[test]
    fn test_donnelly_wall_mutual_information_two_polarization_recovery() {
        let dw = run_donnelly_wall_audit(true);
        let mi = dw
            .mutual_information_maxwell_vs_2scalar
            .iter()
            .find(|r| r.l_size == 16 && r.buffer_d == 2)
            .unwrap();
        // Bulk alone misses ~1/3 of two-polarization mutual information; adding edge restores ~1.0
        assert!(mi.ratio_bulk_over_2scalar < 0.70);
        assert!((mi.ratio_total_over_2scalar - 1.0).abs() < 0.06);
    }

    #[test]
    fn test_curved_modular_first_law_relative_entropy_and_hankel_rindler() {
        let mj = run_modular_jacobson_audit(true);
        for r in &mj.cell24_ball_mass_xi_sweep {
            assert!(r.ds_a_darea_linear > 0.0);
            assert!(r.rel_entropy_d_eps004 > 0.0);
            assert!(r.d2s_a_deps2_minus_area_piece < 0.0);
        }
        // Monotone CFT convergence with zero f64 roundoff underflow
        let c8 = mj.cft_bw_continuum_scaling.iter().find(|r| r.l_size == 8).unwrap();
        let c12 = mj.cft_bw_continuum_scaling.iter().find(|r| r.l_size == 12).unwrap();
        let c16 = mj.cft_bw_continuum_scaling.iter().find(|r| r.l_size == 16).unwrap();
        for r in &[c8, c12, c16] {
            assert!(r.min_delta_eig > 1e-14, "L={} min_delta={:e}", r.l_size, r.min_delta_eig);
            assert!(r.f_nonloc_pi < 0.04);
            assert!(r.max_rel_err_vs_cft_sine < 0.065);
        }
        assert!(c8.beta0_rel_err_vs_cft > c12.beta0_rel_err_vs_cft);
        assert!(c12.beta0_rel_err_vs_cft > c16.beta0_rel_err_vs_cft);
        assert!(c16.beta0_rel_err_vs_cft < 0.002);
        // Large-mass Hankel-Rindler slope ratio 1 : 3 and O(1/m^2) nonlocal decay
        let m32 = mj
            .large_mass_unclamped_scaling
            .iter()
            .find(|r| (r.mass - 32.0).abs() < 1e-9)
            .unwrap();
        assert!((m32.beta1_over_beta0 - 3.0).abs() < 1e-3);
        assert!(m32.f_nonloc_pi_unclamped < 5e-4);
        assert!(m32.f_nonloc_phi_unclamped < 5e-7);
    }

    #[test]
    fn test_interacting_phi4_gaussian_negative_control_and_linear_defect() {
        let mj = run_modular_jacobson_audit(true);
        let lam0 = mj
            .state_weighted_phi4_audit
            .iter()
            .find(|r| r.lambda_phi4 == 0.0)
            .unwrap();
        let lam05 = mj
            .state_weighted_phi4_audit
            .iter()
            .find(|r| (r.lambda_phi4 - 0.5).abs() < 1e-9)
            .unwrap();
        let lam1 = mj
            .state_weighted_phi4_audit
            .iter()
            .find(|r| (r.lambda_phi4 - 1.0).abs() < 1e-9)
            .unwrap();
        // Negative control: free Gaussian lambda = 0 has < 0.05% defect
        assert!(lam0.state_weighted_non_gauss_defect < 1e-3);
        // Interacting linear growth
        assert!(lam05.state_weighted_non_gauss_defect > 0.15);
        assert!(lam1.state_weighted_non_gauss_defect > 0.30);
        assert!(lam0.d_rel_eps005 > 0.0 && lam05.d_rel_eps005 > 0.0 && lam1.d_rel_eps005 > 0.0);
        assert!(lam0.first_law_err_eps001 < 0.02 && lam1.first_law_err_eps001 < 0.02);
    }

    #[test]
    fn test_deterministic_payload_sha256_repeatability() {
        let a = run_full_audit(true);
        let b = run_full_audit(true);
        assert_eq!(a.payload_sha256, b.payload_sha256);
        assert_eq!(a.payload_sha256.len(), 64);
    }
}
