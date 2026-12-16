#![forbid(unsafe_code)]
#![deny(warnings)]

//! Four-dimensional `D_4` Yang-Mills mixed fundamental-adjoint Monte Carlo, multi-step Balaban
//! fluctuation coercivity and polymer contraction, interval-certified `SU(2)` center-vortex /
//! Hurwitz-blocking bounds, `{3,4,3,4}` arithmetic quotient flux landscapes, and zero-free-knob
//! UV coupling and radion hierarchy audits.
//!
//! Strictly deterministic (`ChaCha8Rng` seeded only where Monte Carlo is used; zero nondeterminism),
//! `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

pub mod balaban_multistep;
pub mod flux_landscape;
pub mod interval_vortex;
pub mod mixed_mc;
pub mod uv_audit;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::balaban_multistep::{run_balaban_multistep_audit, BalabanMultiStepAudit};
use crate::flux_landscape::{run_flux_landscape_audit, FluxLandscapeAudit};
use crate::interval_vortex::{run_interval_vortex_audit, IntervalVortexAudit};
use crate::mixed_mc::{run_mixed_action_mc_audit, MixedActionMcAudit};
use crate::uv_audit::{run_uv_coupling_hierarchy_audit, UvCouplingHierarchyAudit};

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
    pub mixed_action_mc: MixedActionMcAudit,
    pub balaban_multistep: BalabanMultiStepAudit,
    pub interval_vortex: IntervalVortexAudit,
    pub flux_landscape: FluxLandscapeAudit,
    pub uv_coupling_hierarchy: UvCouplingHierarchyAudit,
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
            id: "clay_4d_ym_mass_gap".to_string(),
            status: "open".to_string(),
            boundary: "Unconditional continuum 4D Yang-Mills mass gap remains open: the strong-coupling Kotecky-Preiss basin and perturbative multi-step Balaban regime remain separated by the explicit uncertified crossover window reported in interval_vortex.uncertified_crossover_window_d4.".to_string(),
        },
        OpenBoundaryNote {
            id: "bousso_polchinski_flux_selection".to_string(),
            status: "landscape_not_unique".to_string(),
            boundary: "Finite-index cusped {3,4,3,4} quotients generate a dense discrete Bousso-Polchinski cosmological-constant spectrum once J >= J_min(q), requiring environmental or dynamical membrane-nucleation selection rather than a zero-parameter prediction of Lambda_int.".to_string(),
        },
        OpenBoundaryNote {
            id: "uv_coupling_and_radion_hierarchy".to_string(),
            status: "residual_uv_input_required".to_string(),
            boundary: "Bare D_4 Villain self-dual coupling alpha_sd^{-1} = 2 fails to match alpha_em^{-1}(M_Z) and alpha_s(M_Z) under minimal 2-loop G_3221 running (requiring Delta alpha_GUT^{-1} > 43 or strong UV screening b_UV > 53), and fixed radion depths D_* = 13 or 2 D_* = 26 miss v / M_Pl by 4 to 6 orders of magnitude (nearest integer depths: D = 21 for v / M_Pl_red, D = 18 for v / M_GUT).".to_string(),
        },
    ];

    let payload = AuditPayload {
        crate_name: "d4-ym-multistep-balaban-flux-landscape".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        mixed_action_mc: run_mixed_action_mc_audit(smoke),
        balaban_multistep: run_balaban_multistep_audit(),
        interval_vortex: run_interval_vortex_audit(),
        flux_landscape: run_flux_landscape_audit(),
        uv_coupling_hierarchy: run_uv_coupling_hierarchy_audit(),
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
    fn test_mixed_action_orbit1_rp_and_d4_mc_crossover() {
        let mc = run_mixed_action_mc_audit(true);
        assert_eq!(mc.lattice_size_l, 4);
        assert_eq!(mc.n_sites, 256);
        assert_eq!(mc.n_links, 3072);
        assert_eq!(mc.n_triangles, 8192);
        assert_eq!(mc.triangles_per_link, 8);
        assert!(mc.orbit1_zero_crossing_verified);

        // Positive beta_F >= 0, beta_A >= 0 yields all nonnegative character coefficients
        for row in &mc.character_positivity_rows {
            assert!(row.orbit1_rp_holds);
            if row.beta_f >= 0.0 && row.beta_a >= 0.0 {
                assert!(row.all_spins_nonneg);
                assert!(row.orbit2_rp_holds);
            }
        }
        // Negative beta_A at beta_F = 0 breaks Orbit-II spin-1 positivity
        let neg_row = mc
            .character_positivity_rows
            .iter()
            .find(|r| r.beta_f == 0.0 && r.beta_a < 0.0)
            .unwrap();
        assert!(neg_row.c1 < 0.0);
        assert!(!neg_row.all_spins_nonneg);
        assert!(neg_row.orbit1_rp_holds);

        // Plaquette monotonicity along beta_F for pure fundamental beta_A = 0
        let fund_pts: Vec<&mixed_mc::MonteCarloPoint> = mc
            .mc_points
            .iter()
            .filter(|p| p.beta_a.abs() < 1e-12)
            .collect();
        assert!(fund_pts.len() >= 6);
        assert!(fund_pts.first().unwrap().avg_plaquette_fund < 0.35);
        assert!(fund_pts.last().unwrap().avg_plaquette_fund > 0.70);
    }

    #[test]
    fn test_balaban_multistep_5x_and_matched_scale_compounding() {
        let bal = run_balaban_multistep_audit();
        assert!((bal.kappa_d4 - 1.6).abs() < 1e-12);
        assert!((bal.kappa_z4 - 8.0).abs() < 1e-12);
        assert!((bal.single_step_kappa_ratio - 5.0).abs() < 1e-12);
        assert!((bal.matched_scale_kappa_ratio - 3.125).abs() < 1e-12);
        assert!((bal.combes_thomas_ratio_35_over_3 - 35.0 / 3.0).abs() < 1e-12);
        assert!((bal.large_field_action_ratio_5_over_3 - 5.0 / 3.0).abs() < 1e-12);
        assert!(bal.kp_continuum_extension_ratio > 1.68);
        assert_eq!(bal.compounding_rows.len(), 10);
        assert_eq!(bal.compounding_rows[9].per_step_ratio_5_pow_k, 9_765_625);
        assert!(bal.compounding_rows[9].matched_scale_ratio_25_over_8_pow_k > 88_800.0);
        assert!(bal.d4_fixed_point_ceiling < bal.z4_fixed_point_ceiling);
    }

    #[test]
    fn test_interval_certified_su2_bessel_and_hurwitz_contraction() {
        let iv = run_interval_vortex_audit();
        assert!(iv.all_grid_intervals_max_width < 1e-11);
        assert!(iv.all_grid_flows_enter_strong_coupling);
        assert_eq!(iv.hurwitz_max_spin_two_j, 40);
        assert!(iv.hurwitz_truncation_residual_40_vs_30_at_beta_3_2 < 1e-15);
        assert!(iv.hurwitz_intervals_40_vs_30_overlap_all_steps);
        assert!((iv.step1_contraction_max_beta_d4 - 1.8).abs() < 1e-12);
        assert!(iv.beta_strong_cert_d4_lo > 0.0093);
        assert!(iv.certified_kp_continuum_ratio_lo > 1.629);
        assert!(iv.uncertified_crossover_window_d4[0] < iv.uncertified_crossover_window_d4[1]);
        for row in &iv.coupling_rows {
            assert!(row.u_half.lo > 0.0 && row.u_half.hi < 1.0);
            assert!(row.u_1.hi < row.u_half.lo);
            assert!(row.vortex_free_energy_proxy_lo > 0.0);
            assert!(row.steps_to_u_half_below_0_01.is_some());
        }
    }

    #[test]
    fn test_coxeter3434_serre_euler_and_bousso_polchinski_landscape() {
        let fl = run_flux_landscape_audit();
        assert_eq!(fl.total_parabolic_subsets, 32);
        assert_eq!(fl.finite_parabolic_subsets, 30);
        assert_eq!(fl.infinite_parabolic_subsets, 2);
        assert_eq!(fl.vertex_figure_434_gram_det_exact, "0");
        assert_eq!(fl.orbifold_euler_char_exact, "1/1152");
        assert_eq!(fl.ideal_24cell_euler_char_exact, "1");
        assert!((fl.ideal_24cell_volume_4pi2_over_3 - 13.159_472_534_785_812).abs() < 1e-12);
        assert!(fl.orthant_sign_degeneracy_included);
        assert!(fl.q_crit_for_1e_minus_120_at_r1 > 0.052 && fl.q_crit_for_1e_minus_120_at_r1 < 0.055);
        assert_eq!(fl.j_min_for_q_0_03, Some(164));
        assert_eq!(fl.j_min_for_q_0_05, Some(342));
        assert_eq!(fl.j_min_for_q_0_10, None);
        assert_eq!(fl.optimal_j_for_q_0_05, 630);
        assert!(fl.optimal_log10_delta_lambda_q_0_05 < -137.0);
        assert_eq!(fl.optimal_j_for_q_0_10, 158);
        assert!(fl.optimal_log10_delta_lambda_q_0_10 > -36.0);
        for chk in &fl.direct_shell_checks {
            assert!(chk.actual_distinct_orthant_points > 50);
            assert!(chk.actual_strict_positive_orthant_points > 20);
            assert!(
                chk.actual_strict_positive_orthant_points as f64 <= chk.bp_orthant_asymptotic_expected * 1.15
                    && chk.actual_distinct_orthant_points as f64 >= chk.bp_orthant_asymptotic_expected * 0.85
            );
        }
    }

    #[test]
    fn test_uv_coupling_and_radion_hierarchy_brutal_honesty() {
        let uv = run_uv_coupling_hierarchy_audit();
        assert!(!uv.zero_free_knob_bare_sd2_matches_mz);
        assert!(!uv.zero_free_knob_d13_or_2d13_matches_v_over_mpl);
        let cplx = uv
            .unification_fits
            .iter()
            .find(|f| f.chain_key == "G_3221_126_cplx10")
            .unwrap();
        assert!(cplx.max_matching_residual < 1e-11);
        assert!((cplx.log10_mi_gev - 9.485).abs() < 0.02);
        assert!((cplx.log10_mgut_gev - 16.188).abs() < 0.02);
        assert!(cplx.alpha_gut_inv > 44.0 && cplx.alpha_gut_inv < 47.0);
        assert!(cplx.required_delta_alpha_gut_inv_from_sd2 > 42.0);
        assert!(cplx.bare_sd2_predicted_alpha_s_inv_1loop < -30.0);

        let d13 = uv.radion_depth_rows.iter().find(|r| r.depth_d == 13).unwrap();
        assert!(d13.ratio_to_v_over_mpl_reduced > 1.0e6);
        let d26 = uv.radion_depth_rows.iter().find(|r| r.depth_d == 26).unwrap();
        assert!(d26.ratio_to_v_over_mpl_reduced < 2.0e-4);
        let d21 = uv.radion_depth_rows.iter().find(|r| r.depth_d == 21).unwrap();
        assert!(d21.ratio_to_v_over_mpl_reduced > 0.7 && d21.ratio_to_v_over_mpl_reduced < 1.0);
    }

    #[test]
    fn test_bit_exact_determinism() {
        let a = run_full_audit(true);
        let b = run_full_audit(true);
        assert_eq!(a.payload_sha256, b.payload_sha256);
    }
}
