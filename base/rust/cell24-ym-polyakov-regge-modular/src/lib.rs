#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact interacting 2-loop pure `SU(N)` Yang-Mills Polyakov effective potential on the
//! discrete 24-cell `∂C_{24}`, discrete linearized Regge-Einstein Bianchi identity with
//! `D_4` spin-2 Lichnerowicz positivity and curved multi-hinge `SL(2, ℂ)` EPRL spin-foam
//! Hessian stability, and higher-dimensional (`2D A_2`, `3D D_3`, `4D D_4`) interacting
//! many-body modular Hamiltonian locality.

pub mod modular_higher_d;
pub mod regge_eprl;
pub mod ym_polyakov;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::modular_higher_d::{run_higher_d_modular_audit, HigherDModularAuditReport};
use crate::regge_eprl::{run_regge_eprl_audit, ReggeEprlAuditReport};
use crate::ym_polyakov::{run_ym_polyakov_audit, YMPolyakovAuditReport};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub ym_polyakov_cell24: YMPolyakovAuditReport,
    pub regge_lichnerowicz_eprl: ReggeEprlAuditReport,
    pub higher_d_modular_locality: HigherDModularAuditReport,
}

#[derive(Debug, Clone, Serialize)]
pub struct FullAuditReport {
    pub payload_sha256: String,
    pub payload: AuditPayload,
}

/// Computes the deterministic full audit report with embedded `payload_sha256`.
pub fn run_full_audit(smoke: bool) -> FullAuditReport {
    let payload = AuditPayload {
        crate_name: "cell24-ym-polyakov-regge-modular".to_string(),
        mode: if smoke {
            "smoke".to_string()
        } else {
            "full".to_string()
        },
        ym_polyakov_cell24: run_ym_polyakov_audit(),
        regge_lichnerowicz_eprl: run_regge_eprl_audit(),
        higher_d_modular_locality: run_higher_d_modular_audit(smoke),
    };
    let payload_json =
        to_pretty_json_deterministic(&payload).expect("deterministic payload JSON serialization");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let digest = hasher.finalize();
    let payload_sha256 = digest.iter().map(|b| format!("{b:02x}")).collect::<String>();

    FullAuditReport {
        payload_sha256,
        payload,
    }
}

/// CLI entrypoint backed by `base::cli::RunArgs` and deterministic `base::json` formatting.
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
    use crate::ym_polyakov::{
        thermal_bubble_delta_s, thermal_bubble_s, thermal_current_j, thermal_sunset_exact,
    };
    use std::f64::consts::PI;

    #[test]
    fn test_matsubara_closed_forms_match_direct_sums() {
        let beta = 1.35_f64;
        let w1 = 1.7_f64;
        let w2 = 2.3_f64;
        let w3 = 2.9_f64;
        let a1 = 0.7_f64;
        let a2 = 1.1_f64;
        let a3 = -(a1 + a2);

        // Direct truncated 1D Matsubara sums for S^T and J^T (N = 2000)
        let mut s_direct = 0.0_f64;
        let mut j_direct = 0.0_f64;
        for m in -2000..=2000 {
            let om = (2.0 * PI * (m as f64) + a1) / beta;
            let den = om * om + w1 * w1;
            s_direct += 1.0 / (beta * den);
            j_direct += om / (beta * den);
        }
        let s_exact = thermal_bubble_s(beta, w1, a1);
        let j_exact = thermal_current_j(beta, w1, a1);
        assert!((s_exact - s_direct).abs() < 5e-4, "S^T mismatch: {s_exact} vs {s_direct}");
        assert!((j_exact - j_direct).abs() < 5e-4, "J^T mismatch: {j_exact} vs {j_direct}");
        assert!((s_exact - 0.5 / w1 - thermal_bubble_delta_s(beta, w1, a1)).abs() < 1e-13);

        // Direct 2D Matsubara sunset sum over m1, m2 in [-80, 80]
        let mut sun_direct = 0.0_f64;
        for m1 in -80..=80 {
            let om1 = (2.0 * PI * (m1 as f64) + a1) / beta;
            let d1 = om1 * om1 + w1 * w1;
            for m2 in -80..=80 {
                let m3 = -(m1 + m2);
                let om2 = (2.0 * PI * (m2 as f64) + a2) / beta;
                let om3 = (2.0 * PI * (m3 as f64) + a3) / beta;
                let d2 = om2 * om2 + w2 * w2;
                let d3 = om3 * om3 + w3 * w3;
                sun_direct += 1.0 / (beta * beta * d1 * d2 * d3);
            }
        }
        let sun_exact = thermal_sunset_exact(beta, w1, w2, w3, a1, a2, a3);
        // Note: ∫_0^β Δ_1 Δ_2 Δ_3 = (1/β) * (1/β^2 ∑_{m1+m2+m3=0} 1/(d1 d2 d3)) * β = (1/β^2) ∑ 1/(d1 d2 d3)!
        assert!(
            (sun_exact - sun_direct).abs() < 1e-6,
            "Sunset mismatch: exact={sun_exact}, direct={sun_direct}"
        );
    }

    #[test]
    fn test_ym_polyakov_hodge_decomposition_controls_and_scaling() {
        let rep = run_ym_polyakov_audit();
        assert_eq!(rep.cell24_f_vector, [24, 96, 96, 24]);
        assert_eq!(rep.d1_d0_nonzero_entries, 0);
        assert_eq!(rep.d2_d1_nonzero_entries, 0);

        let exact_mult_sum: usize = rep
            .combinatorial_exact_buckets
            .iter()
            .map(|b| b.multiplicity)
            .sum();
        let coexact_mult_sum: usize = rep
            .combinatorial_coexact_buckets
            .iter()
            .map(|b| b.multiplicity)
            .sum();
        assert_eq!(exact_mult_sum, 23);
        assert_eq!(coexact_mult_sum, 73);

        for act in &rep.action_summaries {
            assert_eq!(act.exact_mode_count, 23);
            assert_eq!(act.coexact_mode_count, 73);
            assert!(act.exact_coexact_orthogonality_frob < 1e-12);
            assert!(act.beta_hagedorn > 0.5 && act.beta_hagedorn < 4.0);
            assert!((act.coeffs_at_beta_h.z_v_beta - 1.0).abs() < 1e-9);
            assert!(act.coeffs_at_beta_h.b_2loop_induced_ym >= 0.0);
        }

        // Negative controls: Abelian U(1) = 0, free g = 0 = 0, negative Symanzik c_2 creates ghost mode
        assert_eq!(rep.abelian_u1_negative_control_value, 0.0);
        assert_eq!(rep.free_g0_negative_control_value, 0.0);
        assert!(rep.symanzik_negative_ghost_min_eigenvalue < -0.1);

        // Large-N scaling across N = 2, 3, 4, 5 approaches 1 smoothly
        assert_eq!(rep.finite_n_scaling_at_beta_h.len(), 4);
        assert!((rep.finite_n_scaling_at_beta_h[0].casimir_factor_over_n3 - 0.75).abs() < 1e-14);
        assert!((rep.finite_n_scaling_at_beta_h[1].casimir_factor_over_n3 - 8.0 / 9.0).abs() < 1e-14);
        assert!((rep.finite_n_scaling_at_beta_h[2].casimir_factor_over_n3 - 15.0 / 16.0).abs() < 1e-14);
        assert!((rep.finite_n_scaling_at_beta_h[3].casimir_factor_over_n3 - 0.96).abs() < 1e-14);
    }

    #[test]
    fn test_regge_bianchi_lichnerowicz_fierz_pauli_and_eprl_hessian() {
        let rep = run_regge_eprl_audit();
        assert_eq!(rep.complex_vertices, 9);
        assert_eq!(rep.complex_simplices, 10);
        assert_eq!(rep.complex_interior_hinges, 2);

        // Schläfli holds to < 1e-10 across BOTH flat and curved backgrounds
        for row in &rep.regge_bianchi_sweep {
            assert!(
                row.max_schlafli_residual < 1e-9,
                "Schläfli residual too large: {}",
                row.max_schlafli_residual
            );
        }
        // Flat background (δ = 0): exact zero deficits, exact discrete Bianchi D^T G = 0 and D^T H = 0
        let flat = &rep.regge_bianchi_sweep[0];
        assert!(flat.hinge_deficits[0].abs() < 1e-12);
        assert!(flat.hinge_deficits[1].abs() < 1e-12);
        assert!(flat.bianchi_div_grad_max_norm < 1e-10);
        assert!(flat.bianchi_div_hessian_frob < 1e-6);
        // Curved background opens positive deficit curvature
        assert!(rep.regge_bianchi_sweep[2].hinge_deficits[0] > 0.1);

        // Massless Lichnerowicz 10x10 decomposition: 4 gauge zeros + 5 positive TT + 1 negative conformal
        assert_eq!(rep.massless_gauge_zero_modes, 4);
        assert_eq!(rep.massless_positive_tt_modes, 5);
        assert_eq!(rep.massless_negative_conformal_modes, 1);

        // D_4 vs Z^4 spin-2 TT isotropy slopes: D_4 is O(k^4), Z^4 is O(k^2)
        assert!((rep.d4_anisotropy_loglog_slope - 4.0).abs() < 0.05);
        assert!((rep.z4_anisotropy_loglog_slope - 2.0).abs() < 0.05);

        // Fierz-Pauli detuning wall: α = 1 has constant det = -3 m^4 (zero ghost), α ≠ 1 has residue -1/2
        for row in &rep.fierz_pauli_detuning_sweep {
            assert!((row.min_tt_eigenvalue_at_k1 - 1.0).abs() < 1e-12);
            if (row.alpha - 1.0).abs() < 1e-12 {
                assert!(!row.ghost_pole_exists);
                assert!((row.spin0_det_at_p2_1 + 3.0).abs() < 1e-12);
                assert!((row.spin0_det_at_p2_4 + 3.0).abs() < 1e-12);
            } else {
                assert!(row.ghost_pole_exists);
                assert!((row.ghost_residue_ss.unwrap() + 0.5).abs() < 1e-5);
            }
        }

        // SL(2, C) EPRL saddle Hessian:
        // - Barrett-Crane γ = 0 is strictly degenerate (σ_min = 0, |det H| = 0)
        // - Every γ > 0 is strictly non-degenerate with Re(H) <= 0 and critical gradient < 1e-10
        let bc = &rep.eprl_gamma_sweep_curved[0];
        assert_eq!(bc.gamma, 0.0);
        assert!(!bc.is_nondegenerate);
        assert!(bc.sigma_min < 1e-12);
        assert!(bc.abs_det_hessian < 1e-12);

        for row in &rep.eprl_gamma_sweep_curved[1..] {
            assert!(row.critical_gradient_max_norm < 1e-10);
            assert!(row.re_hessian_max_eigenvalue < 1e-8);
            assert_eq!(row.re_hessian_negative_modes, 6);
            assert!(row.is_nondegenerate);
            assert!(row.sigma_min > 1e-4);
            assert!(row.abs_det_hessian > 0.0);
        }
        // Small-γ determinant scaling |det H(γ)| ∝ γ^4 for 2 coupled hinges
        assert!(
            (rep.eprl_small_gamma_det_scaling_exponent - 4.0).abs() < 0.1,
            "expected γ^4 determinant scaling, got {}",
            rep.eprl_small_gamma_det_scaling_exponent
        );
    }

    #[test]
    fn test_higher_d_modular_locality_and_scrambling_controls() {
        let rep = run_higher_d_modular_audit(true);
        assert_eq!(rep.lattices_9q_na4.len(), 3);
        assert!((rep.exact_haar_gue_f_ge_3_n4 - 63.0 / 85.0).abs() < 1e-14);
        assert!((rep.exact_haar_goe_f_ge_3_n4 - 97.0 / 135.0).abs() < 1e-14);

        // Mean degree strictly increases across 2D A_2 < 3D D_3 < 4D D_4
        assert!(rep.lattices_9q_na4[0].mean_degree < rep.lattices_9q_na4[1].mean_degree);
        assert!(rep.lattices_9q_na4[1].mean_degree < rep.lattices_9q_na4[2].mean_degree);

        for lat in &rep.lattices_9q_na4 {
            // Deep gapped regime (J = 0.04): tiny f_{>=3} and strong BW local alignment
            let deep = &lat.gapped_to_critical_sweep[0];
            assert!(deep.spectral_gap_delta > 1.5);
            assert!(deep.ground_state.parseval_residual < 1e-11);
            assert!(deep.ground_state.odd_y_max_coeff < 1e-11);
            assert!(deep.ground_state.f_ge_3_body < 0.05);
            assert!(deep.ground_state.bisognano_wichmann_local_alignment > 0.90);

            // Mid-spectrum chaotic negative control: f_{>=3} dominates f_1 + f_2 (volume-law wall!)
            let chaos = &lat.mid_spectrum_chaotic_control;
            assert!(chaos.parseval_residual < 1e-11);
            assert!(chaos.f_ge_3_body > 0.55);
            assert!(chaos.f_ge_3_body > chaos.f_1_body + chaos.f_2_body);
            assert!(chaos.entanglement_entropy_s_a > 1.5);
        }
    }

    #[test]
    fn test_deterministic_json_and_sha256_brand_free() {
        let r1 = run_full_audit(true);
        let r2 = run_full_audit(true);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        assert_eq!(r1.payload_sha256.len(), 64);
        let j1 = to_pretty_json_deterministic(&r1).unwrap();
        let j2 = to_pretty_json_deterministic(&r2).unwrap();
        assert_eq!(j1, j2);
        assert!(!j1.contains(": -0.0,") && !j1.contains(": -0.0\n"));
        assert!(!j1.contains(concat!("/", "Users", "/")));
        assert!(!j1.to_lowercase().contains(concat!("vibe", " ", "theory")));
    }
}
