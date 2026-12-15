#![forbid(unsafe_code)]
#![deny(warnings)]

//! Reflection positivity, Hurwitz decimation, Balaban fluctuation coercivity, and
//! spectral-moment obstructions for four-dimensional Yang-Mills theory on the `D_4` lattice.
//!
//! Strictly deterministic (`zero PRNG`), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

pub mod balaban_coercivity;
pub mod d4_rp;
pub mod hurwitz_decimation;
pub mod kotecky_preiss;
pub mod spectral_moments;
pub mod tomboulis_obstruction;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::balaban_coercivity::{BalabanCoercivityAudit, run_balaban_coercivity_audit};
use crate::d4_rp::{D4ReflectionPositivityAudit, run_d4_reflection_positivity_audit};
use crate::hurwitz_decimation::{HurwitzDecimationAudit, run_hurwitz_decimation_audit};
use crate::kotecky_preiss::{
    KoteckyPreissAndMonopoleAudit, run_kotecky_preiss_and_monopole_audit,
};
use crate::spectral_moments::{
    SpectralMomentObstructionAudit, run_spectral_moment_obstruction_audit,
};
use crate::tomboulis_obstruction::{
    TomboulisObstructionAudit, run_tomboulis_obstruction_audit,
};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub d4_reflection_positivity: D4ReflectionPositivityAudit,
    pub kotecky_preiss_and_monopole: KoteckyPreissAndMonopoleAudit,
    pub hurwitz_decimation: HurwitzDecimationAudit,
    pub tomboulis_obstruction: TomboulisObstructionAudit,
    pub balaban_coercivity: BalabanCoercivityAudit,
    pub spectral_moment_obstruction: SpectralMomentObstructionAudit,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let payload = AuditPayload {
        crate_name: "d4-ym-mass-gap-and-crossover-bridge".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        d4_reflection_positivity: run_d4_reflection_positivity_audit(smoke),
        kotecky_preiss_and_monopole: run_kotecky_preiss_and_monopole_audit(smoke),
        hurwitz_decimation: run_hurwitz_decimation_audit(smoke),
        tomboulis_obstruction: run_tomboulis_obstruction_audit(smoke),
        balaban_coercivity: run_balaban_coercivity_audit(smoke),
        spectral_moment_obstruction: run_spectral_moment_obstruction_audit(),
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
    fn test_d4_reflection_positivity_dichotomy_and_negative_controls() {
        let rp = run_d4_reflection_positivity_audit(true);

        // Exact 24 W(F_4) normals = 12 Orbit I + 12 Orbit II; zero site-free midplanes.
        assert_eq!(rp.total_wf4_reflection_normals, 24);
        assert_eq!(rp.orbit_one_normal_count, 12);
        assert_eq!(rp.orbit_two_normal_count, 12);
        assert!(rp.all_24_normals_midplane_obstructed);
        assert!(rp.all_12_orbit_one_zero_crossings);
        assert!(rp.all_12_orbit_two_self_reflected_triangles);

        // Orbit II crossing link bounds 8 triangles whose 8 mirror vertices form a 3D cube (12 edges).
        assert_eq!(rp.orbit_two_cube_geometry.crossing_triangle_count, 8);
        assert_eq!(rp.orbit_two_cube_geometry.mirror_vertex_count, 8);
        assert_eq!(rp.orbit_two_cube_geometry.mirror_cube_edge_count, 12);
        assert!(rp.orbit_two_cube_geometry.all_mirror_vertices_on_plane);
        assert!(rp
            .orbit_two_cube_geometry
            .mirror_cube_degrees
            .iter()
            .all(|&d| d == 3));

        // Equatorial squares break Orbit II RP with 1144 non-self-reflected local crossing squares.
        let orb2_row = rp
            .representative_hyperplanes
            .iter()
            .find(|r| r.orbit_label == "orbit_2_short_site_0")
            .unwrap();
        assert_eq!(orb2_row.triangles_cross_nonself, 0);
        assert_eq!(orb2_row.squares_cross_nonself, 1144);

        // D_3 one-step glide V is non-Hermitian, while T_2 = V^T V >= 0 even at beta = -0.5.
        let beta05 = rp
            .d3_transfer_matrix_rows
            .iter()
            .find(|r| (r.beta - 0.5).abs() < 1e-12)
            .unwrap();
        assert!((beta05.asymmetry_ratio_v - 0.07425).abs() < 1e-4);
        assert!((beta05.trace_v_sq_over_vtv - 0.9881).abs() < 1e-3);
        for row in &rp.d3_transfer_matrix_rows {
            assert!(row.t2_positive_semidefinite);
        }

        // Negative control: Orbit II adjoint-baryon expectation at (1, -1) is strictly negative.
        assert!(rp.binary_octahedral_orthogonality_error < 1e-14);
        let neg_adj = rp
            .orbit_two_adjoint_baryon_rows
            .iter()
            .find(|r| (r.beta_fundamental - 1.0).abs() < 1e-12 && (r.beta_adjoint + 1.0).abs() < 1e-12)
            .unwrap();
        assert!(neg_adj.orbit_two_rp_violated);
        assert!(neg_adj.expectation_direct < -6.0e-5 && neg_adj.expectation_direct > -6.6e-5);
        assert!(neg_adj.formula_residual < 1e-15);

        // Positive control: Wilson (1, 0) gives strictly positive Orbit II expectation.
        let pos_wilson = rp
            .orbit_two_adjoint_baryon_rows
            .iter()
            .find(|r| (r.beta_fundamental - 1.0).abs() < 1e-12 && r.beta_adjoint.abs() < 1e-12)
            .unwrap();
        assert!(!pos_wilson.orbit_two_rp_violated);
        assert!(pos_wilson.expectation_direct > 1.3e-5);

        // Strict positive-plaquette (beta = 0) and Manton (beta = 0.5) violate c_j >= 0.
        let pp0 = rp
            .action_character_audit_rows
            .iter()
            .find(|r| r.action_name == "strict_positive_plaquette" && r.beta.abs() < 1e-12)
            .unwrap();
        assert!(!pp0.orbit_two_c_nonneg_holds);
        assert!((pp0.c_three_halves_over_c0 + 0.08488).abs() < 1e-4);
        let manton05 = rp
            .action_character_audit_rows
            .iter()
            .find(|r| r.action_name == "manton" && (r.beta - 0.5).abs() < 1e-12)
            .unwrap();
        assert!(!manton05.orbit_two_c_nonneg_holds);
        assert!(manton05.c_two_over_c0 < -4.0e-4);
    }

    #[test]
    fn test_kotecky_preiss_and_monopole_complex() {
        let kp = run_kotecky_preiss_and_monopole_audit(true);

        // Exact {3,3,4,3} per-site f-vector (1, 12, 32, 24, 3), chi = 0, flux density = 2.
        assert_eq!(kp.honeycomb.edges_per_site, 12);
        assert_eq!(kp.honeycomb.triangles_per_site, 32);
        assert_eq!(kp.honeycomb.tetrahedra_per_site, 24);
        assert_eq!(kp.honeycomb.tetrahedra_per_triangle, 3);
        assert_eq!(kp.honeycomb.euler_characteristic, 0);
        assert!(kp.honeycomb.flux_isotropy_max_error < 1e-14);
        assert!(kp.su2_sup_norm_identity_max_error < 1e-12);
        assert!(kp.su3_haar_normalization_error < 1e-13);

        // Sharp 1.689x matched-continuum KP radius extension for SU(2) and SU(3).
        assert!((kp.su2_continuum_extension_ratio - 1.6890).abs() < 5e-4);
        assert!((kp.su3_continuum_extension_ratio - 1.6893).abs() < 5e-4);

        // Pure SO(3) control (beta_F = 0) gives exact monopole condensation rho_mon = 1.
        let pure_adj = kp
            .monopole_ratio_rows
            .iter()
            .find(|r| r.beta_f_z4.abs() < 1e-12)
            .unwrap();
        assert!((pure_adj.rho_monopole_z4 - 1.0).abs() < 1e-12);
        assert!((pure_adj.rho_monopole_d4 - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_hurwitz_decimation_and_u1_zero_curvature_control() {
        let hd = run_hurwitz_decimation_audit(true);
        assert!(hd.all_integer_steps_nonnegative);

        // SU(2) large-beta shift converges to 1/6 (D4) and 1/4 (Z4).
        let d4_32 = hd
            .su2_rows
            .iter()
            .find(|r| r.lattice == "D4" && (r.beta_zero - 32.0).abs() < 1e-12)
            .unwrap();
        let z4_32 = hd
            .su2_rows
            .iter()
            .find(|r| r.lattice == "Z4" && (r.beta_zero - 32.0).abs() < 1e-12)
            .unwrap();
        assert!((d4_32.measured_hk_delta_beta - 1.0 / 6.0).abs() < 2e-3);
        assert!((z4_32.measured_hk_delta_beta - 1.0 / 4.0).abs() < 2e-3);
        assert_eq!(d4_32.wilson_steps_to_kp_basin, Some(188));
        assert_eq!(z4_32.wilson_steps_to_kp_basin, Some(127));

        // SU(3) shift converges toward 3/8 (D4) and 9/16 (Z4).
        let su3_d4 = hd
            .su3_rows
            .iter()
            .find(|r| r.lattice == "D4" && (r.beta_zero - 12.0).abs() < 1e-12)
            .unwrap();
        assert!((su3_d4.measured_hk_delta_beta - 0.375).abs() < 0.02);

        // Negative control: U(1) flat S^1 freezes exponentially (Delta beta < 1e-12 at beta = 8).
        let u1_8 = hd
            .u1_control_rows
            .iter()
            .find(|r| (r.beta_zero - 8.0).abs() < 1e-12)
            .unwrap();
        assert!(u1_8.d4_delta_beta.abs() < 1e-12);
        assert!(u1_8.z4_delta_beta.abs() < 1e-12);
    }

    #[test]
    fn test_tomboulis_fractional_r_and_overlap_obstructions() {
        let ob = run_tomboulis_obstruction_audit(true);

        // Exact spin-1 log coefficients: 0 at n=1, -2/3 at n=2, -38/27 at n=4.
        assert_eq!(ob.spin_one_log_coefficients[0].exact_rational, "0");
        assert_eq!(ob.spin_one_log_coefficients[1].exact_rational, "-2/3");
        assert_eq!(ob.spin_one_log_coefficients[3].exact_rational, "-38/27");

        // Exact rational negative-character witnesses.
        let find_w = |desc: &str| {
            ob.exact_rational_witnesses
                .iter()
                .find(|w| w.description == desc)
                .unwrap()
        };
        assert_eq!(find_w("D4 (n=2), r=1/4, j=1").exact_rational, "-1/72");
        assert_eq!(find_w("Z4 (n=4), r=1/2, j=1").exact_rational, "-11/162");
        assert_eq!(
            find_w("Z4 (n=4), r=3/2, j=5/2").exact_rational,
            "-273107/21870000"
        );
        assert_eq!(
            find_w("D4 (n=2), r=5/4, j=7/2").exact_rational,
            "-3805/65028096"
        );
        assert_eq!(
            find_w("D4 (n=2), r=3/2, j=9/2").exact_rational,
            "-159703/2449440000"
        );
        assert!(ob.integer_r2_all_positive_up_to_m10_d4);
        assert!(ob.integer_r2_all_positive_up_to_m10_z4);

        // Finite-beta fractional r=1.10 negativity and heat-kernel r=1.25 negativity vs r=2 control.
        let q800 = ob
            .finite_beta_quadrature_convergence
            .iter()
            .find(|r| r.quad_points == 800)
            .unwrap();
        assert!(q800.u_eleven_halves < -2.6e-11 && q800.u_eleven_halves > -2.75e-11);

        let hk_neg = ob
            .heat_kernel_fractional_rows
            .iter()
            .find(|r| (r.beta - 0.5).abs() < 1e-12 && (r.r_power - 1.25).abs() < 1e-12)
            .unwrap();
        assert!(hk_neg.has_negative_character);
        assert!(hk_neg.u_three_halves < -1.4e-6);

        let hk_pos = ob
            .heat_kernel_fractional_rows
            .iter()
            .find(|r| (r.beta - 0.5).abs() < 1e-12 && (r.r_power - 2.0).abs() < 1e-12)
            .unwrap();
        assert!(!hk_pos.has_negative_character);

        // Strict positivity and D4 compression of overlap gap across strong-to-crossover couplings.
        for row in ob
            .su2_overlap_gap_rows
            .iter()
            .chain(ob.su3_overlap_gap_rows.iter())
        {
            assert!(row.per_plaquette_d4 > 0.0);
            assert!(row.per_four_volume_d4 > 0.0);
            assert!(row.compression_factor_z4_over_d4 > 1.05);
        }
        // SU(2) on 4/g_0^2 in [0.5, 2.0]: 2.35x to 4.11x smaller on D4.
        for row in ob
            .su2_overlap_gap_rows
            .iter()
            .filter(|r| r.matched_continuum_coupling <= 2.0)
        {
            assert!(row.compression_factor_z4_over_d4 > 2.35);
        }
        // SU(3) on 6/g_0^2 in [1.0, 6.0]: 2.56x to 5.15x smaller on D4.
        for row in &ob.su3_overlap_gap_rows {
            assert!(row.compression_factor_z4_over_d4 > 2.56);
        }
    }

    #[test]
    fn test_balaban_5x_coercivity_and_spectral_moment_schur_obstruction() {
        let bc = run_balaban_coercivity_audit(true);
        assert_eq!(bc.d4_exact_lambda_min_rational, "10/3");
        assert_eq!(bc.d4_exact_lambda_max_rational, "16/3");
        assert_eq!(bc.d4_exact_kappa_rational, "8/5");
        assert_eq!(bc.z4_exact_kappa_rational, "8");
        assert_eq!(bc.exact_condition_compression_ratio, "5");
        assert!(bc.algebraic_identity_max_residual < 1e-15);
        for row in bc.alias_rows.iter().filter(|r| r.lattice == "D4") {
            assert!((row.min_eigenvalue_over_coarse_bz - 10.0 / 3.0).abs() < 1e-12);
            assert!((row.max_eigenvalue_over_coarse_bz - 16.0 / 3.0).abs() < 1e-12);
        }
        assert!((bc.z4_all_15_aliases_min - 2.0).abs() < 1e-12);
        assert!((bc.z4_all_15_aliases_max - 16.0).abs() < 1e-12);

        let sm = run_spectral_moment_obstruction_audit();
        assert!(sm.exact_rational_k2_schur_check.all_leading_minors_strictly_positive);
        for model in &sm.glueball_models {
            assert!(model.stieltjes_lower_bound_on_m_eff_zero <= model.m_eff_zero + 1e-12);
            let mut prev = f64::INFINITY;
            for row in &model.hankel_order_rows {
                assert!(row.m_upper_bound >= model.true_m0 - 1e-6);
                assert!(row.m_upper_bound <= prev + 1e-9);
                prev = row.m_upper_bound;
                assert!(row.epsilon_max_gapless_atom > 0.0);
                assert!(row.all_hausdorff_cones_strictly_pd);
            }
        }
        let last_cm = sm.two_atom_countermodels.last().unwrap();
        assert!((last_cm.realized_chi - 2.0).abs() < 1e-12);
        assert!(last_cm.realized_m_gap < 1e-6);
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
