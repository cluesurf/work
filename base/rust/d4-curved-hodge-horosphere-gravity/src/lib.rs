#![forbid(unsafe_code)]
#![deny(warnings)]

//! Curved 24-cell discrete Hodge-de Rham complex, exact rational two-loop Green's functions
//! and interacting `λ φ^4` curvature response, and discrete Gauss-Codazzi / CMC Jacobi
//! stability of gently curved horospheres in `ℍ^4`.

pub mod hodge;
pub mod horosphere;
pub mod two_loop;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::hodge::{run_hodge_audit, HodgeComplexAuditReport};
use crate::horosphere::{run_horosphere_audit, HorosphereAuditReport};
use crate::two_loop::{run_two_loop_audit, TwoLoopAuditReport};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub hodge_complex_and_regge_heat_kernel: HodgeComplexAuditReport,
    pub two_loop_greens_function_and_effective_action: TwoLoopAuditReport,
    pub horosphere_gauss_codazzi_and_jacobi: HorosphereAuditReport,
}

#[derive(Debug, Clone, Serialize)]
pub struct FullAuditReport {
    pub payload_sha256: String,
    pub payload: AuditPayload,
}

/// Computes the deterministic full audit report with embedded `payload_sha256`.
pub fn run_full_audit(smoke: bool) -> FullAuditReport {
    let payload = AuditPayload {
        crate_name: "d4-curved-hodge-horosphere-gravity".to_string(),
        mode: if smoke {
            "smoke".to_string()
        } else {
            "full".to_string()
        },
        hodge_complex_and_regge_heat_kernel: run_hodge_audit(),
        two_loop_greens_function_and_effective_action: run_two_loop_audit(),
        horosphere_gauss_codazzi_and_jacobi: run_horosphere_audit(),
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
    use crate::hodge::{Cell24Complex, CurvedCell24Geometry};
    use crate::two_loop::exact_cell24_green_shells;
    use num_bigint::BigInt;
    use num_rational::Ratio;

    #[test]
    fn test_cell24_bose_mesner_traces_and_nilpotency() {
        let rep = run_hodge_audit();
        let bm = &rep.bose_mesner;
        assert_eq!(bm.f_vector, [24, 96, 96, 24]);
        assert_eq!(bm.euler_characteristic, 0);
        assert_eq!(bm.shell_sizes, [1, 8, 6, 8, 1]);
        assert_eq!(bm.d1_d0_nonzero_entries, 0);
        assert_eq!(bm.d2_d1_nonzero_entries, 0);
        assert_eq!(bm.trace_a1, 0);
        assert_eq!(bm.trace_a2, 192);
        assert_eq!(bm.trace_a3, 576);
        assert_eq!(bm.trace_a4, 5760);
        assert_eq!(bm.minimal_poly_max_abs_entry, 0);

        let expected = [(0.0, 1usize), (4.0, 4), (8.0, 9), (10.0, 8), (12.0, 2)];
        assert_eq!(bm.laplacian_l0_spectrum.len(), expected.len());
        for (bucket, &(val, mult)) in bm.laplacian_l0_spectrum.iter().zip(expected.iter()) {
            assert!((bucket.eigenvalue - val).abs() < 1e-10);
            assert_eq!(bucket.multiplicity, mult);
        }
    }

    #[test]
    fn test_hodge_conventions_betti_poincare_and_mckean_singer() {
        let rep = run_hodge_audit();
        assert_eq!(rep.conventions.len(), 3);

        // Combinatorial & spherical S^3 satisfy exact Poincaré duality and McKean-Singer
        for conv in &rep.conventions[..2] {
            assert_eq!(conv.betti_numbers, [1, 0, 0, 1]);
            assert!(conv.poincare_duality_0_3_max_diff < 1e-11);
            assert!(conv.poincare_duality_1_2_max_diff < 1e-11);
            assert!(conv.exact_1form_vs_scalar_max_diff < 1e-11);
            assert!(conv.mckean_singer_max_abs_supertrace < 1e-12);
            assert!((conv.star0_times_star3 - 1.0).abs() < 1e-13);
            assert!((conv.star1_times_star2 - 1.0).abs() < 1e-13);
        }

        // Piecewise-Euclidean satisfies McKean-Singer identically while showing exact ★_1 ★_2 = 2/3 defect
        let euc = &rep.conventions[2];
        assert_eq!(euc.betti_numbers, [1, 0, 0, 1]);
        assert!((euc.star0_times_star3 - 1.0).abs() < 1e-13);
        assert!((euc.star1_times_star2 - 2.0 / 3.0).abs() < 1e-13);
        assert!(euc.exact_1form_vs_scalar_max_diff < 1e-11);
        assert!(euc.mckean_singer_max_abs_supertrace < 1e-12);
    }

    #[test]
    fn test_curved_regge_volume_preservation_and_mckean_singer() {
        let complex = Cell24Complex::build();
        let g0 = CurvedCell24Geometry::build(&complex, 0.0);
        assert!((g0.total_volume_3d - 32.0).abs() < 1e-12);
        for &s in &g0.star0 {
            assert!((s - 4.0 / 3.0).abs() < 1e-12);
        }
        for &s in &g0.star1 {
            assert!((s - 0.5).abs() < 1e-12);
        }
        for &s in &g0.star2 {
            assert!((s - 4.0 / 3.0).abs() < 1e-12);
        }
        for &s in &g0.star3 {
            assert!((s - 0.75).abs() < 1e-12);
        }

        let rep = run_hodge_audit();
        for row in &rep.regge_deformation_curve {
            assert!((row.total_volume_3d - 32.0).abs() < 1e-10);
            assert!(row.min_hodge_star > 0.1);
            assert!(row.mckean_singer_max_abs_supertrace < 1e-11);
        }
        // Check exact local scalar curvature sum rule at ε = 0.08
        let g = CurvedCell24Geometry::build(&complex, 0.08);
        let lhs: f64 = (0..24)
            .map(|v| g.star0[v] * g.vertex_scalar_curvature[v])
            .sum();
        assert!((lhs - g.total_regge_scalar_curvature).abs() < 1e-11);
    }

    #[test]
    fn test_exact_rational_greens_function_and_two_loop_diagrams() {
        let rep = run_two_loop_audit();
        assert_eq!(rep.exact_bare_rational_rows.len(), 4);
        for row in &rep.exact_bare_rational_rows {
            assert!(row.exact_matrix_inverse_verified);
            for &v in &row.g_shells_f64 {
                assert!(v > 0.0);
            }
            assert!(row.ratio_sunset_to_i1_cubed > 1.0);
        }
        // Check exact m^2 = 1 rational values matching Lean Theorem 2
        let m1 = &rep.exact_bare_rational_rows[1];
        assert_eq!(m1.m_sq_exact, "1");
        assert_eq!(m1.g_shells_exact[0], "329/2145");
        assert_eq!(m1.g_shells_exact[1], "34/715");
        assert_eq!(m1.g_shells_exact[2], "4/117");
        assert_eq!(m1.g_shells_exact[3], "21/715");
        assert_eq!(m1.g_shells_exact[4], "56/2145");
        assert_eq!(m1.figure_eight_d8_exact, "108241/4601025");

        // Cross-check closed-form factorizations at m^2 = 3/2
        let m = Ratio::new(BigInt::from(3), BigInt::from(2));
        let sh = exact_cell24_green_shells(&m);
        let g2_expected = Ratio::new(BigInt::from(4), BigInt::from(1))
            / (&m * (&m + Ratio::from_integer(BigInt::from(8))) * (&m + Ratio::from_integer(BigInt::from(12))));
        assert_eq!(sh[2], g2_expected);

        // Across all 9 curved mass regimes in [0.05, 10.0], b_2loop opposes c_1loop
        // with perturbative crossing threshold lambda_crit > 8 (no weak-coupling flip).
        assert_eq!(rep.curved_mass_sweep.len(), 9);
        assert!(rep.all_masses_b2_opposes_c1);
        assert!(rep.min_lambda_crit_over_grid.unwrap() > 8.0);
        assert!(rep.max_lambda_crit_over_grid.unwrap() > 500.0);
    }

    #[test]
    fn test_heat_kernel_xi_slope_and_4d_kunneth_consistency() {
        let rep = run_hodge_audit();
        let r0 = &rep.heat_kernel_curvature_response[0]; // t = 0.05
        assert!((r0.t - 0.05).abs() < 1e-12);
        // Verify exact small-t UV trace limit, t -> 0+ initial xi-slope, and +t xi^2 Var(R_v') / R_bar''(0) formula:
        assert!((rep.scalar_uv_trace_limit_t0 - (-0.6413)).abs() < 5e-4);
        assert!((rep.scalar_xi_initial_slope_t0 - (-1.4087)).abs() < 5e-4);
        assert!(
            (rep.scalar_curvature_variance_ratio_r_prime_sq_over_r_d2 - 5.8604).abs() < 5e-4
        );
        // Secant slope at t=0.05 between xi=0 and xi=1/2 satisfies initial_slope + t * 0.5 * Var/R'' + O(t^2):
        let predicted_secant = rep.scalar_xi_initial_slope_t0
            + 0.05 * 0.5 * rep.scalar_curvature_variance_ratio_r_prime_sq_over_r_d2;
        assert!((r0.c1_disc_scalar_xi_slope - predicted_secant).abs() < 1e-3);
        // At small t, local vertex Regge coupling +xi R_v shifts c1_disc strictly downward
        // (negative secant slope enhanced past -1 by local Cov(|*v|', R_v') and bent upward at
        // larger t by the +t xi^2 Var(R_v') / R_bar''(0) curvature-variance term).
        assert!(r0.c1_disc_scalar_conformal_sixth < r0.c1_disc_scalar_minimal);
        assert!(r0.c1_disc_lichnerowicz_spinor_per_comp < r0.c1_disc_scalar_conformal_sixth);
        assert!(r0.c1_disc_scalar_xi_slope < -1.0);
        // On the product ∂C_{24} x S^1, K_0^{4D} = K_0^{3D} * K^{S^1}, so c1_disc_4d_product_scalar
        // equals c1_disc_scalar_minimal identically, and c1_disc_4d_product_gauge_vector equals
        // c1_disc_hodge_1form_coexact_3d identically (exact Faddeev-Popov ghost cancellation!).
        for row in &rep.heat_kernel_curvature_response {
            assert!((row.c1_disc_4d_product_scalar - row.c1_disc_scalar_minimal).abs() < 1e-9);
            assert!(
                (row.c1_disc_4d_product_gauge_vector - row.c1_disc_hodge_1form_coexact_3d).abs()
                    < 1e-9
            );
        }
    }

    #[test]
    fn test_horosphere_totally_geodesic_isotropy_and_jacobi_stability() {
        let rep = run_horosphere_audit();
        assert!(rep.totally_geodesic_check.max_abs_k_entry < 1e-14);
        assert!(rep.totally_geodesic_check.scalar_curvature_error < 1e-14);

        // Nonlinear Gauss-Codazzi convergence order ~ 2 on both Z^3 and D_3 (12-NN)
        assert!((rep.slope_z3_nonlinear_gc - 2.0).abs() < 0.05);
        assert!((rep.slope_d3_nn_nonlinear_gc - 2.0).abs() < 0.05);

        // Linearized directional isotropy: Z^3 and D_3(12-NN) scale as O((a/R)^2) with exact 1/4 factor,
        // while 18-point (8, 1) D_3 scales as O((a/R)^4)!
        assert!((rep.slope_z3_anisotropy - 2.0).abs() < 0.05);
        assert!((rep.slope_d3_nn_anisotropy - 2.0).abs() < 0.05);
        assert!((rep.slope_d3_iso18_anisotropy - 4.0).abs() < 0.01);
        let last = rep.gauss_codazzi_scaling.last().unwrap();
        assert!((last.ratio_d3_nn_over_z3_anisotropy - 0.25).abs() < 1e-3);
        assert!(last.ratio_d3_iso18_over_z3_anisotropy < 1e-5);

        // CMC Jacobi stability: zero tachyonic modes at every R_curv, positive mass gap on equidistant slice
        for row in &rep.jacobi_stability_scaling {
            assert!(row.zero_tachyonic_modes_horosphere);
            assert_eq!(row.d3_horosphere_lambda0, 0.0);
            assert!(row.d3_horosphere_lambda1 > 0.0);
            assert!(row.equidistant_mass_gap > 0.0);
        }

        // Direct dense matrix vs Bloch check
        assert!(rep.direct_matrix_jacobi_check.d3_matches_bloch_max_err < 1e-12);
        assert!(rep.direct_matrix_jacobi_check.z3_matches_bloch_max_err < 1e-12);
        assert!(rep.direct_matrix_jacobi_check.d3_lowest_eigs[0].abs() < 1e-12);
        assert!(rep.direct_matrix_jacobi_check.d3_lowest_eigs[1] > 1.0);
    }

    #[test]
    fn test_deterministic_json_and_sha256_brand_free() {
        let r1 = run_full_audit(false);
        let r2 = run_full_audit(false);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        assert_eq!(r1.payload_sha256.len(), 64);
        let j1 = to_pretty_json_deterministic(&r1).unwrap();
        let j2 = to_pretty_json_deterministic(&r2).unwrap();
        assert_eq!(j1, j2);
        assert!(!j1.contains(": -0.0,") && !j1.contains(": -0.0\n") && !j1.contains(" -0.0,"));
        assert!(!j1.contains(concat!("/", "Users", "/")));
        assert!(!j1.to_lowercase().contains(concat!("vibe", " ", "theory")));
    }
}
