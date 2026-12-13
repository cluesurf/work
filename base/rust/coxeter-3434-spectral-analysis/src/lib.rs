#![forbid(unsafe_code)]
#![deny(warnings)]

//! Spectral analysis, horospherical Radon and Helgason-Fourier harmonic analysis,
//! suffix-automaton spectral-radius certification, and non-radial Herglotz-Cayley
//! resolvent audits on the 4D hyperbolic `{3,4,3,4}` right-angled Coxeter group `W(Γ_24)`.

pub mod horosphere;
pub mod nonradial;
pub mod spectral_radius;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;

use crate::horosphere::{run_horosphere_audit, HorosphereReport};
use crate::nonradial::{run_nonradial_audit, NonRadialAuditReport};
use crate::spectral_radius::{run_spectral_radius_audit, SpectralRadiusReport};

/// Complete deterministic JSON report emitted by `coxeter-3434-spectral-analysis`.
#[derive(Clone, Debug, Serialize)]
pub struct FullSpectralAnalysisReport {
    pub crate_name: String,
    pub mode: String,
    pub horosphere: HorosphereReport,
    pub spectral_radius: SpectralRadiusReport,
    pub nonradial: NonRadialAuditReport,
}

/// Run all three verification pillars and assemble the deterministic report.
pub fn run_all(is_smoke: bool) -> FullSpectralAnalysisReport {
    let horo_depth = if is_smoke { 2 } else { 3 };
    let horosphere = run_horosphere_audit(horo_depth);
    let spectral_radius = run_spectral_radius_audit(is_smoke);
    let nonradial = run_nonradial_audit(spectral_radius.best_certified_upper_bound, is_smoke);
    FullSpectralAnalysisReport {
        crate_name: "coxeter-3434-spectral-analysis".to_string(),
        mode: if is_smoke {
            "smoke".to_string()
        } else {
            "full".to_string()
        },
        horosphere,
        spectral_radius,
        nonradial,
    }
}

/// Standard CLI entrypoint supporting `--smoke`, `--full`, `--mode`, and `--out <path>`.
pub fn run_cli() {
    let args = RunArgs::parse();
    let is_smoke = args.is_smoke(false);
    let report = run_all(is_smoke);
    let json = to_pretty_json_deterministic(&report).expect("report serialization must succeed");
    if let Some(out_path) = args.out {
        let p = Path::new(&out_path);
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("failed to create output directory");
            }
        }
        fs::write(p, &json).expect("failed to write JSON report");
    } else {
        print!("{json}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::horosphere::{d4_root_moment, h4_spherical_phi, lambda_a_on_sphere};
    use crate::spectral_radius::{canonical_f4_center, steinberg_shell_counts, Gamma24};

    #[test]
    fn canonical_f4_matches_bruteforce_orbit_on_b2() {
        let gamma = Gamma24::build();
        assert_eq!(gamma.wf4_perms.len(), 1152);
        let b2 = nonradial::NonRadialBall::build(2);
        assert_eq!(b2.centers.len(), 1 + 24 + 456);

        let mut orbit_counts: std::collections::HashMap<[i64; 5], (usize, u64)> =
            std::collections::HashMap::new();
        for &c in &b2.centers {
            let (canon, sz) = canonical_f4_center(c);
            let entry = orbit_counts.entry(canon).or_insert((0, sz));
            assert_eq!(entry.1, sz);
            entry.0 += 1;
        }
        assert_eq!(orbit_counts.len(), 6);
        for (actual, predicted) in orbit_counts.values() {
            assert_eq!(*actual as u64, *predicted);
        }
    }

    #[test]
    fn steinberg_shells_and_horosphere_exact_identities() {
        let shells = steinberg_shell_counts(6);
        assert_eq!(shells[0], 1);
        assert_eq!(shells[1], 24);
        assert_eq!(shells[2], 456);
        assert_eq!(shells[3], 8_376);
        assert_eq!(shells[4], 153_192);

        let horo = run_horosphere_audit(2);
        assert_eq!(horo.cusp_stabilizer_facet_count, 6);
        assert_eq!(horo.cusp_step_denominators_and_counts, vec![(1, 6), (3, 12), (5, 6)]);
        assert_eq!(horo.tits_step_denominators_and_counts, vec![(1, 6), (3, 12), (5, 6)]);
        assert_eq!(horo.exact_cocycle_failures, 0);
        assert_eq!(horo.exact_parabolic_invariance_failures, 0);
        assert!(horo.radon_helgason_mellin_max_error < 1e-13);
        assert!(horo.fourier_poisson_adjoint_max_error < 1e-13);
        assert!(horo.left_translation_equivariance_max_error < 1e-13);
        assert!(horo.spherical_symmetry_max_error < 1e-14);
        assert!((horo.spherical_twenty_four_phi_1 - 12.0).abs() < 1e-13);
        assert!((horo.spherical_twenty_four_phi_2 - 12.0).abs() < 1e-13);
        assert!(horo.degree_5_design_max_deviation < 1e-13);

        // Exact degree-6 Chevalley split: 12 at cusp (1,0,0,0) and (1/2,1/2,1/2,1/2) vs 18 at (1/sqrt(2),1/sqrt(2),0,0).
        assert!((d4_root_moment(6, [1.0, 0.0, 0.0, 0.0]) - 12.0).abs() < 1e-12);
        assert!((d4_root_moment(6, [0.5, 0.5, 0.5, 0.5]) - 12.0).abs() < 1e-12);
        let s = std::f64::consts::FRAC_1_SQRT_2;
        assert!((d4_root_moment(6, [s, s, 0.0, 0.0]) - 18.0).abs() < 1e-12);
        assert!((lambda_a_on_sphere(1.0, [1.0, 0.0, 0.0, 0.0]) - 56.0 / 5.0).abs() < 1e-13);
        assert!((lambda_a_on_sphere(2.0, [1.0, 0.0, 0.0, 0.0]) - 568.0 / 75.0).abs() < 1e-13);
        assert!((lambda_a_on_sphere(1.0, [s, s, 0.0, 0.0]) - 104.0 / 7.0).abs() < 1e-12);
        assert!(h4_spherical_phi(1.5, 3.0, 128) < h4_spherical_phi(1.0, 3.0, 128));
    }

    #[test]
    fn full_smoke_pipeline_diagnostics() {
        let rep = run_all(true);
        assert!(rep.nonradial.cyclotomic_algebra.mixer_order_18_exact);
        assert!(rep.nonradial.cyclotomic_algebra.mixer_unitary_exact);
        assert!(rep.nonradial.cyclotomic_algebra.g_cubic_zero_in_zcyc9);
        assert!(rep.nonradial.cyclotomic_algebra.cot_exceeds_17_over_3);
        assert!(rep.nonradial.lanczos_vs_dense_max_error_b1 < 1e-10);
        assert!(rep.spectral_radius.best_certified_lower_bound > 11.0);
        assert!(rep.spectral_radius.best_certified_upper_bound < 12.0);
    }

    #[test]
    fn h4_spherical_function_symmetry_and_principal_minimum() {
        let samples = [0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5];
        for &s in &samples {
            let p1 = h4_spherical_phi(s, 3.0, 128);
            let p2 = h4_spherical_phi(3.0 - s, 3.0, 128);
            assert!(
                (p1 - p2).abs() < 1e-14,
                "Harish-Chandra symmetry failed at s={s}: {p1} vs {p2}"
            );
        }
        assert!((24.0 * h4_spherical_phi(0.0, 3.0, 128) - 24.0).abs() < 1e-13);
        assert!((24.0 * h4_spherical_phi(1.0, 3.0, 128) - 12.0).abs() < 1e-13);
        assert!((24.0 * h4_spherical_phi(2.0, 3.0, 128) - 12.0).abs() < 1e-13);
        let p_min = 24.0 * h4_spherical_phi(1.5, 3.0, 128);
        assert!((p_min - 10.877927038156).abs() < 1e-10);
        for &s in &[0.5, 1.0, 1.25, 1.75, 2.0, 2.5] {
            assert!(p_min < 24.0 * h4_spherical_phi(s, 3.0, 128));
        }
    }

    #[test]
    fn horosphere_non_eigenfunction_gap_and_design_anisotropy() {
        let l_cusp = lambda_a_on_sphere(1.0, [1.0, 0.0, 0.0, 0.0]);
        let l_ref = lambda_a_on_sphere(1.0, [1.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0, 0.0]);
        assert!((l_cusp - 56.0 / 5.0).abs() < 1e-13);
        assert!(l_cusp < 12.0 && l_ref > 12.0);
        assert!((l_ref - 12.371408983173684).abs() < 1e-12);
        for k in [1u32, 3, 5] {
            assert!(d4_root_moment(k, [0.3, 0.4, 0.5, 0.7071067811865476]).abs() < 1e-12);
        }
        let u = [0.2, 0.4, 0.6, (1.0 - 0.04 - 0.16 - 0.36f64).sqrt()];
        assert!((d4_root_moment(2, u) - 12.0).abs() < 1e-12);
        assert!((d4_root_moment(4, u) - 12.0).abs() < 1e-12);
    }

    #[test]
    fn return_moments_and_steinberg_cubic_recurrence() {
        let shells = steinberg_shell_counts(6);
        assert_eq!(shells, vec![1, 24, 456, 8_376, 153_192, 2_800_344, 51_187_080]);
        for d in 1..=3 {
            let lhs = shells[d + 3] as i128;
            let rhs = 21 * (shells[d + 2] as i128)
                - 51 * (shells[d + 1] as i128)
                + 23 * (shells[d] as i128);
            assert_eq!(lhs, rhs);
        }
        let mut floor = 1u128;
        for &a_d in &shells {
            assert!(a_d >= floor);
            floor *= 18;
        }
        let moments = spectral_radius::compute_return_moments_and_ball_lb(5);
        assert_eq!(
            moments.exact_moments_even,
            vec![
                (0, "1".to_string()),
                (2, "24".to_string()),
                (4, "1320".to_string()),
                (6, "96816".to_string()),
                (8, "8236104".to_string()),
                (10, "766437264".to_string()),
            ]
        );
    }

    #[test]
    fn suffix_automaton_monotone_convergence_and_rational_certs() {
        let rep = spectral_radius::run_spectral_radius_audit(true);
        assert_eq!(rep.automaton_levels.len(), 3);
        assert_eq!(rep.automaton_levels[0].state_count, 4);
        assert_eq!(rep.automaton_levels[0].pointed_edge_orbit_count, 3);
        assert_eq!(rep.automaton_levels[1].state_count, 19);
        assert_eq!(rep.automaton_levels[1].pointed_edge_orbit_count, 23);
        assert_eq!(rep.automaton_levels[2].state_count, 169);
        assert_eq!(rep.automaton_levels[2].pointed_edge_orbit_count, 220);

        for i in 0..2 {
            assert!(
                rep.automaton_levels[i + 1].upper_bound_collatz_wielandt
                    < rep.automaton_levels[i].upper_bound_collatz_wielandt
            );
            assert!(
                rep.automaton_levels[i + 1].lower_bound_finite_support_rr
                    > rep.automaton_levels[i].lower_bound_finite_support_rr
            );
        }
        assert!(rep.rational_s1_upper_bound_f64 < 11.93);
        assert!(rep.rational_s2_upper_bound_f64 < 11.51);
        assert!(rep.best_certified_lower_bound > 11.27);
        assert!(rep.best_certified_upper_bound < 11.46);
    }

    #[test]
    fn nonradial_hermiticity_and_optical_bounds_b1_b2() {
        for radius in [1usize, 2] {
            let ball = nonradial::NonRadialBall::build(radius);
            let coup = ball.sparse_line_couplings();
            let res1d = nonradial::BareLineResolvent1D::evaluate(1.25);
            assert!(res1d.in_gap);
            // Verify strict Hermiticity H_{u,v} = conj(H_{v,u}) on every sparse off-diagonal pair.
            let mut entries: std::collections::HashMap<(usize, usize), num_complex::Complex<f64>> =
                std::collections::HashMap::new();
            for (u, row) in coup.iter().enumerate() {
                for &(v, d_step) in row {
                    *entries.entry((u, v)).or_insert(num_complex::Complex::new(0.0, 0.0)) +=
                        res1d.hermitian_h_entry(d_step) / 12.0;
                }
            }
            for (&(u, v), &val) in &entries {
                let rev = entries
                    .get(&(v, u))
                    .copied()
                    .unwrap_or(num_complex::Complex::new(0.0, 0.0));
                assert!(
                    (val - rev.conj()).norm() < 1e-14,
                    "Hermiticity violation at ({u}, {v}) on B_{radius}: {val} vs {rev}"
                );
            }
        }
        let nr = nonradial::run_nonradial_audit(11.45, true);
        assert!((nr.bethe_arc_fraction_of_circle - 0.16875955416832508).abs() < 1e-12);
        assert!((nr.analytic_complement_fraction_of_circle - 0.8312404458316749).abs() < 1e-12);
        assert_eq!(nr.inf_rho_a_sharpened_herglotz_cleared_fraction, 1.0);
        for b in &nr.balls {
            assert!(b.all_points_bounded_away_from_zero);
            assert!(b.min_sigma_min_i_minus_k_bs > 0.94);
        }
    }
}
