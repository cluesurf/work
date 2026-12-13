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
}
