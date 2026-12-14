#![forbid(unsafe_code)]
#![deny(warnings)]

//! Five-pillar deterministic mathematical-physics verification engine:
//! 1. Higher-perimeter `W(F_4)` vs `W(B_4)` Wilson-loop orbit enumeration (`L <= 8` exact, plus
//!    audited `L = 10, 12` classes) and exact `BigRational` `LDL^T` positivity dual certificates
//!    for finite-`N` `SU(2)` (two-sided) and universal `U(N)` (upper, zero factorization) on `D_4` vs `Z^4`.
//! 2. `SU(2)` Weyl class-function character orthogonality, Clebsch-Gordan identity, and exact
//!    rational series enclosures for `I_0(beta), I_1(beta), I_2(beta)` and `u_1(beta) = I_2 / I_1`.
//! 3. Higher-dimensional (`2D A_2`, `3D D_3`, `4D D_4` vs `Z^2, Z^3, Z^4`) overlapping-ball Knabe
//!    spectral-gap thresholds and 4D `D_4` Ehrhart surface-to-volume CMI boundary decay.
//! 4. Arithmetic congruence tower of hyperbolic 24-cell (`O^+(4,1; Z)`) and closed 120-cell
//!    (`O^+(eta_phi; Z[phi])`) 4-manifolds, full `Q_3` enumeration, and `Tr(g) - 5 == 0 (mod p^2)`
//!    / `Tr(g) >= 5 + p^4 / 8` systolic lower bounds.
//! 5. Discrete Mourre positive-commutator estimate on the 24-regular Bethe tree and the exact
//!    `W({3, 4, 3, 4})` Steinberg radial shell escalator (`N = 10..60`).

pub mod bootstrap;
pub mod haar_bessel;
pub mod knabe_cmi;
pub mod mourre;
pub mod systolic;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub pillar1_bootstrap: bootstrap::BootstrapReport,
    pub pillar2_haar_bessel: haar_bessel::HaarBesselReport,
    pub pillar3_knabe_cmi: knabe_cmi::KnabeCmiReport,
    pub pillar4_systolic: systolic::SystolicReport,
    pub pillar5_mourre: mourre::MourreReport,
}

#[derive(Debug, Clone, Serialize)]
pub struct FullAuditReport {
    pub payload_sha256: String,
    pub payload: AuditPayload,
}

/// Runs all five verification engines and packages the deterministic payload with its SHA-256 hash.
pub fn run_full_audit(smoke: bool) -> FullAuditReport {
    let payload = AuditPayload {
        crate_name: "d4-bootstrap-haar-systolic-mourre".to_string(),
        mode: if smoke {
            "smoke".to_string()
        } else {
            "full".to_string()
        },
        pillar1_bootstrap: bootstrap::run_bootstrap_audit(smoke),
        pillar2_haar_bessel: haar_bessel::run_haar_bessel_audit(),
        pillar3_knabe_cmi: knabe_cmi::run_knabe_cmi_audit(smoke),
        pillar4_systolic: systolic::run_systolic_audit(),
        pillar5_mourre: mourre::run_mourre_audit(),
    };
    let payload_json =
        to_pretty_json_deterministic(&payload).expect("deterministic payload serialization");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let digest = hasher.finalize();
    let payload_sha256 = digest.iter().map(|b| format!("{b:02x}")).collect::<String>();

    FullAuditReport {
        payload_sha256,
        payload,
    }
}

/// CLI entrypoint supporting `--mode smoke|full`, `--smoke`, `--full`, and `--out <path>`.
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
        fs::write(p, &json).expect("write results JSON");
    } else {
        print!("{json}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_rational::BigRational;

    #[test]
    fn test_exact_ldlt_verifier_accepts_spd_and_rejects_indefinite() {
        let spd = vec![
            vec![
                BigRational::new(BigInt::from(4), BigInt::from(1)),
                BigRational::new(BigInt::from(2), BigInt::from(1)),
            ],
            vec![
                BigRational::new(BigInt::from(2), BigInt::from(1)),
                BigRational::new(BigInt::from(3), BigInt::from(1)),
            ],
        ];
        let (l, d) = bootstrap::exact_rational_ldlt(&spd, false).unwrap();
        assert_eq!(l[1][0], BigRational::new(BigInt::from(1), BigInt::from(2)));
        assert_eq!(d[0], BigRational::from_integer(BigInt::from(4)));
        assert_eq!(d[1], BigRational::from_integer(BigInt::from(2)));

        let indef = vec![
            vec![
                BigRational::from_integer(BigInt::from(1)),
                BigRational::from_integer(BigInt::from(2)),
            ],
            vec![
                BigRational::from_integer(BigInt::from(2)),
                BigRational::from_integer(BigInt::from(1)),
            ],
        ];
        assert!(bootstrap::exact_rational_ldlt(&indef, false).is_err());
    }

    #[test]
    fn test_pillar2_haar_orthogonality_and_bessel_enclosures() {
        let rep = haar_bessel::run_haar_bessel_audit();
        assert!(rep.weyl_measure_error < 1e-14);
        assert!(rep.max_orthogonality_error < 1e-13);
        assert!(rep.max_clebsch_gordan_error < 1e-14);
        assert!(rep.max_sine_chebyshev_identity_error < 1e-14);
        for row in &rep.plaquette_ratio_rows {
            assert!(row.satisfies_zero_lt_u1_lt_min_one_beta_over_four);
            assert!(row.u1_width < 1e-7);
            assert!(row.recurrence_residual < 1e-10);
        }
    }

    #[test]
    fn test_pillar3_multidimensional_knabe_and_ehrhart() {
        let rep = knabe_cmi::run_knabe_cmi_audit(true);
        let find_lat = |name: &str| rep.lattices.iter().find(|l| l.lattice == name).unwrap();
        assert_eq!(find_lat("Z2").star_gamma_crit_rational, "3/5");
        assert_eq!(find_lat("A2").star_gamma_crit_rational, "3/7");
        assert_eq!(find_lat("Z3").star_gamma_crit_rational, "5/7");
        assert_eq!(find_lat("D3").star_gamma_crit_rational, "7/13");
        assert_eq!(find_lat("Z4").star_gamma_crit_rational, "7/9");
        assert_eq!(find_lat("D4").star_gamma_crit_rational, "3/5");
        assert!(find_lat("A2").star_gamma_crit < find_lat("Z2").star_gamma_crit);
        assert!(find_lat("D3").star_gamma_crit < find_lat("Z3").star_gamma_crit);
        assert!(find_lat("D4").star_gamma_crit < find_lat("Z4").star_gamma_crit);
        for row in &rep.d4_vs_z4_isoperimetry {
            assert!(row.d4_ehrhart_formula_matches);
            assert!(row.z4_ehrhart_formula_matches);
        }
    }

    #[test]
    fn test_pillar4_congruence_quotient_and_systole_bounds() {
        let rep = systolic::run_systolic_audit();
        assert!(rep.quotient_p3.quotient_order > 1000);
        assert!(rep.quotient_p3.all_discovered_kernel_elements_pass_mod_p2);
        assert_eq!(rep.quotient_p3.shortest_parabolic_word_length, 6);
        assert!(rep.quotient_p3.shortest_loxodromic_trace >= 14);
        assert!(rep.quotient_p3.shortest_loxodromic_cosh_ell >= 5.5 - 1e-9);
        for w in &rep.congruence_24cell_witnesses {
            assert!(w.trace_minus_5_div_p2_exact);
            assert!(w.det_is_plus_one);
            assert!(w.preserves_eta);
            assert!(w.congruent_id_mod_p);
            assert!(w.satisfies_systole_bound);
        }
        for w in &rep.closed_120cell_zphi_witnesses {
            assert!(w.trace_minus_5_in_p2_zphi);
            assert!(w.galois_norm_div_p4_ge_1);
            assert!(w.preserves_eta_phi);
            assert!(w.congruent_id_mod_p);
            assert!(w.satisfies_p4_systole_bound);
        }
    }

    #[test]
    fn test_pillar5_mourre_commutator_bethe_and_steinberg() {
        let rep = mourre::run_mourre_audit();
        assert!((rep.bethe_band_edge - 2.0 * 23.0f64.sqrt()).abs() < 1e-12);
        assert!(rep.steinberg_band_edge > 10.6 && rep.steinberg_band_edge < 10.7);
        assert!(rep.steinberg_subdominant_decay_rate < 0.13);
        for a in &rep.bethe_audits {
            assert!(a.defect_tail_norm_from_site_3 < 1e-12);
            assert!(a.k_tail_operator_norm < 1e-12);
            for w in &a.window_checks {
                assert!(w.passes_mourre_bound);
            }
        }
        for a in &rep.steinberg_audits {
            for w in &a.window_checks {
                assert!(w.passes_mourre_bound);
            }
        }
        // Anti-tautology test: a bulk perturbation at site 25 MUST show up directly in K_tail
        // and shift the un-subtracted commutator spectrum.
        let b_bethe = 23.0f64.sqrt();
        let mut perturbed = vec![b_bethe; 59];
        perturbed[0] = 24.0f64.sqrt();
        perturbed[25] += 0.25;
        let pa = mourre::audit_mourre_operator("bethe_bulk_perturbed", &perturbed, b_bethe, 3);
        assert!(
            pa.k_tail_operator_norm > 5.0,
            "bulk perturbation must produce large un-subtracted K_tail operator norm, got {}",
            pa.k_tail_operator_norm
        );
        assert!(
            pa.window_checks.iter().any(|w| !w.passes_mourre_bound),
            "bulk perturbation must violate non-tautological Mourre positivity on at least one window"
        );
    }

    #[test]
    fn test_pillar1_bootstrap_smoke_and_exact_certificates() {
        let rep = bootstrap::run_bootstrap_audit(true);
        assert_eq!(rep.d4_triangles_per_link, 8);
        assert_eq!(rep.wf4_order, 1152);
        assert_eq!(rep.exact_orbit_counts[0].perimeter, 3);
        assert_eq!(rep.exact_orbit_counts[0].d4_wf4_orbits, 1);
        assert_eq!(rep.l10_audited_distinct_classes, 6);
        assert_eq!(rep.l12_audited_distinct_classes, 6);
        assert!(rep.all_ldlt_certificates_verified_exact_rational);
        for row in &rep.bootstrap_rows {
            assert!(row.d4_su2_lower < row.d4_su2_upper);
            assert!(row.z4_su2_lower < row.z4_su2_upper);
            assert!(row.d4_un_upper > 0.0 && row.d4_un_upper < 1.0);
            assert!(row.z4_un_upper > 0.0 && row.z4_un_upper < 1.0);
            assert!(
                row.single_plaquette_su2_lower <= row.single_plaquette_su2_exact_u1
                    && row.single_plaquette_su2_exact_u1 <= row.single_plaquette_su2_upper
            );
        }
    }

    #[test]
    fn test_d4_orbit_enumerator_matches_brute_force_l3_l4_l5() {
        bootstrap::verify_d4_orbit_enumerator_against_brute_force();
    }

    #[test]
    fn test_deterministic_full_json_and_brand_cleanliness() {
        let r1 = run_full_audit(true);
        let r2 = run_full_audit(true);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        let s = to_pretty_json_deterministic(&r1).unwrap();
        assert!(!s.contains("-0.0"));
        assert!(!s.contains(concat!("/", "Users", "/")));
        assert!(!s.to_lowercase().contains(concat!("vibe", " ", "theory")));
    }
}
