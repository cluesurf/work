#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic mathematical-physics verification engine for:
//! 1. Exact unified conductor-360 cyclotomic ring `Z[zeta_360][1/30]` (`phi(360) = 96`,
//!    7-term sparse minimal polynomial `Phi_360(x) = x^96 + x^84 - x^60 - x^48 - x^36 + x^12 + 1`),
//!    simultaneous exact embedding of `zeta_9`, `i`, `sqrt(2)`, `sqrt(3)`, `sqrt(5)`, and `phi`,
//!    conductor minimality `360 = lcm(9, 8, 5)`, and exact zero-drift multi-thousand-step
//!    `SU(2)` and `O^+(4, 1; Z[sqrt(2), sqrt(5)])` word audits versus IEEE-754 `f64` breakdown.
//! 2. Exact `SL(2, Z)` / `Gamma_3 ~= A_4` modular forms (`eta`, `E_2^*`, `E_4`, `E_6`, `j`,
//!    Feruglio weight-2/4/6 `A_4` multiplets verified to `< 10^{-14}`), `Z_3^{ST}`-hierarchical
//!    charged-lepton spectrum and Weinberg-operator PMNS mixing around `tau = omega` versus the
//!    `tau = i` negative control, and the exact Kahler supergravity moduli-stabilization wall.

pub mod cyc360;
pub mod flavor_and_moduli;
pub mod modular_forms;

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
    pub pillar1_cyclotomic_360: cyc360::Cyclotomic360Report,
    pub pillar2a_modular_identities: modular_forms::ModularIdentitiesReport,
    pub pillar2b_a4_flavor_spectrum: flavor_and_moduli::FlavorSpectrumReport,
    pub pillar2c_moduli_stabilization: flavor_and_moduli::ModuliStabilizationReport,
}

#[derive(Debug, Clone, Serialize)]
pub struct FullAuditReport {
    pub payload_sha256: String,
    pub payload: AuditPayload,
}

pub fn run_full_audit(smoke: bool) -> FullAuditReport {
    let payload = AuditPayload {
        crate_name: "cyclotomic-360-modular-flavor".to_string(),
        mode: if smoke {
            "smoke".to_string()
        } else {
            "full".to_string()
        },
        pillar1_cyclotomic_360: cyc360::run_cyclotomic_360_audit(smoke),
        pillar2a_modular_identities: modular_forms::run_modular_identities_audit(),
        pillar2b_a4_flavor_spectrum: flavor_and_moduli::run_flavor_spectrum_audit(),
        pillar2c_moduli_stabilization: flavor_and_moduli::run_moduli_stabilization_audit(smoke),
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
    use crate::cyc360::{Cyc360Int, Cyc360Loc};
    use crate::flavor_and_moduli::{poincare_hessian_at_omega, sugra_vf};
    use crate::modular_forms::{
        mobius_st, omega_c64, omega_sq_c64, poincare_u_from_tau, tau_from_poincare_u,
    };
    use num_complex::Complex64;

    #[test]
    fn test_cyc360_exact_algebraic_relations_and_conjugation() {
        let z = Cyc360Int::pow_zeta(1);
        assert_eq!(z.pow(180), Cyc360Int::from_int(-1));
        assert_eq!(z.pow(360), Cyc360Int::one());

        // Phi_360(zeta_360) = 0
        let phi_val = z
            .pow(96)
            .add(&z.pow(84))
            .sub(&z.pow(60))
            .sub(&z.pow(48))
            .sub(&z.pow(36))
            .add(&z.pow(12))
            .add(&Cyc360Int::one());
        assert!(phi_val.is_zero());

        // Subgenerators: zeta_9, i, sqrt(2), sqrt(3), sqrt(5), phi
        let z9 = Cyc360Int::zeta9();
        assert!(z9.pow(6).add(&z9.pow(3)).add(&Cyc360Int::one()).is_zero());
        assert_eq!(Cyc360Int::imag_unit().pow(2), Cyc360Int::from_int(-1));
        assert_eq!(Cyc360Int::sqrt2().pow(2), Cyc360Int::from_int(2));
        assert_eq!(Cyc360Int::sqrt3().pow(2), Cyc360Int::from_int(3));
        assert_eq!(Cyc360Int::sqrt5().pow(2), Cyc360Int::from_int(5));
        let phi = Cyc360Int::golden_ratio();
        assert!(phi.mul(&phi).sub(&phi).sub(&Cyc360Int::one()).is_zero());

        // Localization arithmetic & exact conjugation
        let a = Cyc360Loc::new(Cyc360Int::sqrt2().add(&Cyc360Int::sqrt5()), 1, 1, 1);
        assert_eq!(a.conj().conj(), a);
        assert_eq!(a.sub(&a), Cyc360Loc::zero());
        let inv_s5 = Cyc360Loc::new(Cyc360Int::sqrt5(), 0, 0, 1);
        assert_eq!(
            inv_s5.mul(&Cyc360Loc::from_cyc(Cyc360Int::sqrt5())),
            Cyc360Loc::one()
        );
    }

    #[test]
    fn test_poincare_cayley_linearization_of_st() {
        let test_taus = [
            Complex64::new(-0.35, 1.15),
            Complex64::new(0.15, 0.95),
            Complex64::new(-0.49, 0.88),
        ];
        let w2 = omega_sq_c64();
        for &tau in &test_taus {
            let u = poincare_u_from_tau(tau);
            let u_st = poincare_u_from_tau(mobius_st(tau));
            assert!((u_st - w2 * u).norm() < 1e-14);
            let tau_back = tau_from_poincare_u(u);
            assert!((tau_back - tau).norm() < 1e-14);
        }
    }

    #[test]
    fn test_modular_forms_and_sugra_invariance_below_1e13() {
        let mod_rep = modular_forms::run_modular_identities_audit();
        assert!(
            mod_rep.max_rel_err_all < 2.5e-14,
            "modular identity error {}",
            mod_rep.max_rel_err_all
        );
        for pt in &mod_rep.test_points {
            assert!(pt.y_a4_s_rel_err < 1e-14);
            assert!(pt.y_a4_t_rel_err < 1e-14);
            assert!(pt.eta_s_rel_err < 1e-14);
            assert!(pt.e2_star_s_rel_err < 1e-14);
            assert!(pt.e4_s_rel_err < 1e-14);
            assert!(pt.e6_s_rel_err < 1e-14);
        }
        assert!(mod_rep.y_at_omega_ratio_y2_over_y1_err < 1e-14);
        assert!(mod_rep.y_at_omega_ratio_y3_over_y1_err < 1e-14);
        assert!(mod_rep.y_at_i_ratio_y2_over_y1_err < 1e-14);
        assert!(mod_rep.y_at_i_ratio_y3_over_y1_err < 1e-14);
        assert!(mod_rep.e4_at_omega_abs < 1e-14);
        assert!(mod_rep.e6_at_i_abs < 1e-14);

        // Check exact sign change of m_u^2(A) across A_crit = 2 at tau = omega
        let (_, _, _, _, m_below, aniso_b) = poincare_hessian_at_omega(0, 0, 0.0, 1.9);
        let (_, _, _, _, m_crit, _) = poincare_hessian_at_omega(0, 0, 0.0, 2.0);
        let (_, _, _, _, m_above, aniso_a) = poincare_hessian_at_omega(0, 0, 0.0, 2.1);
        assert!(m_below < -1e-2);
        assert!(m_crit.abs() < 1e-5);
        assert!(m_above > 1e-2);
        assert!(aniso_b < 1e-6 && aniso_a < 1e-6);

        // Verify V_F(omega) == 0 for Minkowski A = 3, H = 1
        assert!(sugra_vf(omega_c64(), 0, 0, 0.0, 3.0).abs() < 1e-14);
    }

    #[test]
    fn test_deterministic_smoke_audit_and_sha256_integrity() {
        let r1 = run_full_audit(true);
        let r2 = run_full_audit(true);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        assert_eq!(r1.payload_sha256.len(), 64);

        // Recompute SHA-256 directly from payload to verify non-tautological integrity
        let payload_json = to_pretty_json_deterministic(&r1.payload).unwrap();
        let mut hasher = Sha256::new();
        hasher.update(payload_json.as_bytes());
        let expected: String = hasher
            .finalize()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert_eq!(r1.payload_sha256, expected);

        // Verify key scientific invariants on smoke report
        assert!(r1.payload.pillar1_cyclotomic_360.su2_four_sector_word.exact_invariant_zero);
        assert!(
            r1.payload
                .pillar1_cyclotomic_360
                .minkowski_reversible_2048_word
                .exact_invariant_zero
        );
        assert!(
            r1.payload
                .pillar1_cyclotomic_360
                .minkowski_reversible_2048_word
                .f64_invariant_frobenius_error
                > 1e-2
        );
        assert!(r1.payload.pillar2b_a4_flavor_spectrum.fixed_point_omega_me_over_mtau < 1e-13);
        assert!(r1.payload.pillar2b_a4_flavor_spectrum.fixed_point_omega_mmu_over_mtau < 1e-13);
        assert!(r1.payload.pillar2b_a4_flavor_spectrum.negative_control_i_me_over_mtau > 0.05);
        assert!((r1.payload.pillar2b_a4_flavor_spectrum.radial_scaling_slope_mu - 1.0).abs() < 0.05);
        assert!((r1.payload.pillar2b_a4_flavor_spectrum.radial_scaling_slope_e - 2.0).abs() < 0.05);
        assert!(
            (r1.payload
                .pillar2c_moduli_stabilization
                .uplift_asymptotic_log_sensitivity
                - 0.5)
                .abs()
                < 0.05
        );
    }

    #[test]
    fn test_a4_group_relations_and_exact_omega_eigenvector() {
        use crate::modular_forms::{a4_rho3_s, a4_rho3_t, feruglio_y_weight2, mat3_vec, omega_c64, omega_sq_c64};

        let s = a4_rho3_s();
        let t = a4_rho3_t();
        let mul3 = |a: &[[Complex64; 3]; 3], b: &[[Complex64; 3]; 3]| -> [[Complex64; 3]; 3] {
            let mut out = [[Complex64::new(0.0, 0.0); 3]; 3];
            for i in 0..3 {
                for j in 0..3 {
                    out[i][j] = a[i][0] * b[0][j] + a[i][1] * b[1][j] + a[i][2] * b[2][j];
                }
            }
            out
        };
        let is_id = |m: &[[Complex64; 3]; 3]| -> bool {
            for i in 0..3 {
                for j in 0..3 {
                    let target = if i == j { 1.0 } else { 0.0 };
                    if (m[i][j] - Complex64::new(target, 0.0)).norm() > 1e-14 {
                        return false;
                    }
                }
            }
            true
        };
        assert!(is_id(&mul3(&s, &s)));
        assert!(is_id(&mul3(&mul3(&t, &t), &t)));
        let st = mul3(&s, &t);
        assert!(is_id(&mul3(&mul3(&st, &st), &st)));

        // Verify rho(ST) Y(omega) = omega^2 Y(omega)
        let yw = feruglio_y_weight2(omega_c64());
        let st_yw = mat3_vec(&st, yw);
        let w2 = omega_sq_c64();
        for k in 0..3 {
            assert!((st_yw[k] - w2 * yw[k]).norm() < 1e-14);
        }
    }

    #[test]
    fn test_pure_sugra_neg_c_quartic_saturation_and_first_order_jump() {
        let rep = flavor_and_moduli::run_moduli_stabilization_audit(true);
        assert!(rep.vf_modular_s_max_rel_err < 1e-13);
        assert!(rep.vf_modular_t_max_rel_err < 1e-13);
        assert!(rep.vf_modular_st_max_rel_err < 1e-13);
        assert!(rep.first_order_jump_c05_at_a1999.u_star_abs > 0.09);
        assert!(rep.cubic_cancel_c3_residual_at_a2 < 1e-3);
        assert!((rep.pure_sugra_neg_c_asymptotic_log_sensitivity + 1.0).abs() < 0.02);
        for pt in &rep.pure_sugra_neg_c_sweep_m1_n0 {
            assert!((pt.tuning_bound_m_u_sq_ratio - 1.0).abs() < 0.01);
        }
    }
}
