#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic verification suite for unconditional infinite-chain spectral gaps
//! beyond frustration-free models along the spin-1 AKLT-to-Heisenberg path
//! `H(lambda) = sum (2 P^(2)_{i,i+1} - lambda P^(0)_{i,i+1})`.

pub mod lie_schwinger;
pub mod mps_nogo;
pub mod rksb_sdp;
pub mod su2_aklt;

use base::json::to_pretty_json_deterministic;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::lie_schwinger::{
    certify_step1_block_generator, check_single_bond_sw1_localization, run_stability_audit,
    StabilityAuditReport, Step1BlockCert, Sw1LocalizationReport,
};
use crate::mps_nogo::{
    run_mps_nogo_suite, run_unitary_disentangler_suite, MpsNoGoSuite, UnitaryDisentanglerResult,
};
use crate::rksb_sdp::{
    run_knabe_gm_hierarchy, solve_rksb_aklt_sdp, RksbCertResult, WeightedKnabeRow,
};
use crate::su2_aklt::{
    certify_aklt_martingale_open_gap, run_reflection_positivity_obstruction,
    verify_super_ltqo_chains, MartingaleGapCert, ReflectionObstructionRow, SuperLtqoRow,
};

/// Complete deterministic payload serialized to `results.json`.
#[derive(Debug, Clone, Serialize)]
pub struct HaldanePathPayload {
    pub mode: String,
    pub reflection_positivity_obstruction: Vec<ReflectionObstructionRow>,
    pub knabe_gm_hierarchy: Vec<WeightedKnabeRow>,
    pub rksb_sdp_hierarchy: Vec<RksbCertResult>,
    pub aklt_martingale_open_gaps: Vec<MartingaleGapCert>,
    pub super_ltqo_verification: Vec<SuperLtqoRow>,
    pub mps_nogo_suite: MpsNoGoSuite,
    pub unitary_disentangler: UnitaryDisentanglerResult,
    pub sw1_localization: Sw1LocalizationReport,
    pub step1_block_certs: Vec<Step1BlockCert>,
    pub stability_audit: StabilityAuditReport,
}

/// Outer envelope with `payload_sha256` hash over canonical payload JSON.
#[derive(Debug, Clone, Serialize)]
pub struct VerifiedReportEnvelope {
    pub payload_sha256: String,
    pub payload: HaldanePathPayload,
}

/// Runs the full or smoke deterministic verification suite and hashes the canonical payload.
pub fn run_verification_suite(smoke: bool) -> VerifiedReportEnvelope {
    let rp_lambdas = [0.0, 0.5, 0.9, 1.0, 1.1];
    let reflection_positivity_obstruction =
        run_reflection_positivity_obstruction(&rp_lambdas, 0.05);

    let knabe_gm_hierarchy = run_knabe_gm_hierarchy(if smoke { 5 } else { 7 });

    let rksb_ns: Vec<usize> = if smoke { vec![3, 4, 5] } else { vec![3, 4, 5, 6] };
    let mut rksb_sdp_hierarchy = Vec::new();
    for &n in &rksb_ns {
        rksb_sdp_hierarchy.push(solve_rksb_aklt_sdp(n, n <= 5));
    }
    let delta_pbc = rksb_sdp_hierarchy
        .last()
        .map(|r| r.certified_outward_delta_2p2)
        .unwrap_or(0.69604);

    // Uniform open-chain AKLT gaps via unweighted m=2 and weighted half-overlap Martingale!
    let mut aklt_martingale_open_gaps = vec![
        certify_aklt_martingale_open_gap(2, 2, false), // classic unweighted m=2 (2m=4)
        certify_aklt_martingale_open_gap(2, 2, true),  // weighted m=2, s=2 (block 4)
        certify_aklt_martingale_open_gap(4, 2, true),  // weighted m=2, s=4 (block 6)
    ];
    if !smoke {
        aklt_martingale_open_gaps.push(certify_aklt_martingale_open_gap(5, 2, true));  // weighted m=2, s=5 (block 7)
        aklt_martingale_open_gaps.push(certify_aklt_martingale_open_gap(3, 3, false)); // unweighted m=3 (block 6)
        aklt_martingale_open_gaps.push(certify_aklt_martingale_open_gap(3, 3, true));  // weighted m=3, s=3 (block 6)
        aklt_martingale_open_gaps.push(certify_aklt_martingale_open_gap(4, 3, true));  // weighted m=3, s=4 (block 7)
    }

    let gamma_open_m2 = aklt_martingale_open_gaps[0].uniform_open_gap_lower_2p2;
    let gamma_open_best = aklt_martingale_open_gaps
        .iter()
        .map(|c| c.uniform_open_gap_lower_2p2)
        .fold(0.0f64, f64::max);

    let super_ltqo_verification = verify_super_ltqo_chains(if smoke { 7 } else { 10 });
    let mps_nogo_suite = run_mps_nogo_suite(!smoke);
    let unitary_disentangler = run_unitary_disentangler_suite();
    let sw1_localization = check_single_bond_sw1_localization(if smoke { 8 } else { 10 });

    let step1_block_certs = vec![
        certify_step1_block_generator(0),
        certify_step1_block_generator(1),
        certify_step1_block_generator(2),
    ];
    let stability_audit =
        run_stability_audit(gamma_open_best, gamma_open_m2, delta_pbc, &step1_block_certs[2]);

    let payload = HaldanePathPayload {
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        reflection_positivity_obstruction,
        knabe_gm_hierarchy,
        rksb_sdp_hierarchy,
        aklt_martingale_open_gaps,
        super_ltqo_verification,
        mps_nogo_suite,
        unitary_disentangler,
        sw1_localization,
        step1_block_certs,
        stability_audit,
    };

    let canonical_payload_json =
        to_pretty_json_deterministic(&payload).expect("canonical payload JSON");
    let mut hasher = Sha256::new();
    hasher.update(canonical_payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    VerifiedReportEnvelope {
        payload_sha256,
        payload,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lie_schwinger::gaussian_lr_linear_contraction;
    use crate::rksb_sdp::exact_rational_ldlt_pd;
    use crate::su2_aklt::{
        brauer_quadrupole_eigenvalue, exact_aklt_mps_overlap_eps, two_site_projectors,
    };
    use num_bigint::BigInt;
    use num_rational::BigRational;

    #[test]
    fn test_brauer_and_marshall_obstruction_sign_flip_at_lambda_one() {
        let ops = two_site_projectors();
        let eye9 = nalgebra::DMatrix::<f64>::identity(9, 9);
        assert!((&ops.p0 + &ops.p1 + &ops.p2 - &eye9).norm() < 1e-13);
        assert!((&ops.p0 * &ops.p0 - &ops.p0).norm() < 1e-13);
        assert!((&ops.p2 * &ops.p2 - &ops.p2).norm() < 1e-13);
        assert!((&ops.p0 * &ops.p2).norm() < 1e-13);

        // Exact Brauer L=2 quadrupole eigenvalue sign flip across lambda = 1
        assert!(brauer_quadrupole_eigenvalue(0.0, 0.05) < 0.0);
        assert!(brauer_quadrupole_eigenvalue(0.5, 0.05) < 0.0);
        assert!(brauer_quadrupole_eigenvalue(0.9, 0.05) < 0.0);
        assert!(brauer_quadrupole_eigenvalue(1.0, 0.05) > 0.0);
        assert!(brauer_quadrupole_eigenvalue(1.1, 0.05) > 0.0);

        // M=3 (729x729) spatial transfer matrix complex-eigenvalue obstruction
        let rows = run_reflection_positivity_obstruction(&[0.0, 0.5, 0.9, 1.0, 1.1], 0.05);
        assert_eq!(rows[0].m3_complex_eigenvalue_count, 366);
        assert_eq!(rows[1].m3_complex_eigenvalue_count, 242);
        assert_eq!(rows[2].m3_complex_eigenvalue_count, 32);
        assert_eq!(rows[3].m3_complex_eigenvalue_count, 0);
        assert_eq!(rows[4].m3_complex_eigenvalue_count, 0);
        assert!(!rows[0].marshall_stoquastic);
        assert!(!rows[2].marshall_stoquastic);
        assert!(rows[3].marshall_stoquastic);
        assert!(rows[4].marshall_stoquastic);
        assert!((rows[0].marshall_min_offdiag + 1.0 / 3.0).abs() < 1e-13);
    }

    #[test]
    fn test_exact_su2_aklt_super_ltqo_all_bonds() {
        let rows = verify_super_ltqo_chains(7);
        for row in &rows {
            assert!(
                row.j0_max_bond_error < 1e-13,
                "J=0 Super-LTQO error {} at L={}",
                row.j0_max_bond_error,
                row.chain_length
            );
            assert!(
                row.j1_max_bond_error < 1e-13,
                "J=1 Super-LTQO error {} at L={}",
                row.j1_max_bond_error,
                row.chain_length
            );
            assert!(row.aklt_annihilation_residual < 1e-13);
            assert!(row.exact_op_norm <= row.sharp_universal_upper_9_times_3_neg_l + 1e-14);
        }
        // Sharp equality witness at L=3: exact op norm = 1/3 = 9 * 3^{-3}!
        assert!((rows[1].exact_op_norm - 1.0 / 3.0).abs() < 1e-14);
    }

    #[test]
    fn test_rksb_sdp_and_exact_rational_ldlt_with_negative_control() {
        let r4 = solve_rksb_aklt_sdp(4, true);
        assert!(r4.delta_p2 > 0.2939 && r4.delta_p2 < 0.2940);
        assert!(r4.min_eig_full > -1e-12);
        assert!(r4.max_ker_err < 1e-12);
        assert!(r4.weyl_certified_pd);
        assert!(r4.exact_rational_ldlt_verified);

        let r5 = solve_rksb_aklt_sdp(5, true);
        assert!(r5.delta_p2 > 0.3480 && r5.delta_p2 < 0.3481);
        assert!(r5.weyl_certified_pd);
        assert!(r5.exact_rational_ldlt_verified);

        // Negative control on exact_rational_ldlt_pd: indefinite matrix MUST fail!
        let neg = vec![
            vec![BigRational::from_integer(BigInt::from(1)), BigRational::from_integer(BigInt::from(2))],
            vec![BigRational::from_integer(BigInt::from(2)), BigRational::from_integer(BigInt::from(1))],
        ];
        assert!(exact_rational_ldlt_pd(2, &neg).is_err());
    }

    #[test]
    fn test_martingale_open_chain_and_exact_overlap_monotonicity() {
        // Exact overlap eps_m decays geometrically as 3^{-m}
        let e2 = exact_aklt_mps_overlap_eps(0.0, 1.0 / 9.0, 0.0);
        let e3 = exact_aklt_mps_overlap_eps(0.0, -1.0 / 27.0, 0.0);
        assert!(e2 > 0.0 && e2 < 0.2);
        assert!(e3 > 0.0 && e3 < e2 / 2.5);

        // Exact Bell-basis analytical overlap verification across dense (q_l, q_r) grid!
        for &ql in &[-1.0 / 3.0, -0.2, -0.1, 0.0, 0.05, 1.0 / 9.0] {
            for &qr in &[-1.0 / 3.0, -0.2, -0.1, 0.0, 0.05, 1.0 / 9.0] {
                let e2_mat = exact_aklt_mps_overlap_eps(ql, 1.0 / 9.0, qr);
                let (l2, l0, l1) = crate::su2_aklt::exact_aklt_overlap_analytic_sq(ql, 1.0 / 9.0, qr);
                assert!((e2_mat - l2.max(l0).max(l1).sqrt()).abs() < 1e-13);
                assert!(e2_mat <= 1.0 / 7.0 + 1e-13);

                let e3_mat = exact_aklt_mps_overlap_eps(ql, -1.0 / 27.0, qr);
                let (m2, m0, m1) =
                    crate::su2_aklt::exact_aklt_overlap_analytic_sq(ql, -1.0 / 27.0, qr);
                assert!((e3_mat - m2.max(m0).max(m1).sqrt()).abs() < 1e-13);
                assert!(e3_mat <= 1.0 / 20.0 + 1e-13);
            }
        }

        let c_unw = certify_aklt_martingale_open_gap(2, 2, false);
        let c_w2 = certify_aklt_martingale_open_gap(4, 2, true);
        assert!(c_unw.short_chains_min_gap_2p2 > 1.0);
        assert!(c_unw.uniform_open_gap_lower_2p2 > 0.25);
        assert!(
            c_w2.uniform_open_gap_lower_2p2 > c_unw.uniform_open_gap_lower_2p2,
            "Weighted half-overlap Martingale must strictly beat unweighted 2-overlap!"
        );
    }

    #[test]
    fn test_mps_nogo_and_step1_localization_and_negative_controls() {
        let mps = run_mps_nogo_suite(false);
        assert_eq!(mps.d4_dim_s4, 4);
        assert!(mps.d4_structurally_non_injective);

        // Check D=6 has larger eps_diag than D=2 at k=4, lambda=1
        let d2_k4 = mps
            .rows
            .iter()
            .find(|r| r.bond_dim == 2 && r.k_sites == 4)
            .unwrap();
        let d6_k4 = mps
            .rows
            .iter()
            .find(|r| r.bond_dim == 6 && r.k_sites == 4)
            .unwrap();
        assert!(d6_k4.eps_diag > 5.0 * d2_k4.eps_diag);
        assert!(d6_k4.eps_over_parent_gap.unwrap() > 10.0);

        let s1 = certify_step1_block_generator(2);
        assert!(s1.s_op_norm > 0.167 && s1.s_op_norm < 0.1681);
        assert!(s1.boundary_leak_offdiag_norm > 0.034 && s1.boundary_leak_offdiag_norm < 0.0347);
        assert!((s1.delta_ltqo_norm - 81.0 / 11102.0).abs() < 1e-12);
        assert!(s1.d0_q_block_norm <= 0.671);
        assert!(s1.d0_full_norm <= 2.0 / 3.0 + 1e-12);

        let loc = check_single_bond_sw1_localization(8);
        assert!(loc.cg_residual < 1e-11);
        assert!(loc.rayleigh_over_aklt_gap > 4.5);
        assert!(loc.adjacent_decay_ratio > 15.0);

        // Gaussian-LR bare contraction sanity + full stability audit negative controls
        let (es, elr, elin) = gaussian_lr_linear_contraction(0.392, 2.6, 34, 1.0, 5.2, 0.001);
        assert!(es < 0.60 && elr < 0.12 && elin < 0.76);

        let audit = run_stability_audit(0.403376, 0.29818, 0.69952, &s1);
        assert!(audit.unconditional_gaussian_lr_direct.is_unconditional);
        assert!(audit.unconditional_gaussian_lr_direct.lambda_star > 0.0);
        assert!(audit.unconditional_gaussian_lr_direct.neg_ctrl_fails_contraction);
        assert!(audit.unconditional_gaussian_lr_step1.is_unconditional);
        assert!(
            audit.unconditional_gaussian_lr_step1.lambda_star
                > audit.unconditional_gaussian_lr_direct.lambda_star
        );
        assert!(audit.unconditional_gaussian_lr_step1.neg_ctrl_fails_contraction);
        assert!(audit.lean_unconditional_gaussian_lr.is_unconditional);
        assert!(audit.lean_unconditional_gaussian_lr.neg_ctrl_fails_contraction);
        assert!(!audit.conditional_buffered_aklt_step1.is_unconditional);
        assert!(
            audit.conditional_buffered_aklt_step1.lambda_star
                > audit.conditional_buffered_generic_m2.lambda_star
        );
        assert!(audit.conditional_buffered_aklt_step1.neg_ctrl_fails_contraction);
        assert!(audit.lean_conditional_buffered_step1.neg_ctrl_fails_contraction);
    }
}
