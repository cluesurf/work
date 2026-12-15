#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic verification suite for unconditional infinite-chain spectral-gap
//! closure via compact-support Kaiser-Bessel filtering, factored Toeplitz-Volterra
//! Lieb-Robinson propagation, all-scales `SU(2)` Super-LTQO, Rank-2/Rank-8 sparse-CG
//! preconditioning, and exact non-frustration-free LTI-SDP obstructions along the
//! spin-1 AKLT-to-Heisenberg path `H(lambda) = sum (2 P^(2)_{i,i+1} - lambda P^(0)_{i,i+1})`.

pub mod disentangler_path;
pub mod fusion;
pub mod kaiser_volterra;
pub mod martingale_ramp;
pub mod nonff_lti_sdp;
pub mod sparse_step1;
pub mod super_ltqo;

use base::json::to_pretty_json_deterministic;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::disentangler_path::{
    map_haldane_path, run_disentangler_homotopy_map, DisentanglerPathRow, HaldanePathRow,
};
use crate::fusion::FusionBasis;
use crate::kaiser_volterra::{
    optimize_single_stage_exact_volterra, optimize_two_stage_unconditional,
    SingleStageUnconditionalWitness, TwoStageUnconditionalWitness,
};
use crate::martingale_ramp::{certify_asymmetric_ramp_martingale, MartingaleRampReport};
use crate::nonff_lti_sdp::{
    audit_psd_gauged_nonff_gap_obstruction, solve_lti_energy_sdp, verify_even_odd_pbc_ceilings,
    EvenOddPlateauRow, NonFfEnergyBoundRow, NonFfGapObstructionRow,
};
use crate::sparse_step1::{certify_step1_dense, certify_step1_sparse, Step1Certificate};
use crate::super_ltqo::{
    audit_exact_aklt_commutators, verify_all_scales_su2_super_ltqo, AllScalesSuperLtqoRow,
    CommutatorAudit,
};

/// Certified periodic AKLT gap from the `n = 6` RKSB LTI-SDP hierarchy (`delta_0 = 0.69952`).
pub const CERTIFIED_PERIODIC_AKLT_GAP: f64 = 0.69952;

/// Complete deterministic payload serialized to JSON and hashed by SHA-256.
#[derive(Debug, Clone, Serialize)]
pub struct HaldaneClosurePayload {
    pub mode: String,
    pub commutators: CommutatorAudit,
    pub super_ltqo_all_scales: Vec<AllScalesSuperLtqoRow>,
    pub martingale_ramp: MartingaleRampReport,
    pub step1_b2_dense_vs_sparse_max_diff: f64,
    pub step1_certificates: Vec<Step1Certificate>,
    pub single_stage_exact_volterra: Vec<SingleStageUnconditionalWitness>,
    pub two_stage_exact_volterra: Vec<TwoStageUnconditionalWitness>,
    pub two_stage_chernoff_closed_form: Vec<TwoStageUnconditionalWitness>,
    pub two_stage_elementary_lean_match: Vec<TwoStageUnconditionalWitness>,
    pub disentangler_homotopy: Vec<DisentanglerPathRow>,
    pub even_odd_pbc_ceilings: Vec<EvenOddPlateauRow>,
    pub nonff_lti_energy_bounds: Vec<NonFfEnergyBoundRow>,
    pub nonff_extensive_floor_obstructions: Vec<NonFfGapObstructionRow>,
    pub haldane_path_map: Vec<HaldanePathRow>,
}

/// Outer envelope carrying `payload_sha256` over the canonical pretty JSON payload.
#[derive(Debug, Clone, Serialize)]
pub struct VerifiedReportEnvelope {
    pub payload_sha256: String,
    pub payload: HaldaneClosurePayload,
}

/// Runs the deterministic verification suite (`smoke = true` fast mode, `smoke = false` full mode).
pub fn run_verification_suite(smoke: bool) -> VerifiedReportEnvelope {
    let commutators = audit_exact_aklt_commutators();
    let super_ltqo_all_scales = verify_all_scales_su2_super_ltqo(smoke);
    let martingale_ramp = certify_asymmetric_ramp_martingale(smoke);
    let gamma_open = martingale_ramp.best_gamma_open;

    // Cross-check dense vs Rank-2/Rank-8 Sparse-CG at b_1 = 2 to < 1e-11
    let dense_b2 = certify_step1_dense(2);
    let bs: Vec<usize> = if smoke {
        vec![2, 3, 4]
    } else {
        vec![1, 2, 3, 4, 5, 6]
    };
    let mut step1_certificates = Vec::new();
    let mut b2_max_diff = 0.0f64;
    for &b in &bs {
        let cert = if b == 1 {
            certify_step1_dense(1)
        } else {
            certify_step1_sparse(b)
        };
        if b == 2 {
            b2_max_diff = (cert.s_op_norm - dense_b2.s_op_norm)
                .abs()
                .max((cert.delta_ltqo_norm - dense_b2.delta_ltqo_norm).abs())
                .max(
                    (cert.boundary_leak_offdiag_norm - dense_b2.boundary_leak_offdiag_norm).abs(),
                )
                .max((cert.boundary_comm_full_norm - dense_b2.boundary_comm_full_norm).abs())
                .max((cert.boundary_comm_qq_norm - dense_b2.boundary_comm_qq_norm).abs())
                .max((cert.overlap_v_comm_sum - dense_b2.overlap_v_comm_sum).abs());
            assert!(
                b2_max_diff < 1e-11,
                "Sparse vs dense Step-1 mismatch at b_1=2: {b2_max_diff:.3e}"
            );
        }
        step1_certificates.push(cert);
    }

    let delta_pbc = CERTIFIED_PERIODIC_AKLT_GAP;
    let mut single_stage_exact_volterra = Vec::new();
    let mut two_stage_exact_volterra = Vec::new();
    let mut two_stage_chernoff_closed_form = Vec::new();
    let mut two_stage_elementary_lean_match = Vec::new();

    for cert in &step1_certificates {
        if cert.buffer_b < 2 {
            continue;
        }
        let lbl_s1 = format!(
            "single_stage_kb_volterra_b{}_L{}",
            cert.buffer_b, cert.interval_len
        );
        single_stage_exact_volterra.push(optimize_single_stage_exact_volterra(
            &lbl_s1, gamma_open, delta_pbc, cert,
        ));

        let lbl_t2 = format!(
            "two_stage_exact_volterra_b{}_L{}",
            cert.buffer_b, cert.interval_len
        );
        two_stage_exact_volterra.push(optimize_two_stage_unconditional(
            &lbl_t2, gamma_open, delta_pbc, cert, false, false, smoke,
        ));

        if !smoke || cert.buffer_b == 4 {
            let lbl_ch = format!(
                "two_stage_chernoff_b{}_L{}",
                cert.buffer_b, cert.interval_len
            );
            two_stage_chernoff_closed_form.push(optimize_two_stage_unconditional(
                &lbl_ch, gamma_open, delta_pbc, cert, true, false, smoke,
            ));
            let lbl_el = format!(
                "two_stage_elementary_lean_b{}_L{}",
                cert.buffer_b, cert.interval_len
            );
            two_stage_elementary_lean_match.push(optimize_two_stage_unconditional(
                &lbl_el, gamma_open, delta_pbc, cert, true, true, smoke,
            ));
        }
    }

    let disentangler_homotopy = run_disentangler_homotopy_map(smoke);
    let path_lambdas: &[f64] = if smoke {
        &[0.0, 0.10, 0.50, 1.00]
    } else {
        &[0.0, 0.05, 0.10, 0.25, 0.50, 0.75, 1.00]
    };
    let haldane_path_map = map_haldane_path(path_lambdas);
    let even_odd_pbc_ceilings = verify_even_odd_pbc_ceilings(smoke);

    let max_n = if smoke { 5 } else { 6 };
    let mut nonff_lti_energy_bounds = Vec::new();
    let mut nonff_extensive_floor_obstructions = Vec::new();

    for n_sites in 3..=max_n {
        let fb_n = FusionBasis::build(n_sites);
        let fb_nm1 = FusionBasis::build(n_sites - 1);
        let (n_g, d_blocks) = fb_n.build_telescoping_gauge_blocks(&fb_nm1);
        let sdp_lambdas: &[f64] = if smoke {
            &[0.0, 0.50, 1.00]
        } else if n_sites <= 5 {
            &[0.0, 0.10, 0.25, 0.50, 0.75, 1.00]
        } else {
            &[0.10, 0.25, 0.50, 1.00]
        };

        for &lam in sdp_lambdas {
            let run_rat = n_sites <= 5 && ((lam - 0.50).abs() < 1e-9 || (lam - 1.00).abs() < 1e-9);
            let (row, tilde_h) =
                solve_lti_energy_sdp(n_sites, lam, &fb_n, &d_blocks, n_g, run_rat);
            if (n_sites == 4 || n_sites == 5) && lam > 0.0 {
                if let Some(pr) = haldane_path_map
                    .iter()
                    .find(|p| (p.lambda - lam).abs() < 1e-9)
                {
                    let (e_ref, e_src) = if (lam - 1.0).abs() < 1e-9 {
                        (-0.401484038971, "DMRG_L_inf")
                    } else {
                        (pr.e0_l10_pbc, "Lanczos_PBC_L10")
                    };
                    let delta_e = (e_ref - row.outward_certified_e0_lb).max(0.0);
                    let obs = audit_psd_gauged_nonff_gap_obstruction(
                        lam,
                        n_sites,
                        &tilde_h,
                        &fb_n,
                        e_ref,
                        e_src,
                        delta_e,
                        pr.gap_l10_pbc,
                    );
                    nonff_extensive_floor_obstructions.push(obs);
                }
            }
            nonff_lti_energy_bounds.push(row);
        }
    }

    let payload = HaldaneClosurePayload {
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        commutators,
        super_ltqo_all_scales,
        martingale_ramp,
        step1_b2_dense_vs_sparse_max_diff: b2_max_diff,
        step1_certificates,
        single_stage_exact_volterra,
        two_stage_exact_volterra,
        two_stage_chernoff_closed_form,
        two_stage_elementary_lean_match,
        disentangler_homotopy,
        even_odd_pbc_ceilings,
        nonff_lti_energy_bounds,
        nonff_extensive_floor_obstructions,
        haldane_path_map,
    };

    let canonical_json =
        to_pretty_json_deterministic(&payload).expect("canonical deterministic payload JSON");
    let mut hasher = Sha256::new();
    hasher.update(canonical_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    VerifiedReportEnvelope {
        payload_sha256,
        payload,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fusion::{exact_rational_ldlt_pd, rational_sym_matrix};
    use crate::kaiser_volterra::{
        bessel_i1, chernoff_inhomogeneous_source_bound, chernoff_volterra_both_sides,
        exact_volterra_all_distances, inhomogeneous_penetration_exact, kaiser_bessel_moment,
        volterra_base_weights,
    };
    use crate::martingale_ramp::{exact_aklt_overlap_numeric, exact_aklt_overlap_sup};
    use nalgebra::DMatrix;

    #[test]
    fn test_exact_aklt_commutator_identities() {
        let c = audit_exact_aklt_commutators();
        assert!((c.p2_p2_comm_norm - c.p2_p2_exact_sqrt3_over_4).abs() < 1e-12);
        assert!((c.h0_h0_comm_norm - c.h0_h0_exact_sqrt3).abs() < 1e-12);
        assert!((c.h0_p0_comm_norm - c.h0_p0_exact_4sqrt5_over_9).abs() < 1e-12);
        assert!((c.p0_p0_comm_norm - c.p0_p0_exact_2sqrt2_over_9).abs() < 1e-12);
        assert!(c.h0_double_comm_norm < 2.04 && c.h0_double_comm_norm > 2.03);
    }

    #[test]
    fn test_all_scales_super_ltqo_sharp_saturation() {
        let rows = verify_all_scales_su2_super_ltqo(true);
        let r21 = rows
            .iter()
            .find(|r| r.interior_len_k == 2 && r.buffer_b == 1)
            .unwrap();
        let r31 = rows
            .iter()
            .find(|r| r.interior_len_k == 3 && r.buffer_b == 1)
            .unwrap();
        let r41 = rows
            .iter()
            .find(|r| r.interior_len_k == 4 && r.buffer_b == 1)
            .unwrap();
        // Exact global SU(2) suprema attained by centered k-site AKLT singlet witness 2 P^(J=0)_{k,AKLT} - I:
        //   (k=2, b=1): 12/7 = 1.71428571...
        //   (k=3, b=1):  7/5 = 1.40000000...
        //   (k=4, b=1): 280/183 = 1.53005464...
        assert!((r21.exact_global_sup_inf_over_9_neg_b - 12.0 / 7.0).abs() < 1e-10);
        assert!((r31.exact_global_sup_inf_over_9_neg_b - 7.0 / 5.0).abs() < 1e-10);
        assert!((r41.exact_global_sup_inf_over_9_neg_b - 280.0 / 183.0).abs() < 1e-10);
        for r in &rows {
            assert!(
                (r.exact_global_sup_inf_over_9_neg_b - r.k_site_aklt_singlet_witness_inf_over_9_neg_b)
                    .abs()
                    < 1e-10
            );
            assert!(
                (r.exact_global_sup_inf_over_9_neg_b - r.exact_k_choi_inf_over_9_neg_b).abs()
                    < 1e-10
            );
            assert!(
                r.exact_global_sup_inf_over_9_neg_b <= r.universal_choi_inf_bound_over_9_neg_b + 1e-11
            );
            assert!(
                r.exact_global_sup_mid_over_9_neg_b <= r.universal_choi_mid_bound_over_9_neg_b + 1e-11
            );
        }
    }

    #[test]
    fn test_aklt_overlap_exact_m2_m3_m4() {
        assert!((exact_aklt_overlap_sup(2) - 1.0 / 7.0).abs() < 1e-12);
        assert!((exact_aklt_overlap_sup(3) - 1.0 / 20.0).abs() < 1e-12);
        assert!((exact_aklt_overlap_sup(4) - 1.0 / 61.0).abs() < 1e-12);
        assert!((exact_aklt_overlap_numeric(1, 4, 1) - 1.0 / 61.0).abs() < 1e-12);
    }

    #[test]
    fn test_dense_vs_sparse_step1_cross_check() {
        let dense = certify_step1_dense(2);
        let sparse = certify_step1_sparse(2);
        assert!((dense.s_op_norm - sparse.s_op_norm).abs() < 1e-11);
        assert!((dense.delta_ltqo_norm - sparse.delta_ltqo_norm).abs() < 1e-11);
        assert!(
            (dense.boundary_leak_offdiag_norm - sparse.boundary_leak_offdiag_norm).abs() < 1e-11
        );
        assert!((dense.boundary_comm_full_norm - sparse.boundary_comm_full_norm).abs() < 1e-11);
        assert!((dense.boundary_comm_qq_norm - sparse.boundary_comm_qq_norm).abs() < 1e-11);
        assert!((dense.overlap_v_comm_sum - sparse.overlap_v_comm_sum).abs() < 1e-11);
    }

    #[test]
    fn test_kaiser_bessel_and_chernoff_conservatism() {
        for &beta in &[0.5f64, 2.0, 7.5] {
            assert!(bessel_i1(beta) / beta.sinh() < 0.5);
            for n in 0..=12 {
                let mu = kaiser_bessel_moment(beta, n);
                assert!(mu > 0.0 && mu <= 1.0 / ((n + 1) as f64) + 1e-14);
            }
        }
        let fin = [(5usize, 1e-4f64), (10usize, 2e-5f64)];
        let w_tail = 1e-7;
        let b = 32usize;
        let t = 5.0;
        let beta = 2.0;
        let w_vec = volterra_base_weights(b, &fin, w_tail);
        let psi = exact_volterra_all_distances(b, 1.0, &w_vec, t, beta);
        let exact = psi[b];
        let (cb, cd) = chernoff_volterra_both_sides(b, 1.0, &fin, w_tail, t, beta, false);
        let (eb, ed) = chernoff_volterra_both_sides(b, 1.0, &fin, w_tail, t, beta, true);
        assert!(cb + cd >= exact, "Chernoff must upper-bound exact Volterra");
        assert!(
            eb + ed >= cb + cd,
            "Elementary Chernoff must upper-bound Bessel Chernoff"
        );
        // Also verify inhomogeneous penetration Chernoff upper-bounds exact ODE penetration!
        let p_test = 4usize;
        let m_test = b - p_test;
        let exact_p = inhomogeneous_penetration_exact(m_test, p_test, &psi, &fin, w_tail, t, beta);
        let (cb_p, cd_p) = chernoff_volterra_both_sides(m_test, 1.0, &fin, w_tail, t, beta, true);
        let src_p = chernoff_inhomogeneous_source_bound(m_test, p_test, 1.0, &fin, w_tail, t);
        assert!(
            cb_p + cd_p + src_p >= exact_p,
            "Chernoff inhomogeneous penetration bound must upper-bound exact ODE"
        );
    }

    #[test]
    fn test_rational_ldlt_positive_and_indefinite_negative_control() {
        let fb4 = FusionBasis::build(4);
        let fb3 = FusionBasis::build(3);
        let (n_g, d_blocks) = fb4.build_telescoping_gauge_blocks(&fb3);
        let (row, _) = solve_lti_energy_sdp(4, 1.0, &fb4, &d_blocks, n_g, true);
        assert!(row.rational_ldlt_verified);
        assert!((row.e0_lb_sdot_units - (-1.5)).abs() < 1e-8);

        // Negative control: strictly indefinite symmetric matrix must fail exact_rational_ldlt_pd!
        let indef = DMatrix::from_row_slice(2, 2, &[1.0, 2.0, 2.0, 1.0]);
        let qm = rational_sym_matrix(&indef, 1_000_000, 0);
        assert!(exact_rational_ldlt_pd(2, &qm).is_err());
    }

    #[test]
    fn test_smoke_suite_deterministic_and_negative_controls() {
        let r1 = run_verification_suite(true);
        let r2 = run_verification_suite(true);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        assert!(r1.payload.martingale_ramp.best_gamma_open > 0.409);
        for w in &r1.payload.two_stage_exact_volterra {
            assert!(w.neg_ctrl_fails, "Negative control must fail for {}", w.label);
            assert!(w.certified_gap_at_star > 0.68);
        }
        for w in &r1.payload.two_stage_elementary_lean_match {
            assert!(w.neg_ctrl_fails, "Negative control must fail for {}", w.label);
            assert!(
                w.lambda_star > 5.0e-5,
                "Smoke elementary Lean-match bound (b_1=4, L_blk=7) must exceed 5e-5, got {:.3e}",
                w.lambda_star
            );
        }
        // Verify smooth ground-state spin-spin correlators at lambda = 0.0 and 0.10 (no Lanczos drift)
        let r_lam01 = r1
            .payload
            .haldane_path_map
            .iter()
            .find(|p| (p.lambda - 0.10).abs() < 1e-9)
            .unwrap();
        assert!(
            r_lam01.corr_r1_l10 > -0.48 && r_lam01.corr_r1_l10 < -0.43,
            "L=10 lambda=0.10 nearest-neighbor correlator out of smooth range: {}",
            r_lam01.corr_r1_l10
        );
        assert!(
            r_lam01.xi_est_l10 > 1.0 && r_lam01.xi_est_l10 < 2.0,
            "L=10 lambda=0.10 correlation length out of smooth range: {}",
            r_lam01.xi_est_l10
        );
    }

    #[test]
    fn test_single_stage_elementary_lean_b6_500x_certificate() {
        // Matches Lean Theorem 4 exact outward-rounded b_1 = 6 single-stage elementary Chernoff-Volterra
        // certificate at T = 5, b = 46, k_1 = 1/625, k_inf = 3/20000, rho = 39/50, tau = 221/250.
        let s_op = 1651.0 / 10000.0;
        let d_ltqo = 12.0 / 10_000_000.0;
        let d0_q = 6667.0 / 10000.0;
        let d0_full = 2.0 / 3.0;
        let leak = 78.0 / 1_000_000.0;
        let b_full = 1231.0 / 10000.0;
        let sum_vs = 1286.0 / 1000.0;
        let gamma_open = 422.0 / 1000.0;
        let delta_pbc = 69952.0 / 100000.0;
        let alpha_cap = 27.0 / 2000.0;
        let t_cut = 5.0;
        let b_buf = 46usize;
        let k1: f64 = 1.0 / 625.0;
        let kinf: f64 = 3.0 / 20000.0;
        let dk_s1: f64 = 1.0 / 10.0;
        let rho: f64 = 39.0 / 50.0;
        let tau: f64 = 221.0 / 250.0;

        let eval = |lam: f64| -> (bool, f64, f64) {
            let gamma_eff = (1.0 - alpha_cap) * gamma_open;
            let beta = gamma_eff * t_cut;
            let kpre = k1 + dk_s1;
            let e1_lin = lam * (d_ltqo * (14.0 * k1).exp() + 2.0 * leak * (15.0 * k1).exp());
            let e1_quad = lam
                * lam
                * (0.5 * sum_vs * (15.0 * k1).exp()
                    + 27.0 * s_op * d0_full * (27.0 * k1).exp()
                    + 56.0 * s_op * b_full * (28.0 * k1).exp());
            let r_s1 = 2.0 * (-k1).exp() * lam * s_op * (14.0 * kpre).exp() / dk_s1;
            let v_k = (2.0 / 3.0) * (2.0 * kpre).exp();
            let r_k = d0_full * (14.0 * kpre).exp() + 2.0 * b_full * (15.0 * kpre).exp();
            let e1 = e1_lin + e1_quad + lam * (v_k + r_k / 3.0) * r_s1 * r_s1 / (1.0 - r_s1);
            let a_s1 = lam * (13.0 * d0_q + 28.0 * b_full) / gamma_open;
            let w_ge2 = 2.0 * (-2.0 * kinf).exp() * e1 / (1.0 - rho);
            let w_d1 = lam * (d0_q + 2.0 * b_full);
            let fin = [(14usize, w_d1)];
            let (cb, cd) = chernoff_volterra_both_sides(b_buf, 1.0, &fin, w_ge2, t_cut, beta, true);
            let e2k1b = (2.0 * k1 * (b_buf as f64)).exp();
            let eta_bare = e2k1b * (beta / beta.sinh() + 2.0 * 9.0f64.powi(-(b_buf as i32)))
                + (k1 * ((2 * b_buf + 1) as f64)).exp() * cb;
            let eta_dress = (k1 * ((2 * b_buf + 1) as f64)).exp() * cd;
            let m_ext = b_buf - 13;
            let (cb_e, cd_e) =
                chernoff_volterra_both_sides(m_ext, 1.0, &fin, w_ge2, t_cut, beta, true);
            let src_e = chernoff_inhomogeneous_source_bound(m_ext, 13, 1.0, &fin, w_ge2, t_cut);
            let ms0 = 0.5 * t_cut;
            let fac_ext = (4.0 * ms0).min(cb_e + cd_e + src_e);
            let d1_strad = lam * (13.0 * d0_q + 28.0 * b_full);
            let eta_ext_d1 = d1_strad * (k1 * ((2 * b_buf + 14) as f64)).exp() * fac_ext;
            let m_s = ms0 * e2k1b;
            let b_diag = 2.0 * e2k1b;
            let dk1 = (1.0 - tau) * (k1 - kinf);
            let eta_ext_ge2 = 4.0
                * (-kinf).exp()
                * m_s
                * (b_diag * e1 / (std::f64::consts::E * dk1 * (1.0 - rho / tau)));
            let eta_tot = eta_bare + eta_dress + eta_ext_d1 + eta_ext_ge2;
            let c_bch = 1.0 + e2k1b + 0.5 * eta_tot;
            let r1 = 2.0 * (-kinf).exp() * m_s * e1 / dk1;
            let lhs = eta_tot + c_bch * r1 / (1.0 - r1);
            let alpha_tot = a_s1
                + ((-kinf).exp() / (std::f64::consts::E * kinf * gamma_open))
                    * b_diag
                    * (1.0 + c_bch * r1 / (1.0 - r1))
                    * e1
                    / (1.0 - rho);
            let gap = (1.0 - alpha_tot) * delta_pbc;
            (
                r1 < 0.5 && lhs <= rho && alpha_tot <= alpha_cap && gap >= 0.69,
                lhs,
                gap,
            )
        };

        let (ok_pass, lhs_pass, gap_pass) = eval(1.5e-4);
        assert!(
            ok_pass && lhs_pass < 0.77 && gap_pass > 0.6905,
            "Lean 500x single-stage witness must pass at 1.5e-4: ok={ok_pass} lhs={lhs_pass} gap={gap_pass}"
        );
        // Negative control above the elementary single-stage threshold must fail
        let (ok_fail, _, _) = eval(2.5e-4);
        assert!(!ok_fail, "Negative control at 2.5e-4 must fail");
    }
}
