#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic verification suite for unconditional infinite-chain spectral-gap
//! closure beyond `4.0 x 10^{-3}` along the spin-1 AKLT-to-Heisenberg path via
//! prefix-suffix weighted open-chain Gosset-Mozgunov-Knabe bounds, `sqrt(3)`
//! first-step Volterra propagation, decoupled exterior shift-counting, center-grouped
//! three-layer unitary preconditioning `U_2 U_{1b} U_{1a}`, exact finite-range
//! negative-binomial BCH, and conformal Euler continuation across complex Kato
//! branch points.

pub mod analyticity_euler;
pub mod binomial_volterra;
pub mod fusion;
pub mod open_knabe;
pub mod telescoped_step2;

use base::json::to_pretty_json_deterministic;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::analyticity_euler::{run_analyticity_and_euler_suite, AnalyticityEulerReport};
use crate::binomial_volterra::{
    certify_all_closure_witnesses, ClosureWitnessRow, RationalClusterConstants,
};
use crate::open_knabe::{verify_weighted_open_knabe_suite, OpenKnabeReport};
use crate::telescoped_step2::{
    audit_nested_aklt_commutators, certify_telescoped_center_grouped_b1a3, NestedCommutatorAudit,
    TelescopedStep2Cert,
};

#[derive(Debug, Clone, Serialize)]
pub struct HaldaneHomotopyPayload {
    pub mode: String,
    pub open_knabe: OpenKnabeReport,
    pub nested_commutators: NestedCommutatorAudit,
    pub telescoped_step2: TelescopedStep2Cert,
    pub outward_rounded_rationals: RationalClusterConstants,
    pub closure_witnesses: Vec<ClosureWitnessRow>,
    pub analyticity_euler: AnalyticityEulerReport,
}

#[derive(Debug, Clone, Serialize)]
pub struct VerifiedReportEnvelope {
    pub payload_sha256: String,
    pub payload: HaldaneHomotopyPayload,
}

/// Runs the deterministic verification suite (`smoke = true` fast mode, `smoke = false` full mode).
pub fn run_verification_suite(smoke: bool) -> VerifiedReportEnvelope {
    let open_knabe = verify_weighted_open_knabe_suite(smoke);
    let nested_commutators = audit_nested_aklt_commutators();
    let gamma_open_exact = if smoke {
        0.651577
    } else {
        open_knabe.headline_gamma_open
    };
    let gamma_open_lean = if smoke {
        0.651
    } else {
        assert!(
            (open_knabe.headline_rational_floor - 0.651).abs() < 1e-12,
            "Unexpected M=11 rational floor: {}",
            open_knabe.headline_rational_floor
        );
        open_knabe.headline_rational_floor
    };

    let telescoped_step2 = certify_telescoped_center_grouped_b1a3(gamma_open_lean);
    let outward_rounded_rationals = RationalClusterConstants::build_and_verify(&telescoped_step2);
    let closure_witnesses = certify_all_closure_witnesses(
        &outward_rounded_rationals,
        gamma_open_exact,
        gamma_open_lean,
    );
    let analyticity_euler = run_analyticity_and_euler_suite(smoke);

    let payload = HaldaneHomotopyPayload {
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        open_knabe,
        nested_commutators,
        telescoped_step2,
        outward_rounded_rationals,
        closure_witnesses,
        analyticity_euler,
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
    use crate::analyticity_euler::euler_conformal_coeffs;
    use crate::binomial_volterra::{
        exact_sd_comm_bound, exact_volterra_all_distances, exact_volterra_sqrt3, neg_binom_tail,
        volterra_base_weights,
    };
    use crate::fusion::{
        aklt_h0_dense, boundary_traceless_norm, kernel_projectors, map_comm, map_op_norm,
        operator_norm, FusionBasis,
    };
    use crate::open_knabe::{nachtergaele_factor, refined_onesided_martingale_factor};

    #[test]
    fn negative_binomial_tail_matches_direct_series() {
        for &q in &[0.05f64, 0.15, 0.30] {
            for &(c, m0) in &[
                (1usize, 1usize),
                (1, 2),
                (1, 3),
                (2, 1),
                (2, 2),
                (2, 3),
                (3, 1),
            ] {
                let closed = neg_binom_tail(c, m0, q);
                let mut direct = 0.0f64;
                for m in m0..120 {
                    let mut binom = 1.0f64;
                    for j in 1..=c {
                        binom *= ((m + j) as f64) / (j as f64);
                    }
                    direct += binom * q.powi(m as i32);
                }
                assert!(
                    (closed - direct).abs() < 1e-12,
                    "Mismatch for c={c}, m0={m0}, q={q}: closed={closed}, direct={direct}"
                );
            }
        }
    }

    #[test]
    fn sqrt3_volterra_matches_exact_ratio_on_bare_chain() {
        let b_max = 20usize;
        let w_zero = vec![0.0f64; b_max];
        let t_cut = 4.0f64;
        let beta = 2.5f64;
        let psi_std = exact_volterra_all_distances(b_max, 1.0, &w_zero, t_cut, beta);
        let psi_s3 = exact_volterra_sqrt3(b_max, &w_zero, t_cut, beta);
        let expected_ratio = 0.5 * 3.0f64.sqrt();
        for m in 1..=b_max {
            let ratio = psi_s3[m] / psi_std[m];
            assert!(
                (ratio - expected_ratio).abs() < 1e-12,
                "Bare ratio mismatch at m={m}: got {ratio}, expected {expected_ratio}"
            );
        }
    }

    #[test]
    fn frustration_free_containment_drops_commutator_norm_by_factor_two() {
        let fb4 = FusionBasis::build(4);
        let fb6 = FusionBasis::build(6);
        let h0_4 = aklt_h0_dense(&fb4);
        let (p4, q4, _) = kernel_projectors(&h0_4);
        let v4 = fb4.bond_op(1, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);
        let mut d4 = std::collections::BTreeMap::new();
        for (&j, q) in &q4 {
            d4.insert(j, q * &v4[&j] * q);
            assert!(operator_norm(&(d4[&j].clone() * &p4[&j])) < 1e-13);
        }
        let h0_6 = aklt_h0_dense(&fb6);
        let (p6, _, hi6) = kernel_projectors(&h0_6);
        let v6 = fb6.bond_op(2, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);
        let mut s6 = std::collections::BTreeMap::new();
        for &j in h0_6.keys() {
            let x = &hi6[&j] * &v6[&j] * &p6[&j];
            s6.insert(j, &x - x.transpose());
        }
        let d4_emb = crate::fusion::embed_dense_at(&fb6, &fb4, &d4, 1);
        let comm_norm = map_op_norm(&map_comm(&s6, &d4_emb));
        let prod_norm = map_op_norm(&s6) * map_op_norm(&d4);
        assert!(
            comm_norm <= prod_norm + 1e-12,
            "Containment factor-of-2 violated: ||[S,D]||={comm_norm} > ||S|| ||D||={prod_norm}"
        );
        let sd_b = exact_sd_comm_bound(6, 0.2, 4, 0.5, 0.67, 0.002);
        assert!(sd_b > 0.0);
    }

    #[test]
    fn schur_partial_trace_commutator_bound_holds_exactly() {
        let fb4 = FusionBasis::build(4);
        let fb3 = FusionBasis::build(3);
        let fb7 = FusionBasis::build(7);
        let a = fb4.bond_op(2, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);
        let b = fb4.bond_op(0, 0.0, 0.0, 2.0);
        let (a_edge, e1) = boundary_traceless_norm(&fb4, &fb3, &a, true);
        let (b_edge, e2) = boundary_traceless_norm(&fb4, &fb3, &b, false);
        assert!(e1 < 1e-12 && e2 < 1e-12);
        let a7 = crate::fusion::embed_dense_at(&fb7, &fb4, &a, 0);
        let b7 = crate::fusion::embed_dense_at(&fb7, &fb4, &b, 3);
        let exact_half_comm = 0.5 * map_op_norm(&map_comm(&a7, &b7));
        assert!(
            exact_half_comm <= a_edge * b_edge + 1e-12,
            "Single-site traceless commutator bound violated: {exact_half_comm} > {}",
            a_edge * b_edge
        );
    }

    #[test]
    fn refined_martingale_beats_nachtergaele_below_crossing() {
        for &eps in &[
            1.0 / 547.0,
            1.0 / 182.0,
            1.0 / 61.0,
            1.0 / 20.0,
            1.0 / 7.0,
            0.49,
        ] {
            assert!(refined_onesided_martingale_factor(eps) > nachtergaele_factor(eps));
        }
    }

    #[test]
    fn euler_conformal_map_reexpands_geometric_series_exactly() {
        let e: Vec<f64> = (0..=16)
            .map(|n| {
                if n == 0 {
                    0.0
                } else {
                    (-1.0f64).powi(n - 1) * 0.5f64.powi(n)
                }
            })
            .collect();
        let c = 0.6;
        let te = euler_conformal_coeffs(&e, c);
        let lam = 0.4;
        let w = lam / (1.0 + c * lam);
        let exact = 0.5 * lam / (1.0 + 0.5 * lam);
        let sum: f64 = te
            .iter()
            .enumerate()
            .map(|(m, &coeff)| coeff * w.powi(m as i32))
            .sum();
        assert!((sum - exact).abs() < 1e-10);
    }

    #[test]
    fn nested_commutators_verify_exact_sqrt3() {
        let nc = audit_nested_aklt_commutators();
        assert!(nc.comm_h0_h1_err < 1e-13);
        assert!(nc.comm_h0_h1_h2 < 2.04);
        assert!(nc.max_su2_general_comm_norm > 1.9);
        assert!(nc.max_su2_general_comm_norm <= nc.naive_general_ub + 1e-12);
    }

    #[test]
    fn closure_witnesses_and_negative_controls_are_deterministic() {
        let rats = RationalClusterConstants {
            l1a: 8,
            s1a: 1655.0 / 10000.0,
            d0a_comm: 0.5,
            d0a_full: 6663.0 / 10000.0,
            b1a_qq_2: 2514.0 / 10000.0,
            b1a_full_2: 2514.0 / 10000.0,
            r1a_del: 82.0 / 100000.0,
            r1a_br_off_2: 1524.0 / 100000.0,
            alpha_1a: 529.0 / 100.0,
            l1b: 15,
            s1b: 522.0 / 100000.0,
            d1b_q: 1645.0 / 100000.0,
            d1b_bqq: 778.0 / 100000.0,
            d1b_bfull: 778.0 / 100000.0,
            r1b_del: 38.0 / 100_000_000.0,
            r1b_bnd: 90.0 / 1_000_000.0,
            l2: 15,
            w2a_in: 2114.0 / 1000.0,
            r_w2a: 15,
            s2: 931.0 / 10000.0,
            d2_q: 2197.0 / 1000.0,
            d2_bqq: 1491.0 / 10000.0,
            d2_bfull: 1491.0 / 10000.0,
            r2_del: 28.0 / 1_000_000.0,
            r2_bnd: 3234.0 / 1_000_000.0,
            w2a_uns: 463.0 / 10000.0,
            r_w2a_uns: 16,
            all_rationals_strictly_dominate_floats: true,
        };
        let w1 = certify_all_closure_witnesses(&rats, 0.651577, 0.651);
        let w2 = certify_all_closure_witnesses(&rats, 0.651577, 0.651);
        let j1 = to_pretty_json_deterministic(&w1).expect("deterministic witness json");
        let j2 = to_pretty_json_deterministic(&w2).expect("deterministic witness json");
        assert_eq!(j1, j2);
        assert_eq!(w1.len(), 5);
        for w in &w1 {
            assert!(w.passed, "Closure witness {} failed", w.label);
            assert!(
                w.negative_control_failed,
                "Negative control for {} unexpectedly passed",
                w.label
            );
        }
        let w_test = volterra_base_weights(10, &[(4, 0.1)], 0.01);
        assert_eq!(w_test.len(), 10);
    }

    #[test]
    fn analyticity_euler_smoke_is_deterministic_and_converges_at_heisenberg() {
        let a1 = run_analyticity_and_euler_suite(true);
        let a2 = run_analyticity_and_euler_suite(true);
        let j1 = to_pretty_json_deterministic(&a1).expect("deterministic analyticity json");
        let j2 = to_pretty_json_deterministic(&a2).expect("deterministic analyticity json");
        assert_eq!(j1, j2);
        let l8 = a1
            .euler_conformal_heisenberg
            .iter()
            .find(|r| r.chain_sites == 8)
            .unwrap();
        let ord24 = l8.orders.last().unwrap();
        assert!(ord24.euler_c06_abs_err < 1e-6);
        assert!(ord24.raw_taylor_abs_err > 1e-2);
    }
}
