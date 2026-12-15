#![forbid(unsafe_code)]
#![deny(warnings)]

//! Zero-link Gauss-law freeze obstruction, separating line-parity immobility,
//! and minimal spin-1/2 (`d_l = 2`) U(1) quantum-link dynamical lifting vs
//! bare 0-link hopping negative control.

use std::f64::consts::PI;

use serde::Serialize;

use crate::algebra::{Mat, C};

#[derive(Debug, Clone, Serialize)]
pub struct MinimalHoppingSample {
    pub theta: f64,
    pub unitarity_frob_err: f64,
    pub gauss_g0_comm_frob: f64,
    pub gauss_g1_comm_frob: f64,
    pub transfer_prob_numeric: f64,
    pub transfer_prob_analytic: f64,
    pub transfer_prob_abs_err: f64,
    pub bare_hopping_g0_comm_frob: f64,
    pub bare_hopping_g0_comm_analytic: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ZeroLinkAudit {
    pub hilbert_dim: usize,
    pub max_unitarity_err: f64,
    pub max_gauss_comm_err: f64,
    pub min_bare_hopping_violation: f64,
    pub samples: Vec<MinimalHoppingSample>,
}

pub fn run_zero_link_audit() -> ZeroLinkAudit {
    let dim = 8usize;
    let idx = |n0: usize, n1: usize, e: usize| (n0 << 2) | (n1 << 1) | e;

    let mut g0 = Mat::zeros(dim);
    let mut g1 = Mat::zeros(dim);
    for n0 in 0..2 {
        for n1 in 0..2 {
            for e in 0..2 {
                let s = idx(n0, n1, e);
                let ev = (e as f64) - 0.5;
                g0.set(s, s, C::new(ev - n0 as f64, 0.0));
                g1.set(s, s, C::new(-ev - n1 as f64, 0.0));
            }
        }
    }

    // Minimal gauge-invariant hopping: |0,1,-1/2> <-> |1,0,+1/2>
    let mut h_hop = Mat::zeros(dim);
    h_hop.set(idx(1, 0, 1), idx(0, 1, 0), C::ONE);
    h_hop.set(idx(0, 1, 0), idx(1, 0, 1), C::ONE);

    // Negative control: bare 0-link hopping without link raising/lowering.
    let mut h_bad = Mat::zeros(dim);
    for e in 0..2 {
        h_bad.set(idx(1, 0, e), idx(0, 1, e), C::ONE);
        h_bad.set(idx(0, 1, e), idx(1, 0, e), C::ONE);
    }

    let id8 = Mat::eye(dim);
    let thetas = [0.3, PI / 4.0, PI / 2.0, 1.3];
    let mut samples = Vec::with_capacity(thetas.len());
    let mut max_unitarity_err = 0.0f64;
    let mut max_gauss_comm_err = 0.0f64;
    let mut min_bare_hopping_violation = f64::INFINITY;

    for &theta in &thetas {
        let u_hop = h_hop.scale(C::new(0.0, -theta)).expm();
        let u_bad = h_bad.scale(C::new(0.0, -theta)).expm();
        let unitarity_frob_err = u_hop.dag().mul(&u_hop).sub(&id8).frob_norm();
        let gauss_g0_comm_frob = u_hop.comm(&g0).frob_norm();
        let gauss_g1_comm_frob = u_hop.comm(&g1).frob_norm();
        let transfer_prob_numeric = u_hop.get(idx(1, 0, 1), idx(0, 1, 0)).norm2();
        let transfer_prob_analytic = theta.sin().powi(2);
        let transfer_prob_abs_err = (transfer_prob_numeric - transfer_prob_analytic).abs();
        let bare_hopping_g0_comm_frob = u_bad.comm(&g0).frob_norm();
        // On 2 sectors (e=0, e=1), each 2x2 block contributes 2 * sin^2(theta) to ||[U_bad, G_0]||_F^2,
        // wait: check both e=0 and e=1: each 2x2 block has off-diag +-i*sin(theta), commutator has 2 off-diag entries
        // of magnitude |sin(theta)| -> sum of squares per block = 2*sin^2(theta), across 2 blocks = 4*sin^2(theta),
        // so Frobenius norm = 2 * |sin(theta)|!
        let bare_hopping_g0_comm_analytic = 2.0 * theta.sin().abs();

        max_unitarity_err = max_unitarity_err.max(unitarity_frob_err);
        max_gauss_comm_err = max_gauss_comm_err
            .max(gauss_g0_comm_frob)
            .max(gauss_g1_comm_frob);
        min_bare_hopping_violation = min_bare_hopping_violation.min(bare_hopping_g0_comm_frob);

        samples.push(MinimalHoppingSample {
            theta,
            unitarity_frob_err,
            gauss_g0_comm_frob,
            gauss_g1_comm_frob,
            transfer_prob_numeric,
            transfer_prob_analytic,
            transfer_prob_abs_err,
            bare_hopping_g0_comm_frob,
            bare_hopping_g0_comm_analytic,
        });
    }

    ZeroLinkAudit {
        hilbert_dim: dim,
        max_unitarity_err,
        max_gauss_comm_err,
        min_bare_hopping_violation,
        samples,
    }
}
