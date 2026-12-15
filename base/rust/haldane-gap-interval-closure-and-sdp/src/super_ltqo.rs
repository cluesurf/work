//! Exact AKLT 3-site/4-site commutator norms and all-scales `SU(2)` Super-LTQO
//! sharpness verification (`<= (16 / (9 (1 - 3^{1-L}))) * 9^{-b} ||O_I||_op`).

use std::collections::BTreeMap;

use nalgebra::DMatrix;
use serde::Serialize;

use crate::fusion::{eigh_matrix, operator_norm, FusionBasis};

/// Exact operator norms of adjacent spin-1 AKLT and singlet bond commutators.
#[derive(Debug, Clone, Serialize)]
pub struct CommutatorAudit {
    pub p2_p2_comm_norm: f64,
    pub p2_p2_exact_sqrt3_over_4: f64,
    pub h0_h0_comm_norm: f64,
    pub h0_h0_exact_sqrt3: f64,
    pub h0_p0_comm_norm: f64,
    pub h0_p0_exact_4sqrt5_over_9: f64,
    pub p0_p0_comm_norm: f64,
    pub p0_p0_exact_2sqrt2_over_9: f64,
    pub h0_double_comm_norm: f64,
    pub aklt_exact_j_c: f64,
}

/// Computes exact 3-site and 4-site AKLT commutator norms in the `SU(2)` fusion basis.
pub fn audit_exact_aklt_commutators() -> CommutatorAudit {
    let f3 = FusionBasis::build(3);
    let p2_0 = f3.bond_op(0, 0.0, 0.0, 1.0);
    let p2_1 = f3.bond_op(1, 0.0, 0.0, 1.0);
    let p0_0 = f3.bond_op(0, 1.0, 0.0, 0.0);
    let p0_1 = f3.bond_op(1, 1.0, 0.0, 0.0);

    let max_comm = |a: &BTreeMap<usize, DMatrix<f64>>, b: &BTreeMap<usize, DMatrix<f64>>| -> f64 {
        let mut best = 0.0f64;
        for &j in a.keys() {
            let c = &a[&j] * &b[&j] - &b[&j] * &a[&j];
            best = best.max(operator_norm(&c));
        }
        best
    };

    let p2_p2 = max_comm(&p2_0, &p2_1);
    let h0_h0 = 4.0 * p2_p2;
    let h0_p0 = 2.0 * max_comm(&p2_0, &p0_1);
    let p0_p0 = max_comm(&p0_0, &p0_1);

    let f4 = FusionBasis::build(4);
    let h0 = f4.bond_op(0, 0.0, 0.0, 2.0);
    let h1 = f4.bond_op(1, 0.0, 0.0, 2.0);
    let h2 = f4.bond_op(2, 0.0, 0.0, 2.0);
    let mut dbl = 0.0f64;
    for &j in h0.keys() {
        let c1 = &h1[&j] * &h0[&j] - &h0[&j] * &h1[&j];
        let c2 = &h2[&j] * &c1 - &c1 * &h2[&j];
        dbl = dbl.max(operator_norm(&c2));
    }

    CommutatorAudit {
        p2_p2_comm_norm: p2_p2,
        p2_p2_exact_sqrt3_over_4: 3.0f64.sqrt() / 4.0,
        h0_h0_comm_norm: h0_h0,
        h0_h0_exact_sqrt3: 3.0f64.sqrt(),
        h0_p0_comm_norm: h0_p0,
        h0_p0_exact_4sqrt5_over_9: 4.0 * 5.0f64.sqrt() / 9.0,
        p0_p0_comm_norm: p0_p0,
        p0_p0_exact_2sqrt2_over_9: 2.0 * 2.0f64.sqrt() / 9.0,
        h0_double_comm_norm: dbl,
        aklt_exact_j_c: 1.0,
    }
}

/// Sharpness audit of the all-scales `SU(2)` Super-LTQO theorem on buffered intervals
/// `I` of length `k` flanked by `b` AKLT sites on each side (`L = k + 2 b`).
#[derive(Debug, Clone, Serialize)]
pub struct AllScalesSuperLtqoRow {
    pub interior_len_k: usize,
    pub buffer_b: usize,
    pub total_len_l: usize,
    pub exact_global_sup_inf_over_9_neg_b: f64,
    pub exact_global_sup_mid_over_9_neg_b: f64,
    pub exact_global_sup_inf_over_3_neg_b: f64,
    pub k_site_aklt_singlet_witness_inf_over_9_neg_b: f64,
    pub k_site_aklt_singlet_witness_mid_over_9_neg_b: f64,
    pub exact_k_choi_inf_over_9_neg_b: f64,
    pub exact_k_choi_mid_over_9_neg_b: f64,
    pub universal_choi_inf_bound_over_9_neg_b: f64,
    pub universal_choi_mid_bound_over_9_neg_b: f64,
}

fn trace_right_nm1(
    fb_n: &FusionBasis,
    fb_nm1: &FusionBasis,
    rho_n: &BTreeMap<usize, DMatrix<f64>>,
) -> BTreeMap<usize, DMatrix<f64>> {
    assert_eq!(fb_n.n_sites, fb_nm1.n_sites + 1);
    let mut out: BTreeMap<usize, DMatrix<f64>> = fb_nm1
        .paths
        .iter()
        .map(|(&jp, plist)| (jp, DMatrix::<f64>::zeros(plist.len(), plist.len())))
        .collect();
    for (&j, plist) in &fb_n.paths {
        let mat_n = &rho_n[&j];
        let mut groups: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
        for (idx, p) in plist.iter().enumerate() {
            let jp = p[fb_n.n_sites - 2];
            let sub_idx = fb_nm1.path_index[&jp][&p[..fb_n.n_sites - 1]];
            groups.entry(jp).or_default().push((idx, sub_idx));
        }
        for (jp, pairs) in groups {
            let dst = out.get_mut(&jp).unwrap();
            for &(r_full, r_sub) in &pairs {
                for &(c_full, c_sub) in &pairs {
                    dst[(r_sub, c_sub)] += mat_n[(r_full, c_full)];
                }
            }
        }
    }
    out
}

fn trace_left_nm1(
    fb_n: &FusionBasis,
    fb_nm1: &FusionBasis,
    r_n: &BTreeMap<usize, DMatrix<f64>>,
    r_nm1: &BTreeMap<usize, DMatrix<f64>>,
    rho_n: &BTreeMap<usize, DMatrix<f64>>,
) -> BTreeMap<usize, DMatrix<f64>> {
    let mut rho_rev = BTreeMap::new();
    for (&j, mat) in rho_n {
        let r = &r_n[&j];
        rho_rev.insert(j, r * mat * r.transpose());
    }
    let tmp = trace_right_nm1(fb_n, fb_nm1, &rho_rev);
    let mut out = BTreeMap::new();
    for (&jp, mat) in &tmp {
        let r = &r_nm1[&jp];
        out.insert(jp, r * mat * r.transpose());
    }
    out
}

/// Verifies the exact sharp Choi-Schur `9^{-b}` Super-LTQO bound across interior operator
/// lengths `k in {2, 3, 4}` and buffers `b`, computing the exact global trace-norm supremum
/// over ALL Hermitian `SU(2)`-invariant operators on `I` with `||O_I|| <= 1` and confirming
/// exact saturation by the centered `k`-site AKLT singlet witness `2 P^(J=0)_{k,AKLT} - I`.
pub fn verify_all_scales_su2_super_ltqo(smoke: bool) -> Vec<AllScalesSuperLtqoRow> {
    let pairs: &[(usize, usize)] = if smoke {
        &[(2, 1), (2, 2), (3, 1), (4, 1)]
    } else {
        &[(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (4, 2)]
    };

    let max_l = pairs.iter().map(|&(k, b)| k + 2 * b).max().unwrap_or(4);
    let mut fb_chain: BTreeMap<usize, FusionBasis> = BTreeMap::new();
    let mut r_chain: BTreeMap<usize, BTreeMap<usize, DMatrix<f64>>> = BTreeMap::new();
    for n in 2..=max_l {
        let fb = FusionBasis::build(n);
        let r = fb.reflection_unitary();
        fb_chain.insert(n, fb);
        r_chain.insert(n, r);
    }

    let build_aklt_h0 = |fb: &FusionBasis| -> BTreeMap<usize, DMatrix<f64>> {
        let mut h0: BTreeMap<usize, DMatrix<f64>> = fb
            .paths
            .iter()
            .map(|(&j, p)| (j, DMatrix::<f64>::zeros(p.len(), p.len())))
            .collect();
        for bond in 0..(fb.n_sites - 1) {
            let hb = fb.bond_op(bond, 0.0, 0.0, 2.0);
            for (j, mat) in &hb {
                *h0.get_mut(j).unwrap() += mat;
            }
        }
        h0
    };

    let mut out = Vec::new();
    for &(k, b) in pairs {
        let l = k + 2 * b;
        let fb_l = &fb_chain[&l];
        let h0_l = build_aklt_h0(fb_l);
        let (evs0, vecs0) = eigh_matrix(&h0_l[&0]);
        let (evs1, vecs1) = eigh_matrix(&h0_l[&1]);
        assert!(evs0[0] < 1e-10 && evs0[1] > 1e-3);
        assert!(evs1[0] < 1e-10 && evs1[1] > 1e-3);
        let g0 = vecs0.column(0).into_owned();
        let g1 = vecs1.column(0).into_owned();

        // 1. Exact global supremum over ALL Hermitian SU(2)-invariant operators O_I on I
        //    with ||O_I|| <= 1 via exact reduced density matrices rho_0, rho_1 on I.
        let mut rho0: BTreeMap<usize, DMatrix<f64>> = fb_l
            .paths
            .iter()
            .map(|(&j, p)| (j, DMatrix::<f64>::zeros(p.len(), p.len())))
            .collect();
        let mut rho1: BTreeMap<usize, DMatrix<f64>> = fb_l
            .paths
            .iter()
            .map(|(&j, p)| (j, DMatrix::<f64>::zeros(p.len(), p.len())))
            .collect();
        rho0.insert(0, &g0 * g0.transpose());
        rho1.insert(1, &g1 * g1.transpose());

        let mut cur_n = l;
        for _ in 0..b {
            rho0 = trace_right_nm1(&fb_chain[&cur_n], &fb_chain[&(cur_n - 1)], &rho0);
            rho1 = trace_right_nm1(&fb_chain[&cur_n], &fb_chain[&(cur_n - 1)], &rho1);
            cur_n -= 1;
        }
        for _ in 0..b {
            rho0 = trace_left_nm1(
                &fb_chain[&cur_n],
                &fb_chain[&(cur_n - 1)],
                &r_chain[&cur_n],
                &r_chain[&(cur_n - 1)],
                &rho0,
            );
            rho1 = trace_left_nm1(
                &fb_chain[&cur_n],
                &fb_chain[&(cur_n - 1)],
                &r_chain[&cur_n],
                &r_chain[&(cur_n - 1)],
                &rho1,
            );
            cur_n -= 1;
        }
        assert_eq!(cur_n, k);

        let mut diff_trace_norm = 0.0f64;
        for &j in fb_chain[&k].paths.keys() {
            let dmat = &rho0[&j] - &rho1[&j];
            let (evs, _) = eigh_matrix(&dmat);
            for ev in evs {
                diff_trace_norm += ev.abs();
            }
        }

        let qk = (-1.0f64 / 3.0).powi(k as i32);
        let ql = (-1.0f64 / 3.0).powi(l as i32);
        let global_sup_mid = 0.5 * diff_trace_norm;
        let global_sup_inf =
            (0.75 * (1.0 - ql)).max(0.25 * (1.0 + 3.0 * ql)) * diff_trace_norm;

        // 2. Explicit centered k-site AKLT singlet witness O_I* = 2 P^(J=0)_{k,AKLT} - I_k
        //    embedded centrally onto sites [b .. b + k) inside I_b.
        let fb_k = &fb_chain[&k];
        let h0_k = build_aklt_h0(fb_k);
        let (evk0, veck0) = eigh_matrix(&h0_k[&0]);
        assert!(evk0[0] < 1e-10 && (evk0.len() == 1 || evk0[1] > 1e-3));
        let phi0_k = veck0.column(0).into_owned();

        let mut witness_op: BTreeMap<usize, DMatrix<f64>> = fb_k
            .paths
            .iter()
            .map(|(&j, p)| (j, -DMatrix::<f64>::identity(p.len(), p.len())))
            .collect();
        let d0_k = fb_k.paths[&0].len();
        witness_op.insert(
            0,
            (&phi0_k * phi0_k.transpose()) * 2.0 - DMatrix::<f64>::identity(d0_k, d0_k),
        );

        let mut emb_n = k;
        for _ in 0..b {
            witness_op = fb_chain[&(emb_n + 1)].embed_right_nm1(
                &fb_chain[&emb_n],
                &witness_op,
                &r_chain[&(emb_n + 1)],
                &r_chain[&emb_n],
            );
            emb_n += 1;
        }
        for _ in 0..b {
            witness_op = fb_chain[&(emb_n + 1)].embed_left_nm1(&fb_chain[&emb_n], &witness_op);
            emb_n += 1;
        }
        assert_eq!(emb_n, l);

        let mut wit_norm = 0.0f64;
        for mat in witness_op.values() {
            wit_norm = wit_norm.max(operator_norm(mat));
        }
        assert!((wit_norm - 1.0).abs() < 1e-11);
        let e0_w = g0.dot(&(&witness_op[&0] * &g0));
        let e1_w = g1.dot(&(&witness_op[&1] * &g1));
        let w_inf_w = ((1.0 + 3.0 * ql) * e0_w + 3.0 * (1.0 - ql) * e1_w) / 4.0;
        let wit_inf = (e0_w - w_inf_w).abs().max((e1_w - w_inf_w).abs());
        let wit_mid = 0.5 * (e0_w - e1_w).abs();

        // Exact k-dependent Choi saturation formulas (Theorem 1 Part 2) and universal bounds (Part 3):
        let c_k = 0.5 * (1.0 - qk) * (1.0 + 3.0 * qk);
        let exact_k_inf = (3.0 * c_k) / (1.0 + 3.0 * ql);
        let exact_k_mid = (2.0 * c_k) / ((1.0 + 3.0 * ql) * (1.0 - ql));
        let one_minus_3 = 1.0 - 3.0f64.powi(1 - (l as i32));
        let one_plus_3 = 1.0 + 3.0f64.powi(-(l as i32));
        let univ_inf = 16.0 / (9.0 * one_minus_3);
        let univ_mid = 32.0 / (27.0 * one_minus_3 * one_plus_3);

        let pow9 = 9.0f64.powi(b as i32);
        let pow3 = 3.0f64.powi(b as i32);
        assert!(
            (global_sup_inf * pow9 - exact_k_inf).abs() < 1e-10,
            "Global SU(2) inf supremum mismatch at k={k}, b={b}: got {} vs exact {}",
            global_sup_inf * pow9,
            exact_k_inf
        );
        assert!(
            (wit_inf * pow9 - exact_k_inf).abs() < 1e-10,
            "k-site AKLT singlet witness inf mismatch at k={k}, b={b}"
        );
        assert!(
            (global_sup_mid * pow9 - exact_k_mid).abs() < 1e-10,
            "Global SU(2) mid supremum mismatch at k={k}, b={b}"
        );
        assert!(
            (wit_mid * pow9 - exact_k_mid).abs() < 1e-10,
            "k-site AKLT singlet witness mid mismatch at k={k}, b={b}"
        );
        assert!(
            global_sup_inf * pow9 <= univ_inf + 1e-11,
            "Super-LTQO universal Choi inf bound violated at k={k}, b={b}"
        );
        assert!(
            global_sup_mid * pow9 <= univ_mid + 1e-11,
            "Super-LTQO universal Choi mid bound violated at k={k}, b={b}"
        );

        out.push(AllScalesSuperLtqoRow {
            interior_len_k: k,
            buffer_b: b,
            total_len_l: l,
            exact_global_sup_inf_over_9_neg_b: global_sup_inf * pow9,
            exact_global_sup_mid_over_9_neg_b: global_sup_mid * pow9,
            exact_global_sup_inf_over_3_neg_b: global_sup_inf * pow3,
            k_site_aklt_singlet_witness_inf_over_9_neg_b: wit_inf * pow9,
            k_site_aklt_singlet_witness_mid_over_9_neg_b: wit_mid * pow9,
            exact_k_choi_inf_over_9_neg_b: exact_k_inf,
            exact_k_choi_mid_over_9_neg_b: exact_k_mid,
            universal_choi_inf_bound_over_9_neg_b: univ_inf,
            universal_choi_mid_bound_over_9_neg_b: univ_mid,
        });
    }
    out
}
