#![forbid(unsafe_code)]
#![deny(warnings)]

//! Telescoped center-grouped three-layer unitary preconditioning `U_2 U_{1b} U_{1a}`,
//! exact nested AKLT bond commutators, first-principles SDP + eigenvalue-verified
//! relative-form bounds for `d_{0a}` (`L = 8`) and `b_R^{QQ}` (`L = 9`), Schur
//! partial-trace single-site traceless edge bounds, and Rank-2/Rank-8 sparse-CG
//! verification on `L = 15`.

use std::collections::BTreeMap;

use nalgebra::{Cholesky, DMatrix, DVector};
use serde::Serialize;

use crate::fusion::{
    aklt_h0_dense, boundary_traceless_norm, cg_projected_sparse, dot, eigh_matrix, embed_dense_at,
    ground_state_verified, kernel_projectors, low_rank_op_norm, map_comm, map_op_norm,
    operator_norm, pack_fusion_path, FusionBasis, SparseFusion, SparseSectorOp,
};

#[derive(Debug, Clone, Serialize)]
pub struct NestedCommutatorAudit {
    pub comm_h0_h1: f64,
    pub exact_sqrt3: f64,
    pub comm_h0_h1_err: f64,
    pub comm_h0_h1_h2: f64,
    pub comm_h0_h1_h2_h3: f64,
    pub max_su2_general_comm_norm: f64,
    pub naive_general_ub: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct RelativeFormSdpAudit {
    pub d0a_l8_sdp_weights_sym: Vec<f64>,
    pub d0a_l8_sdp_weight_sum: f64,
    pub d0a_l8_verified_min_eig: f64,
    pub d0a_l8_crude_bound: f64,
    pub br_qq_l9_crude_bound: f64,
    pub alpha_1a_combined_certified: f64,
    pub alpha_1a_rational_ub: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SingleSiteSchurAudit {
    pub s1a_edge_right: f64,
    pub s1a_edge_left: f64,
    pub s1a_edge_sym_diff: f64,
    pub d0_edge_right: f64,
    pub d0_edge_left: f64,
    pub br_edge_left: f64,
    pub br_edge_right: f64,
    pub max_partial_trace_idempotence_err: f64,
    pub w2a_unsolved_naive: f64,
    pub w2a_unsolved_sharp: f64,
    pub sharpening_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TelescopedStep2Cert {
    pub name: String,
    pub l1a: usize,
    pub s1a_norm: f64,
    pub d0a_comm_w: f64,
    pub d0a_full_norm: f64,
    pub b1a_qq_2: f64,
    pub b1a_full_2: f64,
    pub r1a_del_norm: f64,
    pub r1a_br_off_2: f64,
    pub alpha_1a_sdp: f64,
    pub l1b: usize,
    pub s1b_sum: f64,
    pub d1b_q_sum: f64,
    pub d1b_bqq_sum: f64,
    pub d1b_bfull_sum: f64,
    pub r1b_lin_del: f64,
    pub r1b_lin_bnd: f64,
    pub l2: usize,
    pub w2a_in_sum: f64,
    pub r_w2a: usize,
    pub s2_sum: f64,
    pub d2_q_sum: f64,
    pub d2_bqq_sum: f64,
    pub d2_bfull_sum: f64,
    pub r2_lin_del: f64,
    pub r2_lin_bnd: f64,
    pub w2a_unsolved_sum: f64,
    pub r_w2a_unsolved: usize,
    pub w2v_exact_ub: f64,
    pub w2_d0_delta0: f64,
    pub w2_d0_delta1: f64,
    pub w2_d0_delta7: f64,
    pub dense_vs_sparse_subinterval_max_err: f64,
    pub max_cg_residual: f64,
    pub schur_edge_audit: SingleSiteSchurAudit,
    pub relative_form_sdp: RelativeFormSdpAudit,
}

#[derive(Debug, Clone)]
struct LsCert {
    s_op_norm: f64,
    c_shift: f64,
    delta_ltqo: f64,
    leak_l: f64,
    leak_r: f64,
    comm_l_full: f64,
    comm_r_full: f64,
    comm_l_qq: f64,
    comm_r_qq: f64,
    max_cg_res: f64,
}

struct ClusterCache {
    l_k: usize,
    sf_k: SparseFusion,
    sf_kp: SparseFusion,
    h0_k: BTreeMap<usize, SparseSectorOp>,
    psi_k: BTreeMap<usize, Vec<f64>>,
    swaps_k: BTreeMap<usize, Vec<SparseSectorOp>>,
    psi_kp: BTreeMap<usize, Vec<f64>>,
    h_right_kp: BTreeMap<usize, SparseSectorOp>,
    h_left_kp: BTreeMap<usize, SparseSectorOp>,
    swap_shift_kp: BTreeMap<usize, Vec<SparseSectorOp>>,
}

type SubintervalGroupMap<'a> = BTreeMap<(usize, &'a [usize]), Vec<(usize, usize)>>;

struct SubintervalPlan {
    k: usize,
    /// Flat list of `(j_pref, pairs)` where `pairs` are `(full_idx, sub_idx)` entries.
    groups: Vec<(usize, Vec<(usize, usize)>)>,
}

impl SubintervalPlan {
    fn build(sf: &SparseFusion, j: usize, sub: &FusionBasis) -> Self {
        let k = sub.n_sites;
        let plist = &sf.paths[&j];
        let mut map: SubintervalGroupMap<'_> = BTreeMap::new();
        for (idx, p) in plist.iter().enumerate() {
            let j_pref = p[k - 1];
            let sub_idx = sub.path_index[&j_pref][&p[..k]];
            map.entry((j_pref, &p[k..]))
                .or_default()
                .push((idx, sub_idx));
        }
        let groups = map.into_iter().map(|((j_pref, _), v)| (j_pref, v)).collect();
        Self { k, groups }
    }
}

fn apply_subinterval_op_with_plan(
    sf: &SparseFusion,
    swaps: &[SparseSectorOp],
    plan: &SubintervalPlan,
    op_sub: &BTreeMap<usize, DMatrix<f64>>,
    offset: usize,
    vec: &[f64],
) -> Vec<f64> {
    let k = plan.k;
    assert!(offset + k <= sf.n_sites);
    let mut swap_seq = Vec::with_capacity(k * offset);
    for i in 0..k {
        for b in (i..(offset + i)).rev() {
            swap_seq.push(b);
        }
    }
    let mut cur = vec.to_vec();
    for &b in &swap_seq {
        cur = swaps[b].matvec(&cur);
    }
    let mut out = vec![0.0f64; cur.len()];
    for (j_pref, pairs) in &plan.groups {
        let blk = &op_sub[j_pref];
        for &(r_full, r_sub) in pairs {
            let mut acc = 0.0f64;
            for &(c_full, c_sub) in pairs {
                let m = blk[(r_sub, c_sub)];
                if m != 0.0 {
                    acc += m * cur[c_full];
                }
            }
            out[r_full] = acc;
        }
    }
    for &b in swap_seq.iter().rev() {
        out = swaps[b].matvec(&out);
    }
    out
}

fn apply_subinterval_op_sparse(
    sf: &SparseFusion,
    j: usize,
    swaps: &[SparseSectorOp],
    sub: &FusionBasis,
    op_sub: &BTreeMap<usize, DMatrix<f64>>,
    offset: usize,
    vec: &[f64],
) -> Vec<f64> {
    let plan = SubintervalPlan::build(sf, j, sub);
    apply_subinterval_op_with_plan(sf, swaps, &plan, op_sub, offset, vec)
}

impl ClusterCache {
    fn build(l_k: usize) -> Self {
        let l_kp = l_k + 1;
        let max_spin = (l_kp / 2 + 3).min(l_kp);
        let cache_h0 = SparseFusion::build_cache(max_spin + 2, 0.0, 0.0, 2.0);
        let cache_sw = SparseFusion::build_cache(max_spin + 2, 1.0, -1.0, 1.0);
        let sf_k = SparseFusion::build_pruned(l_k, 1);
        let sf_kp = SparseFusion::build_pruned(l_kp, 2);

        let mut h0_k = BTreeMap::new();
        let mut psi_k = BTreeMap::new();
        let mut swaps_k = BTreeMap::new();
        for &j in &[0usize, 1] {
            let h0 = sf_k.aklt_h0_sparse(j, &cache_h0);
            let psi = ground_state_verified(&h0);
            let mut sws = Vec::with_capacity(l_k - 1);
            for b in 0..(l_k - 1) {
                sws.push(sf_k.bond_op_sparse(j, b, 1.0, -1.0, 1.0, &cache_sw));
            }
            h0_k.insert(j, h0);
            psi_k.insert(j, psi);
            swaps_k.insert(j, sws);
        }
        let mut psi_kp = BTreeMap::new();
        let mut h_right_kp = BTreeMap::new();
        let mut h_left_kp = BTreeMap::new();
        let mut swap_shift_kp = BTreeMap::new();
        for &jp in &[0usize, 1, 2] {
            if jp <= 1 {
                let h0 = sf_kp.aklt_h0_sparse(jp, &cache_h0);
                psi_kp.insert(jp, ground_state_verified(&h0));
            }
            h_right_kp.insert(
                jp,
                sf_kp.bond_op_sparse(jp, l_kp - 2, 0.0, 0.0, 2.0, &cache_h0),
            );
            h_left_kp.insert(jp, sf_kp.bond_op_sparse(jp, 0, 0.0, 0.0, 2.0, &cache_h0));
            let mut sws = Vec::with_capacity(l_kp - 1);
            for b in 0..(l_kp - 1) {
                sws.push(sf_kp.bond_op_sparse(jp, b, 1.0, -1.0, 1.0, &cache_sw));
            }
            swap_shift_kp.insert(jp, sws);
        }
        Self {
            l_k,
            sf_k,
            sf_kp,
            h0_k,
            psi_k,
            swaps_k,
            psi_kp,
            h_right_kp,
            h_left_kp,
            swap_shift_kp,
        }
    }

    fn certify_action(&self, vp_by_j: &BTreeMap<usize, Vec<f64>>, is_sym: bool) -> LsCert {
        let mut chi_k: BTreeMap<usize, Vec<f64>> = BTreeMap::new();
        let mut p_eigs = Vec::new();
        let mut s_norm = 0.0f64;
        let mut max_cg_res = 0.0f64;

        for &j in &[0usize, 1] {
            let psi = &self.psi_k[&j];
            let vp = &vp_by_j[&j];
            let ev_p = dot(psi, vp);
            p_eigs.push(ev_p);
            let rhs: Vec<f64> = (0..psi.len()).map(|i| vp[i] - ev_p * psi[i]).collect();
            let rhs_n = dot(&rhs, &rhs).sqrt();
            let chi = if rhs_n < 1e-14 {
                vec![0.0; psi.len()]
            } else {
                cg_projected_sparse(&self.h0_k[&j], &rhs, psi, 1e-13, 450)
            };
            let hchi = self.h0_k[&j].matvec(&chi);
            let res = (0..psi.len())
                .map(|i| (hchi[i] - rhs[i]).powi(2))
                .sum::<f64>()
                .sqrt();
            assert!(res < 1e-9, "CG residual {res:.3e}");
            max_cg_res = max_cg_res.max(res);
            s_norm = s_norm.max(dot(&chi, &chi).sqrt());
            chi_k.insert(j, chi);
        }
        let delta_ltqo = 0.5 * (p_eigs[0] - p_eigs[1]).abs();
        let c_shift = 0.5 * (p_eigs[0] + p_eigs[1]).abs();

        let embed_left = |j_par: usize, j_plus: usize, v_sub: &[f64]| -> Vec<f64> {
            let plist = &self.sf_kp.paths[&j_plus];
            let mut out = vec![0.0f64; plist.len()];
            let sub_map = &self.sf_k.path_index[&j_par];
            for (idx, p) in plist.iter().enumerate() {
                if p[self.l_k - 1] == j_par {
                    out[idx] = v_sub[sub_map[&pack_fusion_path(&p[..self.l_k])]];
                }
            }
            out
        };
        let shift_last_to_first = |jp: usize, v: &[f64]| -> Vec<f64> {
            let mut cur = v.to_vec();
            let sws = &self.swap_shift_kp[&jp];
            for b in (0..self.l_k).rev() {
                cur = sws[b].matvec(&cur);
            }
            cur
        };

        let eval_bnd = |is_left: bool| -> (f64, f64, f64) {
            let mut leak_off = 0.0f64;
            let mut full_nrm = 0.0f64;
            let mut qq_nrm = 0.0f64;
            for &jp in &[0usize, 1, 2] {
                let parents: Vec<usize> = [0usize, 1]
                    .into_iter()
                    .filter(|&j_par| {
                        let diff = (jp as i32 - j_par as i32).abs();
                        diff <= 1 && !(j_par == 0 && jp == 0)
                    })
                    .collect();
                let mut s_us = Vec::new();
                let mut s_vs = Vec::new();
                for &j_par in &parents {
                    let mut pe = embed_left(j_par, jp, &self.psi_k[&j_par]);
                    let mut ce = embed_left(j_par, jp, &chi_k[&j_par]);
                    if is_left {
                        pe = shift_last_to_first(jp, &pe);
                        ce = shift_last_to_first(jp, &ce);
                    }
                    s_us.push(ce.clone());
                    s_vs.push(pe.clone());
                    s_us.push(pe.iter().map(|x| -x).collect());
                    s_vs.push(ce);
                }
                let h_bnd = if is_left {
                    &self.h_left_kp[&jp]
                } else {
                    &self.h_right_kp[&jp]
                };
                let mut cu = Vec::new();
                let mut cv = Vec::new();
                for a in 0..s_us.len() {
                    let hv = h_bnd.matvec(&s_vs[a]);
                    let hu = h_bnd.matvec(&s_us[a]);
                    cu.push(s_us[a].clone());
                    cv.push(hv);
                    cu.push(hu.iter().map(|x| -x).collect());
                    cv.push(s_vs[a].clone());
                }
                full_nrm = full_nrm.max(low_rank_op_norm(&cu, &cv));
                if jp <= 1 {
                    let psi_ip = &self.psi_kp[&jp];
                    let mut lv = vec![0.0f64; psi_ip.len()];
                    for a in 0..cu.len() {
                        let c = dot(&cv[a], psi_ip);
                        for i in 0..psi_ip.len() {
                            lv[i] += c * cu[a][i];
                        }
                    }
                    leak_off = leak_off.max(dot(&lv, &lv).sqrt());
                    let mut qu = cu.clone();
                    let mut qv = cv.clone();
                    for a in 0..qu.len() {
                        let du = dot(&qu[a], psi_ip);
                        let dv = dot(&qv[a], psi_ip);
                        for i in 0..psi_ip.len() {
                            qu[a][i] -= du * psi_ip[i];
                            qv[a][i] -= dv * psi_ip[i];
                        }
                    }
                    qq_nrm = qq_nrm.max(low_rank_op_norm(&qu, &qv));
                } else {
                    qq_nrm = qq_nrm.max(low_rank_op_norm(&cu, &cv));
                }
            }
            (leak_off, full_nrm, qq_nrm)
        };

        let (leak_r, full_r, qq_r) = eval_bnd(false);
        let (leak_l, full_l, qq_l) = if is_sym {
            (leak_r, full_r, qq_r)
        } else {
            eval_bnd(true)
        };
        LsCert {
            s_op_norm: s_norm,
            c_shift,
            delta_ltqo,
            leak_l,
            leak_r,
            comm_l_full: full_l,
            comm_r_full: full_r,
            comm_l_qq: qq_l,
            comm_r_qq: qq_r,
            max_cg_res,
        }
    }

    fn certify_op(
        &self,
        sub: &FusionBasis,
        op_sub: &BTreeMap<usize, DMatrix<f64>>,
        offset: usize,
        is_sym: bool,
    ) -> LsCert {
        let mut vp_by_j = BTreeMap::new();
        for &j in &[0usize, 1] {
            vp_by_j.insert(
                j,
                apply_subinterval_op_sparse(
                    &self.sf_k,
                    j,
                    &self.swaps_k[&j],
                    sub,
                    op_sub,
                    offset,
                    &self.psi_k[&j],
                ),
            );
        }
        self.certify_action(&vp_by_j, is_sym && 2 * offset + sub.n_sites == self.l_k)
    }
}

/// Audits exact nested AKLT bond commutators and the general `SU(2)` sharpness check.
pub fn audit_nested_aklt_commutators() -> NestedCommutatorAudit {
    let fb3 = FusionBasis::build(3);
    let h0 = fb3.bond_op(0, 0.0, 0.0, 2.0);
    let h1 = fb3.bond_op(1, 0.0, 0.0, 2.0);
    let comm_h0_h1 = map_op_norm(&map_comm(&h0, &h1));
    let exact_sqrt3 = 3.0f64.sqrt();
    let comm_h0_h1_err = (comm_h0_h1 - exact_sqrt3).abs();
    assert!(comm_h0_h1_err < 1e-13);

    let fb4 = FusionBasis::build(4);
    let h0_4 = fb4.bond_op(0, 0.0, 0.0, 2.0);
    let h1_4 = fb4.bond_op(1, 0.0, 0.0, 2.0);
    let h2_4 = fb4.bond_op(2, 0.0, 0.0, 2.0);
    let comm_h0_h1_h2 = map_op_norm(&map_comm(&h0_4, &map_comm(&h1_4, &h2_4)));

    let fb5 = FusionBasis::build(5);
    let h0_5 = fb5.bond_op(0, 0.0, 0.0, 2.0);
    let h1_5 = fb5.bond_op(1, 0.0, 0.0, 2.0);
    let h2_5 = fb5.bond_op(2, 0.0, 0.0, 2.0);
    let h3_5 = fb5.bond_op(3, 0.0, 0.0, 2.0);
    let comm_h0_h1_h2_h3 = map_op_norm(&map_comm(
        &h0_5,
        &map_comm(&h1_5, &map_comm(&h2_5, &h3_5)),
    ));

    // Deterministic sharpness audit for general SU(2)-invariant operators on [1..3]
    let fb_r = FusionBasis::build(3);
    let mut max_su2_general_comm_norm = 0.0f64;
    for trial in 0..40 {
        let mut x_sub = BTreeMap::new();
        for (&j, plist) in &fb_r.paths {
            let d = plist.len();
            let mut m = DMatrix::<f64>::zeros(d, d);
            for r in 0..d {
                for c in r..d {
                    let v = (((trial * 37 + j * 13 + r * 7 + c * 11 + 1) as f64) * 1.2345).sin();
                    m[(r, c)] = v;
                    m[(c, r)] = v;
                }
            }
            let nrm = operator_norm(&m).max(1e-12);
            x_sub.insert(j, m / nrm);
        }
        let x_big = embed_dense_at(&fb4, &fb_r, &x_sub, 1);
        let cm = map_comm(&h0_4, &x_big);
        max_su2_general_comm_norm = max_su2_general_comm_norm.max(map_op_norm(&cm));
    }

    NestedCommutatorAudit {
        comm_h0_h1,
        exact_sqrt3,
        comm_h0_h1_err,
        comm_h0_h1_h2,
        comm_h0_h1_h2_h3,
        max_su2_general_comm_norm,
        naive_general_ub: 2.0,
    }
}

/// Solves and verifies the exact SDP relative-form bound `sum w_b (Q_I h_b Q_I) +/- d_{0a,I} >= 0`
/// across ALL `SU(2)` sectors on `L = 8` (`b1a = 3`), returning the certified sum of weights.
fn certify_d0a_relative_form_sdp_l8(
    fb_a: &FusionBasis,
    h0_a: &BTreeMap<usize, DMatrix<f64>>,
    v_a: &BTreeMap<usize, DMatrix<f64>>,
    c1a: f64,
    br_qq_2: f64,
    gamma_open_lean: f64,
) -> RelativeFormSdpAudit {
    let nb = fb_a.n_sites - 1; // 7 bonds
    let n_sym = nb.div_ceil(2); // 4 symmetric weights (w0, w1, w2, w3)
    let mut h_bonds = Vec::with_capacity(nb);
    for b in 0..nb {
        h_bonds.push(fb_a.bond_op(b, 0.0, 0.0, 2.0));
    }

    let mut f0_list: Vec<DMatrix<f64>> = Vec::new();
    let mut f_mats: Vec<Vec<DMatrix<f64>>> = Vec::new();
    for (&j, hj) in h0_a {
        let d = hj.nrows();
        let (evs, vecs) = eigh_matrix(hj);
        let q_cols: Vec<usize> = (0..d).filter(|&i| evs[i] > 1e-10).collect();
        let dq = q_cols.len();
        if dq == 0 {
            continue;
        }
        let mut q_basis = DMatrix::<f64>::zeros(d, dq);
        for (oc, &ic) in q_cols.iter().enumerate() {
            q_basis.set_column(oc, &vecs.column(ic));
        }
        let eye_d = DMatrix::<f64>::identity(d, d);
        let d0_j = q_basis.transpose() * (&v_a[&j] + &eye_d * c1a) * &q_basis;
        let d0_sym = (&d0_j + d0_j.transpose()) * 0.5;
        let mut hb_sym = Vec::with_capacity(n_sym);
        for k in 0..n_sym {
            let mut m = q_basis.transpose() * &h_bonds[k][&j] * &q_basis;
            let mirror = nb - 1 - k;
            if mirror != k {
                m += q_basis.transpose() * &h_bonds[mirror][&j] * &q_basis;
            }
            hb_sym.push((&m + m.transpose()) * 0.5);
        }
        f0_list.push(-&d0_sym);
        f_mats.push(hb_sym.clone());
        f0_list.push(d0_sym);
        f_mats.push(hb_sym);
    }
    let mut c_obj = vec![0.0f64; n_sym];
    for (k, slot) in c_obj.iter_mut().enumerate().take(n_sym) {
        let mirror = nb - 1 - k;
        *slot = if mirror == k { 1.0 } else { 2.0 };
    }

    let is_feasible = |w: &[f64]| -> bool {
        if w.iter().any(|&x| x < 0.0) {
            return false;
        }
        for b in 0..f0_list.len() {
            let mut mat = f0_list[b].clone();
            for (k, &wk) in w.iter().enumerate() {
                if wk != 0.0 {
                    mat += &f_mats[b][k] * wk;
                }
            }
            if Cholesky::new(mat).is_none() {
                return false;
            }
        }
        true
    };

    // Fast deterministic Cholesky-oracle coordinate + pairwise descent on the 4 symmetric weights
    let mut w_cur = vec![0.05f64, 0.15, 0.55, 0.90];
    while !is_feasible(&w_cur) {
        for x in &mut w_cur {
            *x *= 1.5;
        }
    }
    for &step in &[0.16f64, 0.08, 0.04, 0.02, 0.01, 0.005, 0.002, 0.001, 0.0005] {
        let mut improved = true;
        while improved {
            improved = false;
            for k in 0..n_sym {
                if w_cur[k] >= step {
                    let mut cand = w_cur.clone();
                    cand[k] -= step;
                    if is_feasible(&cand) {
                        w_cur = cand;
                        improved = true;
                    }
                }
            }
            // Also try general pairwise trades decreasing objective
            for k1 in 0..n_sym {
                if w_cur[k1] < step {
                    continue;
                }
                for k2 in 0..n_sym {
                    if k1 == k2 {
                        continue;
                    }
                    let ratio = 0.75 * c_obj[k1] / c_obj[k2];
                    let mut cand = w_cur.clone();
                    cand[k1] -= step;
                    cand[k2] += ratio * step;
                    if is_feasible(&cand) {
                        w_cur = cand;
                        improved = true;
                        break;
                    }
                }
            }
        }
    }

    // Outward-safe padding and independent full-sector eigendecomposition + Cholesky verification
    let w_cert: Vec<f64> = w_cur.iter().map(|&w| (w + 1e-4).max(0.0)).collect();
    let mut min_eig = f64::INFINITY;
    for b in 0..f0_list.len() {
        let mut mat = f0_list[b].clone();
        for (k, &wk) in w_cert.iter().enumerate() {
            mat += &f_mats[b][k] * wk;
        }
        assert!(Cholesky::new(mat.clone()).is_some());
        let (evs, _) = eigh_matrix(&mat);
        if let Some(&first) = evs.first() {
            min_eig = min_eig.min(first);
        }
    }
    assert!(
        min_eig > 0.0,
        "L=8 d0a SDP relative-form certificate failed PSD check: min_eig={min_eig:.3e}"
    );
    let d0a_weight_sum: f64 = c_obj.iter().zip(w_cert.iter()).map(|(c, w)| c * w).sum();
    let d0a_crude = (nb as f64) * (2.0 / 3.0 + c1a.abs()) / gamma_open_lean;
    let br_qq_crude = (fb_a.n_sites as f64) * br_qq_2 / gamma_open_lean;
    let alpha_1a_combined = d0a_weight_sum + br_qq_crude;
    let alpha_1a_rational_ub = ((alpha_1a_combined * 100.0).ceil()) / 100.0;

    RelativeFormSdpAudit {
        d0a_l8_sdp_weights_sym: w_cert,
        d0a_l8_sdp_weight_sum: d0a_weight_sum,
        d0a_l8_verified_min_eig: min_eig,
        d0a_l8_crude_bound: d0a_crude,
        br_qq_l9_crude_bound: br_qq_crude,
        alpha_1a_combined_certified: alpha_1a_combined,
        alpha_1a_rational_ub,
    }
}

/// Builds and certifies the exact center-grouped `U_2 U_{1b} U_{1a}` preconditioner
/// (`b_{1a} = 3`, `L_{1a} = 8`, `L_{1b} = 15`, `L_2 = 15`).
pub fn certify_telescoped_center_grouped_b1a3(gamma_open_lean: f64) -> TelescopedStep2Cert {
    // Self-test: dense vs sparse subinterval operator action at L = 8 to < 1e-12
    let dense_vs_sparse_subinterval_max_err = {
        let fb8 = FusionBasis::build(8);
        let fb4 = FusionBasis::build(4);
        let v_sub = fb4.bond_op(1, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);
        let v_dense = embed_dense_at(&fb8, &fb4, &v_sub, 2);
        let cc8 = ClusterCache::build(8);
        let mut max_err = 0.0f64;
        for &j in &[0usize, 1] {
            let psi = &cc8.psi_k[&j];
            let v_sp =
                apply_subinterval_op_sparse(&cc8.sf_k, j, &cc8.swaps_k[&j], &fb4, &v_sub, 2, psi);
            let psi_dv = DVector::from_column_slice(psi);
            let v_dn = &v_dense[&j] * psi_dv;
            let err = (0..psi.len())
                .map(|i| (v_sp[i] - v_dn[i]).powi(2))
                .sum::<f64>()
                .sqrt();
            max_err = max_err.max(err);
        }
        assert!(
            max_err < 1e-12,
            "Sparse subinterval action mismatch vs dense: {max_err:.3e}"
        );
        max_err
    };

    let cc15 = ClusterCache::build(15);
    let b1a = 3usize;
    let l1a = 8usize;
    let fb_7 = FusionBasis::build(7);
    let fb_a = FusionBasis::build(l1a);
    let h0_a = aklt_h0_dense(&fb_a);
    let (p_a, q_a, hi_a) = kernel_projectors(&h0_a);
    let v_a = fb_a.bond_op(b1a, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);

    let mut p_eigs = Vec::new();
    for &j in &[0usize, 1] {
        let (evs, vecs) = eigh_matrix(&p_a[&j]);
        for (k, &ev) in evs.iter().enumerate() {
            if ev > 0.5 {
                let v = vecs.column(k);
                p_eigs.push((v.transpose() * &v_a[&j] * v)[(0, 0)]);
            }
        }
    }
    let c1a = -0.5 * (p_eigs[0] + p_eigs[1]);

    let mut s1a = BTreeMap::new();
    let mut delta_a = BTreeMap::new();
    let mut d0_full = BTreeMap::new();
    for &j in h0_a.keys() {
        let x = &hi_a[&j] * &v_a[&j] * &p_a[&j];
        s1a.insert(j, &x - x.transpose());
        let d = h0_a[&j].nrows();
        let eye = DMatrix::<f64>::identity(d, d);
        let vs = &v_a[&j] + &eye * c1a;
        let dq = &q_a[&j] * &vs * &q_a[&j];
        let dp = &p_a[&j] * &vs * &p_a[&j];
        d0_full.insert(j, &dq + &dp);
        delta_a.insert(j, dp);
    }

    let fb_ap = FusionBasis::build(l1a + 1);
    let h0_ap = aklt_h0_dense(&fb_ap);
    let (p_ap, q_ap, _) = kernel_projectors(&h0_ap);
    let s1a_ap = fb_ap.embed_left_nm1(&fb_a, &s1a);
    let hr_ap = fb_ap.bond_op(l1a - 1, 0.0, 0.0, 2.0);
    let comm_r = map_comm(&s1a_ap, &hr_ap);
    let r_ap = fb_ap.reflection_unitary();
    let mut comm_l = BTreeMap::new();
    let mut br_off = BTreeMap::new();
    let mut br_qq = BTreeMap::new();
    for (&j, m) in &comm_r {
        let p = &p_ap[&j];
        let q = &q_ap[&j];
        br_off.insert(j, q * m * p + p * m * q);
        br_qq.insert(j, q * m * q);
        let r = &r_ap[&j];
        comm_l.insert(j, r.transpose() * m * r);
    }

    // 1. Exact Schur partial-trace single-site traceless edge norms
    let (s1a_edge_r, err1) = boundary_traceless_norm(&fb_a, &fb_7, &s1a, true);
    let (s1a_edge_l, err2) = boundary_traceless_norm(&fb_a, &fb_7, &s1a, false);
    assert!((s1a_edge_r - s1a_edge_l).abs() < 1e-11);
    let (d0_edge_r, err3) = boundary_traceless_norm(&fb_a, &fb_7, &d0_full, true);
    let (d0_edge_l, err4) = boundary_traceless_norm(&fb_a, &fb_7, &d0_full, false);
    assert!((d0_edge_r - d0_edge_l).abs() < 1e-11);
    let (br_edge_l, err5) = boundary_traceless_norm(&fb_ap, &fb_a, &comm_r, false);
    let (br_edge_r, err6) = boundary_traceless_norm(&fb_ap, &fb_a, &comm_r, true);
    let max_pt_err = err1.max(err2).max(err3).max(err4).max(err5).max(err6);

    let s1a_nrm = map_op_norm(&s1a);
    let d0_full_nrm = map_op_norm(&d0_full);
    let comm_r_nrm = map_op_norm(&comm_r);
    let w2a_unsolved_naive = 4.0 * s1a_nrm * comm_r_nrm;
    let w2a_unsolved_sharp = 2.0 * (s1a_edge_r * br_edge_l + s1a_edge_r * br_edge_r);

    let schur_edge_audit = SingleSiteSchurAudit {
        s1a_edge_right: s1a_edge_r,
        s1a_edge_left: s1a_edge_l,
        s1a_edge_sym_diff: (s1a_edge_r - s1a_edge_l).abs(),
        d0_edge_right: d0_edge_r,
        d0_edge_left: d0_edge_l,
        br_edge_left: br_edge_l,
        br_edge_right: br_edge_r,
        max_partial_trace_idempotence_err: max_pt_err,
        w2a_unsolved_naive,
        w2a_unsolved_sharp,
        sharpening_ratio: w2a_unsolved_naive / w2a_unsolved_sharp,
    };

    // 2. Exact W2_V norm on L = 8 interior + 2 edge bonds on L = 9
    let mut w2v_int: BTreeMap<usize, DMatrix<f64>> = fb_a
        .paths
        .iter()
        .map(|(&j, p)| (j, DMatrix::<f64>::zeros(p.len(), p.len())))
        .collect();
    for b in 0..(l1a - 1) {
        let vb = fb_a.bond_op(b, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);
        let c = map_comm(&s1a, &vb);
        for (&j, m) in &c {
            *w2v_int.get_mut(&j).unwrap() += m * 0.5;
        }
    }
    let vr_ap = fb_ap.bond_op(l1a - 1, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);
    let w2v_edge = 0.5 * map_op_norm(&map_comm(&s1a_ap, &vr_ap));
    let w2v_exact_ub = map_op_norm(&w2v_int) + 2.0 * w2v_edge;

    // 3. Exact W2_D0 pair norms for delta = 0, 1 and single-site traceless delta = 7
    let w2_d0_delta0 = 0.5 * map_op_norm(&map_comm(&s1a, &d0_full));
    let d0_ap_right = {
        let d0_l = fb_ap.embed_left_nm1(&fb_a, &d0_full);
        let mut out = BTreeMap::new();
        for (&j, m) in &d0_l {
            let r = &r_ap[&j];
            out.insert(j, r.transpose() * m * r);
        }
        out
    };
    let w2_d0_delta1 = 0.5 * map_op_norm(&map_comm(&s1a_ap, &d0_ap_right));
    let w2_d0_delta7 = s1a_edge_r * d0_edge_r;

    // 4. First-principles SDP + full-sector eigendecomposition relative-form bound for d_{0a}
    let br_qq_2 = 2.0 * map_op_norm(&br_qq);
    let relative_form_sdp =
        certify_d0a_relative_form_sdp_l8(&fb_a, &h0_a, &v_a, c1a, br_qq_2, gamma_open_lean);

    // 5. Layer 1B (U_{1b}) and Center-Grouped Layer 2 (U_2) via Rank-2/Rank-8 Sparse-CG on L = 15
    let fb2 = FusionBasis::build(2);
    let v2_op = fb2.bond_op(0, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);
    let mut plan2 = BTreeMap::new();
    let mut plana = BTreeMap::new();
    let mut planap = BTreeMap::new();
    for &j in &[0usize, 1] {
        plan2.insert(j, SubintervalPlan::build(&cc15.sf_k, j, &fb2));
        plana.insert(j, SubintervalPlan::build(&cc15.sf_k, j, &fb_a));
        planap.insert(j, SubintervalPlan::build(&cc15.sf_k, j, &fb_ap));
    }

    let cert_del15 = cc15.certify_op(&fb_a, &delta_a, 3, false);
    let cert_br15 = cc15.certify_op(&fb_ap, &br_off, 3, false);
    let mut max_cg_residual = cert_del15.max_cg_res.max(cert_br15.max_cg_res);

    let mut vp_center = BTreeMap::new();
    for &j in &[0usize, 1] {
        let psi = &cc15.psi_k[&j];
        let sws = &cc15.swaps_k[&j];
        let p2 = &plan2[&j];
        let pa = &plana[&j];
        let pap = &planap[&j];
        let u_s = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pa, &s1a, 3, psi);
        let mut sum_o_psi = vec![0.0f64; psi.len()];
        let mut sum_o_us = vec![0.0f64; psi.len()];
        for b in 2..=10 {
            let u_o = apply_subinterval_op_with_plan(&cc15.sf_k, sws, p2, &v2_op, b, psi);
            let o_us = apply_subinterval_op_with_plan(&cc15.sf_k, sws, p2, &v2_op, b, &u_s);
            for i in 0..psi.len() {
                sum_o_psi[i] += u_o[i];
                sum_o_us[i] += o_us[i];
            }
        }
        for off_d in 1usize..=5 {
            let u_d = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pa, &d0_full, off_d, psi);
            let d_us = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pa, &d0_full, off_d, &u_s);
            for i in 0..psi.len() {
                sum_o_psi[i] += u_d[i];
                sum_o_us[i] += d_us[i];
            }
        }
        for off_br in 1usize..=4 {
            let u_b = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pap, &comm_r, off_br, psi);
            let b_us = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pap, &comm_r, off_br, &u_s);
            for i in 0..psi.len() {
                sum_o_psi[i] += u_b[i];
                sum_o_us[i] += b_us[i];
            }
        }
        for off_bl in 1usize..=4 {
            let u_b = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pap, &comm_l, off_bl, psi);
            let b_us = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pap, &comm_l, off_bl, &u_s);
            for i in 0..psi.len() {
                sum_o_psi[i] += u_b[i];
                sum_o_us[i] += b_us[i];
            }
        }
        let s_sum = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pa, &s1a, 3, &sum_o_psi);
        let acc: Vec<f64> = (0..psi.len())
            .map(|i| 0.5 * (s_sum[i] - sum_o_us[i]))
            .collect();
        vp_center.insert(j, acc);
    }
    let c_center = cc15.certify_action(&vp_center, false);
    max_cg_residual = max_cg_residual.max(c_center.max_cg_res);

    let center_in_ub = w2v_exact_ub
        + w2_d0_delta0
        + 2.0 * w2_d0_delta1
        + 2.0 * s1a_nrm * d0_full_nrm
        + 8.0 * s1a_nrm * comm_r_nrm;

    let mut w2a_in_sum = center_in_ub;
    let mut d2_q_sum = center_in_ub + c_center.c_shift;
    let mut s2_sum = c_center.s_op_norm;
    let mut d2_bqq_sum = c_center.comm_l_qq + c_center.comm_r_qq;
    let mut d2_bfull_sum = c_center.comm_l_full + c_center.comm_r_full;
    let mut r2_lin_del = c_center.delta_ltqo;
    let mut r2_lin_bnd = c_center.leak_l + c_center.leak_r;

    for delta in 3usize..l1a {
        let len_p = l1a + delta;
        let off_s = (15 - len_p) / 2;
        let off_d = off_s + delta;
        let mut vp = BTreeMap::new();
        for &j in &[0usize, 1] {
            let psi = &cc15.psi_k[&j];
            let sws = &cc15.swaps_k[&j];
            let pa = &plana[&j];
            let u_s = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pa, &s1a, off_s, psi);
            let u_d = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pa, &d0_full, off_d, psi);
            let s_ud = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pa, &s1a, off_s, &u_d);
            let d_us = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pa, &d0_full, off_d, &u_s);
            vp.insert(
                j,
                (0..psi.len()).map(|i| 0.5 * (s_ud[i] - d_us[i])).collect(),
            );
        }
        let c = cc15.certify_action(&vp, false);
        max_cg_residual = max_cg_residual.max(c.max_cg_res);
        let pair_ub = if delta == 7 {
            w2_d0_delta7
        } else {
            s1a_nrm * d0_full_nrm
        };
        w2a_in_sum += 2.0 * pair_ub;
        d2_q_sum += 2.0 * (pair_ub + c.c_shift);
        s2_sum += 2.0 * c.s_op_norm;
        d2_bqq_sum += 2.0 * (c.comm_l_qq + c.comm_r_qq);
        d2_bfull_sum += 2.0 * (c.comm_l_full + c.comm_r_full);
        r2_lin_del += 2.0 * c.delta_ltqo;
        r2_lin_bnd += 2.0 * (c.leak_l + c.leak_r);
    }

    for pos in [-7i32, -6, -5, -4, -3, 2, 3, 4, 5, 6] {
        let lo = 0i32.min(pos);
        let hi = 8i32.max(pos + 9);
        let len_p = (hi - lo) as usize;
        let base_off = (15 - len_p) / 2;
        let off_s = base_off + (0 - lo) as usize;
        let off_b = base_off + (pos - lo) as usize;
        let mut vp = BTreeMap::new();
        for &j in &[0usize, 1] {
            let psi = &cc15.psi_k[&j];
            let sws = &cc15.swaps_k[&j];
            let pa = &plana[&j];
            let pap = &planap[&j];
            let u_s = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pa, &s1a, off_s, psi);
            let u_b = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pap, &comm_r, off_b, psi);
            let s_ub = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pa, &s1a, off_s, &u_b);
            let b_us = apply_subinterval_op_with_plan(&cc15.sf_k, sws, pap, &comm_r, off_b, &u_s);
            vp.insert(
                j,
                (0..psi.len()).map(|i| 0.5 * (s_ub[i] - b_us[i])).collect(),
            );
        }
        let c = cc15.certify_action(&vp, false);
        max_cg_residual = max_cg_residual.max(c.max_cg_res);
        let pair_ub = s1a_nrm * comm_r_nrm;
        w2a_in_sum += 2.0 * pair_ub;
        d2_q_sum += 2.0 * (pair_ub + c.c_shift);
        s2_sum += 2.0 * c.s_op_norm;
        d2_bqq_sum += 2.0 * (c.comm_l_qq + c.comm_r_qq);
        d2_bfull_sum += 2.0 * (c.comm_l_full + c.comm_r_full);
        r2_lin_del += 2.0 * c.delta_ltqo;
        r2_lin_bnd += 2.0 * (c.leak_l + c.leak_r);
    }

    TelescopedStep2Cert {
        name: "b1a=3 center-grouped U_2 U_{1b} U_{1a} (L_{1a}=8, L_{1b}=15, L_2=15)".to_string(),
        l1a,
        s1a_norm: s1a_nrm,
        d0a_comm_w: 0.5,
        d0a_full_norm: d0_full_nrm,
        b1a_qq_2: br_qq_2,
        b1a_full_2: 2.0 * comm_r_nrm,
        r1a_del_norm: map_op_norm(&delta_a),
        r1a_br_off_2: 2.0 * map_op_norm(&br_off),
        alpha_1a_sdp: relative_form_sdp.alpha_1a_combined_certified,
        l1b: 15,
        s1b_sum: cert_del15.s_op_norm + 2.0 * cert_br15.s_op_norm,
        d1b_q_sum: (map_op_norm(&delta_a) + cert_del15.c_shift)
            + 2.0 * (map_op_norm(&br_off) + cert_br15.c_shift),
        d1b_bqq_sum: cert_del15.comm_l_qq
            + cert_del15.comm_r_qq
            + 2.0 * (cert_br15.comm_l_qq + cert_br15.comm_r_qq),
        d1b_bfull_sum: cert_del15.comm_l_full
            + cert_del15.comm_r_full
            + 2.0 * (cert_br15.comm_l_full + cert_br15.comm_r_full),
        r1b_lin_del: cert_del15.delta_ltqo + 2.0 * cert_br15.delta_ltqo,
        r1b_lin_bnd: cert_del15.leak_l
            + cert_del15.leak_r
            + 2.0 * (cert_br15.leak_l + cert_br15.leak_r),
        l2: 15,
        w2a_in_sum,
        r_w2a: 15,
        s2_sum,
        d2_q_sum,
        d2_bqq_sum,
        d2_bfull_sum,
        r2_lin_del,
        r2_lin_bnd,
        w2a_unsolved_sum: w2a_unsolved_sharp,
        r_w2a_unsolved: 16,
        w2v_exact_ub,
        w2_d0_delta0,
        w2_d0_delta1,
        w2_d0_delta7,
        dense_vs_sparse_subinterval_max_err,
        max_cg_residual,
        schur_edge_audit,
        relative_form_sdp,
    }
}
