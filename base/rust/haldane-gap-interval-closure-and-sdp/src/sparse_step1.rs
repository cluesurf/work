//! Exact finite-cluster Step-1 Lie-Schwinger generator certificates via dense `SU(2)`
//! fusion-tree diagonalization (`b_1 <= 3`) and Rank-2 / Rank-8 Sparse-CG Gram reduction
//! (`b_1 = 1 .. 6`, `|I| = 4 .. 14`, `|I^+| = 5 .. 15`), cross-checked to `< 10^{-11}`.

use std::collections::BTreeMap;

use nalgebra::DMatrix;
use serde::Serialize;

use crate::fusion::{
    cg_projected_sparse, dot, eigh_matrix, lanczos_ground_sparse, low_rank_op_norm, operator_norm,
    FusionBasis, SparseFusion,
};

#[derive(Debug, Clone, Serialize)]
pub struct Step1Certificate {
    pub buffer_b: usize,
    pub interval_len: usize,
    pub extended_len: usize,
    pub s_op_norm: f64,
    pub c0_ground_shift: f64,
    pub delta_ltqo_norm: f64,
    pub d0_q_block_norm: f64,
    pub d0_full_norm: f64,
    pub boundary_leak_offdiag_norm: f64,
    pub boundary_comm_full_norm: f64,
    pub boundary_comm_qq_norm: f64,
    pub overlap_v_comm_norms: Vec<(i32, f64)>,
    pub overlap_v_comm_sum: f64,
    pub max_cg_residual: f64,
}

/// Dense `FusionBasis` Step-1 certificate (reference implementation for cross-checking `b_1 <= 3`).
pub fn certify_step1_dense(buffer_b: usize) -> Step1Certificate {
    let l_i = 2 + 2 * buffer_b;
    let l_ip = l_i + 1;
    let fb_i = FusionBasis::build(l_i);
    let mut h0_i: BTreeMap<usize, DMatrix<f64>> = fb_i
        .paths
        .iter()
        .map(|(&j, p)| (j, DMatrix::<f64>::zeros(p.len(), p.len())))
        .collect();
    for b in 0..(l_i - 1) {
        let hb = fb_i.bond_op(b, 0.0, 0.0, 2.0);
        for (j, mat) in &hb {
            *h0_i.get_mut(j).unwrap() += mat;
        }
    }
    let v_mid = fb_i.bond_op(buffer_b, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);

    let mut s_i_blocks: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    let mut s_norm = 0.0f64;
    let mut p_diag_eigs: Vec<f64> = Vec::new();
    let mut p_mats: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    let mut q_mats: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();

    for (&j, hj) in &h0_i {
        let d = hj.nrows();
        let (evs, evecs) = eigh_matrix(hj);
        let mut p_mat = DMatrix::<f64>::zeros(d, d);
        let mut q_mat = DMatrix::<f64>::zeros(d, d);
        let mut hpinv_q = DMatrix::<f64>::zeros(d, d);
        for k in 0..d {
            let col = evecs.column(k);
            let proj = &col * col.transpose();
            if evs[k] < 1e-10 {
                p_mat += &proj;
                let val = (col.transpose() * &v_mid[&j] * &col)[(0, 0)];
                p_diag_eigs.push(val);
            } else {
                q_mat += &proj;
                hpinv_q += &proj * (1.0 / evs[k]);
            }
        }
        // Anti-Hermitian Step-1 generator S_I = Q H_0^{-1} Q V P - P V Q H_0^{-1} Q satisfies [S_I, H_0] + V^{off} = 0.
        let x = &hpinv_q * &v_mid[&j] * &p_mat;
        let sj = &x - x.transpose();
        let comm_plus_voff = &sj * hj - hj * &sj
            + (&q_mat * &v_mid[&j] * &p_mat + &p_mat * &v_mid[&j] * &q_mat);
        assert!(
            operator_norm(&comm_plus_voff) < 1e-11,
            "Step-1 dense commutator identity [S, H0] + V_off = 0 violated at J={j}"
        );
        s_norm = s_norm.max(operator_norm(&sj));
        s_i_blocks.insert(j, sj);
        p_mats.insert(j, p_mat);
        q_mats.insert(j, q_mat);
    }

    let p_min = p_diag_eigs.iter().copied().fold(f64::INFINITY, f64::min);
    let p_max = p_diag_eigs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let c0_ground_shift = -0.5 * (p_min + p_max);
    let mut delta_ltqo_norm = 0.0f64;
    let mut d0_q_block_norm = 0.0f64;
    let mut d0_full_norm = 0.0f64;
    for &j in h0_i.keys() {
        let d = h0_i[&j].nrows();
        let eye = DMatrix::<f64>::identity(d, d);
        let v_shift = &v_mid[&j] + &eye * c0_ground_shift;
        let p_blk = &p_mats[&j] * &v_shift * &p_mats[&j];
        let q_blk = &q_mats[&j] * &v_shift * &q_mats[&j];
        let d0_blk =
            &p_mats[&j] * &v_mid[&j] * &p_mats[&j] + &q_mats[&j] * &v_mid[&j] * &q_mats[&j];
        delta_ltqo_norm = delta_ltqo_norm.max(operator_norm(&p_blk));
        d0_q_block_norm = d0_q_block_norm.max(operator_norm(&q_blk));
        d0_full_norm = d0_full_norm.max(operator_norm(&d0_blk));
    }

    let fb_ip = FusionBasis::build(l_ip);
    let s_ip = fb_ip.embed_left_nm1(&fb_i, &s_i_blocks);
    let mut h0_ip: BTreeMap<usize, DMatrix<f64>> = fb_ip
        .paths
        .iter()
        .map(|(&j, p)| (j, DMatrix::<f64>::zeros(p.len(), p.len())))
        .collect();
    for b in 0..(l_ip - 1) {
        let hb = fb_ip.bond_op(b, 0.0, 0.0, 2.0);
        for (j, mat) in &hb {
            *h0_ip.get_mut(j).unwrap() += mat;
        }
    }
    let h_right = fb_ip.bond_op(l_ip - 2, 0.0, 0.0, 2.0);

    let mut leak_norm = 0.0f64;
    let mut full_comm_norm = 0.0f64;
    let mut qq_comm_norm = 0.0f64;

    for (&j, hj_ip) in &h0_ip {
        let comm = &s_ip[&j] * &h_right[&j] - &h_right[&j] * &s_ip[&j];
        full_comm_norm = full_comm_norm.max(operator_norm(&comm));
        let (evs, evecs) = eigh_matrix(hj_ip);
        let d = hj_ip.nrows();
        let k_cols: Vec<usize> = (0..d).filter(|&i| evs[i] < 1e-10).collect();
        let q_cols: Vec<usize> = (0..d).filter(|&i| evs[i] >= 1e-10).collect();
        if !k_cols.is_empty() {
            let mut p_ip = DMatrix::<f64>::zeros(d, k_cols.len());
            for (oc, &ic) in k_cols.iter().enumerate() {
                p_ip.set_column(oc, &evecs.column(ic));
            }
            leak_norm = leak_norm.max(operator_norm(&(&comm * &p_ip)));
        }
        if !q_cols.is_empty() {
            let mut q_ip = DMatrix::<f64>::zeros(d, q_cols.len());
            for (oc, &ic) in q_cols.iter().enumerate() {
                q_ip.set_column(oc, &evecs.column(ic));
            }
            qq_comm_norm = qq_comm_norm.max(operator_norm(&(q_ip.transpose() * &comm * &q_ip)));
        }
    }

    let mut overlap_norms = Vec::new();
    let mut overlap_sum = 0.0f64;
    let v_right = fb_ip.bond_op(l_ip - 2, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);
    let mut c_edge = 0.0f64;
    for &j in fb_ip.paths.keys() {
        let cm = &v_right[&j] * &s_ip[&j] - &s_ip[&j] * &v_right[&j];
        c_edge = c_edge.max(operator_norm(&cm));
    }
    overlap_norms.push((-1, c_edge));
    overlap_sum += c_edge;

    for b in 0..(l_i - 1) {
        let vb = fb_i.bond_op(b, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);
        let mut cb = 0.0f64;
        for &j in fb_i.paths.keys() {
            let cm = &vb[&j] * &s_i_blocks[&j] - &s_i_blocks[&j] * &vb[&j];
            cb = cb.max(operator_norm(&cm));
        }
        overlap_norms.push((b as i32, cb));
        overlap_sum += cb;
    }
    overlap_norms.push(((l_i - 1) as i32, c_edge));
    overlap_sum += c_edge;

    Step1Certificate {
        buffer_b,
        interval_len: l_i,
        extended_len: l_ip,
        s_op_norm: s_norm,
        c0_ground_shift,
        delta_ltqo_norm,
        d0_q_block_norm,
        d0_full_norm,
        boundary_leak_offdiag_norm: leak_norm,
        boundary_comm_full_norm: full_comm_norm,
        boundary_comm_qq_norm: qq_comm_norm,
        overlap_v_comm_norms: overlap_norms,
        overlap_v_comm_sum: overlap_sum,
        max_cg_residual: 0.0,
    }
}

/// Exact Rank-2 / Rank-8 Sparse-CG Step-1 certificate for arbitrary `b_1` (tested up to `b_1 = 6`).
/// Exploits that the open AKLT ground space exists only in `J in {0, 1}` (multiplicity 1 each),
/// making `S_I` strictly rank-2 in `J in {0, 1}` and `[S_I x I, h_R]` rank `<= 8` in `J^+ in {0, 1, 2}`.
pub fn certify_step1_sparse(buffer_b: usize) -> Step1Certificate {
    let l_i = 2 + 2 * buffer_b;
    let l_ip = l_i + 1;
    let max_spin_i = (l_i / 2 + 3).min(l_i);
    let cache_h0 = SparseFusion::build_cache(max_spin_i + 2, 0.0, 0.0, 2.0);
    let cache_v = SparseFusion::build_cache(max_spin_i + 2, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);

    let sf_i = SparseFusion::build_pruned(l_i, 1);
    let mut psi_i: BTreeMap<usize, Vec<f64>> = BTreeMap::new();
    let mut chi_i: BTreeMap<usize, Vec<f64>> = BTreeMap::new();
    let mut p_eigs = Vec::new();
    let mut s_norm = 0.0f64;
    let mut max_cg_res = 0.0f64;

    for &j in &[0usize, 1usize] {
        let h0 = sf_i.aklt_h0_sparse(j, &cache_h0);
        let (e0, psi) = lanczos_ground_sparse(&h0, 110);
        assert!(
            e0.abs() < 1e-10,
            "AKLT ground energy on L={l_i} J={j} was {e0:.3e}"
        );
        let v_mid = sf_i.bond_op_sparse(j, buffer_b, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0, &cache_v);
        let vp = v_mid.matvec(&psi);
        let ev_p = dot(&psi, &vp);
        p_eigs.push(ev_p);
        let rhs: Vec<f64> = (0..h0.n).map(|k| vp[k] - ev_p * psi[k]).collect();
        let chi = cg_projected_sparse(&h0, &rhs, &psi, 1e-13, 400);
        let hchi = h0.matvec(&chi);
        let res = (0..h0.n)
            .map(|k| (hchi[k] - rhs[k]).powi(2))
            .sum::<f64>()
            .sqrt();
        assert!(res < 1e-10, "Step-1 CG residual too large: {res:.3e}");
        max_cg_res = max_cg_res.max(res);
        s_norm = s_norm.max(dot(&chi, &chi).sqrt());
        psi_i.insert(j, psi);
        chi_i.insert(j, chi);
    }

    let p_min = p_eigs[0].min(p_eigs[1]);
    let p_max = p_eigs[0].max(p_eigs[1]);
    let c0_ground_shift = -0.5 * (p_min + p_max);
    let delta_ltqo_norm = 0.5 * (p_max - p_min);
    let d0_q_block_norm = (2.0 / 3.0) + c0_ground_shift.abs();
    let d0_full_norm = 2.0 / 3.0;

    let sf_ip = SparseFusion::build_pruned(l_ip, 2);

    let embed_vec = |j_parent: usize, j_plus: usize, v_sub: &[f64]| -> Vec<f64> {
        let plist = &sf_ip.paths[&j_plus];
        let mut out = vec![0.0f64; plist.len()];
        let sub_map = &sf_i.path_index[&j_parent];
        for (idx, p) in plist.iter().enumerate() {
            if p[l_i - 1] == j_parent {
                let s_idx = sub_map[&p[..l_i]];
                out[idx] = v_sub[s_idx];
            }
        }
        out
    };

    let mut leak_norm = 0.0f64;
    let mut full_comm_norm = 0.0f64;
    let mut qq_comm_norm = 0.0f64;
    let mut c_edge_v = 0.0f64;

    for &jp in &[0usize, 1usize, 2usize] {
        let parents: Vec<usize> = [0usize, 1usize]
            .into_iter()
            .filter(|&j_par| {
                let diff = (jp as i32 - j_par as i32).abs();
                diff <= 1 && !(j_par == 0 && jp == 0)
            })
            .collect();
        let mut s_us = Vec::new();
        let mut s_vs = Vec::new();
        for &j_par in &parents {
            let p_emb = embed_vec(j_par, jp, &psi_i[&j_par]);
            let c_emb = embed_vec(j_par, jp, &chi_i[&j_par]);
            s_us.push(c_emb.clone());
            s_vs.push(p_emb.clone());
            s_us.push(p_emb.iter().map(|x| -x).collect());
            s_vs.push(c_emb);
        }

        let h_right = sf_ip.bond_op_sparse(jp, l_ip - 2, 0.0, 0.0, 2.0, &cache_h0);
        let mut cu = Vec::new();
        let mut cv = Vec::new();
        for a in 0..s_us.len() {
            let hv = h_right.matvec(&s_vs[a]);
            let hu = h_right.matvec(&s_us[a]);
            cu.push(s_us[a].clone());
            cv.push(hv);
            cu.push(hu.iter().map(|x| -x).collect());
            cv.push(s_vs[a].clone());
        }
        full_comm_norm = full_comm_norm.max(low_rank_op_norm(&cu, &cv));

        if jp <= 1 {
            let h0_ip = sf_ip.aklt_h0_sparse(jp, &cache_h0);
            let (e0_ip, psi_ip) = lanczos_ground_sparse(&h0_ip, 120);
            assert!(e0_ip.abs() < 1e-10, "I+ ground energy {e0_ip:.3e}");
            let mut leak_vec = vec![0.0f64; h0_ip.n];
            for a in 0..cu.len() {
                let coeff = dot(&cv[a], &psi_ip);
                for k in 0..h0_ip.n {
                    leak_vec[k] += coeff * cu[a][k];
                }
            }
            leak_norm = leak_norm.max(dot(&leak_vec, &leak_vec).sqrt());

            let mut qu = cu.clone();
            let mut qv = cv.clone();
            for a in 0..qu.len() {
                let du = dot(&qu[a], &psi_ip);
                let dv = dot(&qv[a], &psi_ip);
                for k in 0..h0_ip.n {
                    qu[a][k] -= du * psi_ip[k];
                    qv[a][k] -= dv * psi_ip[k];
                }
            }
            qq_comm_norm = qq_comm_norm.max(low_rank_op_norm(&qu, &qv));
        } else {
            qq_comm_norm = qq_comm_norm.max(low_rank_op_norm(&cu, &cv));
        }

        let v_right = sf_ip.bond_op_sparse(jp, l_ip - 2, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0, &cache_v);
        let mut vu = Vec::new();
        let mut vv = Vec::new();
        for a in 0..s_us.len() {
            let vv_a = v_right.matvec(&s_vs[a]);
            let vu_a = v_right.matvec(&s_us[a]);
            vu.push(vu_a);
            vv.push(s_vs[a].clone());
            vu.push(s_us[a].iter().map(|x| -x).collect());
            vv.push(vv_a);
        }
        c_edge_v = c_edge_v.max(low_rank_op_norm(&vu, &vv));
    }

    let mut overlap_norms = Vec::new();
    let mut overlap_sum = c_edge_v;
    overlap_norms.push((-1, c_edge_v));
    for b in 0..(l_i - 1) {
        let mut cb = 0.0f64;
        for &j in &[0usize, 1usize] {
            let vb = sf_i.bond_op_sparse(j, b, -2.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0, &cache_v);
            let p = &psi_i[&j];
            let c = &chi_i[&j];
            let vp = vb.matvec(p);
            let vc = vb.matvec(c);
            let us = vec![
                vc.clone(),
                c.iter().map(|x| -x).collect(),
                vp.iter().map(|x| -x).collect(),
                p.clone(),
            ];
            let vs = vec![p.clone(), vp, c.clone(), vc];
            cb = cb.max(low_rank_op_norm(&us, &vs));
        }
        overlap_norms.push((b as i32, cb));
        overlap_sum += cb;
    }
    overlap_norms.push(((l_i - 1) as i32, c_edge_v));
    overlap_sum += c_edge_v;

    Step1Certificate {
        buffer_b,
        interval_len: l_i,
        extended_len: l_ip,
        s_op_norm: s_norm,
        c0_ground_shift,
        delta_ltqo_norm,
        d0_q_block_norm,
        d0_full_norm,
        boundary_leak_offdiag_norm: leak_norm,
        boundary_comm_full_norm: full_comm_norm,
        boundary_comm_qq_norm: qq_comm_norm,
        overlap_v_comm_norms: overlap_norms,
        overlap_v_comm_sum: overlap_sum,
        max_cg_residual: max_cg_res,
    }
}
