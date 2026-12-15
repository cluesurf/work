#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pure `SU(2)` fusion-tree algebra, sparse pruned Lanczos and conjugate-gradient
//! solvers, low-rank operator norms, Schur partial trace, log-barrier block SDP
//! solver, and exact arbitrary-precision `BigRational` `LDL^T` verification.

use std::collections::{BTreeMap, HashMap};

use nalgebra::{Cholesky, DMatrix, DVector, SymmetricEigen};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub type SectorOpMap = BTreeMap<usize, DMatrix<f64>>;
pub type BondRecoupleCache = BTreeMap<(usize, usize), (Vec<usize>, DMatrix<f64>)>;
type BarrierEvalResult = (f64, Vec<DMatrix<f64>>, Vec<DMatrix<f64>>);

#[derive(Debug, Clone)]
pub struct TwoSiteOps {
    pub p0: DMatrix<f64>,
    pub p1: DMatrix<f64>,
    pub p2: DMatrix<f64>,
    pub s_dot_s: DMatrix<f64>,
}

/// Builds the exact `9 x 9` spin-1 two-site projectors `P^(0), P^(1), P^(2)` and `S_0 . S_1`.
pub fn two_site_projectors() -> TwoSiteOps {
    let inv_s2 = std::f64::consts::FRAC_1_SQRT_2;
    let mut sx = DMatrix::<f64>::zeros(3, 3);
    sx[(0, 1)] = inv_s2;
    sx[(1, 0)] = inv_s2;
    sx[(1, 2)] = inv_s2;
    sx[(2, 1)] = inv_s2;

    let mut sy_im = DMatrix::<f64>::zeros(3, 3);
    sy_im[(0, 1)] = -inv_s2;
    sy_im[(1, 0)] = inv_s2;
    sy_im[(1, 2)] = -inv_s2;
    sy_im[(2, 1)] = inv_s2;

    let mut sz = DMatrix::<f64>::zeros(3, 3);
    sz[(0, 0)] = 1.0;
    sz[(2, 2)] = -1.0;

    let s_dot_s = sx.kronecker(&sx) - sy_im.kronecker(&sy_im) + sz.kronecker(&sz);
    let eye9 = DMatrix::<f64>::identity(9, 9);
    let s2 = &s_dot_s * &s_dot_s;

    let p0 = (&s2 - &eye9) / 3.0;
    let p1 = (-&s2 - &s_dot_s + &eye9 * 2.0) / 2.0;
    let p2 = (&s2 + &s_dot_s * 3.0 + &eye9 * 2.0) / 6.0;

    TwoSiteOps {
        p0,
        p1,
        p2,
        s_dot_s,
    }
}

/// Deterministic symmetric eigendecomposition returning eigenvalues sorted ascending
/// together with orthonormal eigenvectors as columns.
pub fn eigh_matrix(mat: &DMatrix<f64>) -> (Vec<f64>, DMatrix<f64>) {
    let n = mat.nrows();
    assert_eq!(n, mat.ncols());
    if n == 0 {
        return (Vec::new(), DMatrix::zeros(0, 0));
    }
    let sym = (mat + mat.transpose()) * 0.5;
    let eig = SymmetricEigen::new(sym);
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| eig.eigenvalues[i].total_cmp(&eig.eigenvalues[j]));
    let mut vals = Vec::with_capacity(n);
    let mut vecs = DMatrix::<f64>::zeros(n, n);
    for (out_c, &in_c) in order.iter().enumerate() {
        vals.push(eig.eigenvalues[in_c]);
        for r in 0..n {
            vecs[(r, out_c)] = eig.eigenvectors[(r, in_c)];
        }
    }
    (vals, vecs)
}

/// Exact spectral operator norm `||M||_op = sigma_max(M)`.
pub fn operator_norm(mat: &DMatrix<f64>) -> f64 {
    if mat.nrows() == 0 || mat.ncols() == 0 {
        return 0.0;
    }
    let gram = if mat.nrows() >= mat.ncols() {
        mat.transpose() * mat
    } else {
        mat * mat.transpose()
    };
    let (vals, _) = eigh_matrix(&gram);
    vals.last().copied().unwrap_or(0.0).max(0.0).sqrt()
}

pub fn mat_axpy(dst: &mut DMatrix<f64>, alpha: f64, src: &DMatrix<f64>) {
    assert_eq!(dst.shape(), src.shape());
    for (d, &s) in dst.as_mut_slice().iter_mut().zip(src.as_slice().iter()) {
        *d += alpha * s;
    }
}

pub fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter()).map(|(x, y)| x * y).sum()
}

/// Exact Clebsch-Gordan coefficient `<j1, m1; 1, m2 | j, m1 + m2>`.
pub fn cg_j1_1(j1: i32, m1: i32, m2: i32, j: i32) -> f64 {
    let m = m1 + m2;
    if m1.abs() > j1 || m2.abs() > 1 || m.abs() > j {
        return 0.0;
    }
    if j1 == 0 {
        return if j == 1 && m1 == 0 && m2 == m {
            1.0
        } else {
            0.0
        };
    }
    let jf = j1 as f64;
    let mf = m as f64;
    if j == j1 + 1 {
        match m2 {
            1 => ((jf + mf) * (jf + mf + 1.0) / ((2.0 * jf + 1.0) * (2.0 * jf + 2.0))).sqrt(),
            0 => ((jf - mf + 1.0) * (jf + mf + 1.0) / ((2.0 * jf + 1.0) * (jf + 1.0))).sqrt(),
            -1 => ((jf - mf) * (jf - mf + 1.0) / ((2.0 * jf + 1.0) * (2.0 * jf + 2.0))).sqrt(),
            _ => 0.0,
        }
    } else if j == j1 {
        match m2 {
            1 => -((jf + mf) * (jf - mf + 1.0) / (2.0 * jf * (jf + 1.0))).sqrt(),
            0 => mf / (jf * (jf + 1.0)).sqrt(),
            -1 => ((jf - mf) * (jf + mf + 1.0) / (2.0 * jf * (jf + 1.0))).sqrt(),
            _ => 0.0,
        }
    } else if j == j1 - 1 {
        match m2 {
            1 => ((jf - mf) * (jf - mf + 1.0) / (2.0 * jf * (2.0 * jf + 1.0))).sqrt(),
            0 => -((jf - mf) * (jf + mf) / (jf * (2.0 * jf + 1.0))).sqrt(),
            -1 => ((jf + mf) * (jf + mf + 1.0) / (2.0 * jf * (2.0 * jf + 1.0))).sqrt(),
            _ => 0.0,
        }
    } else {
        0.0
    }
}

/// Computes exact local 2-site recoupling matrices `(j_mids, P0, P1, P2)` in the
/// sequential spin-1 fusion basis `((j_l x 1)_{j_mid} x 1)_{j_r}`.
pub fn recouple_bond_local(
    j_l: usize,
    j_r: usize,
) -> (Vec<usize>, DMatrix<f64>, DMatrix<f64>, DMatrix<f64>) {
    let jl = j_l as i32;
    let jr = j_r as i32;
    let mut j_mids = Vec::new();
    for dm in -1i32..=1i32 {
        let jm = jl + dm;
        if jm < 0 {
            continue;
        }
        if jl == 0 && jm == 0 {
            continue;
        }
        if (jr - jm).abs() <= 1 && !(jm == 0 && jr == 0) {
            j_mids.push(jm as usize);
        }
    }
    let k = j_mids.len();
    if k == 0 {
        return (
            j_mids,
            DMatrix::zeros(0, 0),
            DMatrix::zeros(0, 0),
            DMatrix::zeros(0, 0),
        );
    }
    let mut triples: Vec<(i32, i32, i32)> = Vec::new();
    for ml in -jl..=jl {
        for ma in -1i32..=1i32 {
            let mb = jr - ml - ma;
            if mb.abs() <= 1 {
                triples.push((ml, ma, mb));
            }
        }
    }
    let n_tri = triples.len();
    let mut u_mid = DMatrix::<f64>::zeros(n_tri, k);
    for (col, &jm_u) in j_mids.iter().enumerate() {
        let jm = jm_u as i32;
        for (row, &(ml, ma, mb)) in triples.iter().enumerate() {
            let mm = ml + ma;
            u_mid[(row, col)] = cg_j1_1(jl, ml, ma, jm) * cg_j1_1(jm, mm, mb, jr);
        }
    }
    let ops = two_site_projectors();
    let idx_m = |m: i32| -> usize { (1 - m) as usize };
    let apply_p = |p9: &DMatrix<f64>| -> DMatrix<f64> {
        let mut op_full = DMatrix::<f64>::zeros(n_tri, n_tri);
        for (r, &(ml1, ma1, mb1)) in triples.iter().enumerate() {
            let a = idx_m(ma1) * 3 + idx_m(mb1);
            for (c, &(ml2, ma2, mb2)) in triples.iter().enumerate() {
                if ml1 == ml2 {
                    let b = idx_m(ma2) * 3 + idx_m(mb2);
                    op_full[(r, c)] = p9[(a, b)];
                }
            }
        }
        let m = u_mid.transpose() * op_full * &u_mid;
        (&m + m.transpose()) * 0.5
    };
    (j_mids, apply_p(&ops.p0), apply_p(&ops.p1), apply_p(&ops.p2))
}

/// Pure `SU(2)` fusion-tree basis on `n_sites` spin-1 particles.
#[derive(Debug, Clone)]
pub struct FusionBasis {
    pub n_sites: usize,
    pub paths: BTreeMap<usize, Vec<Vec<usize>>>,
    pub path_index: BTreeMap<usize, BTreeMap<Vec<usize>, usize>>,
}

impl FusionBasis {
    pub fn build(n_sites: usize) -> Self {
        assert!(n_sites >= 2);
        let mut cur: BTreeMap<usize, Vec<Vec<usize>>> = BTreeMap::new();
        cur.insert(1, vec![vec![1usize]]);
        for _step in 2..=n_sites {
            let mut next: BTreeMap<usize, Vec<Vec<usize>>> = BTreeMap::new();
            for (&j1, plist) in &cur {
                let mut targets = Vec::new();
                if j1 > 0 {
                    targets.push(j1 - 1);
                    targets.push(j1);
                }
                targets.push(j1 + 1);
                for jt in targets {
                    let entry = next.entry(jt).or_default();
                    for p in plist {
                        let mut np = p.clone();
                        np.push(jt);
                        entry.push(np);
                    }
                }
            }
            cur = next;
        }
        let mut path_index = BTreeMap::new();
        for (&j, plist) in &cur {
            let mut idx_map = BTreeMap::new();
            for (i, p) in plist.iter().enumerate() {
                idx_map.insert(p.clone(), i);
            }
            path_index.insert(j, idx_map);
        }
        Self {
            n_sites,
            paths: cur,
            path_index,
        }
    }

    pub fn bond_op(&self, bond: usize, c0: f64, c1: f64, c2: f64) -> BTreeMap<usize, DMatrix<f64>> {
        assert!(bond + 1 < self.n_sites);
        let mut cache: BTreeMap<(usize, usize), (Vec<usize>, DMatrix<f64>)> = BTreeMap::new();
        for jl in 0..=self.n_sites {
            for jr in 0..=self.n_sites {
                if (jl as i32 - jr as i32).abs() <= 2 {
                    let (mids, p0, p1, p2) = recouple_bond_local(jl, jr);
                    if !mids.is_empty() {
                        cache.insert((jl, jr), (mids, p0 * c0 + p1 * c1 + p2 * c2));
                    }
                }
            }
        }

        let mut out = BTreeMap::new();
        for (&j, plist) in &self.paths {
            let d = plist.len();
            let idx_map = &self.path_index[&j];
            let mut mat = DMatrix::<f64>::zeros(d, d);
            for (row, p) in plist.iter().enumerate() {
                if bond == 0 {
                    let jb = p[1];
                    mat[(row, row)] = match jb {
                        0 => c0,
                        1 => c1,
                        2 => c2,
                        _ => 0.0,
                    };
                } else {
                    let jl = p[bond - 1];
                    let jm = p[bond];
                    let jr = p[bond + 1];
                    let (mids, comb) = &cache[&(jl, jr)];
                    let local_r = mids.iter().position(|&x| x == jm).unwrap();
                    let mut p_mut = p.clone();
                    for (local_c, &jm2) in mids.iter().enumerate() {
                        let val = comb[(local_r, local_c)];
                        if val.abs() > 1e-15 {
                            p_mut[bond] = jm2;
                            if let Some(&col) = idx_map.get(&p_mut) {
                                mat[(row, col)] = val;
                            }
                        }
                    }
                }
            }
            out.insert(j, (&mat + mat.transpose()) * 0.5);
        }
        out
    }

    pub fn embed_left_nm1(
        &self,
        sub: &FusionBasis,
        op_sub: &BTreeMap<usize, DMatrix<f64>>,
    ) -> BTreeMap<usize, DMatrix<f64>> {
        assert_eq!(self.n_sites, sub.n_sites + 1);
        let mut out = BTreeMap::new();
        for (&j, plist) in &self.paths {
            let d = plist.len();
            let mut mat = DMatrix::<f64>::zeros(d, d);
            let mut groups: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
            for (idx, p) in plist.iter().enumerate() {
                let jp = p[self.n_sites - 2];
                let sub_idx = sub.path_index[&jp][&p[..self.n_sites - 1]];
                groups.entry(jp).or_default().push((idx, sub_idx));
            }
            for (jp, pairs) in groups {
                let blk = &op_sub[&jp];
                for &(r_full, r_sub) in &pairs {
                    for &(c_full, c_sub) in &pairs {
                        mat[(r_full, c_full)] = blk[(r_sub, c_sub)];
                    }
                }
            }
            out.insert(j, mat);
        }
        out
    }

    pub fn reflection_unitary(&self) -> BTreeMap<usize, DMatrix<f64>> {
        let mut swaps: Vec<BTreeMap<usize, DMatrix<f64>>> = Vec::new();
        for b in 0..(self.n_sites - 1) {
            swaps.push(self.bond_op(b, 1.0, -1.0, 1.0));
        }
        let mut r_blocks = BTreeMap::new();
        for (&j, plist) in &self.paths {
            let d = plist.len();
            let mut cur = DMatrix::<f64>::identity(d, d);
            for end in (1..self.n_sites).rev() {
                for swap in swaps.iter().take(end) {
                    cur = &swap[&j] * cur;
                }
            }
            r_blocks.insert(j, cur);
        }
        r_blocks
    }

    pub fn embed_right_nm1(
        &self,
        sub: &FusionBasis,
        op_sub: &BTreeMap<usize, DMatrix<f64>>,
        r_n: &BTreeMap<usize, DMatrix<f64>>,
        r_nm1: &BTreeMap<usize, DMatrix<f64>>,
    ) -> BTreeMap<usize, DMatrix<f64>> {
        let mut op_rev = BTreeMap::new();
        for (&j, mat) in op_sub {
            let r = &r_nm1[&j];
            op_rev.insert(j, r.transpose() * mat * r);
        }
        let left_emb = self.embed_left_nm1(sub, &op_rev);
        let mut out = BTreeMap::new();
        for (&j, mat) in &left_emb {
            let r = &r_n[&j];
            out.insert(j, r.transpose() * mat * r);
        }
        out
    }
}

/// Dense sector-wise operator norm `max_J ||op_J||_op`.
pub fn map_op_norm(op: &BTreeMap<usize, DMatrix<f64>>) -> f64 {
    op.values().map(operator_norm).fold(0.0f64, f64::max)
}

/// Dense sector-wise commutator `[A, B]`.
pub fn map_comm(
    a: &BTreeMap<usize, DMatrix<f64>>,
    b: &BTreeMap<usize, DMatrix<f64>>,
) -> BTreeMap<usize, DMatrix<f64>> {
    let mut out = BTreeMap::new();
    for (&j, ma) in a {
        let mb = &b[&j];
        out.insert(j, ma * mb - mb * ma);
    }
    out
}

/// Dense sector-wise difference `A - B`.
pub fn map_sub(
    a: &BTreeMap<usize, DMatrix<f64>>,
    b: &BTreeMap<usize, DMatrix<f64>>,
) -> BTreeMap<usize, DMatrix<f64>> {
    let mut out = BTreeMap::new();
    for (&j, ma) in a {
        out.insert(j, ma - &b[&j]);
    }
    out
}

/// Exact dense open-chain AKLT Hamiltonian `H_0 = 2 sum P^(2)_{b, b+1}`.
pub fn aklt_h0_dense(fb: &FusionBasis) -> BTreeMap<usize, DMatrix<f64>> {
    let mut h0: BTreeMap<usize, DMatrix<f64>> = fb
        .paths
        .iter()
        .map(|(&j, p)| (j, DMatrix::<f64>::zeros(p.len(), p.len())))
        .collect();
    for b in 0..(fb.n_sites - 1) {
        let hb = fb.bond_op(b, 0.0, 0.0, 2.0);
        for (j, m) in &hb {
            *h0.get_mut(j).unwrap() += m;
        }
    }
    h0
}

/// Computes `(P_I, Q_I, H_I^{-1} Q_I)` sector-by-sector for a dense AKLT Hamiltonian.
pub fn kernel_projectors(
    h0: &SectorOpMap,
) -> (SectorOpMap, SectorOpMap, SectorOpMap) {
    let mut p_mats = BTreeMap::new();
    let mut q_mats = BTreeMap::new();
    let mut hpinv = BTreeMap::new();
    for (&j, hj) in h0 {
        let d = hj.nrows();
        let (evs, evecs) = eigh_matrix(hj);
        let mut p = DMatrix::<f64>::zeros(d, d);
        let mut q = DMatrix::<f64>::zeros(d, d);
        let mut hi = DMatrix::<f64>::zeros(d, d);
        for (k, &ev) in evs.iter().enumerate().take(d) {
            let col = evecs.column(k);
            let proj = col * col.transpose();
            if ev < 1e-10 {
                p += proj;
            } else {
                q += &proj;
                hi += proj * (1.0 / ev);
            }
        }
        p_mats.insert(j, p);
        q_mats.insert(j, q);
        hpinv.insert(j, hi);
    }
    (p_mats, q_mats, hpinv)
}

/// Embeds `op_sub` defined on `sub` into `big` starting at site `offset`.
pub fn embed_dense_at(
    big: &FusionBasis,
    sub: &FusionBasis,
    op_sub: &BTreeMap<usize, DMatrix<f64>>,
    offset: usize,
) -> BTreeMap<usize, DMatrix<f64>> {
    assert!(offset + sub.n_sites <= big.n_sites);
    let mut cur_fb = sub.clone();
    let mut cur_op = op_sub.clone();
    let pad_right = big.n_sites - offset - sub.n_sites;
    for _ in 0..pad_right {
        let next_fb = FusionBasis::build(cur_fb.n_sites + 1);
        cur_op = next_fb.embed_left_nm1(&cur_fb, &cur_op);
        cur_fb = next_fb;
    }
    for _ in 0..offset {
        let next_fb = FusionBasis::build(cur_fb.n_sites + 1);
        let r_n = next_fb.reflection_unitary();
        let r_nm1 = cur_fb.reflection_unitary();
        cur_op = next_fb.embed_right_nm1(&cur_fb, &cur_op, &r_n, &r_nm1);
        cur_fb = next_fb;
    }
    assert_eq!(cur_fb.n_sites, big.n_sites);
    cur_op
}

/// Exact normalized Schur partial trace `(1/3) Tr_{last}(op)` from `fb_n` to `fb_nm1`:
/// `(Tr_last A)_{j'}(p1, p2) = sum_{J in {|j'-1|, j', j'+1}} ((2J+1)/(2j'+1)) A_J((p1, J), (p2, J))`.
pub fn partial_trace_last_norm(
    fb_n: &FusionBasis,
    fb_nm1: &FusionBasis,
    op_n: &BTreeMap<usize, DMatrix<f64>>,
) -> BTreeMap<usize, DMatrix<f64>> {
    assert_eq!(fb_n.n_sites, fb_nm1.n_sites + 1);
    let n = fb_n.n_sites;
    let mut out: BTreeMap<usize, DMatrix<f64>> = fb_nm1
        .paths
        .iter()
        .map(|(&jp, ps)| (jp, DMatrix::<f64>::zeros(ps.len(), ps.len())))
        .collect();
    for (&j_tot, mat_j) in op_n {
        let plist = &fb_n.paths[&j_tot];
        let mut by_jp: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
        for (idx, p) in plist.iter().enumerate() {
            let jp = p[n - 2];
            let sub_idx = fb_nm1.path_index[&jp][&p[..(n - 1)]];
            by_jp.entry(jp).or_default().push((idx, sub_idx));
        }
        for (jp, pairs) in by_jp {
            let weight = ((2 * j_tot + 1) as f64) / (3.0 * ((2 * jp + 1) as f64));
            let dst = out.get_mut(&jp).unwrap();
            for &(r_full, r_sub) in &pairs {
                for &(c_full, c_sub) in &pairs {
                    dst[(r_sub, c_sub)] += weight * mat_j[(r_full, c_full)];
                }
            }
        }
    }
    out
}

/// Exact traceless single-site edge residual `||op - (1/3) Tr_{edge}(op) x I_{edge}||`
/// together with the verified idempotence check `||Tr_{last}(emb) - Tr_{last}(op)|| < 1e-12`.
pub fn boundary_traceless_norm(
    fb_n: &FusionBasis,
    fb_nm1: &FusionBasis,
    op_n: &BTreeMap<usize, DMatrix<f64>>,
    right: bool,
) -> (f64, f64) {
    let op_work = if right {
        op_n.clone()
    } else {
        let r_mat = fb_n.reflection_unitary();
        let mut ref_op = BTreeMap::new();
        for (&j, m) in op_n {
            let r = &r_mat[&j];
            ref_op.insert(j, r.transpose() * m * r);
        }
        ref_op
    };
    let tr = partial_trace_last_norm(fb_n, fb_nm1, &op_work);
    let emb = fb_n.embed_left_nm1(fb_nm1, &tr);
    let tr2 = partial_trace_last_norm(fb_n, fb_nm1, &emb);
    let idempotence_err = map_op_norm(&map_sub(&tr, &tr2));
    assert!(
        idempotence_err < 1e-12,
        "Schur partial-trace idempotence check failed: {idempotence_err:.3e}"
    );
    (map_op_norm(&map_sub(&op_work, &emb)), idempotence_err)
}

/// Packs an `SU(2)` fusion path (spins `< 32`, length `<= 25`) bijectively into a `u128`.
#[inline]
pub fn pack_fusion_path(path: &[usize]) -> u128 {
    debug_assert!(path.len() <= 25);
    let mut key = 0u128;
    for (i, &v) in path.iter().enumerate() {
        debug_assert!(v < 32);
        key |= (v as u128) << (5 * i);
    }
    key
}

/// Sparse pruned `SU(2)` fusion basis restricted to total spin `J <= max_j`.
pub struct SparseFusion {
    pub n_sites: usize,
    pub paths: BTreeMap<usize, Vec<Vec<usize>>>,
    pub packed_paths: BTreeMap<usize, Vec<u128>>,
    pub path_index: BTreeMap<usize, HashMap<u128, usize>>,
}

pub struct SparseSectorOp {
    pub n: usize,
    pub rows: Vec<Vec<(usize, f64)>>,
}

impl SparseSectorOp {
    pub fn matvec(&self, v: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0f64; self.n];
        for (out_i, row) in out.iter_mut().zip(self.rows.iter()) {
            let mut acc = 0.0;
            for &(j, val) in row {
                acc += val * v[j];
            }
            *out_i = acc;
        }
        out
    }

    pub fn to_dense(&self) -> DMatrix<f64> {
        let mut dense = DMatrix::<f64>::zeros(self.n, self.n);
        for r in 0..self.n {
            for &(c, v) in &self.rows[r] {
                dense[(r, c)] = v;
            }
        }
        dense
    }
}

impl SparseFusion {
    pub fn build_pruned(n_sites: usize, max_j: usize) -> Self {
        assert!(n_sites <= 25, "pack_fusion_path supports n_sites <= 25");
        let mut cur: BTreeMap<usize, Vec<Vec<usize>>> = BTreeMap::new();
        cur.insert(1, vec![vec![1usize]]);
        for step in 2..=n_sites {
            let rem = n_sites - step;
            let mut next: BTreeMap<usize, Vec<Vec<usize>>> = BTreeMap::new();
            for (&j1, plist) in &cur {
                let mut targets = Vec::new();
                if j1 > 0 {
                    targets.push(j1 - 1);
                    targets.push(j1);
                }
                targets.push(j1 + 1);
                for jt in targets {
                    if jt <= max_j + rem {
                        let entry = next.entry(jt).or_default();
                        for p in plist {
                            let mut np = p.clone();
                            np.push(jt);
                            entry.push(np);
                        }
                    }
                }
            }
            cur = next;
        }
        let mut packed_paths = BTreeMap::new();
        let mut path_index = BTreeMap::new();
        for (&j, plist) in &cur {
            let mut packed = Vec::with_capacity(plist.len());
            let mut m = HashMap::with_capacity(plist.len() * 2);
            for (i, p) in plist.iter().enumerate() {
                let key = pack_fusion_path(p);
                packed.push(key);
                m.insert(key, i);
            }
            packed_paths.insert(j, packed);
            path_index.insert(j, m);
        }
        Self {
            n_sites,
            paths: cur,
            packed_paths,
            path_index,
        }
    }

    pub fn build_cache(max_spin: usize, c0: f64, c1: f64, c2: f64) -> BondRecoupleCache {
        let mut cache = BTreeMap::new();
        for jl in 0..=max_spin {
            for jr in 0..=max_spin {
                if (jl as i32 - jr as i32).abs() <= 2 {
                    let (mids, p0, p1, p2) = recouple_bond_local(jl, jr);
                    if !mids.is_empty() {
                        cache.insert((jl, jr), (mids, p0 * c0 + p1 * c1 + p2 * c2));
                    }
                }
            }
        }
        cache
    }

    pub fn bond_op_sparse(
        &self,
        j: usize,
        bond: usize,
        c0: f64,
        c1: f64,
        c2: f64,
        cache: &BondRecoupleCache,
    ) -> SparseSectorOp {
        let plist = &self.paths[&j];
        let packed = &self.packed_paths[&j];
        let idx_map = &self.path_index[&j];
        let d = plist.len();
        let mut rows = vec![Vec::new(); d];
        if bond == 0 {
            for (row, p) in plist.iter().enumerate() {
                let val = match p[1] {
                    0 => c0,
                    1 => c1,
                    2 => c2,
                    _ => 0.0,
                };
                if val.abs() > 1e-15 {
                    rows[row].push((row, val));
                }
            }
        } else {
            let shift = 5 * bond;
            let clear_mask = !(31u128 << shift);
            for (row, p) in plist.iter().enumerate() {
                let jl = p[bond - 1];
                let jm = p[bond];
                let jr = p[bond + 1];
                let (mids, comb) = &cache[&(jl, jr)];
                let lr = mids.iter().position(|&x| x == jm).unwrap();
                let base_key = packed[row] & clear_mask;
                let row_vec = &mut rows[row];
                for (lc, &jm2) in mids.iter().enumerate() {
                    let val = comb[(lr, lc)];
                    if val.abs() > 1e-15 {
                        let key2 = base_key | ((jm2 as u128) << shift);
                        if let Some(&col) = idx_map.get(&key2) {
                            row_vec.push((col, val));
                        }
                    }
                }
            }
        }
        SparseSectorOp { n: d, rows }
    }

    pub fn aklt_h0_sparse(&self, j: usize, cache_h0: &BondRecoupleCache) -> SparseSectorOp {
        let d = self.paths[&j].len();
        let mut acc: Vec<Vec<(usize, f64)>> = vec![Vec::new(); d];
        for b in 0..(self.n_sites - 1) {
            let op = self.bond_op_sparse(j, b, 0.0, 0.0, 2.0, cache_h0);
            for (acc_r, op_r) in acc.iter_mut().zip(op.rows.iter()) {
                acc_r.extend_from_slice(op_r);
            }
        }
        let rows = acc
            .into_iter()
            .map(|mut row| {
                row.sort_unstable_by_key(|&(c, _)| c);
                let mut merged: Vec<(usize, f64)> = Vec::with_capacity(row.len());
                for (c, v) in row {
                    if let Some(last) = merged.last_mut() {
                        if last.0 == c {
                            last.1 += v;
                            continue;
                        }
                    }
                    merged.push((c, v));
                }
                merged.retain(|&(_, v)| v.abs() > 1e-15);
                merged
            })
            .collect();
        SparseSectorOp { n: d, rows }
    }
}

/// Deterministic double-pass reorthogonalized Lanczos for the lowest eigenpair.
pub fn lanczos_ground_sparse(op: &SparseSectorOp, max_steps: usize) -> (f64, Vec<f64>) {
    let n = op.n;
    if n == 1 {
        let e = op.rows[0].first().map_or(0.0, |&(_, v)| v);
        return (e, vec![1.0]);
    }
    let m = max_steps.min(n);
    let mut qs: Vec<Vec<f64>> = Vec::with_capacity(m);
    let phi_step = 0.5 * (1.0 + 5.0f64.sqrt());
    let mut v0: Vec<f64> = (0..n)
        .map(|i| ((i as f64) * phi_step).sin() + 0.41 * (((i * 11 + 5) as f64).cos()))
        .collect();
    let n0 = dot(&v0, &v0).sqrt();
    for x in &mut v0 {
        *x /= n0;
    }
    qs.push(v0);
    let mut alphas = Vec::with_capacity(m);
    let mut betas = Vec::with_capacity(m);
    for j in 0..m {
        let mut w = op.matvec(&qs[j]);
        if j > 0 {
            let bp = betas[j - 1];
            for i in 0..n {
                w[i] -= bp * qs[j - 1][i];
            }
        }
        let a = dot(&w, &qs[j]);
        alphas.push(a);
        for i in 0..n {
            w[i] -= a * qs[j][i];
        }
        for _ in 0..2 {
            for q in &qs {
                let d = dot(&w, q);
                for i in 0..n {
                    w[i] -= d * q[i];
                }
            }
        }
        let b = dot(&w, &w).sqrt();
        if j + 1 < m {
            if b < 1e-13 {
                break;
            }
            betas.push(b);
            for x in &mut w {
                *x /= b;
            }
            qs.push(w);
        }
    }
    let k = alphas.len();
    let mut tm = DMatrix::<f64>::zeros(k, k);
    for i in 0..k {
        tm[(i, i)] = alphas[i];
        if i + 1 < k {
            tm[(i, i + 1)] = betas[i];
            tm[(i + 1, i)] = betas[i];
        }
    }
    let (evs, vecs) = eigh_matrix(&tm);
    let mut psi = vec![0.0f64; n];
    for r in 0..k {
        let c = vecs[(r, 0)];
        for i in 0..n {
            psi[i] += c * qs[r][i];
        }
    }
    let nrm = dot(&psi, &psi).sqrt();
    for x in &mut psi {
        *x /= nrm;
    }
    (evs[0], psi)
}

/// Finds and residual-verifies the unique zero-energy AKLT ground vector in sector `J <= 1`.
pub fn ground_state_verified(h0: &SparseSectorOp) -> Vec<f64> {
    for &steps in &[95usize, 110, 80, 130, 65] {
        let (e0, psi) = lanczos_ground_sparse(h0, steps);
        let hpsi = h0.matvec(&psi);
        let res = dot(&hpsi, &hpsi).sqrt();
        if e0.abs() < 1e-10 && res < 1e-10 {
            return psi;
        }
    }
    panic!(
        "Failed to find verified zero-energy AKLT ground state (dim={})",
        h0.n
    );
}

/// Deterministic projected conjugate gradient on the excited subspace orthogonal to `psi0`.
pub fn cg_projected_sparse(
    op: &SparseSectorOp,
    rhs: &[f64],
    psi0: &[f64],
    tol: f64,
    max_iter: usize,
) -> Vec<f64> {
    let n = op.n;
    let proj = |v: &mut [f64]| {
        let ov = dot(psi0, v);
        for i in 0..n {
            v[i] -= ov * psi0[i];
        }
    };
    let mut x = vec![0.0f64; n];
    let mut r = rhs.to_vec();
    proj(&mut r);
    let mut p = r.clone();
    let mut rs = dot(&r, &r);
    let rhs_n = rs.sqrt().max(1e-15);
    for _ in 0..max_iter {
        if rs.sqrt() <= tol * rhs_n {
            break;
        }
        let mut ap = op.matvec(&p);
        proj(&mut ap);
        let pap = dot(&p, &ap);
        if pap <= 1e-34 {
            break;
        }
        let alpha = rs / pap;
        for i in 0..n {
            x[i] += alpha * p[i];
            r[i] -= alpha * ap[i];
        }
        proj(&mut r);
        let rs_new = dot(&r, &r);
        let beta = rs_new / rs;
        for i in 0..n {
            p[i] = r[i] + beta * p[i];
        }
        rs = rs_new;
    }
    proj(&mut x);
    x
}

/// Exact operator norm of a low-rank operator `M = sum_a |u_a><v_a|` via Gram reduction.
pub fn low_rank_op_norm(us: &[Vec<f64>], vs: &[Vec<f64>]) -> f64 {
    let r = us.len();
    assert_eq!(r, vs.len());
    if r == 0 {
        return 0.0;
    }
    let mut gu = DMatrix::<f64>::zeros(r, r);
    let mut gv = DMatrix::<f64>::zeros(r, r);
    for i in 0..r {
        for j in i..r {
            let uij = dot(&us[i], &us[j]);
            let vij = dot(&vs[i], &vs[j]);
            gu[(i, j)] = uij;
            gu[(j, i)] = uij;
            gv[(i, j)] = vij;
            gv[(j, i)] = vij;
        }
    }
    let (uevs, uvecs) = eigh_matrix(&gu);
    let mut a = DMatrix::<f64>::zeros(r, r);
    for k in 0..r {
        let s = uevs[k].max(0.0).sqrt();
        for i in 0..r {
            a[(k, i)] = s * uvecs[(i, k)];
        }
    }
    let m = &a * &gv * a.transpose();
    let sym = (&m + m.transpose()) * 0.5;
    let (mevs, _) = eigh_matrix(&sym);
    mevs.last().copied().unwrap_or(0.0).max(0.0).sqrt()
}

/// Log-barrier Newton block SDP solver (`min c^T y` subject to `F0_b + sum y_k F_{b,k} >= 0`).
#[derive(Debug, Clone)]
pub struct SdpSolution {
    pub y: Vec<f64>,
    pub objective: f64,
    pub min_eig: f64,
    pub outer_iters: usize,
    pub newton_iters: usize,
    pub duality_gap: f64,
}

fn eval_blocks(y: &[f64], f0: &[DMatrix<f64>], f_mats: &[Vec<DMatrix<f64>>]) -> Vec<DMatrix<f64>> {
    let mut s_list = Vec::with_capacity(f0.len());
    for b in 0..f0.len() {
        let mut s = f0[b].clone();
        for (k, &yk) in y.iter().enumerate() {
            if yk != 0.0 {
                mat_axpy(&mut s, yk, &f_mats[b][k]);
            }
        }
        let d = s.nrows();
        for r in 0..d {
            for c in (r + 1)..d {
                let avg = 0.5 * (s[(r, c)] + s[(c, r)]);
                s[(r, c)] = avg;
                s[(c, r)] = avg;
            }
        }
        s_list.push(s);
    }
    s_list
}

fn min_eig_blocks(s_list: &[DMatrix<f64>]) -> f64 {
    let mut best = f64::INFINITY;
    for s in s_list {
        let (evs, _) = eigh_matrix(s);
        if let Some(&first) = evs.first() {
            best = best.min(first);
        }
    }
    best
}

fn barrier_eval(
    y: &[f64],
    t_cur: f64,
    c: &[f64],
    f0: &[DMatrix<f64>],
    f_mats: &[Vec<DMatrix<f64>>],
) -> Option<BarrierEvalResult> {
    let s_list = eval_blocks(y, f0, f_mats);
    let mut logdet = 0.0;
    let mut chols = Vec::with_capacity(s_list.len());
    for s in &s_list {
        let chol = Cholesky::new(s.clone())?;
        let l = chol.l();
        for i in 0..l.nrows() {
            let diag = l[(i, i)];
            if diag <= 0.0 || !diag.is_finite() {
                return None;
            }
            logdet += 2.0 * diag.ln();
        }
        chols.push(l);
    }
    let lin: f64 = c.iter().zip(y.iter()).map(|(ci, yi)| ci * yi).sum();
    Some((t_cur * lin - logdet, s_list, chols))
}

#[allow(clippy::too_many_arguments)]
fn barrier_solve(
    c: &[f64],
    f0: &[DMatrix<f64>],
    f_mats: &[Vec<DMatrix<f64>>],
    y0: &[f64],
    tol: f64,
    max_outer: usize,
    max_newton: usize,
    stop_obj: Option<f64>,
) -> SdpSolution {
    let m = c.len();
    let n_blocks = f0.len();
    let dims: Vec<usize> = f0.iter().map(|mat| mat.nrows()).collect();
    let total_d: usize = dims.iter().sum();
    let total_d2: usize = dims.iter().map(|&d| d * d).sum();

    let mut y = y0.to_vec();
    let mut t = 1.0f64;
    let mu = 5.0f64;

    let (mut val, mut s_list, mut chols) =
        barrier_eval(&y, t, c, f0, f_mats).expect("Initial SDP point y0 is not strictly feasible");

    let mut outer_iters = 0usize;
    let mut total_newton = 0usize;

    for outer in 0..max_outer {
        outer_iters = outer + 1;
        for _it in 0..max_newton {
            total_newton += 1;

            let mut grad = DVector::<f64>::zeros(m);
            for k in 0..m {
                grad[k] = t * c[k];
            }
            let mut w_mat = DMatrix::<f64>::zeros(m, total_d2);
            let mut offset = 0usize;

            for b in 0..n_blocks {
                let d = dims[b];
                let l = &chols[b];
                let eye = DMatrix::<f64>::identity(d, d);
                let l_inv = l
                    .solve_lower_triangular(&eye)
                    .expect("Cholesky factor L must be invertible");
                let l_inv_t = l_inv.transpose();

                for k in 0..m {
                    let w = &l_inv * &f_mats[b][k] * &l_inv_t;
                    let mut tr = 0.0;
                    for i in 0..d {
                        tr += w[(i, i)];
                    }
                    grad[k] -= tr;
                    for r in 0..d {
                        for col in 0..d {
                            w_mat[(k, offset + r * d + col)] = w[(r, col)];
                        }
                    }
                }
                offset += d * d;
            }

            let hess = &w_mat * w_mat.transpose();
            let mut max_diag = 1.0f64;
            for i in 0..m {
                max_diag = max_diag.max(hess[(i, i)].abs());
            }
            let mut reg = 1e-12 * max_diag;
            let neg_grad = -&grad;
            let mut dy_opt: Option<DVector<f64>> = None;
            for _attempt in 0..8 {
                let mut h_reg = hess.clone();
                for i in 0..m {
                    h_reg[(i, i)] += reg;
                }
                if let Some(ch) = Cholesky::new(h_reg) {
                    dy_opt = Some(ch.solve(&neg_grad));
                    break;
                }
                reg *= 100.0;
            }
            let mut dy = dy_opt.unwrap_or_else(|| {
                let mut h_reg = hess.clone();
                for i in 0..m {
                    h_reg[(i, i)] += 1e-7 * max_diag;
                }
                h_reg
                    .lu()
                    .solve(&neg_grad)
                    .unwrap_or_else(|| -&grad / grad.norm().max(1.0))
            });

            let mut lam2 = -grad.dot(&dy);
            if lam2 < 0.0 {
                let gn = grad.norm().max(1.0);
                dy = -&grad / gn;
                lam2 = grad.dot(&(-&dy));
            }
            if lam2 <= 1e-10 {
                break;
            }

            let mut alpha = 1.0f64;
            let cur_val = val;
            let slope = grad.dot(&dy);
            let mut accepted = false;
            let mut y_cand = vec![0.0f64; m];
            for _ls in 0..50 {
                for k in 0..m {
                    y_cand[k] = y[k] + alpha * dy[k];
                }
                if let Some((val_new, s_new, chols_new)) = barrier_eval(&y_cand, t, c, f0, f_mats) {
                    if val_new <= cur_val + 0.01 * alpha * slope {
                        y.copy_from_slice(&y_cand);
                        val = val_new;
                        s_list = s_new;
                        chols = chols_new;
                        accepted = true;
                        break;
                    }
                }
                alpha *= 0.5;
            }
            if !accepted {
                break;
            }

            if let Some(stop) = stop_obj {
                let cur_obj: f64 = c.iter().zip(y.iter()).map(|(ci, yi)| ci * yi).sum();
                if cur_obj < stop {
                    let me = min_eig_blocks(&s_list);
                    return SdpSolution {
                        y,
                        objective: cur_obj,
                        min_eig: me,
                        outer_iters,
                        newton_iters: total_newton,
                        duality_gap: (total_d as f64) / t,
                    };
                }
            }
        }

        let gap = (total_d as f64) / t;
        let obj: f64 = c.iter().zip(y.iter()).map(|(ci, yi)| ci * yi).sum();
        if let Some(stop) = stop_obj {
            if obj < stop {
                break;
            }
        }
        if gap < tol {
            break;
        }
        t *= mu;
        if let Some((v_new, s_new, c_new)) = barrier_eval(&y, t, c, f0, f_mats) {
            val = v_new;
            s_list = s_new;
            chols = c_new;
        } else {
            break;
        }
    }

    let obj: f64 = c.iter().zip(y.iter()).map(|(ci, yi)| ci * yi).sum();
    let me = min_eig_blocks(&s_list);
    SdpSolution {
        y,
        objective: obj,
        min_eig: me,
        outer_iters,
        newton_iters: total_newton,
        duality_gap: (total_d as f64) / t,
    }
}

pub fn solve_block_sdp(
    c: &[f64],
    f0: &[DMatrix<f64>],
    f_mats: &[Vec<DMatrix<f64>>],
    y0: Option<&[f64]>,
    tol: f64,
    max_outer: usize,
) -> SdpSolution {
    let m = c.len();
    let mut y = match y0 {
        Some(init) => init.to_vec(),
        None => vec![0.0f64; m],
    };
    let s_list = eval_blocks(&y, f0, f_mats);
    let me = min_eig_blocks(&s_list);
    if me <= 1e-10 {
        let s0 = (1.0f64).max(-me + 1.0);
        let mut c_p1 = vec![0.0f64; m + 1];
        c_p1[m] = 1.0;
        let mut f_p1: Vec<Vec<DMatrix<f64>>> = Vec::with_capacity(f0.len());
        for b in 0..f0.len() {
            let mut fb = f_mats[b].clone();
            let d = f0[b].nrows();
            fb.push(DMatrix::<f64>::identity(d, d));
            f_p1.push(fb);
        }
        let mut y_aug0 = y.clone();
        y_aug0.push(s0);
        let sol1 = barrier_solve(&c_p1, f0, &f_p1, &y_aug0, 1e-7, 25, 25, Some(-1e-3));
        y = sol1.y[..m].to_vec();
        let me1 = min_eig_blocks(&eval_blocks(&y, f0, f_mats));
        assert!(me1 > 0.0, "SDP Phase I failed: min_eig={me1:.3e}");
    }
    barrier_solve(c, f0, f_mats, &y, tol, max_outer, 30, None)
}

/// Exact arbitrary-precision `BigRational` `LDL^T` positive-definiteness verifier.
pub fn exact_rational_ldlt_pd(n: usize, mat: &[Vec<BigRational>]) -> Result<f64, usize> {
    let mut l = vec![vec![BigRational::zero(); n]; n];
    let mut d = vec![BigRational::zero(); n];
    for j in 0..n {
        let mut sum = mat[j][j].clone();
        for k in 0..j {
            sum -= &l[j][k] * &l[j][k] * &d[k];
        }
        if !sum.is_positive() {
            return Err(j);
        }
        d[j] = sum;
        l[j][j] = BigRational::one();
        for i in (j + 1)..n {
            let mut s = mat[i][j].clone();
            for k in 0..j {
                s -= &l[i][k] * &l[j][k] * &d[k];
            }
            l[i][j] = s / &d[j];
        }
    }
    let mut min_piv = f64::INFINITY;
    for dj in &d {
        let num = dj.numer().to_string().parse::<f64>().unwrap_or(0.0);
        let den = dj.denom().to_string().parse::<f64>().unwrap_or(1.0);
        min_piv = min_piv.min(num / den);
    }
    Ok(min_piv)
}

/// Quantizes a symmetric floating-point matrix to an exact rational matrix subtracting
/// `diag_shift_num / scale` on the diagonal to bound rounding error outward (Gershgorin).
pub fn rational_sym_matrix(
    mat: &DMatrix<f64>,
    scale: i64,
    diag_shift_num: i64,
) -> Vec<Vec<BigRational>> {
    let n = mat.nrows();
    let den = BigInt::from(scale);
    let mut out = vec![vec![BigRational::zero(); n]; n];
    for r in 0..n {
        for c in r..n {
            let avg = 0.5 * (mat[(r, c)] + mat[(c, r)]);
            let num_i = (avg * (scale as f64)).round() as i64;
            let adj = if r == c {
                num_i - diag_shift_num
            } else {
                num_i
            };
            let q = BigRational::new(BigInt::from(adj), den.clone());
            out[r][c] = q.clone();
            out[c][r] = q;
        }
    }
    out
}
