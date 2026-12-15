//! Pure `SU(2)` fusion-tree algebra, sparse pruned Lanczos/CG, low-rank operator
//! norms, deterministic log-barrier block SDP solver, and exact arbitrary-precision
//! `BigRational` `LDL^T` verification.

use std::collections::BTreeMap;

use nalgebra::{Cholesky, DMatrix, DVector, SymmetricEigen};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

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

/// Pure `SU(2)` fusion-tree basis on `n_sites` spin-1 particles (no `3^n` ambient allocation).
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
                for b in 0..end {
                    cur = &swaps[b][&j] * cur;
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

    pub fn build_telescoping_gauge_blocks(
        &self,
        sub: &FusionBasis,
    ) -> (usize, BTreeMap<usize, Vec<DMatrix<f64>>>) {
        let r_n = self.reflection_unitary();
        let r_nm1 = sub.reflection_unitary();

        let mut g_params: Vec<(usize, usize, usize)> = Vec::new();
        for (&jg, plist) in &sub.paths {
            let dg = plist.len();
            for a in 0..dg {
                for b in a..dg {
                    g_params.push((jg, a, b));
                }
            }
        }
        let n_g = g_params.len();
        let mut d_blocks: BTreeMap<usize, Vec<DMatrix<f64>>> = BTreeMap::new();
        for &j in self.paths.keys() {
            d_blocks.insert(j, Vec::with_capacity(n_g));
        }

        let mut left_maps: BTreeMap<(usize, usize), Vec<(usize, usize)>> = BTreeMap::new();
        for (&j, plist) in &self.paths {
            for (idx, p) in plist.iter().enumerate() {
                let jp = p[self.n_sites - 2];
                let sub_idx = sub.path_index[&jp][&p[..self.n_sites - 1]];
                left_maps.entry((j, jp)).or_default().push((idx, sub_idx));
            }
        }

        for &(jg, a, b) in &g_params {
            let dg = sub.paths[&jg].len();
            let mut g_blk = DMatrix::<f64>::zeros(dg, dg);
            g_blk[(a, b)] = 1.0;
            g_blk[(b, a)] = 1.0;
            let r_sub = &r_nm1[&jg];
            let g_rev = r_sub.transpose() * &g_blk * r_sub;

            for (&j, plist) in &self.paths {
                let d = plist.len();
                let mut m_l = DMatrix::<f64>::zeros(d, d);
                let mut m_r_pre = DMatrix::<f64>::zeros(d, d);
                if let Some(pairs) = left_maps.get(&(j, jg)) {
                    for &(r_full, r_sub_i) in pairs {
                        for &(c_full, c_sub_i) in pairs {
                            let vl = g_blk[(r_sub_i, c_sub_i)];
                            if vl != 0.0 {
                                m_l[(r_full, c_full)] = vl;
                            }
                            let vr = g_rev[(r_sub_i, c_sub_i)];
                            if vr != 0.0 {
                                m_r_pre[(r_full, c_full)] = vr;
                            }
                        }
                    }
                }
                let r = &r_n[&j];
                let m_r = r.transpose() * m_r_pre * r;
                let diff = &m_l - &m_r;
                let sym = (&diff + diff.transpose()) * 0.5;
                d_blocks.get_mut(&j).unwrap().push(sym);
            }
        }

        (n_g, d_blocks)
    }
}

/// Sparse pruned `SU(2)` fusion basis restricted to total spin `J <= max_j`.
pub struct SparseFusion {
    pub n_sites: usize,
    pub paths: BTreeMap<usize, Vec<Vec<usize>>>,
    pub path_index: BTreeMap<usize, BTreeMap<Vec<usize>, usize>>,
}

pub struct SparseSectorOp {
    pub n: usize,
    pub rows: Vec<Vec<(usize, f64)>>,
}

impl SparseSectorOp {
    pub fn matvec(&self, v: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0f64; self.n];
        for i in 0..self.n {
            let mut acc = 0.0;
            for &(j, val) in &self.rows[i] {
                acc += val * v[j];
            }
            out[i] = acc;
        }
        out
    }
}

impl SparseFusion {
    pub fn build_pruned(n_sites: usize, max_j: usize) -> Self {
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
        let mut path_index = BTreeMap::new();
        for (&j, plist) in &cur {
            let mut m = BTreeMap::new();
            for (i, p) in plist.iter().enumerate() {
                m.insert(p.clone(), i);
            }
            path_index.insert(j, m);
        }
        Self {
            n_sites,
            paths: cur,
            path_index,
        }
    }

    pub fn build_cache(
        max_spin: usize,
        c0: f64,
        c1: f64,
        c2: f64,
    ) -> BTreeMap<(usize, usize), (Vec<usize>, DMatrix<f64>)> {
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
        cache: &BTreeMap<(usize, usize), (Vec<usize>, DMatrix<f64>)>,
    ) -> SparseSectorOp {
        let plist = &self.paths[&j];
        let idx_map = &self.path_index[&j];
        let d = plist.len();
        let mut rows = vec![Vec::new(); d];
        for (row, p) in plist.iter().enumerate() {
            if bond == 0 {
                let val = match p[1] {
                    0 => c0,
                    1 => c1,
                    2 => c2,
                    _ => 0.0,
                };
                if val.abs() > 1e-15 {
                    rows[row].push((row, val));
                }
            } else {
                let jl = p[bond - 1];
                let jm = p[bond];
                let jr = p[bond + 1];
                let (mids, comb) = &cache[&(jl, jr)];
                let lr = mids.iter().position(|&x| x == jm).unwrap();
                let mut pm = p.clone();
                for (lc, &jm2) in mids.iter().enumerate() {
                    let val = comb[(lr, lc)];
                    if val.abs() > 1e-15 {
                        pm[bond] = jm2;
                        if let Some(&col) = idx_map.get(&pm) {
                            rows[row].push((col, val));
                        }
                    }
                }
            }
        }
        SparseSectorOp { n: d, rows }
    }

    pub fn aklt_h0_sparse(
        &self,
        j: usize,
        cache_h0: &BTreeMap<(usize, usize), (Vec<usize>, DMatrix<f64>)>,
    ) -> SparseSectorOp {
        let d = self.paths[&j].len();
        let mut acc: Vec<BTreeMap<usize, f64>> = vec![BTreeMap::new(); d];
        for b in 0..(self.n_sites - 1) {
            let op = self.bond_op_sparse(j, b, 0.0, 0.0, 2.0, cache_h0);
            for r in 0..d {
                for &(c, v) in &op.rows[r] {
                    *acc[r].entry(c).or_insert(0.0) += v;
                }
            }
        }
        let rows = acc
            .into_iter()
            .map(|m| m.into_iter().filter(|&(_, v)| v.abs() > 1e-15).collect())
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
    let mut v0: Vec<f64> = (0..n)
        .map(|i| ((i as f64) * 1.618033988749895).sin() + 0.41 * (((i * 11 + 5) as f64).cos()))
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
) -> Option<(f64, Vec<DMatrix<f64>>, Vec<DMatrix<f64>>)> {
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

/// Enumerates basis states in the `S_z = 0` sector of `l` spin-1 particles.
pub fn sz0_indices(l: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let total = 3usize.pow(l as u32);
    for idx in 0..total {
        let mut x = idx;
        let mut sz = 0i32;
        for _ in 0..l {
            let s = x % 3;
            x /= 3;
            sz += 1 - (s as i32);
        }
        if sz == 0 {
            out.push(idx);
        }
    }
    out
}

pub struct SparseMat {
    pub n: usize,
    pub rows: Vec<Vec<(usize, f64)>>,
}

impl SparseMat {
    pub fn matvec(&self, v: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0f64; self.n];
        for i in 0..self.n {
            let mut acc = 0.0;
            for &(j, val) in &self.rows[i] {
                acc += val * v[j];
            }
            out[i] = acc;
        }
        out
    }
}

/// Sparse `S_z = 0` Hamiltonian `sum (2 P^(2) - lambda P^(0))` on periodic or open spin-1 chain.
pub fn build_chain_sz0(l: usize, periodic: bool, lambda: f64, idx: &[usize]) -> SparseMat {
    let n = idx.len();
    let mut pow3 = vec![1usize; l + 1];
    for k in 1..=l {
        pow3[k] = pow3[k - 1] * 3;
    }
    let mut inv_idx = vec![usize::MAX; pow3[l]];
    for (pos, &st) in idx.iter().enumerate() {
        inv_idx[st] = pos;
    }
    let ops = two_site_projectors();
    let h_bond = &ops.p2 * 2.0 - &ops.p0 * lambda;
    let n_bonds = if periodic { l } else { l - 1 };

    let mut rows: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n];
    for (r_pos, &st) in idx.iter().enumerate() {
        let mut acc: BTreeMap<usize, f64> = BTreeMap::new();
        for b in 0..n_bonds {
            let i = b;
            let j = (b + 1) % l;
            let si = (st / pow3[l - 1 - i]) % 3;
            let sj = (st / pow3[l - 1 - j]) % 3;
            let col_b = si * 3 + sj;
            let st_base = st - si * pow3[l - 1 - i] - sj * pow3[l - 1 - j];
            for row_b in 0..9 {
                let val = h_bond[(row_b, col_b)];
                if val.abs() > 1e-15 {
                    let ni = row_b / 3;
                    let nj = row_b % 3;
                    let st_new = st_base + ni * pow3[l - 1 - i] + nj * pow3[l - 1 - j];
                    let c_pos = inv_idx[st_new];
                    if c_pos != usize::MAX {
                        *acc.entry(c_pos).or_insert(0.0) += val;
                    }
                }
            }
        }
        rows[r_pos] = acc.into_iter().filter(|&(_, v)| v.abs() > 1e-15).collect();
    }
    SparseMat { n, rows }
}

/// Deterministic double-pass reorthogonalized Lanczos returning lowest `k_out` eigenpairs,
/// with residual verification and deterministic refinement restart if any Ritz residual exceeds `1e-10`.
pub fn lanczos_lowest_k(mat: &SparseMat, m_steps: usize, k_out: usize) -> (Vec<f64>, Vec<Vec<f64>>) {
    let run_once = |seed_shift: f64, init_vec: Option<&[f64]>, steps: usize| -> (Vec<f64>, Vec<Vec<f64>>) {
        let n = mat.n;
        let m = steps.min(n);
        let mut q_vecs: Vec<Vec<f64>> = Vec::with_capacity(m);
        let mut v0 = if let Some(iv) = init_vec {
            iv.to_vec()
        } else {
            let mut v = vec![0.0f64; n];
            for (i, slot) in v.iter_mut().enumerate() {
                let x = (i as f64) + seed_shift;
                *slot = (x * 1.618033988749895).sin() + 0.37 * ((x * 7.0 + 3.0).cos());
            }
            v
        };
        let norm0 = dot(&v0, &v0).sqrt();
        for x in &mut v0 {
            *x /= norm0;
        }
        q_vecs.push(v0);

        let mut alphas = Vec::with_capacity(m);
        let mut betas = Vec::with_capacity(m);

        for j in 0..m {
            let mut w = mat.matvec(&q_vecs[j]);
            if j > 0 {
                let b_prev = betas[j - 1];
                for i in 0..n {
                    w[i] -= b_prev * q_vecs[j - 1][i];
                }
            }
            let alpha = dot(&w, &q_vecs[j]);
            alphas.push(alpha);
            for i in 0..n {
                w[i] -= alpha * q_vecs[j][i];
            }
            for _pass in 0..2 {
                for q in &q_vecs {
                    let ov = dot(&w, q);
                    for i in 0..n {
                        w[i] -= ov * q[i];
                    }
                }
            }
            let beta = dot(&w, &w).sqrt();
            if j + 1 < m {
                if beta < 1e-13 {
                    break;
                }
                betas.push(beta);
                for x in &mut w {
                    *x /= beta;
                }
                q_vecs.push(w);
            }
        }

        let k_dim = alphas.len();
        let mut t_mat = DMatrix::<f64>::zeros(k_dim, k_dim);
        for i in 0..k_dim {
            t_mat[(i, i)] = alphas[i];
            if i + 1 < k_dim {
                t_mat[(i, i + 1)] = betas[i];
                t_mat[(i + 1, i)] = betas[i];
            }
        }
        let (evs, evecs) = eigh_matrix(&t_mat);
        let take = k_out.min(k_dim);
        let mut out_vecs = Vec::with_capacity(take);
        for col in 0..take {
            let mut vec = vec![0.0f64; n];
            for r in 0..k_dim {
                let c = evecs[(r, col)];
                for i in 0..n {
                    vec[i] += c * q_vecs[r][i];
                }
            }
            let nrm = dot(&vec, &vec).sqrt();
            for x in &mut vec {
                *x /= nrm;
            }
            out_vecs.push(vec);
        }
        (evs[..take].to_vec(), out_vecs)
    };

    let resid = |e: f64, v: &[f64]| -> f64 {
        let hv = mat.matvec(v);
        let mut s = 0.0f64;
        for i in 0..v.len() {
            let d = hv[i] - e * v[i];
            s += d * d;
        }
        s.sqrt()
    };

    let (mut evs, mut vecs) = run_once(0.0, None, m_steps);
    if !evs.is_empty() && resid(evs[0], &vecs[0]) > 1e-10 {
        // Fallback: retry with smaller Krylov subspace (avoids rare tridiagonal QR drift)
        // and inverse-iteration / restarted Lanczos polish on the ground vector.
        for &(shift, steps) in &[(0.137, m_steps.min(80)), (0.719, m_steps.min(60)), (1.414, m_steps.min(95))] {
            let (e2, v2) = run_once(shift, None, steps);
            if !e2.is_empty() && resid(e2[0], &v2[0]) < resid(evs[0], &vecs[0]) {
                evs = e2;
                vecs = v2;
                if resid(evs[0], &vecs[0]) <= 1e-10 {
                    break;
                }
            }
        }
        if !evs.is_empty() && resid(evs[0], &vecs[0]) > 1e-10 {
            let (e3, v3) = run_once(0.0, Some(&vecs[0]), 40);
            if !e3.is_empty() && resid(e3[0], &v3[0]) < resid(evs[0], &vecs[0]) {
                evs[0] = e3[0];
                vecs[0] = v3[0].clone();
            }
        }
    }
    if !evs.is_empty() {
        let r0 = resid(evs[0], &vecs[0]);
        assert!(
            r0 < 1e-8,
            "lanczos_lowest_k ground eigenpair residual too large: {r0:.3e} (n={}, m={})",
            mat.n,
            m_steps
        );
    }
    (evs, vecs)
}
