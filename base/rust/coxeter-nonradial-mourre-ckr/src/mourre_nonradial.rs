#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillar 1: Full non-radial Mourre positive-commutator analysis on `T_d` (`d = 24`, `d = 4`)
//! via the Allard-Froese orthogonal branch decomposition with 1-shifted zero-defect conjugate
//! `B_1`, plus exact non-radial shell-height and Busemann-horosphere commutator audits on
//! unlumped balls `B_1` (`25` sites) and `B_2` (`481` sites) of `W(Γ_{24})`.

use std::collections::HashMap;

use nalgebra::DMatrix;
use serde::Serialize;

/// Canonical 24 `D_4` roots matching `Work.Base.D4.root24` in exact index order.
pub const D4_ROOTS_24: [[i64; 4]; 24] = [
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [-1, 1, 0, 0],
    [-1, -1, 0, 0],
    [1, 0, 1, 0],
    [1, 0, -1, 0],
    [-1, 0, 1, 0],
    [-1, 0, -1, 0],
    [1, 0, 0, 1],
    [1, 0, 0, -1],
    [-1, 0, 0, 1],
    [-1, 0, 0, -1],
    [0, 1, 1, 0],
    [0, 1, -1, 0],
    [0, -1, 1, 0],
    [0, -1, -1, 0],
    [0, 1, 0, 1],
    [0, 1, 0, -1],
    [0, -1, 0, 1],
    [0, -1, 0, -1],
    [0, 0, 1, 1],
    [0, 0, 1, -1],
    [0, 0, -1, 1],
    [0, 0, -1, -1],
];

/// Exact Minkowski pairing `⟨x, y⟩_η = -x_0 y_0 + ∑_{μ=1}^4 x_μ y_μ` on `ℤ^5`.
#[inline]
pub fn minkowski_dot(x: [i64; 5], y: [i64; 5]) -> i64 {
    -x[0] * y[0] + x[1] * y[1] + x[2] * y[2] + x[3] * y[3] + x[4] * y[4]
}

/// Exact Minkowski facet reflection `F_a(v) = v - 2 ⟨v, m_a⟩_η m_a` for `m_a = (1, r_a)`.
#[inline]
pub fn reflect_facet(a: usize, v: [i64; 5]) -> [i64; 5] {
    let r = D4_ROOTS_24[a];
    let m = [1, r[0], r[1], r[2], r[3]];
    let d = minkowski_dot(v, m);
    [
        v[0] - 2 * d * m[0],
        v[1] - 2 * d * m[1],
        v[2] - 2 * d * m[2],
        v[3] - 2 * d * m[3],
        v[4] - 2 * d * m[4],
    ]
}

/// Unlumped finite ball `B_R` of the hyperbolic Coxeter group `W(Γ_{24})`.
pub struct CoxeterBall {
    pub radius: usize,
    pub centers: Vec<[i64; 5]>,
    pub depths: Vec<usize>,
    pub adj_list: Vec<Vec<(usize, usize)>>, // (neighbor_index, facet_index)
}

impl CoxeterBall {
    pub fn build(radius: usize) -> Self {
        let origin = [1i64, 0, 0, 0, 0];
        let mut index_of: HashMap<[i64; 5], usize> = HashMap::new();
        let mut centers = Vec::new();
        let mut depths = Vec::new();

        index_of.insert(origin, 0);
        centers.push(origin);
        depths.push(0);

        let mut head = 0usize;
        while head < centers.len() {
            let d = depths[head];
            if d < radius {
                let v = centers[head];
                for a in 0..24 {
                    let nb = reflect_facet(a, v);
                    if let std::collections::hash_map::Entry::Vacant(e) = index_of.entry(nb) {
                        let id = centers.len();
                        e.insert(id);
                        centers.push(nb);
                        depths.push(d + 1);
                    }
                }
            }
            head += 1;
        }

        let n = centers.len();
        let mut adj_list = vec![Vec::new(); n];
        for u in 0..n {
            let v = centers[u];
            for a in 0..24 {
                let nb = reflect_facet(a, v);
                if let Some(&w) = index_of.get(&nb) {
                    adj_list[u].push((w, a));
                }
            }
        }

        Self {
            radius,
            centers,
            depths,
            adj_list,
        }
    }

    /// Full symmetric adjacency matrix `A` on `B_R`.
    pub fn adjacency_matrix(&self) -> DMatrix<f64> {
        let n = self.centers.len();
        let mut a = DMatrix::zeros(n, n);
        for (u, nbs) in self.adj_list.iter().enumerate() {
            for &(w, _) in nbs {
                a[(u, w)] = 1.0;
            }
        }
        a
    }
}

/// Unlumped finite ball `B_R(T_d)` of the `d`-regular tree `T_d`.
pub struct TreeBall {
    pub degree: usize,
    pub radius: usize,
    pub depths: Vec<usize>,
    pub parent: Vec<Option<usize>>,
    pub children: Vec<Vec<usize>>,
}

impl TreeBall {
    pub fn build(degree: usize, radius: usize) -> Self {
        let mut depths = vec![0usize];
        let mut parent = vec![None];
        let mut children = vec![Vec::new()];

        let mut head = 0usize;
        while head < depths.len() {
            let d = depths[head];
            if d < radius {
                let branch = if head == 0 { degree } else { degree - 1 };
                for _ in 0..branch {
                    let child_id = depths.len();
                    depths.push(d + 1);
                    parent.push(Some(head));
                    children.push(Vec::new());
                    children[head].push(child_id);
                }
            }
            head += 1;
        }

        Self {
            degree,
            radius,
            depths,
            parent,
            children,
        }
    }

    pub fn adjacency_matrix(&self) -> DMatrix<f64> {
        let n = self.depths.len();
        let mut a = DMatrix::zeros(n, n);
        for (u, kids) in self.children.iter().enumerate() {
            for &v in kids {
                a[(u, v)] = 1.0;
                a[(v, u)] = 1.0;
            }
        }
        a
    }

    /// Deterministic Helmert orthonormal vectors orthogonal to `(1, ..., 1) / sqrt(m)` in `ℝ^m`.
    fn helmert_orthogonal(m: usize) -> Vec<Vec<f64>> {
        let mut basis = Vec::with_capacity(m.saturating_sub(1));
        for k in 1..m {
            let mut v = vec![0.0; m];
            let norm = ((k * (k + 1)) as f64).sqrt();
            for item in v.iter_mut().take(k) {
                *item = 1.0 / norm;
            }
            v[k] = -(k as f64) / norm;
            basis.push(v);
        }
        basis
    }

    /// Collect all descendants of `root` at exact depth `offset` below `root`.
    fn descendants_at_offset(&self, root: usize, offset: usize) -> Vec<usize> {
        let mut layer = vec![root];
        for _ in 0..offset {
            let mut next = Vec::new();
            for u in layer {
                next.extend_from_slice(&self.children[u]);
            }
            layer = next;
        }
        layer
    }

    /// Constructs the exact Allard-Froese orthogonal branch decomposition `(Q, block_sizes)`
    /// where `Q^T Q = I_N` and `Q^T A Q` is block-diagonal with:
    /// - first block (`size = radius + 1`): radial Bethe Jacobi operator `b_0 = √d, b_n = √(d-1)`,
    /// - all remaining blocks: unperturbed half-line `H_{√(d-1)}` of length `radius - depth(v)`.
    pub fn allard_froese_basis(&self) -> (DMatrix<f64>, Vec<usize>) {
        let n = self.depths.len();
        let mut cols: Vec<Vec<f64>> = Vec::with_capacity(n);
        let mut block_sizes: Vec<usize> = Vec::new();

        // 1. Radial fiber (depths 0..=radius)
        block_sizes.push(self.radius + 1);
        for shell in 0..=self.radius {
            let verts: Vec<usize> = (0..n).filter(|&u| self.depths[u] == shell).collect();
            let inv_norm = 1.0 / (verts.len() as f64).sqrt();
            let mut col = vec![0.0; n];
            for u in verts {
                col[u] = inv_norm;
            }
            cols.push(col);
        }

        // 2. Non-radial branch fibers rooted at every vertex `v` with `depth(v) < radius`
        let q = (self.degree - 1) as f64;
        for v in 0..n {
            if self.depths[v] >= self.radius {
                continue;
            }
            let kids = &self.children[v];
            let m = kids.len();
            let helmert = Self::helmert_orthogonal(m);
            let fiber_len = self.radius - self.depths[v];
            for w in helmert {
                block_sizes.push(fiber_len);
                for offset in 0..fiber_len {
                    let scale = q.powf(-(offset as f64) / 2.0);
                    let mut col = vec![0.0; n];
                    for (j, &kid) in kids.iter().enumerate() {
                        let wj = w[j];
                        if wj == 0.0 {
                            continue;
                        }
                        for desc in self.descendants_at_offset(kid, offset) {
                            col[desc] = wj * scale;
                        }
                    }
                    cols.push(col);
                }
            }
        }

        assert_eq!(cols.len(), n, "Allard-Froese basis must exhaust B_R(T_d)");
        let mut q_mat = DMatrix::zeros(n, n);
        for (j, col) in cols.iter().enumerate() {
            for (i, &val) in col.iter().enumerate() {
                q_mat[(i, j)] = val;
            }
        }
        (q_mat, block_sizes)
    }
}

/// Exact 1-shifted discrete skew-symmetric Mourre conjugate matrix `B_1` on `N` half-line sites:
/// `(B_1)_{0, 1} = -3/2`, `(B_1)_{n+1, n} = n + 3/2`, `(B_1)_{n+1, n+2} = -(n + 5/2)`.
pub fn shifted_mourre_b1_matrix(n: usize) -> DMatrix<f64> {
    let mut b = DMatrix::zeros(n, n);
    for i in 0..n.saturating_sub(1) {
        let w = (i as f64) + 1.5;
        b[(i, i + 1)] = -w;
        b[(i + 1, i)] = w;
    }
    b
}

/// Free half-line Jacobi matrix `H_b` on `N` sites.
pub fn free_halfline_jacobi(n: usize, b: f64) -> DMatrix<f64> {
    let mut h = DMatrix::zeros(n, n);
    for i in 0..n.saturating_sub(1) {
        h[(i, i + 1)] = b;
        h[(i + 1, i)] = b;
    }
    h
}

/// Bethe-`d` radial Jacobi matrix on `N` sites (`b_0 = √d`, `b_n = √(d-1)` for `n ≥ 1`).
pub fn bethe_radial_jacobi(n: usize, d: usize) -> DMatrix<f64> {
    let mut h = DMatrix::zeros(n, n);
    let b0 = (d as f64).sqrt();
    let b = ((d - 1) as f64).sqrt();
    for i in 0..n.saturating_sub(1) {
        let val = if i == 0 { b0 } else { b };
        h[(i, i + 1)] = val;
        h[(i + 1, i)] = val;
    }
    h
}

#[derive(Debug, Clone, Serialize)]
pub struct NonRadialWindowRow {
    pub e_ratio: f64,
    pub e_max: f64,
    pub dim_ei: usize,
    pub analytic_floor_c0: f64,
    pub lambda_min_nonradial_zero_kleft: f64,
    pub lambda_min_radial_rank3_kleft: f64,
    pub margin_nonradial: f64,
    pub margin_radial: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TreeBranchAudit {
    pub degree: usize,
    pub radius: usize,
    pub total_vertices: usize,
    pub radial_dim: usize,
    pub nonradial_dim: usize,
    pub nonradial_branch_count: usize,
    pub nontrivial_branch_count: usize,
    pub nontrivial_nonradial_dim: usize,
    pub interior_entry_count: usize,
    pub basis_orthonormality_err: f64,
    pub block_diagonalization_err: f64,
    pub shell_commutator_identity_err: f64,
    pub shell_vertical_defect_op_norm: f64,
    pub shell_commutator_min_eig: f64,
    pub full_b1_interior_nonradial_defect_norm: Option<f64>,
    pub full_b1_nonradial_window_dim: usize,
    pub full_b1_nonradial_window_min_eig: Option<f64>,
    pub full_b1_nonradial_analytic_floor: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CoxeterNonRadialAudit {
    pub radius: usize,
    pub vertices: usize,
    pub shell_counts: Vec<usize>,
    pub horizontal_shell_edges: usize,
    pub four_cycle_shell2_vertices: usize,
    pub spectral_radius_ball: f64,
    pub shell_commutator_identity_err: f64,
    pub shell_dtd_min_eig: f64,
    pub shell_dtd_max_eig: f64,
    pub shell_vertical_defect_op_norm: f64,
    pub shell_commutator_min_eig: f64,
    pub shell_commutator_max_eig: f64,
    pub radial_projection_min_eig: f64,
    pub cusp_step_counts: [usize; 3],
    pub cusp_h0_busemann_commutator_frob: f64,
    pub busemann_h0_d_commutator_op_norm: f64,
    pub busemann_commutator_min_eig: f64,
    pub busemann_commutator_max_eig: f64,
    pub busemann_commutator_radial_min_eig: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct NonRadialMourreReport {
    pub tree_t24_b2: TreeBranchAudit,
    pub tree_t4_b5: TreeBranchAudit,
    pub t24_n60_nonradial_zero_defect_tail_op_norm: f64,
    pub t24_n60_radial_rank3_tail_op_norm: f64,
    pub t24_n60_windows: Vec<NonRadialWindowRow>,
    pub anti_tautology_perturbed_tail_op_norm: f64,
    pub anti_tautology_perturbed_min_eig: f64,
    pub coxeter_b1: CoxeterNonRadialAudit,
    pub coxeter_b2: CoxeterNonRadialAudit,
}

/// Computes symmetric operator norm `max |λ_i|` of a real symmetric matrix.
pub fn symmetric_op_norm(m: &DMatrix<f64>) -> f64 {
    let eig = m.clone().symmetric_eigen();
    eig.eigenvalues
        .iter()
        .map(|v| v.abs())
        .fold(0.0f64, f64::max)
}

/// Computes `(λ_min, λ_max)` of a real symmetric matrix.
pub fn symmetric_min_max(m: &DMatrix<f64>) -> (f64, f64) {
    let eig = m.clone().symmetric_eigen();
    let mut lo = f64::INFINITY;
    let mut hi = f64::NEG_INFINITY;
    for &v in eig.eigenvalues.iter() {
        if v < lo {
            lo = v;
        }
        if v > hi {
            hi = v;
        }
    }
    (lo, hi)
}

/// Non-tautological Mourre audit on a finite `N × N` half-line Jacobi operator `H` with `B_1`:
/// decomposes `D = [H, B_1] - (1/b_inf)(4 b_inf^2 I - H^2)` into:
/// - `K_left` supported strictly on `0 <= i, j < m_cut` (`m_cut = 0` for non-radial fibers!),
/// - `R_N` supported strictly on rows/cols `{N - 2, N - 1}` (right truncation wall),
/// - `K_tail` (un-subtracted bulk tail on `m_cut <= max(i, j) < N - 2`).
/// Returns `(||K_tail||_op, per-window (dim_EI, c0, lambda_min))`.
pub fn audit_halfline_b1_nontautological(
    h: &DMatrix<f64>,
    b_inf: f64,
    m_cut: usize,
    ratios: &[f64],
) -> (f64, Vec<(usize, f64, f64)>) {
    let n = h.nrows();
    let b1 = shifted_mourre_b1_matrix(n);
    let comm = h * &b1 - &b1 * h;
    let h2 = h * h;
    let poly = (DMatrix::identity(n, n) * (4.0 * b_inf * b_inf) - &h2) / b_inf;
    let defect = &comm - &poly;

    let mut k_left = DMatrix::zeros(n, n);
    let mut r_wall = DMatrix::zeros(n, n);
    let mut k_tail = DMatrix::zeros(n, n);
    for i in 0..n {
        for j in 0..n {
            let val = defect[(i, j)];
            if i >= n.saturating_sub(2) || j >= n.saturating_sub(2) {
                r_wall[(i, j)] = val;
            } else if i < m_cut && j < m_cut {
                k_left[(i, j)] = val;
            } else {
                k_tail[(i, j)] = val;
            }
        }
    }

    let tail_op = symmetric_op_norm(&k_tail);
    let eff_comm = &comm - &k_left - &r_wall;
    let eig_h = h.clone().symmetric_eigen();
    let mut rows = Vec::with_capacity(ratios.len());
    for &frac in ratios {
        let e_max = frac * 2.0 * b_inf;
        let c0 = (4.0 * b_inf * b_inf - e_max * e_max) / b_inf;
        let idx: Vec<usize> = (0..n)
            .filter(|&k| eig_h.eigenvalues[k].abs() <= e_max)
            .collect();
        let dim = idx.len();
        let mut basis = DMatrix::zeros(n, dim);
        for (col, &k) in idx.iter().enumerate() {
            basis.set_column(col, &eig_h.eigenvectors.column(k));
        }
        let proj = basis.transpose() * &eff_comm * &basis;
        let (lam_min, _) = if dim > 0 {
            symmetric_min_max(&proj)
        } else {
            (0.0, 0.0)
        };
        rows.push((dim, c0, lam_min));
    }
    (tail_op, rows)
}

/// Continuous skew-symmetric Busemann conjugate operator `B_β = (1/2)([β, A] β + β [β, A])`,
/// matching Theorem 2's positive outward drift convention `D = [H, A] = H_+ - H_-`.
pub fn continuous_busemann_conjugate(a: &DMatrix<f64>, beta_diag: &DMatrix<f64>) -> DMatrix<f64> {
    let beta_a_comm = beta_diag * a - a * beta_diag;
    (&beta_a_comm * beta_diag + beta_diag * &beta_a_comm) * 0.5
}

fn audit_tree_ball(degree: usize, radius: usize) -> TreeBranchAudit {
    let ball = TreeBall::build(degree, radius);
    let n = ball.depths.len();
    let a = ball.adjacency_matrix();
    let (q, block_sizes) = ball.allard_froese_basis();

    // Verify Q^T Q = I_N.
    let qtq = q.transpose() * &q;
    let ortho_err = (&qtq - DMatrix::identity(n, n)).norm();

    // Verify Q^T A Q is block-diagonal with exact expected half-line blocks.
    let qa = q.transpose() * &a * &q;
    let b_inf = ((degree - 1) as f64).sqrt();
    let mut expected_block = DMatrix::zeros(n, n);
    let mut b_full_diag = DMatrix::zeros(n, n);
    let mut offset = 0usize;
    for (blk_idx, &sz) in block_sizes.iter().enumerate() {
        let h_blk = if blk_idx == 0 {
            bethe_radial_jacobi(sz, degree)
        } else {
            free_halfline_jacobi(sz, b_inf)
        };
        let b1_blk = shifted_mourre_b1_matrix(sz);
        for r in 0..sz {
            for c in 0..sz {
                expected_block[(offset + r, offset + c)] = h_blk[(r, c)];
                b_full_diag[(offset + r, offset + c)] = b1_blk[(r, c)];
            }
        }
        offset += sz;
    }
    let block_err = (&qa - &expected_block).norm();

    // Shell-height decomposition A = H_+ + H_- (H_0 = 0 on trees) and universal Theorem 2 check.
    let mut h_plus = DMatrix::zeros(n, n);
    let mut h_minus = DMatrix::zeros(n, n);
    let mut h_diag = DMatrix::zeros(n, n);
    for u in 0..n {
        h_diag[(u, u)] = ball.depths[u] as f64;
        for &v in &ball.children[u] {
            // H_+ maps depth d -> depth d+1 so (H_+)_{v, u} = 1 when depth(v) = depth(u) + 1.
            h_plus[(v, u)] = 1.0;
            h_minus[(u, v)] = 1.0;
        }
    }
    let d_op = &h_plus - &h_minus;
    let b_shell = (&d_op * &h_diag + &h_diag * &d_op) * 0.5;
    let comm_shell = &a * &b_shell - &b_shell * &a;
    let comm_n = &h_minus * &h_plus - &h_plus * &h_minus;
    let rhs_shell = d_op.transpose() * &d_op + (&comm_n * &h_diag + &h_diag * &comm_n);
    let shell_id_err = (&comm_shell - &rhs_shell).norm();
    let vert_defect_norm = symmetric_op_norm(&comm_n);
    let (shell_min, _) = symmetric_min_max(&comm_shell);

    // Build FULL non-radial Allard-Froese conjugate B_full = Q B_full_diag Q^T in vertex basis!
    let b_full = &q * &b_full_diag * q.transpose();
    let comm_full = &a * &b_full - &b_full * &a;
    let poly_full = (DMatrix::identity(n, n) * (4.0 * b_inf * b_inf) - (&a * &a)) / b_inf;
    let defect_full = &comm_full - &poly_full;

    // Extract ONLY non-radial branches with genuine interiors (`sz >= 3`, excluding all `sz <= 2`
    // leaf/penultimate blocks so zero vacuous or tautological blocks enter the defect or window!).
    let radial_dim = radius + 1;
    let nonradial_dim = n - radial_dim;
    let defect_q = q.transpose() * &defect_full * &q;
    let mut nontrivial_branch_count = 0usize;
    let mut nontrivial_cols: Vec<usize> = Vec::new();
    let mut nontrivial_sizes: Vec<usize> = Vec::new();
    let mut blk_off = radial_dim;
    for &sz in block_sizes.iter().skip(1) {
        if sz >= 3 {
            nontrivial_branch_count += 1;
            nontrivial_sizes.push(sz);
            for k in 0..sz {
                nontrivial_cols.push(blk_off + k);
            }
        }
        blk_off += sz;
    }
    let nontrivial_dim = nontrivial_cols.len();
    let mut interior_entry_count = 0usize;
    let mut interior_sq_sum = 0.0f64;
    let mut nontrivial_wall = DMatrix::zeros(nontrivial_dim, nontrivial_dim);
    let mut local_off = 0usize;
    for &sz in &nontrivial_sizes {
        for r in 0..sz {
            for c in 0..sz {
                let gr = nontrivial_cols[local_off + r];
                let gc = nontrivial_cols[local_off + c];
                let val = defect_q[(gr, gc)];
                if r >= sz - 2 || c >= sz - 2 {
                    nontrivial_wall[(local_off + r, local_off + c)] = val;
                } else {
                    interior_entry_count += 1;
                    interior_sq_sum += val * val;
                }
            }
        }
        local_off += sz;
    }
    let interior_defect_norm = if interior_entry_count > 0 {
        Some(interior_sq_sum.sqrt())
    } else {
        None
    };

    // Non-tautological non-radial Mourre positivity check on |E| <= 0.75 * 2 * b_inf
    // strictly on the `sz >= 3` non-trivial branches (subtracting ONLY the finite-ball right-wall).
    let e_max = 0.75 * 2.0 * b_inf;
    let c0_floor = (4.0 * b_inf * b_inf - e_max * e_max) / b_inf;
    let (win_dim, nr_min_eig) = if nontrivial_dim > 0 {
        let mut q_nt = DMatrix::zeros(n, nontrivial_dim);
        for (j, &col_idx) in nontrivial_cols.iter().enumerate() {
            q_nt.set_column(j, &q.column(col_idx));
        }
        let a_nt = q_nt.transpose() * &a * &q_nt;
        let comm_nt_eff = q_nt.transpose() * &comm_full * &q_nt - &nontrivial_wall;
        let eig_nt = a_nt.symmetric_eigen();
        let idx: Vec<usize> = (0..nontrivial_dim)
            .filter(|&k| eig_nt.eigenvalues[k].abs() <= e_max)
            .collect();
        let mut win_basis = DMatrix::zeros(nontrivial_dim, idx.len());
        for (col, &k) in idx.iter().enumerate() {
            win_basis.set_column(col, &eig_nt.eigenvectors.column(k));
        }
        let proj_nt = win_basis.transpose() * &comm_nt_eff * &win_basis;
        let min_e = if !idx.is_empty() {
            Some(symmetric_min_max(&proj_nt).0)
        } else {
            None
        };
        (idx.len(), min_e)
    } else {
        (0, None)
    };

    TreeBranchAudit {
        degree,
        radius,
        total_vertices: n,
        radial_dim,
        nonradial_dim,
        nonradial_branch_count: block_sizes.len() - 1,
        nontrivial_branch_count,
        nontrivial_nonradial_dim: nontrivial_dim,
        interior_entry_count,
        basis_orthonormality_err: ortho_err,
        block_diagonalization_err: block_err,
        shell_commutator_identity_err: shell_id_err,
        shell_vertical_defect_op_norm: vert_defect_norm,
        shell_commutator_min_eig: shell_min,
        full_b1_interior_nonradial_defect_norm: interior_defect_norm,
        full_b1_nonradial_window_dim: win_dim,
        full_b1_nonradial_window_min_eig: nr_min_eig,
        full_b1_nonradial_analytic_floor: c0_floor,
    }
}

fn audit_coxeter_ball(radius: usize) -> CoxeterNonRadialAudit {
    let ball = CoxeterBall::build(radius);
    let n = ball.centers.len();
    let a = ball.adjacency_matrix();
    let (lam_min_a, lam_max_a) = symmetric_min_max(&a);
    let rho_ball = lam_min_a.abs().max(lam_max_a.abs());

    let mut shell_counts = vec![0usize; radius + 1];
    for &d in &ball.depths {
        shell_counts[d] += 1;
    }

    // Shell-height split A = H_+ + H_0 + H_-. Verify exact bipartiteness (H_0 = 0).
    let mut h_plus = DMatrix::zeros(n, n);
    let mut h_minus = DMatrix::zeros(n, n);
    let mut h_diag = DMatrix::zeros(n, n);
    let mut horizontal_shell_edges = 0usize;
    let mut four_cycle_shell2 = 0usize;
    for u in 0..n {
        h_diag[(u, u)] = ball.depths[u] as f64;
        let mut inward_count = 0usize;
        for &(w, _) in &ball.adj_list[u] {
            if ball.depths[w] == ball.depths[u] + 1 {
                h_plus[(w, u)] = 1.0;
            } else if ball.depths[u] == ball.depths[w] + 1 {
                h_minus[(w, u)] = 1.0;
                inward_count += 1;
            } else {
                horizontal_shell_edges += 1;
            }
        }
        if ball.depths[u] == 2 && inward_count == 2 {
            four_cycle_shell2 += 1;
        }
    }

    let d_op = &h_plus - &h_minus;
    let b_shell = (&d_op * &h_diag + &h_diag * &d_op) * 0.5;
    let comm_shell = &a * &b_shell - &b_shell * &a;
    let dtd = d_op.transpose() * &d_op;
    let comm_n = &h_minus * &h_plus - &h_plus * &h_minus;
    let rhs_shell = &dtd + (&comm_n * &h_diag + &h_diag * &comm_n);
    let shell_id_err = (&comm_shell - &rhs_shell).norm();
    let (dtd_min, dtd_max) = symmetric_min_max(&dtd);
    let vert_defect_norm = symmetric_op_norm(&comm_n);
    let (shell_min, shell_max) = symmetric_min_max(&comm_shell);

    // Radial shell subspace projection of comm_shell (dimension radius + 1).
    let rad_dim = radius + 1;
    let mut q_rad = DMatrix::zeros(n, rad_dim);
    for shell in 0..=radius {
        let inv = 1.0 / (shell_counts[shell] as f64).sqrt();
        for u in 0..n {
            if ball.depths[u] == shell {
                q_rad[(u, shell)] = inv;
            }
        }
    }
    let comm_shell_rad = q_rad.transpose() * &comm_shell * &q_rad;
    let (rad_min, _) = symmetric_min_max(&comm_shell_rad);

    // Exact Busemann-horosphere audit at canonical ideal cusp xi_0 = (1, 1, 0, 0, 0).
    let xi0 = [1i64, 1, 0, 0, 0];
    let mut cusp_step_counts = [0usize; 3];
    for a_idx in 0..24 {
        let r0 = D4_ROOTS_24[a_idx][0];
        if r0 == 1 {
            cusp_step_counts[0] += 1;
        } else if r0 == 0 {
            cusp_step_counts[1] += 1;
        } else {
            cusp_step_counts[2] += 1;
        }
    }

    let mut beta_diag = DMatrix::zeros(n, n);
    let mut beta_vals = vec![0.0f64; n];
    for u in 0..n {
        let pair = -minkowski_dot(ball.centers[u], xi0);
        assert!(pair > 0, "future lightcone positivity violated on W(Γ_24)");
        let bval = (pair as f64).ln();
        beta_vals[u] = bval;
        beta_diag[(u, u)] = bval;
    }

    // Split A = H_0^{cusp} (exact Δβ = 0 edges) + H_+^{β} (Δβ > 0) + H_-^{β} (Δβ < 0).
    let mut h0_cusp = DMatrix::zeros(n, n);
    let mut hp_beta = DMatrix::zeros(n, n);
    let mut hm_beta = DMatrix::zeros(n, n);
    for u in 0..n {
        for &(w, a_idx) in &ball.adj_list[u] {
            if D4_ROOTS_24[a_idx][0] == 1 {
                // Exact parabolic cusp stabilizer reflection: ⟨F_a x, ξ_0⟩_η = ⟨x, ξ_0⟩_η!
                h0_cusp[(w, u)] = 1.0;
            } else if beta_vals[w] > beta_vals[u] + 1e-12 {
                hp_beta[(w, u)] = 1.0;
            } else if beta_vals[w] + 1e-12 < beta_vals[u] {
                hm_beta[(w, u)] = 1.0;
            } else {
                h0_cusp[(w, u)] = 1.0;
            }
        }
    }

    let h0_beta_comm = &beta_diag * &h0_cusp - &h0_cusp * &beta_diag;
    let h0_beta_comm_frob = h0_beta_comm.norm();

    // Skew-symmetric continuous Busemann conjugate operator B_β = (1/2)([β, A] β + β [β, A]),
    // matching Theorem 2's positive drift convention D = [H, A] = H_+ - H_-!
    let b_beta = continuous_busemann_conjugate(&a, &beta_diag);
    let comm_beta = &a * &b_beta - &b_beta * &a;
    let (beta_min, beta_max) = symmetric_min_max(&comm_beta);
    let comm_beta_rad = q_rad.transpose() * &comm_beta * &q_rad;
    let (beta_rad_min, _) = symmetric_min_max(&comm_beta_rad);

    // Measure horizontal-vertical Busemann commutator ||[H_0^{cusp}, H_+^{β} - H_-^{β}]||_op.
    let d_beta = &hp_beta - &hm_beta;
    let h0_d_comm = &h0_cusp * &d_beta - &d_beta * &h0_cusp;
    // Skew-Hermitian commutator -> symmetric i*[H_0, D] has same singular values; use ||M^T M||^{1/2}.
    let h0_d_gram = h0_d_comm.transpose() * &h0_d_comm;
    let (_, h0_d_max_sq) = symmetric_min_max(&h0_d_gram);
    let h0_d_op_norm = h0_d_max_sq.max(0.0).sqrt();

    CoxeterNonRadialAudit {
        radius,
        vertices: n,
        shell_counts,
        horizontal_shell_edges,
        four_cycle_shell2_vertices: four_cycle_shell2,
        spectral_radius_ball: rho_ball,
        shell_commutator_identity_err: shell_id_err,
        shell_dtd_min_eig: dtd_min,
        shell_dtd_max_eig: dtd_max,
        shell_vertical_defect_op_norm: vert_defect_norm,
        shell_commutator_min_eig: shell_min,
        shell_commutator_max_eig: shell_max,
        radial_projection_min_eig: rad_min,
        cusp_step_counts,
        cusp_h0_busemann_commutator_frob: h0_beta_comm_frob,
        busemann_h0_d_commutator_op_norm: h0_d_op_norm,
        busemann_commutator_min_eig: beta_min,
        busemann_commutator_max_eig: beta_max,
        busemann_commutator_radial_min_eig: beta_rad_min,
    }
}

/// Runs the complete Pillar 1 non-radial Mourre audit.
pub fn run_nonradial_mourre_audit() -> NonRadialMourreReport {
    let tree_t24_b2 = audit_tree_ball(24, 2);
    let tree_t4_b5 = audit_tree_ball(4, 5);

    // N = 60 exact fiber-level non-tautological B_1 Mourre audit on T_{24}:
    // - Non-radial fiber: free_halfline_jacobi(60, sqrt(23)) with m_cut = 0 (ZERO K_left!)
    // - Radial fiber: bethe_radial_jacobi(60, 24) with m_cut = 3 (rank-3 K_left only!)
    let b23 = 23.0f64.sqrt();
    let ratios = [0.25, 0.50, 0.75, 0.90, 0.95];
    let h_nr60 = free_halfline_jacobi(60, b23);
    let h_rad60 = bethe_radial_jacobi(60, 24);
    let (tail_nr, rows_nr) = audit_halfline_b1_nontautological(&h_nr60, b23, 0, &ratios);
    let (tail_rad, rows_rad) = audit_halfline_b1_nontautological(&h_rad60, b23, 3, &ratios);

    let mut windows = Vec::with_capacity(ratios.len());
    for i in 0..ratios.len() {
        let frac = ratios[i];
        let (dim_nr, c0, lam_nr) = rows_nr[i];
        let (_, _, lam_rad) = rows_rad[i];
        windows.push(NonRadialWindowRow {
            e_ratio: frac,
            e_max: frac * 2.0 * b23,
            dim_ei: dim_nr,
            analytic_floor_c0: c0,
            lambda_min_nonradial_zero_kleft: lam_nr,
            lambda_min_radial_rank3_kleft: lam_rad,
            margin_nonradial: lam_nr - c0,
            margin_radial: lam_rad - c0,
        });
    }

    // Anti-tautology negative control: inject a single +0.5 bulk diagonal perturbation at site 25
    // into h_nr60 and verify it blows up ||K_tail||_op and breaks Mourre positivity!
    let mut h_pert = h_nr60.clone();
    h_pert[(25, 25)] += 0.5;
    let (pert_tail, pert_rows) = audit_halfline_b1_nontautological(&h_pert, b23, 0, &[0.95]);
    let pert_min = pert_rows[0].2;

    let coxeter_b1 = audit_coxeter_ball(1);
    let coxeter_b2 = audit_coxeter_ball(2);

    NonRadialMourreReport {
        tree_t24_b2,
        tree_t4_b5,
        t24_n60_nonradial_zero_defect_tail_op_norm: tail_nr,
        t24_n60_radial_rank3_tail_op_norm: tail_rad,
        t24_n60_windows: windows,
        anti_tautology_perturbed_tail_op_norm: pert_tail,
        anti_tautology_perturbed_min_eig: pert_min,
        coxeter_b1,
        coxeter_b2,
    }
}
