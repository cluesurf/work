#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillar 3: Complete `ℤ_2` Chen-Kapustin-Radicevic (CKR) fermion bosonization algebra on the
//! regular 24-cell boundary `∂C_{24}` (`24` vertices, `96` edges, `96` triangles, `24` octahedra)
//! and exact `2^{12} = 4,096`-dimensional single-octahedron spontaneous plaquette-locking
//! diagonalization of `H(h/J) = -J ∑_{f=0}^7 B_f - h ∑_{e=0}^{11} X_e` with bosonic control.

use std::collections::HashMap;

use nalgebra::DMatrix;
use serde::Serialize;

use crate::mourre_nonradial::D4_ROOTS_24;

/// Exact `96`-qubit Pauli group element `i^{phase} ∏_{k<96} X_k^{x_k} Z_k^{z_k}` (`phase ∈ {0,1,2,3}`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Pauli96 {
    pub phase: u8,
    pub x: [u64; 2],
    pub z: [u64; 2],
}

impl Pauli96 {
    pub const ONE: Self = Self {
        phase: 0,
        x: [0, 0],
        z: [0, 0],
    };

    pub const NEG_ONE: Self = Self {
        phase: 2,
        x: [0, 0],
        z: [0, 0],
    };

    #[inline]
    pub fn set_x(&mut self, k: usize) {
        self.x[k / 64] |= 1u64 << (k % 64);
    }

    #[inline]
    pub fn set_z(&mut self, k: usize) {
        self.z[k / 64] |= 1u64 << (k % 64);
    }

    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let anticomm =
            (self.z[0] & rhs.x[0]).count_ones() + (self.z[1] & rhs.x[1]).count_ones();
        let phase = ((self.phase as u32) + (rhs.phase as u32) + 2 * anticomm) % 4;
        Self {
            phase: phase as u8,
            x: [self.x[0] ^ rhs.x[0], self.x[1] ^ rhs.x[1]],
            z: [self.z[0] ^ rhs.z[0], self.z[1] ^ rhs.z[1]],
        }
    }

    pub fn prod(ops: &[Self]) -> Self {
        let mut acc = Self::ONE;
        for &p in ops {
            acc = acc.mul(p);
        }
        acc
    }

    #[inline]
    pub fn commutes_with(self, rhs: Self) -> bool {
        self.mul(rhs) == rhs.mul(self)
    }

    /// Exports `(x, z)` as a `192`-bit binary vector for `GF(2)` stabilizer rank computation.
    pub fn symplectic_row(&self, n_qubits: usize) -> Vec<u8> {
        let mut row = vec![0u8; 2 * n_qubits];
        for k in 0..n_qubits {
            row[k] = ((self.x[k / 64] >> (k % 64)) & 1) as u8;
            row[n_qubits + k] = ((self.z[k / 64] >> (k % 64)) & 1) as u8;
        }
        row
    }
}

/// Exact `GF(2)` Gaussian elimination rank of a binary matrix (rows of `0/1` bytes).
pub fn gf2_rank(mut rows: Vec<Vec<u8>>) -> usize {
    if rows.is_empty() {
        return 0;
    }
    let m = rows.len();
    let n = rows[0].len();
    let mut rank = 0usize;
    for col in 0..n {
        let mut pivot = None;
        for (r, row) in rows.iter().enumerate().skip(rank) {
            if row[col] == 1 {
                pivot = Some(r);
                break;
            }
        }
        if let Some(p) = pivot {
            rows.swap(rank, p);
            let piv_row = rows[rank].clone();
            for (r, row) in rows.iter_mut().enumerate().take(m) {
                if r != rank && row[col] == 1 {
                    for c in col..n {
                        row[c] ^= piv_row[c];
                    }
                }
            }
            rank += 1;
            if rank == m {
                break;
            }
        }
    }
    rank
}

/// Exact cell complex of the regular 24-cell boundary `∂C_{24}` (`24, 96, 96, 24`).
pub struct Cell24Complex {
    pub vertices: Vec<[i64; 4]>,
    pub edges: Vec<(usize, usize)>,
    pub triangles: Vec<[usize; 3]>,
    pub octahedra_faces: Vec<Vec<usize>>, // 24 cells, each listing its 8 triangle indices
}

impl Cell24Complex {
    pub fn build() -> Self {
        let vertices: Vec<[i64; 4]> = D4_ROOTS_24.to_vec();
        let dot = |u: [i64; 4], v: [i64; 4]| u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3];

        let mut edges = Vec::new();
        for u in 0..24 {
            for v in (u + 1)..24 {
                if dot(vertices[u], vertices[v]) == 1 {
                    edges.push((u, v));
                }
            }
        }
        assert_eq!(edges.len(), 96);

        let mut triangles = Vec::new();
        for u in 0..24 {
            for v in (u + 1)..24 {
                if dot(vertices[u], vertices[v]) != 1 {
                    continue;
                }
                for w in (v + 1)..24 {
                    if dot(vertices[u], vertices[w]) == 1 && dot(vertices[v], vertices[w]) == 1 {
                        triangles.push([u, v, w]);
                    }
                }
            }
        }
        assert_eq!(triangles.len(), 96);

        // Dual 24-cell centers: 8 axis vectors (±2,0,0,0) and 16 corner vectors (±1,±1,±1,±1).
        let mut dual_centers = Vec::with_capacity(24);
        for axis in 0..4 {
            for &s in &[-2i64, 2] {
                let mut c = [0i64; 4];
                c[axis] = s;
                dual_centers.push(c);
            }
        }
        for s0 in [-1i64, 1] {
            for s1 in [-1i64, 1] {
                for s2 in [-1i64, 1] {
                    for s3 in [-1i64, 1] {
                        dual_centers.push([s0, s1, s2, s3]);
                    }
                }
            }
        }
        assert_eq!(dual_centers.len(), 24);

        let mut octahedra_faces = Vec::with_capacity(24);
        for c in dual_centers {
            let mut in_cell = [false; 24];
            let mut count_v = 0usize;
            for (v, &coord) in vertices.iter().enumerate() {
                if dot(coord, c) == 2 {
                    in_cell[v] = true;
                    count_v += 1;
                }
            }
            assert_eq!(count_v, 6);
            let faces: Vec<usize> = triangles
                .iter()
                .enumerate()
                .filter_map(|(f_idx, &[a, b, d])| {
                    if in_cell[a] && in_cell[b] && in_cell[d] {
                        Some(f_idx)
                    } else {
                        None
                    }
                })
                .collect();
            assert_eq!(faces.len(), 8);
            octahedra_faces.push(faces);
        }

        Self {
            vertices,
            edges,
            triangles,
            octahedra_faces,
        }
    }
}

/// Applies a `12`-qubit Pauli operator (with `phase ∈ {0, 2}`, i.e. real `±1`) to computational
/// basis index `state ∈ 0..4096` (where `Z |b⟩ = (-1)^b |b⟩`, `X |b⟩ = |b ⊕ 1⟩`).
/// Returns `(new_state, sign_f64)`.
#[inline]
fn apply_real_pauli12_to_basis(op: Pauli96, state: usize) -> (usize, f64) {
    debug_assert!(op.phase == 0 || op.phase == 2);
    let x_mask = op.x[0] as usize;
    let z_mask = op.z[0] as usize;
    // op = (-1)^{phase/2} (∏ X^x)(∏ Z^z): apply Z first to `state`, then flip bits by X!
    let z_par = (state & z_mask).count_ones();
    let total_par = ((op.phase as u32) / 2 + z_par) & 1;
    let sign = if total_par == 0 { 1.0 } else { -1.0 };
    (state ^ x_mask, sign)
}

/// Canonical single octahedron `∂O_3` matching `Work.CoxeterNonRadialMourreAndCKR` Section 6 bit-for-bit!
struct SingleOctahedron {
    edges: [(usize, usize); 12],
    faces: [(usize, usize, usize, usize); 8], // (v1, e01, e12, e02)
    gv: [Pauli96; 6],
    ue_ckr: [Pauli96; 12],
    ue_bos: [Pauli96; 12],
    bf_ckr: [Pauli96; 8],
    bf_bos: [Pauli96; 8],
}

impl SingleOctahedron {
    fn build() -> Self {
        let edges = [
            (0, 1),
            (0, 2),
            (0, 3),
            (0, 4),
            (1, 2),
            (1, 4),
            (1, 5),
            (2, 3),
            (2, 5),
            (3, 4),
            (3, 5),
            (4, 5),
        ];
        let faces = [
            (1, 0, 4, 1),
            (2, 1, 7, 2),
            (3, 2, 9, 3),
            (1, 0, 5, 3),
            (2, 4, 8, 6),
            (3, 7, 10, 8),
            (4, 9, 11, 10),
            (4, 5, 11, 6),
        ];

        let mut gv = [Pauli96::ONE; 6];
        for (v, gv_op) in gv.iter_mut().enumerate() {
            for (e, &(u, w)) in edges.iter().enumerate() {
                if u == v || w == v {
                    gv_op.set_x(e);
                }
            }
        }

        let mut ue_ckr = [Pauli96::ONE; 12];
        let mut ue_bos = [Pauli96::ONE; 12];
        for e in 0..12 {
            ue_ckr[e].set_z(e);
            ue_bos[e].set_z(e);
            for ep in (e + 1)..12 {
                if edges[e].0 == edges[ep].0 || edges[e].1 == edges[ep].1 {
                    ue_ckr[e].set_x(ep);
                }
            }
        }

        let mut bf_ckr = [Pauli96::ONE; 8];
        let mut bf_bos = [Pauli96::ONE; 8];
        for (f, &(v1, e01, e12, e02)) in faces.iter().enumerate() {
            bf_ckr[f] = Pauli96::prod(&[gv[v1], ue_ckr[e01], ue_ckr[e12], ue_ckr[e02]]);
            bf_bos[f] = Pauli96::prod(&[ue_bos[e01], ue_bos[e12], ue_bos[e02]]);
        }

        Self {
            edges,
            faces,
            gv,
            ue_ckr,
            ue_bos,
            bf_ckr,
            bf_bos,
        }
    }

    /// Builds an orthonormal basis of dimension `128` for the fixed vertex-parity sector
    /// `{G_v = target_parities[v]}` (`v = 0..6`, with product `+1`) inside `ℝ^{4096}`.
    ///
    /// Notice every `G_v = ∏_{e ∋ v} X_e` is diagonal in the Hadamard (`X`) basis `|x⟩_X`!
    /// Specifically, in the `X`-basis `|x⟩_X` (`x ∈ 0..4096`), `X_e |x⟩_X = (-1)^{x_e} |x⟩_X`,
    /// so `G_v |x⟩_X = (-1)^{popcount(x & g_v_mask)} |x⟩_X`!
    /// Thus the `128` `X`-basis states satisfying all `6` vertex parities form an EXACT sparse
    /// orthonormal basis of the sector, in which `-h ∑ X_e` is DIAGONAL and each `B_f` is a
    /// signed permutation of the `128` states!
    fn sector_x_basis(&self, target_gv: [i8; 6]) -> Vec<usize> {
        let mut states = Vec::with_capacity(128);
        for x_bits in 0..4096usize {
            let mut ok = true;
            for v in 0..6 {
                let g_mask = self.gv[v].x[0] as usize;
                let sign = if (x_bits & g_mask).count_ones() % 2 == 0 {
                    1i8
                } else {
                    -1i8
                };
                if sign != target_gv[v] {
                    ok = false;
                    break;
                }
            }
            if ok {
                states.push(x_bits);
            }
        }
        assert_eq!(states.len(), 128);
        states
    }

    /// Applies a real `12`-qubit Pauli `op = (-1)^{p/2} X^{xm} Z^{zm}` to an `X`-basis state `|x⟩_X`!
    /// Since `X_e |x⟩_X = (-1)^{x_e} |x⟩_X` and `Z_e |x⟩_X = |x ⊕ 1_e⟩_X`:
    /// `(X^{xm} Z^{zm}) |x⟩_X = X^{xm} |x ⊕ zm⟩_X = (-1)^{popcount((x ^ zm) & xm)} |x ⊕ zm⟩_X`!
    #[inline]
    fn apply_real_pauli_x_basis(op: Pauli96, x_bits: usize) -> (usize, f64) {
        debug_assert!(op.phase == 0 || op.phase == 2);
        let xm = op.x[0] as usize;
        let zm = op.z[0] as usize;
        let next_x = x_bits ^ zm;
        let par = ((op.phase as u32) / 2 + (next_x & xm).count_ones()) & 1;
        let sign = if par == 0 { 1.0 } else { -1.0 };
        (next_x, sign)
    }

    /// Exact `128 × 128` diagonalization of `H(h/J) = -∑_{f=0}^7 B_f - (h/J) ∑_{e=0}^{11} X_e`
    /// in a fixed vertex-parity sector `target_gv`, returning
    /// `(E_0, gap, avg_bf, avg_xe, exp_w6_dyn)`.
    fn solve_sector(
        &self,
        bf_ops: &[Pauli96; 8],
        w6_op: Pauli96,
        target_gv: [i8; 6],
        h_over_j: f64,
    ) -> (f64, f64, f64, f64, f64) {
        let basis = self.sector_x_basis(target_gv);
        let mut idx_of = vec![usize::MAX; 4096];
        for (i, &x_bits) in basis.iter().enumerate() {
            idx_of[x_bits] = i;
        }
        let dim = basis.len();
        let mut h_mat = DMatrix::<f64>::zeros(dim, dim);
        for (col, &x_bits) in basis.iter().enumerate() {
            // Diagonal transverse field -h ∑_{e=0}^{11} X_e
            let ones = x_bits.count_ones() as i32;
            let sum_x = (12 - 2 * ones) as f64;
            h_mat[(col, col)] -= h_over_j * sum_x;

            // Plaquette terms -J ∑_{f=0}^7 B_f (J = 1)
            for &bf in bf_ops {
                let (next_x, sign) = Self::apply_real_pauli_x_basis(bf, x_bits);
                let row = idx_of[next_x];
                debug_assert!(row < dim, "B_f must preserve G_v sector");
                h_mat[(row, col)] -= sign;
            }
        }

        let eig = h_mat.symmetric_eigen();
        let mut order: Vec<usize> = (0..dim).collect();
        order.sort_by(|&a, &b| f64::total_cmp(&eig.eigenvalues[a], &eig.eigenvalues[b]));
        let i0 = order[0];
        let i1 = order[1];
        let e0 = eig.eigenvalues[i0];
        let gap = eig.eigenvalues[i1] - e0;
        let psi = eig.eigenvectors.column(i0);

        // Compute ⟨B_f⟩ averaged over 8 faces, ⟨X_e⟩ averaged over 12 edges, and ⟨W_6⟩.
        let mut sum_bf = 0.0;
        for &bf in bf_ops {
            let mut exp_f = 0.0;
            for (col, &x_bits) in basis.iter().enumerate() {
                let (next_x, sign) = Self::apply_real_pauli_x_basis(bf, x_bits);
                let row = idx_of[next_x];
                exp_f += psi[row] * sign * psi[col];
            }
            sum_bf += exp_f;
        }
        let avg_bf = sum_bf / 8.0;

        let mut sum_xe = 0.0;
        for (col, &x_bits) in basis.iter().enumerate() {
            let ones = x_bits.count_ones() as i32;
            let sx = (12 - 2 * ones) as f64;
            sum_xe += psi[col] * psi[col] * sx;
        }
        let avg_xe = sum_xe / 12.0;

        let mut exp_w6 = 0.0;
        for (col, &x_bits) in basis.iter().enumerate() {
            let (next_x, sign) = Self::apply_real_pauli_x_basis(w6_op, x_bits);
            let row = idx_of[next_x];
            exp_w6 += psi[row] * sign * psi[col];
        }

        (e0, gap, avg_bf, avg_xe, exp_w6)
    }

    /// Deterministic full `4,096`-dimensional Lanczos ground-state cross-check in the computational
    /// `Z`-basis (zero symmetry reduction!) for `H(h/J) = -∑ B_f - (h/J) ∑ X_e`.
    /// Passing `seed_z_masks = &[0]` seeds `|+⟩^{⊗ 12}` (vacuum sector `G_v = +1` for all `v`);
    /// passing the four length-2 geodesic masks between antipodal vertices `1` and `3` seeds the
    /// symmetric two-fermion state inside `[1, -1, 1, -1, 1, 1]`.
    fn full_4096_lanczos_ground_energy(
        &self,
        h_over_j: f64,
        seed_z_masks: &[usize],
        steps: usize,
    ) -> f64 {
        let dim = 4096usize;
        let matvec = |v: &[f64]| -> Vec<f64> {
            let mut out = vec![0.0; dim];
            for s in 0..dim {
                let vs = v[s];
                if vs == 0.0 {
                    continue;
                }
                for &bf in &self.bf_ckr {
                    let (ns, sign) = apply_real_pauli12_to_basis(bf, s);
                    out[ns] -= sign * vs;
                }
                if h_over_j != 0.0 {
                    for e in 0..12 {
                        out[s ^ (1usize << e)] -= h_over_j * vs;
                    }
                }
            }
            out
        };

        // Deterministic sector-seeded starting vector: normalized ∑_{m ∈ seed_z_masks} Z^m |+⟩^{⊗ 12}.
        let mut basis: Vec<Vec<f64>> = Vec::with_capacity(steps);
        let mut q0 = vec![0.0; dim];
        for s in 0..dim {
            let mut acc = 0.0;
            for &mask in seed_z_masks {
                let sign = if (s & mask).count_ones() % 2 == 0 {
                    1.0
                } else {
                    -1.0
                };
                acc += sign;
            }
            q0[s] = acc;
        }
        let norm0 = q0.iter().map(|x| x * x).sum::<f64>().sqrt();
        for x in &mut q0 {
            *x /= norm0;
        }
        basis.push(q0);
        let mut alphas = Vec::with_capacity(steps);
        let mut betas = Vec::with_capacity(steps);

        for m in 0..steps {
            let mut w = matvec(&basis[m]);
            let alpha: f64 = basis[m].iter().zip(&w).map(|(a, b)| a * b).sum();
            alphas.push(alpha);
            // Double modified Gram-Schmidt reorthogonalization keeps the Krylov basis orthonormal
            // with zero symmetry projection on H!
            for _ in 0..2 {
                for qj in &basis {
                    let dot: f64 = qj.iter().zip(&w).map(|(a, b)| a * b).sum();
                    for i in 0..dim {
                        w[i] -= dot * qj[i];
                    }
                }
            }
            let beta = w.iter().map(|x| x * x).sum::<f64>().sqrt();
            if beta < 1e-9 {
                break;
            }
            betas.push(beta);
            let q_next: Vec<f64> = w.into_iter().map(|x| x / beta).collect();
            basis.push(q_next);
        }

        let k = alphas.len();
        let mut t_mat = DMatrix::zeros(k, k);
        for i in 0..k {
            t_mat[(i, i)] = alphas[i];
            if i + 1 < k {
                t_mat[(i, i + 1)] = betas[i];
                t_mat[(i + 1, i)] = betas[i];
            }
        }
        let eig = t_mat.symmetric_eigen();
        eig.eigenvalues
            .iter()
            .copied()
            .fold(f64::INFINITY, f64::min)
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct PlaquetteLockingRow {
    pub h_over_j: f64,
    pub e0_vac: f64,
    pub e0_2fermion: f64,
    pub sector_splitting_2f_minus_vac: f64,
    pub gap_vac: f64,
    pub gap_2fermion: f64,
    pub avg_plaquette_bf_2f: f64,
    pub avg_transverse_xe_2f: f64,
    pub exp_w6_ckr_2f: f64,
    pub exp_w6_bosonic_2f: f64,
    pub exp_w6_vac: f64,
    pub exp_w6_matched_2f_sign_sum_err: f64,
    pub exp_w6_vac_ckr_vs_bos_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Ckr24CellReport {
    pub cell24_f_vector: [usize; 4],
    pub cell24_euler_characteristic: i64,
    pub cell24_gf2_boundary_ranks: [usize; 3],
    pub cell24_z2_betti_numbers: [usize; 4],
    pub cell24_boundary_nilpotency_exact: bool,
    pub cell24_all_involutions_exact: bool,
    pub cell24_all_commutations_exact: bool,
    pub cell24_octahedral_closures_passed: usize,
    pub cell24_octahedral_closures_total: usize,
    pub cell24_bf_stabilizer_gf2_rank: usize,
    pub cell24_even_fermion_fock_log2_dim: usize,
    pub cell24_total_stabilizer_gf2_rank: usize,
    pub cell24_tjunction_fermionic_count: usize,
    pub cell24_tjunction_bosonic_control_count: usize,
    pub oct_hilbert_dim: usize,
    pub oct_tjunction_ckr_expectation: f64,
    pub oct_tjunction_bosonic_expectation: f64,
    pub oct_w6_operator_identity_max_err: f64,
    pub oct_full_4096_lanczos_vac_max_err: f64,
    pub oct_full_4096_lanczos_2f_max_err: f64,
    pub oct_matched_2f_sign_inversion_max_err: f64,
    pub oct_vac_ckr_vs_bos_max_err: f64,
    pub oct_min_2f_gap_h_over_j: f64,
    pub oct_min_2f_gap_value: f64,
    pub oct_locking_sweep: Vec<PlaquetteLockingRow>,
}

/// Runs the complete Pillar 3 `∂C_{24}` CKR algebra and single-octahedron exact diagonalization audit.
pub fn run_ckr_24cell_audit() -> Ckr24CellReport {
    let c24 = Cell24Complex::build();
    let nv = c24.vertices.len(); // 24
    let ne = c24.edges.len(); // 96
    let nf = c24.triangles.len(); // 96
    let nc = c24.octahedra_faces.len(); // 24
    let euler = (nv as i64) - (ne as i64) + (nf as i64) - (nc as i64);

    let mut edge_id: HashMap<(usize, usize), usize> = HashMap::new();
    for (idx, &e) in c24.edges.iter().enumerate() {
        edge_id.insert(e, idx);
    }

    // GF(2) boundary matrices ∂_1 (24 × 96), ∂_2 (96 × 96), ∂_3 (96 × 24).
    let mut d1 = vec![vec![0u8; ne]; nv];
    for (e_idx, &(u, v)) in c24.edges.iter().enumerate() {
        d1[u][e_idx] ^= 1;
        d1[v][e_idx] ^= 1;
    }
    let mut d2 = vec![vec![0u8; nf]; ne];
    for (f_idx, &[a, b, c]) in c24.triangles.iter().enumerate() {
        let e01 = edge_id[&(a, b)];
        let e12 = edge_id[&(b, c)];
        let e02 = edge_id[&(a, c)];
        d2[e01][f_idx] ^= 1;
        d2[e12][f_idx] ^= 1;
        d2[e02][f_idx] ^= 1;
    }
    let mut d3 = vec![vec![0u8; nc]; nf];
    for (c_idx, faces) in c24.octahedra_faces.iter().enumerate() {
        for &f_idx in faces {
            d3[f_idx][c_idx] ^= 1;
        }
    }

    // Verify ∂_1 ∂_2 = 0 and ∂_2 ∂_3 = 0 over GF(2).
    let mut nilpotent = true;
    for v in 0..nv {
        for f in 0..nf {
            let mut s = 0u8;
            for e in 0..ne {
                s ^= d1[v][e] & d2[e][f];
            }
            if s != 0 {
                nilpotent = false;
            }
        }
    }
    for e in 0..ne {
        for c in 0..nc {
            let mut s = 0u8;
            for f in 0..nf {
                s ^= d2[e][f] & d3[f][c];
            }
            if s != 0 {
                nilpotent = false;
            }
        }
    }

    let r1 = gf2_rank(d1);
    let r2 = gf2_rank(d2);
    let r3 = gf2_rank(d3);
    let betti = [
        nv - r1,
        (ne - r1) - r2,
        (nf - r2) - r3,
        nc - r3,
    ];

    // Construct complete 96-qubit CKR algebra on ∂C_{24}.
    let mut gv_24 = vec![Pauli96::ONE; nv];
    for (v, op) in gv_24.iter_mut().enumerate() {
        for (e, &(a, b)) in c24.edges.iter().enumerate() {
            if a == v || b == v {
                op.set_x(e);
            }
        }
    }
    let mut ue_96 = vec![Pauli96::ONE; ne];
    let mut ue_bos_96 = vec![Pauli96::ONE; ne];
    for e in 0..ne {
        ue_96[e].set_z(e);
        ue_bos_96[e].set_z(e);
        for ep in (e + 1)..ne {
            if c24.edges[e].0 == c24.edges[ep].0 || c24.edges[e].1 == c24.edges[ep].1 {
                ue_96[e].set_x(ep);
            }
        }
    }
    let mut bf_96 = vec![Pauli96::ONE; nf];
    for (f, &[a, b, c]) in c24.triangles.iter().enumerate() {
        let e01 = edge_id[&(a, b)];
        let e12 = edge_id[&(b, c)];
        let e02 = edge_id[&(a, c)];
        bf_96[f] = Pauli96::prod(&[gv_24[b], ue_96[e01], ue_96[e12], ue_96[e02]]);
    }

    // Audit involutions, global vertex parity, commutations, and 24/24 octahedral closures.
    let all_inv = ue_96.iter().all(|&p| p.mul(p) == Pauli96::ONE)
        && gv_24.iter().all(|&p| p.mul(p) == Pauli96::ONE)
        && bf_96.iter().all(|&p| p.mul(p) == Pauli96::ONE)
        && Pauli96::prod(&gv_24) == Pauli96::ONE;

    let mut all_comm = true;
    for f in 0..nf {
        for g in (f + 1)..nf {
            if !bf_96[f].commutes_with(bf_96[g]) {
                all_comm = false;
            }
        }
        for e in 0..ne {
            if !bf_96[f].commutes_with(ue_96[e]) {
                all_comm = false;
            }
        }
        for v in 0..nv {
            if !bf_96[f].commutes_with(gv_24[v]) {
                all_comm = false;
            }
        }
    }

    let mut closures_passed = 0usize;
    for faces in &c24.octahedra_faces {
        let ops: Vec<Pauli96> = faces.iter().map(|&f| bf_96[f]).collect();
        if Pauli96::prod(&ops) == Pauli96::ONE {
            closures_passed += 1;
        }
    }

    let bf_rows: Vec<Vec<u8>> = bf_96.iter().map(|p| p.symplectic_row(ne)).collect();
    let bf_rank = gf2_rank(bf_rows.clone());
    let mut total_rows = bf_rows;
    total_rows.extend(gv_24.iter().map(|p| p.symplectic_row(ne)));
    let total_rank = gf2_rank(total_rows);

    // Check 6-step T-junction exchange on every vertex of ∂C_{24} with >= 3 outgoing edges!
    let mut tj_ferm = 0usize;
    let mut tj_bos = 0usize;
    for v in 0..nv {
        let out_edges: Vec<usize> = (0..ne).filter(|&e| c24.edges[e].0 == v).collect();
        if out_edges.len() >= 3 {
            let (e1, e2, e3) = (out_edges[0], out_edges[1], out_edges[2]);
            let w_ckr = Pauli96::prod(&[
                ue_96[e1], ue_96[e2], ue_96[e3], ue_96[e1], ue_96[e2], ue_96[e3],
            ]);
            let w_bos = Pauli96::prod(&[
                ue_bos_96[e1],
                ue_bos_96[e2],
                ue_bos_96[e3],
                ue_bos_96[e1],
                ue_bos_96[e2],
                ue_bos_96[e3],
            ]);
            if w_ckr == Pauli96::NEG_ONE {
                tj_ferm += 1;
            }
            if w_bos == Pauli96::ONE {
                tj_bos += 1;
            }
        }
    }

    // Single octahedron 2^{12} = 4,096-dimensional dynamical exchange & plaquette-locking sweep.
    let oct = SingleOctahedron::build();
    assert_eq!(oct.edges.len(), 12);
    assert_eq!(oct.faces.len(), 8);

    let w_t_ckr = Pauli96::prod(&[
        oct.ue_ckr[0],
        oct.ue_ckr[1],
        oct.ue_ckr[2],
        oct.ue_ckr[0],
        oct.ue_ckr[1],
        oct.ue_ckr[2],
    ]);
    let w_t_bos = Pauli96::prod(&[
        oct.ue_bos[0],
        oct.ue_bos[1],
        oct.ue_bos[2],
        oct.ue_bos[0],
        oct.ue_bos[1],
        oct.ue_bos[2],
    ]);
    // Verify on all 4,096 basis states directly!
    let mut sum_wt_ckr = 0.0;
    let mut sum_wt_bos = 0.0;
    let w6_ckr = Pauli96::prod(&[
        oct.ue_ckr[5],
        oct.ue_ckr[11],
        oct.ue_ckr[8],
        oct.ue_ckr[2],
        oct.ue_ckr[7],
        oct.ue_ckr[0],
    ]);
    let w6_ckr_rhs = Pauli96::prod(&[
        oct.gv[1],
        oct.gv[4],
        oct.bf_ckr[0],
        oct.bf_ckr[1],
        oct.bf_ckr[4],
        oct.bf_ckr[7],
    ]);
    let w6_bos = Pauli96::prod(&[
        oct.ue_bos[5],
        oct.ue_bos[11],
        oct.ue_bos[8],
        oct.ue_bos[2],
        oct.ue_bos[7],
        oct.ue_bos[0],
    ]);
    let mut w6_id_err = 0.0f64;
    for s in 0..4096usize {
        let (ns_c, sgn_c) = apply_real_pauli12_to_basis(w_t_ckr, s);
        assert_eq!(ns_c, s);
        sum_wt_ckr += sgn_c;
        let (ns_b, sgn_b) = apply_real_pauli12_to_basis(w_t_bos, s);
        assert_eq!(ns_b, s);
        sum_wt_bos += sgn_b;

        let (ns1, s1) = apply_real_pauli12_to_basis(w6_ckr, s);
        let (ns2, s2) = apply_real_pauli12_to_basis(w6_ckr_rhs, s);
        if ns1 != ns2 {
            w6_id_err = w6_id_err.max(2.0);
        } else {
            w6_id_err = w6_id_err.max((s1 - s2).abs());
        }
    }
    let oct_wt_ckr_exp = sum_wt_ckr / 4096.0;
    let oct_wt_bos_exp = sum_wt_bos / 4096.0;

    // Exact diagonalization sweep across h/J in [0, 3.0].
    let vac_sector = [1i8, 1, 1, 1, 1, 1];
    let two_fermion_sector = [1i8, -1, 1, -1, 1, 1]; // particles at antipodal vertices 1 and 3!
    let h_grid = [
        0.0, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0, 1.2, 1.5, 2.0, 2.5, 3.0,
    ];
    let mut sweep = Vec::with_capacity(h_grid.len());
    let mut min_gap_val = f64::INFINITY;
    let mut min_gap_h = 0.0;
    let mut max_matched_sign_err = 0.0f64;
    let mut max_vac_err = 0.0f64;

    for &h in &h_grid {
        let (e0_vac, gap_vac, _, _, exp_w6_ckr_vac) =
            oct.solve_sector(&oct.bf_ckr, w6_ckr, vac_sector, h);
        let (e0_2f, gap_2f, avg_bf_2f, avg_xe_2f, exp_w6_ckr) =
            oct.solve_sector(&oct.bf_ckr, w6_ckr, two_fermion_sector, h);
        // Matched 2-particle sector bosonic control in the EXACT SAME [1, -1, 1, -1, 1, 1] sector!
        let (_, _, _, _, exp_w6_bos_2f) =
            oct.solve_sector(&oct.bf_bos, w6_bos, two_fermion_sector, h);
        // Vacuum-sector bosonic reference (verified identical to CKR vacuum expectation!).
        let (_, _, _, _, exp_w6_bos_vac) = oct.solve_sector(&oct.bf_bos, w6_bos, vac_sector, h);
        let sign_sum_err = (exp_w6_ckr + exp_w6_bos_2f).abs();
        let vac_diff_err = (exp_w6_ckr_vac - exp_w6_bos_vac).abs();
        max_matched_sign_err = max_matched_sign_err.max(sign_sum_err);
        max_vac_err = max_vac_err.max(vac_diff_err);

        if gap_2f < min_gap_val {
            min_gap_val = gap_2f;
            min_gap_h = h;
        }
        sweep.push(PlaquetteLockingRow {
            h_over_j: h,
            e0_vac,
            e0_2fermion: e0_2f,
            sector_splitting_2f_minus_vac: e0_2f - e0_vac,
            gap_vac,
            gap_2fermion: gap_2f,
            avg_plaquette_bf_2f: avg_bf_2f,
            avg_transverse_xe_2f: avg_xe_2f,
            exp_w6_ckr_2f: exp_w6_ckr,
            exp_w6_bosonic_2f: exp_w6_bos_2f,
            exp_w6_vac: exp_w6_bos_vac,
            exp_w6_matched_2f_sign_sum_err: sign_sum_err,
            exp_w6_vac_ckr_vs_bos_err: vac_diff_err,
        });
    }

    // Full 4,096-dimensional Lanczos cross-check at h/J = 0.0, 0.5, 1.0, 2.0 (zero symmetry reduction!)
    // in BOTH vacuum sector (|+⟩^{⊗12}) AND two-fermion sector (symmetric 4-geodesic seed between
    // antipodal vertices 1 and 3: paths through vertices 0, 2, 4, 5)!
    let mut lanczos_vac_max_err = 0.0f64;
    let mut lanczos_2f_max_err = 0.0f64;
    let seed_2f_masks = [
        (1usize << 0) | (1usize << 2),
        (1usize << 4) | (1usize << 7),
        (1usize << 5) | (1usize << 9),
        (1usize << 6) | (1usize << 10),
    ];
    for &h_chk in &[0.0, 0.5, 1.0, 2.0] {
        let e_lanczos_vac = oct.full_4096_lanczos_ground_energy(h_chk, &[0], 28);
        let e_lanczos_2f = oct.full_4096_lanczos_ground_energy(h_chk, &seed_2f_masks, 28);
        let row = sweep
            .iter()
            .find(|r| (r.h_over_j - h_chk).abs() < 1e-12)
            .expect("h_chk in grid");
        lanczos_vac_max_err = lanczos_vac_max_err.max((e_lanczos_vac - row.e0_vac).abs());
        lanczos_2f_max_err = lanczos_2f_max_err.max((e_lanczos_2f - row.e0_2fermion).abs());
    }

    Ckr24CellReport {
        cell24_f_vector: [nv, ne, nf, nc],
        cell24_euler_characteristic: euler,
        cell24_gf2_boundary_ranks: [r1, r2, r3],
        cell24_z2_betti_numbers: betti,
        cell24_boundary_nilpotency_exact: nilpotent,
        cell24_all_involutions_exact: all_inv,
        cell24_all_commutations_exact: all_comm,
        cell24_octahedral_closures_passed: closures_passed,
        cell24_octahedral_closures_total: nc,
        cell24_bf_stabilizer_gf2_rank: bf_rank,
        cell24_even_fermion_fock_log2_dim: ne - bf_rank,
        cell24_total_stabilizer_gf2_rank: total_rank,
        cell24_tjunction_fermionic_count: tj_ferm,
        cell24_tjunction_bosonic_control_count: tj_bos,
        oct_hilbert_dim: 4096,
        oct_tjunction_ckr_expectation: oct_wt_ckr_exp,
        oct_tjunction_bosonic_expectation: oct_wt_bos_exp,
        oct_w6_operator_identity_max_err: w6_id_err,
        oct_full_4096_lanczos_vac_max_err: lanczos_vac_max_err,
        oct_full_4096_lanczos_2f_max_err: lanczos_2f_max_err,
        oct_matched_2f_sign_inversion_max_err: max_matched_sign_err,
        oct_vac_ckr_vs_bos_max_err: max_vac_err,
        oct_min_2f_gap_h_over_j: min_gap_h,
        oct_min_2f_gap_value: min_gap_val,
        oct_locking_sweep: sweep,
    }
}
