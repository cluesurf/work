#![forbid(unsafe_code)]

//! Exact `SU(2)` spin-1 algebra, Brauer reflection-positivity obstruction,
//! multi-slice spatial transfer matrix complex-eigenvalue witness,
//! exact `SU(2)`-AKLT Super-LTQO verification, and exact weighted-Martingale
//! uniform open-chain AKLT spectral gap certification.

use std::collections::BTreeMap;

use base::linalg::symmetric_eigen_sorted;
use nalgebra::DMatrix;
use serde::Serialize;

/// Exact 9x9 two-site spin-1 projectors `P^(0), P^(1), P^(2)` and `S_1 . S_2`
/// in the standard `|+1>, |0>, |-1>` computational basis (row-major 9x9).
#[derive(Debug, Clone)]
pub struct TwoSiteOps {
    pub p0: DMatrix<f64>,
    pub p1: DMatrix<f64>,
    pub p2: DMatrix<f64>,
    pub s_dot_s: DMatrix<f64>,
}

/// Constructs exact 9x9 real symmetric spin-1 projectors `P0, P1, P2` and `S1 . S2`.
pub fn two_site_projectors() -> TwoSiteOps {
    let inv_s2 = std::f64::consts::FRAC_1_SQRT_2;
    let mut sx = DMatrix::<f64>::zeros(3, 3);
    sx[(0, 1)] = inv_s2;
    sx[(1, 0)] = inv_s2;
    sx[(1, 2)] = inv_s2;
    sx[(2, 1)] = inv_s2;

    // Sy = i * sy_im where sy_im is real skew-symmetric:
    // Sy x Sy = (i sy_im) x (i sy_im) = -(sy_im x sy_im).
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

/// Local bond Hamiltonian `h(lambda) = 2 P^(2) - lambda P^(0)`.
pub fn h_bond(lambda: f64) -> DMatrix<f64> {
    let ops = two_site_projectors();
    &ops.p2 * 2.0 - &ops.p0 * lambda
}

/// Exact single-bond matrix exponential `exp(-dt * h(lambda))` via spectral decomposition
/// `e^{lambda dt} P^(0) + P^(1) + e^{-2 dt} P^(2)`.
pub fn exp_neg_dt_h(lambda: f64, dt: f64) -> DMatrix<f64> {
    let ops = two_site_projectors();
    &ops.p0 * (lambda * dt).exp() + &ops.p1 + &ops.p2 * (-2.0 * dt).exp()
}

/// Exact `L = 2` Brauer quadrupole eigenvalue `(2 e^{lambda dt} + e^{-2 dt} - 3) / 6`.
pub fn brauer_quadrupole_eigenvalue(lambda: f64, dt: f64) -> f64 {
    (2.0 * (lambda * dt).exp() + (-2.0 * dt).exp() - 3.0) / 6.0
}

/// Embeds a contiguous `k`-site operator on `[start, start + k)` inside `n_sites`.
pub fn embed_contiguous(op: &DMatrix<f64>, start: usize, k: usize, n_sites: usize) -> DMatrix<f64> {
    assert_eq!(op.nrows(), 3usize.pow(k as u32));
    assert_eq!(op.ncols(), 3usize.pow(k as u32));
    assert!(start + k <= n_sites);
    let mut res = op.clone();
    if start > 0 {
        let eye_l = DMatrix::<f64>::identity(3usize.pow(start as u32), 3usize.pow(start as u32));
        res = eye_l.kronecker(&res);
    }
    if start + k < n_sites {
        let right = n_sites - start - k;
        let eye_r = DMatrix::<f64>::identity(3usize.pow(right as u32), 3usize.pow(right as u32));
        res = res.kronecker(&eye_r);
    }
    res
}

/// Exact Clebsch-Gordan coefficient `<j1, m1; 1, m2 | j, m1 + m2>` (Condon-Shortley).
fn cg_j1_1(j1: i32, m1: i32, m2: i32, j: i32) -> f64 {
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

/// Complete `SU(2)` coupled basis on `n_sites` spin-1 particles.
/// `hw[J]` is the `3^n x mult(J)` orthonormal highest-weight (`m = +J`) basis;
/// `states[(J, m)]` holds every magnetic quantum number `-J <= m <= J`.
#[derive(Debug, Clone)]
pub struct Su2Basis {
    pub n_sites: usize,
    pub hw: BTreeMap<usize, DMatrix<f64>>,
    pub states: BTreeMap<(usize, i32), DMatrix<f64>>,
}

/// Builds the exact recursive Clebsch-Gordan `SU(2)` basis on `n_sites` spin-1 sites.
pub fn build_su2_basis(n_sites: usize) -> Su2Basis {
    assert!(n_sites >= 1);
    let mut states: BTreeMap<(usize, i32), DMatrix<f64>> = BTreeMap::new();
    states.insert((1, 1), DMatrix::from_column_slice(3, 1, &[1.0, 0.0, 0.0]));
    states.insert((1, 0), DMatrix::from_column_slice(3, 1, &[0.0, 1.0, 0.0]));
    states.insert((1, -1), DMatrix::from_column_slice(3, 1, &[0.0, 0.0, 1.0]));

    let e_m = [
        (1i32, 0usize), // |+1>
        (0i32, 1usize), // |0>
        (-1i32, 2usize), // |-1>
    ];

    for k in 2..=n_sites {
        let dim_k = 3usize.pow(k as u32);
        let mut parent_js: Vec<usize> = states.keys().map(|&(j, _)| j).collect();
        parent_js.sort_unstable();
        parent_js.dedup();

        let mut target_js: Vec<usize> = Vec::new();
        for &j1 in &parent_js {
            if j1 > 0 {
                target_js.push(j1 - 1);
                target_js.push(j1);
            }
            target_js.push(j1 + 1);
        }
        target_js.sort_unstable();
        target_js.dedup();

        let mut new_states: BTreeMap<(usize, i32), DMatrix<f64>> = BTreeMap::new();
        for &j in &target_js {
            let ji = j as i32;
            // Collect parent J1 values that couple with spin-1 to J.
            let coupling_parents: Vec<usize> = parent_js
                .iter()
                .copied()
                .filter(|&j1| {
                    let diff = (j as i32 - j1 as i32).abs();
                    diff <= 1 && !(j1 == 0 && j == 0)
                })
                .collect();
            let total_mult: usize = coupling_parents
                .iter()
                .map(|&j1| states[&(j1, j1 as i32)].ncols())
                .sum();

            for m in -ji..=ji {
                let mut mat = DMatrix::<f64>::zeros(dim_k, total_mult);
                let mut col_offset = 0usize;
                for &j1 in &coupling_parents {
                    let mult1 = states[&(j1, j1 as i32)].ncols();
                    for &(m2, idx2) in &e_m {
                        let m1 = m - m2;
                        if let Some(prev) = states.get(&(j1, m1)) {
                            let c = cg_j1_1(j1 as i32, m1, m2, ji);
                            if c.abs() > 1e-15 {
                                let nrows_prev = prev.nrows();
                                for col in 0..mult1 {
                                    for r in 0..nrows_prev {
                                        let v = prev[(r, col)];
                                        if v != 0.0 {
                                            mat[(r * 3 + idx2, col_offset + col)] += c * v;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    col_offset += mult1;
                }
                new_states.insert((j, m), mat);
            }
        }
        states = new_states;
    }

    let mut hw = BTreeMap::new();
    for (&(j, m), mat) in &states {
        if m == j as i32 {
            hw.insert(j, mat.clone());
        }
    }

    Su2Basis {
        n_sites,
        hw,
        states,
    }
}

/// Projects an `SU(2)`-invariant operator onto its reduced blocks `U_J^T O U_J`.
pub fn reduce_su2(op: &DMatrix<f64>, basis: &Su2Basis) -> BTreeMap<usize, DMatrix<f64>> {
    let mut out = BTreeMap::new();
    for (&j, u) in &basis.hw {
        let block = u.transpose() * op * u;
        let sym = (&block + block.transpose()) * 0.5;
        out.insert(j, sym);
    }
    out
}

/// Fast bond-operator reduction onto `SU(2)` highest-weight blocks without forming `3^n x 3^n`.
pub fn reduce_bond_su2(
    op9: &DMatrix<f64>,
    bond_start: usize,
    basis: &Su2Basis,
) -> BTreeMap<usize, DMatrix<f64>> {
    assert_eq!(op9.nrows(), 9);
    assert_eq!(op9.ncols(), 9);
    assert!(bond_start + 1 < basis.n_sites);
    let n = basis.n_sites;
    let d_left = 3usize.pow(bond_start as u32);
    let d_right = 3usize.pow((n - bond_start - 2) as u32);
    let stride_mid = 9 * d_right;

    let mut out = BTreeMap::new();
    for (&j, u) in &basis.hw {
        let mult = u.ncols();
        let mut op_u = DMatrix::<f64>::zeros(u.nrows(), mult);
        for col in 0..mult {
            for l in 0..d_left {
                let base_l = l * stride_mid;
                for r in 0..d_right {
                    // Read 9-vector
                    let mut v_in = [0.0f64; 9];
                    for b in 0..9 {
                        v_in[b] = u[(base_l + b * d_right + r, col)];
                    }
                    for a in 0..9 {
                        let mut acc = 0.0;
                        for b in 0..9 {
                            let val = op9[(a, b)];
                            if val != 0.0 {
                                acc += val * v_in[b];
                            }
                        }
                        if acc != 0.0 {
                            op_u[(base_l + a * d_right + r, col)] = acc;
                        }
                    }
                }
            }
        }
        let m = u.transpose() * op_u;
        out.insert(j, (&m + m.transpose()) * 0.5);
    }
    out
}

/// Fast contiguous `k`-site operator reduction onto `SU(2)` highest-weight blocks
/// using dense matrix multiplication (`op_k * U_reshaped`).
pub fn reduce_contiguous_su2(
    op_k: &DMatrix<f64>,
    start: usize,
    k: usize,
    basis: &Su2Basis,
) -> BTreeMap<usize, DMatrix<f64>> {
    let d_k = 3usize.pow(k as u32);
    assert_eq!(op_k.nrows(), d_k);
    assert_eq!(op_k.ncols(), d_k);
    assert!(start + k <= basis.n_sites);
    let d_left = 3usize.pow(start as u32);
    let d_right = 3usize.pow((basis.n_sites - start - k) as u32);
    let stride_mid = d_k * d_right;

    let mut out = BTreeMap::new();
    for (&j, u) in &basis.hw {
        let mult = u.ncols();
        let n_cols_flat = d_left * d_right * mult;
        let mut u_flat = DMatrix::<f64>::zeros(d_k, n_cols_flat);
        for col in 0..mult {
            for l in 0..d_left {
                let base_l = l * stride_mid;
                for r in 0..d_right {
                    let c_idx = (col * d_left + l) * d_right + r;
                    for b in 0..d_k {
                        u_flat[(b, c_idx)] = u[(base_l + b * d_right + r, col)];
                    }
                }
            }
        }
        let op_u_flat = op_k * u_flat;
        let mut op_u = DMatrix::<f64>::zeros(u.nrows(), mult);
        for col in 0..mult {
            for l in 0..d_left {
                let base_l = l * stride_mid;
                for r in 0..d_right {
                    let c_idx = (col * d_left + l) * d_right + r;
                    for a in 0..d_k {
                        op_u[(base_l + a * d_right + r, col)] = op_u_flat[(a, c_idx)];
                    }
                }
            }
        }
        let m = u.transpose() * op_u;
        out.insert(j, m);
    }
    out
}

/// Lifts reduced `SU(2)` blocks back to the full `3^n x 3^n` matrix.
pub fn lift_su2(blocks: &BTreeMap<usize, DMatrix<f64>>, basis: &Su2Basis) -> DMatrix<f64> {
    let dim = 3usize.pow(basis.n_sites as u32);
    let mut full = DMatrix::<f64>::zeros(dim, dim);
    for (&(j, _m), u) in &basis.states {
        if let Some(blk) = blocks.get(&j) {
            full += u * blk * u.transpose();
        }
    }
    full
}

/// Symmetric eigenvalues + eigenvectors via `base::linalg::symmetric_eigen_sorted` (`faer`).
pub fn eigh_matrix(mat: &DMatrix<f64>) -> (Vec<f64>, DMatrix<f64>) {
    let n = mat.nrows();
    assert_eq!(n, mat.ncols());
    let mut row_major = vec![0.0f64; n * n];
    for r in 0..n {
        for c in 0..n {
            row_major[r * n + c] = 0.5 * (mat[(r, c)] + mat[(c, r)]);
        }
    }
    let (vals, vecs_rm) = symmetric_eigen_sorted(n, &row_major);
    let vecs = DMatrix::from_row_slice(n, n, &vecs_rm);
    (vals, vecs)
}

/// Zero-allocation in-place matrix accumulation `dst += alpha * src`.
pub fn mat_axpy(dst: &mut DMatrix<f64>, alpha: f64, src: &DMatrix<f64>) {
    assert_eq!(dst.shape(), src.shape());
    for (d, &s) in dst.as_mut_slice().iter_mut().zip(src.as_slice().iter()) {
        *d += alpha * s;
    }
}

/// Spectral (operator) norm `||A||_op` of any rectangular real matrix via SVD / `A^T A`.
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

/// Result of the single-bond Brauer + Marshall + `M = 3` spatial transfer matrix obstruction check.
#[derive(Debug, Clone, Serialize)]
pub struct ReflectionObstructionRow {
    pub lambda: f64,
    pub mu: f64,
    pub marshall_min_offdiag: f64,
    pub marshall_stoquastic: bool,
    pub brauer_l2_eig_dt005: f64,
    pub m3_complex_eigenvalue_count: usize,
    pub m3_t2_min_real: f64,
    pub m3_t2_max_imag: f64,
    pub m3_t2_sq_min_real: f64,
    pub m3_t2_sq_max_imag: f64,
}

/// Runs the exact Brauer, Marshall non-stoquasticity, and `M = 3` (`729 x 729`)
/// spatial transfer matrix complex-eigenvalue obstruction sweep.
pub fn run_reflection_positivity_obstruction(lambdas: &[f64], dt: f64) -> Vec<ReflectionObstructionRow> {
    // Marshall rotation on site 2: diag(-1, 1, -1)
    let mut u_odd = DMatrix::<f64>::zeros(3, 3);
    u_odd[(0, 0)] = -1.0;
    u_odd[(1, 1)] = 1.0;
    u_odd[(2, 2)] = -1.0;
    let u_marshall = DMatrix::<f64>::identity(3, 3).kronecker(&u_odd);

    // Precompute cyclic time-shift permutation on 6 base-3 digits (dim = 729).
    let d6 = 729usize;
    let mut perm = vec![0usize; d6];
    for idx in 0..d6 {
        let mut t = idx;
        let mut digs = [0usize; 6];
        for k in (0..6).rev() {
            digs[k] = t % 3;
            t /= 3;
        }
        let new_digs = [digs[1], digs[2], digs[3], digs[4], digs[5], digs[0]];
        let mut new_idx = 0usize;
        for &g in &new_digs {
            new_idx = new_idx * 3 + g;
        }
        perm[new_idx] = idx;
    }

    // Group 729 basis states by exact conserved staggered charge
    // Q_alt = (m0 - m1) + (m2 - m3) + (m4 - m5) where digit d in {0,1,2} -> m = 1 - d.
    let mut charge_buckets: BTreeMap<i32, Vec<usize>> = BTreeMap::new();
    for idx in 0..d6 {
        let mut t = idx;
        let mut digs = [0i32; 6];
        for k in (0..6).rev() {
            digs[k] = (t % 3) as i32;
            t /= 3;
        }
        let m: [i32; 6] = [
            1 - digs[0],
            1 - digs[1],
            1 - digs[2],
            1 - digs[3],
            1 - digs[4],
            1 - digs[5],
        ];
        let q_alt = (m[0] - m[1]) + (m[2] - m[3]) + (m[4] - m[5]);
        charge_buckets.entry(q_alt).or_default().push(idx);
    }

    let mut rows = Vec::with_capacity(lambdas.len());
    for &lambda in lambdas {
        let mu = (1.0 - lambda) / 3.0;
        let h = h_bond(lambda);
        let m_marsh = &u_marshall * (-&h) * u_marshall.transpose();
        let mut min_off = f64::INFINITY;
        for r in 0..9 {
            for c in 0..9 {
                if r != c {
                    min_off = min_off.min(m_marsh[(r, c)]);
                }
            }
        }
        let brauer_l2 = brauer_quadrupole_eigenvalue(lambda, dt);

        // Build 9x9 single-bond spatial transfer matrix T1_{(a,c),(b,d)} = W_{(a,b),(c,d)}
        let w = exp_neg_dt_h(lambda, dt);
        let mut t1 = DMatrix::<f64>::zeros(9, 9);
        for a in 0..3 {
            for b in 0..3 {
                for c in 0..3 {
                    for d in 0..3 {
                        t1[(a * 3 + c, b * 3 + d)] = w[(a * 3 + b, c * 3 + d)];
                    }
                }
            }
        }

        // Apply T_even = T1 x T1 x T1 and T_odd = P T_even P^T strictly per conserved Q_alt block!
        // Note: T_even maps Q_alt -> -Q_alt, and T_odd maps Q_alt -> -Q_alt, so T_2 = T_even T_odd
        // preserves Q_alt exactly (max block size 141x141 instead of 729x729!).
        let t_even = t1.kronecker(&t1).kronecker(&t1);
        let mut t_odd = DMatrix::<f64>::zeros(d6, d6);
        for r in 0..d6 {
            let pr = perm[r];
            for c in 0..d6 {
                t_odd[(r, c)] = t_even[(pr, perm[c])];
            }
        }
        let t2 = &t_even * &t_odd;

        let mut min_r = f64::INFINITY;
        let mut max_i = 0.0f64;
        let mut min_r2 = f64::INFINITY;
        let mut max_i2 = 0.0f64;
        let mut n_cplx = 0usize;

        for (&_q, bucket) in &charge_buckets {
            let bdim = bucket.len();
            let mut blk = DMatrix::<f64>::zeros(bdim, bdim);
            for (ri, &r) in bucket.iter().enumerate() {
                for (ci, &c) in bucket.iter().enumerate() {
                    blk[(ri, ci)] = t2[(r, c)];
                }
            }
            let evs = blk.complex_eigenvalues();
            for z in evs.iter() {
                min_r = min_r.min(z.re);
                max_i = max_i.max(z.im.abs());
                if z.im.abs() > 1e-11 {
                    n_cplx += 1;
                }
                let z2 = z * z;
                min_r2 = min_r2.min(z2.re);
                max_i2 = max_i2.max(z2.im.abs());
            }
        }

        rows.push(ReflectionObstructionRow {
            lambda,
            mu,
            marshall_min_offdiag: min_off,
            marshall_stoquastic: min_off >= -1e-12,
            brauer_l2_eig_dt005: brauer_l2,
            m3_complex_eigenvalue_count: n_cplx,
            m3_t2_min_real: min_r,
            m3_t2_max_imag: max_i,
            m3_t2_sq_min_real: min_r2,
            m3_t2_sq_max_imag: max_i2,
        });
    }
    rows
}

/// Exact Super-LTQO verification record for chain length `L`.
#[derive(Debug, Clone, Serialize)]
pub struct SuperLtqoRow {
    pub chain_length: usize,
    pub j0_analytic: f64,
    pub j0_max_bond_error: f64,
    pub j1_analytic: f64,
    pub j1_max_bond_error: f64,
    pub aklt_annihilation_residual: f64,
    pub exact_op_norm: f64,
    pub sharp_universal_upper_9_times_3_neg_l: f64,
}

/// Verifies the exact position-independent `SU(2)`-AKLT Super-LTQO identity across `L = 2..=max_l`
/// and every single bond `0 <= i <= L - 2` by explicit state-vector construction on `(C^3)^{otimes L}`
/// (using exact Cartesian Pauli MPS states and verifying `H_AKLT |psi> = 0` to `< 1e-14`!).
pub fn verify_super_ltqo_chains(max_l: usize) -> Vec<SuperLtqoRow> {
    // In Cartesian basis {|x>, |y>, |z>} (a in {0, 1, 2}):
    //   A^0 = (1/sqrt(3)) sigma^x, A^1 = (1/sqrt(3)) sigma^y, A^2 = (1/sqrt(3)) sigma^z
    // Note: since sigma^y is purely imaginary, |psi_L(I)> and |psi_L(sigma^z)> have exact
    // complex amplitudes (easily represented as 2x2 Complex matrices!) and P^(0)_{ab, cd} = (1/3) delta_{ab} delta_{cd},
    // P^(2)_{ab, cd} = (1/2)(delta_{ac} delta_{bd} + delta_{ad} delta_{bc}) - (1/3) delta_{ab} delta_{cd}.
    let inv_s3 = (1.0f64 / 3.0).sqrt();
    // 2x2 complex matrices stored as [[(re, im); 2]; 2]
    type Mat2 = [[(f64, f64); 2]; 2];
    let mul2 = |a: Mat2, b: Mat2| -> Mat2 {
        let mut out = [[(0.0, 0.0); 2]; 2];
        for i in 0..2 {
            for j in 0..2 {
                let mut re = 0.0;
                let mut im = 0.0;
                for k in 0..2 {
                    re += a[i][k].0 * b[k][j].0 - a[i][k].1 * b[k][j].1;
                    im += a[i][k].0 * b[k][j].1 + a[i][k].1 * b[k][j].0;
                }
                out[i][j] = (re, im);
            }
        }
        out
    };
    let mats: [Mat2; 3] = [
        // A^x = sigma^x / sqrt(3)
        [[(0.0, 0.0), (inv_s3, 0.0)], [(inv_s3, 0.0), (0.0, 0.0)]],
        // A^y = sigma^y / sqrt(3)
        [[(0.0, 0.0), (0.0, -inv_s3)], [(0.0, inv_s3), (0.0, 0.0)]],
        // A^z = sigma^z / sqrt(3)
        [[(inv_s3, 0.0), (0.0, 0.0)], [(0.0, 0.0), (-inv_s3, 0.0)]],
    ];
    let eye2: Mat2 = [[(1.0, 0.0), (0.0, 0.0)], [(0.0, 0.0), (1.0, 0.0)]];

    let mut rows = Vec::new();
    for l in 2..=max_l {
        let dim = 3usize.pow(l as u32);
        // Build all 2x2 matrix products incrementally via BFS over sites
        let mut prods: Vec<Mat2> = vec![eye2];
        for _site in 0..l {
            let mut next = Vec::with_capacity(prods.len() * 3);
            for &m in &prods {
                for &a in &mats {
                    next.push(mul2(m, a));
                }
            }
            prods = next;
        }
        assert_eq!(prods.len(), dim);

        // Extract J=0 state: Tr(M) = M[0][0] + M[1][1]
        // Extract J=1 (m=0) state: Tr(sigma^z M) = M[0][0] - M[1][1]
        let mut psi0 = vec![(0.0f64, 0.0f64); dim];
        let mut psi1 = vec![(0.0f64, 0.0f64); dim];
        let mut norm0_sq = 0.0f64;
        let mut norm1_sq = 0.0f64;
        for idx in 0..dim {
            let m = prods[idx];
            let c0 = (m[0][0].0 + m[1][1].0, m[0][0].1 + m[1][1].1);
            let c1 = (m[0][0].0 - m[1][1].0, m[0][0].1 - m[1][1].1);
            psi0[idx] = c0;
            psi1[idx] = c1;
            norm0_sq += c0.0 * c0.0 + c0.1 * c0.1;
            norm1_sq += c1.0 * c1.0 + c1.1 * c1.1;
        }

        let sign = if l % 2 == 0 { 1.0 } else { -1.0 };
        let f0 = 8.0 * sign / (3.0 * (3.0f64.powi((l as i32) - 1) + sign));
        let f1 = -8.0 * sign / (3.0 * (3.0f64.powi(l as i32) - sign));

        let mut max_err0 = 0.0f64;
        let mut max_err1 = 0.0f64;
        let mut max_aklt_res = 0.0f64;

        // Check every single bond i in 0..l-1 directly on the full 3^L vector!
        for i in 0..(l - 1) {
            let d_left = 3usize.pow(i as u32);
            let d_right = 3usize.pow((l - i - 2) as u32);
            let stride = 9 * d_right;

            let mut exp0 = 0.0f64;
            let mut exp1 = 0.0f64;
            let mut aklt_e0 = 0.0f64;
            let mut aklt_e1 = 0.0f64;

            for left in 0..d_left {
                let base_l = left * stride;
                for right in 0..d_right {
                    // For Cartesian P0: <psi|P0|psi> = (1/3) |psi(0,0) + psi(1,1) + psi(2,2)|^2
                    let mut s0_re = 0.0;
                    let mut s0_im = 0.0;
                    let mut s1_re = 0.0;
                    let mut s1_im = 0.0;
                    for a in 0..3 {
                        let idx = base_l + (a * 3 + a) * d_right + right;
                        s0_re += psi0[idx].0;
                        s0_im += psi0[idx].1;
                        s1_re += psi1[idx].0;
                        s1_im += psi1[idx].1;
                    }
                    exp0 += (s0_re * s0_re + s0_im * s0_im) / 3.0;
                    exp1 += (s1_re * s1_re + s1_im * s1_im) / 3.0;

                    // Check P2 annihilation: <psi|P2|psi> = sum_{a<b} |(psi(ab)+psi(ba))/sqrt(2)|^2
                    //   + sum_a |psi(aa) - (1/3)(psi(00)+psi(11)+psi(22))|^2
                    for a in 0..3 {
                        for b in (a + 1)..3 {
                            let idx_ab = base_l + (a * 3 + b) * d_right + right;
                            let idx_ba = base_l + (b * 3 + a) * d_right + right;
                            let r0 = psi0[idx_ab].0 + psi0[idx_ba].0;
                            let i0 = psi0[idx_ab].1 + psi0[idx_ba].1;
                            let r1 = psi1[idx_ab].0 + psi1[idx_ba].0;
                            let i1 = psi1[idx_ab].1 + psi1[idx_ba].1;
                            aklt_e0 += 0.5 * (r0 * r0 + i0 * i0);
                            aklt_e1 += 0.5 * (r1 * r1 + i1 * i1);
                        }
                        let idx_aa = base_l + (a * 3 + a) * d_right + right;
                        let r0 = psi0[idx_aa].0 - s0_re / 3.0;
                        let i0 = psi0[idx_aa].1 - s0_im / 3.0;
                        let r1 = psi1[idx_aa].0 - s1_re / 3.0;
                        let i1 = psi1[idx_aa].1 - s1_im / 3.0;
                        aklt_e0 += r0 * r0 + i0 * i0;
                        aklt_e1 += r1 * r1 + i1 * i1;
                    }
                }
            }
            let val0 = exp0 / norm0_sq - 1.0 / 3.0;
            let val1 = exp1 / norm1_sq - 1.0 / 3.0;
            max_err0 = max_err0.max((val0 - f0).abs());
            max_err1 = max_err1.max((val1 - f1).abs());
            max_aklt_res = max_aklt_res.max((aklt_e0 / norm0_sq).sqrt());
            max_aklt_res = max_aklt_res.max((aklt_e1 / norm1_sq).sqrt());
        }

        let op_norm = f0.abs().max(f1.abs());
        rows.push(SuperLtqoRow {
            chain_length: l,
            j0_analytic: f0,
            j0_max_bond_error: max_err0,
            j1_analytic: f1,
            j1_max_bond_error: max_err1,
            aklt_annihilation_residual: max_aklt_res,
            exact_op_norm: op_norm,
            sharp_universal_upper_9_times_3_neg_l: 9.0 * 3.0f64.powi(-(l as i32)),
        });
    }
    rows
}

/// Exact AKLT MPS projector overlap norm `eps(l, m, r) = || G_{L u M} G_{M u R} - G_{L u M u R} ||_op`
/// computed analytically inside the 64-dimensional `G_L x G_M x G_R` virtual space for ANY `l, m, r >= 1`
/// (including the asymptotic `l, r -> inf` limit by setting `q_l = 0, q_r = 0`!).
pub fn exact_aklt_mps_overlap_eps(q_l: f64, q_m: f64, q_r: f64) -> f64 {
    // Pauli basis e_0 = I/sqrt(2), e_1 = sx/sqrt(2), e_2 = sy/sqrt(2), e_3 = sz/sqrt(2).
    // Structure constants: e_a * e_b = (1/sqrt(2)) sum_c f_{abc} e_c
    //   e_0 e_b = e_b / sqrt(2), e_a e_0 = e_a / sqrt(2),
    //   e_a e_a = e_0 / sqrt(2) (a=1,2,3),
    //   e_1 e_2 = i e_3 / sqrt(2), etc.
    // Wait: to keep everything 100% real, work directly in the 4-element real matrix unit basis
    // E_{00}, E_{01}, E_{10}, E_{11} (indexed by 2*alpha + beta in 0..4)!
    // Gram matrix G_n of |psi_n(alpha, beta)>:
    //   In Pauli basis {e_0, e_1, e_2, e_3}, G_n = diag(mu0(n), mu1(n), mu1(n), mu1(n))
    //   where mu0 = (1 + 3 q_n) / 2, mu1 = (1 - q_n) / 2, q_n = (-1/3)^n!
    // Wait: in the matrix-unit basis E_{ab}:
    //   e_0 = (E_00 + E_11)/sqrt(2), e_3 = (E_00 - E_11)/sqrt(2),
    //   e_1 = (E_01 + E_10)/sqrt(2), e_2 = (-i E_01 + i E_10)/sqrt(2).
    // Because e_1, e_2, e_3 all have the SAME eigenvalue mu1(n)!!
    //   G_n = mu1 * I_4 + (mu0 - mu1) |e_0><e_0|  (100% REAL SYMMETRIC!!)!
    // Check: mu0 - mu1 = 2 q_n, and |e_0> = (1/sqrt(2)) (1, 0, 0, 1)^T!
    // So G_n[(a,b), (c,d)] = ((1 - q_n)/2) delta_{ac} delta_{bd} + q_n delta_{ab} delta_{cd}!
    // Let's double check at n=1 (q_1 = -1/3):
    //   G_1 = (2/3) I_4 - (1/3) |00+11><00+11|: eigenvalues are 0 (on e_0) and 2/3 (3-fold on e_1,2,3). Exact!
    // Note: since n >= 2 gives q_n in [-1/27, 1/9], G_n is strictly PD for all n >= 2 (and PSD for n=1)!
    let build_gram_sqrt = |q: f64| -> DMatrix<f64> {
        let mut g = DMatrix::<f64>::zeros(4, 4);
        let mu1 = 0.5 * (1.0 - q);
        for i in 0..4 {
            g[(i, i)] = mu1;
        }
        // Add q * (|0> + |3>)(<0| + <3|)
        for &i in &[0usize, 3usize] {
            for &j in &[0usize, 3usize] {
                g[(i, j)] += q;
            }
        }
        let (evals, evecs) = eigh_matrix(&g);
        let mut s = DMatrix::<f64>::zeros(4, 4);
        for k in 0..4 {
            let v = evals[k].max(0.0).sqrt();
            for r in 0..4 {
                for c in 0..4 {
                    s[(r, c)] += v * evecs[(r, k)] * evecs[(c, k)];
                }
            }
        }
        s
    };

    let sl = build_gram_sqrt(q_l);
    let sm = build_gram_sqrt(q_m);
    let sr = build_gram_sqrt(q_r);

    // Isometric embedding into 64D orthonormal basis of G_L x G_M x G_R:
    // A tensor T[(al,bl),(am,bm),(ar,br)] gets mapped by (S_L x S_M x S_R) into C^64.
    // Basis of G_{LM} x G_R (dim 16): indexed by (al, bm, ar, br) -> sum_b |al, b>_L |b, bm>_M |ar, br>_R
    // Basis of G_L x G_{MR} (dim 16): indexed by (al, bl, am, br) -> sum_c |al, bl>_L |am, c>_M |c, br>_R
    // Basis of G_{LMR} (dim 4):       indexed by (al, br) -> sum_{b,c} |al, b>_L |b, c>_M |c, br>_R
    let s_tot = sl.kronecker(&sm).kronecker(&sr);

    let mut raw_a = DMatrix::<f64>::zeros(64, 16);
    let mut col = 0;
    for al in 0..2 {
        for bm in 0..2 {
            for ar in 0..2 {
                for br in 0..2 {
                    for b in 0..2 {
                        let i_l = al * 2 + b;
                        let i_m = b * 2 + bm;
                        let i_r = ar * 2 + br;
                        raw_a[((i_l * 4 + i_m) * 4 + i_r, col)] += 1.0;
                    }
                    col += 1;
                }
            }
        }
    }

    let mut raw_b = DMatrix::<f64>::zeros(64, 16);
    col = 0;
    for al in 0..2 {
        for bl in 0..2 {
            for am in 0..2 {
                for br in 0..2 {
                    for c in 0..2 {
                        let i_l = al * 2 + bl;
                        let i_m = am * 2 + c;
                        let i_r = c * 2 + br;
                        raw_b[((i_l * 4 + i_m) * 4 + i_r, col)] += 1.0;
                    }
                    col += 1;
                }
            }
        }
    }

    let mut raw_ab = DMatrix::<f64>::zeros(64, 4);
    col = 0;
    for al in 0..2 {
        for br in 0..2 {
            for b in 0..2 {
                for c in 0..2 {
                    let i_l = al * 2 + b;
                    let i_m = b * 2 + c;
                    let i_r = c * 2 + br;
                    raw_ab[((i_l * 4 + i_m) * 4 + i_r, col)] += 1.0;
                }
            }
            col += 1;
        }
    }

    // Orthonormalize columns of S_tot * raw_X to form orthogonal projectors P_A, P_B, P_AB!
    let orth_proj = |raw: &DMatrix<f64>| -> DMatrix<f64> {
        let m = &s_tot * raw;
        let gram = m.transpose() * &m;
        let (evals, evecs) = eigh_matrix(&gram);
        let max_ev = evals.last().copied().unwrap_or(0.0);
        let mut p = DMatrix::<f64>::zeros(64, 64);
        for k in 0..evals.len() {
            if evals[k] > 1e-12 * max_ev {
                let v = &m * evecs.column(k) / evals[k].sqrt();
                p += &v * v.transpose();
            }
        }
        p
    };

    let pa = orth_proj(&raw_a);
    let pb = orth_proj(&raw_b);
    let pab = orth_proj(&raw_ab);
    operator_norm(&(&pa * &pb - &pab))
}

/// Exact uniform-in-`(l, r)` AKLT overlap bound `sup_{l>=1, r>=1} eps(l, m, r)`
/// plus weighted and unweighted Nachtergaele Martingale uniform open-chain AKLT gap certificate!
#[derive(Debug, Clone, Serialize)]
pub struct MartingaleGapCert {
    pub overlap_sites_m: usize,
    pub step_sites_s: usize,
    pub block_sites: usize,
    pub weighted_overlap: bool,
    pub eps_uniform_all_lr: f64,
    pub min_block_gap_2p2: f64,
    pub short_chains_min_gap_2p2: f64,
    pub uniform_open_gap_lower_2p2: f64,
}

/// Exact analytical Bell-basis closed-form eigenvalues `(lam_j2, lam_j0, lam_j1_max)` of
/// `P_A P_B P_A - P_{AB}` for ANY `(q_l, q_m, q_r)` (matching Lean's Bernstein certificate).
pub fn exact_aklt_overlap_analytic_sq(q_l: f64, q_m: f64, q_r: f64) -> (f64, f64, f64) {
    let a_l = 1.0 + 3.0 * q_l;
    let b_l = 1.0 - q_l;
    let a_m = 1.0 + 3.0 * q_m;
    let b_m = 1.0 - q_m;
    let a_r = 1.0 + 3.0 * q_r;
    let b_r = 1.0 - q_r;
    let a_lm = 1.0 + 3.0 * q_l * q_m;
    let b_lm = 1.0 - q_l * q_m;
    let a_mr = 1.0 + 3.0 * q_m * q_r;
    let b_mr = 1.0 - q_m * q_r;

    let lam_j2 = q_m * q_m * b_l * b_r / (b_lm * b_mr);
    let lam_j0 = q_m * q_m * a_l * b_l * a_r * b_r / (a_lm * b_lm * a_mr * b_mr);
    let tr_m1 = (1.0 / 16.0)
        * ((a_l * a_m * a_m * b_r + 2.0 * b_l * b_m * b_m * b_r) / (a_lm * b_mr)
            + (b_l * b_m * b_m * b_r) / (a_lm * a_mr)
            + (a_l * b_m * b_m * a_r
                + 2.0 * b_l * b_m * b_m * a_r
                + 2.0 * a_l * b_m * b_m * b_r
                + 2.0 * b_l * (a_m * a_m + b_m * b_m) * b_r)
                / (b_lm * b_mr)
            + (b_l * a_m * a_m * a_r + 2.0 * b_l * b_m * b_m * b_r) / (b_lm * a_mr));
    let s1 = tr_m1 - 1.0 - lam_j2;
    let p1 = lam_j0 * lam_j2;
    let disc = (s1 * s1 - 4.0 * p1).max(0.0).sqrt();
    let lam_j1_max = 0.5 * (s1 + disc);
    (lam_j2, lam_j0, lam_j1_max)
}

/// Computes the exact open-chain AKLT weighted-Martingale uniform gap for step `s >= m`
/// (covering EVERY chain length `L >= 2`, including boundary remainder lengths `s' in 1..=s`
/// and explicit short-chain checks `L = 2..=(s + m - 1)`!).
pub fn certify_aklt_martingale_open_gap(
    step_s: usize,
    overlap_m: usize,
    weighted_overlap: bool,
) -> MartingaleGapCert {
    assert!(overlap_m >= 1 && step_s >= overlap_m);
    let ops = two_site_projectors();
    let h_aklt = &ops.p2 * 2.0;

    // 1. Uniform-over-(l, r >= 1) overlap norm eps_m:
    //    For m=2 and m=3, Lean proves analytically via exact positive Bernstein polynomials
    //    that sup_{q_l, q_r in [-1/3, 1/9]} eps(q_l, q_m, q_r) = eps(-1/3, q_m, -1/3)
    //    (= 1/7 for m=2 and 1/20 for m=3); here we evaluate both the 64D matrix and
    //    the exact analytical Bell-basis formula on the extrema grid.
    let q_m = (-1.0f64 / 3.0).powi(overlap_m as i32);
    let q_candidates = [-1.0 / 3.0, 1.0 / 9.0, -1.0 / 27.0, 1.0 / 81.0, 0.0];
    let mut eps_sup = 0.0f64;
    for &ql in &q_candidates {
        for &qr in &q_candidates {
            let e_mat = exact_aklt_mps_overlap_eps(ql, q_m, qr);
            let (l2, l0, l1) = exact_aklt_overlap_analytic_sq(ql, q_m, qr);
            let e_ana = l2.max(l0).max(l1).sqrt();
            assert!(
                (e_mat - e_ana).abs() < 1e-12,
                "64D overlap matrix must match Bell-basis analytical formula"
            );
            eps_sup = eps_sup.max(e_mat);
        }
    }

    // 2. Minimum local block gap across ALL interior & terminal block configurations:
    //    Interior block: length s + m (s + m - 1 bonds).
    //    If weighted_overlap: left (m-1) bonds have weight 1/2, middle (s - m + 1) bonds weight 1,
    //    right (m-1) bonds weight 1/2. Sum of weighted blocks <= 1 * H_L for EVERY L!
    //    Terminal right-end block for remainder length s' in 1..=s has length s' + m:
    //    left (m-1) bonds weight 1/2, remaining s' bonds weight 1 (no block to its right!).
    //    First block (length s + m) has right (m-1) bonds weight 1/2 and left s bonds weight 1
    //    (which >= interior block weights, so its gap >= interior block gap!).
    let mut min_blk_gap = f64::INFINITY;

    // Check interior block (length s + m)
    let n_int = step_s + overlap_m;
    let basis_int = build_su2_basis(n_int);
    let mut h_int: BTreeMap<usize, DMatrix<f64>> = basis_int
        .hw
        .iter()
        .map(|(&j, u)| (j, DMatrix::<f64>::zeros(u.ncols(), u.ncols())))
        .collect();
    for bond in 0..(n_int - 1) {
        let w = if weighted_overlap && (bond < overlap_m - 1 || bond >= step_s) {
            0.5
        } else {
            1.0
        };
        let hb = reduce_bond_su2(&h_aklt, bond, &basis_int);
        for (j, mat) in &hb {
            *h_int.get_mut(j).unwrap() += mat * w;
        }
    }
    let mut zero_deg = 0usize;
    for (&j, mat) in &h_int {
        let (evs, _) = eigh_matrix(mat);
        for &ev in &evs {
            if ev > 1e-10 {
                min_blk_gap = min_blk_gap.min(ev);
            } else {
                zero_deg += 2 * j + 1;
            }
        }
    }
    assert_eq!(zero_deg, 4, "AKLT weighted block must have exact 4D kernel");

    // Check terminal remainder blocks of length s' + m for s' = 1..step_s
    if weighted_overlap {
        for s_rem in 1..step_s {
            let n_rem = s_rem + overlap_m;
            let basis_rem = build_su2_basis(n_rem);
            let mut h_rem: BTreeMap<usize, DMatrix<f64>> = basis_rem
                .hw
                .iter()
                .map(|(&j, u)| (j, DMatrix::<f64>::zeros(u.ncols(), u.ncols())))
                .collect();
            for bond in 0..(n_rem - 1) {
                let w = if bond < overlap_m - 1 { 0.5 } else { 1.0 };
                let hb = reduce_bond_su2(&h_aklt, bond, &basis_rem);
                for (j, mat) in &hb {
                    *h_rem.get_mut(j).unwrap() += mat * w;
                }
            }
            let mut zdeg = 0usize;
            for (&j, mat) in &h_rem {
                let (evs, _) = eigh_matrix(mat);
                for &ev in &evs {
                    if ev > 1e-10 {
                        min_blk_gap = min_blk_gap.min(ev);
                    } else {
                        zdeg += 2 * j + 1;
                    }
                }
            }
            assert_eq!(zdeg, 4);
        }
    }

    // 3. Explicitly verify ALL short open chains L = 2..(s + m) so the uniform lower bound
    //    holds for EVERY finite chain length L >= 2 (not only L >= s + m)!
    let mut short_min_gap = f64::INFINITY;
    for l_short in 2..n_int {
        let basis_sh = build_su2_basis(l_short);
        let mut h_sh: BTreeMap<usize, DMatrix<f64>> = basis_sh
            .hw
            .iter()
            .map(|(&j, u)| (j, DMatrix::<f64>::zeros(u.ncols(), u.ncols())))
            .collect();
        for bond in 0..(l_short - 1) {
            let hb = reduce_bond_su2(&h_aklt, bond, &basis_sh);
            for (j, mat) in &hb {
                *h_sh.get_mut(j).unwrap() += mat;
            }
        }
        let mut zdeg = 0usize;
        for (&j, mat) in &h_sh {
            let (evs, _) = eigh_matrix(mat);
            for &ev in &evs {
                if ev > 1e-10 {
                    short_min_gap = short_min_gap.min(ev);
                } else {
                    zdeg += 2 * j + 1;
                }
            }
        }
        assert_eq!(zdeg, 4, "Short open AKLT chain L={l_short} must have exact 4D kernel");
    }

    let denom = if weighted_overlap { 1.0 } else { 2.0 };
    let factor = (1.0 - std::f64::consts::SQRT_2 * eps_sup).max(0.0);
    let bound = ((min_blk_gap / denom) * factor * factor).min(short_min_gap);

    MartingaleGapCert {
        overlap_sites_m: overlap_m,
        step_sites_s: step_s,
        block_sites: n_int,
        weighted_overlap,
        eps_uniform_all_lr: eps_sup,
        min_block_gap_2p2: min_blk_gap,
        short_chains_min_gap_2p2: short_min_gap,
        uniform_open_gap_lower_2p2: bound,
    }
}
