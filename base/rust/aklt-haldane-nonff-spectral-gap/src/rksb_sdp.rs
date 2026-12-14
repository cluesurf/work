#![forbid(unsafe_code)]

//! Deterministic Log-Barrier Newton / Path-Following block SDP solver,
//! Knabe / Gosset-Mozgunov weighted bounds, and exact `SU(2)`-reduced,
//! facially-reduced Rai-Kull-Schuch-Baccari (RKSB) LTI-SDP hierarchy for AKLT
//! with exact `BigRational` `LDL^T` and Weyl-residual certification.

use std::collections::BTreeMap;

use nalgebra::{Cholesky, DMatrix, DVector};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::Serialize;

use crate::su2_aklt::{
    build_su2_basis, eigh_matrix, mat_axpy, reduce_bond_su2, two_site_projectors, Su2Basis,
};

/// Result of a block SDP solve.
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
        // Symmetrize cleanly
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

            // Compute barrier gradient and Hessian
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

            // Regularized Cholesky solve for Newton step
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

            // Backtracking line search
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

/// Solves `min c^T y` subject to `F0_b + sum_k y_k F_{b,k} >= 0` for all blocks `b`,
/// running Phase I automatically if `y0` is not strictly feasible.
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
        // Phase I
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

/// Knabe / Gosset-Mozgunov weighted finite-size threshold row.
#[derive(Debug, Clone, Serialize)]
pub struct WeightedKnabeRow {
    pub n_sites: usize,
    pub knabe_p2: f64,
    pub knabe_2p2: f64,
    pub gm_sin_p2: f64,
    pub gm_sin_2p2: f64,
    pub gm_quad_p2: f64,
    pub gm_quad_2p2: f64,
}

/// Evaluates the rigorous weighted Knabe / Gosset-Mozgunov lower bound on `n_sites`
/// for `H = sum P^(2)_{i,i+1}`.
pub fn weighted_knabe_bound(n_sites: usize, weights: &[f64]) -> (f64, f64) {
    let m = weights.len();
    assert_eq!(m, n_sites - 1);
    let s_sum: f64 = weights.iter().sum();
    let w0: f64 = weights.iter().map(|w| w * w).sum();
    let w1: f64 = (0..(m - 1)).map(|j| weights[j] * weights[j + 1]).sum();
    for r in 2..m {
        let wr: f64 = (0..(m - r)).map(|j| weights[j] * weights[j + r]).sum();
        assert!(wr <= w1 + 1e-12, "Weight condition violated at r={r}");
    }

    let ops = two_site_projectors();
    let basis = build_su2_basis(n_sites);
    let mut b_blocks: BTreeMap<usize, DMatrix<f64>> = basis
        .hw
        .iter()
        .map(|(&j, u)| (j, DMatrix::<f64>::zeros(u.ncols(), u.ncols())))
        .collect();
    for (j_idx, &w) in weights.iter().enumerate() {
        let hb = reduce_bond_su2(&ops.p2, j_idx, &basis);
        for (j, mat) in &hb {
            *b_blocks.get_mut(j).unwrap() += mat * w;
        }
    }

    let mut min_pos = f64::INFINITY;
    let mut zero_count = 0usize;
    for (&j, mat) in &b_blocks {
        let (evs, _) = eigh_matrix(mat);
        for &ev in &evs {
            if ev > 1e-10 {
                min_pos = min_pos.min(ev);
            } else {
                zero_count += 2 * j + 1;
            }
        }
    }
    assert_eq!(zero_count, 4, "Expected 4 AKLT ground states");
    let bound = (s_sum * min_pos - (w0 - w1)) / w1;
    (min_pos, bound)
}

/// Evaluates Knabe, Gosset-Mozgunov sine, and Gosset-Mozgunov quadratic bounds across `n = 3..=max_n`.
pub fn run_knabe_gm_hierarchy(max_n: usize) -> Vec<WeightedKnabeRow> {
    let mut rows = Vec::new();
    for n in 3..=max_n {
        let m = n - 1;
        let w_knabe = vec![1.0f64; m];
        let (_, b_k) = weighted_knabe_bound(n, &w_knabe);
        let w_sin: Vec<f64> = (1..=m)
            .map(|j| (std::f64::consts::PI * (j as f64) / ((m + 1) as f64)).sin())
            .collect();
        let (_, b_sin) = weighted_knabe_bound(n, &w_sin);
        let w_quad: Vec<f64> = (1..=m).map(|j| (j * (m + 1 - j)) as f64).collect();
        let (_, b_q) = weighted_knabe_bound(n, &w_quad);
        rows.push(WeightedKnabeRow {
            n_sites: n,
            knabe_p2: b_k,
            knabe_2p2: 2.0 * b_k,
            gm_sin_p2: b_sin,
            gm_sin_2p2: 2.0 * b_sin,
            gm_quad_p2: b_q,
            gm_quad_2p2: 2.0 * b_q,
        });
    }
    rows
}

/// Exact `BigRational` `LDL^T` positive-definiteness check for a symmetric rational matrix.
/// Returns `Ok(min_pivot_f64)` if strictly positive definite, or `Err(index)` if a pivot is `<= 0`.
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

/// Converts a symmetric `f64` matrix to exact `BigRational` at denominator `scale`,
/// subtracting `margin_num / scale` from the diagonal (outward-conservative rounding!).
fn rational_sym_matrix(mat: &DMatrix<f64>, scale: i64, diag_shift_num: i64) -> Vec<Vec<BigRational>> {
    let n = mat.nrows();
    let den = BigInt::from(scale);
    let mut out = vec![vec![BigRational::zero(); n]; n];
    for r in 0..n {
        for c in r..n {
            let avg = 0.5 * (mat[(r, c)] + mat[(c, r)]);
            let num_i = (avg * (scale as f64)).round() as i64;
            let adj = if r == c { num_i - diag_shift_num } else { num_i };
            let q = BigRational::new(BigInt::from(adj), den.clone());
            out[r][c] = q.clone();
            out[c][r] = q;
        }
    }
    out
}

/// Builds the full-space `(G x I - I x G)` operator reduced onto `SU(2)` blocks of `n_sites`
/// for all symmetric `SU(2)`-invariant operators `G` on `n_sites - 1` sites.
pub fn build_telescoping_gauge_blocks(
    n_sites: usize,
    basis_n: &Su2Basis,
    basis_nm1: &Su2Basis,
) -> (usize, BTreeMap<usize, Vec<DMatrix<f64>>>) {
    let d_nm1 = 3usize.pow((n_sites - 1) as u32);
    let mut g_params: Vec<(usize, usize, usize)> = Vec::new();
    for (&jg, ug) in &basis_nm1.hw {
        let dg = ug.ncols();
        for a in 0..dg {
            for b in a..dg {
                g_params.push((jg, a, b));
            }
        }
    }
    let n_g = g_params.len();

    let mut d_blocks: BTreeMap<usize, Vec<DMatrix<f64>>> = BTreeMap::new();
    for (&j, u) in &basis_n.hw {
        d_blocks.insert(j, Vec::with_capacity(n_g));
        let _ = u;
    }

    for &(jg, a, b) in &g_params {
        // Construct G_full of size d_nm1 x d_nm1
        let mut g_full = DMatrix::<f64>::zeros(d_nm1, d_nm1);
        let jgi = jg as i32;
        for m in -jgi..=jgi {
            let um = &basis_nm1.states[&(jg, m)];
            let ua = um.column(a);
            let ub = um.column(b);
            if a == b {
                g_full += &ua * ua.transpose();
            } else {
                g_full += &ua * ub.transpose() + &ub * ua.transpose();
            }
        }

        // Apply (G x I - I x G) onto U_J for each J without building 3^n x 3^n!
        for (&j, u_j) in &basis_n.hw {
            let mult = u_j.ncols();
            let mut diff_u = DMatrix::<f64>::zeros(u_j.nrows(), mult);
            // (G x I) U_J: index (l * 3 + r)
            // Reshape U_J as (d_nm1, 3 * mult) -> g_full * U_left
            let mut u_left = DMatrix::<f64>::zeros(d_nm1, 3 * mult);
            for col in 0..mult {
                for l in 0..d_nm1 {
                    for s in 0..3 {
                        u_left[(l, col * 3 + s)] = u_j[(l * 3 + s, col)];
                    }
                }
            }
            let gu_l = &g_full * &u_left;
            for col in 0..mult {
                for l in 0..d_nm1 {
                    for s in 0..3 {
                        diff_u[(l * 3 + s, col)] += gu_l[(l, col * 3 + s)];
                    }
                }
            }

            // (I x G) U_J: index (s * d_nm1 + r)
            let mut u_right = DMatrix::<f64>::zeros(d_nm1, 3 * mult);
            for col in 0..mult {
                for s in 0..3 {
                    for r in 0..d_nm1 {
                        u_right[(r, col * 3 + s)] = u_j[(s * d_nm1 + r, col)];
                    }
                }
            }
            let gu_r = &g_full * &u_right;
            for col in 0..mult {
                for s in 0..3 {
                    for r in 0..d_nm1 {
                        diff_u[(s * d_nm1 + r, col)] -= gu_r[(r, col * 3 + s)];
                    }
                }
            }

            let m_diff = u_j.transpose() * diff_u;
            let sym = (&m_diff + m_diff.transpose()) * 0.5;
            d_blocks.get_mut(&j).unwrap().push(sym);
        }
    }

    (n_g, d_blocks)
}

/// Certified RKSB LTI-SDP result at cluster size `n_sites`.
#[derive(Debug, Clone, Serialize)]
pub struct RksbCertResult {
    pub n_sites: usize,
    pub sdp_vars: usize,
    pub delta_p2: f64,
    pub delta_2p2: f64,
    pub certified_outward_delta_p2: f64,
    pub certified_outward_delta_2p2: f64,
    pub min_eig_q: f64,
    pub min_eig_full: f64,
    pub max_ker_err: f64,
    pub weyl_residual_max: f64,
    pub weyl_certified_pd: bool,
    pub exact_rational_ldlt_verified: bool,
    pub newton_iters: usize,
}

/// Solves and independently certifies the `SU(2)`-reduced, facially-reduced
/// RKSB LTI-SDP at cluster size `n_sites` (`n = 3, 4, 5, 6`), including
/// exact `BigRational` `LDL^T` certification for `n <= 5` and Weyl Cholesky
/// residual certification for all `n`.
pub fn solve_rksb_aklt_sdp(n_sites: usize, run_rational_ldlt: bool) -> RksbCertResult {
    assert!(n_sites >= 3);
    let ops = two_site_projectors();
    let basis_n = build_su2_basis(n_sites);
    let basis_nm1 = build_su2_basis(n_sites - 1);
    let js_n: Vec<usize> = basis_n.hw.keys().copied().collect();

    let mut h_blocks: Vec<BTreeMap<usize, DMatrix<f64>>> = Vec::with_capacity(n_sites - 1);
    for j in 0..(n_sites - 1) {
        h_blocks.push(reduce_bond_su2(&ops.p2, j, &basis_n));
    }

    let mut k_basis: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    let mut q_basis: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    for &j in &js_n {
        let d = basis_n.hw[&j].ncols();
        let mut h_j = DMatrix::<f64>::zeros(d, d);
        for hb in &h_blocks {
            h_j += &hb[&j];
        }
        let (evs, evecs) = eigh_matrix(&h_j);
        let k_cols: Vec<usize> = (0..d).filter(|&i| evs[i] < 1e-10).collect();
        let q_cols: Vec<usize> = (0..d).filter(|&i| evs[i] >= 1e-10).collect();
        let mut km = DMatrix::<f64>::zeros(d, k_cols.len());
        for (out_c, &in_c) in k_cols.iter().enumerate() {
            km.set_column(out_c, &evecs.column(in_c));
        }
        let mut qm = DMatrix::<f64>::zeros(d, q_cols.len());
        for (out_c, &in_c) in q_cols.iter().enumerate() {
            qm.set_column(out_c, &evecs.column(in_c));
        }
        k_basis.insert(j, km);
        q_basis.insert(j, qm);
    }

    let mut m0_blocks: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    let mut h0_blocks: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    for &j in &js_n {
        let h0 = &h_blocks[0][&j];
        let h1 = &h_blocks[1][&j];
        let mut m = h0 * h0 + h0 * h1 + h1 * h0;
        for r in 2..(n_sites - 1) {
            m += (h0 * &h_blocks[r][&j]) * 2.0;
        }
        let m_sym = (&m + m.transpose()) * 0.5;
        m0_blocks.insert(j, m_sym);
        h0_blocks.insert(j, h0.clone());
    }

    let (n_g, d_blocks) = build_telescoping_gauge_blocks(n_sites, &basis_n, &basis_nm1);

    // Facial reduction: impose D(G) K_J = 0 for all J with non-empty K_J
    let mut eq_rows_count = 0usize;
    for &j in &js_n {
        let kj = &k_basis[&j];
        eq_rows_count += kj.nrows() * kj.ncols();
    }
    let mut a_eq = DMatrix::<f64>::zeros(eq_rows_count, n_g);
    let mut row_off = 0usize;
    for &j in &js_n {
        let kj = &k_basis[&j];
        if kj.ncols() == 0 {
            continue;
        }
        let nr = kj.nrows();
        let nc = kj.ncols();
        for g_idx in 0..n_g {
            let dk = &d_blocks[&j][g_idx] * kj;
            for r in 0..nr {
                for c in 0..nc {
                    a_eq[(row_off + r * nc + c, g_idx)] = dk[(r, c)];
                }
            }
        }
        row_off += nr * nc;
    }

    // Nullspace of a_eq via direct SVD (avoids squaring condition number!)
    let svd_eq = a_eq.clone().svd(false, true);
    let s_eq = &svd_eq.singular_values;
    let max_s_eq = s_eq.iter().copied().fold(0.0f64, f64::max).max(1.0);
    let rank_eq = s_eq.iter().filter(|&&v| v > 1e-10 * max_s_eq).count();
    let v_t_eq = svd_eq.v_t.expect("SVD v_t");
    // v_t_eq is min(rows, n_g) x n_g; if rows < n_g, augment nullspace via symmetric eigen of A_eq^T A_eq with 1e-14 tol!
    let n_null = if v_t_eq.nrows() == n_g {
        let n_free_raw = n_g - rank_eq;
        let mut mat = DMatrix::<f64>::zeros(n_g, n_free_raw);
        for (out_c, in_r) in (rank_eq..n_g).enumerate() {
            for g in 0..n_g {
                mat[(g, out_c)] = v_t_eq[(in_r, g)];
            }
        }
        mat
    } else {
        let ata = a_eq.transpose() * &a_eq;
        let (ata_evs, ata_vecs) = eigh_matrix(&ata);
        let max_ev_ata = ata_evs.last().copied().unwrap_or(0.0).max(1.0);
        let null_cols: Vec<usize> = (0..n_g)
            .filter(|&i| ata_evs[i] <= 1e-14 * max_ev_ata)
            .collect();
        let mut mat = DMatrix::<f64>::zeros(n_g, null_cols.len());
        for (out_c, &in_c) in null_cols.iter().enumerate() {
            mat.set_column(out_c, &ata_vecs.column(in_c));
        }
        mat
    };
    let n_free_raw = n_null.ncols();

    // Project D_blocks onto Q_J and N_null
    let mut active_js: Vec<usize> = Vec::new();
    let mut dq_raw: BTreeMap<usize, Vec<DMatrix<f64>>> = BTreeMap::new();
    let mut total_q_entries = 0usize;
    for &j in &js_n {
        let qj = &q_basis[&j];
        let dq = qj.ncols();
        if dq == 0 {
            continue;
        }
        active_js.push(j);
        total_q_entries += dq * dq;
        // First restrict each original d_blocks[j][g] to Q_J
        let orig_q: Vec<DMatrix<f64>> = (0..n_g)
            .map(|g| {
                let m = qj.transpose() * &d_blocks[&j][g] * qj;
                (&m + m.transpose()) * 0.5
            })
            .collect();
        let mut sub_list = Vec::with_capacity(n_free_raw);
        for f_idx in 0..n_free_raw {
            let mut acc = DMatrix::<f64>::zeros(dq, dq);
            for g in 0..n_g {
                let coeff = n_null[(g, f_idx)];
                if coeff.abs() > 1e-15 {
                    mat_axpy(&mut acc, coeff, &orig_q[g]);
                }
            }
            sub_list.push(acc);
        }
        dq_raw.insert(j, sub_list);
    }

    // Orthonormalize gauge directions on Q^perp via Gram matrix stacked * stacked^T
    let mut stacked = DMatrix::<f64>::zeros(n_free_raw, total_q_entries);
    for f_idx in 0..n_free_raw {
        let mut col_off = 0usize;
        for &j in &active_js {
            let mat = &dq_raw[&j][f_idx];
            let d = mat.nrows();
            for r in 0..d {
                for c in 0..d {
                    stacked[(f_idx, col_off + r * d + c)] = mat[(r, c)];
                }
            }
            col_off += d * d;
        }
    }
    let gram_g = &stacked * stacked.transpose();
    let (gg_evs, gg_vecs) = eigh_matrix(&gram_g);
    let max_gg = gg_evs.last().copied().unwrap_or(0.0).max(1.0);
    let pos_cols: Vec<usize> = (0..n_free_raw)
        .filter(|&i| gg_evs[i] > 1e-14 * max_gg)
        .collect();
    let rank_g = pos_cols.len();
    // T_orth has shape (n_free_raw, rank_g): columns are u_k / sqrt(ev_k)
    let mut t_orth = DMatrix::<f64>::zeros(n_free_raw, rank_g);
    for (out_c, &in_c) in pos_cols.iter().enumerate() {
        let inv_s = 1.0 / gg_evs[in_c].sqrt();
        for r in 0..n_free_raw {
            t_orth[(r, out_c)] = gg_vecs[(r, in_c)] * inv_s;
        }
    }
    // Orthonormal rows: vt_g = T_orth^T * stacked (shape rank_g x total_q_entries)
    let vt_g = t_orth.transpose() * &stacked;

    // Assemble SDP
    let m_vars = 1 + rank_g;
    let mut c_obj = vec![0.0f64; m_vars];
    c_obj[0] = -1.0;

    let mut f0_list = Vec::with_capacity(active_js.len());
    let mut f_list: Vec<Vec<DMatrix<f64>>> = Vec::with_capacity(active_js.len());

    let mut target_diff = DVector::<f64>::zeros(total_q_entries);
    let mut td_off = 0usize;

    for &j in &active_js {
        let qj = &q_basis[&j];
        let dq = qj.ncols();
        let m0_q = qj.transpose() * &m0_blocks[&j] * qj;
        let m0_q = (&m0_q + m0_q.transpose()) * 0.5;
        let h0_q = qj.transpose() * &h0_blocks[&j] * qj;
        let h0_q = (&h0_q + h0_q.transpose()) * 0.5;
        f0_list.push(m0_q);

        let mut fb = Vec::with_capacity(m_vars);
        fb.push(-&h0_q);
        for k in 0..rank_g {
            let mut acc = DMatrix::<f64>::zeros(dq, dq);
            for f_idx in 0..n_free_raw {
                let coeff = t_orth[(f_idx, k)];
                if coeff.abs() > 1e-15 {
                    mat_axpy(&mut acc, coeff, &dq_raw[&j][f_idx]);
                }
            }
            let sym = (&acc + acc.transpose()) * 0.5;
            fb.push(sym);
        }
        f_list.push(fb);

        // Compute target_diff = (1/(n-1)) H_n - h_0 on Q_J for explicit strictly feasible y0
        let mut h_avg = DMatrix::<f64>::zeros(basis_n.hw[&j].ncols(), basis_n.hw[&j].ncols());
        for hb in &h_blocks {
            h_avg += &hb[&j];
        }
        h_avg /= (n_sites - 1) as f64;
        h_avg -= &h0_blocks[&j];
        let td_j = qj.transpose() * h_avg * qj;
        for r in 0..dq {
            for c in 0..dq {
                target_diff[td_off + r * dq + c] = td_j[(r, c)];
            }
        }
        td_off += dq * dq;
    }

    let g_avg_coords = &vt_g * &target_diff;
    let res_check = (vt_g.transpose() * &g_avg_coords - &target_diff).norm();
    assert!(
        res_check < 1e-10,
        "Strictly feasible G_avg projection residual {res_check:.3e}"
    );

    let mut y0 = vec![0.0f64; m_vars];
    y0[0] = -20.0;
    for k in 0..rank_g {
        y0[1 + k] = 20.0 * g_avg_coords[k];
    }

    let sol = solve_block_sdp(&c_obj, &f0_list, &f_list, Some(&y0), 1e-9, 45);
    let delta_cert = sol.y[0];

    // Independent full-space verification & Weyl/BigRational outward certification!
    let y_g = DVector::from_column_slice(&sol.y[1..]);
    let g_raw = &n_null * (&t_orth * y_g);

    let mut max_ker_err = 0.0f64;
    let mut min_full_eig = f64::INFINITY;
    for &j in &js_n {
        let d = basis_n.hw[&j].ncols();
        let mut dg_j = DMatrix::<f64>::zeros(d, d);
        for g_idx in 0..n_g {
            let coeff = g_raw[g_idx];
            if coeff.abs() > 1e-16 {
                mat_axpy(&mut dg_j, coeff, &d_blocks[&j][g_idx]);
            }
        }
        let s_full = &m0_blocks[&j] - &h0_blocks[&j] * delta_cert + &dg_j;
        let s_full = (&s_full + s_full.transpose()) * 0.5;
        let kj = &k_basis[&j];
        if kj.ncols() > 0 {
            let err = (&s_full * kj).norm();
            max_ker_err = max_ker_err.max(err);
        }
        let (evs, _) = eigh_matrix(&s_full);
        if let Some(&first) = evs.first() {
            min_full_eig = min_full_eig.min(first);
        }
    }

    // Back off delta conservatively by 1e-6 (floor to 5 decimals) to certify STRICT PD on Q^perp
    // both via Weyl residual on Cholesky AND (for n <= 5) via exact BigRational LDL^T!
    let delta_outward = if delta_cert > 1e-5 {
        ((delta_cert - 1e-6) * 100_000.0).floor() / 100_000.0
    } else {
        0.0
    };
    let mut y_out = sol.y.clone();
    y_out[0] = delta_outward;
    let s_out_blocks = eval_blocks(&y_out, &f0_list, &f_list);

    let mut weyl_res_max = 0.0f64;
    let mut weyl_ok = delta_outward == 0.0;
    if delta_outward > 0.0 {
        weyl_ok = true;
        for s_blk in &s_out_blocks {
            if let Some(ch) = Cholesky::new(s_blk.clone()) {
                let l = ch.l();
                let llt = &l * l.transpose();
                let res = (s_blk - &llt).norm();
                let (evs_llt, _) = eigh_matrix(&llt);
                let lam_min_llt = evs_llt.first().copied().unwrap_or(0.0);
                weyl_res_max = weyl_res_max.max(res);
                if !(lam_min_llt > 10.0 * res && lam_min_llt > 0.0) {
                    weyl_ok = false;
                }
            } else {
                weyl_ok = false;
            }
        }
    }

    let mut rat_ok = false;
    if run_rational_ldlt && delta_outward > 0.0 {
        rat_ok = true;
        // Scale = 10^12; rounding each entry perturbs Frobenius norm by at most d / (2 * 10^12),
        // so subtracting diag_shift_num = (d + 2) guarantees exact rational matrix <= true matrix!
        let scale = 1_000_000_000_000i64;
        for s_blk in &s_out_blocks {
            let d = s_blk.nrows();
            let qmat = rational_sym_matrix(s_blk, scale, (d as i64) + 2);
            if exact_rational_ldlt_pd(d, &qmat).is_err() {
                rat_ok = false;
                break;
            }
        }
    }

    RksbCertResult {
        n_sites,
        sdp_vars: m_vars,
        delta_p2: delta_cert,
        delta_2p2: 2.0 * delta_cert,
        certified_outward_delta_p2: delta_outward,
        certified_outward_delta_2p2: 2.0 * delta_outward,
        min_eig_q: sol.min_eig,
        min_eig_full: min_full_eig,
        max_ker_err,
        weyl_residual_max: weyl_res_max,
        weyl_certified_pd: weyl_ok,
        exact_rational_ldlt_verified: rat_ok,
        newton_iters: sol.newton_iters,
    }
}
