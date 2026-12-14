#![forbid(unsafe_code)]

//! Exact `SU(2)`-invariant MPS variational ground states (`D = 2, 4, 6, 8`),
//! structural `D = 4` non-injectivity verification, telescoping-gauge parent SDP
//! no-go table, and joint convex SDP local unitary disentangler back to 4D AKLT
//! (including strictly finite-depth 4-layer brick-wall orthogonal circuits).

use std::collections::BTreeMap;

use nalgebra::{DMatrix, DVector};
use serde::Serialize;

use crate::rksb_sdp::{build_telescoping_gauge_blocks, solve_block_sdp};
use crate::su2_aklt::{
    build_su2_basis, eigh_matrix, h_bond, lift_su2, mat_axpy, operator_norm, reduce_bond_su2,
    reduce_contiguous_su2, reduce_su2, two_site_projectors, Su2Basis,
};

/// Exact Clebsch-Gordan `<j1, m1; 1, m2 | j, m1 + m2>` supporting half-integer `j1, m1, j`
/// passed as doubled integers `two_j1, two_m1, two_j`.
fn cg_half_int_1(two_j1: i32, two_m1: i32, m2: i32, two_j: i32) -> f64 {
    let two_m = two_m1 + 2 * m2;
    if two_m1.abs() > two_j1 || m2.abs() > 1 || two_m.abs() > two_j || two_j < 0 {
        return 0.0;
    }
    if two_j1 == 0 {
        return if two_j == 2 && two_m1 == 0 && two_m == 2 * m2 {
            1.0
        } else {
            0.0
        };
    }
    let jf = (two_j1 as f64) * 0.5;
    let mf = (two_m as f64) * 0.5;
    if two_j == two_j1 + 2 {
        match m2 {
            1 => ((jf + mf) * (jf + mf + 1.0) / ((2.0 * jf + 1.0) * (2.0 * jf + 2.0))).sqrt(),
            0 => ((jf - mf + 1.0) * (jf + mf + 1.0) / ((2.0 * jf + 1.0) * (jf + 1.0))).sqrt(),
            -1 => ((jf - mf) * (jf - mf + 1.0) / ((2.0 * jf + 1.0) * (2.0 * jf + 2.0))).sqrt(),
            _ => 0.0,
        }
    } else if two_j == two_j1 {
        match m2 {
            1 => -((jf + mf) * (jf - mf + 1.0) / (2.0 * jf * (jf + 1.0))).sqrt(),
            0 => mf / (jf * (jf + 1.0)).sqrt(),
            -1 => ((jf - mf) * (jf + mf + 1.0) / (2.0 * jf * (jf + 1.0))).sqrt(),
            _ => 0.0,
        }
    } else if two_j == two_j1 - 2 {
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

/// Wigner-Eckart basis tensors `T[(a, b)][s]` for virtual spin blocks given as doubled spins `two_spins`.
struct MpsBasis {
    bond_dim: usize,
    blocks: BTreeMap<(usize, usize), [DMatrix<f64>; 3]>,
}

fn build_su2_mps_blocks(two_spins: &[i32]) -> MpsBasis {
    let mut offsets: Vec<(usize, usize, i32)> = Vec::new();
    let mut cur = 0usize;
    for &tj in two_spins {
        let d = (tj + 1) as usize;
        offsets.push((cur, cur + d, tj));
        cur += d;
    }
    let bond_dim = cur;
    let s_vals = [1i32, 0i32, -1i32];
    let mut blocks = BTreeMap::new();
    for (a, &(a0, a1, tja)) in offsets.iter().enumerate() {
        for (b, &(b0, b1, tjb)) in offsets.iter().enumerate() {
            if (tja - tjb).abs() <= 2 && (tja + tjb) >= 2 {
                let mut mats = [
                    DMatrix::<f64>::zeros(bond_dim, bond_dim),
                    DMatrix::<f64>::zeros(bond_dim, bond_dim),
                    DMatrix::<f64>::zeros(bond_dim, bond_dim),
                ];
                for (s_idx, &s) in s_vals.iter().enumerate() {
                    for ia in 0..(a1 - a0) {
                        let tma = tja - 2 * (ia as i32);
                        for ib in 0..(b1 - b0) {
                            let tmb = tjb - 2 * (ib as i32);
                            if tmb + 2 * s == tma {
                                mats[s_idx][(a0 + ia, b0 + ib)] = cg_half_int_1(tjb, tmb, s, tja);
                            }
                        }
                    }
                }
                blocks.insert((a, b), mats);
            }
        }
    }
    MpsBasis { bond_dim, blocks }
}

fn assemble_mps(basis: &MpsBasis, c_mat: &[Vec<f64>]) -> [DMatrix<f64>; 3] {
    let d = basis.bond_dim;
    let mut a_ten = [
        DMatrix::<f64>::zeros(d, d),
        DMatrix::<f64>::zeros(d, d),
        DMatrix::<f64>::zeros(d, d),
    ];
    for (&(a, b), mats) in &basis.blocks {
        let coeff = c_mat[a][b];
        if coeff != 0.0 {
            for s in 0..3 {
                mat_axpy(&mut a_ten[s], coeff, &mats[s]);
            }
        }
    }
    a_ten
}

/// Verifies exact `SU(2)` intertwining `[S_virt^alpha, A^s] = sum S_phys[s', s] A^{s'}` to `< 1e-11`.
fn verify_mps_su2(a_ten: &[DMatrix<f64>; 3], two_spins: &[i32]) {
    let d = a_ten[0].nrows();
    let inv_s2 = std::f64::consts::FRAC_1_SQRT_2;
    let mut sx_p = DMatrix::<f64>::zeros(3, 3);
    sx_p[(0, 1)] = inv_s2;
    sx_p[(1, 0)] = inv_s2;
    sx_p[(1, 2)] = inv_s2;
    sx_p[(2, 1)] = inv_s2;
    let mut sz_p = DMatrix::<f64>::zeros(3, 3);
    sz_p[(0, 0)] = 1.0;
    sz_p[(2, 2)] = -1.0;

    let mut sx_v = DMatrix::<f64>::zeros(d, d);
    let mut sz_v = DMatrix::<f64>::zeros(d, d);
    let mut off = 0usize;
    for &tj in two_spins {
        let jf = (tj as f64) * 0.5;
        let dim = (tj + 1) as usize;
        for i in 0..dim {
            let m = jf - (i as f64);
            sz_v[(off + i, off + i)] = m;
            if i + 1 < dim {
                let val = 0.5 * (jf * (jf + 1.0) - m * (m - 1.0)).sqrt();
                sx_v[(off + i, off + i + 1)] = val;
                sx_v[(off + i + 1, off + i)] = val;
            }
        }
        off += dim;
    }

    for (sp, sv) in [(&sz_p, &sz_v), (&sx_p, &sx_v)] {
        let mut max_err = 0.0f64;
        for s in 0..3 {
            let rhs = sv * &a_ten[s] - &a_ten[s] * sv;
            let mut lhs1 = DMatrix::<f64>::zeros(d, d);
            let mut lhs2 = DMatrix::<f64>::zeros(d, d);
            for sp_idx in 0..3 {
                mat_axpy(&mut lhs1, sp[(s, sp_idx)], &a_ten[sp_idx]);
                mat_axpy(&mut lhs2, sp[(sp_idx, s)], &a_ten[sp_idx]);
            }
            let err = (lhs1 - &rhs).norm().min((lhs2 - &rhs).norm());
            max_err = max_err.max(err);
        }
        assert!(max_err < 1e-11, "MPS failed SU(2) intertwining: err={max_err:.3e}");
    }
}

/// Fast `O(D^3)` energy evaluation via `E(R) = sum_s A[s] R A[s]^T` power iteration
/// (used inside Nelder-Mead without constructing `D^2 x D^2` matrices or calling Schur QR).
fn mps_energy_fast(a_ten: &[DMatrix<f64>; 3], h_2site: &DMatrix<f64>) -> f64 {
    let d = a_ten[0].nrows();
    let mut r_mat = DMatrix::<f64>::identity(d, d);
    let mut l_mat = DMatrix::<f64>::identity(d, d);
    let mut eta1 = 1.0f64;

    for iter in 0..150 {
        let mut nr = DMatrix::<f64>::zeros(d, d);
        let mut nl = DMatrix::<f64>::zeros(d, d);
        for s in 0..3 {
            nr += &a_ten[s] * &r_mat * a_ten[s].transpose();
            nl += a_ten[s].transpose() * &l_mat * &a_ten[s];
        }
        let rn = nr.norm();
        let ln = nl.norm();
        if rn < 1e-14 || ln < 1e-14 || !rn.is_finite() || !ln.is_finite() {
            return 1e9;
        }
        eta1 = rn;
        nr /= rn;
        nl /= ln;
        // Damped mixing eliminates any period-2 oscillation immediately while preserving the positive fixed point!
        let next_r = (&nr + &r_mat) * 0.5;
        let next_l = (&nl + &l_mat) * 0.5;
        let nr_n = next_r.norm().max(1e-15);
        let nl_n = next_l.norm().max(1e-15);
        let next_r = next_r / nr_n;
        let next_l = next_l / nl_n;
        let diff = (&next_r - &r_mat).norm() + (&next_l - &l_mat).norm();
        r_mat = next_r;
        l_mat = next_l;
        if diff < 1e-11 && iter >= 4 {
            break;
        }
    }

    let mut norm = 0.0;
    for i in 0..d {
        for j in 0..d {
            norm += l_mat[(i, j)] * r_mat[(i, j)];
        }
    }
    if norm.abs() < 1e-12 {
        return 1e9;
    }
    if norm < 0.0 {
        l_mat = -l_mat;
        norm = -norm;
    }
    l_mat /= norm;

    // Exact eigenvalue eta_chk = <L | E(R)>
    let mut er = DMatrix::<f64>::zeros(d, d);
    for s in 0..3 {
        er += &a_ten[s] * &r_mat * a_ten[s].transpose();
    }
    let mut eta_chk = 0.0;
    for i in 0..d {
        for j in 0..d {
            eta_chk += l_mat[(i, j)] * er[(i, j)];
        }
    }
    if eta_chk.abs() < 1e-12 {
        let _ = eta1;
        return 1e9;
    }

    let mut a2_list = Vec::with_capacity(9);
    for s1 in 0..3 {
        for s2 in 0..3 {
            a2_list.push(&a_ten[s1] * &a_ten[s2]);
        }
    }
    let mut num = 0.0;
    for a in 0..9 {
        for b in 0..9 {
            let c = h_2site[(a, b)];
            if c.abs() > 1e-15 {
                let m = &a2_list[a] * &r_mat * a2_list[b].transpose();
                let mut tr = 0.0;
                for i in 0..d {
                    for j in 0..d {
                        tr += l_mat[(i, j)] * m[(i, j)];
                    }
                }
                num += c * tr;
            }
        }
    }
    num / (eta_chk * eta_chk)
}

/// Computes exact `L = inf` MPS energy density `<h_2site>` and subleading transfer ratio `|eta_2 / eta_1|`
/// using exact `O(D^3)` deflated power iteration (zero `D^2 x D^2` Schur QR degeneracy stalls!).
fn mps_transfer_and_energy(a_ten: &[DMatrix<f64>; 3], h_2site: &DMatrix<f64>) -> (f64, f64) {
    let d = a_ten[0].nrows();
    let mut r_mat = DMatrix::<f64>::identity(d, d);
    let mut l_mat = DMatrix::<f64>::identity(d, d);
    for iter in 0..250 {
        let mut nr = DMatrix::<f64>::zeros(d, d);
        let mut nl = DMatrix::<f64>::zeros(d, d);
        for s in 0..3 {
            nr += &a_ten[s] * &r_mat * a_ten[s].transpose();
            nl += a_ten[s].transpose() * &l_mat * &a_ten[s];
        }
        let rn = nr.norm();
        let ln = nl.norm();
        if rn < 1e-14 || ln < 1e-14 || !rn.is_finite() || !ln.is_finite() {
            return (1e9, 1.0);
        }
        let next_r = (&(nr / rn) + &r_mat) * 0.5;
        let next_l = (&(nl / ln) + &l_mat) * 0.5;
        let nr_n = next_r.norm().max(1e-15);
        let nl_n = next_l.norm().max(1e-15);
        let next_r = next_r / nr_n;
        let next_l = next_l / nl_n;
        let diff = (&next_r - &r_mat).norm() + (&next_l - &l_mat).norm();
        r_mat = next_r;
        l_mat = next_l;
        if diff < 1e-13 && iter >= 4 {
            break;
        }
    }
    let mut norm = 0.0;
    for i in 0..d {
        for j in 0..d {
            norm += l_mat[(i, j)] * r_mat[(i, j)];
        }
    }
    if norm.abs() < 1e-12 {
        return (1e9, 1.0);
    }
    if norm < 0.0 {
        l_mat = -l_mat;
        norm = -norm;
    }
    l_mat /= norm;

    let mut er = DMatrix::<f64>::zeros(d, d);
    for s in 0..3 {
        er += &a_ten[s] * &r_mat * a_ten[s].transpose();
    }
    let mut eta1 = 0.0;
    for i in 0..d {
        for j in 0..d {
            eta1 += l_mat[(i, j)] * er[(i, j)];
        }
    }
    if eta1.abs() < 1e-12 {
        return (1e9, 1.0);
    }

    // Deflated power iteration for |eta_2 / eta_1| across deterministic traceless seeds (all SU(2) channels!)
    let mut best_ratio = 0.0f64;
    for seed_kind in 0..3 {
        let mut x = DMatrix::<f64>::zeros(d, d);
        for i in 0..d {
            for j in 0..d {
                x[(i, j)] = match seed_kind {
                    0 => if i == j { (i as f64) - 0.5 * ((d - 1) as f64) } else { 0.0 },
                    1 => if i + 1 == j { 1.0 } else if j + 1 == i { 1.0 } else { 0.0 },
                    _ => ((i * 7 + j * 13 + 1) as f64).sin(),
                };
            }
        }
        // Deflate dominant eigenvector: x <- x - <L | x> R
        let mut ov = 0.0;
        for i in 0..d {
            for j in 0..d {
                ov += l_mat[(i, j)] * x[(i, j)];
            }
        }
        mat_axpy(&mut x, -ov, &r_mat);
        let xn = x.norm();
        if xn < 1e-12 {
            continue;
        }
        x /= xn;
        let mut ratio = 0.0;
        for _ in 0..160 {
            let mut ex = DMatrix::<f64>::zeros(d, d);
            for s in 0..3 {
                ex += &a_ten[s] * &x * a_ten[s].transpose();
            }
            let mut ov2 = 0.0;
            for i in 0..d {
                for j in 0..d {
                    ov2 += l_mat[(i, j)] * ex[(i, j)];
                }
            }
            mat_axpy(&mut ex, -ov2, &r_mat);
            let exn = ex.norm();
            if exn < 1e-14 {
                ratio = 0.0;
                break;
            }
            ratio = exn / eta1.abs();
            x = ex / exn;
        }
        best_ratio = best_ratio.max(ratio);
    }

    let e = mps_energy_fast(a_ten, h_2site);
    (e, best_ratio)
}

/// Deterministic Nelder-Mead optimizer for low-dimensional smooth variational MPS energies.
fn nelder_mead<F: Fn(&[f64]) -> f64>(f: F, x0: &[f64], step: f64, max_iter: usize) -> (Vec<f64>, f64) {
    let n = x0.len();
    let mut simplex: Vec<(Vec<f64>, f64)> = Vec::with_capacity(n + 1);
    simplex.push((x0.to_vec(), f(x0)));
    for i in 0..n {
        let mut p = x0.to_vec();
        p[i] += step;
        let val = f(&p);
        simplex.push((p, val));
    }

    for _ in 0..max_iter {
        simplex.sort_by(|a, b| a.1.total_cmp(&b.1));
        if (simplex[n].1 - simplex[0].1).abs() < 1e-9 {
            break;
        }
        // Centroid of best n points
        let mut cent = vec![0.0f64; n];
        for i in 0..n {
            for j in 0..n {
                cent[j] += simplex[i].0[j] / (n as f64);
            }
        }
        let worst = &simplex[n].0;
        let xr: Vec<f64> = (0..n).map(|j| cent[j] + (cent[j] - worst[j])).collect();
        let fr = f(&xr);
        if fr < simplex[0].1 {
            let xe: Vec<f64> = (0..n).map(|j| cent[j] + 2.0 * (xr[j] - cent[j])).collect();
            let fe = f(&xe);
            if fe < fr {
                simplex[n] = (xe, fe);
            } else {
                simplex[n] = (xr, fr);
            }
        } else if fr < simplex[n - 1].1 {
            simplex[n] = (xr, fr);
        } else {
            let xc: Vec<f64> = if fr < simplex[n].1 {
                (0..n).map(|j| cent[j] + 0.5 * (xr[j] - cent[j])).collect()
            } else {
                (0..n).map(|j| cent[j] + 0.5 * (worst[j] - cent[j])).collect()
            };
            let fc = f(&xc);
            if fc < fr.min(simplex[n].1) {
                simplex[n] = (xc, fc);
            } else {
                let best = simplex[0].0.clone();
                for i in 1..=n {
                    for j in 0..n {
                        simplex[i].0[j] = best[j] + 0.5 * (simplex[i].0[j] - best[j]);
                    }
                    simplex[i].1 = f(&simplex[i].0);
                }
            }
        }
    }
    simplex.sort_by(|a, b| a.1.total_cmp(&b.1));
    simplex[0].clone()
}

/// Optimizes variational `L = inf` `SU(2)`-invariant injective MPS for `h(lambda)`.
fn optimize_su2_mps(two_spins: &[i32], lambda: f64) -> ([DMatrix<f64>; 3], f64, f64) {
    let basis = build_su2_mps_blocks(two_spins);
    let h = h_bond(lambda);

    if two_spins == [1] {
        let a = assemble_mps(&basis, &[vec![1.0]]);
        verify_mps_su2(&a, two_spins);
        let (e, r) = mps_transfer_and_energy(&a, &h);
        return (a, e, r);
    }

    if two_spins == [1, 3] {
        let mut best_e = f64::INFINITY;
        let mut best_a = None;
        let mut best_r = 1.0;
        for &sign in &[1.0f64, -1.0f64] {
            for &init in &[
                [0.3, 0.2],
                [0.5, -0.3],
                [0.8, 0.5],
                [0.15, -0.1],
            ] {
                let (x, _) = nelder_mead(
                    |p| {
                        let c = vec![vec![1.0, p[0]], vec![sign * p[0], p[1]]];
                        let a = assemble_mps(&basis, &c);
                        mps_energy_fast(&a, &h)
                    },
                    &init,
                    0.15,
                    450,
                );
                let c = vec![vec![1.0, x[0]], vec![sign * x[0], x[1]]];
                let a = assemble_mps(&basis, &c);
                let (e, r) = mps_transfer_and_energy(&a, &h);
                if e < best_e {
                    best_e = e;
                    best_r = r;
                    best_a = Some(a);
                }
            }
        }
        let a = best_a.unwrap();
        verify_mps_su2(&a, two_spins);
        return (a, best_e, best_r);
    }

    if two_spins == [1, 1, 3] {
        let mut best_e = f64::INFINITY;
        let mut best_a = None;
        let mut best_r = 1.0;
        for &sign in &[1.0f64, -1.0f64] {
            for &init in &[
                [0.1, -0.3, 0.4, 0.25, -0.2],
                [0.0, 0.4, 0.5, -0.3, 0.3],
                [0.2, -0.5, 0.35, 0.15, -0.4],
            ] {
                let (x, _) = nelder_mead(
                    |p| {
                        let c = vec![
                            vec![1.0, p[0], p[2]],
                            vec![p[0], p[1], p[3]],
                            vec![sign * p[2], sign * p[3], p[4]],
                        ];
                        let a = assemble_mps(&basis, &c);
                        mps_energy_fast(&a, &h)
                    },
                    &init,
                    0.15,
                    600,
                );
                let c = vec![
                    vec![1.0, x[0], x[2]],
                    vec![x[0], x[1], x[3]],
                    vec![sign * x[2], sign * x[3], x[4]],
                ];
                let a = assemble_mps(&basis, &c);
                let (e, r) = mps_transfer_and_energy(&a, &h);
                if e < best_e {
                    best_e = e;
                    best_r = r;
                    best_a = Some(a);
                }
            }
        }
        let a = best_a.unwrap();
        verify_mps_su2(&a, two_spins);
        return (a, best_e, best_r);
    }

    panic!("Unsupported virtual spin specification");
}

struct MpsSubspace {
    dim_total: usize,
    min_sv: f64,
    s_basis: BTreeMap<usize, DMatrix<f64>>,
    q_basis: BTreeMap<usize, DMatrix<f64>>,
}

fn mps_subspace_projector(a_ten: &[DMatrix<f64>; 3], k_sites: usize, basis_k: &Su2Basis) -> MpsSubspace {
    let d = a_ten[0].nrows();
    let d2 = d * d;
    let mut cur: Vec<DMatrix<f64>> = a_ten.to_vec();
    for _ in 1..k_sites {
        let mut next = Vec::with_capacity(cur.len() * 3);
        for m in &cur {
            for s in 0..3 {
                next.push(m * &a_ten[s]);
            }
        }
        cur = next;
    }
    let dim_k = 3usize.pow(k_sites as u32);
    let mut m_full = DMatrix::<f64>::zeros(dim_k, d2);
    for (row, mat) in cur.iter().enumerate() {
        for i in 0..d {
            for j in 0..d {
                m_full[(row, i * d + j)] = mat[(i, j)];
            }
        }
    }
    let svd_full = m_full.clone().svd(false, false);
    let svs_full = &svd_full.singular_values;
    let max_sv = svs_full.iter().copied().fold(0.0f64, f64::max).max(1e-30);
    let pos_svs: Vec<f64> = svs_full
        .iter()
        .copied()
        .filter(|&v| v > 1e-10 * max_sv)
        .collect();
    let rank_full = pos_svs.len();
    let min_sv = if rank_full > 0 {
        pos_svs.iter().copied().fold(f64::INFINITY, f64::min) / max_sv
    } else {
        0.0
    };

    let mut s_basis = BTreeMap::new();
    let mut q_basis = BTreeMap::new();
    let mut dim_check = 0usize;

    for (&j, u_j) in &basis_k.hw {
        let m_j = u_j.transpose() * &m_full; // mult_J x d2
        let mm = &m_j * m_j.transpose();
        let (evs, evecs) = eigh_matrix(&mm);
        let mult = u_j.ncols();
        let s_cols: Vec<usize> = (0..mult)
            .filter(|&i| evs[i] > 1e-13 * max_sv * max_sv)
            .collect();
        let q_cols: Vec<usize> = (0..mult)
            .filter(|&i| evs[i] <= 1e-13 * max_sv * max_sv)
            .collect();
        let mut sm = DMatrix::<f64>::zeros(mult, s_cols.len());
        for (out_c, &in_c) in s_cols.iter().enumerate() {
            sm.set_column(out_c, &evecs.column(in_c));
        }
        let mut qm = DMatrix::<f64>::zeros(mult, q_cols.len());
        for (out_c, &in_c) in q_cols.iter().enumerate() {
            qm.set_column(out_c, &evecs.column(in_c));
        }
        dim_check += (2 * j + 1) * s_cols.len();
        s_basis.insert(j, sm);
        q_basis.insert(j, qm);
    }
    assert_eq!(dim_check, rank_full, "SU(2) subspace dim mismatch");
    MpsSubspace {
        dim_total: rank_full,
        min_sv,
        s_basis,
        q_basis,
    }
}

/// Orthonormalized gauge directions `D_orth[J][g]` on `k_sites`.
fn build_orth_gauge(
    k_sites: usize,
    basis_k: &Su2Basis,
    basis_km1: &Su2Basis,
) -> (usize, BTreeMap<usize, Vec<DMatrix<f64>>>) {
    let (n_g, d_blocks) = build_telescoping_gauge_blocks(k_sites, basis_k, basis_km1);
    let js_k: Vec<usize> = basis_k.hw.keys().copied().collect();
    let total_entries: usize = js_k.iter().map(|j| basis_k.hw[j].ncols().pow(2)).sum();
    let mut stacked = DMatrix::<f64>::zeros(n_g, total_entries);
    for g in 0..n_g {
        let mut off = 0usize;
        for &j in &js_k {
            let mat = &d_blocks[&j][g];
            let d = mat.nrows();
            for r in 0..d {
                for c in 0..d {
                    stacked[(g, off + r * d + c)] = mat[(r, c)];
                }
            }
            off += d * d;
        }
    }
    let gram = &stacked * stacked.transpose();
    let (evs, vecs) = eigh_matrix(&gram);
    let max_ev = evs.last().copied().unwrap_or(0.0).max(1.0);
    let pos: Vec<usize> = (0..n_g).filter(|&i| evs[i] > 1e-14 * max_ev).collect();
    let rank = pos.len();
    let mut t_mat = DMatrix::<f64>::zeros(n_g, rank);
    for (out_c, &in_c) in pos.iter().enumerate() {
        let inv_s = 1.0 / evs[in_c].sqrt();
        for r in 0..n_g {
            t_mat[(r, out_c)] = vecs[(r, in_c)] * inv_s;
        }
    }

    let mut d_orth = BTreeMap::new();
    for &j in &js_k {
        let d = basis_k.hw[&j].ncols();
        let mut list = Vec::with_capacity(rank);
        for k in 0..rank {
            let mut acc = DMatrix::<f64>::zeros(d, d);
            for g in 0..n_g {
                let coeff = t_mat[(g, k)];
                if coeff.abs() > 1e-15 {
                    mat_axpy(&mut acc, coeff, &d_blocks[&j][g]);
                }
            }
            list.push((&acc + acc.transpose()) * 0.5);
        }
        d_orth.insert(j, list);
    }
    (rank, d_orth)
}

/// One row of the MPS telescoping-gauge parent no-go table.
#[derive(Debug, Clone, Serialize)]
pub struct MpsNoGoRow {
    pub family: String,
    pub bond_dim: usize,
    pub lambda: f64,
    pub e_mps_inf: f64,
    pub eta2_ratio: f64,
    pub k_sites: usize,
    pub dim_sk: usize,
    pub target_d2: usize,
    pub min_sv: f64,
    pub eps_diag: f64,
    pub eps_proj: f64,
    pub eps_full: Option<f64>,
    pub e0_opt: f64,
    pub parent_open_gap_l_kplus2: Option<f64>,
    pub eps_over_parent_gap: Option<f64>,
}

fn solve_mps_telescoping_sdp(
    _k_sites: usize,
    lambda: f64,
    basis_k: &Su2Basis,
    d_orth: &BTreeMap<usize, Vec<DMatrix<f64>>>,
    n_g: usize,
    sub: &MpsSubspace,
    include_full_a: bool,
) -> (f64, f64, Option<f64>, f64, Option<BTreeMap<usize, DMatrix<f64>>>) {
    let js_k: Vec<usize> = basis_k.hw.keys().copied().collect();
    let h = h_bond(lambda);
    let h_loc = reduce_bond_su2(&h, 0, basis_k);
    let active: Vec<usize> = js_k
        .iter()
        .copied()
        .filter(|j| sub.s_basis[j].ncols() > 0)
        .collect();

    // 1. eps_diag: min || V^T (h_loc - e0 I + D(g)) V ||_op
    let mut ds_map: BTreeMap<usize, Vec<DMatrix<f64>>> = BTreeMap::new();
    let mut hs_map: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    let mut tot_ds = 0usize;
    for &j in &active {
        let vj = &sub.s_basis[&j];
        let dj = vj.ncols();
        tot_ds += dj * dj;
        let hs = vj.transpose() * &h_loc[&j] * vj;
        hs_map.insert(j, (&hs + hs.transpose()) * 0.5);
        let dlist: Vec<DMatrix<f64>> = (0..n_g)
            .map(|g| {
                let m = vj.transpose() * &d_orth[&j][g] * vj;
                (&m + m.transpose()) * 0.5
            })
            .collect();
        ds_map.insert(j, dlist);
    }
    let mut mg = DMatrix::<f64>::zeros(n_g, tot_ds);
    for g in 0..n_g {
        let mut off = 0usize;
        for &j in &active {
            let m = &ds_map[&j][g];
            let d = m.nrows();
            for r in 0..d {
                for c in 0..d {
                    mg[(g, off + r * d + c)] = m[(r, c)];
                }
            }
            off += d * d;
        }
    }
    let gram_d = &mg * mg.transpose();
    let (evs_d, vecs_d) = eigh_matrix(&gram_d);
    let max_d = evs_d.last().copied().unwrap_or(0.0).max(1.0);
    let pos_d: Vec<usize> = (0..n_g).filter(|&i| evs_d[i] > 1e-14 * max_d).collect();
    let rg_d = pos_d.len();
    let mut tg_d = DMatrix::<f64>::zeros(n_g, rg_d);
    for (out_c, &in_c) in pos_d.iter().enumerate() {
        let inv_s = 1.0 / evs_d[in_c].sqrt();
        for r in 0..n_g {
            tg_d[(r, out_c)] = vecs_d[(r, in_c)] * inv_s;
        }
    }
    let m_diag = 2 + rg_d;
    let mut c_diag = vec![0.0; m_diag];
    c_diag[0] = 1.0;
    let mut f0_diag = Vec::new();
    let mut f_diag = Vec::new();
    for &j in &active {
        let dj = sub.s_basis[&j].ncols();
        let eye = DMatrix::<f64>::identity(dj, dj);
        let mut dz = Vec::with_capacity(rg_d);
        for k in 0..rg_d {
            let mut acc = DMatrix::<f64>::zeros(dj, dj);
            for g in 0..n_g {
                let coeff = tg_d[(g, k)];
                if coeff.abs() > 1e-15 {
                    mat_axpy(&mut acc, coeff, &ds_map[&j][g]);
                }
            }
            dz.push((&acc + acc.transpose()) * 0.5);
        }
        f0_diag.push(hs_map[&j].clone());
        let mut fp = Vec::with_capacity(m_diag);
        fp.push(eye.clone());
        fp.push(-&eye);
        for m in &dz {
            fp.push(m.clone());
        }
        f_diag.push(fp);

        f0_diag.push(-&hs_map[&j]);
        let mut fm = Vec::with_capacity(m_diag);
        fm.push(eye.clone());
        fm.push(eye);
        for m in &dz {
            fm.push(-m);
        }
        f_diag.push(fm);
    }
    let mut y0_diag = vec![0.0; m_diag];
    y0_diag[0] = 5.0;
    let sol_diag = solve_block_sdp(&c_diag, &f0_diag, &f_diag, Some(&y0_diag), 1e-8, 35);
    let eps_diag = sol_diag.y[0];

    // 2. eps_proj: min || (h_loc - e0 I + D(g)) V ||_op
    let mut dv_map: BTreeMap<usize, Vec<DMatrix<f64>>> = BTreeMap::new();
    let mut hv_map: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    let mut tot_dv = 0usize;
    for &j in &active {
        let vj = &sub.s_basis[&j];
        let nr = basis_k.hw[&j].ncols();
        let nc = vj.ncols();
        tot_dv += nr * nc;
        hv_map.insert(j, &h_loc[&j] * vj);
        let dlist: Vec<DMatrix<f64>> = (0..n_g).map(|g| &d_orth[&j][g] * vj).collect();
        dv_map.insert(j, dlist);
    }
    let mut mv = DMatrix::<f64>::zeros(n_g, tot_dv);
    for g in 0..n_g {
        let mut off = 0usize;
        for &j in &active {
            let m = &dv_map[&j][g];
            for r in 0..m.nrows() {
                for c in 0..m.ncols() {
                    mv[(g, off + r * m.ncols() + c)] = m[(r, c)];
                }
            }
            off += m.nrows() * m.ncols();
        }
    }
    let gram_v = &mv * mv.transpose();
    let (evs_v, vecs_v) = eigh_matrix(&gram_v);
    let max_v = evs_v.last().copied().unwrap_or(0.0).max(1.0);
    let pos_v: Vec<usize> = (0..n_g).filter(|&i| evs_v[i] > 1e-14 * max_v).collect();
    let rg_v = pos_v.len();
    let mut tg_v = DMatrix::<f64>::zeros(n_g, rg_v);
    for (out_c, &in_c) in pos_v.iter().enumerate() {
        let inv_s = 1.0 / evs_v[in_c].sqrt();
        for r in 0..n_g {
            tg_v[(r, out_c)] = vecs_v[(r, in_c)] * inv_s;
        }
    }
    let m_proj = 2 + rg_v;
    let mut c_proj = vec![0.0; m_proj];
    c_proj[0] = 1.0;
    let mut f0_proj = Vec::new();
    let mut f_proj = Vec::new();
    for &j in &active {
        let nr = basis_k.hw[&j].ncols();
        let nc = sub.s_basis[&j].ncols();
        let sz = nr + nc;
        let mut b0 = DMatrix::<f64>::zeros(sz, sz);
        b0.view_mut((0, nr), (nr, nc)).copy_from(&hv_map[&j]);
        b0.view_mut((nr, 0), (nc, nr))
            .copy_from(&hv_map[&j].transpose());
        f0_proj.push(b0);

        let mut fb = Vec::with_capacity(m_proj);
        fb.push(DMatrix::<f64>::identity(sz, sz));
        let mut f_e0 = DMatrix::<f64>::zeros(sz, sz);
        f_e0.view_mut((0, nr), (nr, nc))
            .copy_from(&(-&sub.s_basis[&j]));
        f_e0.view_mut((nr, 0), (nc, nr))
            .copy_from(&(-sub.s_basis[&j].transpose()));
        fb.push(f_e0);

        for k in 0..rg_v {
            let mut acc = DMatrix::<f64>::zeros(nr, nc);
            for g in 0..n_g {
                let coeff = tg_v[(g, k)];
                if coeff.abs() > 1e-15 {
                    mat_axpy(&mut acc, coeff, &dv_map[&j][g]);
                }
            }
            let mut fk = DMatrix::<f64>::zeros(sz, sz);
            fk.view_mut((0, nr), (nr, nc)).copy_from(&acc);
            fk.view_mut((nr, 0), (nc, nr)).copy_from(&acc.transpose());
            fb.push(fk);
        }
        f_proj.push(fb);
    }
    let mut y0_proj = vec![0.0; m_proj];
    y0_proj[0] = 5.0;
    let sol_proj = solve_block_sdp(&c_proj, &f0_proj, &f_proj, Some(&y0_proj), 1e-8, 35);
    let eps_proj = sol_proj.y[0];
    let e0_proj = sol_proj.y[1];

    if !include_full_a {
        return (eps_diag, eps_proj, None, e0_proj, None);
    }

    // 3. Full SDP with A = Q B Q^T >= 0
    let mut b_params: Vec<(usize, usize, usize)> = Vec::new();
    for &j in &js_k {
        let qj = sub.q_basis[&j].ncols();
        for a in 0..qj {
            for b in a..qj {
                b_params.push((j, a, b));
            }
        }
    }
    let n_b = b_params.len();
    let m_full = 2 + n_g + n_b;
    let mut b_idx_map: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
    for (idx, &key) in b_params.iter().enumerate() {
        b_idx_map.insert(key, 2 + n_g + idx);
    }

    let mut c_full = vec![0.0; m_full];
    c_full[0] = 1.0;
    let mut f0_full = Vec::new();
    let mut f_full = Vec::new();

    for &j in &js_k {
        let dj = basis_k.hw[&j].ncols();
        let eye = DMatrix::<f64>::identity(dj, dj);
        let qj_mat = &sub.q_basis[&j];
        let qj = qj_mat.ncols();

        f0_full.push(h_loc[&j].clone());
        f0_full.push(-&h_loc[&j]);
        let mut fp = vec![DMatrix::<f64>::zeros(dj, dj); m_full];
        let mut fm = vec![DMatrix::<f64>::zeros(dj, dj); m_full];
        fp[0] = eye.clone();
        fp[1] = -&eye;
        fm[0] = eye.clone();
        fm[1] = eye;
        for g in 0..n_g {
            fp[2 + g] = d_orth[&j][g].clone();
            fm[2 + g] = -&d_orth[&j][g];
        }
        for a in 0..qj {
            for b in a..qj {
                let idx = b_idx_map[&(j, a, b)];
                let qa = qj_mat.column(a);
                let qb = qj_mat.column(b);
                let eab = if a == b {
                    &qa * qa.transpose()
                } else {
                    &qa * qb.transpose() + &qb * qa.transpose()
                };
                fp[idx] = -&eab;
                fm[idx] = eab;
            }
        }
        f_full.push(fp);
        f_full.push(fm);

        if qj > 0 {
            f0_full.push(DMatrix::<f64>::zeros(qj, qj));
            let mut fb_pos = vec![DMatrix::<f64>::zeros(qj, qj); m_full];
            for a in 0..qj {
                for b in a..qj {
                    let idx = b_idx_map[&(j, a, b)];
                    fb_pos[idx][(a, b)] = 1.0;
                    fb_pos[idx][(b, a)] = 1.0;
                }
            }
            f_full.push(fb_pos);
        }
    }

    let mut y0_full = vec![0.0; m_full];
    y0_full[0] = 10.0;
    for &j in &js_k {
        let qj = sub.q_basis[&j].ncols();
        for a in 0..qj {
            y0_full[b_idx_map[&(j, a, a)]] = 1.0;
        }
    }
    let sol_full = solve_block_sdp(&c_full, &f0_full, &f_full, Some(&y0_full), 1e-7, 35);
    let eps_full = sol_full.y[0];
    let e0_full = sol_full.y[1];

    let mut a_blocks = BTreeMap::new();
    for &j in &js_k {
        let qj_mat = &sub.q_basis[&j];
        let qj = qj_mat.ncols();
        if qj == 0 {
            a_blocks.insert(j, DMatrix::<f64>::zeros(basis_k.hw[&j].ncols(), basis_k.hw[&j].ncols()));
            continue;
        }
        let mut bj = DMatrix::<f64>::zeros(qj, qj);
        for a in 0..qj {
            for b in a..qj {
                let val = sol_full.y[b_idx_map[&(j, a, b)]];
                bj[(a, b)] = val;
                bj[(b, a)] = val;
            }
        }
        a_blocks.insert(j, qj_mat * bj * qj_mat.transpose());
    }
    (eps_diag, eps_proj, Some(eps_full), e0_full, Some(a_blocks))
}

fn check_parent_open_gap(
    a_blocks: &BTreeMap<usize, DMatrix<f64>>,
    basis_k: &Su2Basis,
    extra_sites: usize,
) -> (usize, f64) {
    let k = basis_k.n_sites;
    let a_full = lift_su2(a_blocks, basis_k);
    let l = k + extra_sites;
    let basis_l = build_su2_basis(l);
    let mut h_blocks: BTreeMap<usize, DMatrix<f64>> = basis_l
        .hw
        .iter()
        .map(|(&j, u)| (j, DMatrix::<f64>::zeros(u.ncols(), u.ncols())))
        .collect();
    for j_shift in 0..=extra_sites {
        let blk = reduce_contiguous_su2(&a_full, j_shift, k, &basis_l);
        for (&j, mat) in &blk {
            let sym = (mat + mat.transpose()) * 0.5;
            *h_blocks.get_mut(&j).unwrap() += sym;
        }
    }
    let mut min_pos = f64::INFINITY;
    let mut zero_deg = 0usize;
    for (&j, mat) in &h_blocks {
        let (evs, _) = eigh_matrix(mat);
        for &ev in &evs {
            if ev > 1e-7 {
                min_pos = min_pos.min(ev);
            } else {
                zero_deg += 2 * j + 1;
            }
        }
    }
    (zero_deg, min_pos)
}

/// Complete MPS parent no-go summary including `D = 4` non-injectivity witness.
#[derive(Debug, Clone, Serialize)]
pub struct MpsNoGoSuite {
    pub d4_dim_s4: usize,
    pub d4_target_d2: usize,
    pub d4_structurally_non_injective: bool,
    pub rows: Vec<MpsNoGoRow>,
}

/// Runs the `D = 4` non-injectivity proof + `D = 2, 6, 8` telescoping-gauge no-go table.
pub fn run_mps_nogo_suite(full_mode: bool) -> MpsNoGoSuite {
    let basis_3 = build_su2_basis(3);
    let basis_4 = build_su2_basis(4);
    let basis_2 = build_su2_basis(2);
    let basis_5 = if full_mode {
        Some(build_su2_basis(5))
    } else {
        None
    };

    // 1. D = 4 (1/2 + 1/2) structural non-injectivity witness
    let b4 = build_su2_mps_blocks(&[1, 1]);
    let a4 = assemble_mps(&b4, &[vec![1.0, 0.3], vec![0.7, -0.5]]);
    let sub4 = mps_subspace_projector(&a4, 4, &basis_4);

    // Precompute orthonormal gauge bases
    let (ng3, d_orth_3) = build_orth_gauge(3, &basis_3, &basis_2);
    let (ng4, d_orth_4) = build_orth_gauge(4, &basis_4, &basis_3);
    let g5 = basis_5
        .as_ref()
        .map(|b5| build_orth_gauge(5, b5, &basis_4));

    let mut rows = Vec::new();
    let specs: Vec<(&str, Vec<i32>, Vec<f64>, Vec<usize>)> = if full_mode {
        vec![
            ("D=2 (1/2)", vec![1], vec![0.25, 1.0], vec![3, 4, 5]),
            ("D=6 (1/2+3/2)", vec![1, 3], vec![0.25, 0.5, 1.0], vec![4, 5]),
            ("D=8 (1/2+1/2+3/2)", vec![1, 1, 3], vec![1.0], vec![4, 5]),
        ]
    } else {
        vec![
            ("D=2 (1/2)", vec![1], vec![1.0], vec![3, 4]),
            ("D=6 (1/2+3/2)", vec![1, 3], vec![1.0], vec![4]),
            ("D=8 (1/2+1/2+3/2)", vec![1, 1, 3], vec![1.0], vec![4]),
        ]
    };

    for (label, two_spins, lambdas, ks) in specs {
        let d_dim: usize = two_spins.iter().map(|&tj| (tj + 1) as usize).sum();
        for lam in lambdas {
            let (a_ten, e_inf, eta2) = optimize_su2_mps(&two_spins, lam);
            for &k in &ks {
                let (bk, d_orth, ng) = match k {
                    3 => (&basis_3, &d_orth_3, ng3),
                    4 => (&basis_4, &d_orth_4, ng4),
                    5 => {
                        let (n5, ref d5) = g5.as_ref().unwrap();
                        (basis_5.as_ref().unwrap(), d5, *n5)
                    }
                    _ => unreachable!(),
                };
                let sub = mps_subspace_projector(&a_ten, k, bk);
                let n_b: usize = bk
                    .hw
                    .keys()
                    .map(|j| {
                        let q = sub.q_basis[j].ncols();
                        q * (q + 1) / 2
                    })
                    .sum();
                let run_full = (2 + ng + n_b) <= 280;
                let (eps_diag, eps_proj, eps_full, e0_opt, a_blocks_opt) =
                    solve_mps_telescoping_sdp(k, lam, bk, d_orth, ng, &sub, run_full);

                let (parent_gap, ratio) = if let Some(ref ab) = a_blocks_opt {
                    if (k == 3 && d_dim == 2) || (k == 4 && d_dim == 6) {
                        let (deg, g_chain) = check_parent_open_gap(ab, bk, 2);
                        assert_eq!(deg, d_dim * d_dim);
                        let ef = eps_full.unwrap();
                        (Some(g_chain), Some(ef / g_chain))
                    } else {
                        (None, None)
                    }
                } else {
                    (None, None)
                };

                rows.push(MpsNoGoRow {
                    family: label.to_string(),
                    bond_dim: d_dim,
                    lambda: lam,
                    e_mps_inf: e_inf,
                    eta2_ratio: eta2,
                    k_sites: k,
                    dim_sk: sub.dim_total,
                    target_d2: d_dim * d_dim,
                    min_sv: sub.min_sv,
                    eps_diag,
                    eps_proj,
                    eps_full,
                    e0_opt,
                    parent_open_gap_l_kplus2: parent_gap,
                    eps_over_parent_gap: ratio,
                });
            }
        }
    }

    MpsNoGoSuite {
        d4_dim_s4: sub4.dim_total,
        d4_target_d2: 16,
        d4_structurally_non_injective: sub4.dim_total < 16,
        rows,
    }
}

/// Result of the joint convex SDP local unitary disentangler back to 4D AKLT
/// + exact `L = 8` unitary and strictly finite-depth 4-layer brick-wall circuit verification.
#[derive(Debug, Clone, Serialize)]
pub struct UnitaryDisentanglerResult {
    pub raw_k5_eps: f64,
    pub r3_k5_eps: f64,
    pub r3_drop_factor: f64,
    pub r4_k5_eps: f64,
    pub r4_drop_factor: f64,
    pub r4_generator_op_norm: f64,
    pub l8_lam005_energy_drop: f64,
    pub l8_lam005_variance_drop: f64,
    pub l8_lam100_energy_drop: f64,
    pub l8_lam100_variance_drop: f64,
    pub l8_bw4_lam005_energy_drop: f64,
    pub l8_bw4_lam005_variance_drop: f64,
    pub l8_bw4_lam100_energy_drop: f64,
    pub l8_bw4_lam100_variance_drop: f64,
}

fn reflection_perm(r: usize) -> Vec<usize> {
    let d = 3usize.pow(r as u32);
    let mut perm = vec![0usize; d];
    for idx in 0..d {
        let mut tmp = idx;
        let mut rev = 0usize;
        for _ in 0..r {
            rev = rev * 3 + (tmp % 3);
            tmp /= 3;
        }
        perm[idx] = rev;
    }
    perm
}

/// Builds orthonormal basis of reflection-even real antisymmetric `SU(2)`-invariant `r`-site operators.
fn even_antisym_su2_basis(r: usize) -> Vec<DMatrix<f64>> {
    let basis_r = build_su2_basis(r);
    let d_r = 3usize.pow(r as u32);
    let perm = reflection_perm(r);
    let mut raw_ops: Vec<DMatrix<f64>> = Vec::new();

    for (&jr, ur) in &basis_r.hw {
        let dr = ur.ncols();
        let jri = jr as i32;
        for a in 0..dr {
            for b in (a + 1)..dr {
                let mut full = DMatrix::<f64>::zeros(d_r, d_r);
                for m in -jri..=jri {
                    let um = &basis_r.states[&(jr, m)];
                    let ua = um.column(a);
                    let ub = um.column(b);
                    full += &ua * ub.transpose() - &ub * ua.transpose();
                }
                // Reflection-even projection
                let mut ev = DMatrix::<f64>::zeros(d_r, d_r);
                for i in 0..d_r {
                    for j in 0..d_r {
                        ev[(i, j)] = 0.5 * (full[(i, j)] + full[(perm[i], perm[j])]);
                    }
                }
                if ev.norm() > 1e-10 {
                    raw_ops.push(ev);
                }
            }
        }
    }

    if raw_ops.is_empty() {
        return Vec::new();
    }
    // Orthonormalize in Frobenius norm via Gram matrix
    let n_raw = raw_ops.len();
    let mut flat = DMatrix::<f64>::zeros(n_raw, d_r * d_r);
    for (idx, op) in raw_ops.iter().enumerate() {
        for i in 0..d_r {
            for j in 0..d_r {
                flat[(idx, i * d_r + j)] = op[(i, j)];
            }
        }
    }
    let gram = &flat * flat.transpose();
    let (evs, vecs) = eigh_matrix(&gram);
    let max_ev = evs.last().copied().unwrap_or(0.0).max(1e-30);
    let mut out = Vec::new();
    for k in 0..n_raw {
        if evs[k] > 1e-13 * max_ev {
            let inv_s = 1.0 / evs[k].sqrt();
            let mut op = DMatrix::<f64>::zeros(d_r, d_r);
            for i in 0..n_raw {
                let coeff = vecs[(i, k)] * inv_s;
                if coeff.abs() > 1e-15 {
                    mat_axpy(&mut op, coeff, &raw_ops[i]);
                }
            }
            out.push(op);
        }
    }
    out
}

fn comm_2_r_density(op2: &DMatrix<f64>, opr: &DMatrix<f64>, r: usize) -> DMatrix<f64> {
    let k = r + 1;
    let d_k = 3usize.pow(k as u32);
    let mut res = DMatrix::<f64>::zeros(d_k, d_k);
    // delta = -1: op2 on [0, 1], opr on [1..r]
    let a0 = crate::su2_aklt::embed_contiguous(op2, 0, 2, k);
    let b1 = crate::su2_aklt::embed_contiguous(opr, 1, r, k);
    res += &a0 * &b1 - &b1 * &a0;
    // delta = 0..r-1: op2 on [d, d+1], opr on [0..r-1]
    let b0 = crate::su2_aklt::embed_contiguous(opr, 0, r, k);
    for d in 0..r {
        let ad = crate::su2_aklt::embed_contiguous(op2, d, 2, k);
        res += &ad * &b0 - &b0 * &ad;
    }
    (&res + res.transpose()) * 0.5
}

fn joint_sw1_sdp(
    r: usize,
    k: usize,
    basis_k: &Su2Basis,
    d_orth: &BTreeMap<usize, Vec<DMatrix<f64>>>,
    n_g: usize,
    s_basis: &BTreeMap<usize, DMatrix<f64>>,
    basis_r: &[DMatrix<f64>],
) -> (f64, DMatrix<f64>, f64) {
    let ops = two_site_projectors();
    let h0 = &ops.p2 * 2.0;
    let v0 = -&ops.p0;
    let active: Vec<usize> = basis_k
        .hw
        .keys()
        .copied()
        .filter(|j| s_basis[j].ncols() > 0)
        .collect();
    let v_k = reduce_bond_su2(&v0, 0, basis_k);
    let hv: BTreeMap<usize, DMatrix<f64>> = active
        .iter()
        .map(|&j| (j, &v_k[&j] * &s_basis[&j]))
        .collect();

    let n_s = basis_r.len();
    let mut cv: BTreeMap<usize, Vec<DMatrix<f64>>> = active
        .iter()
        .map(|&j| (j, Vec::with_capacity(n_s)))
        .collect();
    for op_r in basis_r {
        let c_rp1 = comm_2_r_density(&h0, op_r, r);
        let c_red = if k == r + 1 {
            reduce_su2(&c_rp1, basis_k)
        } else {
            reduce_contiguous_su2(&c_rp1, 0, r + 1, basis_k)
        };
        for &j in &active {
            cv.get_mut(&j).unwrap().push(&c_red[&j] * &s_basis[&j]);
        }
    }

    let dv: BTreeMap<usize, Vec<DMatrix<f64>>> = active
        .iter()
        .map(|&j| {
            let list = (0..n_g)
                .map(|g| &d_orth[&j][g] * &s_basis[&j])
                .collect();
            (j, list)
        })
        .collect();

    let n_all = 1 + n_g + n_s;
    let total_dim: usize = active
        .iter()
        .map(|j| basis_k.hw[j].ncols() * s_basis[j].ncols())
        .sum();
    let mut m_all = DMatrix::<f64>::zeros(n_all, total_dim);
    let write_row = |mat: &mut DMatrix<f64>, row: usize, blocks: &BTreeMap<usize, DMatrix<f64>>| {
        let mut off = 0usize;
        for &j in &active {
            let b = &blocks[&j];
            for rr in 0..b.nrows() {
                for cc in 0..b.ncols() {
                    mat[(row, off + rr * b.ncols() + cc)] = b[(rr, cc)];
                }
            }
            off += b.nrows() * b.ncols();
        }
    };
    let neg_s: BTreeMap<usize, DMatrix<f64>> = active
        .iter()
        .map(|&j| (j, -&s_basis[&j]))
        .collect();
    write_row(&mut m_all, 0, &neg_s);
    for g in 0..n_g {
        let blk: BTreeMap<usize, DMatrix<f64>> = active
            .iter()
            .map(|&j| (j, dv[&j][g].clone()))
            .collect();
        write_row(&mut m_all, 1 + g, &blk);
    }
    for s in 0..n_s {
        let blk: BTreeMap<usize, DMatrix<f64>> = active
            .iter()
            .map(|&j| (j, cv[&j][s].clone()))
            .collect();
        write_row(&mut m_all, 1 + n_g + s, &blk);
    }

    let gram = &m_all * m_all.transpose();
    let (evs, vecs) = eigh_matrix(&gram);
    let max_ev = evs.last().copied().unwrap_or(0.0).max(1.0);
    let pos: Vec<usize> = (0..n_all).filter(|&i| evs[i] > 1e-14 * max_ev).collect();
    let rk = pos.len();
    let mut t_mat = DMatrix::<f64>::zeros(n_all, rk);
    for (out_c, &in_c) in pos.iter().enumerate() {
        let inv_s = 1.0 / evs[in_c].sqrt();
        for row in 0..n_all {
            t_mat[(row, out_c)] = vecs[(row, in_c)] * inv_s;
        }
    }

    let m_vars = 1 + rk;
    let mut c_obj = vec![0.0; m_vars];
    c_obj[0] = 1.0;
    let mut f0_list = Vec::new();
    let mut f_list = Vec::new();

    for &j in &active {
        let nr = basis_k.hw[&j].ncols();
        let nc = s_basis[&j].ncols();
        let sz = nr + nc;
        let mut b0 = DMatrix::<f64>::zeros(sz, sz);
        b0.view_mut((0, nr), (nr, nc)).copy_from(&hv[&j]);
        b0.view_mut((nr, 0), (nc, nr))
            .copy_from(&hv[&j].transpose());
        f0_list.push(b0);

        let mut fb = Vec::with_capacity(m_vars);
        fb.push(DMatrix::<f64>::identity(sz, sz));
        for col in 0..rk {
            let mut acc = DMatrix::<f64>::zeros(nr, nc);
            let c0 = t_mat[(0, col)];
            if c0.abs() > 1e-15 {
                mat_axpy(&mut acc, -c0, &s_basis[&j]);
            }
            for g in 0..n_g {
                let cg = t_mat[(1 + g, col)];
                if cg.abs() > 1e-15 {
                    mat_axpy(&mut acc, cg, &dv[&j][g]);
                }
            }
            for s in 0..n_s {
                let cs = t_mat[(1 + n_g + s, col)];
                if cs.abs() > 1e-15 {
                    mat_axpy(&mut acc, cs, &cv[&j][s]);
                }
            }
            let mut fk = DMatrix::<f64>::zeros(sz, sz);
            fk.view_mut((0, nr), (nr, nc)).copy_from(&acc);
            fk.view_mut((nr, 0), (nc, nr)).copy_from(&acc.transpose());
            fb.push(fk);
        }
        f_list.push(fb);
    }

    let mut y0 = vec![0.0; m_vars];
    y0[0] = 5.0;
    let sol = solve_block_sdp(&c_obj, &f0_list, &f_list, Some(&y0), 1e-9, 40);
    let y_rest = DVector::from_column_slice(&sol.y[1..]);
    let raw_params = &t_mat * y_rest;
    let d_r = 3usize.pow(r as u32);
    let mut k_opt = DMatrix::<f64>::zeros(d_r, d_r);
    for s in 0..n_s {
        mat_axpy(&mut k_opt, raw_params[1 + n_g + s], &basis_r[s]);
    }
    let k_norm = operator_norm(&k_opt);
    (sol.y[0], k_opt, k_norm)
}

/// Sparse CSR matrix for fast `S_z = 0` periodic chain matrix-vector multiplies & Taylor exponentials.
pub struct SparseMat {
    pub n: usize,
    pub rows: Vec<Vec<(usize, f64)>>,
}

impl SparseMat {
    pub fn matvec(&self, x: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0f64; self.n];
        for (r, row) in self.rows.iter().enumerate() {
            let mut acc = 0.0;
            for &(c, v) in row {
                acc += v * x[c];
            }
            out[r] = acc;
        }
        out
    }

    /// Computes `exp(scale * A) * v` via adaptive Taylor series (exact to `< 1e-14` for skew-symmetric `A`).
    pub fn exp_apply(&self, scale: f64, v: &[f64], steps: usize) -> Vec<f64> {
        let dt = scale / (steps as f64);
        let mut cur = v.to_vec();
        for _ in 0..steps {
            let mut term = cur.clone();
            let mut sum = cur.clone();
            for k in 1..=28 {
                let next = self.matvec(&term);
                let factor = dt / (k as f64);
                let mut max_abs = 0.0f64;
                for i in 0..self.n {
                    let val = next[i] * factor;
                    term[i] = val;
                    sum[i] += val;
                    max_abs = max_abs.max(val.abs());
                }
                if max_abs < 1e-15 {
                    break;
                }
            }
            cur = sum;
        }
        cur
    }
}

/// Sorted `S_z = 0` basis state indices in `{0, 1, 2}^L` (digit sum equals `L`).
pub fn sz0_indices(l: usize) -> Vec<u64> {
    let mut prev: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
    prev.insert(0, vec![0]);
    for step in 0..l {
        let rem = l - step - 1;
        let mut next: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
        for (s_val, arr) in &prev {
            for d in 0..=2 {
                let ns = s_val + d;
                if ns <= l && ns + 2 * rem >= l {
                    let entry = next.entry(ns).or_default();
                    for &x in arr {
                        entry.push(x * 3 + (d as u64));
                    }
                }
            }
        }
        prev = next;
    }
    let mut out = prev.remove(&l).unwrap_or_default();
    out.sort_unstable();
    out
}

/// Embeds a periodic sum of `r`-site operators on given `shifts` into the `S_z = 0` sector of length `l`.
pub fn embed_r_site_sz0(
    op_r: &DMatrix<f64>,
    r: usize,
    shifts: &[usize],
    l: usize,
    idx_sz0: &[u64],
) -> SparseMat {
    let n_st = idx_sz0.len();
    let d_r = 3usize.pow(r as u32);
    let mut powers = vec![1u64; l];
    for pos in (0..(l - 1)).rev() {
        powers[pos] = powers[pos + 1] * 3;
    }
    let mut digits = vec![vec![0u8; l]; n_st];
    for (s_i, &code) in idx_sz0.iter().enumerate() {
        let mut tmp = code;
        for pos in (0..l).rev() {
            digits[s_i][pos] = (tmp % 3) as u8;
            tmp /= 3;
        }
    }
    let mut code_digits = vec![vec![0i64; r]; d_r];
    for c in 0..d_r {
        let mut tmp = c;
        for p in (0..r).rev() {
            code_digits[c][p] = (tmp % 3) as i64;
            tmp /= 3;
        }
    }
    let mut by_col: Vec<Vec<(usize, f64)>> = vec![Vec::new(); d_r];
    for a in 0..d_r {
        for b in 0..d_r {
            let v = op_r[(a, b)];
            if v.abs() > 1e-14 {
                by_col[b].push((a, v));
            }
        }
    }

    let mut rows_map: Vec<BTreeMap<usize, f64>> = vec![BTreeMap::new(); n_st];
    for &shift in shifts {
        let sites: Vec<usize> = (0..r).map(|p| (shift + p) % l).collect();
        for col in 0..n_st {
            let mut b_code = 0usize;
            for &site in &sites {
                b_code = b_code * 3 + (digits[col][site] as usize);
            }
            if by_col[b_code].is_empty() {
                continue;
            }
            let base_code = idx_sz0[col] as i64;
            let b_digs = &code_digits[b_code];
            for &(a_code, val) in &by_col[b_code] {
                let a_digs = &code_digits[a_code];
                let mut delta = 0i64;
                for p in 0..r {
                    delta += (a_digs[p] - b_digs[p]) * (powers[sites[p]] as i64);
                }
                let new_code = (base_code + delta) as u64;
                if let Ok(row) = idx_sz0.binary_search(&new_code) {
                    *rows_map[row].entry(col).or_insert(0.0) += val;
                }
            }
        }
    }

    let rows: Vec<Vec<(usize, f64)>> = rows_map
        .into_iter()
        .map(|m| m.into_iter().filter(|&(_, v)| v.abs() > 1e-15).collect())
        .collect();
    SparseMat { n: n_st, rows }
}

/// Deterministic restarted Lanczos lowest eigenvalue + eigenvector on a symmetric `SparseMat`.
pub fn lanczos_ground_state(mat: &SparseMat, max_steps: usize) -> (f64, Vec<f64>) {
    let n = mat.n;
    let mut v_start = vec![0.0f64; n];
    for i in 0..n {
        v_start[i] = ((i as f64 + 1.0) * 0.6180339887498949).sin() + 0.3;
    }
    let norm0 = v_start.iter().map(|x| x * x).sum::<f64>().sqrt();
    for x in &mut v_start {
        *x /= norm0;
    }

    let mut best_ev = f64::INFINITY;
    let mut best_vec = v_start;

    for _restart in 0..2 {
        let m = max_steps.min(n);
        let mut vs: Vec<Vec<f64>> = Vec::with_capacity(m);
        let mut alphas: Vec<f64> = Vec::with_capacity(m);
        let mut betas: Vec<f64> = Vec::with_capacity(m);

        vs.push(best_vec.clone());
        for k in 0..m {
            let mut w = mat.matvec(&vs[k]);
            if k > 0 {
                let b_prev = betas[k - 1];
                for i in 0..n {
                    w[i] -= b_prev * vs[k - 1][i];
                }
            }
            let alpha: f64 = w.iter().zip(vs[k].iter()).map(|(a, b)| a * b).sum();
            alphas.push(alpha);
            for i in 0..n {
                w[i] -= alpha * vs[k][i];
            }
            // Double Gram-Schmidt reorthogonalization for machine-precision Krylov basis
            for _pass in 0..2 {
                for j in 0..=k {
                    let dot: f64 = w.iter().zip(vs[j].iter()).map(|(a, b)| a * b).sum();
                    for i in 0..n {
                        w[i] -= dot * vs[j][i];
                    }
                }
            }
            let beta = w.iter().map(|x| x * x).sum::<f64>().sqrt();
            if beta < 1e-14 || k + 1 == m {
                break;
            }
            betas.push(beta);
            for x in &mut w {
                *x /= beta;
            }
            vs.push(w);
        }

        let k_dim = alphas.len();
        let mut tri = DMatrix::<f64>::zeros(k_dim, k_dim);
        for i in 0..k_dim {
            tri[(i, i)] = alphas[i];
            if i + 1 < k_dim {
                tri[(i, i + 1)] = betas[i];
                tri[(i + 1, i)] = betas[i];
            }
        }
        let (evs, evecs) = eigh_matrix(&tri);
        let mut psi = vec![0.0f64; n];
        for j in 0..k_dim {
            let coeff = evecs[(j, 0)];
            for i in 0..n {
                psi[i] += coeff * vs[j][i];
            }
        }
        let pnorm = psi.iter().map(|x| x * x).sum::<f64>().sqrt();
        for x in &mut psi {
            *x /= pnorm;
        }
        best_ev = evs[0];
        best_vec = psi;

        // Early stop if eigenvector residual is already < 1e-13
        let h_psi = mat.matvec(&best_vec);
        let res = (0..n)
            .map(|i| (h_psi[i] - best_ev * best_vec[i]).powi(2))
            .sum::<f64>()
            .sqrt();
        if res < 1e-13 {
            break;
        }
    }
    (best_ev, best_vec)
}

/// Runs the joint convex SDP local unitary disentangler (`r = 3, 4` on `k = 5`)
/// and verifies energy + variance reduction on `L = 8` (continuous exponential and 4-layer brick-wall).
pub fn run_unitary_disentangler_suite() -> UnitaryDisentanglerResult {
    let b2 = build_su2_mps_blocks(&[1]);
    let a_aklt = assemble_mps(&b2, &[vec![1.0]]);

    let basis_5 = build_su2_basis(5);
    let basis_4 = build_su2_basis(4);
    let (ng5, d_orth_5) = build_orth_gauge(5, &basis_5, &basis_4);
    let sub5 = mps_subspace_projector(&a_aklt, 5, &basis_5);

    // Raw k=5 projection error on D=2 AKLT at lambda=1
    let (_, raw_k5_eps, _, _, _) =
        solve_mps_telescoping_sdp(5, 1.0, &basis_5, &d_orth_5, ng5, &sub5, false);

    let b_r3 = even_antisym_su2_basis(3);
    let b_r4 = even_antisym_su2_basis(4);
    let (r3_k5_eps, _k3_opt, _n3) =
        joint_sw1_sdp(3, 5, &basis_5, &d_orth_5, ng5, &sub5.s_basis, &b_r3);
    let (r4_k5_eps, k4_opt, n4) =
        joint_sw1_sdp(4, 5, &basis_5, &d_orth_5, ng5, &sub5.s_basis, &b_r4);

    // Verify on L = 8 periodic ring (Sz = 0, dim = 1107)
    let l = 8usize;
    let idx8 = sz0_indices(l);
    let all_shifts: Vec<usize> = (0..l).collect();
    let ops = two_site_projectors();
    let h0_8 = embed_r_site_sz0(&(&ops.p2 * 2.0), 2, &all_shifts, l, &idx8);
    let v_8 = embed_r_site_sz0(&(-&ops.p0), 2, &all_shifts, l, &idx8);
    let (_e0_aklt, psi0) = lanczos_ground_state(&h0_8, 60);

    // Build continuous generator S4 and 4-layer brick-wall layers (disjoint 4-site gates per layer!)
    let s4_full = embed_r_site_sz0(&k4_opt, 4, &all_shifts, l, &idx8);
    let bw_layers: Vec<SparseMat> = (0..4)
        .map(|s| embed_r_site_sz0(&k4_opt, 4, &[s, s + 4], l, &idx8))
        .collect();

    let eval_lambda = |lam: f64| -> (f64, f64, f64, f64) {
        let h_lam = embed_r_site_sz0(&h_bond(lam), 2, &all_shifts, l, &idx8);
        let (e_ex_tot, _) = lanczos_ground_state(&h_lam, 70);
        let e_ex = e_ex_tot / (l as f64);

        let energy_and_var = |psi: &[f64]| -> (f64, f64) {
            let hp = h_lam.matvec(psi);
            let e_tot: f64 = psi.iter().zip(hp.iter()).map(|(a, b)| a * b).sum();
            let h2: f64 = hp.iter().map(|a| a * a).sum();
            let var_per_site = (h2 - e_tot * e_tot) / (l as f64);
            (e_tot / (l as f64), var_per_site)
        };

        let (e_raw, v_raw) = energy_and_var(&psi0);
        // Continuous unitary exp(+lam * S4) |psi0>
        let phi_cont = s4_full.exp_apply(lam, &psi0, 8);
        let (e_cont, v_cont) = energy_and_var(&phi_cont);
        // 4-layer strictly finite-depth brick-wall circuit
        let mut phi_bw = psi0.clone();
        for lay in &bw_layers {
            phi_bw = lay.exp_apply(lam, &phi_bw, 4);
        }
        let (e_bw, v_bw) = energy_and_var(&phi_bw);

        let _ = &v_8;
        (
            (e_raw - e_ex) / (e_cont - e_ex).max(1e-14),
            v_raw / v_cont.max(1e-14),
            (e_raw - e_ex) / (e_bw - e_ex).max(1e-14),
            v_raw / v_bw.max(1e-14),
        )
    };

    let (e_drop_005, v_drop_005, bw_e_drop_005, bw_drop_005) = eval_lambda(0.05);
    let (e_drop_100, v_drop_100, bw_e_drop_100, bw_drop_100) = eval_lambda(1.00);

    UnitaryDisentanglerResult {
        raw_k5_eps,
        r3_k5_eps,
        r3_drop_factor: raw_k5_eps / r3_k5_eps,
        r4_k5_eps,
        r4_drop_factor: raw_k5_eps / r4_k5_eps,
        r4_generator_op_norm: n4,
        l8_lam005_energy_drop: e_drop_005,
        l8_lam005_variance_drop: v_drop_005,
        l8_lam100_energy_drop: e_drop_100,
        l8_lam100_variance_drop: v_drop_100,
        l8_bw4_lam005_energy_drop: bw_e_drop_005,
        l8_bw4_lam005_variance_drop: bw_drop_005,
        l8_bw4_lam100_energy_drop: bw_e_drop_100,
        l8_bw4_lam100_variance_drop: bw_drop_100,
    }
}
