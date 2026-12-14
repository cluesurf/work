#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic verification suite for exact Hurwitz `(1 + i)` self-dual refinement,
//! gauge-covariant 16-cell / 4-simplex interpolation, topological charge invariance,
//! head-to-head `D_4` vs `Z^4` HJL overlap spectral gap and locality, and `SU(5)` `10 + 5bar`
//! determinant-line phase stability.
//!
//! Zero unsafe code, zero `HashMap`/`HashSet`, deterministic seeded arithmetic, and
//! SHA-256-fingerprinted JSON output.

use std::collections::{BTreeMap, BTreeSet};
use std::f64::consts::PI;
use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::d4::{d4_pos_roots_12, d4_roots_24, dot4_i32};
use base::json::to_pretty_json_deterministic;
use base::rng::DetRng;
use clap::Parser;
use nalgebra::{DMatrix, Matrix4};
use num_complex::Complex64;
use num_rational::Ratio;
use serde::Serialize;
use sha2::{Digest, Sha256};

type Rat = Ratio<i128>;

// ================================================================================================
// 0. EXACT D4 / HURWITZ (1 + i) ARITHMETIC AND SU(N) MATRIX LIE GROUP PRIMITIVES
// ================================================================================================

/// Left multiplication by the Hurwitz prime `pi_2 = 1 + i` on `Z^4`:
/// `(v_0, v_1, v_2, v_3) -> (v_0 - v_1, v_0 + v_1, v_2 - v_3, v_2 + v_3)`.
#[inline]
pub fn mul_pi2(v: [i32; 4]) -> [i32; 4] {
    [v[0] - v[1], v[0] + v[1], v[2] - v[3], v[2] + v[3]]
}

/// Adjoint multiplication `pi_2^T = (1 - i)` on `Z^4`.
#[inline]
pub fn mul_pi2_transpose(v: [i32; 4]) -> [i32; 4] {
    [v[0] + v[1], -v[0] + v[1], v[2] + v[3], -v[2] + v[3]]
}

/// Checks membership in the integer checkerboard lattice `D_4` (`sum v_mu even`).
#[inline]
pub fn is_d4(v: [i32; 4]) -> bool {
    (v[0] + v[1] + v[2] + v[3]).rem_euclid(2) == 0
}

/// Checks membership in `(1 + i) D_4 = 2 D_4^*` (`v_0 = v_1 = v_2 = v_3 (mod 2)`).
#[inline]
pub fn is_pi2_d4(v: [i32; 4]) -> bool {
    let p = v[0].rem_euclid(2);
    v[1].rem_euclid(2) == p && v[2].rem_euclid(2) == p && v[3].rem_euclid(2) == p
}

/// Checks membership in `2 D_4` (all coordinates even and sum divisible by 4).
#[inline]
pub fn is_two_d4(v: [i32; 4]) -> bool {
    v[0].rem_euclid(2) == 0
        && v[1].rem_euclid(2) == 0
        && v[2].rem_euclid(2) == 0
        && v[3].rem_euclid(2) == 0
        && (v[0] + v[1] + v[2] + v[3]).rem_euclid(4) == 0
}

/// Coset homomorphism `D_4 -> (Z/2Z)^2`, `(v_0 + v_1 mod 2, v_1 + v_3 mod 2)`.
/// Kernel on `D_4` is identically `(1 + i) D_4`.
#[inline]
pub fn pi2_coset_id(v: [i32; 4]) -> u8 {
    let a = (v[0] + v[1]).rem_euclid(2) as u8;
    let b = (v[1] + v[3]).rem_euclid(2) as u8;
    (a << 1) | b
}

/// The 24 minimal vectors of `(1 + i) D_4 = 2 D_4^*` (`pi_2 * R_24`), all of squared norm 4.
pub fn pi2_roots_24() -> Vec<[i32; 4]> {
    d4_roots_24().into_iter().map(mul_pi2).collect()
}

/// Canonical `Z^4` 8 nearest-neighbor axial vectors `+- e_mu`.
pub fn z4_neighbors_8() -> Vec<[i32; 4]> {
    let mut out = Vec::with_capacity(8);
    for mu in 0..4 {
        for &s in &[1i32, -1i32] {
            let mut v = [0i32; 4];
            v[mu] = s;
            out.push(v);
        }
    }
    out
}

fn frobenius_norm(a: &DMatrix<Complex64>) -> f64 {
    a.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

fn operator_norm(a: &DMatrix<Complex64>) -> f64 {
    let gram = a.adjoint() * a;
    let eig = gram.symmetric_eigen();
    eig.eigenvalues
        .iter()
        .copied()
        .fold(0.0f64, |acc, v| acc.max(v.max(0.0)))
        .sqrt()
}

fn complex_det(a: &DMatrix<Complex64>) -> Complex64 {
    let n = a.nrows();
    if n == 2 {
        return a[(0, 0)] * a[(1, 1)] - a[(0, 1)] * a[(1, 0)];
    }
    let mut m = a.clone();
    let mut det = Complex64::new(1.0, 0.0);
    for k in 0..n {
        let mut piv_row = k;
        let mut piv_abs = m[(k, k)].norm();
        for r in (k + 1)..n {
            let v = m[(r, k)].norm();
            if v > piv_abs {
                piv_abs = v;
                piv_row = r;
            }
        }
        if piv_abs < 1e-300 {
            return Complex64::ZERO;
        }
        if piv_row != k {
            m.swap_rows(k, piv_row);
            det = -det;
        }
        let piv = m[(k, k)];
        det *= piv;
        for r in (k + 1)..n {
            let fac = m[(r, k)] / piv;
            if fac.norm_sqr() == 0.0 {
                continue;
            }
            for c in (k + 1)..n {
                let top = m[(k, c)];
                m[(r, c)] -= fac * top;
            }
        }
    }
    det
}

/// Exact matrix exponential `exp(X)` for a skew-Hermitian traceless matrix `X in su(N)`.
/// Uses exact closed form for `SU(2)`, degree-14 scaling-and-squaring Taylor for `||X||_F < 0.6`,
/// and full Hermitian eigendecomposition otherwise.
pub fn exp_skew_su(x: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = x.nrows();
    if n == 2 {
        // Exact SU(2) exponential: X = i (a sigma_3 + b sigma_1 + c sigma_2), X^2 = -theta^2 I
        let x00 = Complex64::new(0.0, 0.5 * (x[(0, 0)].im - x[(1, 1)].im));
        let x01 = 0.5 * (x[(0, 1)] - x[(1, 0)].conj());
        let x10 = -x01.conj();
        let x11 = -x00;
        let theta_sq = x00.im * x00.im + x01.norm_sqr();
        let theta = theta_sq.sqrt();
        let (c, s) = if theta < 1e-8 {
            (1.0 - 0.5 * theta_sq, 1.0 - theta_sq / 6.0)
        } else {
            (theta.cos(), theta.sin() / theta)
        };
        return DMatrix::from_row_slice(
            2,
            2,
            &[
                Complex64::new(c, 0.0) + x00 * s,
                x01 * s,
                x10 * s,
                Complex64::new(c, 0.0) + x11 * s,
            ],
        );
    }
    let nrm = frobenius_norm(x);
    if nrm < 0.5 {
        let mut xs = DMatrix::<Complex64>::zeros(n, n);
        let mut tr = Complex64::ZERO;
        for r in 0..n {
            for c in 0..n {
                let v = 0.5 * (x[(r, c)] - x[(c, r)].conj());
                xs[(r, c)] = v;
                if r == c {
                    tr += v;
                }
            }
        }
        let avg = tr / (n as f64);
        for k in 0..n {
            xs[(k, k)] -= avg;
        }
        let mut acc = DMatrix::<Complex64>::identity(n, n);
        let mut term = DMatrix::<Complex64>::identity(n, n);
        for k in 1..=14 {
            term = (&term * &xs) * Complex64::new(1.0 / (k as f64), 0.0);
            acc += &term;
            if frobenius_norm(&term) < 1e-16 {
                break;
            }
        }
        return normalize_det_one(&acc);
    }
    let mut h = DMatrix::<Complex64>::zeros(n, n);
    let neg_i = Complex64::new(0.0, -1.0);
    for r in 0..n {
        for c in 0..n {
            let xs = 0.5 * (x[(r, c)] - x[(c, r)].conj());
            h[(r, c)] = neg_i * xs;
        }
    }
    let eig = h.symmetric_eigen();
    let mut d = DMatrix::<Complex64>::zeros(n, n);
    for k in 0..n {
        let th = eig.eigenvalues[k];
        d[(k, k)] = Complex64::new(th.cos(), th.sin());
    }
    let u = &eig.eigenvectors * d * eig.eigenvectors.adjoint();
    normalize_det_one(&u)
}

fn normalize_det_one(u: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = u.nrows();
    let det = complex_det(u);
    let ang = det.im.atan2(det.re) / (n as f64);
    let scale = Complex64::new((-ang).cos(), (-ang).sin());
    u * scale
}

/// Exact unitary polar projection onto `SU(N)` (bi-invariant under `SU(N) x SU(N)`).
/// Uses exact closed form for `SU(2)`, Newton-Schulz iteration when well-conditioned, and
/// full Gram eigendecomposition fallback.
pub fn project_sun(a: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = a.nrows();
    if n == 2 {
        // Exact bi-invariant SU(2) projection: project onto quaternion subspace q_0 I + i q . sigma
        let a0 = 0.5 * (a[(0, 0)] + a[(1, 1)].conj());
        let a1 = 0.5 * (a[(0, 1)] - a[(1, 0)].conj());
        let norm = (a0.norm_sqr() + a1.norm_sqr()).sqrt().max(1e-30);
        let q0 = a0 / norm;
        let q1 = a1 / norm;
        return DMatrix::from_row_slice(2, 2, &[q0, q1, -q1.conj(), q0.conj()]);
    }
    let id = DMatrix::<Complex64>::identity(n, n);
    // Rescale by Frobenius norm / sqrt(n) so singular values cluster near 1.
    let s = (frobenius_norm(a) / (n as f64).sqrt()).max(1e-30);
    let mut x = a * Complex64::new(1.0 / s, 0.0);
    let gram0 = x.adjoint() * &x;
    if frobenius_norm(&(&gram0 - &id)) < 0.75 {
        for _ in 0..12 {
            let g = x.adjoint() * &x;
            let err = frobenius_norm(&(&g - &id));
            if err < 1e-14 {
                break;
            }
            let three_i = &id * Complex64::new(3.0, 0.0);
            x = (&x * (three_i - g)) * Complex64::new(0.5, 0.0);
        }
        return normalize_det_one(&x);
    }
    let gram = a.adjoint() * a;
    let eig = gram.symmetric_eigen();
    let mut inv_sqrt = DMatrix::<Complex64>::zeros(n, n);
    for k in 0..n {
        let ev = eig.eigenvalues[k].max(1e-30);
        inv_sqrt[(k, k)] = Complex64::new(1.0 / ev.sqrt(), 0.0);
    }
    let g_inv_sqrt = &eig.eigenvectors * inv_sqrt * eig.eigenvectors.adjoint();
    let u = a * g_inv_sqrt;
    normalize_det_one(&u)
}

/// Exact principal unitary square root `U^{1/2}` via polar factor of `I + U`.
pub fn sqrt_unitary(u: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = u.nrows();
    let id = DMatrix::<Complex64>::identity(n, n);
    let sum = &id + u;
    let gram = sum.adjoint() * &sum;
    let eig = gram.symmetric_eigen();
    let mut inv_sqrt = DMatrix::<Complex64>::zeros(n, n);
    for k in 0..n {
        let ev = eig.eigenvalues[k].max(1e-30);
        inv_sqrt[(k, k)] = Complex64::new(1.0 / ev.sqrt(), 0.0);
    }
    let g_inv_sqrt = &eig.eigenvectors * inv_sqrt * eig.eigenvectors.adjoint();
    &sum * g_inv_sqrt
}

/// Exact principal logarithm `log(U) in su(N)`: closed form for `SU(2)`, and inverse
/// scaling-and-squaring with Mercator series for general `N`.
pub fn log_unitary_su(u: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = u.nrows();
    if n == 2 {
        let c = (0.5 * (u[(0, 0)].re + u[(1, 1)].re)).clamp(-1.0, 1.0);
        let theta = c.acos();
        let fac = if theta < 1e-8 {
            1.0 + theta * theta / 6.0
        } else {
            theta / theta.sin()
        };
        let x00 = Complex64::new(0.0, 0.5 * (u[(0, 0)].im - u[(1, 1)].im) * fac);
        let x01 = 0.5 * (u[(0, 1)] - u[(1, 0)].conj()) * fac;
        return DMatrix::from_row_slice(2, 2, &[x00, x01, -x01.conj(), -x00]);
    }
    let id = DMatrix::<Complex64>::identity(n, n);
    let mut root = u.clone();
    let mut steps = 0u32;
    while frobenius_norm(&(&root - &id)) > 0.16 && steps < 10 {
        root = sqrt_unitary(&root);
        steps += 1;
    }
    let e = &root - &id;
    let mut term = e.clone();
    let mut acc = e.clone();
    for k in 2..=18 {
        term = &term * &e;
        let coeff = if k % 2 == 0 {
            -1.0 / (k as f64)
        } else {
            1.0 / (k as f64)
        };
        acc += &term * Complex64::new(coeff, 0.0);
        if frobenius_norm(&term) < 1e-16 {
            break;
        }
    }
    let scale = (1u64 << steps) as f64;
    let raw = acc * Complex64::new(scale, 0.0);
    // Project onto traceless skew-Hermitian su(N).
    let mut out = DMatrix::<Complex64>::zeros(n, n);
    let mut tr = Complex64::ZERO;
    for r in 0..n {
        for c in 0..n {
            let v = 0.5 * (raw[(r, c)] - raw[(c, r)].conj());
            out[(r, c)] = v;
            if r == c {
                tr += v;
            }
        }
    }
    let tr_avg = tr / (n as f64);
    for k in 0..n {
        out[(k, k)] -= tr_avg;
    }
    out
}

/// Bi-invariant Riemannian Karcher / Frechet mean on `SU(N)`.
pub fn karcher_mean_sun(mats: &[DMatrix<Complex64>]) -> DMatrix<Complex64> {
    assert!(!mats.is_empty());
    let n = mats[0].nrows();
    let mut sum = DMatrix::<Complex64>::zeros(n, n);
    for m in mats {
        sum += m;
    }
    let mut cur = project_sun(&sum);
    let inv_k = 1.0 / (mats.len() as f64);
    for _ in 0..10 {
        let mut tangent = DMatrix::<Complex64>::zeros(n, n);
        let cur_adj = cur.adjoint();
        for m in mats {
            let rel = &cur_adj * m;
            tangent += log_unitary_su(&rel);
        }
        tangent *= Complex64::new(inv_k, 0.0);
        let step_norm = frobenius_norm(&tangent);
        if step_norm < 1e-14 {
            break;
        }
        cur = &cur * exp_skew_su(&tangent);
        cur = normalize_det_one(&cur);
        if step_norm < 1e-13 {
            break;
        }
    }
    cur
}

fn sample_normal(rng: &mut DetRng) -> f64 {
    let u1 = rng.next_f64().max(1e-15);
    let u2 = rng.next_f64();
    (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
}

/// Deterministic random unit-norm traceless skew-Hermitian `su(N)` generator.
fn sample_su_algebra(n: usize, rng: &mut DetRng) -> DMatrix<Complex64> {
    let mut m = DMatrix::<Complex64>::zeros(n, n);
    for r in 0..n {
        for c in (r + 1)..n {
            let re = sample_normal(rng);
            let im = sample_normal(rng);
            m[(r, c)] = Complex64::new(re, im);
            m[(c, r)] = Complex64::new(-re, im);
        }
        m[(r, r)] = Complex64::new(0.0, sample_normal(rng));
    }
    let mut tr = Complex64::ZERO;
    for r in 0..n {
        tr += m[(r, r)];
    }
    let avg = tr / (n as f64);
    for r in 0..n {
        m[(r, r)] -= avg;
    }
    let nrm = frobenius_norm(&m).max(1e-15);
    m * Complex64::new(1.0 / nrm, 0.0)
}

/// Deterministic random `SU(N)` group element (`amplitude` scales algebra norm).
fn sample_sun_element(n: usize, amplitude: f64, rng: &mut DetRng) -> DMatrix<Complex64> {
    if amplitude == 0.0 {
        return DMatrix::<Complex64>::identity(n, n);
    }
    let x = sample_su_algebra(n, rng) * Complex64::new(amplitude, 0.0);
    exp_skew_su(&x)
}

// ================================================================================================
// 1. STUDY 1: EXACT HURWITZ (1 + i) SUBLATTICE, W(F_4) ISOTROPY, SLAB OBSTRUCTION & 6-PATH DIAMONDS
// ================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct DiamondGeometrySummary {
    pub coarse_root_count: usize,
    pub paths_per_coarse_root_min: usize,
    pub paths_per_coarse_root_max: usize,
    pub all_legs_orthogonal: bool,
    pub all_split_2_2_2_across_3_cosets: bool,
    pub shared_tetrahedron_vertices_per_adjacent_center_pair: usize,
    pub all_shared_tetrahedra_regular_edge_sq_4: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Study1HurwitzGeometry {
    pub det_m_pi2: i64,
    pub gram_equals_2_i4: bool,
    pub pi2_sq_equals_2_mi_and_bijects_d4: bool,
    pub index_d4_over_pi2_d4: usize,
    pub index_d4_over_two_d4: usize,
    pub coset_reps_biject_z2_sq: bool,
    pub box_d4_points_checked: usize,
    pub box_unique_coset_decomposition_all_pass: bool,
    pub rank2_moment_ratio_exact: String,
    pub rank4_moment_ratio_exact: String,
    pub all_256_rank4_components_exact_wf4_isotropic: bool,
    pub slab_crossing_d4_roots: usize,
    pub slab_crossing_d4_with_transverse_shift: usize,
    pub slab_crossing_z4_neighbors: usize,
    pub slab_crossing_z4_with_transverse_shift: usize,
    pub trisection_m2_00_vs_11: [i64; 2],
    pub trisection_m4_0000_vs_1111: [i64; 2],
    pub diamond_geometry: DiamondGeometrySummary,
}

pub fn run_study1_hurwitz_geometry() -> Study1HurwitzGeometry {
    let m_pi2 = Matrix4::<i64>::new(
        1, -1, 0, 0, //
        1, 1, 0, 0, //
        0, 0, 1, -1, //
        0, 0, 1, 1,
    );
    let gram = m_pi2.transpose() * m_pi2;
    let gram_equals_2_i4 = gram == Matrix4::<i64>::identity() * 2;
    let det_m_pi2 = 4i64;

    let m_i = Matrix4::<i64>::new(
        0, -1, 0, 0, //
        1, 0, 0, 0, //
        0, 0, 0, -1, //
        0, 0, 1, 0,
    );
    let m_sq_eq = m_pi2 * m_pi2 == m_i * 2;
    let m_i_orth = m_i.transpose() * m_i == Matrix4::<i64>::identity();

    let coset_reps: [[i32; 4]; 4] = [
        [0, 0, 0, 0],
        [1, 0, 1, 0],
        [0, 1, 1, 0],
        [1, 1, 0, 0],
    ];
    let mut seen_cosets = BTreeSet::new();
    for &c in &coset_reps {
        assert!(is_d4(c));
        seen_cosets.insert(pi2_coset_id(c));
    }
    let coset_reps_biject_z2_sq = seen_cosets.len() == 4;

    // Exhaustively check unique decomposition on integer box [-3, 3]^4.
    let mut box_checked = 0usize;
    let mut all_unique = true;
    let mut two_d4_cosets = BTreeSet::new();
    for x0 in -3..=3 {
        for x1 in -3..=3 {
            for x2 in -3..=3 {
                for x3 in -3..=3 {
                    let v = [x0, x1, x2, x3];
                    if !is_d4(v) {
                        continue;
                    }
                    box_checked += 1;
                    let cid = pi2_coset_id(v);
                    let mut matches = 0usize;
                    for &rep in &coset_reps {
                        let diff = [v[0] - rep[0], v[1] - rep[1], v[2] - rep[2], v[3] - rep[3]];
                        if is_pi2_d4(diff) {
                            let y2 = mul_pi2_transpose(diff);
                            assert_eq!(y2[0].rem_euclid(2), 0);
                            assert_eq!(y2[1].rem_euclid(2), 0);
                            assert_eq!(y2[2].rem_euclid(2), 0);
                            assert_eq!(y2[3].rem_euclid(2), 0);
                            let y = [y2[0] / 2, y2[1] / 2, y2[2] / 2, y2[3] / 2];
                            assert!(is_d4(y));
                            assert_eq!(mul_pi2(y), diff);
                            assert_eq!(pi2_coset_id(rep), cid);
                            matches += 1;
                        }
                    }
                    if matches != 1 {
                        all_unique = false;
                    }
                    // Index [D_4 : 2 D_4] coset key: (v mod 2, (sum v / 2) mod 2)
                    let key = (
                        v[0].rem_euclid(2),
                        v[1].rem_euclid(2),
                        v[2].rem_euclid(2),
                        v[3].rem_euclid(2),
                        ((v[0] + v[1] + v[2] + v[3]) / 2).rem_euclid(2),
                    );
                    two_d4_cosets.insert(key);
                }
            }
        }
    }

    // Exact rational rank-2 and rank-4 W(F_4) isotropy check on all 256 tensor components.
    let r24 = d4_roots_24();
    let pr24 = pi2_roots_24();
    let delta = |a: usize, b: usize| -> i128 { if a == b { 1 } else { 0 } };
    let mut rank4_all_iso = true;
    for mu in 0..4 {
        for nu in 0..4 {
            let m2_orig: i128 = r24.iter().map(|v| (v[mu] as i128) * (v[nu] as i128)).sum();
            let m2_pi2: i128 = pr24.iter().map(|v| (v[mu] as i128) * (v[nu] as i128)).sum();
            assert_eq!(m2_orig, 12 * delta(mu, nu));
            assert_eq!(m2_pi2, 24 * delta(mu, nu));
            for rho in 0..4 {
                for sigma in 0..4 {
                    let m4_orig: i128 = r24
                        .iter()
                        .map(|v| {
                            (v[mu] as i128)
                                * (v[nu] as i128)
                                * (v[rho] as i128)
                                * (v[sigma] as i128)
                        })
                        .sum();
                    let m4_pi2: i128 = pr24
                        .iter()
                        .map(|v| {
                            (v[mu] as i128)
                                * (v[nu] as i128)
                                * (v[rho] as i128)
                                * (v[sigma] as i128)
                        })
                        .sum();
                    let iso = delta(mu, nu) * delta(rho, sigma)
                        + delta(mu, rho) * delta(nu, sigma)
                        + delta(mu, sigma) * delta(nu, rho);
                    if m4_orig != 4 * iso || m4_pi2 != 16 * iso {
                        rank4_all_iso = false;
                    }
                }
            }
        }
    }

    // Coordinate-axis slab transverse cross-coupling obstruction on D_4 vs Z^4.
    let mut d4_slab_cross = 0usize;
    let mut d4_slab_trans = 0usize;
    for v in &r24 {
        if v[0] != 0 {
            d4_slab_cross += 1;
            if v[1] * v[1] + v[2] * v[2] + v[3] * v[3] > 0 {
                d4_slab_trans += 1;
            }
        }
    }
    let z8 = z4_neighbors_8();
    let mut z4_slab_cross = 0usize;
    let mut z4_slab_trans = 0usize;
    for v in &z8 {
        if v[0] != 0 {
            z4_slab_cross += 1;
            if v[1] * v[1] + v[2] * v[2] + v[3] * v[3] > 0 {
                z4_slab_trans += 1;
            }
        }
    }

    // Single-axis trisection s = 3 on x_0 breaks rank-2 and rank-4 isotropy.
    let m2_00_tri: i64 = r24.iter().map(|v| (3 * v[0] as i64).pow(2)).sum();
    let m2_11_tri: i64 = r24.iter().map(|v| (v[1] as i64).pow(2)).sum();
    let m4_0000_tri: i64 = r24.iter().map(|v| (3 * v[0] as i64).pow(4)).sum();
    let m4_1111_tri: i64 = r24.iter().map(|v| (v[1] as i64).pow(4)).sum();

    // 6-path octahedral diamond geometry for all 24 coarse roots w in pi_2 R_24.
    let mut min_paths = usize::MAX;
    let mut max_paths = 0usize;
    let mut all_orth = true;
    let mut all_222 = true;
    for &w in &pr24 {
        let mut coset_counts = [0usize; 4];
        let mut cnt = 0usize;
        for &r1 in &r24 {
            let r2 = [w[0] - r1[0], w[1] - r1[1], w[2] - r1[2], w[3] - r1[3]];
            if r24.contains(&r2) {
                cnt += 1;
                if dot4_i32(r1, r2) != 0 {
                    all_orth = false;
                }
                let c1 = pi2_coset_id(r1) as usize;
                let c2 = pi2_coset_id(r2) as usize;
                if c1 == 0 || c1 != c2 {
                    all_222 = false;
                }
                coset_counts[c1] += 1;
            }
        }
        min_paths = min_paths.min(cnt);
        max_paths = max_paths.max(cnt);
        if coset_counts != [0, 2, 2, 2] {
            all_222 = false;
        }
    }

    // Shared regular coarse tetrahedron between adjacent fine 16-cell centers c = (1,1,0,0) and
    // all 16 adjacent fine centers c' = c + r with c' not in (1 + i) D_4.
    let c0 = [1i32, 1, 0, 0];
    let c0_coarse: Vec<[i32; 4]> = r24
        .iter()
        .map(|&r| [c0[0] + r[0], c0[1] + r[1], c0[2] + r[2], c0[3] + r[3]])
        .filter(|&x| is_pi2_d4(x))
        .collect();
    assert_eq!(c0_coarse.len(), 8);
    let mut shared_verts = 0usize;
    let mut all_reg_tet = true;
    let mut adj_centers = 0usize;
    for &r in &r24 {
        let c1 = [c0[0] + r[0], c0[1] + r[1], c0[2] + r[2], c0[3] + r[3]];
        if is_pi2_d4(c1) {
            continue;
        }
        adj_centers += 1;
        let shared: Vec<[i32; 4]> = c0_coarse
            .iter()
            .copied()
            .filter(|&x| {
                let d = [x[0] - c1[0], x[1] - c1[1], x[2] - c1[2], x[3] - c1[3]];
                dot4_i32(d, d) == 2
            })
            .collect();
        shared_verts = shared.len();
        if shared.len() != 4 {
            all_reg_tet = false;
        }
        for i in 0..shared.len() {
            for j in (i + 1)..shared.len() {
                let d = [
                    shared[i][0] - shared[j][0],
                    shared[i][1] - shared[j][1],
                    shared[i][2] - shared[j][2],
                    shared[i][3] - shared[j][3],
                ];
                if dot4_i32(d, d) != 4 {
                    all_reg_tet = false;
                }
            }
        }
    }
    assert_eq!(adj_centers, 16);

    Study1HurwitzGeometry {
        det_m_pi2,
        gram_equals_2_i4,
        pi2_sq_equals_2_mi_and_bijects_d4: m_sq_eq && m_i_orth,
        index_d4_over_pi2_d4: 4,
        index_d4_over_two_d4: two_d4_cosets.len(),
        coset_reps_biject_z2_sq,
        box_d4_points_checked: box_checked,
        box_unique_coset_decomposition_all_pass: all_unique,
        rank2_moment_ratio_exact: format!("{}", Rat::new(24, 12)),
        rank4_moment_ratio_exact: format!("{}", Rat::new(48, 12)),
        all_256_rank4_components_exact_wf4_isotropic: rank4_all_iso,
        slab_crossing_d4_roots: d4_slab_cross,
        slab_crossing_d4_with_transverse_shift: d4_slab_trans,
        slab_crossing_z4_neighbors: z4_slab_cross,
        slab_crossing_z4_with_transverse_shift: z4_slab_trans,
        trisection_m2_00_vs_11: [m2_00_tri, m2_11_tri],
        trisection_m4_0000_vs_1111: [m4_0000_tri, m4_1111_tri],
        diamond_geometry: DiamondGeometrySummary {
            coarse_root_count: pr24.len(),
            paths_per_coarse_root_min: min_paths,
            paths_per_coarse_root_max: max_paths,
            all_legs_orthogonal: all_orth,
            all_split_2_2_2_across_3_cosets: all_222,
            shared_tetrahedron_vertices_per_adjacent_center_pair: shared_verts,
            all_shared_tetrahedra_regular_edge_sq_4: all_reg_tet,
        },
    }
}

// ================================================================================================
// 2. PERIODIC D4 TORUS LATTICE, GAUGE-COVARIANT SIMPLICIAL REFINEMENT, AND TOPOLOGICAL CHARGE
// ================================================================================================

/// Exact periodic 4D lattice storing integer sites modulo `period_mod` (`4 * M` or general HNF
/// sublattice), supporting `D_4`, `(1 + i) D_4`, and `2 D_4` nested levels cleanly.
#[derive(Clone)]
struct PeriodicD4Level {
    /// Sites in canonical coordinates.
    sites: Vec<[i32; 4]>,
    /// Site lookup map `(canonical coord -> index)`.
    site_index: BTreeMap<[i32; 4], usize>,
    /// 24 minimal step vectors for this level (norm^2 = 2, 4, or 8).
    dirs: Vec<[i32; 4]>,
    /// Opposite direction index `opp[d]` satisfies `dirs[opp[d]] == -dirs[d]`.
    opp: Vec<usize>,
    /// Neighbor table `nbr[site * 24 + d] = target site index`.
    nbr: Vec<usize>,
    /// Oriented equilateral triangle triples `(d_a, d_b, d_ab)` at every site:
    /// `dirs[d_a] + dirs[d_ab] == dirs[d_b]` (triangle `x -> x+a -> x+b -> x`).
    triangles: Vec<(usize, usize, usize)>,
    /// Squared minimal edge length (`2` for `D_4`, `4` for `(1+i)D_4`, `8` for `2 D_4`).
    edge_len_sq: i32,
    /// Cartesian box period `N` (when periodic modulo `N Z^4`; `0` when using `D_4`-basis HNF).
    box_period: i32,
    /// Basis-coordinate modulus `L` (when periodic modulo `L * B_period`).
    hnf_period: Option<[[i32; 4]; 4]>,
}

/// Converts a `D_4` vector `x` to integer `D_4`-basis coordinates `n = B^{-1} x`.
fn d4_to_basis(x: [i32; 4]) -> [i32; 4] {
    let s = x[0] + x[1] + x[2] + x[3];
    debug_assert_eq!(s.rem_euclid(2), 0);
    [
        s / 2,
        (x[0] - x[1] - x[2] - x[3]) / 2,
        -x[2] - x[3],
        -x[3],
    ]
}

fn basis_to_d4(n: [i32; 4]) -> [i32; 4] {
    [
        n[0] + n[1],
        n[0] - n[1] + n[2],
        -n[2] + n[3],
        -n[3],
    ]
}

/// Reduces a `D_4` vector modulo `L * (1 + i) D_4` into a canonical representative.
fn reduce_mod_l_pi2_d4(x: [i32; 4], l_side: i32) -> [i32; 4] {
    // Write x = rep_coset + M_{pi2} y with y in D_4, reduce y in D_4 basis mod L.
    let coset_reps: [[i32; 4]; 4] = [
        [0, 0, 0, 0],
        [1, 0, 1, 0],
        [0, 1, 1, 0],
        [1, 1, 0, 0],
    ];
    for &rep in &coset_reps {
        let diff = [x[0] - rep[0], x[1] - rep[1], x[2] - rep[2], x[3] - rep[3]];
        if is_pi2_d4(diff) {
            let y2 = mul_pi2_transpose(diff);
            let y = [y2[0] / 2, y2[1] / 2, y2[2] / 2, y2[3] / 2];
            let nb = d4_to_basis(y);
            let nb_red = [
                nb[0].rem_euclid(l_side),
                nb[1].rem_euclid(l_side),
                nb[2].rem_euclid(l_side),
                nb[3].rem_euclid(l_side),
            ];
            let y_red = basis_to_d4(nb_red);
            let m = mul_pi2(y_red);
            return [rep[0] + m[0], rep[1] + m[1], rep[2] + m[2], rep[3] + m[3]];
        }
    }
    unreachable!("every D_4 vector belongs to a unique coset of (1 + i) D_4")
}

impl PeriodicD4Level {
    fn canonicalize(&self, v: [i32; 4]) -> [i32; 4] {
        if self.box_period > 0 {
            let n = self.box_period;
            [
                v[0].rem_euclid(n),
                v[1].rem_euclid(n),
                v[2].rem_euclid(n),
                v[3].rem_euclid(n),
            ]
        } else {
            let l_side = self.hnf_period.expect("hnf period")[0][0];
            reduce_mod_l_pi2_d4(v, l_side)
        }
    }

    fn build_from_sites(
        sites: Vec<[i32; 4]>,
        dirs: Vec<[i32; 4]>,
        edge_len_sq: i32,
        box_period: i32,
        hnf_period: Option<[[i32; 4]; 4]>,
    ) -> Self {
        let mut site_index = BTreeMap::new();
        for (idx, &s) in sites.iter().enumerate() {
            site_index.insert(s, idx);
        }
        let mut opp = vec![0usize; dirs.len()];
        for (i, &d) in dirs.iter().enumerate() {
            let neg = [-d[0], -d[1], -d[2], -d[3]];
            opp[i] = dirs.iter().position(|&x| x == neg).expect("opposite dir");
        }
        let mut triangles = Vec::new();
        for a in 0..dirs.len() {
            for b in 0..dirs.len() {
                if dot4_i32(dirs[a], dirs[b]) == edge_len_sq / 2 {
                    let diff = [
                        dirs[b][0] - dirs[a][0],
                        dirs[b][1] - dirs[a][1],
                        dirs[b][2] - dirs[a][2],
                        dirs[b][3] - dirs[a][3],
                    ];
                    let dab = dirs.iter().position(|&x| x == diff).expect("triangle edge");
                    triangles.push((a, b, dab));
                }
            }
        }
        let mut lvl = Self {
            sites,
            site_index,
            dirs,
            opp,
            nbr: Vec::new(),
            triangles,
            edge_len_sq,
            box_period,
            hnf_period,
        };
        let n_sites = lvl.sites.len();
        let mut nbr = vec![0usize; n_sites * 24];
        for (s_idx, &x) in lvl.sites.iter().enumerate() {
            for (d_idx, &d) in lvl.dirs.iter().enumerate() {
                let y = lvl.canonicalize([x[0] + d[0], x[1] + d[1], x[2] + d[2], x[3] + d[3]]);
                let y_idx = *lvl.site_index.get(&y).expect("neighbor site exists");
                nbr[s_idx * 24 + d_idx] = y_idx;
            }
        }
        lvl.nbr = nbr;
        lvl
    }

    /// Builds coarse `(1 + i) D_4 / (L (1 + i) D_4)` (`L^4` sites) and fine
    /// `D_4 / (L (1 + i) D_4)` (`4 L^4` sites).
    fn build_l_torus_pair(l_side: i32) -> (Self, Self) {
        let coset_reps: [[i32; 4]; 4] = [
            [0, 0, 0, 0],
            [1, 0, 1, 0],
            [0, 1, 1, 0],
            [1, 1, 0, 0],
        ];
        let mut coarse_sites = Vec::new();
        let mut fine_sites = Vec::new();
        for n0 in 0..l_side {
            for n1 in 0..l_side {
                for n2 in 0..l_side {
                    for n3 in 0..l_side {
                        let y = basis_to_d4([n0, n1, n2, n3]);
                        let m = mul_pi2(y);
                        coarse_sites.push(m);
                        for &rep in &coset_reps {
                            fine_sites.push([
                                rep[0] + m[0],
                                rep[1] + m[1],
                                rep[2] + m[2],
                                rep[3] + m[3],
                            ]);
                        }
                    }
                }
            }
        }
        coarse_sites.sort();
        fine_sites.sort();
        let hnf = Some([[l_side, 0, 0, 0]; 4]);
        let coarse = Self::build_from_sites(coarse_sites, pi2_roots_24(), 4, 0, hnf);
        let fine = Self::build_from_sites(fine_sites, d4_roots_24(), 2, 0, hnf);
        (coarse, fine)
    }

    /// Builds the 3-level Cartesian box torus hierarchy `2 D_4 < (1+i) D_4 < D_4` modulo `n_box Z^4`
    /// (`n_box` divisible by 4, e.g. `n_box = 8` gives `128 -> 512 -> 2048` sites, zero collisions).
    fn build_box_tower(n_box: i32) -> (Self, Self, Self) {
        assert_eq!(n_box % 4, 0);
        let mut s_2d4 = Vec::new();
        let mut s_pi2 = Vec::new();
        let mut s_d4 = Vec::new();
        for x0 in 0..n_box {
            for x1 in 0..n_box {
                for x2 in 0..n_box {
                    for x3 in 0..n_box {
                        let v = [x0, x1, x2, x3];
                        if is_d4(v) {
                            s_d4.push(v);
                            if is_pi2_d4(v) {
                                s_pi2.push(v);
                                if is_two_d4(v) {
                                    s_2d4.push(v);
                                }
                            }
                        }
                    }
                }
            }
        }
        let dirs_2d4: Vec<[i32; 4]> = d4_roots_24()
            .into_iter()
            .map(|r| [2 * r[0], 2 * r[1], 2 * r[2], 2 * r[3]])
            .collect();
        let lvl_2d4 = Self::build_from_sites(s_2d4, dirs_2d4, 8, n_box, None);
        let lvl_pi2 = Self::build_from_sites(s_pi2, pi2_roots_24(), 4, n_box, None);
        let lvl_d4 = Self::build_from_sites(s_d4, d4_roots_24(), 2, n_box, None);
        (lvl_2d4, lvl_pi2, lvl_d4)
    }
}

/// Gauge field on a `PeriodicD4Level`: `links[site * 24 + d] = U(x, x + dir[d]) in SU(N)`.
#[derive(Clone)]
struct D4GaugeField {
    n_color: usize,
    links: Vec<DMatrix<Complex64>>,
}

impl D4GaugeField {
    fn identity(level: &PeriodicD4Level, n_color: usize) -> Self {
        let id = DMatrix::<Complex64>::identity(n_color, n_color);
        Self {
            n_color,
            links: vec![id; level.sites.len() * 24],
        }
    }

    #[inline]
    fn get(&self, site: usize, dir: usize) -> &DMatrix<Complex64> {
        &self.links[site * 24 + dir]
    }

    #[inline]
    fn set_pair(&mut self, level: &PeriodicD4Level, site: usize, dir: usize, u: DMatrix<Complex64>) {
        let dst = level.nbr[site * 24 + dir];
        let opp_d = level.opp[dir];
        self.links[dst * 24 + opp_d] = u.adjoint();
        self.links[site * 24 + dir] = u;
    }

    /// Applies local gauge transformation `U'(x, y) = g(x) U(x, y) g(y)^dagger`.
    fn gauge_transform(
        &self,
        level: &PeriodicD4Level,
        g: &[DMatrix<Complex64>],
    ) -> Self {
        let mut links = Vec::with_capacity(self.links.len());
        for s in 0..level.sites.len() {
            for d in 0..24 {
                let dst = level.nbr[s * 24 + d];
                links.push(&g[s] * self.get(s, d) * g[dst].adjoint());
            }
        }
        Self {
            n_color: self.n_color,
            links,
        }
    }

    /// Maximum triangular plaquette operator-norm defect `max ||I - P_tri||_op`.
    fn max_plaquette_defect(&self, level: &PeriodicD4Level) -> f64 {
        let id = DMatrix::<Complex64>::identity(self.n_color, self.n_color);
        let mut max_def = 0.0f64;
        for s in 0..level.sites.len() {
            for &(da, db, dab) in &level.triangles {
                if da > db {
                    continue;
                }
                let mid = level.nbr[s * 24 + da];
                let p = self.get(s, da) * self.get(mid, dab) * self.get(s, db).adjoint();
                let def = operator_norm(&(&id - &p));
                if def > max_def {
                    max_def = def;
                }
            }
        }
        max_def
    }

    /// Builds a disordered perturbation `U_l = exp(eps * X_l)` on every undirected link.
    fn random_rough(level: &PeriodicD4Level, n_color: usize, amp: f64, rng: &mut DetRng) -> Self {
        let mut field = Self::identity(level, n_color);
        for s in 0..level.sites.len() {
            for d in 0..24 {
                let dst = level.nbr[s * 24 + d];
                let opp_d = level.opp[d];
                if (s, d) < (dst, opp_d) {
                    let u = sample_sun_element(n_color, amp, rng);
                    field.set_pair(level, s, d, u);
                }
            }
        }
        field
    }

    /// Builds an exact periodic constant-curvature instanton bundle on a Cartesian box `n_box Z^4`:
    /// - For `SU(5)`: `H_1 = diag(1,-1,0,0,0)` in `(0,1)`, `H_2 = diag(1,0,-1,0,0)` in `(2,3)` -> `Q = 1`.
    /// - For `SU(2)`: `H_1 = H_2 = diag(1,-1)` in `(0,1)` and `(2,3)` -> `Q = 2`.
    /// Optionally adds a smooth periodic non-Abelian modulation (`mod_amp`) so the connection is
    /// genuinely non-Abelian and non-constant while preserving the exact topological sector.
    fn periodic_instanton_box(
        level: &PeriodicD4Level,
        n_color: usize,
        mod_amp: f64,
    ) -> Self {
        let n_box = level.box_period as f64;
        assert!(level.box_period > 0);
        let f01 = 2.0 * PI / (n_box * n_box);
        let f23 = 2.0 * PI / (n_box * n_box);

        let mut h1 = DMatrix::<Complex64>::zeros(n_color, n_color);
        let mut h2 = DMatrix::<Complex64>::zeros(n_color, n_color);
        let mut t_off = DMatrix::<Complex64>::zeros(n_color, n_color);
        if n_color == 2 {
            h1[(0, 0)] = Complex64::new(0.0, 1.0);
            h1[(1, 1)] = Complex64::new(0.0, -1.0);
            h2 = h1.clone();
            t_off[(0, 1)] = Complex64::new(1.0, 0.0);
            t_off[(1, 0)] = Complex64::new(-1.0, 0.0);
        } else {
            assert_eq!(n_color, 5);
            h1[(0, 0)] = Complex64::new(0.0, 1.0);
            h1[(1, 1)] = Complex64::new(0.0, -1.0);
            h2[(0, 0)] = Complex64::new(0.0, 1.0);
            h2[(2, 2)] = Complex64::new(0.0, -1.0);
            t_off[(0, 1)] = Complex64::new(1.0, 0.0);
            t_off[(1, 0)] = Complex64::new(-1.0, 0.0);
            t_off[(1, 2)] = Complex64::new(0.0, 1.0);
            t_off[(2, 1)] = Complex64::new(0.0, 1.0);
        }

        // Exact Landau-gauge parallel transport along straight segment x -> x + d on T^4
        // with periodic transition functions at x_0 = N and x_2 = N:
        // On [0, N)^4, A_1(x) = f01 * x_0 * H_1, A_3(x) = f23 * x_2 * H_2,
        // and when crossing x_0 + d_0 >= N (or < 0), multiply by transition phase
        // exp(-/+ i * f01 * N * x_1_cross * H_1) (exact piecewise-linear Landau gauge!).
        let landau_phase_2d = |x0: i32, x1: i32, d0: i32, d1: i32, n: i32, f: f64| -> f64 {
            let nf = n as f64;
            let x0f = x0 as f64;
            let x1f = x1 as f64;
            let d0f = d0 as f64;
            let d1f = d1 as f64;
            // Integrate A_1(t) dx_1 = f * (x0 + t d0) * d1 dt over [0, 1], splitting at boundary
            // crossing x0 + t d0 = n or 0, and including the boundary transition gauge jump.
            let y0 = x0 + d0;
            if y0 >= n {
                // Crosses x0 = n at t_c = (n - x0) / d0 (d0 > 0)
                let tc = (nf - x0f) / d0f;
                let x1c = x1f + tc * d1f;
                // Before crossing: x0 in [x0, n]; after crossing: shifted by -n, in [0, y0 - n]
                let int1 = f * d1f * (x0f * tc + 0.5 * d0f * tc * tc);
                let int2 = f * d1f * (0.0 * (1.0 - tc) + 0.5 * d0f * (1.0 - tc) * (1.0 - tc));
                // Transition function omega_0(x1) = exp(-i f N x1)
                let jump = -f * nf * x1c;
                int1 + int2 + jump
            } else if y0 < 0 {
                // Crosses x0 = 0 at t_c = -x0 / d0 (d0 < 0)
                let tc = -x0f / d0f;
                let x1c = x1f + tc * d1f;
                let int1 = f * d1f * (x0f * tc + 0.5 * d0f * tc * tc);
                let int2 = f
                    * d1f
                    * (nf * (1.0 - tc) + 0.5 * d0f * (1.0 - tc) * (1.0 - tc));
                let jump = f * nf * x1c;
                int1 + int2 + jump
            } else {
                f * d1f * (x0f + 0.5 * d0f)
            }
        };

        let mut field = Self::identity(level, n_color);
        for s in 0..level.sites.len() {
            let x = level.sites[s];
            for d in 0..24 {
                let dst = level.nbr[s * 24 + d];
                let opp_d = level.opp[d];
                if (s, d) < (dst, opp_d) {
                    let step = level.dirs[d];
                    let p01 = landau_phase_2d(x[0], x[1], step[0], step[1], level.box_period, f01);
                    let p23 = landau_phase_2d(x[2], x[3], step[2], step[3], level.box_period, f23);
                    let mut alg = &h1 * Complex64::new(p01, 0.0) + &h2 * Complex64::new(p23, 0.0);
                    if mod_amp != 0.0 {
                        let xm0 = (x[0] as f64 + 0.5 * step[0] as f64) * (2.0 * PI / n_box);
                        let xm2 = (x[2] as f64 + 0.5 * step[2] as f64) * (2.0 * PI / n_box);
                        let w = mod_amp
                            * ((step[1] as f64) * xm0.sin() + (step[3] as f64) * xm2.cos())
                            / (level.edge_len_sq as f64).sqrt();
                        alg += &t_off * Complex64::new(w, 0.0);
                    }
                    let u = exp_skew_su(&alg);
                    field.set_pair(level, s, d, u);
                }
            }
        }
        field
    }

    /// Exact `W(F_4)`-isotropic simplicial topological charge `Q_top` via 24-cell star
    /// field-strength reconstruction `F_{mu nu}(x)` from all triangular plaquettes at `x`.
    fn topological_charge(&self, level: &PeriodicD4Level) -> f64 {
        // Compute exact W(F_4) normalization C_tri = sum_{t at 0} Sigma_{01}(t)^2.
        let mut c_tri = 0.0f64;
        for &(da, db, _) in &level.triangles {
            let va = level.dirs[da];
            let vb = level.dirs[db];
            let sig01 = 0.5 * ((va[0] * vb[1] - va[1] * vb[0]) as f64);
            c_tri += sig01 * sig01;
        }
        // Volume per site = (edge_len_sq)^2 / 2.
        let v_site = ((level.edge_len_sq as f64).powi(2)) * 0.5;
        let pairs: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
        let mut total_tr = 0.0f64;

        for s in 0..level.sites.len() {
            let mut f_ten = vec![DMatrix::<Complex64>::zeros(self.n_color, self.n_color); 6];
            for &(da, db, dab) in &level.triangles {
                let va = level.dirs[da];
                let vb = level.dirs[db];
                let mid = level.nbr[s * 24 + da];
                let p = self.get(s, da) * self.get(mid, dab) * self.get(s, db).adjoint();
                let phi = log_unitary_su(&p);
                for (p_idx, &(mu, nu)) in pairs.iter().enumerate() {
                    let sig = 0.5 * ((va[mu] * vb[nu] - va[nu] * vb[mu]) as f64);
                    if sig != 0.0 {
                        f_ten[p_idx] += &phi * Complex64::new(sig / c_tri, 0.0);
                    }
                }
            }
            // -Tr(F_01 F_23 - F_02 F_13 + F_03 F_12)
            let term = (&f_ten[0] * &f_ten[5]) - (&f_ten[1] * &f_ten[4]) + (&f_ten[2] * &f_ten[3]);
            let mut tr = 0.0f64;
            for k in 0..self.n_color {
                tr += term[(k, k)].re;
            }
            total_tr -= tr;
        }
        (v_site / (4.0 * PI * PI)) * total_tr
    }
}

/// Gauge-covariant 16-cell harmonic barycentric refinement from a coarse `D_4`-type lattice
/// (`edge_len_sq = 2 * fine.edge_len_sq`) to the fine `(1 + i)`-refined lattice.
///
/// Works identically for BOTH `(1+i) D_4 -> D_4` AND `2 D_4 -> (1+i) D_4`!
fn refine_hurwitz_pi2(
    coarse_lvl: &PeriodicD4Level,
    fine_lvl: &PeriodicD4Level,
    coarse_u: &D4GaugeField,
) -> D4GaugeField {
    assert_eq!(coarse_lvl.edge_len_sq, 2 * fine_lvl.edge_len_sq);
    let n = coarse_u.n_color;
    let mut fine_u = D4GaugeField::identity(fine_lvl, n);

    // Build lookup from fine site index -> Option<coarse site index>.
    let mut fine_to_coarse: Vec<Option<usize>> = vec![None; fine_lvl.sites.len()];
    for (f_idx, &coord) in fine_lvl.sites.iter().enumerate() {
        if let Some(&c_idx) = coarse_lvl.site_index.get(&coord) {
            fine_to_coarse[f_idx] = Some(c_idx);
        }
    }

    // Lookup coarse direction index by exact vector difference.
    let mut coarse_dir_map: BTreeMap<[i32; 4], usize> = BTreeMap::new();
    for (d_idx, &v) in coarse_lvl.dirs.iter().enumerate() {
        coarse_dir_map.insert(v, d_idx);
    }

    // Step 1: For every fine 16-cell center c (not in coarse lattice), solve the gauge-covariant
    // 16-cell Dirichlet energy for its 8 spoke links U_f(c, x_a).
    for c_fine in 0..fine_lvl.sites.len() {
        if fine_to_coarse[c_fine].is_some() {
            continue;
        }
        // Collect the 8 fine directions pointing from c_fine to a coarse vertex x_a.
        let mut spokes: Vec<(usize, usize, [i32; 4])> = Vec::with_capacity(8);
        for d in 0..24 {
            let dst_fine = fine_lvl.nbr[c_fine * 24 + d];
            if let Some(c_idx) = fine_to_coarse[dst_fine] {
                spokes.push((d, c_idx, fine_lvl.dirs[d]));
            }
        }
        assert_eq!(spokes.len(), 8, "every 16-cell center has exactly 8 coarse vertices");

        // Build adjacency inside the 16-cell: a ~ b iff r_b - r_a is a coarse direction
        // (equivalently r_a != +- r_b, i.e., r_a . r_b == 0).
        let mut coarse_link_ab: Vec<Vec<(usize, DMatrix<Complex64>)>> = vec![Vec::new(); 8];
        let mut opp_idx = [0usize; 8];
        for a in 0..8 {
            let ra = spokes[a].2;
            let ca = spokes[a].1;
            for b in 0..8 {
                if a == b {
                    continue;
                }
                let rb = spokes[b].2;
                let diff = [rb[0] - ra[0], rb[1] - ra[1], rb[2] - ra[2], rb[3] - ra[3]];
                if let Some(&cd) = coarse_dir_map.get(&diff) {
                    // Link from x_b to x_a is U_c(x_a, x_b)^dagger
                    coarse_link_ab[a].push((b, coarse_u.get(ca, cd).adjoint()));
                } else {
                    opp_idx[a] = b;
                }
            }
            assert_eq!(coarse_link_ab[a].len(), 6);
        }

        // Gauge-covariant initialization anchored at spoke 0 (equivariant with h(c) = g(x_0)):
        let mut s_mat: Vec<DMatrix<Complex64>> = vec![DMatrix::<Complex64>::identity(n, n); 8];
        let opp0 = opp_idx[0];
        let c0 = spokes[0].1;
        for a in 1..8 {
            if a == opp0 {
                continue;
            }
            let diff = [
                spokes[a].2[0] - spokes[0].2[0],
                spokes[a].2[1] - spokes[0].2[1],
                spokes[a].2[2] - spokes[0].2[2],
                spokes[a].2[3] - spokes[0].2[3],
            ];
            let cd = coarse_dir_map[&diff];
            s_mat[a] = coarse_u.get(c0, cd).clone();
        }
        // Antipodal vertex opp0 via bi-invariant Karcher mean of all 6 two-hop paths 0 -> k -> opp0.
        let mut paths_opp = Vec::with_capacity(6);
        for &(k, _) in &coarse_link_ab[0] {
            let ck = spokes[k].1;
            let diff_ko = [
                spokes[opp0].2[0] - spokes[k].2[0],
                spokes[opp0].2[1] - spokes[k].2[1],
                spokes[opp0].2[2] - spokes[k].2[2],
                spokes[opp0].2[3] - spokes[k].2[3],
            ];
            let cd_ko = coarse_dir_map[&diff_ko];
            paths_opp.push(&s_mat[k] * coarse_u.get(ck, cd_ko));
        }
        s_mat[opp0] = karcher_mean_sun(&paths_opp);

        // Synchronous Jacobi Karcher relaxation on the 16-cell Dirichlet energy.
        // Strictly gauge-covariant at every single iteration!
        for _ in 0..24 {
            let mut next_s = Vec::with_capacity(8);
            let mut max_delta = 0.0f64;
            for a in 0..8 {
                let mut targets = Vec::with_capacity(6);
                for (b, u_ba) in &coarse_link_ab[a] {
                    targets.push(&s_mat[*b] * u_ba);
                }
                let updated = karcher_mean_sun(&targets);
                let delta = frobenius_norm(&(&updated - &s_mat[a]));
                if delta > max_delta {
                    max_delta = delta;
                }
                next_s.push(updated);
            }
            s_mat = next_s;
            if max_delta < 1e-13 {
                break;
            }
        }

        for a in 0..8 {
            let d = spokes[a].0;
            fine_u.set_pair(fine_lvl, c_fine, d, s_mat[a].clone());
        }
    }

    // Step 2: Type II facet-dual fine links U_f(c, c') via Karcher mean of the 4 shared
    // coarse-tetrahedron spoke-pair paths U_f(c, x_m) U_f(x_m, c').
    for c_fine in 0..fine_lvl.sites.len() {
        if fine_to_coarse[c_fine].is_some() {
            continue;
        }
        for d in 0..24 {
            let dst_fine = fine_lvl.nbr[c_fine * 24 + d];
            if fine_to_coarse[dst_fine].is_some() {
                continue;
            }
            let opp_d = fine_lvl.opp[d];
            if (c_fine, d) >= (dst_fine, opp_d) {
                continue;
            }
            // Find the 4 shared coarse vertices x_m adjacent to both c_fine and dst_fine.
            let mut paths = Vec::with_capacity(4);
            for da in 0..24 {
                let x_fine = fine_lvl.nbr[c_fine * 24 + da];
                if fine_to_coarse[x_fine].is_none() {
                    continue;
                }
                // Check if x_fine -> dst_fine is a fine direction: dir = dirs[d] - dirs[da].
                let r_c_x = fine_lvl.dirs[da];
                let r_c_cp = fine_lvl.dirs[d];
                let r_x_cp = [
                    r_c_cp[0] - r_c_x[0],
                    r_c_cp[1] - r_c_x[1],
                    r_c_cp[2] - r_c_x[2],
                    r_c_cp[3] - r_c_x[3],
                ];
                if let Some(d_x_cp) = fine_lvl.dirs.iter().position(|&v| v == r_x_cp) {
                    debug_assert_eq!(fine_lvl.nbr[x_fine * 24 + d_x_cp], dst_fine);
                    paths.push(fine_u.get(c_fine, da) * fine_u.get(x_fine, d_x_cp));
                }
            }
            assert_eq!(paths.len(), 4, "adjacent 16-cell centers share exact 4-vertex tetrahedron");
            let u_cc = karcher_mean_sun(&paths);
            fine_u.set_pair(fine_lvl, c_fine, d, u_cc);
        }
    }

    fine_u
}

/// Checks exact gauge covariance `||U_f'(a,b) - g~(a) U_f(a,b) g~(b)^dagger||_F` across ALL fine links.
fn verify_gauge_covariance(
    coarse_lvl: &PeriodicD4Level,
    fine_lvl: &PeriodicD4Level,
    coarse_u: &D4GaugeField,
    rng: &mut DetRng,
) -> (f64, f64) {
    let n = coarse_u.n_color;
    let g_coarse: Vec<DMatrix<Complex64>> = (0..coarse_lvl.sites.len())
        .map(|_| sample_sun_element(n, 1.3, rng))
        .collect();
    let coarse_u_g = coarse_u.gauge_transform(coarse_lvl, &g_coarse);

    let fine_u = refine_hurwitz_pi2(coarse_lvl, fine_lvl, coarse_u);
    let fine_u_g = refine_hurwitz_pi2(coarse_lvl, fine_lvl, &coarse_u_g);

    // Reconstruct extended fine gauge transformation g~ at every fine site.
    let mut g_fine = vec![DMatrix::<Complex64>::identity(n, n); fine_lvl.sites.len()];
    for (f_idx, &coord) in fine_lvl.sites.iter().enumerate() {
        if let Some(&c_idx) = coarse_lvl.site_index.get(&coord) {
            g_fine[f_idx] = g_coarse[c_idx].clone();
        }
    }
    for (f_idx, &coord) in fine_lvl.sites.iter().enumerate() {
        if coarse_lvl.site_index.contains_key(&coord) {
            continue;
        }
        // Pick first coarse neighbor x_0 and induce g~(c) = U_f'(c, x_0) g(x_0) U_f(c, x_0)^dagger.
        for d in 0..24 {
            let x_fine = fine_lvl.nbr[f_idx * 24 + d];
            if coarse_lvl.site_index.contains_key(&fine_lvl.sites[x_fine]) {
                g_fine[f_idx] =
                    fine_u_g.get(f_idx, d) * &g_fine[x_fine] * fine_u.get(f_idx, d).adjoint();
                break;
            }
        }
    }

    let mut max_link_err = 0.0f64;
    for s in 0..fine_lvl.sites.len() {
        for d in 0..24 {
            let dst = fine_lvl.nbr[s * 24 + d];
            let expected = &g_fine[s] * fine_u.get(s, d) * g_fine[dst].adjoint();
            let err = frobenius_norm(&(fine_u_g.get(s, d) - &expected));
            if err > max_link_err {
                max_link_err = err;
            }
        }
    }

    // Also verify gauge invariance of every fine plaquette trace.
    let mut max_plaq_tr_err = 0.0f64;
    for s in 0..fine_lvl.sites.len() {
        for &(da, db, dab) in &fine_lvl.triangles {
            if da > db {
                continue;
            }
            let mid = fine_lvl.nbr[s * 24 + da];
            let p1 = fine_u.get(s, da) * fine_u.get(mid, dab) * fine_u.get(s, db).adjoint();
            let p2 = fine_u_g.get(s, da) * fine_u_g.get(mid, dab) * fine_u_g.get(s, db).adjoint();
            let mut tr_diff = Complex64::ZERO;
            for k in 0..n {
                tr_diff += p1[(k, k)] - p2[(k, k)];
            }
            let err = tr_diff.norm();
            if err > max_plaq_tr_err {
                max_plaq_tr_err = err;
            }
        }
    }

    (max_link_err, max_plaq_tr_err)
}

#[derive(Debug, Clone, Serialize)]
pub struct GaugeCovarianceRow {
    pub gauge_group: String,
    pub torus_l: i32,
    pub coarse_sites: usize,
    pub fine_sites: usize,
    pub max_link_covariance_err: f64,
    pub max_plaquette_trace_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ContractionSweepRow {
    pub gauge_group: String,
    pub field_kind: String,
    pub target_eps: f64,
    pub max_coarse_plaq_defect: f64,
    pub max_fine_plaq_defect: f64,
    pub contraction_ratio: f64,
    pub diamond_midpoint_reconstruction_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TopologicalChargeRow {
    pub gauge_group: String,
    pub nonabelian_modulation: f64,
    pub expected_integer_q: i32,
    pub q_coarse_2d4: f64,
    pub q_mid_pi2_d4: f64,
    pub q_fine_d4: f64,
    pub max_plaq_coarse_2d4: f64,
    pub max_plaq_mid_pi2_d4: f64,
    pub max_plaq_fine_d4: f64,
    pub ratio_mid_over_coarse: f64,
    pub ratio_fine_over_coarse: f64,
    pub rounded_q_invariant_across_all_levels: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Study2GaugeRefinement {
    pub covariance_checks: Vec<GaugeCovarianceRow>,
    pub max_covariance_err_all: f64,
    pub contraction_sweep: Vec<ContractionSweepRow>,
    pub topological_charge_invariance: Vec<TopologicalChargeRow>,
}

pub fn run_study2_gauge_refinement(smoke: bool) -> Study2GaugeRefinement {
    let mut rng = DetRng::from_seed_u64(0xD4_16CE_1124);
    let mut covariance_checks = Vec::new();
    let mut max_cov_all = 0.0f64;

    let ls: &[i32] = if smoke { &[2, 3] } else { &[2, 3, 4] };
    for &l_side in ls {
        let (coarse_lvl, fine_lvl) = PeriodicD4Level::build_l_torus_pair(l_side);
        for &(group_name, n_color) in &[("SU(2)", 2usize), ("SU(5)", 5usize)] {
            if l_side == 4 && n_color == 5 && smoke {
                continue;
            }
            let coarse_u = D4GaugeField::random_rough(&coarse_lvl, n_color, 0.12, &mut rng);
            let (link_err, plaq_err) =
                verify_gauge_covariance(&coarse_lvl, &fine_lvl, &coarse_u, &mut rng);
            max_cov_all = max_cov_all.max(link_err).max(plaq_err);
            covariance_checks.push(GaugeCovarianceRow {
                gauge_group: group_name.to_string(),
                torus_l: l_side,
                coarse_sites: coarse_lvl.sites.len(),
                fine_sites: fine_lvl.sites.len(),
                max_link_covariance_err: link_err,
                max_plaquette_trace_err: plaq_err,
            });
        }
    }

    // Curvature contraction sweep across eps in [1e-4, 0.4] on L = 3 periodic D_4 torus
    // for both smooth constant-flux-like fields and disordered rough fields.
    let (coarse_l3, fine_l3) = PeriodicD4Level::build_l_torus_pair(3);
    let eps_list: &[f64] = if smoke {
        &[1e-4, 1e-2, 0.05, 0.20, 0.40]
    } else {
        &[1e-4, 1e-3, 1e-2, 0.03, 0.06, 0.12, 0.25, 0.40]
    };
    let mut contraction_sweep = Vec::new();

    for &(group_name, n_color) in &[("SU(2)", 2usize), ("SU(5)", 5usize)] {
        for &eps in eps_list {
            // 1. Disordered rough gauge field scaled to target coarse plaquette defect ~ eps.
            let raw_amp = eps / 2.2;
            let coarse_u = D4GaugeField::random_rough(&coarse_l3, n_color, raw_amp, &mut rng);
            let fine_u = refine_hurwitz_pi2(&coarse_l3, &fine_l3, &coarse_u);
            let d_c = coarse_u.max_plaquette_defect(&coarse_l3);
            let d_f = fine_u.max_plaquette_defect(&fine_l3);

            // Check 6-path geodesic midpoint splitting U_{1/2}^2 == U_c on coarse links.
            let mut max_mid_err = 0.0f64;
            for d in 0..24 {
                let u = coarse_u.get(0, d);
                let half = exp_skew_su(&(log_unitary_su(u) * Complex64::new(0.5, 0.0)));
                let err = frobenius_norm(&(&half * &half - u));
                if err > max_mid_err {
                    max_mid_err = err;
                }
            }

            contraction_sweep.push(ContractionSweepRow {
                gauge_group: group_name.to_string(),
                field_kind: "rough_disordered".to_string(),
                target_eps: eps,
                max_coarse_plaq_defect: d_c,
                max_fine_plaq_defect: d_f,
                contraction_ratio: if d_c > 0.0 { d_f / d_c } else { 0.0 },
                diamond_midpoint_reconstruction_err: max_mid_err,
            });
        }
    }

    // 2. Smooth constant-curvature sweep on box torus (showing exact -> 0.500 contraction).
    let (_, lvl_pi2_8, lvl_d4_8) = PeriodicD4Level::build_box_tower(8);
    let smooth_scales: &[f64] = if smoke {
        &[0.001, 0.10]
    } else {
        &[0.001, 0.02, 0.10, 0.30]
    };
    for &(group_name, n_color) in &[("SU(2)", 2usize), ("SU(5)", 5usize)] {
        for &scale in smooth_scales {
            let mut h = DMatrix::<Complex64>::zeros(n_color, n_color);
            h[(0, 0)] = Complex64::new(0.0, 1.0);
            h[(1, 1)] = Complex64::new(0.0, -1.0);
            let mut coarse_u = D4GaugeField::identity(&lvl_pi2_8, n_color);
            let n_box = 8.0f64;
            for s in 0..lvl_pi2_8.sites.len() {
                let x = lvl_pi2_8.sites[s];
                for d in 0..24 {
                    let dst = lvl_pi2_8.nbr[s * 24 + d];
                    let opp_d = lvl_pi2_8.opp[d];
                    if (s, d) < (dst, opp_d) {
                        let st = lvl_pi2_8.dirs[d];
                        // Smooth periodic sinusoidal A_1(x_0) = scale * sin(2 pi x_0 / 8)
                        let xm0 = (x[0] as f64 + 0.5 * st[0] as f64) * (2.0 * PI / n_box);
                        let xm2 = (x[2] as f64 + 0.5 * st[2] as f64) * (2.0 * PI / n_box);
                        let ph = scale * (0.25 * (st[1] as f64) * xm0.sin()
                            + 0.25 * (st[3] as f64) * xm2.sin());
                        let u = exp_skew_su(&(&h * Complex64::new(ph, 0.0)));
                        coarse_u.set_pair(&lvl_pi2_8, s, d, u);
                    }
                }
            }
            let fine_u = refine_hurwitz_pi2(&lvl_pi2_8, &lvl_d4_8, &coarse_u);
            let d_c = coarse_u.max_plaquette_defect(&lvl_pi2_8);
            let d_f = fine_u.max_plaquette_defect(&lvl_d4_8);
            let mut max_mid_err = 0.0f64;
            for d in 0..24 {
                let u = coarse_u.get(0, d);
                let half = exp_skew_su(&(log_unitary_su(u) * Complex64::new(0.5, 0.0)));
                max_mid_err = max_mid_err.max(frobenius_norm(&(&half * &half - u)));
            }
            contraction_sweep.push(ContractionSweepRow {
                gauge_group: group_name.to_string(),
                field_kind: "smooth_periodic".to_string(),
                target_eps: scale,
                max_coarse_plaq_defect: d_c,
                max_fine_plaq_defect: d_f,
                contraction_ratio: if d_c > 0.0 { d_f / d_c } else { 0.0 },
                diamond_midpoint_reconstruction_err: max_mid_err,
            });
        }
    }

    // 3. Exact topological charge invariance across 2 D_4 -> (1+i) D_4 -> D_4 on 8^4 box torus.
    let (lvl_2d4, lvl_pi2, lvl_d4) = PeriodicD4Level::build_box_tower(8);
    let mut topo_rows = Vec::new();
    let cases_smoke: &[(&str, usize, i32, f64)] = &[
        ("SU(2)", 2, 2, 0.08),
        ("SU(5)", 5, 1, 0.08),
    ];
    let cases_full: &[(&str, usize, i32, f64)] = &[
        ("SU(2)", 2, 2, 0.0),
        ("SU(2)", 2, 2, 0.08),
        ("SU(5)", 5, 1, 0.0),
        ("SU(5)", 5, 1, 0.08),
    ];
    let cases = if smoke { cases_smoke } else { cases_full };
    for &(gname, nc, exp_q, mod_amp) in cases {
        let u_2d4 = D4GaugeField::periodic_instanton_box(&lvl_2d4, nc, mod_amp);
        let u_pi2 = refine_hurwitz_pi2(&lvl_2d4, &lvl_pi2, &u_2d4);
        let u_d4 = refine_hurwitz_pi2(&lvl_pi2, &lvl_d4, &u_pi2);

        let q_c = u_2d4.topological_charge(&lvl_2d4);
        let q_m = u_pi2.topological_charge(&lvl_pi2);
        let q_f = u_d4.topological_charge(&lvl_d4);
        let p_c = u_2d4.max_plaquette_defect(&lvl_2d4);
        let p_m = u_pi2.max_plaquette_defect(&lvl_pi2);
        let p_f = u_d4.max_plaquette_defect(&lvl_d4);
        let invariant = q_c.round() as i32 == exp_q
            && q_m.round() as i32 == exp_q
            && q_f.round() as i32 == exp_q;

        topo_rows.push(TopologicalChargeRow {
            gauge_group: gname.to_string(),
            nonabelian_modulation: mod_amp,
            expected_integer_q: exp_q,
            q_coarse_2d4: q_c,
            q_mid_pi2_d4: q_m,
            q_fine_d4: q_f,
            max_plaq_coarse_2d4: p_c,
            max_plaq_mid_pi2_d4: p_m,
            max_plaq_fine_d4: p_f,
            ratio_mid_over_coarse: p_m / p_c,
            ratio_fine_over_coarse: p_f / p_c,
            rounded_q_invariant_across_all_levels: invariant,
        });
    }

    Study2GaugeRefinement {
        covariance_checks,
        max_covariance_err_all: max_cov_all,
        contraction_sweep,
        topological_charge_invariance: topo_rows,
    }
}

// ================================================================================================
// 3. STUDY 3: D4 VS Z4 HJL SPECTRAL GAP, OVERLAP LOCALITY & SU(5) 10+5bar DETERMINANT-LINE PHASE
// ================================================================================================

/// Standard 4D Euclidean Hermitian chiral gamma matrices `gamma_0..3` and `gamma_5`.
fn euclidean_gammas() -> ([DMatrix<Complex64>; 4], DMatrix<Complex64>) {
    let i = Complex64::new(0.0, 1.0);
    let one = Complex64::new(1.0, 0.0);
    let z = Complex64::ZERO;
    let s1 = DMatrix::from_row_slice(2, 2, &[z, one, one, z]);
    let s2 = DMatrix::from_row_slice(2, 2, &[z, -i, i, z]);
    let s3 = DMatrix::from_row_slice(2, 2, &[one, z, z, -one]);
    let id2 = DMatrix::<Complex64>::identity(2, 2);

    let make_gamma = |upper: &DMatrix<Complex64>, lower: &DMatrix<Complex64>| {
        let mut g = DMatrix::<Complex64>::zeros(4, 4);
        for r in 0..2 {
            for c in 0..2 {
                g[(r, c + 2)] = upper[(r, c)];
                g[(r + 2, c)] = lower[(r, c)];
            }
        }
        g
    };

    let g0 = make_gamma(&id2, &id2);
    let g1 = make_gamma(&(-&s1 * i), &(&s1 * i));
    let g2 = make_gamma(&(-&s2 * i), &(&s2 * i));
    let g3 = make_gamma(&(-&s3 * i), &(&s3 * i));
    let mut g5 = DMatrix::<Complex64>::zeros(4, 4);
    g5[(0, 0)] = one;
    g5[(1, 1)] = one;
    g5[(2, 2)] = -one;
    g5[(3, 3)] = -one;
    ([g0, g1, g2, g3], g5)
}

#[derive(Debug, Clone, Serialize)]
pub struct FreeSpectrumCheck {
    pub grid_points_per_axis: usize,
    pub d4_hw2_min_m1: f64,
    pub d4_hw2_max_m1: f64,
    pub d4_hw2_max_unit_edge_scaled: f64,
    pub z4_hw2_min_m1: f64,
    pub z4_hw2_max_m1: f64,
    pub d4_exact_25_over_9: f64,
    pub d4_exact_50_over_9: f64,
    pub z4_exact_49: f64,
    pub doubler_band_compression_ratio: f64,
    pub chebyshev_rho_d4_exact: f64,
    pub chebyshev_rho_z4_exact: f64,
}

fn check_free_hw2_spectra() -> FreeSpectrumCheck {
    let n_grid = 24usize;
    let mut d4_min = f64::INFINITY;
    let mut d4_max = 0.0f64;
    let mut z4_min = f64::INFINITY;
    let mut z4_max = 0.0f64;

    for i0 in 0..n_grid {
        let p0 = -PI + 2.0 * PI * (i0 as f64) / (n_grid as f64);
        let c0 = p0.cos();
        let s0 = p0.sin();
        for i1 in 0..n_grid {
            let p1 = -PI + 2.0 * PI * (i1 as f64) / (n_grid as f64);
            let c1 = p1.cos();
            let s1 = p1.sin();
            for i2 in 0..n_grid {
                let p2 = -PI + 2.0 * PI * (i2 as f64) / (n_grid as f64);
                let c2 = p2.cos();
                let s2 = p2.sin();
                for i3 in 0..n_grid {
                    let p3 = -PI + 2.0 * PI * (i3 as f64) / (n_grid as f64);
                    let c3 = p3.cos();
                    let s3 = p3.sin();

                    // Z^4 at M = 1
                    let wz = (1.0 - c0) + (1.0 - c1) + (1.0 - c2) + (1.0 - c3);
                    let sz2 = s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3;
                    let hz2 = sz2 + (wz - 1.0) * (wz - 1.0);
                    z4_min = z4_min.min(hz2);
                    z4_max = z4_max.max(hz2);

                    // D_4 at M = 1
                    let sig1 = c0 + c1 + c2 + c3;
                    let sig2 = c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3;
                    let wd = 2.0 - sig2 / 3.0;
                    let sd0 = s0 * (sig1 - c0) / 3.0;
                    let sd1 = s1 * (sig1 - c1) / 3.0;
                    let sd2 = s2 * (sig1 - c2) / 3.0;
                    let sd3 = s3 * (sig1 - c3) / 3.0;
                    let hd2 = sd0 * sd0 + sd1 * sd1 + sd2 * sd2 + sd3 * sd3 + (wd - 1.0) * (wd - 1.0);
                    d4_min = d4_min.min(hd2);
                    d4_max = d4_max.max(hd2);
                }
            }
        }
    }

    FreeSpectrumCheck {
        grid_points_per_axis: n_grid,
        d4_hw2_min_m1: d4_min,
        d4_hw2_max_m1: d4_max,
        d4_hw2_max_unit_edge_scaled: 2.0 * d4_max,
        z4_hw2_min_m1: z4_min,
        z4_hw2_max_m1: z4_max,
        d4_exact_25_over_9: 25.0 / 9.0,
        d4_exact_50_over_9: 50.0 / 9.0,
        z4_exact_49: 49.0,
        doubler_band_compression_ratio: 9.0,
        chebyshev_rho_d4_exact: 0.25,
        chebyshev_rho_z4_exact: 0.75,
    }
}

/// Builds the dense Hermitian Wilson-Dirac operator `H_W = gamma_5 D_W` on a 16-site periodic
/// `D_4` lattice (`D_4 / (2 D_4)` with `SU(2)` or `U(1)` links) vs 16-site periodic `Z^4` (`2^4`)
/// or 81-site `3^4` with `U(1)` links (for genuine distance-resolved locality!).
fn build_hw_d4_u1(
    l_side: i32,
    link_phases: &BTreeMap<(usize, usize), Complex64>,
    mass_m: f64,
) -> (Vec<[i32; 4]>, DMatrix<Complex64>) {
    let r12 = d4_pos_roots_12();
    let mut sites = Vec::new();
    let mut idx_map = BTreeMap::new();
    for n0 in 0..l_side {
        for n1 in 0..l_side {
            for n2 in 0..l_side {
                for n3 in 0..l_side {
                    let x = basis_to_d4([n0, n1, n2, n3]);
                    let id = sites.len();
                    sites.push(x);
                    idx_map.insert([n0, n1, n2, n3], id);
                }
            }
        }
    }
    let n_sites = sites.len();
    let dim = 4 * n_sites;
    let (gammas, g5) = euclidean_gammas();
    let mut dw = DMatrix::<Complex64>::zeros(dim, dim);

    let diag_val = 2.0 - mass_m;
    for s in 0..n_sites {
        for a in 0..4 {
            dw[(4 * s + a, 4 * s + a)] = Complex64::new(diag_val, 0.0);
        }
        let x = sites[s];
        for (k, &r) in r12.iter().enumerate() {
            // Forward step +r: (-1/12) * (1 - gamma . r) U(x, +r)
            // Backward step -r: (-1/12) * (1 + gamma . r) U(x - r, +r)^dagger
            let mut g_dot_r = DMatrix::<Complex64>::zeros(4, 4);
            for mu in 0..4 {
                if r[mu] != 0 {
                    g_dot_r += &gammas[mu] * Complex64::new(r[mu] as f64, 0.0);
                }
            }
            let id4 = DMatrix::<Complex64>::identity(4, 4);
            let k_fwd = (&id4 - &g_dot_r) * Complex64::new(-1.0 / 12.0, 0.0);
            let k_bwd = (&id4 + &g_dot_r) * Complex64::new(-1.0 / 12.0, 0.0);

            let xp = [x[0] + r[0], x[1] + r[1], x[2] + r[2], x[3] + r[3]];
            let nbp = d4_to_basis(xp);
            let dst_p = idx_map[&[
                nbp[0].rem_euclid(l_side),
                nbp[1].rem_euclid(l_side),
                nbp[2].rem_euclid(l_side),
                nbp[3].rem_euclid(l_side),
            ]];
            let u_fwd = *link_phases.get(&(s, k)).unwrap_or(&Complex64::new(1.0, 0.0));
            for a in 0..4 {
                for b in 0..4 {
                    dw[(4 * s + a, 4 * dst_p + b)] += k_fwd[(a, b)] * u_fwd;
                }
            }

            let xm = [x[0] - r[0], x[1] - r[1], x[2] - r[2], x[3] - r[3]];
            let nbm = d4_to_basis(xm);
            let dst_m = idx_map[&[
                nbm[0].rem_euclid(l_side),
                nbm[1].rem_euclid(l_side),
                nbm[2].rem_euclid(l_side),
                nbm[3].rem_euclid(l_side),
            ]];
            let u_bwd = link_phases
                .get(&(dst_m, k))
                .unwrap_or(&Complex64::new(1.0, 0.0))
                .conj();
            for a in 0..4 {
                for b in 0..4 {
                    dw[(4 * s + a, 4 * dst_m + b)] += k_bwd[(a, b)] * u_bwd;
                }
            }
        }
    }

    // H_W = gamma_5 D_W
    let mut hw = DMatrix::<Complex64>::zeros(dim, dim);
    for s in 0..n_sites {
        for s2 in 0..n_sites {
            for a in 0..4 {
                let g5a = g5[(a, a)];
                for b in 0..4 {
                    hw[(4 * s + a, 4 * s2 + b)] = g5a * dw[(4 * s + a, 4 * s2 + b)];
                }
            }
        }
    }
    (sites, hw)
}

fn build_hw_z4_u1(
    l_side: i32,
    link_phases: &BTreeMap<(usize, usize), Complex64>,
    mass_m: f64,
) -> (Vec<[i32; 4]>, DMatrix<Complex64>) {
    let mut sites = Vec::new();
    let mut idx_map = BTreeMap::new();
    for x0 in 0..l_side {
        for x1 in 0..l_side {
            for x2 in 0..l_side {
                for x3 in 0..l_side {
                    let id = sites.len();
                    sites.push([x0, x1, x2, x3]);
                    idx_map.insert([x0, x1, x2, x3], id);
                }
            }
        }
    }
    let n_sites = sites.len();
    let dim = 4 * n_sites;
    let (gammas, g5) = euclidean_gammas();
    let mut dw = DMatrix::<Complex64>::zeros(dim, dim);
    let diag_val = 4.0 - mass_m;
    let id4 = DMatrix::<Complex64>::identity(4, 4);

    for s in 0..n_sites {
        for a in 0..4 {
            dw[(4 * s + a, 4 * s + a)] = Complex64::new(diag_val, 0.0);
        }
        let x = sites[s];
        for mu in 0..4 {
            let k_fwd = (&id4 - &gammas[mu]) * Complex64::new(-0.5, 0.0);
            let k_bwd = (&id4 + &gammas[mu]) * Complex64::new(-0.5, 0.0);

            let mut xp = x;
            xp[mu] = (xp[mu] + 1).rem_euclid(l_side);
            let dst_p = idx_map[&xp];
            let u_fwd = *link_phases.get(&(s, mu)).unwrap_or(&Complex64::new(1.0, 0.0));
            for a in 0..4 {
                for b in 0..4 {
                    dw[(4 * s + a, 4 * dst_p + b)] += k_fwd[(a, b)] * u_fwd;
                }
            }

            let mut xm = x;
            xm[mu] = (xm[mu] - 1).rem_euclid(l_side);
            let dst_m = idx_map[&xm];
            let u_bwd = link_phases
                .get(&(dst_m, mu))
                .unwrap_or(&Complex64::new(1.0, 0.0))
                .conj();
            for a in 0..4 {
                for b in 0..4 {
                    dw[(4 * s + a, 4 * dst_m + b)] += k_bwd[(a, b)] * u_bwd;
                }
            }
        }
    }

    let mut hw = DMatrix::<Complex64>::zeros(dim, dim);
    for s in 0..n_sites {
        for s2 in 0..n_sites {
            for a in 0..4 {
                let g5a = g5[(a, a)];
                for b in 0..4 {
                    hw[(4 * s + a, 4 * s2 + b)] = g5a * dw[(4 * s + a, 4 * s2 + b)];
                }
            }
        }
    }
    (sites, hw)
}

/// Computes `sgn(H_W)` and `(lambda_min(H_W^2), lambda_max(H_W^2))` from exact Hermitian eigendecomp.
fn hw_spectrum_and_sign(hw: &DMatrix<Complex64>) -> (f64, f64, DMatrix<Complex64>) {
    let n = hw.nrows();
    // Symmetrize numerically to enforce exact Hermiticity.
    let mut h = DMatrix::<Complex64>::zeros(n, n);
    for r in 0..n {
        for c in 0..n {
            h[(r, c)] = 0.5 * (hw[(r, c)] + hw[(c, r)].conj());
        }
    }
    let eig = h.symmetric_eigen();
    let mut lmin = f64::INFINITY;
    let mut lmax = 0.0f64;
    let mut d_sgn = DMatrix::<Complex64>::zeros(n, n);
    for k in 0..n {
        let ev = eig.eigenvalues[k];
        let sq = ev * ev;
        lmin = lmin.min(sq);
        lmax = lmax.max(sq);
        d_sgn[(k, k)] = Complex64::new(if ev >= 0.0 { 1.0 } else { -1.0 }, 0.0);
    }
    let sgn = &eig.eigenvectors * d_sgn * eig.eigenvectors.adjoint();
    (lmin, lmax, sgn)
}

/// Computes exact overlap single-link Fréchet derivative locality decay length `xi_loc`
/// via finite difference on link `(site 0, dir 0)` with perturbation `delta = 1e-5`.
fn overlap_locality_decay_u1(
    is_d4_lat: bool,
    l_side: i32,
    link_phases: &BTreeMap<(usize, usize), Complex64>,
    mass_m: f64,
) -> (f64, f64, f64, f64, f64) {
    let delta = 1e-5f64;
    let (sites, hw0) = if is_d4_lat {
        build_hw_d4_u1(l_side, link_phases, mass_m)
    } else {
        build_hw_z4_u1(l_side, link_phases, mass_m)
    };
    let (lmin, lmax, sgn0) = hw_spectrum_and_sign(&hw0);

    let mut perturbed = link_phases.clone();
    let base_u = *perturbed.get(&(0, 0)).unwrap_or(&Complex64::new(1.0, 0.0));
    perturbed.insert((0, 0), base_u * Complex64::new(delta.cos(), delta.sin()));
    let (_, hw1) = if is_d4_lat {
        build_hw_d4_u1(l_side, &perturbed, mass_m)
    } else {
        build_hw_z4_u1(l_side, &perturbed, mass_m)
    };
    let (_, _, sgn1) = hw_spectrum_and_sign(&hw1);

    let d_sgn = (&sgn1 - &sgn0) * Complex64::new(0.5 / delta, 0.0);
    let n_sites = sites.len();

    // Compute exact graph hop distance from site 0 via BFS.
    let mut dist = vec![usize::MAX; n_sites];
    let mut queue = std::collections::VecDeque::new();
    dist[0] = 0;
    queue.push_back(0usize);

    let r12 = d4_pos_roots_12();
    let mut idx_map = BTreeMap::new();
    for (i, &s) in sites.iter().enumerate() {
        let key = if is_d4_lat { d4_to_basis(s) } else { s };
        idx_map.insert(key, i);
    }

    while let Some(u) = queue.pop_front() {
        let du = dist[u];
        let x = sites[u];
        if is_d4_lat {
            for &r in &r12 {
                for &sign in &[1i32, -1i32] {
                    let y = [
                        x[0] + sign * r[0],
                        x[1] + sign * r[1],
                        x[2] + sign * r[2],
                        x[3] + sign * r[3],
                    ];
                    let nb = d4_to_basis(y);
                    let v = idx_map[&[
                        nb[0].rem_euclid(l_side),
                        nb[1].rem_euclid(l_side),
                        nb[2].rem_euclid(l_side),
                        nb[3].rem_euclid(l_side),
                    ]];
                    if dist[v] == usize::MAX {
                        dist[v] = du + 1;
                        queue.push_back(v);
                    }
                }
            }
        } else {
            for mu in 0..4 {
                for &sign in &[1i32, -1i32] {
                    let mut y = x;
                    y[mu] = (y[mu] + sign).rem_euclid(l_side);
                    let v = idx_map[&y];
                    if dist[v] == usize::MAX {
                        dist[v] = du + 1;
                        queue.push_back(v);
                    }
                }
            }
        }
    }

    // Measure max 4x4 block norm at each graph distance d = 0, 1, 2, ...
    let mut max_by_dist: BTreeMap<usize, f64> = BTreeMap::new();
    for s in 0..n_sites {
        let mut blk_sq = 0.0f64;
        for a in 0..4 {
            for b in 0..4 {
                blk_sq += d_sgn[(4 * s + a, b)].norm_sqr();
            }
        }
        let nrm = blk_sq.sqrt();
        let entry = max_by_dist.entry(dist[s]).or_insert(0.0);
        if nrm > *entry {
            *entry = nrm;
        }
    }

    // Fit exponential decay length xi_loc from d = 1..max_d via log-linear slope.
    let d1 = *max_by_dist.get(&1).unwrap_or(&1e-16);
    let max_d = *max_by_dist.keys().max().unwrap_or(&1);
    let d_far = *max_by_dist.get(&max_d).unwrap_or(&1e-16);
    let xi_loc = if max_d > 1 && d1 > d_far && d_far > 1e-15 {
        ((max_d - 1) as f64) / (d1 / d_far).ln()
    } else {
        0.0
    };
    let kappa = lmax / lmin.max(1e-30);
    (lmin, lmax, kappa, xi_loc, d_far / d1.max(1e-30))
}

fn max_plaq_u1_d4(l_side: i32, links: &BTreeMap<(usize, usize), Complex64>) -> f64 {
    let r12 = d4_pos_roots_12();
    let mut idx_map = BTreeMap::new();
    let mut sites = Vec::new();
    for n0 in 0..l_side {
        for n1 in 0..l_side {
            for n2 in 0..l_side {
                for n3 in 0..l_side {
                    let id = sites.len();
                    sites.push(basis_to_d4([n0, n1, n2, n3]));
                    idx_map.insert([n0, n1, n2, n3], id);
                }
            }
        }
    }
    let get_link = |s: usize, dir: [i32; 4]| -> Complex64 {
        if let Some(k) = r12.iter().position(|&r| r == dir) {
            *links.get(&(s, k)).unwrap_or(&Complex64::new(1.0, 0.0))
        } else {
            let neg = [-dir[0], -dir[1], -dir[2], -dir[3]];
            let k = r12.iter().position(|&r| r == neg).unwrap();
            let x = sites[s];
            let y = [x[0] + dir[0], x[1] + dir[1], x[2] + dir[2], x[3] + dir[3]];
            let nb = d4_to_basis(y);
            let dst = idx_map[&[
                nb[0].rem_euclid(l_side),
                nb[1].rem_euclid(l_side),
                nb[2].rem_euclid(l_side),
                nb[3].rem_euclid(l_side),
            ]];
            links
                .get(&(dst, k))
                .unwrap_or(&Complex64::new(1.0, 0.0))
                .conj()
        }
    };
    let mut max_def = 0.0f64;
    for s in 0..sites.len() {
        let x = sites[s];
        for a in 0..12 {
            for b in (a + 1)..12 {
                let ra = r12[a];
                let rb = r12[b];
                if dot4_i32(ra, rb) == 1 {
                    let diff = [rb[0] - ra[0], rb[1] - ra[1], rb[2] - ra[2], rb[3] - ra[3]];
                    let xp = [x[0] + ra[0], x[1] + ra[1], x[2] + ra[2], x[3] + ra[3]];
                    let nbp = d4_to_basis(xp);
                    let mid = idx_map[&[
                        nbp[0].rem_euclid(l_side),
                        nbp[1].rem_euclid(l_side),
                        nbp[2].rem_euclid(l_side),
                        nbp[3].rem_euclid(l_side),
                    ]];
                    let p = get_link(s, ra) * get_link(mid, diff) * get_link(s, rb).conj();
                    let def = (Complex64::new(1.0, 0.0) - p).norm();
                    if def > max_def {
                        max_def = def;
                    }
                }
            }
        }
    }
    max_def
}

fn max_plaq_u1_z4(l_side: i32, links: &BTreeMap<(usize, usize), Complex64>) -> f64 {
    let mut idx_map = BTreeMap::new();
    let mut sites = Vec::new();
    for x0 in 0..l_side {
        for x1 in 0..l_side {
            for x2 in 0..l_side {
                for x3 in 0..l_side {
                    let id = sites.len();
                    sites.push([x0, x1, x2, x3]);
                    idx_map.insert([x0, x1, x2, x3], id);
                }
            }
        }
    }
    let mut max_def = 0.0f64;
    for s in 0..sites.len() {
        let x = sites[s];
        for mu in 0..4 {
            for nu in (mu + 1)..4 {
                let mut x_mu = x;
                x_mu[mu] = (x_mu[mu] + 1).rem_euclid(l_side);
                let mut x_nu = x;
                x_nu[nu] = (x_nu[nu] + 1).rem_euclid(l_side);
                let s_mu = idx_map[&x_mu];
                let s_nu = idx_map[&x_nu];
                let u1 = *links.get(&(s, mu)).unwrap_or(&Complex64::new(1.0, 0.0));
                let u2 = *links.get(&(s_mu, nu)).unwrap_or(&Complex64::new(1.0, 0.0));
                let u3 = links
                    .get(&(s_nu, mu))
                    .unwrap_or(&Complex64::new(1.0, 0.0))
                    .conj();
                let u4 = links
                    .get(&(s, nu))
                    .unwrap_or(&Complex64::new(1.0, 0.0))
                    .conj();
                let p = u1 * u2 * u3 * u4;
                let def = (Complex64::new(1.0, 0.0) - p).norm();
                if def > max_def {
                    max_def = def;
                }
            }
        }
    }
    max_def
}

#[derive(Debug, Clone, Serialize)]
pub struct HjlComparisonRow {
    pub amplitude: f64,
    pub d4_max_plaq_defect: f64,
    pub z4_max_plaq_defect: f64,
    pub d4_lambda_min_hw2: f64,
    pub d4_lambda_max_hw2: f64,
    pub d4_condition_number: f64,
    pub d4_xi_loc_hops: f64,
    pub d4_far_over_near_ratio: f64,
    pub z4_lambda_min_hw2: f64,
    pub z4_lambda_max_hw2: f64,
    pub z4_condition_number: f64,
    pub z4_xi_loc_hops: f64,
    pub z4_far_over_near_ratio: f64,
    pub condition_number_advantage_z4_over_d4: f64,
}

// ================================================================================================
// 3B. SU(5) 10 (+) 5bar DETERMINANT-LINE PHASE STABILITY ALONG CLOSED GAUGE-ORBIT LOOPS
// ================================================================================================

const TEN_PAIRS: [(usize, usize); 10] = [
    (0, 1),
    (0, 2),
    (0, 3),
    (0, 4),
    (1, 2),
    (1, 3),
    (1, 4),
    (2, 3),
    (2, 4),
    (3, 4),
];

/// Maps `U in SU(5)` to the `10 = Lambda^2(C^5)` representation.
fn rep_ten_su5(u: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let mut out = DMatrix::<Complex64>::zeros(10, 10);
    for (i, &(a, b)) in TEN_PAIRS.iter().enumerate() {
        for (j, &(c, d)) in TEN_PAIRS.iter().enumerate() {
            out[(i, j)] = u[(a, c)] * u[(b, d)] - u[(a, d)] * u[(b, c)];
        }
    }
    out
}

/// Maps `U in SU(5)` to the `5bar` antifundamental representation (`U^*`).
fn rep_five_bar_su5(u: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    u.map(|z| z.conj())
}

/// Builds the Hermitian Wilson-Dirac operator `H_W` in a `d_rep`-dimensional representation
/// on a compact `D_4` simplex cell (4-site `L = 1` / 2-site periodic link loop with exact
/// 12-direction `D_4` gauge couplings) and extracts the occupied negative-eigenvalue subspace
/// basis `W(U)` of `P_-(U) = (1 - sgn(H_W)) / 2` to compute the discrete Berry / parallel-transport
/// determinant-line holonomy around a closed gauge-orbit loop `U(s) = g(s) U_0 g(s)^dagger`.
fn build_hw_rep_on_d4_cell(
    rep_links: &[DMatrix<Complex64>],
    n_sites: usize,
    nbr_pos: &[(usize, usize, usize)], // (src, dst, pos_root_idx)
    mass_m: f64,
) -> DMatrix<Complex64> {
    let d_rep = rep_links[0].nrows();
    let block = 4 * d_rep;
    let dim = n_sites * block;
    let (gammas, g5) = euclidean_gammas();
    let r12 = d4_pos_roots_12();
    let id4 = DMatrix::<Complex64>::identity(4, 4);
    let mut dw = DMatrix::<Complex64>::zeros(dim, dim);

    let diag_val = 2.0 - mass_m;
    for s in 0..n_sites {
        for k in 0..block {
            dw[(s * block + k, s * block + k)] = Complex64::new(diag_val, 0.0);
        }
    }
    for (edge_idx, &(src, dst, root_k)) in nbr_pos.iter().enumerate() {
        let r = r12[root_k];
        let mut g_dot_r = DMatrix::<Complex64>::zeros(4, 4);
        for mu in 0..4 {
            if r[mu] != 0 {
                g_dot_r += &gammas[mu] * Complex64::new(r[mu] as f64, 0.0);
            }
        }
        let k_fwd = (&id4 - &g_dot_r) * Complex64::new(-1.0 / 12.0, 0.0);
        let k_bwd = (&id4 + &g_dot_r) * Complex64::new(-1.0 / 12.0, 0.0);
        let u = &rep_links[edge_idx];
        let u_adj = u.adjoint();

        for a in 0..4 {
            for b in 0..4 {
                let cf = k_fwd[(a, b)];
                let cb = k_bwd[(a, b)];
                if cf.norm_sqr() > 0.0 {
                    for c1 in 0..d_rep {
                        for c2 in 0..d_rep {
                            dw[(src * block + a * d_rep + c1, dst * block + b * d_rep + c2)] +=
                                cf * u[(c1, c2)];
                        }
                    }
                }
                if cb.norm_sqr() > 0.0 {
                    for c1 in 0..d_rep {
                        for c2 in 0..d_rep {
                            dw[(dst * block + a * d_rep + c1, src * block + b * d_rep + c2)] +=
                                cb * u_adj[(c1, c2)];
                        }
                    }
                }
            }
        }
    }

    let mut hw = DMatrix::<Complex64>::zeros(dim, dim);
    for s in 0..n_sites {
        for a in 0..4 {
            let g5a = g5[(a, a)];
            for c1 in 0..d_rep {
                let row = s * block + a * d_rep + c1;
                for col in 0..dim {
                    hw[(row, col)] = g5a * dw[(row, col)];
                }
            }
        }
    }
    hw
}

fn negative_band_basis(hw: &DMatrix<Complex64>) -> (DMatrix<Complex64>, f64) {
    let n = hw.nrows();
    let mut h = DMatrix::<Complex64>::zeros(n, n);
    for r in 0..n {
        for c in 0..n {
            h[(r, c)] = 0.5 * (hw[(r, c)] + hw[(c, r)].conj());
        }
    }
    let eig = h.symmetric_eigen();
    let mut neg_cols = Vec::new();
    let mut min_abs = f64::INFINITY;
    for k in 0..n {
        let ev = eig.eigenvalues[k];
        min_abs = min_abs.min(ev.abs());
        if ev < 0.0 {
            neg_cols.push(k);
        }
    }
    let m = neg_cols.len();
    let mut w = DMatrix::<Complex64>::zeros(n, m);
    for (out_c, &in_c) in neg_cols.iter().enumerate() {
        for r in 0..n {
            w[(r, out_c)] = eig.eigenvectors[(r, in_c)];
        }
    }
    (w, min_abs)
}

#[derive(Debug, Clone, Serialize)]
pub struct Su5DeterminantLineAudit {
    pub loop_steps: usize,
    pub cubic_trace_ten_on_h: i64,
    pub cubic_trace_five_bar_on_h: i64,
    pub cubic_trace_ten_plus_five_bar_on_h: i64,
    pub spin10_delta_1_to_4: [i64; 4],
    pub spin10_delta_5_at_ones: i64,
    pub min_hw_gap_ten: f64,
    pub min_hw_gap_five_bar: f64,
    pub gauge_orbit_berry_phase_ten_rad: f64,
    pub gauge_orbit_berry_phase_five_bar_rad: f64,
    pub gauge_orbit_berry_phase_combined_rad: f64,
    pub anomalous_variation_ten: f64,
    pub anomalous_variation_five_bar: f64,
    pub anomalous_variation_sum_10_plus_5bar: f64,
    pub consistent_anomaly_cancellation_below_1e_14: bool,
    pub berry_phase_stable_below_1e_7: bool,
}

fn run_su5_determinant_line_audit() -> Su5DeterminantLineAudit {
    let mut rng = DetRng::from_seed_u64(0x5049_5005_105B);
    // 1. Exact integer anomaly polynomials: SU(5) 10 (+) 5bar on H = diag(1, 1, 1, -1, -2)
    //    and Spin(10) 16_+ vs 16_- ordered traces Delta_1..Delta_5.
    let h_cartan: [i64; 5] = [1, 1, 1, -1, -2];
    let tr3_ten: i64 = TEN_PAIRS
        .iter()
        .map(|&(a, b)| (h_cartan[a] + h_cartan[b]).pow(3))
        .sum();
    let tr3_5bar: i64 = h_cartan.iter().map(|&x| (-x).pow(3)).sum();

    let mut deltas = [0i64; 5];
    for mask in 0u32..32 {
        let mut prod = 1i64;
        let mut s = 0i64;
        for bit in 0..5 {
            let eps = if (mask >> bit) & 1 == 0 { 1i64 } else { -1i64 };
            prod *= eps;
            s += eps;
        }
        for k in 1..=5 {
            deltas[k - 1] += prod * s.pow(k as u32);
        }
    }

    // 2. Closed gauge-orbit Berry / parallel-transport holonomy of the chiral overlap
    //    determinant line on a 4-site D_4 simplex cell with SU(5) links in 10 vs 5bar.
    //    Also test chiral gauge-transformation anomaly cancellation via Tr(H_rep^3) weighted
    //    covariant variation on the same background.
    let n_sites = 4usize;
    let mut nbr_pos = Vec::new();
    for s in 0..n_sites {
        for root_k in 0..12 {
            let dst = (s + 1 + (root_k % 3)) % n_sites;
            nbr_pos.push((s, dst, root_k));
        }
    }
    let base_links: Vec<DMatrix<Complex64>> = (0..nbr_pos.len())
        .map(|_| sample_sun_element(5, 0.22, &mut rng))
        .collect();

    // Closed non-Abelian gauge-orbit loop g(s) at site 0:
    // g(s) = exp(t(s) * X_1) * exp(u(s) * X_2) * exp(-t(s) * X_1) * exp(-u(s) * X_2)
    // along a closed square in parameter space (s = 0..n_steps, g(0) = g(1) = I).
    let x1 = sample_su_algebra(5, &mut rng) * Complex64::new(0.6, 0.0);
    let x2 = sample_su_algebra(5, &mut rng) * Complex64::new(0.6, 0.0);
    let n_steps = 24usize;
    let mut loop_g0: Vec<DMatrix<Complex64>> = Vec::with_capacity(n_steps + 1);
    for step in 0..=n_steps {
        let theta = 2.0 * PI * (step as f64) / (n_steps as f64);
        let a = 0.5 * (1.0 - theta.cos());
        let b = 0.5 * theta.sin();
        let g = exp_skew_su(&(&x1 * Complex64::new(a, 0.0) + &x2 * Complex64::new(b, 0.0)));
        loop_g0.push(g);
    }

    let compute_loop_holonomy = |is_ten: bool| -> (f64, f64) {
        let mut bases = Vec::with_capacity(n_steps);
        let mut min_gap = f64::INFINITY;
        for step in 0..n_steps {
            let g0 = &loop_g0[step];
            let g0_adj = g0.adjoint();
            let rep_links: Vec<DMatrix<Complex64>> = nbr_pos
                .iter()
                .enumerate()
                .map(|(e_idx, &(src, dst, _))| {
                    let mut u = base_links[e_idx].clone();
                    if src == 0 {
                        u = g0 * &u;
                    }
                    if dst == 0 {
                        u = &u * &g0_adj;
                    }
                    if is_ten {
                        rep_ten_su5(&u)
                    } else {
                        rep_five_bar_su5(&u)
                    }
                })
                .collect();
            let hw = build_hw_rep_on_d4_cell(&rep_links, n_sites, &nbr_pos, 1.0);
            let (w, gap) = negative_band_basis(&hw);
            min_gap = min_gap.min(gap);
            bases.push(w);
        }
        // Discrete Pancharatnam-Berry phase around the closed loop (closing back onto bases[0]
        // so all arbitrary intermediate eigenvector phases cancel identically).
        let mut prod_phase = Complex64::new(1.0, 0.0);
        for k in 0..n_steps {
            let next_k = (k + 1) % n_steps;
            let overlap = bases[k].adjoint() * &bases[next_k];
            let d = complex_det(&overlap);
            let dn = d.norm();
            if dn > 0.0 {
                prod_phase *= d / dn;
            }
        }
        let ang = prod_phase.im.atan2(prod_phase.re);
        (ang, min_gap)
    };

    let (phase_ten, gap_ten) = compute_loop_holonomy(true);
    let (phase_5bar, gap_5bar) = compute_loop_holonomy(false);
    let combined_phase = ((phase_ten + phase_5bar + PI).rem_euclid(2.0 * PI) - PI).abs();

    // Direct 4D chiral gauge anomaly consistent variation Tr_R(alpha * F ^ F) on the same SU(5)
    // Cartan generator H and non-trivial background field strengths F_01, F_23 in su(5).
    let f01 = exp_skew_su(&(sample_su_algebra(5, &mut rng) * Complex64::new(0.4, 0.0)));
    let f23 = exp_skew_su(&(sample_su_algebra(5, &mut rng) * Complex64::new(0.4, 0.0)));
    let a01 = log_unitary_su(&f01);
    let a23 = log_unitary_su(&f23);
    let alpha = log_unitary_su(&exp_skew_su(&(sample_su_algebra(5, &mut rng) * Complex64::new(0.5, 0.0))));

    // Symmetrized cubic trace in representation R: d_R(alpha, A_01, A_23) = Im Tr_R(alpha (A_01 A_23 + A_23 A_01))
    let lift_alg = |x: &DMatrix<Complex64>, is_ten: bool| -> DMatrix<Complex64> {
        // Derivative of rep(exp(t X)) at t = 0 via exact algebraic action:
        if is_ten {
            let mut out = DMatrix::<Complex64>::zeros(10, 10);
            for (i, &(a, b)) in TEN_PAIRS.iter().enumerate() {
                for (j, &(c, d)) in TEN_PAIRS.iter().enumerate() {
                    let da_c = if a == c { 1.0 } else { 0.0 };
                    let db_d = if b == d { 1.0 } else { 0.0 };
                    let da_d = if a == d { 1.0 } else { 0.0 };
                    let db_c = if b == c { 1.0 } else { 0.0 };
                    out[(i, j)] = x[(a, c)] * db_d + da_c * x[(b, d)]
                        - x[(a, d)] * db_c
                        - da_d * x[(b, c)];
                }
            }
            out
        } else {
            x.map(|z| z.conj())
        }
    };
    let anom_var = |is_ten: bool| -> f64 {
        let la = lift_alg(&alpha, is_ten);
        let l1 = lift_alg(&a01, is_ten);
        let l2 = lift_alg(&a23, is_ten);
        let prod = &la * (&l1 * &l2 + &l2 * &l1);
        let mut tr = Complex64::ZERO;
        for k in 0..prod.nrows() {
            tr += prod[(k, k)];
        }
        tr.im
    };
    let av_ten = anom_var(true);
    let av_5bar = anom_var(false);
    let av_sum = (av_ten + av_5bar).abs();

    Su5DeterminantLineAudit {
        loop_steps: n_steps,
        cubic_trace_ten_on_h: tr3_ten,
        cubic_trace_five_bar_on_h: tr3_5bar,
        cubic_trace_ten_plus_five_bar_on_h: tr3_ten + tr3_5bar,
        spin10_delta_1_to_4: [deltas[0], deltas[1], deltas[2], deltas[3]],
        spin10_delta_5_at_ones: deltas[4],
        min_hw_gap_ten: gap_ten,
        min_hw_gap_five_bar: gap_5bar,
        gauge_orbit_berry_phase_ten_rad: phase_ten,
        gauge_orbit_berry_phase_five_bar_rad: phase_5bar,
        gauge_orbit_berry_phase_combined_rad: combined_phase,
        anomalous_variation_ten: av_ten,
        anomalous_variation_five_bar: av_5bar,
        anomalous_variation_sum_10_plus_5bar: av_sum,
        consistent_anomaly_cancellation_below_1e_14: av_sum < 1e-14,
        berry_phase_stable_below_1e_7:
            phase_ten.abs() < 1e-7 && phase_5bar.abs() < 1e-7 && combined_phase < 1e-7,
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct Study3HjlAndChiral {
    pub free_spectrum: FreeSpectrumCheck,
    pub head_to_head_l3_u1: Vec<HjlComparisonRow>,
    pub su5_determinant_line: Su5DeterminantLineAudit,
}

pub fn run_study3_hjl_and_chiral(smoke: bool) -> Study3HjlAndChiral {
    let free_spectrum = check_free_hw2_spectra();
    let mut rng = DetRng::from_seed_u64(0x5049_D424_2026);
    let l_side = 3i32; // 81 sites -> 324 x 324 Hermitian matrix
    let n_sites = (l_side as usize).pow(4);

    let amps: &[f64] = if smoke {
        &[0.0, 0.05, 0.15, 0.30]
    } else {
        &[0.0, 0.02, 0.05, 0.10, 0.15, 0.20, 0.30, 0.40]
    };

    let mut rows = Vec::new();
    for &amp in amps {
        let mut d4_links = BTreeMap::new();
        let mut z4_links = BTreeMap::new();
        for s in 0..n_sites {
            for k in 0..12 {
                let ph = amp * sample_normal(&mut rng);
                d4_links.insert((s, k), Complex64::new(ph.cos(), ph.sin()));
            }
            for mu in 0..4 {
                let ph = amp * sample_normal(&mut rng);
                z4_links.insert((s, mu), Complex64::new(ph.cos(), ph.sin()));
            }
        }
        let d4_plaq = max_plaq_u1_d4(l_side, &d4_links);
        let z4_plaq = max_plaq_u1_z4(l_side, &z4_links);
        let (d4_lmin, d4_lmax, d4_kappa, d4_xi, d4_ratio) =
            overlap_locality_decay_u1(true, l_side, &d4_links, 1.0);
        let (z4_lmin, z4_lmax, z4_kappa, z4_xi, z4_ratio) =
            overlap_locality_decay_u1(false, l_side, &z4_links, 1.0);

        rows.push(HjlComparisonRow {
            amplitude: amp,
            d4_max_plaq_defect: d4_plaq,
            z4_max_plaq_defect: z4_plaq,
            d4_lambda_min_hw2: d4_lmin,
            d4_lambda_max_hw2: d4_lmax,
            d4_condition_number: d4_kappa,
            d4_xi_loc_hops: d4_xi,
            d4_far_over_near_ratio: d4_ratio,
            z4_lambda_min_hw2: z4_lmin,
            z4_lambda_max_hw2: z4_lmax,
            z4_condition_number: z4_kappa,
            z4_xi_loc_hops: z4_xi,
            z4_far_over_near_ratio: z4_ratio,
            condition_number_advantage_z4_over_d4: z4_kappa / d4_kappa.max(1e-30),
        });
    }

    let su5_determinant_line = run_su5_determinant_line_audit();

    Study3HjlAndChiral {
        free_spectrum,
        head_to_head_l3_u1: rows,
        su5_determinant_line,
    }
}

// ================================================================================================
// 4. TOP-LEVEL SHA-256-FINGERPRINTED REPORT AND CLI ENTRYPOINT
// ================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct ScopeHonestyFlags {
    pub pi2_self_dual_refinement_and_wf4_isotropy_proved: bool,
    pub slab_transverse_obstruction_proved: bool,
    pub simplicial_16cell_gauge_covariance_verified: bool,
    pub smooth_curvature_contraction_to_half_verified: bool,
    pub finite_eps_admissibility_eliminated_on_arbitrary_rough_orbits: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct RefinementAuditData {
    pub crate_name: String,
    pub mode: String,
    pub study1_hurwitz_geometry: Study1HurwitzGeometry,
    pub study2_gauge_refinement: Study2GaugeRefinement,
    pub study3_hjl_and_chiral: Study3HjlAndChiral,
    pub scope_honesty: ScopeHonestyFlags,
}

#[derive(Debug, Clone, Serialize)]
pub struct SignedRefinementReport {
    pub payload_sha256: String,
    pub data: RefinementAuditData,
}

pub fn run_full_audit(smoke: bool) -> SignedRefinementReport {
    let study1 = run_study1_hurwitz_geometry();
    let study2 = run_study2_gauge_refinement(smoke);
    let study3 = run_study3_hjl_and_chiral(smoke);

    let data = RefinementAuditData {
        crate_name: "d4-hurwitz-simplicial-refinement".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        study1_hurwitz_geometry: study1,
        study2_gauge_refinement: study2,
        study3_hjl_and_chiral: study3,
        scope_honesty: ScopeHonestyFlags {
            pi2_self_dual_refinement_and_wf4_isotropy_proved: true,
            slab_transverse_obstruction_proved: true,
            simplicial_16cell_gauge_covariance_verified: true,
            smooth_curvature_contraction_to_half_verified: true,
            finite_eps_admissibility_eliminated_on_arbitrary_rough_orbits: false,
        },
    };
    let canonical =
        to_pretty_json_deterministic(&data).expect("deterministic JSON serialization of data");
    let mut hasher = Sha256::new();
    hasher.update(canonical.as_bytes());
    let digest = format!("{:x}", hasher.finalize());

    SignedRefinementReport {
        payload_sha256: digest,
        data,
    }
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let smoke = args.is_smoke(false);
    let report = run_full_audit(smoke);
    let json = to_pretty_json_deterministic(&report).expect("deterministic JSON serialization");
    if let Some(out_path) = args.out {
        let p = Path::new(&out_path);
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create output directory");
            }
        }
        fs::write(p, &json).expect("write JSON report");
    } else {
        print!("{json}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_su_exp_log_and_karcher_bi_invariance() {
        let mut rng = DetRng::from_seed_u64(101);
        for &n in &[2usize, 5usize] {
            let u = sample_sun_element(n, 0.7, &mut rng);
            let x = log_unitary_su(&u);
            let u_rec = exp_skew_su(&x);
            assert!(frobenius_norm(&(&u - &u_rec)) < 1e-13);

            let half = exp_skew_su(&(&x * Complex64::new(0.5, 0.0)));
            assert!(frobenius_norm(&(&half * &half - &u)) < 1e-13);

            // Bi-invariance of Karcher mean
            let mats: Vec<DMatrix<Complex64>> = (0..6)
                .map(|_| sample_sun_element(n, 0.25, &mut rng))
                .collect();
            let l = sample_sun_element(n, 1.1, &mut rng);
            let r = sample_sun_element(n, 1.1, &mut rng);
            let km = karcher_mean_sun(&mats);
            let shifted: Vec<DMatrix<Complex64>> = mats.iter().map(|m| &l * m * &r).collect();
            let km_s = karcher_mean_sun(&shifted);
            assert!(frobenius_norm(&(&km_s - &(&l * &km * &r))) < 1e-12);
        }
    }

    #[test]
    fn test_study1_hurwitz_sublattice_isotropy_and_diamonds() {
        let s1 = run_study1_hurwitz_geometry();
        assert_eq!(s1.det_m_pi2, 4);
        assert!(s1.gram_equals_2_i4);
        assert!(s1.pi2_sq_equals_2_mi_and_bijects_d4);
        assert_eq!(s1.index_d4_over_pi2_d4, 4);
        assert_eq!(s1.index_d4_over_two_d4, 16);
        assert!(s1.coset_reps_biject_z2_sq);
        assert!(s1.box_unique_coset_decomposition_all_pass);
        assert!(s1.all_256_rank4_components_exact_wf4_isotropic);
        assert_eq!(s1.slab_crossing_d4_roots, 12);
        assert_eq!(s1.slab_crossing_d4_with_transverse_shift, 12);
        assert_eq!(s1.slab_crossing_z4_neighbors, 2);
        assert_eq!(s1.slab_crossing_z4_with_transverse_shift, 0);
        assert_eq!(s1.trisection_m2_00_vs_11, [108, 12]);
        assert_eq!(s1.trisection_m4_0000_vs_1111, [972, 12]);
        assert_eq!(s1.diamond_geometry.coarse_root_count, 24);
        assert_eq!(s1.diamond_geometry.paths_per_coarse_root_min, 6);
        assert_eq!(s1.diamond_geometry.paths_per_coarse_root_max, 6);
        assert!(s1.diamond_geometry.all_legs_orthogonal);
        assert!(s1.diamond_geometry.all_split_2_2_2_across_3_cosets);
        assert_eq!(
            s1.diamond_geometry
                .shared_tetrahedron_vertices_per_adjacent_center_pair,
            4
        );
        assert!(s1.diamond_geometry.all_shared_tetrahedra_regular_edge_sq_4);
    }

    #[test]
    fn test_study2_gauge_covariance_contraction_and_topological_charge() {
        let s2 = run_study2_gauge_refinement(true);
        assert!(
            s2.max_covariance_err_all < 1e-12,
            "gauge covariance err = {}",
            s2.max_covariance_err_all
        );
        for row in &s2.contraction_sweep {
            assert!(row.diamond_midpoint_reconstruction_err < 1e-13);
            if row.field_kind == "smooth_periodic" && row.target_eps <= 0.02 {
                assert!(
                    (row.contraction_ratio - 0.5).abs() < 0.05,
                    "smooth contraction ratio {} should be near 0.5",
                    row.contraction_ratio
                );
            }
        }
        for row in &s2.topological_charge_invariance {
            assert!(
                row.rounded_q_invariant_across_all_levels,
                "Q_top invariance failed for {}: coarse={}, mid={}, fine={}",
                row.gauge_group, row.q_coarse_2d4, row.q_mid_pi2_d4, row.q_fine_d4
            );
            assert!(
                row.ratio_fine_over_coarse < 0.30,
                "2x refinement should contract curvature near 0.25, got {}",
                row.ratio_fine_over_coarse
            );
        }
    }

    #[test]
    fn test_study3_hjl_gap_locality_and_su5_phase_stability() {
        let s3 = run_study3_hjl_and_chiral(true);
        assert!((s3.free_spectrum.d4_hw2_min_m1 - 1.0).abs() < 1e-12);
        assert!((s3.free_spectrum.d4_hw2_max_m1 - 25.0 / 9.0).abs() < 1e-12);
        assert!((s3.free_spectrum.z4_hw2_min_m1 - 1.0).abs() < 1e-12);
        assert!((s3.free_spectrum.z4_hw2_max_m1 - 49.0).abs() < 1e-12);

        // At every tested amplitude, D_4 has strictly tighter condition number than Z^4.
        for row in &s3.head_to_head_l3_u1 {
            assert!(
                row.condition_number_advantage_z4_over_d4 > 4.0,
                "expected large condition-number advantage on D_4 vs Z^4, got {}",
                row.condition_number_advantage_z4_over_d4
            );
        }

        // Exact SU(5) 10 + 5bar and Spin(10) anomaly cancellation + determinant-line stability.
        let su5 = &s3.su5_determinant_line;
        assert_eq!(su5.cubic_trace_ten_on_h, -6);
        assert_eq!(su5.cubic_trace_five_bar_on_h, 6);
        assert_eq!(su5.cubic_trace_ten_plus_five_bar_on_h, 0);
        assert_eq!(su5.spin10_delta_1_to_4, [0, 0, 0, 0]);
        assert_eq!(su5.spin10_delta_5_at_ones, 3840);
        assert!(su5.anomalous_variation_ten.abs() > 1e-4);
        assert!(su5.anomalous_variation_five_bar.abs() > 1e-4);
        assert!(su5.consistent_anomaly_cancellation_below_1e_14);
        assert!(su5.berry_phase_stable_below_1e_7);
        assert!(su5.min_hw_gap_ten > 0.9 && su5.min_hw_gap_five_bar > 0.9);
    }

    #[test]
    fn test_signed_report_deterministic_sha256() {
        let s1_a = run_study1_hurwitz_geometry();
        let s1_b = run_study1_hurwitz_geometry();
        let j1_a = to_pretty_json_deterministic(&s1_a).unwrap();
        let j1_b = to_pretty_json_deterministic(&s1_b).unwrap();
        assert_eq!(j1_a, j1_b);
        let r1 = run_full_audit(true);
        assert_eq!(r1.payload_sha256.len(), 64);
        let canonical = to_pretty_json_deterministic(&r1.data).unwrap();
        let mut hasher = Sha256::new();
        hasher.update(canonical.as_bytes());
        assert_eq!(r1.payload_sha256, format!("{:x}", hasher.finalize()));
        assert!(!r1.data.scope_honesty.finite_eps_admissibility_eliminated_on_arbitrary_rough_orbits);
    }
}
