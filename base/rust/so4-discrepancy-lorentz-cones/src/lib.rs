#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact rational `SO(4)` Hurwitz Hecke spectral engine, `S^3` spherical-harmonic discrepancy
//! benchmark, and multi-species generalized Lorentz-cone auditor.
//!
//! Covers three verified components:
//! 1. Exact `Ratio<i128>` Hecke spectral engine for odd primes `p in {5, 7, 11, 13, 17}` acting
//!    on `SO(3)` spherical harmonics `V_j` (`j = 1..6`), certifying octahedral-isotypic rational
//!    eigenvalues and multiplicity-2 quadratic blocks against the Lubotzky-Phillips-Sarnak
//!    Ramanujan ceiling `2 sqrt(p) / (p + 1)`, exact degree-6 `P_6` contraction, and the 3D fixed
//!    subspace (`lambda = 1`) of every single-generator cyclic Hurwitz orbit.
//! 2. `SO(4)` / `S^3` spherical-harmonic `L^2` discrepancy benchmark (`l = 2, 4, 6, 8, 10, 12`)
//!    contrasting finite `2T` (24) and `W(F_4)` (1152) floors, single-axis cyclic orbits `R_{q_5}^t`
//!    stuck at `O(1)` at `l = 2`, non-Abelian `S_5` Hurwitz Hecke walks and non-backtracking LPS
//!    trees decaying exponentially at exact spectral rates, and deterministic ChaCha20 Monte Carlo.
//! 3. General `K`-species 3D and 4D SPD Lorentz-cone auditor certifying `GL(d, R) x R_{>0}`
//!    invariance, orthogonal Frobenius decomposition `d (r - 1)^2 + ||M_0||_F^2`, `(K - 1)`-parameter
//!    `A_4` / `2T` speed-ratio persistence, single-boost `r = 1` locking, and coupled 2-species
//!    wave-equation hybridization.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::d4::d4_roots_24;
use base::json::to_pretty_json_deterministic;
use base::linalg::symmetric_eigen_sorted;
use base::quat::{hurwitz_2t_24, Quat};
use base::rng::DetRng;
use clap::Parser;
use nalgebra::DMatrix;
use num_bigint::BigInt;
use num_rational::Ratio;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::Serialize;

type Rat = Ratio<i128>;
type BigRat = Ratio<BigInt>;

/// Canonical primes audited by the exact Hurwitz Hecke spectral engine.
pub const HECKE_PRIMES: [i128; 5] = [5, 7, 11, 13, 17];

/// Harmonic degrees audited in the `S^3` discrepancy benchmark.
pub const DISCREPANCY_DEGREES: [usize; 6] = [2, 4, 6, 8, 10, 12];

fn rat(n: i128, d: i128) -> Rat {
    Rat::new(n, d)
}

fn to_big_rat(r: Rat) -> BigRat {
    BigRat::new(BigInt::from(*r.numer()), BigInt::from(*r.denom()))
}

fn from_big_rat(r: &BigRat) -> Rat {
    let n = r
        .numer()
        .to_i128()
        .expect("exact numerator fits inside i128");
    let d = r
        .denom()
        .to_i128()
        .expect("exact denominator fits inside i128");
    Rat::new(n, d)
}

fn rat_to_f64(r: Rat) -> f64 {
    (*r.numer() as f64) / (*r.denom() as f64)
}

fn format_rat(r: Rat) -> String {
    if *r.denom() == 1 {
        format!("{}", r.numer())
    } else {
        format!("{}/{}", r.numer(), r.denom())
    }
}

fn factorial_i128(n: usize) -> i128 {
    (1..=n as i128).product::<i128>().max(1)
}

// ============================================================================
// Part 1: Exact Ratio<i128> Hecke Spectral Engine
// ============================================================================

/// Returns the canonical `p + 1` integer quaternion generators `S_p` of norm `p`
/// (`p in {5, 7, 11, 13, 17}`), standardized modulo `{+-1}`:
/// - for `p = 1 (mod 4)`: `a > 0` odd and `b, c, d` even,
/// - for `p = 3 (mod 4)`: `a >= 0` even and `b, c, d` odd, with first nonzero `(b, c, d) > 0`
///   whenever `a == 0`.
pub fn lps_generators(p: i128) -> Vec<[i128; 4]> {
    let bound = (p as f64).sqrt().floor() as i128;
    let mod4 = p.rem_euclid(4);
    let mut gens = Vec::new();
    for a in 0..=bound {
        if mod4 == 1 && a.rem_euclid(2) != 1 {
            continue;
        }
        if mod4 == 3 && a.rem_euclid(2) != 0 {
            continue;
        }
        for b in -bound..=bound {
            if mod4 == 1 && b.rem_euclid(2) != 0 {
                continue;
            }
            if mod4 == 3 && b.rem_euclid(2) != 1 {
                continue;
            }
            for c in -bound..=bound {
                if mod4 == 1 && c.rem_euclid(2) != 0 {
                    continue;
                }
                if mod4 == 3 && c.rem_euclid(2) != 1 {
                    continue;
                }
                for d in -bound..=bound {
                    if mod4 == 1 && d.rem_euclid(2) != 0 {
                        continue;
                    }
                    if mod4 == 3 && d.rem_euclid(2) != 1 {
                        continue;
                    }
                    if a * a + b * b + c * c + d * d == p {
                        if a > 0 {
                            gens.push([a, b, c, d]);
                        } else if a == 0 {
                            let first_pos = if b != 0 {
                                b > 0
                            } else if c != 0 {
                                c > 0
                            } else {
                                d > 0
                            };
                            if first_pos {
                                gens.push([a, b, c, d]);
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(
        gens.len() as i128,
        p + 1,
        "expected p + 1 generators for prime {p}"
    );
    gens
}

/// Exact rational `SO(3)` adjoint rotation matrix `Ad(q)` for integer quaternion `q = (w, x, y, z)`.
pub fn ad_so3_rat(q: [i128; 4]) -> [[Rat; 3]; 3] {
    let [w, x, y, z] = q;
    let n = w * w + x * x + y * y + z * z;
    assert!(n > 0);
    [
        [
            rat(w * w + x * x - y * y - z * z, n),
            rat(2 * (x * y - w * z), n),
            rat(2 * (x * z + w * y), n),
        ],
        [
            rat(2 * (x * y + w * z), n),
            rat(w * w - x * x + y * y - z * z, n),
            rat(2 * (y * z - w * x), n),
        ],
        [
            rat(2 * (x * z - w * y), n),
            rat(2 * (y * z + w * x), n),
            rat(w * w - x * x - y * y + z * z, n),
        ],
    ]
}

/// Exact integer degree-6 harmonic polynomial `P_6(k)` in four variables.
pub fn eval_p6_i128(k: [i128; 4]) -> i128 {
    let s6: i128 = k.iter().map(|&x| x.pow(6)).sum();
    let mut s42 = 0i128;
    for i in 0..4 {
        for j in 0..4 {
            if i != j {
                s42 += k[i].pow(4) * k[j].pow(2);
            }
        }
    }
    let mut s222 = 0i128;
    for i in 0..4 {
        for j in (i + 1)..4 {
            for l in (j + 1)..4 {
                s222 += k[i].pow(2) * k[j].pow(2) * k[l].pow(2);
            }
        }
    }
    s6 - 5 * s42 + 30 * s222
}

/// Floating-point degree-6 harmonic polynomial `P_6(k)` in four variables.
pub fn eval_p6_f64(k: [f64; 4]) -> f64 {
    let s2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2] + k[3] * k[3];
    let s4 = k[0].powi(4) + k[1].powi(4) + k[2].powi(4) + k[3].powi(4);
    let s6 = k[0].powi(6) + k[1].powi(6) + k[2].powi(6) + k[3].powi(6);
    16.0 * s6 - 20.0 * s4 * s2 + 5.0 * s2.powi(3)
}

/// Exact left quaternion multiplication `L_q k` in `Z^4`.
pub fn quat_left_mul_i128(q: [i128; 4], k: [i128; 4]) -> [i128; 4] {
    let [w, x, y, z] = q;
    let [a, b, c, d] = k;
    [
        w * a - x * b - y * c - z * d,
        x * a + w * b - z * c + y * d,
        y * a + z * b + w * c - x * d,
        z * a - y * b + x * c + w * d,
    ]
}

fn monomials_3d(deg: usize) -> Vec<[usize; 3]> {
    let mut out = Vec::new();
    for a in (0..=deg).rev() {
        for b in (0..=(deg - a)).rev() {
            out.push([a, b, deg - a - b]);
        }
    }
    out
}

fn nullspace_rat(mat: &[Vec<Rat>], ncols: usize) -> Vec<Vec<Rat>> {
    let nrows = mat.len();
    let mut a: Vec<Vec<Rat>> = mat.to_vec();
    let mut pivots = Vec::new();
    let mut r = 0;
    for c in 0..ncols {
        let mut piv = None;
        for (i, row) in a.iter().enumerate().skip(r) {
            if !row[c].is_zero() {
                piv = Some(i);
                break;
            }
        }
        let Some(p_idx) = piv else { continue };
        a.swap(r, p_idx);
        let inv = Rat::one() / a[r][c];
        for cell in a[r].iter_mut().take(ncols) {
            *cell *= inv;
        }
        for i in 0..nrows {
            if i != r && !a[i][c].is_zero() {
                let factor = a[i][c];
                for j in 0..ncols {
                    let sub = factor * a[r][j];
                    a[i][j] -= sub;
                }
            }
        }
        pivots.push(c);
        r += 1;
    }
    let mut basis = Vec::new();
    for fc in 0..ncols {
        if pivots.contains(&fc) {
            continue;
        }
        let mut v = vec![Rat::zero(); ncols];
        v[fc] = Rat::one();
        for (row_idx, &pc) in pivots.iter().enumerate() {
            v[pc] = -a[row_idx][fc];
        }
        basis.push(v);
    }
    basis
}

fn row_basis_rat(rows: &[Vec<Rat>], ncols: usize) -> Vec<Vec<Rat>> {
    let nrows = rows.len();
    let mut a = rows.to_vec();
    let mut r = 0;
    for c in 0..ncols {
        let mut piv = None;
        for (i, row) in a.iter().enumerate().skip(r) {
            if !row[c].is_zero() {
                piv = Some(i);
                break;
            }
        }
        let Some(p_idx) = piv else { continue };
        a.swap(r, p_idx);
        let inv = Rat::one() / a[r][c];
        for cell in a[r].iter_mut().take(ncols) {
            *cell *= inv;
        }
        for i in 0..nrows {
            if i != r && !a[i][c].is_zero() {
                let factor = a[i][c];
                for j in 0..ncols {
                    let sub = factor * a[r][j];
                    a[i][j] -= sub;
                }
            }
        }
        r += 1;
    }
    a.into_iter()
        .take(r)
        .filter(|row| row.iter().any(|x| !x.is_zero()))
        .collect()
}

fn harmonic_basis_3d(j: usize) -> (Vec<[usize; 3]>, Vec<Vec<Rat>>) {
    let src = monomials_3d(j);
    if j < 2 {
        let d = src.len();
        let mut eye = vec![vec![Rat::zero(); d]; d];
        for (i, row) in eye.iter_mut().enumerate() {
            row[i] = Rat::one();
        }
        return (src, eye);
    }
    let dst = monomials_3d(j - 2);
    let mut dst_idx = BTreeMap::new();
    for (i, &m) in dst.iter().enumerate() {
        dst_idx.insert(m, i);
    }
    let mut lap = vec![vec![Rat::zero(); src.len()]; dst.len()];
    for (col, &[a, b, c]) in src.iter().enumerate() {
        if a >= 2 {
            let row = dst_idx[&[a - 2, b, c]];
            lap[row][col] += rat((a * (a - 1)) as i128, 1);
        }
        if b >= 2 {
            let row = dst_idx[&[a, b - 2, c]];
            lap[row][col] += rat((b * (b - 1)) as i128, 1);
        }
        if c >= 2 {
            let row = dst_idx[&[a, b, c - 2]];
            lap[row][col] += rat((c * (c - 1)) as i128, 1);
        }
    }
    let basis = nullspace_rat(&lap, src.len());
    assert_eq!(basis.len(), 2 * j + 1);
    (src, basis)
}

fn mul_poly_3d(
    p1: &BTreeMap<[usize; 3], Rat>,
    p2: &BTreeMap<[usize; 3], Rat>,
) -> BTreeMap<[usize; 3], Rat> {
    let mut out = BTreeMap::new();
    for (&m1, &v1) in p1 {
        if v1.is_zero() {
            continue;
        }
        for (&m2, &v2) in p2 {
            if v2.is_zero() {
                continue;
            }
            let key = [m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2]];
            let entry = out.entry(key).or_insert_with(Rat::zero);
            *entry += v1 * v2;
        }
    }
    out.retain(|_, v| !v.is_zero());
    out
}

fn pow_poly_3d(p: &BTreeMap<[usize; 3], Rat>, exp: usize) -> BTreeMap<[usize; 3], Rat> {
    let mut acc = BTreeMap::new();
    acc.insert([0, 0, 0], Rat::one());
    for _ in 0..exp {
        acc = mul_poly_3d(&acc, p);
    }
    acc
}

fn apply_so3_to_poly_rat(rot: &[[Rat; 3]; 3], poly: &[Rat], src: &[[usize; 3]]) -> Vec<Rat> {
    let mut idx = BTreeMap::new();
    for (i, &m) in src.iter().enumerate() {
        idx.insert(m, i);
    }
    let mut lin = [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()];
    for axis in 0..3 {
        if !rot[axis][0].is_zero() {
            lin[axis].insert([1, 0, 0], rot[axis][0]);
        }
        if !rot[axis][1].is_zero() {
            lin[axis].insert([0, 1, 0], rot[axis][1]);
        }
        if !rot[axis][2].is_zero() {
            lin[axis].insert([0, 0, 1], rot[axis][2]);
        }
    }
    let max_deg = src.first().map(|m| m[0] + m[1] + m[2]).unwrap_or(0);
    let mut pows: [Vec<BTreeMap<[usize; 3], Rat>>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    for axis in 0..3 {
        for e in 0..=max_deg {
            pows[axis].push(pow_poly_3d(&lin[axis], e));
        }
    }
    let mut out = vec![Rat::zero(); src.len()];
    for (ci, &coeff) in poly.iter().enumerate() {
        if coeff.is_zero() {
            continue;
        }
        let [a, b, c] = src[ci];
        let ab = mul_poly_3d(&pows[0][a], &pows[1][b]);
        let term = mul_poly_3d(&ab, &pows[2][c]);
        for (m, v) in term {
            if !v.is_zero() {
                out[idx[&m]] += coeff * v;
            }
        }
    }
    out
}

/// Precomputed exact rational coordinate extractor `C` (`d x m`) such that `C * B = I_d`
/// for the harmonic basis columns `B` (`m x d`).
fn basis_left_inverse_rat(basis: &[Vec<Rat>]) -> Vec<Vec<Rat>> {
    let d = basis.len();
    let m = basis[0].len();
    // Solve B * X = vec by picking `d` pivot rows of B and inverting the `d x d` submatrix.
    let mut a = vec![vec![Rat::zero(); d]; m];
    for r in 0..m {
        for c in 0..d {
            a[r][c] = basis[c][r];
        }
    }
    let mut row_perm: Vec<usize> = (0..m).collect();
    let mut cur = 0;
    for c in 0..d {
        let mut piv = None;
        for (i, row) in a.iter().enumerate().skip(cur) {
            if !row[c].is_zero() {
                piv = Some(i);
                break;
            }
        }
        let p_idx = piv.expect("harmonic basis has full column rank");
        a.swap(cur, p_idx);
        row_perm.swap(cur, p_idx);
        let inv = Rat::one() / a[cur][c];
        for cell in a[cur].iter_mut().take(d) {
            *cell *= inv;
        }
        for i in 0..m {
            if i != cur && !a[i][c].is_zero() {
                let f = a[i][c];
                for j in 0..d {
                    let sub = f * a[cur][j];
                    a[i][j] -= sub;
                }
            }
        }
        cur += 1;
    }
    let chosen_rows = &row_perm[..d];
    // Invert the exact `d x d` matrix M[r][c] = basis[c][chosen_rows[r]].
    let mut aug = vec![vec![Rat::zero(); 2 * d]; d];
    for r in 0..d {
        for c in 0..d {
            aug[r][c] = basis[c][chosen_rows[r]];
        }
        aug[r][d + r] = Rat::one();
    }
    for c in 0..d {
        let mut piv = None;
        for (i, row) in aug.iter().enumerate().skip(c) {
            if !row[c].is_zero() {
                piv = Some(i);
                break;
            }
        }
        let p_idx = piv.expect("pivot rows are nonsingular");
        aug.swap(c, p_idx);
        let inv = Rat::one() / aug[c][c];
        for cell in aug[c].iter_mut() {
            *cell *= inv;
        }
        for i in 0..d {
            if i != c && !aug[i][c].is_zero() {
                let f = aug[i][c];
                for j in 0..(2 * d) {
                    let sub = f * aug[c][j];
                    aug[i][j] -= sub;
                }
            }
        }
    }
    let mut left_inv = vec![vec![Rat::zero(); m]; d];
    for r in 0..d {
        for (col_idx, &orig_row) in chosen_rows.iter().enumerate() {
            left_inv[r][orig_row] = aug[r][d + col_idx];
        }
    }
    left_inv
}

fn coords_in_basis(left_inv: &[Vec<Rat>], vec: &[Rat]) -> Vec<Rat> {
    let d = left_inv.len();
    let m = vec.len();
    let mut out = vec![Rat::zero(); d];
    for r in 0..d {
        let mut sum = Rat::zero();
        for c in 0..m {
            if !left_inv[r][c].is_zero() && !vec[c].is_zero() {
                sum += left_inv[r][c] * vec[c];
            }
        }
        out[r] = sum;
    }
    out
}

fn fischer_inner_rat(u: &[Rat], v: &[Rat], src: &[[usize; 3]]) -> Rat {
    let mut s = Rat::zero();
    for (i, &[a, b, c]) in src.iter().enumerate() {
        if !u[i].is_zero() && !v[i].is_zero() {
            let w = factorial_i128(a) * factorial_i128(b) * factorial_i128(c);
            s += u[i] * v[i] * rat(w, 1);
        }
    }
    s
}

/// Generates all 24 integer rotation matrices of the chiral octahedral group `O subset SO(3, Z)`.
fn octahedral_group_24() -> Vec<[[i8; 3]; 3]> {
    let perms: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let parities: [i8; 6] = [1, -1, -1, 1, 1, -1];
    let mut out = Vec::with_capacity(24);
    for (pi, &p) in perms.iter().enumerate() {
        for &s0 in &[-1i8, 1] {
            for &s1 in &[-1i8, 1] {
                for &s2 in &[-1i8, 1] {
                    if parities[pi] * s0 * s1 * s2 == 1 {
                        let mut m = [[0i8; 3]; 3];
                        m[0][p[0]] = s0;
                        m[1][p[1]] = s1;
                        m[2][p[2]] = s2;
                        out.push(m);
                    }
                }
            }
        }
    }
    assert_eq!(out.len(), 24);
    out
}

/// Conjugacy class index of `g in O`:
/// 0: I (1), 1: C_3 (8), 2: C_2 axial (3), 3: C_4 (6), 4: C_2' face-diagonal (6).
fn octahedral_class(g: &[[i8; 3]; 3]) -> usize {
    let tr = g[0][0] + g[1][1] + g[2][2];
    match tr {
        3 => 0,
        0 => 1,
        1 => 3,
        -1 => {
            let is_diag = g[0][1] == 0
                && g[0][2] == 0
                && g[1][0] == 0
                && g[1][2] == 0
                && g[2][0] == 0
                && g[2][1] == 0;
            if is_diag {
                2
            } else {
                4
            }
        }
        _ => panic!("unexpected trace {tr} in O subset SO(3, Z)"),
    }
}

const OCTAHEDRAL_IRREPS: [(&str, i128, [i128; 5]); 5] = [
    ("A1", 1, [1, 1, 1, 1, 1]),
    ("A2", 1, [1, 1, 1, -1, -1]),
    ("E", 2, [2, -1, 2, 0, 0]),
    ("T1", 3, [3, 0, -1, 1, -1]),
    ("T2", 3, [3, 0, -1, -1, 1]),
];

fn apply_oct_to_poly_rat(g: &[[i8; 3]; 3], poly: &[Rat], src: &[[usize; 3]]) -> Vec<Rat> {
    // Each row r of g has exactly one nonzero entry at column col[r] with sign sgn[r].
    let mut col = [0usize; 3];
    let mut sgn = [0i8; 3];
    for r in 0..3 {
        for c in 0..3 {
            if g[r][c] != 0 {
                col[r] = c;
                sgn[r] = g[r][c];
            }
        }
    }
    let mut idx = BTreeMap::new();
    for (i, &m) in src.iter().enumerate() {
        idx.insert(m, i);
    }
    let mut out = vec![Rat::zero(); src.len()];
    for (ci, &coeff) in poly.iter().enumerate() {
        if coeff.is_zero() {
            continue;
        }
        let degs = src[ci];
        // (g x)_0^{a} (g x)_1^{b} (g x)_2^{c}
        let mut target = [0usize; 3];
        let mut sign_prod = 1i128;
        for r in 0..3 {
            target[col[r]] += degs[r];
            if sgn[r] < 0 && degs[r] % 2 == 1 {
                sign_prod = -sign_prod;
            }
        }
        out[idx[&target]] += coeff * rat(sign_prod, 1);
    }
    out
}

fn mat_vec_big(mat: &[Vec<BigRat>], v: &[BigRat]) -> Vec<BigRat> {
    let d = mat.len();
    let mut out = vec![BigRat::zero(); d];
    for r in 0..d {
        let mut acc = BigRat::zero();
        for c in 0..d {
            if !mat[r][c].is_zero() && !v[c].is_zero() {
                acc += &mat[r][c] * &v[c];
            }
        }
        out[r] = acc;
    }
    out
}

/// Exact certified spectral block of `T_p` on an octahedral isotypic component of `V_j`.
#[derive(Debug, Clone, Serialize)]
pub struct HeckeSpectralBlock {
    pub irrep: String,
    pub irrep_dim: usize,
    pub multiplicity_in_vj: usize,
    pub block_kind: String,
    pub exact_eigenvalue: Option<String>,
    pub exact_quad_trace: Option<String>,
    pub exact_quad_det: Option<String>,
    pub numerical_eigenvalues: Vec<f64>,
    pub ramanujan_certified_exact: bool,
}

/// Full exact and numerical spectral report of `T_p` acting on `V_j` (`dim = 2j + 1`).
#[derive(Debug, Clone, Serialize)]
pub struct HeckeDegreeReport {
    pub j: usize,
    pub dim: usize,
    pub exact_trace: String,
    pub self_adjoint_exact: bool,
    pub max_abs_eigenvalue: f64,
    pub ramanujan_bound: f64,
    pub ramanujan_all_exact: bool,
    pub numeric_eigenvalues: Vec<f64>,
    pub max_exact_vs_numeric_err: f64,
    pub blocks: Vec<HeckeSpectralBlock>,
}

/// Exact `P_6` contraction certificate for `T_p`.
#[derive(Debug, Clone, Serialize)]
pub struct P6ContractionReport {
    pub exact_c6: String,
    pub c6_f64: f64,
    pub abs_c6: f64,
    pub matches_v3_a2_exact: bool,
    pub ramanujan_certified_exact: bool,
    pub test_vectors_verified: usize,
}

/// Exact 3D fixed-subspace certificate for a single-generator cyclic orbit `{R_{q_p}^k}`.
#[derive(Debug, Clone, Serialize)]
pub struct SingleGeneratorReport {
    pub generator: [i128; 4],
    pub fixed_subspace_dim_sym2: usize,
    pub horizon_16_fixed_dim: usize,
    pub max_fixed_vector_error: f64,
}

/// Full per-prime spectral report for `p in {5, 7, 11, 13, 17}`.
#[derive(Debug, Clone, Serialize)]
pub struct HeckePrimeReport {
    pub prime: i128,
    pub generator_count: usize,
    pub ramanujan_bound: f64,
    pub ramanujan_bound_sq_exact: String,
    pub degrees: Vec<HeckeDegreeReport>,
    pub p6_contraction: P6ContractionReport,
    pub single_generator_obstruction: SingleGeneratorReport,
}

/// Exact `Ratio<i128>` Hecke matrix on `V_j` (kept public for unit tests and spectral predictions).
pub struct ExactHeckeMatrix {
    pub dim: usize,
    pub entries: Vec<Vec<Rat>>,
    pub gram: Vec<Vec<Rat>>,
}

/// Builds the exact `Ratio<i128>` matrix of `T_p` on `V_j` and its Fischer Gram matrix.
pub fn build_hecke_matrix_rat(p: i128, j: usize) -> ExactHeckeMatrix {
    let gens = lps_generators(p);
    let rots: Vec<[[Rat; 3]; 3]> = gens.iter().map(|&q| ad_so3_rat(q)).collect();
    let (src, basis) = harmonic_basis_3d(j);
    let left_inv = basis_left_inverse_rat(&basis);
    let d = basis.len();
    let inv_deg = rat(1, gens.len() as i128);

    let mut mat = vec![vec![Rat::zero(); d]; d];
    for col in 0..d {
        let mut acc = vec![Rat::zero(); src.len()];
        for rot in &rots {
            let rotated = apply_so3_to_poly_rat(rot, &basis[col], &src);
            for (dst, &val) in acc.iter_mut().zip(rotated.iter()) {
                *dst += val;
            }
        }
        for val in &mut acc {
            *val *= inv_deg;
        }
        let coords = coords_in_basis(&left_inv, &acc);
        for row in 0..d {
            mat[row][col] = coords[row];
        }
    }

    let mut gram = vec![vec![Rat::zero(); d]; d];
    for a in 0..d {
        for b in 0..d {
            gram[a][b] = fischer_inner_rat(&basis[a], &basis[b], &src);
        }
    }

    ExactHeckeMatrix {
        dim: d,
        entries: mat,
        gram,
    }
}

/// Computes `Tr(T^power)` numerically via Cholesky-orthonormalized symmetric matrix eigenvalues.
pub fn orthonormalized_eigenvalues(hm: &ExactHeckeMatrix) -> Vec<f64> {
    let d = hm.dim;
    let g_mat = DMatrix::from_fn(d, d, |r, c| rat_to_f64(hm.gram[r][c]));
    let chol = g_mat.cholesky().expect("Fischer Gram matrix is SPD");
    let l = chol.l();
    let l_inv = l
        .clone()
        .try_inverse()
        .expect("Cholesky factor is invertible");
    let t_mat = DMatrix::from_fn(d, d, |r, c| rat_to_f64(hm.entries[r][c]));
    let t_sym = l.transpose() * t_mat * l_inv.transpose();
    let mut row_major = Vec::with_capacity(d * d);
    for r in 0..d {
        for c in 0..d {
            assert!(
                (t_sym[(r, c)] - t_sym[(c, r)]).abs() < 1e-11,
                "orthonormalized T_p must be symmetric"
            );
            row_major.push(t_sym[(r, c)]);
        }
    }
    symmetric_eigen_sorted(d, &row_major).0
}

fn verify_self_adjoint_exact(hm: &ExactHeckeMatrix) -> bool {
    let d = hm.dim;
    for i in 0..d {
        for j in 0..d {
            let mut lhs = BigRat::zero();
            let mut rhs = BigRat::zero();
            for k in 0..d {
                lhs += to_big_rat(hm.gram[i][k]) * to_big_rat(hm.entries[k][j]);
                rhs += to_big_rat(hm.entries[k][i]) * to_big_rat(hm.gram[k][j]);
            }
            if lhs != rhs {
                return false;
            }
        }
    }
    true
}

/// Certifies exact `|lambda|^2 <= 4p / (p + 1)^2` for a rational eigenvalue.
fn ramanujan_cert_rational(lam: Rat, p: i128) -> bool {
    let lam_b = to_big_rat(lam);
    let b_sq = BigRat::new(BigInt::from(4 * p), BigInt::from((p + 1) * (p + 1)));
    &lam_b * &lam_b <= b_sq
}

/// Certifies exact `max(|lambda_1|, |lambda_2|) <= 2 sqrt(p) / (p + 1)` for quadratic
/// `x^2 - tau x + delta = 0` using pure exact rational inequalities.
fn ramanujan_cert_quadratic(tau: Rat, delta: Rat, p: i128) -> bool {
    let tau_b = to_big_rat(tau);
    let delta_b = to_big_rat(delta);
    let b_sq = BigRat::new(BigInt::from(4 * p), BigInt::from((p + 1) * (p + 1)));
    let four = BigRat::from_integer(BigInt::from(4));
    let disc = &tau_b * &tau_b - &four * &delta_b;
    let sum_bd = &b_sq + &delta_b;
    let lhs = &tau_b * &tau_b * &b_sq;
    let rhs = &sum_bd * &sum_bd;
    !disc.is_negative() && (&tau_b * &tau_b <= &four * &b_sq) && !sum_bd.is_negative() && lhs <= rhs
}

/// Runs the exact `Ratio<i128>` Hecke spectral engine for prime `p` across `j = 1..=6`.
pub fn audit_hecke_prime(p: i128) -> HeckePrimeReport {
    let gens = lps_generators(p);
    let ram = 2.0 * (p as f64).sqrt() / ((p + 1) as f64);
    let ram_sq = rat(4 * p, (p + 1) * (p + 1));
    let oct = octahedral_group_24();
    let mut degrees = Vec::with_capacity(6);
    let mut v3_a2_exact: Option<Rat> = None;

    for j in 1..=6 {
        let (src, basis) = harmonic_basis_3d(j);
        let left_inv = basis_left_inverse_rat(&basis);
        let hm = build_hecke_matrix_rat(p, j);
        let d = hm.dim;
        let self_adjoint_exact = verify_self_adjoint_exact(&hm);
        assert!(self_adjoint_exact, "T_{p} on V_{j} failed exact self-adjointness");

        let exact_trace_rat: Rat = (0..d).map(|i| hm.entries[i][i]).sum();
        let num_eigs = orthonormalized_eigenvalues(&hm);

        // Build exact octahedral representation matrices rho_j(g) in the harmonic basis.
        let mut oct_mats: Vec<Vec<Vec<Rat>>> = Vec::with_capacity(24);
        let mut oct_classes: Vec<usize> = Vec::with_capacity(24);
        for g in &oct {
            oct_classes.push(octahedral_class(g));
            let mut mg = vec![vec![Rat::zero(); d]; d];
            for col in 0..d {
                let rot_poly = apply_oct_to_poly_rat(g, &basis[col], &src);
                let coords = coords_in_basis(&left_inv, &rot_poly);
                for row in 0..d {
                    mg[row][col] = coords[row];
                }
            }
            oct_mats.push(mg);
        }

        let t_big: Vec<Vec<BigRat>> = hm
            .entries
            .iter()
            .map(|row| row.iter().map(|&v| to_big_rat(v)).collect())
            .collect();

        let mut blocks = Vec::new();
        let mut reconstructed_eigs = Vec::with_capacity(d);
        let mut ramanujan_all_exact = true;

        for &(name, irrep_dim_i, chars) in &OCTAHEDRAL_IRREPS {
            let irrep_dim = irrep_dim_i as usize;
            let scale = rat(irrep_dim_i, 24);
            let mut proj = vec![vec![Rat::zero(); d]; d];
            for (gi, mg) in oct_mats.iter().enumerate() {
                let chi = chars[oct_classes[gi]];
                if chi == 0 {
                    continue;
                }
                let coeff = scale * rat(chi, 1);
                for r in 0..d {
                    for c in 0..d {
                        if !mg[r][c].is_zero() {
                            proj[r][c] += coeff * mg[r][c];
                        }
                    }
                }
            }
            // Image basis of projector P_rho: row basis of P_rho^T (columns of P_rho).
            let mut cols = vec![vec![Rat::zero(); d]; d];
            for c in 0..d {
                for r in 0..d {
                    cols[c][r] = proj[r][c];
                }
            }
            let iso_basis = row_basis_rat(&cols, d);
            if iso_basis.is_empty() {
                continue;
            }
            assert_eq!(
                iso_basis.len() % irrep_dim,
                0,
                "isotypic dimension must be a multiple of irrep dim"
            );
            let mult = iso_basis.len() / irrep_dim;

            if mult == 1 {
                let v0: Vec<BigRat> = iso_basis[0].iter().map(|&x| to_big_rat(x)).collect();
                let tv0 = mat_vec_big(&t_big, &v0);
                let nz = v0
                    .iter()
                    .position(|x| !x.is_zero())
                    .expect("basis vector is nonzero");
                let lam_big = &tv0[nz] / &v0[nz];
                let lam = from_big_rat(&lam_big);
                // Certify T_p w = lam * w on EVERY basis vector of this isotypic block.
                for w_rat in &iso_basis {
                    let w: Vec<BigRat> = w_rat.iter().map(|&x| to_big_rat(x)).collect();
                    let tw = mat_vec_big(&t_big, &w);
                    for i in 0..d {
                        assert_eq!(
                            tw[i],
                            &lam_big * &w[i],
                            "exact eigenvector check failed for p={p}, j={j}, irrep={name}"
                        );
                    }
                }
                let ram_ok = ramanujan_cert_rational(lam, p);
                ramanujan_all_exact &= ram_ok;
                let lf = rat_to_f64(lam);
                for _ in 0..irrep_dim {
                    reconstructed_eigs.push(lf);
                }
                if j == 3 && name == "A2" {
                    v3_a2_exact = Some(lam);
                }
                blocks.push(HeckeSpectralBlock {
                    irrep: name.to_string(),
                    irrep_dim,
                    multiplicity_in_vj: mult,
                    block_kind: "rational_scalar".to_string(),
                    exact_eigenvalue: Some(format_rat(lam)),
                    exact_quad_trace: None,
                    exact_quad_det: None,
                    numerical_eigenvalues: vec![lf],
                    ramanujan_certified_exact: ram_ok,
                });
            } else {
                assert_eq!(mult, 2, "expected multiplicity <= 2 for j <= 6");
                // Krylov minimal polynomial on V_{j, rho} = rho + rho: T^2 - tau T + delta I = 0.
                let v1: Vec<BigRat> = iso_basis[0].iter().map(|&x| to_big_rat(x)).collect();
                let v2 = mat_vec_big(&t_big, &v1);
                let v3 = mat_vec_big(&t_big, &v2);
                // Find two rows (r1, r2) with nonzero 2x2 determinant on columns (v1, v2).
                let mut pair = None;
                'outer: for r1 in 0..d {
                    for r2 in (r1 + 1)..d {
                        let det = &v1[r1] * &v2[r2] - &v2[r1] * &v1[r2];
                        if !det.is_zero() {
                            pair = Some((r1, r2, det));
                            break 'outer;
                        }
                    }
                }
                let (r1, r2, det) = pair.expect("multiplicity-2 block has non-collinear Krylov pair");
                // Solve v3 = (-delta) * v1 + tau * v2 via Cramer's rule on rows (r1, r2).
                let neg_delta = (&v3[r1] * &v2[r2] - &v2[r1] * &v3[r2]) / &det;
                let tau_big = (&v1[r1] * &v3[r2] - &v3[r1] * &v1[r2]) / &det;
                let delta_big = -neg_delta;

                // Certify (T^2 - tau T + delta I) w = 0 on EVERY basis vector of V_{j, rho}.
                for w_rat in &iso_basis {
                    let w: Vec<BigRat> = w_rat.iter().map(|&x| to_big_rat(x)).collect();
                    let tw = mat_vec_big(&t_big, &w);
                    let t2w = mat_vec_big(&t_big, &tw);
                    for i in 0..d {
                        let res = &t2w[i] - &tau_big * &tw[i] + &delta_big * &w[i];
                        assert!(
                            res.is_zero(),
                            "exact quadratic minimal polynomial failed for p={p}, j={j}, irrep={name}"
                        );
                    }
                }
                let tau = from_big_rat(&tau_big);
                let delta = from_big_rat(&delta_big);
                let ram_ok = ramanujan_cert_quadratic(tau, delta, p);
                ramanujan_all_exact &= ram_ok;
                let tau_f = rat_to_f64(tau);
                let delta_f = rat_to_f64(delta);
                let disc = (tau_f * tau_f - 4.0 * delta_f).max(0.0).sqrt();
                let lam_lo = 0.5 * (tau_f - disc);
                let lam_hi = 0.5 * (tau_f + disc);
                for _ in 0..irrep_dim {
                    reconstructed_eigs.push(lam_lo);
                    reconstructed_eigs.push(lam_hi);
                }
                blocks.push(HeckeSpectralBlock {
                    irrep: name.to_string(),
                    irrep_dim,
                    multiplicity_in_vj: mult,
                    block_kind: "quadratic_minimal_poly".to_string(),
                    exact_eigenvalue: None,
                    exact_quad_trace: Some(format_rat(tau)),
                    exact_quad_det: Some(format_rat(delta)),
                    numerical_eigenvalues: vec![lam_lo, lam_hi],
                    ramanujan_certified_exact: ram_ok,
                });
            }
        }

        assert_eq!(reconstructed_eigs.len(), d);
        reconstructed_eigs.sort_by(|a, b| a.total_cmp(b));
        let max_exact_vs_numeric_err = reconstructed_eigs
            .iter()
            .zip(num_eigs.iter())
            .map(|(a, b)| (a - b).abs())
            .fold(0.0f64, f64::max);
        assert!(
            max_exact_vs_numeric_err < 1e-11,
            "exact vs numeric mismatch at p={p}, j={j}: {max_exact_vs_numeric_err}"
        );
        let max_abs_eigenvalue = num_eigs.iter().map(|x| x.abs()).fold(0.0f64, f64::max);
        assert!(
            ramanujan_all_exact && max_abs_eigenvalue <= ram + 1e-12,
            "Ramanujan bound failed for p={p}, j={j}"
        );

        degrees.push(HeckeDegreeReport {
            j,
            dim: d,
            exact_trace: format_rat(exact_trace_rat),
            self_adjoint_exact,
            max_abs_eigenvalue,
            ramanujan_bound: ram,
            ramanujan_all_exact,
            numeric_eigenvalues: num_eigs,
            max_exact_vs_numeric_err,
            blocks,
        });
    }

    // Certify exact degree-6 P_6 contraction across 5 independent integer test vectors.
    let test_vecs: [[i128; 4]; 5] = [
        [1, 0, 0, 0],
        [1, 1, 0, 0],
        [1, 2, 3, 5],
        [2, -1, 4, 7],
        [3, 5, -2, 1],
    ];
    let denom = BigInt::from(gens.len() as i128) * BigInt::from(p).pow(3);
    let mut c6_big: Option<BigRat> = None;
    for &k in &test_vecs {
        let base_val = eval_p6_i128(k);
        assert_ne!(base_val, 0);
        let mut sum = BigInt::zero();
        for &q in &gens {
            sum += BigInt::from(eval_p6_i128(quat_left_mul_i128(q, k)));
        }
        let ratio = BigRat::new(sum, &denom * BigInt::from(base_val));
        if let Some(prev) = &c6_big {
            assert_eq!(prev, &ratio, "P_6 contraction ratio must be independent of k");
        } else {
            c6_big = Some(ratio);
        }
    }
    let c6_rat = from_big_rat(c6_big.as_ref().unwrap());
    let matches_v3_a2_exact = v3_a2_exact == Some(c6_rat);
    assert!(matches_v3_a2_exact, "P_6 contraction must equal V_3 A_2 eigenvalue");
    let c6_ram = ramanujan_cert_rational(c6_rat, p);
    assert!(c6_ram);

    // Certify 3D fixed subspace (lambda = 1) in Sym^2_0(R^4) = 3 x 3 for single generator q_p.
    let q_rep = gens[0];
    let ad_q = ad_so3_rat(q_rep);
    let mut op9 = vec![vec![Rat::zero(); 9]; 9];
    for a in 0..3 {
        for c in 0..3 {
            for b in 0..3 {
                op9[c * 3 + b][a * 3 + b] = ad_q[c][a];
            }
        }
    }
    let mut diff9 = op9.clone();
    for (i, row) in diff9.iter_mut().enumerate() {
        row[i] -= Rat::one();
    }
    let fixed_basis = nullspace_rat(&diff9, 9);
    let fixed_dim = fixed_basis.len();
    assert_eq!(fixed_dim, 3, "single generator must fix a 3D subspace of Sym^2_0(R^4)");

    // Compute exact average (1/16) sum_{t=0}^{15} (Ad(q) x I_3)^t in float and verify 3 fixed vectors.
    let mut op_f = DMatrix::<f64>::zeros(9, 9);
    for r in 0..9 {
        for c in 0..9 {
            op_f[(r, c)] = rat_to_f64(op9[r][c]);
        }
    }
    let mut pow = DMatrix::<f64>::identity(9, 9);
    let mut avg16 = DMatrix::<f64>::zeros(9, 9);
    for _ in 0..16 {
        avg16 += &pow;
        pow = &op_f * &pow;
    }
    avg16 /= 16.0;
    let mut max_fixed_err = 0.0f64;
    for v_rat in &fixed_basis {
        let v = nalgebra::DVector::from_fn(9, |r, _| rat_to_f64(v_rat[r]));
        let err = (&avg16 * &v - &v).norm();
        if err > max_fixed_err {
            max_fixed_err = err;
        }
    }
    assert!(max_fixed_err < 1e-13);

    HeckePrimeReport {
        prime: p,
        generator_count: gens.len(),
        ramanujan_bound: ram,
        ramanujan_bound_sq_exact: format_rat(ram_sq),
        degrees,
        p6_contraction: P6ContractionReport {
            exact_c6: format_rat(c6_rat),
            c6_f64: rat_to_f64(c6_rat),
            abs_c6: rat_to_f64(c6_rat).abs(),
            matches_v3_a2_exact,
            ramanujan_certified_exact: c6_ram,
            test_vectors_verified: test_vecs.len(),
        },
        single_generator_obstruction: SingleGeneratorReport {
            generator: q_rep,
            fixed_subspace_dim_sym2: fixed_dim,
            horizon_16_fixed_dim: fixed_dim,
            max_fixed_vector_error: max_fixed_err,
        },
    }
}

// ============================================================================
// Part 2: SO(4) / S^3 Spherical-Harmonic Discrepancy Benchmark
// ============================================================================

fn chebyshev_u(l: usize, x: f64) -> f64 {
    if l == 0 {
        return 1.0;
    }
    if l == 1 {
        return 2.0 * x;
    }
    let mut u0 = 1.0;
    let mut u1 = 2.0 * x;
    for _ in 2..=l {
        let next = 2.0 * x * u1 - u0;
        u0 = u1;
        u1 = next;
    }
    u1
}

/// Exact `S^3` spherical-harmonic `L^2` discrepancy `D_l` for weighted unit vectors `(w_a, x_a)`
/// (normalizing by `(sum w_a)^2` after Kahan compensated summation so integer/dyadic ensembles
/// avoid premature division roundoff):
/// `D_l = sqrt( (1 / ((l + 1) (sum w_a)^2)) sum_{a, b} w_a w_b U_l(x_a . x_b) )`.
pub fn s3_discrepancy_weighted(points: &[([f64; 4], f64)], l: usize) -> f64 {
    let n = points.len();
    let total_w: f64 = points.iter().map(|&(_, w)| w).sum();
    let mut sum = 0.0f64;
    let mut comp = 0.0f64;
    let mut kahan_add = |val: f64| {
        let y = val - comp;
        let t = sum + y;
        comp = (t - sum) - y;
        sum = t;
    };
    let diag_u = (l + 1) as f64;
    for i in 0..n {
        let (pi, wi) = points[i];
        kahan_add(wi * wi * diag_u);
        for &(pj, wj) in points.iter().skip(i + 1) {
            let dot = (pi[0] * pj[0] + pi[1] * pj[1] + pi[2] * pj[2] + pi[3] * pj[3])
                .clamp(-1.0, 1.0);
            kahan_add(2.0 * wi * wj * chebyshev_u(l, dot));
        }
    }
    let denom = ((l + 1) as f64) * total_w * total_w;
    (sum / denom).max(0.0).sqrt()
}

fn s3_discrepancy_uniform(points: &[[f64; 4]], l: usize) -> f64 {
    let weighted: Vec<([f64; 4], f64)> = points.iter().map(|&p| (p, 1.0)).collect();
    s3_discrepancy_weighted(&weighted, l)
}

/// Generates all 1152 integer-scaled (`2 * M`) matrices of the Weyl group `W(F_4)` by BFS closure
/// from signed coordinate permutations (`W(B_4)`) and the 24-cell Hadamard reflection `H_4`.
pub fn generate_wf4_1152() -> Vec<[[i8; 4]; 4]> {
    // Store doubled matrices `2 * M` in `i8` (entries in `{-2, -1, 0, 1, 2}`).
    let mut gens: Vec<[[i8; 4]; 4]> = Vec::new();
    // Hadamard reflection 2 * H_4
    gens.push([
        [1, 1, 1, 1],
        [1, 1, -1, -1],
        [1, -1, 1, -1],
        [1, -1, -1, 1],
    ]);
    // Adjacent coordinate swaps (0 1), (1 2), (2 3)
    gens.push([
        [0, 2, 0, 0],
        [2, 0, 0, 0],
        [0, 0, 2, 0],
        [0, 0, 0, 2],
    ]);
    gens.push([
        [2, 0, 0, 0],
        [0, 0, 2, 0],
        [0, 2, 0, 0],
        [0, 0, 0, 2],
    ]);
    gens.push([
        [2, 0, 0, 0],
        [0, 2, 0, 0],
        [0, 0, 0, 2],
        [0, 0, 2, 0],
    ]);
    // Sign flip on coordinate 0
    gens.push([
        [-2, 0, 0, 0],
        [0, 2, 0, 0],
        [0, 0, 2, 0],
        [0, 0, 0, 2],
    ]);

    let mul2 = |a: &[[i8; 4]; 4], b: &[[i8; 4]; 4]| -> [[i8; 4]; 4] {
        let mut out = [[0i8; 4]; 4];
        for r in 0..4 {
            for c in 0..4 {
                let mut s = 0i16;
                for k in 0..4 {
                    s += (a[r][k] as i16) * (b[k][c] as i16);
                }
                assert_eq!(s % 2, 0);
                out[r][c] = (s / 2) as i8;
            }
        }
        out
    };

    let eye = [
        [2, 0, 0, 0],
        [0, 2, 0, 0],
        [0, 0, 2, 0],
        [0, 0, 0, 2],
    ];
    let mut seen: BTreeSet<[[i8; 4]; 4]> = BTreeSet::new();
    let mut queue = Vec::with_capacity(1152);
    seen.insert(eye);
    queue.push(eye);
    let mut head = 0;
    while head < queue.len() {
        let cur = queue[head];
        head += 1;
        for g in &gens {
            let nxt = mul2(&cur, g);
            if seen.insert(nxt) {
                queue.push(nxt);
            }
        }
    }
    assert_eq!(queue.len(), 1152, "W(F_4) has exact order 1152");
    queue
}

#[derive(Debug, Clone, Serialize)]
pub struct DiscrepancyRow {
    pub ensemble: String,
    pub sample_count: usize,
    pub distinct_points: usize,
    pub d_l: BTreeMap<String, f64>,
    pub p6_mean_ratio: f64,
    pub spectral_prediction_max_err: Option<f64>,
    pub spectral_prediction_sq_max_err: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DiscrepancyBenchmarkReport {
    pub d4_root_count_verified: usize,
    pub wf4_group_order: usize,
    pub finite_groups: Vec<DiscrepancyRow>,
    pub single_axis_cyclic: Vec<DiscrepancyRow>,
    pub s5_hecke_walks: Vec<DiscrepancyRow>,
    pub s5_lps_nonbacktracking: Vec<DiscrepancyRow>,
    pub monte_carlo_chacha20: Vec<DiscrepancyRow>,
}

fn measure_discrepancy_row(
    ensemble: &str,
    sample_count: usize,
    weighted_pts: &[([f64; 4], f64)],
    spectral_pred: Option<&BTreeMap<usize, f64>>,
    p6_mean_ratio: f64,
) -> DiscrepancyRow {
    let mut d_l = BTreeMap::new();
    let mut max_err = spectral_pred.map(|_| 0.0f64);
    let mut max_sq_err = spectral_pred.map(|_| 0.0f64);
    for &l in &DISCREPANCY_DEGREES {
        let val = s3_discrepancy_weighted(weighted_pts, l);
        d_l.insert(format!("l_{l}"), val);
        if let Some(pred_map) = spectral_pred {
            let p_val = pred_map[&l];
            let e = (val - p_val).abs();
            let e_sq = (val * val - p_val * p_val).abs();
            if let Some(ref mut err) = max_err {
                if e > *err {
                    *err = e;
                }
            }
            if let Some(ref mut sq_err) = max_sq_err {
                if e_sq > *sq_err {
                    *sq_err = e_sq;
                }
            }
        }
    }
    DiscrepancyRow {
        ensemble: ensemble.to_string(),
        sample_count,
        distinct_points: weighted_pts.len(),
        d_l,
        p6_mean_ratio,
        spectral_prediction_max_err: max_err,
        spectral_prediction_sq_max_err: max_sq_err,
    }
}

fn qmul_i64(p: [i64; 4], q: [i64; 4]) -> [i64; 4] {
    [
        p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
        p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
        p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1],
        p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0],
    ]
}

fn qmul_f64_quat(q: [f64; 4], v: [f64; 4]) -> [f64; 4] {
    [
        q[0] * v[0] - q[1] * v[1] - q[2] * v[2] - q[3] * v[3],
        q[0] * v[1] + q[1] * v[0] + q[2] * v[3] - q[3] * v[2],
        q[0] * v[2] - q[1] * v[3] + q[2] * v[0] + q[3] * v[1],
        q[0] * v[3] + q[1] * v[2] - q[2] * v[1] + q[3] * v[0],
    ]
}

fn normalize4(v: [f64; 4]) -> [f64; 4] {
    let n = (v[0] * v[0] + v[1] * v[1] + v[2] * v[2] + v[3] * v[3]).sqrt();
    [v[0] / n, v[1] / n, v[2] / n, v[3] / n]
}

fn sample_gaussian_pair(rng: &mut DetRng) -> (f64, f64) {
    let u1 = rng.next_f64().clamp(1e-15, 1.0 - 1e-15);
    let u2 = rng.next_f64();
    let r = (-2.0 * u1.ln()).sqrt();
    let theta = 2.0 * std::f64::consts::PI * u2;
    (r * theta.cos(), r * theta.sin())
}

/// Runs the full `SO(4)` / `S^3` spherical-harmonic `L^2` discrepancy benchmark.
pub fn run_discrepancy_benchmark() -> DiscrepancyBenchmarkReport {
    let d4_roots = d4_roots_24();
    assert_eq!(d4_roots.len(), 24);
    let generic_v0 = normalize4([1.0, 2.0, 3.0, 5.0]);
    let p6_v0 = eval_p6_f64(generic_v0);

    // 1. Finite groups: 2T (24) and W(F_4) (1152).
    let t2_quats = hurwitz_2t_24();
    let t2_pts: Vec<([f64; 4], f64)> = t2_quats
        .iter()
        .map(|q| ([q.w, q.x, q.y, q.z], 1.0))
        .collect();
    let t2_p6_ratio: f64 = t2_quats
        .iter()
        .map(|q| eval_p6_f64(qmul_f64_quat([q.w, q.x, q.y, q.z], generic_v0)))
        .sum::<f64>()
        / (24.0 * p6_v0);

    let wf4 = generate_wf4_1152();
    let wf4_e0_map: BTreeMap<[i64; 4], usize> = {
        let mut m = BTreeMap::new();
        for g in &wf4 {
            let key = [
                g[0][0] as i64,
                g[1][0] as i64,
                g[2][0] as i64,
                g[3][0] as i64,
            ];
            *m.entry(key).or_insert(0) += 1;
        }
        m
    };
    let wf4_e0_pts: Vec<([f64; 4], f64)> = wf4_e0_map
        .iter()
        .map(|(&k, &cnt)| {
            (
                [
                    k[0] as f64 * 0.5,
                    k[1] as f64 * 0.5,
                    k[2] as f64 * 0.5,
                    k[3] as f64 * 0.5,
                ],
                cnt as f64,
            )
        })
        .collect();

    let mut wf4_generic_pts = Vec::with_capacity(1152);
    let mut wf4_p6_sum = 0.0f64;
    for g in &wf4 {
        let mut y = [0.0f64; 4];
        for r in 0..4 {
            for c in 0..4 {
                y[r] += 0.5 * (g[r][c] as f64) * generic_v0[c];
            }
        }
        wf4_p6_sum += eval_p6_f64(y);
        wf4_generic_pts.push((y, 1.0));
    }
    let wf4_p6_ratio = wf4_p6_sum / (1152.0 * p6_v0);
    assert!((t2_p6_ratio - 1.0).abs() < 1e-13);
    assert!((wf4_p6_ratio - 1.0).abs() < 1e-13);

    let finite_groups = vec![
        measure_discrepancy_row("2T_24_orbit_e0", 24, &t2_pts, None, t2_p6_ratio),
        measure_discrepancy_row("WF4_1152_orbit_e0", 1152, &wf4_e0_pts, None, wf4_p6_ratio),
        measure_discrepancy_row(
            "WF4_1152_orbit_generic",
            1152,
            &wf4_generic_pts,
            None,
            wf4_p6_ratio,
        ),
    ];

    // 2. Single-axis cyclic orbit R_{q_5}^t for T in {16, 64, 256, 1024}.
    let q5_unit = Quat::new(1.0, 2.0, 0.0, 0.0).normalized();
    let mut single_axis_cyclic = Vec::new();
    for &horizon in &[16usize, 64, 256, 1024] {
        let mut pts = Vec::with_capacity(horizon);
        let mut cur = Quat::identity();
        let mut p6_sum = 0.0;
        for _ in 0..horizon {
            let qv = [cur.w, cur.x, cur.y, cur.z];
            pts.push((qv, 1.0 / horizon as f64));
            p6_sum += eval_p6_f64(qmul_f64_quat(qv, generic_v0));
            cur = q5_unit.mul(cur).normalized();
        }
        let p6_ratio = p6_sum / (horizon as f64 * p6_v0);
        single_axis_cyclic.push(measure_discrepancy_row(
            &format!("cyclic_q5_T{horizon}"),
            horizon,
            &pts,
            None,
            p6_ratio,
        ));
    }

    // 3. Exact S_5 Hurwitz Hecke walks T_5^k (depth = 1..=5) vs spectral prediction.
    let s5_eigs: BTreeMap<usize, Vec<f64>> = (1..=6)
        .map(|j| (2 * j, orthonormalized_eigenvalues(&build_hecke_matrix_rat(5, j))))
        .collect();
    let s5_gens: [[i64; 4]; 6] = [
        [1, 2, 0, 0],
        [1, -2, 0, 0],
        [1, 0, 2, 0],
        [1, 0, -2, 0],
        [1, 0, 0, 2],
        [1, 0, 0, -2],
    ];
    let mut walk_counts: BTreeMap<[i64; 4], u64> = BTreeMap::new();
    walk_counts.insert([1, 0, 0, 0], 1);
    let mut s5_hecke_walks = Vec::new();
    for depth in 1..=5usize {
        let mut next_counts: BTreeMap<[i64; 4], u64> = BTreeMap::new();
        for (&w, &cnt) in &walk_counts {
            for &g in &s5_gens {
                let prod = qmul_i64(g, w);
                *next_counts.entry(prod).or_insert(0) += cnt;
            }
        }
        walk_counts = next_counts;
        let total_words = 6usize.pow(depth as u32);
        let scale = (5.0f64).powf(-(depth as f64) * 0.5);
        let mut weighted = Vec::with_capacity(walk_counts.len());
        let mut p6_sum = 0.0;
        for (&q, &cnt) in &walk_counts {
            let unit = [
                q[0] as f64 * scale,
                q[1] as f64 * scale,
                q[2] as f64 * scale,
                q[3] as f64 * scale,
            ];
            let weight = (cnt as f64) / (total_words as f64);
            weighted.push((unit, weight));
            p6_sum += weight * eval_p6_f64(qmul_f64_quat(unit, generic_v0));
        }
        let mut pred_map = BTreeMap::new();
        for &l in &DISCREPANCY_DEGREES {
            let eigs = &s5_eigs[&l];
            let mean_pow: f64 = eigs
                .iter()
                .map(|&lam| lam.powi((2 * depth) as i32))
                .sum::<f64>()
                / (eigs.len() as f64);
            pred_map.insert(l, mean_pow.sqrt());
        }
        let p6_ratio = p6_sum / p6_v0;
        let expected_p6 = (-7.0f64 / 25.0).powi(depth as i32);
        assert!(
            (p6_ratio - expected_p6).abs() < 1e-11,
            "S_5 depth {depth} P_6 ratio {p6_ratio} != {expected_p6}"
        );
        let row = measure_discrepancy_row(
            &format!("S5_hecke_walk_depth_{depth}"),
            total_words,
            &weighted,
            Some(&pred_map),
            p6_ratio,
        );
        assert!(
            row.spectral_prediction_sq_max_err.unwrap() < 1e-13
                && row.spectral_prediction_max_err.unwrap() < 1e-8,
            "S_5 walk spectral match failed at depth {depth}: sq_err={:?}, err={:?}",
            row.spectral_prediction_sq_max_err,
            row.spectral_prediction_max_err
        );
        s5_hecke_walks.push(row);
    }

    // 4. Non-backtracking S_5 LPS reduced-word spheres (depth = 1..=5: 6, 30, 150, 750, 3750).
    let inv_idx: [usize; 6] = [1, 0, 3, 2, 5, 4];
    let mut frontier: Vec<([i64; 4], usize)> = s5_gens
        .iter()
        .enumerate()
        .map(|(gi, &g)| (g, gi))
        .collect();
    let mut s5_lps_nonbacktracking = Vec::new();
    for depth in 1..=5usize {
        if depth > 1 {
            let mut nxt = Vec::with_capacity(frontier.len() * 5);
            for &(w, last_gi) in &frontier {
                let forbid = inv_idx[last_gi];
                for (gi, &g) in s5_gens.iter().enumerate() {
                    if gi != forbid {
                        nxt.push((qmul_i64(g, w), gi));
                    }
                }
            }
            frontier = nxt;
        }
        let count = frontier.len();
        let scale = (5.0f64).powf(-(depth as f64) * 0.5);
        let mut grouped: BTreeMap<[i64; 4], u64> = BTreeMap::new();
        for &(w, _) in &frontier {
            *grouped.entry(w).or_insert(0) += 1;
        }
        let mut weighted = Vec::with_capacity(grouped.len());
        let mut p6_sum = 0.0;
        for (&q, &cnt) in &grouped {
            let unit = [
                q[0] as f64 * scale,
                q[1] as f64 * scale,
                q[2] as f64 * scale,
                q[3] as f64 * scale,
            ];
            let weight = (cnt as f64) / (count as f64);
            weighted.push((unit, weight));
            p6_sum += weight * eval_p6_f64(qmul_f64_quat(unit, generic_v0));
        }
        s5_lps_nonbacktracking.push(measure_discrepancy_row(
            &format!("S5_lps_reduced_depth_{depth}"),
            count,
            &weighted,
            None,
            p6_sum / p6_v0,
        ));
    }

    // 5. Deterministic ChaCha20 Monte Carlo baseline on S^3 (N = 24, 256, 1152, 4096).
    let mut monte_carlo_chacha20 = Vec::new();
    for (idx, &n_samples) in [24usize, 256, 1152, 4096].iter().enumerate() {
        let mut rng = DetRng::from_seed_u64(0x504C_0001_u64 + idx as u64);
        let mut pts = Vec::with_capacity(n_samples);
        let mut p6_sum = 0.0;
        for _ in 0..n_samples {
            let (g0, g1) = sample_gaussian_pair(&mut rng);
            let (g2, g3) = sample_gaussian_pair(&mut rng);
            let u = normalize4([g0, g1, g2, g3]);
            p6_sum += eval_p6_f64(qmul_f64_quat(u, generic_v0));
            pts.push(u);
        }
        let mut d_l = BTreeMap::new();
        for &l in &DISCREPANCY_DEGREES {
            d_l.insert(format!("l_{l}"), s3_discrepancy_uniform(&pts, l));
        }
        monte_carlo_chacha20.push(DiscrepancyRow {
            ensemble: format!("chacha20_mc_N{n_samples}"),
            sample_count: n_samples,
            distinct_points: n_samples,
            d_l,
            p6_mean_ratio: p6_sum / (n_samples as f64 * p6_v0),
            spectral_prediction_max_err: None,
            spectral_prediction_sq_max_err: None,
        });
    }

    DiscrepancyBenchmarkReport {
        d4_root_count_verified: d4_roots.len(),
        wf4_group_order: wf4.len(),
        finite_groups,
        single_axis_cyclic,
        s5_hecke_walks,
        s5_lps_nonbacktracking,
        monte_carlo_chacha20,
    }
}

// ============================================================================
// Part 3: Multi-Species Generalized Lorentz-Cone Auditor
// ============================================================================

/// Generalized SPD congruence reduction `R = L_1^{-1} C_2 L_1^{-T}` where `C_1 = L_1 L_1^T`.
pub fn congruence_ratio_matrix(c1: &DMatrix<f64>, c2: &DMatrix<f64>) -> DMatrix<f64> {
    let chol = c1.clone().cholesky().expect("reference cone C_1 must be SPD");
    let l1_inv = chol
        .l()
        .try_inverse()
        .expect("Cholesky factor of SPD matrix is invertible");
    let r = &l1_inv * c2 * l1_inv.transpose();
    0.5 * (&r + r.transpose())
}

/// Computes sorted generalized eigenvalues of `(C_2, C_1)` via Cholesky reduction +
/// `base::linalg::symmetric_eigen_sorted`.
pub fn generalized_spd_eigenvalues(c1: &DMatrix<f64>, c2: &DMatrix<f64>) -> Vec<f64> {
    let d = c1.nrows();
    let r = congruence_ratio_matrix(c1, c2);
    let mut row_major = Vec::with_capacity(d * d);
    for i in 0..d {
        for j in 0..d {
            row_major.push(r[(i, j)]);
        }
    }
    symmetric_eigen_sorted(d, &row_major).0
}

/// Orthogonal Frobenius decomposition of `R - I_d = (r - 1) I_d + M_0`.
#[derive(Debug, Clone, Serialize)]
pub struct FrobeniusSplitMetrics {
    pub dim: usize,
    pub conformal_mean_r: f64,
    pub total_frob_sq: f64,
    pub conformal_term_sq: f64,
    pub birefringence_frob_sq: f64,
    pub cross_inner_product: f64,
    pub pythagorean_residual: f64,
    pub eigenvalues: Vec<f64>,
}

pub fn analyze_cone_ratio(c1: &DMatrix<f64>, c2: &DMatrix<f64>) -> FrobeniusSplitMetrics {
    let d = c1.nrows();
    let r_mat = congruence_ratio_matrix(c1, c2);
    let eye = DMatrix::<f64>::identity(d, d);
    let r_mean = r_mat.trace() / (d as f64);
    let m0 = &r_mat - &eye * r_mean;
    let diff = &r_mat - &eye;
    let scal = &eye * (r_mean - 1.0);
    let total_frob_sq: f64 = diff.iter().map(|x| x * x).sum();
    let conformal_term_sq = (d as f64) * (r_mean - 1.0).powi(2);
    let birefringence_frob_sq: f64 = m0.iter().map(|x| x * x).sum();
    let cross_inner_product: f64 = scal.iter().zip(m0.iter()).map(|(a, b)| a * b).sum();
    let pythagorean_residual = (total_frob_sq - (conformal_term_sq + birefringence_frob_sq)).abs();
    let eigenvalues = generalized_spd_eigenvalues(c1, c2);
    FrobeniusSplitMetrics {
        dim: d,
        conformal_mean_r: r_mean,
        total_frob_sq,
        conformal_term_sq,
        birefringence_frob_sq,
        cross_inner_product,
        pythagorean_residual,
        eigenvalues,
    }
}

fn a4_rotations_3d() -> Vec<DMatrix<f64>> {
    // 12 proper tetrahedral rotations A_4 subset SO(3, Z) (even permutations with even sign flips).
    let even_perms: [[usize; 3]; 3] = [[0, 1, 2], [1, 2, 0], [2, 0, 1]];
    let even_signs: [[f64; 3]; 4] = [
        [1.0, 1.0, 1.0],
        [1.0, -1.0, -1.0],
        [-1.0, 1.0, -1.0],
        [-1.0, -1.0, 1.0],
    ];
    let mut out = Vec::with_capacity(12);
    for &p in &even_perms {
        for &s in &even_signs {
            let mut m = DMatrix::<f64>::zeros(3, 3);
            for r in 0..3 {
                m[(r, p[r])] = s[r];
            }
            out.push(m);
        }
    }
    assert_eq!(out.len(), 12);
    out
}

fn two_t_left_rotations_4d() -> Vec<DMatrix<f64>> {
    hurwitz_2t_24()
        .into_iter()
        .map(|q| {
            DMatrix::from_row_slice(
                4,
                4,
                &[
                    q.w, -q.x, -q.y, -q.z, q.x, q.w, -q.z, q.y, q.y, q.z, q.w, -q.x, q.z, -q.y,
                    q.x, q.w,
                ],
            )
        })
        .collect()
}

fn boost_matrix_nd(d: usize, c0: f64, u: &[f64], rapidity: f64) -> DMatrix<f64> {
    assert_eq!(u.len(), d);
    let ch = rapidity.cosh();
    let sh = rapidity.sinh();
    let mut lam = DMatrix::<f64>::zeros(d + 1, d + 1);
    lam[(0, 0)] = ch;
    for a in 0..d {
        lam[(0, a + 1)] = -c0 * sh * u[a];
        lam[(a + 1, 0)] = -(sh / c0) * u[a];
        for b in 0..d {
            let delta = if a == b { 1.0 } else { 0.0 };
            lam[(a + 1, b + 1)] = delta + (ch - 1.0) * u[a] * u[b];
        }
    }
    lam
}

fn dispersion_metric_nd(d: usize, c_sq: f64) -> DMatrix<f64> {
    let mut g = DMatrix::<f64>::zeros(d + 1, d + 1);
    g[(0, 0)] = -1.0;
    for a in 0..d {
        g[(a + 1, a + 1)] = c_sq;
    }
    g
}

#[derive(Debug, Clone, Serialize)]
pub struct DimensionConeAudit {
    pub dim: usize,
    pub species_count: usize,
    pub gl_invariance_max_err: f64,
    pub orthogonal_split_max_residual: f64,
    pub symmetry_group: String,
    pub post_symmetry_max_birefringence_frob: f64,
    pub persisting_speed_ratios_r: Vec<f64>,
    pub boost_locking_residuals_at_c0: Vec<f64>,
    pub species_pair_splits: Vec<FrobeniusSplitMetrics>,
}

#[derive(Debug, Clone, Serialize)]
pub struct HybridizationRegimeReport {
    pub regime: String,
    pub c1: f64,
    pub c2: f64,
    pub kinetic_mixing_g: f64,
    pub m1: f64,
    pub m2: f64,
    pub mass_mixing_mu: f64,
    pub ir_effective_speed_sq_minus: f64,
    pub ir_effective_speed_sq_plus: f64,
    pub ir_speed_sq_gap: f64,
    pub uv_effective_speed_sq_minus: f64,
    pub uv_effective_speed_sq_plus: f64,
    pub uv_speed_sq_gap: f64,
    pub cones_locked_across_scales: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct LorentzConeAuditReport {
    pub dim_3d: DimensionConeAudit,
    pub dim_4d: DimensionConeAudit,
    pub coupled_wave_hybridization: Vec<HybridizationRegimeReport>,
}

fn audit_dimension_cones(dim: usize) -> DimensionConeAudit {
    let mut rng = DetRng::from_seed_u64(0xC0AE_0000 + dim as u64);
    let species_speeds: [f64; 4] = [1.0, 1.15, 0.85, 1.35];
    let mut cones = Vec::with_capacity(4);
    for (s, &c_s) in species_speeds.iter().enumerate() {
        // Construct anisotropic SPD tensor C_s = c_s^2 (I + 0.12 B_s^T B_s / trace_norm)
        let mut b = DMatrix::<f64>::zeros(dim, dim);
        for r in 0..dim {
            for c in 0..dim {
                b[(r, c)] = 2.0 * rng.next_f64() - 1.0;
            }
        }
        let pert = &b.transpose() * &b;
        let pert_trace_zero = &pert - DMatrix::identity(dim, dim) * (pert.trace() / dim as f64);
        let scale = if s == 0 { 0.08 } else { 0.14 };
        let c_mat = DMatrix::identity(dim, dim) * (c_s * c_s) + pert_trace_zero * (scale * c_s * c_s);
        cones.push(c_mat);
    }

    // Build an invertible non-orthogonal shear + scaling matrix A in GL(d, R) and tau > 0.
    let mut a_gl = DMatrix::<f64>::identity(dim, dim);
    for r in 0..dim {
        a_gl[(r, r)] = 1.0 + 0.25 * (r as f64);
        for c in 0..dim {
            if r != c {
                a_gl[(r, c)] = if r < c { 0.35 } else { -0.18 };
            }
        }
    }
    let tau = 1.73;

    let mut gl_max_err = 0.0f64;
    let mut split_max_res = 0.0f64;
    let mut species_pair_splits = Vec::new();
    let c0_t = (tau * tau) * a_gl.transpose() * &cones[0] * &a_gl;
    for s in 1..cones.len() {
        let base_split = analyze_cone_ratio(&cones[0], &cones[s]);
        if base_split.pythagorean_residual > split_max_res {
            split_max_res = base_split.pythagorean_residual;
        }
        let cs_t = (tau * tau) * a_gl.transpose() * &cones[s] * &a_gl;
        let trans_eigs = generalized_spd_eigenvalues(&c0_t, &cs_t);
        for (a, b) in base_split.eigenvalues.iter().zip(trans_eigs.iter()) {
            let err = (a - b).abs();
            if err > gl_max_err {
                gl_max_err = err;
            }
        }
        species_pair_splits.push(base_split);
    }
    assert!(gl_max_err < 1e-13, "GL(d, R) x R_{{>0}} invariance failed: {gl_max_err}");
    assert!(split_max_res < 1e-13, "orthogonal Frobenius split residual too large: {split_max_res}");

    // Average each anisotropic SPD cone over A_4 (3D) or 2T (4D) to confirm birefringence -> 0
    // while the (K - 1) distinct speed ratios r_s = c_s^2 / c_0^2 persist unchanged.
    let (sym_name, group) = if dim == 3 {
        ("A4_12", a4_rotations_3d())
    } else {
        ("2T_24", two_t_left_rotations_4d())
    };
    let averaged: Vec<DMatrix<f64>> = cones
        .iter()
        .map(|c| {
            let mut acc = DMatrix::<f64>::zeros(dim, dim);
            for g in &group {
                acc += g.transpose() * c * g;
            }
            acc / (group.len() as f64)
        })
        .collect();

    let mut max_post_biref = 0.0f64;
    let mut persisting_r = Vec::new();
    for s in 1..averaged.len() {
        let m = analyze_cone_ratio(&averaged[0], &averaged[s]);
        let biref_norm = m.birefringence_frob_sq.sqrt();
        if biref_norm > max_post_biref {
            max_post_biref = biref_norm;
        }
        persisting_r.push(m.conformal_mean_r);
    }
    assert!(
        max_post_biref < 1e-13,
        "spatial symmetry averaging failed to kill birefringence: {max_post_biref}"
    );

    // Single-boost locking check at reference speed c_0 = 1.0 along oblique unit axis.
    let mut u_dir = vec![0.0f64; dim];
    for (i, slot) in u_dir.iter_mut().enumerate() {
        *slot = (i + 1) as f64;
    }
    let u_norm: f64 = u_dir.iter().map(|x| x * x).sum::<f64>().sqrt();
    for x in &mut u_dir {
        *x /= u_norm;
    }
    let lam_boost = boost_matrix_nd(dim, species_speeds[0], &u_dir, 0.7);
    let mut boost_residuals = Vec::with_capacity(species_speeds.len());
    for &c_s in &species_speeds {
        let g = dispersion_metric_nd(dim, c_s * c_s);
        let diff = lam_boost.transpose() * &g * &lam_boost - &g;
        let frob = diff.iter().map(|x| x * x).sum::<f64>().sqrt();
        boost_residuals.push(frob);
    }
    assert!(boost_residuals[0] < 1e-13);
    for &res in &boost_residuals[1..] {
        assert!(res > 0.1, "split-speed species must violate single boost");
    }

    DimensionConeAudit {
        dim,
        species_count: cones.len(),
        gl_invariance_max_err: gl_max_err,
        orthogonal_split_max_residual: split_max_res,
        symmetry_group: sym_name.to_string(),
        post_symmetry_max_birefringence_frob: max_post_biref,
        persisting_speed_ratios_r: persisting_r,
        boost_locking_residuals_at_c0: boost_residuals,
        species_pair_splits,
    }
}

fn eval_coupled_wave_regime(
    regime: &str,
    c1: f64,
    c2: f64,
    g: f64,
    m1: f64,
    m2: f64,
    mu: f64,
) -> HybridizationRegimeReport {
    let eigs_at = |k_sq: f64| -> (f64, f64) {
        let h00 = m1 * m1 + c1 * c1 * k_sq;
        let h11 = m2 * m2 + c2 * c2 * k_sq;
        let h01 = mu * mu + g * k_sq;
        let vals = symmetric_eigen_sorted(2, &[h00, h01, h01, h11]).0;
        (vals[0], vals[1])
    };
    // Exact analytic IR slope d(omega_+-^2) / d(k^2) at k^2 = 0, cross-checked against finite diff.
    let avg_c2 = 0.5 * (c1 * c1 + c2 * c2);
    let half_dc2 = 0.5 * (c1 * c1 - c2 * c2);
    let s0 = 0.5 * (m1 * m1 - m2 * m2);
    let b0 = mu * mu;
    let r0 = (s0 * s0 + b0 * b0).sqrt();
    let (ir_lo, ir_hi) = if r0 > 0.0 {
        let shift = (s0 * half_dc2 + b0 * g) / r0;
        let v_a = avg_c2 - shift;
        let v_b = avg_c2 + shift;
        if v_a <= v_b {
            (v_a, v_b)
        } else {
            (v_b, v_a)
        }
    } else {
        let split = (half_dc2 * half_dc2 + g * g).sqrt();
        (avg_c2 - split, avg_c2 + split)
    };
    let (w0_lo, w0_hi) = eigs_at(0.0);
    let dk_sq = 1e-4;
    let (wk_lo, wk_hi) = eigs_at(dk_sq);
    let fd_lo = (wk_lo - w0_lo) / dk_sq;
    let fd_hi = (wk_hi - w0_hi) / dk_sq;
    assert!(
        (fd_lo - ir_lo).abs() < 1e-3 && (fd_hi - ir_hi).abs() < 1e-3,
        "analytic IR slope must match finite difference"
    );

    // High-k asymptotic slope d(omega_+-^2) / d(k^2) at k^2 = 1e6, cross-checked against finite diff.
    let k_uv_sq = 1e6;
    let s_uv = s0 + half_dc2 * k_uv_sq;
    let b_uv = b0 + g * k_uv_sq;
    let r_uv = (s_uv * s_uv + b_uv * b_uv).sqrt();
    let (uv_lo, uv_hi) = if r_uv > 0.0 {
        let shift = (s_uv * half_dc2 + b_uv * g) / r_uv;
        let v_a = avg_c2 - shift;
        let v_b = avg_c2 + shift;
        if v_a <= v_b {
            (v_a, v_b)
        } else {
            (v_b, v_a)
        }
    } else {
        (avg_c2, avg_c2)
    };
    let dk_uv = 1e3;
    let (wuv0_lo, wuv0_hi) = eigs_at(k_uv_sq);
    let (wuv1_lo, wuv1_hi) = eigs_at(k_uv_sq + dk_uv);
    let fd_uv_lo = (wuv1_lo - wuv0_lo) / dk_uv;
    let fd_uv_hi = (wuv1_hi - wuv0_hi) / dk_uv;
    assert!(
        (fd_uv_lo - uv_lo).abs() < 1e-4 && (fd_uv_hi - uv_hi).abs() < 1e-4,
        "analytic UV slope must match finite difference"
    );

    let ir_gap = (ir_hi - ir_lo).abs();
    let uv_gap = (uv_hi - uv_lo).abs();
    let cones_locked = ir_gap < 1e-6 && uv_gap < 1e-6;

    HybridizationRegimeReport {
        regime: regime.to_string(),
        c1,
        c2,
        kinetic_mixing_g: g,
        m1,
        m2,
        mass_mixing_mu: mu,
        ir_effective_speed_sq_minus: ir_lo,
        ir_effective_speed_sq_plus: ir_hi,
        ir_speed_sq_gap: ir_gap,
        uv_effective_speed_sq_minus: uv_lo,
        uv_effective_speed_sq_plus: uv_hi,
        uv_speed_sq_gap: uv_gap,
        cones_locked_across_scales: cones_locked,
    }
}

/// Runs the complete multi-species 3D/4D generalized Lorentz-cone audit and coupled wave hybridization.
pub fn run_lorentz_cone_audit() -> LorentzConeAuditReport {
    let dim_3d = audit_dimension_cones(3);
    let dim_4d = audit_dimension_cones(4);
    let coupled_wave_hybridization = vec![
        eval_coupled_wave_regime("derivative_mixing_level_repulsion", 1.0, 1.2, 0.25, 0.0, 0.0, 0.0),
        eval_coupled_wave_regime("nondegenerate_mass_mixing", 1.0, 1.2, 0.0, 0.5, 1.2, 0.35),
        eval_coupled_wave_regime("degenerate_mass_mixing_uv_split", 1.0, 1.2, 0.0, 0.8, 0.8, 0.35),
        eval_coupled_wave_regime("boost_locked_kinetic_cone", 1.0, 1.0, 0.0, 0.5, 1.2, 0.35),
    ];
    LorentzConeAuditReport {
        dim_3d,
        dim_4d,
        coupled_wave_hybridization,
    }
}

// ============================================================================
// Top-Level Report & CLI Entrypoint
// ============================================================================

#[derive(Debug, Clone, Serialize)]
pub struct FullAuditReport {
    pub crate_name: String,
    pub mode: String,
    pub hecke_spectral_engine: Vec<HeckePrimeReport>,
    pub so4_discrepancy_benchmark: DiscrepancyBenchmarkReport,
    pub multi_species_lorentz_cones: LorentzConeAuditReport,
}

/// Executes all three verification engines and produces the deterministic structured report.
pub fn run_full_audit(smoke: bool) -> FullAuditReport {
    let primes: &[i128] = if smoke { &HECKE_PRIMES } else { &HECKE_PRIMES };
    let hecke_spectral_engine: Vec<HeckePrimeReport> =
        primes.iter().map(|&p| audit_hecke_prime(p)).collect();
    let so4_discrepancy_benchmark = run_discrepancy_benchmark();
    let multi_species_lorentz_cones = run_lorentz_cone_audit();

    FullAuditReport {
        crate_name: "so4-discrepancy-lorentz-cones".to_string(),
        mode: if smoke { "smoke".to_string() } else { "full".to_string() },
        hecke_spectral_engine,
        so4_discrepancy_benchmark,
        multi_species_lorentz_cones,
    }
}

/// CLI entrypoint backed by `base::cli::RunArgs` and deterministic `base::json` formatting.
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

// ============================================================================
// Exhaustive Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lps_generators_counts_and_so3_orthogonality() {
        for &p in &HECKE_PRIMES {
            let gens = lps_generators(p);
            assert_eq!(gens.len() as i128, p + 1);
            for &q in &gens {
                let norm = q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3];
                assert_eq!(norm, p);
                let r = ad_so3_rat(q);
                // Verify R^T R = I_3 in exact Ratio<i128>.
                for i in 0..3 {
                    for j in 0..3 {
                        let dot: Rat = (0..3).map(|k| r[k][i] * r[k][j]).sum();
                        assert_eq!(dot, if i == j { Rat::one() } else { Rat::zero() });
                    }
                }
                // Verify det(R) = +1.
                let det = r[0][0] * (r[1][1] * r[2][2] - r[1][2] * r[2][1])
                    - r[0][1] * (r[1][0] * r[2][2] - r[1][2] * r[2][0])
                    + r[0][2] * (r[1][0] * r[2][1] - r[1][1] * r[2][0]);
                assert_eq!(det, Rat::one());
            }
        }
    }

    #[test]
    fn test_d4_sixth_moment_identity_and_3_to_2_splitting() {
        let roots = d4_roots_24();
        let test_ks: [[i128; 4]; 5] = [
            [1, 0, 0, 0],
            [1, 1, 0, 0],
            [1, 1, 1, 1],
            [1, 2, 3, 5],
            [-2, 3, -1, 4],
        ];
        for &k in &test_ks {
            let s6: i128 = roots
                .iter()
                .map(|r| {
                    let dot = r[0] as i128 * k[0]
                        + r[1] as i128 * k[1]
                        + r[2] as i128 * k[2]
                        + r[3] as i128 * k[3];
                    dot.pow(6)
                })
                .sum();
            let k2: i128 = k.iter().map(|&x| x * x).sum();
            assert_eq!(s6 - 15 * k2.pow(3), -3 * eval_p6_i128(k));
        }
        // Check exact 3 : 2 normalized splitting between (1,1,0,0) and (1,0,0,0).
        let p6_edge = eval_p6_i128([1, 1, 0, 0]);
        let p6_axis = eval_p6_i128([1, 0, 0, 0]);
        assert_eq!(p6_edge, -8);
        assert_eq!(p6_axis, 1);
        let norm_edge = rat(15 * 8 - 3 * p6_edge, 8);
        let norm_axis = rat(15 - 3 * p6_axis, 1);
        assert_eq!(norm_edge, rat(18, 1));
        assert_eq!(norm_axis, rat(12, 1));
        assert_eq!(norm_edge / norm_axis, rat(3, 2));
    }

    #[test]
    fn test_exact_hecke_s5_eigenvalues_and_p6_contraction() {
        let rep = audit_hecke_prime(5);
        assert_eq!(rep.generator_count, 6);
        assert_eq!(rep.degrees[0].blocks[0].exact_eigenvalue.as_deref(), Some("-1/15"));
        assert_eq!(rep.p6_contraction.exact_c6, "-7/25");
        assert!(rep.p6_contraction.matches_v3_a2_exact);
        assert!(rep.p6_contraction.ramanujan_certified_exact);
        assert_eq!(rep.single_generator_obstruction.fixed_subspace_dim_sym2, 3);
        for deg in &rep.degrees {
            assert!(deg.self_adjoint_exact);
            assert!(deg.ramanujan_all_exact);
            assert!(deg.max_exact_vs_numeric_err < 1e-12);
        }
    }

    #[test]
    fn test_exact_hecke_all_five_primes_ramanujan_and_p6() {
        let expected_c2 = [
            (5, "-1/15", "-7/25"),
            (7, "3/7", "127/343"),
            (11, "-1/3", "91/1331"),
            (13, "11/91", "691/15379"),
            (17, "25/153", "817/4913"),
        ];
        for &(p, c2_str, c6_str) in &expected_c2 {
            let rep = audit_hecke_prime(p);
            assert_eq!(rep.degrees[0].blocks[0].exact_eigenvalue.as_deref(), Some(c2_str));
            assert_eq!(rep.p6_contraction.exact_c6, c6_str);
            assert!(rep.p6_contraction.matches_v3_a2_exact);
            assert!(rep.p6_contraction.ramanujan_certified_exact);
            assert_eq!(rep.single_generator_obstruction.fixed_subspace_dim_sym2, 3);
            for deg in &rep.degrees {
                assert!(deg.self_adjoint_exact);
                assert!(deg.ramanujan_all_exact);
                assert!(deg.max_abs_eigenvalue <= deg.ramanujan_bound + 1e-12);
            }
        }
    }

    #[test]
    fn test_s3_discrepancy_finite_floors_vs_cyclic_vs_s5_exponential() {
        let bench = run_discrepancy_benchmark();
        assert_eq!(bench.wf4_group_order, 1152);

        // 2T and W(F_4) vanish at l = 2, 4, 10 and keep a nonzero O(1) floor at l = 6, 8, 12.
        let t2 = &bench.finite_groups[0];
        assert!(t2.d_l["l_2"] < 1e-13);
        assert!(t2.d_l["l_4"] < 1e-13);
        assert!((t2.d_l["l_6"] - (1.0 / 7.0f64).sqrt()).abs() < 1e-12);
        assert!((t2.d_l["l_8"] - 1.0 / 3.0).abs() < 1e-12);
        assert!(t2.d_l["l_10"] < 1e-13);
        assert!((t2.d_l["l_12"] - (2.0 / 13.0f64).sqrt()).abs() < 1e-12);
        assert!((t2.p6_mean_ratio - 1.0).abs() < 1e-13);

        let wf4_e0 = &bench.finite_groups[1];
        assert!(wf4_e0.d_l["l_2"] < 1e-13);
        assert!(wf4_e0.d_l["l_4"] < 1e-13);
        assert!((wf4_e0.d_l["l_6"] - (1.0 / 7.0f64).sqrt()).abs() < 1e-12);
        assert!((wf4_e0.d_l["l_8"] - 1.0 / 3.0).abs() < 1e-12);
        assert!(wf4_e0.d_l["l_10"] < 1e-13);
        assert!((wf4_e0.d_l["l_12"] - (2.0 / 13.0f64).sqrt()).abs() < 1e-12);

        let generic_v0 = normalize4([1.0, 2.0, 3.0, 5.0]);
        let expected_wf4_gen_d6 = eval_p6_f64(generic_v0).abs() / 7.0f64.sqrt();
        let wf4_gen = &bench.finite_groups[2];
        assert!(wf4_gen.d_l["l_2"] < 1e-7);
        assert!(wf4_gen.d_l["l_4"] < 1e-7);
        assert!((wf4_gen.d_l["l_6"] - expected_wf4_gen_d6).abs() < 1e-11);
        assert!(wf4_gen.d_l["l_10"] < 1e-7);
        assert!((wf4_gen.p6_mean_ratio - 1.0).abs() < 1e-13);

        // Single-axis cyclic R_{q_5}^t stuck at >= 1/sqrt(3) at l=2 for all T up to 1024.
        let inv_sqrt3 = (1.0 / 3.0f64).sqrt();
        for row in &bench.single_axis_cyclic {
            assert!(row.d_l["l_2"] >= inv_sqrt3 - 1e-9);
        }

        // Non-Abelian S_5 walks decay exponentially and match exact spectral predictions.
        let walk1 = &bench.s5_hecke_walks[0];
        let walk5 = &bench.s5_hecke_walks[4];
        assert!((walk1.d_l["l_2"] - 1.0 / 15.0).abs() < 1e-12);
        assert!((walk5.d_l["l_2"] - (1.0 / 15.0f64).powi(5)).abs() < 1e-8);
        assert!(walk5.d_l["l_6"] < 0.05);
        assert!((walk5.p6_mean_ratio - (-7.0 / 25.0f64).powi(5)).abs() < 1e-12);
        for row in &bench.s5_hecke_walks {
            assert!(row.spectral_prediction_sq_max_err.unwrap() < 1e-13);
            assert!(row.spectral_prediction_max_err.unwrap() < 1e-8);
        }
    }

    #[test]
    fn test_multi_species_lorentz_cones_gl_invariance_and_boost_locking() {
        let audit = run_lorentz_cone_audit();
        for dim_rep in [&audit.dim_3d, &audit.dim_4d] {
            assert!(dim_rep.gl_invariance_max_err < 1e-13);
            assert!(dim_rep.orthogonal_split_max_residual < 1e-13);
            assert!(dim_rep.post_symmetry_max_birefringence_frob < 1e-13);
            // Persisting speed ratios match (1.15^2, 0.85^2, 1.35^2) = (1.3225, 0.7225, 1.8225).
            assert!((dim_rep.persisting_speed_ratios_r[0] - 1.3225).abs() < 1e-12);
            assert!((dim_rep.persisting_speed_ratios_r[1] - 0.7225).abs() < 1e-12);
            assert!((dim_rep.persisting_speed_ratios_r[2] - 1.8225).abs() < 1e-12);
            // Boost residual vanishes at c_0 and stays strictly positive for split species.
            assert!(dim_rep.boost_locking_residuals_at_c0[0] < 1e-13);
            for &r in &dim_rep.boost_locking_residuals_at_c0[1..] {
                assert!(r > 0.1);
            }
        }
    }

    #[test]
    fn test_coupled_wave_hybridization_regimes() {
        let audit = run_lorentz_cone_audit();
        let regs = &audit.coupled_wave_hybridization;
        assert_eq!(regs.len(), 4);

        // Regime 0: derivative mixing widens speed split via level repulsion.
        let r0 = &regs[0];
        let bare_gap = (1.2f64 * 1.2 - 1.0).abs();
        let exact_repulsion = (bare_gap * bare_gap + 4.0 * 0.25 * 0.25).sqrt();
        assert!((r0.uv_speed_sq_gap - exact_repulsion).abs() < 1e-10);
        assert!(r0.uv_speed_sq_gap > bare_gap);
        assert!(!r0.cones_locked_across_scales);

        // Regime 1: non-degenerate mass mixing leaves both IR and UV speeds split.
        let r1 = &regs[1];
        assert!(r1.ir_speed_sq_gap > 0.35);
        assert!((r1.uv_speed_sq_gap - bare_gap).abs() < 1e-4);
        assert!(!r1.cones_locked_across_scales);

        // Regime 2: degenerate mass mixing averages IR slope at k->0 but still splits UV cones.
        let r2 = &regs[2];
        assert!(r2.ir_speed_sq_gap < 1e-4);
        assert!((r2.uv_speed_sq_gap - bare_gap).abs() < 1e-4);
        assert!(!r2.cones_locked_across_scales);

        // Regime 3: boost-locked kinetic cone locks both IR and UV speeds identically to c_0^2 = 1.
        let r3 = &regs[3];
        assert!(r3.ir_speed_sq_gap < 1e-10);
        assert!(r3.uv_speed_sq_gap < 1e-10);
        assert!((r3.ir_effective_speed_sq_minus - 1.0).abs() < 1e-10);
        assert!((r3.uv_effective_speed_sq_plus - 1.0).abs() < 1e-10);
        assert!(r3.cones_locked_across_scales);
    }

    #[test]
    fn test_full_json_serialization_is_deterministic_and_clean() {
        let report = run_full_audit(false);
        let j1 = to_pretty_json_deterministic(&report).unwrap();
        let j2 = to_pretty_json_deterministic(&report).unwrap();
        assert_eq!(j1, j2);
        assert!(!j1.contains(": -0.0,") && !j1.contains(": -0.0\n") && !j1.contains(" -0.0,"));
        assert!(!j1.contains(concat!("/", "Users", "/")));
        assert!(!j1.to_lowercase().contains(concat!("vibe", " ", "theory")));
    }

    #[test]
    fn test_sym2_basis_orthogonality_and_intertwining() {
        let l_mat = |w: f64, x: f64, y: f64, z: f64| {
            DMatrix::from_row_slice(
                4,
                4,
                &[w, -x, -y, -z, x, w, -z, y, y, z, w, -x, z, -y, x, w],
            )
        };
        let r_mat = |w: f64, x: f64, y: f64, z: f64| {
            DMatrix::from_row_slice(
                4,
                4,
                &[w, -x, -y, -z, x, w, z, -y, y, -z, w, x, z, y, -x, w],
            )
        };
        let im_l = [
            l_mat(0.0, 1.0, 0.0, 0.0),
            l_mat(0.0, 0.0, 1.0, 0.0),
            l_mat(0.0, 0.0, 0.0, 1.0),
        ];
        let im_r = [
            r_mat(0.0, 1.0, 0.0, 0.0),
            r_mat(0.0, 0.0, 1.0, 0.0),
            r_mat(0.0, 0.0, 0.0, 1.0),
        ];
        let mut basis = Vec::with_capacity(9);
        for a in 0..3 {
            for b in 0..3 {
                let e = &im_l[a] * &im_r[b];
                assert!((&e - e.transpose()).norm() < 1e-14);
                assert!(e.trace().abs() < 1e-14);
                basis.push(e);
            }
        }
        for i in 0..9 {
            for j in 0..9 {
                let tr = (&basis[i] * &basis[j]).trace();
                let target = if i == j { 4.0 } else { 0.0 };
                assert!((tr - target).abs() < 1e-14);
            }
        }
        // Check L_q E_{a,b} L_q^T = N(q) sum_c Ad(q)_{c,a} E_{c,b} for q = (1, 2, -3, 5).
        let q_int = [1i128, 2, -3, 5];
        let nq = (1 + 4 + 9 + 25) as f64;
        let lq = l_mat(1.0, 2.0, -3.0, 5.0);
        let ad = ad_so3_rat(q_int);
        for a in 0..3 {
            for b in 0..3 {
                let lhs = &lq * &basis[a * 3 + b] * lq.transpose();
                let mut rhs = DMatrix::<f64>::zeros(4, 4);
                for c in 0..3 {
                    rhs += &basis[c * 3 + b] * (nq * rat_to_f64(ad[c][a]));
                }
                assert!((lhs - rhs).norm() < 1e-12);
            }
        }
    }

    #[test]
    fn test_single_boost_locking_and_vacuum_cherenkov() {
        for dim in [3usize, 4] {
            let mut u = vec![0.0; dim];
            u[0] = 1.0 / (dim as f64).sqrt();
            for item in u.iter_mut().skip(1) {
                *item = 1.0 / (dim as f64).sqrt();
            }
            let c0 = 1.25;
            let lam = boost_matrix_nd(dim, c0, &u, 0.55);
            let g0 = dispersion_metric_nd(dim, c0 * c0);
            assert!((lam.transpose() * &g0 * &lam - &g0).norm() < 1e-13);
            let c_split = 1.1;
            let g_split = dispersion_metric_nd(dim, c_split * c_split);
            let viol = (lam.transpose() * &g_split * &lam - &g_split).norm();
            assert!(viol > 0.05);
            // Vacuum-Cherenkov cone splitting: omega = c0 |k| > c_split |k| gives strictly positive gap.
            let k_sq = 3.5;
            let omega_sq = c0 * c0 * k_sq;
            let cherenkov = omega_sq - c_split * c_split * k_sq;
            assert!((cherenkov - (c0 * c0 - c_split * c_split) * k_sq).abs() < 1e-13);
            assert!(cherenkov > 0.0);
        }
    }

    #[test]
    fn test_lps_nonbacktracking_beats_finite_and_cyclic_floors() {
        let bench = run_discrepancy_benchmark();
        // Depth-5 non-backtracking LPS shell has 3750 reduced words.
        let lps1 = &bench.s5_lps_nonbacktracking[0];
        let lps5 = &bench.s5_lps_nonbacktracking[4];
        let walk5 = &bench.s5_hecke_walks[4];
        let t2 = &bench.finite_groups[0];
        let cyc1024 = &bench.single_axis_cyclic[3];
        let mc4096 = &bench.monte_carlo_chacha20[3];
        assert_eq!(lps5.sample_count, 3750);
        assert_eq!(mc4096.sample_count, 4096);
        // Simple Hecke walk T_5^5 hits 1/15^5 at l=2, beating MC(4096) by > 10,000x.
        assert!(walk5.d_l["l_2"] < 1e-3 * mc4096.d_l["l_2"]);
        // Non-backtracking LPS(3750) beats MC(4096) at l=2 and beats walk5 across l=4..12.
        assert!(lps5.d_l["l_2"] < mc4096.d_l["l_2"]);
        assert!(lps5.d_l["l_2"] < 0.02 * cyc1024.d_l["l_2"]);
        for &l in &[4usize, 6, 8, 10, 12] {
            let key = format!("l_{l}");
            assert!(lps5.d_l[&key] < walk5.d_l[&key]);
        }
        // At l = 6, 8, 12, LPS decisively beats the O(1) 2T / W(F_4) floors and decays strictly from depth 1 to 5.
        for &l in &[6usize, 8, 12] {
            let key = format!("l_{l}");
            assert!(lps5.d_l[&key] < 0.06 * t2.d_l[&key]);
            assert!(lps5.d_l[&key] < 0.1 * lps1.d_l[&key]);
        }
    }
}
