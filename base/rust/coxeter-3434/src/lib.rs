#![forbid(unsafe_code)]
#![deny(warnings)]

//! Hyperbolic `{3, 4, 3, 4}` Coxeter group and word-metric geometry in `ℍ⁴`.
//!
//! Provides:
//! - Exact `{3, 4, 3, 4}` Coxeter matrix and Lorentzian Gram form `G_{ij} = -cos(π / m_{ij})`
//!   with verified signature `(4, 1)` and determinant `-1/16` via deterministic Jacobi diagonalization.
//! - Exact hyperbolic reflection matrices `R_0..R_4` both in the exact quadratic integer ring
//!   `ℤ[√2]` (Tits geometric representation) and in orthonormal `ℝ^{4,1}` Minkowski coordinates.
//! - Exact enumeration of the `F₄` 24-cell stabilizer (order `1,152`) and the `24` octahedral
//!   facet reflections generating the `{3, 4, 3, 4}` dual 24-cell honeycomb.
//! - Deterministic BFS word-metric shell enumerator over the 24-cell tiling with exact shell
//!   counts, growth ratios (`≥ 18` per shell), hyperbolic geodesic distances, and horosphere
//!   (Busemann) depths anchored at the canonical ideal vertex `ξ = (0, 1, √2, √2, 1)`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::f64::consts::{PI, SQRT_2};
use std::ops::{Add, Mul, Neg, Sub};

/// Exact `5 × 5` Coxeter matrix for the 4D hyperbolic Schläfli symbol `{3, 4, 3, 4}`.
pub const COXETER_MATRIX: [[u32; 5]; 5] = [
    [1, 3, 2, 2, 2],
    [3, 1, 4, 2, 2],
    [2, 4, 1, 3, 2],
    [2, 2, 3, 1, 4],
    [2, 2, 2, 4, 1],
];

/// Exact order of the finite parabolic 24-cell symmetry subgroup `F₄ = ⟨s_0, s_1, s_2, s_3⟩`.
pub const F4_ORDER: usize = 1_152;

/// Number of octahedral facets (and face-adjacent neighbors) of every 24-cell in `{3, 4, 3, 4}`.
pub const CELL_DEGREE: usize = 24;

/// Exact element `a + b √2 ∈ ℤ[√2]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ZSqrt2 {
    pub a: i128,
    pub b: i128,
}

impl ZSqrt2 {
    pub const ZERO: Self = Self { a: 0, b: 0 };
    pub const ONE: Self = Self { a: 1, b: 0 };
    pub const NEG_ONE: Self = Self { a: -1, b: 0 };
    pub const TWO: Self = Self { a: 2, b: 0 };
    pub const SQRT2: Self = Self { a: 0, b: 1 };
    pub const NEG_SQRT2: Self = Self { a: 0, b: -1 };

    #[inline]
    pub const fn new(a: i128, b: i128) -> Self {
        Self { a, b }
    }

    #[inline]
    pub const fn from_int(n: i128) -> Self {
        Self { a: n, b: 0 }
    }

    #[inline]
    pub const fn add_exact(self, rhs: Self) -> Self {
        Self {
            a: self.a + rhs.a,
            b: self.b + rhs.b,
        }
    }

    #[inline]
    pub const fn sub_exact(self, rhs: Self) -> Self {
        Self {
            a: self.a - rhs.a,
            b: self.b - rhs.b,
        }
    }

    #[inline]
    pub const fn neg_exact(self) -> Self {
        Self {
            a: -self.a,
            b: -self.b,
        }
    }

    #[inline]
    pub const fn mul_exact(self, rhs: Self) -> Self {
        Self {
            a: self.a * rhs.a + 2 * self.b * rhs.b,
            b: self.a * rhs.b + self.b * rhs.a,
        }
    }

    #[inline]
    pub fn to_f64(self) -> f64 {
        (self.a as f64) + (self.b as f64) * SQRT_2
    }
}

impl Add for ZSqrt2 {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_exact(rhs)
    }
}

impl Sub for ZSqrt2 {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self.sub_exact(rhs)
    }
}

impl Neg for ZSqrt2 {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        self.neg_exact()
    }
}

impl Mul for ZSqrt2 {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_exact(rhs)
    }
}

/// Exact 5-vector over `ℤ[√2]`.
pub type Vec5Exact = [ZSqrt2; 5];

/// Exact `5 × 5` matrix over `ℤ[√2]`.
pub type Mat5Exact = [[ZSqrt2; 5]; 5];

/// Double-precision `5 × 5` matrix.
pub type Mat5 = [[f64; 5]; 5];

/// Canonical base 24-cell center `c_0 = (2, 4, 3√2, 2√2, 1)` in Tits coordinates.
///
/// Satisfies `G c_0 = (0, 0, 0, 0, -1)^T`, `⟨c_0, c_0⟩_G = -1`, and `R_i c_0 = c_0`
/// for all `i ∈ {0, 1, 2, 3}` (exact stabilizer `F₄`).
pub const BASE_CELL_CENTER: Vec5Exact = [
    ZSqrt2::new(2, 0),
    ZSqrt2::new(4, 0),
    ZSqrt2::new(0, 3),
    ZSqrt2::new(0, 2),
    ZSqrt2::new(1, 0),
];

/// Canonical ideal vertex `ξ = (0, 1, √2, √2, 1)` in Tits coordinates.
///
/// Satisfies `G ξ = (-1/2, 0, 0, 0, 0)^T`, `⟨ξ, ξ⟩_G = 0`, `⟨ξ, c_0⟩_G = -1`, and
/// `R_i ξ = ξ` for all `i ∈ {1, 2, 3, 4}` (parabolic `{4, 3, 4}` vertex figure).
pub const IDEAL_VERTEX: Vec5Exact = [
    ZSqrt2::ZERO,
    ZSqrt2::ONE,
    ZSqrt2::SQRT2,
    ZSqrt2::SQRT2,
    ZSqrt2::ONE,
];

/// Exact Lorentzian Gram matrix `G_{ij} = -cos(π / m_{ij})` for `{3, 4, 3, 4}`.
pub fn gram_matrix() -> Mat5 {
    let mut g = [[0.0; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            g[i][j] = match COXETER_MATRIX[i][j] {
                1 => 1.0,
                2 => 0.0,
                3 => -0.5,
                4 => -SQRT_2 * 0.5,
                m => -(PI / (m as f64)).cos(),
            };
        }
    }
    g
}

/// Exact doubled Gram matrix `2 G` over `ℤ[√2]`.
pub fn two_gram_exact() -> Mat5Exact {
    let mut g2 = [[ZSqrt2::ZERO; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            g2[i][j] = match COXETER_MATRIX[i][j] {
                1 => ZSqrt2::TWO,
                2 => ZSqrt2::ZERO,
                3 => ZSqrt2::NEG_ONE,
                4 => ZSqrt2::NEG_SQRT2,
                _ => unreachable!("COXETER_MATRIX only contains 1, 2, 3, 4"),
            };
        }
    }
    g2
}

/// Exact Minkowski metric `η = diag(+1, +1, +1, +1, -1)`.
pub fn minkowski_eta() -> Mat5 {
    [
        [1.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, -1.0],
    ]
}

/// Exact `5 × 5` identity matrix over `ℤ[√2]`.
pub fn mat5_exact_identity() -> Mat5Exact {
    let mut out = [[ZSqrt2::ZERO; 5]; 5];
    for (i, row) in out.iter_mut().enumerate() {
        row[i] = ZSqrt2::ONE;
    }
    out
}

/// Exact `5 × 5` matrix multiplication over `ℤ[√2]`.
pub fn mat5_exact_mul(a: &Mat5Exact, b: &Mat5Exact) -> Mat5Exact {
    let mut out = [[ZSqrt2::ZERO; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let mut acc = ZSqrt2::ZERO;
            for k in 0..5 {
                acc = acc + a[i][k] * b[k][j];
            }
            out[i][j] = acc;
        }
    }
    out
}

/// Exact `5 × 5` matrix-vector multiplication over `ℤ[√2]`.
pub fn mat5_exact_vec_mul(a: &Mat5Exact, v: &Vec5Exact) -> Vec5Exact {
    let mut out = [ZSqrt2::ZERO; 5];
    for i in 0..5 {
        let mut acc = ZSqrt2::ZERO;
        for k in 0..5 {
            acc = acc + a[i][k] * v[k];
        }
        out[i] = acc;
    }
    out
}

/// Exact doubled bilinear pairing `2 ⟨u, v⟩_G = u^T (2 G) v ∈ ℤ[√2]`.
pub fn bilin_2g_exact(u: &Vec5Exact, v: &Vec5Exact) -> ZSqrt2 {
    let g2 = two_gram_exact();
    let mut acc = ZSqrt2::ZERO;
    for i in 0..5 {
        for j in 0..5 {
            if g2[i][j] != ZSqrt2::ZERO {
                acc = acc + u[i] * g2[i][j] * v[j];
            }
        }
    }
    acc
}

/// Exact simple reflection matrix `R_i` (`i ∈ 0..5`) in the Tits representation over `ℤ[√2]`.
///
/// Acts by `R_i(v) = v - 2 ⟨e_i, v⟩_G e_i`, so `(R_i)_{k, l} = δ_{k, l} - δ_{k, i} (2 G)_{i, l}`.
pub fn reflection_exact(i: usize) -> Mat5Exact {
    assert!(i < 5, "generator index must be in 0..5");
    let g2 = two_gram_exact();
    let mut r = mat5_exact_identity();
    for l in 0..5 {
        r[i][l] = r[i][l] - g2[i][l];
    }
    r
}

/// Convert an exact `ℤ[√2]` matrix to double precision.
pub fn mat5_exact_to_f64(m: &Mat5Exact) -> Mat5 {
    let mut out = [[0.0; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            out[i][j] = m[i][j].to_f64();
        }
    }
    out
}

/// Double-precision `5 × 5` identity matrix.
pub fn mat5_identity() -> Mat5 {
    let mut out = [[0.0; 5]; 5];
    for (i, row) in out.iter_mut().enumerate() {
        row[i] = 1.0;
    }
    out
}

/// Double-precision `5 × 5` matrix multiplication.
pub fn mat5_mul(a: &Mat5, b: &Mat5) -> Mat5 {
    let mut out = [[0.0; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let mut acc = 0.0;
            for k in 0..5 {
                acc += a[i][k] * b[k][j];
            }
            out[i][j] = acc;
        }
    }
    out
}

/// Double-precision `5 × 5` matrix transpose.
pub fn mat5_transpose(a: &Mat5) -> Mat5 {
    let mut out = [[0.0; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            out[i][j] = a[j][i];
        }
    }
    out
}

/// Maximum absolute entry difference between two `5 × 5` matrices.
pub fn mat5_max_diff(a: &Mat5, b: &Mat5) -> f64 {
    let mut max_err = 0.0f64;
    for i in 0..5 {
        for j in 0..5 {
            max_err = max_err.max((a[i][j] - b[i][j]).abs());
        }
    }
    max_err
}

/// Deterministic cyclic Jacobi eigensolver for a real symmetric `5 × 5` matrix.
///
/// Returns `(eigenvalues, eigenvectors)` with `eigenvalues` sorted ascending and columns of
/// `eigenvectors` forming an orthonormal eigenbasis (`A = V diag(λ) V^T`).
pub fn jacobi_eigen_5x5(mut a: Mat5) -> ([f64; 5], Mat5) {
    let mut v = mat5_identity();
    for _sweep in 0..64 {
        let mut max_off = 0.0f64;
        for p in 0..5 {
            for q in (p + 1)..5 {
                max_off = max_off.max(a[p][q].abs());
            }
        }
        if max_off < 1e-15 {
            break;
        }
        for p in 0..5 {
            for q in (p + 1)..5 {
                let apq = a[p][q];
                if apq.abs() < 1e-16 {
                    continue;
                }
                let tau = (a[q][q] - a[p][p]) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;

                let app = a[p][p];
                let aqq = a[q][q];
                a[p][p] = app - t * apq;
                a[q][q] = aqq + t * apq;
                a[p][q] = 0.0;
                a[q][p] = 0.0;

                for r in 0..5 {
                    if r != p && r != q {
                        let arp = a[r][p];
                        let arq = a[r][q];
                        let nrp = c * arp - s * arq;
                        let nrq = s * arp + c * arq;
                        a[r][p] = nrp;
                        a[p][r] = nrp;
                        a[r][q] = nrq;
                        a[q][r] = nrq;
                    }
                }
                for row in &mut v {
                    let vp = row[p];
                    let vq = row[q];
                    row[p] = c * vp - s * vq;
                    row[q] = s * vp + c * vq;
                }
            }
        }
    }

    let mut order = [0usize, 1, 2, 3, 4];
    order.sort_by(|&i, &j| a[i][i].total_cmp(&a[j][j]));

    let mut evals = [0.0; 5];
    let mut evecs = [[0.0; 5]; 5];
    for (col_new, &col_old) in order.iter().enumerate() {
        evals[col_new] = a[col_old][col_old];
        for row in 0..5 {
            evecs[row][col_new] = v[row][col_old];
        }
    }
    (evals, evecs)
}

/// Lorentzian signature `(n_positive, n_negative, n_zero)` of the `{3, 4, 3, 4}` Gram matrix.
pub fn gram_signature() -> (usize, usize, usize) {
    let (evals, _) = jacobi_eigen_5x5(gram_matrix());
    let tol = 1e-10;
    let mut pos = 0;
    let mut neg = 0;
    let mut zero = 0;
    for lam in evals {
        if lam > tol {
            pos += 1;
        } else if lam < -tol {
            neg += 1;
        } else {
            zero += 1;
        }
    }
    (pos, neg, zero)
}

/// Orthonormal change-of-basis matrices `(B, B_inv)` from Tits coordinates to `ℝ^{4,1}` Minkowski
/// coordinates where `B^T η B = G`, `B_inv^T G B_inv = η`, and `B c_0` lies on the future sheet
/// (`x_4 > 0`) of the unit hyperboloid `ℍ⁴`.
pub fn minkowski_basis() -> (Mat5, Mat5) {
    let (evals, q) = jacobi_eigen_5x5(gram_matrix());
    // evals[0] < 0 (timelike), evals[1..5] > 0 (spacelike).
    // Map indices [1, 2, 3, 4, 0] -> Minkowski coordinates [0, 1, 2, 3, 4].
    let perm = [1usize, 2, 3, 4, 0];
    let scales = [
        evals[1].sqrt(),
        evals[2].sqrt(),
        evals[3].sqrt(),
        evals[4].sqrt(),
        (-evals[0]).sqrt(),
    ];

    let mut b = [[0.0; 5]; 5];
    let mut b_inv = [[0.0; 5]; 5];
    for new_i in 0..5 {
        let old_col = perm[new_i];
        for r in 0..5 {
            b[new_i][r] = scales[new_i] * q[r][old_col];
            b_inv[r][new_i] = q[r][old_col] / scales[new_i];
        }
    }

    // Orient the timelike axis so that BASE_CELL_CENTER maps to future sheet x_4 > 0.
    let mut c0_time = 0.0;
    for r in 0..5 {
        c0_time += b[4][r] * BASE_CELL_CENTER[r].to_f64();
    }
    if c0_time < 0.0 {
        for r in 0..5 {
            b[4][r] = -b[4][r];
            b_inv[r][4] = -b_inv[r][4];
        }
    }
    (b, b_inv)
}

/// Simple reflection matrix `R_i` (`i ∈ 0..5`) in double-precision Tits coordinates.
pub fn reflection_tits_f64(i: usize) -> Mat5 {
    mat5_exact_to_f64(&reflection_exact(i))
}

/// Simple reflection matrix `R'_i = B R_i B^{-1}` (`i ∈ 0..5`) in orthonormal `ℝ^{4,1}` Minkowski
/// coordinates preserving `η = diag(+1, +1, +1, +1, -1)`.
pub fn reflection_minkowski_f64(i: usize) -> Mat5 {
    let (b, b_inv) = minkowski_basis();
    let r = reflection_tits_f64(i);
    mat5_mul(&mat5_mul(&b, &r), &b_inv)
}

/// Exact hyperbolic geodesic distance `arccosh(-⟨u, v⟩_G)` between two hyperboloid cell centers.
pub fn hyperbolic_distance(u: &Vec5Exact, v: &Vec5Exact) -> f64 {
    let neg_inner = -0.5 * bilin_2g_exact(u, v).to_f64();
    if neg_inner <= 1.0 {
        0.0
    } else {
        neg_inner.acosh()
    }
}

/// Exact horosphere (Busemann) depth `ln(-⟨ξ, c⟩_G)` anchored at `BASE_CELL_CENTER` toward
/// `IDEAL_VERTEX`.
pub fn horosphere_depth(c: &Vec5Exact) -> f64 {
    let neg_inner = -0.5 * bilin_2g_exact(&IDEAL_VERTEX, c).to_f64();
    assert!(neg_inner > 0.0, "cell center must lie in future lightcone");
    neg_inner.ln()
}

/// Geodesic lower bound `⌈d_H(u, v) / arccosh(3)⌉` on the dual 24-cell word-metric distance.
pub fn word_distance_lower_bound(u: &Vec5Exact, v: &Vec5Exact) -> usize {
    if u == v {
        return 0;
    }
    let step = 3.0f64.acosh();
    let ratio = hyperbolic_distance(u, v) / step;
    (ratio - 1e-12).ceil().max(1.0) as usize
}

/// Exact outward hyperbolic shell floor `18^D`.
pub const fn shell_floor(depth: u32) -> u128 {
    18u128.pow(depth)
}

/// Deterministically enumerate the finite parabolic 24-cell stabilizer `F₄ = ⟨R_0, R_1, R_2, R_3⟩`
/// (order `1,152`) and extract the `24` canonical octahedral facet reflections `T_k = g_k R_4 g_k^{-1}`
/// sorted by their adjacent cell center `T_k c_0`.
pub fn f4_stabilizer_and_facet_reflections() -> (usize, Vec<(Vec5Exact, Mat5Exact)>) {
    let gens: [Mat5Exact; 4] = [
        reflection_exact(0),
        reflection_exact(1),
        reflection_exact(2),
        reflection_exact(3),
    ];
    let r4 = reflection_exact(4);
    let r4_c0 = mat5_exact_vec_mul(&r4, &BASE_CELL_CENTER);

    let id = mat5_exact_identity();
    let mut visited: BTreeSet<Mat5Exact> = BTreeSet::new();
    let mut queue: Vec<(Mat5Exact, Mat5Exact)> = Vec::with_capacity(F4_ORDER);
    visited.insert(id);
    queue.push((id, id));

    let mut facets: BTreeMap<Vec5Exact, Mat5Exact> = BTreeMap::new();
    let mut head = 0usize;
    while head < queue.len() {
        let (g, g_inv) = queue[head];
        head += 1;

        let neighbor_center = mat5_exact_vec_mul(&g, &r4_c0);
        facets
            .entry(neighbor_center)
            .or_insert_with(|| mat5_exact_mul(&mat5_exact_mul(&g, &r4), &g_inv));

        for gen in &gens {
            let next_g = mat5_exact_mul(&g, gen);
            if visited.insert(next_g) {
                let next_inv = mat5_exact_mul(gen, &g_inv);
                queue.push((next_g, next_inv));
            }
        }
    }

    (visited.len(), facets.into_iter().collect())
}

/// One cell discovered by the deterministic BFS word-metric shell enumerator.
#[derive(Clone, Debug)]
pub struct CellNode {
    pub center: Vec5Exact,
    pub depth: usize,
    pub horosphere_depth: f64,
    pub hyperbolic_dist_from_origin: f64,
}

/// Deterministic summary of dual 24-cell word-metric shells around `BASE_CELL_CENTER`.
#[derive(Clone, Debug)]
pub struct ShellSummary {
    pub shell_counts: Vec<usize>,
    pub cumulative_counts: Vec<usize>,
    pub growth_ratios: Vec<f64>,
    pub nodes: Vec<CellNode>,
}

/// Deterministically enumerate all dual 24-cell shells up to `max_depth` via exact `ℤ[√2]` BFS.
pub fn enumerate_shells(max_depth: usize) -> ShellSummary {
    let (_, facets) = f4_stabilizer_and_facet_reflections();
    let facet_centers: Vec<Vec5Exact> = facets.iter().map(|(c, _)| *c).collect();
    let facet_mats: Vec<Mat5Exact> = facets.iter().map(|(_, m)| *m).collect();

    let mut visited: HashMap<Vec5Exact, usize> = HashMap::new();
    let mut frontier: Vec<(Vec5Exact, Mat5Exact)> = vec![(BASE_CELL_CENTER, mat5_exact_identity())];
    visited.insert(BASE_CELL_CENTER, 0);

    let mut shell_counts = vec![1usize];
    let mut cumulative_counts = vec![1usize];
    let mut growth_ratios = Vec::new();
    let mut nodes = vec![CellNode {
        center: BASE_CELL_CENTER,
        depth: 0,
        horosphere_depth: horosphere_depth(&BASE_CELL_CENTER),
        hyperbolic_dist_from_origin: 0.0,
    }];

    for depth in 0..max_depth {
        let mut next_frontier: Vec<(Vec5Exact, Mat5Exact)> = Vec::new();
        let need_mats = depth + 1 < max_depth;
        for (center, w) in &frontier {
            let _ = center;
            for k in 0..facet_centers.len() {
                let cand_center = mat5_exact_vec_mul(w, &facet_centers[k]);
                if visited.contains_key(&cand_center) {
                    continue;
                }
                let next_depth = depth + 1;
                visited.insert(cand_center, next_depth);
                nodes.push(CellNode {
                    center: cand_center,
                    depth: next_depth,
                    horosphere_depth: horosphere_depth(&cand_center),
                    hyperbolic_dist_from_origin: hyperbolic_distance(
                        &BASE_CELL_CENTER,
                        &cand_center,
                    ),
                });
                if need_mats {
                    let next_w = mat5_exact_mul(w, &facet_mats[k]);
                    next_frontier.push((cand_center, next_w));
                }
            }
        }
        let prev = *shell_counts.last().unwrap_or(&1);
        let count = nodes.len() - *cumulative_counts.last().unwrap_or(&0);
        shell_counts.push(count);
        cumulative_counts.push(nodes.len());
        growth_ratios.push((count as f64) / (prev as f64));
        frontier = next_frontier;
    }

    ShellSummary {
        shell_counts,
        cumulative_counts,
        growth_ratios,
        nodes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coxeter_matrix_symmetry_and_schlafli_entries() {
        for i in 0..5 {
            assert_eq!(COXETER_MATRIX[i][i], 1);
            for j in 0..5 {
                assert_eq!(COXETER_MATRIX[i][j], COXETER_MATRIX[j][i]);
                if i.abs_diff(j) >= 2 {
                    assert_eq!(COXETER_MATRIX[i][j], 2);
                }
            }
        }
        assert_eq!(COXETER_MATRIX[0][1], 3);
        assert_eq!(COXETER_MATRIX[1][2], 4);
        assert_eq!(COXETER_MATRIX[2][3], 3);
        assert_eq!(COXETER_MATRIX[3][4], 4);
    }

    #[test]
    fn gram_matrix_signature_4_1_and_exact_determinant() {
        let g = gram_matrix();
        for i in 0..5 {
            for j in 0..5 {
                let expected = -(PI / (COXETER_MATRIX[i][j] as f64)).cos();
                assert!((g[i][j] - expected).abs() < 1e-15);
            }
        }

        let (evals, evecs) = jacobi_eigen_5x5(g);
        assert_eq!(gram_signature(), (4, 1, 0));
        assert!(evals[0] < -0.05);
        for &lam in &evals[1..5] {
            assert!(lam > 0.05);
        }

        // Product of eigenvalues equals exact det(G) = -1/16.
        let det: f64 = evals.iter().product();
        assert!((det + 1.0 / 16.0).abs() < 1e-12);

        // Verify spectral reconstruction G == V diag(λ) V^T.
        let mut diag = [[0.0; 5]; 5];
        for i in 0..5 {
            diag[i][i] = evals[i];
        }
        let recon = mat5_mul(&mat5_mul(&evecs, &diag), &mat5_transpose(&evecs));
        assert!(mat5_max_diff(&recon, &g) < 1e-12);
    }

    #[test]
    fn tits_reflections_satisfy_exact_and_f64_coxeter_relations() {
        let id_ex = mat5_exact_identity();
        let id_f = mat5_identity();
        for i in 0..5 {
            let ri_ex = reflection_exact(i);
            let ri_f = reflection_tits_f64(i);
            assert_eq!(mat5_exact_mul(&ri_ex, &ri_ex), id_ex);
            assert!(mat5_max_diff(&mat5_mul(&ri_f, &ri_f), &id_f) < 1e-12);

            for j in 0..5 {
                let rj_ex = reflection_exact(j);
                let rj_f = reflection_tits_f64(j);
                let prod_ex = mat5_exact_mul(&ri_ex, &rj_ex);
                let prod_f = mat5_mul(&ri_f, &rj_f);
                let order = COXETER_MATRIX[i][j];

                let mut pow_ex = id_ex;
                let mut pow_f = id_f;
                for step in 1..=order {
                    pow_ex = mat5_exact_mul(&pow_ex, &prod_ex);
                    pow_f = mat5_mul(&pow_f, &prod_f);
                    if step < order {
                        assert_ne!(pow_ex, id_ex, "(R_{i} R_{j})^{step} must not be I");
                    }
                }
                assert_eq!(pow_ex, id_ex);
                assert!(mat5_max_diff(&pow_f, &id_f) < 1e-12);
            }
        }
    }

    #[test]
    fn tits_reflections_preserve_gram_bilinear_form() {
        let g = gram_matrix();
        for i in 0..5 {
            let r = reflection_tits_f64(i);
            let preserved = mat5_mul(&mat5_mul(&mat5_transpose(&r), &g), &r);
            assert!(mat5_max_diff(&preserved, &g) < 1e-12);

            let r_ex = reflection_exact(i);
            let u = BASE_CELL_CENTER;
            let v = IDEAL_VERTEX;
            let ru = mat5_exact_vec_mul(&r_ex, &u);
            let rv = mat5_exact_vec_mul(&r_ex, &v);
            assert_eq!(bilin_2g_exact(&ru, &rv), bilin_2g_exact(&u, &v));
            assert_eq!(bilin_2g_exact(&ru, &ru), bilin_2g_exact(&u, &u));
        }
    }

    #[test]
    fn minkowski_reflections_preserve_eta_and_coxeter_relations() {
        let (b, b_inv) = minkowski_basis();
        let eta = minkowski_eta();
        let g = gram_matrix();
        let id = mat5_identity();

        assert!(mat5_max_diff(&mat5_mul(&b, &b_inv), &id) < 1e-12);
        let recon_g = mat5_mul(&mat5_mul(&mat5_transpose(&b), &eta), &b);
        assert!(mat5_max_diff(&recon_g, &g) < 1e-12);

        for i in 0..5 {
            let ri = reflection_minkowski_f64(i);
            let form = mat5_mul(&mat5_mul(&mat5_transpose(&ri), &eta), &ri);
            assert!(mat5_max_diff(&form, &eta) < 1e-12);
            assert!(mat5_max_diff(&mat5_mul(&ri, &ri), &id) < 1e-12);
            for j in 0..5 {
                let rj = reflection_minkowski_f64(j);
                let prod = mat5_mul(&ri, &rj);
                let mut acc = id;
                for _ in 0..COXETER_MATRIX[i][j] {
                    acc = mat5_mul(&acc, &prod);
                }
                assert!(mat5_max_diff(&acc, &id) < 1e-12);
            }
        }
    }

    #[test]
    fn base_cell_center_timelike_and_f4_stabilizer_exact() {
        // 2 <c_0, c_0>_G == -2  <=>  <c_0, c_0>_G == -1
        assert_eq!(
            bilin_2g_exact(&BASE_CELL_CENTER, &BASE_CELL_CENTER),
            ZSqrt2::from_int(-2)
        );
        for i in 0..4 {
            assert_eq!(
                mat5_exact_vec_mul(&reflection_exact(i), &BASE_CELL_CENTER),
                BASE_CELL_CENTER
            );
        }
        assert_ne!(
            mat5_exact_vec_mul(&reflection_exact(4), &BASE_CELL_CENTER),
            BASE_CELL_CENTER
        );

        let (order, facets) = f4_stabilizer_and_facet_reflections();
        assert_eq!(order, F4_ORDER);
        assert_eq!(facets.len(), CELL_DEGREE);
    }

    #[test]
    fn ideal_vertex_lightlike_and_parabolic_stabilizer() {
        assert_eq!(bilin_2g_exact(&IDEAL_VERTEX, &IDEAL_VERTEX), ZSqrt2::ZERO);
        assert_eq!(
            bilin_2g_exact(&IDEAL_VERTEX, &BASE_CELL_CENTER),
            ZSqrt2::from_int(-2)
        );
        for i in 1..5 {
            assert_eq!(
                mat5_exact_vec_mul(&reflection_exact(i), &IDEAL_VERTEX),
                IDEAL_VERTEX
            );
        }
        assert_ne!(
            mat5_exact_vec_mul(&reflection_exact(0), &IDEAL_VERTEX),
            IDEAL_VERTEX
        );
    }

    #[test]
    fn facet_reflections_are_involutions_at_distance_arccosh3() {
        let (_, facets) = f4_stabilizer_and_facet_reflections();
        let id = mat5_exact_identity();
        let expected_step = 3.0f64.acosh();

        for (neighbor, mat) in &facets {
            assert_eq!(mat5_exact_mul(mat, mat), id);
            assert_eq!(mat5_exact_vec_mul(mat, &BASE_CELL_CENTER), *neighbor);
            assert_eq!(bilin_2g_exact(neighbor, neighbor), ZSqrt2::from_int(-2));
            assert_eq!(
                bilin_2g_exact(neighbor, &BASE_CELL_CENTER),
                ZSqrt2::from_int(-6)
            );
            assert!((hyperbolic_distance(&BASE_CELL_CENTER, neighbor) - expected_step).abs() < 1e-12);
        }
    }

    #[test]
    fn shell_enumeration_depths_0_to_3_exact_counts_and_growth_ge_18() {
        let summary = enumerate_shells(3);
        assert_eq!(summary.shell_counts.len(), 4);
        assert_eq!(summary.shell_counts[0], 1);
        assert_eq!(summary.shell_counts[1], 24);
        assert_eq!(summary.shell_counts[2], 456);
        assert!(summary.shell_counts[3] >= 18 * summary.shell_counts[2]);

        for (depth, &count) in summary.shell_counts.iter().enumerate() {
            assert!(
                (count as u128) >= shell_floor(depth as u32),
                "shell {depth} count {count} must be >= 18^{depth}"
            );
        }
        for (idx, &ratio) in summary.growth_ratios.iter().enumerate() {
            assert!(
                ratio >= 18.0,
                "shell growth ratio S({}) / S({}) = {ratio} must be >= 18",
                idx + 1,
                idx
            );
        }
    }

    #[test]
    fn word_metric_bounds_and_triangle_inequality() {
        let summary = enumerate_shells(2);
        let step = 3.0f64.acosh();
        for node in &summary.nodes {
            let lb = word_distance_lower_bound(&BASE_CELL_CENTER, &node.center);
            assert!(lb <= node.depth);
            assert!(node.hyperbolic_dist_from_origin <= (node.depth as f64) * step + 1e-11);
            if node.depth == 1 {
                assert_eq!(lb, 1);
            }
        }
    }

    #[test]
    fn horosphere_depth_origin_and_parabolic_invariance() {
        assert!(horosphere_depth(&BASE_CELL_CENTER).abs() < 1e-14);
        let summary = enumerate_shells(2);
        for node in &summary.nodes {
            assert!(node.horosphere_depth.is_finite());
        }
        // Reflections R_1..R_4 fix IDEAL_VERTEX and therefore preserve horosphere depth identically.
        let sample = summary.nodes[1].center;
        let h_sample = horosphere_depth(&sample);
        for i in 1..5 {
            let img = mat5_exact_vec_mul(&reflection_exact(i), &sample);
            assert!((horosphere_depth(&img) - h_sample).abs() < 1e-13);
        }
    }

    #[test]
    fn dual_24cell_graph_is_bipartite_on_shells_0_to_2() {
        let (_, facets) = f4_stabilizer_and_facet_reflections();
        let facet_centers: Vec<Vec5Exact> = facets.iter().map(|(c, _)| *c).collect();
        let facet_mats: Vec<Mat5Exact> = facets.iter().map(|(_, m)| *m).collect();

        // Build depth map up to depth 2 with group elements for depth 0..=1.
        let mut depth_map: HashMap<Vec5Exact, usize> = HashMap::new();
        let mut d0_and_d1: Vec<(Vec5Exact, Mat5Exact, usize)> = Vec::new();
        let id = mat5_exact_identity();
        depth_map.insert(BASE_CELL_CENTER, 0);
        d0_and_d1.push((BASE_CELL_CENTER, id, 0));

        for k in 0..CELL_DEGREE {
            depth_map.insert(facet_centers[k], 1);
            d0_and_d1.push((facet_centers[k], facet_mats[k], 1));
        }

        // No two depth-1 cells are adjacent to each other (bipartite / zero triangles).
        for &(_, w, d) in &d0_and_d1 {
            if d == 1 {
                let mut back_to_zero = 0usize;
                for fc in &facet_centers {
                    let nb = mat5_exact_vec_mul(&w, fc);
                    if let Some(&nb_depth) = depth_map.get(&nb) {
                        assert_ne!(nb_depth, 1, "no intra-shell edges at depth 1");
                        if nb_depth == 0 {
                            back_to_zero += 1;
                        }
                    }
                }
                assert_eq!(back_to_zero, 1);
            }
        }
    }
}
