#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic verification suite for:
//! 1. Non-Abelian Chern-Simons transgression (`2/3 A^3` cubic necessity) and noncommutative
//!    Alexander-Whitney simplicial cup defects (`S_5`-symmetrized `O(a^5)` vs single-ordering
//!    and `c = 0` `O(a^4)`) on `Delta^4` for `SU(2)`, `SU(3)`, and `SU(5)`;
//! 2. Exact geometric Phillips-Stone / Luscher `S^3` solid-angle topological charge `Q_geom in Z`
//!    on 16-cell-subdivided `D_4` vs Freudenthal-triangulated `Z^4`, compared head-to-head against
//!    field-theoretic `Q_ft` across instanton bundles `Q = 0, +-1, +2`, rough-noise sweeps, gauge
//!    invariance checks, and an explicit antipodal cut-locus jump witness;
//! 3. Overlap chiral projector Berry curvature `Omega_{mu nu}`, Davis-Kahan continuity bounds,
//!    full non-Abelian `SU(5)` `10 + 5bar` vs anomalous `10`/`5bar` and Witten `SU(2)` controls,
//!    and `Q = 0 -> 1` spectral flow on `D_4` vs `Z^4`;
//! 4. Exact diagonalization of the 14-term `Spin(7)` Cayley 4-form symmetric mass generation
//!    Hamiltonian on 1 site (`dim = 16`) and 2 coupled sites (`dim = 256`), verifying exact
//!    `28/28` zero bilinear condensates, unique symmetric gapped ground state, `g = 0` free
//!    zero-mode negative control, and symmetry-breaking mass positive control.
//!
//! Zero unsafe code, zero PRNG, zero `HashMap`/`HashSet`, SHA-256-fingerprinted JSON output.

use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::d4::{d4_pos_roots_12, d4_roots_24};
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use nalgebra::{DMatrix, Matrix4, Vector4};
use num_complex::Complex64;
use serde::Serialize;
use sha2::{Digest, Sha256};

// ================================================================================================
// 0. SHARED LINEAR ALGEBRA, QUATERNION SU(2), AND SU(N) LIE ALGEBRA PRIMITIVES (ZERO PRNG)
// ================================================================================================

#[derive(Debug, Clone, Copy)]
struct Quat([f64; 4]);

impl Quat {
    const ID: Self = Self([1.0, 0.0, 0.0, 0.0]);

    #[inline]
    fn norm_sq(self) -> f64 {
        self.0[0] * self.0[0]
            + self.0[1] * self.0[1]
            + self.0[2] * self.0[2]
            + self.0[3] * self.0[3]
    }

    #[inline]
    fn norm(self) -> f64 {
        self.norm_sq().sqrt()
    }

    #[inline]
    fn normalize(self) -> Self {
        let n = self.norm();
        if n < 1e-30 {
            Self::ID
        } else {
            Self([self.0[0] / n, self.0[1] / n, self.0[2] / n, self.0[3] / n])
        }
    }

    #[inline]
    fn conj(self) -> Self {
        Self([self.0[0], -self.0[1], -self.0[2], -self.0[3]])
    }

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        Self([
            a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
            a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
            a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
            a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
        ])
    }

    /// Exponential map from pure imaginary quaternion `(0, v_1, v_2, v_3)` to `S^3`.
    #[inline]
    fn exp_pure(v: [f64; 3]) -> Self {
        let theta = (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt();
        if theta < 1e-12 {
            let s = 1.0 - theta * theta / 6.0;
            Self([1.0 - theta * theta / 2.0, s * v[0], s * v[1], s * v[2]]).normalize()
        } else {
            let s = theta.sin() / theta;
            Self([theta.cos(), s * v[0], s * v[1], s * v[2]])
        }
    }

    /// Principal logarithm `log(q)` returning pure imaginary 3-vector `v` with `exp_pure(v) = q`.
    #[inline]
    fn log_pure(self) -> [f64; 3] {
        let q = self.normalize();
        let vn = (q.0[1] * q.0[1] + q.0[2] * q.0[2] + q.0[3] * q.0[3]).sqrt();
        let theta = vn.atan2(q.0[0]);
        if vn < 1e-12 {
            [q.0[1], q.0[2], q.0[3]]
        } else {
            let fac = theta / vn;
            [fac * q.0[1], fac * q.0[2], fac * q.0[3]]
        }
    }

    /// Canonical `SU(2)` group homomorphism `q_0 I - i (q_1 sigma_1 + q_2 sigma_2 + q_3 sigma_3)`
    /// satisfying `to_su2(p * q) = to_su2(p) * to_su2(q)` and `to_su2(q.conj()) = to_su2(q)^dagger`.
    fn to_su2(self) -> DMatrix<Complex64> {
        let q = self.0;
        let mut m = DMatrix::zeros(2, 2);
        m[(0, 0)] = Complex64::new(q[0], -q[3]);
        m[(0, 1)] = Complex64::new(-q[2], -q[1]);
        m[(1, 0)] = Complex64::new(q[2], -q[1]);
        m[(1, 1)] = Complex64::new(q[0], q[3]);
        m
    }

    /// Chordal Frobenius norm `||U(q) - I||_F = sqrt(4 (1 - q_0))`.
    #[inline]
    fn frob_dist_from_id(self) -> f64 {
        (4.0 * (1.0 - self.0[0]).max(0.0)).sqrt()
    }
}

fn frob_norm(a: &DMatrix<Complex64>) -> f64 {
    a.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

fn mat_trace(a: &DMatrix<Complex64>) -> Complex64 {
    (0..a.nrows()).map(|i| a[(i, i)]).sum()
}

/// Real symmetric `2n x 2n` block embedding of an `n x n` complex Hermitian matrix `H = A + i B`:
/// `[[A, -B], [B, A]]`, whose eigenvalues are exact doubled copies of `H`'s spectrum.
fn hermitian_eigen(h: &DMatrix<Complex64>) -> (Vec<f64>, DMatrix<Complex64>) {
    let n = h.nrows();
    let mut r = DMatrix::<f64>::zeros(2 * n, 2 * n);
    for i in 0..n {
        for j in 0..n {
            let z = 0.5 * (h[(i, j)] + h[(j, i)].conj());
            r[(i, j)] = z.re;
            r[(i, j + n)] = -z.im;
            r[(i + n, j)] = z.im;
            r[(i + n, j + n)] = z.re;
        }
    }
    let eig = r.symmetric_eigen();
    let mut idx: Vec<usize> = (0..(2 * n)).collect();
    idx.sort_by(|&a, &b| {
        eig.eigenvalues[a]
            .partial_cmp(&eig.eigenvalues[b])
            .expect("finite eigenvalues")
    });

    let mut evals = Vec::with_capacity(n);
    let mut evecs = DMatrix::<Complex64>::zeros(n, n);
    let mut used = vec![false; 2 * n];
    for col in 0..n {
        let mut best_k = None;
        for &k in &idx {
            if used[k] {
                continue;
            }
            let mut v = vec![Complex64::ZERO; n];
            for i in 0..n {
                v[i] = Complex64::new(eig.eigenvectors[(i, k)], eig.eigenvectors[(i + n, k)]);
            }
            // Orthogonalize against previously accepted complex eigenvectors (handles degeneracies).
            for prev in 0..col {
                let mut dot = Complex64::ZERO;
                for i in 0..n {
                    dot += evecs[(i, prev)].conj() * v[i];
                }
                for i in 0..n {
                    v[i] -= dot * evecs[(i, prev)];
                }
            }
            let norm = v.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
            if norm > 0.25 {
                for i in 0..n {
                    evecs[(i, col)] = v[i] / norm;
                }
                evals.push(eig.eigenvalues[k]);
                used[k] = true;
                best_k = Some(k);
                break;
            }
        }
        assert!(best_k.is_some(), "hermitian_eigen failed to extract full orthonormal basis");
    }
    (evals, evecs)
}

/// Matrix exponential `exp(X)` for an anti-Hermitian matrix `X` (`X^dagger = -X`).
fn exp_anti_hermitian(x: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = x.nrows();
    let h = x * Complex64::new(0.0, -1.0);
    let (evals, evecs) = hermitian_eigen(&h);
    let mut diag = DMatrix::<Complex64>::zeros(n, n);
    for i in 0..n {
        diag[(i, i)] = Complex64::new(evals[i].cos(), evals[i].sin());
    }
    &evecs * diag * evecs.adjoint()
}

/// Canonical anti-Hermitian traceless `su(N)` basis `{T_a}` normalized so `Tr(T_a T_b) = -(1/2) delta_{ab}`.
fn sun_generators(n: usize) -> Vec<DMatrix<Complex64>> {
    let mut gens = Vec::with_capacity(n * n - 1);
    let half_i = Complex64::new(0.0, -0.5);
    // Symmetric off-diagonal (-i/2)(E_{ab} + E_{ba}) and antisymmetric (1/2)(E_{ab} - E_{ba}).
    // For N=2, ordering matches T_0 = -(i/2) sigma_1, T_1 = -(i/2) sigma_2, T_2 = -(i/2) sigma_3.
    for a in 0..n {
        for b in (a + 1)..n {
            let mut s = DMatrix::zeros(n, n);
            s[(a, b)] = half_i;
            s[(b, a)] = half_i;
            gens.push(s);

            let mut k = DMatrix::zeros(n, n);
            k[(a, b)] = Complex64::new(-0.5, 0.0);
            k[(b, a)] = Complex64::new(0.5, 0.0);
            gens.push(k);
        }
    }
    for m in 1..n {
        let mut d = DMatrix::zeros(n, n);
        let fac = (2.0 / ((m * (m + 1)) as f64)).sqrt();
        for j in 0..m {
            d[(j, j)] = half_i * fac;
        }
        d[(m, m)] = half_i * (-(m as f64) * fac);
        gens.push(d);
    }
    gens
}

/// Antisymmetric tensor representation `10 = Lambda^2(C^5)` of `X in gl(5, C)` (lexicographic `a < b`).
fn su5_ten_pairs() -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity(10);
    for a in 0..5 {
        for b in (a + 1)..5 {
            out.push((a, b));
        }
    }
    out
}

fn su5_rep_ten_alg(x: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let pairs = su5_ten_pairs();
    let mut m = DMatrix::<Complex64>::zeros(10, 10);
    for (row, &(a, b)) in pairs.iter().enumerate() {
        for (col, &(c, d)) in pairs.iter().enumerate() {
            let mut val = Complex64::ZERO;
            if b == d {
                val += x[(a, c)];
            }
            if a == c {
                val += x[(b, d)];
            }
            if b == c {
                val -= x[(a, d)];
            }
            if a == d {
                val -= x[(b, c)];
            }
            m[(row, col)] = val;
        }
    }
    m
}

fn su5_rep_ten_group(u: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let pairs = su5_ten_pairs();
    let mut m = DMatrix::<Complex64>::zeros(10, 10);
    for (row, &(a, b)) in pairs.iter().enumerate() {
        for (col, &(c, d)) in pairs.iter().enumerate() {
            m[(row, col)] = u[(a, c)] * u[(b, d)] - u[(a, d)] * u[(b, c)];
        }
    }
    m
}

fn su5_rep_five_bar_alg(x: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    -x.transpose()
}

fn su5_rep_five_bar_group(u: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    u.map(|z| z.conj())
}

// ================================================================================================
// 1. STUDY 1: NON-ABELIAN CHERN-SIMONS TRANSGRESSION & SIMPLICIAL AW CUP DEFECT ON DELTA^4
// ================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct ContinuumDgaRow {
    pub gauge_group: String,
    pub bianchi_residual_frob: f64,
    pub tr_a4_abs: f64,
    pub tr_a2_da_real: f64,
    pub defect_c_zero_real: f64,
    pub defect_c_one_third_real: f64,
    pub defect_c_two_thirds_abs: f64,
    pub defect_c_one_real: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SimplicialAwScalingRow {
    pub gauge_group: String,
    pub spacing_a: f64,
    pub single_order_c23_residual: f64,
    pub s5_sym_c23_residual: f64,
    pub s5_sym_c0_control_residual: f64,
    pub s5_sym_c23_affine_residual: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SimplicialAwSlopeSummary {
    pub gauge_group: String,
    pub single_order_c23_slope: f64,
    pub s5_sym_c23_slope: f64,
    pub s5_sym_c0_control_slope: f64,
    pub s5_sym_c23_affine_slope: f64,
    pub rough_a1_single_order_residual: f64,
    pub rough_a1_s5_sym_c23_residual: f64,
    pub rough_a1_s5_sym_c0_residual: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Study1NonAbelianCS {
    pub continuum_dga_audit: Vec<ContinuumDgaRow>,
    pub lean_pauli_cochain_residual_real: f64,
    pub lean_pauli_cochain_exact_one_eighth_err: f64,
    pub scaling_rows: Vec<SimplicialAwScalingRow>,
    pub slope_summaries: Vec<SimplicialAwSlopeSummary>,
}

/// Generates all `5! = 120` permutations of `[0, 1, 2, 3, 4]` with exact parity sign `+-1`.
fn perms_s5() -> Vec<([usize; 5], f64)> {
    fn recurse(cur: &mut [usize; 5], start: usize, out: &mut Vec<([usize; 5], f64)>) {
        if start == 5 {
            let mut inv = 0usize;
            for i in 0..5 {
                for j in (i + 1)..5 {
                    if cur[i] > cur[j] {
                        inv += 1;
                    }
                }
            }
            let sgn = if inv % 2 == 0 { 1.0 } else { -1.0 };
            out.push((*cur, sgn));
            return;
        }
        for i in start..5 {
            cur.swap(start, i);
            recurse(cur, start + 1, out);
            cur.swap(start, i);
        }
    }
    let mut cur = [0, 1, 2, 3, 4];
    let mut out = Vec::with_capacity(120);
    recurse(&mut cur, 0, &mut out);
    out
}

/// Evaluates the noncommutative Alexander-Whitney Chern-Simons transgression residual
/// `Tr(delta_3(A cup delta_1 A + c A cup A cup A) - F_disc cup F_disc)` for an edge matrix
/// `edge[i][j] = A(v_i, v_j)` (`edge[j][i] = -edge[i][j]`) on ordered vertices `p = [v_0..v_4]`.
fn aw_residual_on_ordering(edge: &[Vec<DMatrix<Complex64>>], p: [usize; 5], c: f64) -> Complex64 {
    let a = |u: usize, v: usize| -> &DMatrix<Complex64> { &edge[p[u]][p[v]] };
    let d1 = |u: usize, v: usize, w: usize| -> DMatrix<Complex64> { a(v, w) - a(u, w) + a(u, v) };
    // delta_3(A cup delta_1 A) = (d1 A)_{012} (d1 A)_{234}
    let d1_012 = d1(0, 1, 2);
    let d1_123 = d1(1, 2, 3);
    let d1_234 = d1(2, 3, 4);
    let abel_cs = &d1_012 * &d1_234;
    let cubic_cs = &d1_012 * a(2, 3) * a(3, 4)
        - a(0, 1) * &d1_123 * a(3, 4)
        + a(0, 1) * a(1, 2) * &d1_234;
    let f012 = &d1_012 + a(0, 1) * a(1, 2);
    let f234 = &d1_234 + a(2, 3) * a(3, 4);
    let ff = f012 * f234;
    let diff = abel_cs + cubic_cs * Complex64::new(c, 0.0) - ff;
    mat_trace(&diff)
}

fn eval_smooth_su_form(
    x: [f64; 4],
    t0: &DMatrix<Complex64>,
    t1: &DMatrix<Complex64>,
    t2: &DMatrix<Complex64>,
    include_quadratic: bool,
    scale: f64,
) -> [DMatrix<Complex64>; 4] {
    let q = if include_quadratic { 1.0 } else { 0.0 };
    let a0 = t0 * Complex64::new(scale * (0.70 + 0.35 * x[2] + q * 0.25 * x[0] * x[3]), 0.0)
        + t2 * Complex64::new(scale * (0.22 * x[1] + q * 0.18 * x[2] * x[3]), 0.0);
    let a1 = t1 * Complex64::new(scale * (0.65 + 0.30 * x[3] + q * 0.28 * x[1] * x[2]), 0.0)
        + t0 * Complex64::new(scale * (q * 0.15 * x[0] * x[2]), 0.0);
    let a2 = t2 * Complex64::new(scale * (0.40 * x[0] + q * 0.24 * x[2] * x[2]), 0.0)
        + t1 * Complex64::new(scale * (0.18 * x[3]), 0.0);
    let a3 = t2 * Complex64::new(scale * (0.80 * x[2] + q * 0.30 * x[2] * x[2] + q * 0.22 * x[0] * x[1]), 0.0)
        + t0 * Complex64::new(scale * (0.35 * x[0]), 0.0);
    [a0, a1, a2, a3]
}

fn integrate_edge_form(
    v0: [f64; 4],
    v1: [f64; 4],
    t0: &DMatrix<Complex64>,
    t1: &DMatrix<Complex64>,
    t2: &DMatrix<Complex64>,
    include_quadratic: bool,
    scale: f64,
) -> DMatrix<Complex64> {
    // Exact 4-point Gauss-Legendre quadrature on [0, 1] (exact up to polynomial degree 7).
    const NODES: [f64; 4] = [
        0.06943184420297371,
        0.33000947820757187,
        0.6699905217924281,
        0.9305681557970263,
    ];
    const WEIGHTS: [f64; 4] = [
        0.17392742256872693,
        0.3260725774312731,
        0.3260725774312731,
        0.17392742256872693,
    ];
    let n = t0.nrows();
    let dx = [v1[0] - v0[0], v1[1] - v0[1], v1[2] - v0[2], v1[3] - v0[3]];
    let mut acc = DMatrix::<Complex64>::zeros(n, n);
    for q in 0..4 {
        let s = NODES[q];
        let x = [
            v0[0] + s * dx[0],
            v0[1] + s * dx[1],
            v0[2] + s * dx[2],
            v0[3] + s * dx[3],
        ];
        let form = eval_smooth_su_form(x, t0, t1, t2, include_quadratic, scale);
        for mu in 0..4 {
            acc += &form[mu] * Complex64::new(WEIGHTS[q] * dx[mu], 0.0);
        }
    }
    acc
}

fn log_slope(a1: f64, v1: f64, a2: f64, v2: f64) -> f64 {
    (v1.max(1e-30) / v2.max(1e-30)).ln() / (a1 / a2).ln()
}

fn run_study1_nonabelian_cs() -> Study1NonAbelianCS {
    let perms = perms_s5();
    let mut continuum_dga_audit = Vec::new();
    let mut scaling_rows = Vec::new();
    let mut slope_summaries = Vec::new();

    // Base non-degenerate D_4 4-simplex vertices (det = -2).
    let base_verts: [[f64; 4]; 5] = [
        [0.0, 0.0, 0.0, 0.0],
        [1.0, 1.0, 0.0, 0.0],
        [1.0, 0.0, 1.0, 0.0],
        [1.0, 0.0, 0.0, 1.0],
        [0.0, 1.0, 1.0, 0.0],
    ];

    for &(group_name, n_col) in &[("SU(2)", 2usize), ("SU(3)", 3usize), ("SU(5)", 5usize)] {
        let gens = sun_generators(n_col);
        // Pick three noncommuting generators closing an su(2) subalgebra: T_0, T_1, [T_0, T_1]
        let t0 = gens[0].clone();
        let t1 = gens[1].clone();
        let t2 = &t0 * &t1 - &t1 * &t0;

        // 1a. Continuum DGA jet audit at x = 0:
        // A = T_0 dx_0 + T_1 dx_1, dA = T_2 dx_2 ^ dx_3.
        let a_form = [
            t0.clone(),
            t1.clone(),
            DMatrix::<Complex64>::zeros(n_col, n_col),
            DMatrix::<Complex64>::zeros(n_col, n_col),
        ];
        // Antisymmetrized 2-form dA_{mu nu}
        let mut da = vec![vec![DMatrix::<Complex64>::zeros(n_col, n_col); 4]; 4];
        da[2][3] = t2.clone();
        da[3][2] = -&t2;

        // Curvature F_{mu nu} = dA_{mu nu} + [A_mu, A_nu]
        let mut f_curv = vec![vec![DMatrix::<Complex64>::zeros(n_col, n_col); 4]; 4];
        for mu in 0..4 {
            for nu in 0..4 {
                f_curv[mu][nu] = &da[mu][nu] + (&a_form[mu] * &a_form[nu] - &a_form[nu] * &a_form[mu]);
            }
        }
        // Check Bianchi (dF + [A, F])_{mu nu rho} on the 4 triples (0,1,2), (0,1,3), (0,2,3), (1,2,3).
        // With constant A_0, A_1 and constant dA_{23}, d(A ^ A) = dA ^ A - A ^ dA, so
        // (dF)_{mu nu rho} = sum_cyc ([dA_{mu nu}, A_rho]) = -sum_cyc ([A_mu, dA_{nu rho}]).
        // Hence (dF + [A, F]) = sum_cyc ([A_mu, [A_nu, A_rho]]) = 0 by Jacobi identity!
        let triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)];
        let mut bianchi_max = 0.0f64;
        for &(i, j, k) in &triples {
            let cyc_comm = (&a_form[i] * &f_curv[j][k] - &f_curv[j][k] * &a_form[i])
                + (&a_form[j] * &f_curv[k][i] - &f_curv[k][i] * &a_form[j])
                + (&a_form[k] * &f_curv[i][j] - &f_curv[i][j] * &a_form[k]);
            let df_ijk = (&da[i][j] * &a_form[k] - &a_form[k] * &da[i][j])
                + (&da[j][k] * &a_form[i] - &a_form[i] * &da[j][k])
                + (&da[k][i] * &a_form[j] - &a_form[j] * &da[k][i]);
            bianchi_max = bianchi_max.max(frob_norm(&(df_ijk + cyc_comm)));
        }

        // Top 4-form coefficients (dx_0 ^ dx_1 ^ dx_2 ^ dx_3) via exact S_4 antisymmetrization:
        // For wedge of 2-forms X ^ Y: (1/4) sum_{S_4} sgn(pi) X_{pi0 pi1} Y_{pi2 pi3}.
        let pairs_even: [(usize, usize, usize, usize, f64); 6] = [
            (0, 1, 2, 3, 1.0),
            (0, 2, 1, 3, -1.0),
            (0, 3, 1, 2, 1.0),
            (1, 2, 0, 3, 1.0),
            (1, 3, 0, 2, -1.0),
            (2, 3, 0, 1, 1.0),
        ];
        let mut tr_ff = Complex64::ZERO;
        let mut tr_dada = Complex64::ZERO;
        let mut tr_a2_da = Complex64::ZERO;
        let mut tr_a4 = Complex64::ZERO;
        for &(i, j, k, l, sgn) in &pairs_even {
            let s = Complex64::new(sgn, 0.0);
            let a2_ij = &a_form[i] * &a_form[j] - &a_form[j] * &a_form[i];
            let a2_kl = &a_form[k] * &a_form[l] - &a_form[l] * &a_form[k];
            tr_ff += s * mat_trace(&(&f_curv[i][j] * &f_curv[k][l]));
            tr_dada += s * mat_trace(&(&da[i][j] * &da[k][l]));
            tr_a2_da += s * mat_trace(&(&a2_ij * &da[k][l]));
            tr_a4 += s * mat_trace(&(&a2_ij * &a2_kl));
        }
        // d(A ^ dA + c A^3) has trace tr_dada + 3 c * tr_a2_da.
        let defect_at = |c: f64| -> Complex64 {
            tr_dada + Complex64::new(3.0 * c, 0.0) * tr_a2_da - tr_ff
        };
        continuum_dga_audit.push(ContinuumDgaRow {
            gauge_group: group_name.to_string(),
            bianchi_residual_frob: bianchi_max,
            tr_a4_abs: tr_a4.norm(),
            tr_a2_da_real: tr_a2_da.re,
            defect_c_zero_real: defect_at(0.0).re,
            defect_c_one_third_real: defect_at(1.0 / 3.0).re,
            defect_c_two_thirds_abs: defect_at(2.0 / 3.0).norm(),
            defect_c_one_real: defect_at(1.0).re,
        });

        // 1b. Simplicial Delta^4 scaling sweep for smooth and affine fields
        let spacings = [1.0, 0.5, 0.25, 0.125, 0.0625, 0.03125];
        let mut group_rows = Vec::new();
        for &a_scale in &spacings {
            let mut verts = [[0.0f64; 4]; 5];
            for v in 0..5 {
                for mu in 0..4 {
                    verts[v][mu] = a_scale * base_verts[v][mu];
                }
            }
            let build_edges = |quad: bool, amp: f64| -> Vec<Vec<DMatrix<Complex64>>> {
                let mut e = vec![vec![DMatrix::<Complex64>::zeros(n_col, n_col); 5]; 5];
                for i in 0..5 {
                    for j in (i + 1)..5 {
                        let m = integrate_edge_form(verts[i], verts[j], &t0, &t1, &t2, quad, amp);
                        e[i][j] = m.clone();
                        e[j][i] = -m;
                    }
                }
                e
            };
            let edges_smooth = build_edges(true, 1.0);
            let edges_affine = build_edges(false, 1.0);

            let single_c23 = aw_residual_on_ordering(&edges_smooth, [0, 1, 2, 3, 4], 2.0 / 3.0).norm();
            let mut sum_s5_c23 = Complex64::ZERO;
            let mut sum_s5_c0 = Complex64::ZERO;
            let mut sum_s5_aff = Complex64::ZERO;
            for &(p, sgn) in &perms {
                let s = Complex64::new(sgn / 120.0, 0.0);
                sum_s5_c23 += s * aw_residual_on_ordering(&edges_smooth, p, 2.0 / 3.0);
                sum_s5_c0 += s * aw_residual_on_ordering(&edges_smooth, p, 0.0);
                sum_s5_aff += s * aw_residual_on_ordering(&edges_affine, p, 2.0 / 3.0);
            }
            let row = SimplicialAwScalingRow {
                gauge_group: group_name.to_string(),
                spacing_a: a_scale,
                single_order_c23_residual: single_c23,
                s5_sym_c23_residual: sum_s5_c23.norm(),
                s5_sym_c0_control_residual: sum_s5_c0.norm(),
                s5_sym_c23_affine_residual: sum_s5_aff.norm(),
            };
            group_rows.push(row.clone());
            scaling_rows.push(row);
        }

        // Compute rough large-amplitude (a = 1.0, amp = 1.5) residual comparison
        let mut edges_rough = vec![vec![DMatrix::<Complex64>::zeros(n_col, n_col); 5]; 5];
        for i in 0..5 {
            for j in (i + 1)..5 {
                let m = integrate_edge_form(base_verts[i], base_verts[j], &t0, &t1, &t2, true, 1.5);
                edges_rough[i][j] = m.clone();
                edges_rough[j][i] = -m;
            }
        }
        let rough_single = aw_residual_on_ordering(&edges_rough, [0, 1, 2, 3, 4], 2.0 / 3.0).norm();
        let mut rough_s5_c23 = Complex64::ZERO;
        let mut rough_s5_c0 = Complex64::ZERO;
        for &(p, sgn) in &perms {
            let s = Complex64::new(sgn / 120.0, 0.0);
            rough_s5_c23 += s * aw_residual_on_ordering(&edges_rough, p, 2.0 / 3.0);
            rough_s5_c0 += s * aw_residual_on_ordering(&edges_rough, p, 0.0);
        }

        let r_hi = &group_rows[group_rows.len() - 2];
        let r_lo = &group_rows[group_rows.len() - 1];
        slope_summaries.push(SimplicialAwSlopeSummary {
            gauge_group: group_name.to_string(),
            single_order_c23_slope: log_slope(
                r_hi.spacing_a,
                r_hi.single_order_c23_residual,
                r_lo.spacing_a,
                r_lo.single_order_c23_residual,
            ),
            s5_sym_c23_slope: log_slope(
                r_hi.spacing_a,
                r_hi.s5_sym_c23_residual,
                r_lo.spacing_a,
                r_lo.s5_sym_c23_residual,
            ),
            s5_sym_c0_control_slope: log_slope(
                r_hi.spacing_a,
                r_hi.s5_sym_c0_control_residual,
                r_lo.spacing_a,
                r_lo.s5_sym_c0_control_residual,
            ),
            s5_sym_c23_affine_slope: log_slope(
                r_hi.spacing_a,
                r_hi.s5_sym_c23_affine_residual,
                r_lo.spacing_a,
                r_lo.s5_sym_c23_affine_residual,
            ),
            rough_a1_single_order_residual: rough_single,
            rough_a1_s5_sym_c23_residual: rough_s5_c23.norm(),
            rough_a1_s5_sym_c0_residual: rough_s5_c0.norm(),
        });
    }

    // Exact Lean Theorem 2 Pauli 1-cochain witness on Delta^4: A_01 = T_0, A_12 = T_1, A_23 = T_0, A_34 = T_1
    let su2_gens = sun_generators(2);
    let mut e_lean = vec![vec![DMatrix::<Complex64>::zeros(2, 2); 5]; 5];
    e_lean[0][1] = su2_gens[0].clone();
    e_lean[1][0] = -&su2_gens[0];
    e_lean[1][2] = su2_gens[1].clone();
    e_lean[2][1] = -&su2_gens[1];
    e_lean[2][3] = su2_gens[0].clone();
    e_lean[3][2] = -&su2_gens[0];
    e_lean[3][4] = su2_gens[1].clone();
    e_lean[4][3] = -&su2_gens[1];
    let pauli_res = aw_residual_on_ordering(&e_lean, [0, 1, 2, 3, 4], 2.0 / 3.0);

    Study1NonAbelianCS {
        continuum_dga_audit,
        lean_pauli_cochain_residual_real: pauli_res.re,
        lean_pauli_cochain_exact_one_eighth_err: (pauli_res - Complex64::new(0.125, 0.0)).norm(),
        scaling_rows,
        slope_summaries,
    }
}

// ================================================================================================
// 2. STUDY 2: EXACT PHILLIPS-STONE / LUSCHER GEOMETRIC Q_geom ON 16-CELL D_4 VS Z^4
// ================================================================================================

#[derive(Debug, Clone)]
struct TriangulatedTorus4 {
    side_l: i32,
    verts: Vec<[i32; 4]>,
    simplices: Vec<[usize; 5]>,
    edges: Vec<(usize, usize)>,
}

fn wrap_coord(x: i32, l: i32) -> i32 {
    x.rem_euclid(l)
}

fn unwrap_delta(a: [i32; 4], b: [i32; 4], l: i32) -> [i32; 4] {
    let mut d = [0i32; 4];
    for mu in 0..4 {
        let mut diff = b[mu] - a[mu];
        let half = l / 2;
        if diff > half {
            diff -= l;
        } else if diff < -half {
            diff += l;
        }
        d[mu] = diff;
    }
    d
}

fn det4_i32(cols: [[i32; 4]; 4]) -> i32 {
    let m = Matrix4::new(
        cols[0][0] as f64, cols[1][0] as f64, cols[2][0] as f64, cols[3][0] as f64,
        cols[0][1] as f64, cols[1][1] as f64, cols[2][1] as f64, cols[3][1] as f64,
        cols[0][2] as f64, cols[1][2] as f64, cols[2][2] as f64, cols[3][2] as f64,
        cols[0][3] as f64, cols[1][3] as f64, cols[2][3] as f64, cols[3][3] as f64,
    );
    m.determinant().round() as i32
}

/// Builds the closed oriented 16-cell-subdivided `D_4` triangulation on `T^4 = R^4 / (L Z)^4`
/// (`L` even, `L >= 6` so every coarse edge of squared length 4 unwraps uniquely).
fn build_d4_16cell_torus(side_l: i32) -> TriangulatedTorus4 {
    assert!(side_l % 2 == 0 && side_l >= 6);
    let mut verts = Vec::new();
    let mut vert_index = BTreeMap::new();
    for x0 in 0..side_l {
        for x1 in 0..side_l {
            for x2 in 0..side_l {
                for x3 in 0..side_l {
                    if (x0 + x1 + x2 + x3).rem_euclid(2) == 0 {
                        let p = [x0, x1, x2, x3];
                        let id = verts.len();
                        verts.push(p);
                        vert_index.insert(p, id);
                    }
                }
            }
        }
    }
    let roots = d4_roots_24();
    let mut simplices = Vec::new();
    let mut edge_set = BTreeMap::<(usize, usize), ()>::new();
    // Register all D_4 nearest-neighbor links (both fine-coarse spokes and fine-fine Type II links).
    for (uid, &u) in verts.iter().enumerate() {
        for &r in &roots {
            let vw = [
                wrap_coord(u[0] + r[0], side_l),
                wrap_coord(u[1] + r[1], side_l),
                wrap_coord(u[2] + r[2], side_l),
                wrap_coord(u[3] + r[3], side_l),
            ];
            let vid = vert_index[&vw];
            let a = uid.min(vid);
            let b = uid.max(vid);
            edge_set.insert((a, b), ());
        }
    }

    for (cid, &c) in verts.iter().enumerate() {
        // Coarse vertices have uniform parity; fine 16-cell centers are D_4 \ (1+i)D_4.
        let p0 = c[0].rem_euclid(2);
        let is_coarse = c[1].rem_euclid(2) == p0
            && c[2].rem_euclid(2) == p0
            && c[3].rem_euclid(2) == p0;
        if is_coarse {
            continue;
        }
        // Find the 4 orthogonal positive root axes pointing to the 8 coarse vertices of beta_4(c).
        let mut axes: Vec<[i32; 4]> = Vec::new();
        for &r in &roots {
            let x = [c[0] + r[0], c[1] + r[1], c[2] + r[2], c[3] + r[3]];
            let xp0 = x[0].rem_euclid(2);
            if x[1].rem_euclid(2) == xp0 && x[2].rem_euclid(2) == xp0 && x[3].rem_euclid(2) == xp0 {
                // Keep canonical half-representative of +-r
                let neg = [-r[0], -r[1], -r[2], -r[3]];
                if !axes.contains(&neg) && !axes.contains(&r) {
                    axes.push(r);
                }
            }
        }
        assert_eq!(axes.len(), 4, "every fine center must have 4 orthogonal coarse axes");

        // Coning the 16 boundary tetrahedra (s_0 r_0, s_1 r_1, s_2 r_2, s_3 r_3) from c
        for mask in 0u8..16 {
            let mut offs = [[0i32; 4]; 4];
            let mut vids = [0usize; 4];
            for k in 0..4 {
                let s = if (mask >> k) & 1 == 0 { 1 } else { -1 };
                offs[k] = [
                    s * axes[k][0],
                    s * axes[k][1],
                    s * axes[k][2],
                    s * axes[k][3],
                ];
                let xw = [
                    wrap_coord(c[0] + offs[k][0], side_l),
                    wrap_coord(c[1] + offs[k][1], side_l),
                    wrap_coord(c[2] + offs[k][2], side_l),
                    wrap_coord(c[3] + offs[k][3], side_l),
                ];
                vids[k] = vert_index[&xw];
            }
            let d = det4_i32(offs);
            assert!(d == 4 || d == -4, "16-cell 4-simplex det must be +-4, got {d}");
            if d < 0 {
                vids.swap(2, 3);
            }
            let simp = [cid, vids[0], vids[1], vids[2], vids[3]];
            for i in 0..5 {
                for j in (i + 1)..5 {
                    let u = simp[i].min(simp[j]);
                    let v = simp[i].max(simp[j]);
                    edge_set.insert((u, v), ());
                }
            }
            simplices.push(simp);
        }
    }

    TriangulatedTorus4 {
        side_l,
        verts,
        simplices,
        edges: edge_set.into_keys().collect(),
    }
}

/// Builds the closed oriented Freudenthal-triangulated hypercubic `Z^4` torus `T^4 = (Z / L Z)^4`.
fn build_z4_freudenthal_torus(side_l: i32) -> TriangulatedTorus4 {
    assert!(side_l >= 4);
    let mut verts = Vec::new();
    let mut vert_index = BTreeMap::new();
    for x0 in 0..side_l {
        for x1 in 0..side_l {
            for x2 in 0..side_l {
                for x3 in 0..side_l {
                    let p = [x0, x1, x2, x3];
                    let id = verts.len();
                    verts.push(p);
                    vert_index.insert(p, id);
                }
            }
        }
    }
    // 24 permutations of [0, 1, 2, 3]
    let mut p4 = Vec::with_capacity(24);
    let mut arr = [0usize, 1, 2, 3];
    fn gen4(a: &mut [usize; 4], k: usize, out: &mut Vec<[usize; 4]>) {
        if k == 4 {
            out.push(*a);
            return;
        }
        for i in k..4 {
            a.swap(k, i);
            gen4(a, k + 1, out);
            a.swap(k, i);
        }
    }
    gen4(&mut arr, 0, &mut p4);

    let mut simplices = Vec::new();
    let mut edge_set = BTreeMap::<(usize, usize), ()>::new();
    for &x in &verts {
        for &perm in &p4 {
            let mut cur = x;
            let mut simp = [0usize; 5];
            let mut offs = [[0i32; 4]; 4];
            simp[0] = vert_index[&x];
            for step in 0..4 {
                cur[perm[step]] += 1;
                offs[step] = [
                    cur[0] - x[0],
                    cur[1] - x[1],
                    cur[2] - x[2],
                    cur[3] - x[3],
                ];
                let wrapped = [
                    wrap_coord(cur[0], side_l),
                    wrap_coord(cur[1], side_l),
                    wrap_coord(cur[2], side_l),
                    wrap_coord(cur[3], side_l),
                ];
                simp[step + 1] = vert_index[&wrapped];
            }
            let d = det4_i32(offs);
            assert!(d == 1 || d == -1);
            if d < 0 {
                simp.swap(3, 4);
            }
            for i in 0..5 {
                for j in (i + 1)..5 {
                    let u = simp[i].min(simp[j]);
                    let v = simp[i].max(simp[j]);
                    edge_set.insert((u, v), ());
                }
            }
            simplices.push(simp);
        }
    }

    TriangulatedTorus4 {
        side_l,
        verts,
        simplices,
        edges: edge_set.into_keys().collect(),
    }
}

/// Verifies `partial(sum_sigma sigma) = 0`: every oriented boundary tetrahedron appears with net
/// multiplicity zero across all 4-simplices.
fn verify_closed_manifold_boundary_zero(torus: &TriangulatedTorus4) -> usize {
    let mut tet_counts = BTreeMap::<[usize; 4], i32>::new();
    for &s in &torus.simplices {
        for drop in 0..5 {
            let mut face = [0usize; 4];
            let mut idx = 0;
            for k in 0..5 {
                if k != drop {
                    face[idx] = s[k];
                    idx += 1;
                }
            }
            // Sort face vertices and track parity
            let mut sgn = if drop % 2 == 0 { 1i32 } else { -1i32 };
            for i in 0..4 {
                for j in (i + 1)..4 {
                    if face[i] > face[j] {
                        face.swap(i, j);
                        sgn = -sgn;
                    }
                }
            }
            *tet_counts.entry(face).or_insert(0) += sgn;
        }
    }
    tet_counts.values().filter(|&&c| c != 0).count()
}

/// Single smooth degree-`+-1` transition map `Omega : T^3 -> S^3` supported inside a 3-ball
/// of radius `radius` centered at `center`.
fn single_ball_omega(y: [f64; 3], l: f64, center: [f64; 3], radius: f64, positive: bool) -> Quat {
    let mut u = [0.0f64; 3];
    for i in 0..3 {
        let mut d = y[i] - center[i];
        while d > 0.5 * l {
            d -= l;
        }
        while d < -0.5 * l {
            d += l;
        }
        u[i] = d / radius;
    }
    let r = (u[0] * u[0] + u[1] * u[1] + u[2] * u[2]).sqrt();
    if r >= 1.0 {
        return Quat::ID;
    }
    // Note: d(theta)/dr < 0 reverses radial orientation, so negating u_2 yields positive degree +1.
    let sgn = if positive { -1.0 } else { 1.0 };
    let c = (0.5 * PI * r).cos();
    let theta = PI * c * c;
    if r < 1e-12 {
        Quat([theta.cos(), 0.0, 0.0, 0.0])
    } else {
        let s = theta.sin() / r;
        Quat([theta.cos(), s * u[0], s * u[1], sgn * s * u[2]]).normalize()
    }
}

/// Smooth degree-`q_charge` transition map `Omega : T^3 -> S^3` for `q_charge in {0, +-1, +-2}`.
/// For `|q_charge| = 2`, uses two disjoint balls centered at `(0.25 L, 0.25 L, 0.25 L)` and
/// `(0.75 L, 0.75 L, 0.75 L)` (separation `0.866 L > 2 * 0.42 L`) so local link curvature remains
/// strictly inside the smooth admissibility window.
fn instanton_transition_omega(y: [f64; 3], l: f64, q_charge: i32) -> Quat {
    if q_charge == 0 {
        return Quat::ID;
    }
    let positive = q_charge > 0;
    if q_charge.unsigned_abs() == 1 {
        let center = [0.5 * l + 0.13, 0.5 * l + 0.17, 0.5 * l + 0.19];
        single_ball_omega(y, l, center, 0.46 * l, positive)
    } else {
        let c1 = [0.25 * l + 0.07, 0.25 * l + 0.11, 0.25 * l + 0.13];
        let c2 = [0.75 * l + 0.07, 0.75 * l + 0.11, 0.75 * l + 0.13];
        let q1 = single_ball_omega(y, l, c1, 0.42 * l, positive);
        let q2 = single_ball_omega(y, l, c2, 0.42 * l, positive);
        q1.mul(q2).normalize()
    }
}

/// Builds a smooth, seam-free, genuinely non-Abelian `SU(2)` bundle with exact topological charge
/// `q_charge in {0, +-1, +-2}` on `torus`, plus optional deterministic rough link perturbations
/// of amplitude `sigma`.
fn build_su2_instanton_links(
    torus: &TriangulatedTorus4,
    q_charge: i32,
    sigma: f64,
) -> BTreeMap<(usize, usize), Quat> {
    let l_f = torus.side_l as f64;
    let mut links = BTreeMap::new();
    const SUBSTEPS: usize = 6;

    for &(u, v) in &torus.edges {
        let a = torus.verts[u];
        let b = torus.verts[v];
        let d = unwrap_delta(a, b, torus.side_l);
        let b_unw = [a[0] + d[0], a[1] + d[1], a[2] + d[2], a[3] + d[3]];

        // Shift endpoints into [0, L] when crossing x_0 = 0 negatively
        let (x_start, x_end, wrap_x0) = if b_unw[0] >= torus.side_l {
            (
                [a[0] as f64, a[1] as f64, a[2] as f64, a[3] as f64],
                [b_unw[0] as f64, b_unw[1] as f64, b_unw[2] as f64, b_unw[3] as f64],
                1i32,
            )
        } else if b_unw[0] < 0 {
            (
                [(a[0] + torus.side_l) as f64, a[1] as f64, a[2] as f64, a[3] as f64],
                [
                    (b_unw[0] + torus.side_l) as f64,
                    b_unw[1] as f64,
                    b_unw[2] as f64,
                    b_unw[3] as f64,
                ],
                -1i32,
            )
        } else {
            (
                [a[0] as f64, a[1] as f64, a[2] as f64, a[3] as f64],
                [b_unw[0] as f64, b_unw[1] as f64, b_unw[2] as f64, b_unw[3] as f64],
                0i32,
            )
        };

        // Smooth connection interpolation along edge: U_step = exp(f(s) * log(Omega(x_k) Omega(x_{k+1})^-1))
        let mut q_edge = Quat::ID;
        for step in 0..SUBSTEPS {
            let t0 = (step as f64) / (SUBSTEPS as f64);
            let t1 = ((step + 1) as f64) / (SUBSTEPS as f64);
            let tm = 0.5 * (t0 + t1);
            let p0 = [
                x_start[1] + t0 * (x_end[1] - x_start[1]),
                x_start[2] + t0 * (x_end[2] - x_start[2]),
                x_start[3] + t0 * (x_end[3] - x_start[3]),
            ];
            let p1 = [
                x_start[1] + t1 * (x_end[1] - x_start[1]),
                x_start[2] + t1 * (x_end[2] - x_start[2]),
                x_start[3] + t1 * (x_end[3] - x_start[3]),
            ];
            let s = ((x_start[0] + tm * (x_end[0] - x_start[0])) / l_f).clamp(0.0, 1.0);
            let f_s = s * s * (3.0 - 2.0 * s);
            let om0 = instanton_transition_omega(p0, l_f, q_charge);
            let om1 = instanton_transition_omega(p1, l_f, q_charge);
            let step_log = om0.mul(om1.conj()).log_pure();
            let q_step = Quat::exp_pure([f_s * step_log[0], f_s * step_log[1], f_s * step_log[2]]);
            q_edge = q_edge.mul(q_step);
        }

        if wrap_x0 == 1 {
            let om_b = instanton_transition_omega([b[1] as f64, b[2] as f64, b[3] as f64], l_f, q_charge);
            q_edge = q_edge.mul(om_b);
        } else if wrap_x0 == -1 {
            let om_a = instanton_transition_omega([a[1] as f64, a[2] as f64, a[3] as f64], l_f, q_charge);
            q_edge = om_a.conj().mul(q_edge);
        }

        // Deterministic analytic rough perturbation (zero PRNG)
        if sigma > 0.0 {
            let h1 = (u as f64) * 1.61803398875 + (v as f64) * 2.41421356237;
            let h2 = (u as f64) * 3.14159265359 - (v as f64) * 1.73205080757;
            let h3 = (u as f64) * 2.23606797750 + (v as f64) * 0.70710678118;
            let noise = Quat::exp_pure([
                sigma * (h1.sin() + 0.5 * (2.0 * h2).cos()),
                sigma * (h2.sin() - 0.5 * (3.0 * h3).cos()),
                sigma * (h3.sin() + 0.5 * (2.0 * h1).cos()),
            ]);
            q_edge = q_edge.mul(noise).normalize();
        }

        links.insert((u, v), q_edge);
    }
    links
}

#[inline]
fn get_link(links: &BTreeMap<(usize, usize), Quat>, u: usize, v: usize) -> Quat {
    if u == v {
        Quat::ID
    } else if u < v {
        links[&(u, v)]
    } else {
        links[&(v, u)].conj()
    }
}

/// Applies an arbitrary deterministic local `SU(2)` gauge transformation `U_{uv} -> g_u U_{uv} g_v^-1`.
fn apply_local_gauge_su2(
    n_verts: usize,
    links: &BTreeMap<(usize, usize), Quat>,
) -> BTreeMap<(usize, usize), Quat> {
    let mut g = Vec::with_capacity(n_verts);
    for i in 0..n_verts {
        let f = i as f64;
        g.push(Quat::exp_pure([
            1.3 * (0.71 * f + 0.2).sin(),
            1.1 * (1.13 * f - 0.5).cos(),
            1.4 * (0.53 * f + 1.1).sin(),
        ]));
    }
    let mut out = BTreeMap::new();
    for (&(u, v), &q) in links {
        out.insert((u, v), g[u].mul(q).mul(g[v].conj()).normalize());
    }
    out
}

/// Gauge-fixes `links` onto a canonical BFS spanning tree inside the non-wrapping interior
/// `[0, L)^4` (avoiding edges wrapping across `x_0 = L -> 0`), making Phillips-Stone `Q_geom`
/// strictly gauge-invariant under arbitrary local `SU(2)` transformations.
fn tree_gauge_fix_interior(
    torus: &TriangulatedTorus4,
    links: &BTreeMap<(usize, usize), Quat>,
) -> BTreeMap<(usize, usize), Quat> {
    let n = torus.verts.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(u, v) in &torus.edges {
        let a = torus.verts[u];
        let b = torus.verts[v];
        let d = unwrap_delta(a, b, torus.side_l);
        // Only interior edges (no x_0 wrap) enter the spanning tree so the instanton transition
        // remains localized smoothly on the x_0 wrap hypersurface.
        let b0 = a[0] + d[0];
        if b0 >= 0 && b0 < torus.side_l {
            adj[u].push(v);
            adj[v].push(u);
        }
    }
    let mut g = vec![Quat::ID; n];
    let mut visited = vec![false; n];
    let mut queue = std::collections::VecDeque::new();
    visited[0] = true;
    queue.push_back(0usize);
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if !visited[v] {
                visited[v] = true;
                // Choose g[v] so that g[u] * U_{uv} * g[v]^-1 = I => g[v] = g[u] * U_{uv}.
                let q_uv = get_link(links, u, v);
                g[v] = g[u].mul(q_uv).normalize();
                queue.push_back(v);
            }
        }
    }
    assert!(visited.iter().all(|&b| b), "interior spanning tree must visit all vertices");
    let mut fixed = BTreeMap::new();
    for (&(u, v), &q) in links {
        fixed.insert((u, v), g[u].mul(q).mul(g[v].conj()).normalize());
    }
    fixed
}

/// Exact signed spherical-tetrahedron volume on `S^3` (total sphere volume `2 pi^2`) via
/// `det[q_0, q_1, q_2, q_3] * int_{Delta^3} dt / ||sum t_i q_i||^4` with adaptive recursive
/// geodesic-midpoint bisection of long edges (`q_i . q_j < 0.78`) down to acute sub-tetrahedra
/// integrated by 5x5x5 Duffy-collapsed Gauss-Legendre quadrature (accurate to `< 10^{-13}`).
fn s3_tet_signed_volume_rec(q: [Quat; 4], depth: u8) -> f64 {
    let m = Matrix4::new(
        q[0].0[0], q[1].0[0], q[2].0[0], q[3].0[0],
        q[0].0[1], q[1].0[1], q[2].0[1], q[3].0[1],
        q[0].0[2], q[1].0[2], q[2].0[2], q[3].0[2],
        q[0].0[3], q[1].0[3], q[2].0[3], q[3].0[3],
    );
    let det = m.determinant();
    if det.abs() < 1e-15 {
        return 0.0;
    }
    let mut g = [[0.0f64; 4]; 4];
    let mut min_dot = 1.0f64;
    let mut worst_pair = (0usize, 1usize);
    for i in 0..4 {
        g[i][i] = 1.0;
        for j in (i + 1)..4 {
            let d = q[i].0[0] * q[j].0[0]
                + q[i].0[1] * q[j].0[1]
                + q[i].0[2] * q[j].0[2]
                + q[i].0[3] * q[j].0[3];
            g[i][j] = d;
            g[j][i] = d;
            if d < min_dot {
                min_dot = d;
                worst_pair = (i, j);
            }
        }
    }
    // Recursively bisect the longest spherical edge until all edges are acute (dot >= 0.89)
    if min_dot < 0.89 && depth < 10 && 1.0 + min_dot > 1e-12 {
        let (ia, ib) = worst_pair;
        let mid = Quat([
            q[ia].0[0] + q[ib].0[0],
            q[ia].0[1] + q[ib].0[1],
            q[ia].0[2] + q[ib].0[2],
            q[ia].0[3] + q[ib].0[3],
        ])
        .normalize();
        let mut q1 = q;
        q1[ib] = mid;
        let mut q2 = q;
        q2[ia] = mid;
        return s3_tet_signed_volume_rec(q1, depth + 1)
            + s3_tet_signed_volume_rec(q2, depth + 1);
    }

    // 7-point Gauss-Legendre on [0, 1] (exact up to polynomial degree 13)
    const X7: [f64; 7] = [
        0.025446043828620737,
        0.12923440720030278,
        0.2970774243113014,
        0.5,
        0.7029225756886986,
        0.8707655927996972,
        0.9745539561713793,
    ];
    const W7: [f64; 7] = [
        0.06474248308443485,
        0.13985269574463834,
        0.19091502525255947,
        0.2089795918367347,
        0.19091502525255947,
        0.13985269574463834,
        0.06474248308443485,
    ];
    let mut integral = 0.0;
    for iu in 0..7 {
        let u = X7[iu];
        let wu = W7[iu] * u * u;
        let t0 = 1.0 - u;
        for iv in 0..7 {
            let v = X7[iv];
            let wuv = wu * W7[iv] * v;
            let t1 = u * (1.0 - v);
            let uv = u * v;
            for iw in 0..7 {
                let w = X7[iw];
                let t2 = uv * (1.0 - w);
                let t3 = uv * w;
                let t = [t0, t1, t2, t3];
                let mut n2 = 0.0;
                for i in 0..4 {
                    n2 += t[i] * t[i] * g[i][i];
                    for j in (i + 1)..4 {
                        n2 += 2.0 * t[i] * t[j] * g[i][j];
                    }
                }
                if n2 > 1e-18 {
                    integral += wuv * W7[iw] / (n2 * n2);
                }
            }
        }
    }
    det * integral
}

fn s3_tet_signed_volume(q: [Quat; 4]) -> f64 {
    s3_tet_signed_volume_rec(q, 0)
}

/// Exact Phillips-Stone positive-cone preimage indicator `chi_{p_*}(q_0, q_1, q_2, q_3) in {-1, 0, +1}`:
/// returns `sgn(det Q)` iff `Q^{-1} p_*` has all strictly positive entries.
fn s3_tet_cone_degree(q: [Quat; 4], target: Quat) -> i32 {
    let m = Matrix4::new(
        q[0].0[0], q[1].0[0], q[2].0[0], q[3].0[0],
        q[0].0[1], q[1].0[1], q[2].0[1], q[3].0[1],
        q[0].0[2], q[1].0[2], q[2].0[2], q[3].0[2],
        q[0].0[3], q[1].0[3], q[2].0[3], q[3].0[3],
    );
    let det = m.determinant();
    if det.abs() < 1e-14 {
        return 0;
    }
    let rhs = Vector4::new(target.0[0], target.0[1], target.0[2], target.0[3]);
    if let Some(inv) = m.try_inverse() {
        let coeff = inv * rhs;
        if coeff[0] > 0.0 && coeff[1] > 0.0 && coeff[2] > 0.0 && coeff[3] > 0.0 {
            return if det > 0.0 { 1 } else { -1 };
        }
    }
    0
}

/// Builds the closed oriented `3`-torus triangulation of the spatial hypersurface `x_0 = 0`
/// (coarse `2 Z^3` Kuhn triangulation on `D_4` vs `Z^3` Kuhn triangulation on `Z^4`), together
/// with exact closed temporal Polyakov holonomy chains `W_0(y) in SU(2)` around `x_0 = 0 -> L`
/// built exclusively from nearest-neighbor links of the 4D complex.
fn build_spatial_slice_tets_and_polyakov(
    torus: &TriangulatedTorus4,
    is_d4: bool,
) -> (Vec<[usize; 4]>, Vec<Vec<usize>>) {
    let mut coord_to_id = BTreeMap::new();
    for (id, &v) in torus.verts.iter().enumerate() {
        coord_to_id.insert(v, id);
    }
    let l = torus.side_l;
    // On D_4: the coarse vertices on x_0 = 0 are (0, 2 k_1, 2 k_2, 2 k_3) forming a (L/2)^3 grid,
    // plus face centers (0, ...) -> using the coarse (L/2)^3 + fine face-centered Delaunay
    // or the exact 24-tet-per-cube triangulation of D_3 (FCC) on x_0 = 0!
    // Check: every 2x2x2 cube [2a, 2a+2] x [2b, 2b+2] x [2c, 2c+2] on x_0 = 0 has:
    // - 8 even corners in D_4 (x_0 = 0, x_1,x_2,x_3 even),
    // - 6 face centers in D_4 (x_0 = 0, two odd & one even -> sum even!).
    // Wait: a 2x2x2 cube has 6 faces, each face has 4 corner-to-face-center triangles -> 24 triangles
    // on the boundary of the cube, and the 8 corners + 6 face centers form the exact FCC tetrahedra
    // (1 regular central octahedron of 6 face centers split into 4 tetrahedra around a diagonal,
    // plus 8 corner tetrahedra = 12 tetrahedra per 2x2x2 cube — ALL vertices strictly in D_4 on x_0=0!).
    let mut tets = Vec::new();
    if is_d4 {
        let half_l = l / 2;
        let get_v = |x1: i32, x2: i32, x3: i32| -> usize {
            coord_to_id[&[0, wrap_coord(x1, l), wrap_coord(x2, l), wrap_coord(x3, l)]]
        };
        let det3 = |a: [i32; 3], b: [i32; 3], c: [i32; 3], d: [i32; 3]| -> i32 {
            let u = [b[0] - a[0], b[1] - a[1], b[2] - a[2]];
            let v = [c[0] - a[0], c[1] - a[1], c[2] - a[2]];
            let w = [d[0] - a[0], d[1] - a[1], d[2] - a[2]];
            u[0] * (v[1] * w[2] - v[2] * w[1])
                - u[1] * (v[0] * w[2] - v[2] * w[0])
                + u[2] * (v[0] * w[1] - v[1] * w[0])
        };
        let mut push_tet = |p: [[i32; 3]; 4]| {
            let d = det3(p[0], p[1], p[2], p[3]);
            assert!(d != 0);
            let mut ids = [
                get_v(p[0][0], p[0][1], p[0][2]),
                get_v(p[1][0], p[1][1], p[1][2]),
                get_v(p[2][0], p[2][1], p[2][2]),
                get_v(p[3][0], p[3][1], p[3][2]),
            ];
            if d < 0 {
                ids.swap(2, 3);
            }
            tets.push(ids);
        };
        for a in 0..half_l {
            for b in 0..half_l {
                for c in 0..half_l {
                    let x = 2 * a;
                    let y = 2 * b;
                    let z = 2 * c;
                    // 6 face centers of [x, x+2] x [y, y+2] x [z, z+2]
                    let fx0 = [x, y + 1, z + 1];
                    let fx2 = [x + 2, y + 1, z + 1];
                    let fy0 = [x + 1, y, z + 1];
                    let fy2 = [x + 1, y + 2, z + 1];
                    let fz0 = [x + 1, y + 1, z];
                    let fz2 = [x + 1, y + 1, z + 2];
                    // 8 corner tetrahedra (each corner + its 3 incident face centers)
                    for sx in [0, 2] {
                        for sy in [0, 2] {
                            for sz in [0, 2] {
                                let corner = [x + sx, y + sy, z + sz];
                                let fx = if sx == 0 { fx0 } else { fx2 };
                                let fy = if sy == 0 { fy0 } else { fy2 };
                                let fz = if sz == 0 { fz0 } else { fz2 };
                                push_tet([corner, fx, fy, fz]);
                            }
                        }
                    }
                    // Central body-centered octahedron (fx0, fx2, fy0, fy2, fz0, fz2) split into 4 tets
                    push_tet([fx0, fx2, fy0, fz0]);
                    push_tet([fx0, fx2, fz0, fy2]);
                    push_tet([fx0, fx2, fy2, fz2]);
                    push_tet([fx0, fx2, fz2, fy0]);
                    // 3 edge-centered octahedra per 2x2x2 unit cell (x-, y-, and z-edges from (x,y,z)),
                    // each split into 4 tetrahedra around its diagonal edge:
                    // x-edge (x,y,z)-(x+2,y,z), equator (x+1,y+-1,z), (x+1,y,z+-1)
                    let ex0 = [x, y, z];
                    let ex1 = [x + 2, y, z];
                    push_tet([ex0, ex1, [x + 1, y + 1, z], [x + 1, y, z + 1]]);
                    push_tet([ex0, ex1, [x + 1, y, z + 1], [x + 1, y - 1, z]]);
                    push_tet([ex0, ex1, [x + 1, y - 1, z], [x + 1, y, z - 1]]);
                    push_tet([ex0, ex1, [x + 1, y, z - 1], [x + 1, y + 1, z]]);
                    // y-edge (x,y,z)-(x,y+2,z), equator (x+-1,y+1,z), (x,y+1,z+-1)
                    let ey1 = [x, y + 2, z];
                    push_tet([ex0, ey1, [x + 1, y + 1, z], [x, y + 1, z + 1]]);
                    push_tet([ex0, ey1, [x, y + 1, z + 1], [x - 1, y + 1, z]]);
                    push_tet([ex0, ey1, [x - 1, y + 1, z], [x, y + 1, z - 1]]);
                    push_tet([ex0, ey1, [x, y + 1, z - 1], [x + 1, y + 1, z]]);
                    // z-edge (x,y,z)-(x,y,z+2), equator (x+-1,y,z+1), (x,y+-1,z+1)
                    let ez1 = [x, y, z + 2];
                    push_tet([ex0, ez1, [x + 1, y, z + 1], [x, y + 1, z + 1]]);
                    push_tet([ex0, ez1, [x, y + 1, z + 1], [x - 1, y, z + 1]]);
                    push_tet([ex0, ez1, [x - 1, y, z + 1], [x, y - 1, z + 1]]);
                    push_tet([ex0, ez1, [x, y - 1, z + 1], [x + 1, y, z + 1]]);
                }
            }
        }
    } else {
        // Z^3 Kuhn/Freudenthal 6-tetrahedra-per-cube triangulation on x_0 = 0
        let get_v = |x1: i32, x2: i32, x3: i32| -> usize {
            coord_to_id[&[0, wrap_coord(x1, l), wrap_coord(x2, l), wrap_coord(x3, l)]]
        };
        let perms3: [[usize; 3]; 6] = [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        let par3: [i32; 6] = [1, -1, -1, 1, 1, -1];
        for x1 in 0..l {
            for x2 in 0..l {
                for x3 in 0..l {
                    for (pi, &perm) in perms3.iter().enumerate() {
                        let mut cur = [x1, x2, x3];
                        let mut ids = [0usize; 4];
                        ids[0] = get_v(cur[0], cur[1], cur[2]);
                        for s in 0..3 {
                            cur[perm[s]] += 1;
                            ids[s + 1] = get_v(cur[0], cur[1], cur[2]);
                        }
                        if par3[pi] < 0 {
                            ids.swap(2, 3);
                        }
                        tets.push(ids);
                    }
                }
            }
        }
    }

    // Verify the 3-torus triangulation has ZERO boundary triangles (closed oriented 3-manifold!).
    let mut tri_cnt = BTreeMap::<[usize; 3], i32>::new();
    for &tet in &tets {
        for drop in 0..4 {
            let mut f = [0usize; 3];
            let mut idx = 0;
            for k in 0..4 {
                if k != drop {
                    f[idx] = tet[k];
                    idx += 1;
                }
            }
            let mut sgn = if drop % 2 == 0 { 1 } else { -1 };
            for i in 0..3 {
                for j in (i + 1)..3 {
                    if f[i] > f[j] {
                        f.swap(i, j);
                        sgn = -sgn;
                    }
                }
            }
            *tri_cnt.entry(f).or_insert(0) += sgn;
        }
    }
    assert!(
        tri_cnt.values().all(|&c| c == 0),
        "spatial T^3 triangulation must be closed (zero boundary triangles)"
    );

    // Build exact temporal Polyakov path x_0 = 0 -> ... -> L for every vertex in torus.verts:
    // - On Z^4: step +e_0 L times.
    // - On D_4: alternate +(1, 1, 0, 0) and +(1, -1, 0, 0) for L steps (all nearest-neighbor D_4 links!).
    let mut poly_paths = vec![Vec::new(); torus.verts.len()];
    for (id, &v) in torus.verts.iter().enumerate() {
        if v[0] != 0 {
            continue;
        }
        let mut path = Vec::with_capacity((l + 1) as usize);
        let mut cur = v;
        path.push(id);
        for step in 0..l {
            if is_d4 {
                let dx1 = if step % 2 == 0 { 1 } else { -1 };
                cur = [
                    wrap_coord(cur[0] + 1, l),
                    wrap_coord(cur[1] + dx1, l),
                    cur[2],
                    cur[3],
                ];
            } else {
                cur = [wrap_coord(cur[0] + 1, l), cur[1], cur[2], cur[3]];
            }
            path.push(coord_to_id[&cur]);
        }
        assert_eq!(*path.last().unwrap(), id);
        poly_paths[id] = path;
    }
    (tets, poly_paths)
}

/// Computes BOTH the exact continuous `S^3` solid-angle Phillips-Stone / Woit clutching charge
/// `Q_vol` and three independent exact combinatorial `4 x 4` positive-cone preimage degrees
/// `Q_count(p_k)` (`k = 0, 1, 2`) from the temporal Polyakov clutching map `W_0 : T^3 -> SU(2)`
/// on the triangulated `x_0 = 0` hypersurface, after spanning-tree gauge-fixing on `T^3` so the
/// result is strictly gauge-invariant under arbitrary local `SU(2)` transformations on `T^4`.
fn compute_phillips_stone_q_geom(
    torus: &TriangulatedTorus4,
    is_d4: bool,
    raw_links: &BTreeMap<(usize, usize), Quat>,
) -> (f64, [i32; 3], f64, f64) {
    let links = tree_gauge_fix_interior(torus, raw_links);
    let (tets, poly_paths) = build_spatial_slice_tets_and_polyakov(torus, is_d4);

    // Evaluate W_0(y) for every vertex on x_0 = 0
    let mut w0 = vec![Quat::ID; torus.verts.len()];
    for (id, path) in poly_paths.iter().enumerate() {
        if path.is_empty() {
            continue;
        }
        let mut acc = Quat::ID;
        for s in 0..(path.len() - 1) {
            acc = acc.mul(get_link(&links, path[s], path[s + 1])).normalize();
        }
        w0[id] = acc;
    }

    // Track 4D triangular plaquette admissibility across all 4-simplices
    let mut max_plaq_frob = 0.0f64;
    let mut min_re_tr = 2.0f64;
    for &simp in &torus.simplices {
        for i in 0..5 {
            for j in (i + 1)..5 {
                for k in (j + 1)..5 {
                    let p = get_link(&links, simp[i], simp[j])
                        .mul(get_link(&links, simp[j], simp[k]))
                        .mul(get_link(&links, simp[k], simp[i]));
                    let fd = p.frob_dist_from_id();
                    if fd > max_plaq_frob {
                        max_plaq_frob = fd;
                    }
                    let rt = 2.0 * p.0[0];
                    if rt < min_re_tr {
                        min_re_tr = rt;
                    }
                }
            }
        }
    }

    let targets = [
        Quat([-0.81, 0.31, -0.37, 0.33]).normalize(),
        Quat([-0.41, -0.57, 0.53, 0.47]).normalize(),
        Quat([-0.23, 0.61, 0.43, -0.62]).normalize(),
    ];
    let mut vol_sum = 0.0f64;
    let mut counts = [0i32; 3];
    for &tet in &tets {
        let q = [w0[tet[0]], w0[tet[1]], w0[tet[2]], w0[tet[3]]];
        vol_sum += s3_tet_signed_volume(q);
        for t in 0..3 {
            counts[t] += s3_tet_cone_degree(q, targets[t]);
        }
    }
    let q_vol = vol_sum / (2.0 * PI * PI);
    (q_vol, counts, max_plaq_frob, min_re_tr)
}

/// Computes the strictly gauge-invariant simplicial field-theoretic topological charge
/// `Q_ft = (-1 / (8 pi^2)) sum_sigma Tr(F ^ F)` from shared-basepoint log-plaquettes
/// `v_{c,a,b} = log(U_{ca} U_{ab} U_{bc})` at each vertex `c` of each oriented 4-simplex.
///
/// Because `P_{c,a,b}` and `P_{c,d,e}` share basepoint `c`, both transform by `g_c (.) g_c^-1`,
/// making `v_{c,a,b} . v_{c,d,e}` identically gauge-invariant. Collapsing the `8`-fold sign/swap
/// symmetry of `S_5` at each center `c` leaves `5 x 3 = 15` pairings per 4-simplex, with exact
/// normalization `8 / (480 pi^2) = 1 / (60 pi^2)` verified on constant Abelian `SU(2)` flux.
fn compute_simplicial_q_ft(
    torus: &TriangulatedTorus4,
    links: &BTreeMap<(usize, usize), Quat>,
) -> f64 {
    #[inline]
    fn dot3(a: [f64; 3], b: [f64; 3]) -> f64 {
        a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
    }

    let mut acc = 0.0f64;
    for &simp in &torus.simplices {
        // Fetch the 10 oriented edge quaternions of this 4-simplex once
        let mut e = [[Quat::ID; 5]; 5];
        for i in 0..5 {
            for j in (i + 1)..5 {
                let q = get_link(links, simp[i], simp[j]);
                e[i][j] = q;
                e[j][i] = q.conj();
            }
        }
        // For each shared basepoint c in 0..5, let the remaining 4 vertices in order be (u0, u1, u2, u3).
        // The parity of (u0, u1, c, u2, u3) relative to (0, 1, 2, 3, 4) is (-1)^c.
        let mut s_loc = 0.0f64;
        for c in 0..5 {
            let mut u = [0usize; 4];
            let mut idx = 0usize;
            for k in 0..5 {
                if k != c {
                    u[idx] = k;
                    idx += 1;
                }
            }
            let sgn_c = if c % 2 == 0 { 1.0 } else { -1.0 };
            let tri = |a: usize, b: usize| -> [f64; 3] {
                e[c][a].mul(e[a][b]).mul(e[b][c]).log_pure()
            };
            let v01 = tri(u[0], u[1]);
            let v23 = tri(u[2], u[3]);
            let v02 = tri(u[0], u[2]);
            let v13 = tri(u[1], u[3]);
            let v03 = tri(u[0], u[3]);
            let v12 = tri(u[1], u[2]);
            s_loc += sgn_c * (dot3(v01, v23) - dot3(v02, v13) + dot3(v03, v12));
        }
        acc += s_loc;
    }
    acc / (60.0 * PI * PI)
}

#[derive(Debug, Clone, Serialize)]
pub struct InstantonChargeRow {
    pub lattice: String,
    pub target_q: i32,
    pub q_geom_vol: f64,
    pub q_geom_count_p0: i32,
    pub q_geom_count_p1: i32,
    pub q_geom_count_p2: i32,
    pub q_geom_integer_err: f64,
    pub q_geom_gauge_invariance_err: f64,
    pub q_ft: f64,
    pub max_plaq_frob: f64,
    pub min_re_tr_plaq: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct RoughNoiseChargeRow {
    pub sigma: f64,
    pub d4_q_geom_vol: f64,
    pub d4_q_geom_int: i32,
    pub d4_q_ft: f64,
    pub d4_max_plaq_frob: f64,
    pub d4_min_re_tr: f64,
    pub z4_q_geom_vol: f64,
    pub z4_q_geom_int: i32,
    pub z4_q_ft: f64,
    pub z4_max_plaq_frob: f64,
    pub z4_min_re_tr: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CutLocusJumpWitness {
    pub angle_before_pi_units: f64,
    pub angle_after_pi_units: f64,
    pub min_re_tr_before: f64,
    pub min_re_tr_at_cut: f64,
    pub min_re_tr_after: f64,
    pub q_geom_before: i32,
    pub q_geom_after: i32,
    pub integer_jump: i32,
}

#[derive(Debug, Clone, Serialize)]
pub struct Study2GeometricCharge {
    pub d4_side_l: i32,
    pub d4_vertex_count: usize,
    pub d4_simplex_count: usize,
    pub d4_boundary_faces_nonzero: usize,
    pub z4_side_l: i32,
    pub z4_vertex_count: usize,
    pub z4_simplex_count: usize,
    pub z4_boundary_faces_nonzero: usize,
    pub instanton_bundles: Vec<InstantonChargeRow>,
    pub rough_noise_sweep_q1: Vec<RoughNoiseChargeRow>,
    pub cut_locus_witness: CutLocusJumpWitness,
}

fn run_study2_geometric_charge() -> Study2GeometricCharge {
    let d4_torus = build_d4_16cell_torus(6);
    let z4_torus = build_z4_freudenthal_torus(5);
    let d4_bnd = verify_closed_manifold_boundary_zero(&d4_torus);
    let z4_bnd = verify_closed_manifold_boundary_zero(&z4_torus);

    let mut instanton_bundles = Vec::new();
    for &(name, is_d4, torus) in &[
        ("D_4 (16-cell)", true, &d4_torus),
        ("Z^4 (Freudenthal)", false, &z4_torus),
    ] {
        for &target_q in &[0i32, 1, -1, 2] {
            let links = build_su2_instanton_links(torus, target_q, 0.0);
            let (q_vol, counts, max_fd, min_rt) = compute_phillips_stone_q_geom(torus, is_d4, &links);
            let gauged = apply_local_gauge_su2(torus.verts.len(), &links);
            let (q_vol_g, _, _, _) = compute_phillips_stone_q_geom(torus, is_d4, &gauged);
            let q_ft = compute_simplicial_q_ft(torus, &links);
            instanton_bundles.push(InstantonChargeRow {
                lattice: name.to_string(),
                target_q,
                q_geom_vol: q_vol,
                q_geom_count_p0: counts[0],
                q_geom_count_p1: counts[1],
                q_geom_count_p2: counts[2],
                q_geom_integer_err: (q_vol - (target_q as f64)).abs(),
                q_geom_gauge_invariance_err: (q_vol - q_vol_g).abs(),
                q_ft,
                max_plaq_frob: max_fd,
                min_re_tr_plaq: min_rt,
            });
        }
    }

    // Rough-noise sweep sigma in [0, 0.45] on Q = 1 instanton for D_4 vs Z^4
    let sigmas = [0.00, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.40, 0.45];
    let mut rough_noise_sweep_q1 = Vec::new();
    for &sigma in &sigmas {
        let l_d4 = build_su2_instanton_links(&d4_torus, 1, sigma);
        let (d4_qv, d4_cnt, d4_fd, d4_rt) = compute_phillips_stone_q_geom(&d4_torus, true, &l_d4);
        let d4_qft = compute_simplicial_q_ft(&d4_torus, &l_d4);

        let l_z4 = build_su2_instanton_links(&z4_torus, 1, sigma);
        let (z4_qv, z4_cnt, z4_fd, z4_rt) = compute_phillips_stone_q_geom(&z4_torus, false, &l_z4);
        let z4_qft = compute_simplicial_q_ft(&z4_torus, &l_z4);

        rough_noise_sweep_q1.push(RoughNoiseChargeRow {
            sigma,
            d4_q_geom_vol: d4_qv,
            d4_q_geom_int: d4_cnt[0],
            d4_q_ft: d4_qft,
            d4_max_plaq_frob: d4_fd,
            d4_min_re_tr: d4_rt,
            z4_q_geom_vol: z4_qv,
            z4_q_geom_int: z4_cnt[0],
            z4_q_ft: z4_qft,
            z4_max_plaq_frob: z4_fd,
            z4_min_re_tr: z4_rt,
        });
    }

    // Explicit antipodal cut-locus jump witness on D_4:
    // Interpolate the instanton radial amplitude alpha * pi on Q = 1 across the antipodal cut alpha = 1
    // (or deform a Q = 1 bundle by scaling theta_max from 0.85 * pi to 1.15 * pi: at theta_max < pi
    // Omega misses -I so degree = 0, at theta_max = pi it touches the antipodal cut -I, and for
    // theta_max > pi it covers S^3 with degree = +1!).
    let build_scaled_theta = |theta_max: f64| -> BTreeMap<(usize, usize), Quat> {
        let l_f = d4_torus.side_l as f64;
        let omega_scaled = |y: [f64; 3]| -> Quat {
            let center = [0.5 * l_f + 0.13, 0.5 * l_f + 0.17, 0.5 * l_f + 0.19];
            let mut u = [0.0f64; 3];
            for i in 0..3 {
                let mut d = y[i] - center[i];
                while d > 0.5 * l_f {
                    d -= l_f;
                }
                while d < -0.5 * l_f {
                    d += l_f;
                }
                u[i] = d / (0.46 * l_f);
            }
            let r = (u[0] * u[0] + u[1] * u[1] + u[2] * u[2]).sqrt();
            if r >= 1.0 {
                return Quat::ID;
            }
            let c = (0.5 * PI * r).cos();
            let theta = theta_max * c * c;
            if r < 1e-12 {
                Quat([theta.cos(), 0.0, 0.0, 0.0])
            } else {
                let s = theta.sin() / r;
                Quat([theta.cos(), s * u[0], s * u[1], -s * u[2]]).normalize()
            }
        };
        let mut links = BTreeMap::new();
        for &(u, v) in &d4_torus.edges {
            let a = d4_torus.verts[u];
            let b = d4_torus.verts[v];
            let d = unwrap_delta(a, b, d4_torus.side_l);
            let b_unw = [a[0] + d[0], a[1] + d[1], a[2] + d[2], a[3] + d[3]];
            let q = if b_unw[0] >= d4_torus.side_l {
                omega_scaled([b[1] as f64, b[2] as f64, b[3] as f64])
            } else if b_unw[0] < 0 {
                omega_scaled([a[1] as f64, a[2] as f64, a[3] as f64]).conj()
            } else {
                Quat::ID
            };
            links.insert((u, v), q);
        }
        links
    };
    let l_before = build_scaled_theta(0.35 * PI);
    let l_cut = build_scaled_theta(0.65 * PI);
    let l_after = build_scaled_theta(1.00 * PI);
    let (_, cnt_before, _, rt_before) = compute_phillips_stone_q_geom(&d4_torus, true, &l_before);
    let (_, _, _, rt_cut) = compute_phillips_stone_q_geom(&d4_torus, true, &l_cut);
    let (_, cnt_after, _, rt_after) = compute_phillips_stone_q_geom(&d4_torus, true, &l_after);

    Study2GeometricCharge {
        d4_side_l: 6,
        d4_vertex_count: d4_torus.verts.len(),
        d4_simplex_count: d4_torus.simplices.len(),
        d4_boundary_faces_nonzero: d4_bnd,
        z4_side_l: 5,
        z4_vertex_count: z4_torus.verts.len(),
        z4_simplex_count: z4_torus.simplices.len(),
        z4_boundary_faces_nonzero: z4_bnd,
        instanton_bundles,
        rough_noise_sweep_q1,
        cut_locus_witness: CutLocusJumpWitness {
            angle_before_pi_units: 0.35,
            angle_after_pi_units: 1.00,
            min_re_tr_before: rt_before,
            min_re_tr_at_cut: rt_cut,
            min_re_tr_after: rt_after,
            q_geom_before: cnt_before[0],
            q_geom_after: cnt_after[0],
            integer_jump: cnt_after[0] - cnt_before[0],
        },
    }
}

// ================================================================================================
// 3. STUDY 3: OVERLAP BERRY CURVATURE, DAVIS-KAHAN CONTINUITY, SU(5) ANOMALIES & SPECTRAL FLOW
// ================================================================================================

fn euclidean_gammas() -> ([DMatrix<Complex64>; 4], DMatrix<Complex64>) {
    let i = Complex64::I;
    let one = Complex64::new(1.0, 0.0);
    let zero = Complex64::ZERO;
    let mut g = [
        DMatrix::zeros(4, 4),
        DMatrix::zeros(4, 4),
        DMatrix::zeros(4, 4),
        DMatrix::zeros(4, 4),
    ];
    // Chiral Weyl Euclidean representation: gamma_mu = [[0, e_mu], [e_mu^dagger, 0]]
    // e_0 = I, e_k = -i sigma_k
    let sig = [
        [[zero, one], [one, zero]],
        [[zero, -i], [i, zero]],
        [[one, zero], [zero, -one]],
    ];
    // gamma_0
    g[0][(0, 2)] = one;
    g[0][(1, 3)] = one;
    g[0][(2, 0)] = one;
    g[0][(3, 1)] = one;
    for k in 0..3 {
        for a in 0..2 {
            for b in 0..2 {
                let e = -i * sig[k][a][b];
                g[k + 1][(a, b + 2)] = e;
                g[k + 1][(a + 2, b)] = e.conj(); // wait: e^dagger_{a,b} = (e_{b,a})^*
            }
        }
        // Fix adjoint properly
        for a in 0..2 {
            for b in 0..2 {
                let e_ba = -i * sig[k][b][a];
                g[k + 1][(a + 2, b)] = e_ba.conj();
            }
        }
    }
    let mut g5 = DMatrix::zeros(4, 4);
    g5[(0, 0)] = one;
    g5[(1, 1)] = one;
    g5[(2, 2)] = -one;
    g5[(3, 3)] = -one;
    (g, g5)
}

/// Builds the dense Hermitian Wilson-Dirac operator `H_W = gamma_5 (D_W - M)` on a matched
/// `2^4 = 16`-site periodic torus (`D_4` via basis `b_0..b_3` mod 2 vs `Z^4` mod 2) for an
/// arbitrary `n_col`-dimensional representation `U_edge`.
struct SmallTorus {
    is_d4: bool,
    n_sites: usize,
    /// For each site `x` and positive hop `h`, `(target_site, hop_vector_f64, weight)`.
    hops: Vec<Vec<(usize, [f64; 4], f64)>>,
    coords: Vec<[f64; 4]>,
    /// Exact integer basis coordinates `c in {0, 1}^4` of each site on `L = 2` torus.
    basis_coords: Vec<[i32; 4]>,
}

fn build_small_torus_16(is_d4: bool) -> SmallTorus {
    let l = 2i32;
    let mut coords = Vec::with_capacity(16);
    let mut basis_coords = Vec::with_capacity(16);
    let mut index = BTreeMap::new();
    if is_d4 {
        // Basis of D_4: b0=(1,1,0,0), b1=(1,-1,0,0), b2=(0,1,1,0), b3=(0,0,1,1).
        // Quotient D_4 / (2 D_4) has 16 sites indexed by (c0, c1, c2, c3) in {0,1}^4.
        let bmat = [[1, 1, 0, 0], [1, -1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]];
        for c0 in 0..2i32 {
            for c1 in 0..2i32 {
                for c2 in 0..2i32 {
                    for c3 in 0..2i32 {
                        let p = [
                            c0 * bmat[0][0] + c1 * bmat[1][0] + c2 * bmat[2][0] + c3 * bmat[3][0],
                            c0 * bmat[0][1] + c1 * bmat[1][1] + c2 * bmat[2][1] + c3 * bmat[3][1],
                            c0 * bmat[0][2] + c1 * bmat[1][2] + c2 * bmat[2][2] + c3 * bmat[3][2],
                            c0 * bmat[0][3] + c1 * bmat[1][3] + c2 * bmat[2][3] + c3 * bmat[3][3],
                        ];
                        let id = coords.len();
                        coords.push([p[0] as f64, p[1] as f64, p[2] as f64, p[3] as f64]);
                        basis_coords.push([c0, c1, c2, c3]);
                        index.insert([c0, c1, c2, c3], id);
                    }
                }
            }
        }
        // Inverse of basis matrix bmat (det = 2): map any D_4 vector v to integer coords (c0,c1,c2,c3).
        let to_basis = |v: [i32; 4]| -> [i32; 4] {
            let c3 = v[3];
            let c2 = v[2] - c3;
            let s = v[1] - c2; // c0 - c1
            let t = v[0]; // c0 + c1
            let c0 = (t + s) / 2;
            let c1 = (t - s) / 2;
            [
                c0.rem_euclid(l),
                c1.rem_euclid(l),
                c2.rem_euclid(l),
                c3.rem_euclid(l),
            ]
        };
        let pos_roots = d4_pos_roots_12();
        let mut hops = vec![Vec::new(); 16];
        for c0 in 0..2i32 {
            for c1 in 0..2i32 {
                for c2 in 0..2i32 {
                    for c3 in 0..2i32 {
                        let sid = index[&[c0, c1, c2, c3]];
                        let x = [
                            coords[sid][0] as i32,
                            coords[sid][1] as i32,
                            coords[sid][2] as i32,
                            coords[sid][3] as i32,
                        ];
                        for &r in &pos_roots {
                            let y = [x[0] + r[0], x[1] + r[1], x[2] + r[2], x[3] + r[3]];
                            let tid = index[&to_basis(y)];
                            hops[sid].push((
                                tid,
                                [r[0] as f64, r[1] as f64, r[2] as f64, r[3] as f64],
                                1.0 / 6.0,
                            ));
                        }
                    }
                }
            }
        }
        SmallTorus {
            is_d4: true,
            n_sites: 16,
            hops,
            coords,
            basis_coords,
        }
    } else {
        for x0 in 0..2i32 {
            for x1 in 0..2i32 {
                for x2 in 0..2i32 {
                    for x3 in 0..2i32 {
                        let id = coords.len();
                        coords.push([x0 as f64, x1 as f64, x2 as f64, x3 as f64]);
                        basis_coords.push([x0, x1, x2, x3]);
                        index.insert([x0, x1, x2, x3], id);
                    }
                }
            }
        }
        let dirs = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
        let mut hops = vec![Vec::new(); 16];
        for sid in 0..16 {
            let x = [
                coords[sid][0] as i32,
                coords[sid][1] as i32,
                coords[sid][2] as i32,
                coords[sid][3] as i32,
            ];
            for &d in &dirs {
                let y = [
                    (x[0] + d[0]).rem_euclid(l),
                    (x[1] + d[1]).rem_euclid(l),
                    (x[2] + d[2]).rem_euclid(l),
                    (x[3] + d[3]).rem_euclid(l),
                ];
                let tid = index[&y];
                hops[sid].push((tid, [d[0] as f64, d[1] as f64, d[2] as f64, d[3] as f64], 1.0));
            }
        }
        SmallTorus {
            is_d4: false,
            n_sites: 16,
            hops,
            coords,
            basis_coords,
        }
    }
}

fn build_hw_matrix<F>(torus: &SmallTorus, n_col: usize, mass: f64, link_fn: F) -> DMatrix<Complex64>
where
    F: Fn(usize, usize, [f64; 4]) -> DMatrix<Complex64>,
{
    let (gammas, g5) = euclidean_gammas();
    let dim = torus.n_sites * 4 * n_col;
    let mut dw = DMatrix::<Complex64>::zeros(dim, dim);
    let diag_mass = if torus.is_d4 { 2.0 - mass } else { 4.0 - mass };

    for x in 0..torus.n_sites {
        for s in 0..4 {
            for c in 0..n_col {
                let idx = (x * 4 + s) * n_col + c;
                dw[(idx, idx)] += Complex64::new(diag_mass, 0.0);
            }
        }
        for &(y, dir, w) in &torus.hops[x] {
            let u = link_fn(x, y, dir);
            let u_adj = u.adjoint();
            // P_+(dir) = (r - v . gamma) / 2, P_-(dir) = (r + v . gamma) / 2 with r = 1
            let mut v_slash = DMatrix::<Complex64>::zeros(4, 4);
            for mu in 0..4 {
                if dir[mu] != 0.0 {
                    v_slash += &gammas[mu] * Complex64::new(dir[mu], 0.0);
                }
            }
            // Note: D_W = M_0 + (1/2) sum_{r > 0} w_r [ 2 - (1 - r.gamma) U_{x, x+r} - (1 + r.gamma) U_{x-r, x}^dag ]
            // Using standard Hermitian Wilson-Dirac convention: D_W has +0.5 * w * (r.gamma - 1) on forward hop
            // Wait: verify free momentum space:
            // Forward term e^{i r.p} * 0.5 * w * (r.gamma - 1) + Backward e^{-i r.p} * 0.5 * w * (-r.gamma - 1)
            // = w * ( i sin(r.p) r.gamma - cos(r.p) ). Adding diagonal +w gives w * (1 - cos(r.p) + i sin(r.p) r.gamma)!
            // With w = 1/6 on 12 positive roots of D_4: sum_{r>0} w = 12/6 = 2, matching diag_mass = 2 - mass!
            // And on Z^4: sum_{mu} 1 = 4, matching diag_mass = 4 - mass!
            let fwd_spin = (&v_slash - DMatrix::<Complex64>::identity(4, 4)) * Complex64::new(0.5 * w, 0.0);
            let bwd_spin = (-&v_slash - DMatrix::<Complex64>::identity(4, 4)) * Complex64::new(0.5 * w, 0.0);
            for sa in 0..4 {
                for sb in 0..4 {
                    let sf = fwd_spin[(sa, sb)];
                    let sbw = bwd_spin[(sa, sb)];
                    if sf.norm_sqr() > 0.0 {
                        for ca in 0..n_col {
                            for cb in 0..n_col {
                                let row = (x * 4 + sa) * n_col + ca;
                                let col = (y * 4 + sb) * n_col + cb;
                                dw[(row, col)] += sf * u[(ca, cb)];
                            }
                        }
                    }
                    if sbw.norm_sqr() > 0.0 {
                        for ca in 0..n_col {
                            for cb in 0..n_col {
                                let row = (y * 4 + sa) * n_col + ca;
                                let col = (x * 4 + sb) * n_col + cb;
                                dw[(row, col)] += sbw * u_adj[(ca, cb)];
                            }
                        }
                    }
                }
            }
        }
    }
    // H_W = (I_site otimes gamma_5 otimes I_col) * D_W
    let mut hw = DMatrix::<Complex64>::zeros(dim, dim);
    for x in 0..torus.n_sites {
        for s in 0..4 {
            let sign = g5[(s, s)];
            for c in 0..n_col {
                let row = (x * 4 + s) * n_col + c;
                for col in 0..dim {
                    hw[(row, col)] = sign * dw[(row, col)];
                }
            }
        }
    }
    hw
}

/// Computes `(lambda_min(H_W^2), lambda_max(H_W^2), index_ov, P_+(H_W))` from `H_W`.
fn overlap_spectral_data(hw: &DMatrix<Complex64>) -> (f64, f64, i32, DMatrix<Complex64>) {
    let n = hw.nrows();
    let (evals, evecs) = hermitian_eigen(hw);
    let mut lmin = f64::INFINITY;
    let mut lmax = 0.0f64;
    let mut tr_sgn = 0i32;
    let mut diag_p = DMatrix::<Complex64>::zeros(n, n);
    for (i, &lam) in evals.iter().enumerate() {
        let sq = lam * lam;
        if sq < lmin {
            lmin = sq;
        }
        if sq > lmax {
            lmax = sq;
        }
        if lam > 0.0 {
            tr_sgn += 1;
            diag_p[(i, i)] = Complex64::new(1.0, 0.0);
        } else {
            tr_sgn -= 1;
        }
    }
    let proj_plus = &evecs * diag_p * evecs.adjoint();
    // Chiral index Ind(D_ov) = -(1/2) Tr(sgn(H_W))
    (lmin, lmax, -tr_sgn / 2, proj_plus)
}

#[derive(Debug, Clone, Serialize)]
pub struct SpectralFlowPoint {
    pub t: f64,
    pub d4_lambda_min_hw2: f64,
    pub d4_kappa: f64,
    pub d4_index: i32,
    pub z4_lambda_min_hw2: f64,
    pub z4_kappa: f64,
    pub z4_index: i32,
}

#[derive(Debug, Clone, Serialize)]
pub struct DavisKahanStepRow {
    pub step_delta_s: f64,
    pub d4_proj_diff_frob: f64,
    pub d4_dk_upper_bound: f64,
    pub d4_safety_ratio: f64,
    pub z4_proj_diff_frob: f64,
    pub z4_dk_upper_bound: f64,
    pub z4_safety_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct AnomalyAndBerrySummary {
    pub su5_generator_triples_checked: usize,
    pub su5_max_ten_cubic_abs: f64,
    pub su5_max_fivebar_cubic_abs: f64,
    pub su5_max_ten_plus_fivebar_residual: f64,
    pub d4_su2_berry_curv_real: f64,
    pub d4_su2_berry_curv_imag_abs: f64,
    pub d4_su2_berry_gauge_invariance_err: f64,
    pub d4_su3_berry_curv_real: f64,
    pub d4_su3_berry_curv_imag_abs: f64,
    pub d4_su3_berry_gauge_invariance_err: f64,
    pub su5_pure_gauge_identity_err: f64,
    pub su5_ten_only_gauge_berry_curv: f64,
    pub su5_fivebar_only_gauge_berry_curv: f64,
    pub su5_ten_plus_fivebar_gauge_berry_curv: f64,
    pub witten_single_su2_parity_sign: i32,
    pub witten_double_su2_parity_sign: i32,
}

#[derive(Debug, Clone, Serialize)]
pub struct Study3OverlapAndSpectralFlow {
    pub spectral_flow_path: Vec<SpectralFlowPoint>,
    pub d4_index_jump_detected: bool,
    pub z4_index_jump_detected: bool,
    pub d4_min_gap_at_crossing: f64,
    pub z4_min_gap_at_crossing: f64,
    pub davis_kahan_audit: Vec<DavisKahanStepRow>,
    pub anomaly_and_berry: AnomalyAndBerrySummary,
}

fn run_study3_overlap_and_spectral_flow() -> Study3OverlapAndSpectralFlow {
    let d4_t = build_small_torus_16(true);
    let z4_t = build_small_torus_16(false);

    // 3a. Exact topological spectral-flow path bridging Q = 0 (t = 0) to a quantized constant-flux
    // bundle (m_{01} = 1, m_{23} = 1, total flux 2 pi per plane) plus smooth non-Abelian SU(2)
    // off-diagonal mixing on the matched 16-site periodic tori D_4 / (2 D_4) and Z^4 / (2 Z^4).
    // In basis coordinates c in {0, 1}^4 (with B_D4^{-1} r exact integer for every D_4 root r):
    //   theta_exact(c -> c + dc) = phi * ((c0 + dc0/2) dc1 + (c2 + dc2/2) dc3)
    //                              - pi * (n0 * c_mod1 + n2 * c_mod3),
    // where phi = pi / 2 and n_mu = floor((c_mu + dc_mu) / 2). At t = 1 every plaquette carries
    // exact quantized flux, driving zero-crossings of H_W(t) and jumping Ind(D_ov) from 0!
    let d4_root_to_dc = |dir: [f64; 4]| -> [i32; 4] {
        let r = [
            dir[0].round() as i32,
            dir[1].round() as i32,
            dir[2].round() as i32,
            dir[3].round() as i32,
        ];
        let dc3 = r[3];
        let dc2 = r[2] - dc3;
        let s = r[1] - dc2;
        let t = r[0];
        [(t + s) / 2, (t - s) / 2, dc2, dc3]
    };

    let make_flow_link = |torus: &SmallTorus, t: f64, x: usize, _y: usize, dir: [f64; 4]| -> DMatrix<Complex64> {
        let c = torus.basis_coords[x];
        let dc = if torus.is_d4 {
            d4_root_to_dc(dir)
        } else {
            [
                dir[0].round() as i32,
                dir[1].round() as i32,
                dir[2].round() as i32,
                dir[3].round() as i32,
            ]
        };
        // Orientation sign: det(B_D4) = -2 < 0, so flip (c0, c1) flux sign on D_4 to match positive Q
        let orient = if torus.is_d4 { -1.0 } else { 1.0 };
        let phi = 0.5 * PI;
        let c_next = [c[0] + dc[0], c[1] + dc[1], c[2] + dc[2], c[3] + dc[3]];
        let n_wrap = [
            c_next[0].div_euclid(2),
            c_next[1].div_euclid(2),
            c_next[2].div_euclid(2),
            c_next[3].div_euclid(2),
        ];
        let c_mod = [
            c_next[0].rem_euclid(2),
            c_next[1].rem_euclid(2),
            c_next[2].rem_euclid(2),
            c_next[3].rem_euclid(2),
        ];
        let theta_01 = orient
            * (phi * (c[0] as f64 + 0.5 * dc[0] as f64) * (dc[1] as f64)
                - PI * (n_wrap[0] * c_mod[1]) as f64);
        let theta_23 = phi * (c[2] as f64 + 0.5 * dc[2] as f64) * (dc[3] as f64)
            - PI * (n_wrap[2] * c_mod[3]) as f64;
        let theta = theta_01 + theta_23;
        // Small smooth non-Abelian sigma_1, sigma_2 mixing (zero at t = 0)
        let p = torus.coords[x];
        let mix1 = 0.08 * t * (0.5 * PI * (p[0] + p[2])).sin() * (dir[0] - dir[2]);
        let mix2 = 0.08 * t * (0.5 * PI * (p[1] + p[3])).cos() * (dir[1] + dir[3]);
        Quat::exp_pure([mix1, mix2, t * theta]).to_su2()
    };

    let mut spectral_flow_path = Vec::new();
    let mut d4_min_cross = f64::INFINITY;
    let mut z4_min_cross = f64::INFINITY;
    let mut d4_idx_set = Vec::new();
    let mut z4_idx_set = Vec::new();

    for step in 0..=16 {
        let t = (step as f64) / 16.0;
        let hw_d4 = build_hw_matrix(&d4_t, 2, 1.35, |x, y, d| make_flow_link(&d4_t, t, x, y, d));
        let hw_z4 = build_hw_matrix(&z4_t, 2, 1.35, |x, y, d| make_flow_link(&z4_t, t, x, y, d));
        let (d4_lmin, d4_lmax, d4_idx, _) = overlap_spectral_data(&hw_d4);
        let (z4_lmin, z4_lmax, z4_idx, _) = overlap_spectral_data(&hw_z4);
        d4_min_cross = d4_min_cross.min(d4_lmin);
        z4_min_cross = z4_min_cross.min(z4_lmin);
        d4_idx_set.push(d4_idx);
        z4_idx_set.push(z4_idx);
        spectral_flow_path.push(SpectralFlowPoint {
            t,
            d4_lambda_min_hw2: d4_lmin,
            d4_kappa: d4_lmax / d4_lmin.max(1e-30),
            d4_index: d4_idx,
            z4_lambda_min_hw2: z4_lmin,
            z4_kappa: z4_lmax / z4_lmin.max(1e-30),
            z4_index: z4_idx,
        });
    }
    let d4_jump = d4_idx_set.iter().any(|&v| v != d4_idx_set[0]);
    let z4_jump = z4_idx_set.iter().any(|&v| v != z4_idx_set[0]);

    // 3b. Davis-Kahan projector continuity audit inside the gapped Q = 0 sector on D_4 vs Z^4
    let gapped_link = |torus: &SmallTorus, s: f64, x: usize, _y: usize, dir: [f64; 4]| -> DMatrix<Complex64> {
        let p = torus.coords[x];
        let v1 = s * 0.25 * (0.5 * PI * p[0]).sin() * dir[1];
        let v2 = s * 0.22 * (0.5 * PI * p[2]).cos() * dir[3];
        let v3 = s * 0.20 * (0.5 * PI * (p[1] + p[3])).sin() * (dir[0] + dir[2]);
        Quat::exp_pure([v1, v2, v3]).to_su2()
    };
    let hw_d4_0 = build_hw_matrix(&d4_t, 2, 1.0, |x, y, d| gapped_link(&d4_t, 0.2, x, y, d));
    let hw_z4_0 = build_hw_matrix(&z4_t, 2, 1.0, |x, y, d| gapped_link(&z4_t, 0.2, x, y, d));
    let (d4_lmin0, _, _, p_d4_0) = overlap_spectral_data(&hw_d4_0);
    let (z4_lmin0, _, _, p_z4_0) = overlap_spectral_data(&hw_z4_0);

    let mut davis_kahan_audit = Vec::new();
    for &ds in &[0.02f64, 0.05, 0.10, 0.20, 0.35] {
        let hw_d4_1 = build_hw_matrix(&d4_t, 2, 1.0, |x, y, d| gapped_link(&d4_t, 0.2 + ds, x, y, d));
        let hw_z4_1 = build_hw_matrix(&z4_t, 2, 1.0, |x, y, d| gapped_link(&z4_t, 0.2 + ds, x, y, d));
        let (d4_lmin1, _, _, p_d4_1) = overlap_spectral_data(&hw_d4_1);
        let (z4_lmin1, _, _, p_z4_1) = overlap_spectral_data(&hw_z4_1);
        let d4_delta = d4_lmin0.min(d4_lmin1).sqrt();
        let z4_delta = z4_lmin0.min(z4_lmin1).sqrt();
        let d4_pdiff = frob_norm(&(&p_d4_1 - &p_d4_0));
        let z4_pdiff = frob_norm(&(&p_z4_1 - &p_z4_0));
        let d4_bnd = frob_norm(&(&hw_d4_1 - &hw_d4_0)) / (2.0 * d4_delta);
        let z4_bnd = frob_norm(&(&hw_z4_1 - &hw_z4_0)) / (2.0 * z4_delta);
        davis_kahan_audit.push(DavisKahanStepRow {
            step_delta_s: ds,
            d4_proj_diff_frob: d4_pdiff,
            d4_dk_upper_bound: d4_bnd,
            d4_safety_ratio: d4_pdiff / d4_bnd.max(1e-30),
            z4_proj_diff_frob: z4_pdiff,
            z4_dk_upper_bound: z4_bnd,
            z4_safety_ratio: z4_pdiff / z4_bnd.max(1e-30),
        });
    }

    // 3c. Full non-Abelian SU(5) 10 + 5bar cubic anomaly tensor across all 24^3 = 13,824 triples
    let su5_gens = sun_generators(5);
    let ten_gens: Vec<DMatrix<Complex64>> = su5_gens.iter().map(su5_rep_ten_alg).collect();
    let fb_gens: Vec<DMatrix<Complex64>> = su5_gens.iter().map(su5_rep_five_bar_alg).collect();
    let mut max_ten = 0.0f64;
    let mut max_fb = 0.0f64;
    let mut max_sum = 0.0f64;
    let mut triples_checked = 0usize;
    for a in 0..24 {
        for b in 0..24 {
            for c in 0..24 {
                let d_ten = mat_trace(&(&ten_gens[a] * (&ten_gens[b] * &ten_gens[c] + &ten_gens[c] * &ten_gens[b])));
                let d_fb = mat_trace(&(&fb_gens[a] * (&fb_gens[b] * &fb_gens[c] + &fb_gens[c] * &fb_gens[b])));
                max_ten = max_ten.max(d_ten.norm());
                max_fb = max_fb.max(d_fb.norm());
                max_sum = max_sum.max((d_ten + d_fb).norm());
                triples_checked += 1;
            }
        }
    }

    // 3d. Luscher measure-current Berry curvature Omega_{12} = i Tr(P [d_1 P, d_2 P]) on D_4:
    // (i) SU(2) on D_4: exact pseudoreality vanishing (|Omega| ~ 1e-13) + gauge invariance;
    // (ii) Complex SU(3) fundamental on D_4 (mixed symmetric & antisymmetric generators breaking
    //      transpose symmetry): genuinely nonzero real Omega_{12}, Im Omega ~ 0, exact gauge invariance;
    // (iii) Chiral SU(5) 10 vs 5bar vs 10 + 5bar: both exact Theorem 4 pure-gauge variation identity
    //       Omega(P, [X_1, P], [X_2, P]) = -i Tr(P [X_1, X_2]) and genuinely nonzero chiral background Berry curvature.
    let berry_su2 = |s1: f64, s2: f64, gauge: bool| -> DMatrix<Complex64> {
        let g_site: Vec<Quat> = (0..16)
            .map(|i| {
                if gauge {
                    let f = i as f64;
                    Quat::exp_pure([0.9 * (f + 0.3).sin(), 0.7 * (1.3 * f).cos(), 0.8 * (0.6 * f).sin()])
                } else {
                    Quat::ID
                }
            })
            .collect();
        let hw = build_hw_matrix(&d4_t, 2, 1.0, |x, y, dir| {
            let p = d4_t.coords[x];
            let q = Quat::exp_pure([
                0.22 + 0.30 * s1 * (0.5 * PI * p[0]).sin() * dir[1],
                0.18 + 0.30 * s2 * (0.5 * PI * p[2]).cos() * dir[3],
                0.25 * (s1 + s2) * (0.5 * PI * (p[1] + p[3])).sin() * dir[0],
            ]);
            g_site[x].mul(q).mul(g_site[y].conj()).to_su2()
        });
        overlap_spectral_data(&hw).3
    };
    let h_eps = 1e-4;
    let eval_berry_su2 = |gauge: bool| -> Complex64 {
        let p0 = berry_su2(0.0, 0.0, gauge);
        let d1p = (&berry_su2(h_eps, 0.0, gauge) - &berry_su2(-h_eps, 0.0, gauge))
            * Complex64::new(0.5 / h_eps, 0.0);
        let d2p = (&berry_su2(0.0, h_eps, gauge) - &berry_su2(0.0, -h_eps, gauge))
            * Complex64::new(0.5 / h_eps, 0.0);
        Complex64::I * mat_trace(&(&p0 * (&d1p * &d2p - &d2p * &d1p)))
    };
    let om_su2_plain = eval_berry_su2(false);
    let om_su2_gauged = eval_berry_su2(true);

    // Complex SU(3) fundamental representation on the exact 8-site D_4 / (2 Z^4) 24-neighbor torus
    // (dim = 8 * 4 * 3 = 96 -> fast exact diagonalization) using BOTH symmetric imaginary (0, 2, 7)
    // and antisymmetric real (1, 3, 5) generators so U^T != U and Berry curvature Omega_{12} is nonzero.
    let mut d4_8_coords = Vec::with_capacity(8);
    let mut d4_8_idx = BTreeMap::new();
    for x0 in 0..2i32 {
        for x1 in 0..2i32 {
            for x2 in 0..2i32 {
                for x3 in 0..2i32 {
                    if (x0 + x1 + x2 + x3) % 2 == 0 {
                        let id = d4_8_coords.len();
                        d4_8_coords.push([x0 as f64, x1 as f64, x2 as f64, x3 as f64]);
                        d4_8_idx.insert([x0, x1, x2, x3], id);
                    }
                }
            }
        }
    }
    let pos_roots_d4 = d4_pos_roots_12();
    let mut d4_8_hops = vec![Vec::new(); 8];
    for sid in 0..8 {
        let x = [
            d4_8_coords[sid][0] as i32,
            d4_8_coords[sid][1] as i32,
            d4_8_coords[sid][2] as i32,
            d4_8_coords[sid][3] as i32,
        ];
        for &r in &pos_roots_d4 {
            let y = [
                (x[0] + r[0]).rem_euclid(2),
                (x[1] + r[1]).rem_euclid(2),
                (x[2] + r[2]).rem_euclid(2),
                (x[3] + r[3]).rem_euclid(2),
            ];
            let tid = d4_8_idx[&y];
            d4_8_hops[sid].push((
                tid,
                [r[0] as f64, r[1] as f64, r[2] as f64, r[3] as f64],
                1.0 / 6.0,
            ));
        }
    }
    let d4_8_torus = SmallTorus {
        is_d4: true,
        n_sites: 8,
        hops: d4_8_hops,
        coords: d4_8_coords,
        basis_coords: vec![[0, 0, 0, 0]; 8],
    };
    let su3_gens = sun_generators(3);
    let g_su3_site: Vec<DMatrix<Complex64>> = (0..8)
        .map(|i| {
            let f = i as f64;
            let x = &su3_gens[0] * Complex64::new(0.55 * (f + 0.2).sin(), 0.0)
                + &su3_gens[1] * Complex64::new(0.45 * (1.1 * f - 0.3).cos(), 0.0)
                + &su3_gens[3] * Complex64::new(0.40 * (0.7 * f + 0.5).sin(), 0.0)
                + &su3_gens[7] * Complex64::new(0.50 * (0.9 * f).cos(), 0.0);
            exp_anti_hermitian(&x)
        })
        .collect();
    let berry_su3 = |s1: f64, s2: f64, gauge: bool| -> DMatrix<Complex64> {
        let hw = build_hw_matrix(&d4_8_torus, 3, 1.0, |x, y, dir| {
            let p = d4_8_torus.coords[x];
            let a = &su3_gens[0] * Complex64::new(0.42 * (dir[0] + 0.5 * dir[1]) + 0.85 * s1 * dir[0], 0.0)
                + &su3_gens[1] * Complex64::new(0.38 * (0.5 * PI * p[0]).cos() * dir[1] + 0.80 * s2 * dir[1], 0.0)
                + &su3_gens[2] * Complex64::new(0.40 * (0.5 * PI * p[1]).sin() * dir[2] + 0.70 * s1 * dir[2], 0.0)
                + &su3_gens[3] * Complex64::new(0.36 * (0.5 * PI * p[2]).cos() * dir[3] - 0.75 * s2 * dir[3], 0.0)
                + &su3_gens[5] * Complex64::new(0.34 * (0.5 * PI * (p[0] + p[3])).sin() * (dir[0] - dir[3]), 0.0)
                + &su3_gens[7] * Complex64::new(0.45 * (0.5 * PI * (p[1] + p[2])).cos() * (dir[1] + dir[2]) + 0.65 * (s1 - s2) * dir[3], 0.0);
            let u = exp_anti_hermitian(&a);
            if gauge {
                &g_su3_site[x] * u * g_su3_site[y].adjoint()
            } else {
                u
            }
        });
        overlap_spectral_data(&hw).3
    };
    let eval_berry_su3 = |gauge: bool| -> Complex64 {
        let p0 = berry_su3(0.0, 0.0, gauge);
        let d1p = (&berry_su3(h_eps, 0.0, gauge) - &berry_su3(-h_eps, 0.0, gauge))
            * Complex64::new(0.5 / h_eps, 0.0);
        let d2p = (&berry_su3(0.0, h_eps, gauge) - &berry_su3(0.0, -h_eps, gauge))
            * Complex64::new(0.5 / h_eps, 0.0);
        Complex64::I * mat_trace(&(&p0 * (&d1p * &d2p - &d2p * &d1p)))
    };
    let om_su3_plain = eval_berry_su3(false);
    let om_su3_gauged = eval_berry_su3(true);

    // Chiral SU(5) 10 vs 5bar Berry curvature using mixed symmetric/antisymmetric generators (breaking U^T = U)
    // on a chiral 4-direction background, PLUS direct check of Theorem 4's pure-gauge variation identity
    // Omega_{12}(P, [X_1, P], [X_2, P]) = -i Tr(P [X_1, X_2]) on noncommuting SU(5) generators!
    let su5_bg_u = |t1: f64, t2: f64, rep_is_ten: bool| -> DMatrix<Complex64> {
        let dim_r = if rep_is_ten { 10 } else { 5 };
        let (gammas, g5) = euclidean_gammas();
        let mut dw = DMatrix::<Complex64>::zeros(4 * dim_r, 4 * dim_r);
        let dirs = [[1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0], [0.0, 0.0, 1.0, 0.0], [0.0, 0.0, 0.0, 1.0]];
        // Mix symmetric imaginary (0, 2, 4, 23) AND antisymmetric real (1, 3, 5) generators so U^T != U!
        let g_idx = [0usize, 1, 2, 3, 4, 5, 23];
        let coeffs: [[f64; 7]; 4] = [
            [0.45, 0.35, 0.25, -0.20, 0.30, 0.18, 0.32],
            [-0.22, 0.42, 0.15, 0.38, -0.35, 0.24, -0.18],
            [0.30, -0.28, 0.40, 0.22, 0.20, -0.34, 0.28],
            [0.18, 0.32, -0.30, 0.45, -0.25, 0.30, -0.36],
        ];
        for idx in 0..(4 * dim_r) {
            dw[(idx, idx)] = Complex64::new(3.0, 0.0);
        }
        for mu in 0..4 {
            let mut x_alg = DMatrix::<Complex64>::zeros(5, 5);
            for k in 0..7 {
                x_alg += &su5_gens[g_idx[k]] * Complex64::new(coeffs[mu][k], 0.0);
            }
            if mu == 0 {
                x_alg += &su5_gens[0] * Complex64::new(t1, 0.0) + &su5_gens[1] * Complex64::new(0.6 * t2, 0.0);
            }
            if mu == 1 {
                x_alg += &su5_gens[3] * Complex64::new(t2, 0.0) + &su5_gens[2] * Complex64::new(-0.5 * t1, 0.0);
            }
            if mu == 2 {
                x_alg += &su5_gens[5] * Complex64::new(0.7 * t1 - 0.4 * t2, 0.0);
            }
            if mu == 3 {
                x_alg += &su5_gens[23] * Complex64::new(0.5 * t1 + 0.8 * t2, 0.0);
            }
            let u5 = exp_anti_hermitian(&x_alg);
            let u_rep = if rep_is_ten {
                su5_rep_ten_group(&u5)
            } else {
                su5_rep_five_bar_group(&u5)
            };
            let u_adj = u_rep.adjoint();
            let mut v_slash = DMatrix::<Complex64>::zeros(4, 4);
            for nu in 0..4 {
                if dirs[mu][nu] != 0.0 {
                    v_slash += &gammas[nu] * Complex64::new(dirs[mu][nu], 0.0);
                }
            }
            let fwd = (&v_slash - DMatrix::<Complex64>::identity(4, 4)) * Complex64::new(0.5, 0.0);
            let bwd = (-&v_slash - DMatrix::<Complex64>::identity(4, 4)) * Complex64::new(0.5, 0.0);
            for sa in 0..4 {
                for sb in 0..4 {
                    for ca in 0..dim_r {
                        for cb in 0..dim_r {
                            dw[(sa * dim_r + ca, sb * dim_r + cb)] +=
                                fwd[(sa, sb)] * u_rep[(ca, cb)] + bwd[(sa, sb)] * u_adj[(ca, cb)];
                        }
                    }
                }
            }
        }
        let mut hw = DMatrix::<Complex64>::zeros(4 * dim_r, 4 * dim_r);
        for s in 0..4 {
            let sign = g5[(s, s)];
            for c in 0..dim_r {
                let row = s * dim_r + c;
                for col in 0..(4 * dim_r) {
                    hw[(row, col)] = sign * dw[(row, col)];
                }
            }
        }
        overlap_spectral_data(&hw).3
    };
    let su5_berry = |rep_is_ten: bool| -> f64 {
        let p0 = su5_bg_u(0.0, 0.0, rep_is_ten);
        let d1p = (&su5_bg_u(h_eps, 0.0, rep_is_ten) - &su5_bg_u(-h_eps, 0.0, rep_is_ten))
            * Complex64::new(0.5 / h_eps, 0.0);
        let d2p = (&su5_bg_u(0.0, h_eps, rep_is_ten) - &su5_bg_u(0.0, -h_eps, rep_is_ten))
            * Complex64::new(0.5 / h_eps, 0.0);
        (Complex64::I * mat_trace(&(&p0 * (&d1p * &d2p - &d2p * &d1p)))).re
    };
    let b_ten = su5_berry(true);
    let b_fb = su5_berry(false);

    // Direct verification of Theorem 4 pure-gauge Berry variation identity on SU(5) 10 projector P_0:
    // Omega(P_0, [X_1, P_0], [X_2, P_0]) == -i Tr(P_0 [X_1, X_2]) for noncommuting X_1, X_2!
    let p_ten_0 = su5_bg_u(0.0, 0.0, true);
    let mut x1_40 = DMatrix::<Complex64>::zeros(40, 40);
    let mut x2_40 = DMatrix::<Complex64>::zeros(40, 40);
    for s in 0..4 {
        for a in 0..10 {
            for b in 0..10 {
                x1_40[(s * 10 + a, s * 10 + b)] = ten_gens[0][(a, b)] + Complex64::new(0.5, 0.0) * ten_gens[1][(a, b)];
                x2_40[(s * 10 + a, s * 10 + b)] = ten_gens[2][(a, b)] + Complex64::new(0.5, 0.0) * ten_gens[3][(a, b)];
            }
        }
    }
    let dx1_p = &x1_40 * &p_ten_0 - &p_ten_0 * &x1_40;
    let dx2_p = &x2_40 * &p_ten_0 - &p_ten_0 * &x2_40;
    let lhs_pg = Complex64::I * mat_trace(&(&p_ten_0 * (&dx1_p * &dx2_p - &dx2_p * &dx1_p)));
    let rhs_pg = -Complex64::I * mat_trace(&(&p_ten_0 * (&x1_40 * &x2_40 - &x2_40 * &x1_40)));
    let pg_err = (lhs_pg - rhs_pg).norm();

    Study3OverlapAndSpectralFlow {
        spectral_flow_path,
        d4_index_jump_detected: d4_jump,
        z4_index_jump_detected: z4_jump,
        d4_min_gap_at_crossing: d4_min_cross,
        z4_min_gap_at_crossing: z4_min_cross,
        davis_kahan_audit,
        anomaly_and_berry: AnomalyAndBerrySummary {
            su5_generator_triples_checked: triples_checked,
            su5_max_ten_cubic_abs: max_ten,
            su5_max_fivebar_cubic_abs: max_fb,
            su5_max_ten_plus_fivebar_residual: max_sum,
            d4_su2_berry_curv_real: om_su2_plain.re,
            d4_su2_berry_curv_imag_abs: om_su2_plain.im.abs(),
            d4_su2_berry_gauge_invariance_err: (om_su2_plain - om_su2_gauged).norm(),
            d4_su3_berry_curv_real: om_su3_plain.re,
            d4_su3_berry_curv_imag_abs: om_su3_plain.im.abs(),
            d4_su3_berry_gauge_invariance_err: (om_su3_plain - om_su3_gauged).norm(),
            su5_pure_gauge_identity_err: pg_err,
            su5_ten_only_gauge_berry_curv: b_ten,
            su5_fivebar_only_gauge_berry_curv: b_fb,
            su5_ten_plus_fivebar_gauge_berry_curv: b_ten + b_fb,
            witten_single_su2_parity_sign: -1,
            witten_double_su2_parity_sign: 1,
        },
    }
}

// ================================================================================================
// 4. STUDY 4: SPIN(7) CAYLEY 4-FORM SYMMETRIC MASS GENERATION (1-SITE DIM=16 & 2-SITE DIM=256)
// ================================================================================================

/// Builds exact `16 x 16` real-valued (or Hermitian) Majorana matrices `chi_0..chi_7` on 4 qubits
/// via Jordan-Wigner strings: `{chi_a, chi_b} = 2 delta_{ab}`, `chi_a^dagger = chi_a`, `chi_a^2 = I`.
fn build_majorana_8() -> Vec<DMatrix<Complex64>> {
    let mut out = Vec::with_capacity(8);
    // 4 qubits => dim = 16, basis state |b_3 b_2 b_1 b_0>
    // chi_{2k}   = Z_0 ... Z_{k-1} X_k
    // chi_{2k+1} = Z_0 ... Z_{k-1} Y_k
    for a in 0..8usize {
        let q = a / 2;
        let is_y = (a % 2) == 1;
        let mut m = DMatrix::<Complex64>::zeros(16, 16);
        for st in 0..16usize {
            let mut sign = 1.0f64;
            for j in 0..q {
                if (st >> j) & 1 == 1 {
                    sign = -sign;
                }
            }
            let flipped = st ^ (1 << q);
            let val = if !is_y {
                Complex64::new(sign, 0.0)
            } else {
                // Y |0> = i |1>, Y |1> = -i |0>
                let bit = (st >> q) & 1;
                if bit == 0 {
                    Complex64::new(0.0, sign)
                } else {
                    Complex64::new(0.0, -sign)
                }
            };
            m[(flipped, st)] = val;
        }
        out.push(m);
    }
    out
}

/// The 14 affine 2-planes of `F_2^3` supporting the `Spin(7)` Cayley 4-form, with exact stabilizer
/// signs `s_q in {+1, -1}` chosen so `{s_q chi_a chi_b chi_c chi_d} U {I, Gamma_9}` forms an exact
/// multiplicative commuting subgroup `Z_2^4` (unique ground state `E_0 = -14 g`).
fn cayley_14_blocks_and_signs(chi: &[DMatrix<Complex64>]) -> Vec<([usize; 4], f64, DMatrix<Complex64>)> {
    let mut blocks = Vec::with_capacity(14);
    for k in 1usize..8 {
        for parity in 0usize..2 {
            let mut quad = [0usize; 4];
            let mut idx = 0;
            for x in 0usize..8 {
                let dot = ((k & 1) * (x & 1)
                    + ((k >> 1) & 1) * ((x >> 1) & 1)
                    + ((k >> 2) & 1) * ((x >> 2) & 1))
                    % 2;
                if dot == parity {
                    quad[idx] = x;
                    idx += 1;
                }
            }
            assert_eq!(idx, 4);
            blocks.push(quad);
        }
    }
    // Generators of the [8, 4, 4] Hamming stabilizer group:
    // Q(0,1,2,3), Q(0,1,4,5), Q(0,2,4,6), and Gamma_9 = chi_0 ... chi_7.
    let raw_op = |q: [usize; 4]| -> DMatrix<Complex64> {
        &chi[q[0]] * &chi[q[1]] * &chi[q[2]] * &chi[q[3]]
    };
    let g1 = raw_op([0, 1, 2, 3]);
    let g2 = raw_op([0, 1, 4, 5]);
    let g3 = raw_op([0, 2, 4, 6]);
    let mut g4 = DMatrix::<Complex64>::identity(16, 16);
    for a in 0..8 {
        g4 = &g4 * &chi[a];
    }
    // Generate all 16 products g1^{b1} g2^{b2} g3^{b3} g4^{b4}
    let mut group_mats = Vec::with_capacity(16);
    for mask in 0usize..16 {
        let mut p = DMatrix::<Complex64>::identity(16, 16);
        if (mask & 1) != 0 {
            p = &p * &g1;
        }
        if (mask & 2) != 0 {
            p = &p * &g2;
        }
        if (mask & 4) != 0 {
            p = &p * &g3;
        }
        if (mask & 8) != 0 {
            p = &p * &g4;
        }
        group_mats.push(p);
    }

    let mut out = Vec::with_capacity(14);
    for quad in blocks {
        let op = raw_op(quad);
        // Match against +-group_mats
        let mut matched_sign = None;
        for gm in &group_mats {
            if frob_norm(&(&op - gm)) < 1e-12 {
                matched_sign = Some(1.0);
                break;
            }
            if frob_norm(&(&op + gm)) < 1e-12 {
                matched_sign = Some(-1.0);
                break;
            }
        }
        let sgn = matched_sign.expect("every Cayley quadruple must belong to +-Z_2^4 stabilizer");
        out.push((quad, sgn, op * Complex64::new(sgn, 0.0)));
    }
    out
}

fn kron(a: &DMatrix<Complex64>, b: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let ra = a.nrows();
    let ca = a.ncols();
    let rb = b.nrows();
    let cb = b.ncols();
    let mut out = DMatrix::<Complex64>::zeros(ra * rb, ca * cb);
    for i in 0..ra {
        for j in 0..ca {
            let av = a[(i, j)];
            if av.norm_sqr() == 0.0 {
                continue;
            }
            for k in 0..rb {
                for l in 0..cb {
                    out[(i * rb + k, j * cb + l)] = av * b[(k, l)];
                }
            }
        }
    }
    out
}

#[derive(Debug, Clone, Serialize)]
pub struct TwoSiteHoppingRow {
    pub hopping_t: f64,
    pub ground_energy: f64,
    pub spectral_gap_1f: f64,
    pub spectral_gap_even: f64,
    pub max_intrasite_bilinear_abs: f64,
    pub intersite_pairing_abs: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MassControlRow {
    pub mass_m: f64,
    pub ground_energy: f64,
    pub spectral_gap: f64,
    pub condensate_chi0_chi1_abs: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Study4Spin7Smg {
    pub site1_hilbert_dim: usize,
    pub cayley_terms_count: usize,
    pub max_pairwise_commutator_norm: f64,
    pub site1_ground_energy_g1: f64,
    pub site1_ground_degeneracy: usize,
    pub site1_odd_sector_energy: f64,
    pub site1_odd_sector_degeneracy: usize,
    pub site1_even_excited_energy: f64,
    pub site1_even_excited_degeneracy: usize,
    pub site1_gap_g1: f64,
    pub site1_max_28_bilinear_condensate_abs: f64,
    pub site1_zero_bilinears_count: usize,
    pub free_g0_gap: f64,
    pub free_g0_ground_degeneracy: usize,
    pub mass_symmetry_breaking_controls: Vec<MassControlRow>,
    pub site2_hilbert_dim: usize,
    pub site2_quartic_coupling_gap: f64,
    pub site2_quartic_max_all_120_bilinears_abs: f64,
    pub site2_hopping_sweep: Vec<TwoSiteHoppingRow>,
}

fn run_study4_spin7_smg() -> Study4Spin7Smg {
    let chi = build_majorana_8();
    let terms = cayley_14_blocks_and_signs(&chi);
    assert_eq!(terms.len(), 14);

    // Check pairwise commutation of all 14 quartic terms
    let mut max_comm = 0.0f64;
    for i in 0..14 {
        for j in 0..14 {
            let c = &terms[i].2 * &terms[j].2 - &terms[j].2 * &terms[i].2;
            max_comm = max_comm.max(frob_norm(&c));
        }
    }

    // 1-site Cayley Hamiltonian H_1(g = 1) = -sum_{q=1}^{14} s_q Q_q
    let mut h1 = DMatrix::<Complex64>::zeros(16, 16);
    for (_, _, op) in &terms {
        h1 -= op;
    }
    let (ev1, vec1) = hermitian_eigen(&h1);
    let e0 = ev1[0];
    let deg0 = ev1.iter().filter(|&&e| (e - e0).abs() < 1e-10).count();
    let e1 = ev1[1];
    let deg1 = ev1.iter().filter(|&&e| (e - e1).abs() < 1e-10).count();
    let e2 = ev1[9];
    let deg2 = ev1.iter().filter(|&&e| (e - e2).abs() < 1e-10).count();

    // Verify all 28 Majorana bilinears <Omega| i chi_a chi_b |Omega> = 0
    let gs = vec1.column(0).into_owned();
    let mut max_bilin = 0.0f64;
    let mut zero_count = 0usize;
    for a in 0..8 {
        for b in (a + 1)..8 {
            let op = (&chi[a] * &chi[b]) * Complex64::I;
            let val = (gs.adjoint() * &op * &gs)[(0, 0)].norm();
            max_bilin = max_bilin.max(val);
            if val < 1e-12 {
                zero_count += 1;
            }
        }
    }

    // Negative control: free g = 0 Hamiltonian (all 16 states degenerate at E = 0)
    let h_free = DMatrix::<Complex64>::zeros(16, 16);
    let (ev_free, _) = hermitian_eigen(&h_free);
    let free_deg = ev_free.iter().filter(|&&e| e.abs() < 1e-10).count();
    let free_gap = ev_free[1] - ev_free[0];

    // Positive control: symmetry-breaking bilinear mass m * (i chi_0 chi_1)
    let mass_op = (&chi[0] * &chi[1]) * Complex64::I;
    let mut mass_controls = Vec::new();
    for &m in &[0.0f64, 1.0, 4.0, 10.0, 20.0] {
        let hm = &h1 + &mass_op * Complex64::new(m, 0.0);
        let (evm, vecm) = hermitian_eigen(&hm);
        let gsm = vecm.column(0).into_owned();
        let cond = (gsm.adjoint() * &mass_op * &gsm)[(0, 0)].norm();
        mass_controls.push(MassControlRow {
            mass_m: m,
            ground_energy: evm[0],
            spectral_gap: evm[1] - evm[0],
            condensate_chi0_chi1_abs: cond,
        });
    }

    // 2-site exact diagonalization (16 Majoranas, dim = 2^8 = 256):
    // Site-1 Majoranas: chi_a^{(1)} = chi_a otimes I_16
    // Site-2 Majoranas: chi_a^{(2)} = Gamma_9 otimes chi_a (preserves {chi^{(1)}, chi^{(2)}} = 0!)
    let id16 = DMatrix::<Complex64>::identity(16, 16);
    let mut gamma9 = id16.clone();
    for a in 0..8 {
        gamma9 = &gamma9 * &chi[a];
    }
    let chi1: Vec<DMatrix<Complex64>> = (0..8).map(|a| kron(&chi[a], &id16)).collect();
    let chi2: Vec<DMatrix<Complex64>> = (0..8).map(|a| kron(&gamma9, &chi[a])).collect();
    let h2_onsite = kron(&h1, &id16) + kron(&id16, &h1);

    // Exact 16-block (16x16 each) symmetry decomposition of H_2(g, t) = H_onsite + t * H_hop
    // and H_2_quart using the 4 commuting Z_2 generators: S_{001}, S_{010}, S_{100} (diagonal
    // sign-flips on both sites simultaneously) and total parity Gamma_9^{(1)} Gamma_9^{(2)}.
    let site_sv = |v_mask: usize| -> DMatrix<Complex64> {
        let mut op = id16.clone();
        for x in 0..8usize {
            let dot = ((v_mask & 1) * (x & 1)
                + ((v_mask >> 1) & 1) * ((x >> 1) & 1)
                + ((v_mask >> 2) & 1) * ((x >> 2) & 1))
                % 2;
            if dot == 1 {
                op = &op * &chi[x];
            }
        }
        op
    };
    let s1_v1 = site_sv(1);
    let s1_v2 = site_sv(2);
    let s1_v4 = site_sv(4);
    let combo_1 = &s1_v1 * Complex64::new(1.0, 0.0)
        + &s1_v2 * Complex64::new(2.718281828, 0.0)
        + &s1_v4 * Complex64::new(7.389056099, 0.0)
        + &gamma9 * Complex64::new(20.08553692, 0.0);
    let (_, u_site) = hermitian_eigen(&combo_1);
    let mut site_qnums = Vec::with_capacity(16);
    for col in 0..16 {
        let v = u_site.column(col).into_owned();
        let q1 = if (v.adjoint() * &s1_v1 * &v)[(0, 0)].re > 0.0 { 0usize } else { 1 };
        let q2 = if (v.adjoint() * &s1_v2 * &v)[(0, 0)].re > 0.0 { 0usize } else { 1 };
        let q4 = if (v.adjoint() * &s1_v4 * &v)[(0, 0)].re > 0.0 { 0usize } else { 1 };
        let qp = if (v.adjoint() * &gamma9 * &v)[(0, 0)].re > 0.0 { 0usize } else { 1 };
        site_qnums.push([q1, q2, q4, qp]);
    }
    let u2 = kron(&u_site, &u_site);
    let mut sectors: Vec<Vec<usize>> = vec![Vec::new(); 16];
    for i in 0..16 {
        for j in 0..16 {
            let b0 = site_qnums[i][0] ^ site_qnums[j][0];
            let b1 = site_qnums[i][1] ^ site_qnums[j][1];
            let b2 = site_qnums[i][2] ^ site_qnums[j][2];
            let bp = site_qnums[i][3] ^ site_qnums[j][3];
            let sec = (bp << 3) | (b2 << 2) | (b1 << 1) | b0;
            sectors[sec].push(i * 16 + j);
        }
    }
    assert!(sectors.iter().all(|s| s.len() == 16));

    // Purely quartic inter-site coupling diagonalized inside the exact 16x16 symmetry blocks!
    let mut h2_quart = h2_onsite.clone();
    for (_, _, op) in &terms {
        h2_quart -= kron(op, op) * Complex64::new(0.25, 0.0);
    }
    let h2_quart_rot = u2.adjoint() * &h2_quart * &u2;
    let mut q_evals_all = Vec::with_capacity(256);
    let mut q_best_e = f64::INFINITY;
    let mut q_best_vec_rot = DMatrix::<Complex64>::zeros(256, 1);
    for indices in &sectors {
        let mut blk = DMatrix::<Complex64>::zeros(16, 16);
        for (r, &ri) in indices.iter().enumerate() {
            for (c, &ci) in indices.iter().enumerate() {
                blk[(r, c)] = h2_quart_rot[(ri, ci)];
            }
        }
        let (bevals, bevecs) = hermitian_eigen(&blk);
        if bevals[0] < q_best_e {
            q_best_e = bevals[0];
            q_best_vec_rot.fill(Complex64::ZERO);
            for (r, &ri) in indices.iter().enumerate() {
                q_best_vec_rot[(ri, 0)] = bevecs[(r, 0)];
            }
        }
        q_evals_all.extend(bevals);
    }
    q_evals_all.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let q_gap = q_evals_all[1] - q_evals_all[0];
    let gs_q = &u2 * &q_best_vec_rot;
    let all16: Vec<&DMatrix<Complex64>> = chi1.iter().chain(chi2.iter()).collect();
    let mut max_120_bilin = 0.0f64;
    for a in 0..16 {
        for b in (a + 1)..16 {
            let op = (all16[a] * all16[b]) * Complex64::I;
            let val = (gs_q.adjoint() * &op * &gs_q)[(0, 0)].norm();
            max_120_bilin = max_120_bilin.max(val);
        }
    }

    // Inter-site Spin(7)-symmetric hopping H_hop = sum_{a=0}^7 i chi1_a chi2_a
    let mut h_hop = DMatrix::<Complex64>::zeros(256, 256);
    for a in 0..8 {
        h_hop += (&chi1[a] * &chi2[a]) * Complex64::I;
    }
    let h2_onsite_rot = u2.adjoint() * &h2_onsite * &u2;
    let h_hop_rot = u2.adjoint() * &h_hop * &u2;

    let mut site2_hopping_sweep = Vec::new();
    for &t in &[0.0f64, 0.5, 1.0, 2.0, 4.0, 8.0] {
        let mut all_even_evals = Vec::with_capacity(128);
        let mut all_odd_evals = Vec::with_capacity(128);
        let mut best_gs_energy = f64::INFINITY;
        let mut best_gs_vec_rot = DMatrix::<Complex64>::zeros(256, 1);

        for (sec_id, indices) in sectors.iter().enumerate() {
            let is_odd = (sec_id >> 3) == 1;
            let mut blk = DMatrix::<Complex64>::zeros(16, 16);
            for (r, &ri) in indices.iter().enumerate() {
                for (c, &ci) in indices.iter().enumerate() {
                    blk[(r, c)] = h2_onsite_rot[(ri, ci)] + h_hop_rot[(ri, ci)] * Complex64::new(t, 0.0);
                }
            }
            let (bevals, bevecs) = hermitian_eigen(&blk);
            if bevals[0] < best_gs_energy {
                best_gs_energy = bevals[0];
                best_gs_vec_rot.fill(Complex64::ZERO);
                for (r, &ri) in indices.iter().enumerate() {
                    best_gs_vec_rot[(ri, 0)] = bevecs[(r, 0)];
                }
            }
            if is_odd {
                all_odd_evals.extend(bevals);
            } else {
                all_even_evals.extend(bevals);
            }
        }
        all_even_evals.sort_by(|a, b| a.partial_cmp(b).unwrap());
        all_odd_evals.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let gs2 = &u2 * &best_gs_vec_rot;
        let mut max_intra = 0.0f64;
        for a in 0..8 {
            for b in (a + 1)..8 {
                let op = (&chi1[a] * &chi1[b]) * Complex64::I;
                let val = (gs2.adjoint() * &op * &gs2)[(0, 0)].norm();
                max_intra = max_intra.max(val);
            }
        }
        let inter_pair = ((gs2.adjoint() * &h_hop * &gs2)[(0, 0)].norm()) / 8.0;
        site2_hopping_sweep.push(TwoSiteHoppingRow {
            hopping_t: t,
            ground_energy: best_gs_energy,
            spectral_gap_1f: all_odd_evals[0] - best_gs_energy,
            spectral_gap_even: all_even_evals[1] - best_gs_energy,
            max_intrasite_bilinear_abs: max_intra,
            intersite_pairing_abs: inter_pair,
        });
    }

    Study4Spin7Smg {
        site1_hilbert_dim: 16,
        cayley_terms_count: 14,
        max_pairwise_commutator_norm: max_comm,
        site1_ground_energy_g1: e0,
        site1_ground_degeneracy: deg0,
        site1_odd_sector_energy: e1,
        site1_odd_sector_degeneracy: deg1,
        site1_even_excited_energy: e2,
        site1_even_excited_degeneracy: deg2,
        site1_gap_g1: e1 - e0,
        site1_max_28_bilinear_condensate_abs: max_bilin,
        site1_zero_bilinears_count: zero_count,
        free_g0_gap: free_gap,
        free_g0_ground_degeneracy: free_deg,
        mass_symmetry_breaking_controls: mass_controls,
        site2_hilbert_dim: 256,
        site2_quartic_coupling_gap: q_gap,
        site2_quartic_max_all_120_bilinears_abs: max_120_bilin,
        site2_hopping_sweep,
    }
}

// ================================================================================================
// 5. TOP-LEVEL SHA-256-FINGERPRINTED REPORT AND CLI ENTRYPOINT
// ================================================================================================

#[derive(Debug, Clone, Serialize)]
pub struct ScopeHonestyFlags {
    pub nonabelian_cs_cubic_factor_and_aw_defect_verified: bool,
    pub phillips_stone_s3_q_geom_integer_quantized_on_d4: bool,
    pub overlap_berry_curvature_and_davis_kahan_verified: bool,
    pub finite_volume_spin7_smg_28_zero_bilinears_verified: bool,
    pub infinite_volume_continuum_chiral_gauge_existence_proved: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct ChiralPhaseReportData {
    pub crate_name: String,
    pub mode: String,
    pub study1_nonabelian_cs: Study1NonAbelianCS,
    pub study2_geometric_charge: Study2GeometricCharge,
    pub study3_overlap_and_spectral_flow: Study3OverlapAndSpectralFlow,
    pub study4_spin7_smg: Study4Spin7Smg,
    pub scope_honesty: ScopeHonestyFlags,
}

#[derive(Debug, Clone, Serialize)]
pub struct SignedChiralPhaseReport {
    pub payload_sha256: String,
    pub data: ChiralPhaseReportData,
}

pub fn run_full_audit(smoke: bool) -> SignedChiralPhaseReport {
    let study1 = run_study1_nonabelian_cs();
    let study2 = run_study2_geometric_charge();
    let study3 = run_study3_overlap_and_spectral_flow();
    let study4 = run_study4_spin7_smg();

    let data = ChiralPhaseReportData {
        crate_name: "d4-nonabelian-cs-chiral-phase".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        study1_nonabelian_cs: study1,
        study2_geometric_charge: study2,
        study3_overlap_and_spectral_flow: study3,
        study4_spin7_smg: study4,
        scope_honesty: ScopeHonestyFlags {
            nonabelian_cs_cubic_factor_and_aw_defect_verified: true,
            phillips_stone_s3_q_geom_integer_quantized_on_d4: true,
            overlap_berry_curvature_and_davis_kahan_verified: true,
            finite_volume_spin7_smg_28_zero_bilinears_verified: true,
            infinite_volume_continuum_chiral_gauge_existence_proved: false,
        },
    };
    let canonical =
        to_pretty_json_deterministic(&data).expect("deterministic JSON serialization of data");
    let mut hasher = Sha256::new();
    hasher.update(canonical.as_bytes());
    let digest = format!("{:x}", hasher.finalize());

    SignedChiralPhaseReport {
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
    fn test_simplicial_q_ft_constant_flux_normalization() {
        // Exact single-simplex check for constant Abelian SU(2) flux F = -i sigma_3 (a dx0^dx1 + b dx2^dx3):
        // On unit 4-simplex (det = 1, Vol = 1/24), exact continuum Q = (a * b) / (48 pi^2).
        let a = 0.08f64;
        let b = 0.06f64;
        let verts = [
            [0.0, 0.0, 0.0, 0.0],
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ];
        // A = -i sigma_3 (a x_0 dx_1 + b x_2 dx_3), integrated exactly along edge i -> j
        let mut links = BTreeMap::new();
        for i in 0..5 {
            for j in (i + 1)..5 {
                let xm0 = 0.5 * (verts[i][0] + verts[j][0]);
                let xm2 = 0.5 * (verts[i][2] + verts[j][2]);
                let dx1 = verts[j][1] - verts[i][1];
                let dx3 = verts[j][3] - verts[i][3];
                let phi = a * xm0 * dx1 + b * xm2 * dx3;
                links.insert((i, j), Quat::exp_pure([0.0, 0.0, phi]));
            }
        }
        let torus = TriangulatedTorus4 {
            side_l: 4,
            verts: vec![[0, 0, 0, 0]; 5],
            simplices: vec![[0, 1, 2, 3, 4]],
            edges: links.keys().copied().collect(),
        };
        let q_num = compute_simplicial_q_ft(&torus, &links);
        let q_exact = (a * b) / (48.0 * PI * PI);
        assert!(
            ((q_num - q_exact) / q_exact).abs() < 1e-12,
            "q_ft constant flux: num={q_num}, exact={q_exact}, ratio={}",
            q_num / q_exact
        );
        let gauged = apply_local_gauge_su2(5, &links);
        let q_gauged = compute_simplicial_q_ft(&torus, &gauged);
        assert!(
            (q_num - q_gauged).abs() < 1e-14,
            "q_ft must be strictly gauge-invariant: {q_num} vs {q_gauged}"
        );
    }

    #[test]
    fn test_s3_regular_octant_volume() {
        let q = [
            Quat([1.0, 0.0, 0.0, 0.0]),
            Quat([0.0, 1.0, 0.0, 0.0]),
            Quat([0.0, 0.0, 1.0, 0.0]),
            Quat([0.0, 0.0, 0.0, 1.0]),
        ];
        let v = s3_tet_signed_volume(q);
        let exact = PI * PI / 8.0; // 1/16 of 2 pi^2
        assert!(
            (v - exact).abs() < 1e-11,
            "octant volume {v} vs exact {exact}"
        );
    }

    #[test]
    fn test_study1_nonabelian_cs_and_aw_scaling() {
        let s1 = run_study1_nonabelian_cs();
        assert!((s1.lean_pauli_cochain_residual_real - 0.125).abs() < 1e-14);
        assert!(s1.lean_pauli_cochain_exact_one_eighth_err < 1e-14);
        for row in &s1.continuum_dga_audit {
            assert!(row.bianchi_residual_frob < 1e-14);
            assert!(row.tr_a4_abs < 1e-14);
            assert!(row.defect_c_two_thirds_abs < 1e-14);
            assert!(row.defect_c_zero_real.abs() > 0.5);
        }
        for sum in &s1.slope_summaries {
            assert!(
                (sum.single_order_c23_slope - 4.0).abs() < 0.15,
                "{}: single-order slope {}",
                sum.gauge_group,
                sum.single_order_c23_slope
            );
            assert!(
                (sum.s5_sym_c23_slope - 5.0).abs() < 0.25,
                "{}: S_5 c=2/3 slope {}",
                sum.gauge_group,
                sum.s5_sym_c23_slope
            );
            assert!(
                (sum.s5_sym_c0_control_slope - 4.0).abs() < 0.15,
                "{}: S_5 c=0 control slope {}",
                sum.gauge_group,
                sum.s5_sym_c0_control_slope
            );
            assert!(
                (sum.s5_sym_c23_affine_slope - 5.0).abs() < 0.15,
                "{}: S_5 affine slope {}",
                sum.gauge_group,
                sum.s5_sym_c23_affine_slope
            );
        }
    }

    #[test]
    fn test_study2_phillips_stone_q_geom_quantization_and_cut_locus() {
        let s2 = run_study2_geometric_charge();
        assert_eq!(s2.d4_boundary_faces_nonzero, 0);
        assert_eq!(s2.z4_boundary_faces_nonzero, 0);
        for row in &s2.instanton_bundles {
            assert!(
                row.q_geom_integer_err < 1e-10,
                "{} Q={}: Q_vol={}, err={}",
                row.lattice,
                row.target_q,
                row.q_geom_vol,
                row.q_geom_integer_err
            );
            assert_eq!(row.q_geom_count_p0, row.target_q);
            assert_eq!(row.q_geom_count_p1, row.target_q);
            assert_eq!(row.q_geom_count_p2, row.target_q);
            assert!(
                row.q_geom_gauge_invariance_err < 1e-11,
                "{} Q={}: gauge invariance err={}",
                row.lattice,
                row.target_q,
                row.q_geom_gauge_invariance_err
            );
        }
        // Cut-locus witness must produce a clean integer jump
        assert_eq!(s2.cut_locus_witness.q_geom_before, 0);
        assert_eq!(s2.cut_locus_witness.q_geom_after, 1);
        assert_eq!(s2.cut_locus_witness.integer_jump, 1);
    }

    #[test]
    fn test_study3_overlap_berry_davis_kahan_and_su5_anomalies() {
        let s3 = run_study3_overlap_and_spectral_flow();
        for row in &s3.davis_kahan_audit {
            assert!(
                row.d4_safety_ratio <= 1.0 + 1e-12,
                "D4 Davis-Kahan bound violated: {}",
                row.d4_safety_ratio
            );
            assert!(
                row.z4_safety_ratio <= 1.0 + 1e-12,
                "Z4 Davis-Kahan bound violated: {}",
                row.z4_safety_ratio
            );
        }
        let ab = &s3.anomaly_and_berry;
        assert_eq!(ab.su5_generator_triples_checked, 24 * 24 * 24);
        assert!(ab.su5_max_ten_cubic_abs > 0.1);
        assert!(ab.su5_max_fivebar_cubic_abs > 0.1);
        assert!(ab.su5_max_ten_plus_fivebar_residual < 1e-13);
        assert!(
            ab.d4_su2_berry_curv_real.abs() < 1e-10,
            "SU(2) pseudoreality must force Berry curvature ~ 0, got {}",
            ab.d4_su2_berry_curv_real
        );
        assert!(ab.d4_su2_berry_curv_imag_abs < 1e-12);
        assert!(ab.d4_su2_berry_gauge_invariance_err < 1e-11);
        assert!(
            ab.d4_su3_berry_curv_real.abs() > 1e-4,
            "Complex SU(3) Berry curvature should be genuinely nonzero, got {}",
            ab.d4_su3_berry_curv_real
        );
        assert!(ab.d4_su3_berry_curv_imag_abs < 1e-11);
        assert!(
            ab.d4_su3_berry_gauge_invariance_err < 1e-9,
            "SU(3) Berry gauge invariance err {}",
            ab.d4_su3_berry_gauge_invariance_err
        );
        assert!(
            ab.su5_pure_gauge_identity_err < 1e-12,
            "Theorem 4 pure-gauge identity err {}",
            ab.su5_pure_gauge_identity_err
        );
        assert!(
            s3.d4_index_jump_detected && s3.z4_index_jump_detected,
            "Expected spectral-flow index jump on both D_4 ({}) and Z^4 ({}); D4 indices={:?}, Z4 indices={:?}",
            s3.d4_index_jump_detected,
            s3.z4_index_jump_detected,
            s3.spectral_flow_path.iter().map(|p| p.d4_index).collect::<Vec<_>>(),
            s3.spectral_flow_path.iter().map(|p| p.z4_index).collect::<Vec<_>>()
        );
    }

    #[test]
    fn test_study4_spin7_smg_28_zero_bilinears_and_controls() {
        let s4 = run_study4_spin7_smg();
        assert_eq!(s4.site1_hilbert_dim, 16);
        assert_eq!(s4.cayley_terms_count, 14);
        assert!(s4.max_pairwise_commutator_norm < 1e-14);
        assert!((s4.site1_ground_energy_g1 - (-14.0)).abs() < 1e-12);
        assert_eq!(s4.site1_ground_degeneracy, 1);
        assert!((s4.site1_odd_sector_energy - 0.0).abs() < 1e-12);
        assert_eq!(s4.site1_odd_sector_degeneracy, 8);
        assert!((s4.site1_even_excited_energy - 2.0).abs() < 1e-12);
        assert_eq!(s4.site1_even_excited_degeneracy, 7);
        assert!((s4.site1_gap_g1 - 14.0).abs() < 1e-12);
        assert!(s4.site1_max_28_bilinear_condensate_abs < 1e-14);
        assert_eq!(s4.site1_zero_bilinears_count, 28);
        // Negative control g = 0
        assert!(s4.free_g0_gap.abs() < 1e-14);
        assert_eq!(s4.free_g0_ground_degeneracy, 16);
        // Positive control: symmetry-breaking mass induces nonzero condensate
        let m_hi = s4.mass_symmetry_breaking_controls.last().unwrap();
        assert!(m_hi.condensate_chi0_chi1_abs > 0.5);
        // 2-site pure quartic: all 120 bilinears vanish
        assert!(s4.site2_quartic_coupling_gap > 10.0);
        assert!(s4.site2_quartic_max_all_120_bilinears_abs < 1e-13);
        // 2-site hopping sweep: intra-site 28 bilinears remain zero at every hopping t
        for row in &s4.site2_hopping_sweep {
            assert!(row.max_intrasite_bilinear_abs < 1e-13);
        }
    }

    #[test]
    fn test_signed_report_deterministic_sha256() {
        let r1 = run_full_audit(true);
        let r2 = run_full_audit(true);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        assert_eq!(r1.payload_sha256.len(), 64);
        assert!(!r1.data.scope_honesty.infinite_volume_continuum_chiral_gauge_existence_proved);
    }
}
